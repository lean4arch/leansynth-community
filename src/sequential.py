"""Separate state boundaries, map cells and stitch the selected combinational implementation."""
import hashlib
import json
import re
from pathlib import Path
from collections import Counter

ID = r"[A-Za-z_][A-Za-z_0-9$]*"
RANGE = r"(?:\[\s*(\d+)\s*:\s*0\s*\])?"
PREFIX = "ls_boundary_"
SCOPE = "combinational boundaries only"


def need(ok, message):
    if not ok:
        raise ValueError(message)


def clean(text):
    return re.sub(r"//[^\n]*|/\*.*?\*/", " ", text, flags=re.S)


def is_state(files):
    return any(p.suffix.lower() == ".json" or (p.suffix.lower() in (".v", ".sv") and
               p.is_file() and p.name != "reference_nand.v" and re.search(
                   r"\b(always_ff|always_latch|posedge|negedge)\b", clean(p.read_text())))
               for p in files)


def width(msb):
    return int(msb) + 1 if msb is not None else 1


def sized(w):
    return f"[{w-1}:0] " if w > 1 else ""


def bit(signal, i, w):
    return f"{signal}[{i}]" if w > 1 else signal


def condition(c):
    m = re.fullmatch(rf"([!~]?)\s*({ID})", c.strip())
    need(m, "state controls must be single-bit signals or their complements")
    return m[2], not m[1]


def integer(c, w):
    # A leading underscore starts an identifier. Validate the full token
    # before removing numeric separators, or _0 and _1 become constants.
    need(1 <= w <= 65536, "invalid reset destination width")
    token = c.strip()
    if token in ("'0", "'1"):
        return (1 << w)-1 if token == "'1" else 0
    if re.fullmatch(r"[0-9][0-9_]*", token):
        value = int(token.replace("_", ""))
    else:
        m = re.fullmatch(r"([1-9][0-9_]*)'([bBdDhHoO])([0-9a-fA-F][0-9a-fA-F_]*)", token)
        need(m, "expected a constant reset literal")
        need(int(m[1].replace("_", "")) == w, "expected a matching constant reset width")
        base = {"b": 2, "d": 10, "h": 16, "o": 8}[m[2].lower()]
        value = int(m[3].replace("_", ""), base)
    need(value < 1 << w, "reset constant exceeds signal width")
    return value


def parse_rtl(text, top):
    """Infer simple synchronous ports, edge-triggered vectors and transparent latches.

    Match the entire module and each process. Anything outside this grammar is
    rejected before instantiating cells. General expressions are lowered by Lean.
    """
    text = clean(text)
    m = re.fullmatch(rf"\s*module\s+({ID})\s*\((.*?)\)\s*;(.*?)\bendmodule\s*", text, re.S)
    need(m and m[1] == top, "stateful RTL requires one ANSI module matching --top")
    doc = dict(top=top, inputs={}, outputs={}, wires={}, states=[], memories=[], assigns={})
    doc["port_order"] = []
    direction = None
    for raw in m[2].split(","):
        port = re.fullmatch(rf"(?:(input|output)\s+(?:(?:wire|logic|reg)\s+)?{RANGE}\s*)?({ID})", raw.strip())
        need(port, "unsupported stateful RTL port")
        if port[1]:
            direction, w = port[1]+"s", width(port[2])
        need(direction and port[3] not in doc[direction], "duplicate port or missing direction")
        doc[direction][port[3]] = w
        doc["port_order"].append(port[3])
    body = m[3].strip()
    memories = {}
    processes = []
    while body:
        decl = re.match(rf"(?:wire|logic|reg)\s+{RANGE}\s*({ID})\s*(?:\[\s*(\d+)\s*:\s*(\d+)\s*\])?\s*;", body)
        assign = re.match(rf"assign\s+({ID})\s*=\s*([^;]+);", body)
        proc = re.match(r"(always_ff|always_latch|always)\b\s*(?:@\s*\(([^()]*)\))?\s*", body)
        if decl:
            name = decl[2]
            need(not any(name in x for x in (doc["wires"], memories, doc["inputs"], doc["outputs"])),
                 "duplicate declaration")
            if decl[3] is None:
                doc["wires"][name] = width(decl[1])
            else:
                lo, hi = sorted([int(decl[3]), int(decl[4])])
                need(lo == 0, "memory address range must start at zero")
                memories[name] = (hi+1, width(decl[1]))
            body = body[decl.end():]
        elif assign:
            need(assign[1] not in doc["assigns"], "duplicate assign")
            doc["assigns"][assign[1]] = assign[2].strip()
            body = body[assign.end():]
        elif proc:
            body = body[proc.end():].strip()
            if re.match(r"begin\b", body):
                block = re.match(r"begin\b(.*?)\bend\b", body, re.S)
                need(block and not re.search(r"\bbegin\b", block[1]), "use a single begin/end per process")
            else:
                block = re.match(r"((?:[^;]+;)(?:\s*else\b[^;]+;)*)", body, re.S)
                need(block, "incomplete clocked process")
            processes.append((proc[1], proc[2], " ".join(block[1].split())))
            body = body[block.end():]
        else:
            raise ValueError("unsupported statement in stateful RTL")
        body = body.strip()

    widths = dict(doc["wires"], **doc["outputs"])
    cond = r"if\s*\(([^()]+)\)\s*"
    for kind, sens, stmt in processes:
        latch = kind == "always_latch"
        event = re.fullmatch(rf"\s*(pos|neg)edge\s+({ID})(?:\s*(?:or\b|,)\s*(pos|neg)edge\s+({ID}))?\s*", sens or "")
        need((latch and not sens) or (not latch and event), "ambiguous clock or latch sensitivity")
        spec = dict(kind="latch" if latch else "ff")
        if event:
            spec.update(clock=event[2], clock_positive=event[1] == "pos")
        # A nonblocking read concurrent with a write observes the old word.
        ram = re.fullmatch(rf"(?:{cond}begin\s+)?{cond}({ID})\s*\[\s*({ID})\s*\]\s*<=\s*({ID})\s*;\s*(else\s+)?({ID})\s*<=\s*\3\s*\[\s*\4\s*\]\s*;", stmt)
        if ram:
            need(event and not event[3] and ram[3] in memories and not ram[1], "unsupported memory process")
            depth, w = memories.pop(ram[3])
            we, pos = condition(ram[2])
            port = dict(kind="rw", clock=event[2], clock_positive=spec["clock_positive"],
                        addr=ram[4], din=ram[5], dout=ram[7], write=we, write_positive=pos)
            doc["memories"].append(dict(depth=depth, width=w, latency=1, ports=[port],
                                        collision="hold" if ram[6] else "old"))
            continue
        reset = re.match(rf"{cond}({ID})\s*<=\s*([^;]+);\s*else\s+", stmt)
        if reset:
            need(not latch and reset[2] in widths, "invalid reset destination")
            sig, pos = condition(reset[1])
            if event[3]:
                need(event[4] == sig and pos == (event[3] == "pos"), "reset edge disagrees with condition")
            spec.update(reset=sig, reset_positive=pos, reset_async=bool(event[3]),
                        reset_value=integer(reset[3], widths[reset[2]]))
            stmt = stmt[reset.end():]
        need(reset or not event or not event[3], "asynchronous event lacks a reset branch")
        guard = re.match(cond, stmt)
        if guard:
            sig, pos = condition(guard[1])
            if latch:
                spec.update(clock=sig, clock_positive=pos)
            else:
                spec.update(enable=sig, enable_positive=pos)
            stmt = stmt[guard.end():]
        need(not latch or guard, "latch requires a gate")
        data = re.fullmatch(rf"({ID})\s*<=\s*([^;]+);", stmt)
        need(data and data[1] in widths and (not reset or reset[2] == data[1]),
             "expected a single nonblocking data assignment per process")
        spec.update(q=data[1], d=data[2].strip())
        doc["states"].append(spec)
    need(not memories, "a declared memory has no supported port process")
    return doc


def lower(doc, cfg, directory, macro_files):
    """Build the boundary graph and the immutable structural wrapper."""
    import statecells
    import memorymap

    need(isinstance(doc, dict) and not set(doc) - {"top", "inputs", "outputs", "wires", "states", "memories", "assigns", "port_order"},
         "unknown structural design field")
    top = doc.get("top")
    def identifier(name):
        return isinstance(name, str) and re.fullmatch(ID, name) and not name.startswith((PREFIX, "ls_" + PREFIX))
    need(identifier(top), "invalid stateful top")
    ins, outs, wires = (doc.get(k, {}) for k in ("inputs", "outputs", "wires"))
    need(ins and outs and all(isinstance(x, dict) for x in [ins, outs, wires]), "ports require width maps")
    widths = {**ins, **outs, **wires}
    need(len(widths) == sum(map(len, [ins, outs, wires])) and
         all(identifier(n) and type(w) is int and 1 <= w <= 65536 for n, w in widths.items()), "invalid port declaration")
    states, mems = doc.get("states", []), doc.get("memories", [])
    need(isinstance(states, list) and isinstance(mems, list) and (states or mems), "missing state or memory")
    assigns = doc.get("assigns", {})
    need(isinstance(assigns, dict), "assigns must map names to expressions")
    comb, drivers, extra, definitions = dict(assigns), set(), {}, []
    mapped = []
    selection_bits = residual = 0

    def check_pin(n, w=1):
        need(isinstance(n, str) and (widths.get(n) == w or (w == 1 and n in ("1'b0", "1'b1"))),
             f"expected declared {w}-bit signal {n}")

    def drive(name, w):
        need(name in outs or name in wires, "state output must be declared")
        need(widths[name] == w and name not in drivers and name not in comb, "state width or driver mismatch")
        drivers.add(name)

    if states:
        lib = statecells.load(cfg["views"])
    for pos, spec in enumerate(states):
        need(isinstance(spec, dict) and "q" in spec and spec["q"] in widths, "missing state q")
        spec = dict(spec)
        spec.setdefault("kind", "ff")
        if "reset" in spec:
            spec.setdefault("reset_value", 0)
        q = spec["q"]
        w = widths[q]
        drive(q, w)
        for role in ("reset", "enable", "clock", "clear", "preset", "scan", "test"):
            if role in spec:
                check_pin(spec[role])
        gate = spec.get("kind") == "clock_gate"
        if gate:
            need(w == 1, "clock gate must have one output")
        else:
            need("d" in spec and "qn" not in spec and (w == 1 or "scan" not in spec), "expected a single Q with a data input")
            din = PREFIX+"data"+str(pos)
            extra[din] = w
            comb[din] = spec["d"]
        if "reset" in spec:
            need(type(spec.get("reset_value")) is int and 0 <= spec["reset_value"] < (1 << w), "reset value out of range")
        for i in range(w):
            args = dict(spec, q=bit(q, i, w))
            if not gate:
                args.update(d=bit(din, i, w))
            if "reset" in spec:
                args.update(reset_value=(spec["reset_value"] >> i) & 1)
            result = statecells.bind(lib, args, name=f"{PREFIX}reg{pos}_{i}", prefix=PREFIX)
            statecells.verify(lib, args, result)
            definitions.append(result["verilog"])
            residual += result["unmapped_adapters"]
            mapped.append(dict(kind=args["kind"], cell=result["cell"], area=result["area_um2"], count=1))
    if mems:
        need(macro_files, "memory inference needs a macro contract or compatible memory Liberty via --macro")
        catalog = memorymap.load(macro_files)
    for i, spec in enumerate(mems):
        need(isinstance(spec, dict) and "width" in spec and "depth" in spec and "ports" in spec, "invalid SRAM request")
        result = memorymap.bind(catalog, spec, name=PREFIX+"mem"+str(i))
        memorymap.verify(catalog, spec, result)
        for p in spec["ports"]:
            for k in ("enable", "write", "clock"):
                if k in p:
                    check_pin(p[k])
            check_pin(p["addr"], max(1, (spec["depth"]-1).bit_length()))
            if "mask" in p:
                check_pin(p["mask"], spec["width"] // p.get("mask_granularity", 1))
            if "din" in p:
                check_pin(p["din"], spec["width"])
            if "dout" in p:
                drive(p["dout"], spec["width"])
        definitions.append(result["verilog"])
        selection_bits += result["select_register_bits"]
        mapped.append(dict(kind="memory", cell=result["cell"], area=result["area_um2"], count=result["count"],
                           banks=result["banks"], lanes=result["lanes"]))

    need(set(assigns) <= (set(outs) | set(wires)) and set(outs) | set(wires) == drivers | set(assigns),
         "undeclared or undriven boundary signal")
    for expr in comb.values():
        need(isinstance(expr, str) and re.fullmatch(r"[\w\s$'\[\]{}()+*/^~!%&|?:<>=,.\-]+", expr) and
             not any(x in expr for x in ("//", "/*", "*/")), "invalid data expression")
    ports = doc.get("port_order", list(ins) + list(outs))
    need(isinstance(ports, list) and all(identifier(k) for k in ports) and
         sorted(ports) == sorted([*ins, *outs]), "port_order must name every port once")
    body = [f"module {top}({', '.join(ports)});"]
    for direction, signals in (("input", ins), ("output", outs), ("wire", {**wires, **extra})):
        body += [f"{direction} {sized(w)}{name};" for name, w in signals.items()]
    # Expose each state output as a primary input to a combinational submodule.
    pi = {**ins, **{k: widths[k] for k in sorted(drivers)}}
    empty = not comb
    if empty:
        # A constant is never an active timing endpoint.
        anchor = PREFIX+"pass"
        comb[anchor] = "1'b0"
        extra[anchor] = 1
        body.append(f"wire {sized(extra[anchor])}{anchor};")
    comb_name = PREFIX+"logic"
    all_widths = {**widths, **extra}
    ports = [f"input {sized(w)}{k}" for k, w in pi.items()]
    ports.extend(f"output {sized(all_widths[n])}{n}" for n in comb)
    source = [f"module {comb_name}(" + ", ".join(ports) + ");"]
    source.extend(f"assign {k} = {value};" for k, value in comb.items())
    source.append("endmodule")
    # Never rely on port position after lowering and mapping.
    links = [f".{k}({k})" for k in [*pi, *comb]]
    body.append(f"{comb_name} {PREFIX}comb(" + ", ".join(links) + ");")
    body.extend(definitions)
    body.append("endmodule")
    wrapper = "\n".join(body)+"\n"
    (directory / "boundary.sv").write_text("\n".join(source)+"\n", encoding="utf-8")
    manifest = dict(wrapper=wrapper, top=top, combinational=comb_name, cells=mapped,
                    macro_files=[hashlib.sha256(Path(f).read_bytes()).hexdigest() for f in macro_files])
    target = directory / "binding.json"
    target.write_text(json.dumps(manifest, sort_keys=True, indent=2), encoding="utf-8")
    tally = Counter()
    for row in mapped:
        tally[row["cell"]] += row["count"]
    summary = dict(registers=sum(r["kind"] in ("ff", "latch") for r in mapped), memories=len(mems),
                   flip_flops=sum(r["kind"] == "ff" for r in mapped),
                   latches=sum(r["kind"] == "latch" for r in mapped),
                   clock_gates=sum(r["kind"] == "clock_gate" for r in mapped),
                   macro_instances=sum(r["count"] for r in mapped if r["kind"] == "memory"),
                   state_area=sum(r["area"] for r in mapped if r["kind"] != "memory"),
                   macro_area=sum(r["area"] for r in mapped if r["kind"] == "memory"),
                   no_combinational_outputs=empty, selector_register_bits=selection_bits, residual_adapters=residual, cells=dict(tally))
    cfg.update(binding_sha256=hashlib.sha256(target.read_bytes()).hexdigest(), state_summary=summary,
               timing_scope=SCOPE)
    return comb_name


def overhead(cfg):
    s = cfg["state_summary"]
    return s["state_area"] + s["macro_area"]


def wrapper(design, cfg):
    data = (design / "binding.json").read_bytes()
    need(hashlib.sha256(data).hexdigest() == cfg["binding_sha256"], "state binding changed")
    return ("\n" + json.loads(data)["wrapper"]).encode()


def extract(net, design, cfg, tmp):
    if not cfg.get("binding_sha256"):
        return net
    data = net.read_bytes()
    suffix = wrapper(design, cfg)
    need(data.endswith(suffix), "mapped state hierarchy differs from checked binding")
    image = tmp / "combinational.v"
    image.write_bytes(data[:-len(suffix)])
    return image
