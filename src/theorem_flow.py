"""Optional theorem challenger for the adaptive, fixed-decision portfolio.

The local proof domain is a Boolean cut, not the cell library. Its boundary
literals may be correlated: verification deliberately allows all assignments.
No catalogue, profile, learned state or decision is indexed by design name.
"""
from collections import Counter
import json
from pathlib import Path
import subprocess
import hashlib

import ordered80 as aig
from theorem_graph import GraphSearch, load_rules, replay


def digest(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


def _prices(cfg):
    """Price operators by function, not by physical cell or pin spelling."""
    from timing80 import timed_cells
    truth = {(1, 1): "not", (2, 7): "nand", (2, 8): "and", (2, 14): "or",
             (2, 6): "xor", (3, 216): "mux", (3, 228): "mux", (3, 202): "mux"}
    names, rows, area, _, _ = timed_cells(cfg["input_slew"], cfg["load"])
    best = {}
    for name, row in zip(names, rows):
        n, _, d, f = map(int, row.split()[:4])
        op = truth.get((n, f))
        if op and d and area[name] > 0:
            best[op] = min(best.get(op, (float("inf"), float("inf"))), (area[name], d))
    if not best:
        return {}
    a0, d0 = best.get("nand", min(best.values()))
    return {op: (a/a0, d/d0) for op, (a, d) in best.items()}


def lower(graph, term, leaves):
    if isinstance(term, str):
        return int(term) if term in ("0", "1") else leaves[int(term[1:])]
    op, *children = term
    args = [lower(graph, c, leaves) for c in children]
    if op == "not":
        return args[0] ^ 1
    if op == "mux":
        s, x, y = args
        return graph.bitor(graph.bitand(s, x), graph.bitand(s ^ 1, y))
    x, y = args
    if op == "xor":
        return graph.bitor(graph.bitand(x, y ^ 1), graph.bitand(x ^ 1, y))
    if op == "or":
        return graph.bitor(x, y)
    if op in ("and", "nand"):
        return graph.bitand(x, y) ^ int(op == "nand")
    raise ValueError("unsupported Boolean operator")


def _window(g, root, levels, style):
    """Open the deepest frontier first, up to six independent variables."""
    boundary, inside = {root}, set()
    for _ in range(9):
        ranked = sorted((i for i in boundary if g.nodes[i]),
                        key=lambda i: (-levels[i], -i))
        for i in ranked:
            edge = {a // 2 for a in g.nodes[i]} - inside - {0}
            new = (boundary - {i}) | edge
            if len(new) <= 6:
                boundary = new
                inside.add(i)
                break
        else:
            break
    ids = sorted(boundary)
    names = {i: "x%d" % j for j, i in enumerate(ids)}

    def term(x):
        i, inv = divmod(x, 2)
        if not i:
            return str(inv)
        if i not in inside:
            return ("not", names[i]) if inv else names[i]
        a, b = g.nodes[i]
        if inv and (style == 0 or (style == 1 and a & b & 1)):
            return ("or", term(a ^ 1), term(b ^ 1))
        return ("nand" if inv else "and", term(a), term(b))

    phase = int(style != 1 or bool(g.nodes[root][0] & g.nodes[root][1] & 1))
    expr = term(2 * root + phase)
    return expr, [2 * i for i in ids], phase


def _rebuild(g, outputs, selected):
    """Compose replacements topologically. No boundary can depend on its root."""
    new = aig.Graph()
    remap = [0]

    def take(v):
        return remap[v // 2] ^ (v & 1)

    for i, pair in enumerate(g.nodes[1:], 1):
        if i in selected:
            r = selected[i]
            if not pair or any(v < 0 or v // 2 >= i for v in r["leaves"]):
                raise ValueError("noncausal theorem replacement")
            out = lower(new, r["target"], [take(v) for v in r["leaves"]]) ^ r["phase"]
        elif pair:
            out = new.bitand(*map(take, pair))
        else:
            out = new.pi()
        remap.append(out)
    return new, [(port, take(v)) for port, v in outputs]


def validate_cut(g, cut, rules):
    # Rebuild the matched expression against the actual AIG, not just a free
    # truth table. Hash-consing must recover exactly the proposed source.
    i, phase, leaves = cut["node"], cut["phase"], cut["leaves"]
    if (type(i) is not int or not 0 < i < len(g.nodes) or not g.nodes[i]
            or phase not in (0, 1) or len(leaves) > 6
            or any(type(v) is not int or not 0 <= v < 2 * i for v in leaves)
            or lower(g, cut["source"], leaves) != 2 * i + phase
            or not replay(cut["source"], cut["target"], cut["proof"], rules)):
        raise ValueError("invalid cut binding or proof")


def _cost(g, outs):
    return (sum(g.nodes[i] is not None for i in g.live(v for _, v in outs)),
            max(g.level[v // 2] for _, v in outs))


def _shape(g, outputs):
    # Ignore unreachable structure and incidental numbering.
    values, pi = [], 0
    for i, pair in enumerate(g.nodes):
        if pair:
            parts = sorted(values[v // 2] + bytes([v & 1]) for v in pair)
            code = b"G" + b"".join(parts)
        else:
            code = b"P" + pi.to_bytes(8, "big")
            pi += 1
        values.append(hashlib.sha256(code).digest())
    return hashlib.sha256(b"".join(values[v // 2] + bytes([v & 1]) for _, v in outputs)).hexdigest()


class Portfolio:
    def __init__(self, design, cfg, raw, period):
        self.mode = cfg["theorem"]
        self.disable = cfg.get("theorem_disable", "none")
        self.src, self.root = design / cfg["nand"], raw / "theorem"
        self.sdc, self.period, self.top = design / "constraints.sdc", period, cfg["top"]
        self.rtl = design / "source.sv" if not cfg.get("binding_sha256") else None
        self.rules = load_rules()
        self.db = json.loads(Path(__file__).with_name("theorem_rules.json").read_bytes())
        self.model = GraphSearch(self.rules, disable="none" if self.disable in
                                 {"budget", "predict", "word", "exact", "calibrate", "archive"}
                                 else self.disable, effort=self.mode)
        self.pending, self.actions, self.notes = [], [], []
        self.prepared = False
        self.stats = Counter()
        self.certificates = []
        self.word = {}

    def _word(self):
        """Re-enter the normal frontend. Unsatisfied CEC is a rejected proposal."""
        if self.disable == "compiler" or not self.rtl or not self.rtl.is_file():
            return
        from theorem_word import rewrite
        from analysis90 import _verilog
        from proof_sweep import verify_detailed
        text, edits = rewrite(self.rtl.read_text(encoding="utf8"), self.db["word_rules"])
        if not edits:
            return
        self.word = dict(edits=edits, status="rejected", source_sha256=digest(self.rtl))
        folder = self.root / "word"
        folder.mkdir()
        revised = folder / "candidate.sv"
        revised.write_text(text, encoding="utf8")
        self.word["rewritten_sha256"] = digest(revised)
        exe = Path(__file__).resolve().parents[1] / "lean/.lake/build/bin/leaneda_native_v76"
        if not exe.is_file():
            self.word["reason"] = "frontend unavailable"
            return
        try:
            run = subprocess.run([exe, "native-asic", revised, "--top", self.top,
                                  "--out-dir", folder / "native", "--nand-only"],
                                 capture_output=True, timeout=90)
        except subprocess.TimeoutExpired:
            self.word["reason"] = "lowering timed out"
            return
        image = folder / "native/reference_nand.v"
        if run.returncode or not image.is_file():
            self.word["reason"] = "re-elaboration failed"
            return
        a, b = _verilog(self.src, False), _verilog(image, False)
        proof = verify_detailed(a, b)
        self.word["proof"] = proof
        if proof["status"] == "pass":
            self.word.update(status="pass", image_sha256=digest(image))
            self.pending.append(("word", image, len(edits)))

    def prepare(self, weights):
        self.root.mkdir(parents=True, exist_ok=False)
        self.prepared = True
        self._word()
        head, pis, graph, outputs = aig.read(self.src)
        live = graph.live(v for _, v in outputs)
        uses = Counter(v // 2 for i in live if graph.nodes[i] for v in graph.nodes[i])
        uses.update(v // 2 for _, v in outputs)
        # Slack in levels is used for ordering only. Actual acceptance always
        # uses the same multi-corner timing engine as the unmodified controller.
        critical = {v // 2: 0 for _, v in outputs}
        for i in sorted(live, reverse=True):
            for v in graph.nodes[i] or ():
                critical[v // 2] = max(critical.get(v // 2, 0), critical[i] + 1)
        roots = [i for i in sorted(live) if graph.nodes[i] and graph.level[i] >= 2]
        roots.sort(key=lambda i: (-(graph.level[i] + critical[i]), -uses[i], -graph.level[i], i))
        cap = 64 if self.mode == "auto" else 144
        # Retain both tight paths and high-reuse branches throughout the DAG.
        hot = sorted(roots, key=lambda i: (-uses[i], -graph.level[i], i))
        roots = list(dict.fromkeys(roots[:cap//2] + hot[:cap//3] +
                                   roots[::max(1, len(roots)//cap)] + roots))[:cap]
        trials = [dict(), dict()]
        for pos, root in enumerate(roots):
            expr, leaves, phase = _window(graph, root, graph.level, pos % 3)
            if lower(graph, expr, leaves) != 2 * root + phase:
                raise ValueError("cut reconstruction mismatch")
            offers = self.model.search(expr, weights=weights)
            if not offers:
                continue
            for j, key in enumerate((lambda q: (q["area"], q["depth"]),
                                     lambda q: (q["depth"], q["area"]))):
                if j and self.disable == "extract":
                    continue
                proposal = min(offers, key=key)
                trials[j][root] = dict(node=root, leaves=leaves, phase=phase, source=expr,
                                      target=proposal["expr"], proof=proposal["certificate"])
        origin = _cost(graph, outputs)
        self.stats.update(original_gates=origin[0], original_depth=origin[1])
        seen = {_shape(graph, outputs)}
        for obj, chosen in zip(("area", "delay"), trials):
            if not chosen:
                continue
            for item in chosen.values():
                validate_cut(graph, item, self.rules)
            new, outs = _rebuild(graph, outputs, chosen)
            # Do not submit an identical network as a new challenger.
            shape = _shape(new, outs)
            cost = _cost(new, outs)
            note = dict(goal=obj, gates=cost[0], depth=cost[1], shape=shape,
                        source_shape=_shape(graph, outputs), cuts=list(chosen.values()))
            self.certificates.append(note)
            if shape in seen or not cost[0]:
                note["status"] = "identical" if shape in seen else "trivial"
                continue
            seen.add(shape)
            image = self.root / (obj + ".v")
            aig.emit(image, head, pis, new, outs)
            note.update(image_sha256=digest(image), status="available")
            self.pending.append((obj, image, len(chosen)))
        self.stats["distinct_images"] = len(self.pending)
        self.stats["replayed"] = sum(len(v["cuts"]) for v in self.certificates)

    def offer(self, search, front, incumbent, step, prefix, count):
        """One opportunity per group of four or eight, never after budget exhaustion."""
        interval = 4 if self.mode == "aggressive" else 8
        if (step - prefix) % interval != min(3, count - prefix - 1) and incumbent:
            return None
        if not self.prepared:
            self.prepare(_prices(search.cfg["constraints"]))
        if not self.pending:
            return None
        q = min(front or search.log, key=lambda r: (
            r["drc"], max(0, -r["hold"]), max(0, -r["slack"]), r["area"], r["worst"]))
        if self.disable != "compete":
            if self.actions and incumbent:
                last = self.actions[-1]
                trace = search.schedule_log[last["step"] - 1]
                if not last["admitted"] or (trace["reward"] <= 0 and self.mode == "auto"):
                    self.notes.append(dict(step=step+1, reason="no prior frontier gain"))
                    return None
            # Prefer the deadline-oriented image when closure is outstanding.
            self.pending.sort(key=lambda x: (x[0] != "word",
                              x[0] != ("delay" if q["slack"] < 0 else "area")))
        name, image, cuts = self.pending.pop(0)
        self.current = (name, image, cuts, step+1, incumbent[1] if incumbent else None)
        return q, "theorem_" + name

    def apply(self, search, q, arm):
        from envelope80 import map_one
        from search81 import sha
        name, image, cuts, step, displaced = self.current
        search.tried.add((arm, q["sha256"]))
        target = self.root / ("map_" + name)
        map_one((image, target, self.sdc.resolve(), self.period))
        net = target / "net.v"
        h = sha(net)
        fresh = h not in search.cache
        act = dict(step=step, arm=arm, replaced=displaced, cuts=cuts, image=digest(image),
                   mapped=h, parent=q["sha256"], admitted=fresh)
        if fresh:
            row = search.candidate("Theorem_" + name, net)
            act.update(area=row["area"], delay=row["worst"], slack=row["slack"])
        self.actions.append(act)
        return ("admitted" if fresh else "duplicate"), ""

    def report(self, schedule, choice):
        stats = dict(self.model.stats)
        stats.update(self.stats)
        stats.update(actions=len(self.actions), admitted=sum(a["admitted"] for a in self.actions),
                     winner=int(choice["mode"].startswith("Theorem_")))
        return dict(schema=1, theorem=self.mode, disable=self.disable,
                    nand_sha256=digest(self.src), period=self.period, rules_sha256=self.db["payload_sha256"],
                    prepared=self.prepared, stats=stats, actions=self.actions, notes=self.notes,
                    windows=self.certificates, word=self.word,
                    budget_used=len(schedule), selected=choice["sha256"])
