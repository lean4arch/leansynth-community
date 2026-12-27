"""Compile the bundled three-view profile for legacy projects.

Explicit Liberty projects use timingcontext, including split and compressed
sources, unit conversion, scalar/1-D tables and arbitrary corner counts.
"""

import re, sys, json
from pathlib import Path as P

pkg = P(sys.argv[1])
out = P(sys.argv[2])
out.mkdir(exist_ok=True)
cells = set(json.loads(P(sys.argv[3]).read_text())["counts"])


def blocks(s, k):
    for a in re.finditer(r"(?m)^\s*" + k + r'\s*\(\s*"?([^)"\s]*)"?\s*\)\s*\{', s):
        i = a.end()
        count = 1
        for m in re.finditer(r"[{}]", s[i:]):
            count += 1 if m[0] == "{" else -1
            if count == 0:
                yield a[1], s[i : i + m.start()]
                break
        else:
            raise ValueError(k)


def prop(s, k, d=""):
    m = re.search(r"\b" + k + r'\s*:\s*"?([^;"\s]+)', s)
    return m[1] if m else d


def vec(s, k):
    m = re.search(r"\b" + k + r"\s*\((.*?)\)", s, re.S)
    return re.findall(r"-?(?:\d+(?:\.\d*)?|\.\d+)(?:[eE][+-]?\d+)?", m[1]) if m else []


def table(s, k, templates):
    a = list(blocks(s, k))
    if not a:
        return ["0", "0"]
    name, b = a[0]
    axes = templates.get(name, "")
    x = vec(b, "index_1") or vec(axes, "index_1")
    y = vec(b, "index_2") or vec(axes, "index_2")
    z = vec(b, "values")
    assert len(z) == len(x) * len(y) and x and y, (name, k, len(x), len(y), len(z))
    return [str(len(x)), str(len(y)), *x, *y, *z]


def read(path, cells):
    txt = path.read_text()
    macro = "sram" in path.name
    templates = dict(blocks(txt, "lu_table_template"))
    assert prop(txt, "time_unit") == "1ns" and re.search(
        r'capacitive_load_unit\s*\(\s*1(?:\.0+)?\s*,\s*"?[pP][fF]', txt
    )
    default = prop(txt, "default_max_transition", "1.5")
    # Walk cell headers once, avoiding a quadratic suffix copy in the Liberty reader.
    a = list(re.finditer(r'(?m)^\s*cell\s*\(\s*"?([^)"\s]*)"?\s*\)\s*\{', txt))
    for i, m in enumerate(a):
        name = m[1]
        if name not in cells:
            continue
        c = txt[m.end() : a[i + 1].start() if i + 1 < len(a) else len(txt)]
        pins = {}
        for pin, s in (list(blocks(c, "bus")) if macro else []) + list(blocks(c, "pin")):
            if "[" in pin or prop(s, "direction") == "internal":
                continue
            width = 1
            if prop(s, "bus_type"):
                width = int(prop(dict(blocks(txt, "type"))[prop(s, "bus_type")], "bit_width"))
            data = [
                pin,
                prop(s, "direction"),
                width,
                prop(s, "rise_capacitance", prop(s, "capacitance", 0)),
                prop(s, "fall_capacitance", prop(s, "capacitance", 0)),
                prop(s, "max_capacitance", 1e6),
                prop(s, "max_transition", default),
            ]
            assert data[1] in ["input", "output"], (name, pin, data)
            pins[pin] = (data, s)
        keys = sorted(pins, key=lambda p: (pins[p][0][1] != "output", p))
        kind = (
            4
            if "dlclkp_" in name
            else (
                2 if macro else 3 if "dlxtp_" in name else 1 if "CLK" in pins and "Q" in pins else 0
            )
        )
        arr = [f'C {name} {kind} {len(pins)} {prop(c,"area")}']
        for p in keys:
            arr.append(" ".join(map(str, pins[p][0])))
        for p in keys:
            for _, s in blocks(pins[p][1], "timing"):
                tt = prop(s, "timing_type", "combinational")
                if tt in ["min_pulse_width", "minimum_period", "clear", "preset"]:
                    continue
                if kind == 3 and tt == "combinational":
                    continue
                k = (
                    0
                    if tt.startswith("combinational")
                    else (
                        1
                        if tt in ["rising_edge", "falling_edge"]
                        else (
                            2
                            if tt.startswith(("setup", "recovery"))
                            else 3 if tt.startswith(("hold", "removal")) else -1
                        )
                    )
                )
                assert k >= 0, (name, tt)
                sense = {"positive_unate": 1, "negative_unate": -1, "non_unate": 0}[
                    prop(s, "timing_sense", "non_unate")
                ]
                tabs = (
                    ["cell_rise", "cell_fall", "rise_transition", "fall_transition"]
                    if k < 2
                    else ["rise_constraint", "fall_constraint"]
                )
                v = [f'A {k} {p} {prop(s,"related_pin")} {sense}']
                for t in tabs:
                    v.extend(table(s, t, templates))
                arr.append(" ".join(v))
        yield name, "\n".join(arr) + "\nE\n"


for corner in ("tt", "ss", "ff"):
    libs = [next((pkg / "nldm").glob("*__" + corner + "*.lib"))]
    data = dict((k, v) for l in libs for k, v in read(l, cells))
    assert set(data) == cells, cells - set(data)
    (out / (corner + ".libdata")).write_text("".join(data[k] for k in sorted(data)))
    print(corner, len(data))
