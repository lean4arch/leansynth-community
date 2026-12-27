"""Compile single-clock block constraints.
Unimplemented selectors, clock relationships and exceptions are errors."""

from pathlib import Path as P
import subprocess as sp
import json
import math
import re
import hashlib


def require(b, msg):
    if not b:
        raise ValueError(str(msg))


def compile_sdc(src, out, period="", mask=31, top="block"):
    require(top == "block", "only block constraints are supported")
    src = P(src)
    out = P(out)
    out.mkdir(parents=True, exist_ok=True)
    r = sp.run(
        ["tclsh", P(__file__).with_name("read77.tcl"), src],
        capture_output=True,
        text=True,
        timeout=8,
        check=True,
    )
    clocks = {}
    values = {}
    overrides = {}
    names = ["native_clk"]

    def num(x):
        v = float(x)
        require(math.isfinite(v), x)
        return v

    def put(k, v):
        require(k not in values, "conflicting " + k)
        values[k] = num(v)

    def allclocks(t):
        return (
            t in ("@all_clocks:", "@get_clocks:*")
            or t.startswith("@get_clocks:")
            and set(t[12:].split()) == set(names)
        )

    def ports(key, amount, selector, default):
        if selector == default:
            return put(key, amount)
        require(selector.startswith("@get_ports:") and selector[11:].split(), selector)
        for name in selector[11:].split():
            require(
                re.fullmatch(r"[A-Za-z_][A-Za-z0-9_$]*(?:\[[0-9]+\])?", name) and name not in names,
                name,
            )
            obj = overrides.setdefault(name, {})
            require(key not in obj, (key, name))
            obj[key] = num(amount)
            require(key not in ("load", "input_slew") or obj[key] >= 0, (key, amount))

    for line in r.stdout.splitlines():
        op, *args = line.split(",")
        a = [bytes.fromhex(x).decode() for x in args]

        def opt(k):
            require(a.count(k) == 1, (op, k, a))
            j = a.index(k)
            del a[j]
            return a.pop(j)

        if op == "create_clock":
            p = num(opt("-period"))
            if "-waveform" in a:
                require(list(map(num, opt("-waveform").split())) == [0, p / 2], "expected {0 T/2}")
            t = opt("-name") if "-name" in a else a[0][11:]
            require(t in names and t not in clocks and p > 0 and not a, line)
            clocks[t] = p
        elif op in ("set_input_delay", "set_output_delay"):
            i = op == "set_input_delay"
            t = opt("-clock")
            require(
                t in (names[0], "@get_clocks:" + names[0])
                and len(a) == 3
                and a[0] in ("-max", "-min"),
                a,
            )
            ports(
                ("in_" if i else "out_") + a[0][1:],
                a[1],
                a[2],
                "@all_inputs:" if i else "@all_outputs:",
            )
        elif op == "set_clock_uncertainty":
            require(len(a) == 3 and a[0] in ("-setup", "-hold") and allclocks(a[2]), a)
            put(a[0][1:], a[1])
        elif op == "set_clock_transition":
            require(len(a) == 2 and allclocks(a[1]), a)
            put("clock_slew", a[0])
        elif op in ("set_load", "set_input_transition"):
            require(len(a) == 2, a)
            ports(
                "load" if op == "set_load" else "input_slew",
                a[0],
                a[1],
                "@all_outputs:" if op == "set_load" else "@all_inputs:",
            )
        elif op.startswith("set_max_"):
            require(len(a) == 2 and a[1] == "@current_design:" and num(a[0]) > 0, a)
            put(op[4:], a[0])
        else:
            raise ValueError(op)
    require(
        set(clocks) == set(names) and len(set(clocks.values())) == 1,
        "only synchronous equal-period clocks are supported",
    )
    values.setdefault("clock_slew", 0.0)
    for k in "setup hold clock_slew input_slew load in_min in_max out_min out_max".split():
        require(k in values, k + " is required")
        require(k.startswith(("in_", "out_")) or values[k] >= 0, k)
    for prefix in ("in_", "out_"):
        require(values[prefix + "min"] <= values[prefix + "max"], prefix)
    p = num(period or next(iter(clocks.values())))
    require(p > 0 and 0 <= mask <= 31, "period/mask")
    v = values
    for k, z in overrides.items():
        for pref in ["in_", "out_"]:
            require(z.get(pref + "min", v[pref + "min"]) <= z.get(pref + "max", v[pref + "max"]), k)

    def largest(k):
        return max([v[k]] + [q[k] for q in overrides.values() if k in q])

    io = max(0, largest("in_max")) + max(0, largest("out_max"))
    usable = p - v["setup"] - io
    # Tight IO budgets are legal. Preserve exact negative slack for STA.
    # Hierarchy score in ticks. Reserve part of the IO allowance on each side.
    ticks = max(1, round((usable + 0.5 * io) * 100))
    fields = "setup hold clock_slew input_slew load in_min in_max out_min out_max max_transition max_capacitance max_fanout".split()
    (out / "timing.params").write_text(
        " ".join(map(str, [p] + [v.get(k, 1e9) for k in fields])) + "\n"
    )
    with (out / "timing.params").open("a") as f:
        for pin, row in sorted(overrides.items()):
            for key, x in sorted(row.items()):
                print(pin, key, x, file=f)
    (out / "args77").write_text(f"{p} {ticks} {largest('load')} {mask} {int(bool(mask&16))}\n")
    record = dict(
        period=p,
        mask=mask,
        clocks=clocks,
        top=top,
        ticks=ticks,
        constraints=v,
        ports=overrides,
        source_sha=hashlib.sha256(src.read_bytes()).hexdigest(),
    )
    (out / "constraints.json").write_text(json.dumps(record, indent=2))
    lines = [f"create_clock -period {p} -name {t}" for t in names]
    ins = "[all_inputs]"
    lines += [f"set_clock_transition {v['clock_slew']} [all_clocks]"]
    for k in ["setup", "hold"]:
        lines += [f"set_clock_uncertainty -{k} {v[k]} [all_clocks]"]
    for label, obj, t in [("input", ins, "in_"), ("output", "[all_outputs]", "out_")]:
        for k in ["min", "max"]:
            lines += [f"set_{label}_delay -clock {names[0]} -{k} {v[t+k]} {obj}"]
    lines += [
        f"set_input_transition {v['input_slew']} {ins}",
        f"set_load {v['load']} [all_outputs]",
    ]
    for k in fields[9:]:
        if k in v:
            lines += [f"set_{k} {v[k]} [current_design]"]
    for pin, row in sorted(overrides.items()):
        for k, x in sorted(row.items()):
            obj = "[get_ports {" + pin + "}]"
            cmd = {"input_slew": "set_input_transition", "load": "set_load"}.get(k)
            if cmd is None:
                cmd = (
                    "set_"
                    + ("input" if k.startswith("in_") else "output")
                    + "_delay -clock "
                    + names[0]
                    + " -"
                    + k.split("_")[1]
                )
            lines.append(f"{cmd} {x} {obj}")
    (out / "applied.sdc").write_text("\n".join(lines) + "\n")
    return record
