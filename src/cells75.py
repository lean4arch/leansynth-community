"""Read combinational pin directions and equations of the selected library."""

import re
from pathlib import Path
import cellcontext


def library(pkg):
    catalog = cellcontext.get()
    if catalog is not None:
        return catalog.gates
    lib = next((Path(pkg) / "nldm").glob("*tt*.lib"))
    db = {}
    for c in re.split(r'(?m)^    cell \("', lib.read_text())[1:]:
        name = c.split('"')[0]
        area = re.search(r"(?m)^        area :\s*([0-9.]+);", c)
        if (
            "three_state :" in c
            or not area
            or re.search(r"(?m)^        (?:ff|latch|statetable) ", c)
        ):
            continue
        i = []
        o = {}
        for p in re.split(r'(?m)^        pin \("', c)[1:]:
            k = p.split('"')[0]
            if 'direction : "input";' in p:
                i.append(k)
            if 'direction : "output";' in p:
                f = re.search(r'function : "([^"]+)";', p)
                if f:
                    o[k] = f[1].replace("!", "~")
        if (
            o
            and i
            and all(
                re.fullmatch(r"[A-Za-z0-9_ ()~&|^]+", f)
                and set(re.findall(r"[A-Za-z]\w*", f)) <= set(i)
                for f in o.values()
            )
        ):
            db[name] = (float(area[1]), tuple(i), o)
    return db


def models(db, used):
    for k in sorted(used):
        _, i, o = db[k]
        yield "module " + k + "(" + ",".join(
            ["input " + x for x in i] + ["output " + x for x in o]
        ) + ");"
        for x, f in o.items():
            yield "assign " + x + " = " + f + ";"
        yield "endmodule"
