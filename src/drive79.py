"""Local hold repair for primary input to output aliases."""

import re
from pack75 import cell, wire, prefix
from size75 import load, size


def holdfix(s):
    if prefix + "buf_1" not in load()[0]:
        return s, 0
    # Explicit hold pads only on PI-to-PO aliases. Clock skew and constraints
    # remain unchanged. Reserve all existing net and cell indices.
    wires = {
        m.group(1)
        for m in re.finditer(
            r"(?m)^\s*assign (__leaneda_w\d+) = (?!__leaneda_w)\w+(?:\[\d+\])?;", s
        )
        if "1'b" not in m[0]
    }
    n = max(map(int, re.findall(r"__leaneda_w(?:cell)?(\d+)", s))) + 1
    pads = []

    def subst(m):
        if m[2] not in wires:
            return m[0]
        j = n + len(pads)
        new = wire + str(j)
        pads.append(f"  wire {new};\n  {prefix}buf_1 __leaneda_wcell{j} (.X({new}), .A({m[2]}));")
        return m[1] + new + ";"

    s = re.sub(r"(?m)^([ \t]*assign (?!__leaneda_w)\S+ = )(__leaneda_w\d+);", subst, s)
    if pads:
        i = s.find("\n  " + prefix)
        assert i > 0
        s = s[:i] + "\n" + "\n".join(pads) + s[i:]
    return s, len(pads)
