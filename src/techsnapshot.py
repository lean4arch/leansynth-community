"""Restore the phase mapper's library from the same staged NLDM snapshot as STA.

No external Liberty paths are opened when resuming an existing project.
"""
from functools import lru_cache
from hashlib import sha256
from pathlib import Path
import io
from techlib import Arc, Cell, Table, Technology, View


def _table(line):
    nx, ny, *values = line.split()
    i, j = int(nx), int(ny)
    if i <= 0 or j <= 0 or len(values) != i+j+i*j:
        raise ValueError("inconsistent NLDM table")
    a = tuple(map(float, values))
    return Table(a[:i], a[i:i+j], a[i+j:])


@lru_cache(maxsize=3)
def _restore(payload, digest):
    lines = io.BytesIO(payload)
    count, rows = map(int, next(lines).split())
    corners = tuple(next(lines).decode("ascii").split())
    if not count or len(set(corners)) != count or len(corners) != count:
        raise ValueError("invalid corner names")
    groups = {}
    for _ in range(rows):
        name, area, n, *pins = next(lines).decode("ascii").split()
        n = int(n)
        inputs, output, truth = tuple(pins[:-2]), pins[-2], int(pins[-1])
        if not 1 <= n <= 6 or len(inputs) != n:
            raise ValueError("invalid staged pin count")
        if name not in groups:
            groups[name] = (float(area), inputs, {}, {c: [{}, {}, {}, {}, []] for c in corners})
        a, order, outputs, views = groups[name]
        if order != inputs or a != float(area) or output in outputs:
            raise ValueError("inconsistent multi-output cell")
        outputs[output] = truth
        for c in corners:
            caps, loads, slews, fans, arcs = views[c]
            *cap, load, slew, fan, na = next(lines).split()
            pin_caps = dict(zip(inputs, map(float, cap)))
            if len(cap) != n or caps and caps != pin_caps:
                raise ValueError("inconsistent pin capacitance")
            caps.update(pin_caps)
            loads[output], slews[output], fans[output] = map(float, (load, slew, fan))
            for _ in range(int(na)):
                i, sense = map(int, next(lines).split())
                if not 0 <= i < n:
                    raise ValueError("invalid timing pin")
                arcs.append(Arc(inputs[i], output, sense, *[_table(next(lines)) for _ in range(4)]))
    if lines.read().strip():
        raise ValueError("trailing staged cell data")
    cells = {}
    for name, (area, inputs, outputs, views) in groups.items():
        cells[name] = Cell(name, area, inputs, outputs,
                           {c: View(*v[:-1], tuple(v[-1])) for c, v in views.items()})
    return Technology(corners, cells, digest, {}, {})


def load(path, expected=None):
    payload = Path(path).read_bytes()
    digest = sha256(payload).hexdigest()
    if expected and digest != expected:
        raise ValueError("staged technology fingerprint changed")
    try:
        return _restore(payload, digest)
    except (IndexError, StopIteration) as exc:
        raise ValueError("truncated technology snapshot") from exc
