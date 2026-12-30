"""Independent checks of the published, single-output-selection evidence."""
from pathlib import Path
import hashlib
import json
import math

ROOT = Path(__file__).resolve().parent


def check(sample, frontier_size):
    name = sample["experiment"]
    ni = sample["inputs"]
    n = 1 << ni
    assert sample["vectors"] == n and sample["version"] == "1.8.0"
    assert sample["steps"] == 48 and all(sample[k] for k in ("netlist", "truth", "source"))
    mask = (1 << n) - 1
    wires = [0, mask] + [(mask // ((1 << (1 << j)) + 1)) << (1 << j) for j in range(ni)]
    for table, *pins in sample["gates"]:
        assert len(pins) <= 6 and all(0 <= i < len(wires) for i in pins)
        levels = [mask if int(table, 16) & (1 << i) else 0 for i in range(1 << len(pins))]
        for arg in pins:
            levels = [(a & ~wires[arg]) | (b & wires[arg]) for a, b in zip(levels[::2], levels[1::2])]
        wires.append(levels[0])
    out = [wires[k].to_bytes(n // 8, "little") for k in sample["outputs"]]
    assert hashlib.sha256(b"".join(out)).hexdigest() == sample["truth"]
    if name in ("adder", "pareto"):
        for x in range(n):
            want = (x & 63) * (x >> 6) if name == "pareto" else (x & 255) + ((x >> 8) & 255) + (x >> 16)
            got = sum(((col[x >> 3] >> (x & 7)) & 1) << i for i, col in enumerate(out))
            assert got == want
    points = sample["points"]
    assert {p[0] for p in points} == set(sample["periods"])
    assert len(points) == len(set(map(tuple, points)))
    assert any(p[:3] == [sample["selected"], sample["area"], sample["worst"]] for p in points)
    pairs = set()
    for row in points:
        assert len(row) == 6 and all(math.isfinite(x) for x in row)
        _, area, delay, _, hold, drc = row
        if hold >= 0 and not drc:
            pairs.add((area, delay))
    edge = {p for p in pairs if not any(q != p and q[0] <= p[0] and q[1] <= p[1] for q in pairs)}
    assert len(edge) == frontier_size
    print(name, n, "vectors,", len(edge), "nondominated pairs")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Checks require assertions")
    for k, size in (("adder", 35), ("epfl", 20), ("pareto", 54)):
        obs = json.loads((ROOT / "data" / (k + ".json")).read_bytes())
        assert obs["experiment"] == k
        check(obs, size)
