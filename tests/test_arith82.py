"""Signed heaps and mutation tests using only synthetic, exhaustive truth tables."""

from copy import deepcopy
from pathlib import Path
from tempfile import TemporaryDirectory
import random
import unittest

if __package__:
    from . import arith82 as ar, checkarith82 as proof
else:
    import arith82 as ar
    import checkarith82 as proof


def toy(path, seed, tap=False):
    """Emit a randomly phased chain of counters with multiple rows of operands."""
    rng = random.Random(seed)
    n = 7
    rows = []
    outputs = []
    nxt = n + 2

    def emit(kind, inputs):
        nonlocal nxt
        count = 2 if kind in ("ha", "fa") else 1
        out = list(range(nxt, nxt + count))
        nxt += count
        rows.append((kind, inputs, out))
        return out

    def phase(x, p):
        z, s = x
        return emit("inv", [z])[0] if p ^ s else z

    def add(items):
        p = rng.randrange(2)
        pins = [phase(t, p) for t in items]
        z, w = emit("fa" if len(items) == 3 else "ha", pins)
        return (z, p), (w, p)

    carry = []
    for w in range(22):
        available = carry + [
            (rng.randrange(2, n + 2), rng.randrange(2)) for j in range(4 if w < 9 else 2)
        ]
        carry = []
        while len(available) > 1:
            nr = 3 if len(available) >= 3 else 2
            first = available[:nr]
            total, nextcol = add(first)
            available = available[nr:] + [total]
            carry.append(nextcol)
        outputs.append(available[0][0])
        if tap and w in (3, 7, 14):
            outputs.append(carry[0][0])
    while len(carry) > 1:
        available, carry = carry, []
        while len(available) > 1:
            total, nextcol = add(available[:3])
            available = available[3:] + [total]
            carry.append(nextcol)
        outputs.append(available[0][0])
    outputs.append(carry[0][0])
    pi = [f"x{i}" for i in range(n)]
    po = [f"o{i}" for i in range(len(outputs))]
    text = ["module toy(" + ", ".join(pi + po) + ");"]
    text.extend("  input " + x + ";" for x in pi)
    text.extend("  output " + x + ";" for x in po)
    wire = ar.wire
    text.extend(f"  wire {wire}{i};" for i in range(nxt))
    text.extend(f"  assign {wire}{i} = 1'b{i};" for i in range(2))
    text.extend(f"  assign {wire}{i} = {x};" for i, x in enumerate(pi, 2))
    for j, (kind, inputs, out) in enumerate(rows):
        args = list(zip(("A", "B", "CIN"), inputs))
        args.extend(zip(("SUM", "COUT") if len(out) == 2 else ("Y",), out))
        pins = ", ".join(f".{p}({wire}{x})" for p, x in args)
        text.append(f"  {ar.prefix}{kind}_1 __leaneda_toy{j} ({pins});")
    text.extend(f"  assign {x} = {wire}{u};" for x, u in zip(po, outputs))
    path.write_text("\n".join([*text, "endmodule", ""]))


def simulate(net):
    values = {0: 0, 1: (1 << 128) - 1}
    for i in range(7):
        values[i + 2] = sum(((j >> i) & 1) << j for j in range(128))
    mask = values[1]
    _, expr, _, _, _, table = ar.tech()
    for i in net.order:
        k, a, b = net.ops[i]
        t = [values[x] for x in a]
        if len(b) == 2:
            x, y, z = t + [0] * (3 - len(t))
            values[b[0]] = x ^ y ^ z
            values[b[1]] = x & y | y & z | x & z
        else:
            values[b[0]] = table(expr[k], t) & mask
    return {p: values[x] for p, x in net.outputs.items()}


class SignedHeaps(unittest.TestCase):
    def case(self, root, seed, tap):
        toy(root / "in.v", seed, tap)
        old = ar.Image(root / "in.v")
        expected = simulate(old)
        regions, _ = ar.plan(old, minimum=4)
        self.assertTrue(regions)
        count = 0
        for tag, plans in ar.candidates(old, regions):
            ar.render(old, plans, root / "out.v")
            new = ar.Image(root / "out.v")
            cert = dict(words=[p.certificate() for p in plans])
            stats = proof.verify_words(old, new, cert)
            self.assertEqual(simulate(new), expected)
            self.assertGreater(stats["assignments"], 0)
            count += 1
        self.assertGreater(count, 0)
        return old, new, cert

    def test_exhaustive(self):
        with TemporaryDirectory() as root:
            for seed in range(10):
                self.case(Path(root), seed, bool(seed % 2))

    def test_mutations(self):
        with TemporaryDirectory() as root:
            path = Path(root)
            old, new, cert = self.case(path, 82, False)
            wrong = deepcopy(cert)
            i, w, p = wrong["words"][0]["weights"][0]
            wrong["words"][0]["weights"][0] = (i, w + 1, p)
            with self.assertRaises(ValueError):
                proof.verify_words(old, new, wrong)
            wrong = deepcopy(cert)
            step = next(s for s in wrong["words"][0]["steps"] if "outputs" in s)
            step["outputs"][0] ^= 1
            with self.assertRaises(ValueError):
                proof.verify_words(old, new, wrong)
            image = (path / "out.v").read_text()
            bad = image.replace("__xor2_", "__xnor2_", 1)
            if bad == image:
                bad = image.replace("__inv_1", "__buf_1", 1).replace(".Y(", ".X(", 1)
            self.assertNotEqual(image, bad)
            (path / "bad.v").write_text(bad)
            with self.assertRaises((ValueError, KeyError)):
                proof.verify_words(old, ar.Image(path / "bad.v"), cert)
