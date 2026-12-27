"""Positive replays and negative netlist mutations, independent of workloads."""

from pathlib import Path
from tempfile import TemporaryDirectory
import json
import unittest

if __package__:
    from . import ledger81 as checker
else:
    import ledger81 as checker


def write(path, n, args, outputs, rows):
    w = checker.wire
    pi = [f"a{i}" for i in range(n)]
    po = [f"y{i}" for i in range(len(outputs))]
    lines = ["module toy(" + ", ".join(pi + po) + ");"]
    lines.extend("  input " + p + ";" for p in pi)
    lines.extend("  output " + p + ";" for p in po)
    head = lines.copy()
    labels = {0, 1, *args, *outputs}
    for k, conn in rows:
        labels.update(conn.values())
    lines.extend(f"  wire {w}{i};" for i in sorted(labels))
    lines.extend(f"  assign {w}{i} = 1'b{i};" for i in range(2))
    lines.extend(f"  assign {w}{i} = {p};" for p, i in zip(pi, args))
    for j, (k, conn) in enumerate(rows):
        text = ", ".join(f".{p}({w}{x})" for p, x in conn.items())
        lines.append(f"  {checker.prefix}{k}_1 __leaneda_wcell{j} ({text});")
    lines.extend(f"  assign {p} = {w}{i};" for p, i in zip(po, outputs))
    lines.append("endmodule")
    path.write_text("\n".join(lines) + "\n")
    return head, pi, po


class Replay(unittest.TestCase):
    def test_half_adder_and_bad_output(self):
        with TemporaryDirectory() as tmp:
            p = Path(tmp)
            g = checker.c.cone81.w.Graph(2)
            a, b = 2, 4
            total = g.join(g.join(a, b ^ 1) ^ 1, g.join(a ^ 1, b) ^ 1) ^ 1
            carry = g.join(a, b)
            tile = [((a, b), total, carry)]
            head, pi, po = write(
                p / "net.v", 2, [2, 4], [6, 8], [("ha", dict(A=2, B=4, SUM=6, COUT=8))]
            )
            checker.c.cone81.w.write_native(p / "ref.v", head, pi, list(zip(po, [total, carry])), g)
            self.assertEqual(checker.verify_counter(p / "ref.v", p / "net.v", tile)["ha"], 1)
            write(p / "net.v", 2, [2, 4], [8, 6], [("ha", dict(A=2, B=4, SUM=6, COUT=8))])
            with self.assertRaises(ValueError):
                checker.verify_counter(p / "ref.v", p / "net.v", tile)

    def test_signed_blocks_and_forged_digest(self):
        with TemporaryDirectory() as tmp:
            p = Path(tmp)
            rows = []
            outputs = []
            z = 2
            nxt = 60
            for i in range(21):
                if i % 3 == 2:
                    rows.append(("inv", dict(A=z, Y=nxt)))
                    z = nxt
                    nxt += 1
                rows.append(("fa", dict(A=3 + 2 * i, B=4 + 2 * i, CIN=z, SUM=nxt, COUT=nxt + 1)))
                z = nxt + 1
                outputs.extend([nxt, z])
                nxt += 2
            write(p / "base.v", 43, list(range(2, 45)), outputs, rows)
            results = checker.sk.run(p / "base.v", p, 0.02)
            self.assertEqual(set(results), {"Look8", "Look6"})
            for name in results:
                d = p / name
                self.assertGreater(checker.lookahead(p / "base.v", d)["blocks"], 0)
                f = d / "net.v"
                f.write_text(f.read_text().replace("__xor2_", "__xnor2_", 1))
                manifest = d / "certificate.json"
                data = json.loads(manifest.read_text())
                data["result"] = checker.sk.sha(f)
                manifest.write_text(json.dumps(data))
                with self.assertRaises(ValueError):
                    checker.lookahead(p / "base.v", d)
