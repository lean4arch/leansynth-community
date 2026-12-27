"""Budget, provenance and functional checks for the multi-structure search."""

import hashlib
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

import analysis90
import cutcheck
import portfolio
import techlib
import techmap
import techsnapshot

if __package__:
    from .test_techmap import logic_cell
else:
    from test_techmap import logic_cell


def network():
    # Three left-deep products with common, differently ordered factors.
    # All 15 positive AND nodes have users. Exhaustion needs just 256 vectors.
    ops, outputs = [], []
    for order in ((2, 4, 6, 3, 5, 7), (3, 7, 2, 6, 4, 8), (9, 5, 2, 4, 3, 7)):
        node = order[0]
        for pin in order[1:]:
            negative = 10 + len(ops)
            ops.extend(((node, pin), (negative, negative)))
            node = negative + 1
        outputs.append(node)
    header = f"8 3 {10 + len(ops)}\n" + " ".join(map(str, outputs)) + "\n"
    return header + "".join(f"{a} {b}\n" for a, b in ops)


def stage(db, inverter=True):
    # Subsequent runs only have access to the normalized snapshot.
    with TemporaryDirectory() as folder:
        views = {}
        for name, delay in (("first", 0.15), ("second", 0.24)):
            cells = logic_cell("UT", ["LEFT", "RIGHT"], "LEFT & RIGHT", delay)
            cells += logic_cell("VS", ["L", "R"], "!(L & R)", delay)
            if inverter:
                cells += logic_cell("WX", ["SRC"], "SRC'", delay)
            path = Path(folder) / f"{name}.lib"
            path.write_text('library(f) {time_unit:"1ns"; capacitive_load_unit(1,pf);' + cells + "}")
            views[name] = [path]
        techlib.write_native(techlib.load(views), db)
    return hashlib.sha256(db.read_bytes()).hexdigest()


class PortfolioSearch(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory(prefix="portfolio test ")
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.source = self.root / "nand.txt"
        self.source.write_text(network(), encoding="ascii")
        self.params = self.root / "timing.params"
        self.params.write_text("16 0.2 0.05 0 0.1 0.02 0 2 0 2 1e9 1e9 1e9\n")
        self.db = self.root / "library.db"
        self.store = self.root / "structures"

    def test_protected_prefix_and_refit_parent(self):
        digest = stage(self.db)
        snapshot = techsnapshot.load(self.db, digest)
        self.assertEqual(snapshot.corners, ("first", "second"))
        signature = portfolio.prepare(self.source, self.store, 48)
        graphs = portfolio.restore(self.source, self.store, signature)
        self.assertGreater(int(graphs[0][1].read_text().split()[2]), 12)
        self.assertGreater(len(graphs), 1)
        rows = portfolio.map_design(self.source, self.db, self.params, self.root / "trial", 48,
                                    graphs=graphs, snapshot=snapshot)
        self.assertEqual([r["step"] for r in rows], list(range(1, 49)))
        for r in rows:
            self.assertTrue(0 <= r["parent_step"] < r["step"])
        routes = {r["route"] for r in rows}
        self.assertTrue(routes.intersection(tag for tag, _ in graphs[1:]))
        self.assertTrue(any(tag.startswith("phase") for tag in routes))

        # Compare the complete protected trace including retained file hashes.
        prefix = [r for r in rows if r["route"] == "original"]
        self.assertGreaterEqual(len(prefix), 12)
        self.assertEqual(prefix, rows[:len(prefix)])
        direct = techmap.map_design(self.source, self.db, self.params, self.root / "direct", len(prefix))
        for a, b in zip(prefix, direct):
            for k in ("action", "operator", "parent_step", "sha256", "area", "worst", "drc", "hold"):
                self.assertEqual(a[k], b[k], k)
        refit = next(r for r in rows if r["route"] == "refit")
        self.assertGreater(refit["parent_step"], 0)
        parent = rows[refit["parent_step"] - 1]
        self.assertTrue(parent["path"])
        self.assertNotEqual(parent["route"], "refit")
        for k in ("area", "worst", "hold", "slack", "drc"):
            self.assertAlmostEqual(parent[k], refit[k], places=9)
        self.assertEqual(parent["sha256"], refit["sha256"])

        # Independent of any intermediate graph, evaluate every input pattern.
        ref = analysis90._nand(self.source)
        logic = {k: (v.inputs, v.outputs) for k, v in snapshot.cells.items()}
        count = 1 << len(ref.inputs)
        mask = (1 << count) - 1
        vectors = {key: sum(1 << i for i in range(count) if i & (1 << j))
                   for j, key in enumerate(ref.inputs)}
        expected = ref.simulate(vectors, mask)
        checked = set()
        for r in rows:
            if not r["path"]:
                continue
            net = Path(r["path"])
            self.assertEqual(hashlib.sha256(net.read_bytes()).hexdigest(), r["sha256"])
            mapped = analysis90._verilog(net, True, logic)
            self.assertEqual(ref.interface, mapped.interface)
            self.assertEqual(expected, mapped.simulate(vectors, mask))
            if r["route"] == "original":
                self.assertEqual(cutcheck.prove(ref, mapped), r["cuts_checked"])
            replay = techmap.retime(net, self.db, self.params, self.root)
            self.assertEqual([x["corner"] for x in replay["timing"]["corners"]], list(snapshot.corners))
            for k in ("area", "worst", "hold", "slack", "drc"):
                self.assertAlmostEqual(r[k], replay[k], places=9)
            checked.add(r["route"])
        self.assertTrue({"original", "refit"} <= checked)
        self.assertTrue(checked.intersection(tag for tag, _ in graphs[1:]))

    def test_unavailable_phase_budget_is_returned(self):
        # A tied NAND can invert, even if the phase solver has no unary inverter.
        stage(self.db, inverter=False)
        rows = portfolio.map_design(self.source, self.db, self.params, self.root / "trial",
                                    48, variant="no_compete")
        self.assertEqual(len(rows), 48)
        routes = {r["route"] for r in rows}
        self.assertIn("fallback", routes)
        self.assertFalse(any(t == "refit" or t.startswith("phase") for t in routes))
        self.assertTrue(any(r["path"] for r in rows))
        self.assertIsNone(portfolio.prepare(self.source, self.store, 1))
        self.assertFalse(self.store.exists())

    def test_cached_snapshots_reject_mutation(self):
        digest = stage(self.db)
        techsnapshot.load(self.db, digest)
        self.db.write_bytes(self.db.read_bytes() + b"\n")
        with self.assertRaisesRegex(ValueError, "fingerprint"):
            techsnapshot.load(self.db, digest)
        signature = portfolio.prepare(self.source, self.store, 48)
        graphs = portfolio.restore(self.source, self.store, signature)
        manifest = self.store / "portfolio.json"
        payload = manifest.read_bytes()
        manifest.write_bytes(payload + b" ")
        with self.assertRaisesRegex(ValueError, "manifest"):
            portfolio.restore(self.source, self.store, signature)
        manifest.write_bytes(payload)
        original = self.source.read_bytes()
        self.source.write_bytes(original + b"\n")
        with self.assertRaisesRegex(ValueError, "incompatible"):
            portfolio.restore(self.source, self.store, signature)
        self.source.write_bytes(original)
        graph = graphs[1][1]
        graph.write_bytes(graph.read_bytes() + b"\n")
        with self.assertRaisesRegex(ValueError, "proposal"):
            portfolio.restore(self.source, self.store, signature)

        # A newly signed manifest still cannot substitute an outside file.
        record = json.loads(payload)
        record["images"][1][1:] = ["../nand.txt", hashlib.sha256(original).hexdigest()]
        forged = json.dumps(record).encode()
        manifest.write_bytes(forged)
        with self.assertRaisesRegex(ValueError, "proposal"):
            portfolio.restore(self.source, self.store, hashlib.sha256(forged).hexdigest())


if __name__ == "__main__":
    unittest.main()
