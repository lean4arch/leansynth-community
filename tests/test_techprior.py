"""Check transfer-policy training without native builds or bundled technology data."""

import hashlib
import json
from pathlib import Path
import tempfile
import unittest

import techprior


def _hash(data):
    return hashlib.sha256(data).hexdigest()


class TransferPrior(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.base = Path(self.tmp.name)

    def sample(self, label, graph=b"input", tech=b"lib", period=1, scores=(0.5, 0., -0.5)):
        out = self.base / label
        out.mkdir()
        schedule = ("step,arm,reward\n" +
                    "".join(f"{i},{k},{v}\n" for i, (k, v) in
                            enumerate(zip(techprior.ARMS, scores), 1))).encode()
        summary = dict(technology_sha256=_hash(tech), input_sha256=_hash(graph),
                       schedule_sha256=_hash(schedule), period_ns=period,
                       output_sha256=_hash(b"mapped"), executed=len(scores))
        (out / "schedule.csv").write_bytes(schedule)
        (out / "mapped.v").write_bytes(b"mapped")
        (out / "summary.json").write_text(json.dumps(summary), encoding="utf-8")
        return out

    def test_imports_consume_steps_without_training_a_cover_arm(self):
        run = self.sample("native")
        expected = techprior._run(run)
        for tag, action in (("refit", "balanced"), ("phase0.original", "imported")):
            data = ("step,arm,reward,route\n1,area,0.5,original\n2,balanced,0,original\n"
                    f"3,{action},1,{tag}\n4,speed,-0.5,original\n").encode()
            (run / "schedule.csv").write_bytes(data)
            summary = run / "summary.json"
            record = json.loads(summary.read_bytes())
            record.update(schedule_sha256=_hash(data), executed=4)
            summary.write_text(json.dumps(record), encoding="utf-8")
            self.assertEqual(techprior._run(run), expected)
            record["executed"] = 3
            summary.write_text(json.dumps(record), encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "budget"):
                techprior._run(run)

    def test_transfer(self):
        a = self.sample("private-label-1")
        b = self.sample("private-label-2", tech=b"other library")
        out = self.base / "model"
        fields = techprior.train(out, [a, b])
        self.assertEqual(techprior.load(out), fields)
        with self.assertRaisesRegex(ValueError, "model has changed"):
            techprior.policy(out, techprior.ARMS, "0" * 64)
        self.assertGreater(fields["area"], fields["speed"])
        self.assertEqual(fields["compact"], 0)
        self.assertEqual(techprior.policy(None, techprior.ARMS), [0.] * 6)
        self.assertEqual(techprior.policy(out, ["speed", "area"]), [fields["speed"], fields["area"]])
        raw = (out / "policy.json").read_bytes()
        self.assertEqual(techprior.digest(out), _hash(raw))
        self.assertNotIn(b"private-label", raw)
        self.assertNotIn(_hash(b"input").encode(), raw)
        self.assertNotIn(_hash(b"other library").encode(), raw)
        other = self.base / "reversed"
        techprior.train(other, [b, a])
        self.assertEqual(techprior.digest(out), techprior.digest(other))
        with self.assertRaises(FileExistsError):
            techprior.train(out, [b, a])

    def test_equal_technology_weight(self):
        sweep = [self.sample(f"p{p}", period=p) for p in range(1, 7)]
        other = self.sample("one", tech=b"alt", scores=(-0.5, 0., 0.5))
        prior = techprior.train(self.base / "fit", [*sweep, other])
        self.assertAlmostEqual(prior["area"], 0.)
        self.assertAlmostEqual(prior["speed"], 0.)
        with self.assertRaisesRegex(ValueError, "two distinct"):
            techprior.train(self.base / "invalid", sweep)
        with self.assertRaisesRegex(ValueError, "duplicate"):
            techprior.train(self.base / "invalid", [other, other])

    def test_reject_corrupt_observations(self):
        a = self.sample("a")
        b = self.sample("b", graph=b"second")
        out = self.base / "learnt"
        techprior.train(out, [a, b])
        model = out / "policy.json"
        obj = json.loads(model.read_bytes())
        obj["weights"]["balanced"] = 0.99
        model.write_text(json.dumps(obj), encoding="utf-8")
        with self.assertRaisesRegex(ValueError, "checksum"):
            techprior.load(out)
        (a / "schedule.csv").write_bytes(b"step,arm,reward\n1,speed,1\n")
        with self.assertRaisesRegex(ValueError, "schedule digest"):
            techprior.train(self.base / "invalid", [a, b])
        (b / "mapped.v").write_bytes(b"changed")
        with self.assertRaisesRegex(ValueError, "netlist digest"):
            techprior.train(self.base / "invalid", [b, a])
        for i, value in enumerate(["nan", "inf", 1.5]):
            bad = self.sample("bad-" + str(i), scores=[value, 0.5])
            with self.assertRaisesRegex(ValueError, "finite normalized"):
                techprior.train(self.base / "invalid", [bad, a])

    def test_project_training_validates_staged_artifacts(self):
        design = self.base / "project/design"
        design.mkdir(parents=True)
        (self.base / "project/runs").mkdir()
        run = self.sample("project/runs/p0")
        (design / "nand.txt").write_bytes(b"input")
        (design / "constraints.sdc").write_bytes(b"sdc")
        (design / "library.db").write_bytes(b"cells")
        (design / "logic.json").write_bytes(b"{}")
        record = dict(name="test", digest=_hash(b"lib"), corners=["typical"])
        raw = json.dumps(record).encode()
        (design / "technology.json").write_bytes(raw)
        summary = run / "summary.json"
        meta = json.loads(summary.read_bytes())
        meta.update(technology="test", corner_order=["typical"],
                    sdc_sha256=_hash(b"sdc"), library_sha256=_hash(b"cells"),
                    logic_sha256=_hash(b"{}"), technology_record_sha256=_hash(raw))
        summary.write_bytes(json.dumps(meta).encode())
        other = self.sample("other", tech=b"other")
        techprior.train(self.base / "valid", [run, other])
        for key in ("constraints.sdc", "nand.txt", "library.db", "technology.json", "logic.json"):
            path = design / key
            data = path.read_bytes()
            path.write_bytes(data + b"changed")
            with self.subTest(key=key), self.assertRaises(ValueError):
                techprior.train(self.base / "invalid", [run, other])
            path.write_bytes(data)


if __name__ == "__main__":
    unittest.main()
