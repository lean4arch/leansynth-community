"""Independently replay local derivations and regenerate each cut-based image.

Usage: python3 -B tools/replay_theorem.py PROJECT [--period-index N]
Also reruns the project's end-to-end combinational miter on request. A local
certificate says nothing about later technology mapping or sequential state.
"""
from argparse import ArgumentParser
import csv
import hashlib
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
from theorem_flow import digest, load_rules, validate_cut, aig, _shape, _rebuild, _cost
from theorem_word import rewrite


def check(ok, what):
    if not ok:
        raise ValueError("theorem replay failed: " + what)


def read(f):
    return json.loads(f.read_bytes())


def replay_file(src, report, *, rtl=None):
    db = read(ROOT / "src/theorem_rules.json")
    rules = load_rules()
    check(report["schema"] in (1, 2) and report["rules_sha256"] == db["payload_sha256"], "rule library")
    check(report["nand_sha256"] == digest(src), "source image")
    head, pis, original, outputs = aig.read(src)
    shapes = {_shape(original, outputs)}
    images, checked, goals = {}, 0, set()
    if report["word"]:
        r = report["word"]
        check(rtl is not None and r["source_sha256"] == digest(rtl), "RTL origin")
        text, evidence = rewrite(rtl.read_text(encoding="utf8"), db["word_rules"])
        check(evidence == r["edits"] and bool(evidence), "word binding")
        with TemporaryDirectory() as tmp:
            revised = Path(tmp) / "candidate.sv"
            revised.write_text(text, encoding="utf8", newline="\n")
            check(digest(revised) == r["rewritten_sha256"], "word emission")
        if r["status"] == "pass":
            check(r["proof"]["status"] == "pass", "word miter record")
            images["word"] = r["image_sha256"]
    if report["schema"] == 2:
        from guided17 import structures
        plans = []
        if report["prepared"] and report["disable"] != "word" and rtl and rtl.is_file():
            plans = structures(rtl.read_text(encoding="utf8"), report["top"], report["theorem"])
        check(len(plans) == len(report["structures"]), "RTL plan count")
        for i, (plan, r) in enumerate(zip(plans, report["structures"])):
            label = "rtl" + str(i)
            check(r["label"] == label and r["source_sha256"] == digest(rtl), "RTL binding")
            check(r["kind"] == plan["kind"] and r["evidence"] == json.loads(json.dumps(plan["evidence"])),
                  "RTL derivation")
            check(r["rewritten_sha256"] == hashlib.sha256(plan["text"].encode()).hexdigest(), "RTL text")
            check(r["status"] in ("pass", "rejected") and
                  (r["status"] == "pass") == (r.get("proof", {}).get("status") == "pass"), "RTL proof")
            if r["status"] == "pass":
                images[label] = r["image_sha256"]
    for record in report["windows"]:
        goal = record["goal"]
        check(goal in {"area", "delay"} and goal not in goals, "duplicate or unknown objective")
        goals.add(goal)
        replacements = {}
        for cut in record["cuts"]:
            check(cut["node"] not in replacements, "duplicate root")
            check(cut["proof"]["basic"] == (report["disable"] == "compiler"), "rule domain")
            validate_cut(original, cut, rules)
            replacements[cut["node"]] = cut
            checked += 1
        check(_shape(original, outputs) == record["source_shape"], "reference topology")
        g, outs = _rebuild(original, outputs, replacements)
        shape, cost = _shape(g, outs), _cost(g, outs)
        check(shape == record["shape"] and cost == (record["gates"], record["depth"]), "rewritten topology")
        status = "identical" if shape in shapes else ("trivial" if not cost[0] else "available")
        check(record["status"] == status, "eligibility")
        if status == "available":
            shapes.add(shape)
            with TemporaryDirectory() as tmp:
                path = Path(tmp) / "rewritten.v"
                aig.emit(path, head, pis, g, outs)
                check(digest(path) == record["image_sha256"], "NAND image")
                images[goal] = digest(path)
    for action in report["actions"]:
        key = action["arm"].removeprefix("theorem_")
        check(action["arm"] == "theorem_" + key and images.pop(key, None) == action["image"],
              "decision has no proved image")
    check(checked == report["stats"].get("replayed", 0), "proof count")
    check(len(report["actions"]) == report["stats"]["actions"], "decision count")
    return checked


def replay_project(folder, index, verify=False):
    run = folder / "runs" / f"p{index}"
    design = folder / "design"
    cfg = read(folder / "checkpoints/project.json")
    info, report = read(run / "summary.json"), read(run / "theorem.json")
    stamp = read(folder / "checkpoints" / f"p{index}.json")["files"]
    check(stamp["theorem.json"] == info["theorem_sha256"] == digest(run / "theorem.json"),
          "certificate digest")
    check(report["selected"] == info["output_sha256"] == digest(run / "mapped.v"), "winner")
    check(report["theorem"] == cfg["theorem"] and report["disable"] == cfg["theorem_disable"],
          "search settings")
    check(report["period"] == info["period_ns"], "clock")
    check(stamp["schedule.csv"] == digest(run / "schedule.csv"), "schedule digest")
    with (run / "schedule.csv").open() as fp:
        trace = list(csv.DictReader(fp))
    check(report["budget_used"] == len(trace) == info["executed"] <= cfg["steps"], "budget")
    issued = []
    for step, row in enumerate(trace, 1):
        check(0 <= int(row["added"]) <= 3, "per-decision budget")
        if row.get("theorem_arm"):
            check(report.get("protected") and not row["arm"].startswith("theorem_"), "protected decision")
            check(0 <= int(row["native_added"]) < 3 and int(row["theorem_added"]) in (0, 1)
                  and int(row["added"]) == int(row["native_added"]) + int(row["theorem_added"]),
                  "vacant position")
            issued.append((step, row["theorem_arm"], row["theorem_parent"]))
        elif row["arm"].startswith("theorem_"):
            check(not report.get("protected"), "displaced decision")
            issued.append((step, row["arm"], row["parent"]))
    check(issued == [(r["step"], r["arm"], r["parent"]) for r in report["actions"]], "schedule")
    count = replay_file(design / cfg["nand"], report,
                        rtl=None if cfg.get("binding_sha256") else design / "source.sv")
    nrtl = 0
    for plan in report.get("structures", []):
        from analysis90 import _verilog
        from proof_sweep import verify_detailed
        path = run / "quality/theorem" / plan["label"]
        check(digest(path / "candidate.sv") == plan["rewritten_sha256"], "RTL artifact")
        if plan["status"] == "pass":
            image = path / "native/reference_nand.v"
            check(digest(image) == plan["image_sha256"], "RTL image")
            proof = verify_detailed(_verilog(design / cfg["nand"], False), _verilog(image, False))
            check(proof["status"] == "pass", "RTL miter")
            nrtl += 1
    word = report["word"]
    if word and word["status"] == "pass":
        from analysis90 import _verilog
        from proof_sweep import verify_detailed
        image = run / "quality/theorem/word/native/reference_nand.v"
        check(digest(image) == word["image_sha256"], "word image")
        proof = verify_detailed(_verilog(design / cfg["nand"], False), _verilog(image, False))
        check(proof["status"] == "pass", "word miter")
    result = dict(index=index, replayed=count, decisions=len(issued), structures_checked=nrtl,
                  word_checked=bool(word and word["status"] == "pass"))
    if verify:
        from analysis90 import verify as verify_image
        check(digest(folder / "mapped.v") == report["selected"],
              "chosen project netlist does not match this period")
        proof = verify_image(folder)
        check(proof["status"] == "pass", "mapped miter")
        result["mapped"] = proof["method"]
    return result


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("project", type=Path)
    parser.add_argument("--period-index", type=int, default=0)
    parser.add_argument("--verify", action="store_true", help="also verify the selected mapped image")
    args = parser.parse_args()
    print(json.dumps(replay_project(args.project, args.period_index, args.verify)))
