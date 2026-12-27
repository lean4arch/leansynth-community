"""Rebuild every comparison from the retained common-observer measurements."""
from pathlib import Path
import csv
import math
import frontier

HERE = Path(__file__).resolve().parent


def check(ok):
    if not ok:
        raise ValueError("Invalid observation or mismatched public frontier")


def main():
    with (HERE / "sta_epfl.csv").open(encoding="utf-8", newline="") as f:
        rows = list(csv.DictReader(f))
    check(len(rows) == 1085)
    check(all(r["tool"] in ("full", "yosys") and r["suite"] == "epfl"
              and r["library"] in frontier.LIBS for r in rows))
    groups = frontier.idx(rows)
    for (suite, lib, design, tool), targets in groups.items():
        if tool == "full":
            check(len(targets) == len(frontier.GRID))
        for period, row in targets.items():
            check(row["input_sha256"] == groups[suite, lib, design, "full"][period]["input_sha256"])
    profiles, caps, points = frontier.compare(rows)
    for table, values in (("paired", profiles), ("caps", caps), ("pareto", points)):
        check(frontier.encode(values).encode() == (HERE / (table + ".csv")).read_bytes())
    check(len(profiles) == 80 and len(caps) == 80)
    summary = next(s for s in frontier.paired(profiles)
                   if s["suite"] == s["library"] == "all" and s["reference"] == "yosys")
    check((summary["full_timing"], summary["reference_timing"]) == (303, 295))
    check(math.isclose(summary["delay_gmean_pct"], -9.94571))
    check(math.isclose(summary["area_gmean_pct"], 37.60414))
    print("Verified 1,085 observations and 80 complete paired curves in five libraries.")


if __name__ == "__main__":
    main()
