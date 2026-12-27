"""Audit all published EPFL data and recompute the ablation comparisons in memory."""

import csv
import hashlib
from itertools import product
import math
from pathlib import Path
import re
from statistics import geometric_mean

HERE = Path(__file__).resolve().parent
PERIODS = (8, 12, 16, 20, 32, 64)
VARIANTS = ("full", "no_critical", "no_compete", "no_both")
SDC = "9030c854bd5db9d9e24632889c803f9522b638ebdbea70feb9ab8ab7b5060937"
NUM = r"[+-]?(?:\d+(?:\.\d*)?|\.\d+)(?:[Ee][+-]?\d+)?"


def check(ok, message):
    if not ok:
        raise ValueError(message)


def rows(name):
    with (HERE / (name + ".csv")).open(encoding="utf-8", newline="") as stream:
        data = list(csv.DictReader(stream))
    for i, row in enumerate(data, 2):
        for k, v in row.items():
            check(k and v is not None, (name, i, k))
            if k.endswith("_sha256"):
                if name == "ablation" and row["closed"] == "0":
                    check(not v, (name, i, k))
                else:
                    check(re.fullmatch("[a-f0-9]{64}", v), (name, i, k))
            elif k not in {"design", "variant", "family", "metric", "other"}:
                if (
                    name == "ablation"
                    and k in ("best_area_um2", "worst_ns")
                    and row["closed"] == "0"
                ):
                    check(not v, (name, i, k))
                else:
                    check(re.fullmatch(NUM, v) and math.isfinite(float(v)), (name, i, k))
    return data


def index(name, fn, expected):
    table = {}
    for row in rows(name):
        key = fn(row)
        check(key not in table, ("Repeated key", name, key))
        table[key] = row
    check(set(table) == set(expected), ("Incomplete grid", name))
    return table


def fronts(name, fn, expected):
    result = {k: [] for k in expected}
    for row in rows(name):
        group = result[fn(row)]
        check(float(row["area_um2"]) > 0 and float(row["worst_ns"]) > 0, ("Sign", row))
        if group:
            check(
                float(group[-1]["area_um2"]) < float(row["area_um2"])
                and float(group[-1]["worst_ns"]) > float(row["worst_ns"]),
                ("Dominated point", row),
            )
        group.append(row)
    check(all(result.values()), ("Empty frontier", name))
    return result


def close(a, b):
    return math.isclose(float(a), float(b), rel_tol=1e-10, abs_tol=1e-7)


def timing(row):
    check(
        close(float(row["period_ns"]) - 4.2 - float(row["worst_ns"]), row["setup_slack_ns"]),
        ("Setup", row),
    )
    check(
        float(row["hold_slack_ns"]) >= 0 and float(row["electrical_violations"]) == 0,
        ("Hold or electrical", row),
    )


def audit_reference(designs):
    lookup = lambda r: (r["design"], int(r["period_ns"]))
    grid = list(product(designs, PERIODS))
    runs = index("runs", lookup, grid)
    curves = fronts("frontier", lookup, grid)
    closed = 0
    for key, r in runs.items():
        check(
            r["sdc_sha256"] == SDC and r["input_sha256"] == designs[key[0]]["nand_sha256"],
            ("Inputs", key),
        )
        check(
            r["budget"] == r["executed"] == "48"
            and int(r["candidates"])
            >= int(r["unique_nets"])
            >= int(r["frontier_size"])
            == len(curves[key]),
            ("Work", key),
        )
        parts = [float(r["tt_" + k + "_W"]) for k in ("internal", "switching", "leakage")]
        check(
            min(parts) >= 0
            and sum(parts) > 0
            and math.isclose(sum(parts), float(r["tt_total_W"]), rel_tol=1e-6),
            ("Power", key),
        )
        timing(r)
        check(int(r["closed"]) == int(float(r["setup_slack_ns"]) >= 0), ("Closure", key))
        closed += int(r["closed"])
        matches = []
        for p in curves[key]:
            timing(p)
            check(
                max(float(p[t + "_ns"]) for t in ("ss", "tt", "ff")) == float(p["worst_ns"])
                and min(float(p[t + "_hold_ns"]) for t in ("ss", "tt", "ff"))
                == float(p["hold_slack_ns"]),
                ("Corners", key, p["output_sha256"]),
            )
            if p["output_sha256"] == r["output_sha256"]:
                matches.append(p)
        check(
            len(matches) == 1
            and all(
                close(r[k], matches[0][k])
                for k in ("area_um2", "worst_ns", "setup_slack_ns", "hold_slack_ns")
            ),
            ("Selected output", key),
        )
    count = sum(map(len, curves.values()))
    check(closed == 77 and count == 3064, "Reference closure or frontier count changed")
    print(f"Single-period runs: {len(runs)}, closed: {closed}, frontier points: {count}")


def audit_ablations(designs):
    curves = fronts(
        "ablation_frontier", lambda r: (r["design"], r["variant"]), product(designs, VARIANTS)
    )
    grid = index(
        "ablation",
        lambda r: (r["design"], int(r["period_ns"]), r["variant"]),
        product(designs, PERIODS, VARIANTS),
    )
    for (d, t, v), r in grid.items():
        check(
            r["shared_steps"] == "48" and close(t - 4.2, r["delay_limit_ns"]), ("Budget", d, t, v)
        )
        chosen = next((p for p in curves[d, v] if float(p["worst_ns"]) <= t - 4.2 + 1e-6), None)
        check(int(r["closed"]) == int(chosen is not None), ("Feasibility", d, t, v))
        if chosen:
            check(
                r["output_sha256"] == chosen["output_sha256"]
                and close(chosen["area_um2"], r["best_area_um2"])
                and close(chosen["worst_ns"], r["worst_ns"]),
                ("Ablation choice", d, t, v),
            )
    count = sum(map(len, curves.values()))
    check(
        count == 2374
        and all(int(p["source_period_ns"]) in PERIODS for group in curves.values() for p in group),
        "Ablation frontier count or period",
    )
    summary = index(
        "ablation_summary",
        lambda r: (r["metric"], r["other"]),
        product(("min_delay", "min_area_at_limit"), VARIANTS[1:]),
    )
    print(f"Shared-sweep ablation records: {len(grid)}, frontier points: {count}")
    for (metric, variant), r in summary.items():
        if metric == "min_delay":
            pairs = [
                (curves[d, "full"][-1]["worst_ns"], curves[d, variant][-1]["worst_ns"])
                for d in designs
            ]
        else:
            pairs = [
                (grid[d, t, "full"]["best_area_um2"], grid[d, t, variant]["best_area_um2"])
                for d, t in product(designs, PERIODS)
            ]
        ratios = [float(x) / float(y) for x, y in pairs if x and y]
        wins = sum(z < 1 - 1e-7 for z in ratios)
        losses = sum(z > 1 + 1e-7 for z in ratios)
        check(
            [
                int(r[k])
                for k in (
                    "total",
                    "full_feasible",
                    "other_feasible",
                    "both_feasible",
                    "full_wins",
                    "ties",
                    "full_losses",
                )
            ]
            == [
                len(pairs),
                sum(bool(x) for x, y in pairs),
                sum(bool(y) for x, y in pairs),
                len(ratios),
                wins,
                len(ratios) - wins - losses,
                losses,
            ],
            ("Comparison", metric, variant),
        )
        change = (geometric_mean(ratios) - 1) * 100
        check(close(change, r["full_vs_other_gm_pct"]), ("Geometric mean", metric, variant))
        print(f"  full vs {variant} {metric}: {change:+.6f}% on {len(ratios)} shared cases")


def release_checks():
    expected = {("ctrl", p, "full") for p in PERIODS} | {("dec", 16, v) for v in VARIANTS}
    table = index(
        "release_checks", lambda x: (x["design"], int(x["period_ns"]), x["variant"]), expected
    )
    reference = {(r["design"], int(r["period_ns"])): r for r in rows("runs")}
    for (name, period, mode), row in table.items():
        timing(row)
        check(int(row["executed"]) == 48 and float(row["wall_s"]) > 0, "Invalid smoke run")
        check(int(row["closed"]) == int(float(row["setup_slack_ns"]) >= 0), "Closure mismatch")
        if mode == "full":
            expected_run = reference[name, period]
            check(row["output_sha256"] == expected_run["output_sha256"], "Release netlist changed")
            for field in ("area_um2", "worst_ns", "setup_slack_ns", "hold_slack_ns"):
                check(close(row[field], expected_run[field]), "Release metric mismatch")
            check(row["pareto_points"] == expected_run["frontier_size"], "Frontier size mismatch")
    print("Release 1.0.0 regression: 10 checks, 7 full-mode reference matches")


def main():
    data = rows("inputs")
    designs = {r["design"]: r for r in data}
    check(
        len(data) == len(designs) == 20
        and all(
            sum(r["family"] == family for r in data) == 10
            for family in ("arithmetic", "random_control")
        ),
        "Expected twenty designs from two suites",
    )
    check(all(re.fullmatch("[a-z0-9_]+", d) for d in designs), "Bad design name")
    sdc = HERE.parents[1] / "src/block.sdc"
    if sdc.exists():
        check(hashlib.sha256(sdc.read_bytes()).hexdigest() == SDC, "Local SDC hash mismatch")
    audit_reference(designs)
    audit_ablations(designs)
    release_checks()
    print("EPFL data checks passed")


if __name__ == "__main__":
    main()
