"""Rebuild the EPFL NAND images and run isolated 48-step LeanSynth jobs."""

from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
import csv
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import time

HERE = Path(__file__).resolve().parent
PERIODS = (8, 12, 16, 20, 32, 64)
VARIANTS = ("full", "no_critical", "no_compete", "no_both")


def require(ok, message):
    if not ok:
        raise ValueError(message)


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def records(name):
    with (HERE / (name + ".csv")).open(encoding="utf-8", newline="") as stream:
        return list(csv.DictReader(stream))


def verilog(raw):
    """Decode a combinational binary AIGER stream into positional scalar Verilog."""
    header, tail = raw.split(b"\n", 1)
    tag, m, count, latches, count_out, gates = header.split()
    m, n, latch, o, a = map(int, (m, count, latches, count_out, gates))
    require(
        tag == b"aig" and not latch and m == n + a and 0 < n <= m <= 1000000 and 0 < o <= 1000000,
        "Expected the pinned combinational AIGER format",
    )
    parts = tail.split(b"\n", o)
    require(len(parts) == o + 1, "Missing output literals")
    ports = list(map(int, parts[:-1]))
    require(all(0 <= p <= 2 * m + 1 for p in ports), "Output out of range")
    body = iter(parts[-1])

    def delta():
        number = 0
        for shift in range(0, 28, 7):
            digit = next(body, None)
            require(digit is not None, "Truncated AIGER")
            number |= (digit & 127) << shift
            if digit < 128:
                return number
        raise ValueError("Out-of-range AIGER delta")

    def literal(edge):
        i = edge // 2
        name = "1'b0" if not i else f"x{i-1}" if i <= n else f"n{i}"
        return ("~" if edge & 1 else "") + name

    args = [f"input x{i}" for i in range(n)] + [f"output y{i}" for i in range(o)]
    lines = ["module top(", ",\n".join(args) + ");"]
    for i in range(n + 1, m + 1):
        x = 2 * i - delta()
        y = x - delta()
        require(0 <= y <= x < 2 * i, "Invalid AIGER dependency")
        lines.append(f"wire n{i} = {literal(x)} & {literal(y)};")
    lines.extend(f"assign y{i} = {literal(p)};" for i, p in enumerate(ports))
    return ("\n".join(lines) + "\nendmodule\n").encode("ascii")


def environment():
    # Match the single-threaded campaign and reject inherited search overrides.
    env = {
        k: v
        for k, v in os.environ.items()
        if not re.match(r"LS[0-9]+_", k) and k != "LEANSYNTH_MODEL"
    }
    env.update(
        LEAN_NUM_THREADS="1",
        OPENBLAS_NUM_THREADS="1",
        OMP_NUM_THREADS="1",
        MKL_NUM_THREADS="1",
        LS80_SECONDS="8",
        LS80_TRIALS="320",
        PYTHONDONTWRITEBYTECODE="1",
    )
    return env


def command(argv, log, env):
    with log.open("x", encoding="utf-8") as h:
        ret = subprocess.run(argv, stdout=h, stderr=subprocess.STDOUT, env=env)
    require(ret.returncode == 0, f"Command exited with {ret.returncode}. See {log}")


def prepare(args, row):
    name = row["design"]
    root = args.output / name
    root.mkdir()
    raw = (args.input / row["family"] / (name + ".aig")).read_bytes()
    require(sha256(raw).hexdigest() == row["aig_sha256"], f"{name} AIGER hash mismatch")
    rtl = root / "base.v"
    rtl.write_bytes(verilog(raw))
    require(digest(rtl) == row["rtl_sha256"], f"{name} scalar RTL hash mismatch")
    engine = args.root
    exe = engine / "lean/.lake/build/bin/leaneda_native_v76"
    env = environment()
    if (engine / "runtime/bin/leaneda_native_v76").is_file():
        exe = engine / "runtime/bin/leaneda_native_v76"
        env["LD_LIBRARY_PATH"] = str(engine / "runtime/lib")
    require(exe.is_file(), "Build the Lean frontend or pass the deployment directory with --root")
    cmd = [
        exe,
        "native-asic",
        "--area-recovery",
        "--work-limit",
        "200000000",
        rtl,
        "--top",
        "top",
        "--clock-period-ns",
        "20",
        "--out-dir",
        root / "native",
    ]
    for corner in ("tt_025C_1v80", "ss_100C_1v60", "ff_n40C_1v95"):
        cmd += ["--liberty", engine / "src/nldm" / f"sky130_fd_sc_hd__{corner}.lib"]
    command(cmd, root / "prepare.log", env)
    net = root / "native/reference_nand.v"
    actual = digest(net)
    print(name, "matched" if actual == row["nand_sha256"] else "MISMATCH", actual, flush=True)
    return actual == row["nand_sha256"]


def run(args, task):
    row, period, variant = task
    name = row["design"]
    case = args.output / name / str(period) / variant
    case.mkdir(parents=True)
    src = args.input / name / "native/reference_nand.v"
    require(digest(src) == row["nand_sha256"], f"{name} NAND hash mismatch")
    sdc = args.root / "src/block.sdc"
    reference = args.baseline[name, period]
    require(digest(sdc) == reference["sdc_sha256"], "SDC hash mismatch")
    out = case / "result"
    start = time.monotonic()
    command(
        [
            args.root / "leansynth",
            "block",
            src,
            out,
            "--sdc",
            sdc,
            "--steps",
            "48",
            "--period",
            str(period),
            "--variant",
            variant,
        ],
        case / "run.log",
        environment(),
    )
    elapsed = time.monotonic() - start
    report = json.loads((out / "summary.json").read_bytes())
    require(
        report["budget"] == 48
        and report["period_ns"] == period
        and report["input_sha256"] == row["nand_sha256"]
        and report["variant"] == variant
        and report["prior"] == "online"
        and report["sdc_sha256"] == reference["sdc_sha256"]
        and digest(out / "technology/timing.params") == reference["params_sha256"]
        and report["output_sha256"] == digest(out / "mapped.v"),
        f"Inconsistent output for {task}",
    )
    same = int(report["output_sha256"] == reference["output_sha256"]) if variant == "full" else ""
    print(name, period, variant, report["area_um2"], report["worst_ns"], flush=True)
    return {
        "design": name,
        "variant": variant,
        "period_ns": period,
        "wall_s": round(elapsed, 4),
        "matches_reference_output": same,
        **{
            k: report[k]
            for k in (
                "executed",
                "area_um2",
                "worst_ns",
                "setup_slack_ns",
                "hold_slack_ns",
                "electrical_violations",
                "meets_constraints",
                "pareto_points",
                "output_sha256",
            )
        },
    }


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("action", choices=("prepare", "run"))
    p.add_argument("input", type=Path, help="EPFL checkout for prepare, prepared directory for run")
    p.add_argument("output", type=Path, help="New directory")
    p.add_argument("--root", type=Path, default=HERE.parents[1], help="Built release or deployment")
    p.add_argument("--design", action="append", help="Design to include, repeatable")
    p.add_argument("--jobs", type=int, default=1, help="Concurrent jobs (default 1)")
    p.add_argument("--period", type=int, choices=PERIODS, action="append")
    p.add_argument("--ablate", action="store_true", help="Also run the three ablations")
    args = p.parse_args()
    if os.name != "posix":
        p.error("The synthesis engine requires Linux")
    import resource

    soft, hard = resource.getrlimit(resource.RLIMIT_STACK)
    if 0 <= soft < 256 * 1024**2:
        resource.setrlimit(
            resource.RLIMIT_STACK, (min(hard, 256 * 1024**2) if hard > 0 else 256 * 1024**2, hard)
        )
    args.root = args.root.resolve(strict=True)
    args.input = args.input.resolve(strict=True)
    args.output = args.output.absolute()
    if not 1 <= args.jobs <= 128:
        p.error("--jobs must be 1 to 128")
    if args.action == "prepare" and (args.period or args.ablate):
        p.error("--period and --ablate apply to run")
    rows = records("inputs")
    require(
        len(rows) == 20
        and len({r["design"] for r in rows}) == 20
        and all(
            re.fullmatch(r"[a-z0-9_]+", r["design"])
            and r["family"] in ("arithmetic", "random_control")
            for r in rows
        ),
        "Invalid input list",
    )
    if args.design:
        rows = [r for r in rows if r["design"] in args.design]
        if len(rows) != len(set(args.design)):
            p.error("Unknown design, see inputs.csv")
    args.output.mkdir(parents=True)
    with ThreadPoolExecutor(args.jobs) as pool:
        if args.action == "prepare":
            good = sum(pool.map(lambda x: prepare(args, x), rows))
            require(good == len(rows), f"Only {good}/{len(rows)} inputs matched")
            return
        args.baseline = {(r["design"], int(r["period_ns"])): r for r in records("runs")}
        tasks = [
            (r, ns, v)
            for r in rows
            for ns in sorted(set(args.period or PERIODS))
            for v in (VARIANTS if args.ablate else ("full",))
        ]
        with (args.output / "runs.csv").open("x", newline="", encoding="utf-8") as handle:
            for index, entry in enumerate(pool.map(lambda x: run(args, x), tasks)):
                if not index:
                    writer = csv.DictWriter(handle, fieldnames=entry, lineterminator="\n")
                    writer.writeheader()
                writer.writerow(entry)
                handle.flush()


if __name__ == "__main__":
    main()
