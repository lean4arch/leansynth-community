"""Replay the published six-period configuration with independently supplied RTL."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import shutil
import subprocess
import sys
import urllib.request

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
LOCK = json.loads((HERE / "inputs.json").read_text("utf8"))
EPFL = ("https://raw.githubusercontent.com/lsils/benchmarks/"
        "82d8cc6910419298e713a46644ed59fd3df53038/random_control/")
MODES = ("full", "exact", "calibrate", "archive", "off")
PERIODS = (8, 12, 16, 20, 32, 64)


def get_input(spec, folder, local, offline):
    src = local / spec["file"] if local else folder / spec["file"]
    if not src.is_file():
        if local or offline or spec["suite"] != "epfl":
            raise ValueError("Provide the matching input file " + spec["file"])
        with urllib.request.urlopen(EPFL + spec["file"], timeout=45) as r:
            data = r.read(2_000_000)
    else:
        data = src.read_bytes()
    if sha256(data).hexdigest() != spec["sha256"]:
        raise ValueError("Input digest mismatch for " + spec["file"])
    folder.mkdir(exist_ok=True, parents=True)
    dest = folder / spec["file"]
    if not dest.exists():
        with dest.open("xb") as f:
            f.write(data)
    if dest.is_symlink() or sha256(dest.read_bytes()).hexdigest() != spec["sha256"]:
        raise ValueError("Destination input already differs from the study")
    return dest


def command(src, top, mode, out):
    corners = []
    for label in ("tt", "ss", "ff"):
        lib, = (ROOT / "src/nldm").glob("*__" + label + "*.lib")
        corners.extend(("--corner", label + "=" + str(lib)))
    extra = ["--theorem", "off" if mode == "off" else "auto"]
    if mode not in ("full", "off"):
        extra.extend(("--theorem-disable", mode))
    return [str(ROOT / "leansynth"), "explore", str(src), "--top", top, *corners,
            "--sdc", str(ROOT / "src/block.sdc"), "--periods", *map(str, PERIODS),
            "--threads", "1", "--steps", "48", "--effort", "quality",
            *extra, "--verify", "-o", str(out)]


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--output", type=Path, required=True)
    p.add_argument("--epfl-dir", type=Path)
    p.add_argument("--xiangshan-dir", type=Path)
    p.add_argument("--design", choices=sorted(LOCK), nargs="+")
    p.add_argument("--mode", choices=MODES, nargs="+", default=MODES)
    p.add_argument("--offline", action="store_true")
    p.add_argument("--prepare-only", action="store_true")
    p.add_argument("--require-abc", action="store_true",
                   help="check for an external equivalence checker before starting")
    args = p.parse_args()
    abc = shutil.which("yosys-abc") or shutil.which("berkeley-abc")
    if not abc:
        msg = ("Install berkeley-abc or yosys-abc for large designs. "
               "A sampled match alone does not pass equivalence checking.")
        if args.require_abc:
            p.error(msg)
        if not args.prepare_only:
            print(msg, file=sys.stderr, flush=True)
    names = args.design or [k for k, v in LOCK.items() if v["suite"] == "epfl" or args.xiangshan_dir]
    base = args.output.resolve()
    plan = []
    for name in names:
        item = LOCK[name]
        folder = args.epfl_dir if item["suite"] == "epfl" else args.xiangshan_dir
        src = get_input(item, base / "inputs", folder, args.offline)
        for mode in args.mode:
            plan.append((name, mode, command(src, item["top"], mode, base / name / mode)))
    if args.prepare_only:
        print(f"Verified {len(names)} locked inputs. Prepared {len(plan)} projects.")
        return
    if any(Path(args[-1]).exists() for _, _, args in plan):
        raise ValueError("Choose a fresh output directory")
    for name, mode, cmd in plan:
        print(name, mode, flush=True)
        Path(cmd[-1]).parent.mkdir(parents=True, exist_ok=True)
        result = subprocess.run(cmd)
        if result.returncode == 4:
            print(f"Verification did not pass for {name} ({mode}).", file=sys.stderr)
            subprocess.run([str(ROOT / "leansynth"), "--json", "verify", cmd[-1]])
        if result.returncode:
            raise SystemExit(result.returncode)
    print(f"Completed {len(plan)} projects. Inspect each reports/periods.csv and reports/retarget.csv.")


if __name__ == "__main__":
    main()
