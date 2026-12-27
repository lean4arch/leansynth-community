"""Make reproducible, allowlisted source archives, then verify their contents."""

import gzip
import hashlib
import io
from pathlib import Path, PurePosixPath
import re
import tarfile
import zipfile

ROOT = Path(__file__).resolve().parents[1]
VERSION = (ROOT / "VERSION").read_text(encoding="ascii").strip()
if not re.fullmatch(r"(?:0|[1-9][0-9]*)(?:[.](?:0|[1-9][0-9]*)){2}", VERSION):
    raise ValueError("invalid release version")
PREFIX = "LeanSynth-" + VERSION
DEST = ROOT / "dist"
LIST = "tools/source-files.txt"
# Only these reviewed offline report captures may bypass UTF-8 validation.
SCREENSHOTS = {
    "docs/assets/workspace.png": "8fedb74c2acd57c84419c15e5854dc02f6c670953d539010292d198948309348",
    "docs/assets/workspace.zh-CN.png": "8a24691ba811cc7ff479587c204da03d8c426d81f23017e67a1a9b8a1f2cf9b3",
}
PROHIBITED = {".git", ".lake", "__pycache__", "node_modules", "results", "dist", "build", ".env"}
SENSITIVE = re.compile(
    r"(?i)(?:/(?:home|Users)/[\w.-]+/|[A-Z]:\\Users\\|"
    r"-----BEGIN (?:OPENSSH |RSA |EC )?PRIVATE KEY-----|"
    r"gh[pousr]_[a-z0-9]{30,}|AKIA[A-Z0-9]{16}|"
    r"(?:password|api_key|access_token)\s*=\s*['\"][^'\"]{8,})"
)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def verify_name(name):
    path = PurePosixPath(name)
    if (
        not name
        or "\\" in name
        or ":" in name
        or path.is_absolute()
        or str(path) != name
        or ".." in path.parts
        or PROHIBITED.intersection(path.parts)
    ):
        raise ValueError(f"unsafe source path: {name}")
    file = ROOT / path
    if (
        file.resolve(strict=True) != file
        or not file.is_file()
        or not file.resolve().is_relative_to(ROOT)
    ):
        raise ValueError(f"expected an ordinary source file: {name}")
    return file


def contents():
    from privacy import Audit, check_data

    audit = Audit()
    paths = verify_name(LIST).read_text(encoding="utf-8").splitlines()
    if paths != sorted(set(paths)) or LIST not in paths or "SHA256SUMS" in paths:
        raise ValueError("invalid source allowlist")
    files = {}
    for name in paths:
        audit.path(name)
        data = verify_name(name).read_bytes()
        audit.member(name, data)
        if name in SCREENSHOTS:
            if digest(data) != SCREENSHOTS[name]:
                raise ValueError(f"unreviewed report capture: {name}")
            files[name] = data
            continue
        text = data.decode("utf-8")
        if not data or b"\0" in data or b"\r" in data or SENSITIVE.search(text):
            raise ValueError(f"check encoding, local paths or credentials in {name}")
        if name.endswith(".py"):
            compile(text, name, "exec")
        files[name] = data
    for required in (
        "tools/privacy.py",
        "tools/release.pub",
        "tools/allowed_signers",
        "tools/runtime_sources.py",
        "tools/install.py",
        "tools/inventory.py",
        "docs/distribution.md",
        "docs/proofs.md",
        "docs/reproduction.md",
        "GOVERNANCE.md",
        "CITATION.cff",
        "Dockerfile",
        "requirements-linux.lock",
        "benchmarks/rtl/inputs.json",
        "benchmarks/rtl/reproduce.py",
        "tools/reviewed-data.sha256",
        "tools/reviewed-upstream.sha256",
        "docs/privacy.md",
        "tests/test_privacy.py",
        *SCREENSHOTS,
        "VERSION",
        "demo",
        "SECURITY.md",
        "CHANGELOG.md",
        "RELEASE_NOTES.md",
        "docs/compatibility.md",
        "benchmarks/epfl/verify.py",
        "benchmarks/epfl/release_checks.csv",
        "benchmarks/technology/verify.py",
        "benchmarks/technology/frontier.py",
        "benchmarks/technology/sta_epfl.csv",
        "benchmarks/technology/paired.csv",
        "benchmarks/technology/pareto.csv",
        "benchmarks/technology/caps.csv",
        "docs/search.md",
        "docs/recovery.md",
        "docs/technology.md",
        "src/techmap.cpp",
        "src/logic_seeds.py",
        "src/native/phase_generic.cpp",
        "src/phase_generic.py",
        "src/portfolio.py",
        "src/techsnapshot.py",
        "src/transfer_graph.py",
        "src/techsearch.h",
        "src/techrewrite.h",
        "src/techrecover.h",
        "src/techmap.py",
        "src/techlib.py",
        "src/cutcheck.py",
        "src/proof_sweep.py",
        "src/memorymap.py",
        "src/statecells.py",
        "src/sequential.py",
        "docs/state.md",
        "examples/state/pipeline.json",
        "examples/state/demo_macro.json",
        "examples/state/demo_banked_macro.json",
        "examples/state/scratchpad.json",
        "LICENSE",
        "NOTICE",
        "THIRD_PARTY.md",
        "leansynth",
        "Makefile",
        "README.md",
        "src/cellcontext.py",
        "src/quality.py",
        "src/techcontext.py",
        "src/timingcontext.py",
        "tests/test_cellcontext.py",
        "tests/test_quality.py",
        "tests/test_timingcontext.py",
        "docs/quality.md",
        "docs/quality.zh-CN.md",
        "tests/test_counter_aux.py",
        "tests/test_ledger_reconvergence.py",
        "lean/TheoremRules.lean",
        "src/theorem_flow.py",
        "src/theorem_graph.py",
        "src/theorem_rules.json",
        "src/theorem_word.py",
        "tests/smoke_theorem.py",
        "tests/test_theorem_flow.py",
        "tests/test_theorem_graph.py",
        "tests/test_theorem_interfaces.py",
        "tests/test_theorem_rules.py",
        "tests/test_theorem_word.py",
        "tools/compile_rules.py",
        "tools/replay_theorem.py",
        "docs/theorem.md",
        "docs/theorem.zh-CN.md",
        "src/bitgroup17.py",
        "src/gain17.py",
        "src/guided17.py",
        "src/rtl_names17.py",
        "src/wordstruct17.py",
        "tests/test_bitgroup17.py",
        "tests/test_gain17.py",
        "tests/test_guided17.py",
        "tests/test_wordstruct17.py",
        "src/archive18.py",
        "src/gain18.py",
        "tests/test_archive18.py",
        "tests/test_gain18.py",
        "src/cli.py",
        "lean/lake-manifest.json",
    ):
        if required not in files:
            raise ValueError(f"missing {required}")
    check_data({name: digest(data) for name, data in files.items()})
    files["SHA256SUMS"] = "".join(
        f"{digest(data)}  {name}\n" for name, data in files.items()
    ).encode()
    return files


def mode(name):
    return 0o755 if name in ("leansynth", "demo") else 0o644


def write_tar(path, files):
    with (
        path.open("wb") as stream,
        gzip.GzipFile(filename="", mode="wb", fileobj=stream, mtime=0, compresslevel=7) as gz,
        tarfile.open(fileobj=gz, mode="w|", format=tarfile.GNU_FORMAT) as archive,
    ):
        for name, data in files.items():
            info = tarfile.TarInfo(f"{PREFIX}/{name}")
            info.mode, info.size = mode(name), len(data)
            archive.addfile(info, io.BytesIO(data))
    with tarfile.open(path, "r:gz") as archive:
        members = archive.getmembers()
        if len(members) != len(files):
            raise ValueError("unexpected tar entries")
        for member, (name, data) in zip(members, files.items()):
            if (
                not member.isfile()
                or member.name != f"{PREFIX}/{name}"
                or member.mode != mode(name)
                or archive.extractfile(member).read() != data
            ):
                raise ValueError(f"tar verification failed for {name}")


def write_zip(path, files):
    with zipfile.ZipFile(path, "w") as archive:
        for name, data in files.items():
            info = zipfile.ZipInfo(f"{PREFIX}/{name}")
            info.create_system = 3
            info.external_attr = (0o100000 | mode(name)) << 16
            archive.writestr(info, data, compress_type=zipfile.ZIP_DEFLATED, compresslevel=7)
    with zipfile.ZipFile(path) as archive:
        if archive.namelist() != [f"{PREFIX}/{n}" for n in files]:
            raise ValueError("unexpected zip entries")
        for name, data in files.items():
            info = archive.getinfo(f"{PREFIX}/{name}")
            if archive.read(info) != data or (info.external_attr >> 16) & 0o777 != mode(name):
                raise ValueError(f"zip verification failed for {name}")


def main():
    from check_kernel import check

    files = contents()
    check(files)
    if DEST.is_symlink():
        raise ValueError("dist must be a local directory")
    DEST.mkdir(exist_ok=True)
    lines = []
    for suffix, writer in (("tar.gz", write_tar), ("zip", write_zip)):
        path = DEST / f"{PREFIX}.{suffix}"
        if path.is_symlink():
            raise ValueError(f"unsafe destination: {path}")
        writer(path, files)
        line = f"{digest(path.read_bytes())}  {path.name}\n"
        sidecar = DEST / (path.name + ".sha256")
        if sidecar.is_symlink():
            raise ValueError(f"unsafe checksum destination: {sidecar}")
        sidecar.write_bytes(line.encode())
        lines.append(line)
    checks = DEST / "SHA256SUMS"
    if checks.is_symlink():
        raise ValueError("unsafe checksum destination")
    checks.write_bytes("".join(lines).encode())
    print(f"Verified {len(files) - 1} allowlisted files and internal checksums in both formats.")
    print("".join(lines), end="")


if __name__ == "__main__":
    main()
