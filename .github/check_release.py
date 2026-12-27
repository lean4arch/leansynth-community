"""Validate a reviewed Linux release against both source formats without extraction."""

import argparse
import hashlib
from pathlib import Path, PurePosixPath
import re
import sys
import tarfile
import zipfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
from privacy import Audit
DIST = ROOT / "dist"
VERSION = "1.8.0"
PROJECT = "LeanSynth-" + VERSION
LINUX = PROJECT + "-linux-x86_64"
FROZEN = "tools/kernel.sha256"
ANCHOR = "e3c52d1278e403e233ad8b5e92bfc4ce66e7013c8a19eb7f314199be547af4dc"
LAUNCHERS = {
    "leansynth",
    "demo",
    "python3",
    "tclsh",
    "src/timing/sta77",
    "src/bin/techmap",
    "src/bin/phase_generic",
    "runtime/bin/python3",
    "runtime/bin/tclsh",
    "runtime/bin/leaneda_native_v76",
    "lean/.lake/build/bin/leaneda_native_v76",
    "lean/.lake/build/bin/leansynth-frontend",
    "runtime/cache/polish80",
} | {"src/bin/phase" + n for n in ("77", "79", "80", "81", "82", "84", "85")}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def digest(stream):
    h = hashlib.sha256()
    for data in iter(lambda: stream.read(1024 * 1024), b""):
        h.update(data)
    return h.hexdigest()


def file_hash(path):
    require(path.is_file() and not path.is_symlink(), f"Expected regular file {path}")
    with path.open("rb") as stream:
        return digest(stream)


def parse(raw):
    result = {}
    for line in raw.decode("utf-8").splitlines():
        h, name = line.split("  ", 1)
        require(re.fullmatch("[a-f0-9]{64}", h) and name not in result, "Invalid manifest")
        result[name] = h
    return result


def name_of(entry, prefix, seen):
    path = PurePosixPath(entry)
    require(
        entry.startswith(prefix + "/")
        and path.as_posix() == entry
        and ".." not in path.parts
        and not re.search(r"[\\:\x00-\x1f]", entry),
        "Noncanonical release archive path",
    )
    name = entry[len(prefix) + 1 :]
    require(name not in seen, "Duplicate release member")
    return name


def validate_tar(file, prefix, executables):
    entries = {}
    manifest = None
    with tarfile.open(file, "r|gz") as archive:
        for item in archive:
            name = name_of(item.name, prefix, entries)
            mode = 0o755 if name in executables else 0o644
            require(item.isfile() and item.mode == mode, f"Check file type or mode of {name}")
            with archive.extractfile(item) as stream:
                if name == "SHA256SUMS":
                    require(item.size <= 4 * 1024 * 1024, "Oversized manifest")
                    manifest = stream.read()
                    entries[name] = hashlib.sha256(manifest).hexdigest()
                else:
                    entries[name] = digest(stream)
    require(manifest and executables <= entries.keys(), "Missing manifest or executable")
    entries.pop("SHA256SUMS")
    require(entries == parse(manifest), f"Internal checksum mismatch in {file.name}")
    return entries, manifest


def validate_sources():
    sources, manifest = validate_tar(DIST / (PROJECT + ".tar.gz"), PROJECT, {"leansynth", "demo"})
    root_paths = (ROOT / "tools/source-files.txt").read_text(encoding="utf-8").splitlines()
    require(sorted(sources) == root_paths, "Source file list mismatch")
    for name, h in sources.items():
        require(file_hash(ROOT / name) == h, f"Source checkout differs at {name}")
    zipped = {}
    with zipfile.ZipFile(DIST / (PROJECT + ".zip")) as archive:
        for item in archive.infolist():
            name = name_of(item.filename, PROJECT, zipped)
            mode = 0o100755 if name in {"leansynth", "demo"} else 0o100644
            require(item.external_attr >> 16 == mode, f"Unexpected ZIP permissions for {name}")
            with archive.open(item) as stream:
                zipped[name] = digest(stream)
    require(zipped.pop("SHA256SUMS") == hashlib.sha256(manifest).hexdigest(), "ZIP manifest")
    require(zipped == sources, "Source formats differ")
    return sources, manifest


def check(portable, approved):
    require((ROOT / "VERSION").read_text().strip() == VERSION, "Wrong release version")
    require(portable.name == LINUX + ".tar.gz", "Unexpected Linux asset name")
    require(file_hash(portable) == approved.lower(), "Unapproved Linux archive digest")
    sources, manifest = validate_sources()
    require(sources[FROZEN] == ANCHOR, "The frozen kernel manifest changed")
    kernel = parse((ROOT / FROZEN).read_bytes())
    require(len(kernel) == 267, "Unexpected synthesis kernel size")
    binary, _ = validate_tar(portable, LINUX, LAUNCHERS)
    source_id = hashlib.sha256(manifest).hexdigest()
    require(binary.get("SOURCE_MANIFEST.sha256") == source_id, "Linux build provenance mismatch")
    custom = ["src/" + name for name in ("technology.py", "techlib.py", "techmap.cpp", "techsearch.h", "techrewrite.h", "techrecover.h",
                                         "techmap.py", "techflow.py", "logic_seeds.py", "phase_generic.py",
                                         "portfolio.py", "techsnapshot.py", "transfer_graph.py", "native/phase_generic.cpp", "techprior.py", "cutcheck.py", "proof_sweep.py",
                                         "sequential.py", "memorymap.py", "statecells.py")]
    for name in [FROZEN, "VERSION", "LICENSE", "docs/privacy.md", "tools/privacy.py",
                 "tools/reviewed-data.sha256", "tools/reviewed-upstream.sha256",
                 *custom, *kernel]:
        require(binary[name] == sources[name], f"Linux package differs at {name}")
        if name in kernel:
            require(kernel[name] == sources[name], f"Frozen file differs at {name}")
    for name in ["NOTICE", "THIRD_PARTY.md", "runtime/components.tsv", "README.md"]:
        require(name in binary, f"Missing {name}")
    for directory in ["LICENSES/runtime/", "LICENSES/lean/"]:
        require(any(x.startswith(directory) for x in binary), f"Missing {directory}")
    return source_id


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("linux_archive", type=Path)
    parser.add_argument("reviewed_sha256", help="digest recorded independently after package tests")
    args = parser.parse_args()
    require(not DIST.is_symlink(), "dist must be a local directory")
    require(args.linux_archive.parent.resolve() == DIST.resolve(), "Place the archive in dist")
    source_id = check(args.linux_archive, args.reviewed_sha256)
    audit = Audit()
    for file in (DIST / (PROJECT + ".tar.gz"), DIST / (PROJECT + ".zip"), args.linux_archive):
        audit.archive(file)
    combined = []
    for path in [DIST / (PROJECT + ".tar.gz"), DIST / (PROJECT + ".zip"), args.linux_archive]:
        combined.append(f"{file_hash(path)}  {path.name}\n")
        sidecar = DIST / (path.name + ".sha256")
        require(not sidecar.is_symlink(), "Unsafe digest path")
        sidecar.write_bytes(combined[-1].encode())
    require(not (DIST / "SHA256SUMS").is_symlink(), "Unsafe digest path")
    (DIST / "SHA256SUMS").write_bytes("".join(combined).encode())
    for file in [DIST / "SHA256SUMS", *DIST.glob("*.sha256")]:
        audit.archive(file)
    print(f"Validated all three archives against source manifest {source_id}.")


if __name__ == "__main__":
    main()
