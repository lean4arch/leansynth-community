"""Package a verified, built 1.8.0 source release with a relocatable Ubuntu 22.04 runtime."""

import argparse
import gzip
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import tarfile
import tempfile
import sys
import importlib.metadata as metadata

HOME = Path(__file__).resolve().parent
NAME = "LeanSynth-1.8.0-linux-x86_64"
DEST = HOME.parents[1] / "dist"
LIBRARIES = {
    "libtcl8.6": "libtcl8.6.so",
    "libblas3": "libblas.so.3",
    "liblapack3": "liblapack.so.3",
    "libgfortran5": "libgfortran.so.5",
    "libquadmath0": "libquadmath.so.0",
    "libexpat1": "libexpat.so.1",
    "zlib1g": "libz.so.1",
    "libffi8": "libffi.so.8",
    "libmpdec3": "libmpdec.so.3",
    "liblzma5": "liblzma.so.5",
    "libbz2-1.0": "libbz2.so.1.0",
    "libssl3": "libssl.so.3 libcrypto.so.3",
}
SKIP_DSO = {
    "_crypt",
    "_curses",
    "_curses_panel",
    "_dbm",
    "_gdbm",
    "_sqlite3",
    "readline",
    "_uuid",
    "nis",
    "xxlimited",
    "xxlimited_35",
    "_ctypes_test",
    "_xxtestfuzz",
}
FRONTEND = "runtime/bin/leaneda_native_v76"


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def put(src, dst, execute=False):
    dst.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(src, dst)
    dst.chmod(0o755 if execute else 0o644)


def write(dst, s):
    dst.parent.mkdir(parents=True, exist_ok=True)
    dst.write_text(s, encoding="utf-8")


def replace(dst, a, b):
    data = dst.read_text()
    if data.count(a) != 1:
        raise ValueError(f"1.8.0 wrapper changed: {dst.name} {a!r}")
    write(dst, data.replace(a, b))


def manifest(path):
    return {
        name: value for value, name in (s.split("  ", 1) for s in path.read_text().splitlines())
    }


def source(src, out):
    if src.resolve() != HOME.parents[1]:
        raise ValueError("run inside the 1.8.0 source release")
    sys.path.insert(0, str(HOME.parent))
    import release
    from check_kernel import check

    if NAME != release.PREFIX + "-linux-x86_64":
        raise ValueError("inconsistent source and deployment versions")
    files = release.contents()
    (out / "SOURCE_MANIFEST.sha256").write_bytes(files["SHA256SUMS"])
    check(files)
    if (src / "SHA256SUMS").exists() and files["SHA256SUMS"] != (src / "SHA256SUMS").read_bytes():
        raise ValueError("source release checksum mismatch")
    files = {k: hashlib.sha256(data).hexdigest() for k, data in files.items() if k != "SHA256SUMS"}
    for path, h in files.items():
        if sha(src / path) != h:
            raise ValueError("source mismatch: " + path)
        if path.startswith(
            ("src/", "lean/", "python/", "tcl/", "LICENSES/", "examples/", "benchmarks/", "docs/assets/")
        ) or path in (
            "VERSION",
            "CHANGELOG.md",
            "CODE_OF_CONDUCT.md",
            "ROADMAP.md",
            "RELEASE_NOTES.md",
            "SECURITY.md",
            "docs/compatibility.md",
            "docs/privacy.md",
            "docs/distribution.md",
            "docs/proofs.md",
            "docs/reproduction.md",
            "CITATION.cff",
            "requirements-linux.lock",
            "GOVERNANCE.md",
            "tools/runtime_sources.py",
            "tools/install.py",
            "tools/release.pub",
            "tools/allowed_signers",
            "Dockerfile",
            ".dockerignore",
            "tools/privacy.py",
            "tools/reviewed-data.sha256",
            "tools/reviewed-upstream.sha256",
            "tools/check_kernel.py",
            "tools/compile_rules.py",
            "tools/replay_theorem.py",
            "docs/theorem.md",
            "docs/theorem.zh-CN.md",
            "docs/quality.md",
            "docs/quality.zh-CN.md",
            "tools/kernel.sha256",
            "LICENSE",
            "NOTICE",
            "THIRD_PARTY.md",
            "docs/analysis.md",
            "docs/api.md",
            "docs/web.md",
            "docs/projects.md",
            "docs/technology.md",
            "docs/search.md",
            "docs/recovery.md",
            "docs/state.md",
            "docs/architecture.md",
            "docs/validation.md",
            "CONTRIBUTING.md",
        ):
            put(src / path, out / path)
    print("Verified public 1.8.0 source files", len(files), flush=True)
    put(src / "demo", out / "demo", True)
    for name in ("leansynth", "python3", "tclsh"):
        put(HOME / "launch.sh", out / name, True)
    put(HOME / "test_deploy.py", out / "tools/test_deploy.py")
    guide = out / "CONTRIBUTING.md"
    write(guide, guide.read_text(encoding="utf-8").replace(
        "Build instructions are in [the packaging guide](tools/portable/README.md).",
        "See the packaging guide in the source archive for build instructions."))
    put(HOME / "runtime90.py", out / "src/runtime90.py")
    usage = (HOME / "USAGE.md").read_text(encoding="utf-8")
    write(out / "README.md", usage.replace("](../../", "]("))
    zh = (HOME / "README.zh-CN.md").read_text(encoding="utf-8")
    zh = zh.replace("](../../README.zh-CN.md)", "](SOURCE-README.zh-CN.md)")
    write(out / "README.zh-CN.md", zh.replace("](../../", "]("))
    for name in ("README.md", "README.zh-CN.md"):
        text = (src / name).read_text(encoding="utf-8")
        text = text.replace("](README.md)", "](SOURCE-README.md)")
        text = text.replace("](README.zh-CN.md)", "](SOURCE-README.zh-CN.md)")
        text = text.replace("](tools/portable/USAGE.md)", "](README.md)")
        text = text.replace("](tools/portable/README.zh-CN.md)", "](README.zh-CN.md)")
        write(out / ("SOURCE-" + name), text)
    # The source study and build instructions live in SOURCE-README.md.
    for name in ("RELEASE_NOTES.md", "docs/validation.md"):
        page = out / name
        text = page.read_text(encoding="utf-8")
        write(page, text.replace("README.md#", "SOURCE-README.md#"))
    # Only interface adapters are changed. Check all frozen files afterwards.
    eng = out / "src/engine90.py"
    replace(
        eng,
        'os.environ.setdefault("LS80_CACHE", str(ROOT / "build/cache"))',
        "import runtime90\n\nruntime90.activate()",
    )
    replace(eng, '("g++", "tclsh")', '("tclsh",)')
    replace(eng, "def check_tools(custom=False):",
            "def check_tools(custom=False, *, bundled=True):")
    replace(eng, "            check_tools()\n            import quality",
            "            check_tools(bundled=False)\n            import quality")
    replace(eng, "    if custom:\n", "    runtime90.check_optimizer()\n    if custom:\n")
    replace(eng, "Liberty mapper or tclsh unavailable. Run make generic",
            "Liberty mapper or tclsh unavailable. Extract a fresh deployment package")
    replace(
        eng,
        "native helpers are missing, run make in the repository",
        "native helpers are missing, extract a fresh deployment package",
    )
    replace(
        eng,
        "    soft, hard = resource.getrlimit(resource.RLIMIT_STACK)",
        "    if bundled:\n        runtime90.bind_bundled()\n"
        "    soft, hard = resource.getrlimit(resource.RLIMIT_STACK)",
    )
    cli = out / "src/cli.py"
    replace(
        cli,
        'FRONTEND = ROOT / "lean/.lake/build/bin/leaneda_native_v76"',
        "import runtime90\n\nFRONTEND = runtime90.FRONTEND",
    )
    replace(cli, "def doctor():", "def doctor():\n    issue = runtime90.check()")
    replace(cli, '"g++": bool(shutil.which("g++")),', '"prebuilt": not issue,')
    replace(
        cli,
        'advice="Install requirements.txt and run make for blocks. Run make lean for RTL.",',
        'advice=issue or "Prebuilt Linux x86-64. Run ./leansynth gui . to open the workspace.",',
    )
    replace(cli, "build optimizer and timing tables", "check prebuilt optimizer and timing tables")
    replace(
        cli,
        "Install requirements.txt in the selected Python environment.",
        "Start with the packaged leansynth launcher or extract a fresh copy.",
    )
    proj = out / "src/project90.py"
    replace(proj, "lean/.lake/build/bin/leaneda_native_v76", FRONTEND)
    replace(
        proj, "RTL frontend missing, run make lean", "RTL frontend missing, extract a fresh package"
    )
    api = out / "python/leansynth/__init__.py"
    replace(api, ' / "src" / "cli.py"', ' / "leansynth"')
    replace(
        api,
        '            sys.executable,\n            "-B",\n            "-X",\n            "utf8",\n',
        "",
    )
    tcl = out / "tcl/leansynth.tcl"
    text = tcl.read_text()
    write(
        tcl,
        text[: text.index("    variable cli")]
        + "    variable cli [file normalize [file join [file dirname [info script]] .. leansynth]]\n"
        + text[text.index("    variable diagnostics") :],
    )
    replace(tcl, "    variable python\n", "")
    replace(tcl, "list $python -B -X utf8 $cli", "list $cli")
    for name in ("docs/api.md", "docs/projects.md", "docs/web.md"):
        page = out / name
        write(
            page,
            "> Source edition reference. For this prebuilt edition use [these launch commands](../README.md).\n\n"
            + page.read_text(),
        )
    for path, digest in manifest(out / "tools/kernel.sha256").items():
        if sha(out / path) != digest:
            raise ValueError("kernel mismatch: " + path)


def native(src, out, lean, packages):
    native_files = ["src/bin/phase" + n for n in "77 79 80 81 82 84 85".split()] + [
        "src/timing/sta77", "src/bin/techmap", "src/bin/phase_generic"
    ]
    for path in native_files:
        put(src / path, out / path, True)
    put(src / "lean/.lake/build/bin/leaneda_native_v76", out / FRONTEND, True)
    subprocess.run(["strip", "--strip-unneeded", out / FRONTEND], check=True)
    native_files.append(FRONTEND)
    # The proof-checked word pass re-elaborates candidates at the same path
    # as a source build. Forward to the one stripped executable, without
    # rewriting the hashed search module or copying a second Lean runtime.
    bridge = "lean/.lake/build/bin/leaneda_native_v76"
    write(out / bridge, '#!/bin/sh\nexec "$(dirname "$0")/../../../../runtime/bin/leaneda_native_v76" "$@"\n')
    (out / bridge).chmod(0o755)
    native_files.append(bridge)
    public_frontend = "lean/.lake/build/bin/leansynth-frontend"
    put(out / bridge, out / public_frontend, True)
    native_files.append(public_frontend)
    cache = {}
    for name in ("polish80", "moves.json", "cells.json", "ff.libdata", "ss.libdata", "tt.libdata"):
        p = "runtime/cache/" + name
        put(src / "build/cache" / name, out / p, name == "polish80")
        cache[p] = sha(out / p)
    write(out / "runtime/cache.json", json.dumps(cache, indent=2) + "\n")
    write(
        out / "runtime/native.json",
        json.dumps({p: sha(out / p) for p in native_files}, indent=2) + "\n",
    )
    for license in ("LICENSE", "LICENSES"):
        put(lean / license, out / "LICENSES/lean" / license)
    for item in json.loads((out / "lean/lake-manifest.json").read_text())["packages"]:
        package = item["name"]
        put(packages / package / "LICENSE", out / "LICENSES/lean" / (package + ".txt"))


def distro_files(packages):
    listing = subprocess.check_output(["dpkg-query", "-L", *packages], text=True)
    for f in sorted(set(listing.splitlines())):
        if f.startswith("/") and Path(f).is_file():
            yield Path(f)


def bundle(out):
    root = out / "runtime"
    licenses = out / "LICENSES/runtime"
    py = ("python3.10", "python3.10-minimal", "libpython3.10-minimal", "libpython3.10-stdlib")
    put("/usr/bin/python3.10", root / "bin/python3", True)
    for path in distro_files(py):
        if not path.is_relative_to("/usr/lib/python3.10"):
            continue
        p = path.relative_to("/usr/lib/python3.10")
        if (
            p.parts[0] in ("idlelib", "test", "lib2to3", "tkinter", "ensurepip", "venv")
            or path.name == "sitecustomize.py"
            or "tests" in p.parts
        ):
            continue
        if (
            path.suffix not in (".py", ".so")
            or path.name.split(".")[0] in SKIP_DSO
            or path.name.startswith("_test")
        ):
            continue
        put(path, root / "lib/python3.10" / p)
    numpy = Path("/usr/lib/python3/dist-packages/numpy")
    for path in distro_files(["python3-numpy"]):
        if not path.is_relative_to(numpy):
            continue
        p = path.relative_to(numpy)
        if "tests" in p.parts or path.suffix not in (".py", ".so", ".txt", ".json"):
            continue
        put(path, root / "pkgs/numpy" / p)
    tomli = metadata.distribution("tomli")
    for info in tomli.files:
        if info.parts[0] == "tomli" and info.suffix == ".py":
            put(tomli.locate_file(info), root / "pkgs" / info)
        if info.name == "LICENSE":
            put(tomli.locate_file(info), licenses / "tomli.txt")
    if not (licenses / "tomli.txt").exists():
        raise ValueError("missing Tomli license")
    put("/usr/bin/tclsh8.6", root / "bin/tclsh", True)
    for p in distro_files(["libtcl8.6", "tcl8.6"]):
        if p.is_relative_to("/usr/share/tcltk/tcl8.6") and p.suffix != ".c":
            put(p, root / p.relative_to("/usr/share/tcltk"))
    for package, libs in LIBRARIES.items():
        owned = {f.resolve() for f in distro_files([package])}
        for lib in libs.split():
            path = Path("/usr/lib/x86_64-linux-gnu") / lib
            if path.resolve(strict=True) not in owned:
                raise ValueError(f"{path} is not provided by {package}")
            put(path, root / "lib" / lib)
    deps = sorted([*py, "python3-numpy", "tcl8.6", *LIBRARIES])
    for pkg in deps:
        put(Path("/usr/share/doc") / pkg / "copyright", licenses / (pkg + ".txt"))
    for lic in ("Apache-2.0", "LGPL-2.1", "LGPL-3", "GPL-2", "GPL-3", "BSD"):
        put(Path("/usr/share/common-licenses") / lic, licenses / (lic + ".txt"))
    fmt = "-f=@{Package}\t@{Version}\t@{source:Package}\t@{source:Version}\n".replace("@", "$")
    rows = subprocess.check_output(["dpkg-query", "-W", fmt, *deps], text=True)
    table = ["package\tbinary_version\tsource\tsource_version\tsource_record"]
    for row in rows.splitlines():
        binary, version, pkg, revision = row.split("\t")
        table.append(f"{row}\thttps://launchpad.net/ubuntu/+source/{pkg}/{revision.split(':')[-1]}")
    table.append(
        f"tomli\t{tomli.version}\ttomli\t{tomli.version}\thttps://pypi.org/project/tomli/{tomli.version}/"
    )
    write(root / "components.tsv", "\n".join(table) + "\n")
    t = out / "THIRD_PARTY.md"
    write(t, t.read_text().split("## External dependencies")[0] + (HOME / "third.md").read_text().replace("](../../", "]("))
    write(
        out / "NOTICE",
        (out / "NOTICE").read_text()
        + "\n1.8.0 Linux deployment edition. The launcher, packaging and interface adapters\n"
        "are modified for prebuilt runtime use. Additional notices in THIRD_PARTY.md.\n",
    )


def pack(out):
    contents = {}
    for item in sorted(out.rglob("*")):
        if item.is_dir():
            continue
        key = item.relative_to(out).as_posix()
        if item.is_symlink() or not item.is_file() or re.search(r"[\r\n\\:]|(^|/)\.\.(/|$)", key):
            raise ValueError("invalid file: " + key)
        data = item.read_bytes()
        if any(
            needle in data
            for needle in (
                str(Path.home()).encode() + b"/",
                str(HOME).encode(),
                b"-----BEGIN " + b"OPENSSH PRIVATE KEY-----",
                b"-----BEGIN " + b"RSA PRIVATE KEY-----",
            )
        ):
            raise ValueError("local references in " + key)
        contents[key] = hashlib.sha256(data).hexdigest()
    write(out / "SHA256SUMS", "".join(f"{h}  {name}\n" for name, h in contents.items()))
    target = DEST / (NAME + ".tar.gz")
    with tempfile.NamedTemporaryFile(dir=DEST, delete=False) as f:
        with gzip.GzipFile(filename="", mode="wb", fileobj=f, mtime=0, compresslevel=6) as gz:
            with tarfile.open(fileobj=gz, mode="w|", format=tarfile.GNU_FORMAT) as tar:
                tar.dereference = True
                for name in sorted([*contents, "SHA256SUMS"]):
                    info = tar.gettarinfo(str(out / name), arcname=NAME + "/" + name)
                    info.mtime = info.uid = info.gid = 0
                    info.uname = info.gname = ""
                    info.mode = 0o755 if info.mode & 0o111 else 0o644
                    with (out / name).open("rb") as stream:
                        tar.addfile(info, stream)
        temp = Path(f.name)
    from privacy import Audit
    with tempfile.TemporaryDirectory(dir=DEST) as review:
        staged = Path(review) / target.name
        temp.replace(staged)
        Audit().archive(staged)
        staged.chmod(0o644)
        staged.replace(target)
    h = sha(target)
    write(DEST / (target.name + ".sha256"), f"{h}  {target.name}\n")
    print("Packed", len(contents), "files plus manifest", target.stat().st_size, h, flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("release", type=Path)
    p.add_argument("lean_distribution", type=Path)
    p.add_argument("lean_packages", type=Path)
    args = p.parse_args()
    if DEST.is_symlink():
        raise ValueError("unsafe dist directory")
    DEST.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=DEST) as work:
        folder = Path(work)
        source(args.release, folder)
        native(args.release, folder, args.lean_distribution, args.lean_packages)
        bundle(folder)
        pack(folder)
