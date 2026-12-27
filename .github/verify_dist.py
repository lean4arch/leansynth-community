"""Verify signed artifacts, internal checksums, source and package provenance."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import os

import check_release
from privacy import Audit, expect
import runtime_sources
import inventory

ROOT = check_release.ROOT
BASE = inventory.BASE
DIST = ROOT / "dist"
FILES = {*inventory.PAYLOADS, *(k + ".sha256" for k in inventory.PAYLOADS),
         "release.pub", BASE + ".spdx.json", BASE + ".provenance.json", "SHA256SUMS", "SHA256SUMS.sig"}


def verify():
    expect(not DIST.is_symlink() and all(p.is_file() and not p.is_symlink() for p in DIST.iterdir())
           and {p.name for p in DIST.iterdir()} == FILES, "release file list")
    checks = (DIST / "SHA256SUMS").read_bytes()
    subprocess.run(["ssh-keygen", "-Y", "verify", "-f", str(ROOT / "tools/allowed_signers"),
                    "-I", "release@localhost", "-n", "leansynth-release",
                    "-s", str(DIST / "SHA256SUMS.sig")], input=checks, check=True)
    manifest = check_release.parse(checks)
    expect(set(manifest) == {k for k in FILES if not k.endswith((".sha256", ".sig")) and k != "SHA256SUMS"},
           "incomplete signed checksums")
    for name, h in manifest.items():
        expect(check_release.file_hash(DIST / name) == h, "asset digest mismatch")
    linux = inventory.LINUX + ".tar.gz"
    check_release.check(DIST / linux, manifest[linux])
    runtime_sources.verify(DIST / runtime_sources.ARTIFACT)
    record = json.loads((DIST / (BASE + ".provenance.json")).read_bytes())
    expect(record["nativeBuild"] in ("preserved", "rebuilt"), "invalid native origin")
    with tempfile.TemporaryDirectory(dir=DIST) as tmp:
        folder = Path(tmp)
        for name in inventory.PAYLOADS:
            os.link(DIST / name, folder / name)
        inventory.generate(folder, record["nativeBuild"])
        for p in folder.iterdir():
            if p.name not in inventory.PAYLOADS:
                expect(p.read_bytes() == (DIST / p.name).read_bytes(), "unverified metadata")
    audit = Audit()
    for name in FILES:
        if name.endswith((".tar.gz", ".zip", ".sha256")) or name == "SHA256SUMS":
            audit.archive(DIST / name)
        elif name != runtime_sources.ARTIFACT:
            audit.scan((DIST / name).read_bytes())
    print("Verified", len(FILES), "release files.", hashlib.sha256(checks).hexdigest())


if __name__ == "__main__":
    verify()
