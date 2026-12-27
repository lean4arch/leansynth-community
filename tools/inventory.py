"""Create a package inventory and a signed-manifest-bound build record."""
import argparse
import csv
from datetime import datetime, timezone
import hashlib
import io
import json
from pathlib import Path
import re
import subprocess
import tarfile

ROOT = Path(__file__).resolve().parents[1]
BASE = "LeanSynth-1.8.0"
LINUX = BASE + "-linux-x86_64"
URL = "https://github.com/lean4arch/leansynth-community"
PAYLOADS = [BASE + x for x in (".tar.gz", ".zip", "-linux-x86_64.tar.gz", "-runtime-sources.tar")]


def digest(data):
    return hashlib.sha256(data).hexdigest()


def write(path, obj):
    path.write_bytes((json.dumps(obj, indent=2, sort_keys=True) + "\n").encode())


def native(path):
    binaries = {}
    records = {}
    with tarfile.open(path, "r|gz") as tar:
        for m in tar:
            key = m.name.split("/", 1)[1]
            data = tar.extractfile(m).read()
            if data.startswith(b"\x7fELF"):
                binaries[key] = digest(data)
            if key in ("runtime/components.tsv", "SOURCE_MANIFEST.sha256", "SHA256SUMS"):
                records[key] = data
    return binaries, records


def generate(dist, built_from):
    commit = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
    if subprocess.check_output(["git", "status", "--porcelain"], cwd=ROOT):
        raise ValueError("Build from a clean checkout")
    stamp = int(subprocess.check_output(["git", "show", "-s", "--format=%ct", "HEAD"], cwd=ROOT))
    created = datetime.fromtimestamp(stamp, timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    payloads = {f: digest((dist / f).read_bytes()) for f in PAYLOADS}
    binaries, r = native(dist / PAYLOADS[2])
    if built_from == "preserved" and len(binaries) != 74:
        raise ValueError("unexpected native inventory")
    components = list(csv.DictReader(io.StringIO(r["runtime/components.tsv"].decode()), delimiter="\t"))
    packages, relationships = [], []

    def add(name, version, link, license_id="NOASSERTION", relation="DEPENDS_ON"):
        key = "SPDXRef-" + re.sub("[^a-zA-Z0-9.-]", "-", name)
        if any(p["SPDXID"] == key for p in packages):
            raise ValueError("duplicate component")
        packages.append(dict(name=name, versionInfo=version, SPDXID=key, downloadLocation=link,
                             filesAnalyzed=False, licenseDeclared=license_id,
                             licenseConcluded="NOASSERTION", copyrightText="NOASSERTION"))
        if len(packages) > 1:
            relationships.append(dict(spdxElementId="SPDXRef-LeanSynth", relationshipType=relation,
                                      relatedSpdxElement=key))

    add("LeanSynth", "1.8.0", URL + "/archive/" + commit + ".tar.gz", "Apache-2.0")
    add("Lean", "4.19.0", "https://github.com/leanprover/lean4/releases/tag/v4.19.0", "Apache-2.0")
    add("Lean-rule-exporter-toolchain", "4.30.0",
        "https://github.com/leanprover/lean4/releases/tag/v4.30.0", "Apache-2.0", "BUILD_DEPENDENCY_OF")
    relationships[-1].update(spdxElementId="SPDXRef-Lean-rule-exporter-toolchain",
                              relatedSpdxElement="SPDXRef-LeanSynth")
    for p in json.loads((ROOT / "lean/lake-manifest.json").read_text())["packages"]:
        add(p["name"], p["rev"], p["url"].removesuffix(".git") + "/tree/" + p["rev"])
    for p in components:
        add(p["package"], p["binary_version"], p["source_record"], relation="CONTAINS")
    for name, org, rev in (("sky130-fd-sc-hd", "skywater-pdk-libs-sky130_fd_sc_hd",
                            "ac7fb61f06e6470b94e8afdf7c25268f62fbd7b1"),
                           ("skywater-generator", "skywater-pdk",
                            "7198cf647113f56041e02abf3eb623692820c5e1")):
        add(name, rev, "https://github.com/google/" + org + "/tree/" + rev, "Apache-2.0")
    relationships.append(dict(spdxElementId="SPDXRef-DOCUMENT", relationshipType="DESCRIBES",
                              relatedSpdxElement="SPDXRef-LeanSynth"))
    document = dict(spdxVersion="SPDX-2.3", dataLicense="CC0-1.0", SPDXID="SPDXRef-DOCUMENT",
                    documentNamespace=URL + "/spdx/" + payloads[PAYLOADS[2]], name=BASE,
                    creationInfo=dict(created=created, creators=["Tool: LeanSynth inventory 1.8.0"]),
                    packages=packages, relationships=relationships)
    spdx = BASE + ".spdx.json"
    write(dist / spdx, document)
    payloads[spdx] = digest((dist / spdx).read_bytes())
    record = dict(repository=URL, commit=commit, version="1.8.0", kernelFiles=267,
                  nativeBuild=built_from, sourceManifest=digest(r["SOURCE_MANIFEST.sha256"]),
                  deploymentManifest=digest(r["SHA256SUMS"]), nativeELF=binaries,
                  kernelManifest=digest((ROOT / "tools/kernel.sha256").read_bytes()),
                  releaseInputs=payloads,
                  procedure="Makefile, tools/portable/build.py and docs/distribution.md")
    write(dist / (BASE + ".provenance.json"), record)
    (dist / "release.pub").write_bytes((ROOT / "tools/release.pub").read_bytes())
    names = [*payloads, BASE + ".provenance.json", "release.pub"]
    items = []
    for name in names:
        line = f"{digest((dist / name).read_bytes())}  {name}\n".encode()
        items.append(line)
        if name in PAYLOADS:
            (dist / (name + ".sha256")).write_bytes(line)
    (dist / "SHA256SUMS").write_bytes(b"".join(items))
    print("Inventory contains", len(packages), "packages and", len(binaries), "ELF files.")


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("--dist", type=Path, default=ROOT / "dist")
    p.add_argument("--native", choices=("rebuilt", "preserved"), required=True)
    args = p.parse_args()
    generate(args.dist, args.native)
