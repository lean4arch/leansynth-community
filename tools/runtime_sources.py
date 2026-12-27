"""Assemble exact vendor source records without extracting third-party archives."""
import argparse
import hashlib
import io
from pathlib import Path
import tarfile
import time
from urllib.request import urlopen

GCC = "https://snapshot.ubuntu.com/ubuntu/20260401T000000Z/pool/main/g/gcc-12/"
XZ = "https://archive.ubuntu.com/ubuntu/pool/main/x/xz-utils/"
ARTIFACT = "LeanSynth-1.8.0-runtime-sources.tar"
RECORDS = {
    "gcc-12_12.3.0-1ubuntu1~22.04.3.dsc": (GCC, "ec040a1fa94186bd53535f7156e086e67863bb55836ae7fd7fef64f1ab66b04d"),
    "gcc-12_12.3.0.orig.tar.gz": (GCC, "62b0fc89b6d41f9df2470d0fb4995f6ff5885f910518a2c6a44a6888ea5a9ea1"),
    "gcc-12_12.3.0-1ubuntu1~22.04.3.debian.tar.xz": (GCC, "44074c3d5e7d97365f1f7b45291ade2ee40ed6300176530d912e7cc0ceba77ab"),
    "xz-utils_5.2.5-2ubuntu1.2.dsc": (XZ, "3c61a0ac421477b976f2b31e5f62d90438c6bf15846f45a850bec4cc1919c6a2"),
    "xz-utils_5.2.5.orig.tar.xz": (XZ, "3e1e518ffc912f86608a8cb35e4bd41ad1aec210df2a47aaa1f95e7f5576ef56"),
    "xz-utils_5.2.5.orig.tar.xz.asc": (XZ, "6efc0075a58912e640119d2b52ef7d1518b260d8720fadc73df21ab7fc727624"),
    "xz-utils_5.2.5-2ubuntu1.2.debian.tar.xz": (XZ, "602bf9898bea5ae02284e16c7a2a52cb8e0086b5bea406e7f50999464260c287"),
}


def checked(name, raw):
    if hashlib.sha256(raw).hexdigest() != RECORDS[name][1]:
        raise ValueError("vendor file checksum failure")
    return raw


def verify(path):
    with tarfile.open(path, "r|") as archive:
        files = set()
        for m in archive:
            if (m.name not in RECORDS or not m.isfile() or m.size > 100000000 or m.name in files
                    or m.uid or m.gid or m.uname or m.gname or m.mtime or m.pax_headers):
                raise ValueError("unexpected vendor record")
            checked(m.name, archive.extractfile(m).read())
            files.add(m.name)
        if files != set(RECORDS):
            raise ValueError("missing vendor record")
    print("Verified all seven Ubuntu source records.")


def assemble(output, cache):
    cache.mkdir(parents=True, exist_ok=True)
    output.mkdir(exist_ok=True)
    target = output / ARTIFACT
    with tarfile.open(target, "w", format=tarfile.GNU_FORMAT) as ar:
        for name, (base, _) in RECORDS.items():
            path = cache / name
            if not path.exists():
                for attempt in range(3):
                    try:
                        with urlopen(base + name, timeout=180) as response:
                            path.write_bytes(checked(name, response.read(100000001)))
                        break
                    except OSError:
                        if attempt == 2:
                            raise
                        time.sleep(3)
            data = checked(name, path.read_bytes())
            m = tarfile.TarInfo(name)
            m.size = len(data)
            ar.addfile(m, io.BytesIO(data))
            print(name, len(data), flush=True)
    verify(target)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--check", type=Path)
    p.add_argument("--output", type=Path, default=Path("dist"))
    p.add_argument("--cache", type=Path, default=Path("build/vendor"))
    a = p.parse_args()
    if a.check:
        verify(a.check)
    else:
        assemble(a.output, a.cache)
