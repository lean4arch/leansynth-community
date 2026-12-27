"""Compare all shipped synthesis engine and Lean sources with the frozen distribution."""

from hashlib import sha256
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
MANIFEST = "tools/kernel.sha256"


def check(files=None):
    def read(name):
        return (ROOT / name).read_bytes() if files is None else files[name]

    data = read(MANIFEST)
    if sha256(data).hexdigest() != "e3c52d1278e403e233ad8b5e92bfc4ce66e7013c8a19eb7f314199be547af4dc":
        raise ValueError("unexpected kernel manifest digest")
    entries = data.decode("ascii").splitlines()
    failures = []
    for entry in entries:
        expected, path = entry.split("  ", 1)
        if sha256(read(path)).hexdigest() != expected:
            failures.append(path)
    if failures:
        raise ValueError("synthesis kernel mismatch: " + ", ".join(failures))
    print(f"Synthesis kernel verified ({len(entries)} files).")


if __name__ == "__main__":
    check()
