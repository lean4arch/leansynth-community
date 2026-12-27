"""Install only manifested release files into a new, versioned directory."""
import argparse
import hashlib
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]


def install(prefix):
    if not (ROOT / "SOURCE_MANIFEST.sha256").is_file():
        raise SystemExit("Run this installer from the extracted Linux package.")
    parent = prefix.expanduser().resolve()
    target = parent / "leansynth-1.8.0"
    if target.exists() or target.is_symlink() or ":" in str(target):
        raise SystemExit("Choose a fresh prefix without a colon.")
    parent.mkdir(parents=True, exist_ok=True)
    manifest = (ROOT / "SHA256SUMS").read_bytes()
    with TemporaryDirectory(dir=parent) as tmp:
        dest = Path(tmp) / "install"
        for line in manifest.decode().splitlines():
            h, key = line.split("  ", 1)
            src = ROOT / key
            if (not src.is_file() or src.resolve() != src or not src.is_relative_to(ROOT)
                    or Path(key).is_absolute() or ".." in Path(key).parts
                    or hashlib.sha256(src.read_bytes()).hexdigest() != h):
                raise SystemExit("Package integrity check failed.")
            out = dest / key
            out.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(src, out)
        (dest / "SHA256SUMS").write_bytes(manifest)
        subprocess.run([dest / "leansynth", "doctor", "--strict"], check=True)
        dest.rename(target)
    print(target / "leansynth")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--prefix", type=Path, default=Path.home() / ".local" / "opt")
    install(parser.parse_args().prefix)
