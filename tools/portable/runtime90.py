"""Locate the read-only runtime and bind tables only for the bundled flow."""

from functools import lru_cache
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[1]
CACHE = ROOT / "runtime/cache"
FRONTEND = ROOT / "runtime/bin/leaneda_native_v76"


def verify(paths):
    for path, expected in paths.items():
        with (ROOT / path).open("rb") as stream:
            h = sha256()
            for chunk in iter(lambda: stream.read(1024 * 1024), b""):
                h.update(chunk)
            if h.hexdigest() != expected:
                raise RuntimeError(f"Checksum failed for {path}. Extract a fresh copy.")


@lru_cache(maxsize=1)
def check_optimizer():
    manifest = json.loads((ROOT / "runtime/cache.json").read_bytes())
    key = "runtime/cache/polish80"
    verify({key: manifest[key]})
    if not os.access(CACHE / "polish80", os.X_OK):
        raise RuntimeError(
            "The prebuilt optimizer is missing or cannot execute. Check mount options."
        )


@lru_cache(maxsize=1)
def prepare():
    check_optimizer()
    verify(json.loads((ROOT / "runtime/cache.json").read_bytes()))
    return json.loads((CACHE / "moves.json").read_bytes())


def activate():
    # Both paths use this prebuilt binary. Importing the optimizer or its
    # cell catalog here would freeze the wrong library in a quality worker.
    os.environ["LS80_CACHE"] = str(CACHE)


def bind_bundled():
    """Bind the precomputed default tables after the worker mode is known."""
    import techcontext
    if techcontext.active is not None:
        return
    prepare()
    import polish80

    if polish80.CACHE != CACHE or polish80.BINARY != CACHE / "polish80":
        raise RuntimeError("Optimizer loaded before runtime initialization")
    polish80.prepare = prepare


def check():
    try:
        import numpy as np
        import tomli

        np.dot([1.0], [1.0])
        tcl = subprocess.run(
            ["tclsh"],
            input="puts [info patchlevel]\n",
            timeout=10,
            text=True,
            capture_output=True,
            check=True,
        )
        if not tcl.stdout.startswith("8.6."):
            raise RuntimeError("Tcl 8.6 unavailable")
        prepare()
        verify(json.loads((ROOT / "runtime/native.json").read_bytes()))
        # Resolve native shared dependencies without starting a synthesis job.
        import ctypes

        ctypes.CDLL("libstdc++.so.6")._ZSt28__throw_bad_array_new_lengthv
        if not os.access(FRONTEND, os.X_OK):
            raise RuntimeError("RTL frontend missing or cannot execute")
    except Exception as exc:
        return f"{exc}. Extract the Linux x86-64 package again on an executable filesystem."
    return ""
