#!/bin/bash
# Resolve symlinks, preserve the caller's working directory, isolate the shipped runtime.
set -euo pipefail
entry=$(readlink -f -- "$0")
root=${entry%/*}
case "$root" in *:*) echo "Choose an installation path without a colon." >&2; exit 2;; esac
if [[ $OSTYPE != linux* || $HOSTTYPE != x86_64 ]]; then
    echo "This package requires Linux x86-64 (or x64 WSL2)." >&2
    exit 2
fi
unset PYTHONSTARTUP PYTHONUSERBASE PYTHONINSPECT PYTHONOPTIMIZE PYTHONWARNINGS PYTHONPYCACHEPREFIX PYTHONPLATLIBDIR TCLLIBPATH
export PYTHONHOME="$root/runtime" PYTHONPATH="$root/runtime/pkgs:$root/python"
export PYTHONDONTWRITEBYTECODE=1 PYTHONNOUSERSITE=1 PYTHONUTF8=1
export TCL_LIBRARY="$root/runtime/tcl8.6"
export LD_LIBRARY_PATH="$root/runtime/lib"
export PATH="$root/runtime/bin:$PATH"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
case "${entry##*/}" in
    tclsh) exec "$root/runtime/bin/tclsh" "$@" ;;
    python3) exec "$root/runtime/bin/python3" -B -S "$@" ;;
    leansynth) exec "$root/runtime/bin/python3" -B -S "$root/src/cli.py" "$@" ;;
    *) echo "Keep the original launcher names." >&2; exit 2 ;;
esac
