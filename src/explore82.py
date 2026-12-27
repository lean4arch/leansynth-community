"""Generate structural candidates. Decisions depend only on logic, technology and constraints."""

from semantic80 import Skip
from polish80 import prepare
from importlib import import_module

FAMILIES = ("wide82", "factor82", "arith82")


def transform(kind, src, d, conf, grid):
    mod = import_module(kind)
    if kind == "arith82":
        return mod.run(src, d, conf["load"])
    return mod.run(src, d, conf, grid)
