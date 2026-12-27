"""Generate V84 structural proposals without accessing measurements or reference runs."""

from importlib import import_module
from semantic80 import Skip

FAMILIES = ("wide84", "arith84", "joint84")


def transform(k, src, d, conf, grid):
    assert k in FAMILIES
    fn = import_module(k).run
    return fn(src, d, conf["load"]) if k == "arith84" else fn(src, d, conf, grid)
