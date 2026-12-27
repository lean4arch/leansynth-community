"""Compile theorems offline with Lean and validate the portable pattern library.

Regenerate with python tools/compile_rules.py --toolchain leanprover/lean4:v4.30.0
Add --check to compare without writing. --offline only inspects the installed
library and its source and does not imply that any new theorem has been proved.
"""
from argparse import ArgumentParser
from hashlib import sha256
from itertools import product
from pathlib import Path
import json
import os
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "lean/TheoremRules.lean"
DEST = ROOT / "src/theorem_rules.json"
BOOL = {"not": 1, "and": 2, "nand": 2, "or": 2, "xor": 2, "mux": 3}
WORD = {"add": 2, "sub": 2, "mul": 2}
DOMAINS = {"rules": ("Boolean", BOOL), "word_rules": ("Modular", WORD)}
SCHEMA = "leansynth.theorem-rules.v1"


def _ensure(valid, message):
    if not valid:
        raise ValueError(message)


def _shape(expr, grammar):
    if isinstance(expr, str):
        if grammar == BOOL and expr in ("0", "1"):
            return 1, set()
        _ensure(expr in ("a", "b", "c", "d"), "unknown variable")
        return 1, {expr}
    _ensure(isinstance(expr, list) and expr and isinstance(expr[0], str)
            and grammar.get(expr[0]) == len(expr) - 1, "malformed operator")
    cost = 1
    names = set()
    for arg in expr[1:]:
        size, child = _shape(arg, grammar)
        cost += size
        names.update(child)
    return cost, names


def _evaluate(expr, values, mask):
    if isinstance(expr, str):
        return values[expr]
    op, *args = expr
    a = [_evaluate(e, values, mask) for e in args]
    if op == "mux":
        return a[1] if a[0] else a[2]
    if op == "and":
        return a[0] & a[1]
    if op == "or":
        return a[0] | a[1]
    if op == "xor":
        return a[0] ^ a[1]
    if op == "not":
        return 1 ^ a[0]
    if op == "nand":
        return 1 ^ (a[0] & a[1])
    if op == "mul":
        return (a[0] * a[1]) & mask
    if op == "add":
        return (a[0] + a[1]) & mask
    if op == "sub":
        return (a[0] - a[1]) & mask
    raise ValueError("unsupported operator")


def validate(rule, domain):
    """Independently catch errors at the Lean expression to JSON boundary."""
    namespace, grammar = DOMAINS[domain]
    _ensure(isinstance(rule, dict) and set(rule) == {
        "name", "theorem", "direction", "lhs", "rhs"
    }, "unexpected rule fields")
    name = rule["name"]
    _ensure(isinstance(name, str) and re.fullmatch("[a-z][a-z0-9_]*", name)
            and rule["theorem"] == f"LeanSynth.Rewrites.{namespace}.{name}"
            and rule["direction"] in ("forward", "reverse"), "invalid rule provenance")
    lhs, rhs = rule["lhs"], rule["rhs"]
    size, names = _shape(lhs, grammar)
    new_size, rhs_names = _shape(rhs, grammar)
    _ensure(isinstance(lhs, list) and new_size <= size and rhs_names <= names and lhs != rhs,
            f"invalid orientation or binding for {name}")
    # Exhaustive for Bool. Three-bit wraparound here is a translation test
    # only. The Lean proofs quantify the word width.
    mask = 1 if domain == "rules" else 7
    for values in product(range(mask + 1), repeat=len(names)):
        env = dict(zip(sorted(names), values))
        env.update({"0": 0, "1": 1})
        if _evaluate(lhs, env, mask) != _evaluate(rhs, env, mask):
            raise ValueError(f"counterexample to exported {name} at {env}")
    return -size, name


def package(groups):
    _ensure(set(groups) == set(DOMAINS), "missing or extra rule domains")
    names = set()
    content = {}
    for domain, rows in groups.items():
        _ensure(isinstance(rows, list) and rows, "missing theorems in " + domain)
        content[domain] = sorted(rows, key=lambda r: validate(r, domain))
        for row in rows:
            _ensure(row["name"] not in names, "duplicate theorem name")
            names.add(row["name"])
    payload = json.dumps(content, sort_keys=True, separators=(",", ":")).encode()
    source = SOURCE.read_bytes().replace(b"\r\n", b"\n")
    return {"schema": SCHEMA, "source_sha256": sha256(source).hexdigest(),
            "payload_sha256": sha256(payload).hexdigest(), **content}


def compile_lean(toolchain=None):
    cmd = ["lean"]
    if toolchain:
        cmd.append("+" + toolchain)
    cmd.append(str(SOURCE))
    run = subprocess.run(cmd, cwd=ROOT, capture_output=True, text=True, encoding="utf-8")
    if run.returncode:
        raise RuntimeError((run.stdout + run.stderr).strip())
    groups = {key: [] for key in DOMAINS}
    for line in run.stdout.splitlines():
        if line.startswith("LEAN_RULE "):
            rule = json.loads(line[len("LEAN_RULE "):])
            groups[rule.pop("domain")].append(rule)
        elif line.strip():
            raise ValueError("unexpected Lean diagnostic: " + line)
    _ensure(not run.stderr.strip(), "unexpected Lean diagnostic: " + run.stderr)
    return package(groups)


def check_offline(path=DEST):
    library = json.loads(path.read_bytes())
    _ensure(library == package({d: library[d] for d in DOMAINS}),
            "theorem library digest, order or source mismatch")
    return library


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("--toolchain", default=os.getenv("LEAN_RULE_TOOLCHAIN"))
    mode = p.add_mutually_exclusive_group()
    mode.add_argument("--check", action="store_true", help="recompile and compare")
    mode.add_argument("--offline", action="store_true", help="validate the shipped files without Lean")
    args = p.parse_args()
    if args.offline:
        lib = check_offline()
    else:
        lib = compile_lean(args.toolchain)
        if args.check:
            _ensure(lib == check_offline(), "installed library differs from compiled theorems")
        else:
            data = json.dumps(lib, ensure_ascii=True, sort_keys=True, indent=2) + "\n"
            DEST.write_bytes(data.encode("ascii"))
    print("Validated %d Boolean and %d modular rules (%s) %s" % (
        len(lib["rules"]), len(lib["word_rules"]),
        "offline translation checks" if args.offline else "Lean + translation checks",
        lib["payload_sha256"]))


if __name__ == "__main__":
    main()
