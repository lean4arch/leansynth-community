"""Independent exact cut sweeping followed by global ABC CEC.

The two input objects are analysis90 networks, with cell truth tables already
resolved.  Neither identifiers nor sample words justify a merge.  Every
substitution is an exact Boolean simplification or a proved _equal identity.
The residual BLIFs keep the original primary inputs, including correlations
of reconvergent internal nets.  No unproved cut is exported as a free input.
"""

from functools import lru_cache
import math
from pathlib import Path
from random import Random
import re
import shutil
import subprocess
import tempfile

@lru_cache(1024)
def _formula(n, table):
    """A Shannon decision tree pruned where both cofactors agree.

    Its leaves are disjoint cubes covering every input assignment.
    Positive positions require a zero input. Negative positions require one.
    """
    if not 1 <= n <= 6 or not 0 <= table < 1 << (1 << n):
        raise ValueError("bad truth table")

    def walk(bits, k, prefix):
        if bits == 0 or bits == (1 << (1 << k)) - 1:
            yield (prefix, bool(bits))
            return
        h = 1 << (k - 1)
        left, right = bits & ((1 << h) - 1), bits >> h
        if left == right:
            yield from walk(left, k - 1, prefix)
        else:
            yield from walk(left, k - 1, prefix + (k,))
            yield from walk(right, k - 1, prefix + (-k,))

    return tuple(walk(table, n, ()))


@lru_cache(10)
def _columns(n):
    mask = (1 << (1 << n)) - 1
    return mask, tuple((mask // ((1 << (1 << i)) + 1)) << (1 << i) for i in range(n))


def _word(args, table, mask):
    if len(args) == 2 and table == 8:
        return args[0] & args[1]
    if len(args) == 2 and table == 7:
        return mask ^ (args[0] & args[1])
    if len(args) == 1:
        return (0, mask ^ args[0], args[0], mask)[table]
    # Evaluate a complete sum of disjoint Shannon cubes.
    result = 0
    for prefix, positive in _formula(len(args), table):
        if not positive:
            continue
        x = mask
        for p in prefix:
            x &= mask ^ args[p - 1] if p > 0 else args[-p - 1]
        result |= x
    return result


def _equal(nodes, fresh, target, pi):
    """Prove equality over independent common frontier variables, with no
    reliance on internal names, simulation, or structural labels of the mapper.
    Conservative width/work caps leave undecided cones to complete CEC.
    """
    positive = {fresh}
    old = {abs(target)}
    removed = []
    for _ in range(64):
        if positive == old:
            break
        # Always expand the last mismatching topological vertex. No expanded
        # vertex can reappear as a child in the remaining computation.
        v = max(positive ^ old)
        if v <= pi:
            break
        side = positive if v in positive else old
        side.remove(v)
        side.update(abs(x) for x in nodes[v][0] if abs(x) > 1)
        removed.append(v)
    leaves = (positive | old) - {1}
    if len(leaves) > 11:
        return False
    mask, cols = _columns(len(leaves))
    values = dict(zip(leaves, cols))
    values[1] = mask

    def get(x):
        return values[x] if x > 0 else mask ^ values[-x]

    for j in reversed(removed):
        args, table = nodes[j]
        values[j] = _word(tuple(get(x) for x in args), table, mask)
    return values[fresh] == get(target)


_HINT = re.compile(r"ls_(?:phase_)?x*(?:n(\d{1,10})|pad_(\d{1,10})_\d+)")


@lru_cache(2048)
def _restricted(pins, table):
    """Tie constants and repeated inputs by exact table restriction."""
    n = max(map(abs, pins)) - 1
    result = 0
    for row in range(1 << n):
        index = 0
        for k, pin in enumerate(pins):
            bit = 1 if abs(pin) == 1 else ((row >> (abs(pin) - 2)) & 1)
            index |= (bit ^ (pin < 0)) << k
        result |= ((table >> index) & 1) << row
    return result


def _normal(args, table):
    """Return signed output phase, fanins and exact function (or a literal).

    Literals +/-1 are constants.  All other indices refer to previous nodes.
    """
    n = len(args)
    if not 1 <= n <= 6 or type(table) is not int or not 0 <= table < 1 << (1 << n):
        raise ValueError("bad Boolean function")
    if n == 1:
        return (-1, -args[0], args[0], 1)[table]
    if n == 2 and table in (7, 8):
        a, b = args
        sign = 1 if table == 8 else -1
        if a == -1 or b == -1 or a == -b:
            return -sign
        if a == 1 or a == b:
            return sign * b
        if b == 1:
            return sign * a
        return sign, (a, b) if a <= b else (b, a), 8
    unique = tuple(dict.fromkeys(abs(v) for v in args if abs(v) != 1))
    if len(unique) != n:
        pins = tuple(x if abs(x) == 1 else (unique.index(abs(x))+2) * (1 if x > 0 else -1)
                     for x in args)
        table = _restricted(pins, table)
        args, n = unique, len(unique)
    mask = (1 << (1 << n)) - 1
    if table == 0 or table == mask:
        return 1 if table else -1
    if n == 1:
        return args[0] if table == 2 else -args[0]
    if n == 2 and table not in (6, 9) and table.bit_count() in (1, 3):
        neg = table.bit_count() == 3
        row = (table ^ (15 if neg else 0)).bit_length() - 1
        a, b = tuple(x if (row >> i) & 1 else -x for i, x in enumerate(args))
        return (-1 if neg else 1), (a, b) if a <= b else (b, a), 8
    return 1, args, table


def _reduce(gold, net):
    """Return the shared signed DAG and the unproved output pairs only."""
    pi = len(gold.inputs) + 1
    names = {"1'b0": -1, "1'b1": 1, **{k: i for i, k in enumerate(gold.inputs, 2)}}
    rng = Random(5607)
    width = min(len(gold.inputs), 512)
    mask = (1 << (576 + 2 * width)) - 1

    def samples(j):
        v = low = high = rng.getrandbits(64)
        for _ in range(4):
            low &= rng.getrandbits(64)
            high |= rng.getrandbits(64)
            v = (v << 128) | (high << 64) | low
        one = 1 << (j % width)
        return (((v << width) | one) << width) | ((1 << width) - 1 - one)

    words = [0, mask] + [samples(j) for j in range(pi - 1)]
    nodes = [None] * (pi + 1)
    structural = {}
    lookup = {}

    def word(v):
        return words[v] if v > 0 else mask ^ words[-v]

    def record(v, signature):
        # Use a single bucket for both phases.  Caps only limit proposals.
        if signature & 1:
            v, signature = -v, mask ^ signature
        old = lookup.get(signature)
        if old is None:
            lookup[signature] = v
        elif type(old) is int:
            lookup[signature] = [old, v]
        elif len(old) < 16:
            old.append(v)
        else:
            old[-1] = v

    def candidates(name, phase, signature, args):
        hint = _HINT.fullmatch(name)
        if hint:
            q = int(hint[1] or hint[2])
            v = (q // 2 + 1) * (-phase if q & 1 else phase)
            if abs(v) < boundary and word(v) == signature:
                yield v
        direction = -1 if signature & 1 else 1
        bucket = lookup.get(signature ^ mask if direction == -1 else signature)
        if type(bucket) is int:
            yield direction * bucket
        elif bucket:
            last = max((abs(x) for x in args if abs(x) < boundary), default=1)
            for v in sorted(bucket, key=lambda t: abs(abs(t) - last))[:5]:
                yield direction * v

    def lower(entries, reference):
        wires = names.copy()
        for dst, src, truth in entries:
            normal = _normal(tuple(wires[s] for s in src), truth)
            if type(normal) is int:
                wires[dst] = normal
                continue
            phase, args, table = normal
            key = args, table
            if key in structural:
                wires[dst] = phase * structural[key]
                continue
            signature = _word(tuple(map(word, args)), table, mask)
            ident = len(nodes)
            nodes.append(key)
            result = ident
            if reference:
                record(ident, signature)
            else:
                seen = set()
                for target in candidates(dst, phase, signature, args):
                    if target not in seen and _equal(nodes, ident, target, pi):
                        result = target
                        nodes.pop()
                        break
                    seen.add(target)
            if result == ident:
                words.append(signature)
            structural[key] = result
            wires[dst] = phase * result
        return tuple(wires[k] for k in gold.outputs)

    for ident in range(1, pi + 1):
        record(ident, words[ident])
    # Prefer the emitted order for the NAND image so literal-number hints can
    # accelerate proposals.  Both networks still undergo complete validation.
    for _ in gold.validate():
        pass
    known = set(names)
    for dst, (src, _) in gold.gates.items():
        if not known.issuperset(src):
            ordered = False
            break
        known.add(dst)
    else:
        ordered = True
    del known
    entries = ((k, *pair) for k, pair in gold.gates.items()) if ordered else gold.validate()
    ref = lower(entries, True)
    boundary = len(nodes)
    dut = lower(net.validate(), False)
    unresolved = tuple((x, y) for x, y in zip(ref, dut) if x != y)
    # A signature mismatch identifies a possible concrete counterexample.
    # Replay the vector on the two *original* networks before reporting it.
    witness = None
    for x, y in unresolved:
        delta = word(x) ^ word(y)
        if delta:
            bit = (delta & -delta).bit_length() - 1
            witness = {k: (words[i] >> bit) & 1 for i, k in enumerate(gold.inputs, 2)}
            break
    return pi, nodes, unresolved, witness


@lru_cache(2048)
def _rows(signs, truth):
    """Write a complete ON-set in the same least-significant-pin convention."""
    n = len(signs)
    flip = sum(int(s) << i for i, s in enumerate(signs))
    return "".join(format(j, f"0{n}b")[::-1] + " 1\n" for j in range(1 << n)
                   if (truth >> (j ^ flip)) & 1)


def _blif(dest, pi, nodes, outputs):
    # Backward slicing on the reduced *full* graph. Every used internal wire
    # is still defined by its fanins down to the original PIs and constants.
    live = set()
    stack = [abs(v) for v in outputs]
    while stack:
        v = stack.pop()
        if v > pi and v not in live:
            live.add(v)
            stack.extend(abs(x) for x in nodes[v][0])
    with dest.open("w", encoding="ascii", newline="\n") as f:
        f.write(".model circuit\n")
        for i in range(2, pi + 1, 100):
            print(".inputs", *(f"w{j}" for j in range(i, min(i+100, pi+1))), file=f)
        for i in range(0, len(outputs), 100):
            print(".outputs", *(f"o{j}" for j in range(i, min(i+100, len(outputs)))), file=f)
        f.write(".names w1\n1\n")
        for v in sorted(live):
            args, truth = nodes[v]
            if any(abs(x) >= v for x in args) or len(set(map(abs, args))) != len(args):
                raise ValueError("non-causal or duplicate BLIF fanin")
            print(".names", *(f"w{abs(x)}" for x in args), f"w{v}", file=f)
            f.write(_rows(tuple(x < 0 for x in args), truth))
        for i, v in enumerate(outputs):
            f.write(f".names w{abs(v)} o{i}\n{int(v > 0)} 1\n")
        f.write(".end\n")
    return len(live)


def _status(code, log):
    log = re.sub(r"\x1b\[[0-9;]*m", "", log)
    reports = re.findall(r"(?im)^\s*(?:ABC:\s*)?Networks are ([^\r\n]+)", log)
    if code or len(reports) != 1 or re.search(
            r"(?i)\b(?:error|fatal|aborted|timeout|undecided|inconclusive|unknown)\b"
            r"|time limit|timed out|assertion|usage:|cannot open", log):
        return "unverified"
    if re.match(r"(?i)^not equivalent\b", reports[0]):
        return "fail"
    if not re.search(r"(?i)\bfailed\b", log) and re.fullmatch(
            r"(?i)equivalent(?: after structural hashing)?\."
            r"(?:\s+Time\s*=\s*\d+(?:\.\d+)?\s+sec\.?)?\s*", reports[0]):
        return "pass"
    return "unverified"


def _abc(program, directory, timeout):
    proc = subprocess.run(
        [str(Path(program).absolute()), "-s", "-c", "cec gold.blif mapped.blif"],
        cwd=directory, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT, text=True, errors="replace", timeout=timeout,
        check=False,
    )
    return _status(proc.returncode, proc.stdout)


def verify_detailed(gold, net, timeout=120):
    """Check two analysis90 networks, with an optional ABC time limit in seconds.

    unresolved_outputs counts the obligations *after* exact local rewriting,
    before ABC. Only status indicates whether the whole proof succeeded.
    """
    report = dict(status="unverified", method="interface", outputs=None,
                  locally_proved_outputs=0, unresolved_outputs=None)
    try:
        report.update(outputs=len(gold.outputs), unresolved_outputs=len(gold.outputs))
        if not gold.inputs or not gold.outputs:
            return dict(report, message="Expected nonempty primary inputs and outputs.")
        if ((gold.name, gold.ports, gold.interface) != (net.name, net.ports, net.interface)
                or set(gold.inputs) != set(net.inputs) or set(gold.outputs) != set(net.outputs)):
            return dict(report, status="fail", message="Mapped module interface differs.")
        report["method"] = "exhaustive cut sweep"
        pi, nodes, pairs, witness = _reduce(gold, net)
        report.update(locally_proved_outputs=len(gold.outputs) - len(pairs),
                      unresolved_outputs=len(pairs))
        if not pairs:
            return dict(report, status="pass", message="All outputs proved by local identities.")
        if witness is not None:
            expected, actual = gold.simulate(witness, 1), net.simulate(witness, 1)
            for pin, value in expected.items():
                if value != actual[pin]:
                    return dict(report, status="fail", method="counterexample replay",
                                message=f"Output {pin} differs.", counterexample=witness,
                                output=pin, expected=value, actual=actual[pin])
            return dict(report, message="The proposed counterexample could not be replayed.")
        if not math.isfinite(timeout) or timeout <= 0:
            return dict(report, message="Local proof incomplete. ABC checking disabled.")
        program = shutil.which("yosys-abc") or shutil.which("berkeley-abc")
        if not program:
            return dict(report, message="Local proof incomplete. Install yosys-abc or berkeley-abc.")
        report["method"] = "exhaustive cut sweep + ABC CEC"
        with tempfile.TemporaryDirectory(prefix="leansynth-cec-") as tmp:
            d = Path(tmp)
            left, right = zip(*pairs)
            _blif(d / "gold.blif", pi, nodes, left)
            _blif(d / "mapped.blif", pi, nodes, right)
            status = _abc(program, d, timeout)
        messages = {
            "pass": "ABC proved every remaining output equivalent.",
            "fail": "ABC found a difference on the remaining outputs.",
            "unverified": "No conclusive ABC result on the remaining outputs.",
        }
        return dict(report, status=status, message=messages[status])
    except subprocess.TimeoutExpired:
        return dict(report, message=f"ABC timed out after {timeout} seconds.")
    except (OSError, ValueError, KeyError, TypeError, IndexError, OverflowError,
            AttributeError, subprocess.SubprocessError) as exc:
        return dict(report, message=f"Unable to establish equivalence: {str(exc)[:240]}")


def verify(gold, net, timeout=120):
    """Return pass, fail or unverified. Simulation agreement is never proof."""
    return verify_detailed(gold, net, timeout)["status"]
