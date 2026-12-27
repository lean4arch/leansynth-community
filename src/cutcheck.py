"""Check a mapped cover against a NAND network using local Boolean identities.

The generated wire suffix suggests a reference literal. Only an exhaustive
truth-table check can establish the correspondence. Every proved predecessor
may then be used as a symbolic input, even when actual inputs are correlated.
"""
import re


class Inconclusive(ValueError):
    pass


def _require(condition):
    if not condition:
        raise Inconclusive("incomplete cut correspondence")


def _reference(net):
    # Even literals are positive, odd literals denote Boolean complements.
    literals = {"1'b0": 0, "1'b1": 1}
    literals.update({name: 2*i for i, name in enumerate(net.inputs, 1)})
    nodes = [None] * (len(net.inputs) + 1)
    pairs = {}
    for name, (signals, table) in net.gates.items():
        if len(signals) == 1 and table == 2:
            literals[name] = literals[signals[0]]
            continue
        _require(len(signals) == 2 and table == 7)
        u, v = sorted(literals[s] for s in signals)
        if not u or u == (v ^ 1):
            literals[name] = 1
        elif u == 1 or u == v:
            literals[name] = v ^ 1
        else:
            if (u, v) not in pairs:
                pairs[u, v] = 2 * len(nodes)
                nodes.append((u, v))
            literals[name] = pairs[u, v] ^ 1
    return nodes, literals


def _local(nodes, target, args, table):
    # Up to 64 assignments to distinct *unsigned* predecessor literals.
    basis = sorted({s >> 1 for s in args if s > 1})
    width = 1 << len(basis)
    mask = (1 << width) - 1
    known = {0: 0}
    for j, key in enumerate(basis):
        known[key] = sum(1 << i for i in range(width) if i & (1 << j))

    def value(lit, depth=0):
        key = lit >> 1
        if key not in known:
            _require(depth < 80 and nodes[key] is not None and len(known) < 4096)
            a, b = nodes[key]
            known[key] = value(a, depth+1) & value(b, depth+1)
        return known[key] ^ (mask if lit & 1 else 0)

    inputs = [value(x) for x in args]
    actual = 0
    for assignment in range(width):
        pos = sum(((x >> assignment) & 1) << i for i, x in enumerate(inputs))
        actual |= ((table >> pos) & 1) << assignment
    _require(actual == value(target))


def _compose(args, table):
    """Evaluate an emitted root together with its one-level helper functions."""
    boundary = []
    terms = []
    for arg in args:
        incoming, truth = arg if isinstance(arg, tuple) else ((arg,), 2)
        places = []
        for wire in incoming:
            if wire not in boundary:
                boundary.append(wire)
            places.append(boundary.index(wire))
        terms.append((places, truth))
    _require(1 <= len(boundary) <= 6)
    result = 0
    for word in range(1 << len(boundary)):
        address = 0
        for i, (indices, truth) in enumerate(terms):
            row = sum(((word >> pos) & 1) << k for k, pos in enumerate(indices))
            address |= ((truth >> row) & 1) << i
        result |= ((table >> address) & 1) << word
    return boundary, result


def prove(reference, mapped):
    """Return the checked output count, or None when the proof does not apply."""
    try:
        _require(reference.inputs == mapped.inputs and reference.outputs == mapped.outputs)
        nodes, literals = _reference(reference)
        proved = {x: literals[x] for x in [*reference.inputs, "1'b0", "1'b1"]}
        outputs = set(reference.outputs)
        helpers, used = {}, set()
        count = 0
        for wire, signals, table in mapped.validate():
            _require(1 <= len(signals) <= 6)
            if wire not in outputs and re.fullmatch(r"ls_x*aux_\d+", wire):
                # Untrusted internal wires receive no reference identity. Each
                # root using one must prove the entire composition independently.
                helpers[wire] = (tuple(proved[s] for s in signals), table)
                count += 1
                continue
            if wire not in outputs and re.fullmatch(r"ls_x*unused_\d+_\d+", wire):
                # No proof fact is added: a downstream dependency will fail.
                _require(all(s in proved or s in helpers for s in signals))
                continue
            args = [helpers[s] if s in helpers else proved[s] for s in signals]
            if helpers and any(s in helpers for s in signals):
                used.update(s for s in signals if s in helpers)
                args, table = _compose(args, table)
            if wire in outputs:
                target = literals[wire]
            else:
                hint = re.fullmatch(r"ls_(?:phase_)?x*n([0-9]{1,10})", wire)
                if hint is None:
                    hint = re.fullmatch(r"ls_x*pad_([0-9]{1,10})_\d+", wire)
                _require(hint is not None)
                target = int(hint[1])
                _require(2 <= target < 2 * len(nodes))
                count += 1
            _local(nodes, target, args, table)
            proved[wire] = target
        _require(used == helpers.keys())
        _require(all(proved[name] == literals[name] for name in outputs))
        return count
    except (KeyError, IndexError, ValueError):
        return None
