"""Replay a compressor ledger against the original NAND literal identities.

python3 -B ledger81.py counter source.nand FAChain proof.json
python3 -B ledger81.py lookahead FAChain/net.v Look8
An existing ledger is checked without rerunning selection or mapping.
"""

from collections import Counter, defaultdict
import json
import re

if __package__:
    from . import counter81 as c, skip81 as sk
else:
    import counter81 as c, skip81 as sk
from pack75 import tech, pin, cell, wire, prefix
from size75 import load


def require(ok, detail):
    if not ok:
        raise ValueError(detail)


def mapped(path):
    db = load()[0]
    gates = []
    names = set()
    writers = set()
    inputs = {}
    outputs = {}
    uses = defaultdict(list)
    wait = []
    head = []
    decl = set()
    for line in path.read_text().splitlines():
        t = line.strip()
        if not t:
            continue
        if t.startswith(("input ", "output ", "module ")):
            head.append(t)
            continue
        if t.startswith("wire "):
            name = t[5:-1]
            require(re.fullmatch(wire + r"\d+", name) and name not in decl, name)
            decl.add(name)
            continue
        if t == "endmodule":
            continue
        if t.startswith("assign "):
            a, b = t[7:-1].split(" = ")
            if a.startswith(wire):
                z = int(a[len(wire) :])
                require(z not in writers, a)
                inputs[z] = b
                writers.add(z)
            else:
                require(b.startswith(wire) and a not in outputs, a)
                outputs[a] = int(b[len(wire) :])
            continue
        m = cell.match(line)
        require(m is not None, t)
        name = t.split()[1].split("(")[0]
        require(name not in names, name)
        names.add(name)
        k = m[1]
        pins = {p: int(x) for p, x in pin.findall(m[2])}
        _, ins, outs = db[k]
        require(set(pins) == set(ins) | set(outs) and len(pins) == m[2].count("."), (k, pins))
        a = tuple(pins[p] for p in ins)
        b = tuple(pins[p] for p in outs)
        for z in b:
            require(z not in writers, ("driver", z))
            writers.add(z)
        for x in a:
            uses[x].append(len(gates))
        wait.append(len(a))
        gates.append((k, a, b))
    require(all(wire + str(z) in decl for z in writers), "undeclared output")
    ready = list(inputs)
    topo = []
    for x in ready:
        for j in uses[x]:
            wait[j] -= 1
            if wait[j] == 0:
                topo.append(gates[j])
                ready.extend(gates[j][2])
    require(not any(wait) and not set(outputs.values()) - writers, "cycle or floating net")
    return head, inputs, outputs, topo


def word(g, lit, leaves, columns, mask):
    env = dict(zip(leaves, columns))
    env[0] = 0

    def get(x):
        u = x >> 1
        if u not in env:
            require(u > g.n, ("input escapes cut", u, lit, leaves))
            a, b = g.edges[u]
            env[u] = get(a) & get(b)
        return env[u] ^ (mask if x & 1 else 0)

    return get(lit)


def _auxiliary_label(g, fanout, named, leaves, columns, mask, expected, wire_id):
    """Recover a packed fanout driver's literal from its exact cut function.

    Extra distribution wires have no phase bit. Packing may replace a buffer
    by the logic driving its input. Only accept an unambiguous original label
    whose entire cone is covered by the already checked input cut.
    """
    values = dict(zip(leaves, columns))
    values[0] = 0
    ready = list(values)
    matches = []
    for u in ready:
        if u and u in named and values[u] in (expected, expected ^ mask):
            matches.append(2 * u + int(values[u] != expected))
        for v in fanout.get(u, ()):
            if v in values:
                continue
            a, b = g.edges[v]
            if a >> 1 in values and b >> 1 in values:
                left = values[a >> 1] ^ (mask if a & 1 else 0)
                right = values[b >> 1] ^ (mask if b & 1 else 0)
                values[v] = left & right
                ready.append(v)
    require(len(matches) == 1, ("unresolved auxiliary literal", wire_id, len(matches)))
    return matches[0]


# These limits apply only to a failed independent cut. Exceeding a limit
# leaves the original verification failure in force.
_MAX_VISITS = 250_000
_MAX_SPLITS = 4_096
_MAX_DEPTH = 64


def _impossible(g, assumptions, work):
    """Prove that a conjunction of signed AIG literals cannot all hold.

    An asserted AND requires both inputs. An asserted complement of an AND
    requires at least one complemented input. The remaining disjunctions are
    split into disjoint cases. No name, estimated support or sample is used.
    Only a polarity conflict (or two proved conflicting branches) yields True.
    """
    def search(known, pending, clauses, depth):
        while True:
            while pending:
                work["visits"] += 1
                if work["visits"] > _MAX_VISITS:
                    return False
                lit = pending.pop()
                if (lit ^ 1) in known:
                    return True
                if lit in known:
                    continue
                known.add(lit)
                if lit >> 1 <= g.n:
                    continue
                a, b = g.edges[lit >> 1]
                if lit & 1:
                    clauses.append((a ^ 1, b ^ 1))
                else:
                    pending.extend((a, b))
            work["visits"] += len(clauses)
            if work["visits"] > _MAX_VISITS:
                return False
            undecided = []
            for a, b in clauses:
                if a in known or b in known:
                    continue
                if (a ^ 1) in known:
                    pending.append(b)
                elif (b ^ 1) in known:
                    pending.append(a)
                else:
                    undecided.append((a, b))
            clauses = undecided
            if not pending:
                break
        if not clauses or depth >= _MAX_DEPTH or work["splits"] >= _MAX_SPLITS:
            return False
        # (a OR b) is exactly a OR ((NOT a) AND b).
        a, b = clauses.pop()
        work["splits"] += 1
        return (search(known.copy(), [a], clauses.copy(), depth + 1)
                and search(known, [a ^ 1, b], clauses, depth + 1))

    # Literal one is true, literal zero is false. The two phases of every
    # other node are likewise exact complements.
    return search({1}, list(assumptions), [], 0)


def _reconvergent(g, leaves, targets, truth, expected, checked):
    """Close every independent-cut discrepancy by exact, bounded expansion.

    If the original output escapes the proposed cut, its value is unknown.
    In that case exclude the opposite output on *every* assignment instead.
    """
    if (len(leaves) > 6 or len(targets) != len(expected) or not targets
            or (truth is not None and len(truth) != len(expected))):
        return False
    work = Counter()
    for row in range(1 << len(leaves)):
        if truth is not None and all(((x ^ y) >> row) & 1 == 0 for x, y in zip(truth, expected)):
            continue
        # Columns in word() are the unsigned AIG nodes. Pin inversion has
        # already been accounted for in the mapped table.
        needs = [(v << 1) | (1 ^ ((row >> i) & 1)) for i, v in enumerate(leaves)]
        if truth is not None:
            if not _impossible(g, needs, work):
                return False
        else:
            for lit, value in zip(targets, expected):
                opposite = lit ^ ((value >> row) & 1)
                if not _impossible(g, [*needs, opposite], work):
                    return False
        work["rows"] += 1
    if not work["rows"]:
        return False
    checked["reconvergent_cells"] += 1
    checked["reconvergent_rows"] += work["rows"]
    checked["reconvergent_splits"] += work["splits"]
    checked["reconvergent_visits"] += work["visits"]
    return True


def verify_counter(src, dest, tiles):
    head, pi, po, g = c.cone81.parse(src)
    observed, inputs, outputs, topo = mapped(dest)
    require(list(map(str.strip, head)) == observed, "port declarations")
    db = load()[0]
    _, expr, _, _, _, table = tech()
    reserved = set()
    levels = Counter()
    for args, s, carry in tiles:
        require(len(args) in (2, 3), "tile arity")
        require(max(x >> 1 for x in args) < min(s >> 1, carry >> 1), "backwards tile")
        for z in (s, carry):
            require(g.n < z >> 1 < len(g.edges) and z >> 1 not in reserved, z)
            reserved.add(z >> 1)
    active = {x >> 1 for p, x in po}
    active.update(x >> 1 for args, s, t in tiles for x in args)
    residual = []
    for i in reversed(range(g.n + 1, len(g.edges))):
        if i in reserved or i not in active:
            continue
        residual.append(i)
        active.update(x >> 1 for x in g.edges[i])
    # Assign each physical literal a semantic label in the original AIG.
    ids = [i * 2 for i in range(g.n + 1)]
    ids.extend(z for args, s, carry in tiles for z in (s, carry))
    ids.extend(i * 2 for i in reversed(residual))
    alias = {}
    fanout = None
    aux_start = 2 * len(ids)

    def ref(x):
        if x in alias:
            return alias[x]
        require(x >> 1 < len(ids), ("unlabelled wire", x))
        return ids[x >> 1] ^ (x & 1)

    require(
        inputs == {0: "1'b0", 1: "1'b1", **{2 * i: p for i, p in enumerate(pi, 1)}}, "PI connection"
    )
    checked = Counter()
    for k, ins, outs in topo:
        kind = k[len(prefix) :].rsplit("_", 1)[0]
        actual = tuple(ref(w) for w in ins)
        if kind == "buf":
            require(len(ins) == len(outs) == 1 and table(expr[k], [2]) & 3 == 2, k)
            if outs[0] >> 1 >= len(ids):
                alias[outs[0]] = actual[0]
            require(ref(outs[0]) == actual[0], "buffer")
            checked["buffers"] += 1
            continue
        leaves = sorted(set(x >> 1 for x in actual) - {0})
        mask, cols = sk.vectors(len(leaves))
        env = dict(zip(leaves, cols))
        env[0] = 0
        values = [env[x >> 1] ^ (mask if x & 1 else 0) for x in actual]
        if kind in ("fa", "ha"):
            require(db[k][1:] == db[prefix + kind + "_1"][1:], "arithmetic cell mismatch")
            a, b, ci = values + [0] * (3 - len(values))
            bits = {"SUM": a ^ b ^ ci, "COUT": (a & b) | (a & ci) | (b & ci)}
            expected = tuple(bits[p] for p in db[k][2])
            checked[kind] += 1
        else:
            expected = (table(expr[k], values) & mask,)
            checked["single"] += 1
        if max(outs) >= aux_start:
            if fanout is None:
                named = {x >> 1 for x in ids}
                fanout = defaultdict(list)
                for v in range(g.n + 1, len(g.edges)):
                    for a in g.edges[v]:
                        fanout[a >> 1].append(v)
            for w, value in zip(outs, expected):
                if w >= aux_start:
                    alias[w] = _auxiliary_label(g, fanout, named, leaves, cols, mask, value, w)
        try:
            truth = tuple(word(g, ref(w), leaves, cols, mask) for w in outs)
        except ValueError as exc:
            detail = exc.args[0] if exc.args else None
            if not (isinstance(detail, tuple) and detail and detail[0] == "input escapes cut"):
                raise
            if not _reconvergent(g, leaves, tuple(map(ref, outs)), None, expected, checked):
                raise
        else:
            if truth != expected:
                require(_reconvergent(g, leaves, tuple(map(ref, outs)), truth, expected, checked),
                        ("incorrect mapped function", k, ins, outs, actual, truth, expected))
        depth = 1 + max((levels[w] for w in ins), default=0)
        for w in outs:
            levels[w] = depth
        checked["assignments"] += 1 << len(leaves)
    require({p: ref(x) for p, x in outputs.items()} == dict(po), "PO connection")
    return dict(
        checked,
        logic_levels=max(levels.values(), default=0),
        outputs=len(outputs),
        mapped_cells=len(topo),
        input_nodes=len(g.edges) - 1,
        len_residual=len(residual),
    )


def counter(src, d, ledger):
    if ledger.exists():
        proof = json.loads(ledger.read_text())
        require(
            proof["source"] == sk.sha(src) and proof["result"] == sk.sha(d / "net.v"), "wrong files"
        )
        tiles = proof["tiles"]
    else:
        row = json.loads((d / "done.json").read_text())
        _, _, outs, g = c.cone81.parse(src)
        pairs, _ = c.extract(g, outs, row["stats"]["cuts"])
        selected, dead = c.select(g, outs, c.physical_pairs(pairs), row["variant"] == "Counters")
        tiles = c.orient(g, outs, selected, dead)
        proof = dict(source=sk.sha(src), result=sk.sha(d / "net.v"), tiles=tiles)
    stats = verify_counter(src, d / "net.v", tiles)
    if not ledger.exists():
        proof["verified"] = stats
        ledger.write_text(json.dumps(proof) + "\n")
    return stats


def lookahead(src, d):
    """Replay all certificate blocks and bind each proof to the actual netlist."""
    path = d / "net.v"
    proof = json.loads((d / "certificate.json").read_text())
    require(proof["source"] == sk.sha(src) and proof["result"] == sk.sha(path), "digest mismatch")
    before = mapped(src)
    after = mapped(path)
    require(before[:3] == after[:3], "interface change")
    db = load()[0]
    _, expr, _, _, _, table = tech()
    original = {x: (k, a, b) for k, a, b in before[-1] for x in b}
    current = {x: (k, a, b) for k, a, b in after[-1] for x in b}
    modified = set()
    checked = set()
    assignments = 0
    for block in proof["blocks"]:
        terms = block["terms"]
        terminal = block["carry"]
        sm = block["sum"]
        require(terms[-1][0] == terminal, "endpoint")
        require(len(terms) <= 8 and len(terms) >= 2, "block width")
        leaves = sorted({terms[0][3]} | {t[j] for t in terms for j in (1, 2)})
        mask, cols = sk.vectors(len(leaves))
        env = dict(zip(leaves, cols))
        carry = env[terms[0][3]]
        for i, (z, a, b, x, e) in enumerate(terms):
            require(z not in checked, ("overlap", z))
            checked.add(z)
            k, inputs, outputs = original[z]
            require(k.startswith(prefix + "fa_") and db[k][1:] == db[prefix + "fa_1"][1:], k)
            require(sorted((a, b, x)) == sorted(inputs), "input substitution")
            require(outputs[list(db[k][2]).index("COUT")] == z, "swapped outputs")
            if i:
                u = x
                while u != terms[i - 1][0]:
                    alias, ins, outs = original[u]
                    require(len(ins) == len(outs) == 1, "not a phase wire")
                    carry = table(expr[alias], [carry]) & mask
                    u = ins[0]
            if i == len(terms) - 1:
                require(outputs[list(db[k][2]).index("SUM")] == sm, "swapped sum")
                require(x not in env, "ambiguous sum tap")
                env[x] = carry
            s = env[a] ^ env[b] ^ carry
            carry = (env[a] & env[b]) | ((env[a] ^ env[b]) & carry)
        for z in block["added"]:
            require(z not in modified and z not in env, ("duplicate addition", z))
            require(z in (sm, terminal) or z not in original, ("changed existing node", z))
            modified.add(z)
            k, inputs, outputs = current[z]
            require(outputs == (z,), "not a scalar gate")
            env[z] = table(expr[k], [env[x] for x in inputs]) & mask
        require((env[sm], env[terminal]) == (s, carry), "block mismatch")
        require(1 << len(leaves) == block["assignments"], "assignment count")
        assignments += 1 << len(leaves)
    require(set(current) == set(original) | modified, "driver list")
    for z in set(original) - modified:
        k, a, b = original[z]
        t, v, w = current[z]
        require((a, b) == (v, w) and db[k][1:] == db[t][1:], ("outside proof", z))
    return dict(
        blocks=len(proof["blocks"]),
        assignments=assignments,
        preserved=len(set(original) - modified),
        new=len(modified),
    )
