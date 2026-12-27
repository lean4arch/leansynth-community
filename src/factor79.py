"""CSE on maximally shared AND/inverted-AND regions. Bitwise arithmetic
identities are used only on complete structural matches."""

from collections import Counter
from itertools import combinations


def rewrite(edges, pis, outs, flags):
    refs = Counter(x // 2 for e in edges[1:] for x in e)
    refs.update(x // 2 for _, x in outs)
    stats = Counter()
    # Collapse short unshared regions. Keep large boundaries to bound pair costs.
    cuts = {}
    freq = Counter()
    level = [0] * len(edges)
    for i, (x, y) in enumerate(edges[1:], 1):
        if not x:
            continue
        level[i] = 1 + max(level[x // 2], level[y // 2])
        items = []
        for t in [x, y]:
            if (
                not t & 1
                and refs[t // 2] == 1
                and t // 2 in cuts
                and len(cuts[t // 2]) + len(items) < 9
            ):
                items.extend(cuts.pop(t // 2))
            else:
                items.append(t)
        cuts[i] = sorted(set(items))
    if flags & 1:
        for c in cuts.values():
            freq.update(combinations(c, 2))

    # Extract only actual XOR and MUX patterns. Substitute the common
    # operand outside mutually exclusive arms of an arithmetic selector.
    def sel(x, y):
        if not x & y & 1 or min(x, y) < 2:
            return
        a, b = edges[x // 2], edges[y // 2]
        if not a[0] or not b[0]:
            return
        for i, u in enumerate(a):
            for j, v in enumerate(b):
                if u ^ v == 1:
                    return u, a[1 - i], b[1 - j]

    def xor(l):
        if l < 2:
            return
        z = sel(*edges[l // 2])
        if z and z[1] ^ z[2] == 1:
            # z[0]?z[1]:~z[1] is XNOR. The root is its complement.
            return z[0] & ~1, z[1] & ~1, (z[0] ^ z[1] ^ l) & 1

    new = [None]
    inputs = []
    m = {0: 0, 1: 1}
    uniq = {}

    def add(a, b):
        if a > b:
            a, b = b, a
        if a == 0 or a ^ b == 1:
            return 0
        if a == 1 or a == b:
            return b
        k = (a, b)
        if k not in uniq:
            uniq[k] = 2 * len(new)
            new.append(k)
        else:
            stats["reuse"] += 1
        return uniq[k]

    def mux(s, a, b):
        return add(add(s, a) ^ 1, add(s ^ 1, b) ^ 1) ^ 1

    def re(t):
        return m[t & ~1] ^ (t & 1)

    for a, k in pis:
        m[a] = 2 * len(new)
        inputs.append((m[a], k))
        new.append((0, 0))
    # A region consumed by its parent may be needed by an XOR substitution.
    # Keep a topological image for every node and sweep unreachable nodes later.
    for i, (x, y) in enumerate(edges[1:], 1):
        if not x:
            continue
        z = i * 2
        ctl = sel(x, y) if flags & 2 else None
        if ctl:
            s, a, b = ctl
            u, v = xor(a), xor(b)
            if u and v and a // 2 != b // 2 and refs[a // 2] == refs[b // 2] == 1:
                common = set(u[:2]) & set(v[:2])
                if common:
                    q = min(common)
                    t = mux(re(s), re(u[0] ^ u[1] ^ q) ^ u[2], re(v[0] ^ v[1] ^ q) ^ v[2])
                    m[z] = mux(re(q), t, t ^ 1)
                    stats["arith"] += 1
                    continue
        c = cuts.get(i, [])
        if len(c) < 3 or not flags & 1:
            m[z] = add(re(x), re(y))
            continue
        queue = sorted(
            combinations(c, 2),
            key=lambda pair: (-freq[pair], max(level[p // 2] for p in pair), pair),
        )
        items = set(c)
        pieces = []
        for a, b in queue:
            if freq[a, b] < 2:
                break
            if a not in items or b not in items:
                continue
            items.remove(a)
            items.remove(b)
            pieces.append((max(level[a // 2], level[b // 2]) + 1, add(re(a), re(b))))
            stats["extracted"] += 1
        pieces.extend((level[t // 2], re(t)) for t in items)
        while len(pieces) > 1:
            pieces.sort()
            (l, a), (h, b) = pieces[:2]
            pieces[:2] = [(h + 1, add(a, b))]
        m[z] = pieces[0][1]
    dst = [(p, re(x)) for p, x in outs]
    live = set(x // 2 for p, x in dst)
    for i in range(len(new) - 1, 0, -1):
        if i in live:
            live.update(t // 2 for t in new[i])
    nodes = [None]
    index = {0: 0}
    for i, v in enumerate(new[1:], 1):
        if i in live or not v[0]:
            index[i] = len(nodes) * 2
            nodes.append(tuple(index[t // 2] ^ (t & 1) for t in v))
    return (
        nodes,
        [(index[t // 2], p) for t, p in inputs],
        [(p, index[t // 2] ^ (t & 1)) for p, t in dst],
        dict(stats),
    )
