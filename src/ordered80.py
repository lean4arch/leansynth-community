"""Ordered prefix extraction from a native combinational NAND image.

An arbitrary tapped AND/OR or mux chain is a sequence of monotone
transfers F(x)=g | (p & x), after choosing the phase of each prefix.
Only composition is associative. The order of the transfers is fixed.
The decomposition never relies on port names, widths, or input values.
"""

from collections import Counter
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory
import time


class Graph:
    """Topological AIG, with 2*i+phase literals and constants 0,1."""

    def __init__(self):
        self.nodes = [None]
        self.level = [0]
        self.memo = {}
        self.hits = 0

    def pi(self):
        self.nodes.append(None)
        self.level.append(0)
        return len(self.nodes) * 2 - 2

    def bitand(self, x, y):
        if x > y:
            x, y = y, x
        if x == 0 or x ^ y == 1:
            return 0
        if x == 1 or x == y:
            return y
        pair = x, y
        if pair in self.memo:
            self.hits += 1
            return self.memo[pair]
        z = 2 * len(self.nodes)
        self.memo[pair] = z
        self.nodes.append(pair)
        self.level.append(max(self.level[x // 2], self.level[y // 2]) + 1)
        return z

    def bitor(self, x, y):
        return self.bitand(x ^ 1, y ^ 1) ^ 1

    def live(self, outputs):
        active = {x // 2 for x in outputs}
        for i in range(len(self.nodes) - 1, 0, -1):
            if i in active and self.nodes[i]:
                a, b = self.nodes[i]
                active.update((a // 2, b // 2))
        return active


def read(src):
    """Accept the native scalar assignments, or the lossless NAND stream."""
    g = Graph()
    head, inputs, outputs = [], [], []
    v = {0: 0, 1: 1}
    with Path(src).open() as stream:
        if Path(src).name == "nand.txt":
            ni, no, nv = map(int, next(stream).split())
            ports = ["y" + str(i) for i in range(no)]
            inputs = ["x" + str(i) for i in range(ni)]
            head = ["module top(" + ", ".join(inputs + ports) + ");"]
            head += ["  input " + p + ";" for p in inputs]
            head += ["  output " + p + ";" for p in ports]
            outids = list(map(int, next(stream).split()))
            for i in range(ni):
                v[i + 2] = g.pi()
            for line in stream:
                a, b = map(int, line.split())
                v[len(v)] = g.bitand(v[a], v[b]) ^ 1
            if len(outids) != no or len(v) != nv:
                raise ValueError("bad NAND counts")
            outputs = [(p, v[t]) for p, t in zip(ports, outids)]
        else:
            wire = re.compile(r"__leaneda_w(\d+)")
            gate = re.compile(r"~\(__leaneda_w(\d+) & __leaneda_w(\d+)\)")
            for line in stream:
                s = line.strip()
                if s.startswith(("module ", "input ", "output ")):
                    head.append(line.rstrip())
                    continue
                if not s or s.startswith(("//", "wire ", "endmodule")):
                    continue
                if not s.startswith("assign ") or not s.endswith(";"):
                    raise ValueError("unsupported native statement: " + s)
                lhs, rhs = s[7:-1].split(" = ")
                target = wire.fullmatch(lhs)
                nand = gate.fullmatch(rhs)
                alias = wire.fullmatch(rhs)
                if nand:
                    t = g.bitand(v[int(nand[1])], v[int(nand[2])]) ^ 1
                elif alias:
                    t = v[int(alias[1])]
                elif rhs in ("1'b0", "1'b1"):
                    t = int(rhs[-1])
                elif target and re.fullmatch(r"[\w$]+(?:\[\d+\])?", rhs):
                    t = g.pi()
                    inputs.append(rhs)
                else:
                    raise ValueError("unsupported assignment: " + s)
                if target:
                    v[int(target[1])] = t
                else:
                    outputs.append((lhs, t))
    if not head or not outputs or not inputs:
        raise ValueError("incomplete combinational network")
    return head, inputs, g, outputs


def steps(g, live, margin):
    """Find a dominant predecessor. A mux step bypasses its two arms.

    A plain step is z=x&q. For mux steps z=~((x&q)|(~q&b)).
    The arms remain ordinary graph nodes for all their other consumers.
    """
    levels = g.level

    def rank(x):
        return levels[x // 2]

    result = {}
    for i, pair in enumerate(g.nodes):
        if not pair or i not in live:
            continue
        x, y = pair
        if rank(x) < rank(y):
            x, y = y, x
        if x & y & 1 and g.nodes[x // 2] and g.nodes[y // 2]:
            left, right = g.nodes[x // 2], g.nodes[y // 2]
            for j, sel in enumerate(left):
                if sel ^ 1 not in right:
                    continue
                a = left[1 - j]
                b = right[1 - right.index(sel ^ 1)]
                if rank(b) > rank(a):
                    a, b, sel = b, a, sel ^ 1
                if rank(a) >= max(rank(sel), rank(b)) + margin:
                    result[i] = a, sel, b
                # Do not cut an XOR across one of its data arms.
                break
            else:
                if rank(x) >= rank(y) + margin:
                    result[i] = x, y, None
            continue
        if rank(x) >= rank(y) + margin:
            result[i] = x, y, None
    return result


def schedule(g, links, minimum, block):
    """Cover the longest available paths first. Plan a balanced tree.

    At position i only tree nodes whose right endpoint is i are merged.
    The running left boundary of the resulting subtree is a previously
    computed prefix. Thus every tap is available immediately, even if a
    following side input itself depends on that tap.
    """
    tails = set(links) - {a // 2 for a, _, _ in links.values()}
    plan, lengths = {}, []
    for end in sorted(tails, key=lambda i: (-g.level[i], i)):
        chain = []
        i = end
        while i in links and i not in plan:
            chain.append(i)
            i = links[i][0] // 2
        n = len(chain)
        if n < minimum:
            continue
        chain.reverse()
        lengths.append(n)
        merges = [0] * n

        def split(lo, hi):
            if hi - lo <= block:
                merges[hi - 1] += hi - lo - 1
                return
            mid = (lo + hi) // 2
            split(lo, mid)
            split(mid, hi)
            merges[hi - 1] += 1

        split(0, n)
        for j, z in enumerate(chain):
            plan[z] = end, merges[j]
    return plan, lengths


def rewrite(g, outputs, block=1, dual=False, minimum=7, margin=1):
    """Perform a sparse parallel prefix scan and hash-cons across all roots."""
    live = g.live(outputs)
    links = steps(g, live, margin)
    # A reconvergent pair of muxes can be a two-state recurrence
    # r[i] = q[i] ? r[i-1] : r[i-2]. Check the literal *and* its phase.
    # For the previous inverted mux, r[i-2] is its selected data literal
    # XOR the previous entering phase, hence the extra complement here.
    second = {
        i: (x, q, b)
        for i, (x, q, b) in links.items()
        if x // 2 in links
        and links[x // 2][2] is not None
        and b == (links[x // 2][0] ^ (x & 1) ^ 1)
    }
    pairs, groups = schedule(g, second, minimum, block)
    plan, lengths = schedule(g, {i: s for i, s in links.items() if i not in pairs}, minimum, block)
    plan.update(pairs)
    lengths += groups
    new = Graph()
    image = [0] * len(g.nodes)
    stacks, phases = {}, {}
    stats = Counter()

    def ref(t):
        return image[t // 2] ^ (t & 1)

    def apply(gain, prop, x):
        # g | (~g & x) = g | x. This matters for priority decisions.
        return new.bitor(gain, x if prop == gain ^ 1 else new.bitand(prop, x))

    def mux(s, a, b):
        if a == b or s == 1:
            return a
        if s == 0:
            return b
        return apply(new.bitand(s ^ 1, b), s, a)

    for i, pair in enumerate(g.nodes[1:], 1):
        if not pair:
            image[i] = new.pi()
        elif i not in live:
            continue
        elif i not in plan:
            image[i] = new.bitand(ref(pair[0]), ref(pair[1]))
        else:
            end, merges = plan[i]
            stack = stacks.setdefault(end, [])
            prev, cond, alt = links[i]
            # The accumulator is the actual previous node XOR its phase.
            old = phases.get(end, int(dual))
            seed = image[prev // 2] ^ old
            flipped = old ^ (prev & 1)
            q = ref(cond)
            if i in pairs:
                # A pair (c,d) acts on (a,b) as (mux(c,a,b),mux(d,a,b)).
                # Since projecting either component is closed under composition,
                # only the control masks, not the data, cross the balanced tree.
                other = ref(alt) ^ flipped
                c, e = q, 1
                for _ in range(merges):
                    seed, other, a, b = stack.pop()
                    c, e = mux(c, a, b), mux(e, a, b)
                    stats["compositions"] += 1
                stack.append((seed, other, c, e))
                phases[end] = flipped ^ 1
                image[i] = mux(c, seed, other) ^ phases[end]
                if i == end:
                    stacks.pop(end)
                continue
            elif alt is None:
                gain, prop = (q ^ 1, 1) if flipped else (0, q)
                phase = flipped
            else:
                gain, prop = new.bitand(q ^ 1, ref(alt) ^ flipped), q
                phase = flipped ^ 1
                stats["mux_steps"] += 1
            phases[end] = phase
            for _ in range(merges):
                seed, left_g, left_p = stack.pop()
                gain = apply(gain, prop, left_g)
                prop = new.bitand(prop, left_p)
                stats["compositions"] += 1
            stack.append((seed, gain, prop))
            image[i] = apply(gain, prop, seed) ^ phase
            if i == end:
                assert len(stack) == 1
                stacks.pop(end)
    assert not stacks
    out = [ref(t) for t in outputs]
    active = new.live(out)
    stats.update(
        paths=len(lengths),
        longest=max(lengths, default=0),
        steps=sum(lengths),
        pair_steps=len(pairs),
        reused=new.hits,
        depth_before=max(g.level[x // 2] for x in outputs),
        depth_after=max(new.level[x // 2] for x in out),
        nodes_before=sum(bool(g.nodes[i]) for i in live),
        nodes_after=sum(bool(new.nodes[i]) for i in active),
    )
    return new, out, dict(stats)


def emit(path, head, inputs, g, outputs):
    """Materialize only live nodes. Keep all PI declarations in input order."""
    live = g.live(t for p, t in outputs)
    ports = iter(inputs)
    with Path(path).open("w") as f:
        f.write("\n".join(head) + "\n")
        available = set()

        def assign(x, rhs):
            available.add(x)
            f.write(f"  wire __leaneda_w{x};\n  assign __leaneda_w{x} = {rhs};\n")

        def take(x):
            if x not in available:
                if x ^ 1 not in available:
                    raise ValueError("forward reference")
                assign(x, f"~(__leaneda_w{x^1} & __leaneda_w{x^1})")
            return f"__leaneda_w{x}"

        for i in range(2):
            assign(i, "1'b" + str(i))
        for i, pair in enumerate(g.nodes[1:], 1):
            if not pair:
                assign(2 * i, next(ports))
            elif i in live:
                assign(2 * i + 1, f"~({take(pair[0])} & {take(pair[1])})")
        for name, t in outputs:
            f.write(f"  assign {name} = {take(t)};\n")
        f.write("endmodule\n")


def run(src: Path, d: Path, load: float):
    """Emit candidates through the bundled native dual-phase mapper and sizer."""
    started = time.monotonic()
    head, inputs, graph, pairs = read(src)
    names, out = zip(*pairs)
    results = {}
    for variant, block, dual, margin, relax, fan in [
        ("OrdTree", 1, False, 1, 105, 10),
        ("OrdSparse", 4, True, 2, 145, 18),
    ]:
        new, values, stats = rewrite(graph, out, block, dual, margin=margin)
        if not stats["paths"] or not stats["nodes_after"]:
            continue
        if (
            stats["depth_after"] >= stats["depth_before"]
            and stats["nodes_after"] >= stats["nodes_before"]
        ):
            continue
        from remap79 import remap
        from pack75 import pack
        from size75 import size

        dest = Path(d) / variant
        dest.mkdir(parents=True, exist_ok=True)
        with TemporaryDirectory(dir=dest) as tmp:
            t = Path(tmp)
            emit(t / "ordered.v", head, inputs, new, list(zip(names, values)))
            raw = remap(t / "ordered.v", t / "raw.v", relax, 24, fan, 7, 0)
            packed = pack(t / "raw.v", t / "packed.v", 3)
            sized = size(t / "packed.v", t / "net.v", load)
            info = dict(
                source=str(src),
                variant=variant,
                stats=stats,
                load=load,
                raw=raw,
                packed=packed,
                sized=sized,
                seconds=time.monotonic() - started,
            )
            (t / "done.json").write_text(json.dumps(info, indent=2) + "\n")
            (t / "net.v").replace(dest / "net.v")
            (t / "done.json").replace(dest / "done.json")
            results[variant] = info
    return results
