"""Bounded Boolean equality saturation and certificate replay for local cuts.

Only independent, two-valued inputs are assumed. The six-variable bound permits
exact tables in one integer. A projection is speculative until checked. Costs
are local DAG estimates, never claims about the final mapped design.
"""

from collections import Counter, defaultdict
import hashlib
import json
import math
from pathlib import Path


ARITY = dict(nand=2, xor=2, mux=3, **{"not": 1, "and": 2, "or": 2})
DEFAULT = {"nand": (1, 1), "not": (1, 1), "and": (2, 2), "or": (3, 2), "xor": (4, 3), "mux": (4, 3)}
ALL = (1 << 64) - 1
TABLES = {"x%d" % i: sum(1 << j for j in range(64) if j & (1 << i)) for i in range(6)}
TABLES.update({"0": 0, "1": ALL})
BASE = [
    dict(name="basic_inv", lhs=["nand", "a", "a"], rhs=["not", "a"]),
    dict(name="basic_double", lhs=["not", ["not", "a"]], rhs="a"),
    dict(name="basic_and", lhs=["and", "a", "a"], rhs="a"),
    dict(name="basic_or", lhs=["or", "a", "a"], rhs="a"),
]


def load_rules(path=None):
    file = Path(path) if path else Path(__file__).with_name("theorem_rules.json")
    record = json.loads(file.read_text(encoding="utf8"))
    body = {name: record[name] for name in ("rules", "word_rules")}
    data = json.dumps(body, sort_keys=True, separators=(",", ":")).encode()
    if hashlib.sha256(data).hexdigest() != record["payload_sha256"]:
        raise ValueError("theorem rule payload changed")
    return body["rules"]


def _expr(term, leaves=TABLES, level=0):
    if isinstance(term, str) and term in leaves:
        return term
    if (
        level >= 64
        or not isinstance(term, (tuple, list))
        or not term
        or ARITY.get(term[0]) != len(term) - 1
    ):
        raise ValueError("malformed cut or pattern")
    return (term[0], *(_expr(v, leaves, level + 1) for v in term[1:]))


def _apply(op, a, b=None, c=None, *, mask=ALL):
    if op == "nand":
        return mask ^ (a & b)
    if op == "not":
        return mask ^ a
    if op == "or":
        return a | b
    if op == "and":
        return a & b
    if op == "xor":
        return a ^ b
    if op == "mux":
        return (a & b) | ((mask ^ a) & c)
    raise ValueError("unknown Boolean operator")


def _eval(t, memo):
    if t not in memo:
        memo[t] = _apply(t[0], *(_eval(x, memo) for x in t[1:]))
    return memo[t]


def _point(t, i, memo):
    if t not in memo:
        if isinstance(t, str):
            memo[t] = (TABLES[t] >> i) & 1
        else:
            memo[t] = _apply(t[0], *(_point(x, i, memo) for x in t[1:]), mask=1)
    return memo[t]


def _subst(t, env):
    if isinstance(t, str):
        return t if t in ("0", "1") else env[t]
    return (t[0], *(_subst(x, env) for x in t[1:]))


def _match(pat, term, env):
    if isinstance(pat, str):
        if pat in ("0", "1"):
            return pat == term
        return env.setdefault(pat, term) == term
    return (
        isinstance(term, tuple)
        and pat[0] == term[0]
        and all(_match(a, b, env) for a, b in zip(pat[1:], term[1:]))
    )


def _rules(rows):
    db = {}
    env = {x: "x%d" % i for i, x in enumerate("abcd")}
    memo = dict(TABLES)
    for r in rows:
        name = r["name"]
        if not isinstance(name, str) or not name or name.startswith("@") or name in db:
            raise ValueError("bad rule name")
        l, r = (_expr(r[key], set("abcd01")) for key in ("lhs", "rhs"))
        bind = {}
        if not isinstance(l, tuple) or not _match(l, _subst(l, env), bind):
            raise ValueError("non-operational rewrite")
        try:
            a, b = _subst(l, bind), _subst(r, bind)
        except KeyError as exc:
            raise ValueError("unbound rule variable") from exc
        if _eval(a, memo) != _eval(b, memo):
            raise ValueError("invalid Boolean theorem " + name)
        db[name] = (l, r)
    return db


class _Graph:
    """Concrete DAG nodes, union-find classes, and a chronological merge proof."""

    def __init__(self):
        self.nodes, self.terms, self.parent, self.steps = [], [], [], []
        self.ids = {}

    def root(self, i):
        while self.parent[i] != i:
            i = self.parent[i]
        return i

    def add(self, t):
        if t not in self.ids:
            node = t if isinstance(t, str) else [t[0], *(self.add(x) for x in t[1:])]
            i = self.ids[t] = len(self.nodes)
            self.nodes.append(node)
            self.terms.append(t)
            self.parent.append(i)
        return self.ids[t]

    def merge(self, reason, a, b):
        i, j = self.root(a), self.root(b)
        if i == j:
            return False
        self.steps.append([reason, a, b])
        self.parent[max(i, j)] = min(i, j)
        return True

    def signature(self, i):
        v = self.nodes[i]
        return v if isinstance(v, str) else (v[0], *(self.root(c) for c in v[1:]))

    def rebuild(self):
        while True:
            table, changed = {}, False
            for i in range(len(self.nodes)):
                old = table.setdefault(self.signature(i), i)
                changed |= self.merge("@congr", old, i)
            if not changed:
                return

    def classes(self):
        classes = defaultdict(dict)
        for i in range(len(self.nodes)):
            classes[self.root(i)].setdefault(self.signature(i), i)
        return classes

    def certificate(self, source, target):
        return dict(
            nodes=self.nodes[:],
            steps=self.steps[:],
            source=self.ids[source],
            target=self.ids[target],
            logic="bool6-v1",
        )


def replay(source, target, certificate, rules):
    """Recheck a serialized derivation with no model, proof cache or search state."""
    try:
        if certificate["logic"] != "bool6-v1":
            return False
        db = _rules(BASE if certificate.get("basic") else rules)
        g, memo = _Graph(), dict(TABLES)

        def valid(i):
            return type(i) is int and 0 <= i < len(g.nodes)

        for i, item in enumerate(certificate["nodes"]):
            if isinstance(item, str):
                t = _expr(item)
            else:
                if ARITY.get(item[0]) != len(item) - 1 or not all(map(valid, item[1:])):
                    return False
                t = (item[0], *(g.terms[v] for v in item[1:]))
            if g.add(t) != i:
                return False
        for name, a, b in certificate["steps"]:
            if not valid(a) or not valid(b):
                return False
            u, v = g.terms[a], g.terms[b]
            if name == "@congr":
                if g.signature(a) != g.signature(b):
                    return False
            elif name == "@cec":
                if _eval(u, memo) != _eval(v, memo):
                    return False
            else:
                lhs, rhs = db[name]
                env = {}
                if not _match(lhs, u, env) or _subst(rhs, env) != v:
                    return False
            if not g.merge(name, a, b):
                return False
        a, b = certificate["source"], certificate["target"]
        return (
            valid(a)
            and valid(b)
            and g.terms[a] == _expr(source)
            and g.terms[b] == _expr(target)
            and g.root(a) == g.root(b)
            and _eval(g.terms[a], memo) == _eval(g.terms[b], memo)
        )
    except (ValueError, TypeError, KeyError, IndexError, AttributeError, RecursionError):
        return False


def _bindings(pat, node, classes, env):
    """E-match in a snapshot. A repeated variable must bind the same e-class."""
    if isinstance(pat, str):
        if pat in ("0", "1"):
            if pat in classes[node]:
                yield env
        elif env.get(pat, node) == node:
            yield {**env, pat: node}
        return
    for signature in classes[node]:
        if isinstance(signature, tuple) and signature[0] == pat[0]:
            yield from _children(pat[1:], signature[1:], classes, env)


def _children(pats, nodes, classes, env):
    if not pats:
        yield env
        return
    for d in _bindings(pats[0], nodes[0], classes, env):
        yield from _children(pats[1:], nodes[1:], classes, d)


class _Cost:
    def __init__(self, weights):
        self.w = {**DEFAULT, **(weights or {})}
        if any(
            len(pair) != 2 or not all(math.isfinite(a) and a >= 0 for a in pair)
            for pair in self.w.values()
        ):
            raise ValueError("invalid cost model")
        self.memo = {}

    def __call__(self, t):
        if t not in self.memo:
            if isinstance(t, str):
                self.memo[t] = (0.0, 0.0, frozenset(), 0)
            else:
                data = [self(x) for x in t[1:]]
                nodes = frozenset([t]).union(*(p[2] for p in data))
                area = math.fsum(self.w[x[0]][0] for x in nodes)
                depth = self.w[t[0]][1] + max(p[1] for p in data)
                self.memo[t] = area, depth, nodes, 1 + sum(p[3] for p in data)
        return self.memo[t]

    def key(self, t, mode):
        a, d, nodes, size = self(t)
        sharing = len(nodes) / max(1, size)
        pair = ((a, d), (d, a), (a * (1 + sharing) + d, d))[mode]
        return (*pair, len(nodes), size)


def _extract(g, start, cost, single):
    """Bounded relaxation on cyclic classes, scoring unique nodes only once."""
    for mode in range(1 if single else 3):
        best = {}
        for _ in range(8):
            changed = False
            for i, v in enumerate(g.nodes):
                k = g.root(i)
                if isinstance(v, str):
                    t = v
                else:
                    children = [best.get(g.root(c)) for c in v[1:]]
                    if None in children:
                        continue
                    t = (v[0], *children)
                if k not in best or cost.key(t, mode) < cost.key(best[k], mode):
                    best[k] = t
                    changed = True
            if not changed:
                break
        yield best[g.root(start)]


class _Ranker:
    """Independent online linear predictors with diagonal confidence per action."""

    def __init__(self):
        self.models = {}

    def score(self, name, features):
        w, precision = self.models.setdefault(name, ([0.0] * len(features), [1.0] * len(features)))
        prediction = sum(a * b for a, b in zip(w, features))
        uncertainty = math.sqrt(sum(x * x / p for x, p in zip(features, precision)))
        return prediction + 0.17 * uncertainty

    def learn(self, name, features, reward):
        w, precision = self.models[name]
        residual = reward - sum(a * b for a, b in zip(w, features))
        for i, x in enumerate(features):
            precision[i] += x * x
            w[i] += 0.35 * x * residual / precision[i]


def _feature(cost, x, y):
    a, d, nodes, size = cost(x)
    b, h, dst, count = cost(y)
    return (
        1.0,
        (a - b) / max(1.0, a, b),
        (d - h) / max(1.0, d, h),
        (len(nodes) - len(dst)) / max(1, len(nodes), len(dst)),
        1.0 - len(nodes) / max(1, size),
        1.0 - len(dst) / max(1, count),
    )


def _projections(t):
    # These guesses have no premise. Only a complete cut proof may admit one.
    if isinstance(t, tuple):
        for x in t[1:]:
            if isinstance(x, tuple):
                yield from x[1:]
            yield x


def _replace(t, a, b):
    if t == a:
        return b
    if isinstance(t, str):
        return t
    return (t[0], *(_replace(x, a, b) for x in t[1:]))


def _shape(t):
    # Pin swaps can expose matches, but do not spend an extraction slot on
    # the original topology. Keep MUX select and data order fixed.
    if isinstance(t, str):
        return (t,)
    args = [_shape(x) for x in t[1:]]
    if t[0] in ("nand", "and", "or", "xor"):
        args.sort()
    return (t[0], *args)


class GraphSearch:
    def __init__(self, rules, *, disable="none", effort="auto"):
        if disable not in {"none", "compiler", "egraph", "extract", "learn", "reuse", "compete"}:
            raise ValueError("unknown theorem ablation")
        if effort not in ("auto", "aggressive"):
            raise ValueError("unknown theorem effort")
        self.disable = disable
        self.limit = 20 if effort == "auto" else 48
        self.index = defaultdict(list)
        for n, (lhs, rhs) in _rules(BASE if disable == "compiler" else rules).items():
            self.index[lhs[0]].append((n, lhs, rhs))
        self.model, self.proofs, self.failures = _Ranker(), set(), []
        self.stats = Counter(
            {
                k: 0
                for k in (
                    "windows",
                    "checks",
                    "proof_hits",
                    "counterexamples",
                    "counterexample_hits",
                    "updates",
                    "ranked",
                    "candidates",
                    "merges",
                    "congruences",
                    "speculative",
                    "rule_merges",
                    "rounds",
                    "skipped",
                )
            }
        )

    def _prove(self, a, b, memo, points, speculative):
        reuse = self.disable != "reuse"
        if reuse and (a, b) in self.proofs:
            self.stats["proof_hits"] += 1
            return True
        if reuse and speculative:
            for i in self.failures:
                if _point(a, i, points[i]) != _point(b, i, points[i]):
                    self.stats["counterexample_hits"] += 1
                    return False
        self.stats["checks"] += 1
        delta = _eval(a, memo) ^ _eval(b, memo)
        if delta:
            if reuse:
                self.stats["counterexamples"] += 1
                self.failures.insert(0, (delta & -delta).bit_length() - 1)
                del self.failures[6:]
            return False
        if reuse and len(self.proofs) < 16384:
            self.proofs.add((a, b))
        return True

    def _propose(self, graph, seen, cost, start):
        classes = graph.classes()
        order = sorted(classes, key=lambda x: (x != graph.root(start), -x))
        for k in order:
            ops = dict.fromkeys(v[0] for v in classes[k] if isinstance(v, tuple))
            for op in ops:
                for name, lhs, rhs in self.index[op]:
                    for match in _bindings(lhs, k, classes, {}):
                        env = {v: graph.terms[i] for v, i in match.items()}
                        a, b = _subst(lhs, env), _subst(rhs, env)
                        if a == b or (name, a) in seen:
                            continue
                        if b in graph.ids and graph.root(graph.ids[b]) == k:
                            continue
                        if max(cost(a)[3], cost(b)[3]) <= 384:
                            yield name, a, b
                        break

    def search(self, expr, weights=None):
        source = _expr(expr)
        self.stats["windows"] += 1
        cost, graph = _Cost(weights), _Graph()
        if cost(source)[3] > 384:
            self.stats["skipped"] += 1
            return []
        start = graph.add(source)
        seen, alternatives, memo, points = set(), {}, dict(TABLES), defaultdict(dict)
        one = self.disable == "egraph"
        learn = self.disable != "learn"
        budget = self.limit
        for iteration in range(1 if one else (4 if budget == 20 else 7)):
            self.stats["rounds"] += 1
            proposals = []
            for item in self._propose(graph, seen, cost, start):
                proposals.append(item)
                if len(proposals) >= 3 * self.limit:
                    break
            if not iteration:
                guesses = dict.fromkeys(_projections(source))
                proposals.extend(("@cec", source, b) for b in list(guesses)[:5])
            if not proposals:
                break
            batch = []
            for name, a, b in proposals:
                feat = _feature(cost, a, b)
                score = 0.5 * feat[1] + 0.3 * feat[2] + 0.2 * feat[3]
                if learn:
                    self.stats["ranked"] += 1
                    score += self.model.score(name, feat)
                batch.append((score, name, a, b, feat))
            batch.sort(key=lambda row: -row[0])
            before = len(graph.steps)
            for _, name, a, b, feat in batch[: min(budget, self.limit if one else 9)]:
                budget -= 1
                seen.add((name, a))
                if name == "@cec":
                    self.stats["speculative"] += 1
                valid = self._prove(a, b, memo, points, name == "@cec")
                merged = False
                if valid:
                    merged = graph.merge(name, graph.add(a), graph.add(b))
                    if name != "@cec":
                        self.stats["rule_merges"] += int(merged)
                    if one and merged:
                        alternatives[_replace(source, a, b)] = None
                if learn:
                    reward = (
                        0.55 * feat[1] + 0.3 * feat[2] + 0.15 * feat[3]
                        if valid and merged
                        else (0.0 if valid else -1.0)
                    )
                    self.model.learn(name, feat, reward)
                    self.stats["updates"] += 1
            if not one:
                graph.rebuild()
            if not budget or len(graph.steps) == before:
                break
        if not graph.steps:
            return []
        if not one:
            alternatives = dict.fromkeys(_extract(graph, start, cost, self.disable == "extract"))
            if self.disable != "extract":
                for i in graph.classes()[graph.root(start)].values():
                    alternatives.setdefault(graph.terms[i], None)
        alternatives.pop(source, None)
        original = _shape(source)
        ordered = sorted(
            (x for x in alternatives if _shape(x) != original), key=lambda x: cost.key(x, 0)
        )
        frontier, best = [], math.inf
        for t in ordered:
            if cost(t)[1] < best:
                frontier.append(t)
                best = cost(t)[1]
            if len(frontier) >= 5:
                break
        for target in frontier:
            graph.add(target)
        graph.rebuild()
        self.stats["merges"] += len(graph.steps)
        self.stats["congruences"] += sum(step[0] == "@congr" for step in graph.steps)
        result = []
        for target in frontier:
            if graph.root(start) != graph.root(graph.ids[target]):
                raise ValueError("extraction escaped the source class")
            area, depth, _, _ = cost(target)
            proof = graph.certificate(source, target)
            proof["basic"] = self.disable == "compiler"
            result.append(dict(expr=target, area=area, depth=depth, certificate=proof))
        self.stats["candidates"] += len(result)
        return result
