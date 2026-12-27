"""Compact supervised graph encoder for native flat combinational netlists.

Coarsening retains directed pin multiplicities between gate/branch classes.
The two message-passing layers and the auxiliary regression head are jointly
trained from scratch on the graphs and labels supplied by the caller. No
identifiers, design names, filenames, timing results or targets enter graph().
"""

from collections import Counter, deque
from pathlib import Path
import math
import re
import numpy as np
from pack75 import prefix
import cellcontext

NODES = FEATURES = 18
SHAPE = (NODES, FEATURES + NODES)
EMBED_DIM = 8
HIDDEN = 12
_CELL = re.compile(r"^\s*" + re.escape(prefix) + r"(\w+)_(\d+)\s+\S+\s*\((.*)\)\s*;\s*$")
_PIN = re.compile(r"\.(\w+)\s*\(\s*([^()\s,]+)\s*\)")
_OUT = {"X", "Y", "SUM", "COUT", "COUT_N"}
_ASSIGN = re.compile(r"^\s*assign\s+(.+?)\s*=\s*(.*?)\s*;\s*$")


def _family(name):
    if name.startswith(("inv", "clkinv")):
        return 0
    if "buf" in name or name.startswith("dly"):
        return 1
    if name.startswith(("and", "or")):
        return 2
    if name.startswith(("nand", "nor")):
        return 3
    if name.startswith(("xor", "xnor")):
        return 4
    if name.startswith("mux"):
        return 5
    if name.startswith(("maj", "fa", "ha")):
        return 6
    return 7  # AO(I), OA(I), other compound cells


def graph(path):
    """Return [node features | raw directed pin counts], shape (18,36).

    Nodes 0..15 represent eight gate families with and without sharing.
    Nodes 16 and 17 pool input and output terminals. Compute the levels on
    the original DAG before coarsening, including both outputs of adders.
    """
    driver, gates, sinks = {}, [], []
    catalog = cellcontext.get()
    with Path(path).open(encoding="utf-8") as src:
        for raw in src:
            line = raw.split("//", 1)[0]
            m = _CELL.match(line)
            if m:
                pins = _PIN.findall(m[3])
                ports = (_OUT if catalog is None else
                         catalog.gates[prefix + m[1] + "_" + m[2]][2])
                args = [w for p, w in pins if p not in ports]
                outputs = [w for p, w in pins if p in ports]
                if not outputs or len(pins) != m[3].count("("):
                    raise ValueError("incomplete native pin list")
                for w in outputs:
                    if w in driver:
                        raise ValueError("multiple gate drivers")
                    driver[w] = len(gates)
                gates.append((_family(m[1]), int(m[2]), args))
            elif line.lstrip().startswith(prefix):
                raise ValueError("expected one flat native cell per line")
            elif (a := _ASSIGN.match(line)) and not a[1].startswith("__leaneda_w"):
                sinks.extend(re.findall(r"[\w$]+(?:\[\d+\])?", a[2]))
    size = len(gates)
    if not size and not sinks:
        raise ValueError("empty native mapped netlist")
    users = [[] for _ in gates]
    pi = Counter()
    pending = [0] * size
    levels = [1] * size
    ready = deque()
    for j, (_, _, args) in enumerate(gates):
        for w in args:
            src = driver.get(w)
            if src is None:
                pi[w] += 1
            else:
                users[src].append(j)
                pending[j] += 1
        if not pending[j]:
            ready.append(j)
    done = 0
    while ready:
        i = ready.popleft()
        done += 1
        for j in users[i]:
            levels[j] = max(levels[j], levels[i] + 1)
            pending[j] -= 1
            if not pending[j]:
                ready.append(j)
    if done != size:
        raise ValueError("combinational loop in graph input")
    po = Counter(driver.get(w) for w in sinks)
    if not sinks:
        po.update(j for j, u in enumerate(users) if not u)
    for w in sinks:
        if w not in driver:
            pi[w] += 1
    total = max(size, 1)
    depth = max(levels, default=1)
    groups = [2 * f + int(len(users[i]) + po[i] > 1) for i, (f, _, _) in enumerate(gates)]
    # Integer sums keep grouping invariant to wire renaming and line order.
    sums = [[0] * 6 for _ in range(NODES)]
    arcs = [[0] * NODES for _ in range(NODES)]
    for i, (f, strength, args) in enumerate(gates):
        b = groups[i]
        fan = len(users[i]) + po[i]
        s = sums[b]
        s[0] += 1
        s[1] += strength
        s[2] += len(args)
        s[3] += fan
        s[4] += levels[i]
        s[5] = max(s[5], fan)
        arcs[b][17] += po[i]
        for w in args:
            j = driver.get(w)
            arcs[groups[j] if j is not None else 16][b] += 1
    arcs[16][17] = po[None]
    sums[16] = [len(pi), 0, 0, sum(pi.values()), 0, max(pi.values(), default=0)]
    nout = sum(po.values())
    sums[17] = [nout, 0, nout, 0, nout * depth, 0]
    x = np.zeros(SHAPE, dtype=np.float64)
    x[:, FEATURES:] = arcs
    for b, (n, drive, fanin, fanout, lv, peak) in enumerate(sums):
        if not n:
            continue
        x[b, b // 2 if b < 16 else b - 8] = 1.0
        x[b, 10:FEATURES] = (
            int(b < 16 and b % 2),
            math.log1p(n) / 12,
            math.sqrt(n / (total + len(pi) + nout)),
            drive / n / 8,
            fanin / n / 4,
            math.log1p(fanout / n) / 4,
            math.log1p(peak) / 8,
            lv / n / depth * math.log1p(depth) / 6,
        )
    return x


def _inputs(G):
    g = np.asarray(G, dtype=np.float64)
    if g.ndim != 3 or g.shape[1:] != SHAPE or not len(g) or not np.isfinite(g).all():
        raise ValueError("expected finite graph batch of shape (N,18,36)")
    feat, edges = g[:, :, :FEATURES], g[:, :, FEATURES:]
    weights = feat[:, :, 12:13]
    if np.any(edges < 0) or np.any(weights.sum(1) <= 0):
        raise ValueError("invalid connectivity or empty graph")

    def norm(a):
        return a / np.maximum(1.0, a.sum(2, keepdims=True))

    return (
        feat,
        norm(edges.transpose(0, 2, 1)),
        norm(edges),
        weights / weights.sum(1, keepdims=True),
    )


def _pass(batch, params):
    x, inc, out, pool = batch
    w1, w2 = params[:2]

    def cat(h):
        return np.concatenate((h, inc @ h, out @ h), axis=2)

    a = cat(x)
    h = np.tanh(a @ w1)
    b = cat(h)
    z = np.tanh(b @ w2)
    return (z * pool).sum(1), (a, h, b, z)


def _lossgrad(batch, y, params):
    _, inc, out, pool = batch
    w1, w2, head, bias = params
    embed, (a, h, b, z) = _pass(batch, params)
    err = embed @ head + bias - y
    de = 2.0 * err / err.size
    dz = (de @ head.T)[:, None, :] * pool * (1.0 - z * z)
    ds, di, do = np.split(dz @ w2.T, 3, axis=2)
    dh = (ds + inc.transpose(0, 2, 1) @ di + out.transpose(0, 2, 1) @ do) * (1.0 - h * h)

    def gram(x, g):
        return (x.transpose(0, 2, 1) @ g).sum(0)

    return float((err * err).mean()), (gram(a, dh), gram(b, dz), embed.T @ de, de.sum(0))


def fit(G, y, seed=87):
    """Fit only on caller-supplied training graphs and standardized targets."""
    batch = _inputs(G)
    y = np.asarray(y, dtype=np.float64)
    if y.ndim == 1:
        y = y[:, None]
    if y.ndim != 2 or len(y) != len(batch[0]) or not y.shape[1] or not np.isfinite(y).all():
        raise ValueError("expected finite target matrix of shape (N,K)")
    rng = np.random.default_rng(seed)

    def mat(n, m):
        return rng.normal(size=(n, m)) * math.sqrt(2.0 / (n + m))

    params = [
        mat(3 * FEATURES, HIDDEN),
        mat(3 * HIDDEN, EMBED_DIM),
        mat(EMBED_DIM, y.shape[1]),
        np.zeros(y.shape[1]),
    ]
    m = [np.zeros_like(p) for p in params]
    v = [np.zeros_like(p) for p in params]
    epochs = 100
    for t in range(1, epochs + 1):
        loss, grad = _lossgrad(batch, y, params)
        if t == 1:
            initial = loss
        for j, p in enumerate(params):
            g = grad[j] + 0.0002 * p
            m[j] = 0.9 * m[j] + 0.1 * g
            v[j] = 0.999 * v[j] + 0.001 * g * g
            p -= 0.015 * m[j] / (1 - 0.9**t) / (np.sqrt(v[j] / (1 - 0.999**t)) + 1e-8)
    final, _ = _lossgrad(batch, y, params)
    if not np.isfinite(final):
        raise ArithmeticError("nonfinite encoder loss")
    return dict(
        architecture="bidirectional-mean-87",
        seed=int(seed),
        epochs=epochs,
        samples=len(y),
        initial_mse=initial,
        final_mse=final,
        weights=[p.tolist() for p in params],
    )


def encode(G, model):
    """Apply frozen message passing to a batch. Returns shape (N,8)."""
    if model["architecture"] != "bidirectional-mean-87":
        raise ValueError("wrong encoder architecture")
    params = [np.asarray(p, dtype=np.float64) for p in model["weights"][:2]]
    result, _ = _pass(_inputs(G), params)
    if result.shape != (len(G), EMBED_DIM) or not np.isfinite(result).all():
        raise ValueError("invalid graph embedding")
    return result
