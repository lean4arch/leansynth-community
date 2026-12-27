"""Recover unsigned reduction words from purely scalar combinational cones.

The old drivers stay in the source for any unreplaced users. Only control-free
associative trees are regrouped. The common frontend and CEC still gate use.
"""
from collections import Counter
from heapq import heapify, heappop, heappush
from itertools import combinations

from wordstruct17 import Module, Wires


def _refs(x):
    if x.op == "id":
        yield x.text
    elif x.op == "slice":
        yield x.value[0]
    for arg in x.args:
        yield from _refs(arg)


def _delay(x, levels):
    if x.op == "slice":
        return levels.get(x.value[0],0)
    if x.op == "id":
        return levels.get(x.text,0)
    return max((_delay(t, levels) for t in x.args),default=0) + int(x.op in ("&", "|", "^", "mux"))


def _terms(module, fan, levels, root, cap, extend):
    op = root.op
    leaves = []
    def visit(x, inv, depth):
        if depth < 14 and len(leaves) < cap:
            if x.op == "u~":
                return visit(x.args[0],not inv,depth+1)
            if x.op == "id" and x.text in module.drivers and fan[x.text] <= extend:
                t = module.drivers[x.text].expr
                if t.op in ("u~", "&","|","^"):
                    # Preserve references to inverted or different operators
                    # when this edge is not part of the associative tree.
                    v = t.args[0] if t.op == "u~" else t
                    complement = inv != (t.op=="u~")
                    if (not complement and v.op==op) or (complement and (op,v.op) in (("&","|"),("|","&"))):
                        return visit(t,inv,depth+1)
            if ((not inv and x.op == op)
                or (inv and (op,x.op) in (("&","|"),("|","&")))):
                return 1 + max(visit(y,inv,depth+1) for y in x.args)
        arrival = _delay(x,levels)
        leaves.append((("~(" + x.text + ")") if inv else x.text, arrival))
        return arrival
    depth = visit(root,False,0)
    return leaves,depth


def _collect(module,limit,fanout):
    fan = Counter(k for d in module.drivers.values() for k in _refs(d.expr))
    fan.update(k for k,v in module.kind.items() if v=="output")
    levels,groups = {},[]
    for d in module.drivers.values():
        levels[d.name] = _delay(d.expr,levels)
        if d.expr.op not in ("&","|","^"):
            continue
        terms,old = _terms(module,fan,levels,d.expr,limit,fanout)
        if 3 <= len(terms) <= limit:
            groups.append((d,terms,old))
    return groups


def _construct(module,groups,share,budget):
    counts = Counter()
    if share:
        for d,terms,_ in groups:
            counts.update((d.expr.op,*pair) for pair in combinations(sorted(set(k for k,v in terms)),2))
    wires = Wires(module.source)
    changes,evidence=[],[]
    for d,terms,old in groups:
        op = d.expr.op
        if len(terms)>budget:
            continue
        # Prefer repeated subproducts, then earliest arrivals. Ordering by the
        # occurrence index gives deterministic ties without naming heuristics.
        heap = [(level,i,(i,)) for i,(_,level) in enumerate(terms)]
        next_id = len(heap)
        heapify(heap)
        reuse = 0
        if share:
            while len(heap)>=3:
                def rank(pair):
                    a,b=pair
                    key = tuple(sorted((terms[a[1]][0],terms[b[1]][0])))
                    return (counts[(op,*key)], -max(a[0],b[0]), -a[1], -b[1])
                pairs = list(combinations([v for v in heap if v[1]<len(terms)],2))
                if not pairs:
                    break
                a,b = max(pairs,key=rank)
                if rank((a,b))[0] < 2:
                    break
                heap.remove(a)
                heap.remove(b)
                heap.append((max(a[0],b[0])+1,next_id,(a[2],b[2])))
                next_id += 1
                reuse += 1
            heapify(heap)
        while len(heap)>1:
            a,b = heappop(heap),heappop(heap)
            heappush(heap,(max(a[0],b[0])+1,next_id,(a[2],b[2])))
            next_id += 1
        new,_,tree = heap[0]
        if new >= old and (not reuse or new>old):
            continue
        # Assemble the actual reduction word before extracting its new tree.
        vec = wires.new("{"+", ".join(k for k,_ in reversed(terms))+"}",len(terms))
        def emit(t):
            if len(t)==1:
                return f"{vec}[{t[0]}]"
            return f"({emit(t[0])} {op} {emit(t[1])})"
        changes.extend(((d.pos,d.pos,wires.lines[-1]), (d.left,d.right,emit(tree))))
        evidence.append(dict(target=d.name,width=len(terms),operator=op,
                             before_levels=old,estimated_levels=new,
                             shared_pairs=reuse,semantics="two-state-unsigned"))
        budget -= len(terms)
    if not changes:
        return None
    pos=0
    result=[]
    for start,end,expr in changes:
        result.extend((module.source[pos:start],expr))
        pos=end
    result.append(module.source[pos:])
    return dict(text="".join(result),kind="group_share" if share else "group_balance",evidence=evidence)


def rewrite_candidates(text,top,*,effort="auto"):
    if effort not in ("auto","aggressive"):
        raise ValueError("invalid bit-group effort")
    try:
        module = Module(text,top)
        if any(w!=1 for w in module.width.values()):
            return []
        enhanced = effort=="aggressive"
        groups = _collect(module,16 if enhanced else 10,4 if enhanced else 2)
        result=[]
        for use in (False,True):
            opt = _construct(module,groups,use,2048 if enhanced else 768)
            if opt and all(q["text"]!=opt["text"] for q in result):
                result.append(opt)
        return result
    except (ValueError, IndexError, KeyError, RecursionError):
        return []
