"""Structural proposals on explicitly sized, two-state unsigned RTL.

Parse only a closed acyclic subset. Every transformation replaces a complete
continuous assignment with the same result width. Metadata describes the
construction, not an equivalence certificate. The caller must re-elaborate
and prove each emitted graph against the original before admitting it.
"""

from dataclasses import dataclass
from math import isqrt
import re

from theorem_word import _KEYWORDS

_TOKEN = re.compile(
    r"(?://[^\r\n]*|/\*.*?\*/|\s+)|[A-Za-z_][A-Za-z_0-9]*|"
    r"[0-9]+'[bBhHdD][0-9A-Fa-f_]+|[0-9]+'?|<<|>>|[][(),:;?{}=&|^~+\-]", re.S)
_ID = re.compile(r"[A-Za-z_][A-Za-z_0-9]*")
_PRECEDENCE = {"|": 2, "^": 3, "&": 4, "<<": 5, ">>": 5, "+": 6, "-": 6}
_LIMIT = 4096


def _need(cond):
    if not cond:
        raise ValueError("outside the unsigned continuous-assignment subset")


def _lex(text):
    _need(len(text) <= 2_000_000 and "\x00" not in text and "\x60" not in text)
    tokens = []
    pos = 0
    while pos < len(text):
        m = _TOKEN.match(text, pos)
        _need(m is not None)
        s = m[0]
        if s.startswith("/"):
            _need(not re.search("pragma|translate|synthesis|synopsys|verilator|cadence", s, re.I))
        elif not s.isspace():
            _need(text[pos:pos + 2] not in ("&&", "||", "^~", "~^", "~&", "~|", "++", "--"))
            tokens.append((s, pos, m.end()))
            _need(len(tokens) <= 80000)
        pos = m.end()
    return tokens


@dataclass(frozen=True)
class Expr:
    op: str
    width: int
    text: str
    args: tuple = ()
    value: object = None


@dataclass(frozen=True)
class Driver:
    name: str
    pos: int
    left: int
    right: int
    expr: Expr


class Module:
    def __init__(self, source, top):
        self.source = source
        self.tokens = _lex(source)
        self.i = 0
        self.width = {}
        self.kind = {}
        self.drivers = {}
        self.pop("module")
        _need(self.ident() == top)
        self.pop("(")
        ansi = self.peek() in ("input", "output")
        ports = set()
        if ansi:
            while self.declare(True):
                pass
        else:
            while True:
                name = self.ident()
                _need(name not in ports)
                ports.add(name)
                if self.peek() != ",":
                    break
                self.pop()
        self.pop(")")
        self.pop(";")
        while self.peek() != "endmodule":
            if self.peek() == "assign":
                pos = self.tokens[self.i][1]
                self.pop()
                self.drive(self.ident(), pos)
            else:
                _need(not ansi or self.peek() not in ("input", "output"))
                self.declare(False)
            self.pop(";")
        self.pop()
        _need(self.i == len(self.tokens))
        _need(ansi or ports == {k for k,v in self.kind.items() if v in ("input","output")})
        _need(all(k in self.drivers for k,v in self.kind.items() if v == "output"))

    def peek(self):
        return self.tokens[self.i][0]

    def pop(self, expected=None):
        token = self.peek()
        _need(expected is None or token == expected)
        self.i += 1
        return token

    def number(self):
        t = self.pop()
        _need(len(t) <= 6 and t.isdecimal() and int(t) <= _LIMIT)
        return int(t)

    def ident(self):
        n = self.pop()
        _need(_ID.fullmatch(n) and n not in _KEYWORDS)
        return n

    def declare(self, ansi):
        pos = self.tokens[self.i][1]
        k = self.pop()
        _need(k in (("input","output") if ansi else ("input","output","logic","wire")))
        if k in ("input", "output") and self.peek() in ("wire","logic"):
            self.pop()
        if self.peek() == "unsigned":
            self.pop()
        w = 1
        if self.peek() == "[":
            self.pop()
            w = self.number() + 1
            self.pop(":")
            self.pop("0")
            self.pop("]")
            _need(w <= _LIMIT)
        first = True
        while True:
            n = self.ident()
            _need(n not in self.kind)
            self.width[n], self.kind[n] = w, k
            if self.peek() == "=":
                _need(first and k == "wire")
                self.drive(n, pos)
                return False
            if self.peek() != ",":
                return False
            self.pop()
            first = False
            if ansi and self.peek() in ("input","output"):
                return True

    def drive(self, name, pos):
        _need(name in self.kind and self.kind[name] != "input" and name not in self.drivers)
        self.pop("=")
        a = self.tokens[self.i][1]
        expr = self.expr()
        _need(expr.width == self.width[name])
        self.drivers[name] = Driver(name, pos, a, self.tokens[self.i-1][2], expr)

    def atom(self):
        tok = self.peek()
        if tok == "(":
            self.pop()
            x = self.expr()
            self.pop(")")
            return x
        if tok in ("~", "|", "&", "^"):
            self.pop()
            arg = self.atom()
            return Expr("u"+tok, arg.width if tok == "~" else 1, tok+"("+arg.text+")", (arg,))
        if tok == "{":
            self.pop()
            if self.peek().isdecimal():
                count = self.number()
                self.pop("{")
                x = self.expr()
                self.pop("}")
                self.pop("}")
                _need(0 < count * x.width <= _LIMIT)
                return Expr("repeat", count*x.width, _repeat(count, x.text), (x,), count)
            args = [self.expr()]
            while self.peek() == ",":
                self.pop()
                args.append(self.expr())
            self.pop("}")
            width = sum(t.width for t in args)
            _need(width <= _LIMIT)
            return Expr("cat", width, "{"+", ".join(t.text for t in args)+"}", tuple(args))
        if tok.endswith("'"):
            self.pop()
            self.pop("(")
            x = self.expr()
            self.pop(")")
            _need(len(tok) <= 7 and int(tok[:-1]) == x.width)
            return x
        if "'" in tok:
            self.pop()
            w, num = tok.split("'")
            _need(len(w) <= 6 and 0 < int(w) <= _LIMIT and len(num) <= _LIMIT+1)
            value = int(num[1:].replace("_",""), {"b":2,"d":10,"h":16}[num[0].lower()])
            _need(value.bit_length() <= int(w))
            return Expr("lit", int(w), tok, value=value)
        name = self.ident()
        _need(self.kind.get(name) == "input" or name in self.drivers)
        width = self.width[name]
        if self.peek() != "[":
            return Expr("id", width, name)
        self.pop()
        hi = lo = self.number()
        if self.peek() == ":":
            self.pop()
            lo = self.number()
        self.pop("]")
        _need(lo <= hi < width)
        return Expr("slice",hi-lo+1,_slice(name,hi,lo),value=(name,hi,lo))

    def expr(self, minimum=1):
        x = self.atom()
        while _PRECEDENCE.get(self.peek(),0) >= minimum:
            op = self.pop()
            y = self.expr(_PRECEDENCE[op]+1)
            _need(x.width == y.width or op in ("<<", ">>"))
            x = Expr(op, x.width, f"({x.text} {op} {y.text})", (x,y))
        if minimum == 1 and self.peek() == "?":
            self.pop()
            y = self.expr()
            self.pop(":")
            z = self.expr()
            _need(x.width == 1 and y.width == z.width)
            x = Expr("mux", y.width, f"({x.text} ? {y.text} : {z.text})", (x,y,z))
        return x


def _slice(name, hi, lo):
    return f"{name}[{hi}]" if hi == lo else f"{name}[{hi}:{lo}]"


def _repeat(n, expr):
    return "{" + str(n) + "{" + expr + "}}"


class Wires:
    def __init__(self, text):
        self.prefix = "_lsw"
        while self.prefix in text:
            self.prefix += "_"
        self.index = 0
        self.lines = []

    def new(self, expr, width=1):
        name = self.prefix + str(self.index)
        self.index += 1
        shape = f"[{width-1}:0] " if width > 1 else ""
        self.lines.append(f"wire {shape}{name} = {expr};\n  ")
        return name


def _adder(x, wires, variant):
    """Carry generate/propagate pairs compose from low to high significance."""
    n = x.width
    a, b = x.args
    left = a.text if a.op == "id" else wires.new(a.text, n)
    right = b.text if b.op == "id" else wires.new(b.text, n)
    p = wires.new(f"{left} ^ {right}", n)
    g = wires.new(f"{left} & {right}", n)
    pairs = [(f"{g}[{i}]",f"{p}[{i}]") for i in range(n-1)]

    def join(low, high, propagate=True):
        l, lp = low
        h, hp = high
        return (wires.new(f"{h} | ({hp} & {l})"),
                wires.new(f"{hp} & {lp}") if propagate else None)

    if variant == "prefix":
        # Brent-Kung scan, omitting carry-out of a modular addition.
        step = 1
        while step < len(pairs):
            for i in range(2*step-1,len(pairs),2*step):
                pairs[i] = join(pairs[i-step],pairs[i])
            step *= 2
        step //= 4
        while step:
            for i in range(3*step-1,len(pairs),2*step):
                pairs[i] = join(pairs[i-step],pairs[i],False)
            step //= 2
        carry = [gp[0] for gp in pairs]
    else:
        # Compute local block prefixes concurrently. Carry only one wire
        # between blocks, and use it once for each local prefix.
        block = max(2,isqrt(n))
        carry = []
        for start in range(0,len(pairs),block):
            local = pairs[start:start+block]
            for i in range(1,len(local)):
                local[i] = join(local[i-1],local[i])
            incoming = carry[-1] if carry else None
            carry.extend(g if incoming is None else wires.new(f"{g} | ({p} & {incoming})")
                         for g,p in local)
    return p+" ^ {"+", ".join(reversed(carry))+", 1'b0}"


def _bits(x, base):
    """Project a slice/concat permutation onto an LSB-first index vector."""
    if x.op == "id" and x.text == base:
        return list(range(x.width))
    if x.op == "slice" and x.value[0] == base:
        return list(range(x.value[2],x.value[1]+1))
    if x.op == "lit" and x.value == 0:
        return [-1]*x.width
    if x.op == "cat":
        return [i for y in reversed(x.args) for i in _bits(y,base)]
    if x.op == "repeat":
        return _bits(x.args[0],base)*x.value
    raise ValueError("not a bit permutation")


def _permute(name, bits):
    pieces = []
    start = 0
    while start < len(bits):
        end = start + 1
        while end < len(bits) and (bits[end] == bits[end-1]+1 if bits[start]>=0 else bits[end]==-1):
            end += 1
        pieces.append(_slice(name,bits[end-1],bits[start]) if bits[start]>=0 else str(end-start)+"'b0")
        start = end
    return "{"+", ".join(reversed(pieces))+"}" if len(pieces)>1 else pieces[0]


def _pair(module, x, wires, variant):
    # Two controlled stages. Decode all four choices jointly or interchange
    # the stages if their literal permutations commute, including zero fill.
    s2, high, mid = x.args
    if mid.op != "id" or mid.text not in module.drivers:
        return None
    first = module.drivers[mid.text].expr
    if first.op != "mux":
        return None
    s1, low, src = first.args
    if src.op != "id":
        return None
    try:
        a, b = _bits(low, src.text), _bits(high, mid.text)
    except ValueError:
        return None
    ab = [a[i] if i>=0 else -1 for i in b]
    ba = [b[i] if i>=0 else -1 for i in a]
    u, v, name = s1.text, s2.text, src.text
    if variant == "permute":
        if ab != ba:
            return None
        wire = wires.new(f"{v} ? {_permute(name,b)} : {name}", x.width)
        return f"{u} ? {_permute(wire,a)} : {wire}"
    options = (name, _permute(name,a), _permute(name,b), _permute(name,ab))
    terms = []
    for j,data in enumerate(options):
        x1 = u if j & 1 else f"~({u})"
        x2 = v if j & 2 else f"~({v})"
        sel = wires.new(f"({x1}) & ({x2})")
        terms.append(f"({_repeat(x.width, sel)} & {data})")
    return f"({terms[0]} | {terms[1]}) | ({terms[2]} | {terms[3]})"


def _gate(x, variant):
    sel, yes, no = x.args
    s = sel.text
    # Extract a complementary two-product predicate, e.g. XNOR.
    if sel.op == "|" and all(t.op == "&" for t in sel.args):
        a,b = sel.args[0].args
        c,d = sel.args[1].args
        def negated(u,v):
            return (u.op == "u~" and u.args[0] == v) or (v.op == "u~" and v.args[0] == u)
        if (negated(a,c) and negated(b,d)) or (negated(a,d) and negated(b,c)):
            s = f"~(({a.text}) ^ ({b.text}))"
    if variant == "xor_mux":
        return f"{no.text} ^ ({_repeat(x.width, s)} & ({yes.text} ^ {no.text}))"
    terms = []
    for branch,mask in ((yes,s),(no,f"~({s})")):
        if branch.op != "lit" or branch.value:
            terms.append(f"({_repeat(x.width, mask)} & {branch.text})")
    return " | ".join(terms) if terms else None


def _build(module, variant, limit):
    text = module.source
    wires = Wires(text)
    edits, evidence, blocked = [], [], set()
    for d in module.drivers.values():
        x = d.expr
        if x.width < 2 or x.width > limit:
            continue
        offset = len(wires.lines)
        if variant in ("prefix","block") and x.op == "+":
            rhs = _adder(x, wires, variant)
        elif variant in ("decode","permute") and x.op == "mux" and x.args[2].text not in blocked:
            rhs = _pair(module,x,wires,variant)
            if rhs:
                blocked.add(d.name)
        elif variant in ("gate","xor_mux") and x.op == "mux":
            rhs = _gate(x, variant)
        else:
            continue
        if not rhs:
            continue
        preamble = "".join(wires.lines[offset:])
        if preamble:
            edits.append((d.pos,d.pos,preamble))
        edits.append((d.left,d.right,rhs))
        evidence.append(dict(target=d.name,width=x.width,strategy=variant,
                             added_wires=len(wires.lines)-offset,semantics="two-state-unsigned"))
        limit -= x.width
    if not edits:
        return None
    chunks, pos = [], 0
    for left,right,replacement in edits:
        chunks.extend((text[pos:left],replacement))
        pos = right
    chunks.append(text[pos:])
    revised = "".join(chunks)
    if len(revised) > 2_000_000 or revised == text:
        return None
    return dict(text=revised,kind=variant,evidence=evidence)


def rewrite_candidates(text: str, top: str, *, effort="auto") -> list:
    """Return up to three alternatives; unsupported sources fail closed."""
    if effort not in ("auto","aggressive"):
        raise ValueError("invalid word restructuring effort")
    try:
        module = Module(text,top)
        candidates = []
        for tag in ("prefix", "permute", "decode", "block", "gate", "xor_mux"):
            proposal = _build(module, tag, 512 if effort == "auto" else 1024)
            if proposal and all(r["text"] != proposal["text"] for r in candidates):
                candidates.append(proposal)
                if len(candidates) == 3:
                    break
        return candidates
    except (ValueError, IndexError, KeyError, RecursionError):
        return []
