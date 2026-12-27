"""Apply compiled equal-width modular equations to a closed RTL subset.

This is a source of optional candidates, not a general SystemVerilog parser.
Only single-module, two-state, unsigned, acyclic continuous assignments over
+, - and * are admitted. The normal front end and netlist check remain required.
No claim is made about preserving a simulator's X/Z propagation.
"""
import re


_TOKEN = re.compile(r"(?://[^\r\n]*|/\*.*?\*/|\s+)|[A-Za-z_][A-Za-z_0-9]*|[0-9]+|[][(),:;=+*\-]", re.S)
_IDENT = re.compile(r"[A-Za-z_][A-Za-z_0-9]*")
_KEYWORDS = frozenset(("module endmodule signed unsigned input output inout logic bit wire "
                       "assign reg parameter localparam integer int generate endgenerate "
                       "supply0 supply1 tri wand wor tri0 tri1 var always initial "
                       "interface real time event function task typedef packed unpacked").split())
_OP = {"+": "add", "-": "sub", "*": "mul"}
_SYMBOL = {v: k for k, v in _OP.items()}


def _require(test):
    if not test:
        raise ValueError("unsupported word expression")


def _lex(text):
    _require(len(text) <= 2_000_000 and "\x00" not in text and "\x60" not in text)
    pos = 0
    tokens = []
    while pos < len(text):
        match = _TOKEN.match(text, pos)
        _require(match is not None)
        s = match.group()
        if s.startswith("/"):
            # Never strip synthesis directives or vendor attributes.
            _require(not re.search(r"translate|synthesis|synopsys|pragma|verilator|cadence", s, re.I))
        elif not s.isspace():
            tokens.append((s, pos, match.end()))
            _require(len(tokens) <= 65536)
        pos = match.end()
    return tokens


class _Parser:
    def __init__(self, text):
        self.tokens = _lex(text)
        self.i = 0
        self.kind = {}
        self.width = {}
        self.drivers = {}
        self.refs = set()
        self.assigns = []

    def peek(self):
        return self.tokens[self.i][0] if self.i < len(self.tokens) else ""

    def pop(self, expect=None):
        s = self.peek()
        _require(s and (expect is None or s == expect))
        self.i += 1
        return s

    def ident(self):
        s = self.pop()
        _require(s not in _KEYWORDS and _IDENT.fullmatch(s))
        return s

    def declaration(self, ansi):
        kind = self.pop()
        _require(kind in (("input", "output") if ansi else ("input", "output", "wire", "logic")))
        if kind in ("input", "output") and self.peek() in ("wire", "logic"):
            self.pop()
        if self.peek() == "unsigned":
            self.pop()
        width = 1
        if self.peek() == "[":
            self.pop()
            hi = self.pop()
            self.pop(":")
            lo = self.pop()
            self.pop("]")
            _require(hi.isdecimal() and lo.isdecimal() and len(hi) <= 7 and len(lo) <= 7)
            width = abs(int(hi) - int(lo)) + 1
            _require(width <= 65536)
        while True:
            name = self.ident()
            _require(name not in self.kind)
            self.kind[name] = kind
            self.width[name] = width
            if self.peek() != ",":
                return False
            self.pop()
            if ansi and self.peek() in ("input", "output"):
                return True

    def atom(self):
        if self.peek() == "(":
            self.pop()
            e = self.expr()
            self.pop(")")
            return e
        name = self.ident()
        self.refs.add(name)
        return name

    def expr(self, prec=1):
        e = self.atom()
        while self.peek() in _OP:
            p = 2 if self.peek() == "*" else 1
            if p < prec:
                break
            op = _OP[self.pop()]
            e = (op, e, self.expr(p + 1))
        return e

    def parse(self):
        self.pop("module")
        self.ident()
        self.pop("(")
        ports = set()
        if self.peek() in ("input", "output"):
            while self.declaration(True):
                pass
            ports.update(self.kind)
        else:
            while True:
                name = self.ident()
                _require(name not in ports)
                ports.add(name)
                if self.peek() != ",":
                    break
                self.pop()
        self.pop(")")
        self.pop(";")
        while self.peek() in ("input", "output", "logic", "wire"):
            self.declaration(False)
            self.pop(";")
        _require(ports == {n for n, k in self.kind.items() if k in ("input", "output")})
        while self.peek() == "assign":
            self.pop()
            name = self.ident()
            _require(name in self.kind and self.kind[name] != "input" and name not in self.drivers)
            self.pop("=")
            self.refs = set()
            start = self.tokens[self.i][1]
            e = self.expr()
            end = self.tokens[self.i - 1][2]
            self.pop(";")
            _require(all(self.width.get(ref) == self.width[name] for ref in self.refs))
            self.drivers[name] = self.refs
            self.assigns.append((name, self.width[name], start, end, e))
        self.pop("endmodule")
        _require(self.i == len(self.tokens))
        _require(all(k != "output" or n in self.drivers for n, k in self.kind.items()))
        done = {n for n, k in self.kind.items() if k == "input"}
        pending = set()

        def check(n):
            if n not in done:
                _require(n in self.drivers and n not in pending)
                pending.add(n)
                for dep in self.drivers[n]:
                    check(dep)
                pending.remove(n)
                done.add(n)

        for name in self.drivers:
            check(name)
        return self.assigns


def _show(e):
    return e if isinstance(e, str) else f"({_show(e[1])} {_SYMBOL[e[0]]} {_show(e[2])})"


def _match(pattern, term, bindings):
    if isinstance(pattern, str):
        _require(pattern in ("a", "b", "c", "d"))
        return bindings.setdefault(pattern, term) == term
    _require(isinstance(pattern, list) and len(pattern) == 3 and pattern[0] in _SYMBOL)
    return (isinstance(term, tuple) and term[0] == pattern[0]
            and _match(pattern[1], term[1], bindings) and _match(pattern[2], term[2], bindings))


def _apply(pattern, bindings):
    if isinstance(pattern, str):
        return bindings[pattern]
    _require(isinstance(pattern, list) and len(pattern) == 3 and pattern[0] in _SYMBOL)
    return pattern[0], _apply(pattern[1], bindings), _apply(pattern[2], bindings)


def rewrite(text, rules):
    """Return (candidate, JSON evidence) or (original, []) on unsupported input.

    Use only the integrity-checked word_rules list. Paths index the two operands
    from zero. Replay entries in order against the evolving assignment tree.
    """
    evidence = []
    chunks = []
    offset = 0

    def visit(e, path):
        if isinstance(e, str):
            return e
        _require(len(path) < 96)
        left = visit(e[1], path + [0])
        right = visit(e[2], path + [1])
        e = (e[0], left, right)
        for row in rules:
            bindings = {}
            if _match(row["lhs"], e, bindings):
                result = _apply(row["rhs"], bindings)
                _require(len(evidence) < 256)
                evidence.append({
                    "name": row["name"], "theorem": row["theorem"], "direction": row["direction"],
                    "target": target, "width": width, "path": path, "semantics": "two-state-unsigned",
                    "before": _show(e), "after": _show(result),
                    "bindings": {n: _show(v) for n, v in bindings.items()},
                })
                return result
        return e

    try:
        for target, width, start, end, tree in _Parser(text).parse():
            new = visit(tree, [])
            if new != tree:
                chunks.extend((text[offset:start], _show(new)))
                offset = end
    except (IndexError, KeyError, RecursionError, TypeError, ValueError):
        return text, []
    if not chunks:
        return text, []
    return "".join(chunks) + text[offset:], evidence
