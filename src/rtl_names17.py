"""Reversible alpha conversion for combinational Verilog escaped identifiers."""
import re

# Comments and quoted literals do not participate in the identifier namespace.
TOKEN = re.compile(r'//[^\n]*|/\*.*?\*/|"(?:\\.|[^"\\])*"|\\[!-~]+|[a-zA-Z_$][a-zA-Z0-9_$]*', re.S)


def normalize(text):
    if "\\" not in text:
        return text, {}
    words = {m[0] for m in TOKEN.finditer(text) if not m[0].startswith(("\\", "/", '"'))}
    names = {}
    def alpha(m):
        k = m[0]
        if not k.startswith("\\"):
            return k
        # "\abc " and "abc" are the same identifier in Verilog.
        if k[1:] in words and re.fullmatch(r"[A-Za-z_][\w$]*", k[1:]):
            raise ValueError("mixed escaped and plain spellings require explicit preprocessing")
        if k not in names:
            j = len(names)
            while "lsid_" + str(j) in words:
                j += 1
            key = "lsid_" + str(j)
            words.add(key)
            names[k] = key
        return names[k]
    normalized = TOKEN.sub(alpha, text)
    if restore(normalized, names) != text:
        raise ValueError("identifier conversion did not round trip")
    return normalized, names


def restore(text, names):
    reverse = {v: k for k, v in names.items()}
    if len(reverse) != len(names):
        raise ValueError("identifier collision")
    return TOKEN.sub(lambda m: reverse.get(m[0], m[0]), text)
