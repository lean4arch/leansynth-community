"""Offline privacy checks for source trees, reachable Git objects and release files.

Report rule names and opaque references only. No source fragments, actor names,
archive member names or personal denylist entries belong in CI output.
"""

import argparse
import hashlib
import os
from pathlib import Path, PurePosixPath
import re
import subprocess
import sys
import tarfile
import zipfile

ROOT = Path(__file__).resolve().parents[1]
DATA = "tools/reviewed-data.sha256"
EXCEPTIONS = "tools/reviewed-upstream.sha256"
RELEASE_IDENTITY = b"LeanSynth Release <release@localhost>"
MAX_FILE = 256 * 1024 * 1024
MAX_TOTAL = 1024 * 1024 * 1024
COMPARISON = re.compile(rb"(?i)\b(?:d[c]|design[ _-]compiler)\b")
# Reviewed aggregates only. Pin each figure and the marked section of each README.
ADP_SUMMARIES = {
    "README.md": "d6be1be778395d866d70141e43958990695b53e48daad740995f73adca2f8265",
    "README.zh-CN.md": "cf43166f84cf0dfbc331f8682599209478c90e14dee6cc348ebfde9b94522e7b",
    "docs/assets/adp.svg": "bd6ec9da4327f74946397126affb7cbf9dfbcaf0f8adfc2f82ca0fd85861a7a4",
    "docs/assets/adp.zh-CN.svg": "7a59882bd850d432e1301f6e8088d944b2c47a170142e907d7afdc4728091bb1",
}
# The preprint title names the baseline. Both READMEs use this exact BibTeX block.
PAPER_BIBTEX_SHA256 = "455df472738f56a569c829c1f119cb0c4f633fba33ec5fa34042f418ace13b20"
EMAIL = re.compile(rb"(?i)(?<![\w.+-])[\w.+-]{1,64}@[a-z0-9][a-z0-9.-]{0,98}\.[a-z]{2,24}\b")
PRIVATE_IP = re.compile(
    rb"(?<![\w.])(?:10\.\d{1,3}|172\.(?:1[6-9]|2\d|3[01])|192\.168|169\.254)"
    rb"\.\d{1,3}\.\d{1,3}(?![\w.])"
)
HOME = re.compile(
    rb"(?i)(?:/(?:users|home|root|mnt|media|scratch|nfs|nas|gpfs|lustre|workspace)/"
    rb"|[a-z]:[\\/]+(?:users|documents and settings)[\\/]+|\\\\[\w.-]+\\(?:homes?|users)\\)"
    rb"[\w.\x80-\xff-]+(?:[\\/]|$)"
)
# Stock toolchains include hosted build paths in assertions.
HOSTED = re.compile(rb"/home/" rb"runner/work/(?:lean4/lean4/src/|[\w.-]+/[\w.-]+/llvm-project/)")
RULES = {
    "private key": re.compile(rb"-----BEGIN (?:[A-Z0-9 ]+ )?PRIVATE KEY(?: BLOCK)?-----"),
    "access token": re.compile(
        rb"gh[pousr]_[A-Za-z0-9_]{25,}|github_pat_[A-Za-z0-9_]{25,}|glpat-[\w-]{16,}"
        rb"|(?:AKIA|ASIA)[A-Z0-9]{16}|xox[baprs]-[\w-]{10,}|AIza[\w-]{33,}"
        rb"|sk-[\w-]{24,}|hf_[A-Za-z0-9]{24,}"
        rb"|eyJ[\w-]{8,}\.eyJ[\w-]{8,}\.[\w-]{8,}"
        rb"|(?i:\b(?:bearer|basic)[ \t]+[a-z0-9+/_.=-]{20,})"
    ),
    "literal credential": re.compile(
        rb"""(?i)\b(?:password|passwd|auth_token|api[_-]?key|access[_-]?token|client_secret"""
        rb"""|private[_-]?key|secret[_-]?key|aws_secret_access_key)['"]?\s*[:=]\s*"""
        rb"""(?:['"][^'"\s$<>{}]{5,}['"]|[a-z0-9+_/=-]{12,}(?=\s|$))"""
    ),
    "remote login": re.compile(
        rb"(?i)(?:https?|ssh|ftp)://[^/\s@]{1,128}@|\b(?:ssh|scp|rsync)[ \t]+"
        rb"(?:-\S+[ \t]+){0,5}[\w.-]+@[\w.-]+"
    ),
    "private service": re.compile(
        rb"(?i)\b[\w.-]{1,96}\.(?:corp|internal|lan|localdomain)(?=[:/])"
        rb"|(?<![\w:])f[cd][a-f0-9]{2}:(?:[a-f0-9]{0,4}:){2,6}[a-f0-9]{0,4}(?!\w)"
    ),
    "personal number": re.compile(
        rb"(?<![\w.+-])(?:\+?86[ -]?)?1[3-9]\d[ -]?\d{4}[ -]?\d{4}(?![\w.])"
        rb"|(?<![\w.])[1-8]\d{5}(?:19|20)\d{2}(?:0[1-9]|1[012])(?:[012]\d|3[01])\d{3}[\dXx](?![\w.])"
    ),
}
BAD_NAME = re.compile(
    r"(?i)(?:^|/)(?:\.env(?:\..*)?|\.git|\.ssh|\.aws|\.netrc|\.npmrc|\.pypirc|id_(?:rsa|ed25519)|"
    r"[^/]+\.(?:pfx|p12|pem|key|kdbx|vcd|saif|fsdb|gds|spef|sdf|dcp|db|log|rpt))($|/)"
)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def reviewed_summary(name, data, portable=False):
    if portable and name in ("SOURCE-README.md", "SOURCE-README.zh-CN.md"):
        name = name.removeprefix("SOURCE-")
    if name not in ADP_SUMMARIES:
        return False
    if name.endswith(".md"):
        before, start, rest = data.partition(b"<!-- adp-summary -->")
        body, end, after = rest.partition(b"<!-- /adp-summary -->")
        citation = re.search(rb"^```bibtex\n.*?^```$", after, re.MULTILINE | re.DOTALL)
        if citation and digest(citation.group()) == PAPER_BIBTEX_SHA256:
            after = after[:citation.start()] + after[citation.end():]
        if not start or not end or COMPARISON.search(before) or COMPARISON.search(after):
            return False
        data = start + body + end
    return digest(data) == ADP_SUMMARIES[name]


def expect(ok, message):
    if not ok:
        raise ValueError(message)


def ledger(path):
    result = {}
    for line in (ROOT / path).read_text("utf-8").splitlines():
        h, key = line.split("  ", 1)
        expect(re.fullmatch("[a-f0-9]{64}", h) and key not in result, "invalid review ledger")
        result[key] = h
    return result


def reviewed(name):
    return (name.startswith("benchmarks/") and name.endswith(".csv")) or name in (
        "LICENSE", "NOTICE", "THIRD_PARTY.md", "tools/portable/third.md",
    ) or name.startswith(("LICENSES/", "src/nldm/")) or name.endswith(".png")


def check_data(files, portable=False):
    expected = ledger(DATA)
    actual = {k: h for k, h in files.items() if reviewed(k)}
    if portable:
        for name in ("NOTICE", "THIRD_PARTY.md", "tools/portable/third.md"):
            expected.pop(name)
        actual = {k: h for k, h in actual.items()
                  if k not in ("NOTICE", "THIRD_PARTY.md") and
                  not k.startswith(("LICENSES/lean/", "LICENSES/runtime/"))}
    expect(actual == expected, "measurements, captures or attribution require review")


class Audit:
    def __init__(self):
        self.exceptions = ledger(EXCEPTIONS)
        self.terms = [s.strip().encode().lower() for s in
                      os.environ.get("LEANSYNTH_PRIVATE_TERMS", "").splitlines() if s.strip()]
        self.checked = set()
        self.count = 0

    def scan(self, data, *, context="content", upstream=False):
        # Upstream examples never exempt private keys, tokens or local denylist entries.
        ref = digest(data)
        if (ref, upstream) in self.checked:
            return
        self.checked.add((ref, upstream))
        self.count += 1

        def reject(kind):
            raise ValueError(f"{context} {ref[:12]} failed privacy check ({kind})")

        binary = b"\0" in data
        if binary:
            # Preserve ASCII runs and wide string literals embedded in native code.
            text = b"\n".join(re.findall(rb"[ -~]{5,}", data))
            if data.count(b"\0") >= 5:
                for pattern, offset in ((rb"(?:[ -~]\0){5,}", 0), (rb"(?:\0[ -~]){5,}", 1)):
                    wide = re.findall(pattern, data)
                    text += b"\n" + b"\n".join(x[offset::2] for x in wide)
        else:
            text = data
        lowered = text.lower()
        if self.terms:
            for term in self.terms:
                if term in lowered or (binary and (term in data.lower() or any(
                    term.decode().encode(enc) in data for enc in ("utf-16le", "utf-16be")
                ))):
                    reject("private term")
        for key, rule in RULES.items():
            if upstream and key in ("literal credential", "remote login"):
                # Stock urllib variable assignment and Tcl documentation example.
                continue
            if key == "private key" and b"PRIVATE KEY" not in text:
                continue
            if key == "remote login" and b"@" not in text:
                continue
            if key == "private service" and b":" not in text and b"/" not in text:
                continue
            if key == "literal credential" and not any(
                p in lowered for p in (b"pass", b"token", b"key", b"secret")
            ):
                continue
            if rule.search(text):
                reject(key)
        if upstream:
            return
        if b"@" in text and EMAIL.search(text):
            reject("email")
        if PRIVATE_IP.search(text):
            reject("private address")
        if (b"/" in text or b"\\" in text) and HOME.search(HOSTED.sub(b"/build/", text)):
            reject("local path")

    def path(self, name):
        expect(name and PurePosixPath(name).as_posix() == name and not name.startswith("/")
               and not re.search(r"[\x00-\x1f\\:]", name) and ".." not in PurePosixPath(name).parts
               and not BAD_NAME.search(name), "unsafe or private file name")
        self.scan(name.encode(), context="path")

    def member(self, name, data, portable=False):
        self.path(name)
        if name.endswith((".csv", ".md", ".svg", ".html", ".json", ".txt")):
            expect(not COMPARISON.search(data) or reviewed_summary(name, data, portable),
                   "unexpected external comparison in release data")
        if name.endswith(".csv"):
            expect(name.startswith("benchmarks/"), "unreviewed table")
        h = digest(data)
        # Upstream sample data and attribution need an exact path and digest match.
        exception = (portable and name.startswith(("LICENSES/lean/", "LICENSES/runtime/",
                     "runtime/lib/", "runtime/tcl8.6/", "runtime/pkgs/"))
                     and self.exceptions.get(name) == h)
        if name.endswith(".png"):
            expect(ledger(DATA).get(name) == h, "unreviewed screenshot")
        else:
            expect(not data.startswith((b"PK\x03\x04", b"\x1f\x8b", b"7z\xbc\xaf")),
                   "nested archive requires separate review")
        self.scan(data, context="package", upstream=exception)
        return h

    def archive(self, path):
        name = path.name
        if not name.endswith((".tar.gz", ".zip")):
            expect(name == "SHA256SUMS" or name.endswith(".sha256"), "unexpected asset")
            self.path(name)
            self.scan(path.read_bytes(), context="checksum")
            return
        prefix = name.removesuffix(".tar.gz").removesuffix(".zip")
        portable = prefix.endswith("-linux-x86_64")
        entries = {}
        total = 0

        def add(key, size, stream):
            nonlocal total
            total += size
            expect(key.startswith(prefix + "/") and size <= MAX_FILE and total <= MAX_TOTAL,
                   "unexpected archive layout or size")
            relative = key[len(prefix) + 1:]
            expect(relative not in entries, "duplicate archive member")
            data = stream.read(MAX_FILE + 1)
            expect(len(data) == size, "truncated archive")
            entries[relative] = self.member(relative, data, portable)

        self.path(prefix)
        if name.endswith(".zip"):
            with zipfile.ZipFile(path) as z:
                expect(not z.comment, "ZIP comment")
                for item in z.infolist():
                    expect(not item.comment and not item.extra and not item.is_dir()
                           and item.external_attr >> 28 == 8, "unreviewed ZIP metadata")
                    with z.open(item) as stream:
                        add(item.filename, item.file_size, stream)
        else:
            with path.open("rb") as f:
                expect(f.read(8) == b"\x1f\x8b\x08\0\0\0\0\0", "unreviewed gzip header")
            with tarfile.open(path, "r|gz") as tar:
                for item in tar:
                    expect(item.isfile() and not (item.uname or item.gname or item.uid or item.gid
                           or item.pax_headers or item.mtime or item.linkname), "unreviewed tar metadata")
                    with tar.extractfile(item) as stream:
                        add(item.name, item.size, stream)
        check_data(entries, portable)
        if portable:
            expect(all(entries.get(k) == v for k, v in self.exceptions.items()),
                   "review upstream file changes before distribution")

    def metadata(self, kind, data, release=False):
        """Inspect author fields separately from content, preserving Git attribution."""
        header, _, message = data.partition(b"\n\n")
        roles = (b"author", b"committer") if kind == b"commit" else (b"tagger",)
        fields = header.splitlines()
        for role in roles:
            lines = [x for x in fields if x.startswith(role + b" ")]
            expect(len(lines) == 1, "invalid Git identity")
            match = re.fullmatch(role + rb" ([^<>\r\n]+ <([^<>\s]+@[^<>\s]+)>) \d+ [+-]\d{4}", lines[0])
            expect(match, "malformed Git identity")
            if release:
                expect(match[1] == RELEASE_IDENTITY, "unreviewed release identity")
            # User-chosen attribution is allowed here, never as a file-wide exception.
            expect(not any(t in lines[0].lower() for t in self.terms), "private Git metadata")
            self.scan(lines[0].replace(match[2], b"attribution"), context="identity")
            self.scan(match[2].replace(b"@", b" "), context="identity")
            fields.remove(lines[0])
        self.scan(b"\n".join(fields) + b"\n\n" + message, context="Git metadata")

    def history(self, release_tag=None):
        def git(*args):
            return subprocess.check_output(["git", "--no-replace-objects", *args], cwd=ROOT)
        expect(git("rev-parse", "--is-shallow-repository").strip() == b"false",
               "full history required")
        self.scan(git("for-each-ref", "--format=%(refname)"), context="ref")
        ids = git("rev-list", "--objects", "--no-object-names", "--all", "HEAD").splitlines()
        expect(ids, "empty history")
        if release_tag:
            expect(re.fullmatch(r"v\d+\.\d+\.\d+", release_tag), "unexpected tag")
            ref = "refs/tags/" + release_tag
            expect(git("cat-file", "-t", ref).strip() == b"tag" and
                   git("rev-parse", ref + "^{}") == git("rev-parse", "HEAD"), "tag mismatch")
            self.metadata(b"tag", git("cat-file", "tag", ref), release=True)
        with subprocess.Popen(["git", "--no-replace-objects", "cat-file", "--batch"], cwd=ROOT,
                              stdin=subprocess.PIPE, stdout=subprocess.PIPE) as proc:
            for oid in ids:
                proc.stdin.write(oid + b"\n")
                proc.stdin.flush()
                actual, kind, size = proc.stdout.readline().split()
                expect(actual == oid and int(size) <= MAX_FILE, "invalid or oversized Git object")
                data = proc.stdout.read(int(size))
                expect(proc.stdout.read(1) == b"\n" and len(data) == int(size), "short Git read")
                if kind in (b"commit", b"tag"):
                    self.metadata(kind, data)
                    continue
                if kind == b"tree":
                    width = len(oid) // 2
                    pos = 0
                    while pos < len(data):
                        end = data.index(b"\0", pos)
                        mode, key = data[pos:end].split(b" ", 1)
                        expect(mode in (b"100644", b"100755", b"40000"), "nonregular Git entry")
                        self.path(key.decode())
                        pos = end + 1 + width
                else:
                    self.scan(data, context="Git object")
            proc.stdin.close()
            expect(proc.wait() == 0, "cannot read full Git history")
        print(f"Checked {len(ids)} reachable Git objects.")

    def source(self):
        paths = (ROOT / "tools/source-files.txt").read_text("utf-8").splitlines()
        files = {}
        for name in paths:
            self.path(name)
            path = ROOT / name
            expect(path.resolve(strict=True) == path and path.is_file(), "nonregular source file")
            files[name] = self.member(name, path.read_bytes())
        check_data(files)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--source", action="store_true")
    p.add_argument("--history", action="store_true")
    p.add_argument("--release-tag", help="also require the project tagger on this HEAD")
    p.add_argument("artifacts", type=Path, nargs="*")
    args = p.parse_args()
    if not (args.source or args.history or args.artifacts or args.release_tag):
        p.error("choose --source, --history or release files")
    audit = Audit()
    if args.source:
        audit.source()
    if args.history or args.release_tag:
        audit.history(args.release_tag)
    for path in args.artifacts:
        audit.archive(path)
    print(f"Privacy checks passed for {audit.count} unique inputs.")


if __name__ == "__main__":
    try:
        main()
    except (OSError, UnicodeError, tarfile.TarError, zipfile.BadZipFile, subprocess.SubprocessError):
        sys.exit("Privacy check could not read all inputs.")
    except ValueError as exc:
        sys.exit(str(exc))
