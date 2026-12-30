"""Synthetic privacy fixtures. Never put real contact details in a test."""

import gzip
import io
from pathlib import Path
import subprocess
import sys
import tarfile
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch
import zipfile

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
import privacy


class TestPrivacy(unittest.TestCase):
    def test_redaction(self):
        audit = privacy.Audit()
        for sample in (
            b"/home/" + b"example/project",
            b"C:" + b"\\Users" + b"\\fixture\\work",
            b"10." + b"1.2.3",
            b"192." + b"168.0.1",
            b"172." + b"31.0.1",
            b"fd01" + b":aa::11",
            b"demo@" + b"sample.example",
            b"password" + b'="demonstration"',
            b"ghp" + b"_" + 36 * b"A",
            b"github" + b"_pat_" + 48 * b"0",
            b"-----BEGIN " + b"OPENSSH PRIVATE KEY-----",
            b"ssh://" + b"profile" + b"@example",
            b"1" + b"38" + b"0" * 8,
        ):
            for charset in ("ascii", "utf-16le", "utf-16be"):
                with self.subTest(length=len(sample), charset=charset):
                    with self.assertRaisesRegex(ValueError, "privacy check") as result:
                        audit.scan(b"\x7fELF\0" + sample.decode().encode(charset) + b"\0")
                    self.assertNotIn(sample.decode(), str(result.exception))

    def test_allow_loopback_and_example_syntax(self):
        privacy.Audit().scan(b"127.0.0.1 172.32.1.1 10.9 self.internal = obj.local(x)")
        privacy.Audit().scan(b"release@localhost\nBasic\nordinary_identifier_that_is_long")

    def test_private_terms_never_exempt(self):
        with patch.dict("os.environ", {"LEANSYNTH_PRIVATE_TERMS": "sample-owner\nprivate-lab"}):
            with self.assertRaisesRegex(ValueError, "private term"):
                privacy.Audit().scan(b"PRIVATE-LAB", upstream=True)

    def test_upstream_exception_uses_path_and_digest(self):
        audit = privacy.Audit()
        contact = b"contact@" + b"sample.example"
        name = "LICENSES/runtime/fixture.txt"
        audit.exceptions = {name: privacy.digest(contact)}
        audit.member(name, contact, True)
        for key, data in ((name, contact + b"!"), ("src/copy", contact)):
            with self.assertRaisesRegex(ValueError, "email"):
                audit.member(key, data, True)
        with self.assertRaisesRegex(ValueError, "access token"):
            audit.scan(b"ghp" + b"_" + 36 * b"A", upstream=True)

    def test_review_ledger(self):
        table = privacy.ledger(privacy.DATA)
        self.assertEqual(sum(k.endswith(".csv") for k in table), 14)
        privacy.check_data(table)
        for key in ("benchmarks/rtl/runs.csv", "LICENSE", "NOTICE"):
            with self.assertRaisesRegex(ValueError, "require review"):
                privacy.check_data({**table, key: "0" * 64})

    def test_unsafe_names_and_opaque_members(self):
        audit = privacy.Audit()
        for name in (".env", ".ssh/id_rsa", "../top", "build/private.pem", "design.vcd"):
            with self.assertRaises(ValueError):
                audit.path(name)
        with self.assertRaisesRegex(ValueError, "nested"):
            audit.member("data", b"PK\x03\x04")
        with self.assertRaisesRegex(ValueError, "screenshot"):
            audit.member("draft.png", b"sample")

    def test_unreviewed_observation(self):
        with self.assertRaisesRegex(ValueError, "external comparison"):
            privacy.Audit().member("benchmarks/input.csv", b"tool,area\n" + b"d" + b"c,1")
        with self.assertRaisesRegex(ValueError, "unreviewed table"):
            privacy.Audit().member("offsite.csv", b"data")

    def test_reviewed_adp_summaries(self):
        audit = privacy.Audit()
        for name in ("README.md", "README.zh-CN.md", "docs/assets/adp.svg", "docs/assets/adp.zh-CN.svg"):
            with self.subTest(name=name):
                data = (privacy.ROOT / name).read_bytes()
                audit.member(name, data)
                with self.assertRaisesRegex(ValueError, "external comparison"):
                    audit.member(name, data.replace(b"25.4%", b"25.5%", 1))
                with self.assertRaisesRegex(ValueError, "external comparison"):
                    audit.member("copy/" + name, data)
                if name.endswith(".md"):
                    audit.member("SOURCE-" + name, data, portable=True)
                    audit.member(name, data + b"\nUnrelated edit\n")
                    extra = b"\nDC,1\n"
                    for edited in (extra + data, data + extra, data + data):
                        with self.assertRaisesRegex(ValueError, "external comparison"):
                            audit.member(name, edited)
                    with self.assertRaisesRegex(ValueError, "email"):
                        audit.member(name, data + b"\ncontact@" + b"sample.example")

    def test_only_reviewed_paper_citation(self):
        audit = privacy.Audit()
        for name in ("README.md", "README.zh-CN.md"):
            with self.subTest(name=name):
                data = (privacy.ROOT / name).read_bytes()
                self.assertEqual(data.count(b"```bibtex\n"), 1)
                start = data.index(b"```bibtex\n")
                block = data[start:data.index(b"\n```", start) + 4]
                self.assertEqual(privacy.digest(block), privacy.PAPER_BIBTEX_SHA256)
                self.assertIn(b"{{leansynth team}}", block)
                audit.member(name, data)
                for edited in (data + b"\n" + block, data.replace(b"{{leansynth team}}", b"other"),
                               data.replace(b"@misc{", b"DC,1\n@misc{")):
                    with self.assertRaisesRegex(ValueError, "external comparison"):
                        audit.member(name, edited)
                with self.assertRaisesRegex(ValueError, "external comparison"):
                    audit.member("docs/other.md", block)

    def test_archive_metadata(self):
        with TemporaryDirectory() as folder:
            p = Path(folder) / "demo.zip"
            with zipfile.ZipFile(p, "w") as z:
                z.comment = b"unreviewed"
            with self.assertRaisesRegex(ValueError, "ZIP comment"):
                privacy.Audit().archive(p)
            p = Path(folder) / "demo.tar.gz"
            with p.open("wb") as fp, gzip.GzipFile(filename="", fileobj=fp, mode="wb", mtime=0) as f:
                with tarfile.open(fileobj=f, mode="w|") as t:
                    info = tarfile.TarInfo("demo/test")
                    info.uname = "unreviewed"
                    t.addfile(info, io.BytesIO())
            with self.assertRaisesRegex(ValueError, "tar metadata"):
                privacy.Audit().archive(p)

    def test_community_and_tag_identities(self):
        for email in (b"123+example@" + b"users.noreply.github.com", b"user@" + b"sample.example"):
            identity = b" Example Author <" + email + b"> 123 +0000"
            audit = privacy.Audit()
            audit.metadata(b"commit", b"author" + identity + b"\ncommitter" + identity + b"\n\nDocs")
            with self.assertRaisesRegex(ValueError, "release identity"):
                audit.metadata(b"tag", b"tagger" + identity + b"\n\nRelease", release=True)
            with self.assertRaisesRegex(ValueError, "email"):
                audit.scan(email)

    def test_deleted_git_blob_still_checked(self):
        with TemporaryDirectory() as folder:
            root = Path(folder)
            audit = privacy.Audit()
            def git(*args):
                subprocess.run(["git", "-c", "user.name=LeanSynth Release",
                                "-c", "user.email=release@localhost",
                                "-c", "commit.gpgsign=false", *args],
                               check=True, cwd=root, capture_output=True)
            git("init")
            sample = root / "note"
            sample.write_bytes(b"contact@" + b"sample.example\n")
            git("add", "note")
            git("commit", "-m", "First")
            sample.write_bytes(b"redacted\n")
            git("commit", "-am", "Second")
            with patch.object(privacy, "ROOT", root):
                with self.assertRaisesRegex(ValueError, "email"):
                    audit.history()


if __name__ == "__main__":
    unittest.main()
