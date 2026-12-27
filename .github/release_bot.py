"""Handle verified private releases via the repository's automation identity."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
from verify_dist import DIST, FILES, ROOT
from privacy import Audit, expect

TAG = "v1.8.0"
REPO = os.environ["GITHUB_REPOSITORY"]
REV = os.environ["GITHUB_SHA"]
API = "repos/" + REPO
ID = os.environ["INCOMING_ID"]
APPROVED = os.environ["APPROVED_SUMS"]
BOT = "github-actions[bot]"


def request(route, fields=None):
    cmd = ["gh", "api", API + route]
    if fields is not None:
        cmd.extend(["-X", "POST", "--input", "-"])
    return json.loads(subprocess.check_output(cmd, input=json.dumps(fields).encode() if fields else None))


def download():
    stage = request("/releases/" + ID)
    expect(stage["draft"] and stage["tag_name"] == "incoming-" + TAG
           and stage["target_commitish"] == REV, "unrecognized staging area")
    items = stage["assets"]
    expect({a["name"] for a in items} == FILES and len(items) == len(FILES), "unexpected inventory")
    DIST.mkdir(exist_ok=False)
    for a in items:
        name = a["name"]
        expect(a["state"] == "uploaded" and a["size"] < 130000000, "invalid staging file")
        with (DIST / name).open("xb") as f:
            subprocess.run(["gh", "api", API + "/releases/assets/" + str(a["id"]),
                            "-H", "Accept: application/octet-stream"], stdout=f, check=True)
        expect("sha256:" + digest(name) == a["digest"], "incorrect download")
    expect(digest("SHA256SUMS") == APPROVED, "review digest mismatch")


def digest(name):
    return hashlib.sha256((DIST / name).read_bytes()).hexdigest()


def publish():
    expect(os.environ["GITHUB_REF"] == "refs/tags/" + TAG, "publication requires signed tag")
    expect(request("/commits/" + TAG)["sha"] == REV and digest("SHA256SUMS") == APPROVED,
           "unexpected tag or inputs")
    expect(not any(r["tag_name"] == TAG for r in request("/releases?per_page=100")),
           "existing release, use a new version")
    notes = (ROOT / "RELEASE_NOTES.md").read_text("utf-8")
    url = "https://github.com/" + REPO + "/blob/" + TAG + "/"
    for path in ("README.md", "README.zh-CN.md", "docs/distribution.md", "docs/reproduction.md",
                 "docs/proofs.md"):
        notes = notes.replace("](" + path + ")", "](" + url + path + ")")
    Audit().scan(notes.encode())
    staged = request("/releases", dict(tag_name=TAG, target_commitish=REV, draft=True,
                                      name="LeanSynth 1.8.0 · Community edition", body=notes))
    expect(staged["author"]["login"] == BOT and staged["draft"], "unexpected draft owner")
    subprocess.run(["gh", "release", "upload", TAG, "--repo", REPO,
                    *(str(DIST / k) for k in sorted(FILES))], check=True)
    route = "/releases/" + str(staged["id"])
    draft = request(route)
    expect(draft["draft"] and draft["tag_name"] == TAG and len(draft["assets"]) == len(FILES)
           and {a["name"] for a in draft["assets"]} == FILES, "upload incomplete")
    for a in draft["assets"]:
        expect(a["uploader"]["login"] == BOT and a["digest"] == "sha256:" + digest(a["name"]),
               "unexpected uploader or hash")
    expect(request("")["private"] and request("/commits/" + TAG)["sha"] == REV, "state changed")
    subprocess.run(["gh", "api", API + route, "-X", "PATCH", "-f", "tag_name=" + TAG,
                    "-F", "draft=false", "-f", "make_latest=true", "--silent"], check=True)
    print("Published private release", staged["id"])


if __name__ == "__main__":
    expect(ID.isdecimal() and request("")["private"], "expected private staging")
    if sys.argv[1] == "fetch":
        download()
    elif sys.argv[1] == "publish":
        publish()
    else:
        raise ValueError("unknown operation")
