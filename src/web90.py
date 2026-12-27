"""Self-contained report renderer and authenticated, single-user loopback workspace."""

from collections import deque
from base64 import b64encode
import csv
import hashlib
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
import json
import math
from pathlib import Path
import re
import secrets
import subprocess
import sys
import threading
import webbrowser

from release_version import VERSION
import technology

ASSETS = Path(__file__).resolve().with_suffix("")
COLUMNS = "candidate mode area worst slack hold period drc ss tt ff sha256"
ACTIONS = "period step arm added reward decision model duel deadline saving attempt operator edits parent_step"
SEARCH_VARIANTS = ("full", "no_seeds", "no_path", "no_reward", "no_critical", "no_sharing", "no_recovery", "no_compete", "no_both")
STEM = re.compile(r"[A-Za-z0-9_][A-Za-z0-9_.-]*")


def relative(root, name):
    """Do not let requests or symlinked result files redirect reads and writes."""
    if not isinstance(name, str) or not name or re.search(r"[\x00-\x1f:\\*?\[\]]", name):
        raise ValueError("Expected a workspace-relative path")
    path = Path(name)
    if path.is_absolute() or any(p.startswith((".", "-")) for p in path.parts):
        raise ValueError("Use a path inside the workspace without hidden directories or '..'")
    path = root / path
    if path.resolve() != path or not path.is_relative_to(root):
        raise ValueError("Symlinks are not supported in workspace paths")
    return path


def dataset(out):
    out = Path(out).resolve()

    def report(name, optional=False):
        path = relative(out, name)
        if optional and not path.exists():
            return {}
        data = json.loads(path.read_bytes())
        if not isinstance(data, dict):
            raise ValueError("Invalid run report")
        return data

    def rows(name, fields):
        path = relative(out, name)
        if not path.exists():
            return []
        allowed = fields.split()
        with path.open(encoding="utf-8", newline="") as source:
            return [{k: row[k] for k in allowed if k in row} for row in csv.DictReader(source)]

    summary = report("reports/summary.json")
    summary.pop("report", None)
    if not summary.get("output_sha256"):
        raise ValueError("Missing mapped netlist digest")
    front = rows("pareto/frontier.csv", COLUMNS)
    for r in front:
        if not STEM.fullmatch(r.get("candidate") or ""):
            raise ValueError("Invalid candidate identifier")
    return {
        "summary": summary,
        "timing": report("reports/timing.json", optional=True),
        "verification": report("verification/result.json", optional=True),
        "front": front,
        "points": rows("points.csv", "area worst"),
        "schedule": rows("schedule.csv", ACTIONS),
    }


def html(data):
    text = (ASSETS / "index.html").read_text(encoding="utf-8")
    for marker, path in [("STYLES", "app.css"), ("APPLICATION", "app.js")]:
        text = text.replace("/*" + marker + "*/", (ASSETS / path).read_text(encoding="utf-8"))
    safe = json.dumps(data, allow_nan=False, separators=(",", ":")).replace("<", "\\u003c")
    return text.replace("{{VERSION}}", VERSION).replace("/*PAYLOAD*/", safe).encode("utf-8")


def render(out: Path, embed=False):
    """Re-render after synthesis or analysis without invoking any engine code."""
    out = Path(out).resolve()
    path = relative(out, "reports/index.html")
    data = dataset(out)
    if embed:
        files = {"mapped": ("netlist/mapped.v", data["summary"]["output_sha256"])}
        for r in data["front"]:
            key = r["candidate"]
            files[key] = (f"pareto/candidates/{key}.v", r["sha256"])
        if sum(relative(out, name).stat().st_size for name, _ in files.values()) > 32 * 1024**2:
            raise ValueError(
                "Netlists exceed the 32 MiB portable report limit. Use the project directory."
            )
        data["netlists"] = {}
        for key, (name, digest) in files.items():
            payload = relative(out, name).read_bytes()
            if hashlib.sha256(payload).hexdigest() != digest:
                raise ValueError("Netlist digest mismatch")
            data["netlists"][key] = b64encode(payload).decode("ascii")
    body = html(data)
    tmp = path.with_name("index-" + secrets.token_hex(8) + ".tmp")
    with tmp.open("xb") as f:
        f.write(body)
    tmp.replace(path)
    return path


def technology_args(root, body):
    """Validate all technology paths on the server, including nested TOML entries.

    Pass the expanded library list to the CLI so a later change to a TOML file
    cannot introduce unvalidated paths between submission and execution.
    """
    def library(parent, name):
        path = relative(parent, name)
        if not path.name.lower().endswith((".lib", ".lib.gz")) or not path.is_file():
            raise ValueError("Choose an existing workspace .lib or .lib.gz file")
        return str(path)

    def records(value):
        if isinstance(value, str):
            value = [line.strip() for line in value.splitlines() if line.strip()]
        if not isinstance(value, list) or not value or not all(isinstance(x, str) for x in value):
            raise ValueError("Provide one file path or NAME=path per line")
        return value

    def macros(parent, value):
        result = []
        for item in records(value):
            path = relative(parent, item)
            if not path.name.lower().endswith((".lib", ".lib.gz", ".json")) or not path.is_file():
                raise ValueError("Choose an existing workspace .lib, .lib.gz or .json macro file")
            result.extend(("--macro", str(path)))
        return result

    explicit = macros(root, body["macro"]) if "macro" in body else []
    keys = [key for key in ("technology", "liberty", "corner") if key in body]
    if not keys:
        return explicit
    if len(keys) > 1:
        raise ValueError("Choose a technology file, Liberty files or named corners")
    key = keys[0]
    parent = root
    args = []
    if key == "technology":
        if body[key] == technology.BUILTIN:
            return ["--technology", technology.BUILTIN, *explicit]
        path = relative(root, body[key])
        if path.suffix.lower() != ".toml" or not path.is_file():
            raise ValueError("Choose an existing workspace technology TOML file")
        try:
            import tomllib
        except ModuleNotFoundError:
            import tomli as tomllib
        with path.open("rb") as stream:
            document = tomllib.load(stream)
        if set(document) != {"technology"}:
            raise ValueError("Use a TOML file containing only [technology]")
        # Keep relative paths intact until the workspace guard has checked them.
        body = technology.config(document["technology"], Path("."))
        if "technology" in body:
            raise ValueError("A technology file must define its Liberty views directly")
        if "macro" in body:
            configured = macros(path.parent, body["macro"])
            explicit = explicit or configured
        args.extend(("--technology-name", body["technology_name"]))
        key = "liberty" if "liberty" in body else "corner"
        parent = path.parent
    if key == "liberty":
        for item in records(body[key]):
            args.extend(("--liberty", library(parent, item)))
    elif key == "corner":
        for item in records(body[key]):
            name, sep, path = item.partition("=")
            if not sep:
                raise ValueError("Expected NAME=relative/path.lib")
            args.extend(("--corner", technology.valid_name(name.strip()) + "=" + library(parent, path.strip())))
    return args + explicit


def command(root, body):
    required = {"input", "output", "period", "steps"}
    optional = {"top", "objective", "area", "verify", "threads", "technology", "liberty", "corner",
                "macro", "variant", "effort", "theorem", "theorem_disable"}
    if not required <= body.keys() <= required | optional:
        raise ValueError("Invalid synthesis arguments")
    src, out = (relative(root, body[k]) for k in ("input", "output"))
    if not src.is_file() or (src.name != "nand.txt" and src.suffix not in {".v", ".sv", ".json"}):
        raise ValueError("Choose nand.txt, a .v or .sv source or a .json hardware description")
    if out.exists():
        raise ValueError("Please choose a new output directory")

    def positive(value):
        number = float(value)
        if not math.isfinite(number) or number <= 0:
            raise ValueError("Expected a positive, finite value")
        return str(number)

    periods = [positive(x) for x in str(body["period"]).replace(",", " ").split()]
    if not 1 <= len(periods) <= 32 or len(set(periods)) != len(periods):
        raise ValueError("Enter 1 to 32 distinct clock periods")
    mode = "synth" if len(periods) == 1 else "explore"
    cmd = [sys.executable, "-B", str(ASSETS.with_name("cli.py")), mode, str(src)]
    cmd += ["--period" if mode == "synth" else "--periods", *periods]
    top, objective = body.get("top", ""), body.get("objective", "balanced")
    if not top and src.suffix in {".v", ".sv"} and src.name != "reference_nand.v":
        raise ValueError("Specify the top module for RTL inputs")
    if top:
        if not re.fullmatch("[A-Za-z_][A-Za-z0-9_$]*", top):
            raise ValueError("Invalid top module")
        cmd += ["--top", top]
    steps = str(body["steps"])
    if steps not in map(str, range(32, 49)) or objective not in (
        "balanced",
        "pareto",
        "area",
        "delay",
    ):
        raise ValueError("Invalid search budget or objective")
    threads = str(body.get("threads", 1))
    if threads not in map(str, range(1, 33)):
        raise ValueError("Use 1 to 32 concurrent periods")
    cmd += ["--threads", threads, "--no-color"]
    variant = body.get("variant", "full")
    if variant not in SEARCH_VARIANTS:
        raise ValueError("Invalid search variant")
    tech = technology_args(root, body)
    restricted = variant in ("no_sharing", "no_recovery")
    views = "--corner" in tech or "--liberty" in tech
    if not views and (restricted or body.get("theorem", "off") != "off"):
        import sequential

        views = sequential.is_state([src])
        if restricted and not views:
            raise ValueError("Choose explicit Liberty views or a design with state for this variant.")
    cmd += tech
    if "effort" in body:
        if body["effort"] not in ("quality", "fast", "standard", "high"):
            raise ValueError("Invalid effort")
        cmd += ["--effort", body["effort"]]
    if "theorem" in body or "theorem_disable" in body:
        from project90 import check_theorem

        check_theorem(dict(theorem=body.get("theorem", "off"),
                           theorem_disable=body.get("theorem_disable", "none"),
                           effort=body.get("effort", "quality"), views=views))
        for key in ("theorem", "theorem_disable"):
            if key in body:
                cmd += ["--" + key.replace("_", "-"), body[key]]
    if "variant" in body:
        cmd += ["--variant", variant]
    if body.get("verify") == "on":
        cmd += ["--verify"]
    cmd += ["--steps", steps, "--objective", objective, "--output", str(out), "--json"]
    if body.get("area", "") != "":
        cmd += ["--max-area", positive(body["area"])]
    return cmd


def download(run, candidate):
    if candidate is None:
        name = "netlist/mapped.v"
        digest = json.loads(relative(run, "reports/summary.json").read_bytes())["output_sha256"]
    else:
        if not STEM.fullmatch(candidate):
            raise ValueError("Invalid candidate identifier")
        entries = {r["candidate"]: r["sha256"] for r in dataset(run)["front"]}
        if candidate not in entries:
            raise ValueError("Unknown candidate")
        name = "pareto/candidates/" + candidate + ".v"
        digest = entries[candidate]
    payload = relative(run, name).read_bytes()
    if hashlib.sha256(payload).hexdigest() != digest:
        raise ValueError("Netlist digest mismatch")
    return payload


class Workspace:
    def __init__(self, root):
        self.root = root.resolve(strict=True)
        if not self.root.is_dir():
            raise ValueError("Choose a workspace directory")
        self.lock = threading.Lock()
        self.state = {"phase": "idle"}
        self.token = secrets.token_urlsafe(32)

    def launch(self, body):
        args = command(self.root, body)
        with self.lock:
            if self.state["phase"] == "running":
                raise ValueError("A run is already in progress")
            self.state = {"output": body["output"], "phase": "running", "log": []}
            threading.Thread(target=self.worker, args=(args,), daemon=True).start()

    def worker(self, args):
        log = deque(maxlen=10)
        try:
            with subprocess.Popen(
                args,
                cwd=self.root,
                stdin=subprocess.DEVNULL,
                stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,
                text=True,
                errors="replace",
            ) as proc:
                for line in proc.stdout:
                    log.append(line.rstrip()[:512])
                    with self.lock:
                        self.state["log"] = list(log)
                code = proc.wait()
        except OSError as exc:
            code = -1
            log.append(str(exc))
        phase = "review" if code in (3, 4, 5) else "failed" if code else "complete"
        with self.lock:
            self.state.update(phase=phase, code=code, log=list(log))


class Handler(BaseHTTPRequestHandler):
    def log_message(self, *args):
        pass

    def reply(self, status, data, kind="application/json"):
        if kind == "application/json":
            data = json.dumps(data, allow_nan=False).encode()
        self.send_response(status)
        self.send_header("Content-Type", kind)
        self.send_header("Content-Length", str(len(data)))
        self.send_header("X-Content-Type-Options", "nosniff")
        self.send_header("Cache-Control", "no-store")
        self.send_header("Referrer-Policy", "no-referrer")
        self.send_header(
            "Content-Security-Policy",
            "default-src 'none'; connect-src 'self'; style-src 'unsafe-inline'; "
            "script-src 'unsafe-inline'; frame-ancestors 'none'; base-uri 'none'; form-action 'none'",
        )
        self.end_headers()
        self.wfile.write(data)

    @property
    def host(self):
        return "127.0.0.1:" + str(self.server.server_port)

    def do_GET(self):
        if self.headers.get("Host") != self.host or self.path != "/":
            return self.reply(404, {})
        return self.reply(200, html(None), "text/html; charset=utf-8")

    def do_POST(self):
        app = self.server.app
        if (
            self.headers.get("Host") != self.host
            or self.headers.get("Origin") != "http://" + self.host
            or not secrets.compare_digest(
                self.headers.get("X-LeanSynth-Token", "").encode(), app.token.encode()
            )
        ):
            return self.reply(403, {"error": "Open the session URL printed by leansynth gui"})
        try:
            size = int(self.headers["Content-Length"])
            if not 0 < size <= 8192 or self.headers.get_content_type() != "application/json":
                raise ValueError("Expected a small JSON request")
            body = json.loads(self.rfile.read(size))
            if not isinstance(body, dict):
                raise ValueError("Expected a JSON object")
            if self.path in ("/open", "/download"):
                run = relative(app.root, body["output"])
                if self.path == "/download":
                    return self.reply(
                        200, download(run, body.get("candidate")), "application/octet-stream"
                    )
                return self.reply(200, dataset(run))
            if self.path == "/run":
                app.launch(body)
            elif self.path != "/state":
                return self.reply(404, {})
            with app.lock:
                state = app.state.copy()
            return self.reply(200, state)
        except FileNotFoundError:
            return self.reply(404, {"error": "Missing run or file. Check the output directory."})
        except (ValueError, OSError, TypeError, KeyError, OverflowError) as exc:
            return self.reply(400, {"error": str(exc)})


def serve(root: Path, port: int, open_browser: bool):
    app = Workspace(root)
    with ThreadingHTTPServer(("127.0.0.1", port), Handler) as server:
        server.app = app
        url = f"http://127.0.0.1:{server.server_port}/#{app.token}"
        print("LeanSynth GUI", url, file=sys.stderr, flush=True)
        if open_browser:
            webbrowser.open(url)
        try:
            server.serve_forever()
        except KeyboardInterrupt:
            pass
    return 0
