"""Python interface to the LeanSynth CLI. All synthesis runs in a separate process."""

from collections import deque
from collections.abc import Mapping
from dataclasses import dataclass
import json
from os import PathLike
from pathlib import Path
import re
import subprocess
import sys
import tempfile
from typing import Callable, Iterable

_CLI = Path(__file__).resolve().parents[2] / "src" / "cli.py"
__version__ = (Path(__file__).resolve().parents[2] / "VERSION").read_text(encoding="ascii").strip()
PathArg = str | PathLike[str]
Sources = PathArg | Iterable[PathArg]


class LeanSynthError(RuntimeError):
    """A failed command or an invalid CLI response, with the original diagnostics."""

    def __init__(self, command, returncode, result, diagnostics, stdout):
        self.returncode = returncode
        self.result = result
        self.diagnostics = diagnostics
        self.stdout = stdout
        detail = (result or {}).get("error") or diagnostics.strip() or stdout.strip()
        if returncode == 0:
            detail = "expected a JSON object from the CLI"
        super().__init__(f"leansynth {command} (exit {returncode}): {detail}")


def _paths(values):
    paths = [values] if isinstance(values, (str, PathLike)) else list(values)
    if not paths:
        raise ValueError("expected at least one input")
    return paths


def _library_path(value):
    if not isinstance(value, (str, PathLike)) or not str(value).strip():
        raise ValueError("expected a nonempty technology or Liberty path")
    return str(value)


def _macro_args(files):
    for value in _paths(files):
        path = _library_path(value)
        if not path.lower().endswith((".lib", ".lib.gz", ".json")):
            raise ValueError("expected a .lib, .lib.gz or .json macro file")
        yield "--macro"
        yield path


@dataclass(frozen=True)
class Technology:
    """A reusable technology selection. Paths are resolved by the CLI in the client cwd."""

    _argv: tuple[str, ...]

    def with_macros(self, files: Sources) -> "Technology":
        """Return a copy with additional macro descriptions in command-line order."""
        return Technology((*self._argv, *_macro_args(files)))

    @classmethod
    def from_file(cls, config: PathArg) -> "Technology":
        """Load a technology TOML file when the command runs."""
        return cls(("--technology", _library_path(config)))

    @classmethod
    def from_liberty(cls, libraries: Sources) -> "Technology":
        """Use a single Liberty file or a sequence with one file per corner."""
        args = []
        for path in _paths(libraries):
            args.extend(("--liberty", _library_path(path)))
        return cls(tuple(args))

    @classmethod
    def from_corners(cls, corners: Mapping[str, Sources]) -> "Technology":
        """Map a corner name to a path or to multiple parts of one cell library."""
        if not isinstance(corners, Mapping) or not corners:
            raise ValueError("expected a nonempty mapping of corner names to libraries")
        args = []
        for name, libraries in corners.items():
            if not isinstance(name, str) or not re.fullmatch(r"[A-Za-z0-9_][A-Za-z0-9_.+-]{0,95}", name):
                raise ValueError("invalid corner name")
            for path in _paths(libraries):
                args.extend(("--corner", f"{name}={_library_path(path)}"))
        return cls(tuple(args))


def _flags(options):
    specified = [k for k in ("technology", "liberty", "corner", "corners")
                 if options.get(k) is not None and options[k] is not False]
    if len(specified) > 1:
        raise ValueError("choose only one of technology, liberty, corner or corners")
    if options.get("macro") is not None and options.get("macros") is not None:
        raise ValueError("choose either macro or macros")
    for name, value in options.items():
        if value is False or value is None:
            continue
        if name == "technology" and isinstance(value, Technology):
            yield from value._argv
            continue
        if name in ("macro", "macros"):
            yield from _macro_args(value)
            continue
        if name == "liberty":
            yield from Technology.from_liberty(value)._argv
            continue
        if name == "corners" or (name == "corner" and isinstance(value, Mapping)):
            yield from Technology.from_corners(value)._argv
            continue
        if name == "corner":
            for item in _paths(value):
                yield "--corner"
                yield str(item)
            continue
        if name in ("include", "define") and isinstance(value, (tuple, list)):
            for item in value:
                yield "--" + name
                yield str(item)
            continue
        yield "--" + name.replace("_", "-")
        if value is True:
            continue
        if isinstance(value, (tuple, list)):
            if not value:
                raise ValueError(f"empty list for {name}")
            yield from map(str, value)
        else:
            yield str(value)


class Client:
    """Run the checkout's CLI in cwd and optionally stream stderr lines to progress."""

    def __init__(self, cwd: PathArg | None = None, progress: Callable[[str], None] | None = None):
        self.cwd = cwd
        self.progress = progress

    def call(self, command: str, *args, **options) -> dict:
        """Return one decoded JSON object. Use positional arguments for raw CLI tokens."""
        argv = [
            sys.executable,
            "-B",
            "-X",
            "utf8",
            str(_CLI),
            "--json",
            command,
            *map(str, args),
            *_flags(options),
        ]
        tail = deque(maxlen=80)
        # A file for stdout lets us consume progress live without a full second pipe
        # blocking a command that emits a large report.
        with tempfile.TemporaryFile() as output:
            with subprocess.Popen(
                argv,
                cwd=self.cwd,
                stdout=output,
                stderr=subprocess.PIPE,
                encoding="utf-8",
                errors="replace",
            ) as process:
                try:
                    for line in process.stderr:
                        tail.append(line)
                        if self.progress is not None:
                            self.progress(line.rstrip("\r\n"))
                except BaseException:
                    process.terminate()
                    raise
            output.seek(0)
            raw = output.read().decode("utf-8", errors="replace")
        try:
            result = json.loads(raw)
        except json.JSONDecodeError:
            result = None
        if not isinstance(result, dict):
            result = None
        if process.returncode or result is None:
            raise LeanSynthError(command, process.returncode, result, "".join(tail), raw)
        return result

    def doctor(self, **options) -> dict:
        return self.call("doctor", **options)

    def prepare(self, **options) -> dict:
        return self.call("prepare", **options)

    def synth(self, inputs: Sources, *, output: PathArg, **options) -> dict:
        return self.call("synth", *_paths(inputs), output=output, **options)

    def explore(
        self, inputs: Sources, *, periods: Iterable[float], output: PathArg, **options
    ) -> dict:
        return self.call(
            "explore", *_paths(inputs), periods=list(periods), output=output, **options
        )

    def run(self, config: PathArg = "leansynth.toml", **options) -> dict:
        return self.call("run", config, **options)

    def report(self, run: PathArg, **options) -> dict:
        return self.call("report", run, **options)

    def sta(self, run: PathArg, **options) -> dict:
        return self.call("sta", run, **options)

    def verify(self, run: PathArg, **options) -> dict:
        return self.call("verify", run, **options)

    def candidate(self, run: PathArg, digest: str, *, sta=True, verify=True) -> dict:
        """Check a frontier netlist without changing the mapped choice."""
        return self.call("candidate", run, digest, sta=sta, verify=verify)

    def optimize(self, run: PathArg, *, output: PathArg, **options) -> dict:
        return self.call("optimize", run, output=output, **options)

    def resume(self, run: PathArg, **options) -> dict:
        return self.call("resume", run, **options)

    def compare(self, left: PathArg, right: PathArg, **options) -> dict:
        return self.call("compare", left, right, **options)

    def block(self, source: PathArg, output: PathArg, *, period: float, **options) -> dict:
        return self.call("block", source, output, period=period, **options)

    def train(self, output: PathArg, runs: Sources, **options) -> dict:
        return self.call("train", output, *_paths(runs), **options)


_default = Client()
call = _default.call
doctor = _default.doctor
prepare = _default.prepare
synth = _default.synth
explore = _default.explore
run = _default.run
report = _default.report
sta = _default.sta
verify = _default.verify
candidate = _default.candidate
optimize = _default.optimize
resume = _default.resume
compare = _default.compare
block = _default.block
train = _default.train
