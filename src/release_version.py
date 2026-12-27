"""Public release identity, independent of the frozen synthesis engine."""

from pathlib import Path
import re

VERSION = (Path(__file__).resolve().parents[1] / "VERSION").read_text(encoding="ascii").strip()
if not re.fullmatch(r"[0-9]+\.[0-9]+\.[0-9]+", VERSION):
    raise ValueError("Invalid LeanSynth VERSION file")
KERNEL = "V89"
