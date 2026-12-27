"""Retain the original ResearchReplay command for the Borel project."""
from pathlib import Path
import runpy


if __name__ == "__main__":
    runpy.run_path(str(Path(__file__).with_name("replay_lean.py")), run_name="__main__")
