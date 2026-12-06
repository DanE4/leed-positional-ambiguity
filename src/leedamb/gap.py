"""GAP 4 (+ Cryst/CrystCat) as an independent, deterministic group-theory backend.

Installed outside the repository by `tools/install_gap.sh` (pinned versions and commits). Scripts
run as a subprocess with no stdin (a GAP error would otherwise wait in a break loop) and `-b`
(no banner)."""

from __future__ import annotations

import os
import subprocess
from pathlib import Path

GAP_HOME = Path(os.environ.get("LEEDAMB_GAP_HOME", Path.home() / ".local/share/leedamb-gap"))


def gap_binary() -> Path | None:
    exe = GAP_HOME / "env/bin/gap"
    return exe if exe.is_file() else None


def run_gap(script: str | Path, timeout: float = 600) -> str:
    """Run a GAP script file; return stdout without GAP's package-manager notices.
    Raises FileNotFoundError if GAP is not installed, RuntimeError on a GAP error."""
    exe = gap_binary()
    if exe is None:
        raise FileNotFoundError(f"GAP not installed under {GAP_HOME} (tools/install_gap.sh)")
    roots = f"{GAP_HOME / 'env/share/gap'};{GAP_HOME / 'pkgs'}"
    p = subprocess.run([str(exe), "-q", "-b", "-o", "4g", "-l", roots, str(script)],
                       stdin=subprocess.DEVNULL, capture_output=True, text=True, timeout=timeout,
                       check=False)
    out = "\n".join(line for line in p.stdout.splitlines()
                    if "packagemanager" not in line and "RootPaths" not in line)
    # GAP exits 0 after an error in a script file and writes it to stderr: match the text
    if p.returncode != 0 or any("Error," in t or "quit;' to quit" in t for t in (out, p.stderr)):
        raise RuntimeError(f"GAP failed (exit {p.returncode}):\n{out[-2000:]}\n{p.stderr[-1000:]}")
    return out
