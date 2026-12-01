"""Build one problem's Lean transcript and PDF using the project toolchain."""
import argparse
import os
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
TOOLS = ROOT.parent / ".tools"


def build(code):
    if not re.fullmatch(r"[A-Z][A-Z0-9_-]*", code):
        raise SystemExit("Expected a problem code such as P27.")
    problem = ROOT / code
    if not (problem / "Problem.md").is_file():
        raise SystemExit(f"Missing {code}/Problem.md. Resolve the statement first.")
    lean_files = sorted(problem.glob("*.lean"))
    if not lean_files or not (problem / "Proof.tex").is_file():
        raise SystemExit(f"{code} needs Lean source and Proof.tex before verification.")

    env = os.environ.copy()
    if (TOOLS / "elan/bin/lake").is_file():
        env["ELAN_HOME"] = str(TOOLS / "elan")
        env["PATH"] = str(TOOLS / "elan/bin") + os.pathsep + env["PATH"]
    mathlib = Path(env.get("MATHLIB_DIR", TOOLS / "mathlib")).resolve()
    if not (mathlib / "lean-toolchain").is_file():
        raise SystemExit("Set MATHLIB_DIR to a built mathlib v4.19.0 checkout.")
    with tempfile.TemporaryDirectory(dir=problem) as scratch:
        logs = []
        for source in lean_files:
            run = subprocess.run(["lake", "env", "lean", str(source)], cwd=mathlib,
                                 env=env, stdout=subprocess.PIPE,
                                 stderr=subprocess.STDOUT, text=True)
            print(run.stdout, end="")
            run.check_returncode()
            if "sorryAx" in run.stdout or "uses 'sorry'" in run.stdout:
                raise SystemExit(f"Unproved declaration in {source.name}.")
            logs.append(f"{source.name}\n{run.stdout}")
        subprocess.run(["latexmk", "-pdf", "-interaction=nonstopmode", "-halt-on-error",
                        f"-outdir={scratch}", "Proof.tex"], cwd=problem, check=True)
        out = Path(scratch)
        (out / "Verification_Rerun.txt").write_text("\n".join(logs))
        for name in ("Proof.pdf", "Verification_Rerun.txt"):
            (out / name).replace(problem / name)
        print(f"Verified {code}. Outputs in {problem}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("code")
    build(parser.parse_args().code.upper())
