"""Offline release replay. Run from the unpacked directory with python3 check.py."""
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parent
PYTHON = [sys.executable, "-B", "-X", "utf8"]


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def integrity():
    seen = set()
    for row in (ROOT/"SHA256SUMS").read_text("ascii").splitlines():
        digest, name = row.split("  ", 1)
        path = ROOT/name
        require(name not in seen and not path.is_symlink() and
                path.resolve().is_relative_to(ROOT), f"bad manifest entry {name}")
        require(hashlib.sha256(path.read_bytes()).hexdigest() == digest,
                f"SHA-256 mismatch for {name}")
        seen.add(name)
    files = {p.relative_to(ROOT).as_posix() for d in DIRECTORIES for p in (ROOT/d).iterdir()
             if p.is_file() and p.name not in {".DS_Store", "SHA256SUMS"}}
    require(files == seen, f"manifest inventory differs by {sorted(files ^ seen)}")
    print(f"Verified {len(seen)} file digests", flush=True)


def run(*args, data=None, env=None):
    p = subprocess.run(args, cwd=ROOT, env=env, input=data, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT)
    if p.returncode:
        print(p.stdout.decode("utf8", "replace"), file=sys.stderr)
        raise RuntimeError(f"{Path(args[0]).name} failed on {' '.join(map(str,args[1:]))}")
    return p.stdout


def python(script, *args, data=None):
    return run(*PYTHON, script, *args, data=data)


def test(script, *args, data=None):
    output = python(script, *args, data=data).decode("utf8")
    print(output.rstrip(), flush=True)
    return output


def prove():
    lean = os.environ.get("LEAN") or shutil.which("lean")
    require(lean, "Lean 4.19.0 required. Put lean on PATH or set LEAN to the executable.")
    version = run(lean, "--version").decode().strip()
    require("version 4.19.0," in version, f"expected Lean 4.19.0, found {version}")
    print(version, flush=True)
    require({p.stem for p in ROOT.glob("*.lean")} == set(MODULES), "Lean inventory")
    out = Path(tempfile.mkdtemp(prefix=".replay-", dir=ROOT))
    names = set()
    try:
        # No imports from local caches or previous runs.
        env = dict(os.environ, LEAN_PATH=str(out))
        for mod in MODULES:
            source = mod + ".lean"
            obj = out/(mod+".olean")
            log = run(lean, "-j1", "-DElab.async=false", "-DwarningAsError=true",
                      "-o", obj, source, env=env).decode("utf8")
            require(obj.is_file(), f"missing object for {mod}")
            for title, deps in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", log):
                unexpected = set(deps.split(", ")) - {"propext", "Classical.choice", "Quot.sound"}
                require(not unexpected, f"{title} depends on {unexpected}")
                names.add(title)
            if log.strip():
                print(log.strip(), flush=True)
        require(names == THEOREMS, f"unexpected axiom reports {sorted(names ^ THEOREMS)}")
    finally:
        for mod in MODULES:
            (out/(mod+".olean")).unlink(missing_ok=True)
        out.rmdir()
    print(f"Lean checked {len(MODULES)} modules and {len(names)} distinct axiom reports")


TITLE = "periodic broadcast schedules"
DIRECTORIES = [".", "crosscheck"]
MODULES = ("Nest Build Growth Code Fiber Result Budget Menu Cost Window Rates "
           "Sums Draws Tables Moment Bounds Joint BankTable Probe Nonempty").split()
THEOREMS = {"Broadcast."+s for s in (
    "quadratic everyBudget robust robustBits finiteMenu Window.guarantee "
    "Window.terminal Window.testBudget Rates.bankTable").split()}
THEOREMS.update(["goodList", "badZero", "windowOne"])


def checks():
    test("finite_tests.py")
    test("table_tests.py")
    for name in ("neighbors", "finite", "rotate", "small", "depth", "budget"):
        test(f"crosscheck/{name}.py")


def main():
    start = time.monotonic()
    require(sys.version_info >= (3,10) and __debug__, "Use Python 3.10+ with assertions enabled")
    require(len(sys.argv) == 1, "Run python3 check.py without arguments")
    integrity()
    checks()
    prove()
    print(f"PASS {TITLE} ({time.monotonic()-start:.2f} s)")


if __name__ == "__main__":
    sys.stdout.reconfigure(errors="backslashreplace")
    main()
