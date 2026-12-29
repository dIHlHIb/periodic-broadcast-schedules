"""Check the release offline with Python 3.10+ and Lean 4.19.0."""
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
    # Do not traverse Git metadata. A linked worktree has a file here.
    files = set()
    for entry in ROOT.iterdir():
        if entry.name in {".git", ".DS_Store"}:
            continue
        require(not entry.is_symlink(), f"unexpected link {entry.name}")
        if entry.name == "crosscheck":
            for child in entry.iterdir():
                if child.name == ".DS_Store":
                    continue
                require(not child.is_symlink() and child.is_file(), f"bad entry {child.name}")
                files.add(child.relative_to(ROOT).as_posix())
        else:
            require(entry.is_file(), f"unexpected directory {entry.name}")
            if entry.name != "SHA256SUMS":
                files.add(entry.name)
    manifest = (ROOT/"SHA256SUMS").read_bytes()
    require(b"\r" not in manifest and manifest.endswith(b"\n"), "expected LF in SHA256SUMS")
    seen = set()
    for row in manifest.decode("ascii").splitlines():
        digest, name = row.split("  ", 1)
        require(name in files and name not in seen, f"bad manifest entry {name}")
        data = (ROOT/name).read_bytes()
        require(b"\r" not in data, f"expected LF in {name}")
        require(hashlib.sha256(data).hexdigest() == digest, f"SHA-256 mismatch for {name}")
        seen.add(name)
    require(files == seen, f"manifest inventory differs by {sorted(files ^ seen)}")
    print(f"Verified {len(seen)} file digests", flush=True)


def run(*args, env=None):
    p = subprocess.run(args, cwd=ROOT, env=env, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT)
    if p.returncode:
        print(p.stdout.decode("utf8", "replace"), file=sys.stderr)
        raise RuntimeError(f"{Path(args[0]).name} failed on {' '.join(map(str,args[1:]))}")
    return p.stdout


def test(script):
    print(run(*PYTHON, script).decode("utf8").rstrip(), flush=True)


def prove():
    lean = os.environ.get("LEAN") or shutil.which("lean")
    require(lean, "Lean 4.19.0 required. Put lean on PATH or set LEAN to the executable.")
    version = run(lean, "--version").decode().strip()
    require("version 4.19.0," in version, f"expected Lean 4.19.0, found {version}")
    print(version, flush=True)
    require(len(set(MODULES)) == len(MODULES) and
            {p.stem for p in ROOT.glob("*.lean")} == set(MODULES), "Lean inventory")
    out = Path(tempfile.mkdtemp(prefix=".replay-", dir=ROOT))
    names = set()
    try:
        # No imports from local caches or previous runs.
        env = dict(os.environ, LEAN_PATH=str(out))
        print("Rebuilding with one worker and warnings as errors. Probe uses -t0.", flush=True)
        for mod in MODULES:
            source = mod + ".lean"
            obj = out/(mod+".olean")
            flags = ["-t0"] if mod == "Probe" else []
            log = run(lean, "-j1", "-DElab.async=false", "-DwarningAsError=true",
                      *flags, "-o", obj, source, env=env).decode("utf8")
            require(obj.is_file(), f"missing object for {mod}")
            for title, deps in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", log):
                unexpected = set(re.split(r",\s*", deps)) - {"propext", "Classical.choice", "Quot.sound"}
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


TITLE = "periodic broadcast schedules 1.1.0"
MODULES = """
Nest Build Growth Code Fiber Result Budget Menu Cost Window Rates
Sums Draws Tables Moment Bounds Joint BankTable
Counting Isolation Coverage Bank Arithmetic Scales Subsets Project LocalPlan
Targets Allocation Batch Assemble Achieve
Embedding Packing Packed MenuTail GoodMenu MenuCost Prices Goal
Parity Decoder Optimal RatePrice Regimes Period Nonempty Probe
""".split()
THEOREMS = {"Broadcast."+s for s in (
    "quadratic everyBudget robust robustBits finiteMenu Window.guarantee "
    "Window.terminal Window.testBudget").split()}
THEOREMS.update("Broadcast.Rates."+s for s in (
    "bankTable Bank.generate make_class achieve Lower.hard Lower.sampled_words "
    "Lower.sampled_cost converse goal Binary.decode common_table optimum "
    "zero_misses quarter_misses period_necessary").split())
THEOREMS.update(["goodList", "badZero", "windowOne"])


def checks():
    test("finite_tests.py")
    test("table_tests.py")
    test("bank_tests.py")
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
