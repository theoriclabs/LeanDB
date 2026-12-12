#!/usr/bin/env python3
"""Verify that every negative-compile fixture in Tests/NegativeCompile/ fails to compile
with its expected diagnostic marker."""
import pathlib, subprocess, sys
from concurrent.futures import ThreadPoolExecutor

ROOT = pathlib.Path(__file__).resolve().parent.parent
FIX_DIR = ROOT / "Tests" / "NegativeCompile"

# (filename, expected substring in lean stdout/stderr)
CASES = [
    ("N01_FactClosure.lean", "rejects function closure"),
    ("N02_FactIO.lean", "deriving Fact rejects"),
    ("N03_FactIORef.lean", "rejects impure/secret type"),
    ("N04_FactNonDecidableProp.lean", "non-decidable Prop"),
    ("N05_FactPassword.lean", "rejects impure/secret type"),
    ("N06_RequireIndexUnindexed.lean", "is false"),
    ("N07_RequireIndexSkippedMiddle.lean", "is false"),
    ("N08_RequireIndexWrongOrder.lean", "is false"),
    ("N09_RequireIndexUnindexedJoin.lean", "is false"),
    ("N10_CrossSchemaTable.lean", "HasTableInst"),
    ("N11_CrossTableIdMismatch.lean", "Application type mismatch"),
    ("N12_WriteInsideQuery.lean", "Type mismatch"),
    ("N13_RequireIndexJoinUnindexedLeft.lean", "is false"),
    ("N14_RequireIndexComputedProj.lean", "is false"),
]

def run_one(case):
    fname, expected = case
    fpath = FIX_DIR / fname
    proc = subprocess.run(
        ["lake", "env", "lean", str(fpath)],
        cwd=ROOT, capture_output=True, text=True, timeout=60
    )
    out = (proc.stdout or "") + "\n" + (proc.stderr or "")
    if proc.returncode == 0:
        return (fname, False, "UNEXPECTEDLY COMPILED!")
    if expected not in out:
        return (fname, False, f"failed to compile, but missing expected '{expected}':\n{out[:400]}")
    return (fname, True, "rejected as expected")

def main():
    failed = 0
    with ThreadPoolExecutor(max_workers=4) as ex:
        for fname, ok, msg in ex.map(run_one, CASES):
            status = "PASS" if ok else "FAIL"
            print(f"  [{status}] {fname}: {msg}")
            if not ok:
                failed += 1
    print(f"Negative compile summary: {len(CASES) - failed}/{len(CASES)} rejected as expected")
    sys.exit(1 if failed else 0)

if __name__ == "__main__":
    main()
