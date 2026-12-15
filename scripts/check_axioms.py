"""Fail if any audited theorem depends on an axiom outside Lean's standard three."""
import re, sys

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
bad, seen = [], 0
for line in open(sys.argv[1], encoding="utf-8"):
    if "does not depend on any axioms" in line:
        seen += 1
        continue
    m = re.search(r"'(.+?)' depends on axioms: \[(.*)\]", line)
    if m:
        seen += 1
        axioms = {a.strip() for a in m.group(2).split(",") if a.strip()}
        extra = axioms - ALLOWED
        if extra:
            bad.append((m.group(1), sorted(extra)))
print(f"audited {seen} theorems")
for name, extra in bad:
    print(f"NON-STANDARD AXIOM in {name}: {extra}")
sys.exit(1 if bad or seen == 0 else 0)
