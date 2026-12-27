"""Build analytic modules and verify the exact standard-axiom audit."""
from pathlib import Path
import re
import subprocess
import sys

root = Path(__file__).resolve().parent
modules = {
    "Mazya43Analytic.lean": 28,
    "FourierBridge.lean": 8,
    "EnergyBridge.lean": 10,
}
allowed = {"propext", "Classical.choice", "Quot.sound"}
total = 0
for module, count in modules.items():
    source = (root / module).read_text(encoding="utf-8")
    expected = re.findall(r"^#print axioms (\w+)", source, re.M)
    if len(expected) != count:
        sys.exit(f"Incorrect expected theorem count in {module}")
    p = subprocess.run(["lake", "env", "lean", module], cwd=root,
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                       encoding="utf-8", check=False)
    print(p.stdout, end="")
    if p.returncode != 0:
        sys.exit(f"Lean failed for {module}: {p.returncode}")
    rows = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", p.stdout)
    rows += [(name, "") for name in re.findall(
        r"'([^']+)' does not depend on any axioms", p.stdout)]
    actual = {name.rsplit(".", 1)[-1] for name, axioms in rows}
    if actual != set(expected) or len(rows) != count:
        sys.exit(f"Unexpected axiom report count/names for {module}")
    for name, axioms in rows:
        if not {x.strip() for x in axioms.split(",") if x.strip()} <= allowed:
            sys.exit(f"Unexpected dependency in {name}: {axioms}")
    total += count
print(f"PASS: {total} kernel-audited analytic declarations. No complete PDE theorem claimed.")
