"""Reproduce both deposited Python checks and the Lean companion checks."""
from pathlib import Path
import hashlib
import re
import subprocess
import sys
import tempfile
import zipfile

ROOT = Path(__file__).resolve().parent
PACKAGE = "Zeraoulia_3D_Lame_Exact_Verification_Package_v1.0.1"
ARCHIVE_SHA256 = "213685425592bf820c2d932f8c7e1cb89907ec49cbf1f4ccaafb3626e2084a3f"
def run(args, cwd=ROOT, capture=False):
    print("+", " ".join(map(str, args)), flush=True)
    result = subprocess.run(args, cwd=cwd, check=True, text=True,
                            stdout=subprocess.PIPE if capture else None,
                            stderr=subprocess.STDOUT if capture else None)
    if capture:
        print(result.stdout, end="", flush=True)
        return result.stdout
    return ""

def main():
    with tempfile.TemporaryDirectory(prefix="mazya43-") as tmp:
        wd = Path(tmp)
        archive = ROOT / (PACKAGE + ".zip")
        if hashlib.sha256(archive.read_bytes()).hexdigest() != ARCHIVE_SHA256:
            raise RuntimeError("Unexpected original archive digest")
        with zipfile.ZipFile(archive) as z:
            for member in z.namelist():
                path = (wd / member).resolve()
                if not path.is_relative_to(wd.resolve()):
                    raise RuntimeError("Unsafe archive path")
            z.extractall(wd)
        project = wd / PACKAGE
        run([sys.executable, "verify_all.py"], cwd=project)
        certificate = wd / "certificate.txt"
        run([sys.executable, str(ROOT / "export_certificate.py"),
             str(project / "certificate.npz"), str(certificate)])
        audit = run(["lake", "env", "lean", "Mazya43.lean"], capture=True)
        rows = re.findall(r"'(Mazya43\.[^']+)' depends on axioms: \[([^\]]*)\]", audit)
        expected = {"conditional_defect", "energy_sum", "threshold_exact", "gap_exact",
                    "gap_positive", "certificate_strict", "defect_exact", "defect_negative",
                    "scaled_defect_negative"}
        if {name.split(".")[-1] for name, _ in rows} != expected or len(rows) != len(expected):
            raise RuntimeError("Missing or duplicate axiom audit")
        allowed = {"propext", "Classical.choice", "Quot.sound"}
        for name, axioms in rows:
            if not {x.strip() for x in axioms.split(",") if x.strip()} <= allowed:
                raise RuntimeError(f"Unexpected axiom in {name}: {axioms}")
        run(["lake", "build"])
        output = run(["lake", "exe", "verify", str(certificate)], capture=True)
        if "PASS: Lean executable recomputed exact Fourier energies and certificate bound." not in output:
            raise RuntimeError("Lean verifier did not report success")
        print("ALL CHECKS PASSED: 9 kernel-audited declarations and 3 exact computational verification paths.")

if __name__ == "__main__":
    main()
