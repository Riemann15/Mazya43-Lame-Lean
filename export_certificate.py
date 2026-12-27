"""Decode the deposited NPZ (no Fourier computations); output dense integer rows."""
from pathlib import Path
import hashlib
import sys
import numpy as np

source = Path(sys.argv[1])
target = Path(sys.argv[2])
expected = "ee4faf41ff53d3d87ac00da6e7cc814051c0f7aaa38ce90d9134a8ee26b84d16"
if hashlib.sha256(source.read_bytes()).hexdigest() != expected:
    raise ValueError("Unexpected certificate SHA-256")
with np.load(source, allow_pickle=False) as data:
    if int(data["degree"]) != 22 or int(data["denominator"]) != 65536:
        raise ValueError("Unexpected degree or denominator")
    keys = [f"{p}_{c}" for p in ["G1", "G2", "G3", "H"] for c in ["re", "im"]]
    arrays = [data[k] for k in keys]
    if any(a.shape != (45, 45, 45) or a.dtype.kind != "i" for a in arrays):
        raise ValueError("Unexpected coefficient shape or type")
    with target.open("w", encoding="ascii", newline="\n") as out:
        for row in zip(*(a.ravel(order="C") for a in arrays)):
            out.write(" ".join(map(str, row)) + "\n")
print("Exported 91,125 rows of exact integers; input SHA-256 verified.")
