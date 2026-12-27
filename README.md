# Maz'ya Problem 43: exact Lamé Fourier certificate and Lean 4 companion

**Research author:** Rafik Zeraoulia (Algeria). The Lean companion was developed with AI assistance.

This repository accompanies the published counterexample in *A Computer-Assisted Counterexample to a Sharp Lp-Dissipativity Conjecture for the Three-Dimensional Lamé Operator*. It preserves the original v1.0.1 certificate and Python verification package and adds 160 audited Lean declarations across the root, analytic, and packed certificate modules, as well as an independent Lean exact-integer Fourier computation.

- Published article: Integral Equations and Operator Theory 98:52 (2026), https://doi.org/10.1007/s00020-026-02874-6
- Preprint: https://www.preprints.org/manuscript/202606.1105/v1
- Manuscript record: https://zenodo.org/records/20719386

## Mathematical and verification scope

The original calculation constructs a periodic vector field and a finite Gaussian-integer Fourier certificate. With the notation of the original package, its normalized energy is E and its proposed lower bound for the defect quantity D is L. The finite computation gives

```
E = 83564077 / 12500000
L = 364124663688583479446684197 / 48318382080000000000000000
L - 9E/8 = 733373630214865046684197 / 48318382080000000000000000 > 0
E - (8/9)L = -733373630214865046684197 / 54358179840000000000000000 < 0
```

If the analytic inequality D ≥ L holds, then E − (8/9)D < 0. Lean proves that rational-arithmetic implication in `Mazya43.conditional_defect`.

Four distinct levels of assurance must not be conflated:

1. **Kernel-checked arithmetic:** Seven concrete exact rational identities/inequalities and two general conditional implication lemmas. The concrete proofs use `decide +kernel`, not native_decide. The integer implication uses omega. The rational implication uses standard library lemmas. All nine axiom audits report only propext, Classical.choice and Quot.sound.
2. **Executable exact certificate recomputation:** Lean independently constructs the Laurent polynomials of the periodic vector field, differentiates and multiplies them, checks conjugate symmetry, computes the weighted square convolutions using exact arbitrary-size integers, and compares the resulting energy and lower bound against the deposited values. This is a compiled program check, not a kernel theorem that the program implements the full Fourier calculation correctly. Python is used only to decode the original NPZ into integer rows for this Lean calculation; the exporter checks the SHA-256 digest of the original binary.
3. **Partial analytic kernel proof:** See [`analytic/`](analytic/README.md) for 46 new audited declarations, including three-dimensional Fourier orthogonality and convolution, the actual field derivatives, exact gradient and divergence energy integrals, integrated dual inequality, transformation and cutoff identities, and conditional periodic negativity. All passed Lean 4.37.0-rc1 with pinned Mathlib and only standard axioms. 
4. **Kernel-checked finite polynomial certificate:** See [`packed/`](packed/README.md) for 105 additional audited declarations, including exact signed coefficient-tree computations, integer-polynomial convolution, support and frequency-index properties, and the exact strict rational gap. The finite polynomial certificate is now kernel-checked. The remaining work is relating the weight/certificate polynomials to the real trigonometric functions and their integrated dual bound, completing localization, and proving the PDE integration-by-parts bridge. This is NOT a claim of a fully kernel-verified disproof of Problem 43.

## Reproduce

Requirements: Lean 4.37.0-rc1 (pinned in lean-toolchain), Python 3.10+ and NumPy. Elan selects the specified Lean toolchain. No Mathlib dependency is required for the original root verifier. The separate [analytic project](analytic/README.md) requires pinned Mathlib.

```sh
python -m pip install numpy
python verify.py
```

The same commands work in Windows CMD with Lean/Lake and Python on PATH. The script verifies the original ZIP digest, runs the two original Python verifiers, exports raw integer data, performs the nine kernel axiom audits, builds the Lean executable, and runs the independent exact recomputation. A successful execution ends with ALL CHECKS PASSED.

To audit only the kernel theorems, run:

```sh
lake env lean Mazya43.lean
```

For source review, `Mazya43.lean` contains both the kernel theorems and the computational checker; `export_certificate.py` implements only the data decoding; `verify.py` is the orchestration script. The original certificate archive is unmodified. Its internal license files (MIT for the original Python programs, CC BY 4.0 for original data and documents) govern that archive.

To reproduce the new packed certificate and its 105-declaration audit, from the repository root:

```sh
cd analytic
lake exe cache get
cd ..
python packed/verify_packed.py
```

## Integrity

Certificate NPZ SHA-256:
```
ee4faf41ff53d3d87ac00da6e7cc814051c0f7aaa38ce90d9134a8ee26b84d16
```

The original archive contains CITATION.cff, SHA256SUMS.txt, both reference outputs and license notices. Cite the research manuscript and its original software/data package when reusing this work.

