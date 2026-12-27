# Maz'ya Problem 43 — analytic Lean 4 milestones (work in progress)

Companion to Rafik Zeraoulia, *A Computer-Assisted Counterexample to a Sharp
Lp-Dissipativity Conjecture for the Three-Dimensional Lamé Operator*,
Integral Equations and Operator Theory 98:52 (2026),
DOI: 10.1007/s00020-026-02874-6.

**Scope:** a substantial partial formalization, **not** a complete kernel-verified
disproof. The published result and exact executable verification are distinct
from the Lean kernel proof. The previous root project is unchanged.

## Checked modules

- `Mazya43Analytic.lean`: endpoint exponents and planar equality, actual
  field nonvanishing, completed-square dual bound and its integrated form,
  coordinate derivatives, real-power chain/product rule on slices,
  transformation cancellations, cutoff expansion, quantitative cubic
  dominance, and conditional real defect inequalities.
- `FourierBridge.lean`: exact integration of complex Fourier modes on the
  product of three periods, finite sums, multiplication and weighted-square
  convolution. These are mathematical statements about integrals, not
  executable checks.
- `EnergyBridge.lean`: exactly integrates all nine squared derivatives
  and the squared divergence of the actual field. The two mean energies are
  72439343/12500000 and 5562367/6250000. The total actual mean is
  83564077/12500000. Proves the integrated completed-square bound for the
  actual field, and periodic negativity given the explicit certificate
  lower-bound hypothesis.

## Reproduce

From this directory with Elan and Python 3 installed:

```sh
lake exe cache get
lake build
python audit.py
```

No native_decide, custom axioms or admitted proofs are used in these modules.
The audit checks the actual axiom reports and rejects any unexpected dependency.
Toolchain: Lean 4.37.0-rc1; mathlib pinned by the included manifest.

## Outstanding proof obligations

1. Define the actual four certificate trigonometric polynomials in Lean,
   relate their finite coefficients to the deposited NPZ, prove the
   conjugate symmetry, and kernel-prove their exact weighted-square/linear
   constant coefficient evaluation. The root executable verifies these
   calculations but is not a proof term.
2. Relate the periodic defect density to the derivatives of the norm and
   transformed vector fields completely; construct the flat cutoff, prove
   smoothness (including positive powers) and the uniform boundary estimate,
   prove the geometric periodic tiling integral, and derive the compactly
   supported negative integral.
3. Formalize the Lamé operator and the Lp dissipativity predicate for arbitrary
   nonempty open subsets of R³; prove the integration-by-parts identity and
   support-preserving rescaling and translation, and conclude the negation
   of dissipativity at the two exponents.

The conditional theorem `Mazya43Energy.periodic_negative` expressly requires
the lower bound for the actual certificate integrals. It does not assume
the full PDE theorem or claim that the certificate obligation is discharged.
