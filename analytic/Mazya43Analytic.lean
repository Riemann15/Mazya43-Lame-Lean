import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
Analytic proof milestones for the published counterexample:
Rafik Zeraoulia, Integral Equations and Operator Theory 98:52 (2026),
doi:10.1007/s00020-026-02874-6.

This module formalizes algebraic and analytic reductions. It does not assert
the full PDE theorem until the Fourier-evaluation and localization bridges
have been formally established.
-/

open scoped BigOperators
open MeasureTheory

namespace Mazya43Analytic

noncomputable section

def pPlus : ℝ := 18 + 12 * Real.sqrt 2
def pMinus : ℝ := 18 - 12 * Real.sqrt 2
def beta (p : ℝ) : ℝ := 1 - 2 / p

theorem sqrt_two_sq : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)

theorem pPlus_gt_one : 1 < pPlus := by
  unfold pPlus
  nlinarith [Real.sqrt_nonneg (2 : ℝ)]

theorem pMinus_gt_one : 1 < pMinus := by
  have h : Real.sqrt (2 : ℝ) < 17/12 := by
    nlinarith [sqrt_two_sq, Real.sqrt_nonneg (2 : ℝ)]
  unfold pMinus
  linarith

theorem inv_pPlus : 1 / pPlus = 1/2 - Real.sqrt 2/3 := by
  have hp : pPlus ≠ 0 := ne_of_gt (lt_trans zero_lt_one pPlus_gt_one)
  apply (div_eq_iff hp).2
  unfold pPlus
  nlinarith [sqrt_two_sq]

theorem inv_pMinus : 1 / pMinus = 1/2 + Real.sqrt 2/3 := by
  have hp : pMinus ≠ 0 := ne_of_gt (lt_trans zero_lt_one pMinus_gt_one)
  apply (div_eq_iff hp).2
  unfold pMinus
  nlinarith [sqrt_two_sq]

theorem endpoint_plus : beta pPlus ^ 2 = 8/9 := by
  have h : 2 / pPlus = 2 * (1 / pPlus) := by ring
  unfold beta
  rw [h, inv_pPlus]
  nlinarith [sqrt_two_sq]

theorem endpoint_minus : beta pMinus ^ 2 = 8/9 := by
  have h : 2 / pMinus = 2 * (1 / pMinus) := by ring
  unfold beta
  rw [h, inv_pMinus]
  nlinarith [sqrt_two_sq]

/-- The planar necessary condition at ν=0 is saturated, for both exponents. -/
theorem planar_endpoint_plus :
    (1/2 - 1/pPlus)^2 = (2*((0:ℝ)-1)*(2*0-1))/(3-4*0)^2 := by
  rw [inv_pPlus]
  norm_num
  nlinarith [sqrt_two_sq]

theorem planar_endpoint_minus :
    (1/2 - 1/pMinus)^2 = (2*((0:ℝ)-1)*(2*0-1))/(3-4*0)^2 := by
  rw [inv_pMinus]
  norm_num
  nlinarith [sqrt_two_sq]

-- The actual real-valued periodic field of equation (16).
abbrev Point := Fin 3 → ℝ
def v₁ (x : Point) : ℝ :=
  (4/3 - Real.cos (x 0)) * (11/10 + Real.sin (x 1)) * (11/10 - Real.sin (x 2))
def v₂ (x : Point) : ℝ :=
  (11/25) * Real.sin (x 0) * Real.cos (x 1) * (123/100 - Real.sin (x 2))
def v₃ (x : Point) : ℝ :=
  -(11/25) * Real.sin (x 0) * (123/100 + Real.sin (x 1)) * Real.cos (x 2)
def v (x : Point) : Point := ![v₁ x, v₂ x, v₃ x]

def dot (u w : Point) : ℝ := ∑ i, u i * w i
def normSq (u : Point) : ℝ := ∑ i, (u i)^2
def radius (u : Point) : ℝ := Real.sqrt (normSq u)

theorem v₁_lower (x : Point) : 1/300 ≤ v₁ x := by
  have h1 : (1/3 : ℝ) ≤ 4/3 - Real.cos (x 0) := by linarith [Real.cos_le_one (x 0)]
  have h2 : (1/10 : ℝ) ≤ 11/10 + Real.sin (x 1) := by linarith [Real.neg_one_le_sin (x 1)]
  have h3 : (1/10 : ℝ) ≤ 11/10 - Real.sin (x 2) := by linarith [Real.sin_le_one (x 2)]
  have h12 := mul_le_mul h1 h2 (by norm_num) (by linarith)
  have h123 := mul_le_mul h12 h3 (by norm_num) (by positivity)
  unfold v₁
  norm_num at h123
  exact h123

theorem normSq_nonneg (u : Point) : 0 ≤ normSq u := by
  unfold normSq
  exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem radius_sq (u : Point) : radius u ^ 2 = normSq u := by
  exact Real.sq_sqrt (normSq_nonneg u)

theorem v_normSq_lower (x : Point) : (1/300 : ℝ)^2 ≤ normSq (v x) := by
  have h := v₁_lower x
  have h' : (1/300 : ℝ)^2 ≤ (v₁ x)^2 := by nlinarith [sq_nonneg (v₁ x - 1/300)]
  simp [normSq, v, Fin.sum_univ_three]
  nlinarith [sq_nonneg (v₂ x), sq_nonneg (v₃ x)]

theorem v_radius_lower (x : Point) : 1/300 ≤ radius (v x) := by
  have h := radius_sq (v x)
  have h' := v_normSq_lower x
  have hn : 0 ≤ radius (v x) := Real.sqrt_nonneg _
  nlinarith

theorem v_radius_pos (x : Point) : 0 < radius (v x) := by
  linarith [v_radius_lower x]

theorem v_nonzero (x : Point) : v x ≠ 0 := by
  intro hz
  have h := congrFun hz 0
  have hp := v₁_lower x
  change v₁ x = 0 at h
  linarith

/-- Scalar completed-square identity, for both r² and r⁴ denominators. -/
theorem dual_square (r n g : ℝ) (hr : r ≠ 0) :
    n^2/r^2 - (2*n*g-r^2*g^2) = (n/r-r*g)^2 := by
  field_simp
  <;> ring

theorem dual_scalar_bound (r n g : ℝ) (hr : r ≠ 0) :
    2*n*g - r^2*g^2 ≤ n^2/r^2 := by
  have h := dual_square r n g hr
  nlinarith [sq_nonneg (n/r-r*g)]

theorem dual_quartic_bound (r m h : ℝ) (hr : r ≠ 0) :
    2*m*h - r^4*h^2 ≤ m^2/r^4 := by
  have h' := dual_scalar_bound (r^2) m h (pow_ne_zero 2 hr)
  convert h' using 1 <;> ring

/-- Pointwise defect and dual densities exactly in the form of (20), (22). -/
def defect (r : ℝ) (n : Point) (m : ℝ) : ℝ :=
  (∑ j, (n j)^2/r^2) + m^2/r^4
def dualDensity (r : ℝ) (n : Point) (m : ℝ) (g : Point) (h : ℝ) : ℝ :=
  (∑ j, (2*n j*g j-r^2*(g j)^2)) + (2*m*h-r^4*h^2)

theorem dual_pointwise (r : ℝ) (n : Point) (m : ℝ) (g : Point) (h : ℝ)
    (hr : r ≠ 0) :
    dualDensity r n m g h ≤ defect r n m := by
  apply add_le_add
  · exact Finset.sum_le_sum (fun j _ => dual_scalar_bound r (n j) (g j) hr)
  · exact dual_quartic_bound r m h hr

/-- Measure-theoretic version of Lemma 4.1 (arbitrary measure).
The integrability conditions are explicit and not baked into definitions. -/
theorem dual_integral {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (r m h : X → ℝ) (n g : X → Point)
    (hr : ∀ x, r x ≠ 0)
    (hiD : Integrable (fun x => defect (r x) (n x) (m x)) μ)
    (hiL : Integrable (fun x => dualDensity (r x) (n x) (m x) (g x) (h x)) μ) :
    (∫ x, dualDensity (r x) (n x) (m x) (g x) (h x) ∂μ)
      ≤ ∫ x, defect (r x) (n x) (m x) ∂μ := by
  exact integral_mono hiL hiD (fun x => dual_pointwise (r x) (n x) (m x) (g x) (h x) (hr x))

-- Algebraic cancellation in each differentiated component in Lemma 2.1.
theorem scalar_transform (a b s : ℝ) (hs : s ≠ 0) :
    (a/s-b/s)*(s*a+s*b) = a^2-b^2 := by
  field_simp
  <;> ring

/-- Product identity for a derivative column, with w=v, dv=∂j v,
    slope=∂j |v|, a=|v|^{-β}, b=|v|^β.
    The chain/product-rule formulas are separate analytic obligations. -/
theorem transform_column (w dv : Point) (r slope β a b : ℝ)
    (hr : r ≠ 0) (hw : normSq w = r^2) (hab : a*b=1) :
    dot (fun i => a*(dv i - β*slope*w i/r))
        (fun i => b*(dv i + β*slope*w i/r))
      = normSq dv - β^2*slope^2 := by
  unfold dot normSq at *
  simp only [Fin.sum_univ_three] at *
  calc
    _ = (a*b)*
        ((dv 0)^2+(dv 1)^2+(dv 2)^2 -
          β^2*slope^2*((w 0)^2+(w 1)^2+(w 2)^2)/r^2) := by
        field_simp <;> ring
    _ = _ := by rw [hab, hw]; field_simp <;> ring

/-- Product cancellation for the divergence (equation (10)). -/
theorem transform_divergence (divv ψ β a b : ℝ) (hab : a*b=1) :
    (a*(divv-β*ψ))*(b*(divv+β*ψ)) = divv^2-β^2*ψ^2 := by
  calc
    _ = (a*b)*(divv^2-β^2*ψ^2) := by ring
    _ = _ := by rw [hab, one_mul]

/-- Abstract density, with gradient columns, divergence, norm gradient and Ψ. -/
def density (c : ℝ) (grad : Fin 3 → Point) (dv : ℝ) (dr : Point) (ψ : ℝ) : ℝ :=
  (∑ j, normSq (grad j)) + dv^2 - c*(normSq dr + ψ^2)

/-- Exact expansion of the cutoff density, eq. (29).
All symbols denote the actual local quantities in the differential product
rules; this lemma proves the finite algebraic expansion, not those rules. -/
theorem cutoff_expansion (c χ r dv ψ : ℝ) (grad : Fin 3 → Point) (v dr q : Point) :
    density c (fun j i => χ*grad j i + v i*q j)
      (χ*dv + dot v q) (fun j => χ*dr j+r*q j) (χ*ψ+dot v q)
      =
    χ^2*density c grad dv dr ψ +
    (2*χ*(∑ j, q j*dot (grad j) v)
      + normSq v*normSq q
      + 2*χ*dv*dot v q + (dot v q)^2
      - c*(2*χ*r*dot dr q+r^2*normSq q+
             2*χ*ψ*dot v q+(dot v q)^2)) := by
  simp [density, dot, normSq, Fin.sum_univ_three]
  ring

/-- Uniform scalar bound for a quadratic boundary error, as in (35).
Uses Archimedean choice of an actual integer, not an asymptotic axiom. -/
theorem cubic_dominates_quadratic (a b₀ b₁ b₂ : ℝ)
    (ha : 0 < a) (hb₀ : 0 ≤ b₀) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) :
    ∃ N : ℕ, 1 ≤ N ∧
      -a*(N:ℝ)^3 + b₂*(N:ℝ)^2 + b₁*(N:ℝ) + b₀ < 0 := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max 1 ((b₀+b₁+b₂)/a))
  have h1 : (1:ℝ) < N := lt_of_le_of_lt (le_max_left _ _) hN
  have hr : 0 ≤ (N:ℝ) := by positivity
  have hN2 : (N:ℝ) ≤ (N:ℝ)^2 := by nlinarith
  have hN3 : (1:ℝ) ≤ (N:ℝ)^2 := by nlinarith
  have hA : b₀+b₁+b₂ < a*(N:ℝ) := by
    have h := lt_of_le_of_lt (le_max_right 1 ((b₀+b₁+b₂)/a)) hN
    have h' := (div_lt_iff₀ ha).1 h
    linarith
  have hmul := mul_lt_mul_of_pos_right hA (show 0 < (N:ℝ)^2 by positivity)
  have h0 := mul_le_mul_of_nonneg_left hN3 hb₀
  have h1' := mul_le_mul_of_nonneg_left hN2 hb₁
  refine ⟨N, ?_, ?_⟩
  · exact_mod_cast (le_of_lt h1)
  · nlinarith

/-- Final numeric stage of the localization estimate, with exactly the
boundary polynomial from the published proof (eq. 31). -/
theorem localization_numeric (μ C : ℝ) (hμ : μ < 0) (hC : 0 ≤ C) :
    ∃ N : ℕ, 1 ≤ N ∧
      (N:ℝ)^3*(2*Real.pi)^3*μ +
        C*(24*Real.pi^2*(N:ℝ)^2 + 24*Real.pi*(N:ℝ) + 8) < 0 := by
  have hpi := Real.pi_pos
  have ha : 0 < -((2*Real.pi)^3*μ) := by
    have h := mul_neg_of_pos_of_neg (show 0 < (2*Real.pi)^3 by positivity) hμ
    linarith
  obtain ⟨N, hN, h⟩ := cubic_dominates_quadratic
    (-((2*Real.pi)^3*μ)) (C*8) (C*(24*Real.pi)) (C*(24*Real.pi^2))
    ha (by positivity) (by positivity) (by positivity)
  refine ⟨N, hN, ?_⟩
  nlinarith

/-- Actual first derivatives of the field, on coordinate slices. -/
def partialV (x : Point) (j i : Fin 3) : ℝ :=
    deriv (fun t => v (Function.update x j t) i) (x j)

def explicitPartialV (x : Point) (j : Fin 3) : Point :=
  ![![Real.sin (x 0)*(11/10+Real.sin (x 1))*(11/10-Real.sin (x 2)),
       (11/25)*Real.cos (x 0)*Real.cos (x 1)*(123/100-Real.sin (x 2)),
       -(11/25)*Real.cos (x 0)*(123/100+Real.sin (x 1))*Real.cos (x 2)],
    ![(4/3-Real.cos (x 0))*Real.cos (x 1)*(11/10-Real.sin (x 2)),
       -(11/25)*Real.sin (x 0)*Real.sin (x 1)*(123/100-Real.sin (x 2)),
       -(11/25)*Real.sin (x 0)*Real.cos (x 1)*Real.cos (x 2)],
    ![-(4/3-Real.cos (x 0))*(11/10+Real.sin (x 1))*Real.cos (x 2),
       -(11/25)*Real.sin (x 0)*Real.cos (x 1)*Real.cos (x 2),
       (11/25)*Real.sin (x 0)*(123/100+Real.sin (x 1))*Real.sin (x 2)]] j

theorem partialV_eq (x : Point) (j i : Fin 3) :
    partialV x j i = explicitPartialV x j i := by
  fin_cases j <;> fin_cases i <;>
    simp [partialV, explicitPartialV, v, v₁, v₂, v₃,
          Function.update, deriv_mul, deriv_sub, deriv_add, deriv_const_mul,
          deriv_mul_const] <;> ring

/-- The real-power chain and product rules for transformed scalar components,
on a one-dimensional spatial slice at a nonzero point. -/
theorem transform_component_deriv (r f : ℝ → ℝ) (x rd fd γ : ℝ)
    (hr : HasDerivAt r rd x) (hf : HasDerivAt f fd x) (hpos : 0 < r x) :
    HasDerivAt (fun y => (r y)^γ * f y)
      ((r x)^γ * (fd + γ*rd*f x/r x)) x := by
  have h := (hr.rpow_const (p := γ) (Or.inl (ne_of_gt hpos))).mul hf
  convert h using 1
  rw [Real.rpow_sub hpos, Real.rpow_one]
  ring

theorem transform_powers (r β : ℝ) (hr : 0 < r) :
    r ^ (-β) * r ^ β = 1 := by
  rw [← Real.rpow_add hr]
  simp

/-- Certified strict sign over the reals, once the actual integrated dual
bound is proved to equal the published rational certificate. -/
theorem real_defect_negative (D : ℝ)
    (hD : (364124663688583479446684197/48318382080000000000000000 : ℝ) ≤ D) :
    (83564077/12500000 : ℝ) - (8/9)*D < 0 := by
  linarith

theorem real_endpoint_plus_negative (D : ℝ)
    (hD : (364124663688583479446684197/48318382080000000000000000 : ℝ) ≤ D) :
    (83564077/12500000 : ℝ) - (beta pPlus)^2*D < 0 := by
  rw [endpoint_plus]
  exact real_defect_negative D hD

theorem real_endpoint_minus_negative (D : ℝ)
    (hD : (364124663688583479446684197/48318382080000000000000000 : ℝ) ≤ D) :
    (83564077/12500000 : ℝ) - (beta pMinus)^2*D < 0 := by
  rw [endpoint_minus]
  exact real_defect_negative D hD

end

#print axioms pPlus_gt_one
#print axioms pMinus_gt_one
#print axioms inv_pPlus
#print axioms inv_pMinus
#print axioms endpoint_plus
#print axioms endpoint_minus
#print axioms planar_endpoint_plus
#print axioms planar_endpoint_minus
#print axioms v₁_lower
#print axioms v_normSq_lower
#print axioms v_radius_lower
#print axioms v_nonzero
#print axioms dual_square
#print axioms dual_scalar_bound
#print axioms dual_quartic_bound
#print axioms dual_pointwise
#print axioms dual_integral
#print axioms transform_column
#print axioms transform_divergence
#print axioms cutoff_expansion
#print axioms cubic_dominates_quadratic
#print axioms localization_numeric
#print axioms partialV_eq
#print axioms transform_component_deriv
#print axioms transform_powers
#print axioms real_defect_negative
#print axioms real_endpoint_plus_negative
#print axioms real_endpoint_minus_negative
end Mazya43Analytic
