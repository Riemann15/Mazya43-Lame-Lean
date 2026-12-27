import Mazya43Analytic
import FourierBridge

set_option maxHeartbeats 1000000
open MeasureTheory
open scoped BigOperators
namespace Mazya43Energy
open Mazya43Fourier
noncomputable section

abbrev Coeff := ℝ × ℝ × ℝ
def trig (c : Coeff) (x : ℝ) := c.1 + c.2.1 * Real.sin x + c.2.2 * Real.cos x
def pairMean (c d : Coeff) : ℝ := c.1*d.1 + (c.2.1*d.2.1+c.2.2*d.2.2)/2

theorem trig_integral (c d : Coeff) :
    (∫ x, trig c x * trig d x ∂boxμ) = period * pairMean c d := by
  unfold boxμ
  rw [← intervalIntegral.integral_of_le (by unfold period; positivity)]
  have h (x : ℝ) : trig c x * trig d x =
    c.1*d.1 + (c.1*d.2.1+c.2.1*d.1)*Real.sin x +
    (c.1*d.2.2+c.2.2*d.1)*Real.cos x +
    (c.2.1*d.2.1)*(Real.sin x)^2 +
    (c.2.2*d.2.2)*(Real.cos x)^2 +
    (c.2.1*d.2.2+c.2.2*d.2.1)*(Real.sin x*Real.cos x) := by
    unfold trig
    ring
  simp_rw [h]
  repeat rw [intervalIntegral.integral_add
    ((by fun_prop : Continuous _).intervalIntegrable _ _)
    ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  simp only [intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    integral_sin, integral_cos, integral_sin_sq, integral_cos_sq, integral_sin_mul_cos₁]
  unfold period pairMean
  simp [Real.sin_two_pi, Real.cos_two_pi]
  ring

abbrev Sep := Coeff × Coeff × Coeff
def sep (c : Sep) (x : Point) := trig c.1 x.1 * (trig c.2.1 x.2.1 * trig c.2.2 x.2.2)
def sepMean (c d : Sep) := pairMean c.1 d.1 * pairMean c.2.1 d.2.1 * pairMean c.2.2 d.2.2

theorem sep_integral (c d : Sep) :
    (∫ x, sep c x * sep d x ∂boxμ3) = period^3 * sepMean c d := by
  have h (x : Point) :
      sep c x * sep d x =
      (trig c.1 x.1 * trig d.1 x.1) *
      ((trig c.2.1 x.2.1 * trig d.2.1 x.2.1) * (trig c.2.2 x.2.2 * trig d.2.2 x.2.2)) := by
    unfold sep
    ring
  simp_rw [h]
  unfold boxμ3
  rw [integral_prod_mul (fun x => trig c.1 x * trig d.1 x)
      (fun yz : ℝ × ℝ => (trig c.2.1 yz.1 * trig d.2.1 yz.1) * (trig c.2.2 yz.2 * trig d.2.2 yz.2))]
  rw [integral_prod_mul (fun x => trig c.2.1 x * trig d.2.1 x)
    (fun x => trig c.2.2 x * trig d.2.2 x), trig_integral, trig_integral, trig_integral]
  unfold sepMean
  ring

-- Rows are coordinate derivatives; columns are vector components.
def derivCoeff (j i : Fin 3) : Sep :=
  ![![((0,1,0),(11/10,1,0),(11/10,-1,0)),
       ((0,0,11/25),(0,0,1),(123/100,-1,0)),
       ((0,0,-11/25),(123/100,1,0),(0,0,1))],
    ![((4/3,0,-1),(0,0,1),(11/10,-1,0)),
       ((0,-11/25,0),(0,1,0),(123/100,-1,0)),
       ((0,-11/25,0),(0,0,1),(0,0,1))],
    ![((4/3,0,-1),(11/10,1,0),(0,0,-1)),
       ((0,-11/25,0),(0,0,1),(0,0,1)),
       ((0,11/25,0),(123/100,1,0),(0,1,0))]] j i

theorem derivative_sep (x : Point) (j i : Fin 3) :
    Mazya43Analytic.partialV ![x.1,x.2.1,x.2.2] j i = sep (derivCoeff j i) x := by
  rw [Mazya43Analytic.partialV_eq]
  fin_cases j <;> fin_cases i <;>
    simp [Mazya43Analytic.explicitPartialV, derivCoeff, sep, trig] <;> ring

theorem continuous_box_integrable (f : Point → ℝ) (hc : Continuous f) :
    Integrable f boxμ3 := by
  unfold boxμ3 boxμ
  rw [Measure.prod_restrict, Measure.prod_restrict]
  have hk : IsCompact (Set.Icc (0:ℝ) period ×ˢ
      (Set.Icc (0:ℝ) period ×ˢ Set.Icc (0:ℝ) period)) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  exact (hc.continuousOn.integrableOn_compact hk).mono_set
    (Set.prod_mono Set.Ioc_subset_Icc_self
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self))

theorem sep_integrable (c d : Sep) : Integrable (fun x => sep c x * sep d x) boxμ3 := by
  apply continuous_box_integrable
  unfold sep trig
  fun_prop

theorem gradient_integral :
    (∫ x : Point, ∑ j : Fin 3, ∑ i : Fin 3,
      (Mazya43Analytic.partialV ![x.1,x.2.1,x.2.2] j i)^2 ∂boxμ3) =
    period^3 * (72439343/12500000 : ℝ) := by
  simp_rw [derivative_sep, pow_two]
  rw [integral_finsetSum]
  · simp_rw [integral_finsetSum _ (fun i _ => sep_integrable _ _), sep_integral]
    simp [Fin.sum_univ_three, sepMean, pairMean, derivCoeff]
    ring
  · intro j _
    exact integrable_finsetSum _ (fun i _ => sep_integrable _ _)

theorem divergence_integral :
    (∫ x : Point, (∑ i : Fin 3, Mazya43Analytic.partialV ![x.1,x.2.1,x.2.2] i i)^2 ∂boxμ3) =
    period^3 * (5562367/6250000 : ℝ) := by
  simp_rw [derivative_sep, pow_two, Finset.sum_mul_sum]
  rw [integral_finsetSum]
  · simp_rw [integral_finsetSum _ (fun i _ => sep_integrable _ _), sep_integral]
    simp [Fin.sum_univ_three, sepMean, pairMean, derivCoeff]
    ring
  · intro j _
    exact integrable_finsetSum _ (fun i _ => sep_integrable _ _)

-- The two actual energy terms and their sum, not numerical assumptions.
def gradDensity (x : Point) : ℝ :=
  ∑ j : Fin 3, ∑ i : Fin 3, (Mazya43Analytic.partialV ![x.1,x.2.1,x.2.2] j i)^2
def divDensity (x : Point) : ℝ :=
  (∑ i : Fin 3, Mazya43Analytic.partialV ![x.1,x.2.1,x.2.2] i i)^2
def energyDensity (x : Point) := gradDensity x + divDensity x

theorem grad_cont : Continuous gradDensity := by
  unfold gradDensity
  simp_rw [derivative_sep]
  unfold sep trig
  fun_prop

theorem div_cont : Continuous divDensity := by
  unfold divDensity
  simp_rw [derivative_sep]
  unfold sep trig
  fun_prop

theorem exact_energy_integral :
    (∫ x, energyDensity x ∂boxμ3) = period^3 * (83564077/12500000 : ℝ) := by
  unfold energyDensity
  rw [integral_add (continuous_box_integrable _ grad_cont) (continuous_box_integrable _ div_cont)]
  change (∫ x, gradDensity x ∂boxμ3) + (∫ x, divDensity x ∂boxμ3) = _
  unfold gradDensity divDensity
  rw [gradient_integral, divergence_integral]
  ring

theorem exact_energy_mean :
    (∫ x, energyDensity x ∂boxμ3) / period^3 = (83564077/12500000 : ℝ) := by
  rw [exact_energy_integral]
  have hp : period ≠ 0 := by unfold period; positivity
  field_simp

/-- Actual periodic field and certificate densities on the product cube. -/
def field (x : Point) : Mazya43Analytic.Point :=
  Mazya43Analytic.v ![x.1,x.2.1,x.2.2]
def r (x : Point) := Mazya43Analytic.radius (field x)
def n (x : Point) (j : Fin 3) := Mazya43Analytic.dot (field x)
  (fun i => Mazya43Analytic.partialV ![x.1,x.2.1,x.2.2] j i)
def m (x : Point) := Mazya43Analytic.dot (field x) (n x)
def defectDensity (x : Point) := Mazya43Analytic.defect (r x) (n x) (m x)
def lowerDensity (g : Point → Mazya43Analytic.Point) (h : Point → ℝ) (x : Point) :=
  Mazya43Analytic.dualDensity (r x) (n x) (m x) (g x) (h x)

theorem r_pos (x : Point) : 0 < r x := Mazya43Analytic.v_radius_pos _

@[fun_prop] theorem field_cont (i : Fin 3) : Continuous (fun x => field x i) := by
  fin_cases i <;> simp [field, Mazya43Analytic.v, Mazya43Analytic.v₁,
      Mazya43Analytic.v₂, Mazya43Analytic.v₃] <;> fun_prop

@[fun_prop] theorem r_cont : Continuous r := by
  unfold r Mazya43Analytic.radius Mazya43Analytic.normSq
  fun_prop

@[fun_prop] theorem n_cont (j : Fin 3) : Continuous (fun x => n x j) := by
  unfold n Mazya43Analytic.dot
  simp_rw [derivative_sep]
  unfold sep trig
  fun_prop

@[fun_prop] theorem m_cont : Continuous m := by
  unfold m Mazya43Analytic.dot
  fun_prop

theorem defect_cont : Continuous defectDensity := by
  unfold defectDensity Mazya43Analytic.defect
  apply Continuous.add
  · apply continuous_finsetSum (f := fun (j : Fin 3) (x : Point) => n x j ^ 2 / r x ^ 2) Finset.univ
    intro j _
    exact ((n_cont j).pow 2).div₀ (r_cont.pow 2) (fun x => by change r x ^ (2:ℕ) ≠ 0; exact pow_ne_zero 2 (ne_of_gt (r_pos x)))
  · exact (m_cont.pow 2).div₀ (r_cont.pow 4) (fun x => by change r x ^ (4:ℕ) ≠ 0; exact pow_ne_zero 4 (ne_of_gt (r_pos x)))

theorem lower_cont (g : Point → Mazya43Analytic.Point) (h : Point → ℝ)
    (hg : ∀ j, Continuous (fun x => g x j)) (hh : Continuous h) :
    Continuous (lowerDensity g h) := by
  unfold lowerDensity Mazya43Analytic.dualDensity
  fun_prop (disch := first | exact r_cont | exact n_cont _ | exact m_cont | exact hg _ | exact hh)

theorem actual_dual_integral (g : Point → Mazya43Analytic.Point) (h : Point → ℝ)
    (hg : ∀ j, Continuous (fun x => g x j)) (hh : Continuous h) :
    (∫ x, lowerDensity g h x ∂boxμ3) ≤ ∫ x, defectDensity x ∂boxμ3 := by
  exact Mazya43Analytic.dual_integral boxμ3 r m h n g
    (fun x => ne_of_gt (r_pos x))
    (continuous_box_integrable _ defect_cont)
    (continuous_box_integrable _ (lower_cont g h hg hh))

/-- Conditional periodic counterexample. The remaining finite certificate
obligation is explicit: the actual integrated lower density must reach L. -/
theorem periodic_negative (g : Point → Mazya43Analytic.Point) (h : Point → ℝ)
    (hg : ∀ j, Continuous (fun x => g x j)) (hh : Continuous h)
    (hcert : period^3 * (364124663688583479446684197/48318382080000000000000000 : ℝ)
          ≤ ∫ x, lowerDensity g h x ∂boxμ3) :
    (∫ x, energyDensity x ∂boxμ3) - (8/9) * (∫ x, defectDensity x ∂boxμ3) < 0 := by
  have hD := le_trans hcert (actual_dual_integral g h hg hh)
  have hp : 0 < period^3 := by unfold period; positivity
  have hgap : (83564077/12500000 : ℝ) <
      (8/9)*(364124663688583479446684197/48318382080000000000000000 : ℝ) := by norm_num
  have hstrict := mul_lt_mul_of_pos_left hgap hp
  rw [exact_energy_integral]
  linarith

end
#print axioms trig_integral
#print axioms sep_integral
#print axioms derivative_sep
#print axioms sep_integrable
#print axioms gradient_integral
#print axioms divergence_integral
#print axioms exact_energy_integral
#print axioms exact_energy_mean
#print axioms actual_dual_integral
#print axioms periodic_negative
end Mazya43Energy
