import Std

/-! Exact finite Fourier verification companion to Rafik Zeraoulia's
Maz'ya Problem 43 counterexample. No formal claims about the analytic
localization argument are made here. -/
namespace Mazya43

def E : Rat := 83564077 / 12500000
def L : Rat := 364124663688583479446684197 / 48318382080000000000000000
def gap : Rat := 733373630214865046684197 / 48318382080000000000000000
def defectUpper : Rat := -733373630214865046684197 / 54358179840000000000000000

theorem energy_sum : E = (72439343 / 12500000 : Rat) + 5562367 / 6250000 := by decide +kernel
theorem threshold_exact : (9 / 8 : Rat) * E = 752076693 / 100000000 := by decide +kernel
theorem gap_exact : L - (9 / 8 : Rat) * E = gap := by decide +kernel
theorem gap_positive : 0 < gap := by decide +kernel
theorem certificate_strict : (9 / 8 : Rat) * E < L := by decide +kernel
theorem defect_exact : E - (8 / 9 : Rat) * L = defectUpper := by decide +kernel
theorem defect_negative : defectUpper < 0 := by decide +kernel

/-- Integer form of the final implication on a common positive denominator.
The analytic bound D >= L must be proved separately. -/
theorem scaled_defect_negative (e l d : Int)
    (h : l ≤ d) (strict : 9 * e < 8 * l) : 9 * e - 8 * d < 0 := by omega

/-- Conditional rational bridge from the analytic lower bound to negativity. -/
theorem conditional_defect (D : Rat) (h : L ≤ D) :
    E - (8 / 9 : Rat) * D < 0 := by
  have hl : E < (8 / 9 : Rat) * L := by decide +kernel
  have hmul := Rat.mul_le_mul_of_nonneg_left h (show (0 : Rat) ≤ 8 / 9 by decide +kernel)
  apply Rat.sub_lt_iff.mpr
  rw [Rat.zero_add]
  apply Rat.not_le.mp
  intro hh
  exact (Rat.not_le.mpr hl) (Rat.le_trans hmul hh)

#print axioms conditional_defect
#print axioms energy_sum
#print axioms threshold_exact
#print axioms gap_exact
#print axioms gap_positive
#print axioms certificate_strict
#print axioms defect_exact
#print axioms defect_negative
#print axioms scaled_defect_negative

abbrev Freq := Int × Int × Int
abbrev Gaussian := Int × Int
abbrev Poly := Std.HashMap Freq Gaussian
def zero : Gaussian := (0, 0)
def gadd (a b : Gaussian) : Gaussian := (a.1 + b.1, a.2 + b.2)
def gmul (a b : Gaussian) : Gaussian :=
  (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)
def gscale (a : Gaussian) (s : Int) : Gaussian := (s * a.1, s * a.2)
def fadd (a b : Freq) : Freq := (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)
def fneg (a : Freq) : Freq := (-a.1, -a.2.1, -a.2.2)
def faxis (a : Freq) (j : Nat) : Int :=
  if j == 0 then a.1 else if j == 1 then a.2.1 else a.2.2

def pput (p : Poly) (k : Freq) (v : Gaussian) : Poly :=
  let x := gadd (p.getD k zero) v
  if x == zero then p.erase k else p.insert k x

def padd (a b : Poly) : Poly := Id.run do
  let mut p := a
  for (k,v) in b.toList do
    p := pput p k v
  return p

def pscale (a : Poly) (s : Int) : Poly := Id.run do
  let mut p : Poly := {}
  for (k,v) in a.toList do
    p := pput p k (gscale v s)
  return p

def pmul (a b : Poly) : Poly := Id.run do
  let mut p : Poly := {}
  let bs := b.toList
  for (ka,va) in a.toList do
    for (kb,vb) in bs do
      p := pput p (fadd ka kb) (gmul va vb)
  return p

def pder (a : Poly) (j : Nat) : Poly := Id.run do
  let mut p : Poly := {}
  for (k,v) in a.toList do
    let f := faxis k j
    p := pput p k (-f * v.2, f * v.1)
  return p

def const (n : Int) : Poly := ({} : Poly).insert (0,0,0) (n,0)
def axis (j : Nat) (s : Int) : Freq :=
  if j == 0 then (s,0,0) else if j == 1 then (0,s,0) else (0,0,s)
-- Numerators of 2 cos and 2 sin.
def cos2 (j : Nat) : Poly :=
  (({} : Poly).insert (axis j 1) (1,0)).insert (axis j (-1)) (1,0)
def sin2 (j : Nat) : Poly :=
  (({} : Poly).insert (axis j 1) (0,-1)).insert (axis j (-1)) (0,1)

def q : Int := 30000
-- All three field components share denominator q.
def field : Array Poly := #[
  pscale (pmul (pmul (padd (const 8) (pscale (cos2 0) (-3)))
    (padd (const 11) (pscale (sin2 1) 5)))
    (padd (const 11) (pscale (sin2 2) (-5)))) 50,
  pscale (pmul (pmul (sin2 0) (cos2 1))
    (padd (const 123) (pscale (sin2 2) (-50)))) 33,
  pscale (pmul (pmul (sin2 0) (padd (const 123) (pscale (sin2 1) 50)))
    (cos2 2)) (-33)]

def buildPolys : Poly × Array Poly × Poly × Poly × Poly × Poly := Id.run do
  let derivatives := field.map (fun v => #[pder v 0, pder v 1, pder v 2])
  let mut r2 : Poly := {}
  let mut n : Array Poly := #[{}, {}, {}]
  let mut grad : Poly := {}
  let mut div : Poly := {}
  for i in [:3] do
    let v := field[i]!
    r2 := padd r2 (pmul v v)
    div := padd div derivatives[i]![i]!
    for j in [:3] do
      let d := derivatives[i]![j]!
      n := n.set! j (padd n[j]! (pmul v d))
      grad := padd grad (pmul d d)
  let mut m : Poly := {}
  for i in [:3] do
    m := padd m (pmul field[i]! n[i]!)
  return (r2, n, m, pmul r2 r2, grad, pmul div div)

def side : Nat := 45
def volume : Nat := 45 * 45 * 45
def denom : Int := 65536
def atIndex (x y z : Nat) : Nat := (x * side + y) * side + z
abbrev Dense := Array Gaussian

def rawCoeff (a : Dense) (k : Freq) : Gaussian :=
  let x := k.1 + 22
  let y := k.2.1 + 22
  let z := k.2.2 + 22
  if x < 0 || y < 0 || z < 0 || x > 44 || y > 44 || z > 44 then zero
  else a[atIndex x.toNat y.toNat z.toNat]!

-- At frequency k, sum a_j a_(k-j), using exact arbitrary-size Int.
def rawSquare (a : Dense) (k : Freq) : Gaussian := Id.run do
  let tx := k.1 + 44
  let ty := k.2.1 + 44
  let tz := k.2.2 + 44
  if tx < 0 || ty < 0 || tz < 0 || tx > 88 || ty > 88 || tz > 88 then
    return zero
  let x := tx.toNat
  let y := ty.toNat
  let z := tz.toNat
  let mut r : Int := 0
  let mut im : Int := 0
  for i in [x-44:min 44 x + 1] do
    for j in [y-44:min 44 y + 1] do
      for h in [z-44:min 44 z + 1] do
        let u := a[atIndex i j h]!
        if u != zero then
          let v := a[atIndex (x-i) (y-j) (z-h)]!
          r := r + u.1*v.1 - u.2*v.2
          im := im + u.1*v.2 + u.2*v.1
  return (r,im)

def weighted (p : Poly) (a : Dense) (square : Bool) : Gaussian := Id.run do
  let mut s := zero
  for (k,v) in p.toList do
    let w := if square then rawSquare a (fneg k) else rawCoeff a (fneg k)
    s := gadd s (gmul v w)
  return s

def require (p : Bool) (msg : String) : IO Unit :=
  if p then pure () else throw (IO.userError msg)

def readCertificate (path : String) : IO (Array Dense) := do
  let data ← IO.FS.readFile path
  let mut arrays : Array Dense := #[#[], #[], #[], #[]]
  for line in data.splitOn "\n" do
    let line := line.trimAscii.toString
    if !line.isEmpty then
      let vals := (line.splitOn " ").toArray
      require (vals.size == 8) "expected 8 integer coefficients per row"
      let mut v : Array Int := #[]
      for t in vals do
        match t.toInt? with
        | some n => v := v.push n
        | none => throw (IO.userError "invalid integer coefficient")
      for i in [:4] do
        arrays := arrays.set! i (arrays[i]!.push (v[2*i]!,v[2*i+1]!))
  for a in arrays do
    require (a.size == volume) "wrong array length"
    for i in [:volume] do
      let v := a[i]!
      let w := a[volume-1-i]!
      require (v.1 == w.1 && v.2 == -w.2) "conjugate symmetry fails"
  return arrays

def asRat (n d : Int) : Rat := (n : Rat) / (d : Rat)

def verify (path : String) : IO Unit := do
  let a ← readCertificate path
  let (r2,n,m,r4,grad,div) := buildPolys
  let gr := grad.getD (0,0,0) zero
  let di := div.getD (0,0,0) zero
  require (gr.2 == 0 && di.2 == 0) "energy imaginary part nonzero"
  let gradE := asRat gr.1 (q*q)
  let divE := asRat di.1 (q*q)
  let energy := gradE + divE
  require (gradE == (72439343 / 12500000 : Rat)) "gradient energy mismatch"
  require (divE == (5562367 / 6250000 : Rat)) "divergence energy mismatch"
  require (energy == E) "energy mismatch"
  IO.println s!"Exact gradient energy = {gradE}"
  IO.println s!"Exact divergence energy = {divE}"
  IO.println s!"Exact Lame energy E = {energy}"
  let mut lg := zero
  let mut qg := zero
  for i in [:3] do
    lg := gadd lg (weighted n[i]! a[i]! false)
    qg := gadd qg (weighted r2 a[i]! true)
  let lh := weighted m a[3]! false
  let qh := weighted r4 a[3]! true
  let c1 := q*q*denom
  let c2 := c1*denom
  let c3 := c1*q
  let c4 := c3*q*denom
  -- Convert all four summands to the common integer denominator c4.
  let numerator := gadd (gadd (gscale lg (2*q*q*denom)) (gscale qg (-q*q)))
    (gadd (gscale lh (2*q*denom)) (gscale qh (-1)))
  -- Check the imaginary part and exact rational value independently.
  require (c4 == q*q*q*q*denom*denom && c2 == q*q*denom*denom) "scaling mismatch"
  require (numerator.2 == 0) "lower bound imaginary part nonzero"
  let lower := asRat numerator.1 c4
  require (lower == L) "lower bound mismatch"
  let actualGap := lower - (9 / 8 : Rat) * energy
  require (actualGap == gap && actualGap > 0) "positive gap mismatch"
  IO.println s!"Exact certificate lower bound L = {lower}"
  IO.println s!"Exact positive gap L - 9E/8 = {actualGap}"
  IO.println s!"Certified upper bound E - (8/9)L = {energy - (8 / 9 : Rat)*lower}"
  IO.println "PASS: Lean executable recomputed exact Fourier energies and certificate bound."

end Mazya43

def main (args : List String) : IO Unit := do
  match args with
  | [path] => Mazya43.verify path
  | _ => throw (IO.userError "Usage: lake exe verify certificate.txt")
