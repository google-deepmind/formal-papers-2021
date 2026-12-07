module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Syo Kamata, Tatsuhiro Misumi, Naohisa
   Sueishi, Mithat Ünsal, "Exact-WKB analysis for SUSY and quantum deformed potentials: Quantum
   mechanics with Grassmann fields and Wess-Zumino terms", arXiv:2111.05922 (v4),
   https://arxiv.org/abs/2111.05922, DOI: https://doi.org/10.1103/PhysRevD.107.045019. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_05922.PerturbativeWKB
public import PaperLib.Analysis.ODE.WkbRiccati
public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.Tactic.FinCases
import TauCeti.RingTheory.LaurentSeries.Derivative

/-!
# Perturbative WKB Cycle Residue Derivations from `ODE.wkbOdd` (arXiv:2111.05922v4)

Formal derivation of the perturbative WKB cycle coefficients $\bar{F}_0(E), \dots, \bar{F}_4(E)$
for the quantum-deformed double-well and triple-well (outer and inner) potentials directly from
the formal Laurent series `ODE.wkbOdd` (`PaperLib.Analysis.ODE.WkbRiccati`), proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `dw_wkbOdd_residue_eq_dwFbarPoly`, `dw_wkbOdd_residue_eq_dwFbarPoly_exists`: formal Laurent
  residue of `ODE.wkbOdd` around `x = 1/2 + u` (`W'(u) = u + u^2`) equals `dwFbarPoly m` plus
  `p / 2` at `m = 0`.
* `twOut_wkbOdd_residue_eq_twFbarOutPoly`, `twOut_wkbOdd_residue_eq_twFbarOutPoly_exists`: formal
  Laurent residue around `x = 1 + u` (`W'(u) = u + (3/2) u^2 + (1/2) u^3`) equals
  `twFbarOutPoly m` plus `p / 2` at `m = 0`.
* `twIn_wkbOdd_residue_eq_twFbarInPoly`, `twIn_wkbOdd_residue_eq_twFbarInPoly_exists`: negated
  formal Laurent residue around `x = 0` (`W'(x) = (1/2) x (x^2 - 1)`) equals
  `twFbarInPoly m` minus `p / 2` at `m = 0`.

## Source correspondence

* `SUSYexactWKB.tex` (`arXiv:2111.05922v4`, §V.A, §V.C).

## Formalization Notes

None for the WKB cycle residue formulas $\bar{F}_0(E), \dots, \bar{F}_4(E)$.
-/

public section

namespace Papers.arxiv_2111_05922

open scoped BigOperators Nat

/-! ### Computable Integer-List Reflection Infrastructure (Private) -/

section ComputableReflection

private abbrev ZP1 := List ℤ
private abbrev ZP2 := List ZP1
private abbrev ZP3 := List ZP2

private def zNorm : ZP1 → ZP1
  | [] => []
  | c :: cs =>
    let r := zNorm cs
    if r.isEmpty && c == 0 then [] else c :: r

private def zAdd : ZP1 → ZP1 → ZP1
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: zAdd xs ys

private def zNeg (a : ZP1) : ZP1 := a.map Int.neg

private def zSmul (c : ℤ) (a : ZP1) : ZP1 :=
  if c == 0 then [] else a.map (c * ·)

private def zMul : ZP1 → ZP1 → ZP1
  | [], _ => []
  | c :: cs, b => zAdd (zSmul c b) (0 :: zMul cs b)

private def zMulTrunc (N : ℕ) (a b : ZP1) : ZP1 :=
  let rec go : ZP1 → ZP1
    | [] => []
    | c :: cs => (zAdd (zSmul c b) (0 :: go cs)).take N
  go (a.take N)

private def zPowTrunc (N : ℕ) (a : ZP1) : ℕ → ZP1
  | 0 => [1]
  | n + 1 => zMulTrunc N a (zPowTrunc N a n)

private def zp1Add : ZP2 → ZP2 → ZP2
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => zAdd x y :: zp1Add xs ys

private def zp1Neg (a : ZP2) : ZP2 := a.map zNeg
private def zp1Sub (a b : ZP2) : ZP2 := zp1Add a (zp1Neg b)

private def zp1Smul (c : ZP1) (a : ZP2) : ZP2 :=
  if (zNorm c).isEmpty then [] else a.map (zMul c)

private def zp1SmulZ (c : ℤ) (a : ZP2) : ZP2 :=
  if c == 0 then [] else a.map (zSmul c)

private def zp1Mul : ZP2 → ZP2 → ZP2
  | [], _ => []
  | c :: cs, b => zp1Add (zp1Smul c b) ([] :: zp1Mul cs b)

private def zp1Norm : ZP2 → ZP2
  | [] => []
  | c :: cs =>
    let r := zp1Norm cs
    let cn := zNorm c
    if r.isEmpty && cn.isEmpty then [] else cn :: r

private def zp1IsZero (a : ZP2) : Bool := (zp1Norm a).isEmpty

private def zp2Add : ZP3 → ZP3 → ZP3
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => zp1Add x y :: zp2Add xs ys

private def zp2Sub (a b : ZP3) : ZP3 :=
  zp2Add a (b.map zp1Neg)

private def zp2Smul (c : ZP2) (a : ZP3) : ZP3 :=
  if zp1IsZero c then [] else a.map (zp1Mul c)

private def zp2MulTrunc (N : ℕ) (a b : ZP3) : ZP3 :=
  let rec go : ZP3 → ZP3
    | [] => []
    | c :: cs => (zp2Add (zp2Smul c b) ([] :: go cs)).take N
  go (a.take N)

private def zp2Deriv (a : ZP3) : ZP3 :=
  match a with
  | [] => []
  | _ :: cs =>
    let rec go (k : ℤ) : ZP3 → ZP3
      | [] => []
      | c :: rest => zp1SmulZ k c :: go (k + 1) rest
    go 1 cs

private def zp2SmulZ (c : ℤ) (a : ZP3) : ZP3 :=
  if c == 0 then [] else a.map (zp1SmulZ c)

private def zp3OfZPoly (a : ZP1) : ZP3 :=
  a.map fun c ↦ if c == 0 then [] else [[c]]

private def wkbBranchSumConv (N : ℕ) (prevs : List ZP3) : ℕ → ZP3
  | 0 => zp2MulTrunc N (prevs.getD 0 []) (prevs.getD (prevs.length - 1) [])
  | k + 1 =>
    zp2Add (wkbBranchSumConv N prevs k)
      (zp2MulTrunc N (prevs.getD (k + 1) []) (prevs.getD (prevs.length - 1 - (k + 1)) []))

private def wkbBranchAllZ (N : ℕ) (W'z : ZP1) (σ : ℤ) : ℕ → List ZP3
  | 0 =>
    let wInt := zp3OfZPoly W'z
    let dw := zp2Deriv wInt
    let q1 : ZP3 :=
      zp2Sub (dw.map (List.map (fun z ↦ if (zNorm z).isEmpty then [] else 0 :: z)))
        [[[], [4]]]
    [zp2Sub (zp2SmulZ σ q1) dw]
  | j + 1 =>
    let prevs := wkbBranchAllZ N W'z σ j
    let wInt := zp3OfZPoly W'z
    let dw := zp2Deriv wInt
    let prev := prevs.getD j []
    let dterm := zp2Sub (zp2MulTrunc N (zp2Deriv prev) wInt)
      (zp2SmulZ (2 * j + 1 : ℤ) (zp2MulTrunc N prev dw))
    let next := zp2SmulZ (-σ) (zp2Add (zp2SmulZ 2 dterm) (wkbBranchSumConv N prevs j))
    prevs ++ [next]

private def zInvScaled (gInt : ZP1) (k : ℕ) : ZP1 :=
  let c0 := gInt.getD 0 0
  let target : ℤ := (2 : ℤ) ^ (k + 1)
  let rec go : ℕ → ZP1 → ZP1
    | 0, acc => acc
    | i + 1, acc =>
      let idx := k - (i + 1)
      let num := (if idx == 0 then target else 0) -
        (List.range idx).foldl (fun tot j ↦ tot + gInt.getD (idx - j) 0 * acc.getD j 0) 0
      go i (acc ++ [num / c0])
  go k []

private def wkbOddResAllZ (W'z gz : ZP1) (m : ℕ) : ZP2 :=
  let N := 2 * m + 1
  let q := zInvScaled gz N
  let qPow := zp3OfZPoly (zPowTrunc N q N)
  let p1 := (wkbBranchAllZ N W'z 1 m).getD m []
  let pm1 := (wkbBranchAllZ N W'z (-1) m).getD m []
  (zp2MulTrunc N (zp2Sub p1 pm1) qPow).getD (2 * m) []

private def zPow2 : ℕ → ℤ
  | 0 => 1
  | n + 1 => 2 * zPow2 n

private def scaleM (m : ℕ) : ℕ :=
  if m = 0 then 3 else 3 * m + 3 + (2 * m + 1) ^ 2 - 6

private def dwFbar64 : List ZP2 :=
  [ [[0, 1], [-2]],
    [[-16, 0, 16], [], [-192]],
    [[], [-400, 0, 240], [], [-2240]],
    [[-350, 0, 420, 0, -70], [], [-11760, 0, 5040], [], [-36960]],
    [[], [-31185, 0, 25410, 0, -3465], [], [-360360, 0, 120120], [], [-720720]] ]

private def twFbarOut64 : List ZP2 :=
  [ [[0, 1], [-2]],
    [[-24, 0, 24], [], [-384]],
    [[0, -24, 0, 24], [-960, 0, 576], [], [-7680]],
    [[-900, 0, 1080, 0, -180], [0, -960, 0, 960], [-47040, 0, 20160], [], [-215040]],
    [[0, -3150, 0, 3780, 0, -630], [-136080, 0, 110880, 0, -15120],
      [0, -40320, 0, 40320], [-2419200, 0, 806400], [], [-7096320]] ]

end ComputableReflection

noncomputable section

section ReflectionSoundness

private def zToPoly : ZP1 → Polynomial ℚ
  | [] => 0
  | c :: cs => Polynomial.C (c : ℚ) + Polynomial.X * zToPoly cs

private def zp1ToPoly : ZP2 → Polynomial (Polynomial ℚ)
  | [] => 0
  | c :: cs => Polynomial.C (zToPoly c) + Polynomial.X * zp1ToPoly cs

private def zp2ToPoly {R : Type*} [CommRing R] (f : ZP2 → R) : ZP3 → Polynomial R
  | [] => 0
  | c :: cs => Polynomial.C (f c) + Polynomial.X * zp2ToPoly f cs

private theorem zToPoly_add (a b : ZP1) : zToPoly (zAdd a b) = zToPoly a + zToPoly b := by
  induction a generalizing b with
  | nil => simp [zAdd, zToPoly]
  | cons x xs ih =>
    cases b with
    | nil => simp [zAdd, zToPoly]
    | cons y ys => simp [zAdd, zToPoly, ih]; ring

private theorem zToPoly_neg (a : ZP1) : zToPoly (zNeg a) = -zToPoly a := by
  induction a with
  | nil => simp [zNeg, zToPoly]
  | cons x xs ih =>
    simp only [zNeg, List.map_cons, zToPoly]
    change Polynomial.C ((-x : ℤ) : ℚ) + Polynomial.X * zToPoly (zNeg xs) =
      -(Polynomial.C (x : ℚ) + Polynomial.X * zToPoly xs)
    rw [Int.cast_neg, map_neg, ih]; ring

private theorem zToPoly_smul (c : ℤ) (a : ZP1) : zToPoly (zSmul c a) = (c : ℚ) • zToPoly a := by
  dsimp only [zSmul]
  split_ifs with hc
  · have hc0 : c = 0 := by simpa using hc
    simp [hc0, zToPoly]
  · induction a with
    | nil => simp [zToPoly]
    | cons x xs ih =>
      simp only [List.map_cons, zToPoly, Int.cast_mul] at ih ⊢
      rw [ih, Algebra.smul_def, Polynomial.C_eq_algebraMap, map_mul, smul_add,
        Algebra.smul_def, Algebra.smul_def, Polynomial.C_eq_algebraMap]
      ring

private theorem zToPoly_mul (a b : ZP1) : zToPoly (zMul a b) = zToPoly a * zToPoly b := by
  induction a with
  | nil => simp [zMul, zToPoly]
  | cons x xs ih =>
    simp only [zMul, zToPoly_add, zToPoly_smul, zToPoly, Int.cast_zero, map_zero, zero_add,
      Algebra.smul_def, Polynomial.C_eq_algebraMap, ih]
    ring

private theorem zToPoly_norm (a : ZP1) : zToPoly (zNorm a) = zToPoly a := by
  induction a with
  | nil => rfl
  | cons c cs ih =>
    dsimp only [zNorm]
    split_ifs with h
    · simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at h
      rw [h.1] at ih
      simp [zToPoly, h.2, ← ih]
    · simp [zToPoly, ih]

private theorem zCoeff_eq (a : ZP1) (k : ℕ) : ((a.getD k 0 : ℤ) : ℚ) = (zToPoly a).coeff k := by
  induction a generalizing k with
  | nil => simp [zToPoly]
  | cons x xs ih =>
    cases k with
    | zero => simp [zToPoly]
    | succ k =>
      rw [List.getD_cons_succ, zToPoly, Polynomial.coeff_add, Polynomial.coeff_C_succ,
        Polynomial.coeff_X_mul, zero_add, ih k]

private theorem zp1ToPoly_add (a b : ZP2) :
    zp1ToPoly (zp1Add a b) = zp1ToPoly a + zp1ToPoly b := by
  induction a generalizing b with
  | nil => simp [zp1Add, zp1ToPoly]
  | cons x xs ih =>
    cases b with
    | nil => simp [zp1Add, zp1ToPoly]
    | cons y ys => simp [zp1Add, zp1ToPoly, zToPoly_add, ih]; ring

private theorem zp1ToPoly_neg (a : ZP2) : zp1ToPoly (zp1Neg a) = -zp1ToPoly a := by
  induction a with
  | nil => simp [zp1Neg, zp1ToPoly]
  | cons x xs ih =>
    simp only [zp1Neg, List.map_cons, zp1ToPoly]
    change Polynomial.C (zToPoly (zNeg x)) + Polynomial.X * zp1ToPoly (zp1Neg xs) = _
    rw [zToPoly_neg, ih, map_neg]; ring

private theorem zp1ToPoly_sub (a b : ZP2) :
    zp1ToPoly (zp1Sub a b) = zp1ToPoly a - zp1ToPoly b := by
  rw [zp1Sub, zp1ToPoly_add, zp1ToPoly_neg, sub_eq_add_neg]

private theorem zp1ToPoly_smul (c : ZP1) (a : ZP2) :
    zp1ToPoly (zp1Smul c a) = Polynomial.C (zToPoly c) * zp1ToPoly a := by
  dsimp only [zp1Smul]
  split_ifs with hc
  · simp only [List.isEmpty_iff] at hc
    have hc0 : zToPoly c = 0 := by rw [← zToPoly_norm, hc]; rfl
    simp [zp1ToPoly, hc0]
  · induction a with
    | nil => simp [zp1ToPoly]
    | cons x xs ih =>
      simp only [List.map_cons, zp1ToPoly, zToPoly_mul, map_mul] at ih ⊢
      rw [ih]; ring

private theorem zp1ToPoly_smulZ (c : ℤ) (a : ZP2) :
    zp1ToPoly (zp1SmulZ c a) = (c : ℚ) • zp1ToPoly a := by
  dsimp only [zp1SmulZ]
  split_ifs with hc
  · have hc0 : c = 0 := by simpa using hc
    simp [hc0, zp1ToPoly]
  · induction a with
    | nil => simp [zp1ToPoly]
    | cons x xs ih =>
      simp only [List.map_cons, zp1ToPoly, zToPoly_smul] at ih ⊢
      rw [ih, smul_add, Polynomial.smul_C, mul_smul_comm]

private theorem zp1ToPoly_mul (a b : ZP2) :
    zp1ToPoly (zp1Mul a b) = zp1ToPoly a * zp1ToPoly b := by
  induction a with
  | nil => simp [zp1Mul, zp1ToPoly]
  | cons x xs ih =>
    simp only [zp1Mul, zp1ToPoly_add, zp1ToPoly_smul, zp1ToPoly, zToPoly, map_zero, zero_add, ih]
    ring

private theorem zp1ToPoly_norm (a : ZP2) : zp1ToPoly (zp1Norm a) = zp1ToPoly a := by
  induction a with
  | nil => rfl
  | cons c cs ih =>
    dsimp only [zp1Norm]
    split_ifs with h
    · simp only [Bool.and_eq_true, List.isEmpty_iff] at h
      have hc0 : zToPoly c = 0 := by rw [← zToPoly_norm, h.2]; rfl
      rw [h.1] at ih
      simp [zp1ToPoly, hc0, ← ih]
    · simp [zp1ToPoly, zToPoly_norm, ih]

private theorem zp1IsZero_sound {a : ZP2} (ha : zp1IsZero a = true) : zp1ToPoly a = 0 := by
  simp only [zp1IsZero, List.isEmpty_iff] at ha
  rw [← zp1ToPoly_norm a, ha]; rfl

private theorem zp1ToPoly_eq_of_sub_zero {a b : ZP2} (h : zp1IsZero (zp1Sub a b) = true) :
    zp1ToPoly a = zp1ToPoly b := by
  have hz := zp1IsZero_sound h
  rw [zp1ToPoly_sub, sub_eq_zero] at hz
  exact hz

private theorem zp2ToPoly_add {R : Type*} [CommRing R] {f : ZP2 → R}
    (hf_add : ∀ a b, f (zp1Add a b) = f a + f b) (a b : ZP3) :
    zp2ToPoly f (zp2Add a b) = zp2ToPoly f a + zp2ToPoly f b := by
  induction a generalizing b with
  | nil => simp [zp2Add, zp2ToPoly]
  | cons x xs ih =>
    cases b with
    | nil => simp [zp2Add, zp2ToPoly]
    | cons y ys => simp [zp2Add, zp2ToPoly, hf_add, ih]; ring

private theorem zp2ToPoly_neg {R : Type*} [CommRing R] {f : ZP2 → R}
    (hf_neg : ∀ a, f (zp1Neg a) = -f a) (a : ZP3) :
    zp2ToPoly f (a.map zp1Neg) = -zp2ToPoly f a := by
  induction a with
  | nil => simp [zp2ToPoly]
  | cons x xs ih =>
    simp only [List.map_cons, zp2ToPoly, hf_neg, map_neg, ih]
    ring

private theorem zp2ToPoly_sub {R : Type*} [CommRing R] {f : ZP2 → R}
    (hf_add : ∀ a b, f (zp1Add a b) = f a + f b)
    (hf_neg : ∀ a, f (zp1Neg a) = -f a) (a b : ZP3) :
    zp2ToPoly f (zp2Sub a b) = zp2ToPoly f a - zp2ToPoly f b := by
  rw [zp2Sub, zp2ToPoly_add hf_add, zp2ToPoly_neg hf_neg, sub_eq_add_neg]

private theorem zp2ToPoly_smulZ {R : Type*} [CommRing R] [Algebra ℚ R] {f : ZP2 → R}
    (hf_smulZ : ∀ c : ℤ, ∀ a, f (zp1SmulZ c a) = (c : ℚ) • f a) (c : ℤ) (a : ZP3) :
    zp2ToPoly f (zp2SmulZ c a) = (c : ℚ) • zp2ToPoly f a := by
  dsimp only [zp2SmulZ]
  split_ifs with hc
  · have hc0 : c = 0 := by simpa using hc
    simp [hc0, zp2ToPoly]
  · induction a with
    | nil => simp [zp2ToPoly]
    | cons x xs ih =>
      simp only [List.map_cons, zp2ToPoly, hf_smulZ] at ih ⊢
      rw [ih, smul_add, Polynomial.smul_C, mul_smul_comm]

private theorem zp2ToPoly_smul {R : Type*} [CommRing R] {f : ZP2 → R}
    (hf_isZero : ∀ a, zp1IsZero a = true → f a = 0)
    (hf_mul : ∀ a b, f (zp1Mul a b) = f a * f b) (c : ZP2) (a : ZP3) :
    zp2ToPoly f (zp2Smul c a) = Polynomial.C (f c) * zp2ToPoly f a := by
  dsimp only [zp2Smul]
  split_ifs with hc
  · simp [zp2ToPoly, hf_isZero c hc]
  · induction a with
    | nil => simp [zp2ToPoly]
    | cons x xs ih =>
      simp only [List.map_cons, zp2ToPoly, hf_mul, map_mul] at ih ⊢
      rw [ih]; ring

private theorem zp2ToPoly_deriv {R : Type*} [CommRing R] [Algebra ℚ R] {f : ZP2 → R}
    (hf_smulZ : ∀ c : ℤ, ∀ a, f (zp1SmulZ c a) = (c : ℚ) • f a) (a : ZP3) :
    zp2ToPoly f (zp2Deriv a) = Polynomial.derivative (zp2ToPoly f a) := by
  have hgo : ∀ (k : ℤ) (L : ZP3),
      zp2ToPoly f (zp2Deriv.go k L) =
        ∑ i ∈ Finset.range L.length,
          Polynomial.C (((k + (i : ℤ) : ℤ) : ℚ) • f (L.getD i [])) * Polynomial.X ^ i := by
    intro k L
    induction L generalizing k with
    | nil => simp [zp2Deriv.go, zp2ToPoly]
    | cons c rest ih =>
      simp only [zp2Deriv.go, zp2ToPoly, hf_smulZ, List.length_cons, Finset.sum_range_succ']
      rw [ih (k + 1)]
      simp only [Nat.cast_zero, add_zero, List.getD_cons_zero, pow_zero, mul_one,
        List.getD_cons_succ, Finset.mul_sum]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show k + 1 + (i : ℤ) = k + ((i + 1 : ℕ) : ℤ) by push_cast; ring, pow_succ']
      ring
  cases a with
  | nil => simp [zp2Deriv, zp2ToPoly]
  | cons c cs =>
    change zp2ToPoly f (zp2Deriv.go 1 cs) =
      Polynomial.derivative (Polynomial.C (f c) + Polynomial.X * zp2ToPoly f cs)
    rw [hgo 1 cs]
    have hsum : zp2ToPoly f cs =
        ∑ i ∈ Finset.range cs.length, Polynomial.C (f (cs.getD i [])) * Polynomial.X ^ i := by
      induction cs with
      | nil => simp [zp2ToPoly]
      | cons y ys ihy =>
        simp only [zp2ToPoly, List.length_cons, Finset.sum_range_succ', List.getD_cons_zero,
          List.getD_cons_succ, pow_zero, mul_one]
        rw [ihy, Finset.mul_sum, add_comm]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [pow_succ']; ring
    rw [Polynomial.derivative_add, Polynomial.derivative_C, zero_add, hsum, Finset.mul_sum,
      map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show Polynomial.X * (Polynomial.C (f (cs.getD i [])) * Polynomial.X ^ i) =
        Polynomial.C (f (cs.getD i [])) * Polynomial.X ^ (i + 1) by ring,
      Polynomial.derivative_C_mul_X_pow]
    rw [show i + 1 - 1 = i by omega]
    simp only [Int.cast_add, Int.cast_one, Int.cast_natCast, Algebra.smul_def,
      Polynomial.C_eq_algebraMap, map_add, map_one, map_natCast, map_mul]
    push_cast
    ring

private theorem zp2Coeff_eq {R : Type*} [CommRing R] {f : ZP2 → R} (hf0 : f [] = 0)
    (a : ZP3) (k : ℕ) : f (a.getD k []) = (zp2ToPoly f a).coeff k := by
  induction a generalizing k with
  | nil => simp [zp2ToPoly, hf0]
  | cons x xs ih =>
    cases k with
    | zero => simp [zp2ToPoly]
    | succ k => simp [zp2ToPoly, ← ih k]

private theorem coeff_zp2MulTrunc {R : Type*} [CommRing R] {f : ZP2 → R} (hf0 : f [] = 0)
    (hf_isZero : ∀ a, zp1IsZero a = true → f a = 0)
    (hf_add : ∀ a b, f (zp1Add a b) = f a + f b)
    (hf_mul : ∀ a b, f (zp1Mul a b) = f a * f b)
    (N : ℕ) (a b : ZP3) {k : ℕ} (hk : k < N) :
    f ((zp2MulTrunc N a b).getD k []) = (zp2ToPoly f a * zp2ToPoly f b).coeff k := by
  have htake : ∀ (L : ZP3) (k : ℕ), k < N → (L.take N).getD k [] = L.getD k [] := fun L k hk ↦ by
    simp [List.getD_eq_getElem?_getD, hk]
  have hrec : ∀ (n : ℕ) (L : ZP3) (k : ℕ), k < N → n ≤ N →
      f ((zp2MulTrunc.go N b (L.take n)).getD k []) =
        ∑ i ∈ Finset.range n, if i ≤ k then f (L.getD i []) * f (b.getD (k - i) []) else 0 := by
    intro n
    induction n with
    | zero => intro L k _ _; simp [zp2MulTrunc.go, hf0]
    | succ n ihn =>
      intro L k hk hn
      cases L with
      | nil => simp [zp2MulTrunc.go, hf0]
      | cons x xs =>
        rw [List.take_succ_cons, zp2MulTrunc.go, htake _ k hk]
        have hadd_getD : ∀ (u v : ZP3) (k : ℕ),
            f ((zp2Add u v).getD k []) = f (u.getD k []) + f (v.getD k []) := by
          intro u
          induction u with
          | nil => intro v k; simp [zp2Add, hf0]
          | cons u0 us ihu =>
            intro v k
            cases v with
            | nil => simp [zp2Add, hf0]
            | cons v0 vs =>
              cases k with
              | zero => simp [zp2Add, hf_add]
              | succ k => exact ihu vs k
        rw [hadd_getD]
        have hsmul : f ((zp2Smul x b).getD k []) = f x * f (b.getD k []) := by
          dsimp only [zp2Smul]
          split_ifs with hx
          · simp [hf_isZero x hx, hf0]
          · rcases lt_or_ge k b.length with hkb | hkb
            · simp [List.getD_eq_getElem?_getD, hkb, hf_mul]
            · simp [List.getD_eq_getElem?_getD, hkb, hf0]
        rw [hsmul, Finset.sum_range_succ']
        cases k with
        | zero => simp [hf0]
        | succ k =>
          simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, List.getD_cons_zero,
            List.getD_cons_succ, Nat.succ_le_succ_iff]
          rw [ihn xs k (by omega) (by omega), add_comm]
          simp_rw [Nat.succ_sub_succ]
  change f ((zp2MulTrunc.go N b (a.take N)).getD k []) = _
  rw [hrec N a k hk le_rfl, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    ← Finset.sum_filter, show (Finset.range N).filter (· ≤ k) = Finset.range (k + 1) by
      ext i; simp; omega]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' := Finset.mem_range.mp hi
  rw [zp2Coeff_eq hf0 a i, zp2Coeff_eq hf0 b (k - i)]

private theorem coeff_zMulTrunc (N : ℕ) (a b : ZP1) {k : ℕ} (hk : k < N) :
    (((zMulTrunc N a b).getD k 0 : ℤ) : ℚ) = (zToPoly a * zToPoly b).coeff k := by
  have htake : ∀ (L : ZP1) (k : ℕ), k < N → (L.take N).getD k 0 = L.getD k 0 := fun L k hk ↦ by
    simp [List.getD_eq_getElem?_getD, hk]
  have hrec : ∀ (n : ℕ) (L : ZP1) (k : ℕ), k < N → n ≤ N →
      (((zMulTrunc.go N b (L.take n)).getD k 0 : ℤ) : ℚ) =
        ∑ i ∈ Finset.range n,
          if i ≤ k then ((L.getD i 0 : ℤ) : ℚ) * ((b.getD (k - i) 0 : ℤ) : ℚ) else 0 := by
    intro n
    induction n with
    | zero => intro L k _ _; simp [zMulTrunc.go]
    | succ n ihn =>
      intro L k hk hn
      cases L with
      | nil => simp [zMulTrunc.go]
      | cons x xs =>
        rw [List.take_succ_cons, zMulTrunc.go, htake _ k hk]
        have hadd_getD : ∀ (u v : ZP1) (k : ℕ),
            (((zAdd u v).getD k 0 : ℤ) : ℚ) =
              ((u.getD k 0 : ℤ) : ℚ) + ((v.getD k 0 : ℤ) : ℚ) := by
          intro u
          induction u with
          | nil => intro v k; simp [zAdd]
          | cons u0 us ihu =>
            intro v k
            cases v with
            | nil => simp [zAdd]
            | cons v0 vs =>
              cases k with
              | zero => simp [zAdd]
              | succ k => exact ihu vs k
        rw [hadd_getD]
        have hsmul : (((zSmul x b).getD k 0 : ℤ) : ℚ) =
            (x : ℚ) * ((b.getD k 0 : ℤ) : ℚ) := by
          dsimp only [zSmul]
          split_ifs with hx
          · have hx0 : x = 0 := by simpa using hx
            simp [hx0]
          · rcases lt_or_ge k b.length with hkb | hkb
            · simp [List.getD_eq_getElem?_getD, hkb]
            · simp [List.getD_eq_getElem?_getD, hkb]
        rw [hsmul, Finset.sum_range_succ']
        cases k with
        | zero => simp
        | succ k =>
          simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, List.getD_cons_zero,
            List.getD_cons_succ, Nat.succ_le_succ_iff]
          rw [ihn xs k (by omega) (by omega), add_comm]
          simp_rw [Nat.succ_sub_succ]
  change (((zMulTrunc.go N b (a.take N)).getD k 0 : ℤ) : ℚ) = _
  rw [hrec N a k hk le_rfl, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    ← Finset.sum_filter, show (Finset.range N).filter (· ≤ k) = Finset.range (k + 1) by
      ext i; simp; omega]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [zCoeff_eq a i, zCoeff_eq b (k - i)]

private theorem coeff_zPowTrunc (N : ℕ) (a : ZP1) (m : ℕ) {k : ℕ} (hk : k < N) :
    (((zPowTrunc N a m).getD k 0 : ℤ) : ℚ) = (zToPoly a ^ m).coeff k := by
  induction m generalizing k with
  | zero => simp only [zPowTrunc, pow_zero, Polynomial.coeff_one]; cases k <;> simp
  | succ m ih =>
    rw [zPowTrunc, coeff_zMulTrunc N a (zPowTrunc N a m) hk, pow_succ', Polynomial.coeff_mul,
      Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    dsimp only
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have him := Finset.mem_range.mp hi
    rw [← zCoeff_eq (zPowTrunc N a m) (k - i), ih (by omega)]

end ReflectionSoundness

/-! ### §V.C Residue Soundness and Explicit Cycle Extraction -/

section ResidueDerivation

/-- Canonical `ℚ`-derivation on `LaurentSeries ℚ` given by `LaurentSeries.derivative ℚ` under
`Algebra.toModule`. -/
@[expose] def laurentDerivRat :
    @Derivation ℚ (LaurentSeries ℚ) (LaurentSeries ℚ) _ _ _ _ _ Algebra.toModule :=
  @Derivation.mk ℚ (LaurentSeries ℚ) (LaurentSeries ℚ) _ _ _ _ _ Algebra.toModule
    (@LinearMap.mk ℚ ℚ _ _ (RingHom.id ℚ) (LaurentSeries ℚ) (LaurentSeries ℚ) _ _
      Algebra.toModule Algebra.toModule
      ⟨fun f ↦ LaurentSeries.derivative ℚ f,
       fun f g ↦ (LaurentSeries.derivative ℚ).map_add f g⟩
      (fun c f ↦ by
        simp only [RingHom.id_apply]
        rw [@Algebra.smul_def ℚ (LaurentSeries ℚ) _ _ _,
          @Algebra.smul_def ℚ (LaurentSeries ℚ) _ _ _,
          TauCeti.laurentSeries_algebraMap_mul_eq_smul,
          TauCeti.laurentSeries_algebraMap_mul_eq_smul]
        exact map_smul (LaurentSeries.derivative ℚ) c f))
    (by
      change LaurentSeries.derivative ℚ 1 = 0
      rw [← TauCeti.laurentSeriesDerivation_apply]
      exact (TauCeti.laurentSeriesDerivation ℚ).map_one_eq_zero)
    (fun f g ↦ by
      change LaurentSeries.derivative ℚ (f * g) =
        f • LaurentSeries.derivative ℚ g + g • LaurentSeries.derivative ℚ f
      rw [smul_eq_mul, smul_eq_mul, LaurentSeries.derivative_mul]
      ring)

/-- Definitional unfolding of `laurentDerivRat` as the formal Laurent series derivative. -/
theorem laurentDerivRat_def :
    ⇑laurentDerivRat = ⇑(LaurentSeries.derivative ℚ) := (rfl)

/-- Evaluation formula for `laurentDerivRat`. -/
@[simp]
theorem laurentDerivRat_apply (f : LaurentSeries ℚ) :
    laurentDerivRat f = LaurentSeries.derivative ℚ f := rfl

private theorem evalPoly2_rat (x p : ℚ) (P : Polynomial (Polynomial ℚ)) :
    evalPoly2 x p P = (P.map (Polynomial.evalRingHom p)).eval x := by
  have h : Polynomial.eval₂RingHom (algebraMap ℚ ℚ) p = Polynomial.evalRingHom p := by
    ext q <;> simp
  rw [evalPoly2_apply, h]

private def evalZP2Rat (E p : ℚ) (a : ZP2) : ℚ := evalPoly2 E p (zp1ToPoly a)

private theorem evalZP2Rat_zero (E p : ℚ) : evalZP2Rat E p [] = 0 := by
  simp [evalZP2Rat, zp1ToPoly]

private theorem evalZP2Rat_cons (E p : ℚ) (z : ZP1) (zs : ZP2) :
    evalZP2Rat E p (z :: zs) = Polynomial.eval p (zToPoly z) + E * evalZP2Rat E p zs := by
  simp [evalZP2Rat, zp1ToPoly]

private theorem evalZP2Rat_add (E p : ℚ) (a b : ZP2) :
    evalZP2Rat E p (zp1Add a b) = evalZP2Rat E p a + evalZP2Rat E p b := by
  simp [evalZP2Rat, zp1ToPoly_add]

private theorem evalZP2Rat_neg (E p : ℚ) (a : ZP2) :
    evalZP2Rat E p (zp1Neg a) = -evalZP2Rat E p a := by
  simp [evalZP2Rat, zp1ToPoly_neg]

private theorem evalZP2Rat_smulZ (E p : ℚ) (c : ℤ) (a : ZP2) :
    evalZP2Rat E p (zp1SmulZ c a) = (c : ℚ) • evalZP2Rat E p a := by
  simp [evalZP2Rat, zp1ToPoly_smulZ, Algebra.smul_def]

private theorem evalZP2Rat_mul (E p : ℚ) (a b : ZP2) :
    evalZP2Rat E p (zp1Mul a b) = evalZP2Rat E p a * evalZP2Rat E p b := by
  simp [evalZP2Rat, zp1ToPoly_mul]

private theorem evalZP2Rat_isZero (E p : ℚ) (a : ZP2) (ha : zp1IsZero a = true) :
    evalZP2Rat E p a = 0 := by
  simp [evalZP2Rat, zp1IsZero_sound ha]

private theorem zp2ToPoly_zp3OfZPoly (E p : ℚ) (a : ZP1) :
    zp2ToPoly (evalZP2Rat E p) (zp3OfZPoly a) = zToPoly a := by
  induction a with
  | nil => simp [zp3OfZPoly, zp2ToPoly, zToPoly]
  | cons c cs ih =>
    rw [zp3OfZPoly, List.map_cons, zp2ToPoly, zToPoly]
    change _ + Polynomial.X * zp2ToPoly (evalZP2Rat E p) (zp3OfZPoly cs) = _
    split_ifs with hc
    · have hc0 : c = 0 := by simpa using hc
      rw [hc0, evalZP2Rat_zero, ih]; simp
    · rw [evalZP2Rat_cons, evalZP2Rat_zero, mul_zero, add_zero]
      simp [zToPoly, ih]

private theorem zp2ToPoly_mul_paramP (E p : ℚ) (a : ZP3) :
    zp2ToPoly (evalZP2Rat E p)
        (a.map (List.map fun z ↦ if (zNorm z).isEmpty then [] else 0 :: z)) =
      Polynomial.C p * zp2ToPoly (evalZP2Rat E p) a := by
  induction a with
  | nil => simp [zp2ToPoly]
  | cons u us ihu =>
    have hp_inner : ∀ u : ZP2,
        evalZP2Rat E p (u.map fun z ↦ if (zNorm z).isEmpty then [] else 0 :: z) =
          p * evalZP2Rat E p u := by
      intro u
      induction u with
      | nil => simp [evalZP2Rat_zero]
      | cons z zs ihz =>
        simp only [List.map_cons, evalZP2Rat_cons]
        rw [ihz]
        split_ifs with hz
        · simp only [List.isEmpty_iff] at hz
          have hz0 : zToPoly z = 0 := by rw [← zToPoly_norm z, hz]; rfl
          rw [hz0]; simp [zToPoly]; ring
        · have hzmul : Polynomial.eval p (zToPoly (0 :: z)) =
              p * Polynomial.eval p (zToPoly z) := by
            simp [zToPoly]
          rw [hzmul]; ring
    simp only [List.map_cons, zp2ToPoly, hp_inner, ihu, map_mul]
    ring

private theorem wkbBranchAllZ_correct (N : ℕ) (W'z : ZP1) (E p : ℚ) (σ : ℤ)
    (hW0 : W'z.getD 0 0 = 0) :
    let W'p : Polynomial ℚ := (1 / 2 : ℚ) • zToPoly W'z
    let Q₁p : Polynomial ℚ := Polynomial.C p * Polynomial.derivative W'p - Polynomial.C (2 * E)
    ∀ m : ℕ, (wkbBranchAllZ N W'z σ m).length = m + 1 ∧
      ∀ k ≤ m, ∀ d < N,
        ((zp2ToPoly (evalZP2Rat E p) ((wkbBranchAllZ N W'z σ m).getD k [])).coeff d) =
          (2 : ℚ) ^ (3 * k + 2) * (wkbBranchPoly W'p Q₁p (σ : ℚ) k).coeff d := by
  intro W'p Q₁p m
  have hDW' : zToPoly W'z = (2 : ℚ) • W'p := by simp [W'p, smul_smul]
  have hW'p0 : W'p.coeff 0 = 0 := by
    have hz0 : (zToPoly W'z).coeff 0 = 0 := by rw [← zCoeff_eq, hW0]; rfl
    simp [W'p, hz0]
  induction m with
  | zero =>
    refine ⟨rfl, fun k hk d _ ↦ ?_⟩
    have hk0 : k = 0 := by omega
    subst hk0
    have hq1_eq : zp2ToPoly (evalZP2Rat E p)
        (zp2Sub ((zp2Deriv (zp3OfZPoly W'z)).map (List.map fun z ↦
          if (zNorm z).isEmpty then [] else 0 :: z)) [[[], [4]]]) =
        (2 : ℚ) • Q₁p := by
      rw [zp2ToPoly_sub (evalZP2Rat_add E p) (evalZP2Rat_neg E p), zp2ToPoly_mul_paramP,
        zp2ToPoly_deriv (evalZP2Rat_smulZ E p), zp2ToPoly_zp3OfZPoly E p, hDW']
      have hconst : zp2ToPoly (evalZP2Rat E p) [[[], [4]]] = Polynomial.C (4 * E) := by
        simp [zp2ToPoly, evalZP2Rat_cons, evalZP2Rat_zero, zToPoly]; ring
      rw [hconst, Polynomial.derivative_smul]
      simp only [Q₁p, Polynomial.C_eq_algebraMap, Algebra.smul_def, map_mul, map_ofNat]
      ring
    have h0_eq : zp2ToPoly (evalZP2Rat E p) ((wkbBranchAllZ N W'z σ 0).getD 0 []) =
        (4 : ℚ) • wkbBranchPoly W'p Q₁p (σ : ℚ) 0 := by
      simp only [wkbBranchAllZ, List.getD_cons_zero]
      rw [zp2ToPoly_sub (evalZP2Rat_add E p) (evalZP2Rat_neg E p),
        zp2ToPoly_smulZ (evalZP2Rat_smulZ E p), hq1_eq,
        zp2ToPoly_deriv (evalZP2Rat_smulZ E p),
        zp2ToPoly_zp3OfZPoly E p, hDW', wkbBranchPoly_zero, Polynomial.derivative_smul,
        smul_smul]
      norm_num
      simp only [smul_sub, smul_smul]
      norm_num
      simp only [Algebra.smul_def]
      rw [show (σ : ℚ) * 2 = 4 * (1 / 2 * (σ : ℚ)) by ring]
    rw [h0_eq, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]; norm_num
  | succ j ih =>
    have hlen := ih.1
    have hc := ih.2
    have hprevs_eq : ∀ r ≤ j, ∀ d < N,
        (zp2ToPoly (evalZP2Rat E p) ((wkbBranchAllZ N W'z σ j).getD r [])).coeff d =
          (2 : ℚ) ^ (3 * r + 2) * (wkbBranchPoly W'p Q₁p (σ : ℚ) r).coeff d := hc
    refine ⟨by simp [wkbBranchAllZ, hlen], fun k hk d hd ↦ ?_⟩
    rcases Nat.lt_or_eq_of_le hk with hkj | rfl
    · have hget : (wkbBranchAllZ N W'z σ (j + 1)).getD k [] =
          (wkbBranchAllZ N W'z σ j).getD k [] := by
        dsimp only [wkbBranchAllZ]
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
          ← List.getD_eq_getElem?_getD]
      rw [hget]
      exact hc k (by omega) d hd
    · set prevs := wkbBranchAllZ N W'z σ j with hprevs
      have hlen' : prevs.length = j + 1 := hlen
      have hget : (wkbBranchAllZ N W'z σ (j + 1)).getD (j + 1) [] =
          zp2SmulZ (-σ) (zp2Add (zp2SmulZ 2 (zp2Sub
            (zp2MulTrunc N (zp2Deriv (prevs.getD j [])) (zp3OfZPoly W'z))
            (zp2SmulZ (2 * j + 1 : ℤ) (zp2MulTrunc N (prevs.getD j [])
              (zp2Deriv (zp3OfZPoly W'z))))))
            (wkbBranchSumConv N prevs j)) := by
        dsimp only [wkbBranchAllZ]
        rw [List.getD_eq_getElem?_getD, ← hprevs,
          List.getElem?_append_right (by omega), hlen', Nat.sub_self]
        rfl
      have hm_coeff : ∀ (a b : ZP3) (c : ℕ), c < N →
          (zp2ToPoly (evalZP2Rat E p) (zp2MulTrunc N a b)).coeff c =
            (zp2ToPoly (evalZP2Rat E p) a * zp2ToPoly (evalZP2Rat E p) b).coeff c := by
        intro a b c hcn
        rw [← zp2Coeff_eq (evalZP2Rat_zero E p),
          coeff_zp2MulTrunc (evalZP2Rat_zero E p) (evalZP2Rat_isZero E p)
            (evalZP2Rat_add E p) (evalZP2Rat_mul E p) N a b hcn]
      have hd1 : (zp2ToPoly (evalZP2Rat E p)
            (zp2MulTrunc N (zp2Deriv (prevs.getD j [])) (zp3OfZPoly W'z))).coeff d =
          (2 : ℚ) ^ (3 * j + 3) *
            (Polynomial.derivative (wkbBranchPoly W'p Q₁p (σ : ℚ) j) * W'p).coeff d := by
        rw [hm_coeff _ _ d hd, Polynomial.coeff_mul, Polynomial.coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
          zp2ToPoly_deriv (evalZP2Rat_smulZ E p),
          zp2ToPoly_zp3OfZPoly E p, hDW', Finset.mul_sum]
        dsimp only
        refine Finset.sum_congr rfl fun q hq ↦ ?_
        have hqm := Finset.mem_range.mp hq
        rcases eq_or_ne (d - q) 0 with hq2 | hq2
        · simp [hq2, hW'p0]
        · have hlt : q + 1 < N := by omega
          rw [Polynomial.coeff_derivative, Polynomial.coeff_derivative,
            hprevs_eq j le_rfl (q + 1) hlt, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
          rw [show 3 * j + 3 = (3 * j + 2) + 1 by omega, pow_succ]
          ring
      have hd2 : (zp2ToPoly (evalZP2Rat E p)
            (zp2MulTrunc N (prevs.getD j []) (zp2Deriv (zp3OfZPoly W'z)))).coeff d =
          (2 : ℚ) ^ (3 * j + 3) *
            (wkbBranchPoly W'p Q₁p (σ : ℚ) j * Polynomial.derivative W'p).coeff d := by
        rw [hm_coeff _ _ d hd, Polynomial.coeff_mul, Polynomial.coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
          zp2ToPoly_deriv (evalZP2Rat_smulZ E p),
          zp2ToPoly_zp3OfZPoly E p, hDW', Polynomial.derivative_smul, Finset.mul_sum]
        dsimp only
        refine Finset.sum_congr rfl fun q hq ↦ ?_
        have hqm := Finset.mem_range.mp hq
        rw [hprevs_eq j le_rfl q (by omega), AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
        rw [show 3 * j + 3 = (3 * j + 2) + 1 by omega, pow_succ]
        ring
      have hconv_sub : ∀ r ≤ j,
          (zp2ToPoly (evalZP2Rat E p) (wkbBranchSumConv N prevs r)).coeff d =
            (2 : ℚ) ^ (3 * j + 4) *
              (∑ i ∈ Finset.range (r + 1),
                wkbBranchPoly W'p Q₁p (σ : ℚ) i *
                  wkbBranchPoly W'p Q₁p (σ : ℚ) (j - i)).coeff d := by
        intro r hr
        induction r with
        | zero =>
          rw [wkbBranchSumConv, hm_coeff _ _ d hd, Nat.zero_add, Finset.range_one,
            Finset.sum_singleton, Nat.sub_zero, Polynomial.coeff_mul, Polynomial.coeff_mul,
            Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
            Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
          dsimp only
          refine Finset.sum_congr rfl fun q hq ↦ ?_
          have hqm := Finset.mem_range.mp hq
          rw [hlen', Nat.add_sub_cancel, hprevs_eq 0 (Nat.zero_le j) q (by omega),
            hprevs_eq j le_rfl (d - q) (by omega)]
          have hexp : (3 * 0 + 2) + (3 * j + 2) = 3 * j + 4 := by omega
          rw [← hexp, pow_add]
          ring
        | succ r ihr =>
          rw [wkbBranchSumConv, zp2ToPoly_add (evalZP2Rat_add E p), Polynomial.coeff_add,
            ihr (by omega)]
          conv_rhs => rw [Finset.sum_range_succ, Polynomial.coeff_add, mul_add]
          congr 1
          rw [hm_coeff _ _ d hd, Polynomial.coeff_mul, Polynomial.coeff_mul,
            Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
            Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
          dsimp only
          refine Finset.sum_congr rfl fun q hq ↦ ?_
          have hqm := Finset.mem_range.mp hq
          rw [hlen', Nat.add_sub_cancel, hprevs_eq (r + 1) hr q (by omega),
            hprevs_eq (j - (r + 1)) (by omega) (d - q) (by omega)]
          have hexp : (3 * (r + 1) + 2) + (3 * (j - (r + 1)) + 2) = 3 * j + 4 := by omega
          rw [← hexp, pow_add]; ring
      have hconv_full := hconv_sub j le_rfl
      have hanti :
          (∑ i ∈ Finset.range (j + 1),
            wkbBranchPoly W'p Q₁p (σ : ℚ) i * wkbBranchPoly W'p Q₁p (σ : ℚ) (j - i)) =
          ∑ q ∈ Finset.HasAntidiagonal.antidiagonal j,
            wkbBranchPoly W'p Q₁p (σ : ℚ) q.1 * wkbBranchPoly W'p Q₁p (σ : ℚ) q.2 := by
        rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      rw [hanti] at hconv_full
      rw [hget, zp2ToPoly_smulZ (evalZP2Rat_smulZ E p), zp2ToPoly_add (evalZP2Rat_add E p),
        zp2ToPoly_smulZ (evalZP2Rat_smulZ E p),
        zp2ToPoly_sub (evalZP2Rat_add E p) (evalZP2Rat_neg E p),
        zp2ToPoly_smulZ (evalZP2Rat_smulZ E p)]
      simp only [AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_add, Polynomial.coeff_sub,
        smul_eq_mul]
      rw [hd1, hd2, hconv_full, wkbBranchPoly_succ, AddMonoidAlgebra.coeff_smul_apply,
        Polynomial.coeff_add, Polynomial.coeff_sub, AddMonoidAlgebra.coeff_smul_apply,
        smul_eq_mul, smul_eq_mul]
      have hexp3 : (2 : ℚ) ^ (3 * (j + 1) + 2) = (2 : ℚ) ^ (3 * j + 5) := rfl
      have hpow5 : (2 : ℚ) ^ (3 * j + 5) = 2 * (2 : ℚ) ^ (3 * j + 4) := by
        rw [show 3 * j + 5 = (3 * j + 4) + 1 by omega, pow_succ]; ring
      have hpow4 : (2 : ℚ) ^ (3 * j + 4) = 2 * (2 : ℚ) ^ (3 * j + 3) := by
        rw [show 3 * j + 4 = (3 * j + 3) + 1 by omega, pow_succ]; ring
      push_cast
      rw [hexp3, hpow5, hpow4]
      ring

private theorem wkbOddResAllZ_correct (W'z gz : ZP1) (E p : ℚ) (m : ℕ)
    (hW0 : W'z.getD 0 0 = 0) :
    let W'p : Polynomial ℚ := (1 / 2 : ℚ) • zToPoly W'z
    let Q₁p : Polynomial ℚ := Polynomial.C p * Polynomial.derivative W'p - Polynomial.C (2 * E)
    let q : Polynomial ℚ := (1 / 2 ^ (2 * m + 1) : ℚ) • zToPoly (zInvScaled gz (2 * m + 1))
    evalPoly2 E p (zp1ToPoly (wkbOddResAllZ W'z gz m)) =
      (2 : ℚ) ^ (3 * m + 3 + (2 * m + 1) ^ 2) *
        (wkbOddPoly W'p Q₁p m * q ^ (2 * m + 1)).coeff (2 * m) := by
  intro W'p Q₁p q
  set N := 2 * m + 1
  have hb1 := wkbBranchAllZ_correct N W'z E p 1 hW0 m
  have hbm1 := wkbBranchAllZ_correct N W'z E p (-1) hW0 m
  have hodd_c : ∀ d < N,
      (zp2ToPoly (evalZP2Rat E p) (zp2Sub ((wkbBranchAllZ N W'z 1 m).getD m [])
        ((wkbBranchAllZ N W'z (-1) m).getD m []))).coeff d =
      (2 : ℚ) ^ (3 * m + 3) * (wkbOddPoly W'p Q₁p m).coeff d := by
    intro d hd
    rw [zp2ToPoly_sub (evalZP2Rat_add E p) (evalZP2Rat_neg E p), Polynomial.coeff_sub,
      hb1.2 m le_rfl d hd, hbm1.2 m le_rfl d hd, wkbOddPoly_apply,
      AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_sub, smul_eq_mul,
      show (3 * m + 3) = (3 * m + 2) + 1 by omega, pow_succ]
    push_cast; ring
  have hqpow : ∀ d < N,
      (zp2ToPoly (evalZP2Rat E p) (zp3OfZPoly (zPowTrunc N (zInvScaled gz N) N))).coeff d =
      (2 : ℚ) ^ (N * N) * (q ^ N).coeff d := by
    intro d hd
    rw [zp2ToPoly_zp3OfZPoly, ← zCoeff_eq, coeff_zPowTrunc N (zInvScaled gz N) N hd]
    have hq_eq : zToPoly (zInvScaled gz N) = (2 : ℚ) ^ N • q := by simp [N, q, smul_smul]
    rw [hq_eq, smul_pow, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, ← pow_mul]
  change evalZP2Rat E p (wkbOddResAllZ W'z gz m) = _
  dsimp only [wkbOddResAllZ]
  rw [coeff_zp2MulTrunc (evalZP2Rat_zero E p) (evalZP2Rat_isZero E p)
      (evalZP2Rat_add E p) (evalZP2Rat_mul E p) N _ _ (by omega : 2 * m < N),
    Polynomial.coeff_mul, Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  dsimp only
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have him := Finset.mem_range.mp hi
  rw [hodd_c i (by omega), hqpow (2 * m - i) (by omega)]
  have hexp : (3 * m + 3) + N * N = 3 * m + 3 + (2 * m + 1) ^ 2 := by simp [N, sq]
  rw [← hexp, pow_add]; ring

private theorem wkbOdd_residue_scaled_of_eq {W'p gp : Polynomial ℚ}
    {W'z gz : ZP1} (E p : ℚ) {wInv : LaurentSeries ℚ}
    (hW : W'p = (1 / 2 : ℚ) • zToPoly W'z)
    (hWg : W'p = Polynomial.X * gp)
    (hg : gp = (1 / 2 : ℚ) • zToPoly gz)
    (hW0 : W'z.getD 0 0 = 0)
    (hg0 : gp.coeff 0 ≠ 0)
    (m : Fin 5)
    (hq : ∀ k < 2 * m.1 + 1,
      (((zMulTrunc (2 * m.1 + 1) gz (zInvScaled gz (2 * m.1 + 1))).getD k 0 : ℤ) : ℚ) =
        if k = 0 then ((2 : ℤ) ^ (2 * m.1 + 2) : ℚ) else 0)
    (hInv : ((W'p : PowerSeries ℚ) : LaurentSeries ℚ) * wInv = 1)
    (D : @Derivation ℚ (LaurentSeries ℚ) (LaurentSeries ℚ) _ _ _ _ _ Algebra.toModule)
    (hD : ∀ f : LaurentSeries ℚ, D f = LaurentSeries.derivative ℚ f)
    {target : ZP2} {s : ℚ} (hs : s ≠ 0)
    (htarg : evalPoly2 E p (zp1ToPoly (wkbOddResAllZ W'z gz m.1)) =
      (2 : ℚ) ^ (3 * m.1 + 3 + (2 * m.1 + 1) ^ 2) * (s * evalPoly2 E p (zp1ToPoly target))) :
    let Q : ℕ → LaurentSeries ℚ := fun
      | 0 => ((W'p : PowerSeries ℚ) : LaurentSeries ℚ) ^ 2
      | 1 => (((Polynomial.C p * Polynomial.derivative W'p - Polynomial.C (2 * E) :
          Polynomial ℚ) : PowerSeries ℚ) : LaurentSeries ℚ)
      | _ + 2 => 0
    (ODE.wkbOdd D Q ((W'p : PowerSeries ℚ) : LaurentSeries ℚ) wInv (m.1 + 1)).coeff (-1) =
      s * evalPoly2 E p (zp1ToPoly target) := by
  intro Q
  have hr := wkbOddResAllZ_correct W'z gz E p m.1 hW0
  dsimp only at hr
  rw [← hW] at hr
  have hdvd : Polynomial.X ^ (2 * m.1 + 1) ∣
      gp * ((1 / 2 ^ (2 * m.1 + 1) : ℚ) • zToPoly (zInvScaled gz (2 * m.1 + 1))) - 1 := by
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    have hc := coeff_zMulTrunc (2 * m.1 + 1) gz (zInvScaled gz (2 * m.1 + 1)) hd
    rw [hq d hd] at hc
    rw [Polynomial.coeff_sub, Polynomial.coeff_one, hg, smul_mul_smul_comm,
      AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, ← hc]
    split_ifs with hd0
    · push_cast; field_simp; ring
    · simp
  have hw := wkbOdd_eq_wkbOddPoly W'p
    (Polynomial.C p * Polynomial.derivative W'p - Polynomial.C (2 * E)) hInv m.1 D hD
  have hwc : (ODE.wkbOdd D Q ((W'p : PowerSeries ℚ) : LaurentSeries ℚ) wInv (m.1 + 1)).coeff (-1) =
      ((((wkbOddPoly W'p (Polynomial.C p * Polynomial.derivative W'p - Polynomial.C (2 * E)) m.1 :
        Polynomial ℚ) : PowerSeries ℚ) : LaurentSeries ℚ) * wInv ^ (2 * m.1 + 1)).coeff (-1) :=
    congrArg (fun f : LaurentSeries ℚ ↦ f.coeff (-1)) hw
  rw [hwc]
  rw [hWg] at hInv
  rw [coeff_neg_one_poly_mul_wInv_pow hg0 (by omega) hdvd hInv, Nat.add_sub_cancel]
  have hp2 : (2 : ℚ) ^ (3 * m.1 + 3 + (2 * m.1 + 1) ^ 2) ≠ 0 := by positivity
  have _ := hs
  exact mul_left_cancel₀ hp2 (hr.symm.trans htarg)

private theorem zPow2_scaleM_div (m : Fin 5) :
    (((zPow2 (scaleM m.1) : ℤ) : ℚ)) =
      (2 : ℚ) ^ (3 * m.1 + 3 + (2 * m.1 + 1) ^ 2) *
        if m.1 = 0 then (1 / 2 : ℚ) else (1 / 64 : ℚ) := by
  fin_cases m <;> simp [zPow2, scaleM] <;> norm_num

private theorem evalPoly2_smul {R : Type*} [CommRing R] [Algebra ℚ R] (x pVal : R) (c : ℚ)
    (P : Polynomial (Polynomial ℚ)) :
    evalPoly2 x pVal (c • P) = algebraMap ℚ R c * evalPoly2 x pVal P := by
  rw [Algebra.smul_def, IsScalarTower.algebraMap_apply ℚ (Polynomial ℚ) (Polynomial (Polynomial ℚ)),
    Polynomial.algebraMap_eq, evalPoly2_apply, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.coe_eval₂RingHom,
    ← Polynomial.C_eq_algebraMap, Polynomial.eval₂_C, ← evalPoly2_apply]

private theorem evalPoly2_rat_smul (E p c : ℚ) (P : Polynomial (Polynomial ℚ)) :
    evalPoly2 E p (c • P) = c * evalPoly2 E p P := by
  simpa using evalPoly2_smul E p c P

/-- **Double-well perturbative WKB cycle derivation (§V.C)**: for all `E p : ℚ` and `m < 5`, the
formal Laurent residue of `ODE.wkbOdd` at the shifted well `x = 1/2 + u` (`W'(u) = u + u^2`)
recovers `dwFbarPoly m` (plus `p / 2` at `m = 0`). -/
theorem dw_wkbOdd_residue_eq_dwFbarPoly (E p : ℚ) {wInv : LaurentSeries ℚ}
    (hInv : (((Polynomial.X + Polynomial.X ^ 2 : Polynomial ℚ) : PowerSeries ℚ) :
      LaurentSeries ℚ) * wInv = 1) (m : Fin 5)
    (D : @Derivation ℚ (LaurentSeries ℚ) (LaurentSeries ℚ) _ _ _ _ _ Algebra.toModule)
    (hD : ∀ f : LaurentSeries ℚ, D f = LaurentSeries.derivative ℚ f) :
    let W' : Polynomial ℚ := Polynomial.X + Polynomial.X ^ 2
    let Q : ℕ → LaurentSeries ℚ := fun
      | 0 => ((W' : PowerSeries ℚ) : LaurentSeries ℚ) ^ 2
      | 1 => (((Polynomial.C p * Polynomial.derivative W' - Polynomial.C (2 * E) :
          Polynomial ℚ) : PowerSeries ℚ) : LaurentSeries ℚ)
      | _ + 2 => 0
    (ODE.wkbOdd D Q ((W' : PowerSeries ℚ) : LaurentSeries ℚ) wInv (m.1 + 1)).coeff (-1) =
      evalPoly2 E p (dwFbarPoly m.1) + if m.1 = 0 then p / 2 else 0 := by
  intro W' Q
  have hW : Polynomial.X + Polynomial.X ^ 2 = (1 / 2 : ℚ) • zToPoly [0, 2, 2] := by
    simp only [zToPoly, mul_zero, add_zero, smul_add, ← mul_smul_comm, Polynomial.smul_C,
      smul_eq_mul, Int.cast_zero, Int.cast_ofNat, map_zero, zero_add]
    norm_num
    ring
  have hWg : Polynomial.X + Polynomial.X ^ 2 = Polynomial.X * ((1 / 2 : ℚ) • zToPoly [2, 2]) := by
    simp only [zToPoly, mul_zero, add_zero, smul_add, ← mul_smul_comm, Polynomial.smul_C,
      smul_eq_mul, Int.cast_ofNat]
    norm_num
    ring
  have hg0 : (((1 / 2 : ℚ) • zToPoly [2, 2]).coeff 0) ≠ 0 := by simp [zToPoly]
  have hq : ∀ i : Fin 5, ∀ k < 2 * i.1 + 1,
      (((zMulTrunc (2 * i.1 + 1) [2, 2] (zInvScaled [2, 2] (2 * i.1 + 1))).getD k 0 : ℤ) : ℚ) =
        if k = 0 then ((2 : ℤ) ^ (2 * i.1 + 2) : ℚ) else 0 := by decide
  have hexp : ∀ i : Fin 5,
      zp1IsZero (zp1Sub (wkbOddResAllZ [0, 2, 2] [2, 2] i.1)
        (zp1SmulZ (zPow2 (scaleM i.1)) (dwFbar64.getD i.1 []))) = true := by decide
  set s : ℚ := if m.1 = 0 then 1 / 2 else 1 / 64
  have hs : s ≠ 0 := by fin_cases m <;> norm_num [s]
  have htarg : evalPoly2 E p (zp1ToPoly (wkbOddResAllZ [0, 2, 2] [2, 2] m.1)) =
      (2 : ℚ) ^ (3 * m.1 + 3 + (2 * m.1 + 1) ^ 2) *
        (s * evalPoly2 E p (zp1ToPoly (dwFbar64.getD m.1 []))) := by
    have heq := zp1ToPoly_eq_of_sub_zero (hexp m)
    have h1 := congrArg (evalPoly2 E p) heq
    rw [zp1ToPoly_smulZ, evalPoly2_rat_smul] at h1
    rw [h1, zPow2_scaleM_div m]
    dsimp only [s]; ring
  have hres := wkbOdd_residue_scaled_of_eq E p hW hWg rfl rfl hg0 m (hq m) hInv D hD hs htarg
  dsimp only [W', Q]
  refine hres.trans ?_
  rw [dwFbarPoly_eval]
  fin_cases m <;>
    simp [s, dwFbar64, zp1ToPoly, zToPoly] <;> ring

/-- Existence witness for `dw_wkbOdd_residue_eq_dwFbarPoly` instantiated on `laurentDerivRat`. -/
theorem dw_wkbOdd_residue_eq_dwFbarPoly_exists (E p : ℚ) {wInv : LaurentSeries ℚ}
    (hInv : (((Polynomial.X + Polynomial.X ^ 2 : Polynomial ℚ) : PowerSeries ℚ) :
      LaurentSeries ℚ) * wInv = 1) (m : Fin 5) :
    let W' : Polynomial ℚ := Polynomial.X + Polynomial.X ^ 2
    let Q : ℕ → LaurentSeries ℚ := fun
      | 0 => ((W' : PowerSeries ℚ) : LaurentSeries ℚ) ^ 2
      | 1 => (((Polynomial.C p * Polynomial.derivative W' - Polynomial.C (2 * E) :
          Polynomial ℚ) : PowerSeries ℚ) : LaurentSeries ℚ)
      | _ + 2 => 0
    (ODE.wkbOdd laurentDerivRat Q ((W' : PowerSeries ℚ) : LaurentSeries ℚ)
      wInv (m.1 + 1)).coeff (-1) =
      evalPoly2 E p (dwFbarPoly m.1) + if m.1 = 0 then p / 2 else 0 :=
  dw_wkbOdd_residue_eq_dwFbarPoly E p hInv m laurentDerivRat laurentDerivRat_apply

/-- **Triple-well outer perturbative WKB cycle derivation (§V.C)**: for all `E p : ℚ` and
`m < 5`, the formal Laurent residue of `ODE.wkbOdd` at the shifted outer well `x = 1 + u`
(`W'(u) = u + (3 / 2) u ^ 2 + (1 / 2) u ^ 3`) recovers `twFbarOutPoly m` (plus `p / 2` at
`m = 0`). -/
theorem twOut_wkbOdd_residue_eq_twFbarOutPoly (E p : ℚ) {wInv : LaurentSeries ℚ}
    (hInv : (((Polynomial.X + Polynomial.C (3 / 2 : ℚ) * Polynomial.X ^ 2 +
      Polynomial.C (1 / 2 : ℚ) * Polynomial.X ^ 3 : Polynomial ℚ) : PowerSeries ℚ) :
      LaurentSeries ℚ) * wInv = 1) (m : Fin 5)
    (D : @Derivation ℚ (LaurentSeries ℚ) (LaurentSeries ℚ) _ _ _ _ _ Algebra.toModule)
    (hD : ∀ f : LaurentSeries ℚ, D f = LaurentSeries.derivative ℚ f) :
    let W' : Polynomial ℚ := Polynomial.X + Polynomial.C (3 / 2 : ℚ) * Polynomial.X ^ 2 +
      Polynomial.C (1 / 2 : ℚ) * Polynomial.X ^ 3
    let Q : ℕ → LaurentSeries ℚ := fun
      | 0 => ((W' : PowerSeries ℚ) : LaurentSeries ℚ) ^ 2
      | 1 => (((Polynomial.C p * Polynomial.derivative W' - Polynomial.C (2 * E) :
          Polynomial ℚ) : PowerSeries ℚ) : LaurentSeries ℚ)
      | _ + 2 => 0
    (ODE.wkbOdd D Q ((W' : PowerSeries ℚ) : LaurentSeries ℚ) wInv (m.1 + 1)).coeff (-1) =
      evalPoly2 E p (twFbarOutPoly m.1) + if m.1 = 0 then p / 2 else 0 := by
  intro W' Q
  have hW : Polynomial.X + Polynomial.C (3 / 2 : ℚ) * Polynomial.X ^ 2 +
      Polynomial.C (1 / 2 : ℚ) * Polynomial.X ^ 3 = (1 / 2 : ℚ) • zToPoly [0, 2, 3, 1] := by
    simp only [zToPoly, mul_zero, add_zero, smul_add, ← mul_smul_comm, Polynomial.smul_C,
      smul_eq_mul, Int.cast_zero, Int.cast_one, Int.cast_ofNat, map_zero, zero_add]
    norm_num
    ring
  have hWg : Polynomial.X + Polynomial.C (3 / 2 : ℚ) * Polynomial.X ^ 2 +
      Polynomial.C (1 / 2 : ℚ) * Polynomial.X ^ 3 =
      Polynomial.X * ((1 / 2 : ℚ) • zToPoly [2, 3, 1]) := by
    simp only [zToPoly, mul_zero, add_zero, smul_add, ← mul_smul_comm, Polynomial.smul_C,
      smul_eq_mul, Int.cast_one, Int.cast_ofNat]
    norm_num
    ring
  have hg0 : (((1 / 2 : ℚ) • zToPoly [2, 3, 1]).coeff 0) ≠ 0 := by simp [zToPoly]
  have hq : ∀ i : Fin 5, ∀ k < 2 * i.1 + 1,
      (((zMulTrunc (2 * i.1 + 1) [2, 3, 1] (zInvScaled [2, 3, 1] (2 * i.1 + 1))).getD k 0 :
        ℤ) : ℚ) = if k = 0 then ((2 : ℤ) ^ (2 * i.1 + 2) : ℚ) else 0 := by decide
  have hexp : ∀ i : Fin 5,
      zp1IsZero (zp1Sub (wkbOddResAllZ [0, 2, 3, 1] [2, 3, 1] i.1)
        (zp1SmulZ (zPow2 (scaleM i.1)) (twFbarOut64.getD i.1 []))) = true := by decide
  set s : ℚ := if m.1 = 0 then 1 / 2 else 1 / 64
  have hs : s ≠ 0 := by fin_cases m <;> norm_num [s]
  have htarg : evalPoly2 E p (zp1ToPoly (wkbOddResAllZ [0, 2, 3, 1] [2, 3, 1] m.1)) =
      (2 : ℚ) ^ (3 * m.1 + 3 + (2 * m.1 + 1) ^ 2) *
        (s * evalPoly2 E p (zp1ToPoly (twFbarOut64.getD m.1 []))) := by
    have heq := zp1ToPoly_eq_of_sub_zero (hexp m)
    have h1 := congrArg (evalPoly2 E p) heq
    rw [zp1ToPoly_smulZ, evalPoly2_rat_smul] at h1
    rw [h1, zPow2_scaleM_div m]
    dsimp only [s]; ring
  have hres := wkbOdd_residue_scaled_of_eq E p hW hWg rfl rfl hg0 m (hq m) hInv D hD hs htarg
  dsimp only [W', Q]
  refine hres.trans ?_
  rw [twFbarOutPoly_eval]
  fin_cases m <;>
    simp [s, twFbarOut64, zp1ToPoly, zToPoly] <;> ring

/-- Existence witness for `twOut_wkbOdd_residue_eq_twFbarOutPoly` instantiated on `laurentDerivRat`.
-/
theorem twOut_wkbOdd_residue_eq_twFbarOutPoly_exists (E p : ℚ) {wInv : LaurentSeries ℚ}
    (hInv : (((Polynomial.X + Polynomial.C (3 / 2 : ℚ) * Polynomial.X ^ 2 +
      Polynomial.C (1 / 2 : ℚ) * Polynomial.X ^ 3 : Polynomial ℚ) : PowerSeries ℚ) :
      LaurentSeries ℚ) * wInv = 1) (m : Fin 5) :
    let W' : Polynomial ℚ := Polynomial.X + Polynomial.C (3 / 2 : ℚ) * Polynomial.X ^ 2 +
      Polynomial.C (1 / 2 : ℚ) * Polynomial.X ^ 3
    let Q : ℕ → LaurentSeries ℚ := fun
      | 0 => ((W' : PowerSeries ℚ) : LaurentSeries ℚ) ^ 2
      | 1 => (((Polynomial.C p * Polynomial.derivative W' - Polynomial.C (2 * E) :
          Polynomial ℚ) : PowerSeries ℚ) : LaurentSeries ℚ)
      | _ + 2 => 0
    (ODE.wkbOdd laurentDerivRat Q ((W' : PowerSeries ℚ) : LaurentSeries ℚ)
      wInv (m.1 + 1)).coeff (-1) =
      evalPoly2 E p (twFbarOutPoly m.1) + if m.1 = 0 then p / 2 else 0 :=
  twOut_wkbOdd_residue_eq_twFbarOutPoly E p hInv m laurentDerivRat laurentDerivRat_apply

/-- **Triple-well inner perturbative WKB cycle derivation (§V.C)**: for all `E p : ℚ` and
`m < 5`, the negated formal Laurent residue of `ODE.wkbOdd` at the inner well `x = 0`
(`W'(x) = (1 / 2) x (x ^ 2 - 1)`) recovers `twFbarInPoly m = 2 * twFbarOutPoly m` (minus `p / 2`
at `m = 0`). -/
theorem twIn_wkbOdd_residue_eq_twFbarInPoly (E p : ℚ) {wInv : LaurentSeries ℚ}
    (hInv : (((Polynomial.C (-1 / 2 : ℚ) * Polynomial.X +
      Polynomial.C (1 / 2 : ℚ) * Polynomial.X ^ 3 : Polynomial ℚ) : PowerSeries ℚ) :
      LaurentSeries ℚ) * wInv = 1) (m : Fin 5)
    (D : @Derivation ℚ (LaurentSeries ℚ) (LaurentSeries ℚ) _ _ _ _ _ Algebra.toModule)
    (hD : ∀ f : LaurentSeries ℚ, D f = LaurentSeries.derivative ℚ f) :
    let W' : Polynomial ℚ := Polynomial.C (-1 / 2 : ℚ) * Polynomial.X +
      Polynomial.C (1 / 2 : ℚ) * Polynomial.X ^ 3
    let Q : ℕ → LaurentSeries ℚ := (fun
      | 0 => ((W' : PowerSeries ℚ) : LaurentSeries ℚ) ^ 2
      | 1 => (((Polynomial.C p * Polynomial.derivative W' - Polynomial.C (2 * E) :
          Polynomial ℚ) : PowerSeries ℚ) : LaurentSeries ℚ)
      | _ + 2 => 0)
    (-(ODE.wkbOdd D Q ((W' : PowerSeries ℚ) : LaurentSeries ℚ) wInv (m.1 + 1)).coeff (-1)) =
      evalPoly2 E p (twFbarInPoly m.1) - (if m.1 = 0 then p / 2 else 0) := by
  intro W' Q
  have hW : Polynomial.C (-1 / 2 : ℚ) * Polynomial.X +
      Polynomial.C (1 / 2 : ℚ) * Polynomial.X ^ 3 = (1 / 2 : ℚ) • zToPoly [0, -1, 0, 1] := by
    simp only [zToPoly, mul_zero, add_zero, smul_add, ← mul_smul_comm, Polynomial.smul_C,
      smul_eq_mul, Int.cast_zero, Int.cast_neg, Int.cast_one, map_zero, zero_add]
    norm_num
    ring
  have hWg : Polynomial.C (-1 / 2 : ℚ) * Polynomial.X +
      Polynomial.C (1 / 2 : ℚ) * Polynomial.X ^ 3 =
      Polynomial.X * ((1 / 2 : ℚ) • zToPoly [-1, 0, 1]) := by
    simp only [zToPoly, mul_zero, add_zero, smul_add, ← mul_smul_comm, Polynomial.smul_C,
      smul_eq_mul, Int.cast_zero, Int.cast_neg, Int.cast_one, map_zero, zero_add]
    norm_num
    ring
  have hg0 : (((1 / 2 : ℚ) • zToPoly [-1, 0, 1]).coeff 0) ≠ 0 := by simp [zToPoly]
  have hq : ∀ i : Fin 5, ∀ k < 2 * i.1 + 1,
      (((zMulTrunc (2 * i.1 + 1) [-1, 0, 1] (zInvScaled [-1, 0, 1] (2 * i.1 + 1))).getD k 0 :
        ℤ) : ℚ) = if k = 0 then ((2 : ℤ) ^ (2 * i.1 + 2) : ℚ) else 0 := by decide
  have hexp : ∀ i : Fin 5,
      zp1IsZero (zp1Sub (zp1Neg (wkbOddResAllZ [0, -1, 0, 1] [-1, 0, 1] i.1))
        (zp1SmulZ (zPow2 (scaleM i.1))
          (if i.1 = 0 then [[0, -1], [-4]] else zp1SmulZ 2 (twFbarOut64.getD i.1 [])))) = true := by
    decide
  set s : ℚ := if m.1 = 0 then 1 / 2 else 1 / 64
  have hs : s ≠ 0 := by fin_cases m <;> norm_num [s]
  set target : ZP2 := if m.1 = 0 then [[0, -1], [-4]] else
    zp1SmulZ 2 (twFbarOut64.getD m.1 [])
  have htarg : evalPoly2 E p (zp1ToPoly (wkbOddResAllZ [0, -1, 0, 1] [-1, 0, 1] m.1)) =
      (2 : ℚ) ^ (3 * m.1 + 3 + (2 * m.1 + 1) ^ 2) *
        ((-s) * evalPoly2 E p (zp1ToPoly target)) := by
    have heq := zp1ToPoly_eq_of_sub_zero (hexp m)
    have h1 := congrArg (evalPoly2 E p) heq
    rw [zp1ToPoly_neg, zp1ToPoly_smulZ, evalPoly2_rat_smul] at h1
    have hneg : evalPoly2 E p (-zp1ToPoly (wkbOddResAllZ [0, -1, 0, 1] [-1, 0, 1] m.1)) =
        -evalPoly2 E p (zp1ToPoly (wkbOddResAllZ [0, -1, 0, 1] [-1, 0, 1] m.1)) := by
      simp
    rw [hneg, zPow2_scaleM_div m] at h1
    dsimp only [s] at h1 ⊢
    linarith
  have hres := wkbOdd_residue_scaled_of_eq E p hW hWg rfl rfl hg0 m (hq m) hInv D hD
    (neg_ne_zero.mpr hs) htarg
  dsimp only [W', Q]
  refine (congrArg Neg.neg hres).trans ?_
  have hin : evalPoly2 E p (twFbarInPoly m.1) = 2 * evalPoly2 E p (twFbarOutPoly m.1) := by
    rw [twFbarInPoly_apply, evalPoly2_rat_smul]
  rw [hin, twFbarOutPoly_eval]
  fin_cases m
  · simp [s, target, zp1ToPoly, zToPoly]; ring
  all_goals
    dsimp only [s, target]
    rw [ite_eq_right_iff.mpr (fun h ↦ by cases h), ite_eq_right_iff.mpr (fun h ↦ by cases h),
      ite_eq_right_iff.mpr (fun h ↦ by cases h), zp1ToPoly_smulZ, evalPoly2_rat_smul,
      evalPoly2_rat]
    simp [twFbarOut64, zp1ToPoly, zToPoly]
    ring

/-- Existence witness for `twIn_wkbOdd_residue_eq_twFbarInPoly` instantiated on `laurentDerivRat`.
-/
theorem twIn_wkbOdd_residue_eq_twFbarInPoly_exists (E p : ℚ) {wInv : LaurentSeries ℚ}
    (hInv : (((Polynomial.C (-1 / 2 : ℚ) * Polynomial.X +
      Polynomial.C (1 / 2 : ℚ) * Polynomial.X ^ 3 : Polynomial ℚ) : PowerSeries ℚ) :
      LaurentSeries ℚ) * wInv = 1) (m : Fin 5) :
    let W' : Polynomial ℚ := Polynomial.C (-1 / 2 : ℚ) * Polynomial.X +
      Polynomial.C (1 / 2 : ℚ) * Polynomial.X ^ 3
    let Q : ℕ → LaurentSeries ℚ := (fun
      | 0 => ((W' : PowerSeries ℚ) : LaurentSeries ℚ) ^ 2
      | 1 => (((Polynomial.C p * Polynomial.derivative W' - Polynomial.C (2 * E) :
          Polynomial ℚ) : PowerSeries ℚ) : LaurentSeries ℚ)
      | _ + 2 => 0)
    (-(ODE.wkbOdd laurentDerivRat Q ((W' : PowerSeries ℚ) : LaurentSeries ℚ)
      wInv (m.1 + 1)).coeff (-1)) =
      evalPoly2 E p (twFbarInPoly m.1) - (if m.1 = 0 then p / 2 else 0) :=
  twIn_wkbOdd_residue_eq_twFbarInPoly E p hInv m laurentDerivRat laurentDerivRat_apply

end ResidueDerivation

end

end Papers.arxiv_2111_05922
