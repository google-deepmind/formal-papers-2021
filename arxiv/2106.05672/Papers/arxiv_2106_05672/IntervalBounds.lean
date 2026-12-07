module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuo Li, "Zeckendorf expansion, Dirichlet
   series and infinite series involving the infinite Fibonacci word", arXiv:2106.05672 (v2),
   https://arxiv.org/abs/2106.05672. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Normed.Group.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_2106_05672.ZeckendorfDelta

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Rational Disk Enclosure Helpers for Section 4 Counterexamples

This internal helper module provides verified rational disk enclosures (`CBall`) for complex
arithmetic, `Real.exp` / `Real.log`, `Real.cos` / `Real.sin`, `√5`, `beta`,
`Real.pi / Real.log beta`, and the initial values `delta 1` through `delta 20`. It supports the
rigorous proof in `Papers.arxiv_2106_05672.PoleCounterexample` that `meroF` is non-analytic at
`s₀ = -2 + (π / log β) * i`.
-/

@[expose] public section

namespace Papers.arxiv_2106_05672

open scoped Real
open Complex

/-- Rational disk `{z ∈ ℂ | ‖z - (re + im * i)‖ ≤ rad}` in `ℂ`. -/
structure CBall where
  /-- Real part of the center. -/
  re : ℚ
  /-- Imaginary part of the center. -/
  im : ℚ
  /-- Euclidean radius bound. -/
  rad : ℚ
  deriving DecidableEq, Repr

/-- Center of a rational disk as a complex number. -/
noncomputable def CBall.center (b : CBall) : ℂ :=
  (b.re : ℂ) + (b.im : ℂ) * Complex.I

/-- Membership of a complex number `z` in a rational disk `b`. -/
def CBall.mem (b : CBall) (z : ℂ) : Prop :=
  ‖z - b.center‖ ≤ (b.rad : ℝ)

/-- Explicit formula for `CBall.center`. -/
lemma CBall.center_def (b : CBall) :
    b.center = (b.re : ℂ) + (b.im : ℂ) * Complex.I := rfl

/-- Explicit unfolding of `CBall.mem`. -/
lemma CBall.mem_def (b : CBall) (z : ℂ) :
    b.mem z ↔ ‖z - b.center‖ ≤ (b.rad : ℝ) := Iff.rfl

/-- Outward-rounded rational floor to denominator `10^6`. -/
def floorRat (q : ℚ) : ℚ :=
  (⌊q * 1000000⌋ : ℚ) / 1000000

/-- Outward-rounded rational ceiling to denominator `10^6`. -/
def ceilRat (q : ℚ) : ℚ :=
  (⌈q * 1000000⌉ : ℚ) / 1000000

/-- Toward-zero rational truncation to denominator `10^6`. -/
def truncRat (q : ℚ) : ℚ :=
  if 0 ≤ q then floorRat q else ceilRat q

lemma floorRat_le (q : ℚ) : floorRat q ≤ q := by
  dsimp [floorRat]
  rw [div_le_iff₀ (by norm_num : (0 : ℚ) < 1000000)]
  exact Int.floor_le (q * 1000000)

lemma le_ceilRat (q : ℚ) : q ≤ ceilRat q := by
  dsimp [ceilRat]
  rw [le_div_iff₀ (by norm_num : (0 : ℚ) < 1000000)]
  exact Int.le_ceil (q * 1000000)

/-- Single outward-rounded rational Heron step for `√q`. -/
def heronStep (q s : ℚ) : ℚ :=
  ceilRat ((s + q / s) / 2)

private lemma heronStep_pos {q s : ℚ} (hq : 0 < q) (hs : 0 < s) : 0 < heronStep q s := by
  have hpos : 0 < (s + q / s) / 2 := by positivity
  exact hpos.trans_le (le_ceilRat _)

private lemma le_sq_heronStep {q s : ℚ} (hq : 0 ≤ q) (hs : 0 < s) :
    q ≤ (heronStep q s) ^ 2 := by
  have h1 : q ≤ ((s + q / s) / 2) ^ 2 := by
    have hsub : ((s + q / s) / 2) ^ 2 - q = ((s - q / s) / 2) ^ 2 := by
      field_simp [hs.ne']
      ring
    nlinarith [sq_nonneg ((s - q / s) / 2)]
  have hnn : 0 ≤ (s + q / s) / 2 := by positivity
  have hc : (s + q / s) / 2 ≤ heronStep q s := le_ceilRat _
  nlinarith

/-- Initial rational seed for `sqrtUp`. -/
def sqrtSeed (q : ℚ) : ℚ :=
  if q ≤ 1 / 16777216 then 1 / 4096
  else if q ≤ 1 / 1048576 then 1 / 1024
  else if q ≤ 1 / 65536 then 1 / 256
  else if q ≤ 1 / 4096 then 1 / 64
  else if q ≤ 1 / 256 then 1 / 16
  else if q ≤ 1 / 16 then 1 / 4
  else if q ≤ 1 / 4 then 1 / 2
  else if q ≤ 1 then 1
  else if q ≤ 4 then 2
  else if q ≤ 16 then 4
  else if q ≤ 64 then 8
  else 32

private lemma sqrtSeed_pos (q : ℚ) : 0 < sqrtSeed q := by
  dsimp [sqrtSeed]
  split_ifs <;> norm_num

/-- Rational upper bound on `√q` for `q : ℚ` via 4-step outward-rounded Heron iteration. -/
def sqrtUp (q : ℚ) : ℚ :=
  if q ≤ 0 then 0
  else if q ≤ 1 / 1000000000000 then 1 / 1000000
  else heronStep q (heronStep q (heronStep q (heronStep q (sqrtSeed q))))

lemma sqrtUp_nonneg (q : ℚ) : 0 ≤ sqrtUp q := by
  dsimp [sqrtUp]
  split_ifs with hq hq_tiny
  · exact le_rfl
  · norm_num
  · have hq0 : 0 < q := lt_of_not_ge hq
    exact (heronStep_pos hq0 (heronStep_pos hq0
      (heronStep_pos hq0 (heronStep_pos hq0 (sqrtSeed_pos q))))).le

lemma norm_le_sqrtUp (re im : ℚ) :
    ‖(re : ℂ) + (im : ℂ) * Complex.I‖ ≤ (sqrtUp (re ^ 2 + im ^ 2) : ℝ) := by
  set q : ℚ := re ^ 2 + im ^ 2
  have hq_nn : 0 ≤ q := by positivity
  have hsq_real : ‖(re : ℂ) + (im : ℂ) * Complex.I‖ ^ 2 = (q : ℝ) := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [q, sq]
  dsimp [sqrtUp]
  split_ifs with hq0 hq_tiny
  · have hq_eq : q = 0 := le_antisymm hq0 hq_nn
    rw [hq_eq, Rat.cast_zero] at hsq_real
    have hnorm0 : ‖(re : ℂ) + (im : ℂ) * Complex.I‖ = 0 := by
      nlinarith [norm_nonneg ((re : ℂ) + (im : ℂ) * Complex.I)]
    simp [hnorm0]
  · have hq_sq : q ≤ (1 / 1000000 : ℚ) ^ 2 := by norm_num at hq_tiny ⊢; exact hq_tiny
    have hq_real : (q : ℝ) ≤ ((1 / 1000000 : ℚ) : ℝ) ^ 2 := by exact_mod_cast hq_sq
    have hpos : (0 : ℝ) ≤ ((1 / 1000000 : ℚ) : ℝ) := by norm_num
    nlinarith [norm_nonneg ((re : ℂ) + (im : ℂ) * Complex.I)]
  · have hq_pos : 0 < q := lt_of_not_ge hq0
    set s3 : ℚ := heronStep q (heronStep q (heronStep q (sqrtSeed q)))
    have hs3_pos : 0 < s3 :=
      heronStep_pos hq_pos (heronStep_pos hq_pos (heronStep_pos hq_pos (sqrtSeed_pos q)))
    have hq_le_sq : q ≤ (heronStep q s3) ^ 2 := le_sq_heronStep hq_nn hs3_pos
    have hq_le_real : (q : ℝ) ≤ ((heronStep q s3 : ℚ) : ℝ) ^ 2 := by exact_mod_cast hq_le_sq
    have hs4_nn : (0 : ℝ) ≤ ((heronStep q s3 : ℚ) : ℝ) := by
      exact_mod_cast (heronStep_pos hq_pos hs3_pos).le
    nlinarith [norm_nonneg ((re : ℂ) + (im : ℂ) * Complex.I)]

/-- Outward rounding of a rational disk to keep center denominators bounded by `10^6`. -/
def CBall.round (b : CBall) : CBall :=
  let r2 := truncRat b.re
  let i2 := truncRat b.im
  let err := abs (b.re - r2) + abs (b.im - i2)
  ⟨r2, i2, ceilRat (b.rad + err)⟩

lemma CBall.mem_round {b : CBall} {z : ℂ} (hz : b.mem z) : b.round.mem z := by
  dsimp [CBall.mem, CBall.round, CBall.center] at hz ⊢
  set r2 := truncRat b.re
  set i2 := truncRat b.im
  have hdiff : ((b.re : ℂ) + (b.im : ℂ) * Complex.I) - ((r2 : ℂ) + (i2 : ℂ) * Complex.I) =
      (((b.re - r2 : ℚ) : ℝ) : ℂ) + (((b.im - i2 : ℚ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have hcdiff : ‖((b.re : ℂ) + (b.im : ℂ) * Complex.I) - ((r2 : ℂ) + (i2 : ℂ) * Complex.I)‖ ≤
      ((abs (b.re - r2) + abs (b.im - i2) : ℚ) : ℝ) := by
    rw [hdiff]
    calc ‖(((b.re - r2 : ℚ) : ℝ) : ℂ) + (((b.im - i2 : ℚ) : ℝ) : ℂ) * Complex.I‖
        ≤ ‖(((b.re - r2 : ℚ) : ℝ) : ℂ)‖ + ‖(((b.im - i2 : ℚ) : ℝ) : ℂ) * Complex.I‖ :=
          norm_add_le _ _
      _ = |((b.re - r2 : ℚ) : ℝ)| + |((b.im - i2 : ℚ) : ℝ)| := by
          rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs]
      _ = ((abs (b.re - r2) + abs (b.im - i2) : ℚ) : ℝ) := by
          rw [Rat.cast_add, Rat.cast_abs, Rat.cast_abs, Rat.cast_sub, Rat.cast_sub]
  have hceil : (b.rad : ℝ) + ((abs (b.re - r2) + abs (b.im - i2) : ℚ) : ℝ) ≤
      (ceilRat (b.rad + (abs (b.re - r2) + abs (b.im - i2))) : ℝ) := by
    have h0 := le_ceilRat (b.rad + (abs (b.re - r2) + abs (b.im - i2)))
    have h1 : ((b.rad + (abs (b.re - r2) + abs (b.im - i2)) : ℚ) : ℝ) ≤
        (ceilRat (b.rad + (abs (b.re - r2) + abs (b.im - i2))) : ℝ) := by exact_mod_cast h0
    rwa [Rat.cast_add] at h1
  have hsplit : z - ((r2 : ℂ) + (i2 : ℂ) * Complex.I) =
      (z - ((b.re : ℂ) + (b.im : ℂ) * Complex.I)) +
      (((b.re : ℂ) + (b.im : ℂ) * Complex.I) - ((r2 : ℂ) + (i2 : ℂ) * Complex.I)) := by ring
  rw [hsplit]
  calc ‖(z - ((b.re : ℂ) + (b.im : ℂ) * Complex.I)) +
          (((b.re : ℂ) + (b.im : ℂ) * Complex.I) - ((r2 : ℂ) + (i2 : ℂ) * Complex.I))‖
      ≤ ‖z - ((b.re : ℂ) + (b.im : ℂ) * Complex.I)‖ +
        ‖((b.re : ℂ) + (b.im : ℂ) * Complex.I) - ((r2 : ℂ) + (i2 : ℂ) * Complex.I)‖ :=
        norm_add_le _ _
    _ ≤ (b.rad : ℝ) + ((abs (b.re - r2) + abs (b.im - i2) : ℚ) : ℝ) := add_le_add hz hcdiff
    _ ≤ (ceilRat (b.rad + (abs (b.re - r2) + abs (b.im - i2))) : ℝ) := hceil

/-- Minkowski sum of two rational disks. -/
def CBall.add (a b : CBall) : CBall :=
  ⟨a.re + b.re, a.im + b.im, a.rad + b.rad⟩

/-- Minkowski difference of two rational disks. -/
def CBall.sub (a b : CBall) : CBall :=
  ⟨a.re - b.re, a.im - b.im, a.rad + b.rad⟩

/-- Rational scalar multiplication of a rational disk. -/
def CBall.smulRat (q : ℚ) (a : CBall) : CBall :=
  ⟨q * a.re, q * a.im, abs q * a.rad⟩

/-- Outward-rounded complex disk product of two rational disks. -/
def CBall.mul (a b : CBall) : CBall :=
  let c1 := sqrtUp (a.re ^ 2 + a.im ^ 2)
  let c2 := sqrtUp (b.re ^ 2 + b.im ^ 2)
  CBall.round ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re,
    c1 * b.rad + c2 * a.rad + a.rad * b.rad⟩

lemma CBall.mem_add {a b : CBall} {z w : ℂ} (hz : a.mem z) (hw : b.mem w) :
    (a.add b).mem (z + w) := by
  dsimp [CBall.mem, CBall.add, CBall.center] at hz hw ⊢
  have hsplit : z + w - (((a.re + b.re : ℚ) : ℂ) + ((a.im + b.im : ℚ) : ℂ) * Complex.I) =
      (z - ((a.re : ℂ) + (a.im : ℂ) * Complex.I)) +
      (w - ((b.re : ℂ) + (b.im : ℂ) * Complex.I)) := by push_cast; ring
  rw [hsplit]; push_cast
  exact (norm_add_le _ _).trans (add_le_add hz hw)

lemma CBall.mem_sub {a b : CBall} {z w : ℂ} (hz : a.mem z) (hw : b.mem w) :
    (a.sub b).mem (z - w) := by
  dsimp [CBall.mem, CBall.sub, CBall.center] at hz hw ⊢
  have hsplit : z - w - (((a.re - b.re : ℚ) : ℂ) + ((a.im - b.im : ℚ) : ℂ) * Complex.I) =
      (z - ((a.re : ℂ) + (a.im : ℂ) * Complex.I)) -
      (w - ((b.re : ℂ) + (b.im : ℂ) * Complex.I)) := by push_cast; ring
  rw [hsplit]; push_cast
  exact (norm_sub_le _ _).trans (add_le_add hz hw)

lemma CBall.mem_ball_add {a : CBall} {z w : ℂ} {r : ℚ}
    (hz : a.mem z) (hw : ‖w‖ ≤ (r : ℝ)) :
    (a.add ⟨0, 0, r⟩).mem (z + w) := by
  refine CBall.mem_add hz ?_
  dsimp [CBall.mem, CBall.center]; simpa using hw

lemma CBall.mem_smulRat {q : ℚ} {a : CBall} {z : ℂ} (hz : a.mem z) :
    (a.smulRat q).mem ((q : ℂ) * z) := by
  dsimp [CBall.mem, CBall.smulRat, CBall.center] at hz ⊢
  have hsplit : (q : ℂ) * z - (((q * a.re : ℚ) : ℂ) + ((q * a.im : ℚ) : ℂ) * Complex.I) =
      (q : ℂ) * (z - ((a.re : ℂ) + (a.im : ℂ) * Complex.I)) := by push_cast; ring
  rw [hsplit, norm_mul, Complex.norm_ratCast]; push_cast
  exact mul_le_mul_of_nonneg_left hz (abs_nonneg _)

lemma CBall.mem_mul {a b : CBall} {z w : ℂ} (hz : a.mem z) (hw : b.mem w) :
    (a.mul b).mem (z * w) := by
  refine CBall.mem_round ?_
  dsimp [CBall.mem, CBall.center] at hz hw ⊢
  have hr1 : 0 ≤ (a.rad : ℝ) := (norm_nonneg _).trans hz
  have hr2 : 0 ≤ (b.rad : ℝ) := (norm_nonneg _).trans hw
  have hc1 := norm_le_sqrtUp a.re a.im
  have hc2 := norm_le_sqrtUp b.re b.im
  have hsplit : z * w -
      (((a.re * b.re - a.im * b.im : ℚ) : ℂ) +
        ((a.re * b.im + a.im * b.re : ℚ) : ℂ) * Complex.I) =
      ((a.re : ℂ) + (a.im : ℂ) * Complex.I) * (w - ((b.re : ℂ) + (b.im : ℂ) * Complex.I)) +
      (z - ((a.re : ℂ) + (a.im : ℂ) * Complex.I)) * ((b.re : ℂ) + (b.im : ℂ) * Complex.I) +
      (z - ((a.re : ℂ) + (a.im : ℂ) * Complex.I)) *
        (w - ((b.re : ℂ) + (b.im : ℂ) * Complex.I)) := by
    push_cast
    calc z * w - (↑a.re * ↑b.re - ↑a.im * ↑b.im + (↑a.re * ↑b.im + ↑a.im * ↑b.re) * Complex.I)
        = (↑a.re + ↑a.im * Complex.I) * (w - (↑b.re + ↑b.im * Complex.I)) +
          (z - (↑a.re + ↑a.im * Complex.I)) * (↑b.re + ↑b.im * Complex.I) +
          (z - (↑a.re + ↑a.im * Complex.I)) * (w - (↑b.re + ↑b.im * Complex.I)) +
          (↑a.im * ↑b.im) * (Complex.I * Complex.I + 1) := by ring
      _ = _ := by rw [Complex.I_mul_I]; ring
  rw [hsplit]; push_cast
  calc ‖((a.re : ℂ) + (a.im : ℂ) * Complex.I) * (w - ((b.re : ℂ) + (b.im : ℂ) * Complex.I)) +
          (z - ((a.re : ℂ) + (a.im : ℂ) * Complex.I)) * ((b.re : ℂ) + (b.im : ℂ) * Complex.I) +
          (z - ((a.re : ℂ) + (a.im : ℂ) * Complex.I)) *
            (w - ((b.re : ℂ) + (b.im : ℂ) * Complex.I))‖
      ≤ ‖((a.re : ℂ) + (a.im : ℂ) * Complex.I) * (w - ((b.re : ℂ) + (b.im : ℂ) * Complex.I)) +
          (z - ((a.re : ℂ) + (a.im : ℂ) * Complex.I)) * ((b.re : ℂ) + (b.im : ℂ) * Complex.I)‖ +
        ‖(z - ((a.re : ℂ) + (a.im : ℂ) * Complex.I)) *
          (w - ((b.re : ℂ) + (b.im : ℂ) * Complex.I))‖ :=
        norm_add_le _ _
    _ ≤ ‖((a.re : ℂ) + (a.im : ℂ) * Complex.I) * (w - ((b.re : ℂ) + (b.im : ℂ) * Complex.I))‖ +
        ‖(z - ((a.re : ℂ) + (a.im : ℂ) * Complex.I)) * ((b.re : ℂ) + (b.im : ℂ) * Complex.I)‖ +
        ‖(z - ((a.re : ℂ) + (a.im : ℂ) * Complex.I)) *
          (w - ((b.re : ℂ) + (b.im : ℂ) * Complex.I))‖ :=
        add_le_add_left (norm_add_le _ _) _
    _ = ‖(a.re : ℂ) + (a.im : ℂ) * Complex.I‖ * ‖w - ((b.re : ℂ) + (b.im : ℂ) * Complex.I)‖ +
        ‖z - ((a.re : ℂ) + (a.im : ℂ) * Complex.I)‖ * ‖(b.re : ℂ) + (b.im : ℂ) * Complex.I‖ +
        ‖z - ((a.re : ℂ) + (a.im : ℂ) * Complex.I)‖ *
          ‖w - ((b.re : ℂ) + (b.im : ℂ) * Complex.I)‖ := by
        rw [norm_mul, norm_mul, norm_mul]
    _ ≤ (sqrtUp (a.re ^ 2 + a.im ^ 2) : ℝ) * (b.rad : ℝ) +
        (sqrtUp (b.re ^ 2 + b.im ^ 2) : ℝ) * (a.rad : ℝ) +
        (a.rad : ℝ) * (b.rad : ℝ) := by
        have h1 := mul_le_mul hc1 hw (norm_nonneg _) ((norm_nonneg _).trans hc1)
        have h2 := mul_le_mul hz hc2 (norm_nonneg _) ((norm_nonneg _).trans hz)
        have h3 := mul_le_mul hz hw (norm_nonneg _) ((norm_nonneg _).trans hz)
        linarith

/-- Rational enclosure of `√5`. -/
lemma sqrt_five_bounds :
    ((22360679 / 10000000 : ℚ) : ℝ) < √5 ∧ √5 < ((22360680 / 10000000 : ℚ) : ℝ) := by
  have hs : 0 ≤ √5 := Real.sqrt_nonneg 5
  have hsq : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  push_cast
  constructor <;> nlinarith

/-- Rational enclosure of `beta = (1 + √5) / 2`. -/
lemma beta_bounds :
    ((16180335 / 10000000 : ℚ) : ℝ) < beta ∧ beta < ((1618034 / 1000000 : ℚ) : ℝ) := by
  obtain ⟨hlo, hhi⟩ := sqrt_five_bounds
  have hb : beta = (1 + √5) / 2 := rfl
  push_cast at hlo hhi ⊢
  constructor <;> linarith

/-- Rational Taylor bounds for `Real.exp q` on `0 ≤ q ≤ 3` via `(exp (q / 4)) ^ 4`. -/
lemma exp_rat_bounds {q : ℚ} (hq0 : 0 ≤ q) (hq1 : q ≤ 3) :
    let u : ℚ := q / 4
    let S : ℚ := ∑ k ∈ Finset.range 8, u ^ k / (Nat.factorial k : ℚ)
    let R : ℚ := u ^ 8 * 9 / (Nat.factorial 8 * 8 : ℚ)
    ((S ^ 4 : ℚ) : ℝ) ≤ Real.exp (q : ℝ) ∧ Real.exp (q : ℝ) ≤ (((S + R) ^ 4 : ℚ) : ℝ) := by
  dsimp only
  have hu0 : (0 : ℝ) ≤ ((q / 4 : ℚ) : ℝ) := by exact_mod_cast div_nonneg hq0 (by norm_num)
  have hu1 : ((q / 4 : ℚ) : ℝ) ≤ 1 := by
    exact_mod_cast show q / 4 ≤ 1 by linarith
  have hlo_u : ((∑ k ∈ Finset.range 8, (q / 4) ^ k / (Nat.factorial k : ℚ) : ℚ) : ℝ) ≤
      Real.exp ((q / 4 : ℚ) : ℝ) := by
    simpa using Real.sum_le_exp_of_nonneg hu0 8
  have hhi_u : Real.exp ((q / 4 : ℚ) : ℝ) ≤
      (((∑ k ∈ Finset.range 8, (q / 4) ^ k / (Nat.factorial k : ℚ)) +
        ((q / 4) ^ 8 * 9 / (Nat.factorial 8 * 8 : ℚ)) : ℚ) : ℝ) := by
    have hb := Real.exp_bound' hu0 hu1 (by norm_num : 0 < 8)
    push_cast at hb ⊢
    have hrew : ((q : ℝ) / 4) ^ 8 * ((8 : ℝ) + 1) / ((Nat.factorial 8 : ℝ) * 8) =
        ((q : ℝ) / 4) ^ 8 * 9 / ((Nat.factorial 8 : ℝ) * 8) := by ring
    rw [hrew] at hb
    exact hb
  have hexp4 : Real.exp (q : ℝ) = (Real.exp ((q / 4 : ℚ) : ℝ)) ^ 4 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hsum_nn :
      (0 : ℝ) ≤ ((∑ k ∈ Finset.range 8, (q / 4) ^ k / (Nat.factorial k : ℚ) : ℚ) : ℝ) := by
    exact_mod_cast Finset.sum_nonneg (fun _ _ ↦ by positivity)
  rw [hexp4]
  push_cast at hlo_u hhi_u hsum_nn ⊢
  exact ⟨pow_le_pow_left₀ hsum_nn hlo_u 4, pow_le_pow_left₀ (Real.exp_pos _).le hhi_u 4⟩

/-- Rational enclosure of `Real.log y` deduced from `exp_rat_bounds`. -/
lemma log_bounds_of_exp {y : ℝ} (hy : 0 < y) {lo hi : ℚ}
    (hlo0 : 0 ≤ lo) (hlo3 : lo ≤ 3) (hhi0 : 0 ≤ hi) (hhi3 : hi ≤ 3)
    (h1 :
      let u : ℚ := lo / 4
      let S : ℚ := ∑ k ∈ Finset.range 8, u ^ k / (Nat.factorial k : ℚ)
      let R : ℚ := u ^ 8 * 9 / (Nat.factorial 8 * 8 : ℚ)
      (((S + R) ^ 4 : ℚ) : ℝ) ≤ y)
    (h2 :
      let u : ℚ := hi / 4
      let S : ℚ := ∑ k ∈ Finset.range 8, u ^ k / (Nat.factorial k : ℚ)
      y ≤ ((S ^ 4 : ℚ) : ℝ)) :
    (lo : ℝ) ≤ Real.log y ∧ Real.log y ≤ (hi : ℝ) := by
  have hlo_e := (exp_rat_bounds hlo0 hlo3).2.trans h1
  have hhi_e := h2.trans (exp_rat_bounds hhi0 hhi3).1
  exact ⟨(Real.le_log_iff_exp_le hy).mpr hlo_e, (Real.log_le_iff_le_exp hy).mpr hhi_e⟩

/-- Rational enclosure of `Real.log beta`. -/
lemma log_beta_bounds :
    ((4812 / 10000 : ℚ) : ℝ) ≤ Real.log beta ∧ Real.log beta ≤ ((4813 / 10000 : ℚ) : ℝ) := by
  obtain ⟨hblo, hbhi⟩ := beta_bounds
  refine log_bounds_of_exp beta_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_
  · exact le_trans (by norm_num) hblo.le
  · exact le_trans hbhi.le (by norm_num)

/-- Rational enclosure of `Real.pi / Real.log beta`. -/
lemma theta_im_bounds :
    ((6527 / 1000 : ℚ) : ℝ) ≤ Real.pi / Real.log beta ∧
      Real.pi / Real.log beta ≤ ((6530 / 1000 : ℚ) : ℝ) := by
  obtain ⟨hllo, hlhi⟩ := log_beta_bounds
  have hp1 : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hp2 : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have hll_pos : (0 : ℝ) < ((4812 / 10000 : ℚ) : ℝ) := by norm_num
  have hlog_pos : 0 < Real.log beta := lt_of_lt_of_le hll_pos hllo
  push_cast at hllo hlhi ⊢
  constructor
  · rw [le_div_iff₀ hlog_pos]; nlinarith
  · rw [div_le_iff₀ hlog_pos]; nlinarith

/-- Rational interval table for `delta 1` through `delta 20`. -/
def deltaRat (n : ℕ) : ℚ × ℚ :=
  match n with
  | 0 => (1170820 / 1000000, 1170821 / 1000000)
  | 1 => (1894427 / 1000000, 1894428 / 1000000)
  | 2 => (3065247 / 1000000, 3065248 / 1000000)
  | 3 => (4236067 / 1000000, 4236069 / 1000000)
  | 4 => (4959674 / 1000000, 4959675 / 1000000)
  | 5 => (6130495 / 1000000, 6130496 / 1000000)
  | 6 => (6854101 / 1000000, 6854103 / 1000000)
  | 7 => (8024922 / 1000000, 8024923 / 1000000)
  | 8 => (9195742 / 1000000, 9195743 / 1000000)
  | 9 => (9919349 / 1000000, 9919350 / 1000000)
  | 10 => (1109016 / 100000, 1109018 / 100000)
  | 11 => (1226098 / 100000, 1226101 / 100000)
  | 12 => (1298459 / 100000, 1298461 / 100000)
  | 13 => (1415541 / 100000, 1415544 / 100000)
  | 14 => (1487901 / 100000, 1487905 / 100000)
  | 15 => (1604983 / 100000, 1604986 / 100000)
  | 16 => (1722065 / 100000, 1722069 / 100000)
  | 17 => (1794425 / 100000, 1794429 / 100000)
  | 18 => (1911507 / 100000, 1911512 / 100000)
  | _ => (1983867 / 100000, 1983874 / 100000)

/-- Positivity of the rational interval endpoints `deltaRat n` for `n < 20`. -/
lemma deltaRat_pos_lt_twenty {n : ℕ} (hn : n < 20) :
    (0 : ℚ) < (deltaRat n).1 ∧ (0 : ℚ) < (deltaRat n).2 := by
  interval_cases n <;> (dsimp [deltaRat]; norm_num)

/-- Explicit rational interval for `delta 1` (`n = 0`). -/
lemma deltaRat_zero_eq : deltaRat 0 = (1170820 / 1000000, 1170821 / 1000000) := rfl

private lemma tau0_two_eq : tau0 2 = 3 := by
  rw [tau0_succ_eq (by decide), tau0_one, zeckSuffixClass_two]; rfl

private lemma tau0_three_eq : tau0 3 = 5 := by
  rw [tau0_succ_eq (by decide), tau0_two_eq, zeckSuffixClass_three]; rfl

private lemma zeckSuffixClass_four_eq : zeckSuffixClass 4 = 0 :=
  zeckSuffixClass_succ_of_eq_two (by decide) zeckSuffixClass_three

private lemma zeckSuffixClass_five_eq : zeckSuffixClass 5 = 1 :=
  zeckSuffixClass_succ_of_eq_zero (by decide) zeckSuffixClass_four_eq

private lemma zeckSuffixClass_six_eq : zeckSuffixClass 6 = 0 := by
  have h6 : 6 = tau1 3 := by rw [tau1_eq_tau0_add_one, tau0_three_eq]
  have hmem : tau1 3 ∈ tau1 '' {n : ℕ | 1 ≤ n ∧ (zeckSuffixClass n = 1 ∨ zeckSuffixClass n = 2)} :=
    ⟨3, ⟨by decide, Or.inr zeckSuffixClass_three⟩, rfl⟩
  rw [tau1_image_one_or_two, ← h6] at hmem
  exact hmem.2

private lemma tau0_four_eq : tau0 4 = 7 := by
  rw [tau0_succ_eq (by decide), tau0_three_eq, zeckSuffixClass_four_eq]; rfl

private lemma tau0_five_eq : tau0 5 = 8 := by
  rw [tau0_succ_eq (by decide), tau0_four_eq, zeckSuffixClass_five_eq]; rfl

private lemma tau0_six_eq : tau0 6 = 10 := by
  rw [tau0_succ_eq (by decide), tau0_five_eq, zeckSuffixClass_six_eq]; rfl

private lemma zeckSuffixClass_seven_eq : zeckSuffixClass 7 = 1 :=
  zeckSuffixClass_succ_of_eq_zero (by decide) zeckSuffixClass_six_eq

private lemma zeckSuffixClass_nine_eq : zeckSuffixClass 9 = 0 := by
  have h9 : 9 = tau1 5 := by rw [tau1_eq_tau0_add_one, tau0_five_eq]
  have hmem : tau1 5 ∈ tau1 '' {n : ℕ | 1 ≤ n ∧ (zeckSuffixClass n = 1 ∨ zeckSuffixClass n = 2)} :=
    ⟨5, ⟨by decide, Or.inl zeckSuffixClass_five_eq⟩, rfl⟩
  rw [tau1_image_one_or_two, ← h9] at hmem
  exact hmem.2

private lemma zeckSuffixClass_eight_eq : zeckSuffixClass 8 = 2 := by
  rcases zeckSuffixClass_succ_of_eq_one (by decide) zeckSuffixClass_seven_eq with h2 | h0
  · exact h2
  · have := zeckSuffixClass_succ_of_eq_zero (by decide) h0
    rw [zeckSuffixClass_nine_eq] at this; omega

private lemma zeckSuffixClass_ten_eq : zeckSuffixClass 10 = 1 :=
  zeckSuffixClass_succ_of_eq_zero (by decide) zeckSuffixClass_nine_eq

private lemma zeckSuffixClass_eleven_eq : zeckSuffixClass 11 = 2 := by
  have h11 : 11 = (tau0^[2 * 1]) 4 := by
    dsimp [Function.iterate_succ, Function.iterate_zero]
    rw [tau0_four_eq, tau0_succ_eq (by decide : 1 ≤ 6), tau0_six_eq, zeckSuffixClass_seven_eq]
    rfl
  rw [h11]
  exact zeckSuffixClass_iterate_tau0_even (by decide) (by decide) zeckSuffixClass_four_eq

private lemma zeckSuffixClass_twelve_eq : zeckSuffixClass 12 = 0 :=
  zeckSuffixClass_succ_of_eq_two (by decide) zeckSuffixClass_eleven_eq

private lemma tau0_seven_eq : tau0 7 = 11 := by
  rw [tau0_succ_eq (by decide), tau0_six_eq, zeckSuffixClass_seven_eq]; rfl

private lemma tau0_eight_eq : tau0 8 = 13 := by
  rw [tau0_succ_eq (by decide), tau0_seven_eq, zeckSuffixClass_eight_eq]; rfl

private lemma tau0_nine_eq : tau0 9 = 15 := by
  rw [tau0_succ_eq (by decide), tau0_eight_eq, zeckSuffixClass_nine_eq]; rfl

private lemma tau0_ten_eq : tau0 10 = 16 := by
  rw [tau0_succ_eq (by decide), tau0_nine_eq, zeckSuffixClass_ten_eq]; rfl

private lemma tau0_eleven_eq : tau0 11 = 18 := by
  rw [tau0_succ_eq (by decide), tau0_ten_eq, zeckSuffixClass_eleven_eq]; rfl

private lemma tau0_twelve_eq : tau0 12 = 20 := by
  rw [tau0_succ_eq (by decide), tau0_eleven_eq, zeckSuffixClass_twelve_eq]; rfl

private lemma delta_three_eq : delta 3 = beta ^ 4 / √5 := by
  have hd := delta_tau0 2; rw [tau0_two_eq, delta_two] at hd; rw [hd]; ring

private lemma delta_four_eq : delta 4 = (beta ^ 4 + beta ^ 2) / √5 := by
  have h4 : tau1 2 = 4 := by rw [tau1_eq_tau0_add_one, tau0_two_eq]
  have hd := delta_tau1 2; rw [h4, delta_two] at hd; rw [hd]; ring

private lemma delta_five_eq : delta 5 = beta ^ 5 / √5 := by
  have hd := delta_tau0 3; rw [tau0_three_eq, delta_three_eq] at hd; rw [hd]; ring

private lemma delta_six_eq : delta 6 = (beta ^ 5 + beta ^ 2) / √5 := by
  have h6 : tau1 3 = 6 := by rw [tau1_eq_tau0_add_one, tau0_three_eq]
  have hd := delta_tau1 3; rw [h6, delta_three_eq] at hd; rw [hd]; ring

private lemma delta_seven_eq : delta 7 = (beta ^ 5 + beta ^ 3) / √5 := by
  have hd := delta_tau0 4; rw [tau0_four_eq, delta_four_eq] at hd; rw [hd]; ring

private lemma delta_eight_eq : delta 8 = beta ^ 6 / √5 := by
  have hd := delta_tau0 5; rw [tau0_five_eq, delta_five_eq] at hd; rw [hd]; ring

private lemma delta_nine_eq : delta 9 = (beta ^ 6 + beta ^ 2) / √5 := by
  have h9 : tau1 5 = 9 := by rw [tau1_eq_tau0_add_one, tau0_five_eq]
  have hd := delta_tau1 5; rw [h9, delta_five_eq] at hd; rw [hd]; ring

private lemma delta_ten_eq : delta 10 = (beta ^ 6 + beta ^ 3) / √5 := by
  have hd := delta_tau0 6; rw [tau0_six_eq, delta_six_eq] at hd; rw [hd]; ring

private lemma delta_bounds_lt_ten :
    ∀ n < 10, ((deltaRat n).1 : ℝ) ≤ delta (n + 1) ∧ delta (n + 1) ≤ ((deltaRat n).2 : ℝ) := by
  obtain ⟨hslo, hshi⟩ := sqrt_five_bounds
  have hs5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs3 : √5 ^ 3 = 5 * √5 := by
    calc √5 ^ 3 = √5 ^ 2 * √5 := by ring
      _ = 5 * √5 := by rw [hs5]
  have hs4 : √5 ^ 4 = 25 := by
    calc √5 ^ 4 = (√5 ^ 2) ^ 2 := by ring
      _ = 25 := by rw [hs5]; norm_num
  have hs5p : √5 ^ 5 = 25 * √5 := by
    calc √5 ^ 5 = √5 ^ 4 * √5 := by ring
      _ = 25 * √5 := by rw [hs4]
  have hs6 : √5 ^ 6 = 125 := by
    calc √5 ^ 6 = (√5 ^ 2) ^ 3 := by ring
      _ = 125 := by rw [hs5]; norm_num
  have hs_pos : 0 < √5 := Real.sqrt_pos.mpr (by norm_num)
  have hb : beta = (1 + √5) / 2 := rfl
  push_cast at hslo hshi
  intro n hn
  interval_cases n
  · dsimp [deltaRat]; rw [delta_one, hb]; push_cast
    constructor <;> [rw [le_div_iff₀ hs_pos]; rw [div_le_iff₀ hs_pos]] <;>
      (ring_nf; rw [hs5]; linarith)
  · dsimp [deltaRat]; rw [delta_two, hb]; push_cast
    constructor <;> [rw [le_div_iff₀ hs_pos]; rw [div_le_iff₀ hs_pos]] <;>
      (ring_nf; rw [hs5, hs3]; linarith)
  · dsimp [deltaRat]; rw [delta_three_eq, hb]; push_cast
    constructor <;> [rw [le_div_iff₀ hs_pos]; rw [div_le_iff₀ hs_pos]] <;>
      (ring_nf; rw [hs5, hs3, hs4]; linarith)
  · dsimp [deltaRat]; rw [delta_four_eq, hb]; push_cast
    constructor <;> [rw [le_div_iff₀ hs_pos]; rw [div_le_iff₀ hs_pos]] <;>
      (ring_nf; rw [hs5, hs3, hs4]; linarith)
  · dsimp [deltaRat]; rw [delta_five_eq, hb]; push_cast
    constructor <;> [rw [le_div_iff₀ hs_pos]; rw [div_le_iff₀ hs_pos]] <;>
      (ring_nf; rw [hs5, hs3, hs4, hs5p]; linarith)
  · dsimp [deltaRat]; rw [delta_six_eq, hb]; push_cast
    constructor <;> [rw [le_div_iff₀ hs_pos]; rw [div_le_iff₀ hs_pos]] <;>
      (ring_nf; rw [hs5, hs3, hs4, hs5p]; linarith)
  · dsimp [deltaRat]; rw [delta_seven_eq, hb]; push_cast
    constructor <;> [rw [le_div_iff₀ hs_pos]; rw [div_le_iff₀ hs_pos]] <;>
      (ring_nf; rw [hs5, hs3, hs4, hs5p]; linarith)
  · dsimp [deltaRat]; rw [delta_eight_eq, hb]; push_cast
    constructor <;> [rw [le_div_iff₀ hs_pos]; rw [div_le_iff₀ hs_pos]] <;>
      (ring_nf; rw [hs5, hs3, hs4, hs5p, hs6]; linarith)
  · dsimp [deltaRat]; rw [delta_nine_eq, hb]; push_cast
    constructor <;> [rw [le_div_iff₀ hs_pos]; rw [div_le_iff₀ hs_pos]] <;>
      (ring_nf; rw [hs5, hs3, hs4, hs5p, hs6]; linarith)
  · dsimp [deltaRat]; rw [delta_ten_eq, hb]; push_cast
    constructor <;> [rw [le_div_iff₀ hs_pos]; rw [div_le_iff₀ hs_pos]] <;>
      (ring_nf; rw [hs5, hs3, hs4, hs5p, hs6]; linarith)

private lemma mul_interval_le {a b loA hiA loB hiB loOut hiOut : ℝ}
    (ha1 : loA ≤ a) (ha2 : a ≤ hiA) (hb1 : loB ≤ b) (hb2 : b ≤ hiB)
    (hloA0 : 0 ≤ loA) (hloB0 : 0 ≤ loB)
    (h1 : loOut ≤ loA * loB) (h2 : hiA * hiB ≤ hiOut) :
    loOut ≤ a * b ∧ a * b ≤ hiOut :=
  ⟨h1.trans (mul_le_mul ha1 hb1 hloB0 (hloA0.trans ha1)),
   (mul_le_mul ha2 hb2 (hloB0.trans hb1) (hloA0.trans (ha1.trans ha2))).trans h2⟩

/-- Verified rational bounds on `delta (n + 1)` for `0 ≤ n < 20`. -/
lemma delta_bounds_lt_twenty :
    ∀ n < 20, ((deltaRat n).1 : ℝ) ≤ delta (n + 1) ∧ delta (n + 1) ≤ ((deltaRat n).2 : ℝ) := by
  obtain ⟨hblo, hbhi⟩ := beta_bounds
  obtain ⟨hd1lo, hd1hi⟩ := delta_bounds_lt_ten 0 (by decide)
  obtain ⟨hd7lo, hd7hi⟩ := delta_bounds_lt_ten 6 (by decide)
  obtain ⟨hd8lo, hd8hi⟩ := delta_bounds_lt_ten 7 (by decide)
  obtain ⟨hd9lo, hd9hi⟩ := delta_bounds_lt_ten 8 (by decide)
  obtain ⟨hd10lo, hd10hi⟩ := delta_bounds_lt_ten 9 (by decide)
  have hd1 : delta 1 = beta ^ 2 / √5 := delta_one
  dsimp [deltaRat] at hd1lo hd1hi hd7lo hd7hi hd8lo hd8hi hd9lo hd9hi hd10lo hd10hi
  push_cast at hblo hbhi hd1lo hd1hi hd7lo hd7hi hd8lo hd8hi hd9lo hd9hi hd10lo hd10hi
  intro n hn
  by_cases hn10 : n < 10
  · exact delta_bounds_lt_ten n hn10
  · have h11 : delta 11 = beta * delta 7 := by
      have := delta_tau0 7; rw [tau0_seven_eq] at this; exact this
    have h12 : delta 12 = beta * delta 7 + delta 1 := by
      have h := delta_tau1 7; rw [tau1_eq_tau0_add_one, tau0_seven_eq] at h; linarith
    have h13 : delta 13 = beta * delta 8 := by
      have := delta_tau0 8; rw [tau0_eight_eq] at this; exact this
    have h14 : delta 14 = beta * delta 8 + delta 1 := by
      have h := delta_tau1 8; rw [tau1_eq_tau0_add_one, tau0_eight_eq] at h; linarith
    have h15 : delta 15 = beta * delta 9 := by
      have := delta_tau0 9; rw [tau0_nine_eq] at this; exact this
    have h16 : delta 16 = beta * delta 10 := by
      have := delta_tau0 10; rw [tau0_ten_eq] at this; exact this
    have h17 : delta 17 = beta * delta 10 + delta 1 := by
      have h := delta_tau1 10; rw [tau1_eq_tau0_add_one, tau0_ten_eq] at h; linarith
    have h18 : delta 18 = beta * delta 11 := by
      have := delta_tau0 11; rw [tau0_eleven_eq] at this; exact this
    have h19 : delta 19 = beta * delta 11 + delta 1 := by
      have h := delta_tau1 11; rw [tau1_eq_tau0_add_one, tau0_eleven_eq] at h; linarith
    have h20 : delta 20 = beta * delta 12 := by
      have := delta_tau0 12; rw [tau0_twelve_eq] at this; exact this
    have hb11' : ((1109016 / 100000 : ℚ) : ℝ) ≤ delta 11 ∧
        delta 11 ≤ ((1109018 / 100000 : ℚ) : ℝ) := by
      rw [h11]; push_cast
      exact mul_interval_le hblo.le hbhi.le hd7lo hd7hi (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
    have hb12' : ((1226098 / 100000 : ℚ) : ℝ) ≤ delta 12 ∧
        delta 12 ≤ ((1226101 / 100000 : ℚ) : ℝ) := by
      rw [h12]; push_cast at hb11' ⊢
      constructor <;> linarith [h11 ▸ hb11'.1, h11 ▸ hb11'.2]
    interval_cases n
    · dsimp [deltaRat]; exact hb11'
    · dsimp [deltaRat]; exact hb12'
    · rw [h13]; dsimp [deltaRat]; push_cast
      exact mul_interval_le hblo.le hbhi.le hd8lo hd8hi (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
    · rw [h14]; dsimp [deltaRat]; push_cast
      have hm := mul_interval_le hblo.le hbhi.le hd8lo hd8hi (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (loOut := 1298459 / 100000) (hiOut := 1298461 / 100000)
      constructor <;> linarith [hm.1, hm.2]
    · rw [h15]; dsimp [deltaRat]; push_cast
      exact mul_interval_le hblo.le hbhi.le hd9lo hd9hi (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
    · rw [h16]; dsimp [deltaRat]; push_cast
      exact mul_interval_le hblo.le hbhi.le hd10lo hd10hi (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
    · rw [h17]; dsimp [deltaRat]; push_cast
      have hm := mul_interval_le hblo.le hbhi.le hd10lo hd10hi (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (loOut := 1604983 / 100000) (hiOut := 1604986 / 100000)
      constructor <;> linarith [hm.1, hm.2]
    · rw [h18]; dsimp [deltaRat]; push_cast at hb11' ⊢
      exact mul_interval_le hblo.le hbhi.le hb11'.1 hb11'.2 (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
    · rw [h19]; dsimp [deltaRat]; push_cast at hb11' ⊢
      have hm := mul_interval_le hblo.le hbhi.le hb11'.1 hb11'.2 (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (loOut := 1794425 / 100000) (hiOut := 1794429 / 100000)
      constructor <;> linarith [hm.1, hm.2]
    · rw [h20]; dsimp [deltaRat]; push_cast at hb12' ⊢
      exact mul_interval_le hblo.le hbhi.le hb12'.1 hb12'.2 (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)

/-- Rational interval table for `Real.log (delta 1)` through `Real.log (delta 20)`. -/
def logDeltaRat (n : ℕ) : ℚ × ℚ :=
  match n with
  | 0 => (1576 / 10000, 1578 / 10000)
  | 1 => (6388 / 10000, 6390 / 10000)
  | 2 => (11200 / 10000, 11202 / 10000)
  | 3 => (14435 / 10000, 14438 / 10000)
  | 4 => (16012 / 10000, 16015 / 10000)
  | 5 => (18132 / 10000, 18135 / 10000)
  | 6 => (19248 / 10000, 19251 / 10000)
  | 7 => (20825 / 10000, 20828 / 10000)
  | 8 => (22186 / 10000, 22190 / 10000)
  | 9 => (22944 / 10000, 22948 / 10000)
  | 10 => (24059 / 10000, 24062 / 10000)
  | 11 => (25063 / 10000, 25066 / 10000)
  | 12 => (25636 / 10000, 25639 / 10000)
  | 13 => (26499 / 10000, 26502 / 10000)
  | 14 => (26998 / 10000, 27001 / 10000)
  | 15 => (27755 / 10000, 27758 / 10000)
  | 16 => (28460 / 10000, 28463 / 10000)
  | 17 => (28871 / 10000, 28874 / 10000)
  | 18 => (29503 / 10000, 29506 / 10000)
  | _ => (29875 / 10000, 29878 / 10000)

/-- Positivity of the rational interval endpoints `logDeltaRat n` for `n < 20`. -/
lemma logDeltaRat_pos_lt_twenty {n : ℕ} (hn : n < 20) :
    (0 : ℚ) < (logDeltaRat n).1 ∧ (0 : ℚ) < (logDeltaRat n).2 := by
  interval_cases n <;> (dsimp [logDeltaRat]; norm_num)

/-- Verified rational bounds on `Real.log (delta (n + 1))` for `0 ≤ n < 20`. -/
lemma log_delta_bounds_lt_twenty :
    ∀ n < 20, ((logDeltaRat n).1 : ℝ) ≤ Real.log (delta (n + 1)) ∧
      Real.log (delta (n + 1)) ≤ ((logDeltaRat n).2 : ℝ) := by
  intro n hn
  obtain ⟨hdlo, hdhi⟩ := delta_bounds_lt_twenty n hn
  have hbounds :
      0 ≤ (logDeltaRat n).1 ∧ (logDeltaRat n).1 ≤ 3 ∧
      0 ≤ (logDeltaRat n).2 ∧ (logDeltaRat n).2 ≤ 3 ∧
      (let u := (logDeltaRat n).1 / 4
       let S := ∑ k ∈ Finset.range 8, u ^ k / (Nat.factorial k : ℚ)
       let R := u ^ 8 * 9 / (Nat.factorial 8 * 8 : ℚ)
       (S + R) ^ 4 ≤ (deltaRat n).1) ∧
      (let u := (logDeltaRat n).2 / 4
       let S := ∑ k ∈ Finset.range 8, u ^ k / (Nat.factorial k : ℚ)
       (deltaRat n).2 ≤ S ^ 4) := by
    interval_cases n <;>
      (dsimp [logDeltaRat, deltaRat]; norm_num [Finset.sum_range_succ, Nat.factorial])
  rcases hbounds with ⟨h1, h2, h3, h4, h5, h6⟩
  refine log_bounds_of_exp (delta_pos (Nat.succ_pos n)) h1 h2 h3 h4 ?_ ?_
  · exact le_trans (by exact_mod_cast h5) hdlo
  · exact le_trans hdhi (by exact_mod_cast h6)

/-- Taylor rational disk enclosure for `cos x + sin x * i` on `[xLo, xHi]`. -/
def cosSinSmallBall (xLo xHi : ℚ) : CBall :=
  let mid := (xLo + xHi) / 2
  let hw := (xHi - xLo) / 2
  let m := abs mid + hw
  ⟨1 - mid ^ 2 / 2, mid, ceilRat (hw + m ^ 2 / 2 + hw * m + m ^ 3 / 6)⟩

lemma cosSinSmallBall_spec {x : ℝ} {xLo xHi : ℚ}
    (hx1 : (xLo : ℝ) ≤ x) (hx2 : x ≤ (xHi : ℝ)) :
    (cosSinSmallBall xLo xHi).mem ((Real.cos x : ℂ) + (Real.sin x : ℂ) * Complex.I) := by
  dsimp [cosSinSmallBall, CBall.mem, CBall.center]
  set mid : ℚ := (xLo + xHi) / 2
  set hw : ℚ := (xHi - xLo) / 2
  set m : ℚ := abs mid + hw
  have hxm : |x - (mid : ℝ)| ≤ (hw : ℝ) := by
    rw [abs_le]; dsimp [mid, hw]; push_cast; constructor <;> linarith
  have hx_abs : |x| ≤ (m : ℝ) := by
    have htri : |x| ≤ |(mid : ℝ)| + |x - (mid : ℝ)| := by
      simpa [sub_add_cancel] using abs_add_le (mid : ℝ) (x - (mid : ℝ))
    dsimp [m]; push_cast; linarith
  have hcos_lo := Real.one_sub_sq_div_two_le_cos (x := x)
  have hcos_hi := Real.cos_le_one x
  have hsin_err := Real.abs_sub_sin_le x
  have hx_sq : x ^ 2 ≤ (m : ℝ) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx_abs 2
  have hmid_abs : |(mid : ℝ)| ≤ (m : ℝ) := by
    dsimp [m]; push_cast; linarith [abs_nonneg (x - (mid : ℝ))]
  have hxm_sum : |x + (mid : ℝ)| ≤ 2 * (m : ℝ) := by
    calc |x + (mid : ℝ)| ≤ |x| + |(mid : ℝ)| := abs_add_le _ _
      _ ≤ 2 * (m : ℝ) := by linarith
  have hsq_diff : |((mid : ℝ) ^ 2 - x ^ 2) / 2| ≤ (hw : ℝ) * (m : ℝ) := by
    have hfac : ((mid : ℝ) ^ 2 - x ^ 2) / 2 =
        -((x - (mid : ℝ)) * (x + (mid : ℝ))) / 2 := by ring
    rw [hfac, abs_div, abs_neg, abs_mul, Nat.abs_ofNat]
    have hmul : |x - (mid : ℝ)| * |x + (mid : ℝ)| ≤ (hw : ℝ) * (2 * (m : ℝ)) :=
      mul_le_mul hxm hxm_sum (abs_nonneg _) ((abs_nonneg _).trans hxm)
    linarith
  have hcos_diff :
      |Real.cos x - (1 - (mid : ℝ) ^ 2 / 2)| ≤ (m : ℝ) ^ 2 / 2 + (hw : ℝ) * (m : ℝ) := by
    have hdecomp : Real.cos x - (1 - (mid : ℝ) ^ 2 / 2) =
        (Real.cos x - (1 - x ^ 2 / 2)) + ((mid : ℝ) ^ 2 - x ^ 2) / 2 := by ring
    have h1 : |Real.cos x - (1 - x ^ 2 / 2)| ≤ (m : ℝ) ^ 2 / 2 := by
      rw [abs_le]; constructor <;> linarith [sq_nonneg x]
    rw [hdecomp]
    exact (abs_add_le _ _).trans (add_le_add h1 hsq_diff)
  have hx_cube : |x| ^ 3 ≤ (m : ℝ) ^ 3 :=
    pow_le_pow_left₀ (abs_nonneg _) hx_abs 3
  have hsin_diff : |Real.sin x - (mid : ℝ)| ≤ (hw : ℝ) + (m : ℝ) ^ 3 / 6 := by
    have hdecomp : Real.sin x - (mid : ℝ) = (Real.sin x - x) + (x - (mid : ℝ)) := by ring
    have h1 : |Real.sin x - x| ≤ (m : ℝ) ^ 3 / 6 := by
      have := abs_sub_comm x (Real.sin x)
      linarith
    rw [hdecomp]
    exact (abs_add_le _ _).trans (by linarith)
  have hsplit : ((Real.cos x : ℂ) + (Real.sin x : ℂ) * Complex.I) -
      (((1 - mid ^ 2 / 2 : ℚ) : ℂ) + (mid : ℂ) * Complex.I) =
      ((Real.cos x - (1 - (mid : ℝ) ^ 2 / 2) : ℝ) : ℂ) +
      ((Real.sin x - (mid : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have hceil : ((hw + m ^ 2 / 2 + hw * m + m ^ 3 / 6 : ℚ) : ℝ) ≤
      (ceilRat (hw + m ^ 2 / 2 + hw * m + m ^ 3 / 6) : ℝ) := by
    exact_mod_cast le_ceilRat _
  rw [hsplit]
  calc ‖((Real.cos x - (1 - (mid : ℝ) ^ 2 / 2) : ℝ) : ℂ) +
          ((Real.sin x - (mid : ℝ) : ℝ) : ℂ) * Complex.I‖
      ≤ ‖((Real.cos x - (1 - (mid : ℝ) ^ 2 / 2) : ℝ) : ℂ)‖ +
        ‖((Real.sin x - (mid : ℝ) : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
    _ = |Real.cos x - (1 - (mid : ℝ) ^ 2 / 2)| + |Real.sin x - (mid : ℝ)| := by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ (hw : ℝ) + (m : ℝ) ^ 2 / 2 + (hw : ℝ) * (m : ℝ) + (m : ℝ) ^ 3 / 6 := by linarith
    _ ≤ (ceilRat (hw + m ^ 2 / 2 + hw * m + m ^ 3 / 6) : ℝ) := by
        push_cast at hceil; exact hceil

/-- Double-angle disk step `b ↦ b * b` for `cos y + sin y * i`. -/
def doubleAngleBall (b : CBall) : CBall :=
  b.mul b

lemma doubleAngleBall_spec {y : ℝ} {b : CBall}
    (hb : b.mem ((Real.cos y : ℂ) + (Real.sin y : ℂ) * Complex.I)) :
    (doubleAngleBall b).mem ((Real.cos (2 * y) : ℂ) + (Real.sin (2 * y) : ℂ) * Complex.I) := by
  have heq : ((Real.cos (2 * y) : ℂ) + (Real.sin (2 * y) : ℂ) * Complex.I) =
      ((Real.cos y : ℂ) + (Real.sin y : ℂ) * Complex.I) *
      ((Real.cos y : ℂ) + (Real.sin y : ℂ) * Complex.I) := by
    rw [Real.cos_two_mul y, Real.sin_two_mul y]
    simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_ofNat, Complex.ofReal_one]
    calc (2 * (Real.cos y : ℂ) ^ 2 - 1) +
          (2 * (Real.sin y : ℂ) * (Real.cos y : ℂ)) * Complex.I
        = ((Real.cos y : ℂ) + (Real.sin y : ℂ) * Complex.I) *
            ((Real.cos y : ℂ) + (Real.sin y : ℂ) * Complex.I) +
          ((Real.cos y : ℂ) ^ 2 + (Real.sin y : ℂ) ^ 2 - 1) -
          (Real.sin y : ℂ) ^ 2 * (Complex.I * Complex.I + 1) := by ring
      _ = _ := by
          have hpy : (Real.cos y : ℂ) ^ 2 + (Real.sin y : ℂ) ^ 2 = 1 := by
            exact_mod_cast Real.cos_sq_add_sin_sq y
          rw [hpy, Complex.I_mul_I]; ring
  rw [heq]
  exact CBall.mem_mul hb hb

/-- Range-reduced disk enclosure of `cos t + sin t * i` via `t - 2 π k` and 8 angle doublings. -/
def cosSinModBall (k : ℤ) (tLo tHi : ℚ) : CBall :=
  let piLo : ℚ := 31415 / 10000
  let piHi : ℚ := 31416 / 10000
  let shiftLo : ℚ := if 0 ≤ k then 2 * (k : ℚ) * piLo else 2 * (k : ℚ) * piHi
  let shiftHi : ℚ := if 0 ≤ k then 2 * (k : ℚ) * piHi else 2 * (k : ℚ) * piLo
  let uLo : ℚ := (tLo - shiftHi) / 256
  let uHi : ℚ := (tHi - shiftLo) / 256
  doubleAngleBall (doubleAngleBall (doubleAngleBall (doubleAngleBall
    (doubleAngleBall (doubleAngleBall (doubleAngleBall (doubleAngleBall
      (cosSinSmallBall uLo uHi))))))))

lemma cosSinModBall_spec {t : ℝ} {k : ℤ} {tLo tHi : ℚ}
    (ht1 : (tLo : ℝ) ≤ t) (ht2 : t ≤ (tHi : ℝ)) :
    (cosSinModBall k tLo tHi).mem ((Real.cos t : ℂ) + (Real.sin t : ℂ) * Complex.I) := by
  have hp1 : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hp2 : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  let t' : ℝ := t - (k : ℝ) * (2 * Real.pi)
  rw [← Real.cos_sub_int_mul_two_pi t k, ← Real.sin_sub_int_mul_two_pi t k]
  have hshift :
      ((if 0 ≤ k then 2 * (k : ℚ) * (31415 / 10000)
        else 2 * (k : ℚ) * (31416 / 10000) : ℚ) : ℝ) ≤ (k : ℝ) * (2 * Real.pi) ∧
      (k : ℝ) * (2 * Real.pi) ≤
        ((if 0 ≤ k then 2 * (k : ℚ) * (31416 / 10000)
          else 2 * (k : ℚ) * (31415 / 10000) : ℚ) : ℝ) := by
    split_ifs with hk
    · have hk' : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      push_cast; constructor <;> nlinarith
    · have hk' : (k : ℝ) ≤ 0 := by exact_mod_cast (not_le.mp hk).le
      push_cast; constructor <;> nlinarith
  have hu1 : (((tLo - (if 0 ≤ k then 2 * (k : ℚ) * (31416 / 10000)
      else 2 * (k : ℚ) * (31415 / 10000))) / 256 : ℚ) : ℝ) ≤ t' / 256 := by
    push_cast; linarith [hshift.2]
  have hu2 : t' / 256 ≤ (((tHi - (if 0 ≤ k then 2 * (k : ℚ) * (31415 / 10000)
      else 2 * (k : ℚ) * (31416 / 10000))) / 256 : ℚ) : ℝ) := by
    push_cast; linarith [hshift.1]
  have h0 := cosSinSmallBall_spec hu1 hu2
  have h1 := doubleAngleBall_spec h0
  have h2 := doubleAngleBall_spec h1
  have h3 := doubleAngleBall_spec h2
  have h4 := doubleAngleBall_spec h3
  have h5 := doubleAngleBall_spec h4
  have h6 := doubleAngleBall_spec h5
  have h7 := doubleAngleBall_spec h6
  have h8 := doubleAngleBall_spec h7
  have h256 : (2 : ℝ) * (2 * (2 * (2 * (2 * (2 * (2 * (2 * (t' / 256)))))))) = t' := by ring
  rw [h256] at h8
  exact h8

/-- Definitional unfolding of `floorRat`. -/
lemma floorRat_def (q : ℚ) : floorRat q = (⌊q * 1000000⌋ : ℚ) / 1000000 := rfl

/-- Definitional unfolding of `ceilRat`. -/
lemma ceilRat_def (q : ℚ) : ceilRat q = (⌈q * 1000000⌉ : ℚ) / 1000000 := rfl

/-- Definitional unfolding of `truncRat`. -/
lemma truncRat_def (q : ℚ) :
    truncRat q = if 0 ≤ q then floorRat q else ceilRat q :=
  rfl

/-- Definitional unfolding of `heronStep`. -/
lemma heronStep_def (q s : ℚ) : heronStep q s = ceilRat ((s + q / s) / 2) := rfl

/-- Definitional unfolding of `sqrtSeed`. -/
lemma sqrtSeed_def (q : ℚ) :
    sqrtSeed q =
      if q ≤ 1 / 16777216 then 1 / 4096
      else if q ≤ 1 / 1048576 then 1 / 1024
      else if q ≤ 1 / 65536 then 1 / 256
      else if q ≤ 1 / 4096 then 1 / 64
      else if q ≤ 1 / 256 then 1 / 16
      else if q ≤ 1 / 16 then 1 / 4
      else if q ≤ 1 / 4 then 1 / 2
      else if q ≤ 1 then 1
      else if q ≤ 4 then 2
      else if q ≤ 16 then 4
      else if q ≤ 64 then 8
      else 32 :=
  rfl

/-- Definitional unfolding of `sqrtUp`. -/
lemma sqrtUp_def (q : ℚ) :
    sqrtUp q =
      if q ≤ 0 then 0
      else if q ≤ 1 / 1000000000000 then 1 / 1000000
      else heronStep q (heronStep q (heronStep q (heronStep q (sqrtSeed q)))) :=
  rfl

/-- Definitional unfolding of `CBall.round`. -/
lemma CBall.round_def (b : CBall) :
    b.round =
      let r2 := truncRat b.re
      let i2 := truncRat b.im
      let err := abs (b.re - r2) + abs (b.im - i2)
      ⟨r2, i2, ceilRat (b.rad + err)⟩ :=
  rfl

/-- Definitional unfolding of `CBall.add`. -/
lemma CBall.add_def (a b : CBall) :
    a.add b = ⟨a.re + b.re, a.im + b.im, a.rad + b.rad⟩ :=
  rfl

/-- Definitional unfolding of `CBall.sub`. -/
lemma CBall.sub_def (a b : CBall) :
    a.sub b = ⟨a.re - b.re, a.im - b.im, a.rad + b.rad⟩ :=
  rfl

/-- Definitional unfolding of `CBall.smulRat`. -/
lemma CBall.smulRat_def (q : ℚ) (a : CBall) :
    a.smulRat q = ⟨q * a.re, q * a.im, abs q * a.rad⟩ :=
  rfl

/-- Definitional unfolding of `CBall.mul`. -/
lemma CBall.mul_def (a b : CBall) :
    a.mul b =
      let c1 := sqrtUp (a.re ^ 2 + a.im ^ 2)
      let c2 := sqrtUp (b.re ^ 2 + b.im ^ 2)
      CBall.round ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re,
        c1 * b.rad + c2 * a.rad + a.rad * b.rad⟩ :=
  rfl

/-- Definitional unfolding of `deltaRat`. -/
lemma deltaRat_def (n : ℕ) :
    deltaRat n =
      match n with
      | 0 => (1170820 / 1000000, 1170821 / 1000000)
      | 1 => (1894427 / 1000000, 1894428 / 1000000)
      | 2 => (3065247 / 1000000, 3065248 / 1000000)
      | 3 => (4236067 / 1000000, 4236069 / 1000000)
      | 4 => (4959674 / 1000000, 4959675 / 1000000)
      | 5 => (6130495 / 1000000, 6130496 / 1000000)
      | 6 => (6854101 / 1000000, 6854103 / 1000000)
      | 7 => (8024922 / 1000000, 8024923 / 1000000)
      | 8 => (9195742 / 1000000, 9195743 / 1000000)
      | 9 => (9919349 / 1000000, 9919350 / 1000000)
      | 10 => (1109016 / 100000, 1109018 / 100000)
      | 11 => (1226098 / 100000, 1226101 / 100000)
      | 12 => (1298459 / 100000, 1298461 / 100000)
      | 13 => (1415541 / 100000, 1415544 / 100000)
      | 14 => (1487901 / 100000, 1487905 / 100000)
      | 15 => (1604983 / 100000, 1604986 / 100000)
      | 16 => (1722065 / 100000, 1722069 / 100000)
      | 17 => (1794425 / 100000, 1794429 / 100000)
      | 18 => (1911507 / 100000, 1911512 / 100000)
      | _ => (1983867 / 100000, 1983874 / 100000) :=
  rfl

/-- Definitional unfolding of `logDeltaRat`. -/
lemma logDeltaRat_def (n : ℕ) :
    logDeltaRat n =
      match n with
      | 0 => (1576 / 10000, 1578 / 10000)
      | 1 => (6388 / 10000, 6390 / 10000)
      | 2 => (11200 / 10000, 11202 / 10000)
      | 3 => (14435 / 10000, 14438 / 10000)
      | 4 => (16012 / 10000, 16015 / 10000)
      | 5 => (18132 / 10000, 18135 / 10000)
      | 6 => (19248 / 10000, 19251 / 10000)
      | 7 => (20825 / 10000, 20828 / 10000)
      | 8 => (22186 / 10000, 22190 / 10000)
      | 9 => (22944 / 10000, 22948 / 10000)
      | 10 => (24059 / 10000, 24062 / 10000)
      | 11 => (25063 / 10000, 25066 / 10000)
      | 12 => (25636 / 10000, 25639 / 10000)
      | 13 => (26499 / 10000, 26502 / 10000)
      | 14 => (26998 / 10000, 27001 / 10000)
      | 15 => (27755 / 10000, 27758 / 10000)
      | 16 => (28460 / 10000, 28463 / 10000)
      | 17 => (28871 / 10000, 28874 / 10000)
      | 18 => (29503 / 10000, 29506 / 10000)
      | _ => (29875 / 10000, 29878 / 10000) :=
  rfl

/-- Definitional unfolding of `cosSinSmallBall`. -/
lemma cosSinSmallBall_def (xLo xHi : ℚ) :
    cosSinSmallBall xLo xHi =
      let mid := (xLo + xHi) / 2
      let hw := (xHi - xLo) / 2
      let m := abs mid + hw
      ⟨1 - mid ^ 2 / 2, mid, ceilRat (hw + m ^ 2 / 2 + hw * m + m ^ 3 / 6)⟩ :=
  rfl

/-- Definitional unfolding of `doubleAngleBall`. -/
lemma doubleAngleBall_def (b : CBall) :
    doubleAngleBall b = b.mul b :=
  rfl

/-- Definitional unfolding of `cosSinModBall`. -/
lemma cosSinModBall_def (k : ℤ) (tLo tHi : ℚ) :
    cosSinModBall k tLo tHi =
      let piLo : ℚ := 31415 / 10000
      let piHi : ℚ := 31416 / 10000
      let shiftLo : ℚ := if 0 ≤ k then 2 * (k : ℚ) * piLo else 2 * (k : ℚ) * piHi
      let shiftHi : ℚ := if 0 ≤ k then 2 * (k : ℚ) * piHi else 2 * (k : ℚ) * piLo
      let uLo : ℚ := (tLo - shiftHi) / 256
      let uHi : ℚ := (tHi - shiftLo) / 256
      doubleAngleBall (doubleAngleBall (doubleAngleBall (doubleAngleBall
        (doubleAngleBall (doubleAngleBall (doubleAngleBall (doubleAngleBall
          (cosSinSmallBall uLo uHi)))))))) :=
  rfl

end Papers.arxiv_2106_05672

end
