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

public import Mathlib.Analysis.Analytic.Binomial
public import Papers.arxiv_2106_05672.DirichletContinuation
public import Papers.arxiv_2106_05672.IntervalBounds

/-!
# Base Rational Disk Enclosures Along the Shifted Pole Tower

This internal helper module defines `thetaPole = (π / log β) * i`, `shiftedPolePoint = -2 +
(π / log β) * i`, the initial 20-term rational disk table `cs0`..`cs19`, and generic rational disk
accumulators (`sumCBallRound`, `chooseBall`, `rPowBall`, `iterStepBallFrom`) used by
`Papers.arxiv_2106_05672.ShiftedPoleBounds` and `Papers.arxiv_2106_05672.PoleCounterexample`.
-/

@[expose] public section

namespace Papers.arxiv_2106_05672

open scoped Topology Real
open Complex Filter Set

/-- Purely imaginary period point `(π / log β) * i` where `β ^ (-thetaPole) = -1`. -/
noncomputable def thetaPole : ℂ :=
  ((Real.pi / Real.log beta : ℝ) : ℂ) * Complex.I

/-- Explicit formula for `thetaPole`. -/
lemma thetaPole_def : thetaPole = ((Real.pi / Real.log beta : ℝ) : ℂ) * Complex.I := rfl

/-- The point `s₀ = -2 + (π / log β) * i`, a negative-integer shift of the root
`s₁ = -1 + (π / log β) * i` of `1 - 2 β^{-s} + β^{-3s} = 0`. -/
noncomputable def shiftedPolePoint : ℂ :=
  -2 + ((Real.pi / Real.log beta : ℝ) : ℂ) * Complex.I

/-- Explicit formula for `shiftedPolePoint`. -/
lemma shiftedPolePoint_def : shiftedPolePoint = -2 + thetaPole := rfl

/-- Complex rational disk enclosing a real interval `[lo, hi]` on the real axis. -/
def realIntervalBall (lo hi : ℚ) : CBall :=
  ⟨(lo + hi) / 2, 0, (hi - lo) / 2⟩

/-- Definitional unfolding of `realIntervalBall`. -/
lemma realIntervalBall_def (lo hi : ℚ) :
    realIntervalBall lo hi = ⟨(lo + hi) / 2, 0, (hi - lo) / 2⟩ :=
  rfl

/-- Integer `2 π` shift index for `log (delta (n + 1)) * (π / log β)` for `n < 20`. -/
def kShift (n : ℕ) : ℤ :=
  match n with
  | 0 => 0
  | 1 | 2 => -1
  | 3 | 4 | 5 | 6 | 7 | 8 => -2
  | _ => -3

/-- Raw range-reduced `(cos, sin)` rational disk enclosure for `delta (n + 1)`. -/
def csRaw (n : ℕ) : CBall :=
  let ld := logDeltaRat n
  cosSinModBall (kShift n) (-ld.2 * (6530 / 1000)) (-ld.1 * (6527 / 1000))

/-- Precomputed `(cos, sin)` rational disk enclosure for `n = 0`. -/
def cs0 : CBall := csRaw 0
/-- Precomputed `(cos, sin)` rational disk enclosure for `n = 1`. -/
def cs1 : CBall := csRaw 1
/-- Precomputed `(cos, sin)` rational disk enclosure for `n = 2`. -/
def cs2 : CBall := csRaw 2
/-- Precomputed `(cos, sin)` rational disk enclosure for `n = 3`. -/
def cs3 : CBall := csRaw 3
/-- Precomputed `(cos, sin)` rational disk enclosure for `n = 4`. -/
def cs4 : CBall := csRaw 4
/-- Precomputed `(cos, sin)` rational disk enclosure for `n = 5`. -/
def cs5 : CBall := csRaw 5
/-- Precomputed `(cos, sin)` rational disk enclosure for `n = 6`. -/
def cs6 : CBall := csRaw 6
/-- Precomputed `(cos, sin)` rational disk enclosure for `n = 7`. -/
def cs7 : CBall := csRaw 7
/-- Precomputed `(cos, sin)` rational disk enclosure for `n = 8`. -/
def cs8 : CBall := csRaw 8
/-- Precomputed `(cos, sin)` rational disk enclosure for `n = 9`. -/
def cs9 : CBall := csRaw 9
/-- Precomputed `(cos, sin)` rational disk enclosure for `n = 10`. -/
def cs10 : CBall := csRaw 10
/-- Precomputed `(cos, sin)` rational disk enclosure for `n = 11`. -/
def cs11 : CBall := csRaw 11
/-- Precomputed `(cos, sin)` rational disk enclosure for `n = 12`. -/
def cs12 : CBall := csRaw 12
/-- Precomputed `(cos, sin)` rational disk enclosure for `n = 13`. -/
def cs13 : CBall := csRaw 13
/-- Precomputed `(cos, sin)` rational disk enclosure for `n = 14`. -/
def cs14 : CBall := csRaw 14
/-- Precomputed `(cos, sin)` rational disk enclosure for `n = 15`. -/
def cs15 : CBall := csRaw 15
/-- Precomputed `(cos, sin)` rational disk enclosure for `n = 16`. -/
def cs16 : CBall := csRaw 16
/-- Precomputed `(cos, sin)` rational disk enclosure for `n = 17`. -/
def cs17 : CBall := csRaw 17
/-- Precomputed `(cos, sin)` rational disk enclosure for `n = 18`. -/
def cs18 : CBall := csRaw 18
/-- Precomputed `(cos, sin)` rational disk enclosure for `n = 19`. -/
def cs19 : CBall := csRaw 19

/-- Lookup table for precomputed `(cos, sin)` rational disk enclosures (`n < 20`). -/
def csTable (n : ℕ) : CBall :=
  match n with
  | 0 => cs0 | 1 => cs1 | 2 => cs2 | 3 => cs3 | 4 => cs4
  | 5 => cs5 | 6 => cs6 | 7 => cs7 | 8 => cs8 | 9 => cs9
  | 10 => cs10 | 11 => cs11 | 12 => cs12 | 13 => cs13 | 14 => cs14
  | 15 => cs15 | 16 => cs16 | 17 => cs17 | 18 => cs18 | _ => cs19

/-- Definitional unfolding of `csTable`. -/
lemma csTable_def (n : ℕ) :
    csTable n =
      match n with
      | 0 => cs0 | 1 => cs1 | 2 => cs2 | 3 => cs3 | 4 => cs4
      | 5 => cs5 | 6 => cs6 | 7 => cs7 | 8 => cs8 | 9 => cs9
      | 10 => cs10 | 11 => cs11 | 12 => cs12 | 13 => cs13 | 14 => cs14
      | 15 => cs15 | 16 => cs16 | 17 => cs17 | 18 => cs18 | _ => cs19 :=
  rfl

/-- Rational disk enclosing `(delta (n + 1)) ^ (-(k + thetaPole))`. -/
def deltaCpowBall (n k : ℕ) : CBall :=
  let d := deltaRat n
  (realIntervalBall ((d.2)⁻¹ ^ k) ((d.1)⁻¹ ^ k)).mul (csTable n)

/-- Definitional unfolding of `deltaCpowBall`. -/
lemma deltaCpowBall_def (n k : ℕ) :
    deltaCpowBall n k =
      let d := deltaRat n
      (realIntervalBall ((d.2)⁻¹ ^ k) ((d.1)⁻¹ ^ k)).mul (csTable n) :=
  rfl

/-- Outward-rounded finite sum of rational disks. -/
def sumCBallRound (f : ℕ → CBall) : ℕ → CBall
  | 0 => ⟨0, 0, 0⟩
  | n + 1 => ((sumCBallRound f n).add (f n)).round

/-- Base case of `sumCBallRound`. -/
lemma sumCBallRound_zero (f : ℕ → CBall) : sumCBallRound f 0 = ⟨0, 0, 0⟩ := rfl

/-- Step equation of `sumCBallRound`. -/
lemma sumCBallRound_succ (f : ℕ → CBall) (n : ℕ) :
    sumCBallRound f (n + 1) = ((sumCBallRound f n).add (f n)).round := rfl

/-- Rational disk enclosing `dirichletF (k + thetaPole)` for `k ≥ 2`. -/
def fFullBall (k : ℕ) : CBall :=
  (sumCBallRound (fun n ↦ deltaCpowBall n k) 20).add ⟨0, 0, 42 / (15 ^ k : ℚ)⟩

/-- Definitional unfolding of `fFullBall`. -/
lemma fFullBall_def (k : ℕ) :
    fFullBall k = (sumCBallRound (fun n ↦ deltaCpowBall n k) 20).add ⟨0, 0, 42 / (15 ^ k : ℚ)⟩ :=
  rfl

/-- Rational disk enclosing `beta / √5`. -/
def betaDivSqrtFiveBall : CBall :=
  realIntervalBall (16180335 / 22360680) (16180340 / 22360670)

/-- Definitional unfolding of `betaDivSqrtFiveBall`. -/
lemma betaDivSqrtFiveBall_def :
    betaDivSqrtFiveBall = realIntervalBall (16180335 / 22360680) (16180340 / 22360670) :=
  rfl

/-- Rational disk enclosing `thetaPole = (π / log β) * i`. -/
def thetaBall : CBall :=
  ⟨0, (6527 / 1000 + 6530 / 1000) / 2, (6530 / 1000 - 6527 / 1000) / 2⟩

/-- Definitional unfolding of `thetaBall`. -/
lemma thetaBall_def :
    thetaBall = ⟨0, (6527 / 1000 + 6530 / 1000) / 2, (6530 / 1000 - 6527 / 1000) / 2⟩ :=
  rfl

/-- Rational disk enclosing the generalized binomial coefficient `Ring.choose z m`. -/
def chooseBall (z : CBall) : ℕ → CBall
  | 0 => ⟨1, 0, 0⟩
  | m + 1 =>
    let num := z.sub ⟨(m : ℚ), 0, 0⟩
    (chooseBall z m).mul (num.smulRat (1 / ((m + 1 : ℕ) : ℚ)))

/-- Base case of `chooseBall`. -/
lemma chooseBall_zero (z : CBall) : chooseBall z 0 = ⟨1, 0, 0⟩ := rfl

/-- Step equation of `chooseBall`. -/
lemma chooseBall_succ (z : CBall) (m : ℕ) :
    chooseBall z (m + 1) =
      let num := z.sub ⟨(m : ℚ), 0, 0⟩
      (chooseBall z m).mul (num.smulRat (1 / ((m + 1 : ℕ) : ℚ))) :=
  rfl

/-- Rational disk enclosing `(beta / √5) ^ m`. -/
def rPowBall : ℕ → CBall
  | 0 => ⟨1, 0, 0⟩
  | m + 1 => (rPowBall m).mul betaDivSqrtFiveBall

/-- Base case of `rPowBall`. -/
lemma rPowBall_zero : rPowBall 0 = ⟨1, 0, 0⟩ := rfl

/-- Step equation of `rPowBall`. -/
lemma rPowBall_succ (m : ℕ) : rPowBall (m + 1) = (rPowBall m).mul betaDivSqrtFiveBall := rfl

/-- Iterative rational disk accumulator for weighted binomial sums starting at `start`. -/
def iterStepBallFrom (start : ℕ) (z : CBall) (f : ℕ → CBall) : ℕ → CBall × CBall × CBall
  | 0 => (⟨0, 0, 0⟩, rPowBall start, chooseBall z start)
  | k + 1 =>
    let (acc, rp, ch) := iterStepBallFrom start z f k
    let m := start + k
    let rp' := rp.mul betaDivSqrtFiveBall
    let num := z.sub ⟨(m : ℚ), 0, 0⟩
    let ch' := ch.mul (num.smulRat (1 / ((m + 1 : ℕ) : ℚ)))
    ((acc.add ((rp'.mul ch').mul (f m))).round, rp', ch')

/-- Base case of `iterStepBallFrom`. -/
lemma iterStepBallFrom_zero (start : ℕ) (z : CBall) (f : ℕ → CBall) :
    iterStepBallFrom start z f 0 = (⟨0, 0, 0⟩, rPowBall start, chooseBall z start) :=
  rfl

/-- Step equation of `iterStepBallFrom`. -/
lemma iterStepBallFrom_succ (start : ℕ) (z : CBall) (f : ℕ → CBall) (k : ℕ) :
    iterStepBallFrom start z f (k + 1) =
      let (acc, rp, ch) := iterStepBallFrom start z f k
      let m := start + k
      let rp' := rp.mul betaDivSqrtFiveBall
      let num := z.sub ⟨(m : ℚ), 0, 0⟩
      let ch' := ch.mul (num.smulRat (1 / ((m + 1 : ℕ) : ℚ)))
      ((acc.add ((rp'.mul ch').mul (f m))).round, rp', ch') :=
  rfl

/-- Real interval disk enclosure lemma. -/
lemma realIntervalBall_spec {x : ℝ} {lo hi : ℚ}
    (h1 : (lo : ℝ) ≤ x) (h2 : x ≤ (hi : ℝ)) :
    (realIntervalBall lo hi).mem (x : ℂ) := by
  rw [CBall.mem_def, CBall.center_def]
  dsimp [realIntervalBall]
  have hsplit : (x : ℂ) - ((((lo + hi) / 2 : ℚ) : ℂ) + (0 : ℂ) * Complex.I) =
      ((x - (((lo + hi) / 2 : ℚ) : ℝ) : ℝ) : ℂ) := by
    push_cast; ring
  rw [Rat.cast_zero, hsplit, Complex.norm_real, Real.norm_eq_abs, abs_le]
  push_cast; constructor <;> linarith

private lemma csTable_eq {n : ℕ} (hn : n < 20) : csTable n = csRaw n := by
  interval_cases n <;> rfl

/-- Containment of `(delta (n + 1)) ^ (-(k + thetaPole))` in `deltaCpowBall n k` for `n < 20`. -/
lemma deltaCpowBall_spec {n : ℕ} (hn : n < 20) (k : ℕ) :
    (deltaCpowBall n k).mem ((delta (n + 1) : ℂ) ^ (-((k : ℂ) + thetaPole))) := by
  have hdlo_pos_q : ∀ m < 20, (0 : ℚ) < (deltaRat m).1 :=
    fun m hm ↦ (deltaRat_pos_lt_twenty hm).1
  have hld_pos_q : ∀ m < 20, (0 : ℚ) < (logDeltaRat m).1 :=
    fun m hm ↦ (logDeltaRat_pos_lt_twenty hm).1
  have hd_pos : 0 < delta (n + 1) := delta_succ_pos n
  have hd0 : (delta (n + 1) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd_pos.ne'
  have hsplit : -((k : ℂ) + thetaPole) = (-(k : ℂ)) + (-thetaPole) := by ring
  rw [hsplit, Complex.cpow_add _ _ hd0, Complex.cpow_neg, Complex.cpow_natCast,
    ← Complex.ofReal_pow, ← Complex.ofReal_inv, Complex.cpow_def_of_ne_zero hd0,
    ← Complex.ofReal_log hd_pos.le]
  have harg : (Real.log (delta (n + 1)) : ℂ) * (-thetaPole) =
      ((-Real.log (delta (n + 1)) * (Real.pi / Real.log beta) : ℝ) : ℂ) * Complex.I := by
    dsimp [thetaPole]; push_cast; ring
  rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  obtain ⟨hdlo, hdhi⟩ := delta_bounds_lt_twenty n hn
  obtain ⟨hldlo, hldhi⟩ := log_delta_bounds_lt_twenty n hn
  obtain ⟨hthlo, hthhi⟩ := theta_im_bounds
  have hdlo_pos' : (0 : ℝ) < ((deltaRat n).1 : ℝ) := by exact_mod_cast hdlo_pos_q n hn
  have hr1 : ((((deltaRat n).2)⁻¹ ^ k : ℚ) : ℝ) ≤ (delta (n + 1) ^ k)⁻¹ := by
    push_cast
    rw [← inv_pow]
    exact pow_le_pow_left₀ (inv_nonneg.mpr (hd_pos.trans_le hdhi).le)
      ((inv_le_inv₀ (hd_pos.trans_le hdhi) hd_pos).mpr hdhi) k
  have hr2 : (delta (n + 1) ^ k)⁻¹ ≤ ((((deltaRat n).1)⁻¹ ^ k : ℚ) : ℝ) := by
    push_cast
    rw [← inv_pow]
    exact pow_le_pow_left₀ (inv_nonneg.mpr hd_pos.le)
      ((inv_le_inv₀ hd_pos hdlo_pos').mpr hdlo) k
  have hld_nn : (0 : ℝ) ≤ ((logDeltaRat n).1 : ℝ) := by exact_mod_cast (hld_pos_q n hn).le
  have hth_nn : (0 : ℝ) ≤ ((6527 / 1000 : ℚ) : ℝ) := by norm_num
  have ht1 : (((-(logDeltaRat n).2 * (6530 / 1000) : ℚ)) : ℝ) ≤
      -Real.log (delta (n + 1)) * (Real.pi / Real.log beta) := by
    push_cast at hldlo hldhi hthlo hthhi ⊢; nlinarith
  have ht2 : -Real.log (delta (n + 1)) * (Real.pi / Real.log beta) ≤
      (((-(logDeltaRat n).1 * (6527 / 1000) : ℚ)) : ℝ) := by
    push_cast at hldlo hldhi hthlo hthhi ⊢; nlinarith
  dsimp [deltaCpowBall]
  rw [csTable_eq hn]
  exact CBall.mem_mul (realIntervalBall_spec hr1 hr2) (cosSinModBall_spec ht1 ht2)

/-- Containment of `beta / √5` in `betaDivSqrtFiveBall`. -/
lemma betaDivSqrtFiveBall_spec : betaDivSqrtFiveBall.mem ((beta / √5 : ℝ) : ℂ) := by
  obtain ⟨hb1, hb2⟩ := beta_bounds
  obtain ⟨hs1, hs2⟩ := sqrt_five_bounds
  have hs_pos : 0 < √5 := Real.sqrt_pos.mpr (by norm_num)
  refine realIntervalBall_spec ?_ ?_
  · push_cast at hb1 hb2 hs1 hs2 ⊢; exact (le_div_iff₀ hs_pos).mpr (by nlinarith)
  · push_cast at hb1 hb2 hs1 hs2 ⊢; exact (div_le_iff₀ hs_pos).mpr (by nlinarith)

/-- Containment of `thetaPole` in `thetaBall`. -/
lemma thetaBall_spec : thetaBall.mem thetaPole := by
  obtain ⟨h1, h2⟩ := theta_im_bounds
  rw [CBall.mem_def, CBall.center_def]
  dsimp [thetaBall, thetaPole]
  have hsplit : ((Real.pi / Real.log beta : ℝ) : ℂ) * Complex.I -
      ((0 : ℂ) + (((6527 / 1000 + 6530 / 1000) / 2 : ℚ) : ℂ) * Complex.I) =
      (((Real.pi / Real.log beta) - (((6527 / 1000 + 6530 / 1000) / 2 : ℚ) : ℝ) : ℝ) : ℂ) *
        Complex.I := by
    push_cast; ring
  rw [Rat.cast_zero, hsplit, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_le]
  push_cast at h1 h2 ⊢; constructor <;> linarith

/-- Containment of `Ring.choose z m` in `chooseBall b m` when `b.mem z`. -/
lemma chooseBall_spec {b : CBall} {z : ℂ} (hz : b.mem z) :
    ∀ m : ℕ, (chooseBall b m).mem (Ring.choose z m)
  | 0 => by rw [CBall.mem_def, CBall.center_def]; simp [chooseBall]
  | m + 1 => by
    rw [choose_succ, mul_div_assoc]
    have hnum : (b.sub ⟨(m : ℚ), 0, 0⟩).mem (z - (m : ℂ)) :=
      CBall.mem_sub hz (by rw [CBall.mem_def, CBall.center_def]; simp)
    have hdiv : (((b.sub ⟨(m : ℚ), 0, 0⟩)).smulRat (1 / ((m + 1 : ℕ) : ℚ))).mem
        ((z - (m : ℂ)) / ((m : ℂ) + 1)) := by
      rw [show (z - (m : ℂ)) / ((m : ℂ) + 1) =
        (((1 / ((m + 1 : ℕ) : ℚ) : ℚ) : ℂ)) * (z - (m : ℂ)) by push_cast; ring]
      exact CBall.mem_smulRat hnum
    exact CBall.mem_mul (chooseBall_spec hz m) hdiv

/-- Containment of `(beta / √5) ^ m` in `rPowBall m`. -/
lemma rPowBall_spec : ∀ m : ℕ, (rPowBall m).mem (((beta / √5 : ℝ) : ℂ) ^ m)
  | 0 => by rw [CBall.mem_def, CBall.center_def]; simp [rPowBall]
  | m + 1 => by rw [pow_succ]; exact CBall.mem_mul (rPowBall_spec m) betaDivSqrtFiveBall_spec

/-- Containment of finite sums in `sumCBallRound`. -/
lemma sumCBallRound_spec (f : ℕ → CBall) (g : ℕ → ℂ) :
    ∀ N : ℕ, (∀ n < N, (f n).mem (g n)) → (sumCBallRound f N).mem (∑ n ∈ Finset.range N, g n)
  | 0, _ => by rw [CBall.mem_def, CBall.center_def]; simp [sumCBallRound]
  | N + 1, hf => by
    rw [sumCBallRound, Finset.sum_range_succ]
    exact CBall.mem_round (CBall.mem_add
      (sumCBallRound_spec f g N (fun n hn ↦ hf n (Nat.lt_succ_of_lt hn)))
      (hf N (Nat.lt_succ_self N)))

private lemma iterStepBallFrom_eq (start : ℕ) (z : CBall) (f : ℕ → CBall) :
    ∀ K : ℕ, iterStepBallFrom start z f K =
      (sumCBallRound (fun k ↦
        ((rPowBall (start + k + 1)).mul (chooseBall z (start + k + 1))).mul (f (start + k))) K,
        rPowBall (start + K), chooseBall z (start + K))
  | 0 => rfl
  | K + 1 => by
    simp only [iterStepBallFrom, iterStepBallFrom_eq start z f K, sumCBallRound, rPowBall,
      chooseBall, Nat.add_eq, Nat.add_assoc]

/-- Two-stage accumulator containment starting at `0`. -/
lemma sumCBallRound_split_mem (z : CBall) (f : ℕ → CBall) (g : ℕ → ℂ) (a b : ℕ)
    (hf : ∀ m < a + b, (((rPowBall (m + 1)).mul (chooseBall z (m + 1))).mul (f m)).mem (g m)) :
    ((iterStepBallFrom 0 z f a).1.add (iterStepBallFrom a z f b).1).mem
      (∑ m ∈ Finset.range (a + b), g m) := by
  rw [iterStepBallFrom_eq, iterStepBallFrom_eq, Finset.sum_range_add]
  simp only [Nat.zero_add]
  exact CBall.mem_add
    (sumCBallRound_spec _ _ a (fun k hk ↦ hf k (by omega)))
    (sumCBallRound_spec _ (fun k ↦ g (a + k)) b (fun k hk ↦ hf (a + k) (by omega)))

/-- Two-stage accumulator containment starting at `1`. -/
lemma sumCBallRound_split_mem_one (z : CBall) (f : ℕ → CBall) (g : ℕ → ℂ) (a b : ℕ)
    (hf : ∀ m < a + b,
      (((rPowBall (m + 1 + 1)).mul (chooseBall z (m + 1 + 1))).mul (f (m + 1))).mem (g m)) :
    ((iterStepBallFrom 1 z f a).1.add (iterStepBallFrom (1 + a) z f b).1).mem
      (∑ m ∈ Finset.range (a + b), g m) := by
  rw [iterStepBallFrom_eq, iterStepBallFrom_eq, Finset.sum_range_add]
  refine CBall.mem_add
    (sumCBallRound_spec _ _ a (fun k hk ↦ by
      have h1 : 1 + k + 1 = k + 1 + 1 := by omega
      have h2 : 1 + k = k + 1 := by omega
      simpa only [h1, h2] using hf k (by omega)))
    (sumCBallRound_spec _ (fun k ↦ g (a + k)) b (fun k hk ↦ by
      have h1 : 1 + a + k + 1 = a + k + 1 + 1 := by omega
      have h2 : 1 + a + k = a + k + 1 := by omega
      simpa only [h1, h2] using hf (a + k) (by omega)))

/-- Rational disk evaluation for `cs0`. -/
lemma cs0_eq : cs0 = ⟨20609 / 40000, -856897 / 1000000, 3393 / 1000000⟩ := by
  norm_num [cs0, csRaw, kShift, logDeltaRat_def, cosSinModBall_def, doubleAngleBall_def,
    cosSinSmallBall_def, CBall.mul_def, CBall.round_def, sqrtUp_def, heronStep_def, sqrtSeed_def,
    floorRat_def, ceilRat_def, truncRat_def]

/-- Rational disk evaluation for `cs1`. -/
lemma cs1_eq : cs1 = ⟨-514987 / 1000000, 856953 / 1000000, 11039 / 1000000⟩ := by
  norm_num [cs1, csRaw, kShift, logDeltaRat_def, cosSinModBall_def, doubleAngleBall_def,
    cosSinSmallBall_def, CBall.mul_def, CBall.round_def, sqrtUp_def, heronStep_def, sqrtSeed_def,
    floorRat_def, ceilRat_def, truncRat_def]

/-- Rational disk evaluation for `cs2`. -/
lemma cs2_eq : cs2 = ⟨51533 / 100000, -34273 / 40000, 2531 / 500000⟩ := by
  norm_num [cs2, csRaw, kShift, logDeltaRat_def, cosSinModBall_def, doubleAngleBall_def,
    cosSinSmallBall_def, CBall.mul_def, CBall.round_def, sqrtUp_def, heronStep_def, sqrtSeed_def,
    floorRat_def, ceilRat_def, truncRat_def]

/-- Rational disk evaluation for `cs3`. -/
lemma cs3_eq : cs3 = ⟨-999793 / 1000000, 307 / 1000000, 23509 / 1000000⟩ := by
  norm_num [cs3, csRaw, kShift, logDeltaRat_def, cosSinModBall_def, doubleAngleBall_def,
    cosSinSmallBall_def, CBall.mul_def, CBall.round_def, sqrtUp_def, heronStep_def, sqrtSeed_def,
    floorRat_def, ceilRat_def, truncRat_def]

/-- Rational disk evaluation for `cs4`. -/
lemma cs4_eq : cs4 = ⟨-514769 / 1000000, 857099 / 1000000, 6537 / 500000⟩ := by
  norm_num [cs4, csRaw, kShift, logDeltaRat_def, cosSinModBall_def, doubleAngleBall_def,
    cosSinSmallBall_def, CBall.mul_def, CBall.round_def, sqrtUp_def, heronStep_def, sqrtSeed_def,
    floorRat_def, ceilRat_def, truncRat_def]

/-- Rational disk evaluation for `cs5`. -/
lemma cs5_eq : cs5 = ⟨149327 / 200000, 664949 / 1000000, 5641 / 1000000⟩ := by
  norm_num [cs5, csRaw, kShift, logDeltaRat_def, cosSinModBall_def, doubleAngleBall_def,
    cosSinSmallBall_def, CBall.mul_def, CBall.round_def, sqrtUp_def, heronStep_def, sqrtSeed_def,
    floorRat_def, ceilRat_def, truncRat_def]

/-- Rational disk evaluation for `cs6`. -/
lemma cs6_eq : cs6 = ⟨199949 / 200000, -641 / 1000000, 4739 / 1000000⟩ := by
  norm_num [cs6, csRaw, kShift, logDeltaRat_def, cosSinModBall_def, doubleAngleBall_def,
    cosSinSmallBall_def, CBall.mul_def, CBall.round_def, sqrtUp_def, heronStep_def, sqrtSeed_def,
    floorRat_def, ceilRat_def, truncRat_def]

/-- Rational disk evaluation for `cs7`. -/
lemma cs7_eq : cs7 = ⟨128641 / 250000, -428651 / 500000, 3547 / 500000⟩ := by
  norm_num [cs7, csRaw, kShift, logDeltaRat_def, cosSinModBall_def, doubleAngleBall_def,
    cosSinSmallBall_def, CBall.mul_def, CBall.round_def, sqrtUp_def, heronStep_def, sqrtSeed_def,
    floorRat_def, ceilRat_def, truncRat_def]

/-- Rational disk evaluation for `cs8`. -/
lemma cs8_eq : cs8 = ⟨-21329 / 62500, -939833 / 1000000, 12801 / 1000000⟩ := by
  norm_num [cs8, csRaw, kShift, logDeltaRat_def, cosSinModBall_def, doubleAngleBall_def,
    cosSinSmallBall_def, CBall.mul_def, CBall.round_def, sqrtUp_def, heronStep_def, sqrtSeed_def,
    floorRat_def, ceilRat_def, truncRat_def]

/-- Rational disk evaluation for `cs9`. -/
lemma cs9_eq : cs9 = ⟨-18669 / 25000, -13299 / 20000, 17873 / 500000⟩ := by
  norm_num [cs9, csRaw, kShift, logDeltaRat_def, cosSinModBall_def, doubleAngleBall_def,
    cosSinSmallBall_def, CBall.mul_def, CBall.round_def, sqrtUp_def, heronStep_def, sqrtSeed_def,
    floorRat_def, ceilRat_def, truncRat_def]

/-- Rational disk evaluation for `cs10`. -/
lemma cs10_eq : cs10 = ⟨-49991 / 50000, 179 / 1000000, 12659 / 500000⟩ := by
  norm_num [cs10, csRaw, kShift, logDeltaRat_def, cosSinModBall_def, doubleAngleBall_def,
    cosSinSmallBall_def, CBall.mul_def, CBall.round_def, sqrtUp_def, heronStep_def, sqrtSeed_def,
    floorRat_def, ceilRat_def, truncRat_def]

/-- Rational disk evaluation for `cs11`. -/
lemma cs11_eq : cs11 = ⟨-198121 / 250000, 152411 / 250000, 2241 / 125000⟩ := by
  norm_num [cs11, csRaw, kShift, logDeltaRat_def, cosSinModBall_def, doubleAngleBall_def,
    cosSinSmallBall_def, CBall.mul_def, CBall.round_def, sqrtUp_def, heronStep_def, sqrtSeed_def,
    floorRat_def, ceilRat_def, truncRat_def]

/-- Rational disk evaluation for `cs12`. -/
lemma cs12_eq : cs12 = ⟨-64359 / 125000, 857021 / 1000000, 7333 / 500000⟩ := by
  norm_num [cs12, csRaw, kShift, logDeltaRat_def, cosSinModBall_def, doubleAngleBall_def,
    cosSinSmallBall_def, CBall.mul_def, CBall.round_def, sqrtUp_def, heronStep_def, sqrtSeed_def,
    floorRat_def, ceilRat_def, truncRat_def]

/-- Rational disk evaluation for `cs13`. -/
lemma cs13_eq : cs13 = ⟨11187 / 500000, 999547 / 1000000, 10603 / 1000000⟩ := by
  norm_num [cs13, csRaw, kShift, logDeltaRat_def, cosSinModBall_def, doubleAngleBall_def,
    cosSinSmallBall_def, CBall.mul_def, CBall.round_def, sqrtUp_def, heronStep_def, sqrtSeed_def,
    floorRat_def, ceilRat_def, truncRat_def]

/-- Rational disk evaluation for `cs14`. -/
lemma cs14_eq : cs14 = ⟨34113 / 100000, 58743 / 62500, 439 / 50000⟩ := by
  norm_num [cs14, csRaw, kShift, logDeltaRat_def, cosSinModBall_def, doubleAngleBall_def,
    cosSinSmallBall_def, CBall.mul_def, CBall.round_def, sqrtUp_def, heronStep_def, sqrtSeed_def,
    floorRat_def, ceilRat_def, truncRat_def]

/-- Rational disk evaluation for `cs15`. -/
lemma cs15_eq : cs15 = ⟨373071 / 500000, 665539 / 1000000, 7021 / 1000000⟩ := by
  norm_num [cs15, csRaw, kShift, logDeltaRat_def, cosSinModBall_def, doubleAngleBall_def,
    cosSinSmallBall_def, CBall.mul_def, CBall.round_def, sqrtUp_def, heronStep_def, sqrtSeed_def,
    floorRat_def, ceilRat_def, truncRat_def]

/-- Rational disk evaluation for `cs16`. -/
lemma cs16_eq : cs16 = ⟨964119 / 1000000, 132403 / 500000, 6411 / 1000000⟩ := by
  norm_num [cs16, csRaw, kShift, logDeltaRat_def, cosSinModBall_def, doubleAngleBall_def,
    cosSinSmallBall_def, CBall.mul_def, CBall.round_def, sqrtUp_def, heronStep_def, sqrtSeed_def,
    floorRat_def, ceilRat_def, truncRat_def]

/-- Rational disk evaluation for `cs17`. -/
lemma cs17_eq : cs17 = ⟨15623 / 15625, 0 / 1, 6027 / 1000000⟩ := by
  norm_num [cs17, csRaw, kShift, logDeltaRat_def, cosSinModBall_def, doubleAngleBall_def,
    cosSinSmallBall_def, CBall.mul_def, CBall.round_def, sqrtUp_def, heronStep_def, sqrtSeed_def,
    floorRat_def, ceilRat_def, truncRat_def]

/-- Rational disk evaluation for `cs18`. -/
lemma cs18_eq : cs18 = ⟨91593 / 100000, -6264 / 15625, 3331 / 500000⟩ := by
  norm_num [cs18, csRaw, kShift, logDeltaRat_def, cosSinModBall_def, doubleAngleBall_def,
    cosSinSmallBall_def, CBall.mul_def, CBall.round_def, sqrtUp_def, heronStep_def, sqrtSeed_def,
    floorRat_def, ceilRat_def, truncRat_def]

/-- Rational disk evaluation for `cs19`. -/
lemma cs19_eq : cs19 = ⟨198163 / 250000, -304681 / 500000, 112 / 15625⟩ := by
  norm_num [cs19, csRaw, kShift, logDeltaRat_def, cosSinModBall_def, doubleAngleBall_def,
    cosSinSmallBall_def, CBall.mul_def, CBall.round_def, sqrtUp_def, heronStep_def, sqrtSeed_def,
    floorRat_def, ceilRat_def, truncRat_def]

end Papers.arxiv_2106_05672

end
