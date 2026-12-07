module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pertti Mattila, "Parabolic rectifiability,
   tangent planes and tangent measures", arXiv:2103.16401 (v4), https://arxiv.org/abs/2103.16401.
   Original paper copyright (c) 2021 Pertti Mattila, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.PSeries
import Mathlib.Topology.Order.IntermediateValue

/-!
# Oscillating $1/2$-Hölder Function and Exhaustive Level-Chord Covering

This module constructs the Takagi–Weierstrass $1/2$-Hölder function on $\mathbb{R}$ satisfying
uniform lower oscillation $> c \sqrt{b - a}$ on every nontrivial subinterval $[a, b]$ of length
at most $1$, proves the level-chord existence theorem (`\eqref{ex4eq2}`), and builds an
exhaustive non-overlapping level-chord covering up to Lebesgue measure zero underlying Section 7 of
Pertti Mattila's *Parabolic rectifiability, tangent planes and tangent measures*
(`arXiv:2103.16401v4`).

## Main declarations

* `sawtoothWave`, `weierstrassHolderFun`, `weierstrassHolderConst`,
  `abs_weierstrassHolderFun_sub_le_sqrt`, `exists_weierstrassHolderFun_oscillation_gt`:
  $1/2$-Hölder function with uniform $\sqrt{d(I)}$ oscillation on every subinterval
  (`\eqref{exeq1}`, `\eqref{exeq2}`).
* `exists_weierstrassHolderFun_level_chord`: existence of equal-value chords of length at least
  $(c^4 / 128)(b - a)$ in every subinterval (`\eqref{ex4eq2}`).
* `chordChosen`, `chordChosen_spec`, `chordChosen_order`,
  `volume_Icc_diff_chordChosen_eq_zero`, `finProdListEquivNat`: exhaustive non-overlapping
  equal-value chord covering of any closed subinterval up to Lebesgue measure zero.

## Source correspondence

* `main.tex` (`arXiv:2103.16401v4`, Section 7 `\label{example}`):
  * Lines 903–911 (`\eqref{exeq1}`, `\eqref{exeq2}`): `weierstrassHolderFun`,
    `abs_weierstrassHolderFun_sub_le_sqrt`, `exists_weierstrassHolderFun_oscillation_gt`.
  * Lines 943–980 (`\eqref{ex4eq2}`): `exists_weierstrassHolderFun_level_chord`,
    `volume_Icc_diff_chordChosen_eq_zero`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2103_16401

open Filter Function MeasureTheory Metric Real Set
open scoped ENNReal NNReal Topology

/-! ### Part 1: Oscillating $1/2$-Hölder Function -/

section SawtoothWeierstrass

/-- Nearest-integer triangle wave $|x - \mathrm{round}(x)|$ on $\mathbb{R}$. -/
noncomputable def sawtoothWave (x : ℝ) : ℝ := |x - round x|

/-- Definitional formula for `sawtoothWave`. -/
theorem sawtoothWave_def (x : ℝ) : sawtoothWave x = |x - round x| := by rfl

private lemma sawtoothWave_nonneg (x : ℝ) : 0 ≤ sawtoothWave x := abs_nonneg _
private lemma sawtoothWave_le_half (x : ℝ) : sawtoothWave x ≤ 1 / 2 := abs_sub_round x

private lemma sawtoothWave_eq_infDist (x : ℝ) :
    sawtoothWave x = Metric.infDist x (range (Int.cast : ℤ → ℝ)) := by
  have hne : (range (Int.cast : ℤ → ℝ)).Nonempty := ⟨0, 0, Int.cast_zero⟩
  refine le_antisymm ((Metric.le_infDist hne).mpr ?_) ?_
  · rintro _ ⟨z, rfl⟩
    simpa only [sawtoothWave_def, Real.dist_eq] using round_le x z
  · simpa only [sawtoothWave_def, Real.dist_eq] using
      Metric.infDist_le_dist_of_mem (x := x) (s := range (Int.cast : ℤ → ℝ)) ⟨round x, rfl⟩

private lemma lipschitzWith_sawtoothWave : LipschitzWith 1 sawtoothWave := by
  rw [funext sawtoothWave_eq_infDist]; exact Metric.lipschitz_infDist_pt _

private lemma abs_sawtoothWave_sub_le (x y : ℝ) :
    |sawtoothWave x - sawtoothWave y| ≤ |x - y| := by
  simpa only [ENNReal.coe_one, NNReal.coe_one, one_mul, Real.dist_eq] using
    lipschitzWith_sawtoothWave.dist_le_mul x y

private lemma continuous_sawtoothWave : Continuous sawtoothWave :=
  lipschitzWith_sawtoothWave.continuous

@[simp, grind =] theorem sawtoothWave_intCast (m : ℤ) : sawtoothWave (m : ℝ) = 0 := by
  simp [sawtoothWave_def]

@[simp, grind =] theorem sawtoothWave_zero : sawtoothWave 0 = 0 := by simp [sawtoothWave_def]

private lemma sawtoothWave_intCast_add_half (m : ℤ) :
    sawtoothWave ((m : ℝ) + 1 / 2) = 1 / 2 := by
  rw [add_comm (m : ℝ), sawtoothWave_def, round_add_intCast, one_div, round_two_inv]
  push_cast; norm_num

/-- Lacunary sawtooth-Weierstrass function
$f(t) = \frac{1}{8} \sum_{k=0}^\infty 4^{-(k+1)} \,\mathrm{dist}(16^{k+1} t, \mathbb{Z})$ on
$\mathbb{R}$. -/
noncomputable def weierstrassHolderFun (t : ℝ) : ℝ :=
  (1 / 8 : ℝ) * ∑' k : ℕ, ((4 : ℝ) ^ (k + 1))⁻¹ * sawtoothWave ((16 : ℝ) ^ (k + 1) * t)

/-- Definitional formula for `weierstrassHolderFun`. -/
theorem weierstrassHolderFun_def (t : ℝ) :
    weierstrassHolderFun t =
      (1 / 8 : ℝ) * ∑' k : ℕ, ((4 : ℝ) ^ (k + 1))⁻¹ * sawtoothWave ((16 : ℝ) ^ (k + 1) * t) := by
  rfl

/-- Lower oscillation constant $c_{\mathrm{osc}} = 1 / 600$ for
`weierstrassHolderFun`. -/
noncomputable def weierstrassHolderConst : ℝ := 1 / 600

/-- Definitional formula for `weierstrassHolderConst`. -/
theorem weierstrassHolderConst_def : weierstrassHolderConst = 1 / 600 := by rfl

/-- Positivity of `weierstrassHolderConst`. -/
theorem weierstrassHolderConst_pos : 0 < weierstrassHolderConst := by
  rw [weierstrassHolderConst_def]; norm_num

private lemma inv_four_pow_succ_eq (k : ℕ) :
    ((4 : ℝ) ^ (k + 1))⁻¹ = (4⁻¹ : ℝ) * (4⁻¹ : ℝ) ^ k := by rw [← inv_pow, pow_succ']

private lemma summable_weierstrassTerm (t : ℝ) :
    Summable (fun k : ℕ ↦ ((4 : ℝ) ^ (k + 1))⁻¹ * sawtoothWave ((16 : ℝ) ^ (k + 1) * t)) :=
  Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (by positivity) (sawtoothWave_nonneg _))
    (fun k ↦ by
      rw [inv_four_pow_succ_eq]
      exact mul_le_mul_of_nonneg_left (sawtoothWave_le_half _) (by positivity))
    (((summable_geometric_of_lt_one (by norm_num) (by norm_num : (4⁻¹ : ℝ) < 1)).mul_left
      (4⁻¹ : ℝ)).mul_right (1 / 2 : ℝ))

private lemma abs_sawtoothWave_sub_le_half (x y : ℝ) :
    |sawtoothWave x - sawtoothWave y| ≤ 1 / 2 :=
  abs_sub_le_iff.mpr ⟨by linarith [sawtoothWave_nonneg y, sawtoothWave_le_half x],
    by linarith [sawtoothWave_nonneg x, sawtoothWave_le_half y]⟩

private lemma summable_weierstrassDiff (t t' : ℝ) :
    Summable (fun k : ℕ ↦
      |((4 : ℝ) ^ (k + 1))⁻¹ * sawtoothWave ((16 : ℝ) ^ (k + 1) * t) -
        ((4 : ℝ) ^ (k + 1))⁻¹ * sawtoothWave ((16 : ℝ) ^ (k + 1) * t')|) :=
  Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
    (fun k ↦ by
      rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity), inv_four_pow_succ_eq]
      exact (mul_le_mul_of_nonneg_left ((abs_sawtoothWave_sub_le_half _ _).trans (by norm_num))
        (by positivity)).trans_eq (mul_one _))
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (4⁻¹ : ℝ) < 1)).mul_left (4⁻¹ : ℝ))

/-- `weierstrassHolderFun` is continuous on $\mathbb{R}$. -/
theorem continuous_weierstrassHolderFun : Continuous weierstrassHolderFun := by
  rw [funext weierstrassHolderFun_def]
  refine continuous_const.mul (continuous_tsum
    (fun _ ↦ continuous_const.mul
      (continuous_sawtoothWave.comp (continuous_const.mul continuous_id)))
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (4⁻¹ : ℝ) < 1)).mul_left (4⁻¹ : ℝ))
    fun k t ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (sawtoothWave_nonneg _)),
    inv_four_pow_succ_eq]
  nlinarith [sawtoothWave_le_half ((16 : ℝ) ^ (k + 1) * t),
    pow_pos (by norm_num : (0 : ℝ) < 4⁻¹) k]

/-- At $0$, `weierstrassHolderFun` vanishes. -/
@[simp, grind =] theorem weierstrassHolderFun_zero : weierstrassHolderFun 0 = 0 := by
  simp [weierstrassHolderFun_def]

/-- Nonnegativity and uniform upper bound $0 \le f(t) \le 1 / 48$ for
`weierstrassHolderFun`. -/
theorem weierstrassHolderFun_mem_Icc (t : ℝ) :
    weierstrassHolderFun t ∈ Icc (0 : ℝ) (1 / 48) := by
  have h0 : 0 ≤ weierstrassHolderFun t := by
    rw [weierstrassHolderFun_def]
    exact mul_nonneg (by norm_num)
      (tsum_nonneg fun _ ↦ mul_nonneg (by positivity) (sawtoothWave_nonneg _))
  refine ⟨h0, ?_⟩
  rw [weierstrassHolderFun_def]
  have hdom : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) * ((4⁻¹ : ℝ) * (4⁻¹ : ℝ) ^ k)) :=
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (4⁻¹ : ℝ) < 1)).mul_left
      (4⁻¹ : ℝ)).mul_left (1 / 2 : ℝ)
  have hle := (summable_weierstrassTerm t).tsum_le_tsum
    (fun k ↦ by
      rw [inv_four_pow_succ_eq, mul_comm (1 / 2 : ℝ)]
      exact mul_le_mul_of_nonneg_left (sawtoothWave_le_half _) (by positivity)) hdom
  have hsum : (∑' k : ℕ, (1 / 2 : ℝ) * ((4⁻¹ : ℝ) * (4⁻¹ : ℝ) ^ k)) = 1 / 6 := by
    rw [tsum_mul_left, tsum_mul_left,
      tsum_geometric_of_lt_one (by norm_num) (by norm_num : (4⁻¹ : ℝ) < 1)]; norm_num
  linarith

private lemma sum_four_pow_lt (K : ℕ) :
    (∑ k ∈ Finset.range K, (4 : ℝ) ^ (k + 1)) < (4 / 3 : ℝ) * (4 : ℝ) ^ K := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, show (4 : ℝ) ^ (K + 1) = 4 * (4 : ℝ) ^ K by ring]
    linarith [pow_pos (by norm_num : (0 : ℝ) < 4) K]

private lemma tsum_inv_four_pow_drop (K : ℕ) :
    (∑' k : ℕ, ((4 : ℝ) ^ (k + K + 1))⁻¹) = (1 / 3 : ℝ) * ((4 : ℝ) ^ K)⁻¹ := by
  have heq : (fun k : ℕ ↦ ((4 : ℝ) ^ (k + K + 1))⁻¹) =
      fun k : ℕ ↦ (((4 : ℝ) ^ K)⁻¹ * 4⁻¹) * (4⁻¹ : ℝ) ^ k := by
    ext k; rw [← inv_pow, ← inv_pow, pow_add, pow_add, pow_one]; ring
  rw [heq, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num : (4⁻¹ : ℝ) < 1)]
  ring

private lemma abs_tsum_le_tsum_abs {g : ℕ → ℝ} (hg : Summable (fun k ↦ |g k|)) :
    |∑' k, g k| ≤ ∑' k, |g k| := by
  simpa only [Real.norm_eq_abs] using
    norm_tsum_le_tsum_norm (f := g) (by simpa only [Real.norm_eq_abs] using hg)

private lemma sawtooth_term_lip (t t' : ℝ) (k : ℕ) :
    |((4 : ℝ) ^ (k + 1))⁻¹ * sawtoothWave ((16 : ℝ) ^ (k + 1) * t) -
      ((4 : ℝ) ^ (k + 1))⁻¹ * sawtoothWave ((16 : ℝ) ^ (k + 1) * t')| ≤
      (4 : ℝ) ^ (k + 1) * |t - t'| := by
  rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
  calc ((4 : ℝ) ^ (k + 1))⁻¹ * |sawtoothWave ((16 : ℝ) ^ (k + 1) * t) -
        sawtoothWave ((16 : ℝ) ^ (k + 1) * t')|
      ≤ ((4 : ℝ) ^ (k + 1))⁻¹ * |(16 : ℝ) ^ (k + 1) * t - (16 : ℝ) ^ (k + 1) * t'| :=
        mul_le_mul_of_nonneg_left (abs_sawtoothWave_sub_le _ _) (by positivity)
    _ = ((4 : ℝ) ^ (k + 1))⁻¹ * ((16 : ℝ) ^ (k + 1) * |t - t'|) := by
        rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
    _ = (4 : ℝ) ^ (k + 1) * |t - t'| := by
        have h16 : (16 : ℝ) ^ (k + 1) = (4 : ℝ) ^ (k + 1) * (4 : ℝ) ^ (k + 1) := by
          rw [← mul_pow]; norm_num
        have h4ne : (4 : ℝ) ^ (k + 1) ≠ 0 := by positivity
        rw [h16]; field_simp [h4ne]

private lemma exists_scale_sixteen {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1) :
    ∃ K : ℕ, ((16 : ℝ) ^ (K + 1))⁻¹ ≤ d ∧ d < ((16 : ℝ) ^ K)⁻¹ := by
  classical
  have hex : ∃ K : ℕ, ((16 : ℝ) ^ (K + 1))⁻¹ ≤ d := by
    obtain ⟨K, hK⟩ := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      (by norm_num : (16⁻¹ : ℝ) < 1)).eventually (ge_mem_nhds hd0) |>.exists
    exact ⟨K, (inv_pow (16 : ℝ) (K + 1)).symm.le.trans
      ((pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ K)).trans hK)⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  rcases eq_or_ne (Nat.find hex) 0 with h0 | hne
  · simpa [h0] using hd1
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hne
    exact not_le.mp (hm ▸ Nat.find_min hex (hm ▸ Nat.lt_succ_self m))

/-- Global $1/2$-Hölder inequality $|f(t) - f(t')| \le \sqrt{|t - t'|}$ for
`weierstrassHolderFun` on $\mathbb{R}$. -/
theorem abs_weierstrassHolderFun_sub_le_sqrt (t t' : ℝ) :
    |weierstrassHolderFun t - weierstrassHolderFun t'| ≤ √|t - t'| := by
  set d := |t - t'|
  rcases eq_or_lt_of_le (abs_nonneg (t - t')) with hd0 | hd0
  · simp [sub_eq_zero.mp (abs_eq_zero.mp hd0.symm)]
  rcases le_or_gt 1 d with hd1 | hd1
  · obtain ⟨ht0, ht1⟩ := weierstrassHolderFun_mem_Icc t
    obtain ⟨ht'0, ht'1⟩ := weierstrassHolderFun_mem_Icc t'
    exact (abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩ : _ ≤ (1 : ℝ)).trans
      (by simpa using Real.sqrt_le_sqrt hd1)
  · obtain ⟨K, hK_lo, hK_hi⟩ := exists_scale_sixteen hd0 hd1
    rw [weierstrassHolderFun_def, weierstrassHolderFun_def, ← mul_sub, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8),
      ← (summable_weierstrassTerm t).tsum_sub (summable_weierstrassTerm t')]
    have htri := abs_tsum_le_tsum_abs (summable_weierstrassDiff t t')
    rw [← (summable_weierstrassDiff t t').sum_add_tsum_nat_add (K + 1)] at htri
    have hhead : (∑ k ∈ Finset.range (K + 1),
        |((4 : ℝ) ^ (k + 1))⁻¹ * sawtoothWave ((16 : ℝ) ^ (k + 1) * t) -
          ((4 : ℝ) ^ (k + 1))⁻¹ * sawtoothWave ((16 : ℝ) ^ (k + 1) * t')|) ≤
        (4 / 3 : ℝ) * (4 : ℝ) ^ (K + 1) * d :=
      (Finset.sum_le_sum fun k _ ↦ sawtooth_term_lip t t' k).trans
        ((Finset.sum_mul (Finset.range (K + 1)) (fun k ↦ (4 : ℝ) ^ (k + 1)) d).symm.le.trans
          (mul_le_mul_of_nonneg_right (sum_four_pow_lt (K + 1)).le hd0.le))
    have htail : (∑' k : ℕ,
        |((4 : ℝ) ^ (k + (K + 1) + 1))⁻¹ * sawtoothWave ((16 : ℝ) ^ (k + (K + 1) + 1) * t) -
          ((4 : ℝ) ^ (k + (K + 1) + 1))⁻¹ * sawtoothWave ((16 : ℝ) ^ (k + (K + 1) + 1) * t')|) ≤
        (1 / 6 : ℝ) * ((4 : ℝ) ^ (K + 1))⁻¹ := by
      have hdom : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) * ((4 : ℝ) ^ (k + (K + 1) + 1))⁻¹) := by
        have hs := (summable_nat_add_iff (K + 2)).mpr
          (summable_geometric_of_lt_one (by norm_num) (by norm_num : (4⁻¹ : ℝ) < 1))
        refine Summable.mul_left (1 / 2) ?_
        simpa only [inv_pow, add_assoc] using hs
      refine (((summable_nat_add_iff (K + 1)).mpr (summable_weierstrassDiff t t')).tsum_le_tsum
        (fun k ↦ ?_) hdom).trans_eq ?_
      · rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity), mul_comm (1 / 2 : ℝ)]
        exact mul_le_mul_of_nonneg_left (abs_sawtoothWave_sub_le_half _ _) (by positivity)
      · rw [tsum_mul_left, tsum_inv_four_pow_drop (K + 1)]; ring
    have hsqrt_lo : ((4 : ℝ) ^ (K + 1))⁻¹ ≤ √d := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ ((4 : ℝ) ^ (K + 1))⁻¹),
        show (((4 : ℝ) ^ (K + 1))⁻¹) ^ 2 = ((16 : ℝ) ^ (K + 1))⁻¹ by
          rw [inv_pow, ← pow_mul, mul_comm, pow_mul]; norm_num]
      exact Real.sqrt_le_sqrt hK_lo
    have hsqrt_hi : (4 : ℝ) ^ (K + 1) * d ≤ 4 * √d := by
      have hd_lt : √d < ((4 : ℝ) ^ K)⁻¹ := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ ((4 : ℝ) ^ K)⁻¹),
          show (((4 : ℝ) ^ K)⁻¹) ^ 2 = ((16 : ℝ) ^ K)⁻¹ by
            rw [inv_pow, ← pow_mul, mul_comm, pow_mul]; norm_num]
        exact Real.sqrt_lt_sqrt hd0.le hK_hi
      have hmul : (4 : ℝ) ^ K * √d ≤ 1 := by
        have := mul_le_mul_of_nonneg_left hd_lt.le (by positivity : 0 ≤ (4 : ℝ) ^ K)
        rwa [mul_inv_cancel₀ (by positivity)] at this
      calc (4 : ℝ) ^ (K + 1) * d = (4 : ℝ) ^ (K + 1) * (√d * √d) := by
            rw [Real.mul_self_sqrt hd0.le]
        _ = 4 * ((4 : ℝ) ^ K * √d) * √d := by rw [pow_succ']; ring
        _ ≤ 4 * 1 * √d := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hmul (by norm_num)) (Real.sqrt_nonneg d)
        _ = 4 * √d := by ring
    linarith [Real.sqrt_nonneg d]

/-- Lower oscillation on every nontrivial closed subinterval of length at most $1$: for $a < b$
with $b - a \le 1$, there exist $t, t' \in [a, b]$ with
`weierstrassHolderConst * √(b - a) < |weierstrassHolderFun t - weierstrassHolderFun t'|`. -/
theorem exists_weierstrassHolderFun_oscillation_gt {a b : ℝ} (hab : a < b) (hlen : b - a ≤ 1) :
    ∃ t ∈ Icc a b, ∃ t' ∈ Icc a b,
      weierstrassHolderConst * √(b - a) < |weierstrassHolderFun t - weierstrassHolderFun t'| := by
  obtain ⟨K, hK_lo, hK_hi⟩ := exists_scale_sixteen (d := (b - a) / 32) (by linarith) (by linarith)
  set P : ℝ := (16 : ℝ) ^ (K + 1)
  have hP_pos : 0 < P := by positivity
  have hba_lo : 2 / P ≤ b - a := by
    have := (le_div_iff₀ (by norm_num : (0 : ℝ) < 32)).mp hK_lo
    rw [div_eq_mul_inv]; linarith
  have hba_hi : b - a < 512 / P := by
    rw [show ((16 : ℝ) ^ K)⁻¹ = 16 / P by dsimp [P]; rw [pow_succ']; field_simp] at hK_hi
    linarith [(div_lt_iff₀ (by norm_num : (0 : ℝ) < 32)).mp hK_hi,
      show (16 / P) * 32 = 512 / P by ring]
  set m : ℤ := ⌈P * a⌉
  set t : ℝ := (m : ℝ) / P
  set t' : ℝ := ((m : ℝ) + 1 / 2) / P
  have hm_lo : a * P ≤ (m : ℝ) := by linarith [Int.le_ceil (P * a)]
  have hm_hi : (m : ℝ) < a * P + 1 := by linarith [Int.ceil_lt_add_one (P * a)]
  have h2P : 2 ≤ (b - a) * P := (div_le_iff₀ hP_pos).mp hba_lo
  have ht_mem : t ∈ Icc a b :=
    ⟨(le_div_iff₀ hP_pos).mpr hm_lo, (div_le_iff₀ hP_pos).mpr (by linarith)⟩
  have ht'_mem : t' ∈ Icc a b :=
    ⟨ht_mem.1.trans ((div_le_div_iff_of_pos_right hP_pos).mpr (by linarith)),
      (div_le_iff₀ hP_pos).mpr (by linarith)⟩
  refine ⟨t, ht_mem, t', ht'_mem, ?_⟩
  rw [weierstrassHolderFun_def, weierstrassHolderFun_def, ← mul_sub, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8),
    ← (summable_weierstrassTerm t).tsum_sub (summable_weierstrassTerm t')]
  let termDiff : ℕ → ℝ := fun k ↦
    ((4 : ℝ) ^ (k + 1))⁻¹ * sawtoothWave ((16 : ℝ) ^ (k + 1) * t) -
      ((4 : ℝ) ^ (k + 1))⁻¹ * sawtoothWave ((16 : ℝ) ^ (k + 1) * t')
  change weierstrassHolderConst * √(b - a) < (1 / 8 : ℝ) * |∑' k : ℕ, termDiff k|
  have hsplit :=
    ((summable_weierstrassTerm t).sub (summable_weierstrassTerm t')).sum_add_tsum_nat_add (K + 1)
  have htail_zero : ∀ j : ℕ, termDiff (j + (K + 1)) = 0 := fun j ↦ by
    dsimp [termDiff]
    have hne : (16 : ℝ) ^ (K + 1) ≠ 0 := by positivity
    have h16t : (16 : ℝ) ^ (j + (K + 1) + 1) * t = (((16 : ℤ) ^ (j + 1) * m : ℤ) : ℝ) := by
      dsimp [t, P]
      rw [show (16 : ℝ) ^ (j + (K + 1) + 1) = (16 : ℝ) ^ (j + 1) * (16 : ℝ) ^ (K + 1) by
        rw [← pow_add]; congr 1; omega, Int.cast_mul, Int.cast_pow]
      push_cast; field_simp [hne]
    have h16t' : (16 : ℝ) ^ (j + (K + 1) + 1) * t' =
        (((16 : ℤ) ^ j * (16 * m + 8) : ℤ) : ℝ) := by
      dsimp [t', P]
      rw [show (16 : ℝ) ^ (j + (K + 1) + 1) = (16 : ℝ) ^ j * 16 * (16 : ℝ) ^ (K + 1) by
        rw [show j + (K + 1) + 1 = j + 1 + (K + 1) by omega, pow_add, pow_succ],
        Int.cast_mul, Int.cast_pow]
      push_cast; field_simp [hne]; ring
    rw [h16t, h16t', sawtoothWave_intCast, sawtoothWave_intCast, mul_zero, sub_self]
  have hK_term : |termDiff K| = (1 / 2 : ℝ) * ((4 : ℝ) ^ (K + 1))⁻¹ := by
    dsimp [termDiff]
    rw [mul_div_cancel₀ (m : ℝ) hP_pos.ne', mul_div_cancel₀ ((m : ℝ) + 1 / 2) hP_pos.ne',
      sawtoothWave_intCast, sawtoothWave_intCast_add_half, mul_zero, zero_sub, abs_neg,
      abs_of_nonneg (by positivity)]
    ring
  have hhead_le : |∑ k ∈ Finset.range K, termDiff k| ≤ (1 / 6 : ℝ) * ((4 : ℝ) ^ (K + 1))⁻¹ := by
    have hdiff_tt' : |t - t'| = (2 * P)⁻¹ := by
      rw [show t - t' = -(2 * P)⁻¹ by dsimp [t, t']; field_simp [hP_pos.ne']; ring, abs_neg,
        abs_of_nonneg (by positivity)]
    calc |∑ k ∈ Finset.range K, termDiff k|
        ≤ ∑ k ∈ Finset.range K, |termDiff k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range K, (4 : ℝ) ^ (k + 1) * (2 * P)⁻¹ :=
          Finset.sum_le_sum fun k _ ↦ hdiff_tt' ▸ sawtooth_term_lip t t' k
      _ = (∑ k ∈ Finset.range K, (4 : ℝ) ^ (k + 1)) * (2 * P)⁻¹ := (Finset.sum_mul _ _ _).symm
      _ ≤ ((4 / 3 : ℝ) * (4 : ℝ) ^ K) * (2 * P)⁻¹ :=
          mul_le_mul_of_nonneg_right (sum_four_pow_lt K).le (by positivity)
      _ = (1 / 6 : ℝ) * ((4 : ℝ) ^ (K + 1))⁻¹ := by
          have hP_eq : P = (4 : ℝ) ^ K * (4 : ℝ) ^ (K + 1) * 4 := by
            dsimp [P]; rw [show (16 : ℝ) = 4 * 4 by norm_num, mul_pow, pow_succ]; ring
          have h4K : (4 : ℝ) ^ K ≠ 0 := by positivity
          have h4K1 : (4 : ℝ) ^ (K + 1) ≠ 0 := by positivity
          rw [hP_eq]; field_simp [h4K, h4K1]; ring
  change (∑ k ∈ Finset.range (K + 1), termDiff k) + (∑' j : ℕ, termDiff (j + (K + 1))) =
    ∑' k : ℕ, termDiff k at hsplit
  rw [← hsplit, tsum_congr htail_zero, tsum_zero, add_zero, Finset.sum_range_succ]
  have hrev := abs_sub_abs_le_abs_sub (termDiff K) (-(∑ k ∈ Finset.range K, termDiff k))
  rw [abs_neg, sub_neg_eq_add, add_comm (termDiff K), hK_term] at hrev
  have hsqrt_hi : √(b - a) < 24 * ((4 : ℝ) ^ (K + 1))⁻¹ := by
    have hsqP : P = ((4 : ℝ) ^ (K + 1)) ^ 2 := by
      dsimp [P]; rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 24 * ((4 : ℝ) ^ (K + 1))⁻¹)]
    refine Real.sqrt_lt_sqrt (by linarith) (hba_hi.trans ?_)
    calc 512 / P < 576 / P := (div_lt_div_iff_of_pos_right hP_pos).mpr (by norm_num)
      _ = (24 * ((4 : ℝ) ^ (K + 1))⁻¹) ^ 2 := by rw [hsqP]; ring
  have hpos4 : 0 < ((4 : ℝ) ^ (K + 1))⁻¹ := by positivity
  rw [weierstrassHolderConst_def]
  linarith

end SawtoothWeierstrass

/-! ### Part 2: Level Chords and the Recursive Singular-Integral Function -/

section SingularIntegralHolder

private lemma exists_level_chord_of_rising_chain {f : ℝ → ℝ} {c a b : ℝ} {N : ℕ}
    (hc0 : 0 < c) (hc1 : c ≤ 1) (hab : a < b) (hN_ge2 : 2 ≤ N)
    (hN_gt : 16 / c ^ 2 < (N : ℝ)) (hN_le : (N : ℝ) ≤ 32 / c ^ 2)
    (hcont : ContinuousOn f (Icc a b))
    (hhold : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |f x - f y| ≤ √|x - y|)
    (u u' : Fin N → ℝ) (hu_mem : ∀ i, u i ∈ Icc a b) (hu'_mem : ∀ i, u' i ∈ Icc a b)
    (hu_lt : ∀ i, u i < u' i)
    (hu_sep : ∀ i (hi : i + 1 < N),
      (b - a) / (4 * (N : ℝ)) ≤ u ⟨i + 1, hi⟩ - u' ⟨i, Nat.lt_of_succ_lt hi⟩)
    (hrise : ∀ i, c * √((b - a) / (4 * (N : ℝ))) < f (u' i) - f (u i)) :
    ∃ x ∈ Icc a b, ∃ y ∈ Icc a b, x < y ∧ f x = f y ∧ (c ^ 4 / 128) * (b - a) ≤ y - x := by
  set d := b - a
  have hd_pos : 0 < d := sub_pos.mpr hab
  have hc2_pos : 0 < c ^ 2 := sq_pos_of_pos hc0
  have hc2_le1 : c ^ 2 ≤ 1 := by nlinarith [sq_nonneg c]
  have hN_pos : (0 : ℝ) < N := by positivity
  set L : ℝ := d / (4 * (N : ℝ))
  have hL_pos : 0 < L := by positivity
  have hL_ge_chord : (c ^ 4 / 128) * d ≤ c ^ 2 * L := by
    have hdiv : d / (32 / c ^ 2) ≤ d / (N : ℝ) :=
      div_le_div_of_nonneg_left hd_pos.le hN_pos hN_le
    have hrew : (c ^ 4 / 128) * d = (c ^ 2 / 4) * (d / (32 / c ^ 2)) := by
      field_simp [hc2_pos.ne']; ring
    have hrewL : c ^ 2 * L = (c ^ 2 / 4) * (d / (N : ℝ)) := by dsimp [L]; ring
    linarith [mul_le_mul_of_nonneg_left hdiv (by positivity : 0 ≤ c ^ 2 / 4)]
  have hgap : ∀ i : Fin N, (c ^ 4 / 128) * d ≤ u' i - u i := fun i ↦ by
    have h2 := hhold (u' i) (hu'_mem i) (u i) (hu_mem i)
    rw [abs_of_pos (sub_pos.mpr (hu_lt i))] at h2
    have hsq := mul_self_lt_mul_self (by positivity) ((hrise i).trans_le ((le_abs_self _).trans h2))
    rw [mul_mul_mul_comm, Real.mul_self_sqrt hL_pos.le,
      Real.mul_self_sqrt (sub_pos.mpr (hu_lt i)).le, ← sq] at hsq
    exact hL_ge_chord.trans hsq.le
  by_cases hdrop : ∃ i : ℕ, ∃ hi : i + 1 < N,
      f (u ⟨i + 1, hi⟩) ≤ f (u' ⟨i, Nat.lt_of_succ_lt hi⟩)
  · obtain ⟨i, hi, hle_f⟩ := hdrop
    let i₀ : Fin N := ⟨i, Nat.lt_of_succ_lt hi⟩
    let i₁ : Fin N := ⟨i + 1, hi⟩
    have hsep_i : L ≤ u i₁ - u' i₀ := hu_sep i hi
    have hc2L_le_L : c ^ 2 * L ≤ L := by nlinarith
    rcases le_or_gt (f (u i₀)) (f (u i₁)) with hbase | hbase
    · have hsub : Icc (u i₀) (u' i₀) ⊆ Icc a b := Icc_subset_Icc (hu_mem i₀).1 (hu'_mem i₀).2
      obtain ⟨x, hx_mem, hfx⟩ :=
        intermediate_value_Icc (hu_lt i₀).le (hcont.mono hsub) ⟨hbase, hle_f⟩
      exact ⟨x, hsub hx_mem, u i₁, hu_mem i₁, by linarith [hx_mem.2], hfx, by linarith [hx_mem.2]⟩
    · have hsub : Icc (u' i₀) (u i₁) ⊆ Icc a b :=
        Icc_subset_Icc ((hu_mem i₀).1.trans (hu_lt i₀).le) (hu_mem i₁).2
      have hfu_le : f (u i₀) ≤ f (u' i₀) := by
        linarith [hrise i₀, mul_nonneg hc0.le (Real.sqrt_nonneg L)]
      obtain ⟨y, hy_mem, hfy⟩ :=
        intermediate_value_Icc' (by linarith) (hcont.mono hsub) ⟨hbase.le, hfu_le⟩
      exact ⟨u i₀, hu_mem i₀, y, hsub hy_mem, (hu_lt i₀).trans_le hy_mem.1, hfy.symm,
        by linarith [hgap i₀, hy_mem.1]⟩
  · push Not at hdrop
    obtain ⟨M, hNM⟩ := Nat.exists_eq_add_of_le hN_ge2
    have hN_eq : N = (M + 1) + 1 := by omega
    subst hN_eq
    let K := M + 1
    have htel : ∀ m (hm : m < K + 1),
        (m : ℝ) * (c * √L) ≤ f (u' ⟨m, hm⟩) - f (u' ⟨0, Nat.zero_lt_succ K⟩) := by
      intro m; induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm; push_cast
        linarith [ih (Nat.lt_of_succ_lt hm), hdrop m hm, hrise ⟨m + 1, hm⟩]
    have htot := htel K (Nat.lt_succ_self K)
    have htop_le : f (u' ⟨K, Nat.lt_succ_self K⟩) - f (u' ⟨0, Nat.zero_lt_succ K⟩) ≤ √d := by
      have ha1 := hu'_mem ⟨K, Nat.lt_succ_self K⟩
      have ha0 := hu'_mem ⟨0, Nat.zero_lt_succ K⟩
      exact (le_abs_self _).trans ((hhold _ ha1 _ ha0).trans (Real.sqrt_le_sqrt
        (abs_sub_le_iff.mpr ⟨by linarith [ha1.2, ha0.1], by linarith [ha0.2, ha1.1]⟩)))
    have hK_ge_half : ((K + 1 : ℕ) : ℝ) / 2 ≤ (K : ℝ) := by
      have hk1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast Nat.succ_pos M
      push_cast; linarith
    have hchain_le : (((K + 1 : ℕ) : ℝ) / 2) * (c * √L) ≤ (K : ℝ) * (c * √L) :=
      mul_le_mul_of_nonneg_right hK_ge_half (by positivity)
    have hmid : (((K + 1 : ℕ) : ℝ) / 2) * (c * √L) = (c / 4) * (√((K + 1 : ℕ) : ℝ) * √d) := by
      have hsqrtL : √L = √d / (2 * √((K + 1 : ℕ) : ℝ)) := by
        change √(d / (4 * ((K + 1 : ℕ) : ℝ))) = _
        rw [show (4 : ℝ) * ((K + 1 : ℕ) : ℝ) = (2 * √((K + 1 : ℕ) : ℝ)) ^ 2 by
          rw [mul_pow, Real.sq_sqrt (by positivity)]; ring,
          Real.sqrt_div hd_pos.le, Real.sqrt_sq (by positivity)]
      have hsqrtK_pos : 0 < √((K + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
      have hsqK := Real.mul_self_sqrt (by positivity : 0 ≤ ((K + 1 : ℕ) : ℝ))
      rw [hsqrtL]; field_simp [hsqrtK_pos.ne']; nlinarith [hsqK]
    have hgt_one : 1 < (c / 4) * √((K + 1 : ℕ) : ℝ) := by
      have h4c_lt : 4 / c < √((K + 1 : ℕ) : ℝ) := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ 4 / c)]
        exact Real.sqrt_lt_sqrt (by positivity) (by calc (4 / c) ^ 2 = 16 / c ^ 2 := by ring
          _ < ((K + 1 : ℕ) : ℝ) := hN_gt)
      linarith [mul_lt_mul_of_pos_left h4c_lt (by positivity : 0 < c / 4),
        show (c / 4) * (4 / c) = 1 by field_simp [hc0.ne']]
    have hgt_sqrtd : √d < (c / 4) * (√((K + 1 : ℕ) : ℝ) * √d) := by
      calc √d = 1 * √d := (one_mul _).symm
        _ < ((c / 4) * √((K + 1 : ℕ) : ℝ)) * √d :=
            mul_lt_mul_of_pos_right hgt_one (Real.sqrt_pos.mpr hd_pos)
        _ = (c / 4) * (√((K + 1 : ℕ) : ℝ) * √d) := by ring
    exact absurd (hgt_sqrtd.trans_le (hmid.symm.trans_le (hchain_le.trans (htot.trans htop_le))))
      (lt_irrefl _)

/-- Every nontrivial closed subinterval $[a, b]$ of length at most $1$ contains points $u < v$ with
`weierstrassHolderFun u = weierstrassHolderFun v` and
`(weierstrassHolderConst ^ 4 / 128) * (b - a) ≤ v - u`. -/
theorem exists_weierstrassHolderFun_level_chord {a b : ℝ} (hab : a < b) (hlen : b - a ≤ 1) :
    ∃ u ∈ Icc a b, ∃ v ∈ Icc a b, u < v ∧
      weierstrassHolderFun u = weierstrassHolderFun v ∧
      (weierstrassHolderConst ^ 4 / 128) * (b - a) ≤ v - u := by
  classical
  let c := weierstrassHolderConst
  have hc0 : 0 < c := weierstrassHolderConst_pos
  have hc1 : c ≤ 1 := by dsimp [c]; rw [weierstrassHolderConst_def]; norm_num
  have hc2_pos : 0 < c ^ 2 := sq_pos_of_pos hc0
  set d := b - a
  have hd_pos : 0 < d := sub_pos.mpr hab
  set N : ℕ := ⌊16 / c ^ 2⌋₊ + 1
  have hN_gt : 16 / c ^ 2 < (N : ℝ) := by dsimp [N]; push_cast; exact Nat.lt_floor_add_one _
  have hN_le : (N : ℝ) ≤ 32 / c ^ 2 := by
    have hfl : (⌊16 / c ^ 2⌋₊ : ℝ) ≤ 16 / c ^ 2 := Nat.floor_le (by positivity)
    have h16 : (1 : ℝ) ≤ 16 / c ^ 2 := (le_div_iff₀ hc2_pos).mpr (by nlinarith [sq_nonneg c])
    dsimp [N]; push_cast; linarith [show 16 / c ^ 2 + 16 / c ^ 2 = 32 / c ^ 2 by ring]
  have hN_ge2 : 2 ≤ N := by
    have : (16 : ℝ) ≤ 16 / c ^ 2 := (le_div_iff₀ hc2_pos).mpr (by nlinarith [sq_nonneg c])
    have hfl : 16 ≤ ⌊16 / c ^ 2⌋₊ := Nat.le_floor this
    omega
  let L : ℝ := d / (4 * (N : ℝ))
  have hL_pos : 0 < L := by positivity
  let aSub : Fin (2 * N) → ℝ := fun j ↦ a + 2 * (j.1 : ℝ) * L
  let bSub : Fin (2 * N) → ℝ := fun j ↦ a + (2 * (j.1 : ℝ) + 1) * L
  have hSub_in : ∀ j : Fin (2 * N), a ≤ aSub j ∧ aSub j < bSub j ∧ bSub j ≤ b := fun j ↦ by
    have hj_lt : (j.1 : ℝ) + 1 ≤ 2 * (N : ℝ) := by exact_mod_cast j.2
    have hadd_nn : 0 ≤ 2 * (j.1 : ℝ) * L := by positivity
    refine ⟨by dsimp [aSub]; linarith, by dsimp [aSub, bSub]; linarith, ?_⟩
    dsimp [bSub, L]
    have hcoef : (2 * (j.1 : ℝ) + 1) * (d / (4 * (N : ℝ))) ≤ d :=
      (mul_le_mul_of_nonneg_right (by linarith : 2 * (j.1 : ℝ) + 1 ≤ 4 * (N : ℝ))
        (by positivity)).trans_eq (mul_div_cancel₀ d (by positivity))
    linarith
  have hex_pq : ∀ j : Fin (2 * N), ∃ p ∈ Icc (aSub j) (bSub j), ∃ q ∈ Icc (aSub j) (bSub j),
      p < q ∧ c * √L < |weierstrassHolderFun q - weierstrassHolderFun p| := fun j ↦ by
    obtain ⟨_, hlt, _⟩ := hSub_in j
    obtain ⟨t, ht, t', ht', hgt⟩ :=
      exists_weierstrassHolderFun_oscillation_gt hlt (by dsimp [aSub, bSub] at *; linarith [hlen])
    rw [show bSub j - aSub j = L by dsimp [aSub, bSub]; ring] at hgt
    rcases lt_trichotomy t t' with htt' | rfl | htt'
    · exact ⟨t, ht, t', ht', htt', by rwa [abs_sub_comm]⟩
    · simp only [sub_self, abs_zero] at hgt; exact absurd hgt (not_lt_of_ge (by positivity))
    · exact ⟨t', ht', t, ht, htt', hgt⟩
  choose p hp_mem q hq_mem hpq_lt hpq_osc using hex_pq
  let S_pos : Finset (Fin (2 * N)) :=
    Finset.univ.filter fun j ↦ weierstrassHolderFun (p j) < weierstrassHolderFun (q j)
  let S_neg : Finset (Fin (2 * N)) :=
    Finset.univ.filter fun j ↦ weierstrassHolderFun (q j) ≤ weierstrassHolderFun (p j)
  have hcard_sum : S_pos.card + S_neg.card = 2 * N := by
    have hunion : S_pos ∪ S_neg = Finset.univ := by
      ext j; simp only [S_pos, S_neg, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and]
      exact iff_of_true (lt_or_ge _ _) trivial
    have hdisj : Disjoint S_pos S_neg :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by linarith
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_fin]
  have hsep_aux : ∀ {M : ℕ} (emb : Fin M ↪o Fin (2 * N)) (hcard : N ≤ M) (i : ℕ) (hi : i + 1 < N),
      L ≤ p (emb ⟨i + 1, hi.trans_le hcard⟩) -
        q (emb ⟨i, (Nat.lt_of_succ_lt hi).trans_le hcard⟩) := by
    intro M emb hcard i hi
    have hlt_idx : (emb ⟨i, (Nat.lt_of_succ_lt hi).trans_le hcard⟩).1 + 1 ≤
        (emb ⟨i + 1, hi.trans_le hcard⟩).1 := emb.strictMono (Nat.lt_succ_self i)
    have hcast : ((emb ⟨i, (Nat.lt_of_succ_lt hi).trans_le hcard⟩).1 : ℝ) + 1 ≤
        ((emb ⟨i + 1, hi.trans_le hcard⟩).1 : ℝ) := by exact_mod_cast hlt_idx
    have hq_hi := (hq_mem (emb ⟨i, (Nat.lt_of_succ_lt hi).trans_le hcard⟩)).2
    have hp_lo := (hp_mem (emb ⟨i + 1, hi.trans_le hcard⟩)).1
    dsimp [aSub, bSub] at hp_lo hq_hi; nlinarith
  rcases le_or_gt N S_pos.card with hpos_big | hpos_small
  · let emb := S_pos.orderEmbOfFin rfl
    let idx : Fin N → Fin (2 * N) := fun i ↦ emb ⟨i.1, i.2.trans_le hpos_big⟩
    refine exists_level_chord_of_rising_chain (f := weierstrassHolderFun) hc0 hc1 hab hN_ge2
      hN_gt hN_le continuous_weierstrassHolderFun.continuousOn
      (fun x _ y _ ↦ abs_weierstrassHolderFun_sub_le_sqrt x y)
      (fun i ↦ p (idx i)) (fun i ↦ q (idx i))
      (fun i ↦ ⟨(hSub_in (idx i)).1.trans (hp_mem (idx i)).1,
        (hp_mem (idx i)).2.trans (hSub_in (idx i)).2.2⟩)
      (fun i ↦ ⟨(hSub_in (idx i)).1.trans (hq_mem (idx i)).1,
        (hq_mem (idx i)).2.trans (hSub_in (idx i)).2.2⟩)
      (fun i ↦ hpq_lt (idx i)) (hsep_aux emb hpos_big) fun i ↦ ?_
    have hmem_pos : idx i ∈ S_pos := S_pos.orderEmbOfFin_mem rfl ⟨i.1, i.2.trans_le hpos_big⟩
    have hlt_f : weierstrassHolderFun (p (idx i)) < weierstrassHolderFun (q (idx i)) :=
      (Finset.mem_filter.mp hmem_pos).2
    have hosc := hpq_osc (idx i)
    rwa [abs_of_pos (sub_pos.mpr hlt_f)] at hosc
  · have hneg_big : N ≤ S_neg.card := by omega
    let emb := S_neg.orderEmbOfFin rfl
    let idx : Fin N → Fin (2 * N) := fun i ↦ emb ⟨i.1, i.2.trans_le hneg_big⟩
    obtain ⟨u, hu, v, hv, huv, hfuv, hlen_uv⟩ :=
      exists_level_chord_of_rising_chain (f := fun t ↦ -weierstrassHolderFun t) hc0 hc1 hab hN_ge2
        hN_gt hN_le continuous_weierstrassHolderFun.neg.continuousOn
        (fun x _ y _ ↦ by
          simpa only [neg_sub_neg, abs_sub_comm] using abs_weierstrassHolderFun_sub_le_sqrt x y)
        (fun i ↦ p (idx i)) (fun i ↦ q (idx i))
        (fun i ↦ ⟨(hSub_in (idx i)).1.trans (hp_mem (idx i)).1,
          (hp_mem (idx i)).2.trans (hSub_in (idx i)).2.2⟩)
        (fun i ↦ ⟨(hSub_in (idx i)).1.trans (hq_mem (idx i)).1,
          (hq_mem (idx i)).2.trans (hSub_in (idx i)).2.2⟩)
        (fun i ↦ hpq_lt (idx i)) (hsep_aux emb hneg_big) fun i ↦ by
          have hmem_neg : idx i ∈ S_neg :=
            S_neg.orderEmbOfFin_mem rfl ⟨i.1, i.2.trans_le hneg_big⟩
          have hle_f : weierstrassHolderFun (q (idx i)) ≤ weierstrassHolderFun (p (idx i)) :=
            (Finset.mem_filter.mp hmem_neg).2
          have hosc := hpq_osc (idx i)
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle_f)] at hosc
          change c * √L < _
          linarith [hosc]
    exact ⟨u, hu, v, hv, huv, neg_inj.mp hfuv, hlen_uv⟩

private noncomputable def chordStep (p : ℝ × ℝ) : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) := by
  classical
  exact if h : p.1 < p.2 ∧ p.2 - p.1 ≤ 1 then
    let u := (exists_weierstrassHolderFun_level_chord h.1 h.2).choose
    let v := (exists_weierstrassHolderFun_level_chord h.1 h.2).choose_spec.2.choose
    ((u, v), (p.1, u), (v, p.2))
  else ((p.1, p.1), (p.1, p.1), (p.2, p.2))

private lemma chordStep_spec {p : ℝ × ℝ} (hab : p.1 ≤ p.2) (hlen : p.2 - p.1 ≤ 1) :
    let s := chordStep p
    p.1 ≤ s.2.1.2 ∧ s.2.1.2 ≤ s.2.2.1 ∧ s.2.2.1 ≤ p.2 ∧
    s.2.1.1 = p.1 ∧ s.2.2.2 = p.2 ∧ s.1.1 = s.2.1.2 ∧ s.1.2 = s.2.2.1 ∧
    weierstrassHolderFun s.1.1 = weierstrassHolderFun s.1.2 ∧
    (s.2.1.2 - p.1) + (p.2 - s.2.2.1) ≤
      (1 - weierstrassHolderConst ^ 4 / 128) * (p.2 - p.1) := by
  classical
  rcases p with ⟨a, b⟩; dsimp [chordStep]; split_ifs with h
  · set hex := exists_weierstrassHolderFun_level_chord h.1 h.2
    obtain ⟨hv_mem, huv, hfuv, hchord⟩ := hex.choose_spec.2.choose_spec
    exact ⟨hex.choose_spec.1.1, huv.le, hv_mem.2, rfl, rfl, rfl, rfl, hfuv, by linarith⟩
  · have heq : a = b := le_antisymm hab (le_of_not_gt fun hlt ↦ h ⟨hlt, hlen⟩)
    subst heq; simp

private noncomputable def chordRem (a b : ℝ) : List Bool → ℝ × ℝ
  | [] => (a, b)
  | u :: w => if u then (chordStep (chordRem a b w)).2.2 else (chordStep (chordRem a b w)).2.1

/-- Level-chord subinterval associated to binary tree address `w` inside $[a, b]$. -/
noncomputable def chordChosen (a b : ℝ) (w : List Bool) : ℝ × ℝ :=
  (chordStep (chordRem a b w)).1

private lemma chordRem_valid {a b : ℝ} (hab : a ≤ b) (hlen : b - a ≤ 1) :
    ∀ w : List Bool,
      a ≤ (chordRem a b w).1 ∧ (chordRem a b w).1 ≤ (chordRem a b w).2 ∧
        (chordRem a b w).2 ≤ b
  | [] => ⟨le_rfl, hab, le_rfl⟩
  | u :: w => by
    obtain ⟨h1, h2, h3⟩ := chordRem_valid hab hlen w
    have hsp := chordStep_spec h2 (by linarith)
    dsimp [chordRem]; cases u <;> dsimp
    · exact ⟨h1.trans (by linarith [hsp.2.2.2.1]),
        by linarith [hsp.1, hsp.2.2.2.1], hsp.2.1.trans (hsp.2.2.1.trans h3)⟩
    · exact ⟨h1.trans (hsp.1.trans hsp.2.1),
        by linarith [hsp.2.2.1, hsp.2.2.2.2.1], by linarith [h3, hsp.2.2.2.2.1]⟩

private lemma chordRem_append_sub {a b : ℝ} (hab : a ≤ b) (hlen : b - a ≤ 1) :
    ∀ (v w : List Bool),
      (chordRem a b w).1 ≤ (chordRem a b (v ++ w)).1 ∧
        (chordRem a b (v ++ w)).2 ≤ (chordRem a b w).2
  | [], _ => ⟨le_rfl, le_rfl⟩
  | u :: v, w => by
    obtain ⟨ih1, ih2⟩ := chordRem_append_sub hab hlen v w
    obtain ⟨h1, h2, h3⟩ := chordRem_valid hab hlen (v ++ w)
    have hsp := chordStep_spec h2 (by linarith)
    dsimp [chordRem]; cases u <;> dsimp
    · exact ⟨ih1.trans (by linarith [hsp.2.2.2.1]), (hsp.2.1.trans hsp.2.2.1).trans ih2⟩
    · exact ⟨ih1.trans (hsp.1.trans hsp.2.1), by linarith [hsp.2.2.2.2.1]⟩

private lemma chordChosen_in_chordRem {a b : ℝ} (hab : a ≤ b) (hlen : b - a ≤ 1) (w : List Bool) :
    (chordRem a b w).1 ≤ (chordChosen a b w).1 ∧ (chordChosen a b w).2 ≤ (chordRem a b w).2 := by
  obtain ⟨h1, h2, h3⟩ := chordRem_valid hab hlen w
  have hsp := chordStep_spec h2 (by linarith)
  dsimp [chordChosen]
  exact ⟨by linarith [hsp.1, hsp.2.2.2.2.2.1], by linarith [hsp.2.2.1, hsp.2.2.2.2.2.2.1]⟩

/-- Endpoint bounds and equal-value property of `chordChosen a b w`. -/
theorem chordChosen_spec {a b : ℝ} (hab : a ≤ b) (hlen : b - a ≤ 1) (w : List Bool) :
    let q := chordChosen a b w
    a ≤ q.1 ∧ q.1 ≤ q.2 ∧ q.2 ≤ b ∧ weierstrassHolderFun q.1 = weierstrassHolderFun q.2 := by
  obtain ⟨h1, h2, h3⟩ := chordRem_valid hab hlen w
  have hsp := chordStep_spec h2 (by linarith)
  dsimp [chordChosen]
  exact ⟨h1.trans (by linarith [hsp.1, hsp.2.2.2.2.2.1]),
    by linarith [hsp.2.1, hsp.2.2.2.2.2.1, hsp.2.2.2.2.2.2.1],
    by linarith [h3, hsp.2.2.1, hsp.2.2.2.2.2.2.1], hsp.2.2.2.2.2.2.2.1⟩

private lemma suffix_trichotomy (w₁ w₂ : List Bool) :
    w₁ = w₂ ∨ (∃ u, u ++ w₁ = w₂ ∧ u ≠ []) ∨ (∃ u, u ++ w₂ = w₁ ∧ u ≠ []) ∨
      (∃ v₁ v₂ b₁ b₂ w, b₁ ≠ b₂ ∧ w₁ = v₁ ++ (b₁ :: w) ∧ w₂ = v₂ ++ (b₂ :: w)) := by
  have hrev : ∀ r₁ r₂ : List Bool, r₁ = r₂ ∨ (∃ s, r₁ ++ s = r₂ ∧ s ≠ []) ∨
      (∃ s, r₂ ++ s = r₁ ∧ s ≠ []) ∨
      (∃ p b₁ b₂ s₁ s₂, b₁ ≠ b₂ ∧ r₁ = p ++ b₁ :: s₁ ∧ r₂ = p ++ b₂ :: s₂) := by
    intro r₁; induction r₁ with
    | nil =>
      rintro (_ | ⟨b, s⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨b :: s, rfl, List.cons_ne_nil b s⟩)
    | cons a₁ t₁ ih =>
      rintro (_ | ⟨a₂, t₂⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨a₁ :: t₁, rfl, List.cons_ne_nil a₁ t₁⟩))
      · by_cases ha : a₁ = a₂
        · subst ha
          rcases ih t₂ with rfl | ⟨s, hs, hne⟩ | ⟨s, hs, hne⟩ | ⟨p, b₁, b₂, s₁, s₂, hne, h1, h2⟩
          · exact Or.inl rfl
          · exact Or.inr (Or.inl ⟨s, by simp [hs], hne⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨s, by simp [hs], hne⟩))
          · exact Or.inr (Or.inr (Or.inr
              ⟨a₁ :: p, b₁, b₂, s₁, s₂, hne, by simp [h1], by simp [h2]⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨[], a₁, a₂, t₁, t₂, ha, rfl, rfl⟩))
  rcases hrev w₁.reverse w₂.reverse with h | ⟨s, hs, hne⟩ | ⟨s, hs, hne⟩ |
      ⟨p, b₁, b₂, s₁, s₂, hne, h1, h2⟩
  · exact Or.inl (List.reverse_injective h)
  · exact Or.inr (Or.inl ⟨s.reverse, by simpa [List.reverse_append] using congrArg List.reverse hs,
      fun hc ↦ hne (List.reverse_eq_nil_iff.mp hc)⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨s.reverse,
      by simpa [List.reverse_append] using congrArg List.reverse hs,
      fun hc ↦ hne (List.reverse_eq_nil_iff.mp hc)⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨s₁.reverse, s₂.reverse, b₁, b₂, p.reverse, hne,
      by simpa [List.reverse_append, List.append_assoc] using congrArg List.reverse h1,
      by simpa [List.reverse_append, List.append_assoc] using congrArg List.reverse h2⟩))

/-- Non-overlapping ordering of `chordChosen a b w₁` and `chordChosen a b w₂` for `w₁ ≠ w₂`. -/
theorem chordChosen_order {a b : ℝ} (hab : a ≤ b) (hlen : b - a ≤ 1)
    (w₁ w₂ : List Bool) (hne : w₁ ≠ w₂) :
    (chordChosen a b w₁).2 ≤ (chordChosen a b w₂).1 ∨
      (chordChosen a b w₂).2 ≤ (chordChosen a b w₁).1 := by
  have hanc : ∀ {u w : List Bool}, u ≠ [] →
      (chordChosen a b (u ++ w)).2 ≤ (chordChosen a b w).1 ∨
        (chordChosen a b w).2 ≤ (chordChosen a b (u ++ w)).1 := by
    intro u w hu
    obtain ⟨v, dir, rfl⟩ : ∃ v dir, u = v ++ [dir] := by
      cases u using List.reverseRecOn with
      | nil => exact absurd rfl hu
      | append_singleton v dir => exact ⟨v, dir, rfl⟩
    rw [List.append_assoc, List.singleton_append]
    have hch := chordChosen_in_chordRem hab hlen (v ++ dir :: w)
    have hsub := chordRem_append_sub hab hlen v (dir :: w)
    obtain ⟨_, h2, _⟩ := chordRem_valid hab hlen w
    have hsp := chordStep_spec h2 (by linarith)
    cases dir
    · exact Or.inl (hch.2.trans (hsub.2.trans
        (by dsimp [chordRem, chordChosen]; linarith [hsp.2.2.2.2.2.1])))
    · exact Or.inr ((by dsimp [chordRem, chordChosen]; linarith [hsp.2.2.2.2.2.2.1] :
        (chordChosen a b w).2 ≤ (chordRem a b (true :: w)).1).trans (hsub.1.trans hch.1))
  rcases suffix_trichotomy w₁ w₂ with rfl | ⟨u, rfl, hu⟩ | ⟨u, rfl, hu⟩ |
      ⟨v₁, v₂, b₁, b₂, w, hb, rfl, rfl⟩
  · exact absurd rfl hne
  · exact Or.symm (hanc hu)
  · exact hanc hu
  · have hch1 := chordChosen_in_chordRem hab hlen (v₁ ++ b₁ :: w)
    have hch2 := chordChosen_in_chordRem hab hlen (v₂ ++ b₂ :: w)
    have hsub1 := chordRem_append_sub hab hlen v₁ (b₁ :: w)
    have hsub2 := chordRem_append_sub hab hlen v₂ (b₂ :: w)
    obtain ⟨_, h2, _⟩ := chordRem_valid hab hlen w
    have hsp := chordStep_spec h2 (by linarith)
    cases b₁ <;> cases b₂
    · exact absurd rfl hb
    · exact Or.inl (hch1.2.trans (hsub1.2.trans (hsp.2.1.trans (hsub2.1.trans hch2.1))))
    · exact Or.inr (hch2.2.trans (hsub2.2.trans (hsp.2.1.trans (hsub1.1.trans hch1.1))))
    · exact absurd rfl hb

private lemma chordExhaust_diff_subset {a b : ℝ} (hab : a ≤ b) (hlen : b - a ≤ 1) :
    ∀ m : ℕ, Icc a b \ (⋃ (w : List Bool) (_ : w.length < m),
        Icc (chordChosen a b w).1 (chordChosen a b w).2) ⊆
      ⋃ w : List.Vector Bool m, Icc (chordRem a b w.1).1 (chordRem a b w.1).2
  | 0 => fun _ ⟨hx, _⟩ ↦ mem_iUnion.mpr ⟨⟨[], rfl⟩, hx⟩
  | m + 1 => fun x ⟨hx_ab, hx_not⟩ ↦ by
    have hx_prev : x ∉ ⋃ (w : List Bool) (_ : w.length < m),
        Icc (chordChosen a b w).1 (chordChosen a b w).2 := fun hmem ↦
      hx_not <| mem_iUnion₂.mpr <| let ⟨w, hw, hxw⟩ := mem_iUnion₂.mp hmem
        ⟨w, Nat.lt_succ_of_lt hw, hxw⟩
    obtain ⟨w, hxw⟩ := mem_iUnion.mp (chordExhaust_diff_subset hab hlen m ⟨hx_ab, hx_prev⟩)
    have hx_not_w : x ∉ Icc (chordChosen a b w.1).1 (chordChosen a b w.1).2 := fun hmem ↦
      hx_not <| mem_iUnion₂.mpr ⟨w.1, by simp [w.2], hmem⟩
    obtain ⟨_, h2, _⟩ := chordRem_valid hab hlen w.1
    have hsp := chordStep_spec h2 (by linarith)
    rcases lt_or_ge x (chordChosen a b w.1).1 with hleft | hright
    · refine mem_iUnion.mpr ⟨⟨false :: w.1, by simp [w.2]⟩, ?_⟩
      dsimp [chordRem, chordChosen] at hleft ⊢
      exact ⟨by linarith [hxw.1, hsp.2.2.2.1], by linarith [hleft, hsp.2.2.2.2.2.1]⟩
    · have hgt : (chordChosen a b w.1).2 < x := lt_of_not_ge fun hle ↦ hx_not_w ⟨hright, hle⟩
      refine mem_iUnion.mpr ⟨⟨true :: w.1, by simp [w.2]⟩, ?_⟩
      dsimp [chordRem, chordChosen] at hgt ⊢
      exact ⟨by linarith [hgt, hsp.2.2.2.2.2.2.1], by linarith [hxw.2, hsp.2.2.2.2.1]⟩

private lemma sum_chordRem_len_le {a b : ℝ} (hab : a ≤ b) (hlen : b - a ≤ 1) :
    ∀ m : ℕ, (∑ w : List.Vector Bool m, ((chordRem a b w.1).2 - (chordRem a b w.1).1)) ≤
      (1 - weierstrassHolderConst ^ 4 / 128) ^ m * (b - a)
  | 0 => by rw [Fintype.sum_subsingleton _ ⟨[], rfl⟩]; simp [chordRem]
  | m + 1 => by
    let e : Bool × List.Vector Bool m ≃ List.Vector Bool (m + 1) :=
      { toFun := fun p ↦ ⟨p.1 :: p.2.1, by simp [p.2.2]⟩
        invFun := fun v ↦ (v.head, v.tail)
        left_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl
        right_inv := fun ⟨l, hl⟩ ↦ by cases l with | nil => cases hl | cons _ _ => rfl }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Fintype.sum_bool]
    dsimp [e, chordRem]; rw [← Finset.sum_add_distrib]
    have hstep_sum : (∑ x : List.Vector Bool m,
        (((chordStep (chordRem a b x.1)).2.2.2 - (chordStep (chordRem a b x.1)).2.2.1) +
          ((chordStep (chordRem a b x.1)).2.1.2 - (chordStep (chordRem a b x.1)).2.1.1))) ≤
        ∑ x : List.Vector Bool m, (1 - weierstrassHolderConst ^ 4 / 128) *
          ((chordRem a b x.1).2 - (chordRem a b x.1).1) :=
      Finset.sum_le_sum fun x _ ↦ by
        obtain ⟨_, h2, _⟩ := chordRem_valid hab hlen x.1
        have hsp := chordStep_spec h2 (by linarith)
        linarith [hsp.2.2.2.1, hsp.2.2.2.2.1, hsp.2.2.2.2.2.2.2.2]
    have hc_lt1 : 0 ≤ 1 - weierstrassHolderConst ^ 4 / 128 := by
      rw [weierstrassHolderConst_def]; norm_num
    exact (hstep_sum.trans_eq (Finset.mul_sum _ _ _).symm).trans
      ((mul_le_mul_of_nonneg_left (sum_chordRem_len_le hab hlen m) hc_lt1).trans_eq
        (by rw [pow_succ']; ring))

/-- Full Lebesgue measure of the union of `chordChosen a b w` inside $[a, b]$. -/
theorem volume_Icc_diff_chordChosen_eq_zero {a b : ℝ} (hab : a ≤ b) (hlen : b - a ≤ 1) :
    volume (Icc a b \ ⋃ w : List Bool, Icc (chordChosen a b w).1 (chordChosen a b w).2) = 0 := by
  set r := 1 - weierstrassHolderConst ^ 4 / 128
  have hr0 : 0 ≤ r := by dsimp [r]; rw [weierstrassHolderConst_def]; norm_num
  have hr1 : r < 1 := by dsimp [r]; rw [weierstrassHolderConst_def]; norm_num
  have hle_m : ∀ m : ℕ,
      volume (Icc a b \ ⋃ w : List Bool, Icc (chordChosen a b w).1 (chordChosen a b w).2) ≤
        ENNReal.ofReal (r ^ m * (b - a)) := fun m ↦ by
    have hsub1 := sdiff_subset_sdiff_right (s := Icc a b)
      (iUnion₂_subset fun (w : List Bool) (_ : w.length < m) ↦ subset_iUnion
        (fun w : List Bool ↦ Icc (chordChosen a b w).1 (chordChosen a b w).2) w)
    refine (measure_mono (hsub1.trans (chordExhaust_diff_subset hab hlen m))).trans
      ((measure_iUnion_fintype_le volume _).trans ?_)
    simp_rw [Real.volume_Icc]
    rw [← ENNReal.ofReal_sum_of_nonneg fun w _ ↦ sub_nonneg.mpr (chordRem_valid hab hlen w.1).2.1]
    exact ENNReal.ofReal_le_ofReal (sum_chordRem_len_le hab hlen m)
  have htend : Tendsto (fun m : ℕ ↦ ENNReal.ofReal (r ^ m * (b - a))) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const (b - a))
  exact nonpos_iff_eq_zero.mp (ge_of_tendsto' htend hle_m)

private def boolListToPosNat : List Bool → ℕ
  | [] => 1
  | b :: w => 2 * boolListToPosNat w + cond b 1 0

private lemma boolListToPosNat_pos : ∀ w : List Bool, 0 < boolListToPosNat w
  | [] => Nat.one_pos
  | b :: w => by have := boolListToPosNat_pos w; cases b <;> dsimp [boolListToPosNat] <;> omega

private def posNatToBoolList (n : ℕ) : List Bool :=
  if h : n ≤ 1 then []
  else (n % 2 == 1) :: posNatToBoolList (n / 2)
termination_by n
decreasing_by omega

private lemma posNatToBoolList_boolListToPosNat :
    ∀ w : List Bool, posNatToBoolList (boolListToPosNat w) = w
  | [] => by rw [posNatToBoolList]; simp [boolListToPosNat]
  | b :: w => by
    have hp := boolListToPosNat_pos w
    cases b
    · have hval : boolListToPosNat (false :: w) = 2 * boolListToPosNat w := by
        simp [boolListToPosNat]
      rw [hval, posNatToBoolList, dite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
      have hmod : (2 * boolListToPosNat w % 2 == 1) = false := by
        rw [Nat.mul_mod_right]; rfl
      rw [hmod, Nat.mul_div_right _ two_pos, posNatToBoolList_boolListToPosNat w]
    · have hval : boolListToPosNat (true :: w) = 2 * boolListToPosNat w + 1 := rfl
      rw [hval, posNatToBoolList, dite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
      have hmod : ((2 * boolListToPosNat w + 1) % 2 == 1) = true := by
        have : (2 * boolListToPosNat w + 1) % 2 = 1 := by omega
        simp [this]
      have hdiv : (2 * boolListToPosNat w + 1) / 2 = boolListToPosNat w := by omega
      rw [hmod, hdiv, posNatToBoolList_boolListToPosNat w]

private lemma boolListToPosNat_posNatToBoolList :
    ∀ n : ℕ, 1 ≤ n → boolListToPosNat (posNatToBoolList n) = n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    rw [posNatToBoolList]
    split_ifs with h1
    · have : n = 1 := by omega
      subst this; rfl
    · have hdiv : 1 ≤ n / 2 := by omega
      have hrec := ih (n / 2) (by omega) hdiv
      dsimp [boolListToPosNat]; rw [hrec]
      rcases Nat.mod_two_eq_zero_or_one n with hm | hm <;> simp [hm] <;> omega

private def boolListEquivNat : List Bool ≃ ℕ where
  toFun w := boolListToPosNat w - 1
  invFun k := posNatToBoolList (k + 1)
  left_inv w := by
    dsimp
    rw [Nat.sub_add_cancel (boolListToPosNat_pos w), posNatToBoolList_boolListToPosNat]
  right_inv k := by
    dsimp
    rw [boolListToPosNat_posNatToBoolList (k + 1) (Nat.le_add_left 1 k), Nat.add_sub_cancel]

/-- Explicit equivalence `Fin N × List Bool ≃ ℕ` indexing subdivided chord families. -/
def finProdListEquivNat (N : ℕ) (hN : 0 < N) : Fin N × List Bool ≃ ℕ :=
  (Equiv.prodCongr (Equiv.refl (Fin N)) boolListEquivNat).trans
    { toFun := fun p : Fin N × ℕ ↦ p.2 * N + p.1.1
      invFun := fun j : ℕ ↦ (⟨j % N, Nat.mod_lt j hN⟩, j / N)
      left_inv := fun p ↦ by
        rcases p with ⟨⟨r, hr⟩, q⟩
        ext <;> dsimp
        · rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr]
        · rw [mul_comm q N, Nat.mul_add_div hN, Nat.div_eq_of_lt hr, add_zero]
      right_inv := fun j ↦ by dsimp; rw [mul_comm, Nat.div_add_mod] }

end SingularIntegralHolder

end Papers.arxiv_2103_16401
