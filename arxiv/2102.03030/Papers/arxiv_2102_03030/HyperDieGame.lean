module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Rudolf Frühwirth, Roman Malina, and Winfried Mitaroff, "A new discrete distribution arising from a
generalised random game and its asymptotic properties", arXiv:2102.03030 (v2),
https://arxiv.org/abs/2102.03030, DOI: 10.9734/AJPAS/2021/v11i330267. Original paper copyright (c)
2021 R. Frühwirth, R. Malina and W. Mitaroff, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/, also carrying article notice CC BY 2.0
http://creativecommons.org/licenses/by/2.0), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProductMeasure

import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# The Generalized Hyper-Die Game and Mlynar Probability Mass Function

This file formalizes the generalized `n`-sided hyper-die stopping-time game and the resulting
Mlynar discrete probability distribution on `{1, ..., n}`, together with the exact expected gain
for the classical six-sided die puzzle.

In the game with parameter `n ≥ 1`, a player observes independent fair throws `X₁, X₂, ...` with
values in `{1, ..., n}` and stops at the first index `k ∈ {1, ..., n}` satisfying `X_k ≤ k`
(stopping deterministically at `n` if `X_j > j` for all `1 ≤ j ≤ n - 1`), collecting `k` points.
The probability mass function of the gain is
`p_{k,n} = (k / n ^ k) * ((n - 1)! / (n - k)!)` for `1 ≤ k ≤ n`.

## Main declarations

* `Papers.arxiv_2102_03030.mlynarPMFReal`: real-valued probability mass function of the Mlynar
  distribution with parameter `n`.
* `Papers.arxiv_2102_03030.mlynarPMFReal_rec_prev`,
  `Papers.arxiv_2102_03030.mlynarPMFReal_rec_sum`,
  `Papers.arxiv_2102_03030.mlynarPMFReal_eq_prod`,
  `Papers.arxiv_2102_03030.sum_Icc_mlynarPMFReal_eq_one_sub`,
  `Papers.arxiv_2102_03030.sum_mlynarPMFReal`: multiplicative and survival recursions, product
  formula, cumulative prefix sum, and normalization of the Mlynar probabilities.
* `Papers.arxiv_2102_03030.mlynarPMF`, `Papers.arxiv_2102_03030.mlynarMeasure`,
  `Papers.arxiv_2102_03030.mlynarRealMeasure`: bundled `PMF ℕ`, `Measure ℕ`, and pushforward
  `Measure ℝ`, together with `Papers.arxiv_2102_03030.integral_mlynarRealMeasure`.
* `Papers.arxiv_2102_03030.hyperDieStopTime`: first-passage stopping time (and player gain) of
  the generalized `n`-sided hyper-die game, proved measurable and a genuine stopping time with
  respect to the natural filtration
  (`Papers.arxiv_2102_03030.isStoppingTime_hyperDieStopTime`).
* `Papers.arxiv_2102_03030.probReal_hyperDieStopTime_eq_mlynarPMFReal`,
  `Papers.arxiv_2102_03030.map_hyperDieStopTime_eq_mlynarMeasure`,
  `Papers.arxiv_2102_03030.hasLaw_hyperDieStopTime`: law of the stopping-time gain for any
  independent uniformly distributed throw sequence.
* `Papers.arxiv_2102_03030.hyperDieSampleMeasure`, `Papers.arxiv_2102_03030.hyperDieThrow`:
  canonical infinite product probability space `ℕ → Fin n` and i.i.d. uniform throw sequence
  inhabiting all game hypotheses for every `n ≥ 1` (and specifically `n = 6`).
* `Papers.arxiv_2102_03030.mlynarPMFReal_six_values`,
  `Papers.arxiv_2102_03030.sum_mul_mlynarPMFReal_six`,
  `Papers.arxiv_2102_03030.integral_id_mlynarRealMeasure_six`,
  `Papers.arxiv_2102_03030.abs_sum_mul_mlynarPMFReal_six_sub_lt`,
  `Papers.arxiv_2102_03030.exists_canonical_hyperDieGame_six`: exact rational probabilities,
  expectation `899 / 324`, decimal approximation bound `< 10⁻⁵` from `2.7747`, and concrete
  joint game witness for the standard 6-sided die game.

## Source correspondence

From `arXiv:2102.03030v2` (`FMM_AJPS_Final.tex`):
* Section 1 (``), Eq. ``: `mlynarPMFReal_six_values`,
  `sum_mul_mlynarPMFReal_six`, `integral_id_mlynarRealMeasure_six`,
  `abs_sum_mul_mlynarPMFReal_six_sub_lt`, `integral_canonical_hyperDieStopTime_six`,
  `exists_canonical_hyperDieGame_six`. Note that the displayed decimal `2.7747` in
  Eq. `` is a four-decimal rounding of the exact rational expectation
  `899 / 324 = 2.774691358...`; both the exact identity and the `< 10⁻⁵` rounding error bound
  are formalized.
* Section 2 (``), Eq. ``: `hyperDieStopTime`,
  `hyperDieStopTime_mem_Icc`, `apply_hyperDieStopTime_le`, `lt_apply_of_lt_hyperDieStopTime`,
  `hyperDieStopTime_eq_iff`, `hyperDieStopTime_eq_of_lt`, `hyperDieStopTime_eq_self`,
  `isStoppingTime_hyperDieStopTime`, `probReal_hyperDieStopTime_eq_mlynarPMFReal`,
  `map_hyperDieStopTime_eq_mlynarMeasure`. Note that Eq. `` writes
  `X_k ≤ k ⟹ τ = k, G_n = k` as shorthand for stopping at the first index `k ∈ {1, ..., n}` with
  `X_k ≤ k` (defaulting to `n`), which `hyperDieStopTime` and `hyperDieStopTime_eq_iff` formalize.
* Section 2 (``), Eq. `` and line 203: `mlynarPMFReal_one`,
  `mlynarPMFReal_rec_sum`, `mlynarPMFReal_rec_prev`, `mlynarPMFReal_self_eq_one_sub_sum`,
  `sum_mlynarPMFReal`.
* Section 2 (``), Eq. ``: `mlynarPMFReal_eq_prod`.
* Section 2 (``), Eq. ``: `mlynarPMFReal`,
  `mlynarPMFReal_of_mem_Icc`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2102_03030

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-! ### Part 1: Mlynar probability mass function, `PMF`, and measures -/

/-- Real-valued probability mass function of the Mlynar distribution with parameter `n`, equal to
`(k / n ^ k) * ((n - 1)! / (n - k)!)` for `1 ≤ k ≤ n` and `0` otherwise. -/
def mlynarPMFReal (n k : ℕ) : ℝ :=
  if 1 ≤ k ∧ k ≤ n then
    (k : ℝ) / (n : ℝ) ^ k * (((n - 1).factorial : ℝ) / ((n - k).factorial : ℝ))
  else 0

/-- Unfolding identity for `mlynarPMFReal`. -/
theorem mlynarPMFReal_def (n k : ℕ) :
    mlynarPMFReal n k =
      if 1 ≤ k ∧ k ≤ n then
        (k : ℝ) / (n : ℝ) ^ k * (((n - 1).factorial : ℝ) / ((n - k).factorial : ℝ))
      else 0 := by
  rfl

/-- Explicit factorial formula for `mlynarPMFReal n k` on its support `1 ≤ k ≤ n`. -/
theorem mlynarPMFReal_of_mem_Icc {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    mlynarPMFReal n k =
      (k : ℝ) / (n : ℝ) ^ k * (((n - 1).factorial : ℝ) / ((n - k).factorial : ℝ)) := by
  rw [mlynarPMFReal_def, ite_eq_left ⟨hk1, hkn⟩]

theorem mlynarPMFReal_zero_right (n : ℕ) : mlynarPMFReal n 0 = 0 := by
  simp [mlynarPMFReal]

@[simp, grind =]
theorem mlynarPMFReal_of_lt_one {n k : ℕ} (hk : k < 1) : mlynarPMFReal n k = 0 := by
  obtain rfl : k = 0 := by omega
  exact mlynarPMFReal_zero_right n

@[simp, grind =]
theorem mlynarPMFReal_of_gt {n k : ℕ} (hk : n < k) : mlynarPMFReal n k = 0 := by
  rw [mlynarPMFReal_def, ite_eq_right fun h ↦ by omega]

@[simp, grind =]
theorem mlynarPMFReal_zero_left (k : ℕ) : mlynarPMFReal 0 k = 0 := by
  by_cases hk : k = 0
  · subst hk; exact mlynarPMFReal_zero_right 0
  · exact mlynarPMFReal_of_gt (by omega)

/-- The Mlynar probability mass function is nonnegative everywhere. -/
@[simp]
theorem mlynarPMFReal_nonneg (n k : ℕ) : 0 ≤ mlynarPMFReal n k := by
  rw [mlynarPMFReal_def]
  split_ifs
  · positivity
  · exact le_rfl

/-- The Mlynar probability mass function is strictly positive on `{1, ..., n}`. -/
theorem mlynarPMFReal_pos {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    0 < mlynarPMFReal n k := by
  rw [mlynarPMFReal_of_mem_Icc hk1 hkn]
  have hn : 1 ≤ n := hk1.trans hkn
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hfac1 : (0 : ℝ) < ((n - 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (n - 1)
  have hfac2 : (0 : ℝ) < ((n - k).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (n - k)
  positivity

/-- Value of the Mlynar probability mass function at `k = 1` for `n ≥ 1`. -/
theorem mlynarPMFReal_one {n : ℕ} (hn : 1 ≤ n) :
    mlynarPMFReal n 1 = 1 / (n : ℝ) := by
  rw [mlynarPMFReal_of_mem_Icc le_rfl hn]
  have hfac : (((n - 1).factorial : ℝ)) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero (n - 1)
  simp [hfac]

/-- Multiplicative two-term recursion for the Mlynar probability mass function for `2 ≤ k ≤ n`. -/
theorem mlynarPMFReal_rec_prev {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n) :
    mlynarPMFReal n k =
      mlynarPMFReal n (k - 1) * (k : ℝ) * (1 / ((k : ℝ) - 1) - 1 / (n : ℝ)) := by
  rw [mlynarPMFReal_of_mem_Icc (by omega) hkn,
    mlynarPMFReal_of_mem_Icc (by omega) (by omega)]
  have hsub : n - (k - 1) = n - k + 1 := by omega
  have hpow_eq : (n : ℝ) ^ k = (n : ℝ) ^ (k - 1) * (n : ℝ) := by
    rw [← pow_succ, (show k - 1 + 1 = k by omega)]
  rw [hsub, Nat.factorial_succ, hpow_eq]
  have hk_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hnk_cast : ((n - k + 1 : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) + 1 := by
    rw [Nat.cast_add, Nat.cast_sub hkn, Nat.cast_one]
  rw [Nat.cast_mul, hk_cast, hnk_cast]
  have hn_ne : (n : ℝ) ≠ 0 := by
    have : 1 ≤ n := by omega
    positivity
  have hk1_ne : (k : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    linarith
  have hnk_ne : (n : ℝ) - (k : ℝ) + 1 ≠ 0 := by
    have : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
    linarith
  have hfac_ne : ((n - k).factorial : ℝ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero (n - k)
  have hpow_ne : (n : ℝ) ^ (k - 1) ≠ 0 := pow_ne_zero _ hn_ne
  field_simp
  ring

/-- Closed-form prefix sum of the Mlynar probability mass function over `{1, ..., m}` for
`m ≤ n - 1` and `n ≥ 1`. -/
theorem sum_Icc_mlynarPMFReal_eq_one_sub {n m : ℕ} (hn : 1 ≤ n) (hm : m ≤ n - 1) :
    ∑ i ∈ Finset.Icc 1 m, mlynarPMFReal n i =
      1 - ((n - 1).factorial : ℝ) / ((n : ℝ) ^ m * ((n - 1 - m).factorial : ℝ)) := by
  induction m with
  | zero =>
    have hfac_ne : ((n - 1).factorial : ℝ) ≠ 0 := by
      exact_mod_cast Nat.factorial_ne_zero (n - 1)
    simp [hfac_ne]
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih (by omega),
      mlynarPMFReal_of_mem_Icc (by omega) (by omega)]
    have h1 : n - (m + 1) = n - 1 - m := by omega
    have h2 : n - 1 - m = (n - 1 - (m + 1)) + 1 := by omega
    rw [h1, h2, Nat.factorial_succ, Nat.cast_mul, pow_succ]
    have hcast : ((n - 1 - (m + 1) + 1 : ℕ) : ℝ) = (n : ℝ) - ((m + 1 : ℕ) : ℝ) := by
      have h3 : n - 1 - (m + 1) + 1 = n - (m + 1) := by omega
      rw [h3, Nat.cast_sub (by omega)]
    rw [hcast]
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    have hpow_ne : (n : ℝ) ^ m ≠ 0 := pow_ne_zero _ hn_ne
    have hfac_ne : ((n - 1 - (m + 1)).factorial : ℝ) ≠ 0 := by
      exact_mod_cast Nat.factorial_ne_zero _
    have hdiff_ne : (n : ℝ) - ((m + 1 : ℕ) : ℝ) ≠ 0 := by
      have hlt : ((m + 1 : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast (show m + 1 < n by omega)
      linarith
    field_simp
    ring

/-- Survival recursion expressing `mlynarPMFReal n k` in terms of the preceding cumulative sum for
`2 ≤ k ≤ n`. -/
theorem mlynarPMFReal_rec_sum {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n) :
    mlynarPMFReal n k =
      (1 - ∑ i ∈ Finset.Icc 1 (k - 1), mlynarPMFReal n i) * ((k : ℝ) / (n : ℝ)) := by
  have hn : 1 ≤ n := by omega
  rw [sum_Icc_mlynarPMFReal_eq_one_sub hn (by omega),
    mlynarPMFReal_of_mem_Icc (by omega) hkn]
  have hsub : n - 1 - (k - 1) = n - k := by omega
  have hpow_eq : (n : ℝ) ^ k = (n : ℝ) ^ (k - 1) * (n : ℝ) := by
    rw [← pow_succ, (show k - 1 + 1 = k by omega)]
  rw [hsub, hpow_eq]
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  have hpow_ne : (n : ℝ) ^ (k - 1) ≠ 0 := pow_ne_zero _ hn_ne
  have hfac_ne : ((n - k).factorial : ℝ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero (n - k)
  field_simp
  ring

/-- The terminal mass `mlynarPMFReal n n` equals `1` minus the sum of the preceding probabilities
for `n ≥ 1`. -/
theorem mlynarPMFReal_self_eq_one_sub_sum {n : ℕ} (hn : 1 ≤ n) :
    mlynarPMFReal n n = 1 - ∑ i ∈ Finset.Icc 1 (n - 1), mlynarPMFReal n i := by
  rw [sum_Icc_mlynarPMFReal_eq_one_sub hn le_rfl, mlynarPMFReal_of_mem_Icc hn le_rfl]
  have hpow_eq : (n : ℝ) ^ n = (n : ℝ) ^ (n - 1) * (n : ℝ) := by
    rw [← pow_succ, (show n - 1 + 1 = n by omega)]
  simp only [Nat.sub_self, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
  rw [hpow_eq]
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  have hpow_ne : (n : ℝ) ^ (n - 1) ≠ 0 := pow_ne_zero _ hn_ne
  field_simp
  ring

/-- The Mlynar probabilities sum to `1` over `{1, ..., n}` for every `n ≥ 1`. -/
theorem sum_mlynarPMFReal {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, mlynarPMFReal n k = 1 := by
  have hn_eq : n = n - 1 + 1 := by omega
  conv_lhs => rw [hn_eq]
  rw [Finset.sum_Icc_succ_top (by omega), ← hn_eq, mlynarPMFReal_self_eq_one_sub_sum hn]
  ring

private lemma mlynarPMFReal_eq_prod_of_one_le {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    mlynarPMFReal n k =
      (1 / (n : ℝ)) * ∏ i ∈ Finset.Icc 2 k, (i : ℝ) * (1 / ((i : ℝ) - 1) - 1 / (n : ℝ)) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      simp [mlynarPMFReal_one hkn]
    · have hk1' : 1 ≤ k := by omega
      rw [mlynarPMFReal_rec_prev (by omega) hkn, Nat.add_sub_cancel,
        ih hk1' (by omega), Finset.prod_Icc_succ_top (by omega)]
      simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
      ring

/-- Explicit product representation of `mlynarPMFReal n k` for `2 ≤ k ≤ n`. -/
theorem mlynarPMFReal_eq_prod {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n) :
    mlynarPMFReal n k =
      (1 / (n : ℝ)) * ∏ i ∈ Finset.Icc 2 k, (i : ℝ) * (1 / ((i : ℝ) - 1) - 1 / (n : ℝ)) :=
  mlynarPMFReal_eq_prod_of_one_le (by omega) hkn

/-- Probability mass function (`PMF ℕ`) of the Mlynar distribution with parameter `n ≥ 1`. -/
def mlynarPMF (n : ℕ) (hn : 1 ≤ n) : PMF ℕ :=
  PMF.ofFinset (fun k ↦ ENNReal.ofReal (mlynarPMFReal n k)) (Finset.Icc 1 n)
    (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ mlynarPMFReal_nonneg n k,
        sum_mlynarPMFReal hn, ENNReal.ofReal_one])
    (fun k hk ↦ by
      rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hk
      rcases hk with hk | hk
      · simp [mlynarPMFReal_of_lt_one hk]
      · simp [mlynarPMFReal_of_gt hk])

@[simp, grind =]
theorem mlynarPMF_apply (n : ℕ) (hn : 1 ≤ n) (k : ℕ) :
    mlynarPMF n hn k = ENNReal.ofReal (mlynarPMFReal n k) := by
  rfl

/-- Real-valued probability mass of `mlynarPMF n hn` at `k`. -/
@[grind =]
theorem toReal_mlynarPMF_apply (n : ℕ) (hn : 1 ≤ n) (k : ℕ) :
    (mlynarPMF n hn k).toReal = mlynarPMFReal n k :=
  ENNReal.toReal_ofReal (mlynarPMFReal_nonneg n k)

/-- Support of `mlynarPMF n hn` is `{1, ..., n}`. -/
@[simp]
theorem support_mlynarPMF (n : ℕ) (hn : 1 ≤ n) :
    (mlynarPMF n hn).support = Set.Icc 1 n := by
  ext k
  simp only [PMF.mem_support_iff, mlynarPMF_apply, ne_eq, ENNReal.ofReal_eq_zero, not_le,
    Set.mem_Icc]
  refine ⟨fun h ↦ ?_, fun ⟨hk1, hkn⟩ ↦ mlynarPMFReal_pos hk1 hkn⟩
  by_contra hmem
  rw [not_and_or, not_le, not_le] at hmem
  rcases hmem with hk | hk
  · simp [mlynarPMFReal_of_lt_one hk] at h
  · simp [mlynarPMFReal_of_gt hk] at h

/-- Measure on `ℕ` induced by the Mlynar distribution with parameter `n` (equal to `0` at
`n = 0`). -/
def mlynarMeasure (n : ℕ) : Measure ℕ :=
  if hn : 1 ≤ n then (mlynarPMF n hn).toMeasure else 0

/-- Unfolding identity for `mlynarMeasure`. -/
theorem mlynarMeasure_def (n : ℕ) :
    mlynarMeasure n = if hn : 1 ≤ n then (mlynarPMF n hn).toMeasure else 0 := by
  rfl

/-- For `n ≥ 1`, `mlynarMeasure n` coincides with `(mlynarPMF n hn).toMeasure`. -/
theorem mlynarMeasure_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    mlynarMeasure n = (mlynarPMF n hn).toMeasure := by
  rw [mlynarMeasure_def, dite_eq_left hn]

@[simp]
theorem mlynarMeasure_zero : mlynarMeasure 0 = 0 := by
  rw [mlynarMeasure_def, dite_eq_right (by omega)]

/-- Pushforward of `mlynarMeasure n` along `Nat.cast : ℕ → ℝ`, giving the law of the Mlynar
distribution on `ℝ`. -/
def mlynarRealMeasure (n : ℕ) : Measure ℝ :=
  (mlynarMeasure n).map (Nat.cast : ℕ → ℝ)

/-- Unfolding identity for `mlynarRealMeasure`. -/
theorem mlynarRealMeasure_def (n : ℕ) :
    mlynarRealMeasure n = (mlynarMeasure n).map (Nat.cast : ℕ → ℝ) := by
  rfl

@[simp]
theorem mlynarRealMeasure_zero : mlynarRealMeasure 0 = 0 := by
  simp [mlynarRealMeasure]

/-- For `n ≥ 1`, `mlynarMeasure n` is a probability measure on `ℕ`. -/
theorem isProbabilityMeasure_mlynarMeasure {n : ℕ} (hn : 1 ≤ n) :
    IsProbabilityMeasure (mlynarMeasure n) := by
  rw [mlynarMeasure_of_one_le hn]
  infer_instance

/-- For `n ≥ 1`, `mlynarRealMeasure n` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_mlynarRealMeasure {n : ℕ} (hn : 1 ≤ n) :
    IsProbabilityMeasure (mlynarRealMeasure n) :=
  (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr
    (isProbabilityMeasure_mlynarMeasure hn)

@[simp, grind =]
theorem mlynarMeasure_singleton (n k : ℕ) :
    mlynarMeasure n {k} = ENNReal.ofReal (mlynarPMFReal n k) := by
  by_cases hn : 1 ≤ n
  · rw [mlynarMeasure_of_one_le hn, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton k),
      mlynarPMF_apply]
  · obtain rfl : n = 0 := by omega
    simp

/-- Real-valued singleton mass of `mlynarMeasure n` at `k`. -/
@[simp, grind =]
theorem mlynarMeasure_real_singleton (n k : ℕ) :
    (mlynarMeasure n).real {k} = mlynarPMFReal n k := by
  rw [measureReal_def, mlynarMeasure_singleton, ENNReal.toReal_ofReal (mlynarPMFReal_nonneg n k)]

@[simp, grind =]
theorem mlynarRealMeasure_singleton (n k : ℕ) :
    mlynarRealMeasure n {(k : ℝ)} = ENNReal.ofReal (mlynarPMFReal n k) := by
  rw [mlynarRealMeasure_def,
    Measure.map_apply Measurable.of_discrete (measurableSet_singleton (k : ℝ))]
  have hpre : (Nat.cast : ℕ → ℝ) ⁻¹' {(k : ℝ)} = {k} := by
    ext m
    simp
  rw [hpre, mlynarMeasure_singleton]

/-- Real-valued singleton mass of `mlynarRealMeasure n` at `(k : ℝ)`. -/
@[simp, grind =]
theorem mlynarRealMeasure_real_singleton (n k : ℕ) :
    (mlynarRealMeasure n).real {(k : ℝ)} = mlynarPMFReal n k := by
  rw [measureReal_def, mlynarRealMeasure_singleton,
    ENNReal.toReal_ofReal (mlynarPMFReal_nonneg n k)]

/-- Decomposition of `mlynarMeasure n` as a finite weighted sum of Dirac measures on
`{1, ..., n}`. -/
theorem mlynarMeasure_eq_sum_dirac (n : ℕ) :
    mlynarMeasure n =
      ∑ k ∈ Finset.Icc 1 n, ENNReal.ofReal (mlynarPMFReal n k) • Measure.dirac k := by
  refine Measure.ext_of_singleton fun m ↦ ?_
  rw [mlynarMeasure_singleton, sum_apply]
  simp only [smul_apply, Measure.dirac_apply' _ (measurableSet_singleton m), Set.indicator_apply,
    Set.mem_singleton_iff, Pi.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases hm : m ∈ Finset.Icc 1 n
  · rw [(Finset.sum_ite_eq' _ _ _).trans (ite_eq_left hm)]
  · rw [(Finset.sum_ite_eq' _ _ _).trans (ite_eq_right hm)]
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hm
    rcases hm with hm | hm
    · simp [mlynarPMFReal_of_lt_one hm]
    · simp [mlynarPMFReal_of_gt hm]

/-- Decomposition of `mlynarRealMeasure n` as a finite weighted sum of Dirac measures at
`(1 : ℝ), ..., (n : ℝ)`. -/
theorem mlynarRealMeasure_eq_sum_dirac (n : ℕ) :
    mlynarRealMeasure n =
      ∑ k ∈ Finset.Icc 1 n, ENNReal.ofReal (mlynarPMFReal n k) • Measure.dirac (k : ℝ) := by
  ext s hs
  rw [mlynarRealMeasure_def, Measure.map_apply Measurable.of_discrete hs,
    mlynarMeasure_eq_sum_dirac, sum_apply, sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [smul_apply, Measure.dirac_apply' _ (Measurable.of_discrete hs),
    Measure.dirac_apply' _ hs, smul_eq_mul]
  rfl

/-- Every function `f : ℕ → ℝ` is integrable with respect to `mlynarMeasure n`. -/
theorem integrable_mlynarMeasure {n : ℕ} (f : ℕ → ℝ) :
    Integrable f (mlynarMeasure n) := by
  rw [mlynarMeasure_eq_sum_dirac]
  exact integrable_finsetSum_measure.mpr fun k _ ↦
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

/-- Every function `f : ℝ → ℝ` is integrable with respect to `mlynarRealMeasure n` because the
measure is finitely supported. -/
theorem integrable_mlynarRealMeasure {n : ℕ} (f : ℝ → ℝ) :
    Integrable f (mlynarRealMeasure n) := by
  rw [mlynarRealMeasure_eq_sum_dirac]
  exact integrable_finsetSum_measure.mpr fun k _ ↦
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

/-- Bochner integral against `mlynarRealMeasure n` for `n ≥ 1` reduces to the finite expectation sum
over `k ∈ {1, ..., n}`. -/
theorem integral_mlynarRealMeasure {n : ℕ} (hn : 1 ≤ n) (f : ℝ → ℝ) :
    ∫ x, f x ∂mlynarRealMeasure n = ∑ k ∈ Finset.Icc 1 n, f (k : ℝ) * mlynarPMFReal n k := by
  rw [mlynarRealMeasure_def, mlynarMeasure_of_one_le hn]
  have hsum : ((mlynarPMF n hn).toMeasure).map (Nat.cast : ℕ → ℝ) =
      ∑ k ∈ Finset.Icc 1 n, ENNReal.ofReal (mlynarPMFReal n k) • Measure.dirac (k : ℝ) := by
    rw [← mlynarMeasure_of_one_le hn, ← mlynarRealMeasure_def, mlynarRealMeasure_eq_sum_dirac]
  rw [hsum, integral_finsetSum_measure fun k _ ↦
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (mlynarPMFReal_nonneg n k),
    smul_eq_mul, mul_comm]

/-! ### Part 2: Generalized hyper-die stochastic game, stopping time, and law -/

section GameRule

variable {Ω : Type*}

/-- Stopping time and player gain of the generalized `n`-sided hyper-die game for a throw sequence
`X : ℕ → Ω → ℕ`, defined as the least `k ∈ {1, ..., n}` satisfying `X k ω ≤ k`, or `n` if no
earlier stop occurs. -/
def hyperDieStopTime (n : ℕ) (X : ℕ → Ω → ℕ) (ω : Ω) : ℕ :=
  sInf ({k : ℕ | 1 ≤ k ∧ k ≤ n ∧ X k ω ≤ k} ∪ {n})

/-- Unfolding identity for `hyperDieStopTime`. -/
theorem hyperDieStopTime_def (n : ℕ) (X : ℕ → Ω → ℕ) (ω : Ω) :
    hyperDieStopTime n X ω = sInf ({k : ℕ | 1 ≤ k ∧ k ≤ n ∧ X k ω ≤ k} ∪ {n}) := by
  rfl

/-- The stopping time `hyperDieStopTime n X ω` never exceeds `n`. -/
theorem hyperDieStopTime_le (n : ℕ) (X : ℕ → Ω → ℕ) (ω : Ω) :
    hyperDieStopTime n X ω ≤ n :=
  Nat.sInf_le (Or.inr rfl)

/-- For `n ≥ 1`, `hyperDieStopTime n X ω` lies in `{1, ..., n}`. -/
theorem hyperDieStopTime_mem_Icc {n : ℕ} (hn : 1 ≤ n) (X : ℕ → Ω → ℕ) (ω : Ω) :
    1 ≤ hyperDieStopTime n X ω ∧ hyperDieStopTime n X ω ≤ n := by
  refine ⟨?_, hyperDieStopTime_le n X ω⟩
  have hmem : hyperDieStopTime n X ω ∈ {k : ℕ | 1 ≤ k ∧ k ≤ n ∧ X k ω ≤ k} ∪ {n} :=
    Nat.sInf_mem ⟨n, Or.inr rfl⟩
  rcases hmem with ⟨hk1, _, _⟩ | h_eq
  · exact hk1
  · rw [Set.mem_singleton_iff] at h_eq
    omega

/-- When `X n ω ≤ n`, the stopped throw at `hyperDieStopTime n X ω` never exceeds the stopping time
itself. -/
theorem apply_hyperDieStopTime_le {n : ℕ} {X : ℕ → Ω → ℕ} {ω : Ω}
    (hXn : X n ω ≤ n) :
    X (hyperDieStopTime n X ω) ω ≤ hyperDieStopTime n X ω := by
  have hmem : hyperDieStopTime n X ω ∈ {k : ℕ | 1 ≤ k ∧ k ≤ n ∧ X k ω ≤ k} ∪ {n} :=
    Nat.sInf_mem ⟨n, Or.inr rfl⟩
  rcases hmem with ⟨_, _, hXk⟩ | h_eq
  · exact hXk
  · rw [Set.mem_singleton_iff] at h_eq
    rw [h_eq]
    exact hXn

/-- Every throw index `1 ≤ j < hyperDieStopTime n X ω` strictly precedes its throw value
`X j ω`. -/
theorem lt_apply_of_lt_hyperDieStopTime {n : ℕ} {X : ℕ → Ω → ℕ} {ω : Ω}
    {j : ℕ} (hj1 : 1 ≤ j) (hj : j < hyperDieStopTime n X ω) :
    j < X j ω := by
  by_contra! hle
  have hjn : j ≤ n := (hj.trans_le (hyperDieStopTime_le n X ω)).le
  have hle_inf : hyperDieStopTime n X ω ≤ j :=
    Nat.sInf_le (Or.inl ⟨hj1, hjn, hle⟩)
  omega

/-- Pathwise characterization of the hyper-die game rule: when `1 ≤ n` and `X n ω ≤ n`, the
stopping time equals `k` if and only if `1 ≤ k ≤ n`, `X k ω ≤ k`, and `j < X j ω` for all
`1 ≤ j < k`. -/
theorem hyperDieStopTime_eq_iff {n : ℕ} (hn : 1 ≤ n) {X : ℕ → Ω → ℕ} {ω : Ω}
    (hXn : X n ω ≤ n) {k : ℕ} :
    hyperDieStopTime n X ω = k ↔
      1 ≤ k ∧ k ≤ n ∧ X k ω ≤ k ∧ ∀ j, 1 ≤ j → j < k → j < X j ω := by
  constructor
  · rintro rfl
    exact ⟨(hyperDieStopTime_mem_Icc hn X ω).1, (hyperDieStopTime_mem_Icc hn X ω).2,
      apply_hyperDieStopTime_le hXn, fun j hj1 hj ↦ lt_apply_of_lt_hyperDieStopTime hj1 hj⟩
  · rintro ⟨hk1, hkn, hXk, hprev⟩
    have hle : hyperDieStopTime n X ω ≤ k := Nat.sInf_le (Or.inl ⟨hk1, hkn, hXk⟩)
    by_contra hne
    have hlt : hyperDieStopTime n X ω < k := lt_of_le_of_ne hle hne
    have h1 : 1 ≤ hyperDieStopTime n X ω := (hyperDieStopTime_mem_Icc hn X ω).1
    have hstop : X (hyperDieStopTime n X ω) ω ≤ hyperDieStopTime n X ω :=
      apply_hyperDieStopTime_le hXn
    have hgt : hyperDieStopTime n X ω < X (hyperDieStopTime n X ω) ω := hprev _ h1 hlt
    omega

/-- Early-stop game rule: if `1 ≤ k < n`, `X k ω ≤ k`, and `j < X j ω` for every `1 ≤ j < k`, then
`hyperDieStopTime n X ω = k` without assuming `X n ω ≤ n`. -/
theorem hyperDieStopTime_eq_of_lt {n : ℕ} {X : ℕ → Ω → ℕ} {ω : Ω} {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k < n) (hXk : X k ω ≤ k)
    (hprev : ∀ j, 1 ≤ j → j < k → j < X j ω) :
    hyperDieStopTime n X ω = k := by
  have hn : 1 ≤ n := by omega
  have hle : hyperDieStopTime n X ω ≤ k := Nat.sInf_le (Or.inl ⟨hk1, hkn.le, hXk⟩)
  by_contra hne
  have hlt : hyperDieStopTime n X ω < k := lt_of_le_of_ne hle hne
  have h1 : 1 ≤ hyperDieStopTime n X ω := (hyperDieStopTime_mem_Icc hn X ω).1
  have hmem : hyperDieStopTime n X ω ∈ {m : ℕ | 1 ≤ m ∧ m ≤ n ∧ X m ω ≤ m} ∪ {n} :=
    Nat.sInf_mem ⟨n, Or.inr rfl⟩
  rcases hmem with ⟨_, _, hstop⟩ | h_eq
  · have hgt : hyperDieStopTime n X ω < X (hyperDieStopTime n X ω) ω := hprev _ h1 hlt
    omega
  · rw [Set.mem_singleton_iff] at h_eq
    omega

/-- Terminal-round game rule: if `1 ≤ n` and `j < X j ω` for every `1 ≤ j < n`, then
`hyperDieStopTime n X ω = n` without needing `X n ω ≤ n`. -/
theorem hyperDieStopTime_eq_self {n : ℕ} (hn : 1 ≤ n) {X : ℕ → Ω → ℕ} {ω : Ω}
    (hprev : ∀ j, 1 ≤ j → j < n → j < X j ω) :
    hyperDieStopTime n X ω = n := by
  have hle : hyperDieStopTime n X ω ≤ n := hyperDieStopTime_le n X ω
  by_contra hne
  have hlt : hyperDieStopTime n X ω < n := lt_of_le_of_ne hle hne
  have h1 : 1 ≤ hyperDieStopTime n X ω := (hyperDieStopTime_mem_Icc hn X ω).1
  have hmem : hyperDieStopTime n X ω ∈ {k : ℕ | 1 ≤ k ∧ k ≤ n ∧ X k ω ≤ k} ∪ {n} :=
    Nat.sInf_mem ⟨n, Or.inr rfl⟩
  rcases hmem with ⟨_, _, hstop⟩ | h_eq
  · have hgt : hyperDieStopTime n X ω < X (hyperDieStopTime n X ω) ω := hprev _ h1 hlt
    omega
  · rw [Set.mem_singleton_iff] at h_eq
    exact hne h_eq

/-- For `m < n`, `hyperDieStopTime n X ω ≤ m` holds if and only if some throw `1 ≤ j ≤ m` satisfies
`X j ω ≤ j`. -/
theorem hyperDieStopTime_le_iff_of_lt {n m : ℕ} (hmn : m < n) (X : ℕ → Ω → ℕ) (ω : Ω) :
    hyperDieStopTime n X ω ≤ m ↔ ∃ j ∈ Finset.Icc 1 m, X j ω ≤ j := by
  constructor
  · intro hle
    have hmem : hyperDieStopTime n X ω ∈ {k : ℕ | 1 ≤ k ∧ k ≤ n ∧ X k ω ≤ k} ∪ {n} :=
      Nat.sInf_mem ⟨n, Or.inr rfl⟩
    rcases hmem with ⟨hk1, _, hXk⟩ | h_eq
    · exact ⟨hyperDieStopTime n X ω, Finset.mem_Icc.mpr ⟨hk1, hle⟩, hXk⟩
    · rw [Set.mem_singleton_iff] at h_eq
      omega
  · rintro ⟨j, hj, hXj⟩
    rw [Finset.mem_Icc] at hj
    exact (Nat.sInf_le (Or.inl ⟨hj.1, hj.2.trans hmn.le, hXj⟩)).trans hj.2

/-- Complement characterization: for `m < n`, `m < hyperDieStopTime n X ω` holds if and only if
`j < X j ω` for every `1 ≤ j ≤ m`. -/
theorem lt_hyperDieStopTime_iff_of_lt {n m : ℕ} (hmn : m < n) (X : ℕ → Ω → ℕ) (ω : Ω) :
    m < hyperDieStopTime n X ω ↔ ∀ j ∈ Finset.Icc 1 m, j < X j ω := by
  rw [← not_le, hyperDieStopTime_le_iff_of_lt hmn]
  push Not
  rfl

end GameRule

section StoppingTimeAndLaw

variable {Ω : Type*} [MeasurableSpace Ω]

/-- For any adapted discrete process `X : ℕ → Ω → ℕ`, `hyperDieStopTime n X` (viewed in
`WithTop ℕ`) is a stopping time with respect to the filtration. -/
theorem isStoppingTime_hyperDieStopTime_of_adapted {n : ℕ} {f : Filtration ℕ ‹MeasurableSpace Ω›}
    {X : ℕ → Ω → ℕ} (hX : Adapted f X) :
    IsStoppingTime f (fun ω ↦ (hyperDieStopTime n X ω : WithTop ℕ)) := by
  intro i
  have hcoe : {ω : Ω | (hyperDieStopTime n X ω : WithTop ℕ) ≤ (i : WithTop ℕ)} =
      {ω : Ω | hyperDieStopTime n X ω ≤ i} := by
    ext ω
    exact WithTop.coe_le_coe
  change MeasurableSet[f i] {ω | (hyperDieStopTime n X ω : WithTop ℕ) ≤ (i : WithTop ℕ)}
  rw [hcoe]
  rcases le_or_gt n i with hni | hin
  · have huniv : {ω : Ω | hyperDieStopTime n X ω ≤ i} = Set.univ :=
      Set.eq_univ_of_forall fun ω ↦ (hyperDieStopTime_le n X ω).trans hni
    rw [huniv]
    exact @MeasurableSet.univ Ω (f i)
  · have hset : {ω : Ω | hyperDieStopTime n X ω ≤ i} =
        ⋃ j ∈ Finset.Icc 1 i, (X j) ⁻¹' Set.Iic j := by
      ext ω
      simp [hyperDieStopTime_le_iff_of_lt hin]
    rw [hset]
    refine Finset.measurableSet_biUnion _ fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    exact (hX.measurable_le hj.2) MeasurableSet.of_discrete

/-- `hyperDieStopTime n X` is a genuine stopping time with respect to the natural filtration of any
strongly measurable throw sequence `X : ℕ → Ω → ℕ`. -/
theorem isStoppingTime_hyperDieStopTime {n : ℕ} {X : ℕ → Ω → ℕ}
    (hX : ∀ k, StronglyMeasurable (X k)) :
    IsStoppingTime (Filtration.natural X hX) (fun ω ↦ (hyperDieStopTime n X ω : WithTop ℕ)) :=
  isStoppingTime_hyperDieStopTime_of_adapted (Filtration.stronglyAdapted_natural hX).adapted

/-- `hyperDieStopTime n X` is measurable whenever each throw `X k` is measurable. -/
theorem measurable_hyperDieStopTime {n : ℕ} {X : ℕ → Ω → ℕ}
    (hmeas : ∀ k, Measurable (X k)) :
    Measurable (hyperDieStopTime n X) := by
  have hX : ∀ k, StronglyMeasurable (X k) := fun k ↦ (hmeas k).stronglyMeasurable
  have hstop := isStoppingTime_hyperDieStopTime (n := n) hX
  refine measurable_of_Iic fun i ↦ ?_
  have hset : hyperDieStopTime n X ⁻¹' Set.Iic i =
      {ω | (hyperDieStopTime n X ω : WithTop ℕ) ≤ (i : WithTop ℕ)} := by
    ext ω
    simp
  rw [hset]
  exact (Filtration.natural X hX).le i _ (hstop i)

/-- Under a probability measure `P`, if `X k` assigns probability `1 / n` to each face in
`{1, ..., n}`, then `X k` takes values in `{1, ..., n}` `P`-almost surely. -/
theorem ae_mem_Icc_of_probReal_eq_one_div {P : Measure Ω} [IsProbabilityMeasure P]
    {n k : ℕ} (hn : 1 ≤ n) {X : ℕ → Ω → ℕ} (hmeas : Measurable (X k))
    (hunif : ∀ j ∈ Finset.Icc 1 n, P.real {ω | X k ω = j} = 1 / (n : ℝ)) :
    ∀ᵐ ω ∂P, X k ω ∈ Set.Icc 1 n := by
  have hunion : {ω : Ω | X k ω ∈ Set.Icc 1 n} = ⋃ j ∈ Finset.Icc 1 n, {ω | X k ω = j} := by
    ext ω
    simp [Set.mem_Icc, Finset.mem_Icc]
  have hdisj : Set.PairwiseDisjoint (↑(Finset.Icc 1 n) : Set ℕ) (fun j ↦ {ω : Ω | X k ω = j}) :=
    fun i _ j _ hij ↦ Set.disjoint_left.mpr fun ω hi hj ↦ hij (hi.symm.trans hj)
  have hprob : P.real {ω : Ω | X k ω ∈ Set.Icc 1 n} = 1 := by
    rw [hunion, measureReal_biUnion_finset hdisj
      (fun j _ ↦ hmeas (measurableSet_singleton j))]
    rw [Finset.sum_congr rfl fun j hj ↦ hunif j hj, Finset.sum_const, Nat.card_Icc,
      Nat.add_sub_cancel, nsmul_eq_mul]
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    field_simp
  have hP1 : P {ω : Ω | X k ω ∈ Set.Icc 1 n} = 1 := by
    have hfin : P {ω : Ω | X k ω ∈ Set.Icc 1 n} ≠ ⊤ := measure_ne_top P _
    rw [← ENNReal.ofReal_toReal hfin, ← measureReal_def, hprob, ENNReal.ofReal_one]
  have hm_set : MeasurableSet {ω : Ω | X k ω ∈ Set.Icc 1 n} :=
    hmeas (t := Set.Icc 1 n) MeasurableSet.of_discrete
  rw [ae_iff]
  change P {ω : Ω | X k ω ∈ Set.Icc 1 n}ᶜ = 0
  rw [prob_compl_eq_one_sub hm_set, hP1, tsub_self]

private lemma probReal_lt_apply_of_uniform {P : Measure Ω} [IsProbabilityMeasure P]
    {n j : ℕ} (hn : 1 ≤ n) (hjn : j ≤ n) {X : ℕ → Ω → ℕ} (hmeas : Measurable (X j))
    (hunif : ∀ m ∈ Finset.Icc 1 n, P.real {ω | X j ω = m} = 1 / (n : ℝ)) :
    P.real {ω | j < X j ω} = ((n - j : ℕ) : ℝ) / (n : ℝ) := by
  have hae := ae_mem_Icc_of_probReal_eq_one_div hn hmeas hunif
  have hae_eq : ({ω : Ω | j < X j ω} : Set Ω) =ᵐ[P]
      (⋃ m ∈ Finset.Icc (j + 1) n, {ω | X j ω = m}) := by
    filter_upwards [hae] with ω hω
    simp only [Set.mem_Icc] at hω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_Icc, exists_prop]
    exact ⟨fun hlt ↦ ⟨X j ω, ⟨by omega, hω.2⟩, rfl⟩, fun ⟨m, hm, hXm⟩ ↦ by omega⟩
  rw [measureReal_congr hae_eq]
  have hdisj : Set.PairwiseDisjoint (↑(Finset.Icc (j + 1) n) : Set ℕ)
      (fun m ↦ {ω : Ω | X j ω = m}) :=
    fun a _ b _ hab ↦ Set.disjoint_left.mpr fun ω ha hb ↦ hab (ha.symm.trans hb)
  rw [measureReal_biUnion_finset hdisj (fun m _ ↦ hmeas (measurableSet_singleton m))]
  have hsum : ∑ m ∈ Finset.Icc (j + 1) n, P.real {ω | X j ω = m} =
      ∑ _m ∈ Finset.Icc (j + 1) n, (1 / (n : ℝ)) :=
    Finset.sum_congr rfl fun m hm ↦ hunif m (Finset.Icc_subset_Icc_left (by omega) hm)
  rw [hsum, Finset.sum_const, Nat.card_Icc]
  have hcard : n + 1 - (j + 1) = n - j := by omega
  rw [hcard, nsmul_eq_mul, mul_one_div]

private lemma prod_survival_eq_factorial {n m : ℕ} (hn : 1 ≤ n) (hm : m ≤ n - 1) :
    ∏ j ∈ Finset.Icc 1 m, (((n - j : ℕ) : ℝ) / (n : ℝ)) =
      ((n - 1).factorial : ℝ) / ((n : ℝ) ^ m * ((n - 1 - m).factorial : ℝ)) := by
  induction m with
  | zero =>
    have hfac_ne : ((n - 1).factorial : ℝ) ≠ 0 := by
      exact_mod_cast Nat.factorial_ne_zero (n - 1)
    simp [hfac_ne]
  | succ m ih =>
    rw [Finset.prod_Icc_succ_top (by omega), ih (by omega)]
    have h1 : n - (m + 1) = n - 1 - m := by omega
    have h2 : n - 1 - m = (n - 1 - (m + 1)) + 1 := by omega
    rw [h1, h2, Nat.factorial_succ, Nat.cast_mul, pow_succ]
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    have hpow_ne : (n : ℝ) ^ m ≠ 0 := pow_ne_zero _ hn_ne
    have hfac_ne : ((n - 1 - (m + 1)).factorial : ℝ) ≠ 0 := by
      exact_mod_cast Nat.factorial_ne_zero _
    have hstep_ne : (((n - 1 - (m + 1) + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
    field_simp

private lemma probReal_lt_hyperDieStopTime_eq {P : Measure Ω} [IsProbabilityMeasure P]
    {n m : ℕ} (hn : 1 ≤ n) (hm : m ≤ n - 1) {X : ℕ → Ω → ℕ}
    (hmeas : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
    (hunif : ∀ k ∈ Finset.Icc 1 n, ∀ j ∈ Finset.Icc 1 n, P.real {ω | X k ω = j} = 1 / (n : ℝ)) :
    P.real {ω | m < hyperDieStopTime n X ω} =
      1 - ∑ i ∈ Finset.Icc 1 m, mlynarPMFReal n i := by
  have hlt : m < n := by omega
  have hev : {ω : Ω | m < hyperDieStopTime n X ω} =
      ⋂ j ∈ Finset.Icc 1 m, (X j) ⁻¹' Set.Ioi j := by
    ext ω
    simp [lt_hyperDieStopTime_iff_of_lt hlt]
  rw [hev, measureReal_def,
    hindep.measure_inter_preimage_eq_mul (Finset.Icc 1 m) fun j _ ↦ MeasurableSet.of_discrete,
    ENNReal.toReal_prod]
  have hprod : (∏ j ∈ Finset.Icc 1 m, (P ((X j) ⁻¹' Set.Ioi j)).toReal) =
      ∏ j ∈ Finset.Icc 1 m, (((n - j : ℕ) : ℝ) / (n : ℝ)) := by
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [← measureReal_def]
    have hj_mem : j ∈ Finset.Icc 1 n := Finset.Icc_subset_Icc_right (by omega) hj
    exact probReal_lt_apply_of_uniform hn (Finset.mem_Icc.mp hj_mem).2 (hmeas j) (hunif j hj_mem)
  rw [hprod, prod_survival_eq_factorial hn hm, sum_Icc_mlynarPMFReal_eq_one_sub hn hm]
  ring

/-- For independent throws `X` that are uniformly distributed on `{1, ..., n}` for `1 ≤ k ≤ n`,
the hyper-die stopping time `hyperDieStopTime n X` has exact probability mass function
`mlynarPMFReal n`. -/
theorem probReal_hyperDieStopTime_eq_mlynarPMFReal {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 1 ≤ n) {X : ℕ → Ω → ℕ}
    (hmeas : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
    (hunif : ∀ k ∈ Finset.Icc 1 n, ∀ j ∈ Finset.Icc 1 n, P.real {ω | X k ω = j} = 1 / (n : ℝ))
    (k : ℕ) :
    P.real {ω | hyperDieStopTime n X ω = k} = mlynarPMFReal n k := by
  by_cases hk1 : k < 1
  · have hemp : {ω : Ω | hyperDieStopTime n X ω = k} = ∅ := by
      ext ω
      have h1 := (hyperDieStopTime_mem_Icc hn X ω).1
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      omega
    rw [hemp, measureReal_empty, mlynarPMFReal_of_lt_one hk1]
  by_cases hkn : n < k
  · have hemp : {ω : Ω | hyperDieStopTime n X ω = k} = ∅ := by
      ext ω
      have h2 := (hyperDieStopTime_mem_Icc hn X ω).2
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      omega
    rw [hemp, measureReal_empty, mlynarPMFReal_of_gt hkn]
  have hk_ge : 1 ≤ k := by omega
  have hk_le : k ≤ n := by omega
  have hτ_meas : Measurable (hyperDieStopTime n X) := measurable_hyperDieStopTime hmeas
  rcases eq_or_lt_of_le hk_le with hkn_eq | hk_lt
  · subst k
    have heq : {ω : Ω | hyperDieStopTime n X ω = n} = {ω | n - 1 < hyperDieStopTime n X ω} := by
      ext ω
      have hle := hyperDieStopTime_le n X ω
      simp only [Set.mem_ofPred_eq]
      omega
    rw [heq, probReal_lt_hyperDieStopTime_eq hn le_rfl hmeas hindep hunif,
      mlynarPMFReal_self_eq_one_sub_sum hn]
  · have hsplit : {ω : Ω | k - 1 < hyperDieStopTime n X ω} =
        {ω | hyperDieStopTime n X ω = k} ∪ {ω | k < hyperDieStopTime n X ω} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_union]
      omega
    have hdisj : Disjoint {ω : Ω | hyperDieStopTime n X ω = k}
        {ω | k < hyperDieStopTime n X ω} :=
      Set.disjoint_left.mpr fun ω h1 h2 ↦ by
        simp only [Set.mem_ofPred_eq] at h1 h2
        omega
    have hmeas_gt : MeasurableSet {ω : Ω | k < hyperDieStopTime n X ω} :=
      hτ_meas (t := Set.Ioi k) MeasurableSet.of_discrete
    have hadd := measureReal_union (μ := P) hdisj hmeas_gt
    rw [← hsplit, probReal_lt_hyperDieStopTime_eq hn (by omega) hmeas hindep hunif,
      probReal_lt_hyperDieStopTime_eq hn (by omega) hmeas hindep hunif] at hadd
    have hsum_step : ∑ i ∈ Finset.Icc 1 k, mlynarPMFReal n i =
        (∑ i ∈ Finset.Icc 1 (k - 1), mlynarPMFReal n i) + mlynarPMFReal n k := by
      conv_lhs => rw [(show k = k - 1 + 1 by omega), Finset.sum_Icc_succ_top (by omega)]
      rw [(show k - 1 + 1 = k by omega)]
    linarith

/-- Pushforward law of `hyperDieStopTime n X` on `ℕ` equals `mlynarMeasure n`. -/
theorem map_hyperDieStopTime_eq_mlynarMeasure {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 1 ≤ n) {X : ℕ → Ω → ℕ}
    (hmeas : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
    (hunif : ∀ k ∈ Finset.Icc 1 n, ∀ j ∈ Finset.Icc 1 n, P.real {ω | X k ω = j} = 1 / (n : ℝ)) :
    P.map (hyperDieStopTime n X) = mlynarMeasure n := by
  have hτ_meas : Measurable (hyperDieStopTime n X) := measurable_hyperDieStopTime hmeas
  refine Measure.ext_of_singleton fun k ↦ ?_
  rw [Measure.map_apply hτ_meas (measurableSet_singleton k), mlynarMeasure_singleton,
    ← probReal_hyperDieStopTime_eq_mlynarPMFReal hn hmeas hindep hunif k, measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top P _)]
  rfl

/-- Pushforward law of the real-valued gain `(hyperDieStopTime n X · : ℝ)` equals
`mlynarRealMeasure n`. -/
theorem map_natCast_hyperDieStopTime_eq_mlynarRealMeasure {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 1 ≤ n) {X : ℕ → Ω → ℕ}
    (hmeas : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
    (hunif : ∀ k ∈ Finset.Icc 1 n, ∀ j ∈ Finset.Icc 1 n, P.real {ω | X k ω = j} = 1 / (n : ℝ)) :
    P.map (fun ω ↦ (hyperDieStopTime n X ω : ℝ)) = mlynarRealMeasure n := by
  have hτ_meas : Measurable (hyperDieStopTime n X) := measurable_hyperDieStopTime hmeas
  change P.map ((Nat.cast : ℕ → ℝ) ∘ hyperDieStopTime n X) = mlynarRealMeasure n
  rw [← Measure.map_map Measurable.of_discrete hτ_meas,
    map_hyperDieStopTime_eq_mlynarMeasure hn hmeas hindep hunif, mlynarRealMeasure_def]

/-- `HasLaw` formulation for the `ℕ`-valued stopping-time gain `hyperDieStopTime n X`. -/
theorem hasLaw_hyperDieStopTime {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 1 ≤ n) {X : ℕ → Ω → ℕ}
    (hmeas : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
    (hunif : ∀ k ∈ Finset.Icc 1 n, ∀ j ∈ Finset.Icc 1 n, P.real {ω | X k ω = j} = 1 / (n : ℝ)) :
    HasLaw (hyperDieStopTime n X) (mlynarMeasure n) P where
  aemeasurable := (measurable_hyperDieStopTime hmeas).aemeasurable
  map_eq := map_hyperDieStopTime_eq_mlynarMeasure hn hmeas hindep hunif

/-- `HasLaw` formulation for the real-valued stopping-time gain
`fun ω ↦ (hyperDieStopTime n X ω : ℝ)`. -/
theorem hasLaw_natCast_hyperDieStopTime {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 1 ≤ n) {X : ℕ → Ω → ℕ}
    (hmeas : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
    (hunif : ∀ k ∈ Finset.Icc 1 n, ∀ j ∈ Finset.Icc 1 n, P.real {ω | X k ω = j} = 1 / (n : ℝ)) :
    HasLaw (fun ω ↦ (hyperDieStopTime n X ω : ℝ)) (mlynarRealMeasure n) P where
  aemeasurable := (Measurable.of_discrete.comp (measurable_hyperDieStopTime hmeas)).aemeasurable
  map_eq := map_natCast_hyperDieStopTime_eq_mlynarRealMeasure hn hmeas hindep hunif

end StoppingTimeAndLaw

/-! ### Canonical intended-domain probability space inhabitation -/

/-- Canonical infinite product probability measure on `ℕ → Fin n`, equipping each throw coordinate
with the discrete uniform measure on `Fin n`. -/
def hyperDieSampleMeasure (n : ℕ) : Measure (ℕ → Fin n) :=
  Measure.infinitePi fun _ : ℕ ↦ uniformOn (Set.univ : Set (Fin n))

/-- Unfolding identity for `hyperDieSampleMeasure`. -/
theorem hyperDieSampleMeasure_def (n : ℕ) :
    hyperDieSampleMeasure n =
      Measure.infinitePi fun _ : ℕ ↦ uniformOn (Set.univ : Set (Fin n)) := by
  rfl

/-- Canonical `k`-th throw random variable on `ℕ → Fin n`, taking values in `{1, ..., n}` via
`(ω k : ℕ) + 1`. -/
def hyperDieThrow (n : ℕ) (k : ℕ) (ω : ℕ → Fin n) : ℕ :=
  (ω k : ℕ) + 1

/-- Unfolding identity for `hyperDieThrow`. -/
theorem hyperDieThrow_def (n k : ℕ) (ω : ℕ → Fin n) :
    hyperDieThrow n k ω = (ω k : ℕ) + 1 := by
  rfl

@[simp, grind =]
theorem hyperDieThrow_apply (n k : ℕ) (ω : ℕ → Fin n) :
    hyperDieThrow n k ω = (ω k : ℕ) + 1 := by
  rfl

/-- Every coordinate `hyperDieThrow n k` takes values in `{1, ..., n}` pointwise. -/
theorem hyperDieThrow_mem_Icc (n k : ℕ) (ω : ℕ → Fin n) :
    1 ≤ hyperDieThrow n k ω ∧ hyperDieThrow n k ω ≤ n := by
  have hlt := (ω k).isLt
  simp only [hyperDieThrow_apply]
  omega

/-- For `n ≥ 1`, `hyperDieSampleMeasure n` is a probability measure on `ℕ → Fin n`. -/
theorem isProbabilityMeasure_hyperDieSampleMeasure {n : ℕ} (hn : 1 ≤ n) :
    IsProbabilityMeasure (hyperDieSampleMeasure n) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  rw [hyperDieSampleMeasure_def]
  infer_instance

/-- Each coordinate throw `hyperDieThrow n k` is measurable on `ℕ → Fin n`. -/
theorem measurable_hyperDieThrow (n k : ℕ) :
    Measurable (hyperDieThrow n k) :=
  (Measurable.of_discrete (f := fun x : Fin n ↦ (x : ℕ) + 1)).comp (measurable_pi_apply k)

/-- Each coordinate throw `hyperDieThrow n k` is strongly measurable on `ℕ → Fin n`. -/
theorem stronglyMeasurable_hyperDieThrow (n k : ℕ) :
    StronglyMeasurable (hyperDieThrow n k) :=
  (measurable_hyperDieThrow n k).stronglyMeasurable

/-- For `n ≥ 1`, the canonical throws `hyperDieThrow n` are mutually independent under
`hyperDieSampleMeasure n`. -/
theorem iIndepFun_hyperDieThrow {n : ℕ} (hn : 1 ≤ n) :
    iIndepFun (hyperDieThrow n) (hyperDieSampleMeasure n) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  exact iIndepFun_infinitePi (P := fun _ : ℕ ↦ uniformOn (Set.univ : Set (Fin n)))
    (X := fun _ : ℕ ↦ fun x : Fin n ↦ (x : ℕ) + 1) (fun _ ↦ Measurable.of_discrete)

/-- For `n ≥ 1`, every coordinate `hyperDieThrow n k` is uniformly distributed on `{1, ..., n}`
under `hyperDieSampleMeasure n`. -/
theorem probReal_hyperDieThrow_eq_one_div {n : ℕ} (hn : 1 ≤ n) (k : ℕ)
    {j : ℕ} (hj : j ∈ Finset.Icc 1 n) :
    (hyperDieSampleMeasure n).real {ω | hyperDieThrow n k ω = j} = 1 / (n : ℝ) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  rw [Finset.mem_Icc] at hj
  let j₀ : Fin n := ⟨j - 1, by omega⟩
  have hpre : {ω : ℕ → Fin n | hyperDieThrow n k ω = j} =
      (fun ω : ℕ → Fin n ↦ ω k) ⁻¹' {j₀} := by
    ext ω
    simp only [Set.mem_ofPred_eq, hyperDieThrow_apply, Set.mem_preimage, Set.mem_singleton_iff,
      Fin.ext_iff, j₀]
    omega
  rw [hpre, measureReal_def,
    ← Measure.map_apply (measurable_pi_apply k) (measurableSet_singleton j₀),
    hyperDieSampleMeasure_def, Measure.infinitePi_map_eval, uniformOn_univ]
  simp

/-- On the canonical sample space `ℕ → Fin n` (`n ≥ 1`), the hyper-die stopping time has law
`mlynarMeasure n`. -/
theorem hasLaw_canonical_hyperDieStopTime {n : ℕ} (hn : 1 ≤ n) :
    HasLaw (hyperDieStopTime n (hyperDieThrow n)) (mlynarMeasure n) (hyperDieSampleMeasure n) := by
  have := isProbabilityMeasure_hyperDieSampleMeasure hn
  exact hasLaw_hyperDieStopTime hn (measurable_hyperDieThrow n) (iIndepFun_hyperDieThrow hn)
    fun k _ _ hj ↦ probReal_hyperDieThrow_eq_one_div hn k hj

/-- On the canonical sample space `ℕ → Fin n` (`n ≥ 1`), the real-valued hyper-die stopping-time
gain has law `mlynarRealMeasure n`. -/
theorem hasLaw_canonical_natCast_hyperDieStopTime {n : ℕ} (hn : 1 ≤ n) :
    HasLaw (fun ω ↦ (hyperDieStopTime n (hyperDieThrow n) ω : ℝ))
      (mlynarRealMeasure n) (hyperDieSampleMeasure n) := by
  have := isProbabilityMeasure_hyperDieSampleMeasure hn
  exact hasLaw_natCast_hyperDieStopTime hn (measurable_hyperDieThrow n) (iIndepFun_hyperDieThrow hn)
    fun k _ _ hj ↦ probReal_hyperDieThrow_eq_one_div hn k hj

/-- Joint inhabitation of all hyper-die game hypotheses for every `n ≥ 1` on the canonical infinite
product space `ℕ → Fin n`. -/
theorem exists_hyperDieGame_model {n : ℕ} (hn : 1 ≤ n) :
    ∃ (P : Measure (ℕ → Fin n)) (X : ℕ → (ℕ → Fin n) → ℕ),
      IsProbabilityMeasure P ∧
      (∀ k, Measurable (X k)) ∧
      iIndepFun X P ∧
      (∀ k ∈ Finset.Icc 1 n, ∀ j ∈ Finset.Icc 1 n, P.real {ω | X k ω = j} = 1 / (n : ℝ)) ∧
      HasLaw (hyperDieStopTime n X) (mlynarMeasure n) P := by
  exact ⟨hyperDieSampleMeasure n, hyperDieThrow n, isProbabilityMeasure_hyperDieSampleMeasure hn,
    measurable_hyperDieThrow n, iIndepFun_hyperDieThrow hn,
    fun k _ _ hj ↦ probReal_hyperDieThrow_eq_one_div hn k hj,
    hasLaw_canonical_hyperDieStopTime hn⟩

/-! ### Part 3: Standard 6-sided die puzzle -/

/-- Exact rational expected value `899 / 324` of the Mlynar gain sum for a fair 6-sided die. -/
theorem sum_mul_mlynarPMFReal_six :
    ∑ k ∈ Finset.Icc (1 : ℕ) 6, (k : ℝ) * mlynarPMFReal 6 k = 899 / 324 := by
  have hIcc : Finset.Icc (1 : ℕ) 6 = {1, 2, 3, 4, 5, 6} := by decide
  rw [hIcc]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
    Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton, mlynarPMFReal_def]
  norm_num [Nat.factorial]

/-- Bochner expectation of the identity under `mlynarRealMeasure 6` equals `899 / 324`. -/
theorem integral_id_mlynarRealMeasure_six :
    ∫ x, x ∂mlynarRealMeasure 6 = 899 / 324 := by
  rw [integral_mlynarRealMeasure (by omega), sum_mul_mlynarPMFReal_six]

/-- The 4-decimal approximation `2.7747 = 27747 / 10000` agrees with the exact expected gain of the
6-sided die game within `10⁻⁵`. -/
theorem abs_sum_mul_mlynarPMFReal_six_sub_lt :
    |(∑ k ∈ Finset.Icc (1 : ℕ) 6, (k : ℝ) * mlynarPMFReal 6 k) - (27747 / 10000 : ℝ)| <
      1 / 100000 := by
  rw [sum_mul_mlynarPMFReal_six]
  norm_num

/-- On the canonical fair 6-sided die sample space `ℕ → Fin 6`, `hyperDieSampleMeasure 6` is a
probability measure, `hyperDieThrow 6` is an i.i.d. uniform sequence on `{1, ..., 6}`, and the
expected stopping-time gain equals `899 / 324`. -/
theorem integral_canonical_hyperDieStopTime_six :
    ∫ ω, (hyperDieStopTime 6 (hyperDieThrow 6) ω : ℝ) ∂hyperDieSampleMeasure 6 = 899 / 324 := by
  rw [(hasLaw_canonical_natCast_hyperDieStopTime (n := 6) (by omega)).integral_eq,
    integral_id_mlynarRealMeasure_six]

/-- Exact rational values of the Mlynar probability mass function for `n = 6` at `k = 1, ..., 6`.
-/
theorem mlynarPMFReal_six_values :
    mlynarPMFReal 6 1 = 1 / 6 ∧
    mlynarPMFReal 6 2 = 5 / 18 ∧
    mlynarPMFReal 6 3 = 5 / 18 ∧
    mlynarPMFReal 6 4 = 5 / 27 ∧
    mlynarPMFReal 6 5 = 25 / 324 ∧
    mlynarPMFReal 6 6 = 5 / 324 := by
  simp only [mlynarPMFReal_def]
  norm_num [Nat.factorial]

/-- Concrete joint witness on `ℕ → Fin 6` realizing the fair 6-sided hyper-die game, filtration
stopping-time property, Mlynar law, and exact rational expectation `899 / 324`. -/
theorem exists_canonical_hyperDieGame_six :
    ∃ (P : Measure (ℕ → Fin 6)) (X : ℕ → (ℕ → Fin 6) → ℕ)
      (hX : ∀ k, StronglyMeasurable (X k)),
      IsProbabilityMeasure P ∧
      iIndepFun X P ∧
      (∀ k ∈ Finset.Icc 1 6, ∀ j ∈ Finset.Icc 1 6, P.real {ω | X k ω = j} = 1 / 6) ∧
      IsStoppingTime (Filtration.natural X hX)
        (fun ω ↦ (hyperDieStopTime 6 X ω : WithTop ℕ)) ∧
      HasLaw (hyperDieStopTime 6 X) (mlynarMeasure 6) P ∧
      ∫ ω, (hyperDieStopTime 6 X ω : ℝ) ∂P = 899 / 324 := by
  refine ⟨hyperDieSampleMeasure 6, hyperDieThrow 6, stronglyMeasurable_hyperDieThrow 6,
    isProbabilityMeasure_hyperDieSampleMeasure (by omega), iIndepFun_hyperDieThrow (by omega),
    fun k _ _ hj ↦ ?_,
    isStoppingTime_hyperDieStopTime (stronglyMeasurable_hyperDieThrow 6),
    hasLaw_canonical_hyperDieStopTime (by omega),
    integral_canonical_hyperDieStopTime_six⟩
  simpa using probReal_hyperDieThrow_eq_one_div (n := 6) (by omega) k hj

end Papers.arxiv_2102_03030

end
