module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhixiong Chen, Ana I. Gómez, Domingo
   Gómez-Pérez, Andrew Tirkel, "Correlation, Linear Complexity, Maximum order Complexity on
   Families of binary Sequences", arXiv:2107.11840 (v1), https://arxiv.org/abs/2107.11840.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2107_11840.Basic
public import Papers.arxiv_2107_11840.FermatQuotient
public import Papers.arxiv_2107_11840.HallSextic
public import Papers.arxiv_2107_11840.MSequence

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Boundary and Parameter Counterexamples on Canonical Sequence Carriers

This module formalizes unconditional counterexamples under standard Lean axioms on the canonical
sequence complexity and correlation carriers (`nthLinearComplexity`, `aperiodicCorrelation`,
`periodicCorrelation`, `HasPeriodicFullPeak`, `HasAperiodicHalfPeak`, `fermatThresholdSeq`,
`hallSexticSeq`, and `mSequence`), certifying the exact boundary hypotheses and constants needed in
`arXiv:2107.11840v1`:

1. **Periodic full-peak boundary cases**: `counterexample_thm2_period_one` (`T = 1`) and
   `counterexample_thm2_t_eq_one` (`t = 1`).
2. **Strict `k < K` half-peak hypothesis in the Stirling linear-complexity bound**:
   `counterexample_cor4_K_eq_two` (`K = 2`, alternating sequence, every `δ : ℝ`) and
   `counterexample_cor4_K_eq_three` (`K = 3`, binary $m$-sequences via `2 / 3 < Real.log 2`,
   every `δ : ℝ`).
3. **Unbounded prefix length beyond one period**: `counterexample_fermat_unbounded_N` (`N > p ^ 2`)
   and `counterexample_hall_unbounded_N` (`N > T`) showing periodicity collapse of
   `nthLinearComplexity`.
4. **$K$-error linear complexity perturbation and small-$N$ threshold prefixes**:
   `counterexample_cor8_perturbation_factor`, `counterexample_cor8_fermat_small_N`,
   `counterexample_cor8_fermat_thirteen_six`, `counterexample_cor9_hall_seven_six`,
   `counterexample_cor9_hall_nineteen_six`, and `counterexample_cor9_hall_sixtyseven_six`.
5. **Table 1 binomial threshold checks and repairs (Rows 2--7)**:
   `counterexample_table1_small_kasami`, `table1_small_kasami_repaired`,
   `counterexample_table1_gold`, `table1_gold_repaired`,
   `counterexample_table1_large_kasami`, `table1_large_kasami_repaired`,
   `counterexample_table1_three_term_trace`, `table1_three_term_trace_repaired`,
   `counterexample_table1_five_term_trace`, `table1_five_term_trace_repaired`,
   `counterexample_table1_welch_gong`, `table1_welch_gong_small_m_repaired`, and
   `table1_welch_gong_repaired`.

## Main declarations

* `Papers.arxiv_2107_11840.counterexample_thm2_period_one`,
  `Papers.arxiv_2107_11840.counterexample_thm2_t_eq_one`.
* `Papers.arxiv_2107_11840.counterexample_cor4_K_eq_two`,
  `Papers.arxiv_2107_11840.counterexample_cor4_K_eq_three`.
* `Papers.arxiv_2107_11840.counterexample_fermat_unbounded_N`,
  `Papers.arxiv_2107_11840.counterexample_hall_unbounded_N`.
* `Papers.arxiv_2107_11840.counterexample_cor8_perturbation_factor`,
  `Papers.arxiv_2107_11840.counterexample_cor8_fermat_small_N`,
  `Papers.arxiv_2107_11840.counterexample_cor8_fermat_thirteen_six`,
  `Papers.arxiv_2107_11840.counterexample_cor9_hall_seven_six`,
  `Papers.arxiv_2107_11840.counterexample_cor9_hall_nineteen_six`,
  `Papers.arxiv_2107_11840.counterexample_cor9_hall_sixtyseven_six`.
* `Papers.arxiv_2107_11840.counterexample_table1_small_kasami`,
  `Papers.arxiv_2107_11840.table1_small_kasami_repaired`,
  `Papers.arxiv_2107_11840.counterexample_table1_gold`,
  `Papers.arxiv_2107_11840.table1_gold_repaired`,
  `Papers.arxiv_2107_11840.counterexample_table1_large_kasami`,
  `Papers.arxiv_2107_11840.table1_large_kasami_repaired`,
  `Papers.arxiv_2107_11840.counterexample_table1_three_term_trace`,
  `Papers.arxiv_2107_11840.table1_three_term_trace_repaired`,
  `Papers.arxiv_2107_11840.counterexample_table1_five_term_trace`,
  `Papers.arxiv_2107_11840.table1_five_term_trace_repaired`,
  `Papers.arxiv_2107_11840.counterexample_table1_welch_gong`,
  `Papers.arxiv_2107_11840.table1_welch_gong_small_m_repaired`,
  `Papers.arxiv_2107_11840.table1_welch_gong_repaired`.

## Source correspondence

* `main.tex` (`arXiv:2107.11840v1`):
  - Section 2 (Theorem 2, Corollary 4, Table 1): boundary
    conditions `T ≥ 2`, `t ≥ 2`, inclusive half-peak exclusion up to `2 * ⌊K / 2⌋` / parity of
    `K`, and Table 1 binomial threshold checks across Rows 2--7.
  - Section 3 (Corollaries 6--9): single-period restrictions `N ≤ p ^ 2` and `N ≤ T`,
    bit-flip perturbation factor `4 * K` for order-`2` correlation, and small-`N` prefixes of
    `fermatThresholdSeq p` and `hallSexticSeq T g`.
-/

public section

namespace Papers.arxiv_2107_11840

open Finset

/-! ### 1. Periodic Full-Peak Boundary Counterexamples (`T = 1` and `t = 1`) -/

section PeriodicBoundary

/-- Period-`1` boundary counterexample for periodic full-peak existence: the all-zero sequence
`0 : ℕ → Fin 2` is `1`-periodic with stabilized linear complexity
`nthLinearComplexity 0 (2 * 1) = 0`, satisfying
`2 ^ nthLinearComplexity 0 (2 * 1) ≤ ∑ i ∈ Finset.range ((t - 1) / 2 + 1), (1 : ℕ).choose i`
for every `t > 0`, yet `¬ HasPeriodicFullPeak 0 k 1` for every `k > 1`. -/
theorem counterexample_thm2_period_one :
    Function.Periodic (0 : ℕ → Fin 2) 1 ∧
      nthLinearComplexity (0 : ℕ → Fin 2) (2 * 1) = 0 ∧
      (∀ t : ℕ, 0 < t →
        2 ^ nthLinearComplexity (0 : ℕ → Fin 2) (2 * 1) ≤
          ∑ i ∈ Finset.range ((t - 1) / 2 + 1), (1 : ℕ).choose i) ∧
      ∀ k : ℕ, 1 < k → ¬ HasPeriodicFullPeak (0 : ℕ → Fin 2) k 1 := by
  refine ⟨fun _ ↦ rfl, nthLinearComplexity_zero (2 * 1), ?_, ?_⟩
  · intro t _
    rw [nthLinearComplexity_zero, pow_zero]
    have h0 : 0 ∈ Finset.range ((t - 1) / 2 + 1) := Finset.mem_range.mpr (Nat.succ_pos _)
    exact (Nat.choose_zero_right 1).symm.le.trans
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) h0)
  · intro k hk
    rw [hasPeriodicFullPeak_iff]
    have hle0 : periodicCorrelation (0 : ℕ → Fin 2) k 1 ≤ 0 := by
      refine periodicCorrelation_le_of_forall fun D hD ↦ ?_
      have hi : (⟨0, by omega⟩ : Fin k) < ⟨1, by omega⟩ := by simp
      have hlt : (D ⟨0, by omega⟩ : ℕ) < (D ⟨1, by omega⟩ : ℕ) := hD hi
      have h0_lt : (D ⟨0, by omega⟩ : ℕ) < 1 := (D ⟨0, by omega⟩).isLt
      have h1_lt : (D ⟨1, by omega⟩ : ℕ) < 1 := (D ⟨1, by omega⟩).isLt
      omega
    omega

/-- Weight-bound `t = 1` boundary counterexample for periodic full-peak existence: for every period
`T ≥ 1`, the all-zero sequence `0 : ℕ → Fin 2` is `T`-periodic with
`nthLinearComplexity 0 (2 * T) = 0` and satisfies
`2 ^ nthLinearComplexity 0 (2 * T) ≤ ∑ i ∈ Finset.range ((1 - 1) / 2 + 1), T.choose i`, achieving
`HasPeriodicFullPeak 0 1 T` at order `k = 1`, while admitting no `k` with `1 < k ≤ 1`. -/
theorem counterexample_thm2_t_eq_one (T : ℕ) (hT : 1 ≤ T) :
    Function.Periodic (0 : ℕ → Fin 2) T ∧
      nthLinearComplexity (0 : ℕ → Fin 2) (2 * T) = 0 ∧
      2 ^ nthLinearComplexity (0 : ℕ → Fin 2) (2 * T) ≤
        ∑ i ∈ Finset.range ((1 - 1) / 2 + 1), T.choose i ∧
      HasPeriodicFullPeak (0 : ℕ → Fin 2) 1 T ∧
      ¬ ∃ k : ℕ, 1 < k ∧ k ≤ 1 ∧ HasPeriodicFullPeak (0 : ℕ → Fin 2) k T := by
  refine ⟨fun _ ↦ rfl, nthLinearComplexity_zero (2 * T), ?_, ?_, ?_⟩
  · rw [nthLinearComplexity_zero]
    simp
  · rw [hasPeriodicFullPeak_iff]
    refine le_antisymm (periodicCorrelation_le (0 : ℕ → Fin 2) 1 T) ?_
    let D : Fin 1 → Fin T := fun _ ↦ ⟨0, hT⟩
    have hD : StrictMono D := fun i j hij ↦ by
      fin_cases i; fin_cases j; exact (lt_irrefl _ hij).elim
    have hcs : corrSum (0 : ℕ → Fin 2) T (fun j ↦ (D j : ℕ)) = (T : ℤ) := by
      rw [corrSum_def]
      simp
    have habs : (corrSum (0 : ℕ → Fin 2) T (fun j ↦ (D j : ℕ))).natAbs = T := by
      rw [hcs]; rfl
    have hle := le_periodicCorrelation (S := (0 : ℕ → Fin 2)) hD
    omega
  · rintro ⟨k, hk1, hk2, _⟩
    omega

end PeriodicBoundary

/-! ### 2. Strict `k < K` Half-Peak Counterexamples (`K = 2` and `K = 3`) -/

section StirlingBoundCounterexamples

private def altSeq (n : ℕ) : Fin 2 :=
  ⟨n % 2, Nat.mod_lt n (by decide)⟩

private lemma neg_one_pow_mod_two_pair (m : ℕ) :
    (-1 : ℤ) ^ (m % 2) + (-1 : ℤ) ^ ((m + 1) % 2) = 0 := by
  rcases Nat.mod_two_eq_zero_or_one m with hm | hm
  · have hm1 : (m + 1) % 2 = 1 := by omega
    simp [hm, hm1]
  · have hm1 : (m + 1) % 2 = 0 := by omega
    simp [hm, hm1]

private lemma sum_range_two_mul_alt (d q : ℕ) :
    (∑ n ∈ Finset.range (2 * q), (-1 : ℤ) ^ ((n + d) % 2)) = 0 := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, show 2 * q + 2 = (2 * q + 1) + 1 by ring,
      Finset.sum_range_succ, Finset.sum_range_succ, ih, zero_add,
      show 2 * q + 1 + d = (2 * q + d) + 1 by ring]
    exact neg_one_pow_mod_two_pair (2 * q + d)

private lemma aperiodicCorrelation_altSeq_one_le (N : ℕ) :
    aperiodicCorrelation altSeq 1 N ≤ 1 := by
  refine aperiodicCorrelation_le_of_forall fun U D _ _ _ ↦ ?_
  have hcorr : corrSum altSeq U D =
      ∑ n ∈ Finset.range U, (-1 : ℤ) ^ ((n + D 0) % 2) := by
    rw [corrSum_def]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Fin.sum_univ_one]
    rfl
  rw [hcorr]
  have hdiv : U = 2 * (U / 2) + U % 2 := (Nat.div_add_mod U 2).symm
  rcases Nat.mod_two_eq_zero_or_one U with hm | hm
  · rw [hdiv, hm, add_zero, sum_range_two_mul_alt]
    simp
  · rw [hdiv, hm, Finset.sum_range_succ, sum_range_two_mul_alt, zero_add]
    simp

/-- For every real constant `δ`, the alternating binary sequence `n ↦ n % 2` refutes the literal
strict-`k < K` logarithmic linear-complexity lower bound at `K = 2`: for sufficiently large `N`
with `2 ^ 2 < N`, no order `1 ≤ k < 2` has an aperiodic half peak, yet `nthLinearComplexity S N ≤ 2`
lies below `(1 / 2) * 2 * (Real.log N + 1 - Real.log 2) - (1 / 2) * Real.log 2 + δ`. -/
theorem counterexample_cor4_K_eq_two (δ : ℝ) :
    ∃ (N : ℕ) (S : ℕ → Fin 2),
      2 ^ 2 < N ∧
        (∀ k : ℕ, 1 ≤ k → k < 2 → ¬ HasAperiodicHalfPeak S k N) ∧
        (nthLinearComplexity S N : ℝ) ≤
          (1 / 2 : ℝ) * 2 * (Real.log N + 1 - Real.log 2) -
            (1 / 2 : ℝ) * Real.log 2 + δ := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let target : ℝ := 1 + (3 / 2 : ℝ) * Real.log 2 - δ
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (target / Real.log 2)
  let m : ℕ := max m₀ 3
  let N : ℕ := 2 ^ m
  have hm3 : 3 ≤ m := le_max_right m₀ 3
  have hN8 : 8 ≤ N := by
    dsimp [N]
    calc
      8 = 2 ^ 3 := by decide
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm3
  refine ⟨N, altSeq, by omega, ?_, ?_⟩
  · intro k hk1 hk2
    have hk : k = 1 := by omega
    subst hk
    rw [hasAperiodicHalfPeak_iff_nat]
    have hle1 : aperiodicCorrelation altSeq 1 N ≤ 1 := aperiodicCorrelation_altSeq_one_le N
    omega
  · have hL_le : (nthLinearComplexity altSeq N : ℝ) ≤ 2 := by
      exact_mod_cast nthLinearComplexity_alt_le N
    have hm_ge : (m₀ : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_max_left m₀ 3
    have hmul_gt : target < (m₀ : ℝ) * Real.log 2 := (div_lt_iff₀ hlog2_pos).mp hm₀
    have hlogN : Real.log (N : ℝ) = (m : ℝ) * Real.log 2 := by
      dsimp [N]
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    have hmul_le : (m₀ : ℝ) * Real.log 2 ≤ (m : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_right hm_ge hlog2_pos.le
    rw [hlogN]
    dsimp [target] at hmul_gt
    linarith

private lemma log_two_lt_one : Real.log 2 < 1 := by
  have h := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)
  linarith

private lemma two_div_three_lt_log_two : (2 : ℝ) / 3 < Real.log 2 := by
  have hlt := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 20 / 21) (by norm_num)
  have hdiv : Real.log ((20 : ℝ) / 21) = Real.log 20 - Real.log 21 :=
    Real.log_div (by norm_num) (by norm_num)
  have hpow : Real.log (((21 : ℝ) / 20) ^ 14) < Real.log 2 :=
    Real.log_lt_log (by positivity) (by norm_num)
  rw [Real.log_pow, Real.log_div (by norm_num) (by norm_num)] at hpow
  rw [hdiv] at hlt
  norm_num at hpow hlt
  linarith

private lemma four_mul_add_three_le_two_pow {m : ℕ} (hm : 5 ≤ m) :
    4 * m + 3 ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hk5 : 32 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hk
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    omega

/-- For every real constant `δ`, primitive binary $m$-sequences refute the literal strict-`k < K`
logarithmic linear-complexity lower bound at odd `K = 3`: for sufficiently large `ℓ ≥ 2`, primitive
`α : (GaloisField 2 ℓ)ˣ`, and `N = 2 ^ ℓ - 1 > 3 ^ 2`, neither `k = 1` nor `k = 2` has an aperiodic
half peak, yet `nthLinearComplexity (mSequence α) N ≤ ℓ` lies below
`(1 / 2) * 3 * (Real.log N + 1 - Real.log 3) - (1 / 2) * Real.log 3 + δ` because
`1 / Real.log 2 < 3 / 2`. -/
theorem counterexample_cor4_K_eq_three (δ : ℝ) :
    ∃ (ℓ : ℕ) (α : (GaloisField 2 ℓ)ˣ) (N : ℕ),
      2 ≤ ℓ ∧ orderOf α = 2 ^ ℓ - 1 ∧ 3 ^ 2 < N ∧
        (∀ k : ℕ, 1 ≤ k → k < 3 → ¬ HasAperiodicHalfPeak (mSequence α) k N) ∧
        (nthLinearComplexity (mSequence α) N : ℝ) ≤
          (1 / 2 : ℝ) * 3 * (Real.log N + 1 - Real.log 3) -
            (1 / 2 : ℝ) * Real.log 3 + δ := by
  have hlog2_gt : (2 : ℝ) / 3 < Real.log 2 := two_div_three_lt_log_two
  have hlog2_pos : 0 < Real.log 2 := by linarith
  let η : ℝ := (3 / 2 : ℝ) * Real.log 2 - 1
  have hη_pos : 0 < η := by dsimp [η]; linarith
  let Cδ : ℝ :=
    -(3 / 2 : ℝ) * Real.log 2 + (3 / 2 : ℝ) * (1 - Real.log 3) - (1 / 2 : ℝ) * Real.log 3 + δ
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt ((-Cδ) / (2 * η))
  let m : ℕ := max m₀ 5
  let ℓ : ℕ := 2 * m
  let N : ℕ := 2 ^ ℓ - 1
  have hm5 : 5 ≤ m := le_max_right m₀ 5
  have hℓ10 : 10 ≤ ℓ := by dsimp [ℓ]; omega
  obtain ⟨α, hα⟩ := exists_primitive_unit_galoisField ℓ (by omega)
  have h2pow10 : 1024 ≤ 2 ^ ℓ := by
    calc
      1024 = 2 ^ 10 := by decide
      _ ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by decide) hℓ10
  refine ⟨ℓ, α, N, by omega, hα, by dsimp [N]; omega, ?_, ?_⟩
  · intro k hk1 hk3
    rw [hasAperiodicHalfPeak_iff, not_le]
    have hcorr_le : (aperiodicCorrelation (mSequence α) k N : ℝ) ≤
        (2 : ℝ) ^ ((ℓ : ℝ) / 2) * (ℓ * Real.log 2 + 1) + 1 := by
      have hk12 : k = 1 ∨ k = 2 := by omega
      rcases hk12 with rfl | rfl
      · exact aperiodicCorrelation_mSequence_one_le hα (by omega) le_rfl
      · exact aperiodicCorrelation_mSequence_two_le hα (by omega) le_rfl
    have hrpow : (2 : ℝ) ^ ((ℓ : ℝ) / 2) = (2 : ℝ) ^ m := by
      have hdiv : ((ℓ : ℝ) / 2) = ((m : ℕ) : ℝ) := by dsimp [ℓ]; push_cast; ring
      rw [hdiv, Real.rpow_natCast]
    have h2m_ge : (32 : ℝ) ≤ (2 : ℝ) ^ m := by
      have hnat : 32 ≤ 2 ^ m := by
        calc
          32 = 2 ^ 5 := by decide
          _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm5
      exact_mod_cast hnat
    have h4m : (4 : ℝ) * m + 3 ≤ (2 : ℝ) ^ m := by
      exact_mod_cast four_mul_add_three_le_two_pow hm5
    have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have hℓ_cast : (ℓ : ℝ) = 2 * (m : ℝ) := by dsimp [ℓ]; push_cast; ring
    have hlog2_lt : Real.log 2 < 1 := log_two_lt_one
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have hlin_lt : 2 * ((ℓ : ℝ) * Real.log 2 + 1) < 4 * (m : ℝ) + 2 := by
      rw [hℓ_cast]; nlinarith
    have hN_cast : (N : ℝ) = (2 : ℝ) ^ (2 * m) - 1 := by
      dsimp [N, ℓ]
      have h1 : 1 ≤ 2 ^ (2 * m) := Nat.one_le_two_pow
      rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    have hpow_sq : (2 : ℝ) ^ m * (2 : ℝ) ^ m = (2 : ℝ) ^ (2 * m) := by
      rw [← pow_add, two_mul]
    have hstrict : (2 : ℝ) ^ ((ℓ : ℝ) / 2) * ((ℓ : ℝ) * Real.log 2 + 1) + 1 < (N : ℝ) / 2 := by
      rw [hrpow, hN_cast]
      have h1 : (2 : ℝ) ^ m * (2 * ((ℓ : ℝ) * Real.log 2 + 1)) <
          (2 : ℝ) ^ m * (4 * (m : ℝ) + 2) :=
        mul_lt_mul_of_pos_left hlin_lt h2m_pos
      have h2 : (2 : ℝ) ^ m * (4 * (m : ℝ) + 3) ≤ (2 : ℝ) ^ (2 * m) := by
        calc
          (2 : ℝ) ^ m * (4 * (m : ℝ) + 3) ≤ (2 : ℝ) ^ m * (2 : ℝ) ^ m :=
            mul_le_mul_of_nonneg_left h4m h2m_pos.le
          _ = (2 : ℝ) ^ (2 * m) := hpow_sq
      linarith
    exact hcorr_le.trans_lt hstrict
  · have hL_le : (nthLinearComplexity (mSequence α) N : ℝ) ≤ (ℓ : ℝ) := by
      exact_mod_cast nthLinearComplexity_mSequence_le α (by omega) N
    have hN_lower_nat : 2 ^ (ℓ - 1) ≤ N := by
      dsimp [N]
      have hsplit : 2 ^ ℓ = 2 * 2 ^ (ℓ - 1) := by
        conv_lhs => rw [show ℓ = (ℓ - 1) + 1 by omega, pow_succ']
      have hpos : 1 ≤ 2 ^ (ℓ - 1) := Nat.one_le_two_pow
      omega
    have hN_lower : (2 : ℝ) ^ (ℓ - 1) ≤ (N : ℝ) := by exact_mod_cast hN_lower_nat
    have hlogN_ge : ((ℓ : ℝ) - 1) * Real.log 2 ≤ Real.log (N : ℝ) := by
      have hle := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ (ℓ - 1)) hN_lower
      rw [Real.log_pow, Nat.cast_sub (by omega : 1 ≤ ℓ), Nat.cast_one] at hle
      exact hle
    have hm_ge : (m₀ : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_max_left m₀ 5
    have h2η_pos : 0 < 2 * η := by positivity
    have hmul_gt : -Cδ < (m₀ : ℝ) * (2 * η) := (div_lt_iff₀ h2η_pos).mp hm₀
    have hℓ_cast : (ℓ : ℝ) = 2 * (m : ℝ) := by dsimp [ℓ]; push_cast; ring
    have hgap_pos : 0 < (ℓ : ℝ) * η + Cδ := by
      have hmul_le : (m₀ : ℝ) * (2 * η) ≤ (m : ℝ) * (2 * η) :=
        mul_le_mul_of_nonneg_right hm_ge h2η_pos.le
      rw [hℓ_cast]
      linarith
    dsimp [η, Cδ] at hgap_pos
    nlinarith

end StirlingBoundCounterexamples

/-! ### 3. Unbounded-`N` Periodicity Collapse for `fermatThresholdSeq` -/

section PeriodicityCollapse

/-- Periodicity collapse of `fermatThresholdSeq p` when `N` is not bounded above by the period
`p ^ 2`: for every prime `p`, `HasAperiodicHalfPeak (fermatThresholdSeq p) 2 (2 * p ^ 2)` holds,
and for every positive constant `c > 0` there exists `N : ℕ` with `p ^ 2 < N` and
`2 * (p : ℝ) ^ 2 * (Real.log p) ^ 3 < N` such that
`(nthLinearComplexity (fermatThresholdSeq p) N : ℝ) ≤ c * Real.log N`. -/
theorem counterexample_fermat_unbounded_N (p : ℕ) [Fact p.Prime] :
    HasAperiodicHalfPeak (fermatThresholdSeq p) 2 (2 * p ^ 2) ∧
      ∀ c : ℝ, 0 < c →
        ∃ N : ℕ, p ^ 2 < N ∧ 2 * (p : ℝ) ^ 2 * (Real.log p) ^ 3 < N ∧
          (nthLinearComplexity (fermatThresholdSeq p) N : ℝ) ≤ c * Real.log N := by
  have hp : p.Prime := Fact.out
  have hp2_pos : 0 < p ^ 2 := pow_pos hp.pos 2
  constructor
  · rw [hasAperiodicHalfPeak_iff_nat]
    let D : Fin 2 → ℕ := ![0, p ^ 2]
    have hU : p ^ 2 ≤ 2 * p ^ 2 := by omega
    have hD : StrictMono D := fun i j hij ↦ by
      fin_cases i <;> fin_cases j
      · exact (lt_irrefl _ hij).elim
      · simpa [D] using hp2_pos
      · exact ( nomatch hij )
      · exact (lt_irrefl _ hij).elim
    have hUD : ∀ j : Fin 2, p ^ 2 + D j ≤ 2 * p ^ 2 := fun j ↦ by
      fin_cases j <;> simp [D] <;> omega
    have hcs : corrSum (fermatThresholdSeq p) (p ^ 2) D = ((p ^ 2 : ℕ) : ℤ) := by
      rw [corrSum_def]
      have hterm : ∀ n ∈ Finset.range (p ^ 2),
          (-1 : ℤ) ^ (∑ j : Fin 2, (fermatThresholdSeq p (n + D j) : ℕ)) = 1 := fun n _ ↦ by
        rw [Fin.sum_univ_two]
        simp only [D, Matrix.cons_val_zero, Matrix.cons_val_one, add_zero,
          fermatThresholdSeq_periodic p n, ← two_mul, pow_mul]
        norm_num
      rw [Finset.sum_congr rfl hterm]
      simp
    have habs : (corrSum (fermatThresholdSeq p) (p ^ 2) D).natAbs = p ^ 2 := by
      rw [hcs]; rfl
    have hle := le_aperiodicCorrelation (S := fermatThresholdSeq p) hU hD hUD
    rw [habs] at hle
    omega
  · intro c hc
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hc_log2 : 0 < c * Real.log 2 := mul_pos hc hlog2_pos
    let B : ℝ := max ((p ^ 2 : ℕ) : ℝ) (2 * (p : ℝ) ^ 2 * (Real.log p) ^ 3)
    obtain ⟨m₁, hm₁⟩ := exists_nat_gt B
    obtain ⟨m₂, hm₂⟩ := exists_nat_gt (((p ^ 2 : ℕ) : ℝ) / (c * Real.log 2))
    let m : ℕ := max m₁ m₂ + 1
    let N : ℕ := 2 ^ m
    have hm_gt_m1 : m₁ < m := by dsimp [m]; omega
    have hm_ge_m2 : m₂ ≤ m := by dsimp [m]; omega
    have hm_lt_N_nat : m < N := Nat.lt_two_pow_self
    have hm_lt_N : (m : ℝ) < (N : ℝ) := by exact_mod_cast hm_lt_N_nat
    have hB_lt_m : B < (m : ℝ) :=
      hm₁.trans (by exact_mod_cast hm_gt_m1)
    have hp2_lt_N : p ^ 2 < N := by
      have hreal : ((p ^ 2 : ℕ) : ℝ) < (N : ℝ) :=
        (le_max_left _ _).trans_lt (hB_lt_m.trans hm_lt_N)
      exact_mod_cast hreal
    have hbound_lt_N : 2 * (p : ℝ) ^ 2 * (Real.log p) ^ 3 < (N : ℝ) :=
      (le_max_right _ _).trans_lt (hB_lt_m.trans hm_lt_N)
    refine ⟨N, hp2_lt_N, hbound_lt_N, ?_⟩
    have hL_le : (nthLinearComplexity (fermatThresholdSeq p) N : ℝ) ≤ ((p ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast nthLinearComplexity_periodic_le (fermatThresholdSeq_periodic p) hp2_pos
    have hp2_le_cm : ((p ^ 2 : ℕ) : ℝ) ≤ (m : ℝ) * (c * Real.log 2) := by
      have h1 : ((p ^ 2 : ℕ) : ℝ) < (m₂ : ℝ) * (c * Real.log 2) :=
        (div_lt_iff₀ hc_log2).mp hm₂
      have h2 : (m₂ : ℝ) * (c * Real.log 2) ≤ (m : ℝ) * (c * Real.log 2) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hm_ge_m2) hc_log2.le
      exact h1.le.trans h2
    have hlogN : Real.log (N : ℝ) = (m : ℝ) * Real.log 2 := by
      dsimp [N]
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    rw [hlogN]
    linarith

end PeriodicityCollapse

/-! ### 4. $K$-Error Perturbation Factor and Small-`N` Fermat Prefix Counterexamples -/

section ErrorProfileCounterexamples

private def singlePulseSeq (n : ℕ) : Fin 2 :=
  if n = 3 then 1 else 0

private lemma nthLinearComplexity_eq_of_prefix_eq {S S' : ℕ → Fin 2} {N : ℕ}
    (h : ∀ n < N, S n = S' n) :
    nthLinearComplexity S N = nthLinearComplexity S' N := by
  rw [nthLinearComplexity_def, nthLinearComplexity_def]
  congr 1
  funext ⟨i, hi⟩
  simp only [prefixSeq_apply]
  exact h i hi

private lemma aperiodicCorrelation_singlePulseSeq_two_eq :
    aperiodicCorrelation singlePulseSeq 2 6 = 2 := by
  refine le_antisymm ?_ ?_
  · refine aperiodicCorrelation_le_of_forall fun U D hU hD hUD ↦ ?_
    rcases le_or_gt U 2 with hU2 | hU2
    · exact (corrSum_natAbs_le singlePulseSeq U D).trans hU2
    · set d₀ : ℕ := D 0
      set d₁ : ℕ := D 1
      have hd01 : d₀ < d₁ := hD (by decide : (0 : Fin 2) < 1)
      have hUd1 : U + d₁ ≤ 6 := hUD 1
      have hd1_lo : 1 ≤ d₁ := by omega
      have hd1_hi : d₁ ≤ 3 := by omega
      have hd0_hi : d₀ ≤ 2 := by omega
      have hU_lo : 3 ≤ U := by omega
      have hU_hi : U ≤ 5 := by omega
      have hcs : corrSum singlePulseSeq U D =
          ∑ n ∈ Finset.range U,
            (-1 : ℤ) ^ ((singlePulseSeq (n + d₀) : ℕ) + (singlePulseSeq (n + d₁) : ℕ)) := by
        rw [corrSum_def]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [Fin.sum_univ_two]
      rw [hcs]
      interval_cases d₁ <;> interval_cases d₀ <;> interval_cases U
      all_goals first | omega | decide
  · let D : Fin 2 → ℕ := ![0, 1]
    have hU : 2 ≤ 6 := by decide
    have hD : StrictMono D := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp [D] at hij ⊢
    have hUD : ∀ j : Fin 2, 2 + D j ≤ 6 := fun j ↦ by
      fin_cases j <;> decide
    have habs : (corrSum singlePulseSeq 2 D).natAbs = 2 := by
      rw [corrSum_def]
      decide
    exact (le_of_eq habs.symm).trans (le_aperiodicCorrelation hU hD hUD)

private lemma aperiodicCorrelation_zero_two_six :
    aperiodicCorrelation (0 : ℕ → Fin 2) 2 6 = 5 := by
  refine le_antisymm ?_ ?_
  · refine aperiodicCorrelation_le_of_forall fun U D _ hD hUD ↦ ?_
    have hd01 : D 0 < D 1 := hD (by decide : (0 : Fin 2) < 1)
    have hUd1 : U + D 1 ≤ 6 := hUD 1
    have hU5 : U ≤ 5 := by omega
    exact (corrSum_natAbs_le (0 : ℕ → Fin 2) U D).trans hU5
  · let D : Fin 2 → ℕ := ![0, 1]
    have hU : 5 ≤ 6 := by decide
    have hD : StrictMono D := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp [D] at hij ⊢
    have hUD : ∀ j : Fin 2, 5 + D j ≤ 6 := fun j ↦ by
      fin_cases j <;> decide
    have habs : (corrSum (0 : ℕ → Fin 2) 5 D).natAbs = 5 := by
      rw [corrSum_def]
      decide
    exact (le_of_eq habs.symm).trans (le_aperiodicCorrelation hU hD hUD)

/-- Order-`2` correlation perturbation counterexample at `N = 6` and `K = 1 = 6 / 6`: flipping the
single entry at index `3` between `S = fun n ↦ if n = 3 then 1 else 0` and `S' = 0` changes
`1 = 6 / 6` coordinate on `Finset.range 6`, yet increases `aperiodicCorrelation · 2 6` from `2` to
`5 > 2 + 6 / 3`. -/
theorem counterexample_cor8_perturbation_factor :
    ∃ S S' : ℕ → Fin 2,
      ((Finset.range 6).filter (fun n ↦ S' n ≠ S n)).card = 6 / 6 ∧
        aperiodicCorrelation S 2 6 = 2 ∧
        aperiodicCorrelation S' 2 6 = 5 ∧
        aperiodicCorrelation S 2 6 + 6 / 3 < aperiodicCorrelation S' 2 6 := by
  refine ⟨singlePulseSeq, (0 : ℕ → Fin 2), ?_, aperiodicCorrelation_singlePulseSeq_two_eq,
    aperiodicCorrelation_zero_two_six, ?_⟩
  · have hcard : ((Finset.range 6).filter
        (fun n ↦ (0 : Fin 2) ≠ singlePulseSeq n)).card = 6 / 6 := by
      decide
    exact hcard
  · rw [aperiodicCorrelation_singlePulseSeq_two_eq, aperiodicCorrelation_zero_two_six]
    decide

/-- Small-`N` counterexample for `fermatThresholdSeq 3` at `N = 2 < 3 ^ 2`: with `0 ≤ 2 / 6` entry
switches, the first two entries of `fermatThresholdSeq 3` vanish, so
`nthLinearComplexity (fermatThresholdSeq 3) 2 = 0 < Real.log 2`. -/
theorem counterexample_cor8_fermat_small_N :
    Nat.Prime 3 ∧ 2 < 3 ^ 2 ∧
      ((Finset.range 2).filter
        (fun n ↦ (0 : ℕ → Fin 2) n ≠ fermatThresholdSeq 3 n)).card ≤ 2 / 6 ∧
      nthLinearComplexity (fermatThresholdSeq 3) 2 = 0 ∧
      (nthLinearComplexity (fermatThresholdSeq 3) 2 : ℝ) < Real.log 2 := by
  have h01 := fermatThresholdSeq_zero_one (p := 3) (by decide)
  have hpref : ∀ n < 2, fermatThresholdSeq 3 n = (0 : ℕ → Fin 2) n := fun n hn ↦ by
    interval_cases n
    · exact h01.1
    · exact h01.2
  have hfilter : ((Finset.range 2).filter
      (fun n ↦ (0 : ℕ → Fin 2) n ≠ fermatThresholdSeq 3 n)) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro n hn
    rw [not_not, (hpref n (Finset.mem_range.mp hn))]
  have hL0 : nthLinearComplexity (fermatThresholdSeq 3) 2 = 0 := by
    rw [nthLinearComplexity_eq_of_prefix_eq hpref, nthLinearComplexity_zero]
  refine ⟨by decide, by decide, ?_, hL0, ?_⟩
  · rw [hfilter]
    decide
  · rw [hL0, Nat.cast_zero]
    exact Real.log_pos (by norm_num)

private lemma fermatThresholdSeq_thirteen_lt_six {n : ℕ} (hn : n < 6) :
    fermatThresholdSeq 13 n = singlePulseSeq n := by
  dsimp [singlePulseSeq]
  interval_cases n <;> (rw [fermatThresholdSeq_def, fermatQuotient_def]; decide)

/-- Nonzero switch-budget counterexample for `fermatThresholdSeq 13` at `N = 6 < 13 ^ 2`: on
`0..5`, `fermatThresholdSeq 13` equals `1` solely at `n = 3`, so switching `1 = 6 / 6` entry yields
a sequence with all-zero length-`6` prefix and `6`th linear complexity `0 < Real.log 6`. -/
theorem counterexample_cor8_fermat_thirteen_six :
    Nat.Prime 13 ∧ 6 < 13 ^ 2 ∧
      ((Finset.range 6).filter
        (fun n ↦ (0 : ℕ → Fin 2) n ≠ fermatThresholdSeq 13 n)).card = 6 / 6 ∧
      nthLinearComplexity (0 : ℕ → Fin 2) 6 = 0 ∧
      (nthLinearComplexity (0 : ℕ → Fin 2) 6 : ℝ) < Real.log 6 ∧
      ∃ S' : ℕ → Fin 2,
        (∀ n : ℕ, n ≠ 3 → S' n = fermatThresholdSeq 13 n) ∧
          ((Finset.range 6).filter
            (fun n ↦ S' n ≠ fermatThresholdSeq 13 n)).card = 6 / 6 ∧
          nthLinearComplexity S' 6 = 0 ∧
          (nthLinearComplexity S' 6 : ℝ) < Real.log 6 := by
  have hfilter0 : ((Finset.range 6).filter
      (fun n ↦ (0 : ℕ → Fin 2) n ≠ fermatThresholdSeq 13 n)) =
      (Finset.range 6).filter (fun n ↦ (0 : Fin 2) ≠ singlePulseSeq n) := by
    refine Finset.filter_congr fun n hn ↦ ?_
    rw [fermatThresholdSeq_thirteen_lt_six (Finset.mem_range.mp hn)]
    rfl
  have hcard0 : ((Finset.range 6).filter
      (fun n ↦ (0 : ℕ → Fin 2) n ≠ fermatThresholdSeq 13 n)).card = 6 / 6 := by
    rw [hfilter0]
    decide
  have hlog6_pos : 0 < Real.log 6 := Real.log_pos (by norm_num)
  let S' : ℕ → Fin 2 := fun n ↦ if n = 3 then 0 else fermatThresholdSeq 13 n
  have hS'_pref : ∀ n < 6, S' n = (0 : ℕ → Fin 2) n := fun n hn ↦ by
    dsimp [S']
    rw [fermatThresholdSeq_thirteen_lt_six hn]
    dsimp [singlePulseSeq]
    split_ifs <;> rfl
  have hfilterS' : ((Finset.range 6).filter
      (fun n ↦ S' n ≠ fermatThresholdSeq 13 n)) =
      (Finset.range 6).filter (fun n ↦ (0 : ℕ → Fin 2) n ≠ fermatThresholdSeq 13 n) := by
    refine Finset.filter_congr fun n hn ↦ ?_
    rw [hS'_pref n (Finset.mem_range.mp hn)]
  have hLS' : nthLinearComplexity S' 6 = 0 := by
    rw [nthLinearComplexity_eq_of_prefix_eq hS'_pref, nthLinearComplexity_zero]
  refine ⟨by decide, by decide, hcard0, nthLinearComplexity_zero 6, ?_, S', ?_, ?_, hLS', ?_⟩
  · rw [nthLinearComplexity_zero, Nat.cast_zero]
    exact hlog6_pos
  · intro n hn
    dsimp [S']
    exact ite_eq_right_iff.mpr fun h ↦ (hn h).elim
  · rw [hfilterS']
    exact hcard0
  · rw [hLS', Nat.cast_zero]
    exact hlog6_pos

end ErrorProfileCounterexamples

/-! ### 5. Hall's Sextic Periodicity Collapse and Corollary 9 Counterexamples -/

section HallCounterexamples

/-- Periodicity collapse of `hallSexticSeq T g` when `N` is not bounded above by the period `T`:
for every prime `T` (in particular primes `T ≡ 1 [MOD 6]` with primitive root `g`) and every
`g : ℕ`, `HasAperiodicHalfPeak (hallSexticSeq T g) 2 (2 * T)` holds, and for every `ε : ℝ` and
positive constant `c > 0` there exists `N : ℕ` with `T < N` and
`2 * (T : ℝ) ^ (1 / 2 + ε : ℝ) * (Real.log T) ^ 2 < N` such that
`(nthLinearComplexity (hallSexticSeq T g) N : ℝ) ≤ c * (Real.log N) ^ 2`. -/
theorem counterexample_hall_unbounded_N (T g : ℕ) [Fact T.Prime] :
    HasAperiodicHalfPeak (hallSexticSeq T g) 2 (2 * T) ∧
      ∀ (ε c : ℝ), 0 < c →
        ∃ N : ℕ, T < N ∧ 2 * (T : ℝ) ^ (1 / 2 + ε : ℝ) * (Real.log T) ^ 2 < N ∧
          (nthLinearComplexity (hallSexticSeq T g) N : ℝ) ≤ c * (Real.log N) ^ 2 := by
  have hT_prime : T.Prime := Fact.out
  have hT_pos : 0 < T := hT_prime.pos
  constructor
  · rw [hasAperiodicHalfPeak_iff_nat]
    let D : Fin 2 → ℕ := ![0, T]
    have hU : T ≤ 2 * T := by omega
    have hD : StrictMono D := fun i j hij ↦ by
      fin_cases i <;> fin_cases j
      · exact (lt_irrefl _ hij).elim
      · simpa [D] using hT_pos
      · exact (nomatch hij)
      · exact (lt_irrefl _ hij).elim
    have hUD : ∀ j : Fin 2, T + D j ≤ 2 * T := fun j ↦ by
      fin_cases j <;> simp [D] <;> omega
    have hcs : corrSum (hallSexticSeq T g) T D = (T : ℤ) := by
      rw [corrSum_def]
      have hterm : ∀ n ∈ Finset.range T,
          (-1 : ℤ) ^ (∑ j : Fin 2, (hallSexticSeq T g (n + D j) : ℕ)) = 1 := fun n _ ↦ by
        rw [Fin.sum_univ_two]
        simp only [D, Matrix.cons_val_zero, Matrix.cons_val_one, add_zero,
          hallSexticSeq_periodic T g n, ← two_mul, pow_mul]
        norm_num
      rw [Finset.sum_congr rfl hterm]
      simp
    have habs : (corrSum (hallSexticSeq T g) T D).natAbs = T := by
      rw [hcs]; rfl
    have hle := le_aperiodicCorrelation (S := hallSexticSeq T g) hU hD hUD
    rw [habs] at hle
    omega
  · intro ε c hc
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog2_gt : (2 / 3 : ℝ) < Real.log 2 := two_div_three_lt_log_two
    have hc_log2 : 0 < c * (Real.log 2) ^ 2 := by positivity
    let B : ℝ := max (T : ℝ) (2 * (T : ℝ) ^ (1 / 2 + ε : ℝ) * (Real.log T) ^ 2)
    obtain ⟨m₁, hm₁⟩ := exists_nat_gt B
    obtain ⟨m₂, hm₂⟩ := exists_nat_gt ((T : ℝ) / (c * (Real.log 2) ^ 2))
    let m : ℕ := max m₁ (max m₂ 2) + 1
    let N : ℕ := 2 ^ m
    have hm_gt_m1 : m₁ < m := by dsimp [m]; omega
    have hm_ge_m2 : m₂ ≤ m := by dsimp [m]; omega
    have hm_ge2 : 2 ≤ m := by dsimp [m]; omega
    have hm_lt_N_nat : m < N := Nat.lt_two_pow_self
    have hm_lt_N : (m : ℝ) < (N : ℝ) := by exact_mod_cast hm_lt_N_nat
    have hB_lt_m : B < (m : ℝ) := hm₁.trans (by exact_mod_cast hm_gt_m1)
    have hT_lt_N : T < N := by
      have hreal : (T : ℝ) < (N : ℝ) := (le_max_left _ _).trans_lt (hB_lt_m.trans hm_lt_N)
      exact_mod_cast hreal
    have hbound_lt_N : 2 * (T : ℝ) ^ (1 / 2 + ε : ℝ) * (Real.log T) ^ 2 < (N : ℝ) :=
      (le_max_right _ _).trans_lt (hB_lt_m.trans hm_lt_N)
    refine ⟨N, hT_lt_N, hbound_lt_N, ?_⟩
    have hL_le : (nthLinearComplexity (hallSexticSeq T g) N : ℝ) ≤ (T : ℝ) := by
      exact_mod_cast nthLinearComplexity_periodic_le (hallSexticSeq_periodic T g) hT_pos
    have hT_le_cm : (T : ℝ) ≤ (m : ℝ) * (c * (Real.log 2) ^ 2) := by
      have h1 : (T : ℝ) < (m₂ : ℝ) * (c * (Real.log 2) ^ 2) := (div_lt_iff₀ hc_log2).mp hm₂
      have h2 : (m₂ : ℝ) * (c * (Real.log 2) ^ 2) ≤ (m : ℝ) * (c * (Real.log 2) ^ 2) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hm_ge_m2) hc_log2.le
      exact h1.le.trans h2
    have hlogN : Real.log (N : ℝ) = (m : ℝ) * Real.log 2 := by
      dsimp [N]
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    have hm_real : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
    have hm_sq : (m : ℝ) * (c * (Real.log 2) ^ 2) ≤ c * ((m : ℝ) * Real.log 2) ^ 2 := by
      have : c * ((m : ℝ) * Real.log 2) ^ 2 - (m : ℝ) * (c * (Real.log 2) ^ 2) =
          c * (Real.log 2) ^ 2 * ((m : ℝ) * ((m : ℝ) - 1)) := by ring
      nlinarith [mul_nonneg hc_log2.le (mul_nonneg (by positivity) (sub_nonneg.mpr hm_real))]
    rw [hlogN]
    linarith

private lemma one_lt_log_three : (1 : ℝ) < Real.log 3 := by
  have hlt := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 5 / 6) (by norm_num)
  rw [Real.log_div (by norm_num) (by norm_num)] at hlt
  have hpow : Real.log (((6 : ℝ) / 5) ^ 6) < Real.log 3 :=
    Real.log_lt_log (by positivity) (by norm_num)
  rw [Real.log_pow, Real.log_div (by norm_num) (by norm_num)] at hpow
  norm_num at hlt hpow
  linarith

private lemma two_lt_log_six_sq : (2 : ℝ) < (Real.log 6) ^ 2 := by
  have hlog6 : Real.log 6 = Real.log 2 + Real.log 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul two_ne_zero (by norm_num)]
  have h53 : (5 / 3 : ℝ) < Real.log 6 := by linarith [two_div_three_lt_log_two, one_lt_log_three]
  nlinarith

private lemma orderOf_eq_of_dvd_prime_div {G : Type*} [Monoid G] (x : G) (n : ℕ) (hn : 0 < n)
    (hx : x ^ n = 1) (hprop : ∀ p : ℕ, p.Prime → p ∣ n → x ^ (n / p) ≠ 1) :
    orderOf x = n := by
  refine Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one hx) ?_
  by_contra hndvd
  have hdvd : orderOf x ∣ n := orderOf_dvd_of_pow_eq_one hx
  have hlt : orderOf x < n := lt_of_le_of_ne (Nat.le_of_dvd hn hdvd) fun heq ↦ hndvd (heq ▸ dvd_rfl)
  obtain ⟨q, hq_eq⟩ := hdvd
  have hpos : 0 < orderOf x := orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, hx⟩)
  have hq1 : 1 < q := by nlinarith
  obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd (by omega : q ≠ 1)
  have hp_n : p ∣ n := dvd_trans hp_dvd ⟨orderOf x, by linarith⟩
  have hord_dvd : orderOf x ∣ n / p := by
    rcases hp_dvd with ⟨r, rfl⟩
    refine ⟨r, ?_⟩
    rw [hq_eq, show orderOf x * (p * r) = p * (orderOf x * r) by ring,
      Nat.mul_div_right _ hp_prime.pos]
  exact hprop p hp_prime hp_n (orderOf_dvd_iff_pow_eq_one.mp hord_dvd)

private lemma orderOf_ten_zmod_nineteen : orderOf (10 : ZMod 19) = 18 := by
  refine orderOf_eq_of_dvd_prime_div (10 : ZMod 19) 18 (by decide) (by decide) fun p hp hpd ↦ ?_
  have hpd' : p ∣ 2 * 3 ^ 2 := hpd
  have hp23 : p = 2 ∨ p = 3 := by
    rcases hp.dvd_mul.mp hpd' with h2 | h9
    · exact Or.inl (((by decide : Nat.Prime 2).dvd_iff_eq hp.ne_one).mp h2).symm
    · have h3 : p ∣ 3 := hp.dvd_of_dvd_pow h9
      exact Or.inr (((by decide : Nat.Prime 3).dvd_iff_eq hp.ne_one).mp h3).symm
  rcases hp23 with rfl | rfl <;> decide

private lemma orderOf_seven_zmod_sixtyseven : orderOf (7 : ZMod 67) = 66 := by
  refine orderOf_eq_of_dvd_prime_div (7 : ZMod 67) 66 (by decide) (by decide) fun p hp hpd ↦ ?_
  have hpd' : p ∣ 2 * (3 * 11) := hpd
  have hp2311 : p = 2 ∨ p = 3 ∨ p = 11 := by
    rcases hp.dvd_mul.mp hpd' with h2 | h33
    · exact Or.inl (((by decide : Nat.Prime 2).dvd_iff_eq hp.ne_one).mp h2).symm
    · rcases hp.dvd_mul.mp h33 with h3 | h11
      · exact Or.inr (Or.inl (((by decide : Nat.Prime 3).dvd_iff_eq hp.ne_one).mp h3).symm)
      · exact Or.inr (Or.inr (((by decide : Nat.Prime 11).dvd_iff_eq hp.ne_one).mp h11).symm)
  rcases hp2311 with rfl | rfl | rfl <;> decide

private lemma hallSexticSeq_eq_ite_image_range {T g : ℕ} (hT6 : T % 6 = 1)
    (hg : orderOf (g : ZMod T) = T - 1) (n : ℕ) :
    hallSexticSeq T g n =
      if (n : ZMod T) ∈
          (Finset.range ((T - 1) / 6)).image (fun i ↦ (g : ZMod T) ^ (6 * i + 0)) ∪
          (Finset.range ((T - 1) / 6)).image (fun i ↦ (g : ZMod T) ^ (6 * i + 1)) ∪
          (Finset.range ((T - 1) / 6)).image (fun i ↦ (g : ZMod T) ^ (6 * i + 3))
      then 1 else 0 := by
  rw [hallSexticSeq_apply, hallSupport_def,
    hallCyclotomicCoset_eq_image_range hT6 hg 0,
    hallCyclotomicCoset_eq_image_range hT6 hg 1,
    hallCyclotomicCoset_eq_image_range hT6 hg 3]

/-- Small-`N` switch-budget counterexample for `hallSexticSeq 7 3` at `N = 6 < 7`: flipping the
single entry at `n = 5` (`1 = 6 / 6` switches) produces the alternating sequence
`[0, 1, 0, 1, 0, 1]` on `Finset.range 6`, giving `nthLinearComplexity S' 6 ≤ 2 < (Real.log 6) ^ 2`.
-/
theorem counterexample_cor9_hall_seven_six :
    Nat.Prime 7 ∧ 7 % 6 = 1 ∧ orderOf (3 : ZMod 7) = 6 ∧ 6 < 7 ∧
      ∃ S' : ℕ → Fin 2,
        (∀ n : ℕ, n ≠ 5 → S' n = hallSexticSeq 7 3 n) ∧
          ((Finset.range 6).filter (fun n ↦ S' n ≠ hallSexticSeq 7 3 n)).card = 6 / 6 ∧
          nthLinearComplexity S' 6 ≤ 2 ∧
          (nthLinearComplexity S' 6 : ℝ) < (Real.log 6) ^ 2 := by
  have hw := hallSexticSeq_seven_three_witness
  have hord : orderOf (3 : ZMod 7) = 6 := hw.2.2.1
  have hpref_H : ∀ n < 6, hallSexticSeq 7 3 n = if n = 5 then 0 else altSeq n := by
    intro n hn
    rw [hallSexticSeq_eq_ite_image_range (by decide) hord n]
    interval_cases n <;> decide
  let S' : ℕ → Fin 2 := fun n ↦ if n = 5 then 1 else hallSexticSeq 7 3 n
  have hS'_pref : ∀ n < 6, S' n = altSeq n := fun n hn ↦ by
    dsimp [S']
    rw [hpref_H n hn]
    interval_cases n <;> decide
  have hfilt : (Finset.range 6).filter (fun n ↦ S' n ≠ hallSexticSeq 7 3 n) = {5} := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨hn6, hne⟩
      by_contra h5
      exact hne (by dsimp [S']; rw [ite_eq_right h5])
    · rintro rfl
      refine ⟨by decide, ?_⟩
      rw [hpref_H 5 (by decide)]
      dsimp [S']
      decide
  have hcard : ((Finset.range 6).filter (fun n ↦ S' n ≠ hallSexticSeq 7 3 n)).card = 6 / 6 := by
    rw [hfilt]
    decide
  have hL_le : nthLinearComplexity S' 6 ≤ 2 := by
    rw [nthLinearComplexity_eq_of_prefix_eq hS'_pref]
    exact nthLinearComplexity_alt_le 6
  have hL_real : (nthLinearComplexity S' 6 : ℝ) < (Real.log 6) ^ 2 :=
    (by exact_mod_cast hL_le : (nthLinearComplexity S' 6 : ℝ) ≤ 2).trans_lt two_lt_log_six_sq
  exact ⟨hw.1, hw.2.1, hord, by decide, S', fun n hn ↦ by dsimp [S']; rw [ite_eq_right hn], hcard,
    hL_le, hL_real⟩

/-- Nonzero switch-budget counterexample for `hallSexticSeq 19 10` at `N = 6 < 19`: on `0..5`,
`hallSexticSeq 19 10` equals `[0, 1, 0, 0, 0, 0]`, so flipping the single entry at `n = 1`
(`1 = 6 / 6` switches) produces the all-zero length-`6` prefix with `nthLinearComplexity S' 6 = 0`.
-/
theorem counterexample_cor9_hall_nineteen_six :
    Nat.Prime 19 ∧ 19 % 6 = 1 ∧ orderOf (10 : ZMod 19) = 18 ∧ 6 < 19 ∧
      ∃ S' : ℕ → Fin 2,
        (∀ n : ℕ, n ≠ 1 → S' n = hallSexticSeq 19 10 n) ∧
          ((Finset.range 6).filter (fun n ↦ S' n ≠ hallSexticSeq 19 10 n)).card = 6 / 6 ∧
          nthLinearComplexity S' 6 = 0 ∧
          (nthLinearComplexity S' 6 : ℝ) < (Real.log 6) ^ 2 := by
  have hord : orderOf (10 : ZMod 19) = 18 := orderOf_ten_zmod_nineteen
  have hpref_H : ∀ n < 6, hallSexticSeq 19 10 n = if n = 1 then 1 else 0 := by
    intro n hn
    rw [hallSexticSeq_eq_ite_image_range (by decide) hord n]
    interval_cases n <;> decide
  let S' : ℕ → Fin 2 := fun n ↦ if n = 1 then 0 else hallSexticSeq 19 10 n
  have hS'_pref : ∀ n < 6, S' n = (0 : ℕ → Fin 2) n := fun n hn ↦ by
    dsimp [S']
    rw [hpref_H n hn]
    interval_cases n <;> decide
  have hfilt : (Finset.range 6).filter (fun n ↦ S' n ≠ hallSexticSeq 19 10 n) = {1} := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨hn6, hne⟩
      by_contra h1
      exact hne (by dsimp [S']; rw [ite_eq_right h1])
    · rintro rfl
      refine ⟨by decide, ?_⟩
      rw [hpref_H 1 (by decide)]
      dsimp [S']
      decide
  have hcard : ((Finset.range 6).filter (fun n ↦ S' n ≠ hallSexticSeq 19 10 n)).card = 6 / 6 := by
    rw [hfilt]
    decide
  have hL0 : nthLinearComplexity S' 6 = 0 := by
    rw [nthLinearComplexity_eq_of_prefix_eq hS'_pref, nthLinearComplexity_zero]
  have hL_real : (nthLinearComplexity S' 6 : ℝ) < (Real.log 6) ^ 2 := by
    rw [hL0, Nat.cast_zero]
    exact lt_trans (by norm_num) two_lt_log_six_sq
  exact ⟨by decide, by decide, hord, by decide, S', fun n hn ↦ by dsimp [S']; rw [ite_eq_right hn],
    hcard, hL0, hL_real⟩

/-- Zero-switch counterexample for `hallSexticSeq 67 7` at `N = 6 < 67`: on `0..5`,
`hallSexticSeq 67 7` already equals `[0, 1, 0, 1, 0, 1]`, so with `0 ≤ 6 / 6` switches it satisfies
`nthLinearComplexity (hallSexticSeq 67 7) 6 ≤ 2 < (Real.log 6) ^ 2`. -/
theorem counterexample_cor9_hall_sixtyseven_six :
    Nat.Prime 67 ∧ 67 % 6 = 1 ∧ orderOf (7 : ZMod 67) = 66 ∧ 6 < 67 ∧
      ((Finset.range 6).filter
        (fun n ↦ hallSexticSeq 67 7 n ≠ hallSexticSeq 67 7 n)).card ≤ 6 / 6 ∧
      nthLinearComplexity (hallSexticSeq 67 7) 6 ≤ 2 ∧
      (nthLinearComplexity (hallSexticSeq 67 7) 6 : ℝ) < (Real.log 6) ^ 2 := by
  have hord : orderOf (7 : ZMod 67) = 66 := orderOf_seven_zmod_sixtyseven
  have hpref_H : ∀ n < 6, hallSexticSeq 67 7 n = altSeq n := by
    intro n hn
    rw [hallSexticSeq_eq_ite_image_range (by decide) hord n]
    interval_cases n <;> decide
  have hL_le : nthLinearComplexity (hallSexticSeq 67 7) 6 ≤ 2 := by
    rw [nthLinearComplexity_eq_of_prefix_eq hpref_H]
    exact nthLinearComplexity_alt_le 6
  have hL_real : (nthLinearComplexity (hallSexticSeq 67 7) 6 : ℝ) < (Real.log 6) ^ 2 :=
    (by exact_mod_cast hL_le : (nthLinearComplexity (hallSexticSeq 67 7) 6 : ℝ) ≤ 2).trans_lt
      two_lt_log_six_sq
  exact ⟨by decide, by decide, hord, by decide, by simp, hL_le, hL_real⟩

end HallCounterexamples

/-! ### 6. Table 1 Binomial Threshold Checks and Repairs (Rows 2--7) -/

section Table1Checks

private lemma choose_le_choose_mul_pow (T r i : ℕ) (hir : i ≤ r) :
    T.choose i ≤ r.choose i * T ^ i := by
  have hdesc : i.factorial * T.choose i ≤ T ^ i := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow T i
  have hpos : 1 ≤ i.factorial * r.choose i :=
    Nat.mul_pos (Nat.factorial_pos i) (Nat.choose_pos hir)
  have hmul : i.factorial * T.choose i ≤ i.factorial * (r.choose i * T ^ i) := by
    calc
      i.factorial * T.choose i ≤ T ^ i * 1 := by simpa using hdesc
      _ ≤ T ^ i * (i.factorial * r.choose i) := Nat.mul_le_mul_left _ hpos
      _ = i.factorial * (r.choose i * T ^ i) := by ring
  exact Nat.le_of_mul_le_mul_left hmul (Nat.factorial_pos i)

private lemma sum_range_choose_le_succ_pow (T r : ℕ) :
    ∑ i ∈ Finset.range (r + 1), T.choose i ≤ (T + 1) ^ r := by
  rw [add_pow]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hir : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hle := choose_le_choose_mul_pow T r i hir
  simpa [one_pow, mul_one, mul_comm] using hle

private lemma choose_four_ge_cube_of_sixtyFour {x : ℕ} (hx : 64 ≤ x) :
    x ^ 3 ≤ (x - 1).choose 4 := by
  have hlin : 15 * x ≤ 16 * (x - 4) := by omega
  have hpow4 : 15 ^ 4 * x ^ 4 ≤ 16 ^ 4 * (x - 4) ^ 4 := by
    simpa [mul_pow] using Nat.pow_le_pow_left hlin 4
  have hnum : 24 * 16 ^ 4 ≤ 15 ^ 4 * 64 := by decide
  have h24 : 16 ^ 4 * (24 * x ^ 3) ≤ 16 ^ 4 * (x - 4) ^ 4 := by
    have hm : 24 * 16 ^ 4 ≤ 15 ^ 4 * x := hnum.trans (Nat.mul_le_mul_left _ hx)
    calc
      16 ^ 4 * (24 * x ^ 3) = (24 * 16 ^ 4) * x ^ 3 := by ring
      _ ≤ (15 ^ 4 * x) * x ^ 3 := Nat.mul_le_mul_right (x ^ 3) hm
      _ = 15 ^ 4 * x ^ 4 := by ring
      _ ≤ 16 ^ 4 * (x - 4) ^ 4 := hpow4
  have hdesc_lo : 24 * x ^ 3 ≤ (x - 4) ^ 4 :=
    Nat.le_of_mul_le_mul_left h24 (by decide)
  have hdesc_ge : (x - 4) ^ 4 ≤ (x - 1).descFactorial 4 := by
    have hs : (x - 1).descFactorial 4 =
        (x - 1 - 3) * ((x - 1 - 2) * ((x - 1 - 1) * (x - 1))) := by
      simp [Nat.descFactorial_succ, Nat.descFactorial_zero]
    rw [hs, show (x - 4) ^ 4 = (x - 4) * ((x - 4) * ((x - 4) * (x - 4))) by ring]
    exact Nat.mul_le_mul (by omega)
      (Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega)))
  have hfact : 24 * (x - 1).choose 4 = (x - 1).descFactorial 4 := by
    simpa [show (4 : ℕ).factorial = 24 by decide] using
      (Nat.descFactorial_eq_factorial_mul_choose (x - 1) 4).symm
  omega

/-- Table 1 (Small Kasami row): for `ℓ = 2` (the smallest even `ℓ` with period `T = 2 ^ ℓ - 1 ≥ 2`),
complexity `L = 3 * ℓ / 2 = 3`, and bound `t = 5`, the Hamming-ball sum is `7 < 8 = 2 ^ 3`. -/
theorem counterexample_table1_small_kasami :
    ∑ i ∈ Finset.range ((5 - 1) / 2 + 1), (2 ^ 2 - 1).choose i < 2 ^ (3 * 2 / 2) := by
  decide

/-- Table 1 (Small Kasami row repaired): for every `ℓ ≥ 4` (in particular even `ℓ = 2 * m` with
`m ≥ 2`), `2 ^ (3 * ℓ / 2) ≤ ∑_{i=0}^2 choose(2^ℓ - 1, i)`. -/
theorem table1_small_kasami_repaired (ℓ : ℕ) (hℓ : 4 ≤ ℓ) :
    2 ^ (3 * ℓ / 2) ≤ ∑ i ∈ Finset.range ((5 - 1) / 2 + 1), (2 ^ ℓ - 1).choose i := by
  have hx16 : 16 ≤ 2 ^ ℓ := by
    calc
      16 = 2 ^ 4 := by decide
      _ ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by decide) hℓ
  set y : ℕ := 2 ^ ℓ - 2
  have hy : 14 ≤ y := by omega
  have hxy : 2 ^ ℓ = y + 2 := by omega
  have hsum_eq : ∑ i ∈ Finset.range ((5 - 1) / 2 + 1), (2 ^ ℓ - 1).choose i =
      1 + (y + 1) + (y + 1).choose 2 := by
    rw [show (5 - 1) / 2 + 1 = 3 by decide, hxy]
    simp [Finset.sum_range_succ]
  have hc2 : 2 * (y + 1).choose 2 = y * (y + 1) := by
    have hs := Nat.descFactorial_eq_factorial_mul_choose (y + 1) 2
    simp only [Nat.factorial_two, Nat.descFactorial_succ, Nat.descFactorial_zero,
      Nat.add_sub_cancel, Nat.sub_zero, mul_one] at hs
    linarith
  have hexp : 3 * ℓ / 2 + 2 ≤ 2 * ℓ := by omega
  have hpow : 4 * 2 ^ (3 * ℓ / 2) ≤ (y + 2) ^ 2 := by
    calc
      4 * 2 ^ (3 * ℓ / 2) = 2 ^ (3 * ℓ / 2 + 2) := by rw [pow_add]; ring
      _ ≤ 2 ^ (2 * ℓ) := Nat.pow_le_pow_right (by decide : 0 < 2) hexp
      _ = (2 ^ ℓ) ^ 2 := by rw [mul_comm 2 ℓ, pow_mul]
      _ = (y + 2) ^ 2 := by rw [hxy]
  have hpoly : (y + 2) ^ 2 ≤ 4 * (1 + (y + 1) + (y + 1).choose 2) := by nlinarith
  rw [hsum_eq]
  exact Nat.le_of_mul_le_mul_left (hpow.trans hpoly) (by decide)

/-- Table 1 (Gold codes row): for `ℓ ∈ {1, 2}`, with period `T = 2 ^ ℓ - 1`, complexity
`L = 2 * ℓ`, and bound `t = 7`, the Hamming-ball sum is strictly less than `2 ^ (2 * ℓ)`. -/
theorem counterexample_table1_gold (ℓ : ℕ) (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ 2) :
    ∑ i ∈ Finset.range ((7 - 1) / 2 + 1), (2 ^ ℓ - 1).choose i < 2 ^ (2 * ℓ) := by
  interval_cases ℓ <;> decide

/-- Table 1 (Gold codes row repaired): for every `ℓ ≥ 3`,
`2 ^ (2 * ℓ) ≤ ∑_{i=0}^3 choose(2^ℓ - 1, i)` (with equality at `ℓ = 3`). -/
theorem table1_gold_repaired (ℓ : ℕ) (hℓ : 3 ≤ ℓ) :
    2 ^ (2 * ℓ) ≤ ∑ i ∈ Finset.range ((7 - 1) / 2 + 1), (2 ^ ℓ - 1).choose i := by
  have hx8 : 8 ≤ 2 ^ ℓ := by
    calc
      8 = 2 ^ 3 := by decide
      _ ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by decide) hℓ
  set z : ℕ := 2 ^ ℓ - 8
  have hxz : 2 ^ ℓ = z + 8 := by omega
  have hsum_eq : ∑ i ∈ Finset.range ((7 - 1) / 2 + 1), (2 ^ ℓ - 1).choose i =
      1 + (z + 7) + (z + 7).choose 2 + (z + 7).choose 3 := by
    rw [show (7 - 1) / 2 + 1 = 4 by decide, hxz]
    simp [Finset.sum_range_succ]
  have hc2 : 2 * (z + 7).choose 2 = (z + 6) * (z + 7) := by
    have hs := Nat.descFactorial_eq_factorial_mul_choose (z + 7) 2
    simp only [Nat.factorial_two, Nat.descFactorial_succ, Nat.descFactorial_zero,
      Nat.sub_zero, mul_one, show z + 7 - 1 = z + 6 by omega] at hs
    linarith
  have hc3 : 6 * (z + 7).choose 3 = (z + 5) * (z + 6) * (z + 7) := by
    have hs := Nat.descFactorial_eq_factorial_mul_choose (z + 7) 3
    simp only [show (3 : ℕ).factorial = 6 by decide, Nat.descFactorial_succ,
      Nat.descFactorial_zero, Nat.sub_zero, mul_one,
      show z + 7 - 1 = z + 6 by omega, show z + 7 - 2 = z + 5 by omega] at hs
    nlinarith
  have hpow : 6 * 2 ^ (2 * ℓ) = 6 * (z + 8) ^ 2 := by
    rw [show 2 ^ (2 * ℓ) = (2 ^ ℓ) ^ 2 by rw [mul_comm 2 ℓ, pow_mul], hxz]
  have hpoly : 6 * (z + 8) ^ 2 ≤
      6 * (1 + (z + 7) + (z + 7).choose 2 + (z + 7).choose 3) := by nlinarith
  rw [hsum_eq]
  exact Nat.le_of_mul_le_mul_left (hpow.trans_le hpoly) (by decide)

private lemma thirtyOne_choose_three_add_four_ge :
    2 ^ 15 ≤ (31 : ℕ).choose 3 + (31 : ℕ).choose 4 := by
  have h3 : 6 * (31 : ℕ).choose 3 = (31 : ℕ).descFactorial 3 := by
    simpa [show (3 : ℕ).factorial = 6 by decide] using
      (Nat.descFactorial_eq_factorial_mul_choose 31 3).symm
  have h4 : 24 * (31 : ℕ).choose 4 = (31 : ℕ).descFactorial 4 := by
    simpa [show (4 : ℕ).factorial = 24 by decide] using
      (Nat.descFactorial_eq_factorial_mul_choose 31 4).symm
  have hd3 : (31 : ℕ).descFactorial 3 = 26970 := by decide
  have hd4 : (31 : ℕ).descFactorial 4 = 755160 := by decide
  omega

/-- Table 1 (Large Kasami row): for `1 ≤ ℓ ≤ 3`, with period `T = 2 ^ ℓ - 1`, complexity
`L = 5 * ℓ / 2`, and bound `t = 9`, the Hamming-ball sum is strictly less than `2 ^ L`. -/
theorem counterexample_table1_large_kasami (ℓ : ℕ) (h1 : 1 ≤ ℓ) (h3 : ℓ ≤ 3) :
    ∑ i ∈ Finset.range ((9 - 1) / 2 + 1), (2 ^ ℓ - 1).choose i < 2 ^ (5 * ℓ / 2) := by
  interval_cases ℓ <;> decide

/-- Table 1 (Large Kasami row repaired): for every `ℓ ≥ 4` (in particular even `ℓ = 2 * m` with
`m ≥ 2`), `2 ^ (5 * ℓ / 2) ≤ ∑_{i=0}^4 choose(2^ℓ - 1, i)`. -/
theorem table1_large_kasami_repaired (ℓ : ℕ) (hℓ : 4 ≤ ℓ) :
    2 ^ (5 * ℓ / 2) ≤ ∑ i ∈ Finset.range ((9 - 1) / 2 + 1), (2 ^ ℓ - 1).choose i := by
  rcases (show ℓ = 4 ∨ ℓ = 5 ∨ 6 ≤ ℓ by omega) with rfl | rfl | h6
  · have h4 : 24 * (15 : ℕ).choose 4 = (15 : ℕ).descFactorial 4 := by
      simpa [show (4 : ℕ).factorial = 24 by decide] using
        (Nat.descFactorial_eq_factorial_mul_choose 15 4).symm
    have hd4 : (15 : ℕ).descFactorial 4 = 32760 := by decide
    have hle : 2 ^ (5 * 4 / 2) ≤ (2 ^ 4 - 1).choose 4 := by
      rw [show (2 ^ 4 - 1 : ℕ) = 15 by decide, show 2 ^ (5 * 4 / 2) = 1024 by decide]; omega
    exact hle.trans
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (by decide : 4 ∈ Finset.range 5))
  · have hsum : (2 ^ 5 - 1 : ℕ).choose 3 + (2 ^ 5 - 1 : ℕ).choose 4 ≤
        ∑ i ∈ Finset.range ((9 - 1) / 2 + 1), (2 ^ 5 - 1).choose i := by
      rw [show (9 - 1) / 2 + 1 = 5 by decide, Finset.sum_range_succ, Finset.sum_range_succ]
      omega
    have h15 : 2 ^ (5 * 5 / 2) ≤ (2 ^ 5 - 1 : ℕ).choose 3 + (2 ^ 5 - 1 : ℕ).choose 4 := by
      have hge := thirtyOne_choose_three_add_four_ge
      rw [← show (2 ^ 5 - 1 : ℕ) = 31 by decide] at hge
      exact (Nat.pow_le_pow_right (by decide) (by decide : 5 * 5 / 2 ≤ 15)).trans hge
    exact h15.trans hsum
  · have hx64 : 64 ≤ 2 ^ ℓ := by
      calc
        64 = 2 ^ 6 := by decide
        _ ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by decide) h6
    have hexp : 5 * ℓ / 2 ≤ 3 * ℓ := by omega
    have hpow : 2 ^ (5 * ℓ / 2) ≤ (2 ^ ℓ) ^ 3 :=
      (Nat.pow_le_pow_right (by decide) hexp).trans_eq (by rw [← pow_mul, mul_comm])
    have hmem : 4 ∈ Finset.range ((9 - 1) / 2 + 1) := by decide
    exact hpow.trans ((choose_four_ge_cube_of_sixtyFour hx64).trans
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem))

/-- Table 1 (3-term trace row): for `1 ≤ ℓ ≤ 4`, with period `T = 2 ^ ℓ - 1`, complexity
`L = 3 * ℓ`, and bound `t = 9`, the Hamming-ball sum is strictly less than `2 ^ (3 * ℓ)`. -/
theorem counterexample_table1_three_term_trace (ℓ : ℕ) (h1 : 1 ≤ ℓ) (h4 : ℓ ≤ 4) :
    ∑ i ∈ Finset.range ((9 - 1) / 2 + 1), (2 ^ ℓ - 1).choose i < 2 ^ (3 * ℓ) := by
  interval_cases ℓ <;> decide

/-- Table 1 (3-term trace row repaired): for every `ℓ ≥ 5`,
`2 ^ (3 * ℓ) ≤ ∑_{i=0}^4 choose(2^ℓ - 1, i)`. -/
theorem table1_three_term_trace_repaired (ℓ : ℕ) (hℓ : 5 ≤ ℓ) :
    2 ^ (3 * ℓ) ≤ ∑ i ∈ Finset.range ((9 - 1) / 2 + 1), (2 ^ ℓ - 1).choose i := by
  rcases (show ℓ = 5 ∨ 6 ≤ ℓ by omega) with rfl | h6
  · have hsum : (2 ^ 5 - 1 : ℕ).choose 3 + (2 ^ 5 - 1 : ℕ).choose 4 ≤
        ∑ i ∈ Finset.range ((9 - 1) / 2 + 1), (2 ^ 5 - 1).choose i := by
      rw [show (9 - 1) / 2 + 1 = 5 by decide, Finset.sum_range_succ, Finset.sum_range_succ]
      omega
    have h15 : 2 ^ (3 * 5) ≤ (2 ^ 5 - 1 : ℕ).choose 3 + (2 ^ 5 - 1 : ℕ).choose 4 := by
      simpa [show (2 ^ 5 - 1 : ℕ) = 31 by decide] using thirtyOne_choose_three_add_four_ge
    exact h15.trans hsum
  · have hx64 : 64 ≤ 2 ^ ℓ := by
      calc
        64 = 2 ^ 6 := by decide
        _ ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by decide) h6
    have hpow : 2 ^ (3 * ℓ) = (2 ^ ℓ) ^ 3 := by rw [← pow_mul, mul_comm]
    have hmem : 4 ∈ Finset.range ((9 - 1) / 2 + 1) := by decide
    rw [hpow]
    exact (choose_four_ge_cube_of_sixtyFour hx64).trans
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem)

/-- Table 1 (5-term trace row): for every `ℓ ≥ 1`, with period `T = 2 ^ ℓ - 1`, complexity
`L = 5 * ℓ`, and bound `t = 11`, the Hamming-ball sum `∑_{i=0}^5 choose(2^ℓ - 1, i)` is strictly
less than `2 ^ (5 * ℓ)`, so Theorem 2 does not apply at `t = 11`. -/
theorem counterexample_table1_five_term_trace (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    ∑ i ∈ Finset.range ((11 - 1) / 2 + 1), (2 ^ ℓ - 1).choose i < 2 ^ (5 * ℓ) := by
  set T : ℕ := 2 ^ ℓ - 1
  have hT1 : 1 ≤ T := by
    have h2 : 2 ≤ 2 ^ ℓ := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hℓ
    omega
  have hT_succ : T + 1 = 2 ^ ℓ := by
    have h2 : 1 ≤ 2 ^ ℓ := Nat.one_le_two_pow
    omega
  rw [show (11 - 1) / 2 + 1 = 5 + 1 by decide]
  have hlt : ∑ i ∈ Finset.range (5 + 1), T.choose i <
      ∑ i ∈ Finset.range (5 + 1), (5 : ℕ).choose i * T ^ i := by
    refine Finset.sum_lt_sum (fun i hi ↦ choose_le_choose_mul_pow T 5 i
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
      ⟨1, Finset.mem_range.mpr (by decide), ?_⟩
    simp only [Nat.choose_one_right, pow_one, show (5 : ℕ).choose 1 = 5 by decide]
    omega
  have hpow : ∑ i ∈ Finset.range (5 + 1), (5 : ℕ).choose i * T ^ i = 2 ^ (5 * ℓ) := by
    rw [show 2 ^ (5 * ℓ) = (T + 1) ^ 5 by rw [hT_succ, ← pow_mul, mul_comm], add_pow]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [mul_comm]
  exact hlt.trans_eq hpow

/-- Table 1 (5-term trace row repaired): for every `ℓ ≥ 10`, increasing the order bound from `11`
to `13` (`r = 6`) satisfies `2 ^ (5 * ℓ) ≤ ∑_{i=0}^6 choose(2^ℓ - 1, i)`, restoring the
Theorem 2 hypothesis. -/
theorem table1_five_term_trace_repaired (ℓ : ℕ) (hℓ : 10 ≤ ℓ) :
    2 ^ (5 * ℓ) ≤ ∑ i ∈ Finset.range ((13 - 1) / 2 + 1), (2 ^ ℓ - 1).choose i := by
  set x : ℕ := 2 ^ ℓ
  have hx1024 : 1024 ≤ x := by
    calc
      1024 = 2 ^ 10 := by decide
      _ ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by decide) hℓ
  have hnum : 720 * 1024 ^ 5 ≤ 1018 ^ 6 := by decide
  have hlin : 1018 * x ≤ 1024 * (x - 6) := by omega
  have hpow6 : 1018 ^ 6 * x ^ 6 ≤ 1024 ^ 6 * (x - 6) ^ 6 := by
    have := Nat.pow_le_pow_left hlin 6
    simpa [mul_pow] using this
  have h720 : 1024 ^ 6 * (720 * x ^ 5) ≤ 1024 ^ 6 * (x - 6) ^ 6 := by
    have hm : 720 * 1024 ^ 5 * 1024 ≤ 1018 ^ 6 * x := Nat.mul_le_mul hnum hx1024
    calc
      1024 ^ 6 * (720 * x ^ 5) = (720 * 1024 ^ 5 * 1024) * x ^ 5 := by ring
      _ ≤ (1018 ^ 6 * x) * x ^ 5 := Nat.mul_le_mul_right (x ^ 5) hm
      _ = 1018 ^ 6 * x ^ 6 := by ring
      _ ≤ 1024 ^ 6 * (x - 6) ^ 6 := hpow6
  have hdesc_lo : 720 * x ^ 5 ≤ (x - 6) ^ 6 :=
    Nat.le_of_mul_le_mul_left h720 (by decide)
  have hdesc_ge : (x - 6) ^ 6 ≤ (x - 1).descFactorial 6 := by
    have hs : (x - 1).descFactorial 6 =
        (x - 1 - 5) *
          ((x - 1 - 4) * ((x - 1 - 3) * ((x - 1 - 2) * ((x - 1 - 1) * (x - 1))))) := by
      simp [Nat.descFactorial_succ, Nat.descFactorial_zero]
    rw [hs, show (x - 6) ^ 6 =
        (x - 6) * ((x - 6) * ((x - 6) * ((x - 6) * ((x - 6) * (x - 6))))) by ring]
    exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega)
      (Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega)))))
  have hfact : 720 * (x - 1).choose 6 = (x - 1).descFactorial 6 := by
    simpa [show (6 : ℕ).factorial = 720 by decide] using
      (Nat.descFactorial_eq_factorial_mul_choose (x - 1) 6).symm
  have hchoose : x ^ 5 ≤ (x - 1).choose 6 := by omega
  have h25 : 2 ^ (5 * ℓ) = x ^ 5 := by
    dsimp [x]
    rw [← pow_mul, mul_comm]
  have hmem : 6 ∈ Finset.range ((13 - 1) / 2 + 1) := by decide
  rw [h25]
  exact hchoose.trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem)

/-- Table 1 (Welch--Gong row): for `ℓ = 3 * m` (`m ≥ 1`), period `T = 2 ^ (3 * m) - 1`, linear
complexity `L = 2 ^ m + 1`, and `t = (2 ^ m + 1) / (3 * m)`, the Hamming-ball sum
`∑_{i=0}^{(t - 1) / 2} choose(T, i)` is strictly less than `2 ^ (2 ^ m + 1)`. -/
theorem counterexample_table1_welch_gong (m : ℕ) (hm : 1 ≤ m) :
    ∑ i ∈ Finset.range ((((2 ^ m + 1) / (3 * m)) - 1) / 2 + 1),
        (2 ^ (3 * m) - 1).choose i < 2 ^ (2 ^ m + 1) := by
  set q : ℕ := (2 ^ m + 1) / (3 * m)
  set r : ℕ := (q - 1) / 2
  have hsum : ∑ i ∈ Finset.range (r + 1), (2 ^ (3 * m) - 1).choose i ≤ (2 ^ (3 * m)) ^ r := by
    have hpow1 : 1 ≤ 2 ^ (3 * m) := Nat.one_le_two_pow
    have hsucc : (2 ^ (3 * m) - 1) + 1 = 2 ^ (3 * m) := by omega
    simpa only [hsucc] using sum_range_choose_le_succ_pow (2 ^ (3 * m) - 1) r
  have hdiv : 3 * m * q ≤ 2 ^ m + 1 := Nat.mul_div_le (2 ^ m + 1) (3 * m)
  have hexp : 3 * m * r < 2 ^ m + 1 := by
    have h2r : 2 * r ≤ q := (Nat.mul_div_le (q - 1) 2).trans (Nat.sub_le q 1)
    rcases Nat.eq_zero_or_pos r with hr0 | hrpos
    · rw [hr0, mul_zero]; positivity
    · have hmul : 3 * m * r < 3 * m * (2 * r) :=
        Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      have hle2 : 3 * m * (2 * r) ≤ 3 * m * q := Nat.mul_le_mul_left (3 * m) h2r
      exact hmul.trans_le (hle2.trans hdiv)
  have hpow_lt : (2 ^ (3 * m)) ^ r < 2 ^ (2 ^ m + 1) := by
    rw [← pow_mul]
    exact Nat.pow_lt_pow_right (by decide) hexp
  exact hsum.trans_lt hpow_lt

private lemma two_mul_le_two_pow (m : ℕ) (hm : 2 ≤ m) : 2 * m ≤ 2 ^ m := by
  induction m with
  | zero => omega
  | succ k ih =>
    rcases (show k = 1 ∨ 2 ≤ k by omega) with rfl | hk2
    · decide
    · have hk := ih hk2
      have h2k : 2 ≤ 2 ^ k := by
        simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ k)
      rw [pow_succ']
      omega

private lemma prod_range_add_one (r : ℕ) :
    ∏ j ∈ Finset.range r, (j + 1) = r.factorial := by
  induction r with
  | zero => simp
  | succ n ih => rw [Finset.prod_range_succ, ih, Nat.factorial_succ, mul_comm]

/-- Table 1 (Welch--Gong row, small `m` repair): for `m ∈ {1, 2, 3}` (`ℓ = 3 * m`), `t = 3`
already suffices for Theorem 2's binomial threshold. -/
theorem table1_welch_gong_small_m_repaired (m : ℕ) (h1 : 1 ≤ m) (h3 : m ≤ 3) :
    2 ^ (2 ^ m + 1) ≤ ∑ i ∈ Finset.range ((3 - 1) / 2 + 1), (2 ^ (3 * m) - 1).choose i := by
  have hsum : ∑ i ∈ Finset.range ((3 - 1) / 2 + 1), (2 ^ (3 * m) - 1).choose i = 2 ^ (3 * m) := by
    rw [show (3 - 1) / 2 + 1 = 2 by decide, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add, Nat.choose_zero_right, Nat.choose_one_right]
    have hpow1 : 1 ≤ 2 ^ (3 * m) := Nat.one_le_two_pow
    omega
  rw [hsum]
  refine Nat.pow_le_pow_right (by decide) ?_
  interval_cases m <;> decide

/-- Table 1 (Welch--Gong row repaired): for every `m ≥ 1` (`ℓ = 3 * m`), replacing the bound
`(2 ^ m + 1) / (3 * m)` (`L / ℓ`) by `t = 2 * ((2 ^ m + 2 * m) / (2 * m)) + 1` (scaling as
`3 * L / ℓ + O(1)`) restores `2 ^ (2 ^ m + 1) ≤ ∑_{i=0}^{(t - 1) / 2} choose(2^(3m) - 1, i)`. -/
theorem table1_welch_gong_repaired (m : ℕ) (hm : 1 ≤ m) :
    let t : ℕ := 2 * ((2 ^ m + 2 * m) / (2 * m)) + 1
    2 ^ (2 ^ m + 1) ≤ ∑ i ∈ Finset.range ((t - 1) / 2 + 1), (2 ^ (3 * m) - 1).choose i := by
  intro t
  have hr_eq : (t - 1) / 2 = (2 ^ m + 2 * m) / (2 * m) := by dsimp [t]; omega
  rw [hr_eq]
  rcases (show m = 1 ∨ 2 ≤ m by omega) with rfl | hm2
  · decide
  · set r : ℕ := (2 ^ m + 2 * m) / (2 * m)
    have h2m_pos : 0 < 2 * m := by omega
    have hmod : 2 * m * r + (2 ^ m + 2 * m) % (2 * m) = 2 ^ m + 2 * m :=
      Nat.div_add_mod (2 ^ m + 2 * m) (2 * m)
    have hmod_lt : (2 ^ m + 2 * m) % (2 * m) < 2 * m := Nat.mod_lt _ h2m_pos
    have hexp_ge : 2 ^ m + 1 ≤ 2 * m * r := by omega
    have hmr_le : 2 * m * r ≤ 2 ^ m + 2 * m := Nat.mul_div_le (2 ^ m + 2 * m) (2 * m)
    have h2m_le_pow : 2 * m ≤ 2 ^ m := two_mul_le_two_pow m hm2
    have h1_le_pow2 : 1 ≤ 2 ^ (2 * m) := Nat.one_le_two_pow
    have hprod_bound : (2 ^ m + 2 * m) * (2 ^ (2 * m) + 1) ≤ 2 * m * 2 ^ (3 * m) := by
      have h1 : 2 ^ m + 2 * m ≤ 2 * 2 ^ m := by omega
      have h2 : 2 ^ (2 * m) + 1 ≤ 2 * 2 ^ (2 * m) := by omega
      have h3 : 4 * 2 ^ (3 * m) ≤ 2 * m * 2 ^ (3 * m) :=
        Nat.mul_le_mul_right (2 ^ (3 * m)) (by omega : 4 ≤ 2 * m)
      have heq : (2 * 2 ^ m) * (2 * 2 ^ (2 * m)) = 4 * 2 ^ (3 * m) := by
        rw [show 3 * m = m + 2 * m by ring, pow_add]; ring
      exact ((Nat.mul_le_mul h1 h2).trans_eq heq).trans h3
    have hmul_bound : 2 * m * (r * (2 ^ (2 * m) + 1)) ≤ 2 * m * 2 ^ (3 * m) := by
      calc
        2 * m * (r * (2 ^ (2 * m) + 1)) = (2 * m * r) * (2 ^ (2 * m) + 1) := by ring
        _ ≤ (2 ^ m + 2 * m) * (2 ^ (2 * m) + 1) := Nat.mul_le_mul_right _ hmr_le
        _ ≤ 2 * m * 2 ^ (3 * m) := hprod_bound
    have hr_bound : r * 2 ^ (2 * m) + r ≤ 2 ^ (3 * m) := by
      have h := Nat.le_of_mul_le_mul_left hmul_bound h2m_pos
      linarith
    have hterm : ∀ j ∈ Finset.range r, (j + 1) * 2 ^ (2 * m) ≤ (2 ^ (3 * m) - 1) - j := by
      intro j hj
      have hjr : j + 1 ≤ r := Finset.mem_range.mp hj
      have hmul : (j + 1) * 2 ^ (2 * m) ≤ r * 2 ^ (2 * m) := Nat.mul_le_mul_right _ hjr
      omega
    have hprod_le : r.factorial * 2 ^ (2 * m * r) ≤ (2 ^ (3 * m) - 1).descFactorial r := by
      have hpr := Finset.prod_le_prod hterm
      have hlhs : ∏ j ∈ Finset.range r, (j + 1) * 2 ^ (2 * m) = r.factorial * 2 ^ (2 * m * r) := by
        rw [Finset.prod_mul_distrib (f := fun j ↦ j + 1) (g := fun _ ↦ 2 ^ (2 * m)),
          prod_range_add_one, Finset.prod_const, Finset.card_range, ← pow_mul]
      rw [hlhs, ← Nat.descFactorial_eq_prod_range] at hpr
      exact hpr
    rw [Nat.descFactorial_eq_factorial_mul_choose] at hprod_le
    have hchoose : 2 ^ (2 * m * r) ≤ (2 ^ (3 * m) - 1).choose r :=
      Nat.le_of_mul_le_mul_left hprod_le (Nat.factorial_pos r)
    have hpow_le : 2 ^ (2 ^ m + 1) ≤ 2 ^ (2 * m * r) := Nat.pow_le_pow_right (by decide) hexp_ge
    exact hpow_le.trans (hchoose.trans
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_self r))))

end Table1Checks

end Papers.arxiv_2107_11840
