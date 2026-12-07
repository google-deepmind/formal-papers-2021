module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasilii Novitskii, Alexander Gasnikov,
   "Improved Exploiting Higher Order Smoothness in Derivative-free Optimization and Continuous
   Bandit", arXiv:2101.03821v2, https://arxiv.org/abs/2101.03821. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_03821.ProbabilisticBounds

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Convergence Rate in the Strongly Convex Case (`Theorem 1` of `arXiv:2101.03821v2`)

Formalizes Step 4 of Section 3 and Theorem 1 of Vasilii Novitskii and
Alexander Gasnikov, *Improved Exploiting Higher Order Smoothness in Derivative-free Optimization
and Continuous Bandit* (`arXiv:2101.03821v2`, 2021).

## Main declarations

* **Schedules and constants (`Theorem 1`)**:
  `Papers.arxiv_2101_03821.theorem1Tau`,
  `Papers.arxiv_2101_03821.theorem1Alpha`,
  `Papers.arxiv_2101_03821.theorem1ConstA1`,
  `Papers.arxiv_2101_03821.theorem1ConstA2`.
* **Discrete potential and summation bounds**:
  `Papers.arxiv_2101_03821.telescoping_distance_sum_nonpos`,
  `Papers.arxiv_2101_03821.sum_inv_le_one_add_log`,
  `Papers.arxiv_2101_03821.sum_rpow_neg_one_add_inv_le`.
* **Main theorem (`Theorem 1`) and `σ = 0` schedule degeneracy**:
  `Papers.arxiv_2101_03821.theorem_1`,
  `Papers.arxiv_2101_03821.theorem_1_legendreKernel`,
  `Papers.arxiv_2101_03821.theorem1Tau_sigma_zero`.

## Source correspondence

* `main.tex` (`arXiv:2101.03821v2`):
  - `theorem1Tau`, `theorem1Alpha`, `theorem1ConstA1`, `theorem1ConstA2`, `theorem_1`:
    Theorem 1 (lines 407–422) and Step 4 (`eqs. (32)–(34)`, lines 542–581).
-/

noncomputable section

open MeasureTheory Metric Module ProbabilityTheory Real Set TauCeti.Probability
open scoped InnerProductSpace

namespace Papers.arxiv_2101_03821

public section

section SchedulesAndConstants

/-- Smoothing radius schedule `τ_k = (3 κ σ^2 n / (2 (β - 1) (κ_β L)^2))^{1/(2β)} k^{-1/(2β)}`
for `k ≥ 1` (`Theorem 1` of `arXiv:2101.03821v2`). -/
@[expose] def theorem1Tau (K : ℝ → ℝ) (β L σ : ℝ) (n k : ℕ) : ℝ :=
  ((3 * Polynomial.polyakTsybakovKappaSq K * σ ^ 2 * (n : ℝ)) /
    (2 * (β - 1) * (Polynomial.polyakTsybakovKappaBeta β K * L) ^ 2)) ^ (1 / (2 * β)) *
    (k : ℝ) ^ (-(1 / (2 * β)))

/-- Definitional formula for `theorem1Tau`. -/
theorem theorem1Tau_def (K : ℝ → ℝ) (β L σ : ℝ) (n k : ℕ) :
    theorem1Tau K β L σ n k =
      ((3 * Polynomial.polyakTsybakovKappaSq K * σ ^ 2 * (n : ℝ)) /
        (2 * (β - 1) * (Polynomial.polyakTsybakovKappaBeta β K * L) ^ 2)) ^ (1 / (2 * β)) *
        (k : ℝ) ^ (-(1 / (2 * β))) := rfl

/-- Step-size schedule `α_k = 2 / (γ k)` for `k ≥ 1` (`Theorem 1` of `arXiv:2101.03821v2`). -/
@[expose] def theorem1Alpha (γ : ℝ) (k : ℕ) : ℝ :=
  2 / (γ * (k : ℝ))

/-- Definitional formula for `theorem1Alpha`. -/
theorem theorem1Alpha_def (γ : ℝ) (k : ℕ) :
    theorem1Alpha γ k = 2 / (γ * (k : ℝ)) := rfl

/-- Leading noise-smoothness constant `A_1 = 3 β (κ σ^2)^{(β-1)/β} (κ_β L)^{2/β}` in
`Theorem 1` of `arXiv:2101.03821v2`. -/
@[expose] def theorem1ConstA1 (K : ℝ → ℝ) (β L σ : ℝ) : ℝ :=
  3 * β * (Polynomial.polyakTsybakovKappaSq K * σ ^ 2) ^ ((β - 1) / β) *
    (Polynomial.polyakTsybakovKappaBeta β K * L) ^ (2 / β)

/-- Definitional formula for `theorem1ConstA1`. -/
theorem theorem1ConstA1_def (K : ℝ → ℝ) (β L σ : ℝ) :
    theorem1ConstA1 K β L σ =
      3 * β * (Polynomial.polyakTsybakovKappaSq K * σ ^ 2) ^ ((β - 1) / β) *
        (Polynomial.polyakTsybakovKappaBeta β K * L) ^ (2 / β) := rfl

/-- Dimension-dependent Lipschitz constant `A_2 = c^* κ G^2` in `Theorem 1` of
`arXiv:2101.03821v2`. -/
@[expose] def theorem1ConstA2 (K : ℝ → ℝ) (G : ℝ) : ℝ :=
  shamirConstantStar * Polynomial.polyakTsybakovKappaSq K * G ^ 2

/-- Definitional formula for `theorem1ConstA2`. -/
theorem theorem1ConstA2_def (K : ℝ → ℝ) (G : ℝ) :
    theorem1ConstA2 K G =
      shamirConstantStar * Polynomial.polyakTsybakovKappaSq K * G ^ 2 := rfl

/-- Positivity of `theorem1ConstA1` for `β > 2`, `L > 0`, `σ > 0`, and admissible `K`. -/
theorem theorem1ConstA1_pos {β L σ : ℝ} (hβ : 2 < β) (hL : 0 < L) (hσ : 0 < σ)
    {K : ℝ → ℝ} (hK : IsPolyakTsybakovKernel β K) :
    0 < theorem1ConstA1 K β L σ := by
  have hβ_pos : 0 < β := by linarith
  have hκ : 0 < Polynomial.polyakTsybakovKappaSq K := hK.polyakTsybakovKappaSq_pos
  have hκβ : 0 < Polynomial.polyakTsybakovKappaBeta β K :=
    hK.polyakTsybakovKappaBeta_pos hβ_pos
  rw [theorem1ConstA1_def]
  positivity

theorem theorem1Alpha_pos {γ : ℝ} (hγ : 0 < γ) {k : ℕ} (hk : 1 ≤ k) :
    0 < theorem1Alpha γ k := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  unfold theorem1Alpha
  positivity

theorem theorem1Tau_pos {β L σ : ℝ} (hβ : 2 < β) (hL : 0 < L) (hσ : 0 < σ)
    {K : ℝ → ℝ} (hK : IsPolyakTsybakovKernel β K) {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    0 < theorem1Tau K β L σ n k := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hκ : 0 < Polynomial.polyakTsybakovKappaSq K := hK.polyakTsybakovKappaSq_pos
  have hκβ : 0 < Polynomial.polyakTsybakovKappaBeta β K :=
    hK.polyakTsybakovKappaBeta_pos (by linarith)
  have hβ1 : 0 < β - 1 := by linarith
  unfold theorem1Tau
  exact mul_pos (rpow_pos_of_pos (by positivity) _) (rpow_pos_of_pos hk_pos _)

theorem theorem1Tau_antitone {β L σ : ℝ} (hβ : 2 < β) (K : ℝ → ℝ)
    (n : ℕ) {j k : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) :
    theorem1Tau K β L σ n k ≤ theorem1Tau K β L σ n j := by
  have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr (by omega)
  have hjk_real : (j : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hjk
  have hβ1 : 0 ≤ β - 1 := by linarith
  have hbase_nonneg : 0 ≤ (3 * Polynomial.polyakTsybakovKappaSq K * σ ^ 2 * (n : ℝ)) /
      (2 * (β - 1) * (Polynomial.polyakTsybakovKappaBeta β K * L) ^ 2) :=
    div_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Polynomial.polyakTsybakovKappaSq_nonneg K))
        (sq_nonneg _)) (Nat.cast_nonneg _))
      (mul_nonneg (mul_nonneg zero_le_two hβ1) (sq_nonneg _))
  have hexp_nonpos : -(1 / (2 * β)) ≤ 0 := by
    have : 0 < 2 * β := by linarith
    have : 0 ≤ 1 / (2 * β) := by positivity
    linarith
  unfold theorem1Tau
  exact mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_nonpos hj_pos hjk_real hexp_nonpos)
    (rpow_nonneg hbase_nonneg _)

theorem theorem1Tau_le_one {β L σ : ℝ} (hβ : 2 < β) (K : ℝ → ℝ) (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    theorem1Tau K β L σ n k ≤ theorem1Tau K β L σ n 1 :=
  theorem1Tau_antitone hβ K n le_rfl hk

theorem theorem1ConstA1_nonneg {β L σ : ℝ} (hβ : 0 ≤ β) (hL : 0 ≤ L)
    (K : ℝ → ℝ) : 0 ≤ theorem1ConstA1 K β L σ := by
  have hκ : 0 ≤ Polynomial.polyakTsybakovKappaSq K := Polynomial.polyakTsybakovKappaSq_nonneg K
  have hκβ : 0 ≤ Polynomial.polyakTsybakovKappaBeta β K :=
    Polynomial.polyakTsybakovKappaBeta_nonneg β K
  unfold theorem1ConstA1
  exact mul_nonneg
    (mul_nonneg (mul_nonneg (by norm_num) hβ) (rpow_nonneg (mul_nonneg hκ (sq_nonneg σ)) _))
    (rpow_nonneg (mul_nonneg hκβ hL) _)

theorem theorem1ConstA2_nonneg (K : ℝ → ℝ) (G : ℝ) : 0 ≤ theorem1ConstA2 K G := by
  have hc : 0 < shamirConstantStar := shamirConstantStar_pos
  have hκ : 0 ≤ Polynomial.polyakTsybakovKappaSq K := Polynomial.polyakTsybakovKappaSq_nonneg K
  unfold theorem1ConstA2
  positivity

end SchedulesAndConstants

section DiscreteSums

/-- Telescoping potential bound (`eq. (33)` of `arXiv:2101.03821v2`):
for `α_k = 2 / (γ k)` and any sequence `ρsq : ℕ → ℝ` with `0 ≤ ρsq N`,
`∑_{m=0}^{N-1} ((ρsq m - ρsq (m + 1)) / (2 α_{m+1}) - (γ / 4) ρsq m) ≤ 0`. -/
theorem telescoping_distance_sum_nonpos {γ : ℝ} (hγ : 0 < γ) (ρsq : ℕ → ℝ) (N : ℕ)
    (hρN : 0 ≤ ρsq N) :
    ∑ m ∈ Finset.range N,
      ((ρsq m - ρsq (m + 1)) / (2 * theorem1Alpha γ (m + 1)) - (γ / 4) * ρsq m) ≤ 0 := by
  have hterm : ∀ m ∈ Finset.range N,
      (ρsq m - ρsq (m + 1)) / (2 * theorem1Alpha γ (m + 1)) - (γ / 4) * ρsq m =
        (γ / 4) * ((m : ℝ) * ρsq m - ((m + 1 : ℕ) : ℝ) * ρsq (m + 1)) := by
    intro m _
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    unfold theorem1Alpha
    push_cast
    field_simp [hγ.ne', hm1_pos.ne']
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
    Finset.sum_range_sub' (fun m : ℕ ↦ (m : ℝ) * ρsq m) N]
  simp only [Nat.cast_zero, zero_mul, zero_sub, mul_neg]
  exact neg_nonpos.mpr (by positivity)

/-- Harmonic sum bound `∑_{k=1}^N 1 / k ≤ 1 + ln N` for `N ≥ 1` (`Step 4` of
`arXiv:2101.03821v2`). -/
theorem sum_inv_le_one_add_log {N : ℕ} (hN : 1 ≤ N) :
    ∑ m ∈ Finset.range N, (1 / ((m + 1 : ℕ) : ℝ)) ≤ 1 + Real.log (N : ℝ) := by
  induction N, hN using Nat.le_induction with
  | base =>
    simp
  | succ k hk ih =>
    rw [Finset.sum_range_succ]
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_step : 1 / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
      have hdiv_pos : 0 < (k : ℝ) / ((k + 1 : ℕ) : ℝ) := div_pos hk_pos hk1_pos
      have h1 := Real.log_le_sub_one_of_pos hdiv_pos
      rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at h1
      have h2 : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -(1 / ((k + 1 : ℕ) : ℝ)) := by
        push_cast
        field_simp [hk1_pos.ne']
        ring
      linarith
    linarith

/-- Power-sum bound `∑_{k=1}^N k^{-1 + 1/β} ≤ β N^{1/β}` for `1 ≤ β` (`Step 4` of
`arXiv:2101.03821v2`). -/
theorem sum_rpow_neg_one_add_inv_le (N : ℕ) {β : ℝ} (hβ : 1 ≤ β) :
    ∑ m ∈ Finset.range N, (((m + 1 : ℕ) : ℝ)) ^ (-1 + 1 / β) ≤ β * (N : ℝ) ^ (1 / β) := by
  have hβ_pos : 0 < β := by linarith
  have hp_nonneg : 0 ≤ 1 / β := by positivity
  have hq_nonneg : 0 ≤ 1 - 1 / β := by
    rw [sub_nonneg, div_le_one hβ_pos]
    exact hβ
  have hpq : 1 / β + (1 - 1 / β) = 1 := by ring
  induction N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero]
    rw [Real.zero_rpow (ne_of_gt (by positivity : 0 < 1 / β)), mul_zero]
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hk_nonneg : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have ht_nonneg : 0 ≤ (k : ℝ) / ((k + 1 : ℕ) : ℝ) := div_nonneg hk_nonneg hk1_pos.le
    have hamgm :=
      Real.geom_mean_le_arith_mean2_weighted hp_nonneg hq_nonneg ht_nonneg zero_le_one hpq
    rw [Real.one_rpow, mul_one, mul_one] at hamgm
    have hpow_div : ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) ^ (1 / β) =
        (k : ℝ) ^ (1 / β) / ((k + 1 : ℕ) : ℝ) ^ (1 / β) :=
      div_rpow hk_nonneg hk1_pos.le (1 / β)
    rw [hpow_div] at hamgm
    have hstep : ((k + 1 : ℕ) : ℝ) ^ (-1 + 1 / β) ≤
        β * (((k + 1 : ℕ) : ℝ) ^ (1 / β) - (k : ℝ) ^ (1 / β)) := by
      have hk1_rpow_pos : 0 < ((k + 1 : ℕ) : ℝ) ^ (1 / β) := rpow_pos_of_pos hk1_pos _
      have hmul := mul_le_mul_of_nonneg_left hamgm (mul_nonneg hβ_pos.le hk1_rpow_pos.le)
      have hlhs : β * ((k + 1 : ℕ) : ℝ) ^ (1 / β) *
          ((k : ℝ) ^ (1 / β) / ((k + 1 : ℕ) : ℝ) ^ (1 / β)) = β * (k : ℝ) ^ (1 / β) := by
        field_simp [hk1_rpow_pos.ne']
      have hrhs : β * ((k + 1 : ℕ) : ℝ) ^ (1 / β) *
          (1 / β * ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) + (1 - 1 / β)) =
          β * ((k + 1 : ℕ) : ℝ) ^ (1 / β) -
            ((k + 1 : ℕ) : ℝ) ^ (1 / β) * (((k + 1 : ℕ) : ℝ) - (k : ℝ)) / ((k + 1 : ℕ) : ℝ) := by
        field_simp [hβ_pos.ne', hk1_pos.ne']
        ring
      have hk1_diff : ((k + 1 : ℕ) : ℝ) - (k : ℝ) = 1 := by push_cast; ring
      rw [hlhs, hrhs, hk1_diff, mul_one] at hmul
      have hrpow_sub : ((k + 1 : ℕ) : ℝ) ^ (1 / β) / ((k + 1 : ℕ) : ℝ) =
          ((k + 1 : ℕ) : ℝ) ^ (-1 + 1 / β) := by
        rw [rpow_add hk1_pos, rpow_neg_one]
        ring
      linarith
    linarith

private lemma schedule_constant_le_three_mul_beta {β : ℝ} (hβ : 2 < β) :
    (3 * β ^ 2 * (2 * (β - 1) / 3) ^ (1 / β)) / (2 * (β - 1)) ≤ 3 * β := by
  have hβ_pos : 0 < β := by linarith
  have hβ1_pos : 0 < β - 1 := by linarith
  have h2β1_pos : 0 < 2 * (β - 1) := by linarith
  have hbase_pos : 0 < 2 * (β - 1) / 3 := by positivity
  rw [div_le_iff₀ h2β1_pos]
  have hcore : β * (2 * (β - 1) / 3) ^ (1 / β) ≤ 2 * (β - 1) := by
    have hrpow_lt : (β * (2 * (β - 1) / 3) ^ (1 / β)) ^ β ≤ (2 * (β - 1)) ^ β := by
      rw [mul_rpow hβ_pos.le (rpow_nonneg hbase_pos.le _),
        ← rpow_mul hbase_pos.le, one_div_mul_cancel hβ_pos.ne', rpow_one]
      have hrhs_split : (2 * (β - 1)) ^ β = (2 * (β - 1)) ^ (β - 1) * (2 * (β - 1)) := by
        conv_lhs => rw [show (2 * (β - 1)) ^ β = (2 * (β - 1)) ^ ((β - 1) + 1) by ring_nf]
        rw [rpow_add h2β1_pos, rpow_one]
      rw [hrhs_split]
      have hfactor : (1 / 3 : ℝ) * β ^ β ≤ (2 * (β - 1)) ^ (β - 1) := by
        rcases le_or_gt β 3 with hβ3 | hβ3
        · have hβ_split : (1 / 3 : ℝ) * β ^ β = (β / 3) * β ^ (β - 1) := by
            conv_lhs => arg 2; rw [show β ^ β = β ^ (1 + (β - 1)) by ring_nf]
            rw [rpow_add hβ_pos, rpow_one]
            ring
          rw [hβ_split]
          calc (β / 3) * β ^ (β - 1)
              ≤ 1 * β ^ (β - 1) :=
                mul_le_mul_of_nonneg_right (by linarith) (rpow_nonneg hβ_pos.le _)
            _ = β ^ (β - 1) := one_mul _
            _ ≤ (2 * (β - 1)) ^ (β - 1) :=
                rpow_le_rpow hβ_pos.le (by linarith) hβ1_pos.le
        · have hexp_bound : β ^ (β - 1) ≤ 3 * (β - 1) ^ (β - 1) := by
            have h1 : β / (β - 1) ≤ Real.exp (1 / (β - 1)) := by
              have hle := Real.add_one_le_exp (1 / (β - 1))
              have heq : 1 / (β - 1) + 1 = β / (β - 1) := by
                field_simp [hβ1_pos.ne']
                ring
              linarith
            have h2 := rpow_le_rpow (by positivity) h1 hβ1_pos.le
            rw [div_rpow hβ_pos.le hβ1_pos.le, ← Real.exp_mul,
              one_div_mul_cancel hβ1_pos.ne', div_le_iff₀ (rpow_pos_of_pos hβ1_pos _)] at h2
            have hexp1 : Real.exp 1 ≤ 3 := le_trans Real.exp_one_lt_d9.le (by norm_num)
            exact h2.trans (mul_le_mul_of_nonneg_right hexp1 (rpow_nonneg hβ1_pos.le _))
          have hpow2_bound : β ≤ 2 ^ (β - 1) := by
            have hβ2_nonneg : 0 ≤ β - 2 := by linarith
            have h1 : β / 2 ≤ Real.exp ((β - 2) / 2) := by
              have hle := Real.add_one_le_exp ((β - 2) / 2)
              linarith
            have h2 : (Real.exp ((β - 2) / 2)) ^ 2 ≤ (2 ^ (β - 2)) ^ 2 := by
              rw [← Real.exp_nat_mul]
              have hexp_eq : Real.exp ((2 : ℕ) * ((β - 2) / 2)) = (Real.exp 1) ^ (β - 2) := by
                rw [← Real.exp_mul]
                congr 1
                ring
              rw [hexp_eq, ← rpow_natCast (2 ^ (β - 2)) 2, ← rpow_mul zero_le_two]
              have hexp1_4 : Real.exp 1 ≤ (2 : ℝ) ^ (2 : ℕ) :=
                le_trans Real.exp_one_lt_d9.le (by norm_num)
              have hrp := rpow_le_rpow (Real.exp_pos 1).le hexp1_4 hβ2_nonneg
              rw [← rpow_natCast (2 : ℝ) 2, ← rpow_mul zero_le_two] at hrp
              push_cast at hrp ⊢
              rwa [mul_comm 2 (β - 2)] at hrp
            have h3 : β / 2 ≤ 2 ^ (β - 2) := by
              nlinarith [rpow_pos_of_pos zero_lt_two (β - 2)]
            have h2split : (2 : ℝ) ^ (β - 1) = 2 * (2 : ℝ) ^ (β - 2) := by
              conv_lhs => rw [show (2 : ℝ) ^ (β - 1) = (2 : ℝ) ^ (1 + (β - 2)) by ring_nf]
              rw [rpow_add zero_lt_two, rpow_one]
            linarith
          have hβ_split : (1 / 3 : ℝ) * β ^ β = (β / 3) * β ^ (β - 1) := by
            conv_lhs => arg 2; rw [show β ^ β = β ^ (1 + (β - 1)) by ring_nf]
            rw [rpow_add hβ_pos, rpow_one]
            ring
          rw [hβ_split, mul_rpow zero_le_two hβ1_pos.le]
          calc (β / 3) * β ^ (β - 1)
              ≤ (β / 3) * (3 * (β - 1) ^ (β - 1)) :=
                mul_le_mul_of_nonneg_left hexp_bound (by positivity)
            _ = β * (β - 1) ^ (β - 1) := by ring
            _ ≤ 2 ^ (β - 1) * (β - 1) ^ (β - 1) :=
                mul_le_mul_of_nonneg_right hpow2_bound (rpow_nonneg hβ1_pos.le _)
      calc β ^ β * (2 * (β - 1) / 3)
          = ((1 / 3 : ℝ) * β ^ β) * (2 * (β - 1)) := by ring
        _ ≤ (2 * (β - 1)) ^ (β - 1) * (2 * (β - 1)) :=
            mul_le_mul_of_nonneg_right hfactor h2β1_pos.le
    exact (rpow_le_rpow_iff (by positivity) h2β1_pos.le hβ_pos).mp hrpow_lt
  calc 3 * β ^ 2 * (2 * (β - 1) / 3) ^ (1 / β)
      = 3 * β * (β * (2 * (β - 1) / 3) ^ (1 / β)) := by ring
    _ ≤ 3 * β * (2 * (β - 1)) := mul_le_mul_of_nonneg_left hcore (by positivity)

end DiscreteSums

section Theorem1Main

private theorem theorem1_a1_coeff_le {β L σ : ℝ} (hβ : 2 < β) (hL : 0 < L) (hσ : 0 < σ)
    {K : ℝ → ℝ} (hK : IsPolyakTsybakovKernel β K) {n : ℕ} (hn : 1 ≤ n) :
    let C_τ := (3 * Polynomial.polyakTsybakovKappaSq K * σ ^ 2 * (n : ℝ)) /
      (2 * (β - 1) * (Polynomial.polyakTsybakovKappaBeta β K * L) ^ 2)
    (((3 * β * Polynomial.polyakTsybakovKappaSq K * σ ^ 2 * (n : ℝ) ^ 2) /
        (2 * (β - 1))) * C_τ ^ (-(1 / β))) * β ≤
      (n : ℝ) ^ (2 - 1 / β) * theorem1ConstA1 K β L σ := by
  intro C_τ
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hβ_pos : 0 < β := by linarith
  have hβ1_pos : 0 < β - 1 := by linarith
  have hκ : 0 < Polynomial.polyakTsybakovKappaSq K := hK.polyakTsybakovKappaSq_pos
  have hκβ : 0 < Polynomial.polyakTsybakovKappaBeta β K :=
    hK.polyakTsybakovKappaBeta_pos hβ_pos
  have hCτ_neg : C_τ ^ (-(1 / β)) =
      (2 * (β - 1) / 3) ^ (1 / β) *
        (Polynomial.polyakTsybakovKappaSq K * σ ^ 2) ^ (-(1 / β)) *
        (n : ℝ) ^ (-(1 / β)) *
        (Polynomial.polyakTsybakovKappaBeta β K * L) ^ (2 / β) := by
    have hCτ_rew : C_τ =
        ((Polynomial.polyakTsybakovKappaSq K * σ ^ 2) * (n : ℝ)) /
          ((2 * (β - 1) / 3) * (Polynomial.polyakTsybakovKappaBeta β K * L) ^ 2) := by
      dsimp only [C_τ]
      field_simp [hβ1_pos.ne']
    rw [hCτ_rew, rpow_neg (by positivity),
      div_rpow (by positivity) (by positivity),
      inv_div,
      mul_rpow (by positivity) (by positivity),
      mul_rpow (by positivity) (by positivity),
      ← rpow_natCast (Polynomial.polyakTsybakovKappaBeta β K * L) 2,
      ← rpow_mul (by positivity),
      div_eq_mul_inv, mul_inv,
      ← rpow_neg (by positivity), ← rpow_neg hn_pos.le]
    have h2β : (2 : ℕ) * (1 / β) = 2 / β := by push_cast; ring
    rw [h2β]
    ring
  have hκσ_pow : (Polynomial.polyakTsybakovKappaSq K * σ ^ 2) *
      (Polynomial.polyakTsybakovKappaSq K * σ ^ 2) ^ (-(1 / β)) =
      (Polynomial.polyakTsybakovKappaSq K * σ ^ 2) ^ ((β - 1) / β) := by
    conv_lhs => arg 1; rw [← rpow_one (Polynomial.polyakTsybakovKappaSq K * σ ^ 2)]
    rw [← rpow_add (by positivity)]
    congr 1
    field_simp [hβ_pos.ne']
    ring
  have hn_pow : (n : ℝ) ^ 2 * (n : ℝ) ^ (-(1 / β)) = (n : ℝ) ^ (2 - 1 / β) := by
    rw [← rpow_natCast (n : ℝ) 2, ← rpow_add hn_pos]
    congr 1
  rw [hCτ_neg]
  have hrearr :
      (((3 * β * Polynomial.polyakTsybakovKappaSq K * σ ^ 2 * (n : ℝ) ^ 2) /
          (2 * (β - 1))) *
        ((2 * (β - 1) / 3) ^ (1 / β) *
          (Polynomial.polyakTsybakovKappaSq K * σ ^ 2) ^ (-(1 / β)) *
          (n : ℝ) ^ (-(1 / β)) *
          (Polynomial.polyakTsybakovKappaBeta β K * L) ^ (2 / β))) * β =
      ((3 * β ^ 2 * (2 * (β - 1) / 3) ^ (1 / β)) / (2 * (β - 1))) *
        ((Polynomial.polyakTsybakovKappaSq K * σ ^ 2) *
          (Polynomial.polyakTsybakovKappaSq K * σ ^ 2) ^ (-(1 / β))) *
        ((n : ℝ) ^ 2 * (n : ℝ) ^ (-(1 / β))) *
        (Polynomial.polyakTsybakovKappaBeta β K * L) ^ (2 / β) := by
    field_simp [hβ1_pos.ne']
  rw [hrearr, hκσ_pow, hn_pow]
  dsimp only [theorem1ConstA1]
  have hsc := schedule_constant_le_three_mul_beta hβ
  calc ((3 * β ^ 2 * (2 * (β - 1) / 3) ^ (1 / β)) / (2 * (β - 1))) *
          (Polynomial.polyakTsybakovKappaSq K * σ ^ 2) ^ ((β - 1) / β) *
          (n : ℝ) ^ (2 - 1 / β) *
          (Polynomial.polyakTsybakovKappaBeta β K * L) ^ (2 / β)
      ≤ (3 * β) *
          (Polynomial.polyakTsybakovKappaSq K * σ ^ 2) ^ ((β - 1) / β) *
          (n : ℝ) ^ (2 - 1 / β) *
          (Polynomial.polyakTsybakovKappaBeta β K * L) ^ (2 / β) := by
        gcongr
    _ = (n : ℝ) ^ (2 - 1 / β) *
          (3 * β * (Polynomial.polyakTsybakovKappaSq K * σ ^ 2) ^ ((β - 1) / β) *
            (Polynomial.polyakTsybakovKappaBeta β K * L) ^ (2 / β)) := by ring

private theorem theorem1_one_step_expected_bound
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (hn : 1 ≤ finrank ℝ E) {Q : Set E} (hQ_ne : Q.Nonempty) (hQ_compact : IsCompact Q)
    (hQ_conv : Convex ℝ Q) {γ β L G σ : ℝ} (hγ : 0 < γ) (hβ : 2 < β) (hL : 0 < L)
    (hG : 0 ≤ G) (hσ : 0 < σ)
    {K : ℝ → ℝ} (hK : IsPolyakTsybakovKernel β K)
    {f : E → ℝ} (hf_sc : StrongConvexOn Q γ f)
    (hf_smooth : IsHigherOrderHolderSmoothOn
      (Metric.cthickening (theorem1Tau K β L σ (finrank ℝ E) 1) Q) β L f)
    (hf_lip : ∀ y ∈ Metric.cthickening (theorem1Tau K β L σ (finrank ℝ E) 1) Q,
      ∀ w ∈ Metric.cthickening (theorem1Tau K β L σ (finrank ℝ E) 1) Q,
      |f y - f w| ≤ G * ‖y - w‖)
    {r ξ ξ' : ℕ → Ω → ℝ} {e : ℕ → Ω → sphere (0 : E) 1} {x₁ : Ω → E}
    (hx₁ : ∀ ω, x₁ ω ∈ Q)
    (hnoise : AdversarialNoiseAssumptions P
      (algorithm1Iterate hQ_ne hQ_compact.isClosed hQ_conv (finrank ℝ E) f K
        (theorem1Alpha γ) (theorem1Tau K β L σ (finrank ℝ E)) r ξ ξ' e x₁)
      r ξ ξ' e σ)
    {xStar : E} (hxStar : xStar ∈ Q) (m : ℕ) :
    let n := finrank ℝ E
    let τ := theorem1Tau K β L σ n
    let α := theorem1Alpha γ
    let x := algorithm1Iterate hQ_ne hQ_compact.isClosed hQ_conv n f K α τ r ξ ξ' e x₁
    let ρsq : ℕ → ℝ := fun j ↦ ∫ ω, ‖x j ω - xStar‖ ^ 2 ∂P
    ∫ ω, (f (x m ω) - f xStar) ∂P ≤
      ((Polynomial.polyakTsybakovKappaBeta β K * L) ^ 2 / γ) * (n : ℝ) *
        (τ (m + 1)) ^ (2 * (β - 1)) +
      (α (m + 1) / 2) *
        (shamirConstantStar * Polynomial.polyakTsybakovKappaSq K * (n : ℝ) * G ^ 2 +
          (3 / 2 : ℝ) * Polynomial.polyakTsybakovKappaSq K * (n : ℝ) ^ 2 * σ ^ 2 /
            (τ (m + 1)) ^ 2) +
      ((ρsq m - ρsq (m + 1)) / (2 * α (m + 1)) - (γ / 4) * ρsq m) := by
  intro n τ α x ρsq
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hβ_pos : 0 < β := by linarith
  have hκ : 0 < Polynomial.polyakTsybakovKappaSq K := hK.polyakTsybakovKappaSq_pos
  set τ₁ : ℝ := τ 1
  have hx_mem : ∀ j ω, x j ω ∈ Q := fun j ω ↦
    algorithm1Iterate_mem hQ_ne hQ_compact.isClosed hQ_conv n f K α τ r ξ ξ' e x₁ (hx₁ ω) j
  have hf_cont_Q : ContinuousOn f Q :=
    hf_smooth.1.continuousOn.mono (Metric.self_subset_cthickening Q)
  have hf_cont_U : ContinuousOn f (Metric.cthickening τ₁ Q) := by
    rw [continuousOn_iff_continuous_domRestrict, Metric.continuous_iff]
    intro y ε hε
    rcases eq_or_ne G 0 with rfl | hGne
    · refine ⟨1, zero_lt_one, fun w _ ↦ ?_⟩
      simpa [Real.dist_eq] using (hf_lip w.1 w.2 y.1 y.2).trans_lt (by simpa using hε)
    · have hGpos : 0 < G := lt_of_le_of_ne hG (Ne.symm hGne)
      refine ⟨ε / G, div_pos hε hGpos, fun w hw ↦ ?_⟩
      rw [Subtype.dist_eq, dist_eq_norm] at hw
      rw [Real.dist_eq]
      calc |f w.1 - f y.1| ≤ G * ‖w.1 - y.1‖ := hf_lip w.1 w.2 y.1 y.2
        _ < G * (ε / G) := mul_lt_mul_of_pos_left hw hGpos
        _ = ε := mul_div_cancel₀ ε hGpos.ne'
  have hU_comp : IsCompact (Metric.cthickening τ₁ Q) := hQ_compact.cthickening
  have hf_ind_meas : Measurable ((Metric.cthickening τ₁ Q).indicator f) := by
    intro u hu
    rw [Set.indicator_preimage]
    have h1 : MeasurableSet (Metric.cthickening τ₁ Q ∩ f ⁻¹' u) := by
      have heq : Metric.cthickening τ₁ Q ∩ f ⁻¹' u =
          Subtype.val '' (((Metric.cthickening τ₁ Q).domRestrict f) ⁻¹' u) := by
        ext z; simp [Set.domRestrict, and_comm]
      rw [heq]
      exact (MeasurableEmbedding.subtype_coe hU_comp.isClosed.measurableSet).measurableSet_image.mpr
        (hf_cont_U.domRestrict.measurable hu)
    rw [Set.inter_comm] at h1
    exact h1.union ((measurable_const (a := (0 : ℝ)) hu).diff hU_comp.isClosed.measurableSet)
  obtain ⟨MU0, hMU0⟩ := hU_comp.exists_bound_of_continuousOn hf_cont_U
  set MU : ℝ := max MU0 0
  have hMU_bound : ∀ y ∈ Metric.cthickening τ₁ Q, |f y| ≤ MU := fun y hy ↦
    (hMU0 y hy).trans (le_max_left MU0 0)
  have hnhds_all : ∀ z ∈ Q, Metric.cthickening τ₁ Q ∈ nhds z := fun z hz ↦
    mem_nhds_iff.mpr ⟨ball z τ₁,
      fun y hy ↦ Metric.mem_cthickening_of_dist_le y z τ₁ Q hz (Metric.mem_ball.mp hy).le,
      isOpen_ball, mem_ball_self (theorem1Tau_pos hβ hL hσ hK hn le_rfl)⟩
  have hl_ge : 1 ≤ ⌈β⌉₊ - 1 := by
    have hlt : 2 < ⌈β⌉₊ := Nat.lt_ceil.mpr (by exact_mod_cast hβ)
    omega
  have hgrad_cont : ContinuousOn (gradient f) Q := fun z hz ↦
    ((InnerProductSpace.toDual ℝ E).symm.continuous.continuousAt.comp
      (((hf_smooth.1.contDiffAt (hnhds_all z hz)).of_le
        (by exact_mod_cast hl_ge)).continuousAt_fderiv one_ne_zero)).continuousWithinAt
  obtain ⟨Mg0, hMg0⟩ := hQ_compact.exists_bound_of_continuousOn hgrad_cont
  set Mg : ℝ := max Mg0 0
  obtain ⟨Mx0, hMx0⟩ := hQ_compact.exists_bound_of_continuousOn
    (continuous_norm.comp (continuous_id.sub (continuous_const (y := xStar)))).continuousOn
  set Mx : ℝ := max Mx0 0
  have hm1 : 1 ≤ m + 1 := by omega
  have hα_pos : 0 < α (m + 1) := theorem1Alpha_pos hγ hm1
  have hτ_pos : 0 < τ (m + 1) := theorem1Tau_pos hβ hL hσ hK hn hm1
  have hτ_le : τ (m + 1) ≤ τ₁ := theorem1Tau_le_one hβ K n hm1
  let gk : Ω → E := fun ω ↦
    gradientEstimator n K (τ (m + 1)) (r (m + 1) ω) (e (m + 1) ω)
      (f (x m ω + (τ (m + 1) * r (m + 1) ω) • (e (m + 1) ω).1) + ξ (m + 1) ω)
      (f (x m ω - (τ (m + 1) * r (m + 1) ω) • (e (m + 1) ω).1) + ξ' (m + 1) ω)
  have hdiff_x : ∀ ω, DifferentiableAt ℝ f (x m ω) := fun ω ↦
    (hf_smooth.1.contDiffAt (hnhds_all (x m ω) (hx_mem m ω))).differentiableAt
      (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (lt_of_lt_of_le zero_lt_one hl_ge)))
  have hpt : ∀ ω, f (x m ω) - f xStar ≤
      ⟪gradient f (x m ω) - gk ω, x m ω - xStar⟫_ℝ +
        (‖x m ω - xStar‖ ^ 2 - ‖x (m + 1) ω - xStar‖ ^ 2) / (2 * α (m + 1)) +
        (α (m + 1) / 2) * ‖gk ω‖ ^ 2 -
        (γ / 2) * ‖x m ω - xStar‖ ^ 2 := fun ω ↦
    one_step_projected_strongConvex_bound hQ_ne hQ_compact.isClosed hQ_conv hf_sc
      (hx_mem m ω) hxStar (hdiff_x ω) (gk ω) hα_pos
  -- Bias bound (`eq. (24)` + Young's inequality)
  have hbias_raw := expected_bias_inner_bound hn hQ_compact hβ hL.le hf_smooth hK hnoise
    hm1 hτ_pos hτ_le (hx_mem m) xStar
  simp only [Nat.add_sub_cancel, Real.norm_eq_abs] at hbias_raw
  set b_const : ℝ := Polynomial.polyakTsybakovKappaBeta β K * L *
    Real.sqrt (n : ℝ) * (τ (m + 1)) ^ (β - 1)
  have hb_nonneg : 0 ≤ b_const :=
    mul_nonneg (mul_nonneg (mul_nonneg (Polynomial.polyakTsybakovKappaBeta_nonneg β K) hL.le)
      (Real.sqrt_nonneg _)) (rpow_nonneg hτ_pos.le _)
  have hnorm_int : Integrable (fun ω ↦ ‖x m ω - xStar‖) P :=
    integrable_norm_sub_of_mem_compact hQ_compact (hnoise.measurable_x m) (hx_mem m) xStar
  have hρm_int : Integrable (fun ω ↦ ‖x m ω - xStar‖ ^ 2) P :=
    integrable_norm_sub_sq_of_mem_compact hQ_compact (hnoise.measurable_x m) (hx_mem m) xStar
  have hρm1_int : Integrable (fun ω ↦ ‖x (m + 1) ω - xStar‖ ^ 2) P :=
    integrable_norm_sub_sq_of_mem_compact hQ_compact (hnoise.measurable_x (m + 1))
      (hx_mem (m + 1)) xStar
  have hyoung_bias : b_const * (∫ ω, ‖x m ω - xStar‖ ∂P) ≤
      ((Polynomial.polyakTsybakovKappaBeta β K * L) ^ 2 / γ) * (n : ℝ) *
        (τ (m + 1)) ^ (2 * (β - 1)) + (γ / 4) * ρsq m := by
    have hpt_y : ∀ ω, b_const * ‖x m ω - xStar‖ ≤
        b_const ^ 2 / γ + (γ / 4) * ‖x m ω - xStar‖ ^ 2 := by
      intro ω
      have hsq := sq_nonneg (b_const - (γ / 2) * ‖x m ω - xStar‖)
      have hmul : γ * (b_const * ‖x m ω - xStar‖) ≤
          γ * (b_const ^ 2 / γ + (γ / 4) * ‖x m ω - xStar‖ ^ 2) := by
        rw [mul_add, mul_div_cancel₀ _ hγ.ne']
        nlinarith
      exact le_of_mul_le_mul_left hmul hγ
    have hint_y := integral_mono (hnorm_int.const_mul b_const)
      ((integrable_const (b_const ^ 2 / γ)).add (hρm_int.const_mul (γ / 4))) hpt_y
    simp only [Pi.add_apply] at hint_y
    rw [integral_const_mul, integral_add (integrable_const _) (hρm_int.const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul] at hint_y
    have hbsq : b_const ^ 2 / γ =
        ((Polynomial.polyakTsybakovKappaBeta β K * L) ^ 2 / γ) * (n : ℝ) *
          (τ (m + 1)) ^ (2 * (β - 1)) := by
      dsimp only [b_const]
      rw [mul_pow, mul_pow, Real.sq_sqrt hn_pos.le,
        ← rpow_natCast ((τ (m + 1)) ^ (β - 1)) 2, ← rpow_mul hτ_pos.le]
      ring
    rw [hbsq] at hint_y
    exact hint_y
  have hbias_term : ∫ ω, ⟪gradient f (x m ω) - gk ω, x m ω - xStar⟫_ℝ ∂P ≤
      ((Polynomial.polyakTsybakovKappaBeta β K * L) ^ 2 / γ) * (n : ℝ) *
        (τ (m + 1)) ^ (2 * (β - 1)) + (γ / 4) * ρsq m :=
    (le_abs_self _).trans (hbias_raw.trans hyoung_bias)
  -- Second moment bound (`eq. (30)`)
  have hsec_raw := expected_gradientEstimator_norm_sq_le hn hQ_compact hG hf_lip hK hnoise
    hm1 hτ_pos hτ_le (hx_mem m)
  simp only [Nat.add_sub_cancel] at hsec_raw
  -- Measurability and integrability of `gk` and `‖gk‖ ^ 2`
  have hae_r : ∀ᵐ ω ∂P, r (m + 1) ω ∈ Icc (-1 : ℝ) 1 := by
    have h := ae_mem_Ioc_uniformMeasure (a := (-1 : ℝ)) (b := 1)
    rw [← (hnoise.hasLaw_r (m + 1) hm1).map_eq] at h
    exact ae_of_ae_map (hnoise.hasLaw_r (m + 1) hm1).aemeasurable
      (h.mono fun _ ht ↦ Ioc_subset_Icc_self ht)
  have hshift_mem : ∀ ω, r (m + 1) ω ∈ Icc (-1 : ℝ) 1 →
      x m ω + (τ (m + 1) * r (m + 1) ω) • (e (m + 1) ω).1 ∈ Metric.cthickening τ₁ Q ∧
        x m ω - (τ (m + 1) * r (m + 1) ω) • (e (m + 1) ω).1 ∈ Metric.cthickening τ₁ Q := by
    intro ω hr
    have hr_abs : |r (m + 1) ω| ≤ 1 := abs_le.mpr hr
    have hnorm : ‖(τ (m + 1) * r (m + 1) ω) • (e (m + 1) ω).1‖ ≤ τ (m + 1) := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hτ_pos,
        mem_sphere_zero_iff_norm.mp (e (m + 1) ω).2, mul_one]
      nlinarith
    refine ⟨Metric.mem_cthickening_of_dist_le _ (x m ω) τ₁ Q (hx_mem m ω) ?_,
      Metric.mem_cthickening_of_dist_le _ (x m ω) τ₁ Q (hx_mem m ω) ?_⟩
    · rw [dist_self_add_left]; exact hnorm.trans hτ_le
    · rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact hnorm.trans hτ_le
  have hK_meas : AEStronglyMeasurable (fun ω ↦ K (r (m + 1) ω)) P := by
    have hKm : AEStronglyMeasurable K (Measure.map (r (m + 1)) P) := by
      rw [(hnoise.hasLaw_r (m + 1) hm1).map_eq]
      exact hK.integrable.aestronglyMeasurable
    exact hKm.comp_aemeasurable (hnoise.hasLaw_r (m + 1) hm1).aemeasurable
  have he_aem : AEMeasurable (fun ω ↦ ((e (m + 1) ω).1 : E)) P :=
    measurable_subtype_coe.comp_aemeasurable (hnoise.hasLaw_e (m + 1) hm1).aemeasurable
  have hgk_vec : AEStronglyMeasurable gk P := by
    have hf1 : AEStronglyMeasurable
        (fun ω ↦ f (x m ω + (τ (m + 1) * r (m + 1) ω) • (e (m + 1) ω).1)) P := by
      refine (hf_ind_meas.comp_aemeasurable
        ((hnoise.measurable_x m).aemeasurable.add
          (((aemeasurable_const (b := τ (m + 1))).mul
            (hnoise.hasLaw_r (m + 1) hm1).aemeasurable).smul
            he_aem))).aestronglyMeasurable.congr ?_
      filter_upwards [hae_r] with ω hr
      exact Set.indicator_of_mem (hshift_mem ω hr).1 f
    have hf2 : AEStronglyMeasurable
        (fun ω ↦ f (x m ω - (τ (m + 1) * r (m + 1) ω) • (e (m + 1) ω).1)) P := by
      refine (hf_ind_meas.comp_aemeasurable
        ((hnoise.measurable_x m).aemeasurable.sub
          (((aemeasurable_const (b := τ (m + 1))).mul
            (hnoise.hasLaw_r (m + 1) hm1).aemeasurable).smul
            he_aem))).aestronglyMeasurable.congr ?_
      filter_upwards [hae_r] with ω hr
      exact Set.indicator_of_mem (hshift_mem ω hr).2 f
    have heq : gk = fun ω ↦
        (((n : ℝ) / (2 * τ (m + 1))) *
          ((f (x m ω + (τ (m + 1) * r (m + 1) ω) • (e (m + 1) ω).1) + ξ (m + 1) ω) -
            (f (x m ω - (τ (m + 1) * r (m + 1) ω) • (e (m + 1) ω).1) + ξ' (m + 1) ω)) *
          K (r (m + 1) ω)) • (e (m + 1) ω).1 := by
      ext ω; exact gradientEstimator_def _ _ _ _ _ _ _
    rw [heq]
    exact ((aestronglyMeasurable_const.mul
      ((hf1.add (hnoise.memLp_xi (m + 1) hm1).aestronglyMeasurable).sub
        (hf2.add (hnoise.memLp_xi' (m + 1) hm1).aestronglyMeasurable))).mul hK_meas).smul
      he_aem.aestronglyMeasurable
  have hK2_int_P : Integrable (fun ω ↦ K (r (m + 1) ω) ^ 2) P := by
    have h1 : Integrable (fun t ↦ K t ^ 2) (Measure.map (r (m + 1)) P) := by
      rw [(hnoise.hasLaw_r (m + 1) hm1).map_eq]
      exact hK.integrable_sq
    exact (integrable_map_measure h1.aestronglyMeasurable
      (hnoise.hasLaw_r (m + 1) hm1).aemeasurable).mp h1
  have hgk_sq_int : Integrable (fun ω ↦ ‖gk ω‖ ^ 2) P := by
    have hind_re_h := hnoise.indep_re_hist (m + 1) hm1
    simp only [Nat.add_sub_cancel] at hind_re_h
    have hmeas_r : AEMeasurable (r (m + 1)) P := (hnoise.hasLaw_r (m + 1) hm1).aemeasurable
    have hmeas_ξ : AEMeasurable (ξ (m + 1)) P := (hnoise.memLp_xi (m + 1) hm1).aemeasurable
    have hmeas_ξ' : AEMeasurable (ξ' (m + 1)) P := (hnoise.memLp_xi' (m + 1) hm1).aemeasurable
    have hind_r_ξ : IndepFun (r (m + 1)) (ξ (m + 1)) P :=
      hind_re_h.comp measurable_fst (measurable_fst.comp measurable_snd)
    have hind_r_ξ' : IndepFun (r (m + 1)) (ξ' (m + 1)) P :=
      hind_re_h.comp measurable_fst (measurable_snd.comp measurable_snd)
    have hK2_xi : Integrable (fun ω ↦ K (r (m + 1) ω) ^ 2 * (ξ (m + 1) ω) ^ 2) P := by
      have hprod_int : Integrable (fun p : ℝ × ℝ ↦ K p.1 ^ 2 * p.2 ^ 2)
          ((P.map (r (m + 1))).prod (P.map (ξ (m + 1)))) := by
        rw [(hnoise.hasLaw_r (m + 1) hm1).map_eq]
        exact hK.integrable_sq.mul_prod
          ((integrable_map_measure (continuous_pow 2).aestronglyMeasurable hmeas_ξ).mpr
            ((hnoise.memLp_xi (m + 1) hm1).integrable_sq))
      have hmap_eq := (indepFun_iff_map_prod_eq_prod_map_map hmeas_r hmeas_ξ).mp hind_r_ξ
      rw [← hmap_eq] at hprod_int
      exact (integrable_map_measure hprod_int.aestronglyMeasurable
        (hmeas_r.prodMk hmeas_ξ)).mp hprod_int
    have hK2_xi' : Integrable (fun ω ↦ K (r (m + 1) ω) ^ 2 * (ξ' (m + 1) ω) ^ 2) P := by
      have hprod_int : Integrable (fun p : ℝ × ℝ ↦ K p.1 ^ 2 * p.2 ^ 2)
          ((P.map (r (m + 1))).prod (P.map (ξ' (m + 1)))) := by
        rw [(hnoise.hasLaw_r (m + 1) hm1).map_eq]
        exact hK.integrable_sq.mul_prod
          ((integrable_map_measure (continuous_pow 2).aestronglyMeasurable hmeas_ξ').mpr
            ((hnoise.memLp_xi' (m + 1) hm1).integrable_sq))
      have hmap_eq := (indepFun_iff_map_prod_eq_prod_map_map hmeas_r hmeas_ξ').mp hind_r_ξ'
      rw [← hmap_eq] at hprod_int
      exact (integrable_map_measure hprod_int.aestronglyMeasurable
        (hmeas_r.prodMk hmeas_ξ')).mp hprod_int
    set C0 : ℝ := 3 * ((n : ℝ) / (2 * τ (m + 1))) ^ 2
    have hdom : Integrable (fun ω ↦
        C0 * (K (r (m + 1) ω) ^ 2 * (2 * MU) ^ 2 +
          K (r (m + 1) ω) ^ 2 * (ξ (m + 1) ω) ^ 2 +
          K (r (m + 1) ω) ^ 2 * (ξ' (m + 1) ω) ^ 2)) P :=
      (((hK2_int_P.mul_const ((2 * MU) ^ 2)).add hK2_xi).add hK2_xi').const_mul C0
    refine hdom.mono' (hgk_vec.norm.pow 2) ?_
    filter_upwards [hae_r] with ω hr
    dsimp only [gk]
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), gradientEstimator_def, norm_smul,
      Real.norm_eq_abs, mem_sphere_zero_iff_norm.mp (e (m + 1) ω).2, mul_one, sq_abs,
      mul_pow, mul_pow]
    set a := f (x m ω + (τ (m + 1) * r (m + 1) ω) • (e (m + 1) ω).1) -
      f (x m ω - (τ (m + 1) * r (m + 1) ω) • (e (m + 1) ω).1)
    have ha_le : a ^ 2 ≤ (2 * MU) ^ 2 := by
      have ha_abs : |a| ≤ 2 * MU := by
        calc |a| ≤ |f (x m ω + (τ (m + 1) * r (m + 1) ω) • (e (m + 1) ω).1)| +
                |f (x m ω - (τ (m + 1) * r (m + 1) ω) • (e (m + 1) ω).1)| := abs_sub _ _
          _ ≤ MU + MU := add_le_add (hMU_bound _ (hshift_mem ω hr).1)
                (hMU_bound _ (hshift_mem ω hr).2)
          _ = 2 * MU := by ring
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) ha_abs 2
    have h3sq : (a + ξ (m + 1) ω - ξ' (m + 1) ω) ^ 2 ≤
        3 * (a ^ 2 + (ξ (m + 1) ω) ^ 2 + (ξ' (m + 1) ω) ^ 2) := by
      nlinarith [sq_nonneg (a - ξ (m + 1) ω), sq_nonneg (a + ξ' (m + 1) ω),
        sq_nonneg (ξ (m + 1) ω + ξ' (m + 1) ω)]
    have hsplit : ((f (x m ω + (τ (m + 1) * r (m + 1) ω) • (e (m + 1) ω).1) + ξ (m + 1) ω) -
        (f (x m ω - (τ (m + 1) * r (m + 1) ω) • (e (m + 1) ω).1) + ξ' (m + 1) ω)) ^ 2 =
        (a + ξ (m + 1) ω - ξ' (m + 1) ω) ^ 2 := by dsimp only [a]; ring
    rw [hsplit]
    have hK2_nn : 0 ≤ K (r (m + 1) ω) ^ 2 := sq_nonneg _
    have hc_nn : 0 ≤ ((n : ℝ) / (2 * τ (m + 1))) ^ 2 := sq_nonneg _
    calc ((n : ℝ) / (2 * τ (m + 1))) ^ 2 *
            (a + ξ (m + 1) ω - ξ' (m + 1) ω) ^ 2 * K (r (m + 1) ω) ^ 2
        ≤ ((n : ℝ) / (2 * τ (m + 1))) ^ 2 *
            (3 * (a ^ 2 + (ξ (m + 1) ω) ^ 2 + (ξ' (m + 1) ω) ^ 2)) * K (r (m + 1) ω) ^ 2 := by
          gcongr
      _ ≤ ((n : ℝ) / (2 * τ (m + 1))) ^ 2 *
            (3 * ((2 * MU) ^ 2 + (ξ (m + 1) ω) ^ 2 + (ξ' (m + 1) ω) ^ 2)) *
            K (r (m + 1) ω) ^ 2 := by
          gcongr
      _ = C0 * (K (r (m + 1) ω) ^ 2 * (2 * MU) ^ 2 +
            K (r (m + 1) ω) ^ 2 * (ξ (m + 1) ω) ^ 2 +
            K (r (m + 1) ω) ^ 2 * (ξ' (m + 1) ω) ^ 2) := by
          dsimp only [C0]; ring
  have hinner_int : Integrable (fun ω ↦ ⟪gradient f (x m ω) - gk ω, x m ω - xStar⟫_ℝ) P := by
    have hgk_int : Integrable gk P := by
      refine ((integrable_const (1 : ℝ)).add hgk_sq_int).mono' hgk_vec (ae_of_all P fun ω ↦ ?_)
      dsimp only [Pi.add_apply]
      nlinarith [sq_nonneg (‖gk ω‖ - 1), norm_nonneg (gk ω)]
    have hgrad_int : Integrable (fun ω ↦ gradient f (x m ω)) P := by
      have hxm_Q : Measurable (fun ω ↦ (⟨x m ω, hx_mem m ω⟩ : Q)) :=
        (hnoise.measurable_x m).subtype_mk
      have hmeas_g : AEStronglyMeasurable (fun ω ↦ gradient f (x m ω)) P :=
        ((hgrad_cont.domRestrict.measurable).comp hxm_Q).aestronglyMeasurable
      refine Integrable.of_bound hmeas_g Mg (ae_of_all P fun ω ↦ ?_)
      exact (hMg0 _ (hx_mem m ω)).trans (le_max_left Mg0 0)
    have hmeas_in : AEStronglyMeasurable
        (fun ω ↦ ⟪gradient f (x m ω) - gk ω, x m ω - xStar⟫_ℝ) P :=
      (hgrad_int.aestronglyMeasurable.sub hgk_vec).inner
        ((hnoise.measurable_x m).aestronglyMeasurable.sub aestronglyMeasurable_const)
    refine ((hgrad_int.norm.add hgk_int.norm).const_mul Mx).mono' hmeas_in (ae_of_all P fun ω ↦ ?_)
    have hMx_w : ‖x m ω - xStar‖ ≤ Mx := by
      have h := (hMx0 (x m ω) (hx_mem m ω)).trans (le_max_left Mx0 0)
      dsimp only [Function.comp_apply, Pi.sub_apply, id_eq] at h
      simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using h
    calc ‖⟪gradient f (x m ω) - gk ω, x m ω - xStar⟫_ℝ‖
        ≤ ‖gradient f (x m ω) - gk ω‖ * ‖x m ω - xStar‖ := norm_inner_le_norm _ _
      _ ≤ (‖gradient f (x m ω)‖ + ‖gk ω‖) * Mx :=
          mul_le_mul (norm_sub_le _ _) hMx_w (norm_nonneg _) (by positivity)
      _ = Mx * (‖gradient f (x m ω)‖ + ‖gk ω‖) := by ring
  have hrhs_int : Integrable (fun ω ↦
      ⟪gradient f (x m ω) - gk ω, x m ω - xStar⟫_ℝ +
        (‖x m ω - xStar‖ ^ 2 - ‖x (m + 1) ω - xStar‖ ^ 2) / (2 * α (m + 1)) +
        (α (m + 1) / 2) * ‖gk ω‖ ^ 2 -
        (γ / 2) * ‖x m ω - xStar‖ ^ 2) P :=
    ((hinner_int.add ((hρm_int.sub hρm1_int).div_const _)).add
      (hgk_sq_int.const_mul _)).sub (hρm_int.const_mul _)
  calc ∫ ω, (f (x m ω) - f xStar) ∂P
      ≤ ∫ ω, (⟪gradient f (x m ω) - gk ω, x m ω - xStar⟫_ℝ +
          (‖x m ω - xStar‖ ^ 2 - ‖x (m + 1) ω - xStar‖ ^ 2) / (2 * α (m + 1)) +
          (α (m + 1) / 2) * ‖gk ω‖ ^ 2 -
          (γ / 2) * ‖x m ω - xStar‖ ^ 2) ∂P :=
        integral_mono (integrable_sub_of_mem_compact hQ_compact hf_cont_Q (hnoise.measurable_x m)
          (hx_mem m) xStar) hrhs_int hpt
    _ = (∫ ω, ⟪gradient f (x m ω) - gk ω, x m ω - xStar⟫_ℝ ∂P) +
          ((ρsq m - ρsq (m + 1)) / (2 * α (m + 1))) +
          (α (m + 1) / 2) * (∫ ω, ‖gk ω‖ ^ 2 ∂P) -
          (γ / 2) * ρsq m := by
        calc ∫ ω, (⟪gradient f (x m ω) - gk ω, x m ω - xStar⟫_ℝ +
              (‖x m ω - xStar‖ ^ 2 - ‖x (m + 1) ω - xStar‖ ^ 2) / (2 * α (m + 1)) +
              (α (m + 1) / 2) * ‖gk ω‖ ^ 2 -
              (γ / 2) * ‖x m ω - xStar‖ ^ 2) ∂P
            = (∫ ω, (⟪gradient f (x m ω) - gk ω, x m ω - xStar⟫_ℝ +
                (‖x m ω - xStar‖ ^ 2 - ‖x (m + 1) ω - xStar‖ ^ 2) / (2 * α (m + 1)) +
                (α (m + 1) / 2) * ‖gk ω‖ ^ 2) ∂P) -
              (∫ ω, (γ / 2) * ‖x m ω - xStar‖ ^ 2 ∂P) :=
                integral_sub ((hinner_int.add ((hρm_int.sub hρm1_int).div_const _)).add
                  (hgk_sq_int.const_mul _)) (hρm_int.const_mul _)
          _ = (∫ ω, (⟪gradient f (x m ω) - gk ω, x m ω - xStar⟫_ℝ +
                (‖x m ω - xStar‖ ^ 2 - ‖x (m + 1) ω - xStar‖ ^ 2) / (2 * α (m + 1))) ∂P) +
              (∫ ω, (α (m + 1) / 2) * ‖gk ω‖ ^ 2 ∂P) -
              (∫ ω, (γ / 2) * ‖x m ω - xStar‖ ^ 2 ∂P) := by
                congr 1
                exact integral_add (hinner_int.add ((hρm_int.sub hρm1_int).div_const _))
                  (hgk_sq_int.const_mul _)
          _ = (∫ ω, ⟪gradient f (x m ω) - gk ω, x m ω - xStar⟫_ℝ ∂P) +
              (∫ ω, (‖x m ω - xStar‖ ^ 2 - ‖x (m + 1) ω - xStar‖ ^ 2) / (2 * α (m + 1)) ∂P) +
              (∫ ω, (α (m + 1) / 2) * ‖gk ω‖ ^ 2 ∂P) -
              (∫ ω, (γ / 2) * ‖x m ω - xStar‖ ^ 2 ∂P) := by
                congr 1; congr 1
                exact integral_add hinner_int ((hρm_int.sub hρm1_int).div_const _)
          _ = (∫ ω, ⟪gradient f (x m ω) - gk ω, x m ω - xStar⟫_ℝ ∂P) +
              ((ρsq m - ρsq (m + 1)) / (2 * α (m + 1))) +
              (α (m + 1) / 2) * (∫ ω, ‖gk ω‖ ^ 2 ∂P) -
              (γ / 2) * ρsq m := by
                rw [integral_div, integral_sub hρm_int hρm1_int,
                  integral_const_mul, integral_const_mul]
    _ ≤ (((Polynomial.polyakTsybakovKappaBeta β K * L) ^ 2 / γ) * (n : ℝ) *
            (τ (m + 1)) ^ (2 * (β - 1)) + (γ / 4) * ρsq m) +
          ((ρsq m - ρsq (m + 1)) / (2 * α (m + 1))) +
          (α (m + 1) / 2) *
            (shamirConstantStar * Polynomial.polyakTsybakovKappaSq K * (n : ℝ) * G ^ 2 +
              (3 / 2 : ℝ) * Polynomial.polyakTsybakovKappaSq K * (n : ℝ) ^ 2 * σ ^ 2 /
                (τ (m + 1)) ^ 2) -
          (γ / 2) * ρsq m := by
        gcongr
    _ = ((Polynomial.polyakTsybakovKappaBeta β K * L) ^ 2 / γ) * (n : ℝ) *
            (τ (m + 1)) ^ (2 * (β - 1)) +
          (α (m + 1) / 2) *
            (shamirConstantStar * Polynomial.polyakTsybakovKappaSq K * (n : ℝ) * G ^ 2 +
              (3 / 2 : ℝ) * Polynomial.polyakTsybakovKappaSq K * (n : ℝ) ^ 2 * σ ^ 2 /
                (τ (m + 1)) ^ 2) +
          ((ρsq m - ρsq (m + 1)) / (2 * α (m + 1)) - (γ / 4) * ρsq m) := by
        ring

/-- **Theorem 1 (`main.tex` lines 407–422 of `arXiv:2101.03821v2`)**:
Let `f ∈ \mathcal{F}_{\gamma, \beta}(L)` (`γ, L > 0`, `β > 2`) on the Euclidean `τ_1`-neighborhood
of a convex compact set `Q ⊂ ℝ^n`, let Assumption 1 hold with `σ > 0`, and let `f` be `G`-Lipschitz
on the Euclidean `τ_1`-neighborhood of `Q`. Then for `N ≥ 1`, the averaged iterate
`\overline{x}_N = \frac{1}{N} \sum_{k=1}^N x_k` of Algorithm 1 with parameters `τ_k` and `α_k`
satisfies
`𝔼[f(\overline{x}_N) - f(x^*)] ≤ (1 / γ) (n^{2 - 1/β} A_1 / N^{(β-1)/β} + A_2 n (1 + ln N) / N)`. -/
theorem theorem_1 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (hn : 1 ≤ finrank ℝ E) {Q : Set E} (hQ_ne : Q.Nonempty) (hQ_compact : IsCompact Q)
    (hQ_conv : Convex ℝ Q) {γ β L G σ : ℝ} (hγ : 0 < γ) (hβ : 2 < β) (hL : 0 < L)
    (hG : 0 ≤ G) (hσ : 0 < σ)
    {K : ℝ → ℝ} (hK : IsPolyakTsybakovKernel β K)
    {f : E → ℝ} (hf_sc : StrongConvexOn Q γ f)
    (hf_smooth : IsHigherOrderHolderSmoothOn
      (Metric.cthickening (theorem1Tau K β L σ (finrank ℝ E) 1) Q) β L f)
    (hf_lip : ∀ y ∈ Metric.cthickening (theorem1Tau K β L σ (finrank ℝ E) 1) Q,
      ∀ w ∈ Metric.cthickening (theorem1Tau K β L σ (finrank ℝ E) 1) Q,
      |f y - f w| ≤ G * ‖y - w‖)
    {r ξ ξ' : ℕ → Ω → ℝ} {e : ℕ → Ω → sphere (0 : E) 1} {x₁ : Ω → E}
    (hx₁ : ∀ ω, x₁ ω ∈ Q)
    (hnoise : AdversarialNoiseAssumptions P
      (algorithm1Iterate hQ_ne hQ_compact.isClosed hQ_conv (finrank ℝ E) f K
        (theorem1Alpha γ) (theorem1Tau K β L σ (finrank ℝ E)) r ξ ξ' e x₁)
      r ξ ξ' e σ)
    {xStar : E} (hxStar : xStar ∈ Q) {N : ℕ} (hN : 1 ≤ N) :
    let n := finrank ℝ E
    let x := algorithm1Iterate hQ_ne hQ_compact.isClosed hQ_conv n f K
      (theorem1Alpha γ) (theorem1Tau K β L σ n) r ξ ξ' e x₁
    ∫ ω, (f (averagedIterate x N ω) - f xStar) ∂P ≤
      (1 / γ) *
        ((n : ℝ) ^ (2 - 1 / β) * theorem1ConstA1 K β L σ / (N : ℝ) ^ ((β - 1) / β) +
          theorem1ConstA2 K G * ((n : ℝ) * (1 + Real.log (N : ℝ)) / (N : ℝ))) := by
  intro n x
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hβ_pos : 0 < β := by linarith
  have hβ1_pos : 0 < β - 1 := by linarith
  have hκ : 0 < Polynomial.polyakTsybakovKappaSq K := hK.polyakTsybakovKappaSq_pos
  have hκβ : 0 < Polynomial.polyakTsybakovKappaBeta β K :=
    hK.polyakTsybakovKappaBeta_pos hβ_pos
  set τ : ℕ → ℝ := theorem1Tau K β L σ n
  set α : ℕ → ℝ := theorem1Alpha γ
  set τ₁ : ℝ := τ 1
  have hx_mem : ∀ j ω, x j ω ∈ Q := fun j ω ↦
    algorithm1Iterate_mem hQ_ne hQ_compact.isClosed hQ_conv n f K α τ r ξ ξ' e x₁ (hx₁ ω) j
  have hf_cont_Q : ContinuousOn f Q :=
    hf_smooth.1.continuousOn.mono (Metric.self_subset_cthickening Q)
  have hf_conv : ConvexOn ℝ Q f :=
    hf_sc.convexOn (fun r ↦ mul_nonneg (div_nonneg hγ.le zero_le_two) (sq_nonneg r))
  -- Pointwise Jensen bound on `f (averagedIterate x N ω) - f xStar`
  have hterm_int : ∀ m : ℕ, Integrable (fun ω ↦ f (x m ω) - f xStar) P := fun m ↦
    integrable_sub_of_mem_compact hQ_compact hf_cont_Q (hnoise.measurable_x m) (hx_mem m) xStar
  have hsum_range_int : ∀ M : ℕ,
      Integrable (fun ω ↦ ∑ m ∈ Finset.range M, (f (x m ω) - f xStar)) P := by
    intro M
    induction M with
    | zero => simp
    | succ k ih =>
      simp only [Finset.sum_range_succ]
      exact ih.add (hterm_int k)
  have hsum_range_integral : ∀ M : ℕ,
      (∫ ω, (∑ m ∈ Finset.range M, (f (x m ω) - f xStar)) ∂P) =
        ∑ m ∈ Finset.range M, ∫ ω, (f (x m ω) - f xStar) ∂P := by
    intro M
    induction M with
    | zero => simp
    | succ k ih =>
      simp only [Finset.sum_range_succ]
      rw [integral_add (hsum_range_int k) (hterm_int k), ih]
  have hjensen_int : Integrable (fun ω ↦
      (1 / (N : ℝ)) * ∑ m ∈ Finset.range N, (f (x m ω) - f xStar)) P :=
    (hsum_range_int N).const_mul _
  have havg_meas : AEStronglyMeasurable (fun ω ↦ f (averagedIterate x N ω) - f xStar) P := by
    have havg_m : Measurable (averagedIterate x N) :=
      measurable_const.smul
        (Finset.measurable_fun_sum (Finset.range N) fun m _ ↦ hnoise.measurable_x m)
    have havg_Q : Measurable (fun ω ↦ (⟨averagedIterate x N ω,
        averagedIterate_mem hQ_conv hN fun m _ ↦ hx_mem m ω⟩ : Q)) :=
      havg_m.subtype_mk
    exact (((hf_cont_Q.domRestrict.measurable).comp havg_Q).sub
      measurable_const).aestronglyMeasurable
  have havg_int : Integrable (fun ω ↦ f (averagedIterate x N ω) - f xStar) P := by
    obtain ⟨M0, hM0⟩ := hQ_compact.exists_bound_of_continuousOn hf_cont_Q
    set M : ℝ := max M0 0
    refine (integrable_const (M + |f xStar|)).mono' havg_meas (ae_of_all P fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    have hfz : |f (averagedIterate x N ω)| ≤ M := by
      simpa [Real.norm_eq_abs, M] using
        (hM0 _ (averagedIterate_mem hQ_conv hN fun m _ ↦ hx_mem m ω)).trans (le_max_left M0 0)
    calc |f (averagedIterate x N ω) - f xStar|
        ≤ |f (averagedIterate x N ω)| + |f xStar| := abs_sub _ _
      _ ≤ M + |f xStar| := by gcongr
  have step_jensen : ∫ ω, (f (averagedIterate x N ω) - f xStar) ∂P ≤
      (1 / (N : ℝ)) * ∑ m ∈ Finset.range N, ∫ ω, (f (x m ω) - f xStar) ∂P := by
    calc ∫ ω, (f (averagedIterate x N ω) - f xStar) ∂P
        ≤ ∫ ω, ((1 / (N : ℝ)) * ∑ m ∈ Finset.range N, (f (x m ω) - f xStar)) ∂P :=
            integral_mono havg_int hjensen_int fun ω ↦
              convexOn_averagedIterate_sub_le hf_conv hN (fun m _ ↦ hx_mem m ω) xStar
      _ = (1 / (N : ℝ)) * ∑ m ∈ Finset.range N, ∫ ω, (f (x m ω) - f xStar) ∂P := by
            rw [integral_const_mul, hsum_range_integral N]
  -- One-step expected descent bound and telescoping potential
  set ρsq : ℕ → ℝ := fun j ↦ ∫ ω, ‖x j ω - xStar‖ ^ 2 ∂P
  have h_one_step : ∀ m ∈ Finset.range N,
      ∫ ω, (f (x m ω) - f xStar) ∂P ≤
        ((Polynomial.polyakTsybakovKappaBeta β K * L) ^ 2 / γ) * (n : ℝ) *
          (τ (m + 1)) ^ (2 * (β - 1)) +
        (α (m + 1) / 2) *
          (shamirConstantStar * Polynomial.polyakTsybakovKappaSq K * (n : ℝ) * G ^ 2 +
            (3 / 2 : ℝ) * Polynomial.polyakTsybakovKappaSq K * (n : ℝ) ^ 2 * σ ^ 2 /
              (τ (m + 1)) ^ 2) +
        ((ρsq m - ρsq (m + 1)) / (2 * α (m + 1)) - (γ / 4) * ρsq m) := fun m _ ↦
    theorem1_one_step_expected_bound hn hQ_ne hQ_compact hQ_conv hγ hβ hL hG hσ
      hK hf_sc hf_smooth hf_lip hx₁ hnoise hxStar m
  -- Sum over `m ∈ Finset.range N` and drop the nonpositive telescoping sum
  have hρN_nonneg : 0 ≤ ρsq N := integral_nonneg fun _ ↦ sq_nonneg _
  have htel := telescoping_distance_sum_nonpos hγ ρsq N hρN_nonneg
  -- Evaluate the schedule sum (`eqs. (34)–(35)`)
  set C_τ : ℝ := (3 * Polynomial.polyakTsybakovKappaSq K * σ ^ 2 * (n : ℝ)) /
    (2 * (β - 1) * (Polynomial.polyakTsybakovKappaBeta β K * L) ^ 2)
  have hCτ_pos : 0 < C_τ := by positivity
  have hsched_term : ∀ m ∈ Finset.range N,
      ((Polynomial.polyakTsybakovKappaBeta β K * L) ^ 2 / γ) * (n : ℝ) *
          (τ (m + 1)) ^ (2 * (β - 1)) +
        (α (m + 1) / 2) *
          (shamirConstantStar * Polynomial.polyakTsybakovKappaSq K * (n : ℝ) * G ^ 2 +
            (3 / 2 : ℝ) * Polynomial.polyakTsybakovKappaSq K * (n : ℝ) ^ 2 * σ ^ 2 /
              (τ (m + 1)) ^ 2) =
      (1 / γ) *
        ((((3 * β * Polynomial.polyakTsybakovKappaSq K * σ ^ 2 * (n : ℝ) ^ 2) /
            (2 * (β - 1))) * C_τ ^ (-(1 / β))) *
          (((m + 1 : ℕ) : ℝ)) ^ (-1 + 1 / β) +
          theorem1ConstA2 K G * (n : ℝ) * (1 / ((m + 1 : ℕ) : ℝ))) := by
    intro m _
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hτ_eq : τ (m + 1) = C_τ ^ (1 / (2 * β)) * (((m + 1 : ℕ) : ℝ)) ^ (-(1 / (2 * β))) := rfl
    have hτ_pow1 : (τ (m + 1)) ^ (2 * (β - 1)) =
        C_τ ^ ((β - 1) / β) * (((m + 1 : ℕ) : ℝ)) ^ (-1 + 1 / β) := by
      rw [hτ_eq, mul_rpow (rpow_nonneg hCτ_pos.le _) (rpow_nonneg hm1_pos.le _),
        ← rpow_mul hCτ_pos.le, ← rpow_mul hm1_pos.le]
      congr 2 <;> field_simp [hβ_pos.ne']
      ring
    have hτ_pow2 : (τ (m + 1)) ^ 2 =
        C_τ ^ (1 / β) * (((m + 1 : ℕ) : ℝ)) ^ (-(1 / β)) := by
      rw [hτ_eq, mul_pow, ← rpow_natCast (C_τ ^ (1 / (2 * β))) 2, ← rpow_mul hCτ_pos.le,
        ← rpow_natCast ((((m + 1 : ℕ) : ℝ)) ^ (-(1 / (2 * β)))) 2, ← rpow_mul hm1_pos.le]
      congr 2 <;> field_simp [hβ_pos.ne'] <;> ring
    have hCτ_split : C_τ ^ ((β - 1) / β) = C_τ * C_τ ^ (-(1 / β)) := by
      have hexp : (β - 1) / β = 1 + -(1 / β) := by field_simp [hβ_pos.ne']; ring
      rw [hexp, rpow_add hCτ_pos, rpow_one]
    have hCτ_cancel : (Polynomial.polyakTsybakovKappaBeta β K * L) ^ 2 * (n : ℝ) * C_τ =
        (3 * Polynomial.polyakTsybakovKappaSq K * σ ^ 2 * (n : ℝ) ^ 2) / (2 * (β - 1)) := by
      dsimp only [C_τ]
      field_simp [hβ1_pos.ne', hκβ.ne', hL.ne']
    have hm1_inv : (1 / ((m + 1 : ℕ) : ℝ)) / (((m + 1 : ℕ) : ℝ)) ^ (-(1 / β)) =
        (((m + 1 : ℕ) : ℝ)) ^ (-1 + 1 / β) := by
      rw [div_eq_iff (rpow_pos_of_pos hm1_pos _).ne', ← rpow_add hm1_pos, one_div, ← rpow_neg_one]
      congr 1
      ring
    have hCτ_inv : (1 : ℝ) / C_τ ^ (1 / β) = C_τ ^ (-(1 / β)) := by
      rw [one_div, ← rpow_neg hCτ_pos.le]
    dsimp only [α, theorem1Alpha, theorem1ConstA2]
    rw [hτ_pow1, hτ_pow2, hCτ_split]
    calc ((Polynomial.polyakTsybakovKappaBeta β K * L) ^ 2 / γ) * (n : ℝ) *
            (C_τ * C_τ ^ (-(1 / β)) * (((m + 1 : ℕ) : ℝ)) ^ (-1 + 1 / β)) +
          (2 / (γ * ((m + 1 : ℕ) : ℝ)) / 2) *
            (shamirConstantStar * Polynomial.polyakTsybakovKappaSq K * (n : ℝ) * G ^ 2 +
              (3 / 2 : ℝ) * Polynomial.polyakTsybakovKappaSq K * (n : ℝ) ^ 2 * σ ^ 2 /
                (C_τ ^ (1 / β) * (((m + 1 : ℕ) : ℝ)) ^ (-(1 / β))))
        = (1 / γ) *
            (((Polynomial.polyakTsybakovKappaBeta β K * L) ^ 2 * (n : ℝ) * C_τ) *
                C_τ ^ (-(1 / β)) * (((m + 1 : ℕ) : ℝ)) ^ (-1 + 1 / β) +
              ((3 / 2 : ℝ) * Polynomial.polyakTsybakovKappaSq K * (n : ℝ) ^ 2 * σ ^ 2) *
                ((1 : ℝ) / C_τ ^ (1 / β)) *
                ((1 / ((m + 1 : ℕ) : ℝ)) / (((m + 1 : ℕ) : ℝ)) ^ (-(1 / β))) +
              (shamirConstantStar * Polynomial.polyakTsybakovKappaSq K * G ^ 2) *
                (n : ℝ) * (1 / ((m + 1 : ℕ) : ℝ))) := by
            field_simp [hγ.ne', hm1_pos.ne', (rpow_pos_of_pos hCτ_pos (1 / β)).ne',
              (rpow_pos_of_pos hm1_pos (-(1 / β))).ne']
            ring
      _ = (1 / γ) *
            ((((3 * β * Polynomial.polyakTsybakovKappaSq K * σ ^ 2 * (n : ℝ) ^ 2) /
                (2 * (β - 1))) * C_τ ^ (-(1 / β))) *
              (((m + 1 : ℕ) : ℝ)) ^ (-1 + 1 / β) +
              (shamirConstantStar * Polynomial.polyakTsybakovKappaSq K * G ^ 2) *
                (n : ℝ) * (1 / ((m + 1 : ℕ) : ℝ))) := by
            rw [hCτ_cancel, hCτ_inv, hm1_inv]
            field_simp [hβ1_pos.ne']
            ring
  -- Combine sum bounds (`sum_rpow_neg_one_add_inv_le` and `sum_inv_le_one_add_log`)
  have hsum_all : ∑ m ∈ Finset.range N, ∫ ω, (f (x m ω) - f xStar) ∂P ≤
      (1 / γ) *
        ((((3 * β * Polynomial.polyakTsybakovKappaSq K * σ ^ 2 * (n : ℝ) ^ 2) /
            (2 * (β - 1))) * C_τ ^ (-(1 / β))) * (β * (N : ℝ) ^ (1 / β)) +
          theorem1ConstA2 K G * (n : ℝ) * (1 + Real.log (N : ℝ))) := by
    calc ∑ m ∈ Finset.range N, ∫ ω, (f (x m ω) - f xStar) ∂P
        ≤ ∑ m ∈ Finset.range N,
            (((Polynomial.polyakTsybakovKappaBeta β K * L) ^ 2 / γ) * (n : ℝ) *
                (τ (m + 1)) ^ (2 * (β - 1)) +
              (α (m + 1) / 2) *
                (shamirConstantStar * Polynomial.polyakTsybakovKappaSq K * (n : ℝ) * G ^ 2 +
                  (3 / 2 : ℝ) * Polynomial.polyakTsybakovKappaSq K * (n : ℝ) ^ 2 * σ ^ 2 /
                    (τ (m + 1)) ^ 2) +
              ((ρsq m - ρsq (m + 1)) / (2 * α (m + 1)) - (γ / 4) * ρsq m)) :=
            Finset.sum_le_sum h_one_step
      _ = (∑ m ∈ Finset.range N,
            (1 / γ) *
              ((((3 * β * Polynomial.polyakTsybakovKappaSq K * σ ^ 2 * (n : ℝ) ^ 2) /
                  (2 * (β - 1))) * C_τ ^ (-(1 / β))) *
                (((m + 1 : ℕ) : ℝ)) ^ (-1 + 1 / β) +
                theorem1ConstA2 K G * (n : ℝ) * (1 / ((m + 1 : ℕ) : ℝ)))) +
          ∑ m ∈ Finset.range N,
            ((ρsq m - ρsq (m + 1)) / (2 * α (m + 1)) - (γ / 4) * ρsq m) := by
            rw [Finset.sum_add_distrib, Finset.sum_congr rfl hsched_term]
      _ ≤ (1 / γ) *
            ((((3 * β * Polynomial.polyakTsybakovKappaSq K * σ ^ 2 * (n : ℝ) ^ 2) /
                (2 * (β - 1))) * C_τ ^ (-(1 / β))) *
              (∑ m ∈ Finset.range N, (((m + 1 : ℕ) : ℝ)) ^ (-1 + 1 / β)) +
              theorem1ConstA2 K G * (n : ℝ) *
                (∑ m ∈ Finset.range N, (1 / ((m + 1 : ℕ) : ℝ)))) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
            linarith
      _ ≤ (1 / γ) *
            ((((3 * β * Polynomial.polyakTsybakovKappaSq K * σ ^ 2 * (n : ℝ) ^ 2) /
                (2 * (β - 1))) * C_τ ^ (-(1 / β))) * (β * (N : ℝ) ^ (1 / β)) +
              theorem1ConstA2 K G * (n : ℝ) * (1 + Real.log (N : ℝ))) := by
            have hA2_nn := theorem1ConstA2_nonneg K G
            gcongr
            · exact sum_rpow_neg_one_add_inv_le N (by linarith)
            · exact sum_inv_le_one_add_log hN
  have hA1_coeff := theorem1_a1_coeff_le hβ hL hσ hK hn
  have hA1_term :
      (((3 * β * Polynomial.polyakTsybakovKappaSq K * σ ^ 2 * (n : ℝ) ^ 2) /
          (2 * (β - 1))) * C_τ ^ (-(1 / β))) * (β * (N : ℝ) ^ (1 / β)) ≤
        ((n : ℝ) ^ (2 - 1 / β) * theorem1ConstA1 K β L σ) * (N : ℝ) ^ (1 / β) := by
    calc (((3 * β * Polynomial.polyakTsybakovKappaSq K * σ ^ 2 * (n : ℝ) ^ 2) /
            (2 * (β - 1))) * C_τ ^ (-(1 / β))) * (β * (N : ℝ) ^ (1 / β))
        = ((((3 * β * Polynomial.polyakTsybakovKappaSq K * σ ^ 2 * (n : ℝ) ^ 2) /
            (2 * (β - 1))) * C_τ ^ (-(1 / β))) * β) * (N : ℝ) ^ (1 / β) := by ring
      _ ≤ ((n : ℝ) ^ (2 - 1 / β) * theorem1ConstA1 K β L σ) * (N : ℝ) ^ (1 / β) :=
            mul_le_mul_of_nonneg_right hA1_coeff (by positivity)
  -- Divide by `N` (`eq. (36)`)
  have hN_pow : (N : ℝ) ^ (1 / β) / (N : ℝ) = 1 / (N : ℝ) ^ ((β - 1) / β) := by
    rw [div_eq_div_iff hN_pos.ne' (rpow_pos_of_pos hN_pos _).ne', ← rpow_add hN_pos, one_mul]
    have hexp : 1 / β + (β - 1) / β = 1 := by field_simp [hβ_pos.ne']; ring
    rw [hexp, rpow_one]
  calc ∫ ω, (f (averagedIterate x N ω) - f xStar) ∂P
      ≤ (1 / (N : ℝ)) * ∑ m ∈ Finset.range N, ∫ ω, (f (x m ω) - f xStar) ∂P := step_jensen
    _ ≤ (1 / (N : ℝ)) * ((1 / γ) *
          ((((3 * β * Polynomial.polyakTsybakovKappaSq K * σ ^ 2 * (n : ℝ) ^ 2) /
              (2 * (β - 1))) * C_τ ^ (-(1 / β))) * (β * (N : ℝ) ^ (1 / β)) +
            theorem1ConstA2 K G * (n : ℝ) * (1 + Real.log (N : ℝ)))) :=
          mul_le_mul_of_nonneg_left hsum_all (by positivity)
    _ ≤ (1 / (N : ℝ)) * ((1 / γ) *
          (((n : ℝ) ^ (2 - 1 / β) * theorem1ConstA1 K β L σ) * (N : ℝ) ^ (1 / β) +
            theorem1ConstA2 K G * (n : ℝ) * (1 + Real.log (N : ℝ)))) := by
          gcongr
    _ = (1 / γ) *
          ((n : ℝ) ^ (2 - 1 / β) * theorem1ConstA1 K β L σ * ((N : ℝ) ^ (1 / β) / (N : ℝ)) +
            theorem1ConstA2 K G * ((n : ℝ) * (1 + Real.log (N : ℝ)) / (N : ℝ))) := by
          ring
    _ = (1 / γ) *
          ((n : ℝ) ^ (2 - 1 / β) * theorem1ConstA1 K β L σ / (N : ℝ) ^ ((β - 1) / β) +
            theorem1ConstA2 K G * ((n : ℝ) * (1 + Real.log (N : ℝ)) / (N : ℝ))) := by
          rw [hN_pow, mul_one_div]

/-- Specialization of `theorem_1` to the canonical Legendre-polynomial Polyak–Tsybakov
smoothing kernel `Polynomial.polyakTsybakovKernel β` (`eq. (3)` of `arXiv:2101.03821v2`). -/
theorem theorem_1_legendreKernel {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (hn : 1 ≤ finrank ℝ E) {Q : Set E} (hQ_ne : Q.Nonempty) (hQ_compact : IsCompact Q)
    (hQ_conv : Convex ℝ Q) {γ β L G σ : ℝ} (hγ : 0 < γ) (hβ : 2 < β) (hL : 0 < L)
    (hG : 0 ≤ G) (hσ : 0 < σ)
    {f : E → ℝ} (hf_sc : StrongConvexOn Q γ f)
    (hf_smooth : IsHigherOrderHolderSmoothOn
      (Metric.cthickening
        (theorem1Tau (Polynomial.polyakTsybakovKernel β) β L σ (finrank ℝ E) 1) Q) β L f)
    (hf_lip : ∀ y ∈ Metric.cthickening
        (theorem1Tau (Polynomial.polyakTsybakovKernel β) β L σ (finrank ℝ E) 1) Q,
      ∀ w ∈ Metric.cthickening
        (theorem1Tau (Polynomial.polyakTsybakovKernel β) β L σ (finrank ℝ E) 1) Q,
      |f y - f w| ≤ G * ‖y - w‖)
    {r ξ ξ' : ℕ → Ω → ℝ} {e : ℕ → Ω → sphere (0 : E) 1} {x₁ : Ω → E}
    (hx₁ : ∀ ω, x₁ ω ∈ Q)
    (hnoise : AdversarialNoiseAssumptions P
      (algorithm1Iterate hQ_ne hQ_compact.isClosed hQ_conv (finrank ℝ E) f
        (Polynomial.polyakTsybakovKernel β)
        (theorem1Alpha γ)
        (theorem1Tau (Polynomial.polyakTsybakovKernel β) β L σ (finrank ℝ E)) r ξ ξ' e x₁)
      r ξ ξ' e σ)
    {xStar : E} (hxStar : xStar ∈ Q) {N : ℕ} (hN : 1 ≤ N) :
    let n := finrank ℝ E
    let K := Polynomial.polyakTsybakovKernel β
    let x := algorithm1Iterate hQ_ne hQ_compact.isClosed hQ_conv n f K
      (theorem1Alpha γ) (theorem1Tau K β L σ n) r ξ ξ' e x₁
    ∫ ω, (f (averagedIterate x N ω) - f xStar) ∂P ≤
      (1 / γ) *
        ((n : ℝ) ^ (2 - 1 / β) * theorem1ConstA1 K β L σ / (N : ℝ) ^ ((β - 1) / β) +
          theorem1ConstA2 K G * ((n : ℝ) * (1 + Real.log (N : ℝ)) / (N : ℝ))) :=
  theorem_1 hn hQ_ne hQ_compact hQ_conv hγ hβ hL hG hσ
    (isPolyakTsybakovKernel_polyakTsybakovKernel (by linarith))
    hf_sc hf_smooth hf_lip hx₁ hnoise hxStar hN

/-- At `σ = 0`, the smoothing schedule `theorem1Tau` vanishes identically (`τ_k = 0`), making
`Algorithm 1`'s gradient estimator `n / (2 τ_k) (y_k - y'_k) K(r_k) e_k` undefined due to
division by zero (`main.tex` lines 225, 415, 571). -/
theorem theorem1Tau_sigma_zero (K : ℝ → ℝ) {β : ℝ} (hβ : 0 < β) (L : ℝ) (n k : ℕ) :
    theorem1Tau K β L 0 n k = 0 := by
  rw [theorem1Tau_def]
  have hpos : (1 : ℝ) / (2 * β) ≠ 0 := by positivity
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul,
    zero_div, Real.zero_rpow hpos]

end Theorem1Main

end

end Papers.arxiv_2101_03821
