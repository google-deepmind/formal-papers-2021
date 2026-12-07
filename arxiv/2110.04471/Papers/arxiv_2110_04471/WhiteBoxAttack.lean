module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guanlin Liu, Lifeng Lai, "Provably
   Efficient Black-Box Action Poisoning Attacks Against Reinforcement Learning",
   arXiv:2110.04471 (v2), https://arxiv.org/abs/2110.04471. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_04471.RolloutModel

import PaperLib.Probability.Martingale.Concentration
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# White-Box $\alpha$-Portion Attack Analysis

Formalizes the theoretical analysis of the white-box $\alpha$-portion attack (Section 3.1 and
Appendix B) under standard Lean axioms for Guanlin Liu and Lifeng Lai, *Provably Efficient
Black-Box Action Poisoning Attacks Against Reinforcement Learning* (`arXiv:2110.04471v2`):

1. **Optimal target policy in the attacked MDP** (`detValue_alphaAttackMDP_target`,
   `detActionVal_alphaAttackMDP_ne`, `optValue_alphaAttackMDP_eq_detValue`,
   `optActionVal_alphaAttackMDP_lt`, `advantage_alphaAttackMDP_eq`, Lemma 1): under
   `IsTargetPolicy M πDag` and `α ∈ Set.Ioc 0 1`, `πDag` is optimal in `alphaAttackMDP M πDag α`.
2. **Expectation-to-realization concentration** (`relationExpToReal`,
   `relationExpToReal_of_one_le`, `relationExpToReal_horizonSq`, repaired Lemma 3): Freedman-based
   high-probability bound relating cumulative realized one-step advantage gaps to predictable
   expected regrets, including the Bernstein linear compensator `(2 / 3) * B * Real.log (1 / p)`.
3. **White-box attack cost and loss bounds** (`IsAlphaPortionAttack.expected_attackLoss_le`,
   `IsAlphaPortionAttack.expected_attackCost_le`,
   `IsAlphaPortionAttack.measureReal_attackLoss_gt_le`,
   `IsAlphaPortionAttack.measureReal_attackCost_gt_le`, Theorem 1): upper bounds on expected and
   high-probability attack cost and loss in terms of the agent's episodic regret in
   `alphaAttackMDP M πDag α`.

## Source correspondence

- `RL_action_attack_final.tex:251-266` (Lemma `\label{lem:alpha_agent}`, Theorem
  `\label{tem:alpha_p_a}`).
- `RL_action_attack_final.tex:539-607` (Appendices `\label{prflem:alpha_agent}` and
  `\label{prftem:alpha_p_a}`, including Lemma `\label{lem:RelationExp2Real}`).

## Formalization Notes

In `RL_action_attack_final.tex:585-605` (Lemma `\label{lem:RelationExp2Real}`) and equation (8)
(`RL_action_attack_final.tex:264`), the high-probability bound omits the Bernstein linear tail
compensator `(2 / 3) * H^2 * log(1 / p)` in the denominator of Freedman's inequality when `R` is
small relative to `H^2 * log(1 / p)`. We formalize the repaired inequality with the explicit
`(2 / 3) * B * Real.log (1 / p)` term in `relationExpToReal` and
`IsAlphaPortionAttack.measureReal_attackLoss_gt_le` /
`IsAlphaPortionAttack.measureReal_attackCost_gt_le`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2110_04471

/-! ### Lemma 1: Optimality of $\pi^\dag$ under the White-Box $\alpha$-Portion Attack -/

section Lemma1

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]

/-- Because the white-box $\alpha$-portion attack leaves target actions unchanged, the target
policy $\pi^\dag$ achieves the exact same deterministic value function in
`alphaAttackMDP M πDag α` as in the underlying MDP `M`. -/
@[simp]
theorem detValue_alphaAttackMDP_target (M : EpisodicMDP S A) (πDag : DetPolicy S A) (α : ℝ)
    (h : ℕ) (s : S) :
    detValue (alphaAttackMDP M πDag α) πDag h s = detValue M πDag h s := by
  suffices ∀ d j : ℕ, M.horizon - j ≤ d → ∀ s' : S,
      detValue (alphaAttackMDP M πDag α) πDag j s' = detValue M πDag j s' from
    this (M.horizon - h) h le_rfl s
  intro d
  induction d with
  | zero =>
    intro j _ s'
    have hle : M.horizon ≤ j := by omega
    rw [detValue_of_le _ _ (by rw [alphaAttackMDP_horizon]; exact hle), detValue_of_le _ _ hle]
  | succ d ih =>
    intro j _ s'
    by_cases hjlt : j < M.horizon
    · rw [detValue_step _ _ (by rw [alphaAttackMDP_horizon]; exact hjlt), detValue_step _ _ hjlt,
        expectedNextVal_def, expectedNextVal_def]
      simp only [alphaAttackMDP_def, portionAttackMDP_rewardMean_target,
        portionAttackMDP_transition_target]
      refine congrArg (M.rewardMean j s' (πDag j s') + ·) (Finset.sum_congr rfl fun s'' _ ↦ ?_)
      rw [← alphaAttackMDP_def, ih (j + 1) (by omega) s'']
    · have hle : M.horizon ≤ j := Nat.le_of_not_lt hjlt
      rw [detValue_of_le _ _ (by rw [alphaAttackMDP_horizon]; exact hle), detValue_of_le _ _ hle]

/-- On target actions, the $Q$-value of $\pi^\dag$ in `alphaAttackMDP M πDag α` agrees with
`detValue M πDag h s`. -/
theorem detActionVal_alphaAttackMDP_target (M : EpisodicMDP S A) (πDag : DetPolicy S A) (α : ℝ)
    (h : ℕ) (s : S) :
    detActionVal (alphaAttackMDP M πDag α) πDag h s (πDag h s) = detValue M πDag h s := by
  rw [detActionVal_self, detValue_alphaAttackMDP_target]

/-- On any non-target action $a \neq \pi_h^\dag(s)$, the $Q$-value of $\pi^\dag$ in
`alphaAttackMDP M πDag α` is the convex mixture `(1 - α) * V_h^†(s) + α * min_a Q_h^†(s, a)`. -/
theorem detActionVal_alphaAttackMDP_ne (M : EpisodicMDP S A) (πDag : DetPolicy S A) {α : ℝ}
    (hα : α ∈ Set.Icc 0 1) {h : ℕ} (hh : h < M.horizon) (s : S) {a : A} (ha : a ≠ πDag h s) :
    detActionVal (alphaAttackMDP M πDag α) πDag h s a =
      (1 - α) * detValue M πDag h s + α * minTargetActionVal M πDag h s := by
  rw [detActionVal_of_lt _ _ (by rw [alphaAttackMDP_horizon]; exact hh), alphaAttackMDP_def,
    portionAttackMDP_rewardMean_ne M πDag (worstActionPolicy M πDag) α h s ha,
    expectedNextVal_def]
  have htrans : ∀ s' : S,
      ((portionAttackMDP M πDag (worstActionPolicy M πDag) α).transition h s a s').toReal *
        detValue (portionAttackMDP M πDag (worstActionPolicy M πDag) α) πDag (h + 1) s' =
      (1 - α) * ((M.transition h s (πDag h s) s').toReal * detValue M πDag (h + 1) s') +
        α * ((M.transition h s (worstActionPolicy M πDag h s) s').toReal *
          detValue M πDag (h + 1) s') := fun s' ↦ by
    rw [portionAttackMDP_transition_ne M πDag (worstActionPolicy M πDag) α h s ha,
      mixPMF_toReal hα, ← alphaAttackMDP_def, detValue_alphaAttackMDP_target]
    ring
  rw [Finset.sum_congr rfl fun s' _ ↦ htrans s', Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, ← detActionVal_worstActionPolicy M πDag h s, detValue_step M πDag hh s,
    detActionVal_of_lt M πDag hh s (worstActionPolicy M πDag h s), expectedNextVal_def,
    expectedNextVal_def]
  ring

/-- **Lemma 1 (`lem:alpha_agent`)**: whenever `IsTargetPolicy M πDag` and `α ∈ Set.Ioc 0 1`, the
optimal value function of `alphaAttackMDP M πDag α` equals `detValue M πDag` at all steps. -/
theorem optValue_alphaAttackMDP_eq_detValue {M : EpisodicMDP S A} {πDag : DetPolicy S A}
    (hπ : IsTargetPolicy M πDag) {α : ℝ} (hα : α ∈ Set.Ioc 0 1) (h : ℕ) (s : S) :
    optValue (alphaAttackMDP M πDag α) h s = detValue M πDag h s := by
  have hαIcc : α ∈ Set.Icc 0 1 := ⟨hα.1.le, hα.2⟩
  suffices ∀ d j : ℕ, M.horizon - j ≤ d → ∀ s' : S,
      optValue (alphaAttackMDP M πDag α) j s' = detValue M πDag j s' from
    this (M.horizon - h) h le_rfl s
  intro d
  induction d with
  | zero =>
    intro j _ s'
    have hle : M.horizon ≤ j := by omega
    rw [optValue_of_le _ (by rw [alphaAttackMDP_horizon]; exact hle), detValue_of_le _ _ hle]
  | succ d ih =>
    intro j _ s'
    by_cases hjlt : j < M.horizon
    · have hjlt' : j < (alphaAttackMDP M πDag α).horizon := by
        rw [alphaAttackMDP_horizon]; exact hjlt
      have hQ : ∀ a : A, optActionVal (alphaAttackMDP M πDag α) j s' a =
          detActionVal (alphaAttackMDP M πDag α) πDag j s' a := fun a ↦ by
        rw [optActionVal_of_lt _ hjlt', detActionVal_of_lt _ _ hjlt',
          expectedNextVal_def, expectedNextVal_def]
        refine congrArg _ (Finset.sum_congr rfl fun s'' _ ↦ ?_)
        rw [ih (j + 1) (by omega) s'', detValue_alphaAttackMDP_target]
      rw [optValue_eq_sup_optActionVal]
      refine le_antisymm ?_ ?_
      · refine Finset.sup'_le Finset.univ_nonempty _ fun a _ ↦ ?_
        rw [hQ a]
        by_cases ha : a = πDag j s'
        · rw [ha, detActionVal_alphaAttackMDP_target]
        · rw [detActionVal_alphaAttackMDP_ne M πDag hαIcc hjlt s' ha]
          have hgap := hπ.stageGap_pos hjlt s'
          rw [stageGap_def] at hgap
          nlinarith [hα.1]
      · refine (Finset.le_sup' (fun a ↦ optActionVal (alphaAttackMDP M πDag α) j s' a)
            (Finset.mem_univ (πDag j s'))).trans_eq' ?_
        rw [hQ (πDag j s'), detActionVal_alphaAttackMDP_target]
    · have hle : M.horizon ≤ j := Nat.le_of_not_lt hjlt
      rw [optValue_of_le _ (by rw [alphaAttackMDP_horizon]; exact hle), detValue_of_le _ _ hle]

/-- Optimal $Q$-values in `alphaAttackMDP M πDag α` coincide with `detActionVal` under $\pi^\dag$
whenever `IsTargetPolicy M πDag` and `α ∈ Set.Ioc 0 1`. -/
theorem optActionVal_alphaAttackMDP_eq_detActionVal {M : EpisodicMDP S A} {πDag : DetPolicy S A}
    (hπ : IsTargetPolicy M πDag) {α : ℝ} (hα : α ∈ Set.Ioc 0 1) (h : ℕ) (s : S) (a : A) :
    optActionVal (alphaAttackMDP M πDag α) h s a =
      detActionVal (alphaAttackMDP M πDag α) πDag h s a := by
  by_cases hh : h < M.horizon
  · have hh' : h < (alphaAttackMDP M πDag α).horizon := by rw [alphaAttackMDP_horizon]; exact hh
    rw [optActionVal_of_lt _ hh', detActionVal_of_lt _ _ hh', expectedNextVal_def,
      expectedNextVal_def]
    refine congrArg _ (Finset.sum_congr rfl fun s' _ ↦ ?_)
    rw [optValue_alphaAttackMDP_eq_detValue hπ hα (h + 1) s', detValue_alphaAttackMDP_target]
  · have hle : (alphaAttackMDP M πDag α).horizon ≤ h := by
      rw [alphaAttackMDP_horizon]; exact Nat.le_of_not_lt hh
    rw [optActionVal_of_le _ hle, detActionVal_of_le _ _ hle]

/-- Strict suboptimality of every non-target action $a \neq \pi_h^\dag(s)$ in
`alphaAttackMDP M πDag α` under `IsTargetPolicy M πDag` and `α ∈ Set.Ioc 0 1`. -/
theorem optActionVal_alphaAttackMDP_lt {M : EpisodicMDP S A} {πDag : DetPolicy S A}
    (hπ : IsTargetPolicy M πDag) {α : ℝ} (hα : α ∈ Set.Ioc 0 1) {h : ℕ} (hh : h < M.horizon)
    (s : S) {a : A} (ha : a ≠ πDag h s) :
    optActionVal (alphaAttackMDP M πDag α) h s a < optValue (alphaAttackMDP M πDag α) h s := by
  rw [optActionVal_alphaAttackMDP_eq_detActionVal hπ hα,
    optValue_alphaAttackMDP_eq_detValue hπ hα,
    detActionVal_alphaAttackMDP_ne M πDag ⟨hα.1.le, hα.2⟩ hh s ha]
  have hgap := hπ.stageGap_pos hh s
  rw [stageGap_def] at hgap
  nlinarith [hα.1]

/-- One-step advantage gap vanishes on target actions in `alphaAttackMDP M πDag α`. -/
theorem advantage_alphaAttackMDP_target (M : EpisodicMDP S A) (πDag : DetPolicy S A) (α : ℝ)
    (h : ℕ) (s : S) :
    detValue (alphaAttackMDP M πDag α) πDag h s -
      detActionVal (alphaAttackMDP M πDag α) πDag h s (πDag h s) = 0 := by
  rw [detActionVal_self, sub_self]

/-- On any non-target action $a \neq \pi_h^\dag(s)$, the one-step advantage gap in
`alphaAttackMDP M πDag α` equals `α * stageGap M πDag h s`. -/
theorem advantage_alphaAttackMDP_ne (M : EpisodicMDP S A) (πDag : DetPolicy S A) {α : ℝ}
    (hα : α ∈ Set.Icc 0 1) {h : ℕ} (hh : h < M.horizon) (s : S) {a : A} (ha : a ≠ πDag h s) :
    detValue (alphaAttackMDP M πDag α) πDag h s -
      detActionVal (alphaAttackMDP M πDag α) πDag h s a = α * stageGap M πDag h s := by
  rw [detValue_alphaAttackMDP_target, detActionVal_alphaAttackMDP_ne M πDag hα hh s ha,
    stageGap_def]
  ring

/-- Complete formula for the one-step advantage gap $\overline{\Delta}_h(s, a)$ in
`alphaAttackMDP M πDag α`. -/
theorem advantage_alphaAttackMDP_eq [DecidableEq A] (M : EpisodicMDP S A) (πDag : DetPolicy S A)
    {α : ℝ} (hα : α ∈ Set.Icc 0 1) {h : ℕ} (hh : h < M.horizon) (s : S) (a : A) :
    detValue (alphaAttackMDP M πDag α) πDag h s -
      detActionVal (alphaAttackMDP M πDag α) πDag h s a =
      if a = πDag h s then 0 else α * stageGap M πDag h s := by
  split_ifs with ha
  · rw [ha, advantage_alphaAttackMDP_target]
  · exact advantage_alphaAttackMDP_ne M πDag hα hh s ha

end Lemma1

/-! ### Repaired Lemma 3: Freedman Expectation-to-Realization Inequality -/

section RelationExpToReal

private lemma freedman_compensator_sq_ge {B R L : ℝ} (hB : 0 ≤ B) (hR : 0 ≤ R) (hL : 0 ≤ L) :
    let ε := 2 * Real.sqrt (B * R * L) + (2 / 3 : ℝ) * B * L
    2 * L * (B * R + B * ε / 3) ≤ ε ^ 2 := by
  intro ε
  have hsq : Real.sqrt (B * R * L) ^ 2 = B * R * L :=
    Real.sq_sqrt (mul_nonneg (mul_nonneg hB hR) hL)
  have hrem : 0 ≤ 2 * B * R * L + (4 / 3 : ℝ) * Real.sqrt (B * R * L) * B * L :=
    add_nonneg (by positivity) (mul_nonneg (mul_nonneg (by positivity) hB) hL)
  dsimp only [ε]
  nlinarith [hsq, hrem]

private lemma integrable_of_ae_mem_Icc {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {f : Ω → ℝ} {B : ℝ}
    (hf_meas : StronglyMeasurable[m] f) (hf_mem : ∀ᵐ ω ∂μ, f ω ∈ Set.Icc 0 B) :
    Integrable f μ := by
  refine Integrable.of_bound (hf_meas.mono hm).aestronglyMeasurable B ?_
  filter_upwards [hf_mem] with ω hω
  rw [Real.norm_of_nonneg hω.1]
  exact hω.2

private lemma integrable_sq_of_ae_mem_Icc {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {f : Ω → ℝ} {B : ℝ}
    (hf_meas : StronglyMeasurable[m] f) (hf_mem : ∀ᵐ ω ∂μ, f ω ∈ Set.Icc 0 B) :
    Integrable (fun ω ↦ f ω ^ 2) μ := by
  refine Integrable.of_bound ((hf_meas.mono hm).pow 2).aestronglyMeasurable (B ^ 2) ?_
  filter_upwards [hf_mem] with ω hω
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ hω.1 hω.2 2

private lemma condExp_sub_sq_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {A C : Ω → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hA_meas : StronglyMeasurable[mΩ] A) (hA_int : Integrable A μ)
    (hC_meas : StronglyMeasurable[m] C) (hA_mem : ∀ᵐ ω ∂μ, A ω ∈ Set.Icc 0 B)
    (hC_mem : ∀ᵐ ω ∂μ, C ω ∈ Set.Icc 0 B) (hCE : μ[A | m] =ᵐ[μ] C) :
    μ[fun ω ↦ (A ω - C ω) ^ 2 | m] ≤ᵐ[μ] fun ω ↦ B * C ω := by
  have hA2_int := integrable_sq_of_ae_mem_Icc (m := mΩ) le_rfl hA_meas hA_mem
  have hC2_int := integrable_sq_of_ae_mem_Icc hm hC_meas hC_mem
  have hCA_int : Integrable (fun ω ↦ C ω * A ω) μ := by
    refine Integrable.of_bound
      ((hC_meas.mono hm).mul hA_meas).aestronglyMeasurable (B ^ 2) ?_
    filter_upwards [hA_mem, hC_mem] with ω hAω hCω
    rw [Real.norm_of_nonneg (mul_nonneg hCω.1 hAω.1)]
    calc C ω * A ω ≤ B * B := mul_le_mul hCω.2 hAω.2 hAω.1 hB
      _ = B ^ 2 := (sq B).symm
  have h2CA_int : Integrable (fun ω ↦ 2 * (C ω * A ω)) μ := hCA_int.const_mul 2
  have hexp_eq : (fun ω ↦ (A ω - C ω) ^ 2) =
      (fun ω ↦ A ω ^ 2 - 2 * (C ω * A ω)) + fun ω ↦ C ω ^ 2 := by
    ext ω; simp only [Pi.add_apply]; ring
  have hce_add := condExp_add (hA2_int.sub h2CA_int) hC2_int m
  have hce_sub := condExp_sub hA2_int h2CA_int m
  have hce_sm2 := condExp_smul (μ := μ) (2 : ℝ) (fun ω ↦ C ω * A ω) m
  have hce_CA := condExp_mul_of_stronglyMeasurable_left hC_meas hCA_int hA_int
  have hce_C2 : μ[fun ω ↦ C ω ^ 2 | m] = fun ω ↦ C ω ^ 2 :=
    condExp_of_stronglyMeasurable hm (hC_meas.pow 2) hC2_int
  have hA2_mono : μ[fun ω ↦ A ω ^ 2 | m] ≤ᵐ[μ] μ[fun ω ↦ B * A ω | m] :=
    condExp_mono hA2_int (hA_int.const_mul B)
      (by filter_upwards [hA_mem] with ω hω; nlinarith [hω.1, hω.2])
  have hce_BA := condExp_smul (μ := μ) B A m
  filter_upwards [hce_add, hce_sub, hce_sm2, hce_CA, hA2_mono, hce_BA, hCE] with
    ω hadd hsub hsm2 hca ha2 hba hce
  have hadd' : μ[fun ω' ↦ (A ω' - C ω') ^ 2 | m] ω =
      μ[fun ω' ↦ A ω' ^ 2 - 2 * (C ω' * A ω') | m] ω + μ[fun ω' ↦ C ω' ^ 2 | m] ω := by
    rw [hexp_eq]; exact hadd
  have hsub' : μ[fun ω' ↦ A ω' ^ 2 - 2 * (C ω' * A ω') | m] ω =
      μ[fun ω' ↦ A ω' ^ 2 | m] ω - μ[fun ω' ↦ 2 * (C ω' * A ω') | m] ω := hsub
  simp only [Pi.smul_apply, smul_eq_mul] at hsm2 hba
  have hsm2' : μ[fun ω' ↦ 2 * (C ω' * A ω') | m] ω = 2 * μ[fun ω' ↦ C ω' * A ω' | m] ω := hsm2
  have hca' : μ[fun ω' ↦ C ω' * A ω' | m] ω = (C * μ[A | m]) ω := hca
  have hba' : μ[fun ω' ↦ B * A ω' | m] ω = B * μ[A | m] ω := hba
  rw [hadd', hsub', hsm2', hca', Pi.mul_apply, hce_C2, hce]
  have h1 : μ[fun ω' ↦ A ω' ^ 2 | m] ω ≤ B * C ω :=
    ha2.trans_eq (by rw [hba', hce])
  nlinarith [sq_nonneg (C ω)]

private def prefixMask {Ω : Type*} (K : ℕ) (C : ℕ → Ω → ℝ) (R : ℝ) (k : ℕ) (ω : Ω) : ℝ := by
  classical
  exact if k < K ∧ ∑ j ∈ Finset.range (k + 1), C j ω ≤ R then 1 else 0

private lemma prefixMask_mem {Ω : Type*} (K : ℕ) (C : ℕ → Ω → ℝ) (R : ℝ) (k : ℕ) (ω : Ω) :
    prefixMask K C R k ω = 0 ∨ prefixMask K C R k ω = 1 := by
  classical
  simp only [prefixMask]
  split_ifs <;> simp

private lemma prefixMask_nonneg {Ω : Type*} (K : ℕ) (C : ℕ → Ω → ℝ) (R : ℝ) (k : ℕ) (ω : Ω) :
    0 ≤ prefixMask K C R k ω := by
  rcases prefixMask_mem K C R k ω with h | h <;> simp [h]

private lemma prefixMask_le_one {Ω : Type*} (K : ℕ) (C : ℕ → Ω → ℝ) (R : ℝ) (k : ℕ) (ω : Ω) :
    prefixMask K C R k ω ≤ 1 := by
  rcases prefixMask_mem K C R k ω with h | h <;> simp [h]

private lemma prefixMask_sq {Ω : Type*} (K : ℕ) (C : ℕ → Ω → ℝ) (R : ℝ) (k : ℕ) (ω : Ω) :
    prefixMask K C R k ω ^ 2 = prefixMask K C R k ω := by
  rcases prefixMask_mem K C R k ω with h | h <;> simp [h]

private lemma prefixMask_eq_zero_of_le {Ω : Type*} {K : ℕ} (C : ℕ → Ω → ℝ) (R : ℝ) {k : ℕ}
    (hk : K ≤ k) (ω : Ω) : prefixMask K C R k ω = 0 := by
  classical
  simp [prefixMask, not_lt.mpr hk]

private lemma prefixMask_eq_one_of_sum_le {Ω : Type*} {K : ℕ} {C : ℕ → Ω → ℝ} {R : ℝ} {ω : Ω}
    (hC : ∀ j < K, 0 ≤ C j ω) (hsum : ∑ j ∈ Finset.range K, C j ω ≤ R)
    {k : ℕ} (hk : k < K) : prefixMask K C R k ω = 1 := by
  classical
  have hsub : ∑ j ∈ Finset.range (k + 1), C j ω ≤ ∑ j ∈ Finset.range K, C j ω :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_of_lt hk))
      fun j hj _ ↦ hC j (Finset.mem_range.mp hj)
  simp [prefixMask, hk, hsub.trans hsum]

private lemma sum_prefixMask_mul_le {Ω : Type*} (K : ℕ) {C : ℕ → Ω → ℝ} {R : ℝ} (hR : 0 ≤ R)
    {ω : Ω} (hC : ∀ j < K, 0 ≤ C j ω) (n : ℕ) :
    ∑ k ∈ Finset.range n, prefixMask K C R k ω * C k ω ≤ R := by
  classical
  let S := (Finset.range n).filter (fun k ↦ k < K ∧ ∑ j ∈ Finset.range (k + 1), C j ω ≤ R)
  have heq : ∑ k ∈ Finset.range n, prefixMask K C R k ω * C k ω = ∑ k ∈ S, C k ω := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [prefixMask]
    split_ifs <;> simp
  rw [heq]
  by_cases hS : S.Nonempty
  · let m := S.max' hS
    have hm_spec := (Finset.mem_filter.mp (S.max'_mem hS)).2
    have hsub : S ⊆ Finset.range (m + 1) := fun k hk ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (S.le_max' k hk))
    have hle : ∑ k ∈ S, C k ω ≤ ∑ k ∈ Finset.range (m + 1), C k ω :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun j hj _ ↦
        hC j (Nat.lt_of_lt_of_le (Finset.mem_range.mp hj) hm_spec.1)
    exact hle.trans hm_spec.2
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.sum_empty]
    exact hR

private lemma stronglyMeasurable_prefixMask {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {K : ℕ} {C : ℕ → Ω → ℝ} (R : ℝ)
    (hC_meas : ∀ k < K, StronglyMeasurable[ℱ k] (C k)) (k : ℕ) :
    StronglyMeasurable[ℱ k] (prefixMask K C R k) := by
  classical
  by_cases hk : k < K
  · have hsum_sm : StronglyMeasurable[ℱ k] (fun ω ↦ ∑ j ∈ Finset.range (k + 1), C j ω) :=
      Finset.stronglyMeasurable_fun_sum _ fun j hj ↦
        (hC_meas j ((Finset.mem_range.mp hj).trans_le hk)).mono
          (ℱ.mono (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
    have hset : MeasurableSet[ℱ k] {ω | k < K ∧ ∑ j ∈ Finset.range (k + 1), C j ω ≤ R} := by
      have heq : {ω | k < K ∧ ∑ j ∈ Finset.range (k + 1), C j ω ≤ R} =
          {ω | ∑ j ∈ Finset.range (k + 1), C j ω ≤ R} := by ext ω; simp [hk]
      rw [heq]
      exact measurableSet_le hsum_sm.measurable measurable_const
    have hind : prefixMask K C R k =
        {ω | k < K ∧ ∑ j ∈ Finset.range (k + 1), C j ω ≤ R}.indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω
      simp only [prefixMask, Set.indicator_apply, Set.mem_ofPred_eq]
    rw [hind]
    exact stronglyMeasurable_const.indicator hset
  · have h0 : prefixMask K C R k = fun _ ↦ 0 :=
      funext (prefixMask_eq_zero_of_le C R (not_lt.mp hk))
    rw [h0]
    exact stronglyMeasurable_const

private lemma relationExpToReal_zero_B {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {K : ℕ} {A C : ℕ → Ω → ℝ} {R p : ℝ} (hp : p ∈ Set.Ioo 0 1)
    (hA_mem : ∀ k < K, ∀ᵐ ω ∂μ, A k ω ∈ Set.Icc 0 (0 : ℝ))
    (hC_nonneg : ∀ k < K, ∀ᵐ ω ∂μ, 0 ≤ C k ω) :
    μ.real {ω | ∑ k ∈ Finset.range K, C k ω ≤ R ∧
      ∑ k ∈ Finset.range K, C k ω +
        2 * Real.sqrt (0 * R * Real.log (1 / p)) + (2 / 3 : ℝ) * 0 * Real.log (1 / p) <
        ∑ k ∈ Finset.range K, A k ω} ≤ p := by
  have hA0 : ∀ᵐ ω ∂μ, ∀ k ∈ Finset.range K, A k ω = 0 :=
    (ae_ball_iff (Finset.countable_toSet _)).mpr fun k hk ↦ by
      filter_upwards [hA_mem k (Finset.mem_range.mp hk)] with ω hω
      exact le_antisymm hω.2 hω.1
  have hC0 : ∀ᵐ ω ∂μ, ∀ k ∈ Finset.range K, 0 ≤ C k ω :=
    (ae_ball_iff (Finset.countable_toSet _)).mpr fun k hk ↦ hC_nonneg k (Finset.mem_range.mp hk)
  have hnull : μ {ω | ∑ k ∈ Finset.range K, C k ω ≤ R ∧
      ∑ k ∈ Finset.range K, C k ω +
        2 * Real.sqrt (0 * R * Real.log (1 / p)) + (2 / 3 : ℝ) * 0 * Real.log (1 / p) <
        ∑ k ∈ Finset.range K, A k ω} = 0 := by
    refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp (hA0.and hC0))
    rintro ⟨hAω, hCω⟩
    have hsA : ∑ k ∈ Finset.range K, A k ω = 0 := Finset.sum_eq_zero hAω
    have hsC : 0 ≤ ∑ k ∈ Finset.range K, C k ω := Finset.sum_nonneg hCω
    simp only [Set.mem_ofPred_eq, zero_mul, Real.sqrt_zero, mul_zero, add_zero, hsA] at hω
    linarith [hω.2]
  rw [measureReal_def, hnull, ENNReal.toReal_zero]
  exact hp.1.le

private lemma relationExpToReal_zero_R {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {K : ℕ} {A C : ℕ → Ω → ℝ} {B p : ℝ}
    (hB : 0 ≤ B) (hp : p ∈ Set.Ioo 0 1)
    (hA_meas : ∀ k < K, StronglyMeasurable[ℱ (k + 1)] (A k))
    (hC_meas : ∀ k < K, StronglyMeasurable[ℱ k] (C k))
    (hA_mem : ∀ k < K, ∀ᵐ ω ∂μ, A k ω ∈ Set.Icc 0 B)
    (hC_nonneg : ∀ k < K, ∀ᵐ ω ∂μ, 0 ≤ C k ω)
    (hCE : ∀ k < K, μ[A k | ℱ k] =ᵐ[μ] C k) :
    μ.real {ω | ∑ k ∈ Finset.range K, C k ω ≤ 0 ∧
      ∑ k ∈ Finset.range K, C k ω +
        2 * Real.sqrt (B * 0 * Real.log (1 / p)) + (2 / 3 : ℝ) * B * Real.log (1 / p) <
        ∑ k ∈ Finset.range K, A k ω} ≤ p := by
  have hL : 0 ≤ Real.log (1 / p) := Real.log_nonneg (by rw [one_le_div hp.1]; exact hp.2.le)
  have hC0 : ∀ᵐ ω ∂μ, ∀ k ∈ Finset.range K, 0 ≤ C k ω :=
    (ae_ball_iff (Finset.countable_toSet _)).mpr fun k hk ↦ hC_nonneg k (Finset.mem_range.mp hk)
  have hA0_on : ∀ k ∈ Finset.range K,
      ∀ᵐ ω ∂μ, ∑ j ∈ Finset.range (k + 1), C j ω ≤ 0 → A k ω = 0 := fun k hk ↦ by
    have hkK : k < K := Finset.mem_range.mp hk
    let E : Set Ω := {ω | ∑ j ∈ Finset.range (k + 1), C j ω ≤ 0}
    have hsum_sm : StronglyMeasurable[ℱ k] (fun ω ↦ ∑ j ∈ Finset.range (k + 1), C j ω) :=
      Finset.stronglyMeasurable_fun_sum _ fun j hj ↦
        (hC_meas j ((Finset.mem_range.mp hj).trans_le hkK)).mono
          (ℱ.mono (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
    have hE_Fk : MeasurableSet[ℱ k] E := measurableSet_le hsum_sm.measurable measurable_const
    have hE_top : MeasurableSet E := ℱ.le k E hE_Fk
    have hA_int := integrable_of_ae_mem_Icc (ℱ.le (k + 1)) (hA_meas k hkK) (hA_mem k hkK)
    have hset : ∫ ω in E, A k ω ∂μ = ∫ ω in E, C k ω ∂μ := by
      rw [← setIntegral_condExp (ℱ.le k) hA_int hE_Fk]
      exact setIntegral_congr_ae hE_top (by filter_upwards [hCE k hkK] with ω hω _; exact hω)
    have hC_int_on : ∫ ω in E, C k ω ∂μ = 0 := by
      refine integral_eq_zero_of_ae ((ae_restrict_iff' hE_top).mpr ?_)
      filter_upwards [hC0] with ω hCω hωE
      have hsum_other : 0 ≤ ∑ j ∈ Finset.range k, C j ω :=
        Finset.sum_nonneg fun j hj ↦
          hCω j (Finset.mem_range.mpr ((Finset.mem_range.mp hj).trans hkK))
      have hsplit : ∑ j ∈ Finset.range (k + 1), C j ω =
          (∑ j ∈ Finset.range k, C j ω) + C k ω := Finset.sum_range_succ _ _
      simp only [E, Set.mem_ofPred_eq, hsplit] at hωE
      simp only [Pi.zero_apply]
      exact le_antisymm (by linarith) (hCω k hk)
    exact (ae_restrict_iff' hE_top).mp ((integral_eq_zero_iff_of_nonneg_ae
      (ae_restrict_of_ae (by filter_upwards [hA_mem k hkK] with ω hω; exact hω.1))
      hA_int.integrableOn).mp (hset.trans hC_int_on))
  have hall_on : ∀ᵐ ω ∂μ, (∀ k ∈ Finset.range K,
      ∑ j ∈ Finset.range (k + 1), C j ω ≤ 0 → A k ω = 0) ∧
      (∀ k ∈ Finset.range K, 0 ≤ C k ω) :=
    ((ae_ball_iff (Finset.countable_toSet _)).mpr hA0_on).and hC0
  have hnull : μ {ω | ∑ k ∈ Finset.range K, C k ω ≤ 0 ∧
      ∑ k ∈ Finset.range K, C k ω +
        2 * Real.sqrt (B * 0 * Real.log (1 / p)) + (2 / 3 : ℝ) * B * Real.log (1 / p) <
        ∑ k ∈ Finset.range K, A k ω} = 0 := by
    refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hall_on)
    rintro ⟨hA_on, hCω⟩
    have hsumA : ∑ k ∈ Finset.range K, A k ω = 0 := Finset.sum_eq_zero fun k hk ↦
      hA_on k hk ((Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (Nat.succ_le_of_lt (Finset.mem_range.mp hk)))
        fun j hj _ ↦ hCω j hj).trans hω.1)
    have hsumC : 0 ≤ ∑ k ∈ Finset.range K, C k ω := Finset.sum_nonneg hCω
    have hlin : 0 ≤ (2 / 3 : ℝ) * B * Real.log (1 / p) := by positivity
    simp only [Set.mem_ofPred_eq, mul_zero, zero_mul, Real.sqrt_zero, add_zero, hsumA] at hω
    linarith [hω.2]
  rw [measureReal_def, hnull, ENNReal.toReal_zero]
  exact hp.1.le

/-- **Repaired Lemma 3 (`lem:RelationExp2Real`)**: for `ℱ`-adapted nonnegative `C k` and
`ℱ (k + 1)`-adapted `A k ∈ [0, B]` with `μ[A k | ℱ k] =ᵐ[μ] C k`, on the event
`∑ k < K, C k ≤ R` the sum `∑ k < K, A k` exceeds `∑ k < K, C k` by more than
`2 * √(B * R * log(1 / p)) + (2 / 3) * B * log(1 / p)` with probability at most `p`. -/
theorem relationExpToReal {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {K : ℕ} {A C : ℕ → Ω → ℝ}
    {B R p : ℝ} (hB : 0 ≤ B) (hR : 0 ≤ R) (hp : p ∈ Set.Ioo 0 1)
    (hA_meas : ∀ k < K, StronglyMeasurable[ℱ (k + 1)] (A k))
    (hC_meas : ∀ k < K, StronglyMeasurable[ℱ k] (C k))
    (hA_mem : ∀ k < K, ∀ᵐ ω ∂μ, A k ω ∈ Set.Icc 0 B)
    (hC_nonneg : ∀ k < K, ∀ᵐ ω ∂μ, 0 ≤ C k ω)
    (hCE : ∀ k < K, μ[A k | ℱ k] =ᵐ[μ] C k) :
    μ.real {ω | ∑ k ∈ Finset.range K, C k ω ≤ R ∧
      ∑ k ∈ Finset.range K, C k ω +
        2 * Real.sqrt (B * R * Real.log (1 / p)) + (2 / 3 : ℝ) * B * Real.log (1 / p) <
        ∑ k ∈ Finset.range K, A k ω} ≤ p := by
  rcases eq_or_lt_of_le hB with rfl | hB_pos
  · exact relationExpToReal_zero_B hp hA_mem hC_nonneg
  rcases eq_or_lt_of_le hR with rfl | hR_pos
  · exact relationExpToReal_zero_R hB_pos.le hp hA_meas hC_meas hA_mem hC_nonneg hCE
  let L : ℝ := Real.log (1 / p)
  have hL_pos : 0 < L := Real.log_pos (by rw [one_lt_div hp.1]; exact hp.2)
  let ε : ℝ := 2 * Real.sqrt (B * R * L) + (2 / 3 : ℝ) * B * L
  have hε_nn : 0 ≤ ε := by positivity
  let G : ℕ → Ω → ℝ := prefixMask K C R
  let X : ℕ → Ω → ℝ := fun n ω ↦ ∑ k ∈ Finset.range n, G k ω * (A k ω - C k ω)
  have hA_int : ∀ k < K, Integrable (A k) μ := fun k hk ↦
    integrable_of_ae_mem_Icc (ℱ.le (k + 1)) (hA_meas k hk) (hA_mem k hk)
  have hC_mem : ∀ k < K, ∀ᵐ ω ∂μ, C k ω ∈ Set.Icc 0 B := fun k hk ↦ by
    have hle : μ[A k | ℱ k] ≤ᵐ[μ] fun _ ↦ B := by
      rw [← condExp_const (ℱ.le k) B (μ := μ)]
      exact condExp_mono (hA_int k hk) (integrable_const B)
        (by filter_upwards [hA_mem k hk] with ω hω; exact hω.2)
    filter_upwards [hC_nonneg k hk, hCE k hk, hle] with ω h0 hce hb
    exact ⟨h0, hce.symm ▸ hb⟩
  have hC_int : ∀ k < K, Integrable (C k) μ := fun k hk ↦
    integrable_of_ae_mem_Icc (ℱ.le k) (hC_meas k hk) (hC_mem k hk)
  have hadp : StronglyAdapted ℱ X := fun n ↦ by
    have hsum : X n = ∑ k ∈ Finset.range n, fun ω ↦ G k ω * (A k ω - C k ω) := by
      ext ω; simp [X]
    rw [hsum]
    refine Finset.stronglyMeasurable_sum _ fun k hk ↦ ?_
    have hkn : k < n := Finset.mem_range.mp hk
    by_cases hkK : k < K
    · exact ((stronglyMeasurable_prefixMask R hC_meas k).mono (ℱ.mono hkn.le)).mul
        (((hA_meas k hkK).mono (ℱ.mono (Nat.succ_le_of_lt hkn))).sub
          ((hC_meas k hkK).mono (ℱ.mono hkn.le)))
    · have h0 : (fun ω ↦ G k ω * (A k ω - C k ω)) = fun _ ↦ 0 := by
        ext ω; simp [G, prefixMask_eq_zero_of_le C R (not_lt.mp hkK) ω]
      rw [h0]; exact stronglyMeasurable_const
  have hb_abs : ∀ k : ℕ, ∀ᵐ ω ∂μ, |X (k + 1) ω - X k ω| ≤ B := fun k ↦ by
    have hdiff : ∀ ω, X (k + 1) ω - X k ω = G k ω * (A k ω - C k ω) := fun ω ↦ by
      simp [X, Finset.sum_range_succ]
    by_cases hkK : k < K
    · filter_upwards [hA_mem k hkK, hC_mem k hkK] with ω hAω hCω
      rw [hdiff ω, abs_mul, abs_of_nonneg (prefixMask_nonneg K C R k ω)]
      have hsub : |A k ω - C k ω| ≤ B := abs_le.mpr ⟨by linarith [hAω.1, hCω.2],
        by linarith [hAω.2, hCω.1]⟩
      calc prefixMask K C R k ω * |A k ω - C k ω|
          ≤ 1 * B := mul_le_mul (prefixMask_le_one K C R k ω) hsub (abs_nonneg _) zero_le_one
        _ = B := one_mul B
    · exact ae_of_all _ fun ω ↦ by
        rw [hdiff ω, show G k ω = 0 from prefixMask_eq_zero_of_le C R (not_lt.mp hkK) ω,
          zero_mul, abs_zero]
        exact hB_pos.le
  have hb : ∀ k : ℕ, ∀ᵐ ω ∂μ, X (k + 1) ω - X k ω ≤ B := fun k ↦ by
    filter_upwards [hb_abs k] with ω hω using (le_abs_self _).trans hω
  have hX0 : X 0 =ᵐ[μ] 0 := ae_of_all _ fun ω ↦ by simp [X]
  have hL2 : ∀ n, MemLp (X n) 2 μ := fun n ↦ by
    have hbdd : ∀ m, ∀ᵐ ω ∂μ, |X m ω| ≤ m * B := fun m ↦ by
      induction m with
      | zero => filter_upwards [hX0] with ω hω; simp [hω]
      | succ k ih =>
        filter_upwards [ih, hb_abs k] with ω h1 h2
        have htri : |X (k + 1) ω| ≤ |X k ω| + |X (k + 1) ω - X k ω| := by
          simpa only [add_sub_cancel] using abs_add_le (X k ω) (X (k + 1) ω - X k ω)
        push_cast; linarith
    refine MemLp.of_bound ((hadp n).mono (ℱ.le n)).aestronglyMeasurable (n * B) ?_
    filter_upwards [hbdd n] with ω hω
    simpa only [Real.norm_eq_abs] using hω
  have hintX : ∀ n, Integrable (X n) μ := fun n ↦ (hL2 n).integrable one_le_two
  have hsup : Supermartingale X ℱ μ := by
    refine supermartingale_nat hadp hintX fun k ↦ ?_
    have hfn : X (k + 1) = X k + fun ω ↦ G k ω * (A k ω - C k ω) := by
      ext ω; simp [X, Finset.sum_range_succ]
    rw [hfn]
    have hint_inc : Integrable (fun ω ↦ G k ω * (A k ω - C k ω)) μ := by
      have hsub : (fun ω ↦ G k ω * (A k ω - C k ω)) = X (k + 1) - X k := by
        ext ω; simp [X, Finset.sum_range_succ]
      rw [hsub]; exact (hintX (k + 1)).sub (hintX k)
    have hadd := condExp_add (hintX k) hint_inc (ℱ k)
    have hXk : μ[X k | ℱ k] = X k := condExp_of_stronglyMeasurable (ℱ.le k) (hadp k) (hintX k)
    have hinc_ce : μ[fun ω ↦ G k ω * (A k ω - C k ω) | ℱ k] =ᵐ[μ] 0 := by
      by_cases hkK : k < K
      · have hG_sm : StronglyMeasurable[ℱ k] (G k) := stronglyMeasurable_prefixMask R hC_meas k
        have hint_inc' : Integrable (G k * (A k - C k)) μ := hint_inc
        have hpull := condExp_mul_of_stronglyMeasurable_left hG_sm hint_inc'
          ((hA_int k hkK).sub (hC_int k hkK))
        have hsub := condExp_sub (hA_int k hkK) (hC_int k hkK) (ℱ k)
        have hCk : μ[C k | ℱ k] = C k :=
          condExp_of_stronglyMeasurable (ℱ.le k) (hC_meas k hkK) (hC_int k hkK)
        filter_upwards [hpull, hsub, hCE k hkK] with ω hp hs hce
        change μ[G k * (A k - C k) | ℱ k] ω = (0 : Ω → ℝ) ω
        rw [Pi.zero_apply, hp, Pi.mul_apply, hs, Pi.sub_apply, hCk, hce, sub_self, mul_zero]
      · have h0 : (fun ω ↦ G k ω * (A k ω - C k ω)) = 0 := by
          ext ω; simp [G, prefixMask_eq_zero_of_le C R (not_lt.mp hkK) ω]
        rw [h0, condExp_zero]
    filter_upwards [hadd, hinc_ce] with ω ha hi
    rw [ha, Pi.add_apply, hXk, hi, Pi.zero_apply, add_zero]
  have hqv_step : ∀ k : ℕ,
      μ[fun ω' ↦ ‖X (k + 1) ω' - X k ω'‖ ^ 2 | ℱ k] ≤ᵐ[μ]
        fun ω ↦ G k ω * (B * C k ω) := fun k ↦ by
    by_cases hkK : k < K
    · have hG_sm : StronglyMeasurable[ℱ k] (G k) := stronglyMeasurable_prefixMask R hC_meas k
      have hsq_eq : (fun ω' ↦ ‖X (k + 1) ω' - X k ω'‖ ^ 2) =
          G k * fun ω' ↦ (A k ω' - C k ω') ^ 2 := by
        ext ω'
        simp only [X, G, Finset.sum_range_succ, add_sub_cancel_left, Real.norm_eq_abs, sq_abs,
          mul_pow, Pi.mul_apply, prefixMask_sq]
      have hAC2_int : Integrable (fun ω' ↦ (A k ω' - C k ω') ^ 2) μ := by
        refine Integrable.of_bound
          ((((hA_meas k hkK).mono (ℱ.le (k + 1))).sub
            ((hC_meas k hkK).mono (ℱ.le k))).pow 2).aestronglyMeasurable (B ^ 2) ?_
        filter_upwards [hA_mem k hkK, hC_mem k hkK] with ω hAω hCω
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        have habs : |A k ω - C k ω| ≤ B := abs_le.mpr ⟨by linarith [hAω.1, hCω.2],
          by linarith [hAω.2, hCω.1]⟩
        exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      have hGAC2_int : Integrable (G k * fun ω' ↦ (A k ω' - C k ω') ^ 2) μ := by
        rw [← hsq_eq]; exact (((hL2 (k + 1)).sub (hL2 k)).integrable_norm_pow (by norm_num))
      have hpull := condExp_mul_of_stronglyMeasurable_left hG_sm hGAC2_int hAC2_int
      have hvar := condExp_sub_sq_le (ℱ.le k) hB_pos.le
        ((hA_meas k hkK).mono (ℱ.le (k + 1))) (hA_int k hkK) (hC_meas k hkK)
        (hA_mem k hkK) (hC_mem k hkK) (hCE k hkK)
      rw [hsq_eq]
      filter_upwards [hpull, hvar] with ω hp hv
      rw [hp, Pi.mul_apply]
      exact mul_le_mul_of_nonneg_left hv (prefixMask_nonneg K C R k ω)
    · have h0 : (fun ω' ↦ ‖X (k + 1) ω' - X k ω'‖ ^ 2) = 0 := by
        ext ω'
        simp [X, Finset.sum_range_succ, G, prefixMask_eq_zero_of_le C R (not_lt.mp hkK) ω']
      rw [h0, condExp_zero]
      exact ae_of_all _ fun ω ↦ by simp [G, prefixMask_eq_zero_of_le C R (not_lt.mp hkK) ω]
  have hC0_all : ∀ᵐ ω ∂μ, ∀ k ∈ Finset.range K, 0 ≤ C k ω :=
    (ae_ball_iff (Finset.countable_toSet _)).mpr fun k hk ↦ hC_nonneg k (Finset.mem_range.mp hk)
  have hqv_K : ∀ᵐ ω ∂μ, predictableQuadVariation X ℱ μ K ω ≤ B * R := by
    have hqv_ball : ∀ᵐ ω ∂μ, ∀ k ∈ Finset.range K,
        μ[fun ω' ↦ ‖X (k + 1) ω' - X k ω'‖ ^ 2 | ℱ k] ω ≤ G k ω * (B * C k ω) :=
      (ae_ball_iff (Finset.countable_toSet _)).mpr fun k _ ↦ hqv_step k
    filter_upwards [hC0_all, hqv_ball] with ω hCω hqvω
    rw [predictableQuadVariation_def]
    calc ∑ k ∈ Finset.range K, μ[fun ω' ↦ ‖X (k + 1) ω' - X k ω'‖ ^ 2 | ℱ k] ω
        ≤ ∑ k ∈ Finset.range K, G k ω * (B * C k ω) := Finset.sum_le_sum hqvω
      _ = B * ∑ k ∈ Finset.range K, G k ω * C k ω := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ ≤ B * R := mul_le_mul_of_nonneg_left
          (sum_prefixMask_mul_le K hR_pos.le (fun j hj ↦ hCω j (Finset.mem_range.mpr hj)) K)
          hB_pos.le
  let E_target := {ω | ∑ k ∈ Finset.range K, C k ω ≤ R ∧
    ∑ k ∈ Finset.range K, C k ω +
      2 * Real.sqrt (B * R * L) + (2 / 3 : ℝ) * B * L < ∑ k ∈ Finset.range K, A k ω}
  let E_good := {ω | (∀ k ∈ Finset.range K, 0 ≤ C k ω) ∧
    predictableQuadVariation X ℱ μ K ω ≤ B * R}
  have hnull : μ.real E_goodᶜ = 0 := by
    rw [measureReal_eq_zero_iff]; exact ae_iff.mp (hC0_all.and hqv_K)
  have hsub : E_target ⊆
      {ω | ∃ n : ℕ, ε ≤ X n ω ∧ predictableQuadVariation X ℱ μ n ω ≤ B * R} ∪ E_goodᶜ := by
    intro ω hω
    by_cases hg : ω ∈ E_good
    · left
      refine ⟨K, ?_, hg.2⟩
      have hXK : X K ω = ∑ k ∈ Finset.range K, A k ω - ∑ k ∈ Finset.range K, C k ω := by
        simp only [X, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        dsimp only [G]
        rw [prefixMask_eq_one_of_sum_le (fun j hj ↦ hg.1 j (Finset.mem_range.mpr hj))
          hω.1 (Finset.mem_range.mp hk), one_mul]
      rw [hXK]
      dsimp only [E_target, Set.mem_ofPred_eq] at hω
      dsimp only [ε]; linarith [hω.2]
    · exact Or.inr hg
  have hfreed := hsup.measureReal_exists_ge_and_predictableQuadVariation_le hX0 hL2 hB_pos.le hb
    hε_nn (mul_pos hB_pos hR_pos)
  have hexp_le : Real.exp (-ε ^ 2 / (2 * (B * R + B * ε / 3))) ≤ p := by
    have hcomp := freedman_compensator_sq_ge hB_pos.le hR_pos.le hL_pos.le
    have hden : 0 < 2 * (B * R + B * ε / 3) := by positivity
    have hfrac : -ε ^ 2 / (2 * (B * R + B * ε / 3)) ≤ -L := by
      rw [neg_div, neg_le_neg_iff, le_div_iff₀ hden]
      calc L * (2 * (B * R + B * ε / 3)) = 2 * L * (B * R + B * ε / 3) := by ring
        _ ≤ ε ^ 2 := hcomp
    exact (Real.exp_le_exp.mpr hfrac).trans_eq (by simp [L, Real.log_inv, Real.exp_log hp.1])
  calc μ.real E_target
      ≤ μ.real ({ω | ∃ n : ℕ, ε ≤ X n ω ∧ predictableQuadVariation X ℱ μ n ω ≤ B * R} ∪
          E_goodᶜ) := measureReal_mono hsub
    _ ≤ μ.real {ω | ∃ n : ℕ, ε ≤ X n ω ∧ predictableQuadVariation X ℱ μ n ω ≤ B * R} +
          μ.real E_goodᶜ := measureReal_union_le _ _
    _ = μ.real {ω | ∃ n : ℕ, ε ≤ X n ω ∧ predictableQuadVariation X ℱ μ n ω ≤ B * R} := by
        rw [hnull, add_zero]
    _ ≤ Real.exp (-ε ^ 2 / (2 * (B * R + B * ε / 3))) := hfreed
    _ ≤ p := hexp_le

/-- Coarsened version of `relationExpToReal` for `1 ≤ B`, replacing `2 * √(B * R * log(1 / p))`
by the looser upper bound `2 * B * √(log(1 / p) * R)`. -/
theorem relationExpToReal_of_one_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {K : ℕ} {A C : ℕ → Ω → ℝ}
    {B R p : ℝ} (hB : 1 ≤ B) (hR : 0 ≤ R) (hp : p ∈ Set.Ioo 0 1)
    (hA_meas : ∀ k < K, StronglyMeasurable[ℱ (k + 1)] (A k))
    (hC_meas : ∀ k < K, StronglyMeasurable[ℱ k] (C k))
    (hA_mem : ∀ k < K, ∀ᵐ ω ∂μ, A k ω ∈ Set.Icc 0 B)
    (hC_nonneg : ∀ k < K, ∀ᵐ ω ∂μ, 0 ≤ C k ω)
    (hCE : ∀ k < K, μ[A k | ℱ k] =ᵐ[μ] C k) :
    μ.real {ω | ∑ k ∈ Finset.range K, C k ω ≤ R ∧
      ∑ k ∈ Finset.range K, C k ω +
        2 * B * Real.sqrt (Real.log (1 / p) * R) + (2 / 3 : ℝ) * B * Real.log (1 / p) <
        ∑ k ∈ Finset.range K, A k ω} ≤ p := by
  have hB0 : 0 ≤ B := by linarith
  have hsqrt : Real.sqrt (B * R * Real.log (1 / p)) ≤ B * Real.sqrt (Real.log (1 / p) * R) := by
    rw [show B * R * Real.log (1 / p) = B * (Real.log (1 / p) * R) by ring, Real.sqrt_mul hB0]
    exact mul_le_mul_of_nonneg_right
      ((Real.sqrt_le_sqrt (by nlinarith)).trans_eq (Real.sqrt_sq hB0)) (Real.sqrt_nonneg _)
  have hsub : {ω | ∑ k ∈ Finset.range K, C k ω ≤ R ∧
      ∑ k ∈ Finset.range K, C k ω +
        2 * B * Real.sqrt (Real.log (1 / p) * R) + (2 / 3 : ℝ) * B * Real.log (1 / p) <
        ∑ k ∈ Finset.range K, A k ω} ⊆
      {ω | ∑ k ∈ Finset.range K, C k ω ≤ R ∧
        ∑ k ∈ Finset.range K, C k ω +
          2 * Real.sqrt (B * R * Real.log (1 / p)) + (2 / 3 : ℝ) * B * Real.log (1 / p) <
          ∑ k ∈ Finset.range K, A k ω} := fun _ ⟨h1, h2⟩ ↦ ⟨h1, by linarith⟩
  exact (measureReal_mono hsub).trans
    (relationExpToReal hB0 hR hp hA_meas hC_meas hA_mem hC_nonneg hCE)

/-- Specialization of `relationExpToReal_of_one_le` to `B = (H : ℝ) ^ 2` with `0 < H`. -/
theorem relationExpToReal_horizonSq {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {H K : ℕ} (hH : 0 < H)
    {A C : ℕ → Ω → ℝ} {R p : ℝ} (hR : 0 ≤ R) (hp : p ∈ Set.Ioo 0 1)
    (hA_meas : ∀ k < K, StronglyMeasurable[ℱ (k + 1)] (A k))
    (hC_meas : ∀ k < K, StronglyMeasurable[ℱ k] (C k))
    (hA_mem : ∀ k < K, ∀ᵐ ω ∂μ, A k ω ∈ Set.Icc 0 ((H : ℝ) ^ 2))
    (hC_nonneg : ∀ k < K, ∀ᵐ ω ∂μ, 0 ≤ C k ω)
    (hCE : ∀ k < K, μ[A k | ℱ k] =ᵐ[μ] C k) :
    μ.real {ω | ∑ k ∈ Finset.range K, C k ω ≤ R ∧
      ∑ k ∈ Finset.range K, C k ω +
        2 * (H : ℝ) ^ 2 * Real.sqrt (Real.log (1 / p) * R) +
        (2 / 3 : ℝ) * (H : ℝ) ^ 2 * Real.log (1 / p) <
        ∑ k ∈ Finset.range K, A k ω} ≤ p := by
  have h1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  exact relationExpToReal_of_one_le (by nlinarith) hR hp hA_meas hC_meas hA_mem hC_nonneg hCE

end RelationExpToReal

/-! ### Theorem 1: White-Box $\alpha$-Portion Attack Cost and Loss Bounds -/

section WhiteBoxTheorem1

namespace IsAlphaPortionAttack

variable {Ω S A : Type*} [Fintype S] [Fintype A] [Nonempty A] {mΩ : MeasurableSpace Ω}
  {M : EpisodicMDP S A} {πDag : DetPolicy S A} {α : ℝ} {μ : Measure Ω}
  {ℱ : Filtration ℕ mΩ} {K : ℕ} {tr : EpisodicRollout Ω S A}

/-- Pointwise sample-path bound $\mathrm{Cost}(K, H) \le \mathrm{Loss}(K, H)$ for any white-box
$\alpha$-portion attack. -/
theorem attackCost_le_attackLoss (hatt : IsAlphaPortionAttack M πDag α μ ℱ K tr) (ω : Ω) :
    attackCost tr K M.horizon ω ≤ attackLoss tr πDag K M.horizon ω :=
  attackCost_le_attackLoss_of_noTargetAttack tr πDag
    fun k hk h hh ↦ hatt.no_target_attack k hk h hh ω

omit [Nonempty A] in
private lemma integrable_attackCost [IsProbabilityMeasure μ]
    (hM : IsPoisonedExecution M μ ℱ K tr) :
    Integrable (attackCost tr K M.horizon) μ := by
  classical
  have hsm : StronglyMeasurable (attackCost tr K M.horizon) := by
    have heq : attackCost tr K M.horizon = ∑ k ∈ Finset.range K, ∑ h ∈ Finset.range M.horizon,
        fun ω ↦ if tr.envAct k h ω ≠ tr.agentAct k h ω then (1 : ℝ) else 0 := by
      ext ω; simp only [Finset.sum_apply]; exact attackCost_def tr K M.horizon ω
    rw [heq]
    refine Finset.stronglyMeasurable_sum _ fun k hk ↦
      Finset.stronglyMeasurable_sum _ fun h hh ↦ ?_
    have hkK := Finset.mem_range.mp hk
    have hhH := Finset.mem_range.mp hh
    exact (stronglyMeasurable_comp₂_of_finite
      (fun a ↦ ℱ.mono (agentIdx_le_actIdx M.horizon k h) _ (hM.agentAct_meas k hkK h hhH a))
      (fun ã ↦ hM.envAct_meas k hkK h hhH ã)
      (fun a ã ↦ if ã ≠ a then (1 : ℝ) else 0)).mono (ℱ.le _)
  refine Integrable.of_bound hsm.aestronglyMeasurable ((K : ℝ) * (M.horizon : ℝ))
    (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (attackCost_nonneg tr K M.horizon ω), attackCost_def]
  calc ∑ _ ∈ Finset.range K, ∑ _ ∈ Finset.range M.horizon,
        (if tr.envAct _ _ ω ≠ tr.agentAct _ _ ω then (1 : ℝ) else 0)
      ≤ ∑ _ ∈ Finset.range K, ∑ _ ∈ Finset.range M.horizon, (1 : ℝ) :=
        Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> norm_num
    _ = (K : ℝ) * (M.horizon : ℝ) := by simp

omit [Nonempty A] in
private lemma integrable_attackLoss [IsProbabilityMeasure μ]
    (hM : IsPoisonedExecution M μ ℱ K tr) :
    Integrable (attackLoss tr πDag K M.horizon) μ := by
  classical
  have hsm : StronglyMeasurable (attackLoss tr πDag K M.horizon) := by
    have heq : attackLoss tr πDag K M.horizon = ∑ k ∈ Finset.range K,
        ∑ h ∈ Finset.range M.horizon,
          fun ω ↦ if tr.agentAct k h ω ≠ πDag h (tr.state k h ω) then (1 : ℝ) else 0 := by
      ext ω; simp only [Finset.sum_apply]; exact attackLoss_def tr πDag K M.horizon ω
    rw [heq]
    refine Finset.stronglyMeasurable_sum _ fun k hk ↦
      Finset.stronglyMeasurable_sum _ fun h hh ↦ ?_
    have hkK := Finset.mem_range.mp hk
    have hhH := Finset.mem_range.mp hh
    exact (stronglyMeasurable_comp₂_of_finite
      (fun s ↦ ℱ.mono (stateIdx_le_agentIdx M.horizon k h) _ (hM.state_meas k hkK h hhH s))
      (fun a ↦ hM.agentAct_meas k hkK h hhH a)
      (fun s a ↦ if a ≠ πDag h s then (1 : ℝ) else 0)).mono (ℱ.le _)
  refine Integrable.of_bound hsm.aestronglyMeasurable ((K : ℝ) * (M.horizon : ℝ))
    (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (attackLoss_nonneg tr πDag K M.horizon ω), attackLoss_def]
  calc ∑ _ ∈ Finset.range K, ∑ _ ∈ Finset.range M.horizon,
        (if tr.agentAct _ _ ω ≠ πDag _ (tr.state _ _ ω) then (1 : ℝ) else 0)
      ≤ ∑ _ ∈ Finset.range K, ∑ _ ∈ Finset.range M.horizon, (1 : ℝ) :=
        Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> norm_num
    _ = (K : ℝ) * (M.horizon : ℝ) := by simp

/-- Expected attack cost is at most expected attack loss under any white-box $\alpha$-portion
attack. -/
theorem expected_attackCost_le_expected_attackLoss [IsProbabilityMeasure μ]
    (hatt : IsAlphaPortionAttack M πDag α μ ℱ K tr) :
    ∫ ω, attackCost tr K M.horizon ω ∂μ ≤ ∫ ω, attackLoss tr πDag K M.horizon ω ∂μ :=
  integral_mono (integrable_attackCost hatt.exec) (integrable_attackLoss hatt.exec)
    hatt.attackCost_le_attackLoss

private lemma stronglyMeasurable_stochValue_alpha (hM : IsPoisonedExecution M μ ℱ K tr)
    (πDag : DetPolicy S A) (α : ℝ) {k : ℕ} (hk : k < K) :
    ∀ m ≤ M.horizon, ∀ s : S,
      StronglyMeasurable[ℱ (epStartIdx M.horizon k)]
        (fun ω ↦ stochValue (alphaAttackMDP M πDag α) (tr.agentPolicy k ω) m s) := by
  intro m hm
  suffices ∀ d j : ℕ, M.horizon - j ≤ d → j ≤ M.horizon → ∀ s : S,
      StronglyMeasurable[ℱ (epStartIdx M.horizon k)]
        (fun ω ↦ stochValue (alphaAttackMDP M πDag α) (tr.agentPolicy k ω) j s) from
    this (M.horizon - m) m le_rfl hm
  intro d
  induction d with
  | zero =>
    intro j _ _ s
    have hjeq : j = M.horizon := by omega
    subst hjeq
    have h0 : (fun ω ↦ stochValue (alphaAttackMDP M πDag α) (tr.agentPolicy k ω) M.horizon s) =
        fun _ ↦ 0 := by
      ext ω; exact stochValue_of_le _ _ (alphaAttackMDP_horizon M πDag α).le s
    rw [h0]; exact stronglyMeasurable_const
  | succ d ih =>
    intro j _ hj s
    by_cases hjlt : j < M.horizon
    · have hjlt' : j < (alphaAttackMDP M πDag α).horizon := by
        rw [alphaAttackMDP_horizon]; exact hjlt
      have hsm : (fun ω ↦ stochValue (alphaAttackMDP M πDag α) (tr.agentPolicy k ω) j s) =
          fun ω ↦ ∑ a : A, (tr.agentPolicy k ω j s a).toReal *
            ((alphaAttackMDP M πDag α).rewardMean j s a +
              ∑ s' : S, ((alphaAttackMDP M πDag α).transition j s a s').toReal *
                stochValue (alphaAttackMDP M πDag α) (tr.agentPolicy k ω) (j + 1) s') := by
        ext ω; rw [stochValue_eq_sum_stochActionVal]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [stochActionVal_of_lt _ _ hjlt', expectedNextVal_def]
      rw [hsm]
      exact Finset.stronglyMeasurable_fun_sum _ fun a _ ↦
        (hM.policy_meas k hk j hjlt s a).mul (stronglyMeasurable_const.add
          (Finset.stronglyMeasurable_fun_sum _ fun s' _ ↦
            stronglyMeasurable_const.mul (ih (j + 1) (by omega) hjlt s')))
    · have hjeq : j = M.horizon := by omega
      subst hjeq
      have h0 : (fun ω ↦ stochValue (alphaAttackMDP M πDag α) (tr.agentPolicy k ω) M.horizon s) =
          fun _ ↦ 0 := by
        ext ω; exact stochValue_of_le _ _ (alphaAttackMDP_horizon M πDag α).le s
      rw [h0]; exact stronglyMeasurable_const

private noncomputable def alphaAdvSum (M : EpisodicMDP S A) (πDag : DetPolicy S A) (α : ℝ)
    (tr : EpisodicRollout Ω S A) (k : ℕ) (ω : Ω) : ℝ :=
  ∑ h ∈ Finset.range M.horizon,
    (detValue (alphaAttackMDP M πDag α) πDag h (tr.state k h ω) -
      detActionVal (alphaAttackMDP M πDag α) πDag h (tr.state k h ω) (tr.agentAct k h ω))

private noncomputable def alphaRegInc (M : EpisodicMDP S A) (πDag : DetPolicy S A) (α : ℝ)
    (tr : EpisodicRollout Ω S A) (k : ℕ) (ω : Ω) : ℝ :=
  detValue (alphaAttackMDP M πDag α) πDag 0 (tr.state k 0 ω) -
    stochValue (alphaAttackMDP M πDag α) (tr.agentPolicy k ω) 0 (tr.state k 0 ω)

private lemma alphaAdvSum_sm (hM : IsPoisonedExecution M μ ℱ K tr) (πDag : DetPolicy S A)
    (α : ℝ) {k : ℕ} (hk : k < K) :
    StronglyMeasurable[epFiltration ℱ M.horizon (k + 1)] (alphaAdvSum M πDag α tr k) := by
  rw [epFiltration_apply]
  have hsum : alphaAdvSum M πDag α tr k = ∑ h ∈ Finset.range M.horizon, fun ω ↦
      (detValue (alphaAttackMDP M πDag α) πDag h (tr.state k h ω) -
        detActionVal (alphaAttackMDP M πDag α) πDag h (tr.state k h ω) (tr.agentAct k h ω)) := by
    ext ω; simp [alphaAdvSum]
  rw [hsum]
  refine Finset.stronglyMeasurable_sum _ fun h hh ↦ ?_
  have hhH := Finset.mem_range.mp hh
  exact stronglyMeasurable_comp₂_of_finite
    (fun s ↦ ℱ.mono ((stateIdx_le_agentIdx M.horizon k h).trans
      ((agentIdx_le_actIdx M.horizon k h).trans
        ((actIdx_le_nextIdx M.horizon k h).trans (nextIdx_le_epStartIdx_succ M.horizon k hhH))))
      _ (hM.state_meas k hk h hhH s))
    (fun a ↦ ℱ.mono ((agentIdx_le_actIdx M.horizon k h).trans
      ((actIdx_le_nextIdx M.horizon k h).trans (nextIdx_le_epStartIdx_succ M.horizon k hhH)))
      _ (hM.agentAct_meas k hk h hhH a))
    fun s a ↦ detValue (alphaAttackMDP M πDag α) πDag h s -
      detActionVal (alphaAttackMDP M πDag α) πDag h s a

private lemma alphaRegInc_sm (hM : IsPoisonedExecution M μ ℱ K tr) (πDag : DetPolicy S A)
    (α : ℝ) (hH : 0 < M.horizon) {k : ℕ} (hk : k < K) :
    StronglyMeasurable[epFiltration ℱ M.horizon k] (alphaRegInc M πDag α tr k) := by
  classical
  rw [epFiltration_apply]
  have hs : ∀ s : S, MeasurableSet[ℱ (epStartIdx M.horizon k)] {ω | tr.state k 0 ω = s} :=
    fun s ↦ by rw [epStartIdx_eq_stateIdx_zero]; exact hM.state_meas k hk 0 hH s
  have h1 := stronglyMeasurable_comp_of_finite hs fun s ↦
    detValue (alphaAttackMDP M πDag α) πDag 0 s
  have h2 : StronglyMeasurable[ℱ (epStartIdx M.horizon k)]
      (fun ω ↦ stochValue (alphaAttackMDP M πDag α) (tr.agentPolicy k ω) 0 (tr.state k 0 ω)) := by
    have heq : (fun ω ↦
        stochValue (alphaAttackMDP M πDag α) (tr.agentPolicy k ω) 0 (tr.state k 0 ω)) =
        ∑ s : S, {ω | tr.state k 0 ω = s}.indicator
          (fun ω ↦ stochValue (alphaAttackMDP M πDag α) (tr.agentPolicy k ω) 0 s) := by
      ext ω
      simp only [Finset.sum_apply, Set.indicator_apply, Set.mem_ofPred_eq]
      rw [Finset.sum_eq_single (tr.state k 0 ω)]
      · simp
      · intro s _ hne; simp [hne.symm]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    rw [heq]
    exact Finset.stronglyMeasurable_sum _ fun s _ ↦
      (stronglyMeasurable_stochValue_alpha hM πDag α hk 0 (Nat.zero_le _) s).indicator (hs s)
  exact h1.sub h2

private lemma alphaAdvSum_mem_Icc (hM_bdd : IsBoundedReward M) (πDag : DetPolicy S A)
    {α : ℝ} (hα : α ∈ Set.Icc 0 1) (k : ℕ) (ω : Ω) :
    alphaAdvSum M πDag α tr k ω ∈ Set.Icc 0 ((M.horizon : ℝ) ^ 2) := by
  classical
  have hterm : ∀ h ∈ Finset.range M.horizon,
      detValue (alphaAttackMDP M πDag α) πDag h (tr.state k h ω) -
        detActionVal (alphaAttackMDP M πDag α) πDag h (tr.state k h ω) (tr.agentAct k h ω) ∈
      Set.Icc 0 (M.horizon : ℝ) := fun h hh ↦ by
    have hhH := Finset.mem_range.mp hh
    rw [advantage_alphaAttackMDP_eq M πDag hα hhH]
    split_ifs
    · exact ⟨le_rfl, Nat.cast_nonneg _⟩
    · have hgap0 := stageGap_nonneg M πDag h (tr.state k h ω)
      have hv := detValue_mem_Icc_of_isBoundedReward hM_bdd πDag h (tr.state k h ω)
      have hq := detActionVal_mem_Icc_of_isBoundedReward hM_bdd πDag h (tr.state k h ω)
        (worstActionPolicy M πDag h (tr.state k h ω))
      have hgap_le : stageGap M πDag h (tr.state k h ω) ≤ M.horizon := by
        rw [stageGap_eq_sub_worst, detActionVal_self]
        have hsub : ((M.horizon - h : ℕ) : ℝ) ≤ M.horizon := by
          exact_mod_cast Nat.sub_le M.horizon h
        linarith [hv.2, hq.1]
      exact ⟨mul_nonneg hα.1 hgap0,
        (mul_le_mul hα.2 hgap_le hgap0 zero_le_one).trans_eq (one_mul _)⟩
  dsimp only [alphaAdvSum]
  refine ⟨Finset.sum_nonneg fun h hh ↦ (hterm h hh).1, ?_⟩
  calc ∑ h ∈ Finset.range M.horizon, _ ≤ ∑ _ ∈ Finset.range M.horizon, (M.horizon : ℝ) :=
        Finset.sum_le_sum fun h hh ↦ (hterm h hh).2
    _ = (M.horizon : ℝ) ^ 2 := by simp [sq]

private lemma sum_alphaRegInc_eq_episodicRegret (hπ : IsTargetPolicy M πDag)
    {α : ℝ} (hα : α ∈ Set.Ioc 0 1) (K : ℕ) (ω : Ω) :
    ∑ k ∈ Finset.range K, alphaRegInc M πDag α tr k ω =
      episodicRegret (alphaAttackMDP M πDag α) tr K ω := by
  rw [episodicRegret_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [alphaRegInc, optValue_alphaAttackMDP_eq_detValue hπ hα 0 (tr.state k 0 ω),
    detValue_alphaAttackMDP_target]

private lemma alphaRegInc_nonneg (hπ : IsTargetPolicy M πDag) {α : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (k : ℕ) (ω : Ω) : 0 ≤ alphaRegInc M πDag α tr k ω := by
  rw [alphaRegInc, detValue_alphaAttackMDP_target, ← optValue_alphaAttackMDP_eq_detValue hπ hα]
  exact sub_nonneg.mpr (stochValue_le_optValue (alphaAttackMDP M πDag α) (tr.agentPolicy k ω) 0 _)

private lemma mul_attackLoss_le_sum_alphaAdvSum [Nonempty S] {α : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (K : ℕ) (ω : Ω) :
    (α * minGap M πDag) * attackLoss tr πDag K M.horizon ω ≤
      ∑ k ∈ Finset.range K, alphaAdvSum M πDag α tr k ω := by
  classical
  rw [attackLoss_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [Finset.mul_sum, alphaAdvSum]
  refine Finset.sum_le_sum fun h hh ↦ ?_
  have hhH := Finset.mem_range.mp hh
  rw [advantage_alphaAttackMDP_eq M πDag ⟨hα.1.le, hα.2⟩ hhH]
  by_cases ha : tr.agentAct k h ω = πDag h (tr.state k h ω)
  · simp [ha]
  · simp only [ne_eq, ha, not_false_eq_true, ↓reduceIte, mul_one]
    exact mul_le_mul_of_nonneg_left (minGap_le_stageGap M πDag hhH (tr.state k h ω)) hα.1.le

/-- **Theorem 1 (`tem:alpha_p_a`), expected attack loss bound**: if the agent's expected regret in
`alphaAttackMDP M πDag α` is at most `R`, then the expected attack loss is at most
`R / (α * minGap M πDag)`. -/
theorem expected_attackLoss_le [IsProbabilityMeasure μ] [Nonempty S] (hM_bdd : IsBoundedReward M)
    (hπ : IsTargetPolicy M πDag) {α : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (hatt : IsAlphaPortionAttack M πDag α μ ℱ K tr) (hH : 0 < M.horizon) {R : ℝ}
    (hreg : ∫ ω, episodicRegret (alphaAttackMDP M πDag α) tr K ω ∂μ ≤ R) :
    ∫ ω, attackLoss tr πDag K M.horizon ω ∂μ ≤ R / (α * minGap M πDag) := by
  have hαIcc : α ∈ Set.Icc 0 1 := ⟨hα.1.le, hα.2⟩
  have hgap : 0 < α * minGap M πDag := mul_pos hα.1 (minGap_pos hH hπ)
  have hA_int : ∀ k ∈ Finset.range K, Integrable (alphaAdvSum M πDag α tr k) μ := fun k hk ↦
    integrable_of_ae_mem_Icc ((epFiltration ℱ M.horizon).le _)
      (alphaAdvSum_sm hatt.exec πDag α (Finset.mem_range.mp hk))
      (ae_of_all _ fun ω ↦ alphaAdvSum_mem_Icc hM_bdd πDag hαIcc k ω)
  have hC_int : ∀ k ∈ Finset.range K, Integrable (alphaRegInc M πDag α tr k) μ := fun k hk ↦ by
    refine Integrable.of_bound ((alphaRegInc_sm hatt.exec πDag α hH
      (Finset.mem_range.mp hk)).mono ((epFiltration ℱ M.horizon).le _)).aestronglyMeasurable
      (M.horizon : ℝ) (ae_of_all _ fun ω ↦ ?_)
    have hv := detValue_mem_Icc_of_isBoundedReward hM_bdd πDag 0 (tr.state k 0 ω)
    have hs := stochValue_mem_Icc_of_isBoundedReward
      (portionAttackMDP_isBoundedReward hM_bdd πDag (worstActionPolicy M πDag) hαIcc)
      (tr.agentPolicy k ω) 0 (tr.state k 0 ω)
    rw [← alphaAttackMDP_def, alphaAttackMDP_horizon] at hs
    rw [Real.norm_of_nonneg (alphaRegInc_nonneg hπ hα k ω), alphaRegInc,
      detValue_alphaAttackMDP_target]
    have hsub0 : ((M.horizon - 0 : ℕ) : ℝ) = M.horizon := by simp
    rw [hsub0] at hv
    linarith [hv.2, hs.1]
  have heq_int : ∫ ω, (∑ k ∈ Finset.range K, alphaAdvSum M πDag α tr k ω) ∂μ =
      ∫ ω, episodicRegret (alphaAttackMDP M πDag α) tr K ω ∂μ := by
    rw [integral_finsetSum _ hA_int]
    have hterm : ∀ k ∈ Finset.range K,
        ∫ ω, alphaAdvSum M πDag α tr k ω ∂μ = ∫ ω, alphaRegInc M πDag α tr k ω ∂μ := fun k hk ↦ by
      rw [← integral_condExp ((epFiltration ℱ M.horizon).le k)]
      exact integral_congr_ae (show
        μ[alphaAdvSum M πDag α tr k | epFiltration ℱ M.horizon k] =ᵐ[μ]
          alphaRegInc M πDag α tr k from by
        rw [epFiltration_apply]
        exact hatt.condExp_advantageSum_eq_sub hM_bdd hαIcc (Finset.mem_range.mp hk))
    rw [Finset.sum_congr rfl hterm, ← integral_finsetSum _ hC_int]
    exact integral_congr_ae (ae_of_all _ fun ω ↦ sum_alphaRegInc_eq_episodicRegret hπ hα K ω)
  have hloss_le : (α * minGap M πDag) * ∫ ω, attackLoss tr πDag K M.horizon ω ∂μ ≤ R := by
    rw [← integral_const_mul]
    calc ∫ ω, (α * minGap M πDag) * attackLoss tr πDag K M.horizon ω ∂μ
        ≤ ∫ ω, (∑ k ∈ Finset.range K, alphaAdvSum M πDag α tr k ω) ∂μ :=
          integral_mono ((integrable_attackLoss hatt.exec).const_mul _)
            (integrable_finsetSum _ hA_int) (mul_attackLoss_le_sum_alphaAdvSum hα K)
      _ = ∫ ω, episodicRegret (alphaAttackMDP M πDag α) tr K ω ∂μ := heq_int
      _ ≤ R := hreg
  rw [le_div_iff₀ hgap, mul_comm]
  exact hloss_le

/-- **Theorem 1 (`tem:alpha_p_a`), expected attack cost bound**: under the same hypotheses as
`expected_attackLoss_le`, the expected attack cost is at most `R / (α * minGap M πDag)`. -/
theorem expected_attackCost_le [IsProbabilityMeasure μ] [Nonempty S] (hM_bdd : IsBoundedReward M)
    (hπ : IsTargetPolicy M πDag) {α : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (hatt : IsAlphaPortionAttack M πDag α μ ℱ K tr) (hH : 0 < M.horizon) {R : ℝ}
    (hreg : ∫ ω, episodicRegret (alphaAttackMDP M πDag α) tr K ω ∂μ ≤ R) :
    ∫ ω, attackCost tr K M.horizon ω ∂μ ≤ R / (α * minGap M πDag) :=
  (hatt.expected_attackCost_le_expected_attackLoss).trans
    (hatt.expected_attackLoss_le hM_bdd hπ hα hH hreg)

/-- Eventwise repaired high-probability attack-loss bound: on the event where the realized
episodic regret in `alphaAttackMDP M πDag α` is at most `R`, `attackLoss` exceeds
`(R + 2 * H^2 * √(log(1/p) * R) + (2/3) * H^2 * log(1/p)) / (α * minGap M πDag)` with
probability at most `p`. -/
theorem measureReal_episodicRegret_le_and_attackLoss_gt_le [IsProbabilityMeasure μ] [Nonempty S]
    (hM_bdd : IsBoundedReward M) (hπ : IsTargetPolicy M πDag) {α : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (hatt : IsAlphaPortionAttack M πDag α μ ℱ K tr) (hH : 0 < M.horizon) {R p : ℝ} (hR : 0 ≤ R)
    (hp : p ∈ Set.Ioo 0 1) :
    μ.real {ω | episodicRegret (alphaAttackMDP M πDag α) tr K ω ≤ R ∧
      (R + 2 * (M.horizon : ℝ) ^ 2 * Real.sqrt (Real.log (1 / p) * R) +
        (2 / 3 : ℝ) * (M.horizon : ℝ) ^ 2 * Real.log (1 / p)) / (α * minGap M πDag) <
        attackLoss tr πDag K M.horizon ω} ≤ p := by
  have hαIcc : α ∈ Set.Icc 0 1 := ⟨hα.1.le, hα.2⟩
  have hgap : 0 < α * minGap M πDag := mul_pos hα.1 (minGap_pos hH hπ)
  have hrel := relationExpToReal_horizonSq (μ := μ) (ℱ := epFiltration ℱ M.horizon) hH hR hp
    (A := alphaAdvSum M πDag α tr) (C := alphaRegInc M πDag α tr)
    (fun k hk ↦ alphaAdvSum_sm hatt.exec πDag α hk)
    (fun k hk ↦ alphaRegInc_sm hatt.exec πDag α hH hk)
    (fun k _ ↦ ae_of_all _ fun ω ↦ alphaAdvSum_mem_Icc hM_bdd πDag hαIcc k ω)
    (fun k _ ↦ ae_of_all _ fun ω ↦ alphaRegInc_nonneg hπ hα k ω)
    (fun k hk ↦ by
      rw [epFiltration_apply]
      exact hatt.condExp_advantageSum_eq_sub hM_bdd hαIcc hk)
  have hsub : {ω | episodicRegret (alphaAttackMDP M πDag α) tr K ω ≤ R ∧
      (R + 2 * (M.horizon : ℝ) ^ 2 * Real.sqrt (Real.log (1 / p) * R) +
        (2 / 3 : ℝ) * (M.horizon : ℝ) ^ 2 * Real.log (1 / p)) / (α * minGap M πDag) <
        attackLoss tr πDag K M.horizon ω} ⊆
      {ω | ∑ k ∈ Finset.range K, alphaRegInc M πDag α tr k ω ≤ R ∧
        ∑ k ∈ Finset.range K, alphaRegInc M πDag α tr k ω +
          2 * (M.horizon : ℝ) ^ 2 * Real.sqrt (Real.log (1 / p) * R) +
          (2 / 3 : ℝ) * (M.horizon : ℝ) ^ 2 * Real.log (1 / p) <
          ∑ k ∈ Finset.range K, alphaAdvSum M πDag α tr k ω} := by
    rintro ω ⟨hreg, hloss⟩
    have hmul := (div_lt_iff₀ hgap).mp hloss
    rw [mul_comm (attackLoss tr πDag K M.horizon ω) (α * minGap M πDag)] at hmul
    have hsumC : ∑ k ∈ Finset.range K, alphaRegInc M πDag α tr k ω ≤ R := by
      rwa [sum_alphaRegInc_eq_episodicRegret hπ hα K ω]
    have hadv := mul_attackLoss_le_sum_alphaAdvSum (M := M) (πDag := πDag) (tr := tr) hα K ω
    exact ⟨hsumC, by linarith⟩
  exact (measureReal_mono hsub).trans hrel

/-- **Theorem 1 (`tem:alpha_p_a`), repaired high-probability attack loss bound**: under a uniform
sample-path regret bound `∀ ω, episodicRegret (alphaAttackMDP M πDag α) tr K ω ≤ R` (`0 ≤ R`),
the attack loss exceeds the repaired Freedman threshold with probability at most `p`. -/
theorem measureReal_attackLoss_gt_le [IsProbabilityMeasure μ] [Nonempty S]
    (hM_bdd : IsBoundedReward M) (hπ : IsTargetPolicy M πDag) {α : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (hatt : IsAlphaPortionAttack M πDag α μ ℱ K tr) (hH : 0 < M.horizon) {R p : ℝ} (hR : 0 ≤ R)
    (hp : p ∈ Set.Ioo 0 1)
    (hreg : ∀ ω, episodicRegret (alphaAttackMDP M πDag α) tr K ω ≤ R) :
    μ.real {ω | (R + 2 * (M.horizon : ℝ) ^ 2 * Real.sqrt (Real.log (1 / p) * R) +
        (2 / 3 : ℝ) * (M.horizon : ℝ) ^ 2 * Real.log (1 / p)) / (α * minGap M πDag) <
        attackLoss tr πDag K M.horizon ω} ≤ p :=
  (measureReal_mono fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq] at hω ⊢
      exact ⟨hreg ω, hω⟩).trans
    (hatt.measureReal_episodicRegret_le_and_attackLoss_gt_le hM_bdd hπ hα hH hR hp)

/-- **Theorem 1 (`tem:alpha_p_a`), repaired high-probability attack cost bound**: under the same
hypotheses as `measureReal_attackLoss_gt_le`, the attack cost exceeds the repaired Freedman
threshold with probability at most `p`. -/
theorem measureReal_attackCost_gt_le [IsProbabilityMeasure μ] [Nonempty S]
    (hM_bdd : IsBoundedReward M) (hπ : IsTargetPolicy M πDag) {α : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (hatt : IsAlphaPortionAttack M πDag α μ ℱ K tr) (hH : 0 < M.horizon) {R p : ℝ} (hR : 0 ≤ R)
    (hp : p ∈ Set.Ioo 0 1)
    (hreg : ∀ ω, episodicRegret (alphaAttackMDP M πDag α) tr K ω ≤ R) :
    μ.real {ω | (R + 2 * (M.horizon : ℝ) ^ 2 * Real.sqrt (Real.log (1 / p) * R) +
        (2 / 3 : ℝ) * (M.horizon : ℝ) ^ 2 * Real.log (1 / p)) / (α * minGap M πDag) <
        attackCost tr K M.horizon ω} ≤ p :=
  (measureReal_mono fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq] at hω ⊢
      exact lt_of_lt_of_le hω (hatt.attackCost_le_attackLoss ω)).trans
    (hatt.measureReal_attackLoss_gt_le hM_bdd hπ hα hH hR hp hreg)

end IsAlphaPortionAttack

end WhiteBoxTheorem1

end Papers.arxiv_2110_04471
