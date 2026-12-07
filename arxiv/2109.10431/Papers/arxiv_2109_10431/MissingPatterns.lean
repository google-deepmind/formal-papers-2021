module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haewon Jeong, Hao Wang, Flavio P. Calmon,
   "Fairness without Imputation: A Decision Tree Approach for Fair Prediction with Missing
   Values", arXiv:2109.10431 (v2), https://arxiv.org/abs/2109.10431. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Papers.arxiv_2109_10431.Framework

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Group-Wise vs. Population-Wide Missingness Mechanisms (Lemma 1)

This module formalizes Lemma 1 (``) of Jeong, Wang, and Calmon
(`arXiv:2109.10431v2`, Section 2 and Appendix A.1):

- **Part (i)** (`exists_groupMCAR_not_popMCAR`): there exists a probability distribution over
  $(S, X_{\mathrm{obs}}, X_{\mathrm{ms}}, M)$ in which both groups $S = 0$ and $S = 1$ have
  positive mass and satisfy MCAR and MAR, yet the overall population satisfies neither MCAR nor MAR.
- **Part (ii)** (`exists_popMCAR_not_groupMCAR`): there exists a probability distribution over
  $(S, X_{\mathrm{obs}}, X_{\mathrm{ms}}, M)$ in which the overall population satisfies both MCAR
  and MAR, yet neither group $S = 0$ nor group $S = 1$ satisfies MCAR or MAR.
- **Combined statement** (`lemma1_missing_pattern`): packages both parts matching Lemma 1.

## Main declarations

- `Papers.arxiv_2109_10431.exists_groupMCAR_not_popMCAR`: constructive proof of Lemma 1(i) using
  the conditional Bernoulli mixture $S \sim \mathrm{Bernoulli}(1/2)$,
  $X \mid S=0 \sim \mathrm{Bernoulli}(1/10)$, $X \mid S=1 \sim \mathrm{Bernoulli}(9/10)$,
  $M \mid S=0 \sim \mathrm{Bernoulli}(1/10)$, $M \mid S=1 \sim \mathrm{Bernoulli}(9/10)$.
- `Papers.arxiv_2109_10431.exists_popMCAR_not_groupMCAR`: constructive proof of Lemma 1(ii) using
  a balanced mixture of two non-independent group distributions whose marginals yield
  $\Pr(M=m, X=x) = 1/4$.
- `Papers.arxiv_2109_10431.lemma1_missing_pattern`: full Lemma 1 combining Parts (i) and (ii).

## Source correspondence

Corresponds to `main.tex` (Section 2, ``)
and `Proofs.tex` (Appendix A.1).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2109_10431

open MeasureTheory ProbabilityTheory
open scoped ENNReal

section FiniteBinaryIndependence

/-- Characterization of `IndepFun X M μ` for measurable `Fin 2`-valued random variables on a
probability space via equality of joint and marginal real-valued singleton probabilities. -/
private lemma indepFun_fin2_real_iff {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {X M : Ω → Fin 2} (hX : Measurable X) (hM : Measurable M) :
    IndepFun X M μ ↔
      ∀ x m : Fin 2, μ.real (X ⁻¹' {x} ∩ M ⁻¹' {m}) = μ.real (X ⁻¹' {x}) * μ.real (M ⁻¹' {m}) := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  have hreal_iff : ∀ A B : Set (Fin 2),
      μ (X ⁻¹' A ∩ M ⁻¹' B) = μ (X ⁻¹' A) * μ (M ⁻¹' B) ↔
        μ.real (X ⁻¹' A ∩ M ⁻¹' B) = μ.real (X ⁻¹' A) * μ.real (M ⁻¹' B) := by
    intro A B
    simp only [Measure.real_def]
    rw [← ENNReal.toReal_mul, ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _)
      (ENNReal.mul_ne_top (measure_ne_top μ _) (measure_ne_top μ _))]
  constructor
  · intro h x m
    exact (hreal_iff {x} {m}).mp (h {x} {m} (measurableSet_singleton x) (measurableSet_singleton m))
  · intro h A B _ _
    rw [hreal_iff]
    have hfin2 : ∀ S : Set (Fin 2),
        S = ∅ ∨ S = {0} ∨ S = {1} ∨ S = Set.univ := by
      intro S
      by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S
      · right; right; right
        ext z; fin_cases z <;> simp [h0, h1]
      · right; left
        ext z; fin_cases z <;> simp [h0, h1]
      · right; right; left
        ext z; fin_cases z <;> simp [h0, h1]
      · left
        ext z; fin_cases z <;> simp [h0, h1]
    have huniv_x : X ⁻¹' ({0} : Set (Fin 2)) ∪ X ⁻¹' {1} = Set.univ := by
      ext ω
      simp only [Set.mem_union, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ, iff_true]
      rcases Fin.exists_fin_two.mp ⟨X ω, rfl⟩ with h0 | h1
      · exact Or.inl h0
      · exact Or.inr h1
    have hdisj_x : Disjoint (X ⁻¹' ({0} : Set (Fin 2))) (X ⁻¹' {1}) := by
      rw [Set.disjoint_left]
      intro ω h0 h1
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at h0 h1
      exact absurd (h0.symm.trans h1) (by decide)
    have huniv_m : M ⁻¹' ({0} : Set (Fin 2)) ∪ M ⁻¹' {1} = Set.univ := by
      ext ω
      simp only [Set.mem_union, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ, iff_true]
      rcases Fin.exists_fin_two.mp ⟨M ω, rfl⟩ with h0 | h1
      · exact Or.inl h0
      · exact Or.inr h1
    have hdisj_m : Disjoint (M ⁻¹' ({0} : Set (Fin 2))) (M ⁻¹' {1}) := by
      rw [Set.disjoint_left]
      intro ω h0 h1
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at h0 h1
      exact absurd (h0.symm.trans h1) (by decide)
    have hmx_univ : μ.real (X ⁻¹' {0}) + μ.real (X ⁻¹' {1}) = 1 := by
      rw [← measureReal_union hdisj_x (hX (measurableSet_singleton 1)), huniv_x, probReal_univ]
    have hmm_univ : μ.real (M ⁻¹' {0}) + μ.real (M ⁻¹' {1}) = 1 := by
      rw [← measureReal_union hdisj_m (hM (measurableSet_singleton 1)), huniv_m, probReal_univ]
    rcases hfin2 A with rfl | rfl | rfl | rfl <;> rcases hfin2 B with rfl | rfl | rfl | rfl
    · simp
    · simp
    · simp
    · simp
    · simp
    · exact h 0 0
    · exact h 0 1
    · have h1 : (X ⁻¹' {0} ∩ M ⁻¹' Set.univ) = X ⁻¹' {0} := by ext ω; simp
      rw [h1, Set.preimage_univ, probReal_univ, mul_one]
    · simp
    · exact h 1 0
    · exact h 1 1
    · have h1 : (X ⁻¹' {1} ∩ M ⁻¹' Set.univ) = X ⁻¹' {1} := by ext ω; simp
      rw [h1, Set.preimage_univ, probReal_univ, mul_one]
    · simp
    · have h1 : (X ⁻¹' Set.univ ∩ M ⁻¹' {0}) = M ⁻¹' {0} := by ext ω; simp
      rw [h1, Set.preimage_univ, probReal_univ, one_mul]
    · have h1 : (X ⁻¹' Set.univ ∩ M ⁻¹' {1}) = M ⁻¹' {1} := by ext ω; simp
      rw [h1, Set.preimage_univ, probReal_univ, one_mul]
    · have h1 : (X ⁻¹' Set.univ ∩ M ⁻¹' Set.univ) = Set.univ := by ext ω; simp
      rw [h1, Set.preimage_univ, Set.preimage_univ, probReal_univ, one_mul]

/-- Construct a `PMF` on `Fin 2 × Fin 2 × Fin 2` from nonnegative rational weights summing
to `1`. -/
noncomputable def fin8PMFOfRat (w : Fin 2 × Fin 2 × Fin 2 → ℚ)
    (hw_nonneg : ∀ ω, 0 ≤ w ω) (hw_sum : ∑ ω, w ω = 1) :
    PMF (Fin 2 × Fin 2 × Fin 2) := by
  refine ⟨fun ω ↦ ENNReal.ofReal (w ω), ?_⟩
  have hsum : ∑ ω, ENNReal.ofReal (w ω : ℝ) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun ω _ ↦ Rat.cast_nonneg.mpr (hw_nonneg ω)),
      ← Rat.cast_sum, hw_sum, Rat.cast_one, ENNReal.ofReal_one]
  simpa only [hsum] using hasSum_fintype (fun ω ↦ ENNReal.ofReal (w ω : ℝ))

private lemma fin8PMFOfRat_apply (w : Fin 2 × Fin 2 × Fin 2 → ℚ)
    (hw_nonneg : ∀ ω, 0 ≤ w ω) (hw_sum : ∑ ω, w ω = 1)
    (ω : Fin 2 × Fin 2 × Fin 2) :
    fin8PMFOfRat w hw_nonneg hw_sum ω = ENNReal.ofReal (w ω) :=
  rfl

/-- Real-valued measure of an event under `fin8PMFOfRat`. -/
private lemma fin8PMFOfRat_measureReal (w : Fin 2 × Fin 2 × Fin 2 → ℚ)
    (hw_nonneg : ∀ ω, 0 ≤ w ω) (hw_sum : ∑ ω, w ω = 1)
    (E : Set (Fin 2 × Fin 2 × Fin 2)) :
    (fin8PMFOfRat w hw_nonneg hw_sum).toMeasure.real E =
      ∑ ω : Fin 2 × Fin 2 × Fin 2, E.indicator (fun a ↦ (w a : ℝ)) ω := by
  rw [Measure.real_def, PMF.toMeasure_apply_fintype,
    ENNReal.toReal_sum (fun ω _ ↦ ?_)]
  · refine Finset.sum_congr rfl fun ω _ ↦ ?_
    by_cases hω : ω ∈ E
    · simp [hω, fin8PMFOfRat_apply, ENNReal.toReal_ofReal (Rat.cast_nonneg.mpr (hw_nonneg ω))]
    · simp [hω]
  · by_cases hω : ω ∈ E
    · simp [hω, fin8PMFOfRat_apply]
    · simp [hω]

end FiniteBinaryIndependence

section Lemma1

/-- Rational probability mass table for the conditional Bernoulli mixture
$S \sim \mathrm{Bernoulli}(1/2)$, $X \mid S=0 \sim \mathrm{Bernoulli}(1/10)$,
$X \mid S=1 \sim \mathrm{Bernoulli}(9/10)$, $M \mid S=0 \sim \mathrm{Bernoulli}(1/10)$,
$M \mid S=1 \sim \mathrm{Bernoulli}(9/10)$. -/
def groupMCARRat (ω : Fin 2 × Fin 2 × Fin 2) : ℚ :=
  let (s, x, m) := ω
  (1 / 2 : ℚ) *
    (if s = 0 then (if x = 1 then 1 / 10 else 9 / 10) else (if x = 1 then 9 / 10 else 1 / 10)) *
    (if s = 0 then (if m = 1 then 1 / 10 else 9 / 10) else (if m = 1 then 9 / 10 else 1 / 10))

private lemma groupMCARRat_nonneg (ω : Fin 2 × Fin 2 × Fin 2) : 0 ≤ groupMCARRat ω := by
  rcases ω with ⟨s, x, m⟩
  fin_cases s <;> fin_cases x <;> fin_cases m <;> norm_num [groupMCARRat]

private lemma groupMCARRat_sum : ∑ ω : Fin 2 × Fin 2 × Fin 2, groupMCARRat ω = 1 := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, groupMCARRat]
  norm_num

/-- Probability mass function for the group-wise MCAR but population-wide non-MCAR witness. -/
noncomputable def groupMCARPMF : PMF (Fin 2 × Fin 2 × Fin 2) :=
  fin8PMFOfRat groupMCARRat groupMCARRat_nonneg groupMCARRat_sum

/-- There exists a probability distribution over $(S, X_{\mathrm{obs}}, X_{\mathrm{ms}}, M)$ such
that both groups $S = 0$ and $S = 1$ have positive probability and satisfy both MCAR and MAR, yet
the overall population satisfies neither MCAR nor MAR. -/
theorem exists_groupMCAR_not_popMCAR :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (S : Ω → Fin 2) (X_obs : Ω → Unit) (X_ms : Ω → Fin 2) (M : Ω → Fin 2),
      IsProbabilityMeasure μ ∧
      (∀ s : Fin 2, μ (S ⁻¹' {s}) ≠ 0) ∧
      IsGroupMCAR (fun ω ↦ (X_obs ω, X_ms ω)) S M μ ∧
      IsGroupMAR X_obs X_ms S M μ ∧
      ¬ IsMCAR (fun ω ↦ (X_obs ω, X_ms ω)) M μ ∧
      ¬ IsMAR X_obs X_ms M μ := by
  refine ⟨Fin 2 × Fin 2 × Fin 2, inferInstance, groupMCARPMF.toMeasure,
    (fun ω ↦ ω.1), (fun _ ↦ ()), (fun ω ↦ ω.2.1), (fun ω ↦ ω.2.2),
    inferInstance, ?_, ?_, ?_, ?_, ?_⟩
  · intro s h0
    have hreal :
        groupMCARPMF.toMeasure.real ((fun ω : Fin 2 × Fin 2 × Fin 2 ↦ ω.1) ⁻¹' {s}) = 0 := by
      simp [Measure.real_def, h0]
    rw [groupMCARPMF, fin8PMFOfRat_measureReal] at hreal
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, groupMCARRat] at hreal
    fin_cases s <;> norm_num at hreal
  · intro s hs
    rw [isMCAR_pair_iff_right_of_subsingleton]
    have : IsProbabilityMeasure
        (groupMCARPMF.toMeasure[| (fun ω : Fin 2 × Fin 2 × Fin 2 ↦ ω.1) ⁻¹' {s}]) :=
      cond_isProbabilityMeasure hs
    rw [isMCAR_def,
      indepFun_fin2_real_iff _ (measurable_of_countable _) (measurable_of_countable _)]
    intro x m
    simp only [Measure.real_def,
      cond_apply (measurable_of_countable _ (measurableSet_singleton s)),
      ENNReal.toReal_mul, ENNReal.toReal_inv]
    rw [← Measure.real_def, ← Measure.real_def, ← Measure.real_def, ← Measure.real_def,
      groupMCARPMF, fin8PMFOfRat_measureReal, fin8PMFOfRat_measureReal,
      fin8PMFOfRat_measureReal, fin8PMFOfRat_measureReal]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, groupMCARRat]
    fin_cases s <;> fin_cases x <;> fin_cases m <;> norm_num
  · intro s hs
    have : IsProbabilityMeasure
        (groupMCARPMF.toMeasure[| (fun ω : Fin 2 × Fin 2 × Fin 2 ↦ ω.1) ⁻¹' {s}]) :=
      cond_isProbabilityMeasure hs
    rw [isMAR_iff_isMCAR_of_subsingleton _ _ _ (measurable_of_countable _)
      (measurable_of_countable _)]
    rw [isMCAR_def,
      indepFun_fin2_real_iff _ (measurable_of_countable _) (measurable_of_countable _)]
    intro x m
    simp only [Measure.real_def,
      cond_apply (measurable_of_countable _ (measurableSet_singleton s)),
      ENNReal.toReal_mul, ENNReal.toReal_inv]
    rw [← Measure.real_def, ← Measure.real_def, ← Measure.real_def, ← Measure.real_def,
      groupMCARPMF, fin8PMFOfRat_measureReal, fin8PMFOfRat_measureReal,
      fin8PMFOfRat_measureReal, fin8PMFOfRat_measureReal]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, groupMCARRat]
    fin_cases s <;> fin_cases x <;> fin_cases m <;> norm_num
  · rw [isMCAR_pair_iff_right_of_subsingleton, isMCAR_def,
      indepFun_fin2_real_iff _ (measurable_of_countable _) (measurable_of_countable _)]
    intro h
    have h11 := h 1 1
    rw [groupMCARPMF, fin8PMFOfRat_measureReal, fin8PMFOfRat_measureReal,
      fin8PMFOfRat_measureReal] at h11
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, groupMCARRat] at h11
    norm_num at h11
  · rw [isMAR_iff_isMCAR_of_subsingleton _ _ _ (measurable_of_countable _)
      (measurable_of_countable _)]
    rw [isMCAR_def,
      indepFun_fin2_real_iff _ (measurable_of_countable _) (measurable_of_countable _)]
    intro h
    have h11 := h 1 1
    rw [groupMCARPMF, fin8PMFOfRat_measureReal, fin8PMFOfRat_measureReal,
      fin8PMFOfRat_measureReal] at h11
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, groupMCARRat] at h11
    norm_num at h11

/-- Rational probability mass table for $S \sim \mathrm{Bernoulli}(1/2)$ with conditional group
distributions $(0.1, 0.3, 0.4, 0.2)$ for $S = 0$ and $(0.4, 0.2, 0.1, 0.3)$ for $S = 1$ over
$(M, X) \in \{0, 1\}^2$. -/
def popMCARRat (ω : Fin 2 × Fin 2 × Fin 2) : ℚ :=
  let (s, x, m) := ω
  (1 / 2 : ℚ) *
    if s = 0 then
      if m = 0 then (if x = 0 then 1 / 10 else 3 / 10)
      else (if x = 0 then 4 / 10 else 2 / 10)
    else
      if m = 0 then (if x = 0 then 4 / 10 else 2 / 10)
      else (if x = 0 then 1 / 10 else 3 / 10)

private lemma popMCARRat_nonneg (ω : Fin 2 × Fin 2 × Fin 2) : 0 ≤ popMCARRat ω := by
  rcases ω with ⟨s, x, m⟩
  fin_cases s <;> fin_cases x <;> fin_cases m <;> norm_num [popMCARRat]

private lemma popMCARRat_sum : ∑ ω : Fin 2 × Fin 2 × Fin 2, popMCARRat ω = 1 := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, popMCARRat]
  norm_num

/-- Probability mass function for the population-wide MCAR but group-wise non-MCAR witness. -/
noncomputable def popMCARPMF : PMF (Fin 2 × Fin 2 × Fin 2) :=
  fin8PMFOfRat popMCARRat popMCARRat_nonneg popMCARRat_sum

/-- There exists a probability distribution over $(S, X_{\mathrm{obs}}, X_{\mathrm{ms}}, M)$ such
that the overall population satisfies both MCAR and MAR, yet neither group $S = 0$ nor group
$S = 1$ satisfies MCAR or MAR. -/
theorem exists_popMCAR_not_groupMCAR :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (S : Ω → Fin 2) (X_obs : Ω → Unit) (X_ms : Ω → Fin 2) (M : Ω → Fin 2),
      IsProbabilityMeasure μ ∧
      (∀ s : Fin 2, μ (S ⁻¹' {s}) ≠ 0) ∧
      IsMCAR (fun ω ↦ (X_obs ω, X_ms ω)) M μ ∧
      IsMAR X_obs X_ms M μ ∧
      (∀ s : Fin 2, ¬ IsMCAR (fun ω ↦ (X_obs ω, X_ms ω)) M (μ[|S ⁻¹' {s}])) ∧
      (∀ s : Fin 2, ¬ IsMAR X_obs X_ms M (μ[|S ⁻¹' {s}])) := by
  have hgroup_pos : ∀ s : Fin 2,
      popMCARPMF.toMeasure ((fun ω : Fin 2 × Fin 2 × Fin 2 ↦ ω.1) ⁻¹' {s}) ≠ 0 := by
    intro s h0
    have hreal :
        popMCARPMF.toMeasure.real ((fun ω : Fin 2 × Fin 2 × Fin 2 ↦ ω.1) ⁻¹' {s}) = 0 := by
      simp [Measure.real_def, h0]
    rw [popMCARPMF, fin8PMFOfRat_measureReal] at hreal
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, popMCARRat] at hreal
    fin_cases s <;> norm_num at hreal
  refine ⟨Fin 2 × Fin 2 × Fin 2, inferInstance, popMCARPMF.toMeasure,
    (fun ω ↦ ω.1), (fun _ ↦ ()), (fun ω ↦ ω.2.1), (fun ω ↦ ω.2.2),
    inferInstance, hgroup_pos, ?_, ?_, ?_, ?_⟩
  · rw [isMCAR_pair_iff_right_of_subsingleton, isMCAR_def,
      indepFun_fin2_real_iff _ (measurable_of_countable _) (measurable_of_countable _)]
    intro x m
    rw [popMCARPMF, fin8PMFOfRat_measureReal, fin8PMFOfRat_measureReal,
      fin8PMFOfRat_measureReal]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, popMCARRat]
    fin_cases x <;> fin_cases m <;> norm_num
  · rw [isMAR_iff_isMCAR_of_subsingleton _ _ _ (measurable_of_countable _)
      (measurable_of_countable _)]
    rw [isMCAR_def,
      indepFun_fin2_real_iff _ (measurable_of_countable _) (measurable_of_countable _)]
    intro x m
    rw [popMCARPMF, fin8PMFOfRat_measureReal, fin8PMFOfRat_measureReal,
      fin8PMFOfRat_measureReal]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, popMCARRat]
    fin_cases x <;> fin_cases m <;> norm_num
  · intro s
    rw [isMCAR_pair_iff_right_of_subsingleton]
    have : IsProbabilityMeasure
        (popMCARPMF.toMeasure[| (fun ω : Fin 2 × Fin 2 × Fin 2 ↦ ω.1) ⁻¹' {s}]) :=
      cond_isProbabilityMeasure (hgroup_pos s)
    rw [isMCAR_def,
      indepFun_fin2_real_iff _ (measurable_of_countable _) (measurable_of_countable _)]
    intro h
    have h00 := h 0 0
    simp only [Measure.real_def,
      cond_apply (measurable_of_countable _ (measurableSet_singleton s)),
      ENNReal.toReal_mul, ENNReal.toReal_inv] at h00
    rw [← Measure.real_def, ← Measure.real_def, ← Measure.real_def, ← Measure.real_def,
      popMCARPMF, fin8PMFOfRat_measureReal, fin8PMFOfRat_measureReal,
      fin8PMFOfRat_measureReal, fin8PMFOfRat_measureReal] at h00
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, popMCARRat] at h00
    fin_cases s <;> norm_num at h00
  · intro s
    have : IsProbabilityMeasure
        (popMCARPMF.toMeasure[| (fun ω : Fin 2 × Fin 2 × Fin 2 ↦ ω.1) ⁻¹' {s}]) :=
      cond_isProbabilityMeasure (hgroup_pos s)
    rw [isMAR_iff_isMCAR_of_subsingleton _ _ _ (measurable_of_countable _)
      (measurable_of_countable _)]
    rw [isMCAR_def,
      indepFun_fin2_real_iff _ (measurable_of_countable _) (measurable_of_countable _)]
    intro h
    have h00 := h 0 0
    simp only [Measure.real_def,
      cond_apply (measurable_of_countable _ (measurableSet_singleton s)),
      ENNReal.toReal_mul, ENNReal.toReal_inv] at h00
    rw [← Measure.real_def, ← Measure.real_def, ← Measure.real_def, ← Measure.real_def,
      popMCARPMF, fin8PMFOfRat_measureReal, fin8PMFOfRat_measureReal,
      fin8PMFOfRat_measureReal, fin8PMFOfRat_measureReal] at h00
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, popMCARRat] at h00
    fin_cases s <;> norm_num at h00

/-- Group-wise MCAR/MAR neither implies nor is implied by population-wide MCAR/MAR. -/
theorem lemma1_missing_pattern :
    (∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (S : Ω → Fin 2) (X_obs : Ω → Unit) (X_ms : Ω → Fin 2) (M : Ω → Fin 2),
      IsProbabilityMeasure μ ∧
      (∀ s : Fin 2, μ (S ⁻¹' {s}) ≠ 0) ∧
      IsGroupMCAR (fun ω ↦ (X_obs ω, X_ms ω)) S M μ ∧ IsGroupMAR X_obs X_ms S M μ ∧
      ¬ IsMCAR (fun ω ↦ (X_obs ω, X_ms ω)) M μ ∧ ¬ IsMAR X_obs X_ms M μ) ∧
    (∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (S : Ω → Fin 2) (X_obs : Ω → Unit) (X_ms : Ω → Fin 2) (M : Ω → Fin 2),
      IsProbabilityMeasure μ ∧
      (∀ s : Fin 2, μ (S ⁻¹' {s}) ≠ 0) ∧
      IsMCAR (fun ω ↦ (X_obs ω, X_ms ω)) M μ ∧ IsMAR X_obs X_ms M μ ∧
      (∀ s : Fin 2, ¬ IsMCAR (fun ω ↦ (X_obs ω, X_ms ω)) M (μ[|S ⁻¹' {s}])) ∧
      (∀ s : Fin 2, ¬ IsMAR X_obs X_ms M (μ[|S ⁻¹' {s}]))) :=
  ⟨exists_groupMCAR_not_popMCAR, exists_popMCAR_not_groupMCAR⟩

end Lemma1

end Papers.arxiv_2109_10431
