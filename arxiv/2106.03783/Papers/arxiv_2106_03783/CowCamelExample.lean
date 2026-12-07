module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Federici, Ryota Tomioka, Patrick
   Forré, "An Information-theoretic Approach to Distribution Shifts", arXiv:2106.03783 (v2),
   https://arxiv.org/abs/2106.03783. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_03783.Defs
public import Papers.arxiv_2106_03783.CriteriaAndPriorShift
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import PaperLib.InformationTheory.Entropy.Conditional

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import TauCeti.InformationTheory.KullbackLeibler.Finite
import Mathlib.Basic.Real.Basic

/-!
# Cow/Camel Lack-of-Training-Diversity Example (`arXiv:2106.03783v2`, Appendix G)

Formalization of Appendix G (`app:pred_info`, `sections/neurips/appendix.tex:672-719`) of
Federici, Tomioka, and Forré, *"An Information-theoretic Approach to Distribution Shifts"*
(`arXiv:2106.03783v2`), using standard Lean axioms.

The sample space `CowCamelSample := Bool × Bool × Bool × Fin 3 × Bool` models `(A, B, Y, E, T)`:
animal features `A` (`false` = patches/cow, `true` = humps/camel), background `B`
(`false` = grass, `true` = sand), label `Y` (`false` = cow, `true` = camel), location `E : Fin 3`,
and selection `T` (`true` for training locations `E ∈ {0, 1}` with total weight `1/2`; `false` for
unseen test location `E = 2` with weight `1/2`). On `E ∈ {0, 1}`, all cows appear on grass and
all camels appear on sand, whereas on `E = 2`, `B` is independent of `A = Y`.

## Main declarations

* `CowCamelSample`, `cowA`, `cowB`, `cowY`, `cowE`, `cowT`, `cowX`, `cowTrainPMF`, `cowTestPMF`,
  `cowCamelPMF`, `cowCamelMeasure`: finite probability space and selection splits.
* `mutualInfoRV_cowY_cowA_train`, `mutualInfoRV_cowY_cowB_train`, `mutualInfoRV_cowY_cowX_train`,
  `train_predictive_info_eq`: $I_{t=1}(Y; A) = I_{t=1}(Y; B) = I_{t=1}(Y; (A, B)) = \log 2$.
* `indepFun_cowY_cowB_test`, `mutualInfoRV_cowY_cowB_test`, `test_predictive_info_strict_lt`,
  `condEntropyRVReal_cowY_cowB_test`, `condEntropyRVReal_cowY_cowA_test`,
  `condEntropyRVReal_cowY_cowA_lt_cowB_test`: test failure $I_{t=0}(Y; B) = 0 < \log 2 =
  I_{t=0}(Y; A) = I_{t=0}(Y; (A, B))$ and $H_{t=0}(Y \mid B) = \log 2 > 0 = H_{t=0}(Y \mid A)$.
* `indepFun_cowY_cowB_cowE_train`, `cond_cowY_cowB_given_cowE_train`,
  `condDistrib_cowY_cowB_given_cowE_train`, `condMutualInfoRV_cowY_cowE_given_cowB_train`,
  `condMutualInfoRV_cowE_cowB_given_cowY_train`, `suffReg_qZX_B_eq_zero`, `sepReg_qZX_B_eq_zero`,
  `indepReg_qZX_B_eq_zero`: background joint stability on training locations `e = 0, 1` and
  simultaneous vanishing of `suffReg`, `sepReg`, and `indepReg` for `qZX_B`.
* `condMutualInfoRV_cowY_cowE_given_cowB_pos`, `condMutualInfoRV_cowE_cowB_given_cowY_pos`,
  `condMutualInfoRV_latent_concept_shift_qZX_B_pos`, `condMutualInfoRV_global_suff_qZX_A`,
  `condMutualInfoRV_global_sep_qZX_A`, `condMutualInfoRV_latent_concept_shift_qZX_A_zero`,
  `testError_pos_of_trainError_eq_zero_qZX_B`: global instability, positive latent concept shift,
  contrast with `qZX_A`, and unavoidable OOD failure for zero-train-error `qZX_B` predictors.

## Source correspondence

* Appendix G (`sections/neurips/appendix.tex:672-719`, ``): all declarations.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2106_03783

/-! ### Sample space, random variables, and joint distribution -/

section Setup

/-- Sample space `(A, B, Y, E, T)` for the cow/camel counterexample: animal feature `A`,
background `B`, label `Y`, environment `E : Fin 3`, and training selection `T`. -/
abbrev CowCamelSample := Bool × Bool × Bool × Fin 3 × Bool

/-- Animal feature coordinate `A` (`false` = patches, `true` = humps). -/
def cowA (ω : CowCamelSample) : Bool := ω.1

/-- Definitional unfolding of `cowA`. -/
theorem cowA_def (ω : CowCamelSample) : cowA ω = ω.1 := by rfl

/-- Background coordinate `B` (`false` = grass, `true` = sand). -/
def cowB (ω : CowCamelSample) : Bool := ω.2.1

/-- Definitional unfolding of `cowB`. -/
theorem cowB_def (ω : CowCamelSample) : cowB ω = ω.2.1 := by rfl

/-- Class label coordinate `Y` (`false` = cow, `true` = camel). -/
def cowY (ω : CowCamelSample) : Bool := ω.2.2.1

/-- Definitional unfolding of `cowY`. -/
theorem cowY_def (ω : CowCamelSample) : cowY ω = ω.2.2.1 := by rfl

/-- Environment/location coordinate `E : Fin 3` (`0, 1` in training, `2` unseen test). -/
def cowE (ω : CowCamelSample) : Fin 3 := ω.2.2.2.1

/-- Definitional unfolding of `cowE`. -/
theorem cowE_def (ω : CowCamelSample) : cowE ω = ω.2.2.2.1 := by rfl

/-- Selection coordinate `T` (`true` on training locations `0, 1`; `false` on test location `2`).
-/
def cowT (ω : CowCamelSample) : Bool := ω.2.2.2.2

/-- Definitional unfolding of `cowT`. -/
theorem cowT_def (ω : CowCamelSample) : cowT ω = ω.2.2.2.2 := by rfl

/-- Combined input observation `X = (A, B)`. -/
def cowX (ω : CowCamelSample) : Bool × Bool := (cowA ω, cowB ω)

/-- Definitional unfolding of `cowX`. -/
theorem cowX_def (ω : CowCamelSample) : cowX ω = (cowA ω, cowB ω) := by rfl

/-- Measurability of `cowA`. -/
@[fun_prop]
theorem measurable_cowA : Measurable cowA := measurable_fst

/-- Measurability of `cowB`. -/
@[fun_prop]
theorem measurable_cowB : Measurable cowB := measurable_fst.comp measurable_snd

/-- Measurability of `cowY`. -/
@[fun_prop]
theorem measurable_cowY : Measurable cowY :=
  measurable_fst.comp (measurable_snd.comp measurable_snd)

/-- Measurability of `cowE`. -/
@[fun_prop]
theorem measurable_cowE : Measurable cowE :=
  measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))

/-- Measurability of `cowT`. -/
@[fun_prop]
theorem measurable_cowT : Measurable cowT :=
  measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))

/-- Measurability of `cowX`. -/
@[fun_prop]
theorem measurable_cowX : Measurable cowX := measurable_cowA.prodMk measurable_cowB

/-- Conditional training PMF weights on `CowCamelSample`: uniform `1/4` over `(a, b, y, e, true)`
with `e ∈ {0, 1}` and `a = b = y`. -/
def cowTrainWeight (ω : CowCamelSample) : ℝ≥0∞ :=
  if ω.2.2.2.2 = true ∧ ω.2.2.2.1 ≠ 2 ∧ ω.1 = ω.2.2.1 ∧ ω.2.1 = ω.2.2.1 then
    (4 : ℝ≥0∞)⁻¹
  else 0

/-- Definitional unfolding of `cowTrainWeight`. -/
theorem cowTrainWeight_def (ω : CowCamelSample) :
    cowTrainWeight ω =
      if ω.2.2.2.2 = true ∧ ω.2.2.2.1 ≠ 2 ∧ ω.1 = ω.2.2.1 ∧ ω.2.1 = ω.2.2.1 then
        (4 : ℝ≥0∞)⁻¹
      else 0 := by rfl

/-- Conditional test PMF weights on `CowCamelSample`: uniform `1/4` over `(a, b, y, 2, false)`
with `a = y`. -/
def cowTestWeight (ω : CowCamelSample) : ℝ≥0∞ :=
  if ω.2.2.2.2 = false ∧ ω.2.2.2.1 = 2 ∧ ω.1 = ω.2.2.1 then
    (4 : ℝ≥0∞)⁻¹
  else 0

/-- Definitional unfolding of `cowTestWeight`. -/
theorem cowTestWeight_def (ω : CowCamelSample) :
    cowTestWeight ω =
      if ω.2.2.2.2 = false ∧ ω.2.2.2.1 = 2 ∧ ω.1 = ω.2.2.1 then
        (4 : ℝ≥0∞)⁻¹
      else 0 := by rfl

/-- Full joint PMF weights on `CowCamelSample`: equal mixture `1/8` over the 4 training states
(`E ∈ {0, 1}`, `A = B = Y`, `T = true`) and 4 test states (`E = 2`, `A = Y`, `T = false`). -/
def cowCamelWeight (ω : CowCamelSample) : ℝ≥0∞ :=
  if (ω.2.2.2.2 = decide (ω.2.2.2.1 ≠ 2)) ∧ (ω.1 = ω.2.2.1) ∧
      (ω.2.2.2.2 = true → ω.2.1 = ω.2.2.1) then
    (8 : ℝ≥0∞)⁻¹
  else 0

/-- Definitional unfolding of `cowCamelWeight`. -/
theorem cowCamelWeight_def (ω : CowCamelSample) :
    cowCamelWeight ω =
      if (ω.2.2.2.2 = decide (ω.2.2.2.1 ≠ 2)) ∧ (ω.1 = ω.2.2.1) ∧
          (ω.2.2.2.2 = true → ω.2.1 = ω.2.2.1) then
        (8 : ℝ≥0∞)⁻¹
      else 0 := by rfl

private lemma ennreal_four_inv_sum : (4 : ℝ≥0∞)⁻¹ + 4⁻¹ + (4⁻¹ + 4⁻¹) = 1 := by
  rw [show (4 : ℝ≥0∞)⁻¹ + 4⁻¹ + (4⁻¹ + 4⁻¹) =
      ((4⁻¹ + 4⁻¹ + (4⁻¹ + 4⁻¹) : ℝ≥0) : ℝ≥0∞) by simp,
    show (4⁻¹ + 4⁻¹ + (4⁻¹ + 4⁻¹) : ℝ≥0) = 1 by norm_num]
  simp

private lemma cowCamelWeight_eq_mix (ω : CowCamelSample) :
    cowCamelWeight ω =
      (2 : ℝ≥0∞)⁻¹ * cowTrainWeight ω + (2 : ℝ≥0∞)⁻¹ * cowTestWeight ω := by
  rcases ω with ⟨a, b, y, e, t⟩
  cases a <;> cases b <;> cases y <;> fin_cases e <;> cases t <;>
    simp [cowCamelWeight_def, cowTrainWeight_def, cowTestWeight_def] <;>
    norm_num [← ENNReal.mul_inv]

private lemma sum_cowTrainWeight : ∑ ω : CowCamelSample, cowTrainWeight ω = 1 := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_bool, cowTrainWeight_def]
  norm_num
  exact ennreal_four_inv_sum

private lemma sum_cowTestWeight : ∑ ω : CowCamelSample, cowTestWeight ω = 1 := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_bool, cowTestWeight_def]
  norm_num
  exact ennreal_four_inv_sum

private lemma sum_cowCamelWeight : ∑ ω : CowCamelSample, cowCamelWeight ω = 1 := by
  simp_rw [cowCamelWeight_eq_mix, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_cowTrainWeight, sum_cowTestWeight, mul_one]
  exact ENNReal.inv_two_add_inv_two

/-- Training distribution `p(· | t = 1)` as a `PMF CowCamelSample`. -/
def cowTrainPMF : PMF CowCamelSample :=
  PMF.ofFintype cowTrainWeight sum_cowTrainWeight

/-- Definitional unfolding of `cowTrainPMF`. -/
theorem cowTrainPMF_def : (cowTrainPMF : CowCamelSample → ℝ≥0∞) = cowTrainWeight := by rfl

/-- Evaluation of `cowTrainPMF`. -/
@[simp]
theorem cowTrainPMF_apply (ω : CowCamelSample) : cowTrainPMF ω = cowTrainWeight ω := by rfl

/-- Test distribution `p(· | t = 0)` as a `PMF CowCamelSample`. -/
def cowTestPMF : PMF CowCamelSample :=
  PMF.ofFintype cowTestWeight sum_cowTestWeight

/-- Definitional unfolding of `cowTestPMF`. -/
theorem cowTestPMF_def : (cowTestPMF : CowCamelSample → ℝ≥0∞) = cowTestWeight := by rfl

/-- Evaluation of `cowTestPMF`. -/
@[simp]
theorem cowTestPMF_apply (ω : CowCamelSample) : cowTestPMF ω = cowTestWeight ω := by rfl

/-- Full joint distribution `p(A, B, Y, E, T)` for Appendix G as a `PMF CowCamelSample`. -/
def cowCamelPMF : PMF CowCamelSample :=
  PMF.ofFintype cowCamelWeight sum_cowCamelWeight

/-- Definitional unfolding of `cowCamelPMF`. -/
theorem cowCamelPMF_def : (cowCamelPMF : CowCamelSample → ℝ≥0∞) = cowCamelWeight := by rfl

/-- Evaluation of `cowCamelPMF`. -/
@[simp]
theorem cowCamelPMF_apply (ω : CowCamelSample) : cowCamelPMF ω = cowCamelWeight ω := by rfl

/-- Joint probability measure `cowCamelMeasure := cowCamelPMF.toMeasure`. -/
def cowCamelMeasure : Measure CowCamelSample := cowCamelPMF.toMeasure

/-- Definitional unfolding of `cowCamelMeasure`. -/
theorem cowCamelMeasure_def : cowCamelMeasure = cowCamelPMF.toMeasure := by rfl

/-- `cowCamelMeasure` is a probability measure. -/
instance instIsProbabilityMeasureCowCamelMeasure : IsProbabilityMeasure cowCamelMeasure := by
  rw [cowCamelMeasure_def]
  infer_instance

end Setup

/-! ### Selection splits, environment marginals, and pushforward representations -/

section MarginalsAndSplits

private def phiTrain : Bool × Bool → CowCamelSample :=
  fun p ↦ (p.1, p.1, p.1, cond p.2 1 0, true)

private def phiTest : Bool × Bool → CowCamelSample :=
  fun p ↦ (p.1, p.2, p.1, 2, false)

private lemma cowCamelPMF_eq_mix :
    cowCamelPMF =
      cowTrainPMF.mix (show (2⁻¹ : ℝ≥0) + 2⁻¹ = 1 by ext; norm_num) cowTestPMF := by
  ext ω
  simp [PMF.mix_apply, cowCamelWeight_eq_mix]

private lemma cowCamelMeasure_eq_mix :
    cowCamelMeasure =
      (2⁻¹ : ℝ≥0) • cowTrainPMF.toMeasure + (2⁻¹ : ℝ≥0) • cowTestPMF.toMeasure := by
  rw [cowCamelMeasure_def, cowCamelPMF_eq_mix, PMF.toMeasure_mix]

private lemma cowTrainPMF_toMeasure_trainEvent :
    cowTrainPMF.toMeasure (cowT ⁻¹' {true}) = 1 ∧
      cowTrainPMF.toMeasure (cowT ⁻¹' {false}) = 0 := by
  have h1 : cowTrainPMF.toMeasure (cowT ⁻¹' {false}) = 0 := by
    rw [PMF.toMeasure_apply_fintype]
    refine Finset.sum_eq_zero fun ω _ ↦ ?_
    by_cases hω : ω ∈ cowT ⁻¹' {false}
    · rw [Set.indicator_of_mem hω, cowTrainPMF_apply, cowTrainWeight_def]
      have hT : ω.2.2.2.2 = false := by simpa [cowT_def] using hω
      simp [hT]
    · simp [hω]
  have h2 : cowTrainPMF.toMeasure (cowT ⁻¹' {true}) = 1 := by
    have hsum := measure_preimage_false_add_true (P := cowTrainPMF.toMeasure) measurable_cowT
    rw [h1, zero_add] at hsum
    exact hsum
  exact ⟨h2, h1⟩

private lemma cowTestPMF_toMeasure_testEvent :
    cowTestPMF.toMeasure (cowT ⁻¹' {false}) = 1 ∧
      cowTestPMF.toMeasure (cowT ⁻¹' {true}) = 0 := by
  have h1 : cowTestPMF.toMeasure (cowT ⁻¹' {true}) = 0 := by
    rw [PMF.toMeasure_apply_fintype]
    refine Finset.sum_eq_zero fun ω _ ↦ ?_
    by_cases hω : ω ∈ cowT ⁻¹' {true}
    · rw [Set.indicator_of_mem hω, cowTestPMF_apply, cowTestWeight_def]
      have hT : ω.2.2.2.2 = true := by simpa [cowT_def] using hω
      simp [hT]
    · simp [hω]
  have h2 : cowTestPMF.toMeasure (cowT ⁻¹' {false}) = 1 := by
    have hsum := measure_preimage_false_add_true (P := cowTestPMF.toMeasure) measurable_cowT
    rw [h1, add_zero] at hsum
    exact hsum
  exact ⟨h2, h1⟩

/-- Selection probability `p(t = 1) = 1/2`. -/
theorem cowCamelMeasure_train_event : cowCamelMeasure (cowT ⁻¹' {true}) = 2⁻¹ := by
  rw [cowCamelMeasure_eq_mix, add_apply, smul_apply, smul_apply,
    cowTrainPMF_toMeasure_trainEvent.1, cowTestPMF_toMeasure_testEvent.2]
  simp [ENNReal.smul_def]

/-- Non-selection probability `p(t = 0) = 1/2`. -/
theorem cowCamelMeasure_test_event : cowCamelMeasure (cowT ⁻¹' {false}) = 2⁻¹ := by
  rw [cowCamelMeasure_eq_mix, add_apply, smul_apply, smul_apply,
    cowTrainPMF_toMeasure_trainEvent.2, cowTestPMF_toMeasure_testEvent.1]
  simp [ENNReal.smul_def]

/-- Minimum selection class weight `α = min{p(t = 0), p(t = 1)} = 1/2`. -/
theorem selectionMinWeight_cowCamel : selectionMinWeight cowT cowCamelMeasure = 2⁻¹ := by
  rw [selectionMinWeight_def, cowCamelMeasure_test_event, cowCamelMeasure_train_event, min_self]

/-- Exact training measure: `trainMeasure cowT cowCamelMeasure = cowTrainPMF.toMeasure`. -/
theorem trainMeasure_cowCamel :
    trainMeasure cowT cowCamelMeasure = cowTrainPMF.toMeasure := by
  rw [trainMeasure_def]
  ext s hs
  rw [ProbabilityTheory.cond_apply (measurable_cowT (measurableSet_singleton true)),
    cowCamelMeasure_train_event, cowCamelMeasure_eq_mix]
  have htest_inter : cowTestPMF.toMeasure (cowT ⁻¹' {true} ∩ s) = 0 :=
    measure_mono_null Set.inter_subset_left cowTestPMF_toMeasure_testEvent.2
  have htrain_inter : cowTrainPMF.toMeasure (cowT ⁻¹' {true} ∩ s) = cowTrainPMF.toMeasure s := by
    have hc : (cowT ⁻¹' {true})ᶜ = cowT ⁻¹' {false} := by
      ext ω; cases cowT ω <;> simp
    have hdiff : cowTrainPMF.toMeasure (s \ (cowT ⁻¹' {true})) = 0 :=
      measure_mono_null (fun ω hω ↦ by simpa [hc] using hω.2) cowTrainPMF_toMeasure_trainEvent.2
    rw [← measure_inter_add_sdiff s (measurable_cowT (measurableSet_singleton true)), hdiff,
      add_zero, Set.inter_comm]
  simp only [add_apply, smul_apply, ENNReal.smul_def, smul_eq_mul, htest_inter, htrain_inter,
    mul_zero, add_zero]
  rw [ENNReal.coe_inv (by norm_num), ENNReal.coe_ofNat, inv_inv, ← mul_assoc,
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]

/-- Exact test measure: `testMeasure cowT cowCamelMeasure = cowTestPMF.toMeasure`. -/
theorem testMeasure_cowCamel :
    testMeasure cowT cowCamelMeasure = cowTestPMF.toMeasure := by
  rw [testMeasure_def]
  ext s hs
  rw [ProbabilityTheory.cond_apply (measurable_cowT (measurableSet_singleton false)),
    cowCamelMeasure_test_event, cowCamelMeasure_eq_mix]
  have htrain_inter : cowTrainPMF.toMeasure (cowT ⁻¹' {false} ∩ s) = 0 :=
    measure_mono_null Set.inter_subset_left cowTrainPMF_toMeasure_trainEvent.2
  have htest_inter : cowTestPMF.toMeasure (cowT ⁻¹' {false} ∩ s) = cowTestPMF.toMeasure s := by
    have hc : (cowT ⁻¹' {false})ᶜ = cowT ⁻¹' {true} := by
      ext ω; cases cowT ω <;> simp
    have hdiff : cowTestPMF.toMeasure (s \ (cowT ⁻¹' {false})) = 0 :=
      measure_mono_null (fun ω hω ↦ by simpa [hc] using hω.2) cowTestPMF_toMeasure_testEvent.2
    rw [← measure_inter_add_sdiff s (measurable_cowT (measurableSet_singleton false)), hdiff,
      add_zero, Set.inter_comm]
  simp only [add_apply, smul_apply, ENNReal.smul_def, smul_eq_mul, htrain_inter, htest_inter,
    mul_zero, zero_add]
  rw [ENNReal.coe_inv (by norm_num), ENNReal.coe_ofNat, inv_inv, ← mul_assoc,
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]

private lemma isProbabilityMeasure_train :
    IsProbabilityMeasure (trainMeasure cowT cowCamelMeasure) := by
  rw [trainMeasure_cowCamel]
  infer_instance

private lemma isProbabilityMeasure_test :
    IsProbabilityMeasure (testMeasure cowT cowCamelMeasure) := by
  rw [testMeasure_cowCamel]
  infer_instance

private lemma cowTrainPMF_toMeasure_eq_map :
    cowTrainPMF.toMeasure = (uniformBoolMeasure.prod uniformBoolMeasure).map phiTrain := by
  refine Measure.ext_of_singleton fun ⟨a, b, y, e, t⟩ ↦ ?_
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), cowTrainPMF_apply,
    Measure.map_apply Measurable.of_discrete (measurableSet_singleton _)]
  have hpre : (phiTrain ⁻¹' {(a, b, y, e, t)}) =
      if t = true ∧ e ≠ 2 ∧ a = y ∧ b = y then {(y, decide (e = 1))} else ∅ := by
    ext ⟨u, v⟩
    cases a <;> cases b <;> cases y <;> fin_cases e <;> cases t <;> cases u <;> cases v <;>
      simp [phiTrain]
  rw [hpre]
  split_ifs with h
  · rw [← Set.singleton_prod_singleton, Measure.prod_prod, uniformBoolMeasure_singleton,
      uniformBoolMeasure_singleton, cowTrainWeight_def,
      ite_eq_left_iff.mpr (fun hn ↦ absurd h hn),
      ← ENNReal.mul_inv (by norm_num) (by norm_num)]
    norm_num
  · rw [measure_empty, cowTrainWeight_def, ite_eq_right_iff.mpr (fun hp ↦ absurd hp h)]

private lemma cowTestPMF_toMeasure_eq_map :
    cowTestPMF.toMeasure = (uniformBoolMeasure.prod uniformBoolMeasure).map phiTest := by
  refine Measure.ext_of_singleton fun ⟨a, b, y, e, t⟩ ↦ ?_
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), cowTestPMF_apply,
    Measure.map_apply Measurable.of_discrete (measurableSet_singleton _)]
  have hpre : (phiTest ⁻¹' {(a, b, y, e, t)}) =
      if t = false ∧ e = 2 ∧ a = y then {(y, b)} else ∅ := by
    ext ⟨u, v⟩
    cases a <;> cases b <;> cases y <;> fin_cases e <;> cases t <;> cases u <;> cases v <;>
      simp [phiTest]
  rw [hpre]
  split_ifs with h
  · rw [← Set.singleton_prod_singleton, Measure.prod_prod, uniformBoolMeasure_singleton,
      uniformBoolMeasure_singleton, cowTestWeight_def, ite_eq_left_iff.mpr (fun hn ↦ absurd h hn),
      ← ENNReal.mul_inv (by norm_num) (by norm_num)]
    norm_num
  · rw [measure_empty, cowTestWeight_def, ite_eq_right_iff.mpr (fun hp ↦ absurd hp h)]

private lemma trainMeasure_eq_map_phiTrain :
    trainMeasure cowT cowCamelMeasure =
      (uniformBoolMeasure.prod uniformBoolMeasure).map phiTrain :=
  trainMeasure_cowCamel.trans cowTrainPMF_toMeasure_eq_map

private lemma testMeasure_eq_map_phiTest :
    testMeasure cowT cowCamelMeasure =
      (uniformBoolMeasure.prod uniformBoolMeasure).map phiTest :=
  testMeasure_cowCamel.trans cowTestPMF_toMeasure_eq_map

/-- Marginal environment probabilities `p(E = 0) = 1/4`, `p(E = 1) = 1/4`, `p(E = 2) = 1/2`. -/
theorem cowCamelMeasure_cowE_marginals :
    cowCamelMeasure (cowE ⁻¹' {0}) = 4⁻¹ ∧
      cowCamelMeasure (cowE ⁻¹' {1}) = 4⁻¹ ∧
      cowCamelMeasure (cowE ⁻¹' {2}) = 2⁻¹ := by
  have heval (k : Fin 3) :
      cowCamelMeasure (cowE ⁻¹' {k}) =
        (2⁻¹ : ℝ≥0∞) * (uniformBoolMeasure.prod uniformBoolMeasure)
          ((cowE ∘ phiTrain) ⁻¹' {k}) +
        (2⁻¹ : ℝ≥0∞) * (uniformBoolMeasure.prod uniformBoolMeasure)
          ((cowE ∘ phiTest) ⁻¹' {k}) := by
    rw [cowCamelMeasure_eq_mix, add_apply, smul_apply, smul_apply,
      cowTrainPMF_toMeasure_eq_map, cowTestPMF_toMeasure_eq_map,
      Measure.map_apply Measurable.of_discrete (measurable_cowE (measurableSet_singleton k)),
      Measure.map_apply Measurable.of_discrete (measurable_cowE (measurableSet_singleton k)),
      ENNReal.smul_def, ENNReal.smul_def, smul_eq_mul, smul_eq_mul,
      ENNReal.coe_inv (by norm_num), ENNReal.coe_ofNat, Set.preimage_comp, Set.preimage_comp]
  have htr0 : (cowE ∘ phiTrain) ⁻¹' {0} = (Set.univ : Set Bool) ×ˢ {false} := by
    ext ⟨u, v⟩; cases v <;> simp [cowE_def, phiTrain]
  have htr1 : (cowE ∘ phiTrain) ⁻¹' {1} = (Set.univ : Set Bool) ×ˢ {true} := by
    ext ⟨u, v⟩; cases v <;> simp [cowE_def, phiTrain]
  have htr2 : (cowE ∘ phiTrain) ⁻¹' {2} = ∅ := by
    ext ⟨u, v⟩; cases v <;> simp [cowE_def, phiTrain]
  have hte0 : (cowE ∘ phiTest) ⁻¹' {0} = ∅ := by
    ext ⟨u, v⟩; simp [cowE_def, phiTest]
  have hte1 : (cowE ∘ phiTest) ⁻¹' {1} = ∅ := by
    ext ⟨u, v⟩; simp [cowE_def, phiTest]
  have hte2 : (cowE ∘ phiTest) ⁻¹' {2} = (Set.univ : Set Bool) ×ˢ Set.univ := by
    ext ⟨u, v⟩; simp [cowE_def, phiTest]
  refine ⟨?_, ?_, ?_⟩
  · rw [heval 0, htr0, hte0, measure_empty, mul_zero, add_zero, Measure.prod_prod,
      measure_univ, one_mul, uniformBoolMeasure_singleton,
      ← ENNReal.mul_inv (by norm_num) (by norm_num)]
    norm_num
  · rw [heval 1, htr1, hte1, measure_empty, mul_zero, add_zero, Measure.prod_prod,
      measure_univ, one_mul, uniformBoolMeasure_singleton,
      ← ENNReal.mul_inv (by norm_num) (by norm_num)]
    norm_num
  · rw [heval 2, htr2, hte2, measure_empty, mul_zero, zero_add, Measure.prod_prod,
      measure_univ, mul_one, mul_one]

/-- Conditional distribution `p(A, B, Y | E = e)` on training environments `e ∈ {0, 1}` puts mass
`1/2` on `(false, false, false)` and `1/2` on `(true, true, true)`. -/
theorem cowCamelMeasure_cond_env_zero_one (e : Fin 3) (he : e = 0 ∨ e = 1) :
    (ProbabilityTheory.cond cowCamelMeasure (cowE ⁻¹' {e})).map
        (fun ω ↦ (cowA ω, cowB ω, cowY ω)) =
      uniformBoolMeasure.map (fun b : Bool ↦ (b, b, b)) := by
  have hepos : cowCamelMeasure (cowE ⁻¹' {e}) = 4⁻¹ := by
    rcases he with rfl | rfl
    · exact cowCamelMeasure_cowE_marginals.1
    · exact cowCamelMeasure_cowE_marginals.2.1
  refine Measure.ext_of_singleton fun ⟨a, b, y⟩ ↦ ?_
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton _),
    ProbabilityTheory.cond_apply (measurable_cowE (measurableSet_singleton e)), hepos,
    Measure.map_apply Measurable.of_discrete (measurableSet_singleton _), cowCamelMeasure_def]
  have hLHS : cowCamelPMF.toMeasure (cowE ⁻¹' {e} ∩
        (fun ω ↦ (cowA ω, cowB ω, cowY ω)) ⁻¹' {(a, b, y)}) =
      if a = b ∧ b = y then (8 : ℝ≥0∞)⁻¹ else 0 := by
    rw [PMF.toMeasure_apply_fintype]
    rcases he with rfl | rfl <;> cases a <;> cases b <;> cases y <;>
      simp [Fintype.sum_prod_type, Fin.sum_univ_three, cowE_def, cowA_def,
        cowB_def, cowY_def, cowCamelWeight_def]
  have hRHS : uniformBoolMeasure ((fun b : Bool ↦ (b, b, b)) ⁻¹' {(a, b, y)}) =
      if a = b ∧ b = y then (2 : ℝ≥0∞)⁻¹ else 0 := by
    cases a <;> cases b <;> cases y
    · rw [show (fun b : Bool ↦ (b, b, b)) ⁻¹' {(false, false, false)} = {false} by
        ext z; cases z <;> simp, uniformBoolMeasure_singleton]; simp
    all_goals
      try (rw [show (fun b : Bool ↦ (b, b, b)) ⁻¹' {(true, true, true)} = {true} by
        ext z; cases z <;> simp, uniformBoolMeasure_singleton]; simp)
    all_goals
      rw [show (fun b : Bool ↦ (b, b, b)) ⁻¹' _ = ∅ by ext z; cases z <;> simp, measure_empty]
      simp
  rw [hLHS, hRHS]
  by_cases h : a = b ∧ b = y
  · simp only [h, true_and, ↓reduceIte, inv_inv]
    rw [show (8 : ℝ≥0∞)⁻¹ = (4 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ by
        rw [← ENNReal.mul_inv (by norm_num) (by norm_num)]; norm_num,
      ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  · simp [h]

/-- Conditional distribution `p(A, B, Y | E = 2)` on the test environment `E = 2` has `A = Y`
uniform `Ber(1/2)` independent of `B ~ Ber(1/2)`. -/
theorem cowCamelMeasure_cond_env_two :
    (ProbabilityTheory.cond cowCamelMeasure (cowE ⁻¹' {2})).map
        (fun ω ↦ (cowA ω, cowB ω, cowY ω)) =
      (uniformBoolMeasure.prod uniformBoolMeasure).map
        (fun p : Bool × Bool ↦ (p.1, p.2, p.1)) := by
  have hcond : ProbabilityTheory.cond cowCamelMeasure (cowE ⁻¹' {2}) =
      testMeasure cowT cowCamelMeasure := by
    rw [ProbabilityTheory.cond, testMeasure_def, ProbabilityTheory.cond,
      cowCamelMeasure_cowE_marginals.2.2, cowCamelMeasure_test_event]
    congr 1
    ext s hs
    rw [Measure.restrict_apply hs, Measure.restrict_apply hs,
      cowCamelMeasure_def, cowCamelPMF.toMeasure_apply_fintype,
      cowCamelPMF.toMeasure_apply_fintype]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    by_cases hω : cowCamelPMF ω = 0
    · classical
      simp only [Set.indicator_apply, hω, ite_self]
    · have hsupp : ω.2.2.2.2 = decide (ω.2.2.2.1 ≠ 2) := by
        rw [cowCamelPMF_apply, cowCamelWeight_def] at hω
        by_contra hne
        exact hω (ite_eq_right_iff.mpr fun h ↦ absurd h.1 hne)
      have heq : (ω ∈ s ∩ cowE ⁻¹' {2}) ↔ (ω ∈ s ∩ cowT ⁻¹' {false}) := by
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, cowE_def, cowT_def]
        rcases ω with ⟨a, b, y, e, t⟩
        fin_cases e <;> simp_all
      by_cases h1 : ω ∈ s ∩ cowE ⁻¹' {2}
      · rw [Set.indicator_of_mem h1, Set.indicator_of_mem (heq.1 h1)]
      · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem (mt heq.2 h1)]
  rw [hcond, testMeasure_eq_map_phiTest,
    Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  rfl

end MarginalsAndSplits

/-! ### Train predictive equality (`appendix.tex:685`) -/

section TrainPredictiveInfo

private lemma map_cowY_cowA_train :
    (trainMeasure cowT cowCamelMeasure).map (fun ω ↦ (cowY ω, cowA ω)) = diagonalBoolMeasure := by
  rw [trainMeasure_eq_map_phiTrain,
    Measure.map_map Measurable.of_discrete Measurable.of_discrete, diagonalBoolMeasure_def,
    show ((fun ω ↦ (cowY ω, cowA ω)) ∘ phiTrain) = (fun b : Bool ↦ (b, b)) ∘ Prod.fst from rfl,
    ← Measure.map_map Measurable.of_discrete measurable_fst,
    Measure.map_fst_prod, measure_univ, one_smul]

private lemma map_cowY_cowB_train :
    (trainMeasure cowT cowCamelMeasure).map (fun ω ↦ (cowY ω, cowB ω)) = diagonalBoolMeasure := by
  rw [trainMeasure_eq_map_phiTrain,
    Measure.map_map Measurable.of_discrete Measurable.of_discrete, diagonalBoolMeasure_def,
    show ((fun ω ↦ (cowY ω, cowB ω)) ∘ phiTrain) = (fun b : Bool ↦ (b, b)) ∘ Prod.fst from rfl,
    ← Measure.map_map Measurable.of_discrete measurable_fst,
    Measure.map_fst_prod, measure_univ, one_smul]

/-- On the training distribution, animal features carry $\log 2$ predictive information:
$I_{t=1}(Y; A) = \log 2$. -/
theorem mutualInfoRV_cowY_cowA_train :
    mutualInfoRV cowY cowA (trainMeasure cowT cowCamelMeasure) = ENNReal.ofReal (Real.log 2) := by
  rw [mutualInfoRV_def, map_cowY_cowA_train, mutualInfo_diagonalBoolMeasure]

/-- On the training distribution, background features carry $\log 2$ predictive information:
$I_{t=1}(Y; B) = \log 2$. -/
theorem mutualInfoRV_cowY_cowB_train :
    mutualInfoRV cowY cowB (trainMeasure cowT cowCamelMeasure) = ENNReal.ofReal (Real.log 2) := by
  rw [mutualInfoRV_def, map_cowY_cowB_train, mutualInfo_diagonalBoolMeasure]

/-- On the training distribution, the joint features $X = (A, B)$ carry $\log 2$ predictive
information: $I_{t=1}(Y; (A, B)) = \log 2$. -/
theorem mutualInfoRV_cowY_cowX_train :
    mutualInfoRV cowY cowX (trainMeasure cowT cowCamelMeasure) = ENNReal.ofReal (Real.log 2) := by
  have hprob := isProbabilityMeasure_train
  refine le_antisymm ?_ ?_
  · rw [mutualInfoRV_comm measurable_cowY.aemeasurable measurable_cowX.aemeasurable,
      mutualInfoRV_def]
    simpa [Fintype.card_bool] using
      mutualInfo_le_log_card ((trainMeasure cowT cowCamelMeasure).map fun ω ↦ (cowX ω, cowY ω))
  · rw [← mutualInfoRV_cowY_cowA_train]
    exact mutualInfoRV_comp_le measurable_cowY.aemeasurable measurable_cowX.aemeasurable
      measurable_id measurable_fst

/-- Train predictive equality (`appendix.tex:685`):
$I_{t=1}(Y; A) = I_{t=1}(Y; B) = I_{t=1}(Y; (A, B))$. -/
theorem train_predictive_info_eq :
    mutualInfoRV cowY cowA (trainMeasure cowT cowCamelMeasure) =
        mutualInfoRV cowY cowB (trainMeasure cowT cowCamelMeasure) ∧
      mutualInfoRV cowY cowB (trainMeasure cowT cowCamelMeasure) =
        mutualInfoRV cowY cowX (trainMeasure cowT cowCamelMeasure) :=
  ⟨mutualInfoRV_cowY_cowA_train.trans mutualInfoRV_cowY_cowB_train.symm,
    mutualInfoRV_cowY_cowB_train.trans mutualInfoRV_cowY_cowX_train.symm⟩

end TrainPredictiveInfo

/-! ### Test predictive failure (`appendix.tex:689-690`) -/

section TestPredictiveInfo

private lemma map_cowY_cowB_test :
    (testMeasure cowT cowCamelMeasure).map (fun ω ↦ (cowY ω, cowB ω)) =
      uniformBoolMeasure.prod uniformBoolMeasure := by
  rw [testMeasure_eq_map_phiTest,
    Measure.map_map Measurable.of_discrete Measurable.of_discrete,
    show ((fun ω ↦ (cowY ω, cowB ω)) ∘ phiTest) = id from rfl,
    Measure.map_id]

private lemma map_cowY_cowA_test :
    (testMeasure cowT cowCamelMeasure).map (fun ω ↦ (cowY ω, cowA ω)) = diagonalBoolMeasure := by
  rw [testMeasure_eq_map_phiTest,
    Measure.map_map Measurable.of_discrete Measurable.of_discrete, diagonalBoolMeasure_def,
    show ((fun ω ↦ (cowY ω, cowA ω)) ∘ phiTest) = (fun b : Bool ↦ (b, b)) ∘ Prod.fst from rfl,
    ← Measure.map_map Measurable.of_discrete measurable_fst,
    Measure.map_fst_prod, measure_univ, one_smul]

private lemma map_cowY_cowA_global :
    cowCamelMeasure.map (fun ω ↦ (cowY ω, cowA ω)) = diagonalBoolMeasure := by
  have htr : cowTrainPMF.toMeasure.map (fun ω ↦ (cowY ω, cowA ω)) = diagonalBoolMeasure :=
    trainMeasure_cowCamel ▸ map_cowY_cowA_train
  have hte : cowTestPMF.toMeasure.map (fun ω ↦ (cowY ω, cowA ω)) = diagonalBoolMeasure :=
    testMeasure_cowCamel ▸ map_cowY_cowA_test
  rw [cowCamelMeasure_eq_mix, Measure.map_add _ _ (measurable_cowY.prodMk measurable_cowA),
    Measure.map_smul _ (measurable_cowY.prodMk measurable_cowA).aemeasurable,
    Measure.map_smul _ (measurable_cowY.prodMk measurable_cowA).aemeasurable,
    htr, hte, ← add_smul,
    show (2⁻¹ : ℝ≥0) + (2⁻¹ : ℝ≥0) = 1 by ext; norm_num, one_smul]

private lemma condEntropyReal_diagonalBoolMeasure : condEntropyReal diagonalBoolMeasure = 0 := by
  rw [condEntropyReal_eq_zero_iff]
  intro y _
  refine ⟨y, ?_⟩
  rw [diagonalBoolMeasure_singleton, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
    snd_diagonalBoolMeasure, uniformBoolMeasure_singleton]

/-- On the test distribution, background is independent of the label: $Y \perp_{t=0} B$. -/
theorem indepFun_cowY_cowB_test :
    cowY ⟂ᵢ[testMeasure cowT cowCamelMeasure] cowB := by
  have hprob := isProbabilityMeasure_test
  refine (indepFun_iff_map_prod_eq_prod_map_map measurable_cowY.aemeasurable
    measurable_cowB.aemeasurable).2 ?_
  rw [← Measure.fst_map_prodMk₀ measurable_cowY.aemeasurable measurable_cowB.aemeasurable,
    ← Measure.snd_map_prodMk₀ measurable_cowY.aemeasurable measurable_cowB.aemeasurable,
    map_cowY_cowB_test, Measure.fst_prod, Measure.snd_prod]

/-- On the test distribution, background carries zero mutual information with the label:
$I_{t=0}(Y; B) = 0$. -/
theorem mutualInfoRV_cowY_cowB_test :
    mutualInfoRV cowY cowB (testMeasure cowT cowCamelMeasure) = 0 := by
  rw [mutualInfoRV_def, map_cowY_cowB_test, mutualInfo_prod]

/-- On the test distribution, animal features carry $\log 2$ mutual information with the label:
$I_{t=0}(Y; A) = \log 2$. -/
theorem mutualInfoRV_cowY_cowA_test :
    mutualInfoRV cowY cowA (testMeasure cowT cowCamelMeasure) = ENNReal.ofReal (Real.log 2) := by
  rw [mutualInfoRV_def, map_cowY_cowA_test, mutualInfo_diagonalBoolMeasure]

/-- On the test distribution, combined observations carry $\log 2$ mutual information with the
label: $I_{t=0}(Y; (A, B)) = \log 2$. -/
theorem mutualInfoRV_cowY_cowX_test :
    mutualInfoRV cowY cowX (testMeasure cowT cowCamelMeasure) = ENNReal.ofReal (Real.log 2) := by
  have hprob := isProbabilityMeasure_test
  refine le_antisymm ?_ ?_
  · rw [mutualInfoRV_comm measurable_cowY.aemeasurable measurable_cowX.aemeasurable,
      mutualInfoRV_def]
    simpa [Fintype.card_bool] using
      mutualInfo_le_log_card ((testMeasure cowT cowCamelMeasure).map fun ω ↦ (cowX ω, cowY ω))
  · rw [← mutualInfoRV_cowY_cowA_test]
    exact mutualInfoRV_comp_le measurable_cowY.aemeasurable measurable_cowX.aemeasurable
      measurable_id measurable_fst

/-- Test predictive failure (`appendix.tex:689`):
$I_{t=0}(Y; B) < I_{t=0}(Y; A) = I_{t=0}(Y; (A, B))$. -/
theorem test_predictive_info_strict_lt :
    mutualInfoRV cowY cowB (testMeasure cowT cowCamelMeasure) <
        mutualInfoRV cowY cowA (testMeasure cowT cowCamelMeasure) ∧
      mutualInfoRV cowY cowA (testMeasure cowT cowCamelMeasure) =
        mutualInfoRV cowY cowX (testMeasure cowT cowCamelMeasure) := by
  refine ⟨?_, mutualInfoRV_cowY_cowA_test.trans mutualInfoRV_cowY_cowX_test.symm⟩
  rw [mutualInfoRV_cowY_cowB_test, mutualInfoRV_cowY_cowA_test, ENNReal.ofReal_pos]
  exact Real.log_pos one_lt_two

/-- Test conditional entropy given background: $H_{t=0}(Y \mid B) = \log 2$. -/
theorem condEntropyRVReal_cowY_cowB_test :
    condEntropyRVReal cowY cowB (testMeasure cowT cowCamelMeasure) = Real.log 2 := by
  rw [condEntropyRVReal_def, map_cowY_cowB_test, condEntropyReal_prod,
    (shannonEntropyReal_eq_log_card_iff uniformBoolMeasure).2 (fun b ↦ by
      simp [Fintype.card_bool]), Fintype.card_bool]
  norm_num

/-- Test conditional entropy given animal features: $H_{t=0}(Y \mid A) = 0$. -/
theorem condEntropyRVReal_cowY_cowA_test :
    condEntropyRVReal cowY cowA (testMeasure cowT cowCamelMeasure) = 0 := by
  rw [condEntropyRVReal_def, map_cowY_cowA_test, condEntropyReal_diagonalBoolMeasure]

/-- Global conditional entropy given animal features: $H(Y \mid A) = 0$. -/
theorem condEntropyRVReal_cowY_cowA_global :
    condEntropyRVReal cowY cowA cowCamelMeasure = 0 := by
  rw [condEntropyRVReal_def, map_cowY_cowA_global, condEntropyReal_diagonalBoolMeasure]

/-- Strict conditional entropy inequality on test (`appendix.tex:690`):
$H_{t=0}(Y \mid A) < H_{t=0}(Y \mid B)$. -/
theorem condEntropyRVReal_cowY_cowA_lt_cowB_test :
    condEntropyRVReal cowY cowA (testMeasure cowT cowCamelMeasure) <
      condEntropyRVReal cowY cowB (testMeasure cowT cowCamelMeasure) := by
  rw [condEntropyRVReal_cowY_cowA_test, condEntropyRVReal_cowY_cowB_test]
  exact Real.log_pos one_lt_two

end TestPredictiveInfo

/-! ### Train background stability and vanishing criteria (`appendix.tex:694, 698`) -/

section TrainStabilityAndCriteria

/-- Spurious background encoder $q_{\mathrm{bg}}(z \mid (a, b)) = \delta_b$. -/
def qZX_B : Kernel (Bool × Bool) Bool := Kernel.deterministic Prod.snd measurable_snd

/-- Definitional unfolding of `qZX_B`. -/
theorem qZX_B_def : qZX_B = Kernel.deterministic Prod.snd measurable_snd := by rfl

/-- `qZX_B` is a Markov kernel. -/
instance instIsMarkovKernelQZX_B : IsMarkovKernel qZX_B := by
  rw [qZX_B_def]
  infer_instance

/-- Causal animal-feature encoder $q_{\mathrm{anim}}(z \mid (a, b)) = \delta_a$. -/
def qZX_A : Kernel (Bool × Bool) Bool := Kernel.deterministic Prod.fst measurable_fst

/-- Definitional unfolding of `qZX_A`. -/
theorem qZX_A_def : qZX_A = Kernel.deterministic Prod.fst measurable_fst := by rfl

/-- `qZX_A` is a Markov kernel. -/
instance instIsMarkovKernelQZX_A : IsMarkovKernel qZX_A := by
  rw [qZX_A_def]
  infer_instance

/-- Exact joint-law independence on training (`appendix.tex:694`):
`(cowY, cowB) ⟂ᵢ[trainMeasure cowT cowCamelMeasure] cowE`. -/
theorem indepFun_cowY_cowB_cowE_train :
    (fun ω ↦ (cowY ω, cowB ω)) ⟂ᵢ[trainMeasure cowT cowCamelMeasure] cowE := by
  have hprob := isProbabilityMeasure_train
  refine (indepFun_iff_map_prod_eq_prod_map_map
    (measurable_cowY.prodMk measurable_cowB).aemeasurable measurable_cowE.aemeasurable).2 ?_
  rw [trainMeasure_eq_map_phiTrain,
    Measure.map_map Measurable.of_discrete Measurable.of_discrete,
    Measure.map_map Measurable.of_discrete Measurable.of_discrete,
    Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  have hf1 :
      ((fun ω ↦ ((cowY ω, cowB ω), cowE ω)) ∘ phiTrain) =
        Prod.map (fun b : Bool ↦ (b, b)) (fun b : Bool ↦ cond b (1 : Fin 3) 0) := rfl
  have hf2 : ((fun ω ↦ (cowY ω, cowB ω)) ∘ phiTrain) = (fun b : Bool ↦ (b, b)) ∘ Prod.fst := rfl
  have hf3 : (cowE ∘ phiTrain) = (fun b : Bool ↦ cond b (1 : Fin 3) 0) ∘ Prod.snd := rfl
  rw [hf1, hf2, hf3,
    ← Measure.map_map Measurable.of_discrete measurable_fst,
    ← Measure.map_map Measurable.of_discrete measurable_snd,
    Measure.map_fst_prod, Measure.map_snd_prod, measure_univ, one_smul,
    Measure.map_prod_map _ _ Measurable.of_discrete Measurable.of_discrete]

private lemma trainMeasure_cowE_singleton (e : Fin 3) (he : e = 0 ∨ e = 1) :
    trainMeasure cowT cowCamelMeasure (cowE ⁻¹' {e}) = 2⁻¹ := by
  rw [trainMeasure_eq_map_phiTrain, Measure.map_apply Measurable.of_discrete
    (measurable_cowE (measurableSet_singleton e)), ← Set.preimage_comp]
  rcases he with rfl | rfl
  · rw [show (cowE ∘ phiTrain) ⁻¹' {0} = (Set.univ : Set Bool) ×ˢ {false} by
      ext ⟨u, v⟩; cases v <;> simp [cowE_def, phiTrain],
      Measure.prod_prod, measure_univ, one_mul, uniformBoolMeasure_singleton]
  · rw [show (cowE ∘ phiTrain) ⁻¹' {1} = (Set.univ : Set Bool) ×ˢ {true} by
      ext ⟨u, v⟩; cases v <;> simp [cowE_def, phiTrain],
      Measure.prod_prod, measure_univ, one_mul, uniformBoolMeasure_singleton]

/-- Exact conditional law equality across both training locations `e ∈ {0, 1}`
(`appendix.tex:694`): $p(Y, B \mid E = e, t = 1) = p(Y, B \mid t = 1)$. -/
theorem cond_cowY_cowB_given_cowE_train (e : Fin 3) (he : e = 0 ∨ e = 1) :
    (ProbabilityTheory.cond (trainMeasure cowT cowCamelMeasure) (cowE ⁻¹' {e})).map
        (fun ω ↦ (cowY ω, cowB ω)) =
      (trainMeasure cowT cowCamelMeasure).map (fun ω ↦ (cowY ω, cowB ω)) := by
  let μ := trainMeasure cowT cowCamelMeasure
  have hepos : μ (cowE ⁻¹' {e}) = 2⁻¹ := trainMeasure_cowE_singleton e he
  have hind := indepFun_iff_measure_inter_preimage_eq_mul.1 indepFun_cowY_cowB_cowE_train
  ext s hs
  rw [Measure.map_apply (measurable_cowY.prodMk measurable_cowB) hs,
    Measure.map_apply (measurable_cowY.prodMk measurable_cowB) hs,
    ProbabilityTheory.cond_apply (measurable_cowE (measurableSet_singleton e)), hepos,
    Set.inter_comm, hind s {e} hs (measurableSet_singleton e), hepos, inv_inv,
    mul_left_comm, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one]

/-- Exact regular conditional distribution equality across both training locations `e ∈ {0, 1}`:
`condDistrib (Y, B) E (trainMeasure ...) e = (trainMeasure ...).map (Y, B)`. -/
theorem condDistrib_cowY_cowB_given_cowE_train (e : Fin 3) (he : e = 0 ∨ e = 1) :
    condDistrib (fun ω ↦ (cowY ω, cowB ω)) cowE (trainMeasure cowT cowCamelMeasure) e =
      (trainMeasure cowT cowCamelMeasure).map (fun ω ↦ (cowY ω, cowB ω)) := by
  let μ := trainMeasure cowT cowCamelMeasure
  have hprob := isProbabilityMeasure_train
  have hYB : Measurable (fun ω ↦ (cowY ω, cowB ω)) := measurable_cowY.prodMk measurable_cowB
  have hae : condDistrib (fun ω ↦ (cowY ω, cowB ω)) cowE μ =ᵐ[μ.map cowE]
      Kernel.const (Fin 3) (μ.map fun ω ↦ (cowY ω, cowB ω)) := by
    refine condDistrib_ae_eq_of_measure_eq_compProd
      measurable_cowE.aemeasurable hYB.aemeasurable ?_
    rw [Measure.compProd_const]
    have hprod := (indepFun_iff_map_prod_eq_prod_map_map measurable_cowE.aemeasurable
      hYB.aemeasurable).1 indepFun_cowY_cowB_cowE_train.symm
    simpa only [Function.comp_def] using hprod
  have hepos : μ.map cowE {e} ≠ 0 := by
    rw [Measure.map_apply measurable_cowE (measurableSet_singleton e),
      trainMeasure_cowE_singleton e he]
    simp
  rw [Filter.EventuallyEq, ae_iff] at hae
  by_contra hne
  exact hepos (measure_mono_null (Set.singleton_subset_iff.2 hne) hae)

/-- Vanishing train sufficiency mutual information (`appendix.tex:698`):
$I_{t=1}(Y; E \mid B) = 0$. -/
theorem condMutualInfoRV_cowY_cowE_given_cowB_train :
    condMutualInfoRV cowY cowE cowB (trainMeasure cowT cowCamelMeasure) = 0 := by
  have hprob := isProbabilityMeasure_train
  rw [condMutualInfoRV_comm measurable_cowY.aemeasurable measurable_cowE.aemeasurable
    measurable_cowB.aemeasurable]
  exact condMutualInfoRV_eq_zero_of_indepFun measurable_cowE.aemeasurable
    measurable_cowY.aemeasurable measurable_cowB.aemeasurable indepFun_cowY_cowB_cowE_train.symm

/-- Vanishing train separation mutual information (`appendix.tex:698`):
$I_{t=1}(E; B \mid Y) = 0$. -/
theorem condMutualInfoRV_cowE_cowB_given_cowY_train :
    condMutualInfoRV cowE cowB cowY (trainMeasure cowT cowCamelMeasure) = 0 := by
  have hprob := isProbabilityMeasure_train
  exact condMutualInfoRV_eq_zero_of_indepFun measurable_cowE.aemeasurable
    measurable_cowB.aemeasurable measurable_cowY.aemeasurable
    (indepFun_cowY_cowB_cowE_train.symm.comp measurable_id measurable_swap)

private lemma encMeasure_deterministic_eq_map {Ω α ζ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace ζ] (P : Measure Ω) [IsFiniteMeasure P]
    {X : Ω → α} (hX : Measurable X) {g : α → ζ} (hg : Measurable g) :
    encMeasure P X hX (Kernel.deterministic g hg) = P.map (fun ω ↦ (ω, g (X ω))) := by
  ext s hs
  have hm : Measurable (fun ω ↦ (ω, g (X ω))) := measurable_id.prodMk (hg.comp hX)
  rw [encMeasure_def, Measure.compProd_apply hs, Measure.map_apply hm hs,
    ← lintegral_indicator_one (hs.preimage hm)]
  refine lintegral_congr fun ω ↦ ?_
  rw [Kernel.comap_apply, Kernel.deterministic_apply,
    Measure.dirac_apply' _ (measurable_prodMk_left hs)]
  rfl

private lemma encMeasure_qZX_B (P : Measure CowCamelSample) :
    encMeasure P cowX measurable_cowX qZX_B =
      encMeasure P cowX measurable_cowX (Kernel.deterministic Prod.snd measurable_snd) := by
  rw [encMeasure_def, encMeasure_def, qZX_B_def]

private lemma encMeasure_qZX_A (P : Measure CowCamelSample) :
    encMeasure P cowX measurable_cowX qZX_A =
      encMeasure P cowX measurable_cowX (Kernel.deterministic Prod.fst measurable_fst) := by
  rw [encMeasure_def, encMeasure_def, qZX_A_def]

private lemma condMutualInfoRV_eq_of_map_eq {Ω₁ Ω₂ α β γ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    [MeasurableSpace γ]
    {P₁ : Measure Ω₁} [IsFiniteMeasure P₁] {P₂ : Measure Ω₂} [IsFiniteMeasure P₂]
    {U₁ : Ω₁ → α} {V₁ : Ω₁ → β} {W₁ : Ω₁ → γ}
    {U₂ : Ω₂ → α} {V₂ : Ω₂ → β} {W₂ : Ω₂ → γ}
    (hU₁ : AEMeasurable U₁ P₁) (hV₁ : AEMeasurable V₁ P₁) (hW₁ : AEMeasurable W₁ P₁)
    (hU₂ : AEMeasurable U₂ P₂) (hV₂ : AEMeasurable V₂ P₂) (hW₂ : AEMeasurable W₂ P₂)
    (hmap : P₁.map (fun ω ↦ (W₁ ω, (U₁ ω, V₁ ω))) =
      P₂.map (fun ω ↦ (W₂ ω, (U₂ ω, V₂ ω)))) :
    condMutualInfoRV U₁ V₁ W₁ P₁ = condMutualInfoRV U₂ V₂ W₂ P₂ := by
  have hW_eq : P₁.map W₁ = P₂.map W₂ := by
    rw [← Measure.fst_map_prodMk₀ hW₁ (hU₁.prodMk hV₁),
      ← Measure.fst_map_prodMk₀ hW₂ (hU₂.prodMk hV₂), hmap]
  have hcomp : P₁.map (fun ω ↦ (W₁ ω, (U₁ ω, V₁ ω))) =
      P₁.map W₁ ⊗ₘ condDistrib (fun ω ↦ (U₂ ω, V₂ ω)) W₂ P₂ := by
    rw [hmap, hW_eq, compProd_map_condDistrib hW₂ (hU₂.prodMk hV₂)]
  have hae : condDistrib (fun ω ↦ (U₁ ω, V₁ ω)) W₁ P₁ =ᵐ[P₁.map W₁]
      condDistrib (fun ω ↦ (U₂ ω, V₂ ω)) W₂ P₂ :=
    condDistrib_ae_eq_of_measure_eq_compProd hW₁ (hU₁.prodMk hV₁) hcomp
  rw [condMutualInfoRV_eq_lintegral_sampleCondMutualInfo hU₁ hV₁ hW₁,
    condMutualInfoRV_eq_lintegral_sampleCondMutualInfo hU₂ hV₂ hW₂, ← hW_eq]
  refine lintegral_congr_ae ?_
  filter_upwards [hae] with w hw
  rw [sampleCondMutualInfo_def, sampleCondMutualInfo_def, hw]

private lemma mutualInfoRV_enc_det_eq {Ω α β ζ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace ζ]
    (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → α) (hX : Measurable X)
    (U : Ω → β) (hU : Measurable U) (g : α → ζ) (hg : Measurable g) :
    mutualInfoRV (U ∘ Prod.fst) Prod.snd (encMeasure P X hX (Kernel.deterministic g hg)) =
      mutualInfoRV U (g ∘ X) P := by
  let ι : Ω → Ω × ζ := fun ω ↦ (ω, g (X ω))
  have hι : Measurable ι := measurable_id.prodMk (hg.comp hX)
  rw [encMeasure_deterministic_eq_map, mutualInfoRV_def, mutualInfoRV_def,
    Measure.map_map (hU.comp measurable_fst |>.prodMk measurable_snd) hι]
  rfl

/-- Sufficiency regularizer vanishes for the spurious background encoder `qZX_B`:
$\mathcal{R}_{\mathrm{suff}}(q_{\mathrm{bg}}) = 0$. -/
theorem suffReg_qZX_B_eq_zero :
    suffReg cowX measurable_cowX cowY cowE cowT cowCamelMeasure qZX_B = 0 := by
  rw [suffReg_def]
  refine (condMutualInfoRV_eq_of_map_eq
    (measurable_cowY.comp measurable_fst).aemeasurable
    (measurable_cowE.comp measurable_fst).aemeasurable measurable_snd.aemeasurable
    measurable_cowY.aemeasurable measurable_cowE.aemeasurable
    measurable_cowB.aemeasurable ?_).trans
    condMutualInfoRV_cowY_cowE_given_cowB_train
  rw [encMeasure_qZX_B, encMeasure_deterministic_eq_map,
    Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- Separation regularizer vanishes for the spurious background encoder `qZX_B`:
$\mathcal{R}_{\mathrm{sep}}(q_{\mathrm{bg}}) = 0$. -/
theorem sepReg_qZX_B_eq_zero :
    sepReg cowX measurable_cowX cowY cowE cowT cowCamelMeasure qZX_B = 0 := by
  rw [sepReg_def]
  refine (condMutualInfoRV_eq_of_map_eq
    (measurable_cowE.comp measurable_fst).aemeasurable measurable_snd.aemeasurable
    (measurable_cowY.comp measurable_fst).aemeasurable
    measurable_cowE.aemeasurable measurable_cowB.aemeasurable
    measurable_cowY.aemeasurable ?_).trans
    condMutualInfoRV_cowE_cowB_given_cowY_train
  rw [encMeasure_qZX_B, encMeasure_deterministic_eq_map,
    Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- Independence regularizer vanishes for the spurious background encoder `qZX_B`:
$\mathcal{R}_{\mathrm{ind}}(q_{\mathrm{bg}}) = 0$. -/
theorem indepReg_qZX_B_eq_zero :
    indepReg cowX measurable_cowX cowE cowT cowCamelMeasure qZX_B = 0 := by
  have hprob := isProbabilityMeasure_train
  rw [indepReg_def, qZX_B_def, mutualInfoRV_enc_det_eq _ _ _ _ measurable_cowE]
  exact (mutualInfoRV_eq_zero_iff_indepFun measurable_cowE.aemeasurable
    measurable_cowB.aemeasurable).2
    (indepFun_cowY_cowB_cowE_train.symm.comp measurable_id measurable_snd)

end TrainStabilityAndCriteria

/-! ### Global instability, animal-feature contrast, and OOD failure (`appendix.tex:702-717`) -/

section GlobalInstabilityAndFailure

private lemma condMutualInfoRV_pos_of_cross_ne {Ω α β γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β] [MeasurableSingletonClass β]
    [MeasurableSpace γ] [MeasurableSingletonClass γ]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : Ω → α} {V : Ω → β} {W : Ω → γ}
    (hU : Measurable U) (hV : Measurable V) (hW : Measurable W) (u : α) (v : β) (w : γ)
    (hne : P (W ⁻¹' {w}) * P (U ⁻¹' {u} ∩ (V ⁻¹' {v} ∩ W ⁻¹' {w})) ≠
      P (U ⁻¹' {u} ∩ W ⁻¹' {w}) * P (V ⁻¹' {v} ∩ W ⁻¹' {w})) :
    0 < condMutualInfoRV U V W P := by
  refine pos_iff_ne_zero.2 fun h0 ↦ hne ?_
  have hmap := (condMutualInfoRV_eq_zero_iff_map_eq hU.aemeasurable hV.aemeasurable
    hW.aemeasurable).1 h0
  have hsing := congrArg (fun m : Measure (γ × α × β) ↦ m {(w, (u, v))}) hmap
  have hind3 : (fun a : γ ↦ ((condDistrib U W P ×ₖ condDistrib V W P) a)
        (Prod.mk a ⁻¹' {(w, (u, v))})) =
      Set.indicator {w}
        (fun _ ↦ ((condDistrib U W P ×ₖ condDistrib V W P) w) {(u, v)}) := by
    funext a
    by_cases ha : a = w
    · subst ha
      rw [Set.indicator_of_mem (Set.mem_singleton a),
        show Prod.mk a ⁻¹' {(a, (u, v))} = {(u, v)} by ext p; simp]
    · rw [Set.indicator_of_notMem (by simpa using ha),
        show Prod.mk a ⁻¹' {(w, (u, v))} = ∅ by ext p; simp [ha], measure_empty]
  rw [Measure.map_apply (hW.prodMk (hU.prodMk hV)) (measurableSet_singleton _),
    Measure.compProd_apply (measurableSet_singleton _), hind3,
    lintegral_indicator_const (measurableSet_singleton w),
    Measure.map_apply hW (measurableSet_singleton w), mul_comm, Kernel.prod_apply,
    ← Set.singleton_prod_singleton (a := u) (b := v), Measure.prod_prod] at hsing
  have hUW : P (U ⁻¹' {u} ∩ W ⁻¹' {w}) =
      P (W ⁻¹' {w}) * condDistrib U W P w {u} := by
    have huw := congrArg (fun m : Measure (γ × α) ↦ m {(w, u)})
      (compProd_map_condDistrib (μ := P) hW.aemeasurable hU.aemeasurable)
    have hindU : (fun a : γ ↦ condDistrib U W P a (Prod.mk a ⁻¹' {(w, u)})) =
        Set.indicator {w} (fun _ ↦ condDistrib U W P w {u}) := by
      funext a
      by_cases ha : a = w
      · subst ha
        rw [Set.indicator_of_mem (Set.mem_singleton a),
          show Prod.mk a ⁻¹' {(a, u)} = {u} by ext x; simp]
      · rw [Set.indicator_of_notMem (by simpa using ha),
          show Prod.mk a ⁻¹' {(w, u)} = ∅ by ext x; simp [ha], measure_empty]
    rw [Measure.compProd_apply (measurableSet_singleton _), hindU,
      lintegral_indicator_const (measurableSet_singleton w),
      Measure.map_apply hW (measurableSet_singleton w), mul_comm,
      Measure.map_apply (hW.prodMk hU) (measurableSet_singleton _),
      show (fun ω ↦ (W ω, U ω)) ⁻¹' {(w, u)} = U ⁻¹' {u} ∩ W ⁻¹' {w} by
        ext ω; simp [and_comm]] at huw
    exact huw.symm
  have hVW : P (V ⁻¹' {v} ∩ W ⁻¹' {w}) =
      P (W ⁻¹' {w}) * condDistrib V W P w {v} := by
    have hvw := congrArg (fun m : Measure (γ × β) ↦ m {(w, v)})
      (compProd_map_condDistrib (μ := P) hW.aemeasurable hV.aemeasurable)
    have hindV : (fun a : γ ↦ condDistrib V W P a (Prod.mk a ⁻¹' {(w, v)})) =
        Set.indicator {w} (fun _ ↦ condDistrib V W P w {v}) := by
      funext a
      by_cases ha : a = w
      · subst ha
        rw [Set.indicator_of_mem (Set.mem_singleton a),
          show Prod.mk a ⁻¹' {(a, v)} = {v} by ext x; simp]
      · rw [Set.indicator_of_notMem (by simpa using ha),
          show Prod.mk a ⁻¹' {(w, v)} = ∅ by ext x; simp [ha], measure_empty]
    rw [Measure.compProd_apply (measurableSet_singleton _), hindV,
      lintegral_indicator_const (measurableSet_singleton w),
      Measure.map_apply hW (measurableSet_singleton w), mul_comm,
      Measure.map_apply (hW.prodMk hV) (measurableSet_singleton _),
      show (fun ω ↦ (W ω, V ω)) ⁻¹' {(w, v)} = V ⁻¹' {v} ∩ W ⁻¹' {w} by
        ext ω; simp [and_comm]] at hvw
    exact hvw.symm
  have hpre : (fun ω ↦ (W ω, (U ω, V ω))) ⁻¹' {(w, (u, v))} =
      U ⁻¹' {u} ∩ (V ⁻¹' {v} ∩ W ⁻¹' {w}) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Prod.mk.injEq]
    tauto
  rw [hpre] at hsing
  rw [hsing, hUW, hVW]
  ring

private lemma cowCamelMeasure_eq_zero_of_forall {s : Set CowCamelSample}
    (hs : ∀ ω ∈ s, cowCamelWeight ω = 0) : cowCamelMeasure s = 0 := by
  rw [cowCamelMeasure_def, PMF.toMeasure_apply_fintype]
  refine Finset.sum_eq_zero fun ω _ ↦ ?_
  by_cases hω : ω ∈ s
  · rw [Set.indicator_of_mem hω, cowCamelPMF_apply, hs ω hω]
  · rw [Set.indicator_of_notMem hω]

private lemma cowCamelMeasure_ne_zero_of_mem {s : Set CowCamelSample} {ω : CowCamelSample}
    (hω : ω ∈ s) (hw : cowCamelWeight ω ≠ 0) : cowCamelMeasure s ≠ 0 := by
  intro hzero
  have hle : cowCamelWeight ω ≤ cowCamelMeasure s := by
    rw [cowCamelMeasure_def, ← cowCamelPMF_apply,
      ← PMF.toMeasure_apply_singleton cowCamelPMF ω (measurableSet_singleton ω)]
    exact measure_mono (Set.singleton_subset_iff.mpr hω)
  rw [hzero, nonpos_iff_eq_zero] at hle
  exact hw hle

/-- Global sufficiency fails for background `B` (`appendix.tex:702`): $I(Y; E \mid B) > 0$. -/
theorem condMutualInfoRV_cowY_cowE_given_cowB_pos :
    0 < condMutualInfoRV cowY cowE cowB cowCamelMeasure := by
  refine condMutualInfoRV_pos_of_cross_ne measurable_cowY measurable_cowE measurable_cowB
    true 0 false ?_
  have h0 : cowCamelMeasure (cowY ⁻¹' {true} ∩ (cowE ⁻¹' {0} ∩ cowB ⁻¹' {false})) = 0 := by
    refine cowCamelMeasure_eq_zero_of_forall fun ⟨a, b, y, e, t⟩ hmem ↦ ?_
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
      cowY_def, cowE_def, cowB_def] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    rw [cowCamelWeight_def, ite_eq_right_iff]
    rintro ⟨ht, -, hf⟩
    exact False.elim
      (Bool.false_ne_true (hf (by simpa [show (0 : Fin 3) ≠ 2 by decide] using ht)))
  have h1 : cowCamelMeasure (cowY ⁻¹' {true} ∩ cowB ⁻¹' {false}) ≠ 0 :=
    cowCamelMeasure_ne_zero_of_mem (ω := (true, false, true, 2, false))
      (by simp [cowY_def, cowB_def])
      (by rw [cowCamelWeight_def, ite_eq_left_iff.mpr (fun h ↦ absurd (by decide) h)]; simp)
  have h2 : cowCamelMeasure (cowE ⁻¹' {0} ∩ cowB ⁻¹' {false}) ≠ 0 :=
    cowCamelMeasure_ne_zero_of_mem (ω := (false, false, false, 0, true))
      (by simp [cowE_def, cowB_def])
      (by rw [cowCamelWeight_def, ite_eq_left_iff.mpr (fun h ↦ absurd (by decide) h)]; simp)
  rw [h0, mul_zero]
  exact (mul_ne_zero h1 h2).symm

/-- Global separation fails for background `B` (`appendix.tex:702`): $I(E; B \mid Y) > 0$. -/
theorem condMutualInfoRV_cowE_cowB_given_cowY_pos :
    0 < condMutualInfoRV cowE cowB cowY cowCamelMeasure := by
  refine condMutualInfoRV_pos_of_cross_ne measurable_cowE measurable_cowB measurable_cowY
    0 false true ?_
  have h0 : cowCamelMeasure (cowE ⁻¹' {0} ∩ (cowB ⁻¹' {false} ∩ cowY ⁻¹' {true})) = 0 := by
    refine cowCamelMeasure_eq_zero_of_forall fun ⟨a, b, y, e, t⟩ hmem ↦ ?_
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
      cowE_def, cowB_def, cowY_def] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    rw [cowCamelWeight_def, ite_eq_right_iff]
    rintro ⟨ht, -, hf⟩
    exact False.elim
      (Bool.false_ne_true (hf (by simpa [show (0 : Fin 3) ≠ 2 by decide] using ht)))
  have h1 : cowCamelMeasure (cowE ⁻¹' {0} ∩ cowY ⁻¹' {true}) ≠ 0 :=
    cowCamelMeasure_ne_zero_of_mem (ω := (true, true, true, 0, true))
      (by simp [cowE_def, cowY_def])
      (by rw [cowCamelWeight_def, ite_eq_left_iff.mpr (fun h ↦ absurd (by decide) h)]; simp)
  have h2 : cowCamelMeasure (cowB ⁻¹' {false} ∩ cowY ⁻¹' {true}) ≠ 0 :=
    cowCamelMeasure_ne_zero_of_mem (ω := (true, false, true, 2, false))
      (by simp [cowB_def, cowY_def])
      (by rw [cowCamelWeight_def, ite_eq_left_iff.mpr (fun h ↦ absurd (by decide) h)]; simp)
  rw [h0, mul_zero]
  exact (mul_ne_zero h1 h2).symm

/-- Background encoder `qZX_B` suffers strictly positive latent concept shift under
`cowCamelMeasure`: $I_{p \otimes q_{\mathrm{bg}}}(Y; T \mid Z) > 0$. -/
theorem condMutualInfoRV_latent_concept_shift_qZX_B_pos :
    0 < condMutualInfoRV (cowY ∘ Prod.fst) (cowT ∘ Prod.fst) Prod.snd
      (encMeasure cowCamelMeasure cowX measurable_cowX qZX_B) := by
  have heq : condMutualInfoRV (cowY ∘ Prod.fst) (cowT ∘ Prod.fst) Prod.snd
        (encMeasure cowCamelMeasure cowX measurable_cowX qZX_B) =
      condMutualInfoRV cowY cowT cowB cowCamelMeasure := by
    refine condMutualInfoRV_eq_of_map_eq
      (measurable_cowY.comp measurable_fst).aemeasurable
      (measurable_cowT.comp measurable_fst).aemeasurable measurable_snd.aemeasurable
      measurable_cowY.aemeasurable measurable_cowT.aemeasurable measurable_cowB.aemeasurable ?_
    rw [encMeasure_qZX_B, encMeasure_deterministic_eq_map,
      Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  rw [heq]
  refine condMutualInfoRV_pos_of_cross_ne measurable_cowY measurable_cowT measurable_cowB
    true true false ?_
  have h0 : cowCamelMeasure (cowY ⁻¹' {true} ∩ (cowT ⁻¹' {true} ∩ cowB ⁻¹' {false})) = 0 := by
    refine cowCamelMeasure_eq_zero_of_forall fun ⟨a, b, y, e, t⟩ hmem ↦ ?_
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
      cowY_def, cowT_def, cowB_def] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    rw [cowCamelWeight_def, ite_eq_right_iff]
    rintro ⟨-, -, hf⟩
    exact False.elim (Bool.false_ne_true (hf rfl))
  have h1 : cowCamelMeasure (cowY ⁻¹' {true} ∩ cowB ⁻¹' {false}) ≠ 0 :=
    cowCamelMeasure_ne_zero_of_mem (ω := (true, false, true, 2, false))
      (by simp [cowY_def, cowB_def])
      (by rw [cowCamelWeight_def, ite_eq_left_iff.mpr (fun h ↦ absurd (by decide) h)]; simp)
  have h2 : cowCamelMeasure (cowT ⁻¹' {true} ∩ cowB ⁻¹' {false}) ≠ 0 :=
    cowCamelMeasure_ne_zero_of_mem (ω := (false, false, false, 0, true))
      (by simp [cowT_def, cowB_def])
      (by rw [cowCamelWeight_def, ite_eq_left_iff.mpr (fun h ↦ absurd (by decide) h)]; simp)
  rw [h0, mul_zero]
  exact (mul_ne_zero h1 h2).symm

private lemma cowA_ae_eq_cowY : cowA =ᵐ[cowCamelMeasure] cowY := by
  refine ae_iff.2 (cowCamelMeasure_eq_zero_of_forall fun ω hω ↦ ?_)
  change cowA ω ≠ cowY ω at hω
  rw [cowA_def, cowY_def] at hω
  rw [cowCamelWeight_def, ite_eq_right_iff]
  rintro ⟨_, heq, _⟩
  exact absurd heq hω

private lemma condMutualInfoRV_self_left {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : Ω → α} {V : Ω → β}
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    condMutualInfoRV U V U P = 0 := by
  have h0 := condMutualInfoRV_eq_zero_of_indepFun_of_comp hV hU aemeasurable_const
    measurable_fst (indepFun_const_left () _)
  change condMutualInfoRV V U U P = 0 at h0
  rwa [condMutualInfoRV_comm hV hU hU] at h0

private lemma condMutualInfoRV_congr_left {Ω α β γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β] [MeasurableSpace γ]
    {P : Measure Ω} [IsFiniteMeasure P] {U₁ U₂ : Ω → α} (V : Ω → β) (W : Ω → γ)
    (hU₁ : AEMeasurable U₁ P) (hU₂ : AEMeasurable U₂ P)
    (hV : AEMeasurable V P) (hW : AEMeasurable W P) (h : U₁ =ᵐ[P] U₂) :
    condMutualInfoRV U₁ V W P = condMutualInfoRV U₂ V W P :=
  condMutualInfoRV_eq_of_map_eq hU₁ hV hW hU₂ hV hW
    (Measure.map_congr (h.mono fun ω hω ↦ by simp [hω]))

private lemma condMutualInfoRV_congr_right {Ω α β γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β] [MeasurableSpace γ]
    {P : Measure Ω} [IsFiniteMeasure P] (U : Ω → α) {V₁ V₂ : Ω → β} (W : Ω → γ)
    (hU : AEMeasurable U P) (hV₁ : AEMeasurable V₁ P)
    (hV₂ : AEMeasurable V₂ P) (hW : AEMeasurable W P) (h : V₁ =ᵐ[P] V₂) :
    condMutualInfoRV U V₁ W P = condMutualInfoRV U V₂ W P :=
  condMutualInfoRV_eq_of_map_eq hU hV₁ hW hU hV₂ hW
    (Measure.map_congr (h.mono fun ω hω ↦ by simp [hω]))

/-- Contrast with animal feature `A`: global sufficiency holds, $I(Y; E \mid A) = 0$. -/
theorem condMutualInfoRV_cowY_cowE_given_cowA_zero :
    condMutualInfoRV cowY cowE cowA cowCamelMeasure = 0 := by
  rw [condMutualInfoRV_congr_left cowE cowA measurable_cowY.aemeasurable
    measurable_cowA.aemeasurable measurable_cowE.aemeasurable measurable_cowA.aemeasurable
    cowA_ae_eq_cowY.symm]
  exact condMutualInfoRV_self_left measurable_cowA.aemeasurable measurable_cowE.aemeasurable

/-- Contrast with animal feature `A`: global separation holds, $I(E; A \mid Y) = 0$. -/
theorem condMutualInfoRV_cowE_cowA_given_cowY_zero :
    condMutualInfoRV cowE cowA cowY cowCamelMeasure = 0 := by
  rw [condMutualInfoRV_congr_right cowE cowY measurable_cowE.aemeasurable
      measurable_cowA.aemeasurable measurable_cowY.aemeasurable measurable_cowY.aemeasurable
      cowA_ae_eq_cowY,
    condMutualInfoRV_comm measurable_cowE.aemeasurable measurable_cowY.aemeasurable
      measurable_cowY.aemeasurable]
  exact condMutualInfoRV_self_left measurable_cowY.aemeasurable measurable_cowE.aemeasurable

/-- Contrast with animal feature `A`: global concept shift given `A` vanishes,
$I(Y; T \mid A) = 0$. -/
theorem condMutualInfoRV_cowY_cowT_given_cowA_zero :
    condMutualInfoRV cowY cowT cowA cowCamelMeasure = 0 := by
  rw [condMutualInfoRV_congr_left cowT cowA measurable_cowY.aemeasurable
    measurable_cowA.aemeasurable measurable_cowT.aemeasurable measurable_cowA.aemeasurable
    cowA_ae_eq_cowY.symm]
  exact condMutualInfoRV_self_left measurable_cowA.aemeasurable measurable_cowT.aemeasurable

/-- Animal-feature encoder `qZX_A` satisfies global sufficiency:
$I_{p \otimes q_{\mathrm{anim}}}(Y; E \mid Z) = 0$. -/
theorem condMutualInfoRV_global_suff_qZX_A :
    condMutualInfoRV (cowY ∘ Prod.fst) (cowE ∘ Prod.fst) Prod.snd
      (encMeasure cowCamelMeasure cowX measurable_cowX qZX_A) = 0 := by
  refine (condMutualInfoRV_eq_of_map_eq
    (measurable_cowY.comp measurable_fst).aemeasurable
    (measurable_cowE.comp measurable_fst).aemeasurable measurable_snd.aemeasurable
    measurable_cowY.aemeasurable measurable_cowE.aemeasurable
    measurable_cowA.aemeasurable ?_).trans
    condMutualInfoRV_cowY_cowE_given_cowA_zero
  rw [encMeasure_qZX_A, encMeasure_deterministic_eq_map,
    Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- Animal-feature encoder `qZX_A` satisfies global separation:
$I_{p \otimes q_{\mathrm{anim}}}(E; Z \mid Y) = 0$. -/
theorem condMutualInfoRV_global_sep_qZX_A :
    condMutualInfoRV (cowE ∘ Prod.fst) Prod.snd (cowY ∘ Prod.fst)
      (encMeasure cowCamelMeasure cowX measurable_cowX qZX_A) = 0 := by
  refine (condMutualInfoRV_eq_of_map_eq
    (measurable_cowE.comp measurable_fst).aemeasurable measurable_snd.aemeasurable
    (measurable_cowY.comp measurable_fst).aemeasurable
    measurable_cowE.aemeasurable measurable_cowA.aemeasurable
    measurable_cowY.aemeasurable ?_).trans
    condMutualInfoRV_cowE_cowA_given_cowY_zero
  rw [encMeasure_qZX_A, encMeasure_deterministic_eq_map,
    Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- Animal-feature encoder `qZX_A` has zero latent concept shift:
$I_{p \otimes q_{\mathrm{anim}}}(Y; T \mid Z) = 0$. -/
theorem condMutualInfoRV_latent_concept_shift_qZX_A_zero :
    condMutualInfoRV (cowY ∘ Prod.fst) (cowT ∘ Prod.fst) Prod.snd
      (encMeasure cowCamelMeasure cowX measurable_cowX qZX_A) = 0 := by
  refine (condMutualInfoRV_eq_of_map_eq
    (measurable_cowY.comp measurable_fst).aemeasurable
    (measurable_cowT.comp measurable_fst).aemeasurable measurable_snd.aemeasurable
    measurable_cowY.aemeasurable measurable_cowT.aemeasurable
    measurable_cowA.aemeasurable ?_).trans
    condMutualInfoRV_cowY_cowT_given_cowA_zero
  rw [encMeasure_qZX_A, encMeasure_deterministic_eq_map,
    Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

private lemma condDistrib_eval_singleton_eq_of_support {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β] [MeasurableSingletonClass β]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → α} {Y : Ω → β}
    (hX : Measurable X) (hY : Measurable Y) (x : α) (y : β) :
    μ (X ⁻¹' {x}) * condDistrib Y X μ x {y} = μ (X ⁻¹' {x} ∩ Y ⁻¹' {y}) := by
  have h := congrArg (fun m : Measure (α × β) ↦ m {(x, y)})
    (compProd_map_condDistrib (μ := μ) hX.aemeasurable hY.aemeasurable)
  have hind : (fun a : α ↦ condDistrib Y X μ a (Prod.mk a ⁻¹' {(x, y)})) =
      Set.indicator {x} (fun _ ↦ condDistrib Y X μ x {y}) := by
    funext a
    by_cases ha : a = x
    · subst ha
      rw [Set.indicator_of_mem (Set.mem_singleton a),
        show Prod.mk a ⁻¹' {(a, y)} = {y} by ext b; simp]
    · rw [Set.indicator_of_notMem (by simpa using ha),
        show Prod.mk a ⁻¹' {(x, y)} = ∅ by ext b; simp [ha], measure_empty]
  rw [Measure.compProd_apply (measurableSet_singleton _), hind,
    lintegral_indicator_const (measurableSet_singleton x),
    Measure.map_apply hX (measurableSet_singleton x), mul_comm,
    Measure.map_apply (hX.prodMk hY) (measurableSet_singleton _),
    show (fun ω ↦ (X ω, Y ω)) ⁻¹' {(x, y)} = X ⁻¹' {x} ∩ Y ⁻¹' {y} by ext ω; simp] at h
  exact h

private lemma condDistrib_comp_eq_deterministic {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → α} (hX : Measurable X)
    {g : α → β} (hg : Measurable g) :
    condDistrib (g ∘ X) X μ =ᵐ[μ.map X] Kernel.deterministic g hg := by
  refine condDistrib_ae_eq_of_measure_eq_compProd hX.aemeasurable (hg.comp hX).aemeasurable ?_
  ext s hs
  rw [Measure.map_apply (hX.prodMk (hg.comp hX)) hs, Measure.compProd_apply hs,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hX,
    ← lintegral_indicator_one (hs.preimage (hX.prodMk (hg.comp hX)))]
  refine lintegral_congr fun ω ↦ ?_
  rw [Kernel.deterministic_apply, Measure.dirac_apply' _ (measurable_prodMk_left hs)]
  rfl

/-- Non-vacuity witness for `qZX_B`: the identity decoder `Kernel.deterministic id measurable_id`
achieves zero training error `trainError = 0`. -/
theorem exists_zero_trainError_qZX_B :
    ∃ qYZ : Kernel Bool Bool, IsMarkovKernel qYZ ∧
      trainError cowX cowY cowT cowCamelMeasure (inducedModel qZX_B qYZ) = 0 := by
  let qYZ : Kernel Bool Bool := Kernel.deterministic id measurable_id
  refine ⟨qYZ, inferInstance, ?_⟩
  have hprob := isProbabilityMeasure_train
  rw [trainError_def, condKlDivRV_eq_zero_iff]
  have hBY : cowB =ᵐ[trainMeasure cowT cowCamelMeasure] cowY := by
    rw [Filter.EventuallyEq, ae_iff, trainMeasure_eq_map_phiTrain,
      Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
    have hpre : phiTrain ⁻¹' {ω : CowCamelSample | cowB ω ≠ cowY ω} = ∅ := by
      ext ⟨u, v⟩; simp [phiTrain, cowB_def, cowY_def]
    rw [hpre, measure_empty]
  have hcd : condDistrib cowY cowX (trainMeasure cowT cowCamelMeasure) =ᵐ[
        (trainMeasure cowT cowCamelMeasure).map cowX]
      condDistrib (Prod.snd ∘ cowX) cowX (trainMeasure cowT cowCamelMeasure) := by
    refine condDistrib_ae_eq_of_measure_eq_compProd measurable_cowX.aemeasurable
      measurable_cowY.aemeasurable ?_
    rw [compProd_map_condDistrib measurable_cowX.aemeasurable
      (measurable_snd.comp measurable_cowX).aemeasurable]
    exact Measure.map_congr (hBY.mono fun ω hω ↦ by simp [cowX_def, hω])
  have hcd_self := condDistrib_comp_eq_deterministic (μ := trainMeasure cowT cowCamelMeasure)
    measurable_cowX measurable_snd
  filter_upwards [hcd, hcd_self] with x hx1 hx2
  rw [hx1, hx2, qZX_B_def, inducedModel_deterministic, Kernel.deterministic_apply,
    Kernel.deterministic_apply, id_eq]

/-- Unavoidable OOD failure for the background encoder `qZX_B` (`appendix.tex:718`): any Markov
classifier head `qYZ` achieving zero training error must incur strictly positive test error. -/
theorem testError_pos_of_trainError_eq_zero_qZX_B
    (qYZ : Kernel Bool Bool) [IsMarkovKernel qYZ]
    (htrain : trainError cowX cowY cowT cowCamelMeasure (inducedModel qZX_B qYZ) = 0) :
    0 < testError cowX cowY cowT cowCamelMeasure (inducedModel qZX_B qYZ) := by
  have hprob_tr := isProbabilityMeasure_train
  have hprob_te := isProbabilityMeasure_test
  refine pos_iff_ne_zero.2 fun htest ↦ ?_
  rw [trainError_def, condKlDivRV_eq_zero_iff] at htrain
  rw [testError_def, condKlDivRV_eq_zero_iff] at htest
  have htr_tt : (trainMeasure cowT cowCamelMeasure).map cowX {(true, true)} = 2⁻¹ := by
    rw [trainMeasure_eq_map_phiTrain,
      Measure.map_map measurable_cowX Measurable.of_discrete,
      Measure.map_apply Measurable.of_discrete (measurableSet_singleton _)]
    have hpre : (cowX ∘ phiTrain) ⁻¹' {(true, true)} = {true} ×ˢ (Set.univ : Set Bool) := by
      ext ⟨u, v⟩; cases u <;> simp [cowX_def, cowA_def, cowB_def, phiTrain]
    rw [hpre, Measure.prod_prod, measure_univ, mul_one, uniformBoolMeasure_singleton]
  have hte_ft : (testMeasure cowT cowCamelMeasure).map cowX {(false, true)} = 4⁻¹ := by
    rw [testMeasure_eq_map_phiTest,
      Measure.map_map measurable_cowX Measurable.of_discrete,
      Measure.map_apply Measurable.of_discrete (measurableSet_singleton _)]
    have hpre : (cowX ∘ phiTest) ⁻¹' {(false, true)} = {(false, true)} := by
      ext ⟨u, v⟩; cases u <;> cases v <;> simp [cowX_def, cowA_def, cowB_def, phiTest]
    rw [hpre, ← Set.singleton_prod_singleton, Measure.prod_prod, uniformBoolMeasure_singleton,
      uniformBoolMeasure_singleton, ← ENNReal.mul_inv (by norm_num) (by norm_num)]
    norm_num
  have htr_at : condDistrib cowY cowX (trainMeasure cowT cowCamelMeasure) (true, true) =
      qYZ true := by
    have hne : (trainMeasure cowT cowCamelMeasure).map cowX {(true, true)} ≠ 0 := by
      rw [htr_tt]; simp
    rw [ae_iff] at htrain
    by_contra hcon
    exact hne (measure_mono_null (Set.singleton_subset_iff.2 (by
      simpa [qZX_B_def, inducedModel_deterministic] using hcon)) htrain)
  have hte_at : condDistrib cowY cowX (testMeasure cowT cowCamelMeasure) (false, true) =
      qYZ true := by
    have hne : (testMeasure cowT cowCamelMeasure).map cowX {(false, true)} ≠ 0 := by
      rw [hte_ft]; simp
    rw [ae_iff] at htest
    by_contra hcon
    exact hne (measure_mono_null (Set.singleton_subset_iff.2 (by
      simpa [qZX_B_def, inducedModel_deterministic] using hcon)) htest)
  have hq_one : qYZ true {true} = 1 := by
    have hmul := condDistrib_eval_singleton_eq_of_support measurable_cowX measurable_cowY
      (μ := trainMeasure cowT cowCamelMeasure) (true, true) true
    have hX_meas : trainMeasure cowT cowCamelMeasure (cowX ⁻¹' {(true, true)}) = 2⁻¹ := by
      rw [← Measure.map_apply measurable_cowX (measurableSet_singleton _), htr_tt]
    have hXY_meas : trainMeasure cowT cowCamelMeasure
        (cowX ⁻¹' {(true, true)} ∩ cowY ⁻¹' {true}) = 2⁻¹ := by
      rw [trainMeasure_eq_map_phiTrain,
        Measure.map_apply Measurable.of_discrete
          ((measurable_cowX (measurableSet_singleton _)).inter
            (measurable_cowY (measurableSet_singleton _)))]
      have hpre : phiTrain ⁻¹' (cowX ⁻¹' {(true, true)} ∩ cowY ⁻¹' {true}) =
          {true} ×ˢ (Set.univ : Set Bool) := by
        ext ⟨u, v⟩; cases u <;> simp [cowX_def, cowA_def, cowB_def, cowY_def, phiTrain]
      rw [hpre, Measure.prod_prod, measure_univ, mul_one, uniformBoolMeasure_singleton]
    rw [hX_meas, hXY_meas, htr_at] at hmul
    have hmul' : (2 : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹ * qYZ true {true}) = 2 * 2⁻¹ :=
      congrArg ((2 : ℝ≥0∞) * ·) hmul
    rwa [← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul] at hmul'
  have hq_zero : qYZ true {true} = 0 := by
    have hmul := condDistrib_eval_singleton_eq_of_support measurable_cowX measurable_cowY
      (μ := testMeasure cowT cowCamelMeasure) (false, true) true
    have hX_meas : testMeasure cowT cowCamelMeasure (cowX ⁻¹' {(false, true)}) = 4⁻¹ := by
      rw [← Measure.map_apply measurable_cowX (measurableSet_singleton _), hte_ft]
    have hXY_meas : testMeasure cowT cowCamelMeasure
        (cowX ⁻¹' {(false, true)} ∩ cowY ⁻¹' {true}) = 0 := by
      rw [testMeasure_eq_map_phiTest,
        Measure.map_apply Measurable.of_discrete
          ((measurable_cowX (measurableSet_singleton _)).inter
            (measurable_cowY (measurableSet_singleton _)))]
      have hpre : phiTest ⁻¹' (cowX ⁻¹' {(false, true)} ∩ cowY ⁻¹' {true}) = ∅ := by
        ext ⟨u, v⟩; cases u <;> cases v <;> simp [cowX_def, cowA_def, cowB_def, cowY_def, phiTest]
      rw [hpre, measure_empty]
    rw [hX_meas, hXY_meas, hte_at] at hmul
    simpa using hmul
  rw [hq_one] at hq_zero
  exact one_ne_zero hq_zero

/-- Contrast with animal-feature encoder `qZX_A`: the identity decoder achieves zero training
error and zero test error simultaneously. -/
theorem exists_zero_train_and_testError_qZX_A :
    ∃ qYZ : Kernel Bool Bool, IsMarkovKernel qYZ ∧
      trainError cowX cowY cowT cowCamelMeasure (inducedModel qZX_A qYZ) = 0 ∧
      testError cowX cowY cowT cowCamelMeasure (inducedModel qZX_A qYZ) = 0 := by
  let qYZ : Kernel Bool Bool := Kernel.deterministic id measurable_id
  refine ⟨qYZ, inferInstance, ?_, ?_⟩
  · have hprob := isProbabilityMeasure_train
    rw [trainError_def, condKlDivRV_eq_zero_iff]
    have hAY : cowA =ᵐ[trainMeasure cowT cowCamelMeasure] cowY := by
      rw [Filter.EventuallyEq, ae_iff, trainMeasure_eq_map_phiTrain,
        Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
      have hpre : phiTrain ⁻¹' {ω : CowCamelSample | cowA ω ≠ cowY ω} = ∅ := by
        ext ⟨u, v⟩; simp [phiTrain, cowA_def, cowY_def]
      rw [hpre, measure_empty]
    have hcd : condDistrib cowY cowX (trainMeasure cowT cowCamelMeasure) =ᵐ[
          (trainMeasure cowT cowCamelMeasure).map cowX]
        condDistrib (Prod.fst ∘ cowX) cowX (trainMeasure cowT cowCamelMeasure) := by
      refine condDistrib_ae_eq_of_measure_eq_compProd measurable_cowX.aemeasurable
        measurable_cowY.aemeasurable ?_
      rw [compProd_map_condDistrib measurable_cowX.aemeasurable
        (measurable_fst.comp measurable_cowX).aemeasurable]
      exact Measure.map_congr (hAY.mono fun ω hω ↦ by simp [cowX_def, hω])
    have hcd_self := condDistrib_comp_eq_deterministic (μ := trainMeasure cowT cowCamelMeasure)
      measurable_cowX measurable_fst
    filter_upwards [hcd, hcd_self] with x hx1 hx2
    rw [hx1, hx2, qZX_A_def, inducedModel_deterministic, Kernel.deterministic_apply,
      Kernel.deterministic_apply, id_eq]
  · have hprob := isProbabilityMeasure_test
    rw [testError_def, condKlDivRV_eq_zero_iff]
    have hAY : cowA =ᵐ[testMeasure cowT cowCamelMeasure] cowY := by
      rw [Filter.EventuallyEq, ae_iff, testMeasure_eq_map_phiTest,
        Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
      have hpre : phiTest ⁻¹' {ω : CowCamelSample | cowA ω ≠ cowY ω} = ∅ := by
        ext ⟨u, v⟩; simp [phiTest, cowA_def, cowY_def]
      rw [hpre, measure_empty]
    have hcd : condDistrib cowY cowX (testMeasure cowT cowCamelMeasure) =ᵐ[
          (testMeasure cowT cowCamelMeasure).map cowX]
        condDistrib (Prod.fst ∘ cowX) cowX (testMeasure cowT cowCamelMeasure) := by
      refine condDistrib_ae_eq_of_measure_eq_compProd measurable_cowX.aemeasurable
        measurable_cowY.aemeasurable ?_
      rw [compProd_map_condDistrib measurable_cowX.aemeasurable
        (measurable_fst.comp measurable_cowX).aemeasurable]
      exact Measure.map_congr (hAY.mono fun ω hω ↦ by simp [cowX_def, hω])
    have hcd_self := condDistrib_comp_eq_deterministic (μ := testMeasure cowT cowCamelMeasure)
      measurable_cowX measurable_fst
    filter_upwards [hcd, hcd_self] with x hx1 hx2
    rw [hx1, hx2, qZX_A_def, inducedModel_deterministic, Kernel.deterministic_apply,
      Kernel.deterministic_apply, id_eq]

end GlobalInstabilityAndFailure

end Papers.arxiv_2106_03783
