module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zhishuai Guo, Yi Xu, Wotao Yin, Rong Jin, and Tianbao Yang, "A Novel Convergence Analysis for
Algorithms of the Adam Family and Beyond", arXiv:2104.14840 (v7),
https://arxiv.org/abs/2104.14840. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.MeasureTheory.Integral.Prod

import Mathlib.MeasureTheory.Function.L2Space

/-!
# Min-Max Formulation of AUC Maximization

This module formalizes Appendix J (`sec:app_auc_formulation`) of Zhishuai Guo, Yi Xu, Wotao Yin,
Rong Jin, and Tianbao Yang (`arXiv:2104.14840v7`), proving the equivalence between population
squared-surrogate AUC minimization (`prob:auc_square`) and its stochastic min-max saddle-point
reformulation (`auc_min-max-1`) over `(Ω, P)` with feature projection `feat : Ω → A`, binary
label `lbl : Ω → ℝ` (`lbl ω = 1 ∨ lbl ω = -1` a.e.), prior `p = P.real {ω | lbl ω = 1} ∈ (0, 1)`,
and scoring family `h : W → A → ℝ` with finite second moments (`MemLp (fun ω ↦ h w (feat ω)) 2 P`).

## Main declarations

- `Papers.«arxiv-2104.14840».posCondMeasure`, `Papers.«arxiv-2104.14840».negCondMeasure`,
  `Papers.«arxiv-2104.14840».isProbabilityMeasure_posCondMeasure`,
  `Papers.«arxiv-2104.14840».isProbabilityMeasure_negCondMeasure`,
  `Papers.«arxiv-2104.14840».measureReal_neg_eq_one_sub`: conditional class probability measures
  and class-prior identity.
- `Papers.«arxiv-2104.14840».posScoreMean`, `Papers.«arxiv-2104.14840».negScoreMean`:
  conditional class score means `μ₊` and `μ₋`.
- `Papers.«arxiv-2104.14840».populationAuc`, `Papers.«arxiv-2104.14840».aucSurrogateLoss`,
  `Papers.«arxiv-2104.14840».aucSurrogateLoss_eq`,
  `Papers.«arxiv-2104.14840».one_sub_populationAuc_le_aucSurrogateLoss`: population AUC, squared
  surrogate loss, variance-plus-mean-gap decomposition, and surrogate lower bound.
- `Papers.«arxiv-2104.14840».aucMinMaxIntegrand`, `Papers.«arxiv-2104.14840».aucMinMaxObj`,
  `Papers.«arxiv-2104.14840».aucMinMaxObj_eq`,
  `Papers.«arxiv-2104.14840».aucMinMaxObj_eq_secondMoment`,
  `Papers.«arxiv-2104.14840».aucMinMaxObj_eq_aucSurrogateLoss`: min-max objective and exact
  quadratic expansions.
- `Papers.«arxiv-2104.14840».isMaxOn_aucMinMaxObj`,
  `Papers.«arxiv-2104.14840».isMaxOn_aucMinMaxObj_iff`,
  `Papers.«arxiv-2104.14840».existsUnique_isMaxOn_aucMinMaxObj`,
  `Papers.«arxiv-2104.14840».sSup_aucMinMaxObj_eq_aucSurrogateLoss`,
  `Papers.«arxiv-2104.14840».isMinOn_sSup_aucMinMaxObj`,
  `Papers.«arxiv-2104.14840».isMinOn_sSup_aucMinMaxObj_iff`,
  `Papers.«arxiv-2104.14840».sInf_sSup_aucMinMaxObj_eq`,
  `Papers.«arxiv-2104.14840».isMinOn_aucMinMax_iff_isMinOn_aucSurrogateLoss`,
  `Papers.«arxiv-2104.14840».isMinOn_univ_aucMinMax_iff_isMinOn_univ_aucSurrogateLoss`: dual
  maximization, threshold minimization, and global min-max equivalence.
- `Papers.«arxiv-2104.14840».aucWitness_posScoreMean`,
  `Papers.«arxiv-2104.14840».aucWitness_negScoreMean`,
  `Papers.«arxiv-2104.14840».euclideanWitness_aucMinMaxObj_eq`: non-degenerate `EuclideanSpace`
  instance checks with unequal class priors and positive conditional variance.

## Source correspondence

Anchored to `main.tex` (`arXiv:2104.14840v7`), Appendix J
(`\label{sec:app_auc_formulation}`, lines 2474–2505):

- Equation (1) (line 2479): `populationAuc`, `populationAuc_mem_Icc`,
  `one_sub_populationAuc_le_aucSurrogateLoss`.
- `\label{prob:auc_square}` (line 2485): `aucSurrogateLoss`, `aucSurrogateLoss_nonneg`,
  `aucSurrogateLoss_eq`.
- `\label{auc_min-max-1}` and lines 2497–2505: `posCondMeasure`, `negCondMeasure`,
  `posScoreMean`, `negScoreMean`, `aucMinMaxIntegrand`, `aucMinMaxObj`, `aucMinMaxObj_eq`,
  `aucMinMaxObj_eq_secondMoment`, `aucMinMaxObj_eq_aucSurrogateLoss`, `isMaxOn_aucMinMaxObj`,
  `isMaxOn_aucMinMaxObj_iff`, `sSup_aucMinMaxObj_eq_aucSurrogateLoss`,
  `sInf_sSup_aucMinMaxObj_eq`, and `isMinOn_aucMinMax_iff_isMinOn_aucSurrogateLoss`.

## Formalization notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2104_14840

section MeasuresAndMeans

variable {Ω A W : Type*} [MeasurableSpace Ω]

/-- Conditional probability measure on the positive class `{ω | lbl ω = 1}` under `P`. -/
noncomputable def posCondMeasure (P : Measure Ω) (lbl : Ω → ℝ) : Measure Ω :=
  ProbabilityTheory.cond P {ω | lbl ω = 1}

/-- Unfolding formula for `posCondMeasure`. -/
theorem posCondMeasure_def (P : Measure Ω) (lbl : Ω → ℝ) :
    posCondMeasure P lbl = ProbabilityTheory.cond P {ω | lbl ω = 1} := rfl

/-- Conditional probability measure on the negative class `{ω | lbl ω = -1}` under `P`. -/
noncomputable def negCondMeasure (P : Measure Ω) (lbl : Ω → ℝ) : Measure Ω :=
  ProbabilityTheory.cond P {ω | lbl ω = -1}

/-- Unfolding formula for `negCondMeasure`. -/
theorem negCondMeasure_def (P : Measure Ω) (lbl : Ω → ℝ) :
    negCondMeasure P lbl = ProbabilityTheory.cond P {ω | lbl ω = -1} := rfl

/-- `posCondMeasure P lbl` is always either zero or a probability measure. -/
instance instIsZeroOrProbabilityMeasurePosCondMeasure (P : Measure Ω) (lbl : Ω → ℝ) :
    IsZeroOrProbabilityMeasure (posCondMeasure P lbl) := by
  rw [posCondMeasure_def]; infer_instance

/-- `negCondMeasure P lbl` is always either zero or a probability measure. -/
instance instIsZeroOrProbabilityMeasureNegCondMeasure (P : Measure Ω) (lbl : Ω → ℝ) :
    IsZeroOrProbabilityMeasure (negCondMeasure P lbl) := by
  rw [negCondMeasure_def]; infer_instance

private lemma posEvent_ne_zero {P : Measure Ω} [IsProbabilityMeasure P] {lbl : Ω → ℝ}
    (hp0 : 0 < P.real {ω | lbl ω = 1}) : P {ω | lbl ω = 1} ≠ 0 :=
  (measureReal_ne_zero_iff (measure_ne_top P _)).mp hp0.ne'

private lemma negEvent_ne_zero {P : Measure Ω} [IsProbabilityMeasure P] {lbl : Ω → ℝ}
    (hae : ∀ᵐ ω ∂P, lbl ω = 1 ∨ lbl ω = -1) (hp1 : P.real {ω | lbl ω = 1} < 1) :
    P {ω | lbl ω = -1} ≠ 0 := by
  intro hneg0
  have hcov : Set.univ ⊆ {ω | lbl ω = 1} ∪ {ω | lbl ω = -1} ∪
      {ω | ¬ (lbl ω = 1 ∨ lbl ω = -1)} := fun ω _ ↦ by
    by_cases hω : lbl ω = 1 ∨ lbl ω = -1
    · exact hω.elim (Or.inl ∘ Or.inl) (Or.inl ∘ Or.inr)
    · exact Or.inr hω
  have hle : (1 : ℝ≥0∞) ≤ P {ω | lbl ω = 1} + P {ω | lbl ω = -1} +
      P {ω | ¬ (lbl ω = 1 ∨ lbl ω = -1)} :=
    calc (1 : ℝ≥0∞) = P Set.univ := measure_univ.symm
      _ ≤ P ({ω | lbl ω = 1} ∪ {ω | lbl ω = -1} ∪ {ω | ¬ (lbl ω = 1 ∨ lbl ω = -1)}) :=
        measure_mono hcov
      _ ≤ P ({ω | lbl ω = 1} ∪ {ω | lbl ω = -1}) + P {ω | ¬ (lbl ω = 1 ∨ lbl ω = -1)} :=
        measure_union_le _ _
      _ ≤ P {ω | lbl ω = 1} + P {ω | lbl ω = -1} + P {ω | ¬ (lbl ω = 1 ∨ lbl ω = -1)} := by
        gcongr; exact measure_union_le _ _
  rw [hneg0, ae_iff.mp hae, add_zero, add_zero] at hle
  have hreal : (1 : ℝ) ≤ P.real {ω | lbl ω = 1} := by
    simpa [Measure.real] using ENNReal.toReal_mono (measure_ne_top P _) hle
  linarith

/-- Under `0 < P.real {ω | lbl ω = 1}`, `posCondMeasure P lbl` is a probability measure. -/
theorem isProbabilityMeasure_posCondMeasure {P : Measure Ω} [IsProbabilityMeasure P]
    {lbl : Ω → ℝ} (hp0 : 0 < P.real {ω | lbl ω = 1}) :
    IsProbabilityMeasure (posCondMeasure P lbl) := by
  rw [posCondMeasure_def]
  exact ProbabilityTheory.cond_isProbabilityMeasure (posEvent_ne_zero hp0)

/-- Under almost-sure binary labels `lbl ω ∈ {1, -1}` and `P.real {ω | lbl ω = 1} < 1`,
`negCondMeasure P lbl` is a probability measure. -/
theorem isProbabilityMeasure_negCondMeasure {P : Measure Ω} [IsProbabilityMeasure P]
    {lbl : Ω → ℝ} (hae : ∀ᵐ ω ∂P, lbl ω = 1 ∨ lbl ω = -1)
    (hp1 : P.real {ω | lbl ω = 1} < 1) :
    IsProbabilityMeasure (negCondMeasure P lbl) := by
  rw [negCondMeasure_def]
  exact ProbabilityTheory.cond_isProbabilityMeasure (negEvent_ne_zero hae hp1)

/-- For a measurable almost-sure binary label `lbl ω ∈ {1, -1}`, the negative class prior
equals `1 - P.real {ω | lbl ω = 1}`. -/
theorem measureReal_neg_eq_one_sub {P : Measure Ω} [IsProbabilityMeasure P]
    {lbl : Ω → ℝ} (hm : Measurable lbl) (hae : ∀ᵐ ω ∂P, lbl ω = 1 ∨ lbl ω = -1) :
    P.real {ω | lbl ω = -1} = 1 - P.real {ω | lbl ω = 1} := by
  have hm_neg : MeasurableSet {ω | lbl ω = -1} := hm (measurableSet_singleton (-1))
  have hdisj : Disjoint {ω | lbl ω = 1} {ω | lbl ω = -1} :=
    Set.disjoint_left.mpr fun ω h1 h2 ↦ by
      simp only [Set.mem_ofPred_eq] at h1 h2; linarith
  have hae_univ : ({ω | lbl ω = 1} ∪ {ω | lbl ω = -1} : Set Ω) =ᵐ[P] Set.univ := by
    filter_upwards [hae] with ω hω
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ]
    exact iff_true_intro hω
  have hunion : P ({ω | lbl ω = 1} ∪ {ω | lbl ω = -1}) = 1 := by
    rw [measure_congr hae_univ, measure_univ]
  rw [measure_union hdisj hm_neg] at hunion
  have hreal := congrArg ENNReal.toReal hunion
  rw [ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _), ENNReal.toReal_one] at hreal
  change P.real {ω | lbl ω = 1} + P.real {ω | lbl ω = -1} = 1 at hreal
  linarith

/-- Conditional mean score of `h w (feat ·)` on the positive class `{ω | lbl ω = 1}`. -/
noncomputable def posScoreMean (P : Measure Ω) (feat : Ω → A) (lbl : Ω → ℝ)
    (h : W → A → ℝ) (w : W) : ℝ :=
  ∫ ω, h w (feat ω) ∂posCondMeasure P lbl

/-- Unfolding formula for `posScoreMean`. -/
theorem posScoreMean_def (P : Measure Ω) (feat : Ω → A) (lbl : Ω → ℝ)
    (h : W → A → ℝ) (w : W) :
    posScoreMean P feat lbl h w = ∫ ω, h w (feat ω) ∂posCondMeasure P lbl := rfl

/-- Conditional mean score of `h w (feat ·)` on the negative class `{ω | lbl ω = -1}`. -/
noncomputable def negScoreMean (P : Measure Ω) (feat : Ω → A) (lbl : Ω → ℝ)
    (h : W → A → ℝ) (w : W) : ℝ :=
  ∫ ω, h w (feat ω) ∂negCondMeasure P lbl

/-- Unfolding formula for `negScoreMean`. -/
theorem negScoreMean_def (P : Measure Ω) (feat : Ω → A) (lbl : Ω → ℝ)
    (h : W → A → ℝ) (w : W) :
    negScoreMean P feat lbl h w = ∫ ω, h w (feat ω) ∂negCondMeasure P lbl := rfl

private lemma memLp_cond {P : Measure Ω} {s : Set Ω} (hs : P s ≠ 0)
    {f : Ω → ℝ} (hf : MemLp f 2 P) : MemLp f 2 (ProbabilityTheory.cond P s) := by
  rw [ProbabilityTheory.cond]
  exact (hf.restrict s).smul_measure (ENNReal.inv_ne_top.mpr hs)

private lemma memLp_posCondMeasure {P : Measure Ω} [IsProbabilityMeasure P] {lbl : Ω → ℝ}
    (hp0 : 0 < P.real {ω | lbl ω = 1}) {f : Ω → ℝ} (hf : MemLp f 2 P) :
    MemLp f 2 (posCondMeasure P lbl) := by
  rw [posCondMeasure_def]; exact memLp_cond (posEvent_ne_zero hp0) hf

private lemma memLp_negCondMeasure {P : Measure Ω} [IsProbabilityMeasure P] {lbl : Ω → ℝ}
    (hae : ∀ᵐ ω ∂P, lbl ω = 1 ∨ lbl ω = -1) (hp1 : P.real {ω | lbl ω = 1} < 1)
    {f : Ω → ℝ} (hf : MemLp f 2 P) : MemLp f 2 (negCondMeasure P lbl) := by
  rw [negCondMeasure_def]; exact memLp_cond (negEvent_ne_zero hae hp1) hf

private lemma setIntegral_eq_measureReal_mul_integral_cond {P : Measure Ω} [IsFiniteMeasure P]
    {s : Set Ω} (hs : P s ≠ 0) (f : Ω → ℝ) :
    ∫ ω in s, f ω ∂P = P.real s * ∫ ω, f ω ∂ProbabilityTheory.cond P s := by
  rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul,
    ← measureReal_def, ← mul_assoc,
    mul_inv_cancel₀ ((measureReal_ne_zero_iff (measure_ne_top P s)).mpr hs), one_mul]

private lemma integrable_add_fun {μ : Measure Ω} {f g : Ω → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) : Integrable (fun ω ↦ f ω + g ω) μ := hf.add hg

private lemma integrable_sub_fun {μ : Measure Ω} {f g : Ω → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) : Integrable (fun ω ↦ f ω - g ω) μ := hf.sub hg

private lemma integral_sub_integral_eq_zero {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω → ℝ} (hf : Integrable f μ) : ∫ ω, f ω - ∫ x, f x ∂μ ∂μ = 0 := by
  rw [integral_sub hf (integrable_const _), integral_const, probReal_univ, smul_eq_mul, one_mul]
  exact sub_self _

private lemma integral_sub_const_sq {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω → ℝ} (hf : MemLp f 2 μ) (c : ℝ) :
    ∫ ω, (f ω - c) ^ 2 ∂μ =
      ∫ ω, (f ω - ∫ x, f x ∂μ) ^ 2 ∂μ + (c - ∫ x, f x ∂μ) ^ 2 := by
  let m := ∫ x, f x ∂μ
  have hfm : MemLp (fun ω ↦ f ω - m) 2 μ := hf.sub (memLp_const m)
  have hint_sq : Integrable (fun ω ↦ (f ω - m) ^ 2) μ := hfm.integrable_sq
  have hint_lin : Integrable (fun ω ↦ 2 * (m - c) * (f ω - m)) μ :=
    (hfm.integrable one_le_two).const_mul (2 * (m - c))
  have hint_const : Integrable (fun _ : Ω ↦ (m - c) ^ 2) μ := integrable_const _
  have hpoint : ∀ ω, (f ω - c) ^ 2 =
      (f ω - m) ^ 2 + 2 * (m - c) * (f ω - m) + (m - c) ^ 2 := fun ω ↦ by ring
  simp_rw [hpoint]
  rw [integral_add (integrable_add_fun hint_sq hint_lin) hint_const,
    integral_add hint_sq hint_lin, integral_const_mul,
    integral_sub_integral_eq_zero (hf.integrable one_le_two), mul_zero, add_zero,
    integral_const, probReal_univ, smul_eq_mul, one_mul]
  ring

private lemma integral_sub_mean_sq_eq {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    ∫ ω, (f ω - ∫ x, f x ∂μ) ^ 2 ∂μ = ∫ ω, f ω ^ 2 ∂μ - (∫ x, f x ∂μ) ^ 2 := by
  have h := integral_sub_const_sq hf 0
  simp only [sub_zero, zero_sub, neg_sq] at h
  linarith

end MeasuresAndMeans

section SurrogateLoss

variable {Ω A W : Type*} [MeasurableSpace Ω]

/-- Population-level AUC for a scoring function `h w (feat ·)`: the probability under
`(posCondMeasure P lbl).prod (negCondMeasure P lbl)` that a positive sample scores at least as
high as an independent negative sample. -/
noncomputable def populationAuc (P : Measure Ω) (feat : Ω → A) (lbl : Ω → ℝ)
    (h : W → A → ℝ) (w : W) : ℝ :=
  ((posCondMeasure P lbl).prod (negCondMeasure P lbl)).real
    {q : Ω × Ω | h w (feat q.2) ≤ h w (feat q.1)}

/-- Unfolding formula for `populationAuc`. -/
theorem populationAuc_def (P : Measure Ω) (feat : Ω → A) (lbl : Ω → ℝ)
    (h : W → A → ℝ) (w : W) :
    populationAuc P feat lbl h w =
      ((posCondMeasure P lbl).prod (negCondMeasure P lbl)).real
        {q : Ω × Ω | h w (feat q.2) ≤ h w (feat q.1)} := rfl

/-- `populationAuc` is nonnegative. -/
theorem populationAuc_nonneg (P : Measure Ω) (feat : Ω → A) (lbl : Ω → ℝ)
    (h : W → A → ℝ) (w : W) : 0 ≤ populationAuc P feat lbl h w := by
  rw [populationAuc_def]; exact measureReal_nonneg

/-- Under non-degenerate class priors, `populationAuc` is bounded above by `1`. -/
theorem populationAuc_le_one {P : Measure Ω} [IsProbabilityMeasure P] (feat : Ω → A)
    {lbl : Ω → ℝ} (hae : ∀ᵐ ω ∂P, lbl ω = 1 ∨ lbl ω = -1)
    (hp0 : 0 < P.real {ω | lbl ω = 1}) (hp1 : P.real {ω | lbl ω = 1} < 1)
    (h : W → A → ℝ) (w : W) : populationAuc P feat lbl h w ≤ 1 := by
  have _ := isProbabilityMeasure_posCondMeasure hp0
  have _ := isProbabilityMeasure_negCondMeasure hae hp1
  rw [populationAuc_def]; exact measureReal_le_one

/-- Under non-degenerate class priors, `populationAuc` lies in `[0, 1]`. -/
theorem populationAuc_mem_Icc {P : Measure Ω} [IsProbabilityMeasure P] (feat : Ω → A)
    {lbl : Ω → ℝ} (hae : ∀ᵐ ω ∂P, lbl ω = 1 ∨ lbl ω = -1)
    (hp0 : 0 < P.real {ω | lbl ω = 1}) (hp1 : P.real {ω | lbl ω = 1} < 1)
    (h : W → A → ℝ) (w : W) : populationAuc P feat lbl h w ∈ Set.Icc 0 1 :=
  ⟨populationAuc_nonneg P feat lbl h w, populationAuc_le_one feat hae hp0 hp1 h w⟩

/-- Squared surrogate AUC loss (`prob:auc_square`): expected squared margin violation
`(1 - h w (feat q.1) + h w (feat q.2)) ^ 2` under independent draws from `posCondMeasure P lbl`
and `negCondMeasure P lbl`. -/
noncomputable def aucSurrogateLoss (P : Measure Ω) (feat : Ω → A) (lbl : Ω → ℝ)
    (h : W → A → ℝ) (w : W) : ℝ :=
  ∫ q : Ω × Ω, (1 - h w (feat q.1) + h w (feat q.2)) ^ 2 ∂
    ((posCondMeasure P lbl).prod (negCondMeasure P lbl))

/-- Unfolding formula for `aucSurrogateLoss`. -/
theorem aucSurrogateLoss_def (P : Measure Ω) (feat : Ω → A) (lbl : Ω → ℝ)
    (h : W → A → ℝ) (w : W) :
    aucSurrogateLoss P feat lbl h w =
      ∫ q : Ω × Ω, (1 - h w (feat q.1) + h w (feat q.2)) ^ 2 ∂
        ((posCondMeasure P lbl).prod (negCondMeasure P lbl)) := rfl

/-- `aucSurrogateLoss` is nonnegative. -/
theorem aucSurrogateLoss_nonneg (P : Measure Ω) (feat : Ω → A) (lbl : Ω → ℝ)
    (h : W → A → ℝ) (w : W) : 0 ≤ aucSurrogateLoss P feat lbl h w := by
  rw [aucSurrogateLoss_def]; exact integral_nonneg fun _ ↦ sq_nonneg _

/-- Under non-degenerate class priors and finite second moment, the integrand of
`aucSurrogateLoss` is integrable with respect to the conditional product measure. -/
theorem integrable_aucSurrogateLoss_integrand {P : Measure Ω} [IsProbabilityMeasure P]
    {feat : Ω → A} {lbl : Ω → ℝ} (hae : ∀ᵐ ω ∂P, lbl ω = 1 ∨ lbl ω = -1)
    (hp0 : 0 < P.real {ω | lbl ω = 1}) (hp1 : P.real {ω | lbl ω = 1} < 1)
    {h : W → A → ℝ} {w : W} (hw : MemLp (fun ω ↦ h w (feat ω)) 2 P) :
    Integrable (fun q : Ω × Ω ↦ (1 - h w (feat q.1) + h w (feat q.2)) ^ 2)
      ((posCondMeasure P lbl).prod (negCondMeasure P lbl)) := by
  have _ := isProbabilityMeasure_posCondMeasure hp0
  have _ := isProbabilityMeasure_negCondMeasure hae hp1
  exact (((memLp_const (1 : ℝ)).sub
    ((memLp_posCondMeasure hp0 hw).comp_fst (negCondMeasure P lbl))).add
    ((memLp_negCondMeasure hae hp1 hw).comp_snd (posCondMeasure P lbl))).integrable_sq

/-- Exact decomposition of `aucSurrogateLoss` into the conditional positive variance, conditional
negative variance, and squared mean-margin gap `(1 - μ₊ + μ₋) ^ 2`. -/
theorem aucSurrogateLoss_eq {P : Measure Ω} [IsProbabilityMeasure P]
    {feat : Ω → A} {lbl : Ω → ℝ} (hae : ∀ᵐ ω ∂P, lbl ω = 1 ∨ lbl ω = -1)
    (hp0 : 0 < P.real {ω | lbl ω = 1}) (hp1 : P.real {ω | lbl ω = 1} < 1)
    {h : W → A → ℝ} {w : W} (hw : MemLp (fun ω ↦ h w (feat ω)) 2 P) :
    aucSurrogateLoss P feat lbl h w =
      (∫ ω, (h w (feat ω) - posScoreMean P feat lbl h w) ^ 2 ∂posCondMeasure P lbl) +
        (∫ ω, (h w (feat ω) - negScoreMean P feat lbl h w) ^ 2 ∂negCondMeasure P lbl) +
        (1 - posScoreMean P feat lbl h w + negScoreMean P feat lbl h w) ^ 2 := by
  have _ := isProbabilityMeasure_posCondMeasure hp0
  have _ := isProbabilityMeasure_negCondMeasure hae hp1
  have hw_pos := memLp_posCondMeasure hp0 hw
  have hw_neg := memLp_negCondMeasure hae hp1 hw
  let μp := posScoreMean P feat lbl h w
  let μn := negScoreMean P feat lbl h w
  let Ppos := posCondMeasure P lbl
  let Pneg := negCondMeasure P lbl
  let prodM := Ppos.prod Pneg
  let dp : Ω → ℝ := fun ω ↦ h w (feat ω) - μp
  let dn : Ω → ℝ := fun ω ↦ h w (feat ω) - μn
  have hdp_mem : MemLp dp 2 Ppos := hw_pos.sub (memLp_const μp)
  have hdn_mem : MemLp dn 2 Pneg := hw_neg.sub (memLp_const μn)
  have hdp_int : Integrable dp Ppos := hdp_mem.integrable one_le_two
  have hdn_int : Integrable dn Pneg := hdn_mem.integrable one_le_two
  have hc_int : Integrable (fun _ : Ω × Ω ↦ (1 - μp + μn) ^ 2) prodM := integrable_const _
  have hp_sq_int := (hdp_mem.comp_fst Pneg).integrable_sq
  have hn_sq_int := (hdn_mem.comp_snd Ppos).integrable_sq
  have hp_lin_int := (hdp_int.comp_fst Pneg).const_mul (-(2 * (1 - μp + μn)))
  have hn_lin_int := (hdn_int.comp_snd Ppos).const_mul (2 * (1 - μp + μn))
  have hcross_int := (hdp_int.mul_prod hdn_int).const_mul (-(2 : ℝ))
  have hdp_zero : ∫ ω, dp ω ∂Ppos = 0 :=
    integral_sub_integral_eq_zero (hw_pos.integrable one_le_two)
  have hdn_zero : ∫ ω, dn ω ∂Pneg = 0 :=
    integral_sub_integral_eq_zero (hw_neg.integrable one_le_two)
  have hpoint : ∀ q : Ω × Ω, (1 - h w (feat q.1) + h w (feat q.2)) ^ 2 =
      (1 - μp + μn) ^ 2 + dp q.1 ^ 2 + dn q.2 ^ 2 +
        (-(2 * (1 - μp + μn)) * dp q.1 + 2 * (1 - μp + μn) * dn q.2 +
          -(2 : ℝ) * (dp q.1 * dn q.2)) := fun q ↦ by dsimp [dp, dn]; ring
  rw [aucSurrogateLoss_def]
  simp_rw [hpoint]
  rw [integral_add (integrable_add_fun (integrable_add_fun hc_int hp_sq_int) hn_sq_int)
      (integrable_add_fun (integrable_add_fun hp_lin_int hn_lin_int) hcross_int),
    integral_add (integrable_add_fun hc_int hp_sq_int) hn_sq_int,
    integral_add hc_int hp_sq_int,
    integral_add (integrable_add_fun hp_lin_int hn_lin_int) hcross_int,
    integral_add hp_lin_int hn_lin_int,
    integral_const, probReal_univ, smul_eq_mul, one_mul,
    integral_fun_fst (fun ω ↦ dp ω ^ 2), probReal_univ, smul_eq_mul, one_mul,
    integral_fun_snd (fun ω ↦ dn ω ^ 2), probReal_univ, smul_eq_mul, one_mul,
    integral_const_mul, integral_fun_fst dp, probReal_univ, smul_eq_mul, one_mul, hdp_zero,
    mul_zero, integral_const_mul, integral_fun_snd dn, probReal_univ, smul_eq_mul, one_mul,
    hdn_zero, mul_zero, integral_const_mul, integral_prod_mul dp dn, hdp_zero, hdn_zero,
    mul_zero, mul_zero]
  ring

/-- The squared surrogate loss upper-bounds the pairwise ranking error probability
`1 - populationAuc P feat lbl h w`. -/
theorem one_sub_populationAuc_le_aucSurrogateLoss {P : Measure Ω} [IsProbabilityMeasure P]
    {feat : Ω → A} {lbl : Ω → ℝ} (hae : ∀ᵐ ω ∂P, lbl ω = 1 ∨ lbl ω = -1)
    (hp0 : 0 < P.real {ω | lbl ω = 1}) (hp1 : P.real {ω | lbl ω = 1} < 1)
    {h : W → A → ℝ} {w : W} (hw : MemLp (fun ω ↦ h w (feat ω)) 2 P) :
    1 - populationAuc P feat lbl h w ≤ aucSurrogateLoss P feat lbl h w := by
  have _ := isProbabilityMeasure_posCondMeasure hp0
  have _ := isProbabilityMeasure_negCondMeasure hae hp1
  let prodM := (posCondMeasure P lbl).prod (negCondMeasure P lbl)
  let S : Set (Ω × Ω) := {q : Ω × Ω | h w (feat q.2) ≤ h w (feat q.1)}
  have hdiff_ae : AEMeasurable (fun q : Ω × Ω ↦ h w (feat q.1) - h w (feat q.2)) prodM :=
    ((memLp_posCondMeasure hp0 hw).aestronglyMeasurable.aemeasurable.comp_fst).sub
      ((memLp_negCondMeasure hae hp1 hw).aestronglyMeasurable.aemeasurable.comp_snd)
  have hS_null : NullMeasurableSet S prodM := by
    have hpre : S = (fun q : Ω × Ω ↦ h w (feat q.1) - h w (feat q.2)) ⁻¹' Set.Ici 0 := by
      ext q; simp only [S, Set.mem_preimage, Set.mem_Ici, Set.mem_ofPred_eq, sub_nonneg]
    rw [hpre]; exact hdiff_ae.nullMeasurable measurableSet_Ici
  have hind_le : ∀ q : Ω × Ω,
      Sᶜ.indicator (fun _ ↦ (1 : ℝ)) q ≤ (1 - h w (feat q.1) + h w (feat q.2)) ^ 2 := fun q ↦ by
    by_cases hq : q ∈ Sᶜ
    · rw [Set.indicator_of_mem hq]
      simp only [S, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hq
      have hge1 : 1 ≤ 1 - h w (feat q.1) + h w (feat q.2) := by linarith
      nlinarith
    · rw [Set.indicator_of_notMem hq]; exact sq_nonneg _
  calc
    1 - populationAuc P feat lbl h w
        = prodM.real Sᶜ := by rw [populationAuc_def, probReal_compl_eq_one_sub₀ hS_null]
    _ = ∫ q, Sᶜ.indicator (fun _ ↦ (1 : ℝ)) q ∂prodM := by
          rw [integral_indicator₀ hS_null.compl, setIntegral_const, smul_eq_mul, mul_one]
    _ ≤ ∫ q, (1 - h w (feat q.1) + h w (feat q.2)) ^ 2 ∂prodM :=
          integral_mono ((integrable_const (1 : ℝ)).indicator₀ hS_null.compl)
            (integrable_aucSurrogateLoss_integrand hae hp0 hp1 hw) hind_le
    _ = aucSurrogateLoss P feat lbl h w := (aucSurrogateLoss_def P feat lbl h w).symm

end SurrogateLoss

section MinMaxFormulation

variable {Ω A W : Type*} [MeasurableSpace Ω]

/-- Pointwise integrand `F(w, s, r, y; z)` of the min-max AUC formulation (`auc_min-max-1`),
with positive class prior `p = P.real {ω' | lbl ω' = 1}`. -/
noncomputable def aucMinMaxIntegrand (P : Measure Ω) (feat : Ω → A) (lbl : Ω → ℝ)
    (h : W → A → ℝ) (w : W) (s r y : ℝ) (ω : Ω) : ℝ :=
  let p := P.real {ω' | lbl ω' = 1}
  let indPos := Set.indicator {ω' | lbl ω' = 1} (fun _ ↦ (1 : ℝ)) ω
  let indNeg := Set.indicator {ω' | lbl ω' = -1} (fun _ ↦ (1 : ℝ)) ω
  (1 - p) * (h w (feat ω) - s) ^ 2 * indPos +
    p * (h w (feat ω) - r) ^ 2 * indNeg +
    2 * (1 + y) * (p * h w (feat ω) * indNeg - (1 - p) * h w (feat ω) * indPos) -
    p * (1 - p) * y ^ 2

/-- Unfolding formula for `aucMinMaxIntegrand`. -/
theorem aucMinMaxIntegrand_def (P : Measure Ω) (feat : Ω → A) (lbl : Ω → ℝ)
    (h : W → A → ℝ) (w : W) (s r y : ℝ) (ω : Ω) :
    aucMinMaxIntegrand P feat lbl h w s r y ω =
      (1 - P.real {ω' | lbl ω' = 1}) * (h w (feat ω) - s) ^ 2 *
          Set.indicator {ω' | lbl ω' = 1} (fun _ ↦ (1 : ℝ)) ω +
        P.real {ω' | lbl ω' = 1} * (h w (feat ω) - r) ^ 2 *
          Set.indicator {ω' | lbl ω' = -1} (fun _ ↦ (1 : ℝ)) ω +
        2 * (1 + y) *
          (P.real {ω' | lbl ω' = 1} * h w (feat ω) *
              Set.indicator {ω' | lbl ω' = -1} (fun _ ↦ (1 : ℝ)) ω -
            (1 - P.real {ω' | lbl ω' = 1}) * h w (feat ω) *
              Set.indicator {ω' | lbl ω' = 1} (fun _ ↦ (1 : ℝ)) ω) -
        P.real {ω' | lbl ω' = 1} * (1 - P.real {ω' | lbl ω' = 1}) * y ^ 2 := rfl

/-- Evaluation of `aucMinMaxIntegrand` on a positive-class sample `lbl ω = 1`. -/
theorem aucMinMaxIntegrand_of_pos (P : Measure Ω) (feat : Ω → A) {lbl : Ω → ℝ}
    (h : W → A → ℝ) (w : W) (s r y : ℝ) {ω : Ω} (hω : lbl ω = 1) :
    aucMinMaxIntegrand P feat lbl h w s r y ω =
      (1 - P.real {ω' | lbl ω' = 1}) * (h w (feat ω) - s) ^ 2 -
        2 * (1 + y) * (1 - P.real {ω' | lbl ω' = 1}) * h w (feat ω) -
        P.real {ω' | lbl ω' = 1} * (1 - P.real {ω' | lbl ω' = 1}) * y ^ 2 := by
  have hne : lbl ω ≠ -1 := by linarith
  rw [aucMinMaxIntegrand_def,
    Set.indicator_of_mem (by simpa only [Set.mem_ofPred_eq] using hω),
    Set.indicator_of_notMem (by simpa only [Set.mem_ofPred_eq] using hne)]
  ring

/-- Evaluation of `aucMinMaxIntegrand` on a negative-class sample `lbl ω = -1`. -/
theorem aucMinMaxIntegrand_of_neg (P : Measure Ω) (feat : Ω → A) {lbl : Ω → ℝ}
    (h : W → A → ℝ) (w : W) (s r y : ℝ) {ω : Ω} (hω : lbl ω = -1) :
    aucMinMaxIntegrand P feat lbl h w s r y ω =
      P.real {ω' | lbl ω' = 1} * (h w (feat ω) - r) ^ 2 +
        2 * (1 + y) * P.real {ω' | lbl ω' = 1} * h w (feat ω) -
        P.real {ω' | lbl ω' = 1} * (1 - P.real {ω' | lbl ω' = 1}) * y ^ 2 := by
  have hne : lbl ω ≠ 1 := by linarith
  rw [aucMinMaxIntegrand_def,
    Set.indicator_of_notMem (by simpa only [Set.mem_ofPred_eq] using hne),
    Set.indicator_of_mem (by simpa only [Set.mem_ofPred_eq] using hω)]
  ring

/-- Expected min-max AUC objective `f(w, s, r, y) = E[F(w, s, r, y; z)]` (`auc_min-max-1`). -/
noncomputable def aucMinMaxObj (P : Measure Ω) (feat : Ω → A) (lbl : Ω → ℝ)
    (h : W → A → ℝ) (w : W) (s r y : ℝ) : ℝ :=
  ∫ ω, aucMinMaxIntegrand P feat lbl h w s r y ω ∂P

/-- Unfolding formula for `aucMinMaxObj`. -/
theorem aucMinMaxObj_def (P : Measure Ω) (feat : Ω → A) (lbl : Ω → ℝ)
    (h : W → A → ℝ) (w : W) (s r y : ℝ) :
    aucMinMaxObj P feat lbl h w s r y =
      ∫ ω, aucMinMaxIntegrand P feat lbl h w s r y ω ∂P := rfl

private lemma aucMinMaxIntegrand_eq_indicators (P : Measure Ω) (feat : Ω → A) (lbl : Ω → ℝ)
    (h : W → A → ℝ) (w : W) (s r y : ℝ) (ω : Ω) :
    aucMinMaxIntegrand P feat lbl h w s r y ω =
      {ω' | lbl ω' = 1}.indicator
          (fun ω' ↦ (1 - P.real {ω'' | lbl ω'' = 1}) * (h w (feat ω') - s) ^ 2) ω +
        {ω' | lbl ω' = -1}.indicator
          (fun ω' ↦ P.real {ω'' | lbl ω'' = 1} * (h w (feat ω') - r) ^ 2) ω +
        ({ω' | lbl ω' = -1}.indicator
            (fun ω' ↦ 2 * (1 + y) * P.real {ω'' | lbl ω'' = 1} * h w (feat ω')) ω -
          {ω' | lbl ω' = 1}.indicator
            (fun ω' ↦
              2 * (1 + y) * (1 - P.real {ω'' | lbl ω'' = 1}) * h w (feat ω')) ω) -
        P.real {ω' | lbl ω' = 1} * (1 - P.real {ω' | lbl ω' = 1}) * y ^ 2 := by
  rw [aucMinMaxIntegrand_def]
  by_cases h1 : lbl ω = 1
  · have h2 : lbl ω ≠ -1 := by linarith
    simp_rw [Set.indicator_of_mem (show ω ∈ {ω' | lbl ω' = 1} from h1),
      Set.indicator_of_notMem (show ω ∉ {ω' | lbl ω' = -1} from h2)]
    ring
  · by_cases h2 : lbl ω = -1
    · simp_rw [Set.indicator_of_notMem (show ω ∉ {ω' | lbl ω' = 1} from h1),
        Set.indicator_of_mem (show ω ∈ {ω' | lbl ω' = -1} from h2)]
      ring
    · simp_rw [Set.indicator_of_notMem (show ω ∉ {ω' | lbl ω' = 1} from h1),
        Set.indicator_of_notMem (show ω ∉ {ω' | lbl ω' = -1} from h2)]
      ring

private lemma aucMinMaxIntegrand_parts_integrable {P : Measure Ω} [IsProbabilityMeasure P]
    {feat : Ω → A} {lbl : Ω → ℝ} (hm : Measurable lbl)
    {h : W → A → ℝ} {w : W} (hw : MemLp (fun ω ↦ h w (feat ω)) 2 P) (s r y : ℝ) :
    Integrable ({ω' | lbl ω' = 1}.indicator
        (fun ω' ↦ (1 - P.real {ω'' | lbl ω'' = 1}) * (h w (feat ω') - s) ^ 2)) P ∧
      Integrable ({ω' | lbl ω' = -1}.indicator
        (fun ω' ↦ P.real {ω'' | lbl ω'' = 1} * (h w (feat ω') - r) ^ 2)) P ∧
      Integrable ({ω' | lbl ω' = -1}.indicator
        (fun ω' ↦ 2 * (1 + y) * P.real {ω'' | lbl ω'' = 1} * h w (feat ω'))) P ∧
      Integrable ({ω' | lbl ω' = 1}.indicator
        (fun ω' ↦ 2 * (1 + y) * (1 - P.real {ω'' | lbl ω'' = 1}) * h w (feat ω'))) P := by
  have hm_pos : MeasurableSet {ω | lbl ω = 1} := hm (measurableSet_singleton 1)
  have hm_neg : MeasurableSet {ω | lbl ω = -1} := hm (measurableSet_singleton (-1))
  have hint_g : Integrable (fun ω ↦ h w (feat ω)) P := hw.integrable one_le_two
  have hint_s : Integrable (fun ω ↦ (h w (feat ω) - s) ^ 2) P :=
    (hw.sub (memLp_const s)).integrable_sq
  have hint_r : Integrable (fun ω ↦ (h w (feat ω) - r) ^ 2) P :=
    (hw.sub (memLp_const r)).integrable_sq
  exact ⟨(hint_s.const_mul _).indicator hm_pos, (hint_r.const_mul _).indicator hm_neg,
    (hint_g.const_mul _).indicator hm_neg, (hint_g.const_mul _).indicator hm_pos⟩

/-- Under measurable binary labels and finite second moment `MemLp (fun ω ↦ h w (feat ω)) 2 P`,
the min-max integrand `aucMinMaxIntegrand P feat lbl h w s r y` is `P`-integrable. -/
theorem integrable_aucMinMaxIntegrand {P : Measure Ω} [IsProbabilityMeasure P]
    {feat : Ω → A} {lbl : Ω → ℝ} (hm : Measurable lbl)
    {h : W → A → ℝ} {w : W} (hw : MemLp (fun ω ↦ h w (feat ω)) 2 P) (s r y : ℝ) :
    Integrable (aucMinMaxIntegrand P feat lbl h w s r y) P := by
  obtain ⟨h1, h2, h3, h4⟩ := aucMinMaxIntegrand_parts_integrable hm hw s r y
  change Integrable (fun ω ↦ aucMinMaxIntegrand P feat lbl h w s r y ω) P
  simp_rw [aucMinMaxIntegrand_eq_indicators]
  exact ((h1.add h2).add (h3.sub h4)).sub (integrable_const _)

/-- Exact quadratic expansion of `aucMinMaxObj P feat lbl h w s r y` in terms of the conditional
class expectations, `(s - μ₊) ^ 2`, `(r - μ₋) ^ 2`, and
`-(y - (μ₋ - μ₊)) ^ 2 + (μ₋ - μ₊) ^ 2 + 2 * (μ₋ - μ₊)`. -/
theorem aucMinMaxObj_eq {P : Measure Ω} [IsProbabilityMeasure P]
    {feat : Ω → A} {lbl : Ω → ℝ} (hm : Measurable lbl)
    (hae : ∀ᵐ ω ∂P, lbl ω = 1 ∨ lbl ω = -1)
    (hp0 : 0 < P.real {ω | lbl ω = 1}) (hp1 : P.real {ω | lbl ω = 1} < 1)
    {h : W → A → ℝ} {w : W} (hw : MemLp (fun ω ↦ h w (feat ω)) 2 P)
    (s r y : ℝ) :
    aucMinMaxObj P feat lbl h w s r y =
      P.real {ω | lbl ω = 1} * (1 - P.real {ω | lbl ω = 1}) *
        ((∫ ω, (h w (feat ω) - posScoreMean P feat lbl h w) ^ 2 ∂posCondMeasure P lbl) +
          (∫ ω, (h w (feat ω) - negScoreMean P feat lbl h w) ^ 2 ∂negCondMeasure P lbl) +
          (s - posScoreMean P feat lbl h w) ^ 2 +
          (r - negScoreMean P feat lbl h w) ^ 2 +
          (-(y - (negScoreMean P feat lbl h w - posScoreMean P feat lbl h w)) ^ 2 +
            (negScoreMean P feat lbl h w - posScoreMean P feat lbl h w) ^ 2 +
            2 * (negScoreMean P feat lbl h w - posScoreMean P feat lbl h w))) := by
  have _ := isProbabilityMeasure_posCondMeasure hp0
  have _ := isProbabilityMeasure_negCondMeasure hae hp1
  have hm_pos : MeasurableSet {ω | lbl ω = 1} := hm (measurableSet_singleton 1)
  have hm_neg : MeasurableSet {ω | lbl ω = -1} := hm (measurableSet_singleton (-1))
  obtain ⟨h1, h2, h3, h4⟩ := aucMinMaxIntegrand_parts_integrable hm hw s r y
  rw [aucMinMaxObj_def]
  simp_rw [aucMinMaxIntegrand_eq_indicators]
  rw [integral_sub (integrable_add_fun (integrable_add_fun h1 h2) (integrable_sub_fun h3 h4))
      (integrable_const _),
    integral_add (integrable_add_fun h1 h2) (integrable_sub_fun h3 h4),
    integral_add h1 h2, integral_sub h3 h4, integral_indicator hm_pos, integral_indicator hm_neg,
    integral_indicator hm_neg, integral_indicator hm_pos, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul,
    setIntegral_eq_measureReal_mul_integral_cond (posEvent_ne_zero hp0),
    setIntegral_eq_measureReal_mul_integral_cond (negEvent_ne_zero hae hp1),
    setIntegral_eq_measureReal_mul_integral_cond (negEvent_ne_zero hae hp1),
    setIntegral_eq_measureReal_mul_integral_cond (posEvent_ne_zero hp0),
    measureReal_neg_eq_one_sub hm hae, ← posCondMeasure_def, ← negCondMeasure_def,
    ← posScoreMean_def, ← negScoreMean_def,
    integral_sub_const_sq (memLp_posCondMeasure hp0 hw) s,
    integral_sub_const_sq (memLp_negCondMeasure hae hp1 hw) r,
    ← posScoreMean_def, ← negScoreMean_def]
  ring

/-- Second-moment form of `aucMinMaxObj_eq`, replacing conditional variances with
`∫ ω, h w (feat ω) ^ 2 ∂P₊ - μ₊ ^ 2` and `∫ ω, h w (feat ω) ^ 2 ∂P₋ - μ₋ ^ 2`. -/
theorem aucMinMaxObj_eq_secondMoment {P : Measure Ω} [IsProbabilityMeasure P]
    {feat : Ω → A} {lbl : Ω → ℝ} (hm : Measurable lbl)
    (hae : ∀ᵐ ω ∂P, lbl ω = 1 ∨ lbl ω = -1)
    (hp0 : 0 < P.real {ω | lbl ω = 1}) (hp1 : P.real {ω | lbl ω = 1} < 1)
    {h : W → A → ℝ} {w : W} (hw : MemLp (fun ω ↦ h w (feat ω)) 2 P)
    (s r y : ℝ) :
    aucMinMaxObj P feat lbl h w s r y =
      P.real {ω | lbl ω = 1} * (1 - P.real {ω | lbl ω = 1}) *
        ((∫ ω, h w (feat ω) ^ 2 ∂posCondMeasure P lbl - posScoreMean P feat lbl h w ^ 2) +
          (∫ ω, h w (feat ω) ^ 2 ∂negCondMeasure P lbl - negScoreMean P feat lbl h w ^ 2) +
          (s - posScoreMean P feat lbl h w) ^ 2 +
          (r - negScoreMean P feat lbl h w) ^ 2 +
          (-(y - (negScoreMean P feat lbl h w - posScoreMean P feat lbl h w)) ^ 2 +
            (negScoreMean P feat lbl h w - posScoreMean P feat lbl h w) ^ 2 +
            2 * (negScoreMean P feat lbl h w - posScoreMean P feat lbl h w))) := by
  have _ := isProbabilityMeasure_posCondMeasure hp0
  have _ := isProbabilityMeasure_negCondMeasure hae hp1
  rw [aucMinMaxObj_eq hm hae hp0 hp1 hw s r y, posScoreMean_def, negScoreMean_def,
    integral_sub_mean_sq_eq (memLp_posCondMeasure hp0 hw),
    integral_sub_mean_sq_eq (memLp_negCondMeasure hae hp1 hw),
    ← posScoreMean_def, ← negScoreMean_def]

/-- Alternative form of `aucMinMaxObj_eq` expressing `aucMinMaxObj` directly in terms of
`aucSurrogateLoss`. -/
theorem aucMinMaxObj_eq_aucSurrogateLoss {P : Measure Ω} [IsProbabilityMeasure P]
    {feat : Ω → A} {lbl : Ω → ℝ} (hm : Measurable lbl)
    (hae : ∀ᵐ ω ∂P, lbl ω = 1 ∨ lbl ω = -1)
    (hp0 : 0 < P.real {ω | lbl ω = 1}) (hp1 : P.real {ω | lbl ω = 1} < 1)
    {h : W → A → ℝ} {w : W} (hw : MemLp (fun ω ↦ h w (feat ω)) 2 P)
    (s r y : ℝ) :
    aucMinMaxObj P feat lbl h w s r y =
      P.real {ω | lbl ω = 1} * (1 - P.real {ω | lbl ω = 1}) *
        ((s - posScoreMean P feat lbl h w) ^ 2 +
          (r - negScoreMean P feat lbl h w) ^ 2 +
          aucSurrogateLoss P feat lbl h w - 1 -
          (y - (negScoreMean P feat lbl h w - posScoreMean P feat lbl h w)) ^ 2) := by
  rw [aucMinMaxObj_eq hm hae hp0 hp1 hw s r y, aucSurrogateLoss_eq hae hp0 hp1 hw]; ring

/-- The dual variable `y = μ₋ - μ₊` maximizes `y ↦ aucMinMaxObj P feat lbl h w s r y` over
`Set.univ`. -/
theorem isMaxOn_aucMinMaxObj {P : Measure Ω} [IsProbabilityMeasure P]
    {feat : Ω → A} {lbl : Ω → ℝ} (hm : Measurable lbl)
    (hae : ∀ᵐ ω ∂P, lbl ω = 1 ∨ lbl ω = -1)
    (hp0 : 0 < P.real {ω | lbl ω = 1}) (hp1 : P.real {ω | lbl ω = 1} < 1)
    {h : W → A → ℝ} {w : W} (hw : MemLp (fun ω ↦ h w (feat ω)) 2 P)
    (s r : ℝ) :
    IsMaxOn (fun y ↦ aucMinMaxObj P feat lbl h w s r y) Set.univ
      (negScoreMean P feat lbl h w - posScoreMean P feat lbl h w) := by
  refine isMaxOn_iff.mpr fun y _ ↦ ?_
  rw [aucMinMaxObj_eq_aucSurrogateLoss hm hae hp0 hp1 hw s r y,
    aucMinMaxObj_eq_aucSurrogateLoss hm hae hp0 hp1 hw s r
      (negScoreMean P feat lbl h w - posScoreMean P feat lbl h w),
    sub_self, zero_pow two_ne_zero, sub_zero]
  have hprior := mul_pos hp0 (sub_pos.mpr hp1)
  nlinarith [sq_nonneg (y - (negScoreMean P feat lbl h w - posScoreMean P feat lbl h w))]

/-- `y` globally maximizes `y ↦ aucMinMaxObj P feat lbl h w s r y` if and only if
`y = negScoreMean P feat lbl h w - posScoreMean P feat lbl h w`. -/
theorem isMaxOn_aucMinMaxObj_iff {P : Measure Ω} [IsProbabilityMeasure P]
    {feat : Ω → A} {lbl : Ω → ℝ} (hm : Measurable lbl)
    (hae : ∀ᵐ ω ∂P, lbl ω = 1 ∨ lbl ω = -1)
    (hp0 : 0 < P.real {ω | lbl ω = 1}) (hp1 : P.real {ω | lbl ω = 1} < 1)
    {h : W → A → ℝ} {w : W} (hw : MemLp (fun ω ↦ h w (feat ω)) 2 P)
    (s r y : ℝ) :
    IsMaxOn (fun z ↦ aucMinMaxObj P feat lbl h w s r z) Set.univ y ↔
      y = negScoreMean P feat lbl h w - posScoreMean P feat lbl h w := by
  constructor
  · intro hy
    have hge := (isMaxOn_iff.mp hy)
      (negScoreMean P feat lbl h w - posScoreMean P feat lbl h w) (Set.mem_univ _)
    rw [aucMinMaxObj_eq_aucSurrogateLoss hm hae hp0 hp1 hw s r y,
      aucMinMaxObj_eq_aucSurrogateLoss hm hae hp0 hp1 hw s r
        (negScoreMean P feat lbl h w - posScoreMean P feat lbl h w),
      sub_self, zero_pow two_ne_zero, sub_zero] at hge
    have hprior := mul_pos hp0 (sub_pos.mpr hp1)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by nlinarith) (sq_nonneg _)))
  · rintro rfl; exact isMaxOn_aucMinMaxObj hm hae hp0 hp1 hw s r

/-- There exists a unique global maximizer `y` of `y ↦ aucMinMaxObj P feat lbl h w s r y`. -/
theorem existsUnique_isMaxOn_aucMinMaxObj {P : Measure Ω} [IsProbabilityMeasure P]
    {feat : Ω → A} {lbl : Ω → ℝ} (hm : Measurable lbl)
    (hae : ∀ᵐ ω ∂P, lbl ω = 1 ∨ lbl ω = -1)
    (hp0 : 0 < P.real {ω | lbl ω = 1}) (hp1 : P.real {ω | lbl ω = 1} < 1)
    {h : W → A → ℝ} {w : W} (hw : MemLp (fun ω ↦ h w (feat ω)) 2 P)
    (s r : ℝ) :
    ∃! y, IsMaxOn (fun z ↦ aucMinMaxObj P feat lbl h w s r z) Set.univ y :=
  ⟨negScoreMean P feat lbl h w - posScoreMean P feat lbl h w,
    isMaxOn_aucMinMaxObj hm hae hp0 hp1 hw s r,
    fun y hy ↦ (isMaxOn_aucMinMaxObj_iff hm hae hp0 hp1 hw s r y).mp hy⟩

/-- Exact dual maximization formula: the supremum over `y ∈ ℝ` of
`aucMinMaxObj P feat lbl h w s r y` equals
`p * (1 - p) * ((s - μ₊) ^ 2 + (r - μ₋) ^ 2 + aucSurrogateLoss P feat lbl h w - 1)`. -/
theorem sSup_aucMinMaxObj_eq_aucSurrogateLoss {P : Measure Ω} [IsProbabilityMeasure P]
    {feat : Ω → A} {lbl : Ω → ℝ} (hm : Measurable lbl)
    (hae : ∀ᵐ ω ∂P, lbl ω = 1 ∨ lbl ω = -1)
    (hp0 : 0 < P.real {ω | lbl ω = 1}) (hp1 : P.real {ω | lbl ω = 1} < 1)
    {h : W → A → ℝ} {w : W} (hw : MemLp (fun ω ↦ h w (feat ω)) 2 P)
    (s r : ℝ) :
    sSup (Set.range fun y ↦ aucMinMaxObj P feat lbl h w s r y) =
      P.real {ω | lbl ω = 1} * (1 - P.real {ω | lbl ω = 1}) *
        ((s - posScoreMean P feat lbl h w) ^ 2 +
          (r - negScoreMean P feat lbl h w) ^ 2 +
          aucSurrogateLoss P feat lbl h w - 1) := by
  let yStar := negScoreMean P feat lbl h w - posScoreMean P feat lbl h w
  have hmax := isMaxOn_aucMinMaxObj hm hae hp0 hp1 hw s r
  have hlub : IsLUB (Set.range fun y ↦ aucMinMaxObj P feat lbl h w s r y)
      (aucMinMaxObj P feat lbl h w s r yStar) :=
    ⟨by rintro _ ⟨y, rfl⟩; exact hmax (Set.mem_univ y), fun _ hb ↦ hb ⟨yStar, rfl⟩⟩
  rw [hlub.csSup_eq (Set.range_nonempty _),
    aucMinMaxObj_eq_aucSurrogateLoss hm hae hp0 hp1 hw s r yStar]
  simp only [yStar, sub_self, zero_pow two_ne_zero, sub_zero]

/-- The conditional class means `(μ₊, μ₋)` minimize
`sr ↦ sSup (Set.range fun y ↦ aucMinMaxObj P feat lbl h w sr.1 sr.2 y)` over `Set.univ`. -/
theorem isMinOn_sSup_aucMinMaxObj {P : Measure Ω} [IsProbabilityMeasure P]
    {feat : Ω → A} {lbl : Ω → ℝ} (hm : Measurable lbl)
    (hae : ∀ᵐ ω ∂P, lbl ω = 1 ∨ lbl ω = -1)
    (hp0 : 0 < P.real {ω | lbl ω = 1}) (hp1 : P.real {ω | lbl ω = 1} < 1)
    {h : W → A → ℝ} {w : W} (hw : MemLp (fun ω ↦ h w (feat ω)) 2 P) :
    IsMinOn
      (fun sr : ℝ × ℝ ↦ sSup (Set.range fun y ↦ aucMinMaxObj P feat lbl h w sr.1 sr.2 y))
      Set.univ (posScoreMean P feat lbl h w, negScoreMean P feat lbl h w) := by
  refine isMinOn_iff.mpr fun sr _ ↦ ?_
  rw [sSup_aucMinMaxObj_eq_aucSurrogateLoss hm hae hp0 hp1 hw sr.1 sr.2,
    sSup_aucMinMaxObj_eq_aucSurrogateLoss hm hae hp0 hp1 hw
      (posScoreMean P feat lbl h w) (negScoreMean P feat lbl h w)]
  have hprior := mul_pos hp0 (sub_pos.mpr hp1)
  simp_rw [sub_self, zero_pow two_ne_zero, zero_add]
  nlinarith [sq_nonneg (sr.1 - posScoreMean P feat lbl h w),
    sq_nonneg (sr.2 - negScoreMean P feat lbl h w)]

/-- `(s, r)` minimizes `sr ↦ sSup (Set.range fun y ↦ aucMinMaxObj P feat lbl h w sr.1 sr.2 y)` over
`Set.univ` if and only if `(s, r) = (posScoreMean P feat lbl h w, negScoreMean P feat lbl h w)`. -/
theorem isMinOn_sSup_aucMinMaxObj_iff {P : Measure Ω} [IsProbabilityMeasure P]
    {feat : Ω → A} {lbl : Ω → ℝ} (hm : Measurable lbl)
    (hae : ∀ᵐ ω ∂P, lbl ω = 1 ∨ lbl ω = -1)
    (hp0 : 0 < P.real {ω | lbl ω = 1}) (hp1 : P.real {ω | lbl ω = 1} < 1)
    {h : W → A → ℝ} {w : W} (hw : MemLp (fun ω ↦ h w (feat ω)) 2 P)
    (sr : ℝ × ℝ) :
    IsMinOn
        (fun q : ℝ × ℝ ↦ sSup (Set.range fun y ↦ aucMinMaxObj P feat lbl h w q.1 q.2 y))
        Set.univ sr ↔
      sr = (posScoreMean P feat lbl h w, negScoreMean P feat lbl h w) := by
  constructor
  · intro hmin
    have hle := (isMinOn_iff.mp hmin)
      (posScoreMean P feat lbl h w, negScoreMean P feat lbl h w) (Set.mem_univ _)
    rw [sSup_aucMinMaxObj_eq_aucSurrogateLoss hm hae hp0 hp1 hw sr.1 sr.2,
      sSup_aucMinMaxObj_eq_aucSurrogateLoss hm hae hp0 hp1 hw
        (posScoreMean P feat lbl h w) (negScoreMean P feat lbl h w)] at hle
    simp_rw [sub_self, zero_pow two_ne_zero, zero_add] at hle
    have hprior := mul_pos hp0 (sub_pos.mpr hp1)
    have hs : sr.1 = posScoreMean P feat lbl h w := sub_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm (by nlinarith [sq_nonneg (sr.2 - negScoreMean P feat lbl h w)]) (sq_nonneg _)))
    have hr : sr.2 = negScoreMean P feat lbl h w := sub_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm (by nlinarith [sq_nonneg (sr.1 - posScoreMean P feat lbl h w)]) (sq_nonneg _)))
    exact Prod.ext hs hr
  · rintro rfl; exact isMinOn_sSup_aucMinMaxObj hm hae hp0 hp1 hw

/-- Exact inf-sup reduction for fixed `w`: minimizing over `(s, r) ∈ ℝ × ℝ` gives
`p * (1 - p) * (aucSurrogateLoss P feat lbl h w - 1)`, attained at `(μ₊, μ₋)`. -/
theorem sInf_sSup_aucMinMaxObj_eq {P : Measure Ω} [IsProbabilityMeasure P]
    {feat : Ω → A} {lbl : Ω → ℝ} (hm : Measurable lbl)
    (hae : ∀ᵐ ω ∂P, lbl ω = 1 ∨ lbl ω = -1)
    (hp0 : 0 < P.real {ω | lbl ω = 1}) (hp1 : P.real {ω | lbl ω = 1} < 1)
    {h : W → A → ℝ} {w : W} (hw : MemLp (fun ω ↦ h w (feat ω)) 2 P) :
    sInf (Set.range fun sr : ℝ × ℝ ↦
        sSup (Set.range fun y ↦ aucMinMaxObj P feat lbl h w sr.1 sr.2 y)) =
      P.real {ω | lbl ω = 1} * (1 - P.real {ω | lbl ω = 1}) *
        (aucSurrogateLoss P feat lbl h w - 1) := by
  let srStar := (posScoreMean P feat lbl h w, negScoreMean P feat lbl h w)
  have hmin := isMinOn_sSup_aucMinMaxObj hm hae hp0 hp1 hw
  have hglb : IsGLB
      (Set.range fun sr : ℝ × ℝ ↦
        sSup (Set.range fun y ↦ aucMinMaxObj P feat lbl h w sr.1 sr.2 y))
      (sSup (Set.range fun y ↦ aucMinMaxObj P feat lbl h w srStar.1 srStar.2 y)) :=
    ⟨by rintro _ ⟨sr, rfl⟩; exact hmin (Set.mem_univ sr), fun _ hb ↦ hb ⟨srStar, rfl⟩⟩
  rw [hglb.csInf_eq (Set.range_nonempty _),
    sSup_aucMinMaxObj_eq_aucSurrogateLoss hm hae hp0 hp1 hw srStar.1 srStar.2]
  simp only [srStar, sub_self, zero_pow two_ne_zero, zero_add]

/-- Global equivalence between the min-max AUC problem and squared-surrogate AUC minimization:
`(w₀, s₀, r₀)` minimizes `(w, s, r) ↦ sSup (Set.range (aucMinMaxObj P feat lbl h w s r))` over
parameters `w` with `MemLp (fun ω ↦ h w (feat ω)) 2 P` if and only if `w₀` minimizes
`aucSurrogateLoss P feat lbl h` on the same domain and `s₀ = μ₊(w₀)`, `r₀ = μ₋(w₀)`. -/
theorem isMinOn_aucMinMax_iff_isMinOn_aucSurrogateLoss {P : Measure Ω} [IsProbabilityMeasure P]
    {feat : Ω → A} {lbl : Ω → ℝ} (hm : Measurable lbl)
    (hae : ∀ᵐ ω ∂P, lbl ω = 1 ∨ lbl ω = -1)
    (hp0 : 0 < P.real {ω | lbl ω = 1}) (hp1 : P.real {ω | lbl ω = 1} < 1)
    {h : W → A → ℝ} {w₀ : W} (hw₀ : MemLp (fun ω ↦ h w₀ (feat ω)) 2 P)
    (s₀ r₀ : ℝ) :
    IsMinOn
        (fun x : W × ℝ × ℝ ↦
          sSup (Set.range fun y ↦ aucMinMaxObj P feat lbl h x.1 x.2.1 x.2.2 y))
        {x : W × ℝ × ℝ | MemLp (fun ω ↦ h x.1 (feat ω)) 2 P}
        (w₀, s₀, r₀) ↔
      IsMinOn (aucSurrogateLoss P feat lbl h)
        {w : W | MemLp (fun ω ↦ h w (feat ω)) 2 P} w₀ ∧
        s₀ = posScoreMean P feat lbl h w₀ ∧
        r₀ = negScoreMean P feat lbl h w₀ := by
  have hprior := mul_pos hp0 (sub_pos.mpr hp1)
  constructor
  · intro hmin
    have hmin' := isMinOn_iff.mp hmin
    have hsr := (isMinOn_sSup_aucMinMaxObj_iff hm hae hp0 hp1 hw₀ (s₀, r₀)).mp
      (isMinOn_iff.mpr fun sr _ ↦ hmin' (w₀, sr.1, sr.2) hw₀)
    have hs₀ : s₀ = posScoreMean P feat lbl h w₀ := congrArg Prod.fst hsr
    have hr₀ : r₀ = negScoreMean P feat lbl h w₀ := congrArg Prod.snd hsr
    refine ⟨isMinOn_iff.mpr fun w hw ↦ ?_, hs₀, hr₀⟩
    have hle := hmin' (w, posScoreMean P feat lbl h w, negScoreMean P feat lbl h w) hw
    dsimp only at hle
    rw [sSup_aucMinMaxObj_eq_aucSurrogateLoss hm hae hp0 hp1 hw₀ s₀ r₀,
      sSup_aucMinMaxObj_eq_aucSurrogateLoss hm hae hp0 hp1 hw
        (posScoreMean P feat lbl h w) (negScoreMean P feat lbl h w), hs₀, hr₀] at hle
    simp_rw [sub_self, zero_pow two_ne_zero, zero_add] at hle
    nlinarith
  · rintro ⟨hwmin, hs₀, hr₀⟩
    refine isMinOn_iff.mpr fun x hx ↦ ?_
    dsimp only
    rw [sSup_aucMinMaxObj_eq_aucSurrogateLoss hm hae hp0 hp1 hw₀ s₀ r₀,
      sSup_aucMinMaxObj_eq_aucSurrogateLoss hm hae hp0 hp1 hx x.2.1 x.2.2, hs₀, hr₀]
    simp_rw [sub_self, zero_pow two_ne_zero, zero_add]
    have hle_auc : aucSurrogateLoss P feat lbl h w₀ ≤ aucSurrogateLoss P feat lbl h x.1 := hwmin hx
    nlinarith [hle_auc, sq_nonneg (x.2.1 - posScoreMean P feat lbl h x.1),
      sq_nonneg (x.2.2 - negScoreMean P feat lbl h x.1)]

/-- Unconstrained specialization of `isMinOn_aucMinMax_iff_isMinOn_aucSurrogateLoss` when every
parameter `w : W` yields a square-integrable score `h w (feat ·) ∈ L²(P)`. -/
theorem isMinOn_univ_aucMinMax_iff_isMinOn_univ_aucSurrogateLoss
    {P : Measure Ω} [IsProbabilityMeasure P]
    {feat : Ω → A} {lbl : Ω → ℝ} (hm : Measurable lbl)
    (hae : ∀ᵐ ω ∂P, lbl ω = 1 ∨ lbl ω = -1)
    (hp0 : 0 < P.real {ω | lbl ω = 1}) (hp1 : P.real {ω | lbl ω = 1} < 1)
    {h : W → A → ℝ} (hall : ∀ w : W, MemLp (fun ω ↦ h w (feat ω)) 2 P)
    (w₀ : W) (s₀ r₀ : ℝ) :
    IsMinOn
        (fun x : W × ℝ × ℝ ↦
          sSup (Set.range fun y ↦ aucMinMaxObj P feat lbl h x.1 x.2.1 x.2.2 y))
        Set.univ (w₀, s₀, r₀) ↔
      IsMinOn (aucSurrogateLoss P feat lbl h) Set.univ w₀ ∧
        s₀ = posScoreMean P feat lbl h w₀ ∧
        r₀ = negScoreMean P feat lbl h w₀ := by
  have hS_W : {w : W | MemLp (fun ω ↦ h w (feat ω)) 2 P} = Set.univ :=
    Set.eq_univ_iff_forall.mpr hall
  have hS_X : {x : W × ℝ × ℝ | MemLp (fun ω ↦ h x.1 (feat ω)) 2 P} = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun x ↦ hall x.1
  rw [← hS_X, ← hS_W]
  exact isMinOn_aucMinMax_iff_isMinOn_aucSurrogateLoss hm hae hp0 hp1 (hall w₀) s₀ r₀

end MinMaxFormulation

section ConcreteWitness

/-- Uniform probability measure on `Fin 3` for the concrete `EuclideanSpace` witness. -/
noncomputable def aucWitnessProb : Measure (Fin 3) :=
  (1 / 3 : ℝ≥0∞) • (Measure.dirac 0 + Measure.dirac 1 + Measure.dirac 2)

/-- `aucWitnessProb` is a probability measure. -/
instance instIsProbabilityMeasureAucWitnessProb : IsProbabilityMeasure aucWitnessProb := by
  constructor
  rw [aucWitnessProb, smul_apply, add_apply, add_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ (0 : Fin 3)),
    Measure.dirac_apply_of_mem (Set.mem_univ (1 : Fin 3)),
    Measure.dirac_apply_of_mem (Set.mem_univ (2 : Fin 3)),
    smul_eq_mul, one_div, show (1 : ℝ≥0∞) + 1 + 1 = 3 by norm_num,
    ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]

/-- Feature vectors in `EuclideanSpace ℝ (Fin 2)` for the 3-point witness. -/
noncomputable def aucWitnessFeat : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => (EuclideanSpace.equiv (Fin 2) ℝ).symm ![2, 0]
  | 1 => (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 0]
  | 2 => (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 1]

/-- Binary labels `±1` for the 3-point witness (`2 / 3` positive, `1 / 3` negative). -/
def aucWitnessLbl : Fin 3 → ℝ
  | 0 => 1
  | 1 => 1
  | 2 => -1

/-- Linear inner-product scoring model over `EuclideanSpace ℝ (Fin 2)` for the witness. -/
noncomputable def aucWitnessScore (w a : EuclideanSpace ℝ (Fin 2)) : ℝ := ⟪w, a⟫_ℝ

/-- Weight vector `(1, 0)` in `EuclideanSpace ℝ (Fin 2)` for the concrete witness. -/
noncomputable def aucWitnessWeight : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0]

private lemma aucWitness_ae : ∀ᵐ ω ∂aucWitnessProb, aucWitnessLbl ω = 1 ∨ aucWitnessLbl ω = -1 :=
  Filter.Eventually.of_forall fun i ↦ by fin_cases i <;> simp [aucWitnessLbl]

private lemma integral_aucWitnessProb (f : Fin 3 → ℝ) :
    ∫ ω, f ω ∂aucWitnessProb = (f 0 + f 1 + f 2) / 3 := by
  have hint : ∀ i : Fin 3, Integrable f (Measure.dirac i) := fun _ ↦ integrable_dirac eNorm_lt_top
  rw [aucWitnessProb, integral_smul_measure,
    integral_add_measure ((hint 0).add_measure (hint 1)) (hint 2),
    integral_add_measure (hint 0) (hint 1), integral_dirac, integral_dirac, integral_dirac,
    smul_eq_mul, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
  ring

private lemma aucWitness_pos_prior : aucWitnessProb.real {ω | aucWitnessLbl ω = 1} = 2 / 3 := by
  have h : ∫ ω, {ω' : Fin 3 | aucWitnessLbl ω' = 1}.indicator (fun _ ↦ (1 : ℝ)) ω
      ∂aucWitnessProb = aucWitnessProb.real {ω | aucWitnessLbl ω = 1} := by
    rw [integral_indicator (s := {ω' | aucWitnessLbl ω' = 1})
      (measurable_of_finite aucWitnessLbl (measurableSet_singleton 1)),
      setIntegral_const, smul_eq_mul, mul_one]
  rw [← h, integral_aucWitnessProb,
    Set.indicator_of_mem (by simp [aucWitnessLbl] : (0 : Fin 3) ∈ {ω | aucWitnessLbl ω = 1}),
    Set.indicator_of_mem (by simp [aucWitnessLbl] : (1 : Fin 3) ∈ {ω | aucWitnessLbl ω = 1}),
    Set.indicator_of_notMem
      (by simp [aucWitnessLbl]; norm_num : (2 : Fin 3) ∉ {ω | aucWitnessLbl ω = 1})]
  norm_num

private lemma aucWitness_neg_prior : aucWitnessProb.real {ω | aucWitnessLbl ω = -1} = 1 / 3 :=
  (measureReal_neg_eq_one_sub (measurable_of_finite aucWitnessLbl) aucWitness_ae).trans
    (by rw [aucWitness_pos_prior]; norm_num)

private lemma aucWitness_hp0 : 0 < aucWitnessProb.real {ω | aucWitnessLbl ω = 1} := by
  rw [aucWitness_pos_prior]; norm_num

private lemma aucWitness_hp1 : aucWitnessProb.real {ω | aucWitnessLbl ω = 1} < 1 := by
  rw [aucWitness_pos_prior]; norm_num

private lemma integral_posCondMeasure_aucWitness (g : Fin 3 → ℝ) :
    ∫ ω, g ω ∂posCondMeasure aucWitnessProb aucWitnessLbl = (g 0 + g 1) / 2 := by
  have hmul := setIntegral_eq_measureReal_mul_integral_cond (posEvent_ne_zero aucWitness_hp0) g
  rw [← posCondMeasure_def, aucWitness_pos_prior,
    ← integral_indicator (s := {ω | aucWitnessLbl ω = 1})
      (measurable_of_finite aucWitnessLbl (measurableSet_singleton 1)),
    integral_aucWitnessProb,
    Set.indicator_of_mem (by simp [aucWitnessLbl] : (0 : Fin 3) ∈ {ω | aucWitnessLbl ω = 1}),
    Set.indicator_of_mem (by simp [aucWitnessLbl] : (1 : Fin 3) ∈ {ω | aucWitnessLbl ω = 1}),
    Set.indicator_of_notMem
      (by simp [aucWitnessLbl]; norm_num : (2 : Fin 3) ∉ {ω | aucWitnessLbl ω = 1})] at hmul
  linarith

private lemma integral_negCondMeasure_aucWitness (g : Fin 3 → ℝ) :
    ∫ ω, g ω ∂negCondMeasure aucWitnessProb aucWitnessLbl = g 2 := by
  have hmul := setIntegral_eq_measureReal_mul_integral_cond
    (negEvent_ne_zero aucWitness_ae aucWitness_hp1) g
  rw [← negCondMeasure_def, aucWitness_neg_prior,
    ← integral_indicator (s := {ω | aucWitnessLbl ω = -1})
      (measurable_of_finite aucWitnessLbl (measurableSet_singleton (-1))),
    integral_aucWitnessProb,
    Set.indicator_of_notMem
      (by simp [aucWitnessLbl]; norm_num : (0 : Fin 3) ∉ {ω | aucWitnessLbl ω = -1}),
    Set.indicator_of_notMem
      (by simp [aucWitnessLbl]; norm_num : (1 : Fin 3) ∉ {ω | aucWitnessLbl ω = -1}),
    Set.indicator_of_mem (by simp [aucWitnessLbl] : (2 : Fin 3) ∈ {ω | aucWitnessLbl ω = -1})]
    at hmul
  linarith

private lemma aucWitnessScore_vals :
    aucWitnessScore aucWitnessWeight (aucWitnessFeat 0) = 2 ∧
      aucWitnessScore aucWitnessWeight (aucWitnessFeat 1) = 0 ∧
      aucWitnessScore aucWitnessWeight (aucWitnessFeat 2) = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [aucWitnessScore, aucWitnessFeat, aucWitnessWeight,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]

/-- Positive conditional mean score on the 3-sample `EuclideanSpace ℝ (Fin 2)` witness is `1`. -/
theorem aucWitness_posScoreMean :
    posScoreMean aucWitnessProb aucWitnessFeat aucWitnessLbl aucWitnessScore
      aucWitnessWeight = 1 := by
  rw [posScoreMean_def, integral_posCondMeasure_aucWitness]
  rcases aucWitnessScore_vals with ⟨h0, h1, _⟩; linarith

/-- Negative conditional mean score on the 3-sample `EuclideanSpace ℝ (Fin 2)` witness is `0`. -/
theorem aucWitness_negScoreMean :
    negScoreMean aucWitnessProb aucWitnessFeat aucWitnessLbl aucWitnessScore
      aucWitnessWeight = 0 := by
  rw [negScoreMean_def, integral_negCondMeasure_aucWitness]
  exact aucWitnessScore_vals.2.2

/-- Non-degenerate 3-sample `EuclideanSpace ℝ (Fin 2)` witness satisfying every standing and
integrability hypothesis of `aucMinMaxObj_eq`, with `p = 2 / 3`, `μ₊ = 1`, `μ₋ = 0`, and
positive conditional variance `1`. -/
theorem euclideanWitness_aucMinMaxObj_eq (s r y : ℝ) :
    aucMinMaxObj aucWitnessProb aucWitnessFeat aucWitnessLbl aucWitnessScore
        aucWitnessWeight s r y =
      (2 / 9 : ℝ) * ((s - 1) ^ 2 + r ^ 2 - (y + 1) ^ 2) := by
  have hw : MemLp (fun ω ↦ aucWitnessScore aucWitnessWeight (aucWitnessFeat ω))
      2 aucWitnessProb := by
    refine MemLp.of_bound (Measurable.aestronglyMeasurable (measurable_of_finite _)) 2 ?_
    refine Filter.Eventually.of_forall fun i ↦ ?_
    fin_cases i <;> simp [aucWitnessScore, aucWitnessFeat, aucWitnessWeight,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  have hvar_pos : ∫ ω, (aucWitnessScore aucWitnessWeight (aucWitnessFeat ω) - 1) ^ 2
      ∂posCondMeasure aucWitnessProb aucWitnessLbl = 1 := by
    rw [integral_posCondMeasure_aucWitness]
    rcases aucWitnessScore_vals with ⟨h0, h1, _⟩; rw [h0, h1]; norm_num
  have hvar_neg : ∫ ω, (aucWitnessScore aucWitnessWeight (aucWitnessFeat ω) - 0) ^ 2
      ∂negCondMeasure aucWitnessProb aucWitnessLbl = 0 := by
    rw [integral_negCondMeasure_aucWitness, aucWitnessScore_vals.2.2]; norm_num
  rw [aucMinMaxObj_eq (measurable_of_finite aucWitnessLbl) aucWitness_ae
      aucWitness_hp0 aucWitness_hp1 hw s r y,
    aucWitness_pos_prior, aucWitness_posScoreMean, aucWitness_negScoreMean, hvar_pos, hvar_neg]
  ring

end ConcreteWitness

end Papers.arxiv_2104_14840
