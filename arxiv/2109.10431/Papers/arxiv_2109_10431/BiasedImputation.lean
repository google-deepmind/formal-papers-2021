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

public import Papers.arxiv_2109_10431.Framework
public import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Biased Imputation Decomposition under Group-wise MCAR

This module formalizes Section 3.1 (`` and `Remark 1`) together with the
Appendix A.2 proof from Jeong, Wang, and Calmon (`arXiv:2109.10431v2`), all verified under
standard Lean axioms:

- Missing-conditioned group proportions `pMs`, group-conditional means `groupMean`,
  group-conditional variances `groupVar`, optimal constant imputation value `optImpConst`,
  population-optimal constant mean imputation `optMeanImp`, and decoupled group-wise mean
  imputation `groupwiseMeanImp`.
- Missing-conditioned squared-error decomposition across groups under group-wise MCAR, together
  with the per-group bias-variance decomposition.
- Optimality and uniqueness of `optMeanImp` (`optMeanImp_isValid`, `optMeanImp_le_all_valid`,
  `optMeanImp_unique_on_none`, `eq_optMeanImp_iff_of_isValid`) minimizing
  $\mathbb{E}[(f_{\mathrm{imp}}(\tilde{X}) - X)^2 \mid M = 1]$.
- Exact per-group risk and discrimination risk decomposition (`thm1_dec_disc_imp`), Remark 1
  fairness corollaries (`impDiscRisk_optMeanImp_eq_zero_of_balanced_equal_var`,
  `impDiscRisk_groupwiseMeanImp_eq_abs_var_sub`), and a concrete non-degenerate probability-space
  witness (`exists_nondegenerate_thm1_witness`).

## Main declarations

- `Papers.arxiv_2109_10431.pMs`, `Papers.arxiv_2109_10431.groupMean`,
  `Papers.arxiv_2109_10431.groupVar`, `Papers.arxiv_2109_10431.optImpConst`,
  `Papers.arxiv_2109_10431.optMeanImp`, `Papers.arxiv_2109_10431.groupwiseMeanImp`.
- `Papers.arxiv_2109_10431.integral_sq_sub_cond_group_eq`,
  `Papers.arxiv_2109_10431.integral_sq_sub_cond_missing_eq`: Appendix A.2 MSE decompositions.
- `Papers.arxiv_2109_10431.optMeanImp_isValid`,
  `Papers.arxiv_2109_10431.optMeanImp_le_all_valid`,
  `Papers.arxiv_2109_10431.optMeanImp_unique_on_none`,
  `Papers.arxiv_2109_10431.eq_optMeanImp_iff_of_isValid`: optimality and uniqueness of optimal
  constant imputation.
- `Papers.arxiv_2109_10431.thm1_dec_disc_imp`: Theorem 1 (``).
- `Papers.arxiv_2109_10431.impDiscRisk_optMeanImp_eq_zero_of_balanced_equal_var`,
  `Papers.arxiv_2109_10431.impDiscRisk_groupwiseMeanImp_eq_abs_var_sub`: Remark 1 corollaries.
- `Papers.arxiv_2109_10431.exists_nondegenerate_thm1_witness`: non-vacuous intended-domain
  witness with distinct missing proportions, distinct group means, distinct group variances, and
  strictly positive imputation discrimination risk.

## Source correspondence

Corresponds to `main.tex` (lines 441–486) and
`Proofs.tex` (lines 48–87) of `arXiv:2109.10431v2`:

- Section 3.1 (``): `pMs`, `groupMean`, `groupVar`, `optImpConst`,
  `optMeanImp`, `groupImpRisk_optMeanImp_eq`, `impDiscRisk_optMeanImp_eq`, `thm1_dec_disc_imp`.
- Section 3.1 (`Remark 1`): `groupwiseMeanImp`,
  `impDiscRisk_optMeanImp_eq_zero_of_balanced_equal_var`,
  `impDiscRisk_groupwiseMeanImp_eq_abs_var_sub`.
- Appendix A.2 (`Proofs.tex`, lines 48–87): `integral_sq_sub_cond_group_eq`,
  `integral_sq_sub_cond_missing_eq`, `optMeanImp_isValid`, `optMeanImp_le_all_valid`,
  `optMeanImp_unique_on_none`, `eq_optMeanImp_iff_of_isValid`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2109_10431

open MeasureTheory ProbabilityTheory
open scoped ENNReal

private lemma fin2_preimage_union_univ {Ω : Type*} (S : Ω → Fin 2) :
    S ⁻¹' {0} ∪ S ⁻¹' {1} = Set.univ := by
  ext ω
  simp only [Set.mem_union, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ, iff_true]
  generalize S ω = s
  fin_cases s <;> simp

private lemma fin2_preimage_disjoint {Ω : Type*} (S : Ω → Fin 2) :
    Disjoint (S ⁻¹' {0}) (S ⁻¹' {1}) := by
  rw [Set.disjoint_iff_inter_eq_empty]
  ext ω
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false,
    iff_false, not_and]
  intro h0 h1
  exact absurd (h0.symm.trans h1) (by decide)

section ImputationQuantities

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Conditional group probability among missing entries,
$p_s^{\mathrm{ms}} = \Pr(S = s \mid M = 1)$ for $s \in \{0, 1\}$. -/
noncomputable def pMs (μ : Measure Ω) (S M : Ω → Fin 2) (s : Fin 2) : ℝ :=
  (μ[|M ⁻¹' {1}]).real (S ⁻¹' {s})

lemma pMs_def (μ : Measure Ω) (S M : Ω → Fin 2) (s : Fin 2) :
    pMs μ S M s = (μ[|M ⁻¹' {1}]).real (S ⁻¹' {s}) := by
  rfl

/-- Missing-conditioned group proportion $p_s^{\mathrm{ms}}$ is always nonnegative. -/
theorem pMs_nonneg (μ : Measure Ω) (S M : Ω → Fin 2) (s : Fin 2) :
    0 ≤ pMs μ S M s :=
  measureReal_nonneg

/-- When missingness occurs with positive probability under a finite measure, the two
missing-conditioned group proportions sum to `1`. -/
theorem pMs_add_eq_one {μ : Measure Ω} [IsFiniteMeasure μ] {S M : Ω → Fin 2}
    (hS_meas : Measurable S) (hM1 : μ (M ⁻¹' {1}) ≠ 0) :
    pMs μ S M 0 + pMs μ S M 1 = 1 := by
  have hprob : IsProbabilityMeasure (μ[|M ⁻¹' {1}]) := cond_isProbabilityMeasure hM1
  rw [pMs_def, pMs_def, ← measureReal_union (fin2_preimage_disjoint S) (hS_meas (.singleton 1)),
    fin2_preimage_union_univ]
  simp [Measure.real]

/-- Complement identity $p_{1 - s}^{\mathrm{ms}} = 1 - p_s^{\mathrm{ms}}$ for binary groups when
$\mu(M^{-1}\{1\}) \neq 0$. -/
theorem pMs_one_sub {μ : Measure Ω} [IsFiniteMeasure μ] {S M : Ω → Fin 2}
    (hS_meas : Measurable S) (hM1 : μ (M ⁻¹' {1}) ≠ 0) (s : Fin 2) :
    pMs μ S M (1 - s) = 1 - pMs μ S M s := by
  have hsum := pMs_add_eq_one hS_meas hM1
  fin_cases s
  · change pMs μ S M 1 = 1 - pMs μ S M 0
    linarith
  · change pMs μ S M 0 = 1 - pMs μ S M 1
    linarith

/-- Group-conditional mean $m_s = \mathbb{E}[X \mid S = s]$ for $s \in \{0, 1\}$. -/
noncomputable def groupMean (μ : Measure Ω) (X : Ω → ℝ) (S : Ω → Fin 2) (s : Fin 2) : ℝ :=
  ∫ ω, X ω ∂(μ[|S ⁻¹' {s}])

lemma groupMean_def (μ : Measure Ω) (X : Ω → ℝ) (S : Ω → Fin 2) (s : Fin 2) :
    groupMean μ X S s = ∫ ω, X ω ∂(μ[|S ⁻¹' {s}]) := by
  rfl

/-- Group-conditional variance $\mathrm{Var}(X \mid S = s)$ for $s \in \{0, 1\}$. -/
noncomputable def groupVar (μ : Measure Ω) (X : Ω → ℝ) (S : Ω → Fin 2) (s : Fin 2) : ℝ :=
  ProbabilityTheory.variance X (μ[|S ⁻¹' {s}])

lemma groupVar_def (μ : Measure Ω) (X : Ω → ℝ) (S : Ω → Fin 2) (s : Fin 2) :
    groupVar μ X S s = ProbabilityTheory.variance X (μ[|S ⁻¹' {s}]) := by
  rfl

/-- Group-conditional variance is always nonnegative. -/
theorem groupVar_nonneg (μ : Measure Ω) (X : Ω → ℝ) (S : Ω → Fin 2) (s : Fin 2) :
    0 ≤ groupVar μ X S s :=
  variance_nonneg X _

/-- Optimal constant imputation value
$\alpha^* = p_0^{\mathrm{ms}} m_0 + p_1^{\mathrm{ms}} m_1$ under empty observed features. -/
noncomputable def optImpConst (μ : Measure Ω) (X : Ω → ℝ) (S M : Ω → Fin 2) : ℝ :=
  pMs μ S M 0 * groupMean μ X S 0 + pMs μ S M 1 * groupMean μ X S 1

lemma optImpConst_def (μ : Measure Ω) (X : Ω → ℝ) (S M : Ω → Fin 2) :
    optImpConst μ X S M =
      pMs μ S M 0 * groupMean μ X S 0 + pMs μ S M 1 * groupMean μ X S 1 := by
  rfl

/-- Population-optimal constant mean imputation map $f_{\mathrm{imp}}^*$ when observed features
are trivial (`Unit`): observed values are preserved and missing values (`none`) are replaced by
`optImpConst μ X S M`. -/
noncomputable def optMeanImp (μ : Measure Ω) (X : Ω → ℝ) (S M : Ω → Fin 2) :
    Unit × Option ℝ → Unit × ℝ :=
  fun x ↦ (x.1, x.2.getD (optImpConst μ X S M))

lemma optMeanImp_def (μ : Measure Ω) (X : Ω → ℝ) (S M : Ω → Fin 2) :
    optMeanImp μ X S M = fun x ↦ (x.1, x.2.getD (optImpConst μ X S M)) := by
  rfl

@[simp]
lemma optMeanImp_apply (μ : Measure Ω) (X : Ω → ℝ) (S M : Ω → Fin 2) (x : Unit × Option ℝ) :
    optMeanImp μ X S M x = (x.1, x.2.getD (optImpConst μ X S M)) := by
  rfl

/-- The optimal constant mean imputation map `optMeanImp` is a valid imputation. -/
theorem optMeanImp_isValid (μ : Measure Ω) (X : Ω → ℝ) (S M : Ω → Fin 2) :
    IsValidImputation (optMeanImp μ X S M) := by
  exact ⟨fun _ _ ↦ rfl, fun _ ↦ rfl⟩

/-- Group-wise mean imputation map when the binary group attribute $S$ is available as an observed
feature: observed values are preserved and missing entries in group $s$ are imputed by $m_s$. -/
noncomputable def groupwiseMeanImp (μ : Measure Ω) (X : Ω → ℝ) (S : Ω → Fin 2) :
    Fin 2 × Option ℝ → Fin 2 × ℝ :=
  fun x ↦ (x.1, x.2.getD (groupMean μ X S x.1))

lemma groupwiseMeanImp_def (μ : Measure Ω) (X : Ω → ℝ) (S : Ω → Fin 2) :
    groupwiseMeanImp μ X S = fun x ↦ (x.1, x.2.getD (groupMean μ X S x.1)) := by
  rfl

@[simp]
lemma groupwiseMeanImp_apply (μ : Measure Ω) (X : Ω → ℝ) (S : Ω → Fin 2)
    (x : Fin 2 × Option ℝ) :
    groupwiseMeanImp μ X S x = (x.1, x.2.getD (groupMean μ X S x.1)) := by
  rfl

/-- Group-wise mean imputation `groupwiseMeanImp` is a valid imputation. -/
theorem groupwiseMeanImp_isValid (μ : Measure Ω) (X : Ω → ℝ) (S : Ω → Fin 2) :
    IsValidImputation (groupwiseMeanImp μ X S) := by
  exact ⟨fun _ _ ↦ rfl, fun _ ↦ rfl⟩

end ImputationQuantities

section MissingMSEDecomposition

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma memLp_cond {μ : Measure Ω} {p : ℝ≥0∞} {f : Ω → ℝ}
    (hf : MemLp f p μ) (A : Set Ω) :
    MemLp f p (μ[|A]) := by
  by_cases hA : μ A = 0
  · rw [cond_eq_zero_of_meas_eq_zero hA]
    simp
  · exact (hf.restrict A).smul_measure (ENNReal.inv_ne_top.mpr hA)

private lemma setIntegral_eq_measureReal_mul_cond {ν : Measure Ω} [IsFiniteMeasure ν]
    (f : Ω → ℝ) (B : Set Ω) :
    ∫ ω in B, f ω ∂ν = ν.real B * ∫ ω, f ω ∂(ν[|B]) := by
  by_cases hB : ν B = 0
  · have hreal : ν.real B = 0 := by simp [Measure.real, hB]
    rw [Measure.restrict_eq_zero.mpr hB, integral_zero_measure, hreal, zero_mul]
  · have hreal_ne : ν.real B ≠ 0 :=
      ENNReal.toReal_ne_zero.mpr ⟨hB, measure_ne_top ν B⟩
    rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul,
      ← Measure.real_def]
    exact (mul_inv_cancel_left₀ hreal_ne _).symm

private lemma integral_binary_cond_partition {ν : Measure Ω} [IsFiniteMeasure ν]
    {S : Ω → Fin 2} (hS_meas : Measurable S) {f : Ω → ℝ} (hf : Integrable f ν) :
    ∫ ω, f ω ∂ν =
      ν.real (S ⁻¹' {0}) * ∫ ω, f ω ∂(ν[|S ⁻¹' {0}]) +
        ν.real (S ⁻¹' {1}) * ∫ ω, f ω ∂(ν[|S ⁻¹' {1}]) := by
  rw [← setIntegral_univ, ← fin2_preimage_union_univ S,
    setIntegral_union (fin2_preimage_disjoint S) (hS_meas (.singleton 1))
      hf.integrableOn hf.integrableOn,
    setIntegral_eq_measureReal_mul_cond f (S ⁻¹' {0}),
    setIntegral_eq_measureReal_mul_cond f (S ⁻¹' {1})]

private lemma integral_cond_missing_eq_of_indepFun {ν : Measure Ω} [IsProbabilityMeasure ν]
    {X : Ω → ℝ} {M : Ω → Fin 2} (hX : AEMeasurable X ν) (hM : Measurable M)
    (hIndep : IndepFun X M ν) (hM1 : ν (M ⁻¹' {1}) ≠ 0) {g : ℝ → ℝ} (hg : Measurable g) :
    ∫ ω, g (X ω) ∂(ν[|M ⁻¹' {1}]) = ∫ ω, g (X ω) ∂ν := by
  have hM1_set : MeasurableSet (M ⁻¹' {1}) := hM (.singleton 1)
  have hreal_ne : ν.real (M ⁻¹' {1}) ≠ 0 :=
    ENNReal.toReal_ne_zero.mpr ⟨hM1, measure_ne_top ν _⟩
  let φ : Fin 2 → ℝ := Set.indicator {1} 1
  have hφ_meas : Measurable φ := measurable_of_finite φ
  have hind_eq :
      (M ⁻¹' {1}).indicator (fun ω ↦ g (X ω)) = fun ω ↦ g (X ω) * φ (M ω) := by
    ext ω
    by_cases hω : M ω = 1 <;> simp [φ, hω]
  have hset : ∫ ω in M ⁻¹' {1}, g (X ω) ∂ν = (∫ ω, g (X ω) ∂ν) * ν.real (M ⁻¹' {1}) := by
    rw [← integral_indicator hM1_set, hind_eq,
      hIndep.integral_fun_comp_mul_comp hX hM.aemeasurable
        hg.aestronglyMeasurable hφ_meas.aestronglyMeasurable]
    congr 1
    have hφ_ind : (fun ω ↦ φ (M ω)) = (M ⁻¹' {1}).indicator (1 : Ω → ℝ) := rfl
    rw [hφ_ind, integral_indicator_one hM1_set]
  rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul,
    ← Measure.real_def, hset, mul_comm (∫ ω, g (X ω) ∂ν), inv_mul_cancel_left₀ hreal_ne]

private lemma integral_cond_inter_eq_cond_group {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : Ω → ℝ} {S M : Ω → Fin 2} (hX_memLp : MemLp X 2 μ) (hS_meas : Measurable S)
    (hM_meas : Measurable M) (hmcar : IsGroupMCAR X S M μ) {s : Fin 2}
    (hMS_s : μ (M ⁻¹' {1} ∩ S ⁻¹' {s}) ≠ 0) {g : ℝ → ℝ} (hg : Measurable g) :
    ∫ ω, g (X ω) ∂(μ[|M ⁻¹' {1} ∩ S ⁻¹' {s}]) = ∫ ω, g (X ω) ∂(μ[|S ⁻¹' {s}]) := by
  have hS_set : MeasurableSet (S ⁻¹' {s}) := hS_meas (.singleton s)
  have hM_set : MeasurableSet (M ⁻¹' {1}) := hM_meas (.singleton 1)
  have hS_ne : μ (S ⁻¹' {s}) ≠ 0 := by
    intro h0
    exact hMS_s (measure_mono_null Set.inter_subset_right h0)
  let ν := μ[|S ⁻¹' {s}]
  have hν_prob : IsProbabilityMeasure ν := cond_isProbabilityMeasure hS_ne
  have hν_M1 : ν (M ⁻¹' {1}) ≠ 0 := by
    intro h0
    have hmul := cond_mul_eq_inter hS_set (M ⁻¹' {1}) μ
    rw [Set.inter_comm, h0, zero_mul] at hmul
    exact hMS_s hmul.symm
  have hcond_eq : μ[|M ⁻¹' {1} ∩ S ⁻¹' {s}] = ν[|M ⁻¹' {1}] := by
    rw [Set.inter_comm, ← cond_cond_eq_cond_inter hS_set hM_set μ]
  rw [hcond_eq]
  exact integral_cond_missing_eq_of_indepFun (memLp_cond hX_memLp (S ⁻¹' {s})).aemeasurable
    hM_meas (hmcar s hS_ne) hν_M1 hg

/-- Bias-variance decomposition of the group-conditional squared error: for any constant
$\alpha \in \mathbb{R}$ and group $s$ of nonzero probability,
$\mathbb{E}[(\alpha - X)^2 \mid S = s] = (\alpha - m_s)^2 + \mathrm{Var}(X \mid S = s)$. -/
theorem integral_sq_sub_cond_group_eq {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : Ω → ℝ} {S : Ω → Fin 2} (hX_memLp : MemLp X 2 μ) {s : Fin 2}
    (hS_ne : μ (S ⁻¹' {s}) ≠ 0) (α : ℝ) :
    ∫ ω, (α - X ω) ^ 2 ∂(μ[|S ⁻¹' {s}]) =
      (α - groupMean μ X S s) ^ 2 + groupVar μ X S s := by
  let ν := μ[|S ⁻¹' {s}]
  have hν_prob : IsProbabilityMeasure ν := cond_isProbabilityMeasure hS_ne
  have hX_ν : MemLp X 2 ν := memLp_cond hX_memLp (S ⁻¹' {s})
  have hX_int : Integrable X ν := hX_ν.integrable one_le_two
  have hX2_int : Integrable (fun ω ↦ X ω ^ 2) ν := hX_ν.integrable_sq
  have hlin_int : Integrable (fun ω ↦ α ^ 2 - 2 * α * X ω) ν :=
    (integrable_const (α ^ 2)).sub (hX_int.const_mul (2 * α))
  have hexp : (fun ω ↦ (α - X ω) ^ 2) = fun ω ↦ (α ^ 2 - 2 * α * X ω) + X ω ^ 2 := by
    ext ω
    ring
  have hvar : groupVar μ X S s = (∫ ω, X ω ^ 2 ∂ν) - (∫ ω, X ω ∂ν) ^ 2 := by
    simpa [groupVar_def, ν, Pi.pow_apply] using variance_eq_sub hX_ν
  change ∫ ω, (α - X ω) ^ 2 ∂ν = (α - groupMean μ X S s) ^ 2 + groupVar μ X S s
  rw [hexp, integral_add (f := fun ω ↦ α ^ 2 - 2 * α * X ω) (g := fun ω ↦ X ω ^ 2)
      hlin_int hX2_int,
    integral_sub (f := fun _ ↦ α ^ 2) (g := fun ω ↦ 2 * α * X ω)
      (integrable_const (α ^ 2)) (hX_int.const_mul (2 * α)),
    integral_const, integral_const_mul, probReal_univ, one_smul, groupMean_def, hvar]
  ring

/-- Missing-conditioned MSE decomposition across binary groups under group-wise MCAR: for any
constant $\alpha \in \mathbb{R}$,
$\mathbb{E}[(\alpha - X)^2 \mid M = 1] = \sum_{s \in \{0, 1\}} p_s^{\mathrm{ms}}
\mathbb{E}[(\alpha - X)^2 \mid S = s]$. -/
theorem integral_sq_sub_cond_missing_eq {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} {S M : Ω → Fin 2} (hX_memLp : MemLp X 2 μ)
    (hS_meas : Measurable S) (hM_meas : Measurable M)
    (hM1 : μ (M ⁻¹' {1}) ≠ 0) (hmcar : IsGroupMCAR X S M μ) (α : ℝ) :
    ∫ ω, (α - X ω) ^ 2 ∂(μ[|M ⁻¹' {1}]) =
      pMs μ S M 0 * ∫ ω, (α - X ω) ^ 2 ∂(μ[|S ⁻¹' {0}]) +
        pMs μ S M 1 * ∫ ω, (α - X ω) ^ 2 ∂(μ[|S ⁻¹' {1}]) := by
  let ν := μ[|M ⁻¹' {1}]
  have hν_prob : IsProbabilityMeasure ν := cond_isProbabilityMeasure hM1
  have hf_int : Integrable (fun ω ↦ (α - X ω) ^ 2) ν :=
    ((memLp_const α).sub (memLp_cond hX_memLp (M ⁻¹' {1}))).integrable_sq
  rw [integral_binary_cond_partition hS_meas hf_int]
  have hterm : ∀ s : Fin 2,
      ν.real (S ⁻¹' {s}) * ∫ ω, (α - X ω) ^ 2 ∂(ν[|S ⁻¹' {s}]) =
        pMs μ S M s * ∫ ω, (α - X ω) ^ 2 ∂(μ[|S ⁻¹' {s}]) := by
    intro s
    by_cases hMS_s : μ (M ⁻¹' {1} ∩ S ⁻¹' {s}) = 0
    · have hp0 : pMs μ S M s = 0 := by
        rw [pMs_def, Measure.real, cond_apply (hM_meas (.singleton 1)), hMS_s, mul_zero,
          ENNReal.toReal_zero]
      have hνs : ν.real (S ⁻¹' {s}) = pMs μ S M s := by rw [pMs_def]
      rw [hνs, hp0, zero_mul, zero_mul]
    · have hcond_inter : ν[|S ⁻¹' {s}] = μ[|M ⁻¹' {1} ∩ S ⁻¹' {s}] :=
        cond_cond_eq_cond_inter (hM_meas (.singleton 1)) (hS_meas (.singleton s)) μ
      have hg_meas : Measurable (fun x : ℝ ↦ (α - x) ^ 2) :=
        ((continuous_const.sub continuous_id).pow 2).measurable
      rw [hcond_inter,
        integral_cond_inter_eq_cond_group hX_memLp hS_meas hM_meas hmcar hMS_s hg_meas,
        pMs_def]
  rw [hterm 0, hterm 1]

/-- Exact quadratic excess-risk identity for constant imputation: for every $\alpha \in \mathbb{R}$,
$\mathbb{E}[(\alpha - X)^2 \mid M = 1] = (\alpha - \alpha^*)^2 +
\mathbb{E}[(\alpha^* - X)^2 \mid M = 1]$. -/
theorem integral_sq_sub_cond_missing_eq_add_sq {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} {S M : Ω → Fin 2} (hX_memLp : MemLp X 2 μ)
    (hS_meas : Measurable S) (hM_meas : Measurable M)
    (hM1 : μ (M ⁻¹' {1}) ≠ 0) (hmcar : IsGroupMCAR X S M μ) (α : ℝ) :
    ∫ ω, (α - X ω) ^ 2 ∂(μ[|M ⁻¹' {1}]) =
      (α - optImpConst μ X S M) ^ 2 +
        ∫ ω, (optImpConst μ X S M - X ω) ^ 2 ∂(μ[|M ⁻¹' {1}]) := by
  have hp : pMs μ S M 0 + pMs μ S M 1 = 1 := pMs_add_eq_one hS_meas hM1
  have hp1 : pMs μ S M 1 = 1 - pMs μ S M 0 := by linarith
  have hterm : ∀ (β : ℝ) (s : Fin 2),
      pMs μ S M s * ∫ ω, (β - X ω) ^ 2 ∂(μ[|S ⁻¹' {s}]) =
        pMs μ S M s * ((β - groupMean μ X S s) ^ 2 + groupVar μ X S s) := by
    intro β s
    by_cases hS_ne : μ (S ⁻¹' {s}) = 0
    · have hMS_s : μ (M ⁻¹' {1} ∩ S ⁻¹' {s}) = 0 :=
        measure_mono_null Set.inter_subset_right hS_ne
      have hp0 : pMs μ S M s = 0 := by
        rw [pMs_def, Measure.real, cond_apply (hM_meas (.singleton 1)), hMS_s, mul_zero,
          ENNReal.toReal_zero]
      rw [hp0, zero_mul, zero_mul]
    · rw [integral_sq_sub_cond_group_eq hX_memLp hS_ne β]
  rw [integral_sq_sub_cond_missing_eq hX_memLp hS_meas hM_meas hM1 hmcar α,
    integral_sq_sub_cond_missing_eq hX_memLp hS_meas hM_meas hM1 hmcar (optImpConst μ X S M),
    hterm α 0, hterm α 1, hterm (optImpConst μ X S M) 0, hterm (optImpConst μ X S M) 1]
  simp only [optImpConst_def, hp1]
  ring

private lemma integral_f_imp_cond_missing_eq {μ : Measure Ω}
    {X_obs : Ω → Unit} {X : Ω → ℝ} {M : Ω → Fin 2} (hM_meas : Measurable M)
    (f_imp : Unit × Option ℝ → Unit × ℝ) :
    ∫ ω, ((f_imp (observeFeature X_obs X M ω)).2 - X ω) ^ 2 ∂(μ[|M ⁻¹' {1}]) =
      ∫ ω, ((f_imp ((), none)).2 - X ω) ^ 2 ∂(μ[|M ⁻¹' {1}]) := by
  refine integral_congr_ae ?_
  filter_upwards [ae_cond_mem (hM_meas (.singleton 1))] with ω hω
  have hM1 : M ω = 1 := hω
  have hu : X_obs ω = () := Subsingleton.elim _ _
  rw [observeFeature_of_one hM1, hu]

/-- Optimality of `optMeanImp`: for any imputation map `f_imp`, `optMeanImp` achieves less than or
equal missing-conditioned squared error $\mathbb{E}[(f_{\mathrm{imp}}(\tilde{X})_2 - X)^2 \mid
M = 1]$. -/
theorem optMeanImp_le_all_valid {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X_obs : Ω → Unit} {X : Ω → ℝ} {S M : Ω → Fin 2} (hX_memLp : MemLp X 2 μ)
    (hS_meas : Measurable S) (hM_meas : Measurable M)
    (hM1 : μ (M ⁻¹' {1}) ≠ 0) (hmcar : IsGroupMCAR X S M μ)
    (f_imp : Unit × Option ℝ → Unit × ℝ) :
    ∫ ω, ((optMeanImp μ X S M (observeFeature X_obs X M ω)).2 - X ω) ^ 2 ∂(μ[|M ⁻¹' {1}]) ≤
      ∫ ω, ((f_imp (observeFeature X_obs X M ω)).2 - X ω) ^ 2 ∂(μ[|M ⁻¹' {1}]) := by
  rw [integral_f_imp_cond_missing_eq hM_meas (optMeanImp μ X S M),
    integral_f_imp_cond_missing_eq hM_meas f_imp, optMeanImp_apply]
  simp only [Option.getD_none]
  rw [integral_sq_sub_cond_missing_eq_add_sq hX_memLp hS_meas hM_meas hM1 hmcar
    (f_imp ((), none)).2]
  linarith [sq_nonneg ((f_imp ((), none)).2 - optImpConst μ X S M)]

/-- Uniqueness of the optimal missing-entry value: an imputation map `f_imp` attains the minimum
missing-conditioned MSE if and only if its imputed value on `((), none)` equals
`optImpConst μ X S M`. -/
theorem optMeanImp_unique_on_none {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X_obs : Ω → Unit} {X : Ω → ℝ} {S M : Ω → Fin 2} (hX_memLp : MemLp X 2 μ)
    (hS_meas : Measurable S) (hM_meas : Measurable M)
    (hM1 : μ (M ⁻¹' {1}) ≠ 0) (hmcar : IsGroupMCAR X S M μ)
    (f_imp : Unit × Option ℝ → Unit × ℝ) :
    ∫ ω, ((f_imp (observeFeature X_obs X M ω)).2 - X ω) ^ 2 ∂(μ[|M ⁻¹' {1}]) =
        ∫ ω, ((optMeanImp μ X S M (observeFeature X_obs X M ω)).2 - X ω) ^ 2
          ∂(μ[|M ⁻¹' {1}]) ↔
      (f_imp ((), none)).2 = optImpConst μ X S M := by
  rw [integral_f_imp_cond_missing_eq hM_meas f_imp,
    integral_f_imp_cond_missing_eq hM_meas (optMeanImp μ X S M), optMeanImp_apply]
  simp only [Option.getD_none]
  rw [integral_sq_sub_cond_missing_eq_add_sq hX_memLp hS_meas hM_meas hM1 hmcar
    (f_imp ((), none)).2]
  constructor
  · intro h
    have hsq : ((f_imp ((), none)).2 - optImpConst μ X S M) ^ 2 = 0 := by linarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · intro h
    rw [h, sub_self]
    ring

/-- Full functional uniqueness over valid imputations: a valid imputation `f_imp` minimizes the
missing-conditioned MSE if and only if `f_imp = optMeanImp μ X S M`. -/
theorem eq_optMeanImp_iff_of_isValid {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X_obs : Ω → Unit} {X : Ω → ℝ} {S M : Ω → Fin 2} (hX_memLp : MemLp X 2 μ)
    (hS_meas : Measurable S) (hM_meas : Measurable M)
    (hM1 : μ (M ⁻¹' {1}) ≠ 0) (hmcar : IsGroupMCAR X S M μ)
    {f_imp : Unit × Option ℝ → Unit × ℝ} (hf : IsValidImputation f_imp) :
    ∫ ω, ((f_imp (observeFeature X_obs X M ω)).2 - X ω) ^ 2 ∂(μ[|M ⁻¹' {1}]) ≤
        ∫ ω, ((optMeanImp μ X S M (observeFeature X_obs X M ω)).2 - X ω) ^ 2
          ∂(μ[|M ⁻¹' {1}]) ↔
      f_imp = optMeanImp μ X S M := by
  constructor
  · intro hle
    have heq := le_antisymm hle (optMeanImp_le_all_valid hX_memLp hS_meas hM_meas hM1 hmcar f_imp)
    have hnone :=
      (optMeanImp_unique_on_none (X_obs := X_obs) hX_memLp hS_meas hM_meas hM1 hmcar f_imp).mp heq
    funext x
    rcases x with ⟨u, optX⟩
    have hu : u = () := Subsingleton.elim _ _
    subst hu
    rcases optX with _ | v
    · exact Prod.ext (hf.2 ()) hnone
    · simpa [optMeanImp_apply] using hf.1 () v
  · rintro rfl
    exact le_rfl

end MissingMSEDecomposition

section Theorem1AndRemarks

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma measure_missing_ne_zero_of_inter {μ : Measure Ω} {S M : Ω → Fin 2}
    (hMS : ∀ s : Fin 2, μ (M ⁻¹' {1} ∩ S ⁻¹' {s}) ≠ 0) :
    μ (M ⁻¹' {1}) ≠ 0 := by
  intro h0
  exact hMS 0 (measure_mono_null Set.inter_subset_left h0)

private lemma measure_group_ne_zero_of_inter {μ : Measure Ω} {S M : Ω → Fin 2}
    (hMS : ∀ s : Fin 2, μ (M ⁻¹' {1} ∩ S ⁻¹' {s}) ≠ 0) (s : Fin 2) :
    μ (S ⁻¹' {s}) ≠ 0 := by
  intro h0
  exact hMS s (measure_mono_null Set.inter_subset_right h0)

/-- Exact group-conditional imputation squared error of `optMeanImp` on group $s \in \{0, 1\}$:
$L_s(f_{\mathrm{imp}}^*) = (m_1 - m_0)^2 (p_{1-s}^{\mathrm{ms}})^2 + \mathrm{Var}(X \mid S = s)$. -/
theorem groupImpRisk_optMeanImp_eq {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X_obs : Ω → Unit} {X : Ω → ℝ} {S M : Ω → Fin 2} (hX_memLp : MemLp X 2 μ)
    (hS_meas : Measurable S) (hM_meas : Measurable M)
    (hMS : ∀ s : Fin 2, μ (M ⁻¹' {1} ∩ S ⁻¹' {s}) ≠ 0)
    (hmcar : IsGroupMCAR X S M μ) (s : Fin 2) :
    groupImpRisk μ X (observeFeature X_obs X M) S M (fun z ↦ (optMeanImp μ X S M z).2) s =
      (groupMean μ X S 1 - groupMean μ X S 0) ^ 2 * (pMs μ S M (1 - s)) ^ 2 +
        groupVar μ X S s := by
  have hM1 : μ (M ⁻¹' {1}) ≠ 0 := measure_missing_ne_zero_of_inter hMS
  have hS_ne : μ (S ⁻¹' {s}) ≠ 0 := measure_group_ne_zero_of_inter hMS s
  have hp : pMs μ S M 0 + pMs μ S M 1 = 1 := pMs_add_eq_one hS_meas hM1
  have hae :
      ∫ ω, ‖(optMeanImp μ X S M (observeFeature X_obs X M ω)).2 - X ω‖ ^ 2
          ∂(μ[|M ⁻¹' {1} ∩ S ⁻¹' {s}]) =
        ∫ ω, (optImpConst μ X S M - X ω) ^ 2 ∂(μ[|M ⁻¹' {1} ∩ S ⁻¹' {s}]) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_cond_mem ((hM_meas (.singleton 1)).inter (hS_meas (.singleton s)))]
      with ω hω
    have hM_one : M ω = 1 := hω.1
    rw [observeFeature_of_one hM_one, optMeanImp_apply, Real.norm_eq_abs, sq_abs]
    rfl
  have hg_meas : Measurable (fun x : ℝ ↦ (optImpConst μ X S M - x) ^ 2) :=
    ((continuous_const.sub continuous_id).pow 2).measurable
  rw [groupImpRisk_def, hae,
    integral_cond_inter_eq_cond_group hX_memLp hS_meas hM_meas hmcar (hMS s) hg_meas,
    integral_sq_sub_cond_group_eq hX_memLp hS_ne (optImpConst μ X S M), optImpConst_def]
  fin_cases s
  · change (pMs μ S M 0 * groupMean μ X S 0 + pMs μ S M 1 * groupMean μ X S 1 -
        groupMean μ X S 0) ^ 2 + groupVar μ X S 0 =
      (groupMean μ X S 1 - groupMean μ X S 0) ^ 2 * (pMs μ S M 1) ^ 2 + groupVar μ X S 0
    have hsub : pMs μ S M 0 = 1 - pMs μ S M 1 := by linarith
    rw [hsub]
    ring
  · change (pMs μ S M 0 * groupMean μ X S 0 + pMs μ S M 1 * groupMean μ X S 1 -
        groupMean μ X S 1) ^ 2 + groupVar μ X S 1 =
      (groupMean μ X S 1 - groupMean μ X S 0) ^ 2 * (pMs μ S M 0) ^ 2 + groupVar μ X S 1
    have hsub : pMs μ S M 1 = 1 - pMs μ S M 0 := by linarith
    rw [hsub]
    ring

/-- Imputation discrimination risk decomposition for `optMeanImp` under group-wise MCAR:
$\mathsf{Disc}(f_{\mathrm{imp}}^*) = |(p_1^{\mathrm{ms}} - p_0^{\mathrm{ms}})(m_1 - m_0)^2 +
(\mathrm{Var}(X \mid S = 0) - \mathrm{Var}(X \mid S = 1))|$. -/
theorem impDiscRisk_optMeanImp_eq {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X_obs : Ω → Unit} {X : Ω → ℝ} {S M : Ω → Fin 2} (hX_memLp : MemLp X 2 μ)
    (hS_meas : Measurable S) (hM_meas : Measurable M)
    (hMS : ∀ s : Fin 2, μ (M ⁻¹' {1} ∩ S ⁻¹' {s}) ≠ 0)
    (hmcar : IsGroupMCAR X S M μ) :
    impDiscRisk μ X (observeFeature X_obs X M) S M (fun z ↦ (optMeanImp μ X S M z).2) =
      |(pMs μ S M 1 - pMs μ S M 0) * (groupMean μ X S 1 - groupMean μ X S 0) ^ 2 +
        (groupVar μ X S 0 - groupVar μ X S 1)| := by
  have hM1 : μ (M ⁻¹' {1}) ≠ 0 := measure_missing_ne_zero_of_inter hMS
  have hp : pMs μ S M 0 + pMs μ S M 1 = 1 := pMs_add_eq_one hS_meas hM1
  rw [impDiscRisk_def,
    groupImpRisk_optMeanImp_eq hX_memLp hS_meas hM_meas hMS hmcar 0,
    groupImpRisk_optMeanImp_eq hX_memLp hS_meas hM_meas hMS hmcar 1]
  change |((groupMean μ X S 1 - groupMean μ X S 0) ^ 2 * (pMs μ S M 1) ^ 2 + groupVar μ X S 0) -
      ((groupMean μ X S 1 - groupMean μ X S 0) ^ 2 * (pMs μ S M 0) ^ 2 + groupVar μ X S 1)| = _
  congr 1
  have hp1 : pMs μ S M 1 = 1 - pMs μ S M 0 := by linarith
  rw [hp1]
  ring

/-- Complete decomposition of the group-conditional risks and discrimination risk of the optimal
constant imputation `optMeanImp` under group-wise MCAR. -/
theorem thm1_dec_disc_imp {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X_obs : Ω → Unit} {X : Ω → ℝ} {S M : Ω → Fin 2} (hX_memLp : MemLp X 2 μ)
    (hS_meas : Measurable S) (hM_meas : Measurable M)
    (hMS : ∀ s : Fin 2, μ (M ⁻¹' {1} ∩ S ⁻¹' {s}) ≠ 0)
    (hmcar : IsGroupMCAR X S M μ) :
    (∀ s : Fin 2,
      groupImpRisk μ X (observeFeature X_obs X M) S M (fun z ↦ (optMeanImp μ X S M z).2) s =
        (groupMean μ X S 1 - groupMean μ X S 0) ^ 2 * (pMs μ S M (1 - s)) ^ 2 +
          groupVar μ X S s) ∧
      impDiscRisk μ X (observeFeature X_obs X M) S M (fun z ↦ (optMeanImp μ X S M z).2) =
        |(pMs μ S M 1 - pMs μ S M 0) * (groupMean μ X S 1 - groupMean μ X S 0) ^ 2 +
          (groupVar μ X S 0 - groupVar μ X S 1)| :=
  ⟨groupImpRisk_optMeanImp_eq hX_memLp hS_meas hM_meas hMS hmcar,
    impDiscRisk_optMeanImp_eq hX_memLp hS_meas hM_meas hMS hmcar⟩

/-- Direct minimizer formulation of the group-wise MCAR imputation decomposition: for any valid
imputation map `f_imp` minimizing missing-conditioned squared error over all valid imputations,
`f_imp = optMeanImp μ X S M` and its group-conditional and discrimination risks satisfy the exact
bias-variance decomposition. -/
theorem thm1_dec_disc_imp_of_minimizer {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X_obs : Ω → Unit} {X : Ω → ℝ} {S M : Ω → Fin 2} (hX_memLp : MemLp X 2 μ)
    (hS_meas : Measurable S) (hM_meas : Measurable M)
    (hMS : ∀ s : Fin 2, μ (M ⁻¹' {1} ∩ S ⁻¹' {s}) ≠ 0)
    (hmcar : IsGroupMCAR X S M μ)
    {f_imp : Unit × Option ℝ → Unit × ℝ} (hf_valid : IsValidImputation f_imp)
    (hf_min : ∀ g : Unit × Option ℝ → Unit × ℝ, IsValidImputation g →
      ∫ ω, ((f_imp (observeFeature X_obs X M ω)).2 - X ω) ^ 2 ∂(μ[|M ⁻¹' {1}]) ≤
        ∫ ω, ((g (observeFeature X_obs X M ω)).2 - X ω) ^ 2 ∂(μ[|M ⁻¹' {1}])) :
    f_imp = optMeanImp μ X S M ∧
      (∀ s : Fin 2,
        groupImpRisk μ X (observeFeature X_obs X M) S M (fun z ↦ (f_imp z).2) s =
          (groupMean μ X S 1 - groupMean μ X S 0) ^ 2 * (pMs μ S M (1 - s)) ^ 2 +
            groupVar μ X S s) ∧
      impDiscRisk μ X (observeFeature X_obs X M) S M (fun z ↦ (f_imp z).2) =
        |(pMs μ S M 1 - pMs μ S M 0) * (groupMean μ X S 1 - groupMean μ X S 0) ^ 2 +
          (groupVar μ X S 0 - groupVar μ X S 1)| := by
  have hM1 : μ (M ⁻¹' {1}) ≠ 0 := measure_missing_ne_zero_of_inter hMS
  have heq : f_imp = optMeanImp μ X S M :=
    (eq_optMeanImp_iff_of_isValid hX_memLp hS_meas hM_meas hM1 hmcar hf_valid).mp
      (hf_min (optMeanImp μ X S M) (optMeanImp_isValid μ X S M))
  subst heq
  exact ⟨rfl, thm1_dec_disc_imp hX_memLp hS_meas hM_meas hMS hmcar⟩

/-- When missingness proportions are balanced across groups ($p_0^{\mathrm{ms}} =
p_1^{\mathrm{ms}}$) and group variances coincide, `optMeanImp` has zero imputation discrimination
risk even when group means differ. -/
theorem impDiscRisk_optMeanImp_eq_zero_of_balanced_equal_var
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X_obs : Ω → Unit} {X : Ω → ℝ} {S M : Ω → Fin 2} (hX_memLp : MemLp X 2 μ)
    (hS_meas : Measurable S) (hM_meas : Measurable M)
    (hMS : ∀ s : Fin 2, μ (M ⁻¹' {1} ∩ S ⁻¹' {s}) ≠ 0)
    (hmcar : IsGroupMCAR X S M μ)
    (hp : pMs μ S M 0 = pMs μ S M 1) (hvar : groupVar μ X S 0 = groupVar μ X S 1) :
    impDiscRisk μ X (observeFeature X_obs X M) S M (fun z ↦ (optMeanImp μ X S M z).2) = 0 := by
  rw [impDiscRisk_optMeanImp_eq hX_memLp hS_meas hM_meas hMS hmcar, hp, hvar]
  simp

/-- Group-conditional squared error of decoupled group-wise mean imputation `groupwiseMeanImp`
equals the group variance $\mathrm{Var}(X \mid S = s)$, eliminating the inter-group mean-gap bias
term. -/
theorem groupImpRisk_groupwiseMeanImp_eq {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} {S M : Ω → Fin 2} (hX_memLp : MemLp X 2 μ)
    (hS_meas : Measurable S) (hM_meas : Measurable M)
    (hMS : ∀ s : Fin 2, μ (M ⁻¹' {1} ∩ S ⁻¹' {s}) ≠ 0)
    (hmcar : IsGroupMCAR X S M μ) (s : Fin 2) :
    groupImpRisk μ X (observeFeature S X M) S M (fun z ↦ (groupwiseMeanImp μ X S z).2) s =
      groupVar μ X S s := by
  have hS_ne : μ (S ⁻¹' {s}) ≠ 0 := measure_group_ne_zero_of_inter hMS s
  have hae :
      ∫ ω, ‖(groupwiseMeanImp μ X S (observeFeature S X M ω)).2 - X ω‖ ^ 2
          ∂(μ[|M ⁻¹' {1} ∩ S ⁻¹' {s}]) =
        ∫ ω, (groupMean μ X S s - X ω) ^ 2 ∂(μ[|M ⁻¹' {1} ∩ S ⁻¹' {s}]) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_cond_mem ((hM_meas (.singleton 1)).inter (hS_meas (.singleton s)))]
      with ω hω
    have hM_one : M ω = 1 := hω.1
    have hS_eq : S ω = s := hω.2
    rw [observeFeature_of_one hM_one, hS_eq, groupwiseMeanImp_apply, Real.norm_eq_abs, sq_abs]
    rfl
  have hg_meas : Measurable (fun x : ℝ ↦ (groupMean μ X S s - x) ^ 2) :=
    ((continuous_const.sub continuous_id).pow 2).measurable
  rw [groupImpRisk_def, hae,
    integral_cond_inter_eq_cond_group hX_memLp hS_meas hM_meas hmcar (hMS s) hg_meas,
    integral_sq_sub_cond_group_eq hX_memLp hS_ne (groupMean μ X S s)]
  ring

/-- Imputation discrimination risk of decoupled group-wise mean imputation `groupwiseMeanImp`
reduces strictly to the absolute group variance gap
$|\mathrm{Var}(X \mid S = 0) - \mathrm{Var}(X \mid S = 1)|$. -/
theorem impDiscRisk_groupwiseMeanImp_eq_abs_var_sub {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} {S M : Ω → Fin 2} (hX_memLp : MemLp X 2 μ)
    (hS_meas : Measurable S) (hM_meas : Measurable M)
    (hMS : ∀ s : Fin 2, μ (M ⁻¹' {1} ∩ S ⁻¹' {s}) ≠ 0)
    (hmcar : IsGroupMCAR X S M μ) :
    impDiscRisk μ X (observeFeature S X M) S M (fun z ↦ (groupwiseMeanImp μ X S z).2) =
      |groupVar μ X S 0 - groupVar μ X S 1| := by
  rw [impDiscRisk_def,
    groupImpRisk_groupwiseMeanImp_eq hX_memLp hS_meas hM_meas hMS hmcar 0,
    groupImpRisk_groupwiseMeanImp_eq hX_memLp hS_meas hM_meas hMS hmcar 1]

end Theorem1AndRemarks

section IntendedDomainWitness

open scoped NNReal

private abbrev WitnessSpace := Fin 3 × Fin 2 × Fin 2

private noncomputable def witnessMeasure : Measure WitnessSpace :=
  (((12 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) • ∑ ω : WitnessSpace, Measure.dirac ω

private def witnessS (ω : WitnessSpace) : Fin 2 :=
  if ω.1 = 0 then 0 else 1

private def witnessM (ω : WitnessSpace) : Fin 2 :=
  ω.2.2

private def witnessX (ω : WitnessSpace) : ℝ :=
  if ω.1 = 0 then
    if ω.2.1 = 0 then 0 else 2
  else
    if ω.2.1 = 0 then 0 else 4

private lemma witnessMeasure_apply (E : Set WitnessSpace) [DecidablePred (· ∈ E)] :
    witnessMeasure E =
      ↑((12 : ℝ≥0)⁻¹ * ∑ ω : WitnessSpace, if ω ∈ E then (1 : ℝ≥0) else 0) := by
  rw [witnessMeasure, smul_apply, sum_apply, smul_eq_mul,
    ENNReal.coe_mul]
  congr 1
  push_cast
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [Measure.dirac_apply]
  by_cases h : ω ∈ E <;> simp [h]

private lemma fin2_set_cases (A : Set (Fin 2)) :
    A = ∅ ∨ A = {0} ∨ A = {1} ∨ A = Set.univ := by
  by_cases h0 : (0 : Fin 2) ∈ A <;> by_cases h1 : (1 : Fin 2) ∈ A
  · right; right; right
    ext x
    fin_cases x <;> simp [h0, h1]
  · right; left
    ext x
    fin_cases x <;> simp [h0, h1]
  · right; right; left
    ext x
    fin_cases x <;> simp [h0, h1]
  · left
    ext x
    fin_cases x <;> simp [h0, h1]

private lemma witness_isProbabilityMeasure : IsProbabilityMeasure witnessMeasure := by
  constructor
  classical
  rw [witnessMeasure_apply, ← ENNReal.coe_one]
  congr 1
  ext
  simp only [Set.mem_univ, ↓reduceIte, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two,
    NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_ofNat, NNReal.coe_add, NNReal.coe_one]
  norm_num

private lemma witness_integral (f : WitnessSpace → ℝ) :
    ∫ ω, f ω ∂witnessMeasure = (12 : ℝ)⁻¹ * ∑ ω : WitnessSpace, f ω := by
  rw [witnessMeasure, integral_smul_measure,
    integral_finsetSum_measure (fun ω _ ↦ integrable_dirac (by simp))]
  simp

private lemma witness_cond_integral (s : Fin 2) (f : WitnessSpace → ℝ) :
    ∫ ω, f ω ∂(witnessMeasure[|witnessS ⁻¹' {s}]) =
      ((witnessMeasure (witnessS ⁻¹' {s}))⁻¹).toReal *
        ((12 : ℝ)⁻¹ * ∑ ω : WitnessSpace, if witnessS ω = s then f ω else 0) := by
  rw [ProbabilityTheory.cond, integral_smul_measure,
    ← integral_indicator (measurable_of_finite witnessS (.singleton s)),
    witness_integral, smul_eq_mul]
  congr 2
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  by_cases h : witnessS ω = s <;> simp [h]

private lemma witness_meas_group :
    witnessMeasure (witnessS ⁻¹' {0}) = ↑((3 : ℝ≥0)⁻¹) ∧
      witnessMeasure (witnessS ⁻¹' {1}) = ↑((2 : ℝ≥0) * (3 : ℝ≥0)⁻¹) := by
  classical
  constructor <;>
    · rw [witnessMeasure_apply]
      congr 1
      ext
      simp only [Set.mem_preimage, Set.mem_singleton_iff, witnessS, Fintype.sum_prod_type,
        Fin.sum_univ_three, Fin.sum_univ_two, NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_ofNat,
        NNReal.coe_add]
      norm_num

private lemma witness_hmcar : IsGroupMCAR witnessX witnessS witnessM witnessMeasure := by
  classical
  obtain ⟨hS0_meas, hS1_meas⟩ := witness_meas_group
  intro s _
  rw [isMCAR_def]
  let bX : WitnessSpace → Fin 2 := fun ω ↦ ω.2.1
  have hbIndep : IndepFun bX witnessM (witnessMeasure[|witnessS ⁻¹' {s}]) := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro A B _ _
    fin_cases s
    · simp only [Fin.zero_eta]
      have hS_set : MeasurableSet (witnessS ⁻¹' {0}) := measurable_of_finite _ (.singleton 0)
      rw [cond_apply hS_set, cond_apply hS_set, cond_apply hS_set, hS0_meas,
        ← ENNReal.coe_inv (by norm_num)]
      rcases fin2_set_cases A with rfl | rfl | rfl | rfl <;>
        rcases fin2_set_cases B with rfl | rfl | rfl | rfl <;>
        · rw [witnessMeasure_apply, witnessMeasure_apply, witnessMeasure_apply]
          simp only [← ENNReal.coe_mul]
          congr 1
          ext
          simp only [bX, witnessM, witnessS, Set.preimage_empty, Set.preimage_univ,
            Set.inter_empty, Set.empty_inter, Set.inter_univ, Set.univ_inter,
            Set.mem_empty_iff_false, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
            Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two]
          push_cast
          norm_num
    · simp only [Fin.mk_one]
      have hS_set : MeasurableSet (witnessS ⁻¹' {1}) := measurable_of_finite _ (.singleton 1)
      rw [cond_apply hS_set, cond_apply hS_set, cond_apply hS_set, hS1_meas,
        ← ENNReal.coe_inv (by norm_num)]
      rcases fin2_set_cases A with rfl | rfl | rfl | rfl <;>
        rcases fin2_set_cases B with rfl | rfl | rfl | rfl <;>
        · rw [witnessMeasure_apply, witnessMeasure_apply, witnessMeasure_apply]
          simp only [← ENNReal.coe_mul]
          congr 1
          ext
          simp only [bX, witnessM, witnessS, Set.preimage_empty, Set.preimage_univ,
            Set.inter_empty, Set.empty_inter, Set.inter_univ, Set.univ_inter,
            Set.mem_empty_iff_false, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
            Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two]
          push_cast
          norm_num
  fin_cases s
  · refine (hbIndep.comp (φ := fun j : Fin 2 ↦ if j = 0 then (0 : ℝ) else 2)
        (measurable_of_finite _) measurable_id).congr ?_ Filter.EventuallyEq.rfl
    filter_upwards [ae_cond_mem (measurable_of_finite witnessS (.singleton 0))] with ω hω
    have hi : ω.1 = 0 := by
      simp only [Set.mem_preimage, Set.mem_singleton_iff, witnessS] at hω
      split_ifs at hω with h
      · exact h
      · exact absurd hω (by decide)
    simp [bX, witnessX, hi]
  · refine (hbIndep.comp (φ := fun j : Fin 2 ↦ if j = 0 then (0 : ℝ) else 4)
        (measurable_of_finite _) measurable_id).congr ?_ Filter.EventuallyEq.rfl
    filter_upwards [ae_cond_mem (measurable_of_finite witnessS (.singleton 1))] with ω hω
    have hi : ω.1 ≠ 0 := by
      simp only [Set.mem_preimage, Set.mem_singleton_iff, witnessS] at hω
      split_ifs at hω with h
      · exact absurd hω (by decide)
      · exact h
    simp [bX, witnessX, hi]

/-- Concrete intended-domain witness satisfying all hypotheses of the group-wise MCAR imputation
decomposition simultaneously with $p_0^{\mathrm{ms}} \neq p_1^{\mathrm{ms}}$,
$m_0 \neq m_1$, $\mathrm{Var}(X \mid S = 0) \neq \mathrm{Var}(X \mid S = 1)$, and strictly
positive imputation discrimination risk $\mathsf{Disc}(f_{\mathrm{imp}}^*) > 0$. -/
theorem exists_nondegenerate_thm1_witness :
    ∃ (μ : Measure (Fin 3 × Fin 2 × Fin 2))
      (X : Fin 3 × Fin 2 × Fin 2 → ℝ) (S M : Fin 3 × Fin 2 × Fin 2 → Fin 2),
      IsProbabilityMeasure μ ∧
        MemLp X 2 μ ∧
        Measurable X ∧
        Measurable S ∧
        Measurable M ∧
        μ (M ⁻¹' {1}) ≠ 0 ∧
        (∀ s : Fin 2, μ (M ⁻¹' {1} ∩ S ⁻¹' {s}) ≠ 0) ∧
        IsGroupMCAR X S M μ ∧
        pMs μ S M 0 ≠ pMs μ S M 1 ∧
        groupMean μ X S 0 ≠ groupMean μ X S 1 ∧
        groupVar μ X S 0 ≠ groupVar μ X S 1 ∧
        0 < impDiscRisk μ X (observeFeature (fun _ ↦ ()) X M) S M
          (fun z ↦ (optMeanImp μ X S M z).2) := by
  classical
  have hprob : IsProbabilityMeasure witnessMeasure := witness_isProbabilityMeasure
  obtain ⟨hS0_meas, hS1_meas⟩ := witness_meas_group
  have hX_lp : MemLp witnessX 2 witnessMeasure :=
    MemLp.of_bound (measurable_of_finite _).aestronglyMeasurable 4
      (Filter.Eventually.of_forall fun ω ↦ by
        rcases ω with ⟨i, j, _⟩
        fin_cases i <;> fin_cases j <;> norm_num [witnessX])
  have hM1_ne : witnessMeasure (witnessM ⁻¹' {1}) ≠ 0 := by
    rw [witnessMeasure_apply, ENNReal.coe_ne_zero]
    intro h0
    have hval := congrArg NNReal.toReal h0
    simp only [Set.mem_preimage, Set.mem_singleton_iff, witnessM, Fintype.sum_prod_type,
      Fin.sum_univ_three, Fin.sum_univ_two, NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_ofNat,
      NNReal.coe_add, NNReal.coe_zero] at hval
    norm_num at hval
  have hMS_wit : ∀ s : Fin 2, witnessMeasure (witnessM ⁻¹' {1} ∩ witnessS ⁻¹' {s}) ≠ 0 := by
    intro s
    fin_cases s <;>
      · rw [witnessMeasure_apply, ENNReal.coe_ne_zero]
        intro h0
        have hval := congrArg NNReal.toReal h0
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, witnessM, witnessS,
          Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, NNReal.coe_mul,
          NNReal.coe_inv, NNReal.coe_ofNat, NNReal.coe_add, NNReal.coe_zero] at hval
        norm_num at hval
  have hp0 : pMs witnessMeasure witnessS witnessM 0 = 1 / 3 := by
    rw [pMs_def, Measure.real, cond_apply (measurable_of_finite witnessM (.singleton 1)),
      witnessMeasure_apply, witnessMeasure_apply, ENNReal.toReal_mul, ENNReal.toReal_inv]
    simp only [ENNReal.coe_toReal, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
      witnessM, witnessS, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two,
      NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_ofNat, NNReal.coe_add]
    norm_num
  have hp1 : pMs witnessMeasure witnessS witnessM 1 = 2 / 3 := by
    rw [pMs_def, Measure.real, cond_apply (measurable_of_finite witnessM (.singleton 1)),
      witnessMeasure_apply, witnessMeasure_apply, ENNReal.toReal_mul, ENNReal.toReal_inv]
    simp only [ENNReal.coe_toReal, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
      witnessM, witnessS, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two,
      NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_ofNat, NNReal.coe_add]
    norm_num
  have hm0 : groupMean witnessMeasure witnessX witnessS 0 = 1 := by
    rw [groupMean_def, witness_cond_integral, hS0_meas, ENNReal.toReal_inv]
    simp only [ENNReal.coe_toReal, witnessX, witnessS, Fintype.sum_prod_type, Fin.sum_univ_three,
      Fin.sum_univ_two, NNReal.coe_inv, NNReal.coe_ofNat]
    norm_num
  have hm1 : groupMean witnessMeasure witnessX witnessS 1 = 2 := by
    rw [groupMean_def, witness_cond_integral, hS1_meas, ENNReal.toReal_inv]
    simp only [ENNReal.coe_toReal, witnessX, witnessS, Fintype.sum_prod_type, Fin.sum_univ_three,
      Fin.sum_univ_two, NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_ofNat]
    norm_num
  have hv0 : groupVar witnessMeasure witnessX witnessS 0 = 1 := by
    rw [groupVar_def, variance_eq_integral (measurable_of_finite _).aemeasurable,
      show ∫ ω, witnessX ω ∂(witnessMeasure[|witnessS ⁻¹' {0}]) = 1 by rwa [← groupMean_def],
      witness_cond_integral, hS0_meas, ENNReal.toReal_inv]
    simp only [ENNReal.coe_toReal, witnessX, witnessS, Fintype.sum_prod_type, Fin.sum_univ_three,
      Fin.sum_univ_two, NNReal.coe_inv, NNReal.coe_ofNat]
    norm_num
  have hv1 : groupVar witnessMeasure witnessX witnessS 1 = 4 := by
    rw [groupVar_def, variance_eq_integral (measurable_of_finite _).aemeasurable,
      show ∫ ω, witnessX ω ∂(witnessMeasure[|witnessS ⁻¹' {1}]) = 2 by rwa [← groupMean_def],
      witness_cond_integral, hS1_meas, ENNReal.toReal_inv]
    simp only [ENNReal.coe_toReal, witnessX, witnessS, Fintype.sum_prod_type, Fin.sum_univ_three,
      Fin.sum_univ_two, NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_ofNat]
    norm_num
  refine ⟨witnessMeasure, witnessX, witnessS, witnessM, hprob, hX_lp,
    measurable_of_finite _, measurable_of_finite _, measurable_of_finite _,
    hM1_ne, hMS_wit, witness_hmcar, ?_, ?_, ?_, ?_⟩
  · rw [hp0, hp1]; norm_num
  · rw [hm0, hm1]; norm_num
  · rw [hv0, hv1]; norm_num
  · rw [impDiscRisk_optMeanImp_eq hX_lp (measurable_of_finite _) (measurable_of_finite _)
      hMS_wit witness_hmcar, hp0, hp1, hm0, hm1, hv0, hv1]
    norm_num

end IntendedDomainWitness

end Papers.arxiv_2109_10431
