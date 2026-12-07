module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Der-Chen Chang, Ophir Frieder, Chi-Feng
   Hung, Hao-Ren Yao, "The Analysis from Nonlinear Distance Metric to Kernel-based Drug
   Prescription Prediction System", arXiv:2102.02446 (v2), https://arxiv.org/abs/2102.02446.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import PaperLib.Analysis.ReproducingKernel.NevanlinnaPick
public import PaperLib.Analysis.ReproducingKernel.ProductKernel
public import TauCeti.Combinatorics.Digraph.DirectedCycle

import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.ExpDecay

/-!
# Patient Graphs, Temporal Distance Kernels, and Inner-Product Kernels

Formalization in Lean with standard Lean axioms of the temporal distance substitution kernel,
scaled inner-product and cosine similarity Gram matrices, and the patient graph directed acyclic
graph (DAG) data model with nondecreasing event timestamps, path-weight telescoping, cycle-free
directed walks, and demographic root augmentation.

## Main declarations

- **Feature & temporal distance kernels**: `temporalDistanceKernel`, `complexifyEuclidean`,
  `realFeatureGramMatrix`, `posSemidef_realFeatureGramMatrix`,
  `posSemidef_scalarKernelMatrix_of_realEuclidean`, `cosineSimilarityKernel`,
  `cosineSimilarityGramMatrix`, `posSemidef_cosineSimilarityGramMatrix`,
  `isPsdKernel_temporalDistance`, `posSemidef_scalarKernelMatrix_temporalDistance`,
  `posSemidef_scalarKernelMatrix_temporalDistance_real`, `temporalDistanceGramMatrix`,
  `temporalDistanceMetricGramMatrix`, `posSemidef_temporalDistanceGramMatrix`,
  `posSemidef_temporalDistanceMetricGramMatrix`.
- **Patient graphs**: `PatientGraph`, `PatientGraph.edgeWeight`, `PatientGraph.ofEventTimes`,
  `PatientGraph.walkWeight`, `PatientGraph.walkWeight_eq_sub`,
  `PatientGraph.acyclic_iff_not_liesOnCycle`, `PatientGraph.not_liesOnCycle`,
  `PatientGraph.augmentDemographic`.

## Source correspondence

From `main.tex` (`arXiv:2102.02446v2`): Section 1
(`temporalDistanceKernel`, `realFeatureGramMatrix`, `cosineSimilarityKernel`) and Section 2.2
(`PatientGraph`, `PatientGraph.ofEventTimes`, `PatientGraph.edgeWeight`,
`PatientGraph.walkWeight`, `PatientGraph.augmentDemographic`).
-/

public section

open PaperLib
open scoped InnerProductSpace RealInnerProductSpace ComplexConjugate ComplexOrder

namespace Papers.arxiv_2102_02446

/-! ### Section 1: Temporal distance substitution kernel and inner-product kernels -/

section TemporalDistance
variable {E : Type*} [SeminormedAddCommGroup E]

/-- Temporal distance substitution kernel $k_t(x, y) = C \exp(-\alpha \|x - y\|)$ on `E`. -/
@[expose] noncomputable def temporalDistanceKernel (C alpha : ℝ) (x y : E) : ℝ :=
  C * Real.exp (-alpha * ‖x - y‖)

/-- Definitional equation for `temporalDistanceKernel`. -/
theorem temporalDistanceKernel_def (C alpha : ℝ) (x y : E) :
    temporalDistanceKernel C alpha x y = C * Real.exp (-alpha * ‖x - y‖) := rfl

/-- Evaluating `temporalDistanceKernel` on identical points returns the scale factor `C`. -/
@[simp, grind =] theorem temporalDistanceKernel_self (C alpha : ℝ) (x : E) :
    temporalDistanceKernel C alpha x x = C := by simp [temporalDistanceKernel]

/-- `temporalDistanceKernel` is symmetric in its two arguments. -/
theorem temporalDistanceKernel_symm (C alpha : ℝ) (x y : E) :
    temporalDistanceKernel C alpha x y = temporalDistanceKernel C alpha y x := by
  simp [temporalDistanceKernel, norm_sub_rev]

/-- `temporalDistanceKernel` is nonnegative whenever `0 ≤ C`. -/
theorem temporalDistanceKernel_nonneg {C : ℝ} (hC : 0 ≤ C) (alpha : ℝ) (x y : E) :
    0 ≤ temporalDistanceKernel C alpha x y := mul_nonneg hC (Real.exp_pos _).le

/-- Monotone decay of `temporalDistanceKernel` with respect to pairwise distance. -/
theorem temporalDistanceKernel_le_of_nonneg {C alpha : ℝ} (hC : 0 ≤ C) (halpha : 0 ≤ alpha)
    {x₁ y₁ x₂ y₂ : E} (hdist : ‖x₁ - y₁‖ ≤ ‖x₂ - y₂‖) :
    temporalDistanceKernel C alpha x₂ y₂ ≤ temporalDistanceKernel C alpha x₁ y₁ := by
  rw [temporalDistanceKernel_def, temporalDistanceKernel_def]
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left hdist halpha])) hC
end TemporalDistance

/-- Complexification of `EuclideanSpace ℝ ι` into `EuclideanSpace ℂ ι`. -/
@[expose] noncomputable def complexifyEuclidean {ι : Type*}
    (v : EuclideanSpace ℝ ι) : EuclideanSpace ℂ ι :=
  (WithLp.equiv 2 (ι → ℂ)).symm fun i ↦ (v i : ℂ)

/-- Complexifying real Euclidean vectors preserves the inner product. -/
@[simp, grind =] theorem inner_complexifyEuclidean {ι : Type*} [Fintype ι]
    (x y : EuclideanSpace ℝ ι) :
    ⟪complexifyEuclidean y, complexifyEuclidean x⟫_ℂ = ((⟪x, y⟫_ℝ : ℝ) : ℂ) := by
  rw [PiLp.inner_apply, PiLp.inner_apply]; push_cast
  exact Finset.sum_congr rfl fun i _ ↦ by simp [complexifyEuclidean, mul_comm]

/-- Real `N × N` Gram matrix with `(i, j)` entry `C * ⟪v i, v j⟫_ℝ`. -/
@[expose] noncomputable def realFeatureGramMatrix {N : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (C : ℝ) (v : Fin N → E) :
    Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j ↦ C * ⟪v i, v j⟫_ℝ

/-- Definitional equation for `realFeatureGramMatrix`. -/
theorem realFeatureGramMatrix_def {N : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (C : ℝ) (v : Fin N → E) :
    realFeatureGramMatrix C v = Matrix.of fun i j ↦ C * ⟪v i, v j⟫_ℝ := rfl

/-- Entry `(i, j)` of `realFeatureGramMatrix C v` equals `C * ⟪v i, v j⟫_ℝ`. -/
@[simp, grind =] theorem realFeatureGramMatrix_apply {N : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (C : ℝ) (v : Fin N → E) (i j : Fin N) :
    realFeatureGramMatrix C v i j = C * ⟪v i, v j⟫_ℝ := rfl

/-- Scaled real inner-product Gram matrix `realFeatureGramMatrix C v` is positive semidefinite. -/
theorem posSemidef_realFeatureGramMatrix {N : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {C : ℝ} (hC : 0 ≤ C) (v : Fin N → E) :
    (realFeatureGramMatrix C v).PosSemidef := by
  have hgram : realFeatureGramMatrix C v = Matrix.gram ℝ (fun i ↦ Real.sqrt C • v i) := by
    ext i j; simp [realFeatureGramMatrix, inner_smul_left, inner_smul_right, ← mul_assoc,
      Real.mul_self_sqrt hC]
  exact hgram ▸ Matrix.posSemidef_gram ℝ _

/-- A nonnegatively scaled real Euclidean inner-product kernel induces a positive semidefinite
complex scalar kernel matrix. -/
theorem posSemidef_scalarKernelMatrix_of_realEuclidean {X ι : Type*} [Fintype ι]
    {C : ℝ} (hC : 0 ≤ C) (φ : X → EuclideanSpace ℝ ι) :
    (RKHS.scalarKernelMatrix (fun x y : X ↦ ((C * ⟪φ x, φ y⟫_ℝ : ℝ) : ℂ))).PosSemidef := by
  refine RKHS.posSemidef_scalarKernelMatrix_of_eq_inner
    (fun x ↦ (Real.sqrt C : ℂ) • complexifyEuclidean (φ x)) fun x y ↦ ?_
  rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc,
    ← Complex.ofReal_mul, Real.mul_self_sqrt hC, inner_complexifyEuclidean, ← Complex.ofReal_mul]

section Cosine
variable {X E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Cosine similarity kernel `⟪φ x, φ y⟫_ℝ / (‖φ x‖ * ‖φ y‖)` of a feature embedding `φ : X → E`. -/
@[expose] noncomputable def cosineSimilarityKernel (φ : X → E) (x y : X) : ℝ :=
  ⟪φ x, φ y⟫_ℝ / (‖φ x‖ * ‖φ y‖)

/-- Symmetry of `cosineSimilarityKernel`. -/
theorem cosineSimilarityKernel_symm (φ : X → E) (x y : X) :
    cosineSimilarityKernel φ x y = cosineSimilarityKernel φ y x := by
  rw [cosineSimilarityKernel, cosineSimilarityKernel, real_inner_comm, mul_comm ‖φ x‖]

/-- Self-similarity of a nonzero feature vector equals `1`. -/
theorem cosineSimilarityKernel_self_of_ne_zero (φ : X → E) {x : X} (hx : φ x ≠ 0) :
    cosineSimilarityKernel φ x x = 1 := by
  rw [cosineSimilarityKernel, real_inner_self_eq_norm_mul_norm]
  exact div_self (mul_ne_zero (norm_ne_zero_iff.mpr hx) (norm_ne_zero_iff.mpr hx))

/-- Cauchy--Schwarz bound `|cosineSimilarityKernel φ x y| ≤ 1`. -/
theorem abs_cosineSimilarityKernel_le_one (φ : X → E) (x y : X) :
    |cosineSimilarityKernel φ x y| ≤ 1 := by
  rw [cosineSimilarityKernel, abs_div, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  by_cases h : ‖φ x‖ * ‖φ y‖ = 0
  · simp [h]
  · exact (div_le_one (lt_of_le_of_ne (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (Ne.symm h))).mpr (abs_real_inner_le_norm (φ x) (φ y))
end Cosine

/-- Real `N × N` cosine similarity Gram matrix of `N` feature vectors. -/
@[expose] noncomputable def cosineSimilarityGramMatrix {N : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (v : Fin N → E) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ cosineSimilarityKernel v i j

/-- The `N × N` cosine similarity Gram matrix `cosineSimilarityGramMatrix v` is positive
semidefinite. -/
theorem posSemidef_cosineSimilarityGramMatrix {N : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (v : Fin N → E) :
    (cosineSimilarityGramMatrix v).PosSemidef := by
  have hgram : cosineSimilarityGramMatrix v = Matrix.gram ℝ (fun i ↦ ‖v i‖⁻¹ • v i) := by
    ext i j; simp only [cosineSimilarityGramMatrix, Matrix.of_apply, cosineSimilarityKernel,
      Matrix.gram_apply, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]; ring
  exact hgram ▸ Matrix.posSemidef_gram ℝ _

private noncomputable def temporalL2Fun (alpha x : ℝ) : ℝ → ℂ :=
  Set.indicator (Set.Iic x) fun s ↦ ((Real.sqrt (2 * alpha) * Real.exp (-alpha * (x - s)) : ℝ) : ℂ)

private lemma integrableOn_exp_two_mul_Iic (alpha b : ℝ) (halpha : 0 < alpha) :
    MeasureTheory.IntegrableOn (fun s : ℝ ↦ 2 * alpha * Real.exp (-2 * alpha * (b - s)))
      (Set.Iic b) MeasureTheory.volume := by
  have hmp := MeasureTheory.Measure.measurePreserving_neg
    (MeasureTheory.volume : MeasureTheory.Measure ℝ)
  refine (hmp.integrableOn_comp_preimage (Homeomorph.neg ℝ).measurableEmbedding).mp ?_
  rw [show Neg.neg ⁻¹' Set.Iic b = Set.Ici (-b) by ext s; simp]
  have hint : MeasureTheory.IntegrableOn
      (fun s : ℝ ↦ (2 * alpha * Real.exp (-2 * alpha * b)) * Real.exp (-(2 * alpha) * s))
      (Set.Ioi (-b - 1)) MeasureTheory.volume :=
    (exp_neg_integrableOn_Ioi (-b - 1) (by linarith)).const_mul _
  refine (hint.mono_set (Set.Ici_subset_Ioi.mpr (by linarith))).congr_fun
    (fun s _ ↦ ?_) measurableSet_Ici
  dsimp only [Function.comp_apply]
  rw [show -2 * alpha * (b - -s) = -2 * alpha * b + -(2 * alpha) * s by ring,
    Real.exp_add, mul_assoc]

private lemma integral_exp_two_mul_Iic (alpha b : ℝ) (halpha : 0 < alpha) :
    ∫ s in Set.Iic b, 2 * alpha * Real.exp (-2 * alpha * (b - s)) = 1 := by
  let F : ℝ → ℝ := fun s ↦ Real.exp (-2 * alpha * (b - s))
  have hderiv : ∀ s ∈ Set.Iic b,
      HasDerivAt F (2 * alpha * Real.exp (-2 * alpha * (b - s))) s := fun s _ ↦ by
    simpa [F, mul_comm] using (((hasDerivAt_id s).const_sub b).const_mul (-2 * alpha)).exp
  have hmul : Filter.Tendsto (fun s : ℝ ↦ 2 * alpha * s) Filter.atBot Filter.atBot :=
    Filter.Tendsto.const_mul_atBot (by linarith) Filter.tendsto_id
  have htend : Filter.Tendsto F Filter.atBot (nhds 0) :=
    Real.tendsto_exp_atBot.comp <|
      ((tendsto_const_nhds (x := -2 * alpha * b)).add_atBot hmul).congr fun _ ↦ by ring
  simpa [F] using MeasureTheory.integral_Iic_of_hasDerivAt_of_tendsto'
    hderiv (integrableOn_exp_two_mul_Iic alpha b halpha) htend

private lemma memLp_temporalL2Fun (alpha x : ℝ) (halpha : 0 < alpha) :
    MeasureTheory.MemLp (temporalL2Fun alpha x) 2 MeasureTheory.volume := by
  have haesm : MeasureTheory.AEStronglyMeasurable (temporalL2Fun alpha x) MeasureTheory.volume :=
    (Continuous.aestronglyMeasurable (by fun_prop)).indicator measurableSet_Iic
  rw [MeasureTheory.memLp_two_iff_integrable_sq_norm haesm]
  have heq : (fun s : ℝ ↦ ‖temporalL2Fun alpha x s‖ ^ 2) =
      Set.indicator (Set.Iic x) (fun s : ℝ ↦ 2 * alpha * Real.exp (-2 * alpha * (x - s))) := by
    ext s; by_cases hs : s ∈ Set.Iic x
    · simp only [temporalL2Fun, Set.indicator_of_mem hs, Complex.norm_real, Real.norm_eq_abs,
        sq_abs, mul_pow, Real.sq_sqrt (by linarith : 0 ≤ 2 * alpha), ← Real.exp_nat_mul]
      congr 2; push_cast; ring
    · simp [temporalL2Fun, hs]
  rw [heq, MeasureTheory.integrable_indicator_iff measurableSet_Iic]
  exact integrableOn_exp_two_mul_Iic alpha x halpha

private lemma inner_temporalL2Fun (alpha x y : ℝ) (halpha : 0 < alpha) :
    ⟪(memLp_temporalL2Fun alpha y halpha).toLp (temporalL2Fun alpha y),
      (memLp_temporalL2Fun alpha x halpha).toLp (temporalL2Fun alpha x)⟫_ℂ =
      (Real.exp (-alpha * |x - y|) : ℂ) := by
  rw [MeasureTheory.L2.inner_def]
  have hae : (fun s : ℝ ↦
      ⟪((memLp_temporalL2Fun alpha y halpha).toLp (temporalL2Fun alpha y)) s,
        ((memLp_temporalL2Fun alpha x halpha).toLp (temporalL2Fun alpha x)) s⟫_ℂ) =ᶠ[
      MeasureTheory.ae (MeasureTheory.volume : MeasureTheory.Measure ℝ)]
      fun s : ℝ ↦ ((Set.indicator (Set.Iic (min x y)) (fun t : ℝ ↦ Real.exp (-alpha * |x - y|) *
        (2 * alpha * Real.exp (-2 * alpha * (min x y - t)))) s : ℝ) : ℂ) := by
    filter_upwards [(memLp_temporalL2Fun alpha y halpha).coeFn_toLp,
      (memLp_temporalL2Fun alpha x halpha).coeFn_toLp] with s hsy hsx
    rw [hsy, hsx]; by_cases hs : s ∈ Set.Iic (min x y)
    · have hsx' : s ∈ Set.Iic x := le_trans hs (min_le_left x y)
      have hsy' : s ∈ Set.Iic y := le_trans hs (min_le_right x y)
      have habs : |x - y| + 2 * min x y = x + y := by
        rcases le_total x y with h | h
        · rw [abs_of_nonpos (sub_nonpos.mpr h), min_eq_left h]; ring
        · rw [abs_of_nonneg (sub_nonneg.mpr h), min_eq_right h]; ring
      simp only [temporalL2Fun, Set.indicator_of_mem hsx', Set.indicator_of_mem hsy',
        Set.indicator_of_mem hs, RCLike.inner_apply, Complex.conj_ofReal, ← Complex.ofReal_mul]
      congr 1; calc
        Real.sqrt (2 * alpha) * Real.exp (-alpha * (x - s)) *
            (Real.sqrt (2 * alpha) * Real.exp (-alpha * (y - s)))
          = (Real.sqrt (2 * alpha) * Real.sqrt (2 * alpha)) *
              (Real.exp (-alpha * (x - s)) * Real.exp (-alpha * (y - s))) := by ring
        _ = (2 * alpha) * Real.exp (-alpha * (|x - y| + 2 * min x y - 2 * s)) := by
              rw [Real.mul_self_sqrt (by linarith), ← Real.exp_add, habs]; congr 2; ring
        _ = Real.exp (-alpha * |x - y|) * (2 * alpha * Real.exp (-2 * alpha * (min x y - s))) := by
              rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
    · have hnot : ¬ (s ∈ Set.Iic x ∧ s ∈ Set.Iic y) := fun ⟨hx1, hy1⟩ ↦ hs (le_min hx1 hy1)
      rw [not_and_or] at hnot; simp only [Set.indicator_of_notMem hs, Complex.ofReal_zero]
      rcases hnot with hx1 | hy1 <;> simp [temporalL2Fun, *]
  rw [MeasureTheory.integral_congr_ae hae, integral_complex_ofReal,
    MeasureTheory.integral_indicator measurableSet_Iic, MeasureTheory.integral_const_mul,
    integral_exp_two_mul_Iic alpha (min x y) halpha, mul_one]

/-- Positive semidefiniteness of the scalar kernel matrix of `temporalDistanceKernel` on `ℝ`. -/
theorem posSemidef_scalarKernelMatrix_temporalDistance_real
    {C alpha : ℝ} (hC : 0 ≤ C) (halpha : 0 ≤ alpha) :
    (RKHS.scalarKernelMatrix
      (fun t₁ t₂ : ℝ ↦ (temporalDistanceKernel C alpha t₁ t₂ : ℂ))).PosSemidef := by
  rcases eq_or_lt_of_le halpha with rfl | halpha_pos
  · refine RKHS.posSemidef_scalarKernelMatrix_of_eq_inner
      (fun _ : ℝ ↦ (Real.sqrt C : ℂ)) fun t₁ t₂ ↦ ?_
    rw [temporalDistanceKernel_def, neg_zero, zero_mul, Real.exp_zero, mul_one,
      RCLike.inner_apply, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hC]
  · refine RKHS.posSemidef_scalarKernelMatrix_of_eq_inner
      (fun t : ℝ ↦ (Real.sqrt C : ℂ) •
        (memLp_temporalL2Fun alpha t halpha_pos).toLp (temporalL2Fun alpha t)) fun t₁ t₂ ↦ ?_
    rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc,
      ← Complex.ofReal_mul, Real.mul_self_sqrt hC, inner_temporalL2Fun alpha t₁ t₂ halpha_pos,
      ← Complex.ofReal_mul, temporalDistanceKernel_def, Real.norm_eq_abs]

/-- Real `N × N` temporal distance Gram matrix for timestamps `t : Fin N → ℝ`. -/
@[expose] noncomputable def temporalDistanceGramMatrix {N : ℕ}
    (C alpha : ℝ) (t : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ temporalDistanceKernel C alpha (t i) (t j)

/-- The `N × N` temporal distance Gram matrix is positive semidefinite for `0 ≤ C`, `0 ≤ alpha`. -/
theorem posSemidef_temporalDistanceGramMatrix {N : ℕ}
    {C alpha : ℝ} (hC : 0 ≤ C) (halpha : 0 ≤ alpha) (t : Fin N → ℝ) :
    (temporalDistanceGramMatrix C alpha t).PosSemidef := by
  have hComplex : (Matrix.of fun i j : Fin N ↦
      (temporalDistanceKernel C alpha (t i) (t j) : ℂ)).PosSemidef :=
    ((RKHS.posSemidef_scalarKernelMatrix_iff _).mp
      (posSemidef_scalarKernelMatrix_temporalDistance_real hC halpha)).submatrix t
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; simp [temporalDistanceGramMatrix, temporalDistanceKernel_symm], fun x ↦ ?_⟩
  have hx := (Complex.nonneg_iff.mp (hComplex.dotProduct_mulVec_nonneg fun i ↦ (x i : ℂ))).1
  convert hx using 1; simp [dotProduct, Matrix.mulVec, temporalDistanceGramMatrix, mul_comm]

private lemma integrableOn_exp_neg_sq_sub_div_sq (a : ℝ) :
    MeasureTheory.IntegrableOn (fun u : ℝ ↦ Real.exp (-(u - a / u) ^ 2)) (Set.Ioi 0) := by
  have hmeas : MeasureTheory.AEStronglyMeasurable
      (fun u : ℝ ↦ Real.exp (-(u - a / u) ^ 2)) (MeasureTheory.volume.restrict (Set.Ioi 0)) :=
    (Real.continuous_exp.measurable.comp
      ((measurable_id.sub (measurable_const.div measurable_id)).pow_const
        2).neg).aestronglyMeasurable
  refine ((integrable_exp_neg_mul_sq zero_lt_one).const_mul (Real.exp (2 * a))).integrableOn.mono'
    hmeas ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu
  have hu0 : (u : ℝ) ≠ 0 := ne_of_gt hu
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hsq : -(u - a / u) ^ 2 = -u ^ 2 - (a / u) ^ 2 + 2 * a := by
    field_simp [hu0]; ring
  rw [hsq]
  have hnn : 0 ≤ (a / u) ^ 2 := sq_nonneg _
  linarith

private lemma integrableOn_div_sq_mul_exp_neg_sq_sub_div_sq {a : ℝ} (ha : 0 < a) :
    MeasureTheory.IntegrableOn (fun u : ℝ ↦ (a / u ^ 2) * Real.exp (-(u - a / u) ^ 2))
      (Set.Ioi 0) := by
  have hIoc : MeasureTheory.IntegrableOn
      (fun u : ℝ ↦ (a / u ^ 2) * Real.exp (-(u - a / u) ^ 2)) (Set.Ioc 0 1) := by
    have hmeas : MeasureTheory.AEStronglyMeasurable
        (fun u : ℝ ↦ (a / u ^ 2) * Real.exp (-(u - a / u) ^ 2))
        (MeasureTheory.volume.restrict (Set.Ioc 0 1)) :=
      ((measurable_const.div (measurable_id.pow_const 2)).mul
        (Real.continuous_exp.measurable.comp
          ((measurable_id.sub (measurable_const.div measurable_id)).pow_const
            2).neg)).aestronglyMeasurable
    refine (MeasureTheory.integrableOn_const (C := Real.exp (2 * a) / a)
      (hs := measure_Ioc_lt_top.ne)).mono' hmeas ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with u hu
    have hu_pos : 0 < u := hu.1
    rw [Real.norm_of_nonneg (mul_nonneg (div_nonneg ha.le (sq_nonneg _)) (Real.exp_pos _).le)]
    have h1 : Real.exp (-(u - a / u) ^ 2) ≤ Real.exp (2 * a) * Real.exp (-(a / u) ^ 2) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hsq : -(u - a / u) ^ 2 = -u ^ 2 - (a / u) ^ 2 + 2 * a := by
        field_simp [hu_pos.ne']; ring
      rw [hsq]
      linarith [sq_nonneg u]
    have h2 : (a / u) ^ 2 * Real.exp (-(a / u) ^ 2) ≤ 1 := by
      have hle := Real.add_one_le_exp ((a / u) ^ 2)
      have hpos : 0 < Real.exp ((a / u) ^ 2) := Real.exp_pos _
      rw [Real.exp_neg, mul_inv_le_iff₀ hpos, one_mul]
      linarith [sq_nonneg (a / u)]
    calc (a / u ^ 2) * Real.exp (-(u - a / u) ^ 2)
        ≤ (a / u ^ 2) * (Real.exp (2 * a) * Real.exp (-(a / u) ^ 2)) :=
          mul_le_mul_of_nonneg_left h1 (div_nonneg ha.le (sq_nonneg _))
      _ = (Real.exp (2 * a) / a) * ((a / u) ^ 2 * Real.exp (-(a / u) ^ 2)) := by
          field_simp [ha.ne', hu_pos.ne']
      _ ≤ (Real.exp (2 * a) / a) * 1 :=
          mul_le_mul_of_nonneg_left h2 (div_nonneg (Real.exp_pos _).le ha.le)
      _ = Real.exp (2 * a) / a := mul_one _
  have hIoi : MeasureTheory.IntegrableOn
      (fun u : ℝ ↦ (a / u ^ 2) * Real.exp (-(u - a / u) ^ 2)) (Set.Ioi 1) := by
    have hmeas : MeasureTheory.AEStronglyMeasurable
        (fun u : ℝ ↦ (a / u ^ 2) * Real.exp (-(u - a / u) ^ 2))
        (MeasureTheory.volume.restrict (Set.Ioi 1)) :=
      ((measurable_const.div (measurable_id.pow_const 2)).mul
        (Real.continuous_exp.measurable.comp
          ((measurable_id.sub (measurable_const.div measurable_id)).pow_const
            2).neg)).aestronglyMeasurable
    refine ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1)
      zero_lt_one).const_mul a).mono' hmeas ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu
    have hu_pos : 0 < u := lt_trans zero_lt_one hu
    rw [Real.norm_of_nonneg (mul_nonneg (div_nonneg ha.le (sq_nonneg _)) (Real.exp_pos _).le),
      show a * u ^ (-2 : ℝ) = (a / u ^ 2) * 1 by
        rw [Real.rpow_neg hu_pos.le, Real.rpow_two]; field_simp [hu_pos.ne']]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _)))
      (div_nonneg ha.le (sq_nonneg _))
  simpa only [Set.Ioc_union_Ioi_eq_Ioi zero_le_one] using hIoc.union hIoi

private lemma integral_exp_neg_sq_sub_div_sq {a : ℝ} (ha : 0 < a) :
    ∫ u : ℝ in Set.Ioi 0, Real.exp (-(u - a / u) ^ 2) = Real.sqrt Real.pi / 2 := by
  have hinv_img : (fun u : ℝ ↦ a / u) '' Set.Ioi 0 = Set.Ioi 0 := by
    ext y; constructor
    · rintro ⟨u, hu, rfl⟩; exact div_pos ha hu
    · intro hy; exact ⟨a / y, div_pos ha hy, by field_simp [hy.ne']⟩
  have hinv_inj : Set.InjOn (fun u : ℝ ↦ a / u) (Set.Ioi 0) := fun u₁ hu₁ u₂ hu₂ h ↦ by
    have := div_eq_div_iff hu₁.ne' hu₂.ne' |>.mp h
    nlinarith
  have hinv_deriv : ∀ u ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt (fun x : ℝ ↦ a / x) (-a / u ^ 2) (Set.Ioi 0) u := fun u hu ↦ by
    have hd : HasDerivAt (fun x : ℝ ↦ a / x) (a * -(u ^ 2)⁻¹) u := by
      simpa [div_eq_mul_inv] using (hasDerivAt_inv hu.ne').const_mul a
    convert hd.hasDerivWithinAt (s := Set.Ioi 0) using 1
    ring
  have h1 : ∫ u : ℝ in Set.Ioi 0, Real.exp (-(u - a / u) ^ 2) =
      ∫ u : ℝ in Set.Ioi 0, (a / u ^ 2) * Real.exp (-(u - a / u) ^ 2) := by
    have hch := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      measurableSet_Ioi hinv_deriv hinv_inj
      (fun u : ℝ ↦ Real.exp (-(u - a / u) ^ 2))
    rw [hinv_img] at hch
    rw [hch]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    have hu_pos : 0 < u := hu
    have habs : |-a / u ^ 2| = a / u ^ 2 := by
      rw [abs_of_neg (div_neg_of_neg_of_pos (neg_lt_zero.mpr ha) (sq_pos_of_pos hu_pos)),
        neg_div, neg_neg]
    have harg : (a / u - a / (a / u)) ^ 2 = (u - a / u) ^ 2 := by
      rw [div_div_cancel₀ ha.ne']; ring
    simp [smul_eq_mul, habs, harg]
  have hsub_img : (fun u : ℝ ↦ u - a / u) '' Set.Ioi 0 = Set.univ := by
    ext v; refine ⟨fun _ ↦ Set.mem_univ _, fun _ ↦ ?_⟩
    have hdisc : v ^ 2 < v ^ 2 + 4 * a := by linarith
    have hsqrt_pos : 0 < v + Real.sqrt (v ^ 2 + 4 * a) := by
      have habs_lt : |v| < Real.sqrt (v ^ 2 + 4 * a) :=
        Real.lt_sqrt_of_sq_lt (by simpa [sq_abs] using hdisc)
      linarith [neg_le_abs v, le_abs_self v]
    refine ⟨(v + Real.sqrt (v ^ 2 + 4 * a)) / 2, half_pos hsqrt_pos, ?_⟩
    have hu0 : (v + Real.sqrt (v ^ 2 + 4 * a)) / 2 ≠ 0 := (half_pos hsqrt_pos).ne'
    have hsq : (Real.sqrt (v ^ 2 + 4 * a)) ^ 2 = v ^ 2 + 4 * a :=
      Real.sq_sqrt (by positivity)
    field_simp [hu0]
    nlinarith [hsq]
  have hsub_inj : Set.InjOn (fun u : ℝ ↦ u - a / u) (Set.Ioi 0) := fun u₁ hu₁ u₂ hu₂ h ↦ by
    have hu₁_pos : 0 < u₁ := hu₁
    have hu₂_pos : 0 < u₂ := hu₂
    have hmul : (u₁ - u₂) * (u₁ * u₂ + a) = 0 := by
      have : u₁ - a / u₁ = u₂ - a / u₂ := h
      have heq : (u₁ - a / u₁) * (u₁ * u₂) = (u₂ - a / u₂) * (u₁ * u₂) := by rw [this]
      field_simp [hu₁_pos.ne', hu₂_pos.ne'] at heq
      linarith
    have hpos : 0 < u₁ * u₂ + a := by positivity
    rcases mul_eq_zero.mp hmul with h0 | h0
    · linarith
    · linarith
  have hsub_deriv : ∀ u ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt (fun x : ℝ ↦ x - a / x) (1 + a / u ^ 2) (Set.Ioi 0) u := fun u hu ↦ by
    have hinv : HasDerivAt (fun x : ℝ ↦ a / x) (a * -(u ^ 2)⁻¹) u := by
      simpa [div_eq_mul_inv] using (hasDerivAt_inv hu.ne').const_mul a
    convert ((hasDerivAt_id u).sub hinv).hasDerivWithinAt (s := Set.Ioi 0) using 1
    · ext x; simp [div_eq_mul_inv]
    · ring
  have h2 : Real.sqrt Real.pi =
      ∫ u : ℝ in Set.Ioi 0, (1 + a / u ^ 2) * Real.exp (-(u - a / u) ^ 2) := by
    have hch := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      measurableSet_Ioi hsub_deriv hsub_inj
      (fun v : ℝ ↦ Real.exp (-v ^ 2))
    rw [hsub_img, MeasureTheory.setIntegral_univ] at hch
    have hgauss : ∫ v : ℝ, Real.exp (-v ^ 2) = Real.sqrt Real.pi := by
      simpa using integral_gaussian (1 : ℝ)
    rw [hgauss] at hch
    rw [hch]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    have habs : |1 + a / u ^ 2| = 1 + a / u ^ 2 :=
      abs_of_pos (by positivity [show (0 : ℝ) < u from hu])
    simp [smul_eq_mul, habs]
  have hadd : ∫ u : ℝ in Set.Ioi 0, (1 + a / u ^ 2) * Real.exp (-(u - a / u) ^ 2) =
      (∫ u : ℝ in Set.Ioi 0, Real.exp (-(u - a / u) ^ 2)) +
        ∫ u : ℝ in Set.Ioi 0, (a / u ^ 2) * Real.exp (-(u - a / u) ^ 2) := by
    rw [← MeasureTheory.integral_add (integrableOn_exp_neg_sq_sub_div_sq a)
      (integrableOn_div_sq_mul_exp_neg_sq_sub_div_sq ha)]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    ring
  rw [hadd, ← h1] at h2
  linarith

private lemma exp_neg_eq_integral_rpow_gaussian {c : ℝ} (hc : 0 ≤ c) :
    Real.exp (-c) = (Real.sqrt Real.pi)⁻¹ *
      ∫ t : ℝ in Set.Ioi 0,
        t ^ (-(1 / 2 : ℝ)) * Real.exp (-t) * Real.exp (-c ^ 2 / (4 * t)) := by
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · have hgam := Real.Gamma_one_half_eq
    rw [Real.Gamma_eq_integral (by norm_num : (0 : ℝ) < 1 / 2)] at hgam
    have heq : ∫ t : ℝ in Set.Ioi 0,
          t ^ (-(1 / 2 : ℝ)) * Real.exp (-t) * Real.exp (-0 ^ 2 / (4 * t)) =
        Real.sqrt Real.pi := by
      rw [← hgam]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      simp [mul_comm]
      congr 2
      norm_num
    rw [heq, neg_zero, Real.exp_zero, inv_mul_cancel₀ hpi]
  · have hsq_img : (fun u : ℝ ↦ u ^ 2) '' Set.Ioi 0 = Set.Ioi 0 := by
      ext t; constructor
      · rintro ⟨u, hu, rfl⟩; exact sq_pos_of_pos hu
      · intro ht; exact ⟨Real.sqrt t, Real.sqrt_pos.mpr ht, Real.sq_sqrt (le_of_lt ht)⟩
    have hsq_inj : Set.InjOn (fun u : ℝ ↦ u ^ 2) (Set.Ioi 0) := fun u₁ hu₁ u₂ hu₂ h ↦ by
      have : (u₁ - u₂) * (u₁ + u₂) = 0 := by linarith
      rcases mul_eq_zero.mp this with h0 | h0
      · linarith
      · exfalso; have : 0 < u₁ := hu₁; have : 0 < u₂ := hu₂; linarith
    have hsq_deriv : ∀ u ∈ Set.Ioi (0 : ℝ),
        HasDerivWithinAt (fun x : ℝ ↦ x ^ 2) (2 * u) (Set.Ioi 0) u := fun u _ ↦ by
      simpa using (hasDerivAt_pow 2 u).hasDerivWithinAt
    have hch := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      measurableSet_Ioi hsq_deriv hsq_inj
      (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ)) * Real.exp (-t) * Real.exp (-c ^ 2 / (4 * t)))
    rw [hsq_img] at hch
    have ha : 0 < c / 2 := half_pos hc_pos
    have hcongr : ∫ u : ℝ in Set.Ioi 0,
          |2 * u| • ((u ^ 2) ^ (-(1 / 2 : ℝ)) * Real.exp (-u ^ 2) *
            Real.exp (-c ^ 2 / (4 * u ^ 2))) =
        ∫ u : ℝ in Set.Ioi 0, (2 * Real.exp (-c)) * Real.exp (-(u - (c / 2) / u) ^ 2) := by
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
      have hu_pos : 0 < u := hu
      rw [smul_eq_mul, abs_of_pos (mul_pos zero_lt_two hu_pos),
        show (u ^ 2) ^ (-(1 / 2 : ℝ)) = u⁻¹ by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hu_pos.le]; norm_num; exact Real.rpow_neg_one u]
      have hexp : Real.exp (-c) * Real.exp (-(u - (c / 2) / u) ^ 2) =
          Real.exp (-u ^ 2) * Real.exp (-c ^ 2 / (4 * u ^ 2)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        field_simp [hu_pos.ne']
        ring
      calc 2 * u * (u⁻¹ * Real.exp (-u ^ 2) * Real.exp (-c ^ 2 / (4 * u ^ 2)))
          = 2 * (Real.exp (-u ^ 2) * Real.exp (-c ^ 2 / (4 * u ^ 2))) := by
            rw [mul_assoc, mul_assoc]; field_simp [hu_pos.ne']
        _ = 2 * Real.exp (-c) * Real.exp (-(u - (c / 2) / u) ^ 2) := by rw [← hexp]; ring
    rw [hch, hcongr, MeasureTheory.integral_const_mul, integral_exp_neg_sq_sub_div_sq ha]
    field_simp [hpi]

private lemma integrableOn_rpow_neg_half_exp_neg :
    MeasureTheory.IntegrableOn (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ)) * Real.exp (-t)) (Set.Ioi 0) := by
  have hbase : MeasureTheory.IntegrableOn
      (fun t : ℝ ↦ Real.exp (-t) * t ^ ((1 / 2 : ℝ) - 1)) (Set.Ioi 0) :=
    Real.GammaIntegral_convergent (s := (1 / 2 : ℝ)) (by norm_num)
  refine hbase.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, mul_comm]

/-- For any real inner-product space `E` (including `EuclideanSpace ℝ (Fin d)`),
`temporalDistanceKernel C alpha` is a positive-semidefinite kernel whenever `0 ≤ C` and
`0 ≤ alpha`. -/
theorem isPsdKernel_temporalDistance {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C alpha : ℝ} (hC : 0 ≤ C) (halpha : 0 ≤ alpha) :
    RKHS.IsPsdKernel (temporalDistanceKernel (E := E) C alpha) := by
  rw [RKHS.isPsdKernel_iff]
  refine ⟨temporalDistanceKernel_symm C alpha, fun N x ↦ ?_⟩
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; simp [RKHS.gramMatrix_apply, temporalDistanceKernel_symm], fun v ↦ ?_⟩
  rcases eq_or_lt_of_le halpha with rfl | halpha_pos
  · have hval : star v ⬝ᵥ (RKHS.gramMatrix (temporalDistanceKernel C 0) x).mulVec v =
        C * (∑ i : Fin N, v i) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, RKHS.gramMatrix_apply,
        temporalDistanceKernel_def, neg_zero, zero_mul, Real.exp_zero, mul_one,
        ← Finset.mul_sum, ← Finset.sum_mul, sq]
      ring
    rw [hval]
    exact mul_nonneg hC (sq_nonneg _)
  · have hint_term (i j : Fin N) :
        MeasureTheory.IntegrableOn
          (fun t : ℝ ↦ v i * (v j * (t ^ (-(1 / 2 : ℝ)) * Real.exp (-t) *
            Real.exp (-(alpha * ‖x i - x j‖) ^ 2 / (4 * t))))) (Set.Ioi 0) := by
      have hmeas : MeasureTheory.AEStronglyMeasurable
          (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ)) * Real.exp (-t) *
            Real.exp (-(alpha * ‖x i - x j‖) ^ 2 / (4 * t)))
          (MeasureTheory.volume.restrict (Set.Ioi 0)) :=
        ((measurable_id.pow_const _).mul (Real.continuous_exp.measurable.comp measurable_neg)).mul
          (Real.continuous_exp.measurable.comp
            (measurable_const.div (measurable_const.mul measurable_id))) |>.aestronglyMeasurable
      have hint_base : MeasureTheory.IntegrableOn
          (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ)) * Real.exp (-t) *
            Real.exp (-(alpha * ‖x i - x j‖) ^ 2 / (4 * t))) (Set.Ioi 0) := by
        refine integrableOn_rpow_neg_half_exp_neg.mono' hmeas ?_
        filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
        have ht_pos : 0 < t := ht
        rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg ht_pos.le _)
          (Real.exp_pos _).le) (Real.exp_pos _).le)]
        exact mul_le_of_le_one_right
          (mul_nonneg (Real.rpow_nonneg ht_pos.le _) (Real.exp_pos _).le)
          (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
            (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
      exact (hint_base.const_mul (v j)).const_mul (v i)
    have hquad : star v ⬝ᵥ (RKHS.gramMatrix (temporalDistanceKernel C alpha) x).mulVec v =
        C * (Real.sqrt Real.pi)⁻¹ *
          ∫ t : ℝ in Set.Ioi 0, t ^ (-(1 / 2 : ℝ)) * Real.exp (-t) *
            (star v ⬝ᵥ
              (RKHS.gramMatrix (RKHS.gaussianKernel (2 * Real.sqrt t / alpha)) x).mulVec v) := by
      have hcongr :
          ∫ t : ℝ in Set.Ioi 0, t ^ (-(1 / 2 : ℝ)) * Real.exp (-t) *
              (star v ⬝ᵥ
                (RKHS.gramMatrix (RKHS.gaussianKernel (2 * Real.sqrt t / alpha)) x).mulVec v) =
            ∫ t : ℝ in Set.Ioi 0, ∑ i : Fin N, ∑ j : Fin N,
              v i * (v j * (t ^ (-(1 / 2 : ℝ)) * Real.exp (-t) *
                Real.exp (-(alpha * ‖x i - x j‖) ^ 2 / (4 * t)))) := by
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
        have ht_pos : 0 < t := ht
        have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht_pos.le
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, RKHS.gramMatrix_apply,
          RKHS.gaussianKernel_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        have hexp : -(1 / (2 * Real.sqrt t / alpha) ^ 2) * ‖x i - x j‖ ^ 2 =
            -(alpha * ‖x i - x j‖) ^ 2 / (4 * t) := by
          rw [div_pow, mul_pow, hsq]
          field_simp [halpha_pos.ne', ht_pos.ne']
          ring
        rw [hexp]
        ring
      have hint_sum (i : Fin N) (s : Finset (Fin N)) : MeasureTheory.IntegrableOn
          (fun t : ℝ ↦ ∑ j ∈ s, v i * (v j * (t ^ (-(1 / 2 : ℝ)) * Real.exp (-t) *
            Real.exp (-(alpha * ‖x i - x j‖) ^ 2 / (4 * t))))) (Set.Ioi 0) := by
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          convert (hint_term i a).add ih using 1
          ext t
          exact Finset.sum_insert ha
      rw [hcongr, MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦ hint_sum i Finset.univ,
        Finset.sum_congr rfl fun i _ ↦
          MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦ hint_term i j]
      simp_rw [MeasureTheory.integral_const_mul]
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, RKHS.gramMatrix_apply,
        temporalDistanceKernel_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show -alpha * ‖x i - x j‖ = -(alpha * ‖x i - x j‖) by ring,
        exp_neg_eq_integral_rpow_gaussian (mul_nonneg halpha_pos.le (norm_nonneg _))]
      ring
    rw [hquad]
    refine mul_nonneg (mul_nonneg hC (inv_nonneg.mpr (Real.sqrt_nonneg _))) ?_
    refine MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun t ht ↦ ?_
    have hq : 0 ≤ star v ⬝ᵥ
        (RKHS.gramMatrix (RKHS.gaussianKernel (2 * Real.sqrt t / alpha)) x).mulVec v :=
      ((RKHS.isPsdKernel_iff.mp (RKHS.isPsdKernel_gaussianKernel (E := E)
        (2 * Real.sqrt t / alpha))).2 N x).dotProduct_mulVec_nonneg v
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le) hq

/-- Positive semidefiniteness of the complex scalar kernel matrix of `temporalDistanceKernel` on any
real inner-product space `E` (including `EuclideanSpace ℝ (Fin d)`). -/
theorem posSemidef_scalarKernelMatrix_temporalDistance {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {C alpha : ℝ} (hC : 0 ≤ C) (halpha : 0 ≤ alpha) :
    (RKHS.scalarKernelMatrix
      (fun x₁ x₂ : E ↦ (temporalDistanceKernel C alpha x₁ x₂ : ℂ))).PosSemidef := by
  rw [RKHS.posSemidef_scalarKernelMatrix_iff]
  refine ⟨?_, fun f ↦ ?_⟩
  · ext x₁ x₂
    simp [Matrix.conjTranspose_apply, Complex.conj_ofReal, temporalDistanceKernel_symm]
  · let e := (Fintype.equivFin f.support).symm
    let N : ℕ := Fintype.card f.support
    let z : Fin N → E := fun i ↦ (e i).1
    let re_v : Fin N → ℝ := fun i ↦ (f (z i)).re
    let im_v : Fin N → ℝ := fun i ↦ (f (z i)).im
    have hpsd :=
      (RKHS.isPsdKernel_iff.mp (isPsdKernel_temporalDistance (E := E) hC halpha)).2 N z
    have hre_nn :
        0 ≤ star re_v ⬝ᵥ (RKHS.gramMatrix (temporalDistanceKernel C alpha) z).mulVec re_v :=
      hpsd.dotProduct_mulVec_nonneg re_v
    have him_nn :
        0 ≤ star im_v ⬝ᵥ (RKHS.gramMatrix (temporalDistanceKernel C alpha) z).mulVec im_v :=
      hpsd.dotProduct_mulVec_nonneg im_v
    have hsum_eq : (f.sum fun x₁ c₁ ↦ f.sum fun x₂ c₂ ↦
          star c₁ * (Matrix.of (fun u v : E ↦ (temporalDistanceKernel C alpha u v : ℂ)) x₁ x₂) *
            c₂) =
        (((star re_v ⬝ᵥ (RKHS.gramMatrix (temporalDistanceKernel C alpha) z).mulVec re_v) +
          (star im_v ⬝ᵥ
            (RKHS.gramMatrix (temporalDistanceKernel C alpha) z).mulVec im_v) : ℝ) : ℂ) := by
      simp only [Finsupp.sum, Matrix.of_apply]
      have hre_expand :
          star re_v ⬝ᵥ (RKHS.gramMatrix (temporalDistanceKernel C alpha) z).mulVec re_v =
            ∑ i : Fin N, ∑ j : Fin N,
              re_v i * temporalDistanceKernel C alpha (z i) (z j) * re_v j := by
        simp [dotProduct, Matrix.mulVec, RKHS.gramMatrix_apply, Finset.mul_sum, mul_assoc]
      have him_expand :
          star im_v ⬝ᵥ (RKHS.gramMatrix (temporalDistanceKernel C alpha) z).mulVec im_v =
            ∑ i : Fin N, ∑ j : Fin N,
              im_v i * temporalDistanceKernel C alpha (z i) (z j) * im_v j := by
        simp [dotProduct, Matrix.mulVec, RKHS.gramMatrix_apply, Finset.mul_sum, mul_assoc]
      have hfin_sum : (∑ x₁ ∈ f.support, ∑ x₂ ∈ f.support,
            star (f x₁) * (temporalDistanceKernel C alpha x₁ x₂ : ℂ) * f x₂) =
          ∑ i : Fin N, ∑ j : Fin N,
            star (f (z i)) * (temporalDistanceKernel C alpha (z i) (z j) : ℂ) * f (z j) := by
        have hstep : ∀ g : E → ℂ, ∑ x ∈ f.support, g x = ∑ i : Fin N, g (z i) := fun g ↦ by
          rw [← Finset.sum_coe_sort f.support (fun x ↦ g x)]
          exact (Fintype.sum_equiv e (fun i ↦ g (e i).1)
            (fun x : f.support ↦ g x.1) fun _ ↦ rfl).symm
        rw [hstep]
        refine Finset.sum_congr rfl fun i _ ↦ hstep _
      rw [hfin_sum, hre_expand, him_expand]
      have hcross : (∑ i : Fin N, ∑ j : Fin N,
          (re_v i * im_v j - im_v i * re_v j) *
            temporalDistanceKernel C alpha (z i) (z j)) = 0 := by
        simp_rw [sub_mul, Finset.sum_sub_distrib]
        have hswap : (∑ i : Fin N, ∑ j : Fin N,
              im_v i * re_v j * temporalDistanceKernel C alpha (z i) (z j)) =
            ∑ i : Fin N, ∑ j : Fin N,
              re_v i * im_v j * temporalDistanceKernel C alpha (z i) (z j) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [temporalDistanceKernel_symm]; ring
        rw [hswap, sub_self]
      have hterm : ∀ i j : Fin N,
          star (f (z i)) * (temporalDistanceKernel C alpha (z i) (z j) : ℂ) * f (z j) =
            ((re_v i * temporalDistanceKernel C alpha (z i) (z j) * re_v j +
              im_v i * temporalDistanceKernel C alpha (z i) (z j) * im_v j : ℝ) : ℂ) +
              Complex.I * (((re_v i * im_v j - im_v i * re_v j) *
                temporalDistanceKernel C alpha (z i) (z j) : ℝ) : ℂ) := fun i j ↦ by
        apply Complex.ext
        · simp [re_v, im_v, Complex.mul_re, Complex.mul_im]
        · simp [re_v, im_v, Complex.mul_re, Complex.mul_im]; ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Complex.ofReal_sum, hcross,
        Complex.ofReal_zero, mul_zero, add_zero]
      push_cast
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]
    rw [hsum_eq, Complex.zero_le_real]
    exact add_nonneg hre_nn him_nn

/-- Real `N × N` temporal distance Gram matrix for feature vectors `x : Fin N → E` in any
seminormed additive commutative group `E` (including `EuclideanSpace ℝ (Fin d)`). -/
@[expose] noncomputable def temporalDistanceMetricGramMatrix {N : ℕ} {E : Type*}
    [SeminormedAddCommGroup E] (C alpha : ℝ) (x : Fin N → E) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ temporalDistanceKernel C alpha (x i) (x j)

/-- The `N × N` temporal distance Gram matrix on any real inner-product space `E` (including
`EuclideanSpace ℝ (Fin d)`) is positive semidefinite for `0 ≤ C`, `0 ≤ alpha`. -/
theorem posSemidef_temporalDistanceMetricGramMatrix {N : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {C alpha : ℝ} (hC : 0 ≤ C) (halpha : 0 ≤ alpha) (x : Fin N → E) :
    (temporalDistanceMetricGramMatrix C alpha x).PosSemidef := by
  convert (RKHS.isPsdKernel_iff.mp (isPsdKernel_temporalDistance (E := E) hC halpha)).2 N x
  ext i j
  simp [temporalDistanceMetricGramMatrix, RKHS.gramMatrix_apply]

/-! ### Section 2: Patient Graph and temporal DAG properties -/

/-- A patient graph over `n` clinical events with label type `Label`: a directed acyclic graph
with timestamps `time` that are nondecreasing along directed edges. -/
@[ext] structure PatientGraph (n : ℕ) (Label : Type*) where
  /-- Directed adjacency relation on the `n` clinical event vertices. -/
  adj : Digraph (Fin n)
  /-- Clinical event code or label associated with each vertex. -/
  event : Fin n → Label
  /-- Timestamp of each clinical event. -/
  time : Fin n → ℝ
  /-- Timestamps are nondecreasing along every directed edge. -/
  time_le_of_adj : ∀ ⦃i j : Fin n⦄, adj.Adj i j → time i ≤ time j
  /-- Acyclicity: no directed edge `(i, j)` admits a directed walk from `j` back to `i`. -/
  acyclic : ∀ ⦃i j : Fin n⦄, adj.Adj i j → ¬ Relation.ReflTransGen adj.Adj j i

namespace PatientGraph
variable {n : ℕ} {Label : Type*}

private lemma le_of_reflTransGen_rel (r : Fin n → Fin n → Prop) (f : Fin n → ℝ)
    (hf : ∀ ⦃a b⦄, r a b → f a ≤ f b) {a b : Fin n} (h : Relation.ReflTransGen r a b) :
    f a ≤ f b := by
  induction h with
  | refl => exact le_rfl
  | tail _ hstep ih => exact le_trans ih (hf hstep)

/-- No vertex in a patient graph has a self-loop. -/
theorem irrefl (pg : PatientGraph n Label) (i : Fin n) : ¬ pg.adj.Adj i i :=
  fun h ↦ pg.acyclic h Relation.ReflTransGen.refl

/-- Timestamps are nondecreasing along any directed walk in a patient graph. -/
theorem time_le_of_reflTransGen (pg : PatientGraph n Label) {i j : Fin n}
    (h : Relation.ReflTransGen pg.adj.Adj i j) : pg.time i ≤ pg.time j :=
  le_of_reflTransGen_rel pg.adj.Adj pg.time pg.time_le_of_adj h

/-- Any digraph equipped with strictly increasing timestamps along directed edges is acyclic. -/
theorem acyclic_of_strict_time (adj : Digraph (Fin n)) (time : Fin n → ℝ)
    (hstrict : ∀ ⦃i j : Fin n⦄, adj.Adj i j → time i < time j) ⦃i j : Fin n⦄ (hij : adj.Adj i j) :
    ¬ Relation.ReflTransGen adj.Adj j i :=
  fun hreach ↦ not_le_of_gt (hstrict hij)
    (le_of_reflTransGen_rel adj.Adj time (fun _ _ h ↦ (hstrict h).le) hreach)

/-- Edge weight $W_{ij} = t_j - t_i$ measuring the elapsed time between event `i` and event `j`. -/
@[expose] def edgeWeight (pg : PatientGraph n Label) (i j : Fin n) : ℝ := pg.time j - pg.time i

/-- Definitional equation for `PatientGraph.edgeWeight`. -/
theorem edgeWeight_def (pg : PatientGraph n Label) (i j : Fin n) :
    pg.edgeWeight i j = pg.time j - pg.time i := rfl

/-- The self-edge weight at any vertex is `0`. -/
@[simp, grind =] theorem edgeWeight_self (pg : PatientGraph n Label) (i : Fin n) :
    pg.edgeWeight i i = 0 := sub_self (pg.time i)

/-- Every directed edge in a patient graph has nonnegative weight. -/
theorem edgeWeight_nonneg (pg : PatientGraph n Label) {i j : Fin n} (h : pg.adj.Adj i j) :
    0 ≤ pg.edgeWeight i j := sub_nonneg.mpr (pg.time_le_of_adj h)

/-- Edge weights are additive across consecutive triples of vertices. -/
theorem edgeWeight_add_eq (pg : PatientGraph n Label) (i j k : Fin n) :
    pg.edgeWeight i j + pg.edgeWeight j k = pg.edgeWeight i k := by
  rw [edgeWeight_def, edgeWeight_def, edgeWeight_def]; ring

section OfEventTimesAPI
variable (event : Fin n → Label) (time : Fin n → ℝ) (hmono : Monotone time)

/-- Canonical sequential `PatientGraph n Label` associated with `n` clinical events `event` at
nondecreasing timestamps `time` (`Monotone time`), connecting consecutive events `(i, i + 1)`. -/
@[expose] def ofEventTimes : PatientGraph n Label where
  adj := { Adj := fun i j ↦ j.1 = i.1 + 1 }
  event := event
  time := time
  time_le_of_adj := fun {_ _} hij ↦ hmono (Fin.le_def.mpr (Nat.le_of_lt (by omega)))
  acyclic := acyclic_of_strict_time _ (fun k : Fin n ↦ (k.1 : ℝ))
    fun {_ _} hij ↦ Nat.cast_lt.mpr (by omega)

/-- Vertex event labels of `ofEventTimes`. -/
@[simp, grind =] theorem ofEventTimes_event (i : Fin n) :
    (ofEventTimes event time hmono).event i = event i := rfl

/-- Vertex timestamps of `ofEventTimes`. -/
@[simp, grind =] theorem ofEventTimes_time (i : Fin n) :
    (ofEventTimes event time hmono).time i = time i := rfl

/-- Directed adjacency in `ofEventTimes` connects consecutive event indices `j.1 = i.1 + 1`. -/
@[simp, grind =] theorem ofEventTimes_adj (i j : Fin n) :
    (ofEventTimes event time hmono).adj.Adj i j ↔ j.1 = i.1 + 1 := Iff.rfl

/-- Edge weight in `ofEventTimes` equals the elapsed time interval `time j - time i`. -/
@[simp, grind =] theorem ofEventTimes_edgeWeight (i j : Fin n) :
    (ofEventTimes event time hmono).edgeWeight i j = time j - time i := rfl

/-- Every consecutive pair `(i, i + 1)` forms a directed edge in `ofEventTimes`. -/
theorem ofEventTimes_adj_succ (i : Fin n) (hi : i.1 + 1 < n) :
    (ofEventTimes event time hmono).adj.Adj i ⟨i.1 + 1, hi⟩ := rfl

/-- Consecutive edge `(i, i + 1)` in `ofEventTimes` has temporal weight `time (i + 1) - time i`. -/
theorem ofEventTimes_edgeWeight_succ (i : Fin n) (hi : i.1 + 1 < n) :
    (ofEventTimes event time hmono).edgeWeight i ⟨i.1 + 1, hi⟩ = time ⟨i.1 + 1, hi⟩ - time i := rfl
end OfEventTimesAPI

/-- Total temporal weight along a directed walk `TauCeti.ArrowWalk pg.adj.AdjHom i j`. -/
@[expose] def walkWeight (pg : PatientGraph n Label) {i : Fin n} :
    ∀ {j : Fin n}, TauCeti.ArrowWalk pg.adj.AdjHom i j → ℝ
  | _, @Quiver.Path.nil _ .(_) _ => 0
  | _, @Quiver.Path.cons _ .(_) _ t x p _ => pg.walkWeight p + pg.edgeWeight t x

/-- The weight of the empty walk is `0`. -/
@[simp, grind =] theorem walkWeight_nil (pg : PatientGraph n Label) (i : Fin n) :
    pg.walkWeight (TauCeti.ArrowWalk.nil (Q := pg.adj.AdjHom) i) = 0 := rfl

/-- Appending an arrow adds its `edgeWeight` to `walkWeight`. -/
@[simp, grind =] theorem walkWeight_cons (pg : PatientGraph n Label) {i t x : Fin n}
    (p : TauCeti.ArrowWalk pg.adj.AdjHom i t) (e : pg.adj.AdjHom t x) :
    pg.walkWeight (TauCeti.ArrowWalk.cons (Q := pg.adj.AdjHom) p e) =
      pg.walkWeight p + pg.edgeWeight t x := rfl

/-- `walkWeight` is additive under walk concatenation. -/
theorem walkWeight_comp (pg : PatientGraph n Label) {i j k : Fin n}
    (p : TauCeti.ArrowWalk pg.adj.AdjHom i j) (q : TauCeti.ArrowWalk pg.adj.AdjHom j k) :
    pg.walkWeight (TauCeti.ArrowWalk.comp p q) = pg.walkWeight p + pg.walkWeight q := by
  induction q with
  | nil =>
    change pg.walkWeight p = pg.walkWeight p +
      pg.walkWeight (TauCeti.ArrowWalk.nil (Q := pg.adj.AdjHom) j)
    rw [walkWeight_nil, add_zero]
  | cons q e ih =>
    change pg.walkWeight (TauCeti.ArrowWalk.cons (Q := pg.adj.AdjHom)
        (TauCeti.ArrowWalk.comp (Q := pg.adj.AdjHom) p q) e) =
      pg.walkWeight p + pg.walkWeight (TauCeti.ArrowWalk.cons (Q := pg.adj.AdjHom) q e)
    rw [walkWeight_cons, ih, walkWeight_cons, add_assoc]

/-- Path-weight telescoping: total walk weight from `i` to `j` equals `pg.time j - pg.time i`. -/
theorem walkWeight_eq_sub (pg : PatientGraph n Label) {i j : Fin n}
    (w : TauCeti.ArrowWalk pg.adj.AdjHom i j) : pg.walkWeight w = pg.time j - pg.time i := by
  induction w with
  | nil => change pg.walkWeight (TauCeti.ArrowWalk.nil (Q := pg.adj.AdjHom) i) = _; simp
  | cons p e ih =>
    change pg.walkWeight (TauCeti.ArrowWalk.cons (Q := pg.adj.AdjHom) p e) = _
    rw [walkWeight_cons, ih, edgeWeight_def]; ring

/-- Every directed walk in a patient graph has nonnegative total weight. -/
theorem walkWeight_nonneg (pg : PatientGraph n Label) {i j : Fin n}
    (w : TauCeti.ArrowWalk pg.adj.AdjHom i j) : 0 ≤ pg.walkWeight w := by
  induction w with
  | nil => change 0 ≤ pg.walkWeight (TauCeti.ArrowWalk.nil (Q := pg.adj.AdjHom) i); simp
  | cons p e ih =>
    change 0 ≤ pg.walkWeight (TauCeti.ArrowWalk.cons (Q := pg.adj.AdjHom) p e)
    rw [walkWeight_cons]; exact add_nonneg ih (pg.edgeWeight_nonneg e.down)

/-- Equivalence between the DAG reachability condition on `D` and absence of directed cycles. -/
theorem acyclic_iff_not_liesOnCycle (D : Digraph (Fin n)) :
    (∀ ⦃i j : Fin n⦄, D.Adj i j → ¬ Relation.ReflTransGen D.Adj j i) ↔
      ∀ ⦃i j : Fin n⦄ (h : D.Adj i j),
        ¬ TauCeti.ArrowWalk.LiesOnCycle (Q := D.AdjHom) (PLift.up h) :=
  ⟨fun h _ _ hij hcyc ↦ h hij ((Digraph.liesOnCycle_adjHom_iff hij).mp hcyc),
    fun h _ _ hij hreach ↦ h hij ((Digraph.liesOnCycle_adjHom_iff hij).mpr hreach)⟩

/-- No directed edge of a `PatientGraph` lies on a directed cycle in `TauCeti.ArrowWalk`. -/
theorem not_liesOnCycle (pg : PatientGraph n Label) ⦃i j : Fin n⦄ (h : pg.adj.Adj i j) :
    ¬ TauCeti.ArrowWalk.LiesOnCycle (Q := pg.adj.AdjHom) (PLift.up h) :=
  (acyclic_iff_not_liesOnCycle pg.adj).mp pg.acyclic h

private lemma augmentDemographic_reach_zero (adj : Digraph (Fin n)) {u : Fin (n + 1)}
    (h : Relation.ReflTransGen (fun x y : Fin (n + 1) ↦
      Fin.cases (Fin.cases False (fun j : Fin n ↦ j.1 = 0))
        (fun i : Fin n ↦ Fin.cases False (fun j : Fin n ↦ adj.Adj i j)) x y) u 0) : u = 0 := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => rfl
  | @head a _ huv _ ih =>
    subst ih; cases a using Fin.cases with | zero => rfl | succ _ => exact False.elim huv

private lemma augmentDemographic_reach_succ (adj : Digraph (Fin n)) {x y : Fin (n + 1)}
    (h : Relation.ReflTransGen (fun u v : Fin (n + 1) ↦
      Fin.cases (Fin.cases False (fun j : Fin n ↦ j.1 = 0))
        (fun i : Fin n ↦ Fin.cases False (fun j : Fin n ↦ adj.Adj i j)) u v) x y) :
    ∀ {i j : Fin n}, x = Fin.succ i → y = Fin.succ j → Relation.ReflTransGen adj.Adj i j := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => intro _ _ hx hy; exact Fin.succ_injective _ (hx.symm.trans hy) ▸ .refl
  | @head _ b huv _ ih =>
    intro _ _ hx hy; subst hx; cases b using Fin.cases with
    | zero => exact False.elim huv | succ _ => exact .head huv (ih rfl hy)

/-- Prepends a demographic root vertex `0` to `pg : PatientGraph n Label`, connected to the first
medical event with edge weight `age ≥ 0`, preserving DAG acyclicity and nonnegative weights. -/
@[expose] def augmentDemographic (pg : PatientGraph n Label) (demoLabel : Label)
    (age : ℝ) (hage : 0 ≤ age) : PatientGraph (n + 1) Label where
  adj := ⟨fun u v ↦ Fin.cases (Fin.cases False (fun j : Fin n ↦ j.1 = 0))
    (fun i : Fin n ↦ Fin.cases False (fun j : Fin n ↦ pg.adj.Adj i j)) u v⟩
  event := Fin.cases demoLabel pg.event
  time := Fin.cases ((if h : 0 < n then pg.time ⟨0, h⟩ else 0) - age) pg.time
  time_le_of_adj := by
    intro u v huv; cases u using Fin.cases with
    | zero =>
      cases v using Fin.cases with
      | zero => exact False.elim huv
      | succ j =>
        have hn : 0 < n := Nat.zero_lt_of_lt j.isLt
        have hj0 : (⟨0, hn⟩ : Fin n) = j := Fin.ext (Eq.symm huv)
        simp only [Fin.cases_zero, Fin.cases_succ]; split_ifs; rw [hj0]; linarith
    | succ _ =>
      cases v using Fin.cases with
      | zero => exact False.elim huv | succ _ => exact pg.time_le_of_adj huv
  acyclic := by
    intro u v huv hreach; cases u using Fin.cases with
    | zero =>
      cases v using Fin.cases with
      | zero => exact huv
      | succ j => exact Fin.succ_ne_zero j (augmentDemographic_reach_zero pg.adj hreach)
    | succ _ =>
      cases v using Fin.cases with
      | zero => exact huv
      | succ _ => exact pg.acyclic huv (augmentDemographic_reach_succ pg.adj hreach rfl rfl)

section AugmentAPI
variable (pg : PatientGraph n Label) (demoLabel : Label) (age : ℝ) (hage : 0 ≤ age)

/-- The prepended demographic vertex carries `demoLabel`. -/
@[simp, grind =] theorem augmentDemographic_event_zero :
    (pg.augmentDemographic demoLabel age hage).event 0 = demoLabel := rfl

/-- Shifted vertices `Fin.succ i` retain their original event labels under `augmentDemographic`. -/
@[simp, grind =] theorem augmentDemographic_event_succ (i : Fin n) :
    (pg.augmentDemographic demoLabel age hage).event (Fin.succ i) = pg.event i := rfl

/-- Shifted vertices `Fin.succ i` retain their original timestamps under `augmentDemographic`. -/
@[simp, grind =] theorem augmentDemographic_time_succ (i : Fin n) :
    (pg.augmentDemographic demoLabel age hage).time (Fin.succ i) = pg.time i := rfl

/-- When `0 < n`, the prepended demographic vertex has timestamp `pg.time ⟨0, hn⟩ - age`. -/
theorem augmentDemographic_time_zero (hn : 0 < n) :
    (pg.augmentDemographic demoLabel age hage).time 0 = pg.time ⟨0, hn⟩ - age := by
  simp [augmentDemographic, hn]

/-- Adjacency out of the demographic root `0` targets only the first event vertex. -/
@[simp, grind =] theorem augmentDemographic_adj_zero_succ (j : Fin n) :
    (pg.augmentDemographic demoLabel age hage).adj.Adj 0 (Fin.succ j) ↔ j.1 = 0 := Iff.rfl

/-- Adjacency between shifted vertices `Fin.succ i` and `Fin.succ j` matches `pg.adj.Adj i j`. -/
@[simp, grind =] theorem augmentDemographic_adj_succ_succ (i j : Fin n) :
    (pg.augmentDemographic demoLabel age hage).adj.Adj (Fin.succ i) (Fin.succ j) ↔
      pg.adj.Adj i j := Iff.rfl

/-- No edge enters the demographic root vertex `0`. -/
@[simp] theorem augmentDemographic_not_adj_zero (u : Fin (n + 1)) :
    ¬ (pg.augmentDemographic demoLabel age hage).adj.Adj u 0 := by
  cases u using Fin.cases <;> exact id

/-- The edge from the demographic node `0` to the first medical event has weight `age`. -/
theorem augmentDemographic_edgeWeight_zero_first (hn : 0 < n) :
    (pg.augmentDemographic demoLabel age hage).edgeWeight 0 (Fin.succ ⟨0, hn⟩) = age := by
  rw [edgeWeight_def, augmentDemographic_time_succ,
    augmentDemographic_time_zero pg demoLabel age hage hn]; ring

/-- Edge weights between shifted vertices are preserved by `augmentDemographic`. -/
theorem augmentDemographic_edgeWeight_succ (i j : Fin n) :
    (pg.augmentDemographic demoLabel age hage).edgeWeight (Fin.succ i) (Fin.succ j) =
      pg.edgeWeight i j := rfl
end AugmentAPI

end PatientGraph

end Papers.arxiv_2102_02446
