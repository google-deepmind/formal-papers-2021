module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anatoli Torokhti, "Interpolation Estimator
   for Infinite Sets of Random Vectors", arXiv:2111.02141 (v1),
   https://arxiv.org/abs/2111.02141. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Moments.VectorFiltering.CrossMoment
public import PaperLib.Probability.Moments.VectorFiltering.WienerProjection
public import Mathlib.MeasureTheory.Measure.Prod

import Mathlib.Analysis.Convex.Topology
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Interpolation Filter Model and Problem Formulation

This module formalizes the mathematical setup and problem formulation for interpolation filtering
of random vectors from Sections 1.2 and 1.3 of Anatoli Torokhti, "Interpolation Estimator for
Infinite Sets of Random Vectors" (`arXiv:2111.02141v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2111_02141.lp_norm_sq_eq_integral`,
  `Papers.arxiv_2111_02141.lp_norm_sq_eq_sum_integral`: squared `L²` norm identities
  `‖x‖ ^ 2 = ∫ ω, ‖x ω‖ ^ 2 ∂μ = ∑ i, ∫ ω, (x ω i) ^ 2 ∂μ`.
- `Papers.arxiv_2111_02141.HasZeroMean`, `Papers.arxiv_2111_02141.crossMomentBilin`,
  `Papers.arxiv_2111_02141.norm_crossMoment_le`,
  `Papers.arxiv_2111_02141.crossCovariance`,
  `Papers.arxiv_2111_02141.crossCovariance_eq_crossMoment`: zero-mean predicate, bilinear
  cross-moment operator, Frobenius norm bound, and equivalence with centered cross-covariance.
- `Papers.arxiv_2111_02141.interpolationFilter`,
  `Papers.arxiv_2111_02141.interpolationFilter_def`,
  `Papers.arxiv_2111_02141.interpolationFilter_zero_gain`: `p`-th order interpolation filter
  `F_{(p)}(y) = ∑ j, applyMatrixLp μ (T j) (R j (Q j y))`.
- `Papers.arxiv_2111_02141.SatisfiesInterpolationCond`,
  `Papers.arxiv_2111_02141.satisfiesInterpolationCond_def`,
  `Papers.arxiv_2111_02141.satisfiesInterpolationCond_iff`,
  `Papers.arxiv_2111_02141.crossMoment_interpolationFilter_eq_iff`: interpolation conditions
  `∑ j, T j * crossMoment μ (wjk j k) (wjk k k) = crossMoment μ (xSample k) (wjk k k)`.
- `Papers.arxiv_2111_02141.stackedSignalsLp`,
  `Papers.arxiv_2111_02141.norm_sq_sub_stackedSignalsLp_eq_iff`,
  `Papers.arxiv_2111_02141.recognizerFilter`,
  `Papers.arxiv_2111_02141.not_continuous_recognizer_of_ne`: stacked block-signal normal
  equation versus `p` sub-filters with recognizer index selection.
- `Papers.arxiv_2111_02141.paramLpNormSq`,
  `Papers.arxiv_2111_02141.paramLpNormSq_eq_double_integral`,
  `Papers.arxiv_2111_02141.setIntegral_prod_norm_sq`: parameterized `L²` norm over `C ⊆ Fin q → ℝ`
  and product-space Tonelli identity.

## Source correspondence

- `interpolation_filter_signal_process_rev.tex`:
  - Section 1.2.1: `lp_norm_sq_eq_integral`, `HasZeroMean`, `crossMomentBilin`,
    `norm_crossMoment_le`, `crossCovariance`, `crossCovariance_eq_crossMoment`.
  - Section 1.2.4 (Definition 1, Eqs. (7)–(8)):
    `interpolationFilter`, `SatisfiesInterpolationCond`, `crossMoment_interpolationFilter_eq_iff`.
  - Section 1.3 (Remark 1): `stackedSignalsLp`,
    `norm_sq_sub_stackedSignalsLp_eq_iff`, `recognizerFilter`,
    `exists_recognizer_on_injective_samples`, `not_continuous_recognizer_of_ne`.
  - Section 1.3 (Remark 2): `paramLpNormSq`, `paramLpNormSqSubtype`,
    `paramLpNormSq_eq_double_integral`, `ennreal_setLIntegral_prod_norm_sq`,
    `setIntegral_prod_norm_sq`.

## Formalization Notes

None in Sections 1.2–1.3.
-/

public section

noncomputable section

open Filter MeasureTheory PaperLib.ProbabilityTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal InnerProductSpace Matrix MatrixOrder Matrix.Norms.Frobenius

namespace Papers.arxiv_2111_02141

local instance instNonUnitalCFCMatrixRealFM (n : Type*) [Fintype n] :
    NonUnitalContinuousFunctionalCalculus ℝ (Matrix n n ℝ) IsSelfAdjoint := by
  classical
  infer_instance

/-! ### `L²` vector norms, zero-mean signals, and cross-covariance -/

section VectorMoments

variable {Ω m n : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [Fintype m] [Fintype n]

private def coordProjCLM (k : Type*) (i : k) : EuclideanSpace ℝ k →L[ℝ] ℝ :=
  EuclideanSpace.proj i

private lemma memLp_coordProj (x : Lp (EuclideanSpace ℝ m) 2 μ) (i : m) :
    MemLp (fun ω ↦ x ω i) 2 μ := by
  have hmem := Lp.memLp ((coordProjCLM m i).compLpL 2 μ x)
  have hae : (fun ω ↦ ((coordProjCLM m i).compLpL 2 μ x) ω) =ᵐ[μ] (fun ω ↦ x ω i) := by
    filter_upwards [(coordProjCLM m i).coeFn_compLpL x] with ω hω
    simpa [coordProjCLM] using hω
  exact hmem.ae_eq hae

private lemma integrable_coordProj_mul (x : Lp (EuclideanSpace ℝ m) 2 μ)
    (y : Lp (EuclideanSpace ℝ n) 2 μ) (i : m) (j : n) :
    Integrable (fun ω ↦ x ω i * y ω j) μ :=
  (memLp_coordProj μ x i).integrable_mul (memLp_coordProj μ y j)

/-- The squared `L²` norm of `x : Lp (EuclideanSpace ℝ m) 2 μ` equals the integral of the
pointwise squared Euclidean norm `∫ ω, ‖x ω‖ ^ 2 ∂μ`. -/
theorem lp_norm_sq_eq_integral (x : Lp (EuclideanSpace ℝ m) 2 μ) :
    ‖x‖ ^ 2 = ∫ ω, ‖x ω‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  exact real_inner_self_eq_norm_sq (x ω)

/-- The squared `L²` norm of `x : Lp (EuclideanSpace ℝ m) 2 μ` equals the sum of coordinate
second moments `∑ i : m, ∫ ω, (x ω i) ^ 2 ∂μ`. -/
theorem lp_norm_sq_eq_sum_integral (x : Lp (EuclideanSpace ℝ m) 2 μ) :
    ‖x‖ ^ 2 = ∑ i : m, ∫ ω, (x ω i) ^ 2 ∂μ := by
  rw [norm_sq_eq_trace_crossMoment]
  simp only [Matrix.trace, Matrix.diag, crossMoment_apply, sq]

/-- A square-integrable random vector `x : Lp (EuclideanSpace ℝ m) 2 μ` has zero mean when its
Bochner expectation vanishes: `∫ ω, x ω ∂μ = 0`. -/
@[expose]
def HasZeroMean (x : Lp (EuclideanSpace ℝ m) 2 μ) : Prop :=
  ∫ ω, x ω ∂μ = 0

/-- Definitional characterization of `HasZeroMean`. -/
theorem hasZeroMean_def (x : Lp (EuclideanSpace ℝ m) 2 μ) :
    HasZeroMean μ x ↔ ∫ ω, x ω ∂μ = 0 := Iff.rfl

/-- Simp characterization of `HasZeroMean`. -/
@[simp, grind =]
theorem hasZeroMean_iff (x : Lp (EuclideanSpace ℝ m) 2 μ) :
    HasZeroMean μ x ↔ ∫ ω, x ω ∂μ = 0 := Iff.rfl

/-- The zero `L²` random vector has zero mean. -/
theorem hasZeroMean_zero :
    HasZeroMean μ (0 : Lp (EuclideanSpace ℝ m) 2 μ) := by
  rw [hasZeroMean_iff]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ m) 2 μ] with ω hω
  exact hω

/-- Over a finite measure space, a zero-mean `L²` vector has zero expectation in every
coordinate. -/
theorem integral_coord_eq_zero_of_hasZeroMean [IsFiniteMeasure μ]
    {x : Lp (EuclideanSpace ℝ m) 2 μ} (hx : HasZeroMean μ x) (i : m) :
    ∫ ω, x ω i ∂μ = 0 := by
  have hint : Integrable (fun ω ↦ x ω) μ := MemLp.integrable one_le_two (Lp.memLp x)
  have hcomm := (coordProjCLM m i).integral_comp_comm hint
  change ∫ ω, x ω i ∂μ = (∫ ω, x ω ∂μ) i at hcomm
  have hzero : (0 : EuclideanSpace ℝ m) i = 0 := rfl
  rw [hcomm, (hasZeroMean_iff μ x).mp hx, hzero]

/-- Over a probability measure space, centering `x` by its mean produces a zero-mean `L²` vector.
-/
theorem hasZeroMean_sub_const [IsProbabilityMeasure μ] (x : Lp (EuclideanSpace ℝ m) 2 μ) :
    HasZeroMean μ (x - Lp.const 2 μ (∫ ω, x ω ∂μ)) := by
  rw [hasZeroMean_iff]
  have hintx : Integrable (fun ω ↦ x ω) μ := MemLp.integrable one_le_two (Lp.memLp x)
  have hintc : Integrable (fun _ : Ω ↦ ∫ ω, x ω ∂μ) μ := integrable_const _
  have hcongr : ∫ ω, (x - Lp.const 2 μ (∫ ω', x ω' ∂μ)) ω ∂μ =
      ∫ ω, (x ω - ∫ ω', x ω' ∂μ) ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub x (Lp.const 2 μ (∫ ω', x ω' ∂μ)),
      Lp.coeFn_const 2 μ (∫ ω', x ω' ∂μ)] with ω hsub hc
    rw [hsub]
    have hc' : (Lp.const 2 μ (∫ ω', x ω' ∂μ)) ω = ∫ ω', x ω' ∂μ := hc
    change x ω - (Lp.const 2 μ (∫ ω', x ω' ∂μ)) ω = x ω - ∫ ω', x ω' ∂μ
    rw [hc']
  rw [hcongr, integral_sub hintx hintc, integral_const, probReal_univ, one_smul, sub_self]

/-- Over a finite measure space, applying a deterministic matrix operator preserves zero mean. -/
theorem hasZeroMean_applyMatrixLp [IsFiniteMeasure μ] (M : Matrix m n ℝ)
    {y : Lp (EuclideanSpace ℝ n) 2 μ} (hy : HasZeroMean μ y) :
    HasZeroMean μ (applyMatrixLp μ M y) := by
  rw [hasZeroMean_iff]
  ext i
  have hint : Integrable (fun ω ↦ applyMatrixLp μ M y ω) μ :=
    MemLp.integrable one_le_two (Lp.memLp (applyMatrixLp μ M y))
  have hcomm := (coordProjCLM m i).integral_comp_comm hint
  change ∫ ω, (applyMatrixLp μ M y) ω i ∂μ = (∫ ω, applyMatrixLp μ M y ω ∂μ) i at hcomm
  have hzero : (0 : EuclideanSpace ℝ m) i = 0 := rfl
  rw [hzero, ← hcomm]
  have hcongr : ∫ ω, (applyMatrixLp μ M y) ω i ∂μ =
      ∫ ω, ∑ j : n, M i j * y ω j ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [applyMatrixLp_apply_ae μ M y] with ω hω
    exact hω i
  rw [hcongr]
  have hintsum : ∀ s : Finset n, Integrable (fun ω ↦ ∑ j ∈ s, M i j * y ω j) μ := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact ((MemLp.integrable one_le_two (memLp_coordProj μ y a)).const_mul (M i a)).add ih
  have hswap : ∀ s : Finset n,
      ∫ ω, (∑ j ∈ s, M i j * y ω j) ∂μ = ∑ j ∈ s, ∫ ω, M i j * y ω j ∂μ := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        rw [integral_add ((MemLp.integrable one_le_two (memLp_coordProj μ y a)).const_mul (M i a))
          (hintsum s), ih]
  rw [hswap Finset.univ]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [integral_const_mul, integral_coord_eq_zero_of_hasZeroMean μ hy j, mul_zero]

/-- Bilinear map packaging `(x, y) ↦ crossMoment μ x y`. -/
@[expose]
def crossMomentBilin :
    Lp (EuclideanSpace ℝ m) 2 μ →ₗ[ℝ] Lp (EuclideanSpace ℝ n) 2 μ →ₗ[ℝ] Matrix m n ℝ where
  toFun x :=
    { toFun := fun y ↦ crossMoment μ x y
      map_add' := fun y₁ y₂ ↦ crossMoment_add_right μ x y₁ y₂
      map_smul' := fun c y ↦ crossMoment_smul_right μ c x y }
  map_add' x₁ x₂ := by
    ext y i j
    simp [crossMoment_add_left]
  map_smul' c x := by
    ext y i j
    simp [crossMoment_smul_left]

/-- Evaluation of `crossMomentBilin`. -/
@[simp, grind =]
theorem crossMomentBilin_apply (x : Lp (EuclideanSpace ℝ m) 2 μ)
    (y : Lp (EuclideanSpace ℝ n) 2 μ) :
    crossMomentBilin μ x y = crossMoment μ x y := rfl

/-- Frobenius norm bound `‖crossMoment μ x y‖ ≤ ‖x‖ * ‖y‖`. -/
theorem norm_crossMoment_le (x : Lp (EuclideanSpace ℝ m) 2 μ)
    (y : Lp (EuclideanSpace ℝ n) 2 μ) :
    ‖crossMoment μ x y‖ ≤ ‖x‖ * ‖y‖ := by
  have hsq : ‖crossMoment μ x y‖ ^ 2 ≤ (‖x‖ * ‖y‖) ^ 2 := by
    rw [mul_pow]
    exact frobenius_norm_sq_crossMoment_le μ x y
  exact le_of_sq_le_sq hsq (mul_nonneg (norm_nonneg x) (norm_nonneg y))

/-- Centered cross-covariance matrix of two square-integrable random vectors `x` and `y`. -/
@[expose]
def crossCovariance (x : Lp (EuclideanSpace ℝ m) 2 μ)
    (y : Lp (EuclideanSpace ℝ n) 2 μ) : Matrix m n ℝ :=
  Matrix.of fun i j ↦ ∫ ω, (x ω i - ∫ ω', x ω' i ∂μ) * (y ω j - ∫ ω', y ω' j ∂μ) ∂μ

/-- Definitional entry formula for `crossCovariance`. -/
theorem crossCovariance_def (x : Lp (EuclideanSpace ℝ m) 2 μ)
    (y : Lp (EuclideanSpace ℝ n) 2 μ) :
    crossCovariance μ x y =
      Matrix.of fun i j ↦ ∫ ω, (x ω i - ∫ ω', x ω' i ∂μ) * (y ω j - ∫ ω', y ω' j ∂μ) ∂μ := rfl

/-- Entry evaluation for `crossCovariance`. -/
@[simp, grind =]
theorem crossCovariance_apply (x : Lp (EuclideanSpace ℝ m) 2 μ)
    (y : Lp (EuclideanSpace ℝ n) 2 μ) (i : m) (j : n) :
    crossCovariance μ x y i j =
      ∫ ω, (x ω i - ∫ ω', x ω' i ∂μ) * (y ω j - ∫ ω', y ω' j ∂μ) ∂μ := rfl

/-- When `x` has zero mean over a finite measure space, `crossCovariance μ x y` coincides with
`crossMoment μ x y`. -/
theorem crossCovariance_eq_crossMoment_of_hasZeroMean_left [IsFiniteMeasure μ]
    {x : Lp (EuclideanSpace ℝ m) 2 μ} (hx : HasZeroMean μ x)
    (y : Lp (EuclideanSpace ℝ n) 2 μ) :
    crossCovariance μ x y = crossMoment μ x y := by
  ext i j
  have hmx : ∫ ω', x ω' i ∂μ = 0 := integral_coord_eq_zero_of_hasZeroMean μ hx i
  simp only [crossCovariance_apply, crossMoment_apply, hmx, sub_zero]
  set my : ℝ := ∫ ω', y ω' j ∂μ
  have hint1 : Integrable (fun ω ↦ x ω i * y ω j) μ := integrable_coordProj_mul μ x y i j
  have hint2 : Integrable (fun ω ↦ x ω i * my) μ :=
    (MemLp.integrable one_le_two (memLp_coordProj μ x i)).mul_const my
  have hsub : (fun ω ↦ x ω i * (y ω j - my)) = fun ω ↦ x ω i * y ω j - x ω i * my := by
    ext ω; ring
  rw [hsub, integral_sub hint1 hint2, integral_mul_const, hmx, zero_mul, sub_zero]

/-- When `y` has zero mean over a finite measure space, `crossCovariance μ x y` coincides with
`crossMoment μ x y`. -/
theorem crossCovariance_eq_crossMoment_of_hasZeroMean_right [IsFiniteMeasure μ]
    (x : Lp (EuclideanSpace ℝ m) 2 μ)
    {y : Lp (EuclideanSpace ℝ n) 2 μ} (hy : HasZeroMean μ y) :
    crossCovariance μ x y = crossMoment μ x y := by
  ext i j
  have hmy : ∫ ω', y ω' j ∂μ = 0 := integral_coord_eq_zero_of_hasZeroMean μ hy j
  simp only [crossCovariance_apply, crossMoment_apply, hmy, sub_zero]
  set mx : ℝ := ∫ ω', x ω' i ∂μ
  have hint1 : Integrable (fun ω ↦ x ω i * y ω j) μ := integrable_coordProj_mul μ x y i j
  have hint2 : Integrable (fun ω ↦ mx * y ω j) μ :=
    (MemLp.integrable one_le_two (memLp_coordProj μ y j)).const_mul mx
  have hsub : (fun ω ↦ (x ω i - mx) * y ω j) = fun ω ↦ x ω i * y ω j - mx * y ω j := by
    ext ω; ring
  rw [hsub, integral_sub hint1 hint2, integral_const_mul, hmy, mul_zero, sub_zero]

/-- When both `x` and `y` have zero mean over a finite measure space, their centered
cross-covariance equals `crossMoment μ x y`. -/
theorem crossCovariance_eq_crossMoment [IsFiniteMeasure μ]
    {x : Lp (EuclideanSpace ℝ m) 2 μ} {y : Lp (EuclideanSpace ℝ n) 2 μ}
    (hx : HasZeroMean μ x) (_hy : HasZeroMean μ y) :
    crossCovariance μ x y = crossMoment μ x y :=
  crossCovariance_eq_crossMoment_of_hasZeroMean_left μ hx y

end VectorMoments

/-! ### Interpolation filter structure and interpolation conditions -/

section FilterDefinition

variable {Ω m n : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [Fintype m] [Fintype n]

/-- The `p`-th order interpolation filter `F_{(p)}(y) = ∑ j, applyMatrixLp μ (T j) (R j (Q j y))`
constructed from signal transforms `Q`, orthogonalizing operators `R`, and gain matrices `T`. -/
@[expose]
def interpolationFilter {p : ℕ}
    (Q : Fin p → Lp (EuclideanSpace ℝ n) 2 μ → Lp (EuclideanSpace ℝ n) 2 μ)
    (R : Fin p → (Lp (EuclideanSpace ℝ n) 2 μ →L[ℝ] Lp (EuclideanSpace ℝ n) 2 μ))
    (T : Fin p → Matrix m n ℝ)
    (y : Lp (EuclideanSpace ℝ n) 2 μ) : Lp (EuclideanSpace ℝ m) 2 μ :=
  ∑ j : Fin p, applyMatrixLp μ (T j) (R j (Q j y))

/-- Definitional characterization of `interpolationFilter`. -/
theorem interpolationFilter_def {p : ℕ}
    (Q : Fin p → Lp (EuclideanSpace ℝ n) 2 μ → Lp (EuclideanSpace ℝ n) 2 μ)
    (R : Fin p → (Lp (EuclideanSpace ℝ n) 2 μ →L[ℝ] Lp (EuclideanSpace ℝ n) 2 μ))
    (T : Fin p → Matrix m n ℝ)
    (y : Lp (EuclideanSpace ℝ n) 2 μ) :
    interpolationFilter μ Q R T y = ∑ j : Fin p, applyMatrixLp μ (T j) (R j (Q j y)) := rfl

/-- An interpolation filter with zero gain matrices evaluates to zero. -/
@[simp]
theorem interpolationFilter_zero_gain {p : ℕ}
    (Q : Fin p → Lp (EuclideanSpace ℝ n) 2 μ → Lp (EuclideanSpace ℝ n) 2 μ)
    (R : Fin p → (Lp (EuclideanSpace ℝ n) 2 μ →L[ℝ] Lp (EuclideanSpace ℝ n) 2 μ))
    (y : Lp (EuclideanSpace ℝ n) 2 μ) :
    interpolationFilter μ Q R (0 : Fin p → Matrix m n ℝ) y = 0 := by
  simp only [interpolationFilter, Pi.zero_apply, applyMatrixLp_zero,
    zero_apply, Finset.sum_const_zero]

/-- A zero-order interpolation filter (`p = 0`) evaluates to zero. -/
@[simp]
theorem interpolationFilter_zero_order
    (Q : Fin 0 → Lp (EuclideanSpace ℝ n) 2 μ → Lp (EuclideanSpace ℝ n) 2 μ)
    (R : Fin 0 → (Lp (EuclideanSpace ℝ n) 2 μ →L[ℝ] Lp (EuclideanSpace ℝ n) 2 μ))
    (T : Fin 0 → Matrix m n ℝ)
    (y : Lp (EuclideanSpace ℝ n) 2 μ) :
    interpolationFilter μ Q R T y = 0 := by
  simp [interpolationFilter]

/-- Additivity of `interpolationFilter` in the matrix gain family `T`. -/
theorem interpolationFilter_add_gain {p : ℕ}
    (Q : Fin p → Lp (EuclideanSpace ℝ n) 2 μ → Lp (EuclideanSpace ℝ n) 2 μ)
    (R : Fin p → (Lp (EuclideanSpace ℝ n) 2 μ →L[ℝ] Lp (EuclideanSpace ℝ n) 2 μ))
    (T₁ T₂ : Fin p → Matrix m n ℝ)
    (y : Lp (EuclideanSpace ℝ n) 2 μ) :
    interpolationFilter μ Q R (T₁ + T₂) y =
      interpolationFilter μ Q R T₁ y + interpolationFilter μ Q R T₂ y := by
  simp only [interpolationFilter, Pi.add_apply, applyMatrixLp_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of `interpolationFilter` in the matrix gain family `T`. -/
theorem interpolationFilter_smul_gain {p : ℕ} (c : ℝ)
    (Q : Fin p → Lp (EuclideanSpace ℝ n) 2 μ → Lp (EuclideanSpace ℝ n) 2 μ)
    (R : Fin p → (Lp (EuclideanSpace ℝ n) 2 μ →L[ℝ] Lp (EuclideanSpace ℝ n) 2 μ))
    (T : Fin p → Matrix m n ℝ)
    (y : Lp (EuclideanSpace ℝ n) 2 μ) :
    interpolationFilter μ Q R (c • T) y = c • interpolationFilter μ Q R T y := by
  simp only [interpolationFilter, Pi.smul_apply, applyMatrixLp_smul, Finset.smul_sum]

/-- Interpolation condition for gain matrices `T : Fin p → Matrix m n ℝ` relative to reference
signals `xSample` and transformed sample signals `wjk`: for every `k : Fin p`,
`∑ j : Fin p, T j * crossMoment μ (wjk j k) (wjk k k) = crossMoment μ (xSample k) (wjk k k)`. -/
@[expose]
def SatisfiesInterpolationCond {p : ℕ}
    (xSample : Fin p → Lp (EuclideanSpace ℝ m) 2 μ)
    (wjk : Fin p → Fin p → Lp (EuclideanSpace ℝ n) 2 μ)
    (T : Fin p → Matrix m n ℝ) : Prop :=
  ∀ k : Fin p,
    ∑ j : Fin p, T j * crossMoment μ (wjk j k) (wjk k k) =
      crossMoment μ (xSample k) (wjk k k)

/-- Definitional characterization of `SatisfiesInterpolationCond`. -/
theorem satisfiesInterpolationCond_def {p : ℕ}
    (xSample : Fin p → Lp (EuclideanSpace ℝ m) 2 μ)
    (wjk : Fin p → Fin p → Lp (EuclideanSpace ℝ n) 2 μ)
    (T : Fin p → Matrix m n ℝ) :
    SatisfiesInterpolationCond μ xSample wjk T ↔
      ∀ k : Fin p,
        ∑ j : Fin p, T j * crossMoment μ (wjk j k) (wjk k k) =
          crossMoment μ (xSample k) (wjk k k) := Iff.rfl

/-- Simp characterization of `SatisfiesInterpolationCond`. -/
@[simp, grind =]
theorem satisfiesInterpolationCond_iff {p : ℕ}
    (xSample : Fin p → Lp (EuclideanSpace ℝ m) 2 μ)
    (wjk : Fin p → Fin p → Lp (EuclideanSpace ℝ n) 2 μ)
    (T : Fin p → Matrix m n ℝ) :
    SatisfiesInterpolationCond μ xSample wjk T ↔
      ∀ k : Fin p,
        ∑ j : Fin p, T j * crossMoment μ (wjk j k) (wjk k k) =
          crossMoment μ (xSample k) (wjk k k) := Iff.rfl

/-- Cross-moment interpretation of the interpolation condition: `T` satisfies
`SatisfiesInterpolationCond` for `wjk j k = R j (Q j (ySample k))` if and only if for every `k`,
the cross-moment of the filter output `interpolationFilter μ Q R T (ySample k)` with
`R k (Q k (ySample k))` matches `crossMoment μ (xSample k) (R k (Q k (ySample k)))`. -/
theorem crossMoment_interpolationFilter_eq_iff {p : ℕ}
    (xSample : Fin p → Lp (EuclideanSpace ℝ m) 2 μ)
    (ySample : Fin p → Lp (EuclideanSpace ℝ n) 2 μ)
    (Q : Fin p → Lp (EuclideanSpace ℝ n) 2 μ → Lp (EuclideanSpace ℝ n) 2 μ)
    (R : Fin p → (Lp (EuclideanSpace ℝ n) 2 μ →L[ℝ] Lp (EuclideanSpace ℝ n) 2 μ))
    (T : Fin p → Matrix m n ℝ) :
    (∀ k : Fin p,
      crossMoment μ (interpolationFilter μ Q R T (ySample k)) (R k (Q k (ySample k))) =
        crossMoment μ (xSample k) (R k (Q k (ySample k)))) ↔
      SatisfiesInterpolationCond μ xSample (fun j k ↦ R j (Q j (ySample k))) T := by
  refine forall_congr' fun k ↦ ?_
  rw [interpolationFilter_def, crossMoment_sum_left (m := m) (n := n) μ Finset.univ
    (fun j ↦ applyMatrixLp μ (T j) (R j (Q j (ySample k)))) (R k (Q k (ySample k)))]
  simp only [crossMoment_applyMatrixLp_left]

end FilterDefinition

/-! ### Stacked block-signal formulation and recognizer sub-filters -/

section StackedAndRecognizer

variable {Ω m n : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [Fintype m] [Fintype n]

/-- Continuous linear block embedding of `EuclideanSpace ℝ k` into the `j`-th block of
`EuclideanSpace ℝ (Fin p × k)`. -/
@[expose]
def blockEmbedCLM (p : ℕ) (k : Type*) [Fintype k] (j : Fin p) :
    EuclideanSpace ℝ k →L[ℝ] EuclideanSpace ℝ (Fin p × k) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦
        WithLp.toLp 2 (fun kr : Fin p × k ↦ if kr.1 = j then v kr.2 else 0)
      map_add' := fun u v ↦ by
        ext ⟨i, r⟩
        simp only [WithLp.ofLp_add, Pi.add_apply]
        split_ifs <;> simp
      map_smul' := fun c v ↦ by
        ext ⟨i, r⟩
        simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> simp }

/-- Stacks a `p`-tuple of square-integrable random vectors `z : Fin p → L²(μ, ℝ^n)` into a
single block random vector in `L²(μ, ℝ^(Fin p × n))`. -/
@[expose]
def stackedSignalsLp {p : ℕ} (z : Fin p → Lp (EuclideanSpace ℝ n) 2 μ) :
    Lp (EuclideanSpace ℝ (Fin p × n)) 2 μ :=
  ∑ j : Fin p, (blockEmbedCLM p n j).compLpL 2 μ (z j)

/-- Definitional characterization of `stackedSignalsLp`. -/
theorem stackedSignalsLp_def {p : ℕ} (z : Fin p → Lp (EuclideanSpace ℝ n) 2 μ) :
    stackedSignalsLp μ z = ∑ j : Fin p, (blockEmbedCLM p n j).compLpL 2 μ (z j) := rfl

/-- Pointwise almost-everywhere coordinate evaluation of `stackedSignalsLp`. -/
theorem stackedSignalsLp_apply_ae {p : ℕ} (z : Fin p → Lp (EuclideanSpace ℝ n) 2 μ) :
    ∀ᵐ ω ∂μ, ∀ (k : Fin p) (r : n), stackedSignalsLp μ z ω (k, r) = z k ω r := by
  classical
  have hsum : ∀ s : Finset (Fin p), ∀ᵐ ω ∂μ,
      (∑ j ∈ s, (blockEmbedCLM p n j).compLpL 2 μ (z j)) ω =
        ∑ j ∈ s, ((blockEmbedCLM p n j).compLpL 2 μ (z j)) ω := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ (Fin p × n)) 2 μ] with ω hω
        ext ⟨k, r⟩
        simp only [Finset.sum_empty]
        change (0 : Lp (EuclideanSpace ℝ (Fin p × n)) 2 μ) ω (k, r) = 0
        rw [hω]
        rfl
    | insert a s ha ih =>
        filter_upwards [ih, Lp.coeFn_add ((blockEmbedCLM p n a).compLpL 2 μ (z a))
          (∑ j ∈ s, (blockEmbedCLM p n j).compLpL 2 μ (z j))] with ω hω1 hω2
        rw [Finset.sum_insert ha]
        change ((blockEmbedCLM p n a).compLpL 2 μ (z a) +
          ∑ j ∈ s, (blockEmbedCLM p n j).compLpL 2 μ (z j)) ω = _
        rw [hω2, Pi.add_apply, hω1, Finset.sum_insert ha]
  have hcomp : ∀ j : Fin p, ∀ᵐ ω ∂μ,
      ((blockEmbedCLM p n j).compLpL 2 μ (z j)) ω = blockEmbedCLM p n j (z j ω) :=
    fun j ↦ (blockEmbedCLM p n j).coeFn_compLpL (z j)
  rw [← ae_all_iff] at hcomp
  filter_upwards [hsum Finset.univ, hcomp] with ω hω1 hω2 k r
  rw [stackedSignalsLp_def, hω1]
  change (∑ j : Fin p, ((blockEmbedCLM p n j).compLpL 2 μ (z j)) ω).ofLp (k, r) = z k ω r
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  have hterm : ∀ j : Fin p,
      (((blockEmbedCLM p n j).compLpL 2 μ (z j)) ω).ofLp (k, r) =
        if k = j then z j ω r else 0 := by
    intro j
    rw [hω2 j]
    rfl
  simp_rw [hterm]
  simp

/-- Cross-moment matrix of two stacked block signals in `L²(μ, ℝ^(Fin p × m))` and
`L²(μ, ℝ^(Fin p × n))` has `(i, j)` block equal to `crossMoment μ (x i) (y j)`. -/
theorem crossMoment_stackedSignalsLp {p : ℕ}
    (x : Fin p → Lp (EuclideanSpace ℝ m) 2 μ)
    (y : Fin p → Lp (EuclideanSpace ℝ n) 2 μ) (i j : Fin p) (r : m) (s : n) :
    crossMoment μ (stackedSignalsLp μ x) (stackedSignalsLp μ y) (i, r) (j, s) =
      crossMoment μ (x i) (y j) r s := by
  simp only [crossMoment_apply]
  refine integral_congr_ae ?_
  filter_upwards [stackedSignalsLp_apply_ae μ x, stackedSignalsLp_apply_ae μ y] with ω hx hy
  rw [hx i r, hy j s]

/-- The squared `L²` norm of a stacked block signal equals the sum of squared `L²` norms of its
`p` constituent signals. -/
theorem norm_sq_stackedSignalsLp {p : ℕ} (x : Fin p → Lp (EuclideanSpace ℝ m) 2 μ) :
    ‖stackedSignalsLp μ x‖ ^ 2 = ∑ i : Fin p, ‖x i‖ ^ 2 := by
  rw [norm_sq_eq_trace_crossMoment]
  simp_rw [norm_sq_eq_trace_crossMoment]
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
  exact crossMoment_stackedSignalsLp μ x x i i r r

omit [Fintype m] in
private lemma matrix_mul_sqrt_eq_iff_mul_self {p : ℕ} {k : Type*} [Fintype k]
    {S : Matrix k k ℝ} (hS : S.PosSemidef) {C M : Matrix (Fin p × m) k ℝ}
    (hnormal : C * (CFC.sqrt S).pinv * CFC.sqrt S = C) :
    M * CFC.sqrt S = C * (CFC.sqrt S).pinv ↔ M * S = C := by
  classical
  let R := CFC.sqrt S
  have hRR : R * R = S := CFC.sqrt_mul_sqrt_self S hS.nonneg
  have hcomm : R.pinv * R = R * R.pinv := by
    rw [pinv_cfc_sqrt_mul_cfc_sqrt hS, cfc_sqrt_mul_pinv_cfc_sqrt hS,
      ← hermitianPseudoInverse_eq_pinv hS.isHermitian]
    exact (Matrix.commute_hermitianPseudoInverse S).symm.eq
  constructor
  · intro h
    calc M * S
        = M * (R * R) := by rw [hRR]
      _ = (M * R) * R := (Matrix.mul_assoc M R R).symm
      _ = (C * R.pinv) * R := by rw [h]
      _ = C := hnormal
  · intro h
    have hprojM : M * R = M * R * (R * R.pinv) := by
      calc M * R
          = M * (R * R.pinv * R) := by rw [Matrix.mul_pinv_mul_self R]
        _ = M * R * (R.pinv * R) := by simp only [Matrix.mul_assoc]
        _ = M * R * (R * R.pinv) := by rw [hcomm]
    have hprojC : C * R.pinv = C * R.pinv * (R * R.pinv) := by
      calc C * R.pinv
          = C * (R.pinv * R * R.pinv) := by rw [Matrix.pinv_mul_self_mul_pinv R]
        _ = C * R.pinv * (R * R.pinv) := by simp only [Matrix.mul_assoc]
    have hsub0 : (M * R - C * R.pinv) * R = 0 := by
      rw [Matrix.sub_mul, Matrix.mul_assoc M R R, hRR, h, hnormal, sub_self]
    have hmul0 : (M * R - C * R.pinv) * (R * R.pinv) = 0 := by
      rw [← Matrix.mul_assoc, hsub0, Matrix.zero_mul]
    rw [Matrix.sub_mul, ← hprojM, ← hprojC, sub_eq_zero] at hmul0
    exact hmul0

/-- Stacked Wiener optimality characterization: for stacked block signals `η = stackedSignalsLp μ x`
and `ξ = stackedSignalsLp μ y`, a joint matrix `M : Matrix (Fin p × m) (Fin p × n) ℝ` minimizes
the joint `L²` estimation error `‖η - applyMatrixLp μ M ξ‖ ^ 2` if and only if `M` satisfies the
stacked `(Fin p × n) × (Fin p × n)` normal equation
`M * crossMoment μ ξ ξ = crossMoment μ η ξ`. -/
theorem norm_sq_sub_stackedSignalsLp_eq_iff {p : ℕ}
    (x : Fin p → Lp (EuclideanSpace ℝ m) 2 μ)
    (y : Fin p → Lp (EuclideanSpace ℝ n) 2 μ)
    (M : Matrix (Fin p × m) (Fin p × n) ℝ) :
    ‖stackedSignalsLp μ x - applyMatrixLp μ M (stackedSignalsLp μ y)‖ ^ 2 =
        ‖stackedSignalsLp μ x -
          wienerFilterLp μ (stackedSignalsLp μ x) (fun _ : Fin 1 ↦ stackedSignalsLp μ y)‖ ^ 2 ↔
      M * crossMoment μ (stackedSignalsLp μ y) (stackedSignalsLp μ y) =
        crossMoment μ (stackedSignalsLp μ x) (stackedSignalsLp μ y) := by
  classical
  let η := stackedSignalsLp μ x
  let ξ := stackedSignalsLp μ y
  have horth : MutuallyOrthogonalVec μ (fun _ : Fin 1 ↦ ξ) := fun i j hij ↦
    False.elim (hij (Subsingleton.elim i j))
  have hsum : (∑ j : Fin 1, applyMatrixLp μ ((fun _ : Fin 1 ↦ M) j) ((fun _ : Fin 1 ↦ ξ) j)) =
      applyMatrixLp μ M ξ := by
    simp
  have heq := norm_sq_sub_wienerFilterLp_eq_iff μ η horth (fun _ : Fin 1 ↦ M)
  rw [hsum] at heq
  simp only [Fin.forall_fin_one] at heq
  exact heq.trans (matrix_mul_sqrt_eq_iff_mul_self (posSemidef_crossMoment_self μ ξ)
    (crossMoment_mul_pinv_sqrt_mul_sqrt μ η ξ))

/-- Filter built from `p` individual sub-filters `F : Fin p → L²(μ, ℝ^n) → L²(μ, ℝ^m)` together
with a recognizer `rec : L²(μ, ℝ^n) → Fin p` selecting the active sub-filter for an input `y`. -/
@[expose]
def recognizerFilter {p : ℕ}
    (F : Fin p → Lp (EuclideanSpace ℝ n) 2 μ → Lp (EuclideanSpace ℝ m) 2 μ)
    (rec : Lp (EuclideanSpace ℝ n) 2 μ → Fin p)
    (y : Lp (EuclideanSpace ℝ n) 2 μ) : Lp (EuclideanSpace ℝ m) 2 μ :=
  F (rec y) y

/-- Definitional characterization of `recognizerFilter`. -/
theorem recognizerFilter_def {p : ℕ}
    (F : Fin p → Lp (EuclideanSpace ℝ n) 2 μ → Lp (EuclideanSpace ℝ m) 2 μ)
    (rec : Lp (EuclideanSpace ℝ n) 2 μ → Fin p)
    (y : Lp (EuclideanSpace ℝ n) 2 μ) :
    recognizerFilter μ F rec y = F (rec y) y := rfl

/-- Evaluation of `recognizerFilter`. -/
@[simp, grind =]
theorem recognizerFilter_apply {p : ℕ}
    (F : Fin p → Lp (EuclideanSpace ℝ n) 2 μ → Lp (EuclideanSpace ℝ m) 2 μ)
    (rec : Lp (EuclideanSpace ℝ n) 2 μ → Fin p)
    (y : Lp (EuclideanSpace ℝ n) 2 μ) :
    recognizerFilter μ F rec y = F (rec y) y := rfl

/-- When the sample signals `ySample : Fin p → L²(μ, ℝ^n)` are pairwise distinct (`Injective`),
there exists a recognizer `rec` such that `recognizerFilter μ F rec` reproduces each sub-filter
`F k` on `ySample k` (for `p ≥ 1`). -/
theorem exists_recognizer_on_injective_samples {p : ℕ} (hp : 0 < p)
    (F : Fin p → Lp (EuclideanSpace ℝ n) 2 μ → Lp (EuclideanSpace ℝ m) 2 μ)
    {ySample : Fin p → Lp (EuclideanSpace ℝ n) 2 μ} (hinj : Function.Injective ySample) :
    ∃ rec : Lp (EuclideanSpace ℝ n) 2 μ → Fin p,
      ∀ k : Fin p, recognizerFilter μ F rec (ySample k) = F k (ySample k) := by
  classical
  refine ⟨fun y ↦ if h : ∃ k : Fin p, ySample k = y then h.choose else ⟨0, hp⟩, fun k ↦ ?_⟩
  dsimp only [recognizerFilter_apply]
  split_ifs with h
  · rw [hinj h.choose_spec]
  · exact False.elim (h ⟨k, rfl⟩)

/-- Obstruction to continuous recognizers on `L²`: any recognizer `rec : L²(μ, ℝ^n) → Fin p`
assigning two distinct sub-filter indices `rec y₀ ≠ rec y₁` is necessarily discontinuous on
`L²(μ, ℝ^n)`, whereas `interpolationFilter μ Q R T` is continuous whenever each `Q j` is
continuous. -/
theorem not_continuous_recognizer_of_ne {p : ℕ}
    (rec : Lp (EuclideanSpace ℝ n) 2 μ → Fin p)
    {y₀ y₁ : Lp (EuclideanSpace ℝ n) 2 μ} (hne : rec y₀ ≠ rec y₁) :
    ¬ Continuous rec := by
  intro hcont
  have hpre : IsPreconnected (Set.univ : Set (Lp (EuclideanSpace ℝ n) 2 μ)) :=
    (convex_univ : Convex ℝ (Set.univ : Set (Lp (EuclideanSpace ℝ n) 2 μ))).isPreconnected
  exact hne (hpre.constant hcont.continuousOn (Set.mem_univ y₀) (Set.mem_univ y₁))

/-- Continuity of `interpolationFilter μ Q R T` whenever all signal transforms `Q j` are
continuous. -/
theorem continuous_interpolationFilter {p : ℕ}
    {Q : Fin p → Lp (EuclideanSpace ℝ n) 2 μ → Lp (EuclideanSpace ℝ n) 2 μ}
    (hQ : ∀ j : Fin p, Continuous (Q j))
    (R : Fin p → (Lp (EuclideanSpace ℝ n) 2 μ →L[ℝ] Lp (EuclideanSpace ℝ n) 2 μ))
    (T : Fin p → Matrix m n ℝ) :
    Continuous (interpolationFilter μ Q R T) := by
  classical
  change Continuous (fun y ↦ ∑ j : Fin p, applyMatrixLp μ (T j) (R j (Q j y)))
  have hsum : ∀ s : Finset (Fin p),
      Continuous (fun y ↦ ∑ j ∈ s, applyMatrixLp μ (T j) (R j (Q j y))) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        simpa using (continuous_const : Continuous (fun _ : Lp (EuclideanSpace ℝ n) 2 μ ↦
          (0 : Lp (EuclideanSpace ℝ m) 2 μ)))
    | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact ((applyMatrixLp μ (T a)).continuous.comp ((R a).continuous.comp (hQ a))).add ih
  exact hsum Finset.univ

end StackedAndRecognizer

/-! ### Parameterized random signal families and product-space `L²` norm -/

section ParameterizedSignals

variable {Ω m : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [Fintype m]

/-- Parameterized squared `L²` norm `∫ α in C, ‖x α‖ ^ 2 ∂ν` of a parameter-dependent family of
random vectors `x : (Fin q → ℝ) → Lp (EuclideanSpace ℝ m) 2 μ` over `C ⊆ Fin q → ℝ`. -/
@[expose]
def paramLpNormSq {q : ℕ} (ν : Measure (Fin q → ℝ)) (C : Set (Fin q → ℝ))
    (x : (Fin q → ℝ) → Lp (EuclideanSpace ℝ m) 2 μ) : ℝ :=
  ∫ α in C, ‖x α‖ ^ 2 ∂ν

/-- Definitional characterization of `paramLpNormSq`. -/
theorem paramLpNormSq_def {q : ℕ} (ν : Measure (Fin q → ℝ)) (C : Set (Fin q → ℝ))
    (x : (Fin q → ℝ) → Lp (EuclideanSpace ℝ m) 2 μ) :
    paramLpNormSq μ ν C x = ∫ α in C, ‖x α‖ ^ 2 ∂ν := rfl

/-- Evaluation of `paramLpNormSq`. -/
@[simp, grind =]
theorem paramLpNormSq_apply {q : ℕ} (ν : Measure (Fin q → ℝ)) (C : Set (Fin q → ℝ))
    (x : (Fin q → ℝ) → Lp (EuclideanSpace ℝ m) 2 μ) :
    paramLpNormSq μ ν C x = ∫ α in C, ‖x α‖ ^ 2 ∂ν := rfl

/-- Parameterized squared `L²` norm for a family `x : C → Lp (EuclideanSpace ℝ m) 2 μ` defined
on a subtype `C : Set (Fin q → ℝ)`, extending by zero outside `C`. -/
@[expose]
def paramLpNormSqSubtype {q : ℕ} (ν : Measure (Fin q → ℝ)) (C : Set (Fin q → ℝ))
    (x : C → Lp (EuclideanSpace ℝ m) 2 μ) : ℝ :=
  ∫ α in C, ‖Function.extend Subtype.val x 0 α‖ ^ 2 ∂ν

/-- Definitional characterization of `paramLpNormSqSubtype`. -/
theorem paramLpNormSqSubtype_def {q : ℕ} (ν : Measure (Fin q → ℝ)) (C : Set (Fin q → ℝ))
    (x : C → Lp (EuclideanSpace ℝ m) 2 μ) :
    paramLpNormSqSubtype μ ν C x =
      ∫ α in C, ‖Function.extend Subtype.val x 0 α‖ ^ 2 ∂ν := rfl

/-- Iterated integral expansion of `paramLpNormSq`:
`paramLpNormSq μ ν C x = ∫ α in C, ∫ ω, ‖x α ω‖ ^ 2 ∂μ ∂ν`. -/
theorem paramLpNormSq_eq_double_integral {q : ℕ} (ν : Measure (Fin q → ℝ)) (C : Set (Fin q → ℝ))
    (x : (Fin q → ℝ) → Lp (EuclideanSpace ℝ m) 2 μ) :
    paramLpNormSq μ ν C x = ∫ α in C, ∫ ω, ‖x α ω‖ ^ 2 ∂μ ∂ν := by
  simp_rw [paramLpNormSq_def, lp_norm_sq_eq_integral]

/-- Iterated integral expansion of `paramLpNormSqSubtype` over `C`. -/
theorem paramLpNormSqSubtype_eq_double_integral {q : ℕ} (ν : Measure (Fin q → ℝ))
    (C : Set (Fin q → ℝ)) (x : C → Lp (EuclideanSpace ℝ m) 2 μ) :
    paramLpNormSqSubtype μ ν C x =
      ∫ α in C, ∫ ω, ‖Function.extend Subtype.val x 0 α ω‖ ^ 2 ∂μ ∂ν := by
  simp_rw [paramLpNormSqSubtype_def, lp_norm_sq_eq_integral]

/-- Unconditional `ℝ≥0∞` Tonelli identity on the product space `(Set.univ : Set Ω) ×ˢ C` for
nonnegative squared Euclidean norms. -/
theorem ennreal_setLIntegral_prod_norm_sq [SFinite μ] {q : ℕ} (ν : Measure (Fin q → ℝ))
    [SFinite ν] (C : Set (Fin q → ℝ))
    {f : Ω × (Fin q → ℝ) → EuclideanSpace ℝ m}
    (hf : AEStronglyMeasurable f (μ.prod (ν.restrict C))) :
    ∫⁻ p in (Set.univ : Set Ω) ×ˢ C, ENNReal.ofReal (‖f p‖ ^ 2) ∂(μ.prod ν) =
      ∫⁻ α in C, ∫⁻ ω, ENNReal.ofReal (‖f (ω, α)‖ ^ 2) ∂μ ∂ν := by
  rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hmeas : AEMeasurable (fun p : Ω × (Fin q → ℝ) ↦ ENNReal.ofReal (‖f p‖ ^ 2))
      (μ.prod (ν.restrict C)) :=
    (hf.norm.pow 2).aemeasurable.ennreal_ofReal
  exact lintegral_prod_symm (fun p ↦ ENNReal.ofReal (‖f p‖ ^ 2)) hmeas

/-- Product-space Bochner Tonelli equality for squared `L²` norms over `(Set.univ : Set Ω) ×ˢ C`:
`∫ p in (Set.univ : Set Ω) ×ˢ C, ‖f p‖ ^ 2 ∂(μ.prod ν) = ∫ α in C, ∫ ω, ‖f (ω, α)‖ ^ 2 ∂μ ∂ν`. -/
theorem setIntegral_prod_norm_sq [SFinite μ] {q : ℕ} (ν : Measure (Fin q → ℝ)) [SFinite ν]
    (C : Set (Fin q → ℝ))
    {f : Ω × (Fin q → ℝ) → EuclideanSpace ℝ m}
    (hint : IntegrableOn (fun p ↦ ‖f p‖ ^ 2) ((Set.univ : Set Ω) ×ˢ C) (μ.prod ν)) :
    ∫ p in (Set.univ : Set Ω) ×ˢ C, ‖f p‖ ^ 2 ∂(μ.prod ν) =
      ∫ α in C, ∫ ω, ‖f (ω, α)‖ ^ 2 ∂μ ∂ν := by
  have hres : (μ.prod ν).restrict ((Set.univ : Set Ω) ×ˢ C) = μ.prod (ν.restrict C) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hint' : Integrable (fun p ↦ ‖f p‖ ^ 2) (μ.prod (ν.restrict C)) := by
    simpa [IntegrableOn, hres] using hint
  rw [hres, integral_prod_symm _ hint']

end ParameterizedSignals

end Papers.arxiv_2111_02141
