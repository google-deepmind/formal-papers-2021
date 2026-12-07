module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shih Yu Chang, Yimin Wei, "Generalized
   T-product Tensor Bernstein Bounds", arXiv:2109.10880, https://arxiv.org/abs/2109.10880.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_10880.HirschmanStrip
public import Papers.arxiv_2109_10880.IntegralAverage
public import Papers.arxiv_2109_10880.UnitarilyInvariantNorm

import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Rpow

/-!
# Hirschman Probability Measures and `[RCLike 𝕜]` Tensor Complexification Bridge

Provides two infrastructure bridges for multivariate T-product tensor norm inequalities and
tensor Bernstein bounds (`arXiv:2109.10880v2`):

1. **Hirschman probability measures (`hirschmanMeasure`, `hirschmanMeasureZero`)**: wraps
   `hirschmanBeta θ` (`θ ∈ (0, 1)`) and `hirschmanBetaZero` into `Measure ℝ` probability measures
   via `Measure.withDensity`, together with integrability, Bochner integral, and `expIntegralLog`
   rewriting lemmas.
2. **General `[RCLike 𝕜]`-to-`ℂ` tensor bridge (`rclikeToComplexHom`, `tToComplex`)**: embeds
   `Tensor3D α β p 𝕜` into `Tensor3D α β p ℂ` via the isometric `ℝ`-star-algebra embedding
   `x ↦ (RCLike.re x : ℂ) + (RCLike.im x : ℂ) * I`, preserving `bcirc`, T-product operations,
   Hermitian/TPSD/TPD/Loewner predicates, functional calculus (`tExp`, `tLog`, `tRpow`, `tAbs`,
   `tCfc`), T-eigenvalues, T-singular values, and all unitarily invariant norms.
-/

public section
noncomputable section

namespace Papers.arxiv_2109_10880

open Complex Filter Finset Function MeasureTheory Matrix
open scoped BigOperators ComplexOrder ENNReal MatrixOrder Matrix.Norms.L2Operator

/-! ### 1. Hirschman Probability Measures (`hirschmanMeasure`, `hirschmanMeasureZero`) -/

section HirschmanMeasures

/-- Probability measure on `ℝ` with density `hirschmanBeta θ` for `θ ∈ (0, 1)`. -/
def hirschmanMeasure (θ : ℝ) : Measure ℝ :=
  volume.withDensity (ENNReal.ofReal ∘ hirschmanBeta θ)

theorem hirschmanMeasure_def (θ : ℝ) :
    hirschmanMeasure θ = volume.withDensity fun t : ℝ ↦ ENNReal.ofReal (hirschmanBeta θ t) := by
  rfl

/-- Limiting probability measure on `ℝ` with density `hirschmanBetaZero`. -/
def hirschmanMeasureZero : Measure ℝ :=
  volume.withDensity (ENNReal.ofReal ∘ hirschmanBetaZero)

theorem hirschmanMeasureZero_def :
    hirschmanMeasureZero =
      volume.withDensity fun t : ℝ ↦ ENNReal.ofReal (hirschmanBetaZero t) := by
  rfl

/-- `hirschmanMeasure θ` is a probability measure whenever `θ ∈ (0, 1)`. -/
theorem isProbabilityMeasure_hirschmanMeasure {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    IsProbabilityMeasure (hirschmanMeasure θ) := by
  refine ⟨?_⟩
  rw [hirschmanMeasure_def, MeasureTheory.withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal
      (integrable_hirschmanBeta hθ) (.of_forall (hirschmanBeta_nonneg hθ)),
    integral_hirschmanBeta_eq_one hθ, ENNReal.ofReal_one]

/-- `hirschmanMeasureZero` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_hirschmanMeasureZero : IsProbabilityMeasure hirschmanMeasureZero := by
  refine ⟨?_⟩
  rw [hirschmanMeasureZero_def, MeasureTheory.withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal
      integrable_hirschmanBetaZero (.of_forall hirschmanBetaZero_nonneg),
    integral_hirschmanBetaZero_eq_one, ENNReal.ofReal_one]

/-- Integrability against `hirschmanMeasure θ` (`θ ∈ (0, 1)`). -/
theorem integrable_hirschmanMeasure_iff {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {g : ℝ → E} :
    Integrable g (hirschmanMeasure θ) ↔
      Integrable (fun t : ℝ ↦ hirschmanBeta θ t • g t) volume := by
  rw [hirschmanMeasure]
  refine (MeasureTheory.integrable_withDensity_iff_integrable_smul'
    (ENNReal.measurable_ofReal.comp (continuous_hirschmanBeta hθ).measurable)
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)).trans ?_
  have heq : (fun a : ℝ ↦ ((ENNReal.ofReal ∘ hirschmanBeta θ) a).toReal • g a) =
      fun t : ℝ ↦ hirschmanBeta θ t • g t := funext fun t ↦ by
    simp only [Function.comp_apply, ENNReal.toReal_ofReal (hirschmanBeta_nonneg hθ t)]
  rw [heq]

/-- Bochner integral against `hirschmanMeasure θ` (`θ ∈ (0, 1)`). -/
theorem integral_hirschmanMeasure {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (g : ℝ → E) :
    ∫ t, g t ∂hirschmanMeasure θ = ∫ t, hirschmanBeta θ t • g t := by
  rw [hirschmanMeasure, _root_.integral_withDensity_eq_integral_toReal_smul
    (ENNReal.measurable_ofReal.comp (continuous_hirschmanBeta hθ).measurable)
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  simp only [Function.comp_apply, ENNReal.toReal_ofReal (hirschmanBeta_nonneg hθ t)]

/-- Integrability against `hirschmanMeasureZero`. -/
theorem integrable_hirschmanMeasureZero_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : ℝ → E} :
    Integrable g hirschmanMeasureZero ↔
      Integrable (fun t : ℝ ↦ hirschmanBetaZero t • g t) volume := by
  rw [hirschmanMeasureZero]
  refine (MeasureTheory.integrable_withDensity_iff_integrable_smul'
    (ENNReal.measurable_ofReal.comp continuous_hirschmanBetaZero.measurable)
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)).trans ?_
  have heq : (fun a : ℝ ↦ ((ENNReal.ofReal ∘ hirschmanBetaZero) a).toReal • g a) =
      fun t : ℝ ↦ hirschmanBetaZero t • g t := funext fun t ↦ by
    simp only [Function.comp_apply, ENNReal.toReal_ofReal (hirschmanBetaZero_nonneg t)]
  rw [heq]

/-- Bochner integral against `hirschmanMeasureZero`. -/
theorem integral_hirschmanMeasureZero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) :
    ∫ t, g t ∂hirschmanMeasureZero = ∫ t, hirschmanBetaZero t • g t := by
  rw [hirschmanMeasureZero, _root_.integral_withDensity_eq_integral_toReal_smul
    (ENNReal.measurable_ofReal.comp continuous_hirschmanBetaZero.measurable)
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  simp only [Function.comp_apply, ENNReal.toReal_ofReal (hirschmanBetaZero_nonneg t)]

/-- Evaluation of `expIntegralLog (hirschmanMeasure θ) g` for everywhere positive `g`. -/
theorem expIntegralLog_hirschmanMeasure_eq {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) {g : ℝ → ℝ}
    (hg_pos : ∀ t : ℝ, 0 < g t)
    (hg_int : Integrable (fun t : ℝ ↦ Real.log (g t) * hirschmanBeta θ t) volume) :
    expIntegralLog (hirschmanMeasure θ) g =
      Real.exp (∫ t : ℝ, Real.log (g t) * hirschmanBeta θ t) := by
  have hint_m : Integrable (fun t : ℝ ↦ Real.log (g t)) (hirschmanMeasure θ) :=
    (integrable_hirschmanMeasure_iff hθ).mpr (by simpa only [smul_eq_mul, mul_comm] using hg_int)
  rw [expIntegralLog_eq_exp_of_ae_pos_integrable (.of_forall hg_pos) hint_m,
    integral_hirschmanMeasure hθ]
  simp only [smul_eq_mul, mul_comm]

/-- Evaluation of `expIntegralLog hirschmanMeasureZero g` for everywhere positive `g`. -/
theorem expIntegralLog_hirschmanMeasureZero_eq {g : ℝ → ℝ} (hg_pos : ∀ t : ℝ, 0 < g t)
    (hg_int : Integrable (fun t : ℝ ↦ Real.log (g t) * hirschmanBetaZero t) volume) :
    expIntegralLog hirschmanMeasureZero g =
      Real.exp (∫ t : ℝ, Real.log (g t) * hirschmanBetaZero t) := by
  have hint_m : Integrable (fun t : ℝ ↦ Real.log (g t)) hirschmanMeasureZero :=
    integrable_hirschmanMeasureZero_iff.mpr (by simpa only [smul_eq_mul, mul_comm] using hg_int)
  rw [expIntegralLog_eq_exp_of_ae_pos_integrable (.of_forall hg_pos) hint_m,
    integral_hirschmanMeasureZero]
  simp only [smul_eq_mul, mul_comm]

end HirschmanMeasures

/-! ### 2. `[RCLike 𝕜]`-to-`ℂ` Star-Algebra Homomorphism and Tensor Bridge -/

section RCLikeBridge

/-- Canonical `ℝ`-star-algebra embedding `𝕜 →⋆ₐ[ℝ] ℂ` sending `x` to `re x + im x * I`. -/
def rclikeToComplexHom (𝕜 : Type*) [RCLike 𝕜] : 𝕜 →⋆ₐ[ℝ] ℂ where
  toFun x := (RCLike.re x : ℂ) + (RCLike.im x : ℂ) * Complex.I
  map_one' := by simp
  map_mul' x y := by
    rw [RCLike.mul_re, RCLike.mul_im]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  map_zero' := by simp
  map_add' x y := by
    rw [map_add RCLike.re, map_add RCLike.im]
    push_cast
    ring
  commutes' r := by
    rw [RCLike.algebraMap_eq_ofReal, RCLike.ofReal_re, RCLike.ofReal_im]
    simp
  map_star' x := by
    rw [RCLike.star_def, RCLike.conj_re, RCLike.conj_im]
    simp [Complex.conj_ofReal]

theorem rclikeToComplexHom_def {𝕜 : Type*} [RCLike 𝕜] (x : 𝕜) :
    rclikeToComplexHom 𝕜 x = (RCLike.re x : ℂ) + (RCLike.im x : ℂ) * Complex.I := by rfl

@[simp] theorem rclikeToComplexHom_ofReal {𝕜 : Type*} [RCLike 𝕜] (r : ℝ) :
    rclikeToComplexHom 𝕜 (r : 𝕜) = (r : ℂ) := by
  rw [rclikeToComplexHom_def, RCLike.ofReal_re, RCLike.ofReal_im]; simp

@[simp] theorem rclikeToComplexHom_real (r : ℝ) : rclikeToComplexHom ℝ r = (r : ℂ) := by
  rw [rclikeToComplexHom_def]; simp

@[simp] theorem rclikeToComplexHom_complex (z : ℂ) : rclikeToComplexHom ℂ z = z := by
  rw [rclikeToComplexHom_def]; exact Complex.re_add_im z

theorem rclikeToComplexHom_injective {𝕜 : Type*} [RCLike 𝕜] :
    Function.Injective (rclikeToComplexHom 𝕜) := by
  intro x y hxy
  have hre : RCLike.re x = RCLike.re y := by
    have := congrArg Complex.re hxy
    simpa [rclikeToComplexHom_def] using this
  have him : RCLike.im x = RCLike.im y := by
    have := congrArg Complex.im hxy
    simpa [rclikeToComplexHom_def] using this
  exact RCLike.ext hre him

theorem continuous_rclikeToComplexHom {𝕜 : Type*} [RCLike 𝕜] :
    Continuous (rclikeToComplexHom 𝕜) := by
  change Continuous fun x : 𝕜 ↦ (RCLike.re x : ℂ) + (RCLike.im x : ℂ) * Complex.I
  exact (Complex.continuous_ofReal.comp RCLike.continuous_re).add
    ((Complex.continuous_ofReal.comp RCLike.continuous_im).mul continuous_const)

theorem norm_rclikeToComplexHom {𝕜 : Type*} [RCLike 𝕜] (x : 𝕜) :
    ‖rclikeToComplexHom 𝕜 x‖ = ‖x‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← Complex.normSq_eq_norm_sq, rclikeToComplexHom_def, Complex.normSq_add_mul_I,
    RCLike.norm_sq_eq_def]
  ring

/-- Canonical complexification `Tensor3D α β p 𝕜 → Tensor3D α β p ℂ` for any `[RCLike 𝕜]`. -/
def tToComplex {α β : Type*} {p : ℕ} {𝕜 : Type*} [RCLike 𝕜] (C : Tensor3D α β p 𝕜) :
    Tensor3D α β p ℂ :=
  fun d a b ↦ rclikeToComplexHom 𝕜 (C d a b)

theorem tToComplex_def {α β : Type*} {p : ℕ} {𝕜 : Type*} [RCLike 𝕜] (C : Tensor3D α β p 𝕜) :
    tToComplex C = fun d a b ↦ rclikeToComplexHom 𝕜 (C d a b) := by rfl

@[simp] theorem tToComplex_apply {α β : Type*} {p : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (C : Tensor3D α β p 𝕜) (d : Fin p) (a : α) (b : β) :
    tToComplex C d a b = rclikeToComplexHom 𝕜 (C d a b) := by rfl

@[simp] theorem tToComplex_real {α β : Type*} {p : ℕ} (C : Tensor3D α β p ℝ) :
    tToComplex C = toComplex C := by
  ext d a b; simp [tToComplex_apply, toComplex_apply]

@[simp] theorem tToComplex_complex {α β : Type*} {p : ℕ} (C : Tensor3D α β p ℂ) :
    tToComplex C = C := by
  ext d a b; simp [tToComplex_apply]

theorem tToComplex_injective {α β : Type*} {p : ℕ} {𝕜 : Type*} [RCLike 𝕜] :
    Function.Injective (tToComplex (α := α) (β := β) (p := p) (𝕜 := 𝕜)) := by
  intro A B h
  ext d a b
  exact rclikeToComplexHom_injective (congr_fun (congr_fun (congr_fun h d) a) b)

theorem bcirc_tToComplex {α β : Type*} {p : ℕ} {𝕜 : Type*} [RCLike 𝕜] (C : Tensor3D α β p 𝕜) :
    bcirc (tToComplex C) = (bcirc C).map (rclikeToComplexHom 𝕜) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp [bcirc_apply, tToComplex_apply]

@[simp] theorem tToComplex_zero {α β : Type*} {p : ℕ} {𝕜 : Type*} [RCLike 𝕜] :
    tToComplex (0 : Tensor3D α β p 𝕜) = 0 := by
  ext d a b; simp

@[simp] theorem tToComplex_add {α β : Type*} {p : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A B : Tensor3D α β p 𝕜) : tToComplex (A + B) = tToComplex A + tToComplex B := by
  ext d a b; simp

@[simp] theorem tToComplex_sub {α β : Type*} {p : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A B : Tensor3D α β p 𝕜) : tToComplex (A - B) = tToComplex A - tToComplex B := by
  ext d a b; simp

@[simp] theorem tToComplex_neg {α β : Type*} {p : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Tensor3D α β p 𝕜) : tToComplex (-A) = -tToComplex A := by
  ext d a b; simp

@[simp] theorem tToComplex_smul_real {α β : Type*} {p : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (r : ℝ) (A : Tensor3D α β p 𝕜) : tToComplex (r • A) = r • tToComplex A := by
  ext d a b
  rw [tToComplex_apply, Pi.smul_apply, Matrix.smul_apply, Pi.smul_apply, Matrix.smul_apply,
    tToComplex_apply, RCLike.real_smul_eq_coe_mul, map_mul, rclikeToComplexHom_ofReal,
    Complex.real_smul]

@[simp] theorem tToComplex_sum {α β ι : Type*} {p : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (s : Finset ι) (F : ι → Tensor3D α β p 𝕜) :
    tToComplex (∑ i ∈ s, F i) = ∑ i ∈ s, tToComplex (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

@[simp] theorem tToComplex_tIdentity {α : Type*} [DecidableEq α] {p : ℕ} [NeZero p]
    {𝕜 : Type*} [RCLike 𝕜] :
    tToComplex (tIdentity (α := α) (p := p) (R := 𝕜)) = tIdentity := by
  ext d a b
  by_cases hd : d = 0 <;> by_cases hab : a = b <;> simp [tIdentity_def, hd, hab]

@[simp] theorem tToComplex_tProd {α β γ : Type*} [Fintype β] {p : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Tensor3D α β p 𝕜) (B : Tensor3D β γ p 𝕜) :
    tToComplex (tProd A B) = tProd (tToComplex A) (tToComplex B) := by
  ext k a c
  simp only [tToComplex_apply, tProd_apply, map_sum, map_mul]

@[simp] theorem tToComplex_tConjTranspose {α β : Type*} {p : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Tensor3D α β p 𝕜) :
    tToComplex (tConjTranspose A) = tConjTranspose (tToComplex A) := by
  ext d a b
  rw [tToComplex_apply, tConjTranspose_apply, tConjTranspose_apply, tToComplex_apply, map_star]

@[simp] theorem isHermitian_tToComplex_iff {α : Type*} {p : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {C : Tensor3D α α p 𝕜} : IsHermitian (tToComplex C) ↔ IsHermitian C := by
  rw [isHermitian_def, isHermitian_def, ← tToComplex_tConjTranspose]
  exact tToComplex_injective.eq_iff

private def matrixRCLikeToComplexStarAlgHom (ι : Type*) [Fintype ι] [DecidableEq ι]
    (𝕜 : Type*) [RCLike 𝕜] : Matrix ι ι 𝕜 →⋆ₐ[ℝ] Matrix ι ι ℂ where
  toFun M := M.map (rclikeToComplexHom 𝕜)
  map_one' := by
    ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]
  map_mul' M N := by ext i j; simp [Matrix.mul_apply]
  map_zero' := by ext i j; simp
  map_add' M N := by ext i j; simp
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    ext i j
    by_cases h : i = j <;> simp [h, RCLike.real_smul_eq_coe_mul]
  map_star' M := by
    ext i j
    simp only [Matrix.map_apply, Matrix.star_apply, map_star]

private lemma continuous_matrixRCLikeToComplexStarAlgHom (ι : Type*) [Fintype ι] [DecidableEq ι]
    (𝕜 : Type*) [RCLike 𝕜] : Continuous (matrixRCLikeToComplexStarAlgHom ι 𝕜) :=
  continuous_matrix fun i j ↦ continuous_rclikeToComplexHom.comp (continuous_apply_apply i j)

private lemma matrix_map_rclike_isHermitian {ι : Type*} {𝕜 : Type*} [RCLike 𝕜]
    {M : Matrix ι ι 𝕜} (hM : M.IsHermitian) :
    (M.map (rclikeToComplexHom 𝕜)).IsHermitian := by
  ext i j
  have h := congr_fun (congr_fun hM.eq i) j
  simp only [Matrix.conjTranspose_apply, Matrix.map_apply, ← map_star] at h ⊢
  exact congrArg (rclikeToComplexHom 𝕜) h

private lemma matrix_eigenvalues₀_map_rclike {ι : Type*} [Fintype ι] [DecidableEq ι]
    {𝕜 : Type*} [RCLike 𝕜] {M : Matrix ι ι 𝕜} (hM : M.IsHermitian) :
    (matrix_map_rclike_isHermitian hM).eigenvalues₀ = hM.eigenvalues₀ := by
  let φ := matrixRCLikeToComplexStarAlgHom ι 𝕜
  let U : Matrix ι ι 𝕜 := hM.eigenvectorUnitary
  let V : Matrix ι ι ℂ := φ U
  let D : Matrix ι ι 𝕜 := Matrix.diagonal fun i ↦ (hM.eigenvalues i : 𝕜)
  let Dc : Matrix ι ι ℂ := Matrix.diagonal fun i ↦ (hM.eigenvalues i : ℂ)
  have hU1 : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hM.eigenvectorUnitary
  have hU2 : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hM.eigenvectorUnitary
  have hV1 : V * Vᴴ = 1 := by
    calc V * Vᴴ = φ U * φ (star U) := by rw [map_star]; rfl
      _ = φ (U * Uᴴ) := by rw [← map_mul]; rfl
      _ = 1 := by rw [hU1, map_one]
  have hV2 : Vᴴ * V = 1 := by
    calc Vᴴ * V = φ (star U) * φ U := by rw [map_star]; rfl
      _ = φ (Uᴴ * U) := by rw [← map_mul]; rfl
      _ = 1 := by rw [hU2, map_one]
  have hspec : M = U * D * Uᴴ := by
    have h0 := hM.spectral_theorem
    rwa [Unitary.conjStarAlgAut_apply] at h0
  have hspecC : φ M = V * Dc * Vᴴ := by
    have hD : φ D = Dc := by
      ext i j; by_cases h : i = j <;> simp [φ, matrixRCLikeToComplexStarAlgHom, D, Dc, h]
    calc φ M = φ (U * D * Uᴴ) := congrArg φ hspec
      _ = φ U * φ D * φ (star U) := by simp [map_mul]; rfl
      _ = V * Dc * Vᴴ := by rw [hD, map_star]; rfl
  have hchar : (φ M).charpoly = Dc.charpoly := by
    rw [hspecC, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hV2, Matrix.one_mul]
  let e : Fin (Fintype.card ι) ≃ ι := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  let d : Fin (Fintype.card ι) → ℝ := hM.eigenvalues₀
  let Dc0 : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℂ :=
    Matrix.diagonal fun k ↦ (d k : ℂ)
  have hDc_char : Dc.charpoly = Dc0.charpoly := by
    rw [Matrix.charpoly_diagonal, Matrix.charpoly_diagonal, ← Equiv.prod_comp e]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have heig : hM.eigenvalues (e k) = d k :=
      Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hM k
    rw [heig]
  have hch := ((matrix_map_rclike_isHermitian hM).reindex e.symm).eigenvalues₀_eq_of_charpoly_eq
    (tDiagonalOfRealIsHermitian d)
    (by rw [Matrix.charpoly_reindex]; exact hchar.trans hDc_char)
  ext k
  let k' : Fin (Fintype.card (Fin (Fintype.card ι))) :=
    Fin.cast (Fintype.card_fin (Fintype.card ι)).symm k
  have hre : ((matrix_map_rclike_isHermitian hM).reindex e.symm).eigenvalues₀ k' =
      (matrix_map_rclike_isHermitian hM).eigenvalues₀ k := by
    simpa [k'] using tHermitianEigenvalues₀Reindex (matrix_map_rclike_isHermitian hM) e.symm k'
  have hdiag := tHermitianEigenvalues₀DiagonalOfAntitone (𝕜 := ℂ) hM.eigenvalues₀_antitone k'
  rw [← hre, congr_fun hch k']
  exact hdiag.trans (by simp [k'])

theorem tEigVec_tToComplex {p m : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {C : Tensor3D (Fin m) (Fin m) p 𝕜} (hC : IsHermitian C) :
    (isHermitian_tToComplex_iff.mpr hC).tEigVec = hC.tEigVec := by
  ext idx
  simp only [IsHermitian.tEigVec_def]
  have hcongr := tHermitianEigenvalues₀Congr (bcirc_tToComplex C)
    (isHermitian_tToComplex_iff.mpr hC).bcirc_isHermitian
    (matrix_map_rclike_isHermitian hC.bcirc_isHermitian)
  rw [congr_fun hcongr _, congr_fun (matrix_eigenvalues₀_map_rclike hC.bcirc_isHermitian) _]

@[simp] theorem isTPSD_tToComplex_iff {p m : ℕ} [NeZero p] {𝕜 : Type*} [RCLike 𝕜]
    {C : Tensor3D (Fin m) (Fin m) p 𝕜} : IsTPSD (tToComplex C) ↔ IsTPSD C := by
  constructor <;> intro h
  · have hC : IsHermitian C := isHermitian_tToComplex_iff.mp ((isTPSD_def _).mp h).1
    refine hC.isTPSD_iff_tEigVec_nonneg.mpr fun idx ↦ ?_
    rw [← tEigVec_tToComplex hC]
    exact (isHermitian_tToComplex_iff.mpr hC).isTPSD_iff_tEigVec_nonneg.mp h idx
  · have hC : IsHermitian C := ((isTPSD_def C).mp h).1
    refine (isHermitian_tToComplex_iff.mpr hC).isTPSD_iff_tEigVec_nonneg.mpr fun idx ↦ ?_
    rw [tEigVec_tToComplex hC]
    exact hC.isTPSD_iff_tEigVec_nonneg.mp h idx

@[simp] theorem isTPD_tToComplex_iff {p m : ℕ} [NeZero p] {𝕜 : Type*} [RCLike 𝕜]
    {C : Tensor3D (Fin m) (Fin m) p 𝕜} : IsTPD (tToComplex C) ↔ IsTPD C := by
  constructor <;> intro h
  · have hC : IsHermitian C := isHermitian_tToComplex_iff.mp ((isTPD_def _).mp h).1
    refine hC.isTPD_iff_tEigVec_pos.mpr fun idx ↦ ?_
    rw [← tEigVec_tToComplex hC]
    exact (isHermitian_tToComplex_iff.mpr hC).isTPD_iff_tEigVec_pos.mp h idx
  · have hC : IsHermitian C := ((isTPD_def C).mp h).1
    refine (isHermitian_tToComplex_iff.mpr hC).isTPD_iff_tEigVec_pos.mpr fun idx ↦ ?_
    rw [tEigVec_tToComplex hC]
    exact hC.isTPD_iff_tEigVec_pos.mp h idx

@[simp] theorem tLe_tToComplex_iff {p m : ℕ} [NeZero p] {𝕜 : Type*} [RCLike 𝕜]
    {A B : Tensor3D (Fin m) (Fin m) p 𝕜} : tLe (tToComplex A) (tToComplex B) ↔ tLe A B := by
  rw [tLe_def, tLe_def, ← tToComplex_sub, isTPSD_tToComplex_iff]

@[simp] theorem tToComplex_tPow {p m : ℕ} [NeZero p] {𝕜 : Type*} [RCLike 𝕜]
    (C : Tensor3D (Fin m) (Fin m) p 𝕜) (n : ℕ) :
    tToComplex (tPow C n) = tPow (tToComplex C) n := by
  induction n with
  | zero => simp
  | succ n ih => simp [tPow_succ, ih]

@[simp] theorem tToComplex_tExp {p m : ℕ} [NeZero p] {𝕜 : Type*} [RCLike 𝕜]
    (C : Tensor3D (Fin m) (Fin m) p 𝕜) :
    tToComplex (tExp C) = tExp (tToComplex C) := by
  let _ : NormedAlgebra ℝ (Matrix (Fin p × Fin m) (Fin p × Fin m) 𝕜) :=
    Matrix.l2OpNormedAlgebraReal
  let _ : NormedAlgebra ℝ (Matrix (Fin p × Fin m) (Fin p × Fin m) ℂ) :=
    Matrix.l2OpNormedAlgebraReal
  refine bcirc_injective ?_
  rw [bcirc_tToComplex, bcirc_tExp, bcirc_tExp, bcirc_tToComplex]
  exact NormedSpace.map_exp_of_mem_ball (𝕂 := ℝ)
    (𝔸 := Matrix (Fin p × Fin m) (Fin p × Fin m) 𝕜)
    (𝔹 := Matrix (Fin p × Fin m) (Fin p × Fin m) ℂ)
    (matrixRCLikeToComplexStarAlgHom (Fin p × Fin m) 𝕜).toRingHom
    (continuous_matrixRCLikeToComplexStarAlgHom (Fin p × Fin m) 𝕜) (bcirc C)
    ((NormedSpace.expSeries_radius_eq_top ℝ
      (Matrix (Fin p × Fin m) (Fin p × Fin m) 𝕜)).symm ▸ edist_lt_top _ _)

@[simp] theorem tToComplex_tCfc {p m : ℕ} [NeZero p] {𝕜 : Type*} [RCLike 𝕜] (f : ℝ → ℝ)
    {C : Tensor3D (Fin m) (Fin m) p 𝕜} (hC : IsHermitian C) :
    tToComplex (tCfc f C) = tCfc f (tToComplex C) := by
  have hM := hC.bcirc_isHermitian
  refine bcirc_injective ?_
  rw [bcirc_tToComplex, bcirc_tCfc f (isHermitian_tToComplex_iff.mpr hC), bcirc_tCfc f hC,
    bcirc_tToComplex]
  exact StarAlgHom.map_cfc (R := ℝ) (S := ℝ)
    (matrixRCLikeToComplexStarAlgHom (Fin p × Fin m) 𝕜) f (bcirc C)
    ((hM.spectrum_real_eq_range_eigenvalues ▸ Set.finite_range _).continuousOn f)
    (continuous_matrixRCLikeToComplexStarAlgHom (Fin p × Fin m) 𝕜)
    (Matrix.isHermitian_iff_isSelfAdjoint.mp hM)
    (Matrix.isHermitian_iff_isSelfAdjoint.mp (matrix_map_rclike_isHermitian hM))

@[simp] theorem tToComplex_tLog {p m : ℕ} [NeZero p] {𝕜 : Type*} [RCLike 𝕜]
    {C : Tensor3D (Fin m) (Fin m) p 𝕜} (hC : IsHermitian C) :
    tToComplex (tLog C) = tLog (tToComplex C) := by
  rw [tLog_def, tLog_def, tToComplex_tCfc Real.log hC]

@[simp] theorem tToComplex_tRpow {p m : ℕ} [NeZero p] {𝕜 : Type*} [RCLike 𝕜]
    {C : Tensor3D (Fin m) (Fin m) p 𝕜} (hC : IsTPSD C) (q : ℝ) :
    tToComplex (tRpow C q) = tRpow (tToComplex C) q := by
  rw [tRpow_eq_tCfc hC q, tRpow_eq_tCfc (isTPSD_tToComplex_iff.mpr hC) q]
  exact tToComplex_tCfc (fun x ↦ x ^ q) ((isTPSD_def C).mp hC).1

@[simp] theorem tToComplex_tAbs {p m : ℕ} [NeZero p] {𝕜 : Type*} [RCLike 𝕜]
    (C : Tensor3D (Fin m) (Fin m) p 𝕜) :
    tToComplex (tAbs C) = tAbs (tToComplex C) := by
  have hgram : IsTPSD (tProd (tConjTranspose C) C) := by
    rw [isTPSD_iff_bcirc_posSemidef, bcirc_tProd, bcirc_tConjTranspose]
    exact Matrix.posSemidef_conjTranspose_mul_self (bcirc C)
  rw [tAbs_eq_tRpow_half C, tAbs_eq_tRpow_half (tToComplex C), tToComplex_tRpow hgram (1 / 2 : ℝ),
    tToComplex_tProd, tToComplex_tConjTranspose]

@[simp] theorem tSingVec_tToComplex {p m : ℕ} [NeZero p] {𝕜 : Type*} [RCLike 𝕜]
    (C : Tensor3D (Fin m) (Fin m) p 𝕜) :
    tSingVec (tToComplex C) = tSingVec C := by
  have hHerm := isHermitian_tAbs C
  have hHermC : IsHermitian (tToComplex (tAbs C)) := isHermitian_tToComplex_iff.mpr hHerm
  ext idx
  rw [tSingVec_def, tSingVec_def, ← tEigVec_tToComplex hHerm]
  simp only [IsHermitian.tEigVec_def]
  exact congrFun (tHermitianEigenvalues₀Congr (congrArg bcirc (tToComplex_tAbs C)).symm
    (isHermitian_tAbs (tToComplex C)).bcirc_isHermitian hHermC.bcirc_isHermitian) _

@[simp] theorem tUINorm_tToComplex {p m : ℕ} [NeZero p] {𝕜 : Type*} [RCLike 𝕜]
    (ρ : Seminorm ℝ (Fin (p * m) → ℝ)) (C : Tensor3D (Fin m) (Fin m) p 𝕜) :
    tUINorm ρ (tToComplex C) = tUINorm ρ C := by
  simp [tUINorm_def]

@[simp] theorem tKyFanNorm_tToComplex {p m : ℕ} [NeZero p] {𝕜 : Type*} [RCLike 𝕜]
    (k : ℕ) (C : Tensor3D (Fin m) (Fin m) p 𝕜) :
    tKyFanNorm k (tToComplex C) = tKyFanNorm k C := by
  rw [tKyFanNorm_def, tKyFanNorm_def, tUINorm_tToComplex]

@[simp] theorem tOpNorm_tToComplex {p m : ℕ} [NeZero p] [NeZero m] {𝕜 : Type*} [RCLike 𝕜]
    (C : Tensor3D (Fin m) (Fin m) p 𝕜) :
    tOpNorm (tToComplex C) = tOpNorm C := by
  rw [tOpNorm_eq_tKyFanNorm_one, tOpNorm_eq_tKyFanNorm_one, tKyFanNorm_tToComplex]

@[simp] theorem tSchattenNorm_tToComplex {p m : ℕ} [NeZero p] {𝕜 : Type*} [RCLike 𝕜]
    (q : ℝ) (hq : 1 ≤ q) (C : Tensor3D (Fin m) (Fin m) p 𝕜) :
    tSchattenNorm q hq (tToComplex C) = tSchattenNorm q hq C := by
  rw [tSchattenNorm_def, tSchattenNorm_def, tUINorm_tToComplex]

end RCLikeBridge

end Papers.arxiv_2109_10880
