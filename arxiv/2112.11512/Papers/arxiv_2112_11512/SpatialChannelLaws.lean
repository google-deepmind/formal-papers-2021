module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianxiong Wang, Mihai-Alin Badiu, Gaojie
   Chen, Justin P. Coon, "Performance Analysis of IOS-Assisted NOMA System with Channel
   Correlation and Phase Errors", arXiv:2112.11512 (v2), https://arxiv.org/abs/2112.11512.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Extension
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2112_11512.SystemModel
public import TauCeti.MeasureTheory.Constructions.Pi
public import TauCeti.Probability.Distributions.Beta.Uniform
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Modulus
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.PDF
public import TauCeti.Probability.Distributions.Uniform.Basic
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic
public import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate
import Mathlib.LinearAlgebra.Vandermonde
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Spatial Channel Laws, Covariance Definiteness, Phase Laws, and Process Extensions

Formalization in Lean under standard Lean axioms of the probabilistic channel and phase-error
foundations for Wang, Badiu, Chen, and Coon (`arXiv:2112.11512v2`): isotropic unit-sphere
Fourier-sinc representation of the spatial correlation matrix, positive semidefiniteness and
strict positive definiteness of the planar IOS covariance matrix, concrete von Mises, quantized,
and uniform symmetric phase-error probability laws, finite-$N$ multi-user product laws with
almost-sure positivity of the composite channel gain, and Kolmogorov projective-limit stochastic
process laws.
-/

public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Complex Matrix Filter Set
open scoped Topology Real Matrix ComplexConjugate ComplexOrder RealInnerProductSpace
namespace Papers.arxiv_2112_11512
open TauCeti.Probability
open scoped Papers.arxiv_2112_11512

/-! ### Section 1: 3D Isotropic Sphere Fourier Integral & Spatial Correlation Representation -/

/-- Three-dimensional isotropic plane-wave Fourier integral on the unit sphere $S^2$. -/
theorem integral_exp_inner_uniformSphere_three (v : EuclideanSpace ℝ (Fin 3)) :
    ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        Complex.exp (I * (⟪v, (u : EuclideanSpace ℝ (Fin 3))⟫ : ℂ))
      ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) = (Real.sinc ‖v‖ : ℂ) := by
  have hmap := map_inner_uniformSphereMeasure
    (by simp : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))) v
  rw [show ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) - 1) / 2 = 1 by simp; norm_num,
    betaMeasure_one_one] at hmap
  have hf : Continuous (fun y : ℝ ↦ Complex.exp (I * (y : ℂ))) := by fun_prop
  rw [← integral_map (continuous_const.inner continuous_subtype_val).aemeasurable
      hf.aestronglyMeasurable, hmap, integral_map (by fun_prop) hf.aestronglyMeasurable,
    integral_uniformMeasure zero_le_one]
  simp only [sub_zero, inv_one, one_smul]; by_cases hv : v = 0; · subst hv; simp
  have hnorm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have hden : 2 * I * (‖v‖ : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) (ofReal_ne_zero.mpr hnorm)
  have hderiv (x : ℝ) : HasDerivAt (fun t ↦ Complex.exp (I * ((‖v‖ * (-1 + 2 * t) : ℝ) : ℂ)) /
      (2 * I * (‖v‖ : ℂ))) (Complex.exp (I * ((‖v‖ * (-1 + 2 * x) : ℝ) : ℂ))) x :=
    (((by simpa [mul_assoc, mul_left_comm, mul_comm] using ((((hasDerivAt_id x).const_mul
      2).const_add (-1)).const_mul ‖v‖).ofReal_comp.const_mul I : HasDerivAt _ (2 * I * ‖v‖)
      x).cexp).div_const _).congr_deriv (mul_div_cancel_right₀ _ hden)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hderiv x)
    ((by fun_prop : Continuous _).intervalIntegrable 0 1),
    show I * ((‖v‖ * (-1 + 2 * (1 : ℝ)) : ℝ) : ℂ) = (‖v‖ : ℂ) * I by push_cast; ring,
    show I * ((‖v‖ * (-1 + 2 * (0 : ℝ)) : ℝ) : ℂ) = ((-‖v‖ : ℝ) : ℂ) * I by push_cast; ring,
    exp_mul_I, exp_mul_I, ← ofReal_cos, ← ofReal_sin, ← ofReal_cos, ← ofReal_sin,
    Real.cos_neg, Real.sin_neg, ofReal_neg, Real.sinc_of_ne_zero hnorm, ofReal_div]
  field_simp [hden, hnorm]; ring
private theorem exp_inner_mul_star (v₁ v₂ u : EuclideanSpace ℝ (Fin 3)) :
    Complex.exp (I * (⟪v₁, u⟫ : ℂ)) * star (Complex.exp (I * (⟪v₂, u⟫ : ℂ))) =
      Complex.exp (I * (⟪v₁ - v₂, u⟫ : ℂ)) := by
  rw [Complex.star_def, ← exp_conj, ← Complex.exp_add]; congr 1
  simp only [map_mul, conj_I, conj_ofReal, inner_sub_left, ofReal_sub]; ring
/-- Complex sphere-integral representation of `spatialCorrEntry`. -/
theorem spatialCorrEntry_coe_eq_integral_uniformSphere (N_h : ℕ) (l w l_0 lam : ℝ) (m n : ℕ) :
    (spatialCorrEntry N_h l w l_0 lam m n : ℂ) =
      ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        Complex.exp (I * (⟪(2 * π / lam) • elemCoord N_h l w l_0 m, (u : _)⟫ : ℂ)) *
          star (Complex.exp (I * (⟪(2 * π / lam) • elemCoord N_h l w l_0 n, (u : _)⟫ : ℂ)))
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) := by
  simp_rw [exp_inner_mul_star, ← smul_sub]
  rw [integral_exp_inner_uniformSphere_three, spatialCorrEntry_def, norm_smul, Real.norm_eq_abs]
  rcases le_total 0 (2 * π / lam) with hc | hc <;>
    [rw [abs_of_nonneg hc]; (rw [abs_of_nonpos hc, neg_mul, Real.sinc_neg])]
/-- Real-part sphere-integral representation of `spatialCorrEntry`. -/
theorem spatialCorrEntry_eq_re_integral_uniformSphere (N_h : ℕ) (l w l_0 lam : ℝ) (m n : ℕ) :
    spatialCorrEntry N_h l w l_0 lam m n =
      (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        Complex.exp (I * (⟪(2 * π / lam) • elemCoord N_h l w l_0 m, (u : _)⟫ : ℂ)) *
          star (Complex.exp (I * (⟪(2 * π / lam) • elemCoord N_h l w l_0 n, (u : _)⟫ : ℂ)))
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))).re := by
  simpa using congrArg Complex.re
    (spatialCorrEntry_coe_eq_integral_uniformSphere N_h l w l_0 lam m n)
/-- Isotropic unit-sphere integral identity for $[\mathbf{R}_{\mathbb{C}}]_{m,n}$. -/
theorem spatialCorrMatrixComplex_eq_integral_uniformSphere (N_h : ℕ) (l w l_0 lam : ℝ) (N : ℕ)
    (m n : Fin N) : spatialCorrMatrixComplex N_h l w l_0 lam N m n =
      ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        Complex.exp (I * (⟪(2 * π / lam) • elemCoord N_h l w l_0 (m.val + 1), (u : _)⟫ : ℂ)) *
          star (Complex.exp (I *
            (⟪(2 * π / lam) • elemCoord N_h l w l_0 (n.val + 1), (u : _)⟫ : ℂ)))
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) := by
  rw [spatialCorrMatrixComplex_apply, spatialCorrMatrix_apply]
  exact spatialCorrEntry_coe_eq_integral_uniformSphere N_h l w l_0 lam (m.val + 1) (n.val + 1)

/-! ### Section 2: Positive Semidefiniteness, Strict Sinc Bound & Strict Positive Definiteness -/

/-- Quadratic-form sphere-integral identity for any finite submatrix of `spatialCorrEntry`. -/
theorem quadForm_spatialCorrSubmatrix_eq_integral {ι : Type*} [Fintype ι] (N_h : ℕ)
    (l w l_0 lam : ℝ) (idx : ι → ℕ) (x : ι → ℂ) :
    let M : Matrix ι ι ℂ :=
      Matrix.of fun m n ↦ (spatialCorrEntry N_h l w l_0 lam (idx m) (idx n) : ℂ)
    star x ⬝ᵥ M.mulVec x = ((∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ‖∑ m : ι, star (x m) * Complex.exp (I *
        (⟪(2 * π / lam) • elemCoord N_h l w l_0 (idx m), (u : _)⟫ : ℂ))‖ ^ 2
      ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) : ℝ) : ℂ) := by
  intro M; let σ := uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))
  let e : ι → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℂ := fun m u ↦
    Complex.exp (I * (⟪(2 * π / lam) • elemCoord N_h l w l_0 (idx m), (u : _)⟫ : ℂ))
  have hti (m n : ι) : Integrable (fun u ↦ star (x m) * x n * (e m u * star (e n u))) σ :=
    (by dsimp [e]; fun_prop : Continuous _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [show star x ⬝ᵥ M.mulVec x = ∑ m : ι, ∑ n : ι, ∫ u, star (x m) * x n * (e m u * star (e n u))
      ∂σ by
    simp only [dotProduct, mulVec, M, Matrix.of_apply, Pi.star_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    rw [spatialCorrEntry_coe_eq_integral_uniformSphere, ← mul_assoc, mul_comm _ (x n),
      ← mul_assoc, ← integral_const_mul]; congr 1; ext u; ring]
  simp_rw [← integral_finsetSum Finset.univ fun n _ ↦ hti _ n]
  rw [← integral_finsetSum Finset.univ (fun m _ ↦ integrable_finsetSum _ fun n _ ↦ hti m n),
    show ((∫ u, ‖∑ m : ι, star (x m) * e m u‖ ^ 2 ∂σ : ℝ) : ℂ) =
      ∫ u, ((‖∑ m : ι, star (x m) * e m u‖ ^ 2 : ℝ) : ℂ) ∂σ from (integral_ofReal (𝕜 := ℂ)).symm]
  refine integral_congr_ae (.of_forall fun u ↦ ?_); dsimp only
  set S : ℂ := ∑ m : ι, star (x m) * e m u
  rw [show ((‖S‖ ^ 2 : ℝ) : ℂ) = S * star S by rw [Complex.star_def, mul_conj, normSq_eq_norm_sq]]
  simp only [S, star_sum, star_mul', star_star, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ by ring
/-- Any finite submatrix of the 3D isotropic spatial correlation kernel is PSD. -/
theorem posSemidef_spatialCorrSubmatrix {ι : Type*} [Finite ι] (N_h : ℕ) (l w l_0 lam : ℝ)
    (idx : ι → ℕ) : (Matrix.of fun m n : ι ↦
      (spatialCorrEntry N_h l w l_0 lam (idx m) (idx n) : ℂ)).PosSemidef := by
  cases nonempty_fintype ι; rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by ext m n; simp [spatialCorrEntry_symm], fun x ↦ ?_⟩
  rw [quadForm_spatialCorrSubmatrix_eq_integral]
  exact zero_le_real.mpr (integral_nonneg fun _ ↦ sq_nonneg _)
/-- The complex spatial correlation matrix $\mathbf{R}_{\mathbb{C}}$ is positive semidefinite. -/
theorem posSemidef_spatialCorrMatrixComplex (N_h : ℕ) (l w l_0 lam : ℝ) (N : ℕ) :
    (spatialCorrMatrixComplex N_h l w l_0 lam N).PosSemidef := by
  rw [show spatialCorrMatrixComplex N_h l w l_0 lam N = Matrix.of fun m n : Fin N ↦
    (spatialCorrEntry N_h l w l_0 lam (m.val + 1) (n.val + 1) : ℂ) by ext m n; simp]
  exact posSemidef_spatialCorrSubmatrix N_h l w l_0 lam (fun m : Fin N ↦ m.val + 1)
/-- Distinct 1-indexed IOS elements ($l, w, \lambda > 0$) satisfy $|[\mathbf{R}]_{m,n}| < 1$. -/
theorem abs_spatialCorrEntry_lt_one_of_ne {N_h m n : ℕ} {l w : ℝ} (l_0 : ℝ) {lam : ℝ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hl : 0 < l) (hw : 0 < w) (hlam : 0 < lam) (hmn : m ≠ n) :
    |spatialCorrEntry N_h l w l_0 lam m n| < 1 := by
  have hx := (mul_pos (div_pos Real.two_pi_pos hlam)
    (norm_sub_elemCoord_pos_of_ne (N_h := N_h) l_0 hm hn hl hw hmn)).ne'
  rw [spatialCorrEntry_def, Real.sinc_of_ne_zero hx, abs_div, div_lt_one (abs_pos.mpr hx)]
  exact Real.abs_sin_lt_abs hx
/-- Distinct element indices $m \ne n$ in `Fin N` satisfy $|[\mathbf{R}]_{m,n}| < 1$. -/
theorem abs_spatialCorrMatrix_lt_one_of_ne {N_h N : ℕ} {l w : ℝ} (l_0 : ℝ) {lam : ℝ}
    (hl : 0 < l) (hw : 0 < w) (hlam : 0 < lam) {m n : Fin N} (hmn : m ≠ n) :
    |spatialCorrMatrix N_h l w l_0 lam N m n| < 1 := by
  rw [spatialCorrMatrix_apply]; exact abs_spatialCorrEntry_lt_one_of_ne l_0
    (Nat.le_add_left 1 _) (Nat.le_add_left 1 _) hl hw hlam
    fun hv ↦ hmn (Fin.ext (Nat.add_right_cancel hv))
private theorem euclidean3_inner (x y : EuclideanSpace ℝ (Fin 3)) :
    ⟪x, y⟫ = x.ofLp 0 * y.ofLp 0 + x.ofLp 1 * y.ofLp 1 + x.ofLp 2 * y.ofLp 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]; simp only [RCLike.inner_apply, conj_trivial]; ring
/-- For $l, w, \lambda > 0$, $\mathbf{R}_{\mathbb{C}}$ is strictly positive definite. -/
theorem posDef_spatialCorrMatrixComplex {N_h : ℕ} {l w : ℝ} (l_0 : ℝ) {lam : ℝ}
    (hl : 0 < l) (hw : 0 < w) (hlam : 0 < lam) (N : ℕ) :
    (spatialCorrMatrixComplex N_h l w l_0 lam N).PosDef := by
  let E := EuclideanSpace ℝ (Fin 3); let σ := uniformSphereMeasure E
  let M := spatialCorrMatrixComplex N_h l w l_0 lam N; rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_spatialCorrMatrixComplex N_h l w l_0 lam N, fun x hx ↦ lt_of_le_of_ne
    ((Matrix.posSemidef_iff_dotProduct_mulVec.mp
      (posSemidef_spatialCorrMatrixComplex N_h l w l_0 lam N)).2 x) fun h0 ↦ hx ?_⟩
  let v : Fin N → E := fun m ↦ (2 * π / lam) • elemCoord N_h l w l_0 (m.val + 1)
  have hg_all (u : Metric.sphere (0 : E) 1) :
      ∑ m : Fin N, star (x m) * Complex.exp (I * (⟪v m, (u : E)⟫ : ℂ)) = 0 := by
    let g : Metric.sphere (0 : E) 1 → ℝ := fun u ↦
      ‖∑ m : Fin N, star (x m) * Complex.exp (I * (⟪v m, (u : E)⟫ : ℂ))‖ ^ 2
    have hquad : star x ⬝ᵥ M.mulVec x = ((∫ u, g u ∂σ : ℝ) : ℂ) := by
      rw [show M = Matrix.of fun m n : Fin N ↦
        (spatialCorrEntry N_h l w l_0 lam (m.val + 1) (n.val + 1) : ℂ) by ext m n; simp [M]]
      exact quadForm_spatialCorrSubmatrix_eq_integral N_h l w l_0 lam
        (fun m : Fin N ↦ m.val + 1) x
    have hsub := σ.support_subset_of_isClosed (isClosed_eq (by fun_prop : Continuous g)
      continuous_const) ((integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
        ((by fun_prop : Continuous g).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))).mp (ofReal_eq_zero.mp (hquad.symm.trans h0.symm)))
    rw [support_uniformSphereMeasure] at hsub
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (hsub (mem_univ u)))
  let d : E := WithLp.toLp 2 ![0, l⁻¹, ((N + 1 : ℝ) / w)]; let α : Fin N → ℝ := fun m ↦ ⟪v m, d⟫
  have hα_inj : Function.Injective α := fun m n hmn ↦ by
    have hinner (k : Fin N) : α k = (2 * π / lam) * ((elemYIndex N_h (k.val + 1) : ℝ) +
        (elemZIndex N_h (k.val + 1) : ℝ) * (N + 1 : ℝ) + l_0 * ((N + 1 : ℝ) / w)) := by
      change ⟪(2 * π / lam) • elemCoord N_h l w l_0 (k.val + 1), d⟫ = _
      rw [inner_smul_left, euclidean3_inner]; simp only [d, conj_trivial, elemCoord_zero,
        elemCoord_one, elemCoord_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      have := hl.ne'; have := hw.ne'; field_simp; ring
    have hnat : elemYIndex N_h (m.val + 1) + elemZIndex N_h (m.val + 1) * (N + 1) =
        elemYIndex N_h (n.val + 1) + elemZIndex N_h (n.val + 1) * (N + 1) :=
      Nat.cast_injective (R := ℝ) (by
        rw [hinner m, hinner n] at hmn
        have := mul_left_cancel₀ (div_pos Real.two_pi_pos hlam).ne' hmn; push_cast; linarith)
    have hy (k : Fin N) : elemYIndex N_h (k.val + 1) < N + 1 := by
      rw [elemYIndex_def, Nat.add_sub_cancel]; exact (Nat.mod_le k.val N_h).trans_lt (by omega)
    have hz : elemZIndex N_h (m.val + 1) = elemZIndex N_h (n.val + 1) := by
      simpa [Nat.add_mul_div_right _ _ (Nat.succ_pos N), Nat.div_eq_of_lt (hy m),
        Nat.div_eq_of_lt (hy n)] using congrArg (· / (N + 1)) hnat
    exact Fin.ext (Nat.add_right_cancel ((elemYZIndex_eq_iff (Nat.le_add_left 1 m.val)
      (Nat.le_add_left 1 n.val)).mp ⟨Nat.add_right_cancel (hz ▸ hnat), hz⟩))
  let e₀ : E := WithLp.toLp 2 ![1, 0, 0]; let R : ℝ := 1 + (N : ℝ) * ‖d‖ + ∑ m : Fin N, |α m|
  have he₀_d : ⟪e₀, d⟫ = 0 := by rw [euclidean3_inner]; simp [e₀, d]
  have he₀_norm : ‖e₀‖ = 1 := by
    rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [e₀]
  have hR_pos : 0 < R := by positivity
  let δ : ℝ := 1 / (2 * R); have hδ_pos : 0 < δ := by positivity
  let β : Fin N → ℂ := fun m ↦ Complex.exp (I * ((α m * δ : ℝ) : ℂ))
  have hβ_inj : Function.Injective β := fun m n hmn ↦ by
    have hle (j : Fin N) : |α j| ≤ ∑ i : Fin N, |α i| :=
      Finset.single_le_sum (fun i _ ↦ abs_nonneg (α i)) (Finset.mem_univ j)
    have hlt : |α m * δ - α n * δ| < 1 := by
      rw [← sub_mul, abs_mul, abs_of_pos hδ_pos,
        show (1 : ℝ) = 2 * R * δ by dsimp [δ]; field_simp [hR_pos.ne']]
      refine mul_lt_mul_of_pos_right ((abs_sub _ _).trans_lt ?_) hδ_pos
      dsimp [R]; linarith [hle m, hle n, mul_nonneg (Nat.cast_nonneg N) (norm_nonneg d)]
    have him := congrArg Complex.im (show Complex.exp (I * ((α m * δ - α n * δ : ℝ) : ℂ)) = 1 by
      dsimp [β] at hmn; rw [ofReal_sub, mul_sub, Complex.exp_sub, hmn]
      exact div_self (Complex.exp_ne_zero _))
    rw [mul_comm I, exp_ofReal_mul_I_im, one_im, ← Real.sin_zero] at him
    exact hα_inj (mul_right_cancel₀ hδ_pos.ne' (sub_eq_zero.mp (Real.injOn_sin
      ⟨by linarith [(abs_lt.mp hlt).1, Real.two_le_pi],
        by linarith [(abs_lt.mp hlt).2, Real.two_le_pi]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ him)))
  have hsum_pow (k : Fin N) : (∑ m : Fin N, star x m * β m ^ (k : ℕ)) = 0 := by
    let s := (k : ℝ) * δ; have hs_nn : 0 ≤ s := mul_nonneg (Nat.cast_nonneg k) hδ_pos.le
    have hsd_le : s * ‖d‖ ≤ 1 := by
      dsimp [s, δ]; rw [mul_one_div, div_mul_eq_mul_div, div_le_one (by positivity)]
      have := Finset.sum_nonneg (fun m (_ : m ∈ Finset.univ) ↦ abs_nonneg (α m))
      have : (k : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr k.isLt.le
      dsimp [R]; nlinarith [norm_nonneg d, mul_le_mul_of_nonneg_right this (norm_nonneg d)]
    let us := Real.sqrt (1 - (s * ‖d‖) ^ 2) • e₀ + s • d
    let u_sph : Metric.sphere (0 : E) 1 := ⟨us, by
      have hs2 : 0 ≤ 1 - (s * ‖d‖) ^ 2 := by nlinarith [mul_nonneg hs_nn (norm_nonneg d)]
      have hsq : ‖us‖ ^ 2 = 1 := by
        rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          Real.norm_of_nonneg hs_nn, he₀_norm, mul_one, Real.sq_sqrt hs2,
          inner_smul_left, inner_smul_right, he₀_d]; ring
      simpa using show ‖us‖ = 1 by nlinarith [norm_nonneg us]⟩
    have hv_us (m : Fin N) : ⟪v m, (u_sph : E)⟫ = α m * s := by
      have hv_e₀ : ⟪v m, e₀⟫ = 0 := by rw [euclidean3_inner]; simp [v, e₀, PiLp.smul_apply]
      change ⟪v m, us⟫ = α m * s; dsimp [us]
      rw [inner_add_right, inner_smul_right, inner_smul_right, hv_e₀, mul_zero, zero_add]
      change s * α m = _; ring
    refine Eq.trans (Finset.sum_congr rfl fun m _ ↦ ?_) (by simpa [hv_us] using hg_all u_sph)
    simp only [Pi.star_apply, β, s, ← Complex.exp_nat_mul]; congr 2; push_cast; ring
  exact star_eq_zero.mp (Matrix.eq_zero_of_mulVec_eq_zero
    (by rw [det_transpose]; exact Matrix.det_vandermonde_ne_zero_iff.mpr hβ_inj)
    (funext fun k ↦ by simpa [mulVec, dotProduct, mul_comm] using hsum_pow k))

/-! ### Section 3: Concrete Phase-Error Probability Measures & Product Phase Laws -/

/-- Single-element symmetric phase-error probability distribution $\nu$ on $\mathbb{R}$. -/
class IsSymmetricPhaseMeasure (ν : Measure ℝ) (ε_u : ℝ) : Prop where
  toIsProbabilityMeasure : IsProbabilityMeasure ν
  integral_cos : ∫ θ, Real.cos θ ∂ν = ε_u
  integral_sin : ∫ θ, Real.sin θ ∂ν = 0
private theorem integrable_of_abs_le_one {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf : AEStronglyMeasurable f μ) (hb : ∀ x, |f x| ≤ 1) :
    Integrable f μ :=
  (integrable_const (1 : ℝ)).mono' hf (.of_forall fun x ↦ (Real.norm_eq_abs _).trans_le (hb x))
/-- Every symmetric phase-error moment factor satisfies $|\epsilon_u| \le 1$. -/
theorem IsSymmetricPhaseMeasure.abs_le_one {ν : Measure ℝ} {ε_u : ℝ}
    (h : IsSymmetricPhaseMeasure ν ε_u) : |ε_u| ≤ 1 := by
  have := h.toIsProbabilityMeasure; rw [← h.integral_cos, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono (integrable_of_abs_le_one
    (μ := ν) (by fun_prop) fun θ ↦ by simpa using Real.abs_cos_le_one θ) (integrable_const 1)
    fun θ ↦ by simpa using Real.abs_cos_le_one θ).trans (by simp))
private theorem isSymmetricPhaseMeasure_withDensity_Icc {a b ε : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hfc : Continuous f) (hfn : ∀ θ, 0 ≤ f θ) (hfi : ∫ θ in a..b, f θ = 1)
    (hcos : ∫ θ in a..b, Real.cos θ * f θ = ε) (hsin : ∫ θ in a..b, Real.sin θ * f θ = 0) :
    IsSymmetricPhaseMeasure
      ((volume.restrict (Icc a b)).withDensity fun θ ↦ ENNReal.ofReal (f θ)) ε where
  toIsProbabilityMeasure := ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hfc.integrableOn_Icc (.of_forall hfn),
    ← restrict_Ioc_eq_restrict_Icc, ← intervalIntegral.integral_of_le hab, hfi,
    ENNReal.ofReal_one]⟩
  integral_cos := by
    rw [integral_withDensity_ofReal hfc.measurable.aemeasurable (.of_forall hfn),
      ← restrict_Ioc_eq_restrict_Icc, ← intervalIntegral.integral_of_le hab, ← hcos]
    exact intervalIntegral.integral_congr fun θ _ ↦ mul_comm (f θ) (Real.cos θ)
  integral_sin := by
    rw [integral_withDensity_ofReal hfc.measurable.aemeasurable (.of_forall hfn),
      ← restrict_Ioc_eq_restrict_Icc, ← intervalIntegral.integral_of_le hab, ← hsin]
    exact intervalIntegral.integral_congr fun θ _ ↦ mul_comm (f θ) (Real.sin θ)
/-- Single-element von Mises phase-error probability measure on $[-\pi, \pi]$. -/
def vonMisesSinglePhaseMeasure (κ : ℝ) : Measure ℝ :=
  (volume.restrict (Icc (-π) π)).withDensity fun θ ↦ ENNReal.ofReal (vonMisesPhaseErrorPDF κ θ)
theorem vonMisesSinglePhaseMeasure_def (κ : ℝ) : vonMisesSinglePhaseMeasure κ =
    (volume.restrict (Icc (-π) π)).withDensity
      fun θ ↦ ENNReal.ofReal (vonMisesPhaseErrorPDF κ θ) := by rfl
theorem isSymmetricPhaseMeasure_vonMises (κ : ℝ) :
    IsSymmetricPhaseMeasure (vonMisesSinglePhaseMeasure κ) (vonMisesPhaseFactor κ) :=
  isSymmetricPhaseMeasure_withDensity_Icc (by linarith [Real.pi_pos])
    (by rw [funext (vonMisesPhaseErrorPDF_def κ)]; fun_prop)
    (fun θ ↦ (vonMisesPhaseErrorPDF_pos κ θ).le) (integral_vonMisesPhaseErrorPDF κ)
    (integral_cos_mul_vonMisesPhaseErrorPDF κ) (integral_sin_mul_vonMisesPhaseErrorPDF κ)
scoped instance isProbabilityMeasure_vonMisesSinglePhaseMeasure (κ : ℝ) :
    IsProbabilityMeasure (vonMisesSinglePhaseMeasure κ) :=
  (isSymmetricPhaseMeasure_vonMises κ).toIsProbabilityMeasure
/-- Single-element $b$-bit uniform phase quantization error probability measure. -/
def quantizationSinglePhaseMeasure (b : ℝ) : Measure ℝ :=
  (volume.restrict (Icc (-quantizationHalfWidth b) (quantizationHalfWidth b))).withDensity
    fun _ ↦ ENNReal.ofReal ((2 : ℝ) ^ b / (2 * π))
theorem quantizationSinglePhaseMeasure_def (b : ℝ) : quantizationSinglePhaseMeasure b =
    (volume.restrict (Icc (-quantizationHalfWidth b) (quantizationHalfWidth b))).withDensity
      fun _ ↦ ENNReal.ofReal ((2 : ℝ) ^ b / (2 * π)) := by rfl
theorem isSymmetricPhaseMeasure_quantization (b : ℝ) :
    IsSymmetricPhaseMeasure (quantizationSinglePhaseMeasure b) (quantizationPhaseFactor b) :=
  isSymmetricPhaseMeasure_withDensity_Icc (by linarith [quantizationHalfWidth_pos b])
    continuous_const (fun _ ↦ by positivity) (integral_quantizationPhaseErrorPDF_support b)
    (integral_cos_mul_quantizationPhaseErrorPDF_support b)
    (integral_sin_mul_quantizationPhaseErrorPDF_support b)
scoped instance isProbabilityMeasure_quantizationSinglePhaseMeasure (b : ℝ) :
    IsProbabilityMeasure (quantizationSinglePhaseMeasure b) :=
  (isSymmetricPhaseMeasure_quantization b).toIsProbabilityMeasure
/-- Single-element uniform phase-error probability measure on $[-\pi, \pi]$. -/
def uniformSinglePhaseMeasure : Measure ℝ := vonMisesSinglePhaseMeasure 0
theorem uniformSinglePhaseMeasure_def :
    uniformSinglePhaseMeasure = vonMisesSinglePhaseMeasure 0 := by rfl
scoped instance isProbabilityMeasure_uniformSinglePhaseMeasure :
    IsProbabilityMeasure uniformSinglePhaseMeasure := by
  rw [uniformSinglePhaseMeasure_def]; infer_instance
theorem isSymmetricPhaseMeasure_uniform :
    IsSymmetricPhaseMeasure uniformSinglePhaseMeasure 0 := by
  simpa [uniformSinglePhaseMeasure_def, vonMisesPhaseFactor_zero] using
    isSymmetricPhaseMeasure_vonMises 0
/-- Zero complex circular moment $\int e^{i\theta} \, d\nu_{\mathrm{unif}}(\theta) = 0$. -/
theorem integral_exp_mul_I_uniformSinglePhaseMeasure :
    ∫ θ, Complex.exp (I * (θ : ℂ)) ∂uniformSinglePhaseMeasure = 0 := by
  have hsymm := isSymmetricPhaseMeasure_uniform
  have hc : (∫ a, (Real.cos a : ℂ) ∂uniformSinglePhaseMeasure) =
      ((∫ a, Real.cos a ∂uniformSinglePhaseMeasure : ℝ) : ℂ) := integral_ofReal (𝕜 := ℂ)
  have hs : (∫ a, (Real.sin a : ℂ) ∂uniformSinglePhaseMeasure) =
      ((∫ a, Real.sin a ∂uniformSinglePhaseMeasure : ℝ) : ℂ) := integral_ofReal (𝕜 := ℂ)
  rw [show (fun θ : ℝ ↦ Complex.exp (I * (θ : ℂ))) = fun θ ↦ (Real.cos θ : ℂ) +
        I * (Real.sin θ : ℂ) by ext θ; rw [mul_comm I, exp_mul_I]; simp [mul_comm],
    integral_add (integrable_of_abs_le_one (by fun_prop) Real.abs_cos_le_one).ofReal
      ((integrable_of_abs_le_one (by fun_prop) Real.abs_sin_le_one).ofReal.const_mul _),
    integral_const_mul, hc, hs, hsymm.integral_cos, hsymm.integral_sin]; simp
/-- Circular shift invariance of the unit-circle pushforward under `uniformSinglePhaseMeasure`. -/
theorem map_exp_add_uniformSinglePhaseMeasure (α : ℝ) :
    uniformSinglePhaseMeasure.map (fun θ : ℝ ↦ Complex.exp (I * ((θ + α : ℝ) : ℂ))) =
      uniformSinglePhaseMeasure.map (fun θ : ℝ ↦ Complex.exp (I * (θ : ℂ))) := by
  let _ : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
  let q : ℝ → AddCircle (2 * π) := QuotientAddGroup.mk
  have hmp_q := AddCircle.measurePreserving_mk (2 * π) (-π); have hq_meas := hmp_q.measurable
  have hunif : uniformSinglePhaseMeasure =
      ENNReal.ofReal ((2 * π)⁻¹) • volume.restrict (Ioc (-π) (-π + 2 * π)) := by
    rw [uniformSinglePhaseMeasure_def, vonMisesSinglePhaseMeasure_def,
      show (fun θ : ℝ ↦ ENNReal.ofReal (vonMisesPhaseErrorPDF 0 θ)) =
        fun _ ↦ ENNReal.ofReal ((2 * π)⁻¹) by ext θ; simp [vonMisesPhaseErrorPDF_def],
      withDensity_const, ← restrict_Ioc_eq_restrict_Icc, show -π + 2 * π = π by ring]
  have hmap_q : uniformSinglePhaseMeasure.map q =
      ENNReal.ofReal ((2 * π)⁻¹) • (volume : Measure (AddCircle (2 * π))) := by
    rw [hunif, Measure.map_smul, hmp_q.map_eq]; exact hq_meas.aemeasurable
  have hfour (x : ℝ) : Complex.exp (I * (x : ℂ)) = (fourier (T := 2 * π) 1) (q x) := by
    change _ = (fourier (T := 2 * π) 1) (x : AddCircle (2 * π)); rw [fourier_coe_apply]; congr 1
    have h2pi : (2 * π : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
    push_cast; field_simp [h2pi]
  have hf_meas : Measurable (fourier (T := 2 * π) 1) := (fourier 1).continuous.measurable
  have hadd_meas : Measurable fun z : AddCircle (2 * π) ↦ z + q α :=
    (continuous_id.add continuous_const).measurable
  rw [show (fun θ : ℝ ↦ Complex.exp (I * ((θ + α : ℝ) : ℂ))) =
        (fourier (T := 2 * π) 1) ∘ (fun z ↦ z + q α) ∘ q by
        ext θ; simp only [Function.comp_apply, hfour]; rfl,
    show (fun θ : ℝ ↦ Complex.exp (I * (θ : ℂ))) = (fourier (T := 2 * π) 1) ∘ q by
      ext θ; exact hfour θ,
    ← Measure.map_map hf_meas (hadd_meas.comp hq_meas), ← Measure.map_map hadd_meas hq_meas,
    ← Measure.map_map hf_meas hq_meas, hmap_q, Measure.map_smul, map_add_right_eq_self]
  exact hadd_meas.aemeasurable
/-- Single-element perfect phase-adjustment measure $\delta_0$. -/
def perfectSinglePhaseMeasure : Measure ℝ := Measure.dirac 0
theorem perfectSinglePhaseMeasure_def : perfectSinglePhaseMeasure = Measure.dirac 0 := by rfl
scoped instance isProbabilityMeasure_perfectSinglePhaseMeasure :
    IsProbabilityMeasure perfectSinglePhaseMeasure := by
  rw [perfectSinglePhaseMeasure_def]; infer_instance
theorem isSymmetricPhaseMeasure_perfect : IsSymmetricPhaseMeasure perfectSinglePhaseMeasure 1 :=
  ⟨inferInstance,
    by simp [perfectSinglePhaseMeasure_def], by simp [perfectSinglePhaseMeasure_def]⟩
/-- Product probability law $\nu^{\otimes N}$ on $\mathbb{R}^N$ for i.i.d. phase errors. -/
def phaseVecLaw (ν : Measure ℝ) (N : ℕ) : Measure (Fin N → ℝ) := Measure.pi (fun _ : Fin N ↦ ν)
theorem phaseVecLaw_def (ν : Measure ℝ) (N : ℕ) :
    phaseVecLaw ν N = Measure.pi (fun _ ↦ ν) := by rfl
scoped instance isProbabilityMeasure_phaseVecLaw (ν : Measure ℝ) [IsProbabilityMeasure ν] (N : ℕ) :
    IsProbabilityMeasure (phaseVecLaw ν N) := by rw [phaseVecLaw_def]; infer_instance
private theorem integral_pair_phaseVecLaw (ν : Measure ℝ) [IsProbabilityMeasure ν] {N : ℕ}
    {n i : Fin N} (hni : n ≠ i) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    ∫ φ, f (φ n) * g (φ i) ∂phaseVecLaw ν N = (∫ θ, f θ ∂ν) * (∫ θ, g θ ∂ν) := by
  rw [phaseVecLaw_def]; have hmp := TauCeti.measurePreserving_eval_pair (fun _ : Fin N ↦ ν) hni
  have hfg : Continuous (fun p : ℝ × ℝ ↦ f p.1 * g p.2) :=
    (hf.comp continuous_fst).mul (hg.comp continuous_snd)
  rw [← integral_map hmp.measurable.aemeasurable hfg.aestronglyMeasurable, hmp.map_eq,
    integral_prod_mul]
theorem integrable_cos_mul_cos_phaseVecLaw (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {N : ℕ} (n i : Fin N) :
    Integrable (fun φ : Fin N → ℝ ↦ Real.cos (φ n) * Real.cos (φ i)) (phaseVecLaw ν N) :=
  integrable_of_abs_le_one (by fun_prop) fun φ ↦ by
    rw [abs_mul]; exact (mul_le_mul (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
      (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
theorem integrable_sin_mul_sin_phaseVecLaw (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {N : ℕ} (n i : Fin N) :
    Integrable (fun φ : Fin N → ℝ ↦ Real.sin (φ n) * Real.sin (φ i)) (phaseVecLaw ν N) :=
  integrable_of_abs_le_one (by fun_prop) fun φ ↦ by
    rw [abs_mul]; exact (mul_le_mul (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
      (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
/-- Off-diagonal cosine-product expectation $\mathbb{E}[\cos\phi_n \cos\phi_i] = \epsilon_u^2$. -/
theorem integral_cos_mul_cos_phaseVecLaw {ν : Measure ℝ} {ε_u : ℝ}
    (hν : IsSymmetricPhaseMeasure ν ε_u) {N : ℕ} {n i : Fin N} (hni : n ≠ i) :
    ∫ φ, Real.cos (φ n) * Real.cos (φ i) ∂phaseVecLaw ν N = ε_u ^ 2 := by
  have := hν.toIsProbabilityMeasure; rw [integral_pair_phaseVecLaw ν hni
    Real.continuous_cos Real.continuous_cos, hν.integral_cos, sq]
theorem integral_sin_mul_sin_phaseVecLaw {ν : Measure ℝ} {ε_u : ℝ}
    (hν : IsSymmetricPhaseMeasure ν ε_u) {N : ℕ} {n i : Fin N} (hni : n ≠ i) :
    ∫ φ, Real.sin (φ n) * Real.sin (φ i) ∂phaseVecLaw ν N = 0 := by
  have := hν.toIsProbabilityMeasure; rw [integral_pair_phaseVecLaw ν hni
    Real.continuous_sin Real.continuous_sin, hν.integral_sin, mul_zero]
theorem integral_cos_sin_phaseVecLaw {ν : Measure ℝ} {ε_u : ℝ}
    (hν : IsSymmetricPhaseMeasure ν ε_u) {N : ℕ} {n i : Fin N} (hni : n ≠ i) :
    ∫ φ, Real.cos (φ n) * Real.sin (φ i) ∂phaseVecLaw ν N = 0 := by
  have := hν.toIsProbabilityMeasure; rw [integral_pair_phaseVecLaw ν hni
    Real.continuous_cos Real.continuous_sin, hν.integral_sin, mul_zero]

/-! ### Section 4: Multi-User Finite-$N$ Channel Laws, Positivity & Moment Bounds -/

/-- Uncorrelated Rayleigh fading law $\mathcal{CN}(\mathbf{0}_N, \mathbf{I}_N)$. -/
def uncorrFadingLaw (N : ℕ) : Measure (Fin N → ℂ) :=
  properComplexGaussianMeasure 0 (1 : Matrix (Fin N) (Fin N) ℂ)
theorem uncorrFadingLaw_def (N : ℕ) :
    uncorrFadingLaw N = properComplexGaussianMeasure 0 (1 : Matrix (Fin N) (Fin N) ℂ) := by rfl
scoped instance isProbabilityMeasure_uncorrFadingLaw (N : ℕ) :
    IsProbabilityMeasure (uncorrFadingLaw N) := by rw [uncorrFadingLaw_def]; infer_instance
/-- Half-wavelength linear array ($N_h = 1$, $w = \lambda / 2$) matches `uncorrFadingLaw`. -/
theorem fadingLaw_linear_halfWavelength_eq_uncorrFadingLaw (l l_0 : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (N : ℕ) : fadingLaw 1 l (lam / 2) l_0 lam N = uncorrFadingLaw N := by
  rw [fadingLaw_def, uncorrFadingLaw_def]; congr 1; ext m n
  rw [spatialCorrMatrixComplex_apply, spatialCorrMatrix_linear_halfWavelength_eq_one l l_0 hlam N]
  by_cases hmn : m = n <;> simp [Matrix.one_apply, hmn]
/-- Single-user cascaded sample $(\mathbf{u}, (\mathbf{h}, \boldsymbol{\phi}))$. -/
abbrev SingleUserSample (N : ℕ) := (Fin N → ℂ) × ((Fin N → ℂ) × (Fin N → ℝ))
/-- Product law on `SingleUserSample N` with proper complex Gaussian channels $C_1, C_2$. -/
abbrev singleUserGaussianLaw {N : ℕ} (C₁ C₂ : Matrix (Fin N) (Fin N) ℂ)
    (ν_phi : Measure (Fin N → ℝ)) : Measure (SingleUserSample N) :=
  (properComplexGaussianMeasure 0 C₁).prod ((properComplexGaussianMeasure 0 C₂).prod ν_phi)
/-- Two-user tuple
$(\mathbf{h}, \mathbf{g}, \mathbf{r}, \boldsymbol{\phi}^t, \boldsymbol{\phi}^r)$. -/
abbrev TwoUserSample (N : ℕ) :=
  (Fin N → ℂ) × (Fin N → ℂ) × (Fin N → ℂ) × (Fin N → ℝ) × (Fin N → ℝ)
/-- Joint product law on `TwoUserSample N` with correlated fading `fadingLaw`. -/
def twoUserLaw (N_h : ℕ) (l w l_0 lam : ℝ) (ν_t ν_r : Measure ℝ) (N : ℕ) :
    Measure (TwoUserSample N) :=
  let μ_f := fadingLaw N_h l w l_0 lam N
  μ_f.prod (μ_f.prod (μ_f.prod ((phaseVecLaw ν_t N).prod (phaseVecLaw ν_r N))))
theorem twoUserLaw_def (N_h : ℕ) (l w l_0 lam : ℝ) (ν_t ν_r : Measure ℝ) (N : ℕ) :
    twoUserLaw N_h l w l_0 lam ν_t ν_r N = (fadingLaw N_h l w l_0 lam N).prod
      ((fadingLaw N_h l w l_0 lam N).prod ((fadingLaw N_h l w l_0 lam N).prod
        ((phaseVecLaw ν_t N).prod (phaseVecLaw ν_r N)))) := by rfl
scoped instance isProbabilityMeasure_twoUserLaw (N_h : ℕ) (l w l_0 lam : ℝ) (ν_t ν_r : Measure ℝ)
    [IsProbabilityMeasure ν_t] [IsProbabilityMeasure ν_r] (N : ℕ) :
    IsProbabilityMeasure (twoUserLaw N_h l w l_0 lam ν_t ν_r N) := by
  rw [twoUserLaw_def]; infer_instance
/-- Joint product law on `TwoUserSample N` under uncorrelated fading `uncorrFadingLaw`. -/
def uncorrTwoUserLaw (ν_t ν_r : Measure ℝ) (N : ℕ) : Measure (TwoUserSample N) :=
  let μ_f := uncorrFadingLaw N
  μ_f.prod (μ_f.prod (μ_f.prod ((phaseVecLaw ν_t N).prod (phaseVecLaw ν_r N))))
theorem uncorrTwoUserLaw_def (ν_t ν_r : Measure ℝ) (N : ℕ) :
    uncorrTwoUserLaw ν_t ν_r N = (uncorrFadingLaw N).prod ((uncorrFadingLaw N).prod
      ((uncorrFadingLaw N).prod ((phaseVecLaw ν_t N).prod (phaseVecLaw ν_r N)))) := by rfl
scoped instance isProbabilityMeasure_uncorrTwoUserLaw (ν_t ν_r : Measure ℝ)
    [IsProbabilityMeasure ν_t] [IsProbabilityMeasure ν_r] (N : ℕ) :
    IsProbabilityMeasure (uncorrTwoUserLaw ν_t ν_r N) := by
  rw [uncorrTwoUserLaw_def]; infer_instance
/-- Uncorrelated two-user law equals the correlated law for a linear half-wavelength array. -/
theorem uncorrTwoUserLaw_eq_twoUserLaw (ν_t ν_r : Measure ℝ) (N : ℕ) :
    uncorrTwoUserLaw ν_t ν_r N = twoUserLaw 1 1 (1 / 2) 0 1 ν_t ν_r N := by
  rw [uncorrTwoUserLaw_def, twoUserLaw_def,
    fadingLaw_linear_halfWavelength_eq_uncorrFadingLaw 1 0 zero_lt_one N]
/-- Transmitting user $T$'s composite channel gain $H_t$ on `TwoUserSample N`. -/
def twoUserGainT {N : ℕ} (ω : TwoUserSample N) : ℝ := compositeGain ω.2.1 ω.1 ω.2.2.2.1
/-- Reflecting user $R$'s composite channel gain $H_r$ on `TwoUserSample N`. -/
def twoUserGainR {N : ℕ} (ω : TwoUserSample N) : ℝ := compositeGain ω.2.2.1 ω.1 ω.2.2.2.2
@[simp, grind =] theorem twoUserGainT_apply {N : ℕ} (ω : TwoUserSample N) :
    twoUserGainT ω = compositeGain ω.2.1 ω.1 ω.2.2.2.1 := by rfl
@[simp, grind =] theorem twoUserGainR_apply {N : ℕ} (ω : TwoUserSample N) :
    twoUserGainR ω = compositeGain ω.2.2.1 ω.1 ω.2.2.2.2 := by rfl
/-- Four-user sample $(\mathbf{h}, \mathbf{g}, \mathbf{r}, \mathbf{g}', \mathbf{r}',
\boldsymbol{\phi}^t, \boldsymbol{\phi}^r, \boldsymbol{\phi}^{t'}, \boldsymbol{\phi}^{r'})$. -/
abbrev FourUserSample (N : ℕ) :=
  (Fin N → ℂ) × (Fin N → ℂ) × (Fin N → ℂ) × (Fin N → ℂ) × (Fin N → ℂ) ×
    (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ)
/-- Joint product law on `FourUserSample N` with uniform phase laws on paired users $T', R'$. -/
def fourUserLaw (N_h : ℕ) (l w l_0 lam : ℝ) (ν_t ν_r : Measure ℝ) (N : ℕ) :
    Measure (FourUserSample N) :=
  let μ_f := fadingLaw N_h l w l_0 lam N; let μ_u := phaseVecLaw uniformSinglePhaseMeasure N
  μ_f.prod (μ_f.prod (μ_f.prod (μ_f.prod (μ_f.prod
    ((phaseVecLaw ν_t N).prod ((phaseVecLaw ν_r N).prod (μ_u.prod μ_u)))))))
theorem fourUserLaw_def (N_h : ℕ) (l w l_0 lam : ℝ) (ν_t ν_r : Measure ℝ) (N : ℕ) :
    fourUserLaw N_h l w l_0 lam ν_t ν_r N = (fadingLaw N_h l w l_0 lam N).prod
      ((fadingLaw N_h l w l_0 lam N).prod ((fadingLaw N_h l w l_0 lam N).prod
        ((fadingLaw N_h l w l_0 lam N).prod ((fadingLaw N_h l w l_0 lam N).prod
          ((phaseVecLaw ν_t N).prod ((phaseVecLaw ν_r N).prod ((phaseVecLaw
            uniformSinglePhaseMeasure N).prod (phaseVecLaw uniformSinglePhaseMeasure N)))))))) :=
  by rfl
scoped instance isProbabilityMeasure_fourUserLaw (N_h : ℕ) (l w l_0 lam : ℝ) (ν_t ν_r : Measure ℝ)
    [IsProbabilityMeasure ν_t] [IsProbabilityMeasure ν_r] (N : ℕ) :
    IsProbabilityMeasure (fourUserLaw N_h l w l_0 lam ν_t ν_r N) := by
  rw [fourUserLaw_def]; infer_instance
/-- User $T$'s composite gain $H_t$ on `FourUserSample N`. -/
def fourUserGainT {N : ℕ} (ω : FourUserSample N) : ℝ := compositeGain ω.2.1 ω.1 ω.2.2.2.2.2.1
/-- User $R$'s composite gain $H_r$ on `FourUserSample N`. -/
def fourUserGainR {N : ℕ} (ω : FourUserSample N) : ℝ := compositeGain ω.2.2.1 ω.1 ω.2.2.2.2.2.2.1
/-- User $T'$'s composite gain $H_{t'}$ on `FourUserSample N`. -/
def fourUserGainTPrime {N : ℕ} (ω : FourUserSample N) : ℝ :=
  compositeGain ω.2.2.2.1 ω.1 ω.2.2.2.2.2.2.2.1
/-- User $R'$'s composite gain $H_{r'}$ on `FourUserSample N`. -/
def fourUserGainRPrime {N : ℕ} (ω : FourUserSample N) : ℝ :=
  compositeGain ω.2.2.2.2.1 ω.1 ω.2.2.2.2.2.2.2.2
@[simp, grind =] theorem fourUserGainT_apply {N : ℕ} (ω : FourUserSample N) :
    fourUserGainT ω = compositeGain ω.2.1 ω.1 ω.2.2.2.2.2.1 := by rfl
@[simp, grind =] theorem fourUserGainR_apply {N : ℕ} (ω : FourUserSample N) :
    fourUserGainR ω = compositeGain ω.2.2.1 ω.1 ω.2.2.2.2.2.2.1 := by rfl
@[simp, grind =] theorem fourUserGainTPrime_apply {N : ℕ} (ω : FourUserSample N) :
    fourUserGainTPrime ω = compositeGain ω.2.2.2.1 ω.1 ω.2.2.2.2.2.2.2.1 := by rfl
@[simp, grind =] theorem fourUserGainRPrime_apply {N : ℕ} (ω : FourUserSample N) :
    fourUserGainRPrime ω = compositeGain ω.2.2.2.2.1 ω.1 ω.2.2.2.2.2.2.2.2 := by rfl
private theorem mp_extract_triple {α₁ β α₂ α₃ : Type*} [MeasurableSpace α₁] [MeasurableSpace β]
    [MeasurableSpace α₂] [MeasurableSpace α₃] {μ₁ : Measure α₁} {μ_β : Measure β}
    {μ₂ : Measure α₂} {μ₃ : Measure α₃} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ_β]
    [IsProbabilityMeasure μ₂] [IsProbabilityMeasure μ₃] {f : β → α₂ × α₃}
    (hf : MeasurePreserving f μ_β (μ₂.prod μ₃)) :
    MeasurePreserving (fun p : α₁ × β ↦ ((f p.2).1, (p.1, (f p.2).2)))
      (μ₁.prod μ_β) (μ₂.prod (μ₁.prod μ₃)) :=
  ((measurePreserving_prodAssoc μ₂ μ₁ μ₃).comp ((Measure.measurePreserving_swap.prod
    (MeasurePreserving.id μ₃)).comp (measurePreserving_prodAssoc μ₁ μ₂ μ₃).symm)).comp
    ((MeasurePreserving.id μ₁).prod hf)
private theorem twoUser_mp_pair {α₁ α₂ γ : Type*} [MeasurableSpace α₁] [MeasurableSpace α₂]
    [MeasurableSpace γ] (μ : Measure α₁) (ν₁ : Measure α₂) (ν₂ : Measure γ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] :
    MeasurePreserving (fun ω : α₁ × α₁ × α₁ × α₂ × γ ↦ (ω.2.1, (ω.1, ω.2.2.2.1)))
      (μ.prod (μ.prod (μ.prod (ν₁.prod ν₂)))) (μ.prod (μ.prod ν₁)) ∧
    MeasurePreserving (fun ω : α₁ × α₁ × α₁ × α₂ × γ ↦ (ω.2.2.1, (ω.1, ω.2.2.2.2)))
      (μ.prod (μ.prod (μ.prod (ν₁.prod ν₂)))) (μ.prod (μ.prod ν₂)) :=
  ⟨mp_extract_triple ((MeasurePreserving.id _).prod
    (measurePreserving_fst.comp measurePreserving_snd)),
   mp_extract_triple (((MeasurePreserving.id _).prod measurePreserving_snd).comp
    measurePreserving_snd)⟩
private theorem fourUser_mp_tuple {α β γ δ η : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] [MeasurableSpace η] (μ : Measure α) (ν₁ : Measure β)
    (ν₂ : Measure γ) (ν₃ : Measure δ) (ν₄ : Measure η) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] [IsProbabilityMeasure ν₃]
    [IsProbabilityMeasure ν₄] :
    MeasurePreserving (fun ω : α × α × α × α × α × β × γ × δ × η ↦ (ω.2.1, (ω.1, ω.2.2.2.2.2.1)))
      (μ.prod (μ.prod (μ.prod (μ.prod (μ.prod (ν₁.prod (ν₂.prod (ν₃.prod ν₄))))))))
      (μ.prod (μ.prod ν₁)) ∧
    MeasurePreserving (fun ω : α × α × α × α × α × β × γ × δ × η ↦
      (ω.2.2.1, (ω.1, ω.2.2.2.2.2.2.1))) (μ.prod (μ.prod (μ.prod (μ.prod (μ.prod (ν₁.prod
        (ν₂.prod (ν₃.prod ν₄)))))))) (μ.prod (μ.prod ν₂)) ∧
    MeasurePreserving (fun ω : α × α × α × α × α × β × γ × δ × η ↦
      (ω.2.2.2.1, (ω.1, ω.2.2.2.2.2.2.2.1))) (μ.prod (μ.prod (μ.prod (μ.prod (μ.prod (ν₁.prod
        (ν₂.prod (ν₃.prod ν₄)))))))) (μ.prod (μ.prod ν₃)) ∧
    MeasurePreserving (fun ω : α × α × α × α × α × β × γ × δ × η ↦
      (ω.2.2.2.2.1, (ω.1, ω.2.2.2.2.2.2.2.2))) (μ.prod (μ.prod (μ.prod (μ.prod (μ.prod (ν₁.prod
        (ν₂.prod (ν₃.prod ν₄)))))))) (μ.prod (μ.prod ν₄)) :=
  ⟨mp_extract_triple ((MeasurePreserving.id μ).prod ((measurePreserving_fst (μ := ν₁)).comp
      ((measurePreserving_snd (μ := μ)).comp ((measurePreserving_snd (μ := μ)).comp
        (measurePreserving_snd (μ := μ)))))),
    mp_extract_triple (((MeasurePreserving.id μ).prod ((measurePreserving_fst (μ := ν₂)).comp
      ((measurePreserving_snd (μ := ν₁)).comp ((measurePreserving_snd (μ := μ)).comp
        (measurePreserving_snd (μ := μ)))))).comp (measurePreserving_snd (μ := μ))),
    mp_extract_triple ((((MeasurePreserving.id μ).prod ((measurePreserving_fst (μ := ν₃)).comp
      ((measurePreserving_snd (μ := ν₂)).comp ((measurePreserving_snd (μ := ν₁)).comp
        (measurePreserving_snd (μ := μ)))))).comp (measurePreserving_snd (μ := μ))).comp
      (measurePreserving_snd (μ := μ))),
    mp_extract_triple (((((MeasurePreserving.id μ).prod ((measurePreserving_snd (μ := ν₃)).comp
      ((measurePreserving_snd (μ := ν₂)).comp (measurePreserving_snd (μ := ν₁))))).comp
        (measurePreserving_snd (μ := μ))).comp (measurePreserving_snd (μ := μ))).comp
      (measurePreserving_snd (μ := μ)))⟩
private theorem volume_zero_of_norm_cons_eq {M : ℕ} {S : Set (Fin (M + 1) → ℂ)}
    (hS : MeasurableSet S) (r : (Fin M → ℂ) → ℝ)
    (hr : ∀ z : ℂ, ∀ w : Fin M → ℂ, Fin.cons z w ∈ S → ‖z‖ = r w) :
    (volume : Measure (Fin (M + 1) → ℂ)) S = 0 := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (M + 1) ↦ ℂ) 0
  rw [← (volume_preserving_piFinSuccAbove (fun _ : Fin (M + 1) ↦ ℂ) 0).symm.map_eq,
    Measure.map_apply e.symm.measurable hS]; change (volume.prod volume) (e.symm ⁻¹' S) = 0
  rw [Measure.prod_apply_symm (e.symm.measurable hS)]
  simp_rw [show ∀ w : Fin M → ℂ, (volume : Measure ℂ) ((fun z ↦ (z, w)) ⁻¹' (e.symm ⁻¹' S)) = 0
    from fun w ↦ measure_mono_null (fun z hz ↦ by
      simp only [e, mem_preimage, MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons] at hz
      simp [hr z w hz]) (Measure.addHaar_sphere volume (0 : ℂ) (r w)), lintegral_zero]
/-- Under $C \succ 0$ ($N \ge 1$) and any phase law $\nu_\phi$, `compositeGain` is a.s. positive.
-/
theorem ae_compositeGain_pos_of_posDef {N : ℕ} (hN : 1 ≤ N) {C : Matrix (Fin N) (Fin N) ℂ}
    (hC : C.PosDef) (ν_phi : Measure (Fin N → ℝ)) [IsProbabilityMeasure ν_phi] :
    ∀ᵐ p : SingleUserSample N ∂singleUserGaussianLaw C C ν_phi,
      0 < compositeGain p.1 p.2.1 p.2.2 := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  let μ_G := properComplexGaussianMeasure 0 C
  have hac : μ_G ≪ volume := by
    change properComplexGaussianMeasure 0 C ≪ volume
    rw [properComplexGaussianMeasure_eq_withDensity 0 hC]
    exact withDensity_absolutelyContinuous _ _
  have hh0_null : μ_G {h | h 0 = 0} = 0 := hac (volume_zero_of_norm_cons_eq (isClosed_eq
    (continuous_apply 0) continuous_const).measurableSet (fun _ ↦ 0) fun z w hz ↦ by
      change Fin.cons (α := fun _ ↦ ℂ) z w 0 = 0 at hz; rw [Fin.cons_zero] at hz; simp [hz])
  have hslice_null {h : Fin (M + 1) → ℂ} (hh : h 0 ≠ 0) (φ : Fin (M + 1) → ℝ) :
      μ_G {u | compositeGain u h φ = 0} = 0 := by
    refine hac (volume_zero_of_norm_cons_eq (isClosed_eq (by
      simp_rw [compositeGain_def]; fun_prop : Continuous fun u ↦ compositeGain u h φ)
      continuous_const).measurableSet
      (fun w ↦ ‖∑ j : Fin M, ((‖w j‖ * ‖h j.succ‖ : ℝ) : ℂ) *
        Complex.exp (I * (φ j.succ : ℂ))‖ / ‖h 0‖) fun z w hzw ↦ ?_)
    change compositeGain (Fin.cons z w) h φ = 0 at hzw
    simp only [compositeGain_def, sq_eq_zero_iff, norm_eq_zero, Fin.sum_univ_succ, Fin.cons_zero,
      Fin.cons_succ] at hzw
    have hn := congrArg norm (eq_neg_of_add_eq_zero_left hzw)
    rw [norm_mul, norm_real, Real.norm_of_nonneg (by positivity), mul_comm I,
      norm_exp_ofReal_mul_I, mul_one, norm_neg] at hn
    exact eq_div_of_mul_eq (norm_ne_zero_iff.mpr hh) hn
  let Z : Set (SingleUserSample (M + 1)) := {p | compositeGain p.1 p.2.1 p.2.2 = 0}
  have hZ_null : (μ_G.prod (μ_G.prod ν_phi)) Z = 0 := by
    rw [Measure.prod_apply_symm
      (isClosed_eq (by simp_rw [compositeGain_def]; fun_prop) continuous_const).measurableSet]
    have hq0 : (μ_G.prod ν_phi) {q | q.1 0 = 0} = 0 := by
      rw [show {q : (Fin (M + 1) → ℂ) × (Fin (M + 1) → ℝ) | q.1 0 = 0} = {h | h 0 = 0} ×ˢ univ by
        ext q; simp, Measure.prod_prod, hh0_null, zero_mul]
    have hae : ∀ᵐ q ∂μ_G.prod ν_phi, μ_G ((fun u ↦ (u, q)) ⁻¹' Z) = 0 := by
      filter_upwards [compl_mem_ae_iff.mpr hq0] with q hq using hslice_null hq q.2
    rw [lintegral_congr_ae hae, lintegral_zero]
  filter_upwards [compl_mem_ae_iff.mpr hZ_null] with p hp
  exact (compositeGain_nonneg p.1 p.2.1 p.2.2).lt_of_ne' hp
private theorem ae_pos_of_mp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {N : ℕ} (hN : 1 ≤ N)
    {C : Matrix (Fin N) (Fin N) ℂ} (hC : C.PosDef) {ν_phi : Measure (Fin N → ℝ)}
    [IsProbabilityMeasure ν_phi] {f : Ω → SingleUserSample N}
    (hmp : MeasurePreserving f μ (singleUserGaussianLaw C C ν_phi)) :
    ∀ᵐ ω ∂μ, 0 < compositeGain (f ω).1 (f ω).2.1 (f ω).2.2 := by
  have hae := ae_compositeGain_pos_of_posDef hN hC ν_phi
  rw [← hmp.map_eq] at hae; exact ae_of_ae_map hmp.measurable.aemeasurable hae
/-- Almost-sure positivity of $H_t, H_r$ under `twoUserLaw` ($l, w, \lambda > 0, N \ge 1$). -/
theorem ae_twoUserLaw_compositeGain_pos {N_h N : ℕ} {l w : ℝ} (l_0 : ℝ) {lam : ℝ}
    (hl : 0 < l) (hw : 0 < w) (hlam : 0 < lam) (hN : 1 ≤ N)
    (ν_t ν_r : Measure ℝ) [IsProbabilityMeasure ν_t] [IsProbabilityMeasure ν_r] :
    ∀ᵐ ω ∂twoUserLaw N_h l w l_0 lam ν_t ν_r N, 0 < twoUserGainT ω ∧ 0 < twoUserGainR ω := by
  have hpd := posDef_spatialCorrMatrixComplex (N_h := N_h) l_0 hl hw hlam N
  rw [twoUserLaw_def, fadingLaw_def]
  have ⟨mT, mR⟩ := twoUser_mp_pair
    (properComplexGaussianMeasure 0 (spatialCorrMatrixComplex N_h l w l_0 lam N))
    (phaseVecLaw ν_t N) (phaseVecLaw ν_r N)
  filter_upwards [ae_pos_of_mp hN hpd mT, ae_pos_of_mp hN hpd mR] with ω ht hr using ⟨ht, hr⟩
/-- Almost-sure positivity of $H_t$ and $H_r$ under `uncorrTwoUserLaw` for $N \ge 1$. -/
theorem ae_uncorrTwoUserLaw_compositeGain_pos {N : ℕ} (hN : 1 ≤ N)
    (ν_t ν_r : Measure ℝ) [IsProbabilityMeasure ν_t] [IsProbabilityMeasure ν_r] :
    ∀ᵐ ω ∂uncorrTwoUserLaw ν_t ν_r N, 0 < twoUserGainT ω ∧ 0 < twoUserGainR ω := by
  rw [uncorrTwoUserLaw_def, uncorrFadingLaw_def]
  have ⟨mT, mR⟩ := twoUser_mp_pair (properComplexGaussianMeasure 0 (1 : Matrix (Fin N) (Fin N) ℂ))
    (phaseVecLaw ν_t N) (phaseVecLaw ν_r N)
  filter_upwards [ae_pos_of_mp hN Matrix.PosDef.one mT,
    ae_pos_of_mp hN Matrix.PosDef.one mR] with ω ht hr using ⟨ht, hr⟩
/-- Almost-sure positivity of $(H_t, H_r, H_{t'}, H_{r'})$ under `fourUserLaw` for $N \ge 1$. -/
theorem ae_fourUserLaw_compositeGain_pos {N_h N : ℕ} {l w : ℝ} (l_0 : ℝ) {lam : ℝ}
    (hl : 0 < l) (hw : 0 < w) (hlam : 0 < lam) (hN : 1 ≤ N)
    (ν_t ν_r : Measure ℝ) [IsProbabilityMeasure ν_t] [IsProbabilityMeasure ν_r] :
    ∀ᵐ ω ∂fourUserLaw N_h l w l_0 lam ν_t ν_r N, 0 < fourUserGainT ω ∧ 0 < fourUserGainR ω ∧
      0 < fourUserGainTPrime ω ∧ 0 < fourUserGainRPrime ω := by
  have hpd := posDef_spatialCorrMatrixComplex (N_h := N_h) l_0 hl hw hlam N
  rw [fourUserLaw_def, fadingLaw_def]
  have ⟨m1, m2, m3, m4⟩ := fourUser_mp_tuple
    (properComplexGaussianMeasure 0 (spatialCorrMatrixComplex N_h l w l_0 lam N))
    (phaseVecLaw ν_t N) (phaseVecLaw ν_r N) (phaseVecLaw uniformSinglePhaseMeasure N)
    (phaseVecLaw uniformSinglePhaseMeasure N)
  filter_upwards [ae_pos_of_mp hN hpd m1, ae_pos_of_mp hN hpd m2,
    ae_pos_of_mp hN hpd m3, ae_pos_of_mp hN hpd m4] with ω a1 a2 a3 a4 using ⟨a1, a2, a3, a4⟩
/-- Polynomial moments $\|w_n\|^p$ ($p \ge 1$) are integrable under
`properComplexGaussianMeasure`. -/
theorem integrable_norm_pow_properComplexGaussianMeasure {N : ℕ} (C : Matrix (Fin N) (Fin N) ℂ)
    (n : Fin N) {p : ℕ} (hp : p ≠ 0) :
    Integrable (fun w : Fin N → ℂ ↦ ‖w n‖ ^ p) (properComplexGaussianMeasure 0 C) :=
  (memLp_apply_properComplexGaussianMeasure 0 C n p
    (ENNReal.natCast_ne_top p)).integrable_norm_pow hp
private theorem integral_norm_even_pow_properComplexGaussianMeasure {N : ℕ}
    {C : Matrix (Fin N) (Fin N) ℂ} (hC : C.PosSemidef) (hdiag : ∀ m, C m m = 1) (n : Fin N)
    (k : ℕ) : ∫ w : Fin N → ℂ, ‖w n‖ ^ (2 * k) ∂properComplexGaussianMeasure 0 C =
      (Nat.factorial k : ℝ) := by
  have hmap := map_norm_sq_sub_eval_properComplexGaussianMeasure 0 hC n
  simp only [Pi.zero_apply, sub_zero, hdiag n, one_re, one_mul, Measure.map_id'] at hmap
  have hcont : Continuous fun w : Fin N → ℂ ↦ ‖w n‖ ^ 2 := by fun_prop
  rw [show (fun w : Fin N → ℂ ↦ ‖w n‖ ^ (2 * k)) = fun w ↦ (‖w n‖ ^ 2) ^ k by ext w; rw [pow_mul],
    ← integral_map hcont.measurable.aemeasurable (f := fun x : ℝ ↦ x ^ k) (by fun_prop), hmap,
    integral_pow_expMeasure one_pos k, one_pow, div_one]
theorem integral_norm_pow_four_properComplexGaussianMeasure {N : ℕ}
    {C : Matrix (Fin N) (Fin N) ℂ} (hC : C.PosSemidef) (hdiag : ∀ m, C m m = 1) (n : Fin N) :
    ∫ w : Fin N → ℂ, ‖w n‖ ^ 4 ∂properComplexGaussianMeasure 0 C = 2 := by
  simpa [Nat.factorial] using integral_norm_even_pow_properComplexGaussianMeasure hC hdiag n 2
theorem integral_norm_pow_six_properComplexGaussianMeasure {N : ℕ}
    {C : Matrix (Fin N) (Fin N) ℂ} (hC : C.PosSemidef) (hdiag : ∀ m, C m m = 1) (n : Fin N) :
    ∫ w : Fin N → ℂ, ‖w n‖ ^ 6 ∂properComplexGaussianMeasure 0 C = 6 := by
  simpa [Nat.factorial] using integral_norm_even_pow_properComplexGaussianMeasure hC hdiag n 3
private theorem norm_normalizedCompositeSum_pow_le {N : ℕ} (hN : 1 ≤ N) (m : ℕ)
    (p : SingleUserSample N) :
    ‖(1 / (N : ℂ)) * ∑ n : Fin N,
        ((‖p.1 n‖ * ‖p.2.1 n‖ : ℝ) : ℂ) * Complex.exp (I * (p.2.2 n : ℂ))‖ ^ m ≤
      ∑ n : Fin N, (N : ℝ)⁻¹ * (‖p.1 n‖ ^ m * ‖p.2.1 n‖ ^ m) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have htri : ‖(1 / (N : ℂ)) * ∑ n : Fin N, ((‖p.1 n‖ * ‖p.2.1 n‖ : ℝ) : ℂ) *
      Complex.exp (I * (p.2.2 n : ℂ))‖ ≤ ∑ n : Fin N, (N : ℝ)⁻¹ * (‖p.1 n‖ * ‖p.2.1 n‖) := by
    rw [norm_mul, one_div, norm_inv, Complex.norm_natCast, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl
      fun n _ ↦ by rw [norm_mul, norm_real, Real.norm_of_nonneg (by positivity), mul_comm I,
        norm_exp_ofReal_mul_I, mul_one]))) (inv_nonneg.mpr hN_pos.le)
  exact (pow_le_pow_left₀ (norm_nonneg _) htri m).trans ((ConvexOn.map_sum_le (convexOn_pow m)
    (t := Finset.univ) (w := fun _ : Fin N ↦ (N : ℝ)⁻¹) (p := fun n : Fin N ↦ ‖p.1 n‖ * ‖p.2.1 n‖)
    (fun _ _ ↦ inv_nonneg.mpr hN_pos.le) (by simp [hN_pos.ne'])
    (fun _ _ ↦ mem_Ici.mpr (by positivity))).trans_eq
    (Finset.sum_congr rfl fun n _ ↦ by simp only [smul_eq_mul, mul_pow]))
private theorem integrable_compositeTerm {N : ℕ} (C₁ C₂ : Matrix (Fin N) (Fin N) ℂ)
    (ν_phi : Measure (Fin N → ℝ)) [IsProbabilityMeasure ν_phi] {m : ℕ} (hm : m ≠ 0) (n : Fin N) :
    Integrable (fun p : SingleUserSample N ↦ (N : ℝ)⁻¹ * (‖p.1 n‖ ^ m * ‖p.2.1 n‖ ^ m))
      (singleUserGaussianLaw C₁ C₂ ν_phi) := by
  simpa only [mul_one] using ((integrable_norm_pow_properComplexGaussianMeasure C₁ n hm).mul_prod
    ((integrable_norm_pow_properComplexGaussianMeasure C₂ n hm).mul_prod
      (integrable_const (1 : ℝ)))).const_mul (N : ℝ)⁻¹
/-- Uniform sixth-moment bound for normalized composite channel sum. -/
theorem integral_norm_normalizedCompositeSum_pow_six_le {N : ℕ} (hN : 1 ≤ N)
    {C : Matrix (Fin N) (Fin N) ℂ} (hC : C.PosSemidef) (hdiag : ∀ m, C m m = 1)
    (ν_phi : Measure (Fin N → ℝ)) [IsProbabilityMeasure ν_phi] :
    ∫ p : SingleUserSample N, ‖(1 / (N : ℂ)) * ∑ n : Fin N,
        ((‖p.1 n‖ * ‖p.2.1 n‖ : ℝ) : ℂ) * Complex.exp (I * (p.2.2 n : ℂ))‖ ^ 6
      ∂singleUserGaussianLaw C C ν_phi ≤ 36 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hint (n : Fin N) := integrable_compositeTerm C C ν_phi (m := 6) (by norm_num) n
  have hrhs := integrable_finsetSum Finset.univ fun n _ ↦ hint n
  refine (integral_mono (hrhs.mono' (by fun_prop) (.of_forall fun p ↦
    (Real.norm_of_nonneg (by positivity)).trans_le (norm_normalizedCompositeSum_pow_le hN 6 p)))
    hrhs (norm_normalizedCompositeSum_pow_le hN 6)).trans_eq ?_
  rw [integral_finsetSum _ fun n _ ↦ hint n]
  have hval (n : Fin N) : ∫ p, (N : ℝ)⁻¹ * (‖p.1 n‖ ^ 6 * ‖p.2.1 n‖ ^ 6)
      ∂singleUserGaussianLaw C C ν_phi = (N : ℝ)⁻¹ * 36 := by
    rw [integral_const_mul, show (fun p : SingleUserSample N ↦ ‖p.1 n‖ ^ 6 * ‖p.2.1 n‖ ^ 6) =
        fun p ↦ ‖p.1 n‖ ^ 6 * (‖p.2.1 n‖ ^ 6 * (1 : ℝ)) by ext p; ring,
      integral_prod_mul (f := fun u : Fin N → ℂ ↦ ‖u n‖ ^ 6)
        (g := fun q : (Fin N → ℂ) × (Fin N → ℝ) ↦ ‖q.1 n‖ ^ 6 * (1 : ℝ)),
      integral_prod_mul (f := fun h : Fin N → ℂ ↦ ‖h n‖ ^ 6) (g := fun _ ↦ (1 : ℝ)),
      integral_norm_pow_six_properComplexGaussianMeasure hC hdiag n]; simp; norm_num
  simp_rw [hval]; simp [hN_pos.ne']
/-- Integrability of `compositeGain ^ 2` under proper complex Gaussian channels. -/
theorem integrable_compositeGain_sq_properComplexGaussianMeasure {N : ℕ}
    (C₁ C₂ : Matrix (Fin N) (Fin N) ℂ) (ν_phi : Measure (Fin N → ℝ))
    [IsProbabilityMeasure ν_phi] :
    Integrable (fun p : SingleUserSample N ↦ (compositeGain p.1 p.2.1 p.2.2) ^ 2)
      (singleUserGaussianLaw C₁ C₂ ν_phi) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [show (fun p : SingleUserSample 0 ↦ (compositeGain p.1 p.2.1 p.2.2) ^ 2) = 0 by
      ext p; simp [compositeGain_def]]; exact integrable_zero _ _ _
  · have hcont : Continuous fun p : SingleUserSample N ↦ (compositeGain p.1 p.2.1 p.2.2) ^ 2 := by
      simp_rw [compositeGain_def]; fun_prop
    refine ((integrable_finsetSum Finset.univ fun n _ ↦
        integrable_compositeTerm C₁ C₂ ν_phi (m := 4) (by norm_num) n).const_mul
      ((N : ℝ) ^ 4)).mono' hcont.aestronglyMeasurable (.of_forall fun p ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), compositeGain_def, ← pow_mul]
    set S : ℂ := ∑ n : Fin N, ((‖p.1 n‖ * ‖p.2.1 n‖ : ℝ) : ℂ) * Complex.exp (I * (p.2.2 n : ℂ))
    rw [show ‖S‖ ^ 4 = (N : ℝ) ^ 4 * ‖(1 / (N : ℂ)) * S‖ ^ 4 by
      rw [← mul_pow, ← Complex.norm_natCast N, ← norm_mul, ← mul_assoc,
        mul_one_div_cancel (Nat.cast_ne_zero.mpr hN.ne'), one_mul]]
    exact mul_le_mul_of_nonneg_left (norm_normalizedCompositeSum_pow_le hN 4 p) (by positivity)
theorem integrable_compositeGain_properComplexGaussianMeasure {N : ℕ}
    (C₁ C₂ : Matrix (Fin N) (Fin N) ℂ) (ν_phi : Measure (Fin N → ℝ))
    [IsProbabilityMeasure ν_phi] :
    Integrable (fun p : SingleUserSample N ↦ compositeGain p.1 p.2.1 p.2.2)
      (singleUserGaussianLaw C₁ C₂ ν_phi) := by
  refine ((integrable_const (1 : ℝ)).add
    (integrable_compositeGain_sq_properComplexGaussianMeasure C₁ C₂ ν_phi)).mono'
    (by simp_rw [compositeGain_def]; fun_prop : Continuous _).aestronglyMeasurable
    (.of_forall fun p ↦ ?_)
  rw [Real.norm_of_nonneg (compositeGain_nonneg p.1 p.2.1 p.2.2)]
  simp only [Pi.add_apply]; nlinarith [sq_nonneg (compositeGain p.1 p.2.1 p.2.2 - 1)]
theorem integrable_compositeGain_sub_sq_properComplexGaussianMeasure {N : ℕ}
    (C₁ C₂ : Matrix (Fin N) (Fin N) ℂ) (ν_phi : Measure (Fin N → ℝ))
    [IsProbabilityMeasure ν_phi] (c : ℝ) :
    Integrable (fun p : SingleUserSample N ↦ (compositeGain p.1 p.2.1 p.2.2 - c) ^ 2)
      (singleUserGaussianLaw C₁ C₂ ν_phi) := by
  refine ((integrable_compositeGain_sq_properComplexGaussianMeasure C₁ C₂ ν_phi).sub
    ((integrable_compositeGain_properComplexGaussianMeasure C₁ C₂ ν_phi).const_mul (2 * c))
    |>.add (integrable_const (c ^ 2))).congr (.of_forall fun p ↦ ?_)
  simp only [Pi.add_apply, Pi.sub_apply]; ring
private theorem integrable_cg_pair_of_mp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {N : ℕ}
    {C : Matrix (Fin N) (Fin N) ℂ} {ν_phi : Measure (Fin N → ℝ)} [IsProbabilityMeasure ν_phi]
    {f : Ω → SingleUserSample N} (hmp : MeasurePreserving f μ (singleUserGaussianLaw C C ν_phi)) :
    Integrable (fun ω ↦ (compositeGain (f ω).1 (f ω).2.1 (f ω).2.2) ^ 2) μ ∧
      Integrable (fun ω ↦ compositeGain (f ω).1 (f ω).2.1 (f ω).2.2) μ := by
  have h1 := integrable_compositeGain_sq_properComplexGaussianMeasure C C ν_phi
  have h2 := integrable_compositeGain_properComplexGaussianMeasure C C ν_phi
  rw [← hmp.map_eq] at h1 h2
  exact ⟨h1.comp_measurable hmp.measurable, h2.comp_measurable hmp.measurable⟩
private theorem twoUser_cg_sq_of_mp {N : ℕ} (C : Matrix (Fin N) (Fin N) ℂ)
    (ν_t ν_r : Measure ℝ) [IsProbabilityMeasure ν_t] [IsProbabilityMeasure ν_r] :
    let μ := (properComplexGaussianMeasure 0 C).prod ((properComplexGaussianMeasure 0 C).prod
      ((properComplexGaussianMeasure 0 C).prod ((phaseVecLaw ν_t N).prod (phaseVecLaw ν_r N))))
    Integrable (fun ω ↦ (twoUserGainT ω) ^ 2) μ ∧ Integrable (fun ω ↦ twoUserGainT ω) μ ∧
      Integrable (fun ω ↦ (twoUserGainR ω) ^ 2) μ ∧ Integrable (fun ω ↦ twoUserGainR ω) μ := by
  have ⟨mT, mR⟩ := twoUser_mp_pair (properComplexGaussianMeasure 0 C)
    (phaseVecLaw ν_t N) (phaseVecLaw ν_r N)
  exact ⟨(integrable_cg_pair_of_mp mT).1, (integrable_cg_pair_of_mp mT).2,
    (integrable_cg_pair_of_mp mR).1, (integrable_cg_pair_of_mp mR).2⟩
theorem integrable_twoUserLaw_compositeGain_sq (N_h : ℕ) (l w l_0 lam : ℝ)
    (ν_t ν_r : Measure ℝ) [IsProbabilityMeasure ν_t] [IsProbabilityMeasure ν_r] (N : ℕ) :
    Integrable (fun ω ↦ (twoUserGainT ω) ^ 2) (twoUserLaw N_h l w l_0 lam ν_t ν_r N) ∧
      Integrable (fun ω ↦ twoUserGainT ω) (twoUserLaw N_h l w l_0 lam ν_t ν_r N) ∧
      Integrable (fun ω ↦ (twoUserGainR ω) ^ 2) (twoUserLaw N_h l w l_0 lam ν_t ν_r N) ∧
      Integrable (fun ω ↦ twoUserGainR ω) (twoUserLaw N_h l w l_0 lam ν_t ν_r N) := by
  rw [twoUserLaw_def, fadingLaw_def]
  exact twoUser_cg_sq_of_mp (spatialCorrMatrixComplex N_h l w l_0 lam N) ν_t ν_r
theorem integrable_uncorrTwoUserLaw_compositeGain_sq
    (ν_t ν_r : Measure ℝ) [IsProbabilityMeasure ν_t] [IsProbabilityMeasure ν_r] (N : ℕ) :
    Integrable (fun ω ↦ (twoUserGainT ω) ^ 2) (uncorrTwoUserLaw ν_t ν_r N) ∧
      Integrable (fun ω ↦ twoUserGainT ω) (uncorrTwoUserLaw ν_t ν_r N) ∧
      Integrable (fun ω ↦ (twoUserGainR ω) ^ 2) (uncorrTwoUserLaw ν_t ν_r N) ∧
      Integrable (fun ω ↦ twoUserGainR ω) (uncorrTwoUserLaw ν_t ν_r N) := by
  rw [uncorrTwoUserLaw_def, uncorrFadingLaw_def]; exact twoUser_cg_sq_of_mp 1 ν_t ν_r
theorem integrable_fourUserLaw_compositeGain (N_h : ℕ) (l w l_0 lam : ℝ)
    (ν_t ν_r : Measure ℝ) [IsProbabilityMeasure ν_t] [IsProbabilityMeasure ν_r] (N : ℕ) :
    Integrable fourUserGainT (fourUserLaw N_h l w l_0 lam ν_t ν_r N) ∧
      Integrable fourUserGainR (fourUserLaw N_h l w l_0 lam ν_t ν_r N) ∧
      Integrable fourUserGainTPrime (fourUserLaw N_h l w l_0 lam ν_t ν_r N) ∧
      Integrable fourUserGainRPrime (fourUserLaw N_h l w l_0 lam ν_t ν_r N) := by
  rw [fourUserLaw_def, fadingLaw_def]
  have ⟨m1, m2, m3, m4⟩ := fourUser_mp_tuple
    (properComplexGaussianMeasure 0 (spatialCorrMatrixComplex N_h l w l_0 lam N))
    (phaseVecLaw ν_t N) (phaseVecLaw ν_r N) (phaseVecLaw uniformSinglePhaseMeasure N)
    (phaseVecLaw uniformSinglePhaseMeasure N)
  exact ⟨(integrable_cg_pair_of_mp m1).2, (integrable_cg_pair_of_mp m2).2,
    (integrable_cg_pair_of_mp m3).2, (integrable_cg_pair_of_mp m4).2⟩

/-! ### Section 5: Kolmogorov Projective-Limit Stochastic Process Laws ($N \in \mathbb{N}$) -/

/-- Finite-dimensional cylinder laws of the spatially correlated Gaussian fading process. -/
def fadingProcessFamily (N_h : ℕ) (l w l_0 lam : ℝ) (J : Finset ℕ) : Measure (J → ℂ) :=
  properComplexGaussianMeasure 0
    (Matrix.of fun i j : J ↦ (spatialCorrEntry N_h l w l_0 lam (i.val + 1) (j.val + 1) : ℂ))
theorem fadingProcessFamily_def (N_h : ℕ) (l w l_0 lam : ℝ) (J : Finset ℕ) :
    fadingProcessFamily N_h l w l_0 lam J = properComplexGaussianMeasure 0 (Matrix.of
      fun i j : J ↦ (spatialCorrEntry N_h l w l_0 lam (i.val + 1) (j.val + 1) : ℂ)) := by rfl
scoped instance isProbabilityMeasure_fadingProcessFamily
    (N_h : ℕ) (l w l_0 lam : ℝ) (J : Finset ℕ) :
    IsProbabilityMeasure (fadingProcessFamily N_h l w l_0 lam J) := by
  rw [fadingProcessFamily_def]; infer_instance
/-- Projective consistency of `fadingProcessFamily` across all finite subsets $J \subseteq I$. -/
theorem isProjectiveMeasureFamily_fadingProcessFamily (N_h : ℕ) (l w l_0 lam : ℝ) :
    MeasureTheory.IsProjectiveMeasureFamily (α := fun _ : ℕ ↦ ℂ)
      (fadingProcessFamily N_h l w l_0 lam) := by
  intro I J hJI; rw [fadingProcessFamily_def, fadingProcessFamily_def]
  let inc : J → I := fun j ↦ ⟨j.val, hJI j.prop⟩
  rw [show Finset.restrict₂ («π» := fun _ : ℕ ↦ ℂ) hJI = fun z ↦ z ∘ inc from rfl,
    map_comp_properComplexGaussianMeasure 0
      (posSemidef_spatialCorrSubmatrix N_h l w l_0 lam (fun i : I ↦ i.val + 1)) inc]; rfl
/-- Kolmogorov projective-limit law on $\mathbb{C}^{\mathbb{N}}$ of correlated Rayleigh fading. -/
def fadingProcessLaw (N_h : ℕ) (l w l_0 lam : ℝ) : Measure (ℕ → ℂ) :=
  MeasureTheory.projectiveLimitExtension (fadingProcessFamily N_h l w l_0 lam)
    (isProjectiveMeasureFamily_fadingProcessFamily N_h l w l_0 lam)
theorem fadingProcessLaw_def (N_h : ℕ) (l w l_0 lam : ℝ) : fadingProcessLaw N_h l w l_0 lam =
    MeasureTheory.projectiveLimitExtension (fadingProcessFamily N_h l w l_0 lam)
      (isProjectiveMeasureFamily_fadingProcessFamily N_h l w l_0 lam) := by rfl
scoped instance isProbabilityMeasure_fadingProcessLaw (N_h : ℕ) (l w l_0 lam : ℝ) :
    IsProbabilityMeasure (fadingProcessLaw N_h l w l_0 lam) := by
  rw [fadingProcessLaw_def]; infer_instance
/-- Restricting `fadingProcessLaw` to the first $N$ elements recovers `fadingLaw`. -/
theorem map_prefix_fadingProcessLaw_eq_fadingLaw (N_h : ℕ) (l w l_0 lam : ℝ) (N : ℕ) :
    (fadingProcessLaw N_h l w l_0 lam).map (fun z : ℕ → ℂ ↦ fun n : Fin N ↦ z n.val) =
      fadingLaw N_h l w l_0 lam N := by
  let I := Finset.range N; let emb : Fin N → I := fun n ↦ ⟨n.val, Finset.mem_range.mpr n.isLt⟩
  rw [fadingProcessLaw_def, show (fun z : ℕ → ℂ ↦ fun n : Fin N ↦ z n.val) =
        (fun y : (I → ℂ) ↦ y ∘ emb) ∘ I.restrict from rfl,
    ← Measure.map_map (by fun_prop) (by fun_prop), MeasureTheory.map_restrict_projectiveLimit,
    fadingProcessFamily_def, map_comp_properComplexGaussianMeasure 0
      (posSemidef_spatialCorrSubmatrix N_h l w l_0 lam (fun i : I ↦ i.val + 1)) emb,
    fadingLaw_def]; congr 1; ext m n; simp [emb]
/-- Projective-limit law on $\mathbb{C}^{\mathbb{N}}$ of i.i.d. $\mathcal{CN}(0, 1)$ fading. -/
def uncorrFadingProcessLaw : Measure (ℕ → ℂ) := fadingProcessLaw 1 1 (1 / 2) 0 1
scoped instance isProbabilityMeasure_uncorrFadingProcessLaw :
    IsProbabilityMeasure uncorrFadingProcessLaw := by
  dsimp [uncorrFadingProcessLaw]; infer_instance
theorem map_prefix_uncorrFadingProcessLaw_eq_uncorrFadingLaw (N : ℕ) :
    uncorrFadingProcessLaw.map (fun z : ℕ → ℂ ↦ fun n : Fin N ↦ z n.val) = uncorrFadingLaw N :=
  (map_prefix_fadingProcessLaw_eq_fadingLaw 1 1 (1 / 2) 0 1 N).trans
    (fadingLaw_linear_halfWavelength_eq_uncorrFadingLaw 1 0 zero_lt_one N)
/-- Infinite i.i.d. phase-error law $\nu^{\otimes \mathbb{N}}$ on $\mathbb{R}^{\mathbb{N}}$. -/
def phaseProcessLaw (ν : Measure ℝ) : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ ↦ ν)
theorem phaseProcessLaw_def (ν : Measure ℝ) :
    phaseProcessLaw ν = Measure.infinitePi (fun _ : ℕ ↦ ν) := by rfl
scoped instance isProbabilityMeasure_phaseProcessLaw (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (phaseProcessLaw ν) := by rw [phaseProcessLaw_def]; infer_instance
/-- Restricting `phaseProcessLaw ν` to the first $N$ elements recovers `phaseVecLaw ν N`. -/
theorem map_prefix_phaseProcessLaw_eq_phaseVecLaw (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (N : ℕ) : (phaseProcessLaw ν).map (fun φ : ℕ → ℝ ↦ fun n : Fin N ↦ φ n.val) =
      phaseVecLaw ν N := by
  let I := Finset.range N
  let emb : Fin N ↪ I := ⟨fun n ↦ ⟨n.val, Finset.mem_range.mpr n.isLt⟩,
    fun m n hmn ↦ Fin.ext (Subtype.mk.inj hmn)⟩
  rw [phaseProcessLaw_def, show (fun φ : ℕ → ℝ ↦ fun n : Fin N ↦ φ n.val) =
        (fun y : (I → ℝ) ↦ fun n : Fin N ↦ y (emb n)) ∘ I.restrict from rfl,
    ← Measure.map_map (by fun_prop) (by fun_prop), Measure.infinitePi_map_restrict,
    (TauCeti.measurePreserving_pi_comp_embedding (fun _ : I ↦ ν) emb).map_eq, phaseVecLaw_def]
/-- Infinite-horizon two-user sample space $(\mathbb{C}^{\mathbb{N}})^3 \times
(\mathbb{R}^{\mathbb{N}})^2$. -/
abbrev TwoUserProcessSample := (ℕ → ℂ) × (ℕ → ℂ) × (ℕ → ℂ) × (ℕ → ℝ) × (ℕ → ℝ)
/-- Prefix truncation from `TwoUserProcessSample` onto `TwoUserSample N`. -/
def twoUserProcessPrefix (N : ℕ) (ω : TwoUserProcessSample) : TwoUserSample N :=
  (fun n ↦ ω.1 n.val, fun n ↦ ω.2.1 n.val, fun n ↦ ω.2.2.1 n.val,
    fun n ↦ ω.2.2.2.1 n.val, fun n ↦ ω.2.2.2.2 n.val)
@[simp, grind =] theorem twoUserProcessPrefix_apply (N : ℕ) (ω : TwoUserProcessSample) :
    twoUserProcessPrefix N ω = (fun n ↦ ω.1 n.val, fun n ↦ ω.2.1 n.val, fun n ↦ ω.2.2.1 n.val,
      fun n ↦ ω.2.2.2.1 n.val, fun n ↦ ω.2.2.2.2 n.val) := by rfl
/-- Joint infinite-horizon stochastic process law for the two-user correlated IOS system. -/
def twoUserProcessLaw (N_h : ℕ) (l w l_0 lam : ℝ) (ν_t ν_r : Measure ℝ) :
    Measure TwoUserProcessSample :=
  let μ_f := fadingProcessLaw N_h l w l_0 lam
  μ_f.prod (μ_f.prod (μ_f.prod ((phaseProcessLaw ν_t).prod (phaseProcessLaw ν_r))))
scoped instance isProbabilityMeasure_twoUserProcessLaw (N_h : ℕ) (l w l_0 lam : ℝ)
    (ν_t ν_r : Measure ℝ) [IsProbabilityMeasure ν_t] [IsProbabilityMeasure ν_r] :
    IsProbabilityMeasure (twoUserProcessLaw N_h l w l_0 lam ν_t ν_r) := by
  dsimp [twoUserProcessLaw]; infer_instance
/-- Joint infinite-horizon stochastic process law for the two-user uncorrelated IOS system. -/
def uncorrTwoUserProcessLaw (ν_t ν_r : Measure ℝ) : Measure TwoUserProcessSample :=
  let μ_f := uncorrFadingProcessLaw
  μ_f.prod (μ_f.prod (μ_f.prod ((phaseProcessLaw ν_t).prod (phaseProcessLaw ν_r))))
scoped instance isProbabilityMeasure_uncorrTwoUserProcessLaw (ν_t ν_r : Measure ℝ)
    [IsProbabilityMeasure ν_t] [IsProbabilityMeasure ν_r] :
    IsProbabilityMeasure (uncorrTwoUserProcessLaw ν_t ν_r) := by
  dsimp [uncorrTwoUserProcessLaw]; infer_instance
private theorem mp_fiveFold_prefix {N : ℕ} {μ_f : Measure (ℕ → ℂ)} {μ_fN : Measure (Fin N → ℂ)}
    (hf : MeasurePreserving (fun z : ℕ → ℂ ↦ fun n : Fin N ↦ z n.val) μ_f μ_fN)
    (ν_t ν_r : Measure ℝ) [IsProbabilityMeasure μ_f] [IsProbabilityMeasure ν_t]
    [IsProbabilityMeasure ν_r] :
    MeasurePreserving (twoUserProcessPrefix N)
      (μ_f.prod (μ_f.prod (μ_f.prod ((phaseProcessLaw ν_t).prod (phaseProcessLaw ν_r)))))
      (μ_fN.prod (μ_fN.prod (μ_fN.prod ((phaseVecLaw ν_t N).prod (phaseVecLaw ν_r N))))) := by
  have ht : MeasurePreserving (fun φ : ℕ → ℝ ↦ fun n : Fin N ↦ φ n.val)
      (phaseProcessLaw ν_t) (phaseVecLaw ν_t N) :=
    ⟨by fun_prop, map_prefix_phaseProcessLaw_eq_phaseVecLaw ν_t N⟩
  have hr : MeasurePreserving (fun φ : ℕ → ℝ ↦ fun n : Fin N ↦ φ n.val)
      (phaseProcessLaw ν_r) (phaseVecLaw ν_r N) :=
    ⟨by fun_prop, map_prefix_phaseProcessLaw_eq_phaseVecLaw ν_r N⟩
  exact hf.prod (hf.prod (hf.prod (ht.prod hr)))
/-- Pushing `twoUserProcessLaw` forward by `twoUserProcessPrefix N` yields `twoUserLaw ... N`. -/
theorem map_twoUserProcessPrefix_twoUserProcessLaw (N_h : ℕ) (l w l_0 lam : ℝ)
    (ν_t ν_r : Measure ℝ) [IsProbabilityMeasure ν_t] [IsProbabilityMeasure ν_r] (N : ℕ) :
    (twoUserProcessLaw N_h l w l_0 lam ν_t ν_r).map (twoUserProcessPrefix N) =
      twoUserLaw N_h l w l_0 lam ν_t ν_r N := by
  rw [twoUserLaw_def]; exact (mp_fiveFold_prefix
    ⟨by fun_prop, map_prefix_fadingProcessLaw_eq_fadingLaw N_h l w l_0 lam N⟩ ν_t ν_r).map_eq
/-- Pushing `uncorrTwoUserProcessLaw` forward by `twoUserProcessPrefix N` yields
`uncorrTwoUserLaw ... N`. -/
theorem map_twoUserProcessPrefix_uncorrTwoUserProcessLaw
    (ν_t ν_r : Measure ℝ) [IsProbabilityMeasure ν_t] [IsProbabilityMeasure ν_r] (N : ℕ) :
    (uncorrTwoUserProcessLaw ν_t ν_r).map (twoUserProcessPrefix N) =
      uncorrTwoUserLaw ν_t ν_r N := by
  dsimp [uncorrTwoUserProcessLaw]; rw [uncorrTwoUserLaw_def]
  exact (mp_fiveFold_prefix
    ⟨by fun_prop, map_prefix_uncorrFadingProcessLaw_eq_uncorrFadingLaw N⟩ ν_t ν_r).map_eq

end Papers.arxiv_2112_11512
