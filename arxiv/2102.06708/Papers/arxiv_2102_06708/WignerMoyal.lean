module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: K. R. Parthasarathy,
"A pedagogical note on the computation of relative entropy of two n-mode gaussian states",
arXiv:2102.06708 (v2), https://arxiv.org/abs/2102.06708. Original paper copyright (c) 2021
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_06708.CoherentStates

import PaperLib.Analysis.Fourier.BochnerPlancherel
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt

/-!
# Operator Characteristic Function, Moyal Isometry, and Gaussian Overlap Integral

This module formalizes the operator characteristic function (Wigner transform)
$\widehat{T}(\mathbf{u}) = \mathrm{Tr}(W(\mathbf{u}) T)$ on `BosonFockSpace n`, the rank-one and
trace-class Moyal $L^2$-isometry $\mathrm{Tr}(A^\dagger B) = \pi^{-n}\int_{\mathbb{R}^{2n}}
\overline{\widehat{A}(\mathbf{u})}\widehat{B}(\mathbf{u})\,\mathrm{d}\mathbf{u}$, uniqueness of
trace-class operators from their characteristic functions, and the $2n$-dimensional Gaussian
characteristic-function overlap integral (Section 2, line 149 and Section 6, Eq. 6.11) from
K. R. Parthasarathy, *"A pedagogical note on the computation of relative entropy of two $n$-mode
gaussian states"*, `arXiv:2102.06708v2`.

## Main declarations

* `Papers.«arxiv-2102.06708».opCharFun`,
  `Papers.«arxiv-2102.06708».opCharFun_rankOne`,
  `Papers.«arxiv-2102.06708».opCharFun_coherentState`:
  operator characteristic function $\widehat{T}(\mathbf{u}) = \mathrm{Tr}(W(\mathbf{u}) T)$ and its
  evaluations on rank-one operators and coherent-state projections.
* `Papers.«arxiv-2102.06708».integral_star_opCharFun_rankOne_mul`,
  `Papers.«arxiv-2102.06708».integral_star_opCharFun_mul_of_mem_traceClass`:
  rank-one and trace-class Moyal $L^2$-isometry on phase space.
* `Papers.«arxiv-2102.06708».eq_of_opCharFun_eq_of_mem_traceClass`,
  `Papers.«arxiv-2102.06708».eq_of_opCharFun_eq_opCharFun_of_mem_traceClass`:
  uniqueness of trace-class operators on `BosonFockSpace n` from `opCharFun`.
* `Papers.«arxiv-2102.06708».integral_gaussian_phase_overlap`,
  `Papers.«arxiv-2102.06708».integral_mul_charFun_gaussian`,
  `Papers.«arxiv-2102.06708».integral_charFun_mul_charFun_of_mean_zero`:
  $2n$-dimensional Gaussian characteristic-function overlap integral (Section 6, Eq. 6.11).

## Source correspondence

* Section 2, line 149 & Eq. (2.17): `opCharFun`, `opCharFun_rankOne`, `opCharFun_coherentState`,
  `eq_of_opCharFun_eq_of_mem_traceClass`.
* Section 6, Eq. (6.11), lines 556–564: `integral_star_opCharFun_rankOne_mul`,
  `integral_star_opCharFun_mul_of_mem_traceClass`, `integral_mul_charFun_gaussian`,
  `integral_charFun_mul_charFun_of_mean_zero`.

## Formalization notes

None.
-/

public section

noncomputable section

open Matrix Complex MeasureTheory Filter Topology InnerProductSpace
open scoped BigOperators ENNReal InnerProductSpace ComplexOrder MatrixOrder

namespace Papers.arxiv_2102_06708

variable {n : ℕ}

/-! ### 1. Operator characteristic function (Wigner transform) -/

/-- The operator characteristic function (Wigner transform)
$\widehat{T}(\mathbf{u}) = \mathrm{Tr}(W(\mathbf{u}) T)$ of a bounded linear operator
$T$ on `BosonFockSpace n` (Section 2, line 149; Section 6, Eq. 6.11). -/
def opCharFun (T : BosonFockSpace n →L[ℂ] BosonFockSpace n) (u : Fin n → ℂ) : ℂ :=
  ((weylUnitary u).toLinearIsometry.toContinuousLinearMap ∘L T).operatorTrace

theorem opCharFun_def (T : BosonFockSpace n →L[ℂ] BosonFockSpace n) (u : Fin n → ℂ) :
    opCharFun T u =
      ((weylUnitary u).toLinearIsometry.toContinuousLinearMap ∘L T).operatorTrace := by rfl

@[simp]
theorem opCharFun_zero (u : Fin n → ℂ) :
    opCharFun (0 : BosonFockSpace n →L[ℂ] BosonFockSpace n) u = 0 := by
  simp [opCharFun_def]

@[simp]
theorem opCharFun_apply_zero (T : BosonFockSpace n →L[ℂ] BosonFockSpace n) :
    opCharFun T 0 = T.operatorTrace := by
  have hid :
      (weylUnitary (0 : Fin n → ℂ)).toLinearIsometry.toContinuousLinearMap =
        ContinuousLinearMap.id ℂ (BosonFockSpace n) :=
    ContinuousLinearMap.ext fun ψ ↦ weylUnitary_zero ψ
  rw [opCharFun_def, hid, ContinuousLinearMap.id_comp]

theorem opCharFun_smul (c : ℂ) (T : BosonFockSpace n →L[ℂ] BosonFockSpace n) (u : Fin n → ℂ) :
    opCharFun (c • T) u = c * opCharFun T u := by
  simp [opCharFun_def]

/-- If $T$ belongs to the trace-class ideal on `BosonFockSpace n`, then $W(\mathbf{u}) T$ also
belongs to the trace-class ideal. -/
theorem weylUnitary_comp_mem_traceClass
    {T : BosonFockSpace n →L[ℂ] BosonFockSpace n}
    (hT : T ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
      (BosonFockSpace n) (BosonFockSpace n)).finiteSubmodule)
    (u : Fin n → ℂ) :
    (weylUnitary u).toLinearIsometry.toContinuousLinearMap ∘L T ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
        (BosonFockSpace n) (BosonFockSpace n)).finiteSubmodule := by
  have hfin : T.nuclearENorm < ∞ := by
    simpa [TauCeti.OperatorGauge.mem_finiteSubmodule] using hT
  exact ContinuousLinearMap.comp_left_mem_traceClass_of_nuclearENorm_lt_top hfin _

theorem opCharFun_add_of_mem_traceClass
    {S T : BosonFockSpace n →L[ℂ] BosonFockSpace n}
    (hS : S ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
      (BosonFockSpace n) (BosonFockSpace n)).finiteSubmodule)
    (hT : T ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
      (BosonFockSpace n) (BosonFockSpace n)).finiteSubmodule)
    (u : Fin n → ℂ) :
    opCharFun (S + T) u = opCharFun S u + opCharFun T u := by
  rw [opCharFun_def, ContinuousLinearMap.comp_add,
    ContinuousLinearMap.operatorTrace_add_of_mem_traceClass
      (weylUnitary_comp_mem_traceClass hS u) (weylUnitary_comp_mem_traceClass hT u),
    ← opCharFun_def, ← opCharFun_def]

/-- Diagonal expansion of `opCharFun T u` in any orthonormal Hilbert basis `b` of
`BosonFockSpace n` (such as `fockBasis n`). -/
theorem tsum_inner_weylUnitary_eq_opCharFun_of_mem_traceClass {ι : Type*}
    {T : BosonFockSpace n →L[ℂ] BosonFockSpace n}
    (hT : T ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
      (BosonFockSpace n) (BosonFockSpace n)).finiteSubmodule)
    (b : HilbertBasis ι ℂ (BosonFockSpace n)) (u : Fin n → ℂ) :
    (∑' i : ι, ⟪b i, weylUnitary u (T (b i))⟫_ℂ) = opCharFun T u :=
  ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass
    (weylUnitary_comp_mem_traceClass hT u) b

/-- Characteristic function of a rank-one operator $\vert\varphi\rangle\langle\psi\vert$:
$\mathrm{Tr}(W(\mathbf{u}) \vert\varphi\rangle\langle\psi\vert) =
\langle\psi \vert W(\mathbf{u}) \varphi\rangle$. -/
@[simp]
theorem opCharFun_rankOne (φ ψ : BosonFockSpace n) (u : Fin n → ℂ) :
    opCharFun (rankOne ℂ φ ψ) u = ⟪ψ, weylUnitary u φ⟫_ℂ := by
  rw [opCharFun_def, InnerProductSpace.comp_rankOne, ContinuousLinearMap.operatorTrace_rankOne]
  rfl

/-- Characteristic function of the pure coherent-state density operator
$\vert W(\mathbf{m})\Omega\rangle\langle W(\mathbf{m})\Omega\vert$ equals
`charFun (coherentGaussianState m)` (Section 2, Eq. 2.17). -/
theorem opCharFun_coherentState (m u : Fin n → ℂ) :
    opCharFun (rankOne ℂ (coherentState m) (coherentState m)) u =
      charFun (coherentGaussianState m) u := by
  rw [opCharFun_rankOne, inner_coherentState_weylUnitary]

/-! ### 2. Rank-one Moyal $L^2$-isometry -/

private theorem integral_comp_sub_sqrt_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : (Fin n → ℝ) → E) (ξ : Fin n → ℝ) :
    ∫ x : Fin n → ℝ, g (fun k ↦ ξ k - Real.sqrt 2 * x k) =
      ((Real.sqrt 2)⁻¹ ^ n) • ∫ y : Fin n → ℝ, g y := by
  have hfun :
      (fun x : Fin n → ℝ ↦ g (fun k ↦ ξ k - Real.sqrt 2 * x k)) =
        fun x : Fin n → ℝ ↦ g (ξ + (-Real.sqrt 2) • x) := by
    ext x
    congr 1
    ext k
    simp [sub_eq_add_neg]
  rw [hfun,
    Measure.integral_comp_smul volume (fun y : Fin n → ℝ ↦ g (ξ + y)) (-Real.sqrt 2),
    Module.finrank_pi ℝ, Fintype.card_fin, integral_add_left_eq_self]
  congr 1
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  rw [abs_inv, abs_pow, abs_neg, abs_of_pos hs2, inv_pow]

private theorem integrable_comp_sub_sqrt_two {E : Type*} [NormedAddCommGroup E]
    {g : (Fin n → ℝ) → E} (hg : Integrable g (volume : Measure (Fin n → ℝ)))
    (ξ : Fin n → ℝ) :
    Integrable (fun x : Fin n → ℝ ↦ g (fun k ↦ ξ k - Real.sqrt 2 * x k)) volume := by
  have hne : (-Real.sqrt 2 : ℝ) ≠ 0 := neg_ne_zero.mpr (Real.sqrt_pos.mpr two_pos).ne'
  refine ((hg.comp_add_left ξ).comp_smul hne).congr (.of_forall fun x ↦ ?_)
  dsimp only
  congr 1
  ext k
  simp [sub_eq_add_neg]

private theorem integrable_and_integral_shear_mul {𝕜 : Type*} [RCLike 𝕜]
    {f₁ f₂ : (Fin n → ℝ) → 𝕜} (hf₁_sm : StronglyMeasurable f₁) (hf₂_sm : StronglyMeasurable f₂)
    (hf₁ : Integrable f₁ volume) (hf₂ : Integrable f₂ volume) :
    Integrable (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
      f₁ p.2 * f₂ (fun k ↦ p.2 k - Real.sqrt 2 * p.1 k)) (volume.prod volume) ∧
    (∫ x : Fin n → ℝ, ∫ ξ : Fin n → ℝ, f₁ ξ * f₂ (fun k ↦ ξ k - Real.sqrt 2 * x k)) =
      (((Real.sqrt 2)⁻¹ ^ n : ℝ) : 𝕜) * ((∫ ξ : Fin n → ℝ, f₁ ξ) * (∫ ζ : Fin n → ℝ, f₂ ζ)) := by
  let K : (Fin n → ℝ) × (Fin n → ℝ) → 𝕜 :=
    fun p ↦ f₁ p.2 * f₂ (fun k ↦ p.2 k - Real.sqrt 2 * p.1 k)
  have hsub_meas :
      Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
        fun k : Fin n ↦ p.2 k - Real.sqrt 2 * p.1 k) := by
    fun_prop
  have hK_sm : StronglyMeasurable K :=
    (hf₁_sm.comp_measurable measurable_snd).mul (hf₂_sm.comp_measurable hsub_meas)
  have hK_int : Integrable K (volume.prod volume) := by
    rw [integrable_prod_iff' hK_sm.aestronglyMeasurable]
    refine ⟨.of_forall fun ξ ↦ (integrable_comp_sub_sqrt_two hf₂ ξ).const_mul (f₁ ξ), ?_⟩
    have hnorm_eq :
        (fun ξ : Fin n → ℝ ↦ ∫ x : Fin n → ℝ, ‖K (x, ξ)‖) =
          fun ξ : Fin n → ℝ ↦
            ‖f₁ ξ‖ * (((Real.sqrt 2)⁻¹ ^ n) * ∫ ζ : Fin n → ℝ, ‖f₂ ζ‖) := by
      ext ξ
      simp_rw [K, norm_mul, integral_const_mul,
        integral_comp_sub_sqrt_two (fun ζ ↦ ‖f₂ ζ‖) ξ, smul_eq_mul]
    rw [hnorm_eq]
    exact hf₁.norm.mul_const _
  refine ⟨hK_int, ?_⟩
  calc
    (∫ x : Fin n → ℝ, ∫ ξ : Fin n → ℝ, K (x, ξ))
      = ∫ p : (Fin n → ℝ) × (Fin n → ℝ), K p ∂(volume.prod volume) :=
        (integral_prod K hK_int).symm
    _ = ∫ ξ : Fin n → ℝ, ∫ x : Fin n → ℝ, K (x, ξ) :=
        integral_prod_symm K hK_int
    _ = ∫ ξ : Fin n → ℝ,
          f₁ ξ * ((((Real.sqrt 2)⁻¹ ^ n : ℝ) : 𝕜) * ∫ ζ : Fin n → ℝ, f₂ ζ) := by
        refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
        dsimp only [K]
        rw [integral_const_mul, integral_comp_sub_sqrt_two f₂ ξ, RCLike.real_smul_eq_coe_mul]
    _ = (((Real.sqrt 2)⁻¹ ^ n : ℝ) : 𝕜) *
          ((∫ ξ : Fin n → ℝ, f₁ ξ) * (∫ ζ : Fin n → ℝ, f₂ ζ)) := by
        rw [integral_mul_const]
        ring

private def weylSlice (φ ψ : BosonFockSpace n) (x : Fin n → ℝ) :
    EuclideanSpace ℝ (Fin n) → ℂ :=
  fun v ↦ star (ψ (WithLp.ofLp v)) * φ (fun k ↦ WithLp.ofLp v k - Real.sqrt 2 * x k)

private theorem integrable_weylSlice (φ ψ : BosonFockSpace n) (x : Fin n → ℝ) :
    Integrable (weylSlice φ ψ x) volume := by
  let g : (Fin n → ℝ) → ℂ := fun ξ ↦ star (ψ ξ) * φ (fun k ↦ ξ k - Real.sqrt 2 * x k)
  have hg : Integrable g volume := by
    let u₀ : Fin n → ℂ := ofRealPhase (Sum.elim x 0)
    have hweyl := coeFn_weylUnitary u₀ φ
    refine (L2.integrable_inner (𝕜 := ℂ) ψ (weylUnitary u₀ φ)).congr ?_
    filter_upwards [hweyl] with ξ hξ
    dsimp only [g]
    rw [RCLike.inner_apply, ← RCLike.star_def, hξ, weylOp_def]
    have hu_re (k : Fin n) : (u₀ k).re = x k := by simp [u₀]
    have hu_im (k : Fin n) : (u₀ k).im = 0 := by simp [u₀]
    simp only [hu_re, hu_im, zero_mul, mul_zero, Finset.sum_const_zero, sub_zero,
      Complex.ofReal_zero, Complex.exp_zero, one_mul]
    exact mul_comm _ _
  have hemb : MeasurableEmbedding (WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm.measurableEmbedding
  exact (PiLp.volume_preserving_ofLp (Fin n)).integrable_comp_emb hemb |>.mpr hg

private theorem ae_memLp_weylSlice_two (φ ψ : BosonFockSpace n) :
    ∀ᵐ x : Fin n → ℝ ∂volume, MemLp (weylSlice φ ψ x) 2 volume := by
  have hshear := (integrable_and_integral_shear_mul
    (f₁ := fun ξ : Fin n → ℝ ↦ ‖ψ ξ‖ ^ 2)
    (f₂ := fun ζ : Fin n → ℝ ↦ ‖φ ζ‖ ^ 2)
    ((Lp.stronglyMeasurable ψ).norm.pow 2)
    ((Lp.stronglyMeasurable φ).norm.pow 2)
    (Lp.memLp ψ).norm.integrable_sq
    (Lp.memLp φ).norm.integrable_sq).1
  filter_upwards [hshear.prod_right_ae] with x hx
  have hemb : MeasurableEmbedding (WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm.measurableEmbedding
  have hsm : StronglyMeasurable (weylSlice φ ψ x) := by
    have hm1 : Measurable (WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) :=
      hemb.measurable
    have hm2 : Measurable (fun v : EuclideanSpace ℝ (Fin n) ↦
        fun k : Fin n ↦ WithLp.ofLp v k - Real.sqrt 2 * x k) := by
      fun_prop
    exact ((Lp.stronglyMeasurable ψ).comp_measurable hm1).star.mul
      ((Lp.stronglyMeasurable φ).comp_measurable hm2)
  rw [memLp_two_iff_integrable_sq_norm hsm.aestronglyMeasurable]
  have hx' : Integrable (fun v : EuclideanSpace ℝ (Fin n) ↦
      ‖ψ (WithLp.ofLp v)‖ ^ 2 * ‖φ (fun k ↦ WithLp.ofLp v k - Real.sqrt 2 * x k)‖ ^ 2)
      volume :=
    (PiLp.volume_preserving_ofLp (Fin n)).integrable_comp_emb hemb |>.mpr hx
  refine hx'.congr (.of_forall fun v ↦ ?_)
  dsimp only [weylSlice]
  rw [norm_mul, norm_star, mul_pow]

private theorem inner_weylUnitary_eq_bochnerFourier (φ ψ : BosonFockSpace n)
    (x y : Fin n → ℝ) :
    ⟪ψ, weylUnitary (ofRealPhase (Sum.elim x y)) φ⟫_ℂ =
      (((2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((∑ k : Fin n, x k * y k : ℝ) : ℂ)) *
        bochnerFourier (weylSlice φ ψ x) ((-Real.sqrt 2) • WithLp.toLp 2 y) := by
  let u : Fin n → ℂ := ofRealPhase (Sum.elim x y)
  have hinner :
      ⟪ψ, weylUnitary u φ⟫_ℂ =
        Complex.exp (-Complex.I * ((∑ k : Fin n, x k * y k : ℝ) : ℂ)) *
          ∫ ξ : Fin n → ℝ,
            Complex.exp (Complex.I * ((Real.sqrt 2 * ∑ k : Fin n, y k * ξ k : ℝ) : ℂ)) *
              (star (ψ ξ) * φ (fun k ↦ ξ k - Real.sqrt 2 * x k)) := by
    rw [L2.inner_def, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_weylUnitary u φ] with ξ hξ
    rw [RCLike.inner_apply, ← RCLike.star_def, hξ, weylOp_def]
    simp only [u, ofRealPhase_re, ofRealPhase_im, Sum.elim_inl, Sum.elim_inr]
    have hexp :
        Complex.exp (Complex.I *
            ((Real.sqrt 2 * ∑ k : Fin n, y k * ξ k - ∑ k : Fin n, x k * y k : ℝ) : ℂ)) =
          Complex.exp (-Complex.I * ((∑ k : Fin n, x k * y k : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((Real.sqrt 2 * ∑ k : Fin n, y k * ξ k : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hexp]
    ring
  rw [hinner, bochnerFourier_def, finrank_euclideanSpace_fin, Complex.real_smul]
  have hemb : MeasurableEmbedding (WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm.measurableEmbedding
  have hint_eq :
      (∫ v : EuclideanSpace ℝ (Fin n),
        Complex.exp (-(⟪v, (-Real.sqrt 2) • WithLp.toLp 2 y⟫_ℝ : ℂ) * Complex.I) •
          weylSlice φ ψ x v) =
      ∫ ξ : Fin n → ℝ,
        Complex.exp (Complex.I * ((Real.sqrt 2 * ∑ k : Fin n, y k * ξ k : ℝ) : ℂ)) *
          (star (ψ ξ) * φ (fun k ↦ ξ k - Real.sqrt 2 * x k)) := by
    rw [← (PiLp.volume_preserving_ofLp (Fin n)).integral_comp hemb]
    refine integral_congr_ae (.of_forall fun v ↦ ?_)
    dsimp only [weylSlice, smul_eq_mul]
    congr 1
    congr 1
    rw [PiLp.inner_apply]
    simp only [PiLp.smul_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial]
    push_cast
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hint_eq]
  have hpi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hrpow :
      (2 * Real.pi) ^ ((n : ℝ) / 2) * (2 * Real.pi) ^ (-(n : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add hpi_pos]
    have hz : (n : ℝ) / 2 + -(n : ℝ) / 2 = 0 := by ring
    rw [hz, Real.rpow_zero]
  calc
    Complex.exp (-Complex.I * ↑(∑ k : Fin n, x k * y k)) *
        ∫ ξ : Fin n → ℝ,
          Complex.exp (Complex.I * ↑(Real.sqrt 2 * ∑ k : Fin n, y k * ξ k)) *
            (star (ψ ξ) * φ (fun k ↦ ξ k - Real.sqrt 2 * x k))
      = (((((2 * Real.pi) ^ ((n : ℝ) / 2) * (2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ)) : ℂ) *
          Complex.exp (-Complex.I * ↑(∑ k : Fin n, x k * y k))) *
          ∫ ξ : Fin n → ℝ,
            Complex.exp (Complex.I * ↑(Real.sqrt 2 * ∑ k : Fin n, y k * ξ k)) *
              (star (ψ ξ) * φ (fun k ↦ ξ k - Real.sqrt 2 * x k)) := by
          rw [hrpow, Complex.ofReal_one, one_mul]
    _ = _ := by
          push_cast
          ring

private theorem integral_y_star_inner_weylUnitary_mul_of_memLp
    {φ₁ ψ₁ φ₂ ψ₂ : BosonFockSpace n} {x : Fin n → ℝ}
    (h₁ : MemLp (weylSlice φ₁ ψ₁ x) 2 volume) (h₂ : MemLp (weylSlice φ₂ ψ₂ x) 2 volume) :
    Integrable (fun y : Fin n → ℝ ↦
      star ⟪ψ₁, weylUnitary (ofRealPhase (Sum.elim x y)) φ₁⟫_ℂ *
        ⟪ψ₂, weylUnitary (ofRealPhase (Sum.elim x y)) φ₂⟫_ℂ) volume ∧
    (∫ y : Fin n → ℝ,
      star ⟪ψ₁, weylUnitary (ofRealPhase (Sum.elim x y)) φ₁⟫_ℂ *
        ⟪ψ₂, weylUnitary (ofRealPhase (Sum.elim x y)) φ₂⟫_ℂ) =
      (((Real.sqrt 2 * Real.pi) ^ n : ℝ) : ℂ) *
        ∫ ξ : Fin n → ℝ,
          (star (ψ₂ ξ) * ψ₁ ξ) *
            (star (φ₁ (fun k ↦ ξ k - Real.sqrt 2 * x k)) *
              φ₂ (fun k ↦ ξ k - Real.sqrt 2 * x k)) := by
  let bf₁ := bochnerFourier (weylSlice φ₁ ψ₁ x)
  let bf₂ := bochnerFourier (weylSlice φ₂ ψ₂ x)
  have hbf₁ : MemLp bf₁ 2 volume := (integrable_weylSlice φ₁ ψ₁ x).memLp_bochnerFourier_two h₁
  have hbf₂ : MemLp bf₂ 2 volume := (integrable_weylSlice φ₂ ψ₂ x).memLp_bochnerFourier_two h₂
  have hpt (y : Fin n → ℝ) :
      star ⟪ψ₁, weylUnitary (ofRealPhase (Sum.elim x y)) φ₁⟫_ℂ *
          ⟪ψ₂, weylUnitary (ofRealPhase (Sum.elim x y)) φ₂⟫_ℂ =
        (((2 * Real.pi) ^ n : ℝ) : ℂ) *
          ⟪bf₁ ((-Real.sqrt 2) • WithLp.toLp 2 y),
            bf₂ ((-Real.sqrt 2) • WithLp.toLp 2 y)⟫_ℂ := by
    rw [inner_weylUnitary_eq_bochnerFourier φ₁ ψ₁ x y,
      inner_weylUnitary_eq_bochnerFourier φ₂ ψ₂ x y]
    have hexp1 :
        star (Complex.exp (-Complex.I * ((∑ k : Fin n, x k * y k : ℝ) : ℂ))) *
          Complex.exp (-Complex.I * ((∑ k : Fin n, x k * y k : ℝ) : ℂ)) = 1 := by
      rw [RCLike.star_def, ← Complex.exp_conj, ← Complex.exp_add]
      have hz :
          (starRingEnd ℂ) (-Complex.I * ((∑ k : Fin n, x k * y k : ℝ) : ℂ)) +
            -Complex.I * ((∑ k : Fin n, x k * y k : ℝ) : ℂ) = 0 := by
        simp
      rw [hz, Complex.exp_zero]
    have h2pi :
        ((2 * Real.pi) ^ ((n : ℝ) / 2)) * ((2 * Real.pi) ^ ((n : ℝ) / 2)) =
          (2 * Real.pi) ^ n := by
      have hpos : (0 : ℝ) < 2 * Real.pi := by positivity
      rw [← Real.rpow_add hpos, add_halves, Real.rpow_natCast]
    rw [RCLike.inner_apply, ← RCLike.star_def]
    change star ((((2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((∑ k : Fin n, x k * y k : ℝ) : ℂ)) *
        bf₁ ((-Real.sqrt 2) • WithLp.toLp 2 y)) *
        ((((2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((∑ k : Fin n, x k * y k : ℝ) : ℂ)) *
          bf₂ ((-Real.sqrt 2) • WithLp.toLp 2 y)) =
      (((2 * Real.pi) ^ n : ℝ) : ℂ) *
        (bf₂ ((-Real.sqrt 2) • WithLp.toLp 2 y) * star (bf₁ ((-Real.sqrt 2) • WithLp.toLp 2 y)))
    have hc_star :
        star ((((2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) : ℂ)) =
          (((2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) : ℂ) := by
      simp
    simp only [star_mul, hc_star]
    rw [← h2pi, Complex.ofReal_mul]
    linear_combination
      ((((2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) : ℂ) *
        (((2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) : ℂ) *
        star (bf₁ (-Real.sqrt 2 • WithLp.toLp 2 y)) *
        bf₂ (-Real.sqrt 2 • WithLp.toLp 2 y)) * hexp1
  have hinner_int_E : Integrable (fun η : EuclideanSpace ℝ (Fin n) ↦ ⟪bf₁ η, bf₂ η⟫_ℂ) volume := by
    refine (hbf₁.star.integrable_mul hbf₂).congr (.of_forall fun η ↦ ?_)
    dsimp only [Pi.mul_apply, Pi.star_apply]
    rw [RCLike.inner_apply, ← RCLike.star_def, mul_comm]
  have hne : (-Real.sqrt 2 : ℝ) ≠ 0 := neg_ne_zero.mpr (Real.sqrt_pos.mpr two_pos).ne'
  have hsmul_int_E :
      Integrable (fun w : EuclideanSpace ℝ (Fin n) ↦
        ⟪bf₁ ((-Real.sqrt 2) • w), bf₂ ((-Real.sqrt 2) • w)⟫_ℂ) volume :=
    hinner_int_E.comp_smul hne
  have hemb_to : MeasurableEmbedding (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) :=
    (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding
  have hy_int :
      Integrable (fun y : Fin n → ℝ ↦
        star ⟪ψ₁, weylUnitary (ofRealPhase (Sum.elim x y)) φ₁⟫_ℂ *
          ⟪ψ₂, weylUnitary (ofRealPhase (Sum.elim x y)) φ₂⟫_ℂ) volume := by
    simp_rw [hpt]
    exact ((PiLp.volume_preserving_toLp (Fin n)).integrable_comp_emb hemb_to
      |>.mpr hsmul_int_E).const_mul _
  refine ⟨hy_int, ?_⟩
  simp_rw [hpt]
  rw [integral_const_mul,
    (PiLp.volume_preserving_toLp (Fin n)).integral_comp hemb_to
      (fun w : EuclideanSpace ℝ (Fin n) ↦ ⟪bf₁ ((-Real.sqrt 2) • w), bf₂ ((-Real.sqrt 2) • w)⟫_ℂ),
    Measure.integral_comp_smul volume (fun η : EuclideanSpace ℝ (Fin n) ↦ ⟪bf₁ η, bf₂ η⟫_ℂ)
      (-Real.sqrt 2),
    finrank_euclideanSpace_fin, Complex.real_smul,
    (integrable_weylSlice φ₁ ψ₁ x).integral_inner_bochnerFourier_eq h₁
      (integrable_weylSlice φ₂ ψ₂ x) h₂]
  have hemb_of : MeasurableEmbedding (WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm.measurableEmbedding
  rw [← (PiLp.volume_preserving_ofLp (Fin n)).integral_comp hemb_of]
  have hconst :
      (((2 * Real.pi) ^ n : ℝ) : ℂ) *
          ((|((-Real.sqrt 2) ^ n)⁻¹| : ℝ) : ℂ) =
        (((Real.sqrt 2 * Real.pi) ^ n : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]
    congr 1
    have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
    rw [abs_inv, abs_pow, abs_neg, abs_of_pos hs2, ← inv_pow, ← mul_pow]
    congr 1
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt two_pos.le
    field_simp [hs2.ne']
    linarith
  rw [← mul_assoc, hconst]
  congr 1
  refine integral_congr_ae (.of_forall fun v ↦ ?_)
  dsimp only [weylSlice]
  rw [RCLike.inner_apply, ← RCLike.star_def]
  simp only [star_mul', star_star]
  ring

private theorem continuous_inner_weylUnitary_prod (φ ψ : BosonFockSpace n) :
    Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
      ⟪ψ, weylUnitary (ofRealPhase (Sum.elim p.1 p.2)) φ⟫_ℂ) := by
  have hu : Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
      ofRealPhase (Sum.elim p.1 p.2)) := by
    rw [continuous_pi_iff]
    intro k
    have hre : Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ p.1 k) :=
      (continuous_apply k).comp continuous_fst
    have him : Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ p.2 k) :=
      (continuous_apply k).comp continuous_snd
    have hc : Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
        (p.1 k : ℂ) + (p.2 k : ℂ) * Complex.I) := by
      fun_prop
    refine hc.congr fun p ↦ ?_
    apply Complex.ext <;> simp
  exact continuous_const.inner ((continuous_weylUnitary φ).comp hu)

private theorem memLp_inner_weylUnitary_two (φ ψ : BosonFockSpace n) :
    MemLp (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
      ⟪ψ, weylUnitary (ofRealPhase (Sum.elim p.1 p.2)) φ⟫_ℂ) 2 (volume.prod volume) := by
  have hcont := continuous_inner_weylUnitary_prod φ ψ
  rw [memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable]
  have hsq_cont : Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
      ‖⟪ψ, weylUnitary (ofRealPhase (Sum.elim p.1 p.2)) φ⟫_ℂ‖ ^ 2) :=
    hcont.norm.pow 2
  rw [integrable_prod_iff hsq_cont.aestronglyMeasurable]
  have hae := ae_memLp_weylSlice_two φ ψ
  have hnorm_eq (x y : Fin n → ℝ) :
      (‖⟪ψ, weylUnitary (ofRealPhase (Sum.elim x y)) φ⟫_ℂ‖ ^ 2 : ℝ) =
        Complex.re (star ⟪ψ, weylUnitary (ofRealPhase (Sum.elim x y)) φ⟫_ℂ *
          ⟪ψ, weylUnitary (ofRealPhase (Sum.elim x y)) φ⟫_ℂ) := by
    let z : ℂ := ⟪ψ, weylUnitary (ofRealPhase (Sum.elim x y)) φ⟫_ℂ
    change ‖z‖ ^ 2 = (star z * z).re
    rw [← Complex.normSq_eq_norm_sq]
    simp [Complex.normSq_apply]
  refine ⟨?_, ?_⟩
  · filter_upwards [hae] with x hx
    have hint := (integral_y_star_inner_weylUnitary_mul_of_memLp hx hx).1
    exact (Complex.reCLM.integrable_comp hint).congr (.of_forall fun y ↦ (hnorm_eq x y).symm)
  · have hshear := (integrable_and_integral_shear_mul
      (f₁ := fun ξ : Fin n → ℝ ↦ ‖ψ ξ‖ ^ 2)
      (f₂ := fun ζ : Fin n → ℝ ↦ ‖φ ζ‖ ^ 2)
      ((Lp.stronglyMeasurable ψ).norm.pow 2)
      ((Lp.stronglyMeasurable φ).norm.pow 2)
      (Lp.memLp ψ).norm.integrable_sq
      (Lp.memLp φ).norm.integrable_sq).1
    refine (hshear.integral_prod_left.const_mul ((Real.sqrt 2 * Real.pi) ^ n)).congr ?_
    filter_upwards [hae, hshear.prod_right_ae] with x hx hshear_x
    obtain ⟨hy_int, hy_val⟩ := integral_y_star_inner_weylUnitary_mul_of_memLp hx hx
    simp_rw [Real.norm_of_nonneg (sq_nonneg _), hnorm_eq x]
    have hre_int :
        (∫ y : Fin n → ℝ,
          Complex.re (star ⟪ψ, weylUnitary (ofRealPhase (Sum.elim x y)) φ⟫_ℂ *
            ⟪ψ, weylUnitary (ofRealPhase (Sum.elim x y)) φ⟫_ℂ)) =
        Complex.re (∫ y : Fin n → ℝ,
          star ⟪ψ, weylUnitary (ofRealPhase (Sum.elim x y)) φ⟫_ℂ *
            ⟪ψ, weylUnitary (ofRealPhase (Sum.elim x y)) φ⟫_ℂ) :=
      Complex.reCLM.integral_comp_comm hy_int
    rw [hre_int, hy_val]
    have hinner_eq :
        (∫ ξ : Fin n → ℝ,
          (star (ψ ξ) * ψ ξ) *
            (star (φ (fun k ↦ ξ k - Real.sqrt 2 * x k)) *
              φ (fun k ↦ ξ k - Real.sqrt 2 * x k))) =
        ((∫ ξ : Fin n → ℝ,
          ‖ψ ξ‖ ^ 2 * ‖φ (fun k ↦ ξ k - Real.sqrt 2 * x k)‖ ^ 2 : ℝ) : ℂ) := by
      have hcongr :
          (∫ ξ : Fin n → ℝ,
            (star (ψ ξ) * ψ ξ) *
              (star (φ (fun k ↦ ξ k - Real.sqrt 2 * x k)) *
                φ (fun k ↦ ξ k - Real.sqrt 2 * x k))) =
          ∫ ξ : Fin n → ℝ,
            ((‖ψ ξ‖ ^ 2 * ‖φ (fun k ↦ ξ k - Real.sqrt 2 * x k)‖ ^ 2 : ℝ) : ℂ) := by
        refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
        dsimp only
        have h1 : star (ψ ξ) * ψ ξ = ((‖ψ ξ‖ ^ 2 : ℝ) : ℂ) := by
          simpa [RCLike.star_def, sq] using RCLike.conj_mul (ψ ξ)
        have h2 : star (φ (fun k ↦ ξ k - Real.sqrt 2 * x k)) *
            φ (fun k ↦ ξ k - Real.sqrt 2 * x k) =
            ((‖φ (fun k ↦ ξ k - Real.sqrt 2 * x k)‖ ^ 2 : ℝ) : ℂ) := by
          simpa [RCLike.star_def, sq] using RCLike.conj_mul (φ (fun k ↦ ξ k - Real.sqrt 2 * x k))
        rw [h1, h2, Complex.ofReal_mul]
      rw [hcongr]
      exact Complex.ofRealCLM.integral_comp_comm hshear_x
    rw [hinner_eq, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Integrability of the Moyal overlap integrand on $(\mathrm{Fin}\,n \to \mathbb{R}) \times
(\mathrm{Fin}\,n \to \mathbb{R})$. -/
theorem integrable_star_inner_weylUnitary_mul (φ₁ ψ₁ φ₂ ψ₂ : BosonFockSpace n) :
    Integrable (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
      star ⟪ψ₁, weylUnitary (ofRealPhase (Sum.elim p.1 p.2)) φ₁⟫_ℂ *
        ⟪ψ₂, weylUnitary (ofRealPhase (Sum.elim p.1 p.2)) φ₂⟫_ℂ) (volume.prod volume) :=
  (memLp_inner_weylUnitary_two φ₁ ψ₁).star.integrable_mul (memLp_inner_weylUnitary_two φ₂ ψ₂)

/-- **Rank-one Moyal $L^2$-isometry**: for all $\varphi_1, \psi_1, \varphi_2, \psi_2 \in
\mathrm{BosonFockSpace}\,n$,
$$\frac{1}{\pi^n} \int_{(\mathbf{x}, \mathbf{y}) \in \mathbb{R}^n \times \mathbb{R}^n}
\overline{\langle\psi_1 \vert W(\mathbf{x} + i\mathbf{y})\varphi_1\rangle}
\langle\psi_2 \vert W(\mathbf{x} + i\mathbf{y})\varphi_2\rangle\,\mathrm{d}\mathbf{x}\,
\mathrm{d}\mathbf{y} = \langle\psi_2 \vert \psi_1\rangle \langle\varphi_1 \vert \varphi_2\rangle.$$
-/
theorem integral_star_opCharFun_rankOne_mul (φ₁ ψ₁ φ₂ ψ₂ : BosonFockSpace n) :
    (1 / (Real.pi : ℂ) ^ n) *
      (∫ p : (Fin n → ℝ) × (Fin n → ℝ),
        star ⟪ψ₁, weylUnitary (ofRealPhase (Sum.elim p.1 p.2)) φ₁⟫_ℂ *
          ⟪ψ₂, weylUnitary (ofRealPhase (Sum.elim p.1 p.2)) φ₂⟫_ℂ) =
    ⟪ψ₂, ψ₁⟫_ℂ * ⟪φ₁, φ₂⟫_ℂ := by
  have hint := integrable_star_inner_weylUnitary_mul φ₁ ψ₁ φ₂ ψ₂
  rw [show (∫ p : (Fin n → ℝ) × (Fin n → ℝ),
        star ⟪ψ₁, weylUnitary (ofRealPhase (Sum.elim p.1 p.2)) φ₁⟫_ℂ *
          ⟪ψ₂, weylUnitary (ofRealPhase (Sum.elim p.1 p.2)) φ₂⟫_ℂ) =
      ∫ x : Fin n → ℝ, ∫ y : Fin n → ℝ,
        star ⟪ψ₁, weylUnitary (ofRealPhase (Sum.elim x y)) φ₁⟫_ℂ *
          ⟪ψ₂, weylUnitary (ofRealPhase (Sum.elim x y)) φ₂⟫_ℂ from
    integral_prod _ hint]
  have hy_ae :
      (fun x : Fin n → ℝ ↦ ∫ y : Fin n → ℝ,
        star ⟪ψ₁, weylUnitary (ofRealPhase (Sum.elim x y)) φ₁⟫_ℂ *
          ⟪ψ₂, weylUnitary (ofRealPhase (Sum.elim x y)) φ₂⟫_ℂ) =ᵐ[volume]
      fun x : Fin n → ℝ ↦
        (((Real.sqrt 2 * Real.pi) ^ n : ℝ) : ℂ) *
          ∫ ξ : Fin n → ℝ,
            (star (ψ₂ ξ) * ψ₁ ξ) *
              (star (φ₁ (fun k ↦ ξ k - Real.sqrt 2 * x k)) *
                φ₂ (fun k ↦ ξ k - Real.sqrt 2 * x k)) := by
    filter_upwards [ae_memLp_weylSlice_two φ₁ ψ₁, ae_memLp_weylSlice_two φ₂ ψ₂] with x hx₁ hx₂
    exact (integral_y_star_inner_weylUnitary_mul_of_memLp hx₁ hx₂).2
  rw [integral_congr_ae hy_ae, integral_const_mul]
  have hf₁_int : Integrable (fun ξ : Fin n → ℝ ↦ star (ψ₂ ξ) * ψ₁ ξ) volume := by
    refine (L2.integrable_inner (𝕜 := ℂ) ψ₂ ψ₁).congr (.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [RCLike.inner_apply, ← RCLike.star_def, mul_comm]
  have hf₂_int : Integrable (fun ζ : Fin n → ℝ ↦ star (φ₁ ζ) * φ₂ ζ) volume := by
    refine (L2.integrable_inner (𝕜 := ℂ) φ₁ φ₂).congr (.of_forall fun ζ ↦ ?_)
    dsimp only
    rw [RCLike.inner_apply, ← RCLike.star_def, mul_comm]
  have hshear := (integrable_and_integral_shear_mul
    (f₁ := fun ξ : Fin n → ℝ ↦ star (ψ₂ ξ) * ψ₁ ξ)
    (f₂ := fun ζ : Fin n → ℝ ↦ star (φ₁ ζ) * φ₂ ζ)
    ((Lp.stronglyMeasurable ψ₂).star.mul (Lp.stronglyMeasurable ψ₁))
    ((Lp.stronglyMeasurable φ₁).star.mul (Lp.stronglyMeasurable φ₂))
    hf₁_int hf₂_int).2
  rw [hshear]
  have hi₁ : (∫ ξ : Fin n → ℝ, star (ψ₂ ξ) * ψ₁ ξ) = ⟪ψ₂, ψ₁⟫_ℂ := by
    rw [L2.inner_def]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [RCLike.inner_apply, ← RCLike.star_def, mul_comm]
  have hi₂ : (∫ ζ : Fin n → ℝ, star (φ₁ ζ) * φ₂ ζ) = ⟪φ₁, φ₂⟫_ℂ := by
    rw [L2.inner_def]
    refine integral_congr_ae (.of_forall fun ζ ↦ ?_)
    dsimp only
    rw [RCLike.inner_apply, ← RCLike.star_def, mul_comm]
  rw [hi₁, hi₂]
  have hconst :
      (1 / (Real.pi : ℂ) ^ n) *
        ((((Real.sqrt 2 * Real.pi) ^ n : ℝ) : ℂ) *
          ((((Real.sqrt 2)⁻¹ ^ n : ℝ) : ℂ) * (⟪ψ₂, ψ₁⟫_ℂ * ⟪φ₁, φ₂⟫_ℂ))) =
      ⟪ψ₂, ψ₁⟫_ℂ * ⟪φ₁, φ₂⟫_ℂ := by
    have hprod_real :
        ((Real.sqrt 2 * Real.pi) ^ n) * ((Real.sqrt 2)⁻¹ ^ n) = Real.pi ^ n := by
      rw [← mul_pow]
      congr 1
      have hs2 : (Real.sqrt 2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
      calc
        Real.sqrt 2 * Real.pi * (Real.sqrt 2)⁻¹
          = Real.sqrt 2 * (Real.sqrt 2)⁻¹ * Real.pi := by ring
        _ = Real.pi := by rw [mul_inv_cancel₀ hs2, one_mul]
    have hpi_ne : (Real.pi : ℂ) ^ n ≠ 0 :=
      pow_ne_zero n (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
    calc
      (1 / (Real.pi : ℂ) ^ n) *
          ((((Real.sqrt 2 * Real.pi) ^ n : ℝ) : ℂ) *
            ((((Real.sqrt 2)⁻¹ ^ n : ℝ) : ℂ) * (⟪ψ₂, ψ₁⟫_ℂ * ⟪φ₁, φ₂⟫_ℂ)))
        = (1 / (Real.pi : ℂ) ^ n) *
            (((((Real.sqrt 2 * Real.pi) ^ n * ((Real.sqrt 2)⁻¹ ^ n) : ℝ)) : ℂ) *
              (⟪ψ₂, ψ₁⟫_ℂ * ⟪φ₁, φ₂⟫_ℂ)) := by
            rw [Complex.ofReal_mul]
            ring
      _ = (1 / (Real.pi : ℂ) ^ n) * ((Real.pi : ℂ) ^ n * (⟪ψ₂, ψ₁⟫_ℂ * ⟪φ₁, φ₂⟫_ℂ)) := by
            rw [hprod_real, Complex.ofReal_pow]
      _ = ⟪ψ₂, ψ₁⟫_ℂ * ⟪φ₁, φ₂⟫_ℂ := by
            rw [one_div, ← mul_assoc, inv_mul_cancel₀ hpi_ne, one_mul]
  exact hconst

/-! ### 3. Trace-class Moyal overlap and uniqueness from characteristic functions -/

private theorem integral_prod_eq_integral_sumPi {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (G : (Fin n ⊕ Fin n → ℝ) → E) :
    (∫ p : (Fin n → ℝ) × (Fin n → ℝ), G (Sum.elim p.1 p.2)) =
      ∫ z : Fin n ⊕ Fin n → ℝ, G z := by
  let e := (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin n ↦ ℝ)).symm
  have hmp : MeasurePreserving e volume volume :=
    volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin n ⊕ Fin n ↦ ℝ)
  have hfun : (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ G (Sum.elim p.1 p.2)) = G ∘ e := by
    ext p
    congr 1
  rw [hfun]
  exact hmp.integral_comp e.measurableEmbedding G

/-- Rank-one Moyal $L^2$-isometry written on `Fin n ⊕ Fin n → ℝ` via `opCharFun`. -/
theorem integral_star_opCharFun_rankOne_mul_ofRealPhase (φ₁ ψ₁ φ₂ ψ₂ : BosonFockSpace n) :
    (1 / (Real.pi : ℂ) ^ n) *
      (∫ z : Fin n ⊕ Fin n → ℝ,
        star (opCharFun (rankOne ℂ φ₁ ψ₁) (ofRealPhase z)) *
          opCharFun (rankOne ℂ φ₂ ψ₂) (ofRealPhase z)) =
    ⟪ψ₂, ψ₁⟫_ℂ * ⟪φ₁, φ₂⟫_ℂ := by
  rw [← integral_prod_eq_integral_sumPi]
  simp_rw [opCharFun_rankOne]
  exact integral_star_opCharFun_rankOne_mul φ₁ ψ₁ φ₂ ψ₂

private theorem integral_norm_sq_inner_weylUnitary (φ ψ : BosonFockSpace n) :
    (∫ p : (Fin n → ℝ) × (Fin n → ℝ),
      ‖⟪ψ, weylUnitary (ofRealPhase (Sum.elim p.1 p.2)) φ⟫_ℂ‖ ^ 2) =
    Real.pi ^ n * ‖ψ‖ ^ 2 * ‖φ‖ ^ 2 := by
  have h1 := integral_star_opCharFun_rankOne_mul φ ψ φ ψ
  have hpi_ne : (Real.pi : ℂ) ^ n ≠ 0 :=
    pow_ne_zero n (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
  have hmul :
      (∫ p : (Fin n → ℝ) × (Fin n → ℝ),
        star ⟪ψ, weylUnitary (ofRealPhase (Sum.elim p.1 p.2)) φ⟫_ℂ *
          ⟪ψ, weylUnitary (ofRealPhase (Sum.elim p.1 p.2)) φ⟫_ℂ) =
      (Real.pi : ℂ) ^ n * (⟪ψ, ψ⟫_ℂ * ⟪φ, φ⟫_ℂ) := by
    have h2 := congrArg ((Real.pi : ℂ) ^ n * ·) h1
    simpa [← mul_assoc, mul_one_div_cancel hpi_ne] using h2
  have hint : Integrable (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
      star ⟪ψ, weylUnitary (ofRealPhase (Sum.elim p.1 p.2)) φ⟫_ℂ *
        ⟪ψ, weylUnitary (ofRealPhase (Sum.elim p.1 p.2)) φ⟫_ℂ) volume :=
    integrable_star_inner_weylUnitary_mul φ ψ φ ψ
  have hre := congrArg Complex.re hmul
  have hre_comm :
      (∫ p : (Fin n → ℝ) × (Fin n → ℝ),
        star ⟪ψ, weylUnitary (ofRealPhase (Sum.elim p.1 p.2)) φ⟫_ℂ *
          ⟪ψ, weylUnitary (ofRealPhase (Sum.elim p.1 p.2)) φ⟫_ℂ).re =
      ∫ p : (Fin n → ℝ) × (Fin n → ℝ),
        (star ⟪ψ, weylUnitary (ofRealPhase (Sum.elim p.1 p.2)) φ⟫_ℂ *
          ⟪ψ, weylUnitary (ofRealPhase (Sum.elim p.1 p.2)) φ⟫_ℂ).re :=
    (Complex.reCLM.integral_comp_comm hint).symm
  rw [hre_comm] at hre
  have hpt (p : (Fin n → ℝ) × (Fin n → ℝ)) :
      Complex.re (star ⟪ψ, weylUnitary (ofRealPhase (Sum.elim p.1 p.2)) φ⟫_ℂ *
          ⟪ψ, weylUnitary (ofRealPhase (Sum.elim p.1 p.2)) φ⟫_ℂ) =
        ‖⟪ψ, weylUnitary (ofRealPhase (Sum.elim p.1 p.2)) φ⟫_ℂ‖ ^ 2 := by
    let z : ℂ := ⟪ψ, weylUnitary (ofRealPhase (Sum.elim p.1 p.2)) φ⟫_ℂ
    change (star z * z).re = ‖z‖ ^ 2
    rw [← Complex.normSq_eq_norm_sq]
    simp [Complex.normSq_apply]
  simp_rw [hpt] at hre
  have hψ : ⟪ψ, ψ⟫_ℂ = ((‖ψ‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]
    simp
  have hφ : ⟪φ, φ⟫_ℂ = ((‖φ‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]
    simp
  rw [hre, hψ, hφ]
  have hcast :
      (Real.pi : ℂ) ^ n * (((‖ψ‖ ^ 2 : ℝ) : ℂ) * ((‖φ‖ ^ 2 : ℝ) : ℂ)) =
        ((Real.pi ^ n * (‖ψ‖ ^ 2 * ‖φ‖ ^ 2) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hcast, Complex.ofReal_re]
  ring

private theorem exists_schmidt_traceClass
    {T : BosonFockSpace n →L[ℂ] BosonFockSpace n}
    (hT : T ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
      (BosonFockSpace n) (BosonFockSpace n)).finiteSubmodule) :
    ∃ (ι : Type) (_ : Countable ι) (e f : ι → BosonFockSpace n) (σ : ι → ℝ),
      Orthonormal ℂ e ∧ Orthonormal ℂ f ∧ (∀ i, 0 ≤ σ i) ∧ Summable σ ∧
      HasSum (fun i ↦ (σ i : ℂ) • rankOne ℂ (f i) (e i)) T ∧
      ∀ A : BosonFockSpace n →L[ℂ] BosonFockSpace n,
        HasSum (fun i ↦ (σ i : ℂ) * ⟪e i, A (f i)⟫_ℂ) (A ∘L T).operatorTrace := by
  have hfin : T.nuclearENorm ≠ ∞ :=
    (TauCeti.mem_nuclearOperators_iff_nuclearENorm_lt_top.mp
      (TauCeti.mem_nuclearOperators_iff_mem_traceClass.mpr hT)).ne
  obtain ⟨ι, e, f, σ, hcount, he, hf, hσ_pos, hσ_null, hsum, hsing⟩ :=
    (T.isCompactOperator_of_nuclearENorm_ne_top hfin).exists_orthonormal_hasSum_rankOne
  have hσ₀ (i : ι) : 0 ≤ σ i := (hσ_pos i).le
  have hσ_sum : Summable σ :=
    (TauCeti.summable_decreasingRearrangement_iff hσ₀ hσ_null).1 <| by
      simpa only [hsing] using NNReal.summable_coe.2 ((T.nuclearENorm_ne_top_iff_summable).1 hfin)
  refine ⟨ι, hcount, e, f, σ, he, hf, hσ₀, hσ_sum, hsum, fun A ↦ ?_⟩
  let g := (TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
    (BosonFockSpace n) (BosonFockSpace n)
  let LA : g.Carrier →L[ℂ] g.Carrier :=
    LinearMap.mkContinuous
      { toFun X := ⟨A ∘L X.toContinuousLinearMap, by
          have hx : X.toContinuousLinearMap.nuclearENorm < ∞ :=
            TauCeti.mem_nuclearOperators_iff_nuclearENorm_lt_top.mp
              (TauCeti.mem_nuclearOperators_iff_mem_traceClass.mpr X.mem_finiteSubmodule)
          exact ContinuousLinearMap.comp_left_mem_traceClass_of_nuclearENorm_lt_top hx A⟩
        map_add' X Y := TauCeti.OperatorGauge.Carrier.ext (ContinuousLinearMap.comp_add A _ _)
        map_smul' c X := TauCeti.OperatorGauge.Carrier.ext (ContinuousLinearMap.comp_smulₛₗ A c _) }
      ‖A‖ fun X ↦ by
        simp only [TauCeti.OperatorGauge.Carrier.norm_def, g,
          TauCeti.OperatorIdealFamily.operatorGauge_apply,
          TauCeti.OperatorIdealFamily.gauge_traceClass]
        have hx : X.toContinuousLinearMap.nuclearENorm < ∞ :=
          TauCeti.mem_nuclearOperators_iff_nuclearENorm_lt_top.mp
            (TauCeti.mem_nuclearOperators_iff_mem_traceClass.mpr X.mem_finiteSubmodule)
        have hcomp :
            (A ∘L X.toContinuousLinearMap).nuclearENorm ≤
              ‖A‖ₑ * X.toContinuousLinearMap.nuclearENorm := by
          have h1 := ContinuousLinearMap.nuclearENorm_comp_comp_le A X.toContinuousLinearMap
            (ContinuousLinearMap.id ℂ (BosonFockSpace n))
          have hid : ‖ContinuousLinearMap.id ℂ (BosonFockSpace n)‖ₑ ≤ 1 := by
            rw [← ENNReal.ofReal_one, ← ofReal_norm]
            exact ENNReal.ofReal_le_ofReal ContinuousLinearMap.norm_id_le
          calc
            (A ∘L X.toContinuousLinearMap).nuclearENorm
              = (A ∘L X.toContinuousLinearMap ∘L
                  ContinuousLinearMap.id ℂ (BosonFockSpace n)).nuclearENorm := by
                rw [ContinuousLinearMap.comp_id]
            _ ≤ ‖A‖ₑ * X.toContinuousLinearMap.nuclearENorm *
                  ‖ContinuousLinearMap.id ℂ (BosonFockSpace n)‖ₑ := h1
            _ ≤ ‖A‖ₑ * X.toContinuousLinearMap.nuclearENorm * 1 := by gcongr
            _ = ‖A‖ₑ * X.toContinuousLinearMap.nuclearENorm := mul_one _
        have htop : ‖A‖ₑ * X.toContinuousLinearMap.nuclearENorm ≠ ∞ :=
          (ENNReal.mul_lt_top eNorm_lt_top hx).ne
        have hle := ENNReal.toReal_mono htop hcomp
        rw [ENNReal.toReal_mul, toReal_eNorm] at hle
        exact hle
  let R : ι → g.Carrier := fun i ↦
    ⟨(σ i : ℂ) • rankOne ℂ (f i) (e i),
      Submodule.smul_mem _ _ (ContinuousLinearMap.rankOne_mem_traceClass (f i) (e i))⟩
  have hR_norm (i : ι) : ‖R i‖ = σ i := by
    rw [TauCeti.OperatorGauge.Carrier.norm_def,
      TauCeti.OperatorIdealFamily.operatorGauge_apply,
      TauCeti.OperatorIdealFamily.gauge_traceClass]
    change ((σ i : ℂ) • rankOne ℂ (f i) (e i)).nuclearENorm.toReal = σ i
    rw [ContinuousLinearMap.nuclearENorm_smul, ContinuousLinearMap.nuclearENorm_rankOne,
      ← ofReal_norm, ← ofReal_norm (f i), ← ofReal_norm (e i), hf.1 i, he.1 i,
      Complex.norm_of_nonneg (hσ₀ i), ENNReal.ofReal_one, mul_one, mul_one,
      ENNReal.toReal_ofReal (hσ₀ i)]
  have hR_sum : Summable R := .of_norm (by simpa only [hR_norm] using hσ_sum)
  have hR_eq : (∑' i, R i) = ⟨T, hT⟩ := by
    apply TauCeti.OperatorGauge.Carrier.ext
    have hclm := (hR_sum.hasSum.mapL
      (TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL g)).congr_fun fun i ↦
        (TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL_apply (R i)).symm
    rw [TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL_apply (∑' i, R i)] at hclm
    exact hclm.unique hsum
  have hR_hasSum : HasSum R ⟨T, hT⟩ := hR_eq ▸ hR_sum.hasSum
  have htr := hR_hasSum.mapL ((TauCeti.traceClassTraceCLM ℂ (BosonFockSpace n)).comp LA)
  have htr_val :
      ((TauCeti.traceClassTraceCLM ℂ (BosonFockSpace n)).comp LA) ⟨T, hT⟩ =
        (A ∘L T).operatorTrace := by
    simp [TauCeti.traceClassTraceCLM_apply, LA]
  rw [htr_val] at htr
  refine htr.congr_fun fun i ↦ ?_
  rw [ContinuousLinearMap.comp_apply, TauCeti.traceClassTraceCLM_apply]
  dsimp only [LA, R, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  rw [ContinuousLinearMap.comp_smul, InnerProductSpace.comp_rankOne,
    ContinuousLinearMap.operatorTrace_smul, ContinuousLinearMap.operatorTrace_rankOne]

/-- Recovery of the matrix elements $\langle\psi \vert T \varphi\rangle$ of a trace-class operator
$T$ from its operator characteristic function `opCharFun T`. -/
theorem integral_star_inner_weylUnitary_mul_opCharFun_of_mem_traceClass
    {T : BosonFockSpace n →L[ℂ] BosonFockSpace n}
    (hT : T ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
      (BosonFockSpace n) (BosonFockSpace n)).finiteSubmodule)
    (φ ψ : BosonFockSpace n) :
    (1 / (Real.pi : ℂ) ^ n) *
      (∫ p : (Fin n → ℝ) × (Fin n → ℝ),
        star ⟪φ, weylUnitary (ofRealPhase (Sum.elim p.1 p.2)) ψ⟫_ℂ *
          opCharFun T (ofRealPhase (Sum.elim p.1 p.2))) =
    ⟪ψ, T φ⟫_ℂ := by
  obtain ⟨ι, hcount, e, f, σ, he, hf, hσ₀, hσ_sum, hsum, htr⟩ := exists_schmidt_traceClass hT
  let F : ι → (Fin n → ℝ) × (Fin n → ℝ) → ℂ := fun i p ↦
    (σ i : ℂ) *
      (star ⟪φ, weylUnitary (ofRealPhase (Sum.elim p.1 p.2)) ψ⟫_ℂ *
        ⟪e i, weylUnitary (ofRealPhase (Sum.elim p.1 p.2)) (f i)⟫_ℂ)
  have hF_int (i : ι) : Integrable (F i) volume :=
    (integrable_star_inner_weylUnitary_mul ψ φ (f i) (e i)).const_mul (σ i : ℂ)
  have hF_bound (i : ι) :
      (∫ p : (Fin n → ℝ) × (Fin n → ℝ), ‖F i p‖) ≤
        σ i * ((1 / 2) * Real.pi ^ n * (‖φ‖ ^ 2 * ‖ψ‖ ^ 2 + 1)) := by
    have hpt (p : (Fin n → ℝ) × (Fin n → ℝ)) :
        ‖F i p‖ ≤
          σ i * ((1 / 2) *
            (‖⟪φ, weylUnitary (ofRealPhase (Sum.elim p.1 p.2)) ψ⟫_ℂ‖ ^ 2 +
              ‖⟪e i, weylUnitary (ofRealPhase (Sum.elim p.1 p.2)) (f i)⟫_ℂ‖ ^ 2)) := by
      dsimp only [F]
      rw [norm_mul, norm_mul, norm_star, Complex.norm_of_nonneg (hσ₀ i)]
      refine mul_le_mul_of_nonneg_left ?_ (hσ₀ i)
      let a := ‖⟪φ, weylUnitary (ofRealPhase (Sum.elim p.1 p.2)) ψ⟫_ℂ‖
      let b := ‖⟪e i, weylUnitary (ofRealPhase (Sum.elim p.1 p.2)) (f i)⟫_ℂ‖
      nlinarith [sq_nonneg (a - b)]
    have hsq₁ : Integrable (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
        ‖⟪φ, weylUnitary (ofRealPhase (Sum.elim p.1 p.2)) ψ⟫_ℂ‖ ^ 2) volume :=
      (memLp_inner_weylUnitary_two ψ φ).norm.integrable_sq
    have hsq₂ : Integrable (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
        ‖⟪e i, weylUnitary (ofRealPhase (Sum.elim p.1 p.2)) (f i)⟫_ℂ‖ ^ 2) volume :=
      (memLp_inner_weylUnitary_two (f i) (e i)).norm.integrable_sq
    have hrhs_int : Integrable (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
        σ i * ((1 / 2) *
          (‖⟪φ, weylUnitary (ofRealPhase (Sum.elim p.1 p.2)) ψ⟫_ℂ‖ ^ 2 +
            ‖⟪e i, weylUnitary (ofRealPhase (Sum.elim p.1 p.2)) (f i)⟫_ℂ‖ ^ 2)))
        volume :=
      ((hsq₁.add hsq₂).const_mul (1 / 2)).const_mul (σ i)
    calc
      (∫ p : (Fin n → ℝ) × (Fin n → ℝ), ‖F i p‖)
        ≤ ∫ p : (Fin n → ℝ) × (Fin n → ℝ),
            σ i * ((1 / 2) *
              (‖⟪φ, weylUnitary (ofRealPhase (Sum.elim p.1 p.2)) ψ⟫_ℂ‖ ^ 2 +
                ‖⟪e i, weylUnitary (ofRealPhase (Sum.elim p.1 p.2)) (f i)⟫_ℂ‖ ^ 2)) :=
          integral_mono (hF_int i).norm hrhs_int hpt
      _ = σ i * ((1 / 2) *
            ((∫ p : (Fin n → ℝ) × (Fin n → ℝ),
                ‖⟪φ, weylUnitary (ofRealPhase (Sum.elim p.1 p.2)) ψ⟫_ℂ‖ ^ 2) +
              (∫ p : (Fin n → ℝ) × (Fin n → ℝ),
                ‖⟪e i, weylUnitary (ofRealPhase (Sum.elim p.1 p.2)) (f i)⟫_ℂ‖ ^ 2))) := by
          rw [integral_const_mul, integral_const_mul, integral_add hsq₁ hsq₂]
      _ = σ i * ((1 / 2) * Real.pi ^ n * (‖φ‖ ^ 2 * ‖ψ‖ ^ 2 + 1)) := by
          rw [integral_norm_sq_inner_weylUnitary ψ φ,
            integral_norm_sq_inner_weylUnitary (f i) (e i), he.1 i, hf.1 i]
          ring
  have hF_sum_int : Summable (fun i : ι ↦ ∫ p : (Fin n → ℝ) × (Fin n → ℝ), ‖F i p‖) :=
    .of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hF_bound
      (hσ_sum.mul_right _)
  have hpt_tsum (p : (Fin n → ℝ) × (Fin n → ℝ)) :
      star ⟪φ, weylUnitary (ofRealPhase (Sum.elim p.1 p.2)) ψ⟫_ℂ *
          opCharFun T (ofRealPhase (Sum.elim p.1 p.2)) =
        ∑' i : ι, F i p := by
    let Wp := (weylUnitary (ofRealPhase (Sum.elim p.1 p.2))).toLinearIsometry.toContinuousLinearMap
    have hu := (htr Wp).tsum_eq
    rw [opCharFun_def, ← hu, ← tsum_mul_left]
    refine tsum_congr fun i ↦ ?_
    change star ⟪φ, weylUnitary (ofRealPhase (Sum.elim p.1 p.2)) ψ⟫_ℂ *
        ((σ i : ℂ) * ⟪e i, weylUnitary (ofRealPhase (Sum.elim p.1 p.2)) (f i)⟫_ℂ) =
      (σ i : ℂ) *
        (star ⟪φ, weylUnitary (ofRealPhase (Sum.elim p.1 p.2)) ψ⟫_ℂ *
          ⟪e i, weylUnitary (ofRealPhase (Sum.elim p.1 p.2)) (f i)⟫_ℂ)
    ring
  simp_rw [hpt_tsum]
  rw [← integral_tsum_of_summable_integral_norm hF_int hF_sum_int, ← tsum_mul_left]
  have hterm (i : ι) :
      (1 / (Real.pi : ℂ) ^ n) * (∫ p : (Fin n → ℝ) × (Fin n → ℝ), F i p) =
        ⟪ψ, ((σ i : ℂ) • rankOne ℂ (f i) (e i)) φ⟫_ℂ := by
    dsimp only [F]
    rw [integral_const_mul, ← mul_assoc,
      mul_comm (1 / (Real.pi : ℂ) ^ n) (σ i : ℂ), mul_assoc,
      integral_star_opCharFun_rankOne_mul ψ φ (f i) (e i),
      smul_apply, InnerProductSpace.rankOne_apply,
      inner_smul_right, inner_smul_right]
  simp_rw [hterm]
  exact ((hsum.mapL (ContinuousLinearMap.apply ℂ (BosonFockSpace n) φ)).mapL (innerSL ℂ ψ)).tsum_eq

/-- **Uniqueness of trace-class operators from `opCharFun`**: if $T$ is a trace-class operator on
`BosonFockSpace n` and $\widehat{T}(\mathbf{u}) = 0$ for every $\mathbf{u} \in \mathbb{C}^n$, then
$T = 0$. -/
theorem eq_of_opCharFun_eq_of_mem_traceClass
    {T : BosonFockSpace n →L[ℂ] BosonFockSpace n}
    (hT : T ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
      (BosonFockSpace n) (BosonFockSpace n)).finiteSubmodule)
    (h0 : ∀ u : Fin n → ℂ, opCharFun T u = 0) :
    T = 0 := by
  refine ContinuousLinearMap.ext fun φ ↦ ext_inner_left ℂ fun ψ ↦ ?_
  rw [zero_apply, inner_zero_right,
    ← integral_star_inner_weylUnitary_mul_opCharFun_of_mem_traceClass hT φ ψ]
  simp [h0]

/-- Two trace-class operators on `BosonFockSpace n` with equal characteristic functions are
equal. -/
theorem eq_of_opCharFun_eq_opCharFun_of_mem_traceClass
    {S T : BosonFockSpace n →L[ℂ] BosonFockSpace n}
    (hS : S ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
      (BosonFockSpace n) (BosonFockSpace n)).finiteSubmodule)
    (hT : T ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
      (BosonFockSpace n) (BosonFockSpace n)).finiteSubmodule)
    (h : ∀ u : Fin n → ℂ, opCharFun S u = opCharFun T u) :
    S = T := by
  refine sub_eq_zero.mp (eq_of_opCharFun_eq_of_mem_traceClass (Submodule.sub_mem _ hS hT) ?_)
  intro u
  have hneg : -T ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
      (BosonFockSpace n) (BosonFockSpace n)).finiteSubmodule :=
    Submodule.neg_mem _ hT
  have hneg_char : opCharFun (-T) u = -opCharFun T u := by
    simpa using opCharFun_smul (-1 : ℂ) T u
  rw [sub_eq_add_neg, opCharFun_add_of_mem_traceClass hS hneg u, hneg_char, h u, add_neg_cancel]

/-- **Trace-class Moyal overlap theorem (Wigner's formula)**: for any two trace-class operators
$A, B$ on `BosonFockSpace n`,
$$\frac{1}{\pi^n} \int_{\mathbf{z} \in \mathbb{R}^{2n}}
\overline{\widehat{A}(\mathbf{z})} \widehat{B}(\mathbf{z})\,\mathrm{d}\mathbf{z}
= \mathrm{Tr}(A^\dagger B)$$
(Section 6, Eq. 6.11, lines 556–560). -/
theorem integral_star_opCharFun_mul_of_mem_traceClass
    {A B : BosonFockSpace n →L[ℂ] BosonFockSpace n}
    (hA : A ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
      (BosonFockSpace n) (BosonFockSpace n)).finiteSubmodule)
    (hB : B ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
      (BosonFockSpace n) (BosonFockSpace n)).finiteSubmodule) :
    (1 / (Real.pi : ℂ) ^ n) *
      (∫ z : Fin n ⊕ Fin n → ℝ,
        star (opCharFun A (ofRealPhase z)) * opCharFun B (ofRealPhase z)) =
    (ContinuousLinearMap.adjoint A ∘L B).operatorTrace := by
  rw [← integral_prod_eq_integral_sumPi]
  obtain ⟨ιA, hcountA, eA, fA, τ, heA, hfA, hτ₀, hτ_sum, hsumA, htrA⟩ :=
    exists_schmidt_traceClass hA
  obtain ⟨ιB, hcountB, eB, fB, σ, heB, hfB, hσ₀, hσ_sum, _, htrB⟩ :=
    exists_schmidt_traceClass hB
  let G : ιA × ιB → (Fin n → ℝ) × (Fin n → ℝ) → ℂ := fun q p ↦
    ((τ q.1 * σ q.2 : ℝ) : ℂ) *
      (star ⟪eA q.1, weylUnitary (ofRealPhase (Sum.elim p.1 p.2)) (fA q.1)⟫_ℂ *
        ⟪eB q.2, weylUnitary (ofRealPhase (Sum.elim p.1 p.2)) (fB q.2)⟫_ℂ)
  have hG_int (q : ιA × ιB) : Integrable (G q) volume :=
    (integrable_star_inner_weylUnitary_mul (fA q.1) (eA q.1) (fB q.2) (eB q.2)).const_mul _
  have hG_bound (q : ιA × ιB) :
      (∫ p : (Fin n → ℝ) × (Fin n → ℝ), ‖G q p‖) ≤ (τ q.1 * σ q.2) * Real.pi ^ n := by
    have hpt (p : (Fin n → ℝ) × (Fin n → ℝ)) :
        ‖G q p‖ ≤
          (τ q.1 * σ q.2) * ((1 / 2) *
            (‖⟪eA q.1, weylUnitary (ofRealPhase (Sum.elim p.1 p.2)) (fA q.1)⟫_ℂ‖ ^ 2 +
              ‖⟪eB q.2, weylUnitary (ofRealPhase (Sum.elim p.1 p.2)) (fB q.2)⟫_ℂ‖ ^ 2)) := by
      dsimp only [G]
      rw [norm_mul, norm_mul, norm_star, Complex.norm_of_nonneg (mul_nonneg (hτ₀ q.1) (hσ₀ q.2))]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hτ₀ q.1) (hσ₀ q.2))
      let a := ‖⟪eA q.1, weylUnitary (ofRealPhase (Sum.elim p.1 p.2)) (fA q.1)⟫_ℂ‖
      let b := ‖⟪eB q.2, weylUnitary (ofRealPhase (Sum.elim p.1 p.2)) (fB q.2)⟫_ℂ‖
      nlinarith [sq_nonneg (a - b)]
    have hsq₁ : Integrable (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
        ‖⟪eA q.1, weylUnitary (ofRealPhase (Sum.elim p.1 p.2)) (fA q.1)⟫_ℂ‖ ^ 2) volume :=
      (memLp_inner_weylUnitary_two (fA q.1) (eA q.1)).norm.integrable_sq
    have hsq₂ : Integrable (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
        ‖⟪eB q.2, weylUnitary (ofRealPhase (Sum.elim p.1 p.2)) (fB q.2)⟫_ℂ‖ ^ 2) volume :=
      (memLp_inner_weylUnitary_two (fB q.2) (eB q.2)).norm.integrable_sq
    have hrhs_int : Integrable (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
        (τ q.1 * σ q.2) * ((1 / 2) *
          (‖⟪eA q.1, weylUnitary (ofRealPhase (Sum.elim p.1 p.2)) (fA q.1)⟫_ℂ‖ ^ 2 +
            ‖⟪eB q.2, weylUnitary (ofRealPhase (Sum.elim p.1 p.2)) (fB q.2)⟫_ℂ‖ ^ 2)))
        volume :=
      ((hsq₁.add hsq₂).const_mul (1 / 2)).const_mul (τ q.1 * σ q.2)
    calc
      (∫ p : (Fin n → ℝ) × (Fin n → ℝ), ‖G q p‖)
        ≤ ∫ p : (Fin n → ℝ) × (Fin n → ℝ),
            (τ q.1 * σ q.2) * ((1 / 2) *
              (‖⟪eA q.1, weylUnitary (ofRealPhase (Sum.elim p.1 p.2)) (fA q.1)⟫_ℂ‖ ^ 2 +
                ‖⟪eB q.2, weylUnitary (ofRealPhase (Sum.elim p.1 p.2)) (fB q.2)⟫_ℂ‖ ^ 2)) :=
          integral_mono (hG_int q).norm hrhs_int hpt
      _ = (τ q.1 * σ q.2) * ((1 / 2) *
            ((∫ p : (Fin n → ℝ) × (Fin n → ℝ),
                ‖⟪eA q.1, weylUnitary (ofRealPhase (Sum.elim p.1 p.2)) (fA q.1)⟫_ℂ‖ ^ 2) +
              (∫ p : (Fin n → ℝ) × (Fin n → ℝ),
                ‖⟪eB q.2, weylUnitary (ofRealPhase (Sum.elim p.1 p.2)) (fB q.2)⟫_ℂ‖ ^ 2))) := by
          rw [integral_const_mul, integral_const_mul, integral_add hsq₁ hsq₂]
      _ = (τ q.1 * σ q.2) * Real.pi ^ n := by
          rw [integral_norm_sq_inner_weylUnitary (fA q.1) (eA q.1),
            integral_norm_sq_inner_weylUnitary (fB q.2) (eB q.2),
            heA.1 q.1, hfA.1 q.1, heB.1 q.2, hfB.1 q.2]
          ring
  have hprod_sum : Summable (fun q : ιA × ιB ↦ τ q.1 * σ q.2) :=
    Summable.mul_of_nonneg hτ_sum hσ_sum hτ₀ hσ₀
  have hG_sum_int : Summable (fun q : ιA × ιB ↦ ∫ p : (Fin n → ℝ) × (Fin n → ℝ), ‖G q p‖) :=
    .of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hG_bound
      (hprod_sum.mul_right _)
  have hpt_prod (p : (Fin n → ℝ) × (Fin n → ℝ)) :
      star (opCharFun A (ofRealPhase (Sum.elim p.1 p.2))) *
          opCharFun B (ofRealPhase (Sum.elim p.1 p.2)) =
        ∑' q : ιA × ιB, G q p := by
    let u := ofRealPhase (Sum.elim p.1 p.2)
    let Wu := (weylUnitary u).toLinearIsometry.toContinuousLinearMap
    have huA_star := ((htrA Wu).star).tsum_eq
    have huB := (htrB Wu).tsum_eq
    have hnormA : Summable (fun j : ιA ↦
        ‖star ((τ j : ℂ) * ⟪eA j, Wu (fA j)⟫_ℂ)‖) := by
      refine .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ ?_) hτ_sum
      rw [norm_star, norm_mul, Complex.norm_of_nonneg (hτ₀ j)]
      have hcs : ‖⟪eA j, Wu (fA j)⟫_ℂ‖ ≤ 1 := by
        calc ‖⟪eA j, Wu (fA j)⟫_ℂ‖
          ≤ ‖eA j‖ * ‖weylUnitary u (fA j)‖ := norm_inner_le_norm _ _
          _ = 1 := by rw [(weylUnitary u).norm_map, heA.1 j, hfA.1 j, mul_one]
      exact mul_le_of_le_one_right (hτ₀ j) hcs
    have hnormB : Summable (fun i : ιB ↦
        ‖(σ i : ℂ) * ⟪eB i, Wu (fB i)⟫_ℂ‖) := by
      refine .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun i ↦ ?_) hσ_sum
      rw [norm_mul, Complex.norm_of_nonneg (hσ₀ i)]
      have hcs : ‖⟪eB i, Wu (fB i)⟫_ℂ‖ ≤ 1 := by
        calc ‖⟪eB i, Wu (fB i)⟫_ℂ‖
          ≤ ‖eB i‖ * ‖weylUnitary u (fB i)‖ := norm_inner_le_norm _ _
          _ = 1 := by rw [(weylUnitary u).norm_map, heB.1 i, hfB.1 i, mul_one]
      exact mul_le_of_le_one_right (hσ₀ i) hcs
    change star (opCharFun A u) * opCharFun B u = _
    rw [opCharFun_def A u, opCharFun_def B u]
    change star (Wu ∘L A).operatorTrace * (Wu ∘L B).operatorTrace = _
    rw [← huA_star, ← huB, tsum_mul_tsum_of_summable_norm hnormA hnormB]
    refine tsum_congr fun q ↦ ?_
    change star ((τ q.1 : ℂ) * ⟪eA q.1, weylUnitary u (fA q.1)⟫_ℂ) *
        ((σ q.2 : ℂ) * ⟪eB q.2, weylUnitary u (fB q.2)⟫_ℂ) =
      ((τ q.1 * σ q.2 : ℝ) : ℂ) *
        (star ⟪eA q.1, weylUnitary u (fA q.1)⟫_ℂ * ⟪eB q.2, weylUnitary u (fB q.2)⟫_ℂ)
    simp only [star_mul, RCLike.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
    ring
  simp_rw [hpt_prod]
  rw [← integral_tsum_of_summable_integral_norm hG_int hG_sum_int, ← tsum_mul_left]
  have hterm (q : ιA × ιB) :
      (1 / (Real.pi : ℂ) ^ n) * (∫ p : (Fin n → ℝ) × (Fin n → ℝ), G q p) =
        ((τ q.1 * σ q.2 : ℝ) : ℂ) * (⟪eB q.2, eA q.1⟫_ℂ * ⟪fA q.1, fB q.2⟫_ℂ) := by
    dsimp only [G]
    rw [integral_const_mul, ← mul_assoc,
      mul_comm (1 / (Real.pi : ℂ) ^ n) ((τ q.1 * σ q.2 : ℝ) : ℂ), mul_assoc,
      integral_star_opCharFun_rankOne_mul (fA q.1) (eA q.1) (fB q.2) (eB q.2)]
  simp_rw [hterm]
  have hsum_term : Summable (fun q : ιA × ιB ↦
      ((τ q.1 * σ q.2 : ℝ) : ℂ) * (⟪eB q.2, eA q.1⟫_ℂ * ⟪fA q.1, fB q.2⟫_ℂ)) := by
    refine .of_norm (.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun q ↦ ?_) hprod_sum)
    rw [norm_mul, norm_mul, Complex.norm_of_nonneg (mul_nonneg (hτ₀ q.1) (hσ₀ q.2))]
    have h1 : ‖⟪eB q.2, eA q.1⟫_ℂ‖ ≤ 1 := by
      calc ‖⟪eB q.2, eA q.1⟫_ℂ‖ ≤ ‖eB q.2‖ * ‖eA q.1‖ := norm_inner_le_norm _ _
        _ = 1 := by rw [heB.1 q.2, heA.1 q.1, mul_one]
    have h2 : ‖⟪fA q.1, fB q.2⟫_ℂ‖ ≤ 1 := by
      calc ‖⟪fA q.1, fB q.2⟫_ℂ‖ ≤ ‖fA q.1‖ * ‖fB q.2‖ := norm_inner_le_norm _ _
        _ = 1 := by rw [hfA.1 q.1, hfB.1 q.2, mul_one]
    have h12 : ‖⟪eB q.2, eA q.1⟫_ℂ‖ * ‖⟪fA q.1, fB q.2⟫_ℂ‖ ≤ 1 := by
      nlinarith [norm_nonneg ⟪eB q.2, eA q.1⟫_ℂ, norm_nonneg ⟪fA q.1, fB q.2⟫_ℂ]
    exact mul_le_of_le_one_right (mul_nonneg (hτ₀ q.1) (hσ₀ q.2)) h12
  have hswap_sum : Summable (fun p : ιB × ιA ↦
      ((τ p.2 * σ p.1 : ℝ) : ℂ) * (⟪eB p.1, eA p.2⟫_ℂ * ⟪fA p.2, fB p.1⟫_ℂ)) :=
    hsum_term.comp_injective (Equiv.prodComm ιB ιA).injective
  rw [← (Equiv.prodComm ιB ιA).tsum_eq
      (fun q : ιA × ιB ↦
        ((τ q.1 * σ q.2 : ℝ) : ℂ) * (⟪eB q.2, eA q.1⟫_ℂ * ⟪fA q.1, fB q.2⟫_ℂ))]
  dsimp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
  have hfiber_sum (b : ιB) : Summable (fun c : ιA ↦
      ((τ c * σ b : ℝ) : ℂ) * (⟪eB b, eA c⟫_ℂ * ⟪fA c, fB b⟫_ℂ)) := by
    refine .of_norm (.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun c ↦ ?_) (hτ_sum.mul_right (σ b)))
    rw [norm_mul, norm_mul, Complex.norm_of_nonneg (mul_nonneg (hτ₀ c) (hσ₀ b))]
    have h1 : ‖⟪eB b, eA c⟫_ℂ‖ ≤ 1 := by
      calc ‖⟪eB b, eA c⟫_ℂ‖ ≤ ‖eB b‖ * ‖eA c‖ := norm_inner_le_norm _ _
        _ = 1 := by rw [heB.1 b, heA.1 c, mul_one]
    have h2 : ‖⟪fA c, fB b⟫_ℂ‖ ≤ 1 := by
      calc ‖⟪fA c, fB b⟫_ℂ‖ ≤ ‖fA c‖ * ‖fB b‖ := norm_inner_le_norm _ _
        _ = 1 := by rw [hfA.1 c, hfB.1 b, mul_one]
    have h12 : ‖⟪eB b, eA c⟫_ℂ‖ * ‖⟪fA c, fB b⟫_ℂ‖ ≤ 1 := by
      nlinarith [norm_nonneg ⟪eB b, eA c⟫_ℂ, norm_nonneg ⟪fA c, fB b⟫_ℂ]
    exact mul_le_of_le_one_right (mul_nonneg (hτ₀ c) (hσ₀ b)) h12
  rw [hswap_sum.tsum_prod' hfiber_sum]
  rw [← (htrB (ContinuousLinearMap.adjoint A)).tsum_eq]
  refine tsum_congr fun i ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right]
  have hAe : HasSum (fun j : ιA ↦
      ⟪((τ j : ℂ) • rankOne ℂ (fA j) (eA j)) (eB i), fB i⟫_ℂ) ⟪A (eB i), fB i⟫_ℂ := by
    have h1 := (hsumA.mapL (ContinuousLinearMap.apply ℂ (BosonFockSpace n) (eB i)))
    have h2 := (h1.mapL (innerSL ℂ (fB i))).star
    have hval :
        star ((innerSL ℂ (fB i)) ((ContinuousLinearMap.apply ℂ (BosonFockSpace n) (eB i)) A)) =
          ⟪A (eB i), fB i⟫_ℂ := by
      simp [RCLike.star_def, inner_conj_symm]
    rw [hval] at h2
    refine h2.congr_fun fun j ↦ ?_
    change ⟪((τ j : ℂ) • rankOne ℂ (fA j) (eA j)) (eB i), fB i⟫_ℂ =
      star ⟪fB i, ((τ j : ℂ) • rankOne ℂ (fA j) (eA j)) (eB i)⟫_ℂ
    rw [RCLike.star_def, inner_conj_symm]
  rw [← hAe.tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun j ↦ ?_
  dsimp only
  rw [smul_apply, InnerProductSpace.rankOne_apply,
    inner_smul_left, inner_smul_left, Complex.conj_ofReal, inner_conj_symm, Complex.ofReal_mul]
  ring

/-! ### 4. $2n$-dimensional Gaussian characteristic-function overlap integral (Eq. 6.11) -/

private theorem measurePreserving_eigenvectorUnitary_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    MeasurePreserving (fun w : ι → ℝ ↦ (hA.eigenvectorUnitary : Matrix ι ι ℝ).mulVec w)
      volume volume := by
  let eL : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι :=
    (EuclideanSpace.basisFun ι ℝ).equiv hA.eigenvectorBasis (Equiv.refl ι)
  have hcomp :
      (fun w : ι → ℝ ↦ (hA.eigenvectorUnitary : Matrix ι ι ℝ).mulVec w) =
        (WithLp.ofLp : EuclideanSpace ℝ ι → ι → ℝ) ∘ eL ∘
          (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) := by
    ext w i
    simp only [Function.comp_apply, eL, OrthonormalBasis.equiv_apply_euclideanSpace,
      mulVec, dotProduct, hA.eigenvectorUnitary_apply, WithLp.ofLp_sum, Finset.sum_apply,
      WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  rw [hcomp]
  exact (PiLp.volume_preserving_ofLp ι).comp
    (eL.measurePreserving.comp (PiLp.volume_preserving_toLp ι))

private theorem measurableEmbedding_eigenvectorUnitary_mulVec {ι : Type*} [Fintype ι]
    [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    MeasurableEmbedding (fun w : ι → ℝ ↦ (hA.eigenvectorUnitary : Matrix ι ι ℝ).mulVec w) := by
  let eL : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι :=
    (EuclideanSpace.basisFun ι ℝ).equiv hA.eigenvectorBasis (Equiv.refl ι)
  have hcomp :
      (fun w : ι → ℝ ↦ (hA.eigenvectorUnitary : Matrix ι ι ℝ).mulVec w) =
        (WithLp.ofLp : EuclideanSpace ℝ ι → ι → ℝ) ∘ eL ∘
          (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) := by
    ext w i
    simp only [Function.comp_apply, eL, OrthonormalBasis.equiv_apply_euclideanSpace,
      mulVec, dotProduct, hA.eigenvectorUnitary_apply, WithLp.ofLp_sum, Finset.sum_apply,
      WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  rw [hcomp]
  exact ((MeasurableEquiv.toLp 2 (ι → ℝ)).symm.measurableEmbedding).comp
    (eL.toHomeomorph.measurableEmbedding.comp (MeasurableEquiv.toLp 2 (ι → ℝ)).measurableEmbedding)

private theorem integral_cexp_neg_posDef_quad {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) (d : ι → ℝ) :
    (∫ z : ι → ℝ,
      Complex.exp (-((dotProduct z (A.mulVec z) : ℝ) : ℂ) -
        2 * Complex.I * ((dotProduct z d : ℝ) : ℂ))) =
    ((((Real.sqrt Real.pi) ^ Fintype.card ι *
      Real.exp (-dotProduct d (A⁻¹.mulVec d)) / Real.sqrt A.det : ℝ)) : ℂ) := by
  have hAh : A.IsHermitian := hA.isHermitian
  let U : Matrix ι ι ℝ := hAh.eigenvectorUnitary
  let lam : ι → ℝ := hAh.eigenvalues
  have hlam_pos (j : ι) : 0 < lam j := hA.eigenvalues_pos j
  have hU_left : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hAh.eigenvectorUnitary
  have hU_right : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hAh.eigenvectorUnitary
  have hspec : A = U * Matrix.diagonal lam * Uᵀ := by
    have hs := hAh.spectral_theorem
    simpa [U, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] using hs
  have hA_inv : A⁻¹ = U * Matrix.diagonal (fun j ↦ (lam j)⁻¹) * Uᵀ := by
    refine Matrix.inv_eq_right_inv ?_
    have hdiag : Matrix.diagonal lam * Matrix.diagonal (fun j ↦ (lam j)⁻¹) = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      convert Matrix.diagonal_one (n := ι) (α := ℝ) with j
      exact mul_inv_cancel₀ (hlam_pos j).ne'
    calc
      A * (U * Matrix.diagonal (fun j ↦ (lam j)⁻¹) * Uᵀ)
        = U * Matrix.diagonal lam * (Uᵀ * U) * Matrix.diagonal (fun j ↦ (lam j)⁻¹) * Uᵀ := by
          conv_lhs => rw [hspec]
          simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal lam * Matrix.diagonal (fun j ↦ (lam j)⁻¹)) * Uᵀ := by
          rw [hU_left, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [hdiag, Matrix.mul_one, hU_right]
  let b : ι → ℝ := Uᵀ.mulVec d
  have hmp := measurePreserving_eigenvectorUnitary_mulVec hAh
  have hemb := measurableEmbedding_eigenvectorUnitary_mulVec hAh
  rw [← hmp.integral_comp hemb]
  have hdot_U (x y : ι → ℝ) : dotProduct (U.mulVec x) y = dotProduct x (Uᵀ.mulVec y) := by
    simp only [dotProduct, mulVec, transpose_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hquad (w : ι → ℝ) :
      dotProduct (U.mulVec w) (A.mulVec (U.mulVec w)) = ∑ j : ι, lam j * w j ^ 2 := by
    calc
      dotProduct (U.mulVec w) (A.mulVec (U.mulVec w))
        = dotProduct (U.mulVec w)
            (U.mulVec ((Matrix.diagonal lam).mulVec ((Uᵀ * U).mulVec w))) := by
          conv_lhs => rw [hspec]
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = dotProduct w ((Matrix.diagonal lam).mulVec w) := by
          rw [hU_left, Matrix.one_mulVec, hdot_U, Matrix.mulVec_mulVec, hU_left, Matrix.one_mulVec]
      _ = ∑ j : ι, lam j * w j ^ 2 := by
          simp only [dotProduct, mulVec_diagonal]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
  have hlin (w : ι → ℝ) :
      dotProduct (U.mulVec w) d = ∑ j : ι, b j * w j := by
    rw [hdot_U]
    simp only [b, dotProduct, mul_comm]
  have hprod_pt (w : ι → ℝ) :
      Complex.exp (-((dotProduct (U.mulVec w) (A.mulVec (U.mulVec w)) : ℝ) : ℂ) -
          2 * Complex.I * ((dotProduct (U.mulVec w) d : ℝ) : ℂ)) =
        ∏ j : ι,
          Complex.exp ((-(lam j : ℂ)) * (w j : ℂ) ^ 2 +
            (-2 * Complex.I * (b j : ℂ)) * (w j : ℂ) + 0) := by
    rw [hquad w, hlin w, ← Complex.exp_sum]
    congr 1
    push_cast
    simp only [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  refine (integral_congr_ae (.of_forall fun w ↦ hprod_pt w)).trans ?_
  rw [MeasureTheory.integral_fintype_prod_volume_eq_prod
    (f := fun j (t : ℝ) ↦
      Complex.exp ((-(lam j : ℂ)) * (t : ℂ) ^ 2 +
        (-2 * Complex.I * (b j : ℂ)) * (t : ℂ) + 0))]
  have h1d (j : ι) :
      (∫ t : ℝ,
        Complex.exp ((-(lam j : ℂ)) * (t : ℂ) ^ 2 +
          (-2 * Complex.I * (b j : ℂ)) * (t : ℂ) + 0)) =
      (((Real.sqrt Real.pi * (Real.sqrt (lam j))⁻¹ *
        Real.exp (-(b j ^ 2 / lam j)) : ℝ)) : ℂ) := by
    have hre : (-(lam j : ℂ)).re < 0 := by
      simp [hlam_pos j]
    rw [integral_cexp_quadratic hre]
    have hcpow :
        ((Real.pi : ℂ) / -(-(lam j : ℂ))) ^ (1 / 2 : ℂ) =
          (((Real.sqrt Real.pi * (Real.sqrt (lam j))⁻¹ : ℝ)) : ℂ) := by
      have hdiv : (Real.pi : ℂ) / -(-(lam j : ℂ)) = ((Real.pi / lam j : ℝ) : ℂ) := by
        rw [neg_neg, Complex.ofReal_div]
      have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
      rw [hdiv, hhalf, ← Complex.ofReal_cpow (div_nonneg Real.pi_pos.le (hlam_pos j).le),
        ← Real.sqrt_eq_rpow, Real.sqrt_div Real.pi_pos.le, div_eq_mul_inv]
    have hexp :
        Complex.exp (0 - (-2 * Complex.I * (b j : ℂ)) ^ 2 / (4 * -(lam j : ℂ))) =
          ((Real.exp (-(b j ^ 2 / lam j)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]
      congr 1
      have hne : (lam j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hlam_pos j).ne'
      have hI : Complex.I ^ 2 = -1 := Complex.I_sq
      push_cast
      field_simp [hne]
      linear_combination 4 * (b j : ℂ) ^ 2 * hI
    rw [hcpow, hexp, ← Complex.ofReal_mul]
  simp_rw [h1d, ← Complex.ofReal_prod]
  congr 1
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    ← Real.exp_sum, Finset.sum_neg_distrib]
  have hdet : Real.sqrt A.det = ∏ j : ι, Real.sqrt (lam j) := by
    have hd : A.det = ∏ j : ι, lam j := by
      simpa [lam] using hAh.det_eq_prod_eigenvalues
    rw [hd, Real.sqrt_prod _ fun j _ ↦ (hlam_pos j).le]
  have hprod_inv : (∏ j : ι, (Real.sqrt (lam j))⁻¹) = (Real.sqrt A.det)⁻¹ := by
    rw [hdet, Finset.prod_inv_distrib]
  have hquad_inv : (∑ j : ι, b j ^ 2 / lam j) = dotProduct d (A⁻¹.mulVec d) := by
    calc
      (∑ j : ι, b j ^ 2 / lam j)
        = dotProduct b ((Matrix.diagonal fun j ↦ (lam j)⁻¹).mulVec b) := by
          simp only [dotProduct, mulVec_diagonal]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
      _ = dotProduct d (A⁻¹.mulVec d) := by
          rw [hA_inv]
          simp only [b, Matrix.mulVec_mulVec, Matrix.mul_assoc]
          rw [dotProduct_comm (Uᵀ.mulVec d), ← hdot_U, dotProduct_comm, Matrix.mulVec_mulVec]
  rw [hprod_inv, hquad_inv]
  ring

/-- **$2n$-dimensional Gaussian phase-space overlap integral** for arbitrary positive definite
real symmetric matrices $C_1, C_2$ and complex mean vectors $\mathbf{m}_1, \mathbf{m}_2 \in
\mathbb{C}^n$. -/
theorem integral_gaussian_phase_overlap
    {C₁ C₂ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hC₁ : C₁.PosDef) (hC₂ : C₂.PosDef) (m₁ m₂ : Fin n → ℂ) :
    (1 / (Real.pi : ℂ) ^ n) *
      (∫ z : Fin n ⊕ Fin n → ℝ,
        star (Complex.exp (-2 * Complex.I * (symplecticForm (ofRealPhase z) m₁ : ℂ) -
          (quadVar C₁ (ofRealPhase z) : ℂ))) *
        Complex.exp (-2 * Complex.I * (symplecticForm (ofRealPhase z) m₂ : ℂ) -
          (quadVar C₂ (ofRealPhase z) : ℂ))) =
    ((Real.exp (-dotProduct
        ((Matrix.symplecticJ n).mulVec (toRealPhase (m₂ - m₁)))
        ((C₁ + C₂)⁻¹.mulVec ((Matrix.symplecticJ n).mulVec (toRealPhase (m₂ - m₁))))) /
      Real.sqrt (C₁ + C₂).det : ℝ) : ℂ) := by
  let dm := (Matrix.symplecticJ n).mulVec (toRealPhase (m₂ - m₁))
  have hpt (z : Fin n ⊕ Fin n → ℝ) :
      star (Complex.exp (-2 * Complex.I * (symplecticForm (ofRealPhase z) m₁ : ℂ) -
          (quadVar C₁ (ofRealPhase z) : ℂ))) *
        Complex.exp (-2 * Complex.I * (symplecticForm (ofRealPhase z) m₂ : ℂ) -
          (quadVar C₂ (ofRealPhase z) : ℂ)) =
      Complex.exp (-((dotProduct z ((C₁ + C₂).mulVec z) : ℝ) : ℂ) -
        2 * Complex.I * ((dotProduct z dm : ℝ) : ℂ)) := by
    rw [RCLike.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    have hconj :
        (starRingEnd ℂ) (-2 * Complex.I * (symplecticForm (ofRealPhase z) m₁ : ℂ) -
          (quadVar C₁ (ofRealPhase z) : ℂ)) =
        2 * Complex.I * (symplecticForm (ofRealPhase z) m₁ : ℂ) -
          (quadVar C₁ (ofRealPhase z) : ℂ) := by
      apply Complex.ext <;> simp
    have hq :
        quadVar C₁ (ofRealPhase z) + quadVar C₂ (ofRealPhase z) =
          dotProduct z ((C₁ + C₂).mulVec z) := by
      simp [quadVar_def, Matrix.add_mulVec, dotProduct_add]
    have hω :
        symplecticForm (ofRealPhase z) m₂ - symplecticForm (ofRealPhase z) m₁ =
          dotProduct z dm := by
      have hsub : m₂ - m₁ = m₂ + (-1 : ℝ) • m₁ := by
        ext k
        simp [sub_eq_add_neg]
      have hlin :
          symplecticForm (ofRealPhase z) (m₂ - m₁) =
            symplecticForm (ofRealPhase z) m₂ - symplecticForm (ofRealPhase z) m₁ := by
        rw [hsub, symplecticForm_add_right, symplecticForm_smul_right]
        ring
      rw [← hlin, symplecticForm_def, toRealPhase_ofRealPhase]
    rw [hconj, ← hq, ← hω]
    push_cast
    ring
  simp_rw [hpt]
  rw [integral_cexp_neg_posDef_quad (hC₁.add hC₂) dm]
  have hcard : Fintype.card (Fin n ⊕ Fin n) = 2 * n := by
    simp [two_mul]
  have hpi_pow : (Real.sqrt Real.pi) ^ Fintype.card (Fin n ⊕ Fin n) = Real.pi ^ n := by
    rw [hcard, pow_mul, Real.sq_sqrt Real.pi_pos.le]
  have hpi_ne : (Real.pi : ℂ) ^ n ≠ 0 :=
    pow_ne_zero n (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
  rw [hpi_pow]
  dsimp only [dm]
  push_cast
  field_simp [hpi_ne]

/-- **$2n$-dimensional Gaussian characteristic-function overlap integral**: for any two $n$-mode
Gaussian states $\rho_1, \rho_2$,
$$\frac{1}{\pi^n} \int_{\mathbf{z} \in \mathbb{R}^{2n}}
\overline{\widehat{\rho}_1(\mathbf{z})} \widehat{\rho}_2(\mathbf{z})\,\mathrm{d}\mathbf{z}
= \frac{\exp(-\Delta\widetilde{\mathbf{m}}^T (C_1 + C_2)^{-1} \Delta\widetilde{\mathbf{m}})}
{\sqrt{\det(C_1 + C_2)}}$$
where $\Delta\widetilde{\mathbf{m}} = J\,\mathrm{toRealPhase}(\mathbf{m}_2 - \mathbf{m}_1)$
(Section 6, Eq. 6.11, lines 558–564). -/
theorem integral_mul_charFun_gaussian (ρ₁ ρ₂ : GaussianState n) :
    (1 / (Real.pi : ℂ) ^ n) *
      (∫ z : Fin n ⊕ Fin n → ℝ,
        star (charFun ρ₁ (ofRealPhase z)) * charFun ρ₂ (ofRealPhase z)) =
    ((Real.exp (-dotProduct
        ((Matrix.symplecticJ n).mulVec (toRealPhase (ρ₂.mean - ρ₁.mean)))
        ((ρ₁.cov + ρ₂.cov)⁻¹.mulVec
          ((Matrix.symplecticJ n).mulVec (toRealPhase (ρ₂.mean - ρ₁.mean))))) /
      Real.sqrt (ρ₁.cov + ρ₂.cov).det : ℝ) : ℂ) := by
  simp_rw [charFun_def, charExponent_def]
  exact integral_gaussian_phase_overlap
    ρ₁.cov_isGaussian.posDef ρ₂.cov_isGaussian.posDef ρ₁.mean ρ₂.mean

/-- Specialization of the $2n$-dimensional Gaussian overlap integral when $\rho_2$ is centered
($\mathbf{m}_2 = \mathbf{0}$), matching **Equation (6.11)** verbatim with
$\widetilde{\mathbf{m}}_1 = (-\mathrm{Im}\,\mathbf{m}_1, \mathrm{Re}\,\mathbf{m}_1)^T$. -/
theorem integral_charFun_mul_charFun_of_mean_zero (ρ₁ ρ₂ : GaussianState n)
    (h₂ : ρ₂.mean = 0) :
    (1 / (Real.pi : ℂ) ^ n) *
      (∫ z : Fin n ⊕ Fin n → ℝ,
        charFun ρ₁ (ofRealPhase z) * charFun ρ₂ (ofRealPhase z)) =
    ((Real.exp (-dotProduct (tildeMean ρ₁.mean)
        ((ρ₁.cov + ρ₂.cov)⁻¹.mulVec (tildeMean ρ₁.mean))) /
      Real.sqrt (ρ₁.cov + ρ₂.cov).det : ℝ) : ℂ) := by
  have hneg :
      (∫ z : Fin n ⊕ Fin n → ℝ,
        charFun ρ₁ (ofRealPhase z) * charFun ρ₂ (ofRealPhase z)) =
      ∫ z : Fin n ⊕ Fin n → ℝ,
        star (charFun ρ₁ (ofRealPhase z)) * charFun ρ₂ (ofRealPhase z) := by
    rw [← MeasureTheory.integral_neg_eq_self
      (fun z : Fin n ⊕ Fin n → ℝ ↦ charFun ρ₁ (ofRealPhase z) * charFun ρ₂ (ofRealPhase z))]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    have hz : ofRealPhase (-z) = -ofRealPhase z := by
      simpa using ofRealPhase_sub 0 z
    have hρ₂ : charFun ρ₂ (-ofRealPhase z) = charFun ρ₂ (ofRealPhase z) := by
      have hq : quadVar ρ₂.cov (-ofRealPhase z) = quadVar ρ₂.cov (ofRealPhase z) := by
        simpa using quadVar_smul ρ₂.cov (-1 : ℝ) (ofRealPhase z)
      simp [charFun_def, charExponent_def, h₂, symplecticForm_def, hq]
    dsimp only
    rw [hz, charFun_neg, hρ₂]
  have htilde :
      (Matrix.symplecticJ n).mulVec (toRealPhase (ρ₂.mean - ρ₁.mean)) = tildeMean ρ₁.mean := by
    rw [h₂, zero_sub]
    ext (k | k) <;>
      simp [Matrix.symplecticJ_def, mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]
  rw [hneg, integral_mul_charFun_gaussian, htilde]

end Papers.arxiv_2102_06708
