module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haixia Li, "Finite time blow-up for the
   heat flow of H-surface with constant mean curvature", arXiv:2104.01513v1,
   https://arxiv.org/abs/2104.01513v1. Original paper copyright (c) 2021 Haixia Li, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PaperLib.Analysis.EllipticBoundarySystems.VectorSobolev
public import TauCeti.Analysis.Sobolev.W1p.Extension
public import TauCeti.Analysis.Sobolev.W1p.Zero

import Mathlib.Analysis.Normed.Operator.Extend
import Papers.arxiv_2104_01513.WentePolar
import Papers.arxiv_2104_01513.WentePotential
import Papers.arxiv_2104_01513.WenteTest
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Wente's Compensated-Compactness Trilinear Extension on `H¹₀(Ω; ℝ³)`

This module extends the scalar determinant triple form `(c, a, b) ↦ ∫_Ω c (a_x b_y - a_y b_x)`
uniquely by continuity from `C_c^∞(Ω; ℝ)` to `W^{1,2}_0(Ω)` (`TauCeti.W1p0 volume Omega 2`),
yielding the continuous trilinear form `w1p0DetBilin` and its `H¹₀(Ω; ℝ³)` vector triple-volume
counterpart `wenteTripleBilin`.

## Main declarations

* `Papers.arxiv_2104_01513.ofTestW1p0`: dense linear embedding `𝓓(Ω, ℝ) →ₗ[ℝ] W^{1,2}_0(Ω)`.
* `Papers.arxiv_2104_01513.w1p0DetBilin`: continuous trilinear extension of
  `∫_Ω c (a_x b_y - a_y b_x)` to `(W^{1,2}_0(Ω))³`, with `w1p0DetBilin_norm_le`,
  `w1p0DetBilin_cyclic`, and `w1p0DetBilin_eq_integral_of_bounded`.
* `Papers.arxiv_2104_01513.wenteTripleBilin`: continuous cyclic-symmetric trilinear extension of
  `∫_Ω u · (v_x ∧ w_y)` (symmetrized in `(v, w)`) to `(H¹₀(Ω; ℝ³))³`.
-/

public section

noncomputable section

namespace Papers.arxiv_2104_01513

open Bornology Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Topology

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- The canonical linear embedding of `C_c^∞(Ω; ℝ)` into `W^{1,2}_0(Ω)`. -/
@[expose] def ofTestW1p0 (Omega : Opens (EuclideanSpace ℝ (Fin 2))) :
    𝓓(Omega, ℝ) →ₗ[ℝ] TauCeti.W1p0 volume Omega 2 where
  toFun φ := ⟨TauCeti.W1p.ofTestFunctionₗ volume Omega 2 φ,
    TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
  map_add' φ ψ := Subtype.ext (map_add (TauCeti.W1p.ofTestFunctionₗ volume Omega 2) φ ψ)
  map_smul' c φ := Subtype.ext (map_smul (TauCeti.W1p.ofTestFunctionₗ volume Omega 2) c φ)

@[simp]
theorem coe_ofTestW1p0 (Omega : Opens (EuclideanSpace ℝ (Fin 2))) (φ : 𝓓(Omega, ℝ)) :
    (ofTestW1p0 Omega φ : TauCeti.W1p volume Omega 2) =
      TauCeti.W1p.ofTestFunctionₗ volume Omega 2 φ := rfl

/-- The test-function embedding `ofTestW1p0 Omega` has dense range in `W^{1,2}_0(Ω)`. -/
theorem denseRange_ofTestW1p0 (Omega : Opens (EuclideanSpace ℝ (Fin 2))) :
    DenseRange (ofTestW1p0 Omega) := by
  rw [denseRange_iff_closure_range, eq_univ_iff_forall]
  intro u
  have hu : (u : TauCeti.W1p volume Omega 2) ∈
      closure (Set.range (TauCeti.W1p.ofTestFunctionₗ volume Omega 2)) := by
    rw [← TauCeti.coe_w1p0Submodule]
    exact u.2
  rw [Metric.mem_closure_iff] at hu ⊢
  intro ε hε
  obtain ⟨y, ⟨φ, rfl⟩, hy⟩ := hu ε hε
  exact ⟨ofTestW1p0 Omega φ, ⟨φ, rfl⟩, hy⟩

private lemma norm_gradient_ofTestW1p0_sq (Omega : Opens E2) (φ : 𝓓(Omega, ℝ)) :
    ‖TauCeti.W1p.gradient (ofTestW1p0 Omega φ : TauCeti.W1p volume Omega 2)‖ ^ 2 =
      ∫ x : E2, ‖∇ (φ : E2 → ℝ) x‖ ^ 2 := by
  rw [← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq, coe_ofTestW1p0,
    TauCeti.W1p.gradient_ofTestFunctionₗ]
  have h1 : ∫ x in (Omega : Set E2), ‖TauCeti.gradientTestFunctionLp (mu := volume) 2 φ x‖ ^ 2 =
      ∫ x in (Omega : Set E2), ‖∇ (φ : E2 → ℝ) x‖ ^ 2 :=
    integral_congr_ae ((TauCeti.gradientTestFunctionLp_apply_ae 2 φ).mono fun x hx ↦ by
      dsimp only; rw [hx])
  rw [h1]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
  have hx_not : x ∉ tsupport (φ : E2 → ℝ) := fun h ↦ hx (φ.tsupport_subset h)
  have hloc : (φ : E2 → ℝ) =ᶠ[𝓝 x] fun _ ↦ 0 :=
    notMem_tsupport_iff_eventuallyEq.mp hx_not
  have hfd : fderiv ℝ (φ : E2 → ℝ) x = 0 := by rw [hloc.fderiv_eq]; simp
  have hgr : ∇ (φ : E2 → ℝ) x = 0 := by
    change (toDual ℝ E2).symm (fderiv ℝ (φ : E2 → ℝ) x) = 0
    rw [hfd, map_zero]
  simp [hgr]

private lemma norm_gradient_le_norm_w1p0 {Omega : Opens E2} (u : TauCeti.W1p0 volume Omega 2) :
    ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Omega 2)‖ ≤ ‖u‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg u)
  change ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Omega 2)‖ ^ 2 ≤
    ‖(u : TauCeti.W1p volume Omega 2)‖ ^ 2
  rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]
  linarith [sq_nonneg ‖TauCeti.W1p.value (u : TauCeti.W1p volume Omega 2)‖]

private def detRaw {Omega : Opens E2} (φ ψ η : 𝓓(Omega, ℝ)) : ℝ :=
  ∫ x : E2, (φ : E2 → ℝ) x * jac2D (ψ : E2 → ℝ) (η : E2 → ℝ) x

private lemma detRaw_bound (Omega : Opens E2) (φ ψ η : 𝓓(Omega, ℝ)) :
    |detRaw φ ψ η| ≤ ‖ofTestW1p0 Omega φ‖ * ‖ofTestW1p0 Omega ψ‖ * ‖ofTestW1p0 Omega η‖ := by
  have hbd := abs_integral_mul_jac2D_le (φ.contDiff.of_le (by simp))
    (ψ.contDiff.of_le (by simp)) (η.contDiff.of_le (by simp))
    φ.hasCompactSupport ψ.hasCompactSupport η.hasCompactSupport
  have hnorm (α : 𝓓(Omega, ℝ)) :
      √(∫ x : E2, ‖∇ (α : E2 → ℝ) x‖ ^ 2) ≤ ‖ofTestW1p0 Omega α‖ := by
    rw [← norm_gradient_ofTestW1p0_sq Omega α, Real.sqrt_sq (norm_nonneg _)]
    exact norm_gradient_le_norm_w1p0 (ofTestW1p0 Omega α)
  calc |detRaw φ ψ η|
      ≤ √(∫ x : E2, ‖∇ (φ : E2 → ℝ) x‖ ^ 2) * √(∫ x : E2, ‖∇ (ψ : E2 → ℝ) x‖ ^ 2) *
          √(∫ x : E2, ‖∇ (η : E2 → ℝ) x‖ ^ 2) := hbd
    _ ≤ ‖ofTestW1p0 Omega φ‖ * ‖ofTestW1p0 Omega ψ‖ * ‖ofTestW1p0 Omega η‖ := by
        gcongr <;> [exact hnorm φ; exact hnorm ψ; exact hnorm η]

private lemma jac2D_continuous {a b : E2 → ℝ} (ha : ContDiff ℝ 2 a) (hb : ContDiff ℝ 2 b) :
    Continuous (jac2D a b) :=
  (((ContinuousLinearMap.apply ℝ ℝ wBasisX).continuous.comp
    (ha.continuous_fderiv two_ne_zero)).mul
      ((ContinuousLinearMap.apply ℝ ℝ wBasisY).continuous.comp
        (hb.continuous_fderiv two_ne_zero))).sub
    (((ContinuousLinearMap.apply ℝ ℝ wBasisY).continuous.comp
      (ha.continuous_fderiv two_ne_zero)).mul
        ((ContinuousLinearMap.apply ℝ ℝ wBasisX).continuous.comp
          (hb.continuous_fderiv two_ne_zero)))

private lemma detRaw_integrable {Omega : Opens E2} (φ ψ η : 𝓓(Omega, ℝ)) :
    Integrable (fun x : E2 ↦ (φ : E2 → ℝ) x * jac2D (ψ : E2 → ℝ) (η : E2 → ℝ) x) volume :=
  (φ.continuous.mul (jac2D_continuous (ψ.contDiff.of_le (by simp))
    (η.contDiff.of_le (by simp)))).integrable_of_hasCompactSupport φ.hasCompactSupport.mul_right

private lemma detRaw_add_right {Omega : Opens E2} (φ ψ η₁ η₂ : 𝓓(Omega, ℝ)) :
    detRaw φ ψ (η₁ + η₂) = detRaw φ ψ η₁ + detRaw φ ψ η₂ := by
  have hpt (x : E2) : (φ : E2 → ℝ) x * jac2D (ψ : E2 → ℝ) (⇑(η₁ + η₂)) x =
      (φ : E2 → ℝ) x * jac2D (ψ : E2 → ℝ) (η₁ : E2 → ℝ) x +
        (φ : E2 → ℝ) x * jac2D (ψ : E2 → ℝ) (η₂ : E2 → ℝ) x := by
    have hfd : fderiv ℝ (⇑(η₁ + η₂)) x =
        fderiv ℝ (η₁ : E2 → ℝ) x + fderiv ℝ (η₂ : E2 → ℝ) x := by
      change fderiv ℝ ((η₁ : E2 → ℝ) + (η₂ : E2 → ℝ)) x = _
      exact fderiv_add (η₁.contDiff.differentiable (by simp) x)
        (η₂.contDiff.differentiable (by simp) x)
    rw [jac2D_def, jac2D_def, jac2D_def, hfd]
    simp only [add_apply]
    ring
  rw [detRaw, funext hpt, integral_add (detRaw_integrable φ ψ η₁) (detRaw_integrable φ ψ η₂)]
  rfl

private lemma detRaw_smul_right {Omega : Opens E2} (c : ℝ) (φ ψ η : 𝓓(Omega, ℝ)) :
    detRaw φ ψ (c • η) = c * detRaw φ ψ η := by
  have hpt (x : E2) : (φ : E2 → ℝ) x * jac2D (ψ : E2 → ℝ) (⇑(c • η)) x =
      c * ((φ : E2 → ℝ) x * jac2D (ψ : E2 → ℝ) (η : E2 → ℝ) x) := by
    have hfd : fderiv ℝ (⇑(c • η)) x = c • fderiv ℝ (η : E2 → ℝ) x := by
      change fderiv ℝ (c • (η : E2 → ℝ)) x = _
      exact fderiv_const_smul (η.contDiff.differentiable (by simp) x) c
    rw [jac2D_def, jac2D_def, hfd]
    simp only [smul_apply, smul_eq_mul]
    ring
  rw [detRaw, funext hpt, integral_const_mul]
  rfl

private lemma detRaw_add_mid {Omega : Opens E2} (φ ψ₁ ψ₂ η : 𝓓(Omega, ℝ)) :
    detRaw φ (ψ₁ + ψ₂) η = detRaw φ ψ₁ η + detRaw φ ψ₂ η := by
  have hpt (x : E2) : (φ : E2 → ℝ) x * jac2D (⇑(ψ₁ + ψ₂)) (η : E2 → ℝ) x =
      (φ : E2 → ℝ) x * jac2D (ψ₁ : E2 → ℝ) (η : E2 → ℝ) x +
        (φ : E2 → ℝ) x * jac2D (ψ₂ : E2 → ℝ) (η : E2 → ℝ) x := by
    have hfd : fderiv ℝ (⇑(ψ₁ + ψ₂)) x =
        fderiv ℝ (ψ₁ : E2 → ℝ) x + fderiv ℝ (ψ₂ : E2 → ℝ) x := by
      change fderiv ℝ ((ψ₁ : E2 → ℝ) + (ψ₂ : E2 → ℝ)) x = _
      exact fderiv_add (ψ₁.contDiff.differentiable (by simp) x)
        (ψ₂.contDiff.differentiable (by simp) x)
    rw [jac2D_def, jac2D_def, jac2D_def, hfd]
    simp only [add_apply]
    ring
  rw [detRaw, funext hpt, integral_add (detRaw_integrable φ ψ₁ η) (detRaw_integrable φ ψ₂ η)]
  rfl

private lemma detRaw_smul_mid {Omega : Opens E2} (c : ℝ) (φ ψ η : 𝓓(Omega, ℝ)) :
    detRaw φ (c • ψ) η = c * detRaw φ ψ η := by
  have hpt (x : E2) : (φ : E2 → ℝ) x * jac2D (⇑(c • ψ)) (η : E2 → ℝ) x =
      c * ((φ : E2 → ℝ) x * jac2D (ψ : E2 → ℝ) (η : E2 → ℝ) x) := by
    have hfd : fderiv ℝ (⇑(c • ψ)) x = c • fderiv ℝ (ψ : E2 → ℝ) x := by
      change fderiv ℝ (c • (ψ : E2 → ℝ)) x = _
      exact fderiv_const_smul (ψ.contDiff.differentiable (by simp) x) c
    rw [jac2D_def, jac2D_def, hfd]
    simp only [smul_apply, smul_eq_mul]
    ring
  rw [detRaw, funext hpt, integral_const_mul]
  rfl

private lemma detRaw_add_left {Omega : Opens E2} (φ₁ φ₂ ψ η : 𝓓(Omega, ℝ)) :
    detRaw (φ₁ + φ₂) ψ η = detRaw φ₁ ψ η + detRaw φ₂ ψ η := by
  have hpt (x : E2) : (⇑(φ₁ + φ₂)) x * jac2D (ψ : E2 → ℝ) (η : E2 → ℝ) x =
      (φ₁ : E2 → ℝ) x * jac2D (ψ : E2 → ℝ) (η : E2 → ℝ) x +
        (φ₂ : E2 → ℝ) x * jac2D (ψ : E2 → ℝ) (η : E2 → ℝ) x := by
    change ((φ₁ : E2 → ℝ) x + (φ₂ : E2 → ℝ) x) * _ = _
    ring
  rw [detRaw, funext hpt, integral_add (detRaw_integrable φ₁ ψ η) (detRaw_integrable φ₂ ψ η)]
  rfl

private lemma detRaw_smul_left {Omega : Opens E2} (c : ℝ) (φ ψ η : 𝓓(Omega, ℝ)) :
    detRaw (c • φ) ψ η = c * detRaw φ ψ η := by
  have hpt (x : E2) : (⇑(c • φ)) x * jac2D (ψ : E2 → ℝ) (η : E2 → ℝ) x =
      c * ((φ : E2 → ℝ) x * jac2D (ψ : E2 → ℝ) (η : E2 → ℝ) x) := by
    change (c * (φ : E2 → ℝ) x) * _ = _
    ring
  rw [detRaw, funext hpt, integral_const_mul]
  rfl

private def detRawₗ₁ {Omega : Opens E2} (φ ψ : 𝓓(Omega, ℝ)) : 𝓓(Omega, ℝ) →ₗ[ℝ] ℝ where
  toFun η := detRaw φ ψ η
  map_add' := detRaw_add_right φ ψ
  map_smul' c η := detRaw_smul_right c φ ψ η

@[irreducible]
private def w1p0DetBilin₁ (Omega : Opens E2) (φ ψ : 𝓓(Omega, ℝ)) :
    TauCeti.W1p0 volume Omega 2 →L[ℝ] ℝ :=
  (detRawₗ₁ φ ψ).extendOfNorm (ofTestW1p0 Omega)

private lemma w1p0DetBilin₁_ofTest (Omega : Opens E2) (φ ψ η : 𝓓(Omega, ℝ)) :
    w1p0DetBilin₁ Omega φ ψ (ofTestW1p0 Omega η) = detRaw φ ψ η := by
  unfold w1p0DetBilin₁
  exact LinearMap.extendOfNorm_eq (denseRange_ofTestW1p0 Omega)
    ⟨‖ofTestW1p0 Omega φ‖ * ‖ofTestW1p0 Omega ψ‖, fun η' ↦ by
      change |detRaw φ ψ η'| ≤ (‖ofTestW1p0 Omega φ‖ * ‖ofTestW1p0 Omega ψ‖) * ‖ofTestW1p0 Omega η'‖
      exact detRaw_bound Omega φ ψ η'⟩ η

private lemma w1p0DetBilin₁_opNorm_le (Omega : Opens E2) (φ ψ : 𝓓(Omega, ℝ)) :
    ‖w1p0DetBilin₁ Omega φ ψ‖ ≤ ‖ofTestW1p0 Omega φ‖ * ‖ofTestW1p0 Omega ψ‖ := by
  unfold w1p0DetBilin₁
  exact LinearMap.opNorm_extendOfNorm_le (denseRange_ofTestW1p0 Omega) (by positivity) fun η' ↦ by
    change |detRaw φ ψ η'| ≤ (‖ofTestW1p0 Omega φ‖ * ‖ofTestW1p0 Omega ψ‖) * ‖ofTestW1p0 Omega η'‖
    exact detRaw_bound Omega φ ψ η'

private lemma w1p0DetBilin₁_add_mid (Omega : Opens E2) (φ ψ₁ ψ₂ : 𝓓(Omega, ℝ)) :
    w1p0DetBilin₁ Omega φ (ψ₁ + ψ₂) = w1p0DetBilin₁ Omega φ ψ₁ + w1p0DetBilin₁ Omega φ ψ₂ := by
  refine ContinuousLinearMap.ext fun η' ↦ ?_
  exact congrFun ((denseRange_ofTestW1p0 Omega).equalizer
    (w1p0DetBilin₁ Omega φ (ψ₁ + ψ₂)).continuous
    (w1p0DetBilin₁ Omega φ ψ₁ + w1p0DetBilin₁ Omega φ ψ₂).continuous
    (funext fun η ↦ by simp [w1p0DetBilin₁_ofTest, detRaw_add_mid])) η'

private lemma w1p0DetBilin₁_smul_mid (Omega : Opens E2) (c : ℝ) (φ ψ : 𝓓(Omega, ℝ)) :
    w1p0DetBilin₁ Omega φ (c • ψ) = c • w1p0DetBilin₁ Omega φ ψ := by
  refine ContinuousLinearMap.ext fun η' ↦ ?_
  exact congrFun ((denseRange_ofTestW1p0 Omega).equalizer
    (w1p0DetBilin₁ Omega φ (c • ψ)).continuous
    (c • w1p0DetBilin₁ Omega φ ψ).continuous
    (funext fun η ↦ by simp [w1p0DetBilin₁_ofTest, detRaw_smul_mid])) η'

private def detRaw₂Pt (Omega : Opens E2) (φ : 𝓓(Omega, ℝ)) (w : TauCeti.W1p0 volume Omega 2) :
    𝓓(Omega, ℝ) →ₗ[ℝ] ℝ where
  toFun ψ := w1p0DetBilin₁ Omega φ ψ w
  map_add' ψ₁ ψ₂ :=
    congrArg (fun f : TauCeti.W1p0 volume Omega 2 →L[ℝ] ℝ ↦ f w)
      (w1p0DetBilin₁_add_mid Omega φ ψ₁ ψ₂)
  map_smul' c ψ :=
    congrArg (fun f : TauCeti.W1p0 volume Omega 2 →L[ℝ] ℝ ↦ f w)
      (w1p0DetBilin₁_smul_mid Omega c φ ψ)

@[irreducible]
private def w1p0DetBilin₂Pt (Omega : Opens E2) (φ : 𝓓(Omega, ℝ))
    (w : TauCeti.W1p0 volume Omega 2) : TauCeti.W1p0 volume Omega 2 →L[ℝ] ℝ :=
  (detRaw₂Pt Omega φ w).extendOfNorm (ofTestW1p0 Omega)

private lemma w1p0DetBilin₂Pt_norm_bd (Omega : Opens E2) (φ : 𝓓(Omega, ℝ))
    (w : TauCeti.W1p0 volume Omega 2) (ψ' : 𝓓(Omega, ℝ)) :
    ‖detRaw₂Pt Omega φ w ψ'‖ ≤ (‖ofTestW1p0 Omega φ‖ * ‖w‖) * ‖ofTestW1p0 Omega ψ'‖ := by
  calc ‖w1p0DetBilin₁ Omega φ ψ' w‖
      ≤ ‖w1p0DetBilin₁ Omega φ ψ'‖ * ‖w‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ (‖ofTestW1p0 Omega φ‖ * ‖ofTestW1p0 Omega ψ'‖) * ‖w‖ :=
        mul_le_mul_of_nonneg_right (w1p0DetBilin₁_opNorm_le Omega φ ψ') (norm_nonneg _)
    _ = (‖ofTestW1p0 Omega φ‖ * ‖w‖) * ‖ofTestW1p0 Omega ψ'‖ := by ring

private lemma w1p0DetBilin₂Pt_ofTest (Omega : Opens E2) (φ ψ : 𝓓(Omega, ℝ))
    (w : TauCeti.W1p0 volume Omega 2) :
    w1p0DetBilin₂Pt Omega φ w (ofTestW1p0 Omega ψ) = w1p0DetBilin₁ Omega φ ψ w := by
  unfold w1p0DetBilin₂Pt
  exact LinearMap.extendOfNorm_eq (denseRange_ofTestW1p0 Omega)
    ⟨‖ofTestW1p0 Omega φ‖ * ‖w‖, w1p0DetBilin₂Pt_norm_bd Omega φ w⟩ ψ

private lemma w1p0DetBilin₂Pt_norm_le (Omega : Opens E2) (φ : 𝓓(Omega, ℝ))
    (v w : TauCeti.W1p0 volume Omega 2) :
    |w1p0DetBilin₂Pt Omega φ w v| ≤ ‖ofTestW1p0 Omega φ‖ * ‖v‖ * ‖w‖ := by
  unfold w1p0DetBilin₂Pt
  have h := LinearMap.norm_extendOfNorm_apply_le (denseRange_ofTestW1p0 Omega)
    (‖ofTestW1p0 Omega φ‖ * ‖w‖) (w1p0DetBilin₂Pt_norm_bd Omega φ w) v
  rw [Real.norm_eq_abs] at h
  exact h.trans_eq (by ring)

private lemma w1p0DetBilin₂Pt_add_right (Omega : Opens E2) (φ : 𝓓(Omega, ℝ))
    (v w₁ w₂ : TauCeti.W1p0 volume Omega 2) :
    w1p0DetBilin₂Pt Omega φ (w₁ + w₂) v =
      w1p0DetBilin₂Pt Omega φ w₁ v + w1p0DetBilin₂Pt Omega φ w₂ v := by
  refine congrFun ((denseRange_ofTestW1p0 Omega).equalizer
    (w1p0DetBilin₂Pt Omega φ (w₁ + w₂)).continuous
    ((w1p0DetBilin₂Pt Omega φ w₁ + w1p0DetBilin₂Pt Omega φ w₂).continuous)
    (funext fun ψ ↦ ?_)) v
  dsimp only [Function.comp_def]
  exact (w1p0DetBilin₂Pt_ofTest Omega φ ψ (w₁ + w₂)).trans <|
    (map_add (w1p0DetBilin₁ Omega φ ψ) w₁ w₂).trans <|
      congrArg₂ (· + ·) (w1p0DetBilin₂Pt_ofTest Omega φ ψ w₁).symm
        (w1p0DetBilin₂Pt_ofTest Omega φ ψ w₂).symm

private lemma w1p0DetBilin₂Pt_smul_right (Omega : Opens E2) (c : ℝ) (φ : 𝓓(Omega, ℝ))
    (v w : TauCeti.W1p0 volume Omega 2) :
    w1p0DetBilin₂Pt Omega φ (c • w) v = c * w1p0DetBilin₂Pt Omega φ w v := by
  refine congrFun ((denseRange_ofTestW1p0 Omega).equalizer
    (w1p0DetBilin₂Pt Omega φ (c • w)).continuous
    ((c • w1p0DetBilin₂Pt Omega φ w).continuous)
    (funext fun ψ ↦ ?_)) v
  dsimp only [Function.comp_def]
  exact (w1p0DetBilin₂Pt_ofTest Omega φ ψ (c • w)).trans <|
    (map_smul (w1p0DetBilin₁ Omega φ ψ) c w).trans <|
      (smul_eq_mul c _).trans <|
        congrArg (c * ·) (w1p0DetBilin₂Pt_ofTest Omega φ ψ w).symm

private lemma detRaw₃Pt_add (Omega : Opens E2) (v w : TauCeti.W1p0 volume Omega 2)
    (φ₁ φ₂ : 𝓓(Omega, ℝ)) :
    w1p0DetBilin₂Pt Omega (φ₁ + φ₂) w v =
      w1p0DetBilin₂Pt Omega φ₁ w v + w1p0DetBilin₂Pt Omega φ₂ w v := by
  refine congrFun ((denseRange_ofTestW1p0 Omega).equalizer
    (w1p0DetBilin₂Pt Omega (φ₁ + φ₂) w).continuous
    (w1p0DetBilin₂Pt Omega φ₁ w + w1p0DetBilin₂Pt Omega φ₂ w).continuous
    (funext fun ψ ↦ ?_)) v
  dsimp only [Function.comp_def]
  refine (w1p0DetBilin₂Pt_ofTest Omega (φ₁ + φ₂) ψ w).trans ?_
  refine (?_ : w1p0DetBilin₁ Omega (φ₁ + φ₂) ψ w =
      w1p0DetBilin₁ Omega φ₁ ψ w + w1p0DetBilin₁ Omega φ₂ ψ w).trans ?_
  · refine congrFun ((denseRange_ofTestW1p0 Omega).equalizer
      (w1p0DetBilin₁ Omega (φ₁ + φ₂) ψ).continuous
      (w1p0DetBilin₁ Omega φ₁ ψ + w1p0DetBilin₁ Omega φ₂ ψ).continuous
      (funext fun η ↦ ?_)) w
    dsimp only [Function.comp_def]
    exact (w1p0DetBilin₁_ofTest Omega (φ₁ + φ₂) ψ η).trans <|
      (detRaw_add_left φ₁ φ₂ ψ η).trans <|
        congrArg₂ (· + ·) (w1p0DetBilin₁_ofTest Omega φ₁ ψ η).symm
          (w1p0DetBilin₁_ofTest Omega φ₂ ψ η).symm
  · exact congrArg₂ (· + ·) (w1p0DetBilin₂Pt_ofTest Omega φ₁ ψ w).symm
      (w1p0DetBilin₂Pt_ofTest Omega φ₂ ψ w).symm

private lemma detRaw₃Pt_smul (Omega : Opens E2) (v w : TauCeti.W1p0 volume Omega 2)
    (c : ℝ) (φ : 𝓓(Omega, ℝ)) :
    w1p0DetBilin₂Pt Omega (c • φ) w v = c • w1p0DetBilin₂Pt Omega φ w v := by
  refine congrFun ((denseRange_ofTestW1p0 Omega).equalizer
    (w1p0DetBilin₂Pt Omega (c • φ) w).continuous
    (c • w1p0DetBilin₂Pt Omega φ w).continuous
    (funext fun ψ ↦ ?_)) v
  dsimp only [Function.comp_def]
  refine (w1p0DetBilin₂Pt_ofTest Omega (c • φ) ψ w).trans ?_
  refine (?_ : w1p0DetBilin₁ Omega (c • φ) ψ w = c * w1p0DetBilin₁ Omega φ ψ w).trans ?_
  · refine congrFun ((denseRange_ofTestW1p0 Omega).equalizer
      (w1p0DetBilin₁ Omega (c • φ) ψ).continuous
      (c • w1p0DetBilin₁ Omega φ ψ).continuous
      (funext fun η ↦ ?_)) w
    dsimp only [Function.comp_def]
    exact (w1p0DetBilin₁_ofTest Omega (c • φ) ψ η).trans <|
      (detRaw_smul_left c φ ψ η).trans <|
        (smul_eq_mul c _).symm.trans <|
          congrArg (c • ·) (w1p0DetBilin₁_ofTest Omega φ ψ η).symm
  · exact (smul_eq_mul c _).symm.trans <|
      congrArg (c • ·) (w1p0DetBilin₂Pt_ofTest Omega φ ψ w).symm

private def detRaw₃Pt (Omega : Opens E2) (v w : TauCeti.W1p0 volume Omega 2) :
    𝓓(Omega, ℝ) →ₗ[ℝ] ℝ where
  toFun φ := w1p0DetBilin₂Pt Omega φ w v
  map_add' := detRaw₃Pt_add Omega v w
  map_smul' := detRaw₃Pt_smul Omega v w

@[irreducible]
private def w1p0DetBilinPt (Omega : Opens E2) (v w : TauCeti.W1p0 volume Omega 2) :
    TauCeti.W1p0 volume Omega 2 →L[ℝ] ℝ :=
  (detRaw₃Pt Omega v w).extendOfNorm (ofTestW1p0 Omega)

private lemma w1p0DetBilinPt_norm_bd (Omega : Opens E2)
    (v w : TauCeti.W1p0 volume Omega 2) (φ' : 𝓓(Omega, ℝ)) :
    ‖detRaw₃Pt Omega v w φ'‖ ≤ (‖v‖ * ‖w‖) * ‖ofTestW1p0 Omega φ'‖ := by
  rw [Real.norm_eq_abs]
  exact (w1p0DetBilin₂Pt_norm_le Omega φ' v w).trans_eq (by ring)

private lemma w1p0DetBilinPt_ofTest (Omega : Opens E2) (φ : 𝓓(Omega, ℝ))
    (v w : TauCeti.W1p0 volume Omega 2) :
    w1p0DetBilinPt Omega v w (ofTestW1p0 Omega φ) = w1p0DetBilin₂Pt Omega φ w v := by
  unfold w1p0DetBilinPt
  exact LinearMap.extendOfNorm_eq (denseRange_ofTestW1p0 Omega)
    ⟨‖v‖ * ‖w‖, w1p0DetBilinPt_norm_bd Omega v w⟩ φ

private lemma w1p0DetBilinPt_norm_le (Omega : Opens E2)
    (u v w : TauCeti.W1p0 volume Omega 2) :
    |w1p0DetBilinPt Omega v w u| ≤ ‖u‖ * ‖v‖ * ‖w‖ := by
  unfold w1p0DetBilinPt
  have h := LinearMap.norm_extendOfNorm_apply_le (denseRange_ofTestW1p0 Omega)
    (‖v‖ * ‖w‖) (w1p0DetBilinPt_norm_bd Omega v w) u
  rw [Real.norm_eq_abs] at h
  exact h.trans_eq (by ring)

private lemma w1p0DetBilinPt_add_mid (Omega : Opens E2)
    (u v₁ v₂ w : TauCeti.W1p0 volume Omega 2) :
    w1p0DetBilinPt Omega (v₁ + v₂) w u =
      w1p0DetBilinPt Omega v₁ w u + w1p0DetBilinPt Omega v₂ w u := by
  refine congrFun ((denseRange_ofTestW1p0 Omega).equalizer
    (w1p0DetBilinPt Omega (v₁ + v₂) w).continuous
    (w1p0DetBilinPt Omega v₁ w + w1p0DetBilinPt Omega v₂ w).continuous
    (funext fun φ ↦ ?_)) u
  dsimp only [Function.comp_def]
  exact (w1p0DetBilinPt_ofTest Omega φ (v₁ + v₂) w).trans <|
    (map_add (w1p0DetBilin₂Pt Omega φ w) v₁ v₂).trans <|
      congrArg₂ (· + ·) (w1p0DetBilinPt_ofTest Omega φ v₁ w).symm
        (w1p0DetBilinPt_ofTest Omega φ v₂ w).symm

private lemma w1p0DetBilinPt_smul_mid (Omega : Opens E2) (c : ℝ)
    (u v w : TauCeti.W1p0 volume Omega 2) :
    w1p0DetBilinPt Omega (c • v) w u = c * w1p0DetBilinPt Omega v w u := by
  refine congrFun ((denseRange_ofTestW1p0 Omega).equalizer
    (w1p0DetBilinPt Omega (c • v) w).continuous
    (c • w1p0DetBilinPt Omega v w).continuous
    (funext fun φ ↦ ?_)) u
  dsimp only [Function.comp_def]
  exact (w1p0DetBilinPt_ofTest Omega φ (c • v) w).trans <|
    (map_smul (w1p0DetBilin₂Pt Omega φ w) c v).trans <|
      (smul_eq_mul c _).trans <|
        congrArg (c * ·) (w1p0DetBilinPt_ofTest Omega φ v w).symm

private lemma w1p0DetBilinPt_add_right (Omega : Opens E2)
    (u v w₁ w₂ : TauCeti.W1p0 volume Omega 2) :
    w1p0DetBilinPt Omega v (w₁ + w₂) u =
      w1p0DetBilinPt Omega v w₁ u + w1p0DetBilinPt Omega v w₂ u := by
  refine congrFun ((denseRange_ofTestW1p0 Omega).equalizer
    (w1p0DetBilinPt Omega v (w₁ + w₂)).continuous
    (w1p0DetBilinPt Omega v w₁ + w1p0DetBilinPt Omega v w₂).continuous
    (funext fun φ ↦ ?_)) u
  dsimp only [Function.comp_def]
  exact (w1p0DetBilinPt_ofTest Omega φ v (w₁ + w₂)).trans <|
    (w1p0DetBilin₂Pt_add_right Omega φ v w₁ w₂).trans <|
      congrArg₂ (· + ·) (w1p0DetBilinPt_ofTest Omega φ v w₁).symm
        (w1p0DetBilinPt_ofTest Omega φ v w₂).symm

private lemma w1p0DetBilinPt_smul_right (Omega : Opens E2) (c : ℝ)
    (u v w : TauCeti.W1p0 volume Omega 2) :
    w1p0DetBilinPt Omega v (c • w) u = c * w1p0DetBilinPt Omega v w u := by
  refine congrFun ((denseRange_ofTestW1p0 Omega).equalizer
    (w1p0DetBilinPt Omega v (c • w)).continuous
    (c • w1p0DetBilinPt Omega v w).continuous
    (funext fun φ ↦ ?_)) u
  dsimp only [Function.comp_def]
  exact (w1p0DetBilinPt_ofTest Omega φ v (c • w)).trans <|
    (w1p0DetBilin₂Pt_smul_right Omega c φ v w).trans <|
      congrArg (c * ·) (w1p0DetBilinPt_ofTest Omega φ v w).symm

/-- Continuous trilinear Wente determinant form extending `(c, a, b) ↦ ∫_Ω c (a_x b_y - a_y b_x)`
from `C_c^∞(Ω; ℝ)` to `(W^{1,2}_0(Ω))³`. -/
def w1p0DetBilin (Omega : Opens (EuclideanSpace ℝ (Fin 2)))
    (u v w : TauCeti.W1p0 volume Omega 2) : ℝ :=
  w1p0DetBilinPt Omega v w u

private lemma w1p0DetBilin_def (Omega : Opens E2)
    (u v w : TauCeti.W1p0 volume Omega 2) :
    w1p0DetBilin Omega u v w = w1p0DetBilinPt Omega v w u := rfl

attribute [irreducible] w1p0DetBilin

theorem w1p0DetBilin_add_left (Omega : Opens (EuclideanSpace ℝ (Fin 2)))
    (u₁ u₂ v w : TauCeti.W1p0 volume Omega 2) :
    w1p0DetBilin Omega (u₁ + u₂) v w =
      w1p0DetBilin Omega u₁ v w + w1p0DetBilin Omega u₂ v w := by
  simp only [w1p0DetBilin_def]
  exact map_add (w1p0DetBilinPt Omega v w) u₁ u₂

theorem w1p0DetBilin_smul_left (Omega : Opens (EuclideanSpace ℝ (Fin 2))) (c : ℝ)
    (u v w : TauCeti.W1p0 volume Omega 2) :
    w1p0DetBilin Omega (c • u) v w = c * w1p0DetBilin Omega u v w := by
  simp only [w1p0DetBilin_def]
  exact map_smul (w1p0DetBilinPt Omega v w) c u

theorem w1p0DetBilin_add_mid (Omega : Opens (EuclideanSpace ℝ (Fin 2)))
    (u v₁ v₂ w : TauCeti.W1p0 volume Omega 2) :
    w1p0DetBilin Omega u (v₁ + v₂) w =
      w1p0DetBilin Omega u v₁ w + w1p0DetBilin Omega u v₂ w := by
  simp only [w1p0DetBilin_def]
  exact w1p0DetBilinPt_add_mid Omega u v₁ v₂ w

theorem w1p0DetBilin_smul_mid (Omega : Opens (EuclideanSpace ℝ (Fin 2))) (c : ℝ)
    (u v w : TauCeti.W1p0 volume Omega 2) :
    w1p0DetBilin Omega u (c • v) w = c * w1p0DetBilin Omega u v w := by
  simp only [w1p0DetBilin_def]
  exact w1p0DetBilinPt_smul_mid Omega c u v w

theorem w1p0DetBilin_add_right (Omega : Opens (EuclideanSpace ℝ (Fin 2)))
    (u v w₁ w₂ : TauCeti.W1p0 volume Omega 2) :
    w1p0DetBilin Omega u v (w₁ + w₂) =
      w1p0DetBilin Omega u v w₁ + w1p0DetBilin Omega u v w₂ := by
  simp only [w1p0DetBilin_def]
  exact w1p0DetBilinPt_add_right Omega u v w₁ w₂

theorem w1p0DetBilin_smul_right (Omega : Opens (EuclideanSpace ℝ (Fin 2))) (c : ℝ)
    (u v w : TauCeti.W1p0 volume Omega 2) :
    w1p0DetBilin Omega u v (c • w) = c * w1p0DetBilin Omega u v w := by
  simp only [w1p0DetBilin_def]
  exact w1p0DetBilinPt_smul_right Omega c u v w

theorem w1p0DetBilin_norm_le (Omega : Opens (EuclideanSpace ℝ (Fin 2)))
    (u v w : TauCeti.W1p0 volume Omega 2) :
    |w1p0DetBilin Omega u v w| ≤ ‖u‖ * ‖v‖ * ‖w‖ := by
  rw [w1p0DetBilin_def]
  exact w1p0DetBilinPt_norm_le Omega u v w

private lemma w1p0DetBilin_norm_le_w1p (Omega : Opens E2)
    (u v w : TauCeti.W1p0 volume Omega 2) :
    |w1p0DetBilin Omega u v w| ≤
      ‖(u : TauCeti.W1p volume Omega 2)‖ * ‖(v : TauCeti.W1p volume Omega 2)‖ *
        ‖(w : TauCeti.W1p volume Omega 2)‖ :=
  w1p0DetBilin_norm_le Omega u v w

private lemma w1p0DetBilin_continuous_left (Omega : Opens E2)
    (v w : TauCeti.W1p0 volume Omega 2) :
    Continuous (fun u : TauCeti.W1p0 volume Omega 2 ↦ w1p0DetBilin Omega u v w) :=
  (w1p0DetBilinPt Omega v w).continuous.congr fun u ↦ (w1p0DetBilin_def Omega u v w).symm

private lemma w1p0DetBilin_continuous_mid (Omega : Opens E2)
    (u w : TauCeti.W1p0 volume Omega 2) :
    Continuous (fun v : TauCeti.W1p0 volume Omega 2 ↦ w1p0DetBilin Omega u v w) :=
  (LinearMap.mkContinuous
    { toFun := fun v ↦ w1p0DetBilin Omega u v w
      map_add' := fun v₁ v₂ ↦ w1p0DetBilin_add_mid Omega u v₁ v₂ w
      map_smul' := fun c v ↦
        (w1p0DetBilin_smul_mid Omega c u v w).trans
          (by rw [RingHom.id_apply, smul_eq_mul]) }
    (‖u‖ * ‖w‖) fun v ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs]
      exact (w1p0DetBilin_norm_le Omega u v w).trans_eq (by ring)).continuous

private lemma w1p0DetBilin_continuous_right (Omega : Opens E2)
    (u v : TauCeti.W1p0 volume Omega 2) :
    Continuous (fun w : TauCeti.W1p0 volume Omega 2 ↦ w1p0DetBilin Omega u v w) :=
  (LinearMap.mkContinuous
    { toFun := fun w ↦ w1p0DetBilin Omega u v w
      map_add' := fun w₁ w₂ ↦ w1p0DetBilin_add_right Omega u v w₁ w₂
      map_smul' := fun c w ↦
        (w1p0DetBilin_smul_right Omega c u v w).trans
          (by rw [RingHom.id_apply, smul_eq_mul]) }
    (‖u‖ * ‖v‖) fun w ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs]
      exact w1p0DetBilin_norm_le Omega u v w).continuous

theorem w1p0DetBilin_ofTest (Omega : Opens (EuclideanSpace ℝ (Fin 2)))
    (φ ψ η : 𝓓(Omega, ℝ)) :
    w1p0DetBilin Omega (ofTestW1p0 Omega φ) (ofTestW1p0 Omega ψ) (ofTestW1p0 Omega η) =
      ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 2))),
        (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x *
          (fderiv ℝ (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) x (EuclideanSpace.single 0 1) *
            fderiv ℝ (η : EuclideanSpace ℝ (Fin 2) → ℝ) x (EuclideanSpace.single 1 1) -
          fderiv ℝ (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) x (EuclideanSpace.single 1 1) *
            fderiv ℝ (η : EuclideanSpace ℝ (Fin 2) → ℝ) x (EuclideanSpace.single 0 1)) := by
  rw [w1p0DetBilin_def, w1p0DetBilinPt_ofTest, w1p0DetBilin₂Pt_ofTest, w1p0DetBilin₁_ofTest,
    detRaw]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_).symm
  have hx_not : x ∉ tsupport (φ : E2 → ℝ) := fun h ↦ hx (φ.tsupport_subset h)
  simp [notMem_tsupport_iff_eventuallyEq.mp hx_not |>.eq_of_nhds]

/-- Cyclic symmetry `w1p0DetBilin Omega u v w = w1p0DetBilin Omega v w u`. -/
theorem w1p0DetBilin_cyclic (Omega : Opens (EuclideanSpace ℝ (Fin 2)))
    (u v w : TauCeti.W1p0 volume Omega 2) :
    w1p0DetBilin Omega u v w = w1p0DetBilin Omega v w u := by
  have h1 (φ ψ : 𝓓(Omega, ℝ)) (w' : TauCeti.W1p0 volume Omega 2) :
      w1p0DetBilin Omega (ofTestW1p0 Omega φ) (ofTestW1p0 Omega ψ) w' =
        w1p0DetBilin Omega (ofTestW1p0 Omega ψ) w' (ofTestW1p0 Omega φ) := by
    refine congrFun ((denseRange_ofTestW1p0 Omega).equalizer
      (w1p0DetBilin_continuous_right Omega _ _)
      (w1p0DetBilin_continuous_mid Omega _ _) (funext fun η ↦ ?_)) w'
    dsimp only [Function.comp_def]
    have hl : w1p0DetBilin Omega (ofTestW1p0 Omega φ) (ofTestW1p0 Omega ψ) (ofTestW1p0 Omega η) =
        detRaw φ ψ η := by
      rw [w1p0DetBilin_def, w1p0DetBilinPt_ofTest, w1p0DetBilin₂Pt_ofTest, w1p0DetBilin₁_ofTest]
    have hr : w1p0DetBilin Omega (ofTestW1p0 Omega ψ) (ofTestW1p0 Omega η) (ofTestW1p0 Omega φ) =
        detRaw ψ η φ := by
      rw [w1p0DetBilin_def, w1p0DetBilinPt_ofTest, w1p0DetBilin₂Pt_ofTest, w1p0DetBilin₁_ofTest]
    rw [hl, hr]
    exact integral_mul_jac2D_cyclic (φ.contDiff.of_le (by simp))
      (ψ.contDiff.of_le (by simp)) (η.contDiff.of_le (by simp))
      φ.hasCompactSupport ψ.hasCompactSupport
  have h2 (φ : 𝓓(Omega, ℝ)) (v' w' : TauCeti.W1p0 volume Omega 2) :
      w1p0DetBilin Omega (ofTestW1p0 Omega φ) v' w' =
        w1p0DetBilin Omega v' w' (ofTestW1p0 Omega φ) :=
    congrFun ((denseRange_ofTestW1p0 Omega).equalizer
      (w1p0DetBilin_continuous_mid Omega _ _)
      (w1p0DetBilin_continuous_left Omega _ _)
      (funext fun ψ ↦ by dsimp only [Function.comp_def]; exact h1 φ ψ w')) v'
  exact congrFun ((denseRange_ofTestW1p0 Omega).equalizer
    (w1p0DetBilin_continuous_left Omega _ _)
    (w1p0DetBilin_continuous_right Omega _ _)
    (funext fun φ ↦ by dsimp only [Function.comp_def]; exact h2 φ v w)) u

private lemma w1pPartialDerivL_ofTestW1p0_ae (Omega : Opens E2) (j : Fin 2) (φ : 𝓓(Omega, ℝ)) :
    (TauCeti.PDE.w1pPartialDerivL j (ofTestW1p0 Omega φ : TauCeti.W1p volume Omega 2) :
      E2 → ℝ) =ᵐ[volume.restrict Omega]
      fun x ↦ fderiv ℝ (φ : E2 → ℝ) x (EuclideanSpace.single j 1) := by
  filter_upwards [TauCeti.PDE.w1pPartialDerivL_apply_ae j
      (ofTestW1p0 Omega φ : TauCeti.W1p volume Omega 2),
    TauCeti.gradientTestFunctionLp_apply_ae 2 φ] with x hx1 hx2
  rw [hx1, coe_ofTestW1p0, TauCeti.W1p.gradient_ofTestFunctionₗ, hx2]
  rw [← toDual_apply_apply, toDual_gradient]

private lemma w1p0DetBilin_ofTest_right_eq_integral (Omega : Opens E2)
    (u : TauCeti.W1p0 volume Omega 2) (ψ η : 𝓓(Omega, ℝ)) :
    w1p0DetBilin Omega u (ofTestW1p0 Omega ψ) (ofTestW1p0 Omega η) =
      ∫ x in (Omega : Set E2),
        TauCeti.W1p.value (u : TauCeti.W1p volume Omega 2) x *
          jac2D (ψ : E2 → ℝ) (η : E2 → ℝ) x := by
  have hj_mem : MemLp (jac2D (ψ : E2 → ℝ) (η : E2 → ℝ)) 2 (volume.restrict Omega) := by
    refine (jac2D_continuous (ψ.contDiff.of_le (by simp))
      (η.contDiff.of_le (by simp))).memLp_of_hasCompactSupport ?_
    obtain ⟨R, _, hR⟩ := exists_closedBall_tsupport' ψ.hasCompactSupport
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E2) (R + 1))
      fun y hy ↦ ?_
    rw [mem_closedBall_zero_iff]; by_contra hgt; apply hy
    rw [jac2D_def, fderiv_eq_zero_outside hR (by linarith)]
    simp
  let jLp : Lp ℝ 2 (volume.restrict Omega) := hj_mem.toLp (jac2D (ψ : E2 → ℝ) (η : E2 → ℝ))
  let L₂ : TauCeti.W1p0 volume Omega 2 →L[ℝ] ℝ :=
    (innerSL ℝ jLp).comp (TauCeti.W1p0.valueL (mu := volume) (Omega := Omega) (p := 2))
  have hu_eq : w1p0DetBilin Omega u (ofTestW1p0 Omega ψ) (ofTestW1p0 Omega η) = L₂ u := by
    refine congrFun ((denseRange_ofTestW1p0 Omega).equalizer
      (w1p0DetBilin_continuous_left Omega _ _) L₂.continuous (funext fun φ ↦ ?_)) u
    dsimp only [Function.comp_def, L₂, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
    have hdet : w1p0DetBilin Omega (ofTestW1p0 Omega φ) (ofTestW1p0 Omega ψ) (ofTestW1p0 Omega η) =
        ∫ x in (Omega : Set E2), (φ : E2 → ℝ) x * jac2D (ψ : E2 → ℝ) (η : E2 → ℝ) x := by
      refine (w1p0DetBilin_ofTest Omega φ ψ η).trans (integral_congr_ae (ae_of_all _ fun x ↦ ?_))
      dsimp only; rw [jac2D_def, wBasisX_def, wBasisY_def]
    have hrhs : ⟪jLp, TauCeti.W1p0.valueL (mu := volume) (Omega := Omega) (p := 2)
        (ofTestW1p0 Omega φ)⟫_ℝ =
        ∫ x in (Omega : Set E2), (φ : E2 → ℝ) x * jac2D (ψ : E2 → ℝ) (η : E2 → ℝ) x := by
      have h1 : ⟪jLp, TauCeti.W1p0.valueL (mu := volume) (Omega := Omega) (p := 2)
          (ofTestW1p0 Omega φ)⟫_ℝ =
          ⟪TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume Omega 2 φ), jLp⟫_ℝ :=
        (real_inner_comm _ _).trans <|
          congrArg (fun f ↦ ⟪f, jLp⟫_ℝ) <|
            (TauCeti.W1p0.valueL_apply (ofTestW1p0 Omega φ)).trans
              (congrArg TauCeti.W1p.value (coe_ofTestW1p0 Omega φ))
      refine h1.trans ((L2.inner_def _ _).trans (integral_congr_ae ?_))
      filter_upwards [hj_mem.coeFn_toLp, TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume)
        (p := 2) φ] with x hx1 hx2
      rw [hx1, hx2, real_inner_comm, RCLike.inner_apply, conj_trivial, mul_comm]
    exact hdet.trans hrhs.symm
  refine hu_eq.trans ?_
  dsimp only [L₂, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
  refine (real_inner_comm _ _).trans ((L2.inner_def _ _).trans (integral_congr_ae ?_))
  filter_upwards [hj_mem.coeFn_toLp] with x hx
  rw [hx, RCLike.inner_apply, conj_trivial, mul_comm, TauCeti.W1p0.valueL_apply]

private lemma integrable_bounded_mul_lp2 {Omega : Opens E2} {a : E2 → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (ha_meas : AEStronglyMeasurable a (volume.restrict Omega))
    (ha_bd : ∀ᵐ x ∂volume.restrict Omega, |a x| ≤ M)
    (f g : Lp ℝ 2 (volume.restrict Omega)) :
    Integrable (fun x ↦ a x * (f x * g x)) (volume.restrict Omega) ∧
      |∫ x in (Omega : Set E2), a x * (f x * g x)| ≤ M * ‖f‖ * ‖g‖ := by
  have hfg : Integrable (fun x ↦ f x * g x) (volume.restrict Omega) :=
    (Lp.memLp f).integrable_mul (Lp.memLp g)
  have hint : Integrable (fun x ↦ a x * (f x * g x)) (volume.restrict Omega) := by
    refine (hfg.norm.const_mul M).mono'
      (ha_meas.mul ((Lp.aestronglyMeasurable f).mul (Lp.aestronglyMeasurable g))) ?_
    filter_upwards [ha_bd] with x hx
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
  refine ⟨hint, ?_⟩
  have hf_abs : MemLp (fun x ↦ ‖f x‖) 2 (volume.restrict Omega) := (Lp.memLp f).norm
  have hg_abs : MemLp (fun x ↦ ‖g x‖) 2 (volume.restrict Omega) := (Lp.memLp g).norm
  have hf_sq : ∫ x in (Omega : Set E2), ‖f x‖ ^ 2 = ‖f‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [real_inner_self_eq_norm_sq]
  have hg_sq : ∫ x in (Omega : Set E2), ‖g x‖ ^ 2 = ‖g‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [real_inner_self_eq_norm_sq]
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hf_abs hg_abs
  rw [hf_sq, hg_sq] at hcs
  have habs_int : ∫ x in (Omega : Set E2), ‖f x‖ * ‖g x‖ ≤ ‖f‖ * ‖g‖ := by
    have hnn2 : 0 ≤ ‖f‖ * ‖g‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have hsq : (∫ x in (Omega : Set E2), ‖f x‖ * ‖g x‖) ^ 2 ≤ (‖f‖ * ‖g‖) ^ 2 := by
      simpa [mul_pow] using hcs
    exact (abs_le_of_sq_le_sq' hsq hnn2).2
  calc |∫ x in (Omega : Set E2), a x * (f x * g x)|
      ≤ ∫ x in (Omega : Set E2), |a x * (f x * g x)| := by
        simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (fun x ↦ a x * (f x * g x))
    _ ≤ ∫ x in (Omega : Set E2), M * (‖f x‖ * ‖g x‖) := by
        refine integral_mono_ae hint.abs ((hf_abs.integrable_mul hg_abs).const_mul M) ?_
        filter_upwards [ha_bd] with x hx
        rw [abs_mul, abs_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right hx (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    _ = M * ∫ x in (Omega : Set E2), ‖f x‖ * ‖g x‖ := integral_const_mul _ _
    _ ≤ M * (‖f‖ * ‖g‖) := mul_le_mul_of_nonneg_left habs_int hM
    _ = M * ‖f‖ * ‖g‖ := by ring

private lemma w1p0DetBilin_integrable_of_bounded {Omega : Opens E2}
    {u : TauCeti.W1p0 volume Omega 2} (v w : TauCeti.W1p0 volume Omega 2)
    (hu_bd : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict Omega,
      |TauCeti.W1p.value (u : TauCeti.W1p volume Omega 2) x| ≤ M) :
    Integrable (fun x ↦ TauCeti.W1p.value (u : TauCeti.W1p volume Omega 2) x *
      (TauCeti.PDE.w1pPartialDerivL 0 (v : TauCeti.W1p volume Omega 2) x *
        TauCeti.PDE.w1pPartialDerivL 1 (w : TauCeti.W1p volume Omega 2) x -
      TauCeti.PDE.w1pPartialDerivL 1 (v : TauCeti.W1p volume Omega 2) x *
        TauCeti.PDE.w1pPartialDerivL 0 (w : TauCeti.W1p volume Omega 2) x))
      (volume.restrict Omega) := by
  obtain ⟨M, hM_ae⟩ := hu_bd
  have hM' : 0 ≤ max M 0 := le_max_right _ _
  have hM'_ae : ∀ᵐ x ∂volume.restrict Omega,
      |TauCeti.W1p.value (u : TauCeti.W1p volume Omega 2) x| ≤ max M 0 :=
    hM_ae.mono fun x hx ↦ hx.trans (le_max_left _ _)
  have hu_meas := Lp.aestronglyMeasurable
    (TauCeti.W1p.value (u : TauCeti.W1p volume Omega 2))
  have h1 := (integrable_bounded_mul_lp2 hM' hu_meas hM'_ae
    (TauCeti.PDE.w1pPartialDerivL 0 (v : TauCeti.W1p volume Omega 2))
    (TauCeti.PDE.w1pPartialDerivL 1 (w : TauCeti.W1p volume Omega 2))).1
  have h2 := (integrable_bounded_mul_lp2 hM' hu_meas hM'_ae
    (TauCeti.PDE.w1pPartialDerivL 1 (v : TauCeti.W1p volume Omega 2))
    (TauCeti.PDE.w1pPartialDerivL 0 (w : TauCeti.W1p volume Omega 2))).1
  exact (h1.sub h2).congr (ae_of_all _ fun x ↦ by simp only [Pi.sub_apply]; ring)

private lemma norm_w1pPartialDerivL_le {Omega : Opens E2} (j : Fin 2)
    (v : TauCeti.W1p0 volume Omega 2) :
    ‖TauCeti.PDE.w1pPartialDerivL j (v : TauCeti.W1p volume Omega 2)‖ ≤ ‖v‖ :=
  (TauCeti.PDE.norm_w1pPartialDerivL_le j (v : TauCeti.W1p volume Omega 2)).trans
    (norm_gradient_le_norm_w1p0 v)

private def detInt (Omega : Opens E2)
    (u v w : TauCeti.W1p0 volume Omega 2) : ℝ :=
  ∫ x in (Omega : Set E2),
    TauCeti.W1p.value (u : TauCeti.W1p volume Omega 2) x *
      (TauCeti.PDE.w1pPartialDerivL 0 (v : TauCeti.W1p volume Omega 2) x *
        TauCeti.PDE.w1pPartialDerivL 1 (w : TauCeti.W1p volume Omega 2) x -
      TauCeti.PDE.w1pPartialDerivL 1 (v : TauCeti.W1p volume Omega 2) x *
        TauCeti.PDE.w1pPartialDerivL 0 (w : TauCeti.W1p volume Omega 2) x)

private lemma detInt_def (Omega : Opens E2)
    (u v w : TauCeti.W1p0 volume Omega 2) :
    detInt Omega u v w =
      ∫ x in (Omega : Set E2),
        TauCeti.W1p.value (u : TauCeti.W1p volume Omega 2) x *
          (TauCeti.PDE.w1pPartialDerivL 0 (v : TauCeti.W1p volume Omega 2) x *
            TauCeti.PDE.w1pPartialDerivL 1 (w : TauCeti.W1p volume Omega 2) x -
          TauCeti.PDE.w1pPartialDerivL 1 (v : TauCeti.W1p volume Omega 2) x *
            TauCeti.PDE.w1pPartialDerivL 0 (w : TauCeti.W1p volume Omega 2) x) := rfl

attribute [irreducible] detInt

private lemma w1pPartialDerivL_add_ae {Omega : Opens E2} (j : Fin 2)
    (a b : TauCeti.W1p0 volume Omega 2) :
    (TauCeti.PDE.w1pPartialDerivL j ((a + b : TauCeti.W1p0 volume Omega 2) :
      TauCeti.W1p volume Omega 2) : E2 → ℝ) =ᵐ[volume.restrict Omega]
      fun x ↦ TauCeti.PDE.w1pPartialDerivL j (a : TauCeti.W1p volume Omega 2) x +
        TauCeti.PDE.w1pPartialDerivL j (b : TauCeti.W1p volume Omega 2) x := by
  have h : TauCeti.PDE.w1pPartialDerivL j ((a + b : TauCeti.W1p0 volume Omega 2) :
      TauCeti.W1p volume Omega 2) =
      TauCeti.PDE.w1pPartialDerivL j (a : TauCeti.W1p volume Omega 2) +
      TauCeti.PDE.w1pPartialDerivL j (b : TauCeti.W1p volume Omega 2) :=
    map_add (TauCeti.PDE.w1pPartialDerivL j)
      (a : TauCeti.W1p volume Omega 2) (b : TauCeti.W1p volume Omega 2)
  exact (Filter.EventuallyEq.of_eq (congrArg (⇑) h)).trans (Lp.coeFn_add _ _)

private lemma w1pPartialDerivL_smul_ae {Omega : Opens E2} (j : Fin 2) (c : ℝ)
    (a : TauCeti.W1p0 volume Omega 2) :
    (TauCeti.PDE.w1pPartialDerivL j ((c • a : TauCeti.W1p0 volume Omega 2) :
      TauCeti.W1p volume Omega 2) : E2 → ℝ) =ᵐ[volume.restrict Omega]
      fun x ↦ c * TauCeti.PDE.w1pPartialDerivL j (a : TauCeti.W1p volume Omega 2) x := by
  have h : TauCeti.PDE.w1pPartialDerivL j ((c • a : TauCeti.W1p0 volume Omega 2) :
      TauCeti.W1p volume Omega 2) =
      c • TauCeti.PDE.w1pPartialDerivL j (a : TauCeti.W1p volume Omega 2) :=
    map_smul (TauCeti.PDE.w1pPartialDerivL j) c (a : TauCeti.W1p volume Omega 2)
  filter_upwards [(Filter.EventuallyEq.of_eq (congrArg (⇑) h)).trans (Lp.coeFn_smul c _)]
    with x hx
  simpa [smul_eq_mul] using hx

private lemma detInt_norm_le {Omega : Opens E2} {u : TauCeti.W1p0 volume Omega 2}
    {M' : ℝ} (hM' : 0 ≤ M')
    (hM'_ae : ∀ᵐ x ∂volume.restrict Omega,
      |TauCeti.W1p.value (u : TauCeti.W1p volume Omega 2) x| ≤ M')
    (a b : TauCeti.W1p0 volume Omega 2) :
    |detInt Omega u a b| ≤ 2 * M' * ‖a‖ * ‖b‖ := by
  have hu_meas := Lp.aestronglyMeasurable
    (TauCeti.W1p.value (u : TauCeti.W1p volume Omega 2))
  have h1 := integrable_bounded_mul_lp2 hM' hu_meas hM'_ae
    (TauCeti.PDE.w1pPartialDerivL 0 (a : TauCeti.W1p volume Omega 2))
    (TauCeti.PDE.w1pPartialDerivL 1 (b : TauCeti.W1p volume Omega 2))
  have h2 := integrable_bounded_mul_lp2 hM' hu_meas hM'_ae
    (TauCeti.PDE.w1pPartialDerivL 1 (a : TauCeti.W1p volume Omega 2))
    (TauCeti.PDE.w1pPartialDerivL 0 (b : TauCeti.W1p volume Omega 2))
  have heq : detInt Omega u a b =
      (∫ x in (Omega : Set E2), TauCeti.W1p.value (u : TauCeti.W1p volume Omega 2) x *
        (TauCeti.PDE.w1pPartialDerivL 0 (a : TauCeti.W1p volume Omega 2) x *
          TauCeti.PDE.w1pPartialDerivL 1 (b : TauCeti.W1p volume Omega 2) x)) -
      ∫ x in (Omega : Set E2), TauCeti.W1p.value (u : TauCeti.W1p volume Omega 2) x *
        (TauCeti.PDE.w1pPartialDerivL 1 (a : TauCeti.W1p volume Omega 2) x *
          TauCeti.PDE.w1pPartialDerivL 0 (b : TauCeti.W1p volume Omega 2) x) := by
    refine (detInt_def Omega u a b).trans ((integral_congr_ae (ae_of_all _ fun x ↦ by ring)).trans
      (integral_sub h1.1 h2.1))
  refine (congrArg abs heq).trans_le ?_
  calc |(∫ x in (Omega : Set E2), TauCeti.W1p.value (u : TauCeti.W1p volume Omega 2) x *
            (TauCeti.PDE.w1pPartialDerivL 0 (a : TauCeti.W1p volume Omega 2) x *
              TauCeti.PDE.w1pPartialDerivL 1 (b : TauCeti.W1p volume Omega 2) x)) -
          ∫ x in (Omega : Set E2), TauCeti.W1p.value (u : TauCeti.W1p volume Omega 2) x *
            (TauCeti.PDE.w1pPartialDerivL 1 (a : TauCeti.W1p volume Omega 2) x *
              TauCeti.PDE.w1pPartialDerivL 0 (b : TauCeti.W1p volume Omega 2) x)|
      ≤ |∫ x in (Omega : Set E2), TauCeti.W1p.value (u : TauCeti.W1p volume Omega 2) x *
            (TauCeti.PDE.w1pPartialDerivL 0 (a : TauCeti.W1p volume Omega 2) x *
              TauCeti.PDE.w1pPartialDerivL 1 (b : TauCeti.W1p volume Omega 2) x)| +
          |∫ x in (Omega : Set E2), TauCeti.W1p.value (u : TauCeti.W1p volume Omega 2) x *
            (TauCeti.PDE.w1pPartialDerivL 1 (a : TauCeti.W1p volume Omega 2) x *
              TauCeti.PDE.w1pPartialDerivL 0 (b : TauCeti.W1p volume Omega 2) x)| :=
        abs_sub _ _
    _ ≤ M' * ‖TauCeti.PDE.w1pPartialDerivL 0 (a : TauCeti.W1p volume Omega 2)‖ *
          ‖TauCeti.PDE.w1pPartialDerivL 1 (b : TauCeti.W1p volume Omega 2)‖ +
        M' * ‖TauCeti.PDE.w1pPartialDerivL 1 (a : TauCeti.W1p volume Omega 2)‖ *
          ‖TauCeti.PDE.w1pPartialDerivL 0 (b : TauCeti.W1p volume Omega 2)‖ :=
      add_le_add h1.2 h2.2
    _ ≤ M' * ‖a‖ * ‖b‖ + M' * ‖a‖ * ‖b‖ := by
        gcongr <;> exact norm_w1pPartialDerivL_le _ _
    _ = 2 * M' * ‖a‖ * ‖b‖ := by ring

private lemma det_add_right_pt (u a0 a1 x0 x1 y0 y1 z0 z1 : ℝ)
    (h0 : x0 = y0 + z0) (h1 : x1 = y1 + z1) :
    u * (a0 * x1 - a1 * x0) = u * (a0 * y1 - a1 * y0) + u * (a0 * z1 - a1 * z0) := by
  rw [h0, h1]; ring

private lemma det_smul_right_pt (u c a0 a1 x0 x1 y0 y1 : ℝ)
    (h0 : x0 = c * y0) (h1 : x1 = c * y1) :
    u * (a0 * x1 - a1 * x0) = c * (u * (a0 * y1 - a1 * y0)) := by
  rw [h0, h1]; ring

private lemma det_add_left_pt (u x0 x1 y0 y1 z0 z1 b0 b1 : ℝ)
    (h0 : x0 = y0 + z0) (h1 : x1 = y1 + z1) :
    u * (x0 * b1 - x1 * b0) = u * (y0 * b1 - y1 * b0) + u * (z0 * b1 - z1 * b0) := by
  rw [h0, h1]; ring

private lemma det_smul_left_pt (u c x0 x1 y0 y1 b0 b1 : ℝ)
    (h0 : x0 = c * y0) (h1 : x1 = c * y1) :
    u * (x0 * b1 - x1 * b0) = c * (u * (y0 * b1 - y1 * b0)) := by
  rw [h0, h1]; ring

private lemma det_jac_pt (u fx0 fy0 gx0 gy0 px0 py0 qx0 qy0 : ℝ)
    (h1 : px0 = fx0) (h2 : py0 = fy0) (h3 : qx0 = gx0) (h4 : qy0 = gy0) :
    u * (fx0 * gy0 - fy0 * gx0) = u * (px0 * qy0 - py0 * qx0) := by
  rw [h1, h2, h3, h4]

private lemma detInt_add_right {Omega : Opens E2} {u : TauCeti.W1p0 volume Omega 2}
    {M' : ℝ} (hM'_ae : ∀ᵐ x ∂volume.restrict Omega,
      |TauCeti.W1p.value (u : TauCeti.W1p volume Omega 2) x| ≤ M')
    (a b₁ b₂ : TauCeti.W1p0 volume Omega 2) :
    detInt Omega u a (b₁ + b₂) = detInt Omega u a b₁ + detInt Omega u a b₂ := by
  have hi1 := w1p0DetBilin_integrable_of_bounded a b₁ ⟨M', hM'_ae⟩
  have hi2 := w1p0DetBilin_integrable_of_bounded a b₂ ⟨M', hM'_ae⟩
  refine (detInt_def Omega u a (b₁ + b₂)).trans ?_
  refine (integral_congr_ae ?_).trans ((integral_add hi1 hi2).trans ?_)
  · filter_upwards [w1pPartialDerivL_add_ae 0 b₁ b₂, w1pPartialDerivL_add_ae 1 b₁ b₂]
      with x h0 h1
    exact det_add_right_pt _ _ _ _ _ _ _ _ _ h0 h1
  · exact congrArg₂ (· + ·) (detInt_def Omega u a b₁).symm (detInt_def Omega u a b₂).symm

private lemma detInt_smul_right {Omega : Opens E2} {u : TauCeti.W1p0 volume Omega 2}
    (c : ℝ) (a b : TauCeti.W1p0 volume Omega 2) :
    detInt Omega u a (c • b) = c * detInt Omega u a b := by
  refine (detInt_def Omega u a (c • b)).trans ?_
  refine (integral_congr_ae ?_).trans
    ((integral_const_mul c _).trans (congrArg (c * ·) (detInt_def Omega u a b).symm))
  filter_upwards [w1pPartialDerivL_smul_ae 0 c b, w1pPartialDerivL_smul_ae 1 c b] with x h0 h1
  exact det_smul_right_pt _ _ _ _ _ _ _ _ h0 h1

private lemma detInt_add_left {Omega : Opens E2} {u : TauCeti.W1p0 volume Omega 2}
    {M' : ℝ} (hM'_ae : ∀ᵐ x ∂volume.restrict Omega,
      |TauCeti.W1p.value (u : TauCeti.W1p volume Omega 2) x| ≤ M')
    (a₁ a₂ b : TauCeti.W1p0 volume Omega 2) :
    detInt Omega u (a₁ + a₂) b = detInt Omega u a₁ b + detInt Omega u a₂ b := by
  have hi1 := w1p0DetBilin_integrable_of_bounded a₁ b ⟨M', hM'_ae⟩
  have hi2 := w1p0DetBilin_integrable_of_bounded a₂ b ⟨M', hM'_ae⟩
  refine (detInt_def Omega u (a₁ + a₂) b).trans ?_
  refine (integral_congr_ae ?_).trans ((integral_add hi1 hi2).trans ?_)
  · filter_upwards [w1pPartialDerivL_add_ae 0 a₁ a₂, w1pPartialDerivL_add_ae 1 a₁ a₂]
      with x h0 h1
    exact det_add_left_pt _ _ _ _ _ _ _ _ _ h0 h1
  · exact congrArg₂ (· + ·) (detInt_def Omega u a₁ b).symm (detInt_def Omega u a₂ b).symm

private lemma detInt_smul_left {Omega : Opens E2} {u : TauCeti.W1p0 volume Omega 2}
    (c : ℝ) (a b : TauCeti.W1p0 volume Omega 2) :
    detInt Omega u (c • a) b = c * detInt Omega u a b := by
  refine (detInt_def Omega u (c • a) b).trans ?_
  refine (integral_congr_ae ?_).trans
    ((integral_const_mul c _).trans (congrArg (c * ·) (detInt_def Omega u a b).symm))
  filter_upwards [w1pPartialDerivL_smul_ae 0 c a, w1pPartialDerivL_smul_ae 1 c a] with x h0 h1
  exact det_smul_left_pt _ _ _ _ _ _ _ _ h0 h1

private lemma detInt_continuous_right {Omega : Opens E2} {u : TauCeti.W1p0 volume Omega 2}
    {M' : ℝ} (hM' : 0 ≤ M')
    (hM'_ae : ∀ᵐ x ∂volume.restrict Omega,
      |TauCeti.W1p.value (u : TauCeti.W1p volume Omega 2) x| ≤ M')
    (a : TauCeti.W1p0 volume Omega 2) :
    Continuous (fun b : TauCeti.W1p0 volume Omega 2 ↦ detInt Omega u a b) :=
  (LinearMap.mkContinuous
    { toFun := fun b ↦ detInt Omega u a b
      map_add' := fun b₁ b₂ ↦ detInt_add_right hM'_ae a b₁ b₂
      map_smul' := fun c b ↦
        (detInt_smul_right c a b).trans (by rw [RingHom.id_apply, smul_eq_mul]) }
    (2 * M' * ‖a‖) fun b ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs]
      exact detInt_norm_le hM' hM'_ae a b).continuous

private lemma detInt_continuous_mid {Omega : Opens E2} {u : TauCeti.W1p0 volume Omega 2}
    {M' : ℝ} (hM' : 0 ≤ M')
    (hM'_ae : ∀ᵐ x ∂volume.restrict Omega,
      |TauCeti.W1p.value (u : TauCeti.W1p volume Omega 2) x| ≤ M')
    (b : TauCeti.W1p0 volume Omega 2) :
    Continuous (fun a : TauCeti.W1p0 volume Omega 2 ↦ detInt Omega u a b) :=
  (LinearMap.mkContinuous
    { toFun := fun a ↦ detInt Omega u a b
      map_add' := fun a₁ a₂ ↦ detInt_add_left hM'_ae a₁ a₂ b
      map_smul' := fun c a ↦
        (detInt_smul_left c a b).trans (by rw [RingHom.id_apply, smul_eq_mul]) }
    (2 * M' * ‖b‖) fun a ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs]
      exact (detInt_norm_le hM' hM'_ae a b).trans_eq (by ring)).continuous

/-- When `u ∈ W^{1,2}_0(Ω)` is essentially bounded on `Ω`, `w1p0DetBilin Omega u v w` equals the
Lebesgue integral `∫_Ω u (∂_x v ∂_y w - ∂_y v ∂_x w)` for every `v, w ∈ W^{1,2}_0(Ω)`. -/
theorem w1p0DetBilin_eq_integral_of_bounded {Omega : Opens (EuclideanSpace ℝ (Fin 2))}
    {u v w : TauCeti.W1p0 volume Omega 2}
    (hu_bd : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict Omega,
      |TauCeti.W1p.value (u : TauCeti.W1p volume Omega 2) x| ≤ M) :
    w1p0DetBilin Omega u v w =
      ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 2))),
        TauCeti.W1p.value (u : TauCeti.W1p volume Omega 2) x *
          (TauCeti.PDE.w1pPartialDerivL 0 (v : TauCeti.W1p volume Omega 2) x *
            TauCeti.PDE.w1pPartialDerivL 1 (w : TauCeti.W1p volume Omega 2) x -
          TauCeti.PDE.w1pPartialDerivL 1 (v : TauCeti.W1p volume Omega 2) x *
            TauCeti.PDE.w1pPartialDerivL 0 (w : TauCeti.W1p volume Omega 2) x) := by
  obtain ⟨M, hM_ae⟩ := hu_bd
  let M' : ℝ := max M 0
  have hM' : 0 ≤ M' := le_max_right _ _
  have hM'_ae : ∀ᵐ x ∂volume.restrict Omega,
      |TauCeti.W1p.value (u : TauCeti.W1p volume Omega 2) x| ≤ M' :=
    hM_ae.mono fun x hx ↦ hx.trans (le_max_left _ _)
  have hψ (ψ : 𝓓(Omega, ℝ)) (b : TauCeti.W1p0 volume Omega 2) :
      w1p0DetBilin Omega u (ofTestW1p0 Omega ψ) b = detInt Omega u (ofTestW1p0 Omega ψ) b := by
    refine congrFun ((denseRange_ofTestW1p0 Omega).equalizer
      (w1p0DetBilin_continuous_right Omega u _)
      (detInt_continuous_right hM' hM'_ae _) (funext fun η ↦ ?_)) b
    dsimp only [Function.comp_def]
    refine (w1p0DetBilin_ofTest_right_eq_integral Omega u ψ η).trans ?_
    refine (integral_congr_ae ?_).trans (detInt_def Omega u _ _).symm
    filter_upwards [w1pPartialDerivL_ofTestW1p0_ae Omega 0 ψ,
      w1pPartialDerivL_ofTestW1p0_ae Omega 1 ψ,
      w1pPartialDerivL_ofTestW1p0_ae Omega 0 η,
      w1pPartialDerivL_ofTestW1p0_ae Omega 1 η] with x hx1 hx2 hx3 hx4
    exact (congrArg (TauCeti.W1p.value (u : TauCeti.W1p volume Omega 2) x * ·)
      (jac2D_def (ψ : E2 → ℝ) (η : E2 → ℝ) x)).trans
      (det_jac_pt _ _ _ _ _ _ _ _ _ hx1 hx2 hx3 hx4)
  have heq := congrFun ((denseRange_ofTestW1p0 Omega).equalizer
    (w1p0DetBilin_continuous_mid Omega u w)
    (detInt_continuous_mid hM' hM'_ae w)
    (funext fun ψ ↦ by dsimp only [Function.comp_def]; exact hψ ψ w)) v
  exact heq.trans (detInt_def Omega u v w)

private lemma ofTestW1p0_extendByZeroL {Omega₁ Omega₂ : Opens E2}
    (hsub : Omega₁ ≤ Omega₂) (φ : 𝓓(Omega₁, ℝ)) :
    TauCeti.W1p0.extendByZeroL hsub (ofTestW1p0 Omega₁ φ) =
      ofTestW1p0 Omega₂ (TestFunction.monoCLM ℝ φ) := by
  refine Subtype.ext (Subtype.ext ?_)
  rw [TauCeti.W1p0.coe_extendByZeroL]
  exact TauCeti.Sobolev1JetLp.extendByZeroₗᵢ_ofTestFunctionₗ hsub φ

/-- Extension by zero from `Ω₁` to `Ω₂` (`Ω₁ ≤ Ω₂`) preserves `w1p0DetBilin`. -/
theorem w1p0DetBilin_extendByZeroL {Omega₁ Omega₂ : Opens (EuclideanSpace ℝ (Fin 2))}
    (hsub : Omega₁ ≤ Omega₂) (u v w : TauCeti.W1p0 volume Omega₁ 2) :
    w1p0DetBilin Omega₂ (TauCeti.W1p0.extendByZeroL hsub u)
      (TauCeti.W1p0.extendByZeroL hsub v) (TauCeti.W1p0.extendByZeroL hsub w) =
      w1p0DetBilin Omega₁ u v w := by
  have extCont := (TauCeti.W1p0.extendByZeroL (mu := volume) (p := 2) hsub).continuous
  have h1 (φ ψ : 𝓓(Omega₁, ℝ)) (w' : TauCeti.W1p0 volume Omega₁ 2) :
      w1p0DetBilin Omega₂ (ofTestW1p0 Omega₂ (TestFunction.monoCLM ℝ φ))
        (ofTestW1p0 Omega₂ (TestFunction.monoCLM ℝ ψ))
        (TauCeti.W1p0.extendByZeroL hsub w') =
        w1p0DetBilin Omega₁ (ofTestW1p0 Omega₁ φ) (ofTestW1p0 Omega₁ ψ) w' := by
    refine congrFun ((denseRange_ofTestW1p0 Omega₁).equalizer
      ((w1p0DetBilin_continuous_right Omega₂ _ _).comp extCont)
      (w1p0DetBilin_continuous_right Omega₁ _ _) (funext fun η ↦ ?_)) w'
    dsimp only [Function.comp_def]
    refine (congrArg (w1p0DetBilin Omega₂ (ofTestW1p0 Omega₂ (TestFunction.monoCLM ℝ φ))
      (ofTestW1p0 Omega₂ (TestFunction.monoCLM ℝ ψ))) (ofTestW1p0_extendByZeroL hsub η)).trans ?_
    have hl : w1p0DetBilin Omega₂ (ofTestW1p0 Omega₂ (TestFunction.monoCLM ℝ φ))
        (ofTestW1p0 Omega₂ (TestFunction.monoCLM ℝ ψ))
        (ofTestW1p0 Omega₂ (TestFunction.monoCLM ℝ η)) =
        detRaw (TestFunction.monoCLM ℝ φ : 𝓓(Omega₂, ℝ))
          (TestFunction.monoCLM ℝ ψ : 𝓓(Omega₂, ℝ))
          (TestFunction.monoCLM ℝ η : 𝓓(Omega₂, ℝ)) :=
      (w1p0DetBilin_def Omega₂ _ _ _).trans <|
        (w1p0DetBilinPt_ofTest Omega₂ _ _ _).trans <|
          (w1p0DetBilin₂Pt_ofTest Omega₂ _ _ _).trans (w1p0DetBilin₁_ofTest Omega₂ _ _ _)
    have hr : w1p0DetBilin Omega₁ (ofTestW1p0 Omega₁ φ) (ofTestW1p0 Omega₁ ψ)
        (ofTestW1p0 Omega₁ η) = detRaw φ ψ η :=
      (w1p0DetBilin_def Omega₁ _ _ _).trans <|
        (w1p0DetBilinPt_ofTest Omega₁ _ _ _).trans <|
          (w1p0DetBilin₂Pt_ofTest Omega₁ _ _ _).trans (w1p0DetBilin₁_ofTest Omega₁ _ _ _)
    refine hl.trans (Eq.trans ?_ hr.symm)
    simp only [detRaw, jac2D_def, TestFunction.monoCLM_apply, le_refl, hsub, and_self, ↓reduceIte]
  have h2 (φ : 𝓓(Omega₁, ℝ)) (v' w' : TauCeti.W1p0 volume Omega₁ 2) :
      w1p0DetBilin Omega₂ (ofTestW1p0 Omega₂ (TestFunction.monoCLM ℝ φ))
        (TauCeti.W1p0.extendByZeroL hsub v') (TauCeti.W1p0.extendByZeroL hsub w') =
        w1p0DetBilin Omega₁ (ofTestW1p0 Omega₁ φ) v' w' :=
    congrFun ((denseRange_ofTestW1p0 Omega₁).equalizer
      ((w1p0DetBilin_continuous_mid Omega₂ _ _).comp extCont)
      (w1p0DetBilin_continuous_mid Omega₁ _ _)
      (funext fun ψ ↦ by
        dsimp only [Function.comp_def]
        exact (congrArg (fun x ↦ w1p0DetBilin Omega₂
          (ofTestW1p0 Omega₂ (TestFunction.monoCLM ℝ φ)) x
          (TauCeti.W1p0.extendByZeroL hsub w')) (ofTestW1p0_extendByZeroL hsub ψ)).trans
          (h1 φ ψ w'))) v'
  exact congrFun ((denseRange_ofTestW1p0 Omega₁).equalizer
    ((w1p0DetBilin_continuous_left Omega₂ _ _).comp extCont)
    (w1p0DetBilin_continuous_left Omega₁ _ _)
    (funext fun φ ↦ by
      dsimp only [Function.comp_def]
      exact (congrArg (fun x ↦ w1p0DetBilin Omega₂ x
        (TauCeti.W1p0.extendByZeroL hsub v) (TauCeti.W1p0.extendByZeroL hsub w))
        (ofTestW1p0_extendByZeroL hsub φ)).trans (h2 φ v w))) u

section Triple

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

private lemma norm_w1p0_coe (Omega : Opens E2) (x : TauCeti.W1p0 volume Omega 2) :
    ‖(x : TauCeti.W1p volume Omega 2)‖ = ‖x‖ := rfl

/-- Continuous cyclic-symmetric trilinear Wente triple-volume form on `H¹₀(Ω; ℝ³)`, extending
`(u, v, w) ↦ (1 / 2) ∫_Ω (⟪u, v_x ∧ w_y⟫ - ⟪u, v_y ∧ w_x⟫)` from `(C_c^∞(Ω; ℝ³))³` to
`(H¹₀(Ω; ℝ³))³`. Whenever `v = w` (or on bounded smooth fields), it coincides with
`∫_Ω ⟪u, v_x ∧ v_y⟫`. -/
def wenteTripleBilin (Omega : Opens (EuclideanSpace ℝ (Fin 2)))
    (u v w : PiLp 2 (fun _ : Fin 3 ↦ TauCeti.W1p0 volume Omega 2)) : ℝ :=
  (1 / 2 : ℝ) *
    ((w1p0DetBilin Omega (u 0) (v 1) (w 2) +
      w1p0DetBilin Omega (u 1) (v 2) (w 0) +
      w1p0DetBilin Omega (u 2) (v 0) (w 1)) -
    (w1p0DetBilin Omega (u 0) (v 2) (w 1) +
      w1p0DetBilin Omega (u 1) (v 0) (w 2) +
      w1p0DetBilin Omega (u 2) (v 1) (w 0)))

/-- Unfolding equality for `wenteTripleBilin`. -/
theorem wenteTripleBilin_def (Omega : Opens (EuclideanSpace ℝ (Fin 2)))
    (u v w : PiLp 2 (fun _ : Fin 3 ↦ TauCeti.W1p0 volume Omega 2)) :
    wenteTripleBilin Omega u v w =
      (1 / 2 : ℝ) *
        ((w1p0DetBilin Omega (u 0) (v 1) (w 2) +
          w1p0DetBilin Omega (u 1) (v 2) (w 0) +
          w1p0DetBilin Omega (u 2) (v 0) (w 1)) -
        (w1p0DetBilin Omega (u 0) (v 2) (w 1) +
          w1p0DetBilin Omega (u 1) (v 0) (w 2) +
          w1p0DetBilin Omega (u 2) (v 1) (w 0))) := by rfl

attribute [irreducible] wenteTripleBilin

theorem wenteTripleBilin_add_left (Omega : Opens (EuclideanSpace ℝ (Fin 2)))
    (u₁ u₂ v w : PiLp 2 (fun _ : Fin 3 ↦ TauCeti.W1p0 volume Omega 2)) :
    wenteTripleBilin Omega (u₁ + u₂) v w =
      wenteTripleBilin Omega u₁ v w + wenteTripleBilin Omega u₂ v w := by
  simp only [wenteTripleBilin_def, PiLp.add_apply, w1p0DetBilin_add_left]
  ring

theorem wenteTripleBilin_add_mid (Omega : Opens (EuclideanSpace ℝ (Fin 2)))
    (u v₁ v₂ w : PiLp 2 (fun _ : Fin 3 ↦ TauCeti.W1p0 volume Omega 2)) :
    wenteTripleBilin Omega u (v₁ + v₂) w =
      wenteTripleBilin Omega u v₁ w + wenteTripleBilin Omega u v₂ w := by
  simp only [wenteTripleBilin_def, PiLp.add_apply, w1p0DetBilin_add_mid]
  ring

theorem wenteTripleBilin_add_right (Omega : Opens (EuclideanSpace ℝ (Fin 2)))
    (u v w₁ w₂ : PiLp 2 (fun _ : Fin 3 ↦ TauCeti.W1p0 volume Omega 2)) :
    wenteTripleBilin Omega u v (w₁ + w₂) =
      wenteTripleBilin Omega u v w₁ + wenteTripleBilin Omega u v w₂ := by
  simp only [wenteTripleBilin_def, PiLp.add_apply, w1p0DetBilin_add_right]
  ring

theorem wenteTripleBilin_smul_left (Omega : Opens (EuclideanSpace ℝ (Fin 2))) (c : ℝ)
    (u v w : PiLp 2 (fun _ : Fin 3 ↦ TauCeti.W1p0 volume Omega 2)) :
    wenteTripleBilin Omega (c • u) v w = c * wenteTripleBilin Omega u v w := by
  simp only [wenteTripleBilin_def, PiLp.smul_apply, w1p0DetBilin_smul_left]
  ring

theorem wenteTripleBilin_smul_mid (Omega : Opens (EuclideanSpace ℝ (Fin 2))) (c : ℝ)
    (u v w : PiLp 2 (fun _ : Fin 3 ↦ TauCeti.W1p0 volume Omega 2)) :
    wenteTripleBilin Omega u (c • v) w = c * wenteTripleBilin Omega u v w := by
  simp only [wenteTripleBilin_def, PiLp.smul_apply, w1p0DetBilin_smul_mid]
  ring

theorem wenteTripleBilin_smul_right (Omega : Opens (EuclideanSpace ℝ (Fin 2))) (c : ℝ)
    (u v w : PiLp 2 (fun _ : Fin 3 ↦ TauCeti.W1p0 volume Omega 2)) :
    wenteTripleBilin Omega u v (c • w) = c * wenteTripleBilin Omega u v w := by
  simp only [wenteTripleBilin_def, PiLp.smul_apply, w1p0DetBilin_smul_right]
  ring

private lemma wenteTripleBilin_sub_left (Omega : Opens E2)
    (u₁ u₂ v w : PiLp 2 (fun _ : Fin 3 ↦ TauCeti.W1p0 volume Omega 2)) :
    wenteTripleBilin Omega (u₁ - u₂) v w =
      wenteTripleBilin Omega u₁ v w - wenteTripleBilin Omega u₂ v w := by
  have ha := wenteTripleBilin_add_left Omega u₁ (-u₂) v w
  have hs := wenteTripleBilin_smul_left Omega (-1) u₂ v w
  rw [neg_one_smul] at hs
  rw [sub_eq_add_neg, ha, hs]
  ring

private lemma wenteTripleBilin_sub_mid (Omega : Opens E2)
    (u v₁ v₂ w : PiLp 2 (fun _ : Fin 3 ↦ TauCeti.W1p0 volume Omega 2)) :
    wenteTripleBilin Omega u (v₁ - v₂) w =
      wenteTripleBilin Omega u v₁ w - wenteTripleBilin Omega u v₂ w := by
  have ha := wenteTripleBilin_add_mid Omega u v₁ (-v₂) w
  have hs := wenteTripleBilin_smul_mid Omega (-1) u v₂ w
  rw [neg_one_smul] at hs
  rw [sub_eq_add_neg, ha, hs]
  ring

private lemma wenteTripleBilin_sub_right (Omega : Opens E2)
    (u v w₁ w₂ : PiLp 2 (fun _ : Fin 3 ↦ TauCeti.W1p0 volume Omega 2)) :
    wenteTripleBilin Omega u v (w₁ - w₂) =
      wenteTripleBilin Omega u v w₁ - wenteTripleBilin Omega u v w₂ := by
  have ha := wenteTripleBilin_add_right Omega u v w₁ (-w₂)
  have hs := wenteTripleBilin_smul_right Omega (-1) u v w₂
  rw [neg_one_smul] at hs
  rw [sub_eq_add_neg, ha, hs]
  ring

theorem wenteTripleBilin_norm_le (Omega : Opens (EuclideanSpace ℝ (Fin 2)))
    (u v w : PiLp 2 (fun _ : Fin 3 ↦ TauCeti.W1p0 volume Omega 2)) :
    |wenteTripleBilin Omega u v w| ≤ 3 * ‖u‖ * ‖v‖ * ‖w‖ := by
  have hterm (i j k : Fin 3) :
      |w1p0DetBilin Omega (u i) (v j) (w k)| ≤ ‖u‖ * ‖v‖ * ‖w‖ := by
    refine (w1p0DetBilin_norm_le_w1p Omega (u i) (v j) (w k)).trans ?_
    have hi : ‖(u i : TauCeti.W1p volume Omega 2)‖ ≤ ‖u‖ :=
      (norm_w1p0_coe Omega (u i)).le.trans (PiLp.norm_apply_le u i)
    have hj : ‖(v j : TauCeti.W1p volume Omega 2)‖ ≤ ‖v‖ :=
      (norm_w1p0_coe Omega (v j)).le.trans (PiLp.norm_apply_le v j)
    have hk : ‖(w k : TauCeti.W1p volume Omega 2)‖ ≤ ‖w‖ :=
      (norm_w1p0_coe Omega (w k)).le.trans (PiLp.norm_apply_le w k)
    exact mul_le_mul (mul_le_mul hi hj (norm_nonneg _) (norm_nonneg _)) hk
      (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  refine (congrArg abs (wenteTripleBilin_def Omega u v w)).trans_le ?_
  refine (abs_mul (1 / 2 : ℝ) _).trans_le ?_
  have habs_half : |(1 / 2 : ℝ)| = 1 / 2 := abs_of_nonneg (by norm_num)
  refine (congrArg (· * _) habs_half).trans_le ?_
  have hsub := abs_sub
    (w1p0DetBilin Omega (u 0) (v 1) (w 2) + w1p0DetBilin Omega (u 1) (v 2) (w 0) +
      w1p0DetBilin Omega (u 2) (v 0) (w 1))
    (w1p0DetBilin Omega (u 0) (v 2) (w 1) + w1p0DetBilin Omega (u 1) (v 0) (w 2) +
      w1p0DetBilin Omega (u 2) (v 1) (w 0))
  have ha1 := (abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add (hterm 0 1 2) (hterm 1 2 0))) (hterm 2 0 1))
  have ha2 := (abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add (hterm 0 2 1) (hterm 1 0 2))) (hterm 2 1 0))
  calc (1 / 2 : ℝ) *
        |(w1p0DetBilin Omega (u 0) (v 1) (w 2) + w1p0DetBilin Omega (u 1) (v 2) (w 0) +
          w1p0DetBilin Omega (u 2) (v 0) (w 1)) -
         (w1p0DetBilin Omega (u 0) (v 2) (w 1) + w1p0DetBilin Omega (u 1) (v 0) (w 2) +
          w1p0DetBilin Omega (u 2) (v 1) (w 0))|
      ≤ (1 / 2 : ℝ) *
          ((‖u‖ * ‖v‖ * ‖w‖ + ‖u‖ * ‖v‖ * ‖w‖ + ‖u‖ * ‖v‖ * ‖w‖) +
           (‖u‖ * ‖v‖ * ‖w‖ + ‖u‖ * ‖v‖ * ‖w‖ + ‖u‖ * ‖v‖ * ‖w‖)) :=
        mul_le_mul_of_nonneg_left (hsub.trans (add_le_add ha1 ha2)) (by norm_num)
    _ = 3 * ‖u‖ * ‖v‖ * ‖w‖ := by ring

/-- Exact cyclic symmetry `wenteTripleBilin Omega u v w = wenteTripleBilin Omega v w u`. -/
theorem wenteTripleBilin_cyclic (Omega : Opens (EuclideanSpace ℝ (Fin 2)))
    (u v w : PiLp 2 (fun _ : Fin 3 ↦ TauCeti.W1p0 volume Omega 2)) :
    wenteTripleBilin Omega u v w = wenteTripleBilin Omega v w u := by
  have e012 := w1p0DetBilin_cyclic Omega (u 0) (v 1) (w 2)
  have e120 := w1p0DetBilin_cyclic Omega (u 1) (v 2) (w 0)
  have e201 := w1p0DetBilin_cyclic Omega (u 2) (v 0) (w 1)
  have e021 := w1p0DetBilin_cyclic Omega (u 0) (v 2) (w 1)
  have e102 := w1p0DetBilin_cyclic Omega (u 1) (v 0) (w 2)
  have e210 := w1p0DetBilin_cyclic Omega (u 2) (v 1) (w 0)
  refine (wenteTripleBilin_def Omega u v w).trans
    (Eq.trans ?_ (wenteTripleBilin_def Omega v w u).symm)
  linear_combination (1 / 2 : ℝ) * (e012 + e120 + e201 - e021 - e102 - e210)

/-- Continuity of the diagonal map `u ↦ wenteTripleBilin Omega u u u` on `H¹₀(Ω; ℝ³)`. -/
theorem wenteTripleBilin_continuous_diag (Omega : Opens (EuclideanSpace ℝ (Fin 2))) :
    Continuous (fun u : PiLp 2 (fun _ : Fin 3 ↦ TauCeti.W1p0 volume Omega 2) ↦
      wenteTripleBilin Omega u u u) := by
  rw [continuous_iff_continuousAt]
  intro u₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  let M : ℝ := 3 * (3 * (‖u₀‖ + 1) ^ 2 + 1)
  have hM : 0 < M := by positivity
  refine ⟨min 1 (ε / (2 * M)), lt_min one_pos (by positivity), fun {u} hu ↦ ?_⟩
  rw [dist_eq_norm] at hu
  have hu1 : ‖u - u₀‖ < 1 := hu.trans_le (min_le_left _ _)
  have hu_bd : ‖u‖ ≤ ‖u₀‖ + 1 := by
    calc ‖u‖ = ‖(u - u₀) + u₀‖ := by simp
      _ ≤ ‖u - u₀‖ + ‖u₀‖ := norm_add_le _ _
      _ ≤ 1 + ‖u₀‖ := add_le_add hu1.le le_rfl
      _ = ‖u₀‖ + 1 := by ring
  have hu₀_bd : ‖u₀‖ ≤ ‖u₀‖ + 1 := by linarith
  have hs1 := wenteTripleBilin_sub_left Omega u u₀ u u
  have hs2 := wenteTripleBilin_sub_mid Omega u₀ u u₀ u
  have hs3 := wenteTripleBilin_sub_right Omega u₀ u₀ u u₀
  have hdiff : wenteTripleBilin Omega u u u - wenteTripleBilin Omega u₀ u₀ u₀ =
      wenteTripleBilin Omega (u - u₀) u u + wenteTripleBilin Omega u₀ (u - u₀) u +
        wenteTripleBilin Omega u₀ u₀ (u - u₀) := by
    linear_combination -hs1 - hs2 - hs3
  rw [Real.dist_eq, hdiff]
  have h1 : |wenteTripleBilin Omega (u - u₀) u u| ≤ 3 * ‖u - u₀‖ * (‖u₀‖ + 1) ^ 2 := by
    refine (wenteTripleBilin_norm_le Omega (u - u₀) u u).trans ?_
    have : 3 * ‖u - u₀‖ * ‖u‖ * ‖u‖ ≤ 3 * ‖u - u₀‖ * (‖u₀‖ + 1) * (‖u₀‖ + 1) := by
      gcongr
    exact this.trans_eq (by ring)
  have h2 : |wenteTripleBilin Omega u₀ (u - u₀) u| ≤ 3 * ‖u - u₀‖ * (‖u₀‖ + 1) ^ 2 := by
    refine (wenteTripleBilin_norm_le Omega u₀ (u - u₀) u).trans ?_
    have : 3 * ‖u₀‖ * ‖u - u₀‖ * ‖u‖ ≤ 3 * (‖u₀‖ + 1) * ‖u - u₀‖ * (‖u₀‖ + 1) := by
      gcongr
    exact this.trans_eq (by ring)
  have h3 : |wenteTripleBilin Omega u₀ u₀ (u - u₀)| ≤ 3 * ‖u - u₀‖ * (‖u₀‖ + 1) ^ 2 := by
    refine (wenteTripleBilin_norm_le Omega u₀ u₀ (u - u₀)).trans ?_
    have : 3 * ‖u₀‖ * ‖u₀‖ * ‖u - u₀‖ ≤ 3 * (‖u₀‖ + 1) * (‖u₀‖ + 1) * ‖u - u₀‖ := by
      gcongr
    exact this.trans_eq (by ring)
  have hab12 := abs_add_le
    (wenteTripleBilin Omega (u - u₀) u u) (wenteTripleBilin Omega u₀ (u - u₀) u)
  have hle : |wenteTripleBilin Omega (u - u₀) u u + wenteTripleBilin Omega u₀ (u - u₀) u +
      wenteTripleBilin Omega u₀ u₀ (u - u₀)| ≤ M * ‖u - u₀‖ := by
    calc |wenteTripleBilin Omega (u - u₀) u u + wenteTripleBilin Omega u₀ (u - u₀) u +
            wenteTripleBilin Omega u₀ u₀ (u - u₀)|
        ≤ |wenteTripleBilin Omega (u - u₀) u u + wenteTripleBilin Omega u₀ (u - u₀) u| +
            |wenteTripleBilin Omega u₀ u₀ (u - u₀)| := abs_add_le _ _
      _ ≤ |wenteTripleBilin Omega (u - u₀) u u| + |wenteTripleBilin Omega u₀ (u - u₀) u| +
            |wenteTripleBilin Omega u₀ u₀ (u - u₀)| := add_le_add hab12 le_rfl
      _ ≤ 9 * ‖u - u₀‖ * (‖u₀‖ + 1) ^ 2 := by linarith
      _ ≤ M * ‖u - u₀‖ := by
            dsimp only [M]
            nlinarith [norm_nonneg (u - u₀)]
  have hlt : M * ‖u - u₀‖ < ε := by
    have hlt' : ‖u - u₀‖ < ε / (2 * M) := hu.trans_le (min_le_right _ _)
    calc M * ‖u - u₀‖ < M * (ε / (2 * M)) := mul_lt_mul_of_pos_left hlt' hM
      _ = ε / 2 := by field_simp [hM.ne']
      _ < ε := half_lt_self hε
  exact hle.trans_lt hlt

private lemma hasDerivAt_trilinear_diag {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {T : V → V → V → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hsub₁ : ∀ a₁ a₂ b c, T (a₁ - a₂) b c = T a₁ b c - T a₂ b c)
    (hsub₂ : ∀ a b₁ b₂ c, T a (b₁ - b₂) c = T a b₁ c - T a b₂ c)
    (hsub₃ : ∀ a b c₁ c₂, T a b (c₁ - c₂) = T a b c₁ - T a b c₂)
    (hsmul₁ : ∀ s : ℝ, ∀ a b c, T (s • a) b c = s * T a b c)
    (hsmul₂ : ∀ s : ℝ, ∀ a b c, T a (s • b) c = s * T a b c)
    (hsmul₃ : ∀ s : ℝ, ∀ a b c, T a b (s • c) = s * T a b c)
    (hcyc : ∀ a b c, T a b c = T b c a)
    (hnorm : ∀ a b c, |T a b c| ≤ C * ‖a‖ * ‖b‖ * ‖c‖)
    {u u' : ℝ → V} {t : ℝ} (hu : HasDerivAt u (u' t) t) :
    HasDerivAt (fun s ↦ T (u s) (u s) (u s)) (3 * T (u' t) (u t) (u t)) t := by
  rw [hasDerivAt_iff_tendsto]
  have herr : Tendsto (fun s ↦ ‖s - t‖⁻¹ * ‖u s - u t - (s - t) • u' t‖) (𝓝 t) (𝓝 0) :=
    hasDerivAt_iff_tendsto.1 hu
  have hu_cont : Tendsto u (𝓝 t) (𝓝 (u t)) := hu.continuousAt.tendsto
  have hu_norm : Tendsto (fun s ↦ ‖u s‖) (𝓝 t) (𝓝 ‖u t‖) :=
    continuous_norm.continuousAt.tendsto.comp hu_cont
  have hu_sub_norm : Tendsto (fun s ↦ ‖u s - u t‖) (𝓝 t) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hu_cont
  have hdom_tend : Tendsto (fun s ↦
      (‖s - t‖⁻¹ * ‖u s - u t - (s - t) • u' t‖) *
        (C * (‖u s‖ ^ 2 + ‖u t‖ * ‖u s‖ + ‖u t‖ ^ 2)) +
      C * ‖u' t‖ * ‖u s - u t‖ * (‖u s‖ + ‖u t‖) +
      C * ‖u t‖ * ‖u' t‖ * ‖u s - u t‖) (𝓝 t) (𝓝 0) := by
    have h1 : Tendsto (fun s ↦
        (‖s - t‖⁻¹ * ‖u s - u t - (s - t) • u' t‖) *
          (C * (‖u s‖ ^ 2 + ‖u t‖ * ‖u s‖ + ‖u t‖ ^ 2))) (𝓝 t) (𝓝 0) := by
      simpa using herr.mul ((tendsto_const_nhds (x := C)).mul
        (((hu_norm.pow 2).add ((tendsto_const_nhds (x := ‖u t‖)).mul hu_norm)).add
          (tendsto_const_nhds (x := ‖u t‖ ^ 2))))
    have h2 : Tendsto (fun s ↦ C * ‖u' t‖ * ‖u s - u t‖ * (‖u s‖ + ‖u t‖)) (𝓝 t) (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := C * ‖u' t‖)).mul hu_sub_norm).mul
        (hu_norm.add (tendsto_const_nhds (x := ‖u t‖)))
    have h3 : Tendsto (fun s ↦ C * ‖u t‖ * ‖u' t‖ * ‖u s - u t‖) (𝓝 t) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := C * ‖u t‖ * ‖u' t‖)).mul hu_sub_norm
    simpa using (h1.add h2).add h3
  refine squeeze_zero (fun s ↦ by positivity) (fun s ↦ ?_) hdom_tend
  rw [smul_eq_mul]
  by_cases hst : s = t
  · subst hst
    simp only [sub_self, norm_zero, inv_zero, zero_mul]
    positivity
  have hpos : 0 < ‖s - t‖ := norm_pos_iff.2 (sub_ne_zero.2 hst)
  have hsplit : T (u s) (u s) (u s) - T (u t) (u t) (u t) -
      (s - t) * (3 * T (u' t) (u t) (u t)) =
      T (u s - u t - (s - t) • u' t) (u s) (u s) +
      T (u t) (u s - u t - (s - t) • u' t) (u s) +
      T (u t) (u t) (u s - u t - (s - t) • u' t) +
      (s - t) * (T (u' t) (u s - u t) (u s) + T (u' t) (u t) (u s - u t)) +
      (s - t) * T (u t) (u' t) (u s - u t) := by
    have h1 := hsub₁ (u s) (u t) (u s) (u s)
    have h2 := hsub₂ (u t) (u s) (u t) (u s)
    have h3 := hsub₃ (u t) (u t) (u s) (u t)
    have hu1a := hsub₁ (u s - u t) ((s - t) • u' t) (u s) (u s)
    have hu1b := hsmul₁ (s - t) (u' t) (u s) (u s)
    have hu2a := hsub₂ (u t) (u s - u t) ((s - t) • u' t) (u s)
    have hu2b := hsmul₂ (s - t) (u t) (u' t) (u s)
    have hu3a := hsub₃ (u t) (u t) (u s - u t) ((s - t) • u' t)
    have hu3b := hsmul₃ (s - t) (u t) (u t) (u' t)
    have hd1a := hsub₂ (u' t) (u s) (u t) (u s)
    have hd1b := hsub₃ (u' t) (u t) (u s) (u t)
    have hd2 := hsub₃ (u t) (u' t) (u s) (u t)
    have hc1 := hcyc (u' t) (u t) (u t)
    have hc2 := hcyc (u t) (u t) (u' t)
    rw [hu1a, hu2a, hu3a, h1, h2, h3, hu1b, hu2b, hu3b, hd1a, hd1b, hd2, hc1, hc2]
    ring
  have ha1 : |T (u s - u t - (s - t) • u' t) (u s) (u s)| ≤
      ‖u s - u t - (s - t) • u' t‖ * (C * ‖u s‖ ^ 2) :=
    (hnorm _ _ _).trans_eq (by ring)
  have ha2 : |T (u t) (u s - u t - (s - t) • u' t) (u s)| ≤
      ‖u s - u t - (s - t) • u' t‖ * (C * (‖u t‖ * ‖u s‖)) :=
    (hnorm _ _ _).trans_eq (by ring)
  have ha3 : |T (u t) (u t) (u s - u t - (s - t) • u' t)| ≤
      ‖u s - u t - (s - t) • u' t‖ * (C * ‖u t‖ ^ 2) :=
    (hnorm _ _ _).trans_eq (by ring)
  have ha4 : |(s - t) * (T (u' t) (u s - u t) (u s) + T (u' t) (u t) (u s - u t))| ≤
      ‖s - t‖ * (C * ‖u' t‖ * ‖u s - u t‖ * (‖u s‖ + ‖u t‖)) := by
    rw [abs_mul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    exact ((abs_add_le _ _).trans (add_le_add (hnorm _ _ _) (hnorm _ _ _))).trans_eq (by ring)
  have ha5 : |(s - t) * T (u t) (u' t) (u s - u t)| ≤
      ‖s - t‖ * (C * ‖u t‖ * ‖u' t‖ * ‖u s - u t‖) := by
    rw [abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hnorm _ _ _) (abs_nonneg _)
  have htot : |T (u s) (u s) (u s) - T (u t) (u t) (u t) -
      (s - t) * (3 * T (u' t) (u t) (u t))| ≤
      ‖u s - u t - (s - t) • u' t‖ * (C * (‖u s‖ ^ 2 + ‖u t‖ * ‖u s‖ + ‖u t‖ ^ 2)) +
      ‖s - t‖ * (C * ‖u' t‖ * ‖u s - u t‖ * (‖u s‖ + ‖u t‖)) +
      ‖s - t‖ * (C * ‖u t‖ * ‖u' t‖ * ‖u s - u t‖) := by
    rw [hsplit]
    have hb1 := abs_add_le (T (u s - u t - (s - t) • u' t) (u s) (u s))
      (T (u t) (u s - u t - (s - t) • u' t) (u s))
    have hb2 := abs_add_le
      (T (u s - u t - (s - t) • u' t) (u s) (u s) +
        T (u t) (u s - u t - (s - t) • u' t) (u s))
      (T (u t) (u t) (u s - u t - (s - t) • u' t))
    have hb3 := abs_add_le
      (T (u s - u t - (s - t) • u' t) (u s) (u s) +
        T (u t) (u s - u t - (s - t) • u' t) (u s) +
        T (u t) (u t) (u s - u t - (s - t) • u' t))
      ((s - t) * (T (u' t) (u s - u t) (u s) + T (u' t) (u t) (u s - u t)))
    have hb4 := abs_add_le
      (T (u s - u t - (s - t) • u' t) (u s) (u s) +
        T (u t) (u s - u t - (s - t) • u' t) (u s) +
        T (u t) (u t) (u s - u t - (s - t) • u' t) +
        (s - t) * (T (u' t) (u s - u t) (u s) + T (u' t) (u t) (u s - u t)))
      ((s - t) * T (u t) (u' t) (u s - u t))
    linarith
  calc ‖s - t‖⁻¹ * ‖T (u s) (u s) (u s) - T (u t) (u t) (u t) -
          (s - t) * (3 * T (u' t) (u t) (u t))‖
      = ‖s - t‖⁻¹ * |T (u s) (u s) (u s) - T (u t) (u t) (u t) -
          (s - t) * (3 * T (u' t) (u t) (u t))| := by
        rw [Real.norm_eq_abs (T (u s) (u s) (u s) - T (u t) (u t) (u t) -
          (s - t) * (3 * T (u' t) (u t) (u t)))]
    _ ≤ ‖s - t‖⁻¹ * (‖u s - u t - (s - t) • u' t‖ *
            (C * (‖u s‖ ^ 2 + ‖u t‖ * ‖u s‖ + ‖u t‖ ^ 2)) +
          ‖s - t‖ * (C * ‖u' t‖ * ‖u s - u t‖ * (‖u s‖ + ‖u t‖)) +
          ‖s - t‖ * (C * ‖u t‖ * ‖u' t‖ * ‖u s - u t‖)) :=
        mul_le_mul_of_nonneg_left htot (inv_nonneg.2 hpos.le)
    _ = (‖s - t‖⁻¹ * ‖u s - u t - (s - t) • u' t‖) *
          (C * (‖u s‖ ^ 2 + ‖u t‖ * ‖u s‖ + ‖u t‖ ^ 2)) +
        C * ‖u' t‖ * ‖u s - u t‖ * (‖u s‖ + ‖u t‖) +
        C * ‖u t‖ * ‖u' t‖ * ‖u s - u t‖ := by
        field_simp [hpos.ne']

/-- Differentiation rule along a `HasDerivAt` curve in `H¹₀(Ω; ℝ³)`: the derivative of
`wenteTripleBilin Omega (u t) (u t) (u t)` is `3 * wenteTripleBilin Omega (u' t) (u t) (u t)`. -/
theorem hasDerivAt_wenteTripleBilin_diag {Omega : Opens (EuclideanSpace ℝ (Fin 2))}
    {u u' : ℝ → PiLp 2 (fun _ : Fin 3 ↦ TauCeti.W1p0 volume Omega 2)} {t : ℝ}
    (hu : HasDerivAt u (u' t) t) :
    HasDerivAt (fun s ↦ wenteTripleBilin Omega (u s) (u s) (u s))
      (3 * wenteTripleBilin Omega (u' t) (u t) (u t)) t :=
  hasDerivAt_trilinear_diag (by norm_num)
    (wenteTripleBilin_sub_left Omega) (wenteTripleBilin_sub_mid Omega)
    (wenteTripleBilin_sub_right Omega) (wenteTripleBilin_smul_left Omega)
    (wenteTripleBilin_smul_mid Omega) (wenteTripleBilin_smul_right Omega)
    (wenteTripleBilin_cyclic Omega) (wenteTripleBilin_norm_le Omega) hu

/-- When `u ∈ H¹₀(Ω; ℝ³)` has essentially bounded components on `Ω`,
`wenteTripleBilin Omega u v v` equals the Bochner integral
`∫_Ω ⟪u, v_x ∧ v_y⟫` for every `v ∈ H¹₀(Ω; ℝ³)`. -/
theorem wenteTripleBilin_eq_setIntegral_of_bounded_left_diag
    {Omega : Opens (EuclideanSpace ℝ (Fin 2))}
    {u v : PiLp 2 (fun _ : Fin 3 ↦ TauCeti.W1p0 volume Omega 2)}
    (hu_bd : ∀ i : Fin 3, ∃ M : ℝ, ∀ᵐ x ∂volume.restrict Omega,
      |TauCeti.W1p.value (u i : TauCeti.W1p volume Omega 2) x| ≤ M) :
    wenteTripleBilin Omega u v v =
      ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 2))),
        TauCeti.W1p.value (u 0 : TauCeti.W1p volume Omega 2) x *
          (TauCeti.PDE.w1pPartialDerivL 0 (v 1 : TauCeti.W1p volume Omega 2) x *
            TauCeti.PDE.w1pPartialDerivL 1 (v 2 : TauCeti.W1p volume Omega 2) x -
          TauCeti.PDE.w1pPartialDerivL 1 (v 1 : TauCeti.W1p volume Omega 2) x *
            TauCeti.PDE.w1pPartialDerivL 0 (v 2 : TauCeti.W1p volume Omega 2) x) +
        TauCeti.W1p.value (u 1 : TauCeti.W1p volume Omega 2) x *
          (TauCeti.PDE.w1pPartialDerivL 0 (v 2 : TauCeti.W1p volume Omega 2) x *
            TauCeti.PDE.w1pPartialDerivL 1 (v 0 : TauCeti.W1p volume Omega 2) x -
          TauCeti.PDE.w1pPartialDerivL 1 (v 2 : TauCeti.W1p volume Omega 2) x *
            TauCeti.PDE.w1pPartialDerivL 0 (v 0 : TauCeti.W1p volume Omega 2) x) +
        TauCeti.W1p.value (u 2 : TauCeti.W1p volume Omega 2) x *
          (TauCeti.PDE.w1pPartialDerivL 0 (v 0 : TauCeti.W1p volume Omega 2) x *
            TauCeti.PDE.w1pPartialDerivL 1 (v 1 : TauCeti.W1p volume Omega 2) x -
          TauCeti.PDE.w1pPartialDerivL 1 (v 0 : TauCeti.W1p volume Omega 2) x *
            TauCeti.PDE.w1pPartialDerivL 0 (v 1 : TauCeti.W1p volume Omega 2) x) := by
  have hi012 := w1p0DetBilin_integrable_of_bounded (v 1) (v 2) (hu_bd 0)
  have hi120 := w1p0DetBilin_integrable_of_bounded (v 2) (v 0) (hu_bd 1)
  have hi201 := w1p0DetBilin_integrable_of_bounded (v 0) (v 1) (hu_bd 2)
  have hi021 := w1p0DetBilin_integrable_of_bounded (v 2) (v 1) (hu_bd 0)
  have hi102 := w1p0DetBilin_integrable_of_bounded (v 0) (v 2) (hu_bd 1)
  have hi210 := w1p0DetBilin_integrable_of_bounded (v 1) (v 0) (hu_bd 2)
  have e012 := w1p0DetBilin_eq_integral_of_bounded (v := v 1) (w := v 2) (hu_bd 0)
  have e120 := w1p0DetBilin_eq_integral_of_bounded (v := v 2) (w := v 0) (hu_bd 1)
  have e201 := w1p0DetBilin_eq_integral_of_bounded (v := v 0) (w := v 1) (hu_bd 2)
  have e021 := w1p0DetBilin_eq_integral_of_bounded (v := v 2) (w := v 1) (hu_bd 0)
  have e102 := w1p0DetBilin_eq_integral_of_bounded (v := v 0) (w := v 2) (hu_bd 1)
  have e210 := w1p0DetBilin_eq_integral_of_bounded (v := v 1) (w := v 0) (hu_bd 2)
  have hp1 := (integral_add (hi012.add hi120) hi201).symm
  have hp1' := (integral_add hi012 hi120).symm
  have hp2 := (integral_add (hi021.add hi102) hi210).symm
  have hp2' := (integral_add hi021 hi102).symm
  have hsub := (integral_sub ((hi012.add hi120).add hi201) ((hi021.add hi102).add hi210)).symm
  have hlin1 :=
    (congrArg₂ (· - ·)
      (congrArg₂ (· + ·) (congrArg₂ (· + ·) e012 e120) e201)
      (congrArg₂ (· + ·) (congrArg₂ (· + ·) e021 e102) e210)).trans <|
      (congrArg₂ (· - ·) (congrArg (· + _) hp1' |>.trans hp1)
        (congrArg (· + _) hp2' |>.trans hp2)).trans hsub
  refine (wenteTripleBilin_def Omega u v v).trans <|
    (congrArg ((1 / 2 : ℝ) * ·) hlin1).trans <| (integral_const_mul _ _).symm.trans ?_
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only [Pi.add_apply, Pi.sub_apply]
  ring

end Triple

end Papers.arxiv_2104_01513
