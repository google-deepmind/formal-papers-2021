module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Beneduci, Emmanuel Frion,
   Jean-Pierre Gazeau, "Quantum Description of Angles in the Plane", arXiv:2111.11501 (v2),
   https://arxiv.org/abs/2111.11501, DOI: https://doi.org/10.14311/AP.2022.62.0008. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.WeakOperatorTopology
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Group.Integral
public import Papers.arxiv_2111_11501.MatrixHolevo
public import Papers.arxiv_2111_11501.POVMsAndHolevo
public import TauCeti.Analysis.Matrix.EuclideanLin

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Covariant Integral Quantization and Induced POVMs

This module formalizes Section 2.2 of Beneduci, Frion, and Gazeau, *Quantum Description of Angles
in the Plane* (`arXiv:2111.11501v2`), under standard Lean axioms.

## Main declarations

- `integralQuantOp`, `integralQuantLp`, `integralQuantOp_one`, `integralQuantOp_adjoint`,
  `integralQuantOp_isSelfAdjoint`, `integralQuantOp_inner`, `integralQuantOp_isPositive`:
  general integral quantization `A_f = ∫ x, f x • M x ∂ν` on Hilbert spaces, boundedness on `L∞`,
  and the unity, reality, and positivity axioms.
- `groupActionFun`, `integralQuantOp_covariance_of_measurePreserving`, `integralQuantOp_covariance`:
  group-equivariance `A_{T(g) f} = U(g) A_f U(g⁻¹)` for invariant measures.
- `integralQuantPOVM`, `integralQuantPOVM_isNormalizedPOVM`: normalized POVM `F(Δ) = ∫_Δ M x ∂ν`
  induced by a positive resolution of the identity (`Eq. unF`).
- `integralQuantMatrix`, `integralQuantMatrix_toEuclideanCLM`, `integralQuantMatrix_re_trace_mul`,
  `integralQuantMatrixPOVM`, `integralQuantMatrixPOVM_isMatrixPOVM`: entrywise matrix integral
  quantization, trace expectation formula, and induced matrix POVM.
- `integral_holevoMeasure_integralQuantPOVM`, `integralQuantMatrix_holevoEquiv`: Holevo expectation
  identities `∫ f dμ_ρ^F = Re Tr(ρ A_f)` realizing `A_f = ∫ f dF`.

## Source correspondence

`QuantumAnglesPlane.tex` (`arXiv:2111.11501v2`), Section 2.2:
- Eqs. `\eqref{qmap1}`, `\eqref{iqmap}`, `\eqref{resunitM}`, and quantization axioms 1–4:
  `integralQuantOp`, `integralQuantLp`, `integralQuantOp_one`, `integralQuantOp_isSelfAdjoint`,
  `integralQuantOp_covariance`, `integralQuantPOVM`, `integralQuantPOVM_isNormalizedPOVM`.
- Line 308 (`f ↦ A_f = ∫_X f(x) dF(x)`): `integral_holevoMeasure_integralQuantPOVM`,
  `integralQuantMatrix_holevoEquiv`.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Set
open scoped ComplexOrder ENNReal InnerProductSpace Matrix RealInnerProductSpace

namespace Papers.arxiv_2111_11501

/-! ### Section 2.2: General Integral Quantization and Induced POVMs -/

section GeneralIntegralQuantization

variable {X 𝕜 H : Type*} [MeasurableSpace X] [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [NormedSpace ℝ H] [IsScalarTower ℝ 𝕜 H]

/-- Integral quantization operator `A_f = ∫ x, f x • M x ∂ν` (Eqs. `qmap1`, `iqmap`). -/
noncomputable def integralQuantOp (M : X → (H →L[𝕜] H)) (ν : Measure X) (f : X → 𝕜) :
    H →L[𝕜] H :=
  ∫ x, f x • M x ∂ν

theorem integralQuantOp_def (M : X → (H →L[𝕜] H)) (ν : Measure X) (f : X → 𝕜) :
    integralQuantOp M ν f = ∫ x, f x • M x ∂ν := by rfl

@[simp]
theorem integralQuantOp_zero (M : X → (H →L[𝕜] H)) (ν : Measure X) :
    integralQuantOp M ν 0 = 0 := by
  simp [integralQuantOp]

/-- Linearity (additivity) of integral quantization. -/
theorem integralQuantOp_add {M : X → (H →L[𝕜] H)} {ν : Measure X} {f g : X → 𝕜}
    (hf : Integrable (fun x ↦ f x • M x) ν) (hg : Integrable (fun x ↦ g x • M x) ν) :
    integralQuantOp M ν (f + g) = integralQuantOp M ν f + integralQuantOp M ν g := by
  simp only [integralQuantOp, Pi.add_apply, add_smul]
  exact integral_add hf hg

/-- Linearity (homogeneity) of integral quantization. -/
theorem integralQuantOp_smul (M : X → (H →L[𝕜] H)) (ν : Measure X) (c : 𝕜) (f : X → 𝕜) :
    integralQuantOp M ν (c • f) = c • integralQuantOp M ν f := by
  simp only [integralQuantOp, Pi.smul_apply, smul_eq_mul, mul_smul]
  exact integral_smul c (fun x ↦ f x • M x)

private lemma lpInfty_ae_norm_le {ν : Measure X} (u : Lp 𝕜 ∞ ν) :
    ∀ᵐ x ∂ν, ‖(u : X → 𝕜) x‖ ≤ ‖u‖ := by
  have hle : ∀ᵐ x ∂ν, ‖(u : X → 𝕜) x‖ₑ ≤ eLpNormEssSup (u : X → 𝕜) ν :=
    ae_le_eLpNormEssSup
  filter_upwards [hle] with x hx
  have heq : eLpNormEssSup (u : X → 𝕜) ν = eLpNorm (u : X → 𝕜) ∞ ν :=
    (eLpNorm_exponent_top (Lp.aestronglyMeasurable u)).symm
  rw [heq] at hx
  have hlt : eLpNorm (u : X → 𝕜) ∞ ν ≠ ⊤ := (Lp.memLp u).eLpNorm_lt_top.ne
  rw [Lp.norm_def]
  simpa using ENNReal.toReal_mono hlt hx

/-- Bounded `𝕜`-linear integral quantization map `Lp 𝕜 ∞ ν →L[𝕜] (H →L[𝕜] H)` whenever `M` is
Bochner integrable with respect to `ν`. -/
noncomputable def integralQuantLp (M : X → (H →L[𝕜] H)) {ν : Measure X} (hM : Integrable M ν) :
    Lp 𝕜 ∞ ν →L[𝕜] (H →L[𝕜] H) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ integralQuantOp M ν f
      map_add' := fun f g ↦ by
        have hint : ∀ u : Lp 𝕜 ∞ ν, Integrable (fun x ↦ u x • M x) ν := fun u ↦ by
          refine Integrable.mono' (hM.norm.const_mul ‖u‖)
            ((Lp.aestronglyMeasurable u).smul hM.aestronglyMeasurable) ?_
          filter_upwards [lpInfty_ae_norm_le u] with x hx
          rw [norm_smul]
          exact mul_le_mul_of_nonneg_right hx (norm_nonneg (M x))
        have heq : (fun x ↦ (f + g : Lp 𝕜 ∞ ν) x • M x) =ᵐ[ν]
            fun x ↦ f x • M x + g x • M x := by
          filter_upwards [Lp.coeFn_add f g] with x hx
          rw [hx, Pi.add_apply, add_smul]
        rw [integralQuantOp_def, integral_congr_ae heq, integral_add (hint f) (hint g)]
        rfl
      map_smul' := fun c f ↦ by
        have heq : (fun x ↦ (c • f : Lp 𝕜 ∞ ν) x • M x) =ᵐ[ν]
            fun x ↦ c • (f x • M x) := by
          filter_upwards [Lp.coeFn_smul c f] with x hx
          rw [hx, Pi.smul_apply, smul_eq_mul, mul_smul]
        simp only [RingHom.id_apply, integralQuantOp_def]
        rw [integral_congr_ae heq, integral_smul] }
    (∫ x, ‖M x‖ ∂ν)
    fun f ↦ by
      calc ‖integralQuantOp M ν f‖
          ≤ ∫ x, ‖f x • M x‖ ∂ν := norm_integral_le_integral_norm _
        _ ≤ ∫ x, ‖f‖ * ‖M x‖ ∂ν := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun x ↦ norm_nonneg _)
              (hM.norm.const_mul ‖f‖) ?_
            filter_upwards [lpInfty_ae_norm_le f] with x hx
            rw [norm_smul]
            exact mul_le_mul_of_nonneg_right hx (norm_nonneg (M x))
        _ = (∫ x, ‖M x‖ ∂ν) * ‖f‖ := by
            rw [integral_const_mul, mul_comm]

@[simp]
theorem integralQuantLp_apply (M : X → (H →L[𝕜] H)) {ν : Measure X} (hM : Integrable M ν)
    (f : Lp 𝕜 ∞ ν) : integralQuantLp M hM f = integralQuantOp M ν f := by rfl

/-- Unity axiom (Eq. `resunitM`): a resolution of the identity maps `1` to `1`. -/
theorem integralQuantOp_one {M : X → (H →L[𝕜] H)} {ν : Measure X} (h1 : ∫ x, M x ∂ν = 1) :
    integralQuantOp M ν (fun _ ↦ 1) = 1 := by
  simpa [integralQuantOp] using h1

/-- Weak inner-product representation of `integralQuantOp`. -/
theorem integralQuantOp_inner [CompleteSpace H] {M : X → (H →L[𝕜] H)} {ν : Measure X} {f : X → 𝕜}
    (hf : Integrable (fun x ↦ f x • M x) ν) (ψ ξ : H) :
    ⟪ψ, integralQuantOp M ν f ξ⟫_𝕜 = ∫ x, f x * ⟪ψ, M x ξ⟫_𝕜 ∂ν := by
  let L : (H →L[𝕜] H) →L[𝕜] 𝕜 :=
    LinearMap.mkContinuous
      { toFun := fun T ↦ ⟪ψ, T ξ⟫_𝕜
        map_add' := fun A B ↦ by simp [inner_add_right]
        map_smul' := fun c A ↦ by simp [inner_smul_right] }
      (‖ψ‖ * ‖ξ‖)
      fun A ↦ by
        calc ‖⟪ψ, A ξ⟫_𝕜‖
            ≤ ‖ψ‖ * ‖A ξ‖ := norm_inner_le_norm _ _
          _ ≤ ‖ψ‖ * (‖A‖ * ‖ξ‖) := mul_le_mul_of_nonneg_left (A.le_opNorm ξ) (norm_nonneg _)
          _ = ‖ψ‖ * ‖ξ‖ * ‖A‖ := by ring
  have hcomm := (L.restrictScalars ℝ).integral_comp_comm hf
  simpa [L, integralQuantOp, inner_smul_right] using hcomm.symm

/-- Left regular action `(T(g) f)(x) = f(g⁻¹ • x)` of a group `G` on functions `X → 𝕜`. -/
def groupActionFun {G X 𝕜 : Type*} [Group G] [MulAction G X] (g : G) (f : X → 𝕜) (x : X) : 𝕜 :=
  f (g⁻¹ • x)

theorem groupActionFun_def {G X 𝕜 : Type*} [Group G] [MulAction G X] (g : G) (f : X → 𝕜)
    (x : X) : groupActionFun g f x = f (g⁻¹ • x) := by rfl

/-- Measure-preserving covariance lemma for `integralQuantOp`. -/
theorem integralQuantOp_covariance_of_measurePreserving [CompleteSpace H] {M : X → (H →L[𝕜] H)}
    {ν : Measure X} {τ : X ≃ᵐ X} (hτ : MeasurePreserving τ ν ν) (U : H ≃ₗᵢ[𝕜] H)
    (hM : ∀ x, M (τ x) = U.toLinearIsometry.toContinuousLinearMap ∘L M x ∘L
      U.symm.toLinearIsometry.toContinuousLinearMap)
    {f f' : X → 𝕜} (hf' : ∀ x, f' (τ x) = f x) (hf : Integrable (fun x ↦ f x • M x) ν) :
    integralQuantOp M ν f' =
      U.toLinearIsometry.toContinuousLinearMap ∘L integralQuantOp M ν f ∘L
        U.symm.toLinearIsometry.toContinuousLinearMap := by
  let conjU : (H →L[𝕜] H) →L[ℝ] (H →L[𝕜] H) :=
    LinearMap.mkContinuous
      { toFun := fun A ↦ U.toLinearIsometry.toContinuousLinearMap ∘L A ∘L
          U.symm.toLinearIsometry.toContinuousLinearMap
        map_add' := fun A B ↦ by ext x; simp
        map_smul' := fun c A ↦ by ext x; simp }
      1
      fun A ↦ by
        rw [one_mul]
        calc ‖U.toLinearIsometry.toContinuousLinearMap ∘L A ∘L
              U.symm.toLinearIsometry.toContinuousLinearMap‖
            ≤ ‖U.toLinearIsometry.toContinuousLinearMap‖ *
                ‖A ∘L U.symm.toLinearIsometry.toContinuousLinearMap‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ 1 * (‖A‖ * ‖U.symm.toLinearIsometry.toContinuousLinearMap‖) := by
              gcongr
              · exact U.toLinearIsometry.norm_toContinuousLinearMap_le
              · exact ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ 1 * (‖A‖ * 1) := by
              gcongr; exact U.symm.toLinearIsometry.norm_toContinuousLinearMap_le
          _ = ‖A‖ := by ring
  have hcomp : (fun x ↦ (f' (τ x)) • M (τ x)) = fun x ↦ conjU (f x • M x) := by
    ext1 x
    rw [hf', hM]
    ext v
    simp [conjU]
  calc integralQuantOp M ν f'
      = ∫ x, f' (τ x) • M (τ x) ∂ν := (hτ.integral_comp' (fun x ↦ f' x • M x)).symm
    _ = ∫ x, conjU (f x • M x) ∂ν := by rw [hcomp]
    _ = conjU (∫ x, f x • M x ∂ν) := conjU.integral_comp_comm hf
    _ = U.toLinearIsometry.toContinuousLinearMap ∘L integralQuantOp M ν f ∘L
          U.symm.toLinearIsometry.toContinuousLinearMap := rfl

/-- Covariance axiom: if a symmetry group `G` acts measurably preserving `ν` and `M` is
equivariant under a unitary representation `U`, then `A_{T(g) f} = U(g) A_f U(g⁻¹)`. -/
theorem integralQuantOp_covariance [CompleteSpace H] {G : Type*} [Group G] [MulAction G X]
    {M : X → (H →L[𝕜] H)} {ν : Measure X} [SMulInvariantMeasure G X ν]
    (hsmul : ∀ g : G, Measurable (fun x : X ↦ g • x))
    (U : G →* (H ≃ₗᵢ[𝕜] H))
    (hM : ∀ g x, M (g • x) =
      (U g).toLinearIsometry.toContinuousLinearMap ∘L M x ∘L
        (U g⁻¹).toLinearIsometry.toContinuousLinearMap)
    (g : G) {f : X → 𝕜} (hf : Integrable (fun x ↦ f x • M x) ν) :
    integralQuantOp M ν (groupActionFun g f) =
      (U g).toLinearIsometry.toContinuousLinearMap ∘L integralQuantOp M ν f ∘L
        (U g⁻¹).toLinearIsometry.toContinuousLinearMap := by
  let e : X ≃ᵐ X :=
    { toFun := fun x ↦ g • x
      invFun := fun x ↦ g⁻¹ • x
      left_inv := fun x ↦ inv_smul_smul g x
      right_inv := fun x ↦ smul_inv_smul g x
      measurable_toFun := hsmul g
      measurable_invFun := hsmul g⁻¹ }
  have hmp : MeasurePreserving e ν ν :=
    ⟨hsmul g, Measure.ext fun s hs ↦ by
      change Measure.map (fun x ↦ g • x) ν s = ν s
      rw [Measure.map_apply (hsmul g) hs, measure_preimage_smul]⟩
  have hUinv : (U g).symm = U g⁻¹ := (map_inv U g).symm
  have hM' : ∀ x, M (e x) =
      (U g).toLinearIsometry.toContinuousLinearMap ∘L M x ∘L
        (U g).symm.toLinearIsometry.toContinuousLinearMap := by
    intro x; rw [hUinv]; exact hM g x
  have h := integralQuantOp_covariance_of_measurePreserving (τ := e) hmp (U g) hM'
    (f' := groupActionFun g f) (fun x ↦ by simp [e, groupActionFun]) hf
  rw [hUinv] at h
  exact h

/-- POVM induced by an operator resolution of the identity: `F(Δ) = ∫ x in Δ, M x ∂ν`. -/
noncomputable def integralQuantPOVM (M : X → (H →L[𝕜] H)) (ν : Measure X) (Δ : Set X) :
    H →L[𝕜] H :=
  ∫ x in Δ, M x ∂ν

theorem integralQuantPOVM_def (M : X → (H →L[𝕜] H)) (ν : Measure X) (Δ : Set X) :
    integralQuantPOVM M ν Δ = ∫ x in Δ, M x ∂ν := by rfl

theorem integralQuantPOVM_eq_indicator (M : X → (H →L[𝕜] H)) (ν : Measure X) {Δ : Set X}
    (hΔ : MeasurableSet Δ) :
    integralQuantPOVM M ν Δ = integralQuantOp M ν (Δ.indicator 1) := by
  rw [integralQuantPOVM, integralQuantOp, ← integral_indicator hΔ]
  congr 1; ext x
  by_cases hx : x ∈ Δ <;> simp [hx]

section AdjointAndPositivity

variable [CompleteSpace H]

/-- Commutation of adjoint with integral quantization. -/
theorem integralQuantOp_adjoint {M : X → (H →L[𝕜] H)} {ν : Measure X} {f : X → 𝕜}
    (hf : Integrable (fun x ↦ f x • M x) ν) :
    (integralQuantOp M ν f).adjoint = ∫ x, star (f x) • (M x).adjoint ∂ν := by
  let adjCLM : (H →L[𝕜] H) →L[ℝ] (H →L[𝕜] H) :=
    LinearMap.mkContinuous
      { toFun := ContinuousLinearMap.adjoint
        map_add' := fun A B ↦ map_add _ A B
        map_smul' := fun c A ↦ by
          have h1 : (c : ℝ) • A = (c : 𝕜) • A := by ext x; simp
          have h2 : (c : ℝ) • A.adjoint = (c : 𝕜) • A.adjoint := by ext x; simp
          rw [RingHom.id_apply, h1, map_smulₛₗ, RCLike.conj_ofReal, h2] }
      1
      fun A ↦ by simp
  change adjCLM (integralQuantOp M ν f) = ∫ x, star (f x) • (M x).adjoint ∂ν
  rw [integralQuantOp, ← adjCLM.integral_comp_comm hf]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  change (f x • M x).adjoint = star (f x) • (M x).adjoint
  rw [map_smulₛₗ, starRingEnd_apply]

/-- Reality axiom: real-valued functions quantize to self-adjoint operators when each `M x` is
self-adjoint. -/
theorem integralQuantOp_isSelfAdjoint {M : X → (H →L[𝕜] H)} {ν : Measure X}
    (hsa : ∀ x, IsSelfAdjoint (M x)) (f : X → ℝ)
    (hf : Integrable (fun x ↦ (f x : 𝕜) • M x) ν) :
    IsSelfAdjoint (integralQuantOp M ν fun x ↦ (f x : 𝕜)) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', integralQuantOp_adjoint hf]
  congr 1; ext x
  rw [RCLike.star_def, RCLike.conj_ofReal, ContinuousLinearMap.isSelfAdjoint_iff'.mp (hsa x)]

/-- Positivity of `integralQuantOp` for nonnegative real functions and positive operator
families. -/
theorem integralQuantOp_isPositive {M : X → (H →L[𝕜] H)} {ν : Measure X}
    (hpos : ∀ x, (M x).IsPositive) (f : X → ℝ) (hf0 : ∀ x, 0 ≤ f x)
    (hf : Integrable (fun x ↦ (f x : 𝕜) • M x) ν) :
    (integralQuantOp M ν fun x ↦ (f x : 𝕜)).IsPositive := by
  refine ContinuousLinearMap.isPositive_def'.mpr
    ⟨integralQuantOp_isSelfAdjoint (fun x ↦ (hpos x).isSelfAdjoint) f hf, fun ψ ↦ ?_⟩
  have hsym := (integralQuantOp_isSelfAdjoint (fun x ↦ (hpos x).isSelfAdjoint) f hf).isSymmetric
  have hs : ⟪integralQuantOp M ν (fun x ↦ (f x : 𝕜)) ψ, ψ⟫_𝕜 =
      ⟪ψ, integralQuantOp M ν (fun x ↦ (f x : 𝕜)) ψ⟫_𝕜 := hsym ψ ψ
  rw [ContinuousLinearMap.reApplyInnerSelf_apply, hs, integralQuantOp_inner hf ψ ψ]
  have hre_int : Integrable (fun x ↦ (f x : 𝕜) * ⟪ψ, M x ψ⟫_𝕜) ν := by
    let L : (H →L[𝕜] H) →L[𝕜] 𝕜 :=
      LinearMap.mkContinuous
        { toFun := fun T ↦ ⟪ψ, T ψ⟫_𝕜
          map_add' := fun A B ↦ by simp [inner_add_right]
          map_smul' := fun c A ↦ by simp [inner_smul_right] }
        (‖ψ‖ * ‖ψ‖)
        fun A ↦ by
          calc ‖⟪ψ, A ψ⟫_𝕜‖
              ≤ ‖ψ‖ * ‖A ψ‖ := norm_inner_le_norm _ _
            _ ≤ ‖ψ‖ * (‖A‖ * ‖ψ‖) := mul_le_mul_of_nonneg_left (A.le_opNorm _) (norm_nonneg _)
            _ = ‖ψ‖ * ‖ψ‖ * ‖A‖ := by ring
    have hL : (fun x ↦ (f x : 𝕜) * ⟪ψ, M x ψ⟫_𝕜) =
        fun x ↦ (L.restrictScalars ℝ) ((f x : 𝕜) • M x) := by
      ext x
      change (f x : 𝕜) * ⟪ψ, M x ψ⟫_𝕜 = ⟪ψ, ((f x : 𝕜) • M x) ψ⟫_𝕜
      rw [smul_apply, inner_smul_right]
    rw [hL]
    exact (L.restrictScalars ℝ).integrable_comp hf
  change 0 ≤ RCLike.reCLM (∫ x, (f x : 𝕜) * ⟪ψ, M x ψ⟫_𝕜 ∂ν)
  rw [← RCLike.reCLM.integral_comp_comm hre_int]
  refine integral_nonneg fun x ↦ ?_
  simp only [RCLike.reCLM_apply, RCLike.re_ofReal_mul]
  exact mul_nonneg (hf0 x) ((hpos x).re_inner_nonneg_right ψ)

/-- Every positive integrable resolution of the identity induces a normalized POVM (`Eq. unF`). -/
theorem integralQuantPOVM_isNormalizedPOVM {M : X → (H →L[𝕜] H)} {ν : Measure X}
    (hM : Integrable M ν) (hpos : ∀ x, (M x).IsPositive) (h1 : ∫ x, M x ∂ν = 1) :
    IsNormalizedPOVM (integralQuantPOVM M ν) := by
  rw [isNormalizedPOVM_iff]
  refine ⟨fun Δ hΔ ↦ ?_, ?_, fun Δ hΔ hdisj ↦ ?_⟩
  · have hint : Integrable (fun x ↦ ((Δ.indicator (1 : X → ℝ) x : ℝ) : 𝕜) • M x) ν := by
      rw [show (fun x ↦ ((Δ.indicator (1 : X → ℝ) x : ℝ) : 𝕜) • M x) = Δ.indicator M by
        ext x; by_cases hx : x ∈ Δ <;> simp [hx]]
      exact hM.indicator hΔ
    have hpos_ind := integralQuantOp_isPositive hpos (Δ.indicator 1)
      (fun x ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x) hint
    have heq : integralQuantPOVM M ν Δ =
        integralQuantOp M ν (fun x ↦ ((Δ.indicator (1 : X → ℝ) x : ℝ) : 𝕜)) := by
      rw [integralQuantPOVM, ← integral_indicator hΔ, integralQuantOp]
      congr 1; ext x; by_cases hx : x ∈ Δ <;> simp [hx]
    rwa [heq]
  · rw [integralQuantPOVM, setIntegral_univ, h1]
  · have hs := hasSum_integral_iUnion hΔ hdisj hM.integrableOn
    rw [wot_hasSum_iff_inner]
    intro ψ ξ
    let L : (H →L[𝕜] H) →L[𝕜] 𝕜 :=
      LinearMap.mkContinuous
        { toFun := fun T ↦ ⟪ψ, T ξ⟫_𝕜
          map_add' := fun A B ↦ by simp [inner_add_right]
          map_smul' := fun c A ↦ by simp [inner_smul_right] }
        (‖ψ‖ * ‖ξ‖)
        fun A ↦ by
          calc ‖⟪ψ, A ξ⟫_𝕜‖
              ≤ ‖ψ‖ * ‖A ξ‖ := norm_inner_le_norm _ _
            _ ≤ ‖ψ‖ * (‖A‖ * ‖ξ‖) := mul_le_mul_of_nonneg_left (A.le_opNorm _) (norm_nonneg _)
            _ = ‖ψ‖ * ‖ξ‖ * ‖A‖ := by ring
    exact L.hasSum hs

end AdjointAndPositivity

end GeneralIntegralQuantization

section MatrixIntegralQuantization

/-- Matrix-valued integral quantization `∫ x, f x • M x ∂ν`, defined entrywise so it is independent
of the choice of matrix norm on `Matrix m m 𝕜`. -/
noncomputable def integralQuantMatrix {X m 𝕜 : Type*} [MeasurableSpace X] [RCLike 𝕜]
    (M : X → Matrix m m 𝕜) (ν : Measure X) (f : X → ℝ) : Matrix m m 𝕜 :=
  Matrix.of fun i j ↦ ∫ x, (f x : 𝕜) * M x i j ∂ν

@[simp]
theorem integralQuantMatrix_apply {X m 𝕜 : Type*} [MeasurableSpace X] [RCLike 𝕜]
    (M : X → Matrix m m 𝕜) (ν : Measure X) (f : X → ℝ) (i j : m) :
    integralQuantMatrix M ν f i j = ∫ x, (f x : 𝕜) * M x i j ∂ν := by rfl

theorem integralQuantMatrix_add {X m 𝕜 : Type*} [MeasurableSpace X] [RCLike 𝕜]
    {M : X → Matrix m m 𝕜} {ν : Measure X} {f g : X → ℝ}
    (hf : ∀ i j, Integrable (fun x ↦ (f x : 𝕜) * M x i j) ν)
    (hg : ∀ i j, Integrable (fun x ↦ (g x : 𝕜) * M x i j) ν) :
    integralQuantMatrix M ν (f + g) =
      integralQuantMatrix M ν f + integralQuantMatrix M ν g := by
  ext i j
  simp only [integralQuantMatrix_apply, Matrix.add_apply, Pi.add_apply, RCLike.ofReal_add, add_mul]
  exact integral_add (hf i j) (hg i j)

theorem integralQuantMatrix_smul {X m 𝕜 : Type*} [MeasurableSpace X] [RCLike 𝕜]
    (M : X → Matrix m m 𝕜) (ν : Measure X) (c : ℝ) (f : X → ℝ) :
    integralQuantMatrix M ν (c • f) = c • integralQuantMatrix M ν f := by
  ext i j
  simp only [integralQuantMatrix_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul,
    RCLike.ofReal_mul, RCLike.real_smul_eq_coe_mul, mul_assoc]
  exact integral_const_mul _ _

private lemma matrix_eq_sum_single {m 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]
    (A : Matrix m m 𝕜) : ∑ i : m, ∑ j : m, A i j • Matrix.single i j (1 : 𝕜) = A := by
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, mul_ite,
    mul_one, mul_zero]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b] <;> simp +contextual
  · intro i _ hi; simp [hi]
  · intro h; exact absurd (Finset.mem_univ a) h

/-- Compatibility between `integralQuantMatrix` and `integralQuantOp` via `Matrix.toEuclideanCLM`.
-/
theorem integralQuantMatrix_toEuclideanCLM {X m 𝕜 : Type*} [MeasurableSpace X] [RCLike 𝕜]
    [Fintype m] [DecidableEq m] {M : X → Matrix m m 𝕜} {ν : Measure X} {f : X → ℝ}
    (hf : ∀ i j, Integrable (fun x ↦ (f x : 𝕜) * M x i j) ν) :
    Matrix.toEuclideanCLM (𝕜 := 𝕜) (integralQuantMatrix M ν f) =
      integralQuantOp (fun x ↦ Matrix.toEuclideanCLM (𝕜 := 𝕜) (M x)) ν (fun x ↦ (f x : 𝕜)) := by
  have hint_op : Integrable (fun x ↦ (f x : 𝕜) • Matrix.toEuclideanCLM (𝕜 := 𝕜) (M x)) ν := by
    have heq : (fun x ↦ (f x : 𝕜) • Matrix.toEuclideanCLM (𝕜 := 𝕜) (M x)) =
        fun x ↦ ∑ i : m, ∑ j : m,
          ((f x : 𝕜) * M x i j) • Matrix.toEuclideanCLM (𝕜 := 𝕜) (Matrix.single i j (1 : 𝕜)) := by
      ext1 x
      have hMeuc : Matrix.toEuclideanCLM (𝕜 := 𝕜) (M x) =
          ∑ i : m, ∑ j : m, M x i j •
            Matrix.toEuclideanCLM (𝕜 := 𝕜) (Matrix.single i j (1 : 𝕜)) := by
        conv_lhs => rw [← matrix_eq_sum_single (M x)]
        simp only [map_sum, map_smul]
      rw [hMeuc, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_smul]
    rw [heq]
    exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      (hf i j).smul_const _
  ext v i
  have h1 : (Matrix.toEuclideanCLM (𝕜 := 𝕜) (integralQuantMatrix M ν f) v) i =
      ∑ j : m, (∫ x, (f x : 𝕜) * M x i j ∂ν) * v j := by
    rw [Matrix.toEuclideanCLM_apply_apply]; rfl
  let ev : (EuclideanSpace 𝕜 m →L[𝕜] EuclideanSpace 𝕜 m) →L[𝕜] 𝕜 :=
    LinearMap.mkContinuous
      { toFun := fun T ↦ (T v) i
        map_add' := fun A B ↦ by simp
        map_smul' := fun c A ↦ by simp }
      ‖v‖
      fun A ↦ by
        calc ‖(A v) i‖ ≤ ‖A v‖ := PiLp.norm_apply_le _ i
          _ ≤ ‖A‖ * ‖v‖ := A.le_opNorm v
          _ = ‖v‖ * ‖A‖ := mul_comm _ _
  have h2 := (ev.restrictScalars ℝ).integral_comp_comm hint_op
  change _ = (ev.restrictScalars ℝ) (integralQuantOp (fun x ↦ Matrix.toEuclideanCLM (𝕜 := 𝕜) (M x))
    ν (fun x ↦ (f x : 𝕜)))
  rw [integralQuantOp_def, ← h2]
  have hsum : (fun x ↦ (ev.restrictScalars ℝ) ((f x : 𝕜) • Matrix.toEuclideanCLM (𝕜 := 𝕜) (M x))) =
      fun x ↦ ∑ j : m, ((f x : 𝕜) * M x i j) * v j := by
    ext x
    change (((f x : 𝕜) • Matrix.toEuclideanCLM (𝕜 := 𝕜) (M x)) v) i = _
    rw [smul_apply, PiLp.smul_apply, smul_eq_mul, Matrix.toEuclideanCLM_apply_apply]
    change (f x : 𝕜) * ∑ j : m, M x i j * v j = _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum, integral_finsetSum _ fun j _ ↦ (hf i j).mul_const (v j), h1]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact (integral_mul_const (v j) _).symm

/-- Trace expectation formula for `integralQuantMatrix`. -/
theorem integralQuantMatrix_re_trace_mul {X m 𝕜 : Type*} [MeasurableSpace X] [RCLike 𝕜]
    [Fintype m] (ρ : Matrix m m 𝕜) {M : X → Matrix m m 𝕜} {ν : Measure X} {f : X → ℝ}
    (hf : ∀ i j, Integrable (fun x ↦ (f x : 𝕜) * M x i j) ν) :
    RCLike.re (ρ * integralQuantMatrix M ν f).trace =
      ∫ x, f x * RCLike.re (ρ * M x).trace ∂ν := by
  have hint : ∀ i j, Integrable (fun x ↦ ρ i j * ((f x : 𝕜) * M x j i)) ν := fun i j ↦
    (hf j i).const_mul (ρ i j)
  have htr : (ρ * integralQuantMatrix M ν f).trace =
      ∫ x, (f x : 𝕜) * (ρ * M x).trace ∂ν := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, integralQuantMatrix_apply]
    have h1 : ∑ i : m, ∑ j : m, ρ i j * ∫ x, (f x : 𝕜) * M x j i ∂ν =
        ∑ i : m, ∑ j : m, ∫ x, ρ i j * ((f x : 𝕜) * M x j i) ∂ν := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      exact (integral_const_mul (ρ i j) _).symm
    have h2 : ∀ i : m, (∑ j : m, ∫ x, ρ i j * ((f x : 𝕜) * M x j i) ∂ν) =
        ∫ x, ∑ j : m, ρ i j * ((f x : 𝕜) * M x j i) ∂ν := fun i ↦
      (integral_finsetSum _ fun j _ ↦ hint i j).symm
    rw [h1]
    simp_rw [h2]
    rw [← integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j]
    congr 1; ext x
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [htr]
  have hint_tr : Integrable (fun x ↦ (f x : 𝕜) * (ρ * M x).trace) ν := by
    have heq : (fun x ↦ (f x : 𝕜) * (ρ * M x).trace) =
        fun x ↦ ∑ i : m, ∑ j : m, ρ i j * ((f x : 𝕜) * M x j i) := by
      ext x
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum]
      congr 1; ext i; congr 1; ext j; ring
    rw [heq]
    exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j
  change RCLike.reCLM (∫ x, (f x : 𝕜) * (ρ * M x).trace ∂ν) = _
  rw [← RCLike.reCLM.integral_comp_comm hint_tr]
  congr 1; ext x
  simp [RCLike.reCLM_apply]

/-- Matrix-valued POVM induced by a family of matrices `M : X → Matrix m m 𝕜` on `ν`. -/
noncomputable def integralQuantMatrixPOVM {X m 𝕜 : Type*} [MeasurableSpace X] [RCLike 𝕜]
    (M : X → Matrix m m 𝕜) (ν : Measure X) (Δ : Set X) : Matrix m m 𝕜 := by
  classical
  exact if MeasurableSet Δ then integralQuantMatrix M ν (Δ.indicator 1) else 0

@[simp]
theorem integralQuantMatrixPOVM_apply {X m 𝕜 : Type*} [MeasurableSpace X] [RCLike 𝕜]
    (M : X → Matrix m m 𝕜) (ν : Measure X) {Δ : Set X} (hΔ : MeasurableSet Δ) :
    integralQuantMatrixPOVM M ν Δ = integralQuantMatrix M ν (Δ.indicator 1) := by
  dsimp only [integralQuantMatrixPOVM]; split_ifs; rfl

theorem integralQuantMatrixPOVM_apply_not_measurable {X m 𝕜 : Type*} [MeasurableSpace X]
    [RCLike 𝕜] (M : X → Matrix m m 𝕜) (ν : Measure X) {Δ : Set X} (hΔ : ¬ MeasurableSet Δ) :
    integralQuantMatrixPOVM M ν Δ = 0 := by
  dsimp only [integralQuantMatrixPOVM]; split_ifs; rfl

theorem integralQuantMatrixPOVM_toEuclideanCLM {X m 𝕜 : Type*} [MeasurableSpace X] [RCLike 𝕜]
    [Fintype m] [DecidableEq m] {M : X → Matrix m m 𝕜} {ν : Measure X}
    (hM : ∀ i j, Integrable (fun x ↦ M x i j) ν) {Δ : Set X} (hΔ : MeasurableSet Δ) :
    Matrix.toEuclideanCLM (𝕜 := 𝕜) (integralQuantMatrixPOVM M ν Δ) =
      integralQuantPOVM (fun x ↦ Matrix.toEuclideanCLM (𝕜 := 𝕜) (M x)) ν Δ := by
  rw [integralQuantMatrixPOVM_apply _ _ hΔ, integralQuantMatrix_toEuclideanCLM (fun i j ↦ ?_),
    integralQuantPOVM_eq_indicator _ _ hΔ]
  · congr 1; ext x; by_cases hx : x ∈ Δ <;> simp [hx]
  · rw [show (fun x ↦ ((Δ.indicator (1 : X → ℝ) x : ℝ) : 𝕜) * M x i j) =
        Δ.indicator (fun x ↦ M x i j) by ext x; by_cases hx : x ∈ Δ <;> simp [hx]]
    exact (hM i j).indicator hΔ

/-- A positive-semidefinite integrable matrix family integrating to `1` defines an
`IsMatrixPOVM`. -/
theorem integralQuantMatrixPOVM_isMatrixPOVM {X m 𝕜 : Type*} [MeasurableSpace X] [RCLike 𝕜]
    [Finite m] [DecidableEq m] {M : X → Matrix m m 𝕜} {ν : Measure X}
    (hM : ∀ i j, Integrable (fun x ↦ M x i j) ν)
    (hpos : ∀ x, (M x).PosSemidef)
    (h1 : integralQuantMatrix M ν (fun _ ↦ 1) = 1) :
    IsMatrixPOVM (integralQuantMatrixPOVM M ν) := by
  classical
  have := Fintype.ofFinite m
  have hM_op : Integrable (fun x ↦ Matrix.toEuclideanCLM (𝕜 := 𝕜) (M x)) ν := by
    have heq : (fun x ↦ Matrix.toEuclideanCLM (𝕜 := 𝕜) (M x)) =
        fun x ↦ ∑ i : m, ∑ j : m, M x i j • Matrix.toEuclideanCLM (𝕜 := 𝕜)
          (Matrix.single i j (1 : 𝕜)) := by
      ext1 x
      conv_lhs => rw [← matrix_eq_sum_single (M x)]
      simp only [map_sum, map_smul]
    rw [heq]
    exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      (hM i j).smul_const _
  have h1_op : ∫ x, Matrix.toEuclideanCLM (𝕜 := 𝕜) (M x) ∂ν = 1 := by
    have heq := integralQuantMatrix_toEuclideanCLM (M := M) (ν := ν) (f := fun _ ↦ 1)
      (fun i j ↦ by simpa using hM i j)
    rw [h1, map_one] at heq
    simpa [integralQuantOp] using heq.symm
  have hpovm := integralQuantPOVM_isNormalizedPOVM hM_op
    (fun x ↦ Matrix.isPositive_toEuclideanLin_iff.mpr (hpos x)) h1_op
  rw [isMatrixPOVM_iff]
  refine ⟨fun Δ hΔ ↦ ?_, ?_, fun Δ hΔ hdisj ↦ ?_⟩
  · rw [← Matrix.isPositive_toEuclideanLin_iff, ← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
    change ((Matrix.toEuclideanCLM (𝕜 := 𝕜) (integralQuantMatrixPOVM M ν Δ) :
      EuclideanSpace 𝕜 m →ₗ[𝕜] EuclideanSpace 𝕜 m)).IsPositive
    rw [integralQuantMatrixPOVM_toEuclideanCLM hM hΔ]
    exact (isNormalizedPOVM_iff.mp hpovm).1 Δ hΔ
  · simp only [integralQuantMatrixPOVM, MeasurableSet.univ, ↓reduceIte, Set.indicator_univ]
    exact h1
  · have hsum_mat : ∀ i j : m,
        HasSum (fun n ↦ integralQuantMatrixPOVM M ν (Δ n) i j • Matrix.single i j (1 : 𝕜))
          (integralQuantMatrixPOVM M ν (⋃ n, Δ n) i j • Matrix.single i j (1 : 𝕜)) := by
      intro i j
      have hsc := hasSum_integral_iUnion hΔ hdisj (hM i j).integrableOn
      have hfn : ∀ n, integralQuantMatrixPOVM M ν (Δ n) i j = ∫ x in Δ n, M x i j ∂ν := by
        intro n
        simp only [integralQuantMatrixPOVM, hΔ n, ↓reduceIte, integralQuantMatrix_apply]
        rw [← integral_indicator (hΔ n)]
        congr 1; ext x; by_cases hx : x ∈ Δ n <;> simp [hx]
      have hlim : integralQuantMatrixPOVM M ν (⋃ n, Δ n) i j =
          ∫ x in ⋃ n, Δ n, M x i j ∂ν := by
        simp only [integralQuantMatrixPOVM, MeasurableSet.iUnion hΔ, ↓reduceIte,
          integralQuantMatrix_apply]
        rw [← integral_indicator (MeasurableSet.iUnion hΔ)]
        congr 1; ext x; by_cases hx : x ∈ ⋃ n, Δ n <;> simp [hx]
      let sM : 𝕜 →L[ℝ] Matrix m m 𝕜 := LinearMap.toContinuousLinearMap
        { toFun := fun c : 𝕜 ↦ c • Matrix.single i j (1 : 𝕜)
          map_add' := fun a b ↦ add_smul a b _
          map_smul' := fun r a ↦ smul_assoc r a (Matrix.single i j (1 : 𝕜)) }
      have hsm : HasSum (fun n ↦ (∫ x in Δ n, M x i j ∂ν) • Matrix.single i j (1 : 𝕜))
          ((∫ x in ⋃ n, Δ n, M x i j ∂ν) • Matrix.single i j (1 : 𝕜)) := sM.hasSum hsc
      simpa only [hfn, hlim] using hsm
    have hsum_all := hasSum_sum (s := Finset.univ) fun i _ ↦
      hasSum_sum (s := Finset.univ) fun j _ ↦ hsum_mat i j
    simpa only [matrix_eq_sum_single] using hsum_all

end MatrixIntegralQuantization

section HolevoExpectation

open scoped Topology

private noncomputable def holevoTraceCLM {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] [NormedSpace ℝ H] [IsScalarTower ℝ 𝕜 H]
    {ρ : H →L[𝕜] H} (hρ : IsDensityOperator ρ) : (H →L[𝕜] H) →L[ℝ] ℝ :=
  have hρ_nucl : ρ.nuclearENorm < ∞ :=
    (TauCeti.mem_nuclearOperators_iff_nuclearENorm_lt_top).mp
      ((TauCeti.mem_nuclearOperators_iff_mem_traceClass).mpr hρ.mem_traceClass)
  LinearMap.mkContinuous
    { toFun := fun T ↦ RCLike.re (ρ ∘L T).operatorTrace
      map_add' := fun A B ↦ by
        have hA := ContinuousLinearMap.comp_right_mem_traceClass_of_nuclearENorm_lt_top hρ_nucl A
        have hB := ContinuousLinearMap.comp_right_mem_traceClass_of_nuclearENorm_lt_top hρ_nucl B
        rw [show ρ ∘L (A + B) = ρ ∘L A + ρ ∘L B by ext x; simp,
          ContinuousLinearMap.operatorTrace_add_of_mem_traceClass hA hB, map_add]
      map_smul' := fun c A ↦ by
        rw [show ρ ∘L (c • A) = (c : 𝕜) • (ρ ∘L A) by ext x; simp,
          ContinuousLinearMap.operatorTrace_smul, RingHom.id_apply, RCLike.re_ofReal_mul,
          smul_eq_mul] }
    ρ.nuclearENorm.toReal
    fun A ↦ by
      have hmem := ContinuousLinearMap.comp_right_mem_traceClass_of_nuclearENorm_lt_top hρ_nucl A
      have h1 : |RCLike.re (ρ ∘L A).operatorTrace| ≤ ‖(ρ ∘L A).operatorTrace‖ :=
        RCLike.abs_re_le_norm _
      have h2 : ‖(ρ ∘L A).operatorTrace‖ ≤ (ρ ∘L A).nuclearENorm.toReal :=
        ContinuousLinearMap.norm_operatorTrace_le_nuclearENorm hmem
      have h3 : (ρ ∘L A).nuclearENorm ≤ ρ.nuclearENorm * ‖A‖ₑ := by
        have hc :=
          ContinuousLinearMap.nuclearENorm_comp_comp_le (ContinuousLinearMap.id 𝕜 H) ρ A
        have hid : ‖ContinuousLinearMap.id 𝕜 H‖ₑ ≤ 1 := by
          rw [← ofReal_norm, ← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (ContinuousLinearMap.norm_id_le (𝕜 := 𝕜) (E := H))
        have hmul : ‖ContinuousLinearMap.id 𝕜 H‖ₑ * ρ.nuclearENorm * ‖A‖ₑ ≤
            1 * ρ.nuclearENorm * ‖A‖ₑ := by gcongr
        simpa using hc.trans hmul
      have h4 : (ρ ∘L A).nuclearENorm.toReal ≤ ρ.nuclearENorm.toReal * ‖A‖ := by
        calc (ρ ∘L A).nuclearENorm.toReal
            ≤ (ρ.nuclearENorm * ‖A‖ₑ).toReal :=
              ENNReal.toReal_mono (ENNReal.mul_ne_top hρ_nucl.ne eNorm_lt_top.ne) h3
          _ = ρ.nuclearENorm.toReal * ‖A‖ := by rw [ENNReal.toReal_mul, toReal_eNorm]
      exact (h1.trans h2).trans h4

private lemma integral_eq_integral_mul_of_measureReal_eq {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} [IsFiniteMeasure μ] {w : X → ℝ} (hw : Integrable w ν)
    (hw0 : ∀ x, 0 ≤ w x) (hμ : ∀ Δ, MeasurableSet Δ → μ.real Δ = ∫ x in Δ, w x ∂ν)
    {f : X → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    ∫ x, f x ∂μ = ∫ x, f x * w x ∂ν := by
  let s : ℕ → SimpleFunc X ℝ := SimpleFunc.approxOn f hf Set.univ 0 (Set.mem_univ 0)
  have h_eq_simple : ∀ g : SimpleFunc X ℝ, ∫ x, g x ∂μ = ∫ x, g x * w x ∂ν := by
    intro g
    rw [g.integral_eq_sum g.integrable_of_isFiniteMeasure]
    have hdecomp : (fun x ↦ g x * w x) =
        fun x ↦ ∑ y ∈ g.range, (⇑g ⁻¹' {y}).indicator (fun z ↦ y * w z) x := by
      ext x
      rw [Finset.sum_eq_single (g x)]
      · simp
      · intro y _ hy; rw [Set.indicator_of_notMem]; simp [Ne.symm hy]
      · intro hmem; exact absurd (SimpleFunc.mem_range_self g x) hmem
    have hint_y : ∀ y ∈ g.range,
        Integrable ((⇑g ⁻¹' {y}).indicator (fun z ↦ y * w z)) ν := fun y _ ↦
      (hw.const_mul y).indicator (g.measurableSet_preimage {y})
    rw [hdecomp, integral_finsetSum _ hint_y]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [integral_indicator (g.measurableSet_preimage {y}), integral_const_mul,
      hμ (⇑g ⁻¹' {y}) (g.measurableSet_preimage {y}), smul_eq_mul, mul_comm]
  have hs_bound : ∀ n x, |s n x| ≤ 2 * C := fun n x ↦ by
    have h1 := SimpleFunc.norm_approxOn_zero_le hf (Set.mem_univ (0 : ℝ)) x n
    have h2 : |f x| ≤ C := hC x
    simp only [Real.norm_eq_abs] at h1
    linarith
  have h_tend_L : Tendsto (fun n ↦ ∫ x, s n x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ 2 * C)
      (fun n ↦ (s n).aestronglyMeasurable) (integrable_const _)
      (fun n ↦ Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hs_bound n x)
      (Eventually.of_forall fun x ↦ SimpleFunc.tendsto_approxOn hf (Set.mem_univ 0) (by simp))
  have h_tend_R : Tendsto (fun n ↦ ∫ x, s n x * w x ∂ν) atTop (𝓝 (∫ x, f x * w x ∂ν)) :=
    tendsto_integral_of_dominated_convergence (fun x ↦ (2 * C) * w x)
      (fun n ↦ (s n).aestronglyMeasurable.mul hw.aestronglyMeasurable) (hw.const_mul (2 * C))
      (fun n ↦ Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw0 x)]
        exact mul_le_mul_of_nonneg_right (hs_bound n x) (hw0 x))
      (Eventually.of_forall fun x ↦
        (SimpleFunc.tendsto_approxOn hf (Set.mem_univ 0) (by simp)).mul_const (w x))
  have heq : (fun n ↦ ∫ x, s n x ∂μ) = fun n ↦ ∫ x, s n x * w x ∂ν :=
    funext fun n ↦ h_eq_simple (s n)
  rw [heq] at h_tend_L
  exact tendsto_nhds_unique h_tend_L h_tend_R

/-- Operator expectation identity `∫ f dμ_ρ^F = Re Tr(ρ A_f)` realizing `A_f = ∫ f dF`
(Section 2.2, line 308) for the Holevo probability measure induced by `integralQuantPOVM`. -/
theorem integral_holevoMeasure_integralQuantPOVM {X 𝕜 H : Type*} [MeasurableSpace X] [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    [NormedSpace ℝ H] [IsScalarTower ℝ 𝕜 H]
    {M : X → (H →L[𝕜] H)} {ν : Measure X} (hM : Integrable M ν)
    (hpos : ∀ x, (M x).IsPositive) (h1 : ∫ x, M x ∂ν = 1)
    {ρ : H →L[𝕜] H} (hρ : IsDensityOperator ρ)
    {f : X → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    ∫ x, f x ∂(holevoMeasure hρ (integralQuantPOVM_isNormalizedPOVM hM hpos h1)) =
      RCLike.re (ρ ∘L integralQuantOp M ν fun x ↦ (f x : 𝕜)).operatorTrace := by
  let hF := integralQuantPOVM_isNormalizedPOVM hM hpos h1
  let μ := holevoMeasure hρ hF
  have : IsProbabilityMeasure μ := isProbabilityMeasure_holevoMeasure hρ hF
  let L := holevoTraceCLM hρ
  have hμ_eq : ∀ Δ, MeasurableSet Δ → μ.real Δ = ∫ x in Δ, L (M x) ∂ν := by
    intro Δ hΔ
    change (holevoMeasure hρ hF).real Δ = ∫ x in Δ, L (M x) ∂ν
    rw [holevoMeasure_real_apply hρ hF hΔ, integralQuantPOVM_def]
    exact (L.integral_comp_comm hM.integrableOn).symm
  have hint_fM : Integrable (fun x ↦ (f x : 𝕜) • M x) ν := by
    have hmf : Measurable fun x ↦ (f x : 𝕜) := RCLike.continuous_ofReal.measurable.comp hf
    refine (hM.norm.const_mul C).mono' (hmf.aestronglyMeasurable.smul hM.aestronglyMeasurable) ?_
    filter_upwards with x
    rw [norm_smul, RCLike.norm_ofReal]
    exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg (M x))
  rw [integral_eq_integral_mul_of_measureReal_eq (L.integrable_comp hM)
    (fun x ↦ holevo_nonneg hρ (hpos x)) hμ_eq hf hC]
  have h_fun : (fun x ↦ f x * L (M x)) = fun x ↦ L ((f x : 𝕜) • M x) := by
    ext x
    have hsm : (f x : 𝕜) • M x = f x • M x := by ext v; simp
    rw [hsm, map_smul, smul_eq_mul]
  change ∫ x, f x * L (M x) ∂ν = L (integralQuantOp M ν fun x ↦ (f x : 𝕜))
  rw [h_fun, L.integral_comp_comm hint_fM, integralQuantOp_def]

/-- Finite-dimensional matrix expectation identity `∫ f d(holevoEquiv F_M ρ) = Re Tr(ρ A_f)`
realizing `A_f = ∫ f dF` (Section 2.2, line 308) for `integralQuantMatrixPOVM`. -/
theorem integralQuantMatrix_holevoEquiv {X m 𝕜 : Type*} [MeasurableSpace X] [RCLike 𝕜]
    [Fintype m] [DecidableEq m] {M : X → Matrix m m 𝕜} {ν : Measure X}
    (hM : ∀ i j, Integrable (fun x ↦ M x i j) ν) (hpos : ∀ x, (M x).PosSemidef)
    (h1 : integralQuantMatrix M ν (fun _ ↦ 1) = 1)
    (ρ : {A : Matrix m m 𝕜 // A.IsDensityMatrix})
    {f : X → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    ∫ x, f x ∂((holevoEquiv ⟨integralQuantMatrixPOVM M ν,
        integralQuantMatrixPOVM_isMatrixPOVM hM hpos h1,
        fun _ hΔ ↦ integralQuantMatrixPOVM_apply_not_measurable M ν hΔ⟩).1 ρ) =
      RCLike.re (ρ.1 * integralQuantMatrix M ν f).trace := by
  let F : {G : Set X → Matrix m m 𝕜 // IsMatrixPOVM G ∧ ∀ Δ, ¬ MeasurableSet Δ → G Δ = 0} :=
    ⟨integralQuantMatrixPOVM M ν, integralQuantMatrixPOVM_isMatrixPOVM hM hpos h1,
      fun _ hΔ ↦ integralQuantMatrixPOVM_apply_not_measurable M ν hΔ⟩
  let μ := (holevoEquiv F).1 ρ
  have : IsProbabilityMeasure μ := (holevoEquiv F).2.isProbabilityMeasure ρ
  let w : X → ℝ := fun x ↦ RCLike.re (ρ.1 * M x).trace
  have hw_int : Integrable w ν := by
    have htr : (fun x ↦ (ρ.1 * M x).trace) = fun x ↦ ∑ i : m, ∑ j : m, ρ.1 i j * M x j i := by
      ext x; simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    have hint_c : Integrable (fun x ↦ (ρ.1 * M x).trace) ν := by
      rw [htr]
      exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
        (hM j i).const_mul _
    exact RCLike.reCLM.integrable_comp hint_c
  have hμ_eq : ∀ Δ, MeasurableSet Δ → μ.real Δ = ∫ x in Δ, w x ∂ν := by
    intro Δ hΔ
    have h_ind : ∀ i j,
        Integrable (fun x ↦ ((Δ.indicator (1 : X → ℝ) x : ℝ) : 𝕜) * M x i j) ν := by
      intro i j
      rw [show (fun x ↦ ((Δ.indicator (1 : X → ℝ) x : ℝ) : 𝕜) * M x i j) =
          Δ.indicator (fun x ↦ M x i j) by ext x; by_cases hx : x ∈ Δ <;> simp [hx]]
      exact (hM i j).indicator hΔ
    change ((holevoEquiv F).1 ρ).real Δ = ∫ x in Δ, w x ∂ν
    rw [holevoEquiv_apply_real F ρ hΔ]
    change RCLike.re (ρ.1 * integralQuantMatrixPOVM M ν Δ).trace = ∫ x in Δ, w x ∂ν
    rw [integralQuantMatrixPOVM_apply M ν hΔ, integralQuantMatrix_re_trace_mul ρ.1 h_ind,
      ← integral_indicator hΔ]
    congr 1; ext x; by_cases hx : x ∈ Δ <;> simp [hx, w]
  have hint_fM : ∀ i j, Integrable (fun x ↦ (f x : 𝕜) * M x i j) ν := fun i j ↦ by
    have hmf : Measurable fun x ↦ (f x : 𝕜) := RCLike.continuous_ofReal.measurable.comp hf
    refine ((hM i j).norm.const_mul C).mono'
      (hmf.aestronglyMeasurable.mul (hM i j).aestronglyMeasurable) ?_
    filter_upwards with x
    rw [norm_mul, RCLike.norm_ofReal]
    exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg (M x i j))
  rw [integral_eq_integral_mul_of_measureReal_eq hw_int
    (fun x ↦ posSemidef_re_trace_mul_nonneg ρ.2.posSemidef (hpos x)) hμ_eq hf hC,
    integralQuantMatrix_re_trace_mul ρ.1 hint_fM]

end HolevoExpectation

end Papers.arxiv_2111_11501
