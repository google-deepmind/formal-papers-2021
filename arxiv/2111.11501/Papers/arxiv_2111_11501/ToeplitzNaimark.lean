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

public import PaperLib.Analysis.IntegralOperator.Multiplier
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Papers.arxiv_2111_11501.CircleMeasure
public import Papers.arxiv_2111_11501.CircleQuantization

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Toeplitz Quantization and Naimark Dilations on `L²(S¹, dφ/π)`

This module formalizes the pure-state and mixed-state Toeplitz–Naimark realizations from
Section 3.2 of Beneduci, Frion, and Gazeau, *Quantum Description of Angles in the Plane*
(`arXiv:2111.11501v2`), under standard Lean axioms.

## Main declarations

- `naimarkPureIso`, `naimarkPureIso_mulOp_eq_circleQuant`: pure-state (`r = 1`) isometric
  embedding `V : ℝ² →ₗᵢ[ℝ] L²(S¹, dφ/π)` satisfying `V* M_f V = circleQuant 1 φ₀ f`
  (`Eq. MfV5`).
- `prodL2DiagOp`, `naimarkMixedMulOp`, `naimarkMixedIso`, `naimarkMixedIso_mulOp_eq_circleQuant`:
  doubled-space (`L² ⊕₂ L²`) Toeplitz realization `W* (M_f ⊕ M_f) W = circleQuant r φ₀ f` for
  all `0 ≤ r ≤ 1`.
- `naimarkMixedIso_pvm_dilation`: explicit Naimark PVM dilation on `L²(circleMeasure) ⊕₂
  L²(circleMeasure)` for the POVM `circleQuantPOVM r φ₀`.

## Source correspondence

`QuantumAnglesPlane.tex` (`arXiv:2111.11501v2`), Section 3.2,
Eq. `\eqref{MfV5}` and Naimark extension theorems.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal InnerProductSpace Matrix RealInnerProductSpace Topology

namespace Papers.arxiv_2111_11501

section ToeplitzAndNaimark

private lemma fin2_eq (i : Fin 2) : i = 0 ∨ i = 1 := by omega

lemma inner_mulOp_circleL2 (f : Lp ℝ ∞ circleMeasure) {g₁ g₂ : ℝ → ℝ}
    (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) :
    ⟪circleL2 hg₁, Lp.mulOp f (circleL2 hg₂)⟫_ℝ =
      ∫ φ, f φ * (g₁ φ * g₂ φ) ∂circleMeasure := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [circleL2_coeFn hg₁, circleL2_coeFn hg₂,
    Lp.coeFn_mulOp f (circleL2 hg₂)] with φ h1 h2 hmul
  rw [hmul, h1, smul_eq_mul, h2, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial,
    RCLike.re_to_real]
  ring

lemma mulOp_adjoint_eq_self (f : Lp ℝ ∞ circleMeasure) :
    (Lp.mulOp (E := ℝ) (p := (2 : ℝ≥0∞)) f).adjoint = Lp.mulOp f := by
  rw [← ContinuousLinearMap.isSelfAdjoint_iff', ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u v
  simp only [ContinuousLinearMap.coe_coe, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_mulOp f u, Lp.coeFn_mulOp f v] with φ hu hv
  rw [hu, hv, smul_eq_mul, smul_eq_mul, real_inner_eq_re_inner, real_inner_eq_re_inner,
    RCLike.inner_apply, RCLike.inner_apply, conj_trivial, conj_trivial, RCLike.re_to_real,
    RCLike.re_to_real]
  ring

private lemma inner_mulOp_left (f : Lp ℝ ∞ circleMeasure) (u v : Lp ℝ 2 circleMeasure) :
    ⟪Lp.mulOp f u, v⟫_ℝ = ⟪u, Lp.mulOp f v⟫_ℝ := by
  rw [← ContinuousLinearMap.adjoint_inner_right (Lp.mulOp (E := ℝ) (p := (2 : ℝ≥0∞)) f),
    mulOp_adjoint_eq_self]

lemma inner_adjoint_mulOp_iso {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂]
    [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (V : H₁ →ₗᵢ[ℝ] H₂) (T : H₂ →L[ℝ] H₂) (x y : H₁) :
    ⟪x, (V.toContinuousLinearMap.adjoint ∘L T ∘L V.toContinuousLinearMap) y⟫_ℝ =
      ⟪V x, T (V y)⟫_ℝ := by
  simp [ContinuousLinearMap.adjoint_inner_right]

/-- Pure-state Naimark isometric embedding `V : ℝ² →ₗᵢ[ℝ] L²(S¹, dφ/π)` mapping
`|0⟩ ↦ cos(φ + φ₀)` and `|π/2⟩ ↦ sin(φ + φ₀)` (`r = 1`). -/
noncomputable def naimarkPureIso (φ₀ : ℝ) :
    EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] Lp ℝ 2 circleMeasure where
  toFun x :=
    x 0 • circleL2 (g := fun φ ↦ Real.cos (φ + φ₀)) (by fun_prop) +
      x 1 • circleL2 (g := fun φ ↦ Real.sin (φ + φ₀)) (by fun_prop)
  map_add' x y := by simp [add_smul]; abel
  map_smul' c x := by simp [smul_add, smul_smul]
  norm_map' x := by
    change ‖x 0 • circleL2 (g := fun φ ↦ Real.cos (φ + φ₀)) (by fun_prop) +
        x 1 • circleL2 (g := fun φ ↦ Real.sin (φ + φ₀)) (by fun_prop)‖ = ‖x‖
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg x)).mp ?_
    rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      inner_circleL2_eq, inner_circleL2_eq, inner_circleL2_eq, inner_circleL2_eq]
    have hcc := integral_circleMeasure_cos_mul_cos (a := 1) (b := 1) (by decide) (by decide) φ₀ φ₀
    have hss := integral_circleMeasure_sin_mul_sin (a := 1) (b := 1) (by decide) (by decide) φ₀ φ₀
    have hcs := integral_circleMeasure_cos_mul_sin (a := 1) (b := 1) (by decide) (by decide) φ₀ φ₀
    have hsc : ∫ φ, Real.sin (φ + φ₀) * Real.cos (φ + φ₀) ∂circleMeasure =
        ∫ φ, Real.cos ((1 : ℕ) * φ + φ₀) * Real.sin ((1 : ℕ) * φ + φ₀) ∂circleMeasure := by
      congr 1; ext φ; simp [mul_comm]
    simp only [↓reduceIte, sub_self, Real.cos_zero] at hcc hss
    simp only [↓reduceIte, sub_self, Real.sin_zero, neg_zero] at hcs
    rw [show (fun φ ↦ Real.cos (φ + φ₀) * Real.cos (φ + φ₀)) =
        fun φ ↦ Real.cos ((1 : ℕ) * φ + φ₀) * Real.cos ((1 : ℕ) * φ + φ₀) by ext φ; simp,
      show (fun φ ↦ Real.sin (φ + φ₀) * Real.sin (φ + φ₀)) =
        fun φ ↦ Real.sin ((1 : ℕ) * φ + φ₀) * Real.sin ((1 : ℕ) * φ + φ₀) by ext φ; simp,
      show (fun φ ↦ Real.cos (φ + φ₀) * Real.sin (φ + φ₀)) =
        fun φ ↦ Real.cos ((1 : ℕ) * φ + φ₀) * Real.sin ((1 : ℕ) * φ + φ₀) by ext φ; simp,
      hsc, hcc, hss, hcs]
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]; ring

lemma naimarkPureIso_apply (φ₀ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    naimarkPureIso φ₀ x =
      x 0 • circleL2 (g := fun φ ↦ Real.cos (φ + φ₀)) (by fun_prop) +
        x 1 • circleL2 (g := fun φ ↦ Real.sin (φ + φ₀)) (by fun_prop) := by rfl

lemma inner_naimarkPureIso_mulOp (φ₀ : ℝ) (f : Lp ℝ ∞ circleMeasure)
    (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪naimarkPureIso φ₀ x, Lp.mulOp f (naimarkPureIso φ₀ y)⟫_ℝ =
      ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) (circleQuant 1 φ₀ f) y⟫_ℝ := by
  rw [naimarkPureIso_apply, naimarkPureIso_apply]
  simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, inner_mulOp_circleL2]
  have hc00 : circleQuant 1 φ₀ f 0 0 =
      ∫ φ, f φ * (Real.cos (φ + φ₀) * Real.cos (φ + φ₀)) ∂circleMeasure := by
    simp only [circleQuant_def, integralQuantMatrix_apply, RCLike.ofReal_real_eq_id, id_eq,
      mixedState_one_left, pureProj_apply, pureKet_zero_idx]
  have hc01 : circleQuant 1 φ₀ f 0 1 =
      ∫ φ, f φ * (Real.cos (φ + φ₀) * Real.sin (φ + φ₀)) ∂circleMeasure := by
    simp only [circleQuant_def, integralQuantMatrix_apply, RCLike.ofReal_real_eq_id, id_eq,
      mixedState_one_left, pureProj_apply, pureKet_zero_idx, pureKet_one_idx]
  have hc10 : circleQuant 1 φ₀ f 1 0 =
      ∫ φ, f φ * (Real.sin (φ + φ₀) * Real.cos (φ + φ₀)) ∂circleMeasure := by
    simp only [circleQuant_def, integralQuantMatrix_apply, RCLike.ofReal_real_eq_id, id_eq,
      mixedState_one_left, pureProj_apply, pureKet_zero_idx, pureKet_one_idx]
  have hc11 : circleQuant 1 φ₀ f 1 1 =
      ∫ φ, f φ * (Real.sin (φ + φ₀) * Real.sin (φ + φ₀)) ∂circleMeasure := by
    simp only [circleQuant_def, integralQuantMatrix_apply, RCLike.ofReal_real_eq_id, id_eq,
      mixedState_one_left, pureProj_apply, pureKet_one_idx]
  rw [← hc00, ← hc01, ← hc10, ← hc11, Matrix.inner_toEuclideanCLM]
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring

/-- Pure-state Toeplitz–Naimark realization (`r = 1`, Eq. `MfV5`):
for every `f : Lp ℝ ∞ circleMeasure`, `V* M_f V = circleQuant 1 φ₀ f`. -/
theorem naimarkPureIso_mulOp_eq_circleQuant (φ₀ : ℝ) (f : Lp ℝ ∞ circleMeasure) :
    (naimarkPureIso φ₀).toContinuousLinearMap.adjoint ∘L Lp.mulOp f ∘L
      (naimarkPureIso φ₀).toContinuousLinearMap =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (circleQuant 1 φ₀ f) := by
  ext1 x
  apply ext_inner_left ℝ
  intro w
  calc ⟪w, ((naimarkPureIso φ₀).toContinuousLinearMap.adjoint ∘L Lp.mulOp f ∘L
        (naimarkPureIso φ₀).toContinuousLinearMap) x⟫_ℝ
      = ⟪naimarkPureIso φ₀ w, Lp.mulOp f (naimarkPureIso φ₀ x)⟫_ℝ :=
        inner_adjoint_mulOp_iso (naimarkPureIso φ₀) (Lp.mulOp f) w x
    _ = ⟪w, Matrix.toEuclideanCLM (𝕜 := ℝ) (circleQuant 1 φ₀ f) x⟫_ℝ :=
        inner_naimarkPureIso_mulOp φ₀ f w x

/-- Diagonal continuous linear operator `T₁ ⊕ T₂` on `WithLp 2 (E × F)`. -/
noncomputable def prodL2DiagOp {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    (T₁ : E →L[𝕜] E) (T₂ : F →L[𝕜] F) : WithLp 2 (E × F) →L[𝕜] WithLp 2 (E × F) :=
  (WithLp.prodContinuousLinearEquiv 2 𝕜 E F).symm.toContinuousLinearMap ∘L
    T₁.prodMap T₂ ∘L (WithLp.prodContinuousLinearEquiv 2 𝕜 E F).toContinuousLinearMap

@[simp]
theorem prodL2DiagOp_apply {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    (T₁ : E →L[𝕜] E) (T₂ : F →L[𝕜] F) (x : WithLp 2 (E × F)) :
    prodL2DiagOp T₁ T₂ x = WithLp.toLp 2 (T₁ (WithLp.ofLp x).1, T₂ (WithLp.ofLp x).2) := by
  rfl

/-- Diagonal multiplication operator `M_f ⊕ M_f` on `L²(circleMeasure) ⊕₂ L²(circleMeasure)`. -/
noncomputable def naimarkMixedMulOp (f : Lp ℝ ∞ circleMeasure) :
    WithLp 2 (Lp ℝ 2 circleMeasure × Lp ℝ 2 circleMeasure) →L[ℝ]
      WithLp 2 (Lp ℝ 2 circleMeasure × Lp ℝ 2 circleMeasure) :=
  prodL2DiagOp (Lp.mulOp f) (Lp.mulOp f)

/-- Mixed-state Naimark isometric embedding `W : ℝ² →ₗᵢ[ℝ] L² ⊕₂ L²` for `0 ≤ r ≤ 1`:
`W x = (√((1 + r)/2) V_{φ₀} x, √((1 - r)/2) V_{φ₀ + π/2} x)`. -/
noncomputable def naimarkMixedIso (r φ₀ : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ]
      WithLp 2 (Lp ℝ 2 circleMeasure × Lp ℝ 2 circleMeasure) where
  toFun x :=
    WithLp.toLp 2
      (Real.sqrt ((1 + r) / 2) • naimarkPureIso φ₀ x,
        Real.sqrt ((1 - r) / 2) • naimarkPureIso (φ₀ + Real.pi / 2) x)
  map_add' x y := by
    apply (WithLp.equiv 2 _).injective
    refine Prod.ext ?_ ?_ <;> simp [map_add, smul_add]
  map_smul' c x := by
    apply (WithLp.equiv 2 _).injective
    refine Prod.ext ?_ ?_
    · simp only [WithLp.equiv_apply, RingHom.id_apply, WithLp.ofLp_smul,
        Prod.smul_fst, map_smul]
      rw [smul_comm]
    · simp only [WithLp.equiv_apply, RingHom.id_apply, WithLp.ofLp_smul,
        Prod.smul_snd, map_smul]
      rw [smul_comm]
  norm_map' x := by
    change ‖WithLp.toLp 2
        (Real.sqrt ((1 + r) / 2) • naimarkPureIso φ₀ x,
          Real.sqrt ((1 - r) / 2) • naimarkPureIso (φ₀ + Real.pi / 2) x)‖ = ‖x‖
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg x)).mp ?_
    rw [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply, WithLp.ofLp_toLp,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, norm_smul, norm_smul,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _),
      (naimarkPureIso _).norm_map, (naimarkPureIso _).norm_map, mul_pow, mul_pow,
      Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
    ring

lemma naimarkMixedIso_apply (r φ₀ : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (x : EuclideanSpace ℝ (Fin 2)) :
    naimarkMixedIso r φ₀ hr0 hr1 x =
      WithLp.toLp 2
        (Real.sqrt ((1 + r) / 2) • naimarkPureIso φ₀ x,
          Real.sqrt ((1 - r) / 2) • naimarkPureIso (φ₀ + Real.pi / 2) x) := by rfl

/-- Mixed-state Toeplitz–Naimark realization for all `0 ≤ r ≤ 1` and `f : Lp ℝ ∞ circleMeasure`:
`W* (M_f ⊕ M_f) W = circleQuant r φ₀ f`. -/
theorem naimarkMixedIso_mulOp_eq_circleQuant {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (φ₀ : ℝ)
    (f : Lp ℝ ∞ circleMeasure) :
    (naimarkMixedIso r φ₀ hr0 hr1).toContinuousLinearMap.adjoint ∘L naimarkMixedMulOp f ∘L
      (naimarkMixedIso r φ₀ hr0 hr1).toContinuousLinearMap =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (circleQuant r φ₀ f) := by
  ext1 x
  apply ext_inner_left ℝ
  intro w
  rw [inner_adjoint_mulOp_iso]
  rw [naimarkMixedIso_apply, naimarkMixedIso_apply]
  dsimp only [naimarkMixedMulOp]
  rw [prodL2DiagOp_apply, WithLp.prod_inner_apply]
  have hsqrt1 : Real.sqrt ((1 + r) / 2) * Real.sqrt ((1 + r) / 2) = (1 + r) / 2 :=
    Real.mul_self_sqrt (by linarith)
  have hsqrt2 : Real.sqrt ((1 - r) / 2) * Real.sqrt ((1 - r) / 2) = (1 - r) / 2 :=
    Real.mul_self_sqrt (by linarith)
  simp only [map_smul, real_inner_smul_left, real_inner_smul_right,
    inner_naimarkPureIso_mulOp, ← mul_assoc, hsqrt1, hsqrt2]
  have hdec : circleQuant r φ₀ f =
      ((1 + r) / 2) • circleQuant 1 φ₀ f + ((1 - r) / 2) • circleQuant 1 (φ₀ + Real.pi / 2) f := by
    ext i j
    simp only [circleQuant_def, integralQuantMatrix_apply, RCLike.ofReal_real_eq_id, id_eq,
      mixedState_one_left, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    simp only [mixedState_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have hcont : ∀ θ : ℝ, Continuous fun φ : ℝ ↦ pureProj (φ + θ) i j := fun θ ↦ by
      rcases fin2_eq i with rfl | rfl <;> rcases fin2_eq j with rfl | rfl <;>
        simp only [pureProj_apply, pureKet_zero_idx, pureKet_one_idx] <;> fun_prop
    have hmul1 : ∀ a b : ℝ, |a| ≤ 1 → |b| ≤ 1 → |a| * |b| ≤ 1 := fun a b ha hb ↦ by
      nlinarith [abs_nonneg a, abs_nonneg b]
    have hle1 : ∀ θ φ : ℝ, |pureProj (φ + θ) i j| ≤ 1 := fun θ φ ↦ by
      rcases fin2_eq i with rfl | rfl <;> rcases fin2_eq j with rfl | rfl <;>
        simp only [pureProj_apply, pureKet_zero_idx, pureKet_one_idx, abs_mul]
      · exact hmul1 _ _ (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
      · exact hmul1 _ _ (Real.abs_cos_le_one _) (Real.abs_sin_le_one _)
      · exact hmul1 _ _ (Real.abs_sin_le_one _) (Real.abs_cos_le_one _)
      · exact hmul1 _ _ (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
    have hint_p : ∀ (c θ : ℝ),
        Integrable (fun φ ↦ c * ((f : ℝ → ℝ) φ * pureProj (φ + θ) i j)) circleMeasure := by
      intro c θ
      have hf_int : Integrable (f : ℝ → ℝ) circleMeasure := (Lp.memLp f).integrable le_top
      refine (hf_int.norm.const_mul |c|).mono'
        ((hf_int.aestronglyMeasurable.mul (hcont θ).aestronglyMeasurable).const_mul c) ?_
      refine Eventually.of_forall fun φ ↦ ?_
      rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg c)
      exact mul_le_of_le_one_right (abs_nonneg _) (hle1 θ φ)
    have h1 := hint_p ((1 + r) / 2) φ₀
    have h2 := hint_p ((1 - r) / 2) (φ₀ + Real.pi / 2)
    have hsplit : (fun φ ↦ f φ * (((1 + r) / 2) * pureProj (φ + φ₀) i j +
        ((1 - r) / 2) * pureProj (φ + φ₀ + Real.pi / 2) i j)) =
        fun φ ↦ ((1 + r) / 2) * (f φ * pureProj (φ + φ₀) i j) +
          ((1 - r) / 2) * (f φ * pureProj (φ + (φ₀ + Real.pi / 2)) i j) := by
      ext φ; rw [add_assoc φ φ₀]; ring
    rw [hsplit, integral_add h1 h2, integral_const_mul, integral_const_mul]
  rw [hdec, map_add, map_smul, map_smul]
  simp only [add_apply, smul_apply, inner_add_right, real_inner_smul_right]


/-- Explicit Naimark PVM dilation on `L²(circleMeasure) ⊕₂ L²(circleMeasure)` for the POVM
`circleQuantPOVM r φ₀` (`0 ≤ r ≤ 1`): the diagonal spectral projection family
`Δ ↦ naimarkMixedMulOp (indicatorConstLp ∞ hΔ ... 1)` is a PVM whose compression by
`naimarkMixedIso r φ₀` equals `circleQuantPOVM r φ₀ Δ`. -/
theorem naimarkMixedIso_pvm_dilation {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (φ₀ : ℝ) :
    let P : Set ℝ →
        WithLp 2 (Lp ℝ 2 circleMeasure × Lp ℝ 2 circleMeasure) →L[ℝ]
        WithLp 2 (Lp ℝ 2 circleMeasure × Lp ℝ 2 circleMeasure) :=
      fun Δ ↦ by
        classical
        exact if hΔ : MeasurableSet Δ then
          naimarkMixedMulOp (indicatorConstLp ∞ hΔ (measure_ne_top circleMeasure Δ) (1 : ℝ))
        else 0
    IsPVM P ∧
      ∀ Δ, MeasurableSet Δ →
        (naimarkMixedIso r φ₀ hr0 hr1).toContinuousLinearMap.adjoint ∘L P Δ ∘L
          (naimarkMixedIso r φ₀ hr0 hr1).toContinuousLinearMap =
          Matrix.toEuclideanCLM (𝕜 := ℝ) (circleQuantPOVM r φ₀ Δ) := by
  classical
  intro P
  have hP_proj : ∀ Δ (hΔ : MeasurableSet Δ),
      IsIdempotentElem (P Δ) ∧ IsSelfAdjoint (P Δ) := by
    intro Δ hΔ
    have hPΔ : P Δ = naimarkMixedMulOp
        (indicatorConstLp ∞ hΔ (measure_ne_top circleMeasure Δ) (1 : ℝ)) := by
      dsimp only [P]; rw [dite_eq_left hΔ]
    rw [hPΔ]
    set χ := indicatorConstLp ∞ hΔ (measure_ne_top circleMeasure Δ) (1 : ℝ)
    have hχ_idem : χ * χ = χ := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_mul χ χ, indicatorConstLp_coeFn (p := ∞) (hs := hΔ)
        (hμs := measure_ne_top circleMeasure Δ) (c := (1 : ℝ))] with φ hmul hχ
      rw [hmul, Pi.mul_apply, hχ]
      by_cases hmem : φ ∈ Δ <;> simp [hmem]
    have hidem : IsIdempotentElem (naimarkMixedMulOp χ) := by
      rw [IsIdempotentElem, ContinuousLinearMap.mul_def]
      ext1 z
      apply (WithLp.equiv 2 _).injective
      refine Prod.ext ?_ ?_ <;>
        · simp only [WithLp.equiv_apply, naimarkMixedMulOp, ContinuousLinearMap.comp_apply,
            prodL2DiagOp_apply]
          rw [← ContinuousLinearMap.comp_apply, Lp.mulOp_comp_mulOp, hχ_idem]
    have hsa : IsSelfAdjoint (naimarkMixedMulOp χ) := by
      rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
      intro u v
      simp only [ContinuousLinearMap.coe_coe, naimarkMixedMulOp, prodL2DiagOp_apply,
        WithLp.prod_inner_apply]
      rw [inner_mulOp_left, inner_mulOp_left]
    exact ⟨hidem, hsa⟩
  have hP_pos : ∀ Δ, MeasurableSet Δ → (P Δ).IsPositive := by
    intro Δ hΔ
    rcases hP_proj Δ hΔ with ⟨hidem, hsa⟩
    refine ContinuousLinearMap.isPositive_def'.mpr ⟨hsa, fun u ↦ ?_⟩
    have hinner : ⟪P Δ u, u⟫_ℝ = ‖P Δ u‖ ^ 2 := by
      have hid : P Δ (P Δ u) = P Δ u := by
        simpa [ContinuousLinearMap.mul_def] using congrArg (· u) hidem.eq
      have hsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hsa
      calc ⟪P Δ u, u⟫_ℝ
          = ⟪P Δ (P Δ u), u⟫_ℝ := by rw [hid]
        _ = ⟪P Δ u, P Δ u⟫_ℝ := hsym (P Δ u) u
        _ = ‖P Δ u‖ ^ 2 := real_inner_self_eq_norm_sq _
    simp [ContinuousLinearMap.reApplyInnerSelf_apply, hinner]
  have hP_univ : P Set.univ = 1 := by
    have hP1 : P Set.univ = naimarkMixedMulOp (indicatorConstLp ∞ MeasurableSet.univ
        (measure_ne_top circleMeasure Set.univ) (1 : ℝ)) := by
      dsimp only [P]; rw [dite_eq_left MeasurableSet.univ]
    rw [hP1]
    have hχ1 : indicatorConstLp ∞ MeasurableSet.univ
        (measure_ne_top circleMeasure Set.univ) (1 : ℝ) = 1 := by
      apply Lp.ext
      filter_upwards [indicatorConstLp_coeFn (p := ∞) (hs := MeasurableSet.univ)
        (hμs := measure_ne_top circleMeasure Set.univ) (c := (1 : ℝ)),
        Lp.coeFn_one (E := ℝ) (μ := circleMeasure)] with φ h1 h2
      rw [h1, h2]; simp
    rw [hχ1]
    ext1 z
    apply (WithLp.equiv 2 _).injective
    refine Prod.ext ?_ ?_ <;>
      · dsimp only [WithLp.equiv_apply, naimarkMixedMulOp]
        rw [prodL2DiagOp_apply, WithLp.ofLp_toLp]
        simp [Lp.mulOp_one]
  have hP_sum : ∀ (Δ : ℕ → Set ℝ), (∀ n, MeasurableSet (Δ n)) → Pairwise (Disjoint on Δ) →
      HasSum (fun n ↦ ContinuousLinearMapWOT.ofCLM (P (Δ n)))
        (ContinuousLinearMapWOT.ofCLM (P (⋃ n, Δ n))) := by
    intro Δ hΔ hdisj
    rw [wot_hasSum_iff_inner]
    intro u v
    have hcomp : ∀ S (hS : MeasurableSet S) (a b : Lp ℝ 2 circleMeasure),
        ⟪a, Lp.mulOp (indicatorConstLp ∞ hS (measure_ne_top circleMeasure S) (1 : ℝ)) b⟫_ℝ =
          ∫ φ in S, (a : ℝ → ℝ) φ * (b : ℝ → ℝ) φ ∂circleMeasure := by
      intro S hS a b
      rw [MeasureTheory.L2.inner_def, ← integral_indicator hS]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_mulOp
          (indicatorConstLp ∞ hS (measure_ne_top circleMeasure S) (1 : ℝ)) b,
        indicatorConstLp_coeFn (p := ∞) (hs := hS) (hμs := measure_ne_top circleMeasure S)
          (c := (1 : ℝ))] with φ hmul hχ
      rw [hmul, hχ, smul_eq_mul, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial,
        RCLike.re_to_real]
      by_cases hmem : φ ∈ S <;> simp [hmem, mul_comm]
    have hprod_int : ∀ a b : Lp ℝ 2 circleMeasure,
        Integrable (fun φ ↦ (a : ℝ → ℝ) φ * (b : ℝ → ℝ) φ) circleMeasure := fun a b ↦
      (Lp.memLp a).integrable_mul (Lp.memLp b)
    have hs1 := hasSum_integral_iUnion hΔ hdisj
      (hprod_int (WithLp.ofLp u).1 (WithLp.ofLp v).1).integrableOn
    have hs2 := hasSum_integral_iUnion hΔ hdisj
      (hprod_int (WithLp.ofLp u).2 (WithLp.ofLp v).2).integrableOn
    have hs_all := hs1.add hs2
    have hfn : ∀ n, ⟪u, P (Δ n) v⟫_ℝ =
        (∫ φ in Δ n, (WithLp.ofLp u).1 φ * (WithLp.ofLp v).1 φ ∂circleMeasure) +
          (∫ φ in Δ n, (WithLp.ofLp u).2 φ * (WithLp.ofLp v).2 φ ∂circleMeasure) := by
      intro n
      dsimp only [P]
      rw [dite_eq_left (hΔ n)]
      simp only [naimarkMixedMulOp, prodL2DiagOp_apply, WithLp.prod_inner_apply]
      rw [hcomp _ (hΔ n), hcomp _ (hΔ n)]
    have hlim : ⟪u, P (⋃ n, Δ n) v⟫_ℝ =
        (∫ φ in ⋃ n, Δ n, (WithLp.ofLp u).1 φ * (WithLp.ofLp v).1 φ ∂circleMeasure) +
          (∫ φ in ⋃ n, Δ n, (WithLp.ofLp u).2 φ * (WithLp.ofLp v).2 φ ∂circleMeasure) := by
      dsimp only [P]
      rw [dite_eq_left (MeasurableSet.iUnion hΔ)]
      simp only [naimarkMixedMulOp, prodL2DiagOp_apply, WithLp.prod_inner_apply]
      rw [hcomp _ (MeasurableSet.iUnion hΔ), hcomp _ (MeasurableSet.iUnion hΔ)]
    simp_rw [hfn, hlim]
    exact hs_all
  rw [isPVM_iff, isNormalizedPOVM_iff]
  refine ⟨⟨⟨hP_pos, hP_univ, hP_sum⟩, fun Δ hΔ ↦ (hP_proj Δ hΔ).1⟩, fun Δ hΔ ↦ ?_⟩
  dsimp only [P]
  rw [dite_eq_left hΔ, naimarkMixedIso_mulOp_eq_circleQuant hr0 hr1 φ₀]
  congr 1
  ext i j
  simp only [circleQuantPOVM_apply, integralQuantMatrixPOVM_apply _ _ hΔ,
    circleQuant_def, integralQuantMatrix_apply]
  refine integral_congr_ae ?_
  filter_upwards [indicatorConstLp_coeFn (p := ∞) (hs := hΔ)
    (hμs := measure_ne_top circleMeasure Δ) (c := (1 : ℝ))] with φ hχ
  rw [hχ]
  by_cases hmem : φ ∈ Δ <;> simp [hmem]

end ToeplitzAndNaimark

end Papers.arxiv_2111_11501
