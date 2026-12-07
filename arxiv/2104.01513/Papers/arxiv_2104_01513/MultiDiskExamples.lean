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

public import Papers.arxiv_2104_01513.Defs
public import Papers.arxiv_2104_01513.Examples

import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Papers.arxiv_2104_01513.BlowUpTheorem
import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary

/-!
# Connected Unit-Disk Separation Witness for Remark 1 and Flow Non-Vacuity

This module constructs an explicit anisotropic rescaling `v_ε = (v₀, ε v₁, ε v₂)` of the smooth
Hopf-type bubble `bubbleNegSob` in `H¹₀(B₁(0); ℝ³)` on the connected unit disk
`unitDisk2D = B₁(0) ⊆ ℝ²` to prove the remaining direction of Remark 1
(`remark_2_1_unitDisk_initial_not_implies_huang` and `remark_2_1_initial_not_implies_huang`):
the subcritical energy condition `E(u₀) < (λ₁ / 6) ‖u₀‖₂²` does not imply the blow-up criterion
`E(u₀) < 4π / (3 H₀²)` of Huang–Tan–Wang (2011). It also constructs an explicit nonzero global
regular solution `u(t, x) = (e^{-2t} sin(x₀) sin(x₁), 0, 0)` on the connected open square
`(0, π)² ⊆ ℝ²` to establish unconditional non-vacuity of `IsRegularHSurfaceFlow`
(`isRegularHSurfaceFlow_nonvacuous`).

## Main declarations

* `Papers.arxiv_2104_01513.remark_2_1_unitDisk_initial_not_implies_huang`: unit-disk witness for
  Remark 1 (subcritical energy vs. Huang–Tan–Wang).
* `Papers.arxiv_2104_01513.remark_2_1_initial_not_implies_huang`: connected-domain existential
  witness for Remark 1 (subcritical energy vs. Huang–Tan–Wang).
* `Papers.arxiv_2104_01513.isRegularHSurfaceFlow_nonvacuous`: unconditional nonzero global regular
  solution witness for `IsRegularHSurfaceFlow` on `(0, π)²`.
-/

public section

noncomputable section

namespace Papers.arxiv_2104_01513

open Bornology Filter InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal Gradient InnerProductSpace Topology

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

/-! ### 1. Anisotropically Rescaled Bubble on the Unit Disk -/

private def scaleYZCLM (ε : ℝ) : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  ((EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).smulRight
    (EuclideanSpace.single (0 : Fin 3) (1 : ℝ) : EuclideanSpace ℝ (Fin 3))) +
  ((ε • (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)).smulRight
    (EuclideanSpace.single (1 : Fin 3) (1 : ℝ) : EuclideanSpace ℝ (Fin 3))) +
  ((ε • (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)).smulRight
    (EuclideanSpace.single (2 : Fin 3) (1 : ℝ) : EuclideanSpace ℝ (Fin 3)))

private lemma scaleYZCLM_apply (ε : ℝ) (v : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    scaleYZCLM ε v i = if i = 0 then v 0 else ε * v i := by
  fin_cases i <;> simp [scaleYZCLM]

private lemma inner_scaleYZCLM_vec3Cross (ε : ℝ) (a b c : EuclideanSpace ℝ (Fin 3)) :
    ⟪scaleYZCLM ε a, vec3Cross (scaleYZCLM ε b) (scaleYZCLM ε c)⟫_ℝ =
      ε ^ 2 * ⟪a, vec3Cross b c⟫_ℝ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_three,
    vec3Cross_apply, cross_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    scaleYZCLM_apply]
  norm_num
  ring

private def scaleYZBubble (ε : ℝ) : H10Vec3 unitDisk2D :=
  WithLp.toLp 2 (fun i : Fin 3 ↦ if i = 0 then bubbleNegSob 0 else ε • bubbleNegSob i)

private lemma scaleYZBubble_ae (ε : ℝ) (i : Fin 3) :
    (TauCeti.W1p.value (scaleYZBubble ε i : TauCeti.W1p volume unitDisk2D 2) :
      EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict unitDisk2D]
      fun x ↦ scaleYZCLM ε (bubbleNeg x) i := by
  fin_cases i
  · simpa [scaleYZBubble, scaleYZCLM_apply] using bubbleNegSob_ae 0
  · have hv : TauCeti.W1p.value ((ε • bubbleNegSob 1 : TauCeti.W1p0 volume unitDisk2D 2) :
        TauCeti.W1p volume unitDisk2D 2) =
        ε • TauCeti.W1p.value (bubbleNegSob 1 : TauCeti.W1p volume unitDisk2D 2) := by
      change TauCeti.W1p.value (ε • (bubbleNegSob 1 : TauCeti.W1p volume unitDisk2D 2)) = _
      rw [← TauCeti.W1p.valueL_apply, map_smul, TauCeti.W1p.valueL_apply]
    filter_upwards [Lp.coeFn_smul ε
        (TauCeti.W1p.value (bubbleNegSob 1 : TauCeti.W1p volume unitDisk2D 2)),
      bubbleNegSob_ae 1] with x hx hneg
    simpa [scaleYZBubble, scaleYZCLM_apply, hv, smul_eq_mul, hneg] using hx
  · have hv : TauCeti.W1p.value ((ε • bubbleNegSob 2 : TauCeti.W1p0 volume unitDisk2D 2) :
        TauCeti.W1p volume unitDisk2D 2) =
        ε • TauCeti.W1p.value (bubbleNegSob 2 : TauCeti.W1p volume unitDisk2D 2) := by
      change TauCeti.W1p.value (ε • (bubbleNegSob 2 : TauCeti.W1p volume unitDisk2D 2)) = _
      rw [← TauCeti.W1p.valueL_apply, map_smul, TauCeti.W1p.valueL_apply]
    filter_upwards [Lp.coeFn_smul ε
        (TauCeti.W1p.value (bubbleNegSob 2 : TauCeti.W1p volume unitDisk2D 2)),
      bubbleNegSob_ae 2] with x hx hneg
    simpa [scaleYZBubble, scaleYZCLM_apply, hv, smul_eq_mul, hneg] using hx

private lemma l2NormSq_scaleYZBubble (ε : ℝ) :
    l2NormSq (scaleYZBubble ε) =
      ‖TauCeti.W1p.value (bubbleNegSob 0 : TauCeti.W1p volume unitDisk2D 2)‖ ^ 2 +
        ε ^ 2 * (‖TauCeti.W1p.value (bubbleNegSob 1 : TauCeti.W1p volume unitDisk2D 2)‖ ^ 2 +
          ‖TauCeti.W1p.value (bubbleNegSob 2 : TauCeti.W1p volume unitDisk2D 2)‖ ^ 2) := by
  rw [l2NormSq_def, Fin.sum_univ_three]
  have hsmul (j : Fin 3) :
      ‖TauCeti.W1p.value ((ε • bubbleNegSob j : TauCeti.W1p0 volume unitDisk2D 2) :
        TauCeti.W1p volume unitDisk2D 2)‖ ^ 2 =
        ε ^ 2 * ‖TauCeti.W1p.value (bubbleNegSob j : TauCeti.W1p volume unitDisk2D 2)‖ ^ 2 := by
    change ‖TauCeti.W1p.value (ε • (bubbleNegSob j : TauCeti.W1p volume unitDisk2D 2))‖ ^ 2 = _
    rw [← TauCeti.W1p.valueL_apply, map_smul, TauCeti.W1p.valueL_apply,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  simp only [scaleYZBubble, WithLp.ofLp_toLp, Fin.isValue, ↓reduceIte, one_ne_zero, Fin.reduceEq,
    hsmul]
  ring

private lemma dirichletNormSq_scaleYZBubble (ε : ℝ) :
    dirichletNormSq (scaleYZBubble ε) =
      ‖TauCeti.W1p.gradient (bubbleNegSob 0 : TauCeti.W1p volume unitDisk2D 2)‖ ^ 2 +
        ε ^ 2 * (‖TauCeti.W1p.gradient (bubbleNegSob 1 : TauCeti.W1p volume unitDisk2D 2)‖ ^ 2 +
          ‖TauCeti.W1p.gradient (bubbleNegSob 2 : TauCeti.W1p volume unitDisk2D 2)‖ ^ 2) := by
  rw [dirichletNormSq_def, Fin.sum_univ_three]
  have hsmul (j : Fin 3) :
      ‖TauCeti.W1p.gradient ((ε • bubbleNegSob j : TauCeti.W1p0 volume unitDisk2D 2) :
        TauCeti.W1p volume unitDisk2D 2)‖ ^ 2 =
        ε ^ 2 * ‖TauCeti.W1p.gradient (bubbleNegSob j : TauCeti.W1p volume unitDisk2D 2)‖ ^ 2 := by
    change ‖TauCeti.W1p.gradient (ε • (bubbleNegSob j : TauCeti.W1p volume unitDisk2D 2))‖ ^ 2 = _
    rw [← TauCeti.W1p.gradientL_apply, map_smul, TauCeti.W1p.gradientL_apply,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  simp only [scaleYZBubble, WithLp.ofLp_toLp, Fin.isValue, ↓reduceIte, one_ne_zero, Fin.reduceEq,
    hsmul]
  ring

private lemma tripleVolumeIntegral_scaleYZBubble (ε : ℝ) :
    tripleVolumeIntegral (scaleYZBubble ε) = ε ^ 2 * tripleVolumeIntegral bubbleNegSob := by
  let w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) := fun x ↦ scaleYZCLM ε (bubbleNeg x)
  have hw_cd : ContDiff ℝ 2 w := (scaleYZCLM ε).contDiff.comp contDiff_bubbleNeg
  have hw_fd (x : EuclideanSpace ℝ (Fin 2)) :
      fderiv ℝ w x = (scaleYZCLM ε).comp (fderiv ℝ bubbleNeg x) :=
    ((scaleYZCLM ε).hasFDerivAt.comp x
      (contDiff_bubbleNeg.differentiable (by decide) x).hasFDerivAt).fderiv
  have hpx (x : EuclideanSpace ℝ (Fin 2)) :
      partialX w x = scaleYZCLM ε (partialX bubbleNeg x) := by
    simp [partialX_def, hw_fd x]
  have hpy (x : EuclideanSpace ℝ (Fin 2)) :
      partialY w x = scaleYZCLM ε (partialY bubbleNeg x) := by
    simp [partialY_def, hw_fd x]
  have hw_bd : ∃ M : ℝ, ∀ x ∈ (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2))), ‖w x‖ ≤ M := by
    obtain ⟨M, hM⟩ := unitDisk2D_isBounded.isCompact_closure.exists_bound_of_continuousOn
      hw_cd.continuous.continuousOn
    exact ⟨M, fun x hx ↦ hM x (subset_closure hx)⟩
  have hb_bd : ∃ M : ℝ, ∀ x ∈ (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2))),
      ‖bubbleNeg x‖ ≤ M := by
    obtain ⟨M, hM⟩ := unitDisk2D_isBounded.isCompact_closure.exists_bound_of_continuousOn
      contDiff_bubbleNeg.continuous.continuousOn
    exact ⟨M, fun x hx ↦ hM x (subset_closure hx)⟩
  rw [tripleVolumeIntegral_eq_setIntegral_of_contDiffOn (hw_cd.contDiffOn.of_le one_le_two)
      hw_bd (scaleYZBubble_ae ε),
    tripleVolumeIntegral_eq_setIntegral_of_contDiffOn
      (contDiff_bubbleNeg.contDiffOn.of_le one_le_two) hb_bd bubbleNegSob_ae,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_ball fun x _ ↦ ?_
  rw [hpx x, hpy x]
  exact inner_scaleYZCLM_vec3Cross ε (bubbleNeg x) (partialX bubbleNeg x) (partialY bubbleNeg x)

/-! ### 2. Remark 1: Subcritical Energy Does Not Imply [Huang] -/

private lemma exists_anisotropic_scale_params {lam1 M₀ D₀ D₁₂ V : ℝ}
    (hlam1 : 0 < lam1) (hM₀ : 0 < M₀) (hD₀ : 0 < D₀) (hD₁₂ : 0 ≤ D₁₂) (hV : 0 < V)
    (hpoinc : lam1 * M₀ ≤ D₀) :
    ∃ ε s : ℝ, 0 < ε ∧ 0 < s ∧
      (1 / 2 : ℝ) * (s ^ 2 * (D₀ + ε ^ 2 * D₁₂)) + (2 * 1 / 3 : ℝ) * (s ^ 3 * -(ε ^ 2 * V)) <
        (lam1 / 6) * (s ^ 2 * M₀) ∧
      4 * Real.pi / 3 <
        (1 / 2 : ℝ) * (s ^ 2 * (D₀ + ε ^ 2 * D₁₂)) + (2 * 1 / 3 : ℝ) * (s ^ 3 * -(ε ^ 2 * V)) := by
  obtain ⟨α, hα_eq⟩ : ∃ α : ℝ, α = (lam1 * M₀) / (4 * D₀) := ⟨_, rfl⟩
  have hα_pos : 0 < α := by rw [hα_eq]; positivity
  have hα_le : α ≤ 1 / 4 := by
    rw [hα_eq, div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨θ, hθ_eq⟩ : ∃ θ : ℝ, θ = 1 - α := ⟨_, rfl⟩
  have hθ_ge : 3 / 4 ≤ θ := by linarith
  have hθ_pos : 0 < θ := by linarith
  obtain ⟨C_E, hCE_eq⟩ : ∃ C_E : ℝ, C_E = (9 / 32 : ℝ) * α * (3 / 4) ^ 2 * D₀ ^ 3 / V ^ 2 :=
    ⟨_, rfl⟩
  have hC_E : 0 < C_E := by rw [hCE_eq]; positivity
  obtain ⟨bound, hbound_eq⟩ : ∃ bound : ℝ,
      bound = min ((1 / 4 : ℝ) * D₀ / (D₁₂ + 1)) (C_E / (4 * Real.pi / 3 + 1)) := ⟨_, rfl⟩
  have hbound : 0 < bound := by rw [hbound_eq]; exact lt_min (by positivity) (by positivity)
  obtain ⟨ε, hε_eq⟩ : ∃ ε : ℝ, ε = min (1 / 2 : ℝ) (bound / 2) := ⟨_, rfl⟩
  have hε_pos : 0 < ε := by rw [hε_eq]; exact lt_min (by norm_num) (by positivity)
  have hε_le_half : ε ≤ 1 / 2 := by rw [hε_eq]; exact min_le_left _ _
  have hε_lt_bound : ε < bound := by
    rw [hε_eq]
    exact (min_le_right _ _).trans_lt (half_lt_self hbound)
  have hε2_le_ε : ε ^ 2 ≤ ε := by nlinarith
  have hε4_le_ε : ε ^ 4 ≤ ε := by nlinarith [sq_nonneg ε]
  have hε2_D₁₂ : ε ^ 2 * D₁₂ ≤ (1 / 4 : ℝ) * D₀ := by
    have h1 : ε ^ 2 ≤ (1 / 4 : ℝ) * D₀ / (D₁₂ + 1) := by
      have hb : bound ≤ (1 / 4 : ℝ) * D₀ / (D₁₂ + 1) := by rw [hbound_eq]; exact min_le_left _ _
      exact hε2_le_ε.trans (hε_lt_bound.le.trans hb)
    have h2 : ε ^ 2 * (D₁₂ + 1) ≤ (1 / 4 : ℝ) * D₀ := (le_div_iff₀ (by positivity)).1 h1
    nlinarith [sq_nonneg ε]
  have hε4_CE : 4 * Real.pi / 3 < C_E / ε ^ 4 := by
    have h1 : ε ^ 4 < C_E / (4 * Real.pi / 3 + 1) := by
      have hb : bound ≤ C_E / (4 * Real.pi / 3 + 1) := by rw [hbound_eq]; exact min_le_right _ _
      exact hε4_le_ε.trans_lt (hε_lt_bound.trans_le hb)
    have h2 : ε ^ 4 * (4 * Real.pi / 3 + 1) < C_E := (lt_div_iff₀ (by positivity)).1 h1
    have h3 : 4 * Real.pi / 3 + 1 < C_E / ε ^ 4 := (lt_div_iff₀' (by positivity)).2 h2
    linarith
  obtain ⟨Dε, hDε_eq⟩ : ∃ Dε : ℝ, Dε = D₀ + ε ^ 2 * D₁₂ := ⟨_, rfl⟩
  have hDε_ge : D₀ ≤ Dε := by rw [hDε_eq]; nlinarith [sq_nonneg ε]
  have hDε_le : Dε ≤ (5 / 4 : ℝ) * D₀ := by rw [hDε_eq]; linarith
  have hDε_pos : 0 < Dε := hD₀.trans_le hDε_ge
  obtain ⟨Vε, hVε_eq⟩ : ∃ Vε : ℝ, Vε = ε ^ 2 * V := ⟨_, rfl⟩
  have hVε_pos : 0 < Vε := by rw [hVε_eq]; positivity
  obtain ⟨s, hs_eq⟩ : ∃ s : ℝ, s = θ * (3 * Dε / (4 * Vε)) := ⟨_, rfl⟩
  have hs_pos : 0 < s := by rw [hs_eq]; positivity
  have hE_eq : (1 / 2 : ℝ) * (s ^ 2 * Dε) + (2 * 1 / 3 : ℝ) * (s ^ 3 * -Vε) =
      s ^ 2 * (α * Dε / 2) := by
    have hs_mul : (2 / 3 : ℝ) * s * Vε = θ * Dε / 2 := by
      rw [hs_eq]
      field_simp [hVε_pos.ne']
      ring
    calc (1 / 2 : ℝ) * (s ^ 2 * Dε) + (2 * 1 / 3 : ℝ) * (s ^ 3 * -Vε)
        = s ^ 2 * ((1 / 2 : ℝ) * Dε - ((2 / 3 : ℝ) * s * Vε)) := by ring
      _ = s ^ 2 * ((1 / 2 : ℝ) * Dε - (θ * Dε / 2)) := by rw [hs_mul]
      _ = s ^ 2 * (α * Dε / 2) := by rw [hθ_eq]; ring
  refine ⟨ε, s, hε_pos, hs_pos, ?_, ?_⟩
  · rw [← hDε_eq, ← hVε_eq, hE_eq]
    have hcoeff : α * Dε / 2 ≤ (5 / 32 : ℝ) * (lam1 * M₀) := by
      have h1 : α * Dε / 2 ≤ α * ((5 / 4 : ℝ) * D₀) / 2 := by nlinarith [hα_pos]
      have h2 : α * ((5 / 4 : ℝ) * D₀) / 2 = (5 / 32 : ℝ) * (lam1 * M₀) := by
        rw [hα_eq]; field_simp [hD₀.ne']; ring
      linarith
    have hstep1 : s ^ 2 * (α * Dε / 2) ≤ s ^ 2 * ((5 / 32 : ℝ) * (lam1 * M₀)) :=
      mul_le_mul_of_nonneg_left hcoeff (sq_nonneg s)
    have hstep2 : s ^ 2 * ((5 / 32 : ℝ) * (lam1 * M₀)) < s ^ 2 * ((lam1 / 6) * M₀) := by
      have hs2 : 0 < s ^ 2 := sq_pos_of_pos hs_pos
      have hlm : 0 < lam1 * M₀ := mul_pos hlam1 hM₀
      nlinarith
    linarith
  · rw [← hDε_eq, ← hVε_eq, hE_eq]
    have hE_val : s ^ 2 * (α * Dε / 2) =
        (9 / 32 : ℝ) * α * θ ^ 2 * Dε ^ 3 / (ε ^ 4 * V ^ 2) := by
      rw [hs_eq, hVε_eq]
      field_simp [hε_pos.ne', hV.ne']
      ring
    have hC_le : C_E / ε ^ 4 ≤ s ^ 2 * (α * Dε / 2) := by
      rw [hE_val, hCE_eq]
      have hnum : (9 / 32 : ℝ) * α * (3 / 4) ^ 2 * D₀ ^ 3 ≤
          (9 / 32 : ℝ) * α * θ ^ 2 * Dε ^ 3 := by
        have hθ2 : (3 / 4 : ℝ) ^ 2 ≤ θ ^ 2 := pow_le_pow_left₀ (by norm_num) hθ_ge 2
        have hD3 : D₀ ^ 3 ≤ Dε ^ 3 := pow_le_pow_left₀ hD₀.le hDε_ge 3
        have hmul : (3 / 4 : ℝ) ^ 2 * D₀ ^ 3 ≤ θ ^ 2 * Dε ^ 3 :=
          mul_le_mul hθ2 hD3 (by positivity) (by positivity)
        have hc : 0 ≤ (9 / 32 : ℝ) * α := by positivity
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hmul hc
      have hdiv : ((9 / 32 : ℝ) * α * (3 / 4) ^ 2 * D₀ ^ 3 / V ^ 2) / ε ^ 4 =
          ((9 / 32 : ℝ) * α * (3 / 4) ^ 2 * D₀ ^ 3) / (ε ^ 4 * V ^ 2) := by ring
      rw [hdiv]
      exact div_le_div_of_nonneg_right hnum (by positivity)
    exact hε4_CE.trans_le hC_le

/-- **Remark 1 (subcritical energy vs [Huang] on the unit disk)**: on `Ω = B₁(0) ⊆ ℝ²` with
`H₀ = 1 ≠ 0`, there exists `u₀ ∈ H¹₀(B₁(0); ℝ³) \ {0}` satisfying
`E(u₀) < (λ₁ / 6) ‖u₀‖₂²` ((2.4)), yet failing `E(u₀) < 4π / (3 H₀²)` (and hence
failing the joint blow-up condition of Huang–Tan–Wang (2011)). -/
theorem remark_2_1_unitDisk_initial_not_implies_huang :
    ∃ u₀ : H10Vec3 unitDisk2D,
      u₀ ≠ 0 ∧
      potentialEnergy 1 u₀ < (firstDirichletEigenvalue2D unitDisk2D / 6) * l2NormSq u₀ ∧
      ¬ (potentialEnergy 1 u₀ < 4 * Real.pi / (3 * (1 : ℝ) ^ 2) ∧
        (0 ≤ potentialEnergy 1 u₀ → 4 * Real.pi / |(1 : ℝ)| ^ 3 < |tripleVolumeIntegral u₀|)) := by
  have hlam1 : 0 < firstDirichletEigenvalue2D unitDisk2D :=
    firstDirichletEigenvalue2D_pos unitDisk2D_isBounded unitDisk2D_nonempty
  have hM₀ : 0 < ‖TauCeti.W1p.value (bubbleNegSob 0 : TauCeti.W1p volume unitDisk2D 2)‖ ^ 2 :=
    norm_value_bubbleNegSob_zero_pos
  have hD₁₂ : 0 ≤ ‖TauCeti.W1p.gradient (bubbleNegSob 1 : TauCeti.W1p volume unitDisk2D 2)‖ ^ 2 +
      ‖TauCeti.W1p.gradient (bubbleNegSob 2 : TauCeti.W1p volume unitDisk2D 2)‖ ^ 2 := by positivity
  have hV : 0 < -tripleVolumeIntegral bubbleNegSob := by
    linarith [tripleVolumeIntegral_bubbleNegSob_neg]
  have hpoinc : firstDirichletEigenvalue2D unitDisk2D *
        ‖TauCeti.W1p.value (bubbleNegSob 0 : TauCeti.W1p volume unitDisk2D 2)‖ ^ 2 ≤
      ‖TauCeti.W1p.gradient (bubbleNegSob 0 : TauCeti.W1p volume unitDisk2D 2)‖ ^ 2 :=
    firstDirichletEigenvalue2D_mul_norm_value_sq_le unitDisk2D_isBounded (bubbleNegSob 0)
  have hD₀ : 0 < ‖TauCeti.W1p.gradient (bubbleNegSob 0 : TauCeti.W1p volume unitDisk2D 2)‖ ^ 2 :=
    (mul_pos hlam1 hM₀).trans_le hpoinc
  obtain ⟨ε, s, _, _, hE_lt, hE_gt⟩ :=
    exists_anisotropic_scale_params hlam1 hM₀ hD₀ hD₁₂ hV hpoinc
  let u₀ : H10Vec3 unitDisk2D := s • scaleYZBubble ε
  have hE_eq : potentialEnergy 1 u₀ =
      (1 / 2 : ℝ) * (s ^ 2 *
        (‖TauCeti.W1p.gradient (bubbleNegSob 0 : TauCeti.W1p volume unitDisk2D 2)‖ ^ 2 +
          ε ^ 2 * (‖TauCeti.W1p.gradient (bubbleNegSob 1 : TauCeti.W1p volume unitDisk2D 2)‖ ^ 2 +
            ‖TauCeti.W1p.gradient (bubbleNegSob 2 : TauCeti.W1p volume unitDisk2D 2)‖ ^ 2))) +
        (2 * 1 / 3 : ℝ) * (s ^ 3 * -(ε ^ 2 * (-tripleVolumeIntegral bubbleNegSob))) := by
    dsimp only [u₀]
    rw [potentialEnergy_def, dirichletNormSq_smul, tripleVolumeIntegral_smul,
      dirichletNormSq_scaleYZBubble, tripleVolumeIntegral_scaleYZBubble]
    ring
  have hL_ge :
      s ^ 2 * ‖TauCeti.W1p.value (bubbleNegSob 0 : TauCeti.W1p volume unitDisk2D 2)‖ ^ 2 ≤
        l2NormSq u₀ := by
    dsimp only [u₀]
    rw [l2NormSq_smul, l2NormSq_scaleYZBubble]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (sq_nonneg s)
  have hinit : potentialEnergy 1 u₀ <
      (firstDirichletEigenvalue2D unitDisk2D / 6) * l2NormSq u₀ := by
    have h1 : (firstDirichletEigenvalue2D unitDisk2D / 6) *
        (s ^ 2 * ‖TauCeti.W1p.value (bubbleNegSob 0 : TauCeti.W1p volume unitDisk2D 2)‖ ^ 2) ≤
        (firstDirichletEigenvalue2D unitDisk2D / 6) * l2NormSq u₀ :=
      mul_le_mul_of_nonneg_left hL_ge (by positivity)
    linarith [hE_eq, hE_lt, h1]
  have hnot : ¬ (potentialEnergy 1 u₀ < 4 * Real.pi / (3 * (1 : ℝ) ^ 2) ∧
      (0 ≤ potentialEnergy 1 u₀ → 4 * Real.pi / |(1 : ℝ)| ^ 3 < |tripleVolumeIntegral u₀|)) := by
    rintro ⟨hlt, _⟩
    have hpi : 4 * Real.pi / (3 * (1 : ℝ) ^ 2) = 4 * Real.pi / 3 := by ring
    linarith [hE_eq, hE_gt, hlt, hpi]
  exact ⟨u₀, (ne_zero_of_init unitDisk2D_isBounded hinit).2, hinit, hnot⟩

/-- **Remark 1 (subcritical energy vs [Huang])**: there exist a bounded nonempty connected open
domain `Ω ⊆ ℝ²`, `H₀ ≠ 0`, and `u₀ ∈ H¹₀(Ω; ℝ³) \ {0}` satisfying
`E(u₀) < (λ₁ / 6) ‖u₀‖₂²` ((2.4)), yet failing `E(u₀) < 4π / (3 H₀²)` (and hence
failing the joint blow-up condition of Huang–Tan–Wang (2011)). -/
theorem remark_2_1_initial_not_implies_huang :
    ∃ (Omega : Opens (EuclideanSpace ℝ (Fin 2)))
      (_hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 2))))
      (_hOmega_ne : (Omega : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
      (_hOmega_conn : IsConnected (Omega : Set (EuclideanSpace ℝ (Fin 2))))
      (H₀ : ℝ) (u₀ : H10Vec3 Omega),
      H₀ ≠ 0 ∧ u₀ ≠ 0 ∧
      potentialEnergy H₀ u₀ < (firstDirichletEigenvalue2D Omega / 6) * l2NormSq u₀ ∧
      ¬ (potentialEnergy H₀ u₀ < 4 * Real.pi / (3 * H₀ ^ 2) ∧
        (0 ≤ potentialEnergy H₀ u₀ → 4 * Real.pi / |H₀| ^ 3 < |tripleVolumeIntegral u₀|)) := by
  obtain ⟨u₀, hu₀_ne, hinit, hnot⟩ := remark_2_1_unitDisk_initial_not_implies_huang
  have hconn : IsConnected (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2))) :=
    ((convex_ball (0 : EuclideanSpace ℝ (Fin 2)) 1).isPathConnected
      unitDisk2D_nonempty).isConnected
  exact ⟨unitDisk2D, unitDisk2D_isBounded, unitDisk2D_nonempty, hconn, 1, u₀,
    one_ne_zero, hu₀_ne, hinit, hnot⟩

/-! ### 3. Unconditional Non-Vacuity Witness for `IsRegularHSurfaceFlow` -/

private def openSquare2D : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨{x | x 0 ∈ Ioo (0 : ℝ) Real.pi ∧ x 1 ∈ Ioo (0 : ℝ) Real.pi},
    (isOpen_Ioo.preimage (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
      (isOpen_Ioo.preimage (EuclideanSpace.proj (1 : Fin 2)).continuous)⟩

private lemma openSquare2D_isBounded :
    Bornology.IsBounded (openSquare2D : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨2 * Real.pi, fun x hx ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have h0sq : x 0 ^ 2 ≤ Real.pi ^ 2 := by nlinarith [hx.1.1, hx.1.2]
  have h1sq : x 1 ^ 2 ≤ Real.pi ^ 2 := by nlinarith [hx.2.1, hx.2.2]
  have hsq : ‖x‖ ^ 2 ≤ (2 * Real.pi) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    nlinarith [Real.pi_pos]
  exact le_of_sq_le_sq hsq (by positivity)

private lemma openSquare2D_nonempty :
    (openSquare2D : Set (EuclideanSpace ℝ (Fin 2))).Nonempty :=
  ⟨WithLp.toLp 2 ![Real.pi / 2, Real.pi / 2],
    ⟨by simp [Real.pi_pos], by simp; linarith [Real.pi_pos]⟩,
    ⟨by simp [Real.pi_pos], by simp; linarith [Real.pi_pos]⟩⟩

private lemma openSquare2D_isConnected :
    IsConnected (openSquare2D : Set (EuclideanSpace ℝ (Fin 2))) := by
  have hc0 : Convex ℝ ((EuclideanSpace.proj (0 : Fin 2) :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).toLinearMap ⁻¹' Ioo 0 Real.pi) :=
    (convex_Ioo 0 Real.pi).linear_preimage _
  have hc1 : Convex ℝ ((EuclideanSpace.proj (1 : Fin 2) :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).toLinearMap ⁻¹' Ioo 0 Real.pi) :=
    (convex_Ioo 0 Real.pi).linear_preimage _
  exact ((hc0.inter hc1).isPathConnected openSquare2D_nonempty).isConnected

private def sinMode2D (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sin (x 0) * Real.sin (x 1)

private lemma contDiff_sinMode2D : ContDiff ℝ 2 sinMode2D :=
  (Real.contDiff_sin.comp
      (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff).mul
    (Real.contDiff_sin.comp
      (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff)

private lemma sinMode2D_eq_zero_of_mem_frontier {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ frontier (openSquare2D : Set (EuclideanSpace ℝ (Fin 2)))) :
    sinMode2D x = 0 := by
  have hcl_sub : closure (openSquare2D : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      {y | y 0 ∈ Icc 0 Real.pi ∧ y 1 ∈ Icc 0 Real.pi} := by
    refine closure_minimal
      (fun y hy ↦ ⟨Ioo_subset_Icc_self hy.1, Ioo_subset_Icc_self hy.2⟩) ?_
    exact (isClosed_Icc.preimage (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
      (isClosed_Icc.preimage (EuclideanSpace.proj (1 : Fin 2)).continuous)
  have hcl := hcl_sub hx.1
  have hnot : x ∉ (openSquare2D : Set (EuclideanSpace ℝ (Fin 2))) := by
    have hmem := hx.2
    rwa [openSquare2D.isOpen.interior_eq] at hmem
  dsimp only [sinMode2D]
  by_cases h0 : x 0 ∈ Ioo 0 Real.pi
  · have h1 : x 1 ∉ Ioo 0 Real.pi := fun h1 ↦ hnot ⟨h0, h1⟩
    have h1eq : x 1 = 0 ∨ x 1 = Real.pi := by
      rcases eq_or_lt_of_le hcl.2.1 with h | h
      · exact Or.inl h.symm
      · rcases eq_or_lt_of_le hcl.2.2 with h' | h'
        · exact Or.inr h'
        · exact False.elim (h1 ⟨h, h'⟩)
    rcases h1eq with h | h <;> simp [h]
  · have h0eq : x 0 = 0 ∨ x 0 = Real.pi := by
      rcases eq_or_lt_of_le hcl.1.1 with h | h
      · exact Or.inl h.symm
      · rcases eq_or_lt_of_le hcl.1.2 with h' | h'
        · exact Or.inr h'
        · exact False.elim (h0 ⟨h, h'⟩)
    rcases h0eq with h | h <;> simp [h]

private lemma laplacian_sinMode2D (x : EuclideanSpace ℝ (Fin 2)) :
    Δ sinMode2D x = -2 * sinMode2D x := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hfd (y : EuclideanSpace ℝ (Fin 2)) :
      fderiv ℝ sinMode2D y =
        (Real.cos (p0 y) * Real.sin (p1 y)) • p0 +
          (Real.sin (p0 y) * Real.cos (p1 y)) • p1 := by
    have hd0 : HasFDerivAt (fun z ↦ Real.sin (p0 z)) (Real.cos (p0 y) • p0) y :=
      (Real.hasDerivAt_sin (p0 y)).comp_hasFDerivAt y p0.hasFDerivAt
    have hd1 : HasFDerivAt (fun z ↦ Real.sin (p1 z)) (Real.cos (p1 y) • p1) y :=
      (Real.hasDerivAt_sin (p1 y)).comp_hasFDerivAt y p1.hasFDerivAt
    refine (hd0.mul hd1).fderiv.trans ?_
    ext z
    simp [smul_eq_mul]
    ring
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ sinMode2D) x :=
    ((contDiff_sinMode2D.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero) x
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis sinMode2D b]
  dsimp only
  rw [Fin.sum_univ_two]
  have hterm0 : iteratedFDeriv ℝ 2 sinMode2D x ![b 0, b 0] = -sinMode2D x := by
    rw [iteratedFDeriv_two_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hfn : (fun y ↦ fderiv ℝ sinMode2D y (b 0)) =
        fun y ↦ Real.cos (p0 y) * Real.sin (p1 y) := by
      ext y; rw [hfd y]; simp [b, p0, p1]
    have hd0 : HasFDerivAt (fun z ↦ Real.cos (p0 z)) ((-Real.sin (p0 x)) • p0) x :=
      (Real.hasDerivAt_cos (p0 x)).comp_hasFDerivAt x p0.hasFDerivAt
    have hd1 : HasFDerivAt (fun z ↦ Real.sin (p1 z)) (Real.cos (p1 x) • p1) x :=
      (Real.hasDerivAt_sin (p1 x)).comp_hasFDerivAt x p1.hasFDerivAt
    have hhd : HasFDerivAt (fun y ↦ fderiv ℝ sinMode2D y (b 0))
        (Real.cos (p0 x) • (Real.cos (p1 x) • p1) +
          Real.sin (p1 x) • ((-Real.sin (p0 x)) • p0)) x := by
      rw [hfn]; exact hd0.mul hd1
    have heval : fderiv ℝ (fun y ↦ fderiv ℝ sinMode2D y (b 0)) x =
        (ContinuousLinearMap.apply ℝ ℝ (b 0)).comp (fderiv ℝ (fderiv ℝ sinMode2D) x) :=
      ((ContinuousLinearMap.apply ℝ ℝ (b 0)).hasFDerivAt.comp x hfd_diff.hasFDerivAt).fderiv
    have h1 := congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ ↦ L (b 0))
      (hhd.fderiv.symm.trans heval)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply] at h1
    rw [← h1]
    simp [b, p0, p1, sinMode2D, mul_comm]
  have hterm1 : iteratedFDeriv ℝ 2 sinMode2D x ![b 1, b 1] = -sinMode2D x := by
    rw [iteratedFDeriv_two_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hfn : (fun y ↦ fderiv ℝ sinMode2D y (b 1)) =
        fun y ↦ Real.sin (p0 y) * Real.cos (p1 y) := by
      ext y; rw [hfd y]; simp [b, p0, p1]
    have hd0 : HasFDerivAt (fun z ↦ Real.sin (p0 z)) (Real.cos (p0 x) • p0) x :=
      (Real.hasDerivAt_sin (p0 x)).comp_hasFDerivAt x p0.hasFDerivAt
    have hd1 : HasFDerivAt (fun z ↦ Real.cos (p1 z)) ((-Real.sin (p1 x)) • p1) x :=
      (Real.hasDerivAt_cos (p1 x)).comp_hasFDerivAt x p1.hasFDerivAt
    have hhd : HasFDerivAt (fun y ↦ fderiv ℝ sinMode2D y (b 1))
        (Real.sin (p0 x) • ((-Real.sin (p1 x)) • p1) +
          Real.cos (p1 x) • (Real.cos (p0 x) • p0)) x := by
      rw [hfn]; exact hd0.mul hd1
    have heval : fderiv ℝ (fun y ↦ fderiv ℝ sinMode2D y (b 1)) x =
        (ContinuousLinearMap.apply ℝ ℝ (b 1)).comp (fderiv ℝ (fderiv ℝ sinMode2D) x) :=
      ((ContinuousLinearMap.apply ℝ ℝ (b 1)).hasFDerivAt.comp x hfd_diff.hasFDerivAt).fderiv
    have h1 := congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ ↦ L (b 1))
      (hhd.fderiv.symm.trans heval)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply] at h1
    rw [← h1]
    simp [b, p0, p1, sinMode2D]
  rw [hterm0, hterm1]
  ring

private lemma exists_lift_sinMode2D_vec :
    ∃ u₀ : H10Vec3 openSquare2D,
      u₀ ≠ 0 ∧
      ∀ i : Fin 3,
        (TauCeti.W1p.value (u₀ i : TauCeti.W1p volume openSquare2D 2) :
          EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict openSquare2D]
          fun x ↦ (sinMode2D x • (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))) i := by
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  let w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) := fun x ↦ sinMode2D x • e₀
  let μ := volume.restrict (openSquare2D : Set (EuclideanSpace ℝ (Fin 2)))
  have hOm := openSquare2D.isOpen.measurableSet
  have hbdd := openSquare2D_isBounded
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 hbdd.measure_lt_top.ne
  have hw_cd : ContDiff ℝ 2 w := contDiff_sinMode2D.smul contDiff_const
  have hcomp (i : Fin 3) : ∃ v : TauCeti.W1p0 volume openSquare2D 2,
      (TauCeti.W1p.value (v : TauCeti.W1p volume openSquare2D 2) :
        EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[μ] fun x ↦ w x i := by
    let wi : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ w x i
    have hwi_cd : ContDiff ℝ 2 wi :=
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp hw_cd
    obtain ⟨Sw, hSw⟩ := hbdd.isCompact_closure.exists_bound_of_continuousOn
      hwi_cd.continuous.continuousOn
    obtain ⟨Sdw, hSdw⟩ := hbdd.isCompact_closure.exists_bound_of_continuousOn
      (hwi_cd.continuous_fderiv two_ne_zero).continuousOn
    have hv : MemLp wi 2 μ := by
      refine MemLp.of_bound (hwi_cd.continuous.aestronglyMeasurable.mono_measure
        Measure.restrict_le_self) (max Sw 0) ?_
      filter_upwards [ae_restrict_mem hOm] with x hx
      rw [Real.norm_eq_abs]
      exact (hSw x (subset_closure hx)).trans (le_max_left _ _)
    have hg : MemLp (∇ wi) 2 μ := by
      refine MemLp.of_bound (TauCeti.measurable_gradient wi).aestronglyMeasurable (max Sdw 0) ?_
      filter_upwards [ae_restrict_mem hOm] with x hx
      have hgn : ‖∇ wi x‖ = ‖fderiv ℝ wi x‖ := by simp [gradient]
      rw [hgn]
      exact (hSdw x (subset_closure hx)).trans (le_max_left _ _)
    obtain ⟨U, hUv, _⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn
      (hwi_cd.contDiffOn.of_le one_le_two) hv hg
    refine ⟨⟨U, TauCeti.W1p.mem_w1p0Submodule_of_continuousOn_closure
      ENNReal.ofNat_ne_top hbdd hwi_cd.continuous.continuousOn
      (fun x hx ↦ by
        dsimp only [wi, w]
        rw [sinMode2D_eq_zero_of_mem_frontier hx]
        simp) hUv⟩, hUv⟩
  choose v hv using hcomp
  let u₀ : H10Vec3 openSquare2D := WithLp.toLp 2 v
  have hu₀_ne : u₀ ≠ 0 := by
    intro h0
    have hval0 : (TauCeti.W1p.value (u₀ 0 : TauCeti.W1p volume openSquare2D 2) :
        EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[μ] fun _ ↦ (0 : ℝ) := by
      have hz : TauCeti.W1p.value (u₀ 0 : TauCeti.W1p volume openSquare2D 2) = 0 := by
        rw [h0]
        change TauCeti.W1p.value (0 : TauCeti.W1p volume openSquare2D 2) = 0
        rw [← TauCeti.W1p.valueL_apply, map_zero]
      rw [hz]
      exact Lp.coeFn_zero ℝ 2 μ
    have hφ_ae : (fun x ↦ sinMode2D x) =ᵐ[μ] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hv 0, hval0] with x h1 h2
      have hw0 : w x 0 = sinMode2D x := by simp [w, e₀]
      rw [← hw0, ← h1]
      exact h2
    let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.pi / 2, Real.pi / 2]
    have hc_mem : c ∈ (openSquare2D : Set (EuclideanSpace ℝ (Fin 2))) :=
      ⟨⟨by simp [c, Real.pi_pos], by simp [c]; linarith [Real.pi_pos]⟩,
       ⟨by simp [c, Real.pi_pos], by simp [c]; linarith [Real.pi_pos]⟩⟩
    have hφc : sinMode2D c = 1 := by simp [sinMode2D, c, Real.sin_pi_div_two]
    have hopen : IsOpen ((openSquare2D : Set (EuclideanSpace ℝ (Fin 2))) ∩
        {x | 0 < sinMode2D x}) :=
      openSquare2D.isOpen.inter (isOpen_lt continuous_const contDiff_sinMode2D.continuous)
    have hmem_open : c ∈ (openSquare2D : Set (EuclideanSpace ℝ (Fin 2))) ∩
        {x | 0 < sinMode2D x} :=
      ⟨hc_mem, show 0 < sinMode2D c by rw [hφc]; norm_num⟩
    have hmeas_pos : 0 < μ {x | 0 < sinMode2D x} := by
      calc 0 < volume ((openSquare2D : Set (EuclideanSpace ℝ (Fin 2))) ∩
              {x | 0 < sinMode2D x}) :=
            hopen.measure_pos volume ⟨c, hmem_open⟩
        _ = μ {x | 0 < sinMode2D x} := by
            rw [Measure.restrict_apply
                (isOpen_lt continuous_const contDiff_sinMode2D.continuous).measurableSet,
              Set.inter_comm]
    have hmeas_zero : μ {x | 0 < sinMode2D x} = 0 :=
      measure_mono_null (fun x (hx : 0 < sinMode2D x) ↦ ne_of_gt hx) hφ_ae
    exact hmeas_pos.ne' hmeas_zero
  exact ⟨u₀, hu₀_ne, hv⟩

/-- Unconditional non-vacuity witness for `IsRegularHSurfaceFlow`: on the bounded nonempty
connected open square `(0, π)² ⊆ ℝ²`, the smooth nonzero eigenmode
`u(t, x) = (e^{-2t} sin(x₀) sin(x₁), 0, 0)` solves `u_t = Δ u - 2 H₀ (u_x ∧ u_y)` globally
for every `H₀ ∈ ℝ` and every `T > 0` with nonzero initial datum `u₀ ∈ H¹₀((0, π)²; ℝ³)`.
In particular, `IsRegularHSurfaceFlow` is inhabited by nontrivial solutions and the subcritical
energy assumption `E(u₀) < (λ₁ / 6) ‖u₀‖₂²` in `theorem_main` cannot be omitted. -/
theorem isRegularHSurfaceFlow_nonvacuous :
    ∃ (Omega : Opens (EuclideanSpace ℝ (Fin 2)))
      (_hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 2))))
      (_hOmega_ne : (Omega : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
      (_hOmega_conn : IsConnected (Omega : Set (EuclideanSpace ℝ (Fin 2))))
      (u₀ : H10Vec3 Omega)
      (u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)),
      u₀ ≠ 0 ∧ ∀ (H₀ : ℝ) (T : ℝ), 0 < T → IsRegularHSurfaceFlow H₀ Omega u₀ T u := by
  obtain ⟨u₀, hu₀_ne, hv⟩ := exists_lift_sinMode2D_vec
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  let w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) := fun x ↦ sinMode2D x • e₀
  have hw_cd : ContDiff ℝ 2 w := contDiff_sinMode2D.smul contDiff_const
  let u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) :=
    fun t x ↦ Real.exp (-2 * t) • w x
  refine ⟨openSquare2D, openSquare2D_isBounded, openSquare2D_nonempty, openSquare2D_isConnected,
    u₀, u, hu₀_ne, fun H₀ T hT ↦ ?_⟩
  let uSob : ℝ → H10Vec3 openSquare2D := fun t ↦ Real.exp (-2 * t) • u₀
  let utSob : ℝ → H10Vec3 openSquare2D := fun t ↦ (-2 * Real.exp (-2 * t)) • u₀
  let ut : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) :=
    fun t x ↦ (-2 * Real.exp (-2 * t)) • w x
  have hexp_d (t : ℝ) : HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * s)) (-2 * Real.exp (-2 * t)) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ -2 * s) (-2) t := by
      simpa using (hasDerivAt_id t).const_mul (-2 : ℝ)
    simpa [mul_comm] using hlin.exp
  have huSob_d (t : ℝ) : HasDerivAt uSob (utSob t) t := (hexp_d t).smul_const u₀
  refine ⟨hT, uSob, utSob, ut, ?_, ?_, ?_, ?_⟩
  · simp [uSob]
  · exact (continuous_iff_continuousAt.2 fun t ↦ (huSob_d t).continuousAt).continuousOn
  · intro t _ i
    have hv_smul : TauCeti.W1p.value ((uSob t) i : TauCeti.W1p volume openSquare2D 2) =
        Real.exp (-2 * t) • TauCeti.W1p.value (u₀ i : TauCeti.W1p volume openSquare2D 2) := by
      change TauCeti.W1p.value (Real.exp (-2 * t) •
        (u₀ i : TauCeti.W1p volume openSquare2D 2)) = _
      rw [← TauCeti.W1p.valueL_apply, map_smul, TauCeti.W1p.valueL_apply]
    filter_upwards [Lp.coeFn_smul (Real.exp (-2 * t))
      (TauCeti.W1p.value (u₀ i : TauCeti.W1p volume openSquare2D 2)), hv i] with x hx hvi
    simpa [hv_smul, u, w, e₀, smul_eq_mul, hvi] using hx
  · intro t _
    have hut_cd : ContDiff ℝ 2 (u t) := (contDiff_const (c := Real.exp (-2 * t))).smul hw_cd
    refine ⟨huSob_d t, hut_cd.contDiffOn, fun x _ ↦ ?_⟩
    refine ⟨(hexp_d t).smul_const (w x), ?_⟩
    have hd : DifferentiableAt ℝ (u t) x := (hut_cd.differentiable two_ne_zero) x
    have hcross : vec3Cross (partialX (u t) x) (partialY (u t) x) = 0 := by
      have hzero_comp (j : Fin 3) (hj : j ≠ 0) : (fun y ↦ u t y j) = fun _ ↦ (0 : ℝ) := by
        ext y; simp [u, w, e₀, hj]
      have hpx1 : partialX (u t) x 1 = 0 := by
        rw [partialX_apply hd 1, hzero_comp 1 one_ne_zero]; simp
      have hpx2 : partialX (u t) x 2 = 0 := by
        rw [partialX_apply hd 2, hzero_comp 2 (by decide)]; simp
      have hpy1 : partialY (u t) x 1 = 0 := by
        rw [partialY_apply hd 1, hzero_comp 1 one_ne_zero]; simp
      have hpy2 : partialY (u t) x 2 = 0 := by
        rw [partialY_apply hd 2, hzero_comp 2 (by decide)]; simp
      ext i
      fin_cases i <;> simp [vec3Cross_apply, cross_apply, hpx1, hpx2, hpy1, hpy2]
    have hlap : Δ (u t) x = ut t x := by
      ext i
      rw [laplacian_apply (hut_cd.contDiffAt) i]
      fin_cases i
      · change Δ (fun y ↦ u t y 0) x = ut t x 0
        have hfn : (fun y ↦ u t y 0) = fun y ↦ Real.exp (-2 * t) * sinMode2D y := by
          ext y; simp [u, w, e₀]
        rw [hfn]
        have hsmul : Δ (fun y ↦ Real.exp (-2 * t) • sinMode2D y) x =
            Real.exp (-2 * t) • Δ sinMode2D x := by
          have := (contDiff_sinMode2D.contDiffAt (x := x)).laplacian_CLM_comp_left
            (l := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (Real.exp (-2 * t)))
          simpa [Function.comp_def, smul_eq_mul, mul_comm] using this
        simp only [smul_eq_mul] at hsmul
        rw [hsmul, laplacian_sinMode2D x]
        simp [ut, w, e₀]
        ring
      · change Δ (fun y ↦ u t y 1) x = ut t x 1
        have hfn : (fun y ↦ u t y 1) = fun _ ↦ (0 : ℝ) := by ext y; simp [u, w, e₀]
        rw [hfn]; simp [ut, w, e₀]
      · change Δ (fun y ↦ u t y 2) x = ut t x 2
        have hfn : (fun y ↦ u t y 2) = fun _ ↦ (0 : ℝ) := by ext y; simp [u, w, e₀]
        rw [hfn]; simp [ut, w, e₀]
    rw [hcross, smul_zero, sub_zero, hlap]

end Papers.arxiv_2104_01513
