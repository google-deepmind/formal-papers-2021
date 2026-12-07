module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fathi Hassine, "Stabilization for
   Euler-Bernoulli beam equation with a local degenerated Kelvin-Voigt damping",
   arXiv:2111.06431 (v1), https://arxiv.org/abs/2111.06431. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_06431.BeamOperator
public import TauCeti.Analysis.Semigroups.Generator.ComplexLinear
public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Basic

import Papers.arxiv_2111_06431.BeamRegularity
import TauCeti.Analysis.Semigroups.Generation.LumerPhillips
import TauCeti.Analysis.Semigroups.Generator.Uniqueness
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.RestrictScalars
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# Contraction Semigroup Generation and Energy Dissipation (Section 2)

This module formalizes the resolvent properties, m-dissipativity, contraction `C₀`-semigroup
generation, uniqueness, and energy dissipation law of Section 2 in Fathi Hassine,
*Stabilization for Euler-Bernoulli beam equation with a local degenerated Kelvin-Voigt damping*
(`arXiv:2111.06431v1`):

1. **Resolvent at `0` and `1`, m-dissipativity, and domain density**:
   `zero_mem_resolventSet_beamGenerator`, `one_mem_resolventSet_beamGenerator`,
   `isMDissipative_beamGenerator`, and `dense_beamGenerator_domain`.
2. **Contraction semigroup generation and uniqueness (`(2.2)`)**:
   `beamSemigroup` (constructed via Lumer–Phillips `IsMDissipative.yosidaLimitSemigroup`),
   `beamSemigroup_generator`, `beamSemigroup_isComplexLinear`, `beamSemigroup_complexGenerator`,
   and `beamSemigroup_unique`.
3. **Classical Cauchy problem well-posedness (`(2.2)`)**:
   `beamCauchyProblem_exists_unique` proves existence, regularity
   (`C([0, ∞), 𝒟(𝒜)) ∩ C¹([0, ∞), ℋ)`), and uniqueness of `U(t) = e^{t𝒜} U₀` for `U₀ ∈ 𝒟(𝒜)`.
4. **Energy dissipation law**:
   `hasDerivAt_half_norm_sq_beamSemigroup` proves
   `d/dt (½ ‖e^{t𝒜} U⁰‖_ℋ²) = -∫_0^1 a(x) ‖v''(x, t)‖² dx` for `U⁰ ∈ 𝒟(𝒜)`.

## Main declarations

* `Papers.arxiv_2111_06431.zero_mem_resolventSet_beamGenerator`
* `Papers.arxiv_2111_06431.one_mem_resolventSet_beamGenerator`
* `Papers.arxiv_2111_06431.isMDissipative_beamGenerator`
* `Papers.arxiv_2111_06431.dense_beamGenerator_domain`
* `Papers.arxiv_2111_06431.beamSemigroup`
* `Papers.arxiv_2111_06431.beamSemigroup_generator`
* `Papers.arxiv_2111_06431.beamSemigroup_isComplexLinear`
* `Papers.arxiv_2111_06431.beamSemigroup_complexGenerator`
* `Papers.arxiv_2111_06431.beamSemigroup_unique`
* `Papers.arxiv_2111_06431.beamCauchyProblem_exists_unique`
* `Papers.arxiv_2111_06431.hasDerivAt_half_norm_sq_beamSemigroup`

## Source correspondence

* `Beam_KV.tex` (`arXiv:2111.06431v1`, Section 2, `(2.2)`, line 246:
  `beamCauchyProblem_exists_unique`).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2111_06431

open MeasureTheory Complex Real Set Filter Topology intervalIntegral
open scoped ENNReal NNReal InnerProductSpace

section SemigroupGeneration

private def mulDampingL2 (a : ℝ → ℝ) (ha_cont : ContinuousOn a (Ico (0 : ℝ) 1))
    {M_a : ℝ} (ha_nn : ∀ x ∈ Ico (0 : ℝ) 1, 0 ≤ a x) (ha_bdd : ∀ x ∈ Ico (0 : ℝ) 1, a x ≤ M_a)
    (w : BeamL2) : BeamL2 :=
  MemLp.toLp (fun x : ℝ ↦ (dampingCoeff a x : ℂ) * w x) <| by
    have hm : AEStronglyMeasurable (fun x : ℝ ↦ (dampingCoeff a x : ℂ) * w x) beamMeasure :=
      (Complex.ofRealCLM.continuous.comp_aestronglyMeasurable
        (aestronglyMeasurable_dampingCoeff ha_cont)).mul (Lp.memLp w).aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq_norm hm]
    have hsq := (memLp_two_iff_integrable_sq_norm (Lp.memLp w).aestronglyMeasurable).mp (Lp.memLp w)
    have hprod : Integrable (fun x : ℝ ↦ ‖(dampingCoeff a x : ℂ)‖ ^ 2 * ‖w x‖ ^ 2) beamMeasure := by
      refine Integrable.bdd_mul (c := (max M_a 0) ^ 2) hsq
        ((Complex.ofRealCLM.continuous.comp_aestronglyMeasurable
          (aestronglyMeasurable_dampingCoeff ha_cont)).norm.pow 2) ?_
      rw [ae_restrict_iff' measurableSet_Ioo]
      refine Eventually.of_forall fun x hx ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
      by_cases hpos : 0 < x
      · rw [dampingCoeff_of_pos a hpos]
        exact ⟨by linarith [ha_nn x ⟨hpos.le, hx.2⟩, le_max_right M_a 0],
          (ha_bdd x ⟨hpos.le, hx.2⟩).trans (le_max_left M_a 0)⟩
      · rw [dampingCoeff_of_nonpos a (not_lt.mp hpos)]
        exact ⟨by linarith [le_max_right M_a 0], le_max_right M_a 0⟩
    simpa only [norm_mul, mul_pow] using hprod

private lemma mulDampingL2_ae_eq {a : ℝ → ℝ} {ha_cont : ContinuousOn a (Ico (0 : ℝ) 1)}
    {M_a : ℝ} {ha_nn : ∀ x ∈ Ico (0 : ℝ) 1, 0 ≤ a x} {ha_bdd : ∀ x ∈ Ico (0 : ℝ) 1, a x ≤ M_a}
    (w : BeamL2) :
    (mulDampingL2 a ha_cont ha_nn ha_bdd w : ℝ → ℂ) =ᵐ[beamMeasure]
      fun x ↦ (dampingCoeff a x : ℂ) * w x :=
  MemLp.coeFn_toLp _

private lemma norm_mulDampingL2_le {a : ℝ → ℝ} {ha_cont : ContinuousOn a (Ico (0 : ℝ) 1)}
    {M_a : ℝ} {ha_nn : ∀ x ∈ Ico (0 : ℝ) 1, 0 ≤ a x} {ha_bdd : ∀ x ∈ Ico (0 : ℝ) 1, a x ≤ M_a}
    (w : BeamL2) :
    ‖mulDampingL2 a ha_cont ha_nn ha_bdd w‖ ≤ max M_a 0 * ‖w‖ := by
  have hsq : ‖mulDampingL2 a ha_cont ha_nn ha_bdd w‖ ^ 2 ≤ (max M_a 0 * ‖w‖) ^ 2 := by
    rw [beamL2_norm_sq, mul_pow, beamL2_norm_sq]
    have hae : (fun x : ℝ ↦ ‖mulDampingL2 a ha_cont ha_nn ha_bdd w x‖ ^ 2) =ᵐ[beamMeasure]
        fun x ↦ ‖(dampingCoeff a x : ℂ) * w x‖ ^ 2 := by
      filter_upwards [mulDampingL2_ae_eq w] with x hx; rw [hx]
    have hint1 : IntegrableOn (fun x : ℝ ↦ ‖(dampingCoeff a x : ℂ) * w x‖ ^ 2)
        (Ioo (-1 : ℝ) 1) volume := by
      have h0 := (memLp_two_iff_integrable_sq_norm
        (Lp.memLp (mulDampingL2 a ha_cont ha_nn ha_bdd w)).aestronglyMeasurable).mp
        (Lp.memLp _)
      exact Integrable.congr ⟨h0.1, h0.2⟩ hae
    have hint2 : IntegrableOn (fun x : ℝ ↦ max M_a 0 ^ 2 * ‖w x‖ ^ 2)
        (Ioo (-1 : ℝ) 1) volume :=
      ((memLp_two_iff_integrable_sq_norm (Lp.memLp w).aestronglyMeasurable).mp
        (Lp.memLp w)).const_mul _
    rw [integral_congr_ae hae, ← MeasureTheory.integral_const_mul]
    refine setIntegral_mono_on hint1 hint2 measurableSet_Ioo fun x hx ↦ ?_
    rw [norm_mul, mul_pow]
    refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (sq_nonneg _)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    by_cases hpos : 0 < x
    · rw [dampingCoeff_of_pos a hpos]
      exact ⟨by linarith [ha_nn x ⟨hpos.le, hx.2⟩, le_max_right M_a 0],
        (ha_bdd x ⟨hpos.le, hx.2⟩).trans (le_max_left M_a 0)⟩
    · rw [dampingCoeff_of_nonpos a (not_lt.mp hpos)]
      exact ⟨by linarith [le_max_right M_a 0], le_max_right M_a 0⟩
  have hrhs_nn : 0 ≤ max M_a 0 * ‖w‖ := by positivity
  by_contra hlt
  push Not at hlt
  nlinarith [norm_nonneg (mulDampingL2 a ha_cont ha_nn ha_bdd w)]

private def mulDampingCLM {a : ℝ → ℝ} (ha_cont : ContinuousOn a (Ico (0 : ℝ) 1))
    {M_a : ℝ} (ha_nn : ∀ x ∈ Ico (0 : ℝ) 1, 0 ≤ a x) (ha_bdd : ∀ x ∈ Ico (0 : ℝ) 1, a x ≤ M_a) :
    BeamL2 →L[ℂ] BeamL2 :=
  LinearMap.mkContinuous
    { toFun := mulDampingL2 a ha_cont ha_nn ha_bdd
      map_add' := fun w₁ w₂ ↦ Lp.ext <| by
        filter_upwards [mulDampingL2_ae_eq (w₁ + w₂),
          Lp.coeFn_add (mulDampingL2 a ha_cont ha_nn ha_bdd w₁)
            (mulDampingL2 a ha_cont ha_nn ha_bdd w₂),
          mulDampingL2_ae_eq w₁, mulDampingL2_ae_eq w₂, Lp.coeFn_add w₁ w₂] with x h1 h2 h3 h4 h5
        change (mulDampingL2 a ha_cont ha_nn ha_bdd (w₁ + w₂) : BeamL2) x =
          ((mulDampingL2 a ha_cont ha_nn ha_bdd w₁ +
            mulDampingL2 a ha_cont ha_nn ha_bdd w₂ : BeamL2) x)
        rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply, mul_add]
      map_smul' := fun c w ↦ Lp.ext <| by
        filter_upwards [mulDampingL2_ae_eq (c • w),
          Lp.coeFn_smul c (mulDampingL2 a ha_cont ha_nn ha_bdd w),
          mulDampingL2_ae_eq w, Lp.coeFn_smul c w] with x h1 h2 h3 h4
        change (mulDampingL2 a ha_cont ha_nn ha_bdd (c • w) : BeamL2) x =
          ((c • mulDampingL2 a ha_cont ha_nn ha_bdd w : BeamL2) x)
        rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3, h4, Pi.smul_apply, smul_eq_mul]; ring }
    (max M_a 0)
    (@norm_mulDampingL2_le a ha_cont M_a ha_nn ha_bdd)

/-- `0 ∈ ρ(𝒜)`: the Kelvin–Voigt beam generator `𝒜` is invertible with
bounded inverse on `ℋ = H₀²(-1, 1; ℂ) × L²(-1, 1; ℂ)`. -/
theorem zero_mem_resolventSet_beamGenerator {a : ℝ → ℝ}
    (ha_nn : ∀ x ∈ Ico (0 : ℝ) 1, 0 ≤ a x) (ha_cont : ContinuousOn a (Ico (0 : ℝ) 1))
    {M_a : ℝ} (ha_bdd : ∀ x ∈ Ico (0 : ℝ) 1, a x ≤ M_a) :
    (0 : ℂ) ∈ (beamGenerator a).resolventSet := by
  let bCLM := mulDampingCLM ha_cont ha_nn ha_bdd
  let lift : BeamEnergySpace →ₗ[ℂ] BeamH2Zero :=
    { toFun := fun F ↦ (InnerProductSpace.toDual ℂ BeamH2Zero).symm
        (innerSL ℂ (beamH2ToL2CLM.adjoint (WithLp.ofLp F).2 +
          beamSecondDerivSubmodule.subtypeL.adjoint (bCLM ((WithLp.ofLp F).1.1 : BeamL2))))
      map_add' := fun F₁ F₂ ↦ by
        simp only [WithLp.ofLp_add, Prod.fst_add, Prod.snd_add, Submodule.coe_add, map_add]
        abel
      map_smul' := fun c F ↦ by simp [map_smulₛₗ] }
  have hlift_inner : ∀ (F : BeamEnergySpace) (w : BeamH2Zero),
      ⟪w, lift F⟫_ℂ = ⟪(w.1 : BeamL2),
        beamH2ToL2CLM.adjoint (WithLp.ofLp F).2 + bCLM ((WithLp.ofLp F).1.1 : BeamL2)⟫_ℂ := by
    intro F w
    dsimp only [lift, LinearMap.coe_mk, AddHom.coe_mk]
    have hdual := DFunLike.congr_fun
      ((InnerProductSpace.toDual ℂ BeamH2Zero).apply_symm_apply
        (innerSL ℂ (beamH2ToL2CLM.adjoint (WithLp.ofLp F).2 +
          beamSecondDerivSubmodule.subtypeL.adjoint (bCLM ((WithLp.ofLp F).1.1 : BeamL2))))) w
    have hsymm : ⟪w, (InnerProductSpace.toDual ℂ BeamH2Zero).symm
        (innerSL ℂ (beamH2ToL2CLM.adjoint (WithLp.ofLp F).2 +
          beamSecondDerivSubmodule.subtypeL.adjoint (bCLM ((WithLp.ofLp F).1.1 : BeamL2))))⟫_ℂ =
        starRingEnd ℂ (⟪(InnerProductSpace.toDual ℂ BeamH2Zero).symm
          (innerSL ℂ (beamH2ToL2CLM.adjoint (WithLp.ofLp F).2 +
            beamSecondDerivSubmodule.subtypeL.adjoint (bCLM ((WithLp.ofLp F).1.1 : BeamL2)))),
          w⟫_ℂ) := by
      simpa only [starRingEnd_self_apply] using congrArg (starRingEnd ℂ) (inner_conj_symm _ w)
    rw [hsymm, ← InnerProductSpace.toDual_apply_apply, hdual, innerSL_apply_apply,
      inner_add_left, map_add, inner_conj_symm, inner_conj_symm, inner_add_right,
      ← inner_conj_symm w (beamSecondDerivSubmodule.subtypeL.adjoint _),
      ContinuousLinearMap.adjoint_inner_left, inner_conj_symm]
    rfl
  have hlift_norm : ∀ F : BeamEnergySpace,
      ‖lift F‖ ≤ ‖beamH2ToL2CLM‖ * ‖(WithLp.ofLp F).2‖ +
        max M_a 0 * ‖(WithLp.ofLp F).1‖ := by
    intro F
    rcases eq_or_ne (lift F) 0 with h0 | hne
    · rw [h0, norm_zero]
      positivity
    · have hself : ‖lift F‖ ^ 2 ≤
          (‖beamH2ToL2CLM‖ * ‖(WithLp.ofLp F).2‖ +
            max M_a 0 * ‖(WithLp.ofLp F).1‖) * ‖lift F‖ := by
        have hsq_re : ‖lift F‖ ^ 2 = (⟪lift F, lift F⟫_ℂ).re := by
          have h := @inner_self_eq_norm_sq_to_K ℂ BeamH2Zero _ _ _ (lift F)
          have hre := congrArg Complex.re h
          simp only [Complex.coe_algebraMap] at hre
          norm_cast at hre
          exact hre.symm
        rw [hsq_re, hlift_inner F (lift F)]
        calc (⟪((lift F).1 : BeamL2),
              beamH2ToL2CLM.adjoint (WithLp.ofLp F).2 + bCLM ((WithLp.ofLp F).1.1 : BeamL2)⟫_ℂ).re
            ≤ ‖⟪((lift F).1 : BeamL2),
                beamH2ToL2CLM.adjoint (WithLp.ofLp F).2 + bCLM ((WithLp.ofLp F).1.1 : BeamL2)⟫_ℂ‖ :=
              Complex.re_le_norm _
          _ ≤ ‖((lift F).1 : BeamL2)‖ *
                ‖beamH2ToL2CLM.adjoint (WithLp.ofLp F).2 + bCLM ((WithLp.ofLp F).1.1 : BeamL2)‖ :=
              norm_inner_le_norm _ _
          _ ≤ ‖lift F‖ *
                (‖beamH2ToL2CLM.adjoint‖ * ‖(WithLp.ofLp F).2‖ +
                  ‖bCLM‖ * ‖((WithLp.ofLp F).1.1 : BeamL2)‖) := by
              refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ?_ ?_))
                (norm_nonneg _)
              · exact ContinuousLinearMap.le_opNorm beamH2ToL2CLM.adjoint (WithLp.ofLp F).2
              · exact ContinuousLinearMap.le_opNorm bCLM ((WithLp.ofLp F).1.1 : BeamL2)
          _ ≤ (‖beamH2ToL2CLM‖ * ‖(WithLp.ofLp F).2‖ +
                max M_a 0 * ‖(WithLp.ofLp F).1‖) * ‖lift F‖ := by
              rw [LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint beamH2ToL2CLM,
                mul_comm ‖lift F‖]
              refine mul_le_mul_of_nonneg_right (add_le_add_right ?_ _) (norm_nonneg _)
              exact mul_le_mul_of_nonneg_right (LinearMap.mkContinuous_norm_le _
                (le_max_right M_a 0) _) (norm_nonneg _)
      have hpos : 0 < ‖lift F‖ := norm_pos_iff.mpr hne
      nlinarith
  let R₀_lin : BeamEnergySpace →ₗ[ℂ] BeamEnergySpace :=
    { toFun := fun F ↦ WithLp.toLp 2 (lift F, -(WithLp.ofLp F).1.toBeamL2)
      map_add' := fun F₁ F₂ ↦ by
        apply WithLp.ofLp_injective 2
        refine Prod.ext (map_add lift F₁ F₂) ?_
        simp only [WithLp.ofLp_add, Prod.fst_add, Prod.snd_add,
          BeamH2Zero.toBeamL2_add, neg_add_rev]
        abel
      map_smul' := fun c F ↦ by
        apply WithLp.ofLp_injective 2
        refine Prod.ext (map_smul lift c F) ?_
        simp [BeamH2Zero.toBeamL2_smul] }
  set C₀ : ℝ := ‖beamH2ToL2CLM‖ + max M_a 0 + 4 * ‖beamConstOneL2‖
  have hC₀_nonneg : 0 ≤ C₀ := by positivity
  let R₀ : BeamEnergySpace →L[ℂ] BeamEnergySpace :=
    LinearMap.mkContinuous R₀_lin C₀ fun F ↦ by
      have h1 : ‖(WithLp.ofLp F).1‖ ≤ ‖F‖ := by
        have hsqF := WithLp.prod_norm_sq_eq_of_L2 F
        change ‖F‖ ^ 2 = ‖(WithLp.ofLp F).1‖ ^ 2 + ‖(WithLp.ofLp F).2‖ ^ 2 at hsqF
        nlinarith [norm_nonneg F, norm_nonneg (WithLp.ofLp F).1, norm_nonneg (WithLp.ofLp F).2]
      have h2 : ‖(WithLp.ofLp F).2‖ ≤ ‖F‖ := by
        have hsqF := WithLp.prod_norm_sq_eq_of_L2 F
        change ‖F‖ ^ 2 = ‖(WithLp.ofLp F).1‖ ^ 2 + ‖(WithLp.ofLp F).2‖ ^ 2 at hsqF
        nlinarith [norm_nonneg F, norm_nonneg (WithLp.ofLp F).1, norm_nonneg (WithLp.ofLp F).2]
      have hsq : ‖R₀_lin F‖ ^ 2 ≤ (C₀ * ‖F‖) ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]
        change ‖lift F‖ ^ 2 + ‖-(WithLp.ofLp F).1.toBeamL2‖ ^ 2 ≤ (C₀ * ‖F‖) ^ 2
        rw [norm_neg]
        have hu : ‖lift F‖ ≤ (‖beamH2ToL2CLM‖ + max M_a 0) * ‖F‖ :=
          (hlift_norm F).trans (by nlinarith [norm_nonneg beamH2ToL2CLM, le_max_right M_a 0])
        have hv : ‖(WithLp.ofLp F).1.toBeamL2‖ ≤ (4 * ‖beamConstOneL2‖) * ‖F‖ :=
          (norm_toBeamL2_le _).trans (by nlinarith [norm_nonneg beamConstOneL2])
        nlinarith [norm_nonneg (lift F), norm_nonneg (WithLp.ofLp F).1.toBeamL2,
          norm_nonneg F, norm_nonneg beamH2ToL2CLM, le_max_right M_a 0, norm_nonneg beamConstOneL2]
      nlinarith [norm_nonneg (R₀_lin F), mul_nonneg hC₀_nonneg (norm_nonneg F)]
  have hpair_lift : ∀ (F : BeamEnergySpace) (w : BeamH2Zero),
      ∫ x in Ioo (-1 : ℝ) 1,
        (((lift F).1 : BeamL2) + bCLM ((-(WithLp.ofLp F).1 : BeamH2Zero).1 : BeamL2)) x *
          star ((w.1 : BeamL2) x) =
        ∫ x in Ioo (-1 : ℝ) 1, (WithLp.ofLp F).2 x * star (w.toFun x) := by
    intro F w
    have hinner_w : ⟪(w.1 : BeamL2), ((lift F).1 : BeamL2)⟫_ℂ =
        ⟪beamH2ToL2CLM w, (WithLp.ofLp F).2⟫_ℂ +
          ⟪(w.1 : BeamL2), bCLM ((WithLp.ofLp F).1.1 : BeamL2)⟫_ℂ := by
      change ⟪w, lift F⟫_ℂ = _
      rw [hlift_inner F w, inner_add_right]
      congr 1
      exact ContinuousLinearMap.adjoint_inner_right beamH2ToL2CLM w (WithLp.ofLp F).2
    have hLHS : ⟪(w.1 : BeamL2),
        ((lift F).1 : BeamL2) + bCLM ((-(WithLp.ofLp F).1 : BeamH2Zero).1 : BeamL2)⟫_ℂ =
        ∫ x in Ioo (-1 : ℝ) 1,
          (((lift F).1 : BeamL2) + bCLM ((-(WithLp.ofLp F).1 : BeamH2Zero).1 : BeamL2)) x *
            star ((w.1 : BeamL2) x) := by
      rw [L2.inner_def]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [RCLike.inner_apply', mul_comm]; rfl
    have hRHS : ⟪beamH2ToL2CLM w, (WithLp.ofLp F).2⟫_ℂ =
        ∫ x in Ioo (-1 : ℝ) 1, (WithLp.ofLp F).2 x * star (w.toFun x) := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [w.toBeamL2_ae_eq] with x hx
      rw [RCLike.inner_apply', mul_comm]
      change (WithLp.ofLp F).2 x * starRingEnd ℂ (w.toBeamL2 x) = _
      rw [hx]; rfl
    rw [← hLHS, ← hRHS, Submodule.coe_neg, map_neg, ← sub_eq_add_neg, inner_sub_right]
    exact sub_eq_iff_eq_add.mpr hinner_w
  have hR₀_mem : ∀ F : BeamEnergySpace, R₀ F ∈ (beamGenerator a).domain := by
    intro F
    rw [mem_beamGenerator_domain_iff]
    set u : BeamH2Zero := lift F
    set vH : BeamH2Zero := -(WithLp.ofLp F).1
    obtain ⟨M, M', hp, hM_ae, hM'_ae⟩ := exists_isBeamH2Pair_of_pairing_eq (hpair_lift F)
    refine ⟨vH, M, M', ?_, hp, ?_⟩
    · dsimp only [R₀, LinearMap.mkContinuous_apply, R₀_lin, LinearMap.coe_mk, AddHom.coe_mk, vH]
      have hneg1 : (-(WithLp.ofLp F).1 : BeamH2Zero) = (-1 : ℂ) • (WithLp.ofLp F).1 := by simp
      rw [hneg1, BeamH2Zero.toBeamL2_smul, neg_one_smul]
    · filter_upwards [hM_ae, Lp.coeFn_add (u.1 : BeamL2) (bCLM (vH.1 : BeamL2)),
        mulDampingL2_ae_eq (vH.1 : BeamL2)] with x h1 h2 h3
      rw [h1, h2, Pi.add_apply]
      unfold bCLM mulDampingCLM
      dsimp only [LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
      rw [h3]; rfl
  have hR₀_right : ∀ F : BeamEnergySpace,
      (0 : ℂ) • R₀ F - beamGenerator a ⟨R₀ F, hR₀_mem F⟩ = F := by
    intro F
    simp only [zero_smul, zero_sub]
    set u : BeamH2Zero := lift F
    set vH : BeamH2Zero := -(WithLp.ofLp F).1
    obtain ⟨M, M', hp, hM_ae, hM'_ae⟩ := exists_isBeamH2Pair_of_pairing_eq (hpair_lift F)
    have hv : (vH.toBeamL2 : ℝ → ℂ) =ᵐ[beamMeasure]
        ((WithLp.ofLp (R₀ F)).2 : ℝ → ℂ) := by
      dsimp only [R₀, LinearMap.mkContinuous_apply, R₀_lin, LinearMap.coe_mk, AddHom.coe_mk, vH]
      have hneg1 : (-(WithLp.ofLp F).1 : BeamH2Zero) = (-1 : ℂ) • (WithLp.ofLp F).1 := by simp
      rw [hneg1, BeamH2Zero.toBeamL2_smul, neg_one_smul]
    have heq : M =ᵐ[beamMeasure] fun x ↦
        ((WithLp.ofLp (R₀ F)).1.1 : BeamL2) x +
          (dampingCoeff a x : ℂ) * (vH.1 : BeamL2) x := by
      filter_upwards [hM_ae, Lp.coeFn_add (u.1 : BeamL2) (bCLM (vH.1 : BeamL2)),
        mulDampingL2_ae_eq (vH.1 : BeamL2)] with x h1 h2 h3
      rw [h1, h2, Pi.add_apply]
      unfold bCLM mulDampingCLM
      dsimp only [LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
      rw [h3]; rfl
    rw [beamGenerator_apply_eq ⟨R₀ F, hR₀_mem F⟩ hv hp heq]
    apply WithLp.ofLp_injective 2
    refine Prod.ext (by simp [vH]) (Lp.ext ?_)
    filter_upwards [Lp.coeFn_neg (MemLp.toLp (deriv M') hp.2.memLp_deriv),
      MemLp.coeFn_toLp hp.2.memLp_deriv, hM'_ae] with x h1 h2 h3
    simp only [WithLp.ofLp_neg, Prod.snd_neg]
    have hneg : ((-(-MemLp.toLp (deriv M') hp.2.memLp_deriv) : BeamL2) x) =
        (MemLp.toLp (deriv M') hp.2.memLp_deriv : BeamL2) x := by simp
    rw [hneg, h2, h3]
  refine LinearPMap.IsResolventAt.mem_resolventSet ⟨hR₀_mem, hR₀_right, fun U ↦ ?_⟩
  simp only [zero_smul, zero_sub]
  obtain ⟨v₀, M, M', hv₀, hp, heq⟩ := mem_beamGenerator_domain_iff.mp U.2
  set F : BeamEnergySpace := -beamGenerator a U
  have hF₁ : (WithLp.ofLp F).1 = -v₀ := by
    dsimp only [F]
    rw [beamGenerator_apply_eq U hv₀ hp heq]
    rfl
  have hF₂ : (WithLp.ofLp F).2 = MemLp.toLp (deriv M') hp.2.memLp_deriv := by
    dsimp only [F]
    rw [beamGenerator_apply_eq U hv₀ hp heq]
    simp
  have hu_eq : lift F = (WithLp.ofLp (U : BeamEnergySpace)).1 := by
    apply ext_inner_left ℂ
    intro w
    rw [hlift_inner F w, inner_add_right]
    change ⟪w, beamH2ToL2CLM.adjoint (WithLp.ofLp F).2⟫_ℂ +
      ⟪(w.1 : BeamL2), bCLM ((WithLp.ofLp F).1.1 : BeamL2)⟫_ℂ = _
    rw [ContinuousLinearMap.adjoint_inner_right, hF₁, Submodule.coe_neg, map_neg]
    have hM_pair : ⟪((WithLp.ofLp (U : BeamEnergySpace)).1.1 : BeamL2) + bCLM (v₀.1 : BeamL2),
        (w.1 : BeamL2)⟫_ℂ = ⟪(WithLp.ofLp F).2, beamH2ToL2CLM w⟫_ℂ := by
      have hibp1 := TauCeti.integral_deriv_mul_star_of_h1Zero (a := (-1 : ℝ)) (b := 1)
        (by norm_num) hp.2 w.isInH1ZeroInterval_toFun
      have hibp2 := TauCeti.integral_deriv_mul_star_of_h1Zero (a := (-1 : ℝ)) (b := 1)
        (by norm_num) hp.isInH1Interval w.isInH1ZeroInterval_derivFun
      have h1 : ∫ t in (-1 : ℝ)..1, (WithLp.ofLp F).2 t * star (w.toFun t) =
          -∫ t in (-1 : ℝ)..1, M' t * star (w.derivFun t) := by
        have hae : ∀ᵐ t ∂volume, t ∈ uIoc (-1) 1 →
            (WithLp.ofLp F).2 t * star (w.toFun t) = deriv M' t * star (w.toFun t) := by
          rw [← ae_restrict_iff' measurableSet_uIoc, uIoc_of_le (by norm_num),
            Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
          filter_upwards [MemLp.coeFn_toLp hp.2.memLp_deriv] with t ht
          rw [hF₂]; change (MemLp.toLp (deriv M') hp.2.memLp_deriv : BeamL2) t * _ = _
          rw [ht]
        rw [intervalIntegral.integral_congr_ae hae, hibp1]
        congr 1
        rw [intervalIntegral.integral_of_le (by norm_num),
          intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo,
          integral_Ioc_eq_integral_Ioo]
        refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
        rw [(w.hasDerivAt_toFun ht).deriv]
      have h2 : ∫ t in (-1 : ℝ)..1, M' t * star (w.derivFun t) =
          -∫ t in (-1 : ℝ)..1, M t * star ((w.1 : BeamL2) t) := by
        have hsub : ∫ t in (-1 : ℝ)..1, M' t * star (w.derivFun t) =
            ∫ t in (-1 : ℝ)..1, deriv M t * star (w.derivFun t) := by
          rw [intervalIntegral.integral_of_le (by norm_num),
            intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo,
            integral_Ioc_eq_integral_Ioo]
          refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
          rw [hp.deriv_eq_on_Ioo ht]
        rw [hsub, hibp2]
        congr 1
        rw [intervalIntegral.integral_of_le (by norm_num),
          intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo,
          integral_Ioc_eq_integral_Ioo]
        refine integral_congr_ae ?_
        filter_upwards [w.deriv_derivFun_ae_eq] with t ht; rw [ht]
      have hLHS : ⟪((WithLp.ofLp (U : BeamEnergySpace)).1.1 : BeamL2) + bCLM (v₀.1 : BeamL2),
          (w.1 : BeamL2)⟫_ℂ = ∫ t in Ioo (-1 : ℝ) 1, star (M t) * (w.1 : BeamL2) t := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [heq, Lp.coeFn_add ((WithLp.ofLp (U : BeamEnergySpace)).1.1 : BeamL2)
          (bCLM (v₀.1 : BeamL2)), mulDampingL2_ae_eq (v₀.1 : BeamL2)] with t h1t h2t h3t
        rw [RCLike.inner_apply, h2t, Pi.add_apply]
        unfold bCLM mulDampingCLM
        dsimp only [LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
        rw [h3t, ← h1t]; exact mul_comm _ _
      have hRHS : ⟪(WithLp.ofLp F).2, beamH2ToL2CLM w⟫_ℂ =
          ∫ t in Ioo (-1 : ℝ) 1, star ((WithLp.ofLp F).2 t) * w.toFun t := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [w.toBeamL2_ae_eq] with t ht
        rw [RCLike.inner_apply]
        change (w.toBeamL2 t) * starRingEnd ℂ ((WithLp.ofLp F).2 t) = _
        rw [ht]; exact mul_comm _ _
      have hconj_eq : star (∫ t in Ioo (-1 : ℝ) 1, M t * star ((w.1 : BeamL2) t)) =
          star (∫ t in Ioo (-1 : ℝ) 1, (WithLp.ofLp F).2 t * star (w.toFun t)) := by
        congr 1
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num),
          ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num),
          h1, h2, neg_neg]
      simp only [← starRingEnd_apply, ← _root_.integral_conj, map_mul, starRingEnd_self_apply]
        at hconj_eq
      rw [hLHS, hRHS]
      exact hconj_eq
    rw [inner_add_left] at hM_pair
    rw [inner_neg_right, ← sub_eq_add_neg, ← inner_conj_symm (beamH2ToL2CLM w),
      ← inner_conj_symm (w.1 : BeamL2), ← map_sub, (eq_sub_iff_add_eq.mpr hM_pair).symm,
      inner_conj_symm]
    rfl
  apply WithLp.ofLp_injective 2
  refine Prod.ext hu_eq (Lp.ext ?_)
  dsimp only [R₀, LinearMap.mkContinuous_apply, R₀_lin, LinearMap.coe_mk, AddHom.coe_mk]
  rw [hF₁, show (-v₀ : BeamH2Zero) = (-1 : ℂ) • v₀ by simp,
    BeamH2Zero.toBeamL2_smul, neg_one_smul, neg_neg]
  exact hv₀

/-- `1 ∈ ρ(𝒜)`: `(I - 𝒜)` maps `𝒟(𝒜)` onto `ℋ`, yielding m-dissipativity of `𝒜`. -/
theorem one_mem_resolventSet_beamGenerator {a : ℝ → ℝ}
    (ha_nn : ∀ x ∈ Ico (0 : ℝ) 1, 0 ≤ a x) (ha_cont : ContinuousOn a (Ico (0 : ℝ) 1))
    {M_a : ℝ} (ha_bdd : ∀ x ∈ Ico (0 : ℝ) 1, a x ≤ M_a) :
    (1 : ℂ) ∈ (beamGenerator a).resolventSet := by
  rw [← map_one (algebraMap ℝ ℂ),
    ← LinearPMap.mem_resolventSet_restrictScalars_iff (𝕜 := ℝ) (𝕜' := ℂ)]
  have hm := TauCeti.Semigroups.IsDissipative.isMDissipative (lambda := 1)
    (isDissipative_beamGenerator ha_nn ha_cont) one_pos fun F ↦ by
    simp only [one_smul]
    let bCLM := mulDampingCLM ha_cont ha_nn ha_bdd
    let T : BeamH2Zero →L[ℂ] BeamH2Zero :=
      beamH2ToL2CLM.adjoint.comp beamH2ToL2CLM +
        ContinuousLinearMap.id ℂ BeamH2Zero +
        beamSecondDerivSubmodule.subtypeL.adjoint.comp
          (bCLM.comp beamSecondDerivSubmodule.subtypeL)
    have hT_coerc : ∀ u : BeamH2Zero, (1 : ℝ) * ‖u‖ ^ 2 ≤ (⟪T u, u⟫_ℂ).re := by
      intro u
      dsimp only [T]
      simp only [add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.id_apply, inner_add_left, Complex.add_re,
        ContinuousLinearMap.adjoint_inner_left, one_mul,
        inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap]
      norm_cast
      have hb_nn : 0 ≤ (⟪bCLM (beamSecondDerivSubmodule.subtypeL u),
          beamSecondDerivSubmodule.subtypeL u⟫_ℂ).re := by
        change 0 ≤ (⟪bCLM (u.1 : BeamL2), (u.1 : BeamL2)⟫_ℂ).re
        have hinner_eq : ⟪bCLM (u.1 : BeamL2), (u.1 : BeamL2)⟫_ℂ =
            ∫ x : ℝ, (u.1 : BeamL2) x * star ((bCLM (u.1 : BeamL2) : ℝ → ℂ) x) ∂beamMeasure := by
          rw [L2.inner_def]
          refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
          dsimp only
          rw [RCLike.inner_apply', mul_comm]; rfl
        have hae : (fun x : ℝ ↦
            ((u.1 : BeamL2) x * star ((bCLM (u.1 : BeamL2) : ℝ → ℂ) x)).re) =ᵐ[beamMeasure]
            fun x ↦ dampingCoeff a x * ‖(u.1 : BeamL2) x‖ ^ 2 := by
          filter_upwards [mulDampingL2_ae_eq (u.1 : BeamL2)] with x hx
          unfold bCLM mulDampingCLM
          dsimp only [LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
          rw [hx, star_def, map_mul, Complex.conj_ofReal,
            ← mul_assoc, mul_comm ((u.1 : BeamL2) x), mul_assoc,
            Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
        have hcomm := Complex.reCLM.integral_comp_comm
          ((Lp.memLp (u.1 : BeamL2)).integrable_mul (Lp.memLp (bCLM (u.1 : BeamL2))).star)
        simp only [Complex.reCLM_apply] at hcomm
        change ∫ x : ℝ, ((u.1 : BeamL2) x * star ((bCLM (u.1 : BeamL2) : ℝ → ℂ) x)).re
            ∂beamMeasure =
          (∫ x : ℝ, (u.1 : BeamL2) x * star ((bCLM (u.1 : BeamL2) : ℝ → ℂ) x) ∂beamMeasure).re
          at hcomm
        rw [hinner_eq, ← hcomm, integral_congr_ae hae]
        refine setIntegral_nonneg measurableSet_Ioo fun x hx ↦ ?_
        refine mul_nonneg ?_ (sq_nonneg _)
        by_cases hpos : 0 < x
        · rw [dampingCoeff_of_pos a hpos]; exact ha_nn x ⟨hpos.le, hx.2⟩
        · rw [dampingCoeff_of_nonpos a (not_lt.mp hpos)]
      nlinarith [sq_nonneg ‖beamH2ToL2CLM u‖]
    let rhs_vec : BeamH2Zero :=
      (InnerProductSpace.toDual ℂ BeamH2Zero).symm
        (innerSL ℂ (beamH2ToL2CLM.adjoint ((WithLp.ofLp F).1.toBeamL2 + (WithLp.ofLp F).2) +
          beamSecondDerivSubmodule.subtypeL.adjoint (bCLM ((WithLp.ofLp F).1.1 : BeamL2))))
    obtain ⟨u, hu⟩ := surjective_of_re_inner_ge_sq T one_pos hT_coerc rhs_vec
    have hu_inner : ∀ w : BeamH2Zero,
        ⟪T u, w⟫_ℂ = ⟪beamH2ToL2CLM.adjoint ((WithLp.ofLp F).1.toBeamL2 + (WithLp.ofLp F).2) +
          beamSecondDerivSubmodule.subtypeL.adjoint (bCLM ((WithLp.ofLp F).1.1 : BeamL2)),
          w⟫_ℂ := by
      intro w
      rw [hu]
      dsimp only [rhs_vec]
      rw [InnerProductSpace.toDual_symm_apply, innerSL_apply_apply]
    set vH : BeamH2Zero := u - (WithLp.ofLp F).1
    set g_eff : BeamL2 := (WithLp.ofLp F).1.toBeamL2 + (WithLp.ofLp F).2 - u.toBeamL2
    set M₀ : BeamL2 := (u.1 : BeamL2) + bCLM (vH.1 : BeamL2)
    have hpair : ∀ w : BeamH2Zero,
        ∫ x in Ioo (-1 : ℝ) 1, M₀ x * star ((w.1 : BeamL2) x) =
          ∫ x in Ioo (-1 : ℝ) 1, g_eff x * star (w.toFun x) := by
      intro w
      have hw := hu_inner w
      dsimp only [T] at hw
      simp only [add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.id_apply, inner_add_left,
        ContinuousLinearMap.adjoint_inner_left] at hw
      change ⟪beamH2ToL2CLM u, beamH2ToL2CLM w⟫_ℂ + ⟪u, w⟫_ℂ +
          ⟪bCLM (u.1 : BeamL2), (w.1 : BeamL2)⟫_ℂ =
        ⟪(WithLp.ofLp F).1.toBeamL2, beamH2ToL2CLM w⟫_ℂ +
          ⟪(WithLp.ofLp F).2, beamH2ToL2CLM w⟫_ℂ +
          ⟪bCLM ((WithLp.ofLp F).1.1 : BeamL2), (w.1 : BeamL2)⟫_ℂ at hw
      have hM₀_eq : M₀ = (u.1 : BeamL2) + bCLM (u.1 : BeamL2) -
          bCLM ((WithLp.ofLp F).1.1 : BeamL2) := by
        dsimp only [M₀, vH]; rw [Submodule.coe_sub, map_sub]; abel
      have hM₀_inner : ⟪(w.1 : BeamL2), M₀⟫_ℂ =
          ∫ x in Ioo (-1 : ℝ) 1, M₀ x * star ((w.1 : BeamL2) x) := by
        rw [L2.inner_def]
        refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
        rw [RCLike.inner_apply', mul_comm]; rfl
      have hgeff_inner : ⟪beamH2ToL2CLM w, g_eff⟫_ℂ =
          ∫ x in Ioo (-1 : ℝ) 1, g_eff x * star (w.toFun x) := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [w.toBeamL2_ae_eq] with x hx
        rw [RCLike.inner_apply', mul_comm]
        change g_eff x * starRingEnd ℂ ((beamH2ToL2CLM w) x) = g_eff x * star (w.toFun x)
        have hcoe : (beamH2ToL2CLM w : BeamL2) x = w.toFun x := hx
        rw [hcoe]; rfl
      rw [← hM₀_inner, ← hgeff_inner, ← inner_conj_symm (w.1 : BeamL2) M₀,
        ← inner_conj_symm (beamH2ToL2CLM w) g_eff]
      congr 1
      rw [hM₀_eq, inner_sub_left, inner_add_left]
      dsimp only [g_eff]
      rw [inner_sub_left, inner_add_left]
      change ⟪u, w⟫_ℂ + ⟪bCLM (u.1 : BeamL2), (w.1 : BeamL2)⟫_ℂ -
          ⟪bCLM ((WithLp.ofLp F).1.1 : BeamL2), (w.1 : BeamL2)⟫_ℂ =
        ⟪(WithLp.ofLp F).1.toBeamL2, beamH2ToL2CLM w⟫_ℂ +
          ⟪(WithLp.ofLp F).2, beamH2ToL2CLM w⟫_ℂ -
          ⟪beamH2ToL2CLM u, beamH2ToL2CLM w⟫_ℂ
      linear_combination hw
    obtain ⟨M, M', hp, hM_ae, hM'_ae⟩ := exists_isBeamH2Pair_of_pairing_eq hpair
    set U : BeamEnergySpace := WithLp.toLp 2 (u, vH.toBeamL2)
    have hU_mem : U ∈ (beamGenerator a).domain := by
      rw [mem_beamGenerator_domain_iff]
      refine ⟨vH, M, M', EventuallyEq.rfl, hp, ?_⟩
      filter_upwards [hM_ae, Lp.coeFn_add (u.1 : BeamL2) (bCLM (vH.1 : BeamL2)),
        mulDampingL2_ae_eq (vH.1 : BeamL2)] with x h1 h2 h3
      rw [h1]
      change (M₀ : BeamL2) x = (u.1 : BeamL2) x + (dampingCoeff a x : ℂ) * (vH.1 : BeamL2) x
      dsimp only [M₀]
      rw [h2, Pi.add_apply]
      dsimp only [bCLM, mulDampingCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
        AddHom.coe_mk]
      rw [h3]
    refine ⟨⟨U, (LinearPMap.mem_restrictScalars_domain ℝ _).mpr hU_mem⟩, ?_⟩
    rw [(beamGenerator a).restrictScalars_apply ℝ]
    have heq_M : M =ᵐ[beamMeasure] fun x ↦
        ((WithLp.ofLp U).1.1 : BeamL2) x + (dampingCoeff a x : ℂ) * (vH.1 : BeamL2) x := by
      filter_upwards [hM_ae, Lp.coeFn_add (u.1 : BeamL2) (bCLM (vH.1 : BeamL2)),
        mulDampingL2_ae_eq (vH.1 : BeamL2)] with x h1 h2 h3
      rw [h1]
      change (M₀ : BeamL2) x = (u.1 : BeamL2) x + (dampingCoeff a x : ℂ) * (vH.1 : BeamL2) x
      dsimp only [M₀]
      rw [h2, Pi.add_apply]
      dsimp only [bCLM, mulDampingCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
        AddHom.coe_mk]
      rw [h3]
    rw [beamGenerator_apply_eq ⟨U, hU_mem⟩ EventuallyEq.rfl hp heq_M]
    apply WithLp.ofLp_injective 2
    refine Prod.ext (by simp [U, vH]) (Lp.ext ?_)
    have hvH_L2 : vH.toBeamL2 = u.toBeamL2 - (WithLp.ofLp F).1.toBeamL2 := by
      dsimp only [vH]
      rw [sub_eq_add_neg, BeamH2Zero.toBeamL2_add,
        show (-(WithLp.ofLp F).1 : BeamH2Zero) = (-1 : ℂ) • (WithLp.ofLp F).1 by simp,
        BeamH2Zero.toBeamL2_smul, neg_one_smul, ← sub_eq_add_neg]
    filter_upwards [Lp.coeFn_sub (vH.toBeamL2) (-MemLp.toLp (deriv M') hp.2.memLp_deriv),
      Lp.coeFn_neg (MemLp.toLp (deriv M') hp.2.memLp_deriv),
      MemLp.coeFn_toLp hp.2.memLp_deriv, hM'_ae,
      Lp.coeFn_sub (u.toBeamL2) ((WithLp.ofLp F).1.toBeamL2),
      Lp.coeFn_sub ((WithLp.ofLp F).1.toBeamL2 + (WithLp.ofLp F).2) u.toBeamL2,
      Lp.coeFn_add ((WithLp.ofLp F).1.toBeamL2) ((WithLp.ofLp F).2)] with x h1 h2 h3 h4 h5 h6 h7
    dsimp only [U]
    simp only [WithLp.ofLp_sub]
    change (vH.toBeamL2 - -MemLp.toLp (deriv M') hp.2.memLp_deriv : BeamL2) x = (WithLp.ofLp F).2 x
    rw [h1, Pi.sub_apply, h2, Pi.neg_apply, h3, h4, hvH_L2, h5, Pi.sub_apply]
    dsimp only [g_eff]
    rw [h6, Pi.sub_apply, h7, Pi.add_apply]; ring
  exact hm.mem_resolventSet one_pos

/-- m-dissipativity of `𝒜`: the real restriction of `beamGenerator a` is m-dissipative on
`ℋ = H₀²(-1, 1; ℂ) × L²(-1, 1; ℂ)`. -/
theorem isMDissipative_beamGenerator {a : ℝ → ℝ}
    (ha_nn : ∀ x ∈ Ico (0 : ℝ) 1, 0 ≤ a x) (ha_cont : ContinuousOn a (Ico (0 : ℝ) 1))
    {M_a : ℝ} (ha_bdd : ∀ x ∈ Ico (0 : ℝ) 1, a x ≤ M_a) :
    TauCeti.Semigroups.IsMDissipative ((beamGenerator a).restrictScalars ℝ) := by
  have h1 : (1 : ℝ) ∈ ((beamGenerator a).restrictScalars ℝ).resolventSet :=
    (LinearPMap.mem_resolventSet_restrictScalars_iff (𝕜 := ℝ) (𝕜' := ℂ)).mpr
      (by simpa only [map_one] using one_mem_resolventSet_beamGenerator ha_nn ha_cont ha_bdd)
  obtain ⟨R, hR⟩ := (LinearPMap.mem_resolventSet_iff).mp h1
  exact TauCeti.Semigroups.IsDissipative.isMDissipative
    (isDissipative_beamGenerator ha_nn ha_cont) one_pos hR.smul_sub_surjective

/-- Density of `𝒟(𝒜)`: the domain of `beamGenerator a` is dense in `ℋ`. -/
theorem dense_beamGenerator_domain {a : ℝ → ℝ}
    (ha_nn : ∀ x ∈ Ico (0 : ℝ) 1, 0 ≤ a x) (ha_cont : ContinuousOn a (Ico (0 : ℝ) 1))
    {M_a : ℝ} (ha_bdd : ∀ x ∈ Ico (0 : ℝ) 1, a x ≤ M_a) :
    Dense ((beamGenerator a).domain : Set BeamEnergySpace) := by
  have h1 : (1 : ℝ) ∈ ((beamGenerator a).restrictScalars ℝ).resolventSet :=
    (LinearPMap.mem_resolventSet_restrictScalars_iff (𝕜 := ℝ) (𝕜' := ℂ)).mpr
      (by simpa only [map_one] using one_mem_resolventSet_beamGenerator ha_nn ha_cont ha_bdd)
  obtain ⟨R, hR⟩ := (LinearPMap.mem_resolventSet_iff).mp h1
  rw [Submodule.dense_iff_topologicalClosure_eq_top,
    Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro z hz
  set U : ((beamGenerator a).restrictScalars ℝ).domain := ⟨R z, hR.mem_domain z⟩
  have hU_eq : (1 : ℝ) • (U : BeamEnergySpace) - (beamGenerator a).restrictScalars ℝ U = z :=
    hR.smul_sub_apply z
  have hU_mem : (U : BeamEnergySpace) ∈ (beamGenerator a).domain :=
    (LinearPMap.mem_restrictScalars_domain ℝ _).mp U.2
  have h0 : ⟪z, (U : BeamEnergySpace)⟫_ℂ = 0 :=
    inner_eq_zero_symm.mp ((Submodule.mem_orthogonal _ z).mp hz (U : BeamEnergySpace) hU_mem)
  have hre_nonpos : (⟪beamGenerator a ⟨U, hU_mem⟩, (U : BeamEnergySpace)⟫_ℂ).re ≤ 0 := by
    obtain ⟨vH, _, _, hv, _, _⟩ := mem_beamGenerator_domain_iff.mp hU_mem
    rw [re_inner_beamGenerator_self ha_nn ha_cont ⟨U, hU_mem⟩ hv]
    have hnn : 0 ≤ ∫ t in Ioo (0 : ℝ) 1, a t * ‖(vH.1 : BeamL2) t‖ ^ 2 :=
      setIntegral_nonneg measurableSet_Ioo fun t ht ↦
        mul_nonneg (ha_nn t ⟨ht.1.le, ht.2⟩) (sq_nonneg _)
    linarith
  have hinner_eq : (⟪z, (U : BeamEnergySpace)⟫_ℂ).re =
      ‖(U : BeamEnergySpace)‖ ^ 2 -
        (⟪beamGenerator a ⟨U, hU_mem⟩, (U : BeamEnergySpace)⟫_ℂ).re := by
    rw [← hU_eq, one_smul, (beamGenerator a).restrictScalars_apply ℝ U, inner_sub_left,
      Complex.sub_re, inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [h0, Complex.zero_re] at hinner_eq
  have hU_norm : ‖(U : BeamEnergySpace)‖ = 0 := by
    nlinarith [norm_nonneg (U : BeamEnergySpace)]
  have hU0 : (U : BeamEnergySpace) = 0 := norm_eq_zero.mp hU_norm
  have hUsub0 : U = 0 := Subtype.ext hU0
  rw [← hU_eq, hU0, one_smul, zero_sub, neg_eq_zero, hUsub0]
  exact ((beamGenerator a).restrictScalars ℝ).toFun.map_zero

/-- The Kelvin–Voigt Euler–Bernoulli beam contraction semigroup `e^{t𝒜}`, constructed via the
Lumer–Phillips theorem from `(beamGenerator a).restrictScalars ℝ`. -/
def beamSemigroup {a : ℝ → ℝ}
    (ha_nn : ∀ x ∈ Ico (0 : ℝ) 1, 0 ≤ a x) (ha_cont : ContinuousOn a (Ico (0 : ℝ) 1))
    {M_a : ℝ} (ha_bdd : ∀ x ∈ Ico (0 : ℝ) 1, a x ≤ M_a) :
    TauCeti.Semigroups.ContractionSemigroup BeamEnergySpace :=
  (isMDissipative_beamGenerator ha_nn ha_cont ha_bdd).yosidaLimitSemigroup
    (by simpa using dense_beamGenerator_domain ha_nn ha_cont ha_bdd)

/-- The real generator of `beamSemigroup` is `(beamGenerator a).restrictScalars ℝ`. -/
@[simp]
theorem beamSemigroup_generator {a : ℝ → ℝ}
    (ha_nn : ∀ x ∈ Ico (0 : ℝ) 1, 0 ≤ a x) (ha_cont : ContinuousOn a (Ico (0 : ℝ) 1))
    {M_a : ℝ} (ha_bdd : ∀ x ∈ Ico (0 : ℝ) 1, a x ≤ M_a) :
    (beamSemigroup ha_nn ha_cont ha_bdd).toStronglyContinuousSemigroup.generator =
      (beamGenerator a).restrictScalars ℝ :=
  (isMDissipative_beamGenerator ha_nn ha_cont ha_bdd).yosidaLimitSemigroup_generator
    (by simpa using dense_beamGenerator_domain ha_nn ha_cont ha_bdd)

/-- `beamSemigroup` is complex-linear at every time `t ≥ 0`. -/
theorem beamSemigroup_isComplexLinear {a : ℝ → ℝ}
    (ha_nn : ∀ x ∈ Ico (0 : ℝ) 1, 0 ≤ a x) (ha_cont : ContinuousOn a (Ico (0 : ℝ) 1))
    {M_a : ℝ} (ha_bdd : ∀ x ∈ Ico (0 : ℝ) 1, a x ≤ M_a) :
    (beamSemigroup ha_nn ha_cont ha_bdd).toStronglyContinuousSemigroup.IsComplexLinear :=
  TauCeti.Semigroups.StronglyContinuousSemigroup.isComplexLinear_of_generator_eq_restrictScalars
    _ (beamSemigroup_generator ha_nn ha_cont ha_bdd)

/-- The complex generator of `beamSemigroup` is `beamGenerator a`. -/
@[simp]
theorem beamSemigroup_complexGenerator {a : ℝ → ℝ}
    (ha_nn : ∀ x ∈ Ico (0 : ℝ) 1, 0 ≤ a x) (ha_cont : ContinuousOn a (Ico (0 : ℝ) 1))
    {M_a : ℝ} (ha_bdd : ∀ x ∈ Ico (0 : ℝ) 1, a x ≤ M_a) :
    (beamSemigroup ha_nn ha_cont ha_bdd).toStronglyContinuousSemigroup.complexGenerator
      (beamSemigroup_isComplexLinear ha_nn ha_cont ha_bdd) = beamGenerator a :=
  TauCeti.Semigroups.StronglyContinuousSemigroup.complexGenerator_eq_of_generator_eq_restrictScalars
    _ (beamSemigroup_isComplexLinear ha_nn ha_cont ha_bdd)
    (beamSemigroup_generator ha_nn ha_cont ha_bdd)

/-- Uniqueness of the Cauchy problem solution: any strongly continuous semigroup on `ℋ` with real
generator `(beamGenerator a).restrictScalars ℝ` coincides with `beamSemigroup`. -/
theorem beamSemigroup_unique {a : ℝ → ℝ}
    (ha_nn : ∀ x ∈ Ico (0 : ℝ) 1, 0 ≤ a x) (ha_cont : ContinuousOn a (Ico (0 : ℝ) 1))
    {M_a : ℝ} (ha_bdd : ∀ x ∈ Ico (0 : ℝ) 1, a x ≤ M_a)
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup BeamEnergySpace)
    (hgen : S.generator = (beamGenerator a).restrictScalars ℝ) :
    S = (beamSemigroup ha_nn ha_cont ha_bdd).toStronglyContinuousSemigroup :=
  TauCeti.Semigroups.StronglyContinuousSemigroup.eq_of_generator_eq
    (hgen.trans (beamSemigroup_generator ha_nn ha_cont ha_bdd).symm)

/-- Classical Cauchy problem well-posedness: for every `U₀ ∈ 𝒟(𝒜)`, `U(t) = e^{t𝒜} U₀` is the
unique solution in `C([0, ∞), 𝒟(𝒜)) ∩ C¹([0, ∞), ℋ)` to `U'(t) = 𝒜 U(t)` with `U(0) = U₀`. -/
theorem beamCauchyProblem_exists_unique {a : ℝ → ℝ}
    (ha_nn : ∀ x ∈ Ico (0 : ℝ) 1, 0 ≤ a x) (ha_cont : ContinuousOn a (Ico (0 : ℝ) 1))
    {M_a : ℝ} (ha_bdd : ∀ x ∈ Ico (0 : ℝ) 1, a x ≤ M_a)
    (U₀ : (beamGenerator a).domain) :
    let U : ℝ → BeamEnergySpace := fun t ↦
      (beamSemigroup ha_nn ha_cont ha_bdd).toStronglyContinuousSemigroup.realOperator
        t (U₀ : BeamEnergySpace)
    U 0 = (U₀ : BeamEnergySpace) ∧
    ContinuousOn U (Ici 0) ∧
    (∀ t ∈ Ici (0 : ℝ), U t ∈ (beamGenerator a).domain) ∧
    (∀ t ∈ Ici (0 : ℝ), ∀ hUt : U t ∈ (beamGenerator a).domain,
      HasDerivWithinAt U (beamGenerator a ⟨U t, hUt⟩) (Ici 0) t) ∧
    (∀ V : ℝ → BeamEnergySpace,
      V 0 = (U₀ : BeamEnergySpace) →
      (∀ t ∈ Ici (0 : ℝ), V t ∈ (beamGenerator a).domain) →
      (∀ t ∈ Ici (0 : ℝ), ∀ hVt : V t ∈ (beamGenerator a).domain,
        HasDerivWithinAt V (beamGenerator a ⟨V t, hVt⟩) (Ici 0) t) →
      ∀ t ∈ Ici (0 : ℝ), V t = U t) := by
  intro U
  let S := (beamSemigroup ha_nn ha_cont ha_bdd).toStronglyContinuousSemigroup
  have hU0 : U 0 = (U₀ : BeamEnergySpace) :=
    S.realOperator_zero_apply (U₀ : BeamEnergySpace)
  have hU₀_dom : (U₀ : BeamEnergySpace) ∈ S.domain := by
    rw [← S.generator_domain, beamSemigroup_generator ha_nn ha_cont ha_bdd]
    exact (LinearPMap.mem_restrictScalars_domain ℝ _).mpr U₀.2
  have hdom : ∀ t ∈ Ici (0 : ℝ), U t ∈ (beamGenerator a).domain := by
    intro t _
    have hinv := S.realOperator_mem_domain (s := t) hU₀_dom
    rw [← S.generator_domain, beamSemigroup_generator ha_nn ha_cont ha_bdd] at hinv
    exact (LinearPMap.mem_restrictScalars_domain ℝ _).mp hinv
  have hderiv : ∀ t ∈ Ici (0 : ℝ), ∀ hUt : U t ∈ (beamGenerator a).domain,
      HasDerivWithinAt U (beamGenerator a ⟨U t, hUt⟩) (Ici 0) t := by
    intro t ht hUt
    have hd := S.realOperator_hasDerivWithinAt_Ici ⟨(U₀ : BeamEnergySpace), hU₀_dom⟩ ht
    have hgen_t : ∀ (h1 : U t ∈ S.generator.domain),
        S.generator ⟨U t, h1⟩ = beamGenerator a ⟨U t, hUt⟩ := by
      rw [beamSemigroup_generator ha_nn ha_cont ha_bdd]
      intro h1
      exact (beamGenerator a).restrictScalars_apply ℝ ⟨U t, h1⟩
    rwa [hgen_t] at hd
  have hcont : ContinuousOn U (Ici 0) :=
    fun t ht ↦ (hderiv t ht (hdom t ht)).continuousWithinAt
  refine ⟨hU0, hcont, hdom, hderiv, fun V hV0 hVdom hVderiv t ht ↦ ?_⟩
  let W : ℝ → BeamEnergySpace := fun s ↦ V s - U s
  have hW_dom : ∀ s ∈ Ici (0 : ℝ), W s ∈ (beamGenerator a).domain :=
    fun s hs ↦ Submodule.sub_mem _ (hVdom s hs) (hdom s hs)
  have hW_deriv : ∀ s ∈ Ici (0 : ℝ), ∀ hWs : W s ∈ (beamGenerator a).domain,
      HasDerivWithinAt W (beamGenerator a ⟨W s, hWs⟩) (Ici 0) s := by
    intro s hs hWs
    have hd := (hVderiv s hs (hVdom s hs)).sub (hderiv s hs (hdom s hs))
    have hsub : beamGenerator a ⟨V s, hVdom s hs⟩ - beamGenerator a ⟨U s, hdom s hs⟩ =
        beamGenerator a ⟨W s, hWs⟩ := by
      rw [← (beamGenerator a).map_sub]
      congr 1
    rwa [hsub] at hd
  have hW_cont : ContinuousOn W (Ici 0) :=
    fun s hs ↦ (hW_deriv s hs (hW_dom s hs)).continuousWithinAt
  have hnorm_cont : ContinuousOn (fun s : ℝ ↦ ‖W s‖ ^ 2) (Ici 0) :=
    (hW_cont.norm).pow 2
  classical
  let f' : ℝ → ℝ := fun s ↦
    if hs : s ∈ Ici (0 : ℝ) then
      2 * (⟪beamGenerator a ⟨W s, hW_dom s hs⟩, W s⟫_ℂ).re
    else 0
  have hnorm_deriv : ∀ s ∈ interior (Ici (0 : ℝ)),
      HasDerivWithinAt (fun r : ℝ ↦ ‖W r‖ ^ 2) (f' s) (interior (Ici (0 : ℝ))) s := by
    intro s hs
    have hs_ici : s ∈ Ici (0 : ℝ) := interior_subset hs
    rw [interior_Ici] at hs
    have hf's : f' s = 2 * (⟪beamGenerator a ⟨W s, hW_dom s hs_ici⟩, W s⟫_ℂ).re := by
      dsimp only [f']
      split_ifs; rfl
    rw [hf's]
    have hWs_deriv : HasDerivAt W (beamGenerator a ⟨W s, hW_dom s hs_ici⟩) s :=
      (hW_deriv s hs_ici (hW_dom s hs_ici)).hasDerivAt (Ici_mem_nhds hs)
    have hinner_deriv : HasDerivAt (fun r : ℝ ↦ ⟪W r, W r⟫_ℂ)
        (⟪W s, beamGenerator a ⟨W s, hW_dom s hs_ici⟩⟫_ℂ +
          ⟪beamGenerator a ⟨W s, hW_dom s hs_ici⟩, W s⟫_ℂ) s := by
      have hfd := (hWs_deriv.hasFDerivAt.inner ℂ hWs_deriv.hasFDerivAt).hasDerivAt
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        fderivInnerCLM_apply, HasDerivAt.hasFDerivAt, ContinuousLinearMap.toSpanSingleton_apply,
        one_smul] using hfd
    have hnorm_sq : HasDerivAt (fun r : ℝ ↦ ‖W r‖ ^ 2)
        (2 * (⟪beamGenerator a ⟨W s, hW_dom s hs_ici⟩, W s⟫_ℂ).re) s := by
      have hfun : (fun r : ℝ ↦ ‖W r‖ ^ 2) = fun r : ℝ ↦ (⟪W r, W r⟫_ℂ).re := by
        ext r
        rw [inner_self_eq_norm_sq_to_K]
        norm_cast
      rw [hfun]
      refine (Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hinner_deriv).congr_deriv ?_
      simp only [Complex.reCLM_apply, Complex.add_re]
      have hconj : (⟪W s, beamGenerator a ⟨W s, hW_dom s hs_ici⟩⟫_ℂ).re =
          (⟪beamGenerator a ⟨W s, hW_dom s hs_ici⟩, W s⟫_ℂ).re := by
        rw [← inner_conj_symm, Complex.conj_re]
      linarith
    exact hnorm_sq.hasDerivWithinAt
  have hnorm_anti : AntitoneOn (fun s : ℝ ↦ ‖W s‖ ^ 2) (Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hnorm_cont hnorm_deriv ?_
    intro s hs
    have hs' : s ∈ Ici (0 : ℝ) := interior_subset hs
    have hf's : f' s = 2 * (⟪beamGenerator a ⟨W s, hW_dom s hs'⟩, W s⟫_ℂ).re := by
      dsimp only [f']
      split_ifs; rfl
    rw [hf's]
    obtain ⟨vH, _, _, hv, _, _⟩ := mem_beamGenerator_domain_iff.mp (hW_dom s hs')
    rw [re_inner_beamGenerator_self ha_nn ha_cont ⟨W s, hW_dom s hs'⟩ hv]
    have hnn : 0 ≤ ∫ x in Ioo (0 : ℝ) 1, a x * ‖(vH.1 : BeamL2) x‖ ^ 2 :=
      setIntegral_nonneg measurableSet_Ioo fun x hx ↦
        mul_nonneg (ha_nn x ⟨hx.1.le, hx.2⟩) (sq_nonneg _)
    linarith
  have hle : ‖W t‖ ^ 2 ≤ ‖W 0‖ ^ 2 := hnorm_anti (mem_Ici.mpr (le_refl 0)) ht (mem_Ici.mp ht)
  have hW0 : W 0 = 0 := by simp [W, hV0, hU0]
  rw [hW0, norm_zero, sq_eq_zero_iff.mpr rfl] at hle
  have hWt0 : W t = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (W t)])
  exact sub_eq_zero.mp hWt0

/-- Energy dissipation law: for any initial state `U₀ ∈ 𝒟(𝒜)` and time `t > 0`, the natural
energy `E(t) = ½ ‖e^{t𝒜} U₀‖_ℋ²` has derivative `E'(t) = -∫_0^1 a(x) ‖v''(x, t)‖² dx`. -/
theorem hasDerivAt_half_norm_sq_beamSemigroup {a : ℝ → ℝ}
    (ha_nn : ∀ x ∈ Ico (0 : ℝ) 1, 0 ≤ a x) (ha_cont : ContinuousOn a (Ico (0 : ℝ) 1))
    {M_a : ℝ} (ha_bdd : ∀ x ∈ Ico (0 : ℝ) 1, a x ≤ M_a)
    (U₀ : (beamGenerator a).domain) {t : ℝ} (ht : 0 < t)
    {vH : BeamH2Zero}
    (hv : (vH.toBeamL2 : ℝ → ℂ) =ᵐ[beamMeasure]
      ((WithLp.ofLp ((beamSemigroup ha_nn ha_cont ha_bdd).toStronglyContinuousSemigroup.realOperator
        t (U₀ : BeamEnergySpace))).2 : ℝ → ℂ)) :
    HasDerivAt
      (fun s : ℝ ↦ (1 / 2 : ℝ) *
        ‖(beamSemigroup ha_nn ha_cont ha_bdd).toStronglyContinuousSemigroup.realOperator
          s (U₀ : BeamEnergySpace)‖ ^ 2)
      (-∫ x in Ioo (0 : ℝ) 1, a x * ‖(vH.1 : BeamL2) x‖ ^ 2) t := by
  let S := (beamSemigroup ha_nn ha_cont ha_bdd).toStronglyContinuousSemigroup
  have hU₀_dom : (U₀ : BeamEnergySpace) ∈ S.domain := by
    rw [← S.generator_domain, beamSemigroup_generator ha_nn ha_cont ha_bdd]
    exact (LinearPMap.mem_restrictScalars_domain ℝ _).mpr U₀.2
  have hUt_Sdom : S.realOperator t (U₀ : BeamEnergySpace) ∈ S.domain :=
    S.realOperator_mem_domain hU₀_dom
  have hUt_dom : S.realOperator t (U₀ : BeamEnergySpace) ∈ (beamGenerator a).domain := by
    have hinv := hUt_Sdom
    rw [← S.generator_domain, beamSemigroup_generator ha_nn ha_cont ha_bdd] at hinv
    exact (LinearPMap.mem_restrictScalars_domain ℝ _).mp hinv
  have hderiv_U : HasDerivAt (fun s : ℝ ↦ S.realOperator s (U₀ : BeamEnergySpace))
      (beamGenerator a ⟨S.realOperator t (U₀ : BeamEnergySpace), hUt_dom⟩) t := by
    have hd := (S.realOperator_hasDerivWithinAt_Ici
      ⟨(U₀ : BeamEnergySpace), hU₀_dom⟩ ht.le).hasDerivAt (Ici_mem_nhds ht)
    have hgen_t : ∀ (h1 : S.realOperator t (U₀ : BeamEnergySpace) ∈ S.generator.domain),
        S.generator ⟨S.realOperator t (U₀ : BeamEnergySpace), h1⟩ =
        beamGenerator a ⟨S.realOperator t (U₀ : BeamEnergySpace), hUt_dom⟩ := by
      rw [beamSemigroup_generator ha_nn ha_cont ha_bdd]
      intro h1
      exact (beamGenerator a).restrictScalars_apply ℝ ⟨S.realOperator t (U₀ : BeamEnergySpace), h1⟩
    rwa [hgen_t] at hd
  have hinner_deriv : HasDerivAt
      (fun s : ℝ ↦ ⟪S.realOperator s (U₀ : BeamEnergySpace),
        S.realOperator s (U₀ : BeamEnergySpace)⟫_ℂ)
      (⟪S.realOperator t (U₀ : BeamEnergySpace),
        beamGenerator a ⟨S.realOperator t (U₀ : BeamEnergySpace), hUt_dom⟩⟫_ℂ +
       ⟪beamGenerator a ⟨S.realOperator t (U₀ : BeamEnergySpace), hUt_dom⟩,
        S.realOperator t (U₀ : BeamEnergySpace)⟫_ℂ) t := by
    have hfd := (hderiv_U.hasFDerivAt.inner ℂ hderiv_U.hasFDerivAt).hasDerivAt
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      fderivInnerCLM_apply, HasDerivAt.hasFDerivAt, ContinuousLinearMap.toSpanSingleton_apply,
      one_smul] using hfd
  have hnorm_sq : HasDerivAt
      (fun s : ℝ ↦ ‖S.realOperator s (U₀ : BeamEnergySpace)‖ ^ 2)
      (2 * (⟪beamGenerator a ⟨S.realOperator t (U₀ : BeamEnergySpace), hUt_dom⟩,
        S.realOperator t (U₀ : BeamEnergySpace)⟫_ℂ).re) t := by
    have hfun : (fun s : ℝ ↦ ‖S.realOperator s (U₀ : BeamEnergySpace)‖ ^ 2) =
        fun s : ℝ ↦ (⟪S.realOperator s (U₀ : BeamEnergySpace),
          S.realOperator s (U₀ : BeamEnergySpace)⟫_ℂ).re := by
      ext s
      rw [inner_self_eq_norm_sq_to_K]
      norm_cast
    rw [hfun]
    refine (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hinner_deriv).congr_deriv ?_
    simp only [Complex.reCLM_apply, Complex.add_re]
    have hconj : (⟪S.realOperator t (U₀ : BeamEnergySpace),
        beamGenerator a ⟨S.realOperator t (U₀ : BeamEnergySpace), hUt_dom⟩⟫_ℂ).re =
        (⟪beamGenerator a ⟨S.realOperator t (U₀ : BeamEnergySpace), hUt_dom⟩,
        S.realOperator t (U₀ : BeamEnergySpace)⟫_ℂ).re := by
      rw [← inner_conj_symm, Complex.conj_re]
    linarith
  have hhalf := hnorm_sq.const_mul (1 / 2 : ℝ)
  refine hhalf.congr_deriv ?_
  rw [re_inner_beamGenerator_self ha_nn ha_cont _ hv]
  ring

end SemigroupGeneration

end Papers.arxiv_2111_06431
