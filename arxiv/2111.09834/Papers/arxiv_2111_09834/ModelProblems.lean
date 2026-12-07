module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jehanzeb Chaudhry, Don Estep, Trevor
   Giannini, Zachary Stevens, Simon Tavener, "Error estimation for the time to a threshold value
   in evolutionary partial differential equations", arXiv:2111.09834v3,
   https://arxiv.org/abs/2111.09834, DOI: https://doi.org/10.1007/s10543-023-00947-1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_09834.GeneralHeat
public import TauCeti.Analysis.Sobolev.W1p.Interval.Representative
import TauCeti.Analysis.Sobolev.W1p.Interval.Trace

/-!
# Model Problems: 1D Heat Equation and 1D Linearized Shallow Water Equations

Formalization of Section 4 (`\S 4.1` Heat equation and `\S 4.2` 1D linearized shallow water
equations) of Chaudhry, Estep, Giannini, Stevens, and Tavener, *"Error estimation for the time to a
threshold value in evolutionary partial differential equations"*
(`PDE_NSQOI_BIT.tex`).

The general open-domain heat equation on `Ω ⊂ ℝⁿ` (`\S 4.1`, `PDE_NSQOI_BIT.tex`, line 429)
is formalized in `Papers.arxiv_2111_09834.GeneralHeat` (`*On`), which is re-exported here;
Section 1 of this module provides the concrete 1D specialization on `Ω = (0, D)` matching the
abstract, introduction, and `\S 5` numerical examples.

## Main declarations

* **1D Heat equation (`\S 4.1`, `eq:heat`, `eq:heat_weak`, `heat_error`, `heat_adj`,
  `heat_adj_inits`; general `Ω ⊂ ℝⁿ` versions `*On` in `GeneralHeat`)**:
  `heatDomain`, `HeatSpace`, `heatEmbed`, `heatGradL`, `heatLaplacian`,
  `mem_domain_heatLaplacian_iff`, `heatLaplacian_apply_eq`, `heat_ibp`, `heatLaplacian_symm`,
  `heatNegDerivAdjoint`, `hasFormalAdjoint_heatLaplacian`, `hasOperatorSplit_heat`,
  `heat_strong_of_weak`, `heat_weak_of_strong`, `heat_error_rep`, `heat_computable_estimate`,
  `firstAdjointInit_heat`, `secondAdjointInit_heat`, `thirdAdjointInit_heat`,
  `adjointEstimate_second_heat`.
* **1D linearized shallow water equations (`\S 4.2`, `eq:SWE`, `eq:SWE_lin`, `eq:SWE_weak`,
  `eq:SWE_L`, `eq:SWE_error`, `eq:SWE_adj`, `eq:SWE_adj_inits`)**:
  `SWECoord`, `SWESpace`, `swePairLp`, `sweEmbed`, `sweNonlinearFlux`, `sweMeanDepth`,
  `sweFluxMatrix`, `sweFluxMatrixTranspose`, `sweFluxMul`, `sweFluxTransposeMul`,
  `w1pMulInterval`, `sweDepthMulGrad`, `sweOpL`, `HasSWEWeakForm`,
  `hasSWEWeakForm_iff_hasWeakTimeEvoForm`, `swe_error_rep_linear`, `swe_adjoint_ibp`,
  `spatialInner_sweOpL_eq_adjoint`, `sweAdjointInit1`, `sweAdjointInit2`,
  `spatialInner_sweAdjointInit2_eq`.

## Source correspondence

`PDE_NSQOI_BIT.tex`: `\S 4.1` (general `Ω ⊂ ℝⁿ` in `GeneralHeat.lean`, 1D `(0, D)` specialization
below), `\S 4.2`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2111_09834

open MeasureTheory Set Filter TopologicalSpace intervalIntegral
open scoped BigOperators ENNReal InnerProductSpace LinearPMap Matrix Topology

private theorem intervalIntegral_eq_setIntegral_Ioo {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) :
    ∫ t in a..b, f t = ∫ t in Set.Ioo a b, f t ∂volume := by
  rw [intervalIntegral.integral_of_le hab, MeasureTheory.integral_Ioc_eq_integral_Ioo]

private theorem memLp_continuousOn_Ioo {a b : ℝ} {u : ℝ → ℝ} (hc : ContinuousOn u (Set.Icc a b)) :
    MemLp u 2 (volume.restrict (Set.Ioo a b)) := by
  have hfin : IsFiniteMeasure (volume.restrict (Set.Ioo a b)) := ⟨by simp⟩
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  exact MemLp.of_eNorm_bound ((hc.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)
    ENNReal.ofReal_ne_top ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hC t (Ioo_subset_Icc_self ht)))

private theorem integrableOn_Ioo_of_memLp_two {a b : ℝ} {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Set.Ioo a b))) :
    IntegrableOn f (Set.Ioo a b) volume := by
  have hfin : IsFiniteMeasure (volume.restrict (Set.Ioo a b)) := ⟨by simp⟩
  exact hf.integrable one_le_two

/-! ### 1. 1D Heat Equation on `(0, D)` (`\S 4.1`; general `Ω ⊂ ℝⁿ` in `GeneralHeat`) -/

section HeatEquation

/-- Open 1D spatial domain `Ω = (0, D)`. -/
abbrev heatDomain {D : ℝ} (_hD : 0 < D) : Opens ℝ := ⟨Set.Ioo 0 D, isOpen_Ioo⟩

/-- Homogeneous Dirichlet Sobolev space `H₀¹(0, D)` for the 1D heat equation. -/
abbrev HeatSpace {D : ℝ} (hD : 0 < D) := TauCeti.W1p0 volume (heatDomain hD) 2

private theorem w1p_value_add {D : ℝ} (hD : 0 < D)
    (u v : TauCeti.W1p volume (heatDomain hD) 2) :
    TauCeti.W1p.value (u + v) = TauCeti.W1p.value u + TauCeti.W1p.value v := by
  rw [← TauCeti.W1p.valueL_apply, ← TauCeti.W1p.valueL_apply, ← TauCeti.W1p.valueL_apply, map_add]

private theorem w1p_value_zero {D : ℝ} (hD : 0 < D) :
    TauCeti.W1p.value (0 : TauCeti.W1p volume (heatDomain hD) 2) = 0 := by
  rw [← TauCeti.W1p.valueL_apply, map_zero]

private theorem w1p_value_smul {D : ℝ} (hD : 0 < D) (c : ℝ)
    (u : TauCeti.W1p volume (heatDomain hD) 2) :
    TauCeti.W1p.value (c • u) = c • TauCeti.W1p.value u := by
  rw [← TauCeti.W1p.valueL_apply, ← TauCeti.W1p.valueL_apply, map_smul]

private theorem w1p_gradient_add {D : ℝ} (hD : 0 < D)
    (u v : TauCeti.W1p volume (heatDomain hD) 2) :
    TauCeti.W1p.gradient (u + v) = TauCeti.W1p.gradient u + TauCeti.W1p.gradient v := by
  rw [← TauCeti.W1p.gradientL_apply, ← TauCeti.W1p.gradientL_apply,
    ← TauCeti.W1p.gradientL_apply, map_add]

private theorem w1p_gradient_zero {D : ℝ} (hD : 0 < D) :
    TauCeti.W1p.gradient (0 : TauCeti.W1p volume (heatDomain hD) 2) = 0 := by
  rw [← TauCeti.W1p.gradientL_apply, map_zero]

private theorem w1p_gradient_smul {D : ℝ} (hD : 0 < D) (c : ℝ)
    (u : TauCeti.W1p volume (heatDomain hD) 2) :
    TauCeti.W1p.gradient (c • u) = c • TauCeti.W1p.gradient u := by
  rw [← TauCeti.W1p.gradientL_apply, ← TauCeti.W1p.gradientL_apply, map_smul]

/-- Canonical `L²(0, D)` embedding `ι : H₀¹(0, D) →L[ℝ] L²(0, D)`. -/
def heatEmbed {D : ℝ} (hD : 0 < D) :
    HeatSpace hD →L[ℝ] Lp ℝ 2 (volume.restrict (heatDomain hD : Set ℝ)) :=
  TauCeti.W1p0.valueL

theorem heatEmbed_def {D : ℝ} (hD : 0 < D) :
    heatEmbed hD = TauCeti.W1p0.valueL := by simp only [heatEmbed]

theorem heatEmbed_apply {D : ℝ} (hD : 0 < D) (u : HeatSpace hD) :
    heatEmbed hD u = TauCeti.W1p.value (u : TauCeti.W1p volume (heatDomain hD) 2) :=
  TauCeti.W1p0.valueL_apply u

/-- Weak spatial derivative operator `L₁ = L₂ = ∇ : H₀¹(0, D) →L[ℝ] L²(0, D)`. -/
def heatGradL {D : ℝ} (hD : 0 < D) :
    HeatSpace hD →L[ℝ] Lp ℝ 2 (volume.restrict (heatDomain hD : Set ℝ)) :=
  TauCeti.W1p.gradientL.comp
    (TauCeti.w1p0Submodule volume (heatDomain hD) 2).toSubmodule.subtypeL

theorem heatGradL_def {D : ℝ} (hD : 0 < D) :
    heatGradL hD = TauCeti.W1p.gradientL.comp
      (TauCeti.w1p0Submodule volume (heatDomain hD) 2).toSubmodule.subtypeL := by
  simp only [heatGradL]

theorem heatGradL_apply {D : ℝ} (hD : 0 < D) (u : HeatSpace hD) :
    heatGradL hD u = TauCeti.W1p.gradient (u : TauCeti.W1p volume (heatDomain hD) 2) :=
  TauCeti.W1p.gradientL_apply _

private def heatLaplacianDomainSubmodule {D : ℝ} (hD : 0 < D) : Submodule ℝ (HeatSpace hD) where
  carrier := {u : HeatSpace hD |
    ∃ g : TauCeti.W1p volume (heatDomain hD) 2,
      TauCeti.W1p.value g = TauCeti.W1p.gradient (u : TauCeti.W1p volume (heatDomain hD) 2)}
  add_mem' := by
    rintro u v ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩
    exact ⟨g₁ + g₂, by
      rw [w1p_value_add, hg₁, hg₂, Submodule.coe_add, w1p_gradient_add]⟩
  zero_mem' := ⟨0, by rw [w1p_value_zero, Submodule.coe_zero, w1p_gradient_zero]⟩
  smul_mem' := by
    rintro c u ⟨g, hg⟩
    exact ⟨c • g, by
      rw [w1p_value_smul, hg, Submodule.coe_smul_of_tower, w1p_gradient_smul]⟩

private def heatLaplacianWitness {D : ℝ} (hD : 0 < D) {u : HeatSpace hD}
    (hu : u ∈ heatLaplacianDomainSubmodule hD) : TauCeti.W1p volume (heatDomain hD) 2 :=
  Classical.choose hu

private theorem heatLaplacianWitness_spec {D : ℝ} (hD : 0 < D) {u : HeatSpace hD}
    (hu : u ∈ heatLaplacianDomainSubmodule hD) :
    TauCeti.W1p.value (heatLaplacianWitness hD hu) =
      TauCeti.W1p.gradient (u : TauCeti.W1p volume (heatDomain hD) 2) :=
  Classical.choose_spec hu

private theorem heatLaplacianWitness_add {D : ℝ} (hD : 0 < D)
    {u v : HeatSpace hD} (hu : u ∈ heatLaplacianDomainSubmodule hD)
    (hv : v ∈ heatLaplacianDomainSubmodule hD)
    (huv : u + v ∈ heatLaplacianDomainSubmodule hD) :
    heatLaplacianWitness hD huv =
      heatLaplacianWitness hD hu + heatLaplacianWitness hD hv := by
  apply TauCeti.W1p.ext_value
  rw [heatLaplacianWitness_spec, w1p_value_add, heatLaplacianWitness_spec,
    heatLaplacianWitness_spec]
  exact w1p_gradient_add hD (u : TauCeti.W1p volume (heatDomain hD) 2)
    (v : TauCeti.W1p volume (heatDomain hD) 2)

private theorem heatLaplacianWitness_smul {D : ℝ} (hD : 0 < D) (c : ℝ)
    {u : HeatSpace hD} (hu : u ∈ heatLaplacianDomainSubmodule hD)
    (hcu : c • u ∈ heatLaplacianDomainSubmodule hD) :
    heatLaplacianWitness hD hcu = c • heatLaplacianWitness hD hu := by
  apply TauCeti.W1p.ext_value
  rw [heatLaplacianWitness_spec, w1p_value_smul, heatLaplacianWitness_spec]
  exact w1p_gradient_smul hD c (u : TauCeti.W1p volume (heatDomain hD) 2)

/-- Strong negative 1D Laplacian `L = -∇² = -∂_{xx}` on `H₀¹(0, D) ∩ H²(0, D)`. -/
def heatLaplacian {D : ℝ} (hD : 0 < D) :
    HeatSpace hD →ₗ.[ℝ] Lp ℝ 2 (volume.restrict (heatDomain hD : Set ℝ)) :=
  LinearPMap.mk (heatLaplacianDomainSubmodule hD)
    { toFun := fun u ↦ -TauCeti.W1p.gradient (heatLaplacianWitness hD u.2)
      map_add' := fun u v ↦ by
        rw [heatLaplacianWitness_add hD u.2 v.2 (u + v).2, w1p_gradient_add hD, neg_add]
      map_smul' := fun c u ↦ by
        rw [heatLaplacianWitness_smul hD c u.2 (c • u).2, w1p_gradient_smul hD,
          RingHom.id_apply, smul_neg] }

theorem mem_domain_heatLaplacian_iff {D : ℝ} (hD : 0 < D) (u : HeatSpace hD) :
    u ∈ (heatLaplacian hD).domain ↔
      ∃ g : TauCeti.W1p volume (heatDomain hD) 2,
        TauCeti.W1p.value g = TauCeti.W1p.gradient (u : TauCeti.W1p volume (heatDomain hD) 2) :=
  Iff.rfl

theorem heatLaplacian_apply_eq {D : ℝ} (hD : 0 < D) {u : HeatSpace hD}
    (hu : u ∈ (heatLaplacian hD).domain) {g : TauCeti.W1p volume (heatDomain hD) 2}
    (hg : TauCeti.W1p.value g = TauCeti.W1p.gradient (u : TauCeti.W1p volume (heatDomain hD) 2)) :
    heatLaplacian hD ⟨u, hu⟩ = -TauCeti.W1p.gradient g := by
  have huniq : heatLaplacianWitness hD hu = g :=
    TauCeti.W1p.ext_value ((heatLaplacianWitness_spec hD hu).trans hg.symm)
  change -TauCeti.W1p.gradient (heatLaplacianWitness hD hu) = -TauCeti.W1p.gradient g
  rw [huniq]

/-- Integration by parts `(∇u, ∇v) = (-∇²u, v)` on `(0, D)` for `u ∈ D(L)` and `v ∈ H₀¹(0, D)`. -/
theorem heat_ibp {D : ℝ} (hD : 0 < D) {u : HeatSpace hD} (hu : u ∈ (heatLaplacian hD).domain)
    (v : HeatSpace hD) :
    spatialInner volume (heatDomain hD) (heatGradL hD u) (heatGradL hD v) =
      spatialInner volume (heatDomain hD) (heatLaplacian hD ⟨u, hu⟩) (heatEmbed hD v) := by
  obtain ⟨g, hg⟩ := (mem_domain_heatLaplacian_iff hD u).mp hu
  rw [heatLaplacian_apply_eq hD hu hg]
  have hibp := TauCeti.W1p.integral_intervalRepresentativeL_mul_gradient_eq_sub hD g
    (v : TauCeti.W1p volume (heatDomain hD) 2)
  have htrace : TauCeti.W1p.intervalTraceL hD (v : TauCeti.W1p volume (heatDomain hD) 2) = 0 :=
    TauCeti.W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule hD v.2
  rw [htrace] at hibp
  simp only [Prod.snd_zero, Prod.fst_zero, mul_zero, sub_self, zero_sub] at hibp
  rw [spatialInner_eq_setIntegral_mul, spatialInner_eq_setIntegral_mul]
  simp only [heatDomain, TopologicalSpace.Opens.coe_mk]
  rw [← intervalIntegral_eq_setIntegral_Ioo hD.le, ← intervalIntegral_eq_setIntegral_Ioo hD.le]
  have hlhs : ∫ t in (0 : ℝ)..D, heatGradL hD u t * heatGradL hD v t =
      ∫ t in (0 : ℝ)..D, TauCeti.W1p.intervalRepresentativeL hD g (projIcc 0 D hD.le t) *
        TauCeti.W1p.gradient (v : TauCeti.W1p volume (heatDomain hD) 2) t := by
    rw [intervalIntegral_eq_setIntegral_Ioo hD.le, intervalIntegral_eq_setIntegral_Ioo hD.le]
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL hD g] with t ht
    rw [heatGradL_apply, ← hg, ht, heatGradL_apply]
  have hrhs : ∫ t in (0 : ℝ)..D, (-TauCeti.W1p.gradient g) t * heatEmbed hD v t =
      -∫ t in (0 : ℝ)..D, TauCeti.W1p.gradient g t *
        TauCeti.W1p.intervalRepresentativeL hD (v : TauCeti.W1p volume (heatDomain hD) 2)
          (projIcc 0 D hD.le t) := by
    rw [← intervalIntegral.integral_neg, intervalIntegral_eq_setIntegral_Ioo hD.le,
      intervalIntegral_eq_setIntegral_Ioo hD.le]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_neg (TauCeti.W1p.gradient g),
      TauCeti.W1p.value_ae_eq_intervalRepresentativeL hD
        (v : TauCeti.W1p volume (heatDomain hD) 2)] with t hneg hv
    rw [hneg, Pi.neg_apply, heatEmbed_apply, hv, neg_mul]
  rw [hlhs, hrhs, hibp]

/-- Symmetry `(-∇²u, v) = (u, -∇²v)` of `heatLaplacian` on `D(L) × D(L)`. -/
theorem heatLaplacian_symm {D : ℝ} (hD : 0 < D) {u v : HeatSpace hD}
    (hu : u ∈ (heatLaplacian hD).domain) (hv : v ∈ (heatLaplacian hD).domain) :
    spatialInner volume (heatDomain hD) (heatLaplacian hD ⟨u, hu⟩) (heatEmbed hD v) =
      spatialInner volume (heatDomain hD) (heatEmbed hD u) (heatLaplacian hD ⟨v, hv⟩) := by
  rw [← heat_ibp hD hu v, spatialInner_comm volume (heatDomain hD) (heatGradL hD u),
    heat_ibp hD hv u, spatialInner_comm]

private def heatNegDerivDomainSubmodule {D : ℝ} (hD : 0 < D) :
    Submodule ℝ (Lp ℝ 2 (volume.restrict (heatDomain hD : Set ℝ))) where
  carrier := {y : Lp ℝ 2 (volume.restrict (heatDomain hD : Set ℝ)) |
    ∃ g : TauCeti.W1p volume (heatDomain hD) 2, TauCeti.W1p.value g = y}
  add_mem' := by
    rintro y₁ y₂ ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩
    exact ⟨g₁ + g₂, by rw [w1p_value_add, hg₁, hg₂]⟩
  zero_mem' := ⟨0, w1p_value_zero hD⟩
  smul_mem' := by
    rintro c y ⟨g, hg⟩
    exact ⟨c • g, by rw [w1p_value_smul, hg]⟩

private def heatNegDerivWitness {D : ℝ} (hD : 0 < D)
    {y : Lp ℝ 2 (volume.restrict (heatDomain hD : Set ℝ))}
    (hy : y ∈ heatNegDerivDomainSubmodule hD) : TauCeti.W1p volume (heatDomain hD) 2 :=
  Classical.choose hy

private theorem heatNegDerivWitness_spec {D : ℝ} (hD : 0 < D)
    {y : Lp ℝ 2 (volume.restrict (heatDomain hD : Set ℝ))}
    (hy : y ∈ heatNegDerivDomainSubmodule hD) :
    TauCeti.W1p.value (heatNegDerivWitness hD hy) = y :=
  Classical.choose_spec hy

/-- Formal `L²(0, D)` adjoint `-d/dx` of `∇ : H₀¹(0, D) →L[ℝ] L²(0, D)` with domain `H¹(0, D)`. -/
def heatNegDerivAdjoint {D : ℝ} (hD : 0 < D) :
    Lp ℝ 2 (volume.restrict (heatDomain hD : Set ℝ)) →ₗ.[ℝ]
      Lp ℝ 2 (volume.restrict (heatDomain hD : Set ℝ)) :=
  LinearPMap.mk (heatNegDerivDomainSubmodule hD)
    { toFun := fun y ↦ -TauCeti.W1p.gradient (heatNegDerivWitness hD y.2)
      map_add' := fun y₁ y₂ ↦ by
        have huniq : heatNegDerivWitness hD (y₁ + y₂).2 =
            heatNegDerivWitness hD y₁.2 + heatNegDerivWitness hD y₂.2 :=
          TauCeti.W1p.ext_value (by
            rw [heatNegDerivWitness_spec, w1p_value_add, heatNegDerivWitness_spec,
              heatNegDerivWitness_spec]; rfl)
        rw [huniq, w1p_gradient_add, neg_add]
      map_smul' := fun c y ↦ by
        have huniq : heatNegDerivWitness hD (c • y).2 = c • heatNegDerivWitness hD y.2 :=
          TauCeti.W1p.ext_value (by
            rw [heatNegDerivWitness_spec, w1p_value_smul, heatNegDerivWitness_spec]; rfl)
        rw [huniq, w1p_gradient_smul, RingHom.id_apply, smul_neg] }

/-- Formal adjoint property `(y, ∇v) = (-y_x, v)` for `L₂ = ∇` on `H₀¹(0, D)`. -/
theorem hasFormalAdjoint_heatLaplacian {D : ℝ} (hD : 0 < D) :
    HasFormalAdjoint volume (heatDomain hD) (heatEmbed hD) (heatGradL hD)
      (heatNegDerivAdjoint hD) := by
  rw [hasFormalAdjoint_iff]
  intro y v
  obtain ⟨g, hg⟩ := y.2
  have huniq : heatNegDerivWitness hD y.2 = g :=
    TauCeti.W1p.ext_value ((heatNegDerivWitness_spec hD y.2).trans hg.symm)
  have happly : heatNegDerivAdjoint hD y = -TauCeti.W1p.gradient g := by
    change -TauCeti.W1p.gradient (heatNegDerivWitness hD y.2) = -TauCeti.W1p.gradient g
    rw [huniq]
  rw [happly]
  have hibp := TauCeti.W1p.integral_intervalRepresentativeL_mul_gradient_eq_sub hD g
    (v : TauCeti.W1p volume (heatDomain hD) 2)
  have htrace : TauCeti.W1p.intervalTraceL hD (v : TauCeti.W1p volume (heatDomain hD) 2) = 0 :=
    TauCeti.W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule hD v.2
  rw [htrace] at hibp
  simp only [Prod.snd_zero, Prod.fst_zero, mul_zero, sub_self, zero_sub] at hibp
  rw [spatialInner_eq_setIntegral_mul, spatialInner_eq_setIntegral_mul]
  change (∫ t in Set.Ioo 0 D, (y : Lp ℝ 2 (volume.restrict (heatDomain hD : Set ℝ))) t *
      heatGradL hD v t) =
    ∫ t in Set.Ioo 0 D, (-TauCeti.W1p.gradient g) t * heatEmbed hD v t
  rw [← intervalIntegral_eq_setIntegral_Ioo hD.le, ← intervalIntegral_eq_setIntegral_Ioo hD.le]
  have hlhs : ∫ t in (0 : ℝ)..D, (y : Lp ℝ 2 (volume.restrict (heatDomain hD : Set ℝ))) t *
      heatGradL hD v t =
      ∫ t in (0 : ℝ)..D, TauCeti.W1p.intervalRepresentativeL hD g (projIcc 0 D hD.le t) *
        TauCeti.W1p.gradient (v : TauCeti.W1p volume (heatDomain hD) 2) t := by
    rw [intervalIntegral_eq_setIntegral_Ioo hD.le, intervalIntegral_eq_setIntegral_Ioo hD.le]
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL hD g] with t ht
    rw [← hg, ht, heatGradL_apply]
  have hrhs : ∫ t in (0 : ℝ)..D, (-TauCeti.W1p.gradient g) t * heatEmbed hD v t =
      -∫ t in (0 : ℝ)..D, TauCeti.W1p.gradient g t *
        TauCeti.W1p.intervalRepresentativeL hD (v : TauCeti.W1p volume (heatDomain hD) 2)
          (projIcc 0 D hD.le t) := by
    rw [← intervalIntegral.integral_neg, intervalIntegral_eq_setIntegral_Ioo hD.le,
      intervalIntegral_eq_setIntegral_Ioo hD.le]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_neg (TauCeti.W1p.gradient g),
      TauCeti.W1p.value_ae_eq_intervalRepresentativeL hD
        (v : TauCeti.W1p volume (heatDomain hD) 2)] with t hneg hv
    rw [hneg, Pi.neg_apply, heatEmbed_apply, hv, neg_mul]
  rw [hlhs, hrhs, hibp]

/-- Operator splitting `L = L₂* L₁` with `L₁ = L₂ = ∇` and self-adjoint `L* = L = -∇²`. -/
theorem hasOperatorSplit_heat {D : ℝ} (hD : 0 < D) :
    HasOperatorSplit volume (heatDomain hD) (heatGradL hD) (heatNegDerivAdjoint hD)
      (heatLaplacian hD) := by
  rw [hasOperatorSplit_iff]
  intro u
  obtain ⟨g, hg⟩ := (mem_domain_heatLaplacian_iff hD u.1).mp u.2
  have hmem : heatGradL hD u.1 ∈ (heatNegDerivAdjoint hD).domain :=
    ⟨g, by rw [hg, heatGradL_apply]⟩
  refine ⟨hmem, ?_⟩
  have huniq : heatNegDerivWitness hD hmem = g :=
    TauCeti.W1p.ext_value ((heatNegDerivWitness_spec hD hmem).trans (by rw [hg, heatGradL_apply]))
  have happly : heatNegDerivAdjoint hD ⟨heatGradL hD u.1, hmem⟩ = -TauCeti.W1p.gradient g := by
    change -TauCeti.W1p.gradient (heatNegDerivWitness hD hmem) = -TauCeti.W1p.gradient g
    rw [huniq]
  rw [happly, heatLaplacian_apply_eq hD u.2 hg]

/-- Weak-to-strong recovery for the 1D heat equation (Section 4.1 weak form display → Eq. (31)).
-/
theorem heat_strong_of_weak {D T : ℝ} (hD : 0 < D) {u u_t : ℝ → HeatSpace hD}
    {f : HeatSpace hD → ℝ → Lp ℝ 2 (volume.restrict (heatDomain hD : Set ℝ))}
    (hw : HasWeakTimeEvoForm volume (heatDomain hD) (heatEmbed hD) (heatGradL hD)
      (heatGradL hD) T u u_t f)
    (hdom : ∀ t ∈ Set.Ioc 0 T, u t ∈ (heatLaplacian hD).domain) :
    HasStrongTimeEvoForm volume (heatDomain hD) (heatEmbed hD) (heatLaplacian hD) T u u_t f :=
  hasStrongTimeEvoForm_of_hasWeakTimeEvoForm volume (heatDomain hD) hw
    (hasFormalAdjoint_heatLaplacian hD) (hasOperatorSplit_heat hD)
    TauCeti.W1p0.denseRange_valueL_two hdom

/-- Strong-to-weak implication for the 1D heat equation
(Eq. (31) → Section 4.1 weak form display). -/
theorem heat_weak_of_strong {D T : ℝ} (hD : 0 < D) {u u_t : ℝ → HeatSpace hD}
    {f : HeatSpace hD → ℝ → Lp ℝ 2 (volume.restrict (heatDomain hD : Set ℝ))}
    (hs : HasStrongTimeEvoForm volume (heatDomain hD) (heatEmbed hD) (heatLaplacian hD)
      T u u_t f) :
    HasWeakTimeEvoForm volume (heatDomain hD) (heatEmbed hD) (heatGradL hD)
      (heatGradL hD) T u u_t f :=
  hasWeakTimeEvoForm_of_hasStrongTimeEvoForm volume (heatDomain hD) hs
    (hasFormalAdjoint_heatLaplacian hD) (hasOperatorSplit_heat hD)

/-- Exact QoI error representation for the 1D heat equation (`L₁ = L₂ = ∇`). -/
theorem heat_error_rep {D R τ T : ℝ} (hD : 0 < D) {f : ℝ → ℝ → ℝ → ℝ} {w : HeatSpace hD}
    {u u_t U : ℝ → HeatSpace hD} (hτ : 0 ≤ τ)
    (ht_t : thresholdTime (wQoI volume (heatDomain hD) (heatEmbed hD) w) u R τ T ∈
      crossingSet (wQoI volume (heatDomain hD) (heatEmbed hD) w) u R τ T)
    (ht_c : thresholdTime (wQoI volume (heatDomain hD) (heatEmbed hD) w) U R τ T ∈
      crossingSet (wQoI volume (heatDomain hD) (heatEmbed hD) w) U R τ T)
    (hw : HasWeakTimeEvoForm volume (heatDomain hD) (heatEmbed hD) (heatGradL hD)
      (heatGradL hD) T u u_t (reactionLp volume (heatDomain hD) (heatEmbed hD) f))
    (hu_mem : MemLp (fun x ↦ f (heatEmbed hD (u (thresholdTime
      (wQoI volume (heatDomain hD) (heatEmbed hD) w) U R τ T)) x) x
      (thresholdTime (wQoI volume (heatDomain hD) (heatEmbed hD) w) U R τ T)) 2
      (volume.restrict (heatDomain hD : Set ℝ)))
    (hU_mem : MemLp (fun x ↦ f (heatEmbed hD (U (thresholdTime
      (wQoI volume (heatDomain hD) (heatEmbed hD) w) U R τ T)) x) x
      (thresholdTime (wQoI volume (heatDomain hD) (heatEmbed hD) w) U R τ T)) 2
      (volume.restrict (heatDomain hD : Set ℝ)))
    (hJ_mem : MemLp (fun x ↦ reactionJacobian f (heatEmbed hD (U (thresholdTime
      (wQoI volume (heatDomain hD) (heatEmbed hD) w) U R τ T)) x) x
      (thresholdTime (wQoI volume (heatDomain hD) (heatEmbed hD) w) U R τ T)
      (heatEmbed hD (u (thresholdTime (wQoI volume (heatDomain hD) (heatEmbed hD) w) U R τ T) -
        U (thresholdTime (wQoI volume (heatDomain hD) (heatEmbed hD) w) U R τ T)) x)) 2
      (volume.restrict (heatDomain hD : Set ℝ)))
    (hJadj_mem : MemLp (fun x ↦ (reactionJacobian f (heatEmbed hD (U (thresholdTime
      (wQoI volume (heatDomain hD) (heatEmbed hD) w) U R τ T)) x) x
      (thresholdTime (wQoI volume (heatDomain hD) (heatEmbed hD) w) U R τ T)).adjoint
      (heatEmbed hD w x)) 2 (volume.restrict (heatDomain hD : Set ℝ)))
    (hdenom : errorRepDenom volume (heatDomain hD) (heatEmbed hD) (heatGradL hD)
      (heatGradL hD) f w u U
      (thresholdTime (wQoI volume (heatDomain hD) (heatEmbed hD) w) U R τ T) -
      spatialInner volume (heatDomain hD) (heatEmbed hD w) (reactionTaylorRem volume (heatDomain hD)
        (heatEmbed hD) f (u (thresholdTime (wQoI volume (heatDomain hD) (heatEmbed hD) w) U R τ T))
        (U (thresholdTime (wQoI volume (heatDomain hD) (heatEmbed hD) w) U R τ T))
        (thresholdTime (wQoI volume (heatDomain hD) (heatEmbed hD) w) U R τ T)) ≠ 0) :
    qoiError (thresholdTime (wQoI volume (heatDomain hD) (heatEmbed hD) w) u R τ T)
        (thresholdTime (wQoI volume (heatDomain hD) (heatEmbed hD) w) U R τ T) =
      (spatialInner volume (heatDomain hD) (heatEmbed hD w) (heatEmbed hD (u (thresholdTime
          (wQoI volume (heatDomain hD) (heatEmbed hD) w) U R τ T) -
          U (thresholdTime (wQoI volume (heatDomain hD) (heatEmbed hD) w) U R τ T))) +
        spatialInner volume (heatDomain hD) (heatEmbed hD w)
          (temporalTaylorRem (heatEmbed hD) u u_t
            (thresholdTime (wQoI volume (heatDomain hD) (heatEmbed hD) w) U R τ T)
            (thresholdTime (wQoI volume (heatDomain hD) (heatEmbed hD) w) u R τ T))) /
      (errorRepDenom volume (heatDomain hD) (heatEmbed hD) (heatGradL hD) (heatGradL hD) f w u U
          (thresholdTime (wQoI volume (heatDomain hD) (heatEmbed hD) w) U R τ T) -
        spatialInner volume (heatDomain hD) (heatEmbed hD w)
          (reactionTaylorRem volume (heatDomain hD) (heatEmbed hD) f
            (u (thresholdTime (wQoI volume (heatDomain hD) (heatEmbed hD) w) U R τ T))
            (U (thresholdTime (wQoI volume (heatDomain hD) (heatEmbed hD) w) U R τ T))
            (thresholdTime (wQoI volume (heatDomain hD) (heatEmbed hD) w) U R τ T))) :=
  qoiError_eq_err_rep volume (heatDomain hD) hτ ht_t ht_c hw hu_mem hU_mem hJ_mem hJadj_mem hdenom

/-- Computable QoI error estimate for the 1D heat equation (Section 4.1 error estimate display). -/
theorem heat_computable_estimate {D R τ T : ℝ} (hD : 0 < D) {f : ℝ → ℝ → ℝ → ℝ} {w : HeatSpace hD}
    {u u_t U : ℝ → HeatSpace hD} {ℰ₁ ℰ₂ ℰ₃ : ℝ} (hτ : 0 ≤ τ)
    (ht_t : thresholdTime (wQoI volume (heatDomain hD) (heatEmbed hD) w) u R τ T ∈
      crossingSet (wQoI volume (heatDomain hD) (heatEmbed hD) w) u R τ T)
    (ht_c : thresholdTime (wQoI volume (heatDomain hD) (heatEmbed hD) w) U R τ T ∈
      crossingSet (wQoI volume (heatDomain hD) (heatEmbed hD) w) U R τ T)
    (hw : HasWeakTimeEvoForm volume (heatDomain hD) (heatEmbed hD) (heatGradL hD)
      (heatGradL hD) T u u_t (reactionLp volume (heatDomain hD) (heatEmbed hD) f))
    (hu_mem : MemLp (fun x ↦ f (heatEmbed hD (u (thresholdTime
      (wQoI volume (heatDomain hD) (heatEmbed hD) w) U R τ T)) x) x
      (thresholdTime (wQoI volume (heatDomain hD) (heatEmbed hD) w) U R τ T)) 2
      (volume.restrict (heatDomain hD : Set ℝ)))
    (hU_mem : MemLp (fun x ↦ f (heatEmbed hD (U (thresholdTime
      (wQoI volume (heatDomain hD) (heatEmbed hD) w) U R τ T)) x) x
      (thresholdTime (wQoI volume (heatDomain hD) (heatEmbed hD) w) U R τ T)) 2
      (volume.restrict (heatDomain hD : Set ℝ)))
    (hJ_mem : MemLp (fun x ↦ reactionJacobian f (heatEmbed hD (U (thresholdTime
      (wQoI volume (heatDomain hD) (heatEmbed hD) w) U R τ T)) x) x
      (thresholdTime (wQoI volume (heatDomain hD) (heatEmbed hD) w) U R τ T)
      (heatEmbed hD (u (thresholdTime (wQoI volume (heatDomain hD) (heatEmbed hD) w) U R τ T) -
        U (thresholdTime (wQoI volume (heatDomain hD) (heatEmbed hD) w) U R τ T)) x)) 2
      (volume.restrict (heatDomain hD : Set ℝ)))
    (hJadj_mem : MemLp (fun x ↦ (reactionJacobian f (heatEmbed hD (U (thresholdTime
      (wQoI volume (heatDomain hD) (heatEmbed hD) w) U R τ T)) x) x
      (thresholdTime (wQoI volume (heatDomain hD) (heatEmbed hD) w) U R τ T)).adjoint
      (heatEmbed hD w x)) 2 (volume.restrict (heatDomain hD : Set ℝ)))
    (hdenom : errorRepDenom volume (heatDomain hD) (heatEmbed hD) (heatGradL hD)
      (heatGradL hD) f w u U
      (thresholdTime (wQoI volume (heatDomain hD) (heatEmbed hD) w) U R τ T) -
      spatialInner volume (heatDomain hD) (heatEmbed hD w) (reactionTaylorRem volume (heatDomain hD)
        (heatEmbed hD) f (u (thresholdTime (wQoI volume (heatDomain hD) (heatEmbed hD) w) U R τ T))
        (U (thresholdTime (wQoI volume (heatDomain hD) (heatEmbed hD) w) U R τ T))
        (thresholdTime (wQoI volume (heatDomain hD) (heatEmbed hD) w) U R τ T)) ≠ 0)
    (h1 : ℰ₁ = spatialInner volume (heatDomain hD) (heatEmbed hD w) (heatEmbed hD (u (thresholdTime
      (wQoI volume (heatDomain hD) (heatEmbed hD) w) U R τ T) -
      U (thresholdTime (wQoI volume (heatDomain hD) (heatEmbed hD) w) U R τ T))))
    (h2 : ℰ₂ = spatialInner volume (heatDomain hD) (heatGradL hD w) (heatGradL hD (u (thresholdTime
      (wQoI volume (heatDomain hD) (heatEmbed hD) w) U R τ T) -
      U (thresholdTime (wQoI volume (heatDomain hD) (heatEmbed hD) w) U R τ T))))
    (h3 : ℰ₃ = spatialInner volume (heatDomain hD) (jacobianAdjointLp volume (heatDomain hD)
      (heatEmbed hD) f (U (thresholdTime (wQoI volume (heatDomain hD) (heatEmbed hD) w) U R τ T))
      (heatEmbed hD w) (thresholdTime (wQoI volume (heatDomain hD) (heatEmbed hD) w) U R τ T))
      (heatEmbed hD (u (thresholdTime (wQoI volume (heatDomain hD) (heatEmbed hD) w) U R τ T) -
        U (thresholdTime (wQoI volume (heatDomain hD) (heatEmbed hD) w) U R τ T))))
    (hR1 : spatialInner volume (heatDomain hD) (heatEmbed hD w) (temporalTaylorRem (heatEmbed hD)
      u u_t (thresholdTime (wQoI volume (heatDomain hD) (heatEmbed hD) w) U R τ T)
      (thresholdTime (wQoI volume (heatDomain hD) (heatEmbed hD) w) u R τ T)) = 0)
    (hR2 : spatialInner volume (heatDomain hD) (heatEmbed hD w) (reactionTaylorRem volume
      (heatDomain hD) (heatEmbed hD) f
      (u (thresholdTime (wQoI volume (heatDomain hD) (heatEmbed hD) w) U R τ T))
      (U (thresholdTime (wQoI volume (heatDomain hD) (heatEmbed hD) w) U R τ T))
      (thresholdTime (wQoI volume (heatDomain hD) (heatEmbed hD) w) U R τ T)) = 0) :
    computableQoIEstimate volume (heatDomain hD) (heatEmbed hD) (heatGradL hD) (heatGradL hD) f
        w U (thresholdTime (wQoI volume (heatDomain hD) (heatEmbed hD) w) U R τ T) ℰ₁ ℰ₂ ℰ₃ =
      qoiError (thresholdTime (wQoI volume (heatDomain hD) (heatEmbed hD) w) u R τ T)
        (thresholdTime (wQoI volume (heatDomain hD) (heatEmbed hD) w) U R τ T) :=
  computableQoIEstimate_eq_qoiError volume (heatDomain hD) hτ ht_t ht_c hw hu_mem hU_mem
    hJ_mem hJadj_mem hdenom h1 h2 h3 hR1 hR2

/-- First heat adjoint initial condition `ψ⁽¹⁾ = w`
(Section 4.1 adjoint initial-condition display). -/
theorem firstAdjointInit_heat {D : ℝ} (hD : 0 < D) (w : HeatSpace hD) :
    firstAdjointInit volume (heatDomain hD) (heatEmbed hD) w = heatEmbed hD w := by
  rw [firstAdjointInit_def]

/-- Second heat adjoint initial condition `ψ⁽²⁾ = -∇²w = -w_xx`
(Section 4.1 adjoint initial-condition display). -/
theorem secondAdjointInit_heat {D : ℝ} (hD : 0 < D) (w : HeatSpace hD)
    (hw : w ∈ (heatLaplacian hD).domain) :
    secondAdjointInit volume (heatDomain hD) (heatLaplacian hD) w hw =
      heatLaplacian hD ⟨w, hw⟩ := by
  rw [secondAdjointInit_def]

/-- Third heat adjoint initial condition `ψ⁽³⁾ = ∇_u f^⊤(U, ·, t_c) w`
(Section 4.1 adjoint initial-condition display). -/
theorem thirdAdjointInit_heat {D : ℝ} (hD : 0 < D) (f : ℝ → ℝ → ℝ → ℝ)
    (U_val w : HeatSpace hD) (t_c : ℝ) :
    thirdAdjointInit volume (heatDomain hD) (heatEmbed hD) f U_val w t_c =
      jacobianAdjointLp volume (heatDomain hD) (heatEmbed hD) f U_val (heatEmbed hD w) t_c := by
  rw [thirdAdjointInit_def]

/-- Second heat adjoint representation `ℰ₂ = (∇w, ∇(u(t_c) - U(t_c)))`. -/
theorem adjointEstimate_second_heat {D T t_c : ℝ} (hD : 0 < D) {f : ℝ → ℝ → ℝ → ℝ}
    {w : HeatSpace hD} (hw_dom : w ∈ (heatLaplacian hD).domain)
    {u u_t U φ₂ φ₂_t : ℝ → HeatSpace hD}
    {U_t_lp : ℝ → Lp ℝ 2 (volume.restrict (heatDomain hD : Set ℝ))} (htc : t_c ∈ Set.Ioc 0 T)
    (hu_cont : ContinuousOn (fun t ↦ heatEmbed hD (u t)) (Set.Icc 0 t_c))
    (hu_weak : HasWeakTimeEvoForm volume (heatDomain hD) (heatEmbed hD) (heatGradL hD)
      (heatGradL hD) T u u_t (reactionLp volume (heatDomain hD) (heatEmbed hD) f))
    (hU_cont : ContinuousOn U (Set.Icc 0 t_c))
    (hU_deriv : ∀ t ∈ Set.Ioo 0 t_c,
      HasDerivWithinAt (fun s ↦ heatEmbed hD (U s)) (U_t_lp t) (Set.Ioi t) t)
    (hφ_adj : HasWeakAdjointForm volume (heatDomain hD) (heatEmbed hD) (heatGradL hD)
      (heatGradL hD) f t_c u U φ₂ φ₂_t
      (secondAdjointInit volume (heatDomain hD) (heatLaplacian hD) w hw_dom))
    (hu_mem : ∀ t ∈ Set.Ioo 0 t_c, MemLp (fun x ↦ f (heatEmbed hD (u t) x) x t) 2
      (volume.restrict (heatDomain hD : Set ℝ)))
    (hU_mem : ∀ t ∈ Set.Ioo 0 t_c, MemLp (fun x ↦ f (heatEmbed hD (U t) x) x t) 2
      (volume.restrict (heatDomain hD : Set ℝ)))
    (hsec_mem : ∀ t ∈ Set.Ioo 0 t_c, MemLp (fun x ↦ (secantPointwiseOp f (heatEmbed hD (u t) x)
      (heatEmbed hD (U t) x) x t).adjoint (heatEmbed hD (φ₂ t) x)) 2
      (volume.restrict (heatDomain hD : Set ℝ)))
    (hC1 : ∀ t ∈ Set.Ioo 0 t_c, ∀ᵐ x ∂volume.restrict (heatDomain hD : Set ℝ),
      ContDiff ℝ 1 (fun z ↦ f z x t))
    (hint : IntervalIntegrable (fun t ↦ spatialInner volume (heatDomain hD) (heatEmbed hD (φ₂ t))
      (reactionLp volume (heatDomain hD) (heatEmbed hD) f (U t) t - U_t_lp t)) volume 0 t_c) :
    adjointFunctionalRep volume (heatDomain hD) (heatEmbed hD) (heatGradL hD) (heatGradL hD)
        f t_c u U φ₂ U_t_lp =
      spatialInner volume (heatDomain hD) (heatGradL hD w) (heatGradL hD (u t_c - U t_c)) :=
  adjointEstimate_second volume (heatDomain hD) hw_dom (hasFormalAdjoint_heatLaplacian hD)
    (hasOperatorSplit_heat hD) htc hu_cont hu_weak hU_cont hU_deriv hφ_adj hu_mem hU_mem
    hsec_mem hC1 hint

end HeatEquation

/-! ### 2. 1D Linearized Shallow Water Equations (`\S 4.2`) -/

section ShallowWaterEquations

/-- Two-component state space `ℝ²` (`(η, μ)`) for the 1D shallow water equations. -/
abbrev SWECoord := EuclideanSpace ℝ (Fin 2)

/-- Mixed Sobolev space `H¹(0, D) × H₀¹(0, D)` for `(η, μ)` (Section 4.2 weak form display). -/
abbrev SWESpace {D : ℝ} (hD : 0 < D) :=
  TauCeti.W1p volume (heatDomain hD) 2 × TauCeti.W1p0 volume (heatDomain hD) 2

private theorem basisFun_two_zero :
    (EuclideanSpace.basisFun (Fin 2) ℝ 0) 0 = 1 ∧
      (EuclideanSpace.basisFun (Fin 2) ℝ 0) 1 = 0 := by
  simp [EuclideanSpace.basisFun_apply]

private theorem basisFun_two_one :
    (EuclideanSpace.basisFun (Fin 2) ℝ 1) 0 = 0 ∧
      (EuclideanSpace.basisFun (Fin 2) ℝ 1) 1 = 1 := by
  simp [EuclideanSpace.basisFun_apply]

/-- Continuous linear pairing `Lp ℝ 2 ν × Lp ℝ 2 ν →L[ℝ] Lp SWECoord 2 ν`. -/
def swePairLp {E : Type*} [MeasurableSpace E] (ν : Measure E) :
    (Lp ℝ 2 ν × Lp ℝ 2 ν) →L[ℝ] Lp SWECoord 2 ν :=
  let e₀ : SWECoord := EuclideanSpace.basisFun (Fin 2) ℝ 0
  let e₁ : SWECoord := EuclideanSpace.basisFun (Fin 2) ℝ 1
  let L₀ : Lp ℝ 2 ν →L[ℝ] Lp SWECoord 2 ν :=
    (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) e₀).compLpL 2 ν
  let L₁ : Lp ℝ 2 ν →L[ℝ] Lp SWECoord 2 ν :=
    (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) e₁).compLpL 2 ν
  (L₀.comp (ContinuousLinearMap.fst ℝ (Lp ℝ 2 ν) (Lp ℝ 2 ν))) +
    (L₁.comp (ContinuousLinearMap.snd ℝ (Lp ℝ 2 ν) (Lp ℝ 2 ν)))

private theorem swePairLp_coeFn {E : Type*} [MeasurableSpace E] (ν : Measure E)
    (p : Lp ℝ 2 ν × Lp ℝ 2 ν) :
    (swePairLp ν p : E → SWECoord) =ᵐ[ν] fun x ↦
      p.1 x • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
        p.2 x • EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
  let e₀ : SWECoord := EuclideanSpace.basisFun (Fin 2) ℝ 0
  let e₁ : SWECoord := EuclideanSpace.basisFun (Fin 2) ℝ 1
  let L₀ : Lp ℝ 2 ν →L[ℝ] Lp SWECoord 2 ν :=
    (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) e₀).compLpL 2 ν
  let L₁ : Lp ℝ 2 ν →L[ℝ] Lp SWECoord 2 ν :=
    (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) e₁).compLpL 2 ν
  have hadd : (swePairLp ν p : E → SWECoord) =ᵐ[ν]
      (L₀ p.1 : E → SWECoord) + (L₁ p.2 : E → SWECoord) :=
    Lp.coeFn_add (L₀ p.1) (L₁ p.2)
  filter_upwards [hadd,
    (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) e₀).coeFn_compLpL p.1,
    (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) e₁).coeFn_compLpL p.2] with x hx h0 h1
  rw [hx, Pi.add_apply, h0, h1]
  simp [e₀, e₁]

theorem swePairLp_fst_ae {E : Type*} [MeasurableSpace E] (ν : Measure E)
    (p : Lp ℝ 2 ν × Lp ℝ 2 ν) :
    (fun x ↦ (swePairLp ν p : E → SWECoord) x 0) =ᵐ[ν] fun x ↦ p.1 x := by
  filter_upwards [swePairLp_coeFn ν p] with x hx
  rw [hx, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
    basisFun_two_zero.1, basisFun_two_one.1]
  ring

theorem swePairLp_snd_ae {E : Type*} [MeasurableSpace E] (ν : Measure E)
    (p : Lp ℝ 2 ν × Lp ℝ 2 ν) :
    (fun x ↦ (swePairLp ν p : E → SWECoord) x 1) =ᵐ[ν] fun x ↦ p.2 x := by
  filter_upwards [swePairLp_coeFn ν p] with x hx
  rw [hx, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
    basisFun_two_zero.2, basisFun_two_one.2]
  ring

theorem inner_swePairLp {E : Type*} [MeasurableSpace E] (ν : Measure E)
    (p q : Lp ℝ 2 ν × Lp ℝ 2 ν) :
    ⟪swePairLp ν p, swePairLp ν q⟫_ℝ = ⟪p.1, q.1⟫_ℝ + ⟪p.2, q.2⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def, L2.inner_def,
    ← integral_add (L2.integrable_inner p.1 q.1) (L2.integrable_inner p.2 q.2)]
  refine integral_congr_ae ?_
  filter_upwards [swePairLp_coeFn ν p, swePairLp_coeFn ν q] with x hxp hxq
  rw [hxp, hxq, PiLp.inner_apply, Fin.sum_univ_two, PiLp.add_apply, PiLp.add_apply,
    PiLp.add_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, PiLp.smul_apply,
    PiLp.smul_apply, PiLp.smul_apply, PiLp.smul_apply, PiLp.smul_apply, PiLp.smul_apply]
  simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul, basisFun_two_zero.1,
    basisFun_two_zero.2, basisFun_two_one.1, basisFun_two_one.2]
  ring

/-- Canonical `L²` embedding `ι : H¹(0, D) × H₀¹(0, D) →L[ℝ] L²((0, D); ℝ²)`. -/
def sweEmbed {D : ℝ} (hD : 0 < D) :
    SWESpace hD →L[ℝ] Lp SWECoord 2 (volume.restrict (heatDomain hD : Set ℝ)) :=
  (swePairLp (volume.restrict (heatDomain hD : Set ℝ))).comp
    ((TauCeti.W1p.valueL).prodMap (heatEmbed hD))

theorem sweEmbed_apply {D : ℝ} (hD : 0 < D) (u : SWESpace hD) :
    sweEmbed hD u =
      swePairLp (volume.restrict (heatDomain hD : Set ℝ))
        (TauCeti.W1p.valueL u.1, heatEmbed hD u.2) := by
  simp only [sweEmbed, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prodMap,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']

theorem spatialInner_sweEmbed {D : ℝ} (hD : 0 < D) (u v : SWESpace hD) :
    spatialInner volume (heatDomain hD) (sweEmbed hD u) (sweEmbed hD v) =
      spatialInner volume (heatDomain hD) (TauCeti.W1p.valueL u.1) (TauCeti.W1p.valueL v.1) +
        spatialInner volume (heatDomain hD) (heatEmbed hD u.2) (heatEmbed hD v.2) := by
  rw [spatialInner_def, spatialInner_def, spatialInner_def, sweEmbed_apply, sweEmbed_apply,
    inner_swePairLp]

/-- Nonlinear 1D shallow water flux `(η, μ) ↦ (μ, μ²/η + (1/2) g η²)` (Section 4.2, Eq. (32)). -/
def sweNonlinearFlux (g : ℝ) (u : SWECoord) : SWECoord :=
  WithLp.toLp 2 ![u 1, u 1 ^ 2 / u 0 + (1 / 2) * g * u 0 ^ 2]

/-- Mean undisturbed fluid depth `h̄(x) = η̄ - B(x)` (Section 4.2, Eq. (33)). -/
def sweMeanDepth (etaBar : ℝ) (B : ℝ → ℝ) (x : ℝ) : ℝ := etaBar - B x

/-- Linearized SWE flux matrix `A(x) = [[0, 1], [g h̄(x), 0]]` (Section 4.2, operator `L` and
error-estimate displays). -/
def sweFluxMatrix (g hBar _x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; g * hBar, 0]

/-- Transpose flux matrix `A(x)ᵀ = [[0, g h̄(x)], [1, 0]]` (Section 4.2, adjoint PDE display). -/
def sweFluxMatrixTranspose (g hBar x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (sweFluxMatrix g hBar x)ᵀ

@[simp]
theorem sweFluxMatrixTranspose_eq (g hBar x : ℝ) :
    sweFluxMatrixTranspose g hBar x = !![0, g * hBar; 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sweFluxMatrixTranspose, sweFluxMatrix]

/-- Pointwise matrix-vector action `A(x) v` for the linearized SWE flux
(Section 4.2, error-estimate display). -/
def sweFluxMul (g : ℝ) (hBar : ℝ → ℝ) (x : ℝ) (v : SWECoord) : SWECoord :=
  WithLp.toLp 2 (sweFluxMatrix g (hBar x) x *ᵥ v.ofLp)

@[simp]
theorem sweFluxMul_apply_zero (g : ℝ) (hBar : ℝ → ℝ) (x : ℝ) (v : SWECoord) :
    sweFluxMul g hBar x v 0 = v 1 := by
  simp [sweFluxMul, sweFluxMatrix, dotProduct, Fin.sum_univ_two]

@[simp]
theorem sweFluxMul_apply_one (g : ℝ) (hBar : ℝ → ℝ) (x : ℝ) (v : SWECoord) :
    sweFluxMul g hBar x v 1 = g * hBar x * v 0 := by
  simp [sweFluxMul, sweFluxMatrix, dotProduct, Fin.sum_univ_two]

/-- Pointwise transpose flux action `A(x)ᵀ v` (Section 4.2, adjoint PDE and adjoint
initial-condition displays). -/
def sweFluxTransposeMul (g : ℝ) (hBar : ℝ → ℝ) (x : ℝ) (v : SWECoord) : SWECoord :=
  WithLp.toLp 2 (sweFluxMatrixTranspose g (hBar x) x *ᵥ v.ofLp)

@[simp]
theorem sweFluxTransposeMul_apply_zero (g : ℝ) (hBar : ℝ → ℝ) (x : ℝ) (v : SWECoord) :
    sweFluxTransposeMul g hBar x v 0 = g * hBar x * v 1 := by
  simp [sweFluxTransposeMul, dotProduct, Fin.sum_univ_two]

@[simp]
theorem sweFluxTransposeMul_apply_one (g : ℝ) (hBar : ℝ → ℝ) (x : ℝ) (v : SWECoord) :
    sweFluxTransposeMul g hBar x v 1 = v 0 := by
  simp [sweFluxTransposeMul, dotProduct, Fin.sum_univ_two]

/-- Symmetry `⟪w, A(x) v⟫ = ⟪A(x)ᵀ w, v⟫` on `SWECoord`. -/
theorem inner_sweFluxMul_eq_inner_transpose (g : ℝ) (hBar : ℝ → ℝ) (x : ℝ) (w v : SWECoord) :
    ⟪w, sweFluxMul g hBar x v⟫_ℝ = ⟪sweFluxTransposeMul g hBar x w, v⟫_ℝ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, sweFluxMul_apply_zero, sweFluxMul_apply_one,
    sweFluxTransposeMul_apply_zero, sweFluxTransposeMul_apply_one]
  ring

private def intervalRepFn {D : ℝ} (hD : 0 < D) (u : TauCeti.W1p volume (heatDomain hD) 2) :
    ℝ → ℝ :=
  fun x ↦ TauCeti.W1p.intervalRepresentativeL hD u (projIcc 0 D hD.le x)

private theorem continuous_intervalRepFn {D : ℝ} (hD : 0 < D)
    (u : TauCeti.W1p volume (heatDomain hD) 2) : Continuous (intervalRepFn hD u) :=
  (TauCeti.W1p.intervalRepresentativeL hD u).continuous.comp continuous_projIcc

private theorem memLp_mul_intervalRepFn {D : ℝ} (hD : 0 < D)
    (u : TauCeti.W1p volume (heatDomain hD) 2)
    (f : Lp ℝ 2 (volume.restrict (heatDomain hD : Set ℝ))) :
    MemLp (fun x ↦ intervalRepFn hD u x * f x) 2 (volume.restrict (heatDomain hD : Set ℝ)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuous_intervalRepFn hD u).continuousOn
  have hCnn : 0 ≤ C := (norm_nonneg _).trans (hC 0 (left_mem_Icc.2 hD.le))
  have hmeas : AEStronglyMeasurable (fun x ↦ intervalRepFn hD u x * f x)
      (volume.restrict (heatDomain hD : Set ℝ)) :=
    ((continuous_intervalRepFn hD u).aestronglyMeasurable).mul (Lp.aestronglyMeasurable f)
  refine ((Lp.memLp f).const_mul C).of_le hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hCnn]
  exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hC x (Ioo_subset_Icc_self hx))
    (abs_nonneg _)

/-- Product `u * v` in `W^{1,2}(0, D)` constructed via continuous interval representatives. -/
def w1pMulInterval {D : ℝ} (hD : 0 < D)
    (u v : TauCeti.W1p volume (heatDomain hD) 2) : TauCeti.W1p volume (heatDomain hD) 2 :=
  let wVal : ℝ → ℝ := fun x ↦ intervalRepFn hD u x * intervalRepFn hD v x
  let wGrad : ℝ → ℝ := fun x ↦
    TauCeti.W1p.gradient u x * intervalRepFn hD v x +
      intervalRepFn hD u x * TauCeti.W1p.gradient v x
  have hwVal_mem : MemLp wVal 2 (volume.restrict (heatDomain hD : Set ℝ)) :=
    memLp_continuousOn_Ioo ((continuous_intervalRepFn hD u).mul
      (continuous_intervalRepFn hD v)).continuousOn
  have hwGrad_mem : MemLp wGrad 2 (volume.restrict (heatDomain hD : Set ℝ)) := by
    have h1 := memLp_mul_intervalRepFn hD v (TauCeti.W1p.gradient u)
    have h2 : MemLp (fun x ↦ intervalRepFn hD u x * TauCeti.W1p.gradient v x) 2
        (volume.restrict (heatDomain hD : Set ℝ)) :=
      memLp_mul_intervalRepFn hD u (TauCeti.W1p.gradient v)
    have h1' : MemLp (fun x ↦ TauCeti.W1p.gradient u x * intervalRepFn hD v x) 2
        (volume.restrict (heatDomain hD : Set ℝ)) := by
      simpa only [mul_comm] using h1
    exact h1'.add h2
  have hwWeak : TauCeti.HasWeakFDerivOn volume (heatDomain hD) (hwVal_mem.toLp wVal)
      (fun x ↦ innerSL ℝ ((hwGrad_mem.toLp wGrad) x)) := by
    have hac_u := TauCeti.W1p.absolutelyContinuousOnInterval_intervalRepresentativeL hD u
    have hac_v := TauCeti.W1p.absolutelyContinuousOnInterval_intervalRepresentativeL hD v
    have hder_u := TauCeti.W1p.ae_hasDerivAt_intervalRepresentativeL hD u
    have hder_v := TauCeti.W1p.ae_hasDerivAt_intervalRepresentativeL hD v
    have hac_prod : AbsolutelyContinuousOnInterval wVal 0 D := hac_u.fun_mul hac_v
    have hder_prod : ∀ᵐ x, x ∈ Set.uIoc 0 D → HasDerivAt wVal (wGrad x) x := by
      filter_upwards [hder_u, hder_v] with x hxu hxv hx
      exact (hxu hx).mul (hxv hx)
    have hint_grad : IntegrableOn wGrad (Set.Ioo 0 D) volume :=
      integrableOn_Ioo_of_memLp_two hwGrad_mem
    have hprim : TauCeti.HasWeakLineDerivOn volume (heatDomain hD)
        (fun x ↦ wVal 0 + ∫ s in (0 : ℝ)..x, wGrad s) wGrad 1 :=
      (TauCeti.hasWeakLineDerivOn_const (wVal 0)).add
        (TauCeti.hasWeakLineDerivOn_intervalIntegral_left hint_grad) |>.congr_ae_deriv
        (.of_eq (zero_add wGrad))
    have hval_eq : ∀ x ∈ Set.Ioo 0 D, wVal 0 + ∫ s in (0 : ℝ)..x, wGrad s = wVal x := by
      intro x hx
      have hsub : Set.uIcc 0 x ⊆ Set.uIcc 0 D := by
        rw [Set.uIcc_of_le hx.1.le, Set.uIcc_of_le hD.le]
        exact Set.Icc_subset_Icc_right hx.2.le
      have hftc := (hac_prod.mono hsub).integral_eq_sub_of_ae_hasDerivAt
        (hder_prod.mono fun s hs hsm ↦ hs (Set.uIoc_subset_uIoc_of_uIcc_subset_uIcc hsub hsm))
      linarith
    have hline : TauCeti.HasWeakLineDerivOn volume (heatDomain hD)
        (hwVal_mem.toLp wVal) (hwGrad_mem.toLp wGrad) 1 :=
      ((hprim.congr_ae ((ae_restrict_iff' measurableSet_Ioo).2 (.of_forall hval_eq))).congr_ae
        hwVal_mem.coeFn_toLp.symm).congr_ae_deriv hwGrad_mem.coeFn_toLp.symm
    refine TauCeti.hasWeakFDerivOn_iff.mpr fun vdir ↦ ?_
    have hderiv_eq : (vdir • (hwGrad_mem.toLp wGrad : ℝ → ℝ)) =
        fun x ↦ innerSL ℝ ((hwGrad_mem.toLp wGrad : ℝ → ℝ) x) vdir := by
      ext x
      simp [Pi.smul_apply, smul_eq_mul, innerSL_apply_apply]
    rw [← hderiv_eq]
    simpa only [smul_eq_mul, mul_one] using hline.smul_direction vdir
  TauCeti.W1p.mk (hwVal_mem.toLp wVal) (hwGrad_mem.toLp wGrad) hwWeak

theorem value_w1pMulInterval_ae {D : ℝ} (hD : 0 < D)
    (u v : TauCeti.W1p volume (heatDomain hD) 2) :
    TauCeti.W1p.value (w1pMulInterval hD u v) =ᵐ[volume.restrict (heatDomain hD : Set ℝ)]
      fun x ↦ TauCeti.W1p.value u x * TauCeti.W1p.value v x := by
  dsimp only [w1pMulInterval]
  rw [TauCeti.W1p.value_mk]
  have hmem : MemLp (fun x ↦ intervalRepFn hD u x * intervalRepFn hD v x) 2
      (volume.restrict (heatDomain hD : Set ℝ)) :=
    MemLp.ae_eq
      (by
        filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL hD v] with x hv
        rw [hv]
        rfl)
      (memLp_mul_intervalRepFn hD u (TauCeti.W1p.value v))
  filter_upwards [hmem.coeFn_toLp,
    TauCeti.W1p.value_ae_eq_intervalRepresentativeL hD u,
    TauCeti.W1p.value_ae_eq_intervalRepresentativeL hD v] with x hx hu hv
  rw [hx, hu, hv]
  rfl

theorem gradient_w1pMulInterval_ae {D : ℝ} (hD : 0 < D)
    (u v : TauCeti.W1p volume (heatDomain hD) 2) :
    TauCeti.W1p.gradient (w1pMulInterval hD u v) =ᵐ[volume.restrict (heatDomain hD : Set ℝ)]
      fun x ↦ TauCeti.W1p.gradient u x * TauCeti.W1p.value v x +
        TauCeti.W1p.value u x * TauCeti.W1p.gradient v x := by
  dsimp only [w1pMulInterval]
  rw [TauCeti.W1p.gradient_mk]
  have h1 := memLp_mul_intervalRepFn hD v (TauCeti.W1p.gradient u)
  have h2 := memLp_mul_intervalRepFn hD u (TauCeti.W1p.gradient v)
  have hmem : MemLp (fun x ↦ TauCeti.W1p.gradient u x * intervalRepFn hD v x +
      intervalRepFn hD u x * TauCeti.W1p.gradient v x) 2
      (volume.restrict (heatDomain hD : Set ℝ)) :=
    MemLp.ae_eq
      (.of_forall fun x ↦ by
        simp only [Pi.add_apply]
        ring)
      (h1.add h2)
  filter_upwards [hmem.coeFn_toLp,
    TauCeti.W1p.value_ae_eq_intervalRepresentativeL hD u,
    TauCeti.W1p.value_ae_eq_intervalRepresentativeL hD v] with x hx hu hv
  rw [hx, hu, hv]
  rfl

theorem w1pMulInterval_mem_w1p0Submodule_right {D : ℝ} (hD : 0 < D)
    (u : TauCeti.W1p volume (heatDomain hD) 2)
    {v : TauCeti.W1p volume (heatDomain hD) 2}
    (hv : v ∈ TauCeti.w1p0Submodule volume (heatDomain hD) 2) :
    w1pMulInterval hD u v ∈ TauCeti.w1p0Submodule volume (heatDomain hD) 2 := by
  rw [TauCeti.W1p.mem_w1p0Submodule_iff_intervalTraceL_eq_zero (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hD,
    TauCeti.W1p.intervalTraceL_apply]
  have htrace_v := TauCeti.W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule hD hv
  rw [TauCeti.W1p.intervalTraceL_apply] at htrace_v
  have hv0 : TauCeti.W1p.intervalRepresentativeL hD v ⟨0, left_mem_Icc.2 hD.le⟩ = 0 :=
    congrArg Prod.fst htrace_v
  have hvD : TauCeti.W1p.intervalRepresentativeL hD v ⟨D, right_mem_Icc.2 hD.le⟩ = 0 :=
    congrArg Prod.snd htrace_v
  have hrep_eq : TauCeti.W1p.intervalRepresentativeL hD (w1pMulInterval hD u v) =
      (TauCeti.W1p.intervalRepresentativeL hD u) * (TauCeti.W1p.intervalRepresentativeL hD v) := by
    rw [TauCeti.W1p.intervalRepresentativeL_eq_iff hD]
    filter_upwards [value_w1pMulInterval_ae hD u v,
      TauCeti.W1p.value_ae_eq_intervalRepresentativeL hD u,
      TauCeti.W1p.value_ae_eq_intervalRepresentativeL hD v] with x hx hu hvx
    rw [hx, hu, hvx]
    rfl
  rw [hrep_eq]
  ext <;> simp [hv0, hvD]

private def multByDepthL {D : ℝ} (hD : 0 < D) (g : ℝ)
    (hBar : TauCeti.W1p volume (heatDomain hD) 2) :
    Lp ℝ 2 (volume.restrict (heatDomain hD : Set ℝ)) →L[ℝ]
      Lp ℝ 2 (volume.restrict (heatDomain hD : Set ℝ)) :=
  let C : ℝ := |g| * ‖TauCeti.W1p.intervalRepresentativeL hD hBar‖
  LinearMap.mkContinuous
    { toFun := fun f ↦
        (memLp_mul_intervalRepFn hD (g • hBar) f).toLp
          (fun x ↦ intervalRepFn hD (g • hBar) x * f x)
      map_add' := fun f₁ f₂ ↦ by
        apply Lp.ext
        filter_upwards [(memLp_mul_intervalRepFn hD (g • hBar) (f₁ + f₂)).coeFn_toLp,
          (memLp_mul_intervalRepFn hD (g • hBar) f₁).coeFn_toLp,
          (memLp_mul_intervalRepFn hD (g • hBar) f₂).coeFn_toLp,
          Lp.coeFn_add f₁ f₂,
          Lp.coeFn_add ((memLp_mul_intervalRepFn hD (g • hBar) f₁).toLp _)
            ((memLp_mul_intervalRepFn hD (g • hBar) f₂).toLp _)] with x h12 h1 h2 hf hadd
        rw [h12, hadd, Pi.add_apply, h1, h2, hf, Pi.add_apply, mul_add]
      map_smul' := fun c f ↦ by
        apply Lp.ext
        filter_upwards [(memLp_mul_intervalRepFn hD (g • hBar) (c • f)).coeFn_toLp,
          (memLp_mul_intervalRepFn hD (g • hBar) f).coeFn_toLp, Lp.coeFn_smul c f,
          Lp.coeFn_smul c ((memLp_mul_intervalRepFn hD (g • hBar) f).toLp _)] with x hcf hf hc hsmul
        rw [hcf, RingHom.id_apply, hsmul, Pi.smul_apply, hf, hc, Pi.smul_apply, smul_eq_mul,
          smul_eq_mul]
        ring }
    C
    (fun f ↦ by
      have hCnn : 0 ≤ C := by positivity
      have h_ae : ∀ᵐ x ∂volume.restrict (heatDomain hD : Set ℝ),
          ‖((memLp_mul_intervalRepFn hD (g • hBar) f).toLp
              (fun x ↦ intervalRepFn hD (g • hBar) x * f x)) x‖ ≤
            ‖(C • f) x‖ := by
        filter_upwards [(memLp_mul_intervalRepFn hD (g • hBar) f).coeFn_toLp,
          Lp.coeFn_smul C f] with x hx hsmul
        rw [hx, hsmul, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
          abs_mul, abs_of_nonneg hCnn]
        have hrep_gh : intervalRepFn hD (g • hBar) x = g * intervalRepFn hD hBar x := by
          dsimp only [intervalRepFn]
          rw [map_smul]
          rfl
        rw [hrep_gh, abs_mul]
        have hbd : |intervalRepFn hD hBar x| ≤ ‖TauCeti.W1p.intervalRepresentativeL hD hBar‖ := by
          dsimp only [intervalRepFn]
          simpa [Real.norm_eq_abs] using
            (TauCeti.W1p.intervalRepresentativeL hD hBar).norm_coe_le_norm (projIcc 0 D hD.le x)
        calc |g| * |intervalRepFn hD hBar x| * |f x|
            ≤ |g| * ‖TauCeti.W1p.intervalRepresentativeL hD hBar‖ * |f x| := by gcongr
          _ = C * |f x| := rfl
      calc ‖(memLp_mul_intervalRepFn hD (g • hBar) f).toLp _‖
          = ENNReal.toReal (eLpNorm (⇑((memLp_mul_intervalRepFn hD (g • hBar) f).toLp _)) 2
              (volume.restrict (heatDomain hD : Set ℝ))) := (Lp.norm_def _).symm
        _ ≤ ENNReal.toReal (eLpNorm (⇑(C • f)) 2 (volume.restrict (heatDomain hD : Set ℝ))) :=
            ENNReal.toReal_mono (Lp.eLpNorm_ne_top _)
              (eLpNorm_mono_ae (Lp.aestronglyMeasurable _) h_ae)
        _ = ‖C • f‖ := (Lp.norm_def _).symm
        _ = C * ‖f‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hCnn])

/-- Continuous linear map `η ↦ g h̄ η_x` from `H¹(0, D)` to `L²(0, D)`. -/
def sweDepthMulGrad {D : ℝ} (hD : 0 < D) (g : ℝ)
    (hBar : TauCeti.W1p volume (heatDomain hD) 2) :
    TauCeti.W1p volume (heatDomain hD) 2 →L[ℝ]
      Lp ℝ 2 (volume.restrict (heatDomain hD : Set ℝ)) :=
  (multByDepthL hD g hBar).comp TauCeti.W1p.gradientL

theorem coeFn_sweDepthMulGrad {D : ℝ} (hD : 0 < D) (g : ℝ)
    (hBar η : TauCeti.W1p volume (heatDomain hD) 2) :
    sweDepthMulGrad hD g hBar η =ᵐ[volume.restrict (heatDomain hD : Set ℝ)]
      fun x ↦ g * TauCeti.W1p.value hBar x * TauCeti.W1p.gradient η x := by
  dsimp only [sweDepthMulGrad, ContinuousLinearMap.comp_apply, multByDepthL,
    LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  filter_upwards [(memLp_mul_intervalRepFn hD (g • hBar) (TauCeti.W1p.gradientL η)).coeFn_toLp,
    TauCeti.W1p.value_ae_eq_intervalRepresentativeL hD hBar] with x hx hh
  have hrep_gh : intervalRepFn hD (g • hBar) x = g * intervalRepFn hD hBar x := by
    dsimp only [intervalRepFn]
    rw [map_smul]
    rfl
  rw [hx, hrep_gh, hh, TauCeti.W1p.gradientL_apply]
  rfl

/-- First-order spatial differential operator `L₁ = L = [[0, ∂_x], [g h̄ ∂_x, 0]]`
(Section 4.2, operator `L` display) mapping `(η, μ) ∈ H¹(0, D) × H₀¹(0, D)` to
`(μ_x, g h̄ η_x)`. -/
def sweOpL {D : ℝ} (hD : 0 < D) (g : ℝ) (hBar : TauCeti.W1p volume (heatDomain hD) 2) :
    SWESpace hD →L[ℝ] Lp SWECoord 2 (volume.restrict (heatDomain hD : Set ℝ)) :=
  (swePairLp (volume.restrict (heatDomain hD : Set ℝ))).comp
    (((heatGradL hD).comp
        (ContinuousLinearMap.snd ℝ (TauCeti.W1p volume (heatDomain hD) 2) (HeatSpace hD))).prod
      ((sweDepthMulGrad hD g hBar).comp
        (ContinuousLinearMap.fst ℝ (TauCeti.W1p volume (heatDomain hD) 2) (HeatSpace hD))))

theorem sweOpL_apply {D : ℝ} (hD : 0 < D) (g : ℝ)
    (hBar : TauCeti.W1p volume (heatDomain hD) 2) (u : SWESpace hD) :
    sweOpL hD g hBar u =
      swePairLp (volume.restrict (heatDomain hD : Set ℝ))
        (heatGradL hD u.2, sweDepthMulGrad hD g hBar u.1) := by
  simp only [sweOpL, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst']

private theorem spatialInner_swePairLp_sweEmbed {D : ℝ} (hD : 0 < D)
    (p : Lp ℝ 2 (volume.restrict (heatDomain hD : Set ℝ)) ×
      Lp ℝ 2 (volume.restrict (heatDomain hD : Set ℝ)))
    (v : SWESpace hD) :
    spatialInner volume (heatDomain hD)
        (swePairLp (volume.restrict (heatDomain hD : Set ℝ)) p) (sweEmbed hD v) =
      spatialInner volume (heatDomain hD) p.1 (TauCeti.W1p.valueL v.1) +
        spatialInner volume (heatDomain hD) p.2 (heatEmbed hD v.2) := by
  rw [spatialInner_def, spatialInner_def, spatialInner_def, sweEmbed_apply, inner_swePairLp]

private theorem spatialInner_sweOpL_sweEmbed {D : ℝ} (hD : 0 < D) (g : ℝ)
    (hBar : TauCeti.W1p volume (heatDomain hD) 2) (u v : SWESpace hD) :
    spatialInner volume (heatDomain hD) (sweOpL hD g hBar u) (sweEmbed hD v) =
      spatialInner volume (heatDomain hD) (heatGradL hD u.2) (TauCeti.W1p.valueL v.1) +
        spatialInner volume (heatDomain hD) (sweDepthMulGrad hD g hBar u.1) (heatEmbed hD v.2) := by
  rw [sweOpL_apply, spatialInner_swePairLp_sweEmbed]

/-- Componentwise weak form of the 1D linearized shallow water equations
(Section 4.2, weak form display). -/
def HasSWEWeakForm {D : ℝ} (hD : 0 < D) (g : ℝ) (hBar : TauCeti.W1p volume (heatDomain hD) 2)
    (T : ℝ) (u u_t : ℝ → SWESpace hD)
    (f₁ f₂ : ℝ → Lp ℝ 2 (volume.restrict (heatDomain hD : Set ℝ))) : Prop :=
  MemLp u 2 (volume.restrict (Set.Ioo 0 T)) ∧
    (∀ t ∈ Set.Ioc 0 T, HasDerivWithinAt u (u_t t) (Set.Ioc 0 T) t) ∧
    ∀ t ∈ Set.Ioc 0 T, ∀ (v₁ : TauCeti.W1p volume (heatDomain hD) 2) (v₂ : HeatSpace hD),
      spatialInner volume (heatDomain hD) (TauCeti.W1p.valueL (u_t t).1) (TauCeti.W1p.valueL v₁) +
        spatialInner volume (heatDomain hD) (heatEmbed hD (u_t t).2) (heatEmbed hD v₂) +
        spatialInner volume (heatDomain hD) (heatGradL hD (u t).2) (TauCeti.W1p.valueL v₁) +
        spatialInner volume (heatDomain hD) (sweDepthMulGrad hD g hBar (u t).1) (heatEmbed hD v₂) =
        spatialInner volume (heatDomain hD) (f₁ t) (TauCeti.W1p.valueL v₁) +
          spatialInner volume (heatDomain hD) (f₂ t) (heatEmbed hD v₂)

theorem hasSWEWeakForm_def {D : ℝ} (hD : 0 < D) (g : ℝ)
    (hBar : TauCeti.W1p volume (heatDomain hD) 2) (T : ℝ) (u u_t : ℝ → SWESpace hD)
    (f₁ f₂ : ℝ → Lp ℝ 2 (volume.restrict (heatDomain hD : Set ℝ))) :
    HasSWEWeakForm hD g hBar T u u_t f₁ f₂ =
      (MemLp u 2 (volume.restrict (Set.Ioo 0 T)) ∧
        (∀ t ∈ Set.Ioc 0 T, HasDerivWithinAt u (u_t t) (Set.Ioc 0 T) t) ∧
        ∀ t ∈ Set.Ioc 0 T, ∀ (v₁ : TauCeti.W1p volume (heatDomain hD) 2) (v₂ : HeatSpace hD),
          spatialInner volume (heatDomain hD) (TauCeti.W1p.valueL (u_t t).1)
              (TauCeti.W1p.valueL v₁) +
            spatialInner volume (heatDomain hD) (heatEmbed hD (u_t t).2) (heatEmbed hD v₂) +
            spatialInner volume (heatDomain hD) (heatGradL hD (u t).2) (TauCeti.W1p.valueL v₁) +
            spatialInner volume (heatDomain hD) (sweDepthMulGrad hD g hBar (u t).1)
              (heatEmbed hD v₂) =
            spatialInner volume (heatDomain hD) (f₁ t) (TauCeti.W1p.valueL v₁) +
              spatialInner volume (heatDomain hD) (f₂ t) (heatEmbed hD v₂)) := by
  simp only [HasSWEWeakForm]

/-- Equivalence between `HasSWEWeakForm` (Section 4.2, weak form display) and
`HasWeakTimeEvoForm` with `L₁ = sweOpL hD g hBar` and `L₂ = sweEmbed hD`
(Section 4.2, operator `L` display). -/
theorem hasSWEWeakForm_iff_hasWeakTimeEvoForm {D : ℝ} (hD : 0 < D) (g : ℝ)
    (hBar : TauCeti.W1p volume (heatDomain hD) 2) (T : ℝ) (u u_t : ℝ → SWESpace hD)
    (f₁ f₂ : ℝ → Lp ℝ 2 (volume.restrict (heatDomain hD : Set ℝ))) :
    HasSWEWeakForm hD g hBar T u u_t f₁ f₂ ↔
      HasWeakTimeEvoForm volume (heatDomain hD) (sweEmbed hD) (sweOpL hD g hBar)
        (sweEmbed hD) T u u_t
        (fun _ t ↦ swePairLp (volume.restrict (heatDomain hD : Set ℝ)) (f₁ t, f₂ t)) := by
  rw [hasSWEWeakForm_def, hasWeakTimeEvoForm_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h t ht v ↦ ?_, fun h t ht v₁ v₂ ↦ ?_⟩
  · have hcomp := h t ht v.1 v.2
    rw [spatialInner_sweEmbed, spatialInner_sweOpL_sweEmbed, spatialInner_swePairLp_sweEmbed,
      ← add_assoc]
    exact hcomp
  · have hcomp := h t ht (v₁, v₂)
    rw [spatialInner_sweEmbed, spatialInner_sweOpL_sweEmbed, spatialInner_swePairLp_sweEmbed,
      ← add_assoc] at hcomp
    exact hcomp

/-- Linearized SWE QoI error representation (Section 4.2, error-estimate display). -/
theorem swe_error_rep_linear {D R τ T : ℝ} (hD : 0 < D) (g : ℝ)
    (hBar : TauCeti.W1p volume (heatDomain hD) 2)
    {f₁ f₂ : ℝ → Lp ℝ 2 (volume.restrict (heatDomain hD : Set ℝ))} {w : SWESpace hD}
    {u u_t U : ℝ → SWESpace hD} (hτ : 0 ≤ τ)
    (ht_t : thresholdTime (wQoI volume (heatDomain hD) (sweEmbed hD) w) u R τ T ∈
      crossingSet (wQoI volume (heatDomain hD) (sweEmbed hD) w) u R τ T)
    (ht_c : thresholdTime (wQoI volume (heatDomain hD) (sweEmbed hD) w) U R τ T ∈
      crossingSet (wQoI volume (heatDomain hD) (sweEmbed hD) w) U R τ T)
    (hw : HasSWEWeakForm hD g hBar T u u_t f₁ f₂)
    (hdenom : spatialInner volume (heatDomain hD) (sweEmbed hD w) (sweOpL hD g hBar
        (U (thresholdTime (wQoI volume (heatDomain hD) (sweEmbed hD) w) U R τ T))) -
      spatialInner volume (heatDomain hD) (sweEmbed hD w)
        (swePairLp (volume.restrict (heatDomain hD : Set ℝ))
          (f₁ (thresholdTime (wQoI volume (heatDomain hD) (sweEmbed hD) w) U R τ T),
           f₂ (thresholdTime (wQoI volume (heatDomain hD) (sweEmbed hD) w) U R τ T))) +
      spatialInner volume (heatDomain hD) (sweEmbed hD w) (sweOpL hD g hBar
        (u (thresholdTime (wQoI volume (heatDomain hD) (sweEmbed hD) w) U R τ T) -
         U (thresholdTime (wQoI volume (heatDomain hD) (sweEmbed hD) w) U R τ T))) ≠ 0) :
    qoiError (thresholdTime (wQoI volume (heatDomain hD) (sweEmbed hD) w) u R τ T)
        (thresholdTime (wQoI volume (heatDomain hD) (sweEmbed hD) w) U R τ T) =
      (spatialInner volume (heatDomain hD) (sweEmbed hD w) (sweEmbed hD (u (thresholdTime
          (wQoI volume (heatDomain hD) (sweEmbed hD) w) U R τ T) -
          U (thresholdTime (wQoI volume (heatDomain hD) (sweEmbed hD) w) U R τ T))) +
        spatialInner volume (heatDomain hD) (sweEmbed hD w) (temporalTaylorRem (sweEmbed hD) u u_t
          (thresholdTime (wQoI volume (heatDomain hD) (sweEmbed hD) w) U R τ T)
          (thresholdTime (wQoI volume (heatDomain hD) (sweEmbed hD) w) u R τ T))) /
      (spatialInner volume (heatDomain hD) (sweEmbed hD w) (sweOpL hD g hBar
          (U (thresholdTime (wQoI volume (heatDomain hD) (sweEmbed hD) w) U R τ T))) -
        spatialInner volume (heatDomain hD) (sweEmbed hD w)
          (swePairLp (volume.restrict (heatDomain hD : Set ℝ))
            (f₁ (thresholdTime (wQoI volume (heatDomain hD) (sweEmbed hD) w) U R τ T),
             f₂ (thresholdTime (wQoI volume (heatDomain hD) (sweEmbed hD) w) U R τ T))) +
        spatialInner volume (heatDomain hD) (sweEmbed hD w) (sweOpL hD g hBar
          (u (thresholdTime (wQoI volume (heatDomain hD) (sweEmbed hD) w) U R τ T) -
           U (thresholdTime (wQoI volume (heatDomain hD) (sweEmbed hD) w) U R τ T)))) := by
  have hw' := (hasSWEWeakForm_iff_hasWeakTimeEvoForm hD g hBar T u u_t f₁ f₂).mp hw
  exact qoiError_eq_err_rep_linear volume (heatDomain hD) (ι := sweEmbed hD)
    (L₁ := sweOpL hD g hBar) (L₂ := sweEmbed hD) hτ ht_t ht_c hw' hdenom

/-- SWE integration by parts (Section 4.2, adjoint PDE display): for
`v = (v₁, v₂) ∈ H¹(0, D) × H₀¹(0, D)`, `φ = (φ₁, φ₂) ∈ H₀¹(0, D) × H₀¹(0, D)`, and
`h̄ ∈ H¹(0, D)`, `∫₀ᴰ (φ₁ v₂' + φ₂ g h̄ v₁') dx = ∫₀ᴰ (-(g h̄ φ₂)' v₁ + (-φ₁') v₂) dx`. -/
theorem swe_adjoint_ibp {D : ℝ} (hD : 0 < D) (g : ℝ)
    (hBar : TauCeti.W1p volume (heatDomain hD) 2) (v : SWESpace hD)
    (φ : HeatSpace hD × HeatSpace hD) :
    ∫ x in (0 : ℝ)..D,
      (TauCeti.W1p.intervalRepresentativeL hD (φ.1 : TauCeti.W1p volume (heatDomain hD) 2)
          (projIcc 0 D hD.le x) *
        TauCeti.W1p.gradient (v.2 : TauCeti.W1p volume (heatDomain hD) 2) x +
      TauCeti.W1p.intervalRepresentativeL hD (φ.2 : TauCeti.W1p volume (heatDomain hD) 2)
          (projIcc 0 D hD.le x) *
        (g * TauCeti.W1p.intervalRepresentativeL hD hBar (projIcc 0 D hD.le x) *
          TauCeti.W1p.gradient v.1 x)) =
    ∫ x in (0 : ℝ)..D,
      (-TauCeti.W1p.gradient
          (g • w1pMulInterval hD hBar (φ.2 : TauCeti.W1p volume (heatDomain hD) 2)) x *
        TauCeti.W1p.intervalRepresentativeL hD v.1 (projIcc 0 D hD.le x) +
      (-TauCeti.W1p.gradient (φ.1 : TauCeti.W1p volume (heatDomain hD) 2) x) *
        TauCeti.W1p.intervalRepresentativeL hD (v.2 : TauCeti.W1p volume (heatDomain hD) 2)
          (projIcc 0 D hD.le x)) := by
  have hibp1 := TauCeti.W1p.integral_intervalRepresentativeL_mul_gradient_eq_sub hD
    (φ.1 : TauCeti.W1p volume (heatDomain hD) 2) (v.2 : TauCeti.W1p volume (heatDomain hD) 2)
  have htrace1 : TauCeti.W1p.intervalTraceL hD (φ.1 : TauCeti.W1p volume (heatDomain hD) 2) = 0 :=
    TauCeti.W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule hD φ.1.2
  rw [htrace1] at hibp1
  simp only [Prod.snd_zero, Prod.fst_zero, zero_mul, sub_self, zero_sub] at hibp1
  let ghφ₂ : TauCeti.W1p volume (heatDomain hD) 2 :=
    g • w1pMulInterval hD hBar (φ.2 : TauCeti.W1p volume (heatDomain hD) 2)
  have hghφ₂_mem : ghφ₂ ∈ TauCeti.w1p0Submodule volume (heatDomain hD) 2 :=
    Submodule.smul_mem _ g (w1pMulInterval_mem_w1p0Submodule_right hD hBar φ.2.2)
  have hibp2 := TauCeti.W1p.integral_intervalRepresentativeL_mul_gradient_eq_sub hD ghφ₂ v.1
  have htrace2 : TauCeti.W1p.intervalTraceL hD ghφ₂ = 0 :=
    TauCeti.W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule hD hghφ₂_mem
  rw [htrace2] at hibp2
  simp only [Prod.snd_zero, Prod.fst_zero, zero_mul, sub_self, zero_sub] at hibp2
  have hlhs_eq : (∫ x in (0 : ℝ)..D,
      TauCeti.W1p.intervalRepresentativeL hD (φ.2 : TauCeti.W1p volume (heatDomain hD) 2)
          (projIcc 0 D hD.le x) *
        (g * TauCeti.W1p.intervalRepresentativeL hD hBar (projIcc 0 D hD.le x) *
          TauCeti.W1p.gradient v.1 x)) =
      ∫ x in (0 : ℝ)..D,
        TauCeti.W1p.intervalRepresentativeL hD ghφ₂ (projIcc 0 D hD.le x) *
          TauCeti.W1p.gradient v.1 x := by
    rw [intervalIntegral_eq_setIntegral_Ioo hD.le, intervalIntegral_eq_setIntegral_Ioo hD.le]
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL hD ghφ₂,
      TauCeti.W1p.value_ae_eq_intervalRepresentativeL hD hBar,
      TauCeti.W1p.value_ae_eq_intervalRepresentativeL hD
        (φ.2 : TauCeti.W1p volume (heatDomain hD) 2),
      value_w1pMulInterval_ae hD hBar (φ.2 : TauCeti.W1p volume (heatDomain hD) 2),
      TauCeti.W1p.value_smul_ae g
        (w1pMulInterval hD hBar (φ.2 : TauCeti.W1p volume (heatDomain hD) 2))]
      with x hgh hh hφ₂ hmul hsmul
    have hval_gh : TauCeti.W1p.value ghφ₂ x =
        g * TauCeti.W1p.value hBar x *
          TauCeti.W1p.value (φ.2 : TauCeti.W1p volume (heatDomain hD) 2) x := by
      dsimp only [ghφ₂]
      rw [hsmul, Pi.smul_apply, smul_eq_mul, hmul, mul_assoc]
    rw [← hgh, hval_gh, ← hh, ← hφ₂]
    ring
  have hint1a : IntervalIntegrable (fun x ↦
      TauCeti.W1p.intervalRepresentativeL hD (φ.1 : TauCeti.W1p volume (heatDomain hD) 2)
          (projIcc 0 D hD.le x) *
        TauCeti.W1p.gradient (v.2 : TauCeti.W1p volume (heatDomain hD) 2) x) volume 0 D := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hD.le,
      integrableOn_Ioc_iff_integrableOn_Ioo]
    exact integrableOn_Ioo_of_memLp_two
      (memLp_mul_intervalRepFn hD (φ.1 : TauCeti.W1p volume (heatDomain hD) 2)
        (TauCeti.W1p.gradient (v.2 : TauCeti.W1p volume (heatDomain hD) 2)))
  have hint2a' : IntervalIntegrable (fun x ↦
      TauCeti.W1p.intervalRepresentativeL hD (φ.2 : TauCeti.W1p volume (heatDomain hD) 2)
          (projIcc 0 D hD.le x) *
        (g * TauCeti.W1p.intervalRepresentativeL hD hBar (projIcc 0 D hD.le x) *
          TauCeti.W1p.gradient v.1 x)) volume 0 D := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hD.le,
      integrableOn_Ioc_iff_integrableOn_Ioo]
    refine (integrableOn_Ioo_of_memLp_two (memLp_mul_intervalRepFn hD ghφ₂
      (TauCeti.W1p.gradient v.1))).congr_fun_ae ?_
    filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL hD ghφ₂,
      TauCeti.W1p.value_ae_eq_intervalRepresentativeL hD hBar,
      TauCeti.W1p.value_ae_eq_intervalRepresentativeL hD
        (φ.2 : TauCeti.W1p volume (heatDomain hD) 2),
      value_w1pMulInterval_ae hD hBar (φ.2 : TauCeti.W1p volume (heatDomain hD) 2),
      TauCeti.W1p.value_smul_ae g
        (w1pMulInterval hD hBar (φ.2 : TauCeti.W1p volume (heatDomain hD) 2))]
      with x hgh hh hφ₂ hmul hsmul
    have hval_gh : TauCeti.W1p.value ghφ₂ x =
        g * TauCeti.W1p.value hBar x *
          TauCeti.W1p.value (φ.2 : TauCeti.W1p volume (heatDomain hD) 2) x := by
      dsimp only [ghφ₂]
      rw [hsmul, Pi.smul_apply, smul_eq_mul, hmul, mul_assoc]
    dsimp only [intervalRepFn]
    rw [← hgh, hval_gh, ← hh, ← hφ₂]
    ring
  have hint1b : IntervalIntegrable (fun x ↦
      -TauCeti.W1p.gradient ghφ₂ x *
        TauCeti.W1p.intervalRepresentativeL hD v.1 (projIcc 0 D hD.le x)) volume 0 D := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hD.le,
      integrableOn_Ioc_iff_integrableOn_Ioo]
    refine (integrableOn_Ioo_of_memLp_two (memLp_mul_intervalRepFn hD v.1
      (TauCeti.W1p.gradient ghφ₂))).neg.congr_fun_ae (.of_forall fun x ↦ by
        dsimp only [Pi.neg_apply, intervalRepFn]
        ring)
  have hint2b : IntervalIntegrable (fun x ↦
      -TauCeti.W1p.gradient (φ.1 : TauCeti.W1p volume (heatDomain hD) 2) x *
        TauCeti.W1p.intervalRepresentativeL hD (v.2 : TauCeti.W1p volume (heatDomain hD) 2)
          (projIcc 0 D hD.le x)) volume 0 D := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hD.le,
      integrableOn_Ioc_iff_integrableOn_Ioo]
    refine (integrableOn_Ioo_of_memLp_two (memLp_mul_intervalRepFn hD
      (v.2 : TauCeti.W1p volume (heatDomain hD) 2)
      (TauCeti.W1p.gradient (φ.1 : TauCeti.W1p volume (heatDomain hD) 2)))).neg.congr_fun_ae
      (.of_forall fun x ↦ by
        dsimp only [Pi.neg_apply, intervalRepFn]
        ring)
  rw [intervalIntegral.integral_add hint1a hint2a', hlhs_eq, hibp1, hibp2,
    intervalIntegral.integral_add hint1b hint2b,
    show (∫ x in (0 : ℝ)..D, -TauCeti.W1p.gradient ghφ₂ x *
        TauCeti.W1p.intervalRepresentativeL hD v.1 (projIcc 0 D hD.le x)) =
      -∫ x in (0 : ℝ)..D, TauCeti.W1p.gradient ghφ₂ x *
        TauCeti.W1p.intervalRepresentativeL hD v.1 (projIcc 0 D hD.le x) by
      rw [← intervalIntegral.integral_neg]
      congr 1; ext x; ring,
    show (∫ x in (0 : ℝ)..D, -TauCeti.W1p.gradient (φ.1 : TauCeti.W1p volume (heatDomain hD) 2) x *
        TauCeti.W1p.intervalRepresentativeL hD (v.2 : TauCeti.W1p volume (heatDomain hD) 2)
          (projIcc 0 D hD.le x)) =
      -∫ x in (0 : ℝ)..D, TauCeti.W1p.gradient (φ.1 : TauCeti.W1p volume (heatDomain hD) 2) x *
        TauCeti.W1p.intervalRepresentativeL hD (v.2 : TauCeti.W1p volume (heatDomain hD) 2)
          (projIcc 0 D hD.le x) by
      rw [← intervalIntegral.integral_neg]
      congr 1; ext x; ring]
  dsimp only [ghφ₂]
  ring

private theorem spatialInner_eq_intervalIntegral_mul {D : ℝ} (hD : 0 < D)
    (f g : Lp ℝ 2 (volume.restrict (heatDomain hD : Set ℝ))) :
    spatialInner volume (heatDomain hD) f g = ∫ x in (0 : ℝ)..D, f x * g x := by
  rw [spatialInner_eq_setIntegral_mul]
  simp only [heatDomain, TopologicalSpace.Opens.coe_mk]
  rw [← intervalIntegral_eq_setIntegral_Ioo hD.le]

private theorem intervalIntegrable_lp_mul {D : ℝ} (hD : 0 < D)
    (f g : Lp ℝ 2 (volume.restrict (heatDomain hD : Set ℝ))) :
    IntervalIntegrable (fun x ↦ f x * g x) volume 0 D := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hD.le,
    integrableOn_Ioc_iff_integrableOn_Ioo]
  exact Integrable.congr (L2.integrable_inner (𝕜 := ℝ) f g)
    (.of_forall fun x ↦ by simp [RCLike.inner_apply, mul_comm])

private theorem swe_adjoint_lhs_eq {D : ℝ} (hD : 0 < D) (g : ℝ)
    (hBar : TauCeti.W1p volume (heatDomain hD) 2) (v : SWESpace hD)
    (φ : HeatSpace hD × HeatSpace hD) :
    ∫ x in (0 : ℝ)..D,
      (heatEmbed hD φ.1 x * heatGradL hD v.2 x +
        heatEmbed hD φ.2 x * sweDepthMulGrad hD g hBar v.1 x) =
    ∫ x in (0 : ℝ)..D,
      (TauCeti.W1p.intervalRepresentativeL hD (φ.1 : TauCeti.W1p volume (heatDomain hD) 2)
          (projIcc 0 D hD.le x) *
        TauCeti.W1p.gradient (v.2 : TauCeti.W1p volume (heatDomain hD) 2) x +
      TauCeti.W1p.intervalRepresentativeL hD (φ.2 : TauCeti.W1p volume (heatDomain hD) 2)
          (projIcc 0 D hD.le x) *
        (g * TauCeti.W1p.intervalRepresentativeL hD hBar (projIcc 0 D hD.le x) *
          TauCeti.W1p.gradient v.1 x)) := by
  rw [intervalIntegral_eq_setIntegral_Ioo hD.le, intervalIntegral_eq_setIntegral_Ioo hD.le]
  refine integral_congr_ae ?_
  filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL hD
      (φ.1 : TauCeti.W1p volume (heatDomain hD) 2),
    TauCeti.W1p.value_ae_eq_intervalRepresentativeL hD
      (φ.2 : TauCeti.W1p volume (heatDomain hD) 2),
    TauCeti.W1p.value_ae_eq_intervalRepresentativeL hD hBar,
    coeFn_sweDepthMulGrad hD g hBar v.1] with x hφ₁ hφ₂ hh hmul
  rw [heatEmbed_apply, hφ₁, heatGradL_apply, heatEmbed_apply, hφ₂, hmul, hh]

private theorem swe_adjoint_rhs_eq {D : ℝ} (hD : 0 < D) (g : ℝ)
    (hBar : TauCeti.W1p volume (heatDomain hD) 2) (v : SWESpace hD)
    (φ : HeatSpace hD × HeatSpace hD) :
    ∫ x in (0 : ℝ)..D,
      ((-TauCeti.W1p.gradient
          (g • w1pMulInterval hD hBar (φ.2 : TauCeti.W1p volume (heatDomain hD) 2))) x *
        TauCeti.W1p.valueL v.1 x +
      (-heatGradL hD φ.1) x * heatEmbed hD v.2 x) =
    ∫ x in (0 : ℝ)..D,
      (-TauCeti.W1p.gradient
          (g • w1pMulInterval hD hBar (φ.2 : TauCeti.W1p volume (heatDomain hD) 2)) x *
        TauCeti.W1p.intervalRepresentativeL hD v.1 (projIcc 0 D hD.le x) +
      (-TauCeti.W1p.gradient (φ.1 : TauCeti.W1p volume (heatDomain hD) 2) x) *
        TauCeti.W1p.intervalRepresentativeL hD (v.2 : TauCeti.W1p volume (heatDomain hD) 2)
          (projIcc 0 D hD.le x)) := by
  let ghφ₂ : TauCeti.W1p volume (heatDomain hD) 2 :=
    g • w1pMulInterval hD hBar (φ.2 : TauCeti.W1p volume (heatDomain hD) 2)
  rw [intervalIntegral_eq_setIntegral_Ioo hD.le, intervalIntegral_eq_setIntegral_Ioo hD.le]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_neg (TauCeti.W1p.gradient ghφ₂),
    Lp.coeFn_neg (heatGradL hD φ.1),
    TauCeti.W1p.value_ae_eq_intervalRepresentativeL hD v.1,
    TauCeti.W1p.value_ae_eq_intervalRepresentativeL hD
      (v.2 : TauCeti.W1p volume (heatDomain hD) 2)] with x hng hnf hv₁ hv₂
  rw [hng, Pi.neg_apply, TauCeti.W1p.valueL_apply, hv₁, hnf, Pi.neg_apply, heatGradL_apply,
    heatEmbed_apply, hv₂]

/-- First SWE adjoint initial condition `ψ⁽¹⁾ = w`
(Section 4.2, adjoint initial-condition display). -/
def sweAdjointInit1 {D : ℝ} (hD : 0 < D) (w : SWESpace hD) :
    Lp SWECoord 2 (volume.restrict (heatDomain hD : Set ℝ)) :=
  firstAdjointInit volume (heatDomain hD) (sweEmbed hD) w

theorem sweAdjointInit1_eq {D : ℝ} (hD : 0 < D) (w : SWESpace hD) :
    sweAdjointInit1 hD w = sweEmbed hD w := by
  rw [sweAdjointInit1, firstAdjointInit_def]

/-- Second SWE adjoint initial condition `ψ⁽²⁾ = -(Aᵀ w)_x = (-(g h̄ w₂)_x, -w_{1,x})`
(Section 4.2, adjoint initial-condition display). -/
def sweAdjointInit2 {D : ℝ} (hD : 0 < D) (g : ℝ)
    (hBar : TauCeti.W1p volume (heatDomain hD) 2) (w : SWESpace hD) :
    Lp SWECoord 2 (volume.restrict (heatDomain hD : Set ℝ)) :=
  swePairLp (volume.restrict (heatDomain hD : Set ℝ))
    (-TauCeti.W1p.gradient
      (g • w1pMulInterval hD hBar (w.2 : TauCeti.W1p volume (heatDomain hD) 2)),
     -TauCeti.W1p.gradient w.1)

theorem sweAdjointInit2_eq {D : ℝ} (hD : 0 < D) (g : ℝ)
    (hBar : TauCeti.W1p volume (heatDomain hD) 2) (w : SWESpace hD) :
    sweAdjointInit2 hD g hBar w =
      swePairLp (volume.restrict (heatDomain hD : Set ℝ))
        (-TauCeti.W1p.gradient
          (g • w1pMulInterval hD hBar (w.2 : TauCeti.W1p volume (heatDomain hD) 2)),
         -TauCeti.W1p.gradient w.1) := by
  rfl

/-- Spatial `L²` adjoint identity `(φ, L v) = (-(Aᵀ φ)_x, v)`
(Section 4.2, adjoint PDE display). -/
theorem spatialInner_sweOpL_eq_adjoint {D : ℝ} (hD : 0 < D) (g : ℝ)
    (hBar : TauCeti.W1p volume (heatDomain hD) 2) (v : SWESpace hD)
    (φ : HeatSpace hD × HeatSpace hD) :
    spatialInner volume (heatDomain hD)
        (sweEmbed hD ((φ.1 : TauCeti.W1p volume (heatDomain hD) 2), φ.2))
        (sweOpL hD g hBar v) =
      spatialInner volume (heatDomain hD)
        (sweAdjointInit2 hD g hBar ((φ.1 : TauCeti.W1p volume (heatDomain hD) 2), φ.2))
        (sweEmbed hD v) := by
  have hLHS : spatialInner volume (heatDomain hD)
      (sweEmbed hD ((φ.1 : TauCeti.W1p volume (heatDomain hD) 2), φ.2))
      (sweOpL hD g hBar v) =
      (∫ x in (0 : ℝ)..D, heatEmbed hD φ.1 x * heatGradL hD v.2 x) +
        (∫ x in (0 : ℝ)..D, heatEmbed hD φ.2 x * sweDepthMulGrad hD g hBar v.1 x) := by
    let φ_swe : SWESpace hD := ((φ.1 : TauCeti.W1p volume (heatDomain hD) 2), φ.2)
    have hc1 := spatialInner_comm volume (heatDomain hD) (heatGradL hD v.2)
      (TauCeti.W1p.valueL φ_swe.1)
    have hc2 := spatialInner_comm volume (heatDomain hD) (sweDepthMulGrad hD g hBar v.1)
      (heatEmbed hD φ_swe.2)
    change spatialInner volume (heatDomain hD) (sweEmbed hD φ_swe) (sweOpL hD g hBar v) = _
    rw [spatialInner_comm volume (heatDomain hD) (sweEmbed hD φ_swe) (sweOpL hD g hBar v),
      spatialInner_sweOpL_sweEmbed, hc1, hc2,
      spatialInner_eq_intervalIntegral_mul, spatialInner_eq_intervalIntegral_mul]
    dsimp only [φ_swe]
    rw [TauCeti.W1p.valueL_apply, ← heatEmbed_apply]
  have hRHS := calc
    spatialInner volume (heatDomain hD)
        (sweAdjointInit2 hD g hBar ((φ.1 : TauCeti.W1p volume (heatDomain hD) 2), φ.2))
        (sweEmbed hD v)
      = spatialInner volume (heatDomain hD)
          (-TauCeti.W1p.gradient
            (g • w1pMulInterval hD hBar (φ.2 : TauCeti.W1p volume (heatDomain hD) 2)))
          (TauCeti.W1p.valueL v.1) +
        spatialInner volume (heatDomain hD) (-heatGradL hD φ.1) (heatEmbed hD v.2) := by
          rw [sweAdjointInit2, spatialInner_swePairLp_sweEmbed]
          dsimp only
          exact congrArg₂ (· + ·) rfl
            (congrArg (fun z ↦ spatialInner volume (heatDomain hD) (-z) (heatEmbed hD v.2))
              (heatGradL_apply hD φ.1).symm)
    _ = (∫ x in (0 : ℝ)..D,
          (-TauCeti.W1p.gradient
            (g • w1pMulInterval hD hBar (φ.2 : TauCeti.W1p volume (heatDomain hD) 2))) x *
          TauCeti.W1p.valueL v.1 x) +
        (∫ x in (0 : ℝ)..D, (-heatGradL hD φ.1) x * heatEmbed hD v.2 x) :=
          congrArg₂ (· + ·)
            (spatialInner_eq_intervalIntegral_mul hD _ _)
            (spatialInner_eq_intervalIntegral_mul hD _ _)
  have hstep1 : (∫ x in (0 : ℝ)..D, heatEmbed hD φ.1 x * heatGradL hD v.2 x) +
      (∫ x in (0 : ℝ)..D, heatEmbed hD φ.2 x * sweDepthMulGrad hD g hBar v.1 x) =
      ∫ x in (0 : ℝ)..D,
        (heatEmbed hD φ.1 x * heatGradL hD v.2 x +
          heatEmbed hD φ.2 x * sweDepthMulGrad hD g hBar v.1 x) :=
    (intervalIntegral.integral_add
      (intervalIntegrable_lp_mul hD (heatEmbed hD φ.1) (heatGradL hD v.2))
      (intervalIntegrable_lp_mul hD (heatEmbed hD φ.2) (sweDepthMulGrad hD g hBar v.1))).symm
  have hstep2 := swe_adjoint_lhs_eq hD g hBar v φ
  have hstep3 := swe_adjoint_ibp hD g hBar v φ
  have hstep4 := (swe_adjoint_rhs_eq hD g hBar v φ).symm
  have hstep5 : (∫ x in (0 : ℝ)..D,
      ((-TauCeti.W1p.gradient
          (g • w1pMulInterval hD hBar (φ.2 : TauCeti.W1p volume (heatDomain hD) 2))) x *
        TauCeti.W1p.valueL v.1 x +
      (-heatGradL hD φ.1) x * heatEmbed hD v.2 x)) =
      (∫ x in (0 : ℝ)..D,
        (-TauCeti.W1p.gradient
          (g • w1pMulInterval hD hBar (φ.2 : TauCeti.W1p volume (heatDomain hD) 2))) x *
        TauCeti.W1p.valueL v.1 x) +
      (∫ x in (0 : ℝ)..D, (-heatGradL hD φ.1) x * heatEmbed hD v.2 x) :=
    intervalIntegral.integral_add
      (intervalIntegrable_lp_mul hD
        (-TauCeti.W1p.gradient
          (g • w1pMulInterval hD hBar (φ.2 : TauCeti.W1p volume (heatDomain hD) 2)))
        (TauCeti.W1p.valueL v.1))
      (intervalIntegrable_lp_mul hD (-heatGradL hD φ.1) (heatEmbed hD v.2))
  exact hLHS.trans
    ((hstep1.trans (hstep2.trans (hstep3.trans (hstep4.trans hstep5)))).trans hRHS.symm)

/-- Second SWE adjoint pairing `(ψ⁽²⁾, v) = (w, L v)` when `w₁ ∈ H₀¹(0, D)` (`w ∈ H₀¹ × H₀¹`).
-/
theorem spatialInner_sweAdjointInit2_eq {D : ℝ} (hD : 0 < D) (g : ℝ)
    (hBar : TauCeti.W1p volume (heatDomain hD) 2) (w₁ : HeatSpace hD) (w₂ : HeatSpace hD)
    (v : SWESpace hD) :
    spatialInner volume (heatDomain hD)
        (sweAdjointInit2 hD g hBar
          ((w₁ : TauCeti.W1p volume (heatDomain hD) 2), w₂))
        (sweEmbed hD v) =
      spatialInner volume (heatDomain hD)
        (sweEmbed hD ((w₁ : TauCeti.W1p volume (heatDomain hD) 2), w₂))
        (sweOpL hD g hBar v) :=
  (spatialInner_sweOpL_eq_adjoint hD g hBar v (w₁, w₂)).symm

end ShallowWaterEquations

end Papers.arxiv_2111_09834

end
