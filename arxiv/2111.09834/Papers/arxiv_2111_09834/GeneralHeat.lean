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

public import Papers.arxiv_2111_09834.AdjointErrorEstimate
public import TauCeti.Analysis.Sobolev.W1p.Zero

import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence
import TauCeti.Topology.Algebra.Module.Trace

/-!
# Heat Equation on General Open Domains `Ω ⊂ ℝⁿ` (`\S 4.1`)

Formalization of Section 4.1 (`\S 4.1`, `eq:heat`, `eq:heat_weak`, `heat_error`, `heat_adj`,
`heat_adj_inits`) of Chaudhry, Estep, Giannini, Stevens, and Tavener, *"Error estimation for the
time to a threshold value in evolutionary partial differential equations"*
(`PDE_NSQOI_BIT.tex`, lines 426–487) on an arbitrary open domain `Ω : Opens E` in a
finite-dimensional real inner product space `E` (e.g., `Ω ⊂ ℝⁿ`), without boundary regularity
assumptions.

## Main declarations

* `HeatSpaceOn`, `heatEmbedOn`, `heatGradLOn`: `H₀¹(Ω)`, canonical `L²(Ω)` embedding `ι`, and
  weak gradient `L₁ = L₂ = ∇ : H₀¹(Ω) →L[ℝ] L²(Ω; E)`.
* `heatNegDerivAdjointOn`, `heatLaplacianOn`: weak negative divergence `-div` (`L₂^*`) and strong
  Dirichlet negative Laplacian `L = -∇² = -div ∘ ∇` on `{u ∈ H₀¹(Ω) | Δu ∈ L²(Ω)}`.
* `mem_domain_heatLaplacianOn_of_hasWeakFDerivOn`, `heatLaplacianOn_apply_of_hasWeakFDerivOn`:
  verification that `u ∈ H₀¹(Ω)` with `∇u` weakly differentiable in `L²(Ω; E →L[ℝ] E)` lies in
  `D(L)` with `L u = -tr(D(∇u))`.
* `heat_ibp_on`, `heatLaplacianOn_symm`, `hasFormalAdjoint_heatLaplacian_on`,
  `hasOperatorSplit_heat_on`: integration by parts `(∇u, ∇v) = (-∇²u, v)`, symmetry, formal
  adjointness, and operator splitting `L = L₂^* L₁`.
* `heat_strong_of_weak_on`, `heat_weak_of_strong_on`, `heat_error_rep_on`,
  `heat_computable_estimate_on`, `firstAdjointInit_heat_on`, `secondAdjointInit_heat_on`,
  `thirdAdjointInit_heat_on`, `adjointEstimate_second_heat_on`: weak/strong equivalence, QoI error
  representation, computable estimate, and adjoint initial conditions on general `Ω ⊂ ℝⁿ`.
-/

public section

noncomputable section

namespace Papers.arxiv_2111_09834

open MeasureTheory Set Filter TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace LinearPMap

section GeneralHeatEquation

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] (Ω : Opens E)

/-- Homogeneous Dirichlet Sobolev space `H₀¹(Ω)` on an open domain `Ω ⊂ E`. -/
@[expose]
def HeatSpaceOn : Type _ := TauCeti.W1p0 μ Ω 2

instance : SeminormedAddCommGroup (HeatSpaceOn μ Ω) :=
  TauCeti.instSeminormedAddCommGroupW1p0

instance : NormedSpace ℝ (HeatSpaceOn μ Ω) :=
  TauCeti.instNormedSpaceW1p0

private theorem heatSpaceOn_add_val (u v : HeatSpaceOn μ Ω) :
    ((u + v : HeatSpaceOn μ Ω) : TauCeti.W1p0 μ Ω 2).1 =
      (u : TauCeti.W1p0 μ Ω 2).1 + (v : TauCeti.W1p0 μ Ω 2).1 := by
  let u0 : TauCeti.W1p0 μ Ω 2 := u
  let v0 : TauCeti.W1p0 μ Ω 2 := v
  change (u0 + v0 : TauCeti.W1p0 μ Ω 2).1 = u0.1 + v0.1
  exact Submodule.coe_add u0 v0

private theorem heatSpaceOn_smul_val (c : ℝ) (u : HeatSpaceOn μ Ω) :
    ((c • u : HeatSpaceOn μ Ω) : TauCeti.W1p0 μ Ω 2).1 =
      c • (u : TauCeti.W1p0 μ Ω 2).1 := by
  let u0 : TauCeti.W1p0 μ Ω 2 := u
  change (c • u0 : TauCeti.W1p0 μ Ω 2).1 = c • u0.1
  exact Submodule.coe_smul c u0

private theorem heatSpaceOn_norm (u : HeatSpaceOn μ Ω) :
    ‖u‖ = ‖(u : TauCeti.W1p0 μ Ω 2).1‖ :=
  rfl

private theorem heatEmbedOn_map_add (u v : HeatSpaceOn μ Ω) :
    TauCeti.W1p.value ((u + v : HeatSpaceOn μ Ω) : TauCeti.W1p0 μ Ω 2).1 =
      TauCeti.W1p.value (u : TauCeti.W1p0 μ Ω 2).1 +
        TauCeti.W1p.value (v : TauCeti.W1p0 μ Ω 2).1 := by
  rw [heatSpaceOn_add_val, ← TauCeti.W1p.valueL_apply, ← TauCeti.W1p.valueL_apply,
    ← TauCeti.W1p.valueL_apply, map_add]

private theorem heatEmbedOn_map_smul (c : ℝ) (u : HeatSpaceOn μ Ω) :
    TauCeti.W1p.value ((c • u : HeatSpaceOn μ Ω) : TauCeti.W1p0 μ Ω 2).1 =
      c • TauCeti.W1p.value (u : TauCeti.W1p0 μ Ω 2).1 := by
  rw [heatSpaceOn_smul_val, ← TauCeti.W1p.valueL_apply, ← TauCeti.W1p.valueL_apply,
    map_smul]

private theorem heatEmbedOn_bound (u : HeatSpaceOn μ Ω) :
    ‖TauCeti.W1p.value (u : TauCeti.W1p0 μ Ω 2).1‖ ≤
      ‖(TauCeti.W1p.valueL (mu := μ) (Omega := Ω) (p := 2))‖ * ‖u‖ := by
  rw [heatSpaceOn_norm, ← TauCeti.W1p.valueL_apply]
  exact (TauCeti.W1p.valueL (mu := μ) (Omega := Ω) (p := 2)).le_opNorm _

/-- Canonical `L²(Ω)` embedding `ι : H₀¹(Ω) →L[ℝ] L²(Ω)`. -/
def heatEmbedOn : HeatSpaceOn μ Ω →L[ℝ] Lp ℝ 2 (μ.restrict Ω) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ TauCeti.W1p.value (u : TauCeti.W1p0 μ Ω 2).1
      map_add' := heatEmbedOn_map_add μ Ω
      map_smul' := fun c u ↦ by
        rw [RingHom.id_apply]
        exact heatEmbedOn_map_smul μ Ω c u }
    ‖(TauCeti.W1p.valueL (mu := μ) (Omega := Ω) (p := 2))‖
    (heatEmbedOn_bound μ Ω)

theorem heatEmbedOn_apply (u : HeatSpaceOn μ Ω) :
    heatEmbedOn μ Ω u = TauCeti.W1p.value (u : TauCeti.W1p0 μ Ω 2).1 := by
  rfl

private theorem heatGradLOn_map_add (u v : HeatSpaceOn μ Ω) :
    TauCeti.W1p.gradient ((u + v : HeatSpaceOn μ Ω) : TauCeti.W1p0 μ Ω 2).1 =
      TauCeti.W1p.gradient (u : TauCeti.W1p0 μ Ω 2).1 +
        TauCeti.W1p.gradient (v : TauCeti.W1p0 μ Ω 2).1 := by
  rw [heatSpaceOn_add_val, ← TauCeti.W1p.gradientL_apply, ← TauCeti.W1p.gradientL_apply,
    ← TauCeti.W1p.gradientL_apply, map_add]

private theorem heatGradLOn_map_smul (c : ℝ) (u : HeatSpaceOn μ Ω) :
    TauCeti.W1p.gradient ((c • u : HeatSpaceOn μ Ω) : TauCeti.W1p0 μ Ω 2).1 =
      c • TauCeti.W1p.gradient (u : TauCeti.W1p0 μ Ω 2).1 := by
  rw [heatSpaceOn_smul_val, ← TauCeti.W1p.gradientL_apply, ← TauCeti.W1p.gradientL_apply,
    map_smul]

private theorem heatGradLOn_bound (u : HeatSpaceOn μ Ω) :
    ‖TauCeti.W1p.gradient (u : TauCeti.W1p0 μ Ω 2).1‖ ≤
      ‖(TauCeti.W1p.gradientL (mu := μ) (Omega := Ω) (p := 2))‖ * ‖u‖ := by
  rw [heatSpaceOn_norm, ← TauCeti.W1p.gradientL_apply]
  exact (TauCeti.W1p.gradientL (mu := μ) (Omega := Ω) (p := 2)).le_opNorm _

/-- Weak gradient operator `L₁ = L₂ = ∇ : H₀¹(Ω) →L[ℝ] L²(Ω; E)`. -/
def heatGradLOn : HeatSpaceOn μ Ω →L[ℝ] Lp E 2 (μ.restrict Ω) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ TauCeti.W1p.gradient (u : TauCeti.W1p0 μ Ω 2).1
      map_add' := heatGradLOn_map_add μ Ω
      map_smul' := fun c u ↦ by
        rw [RingHom.id_apply]
        exact heatGradLOn_map_smul μ Ω c u }
    ‖(TauCeti.W1p.gradientL (mu := μ) (Omega := Ω) (p := 2))‖
    (heatGradLOn_bound μ Ω)

theorem heatGradLOn_apply (u : HeatSpaceOn μ Ω) :
    heatGradLOn μ Ω u = TauCeti.W1p.gradient (u : TauCeti.W1p0 μ Ω 2).1 := by
  rfl

private theorem denseRange_heatEmbedOn : DenseRange (heatEmbedOn μ Ω) := by
  intro y
  have hy := TauCeti.W1p0.denseRange_valueL_two (mu := μ) (Omega := Ω) y
  refine mem_closure_iff_nhds.mpr fun s hs ↦ ?_
  obtain ⟨_, hzs, u, rfl⟩ := mem_closure_iff_nhds.mp hy s hs
  let u' : HeatSpaceOn μ Ω := u
  refine ⟨_, hzs, u', ?_⟩
  rw [heatEmbedOn_apply, TauCeti.W1p0.valueL_apply]

private def heatDivDomainSubmodule : Submodule ℝ (Lp E 2 (μ.restrict Ω)) where
  carrier := {y : Lp E 2 (μ.restrict Ω) | ∃ h : Lp ℝ 2 (μ.restrict Ω),
    ∀ φ : 𝓓(Ω, ℝ),
      spatialInner μ Ω y (TauCeti.gradientTestFunctionLp 2 φ) =
        spatialInner μ Ω h (TauCeti.testFunctionLp 2 φ)}
  add_mem' := by
    rintro y₁ y₂ ⟨h₁, hh₁⟩ ⟨h₂, hh₂⟩
    exact ⟨h₁ + h₂, fun φ ↦ by
      rw [spatialInner_add_left, spatialInner_add_left, hh₁ φ, hh₂ φ]⟩
  zero_mem' := ⟨0, fun φ ↦ by simp⟩
  smul_mem' := by
    rintro c y ⟨h, hh⟩
    exact ⟨c • h, fun φ ↦ by
      rw [spatialInner_smul_left, spatialInner_smul_left, hh φ]⟩

private def heatDivWitness {y : Lp E 2 (μ.restrict Ω)}
    (hy : y ∈ heatDivDomainSubmodule μ Ω) : Lp ℝ 2 (μ.restrict Ω) :=
  Classical.choose hy

private theorem heatDivWitness_spec {y : Lp E 2 (μ.restrict Ω)}
    (hy : y ∈ heatDivDomainSubmodule μ Ω) (φ : 𝓓(Ω, ℝ)) :
    spatialInner μ Ω y (TauCeti.gradientTestFunctionLp 2 φ) =
      spatialInner μ Ω (heatDivWitness μ Ω hy) (TauCeti.testFunctionLp 2 φ) :=
  Classical.choose_spec hy φ

private theorem heatDiv_unique {h₁ h₂ : Lp ℝ 2 (μ.restrict Ω)}
    (hh : ∀ φ : 𝓓(Ω, ℝ),
      spatialInner μ Ω h₁ (TauCeti.testFunctionLp 2 φ) =
        spatialInner μ Ω h₂ (TauCeti.testFunctionLp 2 φ)) :
    h₁ = h₂ := by
  have horth : ∀ v : HeatSpaceOn μ Ω,
      spatialInner μ Ω (h₁ - h₂) (heatEmbedOn μ Ω v) = 0 := by
    let s : Set (TauCeti.W1p μ Ω 2) :=
      {v | ⟪h₁ - h₂, TauCeti.W1p.valueL v⟫_ℝ = 0}
    have hs_closed : IsClosed s :=
      isClosed_eq (continuous_const.inner TauCeti.W1p.valueL.continuous) continuous_const
    have hsub : (TauCeti.w1p0Submodule μ Ω 2 : Set (TauCeti.W1p μ Ω 2)) ⊆ s :=
      TauCeti.w1p0Submodule_subset_of_isClosed hs_closed fun φ ↦ by
        simp only [s, Set.mem_ofPred_eq, TauCeti.W1p.valueL_apply,
          TauCeti.W1p.value_ofTestFunctionₗ, ← spatialInner_def]
        rw [spatialInner_sub_left, hh φ, sub_self]
    intro v
    rw [spatialInner_def, heatEmbedOn_apply, ← TauCeti.W1p.valueL_apply]
    exact hsub (v : TauCeti.W1p0 μ Ω 2).2
  have hdense : DenseRange (heatEmbedOn μ Ω) := denseRange_heatEmbedOn μ Ω
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (congrFun (hdense.equalizer
    (continuous_const.inner continuous_id) continuous_const
    (funext fun v ↦ by simpa [spatialInner_def] using horth v)) (h₁ - h₂)))

private theorem heatDivWitness_add {y₁ y₂ : Lp E 2 (μ.restrict Ω)}
    (hy₁ : y₁ ∈ heatDivDomainSubmodule μ Ω) (hy₂ : y₂ ∈ heatDivDomainSubmodule μ Ω)
    (hy₁₂ : y₁ + y₂ ∈ heatDivDomainSubmodule μ Ω) :
    heatDivWitness μ Ω hy₁₂ = heatDivWitness μ Ω hy₁ + heatDivWitness μ Ω hy₂ :=
  heatDiv_unique μ Ω fun φ ↦ by
    rw [← heatDivWitness_spec μ Ω hy₁₂ φ, spatialInner_add_left,
      heatDivWitness_spec μ Ω hy₁ φ, heatDivWitness_spec μ Ω hy₂ φ, spatialInner_add_left]

private theorem heatDivWitness_smul (c : ℝ) {y : Lp E 2 (μ.restrict Ω)}
    (hy : y ∈ heatDivDomainSubmodule μ Ω) (hcy : c • y ∈ heatDivDomainSubmodule μ Ω) :
    heatDivWitness μ Ω hcy = c • heatDivWitness μ Ω hy :=
  heatDiv_unique μ Ω fun φ ↦ by
    rw [← heatDivWitness_spec μ Ω hcy φ, spatialInner_smul_left,
      heatDivWitness_spec μ Ω hy φ, spatialInner_smul_left]

/-- Formal `L²(Ω)` adjoint `-div` of `∇ : H₀¹(Ω) →L[ℝ] L²(Ω; E)` with domain `H(div; Ω)`. -/
def heatNegDerivAdjointOn :
    Lp E 2 (μ.restrict Ω) →ₗ.[ℝ] Lp ℝ 2 (μ.restrict Ω) :=
  LinearPMap.mk (heatDivDomainSubmodule μ Ω)
    { toFun := fun y ↦ heatDivWitness μ Ω y.2
      map_add' := fun y₁ y₂ ↦ heatDivWitness_add μ Ω y₁.2 y₂.2 (y₁ + y₂).2
      map_smul' := fun c y ↦ heatDivWitness_smul μ Ω c y.2 (c • y).2 }

theorem mem_domain_heatNegDerivAdjointOn_iff {y : Lp E 2 (μ.restrict Ω)} :
    y ∈ (heatNegDerivAdjointOn μ Ω).domain ↔ ∃ h : Lp ℝ 2 (μ.restrict Ω), ∀ φ : 𝓓(Ω, ℝ),
      spatialInner μ Ω y (TauCeti.gradientTestFunctionLp 2 φ) =
        spatialInner μ Ω h (TauCeti.testFunctionLp 2 φ) :=
  Iff.rfl

theorem heatNegDerivAdjointOn_apply_eq {y : Lp E 2 (μ.restrict Ω)}
    (hy : y ∈ (heatNegDerivAdjointOn μ Ω).domain) {h : Lp ℝ 2 (μ.restrict Ω)}
    (hh : ∀ φ : 𝓓(Ω, ℝ),
      spatialInner μ Ω y (TauCeti.gradientTestFunctionLp 2 φ) =
        spatialInner μ Ω h (TauCeti.testFunctionLp 2 φ)) :
    heatNegDerivAdjointOn μ Ω ⟨y, hy⟩ = h :=
  heatDiv_unique μ Ω fun φ ↦ (heatDivWitness_spec μ Ω hy φ).symm.trans (hh φ)

private theorem heatLaplacianWitness_add {u₁ u₂ : HeatSpaceOn μ Ω}
    (hu₁ : heatGradLOn μ Ω u₁ ∈ heatDivDomainSubmodule μ Ω)
    (hu₂ : heatGradLOn μ Ω u₂ ∈ heatDivDomainSubmodule μ Ω)
    (hu₁₂ : heatGradLOn μ Ω (u₁ + u₂) ∈ heatDivDomainSubmodule μ Ω) :
    heatDivWitness μ Ω hu₁₂ = heatDivWitness μ Ω hu₁ + heatDivWitness μ Ω hu₂ := by
  have hsum : heatGradLOn μ Ω (u₁ + u₂) = heatGradLOn μ Ω u₁ + heatGradLOn μ Ω u₂ :=
    map_add _ _ _
  exact heatDiv_unique μ Ω fun φ ↦ by
    rw [← heatDivWitness_spec μ Ω hu₁₂ φ, hsum, spatialInner_add_left,
      heatDivWitness_spec μ Ω hu₁ φ, heatDivWitness_spec μ Ω hu₂ φ, spatialInner_add_left]

private theorem heatLaplacianWitness_smul (c : ℝ) {u : HeatSpaceOn μ Ω}
    (hu : heatGradLOn μ Ω u ∈ heatDivDomainSubmodule μ Ω)
    (hcu : heatGradLOn μ Ω (c • u) ∈ heatDivDomainSubmodule μ Ω) :
    heatDivWitness μ Ω hcu = c • heatDivWitness μ Ω hu := by
  have hsmul : heatGradLOn μ Ω (c • u) = c • heatGradLOn μ Ω u := map_smul _ _ _
  exact heatDiv_unique μ Ω fun φ ↦ by
    rw [← heatDivWitness_spec μ Ω hcu φ, hsmul, spatialInner_smul_left,
      heatDivWitness_spec μ Ω hu φ, spatialInner_smul_left]

/-- Strong Dirichlet negative Laplacian `L = -∇² = -div ∘ ∇` on
`{u ∈ H₀¹(Ω) | Δu ∈ L²(Ω)}`. -/
def heatLaplacianOn : HeatSpaceOn μ Ω →ₗ.[ℝ] Lp ℝ 2 (μ.restrict Ω) :=
  LinearPMap.mk ((heatDivDomainSubmodule μ Ω).comap (heatGradLOn μ Ω).toLinearMap)
    { toFun := fun u ↦ heatDivWitness μ Ω u.2
      map_add' := fun u₁ u₂ ↦ heatLaplacianWitness_add μ Ω u₁.2 u₂.2 (u₁ + u₂).2
      map_smul' := fun c u ↦ heatLaplacianWitness_smul μ Ω c u.2 (c • u).2 }

theorem mem_domain_heatLaplacianOn_iff {u : HeatSpaceOn μ Ω} :
    u ∈ (heatLaplacianOn μ Ω).domain ↔
      heatGradLOn μ Ω u ∈ (heatNegDerivAdjointOn μ Ω).domain :=
  Iff.rfl

theorem heatLaplacianOn_apply_eq {u : HeatSpaceOn μ Ω}
    (hu : u ∈ (heatLaplacianOn μ Ω).domain) {h : Lp ℝ 2 (μ.restrict Ω)}
    (hh : ∀ φ : 𝓓(Ω, ℝ),
      spatialInner μ Ω (heatGradLOn μ Ω u) (TauCeti.gradientTestFunctionLp 2 φ) =
        spatialInner μ Ω h (TauCeti.testFunctionLp 2 φ)) :
    heatLaplacianOn μ Ω ⟨u, hu⟩ = h :=
  heatDiv_unique μ Ω fun φ ↦ (heatDivWitness_spec μ Ω hu φ).symm.trans (hh φ)

/-- Formal adjoint property `(y, ∇v) = (-div y, v)` for `L₂ = ∇` on `H₀¹(Ω)`. -/
theorem hasFormalAdjoint_heatLaplacian_on :
    HasFormalAdjoint μ Ω (heatEmbedOn μ Ω) (heatGradLOn μ Ω) (heatNegDerivAdjointOn μ Ω) := by
  rw [hasFormalAdjoint_iff]
  intro y v
  let s : Set (TauCeti.W1p μ Ω 2) :=
    {w | ⟪(y : Lp E 2 (μ.restrict Ω)), TauCeti.W1p.gradientL w⟫_ℝ =
      ⟪heatNegDerivAdjointOn μ Ω y, TauCeti.W1p.valueL w⟫_ℝ}
  have hs_closed : IsClosed s :=
    isClosed_eq (continuous_const.inner TauCeti.W1p.gradientL.continuous)
      (continuous_const.inner TauCeti.W1p.valueL.continuous)
  have hsub : (TauCeti.w1p0Submodule μ Ω 2 : Set (TauCeti.W1p μ Ω 2)) ⊆ s :=
    TauCeti.w1p0Submodule_subset_of_isClosed hs_closed fun φ ↦ by
      simp only [s, Set.mem_ofPred_eq, TauCeti.W1p.gradientL_apply, TauCeti.W1p.valueL_apply,
        TauCeti.W1p.gradient_ofTestFunctionₗ, TauCeti.W1p.value_ofTestFunctionₗ,
        ← spatialInner_def]
      exact heatDivWitness_spec μ Ω y.2 φ
  rw [spatialInner_def, spatialInner_def, heatGradLOn_apply, heatEmbedOn_apply,
    ← TauCeti.W1p.gradientL_apply, ← TauCeti.W1p.valueL_apply]
  exact hsub (v : TauCeti.W1p0 μ Ω 2).2

/-- Operator splitting `L = L₂* L₁` with `L₁ = L₂ = ∇` and `L = -∇²` on `Ω`. -/
theorem hasOperatorSplit_heat_on :
    HasOperatorSplit μ Ω (heatGradLOn μ Ω) (heatNegDerivAdjointOn μ Ω) (heatLaplacianOn μ Ω) := by
  rw [hasOperatorSplit_iff]
  intro u
  exact ⟨u.2, rfl⟩

/-- Integration by parts `(∇u, ∇v) = (-∇²u, v)` on `Ω` for `u ∈ D(L)` and `v ∈ H₀¹(Ω)`. -/
theorem heat_ibp_on {u : HeatSpaceOn μ Ω} (hu : u ∈ (heatLaplacianOn μ Ω).domain)
    (v : HeatSpaceOn μ Ω) :
    spatialInner μ Ω (heatGradLOn μ Ω u) (heatGradLOn μ Ω v) =
      spatialInner μ Ω (heatLaplacianOn μ Ω ⟨u, hu⟩) (heatEmbedOn μ Ω v) :=
  (hasOperatorSplit_heat_on μ Ω).inner_eq (hasFormalAdjoint_heatLaplacian_on μ Ω) ⟨u, hu⟩ v

/-- Symmetry `(-∇²u, v) = (u, -∇²v)` of `heatLaplacianOn` on `D(L) × D(L)`. -/
theorem heatLaplacianOn_symm {u v : HeatSpaceOn μ Ω}
    (hu : u ∈ (heatLaplacianOn μ Ω).domain) (hv : v ∈ (heatLaplacianOn μ Ω).domain) :
    spatialInner μ Ω (heatLaplacianOn μ Ω ⟨u, hu⟩) (heatEmbedOn μ Ω v) =
      spatialInner μ Ω (heatEmbedOn μ Ω u) (heatLaplacianOn μ Ω ⟨v, hv⟩) := by
  rw [← heat_ibp_on μ Ω hu v, spatialInner_comm μ Ω (heatGradLOn μ Ω u),
    heat_ibp_on μ Ω hv u, spatialInner_comm μ Ω]

private theorem spatialInner_grad_testFunction_eq {u : HeatSpaceOn μ Ω}
    {G : Lp (E →L[ℝ] E) 2 (μ.restrict Ω)}
    (hG : TauCeti.HasWeakFDerivOn μ Ω (heatGradLOn μ Ω u) G) (φ : 𝓓(Ω, ℝ)) :
    spatialInner μ Ω (heatGradLOn μ Ω u) (TauCeti.gradientTestFunctionLp 2 φ) =
      spatialInner μ Ω (-(TauCeti.traceCLM ℝ E).compLpL 2 (μ.restrict Ω) G)
        (TauCeti.testFunctionLp 2 φ) := by
  have hlhs : spatialInner μ Ω (heatGradLOn μ Ω u) (TauCeti.gradientTestFunctionLp 2 φ) =
      ∫ x, ⟪∇ (φ : E → ℝ) x, (heatGradLOn μ Ω u) x⟫_ℝ ∂μ := by
    rw [spatialInner_eq_setIntegral]
    have hcongr : ∫ x in (Ω : Set E),
          ⟪(heatGradLOn μ Ω u) x, TauCeti.gradientTestFunctionLp (mu := μ) 2 φ x⟫_ℝ ∂μ =
        ∫ x in (Ω : Set E), ⟪(heatGradLOn μ Ω u) x, ∇ (φ : E → ℝ) x⟫_ℝ ∂μ :=
      integral_congr_ae
        ((TauCeti.gradientTestFunctionLp_apply_ae 2 φ).mono fun x hx ↦ by dsimp only; rw [hx])
    rw [hcongr, TestFunction.setIntegral_inner_gradient_eq_integral_inner_gradient φ _
      φ.tsupport_subset]
    exact integral_congr_ae (.of_forall fun x ↦ real_inner_comm _ _)
  have hrhs : spatialInner μ Ω (-(TauCeti.traceCLM ℝ E).compLpL 2 (μ.restrict Ω) G)
        (TauCeti.testFunctionLp 2 φ) =
      -∫ x, (φ : E → ℝ) x • LinearMap.trace ℝ E (G x) ∂μ := by
    rw [spatialInner_eq_setIntegral]
    have hae : ∀ᵐ x ∂μ.restrict Ω,
        ⟪(-(TauCeti.traceCLM ℝ E).compLpL 2 (μ.restrict Ω) G) x,
            TauCeti.testFunctionLp (mu := μ) 2 φ x⟫_ℝ =
          -((φ : E → ℝ) x • LinearMap.trace ℝ E (G x)) := by
      filter_upwards [Lp.coeFn_neg ((TauCeti.traceCLM ℝ E).compLpL 2 (μ.restrict Ω) G),
        (TauCeti.traceCLM ℝ E).coeFn_compLpL G,
        TauCeti.testFunctionLp_apply_ae (mu := μ) 2 φ] with x hneg hcomp hφ
      rw [hneg, Pi.neg_apply, hcomp, TauCeti.traceCLM_apply, hφ, RCLike.inner_apply, conj_trivial,
        smul_eq_mul]
      ring
    rw [integral_congr_ae hae, integral_neg,
      TauCeti.setIntegral_smul_eq_integral_smul (μ := μ) φ]
  rw [hlhs, hrhs]
  exact hG.integral_inner_gradient_eq_neg_integral_smul_trace φ

/-- Any `u ∈ H₀¹(Ω)` whose weak gradient `∇u` has an `L²(Ω)` weak Fréchet derivative `G` belongs
to `D(-∇²)`. -/
theorem mem_domain_heatLaplacianOn_of_hasWeakFDerivOn {u : HeatSpaceOn μ Ω}
    {G : Lp (E →L[ℝ] E) 2 (μ.restrict Ω)}
    (hG : TauCeti.HasWeakFDerivOn μ Ω (heatGradLOn μ Ω u) G) :
    u ∈ (heatLaplacianOn μ Ω).domain :=
  ⟨-(TauCeti.traceCLM ℝ E).compLpL 2 (μ.restrict Ω) G,
    fun φ ↦ spatialInner_grad_testFunction_eq μ Ω hG φ⟩

/-- For `u ∈ H₀¹(Ω)` with `L²(Ω)` weak second derivative `G = D(∇u)`, `(-∇²) u = -tr(G)`
almost everywhere on `Ω`. -/
theorem heatLaplacianOn_apply_of_hasWeakFDerivOn {u : HeatSpaceOn μ Ω}
    {G : Lp (E →L[ℝ] E) 2 (μ.restrict Ω)}
    (hG : TauCeti.HasWeakFDerivOn μ Ω (heatGradLOn μ Ω u) G) :
    heatLaplacianOn μ Ω ⟨u, mem_domain_heatLaplacianOn_of_hasWeakFDerivOn μ Ω hG⟩ =
      -(TauCeti.traceCLM ℝ E).compLpL 2 (μ.restrict Ω) G ∧
      (heatLaplacianOn μ Ω ⟨u, mem_domain_heatLaplacianOn_of_hasWeakFDerivOn μ Ω hG⟩ : E → ℝ)
        =ᵐ[μ.restrict Ω] fun x ↦ -LinearMap.trace ℝ E (G x) := by
  have heq : heatLaplacianOn μ Ω ⟨u, mem_domain_heatLaplacianOn_of_hasWeakFDerivOn μ Ω hG⟩ =
      -(TauCeti.traceCLM ℝ E).compLpL 2 (μ.restrict Ω) G :=
    heatLaplacianOn_apply_eq μ Ω _ fun φ ↦ spatialInner_grad_testFunction_eq μ Ω hG φ
  refine ⟨heq, ?_⟩
  rw [heq]
  filter_upwards [Lp.coeFn_neg ((TauCeti.traceCLM ℝ E).compLpL 2 (μ.restrict Ω) G),
    (TauCeti.traceCLM ℝ E).coeFn_compLpL G] with x hneg hcomp
  rw [hneg, Pi.neg_apply, hcomp, TauCeti.traceCLM_apply]

/-- Weak-to-strong recovery for the heat equation on `Ω` (Section 4.1 weak form display →
Eq. (31)). -/
theorem heat_strong_of_weak_on {T : ℝ} {u u_t : ℝ → HeatSpaceOn μ Ω}
    {f : HeatSpaceOn μ Ω → ℝ → Lp ℝ 2 (μ.restrict Ω)}
    (hw : HasWeakTimeEvoForm μ Ω (heatEmbedOn μ Ω) (heatGradLOn μ Ω) (heatGradLOn μ Ω) T u u_t f)
    (hdom : ∀ t ∈ Set.Ioc 0 T, u t ∈ (heatLaplacianOn μ Ω).domain) :
    HasStrongTimeEvoForm μ Ω (heatEmbedOn μ Ω) (heatLaplacianOn μ Ω) T u u_t f :=
  hasStrongTimeEvoForm_of_hasWeakTimeEvoForm μ Ω hw (hasFormalAdjoint_heatLaplacian_on μ Ω)
    (hasOperatorSplit_heat_on μ Ω) (denseRange_heatEmbedOn μ Ω) hdom

/-- Strong-to-weak implication for the heat equation on `Ω` (Eq. (31) → Section 4.1 weak form
display). -/
theorem heat_weak_of_strong_on {T : ℝ} {u u_t : ℝ → HeatSpaceOn μ Ω}
    {f : HeatSpaceOn μ Ω → ℝ → Lp ℝ 2 (μ.restrict Ω)}
    (hs : HasStrongTimeEvoForm μ Ω (heatEmbedOn μ Ω) (heatLaplacianOn μ Ω) T u u_t f) :
    HasWeakTimeEvoForm μ Ω (heatEmbedOn μ Ω) (heatGradLOn μ Ω) (heatGradLOn μ Ω) T u u_t f :=
  hasWeakTimeEvoForm_of_hasStrongTimeEvoForm μ Ω hs (hasFormalAdjoint_heatLaplacian_on μ Ω)
    (hasOperatorSplit_heat_on μ Ω)

/-- Exact QoI error representation for the heat equation on `Ω ⊂ ℝⁿ` (`L₁ = L₂ = ∇`). -/
theorem heat_error_rep_on {R τ T : ℝ} {f : ℝ → E → ℝ → ℝ} {w : HeatSpaceOn μ Ω}
    {u u_t U : ℝ → HeatSpaceOn μ Ω} (hτ : 0 ≤ τ)
    (ht_t : thresholdTime (wQoI μ Ω (heatEmbedOn μ Ω) w) u R τ T ∈
      crossingSet (wQoI μ Ω (heatEmbedOn μ Ω) w) u R τ T)
    (ht_c : thresholdTime (wQoI μ Ω (heatEmbedOn μ Ω) w) U R τ T ∈
      crossingSet (wQoI μ Ω (heatEmbedOn μ Ω) w) U R τ T)
    (hw : HasWeakTimeEvoForm μ Ω (heatEmbedOn μ Ω) (heatGradLOn μ Ω)
      (heatGradLOn μ Ω) T u u_t (reactionLp μ Ω (heatEmbedOn μ Ω) f))
    (hu_mem : MemLp (fun x ↦ f (heatEmbedOn μ Ω (u (thresholdTime
      (wQoI μ Ω (heatEmbedOn μ Ω) w) U R τ T)) x) x
      (thresholdTime (wQoI μ Ω (heatEmbedOn μ Ω) w) U R τ T)) 2 (μ.restrict Ω))
    (hU_mem : MemLp (fun x ↦ f (heatEmbedOn μ Ω (U (thresholdTime
      (wQoI μ Ω (heatEmbedOn μ Ω) w) U R τ T)) x) x
      (thresholdTime (wQoI μ Ω (heatEmbedOn μ Ω) w) U R τ T)) 2 (μ.restrict Ω))
    (hJ_mem : MemLp (fun x ↦ reactionJacobian f (heatEmbedOn μ Ω (U (thresholdTime
      (wQoI μ Ω (heatEmbedOn μ Ω) w) U R τ T)) x) x
      (thresholdTime (wQoI μ Ω (heatEmbedOn μ Ω) w) U R τ T)
      (heatEmbedOn μ Ω (u (thresholdTime (wQoI μ Ω (heatEmbedOn μ Ω) w) U R τ T) -
        U (thresholdTime (wQoI μ Ω (heatEmbedOn μ Ω) w) U R τ T)) x)) 2 (μ.restrict Ω))
    (hJadj_mem : MemLp (fun x ↦ (reactionJacobian f (heatEmbedOn μ Ω (U (thresholdTime
      (wQoI μ Ω (heatEmbedOn μ Ω) w) U R τ T)) x) x
      (thresholdTime (wQoI μ Ω (heatEmbedOn μ Ω) w) U R τ T)).adjoint
      (heatEmbedOn μ Ω w x)) 2 (μ.restrict Ω))
    (hdenom : errorRepDenom μ Ω (heatEmbedOn μ Ω) (heatGradLOn μ Ω)
      (heatGradLOn μ Ω) f w u U
      (thresholdTime (wQoI μ Ω (heatEmbedOn μ Ω) w) U R τ T) -
      spatialInner μ Ω (heatEmbedOn μ Ω w) (reactionTaylorRem μ Ω (heatEmbedOn μ Ω) f
        (u (thresholdTime (wQoI μ Ω (heatEmbedOn μ Ω) w) U R τ T))
        (U (thresholdTime (wQoI μ Ω (heatEmbedOn μ Ω) w) U R τ T))
        (thresholdTime (wQoI μ Ω (heatEmbedOn μ Ω) w) U R τ T)) ≠ 0) :
    qoiError (thresholdTime (wQoI μ Ω (heatEmbedOn μ Ω) w) u R τ T)
        (thresholdTime (wQoI μ Ω (heatEmbedOn μ Ω) w) U R τ T) =
      (spatialInner μ Ω (heatEmbedOn μ Ω w) (heatEmbedOn μ Ω (u (thresholdTime
          (wQoI μ Ω (heatEmbedOn μ Ω) w) U R τ T) -
          U (thresholdTime (wQoI μ Ω (heatEmbedOn μ Ω) w) U R τ T))) +
        spatialInner μ Ω (heatEmbedOn μ Ω w)
          (temporalTaylorRem (heatEmbedOn μ Ω) u u_t
            (thresholdTime (wQoI μ Ω (heatEmbedOn μ Ω) w) U R τ T)
            (thresholdTime (wQoI μ Ω (heatEmbedOn μ Ω) w) u R τ T))) /
      (errorRepDenom μ Ω (heatEmbedOn μ Ω) (heatGradLOn μ Ω) (heatGradLOn μ Ω) f w u U
          (thresholdTime (wQoI μ Ω (heatEmbedOn μ Ω) w) U R τ T) -
        spatialInner μ Ω (heatEmbedOn μ Ω w)
          (reactionTaylorRem μ Ω (heatEmbedOn μ Ω) f
            (u (thresholdTime (wQoI μ Ω (heatEmbedOn μ Ω) w) U R τ T))
            (U (thresholdTime (wQoI μ Ω (heatEmbedOn μ Ω) w) U R τ T))
            (thresholdTime (wQoI μ Ω (heatEmbedOn μ Ω) w) U R τ T))) :=
  qoiError_eq_err_rep μ Ω hτ ht_t ht_c hw hu_mem hU_mem hJ_mem hJadj_mem hdenom

/-- Computable QoI error estimate for the heat equation on `Ω ⊂ ℝⁿ` (Section 4.1 error estimate
display). -/
theorem heat_computable_estimate_on {R τ T : ℝ} {f : ℝ → E → ℝ → ℝ} {w : HeatSpaceOn μ Ω}
    {u u_t U : ℝ → HeatSpaceOn μ Ω} {ℰ₁ ℰ₂ ℰ₃ : ℝ} (hτ : 0 ≤ τ) :
    let t_t := thresholdTime (wQoI μ Ω (heatEmbedOn μ Ω) w) u R τ T
    let t_c := thresholdTime (wQoI μ Ω (heatEmbedOn μ Ω) w) U R τ T
    t_t ∈ crossingSet (wQoI μ Ω (heatEmbedOn μ Ω) w) u R τ T →
    t_c ∈ crossingSet (wQoI μ Ω (heatEmbedOn μ Ω) w) U R τ T →
    HasWeakTimeEvoForm μ Ω (heatEmbedOn μ Ω) (heatGradLOn μ Ω)
      (heatGradLOn μ Ω) T u u_t (reactionLp μ Ω (heatEmbedOn μ Ω) f) →
    MemLp (fun x ↦ f (heatEmbedOn μ Ω (u t_c) x) x t_c) 2 (μ.restrict Ω) →
    MemLp (fun x ↦ f (heatEmbedOn μ Ω (U t_c) x) x t_c) 2 (μ.restrict Ω) →
    MemLp (fun x ↦ reactionJacobian f (heatEmbedOn μ Ω (U t_c) x) x t_c
      (heatEmbedOn μ Ω (u t_c - U t_c) x)) 2 (μ.restrict Ω) →
    MemLp (fun x ↦ (reactionJacobian f (heatEmbedOn μ Ω (U t_c) x) x t_c).adjoint
      (heatEmbedOn μ Ω w x)) 2 (μ.restrict Ω) →
    errorRepDenom μ Ω (heatEmbedOn μ Ω) (heatGradLOn μ Ω)
      (heatGradLOn μ Ω) f w u U t_c -
      spatialInner μ Ω (heatEmbedOn μ Ω w)
        (reactionTaylorRem μ Ω (heatEmbedOn μ Ω) f (u t_c) (U t_c) t_c) ≠ 0 →
    ℰ₁ = spatialInner μ Ω (heatEmbedOn μ Ω w) (heatEmbedOn μ Ω (u t_c - U t_c)) →
    ℰ₂ = spatialInner μ Ω (heatGradLOn μ Ω w) (heatGradLOn μ Ω (u t_c - U t_c)) →
    ℰ₃ = spatialInner μ Ω
      (jacobianAdjointLp μ Ω (heatEmbedOn μ Ω) f (U t_c) (heatEmbedOn μ Ω w) t_c)
      (heatEmbedOn μ Ω (u t_c - U t_c)) →
    spatialInner μ Ω (heatEmbedOn μ Ω w) (temporalTaylorRem (heatEmbedOn μ Ω) u u_t t_c t_t) = 0 →
    spatialInner μ Ω (heatEmbedOn μ Ω w)
      (reactionTaylorRem μ Ω (heatEmbedOn μ Ω) f (u t_c) (U t_c) t_c) = 0 →
    computableQoIEstimate μ Ω (heatEmbedOn μ Ω) (heatGradLOn μ Ω) (heatGradLOn μ Ω) f
        w U t_c ℰ₁ ℰ₂ ℰ₃ = qoiError t_t t_c :=
  fun ht_t ht_c hw hu_mem hU_mem hJ_mem hJadj_mem hdenom h1 h2 h3 hR1 hR2 ↦
    computableQoIEstimate_eq_qoiError μ Ω hτ ht_t ht_c hw hu_mem hU_mem hJ_mem hJadj_mem hdenom
      h1 h2 h3 hR1 hR2

/-- First heat adjoint initial condition `ψ⁽¹⁾ = w` on `Ω`
(Section 4.1 adjoint initial-condition display). -/
theorem firstAdjointInit_heat_on (w : HeatSpaceOn μ Ω) :
    firstAdjointInit μ Ω (heatEmbedOn μ Ω) w = heatEmbedOn μ Ω w := by
  rw [firstAdjointInit_def]

/-- Second heat adjoint initial condition `ψ⁽²⁾ = -∇²w` on `Ω`
(Section 4.1 adjoint initial-condition display). -/
theorem secondAdjointInit_heat_on (w : HeatSpaceOn μ Ω) (hw : w ∈ (heatLaplacianOn μ Ω).domain) :
    secondAdjointInit μ Ω (heatLaplacianOn μ Ω) w hw = heatLaplacianOn μ Ω ⟨w, hw⟩ := by
  rw [secondAdjointInit_def]

/-- Third heat adjoint initial condition `ψ⁽³⁾ = ∇_u f^⊤(U, ·, t_c) w` on `Ω`
(Section 4.1 adjoint initial-condition display). -/
theorem thirdAdjointInit_heat_on (f : ℝ → E → ℝ → ℝ) (U_val w : HeatSpaceOn μ Ω) (t_c : ℝ) :
    thirdAdjointInit μ Ω (heatEmbedOn μ Ω) f U_val w t_c =
      jacobianAdjointLp μ Ω (heatEmbedOn μ Ω) f U_val (heatEmbedOn μ Ω w) t_c := by
  rw [thirdAdjointInit_def]

/-- Second heat adjoint representation `ℰ₂ = (∇w, ∇(u(t_c) - U(t_c)))` on `Ω ⊂ ℝⁿ`. -/
theorem adjointEstimate_second_heat_on {T t_c : ℝ} {f : ℝ → E → ℝ → ℝ}
    {w : HeatSpaceOn μ Ω} (hw_dom : w ∈ (heatLaplacianOn μ Ω).domain)
    {u u_t U φ₂ φ₂_t : ℝ → HeatSpaceOn μ Ω}
    {U_t_lp : ℝ → Lp ℝ 2 (μ.restrict Ω)} (htc : t_c ∈ Set.Ioc 0 T)
    (hu_cont : ContinuousOn (fun t ↦ heatEmbedOn μ Ω (u t)) (Set.Icc 0 t_c))
    (hu_weak : HasWeakTimeEvoForm μ Ω (heatEmbedOn μ Ω) (heatGradLOn μ Ω)
      (heatGradLOn μ Ω) T u u_t (reactionLp μ Ω (heatEmbedOn μ Ω) f))
    (hU_cont : ContinuousOn U (Set.Icc 0 t_c))
    (hU_deriv : ∀ t ∈ Set.Ioo 0 t_c,
      HasDerivWithinAt (fun s ↦ heatEmbedOn μ Ω (U s)) (U_t_lp t) (Set.Ioi t) t)
    (hφ_adj : HasWeakAdjointForm μ Ω (heatEmbedOn μ Ω) (heatGradLOn μ Ω)
      (heatGradLOn μ Ω) f t_c u U φ₂ φ₂_t
      (secondAdjointInit μ Ω (heatLaplacianOn μ Ω) w hw_dom))
    (hu_mem : ∀ t ∈ Set.Ioo 0 t_c, MemLp (fun x ↦ f (heatEmbedOn μ Ω (u t) x) x t) 2
      (μ.restrict Ω))
    (hU_mem : ∀ t ∈ Set.Ioo 0 t_c, MemLp (fun x ↦ f (heatEmbedOn μ Ω (U t) x) x t) 2
      (μ.restrict Ω))
    (hsec_mem : ∀ t ∈ Set.Ioo 0 t_c, MemLp (fun x ↦ (secantPointwiseOp f (heatEmbedOn μ Ω (u t) x)
      (heatEmbedOn μ Ω (U t) x) x t).adjoint (heatEmbedOn μ Ω (φ₂ t) x)) 2 (μ.restrict Ω))
    (hC1 : ∀ t ∈ Set.Ioo 0 t_c, ∀ᵐ x ∂μ.restrict Ω, ContDiff ℝ 1 (fun z ↦ f z x t))
    (hint : IntervalIntegrable (fun t ↦ spatialInner μ Ω (heatEmbedOn μ Ω (φ₂ t))
      (reactionLp μ Ω (heatEmbedOn μ Ω) f (U t) t - U_t_lp t)) volume 0 t_c) :
    adjointFunctionalRep μ Ω (heatEmbedOn μ Ω) (heatGradLOn μ Ω) (heatGradLOn μ Ω)
        f t_c u U φ₂ U_t_lp =
      spatialInner μ Ω (heatGradLOn μ Ω w) (heatGradLOn μ Ω (u t_c - U t_c)) :=
  adjointEstimate_second μ Ω hw_dom (hasFormalAdjoint_heatLaplacian_on μ Ω)
    (hasOperatorSplit_heat_on μ Ω) htc hu_cont hu_weak hU_cont hU_deriv hφ_adj hu_mem hU_mem
    hsec_mem hC1 hint

end GeneralHeatEquation

end Papers.arxiv_2111_09834

end
