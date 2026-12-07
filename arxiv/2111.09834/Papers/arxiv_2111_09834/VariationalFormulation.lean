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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Sets.Opens

/-!
# Variational Formulation for Semilinear Evolutionary PDEs

Formalization of Sections 1 and 2.1 of Chaudhry, Estep, Giannini, Stevens, and Tavener, *"Error
estimation for the time to a threshold value in evolutionary partial differential equations"*
(`PDE_NSQOI_BIT.tex`).

## Main declarations

* Spatial $L^2(\Omega)$ pairing: `spatialInner`, `spatialInner_def`, `spatialInner_eq_setIntegral`,
  `spatialInner_eq_setIntegral_mul`, `spatialInner_zero_left`, `spatialInner_zero_right`,
  `spatialInner_comm`, `spatialInner_add_left`, `spatialInner_sub_left`, `spatialInner_sub_right`,
  `spatialInner_smul_left`, `spatialInner_smul_right`, `spatialInner_self_eq_zero`.
* Formal adjoints and operator splitting (`eq:formal_adjoint`, `eq:operator_split`):
  `HasFormalAdjoint`, `hasFormalAdjoint_def`, `hasFormalAdjoint_iff`, `HasFormalAdjoint.inner_eq`,
  `operatorPMap`, `mem_domain_operatorPMap_iff`, `operatorPMap_apply`,
  `hasFormalAdjoint_iff_linearPMap`, `HasFormalAdjoint.le_adjoint`, `hasFormalAdjoint_adjoint`,
  `HasOperatorSplit`, `hasOperatorSplit_def`, `hasOperatorSplit_iff`,
  `HasOperatorSplit.inner_eq`.
* Weak and strong evolutionary PDEs (`eq:semilinear_evo_PDE`, `eq:time_evo_weak`):
  `HasWeakTimeEvoForm`, `hasWeakTimeEvoForm_def`, `hasWeakTimeEvoForm_iff`,
  `HasWeakTimeEvoForm.memLp`, `HasWeakTimeEvoForm.hasDerivWithinAt`,
  `HasWeakTimeEvoForm.inner_eq`, `HasStrongTimeEvoForm`, `hasStrongTimeEvoForm_def`,
  `hasStrongTimeEvoForm_iff`, `HasStrongTimeEvoForm.memLp`,
  `HasStrongTimeEvoForm.hasDerivWithinAt`, `HasStrongTimeEvoForm.eq_strong`,
  `eq_of_hasWeakTimeEvoForm_of_denseRange`, `ae_eq_of_hasWeakTimeEvoForm_of_denseRange`,
  `hasStrongTimeEvoForm_of_hasWeakTimeEvoForm`, `hasWeakTimeEvoForm_of_hasStrongTimeEvoForm`.

## Source correspondence

`PDE_NSQOI_BIT.tex`: `\S 1`,
`\S 2.1`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2111_09834

open MeasureTheory Set Filter TopologicalSpace
open scoped InnerProductSpace LinearPMap

/-! ### 1. Spatial $L^2(\Omega)$ Pairing, Formal Adjoints, and Operator Splitting -/

section SpatialInner

variable {E : Type*} [MeasurableSpace E] [TopologicalSpace E] (μ : Measure E) (Ω : Opens E)
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Spatial $L^2(\Omega)$ inner product `(a, b) = ∫_Ω ⟪a x, b x⟫ ∂μ` on `Lp F 2 (μ.restrict Ω)`. -/
def spatialInner (a b : Lp F 2 (μ.restrict Ω)) : ℝ := ⟪a, b⟫_ℝ

theorem spatialInner_def (a b : Lp F 2 (μ.restrict Ω)) :
    spatialInner μ Ω a b = ⟪a, b⟫_ℝ := by rfl

/-- Set-integral representation of `spatialInner` over `Ω`. -/
theorem spatialInner_eq_setIntegral (a b : Lp F 2 (μ.restrict Ω)) :
    spatialInner μ Ω a b = ∫ x in (Ω : Set E), ⟪a x, b x⟫_ℝ ∂μ := L2.inner_def a b

/-- Scalar set-integral formula `∫_Ω a x * b x ∂μ` for real-valued `L²` functions. -/
theorem spatialInner_eq_setIntegral_mul (a b : Lp ℝ 2 (μ.restrict Ω)) :
    spatialInner μ Ω a b = ∫ x in (Ω : Set E), a x * b x ∂μ :=
  (spatialInner_eq_setIntegral μ Ω a b).trans (integral_congr_ae (.of_forall fun _ ↦ mul_comm _ _))

@[simp, grind =]
theorem spatialInner_zero_left (b : Lp F 2 (μ.restrict Ω)) :
    spatialInner μ Ω 0 b = 0 := inner_zero_left _

@[simp, grind =]
theorem spatialInner_zero_right (a : Lp F 2 (μ.restrict Ω)) :
    spatialInner μ Ω a 0 = 0 := inner_zero_right _

/-- Symmetry of `spatialInner`. -/
theorem spatialInner_comm (a b : Lp F 2 (μ.restrict Ω)) :
    spatialInner μ Ω a b = spatialInner μ Ω b a := real_inner_comm _ _

/-- Left additivity of `spatialInner`. -/
theorem spatialInner_add_left (a₁ a₂ b : Lp F 2 (μ.restrict Ω)) :
    spatialInner μ Ω (a₁ + a₂) b = spatialInner μ Ω a₁ b + spatialInner μ Ω a₂ b :=
  inner_add_left _ _ _

/-- Left subtractivity of `spatialInner`. -/
theorem spatialInner_sub_left (a₁ a₂ b : Lp F 2 (μ.restrict Ω)) :
    spatialInner μ Ω (a₁ - a₂) b = spatialInner μ Ω a₁ b - spatialInner μ Ω a₂ b :=
  inner_sub_left _ _ _

/-- Right subtractivity of `spatialInner`. -/
theorem spatialInner_sub_right (a b₁ b₂ : Lp F 2 (μ.restrict Ω)) :
    spatialInner μ Ω a (b₁ - b₂) = spatialInner μ Ω a b₁ - spatialInner μ Ω a b₂ :=
  inner_sub_right _ _ _

/-- Left scalar linearity of `spatialInner`. -/
theorem spatialInner_smul_left (c : ℝ) (a b : Lp F 2 (μ.restrict Ω)) :
    spatialInner μ Ω (c • a) b = c * spatialInner μ Ω a b := real_inner_smul_left _ _ _

/-- Right scalar linearity of `spatialInner`. -/
theorem spatialInner_smul_right (c : ℝ) (a b : Lp F 2 (μ.restrict Ω)) :
    spatialInner μ Ω a (c • b) = c * spatialInner μ Ω a b := real_inner_smul_right _ _ _

/-- Definiteness of `spatialInner`: `(a, a) = 0 ↔ a = 0`. -/
theorem spatialInner_self_eq_zero {a : Lp F 2 (μ.restrict Ω)} :
    spatialInner μ Ω a a = 0 ↔ a = 0 := inner_self_eq_zero

end SpatialInner

section FormalAdjoint

variable {E : Type*} [MeasurableSpace E] [TopologicalSpace E] (μ : Measure E) (Ω : Opens E)
  {F G : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup G]
  [InnerProductSpace ℝ G] {W : Type*} [SeminormedAddCommGroup W] [NormedSpace ℝ W]

/-- Formal adjoint pairing `(u, B v) = (B_adj u, ι v)` on `L²(Ω)`. -/
def HasFormalAdjoint (ι : W →L[ℝ] Lp F 2 (μ.restrict Ω)) (B : W →L[ℝ] Lp G 2 (μ.restrict Ω))
    (B_adj : Lp G 2 (μ.restrict Ω) →ₗ.[ℝ] Lp F 2 (μ.restrict Ω)) : Prop :=
  ∀ (u : B_adj.domain) (v : W),
    spatialInner μ Ω (u : Lp G 2 (μ.restrict Ω)) (B v) = spatialInner μ Ω (B_adj u) (ι v)

theorem hasFormalAdjoint_def (ι : W →L[ℝ] Lp F 2 (μ.restrict Ω))
    (B : W →L[ℝ] Lp G 2 (μ.restrict Ω))
    (B_adj : Lp G 2 (μ.restrict Ω) →ₗ.[ℝ] Lp F 2 (μ.restrict Ω)) :
    HasFormalAdjoint μ Ω ι B B_adj =
      (∀ (u : B_adj.domain) (v : W),
        spatialInner μ Ω (u : Lp G 2 (μ.restrict Ω)) (B v) = spatialInner μ Ω (B_adj u) (ι v)) := by
  rfl

@[simp, grind =]
theorem hasFormalAdjoint_iff (ι : W →L[ℝ] Lp F 2 (μ.restrict Ω))
    (B : W →L[ℝ] Lp G 2 (μ.restrict Ω))
    (B_adj : Lp G 2 (μ.restrict Ω) →ₗ.[ℝ] Lp F 2 (μ.restrict Ω)) :
    HasFormalAdjoint μ Ω ι B B_adj ↔
      ∀ (u : B_adj.domain) (v : W),
        spatialInner μ Ω (u : Lp G 2 (μ.restrict Ω)) (B v) = spatialInner μ Ω (B_adj u) (ι v) := by
  rfl

/-- Extracts the formal adjoint pairing identity `(u, B v) = (B_adj u, ι v)`. -/
theorem HasFormalAdjoint.inner_eq {μ : Measure E} {Ω : Opens E}
    {ι : W →L[ℝ] Lp F 2 (μ.restrict Ω)} {B : W →L[ℝ] Lp G 2 (μ.restrict Ω)}
    {B_adj : Lp G 2 (μ.restrict Ω) →ₗ.[ℝ] Lp F 2 (μ.restrict Ω)}
    (h : HasFormalAdjoint μ Ω ι B B_adj) (u : B_adj.domain) (v : W) :
    spatialInner μ Ω (u : Lp G 2 (μ.restrict Ω)) (B v) = spatialInner μ Ω (B_adj u) (ι v) :=
  h u v

/-- Partially defined operator `Lp F 2 (μ.restrict Ω) →ₗ.[ℝ] Lp G 2 (μ.restrict Ω)` from `B`. -/
def operatorPMap (ι : W →L[ℝ] Lp F 2 (μ.restrict Ω)) (B : W →L[ℝ] Lp G 2 (μ.restrict Ω)) :
    Lp F 2 (μ.restrict Ω) →ₗ.[ℝ] Lp G 2 (μ.restrict Ω) :=
  (LinearMap.range ((ι.prod B : W →L[ℝ] _).toLinearMap)).toLinearPMap

private theorem graph_operatorPMap (ι : W →L[ℝ] Lp F 2 (μ.restrict Ω))
    (B : W →L[ℝ] Lp G 2 (μ.restrict Ω)) (hι : Function.Injective ι) :
    (operatorPMap μ Ω ι B).graph = LinearMap.range ((ι.prod B : W →L[ℝ] _).toLinearMap) :=
  Submodule.toLinearPMap_graph_eq _ fun _ ⟨w, hw⟩ hx0 ↦
    have : w = 0 := hι (by simpa [← hw] using hx0)
    by simp [← hw, this]

@[simp, grind =]
theorem mem_domain_operatorPMap_iff {ι : W →L[ℝ] Lp F 2 (μ.restrict Ω)}
    {B : W →L[ℝ] Lp G 2 (μ.restrict Ω)} (hι : Function.Injective ι) {y : Lp F 2 (μ.restrict Ω)} :
    y ∈ (operatorPMap μ Ω ι B).domain ↔ ∃ v : W, ι v = y := by
  rw [LinearPMap.mem_domain_iff]
  refine ⟨fun ⟨_, hz⟩ ↦ ?_, fun ⟨v, hv⟩ ↦ ⟨B v, ?_⟩⟩
  · rw [show (_, _) ∈ (operatorPMap μ Ω ι B).graph ↔ _ from Iff.rfl, graph_operatorPMap μ Ω ι B hι]
      at hz
    exact hz.elim fun v hv ↦ ⟨v, congrArg Prod.fst hv⟩
  · change (y, B v) ∈ (operatorPMap μ Ω ι B).graph
    rw [graph_operatorPMap μ Ω ι B hι]
    exact ⟨v, Prod.ext hv rfl⟩

@[simp, grind =]
theorem operatorPMap_apply {ι : W →L[ℝ] Lp F 2 (μ.restrict Ω)}
    {B : W →L[ℝ] Lp G 2 (μ.restrict Ω)} (hι : Function.Injective ι) (v : W) :
    operatorPMap μ Ω ι B ⟨ι v, (mem_domain_operatorPMap_iff μ Ω hι).mpr ⟨v, rfl⟩⟩ = B v := by
  have hg := LinearPMap.mem_graph (operatorPMap μ Ω ι B)
    ⟨ι v, (mem_domain_operatorPMap_iff μ Ω hι).mpr ⟨v, rfl⟩⟩
  rw [graph_operatorPMap μ Ω ι B hι] at hg
  obtain ⟨w, hw⟩ := hg
  have : w = v := hι (congrArg Prod.fst hw)
  subst this
  exact (congrArg Prod.snd hw).symm

/-- Equivalence between `HasFormalAdjoint` and Mathlib's `LinearPMap.IsFormalAdjoint`. -/
theorem hasFormalAdjoint_iff_linearPMap {ι : W →L[ℝ] Lp F 2 (μ.restrict Ω)}
    {B : W →L[ℝ] Lp G 2 (μ.restrict Ω)} (hι : Function.Injective ι)
    (B_adj : Lp G 2 (μ.restrict Ω) →ₗ.[ℝ] Lp F 2 (μ.restrict Ω)) :
    HasFormalAdjoint μ Ω ι B B_adj ↔ B_adj.IsFormalAdjoint (operatorPMap μ Ω ι B) :=
  ⟨fun h u y ↦ by
    obtain ⟨v, hv⟩ := (mem_domain_operatorPMap_iff μ Ω hι).mp y.2
    rw [show y = ⟨ι v, (mem_domain_operatorPMap_iff μ Ω hι).mpr ⟨v, rfl⟩⟩ from
      Subtype.ext hv.symm, operatorPMap_apply μ Ω hι, ← spatialInner_def μ Ω,
      ← spatialInner_def μ Ω]
    exact (h u v).symm,
   fun h u v ↦ by
    have h0 := h u ⟨ι v, (mem_domain_operatorPMap_iff μ Ω hι).mpr ⟨v, rfl⟩⟩
    rw [operatorPMap_apply μ Ω hι, ← spatialInner_def μ Ω, ← spatialInner_def μ Ω] at h0
    exact h0.symm⟩

private theorem dense_domain_operatorPMap {ι : W →L[ℝ] Lp F 2 (μ.restrict Ω)}
    {B : W →L[ℝ] Lp G 2 (μ.restrict Ω)} (hι : Function.Injective ι) (hdense : DenseRange ι) :
    Dense ((operatorPMap μ Ω ι B).domain : Set (Lp F 2 (μ.restrict Ω))) := by
  refine hdense.mono fun y hy ↦ ?_
  obtain ⟨v, hv⟩ := hy
  exact hv ▸ (mem_domain_operatorPMap_iff μ Ω hι).mpr ⟨v, rfl⟩

section AdjointComplete

variable [CompleteSpace F]

/-- Any formal adjoint of `(ι, B)` with dense range `ι` is bounded above by `(operatorPMap)†`. -/
theorem HasFormalAdjoint.le_adjoint {ι : W →L[ℝ] Lp F 2 (μ.restrict Ω)}
    {B : W →L[ℝ] Lp G 2 (μ.restrict Ω)} (hι : Function.Injective ι) (hdense : DenseRange ι)
    {B_adj : Lp G 2 (μ.restrict Ω) →ₗ.[ℝ] Lp F 2 (μ.restrict Ω)}
    (h : HasFormalAdjoint μ Ω ι B B_adj) : B_adj ≤ (operatorPMap μ Ω ι B)† :=
  ((hasFormalAdjoint_iff_linearPMap μ Ω hι B_adj).mp h).symm.le_adjoint
    (dense_domain_operatorPMap μ Ω hι hdense)

/-- The Hilbert-space adjoint `(operatorPMap μ Ω ι B)†` satisfies `HasFormalAdjoint`. -/
theorem hasFormalAdjoint_adjoint {ι : W →L[ℝ] Lp F 2 (μ.restrict Ω)}
    {B : W →L[ℝ] Lp G 2 (μ.restrict Ω)} (hι : Function.Injective ι) (hdense : DenseRange ι) :
    HasFormalAdjoint μ Ω ι B ((operatorPMap μ Ω ι B)†) :=
  (hasFormalAdjoint_iff_linearPMap μ Ω hι _).mpr
    ((operatorPMap μ Ω ι B).adjoint_isFormalAdjoint (dense_domain_operatorPMap μ Ω hι hdense))

end AdjointComplete

/-- Operator splitting `L₂* L₁ u = L u` on `L.domain ⊆ W`. -/
def HasOperatorSplit (L₁ : W →L[ℝ] Lp G 2 (μ.restrict Ω))
    (L₂_adj : Lp G 2 (μ.restrict Ω) →ₗ.[ℝ] Lp F 2 (μ.restrict Ω))
    (L : W →ₗ.[ℝ] Lp F 2 (μ.restrict Ω)) : Prop :=
  ∀ u : L.domain, ∃ h : L₁ (u : W) ∈ L₂_adj.domain, L₂_adj ⟨L₁ (u : W), h⟩ = L u

theorem hasOperatorSplit_def (L₁ : W →L[ℝ] Lp G 2 (μ.restrict Ω))
    (L₂_adj : Lp G 2 (μ.restrict Ω) →ₗ.[ℝ] Lp F 2 (μ.restrict Ω))
    (L : W →ₗ.[ℝ] Lp F 2 (μ.restrict Ω)) :
    HasOperatorSplit μ Ω L₁ L₂_adj L =
      (∀ u : L.domain, ∃ h : L₁ (u : W) ∈ L₂_adj.domain, L₂_adj ⟨L₁ (u : W), h⟩ = L u) := by
  rfl

@[simp, grind =]
theorem hasOperatorSplit_iff (L₁ : W →L[ℝ] Lp G 2 (μ.restrict Ω))
    (L₂_adj : Lp G 2 (μ.restrict Ω) →ₗ.[ℝ] Lp F 2 (μ.restrict Ω))
    (L : W →ₗ.[ℝ] Lp F 2 (μ.restrict Ω)) :
    HasOperatorSplit μ Ω L₁ L₂_adj L ↔
      ∀ u : L.domain, ∃ h : L₁ (u : W) ∈ L₂_adj.domain, L₂_adj ⟨L₁ (u : W), h⟩ = L u := by
  rfl

/-- Transfers `(L₁ u, L₂ v)` to `(L u, ι v)` under operator splitting and formal adjointness. -/
theorem HasOperatorSplit.inner_eq {μ : Measure E} {Ω : Opens E}
    {ι : W →L[ℝ] Lp F 2 (μ.restrict Ω)} {L₁ L₂ : W →L[ℝ] Lp G 2 (μ.restrict Ω)}
    {L₂_adj : Lp G 2 (μ.restrict Ω) →ₗ.[ℝ] Lp F 2 (μ.restrict Ω)}
    {L : W →ₗ.[ℝ] Lp F 2 (μ.restrict Ω)} (hsplit : HasOperatorSplit μ Ω L₁ L₂_adj L)
    (hadj : HasFormalAdjoint μ Ω ι L₂ L₂_adj) (u : L.domain) (v : W) :
    spatialInner μ Ω (L₁ (u : W)) (L₂ v) = spatialInner μ Ω (L u) (ι v) :=
  let ⟨hmem, heq⟩ := hsplit u
  heq ▸ hadj.inner_eq ⟨L₁ (u : W), hmem⟩ v

end FormalAdjoint

/-! ### 2. Weak vs. Strong Semilinear Evolutionary PDEs -/

section WeakStrongEvo

variable {E : Type*} [MeasurableSpace E] [TopologicalSpace E] (μ : Measure E) (Ω : Opens E)
  {F G : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup G]
  [InnerProductSpace ℝ G] {W : Type*} [SeminormedAddCommGroup W] [NormedSpace ℝ W]

/-- Weak variational form `(ι (u_t t), ι v) + (L₁ (u t), L₂ v) = (f (u t) t, ι v)` on `(0, T]`. -/
def HasWeakTimeEvoForm (ι : W →L[ℝ] Lp F 2 (μ.restrict Ω))
    (L₁ L₂ : W →L[ℝ] Lp G 2 (μ.restrict Ω)) (T : ℝ) (u u_t : ℝ → W)
    (f : W → ℝ → Lp F 2 (μ.restrict Ω)) : Prop :=
  MemLp u 2 (volume.restrict (Set.Ioo 0 T)) ∧
    (∀ t ∈ Set.Ioc 0 T, HasDerivWithinAt u (u_t t) (Set.Ioc 0 T) t) ∧
    ∀ t ∈ Set.Ioc 0 T, ∀ v : W,
      spatialInner μ Ω (ι (u_t t)) (ι v) + spatialInner μ Ω (L₁ (u t)) (L₂ v) =
        spatialInner μ Ω (f (u t) t) (ι v)

theorem hasWeakTimeEvoForm_def (ι : W →L[ℝ] Lp F 2 (μ.restrict Ω))
    (L₁ L₂ : W →L[ℝ] Lp G 2 (μ.restrict Ω)) (T : ℝ) (u u_t : ℝ → W)
    (f : W → ℝ → Lp F 2 (μ.restrict Ω)) :
    HasWeakTimeEvoForm μ Ω ι L₁ L₂ T u u_t f =
      (MemLp u 2 (volume.restrict (Set.Ioo 0 T)) ∧
        (∀ t ∈ Set.Ioc 0 T, HasDerivWithinAt u (u_t t) (Set.Ioc 0 T) t) ∧
        ∀ t ∈ Set.Ioc 0 T, ∀ v : W,
          spatialInner μ Ω (ι (u_t t)) (ι v) + spatialInner μ Ω (L₁ (u t)) (L₂ v) =
            spatialInner μ Ω (f (u t) t) (ι v)) := by
  rfl

@[simp, grind =]
theorem hasWeakTimeEvoForm_iff (ι : W →L[ℝ] Lp F 2 (μ.restrict Ω))
    (L₁ L₂ : W →L[ℝ] Lp G 2 (μ.restrict Ω)) (T : ℝ) (u u_t : ℝ → W)
    (f : W → ℝ → Lp F 2 (μ.restrict Ω)) :
    HasWeakTimeEvoForm μ Ω ι L₁ L₂ T u u_t f ↔
      MemLp u 2 (volume.restrict (Set.Ioo 0 T)) ∧
        (∀ t ∈ Set.Ioc 0 T, HasDerivWithinAt u (u_t t) (Set.Ioc 0 T) t) ∧
        ∀ t ∈ Set.Ioc 0 T, ∀ v : W,
          spatialInner μ Ω (ι (u_t t)) (ι v) + spatialInner μ Ω (L₁ (u t)) (L₂ v) =
            spatialInner μ Ω (f (u t) t) (ι v) := by
  rfl

theorem HasWeakTimeEvoForm.memLp {μ : Measure E} {Ω : Opens E}
    {ι : W →L[ℝ] Lp F 2 (μ.restrict Ω)} {L₁ L₂ : W →L[ℝ] Lp G 2 (μ.restrict Ω)}
    {T : ℝ} {u u_t : ℝ → W} {f : W → ℝ → Lp F 2 (μ.restrict Ω)}
    (hw : HasWeakTimeEvoForm μ Ω ι L₁ L₂ T u u_t f) :
    MemLp u 2 (volume.restrict (Set.Ioo 0 T)) :=
  hw.1

theorem HasWeakTimeEvoForm.hasDerivWithinAt {μ : Measure E} {Ω : Opens E}
    {ι : W →L[ℝ] Lp F 2 (μ.restrict Ω)} {L₁ L₂ : W →L[ℝ] Lp G 2 (μ.restrict Ω)}
    {T : ℝ} {u u_t : ℝ → W} {f : W → ℝ → Lp F 2 (μ.restrict Ω)}
    (hw : HasWeakTimeEvoForm μ Ω ι L₁ L₂ T u u_t f) {t : ℝ} (ht : t ∈ Set.Ioc 0 T) :
    HasDerivWithinAt u (u_t t) (Set.Ioc 0 T) t :=
  hw.2.1 t ht

theorem HasWeakTimeEvoForm.inner_eq {μ : Measure E} {Ω : Opens E}
    {ι : W →L[ℝ] Lp F 2 (μ.restrict Ω)} {L₁ L₂ : W →L[ℝ] Lp G 2 (μ.restrict Ω)}
    {T : ℝ} {u u_t : ℝ → W} {f : W → ℝ → Lp F 2 (μ.restrict Ω)}
    (hw : HasWeakTimeEvoForm μ Ω ι L₁ L₂ T u u_t f) {t : ℝ} (ht : t ∈ Set.Ioc 0 T) (v : W) :
    spatialInner μ Ω (ι (u_t t)) (ι v) + spatialInner μ Ω (L₁ (u t)) (L₂ v) =
      spatialInner μ Ω (f (u t) t) (ι v) :=
  hw.2.2 t ht v

/-- Strong evolutionary PDE `ι (u_t t) + L (u t) = f (u t) t` in `L²(Ω; F)` on `(0, T]`. -/
def HasStrongTimeEvoForm (ι : W →L[ℝ] Lp F 2 (μ.restrict Ω))
    (L : W →ₗ.[ℝ] Lp F 2 (μ.restrict Ω)) (T : ℝ) (u u_t : ℝ → W)
    (f : W → ℝ → Lp F 2 (μ.restrict Ω)) : Prop :=
  MemLp u 2 (volume.restrict (Set.Ioo 0 T)) ∧
    (∀ t ∈ Set.Ioc 0 T, HasDerivWithinAt u (u_t t) (Set.Ioc 0 T) t) ∧
    ∀ t ∈ Set.Ioc 0 T, ∃ hu : u t ∈ L.domain, ι (u_t t) + L ⟨u t, hu⟩ = f (u t) t

theorem hasStrongTimeEvoForm_def (ι : W →L[ℝ] Lp F 2 (μ.restrict Ω))
    (L : W →ₗ.[ℝ] Lp F 2 (μ.restrict Ω)) (T : ℝ) (u u_t : ℝ → W)
    (f : W → ℝ → Lp F 2 (μ.restrict Ω)) :
    HasStrongTimeEvoForm μ Ω ι L T u u_t f =
      (MemLp u 2 (volume.restrict (Set.Ioo 0 T)) ∧
        (∀ t ∈ Set.Ioc 0 T, HasDerivWithinAt u (u_t t) (Set.Ioc 0 T) t) ∧
        ∀ t ∈ Set.Ioc 0 T, ∃ hu : u t ∈ L.domain, ι (u_t t) + L ⟨u t, hu⟩ = f (u t) t) := by
  rfl

@[simp, grind =]
theorem hasStrongTimeEvoForm_iff (ι : W →L[ℝ] Lp F 2 (μ.restrict Ω))
    (L : W →ₗ.[ℝ] Lp F 2 (μ.restrict Ω)) (T : ℝ) (u u_t : ℝ → W)
    (f : W → ℝ → Lp F 2 (μ.restrict Ω)) :
    HasStrongTimeEvoForm μ Ω ι L T u u_t f ↔
      MemLp u 2 (volume.restrict (Set.Ioo 0 T)) ∧
        (∀ t ∈ Set.Ioc 0 T, HasDerivWithinAt u (u_t t) (Set.Ioc 0 T) t) ∧
        ∀ t ∈ Set.Ioc 0 T, ∃ hu : u t ∈ L.domain, ι (u_t t) + L ⟨u t, hu⟩ = f (u t) t := by
  rfl

theorem HasStrongTimeEvoForm.memLp {μ : Measure E} {Ω : Opens E}
    {ι : W →L[ℝ] Lp F 2 (μ.restrict Ω)} {L : W →ₗ.[ℝ] Lp F 2 (μ.restrict Ω)}
    {T : ℝ} {u u_t : ℝ → W} {f : W → ℝ → Lp F 2 (μ.restrict Ω)}
    (hs : HasStrongTimeEvoForm μ Ω ι L T u u_t f) :
    MemLp u 2 (volume.restrict (Set.Ioo 0 T)) :=
  hs.1

theorem HasStrongTimeEvoForm.hasDerivWithinAt {μ : Measure E} {Ω : Opens E}
    {ι : W →L[ℝ] Lp F 2 (μ.restrict Ω)} {L : W →ₗ.[ℝ] Lp F 2 (μ.restrict Ω)}
    {T : ℝ} {u u_t : ℝ → W} {f : W → ℝ → Lp F 2 (μ.restrict Ω)}
    (hs : HasStrongTimeEvoForm μ Ω ι L T u u_t f) {t : ℝ} (ht : t ∈ Set.Ioc 0 T) :
    HasDerivWithinAt u (u_t t) (Set.Ioc 0 T) t :=
  hs.2.1 t ht

theorem HasStrongTimeEvoForm.eq_strong {μ : Measure E} {Ω : Opens E}
    {ι : W →L[ℝ] Lp F 2 (μ.restrict Ω)} {L : W →ₗ.[ℝ] Lp F 2 (μ.restrict Ω)}
    {T : ℝ} {u u_t : ℝ → W} {f : W → ℝ → Lp F 2 (μ.restrict Ω)}
    (hs : HasStrongTimeEvoForm μ Ω ι L T u u_t f) {t : ℝ} (ht : t ∈ Set.Ioc 0 T) :
    ∃ hu : u t ∈ L.domain, ι (u_t t) + L ⟨u t, hu⟩ = f (u t) t :=
  hs.2.2 t ht

private theorem eq_zero_of_forall_spatialInner_eq_zero {ι : W →L[ℝ] Lp F 2 (μ.restrict Ω)}
    (hdense : DenseRange ι) {a : Lp F 2 (μ.restrict Ω)}
    (ha : ∀ v : W, spatialInner μ Ω a (ι v) = 0) : a = 0 :=
  inner_self_eq_zero.mp (congrFun (hdense.equalizer (continuous_const.inner continuous_id)
    continuous_const (funext fun v ↦ by simpa [spatialInner_def] using ha v)) a)

section WeakStrongEquiv

variable {ι : W →L[ℝ] Lp F 2 (μ.restrict Ω)} {L₁ L₂ : W →L[ℝ] Lp G 2 (μ.restrict Ω)}
  {L₂_adj : Lp G 2 (μ.restrict Ω) →ₗ.[ℝ] Lp F 2 (μ.restrict Ω)}
  {L : W →ₗ.[ℝ] Lp F 2 (μ.restrict Ω)} {T : ℝ} {u u_t : ℝ → W}
  {f : W → ℝ → Lp F 2 (μ.restrict Ω)}

/-- **Weak-to-strong recovery (pointwise in time)** in `L²(Ω; F)`. -/
theorem eq_of_hasWeakTimeEvoForm_of_denseRange (hw : HasWeakTimeEvoForm μ Ω ι L₁ L₂ T u u_t f)
    (hadj : HasFormalAdjoint μ Ω ι L₂ L₂_adj) (hsplit : HasOperatorSplit μ Ω L₁ L₂_adj L)
    (hdense : DenseRange ι) {t : ℝ} (ht : t ∈ Set.Ioc 0 T) (huL : u t ∈ L.domain) :
    ι (u_t t) + L ⟨u t, huL⟩ = f (u t) t := by
  rw [← sub_eq_zero]
  refine eq_zero_of_forall_spatialInner_eq_zero μ Ω hdense fun v ↦ ?_
  rw [spatialInner_sub_left, spatialInner_add_left, ← hsplit.inner_eq hadj ⟨u t, huL⟩ v,
    hw.2.2 t ht v, sub_self]

/-- **Weak-to-strong recovery (almost everywhere on `Ω`)**. -/
theorem ae_eq_of_hasWeakTimeEvoForm_of_denseRange (hw : HasWeakTimeEvoForm μ Ω ι L₁ L₂ T u u_t f)
    (hadj : HasFormalAdjoint μ Ω ι L₂ L₂_adj) (hsplit : HasOperatorSplit μ Ω L₁ L₂_adj L)
    (hdense : DenseRange ι) {t : ℝ} (ht : t ∈ Set.Ioc 0 T) (huL : u t ∈ L.domain) :
    ∀ᵐ x ∂μ.restrict (Ω : Set E), ι (u_t t) x + L ⟨u t, huL⟩ x = f (u t) t x := by
  have heq := eq_of_hasWeakTimeEvoForm_of_denseRange μ Ω hw hadj hsplit hdense ht huL
  filter_upwards [Lp.coeFn_add (ι (u_t t)) (L ⟨u t, huL⟩)] with x hx
  rw [← Pi.add_apply, ← hx, heq]

/-- **Weak-to-strong recovery on `(0, T]`**. -/
theorem hasStrongTimeEvoForm_of_hasWeakTimeEvoForm (hw : HasWeakTimeEvoForm μ Ω ι L₁ L₂ T u u_t f)
    (hadj : HasFormalAdjoint μ Ω ι L₂ L₂_adj) (hsplit : HasOperatorSplit μ Ω L₁ L₂_adj L)
    (hdense : DenseRange ι) (hdom : ∀ t ∈ Set.Ioc 0 T, u t ∈ L.domain) :
    HasStrongTimeEvoForm μ Ω ι L T u u_t f :=
  ⟨hw.1, hw.2.1, fun t ht ↦
    ⟨hdom t ht, eq_of_hasWeakTimeEvoForm_of_denseRange μ Ω hw hadj hsplit hdense ht (hdom t ht)⟩⟩

/-- **Strong-to-weak implication** (no `DenseRange ι` needed). -/
theorem hasWeakTimeEvoForm_of_hasStrongTimeEvoForm (hs : HasStrongTimeEvoForm μ Ω ι L T u u_t f)
    (hadj : HasFormalAdjoint μ Ω ι L₂ L₂_adj) (hsplit : HasOperatorSplit μ Ω L₁ L₂_adj L) :
    HasWeakTimeEvoForm μ Ω ι L₁ L₂ T u u_t f :=
  ⟨hs.1, hs.2.1, fun t ht v ↦ by
    obtain ⟨huL, heq⟩ := hs.2.2 t ht
    rw [hsplit.inner_eq hadj ⟨u t, huL⟩ v, ← spatialInner_add_left, heq]⟩

end WeakStrongEquiv

end WeakStrongEvo

end Papers.arxiv_2111_09834

end
