module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ewa M. Bednarczuk, Krzysztof W. Leśniewski,
   Krzysztof E. Rutkowski, "Abadie condition for infinite programming problems under Relaxed
   Constant Rank Constraint Qualification Plus", arXiv:2112.07460v5,
   https://arxiv.org/abs/2112.07460. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_07460.FunctionalDependence
public import Papers.arxiv_2112_07460.MultiplierCone

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Lagrange Multipliers under `RCRCQ+`, Equality Constraints, and `ℓ^2` KKT Witness (§8)

This module completes Section 8 (`\label{section:lagrange_multipliers}`) of
Bednarczuk–Leśniewski–Rutkowski (`arXiv:2112.07460v5`) under standard Lean axioms and establishes
joint infinite-dimensional nonlinear non-vacuity on `ℓ^2(ℕ, ℝ)`:

1. **Lagrange Multipliers under `RCRCQ+` and `(H1)` (§8, L2717–2731)**:
   `exists_lagrangeMultiplier_of_holdsRCRCQPlus`, `isKKTPoint_of_holdsRCRCQPlus`,
   `exists_lagrangeMultiplier_of_holdsRCRCQPlus_of_union_eq_univ`, and the self-contained
   Besselian corollary `exists_lagrangeMultiplier_of_holdsRCRCQPlus_fullBasis` discharging
   weak\*-closedness of `multiplierCone` automatically via
   `weakStarClosure_multiplierCone_eq_of_isBesselian`.
2. **Lagrange Multipliers for Equality-Constrained Problems (`I₁ = ∅`,
   `\label{proposition:lagrange_equalities}`, L2752–2773)**:
   `basisCone_empty_right`, `convexNormalCone_basisCone_empty_right`,
   `holdsConditionH1_empty_right`, `exists_lagrangeMultiplier_equalities`,
   `isKKTPoint_equalities`, and `exists_lagrangeMultiplier_equalities_univ`, proving Lagrange
   multiplier existence for arbitrary `J₂ ⊆ I₀` without any weak\*-closedness assumption on
   `multiplierCone`.
3. **Joint Infinite-Dimensional Nonlinear `ℓ^2(ℕ, ℝ)` Non-Vacuity Witness**:
   `exists_infinite_nonlinear_rcrcqPlus_kkt_witness`, simultaneously instantiating infinite `I₀`
   and `I₁`, smooth nonlinear `G` and non-stationary `f₀`, infinite-dimensional `ker DG(0)`,
   strict local optimality, `HoldsRCRCQPlus`, `HoldsCRCPlus`, `HoldsConditionH1`, `HoldsAbadieCQ`,
   weak\*-closed `multiplierCone`, and a nonzero Lagrange multiplier `lam ≠ 0`.

## Main declarations

- `Papers.«arxiv-2112.07460».exists_lagrangeMultiplier_of_holdsRCRCQPlus`,
  `Papers.«arxiv-2112.07460».isKKTPoint_of_holdsRCRCQPlus`,
  `Papers.«arxiv-2112.07460».exists_lagrangeMultiplier_of_holdsRCRCQPlus_of_union_eq_univ`,
  `Papers.«arxiv-2112.07460».exists_lagrangeMultiplier_of_holdsRCRCQPlus_fullBasis`
- `Papers.«arxiv-2112.07460».basisCone_empty_right`,
  `Papers.«arxiv-2112.07460».convexNormalCone_basisCone_empty_right`,
  `Papers.«arxiv-2112.07460».holdsConditionH1_empty_right`,
  `Papers.«arxiv-2112.07460».exists_lagrangeMultiplier_equalities`,
  `Papers.«arxiv-2112.07460».isKKTPoint_equalities`,
  `Papers.«arxiv-2112.07460».exists_lagrangeMultiplier_equalities_univ`
- `Papers.«arxiv-2112.07460».exists_infinite_nonlinear_rcrcqPlus_kkt_witness`

## Source correspondence

Anchored to `atricle_arxiv.tex` (`arXiv:2112.07460v5`):
- §8 Proposition 8.4 (L2717–2731): `exists_lagrangeMultiplier_of_holdsRCRCQPlus`,
  `isKKTPoint_of_holdsRCRCQPlus`,
  `exists_lagrangeMultiplier_of_holdsRCRCQPlus_of_union_eq_univ`,
  `exists_lagrangeMultiplier_of_holdsRCRCQPlus_fullBasis`.
- `\label{proposition:lagrange_equalities}` (L2752–2773):
  `basisCone_empty_right`, `convexNormalCone_basisCone_empty_right`,
  `holdsConditionH1_empty_right`, `exists_lagrangeMultiplier_equalities`,
  `isKKTPoint_equalities`, `exists_lagrangeMultiplier_equalities_univ`.

-/

public section

namespace Papers.arxiv_2112_07460

noncomputable section

open Filter Function Set Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal NormedSpace.SeriesCoeffSpace Topology lp

/-! ### 1. Lagrange Multipliers under `RCRCQ+` and `(H1)` (§8, L2717–2731) -/

section RCRCQPlusMultipliers

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Existence of a Lagrange multiplier at a local minimizer `x₀ ∈ feasibleSet b I₀ I₁ G` under
`HoldsRCRCQPlus`, `HoldsConditionH1`, and weak\*-closedness of `multiplierCone`: if `E` is a real
Banach space, `F` is a real Hilbert space with Besselian and Hilbertian Schauder basis `b`,
`G : E → F` is `C^1` on an open neighborhood `U` of `x₀` mapping into
`closedBasisSpan b (I₀ ∪ I₁)`, and `f₀ : E → ℝ` is Fréchet differentiable at `x₀`, then there
exists `lam : F` satisfying `IsLagrangeMultiplier b I₀ I₁ f₀ G x₀ lam`. -/
theorem exists_lagrangeMultiplier_of_holdsRCRCQPlus
    {b : SchauderBasis ℝ F} (hB : b.IsBesselian) (hH : b.IsHilbertian)
    {I₀ I₁ : Set ℕ} {f₀ : E → ℝ} {G : E → F} {U V : Set E} {x₀ : E}
    (hG : ContDiffOn ℝ 1 G U) (hU : IsOpen U) (hx₀U : x₀ ∈ U)
    (hspan : ∀ x ∈ U, G x ∈ closedBasisSpan b (I₀ ∪ I₁))
    (hx₀ : x₀ ∈ feasibleSet b I₀ I₁ G)
    (hmin : IsLocalMinOn f₀ (feasibleSet b I₀ I₁ G) x₀)
    (hf₀ : DifferentiableAt ℝ f₀ x₀)
    (hRCRCQ : HoldsRCRCQPlus b I₀ I₁ (coordConstraint b G) x₀ V)
    (hH1 : HoldsConditionH1 b I₀ I₁ G x₀)
    (hwClosed : VariationalAnalysis.weakStarClosure (multiplierCone b I₀ I₁ G x₀) =
      multiplierCone b I₀ I₁ G x₀) :
    ∃ lam : F, IsLagrangeMultiplier b I₀ I₁ f₀ G x₀ lam := by
  have hG_diff : DifferentiableAt ℝ G x₀ :=
    (hG.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hx₀U)
  have hAbadie : HoldsAbadieCQ b I₀ I₁ G x₀ :=
    (theorem_tangent_cone hB hH hG hU hx₀U hspan hx₀ hRCRCQ hH1).1
  exact exists_lagrangeMultiplier_of_holdsAbadieCQ hx₀ hmin hf₀ hG_diff hAbadie hwClosed

/-- KKT optimality point formulation of `exists_lagrangeMultiplier_of_holdsRCRCQPlus`. -/
theorem isKKTPoint_of_holdsRCRCQPlus
    {b : SchauderBasis ℝ F} (hB : b.IsBesselian) (hH : b.IsHilbertian)
    {I₀ I₁ : Set ℕ} {f₀ : E → ℝ} {G : E → F} {U V : Set E} {x₀ : E}
    (hG : ContDiffOn ℝ 1 G U) (hU : IsOpen U) (hx₀U : x₀ ∈ U)
    (hspan : ∀ x ∈ U, G x ∈ closedBasisSpan b (I₀ ∪ I₁))
    (hx₀ : x₀ ∈ feasibleSet b I₀ I₁ G)
    (hmin : IsLocalMinOn f₀ (feasibleSet b I₀ I₁ G) x₀)
    (hf₀ : DifferentiableAt ℝ f₀ x₀)
    (hRCRCQ : HoldsRCRCQPlus b I₀ I₁ (coordConstraint b G) x₀ V)
    (hH1 : HoldsConditionH1 b I₀ I₁ G x₀)
    (hwClosed : VariationalAnalysis.weakStarClosure (multiplierCone b I₀ I₁ G x₀) =
      multiplierCone b I₀ I₁ G x₀) :
    IsKKTPoint b I₀ I₁ f₀ G x₀ :=
  ⟨hx₀, exists_lagrangeMultiplier_of_holdsRCRCQPlus hB hH hG hU hx₀U hspan hx₀ hmin hf₀ hRCRCQ
    hH1 hwClosed⟩

/-- Specialization of `exists_lagrangeMultiplier_of_holdsRCRCQPlus` under the standing partition
`I₀ ∪ I₁ = Set.univ`. -/
theorem exists_lagrangeMultiplier_of_holdsRCRCQPlus_of_union_eq_univ
    {b : SchauderBasis ℝ F} (hB : b.IsBesselian) (hH : b.IsHilbertian)
    {I₀ I₁ : Set ℕ} (hU_idx : I₀ ∪ I₁ = Set.univ)
    {f₀ : E → ℝ} {G : E → F} {U V : Set E} {x₀ : E}
    (hG : ContDiffOn ℝ 1 G U) (hU : IsOpen U) (hx₀U : x₀ ∈ U)
    (hx₀ : x₀ ∈ feasibleSet b I₀ I₁ G)
    (hmin : IsLocalMinOn f₀ (feasibleSet b I₀ I₁ G) x₀)
    (hf₀ : DifferentiableAt ℝ f₀ x₀)
    (hRCRCQ : HoldsRCRCQPlus b I₀ I₁ (coordConstraint b G) x₀ V)
    (hH1 : HoldsConditionH1 b I₀ I₁ G x₀)
    (hwClosed : VariationalAnalysis.weakStarClosure (multiplierCone b I₀ I₁ G x₀) =
      multiplierCone b I₀ I₁ G x₀) :
    ∃ lam : F, IsLagrangeMultiplier b I₀ I₁ f₀ G x₀ lam :=
  exists_lagrangeMultiplier_of_holdsRCRCQPlus hB hH hG hU hx₀U
    (fun _ _ ↦ by simp [hU_idx]) hx₀ hmin hf₀ hRCRCQ hH1 hwClosed

/-- Self-contained Lagrange multiplier existence under `HoldsRCRCQPlus`, `HoldsConditionH1`, and
full-active-basis `HoldsCRCPlus` (`J₂ = I₀ ∪ activeIndices I₁ (coordConstraint b G) x₀`),
discharging weak\*-closedness of `multiplierCone` automatically via
`weakStarClosure_multiplierCone_eq_of_isBesselian`. -/
theorem exists_lagrangeMultiplier_of_holdsRCRCQPlus_fullBasis
    {b : SchauderBasis ℝ F} (hB : b.IsBesselian) (hH : b.IsHilbertian)
    {I₀ I₁ : Set ℕ} (hDisj : Disjoint I₀ I₁)
    {f₀ : E → ℝ} {G : E → F} {U V V₀ : Set E} {x₀ : E}
    (hG : ContDiffOn ℝ 1 G U) (hU : IsOpen U) (hx₀U : x₀ ∈ U)
    (hspan : ∀ x ∈ U, G x ∈ closedBasisSpan b (I₀ ∪ I₁))
    (hx₀ : x₀ ∈ feasibleSet b I₀ I₁ G)
    (hmin : IsLocalMinOn f₀ (feasibleSet b I₀ I₁ G) x₀)
    (hf₀ : DifferentiableAt ℝ f₀ x₀)
    (hRCRCQ : HoldsRCRCQPlus b I₀ I₁ (coordConstraint b G) x₀ V)
    (hH1 : HoldsConditionH1 b I₀ I₁ G x₀)
    (hFull : HoldsCRCPlus b (coordConstraint b G)
      (I₀ ∪ activeIndices I₁ (coordConstraint b G) x₀) x₀ V₀
      (I₀ ∪ activeIndices I₁ (coordConstraint b G) x₀)) :
    ∃ lam : F, IsLagrangeMultiplier b I₀ I₁ f₀ G x₀ lam := by
  have hG_diff : DifferentiableAt ℝ G x₀ :=
    (hG.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hx₀U)
  have hspan_ev : ∀ᶠ x in 𝓝 x₀, G x ∈ closedBasisSpan b (I₀ ∪ I₁) :=
    eventually_of_mem (hU.mem_nhds hx₀U) hspan
  have hwClosed :=
    weakStarClosure_multiplierCone_eq_of_isBesselian hB hDisj hx₀ hG_diff hspan_ev hFull
  exact exists_lagrangeMultiplier_of_holdsRCRCQPlus hB hH hG hU hx₀U hspan hx₀ hmin hf₀ hRCRCQ
    hH1 hwClosed

end RCRCQPlusMultipliers

/-! ### 2. Equality-Constrained Lagrange Multipliers (`I₁ = ∅`, §8, L2752–2773) -/

section EqualityConstraints

/-- When `I₁ = ∅`, the basis cone `basisCone b I₀ ∅` collapses to the singleton `{0}`. -/
@[simp]
theorem basisCone_empty_right {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (b : SchauderBasis ℝ F) (I₀ : Set ℕ) :
    basisCone b I₀ ∅ = {0} := by
  ext y
  rw [mem_basisCone_iff_coord, mem_singleton_iff]
  refine ⟨fun ⟨hout, h0, _⟩ ↦ ?_, fun hy ↦ by subst hy; simp⟩
  have hall : ∀ i : ℕ, b.coord i y = 0 := fun i ↦ by
    by_cases hi : i ∈ I₀
    · exact h0 i hi
    · exact hout i (by simp [hi])
  have hexp := (b.expansion y).congr_fun fun i ↦ by rw [hall i, zero_smul]
  exact hexp.unique (hasSum_zero (L := SummationFilter.conditional ℕ))

/-- At `0 ∈ F`, the convex normal cone of `basisCone b I₀ ∅` is the entire Hilbert space `F`. -/
theorem convexNormalCone_basisCone_empty_right {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (b : SchauderBasis ℝ F) (I₀ : Set ℕ) :
    VariationalAnalysis.convexNormalCone (basisCone b I₀ ∅) 0 = Set.univ := by
  ext lam
  rw [basisCone_empty_right, VariationalAnalysis.mem_convexNormalCone_iff]
  simp

/-- When `I₁ = ∅` (no inequality constraints), `HoldsConditionH1 b I₀ ∅ G x₀` holds
unconditionally. -/
theorem holdsConditionH1_empty_right {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (b : SchauderBasis ℝ F) (I₀ : Set ℕ) (G : E → F) (x₀ : E) :
    HoldsConditionH1 b I₀ ∅ G x₀ := by
  rw [holdsConditionH1_iff]
  intro _ _ _ _
  exact ⟨1, zero_lt_one, fun _ _ _ hi ↦ False.elim hi.1⟩

section CompleteEquality

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Lagrange multiplier existence for equality-constrained infinite programs (`I₁ = ∅`) under
`HoldsCRCPlus`: for any subset `J₂ ⊆ I₀` and without assuming weak\*-closedness of
`multiplierCone`, every local minimizer `x₀ ∈ feasibleSet b I₀ ∅ G` admits `lam : F` satisfying
`IsLagrangeMultiplier b I₀ ∅ f₀ G x₀ lam`. -/
theorem exists_lagrangeMultiplier_equalities
    {b : SchauderBasis ℝ F} (hB : b.IsBesselian) (hH : b.IsHilbertian)
    {I₀ J₂ : Set ℕ} {f₀ : E → ℝ} {G : E → F} {U V : Set E} {x₀ : E}
    (hG : ContDiffOn ℝ 1 G U) (hU : IsOpen U) (hx₀U : x₀ ∈ U)
    (hspan : ∀ x ∈ U, G x ∈ closedBasisSpan b I₀)
    (hx₀ : x₀ ∈ feasibleSet b I₀ ∅ G)
    (hmin : IsLocalMinOn f₀ (feasibleSet b I₀ ∅ G) x₀)
    (hf₀ : DifferentiableAt ℝ f₀ x₀)
    (hCRCPlus : HoldsCRCPlus b (coordConstraint b G) I₀ x₀ V J₂) :
    ∃ lam : F, IsLagrangeMultiplier b I₀ ∅ f₀ G x₀ lam := by
  have hG_diff : DifferentiableAt ℝ G x₀ :=
    (hG.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hx₀U)
  have hspan_union : ∀ x ∈ U, G x ∈ closedBasisSpan b (I₀ ∪ ∅) := fun x hx ↦ by
    rw [union_empty]
    exact hspan x hx
  have hRCRCQ : HoldsRCRCQPlus b I₀ ∅ (coordConstraint b G) x₀ V :=
    (holdsRCRCQPlus_empty_right_iff b I₀ (coordConstraint b G) x₀ V).mpr ⟨J₂, hCRCPlus⟩
  have hH1 : HoldsConditionH1 b I₀ ∅ G x₀ := holdsConditionH1_empty_right b I₀ G x₀
  have hAbadie : HoldsAbadieCQ b I₀ ∅ G x₀ :=
    (theorem_tangent_cone hB hH hG hU hx₀U hspan_union hx₀ hRCRCQ hH1).1
  have hlin_eq := linearizedCone_eq_of_eventually_mem_closedBasisSpan hx₀ hG_diff
    (eventually_of_mem (hU.mem_nhds hx₀U) hspan_union)
  let w₀ : ℕ → StrongDual ℝ E := fun i ↦ fderiv ℝ (coordConstraint b G i) x₀
  have hmem_tan : ∀ d ∈ jointKernel w₀ I₀, d ∈ posTangentConeAt (feasibleSet b I₀ ∅ G) x₀ :=
    fun d hd ↦ by
      rw [holdsAbadieCQ_iff.mp hAbadie, hlin_eq]
      exact ⟨fun i hi ↦ mem_jointKernel_iff.mp hd i hi, fun _ hi ↦ False.elim hi.1⟩
  let z₀ : StrongDual ℝ E := -fderiv ℝ f₀ x₀
  let X₁ := derivSpan (coordConstraint b G) x₀ I₀
  let hX₁ := isClosed_derivSpan (coordConstraint b G) x₀ I₀
  have hz₀_mem : z₀ ∈ X₁ :=
    (hCRCPlus.mem_closedFamilySpan_iff_forall_jointKernel_eq_zero z₀).mpr fun d hd ↦ by
      have hd_ge : 0 ≤ fderiv ℝ f₀ x₀ d :=
        fderiv_nonneg_of_isLocalMinOn_posTangentConeAt hmin hf₀ (hmem_tan d hd)
      have hnd_ge : 0 ≤ fderiv ℝ f₀ x₀ (-d) :=
        fderiv_nonneg_of_isLocalMinOn_posTangentConeAt hmin hf₀
          (hmem_tan (-d) ((jointKernel w₀ I₀).neg_mem hd))
      rw [map_neg] at hnd_ge
      have hdf0 : fderiv ℝ f₀ x₀ d = 0 := by linarith
      simp [z₀, hdf0]
  have ⟨hCRC, _, ⟨hB₀, _, _, hBess⟩, ⟨ι, hι⟩⟩ := hCRCPlus
  let β : lp (fun _ : J₂ ↦ ℝ) 2 := hBess.analysisCLM ⟨z₀, hz₀_mem⟩
  let γ : ℓ^2(ℕ, ℝ) := zeroExtendLpTwoIsometry J₂ β
  let lam : F := besselianHilbertSynthesis hB γ
  have hlam_coord : ∀ k : ℕ, ⟪lam, b k⟫_ℝ = zeroExtend J₂ β k := fun k ↦ by
    rw [inner_besselianHilbertSynthesis_basis hB γ k, zeroExtendLpTwoIsometry_apply]
  have hGx₀ : G x₀ = 0 := by
    have hm := mem_feasibleSet_iff.mp hx₀
    rwa [basisCone_empty_right, mem_singleton_iff] at hm
  have hlam_norm : lam ∈ VariationalAnalysis.convexNormalCone (basisCone b I₀ ∅) (G x₀) := by
    rw [hGx₀, convexNormalCone_basisCone_empty_right]
    trivial
  let z' : StrongDual ℝ E := hilbertAdjoint (fderiv ℝ G x₀) lam
  have hz'_sum : ∀ x : E,
      HasSum (fun i : ℕ ↦ zeroExtend J₂ β i * w₀ i x) (z' x) (SummationFilter.conditional ℕ) :=
    fun x ↦ (hasSum_hilbertAdjoint_fderiv b hG_diff lam x).congr_fun fun i ↦ by
      rw [hlam_coord i]
  have hz'_mem : z' ∈ X₁ :=
    (hCRCPlus.mem_closedFamilySpan_iff_forall_jointKernel_eq_zero z').mpr fun v hv ↦ by
      have h0 : (fun i : ℕ ↦ zeroExtend J₂ β i * w₀ i v) = 0 := by
        ext i
        by_cases hi : i ∈ J₂
        · rw [mem_jointKernel_iff.mp hv i (hCRC.2.1 hi), mul_zero]; rfl
        · rw [zeroExtend_of_notMem _ hi, zero_mul]; rfl
      have hs := hz'_sum v
      rw [h0] at hs
      exact hs.unique (hasSum_zero (L := SummationFilter.conditional ℕ))
  have hcoord_eq : (fun j : J₂ ↦ hB₀.coord hX₁ j ⟨z', hz'_mem⟩) =
      fun j : J₂ ↦ hB₀.coord hX₁ j ⟨z₀, hz₀_mem⟩ := by
    ext j
    let d_j : E := dualBasisVec hB₀ hX₁ ι j.1
    have hdj_eval : hB₀.coord hX₁ j ⟨z', hz'_mem⟩ = z' d_j := by
      have h1 := hι (hB₀.coord hX₁ j) ⟨z', hz'_mem⟩
      change z' (ι (hB₀.coord hX₁ j)) = hB₀.coord hX₁ j ⟨z', hz'_mem⟩ at h1
      rw [← h1, ← dualBasisVec_of_mem hB₀ hX₁ ι j.2]
    have hsingle : (fun i : ℕ ↦ zeroExtend J₂ β i * w₀ i d_j) = Pi.single j.1 (β j) := by
      ext i
      by_cases hi : i ∈ J₂
      · rw [zeroExtend_of_mem _ hi, apply_dualBasisVec hB₀ hX₁ hι ⟨i, hi⟩ j]
        rcases eq_or_ne i j.1 with rfl | hij
        · have heq : (⟨j.1, hi⟩ : J₂) = j := Subtype.ext rfl
          rw [ite_eq_left_iff.mpr fun h ↦ absurd heq h, mul_one, Pi.single_eq_same]
        · have hne : (⟨i, hi⟩ : J₂) ≠ j := fun h ↦ hij (congrArg Subtype.val h)
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, mul_zero, Pi.single_eq_of_ne hij]
      · rw [zeroExtend_of_notMem _ hi, zero_mul,
          Pi.single_eq_of_ne (by rintro rfl; exact hi j.2)]
    have hs := hz'_sum d_j
    rw [hsingle] at hs
    have hzdj : z' d_j = β j :=
      tendsto_nhds_unique hs ((hasSum_pi_single j.1 (β j)).mono_left SummationFilter.le_atTop)
    rw [hdj_eval, hzdj, IsSubsetBesselian.analysisCLM_apply]
  have hz_eq : z' = z₀ := by
    have hexp' := hB₀.expansion hX₁ ⟨z', hz'_mem⟩
    rw [hcoord_eq] at hexp'
    exact hexp'.unique (hB₀.expansion hX₁ ⟨z₀, hz₀_mem⟩)
  exact (exists_lagrangeMultiplier_iff_neg_fderiv_mem_multiplierCone hf₀ hG_diff).mpr
    ⟨lam, hlam_norm, hz_eq⟩

/-- KKT optimality point formulation of `exists_lagrangeMultiplier_equalities`. -/
theorem isKKTPoint_equalities
    {b : SchauderBasis ℝ F} (hB : b.IsBesselian) (hH : b.IsHilbertian)
    {I₀ J₂ : Set ℕ} {f₀ : E → ℝ} {G : E → F} {U V : Set E} {x₀ : E}
    (hG : ContDiffOn ℝ 1 G U) (hU : IsOpen U) (hx₀U : x₀ ∈ U)
    (hspan : ∀ x ∈ U, G x ∈ closedBasisSpan b I₀)
    (hx₀ : x₀ ∈ feasibleSet b I₀ ∅ G)
    (hmin : IsLocalMinOn f₀ (feasibleSet b I₀ ∅ G) x₀)
    (hf₀ : DifferentiableAt ℝ f₀ x₀)
    (hCRCPlus : HoldsCRCPlus b (coordConstraint b G) I₀ x₀ V J₂) :
    IsKKTPoint b I₀ ∅ f₀ G x₀ :=
  ⟨hx₀, exists_lagrangeMultiplier_equalities hB hH hG hU hx₀U hspan hx₀ hmin hf₀ hCRCPlus⟩

/-- Specialization of `exists_lagrangeMultiplier_equalities` when `I₀ = Set.univ` (`G(x) = 0` on all
basis coordinates). -/
theorem exists_lagrangeMultiplier_equalities_univ
    {b : SchauderBasis ℝ F} (hB : b.IsBesselian) (hH : b.IsHilbertian)
    {J₂ : Set ℕ} {f₀ : E → ℝ} {G : E → F} {U V : Set E} {x₀ : E}
    (hG : ContDiffOn ℝ 1 G U) (hU : IsOpen U) (hx₀U : x₀ ∈ U)
    (hx₀ : x₀ ∈ feasibleSet b Set.univ ∅ G)
    (hmin : IsLocalMinOn f₀ (feasibleSet b Set.univ ∅ G) x₀)
    (hf₀ : DifferentiableAt ℝ f₀ x₀)
    (hCRCPlus : HoldsCRCPlus b (coordConstraint b G) Set.univ x₀ V J₂) :
    ∃ lam : F, IsLagrangeMultiplier b Set.univ ∅ f₀ G x₀ lam :=
  exists_lagrangeMultiplier_equalities hB hH hG hU hx₀U (fun _ _ ↦ by simp) hx₀ hmin hf₀ hCRCPlus

end CompleteEquality

end EqualityConstraints

/-! ### 3. Joint Infinite-Dimensional Nonlinear `ℓ^2(ℕ, ℝ)` Non-Vacuity Witness -/

section InfiniteLpTwoWitness

private lemma ite_true_eq {α : Type*} {P : Prop} [Decidable P] (h : P) {a b : α} :
    (if P then a else b) = a :=
  ite_eq_left_iff.mpr fun hn ↦ absurd h hn

private lemma ite_false_eq {α : Type*} {P : Prop} [Decidable P] (h : ¬ P) {a b : α} :
    (if P then a else b) = b :=
  ite_eq_right_iff.mpr fun hp ↦ absurd hp h

private lemma even_zero_nat : Even (0 : ℕ) := ⟨0, rfl⟩

private lemma lpTwoStdBasis_coord_apply (i : ℕ) (x : ℓ^2(ℕ, ℝ)) :
    lpTwoStdBasis.coord i x = x i := by
  change ((lp.unconditionalBasis (ι := ℕ) (𝕜 := ℝ) (p := 2)
    (by norm_num)).toSchauderBasis.coord i) x = x i
  rw [UnconditionalSchauderBasis.toSchauderBasis_coord, lp.unconditionalBasis_coord,
    lp.evalCLM_apply]

private lemma lpTwoStdBasis_apply (i : ℕ) :
    lpTwoStdBasis i = lp.single (E := fun _ : ℕ ↦ ℝ) 2 i 1 := by
  ext j
  rw [← lpTwoStdBasis_coord_apply j, lpTwoStdBasis.ortho, lp.single_apply]
  rcases eq_or_ne j i with rfl | hji
  · simp [Pi.single_eq_same]
  · simp [hji.symm]

private lemma riesz_lpTwoStdBasis (i : ℕ) :
    InnerProductSpace.toDual ℝ ℓ^2(ℕ, ℝ) (lpTwoStdBasis i) = lpTwoStdBasis.coord i := by
  ext x
  rw [InnerProductSpace.toDual_apply_apply, lpTwoStdBasis_apply, lp.inner_single_left,
    lpTwoStdBasis_coord_apply]
  simp

private lemma isSubsetBasis_schauderBasis_closedFamilySpan {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] (b : SchauderBasis ℝ X) (J : Set ℕ) :
    IsSubsetBasis (b : ℕ → X) J (closedFamilySpan (b : ℕ → X) J) := by
  have hspan_eq : closedFamilySpan (b : ℕ → X) J = closedBasisSpan b J := rfl
  refine ⟨fun i hi ↦ mem_closedFamilySpan_of_mem _ hi, fun z ↦ ?_⟩
  have hcoord0 : ∀ n ∉ J, b.coord n (z : X) = 0 :=
    (mem_closedBasisSpan_iff b J (z : X)).mp (hspan_eq ▸ z.2)
  refine ⟨fun j : J ↦ b.coord j.1 (z : X), ?_, fun a ha ↦ ?_⟩
  · refine (b.expansion (z : X)).congr_fun fun n ↦ ?_
    by_cases hn : n ∈ J
    · rw [zeroExtend_of_mem _ hn]
    · rw [zeroExtend_of_notMem _ hn, hcoord0 n hn]
  · ext j
    have hc := b.coord_eq_of_hasSum ha j.1
    rw [zeroExtend_of_mem _ j.2] at hc
    exact hc.symm

private lemma closedFamilySpan_comp_equiv {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (e : X ≃L[ℝ] Y) (u : ℕ → X) (J : Set ℕ) :
    closedFamilySpan (fun i ↦ e (u i)) J = (closedFamilySpan u J).map e.toLinearMap := by
  have hpre : ∀ S : Submodule ℝ X,
      (S.map e.toLinearMap : Set Y) = e.symm ⁻¹' (S : Set X) := fun S ↦ by
    ext y
    refine ⟨?_, fun hy ↦ ⟨e.symm y, hy, e.apply_symm_apply y⟩⟩
    rintro ⟨x, hx, hy⟩
    have hex : e x = y := hy
    change e.symm y ∈ S
    rwa [← hex, e.symm_apply_apply]
  have hmap_cl : IsClosed (((closedFamilySpan u J).map e.toLinearMap) : Set Y) := by
    rw [hpre]
    exact (isClosed_closedFamilySpan u J).preimage e.symm.continuous
  refine le_antisymm ?_ ?_
  · refine Submodule.topologicalClosure_minimal _ ?_ hmap_cl
    rw [Submodule.span_le]
    rintro _ ⟨i, hi, rfl⟩
    exact ⟨u i, mem_closedFamilySpan_of_mem u hi, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    let S : Submodule ℝ X := (closedFamilySpan (fun i ↦ e (u i)) J).comap e.toLinearMap
    have hS_cl : IsClosed (S : Set X) :=
      (isClosed_closedFamilySpan (fun i ↦ e (u i)) J).preimage e.continuous
    have hsub : Submodule.span ℝ (u '' J) ≤ S := by
      rw [Submodule.span_le]
      rintro _ ⟨i, hi, rfl⟩
      exact mem_closedFamilySpan_of_mem (fun k ↦ e (u k)) hi
    exact Submodule.topologicalClosure_minimal _ hsub hS_cl hx

private lemma isSubsetBasis_comp_equiv {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (e : X ≃L[ℝ] Y) {u : ℕ → X} {J : Set ℕ} {W : Submodule ℝ X}
    (hB : IsSubsetBasis u J W) :
    IsSubsetBasis (fun i ↦ e (u i)) J (W.map e.toLinearMap) := by
  refine ⟨fun i hi ↦ ⟨u i, hB.mem_submodule hi, rfl⟩, fun y ↦ ?_⟩
  obtain ⟨a, ha, huniq⟩ := hB.2 ⟨e.symm (y : Y), by
    obtain ⟨x, hx, hxy⟩ := y.2
    have hex : e x = (y : Y) := hxy
    rwa [← hex, e.symm_apply_apply]⟩
  refine ⟨a, ?_, fun a' ha' ↦ huniq a' ?_⟩
  · have h1 : HasSum (fun n ↦ zeroExtend J a n • e (u n)) (e (e.symm (y : Y)))
        (SummationFilter.conditional ℕ) :=
      (e.toContinuousLinearMap.hasSum ha).congr_fun fun n ↦ (map_smul e _ _).symm
    rwa [e.apply_symm_apply] at h1
  · exact (e.symm.toContinuousLinearMap.hasSum ha').congr_fun fun n ↦ by
      change zeroExtend J a' n • u n = e.symm (zeroExtend J a' n • e (u n))
      rw [map_smul, e.symm_apply_apply]

private lemma memℓp_evenProj (x : ℓ^2(ℕ, ℝ)) :
    Memℓp (fun i : ℕ ↦ if Even i then x i else 0) 2 := by
  have hx := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp x.property
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] at hx ⊢
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun i ↦ ?_) hx
  split_ifs <;> simp [sq_nonneg]

private def evenProjAux (x : ℓ^2(ℕ, ℝ)) : ℓ^2(ℕ, ℝ) :=
  ⟨fun i ↦ if Even i then x i else 0, memℓp_evenProj x⟩

private lemma evenProjAux_apply (x : ℓ^2(ℕ, ℝ)) (i : ℕ) :
    evenProjAux x i = if Even i then x i else 0 := rfl

private def evenProjCLM : ℓ^2(ℕ, ℝ) →L[ℝ] ℓ^2(ℕ, ℝ) :=
  LinearMap.mkContinuous
    { toFun := evenProjAux
      map_add' := fun x y ↦ by
        ext i
        rw [lp.coeFn_add, Pi.add_apply, evenProjAux_apply, evenProjAux_apply,
          evenProjAux_apply, lp.coeFn_add, Pi.add_apply]
        split_ifs <;> simp
      map_smul' := fun r x ↦ by
        ext i
        rw [RingHom.id_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, evenProjAux_apply,
          evenProjAux_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
        split_ifs <;> simp }
    1 fun x ↦ by
      rw [one_mul]
      refine lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0) fun i ↦ ?_
      change ‖evenProjAux x i‖ ≤ ‖x i‖
      rw [evenProjAux_apply]
      split_ifs <;> simp

private lemma evenProjCLM_apply (x : ℓ^2(ℕ, ℝ)) (i : ℕ) :
    evenProjCLM x i = if Even i then x i else 0 := rfl

private lemma memℓp_oddDecay :
    Memℓp (fun i : ℕ ↦ if Odd i then ((2 : ℝ)⁻¹) ^ (i + 1) else 0) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  have hgeom : Summable (fun i : ℕ ↦ ((4 : ℝ)⁻¹) ^ i) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun i ↦ ?_) hgeom
  split_ifs
  · calc (((2 : ℝ)⁻¹) ^ (i + 1)) ^ 2
        ≤ (((2 : ℝ)⁻¹) ^ i) ^ 2 :=
          pow_le_pow_left₀ (by positivity)
            (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ i)) 2
      _ = ((4 : ℝ)⁻¹) ^ i := by rw [← pow_mul, mul_comm i 2, pow_mul]; norm_num
  · simp

private def oddDecayVec : ℓ^2(ℕ, ℝ) :=
  ⟨fun i ↦ if Odd i then ((2 : ℝ)⁻¹) ^ (i + 1) else 0, memℓp_oddDecay⟩

private lemma oddDecayVec_apply (i : ℕ) :
    oddDecayVec i = if Odd i then ((2 : ℝ)⁻¹) ^ (i + 1) else 0 := rfl

private def witnessG (x : ℓ^2(ℕ, ℝ)) : ℓ^2(ℕ, ℝ) :=
  evenProjCLM x + (x 0) ^ 2 • lpTwoStdBasis 0 + (‖x‖ ^ 2 - 1) • oddDecayVec

private def witnessObj (x : ℓ^2(ℕ, ℝ)) : ℝ :=
  -x 0 + x 2 + (x 1) ^ 2

private lemma witnessG_apply (x : ℓ^2(ℕ, ℝ)) (i : ℕ) :
    witnessG x i = (if Even i then x i else 0) +
      (if i = 0 then (x 0) ^ 2 else 0) +
      (if Odd i then (‖x‖ ^ 2 - 1) * ((2 : ℝ)⁻¹) ^ (i + 1) else 0) := by
  change (evenProjCLM x + (x 0) ^ 2 • lpTwoStdBasis 0 + (‖x‖ ^ 2 - 1) • oddDecayVec) i = _
  rw [lp.coeFn_add, lp.coeFn_add, Pi.add_apply, Pi.add_apply, evenProjCLM_apply,
    lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lpTwoStdBasis_apply, lp.single_apply,
    lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, oddDecayVec_apply]
  rcases eq_or_ne i 0 with rfl | hi0
  · simp
  · simp [hi0]

private def scaleZeroCLM (a : ℝ) : ℓ^2(ℕ, ℝ) →L[ℝ] ℓ^2(ℕ, ℝ) :=
  ContinuousLinearMap.id ℝ ℓ^2(ℕ, ℝ) +
    ((a - 1) • lpTwoStdBasis.coord 0).smulRight (lpTwoStdBasis 0)

private lemma scaleZeroCLM_apply (a : ℝ) (v : ℓ^2(ℕ, ℝ)) (i : ℕ) :
    scaleZeroCLM a v i = if i = 0 then a * v 0 else v i := by
  change (v + ((a - 1) * lpTwoStdBasis.coord 0 v) • lpTwoStdBasis 0) i = _
  rw [lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    lpTwoStdBasis_coord_apply, lpTwoStdBasis_apply, lp.single_apply]
  rcases eq_or_ne i 0 with rfl | hi
  · simp; ring
  · simp [hi]

private def scaleZeroEquiv {a : ℝ} (ha : a ≠ 0) : ℓ^2(ℕ, ℝ) ≃L[ℝ] ℓ^2(ℕ, ℝ) :=
  ContinuousLinearEquiv.equivOfInverse (scaleZeroCLM a) (scaleZeroCLM a⁻¹)
    (fun v ↦ by
      ext i
      rcases eq_or_ne i 0 with rfl | hi
      · rw [scaleZeroCLM_apply, ite_true_eq rfl, scaleZeroCLM_apply, ite_true_eq rfl,
          inv_mul_cancel_left₀ ha]
      · rw [scaleZeroCLM_apply, ite_false_eq hi, scaleZeroCLM_apply, ite_false_eq hi])
    (fun v ↦ by
      ext i
      rcases eq_or_ne i 0 with rfl | hi
      · rw [scaleZeroCLM_apply, ite_true_eq rfl, scaleZeroCLM_apply, ite_true_eq rfl,
          mul_inv_cancel_left₀ ha]
      · rw [scaleZeroCLM_apply, ite_false_eq hi, scaleZeroCLM_apply, ite_false_eq hi])

private lemma fderiv_coordConstraint_witnessG_even {i : ℕ} (hi : Even i) (x : ℓ^2(ℕ, ℝ)) :
    fderiv ℝ (coordConstraint lpTwoStdBasis witnessG i) x =
      if i = 0 then (1 + 2 * x 0) • lpTwoStdBasis.coord 0 else lpTwoStdBasis.coord i := by
  have hnot_odd : ¬ Odd i := Nat.not_odd_iff_even.mpr hi
  rcases eq_or_ne i 0 with rfl | hi0
  · have hfun : coordConstraint lpTwoStdBasis witnessG 0 =
        fun y : ℓ^2(ℕ, ℝ) ↦ lpTwoStdBasis.coord 0 y +
          lpTwoStdBasis.coord 0 y * lpTwoStdBasis.coord 0 y := by
      ext y
      rw [coordConstraint_apply, lpTwoStdBasis_coord_apply, witnessG_apply,
        lpTwoStdBasis_coord_apply]
      simp [sq]
    rw [hfun, ite_true_eq rfl]
    let e₀ := lpTwoStdBasis.coord 0
    have hfd : HasFDerivAt (fun y : ℓ^2(ℕ, ℝ) ↦ e₀ y + e₀ y * e₀ y)
        (e₀ + (e₀ x • e₀ + e₀ x • e₀)) x :=
      e₀.hasFDerivAt.add (e₀.hasFDerivAt.mul e₀.hasFDerivAt)
    rw [hfd.fderiv]
    ext v
    change e₀ v + (e₀ x * e₀ v + e₀ x * e₀ v) = (1 + 2 * x 0) * e₀ v
    simp only [e₀, lpTwoStdBasis_coord_apply]
    ring
  · have hfun : coordConstraint lpTwoStdBasis witnessG i = lpTwoStdBasis.coord i := by
      ext y
      rw [coordConstraint_apply, lpTwoStdBasis_coord_apply, witnessG_apply,
        lpTwoStdBasis_coord_apply, ite_true_eq hi, ite_false_eq hi0, ite_false_eq hnot_odd]
      ring
    rw [hfun, ite_false_eq hi0, (lpTwoStdBasis.coord i).fderiv]

private lemma holdsCRCPlus_witnessG_of_subset_even {J : Set ℕ} (hJ : J ⊆ {i : ℕ | Even i}) :
    HoldsCRCPlus lpTwoStdBasis (coordConstraint lpTwoStdBasis witnessG) J 0
      (Metric.ball 0 (1 / 4)) J := by
  let g := coordConstraint lpTwoStdBasis witnessG
  let V : Set ℓ^2(ℕ, ℝ) := Metric.ball 0 (1 / 4)
  have hV : V ∈ 𝓝 (0 : ℓ^2(ℕ, ℝ)) := Metric.ball_mem_nhds 0 (by norm_num)
  let riesz : ℓ^2(ℕ, ℝ) ≃L[ℝ] StrongDual ℝ ℓ^2(ℕ, ℝ) :=
    (InnerProductSpace.toDual ℝ ℓ^2(ℕ, ℝ)).toContinuousLinearEquiv
  have hB_base : IsSubsetBasis (lpTwoStdBasis : ℕ → ℓ^2(ℕ, ℝ)) J
      (closedFamilySpan (lpTwoStdBasis : ℕ → ℓ^2(ℕ, ℝ)) J) :=
    isSubsetBasis_schauderBasis_closedFamilySpan lpTwoStdBasis J
  have hw_eq : ∀ (x : ℓ^2(ℕ, ℝ)) (hx : 1 + 2 * x 0 ≠ 0) (i : ℕ), i ∈ J →
      fderiv ℝ (g i) x = ((scaleZeroEquiv hx).trans riesz) (lpTwoStdBasis i) :=
    fun x hx i hiJ ↦ by
      rw [fderiv_coordConstraint_witnessG_even (hJ hiJ) x]
      change _ = riesz (scaleZeroCLM (1 + 2 * x 0) (lpTwoStdBasis i))
      rcases eq_or_ne i 0 with rfl | hi0
      · have hs : scaleZeroCLM (1 + 2 * x 0) (lpTwoStdBasis 0) =
            (1 + 2 * x 0) • lpTwoStdBasis 0 := by
          ext k
          rw [scaleZeroCLM_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
            lpTwoStdBasis_apply, lp.single_apply]
          rcases eq_or_ne k 0 with rfl | hk
          · simp
          · simp [hk]
        rw [ite_true_eq rfl, hs, map_smul]
        exact congrArg ((1 + 2 * x 0) • ·) (riesz_lpTwoStdBasis 0).symm
      · have hs : scaleZeroCLM (1 + 2 * x 0) (lpTwoStdBasis i) = lpTwoStdBasis i := by
          ext k
          rw [scaleZeroCLM_apply]
          rcases eq_or_ne k 0 with rfl | hk
          · rw [ite_true_eq rfl, lpTwoStdBasis_apply, lp.single_apply,
              Pi.single_eq_of_ne hi0.symm, mul_zero]
          · rw [ite_false_eq hk]
        rw [ite_false_eq hi0, hs]
        exact (riesz_lpTwoStdBasis i).symm
  have hc_ne : ∀ x ∈ V, 1 + 2 * x 0 ≠ 0 := fun x hx ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hx
    have hx0 : |x 0| < 1 / 4 :=
      (lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) x 0).trans_lt hx
    linarith [(abs_lt.mp hx0).1]
  have hspan_eq : ∀ (u v : ℕ → StrongDual ℝ ℓ^2(ℕ, ℝ)), (∀ i ∈ J, u i = v i) →
      closedFamilySpan u J = closedFamilySpan v J := fun u v huv ↦
    le_antisymm
      (Submodule.topologicalClosure_minimal _
        (Submodule.span_le.mpr fun _ ⟨i, hi, h⟩ ↦
          h ▸ huv i hi ▸ mem_closedFamilySpan_of_mem v hi)
        (isClosed_closedFamilySpan v J))
      (Submodule.topologicalClosure_minimal _
        (Submodule.span_le.mpr fun _ ⟨i, hi, h⟩ ↦
          h ▸ (huv i hi).symm ▸ mem_closedFamilySpan_of_mem u hi)
        (isClosed_closedFamilySpan u J))
  have hbasis_congr : ∀ {u v : ℕ → StrongDual ℝ ℓ^2(ℕ, ℝ)}
      {W : Submodule ℝ (StrongDual ℝ ℓ^2(ℕ, ℝ))},
      (∀ i ∈ J, u i = v i) → IsSubsetBasis u J W → IsSubsetBasis v J W :=
    fun {u v W} huv hBu ↦ ⟨fun i hi ↦ huv i hi ▸ hBu.1 i hi, fun z ↦ by
      have heq : ∀ a : J → ℝ,
          (fun n ↦ zeroExtend J a n • u n) = fun n ↦ zeroExtend J a n • v n := fun a ↦
        funext fun n ↦ by
          by_cases hn : n ∈ J
          · rw [huv n hn]
          · rw [zeroExtend_of_notMem _ hn, zero_smul, zero_smul]
      simp_rw [← heq]
      exact hBu.2 z⟩
  have hCRC : HoldsCRC g J 0 V J := by
    refine ⟨hV, Subset.rfl, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · let Tx := (scaleZeroEquiv (hc_ne x hx)).trans riesz
      have h1 := isSubsetBasis_comp_equiv Tx hB_base
      rw [← closedFamilySpan_comp_equiv Tx (lpTwoStdBasis : ℕ → ℓ^2(ℕ, ℝ)) J,
        hspan_eq _ _ (fun i hi ↦ (hw_eq x (hc_ne x hx) i hi).symm)] at h1
      exact hbasis_congr (fun i hi ↦ (hw_eq x (hc_ne x hx) i hi).symm) h1
    · let Tx := (scaleZeroEquiv (hc_ne x hx)).trans riesz
      let T0 := (scaleZeroEquiv (hc_ne 0 (Metric.mem_ball_self (by norm_num)))).trans riesz
      let Φ : StrongDual ℝ ℓ^2(ℕ, ℝ) ≃L[ℝ] StrongDual ℝ ℓ^2(ℕ, ℝ) := Tx.symm.trans T0
      let Cx := closedFamilySpan (fun i ↦ fderiv ℝ (g i) x) J
      let C0 := closedFamilySpan (fun i ↦ fderiv ℝ (g i) 0) J
      have hCx : Cx = closedFamilySpan (fun i ↦ Tx (lpTwoStdBasis i)) J :=
        hspan_eq _ _ (hw_eq x (hc_ne x hx))
      have hC0 : C0 = closedFamilySpan (fun i ↦ T0 (lpTwoStdBasis i)) J :=
        hspan_eq _ _ (hw_eq 0 (hc_ne 0 (Metric.mem_ball_self (by norm_num))))
      have hmap : ∀ u ∈ Cx, Φ u ∈ C0 := fun u hu ↦ by
        rw [hCx, closedFamilySpan_comp_equiv] at hu
        rw [hC0, closedFamilySpan_comp_equiv]
        obtain ⟨y, hy, rfl⟩ := hu
        exact ⟨y, hy, by simp [Φ]⟩
      have hmap_symm : ∀ u ∈ C0, Φ.symm u ∈ Cx := fun u hu ↦ by
        rw [hC0, closedFamilySpan_comp_equiv] at hu
        rw [hCx, closedFamilySpan_comp_equiv]
        obtain ⟨y, hy, rfl⟩ := hu
        exact ⟨y, hy, by simp [Φ]⟩
      refine ⟨ContinuousLinearEquiv.equivOfInverse
        ((Φ.toContinuousLinearMap.comp Cx.subtypeL).codRestrict C0 fun u ↦ hmap u.1 u.2)
        ((Φ.symm.toContinuousLinearMap.comp C0.subtypeL).codRestrict Cx fun u ↦ hmap_symm u.1 u.2)
        (fun u ↦ Subtype.ext (Φ.symm_apply_apply u.1))
        (fun u ↦ Subtype.ext (Φ.apply_symm_apply u.1)), fun i ↦ ?_⟩
      change Tx.symm.trans T0 (fderiv ℝ (g i.1) x) = fderiv ℝ (g i.1) 0
      rw [hw_eq x (hc_ne x hx) i.1 i.2, hw_eq 0 (hc_ne 0 (Metric.mem_ball_self (by norm_num)))
        i.1 i.2]
      exact congrArg T0 (Tx.symm_apply_apply (lpTwoStdBasis i.1))
  let w₀ : ℕ → StrongDual ℝ ℓ^2(ℕ, ℝ) := fun i ↦ fderiv ℝ (g i) 0
  have hw₀ : ∀ i ∈ J, w₀ i = lpTwoStdBasis.coord i := fun i hi ↦ by
    have h0 : (0 : ℓ^2(ℕ, ℝ)) 0 = 0 := rfl
    have hf := fderiv_coordConstraint_witnessG_even (hJ hi) 0
    rcases eq_or_ne i 0 with rfl | hi0
    · rw [ite_true_eq rfl, h0, mul_zero, add_zero, one_smul] at hf
      exact hf
    · rw [ite_false_eq hi0] at hf
      exact hf
  have hB2 : lpTwoStdBasis.IsBesselian := SchauderBasis.isBesselian_lp_two
  have hH2 : lpTwoStdBasis.IsHilbertian := SchauderBasis.isHilbertian_lp_two
  have hmem : ∀ e : ℓ^2(ℕ, ℝ), ∃ y : ℓ^2(ℕ, ℝ),
      HasSum (fun n ↦ zeroExtend J (fun i : J ↦ w₀ i.1 e) n • lpTwoStdBasis n) y
        (SummationFilter.conditional ℕ) := fun e ↦ by
    let c := SubsetSeriesCoeffSpace.coordProjCLM hB2 hH2 J e
    refine ⟨SubsetSeriesCoeffSpace.sumCLM c,
      (SubsetSeriesCoeffSpace.hasSum_sumCLM c).congr_fun fun n ↦ ?_⟩
    by_cases hn : n ∈ J
    · change zeroExtend J (fun i : J ↦ w₀ i.1 e) n • lpTwoStdBasis n =
        zeroExtend J c n • lpTwoStdBasis n
      rw [zeroExtend_of_mem _ hn, zeroExtend_of_mem _ hn]
      have hc : c ⟨n, hn⟩ = w₀ n e := by
        rw [SubsetSeriesCoeffSpace.coordProjCLM_apply, hw₀ n hn]
      rw [hc]
    · change zeroExtend J (fun i : J ↦ w₀ i.1 e) n • lpTwoStdBasis n =
        zeroExtend J c n • lpTwoStdBasis n
      rw [zeroExtend_of_notMem _ hn, zeroExtend_of_notMem _ hn]
  have hsurj : range (fun e : ℓ^2(ℕ, ℝ) ↦
      (⟨fun i : J ↦ w₀ i.1 e, hmem e⟩ : SubsetSeriesCoeffSpace (lpTwoStdBasis : ℕ → ℓ^2(ℕ, ℝ)) J)) =
      Set.univ := by
    rw [eq_univ_iff_forall]
    intro c
    refine ⟨SubsetSeriesCoeffSpace.sumCLM c, ?_⟩
    ext i
    change w₀ i.1 (SubsetSeriesCoeffSpace.sumCLM c) = c i
    rw [hw₀ i.1 i.2,
      lpTwoStdBasis.coord_eq_of_hasSum (SubsetSeriesCoeffSpace.hasSum_sumCLM c) i.1,
      zeroExtend_of_mem _ i.2]
  let X₁ := closedFamilySpan w₀ J
  let hX₁ := isClosed_closedFamilySpan w₀ J
  have hB₀ : IsSubsetBasis w₀ J X₁ := hCRC.2.2.1 0 (mem_of_mem_nhds hV)
  have hBess : IsSubsetBesselian hB₀ hX₁ := fun z ↦ by
    let v : ℓ^2(ℕ, ℝ) := riesz.symm (z : StrongDual ℝ ℓ^2(ℕ, ℝ))
    have hv_mem : v ∈ closedBasisSpan lpTwoStdBasis J := by
      have hz_mem : (z : StrongDual ℝ ℓ^2(ℕ, ℝ)) ∈ closedFamilySpan w₀ J := z.2
      have hz' : (z : StrongDual ℝ ℓ^2(ℕ, ℝ)) ∈
          closedFamilySpan (fun i ↦ riesz (lpTwoStdBasis i)) J := by
        rwa [hspan_eq _ _ (fun i hi ↦ (hw₀ i hi).trans (riesz_lpTwoStdBasis i).symm)] at hz_mem
      rw [closedFamilySpan_comp_equiv] at hz'
      obtain ⟨u, hu, huv⟩ := hz'
      have heq : riesz u = (z : StrongDual ℝ ℓ^2(ℕ, ℝ)) := huv
      have hv_u : v = u := by simp [v, ← heq]
      exact hv_u ▸ hu
    have hcoord_v : ∀ i : J, hB₀.coord hX₁ i z = v i.1 := fun i ↦ by
      have hexp_v : HasSum (fun n ↦ zeroExtend J (fun j : J ↦ v j.1) n • lpTwoStdBasis n) v
          (SummationFilter.conditional ℕ) :=
        (lpTwoStdBasis.expansion v).congr_fun fun n ↦ by
          by_cases hn : n ∈ J
          · rw [zeroExtend_of_mem _ hn, lpTwoStdBasis_coord_apply]
          · rw [zeroExtend_of_notMem _ hn,
              (mem_closedBasisSpan_iff lpTwoStdBasis J v).mp hv_mem n hn]
      have hexp_z : HasSum (fun n ↦ zeroExtend J (fun j : J ↦ v j.1) n • w₀ n)
          (z : StrongDual ℝ ℓ^2(ℕ, ℝ)) (SummationFilter.conditional ℕ) := by
        have h1 : HasSum (fun n ↦ zeroExtend J (fun j : J ↦ v j.1) n • w₀ n) (riesz v)
            (SummationFilter.conditional ℕ) :=
          (riesz.toContinuousLinearMap.hasSum hexp_v).congr_fun fun n ↦ by
            by_cases hn : n ∈ J
            · change zeroExtend J (fun j : J ↦ v j.1) n • w₀ n =
                riesz (zeroExtend J (fun j : J ↦ v j.1) n • lpTwoStdBasis n)
              rw [zeroExtend_of_mem _ hn, map_smul, hw₀ n hn]
              exact congrArg (v n • ·) (riesz_lpTwoStdBasis n).symm
            · change zeroExtend J (fun j : J ↦ v j.1) n • w₀ n =
                riesz (zeroExtend J (fun j : J ↦ v j.1) n • lpTwoStdBasis n)
              rw [zeroExtend_of_notMem _ hn, zero_smul, zero_smul, map_zero]
        rwa [riesz.apply_symm_apply] at h1
      exact hB₀.coord_eq_of_hasSum hX₁ hexp_z i
    have hv_sum : Summable (fun n : ℕ ↦ (v n) ^ 2) := by
      have hm := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp v.property
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] at hm
      exact hm
    exact (hv_sum.comp_injective Subtype.val_injective).congr fun i ↦ by
      change (v i.1) ^ 2 = (hB₀.coord hX₁ i z) ^ 2
      rw [hcoord_v i]
  have hX₁_refl : Surjective (NormedSpace.inclusionInDoubleDual ℝ X₁) :=
    X₁.surjective_inclusionInDoubleDual hX₁
      (TauCeti.surjective_inclusionInDoubleDual_strongDual hilbert_surjective_inclusionInDoubleDual)
  obtain ⟨hShrink, hBC⟩ := (hB₀.reflexive_iff hX₁).mp hX₁_refl
  exact ⟨hCRC, ⟨hmem, hsurj ▸ isClosed_univ⟩, ⟨hB₀, hShrink, hBC, hBess⟩,
    hasSubsetDualSection_of_hilbert X₁ hX₁⟩

private lemma witness_curve_tendsto {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x₀ d : E} {r : ℝ → E}
    (hr : Tendsto (fun t : ℝ ↦ ‖r t‖ / t) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun t : ℝ ↦ x₀ + t • d + r t) (𝓝[>] 0) (𝓝 x₀) ∧
    Tendsto (fun t : ℝ ↦ t⁻¹ • (x₀ + t • d + r t - x₀)) (𝓝[>] 0) (𝓝 d) := by
  have hr_inv : Tendsto (fun t : ℝ ↦ t⁻¹ • r t) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr <| hr.congr' <| by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ht, inv_mul_eq_div]
  have hsec : Tendsto (fun t : ℝ ↦ t⁻¹ • (x₀ + t • d + r t - x₀)) (𝓝[>] 0) (𝓝 d) := by
    have h1 : Tendsto (fun t : ℝ ↦ d + t⁻¹ • r t) (𝓝[>] (0 : ℝ)) (𝓝 (d + 0)) :=
      tendsto_const_nhds.add hr_inv
    rw [add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hsub : x₀ + t • d + r t - x₀ = t • d + r t := by abel
    rw [hsub, smul_add, inv_smul_smul₀ ht.ne']
  have hr0 : Tendsto r (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ t • (t⁻¹ • r t)) (𝓝[>] (0 : ℝ)) (𝓝 ((0 : ℝ) • (0 : E))) :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).smul hr_inv
    rw [zero_smul] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact smul_inv_smul₀ ht.ne' (r t)
  have hline : Tendsto (fun t : ℝ ↦ x₀ + t • d) (𝓝[>] (0 : ℝ)) (𝓝 (x₀ + (0 : ℝ) • d)) :=
    tendsto_const_nhds.add ((tendsto_id.mono_left nhdsWithin_le_nhds).smul_const d)
  rw [zero_smul, add_zero] at hline
  have hcurve : Tendsto (fun t : ℝ ↦ x₀ + t • d + r t) (𝓝[>] (0 : ℝ)) (𝓝 x₀) := by
    have h := hline.add hr0
    rwa [add_zero] at h
  exact ⟨hcurve, hsec⟩

/-- Joint infinite-dimensional nonlinear `ℓ^2(ℕ, ℝ)` KKT witness instantiating simultaneously:
infinite equality and inequality index sets partitioning `ℕ`, smooth nonlinear `G` and
non-stationary `f₀`, an infinite-dimensional kernel `ker (fderiv ℝ G 0)`, local optimality on
`feasibleSet`, `HoldsRCRCQPlus`, full-active `HoldsCRCPlus`, `HoldsConditionH1`, `HoldsAbadieCQ`,
weak\*-closed `multiplierCone`, and a nonzero Lagrange multiplier `lam ≠ 0`. -/
theorem exists_infinite_nonlinear_rcrcqPlus_kkt_witness :
    ∃ (I₀ I₁ : Set ℕ) (G : ℓ^2(ℕ, ℝ) → ℓ^2(ℕ, ℝ)) (f₀ : ℓ^2(ℕ, ℝ) → ℝ),
      I₀.Infinite ∧ I₁.Infinite ∧ Disjoint I₀ I₁ ∧ I₀ ∪ I₁ = Set.univ ∧
      ContDiff ℝ ⊤ G ∧ ContDiff ℝ ⊤ f₀ ∧
      G ((2 : ℝ) • lpTwoStdBasis 0) ≠ (2 : ℝ) • G (lpTwoStdBasis 0) - G 0 ∧
      fderiv ℝ f₀ 0 ≠ 0 ∧
      (LinearMap.ker (fderiv ℝ G 0).toLinearMap : Set ℓ^2(ℕ, ℝ)).Infinite ∧
      (0 : ℓ^2(ℕ, ℝ)) ∈ feasibleSet lpTwoStdBasis I₀ I₁ G ∧
      IsLocalMinOn f₀ (feasibleSet lpTwoStdBasis I₀ I₁ G) 0 ∧
      HoldsRCRCQPlus lpTwoStdBasis I₀ I₁ (coordConstraint lpTwoStdBasis G) 0
        (Metric.ball 0 (1 / 4)) ∧
      HoldsCRCPlus lpTwoStdBasis (coordConstraint lpTwoStdBasis G)
        (I₀ ∪ activeIndices I₁ (coordConstraint lpTwoStdBasis G) 0) 0
        (Metric.ball 0 (1 / 4))
        (I₀ ∪ activeIndices I₁ (coordConstraint lpTwoStdBasis G) 0) ∧
      HoldsConditionH1 lpTwoStdBasis I₀ I₁ G 0 ∧
      HoldsAbadieCQ lpTwoStdBasis I₀ I₁ G 0 ∧
      VariationalAnalysis.weakStarClosure (multiplierCone lpTwoStdBasis I₀ I₁ G 0) =
        multiplierCone lpTwoStdBasis I₀ I₁ G 0 ∧
      ∃ lam : ℓ^2(ℕ, ℝ), lam ≠ 0 ∧ IsLagrangeMultiplier lpTwoStdBasis I₀ I₁ f₀ G 0 lam := by
  let I₀ : Set ℕ := {i : ℕ | Even i ∧ 2 ≤ i}
  let I₁ : Set ℕ := {0} ∪ {i : ℕ | Odd i}
  have hI₀_inf : I₀.Infinite :=
    Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ 2 * (k + 1))
      (fun a b (h : 2 * (a + 1) = 2 * (b + 1)) ↦ by omega)
      (fun k ↦ ⟨⟨k + 1, by ring⟩, by omega⟩)
  have hI₁_inf : I₁.Infinite :=
    Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ 2 * k + 1)
      (fun a b (h : 2 * a + 1 = 2 * b + 1) ↦ by omega)
      (fun k ↦ Or.inr ⟨k, rfl⟩)
  have hDisj : Disjoint I₀ I₁ := Set.disjoint_left.mpr fun i ⟨hev, hge⟩ hi₁ ↦ by
    rcases hi₁ with rfl | hodd
    · omega
    · exact (Nat.not_odd_iff_even.mpr hev) hodd
  have hUnion : I₀ ∪ I₁ = Set.univ := by
    ext i
    simp only [I₀, I₁, mem_union, mem_ofPred_eq, mem_singleton_iff, mem_univ, iff_true]
    rcases Nat.even_or_odd i with hev | hodd
    · rcases eq_or_ne i 0 with rfl | hi0
      · exact Or.inr (Or.inl rfl)
      · rcases hev with ⟨k, rfl⟩
        exact Or.inl ⟨⟨k, rfl⟩, by omega⟩
    · exact Or.inr (Or.inr hodd)
  have hcoord_smooth : ∀ i : ℕ, ContDiff ℝ ⊤ (fun x : ℓ^2(ℕ, ℝ) ↦ x i) := fun i ↦ by
    have hfun_i : (fun x : ℓ^2(ℕ, ℝ) ↦ x i) = lpTwoStdBasis.coord i :=
      funext fun x ↦ (lpTwoStdBasis_coord_apply i x).symm
    rw [hfun_i]
    exact (lpTwoStdBasis.coord i).contDiff
  have hG_smooth : ContDiff ℝ ⊤ witnessG :=
    (evenProjCLM.contDiff.add (((hcoord_smooth 0).pow 2).smul contDiff_const)).add
      (((contDiff_norm_sq ℝ).sub contDiff_const).smul contDiff_const)
  have hf₀_smooth : ContDiff ℝ ⊤ witnessObj :=
    ((hcoord_smooth 0).neg.add (hcoord_smooth 2)).add ((hcoord_smooth 1).pow 2)
  have hG_diff0 : DifferentiableAt ℝ witnessG 0 :=
    (hG_smooth.differentiable (by simp)).differentiableAt
  have hf₀_diff0 : DifferentiableAt ℝ witnessObj 0 :=
    (hf₀_smooth.differentiable (by simp)).differentiableAt
  have hG_nonlin : witnessG ((2 : ℝ) • lpTwoStdBasis 0) ≠
      (2 : ℝ) • witnessG (lpTwoStdBasis 0) - witnessG 0 := fun h ↦ by
    have h0 := congrArg (fun v : ℓ^2(ℕ, ℝ) ↦ v 0) h
    have hb0 : lpTwoStdBasis 0 0 = 1 := by rw [lpTwoStdBasis_apply, lp.single_apply]; simp
    have h2b0 : ((2 : ℝ) • lpTwoStdBasis 0) 0 = 2 := by
      rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hb0]; norm_num
    rw [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      witnessG_apply, witnessG_apply, witnessG_apply, hb0, h2b0] at h0
    norm_num [even_zero_nat] at h0
  have hf₀_fderiv : HasFDerivAt witnessObj (-lpTwoStdBasis.coord 0 + lpTwoStdBasis.coord 2) 0 := by
    let e₀ := lpTwoStdBasis.coord 0
    let e₁ := lpTwoStdBasis.coord 1
    let e₂ := lpTwoStdBasis.coord 2
    have hfun : witnessObj = fun x : ℓ^2(ℕ, ℝ) ↦ -e₀ x + e₂ x + e₁ x * e₁ x := by
      ext x; simp [witnessObj, e₀, e₁, e₂, lpTwoStdBasis_coord_apply, sq]
    rw [hfun]
    have h1 := ((e₀.hasFDerivAt (x := 0)).neg.add (e₂.hasFDerivAt (x := 0))).add
      ((e₁.hasFDerivAt (x := 0)).mul (e₁.hasFDerivAt (x := 0)))
    refine h1.congr_fderiv ?_
    ext v
    have h01 : e₁ (0 : ℓ^2(ℕ, ℝ)) = 0 := map_zero e₁
    simp [h01, e₀, e₂]
  have hf₀_ne : fderiv ℝ witnessObj 0 ≠ 0 := fun h ↦ by
    have happ := congrArg (fun φ : StrongDual ℝ ℓ^2(ℕ, ℝ) ↦ φ (lpTwoStdBasis 0))
      (hf₀_fderiv.fderiv.symm.trans h)
    simp [lpTwoStdBasis.ortho] at happ
  have hG_fderiv0 : fderiv ℝ witnessG 0 = evenProjCLM := by
    let e₀ := lpTwoStdBasis.coord 0
    have hfun : witnessG = fun x : ℓ^2(ℕ, ℝ) ↦
        evenProjCLM x + (e₀ x * e₀ x) • lpTwoStdBasis 0 + (‖x‖ ^ 2 - 1) • oddDecayVec := by
      ext x i; simp [witnessG, e₀, lpTwoStdBasis_coord_apply, sq]
    rw [hfun]
    have hquad := ((e₀.hasFDerivAt (x := 0)).mul (e₀.hasFDerivAt (x := 0))).smul_const
      (lpTwoStdBasis 0)
    have hnorm := (((hasStrictFDerivAt_norm_sq (0 : ℓ^2(ℕ, ℝ))).hasFDerivAt).sub_const 1).smul_const
      oddDecayVec
    have hall : HasFDerivAt
        (fun x : ℓ^2(ℕ, ℝ) ↦ evenProjCLM x + (e₀ x * e₀ x) • lpTwoStdBasis 0 +
          (‖x‖ ^ 2 - 1) • oddDecayVec)
        (evenProjCLM + (e₀ 0 • e₀ + e₀ 0 • e₀).smulRight (lpTwoStdBasis 0) +
          ((2 : ℕ) • innerSL ℝ (0 : ℓ^2(ℕ, ℝ))).smulRight oddDecayVec) 0 :=
      (evenProjCLM.hasFDerivAt (x := 0)).add hquad |>.add hnorm
    rw [hall.fderiv]
    ext v i
    have he₀0 : e₀ (0 : ℓ^2(ℕ, ℝ)) = 0 := map_zero e₀
    simp [he₀0]
  have hker_inf : (LinearMap.ker (fderiv ℝ witnessG 0).toLinearMap : Set ℓ^2(ℕ, ℝ)).Infinite := by
    rw [hG_fderiv0]
    refine Set.infinite_of_injective_forall_mem (f := fun m : ℕ ↦ lpTwoStdBasis (2 * m + 1))
      (fun m₁ m₂ h ↦ ?_) (fun m ↦ ?_)
    · by_contra hne
      have hne' : 2 * m₁ + 1 ≠ 2 * m₂ + 1 := by omega
      have heval := congrArg (fun v : ℓ^2(ℕ, ℝ) ↦ v (2 * m₁ + 1)) h
      simp [lpTwoStdBasis_apply, lp.single_apply, Pi.single_eq_of_ne hne'] at heval
    · change evenProjCLM (lpTwoStdBasis (2 * m + 1)) = 0
      ext k
      rw [evenProjCLM_apply, lp.coeFn_zero, Pi.zero_apply]
      split_ifs with hev
      · have hne : k ≠ 2 * m + 1 := by rintro rfl; exact (Nat.not_even_bit1 m) hev
        rw [lpTwoStdBasis_apply, lp.single_apply, Pi.single_eq_of_ne hne]
      · rfl
  have h0_feas : (0 : ℓ^2(ℕ, ℝ)) ∈ feasibleSet lpTwoStdBasis I₀ I₁ witnessG := by
    rw [mem_feasibleSet_iff, mem_basisCone_iff_of_union_eq_univ hUnion]
    refine ⟨fun i ⟨hev, hge⟩ ↦ ?_, fun i hi₁ ↦ ?_⟩
    · have hi0 : i ≠ 0 := by omega
      have hno : ¬ Odd i := Nat.not_odd_iff_even.mpr hev
      rw [lpTwoStdBasis_coord_apply, witnessG_apply, ite_true_eq hev, ite_false_eq hi0,
        ite_false_eq hno]
      simp
    · rw [lpTwoStdBasis_coord_apply, witnessG_apply]
      rcases hi₁ with rfl | (hodd : Odd i)
      · simp
      · have hne : ¬ Even i := Nat.not_even_iff_odd.mpr hodd
        have hi0 : i ≠ 0 := by rintro rfl; exact hne even_zero_nat
        rw [ite_false_eq hne, ite_false_eq hi0, ite_true_eq hodd]
        simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_sub,
          neg_one_mul, zero_add, Left.neg_nonpos_iff]
        positivity
  have hmin : IsLocalMinOn witnessObj (feasibleSet lpTwoStdBasis I₀ I₁ witnessG) 0 := by
    rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff]
    filter_upwards [Metric.ball_mem_nhds (0 : ℓ^2(ℕ, ℝ)) (by norm_num : (0 : ℝ) < 1 / 2)]
      with x hx_ball hx_feas
    rw [Metric.mem_ball, dist_zero_right] at hx_ball
    obtain ⟨h0_eq, h1_le⟩ :=
      (mem_basisCone_iff_of_union_eq_univ hUnion).mp (mem_feasibleSet_iff.mp hx_feas)
    have hx2 : x 2 = 0 := by
      have h2 := h0_eq 2 ⟨⟨1, rfl⟩, le_rfl⟩
      have hev2 : Even 2 := ⟨1, rfl⟩
      have hno2 : ¬ Odd 2 := Nat.not_odd_iff_even.mpr hev2
      rw [lpTwoStdBasis_coord_apply, witnessG_apply, ite_true_eq hev2,
        ite_false_eq (by decide : (2 : ℕ) ≠ 0), ite_false_eq hno2] at h2
      linarith
    have hx0_le : x 0 ≤ 0 := by
      have h0 := h1_le 0 (Or.inl rfl)
      rw [lpTwoStdBasis_coord_apply, witnessG_apply, ite_true_eq even_zero_nat,
        ite_true_eq rfl, ite_false_eq Nat.not_odd_zero, add_zero] at h0
      have habs : |x 0| < 1 / 2 :=
        (lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) x 0).trans_lt hx_ball
      have hpos : 0 < 1 + x 0 := by linarith [(abs_lt.mp habs).1]
      nlinarith
    have hobj0 : witnessObj 0 = 0 := by simp [witnessObj]
    rw [hobj0]
    change (0 : ℝ) ≤ -x 0 + x 2 + (x 1) ^ 2
    have hsq : 0 ≤ (x 1) ^ 2 := sq_nonneg (x 1)
    linarith
  have hact_eq : activeIndices I₁ (coordConstraint lpTwoStdBasis witnessG) 0 = {0} := by
    ext i
    rw [mem_activeIndices_iff, mem_singleton_iff]
    refine ⟨fun ⟨hi₁, hi0⟩ ↦ ?_, fun h ↦ ?_⟩
    · rcases hi₁ with rfl | (hodd : Odd i)
      · rfl
      · exfalso
        have hne : ¬ Even i := Nat.not_even_iff_odd.mpr hodd
        have hne0 : i ≠ 0 := by rintro rfl; exact hne even_zero_nat
        rw [coordConstraint_apply, lpTwoStdBasis_coord_apply, witnessG_apply,
          ite_false_eq hne, ite_false_eq hne0, ite_true_eq hodd] at hi0
        simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_sub,
          neg_one_mul, zero_add, neg_eq_zero] at hi0
        exact (pow_ne_zero (i + 1) (by norm_num : (2 : ℝ)⁻¹ ≠ 0)) hi0
    · subst h
      refine ⟨Or.inl rfl, ?_⟩
      rw [coordConstraint_apply, lpTwoStdBasis_coord_apply, witnessG_apply]
      simp
  have hunion_act :
      I₀ ∪ activeIndices I₁ (coordConstraint lpTwoStdBasis witnessG) 0 = {i : ℕ | Even i} := by
    rw [hact_eq]
    ext i
    simp only [I₀, mem_union, mem_ofPred_eq, mem_singleton_iff]
    refine ⟨fun h ↦ h.elim (fun h0 ↦ h0.1) (fun h0 ↦ h0 ▸ even_zero_nat), fun hev ↦ ?_⟩
    rcases eq_or_ne i 0 with rfl | hi0
    · exact Or.inr rfl
    · rcases hev with ⟨k, rfl⟩
      exact Or.inl ⟨⟨k, rfl⟩, by omega⟩
  have hFull : HoldsCRCPlus lpTwoStdBasis (coordConstraint lpTwoStdBasis witnessG)
      (I₀ ∪ activeIndices I₁ (coordConstraint lpTwoStdBasis witnessG) 0) 0
      (Metric.ball 0 (1 / 4))
      (I₀ ∪ activeIndices I₁ (coordConstraint lpTwoStdBasis witnessG) 0) := by
    rw [hunion_act]
    exact holdsCRCPlus_witnessG_of_subset_even Subset.rfl
  have hRCRCQ : HoldsRCRCQPlus lpTwoStdBasis I₀ I₁ (coordConstraint lpTwoStdBasis witnessG) 0
      (Metric.ball 0 (1 / 4)) := by
    refine ⟨Metric.ball_mem_nhds 0 (by norm_num), fun J _ hJ_sub ↦ ?_⟩
    rw [hunion_act] at hJ_sub
    exact ⟨J, holdsCRCPlus_witnessG_of_subset_even hJ_sub⟩
  have hH1 : HoldsConditionH1 lpTwoStdBasis I₀ I₁ witnessG 0 := by
    rw [holdsConditionH1_iff]
    intro d hd r hr
    obtain ⟨hξ_lim, hsec_lim⟩ := witness_curve_tendsto (x₀ := (0 : ℓ^2(ℕ, ℝ))) (d := d) hr
    have hnorm_lt : ∀ᶠ t : ℝ in 𝓝[>] 0, ‖(0 : ℓ^2(ℕ, ℝ)) + t • d + r t‖ < 1 :=
      (continuous_norm.tendsto 0 |>.comp hξ_lim).eventually
        (by rw [norm_zero]; exact Iio_mem_nhds zero_lt_one)
    have h0_ev : ∀ᶠ t : ℝ in 𝓝[>] 0,
        0 ∉ strictlyActiveIndices I₁ (coordConstraint lpTwoStdBasis witnessG) 0 d →
          coordConstraint lpTwoStdBasis witnessG 0 ((0 : ℓ^2(ℕ, ℝ)) + t • d + r t) ≤ 0 := by
      by_cases h0_sa : 0 ∈ strictlyActiveIndices I₁ (coordConstraint lpTwoStdBasis witnessG) 0 d
      · exact Filter.Eventually.of_forall fun _ hnot ↦ absurd h0_sa hnot
      · have h0_act : 0 ∈ activeIndices I₁ (coordConstraint lpTwoStdBasis witnessG) 0 := by
          rw [hact_eq]; exact mem_singleton 0
        have hdf_le : fderiv ℝ (coordConstraint lpTwoStdBasis witnessG 0) 0 d ≤ 0 :=
          (linearizedCone_subset h0_feas hG_diff0 hd).2 0 h0_act
        have hdf_ne : fderiv ℝ (coordConstraint lpTwoStdBasis witnessG 0) 0 d ≠ 0 :=
          fun hz ↦ h0_sa ⟨h0_act, hz⟩
        have hd0_neg : d 0 < 0 := by
          have hf0 := fderiv_coordConstraint_witnessG_even even_zero_nat 0
          have h00 : (0 : ℓ^2(ℕ, ℝ)) 0 = 0 := rfl
          rw [ite_true_eq rfl, h00, mul_zero, add_zero, one_smul] at hf0
          rw [hf0, lpTwoStdBasis_coord_apply] at hdf_le hdf_ne
          exact lt_of_le_of_ne hdf_le hdf_ne
        have hsec0 : Tendsto (fun t : ℝ ↦
            lpTwoStdBasis.coord 0 (t⁻¹ • ((0 : ℓ^2(ℕ, ℝ)) + t • d + r t - 0)))
            (𝓝[>] 0) (𝓝 (d 0)) := by
          have ht := ((lpTwoStdBasis.coord 0).continuous.tendsto d).comp hsec_lim
          rwa [lpTwoStdBasis_coord_apply] at ht
        filter_upwards [hsec0.eventually (Iio_mem_nhds hd0_neg), hnorm_lt, self_mem_nhdsWithin]
          with t ht_neg ht_norm (ht_pos : 0 < t) _
        let ξ := (0 : ℓ^2(ℕ, ℝ)) + t • d + r t
        rw [map_smul, smul_eq_mul, sub_zero, lpTwoStdBasis_coord_apply] at ht_neg
        have hξ0_neg : ξ 0 < 0 := by
          have hm := mul_neg_of_pos_of_neg ht_pos ht_neg
          rwa [← mul_assoc, mul_inv_cancel₀ ht_pos.ne', one_mul] at hm
        have habs : |ξ 0| < 1 :=
          (lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) ξ 0).trans_lt ht_norm
        have h1pos : 0 < 1 + ξ 0 := by linarith [(abs_lt.mp habs).1]
        rw [coordConstraint_apply, lpTwoStdBasis_coord_apply, witnessG_apply,
          ite_true_eq even_zero_nat, ite_true_eq rfl, ite_false_eq Nat.not_odd_zero, add_zero]
        nlinarith
    obtain ⟨ε₀, hε₀, hball⟩ := Metric.mem_nhdsWithin_iff.mp (hnorm_lt.and h0_ev)
    refine ⟨ε₀, hε₀, fun t ht i hi ↦ ?_⟩
    have hboth := hball ⟨by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]; exact ht.2, ht.1⟩
    rcases hi.1 with rfl | (hodd : Odd i)
    · exact hboth.2 hi.2
    · let ξ := (0 : ℓ^2(ℕ, ℝ)) + t • d + r t
      have hne : ¬ Even i := Nat.not_even_iff_odd.mpr hodd
      have hi0 : i ≠ 0 := by rintro rfl; exact hne even_zero_nat
      rw [coordConstraint_apply, lpTwoStdBasis_coord_apply, witnessG_apply,
        ite_false_eq hne, ite_false_eq hi0, ite_true_eq hodd, zero_add, zero_add]
      have hsq_lt : ‖ξ‖ ^ 2 - 1 < 0 := by nlinarith [hboth.1, norm_nonneg ξ]
      exact (mul_neg_of_neg_of_pos hsq_lt (pow_pos (by norm_num : (0 : ℝ) < 2⁻¹) (i + 1))).le
  have hG_C1 : ContDiffOn ℝ 1 witnessG Set.univ :=
    (hG_smooth.of_le (by exact_mod_cast le_top)).contDiffOn
  have hAbadie : HoldsAbadieCQ lpTwoStdBasis I₀ I₁ witnessG 0 :=
    (theorem_tangent_cone_of_union_eq_univ SchauderBasis.isBesselian_lp_two
      SchauderBasis.isHilbertian_lp_two hUnion hG_C1 isOpen_univ (mem_univ 0) h0_feas hRCRCQ hH1).1
  have hwClosed :=
    weakStarClosure_multiplierCone_eq_of_isBesselian_of_union_eq_univ
      SchauderBasis.isBesselian_lp_two hDisj hUnion h0_feas hG_diff0 hFull
  obtain ⟨lam, hlam⟩ :=
    exists_lagrangeMultiplier_of_holdsRCRCQPlus_of_union_eq_univ
      SchauderBasis.isBesselian_lp_two SchauderBasis.isHilbertian_lp_two hUnion
      hG_C1 isOpen_univ (mem_univ 0) h0_feas hmin hf₀_diff0 hRCRCQ hH1 hwClosed
  have hlam_ne : lam ≠ 0 := by
    rintro rfl
    have hstat := (isLagrangeMultiplier_iff_of_differentiableAt hf₀_diff0 hG_diff0).mp hlam
    rw [map_zero, add_zero] at hstat
    exact hf₀_ne hstat.2
  exact ⟨I₀, I₁, witnessG, witnessObj, hI₀_inf, hI₁_inf, hDisj, hUnion, hG_smooth, hf₀_smooth,
    hG_nonlin, hf₀_ne, hker_inf, h0_feas, hmin, hRCRCQ, hFull, hH1, hAbadie, hwClosed,
    ⟨lam, hlam_ne, hlam⟩⟩

end InfiniteLpTwoWitness

end

end Papers.arxiv_2112_07460
