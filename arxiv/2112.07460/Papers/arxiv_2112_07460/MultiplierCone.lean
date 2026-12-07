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

public import PaperLib.Optimization.VariationalAnalysis.HilbertClarke
public import PaperLib.Optimization.VariationalAnalysis.TangentConeCalculus
public import PaperLib.Optimization.VariationalAnalysis.WeakStarCone
public import Papers.arxiv_2112_07460.ComplementedKernels
public import Papers.arxiv_2112_07460.TangentLinearized

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Normal Cone Representation, Weak\*-Closedness of `ℳ(x₀, 0)`, and Abadie Multipliers (§8)

This module formalizes the Hilbert-codomain normal-cone calculus, Proposition 8.3 (both the exact
closed-algebraic-span statement from the paper and the infinite-dimensional Besselian strengthening
that drops closedness of the algebraic span), Hilbert polar duality between the Bouligand tangent
cone and convex normal cone of `basisCone`, and Lagrange multiplier existence under `HoldsAbadieCQ`
from Section 8 of Bednarczuk–Leśniewski–Rutkowski (`arXiv:2112.07460v5`):

1. **Riesz dual basis vectors and Besselian Hilbert synthesis (§8, Eq. `\eqref{eq:suml}`)**:
   `hilbertDualBasisVec`, `hilbertAdjoint_fderiv_dualBasisVec`, and `besselianHilbertSynthesis`.
2. **Coordinate characterization of `N_K(y₀)` and adjoint series (§8, Eq. `\eqref{xz_rep1}`)**:
   `mem_convexNormalCone_basisCone_iff`, `hasSum_hilbertAdjoint_fderiv`,
   `hasSum_hilbertAdjoint_fderiv_active`, `hilbertAdjoint_fderiv_eq_zero_of_mem_jointKernel`, and
   `hilbertAdjoint_fderiv_dualBasisVec_active`.
3. **Proposition 8.3 (weak\*-closedness of `multiplierCone`)**:
   `isClosed_preimage_toStrongDual_iff_weakStarClosure_eq`,
   `weakStarClosure_multiplierCone_eq_of_isClosed_span`, and
   `weakStarClosure_multiplierCone_eq_of_isBesselian` (along with `I₀ ∪ I₁ = Set.univ` wrappers).
4. **Hilbert polar duality and Abadie multiplier theorem (Prop. 5.6 of Bednarczuk et al. 2020)**:
   `mem_posTangentConeAt_basisCone_iff_forall_normalCone`,
   `fderiv_nonneg_of_isLocalMinOn_posTangentConeAt`,
   `exists_lagrangeMultiplier_of_holdsAbadieCQ`, and `isKKTPoint_of_holdsAbadieCQ`.

## Main declarations

- `Papers.«arxiv-2112.07460».hilbertDualBasisVec`,
  `Papers.«arxiv-2112.07460».hilbertAdjoint_fderiv_dualBasisVec`,
  `Papers.«arxiv-2112.07460».besselianHilbertSynthesis`.
- `Papers.«arxiv-2112.07460».mem_convexNormalCone_basisCone_iff`,
  `Papers.«arxiv-2112.07460».hasSum_hilbertAdjoint_fderiv`,
  `Papers.«arxiv-2112.07460».hilbertAdjoint_fderiv_eq_zero_of_mem_jointKernel`,
  `Papers.«arxiv-2112.07460».hilbertAdjoint_fderiv_dualBasisVec_active`.
- `Papers.«arxiv-2112.07460».weakStarClosure_multiplierCone_eq_of_isClosed_span`,
  `Papers.«arxiv-2112.07460».weakStarClosure_multiplierCone_eq_of_isBesselian`.
- `Papers.«arxiv-2112.07460».mem_posTangentConeAt_basisCone_iff_forall_normalCone`,
  `Papers.«arxiv-2112.07460».exists_lagrangeMultiplier_of_holdsAbadieCQ`,
  `Papers.«arxiv-2112.07460».isKKTPoint_of_holdsAbadieCQ`.

## Source correspondence

Anchored to `atricle_arxiv.tex` (`arXiv:2112.07460v5`):
- Eq. `\eqref{eq:suml}` (L2545–2548): `hilbertDualBasisVec`, `hilbertAdjoint_fderiv_dualBasisVec`.
- Normal cone formula (L2552–2595) & Eq. `\eqref{xz_rep1}` (L2611–2636):
  `mem_convexNormalCone_basisCone_iff`, `hasSum_hilbertAdjoint_fderiv`,
  `hasSum_hilbertAdjoint_fderiv_active`.
- Proposition 8.3 (L2525–2713): `weakStarClosure_multiplierCone_eq_of_isClosed_span`,
  `weakStarClosure_multiplierCone_eq_of_isBesselian`.
- Cited Proposition 5.6 of `MR4159570` in §8 (L2716, L2730):
  `mem_posTangentConeAt_basisCone_iff_forall_normalCone`,
  `exists_lagrangeMultiplier_of_holdsAbadieCQ`, `isKKTPoint_of_holdsAbadieCQ`.

-/

public section

namespace Papers.arxiv_2112_07460

noncomputable section

open Filter Function Set Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology lp

/-! ### 1. Riesz Dual Basis Vectors and Besselian Hilbert Synthesis (§8, Eq. `\eqref{eq:suml}`) -/

section RieszDualAndSynthesis

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Riesz representative `b_i* ∈ F` of the `i`-th biorthogonal coordinate functional `b.coord i`
of a Schauder basis `b` in a real Hilbert space `F`. -/
def hilbertDualBasisVec (b : SchauderBasis ℝ F) (i : ℕ) : F :=
  (InnerProductSpace.toDual ℝ F).symm (b.coord i)

/-- Definitional unfolding of `hilbertDualBasisVec`. -/
theorem hilbertDualBasisVec_def (b : SchauderBasis ℝ F) (i : ℕ) :
    hilbertDualBasisVec b i = (InnerProductSpace.toDual ℝ F).symm (b.coord i) := by
  rw [hilbertDualBasisVec]

@[simp]
theorem inner_hilbertDualBasisVec_left (b : SchauderBasis ℝ F) (i : ℕ) (y : F) :
    ⟪hilbertDualBasisVec b i, y⟫_ℝ = b.coord i y := by
  rw [← InnerProductSpace.toDual_apply_apply, hilbertDualBasisVec_def,
    LinearIsometryEquiv.apply_symm_apply]

@[simp]
theorem inner_hilbertDualBasisVec_right (b : SchauderBasis ℝ F) (y : F) (i : ℕ) :
    ⟪y, hilbertDualBasisVec b i⟫_ℝ = b.coord i y := by
  rw [real_inner_comm, inner_hilbertDualBasisVec_left]

/-- Biorthogonality `⟪b_i*, b_j⟫_ℝ = δ_{ij}` between `hilbertDualBasisVec b i` and `b j`. -/
theorem inner_hilbertDualBasisVec_basis (b : SchauderBasis ℝ F) (i j : ℕ) :
    ⟪hilbertDualBasisVec b i, b j⟫_ℝ = if i = j then 1 else 0 := by
  rw [inner_hilbertDualBasisVec_left]
  simp [b.ortho, Pi.single_apply]

/-- Adjoint identity `DG(x₀)*(b_l*) = Dg_l(x₀)` whenever `G : E → F` is Fréchet differentiable at
`x₀`. -/
theorem hilbertAdjoint_fderiv_dualBasisVec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : SchauderBasis ℝ F) {G : E → F} {x₀ : E}
    (hG : DifferentiableAt ℝ G x₀) (l : ℕ) :
    hilbertAdjoint (fderiv ℝ G x₀) (hilbertDualBasisVec b l) =
      fderiv ℝ (coordConstraint b G l) x₀ := by
  ext x
  simp [fderiv_coordConstraint_apply b l hG x]

/-- Continuous linear Hilbertian dual-synthesis operator `ℓ^2(ℕ, ℝ) →L[ℝ] F` associated to a
Besselian Schauder basis `b` of a real Hilbert space `F`, defined as the Hilbert adjoint of
`hB.analysisCLM : F →L[ℝ] ℓ^2(ℕ, ℝ)` so that `⟪besselianHilbertSynthesis hB γ, b k⟫_ℝ = γ k`. -/
def besselianHilbertSynthesis {b : SchauderBasis ℝ F} (hB : b.IsBesselian) : ℓ^2(ℕ, ℝ) →L[ℝ] F :=
  (InnerProductSpace.toDual ℝ F).symm.toLinearIsometry.toContinuousLinearMap.comp
    ((ContinuousLinearMap.precomp ℝ hB.analysisCLM).comp
      (InnerProductSpace.toDual ℝ ℓ^2(ℕ, ℝ)).toLinearIsometry.toContinuousLinearMap)

/-- Definitional unfolding of `besselianHilbertSynthesis`. -/
theorem besselianHilbertSynthesis_def {b : SchauderBasis ℝ F} (hB : b.IsBesselian) :
    besselianHilbertSynthesis hB =
      (InnerProductSpace.toDual ℝ F).symm.toLinearIsometry.toContinuousLinearMap.comp
        ((ContinuousLinearMap.precomp ℝ hB.analysisCLM).comp
          (InnerProductSpace.toDual ℝ ℓ^2(ℕ, ℝ)).toLinearIsometry.toContinuousLinearMap) := by
  rw [besselianHilbertSynthesis]

@[simp]
theorem inner_besselianHilbertSynthesis_left {b : SchauderBasis ℝ F} (hB : b.IsBesselian)
    (γ : ℓ^2(ℕ, ℝ)) (y : F) :
    ⟪besselianHilbertSynthesis hB γ, y⟫_ℝ = ⟪γ, hB.analysisCLM y⟫_ℝ := by
  rw [← InnerProductSpace.toDual_apply_apply, besselianHilbertSynthesis_def]
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.apply_symm_apply,
    ContinuousLinearMap.precomp_apply, InnerProductSpace.toDual_apply_apply]

@[simp]
theorem inner_besselianHilbertSynthesis_right {b : SchauderBasis ℝ F} (hB : b.IsBesselian)
    (y : F) (γ : ℓ^2(ℕ, ℝ)) :
    ⟪y, besselianHilbertSynthesis hB γ⟫_ℝ = ⟪hB.analysisCLM y, γ⟫_ℝ := by
  rw [real_inner_comm, inner_besselianHilbertSynthesis_left, real_inner_comm]

/-- Biorthogonal coordinate evaluation `⟪besselianHilbertSynthesis hB γ, b k⟫_ℝ = γ k`. -/
theorem inner_besselianHilbertSynthesis_basis {b : SchauderBasis ℝ F} (hB : b.IsBesselian)
    (γ : ℓ^2(ℕ, ℝ)) (k : ℕ) :
    ⟪besselianHilbertSynthesis hB γ, b k⟫_ℝ = γ k := by
  have hsingle : hB.analysisCLM (b k) = lp.single (E := fun _ : ℕ ↦ ℝ) 2 k 1 := by
    ext n
    rw [SchauderBasis.IsBesselian.analysisCLM_apply, lp.single_apply]
    rcases eq_or_ne n k with rfl | hnk
    · simp [b.ortho]
    · simp [b.ortho, hnk]
  rw [inner_besselianHilbertSynthesis_left, hsingle, lp.inner_single_right]
  simp

end RieszDualAndSynthesis

/-! ### 2. Normal Cone Coordinate Characterization and Adjoint Series (§8, L2552–2636) -/

section NormalConeCharacterization

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

private lemma add_smul_basis_mem_basisCone {b : SchauderBasis ℝ F} {I₀ I₁ : Set ℕ}
    (hDisj : Disjoint I₀ I₁) {y₀ : F} (hy₀ : y₀ ∈ basisCone b I₀ I₁) {i : ℕ} (hi : i ∈ I₁)
    {c : ℝ} (hc : b.coord i y₀ + c ≤ 0) :
    y₀ + c • b i ∈ basisCone b I₀ I₁ := by
  have hi_not0 : i ∉ I₀ := Set.disjoint_right.mp hDisj hi
  obtain ⟨hy₀_out, hy₀_0, hy₀_1⟩ := mem_basisCone_iff_coord.mp hy₀
  refine mem_basisCone_iff_coord.mpr ⟨fun k hk ↦ ?_, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · have hki : k ≠ i := fun h ↦ hk (Or.inr (h ▸ hi))
    simp [hy₀_out k hk, b.ortho, hki]
  · have hki : k ≠ i := fun h ↦ hi_not0 (h ▸ hk)
    simp [hy₀_0 k hk, b.ortho, hki]
  · rcases eq_or_ne k i with rfl | hki
    · simpa [b.ortho] using hc
    · simp [b.ortho, hki, hy₀_1 k hk]

/-- Coordinate characterization of `VariationalAnalysis.convexNormalCone (basisCone b I₀ I₁) y₀`:
for disjoint index sets `I₀` and `I₁` and `y₀ ∈ basisCone b I₀ I₁`, a vector `lam ∈ F` belongs to
the convex normal cone at `y₀` if and only if `⟪lam, b i⟫_ℝ = 0` for every inactive inequality
index `i ∈ I₁ \ coneActiveIndices b I₁ y₀` and `0 ≤ ⟪lam, b i⟫_ℝ` for every active inequality
index `i ∈ coneActiveIndices b I₁ y₀`. -/
theorem mem_convexNormalCone_basisCone_iff {b : SchauderBasis ℝ F} {I₀ I₁ : Set ℕ}
    (hDisj : Disjoint I₀ I₁) {y₀ : F} (hy₀ : y₀ ∈ basisCone b I₀ I₁) {lam : F} :
    lam ∈ VariationalAnalysis.convexNormalCone (basisCone b I₀ I₁) y₀ ↔
      (∀ i ∈ I₁ \ coneActiveIndices b I₁ y₀, ⟪lam, b i⟫_ℝ = 0) ∧
      (∀ i ∈ coneActiveIndices b I₁ y₀, 0 ≤ ⟪lam, b i⟫_ℝ) := by
  rw [VariationalAnalysis.mem_convexNormalCone_iff]
  constructor
  · rintro ⟨-, hlam⟩
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · obtain ⟨hi₁, hi_not_act⟩ := hi
      have hi_ne : b.coord i y₀ ≠ 0 := fun h0 ↦
        hi_not_act (mem_coneActiveIndices_iff.mpr ⟨hi₁, h0⟩)
      have hi_neg : b.coord i y₀ < 0 :=
        lt_of_le_of_ne ((mem_basisCone_iff.mp hy₀).2.2 i hi₁) hi_ne
      have h1 := hlam (y₀ + (-b.coord i y₀) • b i)
        (add_smul_basis_mem_basisCone hDisj hy₀ hi₁ (by linarith))
      rw [add_sub_cancel_left, inner_smul_right] at h1
      have hle : ⟪lam, b i⟫_ℝ ≤ 0 := nonpos_of_mul_nonpos_right h1 (neg_pos.mpr hi_neg)
      have h2 := hlam (y₀ + b.coord i y₀ • b i)
        (add_smul_basis_mem_basisCone hDisj hy₀ hi₁ (by linarith))
      rw [add_sub_cancel_left, inner_smul_right] at h2
      have hge : 0 ≤ ⟪lam, b i⟫_ℝ := nonneg_of_mul_nonpos_right h2 hi_neg
      exact le_antisymm hle hge
    · obtain ⟨hi₁, hi0⟩ := mem_coneActiveIndices_iff.mp hi
      have h1 := hlam (y₀ + (-1 : ℝ) • b i)
        (add_smul_basis_mem_basisCone hDisj hy₀ hi₁ (by linarith))
      rw [add_sub_cancel_left, inner_smul_right] at h1
      linarith
  · rintro ⟨hinact, hact⟩
    refine ⟨hy₀, fun y hy ↦ ?_⟩
    obtain ⟨hy_out, hy_0, hy_1⟩ := mem_basisCone_iff_coord.mp hy
    obtain ⟨hy₀_out, hy₀_0, -⟩ := mem_basisCone_iff_coord.mp hy₀
    have hsum : HasSum (fun i : ℕ ↦ (b.coord i y - b.coord i y₀) * ⟪lam, b i⟫_ℝ)
        ⟪lam, y - y₀⟫_ℝ (SummationFilter.conditional ℕ) := by
      refine ((innerSL ℝ lam).hasSum (b.expansion (y - y₀))).congr_fun fun i ↦ ?_
      simp [map_sub]
    have hterm_le : ∀ i : ℕ, (b.coord i y - b.coord i y₀) * ⟪lam, b i⟫_ℝ ≤ 0 := fun i ↦ by
      by_cases hi₀ : i ∈ I₀
      · simp [hy_0 i hi₀, hy₀_0 i hi₀]
      · by_cases hi₁ : i ∈ I₁
        · by_cases h0 : b.coord i y₀ = 0
          · rw [h0, sub_zero]
            exact mul_nonpos_of_nonpos_of_nonneg (hy_1 i hi₁)
              (hact i (mem_coneActiveIndices_iff.mpr ⟨hi₁, h0⟩))
          · have hnot_act : i ∉ coneActiveIndices b I₁ y₀ := fun ha ↦
              h0 (mem_coneActiveIndices_iff.mp ha).2
            rw [hinact i ⟨hi₁, hnot_act⟩, mul_zero]
        · have hout : i ∉ I₀ ∪ I₁ := fun hu ↦ hu.elim hi₀ hi₁
          simp [hy_out i hout, hy₀_out i hout]
    rw [HasSum, SummationFilter.conditional_filter_eq_map_range, tendsto_map'_iff] at hsum
    exact le_of_tendsto' hsum fun N ↦ Finset.sum_nonpos fun i _ ↦ hterm_le i

section AdjointSeries

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Adjoint derivative series expansion: when `G` is Fréchet differentiable at `x₀`,
`(DG(x₀)* lam) x = ∑_{i ∈ ℕ} ⟪lam, b_i⟫_ℝ (Dg_i(x₀) x)` conditionally. -/
theorem hasSum_hilbertAdjoint_fderiv (b : SchauderBasis ℝ F) {G : E → F} {x₀ : E}
    (hG : DifferentiableAt ℝ G x₀) (lam : F) (x : E) :
    HasSum (fun i : ℕ ↦ ⟪lam, b i⟫_ℝ * fderiv ℝ (coordConstraint b G i) x₀ x)
      (hilbertAdjoint (fderiv ℝ G x₀) lam x) (SummationFilter.conditional ℕ) :=
  ((innerSL ℝ lam).hasSum (hasSum_fderiv_coordConstraint b hG x)).congr_fun fun i ↦ by
    simp [mul_comm]

/-- If `G` maps a neighborhood of `x₀` into `closedBasisSpan b J`, then `Dg_i(x₀) = 0` for all
`i ∉ J`. -/
theorem fderiv_coordConstraint_eq_zero_of_notMem {b : SchauderBasis ℝ F} {J : Set ℕ}
    {G : E → F} {x₀ : E} (hspan : ∀ᶠ x in 𝓝 x₀, G x ∈ closedBasisSpan b J)
    {i : ℕ} (hi : i ∉ J) :
    fderiv ℝ (coordConstraint b G i) x₀ = 0 := by
  have hev : coordConstraint b G i =ᶠ[𝓝 x₀] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hspan] with x hx
    exact (mem_closedBasisSpan_iff b J (G x)).mp hx i hi
  exact ((hasFDerivAt_const (0 : ℝ) x₀).congr_of_eventuallyEq hev).fderiv

private lemma adjoint_term_eq_zero_of_notMem_active {b : SchauderBasis ℝ F} {I₀ I₁ : Set ℕ}
    (hDisj : Disjoint I₀ I₁) {G : E → F} {x₀ : E}
    (hx₀ : x₀ ∈ feasibleSet b I₀ I₁ G)
    (hspan : ∀ᶠ x in 𝓝 x₀, G x ∈ closedBasisSpan b (I₀ ∪ I₁))
    {lam : F} (hlam : lam ∈ VariationalAnalysis.convexNormalCone (basisCone b I₀ I₁) (G x₀))
    {i : ℕ} (hi : i ∉ I₀ ∪ activeIndices I₁ (coordConstraint b G) x₀) (x : E) :
    ⟪lam, b i⟫_ℝ * fderiv ℝ (coordConstraint b G i) x₀ x = 0 := by
  by_cases hi₁ : i ∈ I₁
  · have hi_not_act : i ∉ coneActiveIndices b I₁ (G x₀) := fun ha ↦
      hi (Or.inr (activeIndices_coordConstraint b I₁ G x₀ ▸ ha))
    rw [((mem_convexNormalCone_basisCone_iff hDisj hx₀).mp hlam).1 i ⟨hi₁, hi_not_act⟩, zero_mul]
  · have hout : i ∉ I₀ ∪ I₁ := fun hu ↦ hu.elim (fun hi₀ ↦ hi (Or.inl hi₀)) hi₁
    rw [fderiv_coordConstraint_eq_zero_of_notMem hspan hout, zero_apply, mul_zero]

/-- For `lam ∈ VariationalAnalysis.convexNormalCone (basisCone b I₀ I₁) (G x₀)`, the conditional
series for `(DG(x₀)* lam) x` restricts to `I₀ ∪ activeIndices I₁ (coordConstraint b G) x₀`. -/
theorem hasSum_hilbertAdjoint_fderiv_active {b : SchauderBasis ℝ F} {I₀ I₁ : Set ℕ}
    (hDisj : Disjoint I₀ I₁) {G : E → F} {x₀ : E}
    (hx₀ : x₀ ∈ feasibleSet b I₀ I₁ G) (hG : DifferentiableAt ℝ G x₀)
    (hspan : ∀ᶠ x in 𝓝 x₀, G x ∈ closedBasisSpan b (I₀ ∪ I₁))
    {lam : F} (hlam : lam ∈ VariationalAnalysis.convexNormalCone (basisCone b I₀ I₁) (G x₀))
    (x : E) :
    HasSum (fun i : ℕ ↦
        zeroExtend (I₀ ∪ activeIndices I₁ (coordConstraint b G) x₀)
          (fun j ↦ ⟪lam, b j.1⟫_ℝ * fderiv ℝ (coordConstraint b G j.1) x₀ x) i)
      (hilbertAdjoint (fderiv ℝ G x₀) lam x) (SummationFilter.conditional ℕ) := by
  refine (hasSum_hilbertAdjoint_fderiv b hG lam x).congr_fun fun i ↦ ?_
  by_cases hi : i ∈ I₀ ∪ activeIndices I₁ (coordConstraint b G) x₀
  · rw [zeroExtend_of_mem _ hi]
  · rw [zeroExtend_of_notMem _ hi, adjoint_term_eq_zero_of_notMem_active hDisj hx₀ hspan hlam hi]

/-- Every `DG(x₀)* lam` with `lam ∈ VariationalAnalysis.convexNormalCone (basisCone b I₀ I₁) (G x₀)`
vanishes on `jointKernel (fun i ↦ Dg_i(x₀)) (I₀ ∪ I(x₀))`. -/
theorem hilbertAdjoint_fderiv_eq_zero_of_mem_jointKernel {b : SchauderBasis ℝ F} {I₀ I₁ : Set ℕ}
    (hDisj : Disjoint I₀ I₁) {G : E → F} {x₀ : E}
    (hx₀ : x₀ ∈ feasibleSet b I₀ I₁ G) (hG : DifferentiableAt ℝ G x₀)
    (hspan : ∀ᶠ x in 𝓝 x₀, G x ∈ closedBasisSpan b (I₀ ∪ I₁))
    {lam : F} (hlam : lam ∈ VariationalAnalysis.convexNormalCone (basisCone b I₀ I₁) (G x₀))
    {x : E} (hx : x ∈ jointKernel (fun i ↦ fderiv ℝ (coordConstraint b G i) x₀)
      (I₀ ∪ activeIndices I₁ (coordConstraint b G) x₀)) :
    hilbertAdjoint (fderiv ℝ G x₀) lam x = 0 := by
  have hsum := hasSum_hilbertAdjoint_fderiv b hG lam x
  have hzero : (fun i : ℕ ↦ ⟪lam, b i⟫_ℝ * fderiv ℝ (coordConstraint b G i) x₀ x) = 0 := by
    ext i
    by_cases hi : i ∈ I₀ ∪ activeIndices I₁ (coordConstraint b G) x₀
    · rw [mem_jointKernel_iff.mp hx i hi, mul_zero]; rfl
    · exact adjoint_term_eq_zero_of_notMem_active hDisj hx₀ hspan hlam hi x
  rw [hzero] at hsum
  exact hsum.unique (hasSum_zero (L := SummationFilter.conditional ℕ))

/-- Evaluating `DG(x₀)* lam` (`lam ∈ N_K(G(x₀))`) against the dual subset-basis vector
`dualBasisVec hB₀ hX₁ ι j.1` recovers the scalar coefficient `⟪lam, b j.1⟫_ℝ`. -/
theorem hilbertAdjoint_fderiv_dualBasisVec_active {b : SchauderBasis ℝ F} {I₀ I₁ : Set ℕ}
    (hDisj : Disjoint I₀ I₁) {G : E → F} {x₀ : E}
    (hx₀ : x₀ ∈ feasibleSet b I₀ I₁ G) (hG : DifferentiableAt ℝ G x₀)
    (hspan : ∀ᶠ x in 𝓝 x₀, G x ∈ closedBasisSpan b (I₀ ∪ I₁))
    (hB₀ : IsSubsetBasis (fun i ↦ fderiv ℝ (coordConstraint b G i) x₀)
      (I₀ ∪ activeIndices I₁ (coordConstraint b G) x₀)
      (derivSpan (coordConstraint b G) x₀ (I₀ ∪ activeIndices I₁ (coordConstraint b G) x₀)))
    {ι : StrongDual ℝ
      (derivSpan (coordConstraint b G) x₀ (I₀ ∪ activeIndices I₁ (coordConstraint b G) x₀)) →L[ℝ] E}
    (hι : IsDualSection
      (derivSpan (coordConstraint b G) x₀ (I₀ ∪ activeIndices I₁ (coordConstraint b G) x₀)) ι)
    {lam : F} (hlam : lam ∈ VariationalAnalysis.convexNormalCone (basisCone b I₀ I₁) (G x₀))
    (j : (I₀ ∪ activeIndices I₁ (coordConstraint b G) x₀ : Set ℕ)) :
    hilbertAdjoint (fderiv ℝ G x₀) lam
      (dualBasisVec hB₀
        (isClosed_derivSpan (coordConstraint b G) x₀
          (I₀ ∪ activeIndices I₁ (coordConstraint b G) x₀)) ι j.1) = ⟪lam, b j.1⟫_ℝ := by
  let J₁ : Set ℕ := I₀ ∪ activeIndices I₁ (coordConstraint b G) x₀
  let hX₁ := isClosed_derivSpan (coordConstraint b G) x₀ J₁
  let d_j : E := dualBasisVec hB₀ hX₁ ι j.1
  have hsum := hasSum_hilbertAdjoint_fderiv b hG lam d_j
  have hsingle : (fun i : ℕ ↦ ⟪lam, b i⟫_ℝ * fderiv ℝ (coordConstraint b G i) x₀ d_j) =
      Pi.single j.1 ⟪lam, b j.1⟫_ℝ := by
    ext i
    by_cases hi : i ∈ J₁
    · rw [apply_dualBasisVec hB₀ hX₁ hι ⟨i, hi⟩ j]
      rcases eq_or_ne i j.1 with rfl | hij
      · have heq : (⟨j.1, hi⟩ : J₁) = j := Subtype.ext rfl
        rw [ite_eq_left_iff.mpr fun h ↦ absurd heq h, mul_one, Pi.single_eq_same]
      · have hne : (⟨i, hi⟩ : J₁) ≠ j := fun h ↦ hij (congrArg Subtype.val h)
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, mul_zero, Pi.single_eq_of_ne hij]
    · rw [adjoint_term_eq_zero_of_notMem_active hDisj hx₀ hspan hlam hi d_j,
        Pi.single_eq_of_ne (by rintro rfl; exact hi j.2)]
  rw [hsingle] at hsum
  exact tendsto_nhds_unique hsum
    ((hasSum_pi_single j.1 ⟪lam, b j.1⟫_ℝ).mono_left SummationFilter.le_atTop)

end AdjointSeries

end NormalConeCharacterization

/-! ### 3. Proposition 8.3: Weak\*-Closedness of the Multiplier Cone `ℳ(x₀, 0)` (L2525–2713) -/

section WeakStarClosedMultiplierCone

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Weak\*-closedness of `S ⊆ StrongDual ℝ E` (via preimage in `WeakDual ℝ E`) is equivalent to
`VariationalAnalysis.weakStarClosure S = S`. -/
theorem isClosed_preimage_toStrongDual_iff_weakStarClosure_eq (S : Set (StrongDual ℝ E)) :
    IsClosed ((WeakDual.toStrongDual (𝕜 := ℝ) (E := E)) ⁻¹' S) ↔
      VariationalAnalysis.weakStarClosure S = S :=
  ⟨VariationalAnalysis.weakStarClosure_eq_self_of_isClosed, fun h ↦ by
    rw [← h]
    exact VariationalAnalysis.isClosed_preimage_toStrongDual_weakStarClosure S⟩

private lemma apply_eq_zero_of_mem_weakStarClosure {S : Set (StrongDual ℝ E)} {x : E}
    (hS : ∀ z ∈ S, z x = 0) {z₀ : StrongDual ℝ E}
    (hz₀ : z₀ ∈ VariationalAnalysis.weakStarClosure S) :
    z₀ x = 0 := by
  have hcl : IsClosed ((WeakDual.toStrongDual (𝕜 := ℝ) (E := E)) ⁻¹'
      {z : StrongDual ℝ E | z x = 0}) := isClosed_eq (WeakDual.eval_continuous x) continuous_const
  have hmem :=
    VariationalAnalysis.weakStarClosure_mono (S₂ := {z : StrongDual ℝ E | z x = 0}) hS hz₀
  rwa [VariationalAnalysis.weakStarClosure_eq_self_of_isClosed hcl] at hmem

private lemma apply_nonneg_of_mem_weakStarClosure {S : Set (StrongDual ℝ E)} {x : E}
    (hS : ∀ z ∈ S, 0 ≤ z x) {z₀ : StrongDual ℝ E}
    (hz₀ : z₀ ∈ VariationalAnalysis.weakStarClosure S) :
    0 ≤ z₀ x := by
  have hcl : IsClosed ((WeakDual.toStrongDual (𝕜 := ℝ) (E := E)) ⁻¹'
      {z : StrongDual ℝ E | 0 ≤ z x}) := isClosed_le continuous_const (WeakDual.eval_continuous x)
  have hmem :=
    VariationalAnalysis.weakStarClosure_mono (S₂ := {z : StrongDual ℝ E | 0 ≤ z x}) hS hz₀
  rwa [VariationalAnalysis.weakStarClosure_eq_self_of_isClosed hcl] at hmem

private lemma mem_derivSpan_and_active_nonneg_of_mem_weakStarClosure
    {b : SchauderBasis ℝ F} {I₀ I₁ : Set ℕ} (hDisj : Disjoint I₀ I₁)
    {G : E → F} {x₀ : E} {V : Set E}
    (hx₀ : x₀ ∈ feasibleSet b I₀ I₁ G) (hG : DifferentiableAt ℝ G x₀)
    (hspan : ∀ᶠ x in 𝓝 x₀, G x ∈ closedBasisSpan b (I₀ ∪ I₁))
    (hCRCPlus : HoldsCRCPlus b (coordConstraint b G)
      (I₀ ∪ activeIndices I₁ (coordConstraint b G) x₀) x₀ V
      (I₀ ∪ activeIndices I₁ (coordConstraint b G) x₀))
    (hB₀ : IsSubsetBasis (fun i ↦ fderiv ℝ (coordConstraint b G i) x₀)
      (I₀ ∪ activeIndices I₁ (coordConstraint b G) x₀)
      (derivSpan (coordConstraint b G) x₀ (I₀ ∪ activeIndices I₁ (coordConstraint b G) x₀)))
    {ι : StrongDual ℝ
      (derivSpan (coordConstraint b G) x₀ (I₀ ∪ activeIndices I₁ (coordConstraint b G) x₀)) →L[ℝ] E}
    (hι : IsDualSection
      (derivSpan (coordConstraint b G) x₀ (I₀ ∪ activeIndices I₁ (coordConstraint b G) x₀)) ι)
    {z₀ : StrongDual ℝ E}
    (hz₀ : z₀ ∈ VariationalAnalysis.weakStarClosure (multiplierCone b I₀ I₁ G x₀)) :
    z₀ ∈ derivSpan (coordConstraint b G) x₀ (I₀ ∪ activeIndices I₁ (coordConstraint b G) x₀) ∧
      ∀ j : (I₀ ∪ activeIndices I₁ (coordConstraint b G) x₀ : Set ℕ),
        j.1 ∈ activeIndices I₁ (coordConstraint b G) x₀ →
        0 ≤ z₀ (dualBasisVec hB₀
          (isClosed_derivSpan (coordConstraint b G) x₀
            (I₀ ∪ activeIndices I₁ (coordConstraint b G) x₀)) ι j.1) := by
  refine ⟨(hCRCPlus.mem_closedFamilySpan_iff_forall_jointKernel_eq_zero z₀).mpr fun v hv ↦ ?_,
    fun j hj ↦ ?_⟩
  · refine apply_eq_zero_of_mem_weakStarClosure (fun z hz ↦ ?_) hz₀
    rcases mem_multiplierCone_iff.mp hz with ⟨lam, hlam, rfl⟩
    exact hilbertAdjoint_fderiv_eq_zero_of_mem_jointKernel hDisj hx₀ hG hspan hlam hv
  · refine apply_nonneg_of_mem_weakStarClosure (fun z hz ↦ ?_) hz₀
    rcases mem_multiplierCone_iff.mp hz with ⟨lam, hlam, rfl⟩
    rw [hilbertAdjoint_fderiv_dualBasisVec_active hDisj hx₀ hG hspan hB₀ hι hlam j]
    exact ((mem_convexNormalCone_basisCone_iff hDisj hx₀).mp hlam).2 j.1
      (activeIndices_coordConstraint b I₁ G x₀ ▸ hj)

section CompleteCodomain

variable [CompleteSpace F]

/-- Weak\*-closedness of `multiplierCone b I₀ I₁ G x₀` under closed algebraic derivative span:
if `x₀ ∈ feasibleSet b I₀ I₁ G`, `HoldsCRCPlus` holds for `(g_i)_{i ∈ I₀ ∪ I(x₀)}` at `x₀` with
`J₂ = I₀ ∪ I(x₀)`, and the algebraic linear span `span {Dg_i(x₀) | i ∈ I₀ ∪ I(x₀)}` is closed in
`StrongDual ℝ E`, then `VariationalAnalysis.weakStarClosure (multiplierCone b I₀ I₁ G x₀)` equals
`multiplierCone b I₀ I₁ G x₀` without requiring `b.IsBesselian`. -/
theorem weakStarClosure_multiplierCone_eq_of_isClosed_span
    {b : SchauderBasis ℝ F} {I₀ I₁ : Set ℕ} (hDisj : Disjoint I₀ I₁)
    {G : E → F} {x₀ : E} {V : Set E}
    (hx₀ : x₀ ∈ feasibleSet b I₀ I₁ G) (hG : DifferentiableAt ℝ G x₀)
    (hspan : ∀ᶠ x in 𝓝 x₀, G x ∈ closedBasisSpan b (I₀ ∪ I₁))
    (hCRCPlus : HoldsCRCPlus b (coordConstraint b G)
      (I₀ ∪ activeIndices I₁ (coordConstraint b G) x₀) x₀ V
      (I₀ ∪ activeIndices I₁ (coordConstraint b G) x₀))
    (hClosedSpan : IsClosed ((Submodule.span ℝ
      ((fun i ↦ fderiv ℝ (coordConstraint b G i) x₀) ''
        (I₀ ∪ activeIndices I₁ (coordConstraint b G) x₀))) : Set (StrongDual ℝ E))) :
    VariationalAnalysis.weakStarClosure (multiplierCone b I₀ I₁ G x₀) =
      multiplierCone b I₀ I₁ G x₀ := by
  refine Subset.antisymm (fun z₀ hz₀ ↦ ?_) VariationalAnalysis.subset_weakStarClosure
  let J₁ : Set ℕ := I₀ ∪ activeIndices I₁ (coordConstraint b G) x₀
  let w₀ : ℕ → StrongDual ℝ E := fun i ↦ fderiv ℝ (coordConstraint b G i) x₀
  let hX₁ := isClosed_derivSpan (coordConstraint b G) x₀ J₁
  have ⟨_, _, ⟨hB₀, _, _, _⟩, ⟨ι, hι⟩⟩ := hCRCPlus
  obtain ⟨hz₀_mem, hnonneg⟩ :=
    mem_derivSpan_and_active_nonneg_of_mem_weakStarClosure hDisj hx₀ hG hspan hCRCPlus hB₀ hι hz₀
  have hz₀_alg : z₀ ∈ Submodule.span ℝ (w₀ '' J₁) := by
    change z₀ ∈ (Submodule.span ℝ (w₀ '' J₁)).topologicalClosure at hz₀_mem
    rwa [hClosedSpan.submodule_topologicalClosure_eq] at hz₀_mem
  obtain ⟨t, ht_sub, c, hc_sum⟩ := (Submodule.mem_span_image_iff_exists_fun ℝ).mp hz₀_alg
  have hc_eval : ∀ i : t, c i = z₀ (dualBasisVec hB₀ hX₁ ι i.1) := fun i ↦ by
    rw [← hc_sum, sum_apply, Finset.sum_eq_single i]
    · have hi_eq : (⟨i.1, ht_sub i.2⟩ : J₁) = ⟨i.1, ht_sub i.2⟩ := rfl
      rw [smul_apply, smul_eq_mul, apply_dualBasisVec hB₀ hX₁ hι ⟨i.1, ht_sub i.2⟩
        ⟨i.1, ht_sub i.2⟩, ite_eq_left_iff.mpr fun h ↦ absurd hi_eq h, mul_one]
    · intro m _ hmi
      have hne : (⟨m.1, ht_sub m.2⟩ : J₁) ≠ ⟨i.1, ht_sub i.2⟩ := fun h ↦
        hmi (Subtype.ext (congrArg (Subtype.val : J₁ → ℕ) h))
      rw [smul_apply, smul_eq_mul, apply_dualBasisVec hB₀ hX₁ hι ⟨m.1, ht_sub m.2⟩
        ⟨i.1, ht_sub i.2⟩, ite_eq_right_iff.mpr fun h ↦ absurd h hne, mul_zero]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ i))
  let y₀ : F := ∑ i : t, c i • hilbertDualBasisVec b i.1
  have hy₀_mem : y₀ ∈ VariationalAnalysis.convexNormalCone (basisCone b I₀ I₁) (G x₀) := by
    refine (mem_convexNormalCone_basisCone_iff hDisj hx₀).mpr ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
    · rw [sum_inner]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hik : i.1 ≠ k := fun h ↦ by
        have hkJ₁ : k ∈ J₁ := h ▸ ht_sub i.2
        exact hkJ₁.elim (fun hk₀ ↦ Set.disjoint_left.mp hDisj hk₀ hk.1)
          (fun hk_act ↦ hk.2 (activeIndices_coordConstraint b I₁ G x₀ ▸ hk_act))
      rw [real_inner_smul_left, inner_hilbertDualBasisVec_basis,
        ite_eq_right_iff.mpr fun h ↦ absurd h hik, mul_zero]
    · rw [sum_inner]
      by_cases hkt : k ∈ t
      · rw [Finset.sum_eq_single (⟨k, hkt⟩ : t)]
        · have hk_act : k ∈ activeIndices I₁ (coordConstraint b G) x₀ :=
            (activeIndices_coordConstraint b I₁ G x₀).symm ▸ hk
          rw [real_inner_smul_left, inner_hilbertDualBasisVec_basis,
            ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_one, hc_eval ⟨k, hkt⟩]
          exact hnonneg ⟨k, Or.inr hk_act⟩ hk_act
        · intro i _ hik
          have hne : i.1 ≠ k := fun h ↦ hik (Subtype.ext h)
          rw [real_inner_smul_left, inner_hilbertDualBasisVec_basis,
            ite_eq_right_iff.mpr fun h ↦ absurd h hne, mul_zero]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ (⟨k, hkt⟩ : t)))
      · refine le_of_eq (Finset.sum_eq_zero fun i _ ↦ ?_).symm
        have hik : i.1 ≠ k := fun h ↦ hkt (h ▸ i.2)
        rw [real_inner_smul_left, inner_hilbertDualBasisVec_basis,
          ite_eq_right_iff.mpr fun h ↦ absurd h hik, mul_zero]
  refine mem_multiplierCone_iff.mpr ⟨y₀, hy₀_mem, ?_⟩
  rw [← hc_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, hilbertAdjoint_fderiv_dualBasisVec b hG i.1]

/-- Specialization of `weakStarClosure_multiplierCone_eq_of_isClosed_span` when
`I₀ ∪ I₁ = Set.univ`. -/
theorem weakStarClosure_multiplierCone_eq_of_isClosed_span_of_union_eq_univ
    {b : SchauderBasis ℝ F} {I₀ I₁ : Set ℕ} (hDisj : Disjoint I₀ I₁) (hU : I₀ ∪ I₁ = Set.univ)
    {G : E → F} {x₀ : E} {V : Set E}
    (hx₀ : x₀ ∈ feasibleSet b I₀ I₁ G) (hG : DifferentiableAt ℝ G x₀)
    (hCRCPlus : HoldsCRCPlus b (coordConstraint b G)
      (I₀ ∪ activeIndices I₁ (coordConstraint b G) x₀) x₀ V
      (I₀ ∪ activeIndices I₁ (coordConstraint b G) x₀))
    (hClosedSpan : IsClosed ((Submodule.span ℝ
      ((fun i ↦ fderiv ℝ (coordConstraint b G i) x₀) ''
        (I₀ ∪ activeIndices I₁ (coordConstraint b G) x₀))) : Set (StrongDual ℝ E))) :
    VariationalAnalysis.weakStarClosure (multiplierCone b I₀ I₁ G x₀) =
      multiplierCone b I₀ I₁ G x₀ :=
  weakStarClosure_multiplierCone_eq_of_isClosed_span hDisj hx₀ hG
    (Eventually.of_forall fun _ ↦ by simp [hU]) hCRCPlus hClosedSpan

/-- Infinite-dimensional Besselian weak\*-closedness of `multiplierCone b I₀ I₁ G x₀`:
when `b : SchauderBasis ℝ F` is Besselian (`b.IsBesselian`), `HoldsCRCPlus` at `x₀` with
`J₂ = I₀ ∪ I(x₀)` implies `weakStarClosure (multiplierCone b I₀ I₁ G x₀) = multiplierCone ...`
without assuming closedness of the algebraic span `span {Dg_i(x₀) | i ∈ I₀ ∪ I(x₀)}`. -/
theorem weakStarClosure_multiplierCone_eq_of_isBesselian
    {b : SchauderBasis ℝ F} (hB : b.IsBesselian) {I₀ I₁ : Set ℕ} (hDisj : Disjoint I₀ I₁)
    {G : E → F} {x₀ : E} {V : Set E}
    (hx₀ : x₀ ∈ feasibleSet b I₀ I₁ G) (hG : DifferentiableAt ℝ G x₀)
    (hspan : ∀ᶠ x in 𝓝 x₀, G x ∈ closedBasisSpan b (I₀ ∪ I₁))
    (hCRCPlus : HoldsCRCPlus b (coordConstraint b G)
      (I₀ ∪ activeIndices I₁ (coordConstraint b G) x₀) x₀ V
      (I₀ ∪ activeIndices I₁ (coordConstraint b G) x₀)) :
    VariationalAnalysis.weakStarClosure (multiplierCone b I₀ I₁ G x₀) =
      multiplierCone b I₀ I₁ G x₀ := by
  refine Subset.antisymm (fun z₀ hz₀ ↦ ?_) VariationalAnalysis.subset_weakStarClosure
  let J₁ : Set ℕ := I₀ ∪ activeIndices I₁ (coordConstraint b G) x₀
  let X₁ := derivSpan (coordConstraint b G) x₀ J₁
  let hX₁ := isClosed_derivSpan (coordConstraint b G) x₀ J₁
  have ⟨_, _, ⟨hB₀, _, _, hBess⟩, ⟨ι, hι⟩⟩ := hCRCPlus
  obtain ⟨hz₀_mem, hnonneg⟩ :=
    mem_derivSpan_and_active_nonneg_of_mem_weakStarClosure hDisj hx₀ hG hspan hCRCPlus hB₀ hι hz₀
  have hcoord_eval : ∀ (u : X₁) (j : J₁),
      hB₀.coord hX₁ j u = (u : StrongDual ℝ E) (dualBasisVec hB₀ hX₁ ι j.1) := fun u j ↦ by
    rw [dualBasisVec_of_mem hB₀ hX₁ ι j.2]
    exact (hι (hB₀.coord hX₁ j) u).symm
  let β : lp (fun _ : J₁ ↦ ℝ) 2 := hBess.analysisCLM ⟨z₀, hz₀_mem⟩
  let γ : ℓ^2(ℕ, ℝ) := zeroExtendLpTwoIsometry J₁ β
  let y₀ : F := besselianHilbertSynthesis hB γ
  have hy₀_coord : ∀ k : ℕ, ⟪y₀, b k⟫_ℝ = zeroExtend J₁ β k := fun k ↦ by
    rw [inner_besselianHilbertSynthesis_basis hB γ k, zeroExtendLpTwoIsometry_apply]
  have hy₀_mem : y₀ ∈ VariationalAnalysis.convexNormalCone (basisCone b I₀ I₁) (G x₀) := by
    refine (mem_convexNormalCone_basisCone_iff hDisj hx₀).mpr ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
    · have hk_notJ₁ : k ∉ J₁ := fun hu ↦ hu.elim
        (fun hk₀ ↦ Set.disjoint_left.mp hDisj hk₀ hk.1)
        (fun hk_act ↦ hk.2 (activeIndices_coordConstraint b I₁ G x₀ ▸ hk_act))
      rw [hy₀_coord k, zeroExtend_of_notMem _ hk_notJ₁]
    · have hk_act : k ∈ activeIndices I₁ (coordConstraint b G) x₀ :=
        (activeIndices_coordConstraint b I₁ G x₀).symm ▸ hk
      have hkJ₁ : k ∈ J₁ := Or.inr hk_act
      rw [hy₀_coord k, zeroExtend_of_mem _ hkJ₁, IsSubsetBesselian.analysisCLM_apply,
        hcoord_eval ⟨z₀, hz₀_mem⟩ ⟨k, hkJ₁⟩]
      exact hnonneg ⟨k, hkJ₁⟩ hk_act
  let z' : StrongDual ℝ E := hilbertAdjoint (fderiv ℝ G x₀) y₀
  have hz'_mem : z' ∈ X₁ :=
    (hCRCPlus.mem_closedFamilySpan_iff_forall_jointKernel_eq_zero z').mpr fun v hv ↦
      hilbertAdjoint_fderiv_eq_zero_of_mem_jointKernel hDisj hx₀ hG hspan hy₀_mem hv
  have hcoord_eq : (fun j : J₁ ↦ hB₀.coord hX₁ j ⟨z', hz'_mem⟩) =
      fun j : J₁ ↦ hB₀.coord hX₁ j ⟨z₀, hz₀_mem⟩ := by
    ext j
    rw [hcoord_eval ⟨z', hz'_mem⟩ j,
      hilbertAdjoint_fderiv_dualBasisVec_active hDisj hx₀ hG hspan hB₀ hι hy₀_mem j,
      hy₀_coord j.1, zeroExtend_of_mem _ j.2, IsSubsetBesselian.analysisCLM_apply]
  have hz_eq : z' = z₀ := by
    have hexp' := hB₀.expansion hX₁ ⟨z', hz'_mem⟩
    rw [hcoord_eq] at hexp'
    exact hexp'.unique (hB₀.expansion hX₁ ⟨z₀, hz₀_mem⟩)
  exact mem_multiplierCone_iff.mpr ⟨y₀, hy₀_mem, hz_eq⟩

/-- Specialization of `weakStarClosure_multiplierCone_eq_of_isBesselian` when
`I₀ ∪ I₁ = Set.univ`. -/
theorem weakStarClosure_multiplierCone_eq_of_isBesselian_of_union_eq_univ
    {b : SchauderBasis ℝ F} (hB : b.IsBesselian) {I₀ I₁ : Set ℕ}
    (hDisj : Disjoint I₀ I₁) (hU : I₀ ∪ I₁ = Set.univ)
    {G : E → F} {x₀ : E} {V : Set E}
    (hx₀ : x₀ ∈ feasibleSet b I₀ I₁ G) (hG : DifferentiableAt ℝ G x₀)
    (hCRCPlus : HoldsCRCPlus b (coordConstraint b G)
      (I₀ ∪ activeIndices I₁ (coordConstraint b G) x₀) x₀ V
      (I₀ ∪ activeIndices I₁ (coordConstraint b G) x₀)) :
    VariationalAnalysis.weakStarClosure (multiplierCone b I₀ I₁ G x₀) =
      multiplierCone b I₀ I₁ G x₀ :=
  weakStarClosure_multiplierCone_eq_of_isBesselian hB hDisj hx₀ hG
    (Eventually.of_forall fun _ ↦ by simp [hU]) hCRCPlus

end CompleteCodomain

end WeakStarClosedMultiplierCone

/-! ### 4. Hilbert Polar Duality and Abadie Multiplier Theorem (§8, L2716 & L2730) -/

section AbadieMultiplierTheorem

/-- For `y₀ ∈ basisCone b I₀ I₁`, the Bouligand tangent cone of `basisCone b I₀ I₁` at `y₀`
is convex. -/
theorem convex_posTangentConeAt_basisCone {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {b : SchauderBasis ℝ F} {I₀ I₁ : Set ℕ} {y₀ : F} (hy₀ : y₀ ∈ basisCone b I₀ I₁) :
    Convex ℝ (posTangentConeAt (basisCone b I₀ I₁) y₀) := by
  rw [posTangentConeAt_basisCone_eq hy₀]
  rintro x ⟨hxS, hx0, hx1⟩ y ⟨hyS, hy0, hy1⟩ a c ha hc hac
  refine ⟨(closedBasisSpan b (I₀ ∪ I₁)).convex hxS hyS ha hc hac,
    fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · simp [hx0 i hi, hy0 i hi]
  · simp only [map_add, map_smul, smul_eq_mul]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (hx1 i hi))
      (mul_nonpos_of_nonneg_of_nonpos hc (hy1 i hi))

/-- Hilbert polar duality for `basisCone` (`T_K(y₀) = N_K(y₀)^∘`):
in a real Hilbert space `F`, for any `y₀ ∈ basisCone b I₀ I₁`, a vector `v ∈ F` belongs to
`posTangentConeAt (basisCone b I₀ I₁) y₀` if and only if `⟪lam, v⟫_ℝ ≤ 0` for every
`lam ∈ VariationalAnalysis.convexNormalCone (basisCone b I₀ I₁) y₀`. -/
theorem mem_posTangentConeAt_basisCone_iff_forall_normalCone
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {b : SchauderBasis ℝ F} {I₀ I₁ : Set ℕ} {y₀ : F} (hy₀ : y₀ ∈ basisCone b I₀ I₁) {v : F} :
    v ∈ posTangentConeAt (basisCone b I₀ I₁) y₀ ↔
      ∀ lam ∈ VariationalAnalysis.convexNormalCone (basisCone b I₀ I₁) y₀, ⟪lam, v⟫_ℝ ≤ 0 := by
  let K : Set F := basisCone b I₀ I₁
  let C : Set F := posTangentConeAt K y₀
  have hK_conv : Convex ℝ K := convex_basisCone b I₀ I₁
  have h0C : (0 : F) ∈ C := VariationalAnalysis.zero_mem_posTangentConeAt_of_mem hy₀
  have hC_ne : C.Nonempty := ⟨0, h0C⟩
  have hC_closed : IsClosed C := VariationalAnalysis.isClosed_posTangentConeAt K y₀
  have hC_conv : Convex ℝ C := convex_posTangentConeAt_basisCone hy₀
  constructor
  · intro hv lam hlam
    have hcone_eq : C = closure {w : F | ∃ t : ℝ, 0 ≤ t ∧ ∃ y ∈ K, w = t • (y - y₀)} :=
      VariationalAnalysis.posTangentConeAt_eq_closure_cone_of_convex hK_conv hy₀
    have hsub : {w : F | ∃ t : ℝ, 0 ≤ t ∧ ∃ y ∈ K, w = t • (y - y₀)} ⊆
        {w : F | ⟪lam, w⟫_ℝ ≤ 0} := by
      rintro _ ⟨t, ht, y, hy, rfl⟩
      rw [mem_ofPred_eq, inner_smul_right]
      exact mul_nonpos_of_nonneg_of_nonpos ht (hlam.2 y hy)
    exact closure_minimal hsub (isClosed_le (continuous_const.inner continuous_id) continuous_const)
      (hcone_eq ▸ hv)
  · intro hv
    by_contra hvC
    let p : F := Metric.nearestPointProj C v
    have hunp : v ∈ Metric.unpSet C := by
      rw [Metric.unpSet_eq_univ_of_isClosed_convex hC_ne hC_closed hC_conv]; trivial
    have hpC : p ∈ C := Metric.nearestPointProj_mem_of_mem_unpSet hunp
    let lam : F := v - p
    have hlam_ne : lam ≠ 0 := sub_ne_zero.mpr (ne_of_mem_of_not_mem hpC hvC).symm
    have hproj_norm : ∀ w ∈ C, ⟪lam, w - p⟫_ℝ ≤ 0 :=
      (VariationalAnalysis.sub_mem_convexNormalCone_of_nearestPointProj
        hC_ne hC_closed hC_conv v).2
    have hlp_ge : 0 ≤ ⟪lam, p⟫_ℝ := by
      have h0 := hproj_norm 0 h0C
      rw [zero_sub, inner_neg_right] at h0
      linarith
    have hlp_le : ⟪lam, p⟫_ℝ ≤ 0 := by
      have h2p : (2 : ℝ) • p ∈ C := VariationalAnalysis.smul_mem_posTangentConeAt hpC zero_le_two
      have h2 := hproj_norm ((2 : ℝ) • p) h2p
      rwa [two_smul ℝ p, add_sub_cancel_right] at h2
    have hlp0 : ⟪lam, p⟫_ℝ = 0 := le_antisymm hlp_le hlp_ge
    have hlam_mem : lam ∈ VariationalAnalysis.convexNormalCone K y₀ := by
      refine ⟨hy₀, fun y hy ↦ ?_⟩
      have hyxC : y - y₀ ∈ C :=
        VariationalAnalysis.sub_mem_posTangentConeAt_of_convex hK_conv hy₀ hy
      have h1 := hproj_norm (y - y₀) hyxC
      rw [inner_sub_right, hlp0, sub_zero] at h1
      exact h1
    have hlv_le : ⟪lam, v⟫_ℝ ≤ 0 := hv lam hlam_mem
    have hlv_pos : 0 < ⟪lam, v⟫_ℝ := by
      have hv_split : v = lam + p := (sub_add_cancel v p).symm
      rw [hv_split, inner_add_right, hlp0, add_zero, real_inner_self_eq_norm_sq]
      exact pow_pos (norm_pos_iff.mpr hlam_ne) 2
    linarith

section MultiplierConeOptimality

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- At any feasible point `x₀`, `0 ∈ multiplierCone b I₀ I₁ G x₀`. -/
theorem zero_mem_multiplierCone {b : SchauderBasis ℝ F} {I₀ I₁ : Set ℕ} {G : E → F} {x₀ : E}
    (hx₀ : x₀ ∈ feasibleSet b I₀ I₁ G) :
    (0 : StrongDual ℝ E) ∈ multiplierCone b I₀ I₁ G x₀ :=
  ⟨0, VariationalAnalysis.zero_mem_convexNormalCone hx₀, map_zero _⟩

/-- `multiplierCone b I₀ I₁ G x₀` is closed under nonnegative scalar multiplication. -/
theorem smul_mem_multiplierCone {b : SchauderBasis ℝ F} {I₀ I₁ : Set ℕ} {G : E → F} {x₀ : E}
    {c : ℝ} (hc : 0 ≤ c) {z : StrongDual ℝ E} (hz : z ∈ multiplierCone b I₀ I₁ G x₀) :
    c • z ∈ multiplierCone b I₀ I₁ G x₀ := by
  rcases hz with ⟨lam, hlam, rfl⟩
  exact ⟨c • lam, VariationalAnalysis.smul_mem_convexNormalCone hc hlam, map_smul _ c lam⟩

/-- `multiplierCone b I₀ I₁ G x₀` is closed under addition. -/
theorem add_mem_multiplierCone {b : SchauderBasis ℝ F} {I₀ I₁ : Set ℕ} {G : E → F} {x₀ : E}
    {z₁ z₂ : StrongDual ℝ E} (hz₁ : z₁ ∈ multiplierCone b I₀ I₁ G x₀)
    (hz₂ : z₂ ∈ multiplierCone b I₀ I₁ G x₀) :
    z₁ + z₂ ∈ multiplierCone b I₀ I₁ G x₀ := by
  rcases hz₁ with ⟨lam₁, hlam₁, rfl⟩
  rcases hz₂ with ⟨lam₂, hlam₂, rfl⟩
  exact ⟨lam₁ + lam₂, VariationalAnalysis.add_mem_convexNormalCone hlam₁ hlam₂, map_add _ _ _⟩

/-- `multiplierCone b I₀ I₁ G x₀` is convex in `StrongDual ℝ E`. -/
theorem convex_multiplierCone (b : SchauderBasis ℝ F) (I₀ I₁ : Set ℕ) (G : E → F) (x₀ : E) :
    Convex ℝ (multiplierCone b I₀ I₁ G x₀) :=
  (VariationalAnalysis.convex_convexNormalCone (basisCone b I₀ I₁) (G x₀)).linear_image
    (hilbertAdjoint (fderiv ℝ G x₀)).toLinearMap

/-- Existence of a Lagrange multiplier at `x₀` is equivalent to `-Df₀(x₀) ∈ ℳ(x₀, 0)`. -/
theorem exists_lagrangeMultiplier_iff_neg_fderiv_mem_multiplierCone
    {b : SchauderBasis ℝ F} {I₀ I₁ : Set ℕ} {f₀ : E → ℝ} {G : E → F} {x₀ : E}
    (hf₀ : DifferentiableAt ℝ f₀ x₀) (hG : DifferentiableAt ℝ G x₀) :
    (∃ lam : F, IsLagrangeMultiplier b I₀ I₁ f₀ G x₀ lam) ↔
      -fderiv ℝ f₀ x₀ ∈ multiplierCone b I₀ I₁ G x₀ := by
  simp only [isLagrangeMultiplier_iff_of_differentiableAt hf₀ hG, mem_multiplierCone_iff]
  refine ⟨fun ⟨lam, hlam, h0⟩ ↦ ⟨lam, hlam, eq_neg_of_add_eq_zero_right h0⟩,
    fun ⟨lam, hlam, heq⟩ ↦ ⟨lam, hlam, by rw [heq, add_neg_cancel]⟩⟩

/-- First-order necessary optimality on the Bouligand tangent cone:
if `x₀` is a local minimizer of `f₀` on `S ⊆ E` and `f₀` is Fréchet differentiable at `x₀`, then
`0 ≤ Df₀(x₀) d` for every `d ∈ posTangentConeAt S x₀`. -/
theorem fderiv_nonneg_of_isLocalMinOn_posTangentConeAt {S : Set E} {f₀ : E → ℝ} {x₀ d : E}
    (hmin : IsLocalMinOn f₀ S x₀) (hf₀ : DifferentiableAt ℝ f₀ x₀)
    (hd : d ∈ posTangentConeAt S x₀) :
    0 ≤ fderiv ℝ f₀ x₀ d := by
  obtain ⟨h, w, hh_pos, hh0, hw, hmem⟩ :=
    VariationalAnalysis.mem_posTangentConeAt_iff_exists_seq_pos.mp hd
  have hu0 : Tendsto (fun n ↦ h n • w n) atTop (𝓝 0) := by simpa using hh0.smul hw
  have hcu : Tendsto (fun n ↦ (h n)⁻¹ • (h n • w n)) atTop (𝓝 d) :=
    hw.congr fun n ↦ (inv_smul_smul₀ (hh_pos n).ne' (w n)).symm
  have hlim : Tendsto (fun n ↦ (h n)⁻¹ • (f₀ (x₀ + h n • w n) - f₀ x₀))
      atTop (𝓝 (fderiv ℝ f₀ x₀ d)) :=
    hf₀.hasFDerivAt.hasFDerivWithinAt.lim hu0 (Eventually.of_forall fun _ ↦ mem_univ _) hcu
  have hmin_nhds : ∀ᶠ y in 𝓝 x₀, y ∈ S → f₀ x₀ ≤ f₀ y := eventually_nhdsWithin_iff.mp hmin
  have harg : Tendsto (fun n ↦ x₀ + h n • w n) atTop (𝓝 x₀) := by
    simpa using tendsto_const_nhds.add hu0
  refine ge_of_tendsto hlim ?_
  filter_upwards [harg.eventually hmin_nhds] with n hn
  rw [smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr (hh_pos n).le) (sub_nonneg.mpr (hn (hmem n)))

/-- Existence of a Lagrange multiplier under `HoldsAbadieCQ` and weak\*-closedness of
`multiplierCone`: if `x₀ ∈ feasibleSet b I₀ I₁ G` is a local minimizer of `f₀` on
`feasibleSet b I₀ I₁ G`, `f₀` and `G` are Fréchet differentiable at `x₀`, `HoldsAbadieCQ` holds at
`x₀`, and `VariationalAnalysis.weakStarClosure (multiplierCone b I₀ I₁ G x₀)` equals
`multiplierCone b I₀ I₁ G x₀`, then there exists `lam : F` satisfying
`IsLagrangeMultiplier b I₀ I₁ f₀ G x₀ lam`. -/
theorem exists_lagrangeMultiplier_of_holdsAbadieCQ [CompleteSpace F]
    {b : SchauderBasis ℝ F} {I₀ I₁ : Set ℕ} {f₀ : E → ℝ} {G : E → F} {x₀ : E}
    (hx₀ : x₀ ∈ feasibleSet b I₀ I₁ G)
    (hmin : IsLocalMinOn f₀ (feasibleSet b I₀ I₁ G) x₀)
    (hf₀ : DifferentiableAt ℝ f₀ x₀) (hG : DifferentiableAt ℝ G x₀)
    (hAbadie : HoldsAbadieCQ b I₀ I₁ G x₀)
    (hwClosed : VariationalAnalysis.weakStarClosure (multiplierCone b I₀ I₁ G x₀) =
      multiplierCone b I₀ I₁ G x₀) :
    ∃ lam : F, IsLagrangeMultiplier b I₀ I₁ f₀ G x₀ lam := by
  rw [exists_lagrangeMultiplier_iff_neg_fderiv_mem_multiplierCone hf₀ hG]
  by_contra hnot
  have hnot' : -fderiv ℝ f₀ x₀ ∉
      VariationalAnalysis.weakStarClosure (multiplierCone b I₀ I₁ G x₀) := hwClosed.symm ▸ hnot
  obtain ⟨d, u, hsep, hu_lt⟩ := VariationalAnalysis.exists_weakStar_sep_of_notMem_weakStarClosure
    (convex_multiplierCone b I₀ I₁ G x₀) hnot'
  rw [hwClosed] at hsep
  have hu_pos : 0 < u := by
    simpa using hsep 0 (zero_mem_multiplierCone hx₀)
  have hpolar : ∀ lam ∈ VariationalAnalysis.convexNormalCone (basisCone b I₀ I₁) (G x₀),
      ⟪lam, fderiv ℝ G x₀ d⟫_ℝ ≤ 0 := fun lam hlam ↦ by
    by_contra hpos_not
    have hpos : 0 < ⟪lam, fderiv ℝ G x₀ d⟫_ℝ := not_le.mp hpos_not
    let η : StrongDual ℝ E := hilbertAdjoint (fderiv ℝ G x₀) lam
    have hη_mem : η ∈ multiplierCone b I₀ I₁ G x₀ := ⟨lam, hlam, rfl⟩
    have hη_pos : 0 < η d := hpos
    have ht_nonneg : 0 ≤ u / η d := div_nonneg hu_pos.le hη_pos.le
    have hscaled := hsep ((u / η d) • η) (smul_mem_multiplierCone ht_nonneg hη_mem)
    rw [smul_apply, smul_eq_mul, div_mul_cancel₀ u hη_pos.ne'] at hscaled
    exact lt_irrefl u hscaled
  have hd_lin : d ∈ linearizedCone b I₀ I₁ G x₀ :=
    mem_linearizedCone_iff.mpr
      ((mem_posTangentConeAt_basisCone_iff_forall_normalCone hx₀).mpr hpolar)
  have hd_tan : d ∈ posTangentConeAt (feasibleSet b I₀ I₁ G) x₀ :=
    (holdsAbadieCQ_iff.mp hAbadie).symm ▸ hd_lin
  have hdf_nonneg : 0 ≤ fderiv ℝ f₀ x₀ d :=
    fderiv_nonneg_of_isLocalMinOn_posTangentConeAt hmin hf₀ hd_tan
  rw [neg_apply] at hu_lt
  linarith

/-- KKT optimality point formulation of `exists_lagrangeMultiplier_of_holdsAbadieCQ`. -/
theorem isKKTPoint_of_holdsAbadieCQ [CompleteSpace F]
    {b : SchauderBasis ℝ F} {I₀ I₁ : Set ℕ} {f₀ : E → ℝ} {G : E → F} {x₀ : E}
    (hx₀ : x₀ ∈ feasibleSet b I₀ I₁ G)
    (hmin : IsLocalMinOn f₀ (feasibleSet b I₀ I₁ G) x₀)
    (hf₀ : DifferentiableAt ℝ f₀ x₀) (hG : DifferentiableAt ℝ G x₀)
    (hAbadie : HoldsAbadieCQ b I₀ I₁ G x₀)
    (hwClosed : VariationalAnalysis.weakStarClosure (multiplierCone b I₀ I₁ G x₀) =
      multiplierCone b I₀ I₁ G x₀) :
    IsKKTPoint b I₀ I₁ f₀ G x₀ :=
  ⟨hx₀, exists_lagrangeMultiplier_of_holdsAbadieCQ hx₀ hmin hf₀ hG hAbadie hwClosed⟩

end MultiplierConeOptimality

end AbadieMultiplierTheorem

end

end Papers.arxiv_2112_07460
