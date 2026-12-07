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

public import PaperLib.Analysis.Normed.BesselianHilbertian
public import PaperLib.Analysis.Calculus.BanachConstantRank
public import PaperLib.Optimization.VariationalAnalysis.HilbertClarke
public import PaperLib.Optimization.VariationalAnalysis.TangentConeCalculus
public import PaperLib.Optimization.VariationalAnalysis.WeakStarCone
public import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic
public import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Submodule

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Core Infinite-Programming Definitions and Preliminaries (`arXiv:2112.07460v5`, §1–§2, §7–§8)

This module formalizes the foundational optimization objects and classical Banach-space exports of
Bednarczuk–Leśniewski–Rutkowski (`arXiv:2112.07460v5`, Sections 1, 2, 7, and 8) inside
`namespace Papers.«arxiv-2112.07460»` on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:

1. **Basis cones and infinite-programming constraint sets (§1–§2)**:
   `closedBasisSpan`, `basisCone` (`\label{cone:K}`), `nonposBasisCone` (`\label{cone:kbi}`),
   closedness, convexity, empty interior (Remark 1.2), coordinate constraints `coordConstraint`,
   `feasibleSet`, `coordConstraintSet` (`\label{set:constraints}`), `coneActiveIndices`,
   `activeIndices`, `linearizedCone` (`\label{eq_2}`), `HoldsAbadieCQ`, `strictlyActiveIndices`,
   and `HoldsConditionH1` (`\label{assumption:lemma}`).
2. **Lagrangian, Hilbert-codomain adjoint, multiplier cone, and KKT optimality (§8)**:
   `hilbertAdjoint`, `lagrangian`, `multiplierCone` (`\mathcal{M}(x_0, 0)`),
   `IsLagrangeMultiplier`, and `IsKKTPoint`.
3. **Exports of classical §1–§2.1 prerequisites**:
   biorthogonal basis functionals (`\label{fact:existence_dial_basis}`), Blot's theorem and
   characterization (`\label{theorem:blot}`, `\label{remark:assumptionC}`), Hilbert subspace
   splitting (`\label{proposition_splits}`), boundedly-complete subsequences and duality
   (`\label{remark:boundedlycompletesubseq}`, `\label{propozycja-izom}`), James's theorem
   (`\label{theorem:James}`), and Holub's lemma (`\label{lemma:besseliantohilbertian}`).

## Main declarations

- `Papers.«arxiv-2112.07460».closedBasisSpan`, `Papers.«arxiv-2112.07460».basisCone`,
  `Papers.«arxiv-2112.07460».nonposBasisCone`,
  `Papers.«arxiv-2112.07460».interior_basisCone_eq_empty`.
- `Papers.«arxiv-2112.07460».coordConstraint`, `Papers.«arxiv-2112.07460».feasibleSet`,
  `Papers.«arxiv-2112.07460».coordConstraintSet`, `Papers.«arxiv-2112.07460».activeIndices`,
  `Papers.«arxiv-2112.07460».linearizedCone`, `Papers.«arxiv-2112.07460».HoldsAbadieCQ`,
  `Papers.«arxiv-2112.07460».strictlyActiveIndices`, `Papers.«arxiv-2112.07460».HoldsConditionH1`.
- `Papers.«arxiv-2112.07460».hilbertAdjoint`, `Papers.«arxiv-2112.07460».lagrangian`,
  `Papers.«arxiv-2112.07460».multiplierCone`, `Papers.«arxiv-2112.07460».IsLagrangeMultiplier`,
  `Papers.«arxiv-2112.07460».IsKKTPoint`.

## Source correspondence

Anchored to `atricle_arxiv.tex` (`arXiv:2112.07460v5`):
- `\label{fact:existence_dial_basis}` (L148–166): `existence_biorthogonal_coord`.
- `\label{cone:K}` (L171–177), `\label{cone:kbi}` (L212–224): `basisCone`, `nonposBasisCone`,
  `isClosed_basisCone`, `convex_basisCone`, `interior_basisCone_eq_empty`.
- `\label{set:constraints}` (L246–248), `\label{eq_2}` (L361–381): `feasibleSet`,
  `coordConstraintSet`, `feasibleSet_eq_coordConstraintSet`, `activeIndices`, `linearizedCone`,
  `HoldsAbadieCQ`.
- `\label{theorem:blot}` (L281–289), `\label{remark:assumptionC}` (L291–296):
  `blot_lagrange_multiplier_rule`, `blot_disjoint_range_iff_bijective`.
- `\label{proposition_splits}` (L718–720), `\label{remark:boundedlycompletesubseq}` (L731–748),
  `\label{propozycja-izom}` (L754–765), `\label{theorem:James}` (L839–843),
  `\label{lemma:besseliantohilbertian}` (L876–878):
  `hilbert_closed_subspace_splits`, `boundedlyComplete_subsequence`,
  `boundedlyComplete_duality_tfae`, `james_reflexive_iff`, `besselian_iff_hilbertian_dualBasis`.
- `\label{assumption:lemma}` (L2050–2056), §8 (L2479–2509): `HoldsConditionH1`, `hilbertAdjoint`,
  `lagrangian`, `multiplierCone`, `IsLagrangeMultiplier`, `IsKKTPoint`.

-/

@[expose] public section

namespace Papers.arxiv_2112_07460

noncomputable section

open Filter Function Set Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology lp

/-! ### 1. Closed Basis Spans, Basis Cones, and Constraint Sets (§1–§2) -/

section BasisCones

variable {E F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Closed linear span `spanc{b_i | i ∈ J}` of a subset `J ⊆ ℕ` of a Schauder basis `b` of `F`. -/
def closedBasisSpan (b : SchauderBasis ℝ F) (J : Set ℕ) : Submodule ℝ F :=
  (Submodule.span ℝ ((b : ℕ → F) '' J)).topologicalClosure

/-- `closedBasisSpan b J` is always closed in `F`. -/
theorem isClosed_closedBasisSpan (b : SchauderBasis ℝ F) (J : Set ℕ) :
    IsClosed (closedBasisSpan b J : Set F) :=
  Submodule.isClosed_topologicalClosure _

/-- An element `y ∈ F` lies in `closedBasisSpan b J` if and only if all basis coordinates outside
`J` vanish (`y = ∑_{i ∈ J} b_i*(y) b_i`). -/
theorem mem_closedBasisSpan_iff (b : SchauderBasis ℝ F) (J : Set ℕ) (y : F) :
    y ∈ closedBasisSpan b J ↔ ∀ i : ℕ, i ∉ J → b.coord i y = 0 := by
  constructor
  · intro hy i hi
    have hker : Submodule.span ℝ ((b : ℕ → F) '' J) ≤ LinearMap.ker (b.coord i).toLinearMap := by
      rw [Submodule.span_le]
      rintro _ ⟨j, hj, rfl⟩
      have hij : i ≠ j := fun h ↦ hi (h ▸ hj)
      simp [b.ortho, hij]
    have hclosed : IsClosed (LinearMap.ker (b.coord i).toLinearMap : Set F) :=
      (b.coord i).isClosed_ker
    exact (Submodule.topologicalClosure_minimal _ hker hclosed) hy
  · intro hcoord
    refine mem_closure_of_tendsto (b.tendsto_proj y) (Eventually.of_forall fun N ↦ ?_)
    rw [SetLike.mem_coe, b.proj_apply]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    by_cases hi : i ∈ J
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
    · rw [hcoord i hi, zero_smul]
      exact Submodule.zero_mem _

@[simp]
theorem closedBasisSpan_univ (b : SchauderBasis ℝ F) : closedBasisSpan b Set.univ = ⊤ := by
  ext y
  simp [mem_closedBasisSpan_iff]

/-- **Basis cone `K` (`\label{cone:K}`, Eq. 1.2)**:
`K = { y ∈ F | y ∈ spanc{b_i : i ∈ I₀ ∪ I₁}, ∀ i ∈ I₀, b_i*(y) = 0, ∀ i ∈ I₁, b_i*(y) ≤ 0 }`. -/
def basisCone (b : SchauderBasis ℝ F) (I₀ I₁ : Set ℕ) : Set F :=
  {y : F | y ∈ closedBasisSpan b (I₀ ∪ I₁) ∧
    (∀ i ∈ I₀, b.coord i y = 0) ∧ (∀ i ∈ I₁, b.coord i y ≤ 0)}

/-- Definitional unfolding of `basisCone`. -/
theorem basisCone_def (b : SchauderBasis ℝ F) (I₀ I₁ : Set ℕ) :
    basisCone b I₀ I₁ =
      {y : F | y ∈ closedBasisSpan b (I₀ ∪ I₁) ∧
        (∀ i ∈ I₀, b.coord i y = 0) ∧ (∀ i ∈ I₁, b.coord i y ≤ 0)} := rfl

@[simp, grind =]
theorem mem_basisCone_iff {b : SchauderBasis ℝ F} {I₀ I₁ : Set ℕ} {y : F} :
    y ∈ basisCone b I₀ I₁ ↔
      y ∈ closedBasisSpan b (I₀ ∪ I₁) ∧
        (∀ i ∈ I₀, b.coord i y = 0) ∧ (∀ i ∈ I₁, b.coord i y ≤ 0) := Iff.rfl

/-- Purely coordinatewise characterization of `basisCone b I₀ I₁`. -/
theorem mem_basisCone_iff_coord {b : SchauderBasis ℝ F} {I₀ I₁ : Set ℕ} {y : F} :
    y ∈ basisCone b I₀ I₁ ↔
      (∀ i, i ∉ I₀ ∪ I₁ → b.coord i y = 0) ∧
        (∀ i ∈ I₀, b.coord i y = 0) ∧ (∀ i ∈ I₁, b.coord i y ≤ 0) := by
  rw [mem_basisCone_iff, mem_closedBasisSpan_iff]

/-- Under the standing partition `I₀ ∪ I₁ = ℕ`, `basisCone b I₀ I₁` is given solely by the equality
and nonpositivity conditions on `b.coord`. -/
theorem mem_basisCone_iff_of_union_eq_univ {b : SchauderBasis ℝ F} {I₀ I₁ : Set ℕ}
    (hU : I₀ ∪ I₁ = Set.univ) {y : F} :
    y ∈ basisCone b I₀ I₁ ↔ (∀ i ∈ I₀, b.coord i y = 0) ∧ (∀ i ∈ I₁, b.coord i y ≤ 0) := by
  simp [mem_basisCone_iff, hU]

/-- **Full nonpositive basis cone `K_{b_i}` (`\label{cone:kbi}`, Remark 1.2, Eq. 1.4)**. -/
def nonposBasisCone (b : SchauderBasis ℝ F) : Set F :=
  {y : F | ∀ i : ℕ, b.coord i y ≤ 0}

@[simp, grind =]
theorem mem_nonposBasisCone_iff {b : SchauderBasis ℝ F} {y : F} :
    y ∈ nonposBasisCone b ↔ ∀ i : ℕ, b.coord i y ≤ 0 := Iff.rfl

/-- For `I₀ = ∅` and `I₁ = ℕ`, `basisCone b ∅ Set.univ` coincides with `nonposBasisCone b`
(Remark 1.2). -/
@[simp]
theorem basisCone_empty_univ_eq (b : SchauderBasis ℝ F) :
    basisCone b ∅ Set.univ = nonposBasisCone b := by
  ext y
  simp [mem_basisCone_iff]

theorem zero_mem_basisCone (b : SchauderBasis ℝ F) (I₀ I₁ : Set ℕ) :
    (0 : F) ∈ basisCone b I₀ I₁ :=
  ⟨Submodule.zero_mem _, fun _ _ ↦ map_zero _, fun _ _ ↦ (map_zero _).le⟩

/-- The basis cone `basisCone b I₀ I₁` is closed in `F`. -/
theorem isClosed_basisCone (b : SchauderBasis ℝ F) (I₀ I₁ : Set ℕ) :
    IsClosed (basisCone b I₀ I₁) := by
  have h1 : IsClosed {y : F | y ∈ closedBasisSpan b (I₀ ∪ I₁)} := isClosed_closedBasisSpan b _
  have h2 : IsClosed {y : F | ∀ i ∈ I₀, b.coord i y = 0} := by
    rw [show {y : F | ∀ i ∈ I₀, b.coord i y = 0} = ⋂ i ∈ I₀, {y : F | b.coord i y = 0} by
      ext y; simp]
    exact isClosed_biInter fun i _ ↦ isClosed_eq (b.coord i).continuous continuous_const
  have h3 : IsClosed {y : F | ∀ i ∈ I₁, b.coord i y ≤ 0} := by
    rw [show {y : F | ∀ i ∈ I₁, b.coord i y ≤ 0} = ⋂ i ∈ I₁, {y : F | b.coord i y ≤ 0} by
      ext y; simp]
    exact isClosed_biInter fun i _ ↦ isClosed_le (b.coord i).continuous continuous_const
  exact h1.inter (h2.inter h3)

/-- The basis cone `basisCone b I₀ I₁` is convex in `F`. -/
theorem convex_basisCone (b : SchauderBasis ℝ F) (I₀ I₁ : Set ℕ) :
    Convex ℝ (basisCone b I₀ I₁) := by
  rintro x ⟨hxS, hx0, hx1⟩ y ⟨hyS, hy0, hy1⟩ u v hu hv huv
  refine ⟨(closedBasisSpan b (I₀ ∪ I₁)).convex hxS hyS hu hv huv,
    fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · simp [hx0 i hi, hy0 i hi]
  · simp only [map_add, map_smul, smul_eq_mul]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hu (hx1 i hi))
      (mul_nonpos_of_nonneg_of_nonpos hv (hy1 i hi))

/-- **Empty interior of the basis cone (`\label{cone:K}`, Remark 1.2)**: in every normed space `F`
with a Schauder basis `b`, `basisCone b I₀ I₁` has empty interior for every pair `(I₀, I₁)`. -/
theorem interior_basisCone_eq_empty (b : SchauderBasis ℝ F) (I₀ I₁ : Set ℕ) :
    interior (basisCone b I₀ I₁) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro y hy
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hy
  obtain ⟨ε, hε, hball⟩ := hy
  by_cases hex0 : ∃ i : ℕ, i ∉ I₁
  · obtain ⟨i, hi⟩ := hex0
    have hb_pos : 0 < ‖b i‖ := norm_pos_iff.mpr (b.linearIndependent.ne_zero i)
    let δ : ℝ := ε / (2 * ‖b i‖)
    have hδ : 0 < δ := div_pos hε (mul_pos zero_lt_two hb_pos)
    have hdist : dist (y + δ • b i) y < ε := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hδ]
      dsimp [δ]
      calc ε / (2 * ‖b i‖) * ‖b i‖ = ε / 2 := by field_simp [hb_pos.ne']
        _ < ε := half_lt_self hε
    have hmem := mem_basisCone_iff_coord.mp (hball hdist)
    have hy_mem := mem_basisCone_iff_coord.mp (hball (Metric.mem_ball_self hε))
    have hy0 : b.coord i y = 0 := by
      by_cases hi0 : i ∈ I₀
      · exact hy_mem.2.1 i hi0
      · exact hy_mem.1 i (fun h ↦ h.elim hi0 hi)
    have hcoord_pos : b.coord i (y + δ • b i) = δ := by simp [hy0, b.ortho]
    have hcoord_zero : b.coord i (y + δ • b i) = 0 := by
      by_cases hi0 : i ∈ I₀
      · exact hmem.2.1 i hi0
      · exact hmem.1 i (fun h ↦ h.elim hi0 hi)
    linarith
  · push Not at hex0
    have hterm_zero : Tendsto (fun n : ℕ ↦ b.coord n y • b n) atTop (𝓝 0) := by
      have hproj := b.tendsto_proj y
      have hsucc : Tendsto (fun n : ℕ ↦ b.proj (n + 1) y - b.proj n y) atTop (𝓝 (y - y)) :=
        (hproj.comp (tendsto_add_atTop_nat 1)).sub hproj
      rw [sub_self] at hsucc
      refine hsucc.congr fun n ↦ ?_
      rw [b.proj_apply, b.proj_apply, Finset.sum_range_succ, add_sub_cancel_left]
    rw [Metric.tendsto_atTop] at hterm_zero
    obtain ⟨N, hN⟩ := hterm_zero (ε / 2) (half_pos hε)
    have hnormN : ‖b.coord N y • b N‖ < ε / 2 := by simpa [dist_eq_norm] using hN N le_rfl
    have hb_pos : 0 < ‖b N‖ := norm_pos_iff.mpr (b.linearIndependent.ne_zero N)
    let δ : ℝ := ε / (3 * ‖b N‖)
    have hδ : 0 < δ := div_pos hε (by positivity)
    let z : F := y - b.coord N y • b N + δ • b N
    have hdist : dist z y < ε := by
      rw [dist_eq_norm]
      have hdiff : z - y = -(b.coord N y • b N) + δ • b N := by simp [z]; abel
      rw [hdiff]
      have hδnorm : ‖δ • b N‖ = ε / 3 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hδ]
        dsimp [δ]
        field_simp [hb_pos.ne']
      calc ‖-(b.coord N y • b N) + δ • b N‖
          ≤ ‖-(b.coord N y • b N)‖ + ‖δ • b N‖ := norm_add_le _ _
        _ = ‖b.coord N y • b N‖ + ε / 3 := by rw [norm_neg, hδnorm]
        _ < ε / 2 + ε / 3 := add_lt_add_left hnormN _
        _ < ε := by linarith
    have hz_mem := (hball hdist).2.2 N (hex0 N)
    have hz_coord : b.coord N z = δ := by simp [z, b.ortho]
    linarith

/-- Coordinate constraint functional `g_i(x) := b_i*(G(x))` (Section 1, L240). -/
def coordConstraint (b : SchauderBasis ℝ F) (G : E → F) (i : ℕ) (x : E) : ℝ :=
  b.coord i (G x)

@[simp, grind =]
theorem coordConstraint_apply (b : SchauderBasis ℝ F) (G : E → F) (i : ℕ) (x : E) :
    coordConstraint b G i x = b.coord i (G x) := rfl

/-- Feasible set `ℱ := { x ∈ E | G x ∈ K }` of problem `(P)` (`\label{problem:P}`, L185). -/
def feasibleSet (b : SchauderBasis ℝ F) (I₀ I₁ : Set ℕ) (G : E → F) : Set E :=
  {x : E | G x ∈ basisCone b I₀ I₁}

@[simp, grind =]
theorem mem_feasibleSet_iff {b : SchauderBasis ℝ F} {I₀ I₁ : Set ℕ} {G : E → F} {x : E} :
    x ∈ feasibleSet b I₀ I₁ G ↔ G x ∈ basisCone b I₀ I₁ := Iff.rfl

/-- Scalar-system feasible set `{ x ∈ E | (∀ i ∈ I₀, g_i(x) = 0) ∧ (∀ i ∈ I₁, g_i(x) ≤ 0) }`
(`\label{problem:P0}`, `\label{set:constraints}`, L127, L247). -/
def coordConstraintSet (I₀ I₁ : Set ℕ) (g : ℕ → E → ℝ) : Set E :=
  {x : E | (∀ i ∈ I₀, g i x = 0) ∧ (∀ i ∈ I₁, g i x ≤ 0)}

@[simp, grind =]
theorem mem_coordConstraintSet_iff {I₀ I₁ : Set ℕ} {g : ℕ → E → ℝ} {x : E} :
    x ∈ coordConstraintSet I₀ I₁ g ↔ (∀ i ∈ I₀, g i x = 0) ∧ (∀ i ∈ I₁, g i x ≤ 0) := Iff.rfl

/-- Equivalence of `feasibleSet b I₀ I₁ G` with `coordConstraintSet I₀ I₁ (coordConstraint b G)`
whenever `G` takes values in `closedBasisSpan b (I₀ ∪ I₁)` (`\label{set:constraints}`, L247). -/
theorem feasibleSet_eq_coordConstraintSet_of_mapsTo {b : SchauderBasis ℝ F} {I₀ I₁ : Set ℕ}
    {G : E → F} (hG : ∀ x : E, G x ∈ closedBasisSpan b (I₀ ∪ I₁)) :
    feasibleSet b I₀ I₁ G = coordConstraintSet I₀ I₁ (coordConstraint b G) := by
  ext x
  simp [feasibleSet, coordConstraintSet, coordConstraint, hG x]

/-- Under `I₀ ∪ I₁ = Set.univ`, `feasibleSet` and `coordConstraintSet` coincide unconditionally. -/
theorem feasibleSet_eq_coordConstraintSet {b : SchauderBasis ℝ F} {I₀ I₁ : Set ℕ}
    (hU : I₀ ∪ I₁ = Set.univ) (G : E → F) :
    feasibleSet b I₀ I₁ G = coordConstraintSet I₀ I₁ (coordConstraint b G) :=
  feasibleSet_eq_coordConstraintSet_of_mapsTo fun x ↦ by simp [hU]

/-- Active inequality index set `I(y₀) := { i ∈ I₁ | b_i*(y₀) = 0 }` on `K` (L403). -/
def coneActiveIndices (b : SchauderBasis ℝ F) (I₁ : Set ℕ) (y₀ : F) : Set ℕ :=
  {i ∈ I₁ | b.coord i y₀ = 0}

@[simp, grind =]
theorem mem_coneActiveIndices_iff {b : SchauderBasis ℝ F} {I₁ : Set ℕ} {y₀ : F} {i : ℕ} :
    i ∈ coneActiveIndices b I₁ y₀ ↔ i ∈ I₁ ∧ b.coord i y₀ = 0 := Iff.rfl

/-- Active inequality index set `I(x) := { i ∈ I₁ | g_i(x) = 0 }` at `x ∈ E` (Def. 2.3, L379). -/
def activeIndices (I₁ : Set ℕ) (g : ℕ → E → ℝ) (x : E) : Set ℕ :=
  {i ∈ I₁ | g i x = 0}

@[simp, grind =]
theorem mem_activeIndices_iff {I₁ : Set ℕ} {g : ℕ → E → ℝ} {x : E} {i : ℕ} :
    i ∈ activeIndices I₁ g x ↔ i ∈ I₁ ∧ g i x = 0 := Iff.rfl

@[simp]
theorem activeIndices_empty (g : ℕ → E → ℝ) (x : E) : activeIndices ∅ g x = ∅ := by
  ext i; simp

@[simp]
theorem activeIndices_coordConstraint (b : SchauderBasis ℝ F) (I₁ : Set ℕ) (G : E → F) (x : E) :
    activeIndices I₁ (coordConstraint b G) x = coneActiveIndices b I₁ (G x) := rfl

section DifferentiableDomain

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Linearized cone `Γ_ℱ(x)` (`\label{eq_2}`, Def. 2.2, L364)**:
`Γ_ℱ(x) := { d ∈ E | DG(x) d ∈ T_K(G(x)) }`. -/
def linearizedCone (b : SchauderBasis ℝ F) (I₀ I₁ : Set ℕ) (G : E → F) (x : E) : Set E :=
  {d : E | fderiv ℝ G x d ∈ posTangentConeAt (basisCone b I₀ I₁) (G x)}

@[simp, grind =]
theorem mem_linearizedCone_iff {b : SchauderBasis ℝ F} {I₀ I₁ : Set ℕ} {G : E → F} {x d : E} :
    d ∈ linearizedCone b I₀ I₁ G x ↔
      fderiv ℝ G x d ∈ posTangentConeAt (basisCone b I₀ I₁) (G x) := Iff.rfl

/-- **Abadie Constraint Qualification** (`T_ℱ(x₀) = Γ_ℱ(x₀)`, L267). -/
def HoldsAbadieCQ (b : SchauderBasis ℝ F) (I₀ I₁ : Set ℕ) (G : E → F) (x₀ : E) : Prop :=
  posTangentConeAt (feasibleSet b I₀ I₁ G) x₀ = linearizedCone b I₀ I₁ G x₀

theorem holdsAbadieCQ_def (b : SchauderBasis ℝ F) (I₀ I₁ : Set ℕ) (G : E → F) (x₀ : E) :
    HoldsAbadieCQ b I₀ I₁ G x₀ =
      (posTangentConeAt (feasibleSet b I₀ I₁ G) x₀ = linearizedCone b I₀ I₁ G x₀) := rfl

@[simp, grind =]
theorem holdsAbadieCQ_iff {b : SchauderBasis ℝ F} {I₀ I₁ : Set ℕ} {G : E → F} {x₀ : E} :
    HoldsAbadieCQ b I₀ I₁ G x₀ ↔
      posTangentConeAt (feasibleSet b I₀ I₁ G) x₀ = linearizedCone b I₀ I₁ G x₀ := Iff.rfl

/-- Directional active subset `I(x₀, d) := { i ∈ I(x₀) | Dg_i(x₀) d = 0 }` (L2055). -/
def strictlyActiveIndices (I₁ : Set ℕ) (g : ℕ → E → ℝ) (x₀ d : E) : Set ℕ :=
  {i ∈ activeIndices I₁ g x₀ | fderiv ℝ (g i) x₀ d = 0}

@[simp, grind =]
theorem mem_strictlyActiveIndices_iff {I₁ : Set ℕ} {g : ℕ → E → ℝ} {x₀ d : E} {i : ℕ} :
    i ∈ strictlyActiveIndices I₁ g x₀ d ↔
      (i ∈ I₁ ∧ g i x₀ = 0) ∧ fderiv ℝ (g i) x₀ d = 0 := Iff.rfl

/-- **Condition `(H1)` (`\label{assumption:lemma}`, §7, L2050–2056)**:
for every `d ∈ Γ_ℱ(x₀)` and every remainder `r : ℝ → E` with `‖r t‖ / t → 0` as `t → 0⁺`,
there exists `ε₀ > 0` such that `g_i(x₀ + t • d + r t) ≤ 0` for all
`i ∈ I₁ \ I(x₀, d)` and all `t ∈ (0, ε₀)`. -/
def HoldsConditionH1 (b : SchauderBasis ℝ F) (I₀ I₁ : Set ℕ) (G : E → F) (x₀ : E) : Prop :=
  ∀ d ∈ linearizedCone b I₀ I₁ G x₀, ∀ r : ℝ → E,
    Tendsto (fun t : ℝ ↦ ‖r t‖ / t) (𝓝[>] 0) (𝓝 0) →
    ∃ ε₀ > 0, ∀ t ∈ Set.Ioo 0 ε₀,
      ∀ i ∈ I₁ \ strictlyActiveIndices I₁ (coordConstraint b G) x₀ d,
        coordConstraint b G i (x₀ + t • d + r t) ≤ 0

theorem holdsConditionH1_def (b : SchauderBasis ℝ F) (I₀ I₁ : Set ℕ) (G : E → F) (x₀ : E) :
    HoldsConditionH1 b I₀ I₁ G x₀ =
      (∀ d ∈ linearizedCone b I₀ I₁ G x₀, ∀ r : ℝ → E,
        Tendsto (fun t : ℝ ↦ ‖r t‖ / t) (𝓝[>] 0) (𝓝 0) →
        ∃ ε₀ > 0, ∀ t ∈ Set.Ioo 0 ε₀,
          ∀ i ∈ I₁ \ strictlyActiveIndices I₁ (coordConstraint b G) x₀ d,
            coordConstraint b G i (x₀ + t • d + r t) ≤ 0) := rfl

@[simp, grind =]
theorem holdsConditionH1_iff {b : SchauderBasis ℝ F} {I₀ I₁ : Set ℕ} {G : E → F} {x₀ : E} :
    HoldsConditionH1 b I₀ I₁ G x₀ ↔
      ∀ d ∈ linearizedCone b I₀ I₁ G x₀, ∀ r : ℝ → E,
        Tendsto (fun t : ℝ ↦ ‖r t‖ / t) (𝓝[>] 0) (𝓝 0) →
        ∃ ε₀ > 0, ∀ t ∈ Set.Ioo 0 ε₀,
          ∀ i ∈ I₁ \ strictlyActiveIndices I₁ (coordConstraint b G) x₀ d,
            coordConstraint b G i (x₀ + t • d + r t) ≤ 0 := Iff.rfl

end DifferentiableDomain

end BasisCones

/-! ### 2. Lagrangian, Hilbert-Codomain Adjoint, Multiplier Cone, and KKT Points (§8) -/

section LagrangianKKT

variable {E F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- **Lagrangian function** `L(x, λ) := f₀(x) + ⟪λ, G(x)⟫_ℝ` of problem `(P)`
(Section 8, L2481). -/
def lagrangian (f₀ : E → ℝ) (G : E → F) (x : E) (lam : F) : ℝ :=
  f₀ x + ⟪lam, G x⟫_ℝ

@[simp, grind =]
theorem lagrangian_apply (f₀ : E → ℝ) (G : E → F) (x : E) (lam : F) :
    lagrangian f₀ G x lam = f₀ x + ⟪lam, G x⟫_ℝ := rfl

section NormedDomain

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Adjoint operator `A* : F →L[ℝ] StrongDual ℝ E` of a bounded linear operator `A : E →L[ℝ] F`
from a normed space `E` into a real inner product space `F`, characterized by
`(hilbertAdjoint A y) x = ⟪y, A x⟫_ℝ` (Section 8, Eq. L2541). -/
def hilbertAdjoint (A : E →L[ℝ] F) : F →L[ℝ] StrongDual ℝ E :=
  (ContinuousLinearMap.precomp ℝ A).comp (innerSL ℝ)

@[simp, grind =]
theorem hilbertAdjoint_apply (A : E →L[ℝ] F) (y : F) (x : E) :
    hilbertAdjoint A y x = ⟪y, A x⟫_ℝ := rfl

/-- Partial Fréchet derivative of `x ↦ lagrangian f₀ G x lam` at `x₀` equals
`fderiv ℝ f₀ x₀ + hilbertAdjoint (fderiv ℝ G x₀) lam` whenever `f₀` and `G` are Fréchet
differentiable at `x₀`. -/
theorem fderiv_lagrangian_fst {f₀ : E → ℝ} {G : E → F} {x₀ : E} (lam : F)
    (hf₀ : DifferentiableAt ℝ f₀ x₀) (hG : DifferentiableAt ℝ G x₀) :
    fderiv ℝ (fun x ↦ lagrangian f₀ G x lam) x₀ =
      fderiv ℝ f₀ x₀ + hilbertAdjoint (fderiv ℝ G x₀) lam := by
  have h1 := hf₀.hasFDerivAt
  have h2 : HasFDerivAt (fun x ↦ ⟪lam, G x⟫_ℝ) (hilbertAdjoint (fderiv ℝ G x₀) lam) x₀ :=
    (innerSL ℝ lam).hasFDerivAt.comp x₀ hG.hasFDerivAt
  exact (h1.add h2).fderiv

/-- **KKT multiplier cone `ℳ(x₀, 0)`** (Section 8, Eq. L2508):
`ℳ(x₀, 0) := DG(x₀)* (N_K(G(x₀))) ⊆ E*`. -/
def multiplierCone (b : SchauderBasis ℝ F) (I₀ I₁ : Set ℕ) (G : E → F) (x₀ : E) :
    Set (StrongDual ℝ E) :=
  hilbertAdjoint (fderiv ℝ G x₀) ''
    VariationalAnalysis.convexNormalCone (basisCone b I₀ I₁) (G x₀)

@[simp, grind =]
theorem mem_multiplierCone_iff {b : SchauderBasis ℝ F} {I₀ I₁ : Set ℕ} {G : E → F} {x₀ : E}
    {z : StrongDual ℝ E} :
    z ∈ multiplierCone b I₀ I₁ G x₀ ↔
      ∃ lam ∈ VariationalAnalysis.convexNormalCone (basisCone b I₀ I₁) (G x₀),
        hilbertAdjoint (fderiv ℝ G x₀) lam = z := Iff.rfl

/-- **Lagrange multiplier** of problem `(P)` at `x₀` (Definition 8.2, L2497–2504):
`lam ∈ N_K(G(x₀))` such that `D_x L(x₀, lam) = 0`. -/
def IsLagrangeMultiplier (b : SchauderBasis ℝ F) (I₀ I₁ : Set ℕ) (f₀ : E → ℝ) (G : E → F)
    (x₀ : E) (lam : F) : Prop :=
  lam ∈ VariationalAnalysis.convexNormalCone (basisCone b I₀ I₁) (G x₀) ∧
    fderiv ℝ (fun x ↦ lagrangian f₀ G x lam) x₀ = 0

/-- **KKT point** of problem `(P)` (Definition 8.2, L2497–2504):
a feasible point `x₀ ∈ ℱ` admitting at least one Lagrange multiplier. -/
def IsKKTPoint (b : SchauderBasis ℝ F) (I₀ I₁ : Set ℕ) (f₀ : E → ℝ) (G : E → F) (x₀ : E) : Prop :=
  x₀ ∈ feasibleSet b I₀ I₁ G ∧ ∃ lam : F, IsLagrangeMultiplier b I₀ I₁ f₀ G x₀ lam

theorem isLagrangeMultiplier_iff_of_differentiableAt {b : SchauderBasis ℝ F} {I₀ I₁ : Set ℕ}
    {f₀ : E → ℝ} {G : E → F} {x₀ : E} {lam : F}
    (hf₀ : DifferentiableAt ℝ f₀ x₀) (hG : DifferentiableAt ℝ G x₀) :
    IsLagrangeMultiplier b I₀ I₁ f₀ G x₀ lam ↔
      lam ∈ VariationalAnalysis.convexNormalCone (basisCone b I₀ I₁) (G x₀) ∧
        fderiv ℝ f₀ x₀ + hilbertAdjoint (fderiv ℝ G x₀) lam = 0 := by
  rw [IsLagrangeMultiplier, fderiv_lagrangian_fst lam hf₀ hG]

end NormedDomain

end LagrangianKKT

/-! ### 3. Paper-Level Exports of Classical §1–§2.1 Prerequisites -/

section ClassicalExports

/-- **Proposition 1.2 (`\label{fact:existence_dial_basis}`, L148–166)**:
every Schauder basis `b` of a real normed space `X` admits continuous linear biorthogonal
coordinate functionals `b* : ℕ → StrongDual ℝ X` satisfying `b_i*(b_j) = δ_{ij}` and
`x = ∑_{i ∈ ℕ} b_i*(x) b_i`. -/
theorem existence_biorthogonal_coord {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (b : SchauderBasis ℝ X) :
    ∃ coord : ℕ → StrongDual ℝ X,
      (∀ i j : ℕ, coord i (b j) = if i = j then 1 else 0) ∧
      (∀ x : X, HasSum (fun i ↦ coord i x • b i) x (SummationFilter.conditional ℕ)) :=
  ⟨b.coord, fun i j ↦ by simp [b.ortho, Pi.single_apply], b.expansion⟩

/-- **Theorem 1.4 (`\label{theorem:blot}`, Blot 2020 Theorem 4.1, L281–289)**:
Lagrange multiplier rule for equality constraints `G(x) = 0` between Banach spaces under split
kernel, split closed range, and transversal range intersection `range DG(x) ∩ F₂ = {0}`. -/
theorem blot_lagrange_multiplier_rule {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f₀ : E → ℝ} {G : E → F} {U : Set E} {x₀ : E}
    (hx₀G : G x₀ = 0) (hmin : IsLocalMinOn f₀ {x : E | G x = 0} x₀)
    (hf₀ : DifferentiableAt ℝ f₀ x₀) (hG : ContDiffOn ℝ 1 G U) (hU : IsOpen U) (hx₀U : x₀ ∈ U)
    {E₁ : Submodule ℝ E} (hE : IsCompl E₁ (LinearMap.ker (fderiv ℝ G x₀).toLinearMap))
    (hE₁ : IsClosed (E₁ : Set E))
    {F₂ : Submodule ℝ F} (hF : IsCompl (LinearMap.range (fderiv ℝ G x₀).toLinearMap) F₂)
    (hF₁ : IsClosed ((LinearMap.range (fderiv ℝ G x₀).toLinearMap) : Set F))
    (hF₂ : IsClosed (F₂ : Set F))
    (hC : ∀ᶠ x in 𝓝 x₀, LinearMap.range (fderiv ℝ G x).toLinearMap ⊓ F₂ = ⊥) :
    ∃ lam : StrongDual ℝ F, fderiv ℝ f₀ x₀ = lam.comp (fderiv ℝ G x₀) :=
  Calculus.blot_lagrange_multiplier hx₀G hmin hf₀ hG hU hx₀U hE hE₁ hF hF₁ hF₂ hC

/-- **Remark 1.5 (`\label{remark:assumptionC}`, Blot Proposition 1, L291–296)**:
near `x₀`, `range DG(x) ∩ F₂ = {0}` is equivalent to `DG(x)|_{E₁}` mapping `E₁` bijectively onto
`range DG(x)`. -/
theorem blot_disjoint_range_iff_bijective {X E Y : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {A : X → E →L[ℝ] Y} {x₀ : X} (hA : ContinuousAt A x₀)
    {E₁ : Submodule ℝ E} (hE : IsCompl E₁ (LinearMap.ker (A x₀).toLinearMap))
    (hE₁ : IsClosed (E₁ : Set E))
    {Y₂ : Submodule ℝ Y} (hY : IsCompl (LinearMap.range (A x₀).toLinearMap) Y₂)
    (hY₁ : IsClosed ((LinearMap.range (A x₀).toLinearMap) : Set Y))
    (hY₂ : IsClosed (Y₂ : Set Y)) :
    ∀ᶠ x in 𝓝 x₀,
      (LinearMap.range (A x).toLinearMap ⊓ Y₂ = ⊥) ↔
        (Injective ((A x).comp E₁.subtypeL) ∧
          LinearMap.range ((A x).comp E₁.subtypeL).toLinearMap =
            LinearMap.range (A x).toLinearMap) :=
  Calculus.eventually_disjoint_range_iff_bijective_restrict_of_continuousAt
    hA hE hE₁ hY hY₁ hY₂

/-- **Proposition 2.7 (`\label{proposition_splits}`, L718–720)**:
every closed linear subspace `M` of a real Hilbert space `H` splits (`IsCompl M Mᗮ`, with `Mᗮ`
closed). -/
theorem hilbert_closed_subspace_splits {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (M : Submodule ℝ H) (hM : IsClosed (M : Set H)) :
    have : CompleteSpace M := hM.completeSpace_coe
    IsCompl M Mᗮ ∧ IsClosed (Mᗮ : Set H) := by
  have : CompleteSpace M := hM.completeSpace_coe
  exact ⟨M.isCompl_orthogonal, Submodule.isClosed_orthogonal M⟩

/-- **Remark 2.11 (`\label{remark:boundedlycompletesubseq}`, L731–748)**:
every subsequence of a boundedly-complete Schauder basis is boundedly-complete, and every Schauder
basis in a Hilbert space is boundedly-complete. -/
theorem boundedlyComplete_subsequence {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {b : SchauderBasis ℝ X} (hb : b.IsBoundedlyComplete)
    (u : ℕ → ℕ) (hu : StrictMono u) :
    (b.subsequence u hu).IsBoundedlyComplete :=
  hb.subsequence u hu

/-- **Proposition 2.12 (`\label{propozycja-izom}`, Fabian Prop. 6.9, L754–765)**:
equivalence of bounded completeness of `b`, shrinking of `b.dualBasis`, and bijectivity of
canonical evaluation `X → StrongDual ℝ (spanc b*)`. -/
theorem boundedlyComplete_duality_tfae {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (b : SchauderBasis ℝ X) :
    List.TFAE [b.IsBoundedlyComplete, b.dualBasis.IsShrinking, Bijective b.evalToDualBasisDual] :=
  b.isBoundedlyComplete_tfae

/-- **Theorem 2.15 (`\label{theorem:James}`, James's Theorem, L839–843)**:
a Banach space `X` with a Schauder basis `b` is reflexive if and only if `b` is both shrinking and
boundedly-complete. -/
theorem james_reflexive_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (b : SchauderBasis ℝ X) :
    Surjective (NormedSpace.inclusionInDoubleDual ℝ X) ↔ b.IsShrinking ∧ b.IsBoundedlyComplete :=
  b.surjective_inclusionInDoubleDual_iff

/-- **Lemma 2.1 (`\label{lemma:besseliantohilbertian}`, Holub 1970, L876–878)**:
a Schauder basis `b` of a Banach space `X` is Besselian (resp. Hilbertian) if and only if its dual
basis `b.dualBasis` is Hilbertian (resp. Besselian). -/
theorem besselian_iff_hilbertian_dualBasis {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (b : SchauderBasis ℝ X) :
    (b.IsBesselian ↔ b.dualBasis.IsHilbertian) ∧ (b.IsHilbertian ↔ b.dualBasis.IsBesselian) :=
  ⟨b.isBesselian_iff_isHilbertian_dualBasis, b.isHilbertian_iff_isBesselian_dualBasis⟩

end ClassicalExports

end

end Papers.arxiv_2112_07460
