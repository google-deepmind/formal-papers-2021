module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. C. Divi, C. V. Verhoosel, F. Auricchio,
   A. Reali, E. H. van Brummelen, "Topology-preserving Scan-based Immersed Isogeometric
   Analysis", arXiv:2106.12347, https://arxiv.org/abs/2106.12347, DOI:
   https://doi.org/10.1016/j.cma.2022.114648. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.Galerkin
public import PaperLib.NumericalAnalysis.FiniteElement.HyperrectangleSobolev.Approximation
public import PaperLib.NumericalAnalysis.Quadrature.CompositeMidpoint
public import PaperLib.NumericalAnalysis.Quadrature.GaussLegendreLobatto
public import Papers.arxiv_2106_12347.SplineSegmentation
public import Papers.arxiv_2106_12347.StokesStabilization

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.Pi

/-!
# The Isogeometric Finite Cell Method, THB-Spline Spaces, and Octree Quadrature

Formalization of Section 4 of Divi, Verhoosel, Auricchio, Reali, and van
Brummelen, *Topology-preserving Scan-based Immersed Isogeometric Analysis* (`arXiv:2106.12347`):
1. Ambient, background, interior-trimmed, and boundary meshes (`backgroundMesh`, `cutCells`,
   `activeCutCells`, `interiorBackgroundCells`, `interiorTrimmedMesh`, `boundaryTrimmedMesh`).
2. Ghost-penalty and skeleton-penalty facet meshes (`facetSetOfPair`, `skeletonFacetPairs`,
   `ghostFacetPairs`) and bridges to `StabilizedStokes`.
3. THB-spline subspaces (`thbAmbientSpan`), cellwise `FiniteElement.coordPolySubmodule` restriction,
   `restrictedSplineSubmodule`, `thbRestrictedSubmodule`, Céa's lemma, and cut-cell Strang bounds.
4. Recursive octree bisectioning (`octreeSubbox`, `octreeOpenSubbox`, volume conservation, level-set
   classification, decreasing schedule `octreeQuadOrder`, `Quadrature.gaussLegendreUnitRule`, and
   $O(4^{-\varrho_{\max}})$ midpoint + Strang error decay).
5. Concrete 2D (`d = 2`) immersed finite cell joint witness (`immersedFiniteCell_2d_witness`).

## Main declarations

- `ImmersedFiniteCell.backgroundMesh`, `ImmersedFiniteCell.cutCells`,
  `ImmersedFiniteCell.activeCutCells`, `ImmersedFiniteCell.interiorBackgroundCells`,
  `ImmersedFiniteCell.interiorTrimmedMesh`, `ImmersedFiniteCell.boundaryTrimmedMesh`,
  `ImmersedFiniteCell.biUnion_backgroundMesh_inter_eq`,
  `ImmersedFiniteCell.biUnion_cutCells_inter_frontier_eq`,
  `ImmersedFiniteCell.mem_backgroundMesh_of_isOpen_of_mem_cutCells`,
  `ImmersedFiniteCell.biUnion_voxelClosedBox_eq_imageClosedBox`,
  `ImmersedFiniteCell.biUnion_voxelBackgroundMesh_inter_eq`.
- `ImmersedFiniteCell.facetSetOfPair`, `ImmersedFiniteCell.skeletonFacetPairs`,
  `ImmersedFiniteCell.ghostFacetPairs`,
  `ImmersedFiniteCell.ghostFacetPairs_subset_skeletonFacetPairs`,
  `ImmersedFiniteCell.stokesGhostPenaltyForm_ghostFacetPairs_le_skeleton`,
  `ImmersedFiniteCell.isCoercive_immersedStokesNitscheGhost`,
  `ImmersedFiniteCell.existsUnique_immersedStokesStabilizedMixed`.
- `ImmersedFiniteCell.thbAmbientSpan`, `ImmersedFiniteCell.restrictedSplineSubmodule`,
  `ImmersedFiniteCell.thbRestrictedSubmodule`,
  `ImmersedFiniteCell.exists_coordPolySubmodule_eqOn_meshElement_of_mem_thbAmbientSpan`,
  `ImmersedFiniteCell.immersedGalerkin_wellPosed_and_cea`,
  `ImmersedFiniteCell.immersedGalerkin_symm_cea`,
  `ImmersedFiniteCell.immersedStrang_cutCellQuadrature`.
- `ImmersedFiniteCell.octreeSubbox`, `ImmersedFiniteCell.octreeOpenSubbox`,
  `ImmersedFiniteCell.sum_volume_octreeSubbox_eq`, `ImmersedFiniteCell.IsInteriorOctreeCell`,
  `ImmersedFiniteCell.IsExteriorOctreeCell`, `ImmersedFiniteCell.IsCutOctreeCell`,
  `ImmersedFiniteCell.octreeQuadOrder`, `ImmersedFiniteCell.octreeGaussLegendreRule`,
  `ImmersedFiniteCell.octreeMidpointSum`, `ImmersedFiniteCell.abs_integral_sub_octreeMidpoint_le`,
  `ImmersedFiniteCell.immersedGalerkin_octreeQuadrature_error_bound`,
  `ImmersedFiniteCell.immersedFiniteCell_2d_witness`.

## Source correspondence

- `chapters/immersogeometric_formulation.tex`, Section 4:
  Eqs. (32)–(40) and octree numerical integration.

## Formalization notes

None.
-/

public section
namespace Papers.arxiv_2106_12347.ImmersedFiniteCell
open Finset MeasureTheory Set
open scoped BigOperators InnerProductSpace

/-! ### 1. Ambient, Background, Interior-Trimmed, and Boundary Meshes -/
section Meshes
attribute [local instance 10] Classical.propDecidable
variable {d : ℕ} {ιA : Type*}

/-- Background mesh $\{K \in \mathcal{T}_{\mathcal{A}}^h \mid (K \cap \Omega).\mathrm{Nonempty}\}$.
-/
@[expose] noncomputable def backgroundMesh (cell : ιA → Set (EuclideanSpace ℝ (Fin d)))
    (T_A : Finset ιA) (Ω : Set (EuclideanSpace ℝ (Fin d))) : Finset ιA :=
  T_A.filter fun K ↦ (cell K ∩ Ω).Nonempty
theorem backgroundMesh_def (cell : ιA → Set (EuclideanSpace ℝ (Fin d)))
    (T_A : Finset ιA) (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    backgroundMesh cell T_A Ω = T_A.filter fun K ↦ (cell K ∩ Ω).Nonempty := rfl
@[simp, grind =] theorem mem_backgroundMesh {cell : ιA → Set (EuclideanSpace ℝ (Fin d))}
    {T_A : Finset ιA} {Ω : Set (EuclideanSpace ℝ (Fin d))} {K : ιA} :
    K ∈ backgroundMesh cell T_A Ω ↔ K ∈ T_A ∧ (cell K ∩ Ω).Nonempty := by simp [backgroundMesh]

/-- Ambient cells intersecting `frontier Ω`. -/
@[expose] noncomputable def cutCells (cell : ιA → Set (EuclideanSpace ℝ (Fin d)))
    (T_A : Finset ιA) (Ω : Set (EuclideanSpace ℝ (Fin d))) : Finset ιA :=
  T_A.filter fun K ↦ (cell K ∩ frontier Ω).Nonempty
theorem cutCells_def (cell : ιA → Set (EuclideanSpace ℝ (Fin d)))
    (T_A : Finset ιA) (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    cutCells cell T_A Ω = T_A.filter fun K ↦ (cell K ∩ frontier Ω).Nonempty := rfl
@[simp, grind =] theorem mem_cutCells {cell : ιA → Set (EuclideanSpace ℝ (Fin d))}
    {T_A : Finset ιA} {Ω : Set (EuclideanSpace ℝ (Fin d))} {K : ιA} :
    K ∈ cutCells cell T_A Ω ↔ K ∈ T_A ∧ (cell K ∩ frontier Ω).Nonempty := by simp [cutCells]

/-- Active cut cells in `backgroundMesh` intersecting `frontier Ω`. -/
@[expose] noncomputable def activeCutCells (cell : ιA → Set (EuclideanSpace ℝ (Fin d)))
    (T_A : Finset ιA) (Ω : Set (EuclideanSpace ℝ (Fin d))) : Finset ιA :=
  (backgroundMesh cell T_A Ω).filter fun K ↦ (cell K ∩ frontier Ω).Nonempty
theorem activeCutCells_def (cell : ιA → Set (EuclideanSpace ℝ (Fin d)))
    (T_A : Finset ιA) (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    activeCutCells cell T_A Ω =
      (backgroundMesh cell T_A Ω).filter fun K ↦ (cell K ∩ frontier Ω).Nonempty := rfl

/-- Background cells disjoint from `frontier Ω`. -/
@[expose] noncomputable def interiorBackgroundCells (cell : ιA → Set (EuclideanSpace ℝ (Fin d)))
    (T_A : Finset ιA) (Ω : Set (EuclideanSpace ℝ (Fin d))) : Finset ιA :=
  (backgroundMesh cell T_A Ω).filter fun K ↦ ¬ (cell K ∩ frontier Ω).Nonempty
theorem interiorBackgroundCells_def (cell : ιA → Set (EuclideanSpace ℝ (Fin d)))
    (T_A : Finset ιA) (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    interiorBackgroundCells cell T_A Ω =
      (backgroundMesh cell T_A Ω).filter fun K ↦ ¬ (cell K ∩ frontier Ω).Nonempty := rfl

/-- Interior trimmed mesh $\{K \cap \Omega \mid K \in \mathcal{T}_{\mathcal{A}}^h\}$. -/
@[expose] noncomputable def interiorTrimmedMesh (cell : ιA → Set (EuclideanSpace ℝ (Fin d)))
    (T_A : Finset ιA) (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    Finset (Set (EuclideanSpace ℝ (Fin d))) := T_A.image fun K ↦ cell K ∩ Ω
theorem interiorTrimmedMesh_def (cell : ιA → Set (EuclideanSpace ℝ (Fin d)))
    (T_A : Finset ιA) (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    interiorTrimmedMesh cell T_A Ω = T_A.image fun K ↦ cell K ∩ Ω := rfl
@[simp, grind =] theorem mem_interiorTrimmedMesh {cell : ιA → Set (EuclideanSpace ℝ (Fin d))}
    {T_A : Finset ιA} {Ω S : Set (EuclideanSpace ℝ (Fin d))} :
    S ∈ interiorTrimmedMesh cell T_A Ω ↔ ∃ K ∈ T_A, cell K ∩ Ω = S := by simp [interiorTrimmedMesh]

/-- Boundary trimmed mesh $\{K \cap \partial\Omega \mid K \in \mathcal{T}_{\mathcal{A}}^h\}$. -/
@[expose] noncomputable def boundaryTrimmedMesh (cell : ιA → Set (EuclideanSpace ℝ (Fin d)))
    (T_A : Finset ιA) (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    Finset (Set (EuclideanSpace ℝ (Fin d))) := T_A.image fun K ↦ cell K ∩ frontier Ω
theorem boundaryTrimmedMesh_def (cell : ιA → Set (EuclideanSpace ℝ (Fin d)))
    (T_A : Finset ιA) (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    boundaryTrimmedMesh cell T_A Ω = T_A.image fun K ↦ cell K ∩ frontier Ω := rfl
@[simp, grind =] theorem mem_boundaryTrimmedMesh {cell : ιA → Set (EuclideanSpace ℝ (Fin d))}
    {T_A : Finset ιA} {Ω S : Set (EuclideanSpace ℝ (Fin d))} :
    S ∈ boundaryTrimmedMesh cell T_A Ω ↔ ∃ K ∈ T_A, cell K ∩ frontier Ω = S := by
  simp [boundaryTrimmedMesh]

private lemma biUnion_filter_inter_eq {cell : ιA → Set (EuclideanSpace ℝ (Fin d))}
    {T_A : Finset ιA} {S : Set (EuclideanSpace ℝ (Fin d))} (h : S ⊆ ⋃ K ∈ T_A, cell K) :
    (⋃ K ∈ T_A.filter fun K ↦ (cell K ∩ S).Nonempty, cell K ∩ S) = S := by
  ext x; simp only [Set.mem_iUnion, Set.mem_inter_iff, Finset.mem_filter, exists_prop]
  refine ⟨fun ⟨_, _, _, hxS⟩ ↦ hxS, fun hxS ↦ ?_⟩
  obtain ⟨K, hKT, hxK⟩ := by simpa only [Set.mem_iUnion, exists_prop] using h hxS
  exact ⟨K, ⟨hKT, ⟨x, hxK, hxS⟩⟩, hxK, hxS⟩

private lemma biUnion_image_inter_eq {cell : ιA → Set (EuclideanSpace ℝ (Fin d))}
    {T_A : Finset ιA} {S : Set (EuclideanSpace ℝ (Fin d))} (h : S ⊆ ⋃ K ∈ T_A, cell K) :
    (⋃ B ∈ T_A.image fun K ↦ cell K ∩ S, B) = S := by
  ext x; simp only [Set.mem_iUnion, Finset.mem_image, exists_prop]
  refine ⟨fun ⟨_, ⟨_, _, rfl⟩, _, hxS⟩ ↦ hxS, fun hxS ↦ ?_⟩
  obtain ⟨K, hKT, hxK⟩ := by simpa only [Set.mem_iUnion, exists_prop] using h hxS
  exact ⟨cell K ∩ S, ⟨K, hKT, rfl⟩, hxK, hxS⟩

/-- Exact cover identity: when `T_A` covers `Ω`, trimmed background cells cover `Ω`. -/
theorem biUnion_backgroundMesh_inter_eq {cell : ιA → Set (EuclideanSpace ℝ (Fin d))}
    {T_A : Finset ιA} {Ω : Set (EuclideanSpace ℝ (Fin d))} (hcover : Ω ⊆ ⋃ K ∈ T_A, cell K) :
    (⋃ K ∈ backgroundMesh cell T_A Ω, cell K ∩ Ω) = Ω := biUnion_filter_inter_eq hcover

/-- Exact cover identity for `interiorTrimmedMesh` when `T_A` covers `Ω`. -/
theorem biUnion_interiorTrimmedMesh_eq {cell : ιA → Set (EuclideanSpace ℝ (Fin d))}
    {T_A : Finset ιA} {Ω : Set (EuclideanSpace ℝ (Fin d))} (hcover : Ω ⊆ ⋃ K ∈ T_A, cell K) :
    (⋃ S ∈ interiorTrimmedMesh cell T_A Ω, S) = Ω := biUnion_image_inter_eq hcover

/-- Exact boundary cover identity: when `T_A` covers `frontier Ω`, cut cells cover `frontier Ω`. -/
theorem biUnion_cutCells_inter_frontier_eq {cell : ιA → Set (EuclideanSpace ℝ (Fin d))}
    {T_A : Finset ιA} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hcover : frontier Ω ⊆ ⋃ K ∈ T_A, cell K) :
    (⋃ K ∈ cutCells cell T_A Ω, cell K ∩ frontier Ω) = frontier Ω :=
  biUnion_filter_inter_eq hcover

/-- Exact boundary cover identity for `boundaryTrimmedMesh` when `T_A` covers `frontier Ω`. -/
theorem biUnion_boundaryTrimmedMesh_eq {cell : ιA → Set (EuclideanSpace ℝ (Fin d))}
    {T_A : Finset ιA} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hcover : frontier Ω ⊆ ⋃ K ∈ T_A, cell K) :
    (⋃ S ∈ boundaryTrimmedMesh cell T_A Ω, S) = frontier Ω := biUnion_image_inter_eq hcover

/-- Every open cell intersecting `frontier Ω` belongs to `backgroundMesh`. -/
theorem mem_backgroundMesh_of_isOpen_of_mem_cutCells
    {cell : ιA → Set (EuclideanSpace ℝ (Fin d))} {T_A : Finset ιA}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {K : ιA} (hK_open : IsOpen (cell K))
    (hcut : K ∈ cutCells cell T_A Ω) : K ∈ backgroundMesh cell T_A Ω := by
  rw [mem_cutCells] at hcut; rw [mem_backgroundMesh]; obtain ⟨x, hxK, hxf⟩ := hcut.2
  exact ⟨hcut.1, mem_closure_iff.mp (frontier_subset_closure hxf) (cell K) hK_open hxK⟩

/-- Every preconnected background cell of an open domain `Ω` not in `cutCells` lies in `Ω`. -/
theorem cell_subset_of_mem_backgroundMesh_not_mem_cutCells
    {cell : ιA → Set (EuclideanSpace ℝ (Fin d))} {T_A : Finset ιA}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω) {K : ιA}
    (hconn : IsPreconnected (cell K)) (hbg : K ∈ backgroundMesh cell T_A Ω)
    (hncut : K ∉ cutCells cell T_A Ω) : cell K ⊆ Ω := by
  rw [mem_backgroundMesh] at hbg; rw [mem_cutCells, not_and] at hncut
  have hdisj : cell K ∩ frontier Ω = ∅ := Set.not_nonempty_iff_eq_empty.mp (hncut hbg.1)
  have hcov : cell K ⊆ Ω ∪ (closure Ω)ᶜ := fun x hxK ↦ by
    by_cases hxΩ : x ∈ Ω
    · exact Or.inl hxΩ
    · right; intro hxcl
      have he : x ∈ cell K ∩ frontier Ω := ⟨hxK, ⟨hxcl, by rwa [hΩ.interior_eq]⟩⟩
      rw [hdisj] at he; exact he
  rcases hconn.subset_or_subset hΩ isClosed_closure.isOpen_compl
      (Set.disjoint_compl_right_iff_subset.mpr subset_closure) hcov with hsub | hsub
  · exact hsub
  · obtain ⟨x, hxK, hxΩ⟩ := hbg.2; exact absurd (subset_closure hxΩ) (hsub hxK)

/-- Exact closed cover of `imageClosedBox dims Δ` by closed Cartesian voxel cells. -/
theorem biUnion_voxelClosedBox_eq_imageClosedBox (dims : Fin d → ℕ) {Δ : Fin d → ℝ}
    (hdims : ∀ r, 0 < dims r) (hΔ : ∀ r, 0 < Δ r) :
    (⋃ v ∈ ImageSegmentation.voxelMesh dims, ImageSegmentation.voxelClosedBox Δ v) =
      ImageSegmentation.imageClosedBox dims Δ := by
  ext x; simp only [Set.mem_iUnion, ImageSegmentation.voxelMesh_def, Finset.mem_univ,
    exists_true_left, ImageSegmentation.mem_voxelClosedBox, ImageSegmentation.mem_imageClosedBox,
    ImageSegmentation.imageLength_apply]
  refine ⟨fun ⟨v, hv⟩ r ↦ ⟨(mul_nonneg (hΔ r).le (Nat.cast_nonneg _)).trans (hv r).1,
    (hv r).2.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast (v r).isLt) (hΔ r).le)⟩,
    fun hx ↦ ?_⟩
  choose v hv using fun r ↦ show ∃ kr : Fin (dims r),
      Δ r * (kr.val : ℝ) ≤ x r ∧ x r ≤ Δ r * ((kr.val : ℝ) + 1) from by
    have hr := hx r; rcases eq_or_lt_of_le hr.2 with htop | hlt
    · refine ⟨⟨dims r - 1, Nat.sub_lt (hdims r) zero_lt_one⟩,
        htop ▸ mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le (dims r) 1) (hΔ r).le, ?_⟩
      have hadd1 : ((dims r - 1 : ℕ) : ℝ) + 1 = dims r := by have := hdims r; norm_cast; omega
      rw [htop, hadd1]
    · have hnn : 0 ≤ x r / Δ r := div_nonneg hr.1 (hΔ r).le
      have hlt' : x r / Δ r < dims r := by rw [div_lt_iff₀ (hΔ r), mul_comm]; exact hlt
      exact ⟨⟨Nat.floor (x r / Δ r), Nat.lt_of_not_ge fun hge ↦ absurd ((Nat.cast_le.mpr hge).trans
        (Nat.floor_le hnn)) (not_le_of_gt hlt')⟩, (le_div_iff₀' (hΔ r)).mp (Nat.floor_le hnn),
        ((div_lt_iff₀' (hΔ r)).mp (Nat.lt_floor_add_one (x r / Δ r))).le⟩
  exact ⟨v, hv⟩

/-- Instantiation of `backgroundMesh` on a Cartesian voxel grid when `Ω ⊆ imageClosedBox dims Δ`. -/
theorem biUnion_voxelBackgroundMesh_inter_eq (dims : Fin d → ℕ) {Δ : Fin d → ℝ}
    (hdims : ∀ r, 0 < dims r) (hΔ : ∀ r, 0 < Δ r) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : Ω ⊆ ImageSegmentation.imageClosedBox dims Δ) :
    (⋃ v ∈ backgroundMesh (ImageSegmentation.voxelClosedBox Δ)
        (ImageSegmentation.voxelMesh dims) Ω, ImageSegmentation.voxelClosedBox Δ v ∩ Ω) = Ω :=
  biUnion_backgroundMesh_inter_eq
    (hΩ.trans (biUnion_voxelClosedBox_eq_imageClosedBox dims hdims hΔ).symm.subset)

/-- Instantiation of `cutCells` on a Cartesian voxel grid when `Ω ⊆ imageClosedBox dims Δ`. -/
theorem biUnion_voxelCutCells_inter_frontier_eq (dims : Fin d → ℕ) {Δ : Fin d → ℝ}
    (hdims : ∀ r, 0 < dims r) (hΔ : ∀ r, 0 < Δ r) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : Ω ⊆ ImageSegmentation.imageClosedBox dims Δ) :
    (⋃ v ∈ cutCells (ImageSegmentation.voxelClosedBox Δ)
        (ImageSegmentation.voxelMesh dims) Ω,
      ImageSegmentation.voxelClosedBox Δ v ∩ frontier Ω) = frontier Ω :=
  biUnion_cutCells_inter_frontier_eq (frontier_subset_closure.trans (by
    rw [biUnion_voxelClosedBox_eq_imageClosedBox dims hdims hΔ,
      ImageSegmentation.imageClosedBox_def]
    exact (BSpline.isClosed_closedBox _ _).closure_subset_iff.mpr hΩ))
end Meshes

/-! ### 2. Ghost-Penalty and Skeleton-Penalty Facet Meshes -/
section FacetMeshes
attribute [local instance 10] Classical.propDecidable
variable {d : ℕ} {ιA : Type*}

/-- Interface facet $\partial K \cap \partial K'$ of a pair of ambient cells `p = (K, K')`. -/
@[expose] def facetSetOfPair (cell : ιA → Set (EuclideanSpace ℝ (Fin d))) (p : ιA × ιA) :
    Set (EuclideanSpace ℝ (Fin d)) := frontier (cell p.1) ∩ frontier (cell p.2)
theorem facetSetOfPair_def (cell : ιA → Set (EuclideanSpace ℝ (Fin d))) (p : ιA × ιA) :
    facetSetOfPair cell p = frontier (cell p.1) ∩ frontier (cell p.2) := rfl
@[simp, grind =] theorem mem_facetSetOfPair {cell : ιA → Set (EuclideanSpace ℝ (Fin d))}
    {p : ιA × ιA} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ facetSetOfPair cell p ↔ x ∈ frontier (cell p.1) ∧ x ∈ frontier (cell p.2) := Iff.rfl

/-- Skeleton facet pairs $\{(K, K') \in \mathcal{T}^h \times \mathcal{T}^h \mid K \neq K' \land
(\partial K \cap \partial K').\mathrm{Nonempty}\}$. -/
@[expose] noncomputable def skeletonFacetPairs (cell : ιA → Set (EuclideanSpace ℝ (Fin d)))
    (T_A : Finset ιA) (Ω : Set (EuclideanSpace ℝ (Fin d))) : Finset (ιA × ιA) :=
  (backgroundMesh cell T_A Ω ×ˢ backgroundMesh cell T_A Ω).filter fun p ↦
    p.1 ≠ p.2 ∧ (facetSetOfPair cell p).Nonempty
theorem skeletonFacetPairs_def (cell : ιA → Set (EuclideanSpace ℝ (Fin d)))
    (T_A : Finset ιA) (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    skeletonFacetPairs cell T_A Ω =
      (backgroundMesh cell T_A Ω ×ˢ backgroundMesh cell T_A Ω).filter fun p ↦
        p.1 ≠ p.2 ∧ (facetSetOfPair cell p).Nonempty := rfl
@[simp, grind =] theorem mem_skeletonFacetPairs {cell : ιA → Set (EuclideanSpace ℝ (Fin d))}
    {T_A : Finset ιA} {Ω : Set (EuclideanSpace ℝ (Fin d))} {p : ιA × ιA} :
    p ∈ skeletonFacetPairs cell T_A Ω ↔ p.1 ∈ backgroundMesh cell T_A Ω ∧
      p.2 ∈ backgroundMesh cell T_A Ω ∧ p.1 ≠ p.2 ∧ (facetSetOfPair cell p).Nonempty := by
  simp [skeletonFacetPairs, Finset.mem_product, and_assoc]

/-- Ghost facet pairs: skeleton facet pairs `(K, K')` with `(cell K ∩ frontier Ω).Nonempty`. -/
@[expose] noncomputable def ghostFacetPairs (cell : ιA → Set (EuclideanSpace ℝ (Fin d)))
    (T_A : Finset ιA) (Ω : Set (EuclideanSpace ℝ (Fin d))) : Finset (ιA × ιA) :=
  (skeletonFacetPairs cell T_A Ω).filter fun p ↦ (cell p.1 ∩ frontier Ω).Nonempty
theorem ghostFacetPairs_def (cell : ιA → Set (EuclideanSpace ℝ (Fin d)))
    (T_A : Finset ιA) (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    ghostFacetPairs cell T_A Ω =
      (skeletonFacetPairs cell T_A Ω).filter fun p ↦ (cell p.1 ∩ frontier Ω).Nonempty := rfl
@[simp, grind =] theorem mem_ghostFacetPairs {cell : ιA → Set (EuclideanSpace ℝ (Fin d))}
    {T_A : Finset ιA} {Ω : Set (EuclideanSpace ℝ (Fin d))} {p : ιA × ιA} :
    p ∈ ghostFacetPairs cell T_A Ω ↔
      p ∈ skeletonFacetPairs cell T_A Ω ∧ (cell p.1 ∩ frontier Ω).Nonempty := by
  simp [ghostFacetPairs]

/-- Every ghost facet pair belongs to `skeletonFacetPairs`. -/
theorem ghostFacetPairs_subset_skeletonFacetPairs
    (cell : ιA → Set (EuclideanSpace ℝ (Fin d))) (T_A : Finset ιA)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    ghostFacetPairs cell T_A Ω ⊆ skeletonFacetPairs cell T_A Ω := Finset.filter_subset _ _

section StabilizedStokesBridge
open StabilizedStokes
variable {V Q Hs HD : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]
  [NormedAddCommGroup Hs] [InnerProductSpace ℝ Hs] [NormedAddCommGroup HD] [InnerProductSpace ℝ HD]

/-- Monotonicity of `StabilizedStokes.stokesGhostPenaltyForm` from `ghostFacetPairs` to
`skeletonFacetPairs`. -/
theorem stokesGhostPenaltyForm_ghostFacetPairs_le_skeleton
    {Hg : ιA × ιA → Type*} [∀ p, NormedAddCommGroup (Hg p)] [∀ p, InnerProductSpace ℝ (Hg p)]
    (cell : ιA → Set (EuclideanSpace ℝ (Fin d))) (T_A : Finset ιA)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) {μ γTilde h : ℝ} (hμ : 0 ≤ μ) (hγ : 0 ≤ γTilde)
    (hh : 0 ≤ h) (k : ℕ) (Jg : ∀ p : ιA × ιA, V →L[ℝ] Hg p) (u : V) :
    0 ≤ stokesGhostPenaltyForm μ γTilde h k (ghostFacetPairs cell T_A Ω) Jg u u ∧
      stokesGhostPenaltyForm μ γTilde h k (ghostFacetPairs cell T_A Ω) Jg u u ≤
        stokesGhostPenaltyForm μ γTilde h k (skeletonFacetPairs cell T_A Ω) Jg u u := by
  refine ⟨stokesGhostPenaltyForm_self_nonneg hμ hγ hh k _ Jg u, ?_⟩
  simp only [stokesGhostPenaltyForm_apply]
  exact Finset.sum_le_sum_of_subset_of_nonneg (ghostFacetPairs_subset_skeletonFacetPairs cell T_A Ω)
    fun p _ _ ↦ by rw [real_inner_self_eq_norm_sq]; positivity

/-- Kernel characterization of `StabilizedStokes.stokesSkeletonPenaltyForm` on
`skeletonFacetPairs` and induced vanishing on `ghostFacetPairs`. -/
theorem mem_ker_stokesSkeletonPenaltyForm_skeletonFacetPairs_iff
    {Hsk : ιA × ιA → Type*} [∀ p, NormedAddCommGroup (Hsk p)] [∀ p, InnerProductSpace ℝ (Hsk p)]
    (cell : ιA → Set (EuclideanSpace ℝ (Fin d))) (T_A : Finset ιA)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) {μ γ h : ℝ} (hμ : 0 < μ) (hγ : 0 < γ) (hh : 0 < h)
    (k : ℕ) (Js : ∀ p : ιA × ιA, Q →L[ℝ] Hsk p) (q : Q) :
    (q ∈ (stokesSkeletonPenaltyForm μ γ h k (skeletonFacetPairs cell T_A Ω) Js).ker ↔
      ∀ p ∈ skeletonFacetPairs cell T_A Ω, Js p q = 0) ∧
    (q ∈ (stokesSkeletonPenaltyForm μ γ h k (skeletonFacetPairs cell T_A Ω) Js).ker →
      ∀ p ∈ ghostFacetPairs cell T_A Ω, Js p q = 0) := by
  have hiff := mem_ker_stokesSkeletonPenaltyForm_iff hμ hγ hh k (skeletonFacetPairs cell T_A Ω) Js q
  exact ⟨hiff, fun hq p hp ↦ hiff.mp hq p (ghostFacetPairs_subset_skeletonFacetPairs cell T_A Ω hp)⟩

/-- Coercivity of the immersed Nitsche–ghost Stokes primal form over `ghostFacetPairs`. -/
theorem isCoercive_immersedStokesNitscheGhost
    {Hg : ιA × ιA → Type*} [∀ p, NormedAddCommGroup (Hg p)] [∀ p, InnerProductSpace ℝ (Hg p)]
    (cell : ιA → Set (EuclideanSpace ℝ (Fin d))) (T_A : Finset ιA)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) {μ β γTilde h C_tr c_K : ℝ} (k : ℕ)
    (E : V →L[ℝ] Hs) (S_D T_D : V →L[ℝ] HD) (Jg : ∀ p : ιA × ιA, V →L[ℝ] Hg p)
    (hμ : 0 < μ) (hh : 0 < h) (hγ : 0 ≤ γTilde) (hCtr : 0 < C_tr) (hcK : 0 < c_K)
    (hβ : 4 * C_tr < β)
    (htrace : ∀ u : V, ‖S_D u‖ ^ 2 ≤ C_tr * h⁻¹ * (‖E u‖ ^ 2 +
      μ⁻¹ * stokesGhostPenaltyForm μ γTilde h k (ghostFacetPairs cell T_A Ω) Jg u u))
    (hkorn : ∀ u : V, c_K * ‖u‖ ^ 2 ≤ ‖E u‖ ^ 2 + h⁻¹ * ‖T_D u‖ ^ 2 +
      μ⁻¹ * stokesGhostPenaltyForm μ γTilde h k (ghostFacetPairs cell T_A Ω) Jg u u) :
    IsCoercive (stokesNitschePrimalForm μ β h E S_D T_D +
      stokesGhostPenaltyForm μ γTilde h k (ghostFacetPairs cell T_A Ω) Jg) :=
  isCoercive_stokesNitscheGhostForm k (ghostFacetPairs cell T_A Ω) E S_D T_D Jg
    hμ hh hγ hCtr hcK hβ htrace hkorn

/-- Well-posedness of the immersed mixed Nitsche–ghost–skeleton Stokes formulation over
`ghostFacetPairs` and `skeletonFacetPairs` on complete Hilbert spaces `V` and `Q`. -/
theorem existsUnique_immersedStokesStabilizedMixed [CompleteSpace V] [CompleteSpace Q]
    {Hg Hsk : ιA × ιA → Type*}
    [∀ p, NormedAddCommGroup (Hg p)] [∀ p, InnerProductSpace ℝ (Hg p)]
    [∀ p, NormedAddCommGroup (Hsk p)] [∀ p, InnerProductSpace ℝ (Hsk p)]
    (cell : ιA → Set (EuclideanSpace ℝ (Fin d))) (T_A : Finset ιA)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) {μ β γ γTilde h C_tr c_K δ β_inf : ℝ} (k : ℕ)
    (E : V →L[ℝ] Hs) (S_D T_D : V →L[ℝ] HD) (Jg : ∀ p : ιA × ιA, V →L[ℝ] Hg p)
    (Js : ∀ p : ιA × ιA, Q →L[ℝ] Hsk p) (b_h : Q →L[ℝ] V →L[ℝ] ℝ)
    (hμ : 0 < μ) (hh : 0 < h) (hγ : 0 ≤ γ) (hγT : 0 ≤ γTilde) (hCtr : 0 < C_tr)
    (hcK : 0 < c_K) (hβ : 4 * C_tr < β)
    (htrace : ∀ u : V, ‖S_D u‖ ^ 2 ≤ C_tr * h⁻¹ * (‖E u‖ ^ 2 +
      μ⁻¹ * stokesGhostPenaltyForm μ γTilde h k (ghostFacetPairs cell T_A Ω) Jg u u))
    (hkorn : ∀ u : V, c_K * ‖u‖ ^ 2 ≤ ‖E u‖ ^ 2 + h⁻¹ * ‖T_D u‖ ^ 2 +
      μ⁻¹ * stokesGhostPenaltyForm μ γTilde h k (ghostFacetPairs cell T_A Ω) Jg u u)
    (hδ : 0 < δ)
    (hs_coer : ∀ p₀ ∈ b_h.ker, δ * ‖p₀‖ ^ 2 ≤
      stokesSkeletonPenaltyForm μ γ h k (skeletonFacetPairs cell T_A Ω) Js p₀ p₀)
    (hb : b_h.bOnKerOrth.SatisfiesInfSupWith β_inf) (l : StrongDual ℝ V) (g : StrongDual ℝ Q) :
    let a_h := stokesNitschePrimalForm μ β h E S_D T_D +
      stokesGhostPenaltyForm μ γTilde h k (ghostFacetPairs cell T_A Ω) Jg
    let s_skel := stokesSkeletonPenaltyForm μ γ h k (skeletonFacetPairs cell T_A Ω) Js
    ∃! up : V × Q, (∀ v : V, a_h up.1 v + b_h up.2 v = l v) ∧
      (∀ q : Q, b_h q up.1 - s_skel up.2 q = -g q) := by
  intro a_h s_skel
  obtain ⟨α, hα, ha_coer⟩ := isCoercive_immersedStokesNitscheGhost cell T_A Ω k E S_D T_D Jg
    hμ hh hγT hCtr hcK hβ htrace hkorn
  exact existsUnique_stokesStabilizedMixed (fun u v ↦ by
    simp only [a_h, add_apply, stokesNitschePrimalForm_symm, stokesGhostPenaltyForm_symm])
    hα (fun u ↦ by rw [sq, ← mul_assoc]; exact ha_coer u)
    (fun p q ↦ stokesSkeletonPenaltyForm_symm μ γ h k _ Js p q)
    (fun p ↦ stokesSkeletonPenaltyForm_self_nonneg hμ hγ hh.le k _ Js p) hδ hs_coer hb l g
end StabilizedStokesBridge
end FacetMeshes

/-! ### 3. THB-Spline Subspaces, Restricted Spaces, and Galerkin/Strang Theory -/
section SplineSpacesAndGalerkin
variable {d : ℕ}

/-- Ambient THB-spline space $S_{\alpha}^{\mathbf{p}}(\mathcal{A})$ spanned by `BSpline.truncBasis`.
-/
@[expose] noncomputable def thbAmbientSpan (Ω_thb : ℕ → Set (EuclideanSpace ℝ (Fin d)))
    (k₀ : Fin d → ℕ → ℝ) (p m₀ : Fin d → ℕ) (L : ℕ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ) :=
  Submodule.span ℝ (Set.range fun s : BSpline.THBIndex Ω_thb k₀ p m₀ L ↦
    BSpline.truncBasis Ω_thb k₀ p m₀ L s.1.1.val (fun i ↦ (s.1.2 i).val))
theorem thbAmbientSpan_def (Ω_thb : ℕ → Set (EuclideanSpace ℝ (Fin d)))
    (k₀ : Fin d → ℕ → ℝ) (p m₀ : Fin d → ℕ) (L : ℕ) :
    thbAmbientSpan Ω_thb k₀ p m₀ L =
      Submodule.span ℝ (Set.range fun s : BSpline.THBIndex Ω_thb k₀ p m₀ L ↦
        BSpline.truncBasis Ω_thb k₀ p m₀ L s.1.1.val (fun i ↦ (s.1.2 i).val)) := rfl

/-- Finite-dimensionality of `thbAmbientSpan`. -/
scoped instance finiteDimensional_thbAmbientSpan (Ω_thb : ℕ → Set (EuclideanSpace ℝ (Fin d)))
    (k₀ : Fin d → ℕ → ℝ) (p m₀ : Fin d → ℕ) (L : ℕ) :
    FiniteDimensional ℝ (thbAmbientSpan Ω_thb k₀ p m₀ L) :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

/-- Global linear independence of the selected THB-spline basis in `EuclideanSpace ℝ (Fin d) → ℝ`.
-/
theorem linearIndependent_truncBasis_global
    {Ω_thb : ℕ → Set (EuclideanSpace ℝ (Fin d))} {k₀ : Fin d → ℕ → ℝ} {p m₀ : Fin d → ℕ}
    {a b : Fin d → ℝ} (hk₀ : ∀ i, BSpline.IsSimpleOpenKnot (k₀ i) (p i) (m₀ i) (a i) (b i))
    (L : ℕ) (hΩ_nested : ∀ r < L, Ω_thb (r + 1) ⊆ Ω_thb r)
    (hΩ_closed : ∀ r ≤ L, IsClosed (Ω_thb r)) :
    LinearIndependent ℝ (fun s : BSpline.THBIndex Ω_thb k₀ p m₀ L ↦
      BSpline.truncBasis Ω_thb k₀ p m₀ L s.1.1.val (fun i ↦ (s.1.2 i).val)) := by
  have : Fintype (BSpline.THBIndex Ω_thb k₀ p m₀ L) := Fintype.ofFinite _
  rw [Fintype.linearIndependent_iff]; intro c hc
  exact Fintype.linearIndependent_iff.mp
    (BSpline.linearIndependent_truncBasis hk₀ L hΩ_nested hΩ_closed) c
    (by ext ⟨x, _⟩; simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congr_fun hc x)

/-- Exact dimension formula `finrank ℝ (thbAmbientSpan ...) = Fintype.card (THBIndex ...)`. -/
theorem finrank_thbAmbientSpan
    {Ω_thb : ℕ → Set (EuclideanSpace ℝ (Fin d))} {k₀ : Fin d → ℕ → ℝ} {p m₀ : Fin d → ℕ}
    {a b : Fin d → ℝ} (hk₀ : ∀ i, BSpline.IsSimpleOpenKnot (k₀ i) (p i) (m₀ i) (a i) (b i))
    (L : ℕ) (hΩ_nested : ∀ r < L, Ω_thb (r + 1) ⊆ Ω_thb r)
    (hΩ_closed : ∀ r ≤ L, IsClosed (Ω_thb r)) [Fintype (BSpline.THBIndex Ω_thb k₀ p m₀ L)] :
    Module.finrank ℝ (thbAmbientSpan Ω_thb k₀ p m₀ L) =
      Fintype.card (BSpline.THBIndex Ω_thb k₀ p m₀ L) :=
  finrank_span_eq_card (linearIndependent_truncBasis_global hk₀ L hΩ_nested hΩ_closed)

private lemma mul_pow_coord_mem_coordPolySubmodule {j : Fin d} {k m : ℕ} (hkm : k ≤ m)
    {r : Fin d → ℕ} (hrj : r j = 0) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : f ∈ FiniteElement.coordPolySubmodule r) :
    (fun x : EuclideanSpace ℝ (Fin d) ↦ (x j) ^ k * f x) ∈
      FiniteElement.coordPolySubmodule (Function.update r j m) := by
  rw [FiniteElement.coordPolySubmodule_def] at hf
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨α, hα, rfl⟩
    have hαj : α j = 0 := by have := hα j; omega
    rw [show (fun x : EuclideanSpace ℝ (Fin d) ↦ (x j) ^ k * FiniteElement.monomialFun α x) =
        FiniteElement.monomialFun (Function.update α j k) by
      ext x; simp only [FiniteElement.monomialFun_def]
      rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ (x i) ^ (Function.update α j k i))
          (Finset.mem_univ j), ← Finset.mul_prod_erase Finset.univ (fun i ↦ (x i) ^ (α i))
          (Finset.mem_univ j), Function.update_self, hαj, pow_zero, one_mul]
      exact congrArg _ (Finset.prod_congr rfl fun i hi ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)])]
    refine FiniteElement.monomialFun_mem_coordPolySubmodule fun i ↦ ?_
    by_cases hij : i = j <;> simp [hij, hkm, hα i]
  · rw [show (fun x : EuclideanSpace ℝ (Fin d) ↦
      (x j) ^ k * (0 : EuclideanSpace ℝ (Fin d) → ℝ) x) = 0 by ext; simp]
    exact Submodule.zero_mem _
  · intro g₁ g₂ _ _ h1 h2
    rw [show (fun x : EuclideanSpace ℝ (Fin d) ↦ (x j) ^ k * (g₁ + g₂) x) =
      (fun x ↦ (x j) ^ k * g₁ x) + (fun x ↦ (x j) ^ k * g₂ x) by ext; simp [mul_add]]
    exact Submodule.add_mem _ h1 h2
  · intro c g _ hg
    rw [show (fun x : EuclideanSpace ℝ (Fin d) ↦ (x j) ^ k * (c • g) x) =
      c • (fun x ↦ (x j) ^ k * g x) by ext; simp [mul_left_comm]]
    exact Submodule.smul_mem _ c hg

private lemma prod_eval_poly_mem_coordPolySubmodule {p : Fin d → ℕ}
    {P : Fin d → Polynomial ℝ} (hP : ∀ i, (P i).natDegree ≤ p i) :
    (fun x : EuclideanSpace ℝ (Fin d) ↦ ∏ i : Fin d, (P i).eval (x i)) ∈
      FiniteElement.coordPolySubmodule p := by
  classical
  have hS : ∀ S : Finset (Fin d),
      (fun x : EuclideanSpace ℝ (Fin d) ↦ ∏ i ∈ S, (P i).eval (x i)) ∈
        FiniteElement.coordPolySubmodule (fun i ↦ if i ∈ S then p i else 0) := by
    intro S; induction S using Finset.induction_on with
    | empty =>
      simpa [show (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) =
        FiniteElement.monomialFun (fun _ ↦ 0) by ext; simp [FiniteElement.monomialFun_def]]
        using FiniteElement.monomialFun_mem_coordPolySubmodule (p := fun _ ↦ 0) (α := fun _ ↦ 0)
          (fun _ ↦ le_rfl)
    | @insert j S hj ih =>
      have hQ : ∀ t : ℝ, (P j).eval t =
          ∑ k ∈ Finset.range ((P j).natDegree + 1), (P j).coeff k * t ^ k := fun t ↦ by
        conv_lhs => rw [(P j).as_sum_range_C_mul_X_pow]; simp [Polynomial.eval_finsetSum]
      rw [show (fun x : EuclideanSpace ℝ (Fin d) ↦ ∏ i ∈ insert j S, (P i).eval (x i)) =
          ∑ k ∈ Finset.range ((P j).natDegree + 1),
            (P j).coeff k • (fun x ↦ (x j) ^ k * ∏ i ∈ S, (P i).eval (x i)) by
        ext x; rw [Finset.prod_insert hj, hQ]
        simp only [Finset.sum_mul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_assoc],
        ← show Function.update (fun i : Fin d ↦ if i ∈ S then p i else 0) j (p j) =
          fun i ↦ if i ∈ insert j S then p i else 0 from by
          ext i; by_cases hij : i = j <;> simp [hij]]
      exact Submodule.sum_mem _ fun k hk ↦ Submodule.smul_mem _ _
        (mul_pow_coord_mem_coordPolySubmodule
          ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans (hP j)) (by simp [hj]) ih)
  simpa using hS Finset.univ

/-- Every function in `thbAmbientSpan` restricts on each finest dyadic open cell
`BSpline.meshElement` to a coordinate-degree `p` polynomial in
`FiniteElement.coordPolySubmodule p`. -/
theorem exists_coordPolySubmodule_eqOn_meshElement_of_mem_thbAmbientSpan
    {Ω_thb : ℕ → Set (EuclideanSpace ℝ (Fin d))} {k₀ : Fin d → ℕ → ℝ} {p m₀ : Fin d → ℕ}
    {a b : Fin d → ℝ} (hk₀ : ∀ i, BSpline.IsSimpleOpenKnot (k₀ i) (p i) (m₀ i) (a i) (b i))
    (L : ℕ) (e : BSpline.CellIndex p (BSpline.dyadicLastIdx p m₀ L))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : f ∈ thbAmbientSpan Ω_thb k₀ p m₀ L) :
    ∃ q : FiniteElement.coordPolySubmodule p, ∀ x ∈ BSpline.meshElement
        (BSpline.dyadicKnot k₀ p m₀ L) p (BSpline.dyadicLastIdx p m₀ L) e, f x = q.1 x := by
  let kL := BSpline.dyadicKnot k₀ p m₀ L; let mL := BSpline.dyadicLastIdx p m₀ L
  have hkL := BSpline.isSimpleOpenKnot_dyadicKnot hk₀ L
  choose gPoly hgPoly using fun q : BSpline.TensorIndex p mL ↦
    show ∃ g : FiniteElement.coordPolySubmodule p, ∀ x ∈ BSpline.meshElement kL p mL e,
      BSpline.tensorBasisOn kL p (fun i ↦ (q i).val) x = g.1 x from
    ⟨⟨fun x ↦ ∏ i : Fin d, (BSpline.basisPoly (kL i) (kL i (p i + (e i).val))
        (kL i (p i + (e i).val + 1)) (p i) ((q i).val)).eval (x i),
      prod_eval_poly_mem_coordPolySubmodule fun i ↦ BSpline.natDegree_basisPoly_le _ _ _ _ _⟩,
      fun x hx ↦ by
        rw [BSpline.meshElement_def] at hx; rw [BSpline.tensorBasisOn_apply]
        exact Finset.prod_congr rfl fun i _ ↦ BSpline.basis_eq_eval_basisPoly
          (fun u ↦ (le_or_gt u (p i + (e i).val)).imp ((hkL i).monotone ·) ((hkL i).monotone ·))
          (p i) ((q i).val) (hx i)⟩
  refine Submodule.span_induction ?_ ⟨0, fun _ _ ↦ rfl⟩ ?_ ?_ hf
  · rintro _ ⟨s, rfl⟩
    refine ⟨∑ q : BSpline.TensorIndex p mL,
      BSpline.truncCoeff Ω_thb k₀ p m₀ s.1.1.val (fun i ↦ (s.1.2 i).val) L
        (fun i ↦ (q i).val) • gPoly q, fun x hx ↦ ?_⟩
    dsimp only; rw [BSpline.truncBasis_apply]
    simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun q _ ↦ congrArg _ (hgPoly q x hx)
  · rintro _ _ _ _ ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩; exact ⟨q₁ + q₂, fun x hx ↦ by simp [hq₁ x hx, hq₂ x hx]⟩
  · rintro c _ _ ⟨q₁, hq₁⟩; exact ⟨c • q₁, fun x hx ↦ by simp [hq₁ x hx]⟩

/-- Uniform-degree `k` specialization matching `S^k_α(𝒜)` on every finest dyadic cell. -/
theorem exists_coordPolySubmodule_deg_eqOn_meshElement
    {Ω_thb : ℕ → Set (EuclideanSpace ℝ (Fin d))} {k₀ : Fin d → ℕ → ℝ} {k : ℕ} {m₀ : Fin d → ℕ}
    {a b : Fin d → ℝ} (hk₀ : ∀ i, BSpline.IsSimpleOpenKnot (k₀ i) k (m₀ i) (a i) (b i))
    (L : ℕ) (e : BSpline.CellIndex (fun _ ↦ k) (BSpline.dyadicLastIdx (fun _ ↦ k) m₀ L))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : f ∈ thbAmbientSpan Ω_thb k₀ (fun _ ↦ k) m₀ L) :
    ∃ q : FiniteElement.coordPolySubmodule (fun _ : Fin d ↦ k),
      ∀ x ∈ BSpline.meshElement (BSpline.dyadicKnot k₀ (fun _ ↦ k) m₀ L) (fun _ ↦ k)
          (BSpline.dyadicLastIdx (fun _ ↦ k) m₀ L) e, f x = q.1 x :=
  exists_coordPolySubmodule_eqOn_meshElement_of_mem_thbAmbientSpan hk₀ L e hf

/-- Restricted space $W^h = V^h = \{N|_{\Omega} \mid N \in W_{\mathcal{A}}\}$ on `Ω`. -/
@[expose] def restrictedSplineSubmodule (W_A : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ))
    (Ω : Set (EuclideanSpace ℝ (Fin d))) : Submodule ℝ (Ω → ℝ) :=
  W_A.map (LinearMap.funLeft ℝ ℝ Subtype.val)
theorem restrictedSplineSubmodule_def (W_A : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ))
    (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    restrictedSplineSubmodule W_A Ω = W_A.map (LinearMap.funLeft ℝ ℝ Subtype.val) := rfl
@[simp, grind =] theorem mem_restrictedSplineSubmodule
    {W_A : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {v : Ω → ℝ} : v ∈ restrictedSplineSubmodule W_A Ω ↔ ∃ N ∈ W_A, (fun x : Ω ↦ N x.1) = v := by
  rw [restrictedSplineSubmodule, Submodule.mem_map]; rfl

/-- Finite-dimensionality of `restrictedSplineSubmodule` when `W_A` is finite-dimensional. -/
scoped instance finiteDimensional_restrictedSplineSubmodule
    (W_A : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)) [FiniteDimensional ℝ W_A]
    (Ω : Set (EuclideanSpace ℝ (Fin d))) : FiniteDimensional ℝ (restrictedSplineSubmodule W_A Ω) :=
  Module.Finite.map W_A (LinearMap.funLeft ℝ ℝ Subtype.val)

/-- Dimension upper bound `finrank ℝ (restrictedSplineSubmodule W_A Ω) ≤ finrank ℝ W_A`. -/
theorem finrank_restrictedSplineSubmodule_le
    (W_A : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)) [FiniteDimensional ℝ W_A]
    (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    Module.finrank ℝ (restrictedSplineSubmodule W_A Ω) ≤ Module.finrank ℝ W_A :=
  Submodule.finrank_map_le _ _

/-- Restricted THB-spline finite element space $W^h = V^h$ over `Ω`. -/
@[expose] noncomputable def thbRestrictedSubmodule (Ω_thb : ℕ → Set (EuclideanSpace ℝ (Fin d)))
    (k₀ : Fin d → ℕ → ℝ) (p m₀ : Fin d → ℕ) (L : ℕ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) : Submodule ℝ (Ω → ℝ) :=
  restrictedSplineSubmodule (thbAmbientSpan Ω_thb k₀ p m₀ L) Ω
theorem thbRestrictedSubmodule_def (Ω_thb : ℕ → Set (EuclideanSpace ℝ (Fin d)))
    (k₀ : Fin d → ℕ → ℝ) (p m₀ : Fin d → ℕ) (L : ℕ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    thbRestrictedSubmodule Ω_thb k₀ p m₀ L Ω =
      restrictedSplineSubmodule (thbAmbientSpan Ω_thb k₀ p m₀ L) Ω := rfl

/-- Finite-dimensionality of `thbRestrictedSubmodule`. -/
scoped instance finiteDimensional_thbRestrictedSubmodule
    (Ω_thb : ℕ → Set (EuclideanSpace ℝ (Fin d)))
    (k₀ : Fin d → ℕ → ℝ) (p m₀ : Fin d → ℕ) (L : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    FiniteDimensional ℝ (thbRestrictedSubmodule Ω_thb k₀ p m₀ L Ω) :=
  finiteDimensional_restrictedSplineSubmodule _ _

/-- Span generation of `thbRestrictedSubmodule` by restricted THB-spline basis functions. -/
theorem thbRestrictedSubmodule_eq_span_range (Ω_thb : ℕ → Set (EuclideanSpace ℝ (Fin d)))
    (k₀ : Fin d → ℕ → ℝ) (p m₀ : Fin d → ℕ) (L : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    thbRestrictedSubmodule Ω_thb k₀ p m₀ L Ω =
      Submodule.span ℝ (Set.range fun s : BSpline.THBIndex Ω_thb k₀ p m₀ L ↦
        fun x : Ω ↦ BSpline.truncBasis Ω_thb k₀ p m₀ L s.1.1.val (fun i ↦ (s.1.2 i).val) x.1) := by
  rw [thbRestrictedSubmodule, restrictedSplineSubmodule, thbAmbientSpan, Submodule.map_span]
  congr 1; ext v; simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]; rfl

/-- Active-support span generation: `thbRestrictedSubmodule` is generated solely by those
`s : BSpline.THBIndex` whose closed support meets `Ω`. -/
theorem thbRestrictedSubmodule_eq_span_active
    {Ω_thb : ℕ → Set (EuclideanSpace ℝ (Fin d))} {k₀ : Fin d → ℕ → ℝ} {p m₀ : Fin d → ℕ}
    {a b : Fin d → ℝ} (hk₀ : ∀ i, BSpline.IsSimpleOpenKnot (k₀ i) (p i) (m₀ i) (a i) (b i))
    (L : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    thbRestrictedSubmodule Ω_thb k₀ p m₀ L Ω =
      Submodule.span ℝ {v : Ω → ℝ | ∃ s : BSpline.THBIndex Ω_thb k₀ p m₀ L,
        (BSpline.closedSupport (BSpline.dyadicKnot k₀ p m₀ s.1.1.val) p
          (fun i ↦ (s.1.2 i).val) ∩ Ω).Nonempty ∧
        v = fun x : Ω ↦ BSpline.truncBasis Ω_thb k₀ p m₀ L s.1.1.val
          (fun i ↦ (s.1.2 i).val) x.1} := by
  rw [thbRestrictedSubmodule_eq_span_range]
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_mono ?_)
  · rintro _ ⟨s, rfl⟩
    by_cases hne : (BSpline.closedSupport (BSpline.dyadicKnot k₀ p m₀ s.1.1.val) p
        (fun i ↦ (s.1.2 i).val) ∩ Ω).Nonempty
    · exact Submodule.subset_span ⟨s, hne, rfl⟩
    · have hzero : (fun x : Ω ↦ BSpline.truncBasis Ω_thb k₀ p m₀ L s.1.1.val
          (fun i ↦ (s.1.2 i).val) x.1) = 0 := by
        ext x; exact BSpline.truncBasis_eq_zero_of_notMem_closedSupport hk₀ Ω_thb L s.1.1.val _
          fun hmem ↦ hne ⟨x.1, hmem, x.2⟩
      dsimp only; rw [hzero]; exact Submodule.zero_mem _
  · rintro _ ⟨s, _, rfl⟩; exact ⟨s, rfl⟩

/-- Dimension upper bound `finrank ℝ (thbRestrictedSubmodule ...) ≤ Fintype.card (THBIndex ...)`. -/
theorem finrank_thbRestrictedSubmodule_le (Ω_thb : ℕ → Set (EuclideanSpace ℝ (Fin d)))
    (k₀ : Fin d → ℕ → ℝ) (p m₀ : Fin d → ℕ) (L : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    [Fintype (BSpline.THBIndex Ω_thb k₀ p m₀ L)] :
    Module.finrank ℝ (thbRestrictedSubmodule Ω_thb k₀ p m₀ L Ω) ≤
      Fintype.card (BSpline.THBIndex Ω_thb k₀ p m₀ L) := by
  rw [thbRestrictedSubmodule_eq_span_range]; exact finrank_range_le_card _

/-- Exact dimension equality `finrank ℝ (thbRestrictedSubmodule ... (openBox a b)) = card`. -/
theorem finrank_thbRestrictedSubmodule_openBox
    {Ω_thb : ℕ → Set (EuclideanSpace ℝ (Fin d))} {k₀ : Fin d → ℕ → ℝ} {p m₀ : Fin d → ℕ}
    {a b : Fin d → ℝ} (hk₀ : ∀ i, BSpline.IsSimpleOpenKnot (k₀ i) (p i) (m₀ i) (a i) (b i))
    (L : ℕ) (hΩ_nested : ∀ r < L, Ω_thb (r + 1) ⊆ Ω_thb r)
    (hΩ_closed : ∀ r ≤ L, IsClosed (Ω_thb r)) [Fintype (BSpline.THBIndex Ω_thb k₀ p m₀ L)] :
    Module.finrank ℝ (thbRestrictedSubmodule Ω_thb k₀ p m₀ L (BSpline.openBox a b)) =
      Fintype.card (BSpline.THBIndex Ω_thb k₀ p m₀ L) := by
  rw [thbRestrictedSubmodule_eq_span_range]
  exact finrank_span_eq_card (BSpline.linearIndependent_truncBasis hk₀ L hΩ_nested hΩ_closed)

section GalerkinAndStrang
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **Well-posedness, Galerkin orthogonality, and Céa's lemma** for a coercive bilinear form `a_h`
on a conforming complete subspace `W_h` of a Hilbert space `V`. -/
theorem immersedGalerkin_wellPosed_and_cea [CompleteSpace V]
    (W_h : Submodule ℝ V) [CompleteSpace W_h]
    {a_h : V →L[ℝ] V →L[ℝ] ℝ} (ha : IsCoercive a_h) {α : ℝ} (hα : 0 < α)
    (hcoer : ∀ v : V, α * ‖v‖ ^ 2 ≤ a_h v v) (f : StrongDual ℝ V) :
    (∃! u_h : V, u_h ∈ W_h ∧ ∀ w ∈ W_h, a_h u_h w = f w) ∧
      (∀ w ∈ W_h, a_h (ha.solutionOfFunctional f - (ha.galerkinSolution W_h f : V)) w = 0) ∧
      ‖ha.solutionOfFunctional f - (ha.galerkinSolution W_h f : V)‖ ≤
        (‖a_h‖ / α) * Metric.infDist (ha.solutionOfFunctional f) (W_h : Set V) := by
  refine ⟨ha.existsUnique_mem_forall_eq W_h f,
    fun _ hw ↦ ha.apply_solutionOfFunctional_sub_galerkinSolution_eq_zero W_h f hw, ?_⟩
  rw [ha.coe_galerkinSolution_eq_galerkinProjector W_h f]
  exact ha.norm_sub_galerkinProjector_le_mul_infDist W_h hα hcoer _

/-- **Symmetric Céa's lemma** sharpening the quasi-optimality constant to `√(‖a_h‖ / α)`. -/
theorem immersedGalerkin_symm_cea [CompleteSpace V]
    (W_h : Submodule ℝ V) [CompleteSpace W_h]
    {a_h : V →L[ℝ] V →L[ℝ] ℝ} (ha : IsCoercive a_h) (hSymm : ∀ x y : V, a_h x y = a_h y x)
    {α : ℝ} (hα : 0 < α) (hcoer : ∀ v : V, α * ‖v‖ ^ 2 ≤ a_h v v) (f : StrongDual ℝ V) :
    ‖ha.solutionOfFunctional f - (ha.galerkinSolution W_h f : V)‖ ≤
      Real.sqrt (‖a_h‖ / α) * Metric.infDist (ha.solutionOfFunctional f) (W_h : Set V) := by
  rw [ha.coe_galerkinSolution_eq_galerkinProjector W_h f]
  exact ha.norm_sub_galerkinProjector_le_sqrt_mul_infDist W_h hSymm hα hcoer _

private lemma abs_sum_background_diff_le {ιA : Type*}
    (cell : ιA → Set (EuclideanSpace ℝ (Fin d))) (T_A : Finset ιA)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (gExact gQuad ε : ιA → ℝ)
    (hint : ∀ K ∈ interiorBackgroundCells cell T_A Ω, gExact K = gQuad K)
    (hbd : ∀ K ∈ activeCutCells cell T_A Ω, |gExact K - gQuad K| ≤ ε K) :
    |(∑ K ∈ backgroundMesh cell T_A Ω, gExact K) -
        ∑ K ∈ backgroundMesh cell T_A Ω, gQuad K| ≤ ∑ K ∈ activeCutCells cell T_A Ω, ε K := by
  classical
  rw [← Finset.sum_sub_distrib]
  have hsplit := Finset.sum_filter_add_sum_filter_not (backgroundMesh cell T_A Ω)
    (fun K ↦ (cell K ∩ frontier Ω).Nonempty) (fun K ↦ gExact K - gQuad K)
  have h0 : ∑ K ∈ (backgroundMesh cell T_A Ω).filter fun K ↦ ¬(cell K ∩ frontier Ω).Nonempty,
      (gExact K - gQuad K) = 0 := Finset.sum_eq_zero fun K hK ↦
    sub_eq_zero.mpr (hint K (by simpa [interiorBackgroundCells] using hK))
  rw [h0, add_zero] at hsplit; change ∑ K ∈ activeCutCells cell T_A Ω, _ = _ at hsplit
  rw [← hsplit]; exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hbd)

/-- **Strang's First Variational Crime Lemma with Cut-Cell Quadrature Residuals** over
`activeCutCells`. -/
theorem immersedStrang_cutCellQuadrature {ιA : Type*} {W_h : Submodule ℝ V}
    (cell : ιA → Set (EuclideanSpace ℝ (Fin d))) (T_A : Finset ιA)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (a : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (ℓ : V →ₗ[ℝ] ℝ)
    (a_h : W_h →ₗ[ℝ] W_h →ₗ[ℝ] ℝ) (ℓ_h : W_h →ₗ[ℝ] ℝ)
    (aCell : ιA → V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (ℓCell : ιA → V →ₗ[ℝ] ℝ)
    (aQuadCell : ιA → W_h →ₗ[ℝ] W_h →ₗ[ℝ] ℝ) (ℓQuadCell : ιA → W_h →ₗ[ℝ] ℝ)
    (ha_sum : ∀ (w z : W_h), a w z = ∑ K ∈ backgroundMesh cell T_A Ω, aCell K w z)
    (hℓ_sum : ∀ z : W_h, ℓ z = ∑ K ∈ backgroundMesh cell T_A Ω, ℓCell K z)
    (hah_sum : ∀ (w z : W_h), a_h w z = ∑ K ∈ backgroundMesh cell T_A Ω, aQuadCell K w z)
    (hℓh_sum : ∀ z : W_h, ℓ_h z = ∑ K ∈ backgroundMesh cell T_A Ω, ℓQuadCell K z)
    (ha_int : ∀ K ∈ interiorBackgroundCells cell T_A Ω, ∀ w z : W_h, aCell K w z = aQuadCell K w z)
    (hℓ_int : ∀ K ∈ interiorBackgroundCells cell T_A Ω, ∀ z : W_h, ℓCell K z = ℓQuadCell K z)
    {ε_a ε_f : ιA → ℝ}
    (hεa_nn : ∀ K ∈ activeCutCells cell T_A Ω, 0 ≤ ε_a K)
    (hεf_nn : ∀ K ∈ activeCutCells cell T_A Ω, 0 ≤ ε_f K) (w : W_h)
    (ha_cut : ∀ K ∈ activeCutCells cell T_A Ω,
      ∀ z : W_h, |aCell K w z - aQuadCell K w z| ≤ ε_a K * ‖(w : V)‖ * ‖(z : V)‖)
    (hℓ_cut : ∀ K ∈ activeCutCells cell T_A Ω,
      ∀ z : W_h, |ℓCell K z - ℓQuadCell K z| ≤ ε_f K * ‖(z : V)‖)
    {M α_h : ℝ} (hM : 0 ≤ M) (hbdd : ∀ (v : V) (z : W_h), |a v z| ≤ M * ‖v‖ * ‖(z : V)‖)
    (hα : 0 < α_h) (hcoer : ∀ z : W_h, α_h * ‖(z : V)‖ ^ 2 ≤ a_h z z)
    {u : V} (hu : ∀ z : W_h, a u z = ℓ z) {u_h : W_h} (hu_h : ∀ z : W_h, a_h u_h z = ℓ_h z) :
    let Fcut := activeCutCells cell T_A Ω
    ‖u - (u_h : V)‖ ≤ (1 + M / α_h) * ‖u - (w : V)‖ +
      ((∑ K ∈ Fcut, ε_a K) * ‖(w : V)‖ + ∑ K ∈ Fcut, ε_f K) / α_h := by
  intro Fcut
  refine LinearMap.norm_sub_le_strang_first a ℓ a_h ℓ_h hM hbdd hα hcoer hu hu_h w
    (mul_nonneg (Finset.sum_nonneg hεa_nn) (norm_nonneg _)) (fun z ↦ ?_)
    (Finset.sum_nonneg hεf_nn) (fun z ↦ ?_)
  · rw [ha_sum w z, hah_sum w z]
    exact (abs_sum_background_diff_le cell T_A Ω (fun K ↦ aCell K w z) (fun K ↦ aQuadCell K w z)
      (fun K ↦ ε_a K * ‖(w : V)‖ * ‖(z : V)‖) (fun K hK ↦ ha_int K hK w z)
      (fun K hK ↦ ha_cut K hK z)).trans_eq (by dsimp only [Fcut]; simp_rw [← Finset.sum_mul])
  · rw [hℓ_sum z, hℓh_sum z]
    exact (abs_sum_background_diff_le cell T_A Ω (fun K ↦ ℓCell K z) (fun K ↦ ℓQuadCell K z)
      (fun K ↦ ε_f K * ‖(z : V)‖) (fun K hK ↦ hℓ_int K hK z)
      (fun K hK ↦ hℓ_cut K hK z)).trans_eq (by dsimp only [Fcut]; rw [← Finset.sum_mul])
end GalerkinAndStrang
end SplineSpacesAndGalerkin

/-! ### 4. Recursive Octree Bisectioning and Decreasing Error-Informed Quadrature -/
section OctreeQuadrature
variable {d : ℕ}

/-- Lower corner coordinate of the `idx`-th dyadic octree subbox of `[a, b]` along axis `i`. -/
@[expose]
noncomputable def octreeLo (a b : Fin d → ℝ) (ρ : ℕ) (idx : Fin d → Fin (2 ^ ρ)) (i : Fin d) :
    ℝ := a i + ((idx i).val : ℝ) * ((b i - a i) / (2 : ℝ) ^ ρ)
theorem octreeLo_def (a b : Fin d → ℝ) (ρ : ℕ) (idx : Fin d → Fin (2 ^ ρ)) (i : Fin d) :
    octreeLo a b ρ idx i = a i + ((idx i).val : ℝ) * ((b i - a i) / (2 : ℝ) ^ ρ) := rfl
/-- Upper corner coordinate of the `idx`-th dyadic octree subbox of `[a, b]` along axis `i`. -/
@[expose]
noncomputable def octreeHi (a b : Fin d → ℝ) (ρ : ℕ) (idx : Fin d → Fin (2 ^ ρ)) (i : Fin d) :
    ℝ := a i + (((idx i).val + 1 : ℕ) : ℝ) * ((b i - a i) / (2 : ℝ) ^ ρ)
theorem octreeHi_def (a b : Fin d → ℝ) (ρ : ℕ) (idx : Fin d → Fin (2 ^ ρ)) (i : Fin d) :
    octreeHi a b ρ idx i = a i + (((idx i).val + 1 : ℕ) : ℝ) * ((b i - a i) / (2 : ℝ) ^ ρ) := rfl

/-- Exact side-length scaling `(b i - a i) / 2^ρ` of each octree subbox at depth `ρ`. -/
theorem octreeHi_sub_octreeLo (a b : Fin d → ℝ) (ρ : ℕ) (idx : Fin d → Fin (2 ^ ρ)) (i : Fin d) :
    octreeHi a b ρ idx i - octreeLo a b ρ idx i = (b i - a i) / (2 : ℝ) ^ ρ := by
  rw [octreeHi, octreeLo]; push_cast; ring

/-- Ordering `octreeLo a b ρ idx i ≤ octreeHi a b ρ idx i` when `∀ i, a i ≤ b i`. -/
theorem octreeLo_le_octreeHi {a b : Fin d → ℝ} (hab : ∀ i, a i ≤ b i) (ρ : ℕ)
    (idx : Fin d → Fin (2 ^ ρ)) (i : Fin d) : octreeLo a b ρ idx i ≤ octreeHi a b ρ idx i := by
  rw [← sub_nonneg, octreeHi_sub_octreeLo]
  exact div_nonneg (sub_nonneg.mpr (hab i)) (by positivity)

/-- Closed `2^(-ρ)` dyadic octree subbox of `[a, b]`. -/
@[expose] noncomputable def octreeSubbox (a b : Fin d → ℝ) (ρ : ℕ) (idx : Fin d → Fin (2 ^ ρ)) :
    Set (EuclideanSpace ℝ (Fin d)) := BSpline.closedBox (octreeLo a b ρ idx) (octreeHi a b ρ idx)
theorem octreeSubbox_def (a b : Fin d → ℝ) (ρ : ℕ) (idx : Fin d → Fin (2 ^ ρ)) :
    octreeSubbox a b ρ idx = BSpline.closedBox (octreeLo a b ρ idx) (octreeHi a b ρ idx) := rfl
@[simp, grind =] theorem mem_octreeSubbox {a b : Fin d → ℝ} {ρ : ℕ} {idx : Fin d → Fin (2 ^ ρ)}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ octreeSubbox a b ρ idx ↔ ∀ i, octreeLo a b ρ idx i ≤ x i ∧ x i ≤ octreeHi a b ρ idx i :=
  BSpline.mem_closedBox
/-- Open `2^(-ρ)` dyadic octree subbox of `(a, b)`. -/
@[expose] noncomputable def octreeOpenSubbox (a b : Fin d → ℝ) (ρ : ℕ) (idx : Fin d → Fin (2 ^ ρ)) :
    Set (EuclideanSpace ℝ (Fin d)) := BSpline.openBox (octreeLo a b ρ idx) (octreeHi a b ρ idx)
theorem octreeOpenSubbox_def (a b : Fin d → ℝ) (ρ : ℕ) (idx : Fin d → Fin (2 ^ ρ)) :
    octreeOpenSubbox a b ρ idx = BSpline.openBox (octreeLo a b ρ idx) (octreeHi a b ρ idx) := rfl
@[simp, grind =] theorem mem_octreeOpenSubbox {a b : Fin d → ℝ} {ρ : ℕ} {idx : Fin d → Fin (2 ^ ρ)}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ octreeOpenSubbox a b ρ idx ↔ ∀ i, octreeLo a b ρ idx i < x i ∧ x i < octreeHi a b ρ idx i :=
  BSpline.mem_openBox

/-- Inclusion of every closed octree subbox in `BSpline.closedBox a b` when `∀ i, a i ≤ b i`. -/
theorem octreeSubbox_subset_closedBox {a b : Fin d → ℝ} (hab : ∀ i, a i ≤ b i) (ρ : ℕ)
    (idx : Fin d → Fin (2 ^ ρ)) : octreeSubbox a b ρ idx ⊆ BSpline.closedBox a b := by
  intro x hx; rw [mem_octreeSubbox] at hx; rw [BSpline.mem_closedBox]; intro i
  have hstep : 0 ≤ (b i - a i) / (2 : ℝ) ^ ρ := div_nonneg (sub_nonneg.mpr (hab i)) (by positivity)
  have hhi : octreeHi a b ρ idx i ≤ b i := by
    have hmul := mul_le_mul_of_nonneg_right (by exact_mod_cast (idx i).isLt :
      (((idx i).val + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ρ) hstep
    rw [mul_div_cancel₀ _ (by positivity : (2 : ℝ) ^ ρ ≠ 0)] at hmul; rw [octreeHi]; linarith
  exact ⟨(le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hstep)).trans (hx i).1,
    (hx i).2.trans hhi⟩

/-- Exact union cover `⋃ idx, octreeSubbox a b ρ idx = BSpline.closedBox a b`. -/
theorem iUnion_octreeSubbox_eq_closedBox {a b : Fin d → ℝ} (hab : ∀ i, a i ≤ b i) (ρ : ℕ) :
    (⋃ idx : Fin d → Fin (2 ^ ρ), octreeSubbox a b ρ idx) = BSpline.closedBox a b := by
  refine Set.Subset.antisymm
    (Set.iUnion_subset fun idx ↦ octreeSubbox_subset_closedBox hab ρ idx) ?_
  intro x hx; rw [BSpline.mem_closedBox] at hx
  choose idx hidx using fun i : Fin d ↦ show ∃ kr : Fin (2 ^ ρ),
      octreeLo a b ρ (fun _ ↦ kr) i ≤ x i ∧ x i ≤ octreeHi a b ρ (fun _ ↦ kr) i from by
    rcases eq_or_lt_of_le (hab i) with heq | hlt
    · exact ⟨⟨0, Nat.two_pow_pos ρ⟩,
        by rw [octreeLo, ← heq, sub_self, zero_div, mul_zero, add_zero]; exact (hx i).1,
        by rw [octreeHi, heq, sub_self, zero_div, mul_zero, add_zero]; exact (hx i).2⟩
    · have hpow : (0 : ℝ) < (2 : ℝ) ^ ρ := by positivity
      have hstep : 0 < (b i - a i) / (2 : ℝ) ^ ρ := div_pos (sub_pos.mpr hlt) hpow
      rcases eq_or_lt_of_le (hx i).2 with htop | hlt_b
      · refine ⟨⟨2 ^ ρ - 1, Nat.sub_lt (Nat.two_pow_pos ρ) zero_lt_one⟩, ?_, ?_⟩
        · rw [octreeLo, htop]
          have hmul := mul_le_mul_of_nonneg_right
            (by exact_mod_cast Nat.sub_le (2 ^ ρ) 1 : ((2 ^ ρ - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ρ) hstep.le
          rw [mul_div_cancel₀ _ hpow.ne'] at hmul; linarith
        · rw [octreeHi, htop]
          have hadd : ((2 ^ ρ - 1 : ℕ) : ℝ) + 1 = (2 : ℝ) ^ ρ := by
            have hp : 1 ≤ 2 ^ ρ := Nat.one_le_two_pow; norm_cast; omega
          push_cast; rw [hadd, mul_div_cancel₀ _ hpow.ne']; linarith
      · let q := (x i - a i) / ((b i - a i) / (2 : ℝ) ^ ρ)
        have hq_nn : 0 ≤ q := div_nonneg (sub_nonneg.mpr (hx i).1) hstep.le
        have hq_lt : q < (2 ^ ρ : ℕ) := by
          dsimp [q]; rw [div_lt_iff₀ hstep]
          have heq : ((2 ^ ρ : ℕ) : ℝ) * ((b i - a i) / (2 : ℝ) ^ ρ) = b i - a i := by
            push_cast; exact mul_div_cancel₀ _ hpow.ne'
          rw [heq]; linarith
        let k := Nat.floor q
        refine ⟨⟨k, Nat.lt_of_not_ge fun hge ↦
          absurd ((Nat.cast_le.mpr hge).trans (Nat.floor_le hq_nn)) (not_le_of_gt hq_lt)⟩, ?_, ?_⟩
        · rw [octreeLo]; change a i + (k : ℝ) * ((b i - a i) / (2 : ℝ) ^ ρ) ≤ x i
          have hle : (k : ℝ) * ((b i - a i) / (2 : ℝ) ^ ρ) ≤ x i - a i :=
            (le_div_iff₀ hstep).mp (Nat.floor_le hq_nn)
          linarith
        · rw [octreeHi]; change x i ≤ a i + (((k + 1 : ℕ) : ℝ)) * ((b i - a i) / (2 : ℝ) ^ ρ)
          have hlt1 : x i - a i < ((k : ℝ) + 1) * ((b i - a i) / (2 : ℝ) ^ ρ) :=
            (div_lt_iff₀ hstep).mp (Nat.lt_floor_add_one q)
          push_cast; linarith
  exact Set.mem_iUnion.mpr ⟨idx, mem_octreeSubbox.mpr fun i ↦ by
    simpa [octreeLo, octreeHi] using hidx i⟩

private lemma volume_closedBox_and_openBox {u v : Fin d → ℝ} (huv : ∀ i, u i ≤ v i) :
    volume (BSpline.closedBox u v) = ENNReal.ofReal (∏ i : Fin d, (v i - u i)) ∧
      volume (BSpline.openBox u v) = ENNReal.ofReal (∏ i : Fin d, (v i - u i)) := by
  have hpi : ∀ (S : Fin d → Set ℝ) (B : Set (EuclideanSpace ℝ (Fin d))),
      (B = (WithLp.ofLp (p := 2) (V := Fin d → ℝ)) ⁻¹' Set.univ.pi S) →
      (∀ i, MeasurableSet (S i)) → volume B = ∏ i : Fin d, volume (S i) := fun S B hB hm ↦ by
    rw [hB, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
      (MeasurableSet.univ_pi hm).nullMeasurableSet, volume_pi_pi]
  refine ⟨?_, ?_⟩
  · rw [hpi (fun i ↦ Set.Icc (u i) (v i)) (BSpline.closedBox u v) (by ext x; simp only
      [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, BSpline.mem_closedBox,
        Set.mem_Icc]) fun _ ↦ measurableSet_Icc]
    simp_rw [Real.volume_Icc]
    exact (ENNReal.ofReal_prod_of_nonneg fun i _ ↦ sub_nonneg.mpr (huv i)).symm
  · rw [hpi (fun i ↦ Set.Ioo (u i) (v i)) (BSpline.openBox u v) (by ext x; simp only
      [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, BSpline.mem_openBox,
        Set.mem_Ioo]) fun _ ↦ measurableSet_Ioo]
    simp_rw [Real.volume_Ioo]
    exact (ENNReal.ofReal_prod_of_nonneg fun i _ ↦ sub_nonneg.mpr (huv i)).symm

/-- Exact Lebesgue volume of each closed octree subbox. -/
theorem volume_octreeSubbox {a b : Fin d → ℝ} (hab : ∀ i, a i ≤ b i) (ρ : ℕ)
    (idx : Fin d → Fin (2 ^ ρ)) : volume (octreeSubbox a b ρ idx) =
      ENNReal.ofReal (((2 : ℝ) ^ ρ)⁻¹ ^ d * ∏ i : Fin d, (b i - a i)) := by
  rw [octreeSubbox, (volume_closedBox_and_openBox (octreeLo_le_octreeHi hab ρ idx)).1]
  congr 1; simp_rw [octreeHi_sub_octreeLo, div_eq_inv_mul, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Exact Lebesgue volume of each open octree subbox. -/
theorem volume_octreeOpenSubbox {a b : Fin d → ℝ} (hab : ∀ i, a i ≤ b i) (ρ : ℕ)
    (idx : Fin d → Fin (2 ^ ρ)) : volume (octreeOpenSubbox a b ρ idx) =
      ENNReal.ofReal (((2 : ℝ) ^ ρ)⁻¹ ^ d * ∏ i : Fin d, (b i - a i)) := by
  rw [octreeOpenSubbox, (volume_closedBox_and_openBox (octreeLo_le_octreeHi hab ρ idx)).2]
  congr 1; simp_rw [octreeHi_sub_octreeLo, div_eq_inv_mul, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Exact volume conservation for closed octree subboxes. -/
theorem sum_volume_octreeSubbox_eq {a b : Fin d → ℝ} (hab : ∀ i, a i ≤ b i) (ρ : ℕ) :
    (∑ idx : Fin d → Fin (2 ^ ρ), volume (octreeSubbox a b ρ idx)) =
      volume (BSpline.closedBox a b) := by
  simp_rw [volume_octreeSubbox hab ρ, Finset.sum_const, Finset.card_univ, Fintype.card_pi,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    (volume_closedBox_and_openBox hab).1]
  congr 1; push_cast
  rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ (by positivity : (2 : ℝ) ^ ρ ≠ 0), one_pow, one_mul]

/-- Exact volume conservation for open octree subboxes. -/
theorem sum_volume_octreeOpenSubbox_eq {a b : Fin d → ℝ} (hab : ∀ i, a i ≤ b i) (ρ : ℕ) :
    (∑ idx : Fin d → Fin (2 ^ ρ), volume (octreeOpenSubbox a b ρ idx)) =
      volume (BSpline.openBox a b) := by
  rw [Finset.sum_congr rfl fun idx _ ↦
      (volume_octreeOpenSubbox hab ρ idx).trans (volume_octreeSubbox hab ρ idx).symm,
    sum_volume_octreeSubbox_eq hab ρ, (volume_closedBox_and_openBox hab).1,
    (volume_closedBox_and_openBox hab).2]

/-- Interior octree subcell predicate `0 < f x - gCrit` on `octreeSubbox a b ρ idx`. -/
@[expose] def IsInteriorOctreeCell (f : EuclideanSpace ℝ (Fin d) → ℝ) (gCrit : ℝ)
    (a b : Fin d → ℝ) (ρ : ℕ) (idx : Fin d → Fin (2 ^ ρ)) : Prop :=
  ∀ x ∈ octreeSubbox a b ρ idx, 0 < f x - gCrit
theorem isInteriorOctreeCell_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (gCrit : ℝ)
    (a b : Fin d → ℝ) (ρ : ℕ) (idx : Fin d → Fin (2 ^ ρ)) :
    IsInteriorOctreeCell f gCrit a b ρ idx = ∀ x ∈ octreeSubbox a b ρ idx, 0 < f x - gCrit := rfl
/-- Exterior octree subcell predicate `f x - gCrit < 0` on `octreeSubbox a b ρ idx`. -/
@[expose] def IsExteriorOctreeCell (f : EuclideanSpace ℝ (Fin d) → ℝ) (gCrit : ℝ)
    (a b : Fin d → ℝ) (ρ : ℕ) (idx : Fin d → Fin (2 ^ ρ)) : Prop :=
  ∀ x ∈ octreeSubbox a b ρ idx, f x - gCrit < 0
theorem isExteriorOctreeCell_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (gCrit : ℝ)
    (a b : Fin d → ℝ) (ρ : ℕ) (idx : Fin d → Fin (2 ^ ρ)) :
    IsExteriorOctreeCell f gCrit a b ρ idx = ∀ x ∈ octreeSubbox a b ρ idx, f x - gCrit < 0 := rfl
/-- Cut octree subcell predicate: neither strictly interior nor strictly exterior. -/
@[expose] def IsCutOctreeCell (f : EuclideanSpace ℝ (Fin d) → ℝ) (gCrit : ℝ)
    (a b : Fin d → ℝ) (ρ : ℕ) (idx : Fin d → Fin (2 ^ ρ)) : Prop :=
  ¬ IsInteriorOctreeCell f gCrit a b ρ idx ∧ ¬ IsExteriorOctreeCell f gCrit a b ρ idx
theorem isCutOctreeCell_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (gCrit : ℝ)
    (a b : Fin d → ℝ) (ρ : ℕ) (idx : Fin d → Fin (2 ^ ρ)) :
    IsCutOctreeCell f gCrit a b ρ idx =
      (¬ IsInteriorOctreeCell f gCrit a b ρ idx ∧ ¬ IsExteriorOctreeCell f gCrit a b ρ idx) := rfl

@[simp, grind =] theorem isCutOctreeCell_iff {f : EuclideanSpace ℝ (Fin d) → ℝ} {gCrit : ℝ}
    {a b : Fin d → ℝ} {ρ : ℕ} {idx : Fin d → Fin (2 ^ ρ)} :
    IsCutOctreeCell f gCrit a b ρ idx ↔
      (∃ x ∈ octreeSubbox a b ρ idx, f x - gCrit ≤ 0) ∧
      (∃ y ∈ octreeSubbox a b ρ idx, 0 ≤ f y - gCrit) := by
  simp only [IsCutOctreeCell, IsInteriorOctreeCell, IsExteriorOctreeCell, not_forall, not_lt,
    exists_prop]

/-- Exhaustive, mutually exclusive trichotomy among interior, exterior, and cut octree subcells. -/
theorem octreeCell_trichotomy (f : EuclideanSpace ℝ (Fin d) → ℝ) (gCrit : ℝ)
    {a b : Fin d → ℝ} (hab : ∀ i, a i ≤ b i) (ρ : ℕ) (idx : Fin d → Fin (2 ^ ρ)) :
    (IsInteriorOctreeCell f gCrit a b ρ idx ∨ IsExteriorOctreeCell f gCrit a b ρ idx ∨
      IsCutOctreeCell f gCrit a b ρ idx) ∧
    ¬ (IsInteriorOctreeCell f gCrit a b ρ idx ∧ IsExteriorOctreeCell f gCrit a b ρ idx) ∧
    ¬ (IsInteriorOctreeCell f gCrit a b ρ idx ∧ IsCutOctreeCell f gCrit a b ρ idx) ∧
    ¬ (IsExteriorOctreeCell f gCrit a b ρ idx ∧ IsCutOctreeCell f gCrit a b ρ idx) := by
  refine ⟨?_, fun ⟨hi, he⟩ ↦ ?_, fun ⟨hi, hc⟩ ↦ hc.1 hi, fun ⟨he, hc⟩ ↦ hc.2 he⟩
  · by_cases hi : IsInteriorOctreeCell f gCrit a b ρ idx
    · exact Or.inl hi
    · by_cases he : IsExteriorOctreeCell f gCrit a b ρ idx
      · exact Or.inr (Or.inl he)
      · exact Or.inr (Or.inr ⟨hi, he⟩)
  · let x₀ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (octreeLo a b ρ idx)
    have hx₀ : x₀ ∈ octreeSubbox a b ρ idx := mem_octreeSubbox.mpr fun i ↦
      ⟨le_rfl, octreeLo_le_octreeHi hab ρ idx i⟩
    linarith [hi x₀ hx₀, he x₀ hx₀]

/-- Any continuous level-set function vanishes at some point of a cut octree subcell. -/
theorem exists_levelSet_zero_of_isCutOctreeCell {f : EuclideanSpace ℝ (Fin d) → ℝ} {gCrit : ℝ}
    {a b : Fin d → ℝ} {ρ : ℕ} {idx : Fin d → Fin (2 ^ ρ)}
    (hf : ContinuousOn f (octreeSubbox a b ρ idx)) (hcut : IsCutOctreeCell f gCrit a b ρ idx) :
    ∃ z ∈ octreeSubbox a b ρ idx, f z - gCrit = 0 := by
  obtain ⟨⟨x, hx, hfx⟩, ⟨y, hy, hfy⟩⟩ := isCutOctreeCell_iff.mp hcut
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ (1 - t) • x + t • y
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ octreeSubbox a b ρ idx := fun t ht ↦ by
    rw [mem_octreeSubbox] at hx hy ⊢; intro i; have ht0 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    have hxi1 := (hx i).1; have hxi2 := (hx i).2; have hyi1 := (hy i).1; have hyi2 := (hy i).2
    change octreeLo a b ρ idx i ≤ (1 - t) * x i + t * y i ∧
      (1 - t) * x i + t * y i ≤ octreeHi a b ρ idx i
    exact ⟨by linarith [mul_le_mul_of_nonneg_left hxi1 ht0, mul_le_mul_of_nonneg_left hyi1 ht.1],
      by linarith [mul_le_mul_of_nonneg_left hxi2 ht0, mul_le_mul_of_nonneg_left hyi2 ht.1]⟩
  have hγ_cont : ContinuousOn (fun t ↦ f (γ t) - gCrit) (Set.Icc (0 : ℝ) 1) :=
    (hf.comp (by fun_prop : Continuous γ).continuousOn hγ_mem).sub continuousOn_const
  obtain ⟨t, ht, htz⟩ := intermediate_value_Icc zero_le_one hγ_cont ⟨
    by simp only [γ, sub_zero, one_smul, zero_smul, add_zero]; exact hfx,
    by simp only [γ, sub_self, zero_smul, one_smul, zero_add]; exact hfy⟩
  exact ⟨γ t, hγ_mem t ht, htz⟩

/-- Instantiation on `ImageSegmentation.voxelGrayscale` when `∀ v, gCrit < α v`. -/
theorem isInteriorOctreeCell_voxelGrayscale_of_gt {dims : Fin d → ℕ} {Δ : Fin d → ℝ}
    (hΔ : ∀ r, 0 < Δ r) (α : VoxelTopology.VoxelIndex dims → ℝ) {gCrit : ℝ}
    (hα : ∀ v, gCrit < α v) {a b : Fin d → ℝ} {ρ : ℕ} {idx : Fin d → Fin (2 ^ ρ)}
    (hsub : octreeSubbox a b ρ idx ⊆ ImageSegmentation.imageHalfOpenBox dims Δ) :
    IsInteriorOctreeCell (ImageSegmentation.voxelGrayscale dims Δ α) gCrit a b ρ idx := by
  intro x hx; rw [sub_pos]; have hx_half := hsub hx
  rw [← ImageSegmentation.biUnion_voxelHalfOpenBox_eq_imageHalfOpenBox dims hΔ,
    Set.mem_iUnion] at hx_half
  obtain ⟨v, hv⟩ := hx_half; rw [Set.mem_iUnion] at hv
  rw [ImageSegmentation.voxelGrayscale_eq_of_mem_voxelHalfOpenBox dims Δ α hv.2]; exact hα v

/-- Instantiation on `BSpline.thbQuasiInterp` when `∀ v, m ≤ α v` with `gCrit < m`. -/
theorem isInteriorOctreeCell_quasiInterp_of_gt {dims : Fin d → ℕ} {Δ : Fin d → ℝ}
    (hΔ : ∀ r, 0 < Δ r) {Ω_thb : ℕ → Set (EuclideanSpace ℝ (Fin d))} {k₀ : Fin d → ℕ → ℝ}
    {p m₀ : Fin d → ℕ} (hk₀ : ∀ i, BSpline.IsSimpleOpenKnot (k₀ i) (p i) (m₀ i) 0
      (ImageSegmentation.imageLength dims Δ i)) (L : ℕ)
    (hΩ_nested : ∀ r < L, Ω_thb (r + 1) ⊆ Ω_thb r) (hΩ_closed : ∀ r ≤ L, IsClosed (Ω_thb r))
    (hΩ₀ : ImageSegmentation.imageClosedBox dims Δ ⊆ Ω_thb 0)
    (α : VoxelTopology.VoxelIndex dims → ℝ) {gCrit m : ℝ} (hm_gt : gCrit < m)
    (hα : ∀ v, m ≤ α v) {a b : Fin d → ℝ} {ρ : ℕ} {idx : Fin d → Fin (2 ^ ρ)}
    (hsub : octreeSubbox a b ρ idx ⊆ ImageSegmentation.imageHalfOpenBox dims Δ) :
    IsInteriorOctreeCell (BSpline.thbQuasiInterp Ω_thb k₀ p m₀ L 0
      (ImageSegmentation.imageLength dims Δ) (ImageSegmentation.voxelGrayscale dims Δ α))
      gCrit a b ρ idx := by
  intro x hx; rw [sub_pos]
  have hx_half : x ∈ BSpline.halfOpenBox 0 (ImageSegmentation.imageLength dims Δ) := by
    rw [← ImageSegmentation.imageHalfOpenBox_def]; exact hsub hx
  exact lt_of_lt_of_le hm_gt (ImageSegmentation.le_quasiInterp_of_le hk₀ L hΩ_nested hΩ_closed hΩ₀
    (ImageSegmentation.integrableOn_voxelGrayscale dims Δ α) (fun y hy ↦
      ImageSegmentation.le_voxelGrayscale_of_le dims hΔ α hα (by
        rw [ImageSegmentation.imageHalfOpenBox_def]
        exact BSpline.openBox_subset_halfOpenBox _ _ hy)) hx_half)

/-- Decreasing error-informed octree quadrature order schedule from `kMax` at `ρ = 1` down to
`0` at `ρ ≥ ρMax`. -/
@[expose] def octreeQuadOrder (kMax ρMax ρ : ℕ) : ℕ :=
  if ρMax ≤ 1 then 0 else kMax * (ρMax - max 1 ρ) / (ρMax - 1)
theorem octreeQuadOrder_def (kMax ρMax ρ : ℕ) :
    octreeQuadOrder kMax ρMax ρ =
      if ρMax ≤ 1 then 0 else kMax * (ρMax - max 1 ρ) / (ρMax - 1) := rfl

/-- `octreeQuadOrder kMax ρMax` is antitone in the octree bisection depth `ρ`. -/
theorem octreeQuadOrder_antitone (kMax ρMax : ℕ) : Antitone (octreeQuadOrder kMax ρMax) := by
  intro ρ₁ ρ₂ hρ; simp only [octreeQuadOrder]; split_ifs
  · exact le_rfl
  · exact Nat.div_le_div_right
      (Nat.mul_le_mul_left kMax (Nat.sub_le_sub_left (max_le_max le_rfl hρ) ρMax))

/-- At the coarsest octree level `ρ = 1` (`1 < ρMax`), `octreeQuadOrder kMax ρMax 1 = kMax`. -/
theorem octreeQuadOrder_one (kMax : ℕ) {ρMax : ℕ} (hρ : 1 < ρMax) :
    octreeQuadOrder kMax ρMax 1 = kMax := by
  rw [octreeQuadOrder, ite_eq_right (Nat.not_le.mpr hρ), max_self]
  exact Nat.mul_div_cancel kMax (Nat.sub_pos_of_lt hρ)

/-- At finest octree levels `ρ ≥ ρMax`, `octreeQuadOrder kMax ρMax ρ = 0`. -/
theorem octreeQuadOrder_eq_zero_of_le (kMax : ℕ) {ρMax ρ : ℕ} (hρ : ρMax ≤ ρ) :
    octreeQuadOrder kMax ρMax ρ = 0 := by
  rw [octreeQuadOrder]; split_ifs with h1
  · rfl
  · rw [max_eq_right ((Nat.lt_of_not_ge h1).le.trans hρ), Nat.sub_eq_zero_of_le hρ, mul_zero,
      Nat.zero_div]

/-- Unit-interval Gauss–Legendre quadrature rule assigned to octree depth `ρ`. -/
@[expose] noncomputable def octreeGaussLegendreRule (kMax ρMax ρ : ℕ) :
    Quadrature.UnitRule (octreeQuadOrder kMax ρMax ρ + 1) :=
  Quadrature.gaussLegendreUnitRule (octreeQuadOrder kMax ρMax ρ)
theorem octreeGaussLegendreRule_def (kMax ρMax ρ : ℕ) :
    octreeGaussLegendreRule kMax ρMax ρ =
      Quadrature.gaussLegendreUnitRule (octreeQuadOrder kMax ρMax ρ) := rfl

/-- Positivity of weights and interior nodes of `octreeGaussLegendreRule`. -/
theorem isPositive_octreeGaussLegendreRule (kMax ρMax ρ : ℕ) :
    (octreeGaussLegendreRule kMax ρMax ρ).IsPositive :=
  Quadrature.isPositive_gaussLegendreUnitRule _

/-- Polynomial exactness of degree `2 * octreeQuadOrder kMax ρMax ρ + 1` at octree depth `ρ`. -/
theorem isExactOfDegree_octreeGaussLegendreRule (kMax ρMax ρ : ℕ) :
    (octreeGaussLegendreRule kMax ρMax ρ).IsExactOfDegree
      (2 * octreeQuadOrder kMax ρMax ρ + 1) :=
  Quadrature.isExactOfDegree_gaussLegendreUnitRule _

/-- Polynomial exactness of degree `2 * kMax + 1` at the coarsest octree level `ρ = 1`. -/
theorem isExactOfDegree_octreeGaussLegendreRule_one (kMax : ℕ) {ρMax : ℕ} (hρ : 1 < ρMax) :
    (octreeGaussLegendreRule kMax ρMax 1).IsExactOfDegree (2 * kMax + 1) := by
  simpa [octreeQuadOrder_one kMax hρ] using isExactOfDegree_octreeGaussLegendreRule kMax ρMax 1

private lemma evalInterval_gaussLegendreUnitRule_of_eq_zero {m : ℕ} (hm : m = 0)
    (t₀ dt : ℝ) (f : ℝ → ℝ) :
    (Quadrature.gaussLegendreUnitRule m).evalInterval t₀ dt f = dt * f (t₀ + dt / 2) := by
  subst hm; rw [Quadrature.UnitRule.evalInterval_apply, Fin.sum_univ_one]
  simp only [Fin.isValue, smul_eq_mul, Quadrature.gaussLegendreUnitRule_weights,
    Quadrature.gaussLegendreUnitRule_nodes]
  rw [Quadrature.gaussLegendreUnitNodes_zero_zero, ← Quadrature.gaussLegendreUnitRule_weights 0 0,
    Quadrature.gaussLegendreUnitRule_zero_weights_zero, one_mul]; ring_nf

/-- At finest octree levels `ρ ≥ ρMax`, `octreeGaussLegendreRule` reduces to the single-point
midpoint rule `dt * f (t₀ + dt / 2)`. -/
theorem evalInterval_octreeGaussLegendreRule_finest (kMax : ℕ) {ρMax ρ : ℕ} (hρ : ρMax ≤ ρ)
    (t₀ dt : ℝ) (f : ℝ → ℝ) :
    (octreeGaussLegendreRule kMax ρMax ρ).evalInterval t₀ dt f = dt * f (t₀ + dt / 2) :=
  evalInterval_gaussLegendreUnitRule_of_eq_zero (octreeQuadOrder_eq_zero_of_le kMax hρ) t₀ dt f

/-- Composite midpoint quadrature sum over the `2^ρMax` finest-level octree subintervals. -/
@[expose] noncomputable def octreeMidpointSum (f : ℝ → ℝ) (a b : ℝ) (ρMax : ℕ) : ℝ :=
  PaperLib.Quadrature.compositeMidpointSum f a b (2 ^ ρMax)
theorem octreeMidpointSum_def (f : ℝ → ℝ) (a b : ℝ) (ρMax : ℕ) :
    octreeMidpointSum f a b ρMax = PaperLib.Quadrature.compositeMidpointSum f a b (2 ^ ρMax) := rfl

/-- Summing `octreeGaussLegendreRule` at depth `ρMax` over all `2^ρMax` dyadic subintervals equals
`octreeMidpointSum f a b ρMax`. -/
theorem sum_octreeGaussLegendreRule_eq_octreeMidpointSum (kMax ρMax : ℕ) (f : ℝ → ℝ) (a b : ℝ) :
    (∑ j : Fin (2 ^ ρMax), (octreeGaussLegendreRule kMax ρMax ρMax).evalInterval
        (a + (j.val : ℝ) * ((b - a) / (2 ^ ρMax : ℕ))) ((b - a) / (2 ^ ρMax : ℕ)) f) =
      octreeMidpointSum f a b ρMax := by
  rw [octreeMidpointSum, PaperLib.Quadrature.compositeMidpointSum_def, Fin.sum_univ_eq_sum_range
    (fun j ↦ (octreeGaussLegendreRule kMax ρMax ρMax).evalInterval
      (a + (j : ℝ) * ((b - a) / (2 ^ ρMax : ℕ))) ((b - a) / (2 ^ ρMax : ℕ)) f), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [evalInterval_octreeGaussLegendreRule_finest kMax le_rfl]; push_cast; congr 2; ring

/-- **Octree Composite Midpoint Error Bound (`O(4^(-ρMax))`)**: for `a ≤ b` and `f ∈ C²([a, b])`
with `|f''| ≤ M₂` on `(a, b)`, the finest-level octree midpoint error decays as `4^(-ρMax)`. -/
theorem abs_integral_sub_octreeMidpoint_le {f : ℝ → ℝ} {a b M₂ : ℝ} (ρMax : ℕ)
    (hab : a ≤ b) (hf : ContDiffOn ℝ 2 f (Set.Icc a b))
    (hbound : ∀ x ∈ Set.Ioo a b, |iteratedDeriv 2 f x| ≤ M₂) :
    |(∫ x in a..b, f x) - octreeMidpointSum f a b ρMax| ≤
      M₂ * (b - a) ^ 3 / (24 * (4 : ℝ) ^ ρMax) := by
  rw [octreeMidpointSum]
  have h := PaperLib.Quadrature.abs_integral_sub_compositeMidpointSum_le_of_contDiffOn_two
    (N := 2 ^ ρMax) hab Nat.one_le_two_pow hf hbound
  rwa [show (((2 ^ ρMax : ℕ) : ℝ)) ^ 2 = (4 : ℝ) ^ ρMax by
    push_cast; rw [← pow_mul, mul_comm ρMax 2, pow_mul]; norm_num] at h

private lemma abs_sum_octreeMidpoint_sub_le {ιA : Type*} (Fcut : Finset ιA)
    (aK bK : ιA → ℝ) (hab : ∀ K ∈ Fcut, aK K ≤ bK K) (G : ιA → ℝ → ℝ) (M₂ : ιA → ℝ)
    (c : ℝ) (ρMax : ℕ) (hcd : ∀ K ∈ Fcut, ContDiffOn ℝ 2 (G K) (Set.Icc (aK K) (bK K)))
    (hbd : ∀ K ∈ Fcut, ∀ t ∈ Set.Ioo (aK K) (bK K), |iteratedDeriv 2 (G K) t| ≤ M₂ K * c) :
    |∑ K ∈ Fcut, ((∫ t in aK K..bK K, G K t) - octreeMidpointSum (G K) (aK K) (bK K) ρMax)| ≤
      ((∑ K ∈ Fcut, M₂ K * (bK K - aK K) ^ 3) / (24 * (4 : ℝ) ^ ρMax)) * c := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun K hK ↦
    abs_integral_sub_octreeMidpoint_le ρMax (hab K hK) (hcd K hK) (hbd K hK)).trans_eq ?_
  rw [← Finset.sum_div, div_mul_eq_mul_div, Finset.sum_mul]
  exact congrArg (· / _) (Finset.sum_congr rfl fun _ _ ↦ by ring)

/-- **Combined Strang + Octree Quadrature Error Bound**: combining
`abs_integral_sub_octreeMidpoint_le` with `LinearMap.norm_sub_le_strang_first` shows how refining
`ρMax` drives the cut-cell quadrature variational crime to `0` at rate `4^(-ρMax)`. -/
theorem immersedGalerkin_octreeQuadrature_error_bound {ιA : Type*} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] {W_h : Submodule ℝ V}
    (cell : ιA → Set (EuclideanSpace ℝ (Fin d))) (T_A : Finset ιA)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (a : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (ℓ : V →ₗ[ℝ] ℝ)
    (a_h : W_h →ₗ[ℝ] W_h →ₗ[ℝ] ℝ) (ℓ_h : W_h →ₗ[ℝ] ℝ)
    (aK bK : ιA → ℝ) (hab : ∀ K ∈ activeCutCells cell T_A Ω, aK K ≤ bK K)
    (Ga Gℓ : ιA → W_h → ℝ → ℝ) (C_a C_ℓ : ιA → ℝ)
    (hCa_nn : ∀ K ∈ activeCutCells cell T_A Ω, 0 ≤ C_a K)
    (hCℓ_nn : ∀ K ∈ activeCutCells cell T_A Ω, 0 ≤ C_ℓ K) (w : W_h) (ρMax : ℕ)
    (ha_err : ∀ z : W_h, a w z - a_h w z = ∑ K ∈ activeCutCells cell T_A Ω,
      ((∫ t in aK K..bK K, Ga K z t) - octreeMidpointSum (Ga K z) (aK K) (bK K) ρMax))
    (hℓ_err : ∀ z : W_h, ℓ z - ℓ_h z = ∑ K ∈ activeCutCells cell T_A Ω,
      ((∫ t in aK K..bK K, Gℓ K z t) - octreeMidpointSum (Gℓ K z) (aK K) (bK K) ρMax))
    (hGa_cd : ∀ K ∈ activeCutCells cell T_A Ω, ∀ z : W_h,
      ContDiffOn ℝ 2 (Ga K z) (Set.Icc (aK K) (bK K)))
    (hGa_bd : ∀ K ∈ activeCutCells cell T_A Ω, ∀ z : W_h, ∀ t ∈ Set.Ioo (aK K) (bK K),
      |iteratedDeriv 2 (Ga K z) t| ≤ C_a K * ‖(w : V)‖ * ‖(z : V)‖)
    (hGℓ_cd : ∀ K ∈ activeCutCells cell T_A Ω, ∀ z : W_h,
      ContDiffOn ℝ 2 (Gℓ K z) (Set.Icc (aK K) (bK K)))
    (hGℓ_bd : ∀ K ∈ activeCutCells cell T_A Ω, ∀ z : W_h, ∀ t ∈ Set.Ioo (aK K) (bK K),
      |iteratedDeriv 2 (Gℓ K z) t| ≤ C_ℓ K * ‖(z : V)‖)
    {M α_h : ℝ} (hM : 0 ≤ M) (hbdd : ∀ (v : V) (z : W_h), |a v z| ≤ M * ‖v‖ * ‖(z : V)‖)
    (hα : 0 < α_h) (hcoer : ∀ z : W_h, α_h * ‖(z : V)‖ ^ 2 ≤ a_h z z)
    {u : V} (hu : ∀ z : W_h, a u z = ℓ z) {u_h : W_h} (hu_h : ∀ z : W_h, a_h u_h z = ℓ_h z) :
    let Fcut := activeCutCells cell T_A Ω
    ‖u - (u_h : V)‖ ≤ (1 + M / α_h) * ‖u - (w : V)‖ +
      (∑ K ∈ Fcut, (C_a K * ‖(w : V)‖ + C_ℓ K) * (bK K - aK K) ^ 3) /
        (24 * (4 : ℝ) ^ ρMax * α_h) := by
  intro Fcut
  have hden : 0 < 24 * (4 : ℝ) ^ ρMax := by positivity
  have hstrang := LinearMap.norm_sub_le_strang_first a ℓ a_h ℓ_h hM hbdd hα hcoer hu hu_h w
    (div_nonneg (Finset.sum_nonneg fun K hK ↦ mul_nonneg (mul_nonneg (hCa_nn K hK) (norm_nonneg _))
      (pow_nonneg (sub_nonneg.mpr (hab K hK)) 3)) hden.le)
    (fun z ↦ (ha_err z) ▸ abs_sum_octreeMidpoint_sub_le Fcut aK bK hab (fun K ↦ Ga K z)
      (fun K ↦ C_a K * ‖(w : V)‖) ‖(z : V)‖ ρMax (fun K hK ↦ hGa_cd K hK z)
      (fun K hK ↦ hGa_bd K hK z))
    (div_nonneg (Finset.sum_nonneg fun K hK ↦ mul_nonneg (hCℓ_nn K hK)
      (pow_nonneg (sub_nonneg.mpr (hab K hK)) 3)) hden.le)
    (fun z ↦ (hℓ_err z) ▸ abs_sum_octreeMidpoint_sub_le Fcut aK bK hab (fun K ↦ Gℓ K z)
      C_ℓ ‖(z : V)‖ ρMax (fun K hK ↦ hGℓ_cd K hK z) (fun K hK ↦ hGℓ_bd K hK z))
  refine hstrang.trans_eq ?_
  have hsum : (∑ K ∈ Fcut, C_a K * ‖(w : V)‖ * (bK K - aK K) ^ 3) +
      (∑ K ∈ Fcut, C_ℓ K * (bK K - aK K) ^ 3) =
      ∑ K ∈ Fcut, (C_a K * ‖(w : V)‖ + C_ℓ K) * (bK K - aK K) ^ 3 := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [← add_div, hsum, div_div, mul_assoc]

/-- Asymptotic vanishing of the octree quadrature variational crime term as `ρMax → ∞`. -/
theorem tendsto_octreeQuadrature_crime_zero (C α_h : ℝ) :
    Filter.Tendsto (fun ρMax : ℕ ↦ C / (24 * (4 : ℝ) ^ ρMax * α_h)) Filter.atTop (nhds 0) := by
  have hpow : Filter.Tendsto (fun ρMax : ℕ ↦ (4 : ℝ) ^ ρMax) Filter.atTop Filter.atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
    ((tendsto_inv_atTop_zero.comp hpow).const_mul (C * (24 * α_h)⁻¹))
end OctreeQuadrature

/-! ### 5. Concrete 2D (`d = 2`) Immersed Finite Cell Joint Witness -/
section Witness2D

private lemma mem_frontier_voxelClosedBox_of_eq {Δ : Fin 2 → ℝ} {dims : Fin 2 → ℕ}
    {v : VoxelTopology.VoxelIndex dims} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ ImageSegmentation.voxelClosedBox Δ v)
    (hb : ∃ r : Fin 2, x r = Δ r * (v r).val ∨ x r = Δ r * ((v r).val + 1)) :
    x ∈ frontier (ImageSegmentation.voxelClosedBox Δ v) := by
  refine ⟨subset_closure hx, fun hxint ↦ ?_⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hxint)
  have hpt : ∀ (r : Fin 2) (s : ℝ), |s| < ε →
      WithLp.toLp 2 (Function.update x.ofLp r (x r + s)) ∈ ImageSegmentation.voxelClosedBox Δ v :=
    fun r s hs ↦ hball (by
      rw [Metric.mem_ball, dist_eq_norm, EuclideanSpace.norm_eq]
      have hsum : ∑ i : Fin 2, ‖(WithLp.toLp 2 (Function.update x.ofLp r (x r + s)) - x) i‖ ^ 2 =
          s ^ 2 := by
        rw [Finset.sum_eq_single r (fun i _ hi ↦ by simp [Function.update_of_ne hi])
          (fun h ↦ absurd (Finset.mem_univ r) h)]; simp [Function.update_self]
      rwa [hsum, Real.sqrt_sq_eq_abs])
  obtain ⟨r, hr | hr⟩ := hb
  · have hy := (ImageSegmentation.mem_voxelClosedBox.mp (hpt r (-(ε / 2)) (by
      simpa [abs_of_pos (half_pos hε)] using half_lt_self hε)) r).1
    dsimp only at hy; simp only [Function.update_self] at hy; linarith
  · have hy := (ImageSegmentation.mem_voxelClosedBox.mp (hpt r (ε / 2) (by
      simpa [abs_of_pos (half_pos hε)] using half_lt_self hε)) r).2
    dsimp only at hy; simp only [Function.update_self] at hy; linarith

private lemma basis1_clamped2_eval {t : ℝ} (ht1 : 1 / 2 ≤ t) (ht2 : t < 1) :
    BSpline.basis (BSpline.clampedUniformKnot 2 1 0 1) 1 1 t = 2 * (1 - t) := by
  have h01 : BSpline.clampedUniformKnot 2 1 0 1 1 = 0 := by
    norm_num [BSpline.clampedUniformKnot_def]
  have h02 : BSpline.clampedUniformKnot 2 1 0 1 2 = 1 / 2 := by
    norm_num [BSpline.clampedUniformKnot_def]
  have h03 : BSpline.clampedUniformKnot 2 1 0 1 3 = 1 := by
    norm_num [BSpline.clampedUniformKnot_def]
  have hb01 : BSpline.basis (BSpline.clampedUniformKnot 2 1 0 1) 0 1 t = 0 :=
    BSpline.basis_eq_zero_of_le (BSpline.monotone_clampedUniformKnot 2 1 zero_le_one)
      (by simpa [h02] using ht1)
  have hb02 : BSpline.basis (BSpline.clampedUniformKnot 2 1 0 1) 0 2 t = 1 := by
    rw [BSpline.basis_zero_apply, h02, h03, ite_eq_left ⟨ht1, ht2⟩]
  rw [BSpline.basis_succ_apply, hb01, hb02, h01, h02, h03]; norm_num; ring

/-- **Concrete 2D (`d = 2`) Immersed Finite Cell Joint Witness**:
on $\mathcal{A} = [0, 1]^2$ partitioned into $K_0 = [0, 1/2] \times [0, 1]$ and
$K_1 = [1/2, 1] \times [0, 1]$ with immersed domain $\Omega = (1/4, 1) \times (0, 1)$, verifies
all five immersed finite cell components jointly. -/
theorem immersedFiniteCell_2d_witness :
    let dims : Fin 2 → ℕ := ![2, 1]
    let Δ : Fin 2 → ℝ := ![1 / 2, 1]
    let cell := ImageSegmentation.voxelClosedBox Δ
    let T_A := ImageSegmentation.voxelMesh dims
    let v₀ : VoxelTopology.VoxelIndex dims := fun i ↦ ⟨0, by fin_cases i <;> decide⟩
    let v₁ : VoxelTopology.VoxelIndex dims :=
      fun i ↦ ⟨if i = 0 then 1 else 0, by fin_cases i <;> decide⟩
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := BSpline.openBox ![1 / 4, 0] ![1, 1]
    let dimsThb : Fin 2 → ℕ := ![2, 2]
    let ΔThb : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let p : Fin 2 → ℕ := ![1, 1]
    let m₀ : Fin 2 → ℕ := ![5, 5]
    let k₀ : Fin 2 → ℕ → ℝ := fun _ ↦ BSpline.clampedUniformKnot 2 1 0 1
    let vThb₀ : VoxelTopology.VoxelIndex dimsThb := fun i ↦ ⟨0, by fin_cases i <;> decide⟩
    let AThb : ℕ → Finset (VoxelTopology.VoxelIndex dimsThb) := fun r ↦
      if r = 0 then ImageSegmentation.voxelMesh dimsThb
      else ImageSegmentation.windowAnomalyVoxels dimsThb 0 {vThb₀} ∅
    let ΩThb := ImageSegmentation.nestedVoxelRefinementDomains dimsThb ΔThb AThb
    let W_h := thbRestrictedSubmodule ΩThb k₀ p m₀ 1 Ω
    let uEx : EuclideanSpace ℝ (Fin 2) := !₂[∫ t in (1 / 4 : ℝ)..(1 / 2), t ^ 2, 1]
    let uDisc : ℕ → EuclideanSpace ℝ (Fin 2) :=
      fun ρMax ↦ !₂[octreeMidpointSum (fun t ↦ t ^ 2) (1 / 4) (1 / 2) ρMax, 1]
    backgroundMesh cell T_A Ω = {v₀, v₁} ∧ (⋃ v ∈ backgroundMesh cell T_A Ω, cell v ∩ Ω) = Ω ∧
      v₀ ∈ cutCells cell T_A Ω ∧ ¬ ImageSegmentation.voxelOpenBox Δ v₀ ⊆ Ω ∧
      ImageSegmentation.voxelOpenBox Δ v₁ ⊆ Ω ∧ (v₀, v₁) ∈ ghostFacetPairs cell T_A Ω ∧
      (v₀, v₁) ∈ skeletonFacetPairs cell T_A Ω ∧
      !₂[(1 / 2 : ℝ), 1 / 2] ∈ facetSetOfPair cell (v₀, v₁) ∧
      IsCoercive (StabilizedStokes.stokesNitschePrimalForm 1 100 (1 / 32)
        (StabilizedStokes.spline2CellSymmGradOp (1 / 32))
        StabilizedStokes.spline2CellNormalStrainTrace
        StabilizedStokes.spline2CellDirichletTrace +
        StabilizedStokes.stokesGhostPenaltyForm 1 (1 / 2000) (1 / 32) 2
          (ghostFacetPairs cell T_A Ω)
          (fun q ↦ if q = (v₀, v₁) then StabilizedStokes.spline2CellJumpOp else 0)) ∧
      FiniteDimensional ℝ W_h ∧ (fun _ : Ω ↦ (1 : ℝ)) ∈ W_h ∧ 2 ≤ Module.finrank ℝ W_h ∧
      (∀ e : BSpline.CellIndex p (BSpline.dyadicLastIdx p m₀ 1),
        ∀ f ∈ thbAmbientSpan ΩThb k₀ p m₀ 1, ∃ q : FiniteElement.coordPolySubmodule p,
          ∀ x ∈ BSpline.meshElement (BSpline.dyadicKnot k₀ p m₀ 1) p
              (BSpline.dyadicLastIdx p m₀ 1) e, f x = q.1 x) ∧
      octreeQuadOrder 4 3 1 = 4 ∧ octreeQuadOrder 4 3 2 = 2 ∧ octreeQuadOrder 4 3 3 = 0 ∧
      (octreeGaussLegendreRule 4 3 1).IsExactOfDegree 9 ∧
      (octreeGaussLegendreRule 4 3 3).IsExactOfDegree 1 ∧
      (∀ ρMax : ℕ, ‖uEx - uDisc ρMax‖ ≤ 1 / (768 * (4 : ℝ) ^ ρMax)) ∧
      Filter.Tendsto (fun ρMax : ℕ ↦ ‖uEx - uDisc ρMax‖) Filter.atTop (nhds 0) := by
  classical
  intro dims Δ cell T_A v₀ v₁ Ω dimsThb ΔThb p m₀ k₀ vThb₀ AThb ΩThb W_h uEx uDisc
  have hv_ne : v₀ ≠ v₁ := fun h ↦ by
    have h0 := congrArg (fun v : VoxelTopology.VoxelIndex dims ↦ (v 0).val) h; simp [v₀, v₁] at h0
  have hv₀_bg : v₀ ∈ backgroundMesh cell T_A Ω := by
    rw [mem_backgroundMesh]; refine ⟨Finset.mem_univ v₀, !₂[3 / 8, 1 / 2], ?_, ?_⟩
    · rw [ImageSegmentation.mem_voxelClosedBox]; intro r; fin_cases r <;> norm_num [v₀, Δ]
    · rw [BSpline.mem_openBox]; intro r; fin_cases r <;> norm_num
  have hv₁_bg : v₁ ∈ backgroundMesh cell T_A Ω := by
    rw [mem_backgroundMesh]; refine ⟨Finset.mem_univ v₁, !₂[3 / 4, 1 / 2], ?_, ?_⟩
    · rw [ImageSegmentation.mem_voxelClosedBox]; intro r; fin_cases r <;> norm_num [v₁, Δ]
    · rw [BSpline.mem_openBox]; intro r; fin_cases r <;> norm_num
  have hbg_eq : backgroundMesh cell T_A Ω = {v₀, v₁} := by
    ext v; simp only [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun _ ↦ ?_, fun h ↦ h.elim (· ▸ hv₀_bg) (· ▸ hv₁_bg)⟩
    have h0' : (v 0).val < 2 := by simpa [dims] using (v 0).isLt
    have h1' : (v 1).val < 1 := by simpa [dims] using (v 1).isLt
    rcases (by omega : (v 0).val = 0 ∨ (v 0).val = 1) with h0 | h0
    · left; ext i; fin_cases i <;> simp [v₀, h0, show (v 1).val = 0 by omega]
    · right; ext i; fin_cases i <;> simp [v₁, h0, show (v 1).val = 0 by omega]
  have hΩ_sub : Ω ⊆ ImageSegmentation.imageClosedBox dims Δ := fun x hx ↦ by
    rw [BSpline.mem_openBox] at hx; rw [ImageSegmentation.mem_imageClosedBox]; intro r; fin_cases r
    · have h := hx 0; dsimp at h ⊢; norm_num [dims, Δ]; exact ⟨by linarith, by linarith⟩
    · have h := hx 1; dsimp at h ⊢; norm_num [dims, Δ]; exact ⟨by linarith, by linarith⟩
  have hcover := biUnion_voxelBackgroundMesh_inter_eq dims (fun r ↦ by fin_cases r <;> decide)
    (fun r ↦ by fin_cases r <;> norm_num [Δ]) hΩ_sub
  have hv₀_cut : v₀ ∈ cutCells cell T_A Ω := by
    rw [mem_cutCells]; refine ⟨Finset.mem_univ v₀, !₂[1 / 4, 1 / 2], ?_, ?_⟩
    · rw [ImageSegmentation.mem_voxelClosedBox]; intro r; fin_cases r <;> norm_num [v₀, Δ]
    · refine ⟨?_, fun hmem ↦ ?_⟩
      · rw [BSpline.closure_openBox_eq_closedBox (fun r ↦ by fin_cases r <;> norm_num),
          BSpline.mem_closedBox]; intro r; fin_cases r <;> norm_num
      · rw [(BSpline.isOpen_openBox _ _).interior_eq, BSpline.mem_openBox] at hmem
        have h0 := (hmem 0).1; norm_num at h0
  have hnot_open0 : ¬ ImageSegmentation.voxelOpenBox Δ v₀ ⊆ Ω := fun hsub ↦ by
    have hin := hsub (by
      rw [ImageSegmentation.mem_voxelOpenBox]; intro r; fin_cases r <;> norm_num [v₀, Δ] :
      !₂[(1 / 8 : ℝ), 1 / 2] ∈ ImageSegmentation.voxelOpenBox Δ v₀)
    rw [BSpline.mem_openBox] at hin; have h0 := (hin 0).1; norm_num at h0
  have hopen1 : ImageSegmentation.voxelOpenBox Δ v₁ ⊆ Ω := fun x hx ↦ by
    rw [ImageSegmentation.mem_voxelOpenBox] at hx; rw [BSpline.mem_openBox]; intro r; fin_cases r
    · have h := hx 0; dsimp [v₁, Δ] at h; norm_num at h
      change (1 / 4 : ℝ) < x 0 ∧ x 0 < 1; exact ⟨by linarith, h.2⟩
    · have h := hx 1; dsimp [v₁, Δ] at h; norm_num at h
      change (0 : ℝ) < x 1 ∧ x 1 < 1; exact ⟨h.1, h.2⟩
  have hmid_facet : !₂[(1 / 2 : ℝ), 1 / 2] ∈ facetSetOfPair cell (v₀, v₁) := by
    refine ⟨mem_frontier_voxelClosedBox_of_eq ?_ ⟨0, Or.inr ?_⟩,
        mem_frontier_voxelClosedBox_of_eq ?_ ⟨0, Or.inl ?_⟩⟩
    · rw [ImageSegmentation.mem_voxelClosedBox]; intro r; fin_cases r <;> norm_num [v₀, Δ]
    · norm_num [v₀, Δ]
    · rw [ImageSegmentation.mem_voxelClosedBox]; intro r; fin_cases r <;> norm_num [v₁, Δ]
    · norm_num [v₁, Δ]
  have hskel : (v₀, v₁) ∈ skeletonFacetPairs cell T_A Ω :=
    mem_skeletonFacetPairs.mpr ⟨hv₀_bg, hv₁_bg, hv_ne, !₂[1 / 2, 1 / 2], hmid_facet⟩
  have hghost : (v₀, v₁) ∈ ghostFacetPairs cell T_A Ω :=
    mem_ghostFacetPairs.mpr ⟨hskel, (mem_cutCells.mp hv₀_cut).2⟩
  have hghost_coer : IsCoercive (StabilizedStokes.stokesNitschePrimalForm 1 100 (1 / 32)
      (StabilizedStokes.spline2CellSymmGradOp (1 / 32))
      StabilizedStokes.spline2CellNormalStrainTrace StabilizedStokes.spline2CellDirichletTrace +
      StabilizedStokes.stokesGhostPenaltyForm 1 (1 / 2000) (1 / 32) 2
        (ghostFacetPairs cell T_A Ω)
        (fun q ↦ if q = (v₀, v₁) then StabilizedStokes.spline2CellJumpOp else 0)) := by
    rw [show StabilizedStokes.stokesGhostPenaltyForm 1 (1 / 2000) (1 / 32) 2
        (ghostFacetPairs cell T_A Ω)
        (fun q ↦ if q = (v₀, v₁) then StabilizedStokes.spline2CellJumpOp else 0) =
        StabilizedStokes.stokesGhostPenaltyForm (ιg := Fin 1) 1 (1 / 2000) (1 / 32) 2 Finset.univ
          (fun _ ↦ StabilizedStokes.spline2CellJumpOp) by
      ext u v; simp only [StabilizedStokes.stokesGhostPenaltyForm_apply, Fin.sum_univ_one]
      rw [Finset.sum_eq_single (v₀, v₁) (fun _ _ hq ↦ by simp [hq]) (absurd hghost ·)]; simp]
    exact StabilizedStokes.spline2Cell_coercive
  obtain ⟨_, _, hΩ1_eq, hk₀, hΩ_nested, _, _, _, hsel11, _, _, _, hpart, _, _, _⟩ :=
    ImageSegmentation.exists_thb_voxel_segmentation_2d_witness
  have hW_fin : FiniteDimensional ℝ W_h := finiteDimensional_thbRestrictedSubmodule _ _ _ _ _ _
  have : Fintype (BSpline.THBIndex ΩThb k₀ p m₀ 1) := Fintype.ofFinite _
  have h1_mem : (fun _ : Ω ↦ (1 : ℝ)) ∈ W_h := by
    dsimp only [W_h]; rw [thbRestrictedSubmodule_eq_span_range]
    have hsum_mem : (∑ s : BSpline.THBIndex ΩThb k₀ p m₀ 1, fun x : Ω ↦
        BSpline.truncBasis ΩThb k₀ p m₀ 1 s.1.1.val (fun i ↦ (s.1.2 i).val) x.1) ∈
        Submodule.span ℝ (Set.range fun s : BSpline.THBIndex ΩThb k₀ p m₀ 1 ↦
          fun x : Ω ↦ BSpline.truncBasis ΩThb k₀ p m₀ 1 s.1.1.val (fun i ↦ (s.1.2 i).val) x.1) :=
      Submodule.sum_mem _ fun s _ ↦ Submodule.subset_span ⟨s, rfl⟩
    convert hsum_mem using 1; ext x; simp only [Finset.sum_apply]
    have hx_half : x.1 ∈ BSpline.halfOpenBox 0 ![1, 1] := by
      have hxΩ := x.2; rw [BSpline.mem_openBox] at hxΩ; rw [BSpline.mem_halfOpenBox]; intro r
      fin_cases r
      · have h := hxΩ 0; dsimp at h; change (0 : ℝ) ≤ x.1 0 ∧ x.1 0 < 1; exact ⟨by linarith, h.2⟩
      · have h := hxΩ 1; dsimp at h; change (0 : ℝ) ≤ x.1 1 ∧ x.1 1 < 1; exact ⟨h.1.le, h.2⟩
    have h1 : (∑ s : BSpline.THBIndex ΩThb k₀ p m₀ 1,
        BSpline.truncBasis ΩThb k₀ p m₀ 1 s.1.1.val (fun i ↦ (s.1.2 i).val) x.1) =
        ∑ t ∈ (Finset.univ : Finset (Σ ℓ : Fin 2,
            BSpline.TensorIndex p (BSpline.dyadicLastIdx p m₀ ℓ.val))).filter
            (fun t ↦ BSpline.IsTHBSelected ΩThb k₀ p m₀ 1 t.1.val t.2),
          BSpline.truncBasis ΩThb k₀ p m₀ 1 t.1.val (fun i ↦ (t.2 i).val) x.1 :=
      Finset.sum_bij (fun s _ ↦ s.1) (fun s _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun t ht ↦ ⟨⟨t, (Finset.mem_filter.mp ht).2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
    rw [h1, Finset.sum_filter, Fintype.sum_sigma]; exact (hpart x.1 hx_half).symm
  let s11 : BSpline.THBIndex ΩThb k₀ p m₀ 1 :=
    ⟨⟨0, fun i ↦ ⟨1, by fin_cases i <;> simp [p, m₀, BSpline.numBasis_def]⟩⟩, hsel11⟩
  let f2 : Ω → ℝ := fun x ↦ BSpline.truncBasis ΩThb k₀ p m₀ 1 0 (fun i ↦ (s11.1.2 i).val) x.1
  have hf2_mem : f2 ∈ W_h := by
    dsimp only [W_h]; rw [thbRestrictedSubmodule_eq_span_range]
    exact Submodule.subset_span ⟨s11, rfl⟩
  have hrank2 : 2 ≤ Module.finrank ℝ W_h := by
    let x₁ : Ω := ⟨!₂[3 / 4, 1 / 2], by rw [BSpline.mem_openBox]; intro r; fin_cases r <;> norm_num⟩
    let x₂ : Ω := ⟨!₂[7 / 8, 1 / 2], by rw [BSpline.mem_openBox]; intro r; fin_cases r <;> norm_num⟩
    have heval : ∀ (y : Ω), 1 / 2 < y.1 0 → 1 / 2 ≤ y.1 1 → y.1 1 < 1 → y.1 0 < 1 →
        f2 y = 4 * (1 - y.1 0) * (1 - y.1 1) := fun y hy0 hy1l hy1r hy0r ↦ by
      have hnot : y.1 ∉ ΩThb 1 := by
        dsimp only [ΩThb]; rw [hΩ1_eq, ImageSegmentation.mem_voxelClosedBox]; push Not
        refine ⟨0, fun _ ↦ ?_⟩; norm_num [ΔThb, vThb₀]; exact hy0
      dsimp only [f2]
      rw [BSpline.truncBasis_eq_tensorBasisOn_of_notMem hk₀ hΩ_nested zero_lt_one _ hnot,
        BSpline.dyadicKnot_zero, BSpline.tensorBasisOn_apply, Fin.prod_univ_two]
      have hidx : ∀ i : Fin 2, (s11.1.2 i).val = 1 := fun i ↦ by fin_cases i <;> rfl
      simp only [hidx, k₀, p, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [basis1_clamped2_eval hy0.le hy0r, basis1_clamped2_eval hy1l hy1r]; ring
    have hf2_x1 : f2 x₁ = 1 / 2 := by
      rw [heval x₁ (by norm_num [x₁]) (by norm_num [x₁]) (by norm_num [x₁]) (by norm_num [x₁])]
      norm_num [x₁]
    have hf2_x2 : f2 x₂ = 1 / 4 := by
      rw [heval x₂ (by norm_num [x₂]) (by norm_num [x₂]) (by norm_num [x₂]) (by norm_num [x₂])]
      norm_num [x₂]
    have hli : LinearIndependent ℝ ![fun _ : Ω ↦ (1 : ℝ), f2] := by
      rw [Fintype.linearIndependent_iff]; intro c hc
      have e1 := congr_fun hc x₁; have e2 := congr_fun hc x₂
      simp only [Fin.sum_univ_two, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hf2_x1, hf2_x2] at e1 e2
      intro i; fin_cases i <;> dsimp <;> linarith
    have hcard : Module.finrank ℝ (Submodule.span ℝ (Set.range ![fun _ : Ω ↦ (1 : ℝ), f2])) =
        2 := by simp [finrank_span_eq_card hli]
    exact hcard.symm.trans_le (Submodule.finrank_mono (Submodule.span_le.mpr
      (Set.range_subset_iff.mpr fun i ↦ by fin_cases i <;> [exact h1_mem; exact hf2_mem])))
  have hmid_err : ∀ ρMax : ℕ, ‖uEx - uDisc ρMax‖ ≤ 1 / (768 * (4 : ℝ) ^ ρMax) := fun ρMax ↦ by
    have h2 := abs_integral_sub_octreeMidpoint_le (f := fun t : ℝ ↦ t ^ 2)
      (a := 1 / 4) (b := 1 / 2) (M₂ := 2) ρMax (by norm_num)
      (contDiff_id.pow 2).contDiffOn fun x _ ↦ by
        rw [iteratedDeriv_succ, iteratedDeriv_one, show (deriv fun t : ℝ ↦ t ^ 2) =
          fun t ↦ 2 * t from funext fun t ↦ by simp [(hasDerivAt_pow 2 t).deriv]]
        simp
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp only [uEx, uDisc, PiLp.sub_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_self, norm_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, Real.norm_eq_abs, sq_abs,
      Real.sqrt_sq_eq_abs]
    exact h2.trans_eq (by ring)
  have htend : Filter.Tendsto (fun ρMax : ℕ ↦ ‖uEx - uDisc ρMax‖) Filter.atTop (nhds 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _) hmid_err (by
      have ht := tendsto_octreeQuadrature_crime_zero (1 / 32 : ℝ) 1
      rwa [show (fun ρMax : ℕ ↦ (1 / 32 : ℝ) / (24 * (4 : ℝ) ^ ρMax * 1)) =
        fun ρMax ↦ 1 / (768 * (4 : ℝ) ^ ρMax) by ext; ring] at ht)
  refine ⟨hbg_eq, hcover, hv₀_cut, hnot_open0, hopen1, hghost, hskel, hmid_facet, hghost_coer,
    hW_fin, h1_mem, hrank2,
    fun e f hf ↦ exists_coordPolySubmodule_eqOn_meshElement_of_mem_thbAmbientSpan hk₀ 1 e hf,
    by decide, by decide, by decide,
    isExactOfDegree_octreeGaussLegendreRule_one 4 (by decide), ?_, hmid_err, htend⟩
  simpa [octreeQuadOrder_eq_zero_of_le 4 (le_rfl : 3 ≤ 3)] using
    isExactOfDegree_octreeGaussLegendreRule 4 3 3

end Witness2D
end Papers.arxiv_2106_12347.ImmersedFiniteCell
