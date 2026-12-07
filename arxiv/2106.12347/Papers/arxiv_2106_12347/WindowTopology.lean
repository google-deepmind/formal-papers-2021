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

public import PaperLib.Combinatorics.CubicalComplex.ChainComplex.EulerPoincare
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Order.Sigma

import PaperLib.Combinatorics.CubicalComplex.FaceVector.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Moving-Window Voxel Topology, Cubical Complexes, and Euler Characteristic

Formalization of the moving-window topological anomaly detection framework for binary voxel images,
covering:

- Canonical $d$-dimensional voxel grids `VoxelIndex`, thermometer embeddings `voxelSubcube` into the
  Boolean hypercube over `GridCoord`, and genuine cubical complexes `toCubicalComplex` whose
  subcube compatibility coincides with voxel vertex-adjacency.
- Vertex-adjacency simple graphs `voxelGraph`, finite connected region partitions
  `connectedRegions`, region Euler characteristics `voxelEulerChar`, and the cubical
  Euler–Poincaré bridge (`eulerChar_eq_sum_bettiNumber`) specialized to dimensions $2$ and $3$.
- Exact full-grid Euler collapse (`voxelEulerChar_univ`) via cubical products and formal disproof
  of the compiled source 3D Euler-characteristic formula on the $3 \times 3 \times 3$ hollow voxel
  shell `hollowShell3D` (`voxelEulerChar = 2` with a single connected region).
- Moving-window neighborhoods `movingWindow`, inner windows `innerWindow`, Euler buckets
  `eulerBuckets`, the complement-invariant comparison operator `windowCompare`, and the boundary
  mask `boundaryMask` and filtering operator `filterMask`.

## Main declarations

- `VoxelTopology.VoxelIndex`, `VoxelTopology.GridCoord`, `VoxelTopology.voxelSubcube`,
  `VoxelTopology.compatible_voxelSubcube_iff`, `VoxelTopology.toCubicalComplex`: canonical voxel
  grid, thermometer subcube embedding, and genuine cubical complex realization.
- `VoxelTopology.voxelGraph`, `VoxelTopology.connectedRegions`,
  `VoxelTopology.biUnion_connectedRegions`, `VoxelTopology.pairwiseDisjoint_connectedRegions`,
  `VoxelTopology.voxelEulerChar`, `VoxelTopology.voxelEulerChar_eq_sum_connectedRegions`,
  `VoxelTopology.eulerChar_eq_sum_bettiNumber`, `VoxelTopology.bettiNumber_top_eq_zero`,
  `VoxelTopology.eulerChar_eq_bettiNumber_two`,
  `VoxelTopology.eulerChar_eq_bettiNumber_three`: vertex-adjacency components, region Euler
  characteristics, top-degree Betti vanishing, and Euler–Poincaré identities.
- `VoxelTopology.voxelEulerChar_univ`, `VoxelTopology.hollowShell3D`,
  `VoxelTopology.connectedRegions_hollowShell3D`, `VoxelTopology.voxelEulerChar_hollowShell3D`,
  `VoxelTopology.hollowShell3D_eulerChar_ne_one_sub`, `VoxelTopology.hollowShell3D_betti_sum`:
  full-grid Euler collapse and formal 3D disproof of the source Euler formula.
- `VoxelTopology.movingWindow`, `VoxelTopology.mem_movingWindow_iff`,
  `VoxelTopology.innerWindow`, `VoxelTopology.eulerBuckets`, `VoxelTopology.windowCompare`,
  `VoxelTopology.windowCompare_compl`, `VoxelTopology.symmDiff_compl`,
  `VoxelTopology.boundaryMask`, `VoxelTopology.boundaryMask_compl`,
  `VoxelTopology.filterMask`, `VoxelTopology.filterMask_compl`: moving-window operators and
  complement invariances.

## Source correspondence

- Section 3.1 (`chapters/adaptive_segmentation.tex`):
  - Eq. (17): `VoxelTopology.movingWindow`, `VoxelTopology.mem_movingWindow_iff`.
  - Eq. (19): `VoxelTopology.voxelEulerChar`,
    `VoxelTopology.voxelEulerChar_eq_sum_connectedRegions`,
    `VoxelTopology.bettiNumber_top_eq_zero`, `VoxelTopology.eulerChar_eq_bettiNumber_two`,
    `VoxelTopology.eulerChar_eq_bettiNumber_three`.
  - Eq. (20): `VoxelTopology.eulerBuckets`,
    `VoxelTopology.eulerValues`.
  - Eq. (21): `VoxelTopology.windowCompare`,
    `VoxelTopology.windowCompare_compl`.
  - Eqs. (22)–(26): `VoxelTopology.boundaryMask`, `VoxelTopology.symmDiff_compl`,
    `VoxelTopology.boundaryMask_compl`, `VoxelTopology.filterMask`,
    `VoxelTopology.filterMask_compl`.

## Formalization notes

- In Eq. (19), the compiled source states
  $\chi(R) = 1 - \#\mathcal{V}_R$ for both $n_d = 2$ and $n_d = 3$. In dimension $3$, enclosed
  cavities contribute $+\beta_2$ rather than $-\beta_1$; the hollow $3 \times 3 \times 3$ voxel
  shell `hollowShell3D` forms a single connected region with $\chi = 2 \neq 1 - k$ for all
  $k \in \mathbb{N}$.
-/

public section

namespace Papers.arxiv_2106_12347.VoxelTopology

section VoxelCubicalComplex

/-- Canonical `d`-dimensional voxel index type with axis bounds `dims : Fin d → ℕ`. -/
abbrev VoxelIndex {d : ℕ} (dims : Fin d → ℕ) : Type :=
  ∀ i : Fin d, Fin (dims i)

/-- Thermometer coordinate index `(i, m)` with `i : Fin d` and `m : Fin (dims i)` supporting the
cubical complex embedding of a `d`-dimensional voxel grid. -/
structure GridCoord {d : ℕ} (dims : Fin d → ℕ) : Type where
  /-- Axis index `i : Fin d`. -/
  axis : Fin d
  /-- Thermometer position along axis `axis`. -/
  pos : Fin (dims axis)

/-- Equivalence between `GridCoord dims` and `Σ i : Fin d, Fin (dims i)`. -/
@[expose] def gridCoordEquivSigma {d : ℕ} (dims : Fin d → ℕ) :
    GridCoord dims ≃ Σ i : Fin d, Fin (dims i) where
  toFun p := ⟨p.axis, p.pos⟩
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
lemma gridCoordEquivSigma_apply {d : ℕ} (dims : Fin d → ℕ) (p : GridCoord dims) :
    gridCoordEquivSigma dims p = ⟨p.axis, p.pos⟩ := rfl

@[simp]
lemma gridCoordEquivSigma_symm_apply {d : ℕ} (dims : Fin d → ℕ)
    (p : Σ i : Fin d, Fin (dims i)) :
    (gridCoordEquivSigma dims).symm p = ⟨p.1, p.2⟩ := rfl

/-- Fintype instance on `GridCoord dims`. -/
scoped instance instFintypeGridCoord {d : ℕ} (dims : Fin d → ℕ) : Fintype (GridCoord dims) :=
  Fintype.ofEquiv _ (gridCoordEquivSigma dims).symm

/-- Lexicographic linear order on `GridCoord dims`, supplying a compatible `DecidableEq`. -/
scoped instance instLinearOrderGridCoord {d : ℕ} (dims : Fin d → ℕ) :
    LinearOrder (GridCoord dims) :=
  LinearOrder.lift' (fun p : GridCoord dims ↦ toLex (gridCoordEquivSigma dims p))
    (toLex.injective.comp (gridCoordEquivSigma dims).injective)

/-- Thermometer subcube embedding of a voxel `v : VoxelIndex dims` into `{false, true} ^ GridCoord`:
at `⟨i, m⟩`, coordinates below `(v i).val` are `some true`, coordinate `(v i).val` is free
(`none`), and coordinates above `(v i).val` are `some false`. -/
@[expose]
def voxelSubcube {d : ℕ} (dims : Fin d → ℕ) (v : VoxelIndex dims) : Subcube (GridCoord dims) :=
  ⟨fun ⟨i, m⟩ ↦
    if m.val < (v i).val then some true
    else if m.val = (v i).val then none
    else some false⟩

lemma voxelSubcube_def {d : ℕ} (dims : Fin d → ℕ) (v : VoxelIndex dims) :
    voxelSubcube dims v =
      ⟨fun ⟨i, m⟩ ↦
        if m.val < (v i).val then some true
        else if m.val = (v i).val then none
        else some false⟩ := rfl

@[simp, grind =]
lemma voxelSubcube_apply {d : ℕ} (dims : Fin d → ℕ) (v : VoxelIndex dims)
    (i : Fin d) (m : Fin (dims i)) :
    voxelSubcube dims v ⟨i, m⟩ =
      if m.val < (v i).val then some true
      else if m.val = (v i).val then none
      else some false := rfl

lemma voxelSubcube_apply_self {d : ℕ} (dims : Fin d → ℕ) (v : VoxelIndex dims) (i : Fin d) :
    voxelSubcube dims v ⟨i, v i⟩ = none := by simp

lemma voxelSubcube_injective {d : ℕ} (dims : Fin d → ℕ) :
    Function.Injective (voxelSubcube dims) := by
  intro u v huv
  ext i
  have h := congrArg (fun c : Subcube (GridCoord dims) ↦ c ⟨i, u i⟩) huv
  rw [voxelSubcube_apply_self, voxelSubcube_apply] at h
  by_cases hlt : (u i).val < (v i).val
  · simp [hlt] at h
  · by_cases heq : (u i).val = (v i).val
    · exact heq
    · simp [hlt, heq] at h

lemma freeSet_voxelSubcube {d : ℕ} (dims : Fin d → ℕ) (v : VoxelIndex dims) :
    (voxelSubcube dims v).freeSet =
      Set.range (fun i : Fin d ↦ (⟨i, v i⟩ : GridCoord dims)) := by
  ext ⟨i, m⟩
  simp only [Subcube.mem_freeSet_iff, voxelSubcube_apply, Set.mem_range]
  constructor
  · intro h
    split_ifs at h with hlt heq
    exact ⟨i, congrArg (fun x ↦ (⟨i, x⟩ : GridCoord dims)) (Fin.ext heq.symm)⟩
  · rintro ⟨j, hj⟩
    have hax : j = i := congrArg GridCoord.axis hj
    subst hax
    have hm : v j = m := Fin.ext (by simpa using congrArg (fun p : GridCoord dims ↦ (p.pos : ℕ)) hj)
    simp [← hm]

/-- Every thermometer voxel subcube `voxelSubcube dims v` has combinatorial dimension `d`. -/
@[simp]
theorem dim_voxelSubcube {d : ℕ} (dims : Fin d → ℕ) (v : VoxelIndex dims) :
    (voxelSubcube dims v).dim = d := by
  rw [Subcube.dim_def, freeSet_voxelSubcube, Set.ncard_range_of_injective]
  · simp
  · intro i j hij
    exact congrArg GridCoord.axis hij

/-- Two thermometer voxel subcubes are compatible in the Metropolis–Rota face lattice if and only if
the corresponding voxels differ by at most `1` in every coordinate (sharing at least a vertex). -/
theorem compatible_voxelSubcube_iff {d : ℕ} (dims : Fin d → ℕ) (u v : VoxelIndex dims) :
    (voxelSubcube dims u).Compatible (voxelSubcube dims v) ↔
      ∀ i : Fin d, Int.natAbs ((u i : ℤ) - (v i : ℤ)) ≤ 1 := by
  rw [Subcube.compatible_iff]
  constructor
  · intro h i
    by_contra hgt
    have hcases : (u i : ℤ) - (v i : ℤ) ≥ 2 ∨ (v i : ℤ) - (u i : ℤ) ≥ 2 := by omega
    rcases hcases with h1 | h2
    · let m : Fin (dims i) := ⟨(v i).val + 1, by omega⟩
      have hu : voxelSubcube dims u ⟨i, m⟩ = some true := by
        simp [m, show (v i).val + 1 < (u i).val by omega]
      cases h ⟨i, m⟩ true false hu (by simp [m])
    · let m : Fin (dims i) := ⟨(u i).val + 1, by omega⟩
      have hv : voxelSubcube dims v ⟨i, m⟩ = some true := by
        simp [m, show (u i).val + 1 < (v i).val by omega]
      cases h ⟨i, m⟩ false true (by simp [m]) hv
  · intro h ⟨i, m⟩ b₁ b₂ hu hv
    have hi := h i
    rw [voxelSubcube_apply] at hu hv
    split_ifs at hu with hu1 hu2 <;> split_ifs at hv with hv1 hv2
    · cases hu; cases hv; rfl
    · cases hu; cases hv; omega
    · cases hu; cases hv; omega
    · cases hu; cases hv; rfl

/-- Genuine cubical complex realization of a finite voxel set `V : Finset (VoxelIndex dims)`,
formed as the union of the principal closed `d`-cubes of its voxels. -/
@[expose] def toCubicalComplex {d : ℕ} (dims : Fin d → ℕ) (V : Finset (VoxelIndex dims)) :
    CubicalComplex (GridCoord dims) :=
  V.sup fun v ↦ CubicalComplex.cube (voxelSubcube dims v) (Subcube.isFiniteDim_of_finite _)

lemma toCubicalComplex_def {d : ℕ} (dims : Fin d → ℕ) (V : Finset (VoxelIndex dims)) :
    toCubicalComplex dims V =
      V.sup fun v ↦
        CubicalComplex.cube (voxelSubcube dims v) (Subcube.isFiniteDim_of_finite _) := rfl

@[simp, grind =]
theorem mem_toCubicalComplex_iff {d : ℕ} {dims : Fin d → ℕ} {V : Finset (VoxelIndex dims)}
    {c : Subcube (GridCoord dims)} :
    c ∈ toCubicalComplex dims V ↔ ∃ v ∈ V, c ≤ voxelSubcube dims v := by
  classical
  induction V using Finset.induction with
  | empty => simp [toCubicalComplex_def]
  | @insert v V _ ih =>
    rw [toCubicalComplex_def, Finset.sup_insert, CubicalComplex.mem_sup_iff,
      CubicalComplex.mem_cube_iff, ← toCubicalComplex_def, ih]
    simp

@[simp]
theorem toCubicalComplex_empty {d : ℕ} (dims : Fin d → ℕ) :
    toCubicalComplex dims ∅ = ⊥ := by ext c; simp

@[simp]
theorem toCubicalComplex_singleton {d : ℕ} (dims : Fin d → ℕ) (v : VoxelIndex dims) :
    toCubicalComplex dims {v} =
      CubicalComplex.cube (voxelSubcube dims v) (Subcube.isFiniteDim_of_finite _) := by ext c; simp

/-- Cubical realization commutes with finite unions of voxel sets. -/
theorem toCubicalComplex_union {d : ℕ} (dims : Fin d → ℕ) (U V : Finset (VoxelIndex dims)) :
    toCubicalComplex dims (U ∪ V) = toCubicalComplex dims U ⊔ toCubicalComplex dims V := by
  ext c
  simp only [mem_toCubicalComplex_iff, Finset.mem_union, CubicalComplex.mem_sup_iff,
    or_and_right, exists_or]

/-- Inserting a voxel adjoins its principal closed `d`-cube to the cubical realization. -/
theorem toCubicalComplex_insert {d : ℕ} (dims : Fin d → ℕ) (v : VoxelIndex dims)
    (V : Finset (VoxelIndex dims)) :
    toCubicalComplex dims (insert v V) =
      CubicalComplex.cube (voxelSubcube dims v) (Subcube.isFiniteDim_of_finite _) ⊔
        toCubicalComplex dims V := by
  rw [← Finset.singleton_union, toCubicalComplex_union, toCubicalComplex_singleton]

/-- Cubical realization is monotone under inclusion of finite voxel sets. -/
theorem toCubicalComplex_mono {d : ℕ} {dims : Fin d → ℕ} {U V : Finset (VoxelIndex dims)}
    (hUV : U ⊆ V) : toCubicalComplex dims U ≤ toCubicalComplex dims V := by
  intro c hc
  obtain ⟨v, hv, hcv⟩ := mem_toCubicalComplex_iff.mp hc
  exact mem_toCubicalComplex_iff.mpr ⟨v, hUV hv, hcv⟩

/-- Every finite voxel complex `toCubicalComplex dims V` has finitely many cells. -/
theorem finite_cells_toCubicalComplex {d : ℕ} (dims : Fin d → ℕ)
    (V : Finset (VoxelIndex dims)) : (toCubicalComplex dims V).cells.Finite :=
  Set.toFinite _

/-- Every cell in `toCubicalComplex dims V` has combinatorial dimension at most `d`. -/
theorem dim_le_of_mem_toCubicalComplex {d : ℕ} {dims : Fin d → ℕ} {V : Finset (VoxelIndex dims)}
    {c : Subcube (GridCoord dims)} (hc : c ∈ toCubicalComplex dims V) : c.dim ≤ d := by
  obtain ⟨v, _, hcv⟩ := mem_toCubicalComplex_iff.mp hc
  calc
    c.dim ≤ (voxelSubcube dims v).dim := (Subcube.isFiniteDim_of_finite _).dim_mono hcv
    _ = d := dim_voxelSubcube dims v

/-- Pairwise incompatible voxel sets yield disjoint cubical complexes with trivial infimum `⊥`. -/
theorem toCubicalComplex_inf_eq_bot_of_not_compatible {d : ℕ} {dims : Fin d → ℕ}
    {U V : Finset (VoxelIndex dims)}
    (h : ∀ u ∈ U, ∀ v ∈ V, ¬ (voxelSubcube dims u).Compatible (voxelSubcube dims v)) :
    toCubicalComplex dims U ⊓ toCubicalComplex dims V = ⊥ := by
  ext c
  simp only [CubicalComplex.mem_inf_iff, mem_toCubicalComplex_iff, CubicalComplex.notMem_bot,
    iff_false]
  rintro ⟨⟨u, hu, hcu⟩, ⟨v, hv, hcv⟩⟩
  exact h u hu v hv (Subcube.compatible_of_le_of_le hcu hcv)

end VoxelCubicalComplex

section GraphAndEulerPoincare

/-- Vertex-adjacency simple graph on `VoxelIndex dims`: two distinct voxels are adjacent if and only
if their coordinates differ by at most `1` along every axis. -/
def voxelGraph {d : ℕ} (dims : Fin d → ℕ) : SimpleGraph (VoxelIndex dims) where
  Adj u v := u ≠ v ∧ ∀ i : Fin d, Int.natAbs ((u i : ℤ) - (v i : ℤ)) ≤ 1
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun i ↦ by rw [← Int.natAbs_neg, neg_sub]; exact h.2 i⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

lemma voxelGraph_adj_iff {d : ℕ} (dims : Fin d → ℕ) (u v : VoxelIndex dims) :
    (voxelGraph dims).Adj u v ↔
      u ≠ v ∧ ∀ i : Fin d, Int.natAbs ((u i : ℤ) - (v i : ℤ)) ≤ 1 := Iff.rfl

/-- Two distinct voxels are adjacent in `voxelGraph dims` if and only if their thermometer subcubes
are compatible (share at least a vertex). -/
theorem voxelGraph_adj_iff_compatible {d : ℕ} (dims : Fin d → ℕ) (u v : VoxelIndex dims) :
    (voxelGraph dims).Adj u v ↔ u ≠ v ∧ (voxelSubcube dims u).Compatible (voxelSubcube dims v) := by
  rw [voxelGraph_adj_iff, compatible_voxelSubcube_iff]

/-- Decidability of adjacency in `voxelGraph dims`. -/
scoped instance instDecidableRelVoxelGraphAdj {d : ℕ} (dims : Fin d → ℕ) :
    DecidableRel (voxelGraph dims).Adj := fun u v ↦
  inferInstanceAs
    (Decidable (u ≠ v ∧ ∀ i : Fin d, Int.natAbs ((u i : ℤ) - (v i : ℤ)) ≤ 1))

/-- Finite partition of a voxel subset `V` into vertex-connected components of
`(voxelGraph dims).induce (V : Set (VoxelIndex dims))`. -/
@[expose] noncomputable def connectedRegions {d : ℕ} (dims : Fin d → ℕ)
    (V : Finset (VoxelIndex dims)) : Finset (Finset (VoxelIndex dims)) := by
  classical
  exact V.image fun u ↦ V.filter fun v ↦
    ∃ hu : u ∈ V, ∃ hv : v ∈ V,
      ((voxelGraph dims).induce (V : Set (VoxelIndex dims))).Reachable ⟨u, hu⟩ ⟨v, hv⟩

lemma connectedRegions_def {d : ℕ} (dims : Fin d → ℕ) (V : Finset (VoxelIndex dims)) :
    connectedRegions dims V = by
      classical
      exact V.image fun u ↦ V.filter fun v ↦
        ∃ hu : u ∈ V, ∃ hv : v ∈ V,
          ((voxelGraph dims).induce (V : Set (VoxelIndex dims))).Reachable ⟨u, hu⟩ ⟨v, hv⟩ :=
  rfl

/-- Membership in `connectedRegions dims V` characterizes the vertex sets of connected components
of `(voxelGraph dims).induce V`. -/
theorem mem_connectedRegions_iff {d : ℕ} {dims : Fin d → ℕ} {V R : Finset (VoxelIndex dims)} :
    R ∈ connectedRegions dims V ↔
      ∃ C : ((voxelGraph dims).induce (V : Set (VoxelIndex dims))).ConnectedComponent,
        (R : Set (VoxelIndex dims)) = Subtype.val '' C.supp := by
  classical
  rw [connectedRegions_def, Finset.mem_image]
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨((voxelGraph dims).induce (V : Set (VoxelIndex dims))).connectedComponentMk
      ⟨u, hu⟩, ?_⟩
    ext v
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_coe, Set.mem_image,
      Subtype.exists]
    constructor
    · exact fun ⟨hv, _, _, hr⟩ ↦ ⟨v, hv, SimpleGraph.ConnectedComponent.eq.mpr hr.symm, rfl⟩
    · rintro ⟨w, hw, hr, rfl⟩; exact ⟨hw, hu, hw, (SimpleGraph.ConnectedComponent.eq.mp hr).symm⟩
  · rintro ⟨C, hC⟩
    obtain ⟨⟨u, hu⟩, hCu⟩ := C.exists_rep
    refine ⟨u, hu, Finset.coe_injective ?_⟩
    rw [hC, ← hCu]; ext v
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_coe, Set.mem_image, Subtype.exists]
    constructor
    · exact fun ⟨hv, _, _, hr⟩ ↦ ⟨v, hv, SimpleGraph.ConnectedComponent.eq.mpr hr.symm, rfl⟩
    · rintro ⟨w, hw, hr, rfl⟩; exact ⟨hw, hu, hw, (SimpleGraph.ConnectedComponent.eq.mp hr).symm⟩

@[simp]
theorem connectedRegions_empty {d : ℕ} (dims : Fin d → ℕ) :
    connectedRegions dims ∅ = ∅ := by
  ext R
  rw [mem_connectedRegions_iff]
  simp only [Finset.notMem_empty, iff_false, not_exists]
  intro C _
  obtain ⟨x, _⟩ := C.nonempty_supp
  exact (Finset.notMem_empty _ x.2).elim

/-- Every connected region in `connectedRegions dims V` is nonempty. -/
theorem nonempty_of_mem_connectedRegions {d : ℕ} {dims : Fin d → ℕ}
    {V R : Finset (VoxelIndex dims)} (hR : R ∈ connectedRegions dims V) : R.Nonempty := by
  obtain ⟨C, hC⟩ := mem_connectedRegions_iff.mp hR
  rw [← Finset.coe_nonempty, hC]
  exact C.nonempty_supp.image Subtype.val

/-- Every connected region in `connectedRegions dims V` is a subset of `V`. -/
theorem subset_of_mem_connectedRegions {d : ℕ} {dims : Fin d → ℕ}
    {V R : Finset (VoxelIndex dims)} (hR : R ∈ connectedRegions dims V) : R ⊆ V := by
  obtain ⟨C, hC⟩ := mem_connectedRegions_iff.mp hR
  rw [← Finset.coe_subset, hC]
  rintro _ ⟨x, _, rfl⟩
  exact x.2

/-- Distinct connected regions in `connectedRegions dims V` are pairwise disjoint. -/
theorem pairwiseDisjoint_connectedRegions {d : ℕ} (dims : Fin d → ℕ)
    (V : Finset (VoxelIndex dims)) :
    (connectedRegions dims V : Set (Finset (VoxelIndex dims))).PairwiseDisjoint id := by
  intro R₁ hR₁ R₂ hR₂ hne
  obtain ⟨C₁, hC₁⟩ := mem_connectedRegions_iff.mp hR₁
  obtain ⟨C₂, hC₂⟩ := mem_connectedRegions_iff.mp hR₂
  have hCne : C₁ ≠ C₂ := fun h ↦ hne (Finset.coe_injective (hC₁.trans (h ▸ hC₂).symm))
  dsimp only [Function.onFun, id_eq]
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  obtain ⟨y₁, hy₁, rfl⟩ := hC₁ ▸ (Finset.mem_coe.mpr hx₁)
  obtain ⟨y₂, hy₂, hy⟩ := hC₂ ▸ (Finset.mem_coe.mpr hx₂)
  have hy_eq : y₁ = y₂ := Subtype.ext hy.symm
  subst hy_eq
  exact (SimpleGraph.pairwise_disjoint_supp_connectedComponent _ hCne).le_bot ⟨hy₁, hy₂⟩

@[simp]
theorem biUnion_connectedRegions {d : ℕ} (dims : Fin d → ℕ)
    (V : Finset (VoxelIndex dims)) :
    (connectedRegions dims V).biUnion id = V := by
  ext v
  simp only [Finset.mem_biUnion, id_eq]
  constructor
  · rintro ⟨R, hR, hv⟩
    exact subset_of_mem_connectedRegions hR hv
  · intro hv
    classical
    refine ⟨V.filter (fun w ↦ ∃ hv' hw', ((voxelGraph dims).induce (V : Set _)).Reachable
      ⟨v, hv'⟩ ⟨w, hw'⟩), ?_, ?_⟩
    · rw [connectedRegions_def]
      exact Finset.mem_image_of_mem _ hv
    · exact Finset.mem_filter.mpr ⟨hv, hv, hv, SimpleGraph.Reachable.refl _⟩

/-- Every connected region in `connectedRegions dims V` is closed under adjacency within `V`. -/
theorem isolated_of_mem_connectedRegions {d : ℕ} {dims : Fin d → ℕ}
    {V R : Finset (VoxelIndex dims)} (hR : R ∈ connectedRegions dims V)
    {u : VoxelIndex dims} (hu : u ∈ R) {v : VoxelIndex dims} (hv : v ∈ V)
    (hadj : (voxelGraph dims).Adj u v) : v ∈ R := by
  obtain ⟨C, hC⟩ := mem_connectedRegions_iff.mp hR
  obtain ⟨x, hx, rfl⟩ := hC ▸ (Finset.mem_coe.mpr hu)
  have hvC : (⟨v, hv⟩ : (V : Set (VoxelIndex dims))) ∈ C.supp := by
    refine (SimpleGraph.ConnectedComponent.mem_supp_congr_adj C ?_).mp hx
    exact hadj
  rw [← Finset.mem_coe, hC]
  exact ⟨⟨v, hv⟩, hvC, rfl⟩

/-- Every connected region `R ∈ connectedRegions dims V` induces a connected subgraph of
`voxelGraph dims`. -/
theorem connected_of_mem_connectedRegions {d : ℕ} {dims : Fin d → ℕ}
    {V R : Finset (VoxelIndex dims)} (hR : R ∈ connectedRegions dims V) :
    ((voxelGraph dims).induce (R : Set (VoxelIndex dims))).Connected := by
  obtain ⟨C, hC⟩ := mem_connectedRegions_iff.mp hR
  let f : C.toSimpleGraph →g (voxelGraph dims).induce (R : Set (VoxelIndex dims)) :=
    { toFun := fun x ↦ ⟨x.1.1, Finset.mem_coe.mp (by rw [hC]; exact ⟨x.1, x.2, rfl⟩)⟩
      map_rel' := fun hadj ↦ hadj }
  have hsurj : Function.Surjective f := by
    rintro ⟨v, hv⟩
    obtain ⟨x, hx, rfl⟩ := hC ▸ Finset.mem_coe.mpr hv
    exact ⟨⟨x, hx⟩, rfl⟩
  obtain ⟨r, hr⟩ := nonempty_of_mem_connectedRegions hR
  exact { preconnected := (C.connected_toSimpleGraph.preconnected).map f hsurj
          nonempty := ⟨⟨r, hr⟩⟩ }

/-- The cardinality of `connectedRegions dims V` equals the number of graph connected components
of `(voxelGraph dims).induce V`. -/
theorem card_connectedRegions_eq {d : ℕ} (dims : Fin d → ℕ)
    (V : Finset (VoxelIndex dims)) :
    (connectedRegions dims V).card =
      Nat.card ((voxelGraph dims).induce (V : Set (VoxelIndex dims))).ConnectedComponent := by
  classical
  let reg (C : ((voxelGraph dims).induce (V : Set (VoxelIndex dims))).ConnectedComponent) :
      Finset (VoxelIndex dims) :=
    V.filter fun v ↦ ∃ hv,
      ((voxelGraph dims).induce (V : Set _)).connectedComponentMk ⟨v, hv⟩ = C
  have hcoe : ∀ C, (reg C : Set (VoxelIndex dims)) = Subtype.val '' C.supp := by
    intro C
    ext v
    simp only [reg, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_coe, Set.mem_image,
      Subtype.exists, SimpleGraph.ConnectedComponent.mem_supp_iff]
    constructor
    · exact fun ⟨_, hv', h⟩ ↦ ⟨v, hv', h, rfl⟩
    · rintro ⟨w, hw, h, rfl⟩; exact ⟨hw, hw, h⟩
  let e : ((voxelGraph dims).induce (V : Set (VoxelIndex dims))).ConnectedComponent ≃
      {R : Finset (VoxelIndex dims) // R ∈ connectedRegions dims V} :=
    { toFun := fun C ↦ ⟨reg C, mem_connectedRegions_iff.mpr ⟨C, hcoe C⟩⟩
      invFun := fun R ↦ (mem_connectedRegions_iff.mp R.2).choose
      left_inv := fun C ↦ by
        have hspec := (mem_connectedRegions_iff.mp
          (mem_connectedRegions_iff.mpr ⟨C, hcoe C⟩)).choose_spec
        apply SimpleGraph.ConnectedComponent.supp_injective
        apply Set.image_injective.mpr Subtype.val_injective
        rw [← hspec, hcoe]
      right_inv := fun R ↦ Subtype.ext <| Finset.coe_injective <| by
        rw [hcoe, ← (mem_connectedRegions_iff.mp R.2).choose_spec] }
  rw [← Fintype.card_coe (connectedRegions dims V), ← Nat.card_eq_fintype_card,
    Nat.card_congr e.symm]

private lemma mem_of_walk_of_isolated {d : ℕ} {dims : Fin d → ℕ} {V R : Finset (VoxelIndex dims)}
    (hiso : ∀ u ∈ R, ∀ v ∈ V, (voxelGraph dims).Adj u v → v ∈ R)
    {x y : (V : Set (VoxelIndex dims))} (w : ((voxelGraph dims).induce (V : Set _)).Walk x y)
    (hx : x.1 ∈ R) : y.1 ∈ R := by
  induction w with
  | nil => exact hx
  | @cons u v _ hadj _ ih => exact ih (hiso u.1 hx v.1 v.2 hadj)

/-- Characterization of `connectedRegions dims V` by an explicit partition into nonempty,
vertex-connected, isolated subsets of `V`. -/
theorem connectedRegions_eq_of_partition {d : ℕ} {dims : Fin d → ℕ}
    {V : Finset (VoxelIndex dims)} {P : Finset (Finset (VoxelIndex dims))}
    (hne : ∀ R ∈ P, R.Nonempty)
    (hconn : ∀ R ∈ P, ((voxelGraph dims).induce (R : Set (VoxelIndex dims))).Preconnected)
    (hiso : ∀ R ∈ P, ∀ u ∈ R, ∀ v ∈ V, (voxelGraph dims).Adj u v → v ∈ R)
    (hcov : P.biUnion id = V) :
    connectedRegions dims V = P := by
  have hsub : ∀ R ∈ P, R ⊆ V := fun R hR x hx ↦ by
    rw [← hcov]
    exact Finset.mem_biUnion.mpr ⟨R, hR, hx⟩
  have hmatch : ∀ (R) (hR : R ∈ P) (r) (hr : r ∈ R), (R : Set (VoxelIndex dims)) =
      Subtype.val '' (((voxelGraph dims).induce (V : Set (VoxelIndex dims))).connectedComponentMk
        ⟨r, hsub R hR hr⟩).supp := by
    intro R hR r hr
    ext v
    simp only [Set.mem_image, SimpleGraph.ConnectedComponent.mem_supp_iff,
      SimpleGraph.ConnectedComponent.eq, Subtype.exists, Finset.mem_coe]
    constructor
    · intro hv
      refine ⟨v, hsub R hR hv, ?_, rfl⟩
      exact ((hconn R hR ⟨r, hr⟩ ⟨v, hv⟩).symm).map
        (SimpleGraph.induceHomOfLE _ (Finset.coe_subset.mpr (hsub R hR))).toHom
    · rintro ⟨w, hw, ⟨p⟩, rfl⟩
      exact mem_of_walk_of_isolated (hiso R hR) p.reverse hr
  ext R
  constructor
  · intro hR
    obtain ⟨r, hr⟩ := nonempty_of_mem_connectedRegions hR
    have hrV : r ∈ V := subset_of_mem_connectedRegions hR hr
    rw [← hcov, Finset.mem_biUnion] at hrV
    obtain ⟨R', hR', hrR'⟩ := hrV
    obtain ⟨C, hC⟩ := mem_connectedRegions_iff.mp hR
    obtain ⟨y, hy, hyr⟩ := hC ▸ (Finset.mem_coe.mpr hr)
    have hrC : (⟨r, subset_of_mem_connectedRegions hR hr⟩ : V) ∈ C.supp :=
      (Subtype.ext hyr : y = ⟨r, subset_of_mem_connectedRegions hR hr⟩) ▸ hy
    have hCeq : C = ((voxelGraph dims).induce (V : Set _)).connectedComponentMk
        ⟨r, hsub R' hR' hrR'⟩ := by
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hrC
      exact hrC.symm
    have hRR' : R = R' := Finset.coe_injective (by rw [hC, hCeq, ← hmatch R' hR' r hrR'])
    rw [hRR']
    exact hR'
  · intro hR
    obtain ⟨r, hr⟩ := hne R hR
    exact mem_connectedRegions_iff.mpr
      ⟨((voxelGraph dims).induce (V : Set _)).connectedComponentMk ⟨r, hsub R hR hr⟩,
        hmatch R hR r hr⟩

/-- One step of vertex-adjacency expansion inside `R`. -/
def reachStep {d : ℕ} (dims : Fin d → ℕ) (R S : Finset (VoxelIndex dims)) :
    Finset (VoxelIndex dims) :=
  S ∪ R.filter fun v ↦ ∃ u ∈ S, (voxelGraph dims).Adj u v

/-- `n`-step BFS reachability closure starting from `{r}` inside `R`. -/
def reachClosure {d : ℕ} (dims : Fin d → ℕ) (R : Finset (VoxelIndex dims))
    (r : VoxelIndex dims) : ℕ → Finset (VoxelIndex dims)
  | 0 => {r}
  | n + 1 => reachStep dims R (reachClosure dims R r n)

private lemma reachable_of_mem_reachClosure {d : ℕ} {dims : Fin d → ℕ}
    {R : Finset (VoxelIndex dims)} {r : VoxelIndex dims} (hr : r ∈ R) :
    ∀ n {u : VoxelIndex dims}, u ∈ reachClosure dims R r n →
      ∃ huR : u ∈ R,
        ((voxelGraph dims).induce (R : Set (VoxelIndex dims))).Reachable ⟨r, hr⟩ ⟨u, huR⟩
  | 0, u, hu => by
    rw [reachClosure, Finset.mem_singleton] at hu
    subst hu
    exact ⟨hr, SimpleGraph.Reachable.refl _⟩
  | n + 1, u, hu => by
    rw [reachClosure, reachStep, Finset.mem_union, Finset.mem_filter] at hu
    rcases hu with hu | ⟨huR, w, hw, hadj⟩
    · exact reachable_of_mem_reachClosure hr n hu
    · obtain ⟨hwR, hreach⟩ := reachable_of_mem_reachClosure hr n hw
      exact ⟨huR, hreach.trans (SimpleGraph.Adj.reachable (hadj :
        ((voxelGraph dims).induce (R : Set (VoxelIndex dims))).Adj ⟨w, hwR⟩ ⟨u, huR⟩))⟩

/-- If `R ⊆ reachClosure dims R r n` for some `r ∈ R` and step count `n`, then `R` induces a
preconnected subgraph of `voxelGraph dims`. -/
theorem preconnected_of_subset_reachClosure {d : ℕ} {dims : Fin d → ℕ}
    {R : Finset (VoxelIndex dims)} {r : VoxelIndex dims} (hr : r ∈ R) (n : ℕ)
    (hsub : R ⊆ reachClosure dims R r n) :
    ((voxelGraph dims).induce (R : Set (VoxelIndex dims))).Preconnected := by
  intro ⟨u, hu⟩ ⟨v, hv⟩
  obtain ⟨_, hru⟩ := reachable_of_mem_reachClosure hr n (hsub hu)
  obtain ⟨_, hrv⟩ := reachable_of_mem_reachClosure hr n (hsub hv)
  exact hru.symm.trans hrv

/-- Combinatorial Euler characteristic of a finite voxel region `V`, defined as the Euler
characteristic of its cubical complex realization `toCubicalComplex dims V`. -/
@[expose] noncomputable def voxelEulerChar {d : ℕ} (dims : Fin d → ℕ)
    (V : Finset (VoxelIndex dims)) : ℤ :=
  (toCubicalComplex dims V).eulerChar

lemma voxelEulerChar_def {d : ℕ} (dims : Fin d → ℕ) (V : Finset (VoxelIndex dims)) :
    voxelEulerChar dims V = (toCubicalComplex dims V).eulerChar := rfl

@[simp]
theorem voxelEulerChar_empty {d : ℕ} (dims : Fin d → ℕ) :
    voxelEulerChar dims ∅ = 0 := by
  rw [voxelEulerChar_def, toCubicalComplex_empty, CubicalComplex.eulerChar_bot]

@[simp]
theorem voxelEulerChar_singleton {d : ℕ} (dims : Fin d → ℕ) (v : VoxelIndex dims) :
    voxelEulerChar dims {v} = 1 := by
  rw [voxelEulerChar_def, toCubicalComplex_singleton]
  exact CubicalComplex.eulerChar_cube (voxelSubcube dims v) (Subcube.isFiniteDim_of_finite _)

/-- Additivity of `voxelEulerChar` over connected components of `V`. -/
theorem voxelEulerChar_eq_sum_connectedRegions {d : ℕ} (dims : Fin d → ℕ)
    (V : Finset (VoxelIndex dims)) :
    voxelEulerChar dims V = ∑ R ∈ connectedRegions dims V, voxelEulerChar dims R := by
  classical
  have hsum : ∀ P : Finset (Finset (VoxelIndex dims)),
      P ⊆ connectedRegions dims V →
      (toCubicalComplex dims (P.biUnion id)).eulerChar =
        ∑ R ∈ P, (toCubicalComplex dims R).eulerChar := by
    intro P hP
    induction P using Finset.induction with
    | empty => simp
    | @insert R P hRP ih =>
      have hP' : P ⊆ connectedRegions dims V := (Finset.insert_subset_iff.mp hP).2
      have hR : R ∈ connectedRegions dims V := (Finset.insert_subset_iff.mp hP).1
      rw [Finset.biUnion_insert, id_eq, toCubicalComplex_union, Finset.sum_insert hRP]
      have hinf : toCubicalComplex dims R ⊓ toCubicalComplex dims (P.biUnion id) = ⊥ := by
        refine toCubicalComplex_inf_eq_bot_of_not_compatible fun u hu v hv hcomp ↦ ?_
        obtain ⟨S, hSP, hvS⟩ := Finset.mem_biUnion.mp hv
        have hS : S ∈ connectedRegions dims V := hP' hSP
        have hRS : R ≠ S := fun heq ↦ hRP (heq ▸ hSP)
        have hdisj := Finset.disjoint_left.mp (pairwiseDisjoint_connectedRegions dims V hR hS hRS)
        have huv_ne : u ≠ v := fun heq ↦ hdisj hu (heq ▸ hvS)
        have hadj : (voxelGraph dims).Adj u v :=
          (voxelGraph_adj_iff_compatible dims u v).mpr ⟨huv_ne, hcomp⟩
        exact hdisj
          (isolated_of_mem_connectedRegions hR hu (subset_of_mem_connectedRegions hS hvS) hadj) hvS
      have hval := CubicalComplex.eulerChar_sup_add_inf
        (finite_cells_toCubicalComplex dims R)
        (finite_cells_toCubicalComplex dims (P.biUnion id))
      rw [hinf, CubicalComplex.eulerChar_bot, add_zero] at hval
      rw [hval, ih hP']
  have hfull := hsum (connectedRegions dims V) Finset.Subset.rfl
  rwa [biUnion_connectedRegions] at hfull

/-- Cubical Euler–Poincaré identity for any `d`-dimensional voxel complex over `ℚ`:
`voxelEulerChar dims V = ∑ k ∈ Finset.range (d + 1), (-1) ^ k * β_k(toCubicalComplex dims V; ℚ)`. -/
theorem eulerChar_eq_sum_bettiNumber {d : ℕ} (dims : Fin d → ℕ)
    (V : Finset (VoxelIndex dims)) :
    voxelEulerChar dims V =
      ∑ k ∈ Finset.range (d + 1),
        (-1 : ℤ) ^ k * ((toCubicalComplex dims V).bettiNumber ℚ k : ℤ) :=
  CubicalComplex.eulerChar_eq_sum_bettiNumber
    (finite_cells_toCubicalComplex dims V) ℚ
    (fun _ hc ↦ dim_le_of_mem_toCubicalComplex hc)

private lemma facetDimCell_eq_lower_axis0 {d : ℕ} {dims : Fin (d + 1) → ℕ}
    {V : Finset (VoxelIndex dims)} {c c₀ : (toCubicalComplex dims V).DimCell (d + 1)}
    {v v₀ : VoxelIndex dims} (hc : (c : Subcube (GridCoord dims)) = voxelSubcube dims v)
    (hle : (v₀ 0).val ≤ (v 0).val) {p : GridCoord dims} (hp : p ∈ c.isFiniteDim.freeFinset)
    (hp₀ : (⟨0, v₀ 0⟩ : GridCoord dims) ∈ c₀.isFiniteDim.freeFinset) {b : Bool}
    (hf : CubicalComplex.facetDimCell c hp b = CubicalComplex.facetDimCell c₀ hp₀ false) :
    c = c₀ ∧ p = ⟨0, v₀ 0⟩ ∧ b = false := by
  have hsub : (c : Subcube (GridCoord dims)).facet p b =
      (c₀ : Subcube (GridCoord dims)).facet ⟨0, v₀ 0⟩ false :=
    congrArg CubicalComplex.DimCell.subcube hf
  have hp_eq : p = ⟨0, v₀ 0⟩ := by
    by_contra hpne
    have h1 := congrArg (fun s : Subcube (GridCoord dims) ↦ s ⟨0, v₀ 0⟩) hsub
    rw [Subcube.facet_apply_of_ne (Ne.symm hpne), Subcube.facet_apply_self, hc,
      voxelSubcube_apply] at h1
    rcases lt_or_eq_of_le hle with hlt | heq
    · simp [hlt] at h1
    · simp [heq] at h1
  subst hp_eq
  obtain rfl : b = false := by
    simpa [Subcube.facet_apply_self] using congrArg (fun s : Subcube _ ↦ s ⟨0, v₀ 0⟩) hsub
  refine ⟨CubicalComplex.DimCell.ext ?_, rfl, rfl⟩
  have hpc : (⟨0, v₀ 0⟩ : GridCoord dims) ∈ (c : Subcube _).freeSet :=
    Subcube.mem_freeSet_iff.mpr ((Subcube.mem_freeFinset_iff c.isFiniteDim).mp hp)
  have hpc₀ : (⟨0, v₀ 0⟩ : GridCoord dims) ∈ (c₀ : Subcube _).freeSet :=
    Subcube.mem_freeSet_iff.mpr ((Subcube.mem_freeFinset_iff c₀.isFiniteDim).mp hp₀)
  have h2 := congrArg (fun s : Subcube (GridCoord dims) ↦ s.prismExtend ⟨0, v₀ 0⟩) hsub
  rwa [Subcube.prismExtend_facet_self_of_mem_freeSet hpc,
    Subcube.prismExtend_facet_self_of_mem_freeSet hpc₀] at h2

/-- Top-degree Betti number of any `(d + 1)`-dimensional voxel cubical complex vanishes:
`β_{d + 1}(toCubicalComplex dims V; ℚ) = 0`. -/
theorem bettiNumber_top_eq_zero {d : ℕ} (dims : Fin (d + 1) → ℕ)
    (V : Finset (VoxelIndex dims)) :
    (toCubicalComplex dims V).bettiNumber ℚ (d + 1) = 0 := by
  classical
  let K := toCubicalComplex dims V
  have hvEx (c : K.DimCell (d + 1)) : ∃ v ∈ V, (c : Subcube _) = voxelSubcube dims v := by
    obtain ⟨v, hv, hcv⟩ := mem_toCubicalComplex_iff.mp c.mem
    exact ⟨v, hv, (Subcube.isFiniteDim_of_finite _).eq_of_le_of_dim_eq hcv
      (c.dim_coe.trans (dim_voxelSubcube dims v).symm)⟩
  have hker (z : K.CubicalChain ℚ (d + 1)) (hz : K.cubicalBoundary ℚ d z = 0) : z = 0 := by
    by_contra hzne
    obtain ⟨c₀, hc₀_mem, hc₀_min⟩ := z.support.exists_min_image
      (fun c ↦ ((hvEx c).choose 0).val) (Finsupp.support_nonempty_iff.mpr hzne)
    set v₀ := (hvEx c₀).choose
    have hp₀ : (⟨0, v₀ 0⟩ : GridCoord dims) ∈ c₀.isFiniteDim.freeFinset := by
      rw [Subcube.mem_freeFinset_iff, (hvEx c₀).choose_spec.2, voxelSubcube_apply_self]
    let f₀ := CubicalComplex.facetDimCell c₀ hp₀ false
    have sum_apply {ι : Type} (s : Finset ι) (g : ι → K.CubicalChain ℚ d) :
        (∑ x ∈ s, g x) f₀ = ∑ x ∈ s, g x f₀ :=
      map_sum (⟨⟨fun w ↦ w f₀, by simp⟩, fun _ _ ↦ by simp⟩ : K.CubicalChain ℚ d →+ ℚ) g s
    have htrue_ne {c : K.DimCell (d + 1)} (hc : c ∈ z.support)
        (i : {x // x ∈ c.isFiniteDim.freeFinset}) :
        CubicalComplex.facetDimCell c i.2 true ≠ f₀ := fun h ↦
      Bool.noConfusion (facetDimCell_eq_lower_axis0 (hvEx c).choose_spec.2
        (hc₀_min c hc) i.2 hp₀ h).2.2
    have hcell_ne {c : K.DimCell (d + 1)} (hc : c ∈ z.support) (hne : c ≠ c₀) :
        K.cubicalBoundaryCell ℚ c f₀ = 0 := by
      rw [CubicalComplex.cubicalBoundaryCell_def, sum_apply]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hf : CubicalComplex.facetDimCell c i.2 false ≠ f₀ := fun h ↦
        hne (facetDimCell_eq_lower_axis0 (hvEx c).choose_spec.2 (hc₀_min c hc) i.2 hp₀ h).1
      simp [htrue_ne hc i, hf]
    have hcell_eq : K.cubicalBoundaryCell ℚ c₀ f₀ ≠ 0 := by
      rw [CubicalComplex.cubicalBoundaryCell_def, sum_apply,
        Finset.sum_eq_single ⟨⟨0, v₀ 0⟩, hp₀⟩]
      · simp only [Finsupp.smul_apply, Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_apply,
          ite_eq_right (htrue_ne hc₀_mem ⟨⟨0, v₀ 0⟩, hp₀⟩), f₀, ↓reduceIte, zero_sub,
          zsmul_eq_mul, mul_neg, mul_one]
        exact neg_ne_zero.mpr (Int.cast_ne_zero.mpr (pow_ne_zero _ (by decide)))
      · intro i _ hi
        have hf : CubicalComplex.facetDimCell c₀ i.2 false ≠ f₀ := fun h ↦ hi (Subtype.ext
          (facetDimCell_eq_lower_axis0 (hvEx c₀).choose_spec.2 le_rfl i.2 hp₀ h).2.1)
        simp [htrue_ne hc₀_mem i, hf]
      · exact fun h ↦ (h (Finset.mem_attach _ _)).elim
    have heval := congrArg (fun w : K.CubicalChain ℚ d ↦ w f₀) hz
    rw [CubicalComplex.cubicalBoundary_def, Finsupp.linearCombination_apply, Finsupp.sum,
      sum_apply, Finsupp.coe_zero, Pi.zero_apply,
      Finset.sum_eq_single c₀ (fun c hc hne ↦ by simp [hcell_ne hc hne])
        (fun h ↦ (h hc₀_mem).elim)] at heval
    simp only [Finsupp.smul_apply, smul_eq_mul, mul_eq_zero] at heval
    exact heval.elim (Finsupp.mem_support_iff.mp hc₀_mem) hcell_eq
  have : Subsingleton (LinearMap.ker (K.cubicalOutBoundary ℚ (d + 1))) :=
    ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ Subtype.ext ((hker x hx).trans (hker y hy).symm)⟩
  have : Subsingleton (K.CubicalHomology ℚ (d + 1)) := inferInstance
  rw [CubicalComplex.bettiNumber_def]; exact Module.finrank_zero_of_subsingleton

/-- Specialization of `eulerChar_eq_sum_bettiNumber` to dimension `2`: `χ = β₀ - β₁`. -/
theorem eulerChar_eq_bettiNumber_two (dims : Fin 2 → ℕ) (V : Finset (VoxelIndex dims)) :
    voxelEulerChar dims V =
      ((toCubicalComplex dims V).bettiNumber ℚ 0 : ℤ) -
        ((toCubicalComplex dims V).bettiNumber ℚ 1 : ℤ) := by
  rw [eulerChar_eq_sum_bettiNumber]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    bettiNumber_top_eq_zero dims V, Nat.cast_zero, mul_zero, add_zero]
  omega

/-- Specialization of `eulerChar_eq_sum_bettiNumber` to dimension `3`: `χ = β₀ - β₁ + β₂`. -/
theorem eulerChar_eq_bettiNumber_three (dims : Fin 3 → ℕ) (V : Finset (VoxelIndex dims)) :
    voxelEulerChar dims V =
      ((toCubicalComplex dims V).bettiNumber ℚ 0 : ℤ) -
        ((toCubicalComplex dims V).bettiNumber ℚ 1 : ℤ) +
        ((toCubicalComplex dims V).bettiNumber ℚ 2 : ℤ) := by
  rw [eulerChar_eq_sum_bettiNumber]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    bettiNumber_top_eq_zero dims V, Nat.cast_zero, mul_zero, add_zero]
  omega

end GraphAndEulerPoincare

section FullGridAndHollowShell

private def subcubeMapEquiv {ι κ : Type*} (e : ι ≃ κ) : Subcube ι ≃o Subcube κ where
  toFun c := ⟨fun j ↦ c (e.symm j)⟩
  invFun d := ⟨fun i ↦ d (e i)⟩
  left_inv c := Subcube.ext fun i ↦ by simp
  right_inv d := Subcube.ext fun j ↦ by simp
  map_rel_iff' := by
    intro c₁ c₂
    simp only [Equiv.coe_fn_mk, Subcube.le_iff, Subcube.coe_mk]
    exact ⟨fun h i b hc₂ ↦ by simpa using h (e i) b (by simpa using hc₂),
      fun h j b hc₂ ↦ h (e.symm j) b hc₂⟩

private lemma dim_subcubeMapEquiv {ι κ : Type*} (e : ι ≃ κ) (c : Subcube ι) :
    (subcubeMapEquiv e c).dim = c.dim := by
  have himg : e '' c.freeSet = (subcubeMapEquiv e c).freeSet := by
    ext j
    simp only [Set.mem_image, Subcube.mem_freeSet_iff, subcubeMapEquiv]
    exact ⟨fun ⟨i, hi, hij⟩ ↦ hij ▸ by simpa using hi,
      fun hj ↦ ⟨e.symm j, hj, e.apply_symm_apply j⟩⟩
  rw [Subcube.dim_def, ← himg, Set.ncard_image_of_injective _ e.injective, ← Subcube.dim_def]

private def cubicalMapEquiv {ι κ : Type*} (e : ι ≃ κ) (K : CubicalComplex ι) :
    CubicalComplex κ where
  cells := subcubeMapEquiv e '' K.cells
  down_closed' := by
    intro x d hx hdc
    obtain ⟨c, hc, hce⟩ := hx
    subst hce
    exact ⟨(subcubeMapEquiv e).symm d, K.mem_of_le hc ((subcubeMapEquiv e).symm_apply_le.mpr hdc),
      (subcubeMapEquiv e).apply_symm_apply d⟩
  isFiniteDim_mem' := by
    intro x hx
    obtain ⟨c, hc, hce⟩ := hx
    subst hce
    have himg : (subcubeMapEquiv e c).freeSet = e '' c.freeSet := by
      ext j
      simp only [Set.mem_image, Subcube.mem_freeSet_iff, subcubeMapEquiv]
      exact ⟨fun hj ↦ ⟨e.symm j, hj, e.apply_symm_apply j⟩,
        fun ⟨i, hi, hij⟩ ↦ hij ▸ by simpa using hi⟩
    rw [Subcube.isFiniteDim_iff, himg]
    exact (K.isFiniteDim_of_mem hc).image e

private lemma mem_cubicalMapEquiv_iff {ι κ : Type*} (e : ι ≃ κ) (K : CubicalComplex ι)
    {d : Subcube κ} : d ∈ cubicalMapEquiv e K ↔ (subcubeMapEquiv e).symm d ∈ K := by
  change d ∈ subcubeMapEquiv e '' K.cells ↔ _
  exact ⟨fun ⟨c, hc, hce⟩ ↦ hce ▸ by simpa using hc,
    fun hd ↦ ⟨(subcubeMapEquiv e).symm d, hd, (subcubeMapEquiv e).apply_symm_apply d⟩⟩

private lemma eulerChar_cubicalMapEquiv {ι κ : Type*} (e : ι ≃ κ) {K : CubicalComplex ι}
    (hK : K.cells.Finite) : (cubicalMapEquiv e K).eulerChar = K.eulerChar := by
  classical
  have hK' : (cubicalMapEquiv e K).cells.Finite := hK.image _
  rw [CubicalComplex.eulerChar_eq_sum_toFinset hK', CubicalComplex.eulerChar_eq_sum_toFinset hK]
  refine Finset.sum_bij (fun c _ ↦ (subcubeMapEquiv e).symm c)
    (fun c hc ↦ hK.mem_toFinset.mpr ((mem_cubicalMapEquiv_iff e K).mp (hK'.mem_toFinset.mp hc)))
    (fun _ _ _ _ h ↦ (subcubeMapEquiv e).symm.injective h)
    (fun d hd ↦ ⟨subcubeMapEquiv e d, hK'.mem_toFinset.mpr
      ((mem_cubicalMapEquiv_iff e K).mpr (by simpa using hK.mem_toFinset.mp hd)),
      (subcubeMapEquiv e).symm_apply_apply d⟩)
    (fun c _ ↦ by rw [← dim_subcubeMapEquiv e ((subcubeMapEquiv e).symm c),
      (subcubeMapEquiv e).apply_symm_apply])

private def gridCoordSplitEquiv {d : ℕ} (dims : Fin (d + 1) → ℕ) :
    GridCoord dims ≃ GridCoord (fun _ : Fin 1 ↦ dims 0) ⊕ GridCoord (dims ∘ Fin.succ) where
  toFun p := Fin.cases (fun m ↦ Sum.inl ⟨0, m⟩) (fun j m ↦ Sum.inr ⟨j, m⟩) p.axis p.pos
  invFun
    | Sum.inl q => ⟨0, q.pos⟩
    | Sum.inr q => ⟨q.axis.succ, q.pos⟩
  left_inv p := by rcases p with ⟨i, m⟩; refine Fin.cases (fun _ ↦ rfl) (fun _ _ ↦ rfl) i m
  right_inv q := by
    rcases q with ⟨i, m⟩ | ⟨j, m⟩
    · rw [Subsingleton.elim i 0]; rfl
    · rfl

private lemma fin_one_univ_prefix (n : ℕ) [NeZero n] :
    ∀ m : ℕ, m < n →
      voxelEulerChar (fun _ : Fin 1 ↦ n)
        (Finset.univ.filter fun v : VoxelIndex (fun _ : Fin 1 ↦ n) ↦ (v 0).val ≤ m) = 1
  | 0, hn => by
    let v₀ : VoxelIndex (fun _ : Fin 1 ↦ n) := fun _ ↦ ⟨0, hn⟩
    have hset : (Finset.univ.filter fun v : VoxelIndex (fun _ : Fin 1 ↦ n) ↦ (v 0).val ≤ 0) =
        {v₀} := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Nat.le_zero]
      exact ⟨fun hv ↦ funext fun i ↦ by rw [Subsingleton.elim i 0]; exact Fin.ext hv,
        fun h ↦ h ▸ rfl⟩
    rw [hset, voxelEulerChar_singleton]
  | m + 1, hn => by
    have ih := fin_one_univ_prefix n m (Nat.lt_of_succ_lt hn)
    let S := Finset.univ.filter fun v : VoxelIndex (fun _ : Fin 1 ↦ n) ↦ (v 0).val ≤ m
    let v₁ : VoxelIndex (fun _ : Fin 1 ↦ n) := fun _ ↦ ⟨m + 1, hn⟩
    have hv₁_val : (v₁ 0).val = m + 1 := rfl
    have hins : (Finset.univ.filter fun v : VoxelIndex (fun _ : Fin 1 ↦ n) ↦ (v 0).val ≤ m + 1) =
        insert v₁ S := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, S, v₁]
      refine ⟨fun hv ↦ (Nat.le_succ_iff.mp hv).elim Or.inr fun heq ↦ Or.inl
        (funext fun i ↦ by rw [Subsingleton.elim i 0]; exact Fin.ext heq),
        fun h ↦ h.elim (fun h' ↦ h' ▸ Nat.le_refl _) Nat.le_succ_of_le⟩
    rw [hins, voxelEulerChar_def, toCubicalComplex_insert]
    let x₀ : GridCoord (fun _ : Fin 1 ↦ n) → Bool := fun ⟨_, k⟩ ↦ decide (k.val ≤ m)
    let K₀ := CubicalComplex.cube (voxelSubcube (fun _ : Fin 1 ↦ n) v₁)
      (Subcube.isFiniteDim_of_finite _)
    have hinf : K₀ ⊓ toCubicalComplex (fun _ : Fin 1 ↦ n) S =
        CubicalComplex.cube (Subcube.vertex x₀) (Subcube.isFiniteDim_of_finite _) := by
      ext c
      simp only [CubicalComplex.mem_inf_iff, K₀, CubicalComplex.mem_cube_iff,
        mem_toCubicalComplex_iff, S, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hc₁, u, hu, hcu⟩
        have hcomp :=
          (compatible_voxelSubcube_iff _ _ _).mp (Subcube.compatible_of_le_of_le hcu hc₁) 0
        have hu_eq : (u 0).val = m := by rw [hv₁_val] at hcomp; omega
        intro ⟨i, k⟩ b hxb
        rw [Subsingleton.elim i 0]
        rw [Subcube.vertex_apply] at hxb
        have hk : b = decide (k.val ≤ m) := (Option.some.inj hxb).symm
        subst hk
        by_cases hkm : k.val ≤ m
        · rw [decide_eq_true hkm]
          exact hc₁ ⟨0, k⟩ true (by simp [v₁, Nat.lt_succ_of_le hkm])
        · rw [decide_eq_false hkm]
          exact hcu ⟨0, k⟩ false (by
            simp only [voxelSubcube_apply, hu_eq]
            simp [show ¬ k.val < m by omega, show k.val ≠ m by omega])
      · intro hcx
        let uₘ : VoxelIndex (fun _ : Fin 1 ↦ n) := fun _ ↦ ⟨m, Nat.lt_of_succ_lt hn⟩
        have huₘ_val : (uₘ 0).val = m := rfl
        refine ⟨le_trans hcx ?_, uₘ, by simp [uₘ], le_trans hcx ?_⟩
        · intro ⟨i, k⟩ b hv₁
          rw [Subsingleton.elim i 0] at hv₁ ⊢
          rw [voxelSubcube_apply] at hv₁
          split_ifs at hv₁ with hlt heq
          · cases hv₁; simp [x₀, show k.val ≤ m by omega]
          · cases hv₁; simp [x₀, show ¬ k.val ≤ m by omega]
        · intro ⟨i, k⟩ b hu₀
          rw [Subsingleton.elim i 0] at hu₀ ⊢
          rw [voxelSubcube_apply] at hu₀
          split_ifs at hu₀ with hlt heq
          · cases hu₀; simp [x₀, show k.val ≤ m by omega]
          · cases hu₀; simp [x₀, show ¬ k.val ≤ m by omega]
    have hval := CubicalComplex.eulerChar_sup_add_inf
      (CubicalComplex.finite_cells_cube (voxelSubcube (fun _ : Fin 1 ↦ n) v₁)
        (Subcube.isFiniteDim_of_finite _))
      (finite_cells_toCubicalComplex (fun _ : Fin 1 ↦ n) S)
    change (K₀ ⊔ toCubicalComplex (fun _ : Fin 1 ↦ n) S).eulerChar +
        (K₀ ⊓ toCubicalComplex (fun _ : Fin 1 ↦ n) S).eulerChar =
      K₀.eulerChar + (toCubicalComplex (fun _ : Fin 1 ↦ n) S).eulerChar at hval
    rw [hinf, CubicalComplex.eulerChar_cube, CubicalComplex.eulerChar_cube,
      ← voxelEulerChar_def] at hval
    have hS_eul : voxelEulerChar (fun _ : Fin 1 ↦ n) S = 1 := ih
    rw [hS_eul] at hval
    dsimp only [K₀] at hval
    omega

private lemma voxelEulerChar_fin_one_univ (n : ℕ) [NeZero n] :
    voxelEulerChar (fun _ : Fin 1 ↦ n) Finset.univ = 1 := by
  have hpos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have huniv : (Finset.univ : Finset (VoxelIndex (fun _ : Fin 1 ↦ n))) =
      Finset.univ.filter fun v ↦ (v 0).val ≤ n - 1 := by
    ext v; simp only [Finset.mem_univ, Finset.mem_filter, true_and, true_iff]; omega
  rw [huniv]
  exact fin_one_univ_prefix n (n - 1) (by omega)

private lemma toCubicalComplex_split_univ {d : ℕ} (dims : Fin (d + 1) → ℕ) :
    cubicalMapEquiv (gridCoordSplitEquiv dims) (toCubicalComplex dims Finset.univ) =
      (toCubicalComplex (fun _ : Fin 1 ↦ dims 0) Finset.univ).prod
        (toCubicalComplex (dims ∘ Fin.succ) Finset.univ) := by
  ext c
  rw [mem_cubicalMapEquiv_iff, mem_toCubicalComplex_iff, CubicalComplex.mem_prod_iff,
    mem_toCubicalComplex_iff, mem_toCubicalComplex_iff]
  simp only [Finset.mem_univ, true_and]
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨⟨fun _ ↦ v 0, ?_⟩, ⟨fun j ↦ v j.succ, ?_⟩⟩
    · intro ⟨i, m⟩ b hvm
      rw [Subsingleton.elim i 0] at hvm ⊢
      have hv' := hv ⟨0, m⟩ b (by simpa using hvm)
      simpa [subcubeMapEquiv, gridCoordSplitEquiv, Subcube.sumEquivProd_apply] using hv'
    · intro ⟨j, m⟩ b hvm
      have hv' := hv ⟨j.succ, m⟩ b (by simpa using hvm)
      simpa [subcubeMapEquiv, gridCoordSplitEquiv, Subcube.sumEquivProd_apply] using hv'
  · rintro ⟨⟨v₀, hv₀⟩, ⟨v', hv'⟩⟩
    refine ⟨Fin.cons (v₀ 0) v', ?_⟩
    intro ⟨i, m⟩ b hvm
    refine Fin.cases (fun m hvm ↦ ?_) (fun j m hvm ↦ ?_) i m hvm
    · have h1 := hv₀ ⟨0, m⟩ b (by simpa using hvm)
      simpa [subcubeMapEquiv, gridCoordSplitEquiv, Subcube.sumEquivProd_apply] using h1
    · have h2 := hv' ⟨j, m⟩ b (by simpa using hvm)
      simpa [subcubeMapEquiv, gridCoordSplitEquiv, Subcube.sumEquivProd_apply] using h2

/-- Every nonempty full rectangular voxel grid `Finset.univ` has Euler characteristic `1`. -/
theorem voxelEulerChar_univ :
    ∀ {d : ℕ} (dims : Fin d → ℕ) [∀ i, NeZero (dims i)],
      voxelEulerChar dims Finset.univ = 1
  | 0, dims, _ => by
    have huniv : (Finset.univ : Finset (VoxelIndex dims)) =
        {(fun i ↦ Fin.elim0 i : VoxelIndex dims)} := by
      ext v
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      ext i
      exact Fin.elim0 i
    rw [huniv, voxelEulerChar_singleton]
  | d + 1, dims, _ => by
    have hnz : ∀ i : Fin d, NeZero ((dims ∘ Fin.succ) i) := fun i ↦
      (inferInstance : NeZero (dims i.succ))
    have ih := @voxelEulerChar_univ d (dims ∘ Fin.succ) hnz
    rw [voxelEulerChar_def, ← eulerChar_cubicalMapEquiv (gridCoordSplitEquiv dims)
        (finite_cells_toCubicalComplex dims Finset.univ),
      toCubicalComplex_split_univ, CubicalComplex.eulerChar_prod
        (finite_cells_toCubicalComplex _ _) (finite_cells_toCubicalComplex _ _),
      ← voxelEulerChar_def, ← voxelEulerChar_def, voxelEulerChar_fin_one_univ (dims 0), ih,
      mul_one]

/-- Center voxel `(1, 1, 1)` of the `3 × 3 × 3` grid. -/
def center3D : VoxelIndex (fun _ : Fin 3 ↦ 3) :=
  fun _ ↦ (1 : Fin 3)

/-- The `26` boundary voxels of the `3 × 3 × 3` voxel cube obtained by removing `center3D`. -/
@[expose] def hollowShell3D : Finset (VoxelIndex (fun _ : Fin 3 ↦ 3)) :=
  Finset.univ.filter fun v ↦ v ≠ center3D

lemma hollowShell3D_def :
    hollowShell3D = Finset.univ.filter fun v ↦ v ≠ center3D := rfl

lemma mem_hollowShell3D_iff {v : VoxelIndex (fun _ : Fin 3 ↦ 3)} :
    v ∈ hollowShell3D ↔ v ≠ center3D := by
  simp [hollowShell3D_def]

/-- `hollowShell3D` contains all `26` non-center voxels of the `3 × 3 × 3` grid. -/
theorem hollowShell3D_card : hollowShell3D.card = 26 := by
  have heq : hollowShell3D = Finset.univ.erase center3D := by ext v; simp [hollowShell3D_def]
  rw [heq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_pi]; simp

private def zero3D : VoxelIndex (fun _ : Fin 3 ↦ 3) := fun _ ↦ (0 : Fin 3)

private lemma zero3D_mem_hollowShell3D : zero3D ∈ hollowShell3D := by
  rw [mem_hollowShell3D_iff]; intro h
  have h0 := congrArg (fun v ↦ (v 0).val) h; simp [zero3D, center3D] at h0

private lemma reach_zero3D_of_le_one (u : VoxelIndex (fun _ : Fin 3 ↦ 3))
    (hu_mem : u ∈ hollowShell3D) (hu : ∀ i : Fin 3, (u i).val ≤ 1) :
    ((voxelGraph _).induce (hollowShell3D : Set _)).Reachable
      ⟨u, hu_mem⟩ ⟨zero3D, zero3D_mem_hollowShell3D⟩ := by
  by_cases heq : u = zero3D
  · subst heq; exact SimpleGraph.Reachable.refl _
  · refine SimpleGraph.Adj.reachable ⟨heq, fun i ↦ ?_⟩
    have hi := hu i
    change Int.natAbs ((u i : ℤ) - (zero3D i : ℤ)) ≤ 1
    simp only [zero3D, Fin.val_zero, Nat.cast_zero, sub_zero]; omega

private lemma reach_zero3D_of_exists_le_one (u : VoxelIndex (fun _ : Fin 3 ↦ 3))
    (hu_mem : u ∈ hollowShell3D) (h2 : ∃ i : Fin 3, (u i).val = 2)
    (h1 : ∃ j : Fin 3, (u j).val ≤ 1) :
    ((voxelGraph _).induce (hollowShell3D : Set _)).Reachable
      ⟨u, hu_mem⟩ ⟨zero3D, zero3D_mem_hollowShell3D⟩ := by
  obtain ⟨i, hi⟩ := h2; obtain ⟨j, hj⟩ := h1
  let mid : VoxelIndex (fun _ : Fin 3 ↦ 3) :=
    fun k ↦ if (u k).val = 2 then (1 : Fin 3) else (0 : Fin 3)
  have hmid_mem : mid ∈ hollowShell3D := mem_hollowShell3D_iff.mpr fun h ↦ by
    have hmj := congrArg (fun v ↦ (v j).val) h
    dsimp [mid] at hmj; rw [ite_eq_right (by omega)] at hmj; simp [center3D] at hmj
  have hadj : ((voxelGraph _).induce (hollowShell3D : Set _)).Adj ⟨u, hu_mem⟩ ⟨mid, hmid_mem⟩ := by
    refine ⟨fun h ↦ ?_, fun k ↦ ?_⟩
    · have hmi := congrArg (fun v ↦ (v i).val) h
      dsimp [mid] at hmi; rw [ite_eq_left hi] at hmi; simp [hi] at hmi
    · by_cases hk : (u k).val = 2
      · dsimp [mid]; rw [ite_eq_left hk]; simp [hk]
      · have hk_lt : (u k).val < 3 := (u k).isLt
        dsimp [mid]; rw [ite_eq_right hk]; simp only [Fin.val_zero, Nat.cast_zero, sub_zero]; omega
  have hmid_le : ∀ k : Fin 3, (mid k).val ≤ 1 := fun k ↦ by dsimp [mid]; split_ifs <;> decide
  exact (SimpleGraph.Adj.reachable hadj).trans (reach_zero3D_of_le_one mid hmid_mem hmid_le)

private lemma preconnected_hollowShell3D :
    ((voxelGraph (fun _ : Fin 3 ↦ 3)).induce
      (hollowShell3D : Set (VoxelIndex (fun _ : Fin 3 ↦ 3)))).Preconnected := by
  suffices h : ∀ u (hu : u ∈ hollowShell3D),
      ((voxelGraph _).induce (hollowShell3D : Set _)).Reachable
        ⟨u, hu⟩ ⟨zero3D, zero3D_mem_hollowShell3D⟩ from
    fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ (h u hu).trans (h v hv).symm
  intro u hu
  by_cases hle : ∀ i : Fin 3, (u i).val ≤ 1
  · exact reach_zero3D_of_le_one u hu hle
  · push Not at hle; obtain ⟨i, hi⟩ := hle
    have hi2 : (u i).val = 2 := by have : (u i).val < 3 := (u i).isLt; omega
    by_cases h1 : ∃ j : Fin 3, (u j).val ≤ 1
    · exact reach_zero3D_of_exists_le_one u hu ⟨i, hi2⟩ h1
    · push Not at h1
      let mid2 : VoxelIndex (fun _ : Fin 3 ↦ 3) :=
        fun k ↦ if k = 2 then (2 : Fin 3) else (1 : Fin 3)
      have hmid2_mem : mid2 ∈ hollowShell3D := mem_hollowShell3D_iff.mpr fun h ↦ by
        have hm2 := congrArg (fun v ↦ (v 2).val) h; simp [mid2, center3D] at hm2
      have hadj : ((voxelGraph _).induce (hollowShell3D : Set _)).Adj
          ⟨u, hu⟩ ⟨mid2, hmid2_mem⟩ := by
        refine ⟨fun h ↦ ?_, fun k ↦ ?_⟩
        · have h0 := congrArg (fun v ↦ (v 0).val) h
          have hu0 : (u 0).val = 2 := by have := h1 0; have : (u 0).val < 3 := (u 0).isLt; omega
          simp [mid2, hu0] at h0
        · have huk : (u k).val = 2 := by have := h1 k; have : (u k).val < 3 := (u k).isLt; omega
          dsimp [mid2]; split_ifs <;> simp [huk]
      exact (SimpleGraph.Adj.reachable hadj).trans
        (reach_zero3D_of_exists_le_one mid2 hmid2_mem ⟨2, by simp [mid2]⟩ ⟨0, by simp [mid2]⟩)

/-- `hollowShell3D` forms a single vertex-connected component. -/
theorem connectedRegions_hollowShell3D :
    connectedRegions (fun _ : Fin 3 ↦ 3) hollowShell3D = {hollowShell3D} := by
  refine connectedRegions_eq_of_partition ?_ ?_ ?_ (by simp)
  · intro R hR; rw [Finset.mem_singleton.mp hR]; exact ⟨zero3D, zero3D_mem_hollowShell3D⟩
  · intro R hR; rw [Finset.mem_singleton.mp hR]; exact preconnected_hollowShell3D
  · intro R hR _ _ v hv _; rw [Finset.mem_singleton.mp hR]; exact hv

/-- `hollowShell3D` has exactly `1` vertex-connected component. -/
theorem card_connectedRegions_hollowShell3D :
    (connectedRegions (fun _ : Fin 3 ↦ 3) hollowShell3D).card = 1 := by
  rw [connectedRegions_hollowShell3D, Finset.card_singleton]

private lemma hollowShell3D_cells_eq :
    (toCubicalComplex (fun _ : Fin 3 ↦ 3) Finset.univ).cells =
      insert (voxelSubcube (fun _ : Fin 3 ↦ 3) center3D)
        (toCubicalComplex (fun _ : Fin 3 ↦ 3) hollowShell3D).cells := by
  ext c
  change c ∈ toCubicalComplex _ Finset.univ ↔
    c = voxelSubcube _ center3D ∨ c ∈ toCubicalComplex _ hollowShell3D
  rw [mem_toCubicalComplex_iff, mem_toCubicalComplex_iff]
  constructor
  · rintro ⟨v, _, hcv⟩
    by_cases hvc : v = center3D
    · subst hvc
      by_cases hce : c = voxelSubcube _ center3D
      · exact Or.inl hce
      · right
        have hss : c.freeSet ≠ (voxelSubcube _ center3D).freeSet :=
          fun heq ↦ hce (Subcube.eq_of_le_of_freeSet_eq hcv heq)
        have hne : ((voxelSubcube _ center3D).freeSet \ c.freeSet).Nonempty := by
          by_contra hempty
          rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
          exact hss (Set.Subset.antisymm (Subcube.freeSet_mono hcv) hempty)
        obtain ⟨p, hp_in, hp_not⟩ := hne
        rw [freeSet_voxelSubcube, Set.mem_range] at hp_in
        obtain ⟨i, rfl⟩ := hp_in
        rw [Subcube.mem_freeSet_iff] at hp_not
        cases hcb : c ⟨i, center3D i⟩ with
        | none => exact (hp_not hcb).elim
        | some b =>
          let next : Fin 3 := if b then (2 : Fin 3) else (0 : Fin 3)
          let u : VoxelIndex (fun _ : Fin 3 ↦ 3) := Function.update center3D i next
          refine ⟨u, mem_hollowShell3D_iff.mpr fun heq ↦ ?_, ?_⟩
          · have hui := congrArg (fun w ↦ (w i).val) heq
            simp only [u, Function.update_self, center3D, next] at hui
            cases b <;> simp at hui
          · intro ⟨j, m⟩ b' hub'
            by_cases hji : j = i
            · subst hji
              have hm_cases : m.val = 0 ∨ m.val = 1 ∨ m.val = 2 := by have := m.isLt; omega
              dsimp only [u] at hub'
              change (if m.val < (Function.update center3D j next j).val then some true
                else if m.val = (Function.update center3D j next j).val then none
                else some false) = some b' at hub'
              rw [Function.update_self] at hub'
              cases b
              · rcases hm_cases with hm0 | hm1 | hm2
                · simp [next, hm0] at hub'
                · have hb' : false = b' := by simpa [next, hm1] using hub'
                  subst hb'
                  exact (Fin.ext (by simp [center3D, hm1]) : m = center3D j) ▸ hcb
                · have hb' : false = b' := by simpa [next, hm2] using hub'
                  subst hb'
                  exact hcv ⟨j, m⟩ false (by simp [center3D, hm2])
              · rcases hm_cases with hm0 | hm1 | hm2
                · have hb' : true = b' := by simpa [next, hm0] using hub'
                  subst hb'
                  exact hcv ⟨j, m⟩ true (by simp [center3D, hm0])
                · have hb' : true = b' := by simpa [next, hm1] using hub'
                  subst hb'
                  exact (Fin.ext (by simp [center3D, hm1]) : m = center3D j) ▸ hcb
                · simp [next, hm2] at hub'
            · dsimp only [u] at hub'
              change (if m.val < (Function.update center3D i next j).val then some true
                else if m.val = (Function.update center3D i next j).val then none
                else some false) = some b' at hub'
              rw [Function.update_of_ne hji] at hub'
              exact hcv ⟨j, m⟩ b' hub'
    · exact Or.inr ⟨v, mem_hollowShell3D_iff.mpr hvc, hcv⟩
  · rintro (rfl | ⟨v, _, hcv⟩)
    · exact ⟨center3D, Finset.mem_univ _, le_rfl⟩
    · exact ⟨v, Finset.mem_univ _, hcv⟩

private lemma center3D_subcube_notMem_hollowShell3D :
    voxelSubcube (fun _ : Fin 3 ↦ 3) center3D ∉
      toCubicalComplex (fun _ : Fin 3 ↦ 3) hollowShell3D := by
  rw [mem_toCubicalComplex_iff]
  rintro ⟨v, hv, hle⟩
  have heq : voxelSubcube _ center3D = voxelSubcube _ v :=
    (Subcube.isFiniteDim_of_finite _).eq_of_le_of_dim_eq hle (by simp)
  exact (mem_hollowShell3D_iff.mp hv) (voxelSubcube_injective _ heq).symm

/-- Exact combinatorial Euler characteristic of the `3 × 3 × 3` hollow voxel shell is `2`. -/
theorem voxelEulerChar_hollowShell3D :
    voxelEulerChar (fun _ : Fin 3 ↦ 3) hollowShell3D = 2 := by
  classical
  have huniv_fin := finite_cells_toCubicalComplex (fun _ : Fin 3 ↦ 3) Finset.univ
  have hshell_fin := finite_cells_toCubicalComplex (fun _ : Fin 3 ↦ 3) hollowShell3D
  have htoFin : huniv_fin.toFinset =
      insert (voxelSubcube (fun _ : Fin 3 ↦ 3) center3D) hshell_fin.toFinset := by
    ext c
    simp only [Set.Finite.mem_toFinset, Finset.mem_insert]
    exact Set.ext_iff.mp hollowShell3D_cells_eq c
  have hnot : voxelSubcube (fun _ : Fin 3 ↦ 3) center3D ∉ hshell_fin.toFinset := by
    simpa [Set.Finite.mem_toFinset] using center3D_subcube_notMem_hollowShell3D
  have h1 : voxelEulerChar (fun _ : Fin 3 ↦ 3) Finset.univ = 1 :=
    voxelEulerChar_univ (fun _ : Fin 3 ↦ 3)
  rw [voxelEulerChar_def, CubicalComplex.eulerChar_eq_sum_toFinset huniv_fin, htoFin,
    Finset.sum_insert hnot, ← CubicalComplex.eulerChar_eq_sum_toFinset hshell_fin,
    ← voxelEulerChar_def, dim_voxelSubcube, show (-1 : ℤ) ^ 3 = -1 by decide] at h1
  omega

/-- Refutation of the planar Euler formula `χ(R) = 1 - # V_R` in dimension `3`: although
`hollowShell3D` has a single connected region, its Euler characteristic `2` is never of the form
`1 - k` for any natural void count `k : ℕ`. -/
theorem hollowShell3D_eulerChar_ne_one_sub (k : ℕ) :
    (toCubicalComplex (fun _ : Fin 3 ↦ 3) hollowShell3D).eulerChar ≠ (1 : ℤ) - (k : ℤ) := by
  rw [← voxelEulerChar_def, voxelEulerChar_hollowShell3D]
  omega

/-- The repaired 3D Betti relation on `hollowShell3D`: `β₀ - β₁ + β₂ = 2`. -/
theorem hollowShell3D_betti_sum :
    ((toCubicalComplex (fun _ : Fin 3 ↦ 3) hollowShell3D).bettiNumber ℚ 0 : ℤ) -
      ((toCubicalComplex (fun _ : Fin 3 ↦ 3) hollowShell3D).bettiNumber ℚ 1 : ℤ) +
      ((toCubicalComplex (fun _ : Fin 3 ↦ 3) hollowShell3D).bettiNumber ℚ 2 : ℤ) = 2 := by
  rw [← eulerChar_eq_bettiNumber_three, voxelEulerChar_hollowShell3D]

end FullGridAndHollowShell

section MovingWindowOperators

/-- Moving `r`-neighborhood window around voxel `v₀`: `r = 0` gives `{v₀}`, and `r + 1`
takes all voxels sharing at least a vertex with the `r`-neighborhood. -/
@[expose] def movingWindow {d : ℕ} (dims : Fin d → ℕ) :
    ℕ → VoxelIndex dims → Finset (VoxelIndex dims)
  | 0, v₀ => {v₀}
  | r + 1, v₀ =>
    (movingWindow dims r v₀).biUnion fun w ↦
      Finset.univ.filter fun u ↦ ∀ i : Fin d, Int.natAbs ((u i : ℤ) - (w i : ℤ)) ≤ 1

lemma movingWindow_def {d : ℕ} (dims : Fin d → ℕ) (r : ℕ) (v₀ : VoxelIndex dims) :
    movingWindow dims r v₀ = match r with
      | 0 => {v₀}
      | s + 1 =>
        (movingWindow dims s v₀).biUnion fun w ↦
          Finset.univ.filter fun u ↦ ∀ i : Fin d, Int.natAbs ((u i : ℤ) - (w i : ℤ)) ≤ 1 := by
  cases r <;> rfl

@[simp]
lemma movingWindow_zero {d : ℕ} (dims : Fin d → ℕ) (v₀ : VoxelIndex dims) :
    movingWindow dims 0 v₀ = {v₀} := rfl

lemma movingWindow_succ {d : ℕ} (dims : Fin d → ℕ) (r : ℕ) (v₀ : VoxelIndex dims) :
    movingWindow dims (r + 1) v₀ =
      (movingWindow dims r v₀).biUnion fun w ↦
        Finset.univ.filter fun u ↦ ∀ i : Fin d, Int.natAbs ((u i : ℤ) - (w i : ℤ)) ≤ 1 := rfl

/-- Closed-form $\ell_\infty$ ball characterization of the moving `r`-neighborhood window. -/
@[simp, grind =]
theorem mem_movingWindow_iff {d : ℕ} {dims : Fin d → ℕ} {r : ℕ} {v₀ u : VoxelIndex dims} :
    u ∈ movingWindow dims r v₀ ↔ ∀ i : Fin d, Int.natAbs ((u i : ℤ) - (v₀ i : ℤ)) ≤ r := by
  induction r generalizing u with
  | zero =>
    simp only [movingWindow_zero, Finset.mem_singleton, Nat.le_zero, Int.natAbs_eq_zero,
      sub_eq_zero, Int.ofNat_inj, funext_iff, Fin.val_eq_val]
  | succ r ih =>
    rw [movingWindow_succ, Finset.mem_biUnion]
    constructor
    · rintro ⟨w, hw, hwu⟩ i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hwu
      have hwv := ih.mp hw i
      have hwu_i := hwu i
      have htri : Int.natAbs ((u i : ℤ) - (v₀ i : ℤ)) ≤
          Int.natAbs ((u i : ℤ) - (w i : ℤ)) + Int.natAbs ((w i : ℤ) - (v₀ i : ℤ)) := by
        simpa [sub_add_sub_cancel] using Int.natAbs_add_le ((u i : ℤ) - (w i : ℤ))
          ((w i : ℤ) - (v₀ i : ℤ))
      omega
    · intro h
      let w : VoxelIndex dims := fun i ↦
        if h1 : (u i).val < (v₀ i).val then ⟨(u i).val + 1, by have := (v₀ i).isLt; omega⟩
        else if h2 : (v₀ i).val < (u i).val then ⟨(u i).val - 1, by have := (u i).isLt; omega⟩
        else u i
      have hw_val : ∀ i : Fin d, (w i).val =
          if (u i).val < (v₀ i).val then (u i).val + 1
          else if (v₀ i).val < (u i).val then (u i).val - 1
          else (u i).val := fun i ↦ by dsimp [w]; split_ifs <;> rfl
      refine ⟨w, ih.mpr fun i ↦ ?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i ↦ ?_⟩⟩
      · have hi := h i; rw [hw_val]; split_ifs <;> omega
      · rw [hw_val]; split_ifs <;> omega

/-- Every voxel belongs to its own `r`-neighborhood window. -/
theorem self_mem_movingWindow {d : ℕ} (dims : Fin d → ℕ) (r : ℕ) (v₀ : VoxelIndex dims) :
    v₀ ∈ movingWindow dims r v₀ := by
  rw [mem_movingWindow_iff]
  intro i; simp

/-- Moving windows are monotone in the neighborhood radius `r`. -/
theorem movingWindow_mono {d : ℕ} (dims : Fin d → ℕ) {r s : ℕ} (hrs : r ≤ s)
    (v₀ : VoxelIndex dims) : movingWindow dims r v₀ ⊆ movingWindow dims s v₀ := by
  intro u hu
  rw [mem_movingWindow_iff] at hu ⊢
  intro i; exact (hu i).trans hrs

/-- Inner window `W_{r - 1}` used to distinguish interior differences from outer-ring boundary
spillovers (`∅` for `r = 0` and `movingWindow dims (r - 1) v₀` for `r ≥ 1`). -/
@[expose] def innerWindow {d : ℕ} (dims : Fin d → ℕ) (r : ℕ) (v₀ : VoxelIndex dims) :
    Finset (VoxelIndex dims) :=
  if r = 0 then ∅ else movingWindow dims (r - 1) v₀

lemma innerWindow_def {d : ℕ} (dims : Fin d → ℕ) (r : ℕ) (v₀ : VoxelIndex dims) :
    innerWindow dims r v₀ = if r = 0 then ∅ else movingWindow dims (r - 1) v₀ := rfl

@[simp]
lemma innerWindow_zero {d : ℕ} (dims : Fin d → ℕ) (v₀ : VoxelIndex dims) :
    innerWindow dims 0 v₀ = ∅ := rfl

@[simp]
lemma innerWindow_succ {d : ℕ} (dims : Fin d → ℕ) (r : ℕ) (v₀ : VoxelIndex dims) :
    innerWindow dims (r + 1) v₀ = movingWindow dims r v₀ := rfl

/-- The inner window `innerWindow dims r v₀` is contained in `movingWindow dims r v₀`. -/
theorem innerWindow_subset_movingWindow {d : ℕ} (dims : Fin d → ℕ) (r : ℕ)
    (v₀ : VoxelIndex dims) : innerWindow dims r v₀ ⊆ movingWindow dims r v₀ := by
  cases r with
  | zero => simp
  | succ r => rw [innerWindow_succ]; exact movingWindow_mono dims (Nat.le_succ r) v₀

/-- Euler-characteristic bucket `R_V^c`, collecting all connected regions of `V` whose
Euler characteristic equals `c : ℤ`. -/
@[expose] noncomputable def eulerBuckets {d : ℕ} (dims : Fin d → ℕ) (V : Finset (VoxelIndex dims))
    (c : ℤ) : Finset (Finset (VoxelIndex dims)) := by
  classical exact (connectedRegions dims V).filter fun R ↦ voxelEulerChar dims R = c

lemma eulerBuckets_def {d : ℕ} (dims : Fin d → ℕ) (V : Finset (VoxelIndex dims)) (c : ℤ) :
    eulerBuckets dims V c = by
      classical exact (connectedRegions dims V).filter fun R ↦ voxelEulerChar dims R = c := rfl

@[simp, grind =]
theorem mem_eulerBuckets_iff {d : ℕ} {dims : Fin d → ℕ} {V : Finset (VoxelIndex dims)}
    {c : ℤ} {R : Finset (VoxelIndex dims)} :
    R ∈ eulerBuckets dims V c ↔ R ∈ connectedRegions dims V ∧ voxelEulerChar dims R = c := by
  classical rw [eulerBuckets_def, Finset.mem_filter]

/-- Finite set `𝓧_V` of Euler characteristics realized by connected regions of `V`. -/
noncomputable def eulerValues {d : ℕ} (dims : Fin d → ℕ) (V : Finset (VoxelIndex dims)) :
    Finset ℤ := by
  classical exact (connectedRegions dims V).image (voxelEulerChar dims)

/-- Any Euler value outside `eulerValues dims V` has an empty bucket `eulerBuckets dims V c`. -/
theorem card_eulerBuckets_eq_zero_of_notMem {d : ℕ} {dims : Fin d → ℕ}
    {V : Finset (VoxelIndex dims)} {c : ℤ} (hc : c ∉ eulerValues dims V) :
    (eulerBuckets dims V c).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro R hR
  obtain ⟨hRV, rfl⟩ := mem_eulerBuckets_iff.mp hR; exact hc (Finset.mem_image_of_mem _ hRV)

/-- Decomposition of `voxelEulerChar dims V` as a weighted sum over `eulerBuckets dims V c`. -/
theorem voxelEulerChar_eq_sum_eulerBuckets {d : ℕ} (dims : Fin d → ℕ)
    (V : Finset (VoxelIndex dims)) :
    voxelEulerChar dims V =
      ∑ c ∈ eulerValues dims V, c * ((eulerBuckets dims V c).card : ℤ) := by
  classical
  rw [voxelEulerChar_eq_sum_connectedRegions]
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := connectedRegions dims V) (t := eulerValues dims V)
    (f := voxelEulerChar dims) (g := voxelEulerChar dims)
    (fun R hR ↦ Finset.mem_image_of_mem _ hR)
  rw [← hfib]; refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hpart : (connectedRegions dims V).filter (fun R ↦ voxelEulerChar dims R = c) =
      eulerBuckets dims V c := rfl
  rw [Finset.sum_congr rfl fun R hR ↦ (Finset.mem_filter.mp hR).2,
    Finset.sum_const, hpart, nsmul_eq_mul, mul_comm]

/-- Topological window comparison operator `C(V, S)`: returns `true` if and only if
both foreground regions `(V, S)` and background regions `(Vᶜ, Sᶜ)` have identical Euler-bucket
cardinalities across all `c : ℤ`. -/
@[expose] noncomputable def windowCompare {d : ℕ} (dims : Fin d → ℕ)
    (V S : Finset (VoxelIndex dims)) : Bool := by
  classical
  exact decide ((∀ c : ℤ, (eulerBuckets dims V c).card = (eulerBuckets dims S c).card) ∧
    (∀ c : ℤ, (eulerBuckets dims Vᶜ c).card = (eulerBuckets dims Sᶜ c).card))

lemma windowCompare_def {d : ℕ} (dims : Fin d → ℕ) (V S : Finset (VoxelIndex dims)) :
    windowCompare dims V S = by
      classical
      exact decide ((∀ c : ℤ, (eulerBuckets dims V c).card = (eulerBuckets dims S c).card) ∧
        (∀ c : ℤ, (eulerBuckets dims Vᶜ c).card = (eulerBuckets dims Sᶜ c).card)) := rfl

@[simp, grind =]
theorem windowCompare_eq_true_iff {d : ℕ} (dims : Fin d → ℕ)
    (V S : Finset (VoxelIndex dims)) :
    windowCompare dims V S = true ↔
      (∀ c : ℤ, (eulerBuckets dims V c).card = (eulerBuckets dims S c).card) ∧
      (∀ c : ℤ, (eulerBuckets dims Vᶜ c).card = (eulerBuckets dims Sᶜ c).card) := by
  classical rw [windowCompare_def, decide_eq_true_eq]

/-- Equivalent finite-conjunction characterization of `windowCompare` over
`𝓧_V ∪ 𝓧_S` and `𝓧_{Vᶜ} ∪ 𝓧_{Sᶜ}`. -/
theorem windowCompare_eq_true_iff_mem_union {d : ℕ} (dims : Fin d → ℕ)
    (V S : Finset (VoxelIndex dims)) :
    windowCompare dims V S = true ↔
      (∀ c ∈ eulerValues dims V ∪ eulerValues dims S,
        (eulerBuckets dims V c).card = (eulerBuckets dims S c).card) ∧
      (∀ c ∈ eulerValues dims Vᶜ ∪ eulerValues dims Sᶜ,
        (eulerBuckets dims Vᶜ c).card = (eulerBuckets dims Sᶜ c).card) := by
  rw [windowCompare_eq_true_iff]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun c _ ↦ h1 c, fun c _ ↦ h2 c⟩, fun ⟨h1, h2⟩ ↦ ⟨fun c ↦ ?_, fun c ↦ ?_⟩⟩
  · by_cases hc : c ∈ eulerValues dims V ∪ eulerValues dims S
    · exact h1 c hc
    · rw [Finset.mem_union, not_or] at hc
      rw [card_eulerBuckets_eq_zero_of_notMem hc.1, card_eulerBuckets_eq_zero_of_notMem hc.2]
  · by_cases hc : c ∈ eulerValues dims Vᶜ ∪ eulerValues dims Sᶜ
    · exact h2 c hc
    · rw [Finset.mem_union, not_or] at hc
      rw [card_eulerBuckets_eq_zero_of_notMem hc.1, card_eulerBuckets_eq_zero_of_notMem hc.2]

@[simp]
theorem windowCompare_self {d : ℕ} (dims : Fin d → ℕ) (V : Finset (VoxelIndex dims)) :
    windowCompare dims V V = true :=
  windowCompare_eq_true_iff dims V V |>.mpr ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Symmetry of the window comparison operator: `windowCompare dims V S = windowCompare dims S V`.
-/
theorem windowCompare_comm {d : ℕ} (dims : Fin d → ℕ) (V S : Finset (VoxelIndex dims)) :
    windowCompare dims V S = windowCompare dims S V := by
  rw [Bool.eq_iff_iff, windowCompare_eq_true_iff, windowCompare_eq_true_iff]; simp only [eq_comm]

/-- Complement invariance of the window comparison operator: `C(Vᶜ, Sᶜ) = C(V, S)`. -/
@[simp]
theorem windowCompare_compl {d : ℕ} (dims : Fin d → ℕ) (V S : Finset (VoxelIndex dims)) :
    windowCompare dims Vᶜ Sᶜ = windowCompare dims V S := by
  rw [Bool.eq_iff_iff, windowCompare_eq_true_iff, windowCompare_eq_true_iff,
    compl_compl, compl_compl, and_comm]

/-- Agreement under `windowCompare` implies equality of foreground and background Euler
characteristics. -/
theorem voxelEulerChar_eq_of_windowCompare {d : ℕ} {dims : Fin d → ℕ}
    {V S : Finset (VoxelIndex dims)} (h : windowCompare dims V S = true) :
    voxelEulerChar dims V = voxelEulerChar dims S ∧
      voxelEulerChar dims Vᶜ = voxelEulerChar dims Sᶜ := by
  rw [windowCompare_eq_true_iff] at h
  have hsum (A B : Finset (VoxelIndex dims))
      (hab : ∀ c : ℤ, (eulerBuckets dims A c).card = (eulerBuckets dims B c).card) :
      voxelEulerChar dims A = voxelEulerChar dims B := by
    rw [voxelEulerChar_eq_sum_eulerBuckets dims A, voxelEulerChar_eq_sum_eulerBuckets dims B]
    have hA : ∑ c ∈ eulerValues dims A, c * ((eulerBuckets dims A c).card : ℤ) =
        ∑ c ∈ eulerValues dims A ∪ eulerValues dims B, c * ((eulerBuckets dims A c).card : ℤ) :=
      Finset.sum_subset Finset.subset_union_left fun c _ hcA ↦ by
        rw [card_eulerBuckets_eq_zero_of_notMem hcA, Nat.cast_zero, mul_zero]
    have hB : ∑ c ∈ eulerValues dims B, c * ((eulerBuckets dims B c).card : ℤ) =
        ∑ c ∈ eulerValues dims A ∪ eulerValues dims B, c * ((eulerBuckets dims B c).card : ℤ) :=
      Finset.sum_subset Finset.subset_union_right fun c _ hcB ↦ by
        rw [card_eulerBuckets_eq_zero_of_notMem hcB, Nat.cast_zero, mul_zero]
    rw [hA, hB]; exact Finset.sum_congr rfl fun c _ ↦ by rw [hab c]
  exact ⟨hsum V S h.1, hsum Vᶜ Sᶜ h.2⟩

/-- Complement invariance of the symmetric difference on voxel sets:
`symmDiff Vᶜ Sᶜ = symmDiff V S`. -/
theorem symmDiff_compl {d : ℕ} {dims : Fin d → ℕ} (V S : Finset (VoxelIndex dims)) :
    symmDiff Vᶜ Sᶜ = symmDiff V S := by
  ext x; simp only [Finset.mem_symmDiff, Finset.mem_compl]; tauto

/-- Boundary mask `M(V, S)`: union of connected components `R` of `V Δ S` having
Euler characteristic `1` and disjoint from `innerWindow dims r v₀`. -/
@[expose] noncomputable def boundaryMask {d : ℕ} (dims : Fin d → ℕ) (r : ℕ) (v₀ : VoxelIndex dims)
    (V S : Finset (VoxelIndex dims)) : Finset (VoxelIndex dims) := by
  classical exact ((eulerBuckets dims (symmDiff V S) 1).filter fun R ↦
    Disjoint R (innerWindow dims r v₀)).biUnion id

lemma boundaryMask_def {d : ℕ} (dims : Fin d → ℕ) (r : ℕ) (v₀ : VoxelIndex dims)
    (V S : Finset (VoxelIndex dims)) :
    boundaryMask dims r v₀ V S = by
      classical exact ((eulerBuckets dims (symmDiff V S) 1).filter fun R ↦
        Disjoint R (innerWindow dims r v₀)).biUnion id := rfl

/-- The boundary mask `boundaryMask dims r v₀ V S` is always a subset of `symmDiff V S`. -/
theorem boundaryMask_subset_symmDiff {d : ℕ} (dims : Fin d → ℕ) (r : ℕ) (v₀ : VoxelIndex dims)
    (V S : Finset (VoxelIndex dims)) :
    boundaryMask dims r v₀ V S ⊆ symmDiff V S := by
  classical intro x hx; rw [boundaryMask_def, Finset.mem_biUnion] at hx; obtain ⟨R, hR, hxR⟩ := hx
  rw [Finset.mem_filter, mem_eulerBuckets_iff] at hR
  exact subset_of_mem_connectedRegions hR.1.1 hxR

/-- Complement invariance of the boundary mask: `M(Vᶜ, Sᶜ) = M(V, S)`. -/
@[simp]
theorem boundaryMask_compl {d : ℕ} (dims : Fin d → ℕ) (r : ℕ) (v₀ : VoxelIndex dims)
    (V S : Finset (VoxelIndex dims)) :
    boundaryMask dims r v₀ Vᶜ Sᶜ = boundaryMask dims r v₀ V S := by
  rw [boundaryMask_def, boundaryMask_def, symmDiff_compl]

/-- Boundary-spillover filtering operator `F(V, S)`, replacing `S` by `V` on
`boundaryMask dims r v₀ V S` and retaining `S` elsewhere. -/
@[expose] noncomputable def filterMask {d : ℕ} (dims : Fin d → ℕ) (r : ℕ) (v₀ : VoxelIndex dims)
    (V S : Finset (VoxelIndex dims)) : Finset (VoxelIndex dims) :=
  (boundaryMask dims r v₀ V S ∩ V) ∪ ((boundaryMask dims r v₀ V S)ᶜ ∩ S)

lemma filterMask_def {d : ℕ} (dims : Fin d → ℕ) (r : ℕ) (v₀ : VoxelIndex dims)
    (V S : Finset (VoxelIndex dims)) :
    filterMask dims r v₀ V S =
      (boundaryMask dims r v₀ V S ∩ V) ∪ ((boundaryMask dims r v₀ V S)ᶜ ∩ S) := rfl

theorem mem_filterMask_iff {d : ℕ} {dims : Fin d → ℕ} {r : ℕ} {v₀ : VoxelIndex dims}
    {V S : Finset (VoxelIndex dims)} {x : VoxelIndex dims} :
    x ∈ filterMask dims r v₀ V S ↔
      (x ∈ boundaryMask dims r v₀ V S ∧ x ∈ V) ∨
        (x ∉ boundaryMask dims r v₀ V S ∧ x ∈ S) := by simp [filterMask_def]

/-- Complement equivariance of the boundary-spillover filtering operator:
`(filterMask dims r v₀ V S)ᶜ = filterMask dims r v₀ Vᶜ Sᶜ`. -/
theorem filterMask_compl {d : ℕ} (dims : Fin d → ℕ) (r : ℕ) (v₀ : VoxelIndex dims)
    (V S : Finset (VoxelIndex dims)) :
    (filterMask dims r v₀ V S)ᶜ = filterMask dims r v₀ Vᶜ Sᶜ := by
  ext x; simp only [Finset.mem_compl, mem_filterMask_iff, boundaryMask_compl]; tauto

end MovingWindowOperators

end Papers.arxiv_2106_12347.VoxelTopology
