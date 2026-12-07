module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Douglas Lenseth, Boris Goldfarb, "Merging
   discrete Morse vector fields: a case of stubborn geometric parallelization", arXiv:2111.09295
   (v1), https://arxiv.org/abs/2111.09295, DOI: https://doi.org/10.3390/a14120360. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.CWComplex.Neighborhood

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Regular CW Complex Parallelization and Merging Theorems

This module formalizes the regular CW complex versions of Sections 2 and 3 of Douglas Lenseth and
Boris Goldfarb, *"Merging discrete Morse vector fields: a case of stubborn geometric
parallelization"*, `arXiv:2111.09295v2`, on canonical Hausdorff regular CW complexes using
standard Lean axioms.

## Main declarations

- **Ambient pair pushforward and uniform `k`-locality**:
  `cwAlgPairs`, `cwAlgPairs_def`, `mem_cwAlgPairs_iff`, `mapCellPair_mem_cwAlgPairs_iff`,
  `memSubcomplex_of_mem_cwAlgPairs`, `memCell_coface_of_mem_cwAlgPairs`,
  `memCell_face_of_mem_cwAlgPairs`, `IsCWUniformlyLocal`.
- **Intrinsic neighborhood invariance**:
  `memCell_of_faceNbhd_le`, `cwIntrinsicNbhd_top`, `cwIntrinsicNbhd_inf_eq_of_nbhd_le`,
  `IsCWUniformlyLocal.mem_cwAlgPairs_iff_top_of_nbhd_le`.
- **Section 2 disjoint union merging**:
  `cw_disjointUnion_merging` (`PropRef{BQA}`).
- **Section 3 parallelization theorems, Algorithm 1, and antithetic position**:
  `cw_parallel_merging_global_overlap` (`ThmRef{NEJCHCB}`, second formula),
  `cw_parallel_merging_intersection_corollary` (`CorRef{MNIH}`),
  `cw_parallel_merging_first_formula_repaired` (`ThmRef{NEJCHCB}`, repaired first formula),
  `cwTwoSetParallelMerge`, `cwTwoSetParallelMerge_eq`,
  `cwTwoSetParallelMerge_snd_eq_criticalCells` (Algorithm 1),
  `IsCWAntithetic` (`DefRef{NAT}`), `cw_parallel_merging_antithetic` (`CorRef{NEJCHCB}`).
- **Non-vacuity witness on `[0, 1]`**:
  `cw_parallel_merging_unitInterval_witness`.

## Source correspondence

- Notation `QWRC` and Definition `klocal`: `cwAlgPairs`, `IsCWUniformlyLocal`.
- Proposition `BQA`: `cw_disjointUnion_merging`.
- Theorem `NEJCHCB` and Corollary `MNIH`: `cw_parallel_merging_global_overlap`,
  `cw_parallel_merging_intersection_corollary`, `cw_parallel_merging_first_formula_repaired`.
- Algorithm 1: `cwTwoSetParallelMerge`, `cwTwoSetParallelMerge_eq`,
  `cwTwoSetParallelMerge_snd_eq_criticalCells`.
- Definition `NAT` and Corollary `NEJCHCB`: `IsCWAntithetic`, `cw_parallel_merging_antithetic`.

## Formalization Notes

- **`ThmRef{NEJCHCB}` (first formula)**: the unedited display
  `(V(U[k]) ∪ V(W[k])) \ ((V(U[k]) ∪ V(W[k])) \ V(U[2k+1] ∩ W[2k+1]))`
  equals `(V(U[k]) ∪ V(W[k])) ∩ V(U[2k+1] ∩ W[2k+1])` and excludes valid pairs outside
  `U[2k+1] ∩ W[2k+1]`. Replacing the outer union in the subtrahend by `V(U[k] ∩ W[k])` yields
  the repaired formula `cw_parallel_merging_first_formula_repaired`.
-/

public section

noncomputable section

namespace Papers.arxiv_2111_09295

open Topology Set

/-! ### 1. Ambient Cell-Pair Pushforward and Uniform `k`-Locality -/

section AmbientPairs
variable {X : Type*} [TopologicalSpace X] [T2Space X] {C : Set X} [CWComplex C]

/-- Pushforward into the ambient type `CWComplex.CellPair C` of the discrete vector field
produced by a CW algorithm `α` on a subcomplex `L`. -/
def cwAlgPairs
    (α : ∀ L : RelCWComplex.Subcomplex C, CWComplex.DiscreteVectorField (L : Set X))
    (L : RelCWComplex.Subcomplex C) : Set (CWComplex.CellPair C) :=
  L.mapCellPair '' (α L : Set (CWComplex.CellPair (L : Set X)))

/-- Definitional unfolding of `cwAlgPairs`. -/
theorem cwAlgPairs_def
    (α : ∀ L : RelCWComplex.Subcomplex C, CWComplex.DiscreteVectorField (L : Set X))
    (L : RelCWComplex.Subcomplex C) :
    cwAlgPairs α L = L.mapCellPair '' (α L : Set (CWComplex.CellPair (L : Set X))) := by rfl

/-- Characterization of membership in `cwAlgPairs α L` via lifting to `L`. -/
theorem mem_cwAlgPairs_iff
    (α : ∀ L : RelCWComplex.Subcomplex C, CWComplex.DiscreteVectorField (L : Set X))
    (L : RelCWComplex.Subcomplex C) (p : CWComplex.CellPair C) :
    p ∈ cwAlgPairs α L ↔ ∃ h : p.MemSubcomplex L, L.liftCellPair p h ∈ α L := by
  rw [cwAlgPairs_def, Set.mem_image]
  refine ⟨fun ⟨q, hq, hmap⟩ ↦ ?_, fun ⟨h, hq⟩ ↦
    ⟨L.liftCellPair p h, SetLike.mem_coe.mpr hq, L.mapCellPair_liftCellPair p h⟩⟩
  subst hmap
  exact ⟨L.memCell_facePosetEmbedding q.coface,
    by rw [RelCWComplex.Subcomplex.liftCellPair_mapCellPair]; exact SetLike.mem_coe.mp hq⟩

/-- A pushed-forward subcomplex pair belongs to `cwAlgPairs α L` iff the pair belongs to `α L`. -/
@[simp] theorem mapCellPair_mem_cwAlgPairs_iff
    (α : ∀ L : RelCWComplex.Subcomplex C, CWComplex.DiscreteVectorField (L : Set X))
    (L : RelCWComplex.Subcomplex C) (q : CWComplex.CellPair (L : Set X)) :
    L.mapCellPair q ∈ cwAlgPairs α L ↔ q ∈ α L := by
  rw [cwAlgPairs_def, L.mapCellPair.injective.mem_set_image, SetLike.mem_coe]

/-- Every pair in `cwAlgPairs α L` is supported in the subcomplex `L`. -/
theorem memSubcomplex_of_mem_cwAlgPairs
    {α : ∀ L : RelCWComplex.Subcomplex C, CWComplex.DiscreteVectorField (L : Set X)}
    {L : RelCWComplex.Subcomplex C} {p : CWComplex.CellPair C}
    (hp : p ∈ cwAlgPairs α L) : p.MemSubcomplex L :=
  ((mem_cwAlgPairs_iff α L p).mp hp).1

/-- Every pair in `cwAlgPairs α L` has its coface in `L`. -/
theorem memCell_coface_of_mem_cwAlgPairs
    {α : ∀ L : RelCWComplex.Subcomplex C, CWComplex.DiscreteVectorField (L : Set X)}
    {L : RelCWComplex.Subcomplex C} {p : CWComplex.CellPair C}
    (hp : p ∈ cwAlgPairs α L) : L.MemCell p.coface :=
  memSubcomplex_of_mem_cwAlgPairs hp

/-- Every pair in `cwAlgPairs α L` has its face in `L`. -/
theorem memCell_face_of_mem_cwAlgPairs
    {α : ∀ L : RelCWComplex.Subcomplex C, CWComplex.DiscreteVectorField (L : Set X)}
    {L : RelCWComplex.Subcomplex C} {p : CWComplex.CellPair C}
    (hp : p ∈ cwAlgPairs α L) : L.MemCell p.face :=
  ((p.memSubcomplex_iff L).mp (memSubcomplex_of_mem_cwAlgPairs hp)).1

end AmbientPairs

section UniformLocality
variable {X : Type*} [TopologicalSpace X] [T2Space X] {C : Set X} [CWComplex C]
  [CWComplex.IsRegular C]

/-- A discrete vector field algorithm `α` assigning to every subcomplex `L` of a Hausdorff regular
CW complex `C` a discrete vector field `α L` is **uniformly `k`-local** (`DefRef{klocal}`) when
`1 ≤ k`, each `α L` is a discrete gradient vector field on `L`, and membership of a codimension-1
pair `p` in `cwAlgPairs α L` depends only on the intrinsic `k`-neighborhood of `p.face` inside
`L`. -/
structure IsCWUniformlyLocal
    (α : ∀ L : RelCWComplex.Subcomplex C, CWComplex.DiscreteVectorField (L : Set X))
    (k : ℕ) : Prop where
  /-- Uniform locality radius satisfies `k ≥ 1`. -/
  k_pos : 1 ≤ k
  /-- For every subcomplex `L`, `α L` is the gradient field of a discrete Morse function on `L`. -/
  isGradient : ∀ L : RelCWComplex.Subcomplex C,
    CWComplex.IsDiscreteGradientField (α L : Set (CWComplex.CellPair (L : Set X)))
  /-- Membership of a pair `p` depends solely on the intrinsic `k`-neighborhood of `p.face`. -/
  local_eq : ∀ ⦃L₁ L₂ : RelCWComplex.Subcomplex C⦄ ⦃p : CWComplex.CellPair C⦄
    (hσ₁ : L₁.MemCell p.face) (hσ₂ : L₂.MemCell p.face),
    L₁.intrinsicNbhd (L₁.toSubcomplexFace p.face hσ₁) k =
      L₂.intrinsicNbhd (L₂.toSubcomplexFace p.face hσ₂) k →
    (p ∈ cwAlgPairs α L₁ ↔ p ∈ cwAlgPairs α L₂)

/-! ### 2. Intrinsic Neighborhood Invariance Helpers -/

/-- Any cell whose `k`-neighborhood is contained in `L` belongs to `L`. -/
theorem memCell_of_faceNbhd_le {L : RelCWComplex.Subcomplex C}
    {σ : RelCWComplex.FacePoset C} {k : ℕ} (hle : σ.nbhd k ≤ L) : L.MemCell σ :=
  (((RelCWComplex.FacePoset.memCell_faceNbhd_zero_iff σ σ).mpr le_rfl).mono
    (RelCWComplex.FacePoset.faceNbhd_mono_nat σ (Nat.zero_le k))).mono hle

private lemma faceNbhd_le_nbhd_of_memCell {E : RelCWComplex.Subcomplex C}
    {σ : RelCWComplex.FacePoset C} (hσ : E.MemCell σ) (k : ℕ) : σ.nbhd k ≤ E.nbhd k := by
  rw [RelCWComplex.FacePoset.nbhd_def]
  refine RelCWComplex.Subcomplex.nbhd_mono (RelCWComplex.Subcomplex.le_iff_memCell.mpr
    fun ρ hρ ↦ hσ.of_le ((CWComplex.closedCellSubcomplex_memCell_iff σ ρ).mp hρ)) k

private lemma faceNbhd_le_nbhd_two_mul_add_one {E : RelCWComplex.Subcomplex C}
    {σ : RelCWComplex.FacePoset C} {k : ℕ} (hσ : (E.nbhd k).MemCell σ) :
    σ.nbhd k ≤ E.nbhd (2 * k + 1) := by
  have hk : σ.nbhd k ≤ (E.nbhd k).nbhd k := faceNbhd_le_nbhd_of_memCell hσ k
  rw [← RelCWComplex.Subcomplex.nbhd_add] at hk
  exact hk.trans (RelCWComplex.Subcomplex.nbhd_mono_nat E (by omega))

omit [CWComplex.IsRegular C] in
private lemma isZigZagChain_map_facePosetEmbedding (L : RelCWComplex.Subcomplex C)
    (σ ρ : RelCWComplex.FacePoset (L : Set X))
    (chain : List (RelCWComplex.FacePoset (L : Set X) × RelCWComplex.FacePoset (L : Set X)))
    (hch : RelCWComplex.FacePoset.IsZigZagChain σ chain ρ) :
    RelCWComplex.FacePoset.IsZigZagChain (L.facePosetEmbedding σ)
      (chain.map fun q ↦ (L.facePosetEmbedding q.1, L.facePosetEmbedding q.2))
      (L.facePosetEmbedding ρ) := by
  induction chain generalizing σ with
  | nil => exact L.facePosetEmbedding.monotone hch
  | cons hd tl ih =>
    rcases hd with ⟨u, z⟩; obtain ⟨huσ, huz, htl⟩ := hch
    exact ⟨L.facePosetEmbedding.monotone huσ, L.facePosetEmbedding.monotone huz, ih z htl⟩

private lemma exists_isZigZagChain_of_memCell_intrinsicNbhd (L : RelCWComplex.Subcomplex C)
    (σ : RelCWComplex.FacePoset (L : Set X)) (k : ℕ) {ρ : RelCWComplex.FacePoset C}
    (hρ : (L.intrinsicNbhd σ k).MemCell ρ) :
    ∃ chain : List (RelCWComplex.FacePoset C × RelCWComplex.FacePoset C),
      chain.length = k ∧ RelCWComplex.FacePoset.IsZigZagChain (L.facePosetEmbedding σ) chain ρ ∧
      ∀ q ∈ chain, L.MemCell q.1 ∧ L.MemCell q.2 := by
  rw [RelCWComplex.Subcomplex.intrinsicNbhd_def,
    RelCWComplex.Subcomplex.memCell_mapSubcomplex_iff] at hρ
  obtain ⟨hρL, hρn⟩ := hρ
  obtain ⟨chainL, hlen, hchL⟩ := (RelCWComplex.FacePoset.memCell_faceNbhd_iff_exists_isZigZagChain
    σ (L.toSubcomplexFace ρ hρL) k).mp hρn
  refine ⟨chainL.map fun q ↦ (L.facePosetEmbedding q.1, L.facePosetEmbedding q.2),
    by simp [hlen], ?_, fun q hq ↦ ?_⟩
  · have hmap := isZigZagChain_map_facePosetEmbedding L σ (L.toSubcomplexFace ρ hρL) chainL hchL
    rwa [RelCWComplex.Subcomplex.facePosetEmbedding_toSubcomplexFace] at hmap
  · obtain ⟨r, _, rfl⟩ := List.mem_map.mp hq
    exact ⟨L.memCell_facePosetEmbedding r.1, L.memCell_facePosetEmbedding r.2⟩

private lemma memCell_of_mem_isZigZagChain {σ ρ : RelCWComplex.FacePoset C}
    {chain : List (RelCWComplex.FacePoset C × RelCWComplex.FacePoset C)}
    (hch : RelCWComplex.FacePoset.IsZigZagChain σ chain ρ)
    {q : RelCWComplex.FacePoset C × RelCWComplex.FacePoset C} (hq : q ∈ chain) :
    (σ.nbhd chain.length).MemCell q.1 ∧ (σ.nbhd chain.length).MemCell q.2 := by
  induction chain generalizing σ with
  | nil => cases hq
  | cons hd tl ih =>
    rcases hd with ⟨u, z⟩; obtain ⟨huσ, huz, htl⟩ := hch
    have hz1 : (σ.nbhd 1).MemCell z := (RelCWComplex.FacePoset.memCell_faceNbhd_succ_iff σ 0 z).mpr
      ⟨u, z, (RelCWComplex.FacePoset.memCell_faceNbhd_zero_iff σ u).mpr huσ, huz, le_rfl⟩
    have hsub : z.nbhd tl.length ≤ σ.nbhd (tl.length + 1) := by
      rw [add_comm, RelCWComplex.FacePoset.nbhd_def, RelCWComplex.FacePoset.nbhd_def,
        RelCWComplex.Subcomplex.nbhd_add]
      refine RelCWComplex.Subcomplex.nbhd_mono (RelCWComplex.Subcomplex.le_iff_memCell.mpr
        fun r hr ↦ hz1.of_le ((CWComplex.closedCellSubcomplex_memCell_iff z r).mp hr)) tl.length
    have hzlen : (σ.nbhd (tl.length + 1)).MemCell z :=
      (((RelCWComplex.FacePoset.memCell_faceNbhd_zero_iff z z).mpr le_rfl).mono
        (RelCWComplex.FacePoset.faceNbhd_mono_nat z (Nat.zero_le tl.length))).mono hsub
    rcases List.mem_cons.mp hq with rfl | hqtl
    · exact ⟨hzlen.of_le huz, hzlen⟩
    · obtain ⟨hq1, hq2⟩ := ih htl hqtl; exact ⟨hq1.mono hsub, hq2.mono hsub⟩

/-- The intrinsic `k`-neighborhood of any cell `σ` inside the top subcomplex `⊤` equals its
ambient `k`-neighborhood `σ.nbhd k`. -/
theorem cwIntrinsicNbhd_top (σ : RelCWComplex.FacePoset C) (k : ℕ) :
    (⊤ : RelCWComplex.Subcomplex C).intrinsicNbhd
      ((⊤ : RelCWComplex.Subcomplex C).toSubcomplexFace σ (RelCWComplex.Subcomplex.memCell_top σ))
      k = σ.nbhd k := by
  have heq := (⊤ : RelCWComplex.Subcomplex C).intrinsicNbhd_eq_of_nbhd_le
    ((⊤ : RelCWComplex.Subcomplex C).toSubcomplexFace σ (RelCWComplex.Subcomplex.memCell_top σ))
    k le_top
  rwa [RelCWComplex.Subcomplex.facePosetEmbedding_toSubcomplexFace] at heq

/-- If `σ ∈ L₁` and the full ambient `k`-neighborhood `σ.nbhd k` is contained in `L₂`, then the
intrinsic `k`-neighborhood of `σ` inside `L₁ ⊓ L₂` coincides with its intrinsic `k`-neighborhood
inside `L₁`. -/
theorem cwIntrinsicNbhd_inf_eq_of_nbhd_le (L₁ L₂ : RelCWComplex.Subcomplex C)
    {σ : RelCWComplex.FacePoset C} {k : ℕ}
    (hσ₁ : L₁.MemCell σ) (hsub : σ.nbhd k ≤ L₂) :
    (L₁ ⊓ L₂).intrinsicNbhd
      ((L₁ ⊓ L₂).toSubcomplexFace σ
        ((RelCWComplex.Subcomplex.memCell_inf L₁ L₂ σ).mpr ⟨hσ₁, memCell_of_faceNbhd_le hsub⟩))
      k = L₁.intrinsicNbhd (L₁.toSubcomplexFace σ hσ₁) k := by
  let hσ₁₂ : (L₁ ⊓ L₂).MemCell σ :=
    (RelCWComplex.Subcomplex.memCell_inf L₁ L₂ σ).mpr ⟨hσ₁, memCell_of_faceNbhd_le hsub⟩
  refine le_antisymm (RelCWComplex.Subcomplex.le_iff_memCell.mpr fun ρ hρ ↦ ?_)
    (RelCWComplex.Subcomplex.le_iff_memCell.mpr fun ρ hρ ↦ ?_)
  · obtain ⟨chain, hlen, hch, hmem⟩ := exists_isZigZagChain_of_memCell_intrinsicNbhd
      (L₁ ⊓ L₂) ((L₁ ⊓ L₂).toSubcomplexFace σ hσ₁₂) k hρ
    rw [RelCWComplex.Subcomplex.facePosetEmbedding_toSubcomplexFace (L₁ ⊓ L₂) σ hσ₁₂] at hch
    subst hlen
    refine L₁.memCell_intrinsicNbhd_of_chain (L₁.toSubcomplexFace σ hσ₁) chain ρ ?_ fun q hq ↦
      ⟨((RelCWComplex.Subcomplex.memCell_inf L₁ L₂ q.1).mp (hmem q hq).1).1,
        ((RelCWComplex.Subcomplex.memCell_inf L₁ L₂ q.2).mp (hmem q hq).2).1⟩
    rwa [RelCWComplex.Subcomplex.facePosetEmbedding_toSubcomplexFace L₁ σ hσ₁]
  · obtain ⟨chain, hlen, hch, hmem⟩ := exists_isZigZagChain_of_memCell_intrinsicNbhd
      L₁ (L₁.toSubcomplexFace σ hσ₁) k hρ
    rw [RelCWComplex.Subcomplex.facePosetEmbedding_toSubcomplexFace L₁ σ hσ₁] at hch
    subst hlen
    refine (L₁ ⊓ L₂).memCell_intrinsicNbhd_of_chain
      ((L₁ ⊓ L₂).toSubcomplexFace σ hσ₁₂) chain ρ ?_ fun q hq ↦ ?_
    · rwa [RelCWComplex.Subcomplex.facePosetEmbedding_toSubcomplexFace (L₁ ⊓ L₂) σ hσ₁₂]
    · obtain ⟨hq1, hq2⟩ := memCell_of_mem_isZigZagChain hch hq
      exact ⟨(RelCWComplex.Subcomplex.memCell_inf L₁ L₂ q.1).mpr ⟨(hmem q hq).1, hq1.mono hsub⟩,
        (RelCWComplex.Subcomplex.memCell_inf L₁ L₂ q.2).mpr ⟨(hmem q hq).2, hq2.mono hsub⟩⟩

/-- If `p.face.nbhd k ≤ L`, then a uniformly `k`-local CW algorithm agrees on `p` between `L`
and the ambient complex `⊤`. -/
theorem IsCWUniformlyLocal.mem_cwAlgPairs_iff_top_of_nbhd_le
    {α : ∀ L : RelCWComplex.Subcomplex C, CWComplex.DiscreteVectorField (L : Set X)} {k : ℕ}
    (hα : IsCWUniformlyLocal α k) {L : RelCWComplex.Subcomplex C} {p : CWComplex.CellPair C}
    (hle : p.face.nbhd k ≤ L) :
    p ∈ cwAlgPairs α L ↔ p ∈ cwAlgPairs α ⊤ := by
  have hσL : L.MemCell p.face := memCell_of_faceNbhd_le hle
  have hL : L.intrinsicNbhd (L.toSubcomplexFace p.face hσL) k = p.face.nbhd k := by
    have heq := L.intrinsicNbhd_eq_of_nbhd_le (L.toSubcomplexFace p.face hσL) k
      (by rwa [RelCWComplex.Subcomplex.facePosetEmbedding_toSubcomplexFace])
    rwa [RelCWComplex.Subcomplex.facePosetEmbedding_toSubcomplexFace] at heq
  exact hα.local_eq hσL (RelCWComplex.Subcomplex.memCell_top p.face)
    (hL.trans (cwIntrinsicNbhd_top p.face k).symm)

/-! ### 3. Section 2 Disjoint Union Merging (`PropRef{BQA}`) -/

/-- **Disjoint Union Merging (`PropRef{BQA}`)**: if a Hausdorff regular CW complex `C` is covered
by subcomplexes `D i` with no adjacency between distinct components `D i` and `D j`, then for any
uniformly `k`-local algorithm `α`, `cwAlgPairs α ⊤ = ⋃ i, cwAlgPairs α (D i)`. -/
theorem cw_disjointUnion_merging
    {α : ∀ L : RelCWComplex.Subcomplex C, CWComplex.DiscreteVectorField (L : Set X)} {k : ℕ}
    (hα : IsCWUniformlyLocal α k) {ι : Sort*} (D : ι → RelCWComplex.Subcomplex C)
    (hcov : (⨆ i : ι, D i) = (⊤ : RelCWComplex.Subcomplex C))
    (hdisj : ∀ ⦃i j : ι⦄, i ≠ j → ∀ ⦃σ τ : RelCWComplex.FacePoset C⦄,
      (D i).MemCell σ → (D j).MemCell τ → ¬ σ.Adjacent τ) :
    cwAlgPairs α ⊤ = ⋃ i : ι, cwAlgPairs α (D i) := by
  have hnbhd : ∀ (i : ι) (σ : RelCWComplex.FacePoset C),
      (D i).MemCell σ → ∀ n : ℕ, σ.nbhd n ≤ D i := by
    intro i σ hσ n; induction n with
    | zero => exact RelCWComplex.Subcomplex.le_iff_memCell.mpr fun ρ hρ ↦
        hσ.of_le ((RelCWComplex.FacePoset.memCell_faceNbhd_zero_iff σ ρ).mp hρ)
    | succ n ih =>
      refine RelCWComplex.Subcomplex.le_iff_memCell.mpr fun ρ hρ ↦ ?_
      obtain ⟨u, z, hu, huz, hρz⟩ := (RelCWComplex.FacePoset.memCell_faceNbhd_succ_iff σ n ρ).mp hρ
      obtain ⟨j, hzj⟩ := (RelCWComplex.Subcomplex.memCell_iSup D z).mp
        (hcov ▸ RelCWComplex.Subcomplex.memCell_top z)
      have hij : i = j := by_contra fun hne ↦
        hdisj hne (hu.mono ih) hzj (RelCWComplex.FacePoset.adjacent_of_le huz)
      subst hij; exact hzj.of_le hρz
  ext p; rw [Set.mem_iUnion]
  refine ⟨fun hpTop ↦ ?_, fun ⟨i, hpi⟩ ↦ (hα.mem_cwAlgPairs_iff_top_of_nbhd_le
    (hnbhd i p.face (memCell_face_of_mem_cwAlgPairs hpi) k)).mp hpi⟩
  obtain ⟨i, hpi⟩ := (RelCWComplex.Subcomplex.memCell_iSup D p.face).mp
    (hcov ▸ RelCWComplex.Subcomplex.memCell_top p.face)
  exact ⟨i, (hα.mem_cwAlgPairs_iff_top_of_nbhd_le (hnbhd i p.face hpi k)).mpr hpTop⟩

/-! ### 4. Section 3 Parallelization Theorems (`ThmRef{NEJCHCB}`, `CorRef{MNIH}`) -/

/-- **Main Parallelization Theorem — Second Formula (`ThmRef{NEJCHCB}`)**: for any uniformly
`k`-local algorithm `α` (`k ≥ 1`) on a regular CW complex covered by `U ⊔ W = ⊤`,
`V(⊤) = ((V(U[k]) ∪ V(W[k])) \ (V(U[k]) \ V(U[2k+1]))) \ (V(W[k]) \ V(W[2k+1]))`. -/
theorem cw_parallel_merging_global_overlap
    {α : ∀ L : RelCWComplex.Subcomplex C, CWComplex.DiscreteVectorField (L : Set X)} {k : ℕ}
    (hα : IsCWUniformlyLocal α k) {U W : RelCWComplex.Subcomplex C} (hUW : U ⊔ W = ⊤) :
    cwAlgPairs α ⊤ =
      ((cwAlgPairs α (U.nbhd k) ∪ cwAlgPairs α (W.nbhd k)) \
        (cwAlgPairs α (U.nbhd k) \ cwAlgPairs α (U.nbhd (2 * k + 1)))) \
      (cwAlgPairs α (W.nbhd k) \ cwAlgPairs α (W.nbhd (2 * k + 1))) := by
  ext p; simp only [Set.mem_sdiff, Set.mem_union]
  constructor
  · intro hpTop
    have hunion : p ∈ cwAlgPairs α (U.nbhd k) ∨ p ∈ cwAlgPairs α (W.nbhd k) := by
      rcases (RelCWComplex.Subcomplex.memCell_sup U W p.face).mp
          (hUW ▸ RelCWComplex.Subcomplex.memCell_top p.face) with hU | hW
      · exact Or.inl ((hα.mem_cwAlgPairs_iff_top_of_nbhd_le
          (faceNbhd_le_nbhd_of_memCell hU k)).mpr hpTop)
      · exact Or.inr ((hα.mem_cwAlgPairs_iff_top_of_nbhd_le
          (faceNbhd_le_nbhd_of_memCell hW k)).mpr hpTop)
    refine ⟨⟨hunion, fun ⟨hpUk, hnotU2⟩ ↦ hnotU2 ((hα.mem_cwAlgPairs_iff_top_of_nbhd_le
      (faceNbhd_le_nbhd_two_mul_add_one (memCell_face_of_mem_cwAlgPairs hpUk))).mpr hpTop)⟩,
      fun ⟨hpWk, hnotW2⟩ ↦ hnotW2 ((hα.mem_cwAlgPairs_iff_top_of_nbhd_le
        (faceNbhd_le_nbhd_two_mul_add_one (memCell_face_of_mem_cwAlgPairs hpWk))).mpr hpTop)⟩
  · rintro ⟨⟨hpUk | hpWk, hnoU⟩, hnoW⟩
    · by_cases hpU2 : p ∈ cwAlgPairs α (U.nbhd (2 * k + 1))
      · exact (hα.mem_cwAlgPairs_iff_top_of_nbhd_le
          (faceNbhd_le_nbhd_two_mul_add_one (memCell_face_of_mem_cwAlgPairs hpUk))).mp hpU2
      · exact (hnoU ⟨hpUk, hpU2⟩).elim
    · by_cases hpW2 : p ∈ cwAlgPairs α (W.nbhd (2 * k + 1))
      · exact (hα.mem_cwAlgPairs_iff_top_of_nbhd_le
          (faceNbhd_le_nbhd_two_mul_add_one (memCell_face_of_mem_cwAlgPairs hpWk))).mp hpW2
      · exact (hnoW ⟨hpWk, hpW2⟩).elim

private lemma cw_mem_inter_two_mul_add_one_iff_top
    {α : ∀ L : RelCWComplex.Subcomplex C, CWComplex.DiscreteVectorField (L : Set X)} {k : ℕ}
    (hα : IsCWUniformlyLocal α k) {U W : RelCWComplex.Subcomplex C} {p : CWComplex.CellPair C}
    (hU : (U.nbhd k).MemCell p.face) (hW : (W.nbhd k).MemCell p.face) :
    p ∈ cwAlgPairs α (U.nbhd (2 * k + 1) ⊓ W.nbhd (2 * k + 1)) ↔ p ∈ cwAlgPairs α ⊤ :=
  hα.local_eq (RelCWComplex.Subcomplex.memCell_inter_two_mul_add_one k hU hW)
    (RelCWComplex.Subcomplex.memCell_top p.face)
    ((RelCWComplex.Subcomplex.intrinsicNbhd_inter_eq_of_mem_inter k hU hW).trans
      (cwIntrinsicNbhd_top p.face k).symm)

private lemma cw_err_in_inter_of_left
    {α : ∀ L : RelCWComplex.Subcomplex C, CWComplex.DiscreteVectorField (L : Set X)} {k : ℕ}
    (hα : IsCWUniformlyLocal α k) {U W : RelCWComplex.Subcomplex C} (hUW : U ⊔ W = ⊤)
    {p : CWComplex.CellPair C} (hpUk : p ∈ cwAlgPairs α (U.nbhd k))
    (hnotTop : p ∉ cwAlgPairs α ⊤) :
    p ∈ cwAlgPairs α (U.nbhd k ⊓ W.nbhd k) ∧
      p ∉ cwAlgPairs α (U.nbhd (2 * k + 1) ⊓ W.nbhd (2 * k + 1)) := by
  have hU : (U.nbhd k).MemCell p.face := memCell_face_of_mem_cwAlgPairs hpUk
  have hnotU : ¬ U.MemCell p.face := fun hmemU ↦
    hnotTop ((hα.mem_cwAlgPairs_iff_top_of_nbhd_le (faceNbhd_le_nbhd_of_memCell hmemU k)).mp hpUk)
  have hmemW : W.MemCell p.face := ((RelCWComplex.Subcomplex.memCell_sup U W p.face).mp
    (hUW ▸ RelCWComplex.Subcomplex.memCell_top p.face)).resolve_left hnotU
  have hleW : p.face.nbhd k ≤ W.nbhd k := faceNbhd_le_nbhd_of_memCell hmemW k
  have hUW_face : (U.nbhd k ⊓ W.nbhd k).MemCell p.face :=
    (RelCWComplex.Subcomplex.memCell_inf (U.nbhd k) (W.nbhd k) p.face).mpr
      ⟨hU, memCell_of_faceNbhd_le hleW⟩
  exact ⟨(hα.local_eq hUW_face hU
      (cwIntrinsicNbhd_inf_eq_of_nbhd_le (U.nbhd k) (W.nbhd k) hU hleW)).mpr hpUk,
    fun h2 ↦ hnotTop ((cw_mem_inter_two_mul_add_one_iff_top hα hU
      (memCell_of_faceNbhd_le hleW)).mp h2)⟩

/-- **Overlap Intersection Parallelization Corollary (`CorRef{MNIH}`)**: for any uniformly
`k`-local algorithm `α` (`k ≥ 1`) on a regular CW complex covered by `U ⊔ W = ⊤`,
`V(⊤) = (V(U[k]) ∪ V(W[k])) \ (V(U[k] ⊓ W[k]) \ V(U[2k+1] ⊓ W[2k+1]))`. -/
theorem cw_parallel_merging_intersection_corollary
    {α : ∀ L : RelCWComplex.Subcomplex C, CWComplex.DiscreteVectorField (L : Set X)} {k : ℕ}
    (hα : IsCWUniformlyLocal α k) {U W : RelCWComplex.Subcomplex C} (hUW : U ⊔ W = ⊤) :
    cwAlgPairs α ⊤ =
      (cwAlgPairs α (U.nbhd k) ∪ cwAlgPairs α (W.nbhd k)) \
        (cwAlgPairs α (U.nbhd k ⊓ W.nbhd k) \
          cwAlgPairs α (U.nbhd (2 * k + 1) ⊓ W.nbhd (2 * k + 1))) := by
  ext p; simp only [Set.mem_sdiff, Set.mem_union]
  constructor
  · intro hpTop
    have hunion : p ∈ cwAlgPairs α (U.nbhd k) ∨ p ∈ cwAlgPairs α (W.nbhd k) := by
      rcases (RelCWComplex.Subcomplex.memCell_sup U W p.face).mp
          (hUW ▸ RelCWComplex.Subcomplex.memCell_top p.face) with hU | hW
      · exact Or.inl ((hα.mem_cwAlgPairs_iff_top_of_nbhd_le
          (faceNbhd_le_nbhd_of_memCell hU k)).mpr hpTop)
      · exact Or.inr ((hα.mem_cwAlgPairs_iff_top_of_nbhd_le
          (faceNbhd_le_nbhd_of_memCell hW k)).mpr hpTop)
    refine ⟨hunion, fun ⟨hpInter, hnot2⟩ ↦ ?_⟩
    have hface := (RelCWComplex.Subcomplex.memCell_inf (U.nbhd k) (W.nbhd k) p.face).mp
      (memCell_face_of_mem_cwAlgPairs hpInter)
    exact hnot2 ((cw_mem_inter_two_mul_add_one_iff_top hα hface.1 hface.2).mpr hpTop)
  · rintro ⟨hpUk | hpWk, hno⟩
    · by_contra hnotTop; exact hno (cw_err_in_inter_of_left hα hUW hpUk hnotTop)
    · by_contra hnotTop
      have herr := cw_err_in_inter_of_left hα (sup_comm W U ▸ hUW) hpWk hnotTop
      rw [inf_comm (W.nbhd k) (U.nbhd k),
        inf_comm (W.nbhd (2 * k + 1)) (U.nbhd (2 * k + 1))] at herr
      exact hno herr

/-- **Repaired First Formula of `ThmRef{NEJCHCB}`**: replacing the outer union in the subtrahend
of the first display of `ThmRef{NEJCHCB}` with the intersection `V(U[k] ⊓ W[k])` yields the exact
global discrete gradient vector field `cwAlgPairs α ⊤`. -/
theorem cw_parallel_merging_first_formula_repaired
    {α : ∀ L : RelCWComplex.Subcomplex C, CWComplex.DiscreteVectorField (L : Set X)} {k : ℕ}
    (hα : IsCWUniformlyLocal α k) {U W : RelCWComplex.Subcomplex C} (hUW : U ⊔ W = ⊤) :
    cwAlgPairs α ⊤ =
      (cwAlgPairs α (U.nbhd k) ∪ cwAlgPairs α (W.nbhd k)) \
        (cwAlgPairs α (U.nbhd k ⊓ W.nbhd k) \
          cwAlgPairs α (U.nbhd (2 * k + 1) ⊓ W.nbhd (2 * k + 1))) :=
  cw_parallel_merging_intersection_corollary hα hUW

end UniformLocality

/-! ### 5. Algorithm 1 (`cwTwoSetParallelMerge`) and Antithetic Position (`DefRef{NAT}`) -/

section AlgorithmAndAntithetic
variable {X : Type*} [TopologicalSpace X] [T2Space X] {C : Set X} [CWComplex C]

/-- **Algorithm 1**: two-set parallelization algorithm computing `(vOut, cOut)` from covering
subcomplexes `U`, `W`, locality radius `k`, and CW discrete vector field algorithm `α`. -/
def cwTwoSetParallelMerge
    (α : ∀ L : RelCWComplex.Subcomplex C, CWComplex.DiscreteVectorField (L : Set X))
    (k : ℕ) (U W : RelCWComplex.Subcomplex C) :
    Set (CWComplex.CellPair C) × Set (RelCWComplex.FacePoset C) :=
  let v12 := cwAlgPairs α (U.nbhd k) ∪ cwAlgPairs α (W.nbhd k)
  let d := cwAlgPairs α (U.nbhd k ⊓ W.nbhd k) \
    cwAlgPairs α (U.nbhd (2 * k + 1) ⊓ W.nbhd (2 * k + 1))
  let vOut := v12 \ d
  let usedCells : Set (RelCWComplex.FacePoset C) :=
    {σ : RelCWComplex.FacePoset C | ∃ p ∈ vOut, σ = p.face ∨ σ = p.coface}
  (vOut, Set.univ \ usedCells)

/-- First output component of `cwTwoSetParallelMerge`. -/
theorem cwTwoSetParallelMerge_fst
    (α : ∀ L : RelCWComplex.Subcomplex C, CWComplex.DiscreteVectorField (L : Set X))
    (k : ℕ) (U W : RelCWComplex.Subcomplex C) :
    (cwTwoSetParallelMerge α k U W).1 =
      (cwAlgPairs α (U.nbhd k) ∪ cwAlgPairs α (W.nbhd k)) \
        (cwAlgPairs α (U.nbhd k ⊓ W.nbhd k) \
          cwAlgPairs α (U.nbhd (2 * k + 1) ⊓ W.nbhd (2 * k + 1))) := by rfl

/-- Second output component of `cwTwoSetParallelMerge`. -/
theorem cwTwoSetParallelMerge_snd
    (α : ∀ L : RelCWComplex.Subcomplex C, CWComplex.DiscreteVectorField (L : Set X))
    (k : ℕ) (U W : RelCWComplex.Subcomplex C) :
    (cwTwoSetParallelMerge α k U W).2 =
      Set.univ \ {σ : RelCWComplex.FacePoset C |
        ∃ p ∈ (cwTwoSetParallelMerge α k U W).1, σ = p.face ∨ σ = p.coface} := by rfl

/-- **Antithetic Position (`DefRef{NAT}`)**: two subcomplexes `U` and `W` of a regular CW complex
are in antithetic position if `(U ⊓ W).nbhd n = U.nbhd n ⊓ W.nbhd n` for all `n : ℕ`. -/
def IsCWAntithetic (U W : RelCWComplex.Subcomplex C) : Prop :=
  ∀ n : ℕ, (U ⊓ W).nbhd n = U.nbhd n ⊓ W.nbhd n

/-- Definitional characterization of `IsCWAntithetic`. -/
theorem isCWAntithetic_def (U W : RelCWComplex.Subcomplex C) :
    IsCWAntithetic U W ↔ ∀ n : ℕ, (U ⊓ W).nbhd n = U.nbhd n ⊓ W.nbhd n := by rfl

/-- Applying antithetic position at a specific neighborhood radius `n`. -/
theorem IsCWAntithetic.nbhd_inf {U W : RelCWComplex.Subcomplex C}
    (hant : IsCWAntithetic U W) (n : ℕ) :
    (U ⊓ W).nbhd n = U.nbhd n ⊓ W.nbhd n := hant n

variable [CWComplex.IsRegular C]

/-- **Correctness of Algorithm 1**: for any uniformly `k`-local algorithm `α` (`k ≥ 1`) and
covering `U ⊔ W = ⊤`, `cwTwoSetParallelMerge α k U W` produces `cwAlgPairs α ⊤` and its set of
unpaired (critical) cells. -/
theorem cwTwoSetParallelMerge_eq
    {α : ∀ L : RelCWComplex.Subcomplex C, CWComplex.DiscreteVectorField (L : Set X)} {k : ℕ}
    (hα : IsCWUniformlyLocal α k) {U W : RelCWComplex.Subcomplex C} (hUW : U ⊔ W = ⊤) :
    (cwTwoSetParallelMerge α k U W).1 = cwAlgPairs α ⊤ ∧
    (cwTwoSetParallelMerge α k U W).2 =
      Set.univ \ {σ : RelCWComplex.FacePoset C |
        ∃ p ∈ cwAlgPairs α ⊤, σ = p.face ∨ σ = p.coface} := by
  have hv : (cwTwoSetParallelMerge α k U W).1 = cwAlgPairs α ⊤ :=
    (cwTwoSetParallelMerge_fst α k U W).trans
      (cw_parallel_merging_intersection_corollary hα hUW).symm
  exact ⟨hv, by rw [cwTwoSetParallelMerge_snd, hv]⟩

/-- **Critical-cell identification for Algorithm 1**: for any discrete Morse function `f` on the
top subcomplex `T = ⊤` realizing the gradient field `α T`, the second output component of
`cwTwoSetParallelMerge α k U W` equals the image of `f.criticalCells` under `facePosetEmbedding`. -/
theorem cwTwoSetParallelMerge_snd_eq_criticalCells
    {α : ∀ L : RelCWComplex.Subcomplex C, CWComplex.DiscreteVectorField (L : Set X)} {k : ℕ}
    (hα : IsCWUniformlyLocal α k) {U W : RelCWComplex.Subcomplex C} (hUW : U ⊔ W = ⊤)
    {T : RelCWComplex.Subcomplex C} (hT : T = ⊤)
    (f : @CWComplex.DiscreteMorseFunction X _ (T : Set X) (CWComplex.Subcomplex.instCWComplex T))
    (hf : (f.vectorField : Set (CWComplex.CellPair (T : Set X))) =
      (α T : Set (CWComplex.CellPair (T : Set X)))) :
    (cwTwoSetParallelMerge α k U W).2 = T.facePosetEmbedding '' f.criticalCells := by
  rw [(cwTwoSetParallelMerge_eq hα hUW).2, ← hT]
  have hmemT : ∀ σ : RelCWComplex.FacePoset C, T.MemCell σ := fun σ ↦
    hT ▸ RelCWComplex.Subcomplex.memCell_top σ
  ext σ; simp only [Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_ofPred_eq, not_exists,
    not_and, not_or, Set.mem_image]
  let σT := T.toSubcomplexFace σ (hmemT σ)
  have hσT : T.facePosetEmbedding σT = σ := T.facePosetEmbedding_toSubcomplexFace σ (hmemT σ)
  constructor
  · intro hunpaired
    refine ⟨σT, (CWComplex.DiscreteMorseFunction.mem_criticalCells_iff_notMem_vectorField
      f σT).mpr fun q hqf ↦ ?_, hσT⟩
    obtain ⟨hne1, hne2⟩ := hunpaired (T.mapCellPair q)
      ((mapCellPair_mem_cwAlgPairs_iff α T q).mpr
        (SetLike.mem_coe.mp (hf ▸ SetLike.mem_coe.mpr hqf)))
    exact ⟨fun hface ↦ hne1 (by rw [RelCWComplex.Subcomplex.mapCellPair_face, hface, hσT]),
      fun hcoface ↦ hne2 (by rw [RelCWComplex.Subcomplex.mapCellPair_coface, hcoface, hσT])⟩
  · rintro ⟨τ, hτcrit, hτeq⟩ p hp
    obtain ⟨hpT, hplift⟩ := (mem_cwAlgPairs_iff α T p).mp hp
    obtain ⟨hne1, hne2⟩ :=
      (CWComplex.DiscreteMorseFunction.mem_criticalCells_iff_notMem_vectorField f τ).mp hτcrit
        (T.liftCellPair p hpT) (SetLike.mem_coe.mp (hf.symm ▸ SetLike.mem_coe.mpr hplift))
    refine ⟨fun hface ↦ hne1 (T.facePosetEmbedding.injective ?_),
      fun hcoface ↦ hne2 (T.facePosetEmbedding.injective ?_)⟩
    · rw [← RelCWComplex.Subcomplex.mapCellPair_face,
        RelCWComplex.Subcomplex.mapCellPair_liftCellPair, hτeq, hface]
    · rw [← RelCWComplex.Subcomplex.mapCellPair_coface,
        RelCWComplex.Subcomplex.mapCellPair_liftCellPair, hτeq, hcoface]

/-- **Antithetic Parallelization Corollary (`CorRef{NEJCHCB}`)**: when `U` and `W` are in
antithetic position in a regular CW complex covered by `U ⊔ W = ⊤` and `α` is uniformly `k`-local
(`k ≥ 1`), `V(⊤) = (V(U[k]) ∪ V(W[k])) \ (V((U ⊓ W)[k]) \ V((U ⊓ W)[2k + 1]))`. -/
theorem cw_parallel_merging_antithetic
    {α : ∀ L : RelCWComplex.Subcomplex C, CWComplex.DiscreteVectorField (L : Set X)} {k : ℕ}
    (hα : IsCWUniformlyLocal α k) {U W : RelCWComplex.Subcomplex C}
    (hUW : U ⊔ W = ⊤) (hant : IsCWAntithetic U W) :
    cwAlgPairs α ⊤ =
      (cwAlgPairs α (U.nbhd k) ∪ cwAlgPairs α (W.nbhd k)) \
        (cwAlgPairs α ((U ⊓ W).nbhd k) \ cwAlgPairs α ((U ⊓ W).nbhd (2 * k + 1))) := by
  rw [hant.nbhd_inf k, hant.nbhd_inf (2 * k + 1)]
  exact cw_parallel_merging_intersection_corollary hα hUW

end AlgorithmAndAntithetic

/-! ### 6. Concrete Non-Vacuity Witness on `[0, 1]` (`CWComplex.unitIntervalCWComplex`) -/

section UnitIntervalWitness

private def singletonVectorField {X : Type*} [TopologicalSpace X] {C : Set X} [CWComplex C]
    (p₀ : CWComplex.CellPair C) : CWComplex.DiscreteVectorField C where
  pairs := {p₀}
  face_inj a ha b hb _ := (ha : a = p₀).trans (hb : b = p₀).symm
  coface_inj a ha b hb _ := (ha : a = p₀).trans (hb : b = p₀).symm
  disjoint_face_coface a ha b hb h := by
    have hdim := p₀.dim_eq; have ha' : a = p₀ := ha; have hb' : b = p₀ := hb
    rw [ha', hb'] at h; exact absurd (congrArg RelCWComplex.FacePoset.dim h) (by omega)

private lemma isDiscreteGradientField_bot {X : Type*} [TopologicalSpace X] [T2Space X]
    {C : Set X} [CWComplex C] [CWComplex.IsRegular C] :
    CWComplex.IsDiscreteGradientField
      ((⊥ : CWComplex.DiscreteVectorField C) : Set (CWComplex.CellPair C)) := by
  refine ⟨{
    toFun := fun σ ↦ (σ.dim : ℝ)
    upper_subsingleton := fun σ τ₁ h₁ _ _ ↦ by
      have := h₁.2.1; have := Nat.cast_le.mp h₁.2.2; omega
    lower_subsingleton := fun σ ν₁ h₁ _ _ ↦ by
      have := h₁.2.1; have := Nat.cast_le.mp h₁.2.2; omega }, ?_⟩
  ext p; simp only [SetLike.mem_coe, CWComplex.DiscreteMorseFunction.mem_vectorField_iff,
    CWComplex.DiscreteVectorField.coe_bot, Set.mem_empty_iff_false, iff_false, not_le]
  exact Nat.cast_lt.mpr (by have := p.dim_eq; omega)

private lemma isDiscreteGradientField_singleton {X : Type*} [TopologicalSpace X] [T2Space X]
    {C : Set X} [CWComplex C] [CWComplex.IsRegular C] (p₀ : CWComplex.CellPair C) :
    CWComplex.IsDiscreteGradientField
      ((singletonVectorField p₀ : CWComplex.DiscreteVectorField C) :
        Set (CWComplex.CellPair C)) := by
  classical
  let fVal : RelCWComplex.FacePoset C → ℝ := fun σ ↦
    if σ = p₀.face ∨ σ = p₀.coface then (p₀.face.dim : ℝ) + 1 / 2 else (σ.dim : ℝ)
  have hle_iff : ∀ σ τ : RelCWComplex.FacePoset C,
      τ.dim = σ.dim + 1 → (fVal τ ≤ fVal σ ↔ σ = p₀.face ∧ τ = p₀.coface) := by
    intro σ τ hdim; have hp0 := p₀.dim_eq; dsimp only [fVal]
    split_ifs with hτ hσ hσ
    · rcases hτ with rfl | rfl <;> rcases hσ with rfl | rfl <;>
        first | omega | exact ⟨fun _ ↦ ⟨rfl, rfl⟩, fun _ ↦ le_rfl⟩
    · rcases hτ with rfl | rfl
      · have : (σ.dim : ℝ) + 1 = (p₀.face.dim : ℝ) := by exact_mod_cast hdim.symm
        exact ⟨fun h ↦ by linarith, fun ⟨h1, _⟩ ↦ (hσ (Or.inl h1)).elim⟩
      · have : (σ.dim : ℝ) = (p₀.face.dim : ℝ) := by exact_mod_cast (by omega : σ.dim = p₀.face.dim)
        exact ⟨fun h ↦ by linarith, fun ⟨h1, _⟩ ↦ (hσ (Or.inl h1)).elim⟩
    · rcases hσ with rfl | rfl
      · have : (τ.dim : ℝ) = (p₀.face.dim : ℝ) + 1 := by exact_mod_cast hdim
        exact ⟨fun h ↦ by linarith, fun ⟨_, h2⟩ ↦ (hτ (Or.inr h2)).elim⟩
      · have : (τ.dim : ℝ) = (p₀.face.dim : ℝ) + 2 := by
          exact_mod_cast (by omega : τ.dim = p₀.face.dim + 2)
        exact ⟨fun h ↦ by linarith, fun ⟨_, h2⟩ ↦ (hτ (Or.inr h2)).elim⟩
    · have : (τ.dim : ℝ) = (σ.dim : ℝ) + 1 := by exact_mod_cast hdim
      exact ⟨fun h ↦ by linarith, fun ⟨h1, _⟩ ↦ (hσ (Or.inl h1)).elim⟩
  refine ⟨{
    toFun := fVal
    upper_subsingleton := fun σ τ₁ h₁ τ₂ h₂ ↦
      ((hle_iff σ τ₁ h₁.2.1).mp h₁.2.2).2.trans ((hle_iff σ τ₂ h₂.2.1).mp h₂.2.2).2.symm
    lower_subsingleton := fun σ ν₁ h₁ ν₂ h₂ ↦
      ((hle_iff ν₁ σ h₁.2.1).mp h₁.2.2).1.trans ((hle_iff ν₂ σ h₂.2.1).mp h₂.2.2).1.symm }, ?_⟩
  ext p; simp only [SetLike.mem_coe, CWComplex.DiscreteMorseFunction.mem_vectorField_iff]
  change fVal p.coface ≤ fVal p.face ↔ p ∈ ({p₀} : Set (CWComplex.CellPair C))
  rw [hle_iff p.face p.coface p.dim_eq, Set.mem_singleton_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ CWComplex.CellPair.ext h1 h2, fun h ↦ by subst h; exact ⟨rfl, rfl⟩⟩

private def singletonAlg {X : Type*} [TopologicalSpace X] [T2Space X]
    {C : Set X} [CWComplex C] (p₀ : CWComplex.CellPair C) :
    ∀ L : RelCWComplex.Subcomplex C, CWComplex.DiscreteVectorField (L : Set X) := fun L ↦ by
  classical exact if h : p₀.MemSubcomplex L then singletonVectorField (L.liftCellPair p₀ h) else ⊥

private lemma mem_cwAlgPairs_singletonAlg_iff {X : Type*} [TopologicalSpace X] [T2Space X]
    {C : Set X} [CWComplex C] (p₀ : CWComplex.CellPair C)
    (L : RelCWComplex.Subcomplex C) (p : CWComplex.CellPair C) :
    p ∈ cwAlgPairs (singletonAlg p₀) L ↔ p = p₀ ∧ p₀.MemSubcomplex L := by
  classical rw [cwAlgPairs_def]; dsimp only [singletonAlg]
  split_ifs with h
  · change p ∈ L.mapCellPair '' ({L.liftCellPair p₀ h} : Set _) ↔ _
    rw [Set.image_singleton, RelCWComplex.Subcomplex.mapCellPair_liftCellPair,
      Set.mem_singleton_iff]
    exact ⟨fun hp ↦ ⟨hp, h⟩, And.left⟩
  · change p ∈ L.mapCellPair '' (∅ : Set _) ↔ _; simp [h]

private lemma memSubcomplex_of_intrinsicNbhd_one_eq {X : Type*} [TopologicalSpace X] [T2Space X]
    {C : Set X} [CWComplex C] [CWComplex.IsRegular C]
    (p₀ : CWComplex.CellPair C) {A B : RelCWComplex.Subcomplex C}
    (hA : A.MemCell p₀.face) (hB : B.MemCell p₀.face)
    (hAB : A.intrinsicNbhd (A.toSubcomplexFace p₀.face hA) 1 =
      B.intrinsicNbhd (B.toSubcomplexFace p₀.face hB) 1)
    (hmemA : p₀.MemSubcomplex A) : p₀.MemSubcomplex B := by
  have hleA : A.toSubcomplexFace p₀.face hA ≤ A.toSubcomplexFace p₀.coface hmemA := by
    rw [← A.facePosetEmbedding.le_iff_le,
      RelCWComplex.Subcomplex.facePosetEmbedding_toSubcomplexFace,
      RelCWComplex.Subcomplex.facePosetEmbedding_toSubcomplexFace]; exact p₀.face_le
  have hcoA : (A.intrinsicNbhd (A.toSubcomplexFace p₀.face hA) 1).MemCell p₀.coface := by
    rw [RelCWComplex.Subcomplex.intrinsicNbhd_def,
      RelCWComplex.Subcomplex.memCell_mapSubcomplex_iff]
    exact ⟨hmemA, (RelCWComplex.FacePoset.memCell_faceNbhd_succ_iff _ 0 _).mpr
      ⟨A.toSubcomplexFace p₀.face hA, A.toSubcomplexFace p₀.coface hmemA,
        (RelCWComplex.FacePoset.memCell_faceNbhd_zero_iff _ _).mpr le_rfl, hleA, le_rfl⟩⟩
  exact (hAB ▸ hcoA).mono (B.intrinsicNbhd_le_self _ 1)

private lemma isCWUniformlyLocal_singletonAlg {X : Type*} [TopologicalSpace X] [T2Space X]
    {C : Set X} [CWComplex C] [CWComplex.IsRegular C] (p₀ : CWComplex.CellPair C) :
    IsCWUniformlyLocal (singletonAlg p₀) 1 where
  k_pos := le_rfl
  isGradient L := by
    classical dsimp only [singletonAlg]
    split_ifs with h
    · exact isDiscreteGradientField_singleton (L.liftCellPair p₀ h)
    · exact isDiscreteGradientField_bot
  local_eq L₁ L₂ p hσ₁ hσ₂ heq := by
    rw [mem_cwAlgPairs_singletonAlg_iff, mem_cwAlgPairs_singletonAlg_iff]
    by_cases hp : p = p₀
    · have hσ₁' : L₁.MemCell p₀.face := hp ▸ hσ₁
      have hσ₂' : L₂.MemCell p₀.face := hp ▸ hσ₂
      have heq' : L₁.intrinsicNbhd (L₁.toSubcomplexFace p₀.face hσ₁') 1 =
          L₂.intrinsicNbhd (L₂.toSubcomplexFace p₀.face hσ₂') 1 := by cases hp; exact heq
      exact ⟨fun ⟨_, h1⟩ ↦ ⟨hp, memSubcomplex_of_intrinsicNbhd_one_eq p₀ hσ₁' hσ₂' heq' h1⟩,
        fun ⟨_, h2⟩ ↦ ⟨hp, memSubcomplex_of_intrinsicNbhd_one_eq p₀ hσ₂' hσ₁' heq'.symm h2⟩⟩
    · simp [hp]

/-- **Concrete non-vacuity witness on `[0, 1]` (`CWComplex.unitIntervalCWComplex`)**:
constructs a nontrivial uniformly `1`-local discrete gradient field algorithm `α` and an antithetic
covering `U ⊔ W = ⊤` with `U ≠ ⊥`, `U ≠ ⊤`, `cwAlgPairs α U = ∅`, and `cwAlgPairs α ⊤ = {p₀}`,
instantiating the regular CW parallelization theorems and Algorithm 1. -/
theorem cw_parallel_merging_unitInterval_witness :
    let _ : CWComplex (Icc (0 : ℝ) 1) := CWComplex.unitIntervalCWComplex
    let _ : CWComplex.IsRegular (Icc (0 : ℝ) 1) := CWComplex.isRegular_unitInterval.2.1
    Nontrivial (Icc (0 : ℝ) 1) ∧
      ∃ (α : ∀ L : RelCWComplex.Subcomplex (Icc (0 : ℝ) 1),
          CWComplex.DiscreteVectorField (L : Set ℝ))
        (U W : RelCWComplex.Subcomplex (Icc (0 : ℝ) 1))
        (p₀ : CWComplex.CellPair (Icc (0 : ℝ) 1)),
        IsCWUniformlyLocal α 1 ∧ U ≠ ⊥ ∧ U ≠ ⊤ ∧ U ⊔ W = ⊤ ∧ IsCWAntithetic U W ∧
        cwAlgPairs α ⊤ = {p₀} ∧ cwAlgPairs α U = ∅ ∧ cwAlgPairs α (U.nbhd 1) = {p₀} ∧
        (cwTwoSetParallelMerge α 1 U W).1 = {p₀} ∧
        (cwAlgPairs α (U.nbhd 1) ∪ cwAlgPairs α (W.nbhd 1)) \
          (cwAlgPairs α ((U ⊓ W).nbhd 1) \ cwAlgPairs α ((U ⊓ W).nbhd 3)) = {p₀} := by
  dsimp only
  let _ : CWComplex (Icc (0 : ℝ) 1) := CWComplex.unitIntervalCWComplex
  let _ : CWComplex.IsRegular (Icc (0 : ℝ) 1) := CWComplex.isRegular_unitInterval.2.1
  obtain ⟨hNontriv, v₀, _, e, p₀, _, hv₀dim, _, hedim, _, _, hpface, hpcoface, _, _, _⟩ :=
    CWComplex.unitInterval_neighborhood_and_gradient_witness
  let α := singletonAlg p₀
  let U : RelCWComplex.Subcomplex (Icc (0 : ℝ) 1) := CWComplex.closedCellSubcomplex v₀
  let W : RelCWComplex.Subcomplex (Icc (0 : ℝ) 1) := ⊤
  have hα : IsCWUniformlyLocal α 1 := isCWUniformlyLocal_singletonAlg p₀
  have hU_ne_bot : U ≠ ⊥ := fun hbot ↦ RelCWComplex.Subcomplex.not_memCell_bot v₀
    (hbot ▸ (CWComplex.closedCellSubcomplex_memCell_iff v₀ v₀).mpr le_rfl)
  have he_not_U : ¬ U.MemCell e := fun hmem ↦ by
    have := RelCWComplex.FacePoset.dim_le_of_le
      ((CWComplex.closedCellSubcomplex_memCell_iff v₀ e).mp hmem); omega
  have hU_ne_top : U ≠ ⊤ := fun htop ↦ he_not_U (htop ▸ RelCWComplex.Subcomplex.memCell_top e)
  have hUW : U ⊔ W = ⊤ := sup_top_eq U
  have hant : IsCWAntithetic U W := fun _ ↦ by simp [W]
  have htop_eq : cwAlgPairs α ⊤ = {p₀} := by
    ext p; rw [mem_cwAlgPairs_singletonAlg_iff, Set.mem_singleton_iff]
    exact ⟨And.left, fun hp ↦ ⟨hp, RelCWComplex.Subcomplex.memCell_top p₀.coface⟩⟩
  have hU_eq : cwAlgPairs α U = ∅ := by
    ext p; rw [mem_cwAlgPairs_singletonAlg_iff, Set.mem_empty_iff_false, iff_false]
    exact fun ⟨_, hmem⟩ ↦ he_not_U (hpcoface ▸ hmem)
  have hU1_eq : cwAlgPairs α (U.nbhd 1) = {p₀} := by
    have hp₀U1 : p₀.MemSubcomplex (U.nbhd 1) :=
      (RelCWComplex.Subcomplex.memCell_nbhd_succ_iff U 0 p₀.coface).mpr
        ⟨p₀.face, p₀.coface, by
          rw [RelCWComplex.Subcomplex.nbhd_zero, CWComplex.closedCellSubcomplex_memCell_iff,
            hpface],
          p₀.face_le, le_rfl⟩
    ext p; rw [mem_cwAlgPairs_singletonAlg_iff, Set.mem_singleton_iff]
    exact ⟨And.left, fun hp ↦ ⟨hp, hp₀U1⟩⟩
  exact ⟨hNontriv, α, U, W, p₀, hα, hU_ne_bot, hU_ne_top, hUW, hant, htop_eq, hU_eq, hU1_eq,
    (cwTwoSetParallelMerge_eq hα hUW).1.trans htop_eq,
    (cw_parallel_merging_antithetic hα hUW hant).symm.trans htop_eq⟩

end UnitIntervalWitness

end Papers.arxiv_2111_09295
