module

public import Papers.arxiv_2109_09372.HexCarbonMatching
public import Papers.arxiv_2109_09372.SilicateSmoothing

import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum

/-!
# Hexagonal Silicate Sheets: Reconstruction, Exact Geodesic Transversal, and Packing Equality

Formalization of the remaining Section 5 definitions and theorems
(`geodesic_transversal_problem_on_networks.tex`, lines 295–342)
for:

* Paul Manuel, Boštjan Brešar, and Sandi Klavžar,
  *The geodesic transversal problem on some networks*,
  `arXiv:2109.09372v2` (`https://arxiv.org/abs/2109.09372`),
  dedicated to the public domain under `CC0 1.0 Universal`
  (`https://creativecommons.org/publicdomain/zero/1.0/`).

Building on `Papers.arxiv_2109_09372.HexCarbonMatching` and
`Papers.arxiv_2109_09372.SilicateSmoothing`, this module establishes:

1. **Silicate sheets and `r`-layer hexagonal silicate sheets (Definition 5.1)**:
   `IsSilicateSheet` (every vertex has degree `1`, `2`, or `4`, every edge joins a silicon
   node of degree `4` to an oxygen node of degree `1` or `2`, every tetrahedron links to at most
   three other tetrahedra so every degree-`4` vertex has a pendant neighbor of degree `1`, and
   distinct tetrahedra share at most one oxygen node), `IsHexagonalSilicateSheet` (silicate sheets
   whose degree-`2`-smoothed, pendant-deleted core is isomorphic to `hexCarbonNanosheet r`), and
   the canonical construction `hexSilicateSheet r =
   matchingSubdivLeafAttach (hexCarbonNanosheet r) (hexCarbonMatching r)` together with proofs
   `isSilicateSheet_hexSilicateSheet` and `isHexagonalSilicateSheet_hexSilicateSheet`.
2. **Exact reconstruction of arbitrary `r`-layer hexagonal silicate sheets**:
   every `r`-layer hexagonal silicate sheet `H` (`1 ≤ r`) satisfies
   `Nonempty (H.smoothDegTwo ≃g matchingLeafAttach (hexCarbonNanosheet r) (hexCarbonMatching r))`
   (`smoothDegTwo_iso_matchingLeafAttach`, i.e., `SM(H) ≃ G_M`) and
   `Nonempty (H ≃g hexSilicateSheet r)` (`iso_hexSilicateSheet`).
3. **Theorem 5.2, exact formula `3(r² + r)`, vertex count, and witnesses**:
   for every `r`-layer hexagonal silicate sheet `H` (`1 ≤ r`),
   `H.geodesicPackingNum = H.geodesicTransversalNum` (`lgt_ggt_sg`), matching
   `H.smoothDegTwo.geodesicPackingNum` and `H.smoothDegTwo.geodesicTransversalNum`
   (`gpack_eq_gt_smoothDegTwo_hexagonalSilicateSheet`), with exact value `3 * (r ^ 2 + r)`
   (`gt_hexagonalSilicateSheet`), exact vertex cardinality `21 * r ^ 2 + 3 * r`
   (`card_hexagonalSilicateSheet`), the `r = 1` vertex-count witness (`card_hexSilicateSheet_one`),
   and concrete `r = 1` and `r = 2` non-vacuity witnesses.

## Main declarations

All declarations below live in `namespace Papers.arxiv_2109_09372`:

* `IsSilicateSheet`, `isSilicateSheet_def`, `iso_isSilicateSheet_iff`,
  `IsHexagonalSilicateSheet`, `isHexagonalSilicateSheet_def`,
  `iso_isHexagonalSilicateSheet_iff`, `HexSilicateVertex`, `hexSilicateSheet`,
  `hexSilicateSheet_def`, `hexSilicateSheet_adj`, `instDecidableRelHexSilicateSheetAdj`,
  `isSilicateSheet_hexSilicateSheet`, `isHexagonalSilicateSheet_hexSilicateSheet`,
  `card_hexSilicateVertex`.
* `smoothDegTwo_iso_matchingLeafAttach`, `iso_hexSilicateSheet`.
* `lgt_ggt_sg`, `gpack_eq_gt_smoothDegTwo_hexagonalSilicateSheet`,
  `gt_hexagonalSilicateSheet`, `card_hexagonalSilicateSheet`, `card_hexSilicateSheet_one`,
  `hexSilicateSheet_one_witness`, `hexSilicateSheet_two_witness`.

## Source correspondence

Corresponds to `geodesic_transversal_problem_on_networks.tex`
(Section 5, lines 295–342):

* Silicate sheets and `r`-layer hexagonal silicate sheets (Definition 5.1, lines 298–321):
  `IsSilicateSheet`, `IsHexagonalSilicateSheet`, `HexSilicateVertex`, `hexSilicateSheet`,
  `isSilicateSheet_hexSilicateSheet`, `isHexagonalSilicateSheet_hexSilicateSheet`.
* Theorem 5.2 (lines 330–339):
  `smoothDegTwo_iso_matchingLeafAttach`, `iso_hexSilicateSheet`, `lgt_ggt_sg`,
  `gpack_eq_gt_smoothDegTwo_hexagonalSilicateSheet`.
* Exact transversal and vertex-count calculations (line 341):
  `gt_hexagonalSilicateSheet`, `card_hexSilicateSheet`, `card_hexSilicateSheet_one`,
  `hexSilicateSheet_one_witness`, `hexSilicateSheet_two_witness`.

## Formalization notes

* Line 341 of `arXiv:2109.09372v2` writes $|V(H)| = 6r^2$ in $\mathrm{gt}(H) = |V(H)| - |M| =
  6r^2 - 3(r^2 - r) = 3(r^2 + r)$, conflating $|V(H)|$ with $|V(G)| = 6r^2$ for the underlying
  $r$-layer hexagonal carbon nanosheet `G = hexCarbonNanosheet r`. For `H`,
  `card_hexagonalSilicateSheet` establishes $|V(H)| = 21r^2 + 3r$; at `r = 1`,
  `card_hexSilicateSheet_one` exhibits $|V(\mathrm{hexSilicateSheet}\, 1)| = 24 \neq 6$.
-/

public section

namespace Papers.arxiv_2109_09372

open SimpleGraph

/-! ### 1. Silicate Sheets and Canonical Hexagonal Silicate Sheet Construction -/

section SilicateDefinitions

/-- A finite simple graph `H` is a **silicate sheet** if:
1. every vertex is a silicon node (`degree = 4`) or an oxygen node (`degree = 1` or `2`);
2. every edge joins a silicon node (`degree = 4`) to an oxygen node (`degree ≠ 4`);
3. every silicon tetrahedron links to at most three other tetrahedra (every degree-`4` vertex
   has at least one pendant oxygen neighbor of degree `1`);
4. distinct tetrahedra share at most one oxygen node (no two degree-`2` vertices have the same
   two silicon neighbors). -/
def IsSilicateSheet {V : Type*} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj] : Prop :=
  (∀ v : V, H.degree v = 1 ∨ H.degree v = 2 ∨ H.degree v = 4) ∧
  (∀ ⦃u v : V⦄, H.Adj u v →
    (H.degree u = 4 ∧ H.degree v ≠ 4) ∨ (H.degree u ≠ 4 ∧ H.degree v = 4)) ∧
  (∀ v : V, H.degree v = 4 → ∃ w : V, H.Adj v w ∧ H.degree w = 1) ∧
  (∀ ⦃o₁ o₂ : V⦄, H.degree o₁ = 2 → H.degree o₂ = 2 →
    H.neighborFinset o₁ = H.neighborFinset o₂ → o₁ = o₂)

/-- Definitional expansion of `Papers.arxiv_2109_09372.IsSilicateSheet`. -/
theorem isSilicateSheet_def {V : Type*} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj] :
    IsSilicateSheet H ↔
      (∀ v : V, H.degree v = 1 ∨ H.degree v = 2 ∨ H.degree v = 4) ∧
      (∀ ⦃u v : V⦄, H.Adj u v →
        (H.degree u = 4 ∧ H.degree v ≠ 4) ∨ (H.degree u ≠ 4 ∧ H.degree v = 4)) ∧
      (∀ v : V, H.degree v = 4 → ∃ w : V, H.Adj v w ∧ H.degree w = 1) ∧
      (∀ ⦃o₁ o₂ : V⦄, H.degree o₁ = 2 → H.degree o₂ = 2 →
        H.neighborFinset o₁ = H.neighborFinset o₂ → o₁ = o₂) := Iff.rfl

/-- Graph isomorphisms preserve `IsSilicateSheet`. -/
theorem iso_isSilicateSheet_iff {V W : Type*} [Fintype V] [Fintype W] {H₁ : SimpleGraph V}
    {H₂ : SimpleGraph W} [DecidableRel H₁.Adj] [DecidableRel H₂.Adj] (e : H₁ ≃g H₂) :
    IsSilicateSheet H₁ ↔ IsSilicateSheet H₂ := by
  have hnb_eq : ∀ o₁ o₂ : V,
      (H₂.neighborFinset (e o₁) = H₂.neighborFinset (e o₂)) ↔
        (H₁.neighborFinset o₁ = H₁.neighborFinset o₂) := fun o₁ o₂ ↦ by
    simp only [Finset.ext_iff, mem_neighborFinset]
    refine ⟨fun h x ↦ by have := h (e x); simpa only [e.map_rel_iff] using this, fun h y ↦ ?_⟩
    have hy := h (e.symm y)
    rw [← e.map_rel_iff (a := o₁) (b := e.symm y), e.apply_symm_apply,
      ← e.map_rel_iff (a := o₂) (b := e.symm y), e.apply_symm_apply] at hy
    exact hy
  refine ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨fun w ↦ by simpa [e.symm.degree_eq] using h1 (e.symm w),
      fun u v huv ↦ ?_, fun w hw ↦ ?_, fun o₁ o₂ ho₁ ho₂ hnb ↦ ?_⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨fun v ↦ by simpa [e.degree_eq] using h1 (e v),
      fun u v huv ↦ ?_, fun v hv ↦ ?_, fun o₁ o₂ ho₁ ho₂ hnb ↦ ?_⟩⟩
  · have h' := h2 (e.symm.map_rel_iff.mpr huv)
    simpa [e.symm.degree_eq] using h'
  · obtain ⟨x, hux, hdx⟩ := h3 (e.symm w) (by simpa [e.symm.degree_eq] using hw)
    exact ⟨e x, e.symm.map_rel_iff.mp (by simpa using hux), by simpa [e.degree_eq] using hdx⟩
  · have hnb' : H₂.neighborFinset (e (e.symm o₁)) = H₂.neighborFinset (e (e.symm o₂)) := by
      rwa [e.apply_symm_apply, e.apply_symm_apply]
    have heq := h4 (by simpa [e.symm.degree_eq] using ho₁)
      (by simpa [e.symm.degree_eq] using ho₂) ((hnb_eq (e.symm o₁) (e.symm o₂)).mp hnb')
    exact e.symm.injective heq
  · have h' := h2 (e.map_rel_iff.mpr huv)
    simpa [e.degree_eq] using h'
  · obtain ⟨y, hvy, hdy⟩ := h3 (e v) (by simpa [e.degree_eq] using hv)
    exact ⟨e.symm y, e.map_rel_iff.mp (by simpa using hvy), by simpa [e.symm.degree_eq] using hdy⟩
  · exact e.injective (h4 (by simpa [e.degree_eq] using ho₁)
      (by simpa [e.degree_eq] using ho₂) ((hnb_eq o₁ o₂).mpr hnb))

/-- An `r`-layer **hexagonal silicate sheet** is a silicate sheet `H` such that smoothing all
degree-`2` vertices of `H` (`H.smoothDegTwo`) and then deleting all pendant vertices
(`.deletePendants`) yields a graph isomorphic to `hexCarbonNanosheet r`. -/
def IsHexagonalSilicateSheet {V : Type*} [Fintype V] (r : ℕ) (H : SimpleGraph V)
    [DecidableRel H.Adj] : Prop :=
  IsSilicateSheet H ∧ Nonempty ((H.smoothDegTwo).deletePendants ≃g hexCarbonNanosheet r)

/-- Definitional expansion of `Papers.arxiv_2109_09372.IsHexagonalSilicateSheet`. -/
theorem isHexagonalSilicateSheet_def {V : Type*} [Fintype V] (r : ℕ) (H : SimpleGraph V)
    [DecidableRel H.Adj] :
    IsHexagonalSilicateSheet r H ↔
      IsSilicateSheet H ∧ Nonempty ((H.smoothDegTwo).deletePendants ≃g hexCarbonNanosheet r) :=
  Iff.rfl

private def deletePendantsCongr {V W : Type*} [Fintype V] [Fintype W]
    {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (e : G₁ ≃g G₂) : G₁.deletePendants ≃g G₂.deletePendants where
  toFun v := ⟨e v.1, by
    rw [mem_nonPendantSet_iff, isPendant_iff, e.degree_eq]
    exact isPendant_iff.not.mp (mem_nonPendantSet_iff.mp v.2)⟩
  invFun w := ⟨e.symm w.1, by
    rw [mem_nonPendantSet_iff, isPendant_iff, e.symm.degree_eq]
    exact isPendant_iff.not.mp (mem_nonPendantSet_iff.mp w.2)⟩
  left_inv v := Subtype.ext (e.symm_apply_apply v.1)
  right_inv w := Subtype.ext (e.apply_symm_apply w.1)
  map_rel_iff' := by
    intro v₁ v₂
    rw [deletePendants_adj, deletePendants_adj]
    exact e.map_rel_iff

/-- Graph isomorphisms preserve `IsHexagonalSilicateSheet`. -/
theorem iso_isHexagonalSilicateSheet_iff {V W : Type*} [Fintype V] [Fintype W] (r : ℕ)
    {H₁ : SimpleGraph V} {H₂ : SimpleGraph W} [DecidableRel H₁.Adj] [DecidableRel H₂.Adj]
    (e : H₁ ≃g H₂) :
    IsHexagonalSilicateSheet r H₁ ↔ IsHexagonalSilicateSheet r H₂ := by
  classical
  rw [isHexagonalSilicateSheet_def, isHexagonalSilicateSheet_def, iso_isSilicateSheet_iff e]
  refine and_congr_right fun _ ↦ ⟨fun ⟨φ⟩ ↦ ⟨(deletePendantsCongr e.smoothDegTwoCongr).symm.trans
    φ⟩, fun ⟨φ⟩ ↦ ⟨(deletePendantsCongr e.smoothDegTwoCongr).trans φ⟩⟩

/-- Canonical vertex type of `hexSilicateSheet r`: original vertices of `hexCarbonNanosheet r`,
subdivided edge-midpoint vertices, and attached pendant leaves. -/
abbrev HexSilicateVertex (r : ℕ) : Type :=
  OneSubdivVertex (hexCarbonNanosheet r) ⊕
    Σ x : OneSubdivVertex (hexCarbonNanosheet r),
      Fin (Sum.elim (matchingLeafCount (hexCarbonMatching r)) (fun _ ↦ 0) x)

/-- Canonical `r`-layer hexagonal silicate sheet, defined as the subdivided matching-controlled
leaf attachment `matchingSubdivLeafAttach (hexCarbonNanosheet r) (hexCarbonMatching r)`. -/
@[expose] def hexSilicateSheet (r : ℕ) : SimpleGraph (HexSilicateVertex r) :=
  matchingSubdivLeafAttach (hexCarbonNanosheet r) (hexCarbonMatching r)

/-- Definitional expansion of `Papers.arxiv_2109_09372.hexSilicateSheet`. -/
theorem hexSilicateSheet_def (r : ℕ) :
    hexSilicateSheet r = matchingSubdivLeafAttach (hexCarbonNanosheet r) (hexCarbonMatching r) :=
  rfl

/-- Adjacency characterization of `Papers.arxiv_2109_09372.hexSilicateSheet`. -/
@[simp, grind =] theorem hexSilicateSheet_adj (r : ℕ) (x y : HexSilicateVertex r) :
    (hexSilicateSheet r).Adj x y ↔
      (matchingSubdivLeafAttach (hexCarbonNanosheet r) (hexCarbonMatching r)).Adj x y :=
  Iff.rfl

/-- Computable decidability of adjacency on `hexSilicateSheet r`. -/
instance instDecidableRelHexSilicateSheetAdj (r : ℕ) :
    DecidableRel (hexSilicateSheet r).Adj :=
  inferInstanceAs
    (DecidableRel (matchingSubdivLeafAttach (hexCarbonNanosheet r) (hexCarbonMatching r)).Adj)

private lemma degree_hexSilicateSheet_inl_inl {r : ℕ} (hr : 1 ≤ r) (v : HexCarbonVertex r) :
    (hexSilicateSheet r).degree (.inl (.inl v)) = 4 := by
  change ((hexCarbonNanosheet r).oneSubdivision.attachPendants
    (Sum.elim (matchingLeafCount (hexCarbonMatching r)) (fun _ ↦ 0))).degree (.inl (.inl v)) = 4
  rw [degree_attachPendants_oneSubdivision_inl_inl]
  exact degree_add_matchingLeafCount_hexCarbonMatching hr v

private lemma degree_hexSilicateSheet_inl_inr {r : ℕ}
    (e : {e : Sym2 (HexCarbonVertex r) // e ∈ (hexCarbonNanosheet r).edgeSet}) :
    (hexSilicateSheet r).degree (.inl (.inr e)) = 2 :=
  degree_attachPendants_oneSubdivision_inl_inr (hexCarbonNanosheet r)
    (matchingLeafCount (hexCarbonMatching r)) e

private lemma degree_hexSilicateSheet_inr {r : ℕ}
    (p : Σ x : OneSubdivVertex (hexCarbonNanosheet r),
      Fin (Sum.elim (matchingLeafCount (hexCarbonMatching r)) (fun _ ↦ 0) x)) :
    (hexSilicateSheet r).degree (.inr p) = 1 :=
  degree_attachPendants_oneSubdivision_inr (hexCarbonNanosheet r)
    (matchingLeafCount (hexCarbonMatching r)) p

private lemma sym2_eq_of_two_mem {α : Type*} {a b u v : α}
    (hu : u ∈ s(a, b)) (hv : v ∈ s(a, b)) (huv : u ≠ v) : s(a, b) = s(u, v) := by
  simp only [Sym2.mem_iff] at hu hv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact (huv rfl).elim
  · rfl
  · exact Sym2.eq_swap
  · exact (huv rfl).elim

/-- For `1 ≤ r`, `hexSilicateSheet r` is a silicate sheet. -/
theorem isSilicateSheet_hexSilicateSheet {r : ℕ} (hr : 1 ≤ r) :
    IsSilicateSheet (hexSilicateSheet r) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ((v | e) | ⟨v | e, i⟩)
    · exact Or.inr (Or.inr (degree_hexSilicateSheet_inl_inl hr v))
    · exact Or.inr (Or.inl (degree_hexSilicateSheet_inl_inr e))
    · exact Or.inl (degree_hexSilicateSheet_inr ⟨.inl v, i⟩)
    · exact Fin.elim0 i
  · rintro ((u | e₁) | ⟨u | e₁, i⟩) ((v | e₂) | ⟨v | e₂, j⟩) hadj
    · rw [hexSilicateSheet_adj, matchingSubdivLeafAttach_def, attachPendants_adj_inl_inl] at hadj
      exact absurd hadj oneSubdivision_adj_inl_inl
    · exact Or.inl ⟨degree_hexSilicateSheet_inl_inl hr u,
        by rw [degree_hexSilicateSheet_inl_inr e₂]; decide⟩
    · exact Or.inl ⟨degree_hexSilicateSheet_inl_inl hr u,
        by rw [degree_hexSilicateSheet_inr _]; decide⟩
    · exact Fin.elim0 j
    · exact Or.inr ⟨by rw [degree_hexSilicateSheet_inl_inr e₁]; decide,
        degree_hexSilicateSheet_inl_inl hr v⟩
    · rw [hexSilicateSheet_adj, matchingSubdivLeafAttach_def, attachPendants_adj_inl_inl] at hadj
      exact absurd hadj oneSubdivision_adj_inr_inr
    · rw [hexSilicateSheet_adj, matchingSubdivLeafAttach_def] at hadj
      simp at hadj
    · exact Fin.elim0 j
    · exact Or.inr ⟨by rw [degree_hexSilicateSheet_inr _]; decide,
        degree_hexSilicateSheet_inl_inl hr v⟩
    · rw [hexSilicateSheet_adj, matchingSubdivLeafAttach_def] at hadj
      simp at hadj
    · rw [hexSilicateSheet_adj, matchingSubdivLeafAttach_def] at hadj
      simp at hadj
    · exact Fin.elim0 j
    · exact Fin.elim0 i
    · exact Fin.elim0 i
    · exact Fin.elim0 i
    · exact Fin.elim0 i
  · rintro ((v | e) | ⟨v | e, i⟩) hdeg
    · let i₀ : Fin (Sum.elim (matchingLeafCount (hexCarbonMatching r))
          (fun _ : (hexCarbonNanosheet r).edgeSet ↦ 0) (.inl v)) :=
        ⟨0, one_le_matchingLeafCount (hexCarbonMatching r) v⟩
      refine ⟨.inr ⟨.inl v, i₀⟩, ?_, degree_hexSilicateSheet_inr ⟨.inl v, i₀⟩⟩
      rw [hexSilicateSheet_adj, matchingSubdivLeafAttach_def]
      exact (attachPendants_adj_inl_inr _ _ _ _).mpr rfl
    · rw [degree_hexSilicateSheet_inl_inr] at hdeg; omega
    · rw [degree_hexSilicateSheet_inr] at hdeg; omega
    · exact Fin.elim0 i
  · rintro ((u₁ | e₁) | ⟨u₁ | e₁, i⟩) ((u₂ | e₂) | ⟨u₂ | e₂, j⟩) ho₁ ho₂ hnb
    · rw [degree_hexSilicateSheet_inl_inl hr u₁] at ho₁; omega
    · rw [degree_hexSilicateSheet_inl_inl hr u₁] at ho₁; omega
    · rw [degree_hexSilicateSheet_inl_inl hr u₁] at ho₁; omega
    · exact Fin.elim0 j
    · rw [degree_hexSilicateSheet_inl_inl hr u₂] at ho₂; omega
    · rcases e₁ with ⟨e₁, he₁⟩; rcases e₂ with ⟨e₂, he₂⟩
      induction e₁ using Sym2.ind with | _ a b =>
      have hab : (hexCarbonNanosheet r).Adj a b := (hexCarbonNanosheet r).mem_edgeSet.mp he₁
      have ha₁ : .inl (.inl a) ∈
          (hexSilicateSheet r).neighborFinset (.inl (.inr ⟨s(a, b), he₁⟩)) := by
        rw [mem_neighborFinset, hexSilicateSheet_adj, matchingSubdivLeafAttach_def,
          attachPendants_adj_inl_inl, oneSubdivision_adj_inr_inl]
        exact Sym2.mem_mk_left a b
      have hb₁ : .inl (.inl b) ∈
          (hexSilicateSheet r).neighborFinset (.inl (.inr ⟨s(a, b), he₁⟩)) := by
        rw [mem_neighborFinset, hexSilicateSheet_adj, matchingSubdivLeafAttach_def,
          attachPendants_adj_inl_inl, oneSubdivision_adj_inr_inl]
        exact Sym2.mem_mk_right a b
      rw [hnb, mem_neighborFinset, hexSilicateSheet_adj, matchingSubdivLeafAttach_def,
        attachPendants_adj_inl_inl, oneSubdivision_adj_inr_inl] at ha₁ hb₁
      induction e₂ using Sym2.ind with | _ c d =>
      have heq : s(c, d) = s(a, b) := sym2_eq_of_two_mem ha₁ hb₁ hab.ne
      exact congrArg (Sum.inl ∘ Sum.inr) (Subtype.ext heq.symm)
    · rw [degree_hexSilicateSheet_inr] at ho₂; omega
    · exact Fin.elim0 j
    · rw [degree_hexSilicateSheet_inr] at ho₁; omega
    · rw [degree_hexSilicateSheet_inr] at ho₁; omega
    · rw [degree_hexSilicateSheet_inr] at ho₁; omega
    · rw [degree_hexSilicateSheet_inr] at ho₁; omega
    · exact Fin.elim0 i
    · exact Fin.elim0 i
    · exact Fin.elim0 i
    · exact Fin.elim0 i

private def attachPendantsDeletePendantsIso {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj] (count : W → ℕ)
    (hdeg : ∀ w : W, B.degree w + count w ≠ 1) :
    (B.attachPendants count).deletePendants ≃g B where
  toFun
    | ⟨Sum.inl w, _⟩ => w
    | ⟨Sum.inr p, hp⟩ =>
      absurd (isPendant_attachPendants_inr B count p) (mem_nonPendantSet_iff.mp hp)
  invFun w := ⟨Sum.inl w, mem_nonPendantSet_iff.mpr fun hpend ↦ by
    rw [isPendant_iff, degree_attachPendants_inl] at hpend
    exact hdeg w hpend⟩
  left_inv := by
    rintro ⟨w | p, hw⟩
    · rfl
    · exact absurd (isPendant_attachPendants_inr B count p) (mem_nonPendantSet_iff.mp hw)
  right_inv _ := rfl
  map_rel_iff' := by
    rintro ⟨u | p, hu⟩ ⟨v | q, hv⟩
    · rfl
    · exact absurd (isPendant_attachPendants_inr B count q) (mem_nonPendantSet_iff.mp hv)
    · exact absurd (isPendant_attachPendants_inr B count p) (mem_nonPendantSet_iff.mp hu)
    · exact absurd (isPendant_attachPendants_inr B count p) (mem_nonPendantSet_iff.mp hu)

/-- For `1 ≤ r`, `hexSilicateSheet r` is an `r`-layer hexagonal silicate sheet. -/
theorem isHexagonalSilicateSheet_hexSilicateSheet {r : ℕ} (hr : 1 ≤ r) :
    IsHexagonalSilicateSheet r (hexSilicateSheet r) := by
  classical
  refine ⟨isSilicateSheet_hexSilicateSheet hr, ?_⟩
  have hne2 : ∀ v : HexCarbonVertex r,
      (hexCarbonNanosheet r).degree v + matchingLeafCount (hexCarbonMatching r) v ≠ 2 :=
    fun v ↦ by rw [degree_add_matchingLeafCount_hexCarbonMatching hr v]; decide
  have hne1 : ∀ v : HexCarbonVertex r,
      (hexCarbonNanosheet r).degree v + matchingLeafCount (hexCarbonMatching r) v ≠ 1 :=
    fun v ↦ by rw [degree_add_matchingLeafCount_hexCarbonMatching hr v]; decide
  let isoSmooth : (hexSilicateSheet r).smoothDegTwo ≃g
      (hexCarbonNanosheet r).attachPendants (matchingLeafCount (hexCarbonMatching r)) :=
    smoothDegTwoAttachPendantsOneSubdivisionIso (hexCarbonNanosheet r)
      (matchingLeafCount (hexCarbonMatching r)) hne2
  let isoCore : ((hexSilicateSheet r).smoothDegTwo).deletePendants ≃g hexCarbonNanosheet r :=
    (deletePendantsCongr isoSmooth).trans
      (attachPendantsDeletePendantsIso (hexCarbonNanosheet r)
        (matchingLeafCount (hexCarbonMatching r)) hne1)
  exact ⟨isoCore⟩

/-- Exact vertex cardinality of the canonical `r`-layer hexagonal silicate sheet (`1 ≤ r`):
`|V(hexSilicateSheet r)| = 21 * r ^ 2 + 3 * r`. -/
theorem card_hexSilicateVertex {r : ℕ} (hr : 1 ≤ r) :
    Fintype.card (HexSilicateVertex r) = 21 * r ^ 2 + 3 * r := by
  simp only [HexSilicateVertex, Fintype.card_sum, Fintype.card_sigma,
    Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.card_fin, Finset.sum_const_zero,
    add_zero, card_hexCarbonVertex]
  have hedge : ∀ (inst : Fintype { e // e ∈ (hexCarbonNanosheet r).edgeSet }),
      @Fintype.card _ inst = 9 * r ^ 2 - 3 * r := fun inst ↦ by
    rw [← card_edgeFinset_hexCarbonNanosheet hr, ← Fintype.card_coe]
    exact @Fintype.card_congr _ _ inst _
      (Equiv.subtypeEquivRight fun e ↦
        (@mem_edgeFinset _ (hexCarbonNanosheet r) e (hexCarbonNanosheet r).fintypeEdgeSet).symm)
  rw [hedge _]
  have hleaves : ∑ v : HexCarbonVertex r, matchingLeafCount (hexCarbonMatching r) v =
      6 * r ^ 2 + 6 * r := by
    have hsplit : ∑ v : HexCarbonVertex r, matchingLeafCount (hexCarbonMatching r) v =
        ∑ v : HexCarbonVertex r, if v ∈ edgeMatchingVerts (hexCarbonMatching r) then 1 else 2 := by
      refine Finset.sum_congr rfl fun v _ ↦ matchingLeafCount_def _ v
    rw [hsplit, Finset.sum_ite]
    have h1 : Finset.univ.filter (· ∈ edgeMatchingVerts (hexCarbonMatching r)) =
        edgeMatchingVerts (hexCarbonMatching r) := by ext v; simp
    have h2 : Finset.univ.filter (· ∉ edgeMatchingVerts (hexCarbonMatching r)) =
        Finset.univ \ edgeMatchingVerts (hexCarbonMatching r) := by ext v; simp
    rw [h1, h2, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      card_hexCarbonVertex, (isMatchingSet_hexCarbonMatching hr).card_edgeMatchingVerts,
      card_hexCarbonMatching hr]
    have hr2 : r ≤ r ^ 2 := by nlinarith
    have hmul : 3 * (r ^ 2 - r) = 3 * r ^ 2 - 3 * r := Nat.mul_sub_left_distrib 3 (r ^ 2) r
    omega
  rw [hleaves]
  have hr2 : r ≤ r ^ 2 := by nlinarith
  omega

end SilicateDefinitions

/-! ### 2. Structure Theory and Exact Reconstruction of `r`-Layer Hexagonal Silicate Sheets -/

section SilicateReconstruction

private lemma silicate_deg_two_indep {V : Type*} [Fintype V] {H : SimpleGraph V}
    [DecidableRel H.Adj] (hSi : IsSilicateSheet H) ⦃x y : V⦄
    (hxy : H.Adj x y) (hx : H.degree x = 2) : H.degree y ≠ 2 := by
  rcases hSi.2.1 hxy with ⟨h4, _⟩ | ⟨_, h4⟩
  · omega
  · omega

private lemma silicate_deg_two_neighbors {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (hSi : IsSilicateSheet H) {o : V}
    (ho : H.degree o = 2) :
    ∃ u v : V, u ≠ v ∧ H.neighborFinset o = {u, v} ∧ H.degree u = 4 ∧ H.degree v = 4 := by
  have hcard : (H.neighborFinset o).card = 2 := by rw [card_neighborFinset_eq_degree, ho]
  obtain ⟨u, v, huv, hset⟩ := Finset.card_eq_two.mp hcard
  have hou : H.Adj o u := (mem_neighborFinset H o u).mp (hset ▸ Finset.mem_insert_self u {v})
  have hov : H.Adj o v :=
    (mem_neighborFinset H o v).mp (hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
  have hdu : H.degree u = 4 := by
    rcases hSi.2.1 hou with ⟨h4, _⟩ | ⟨_, h4⟩
    · omega
    · exact h4
  have hdv : H.degree v = 4 := by
    rcases hSi.2.1 hov with ⟨h4, _⟩ | ⟨_, h4⟩
    · omega
    · exact h4
  exact ⟨u, v, huv, hset, hdu, hdv⟩

private lemma silicate_deg_one_unique_neighbor {V : Type*} [Fintype V] {H : SimpleGraph V}
    [DecidableRel H.Adj] (hSi : IsSilicateSheet H) {p : V} (hp : H.degree p = 1) :
    ∃! u : V, H.Adj p u ∧ H.degree u = 4 := by
  have hpend : H.IsPendant p := isPendant_iff.mpr hp
  obtain ⟨u, hpu, huniq⟩ := hpend.existsUnique_adj
  have hdu : H.degree u = 4 := by
    rcases hSi.2.1 hpu with ⟨h4, _⟩ | ⟨_, h4⟩
    · omega
    · exact h4
  exact ⟨u, ⟨hpu, hdu⟩, fun w ⟨hpw, _⟩ ↦ huniq w hpw⟩

private lemma silicate_smoothDegTwo_degree_one {V : Type*} [Fintype V] {H : SimpleGraph V}
    [DecidableRel H.Adj] (hSi : IsSilicateSheet H) {p : V} (hp : H.degree p = 1)
    (hp2 : H.degree p ≠ 2) :
    (H.smoothDegTwo).degree ⟨p, hp2⟩ = 1 := by
  classical
  obtain ⟨u, ⟨hpu, hdu⟩, _⟩ := silicate_deg_one_unique_neighbor hSi hp
  have hu2 : H.degree u ≠ 2 := by omega
  have hnf : (H.smoothDegTwo).neighborFinset ⟨p, hp2⟩ = {⟨u, hu2⟩} := by
    ext ⟨z, hz2⟩
    rw [mem_neighborFinset, smoothDegTwo_adj_of_indep (silicate_deg_two_indep hSi),
      Finset.mem_singleton, Subtype.ext_iff]
    constructor
    · rintro ⟨hne, hpz | ⟨o, ho2, hpo, _⟩⟩
      · have hdz : H.degree z = 4 := by
          rcases hSi.2.1 hpz with ⟨h4, _⟩ | ⟨_, h4⟩
          · dsimp only at h4; omega
          · exact h4
        exact (silicate_deg_one_unique_neighbor hSi hp).unique ⟨hpz, hdz⟩ ⟨hpu, hdu⟩
      · have : H.degree o = 4 := by
          rcases hSi.2.1 hpo with ⟨h4, _⟩ | ⟨_, h4⟩
          · dsimp only at h4; omega
          · exact h4
        omega
    · rintro rfl
      exact ⟨fun h ↦ hpu.ne (congrArg Subtype.val h), Or.inl hpu⟩
  rw [← card_neighborFinset_eq_degree, hnf, Finset.card_singleton]

private lemma silicate_smoothDegTwo_degree_four {V : Type*} [Fintype V] {H : SimpleGraph V}
    [DecidableRel H.Adj] (hSi : IsSilicateSheet H) {u : V} (hu : H.degree u = 4)
    (hu2 : H.degree u ≠ 2) :
    (H.smoothDegTwo).degree ⟨u, hu2⟩ = 4 := by
  classical
  have hex : ∀ x ∈ H.neighborFinset u, ∃ z : {z : V // H.degree z ≠ 2},
      (H.degree x = 1 ∧ z.1 = x) ∨
        (H.degree x = 2 ∧ H.Adj x z.1 ∧ H.degree z.1 = 4 ∧ z.1 ≠ u ∧
          H.neighborFinset x = {u, z.1}) := by
    intro x hx
    have hux : H.Adj u x := (mem_neighborFinset H u x).mp hx
    rcases hSi.1 x with hx1 | hx2 | hx4
    · exact ⟨⟨x, by omega⟩, Or.inl ⟨hx1, rfl⟩⟩
    · obtain ⟨w, v, hwv, hset, hdw, hdv⟩ := silicate_deg_two_neighbors hSi hx2
      have humem : u ∈ H.neighborFinset x := (mem_neighborFinset H x u).mpr hux.symm
      rw [hset, Finset.mem_insert, Finset.mem_singleton] at humem
      rcases humem with rfl | rfl
      · have hxv : H.Adj x v := (mem_neighborFinset H x v).mp
          (hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
        exact ⟨⟨v, by omega⟩, Or.inr ⟨hx2, hxv, hdv, hwv.symm, hset⟩⟩
      · have hxw : H.Adj x w := (mem_neighborFinset H x w).mp
          (hset ▸ Finset.mem_insert_self w {u})
        exact ⟨⟨w, by omega⟩, Or.inr ⟨hx2, hxw, hdw, hwv, by rw [hset, Finset.pair_comm]⟩⟩
    · rcases hSi.2.1 hux with ⟨_, hn⟩ | ⟨hn, _⟩ <;> omega
  let f : (x : V) → x ∈ H.neighborFinset u → {z : V // H.degree z ≠ 2} :=
    fun x hx ↦ (hex x hx).choose
  have hf_spec_deg1 : ∀ (x : V) (hx : x ∈ H.neighborFinset u) (hx1 : H.degree x = 1),
      f x hx = ⟨x, by omega⟩ := by
    intro x hx hx1
    rcases (hex x hx).choose_spec with ⟨_, hval⟩ | ⟨hx2, _⟩
    · exact Subtype.ext hval
    · omega
  have hf_spec_deg2 : ∀ (x : V) (hx : x ∈ H.neighborFinset u) (hx2 : H.degree x = 2),
      H.Adj x (f x hx).1 ∧ H.degree (f x hx).1 = 4 ∧ (f x hx).1 ≠ u ∧
        H.neighborFinset x = {u, (f x hx).1} := by
    intro x hx hx2
    rcases (hex x hx).choose_spec with ⟨hx1, _⟩ | ⟨_, hrest⟩
    · omega
    · exact hrest
  rw [← card_neighborFinset_eq_degree, ← hu, ← card_neighborFinset_eq_degree]
  symm
  refine Finset.card_bij f ?_ ?_ ?_
  · intro x hx
    rw [mem_neighborFinset, smoothDegTwo_adj_of_indep (silicate_deg_two_indep hSi)]
    have hux : H.Adj u x := (mem_neighborFinset H u x).mp hx
    rcases hSi.1 x with hx1 | hx2 | hx4
    · rw [hf_spec_deg1 x hx hx1]
      exact ⟨fun h ↦ hux.ne (congrArg Subtype.val h), Or.inl hux⟩
    · obtain ⟨hxf, _, hfne, _⟩ := hf_spec_deg2 x hx hx2
      exact ⟨fun h ↦ hfne (congrArg Subtype.val h).symm, Or.inr ⟨x, hx2, hux, hxf⟩⟩
    · rcases hSi.2.1 hux with ⟨_, hxne⟩ | ⟨hune, _⟩ <;> omega
  · intro x₁ hx₁ x₂ hx₂ hfeq
    by_cases h1 : H.degree x₁ = 1 <;> by_cases h2 : H.degree x₂ = 1
    · rw [hf_spec_deg1 x₁ hx₁ h1, hf_spec_deg1 x₂ hx₂ h2] at hfeq
      exact Subtype.mk.inj hfeq
    · have hx₂_2 : H.degree x₂ = 2 := by
        rcases hSi.1 x₂ with a | a | a
        · exact absurd a h2
        · exact a
        · rcases hSi.2.1 ((mem_neighborFinset H u x₂).mp hx₂) with ⟨_, hn⟩ | ⟨hn, _⟩ <;> omega
      rw [hf_spec_deg1 x₁ hx₁ h1] at hfeq
      have hdeg := (hf_spec_deg2 x₂ hx₂ hx₂_2).2.1
      have hval : x₁ = (f x₂ hx₂).1 := congrArg Subtype.val hfeq
      rw [← hval] at hdeg
      omega
    · have hx₁_2 : H.degree x₁ = 2 := by
        rcases hSi.1 x₁ with a | a | a
        · exact absurd a h1
        · exact a
        · rcases hSi.2.1 ((mem_neighborFinset H u x₁).mp hx₁) with ⟨_, hn⟩ | ⟨hn, _⟩ <;> omega
      rw [hf_spec_deg1 x₂ hx₂ h2] at hfeq
      have hdeg := (hf_spec_deg2 x₁ hx₁ hx₁_2).2.1
      have hval : (f x₁ hx₁).1 = x₂ := congrArg Subtype.val hfeq
      rw [hval] at hdeg
      omega
    · have hx₁_2 : H.degree x₁ = 2 := by
        rcases hSi.1 x₁ with a | a | a
        · exact absurd a h1
        · exact a
        · rcases hSi.2.1 ((mem_neighborFinset H u x₁).mp hx₁) with ⟨_, hn⟩ | ⟨hn, _⟩ <;> omega
      have hx₂_2 : H.degree x₂ = 2 := by
        rcases hSi.1 x₂ with a | a | a
        · exact absurd a h2
        · exact a
        · rcases hSi.2.1 ((mem_neighborFinset H u x₂).mp hx₂) with ⟨_, hn⟩ | ⟨hn, _⟩ <;> omega
      have hs₁ := (hf_spec_deg2 x₁ hx₁ hx₁_2).2.2.2
      have hs₂ := (hf_spec_deg2 x₂ hx₂ hx₂_2).2.2.2
      have hval : (f x₁ hx₁).1 = (f x₂ hx₂).1 := congrArg Subtype.val hfeq
      exact hSi.2.2.2 hx₁_2 hx₂_2 (hs₁.trans (hval ▸ hs₂.symm))
  · rintro ⟨z, hz2⟩ hz
    rw [mem_neighborFinset, smoothDegTwo_adj_of_indep (silicate_deg_two_indep hSi)] at hz
    rcases hz with ⟨hne, huz | ⟨o, ho2, huo, hoz⟩⟩
    · have hz1 : H.degree z = 1 := by
        rcases hSi.1 z with a | a | a
        · exact a
        · exact absurd a hz2
        · rcases hSi.2.1 huz with ⟨_, hn⟩ | ⟨hn, _⟩
          · dsimp only at hn; omega
          · dsimp only at hn; omega
      have hzu : z ∈ H.neighborFinset u := (mem_neighborFinset H u z).mpr huz
      exact ⟨z, hzu, hf_spec_deg1 z hzu hz1⟩
    · have hou : o ∈ H.neighborFinset u := (mem_neighborFinset H u o).mpr huo
      have hspec := hf_spec_deg2 o hou ho2
      have hzm : z ∈ H.neighborFinset o := (mem_neighborFinset H o z).mpr hoz
      rw [hspec.2.2.2, Finset.mem_insert, Finset.mem_singleton] at hzm
      have hzu : z ≠ u := fun h ↦ hne (Subtype.ext h.symm)
      have hz_eq : (f o hou).1 = z := (hzm.resolve_left hzu).symm
      exact ⟨o, hou, Subtype.ext hz_eq⟩

private lemma silicate_mem_nonPendantSet_iff {V : Type*} [Fintype V] {H : SimpleGraph V}
    [DecidableRel H.Adj] (hSi : IsSilicateSheet H) (v : {w : V // H.degree w ≠ 2}) :
    v ∈ (H.smoothDegTwo).nonPendantSet ↔ H.degree v.1 = 4 := by
  classical
  rw [mem_nonPendantSet_iff, isPendant_iff]
  rcases hSi.1 v.1 with h1 | h2 | h4
  · rw [silicate_smoothDegTwo_degree_one hSi h1 v.2]; omega
  · exact absurd h2 v.2
  · rw [silicate_smoothDegTwo_degree_four hSi h4 v.2]; omega

/-- For any `r`-layer hexagonal silicate sheet `H` (`1 ≤ r`), `H.smoothDegTwo` is canonically
isomorphic to `matchingLeafAttach (hexCarbonNanosheet r) (hexCarbonMatching r)`. -/
theorem smoothDegTwo_iso_matchingLeafAttach {V : Type*} [Fintype V] {r : ℕ} (hr : 1 ≤ r)
    {H : SimpleGraph V} [DecidableRel H.Adj] (hH : IsHexagonalSilicateSheet r H) :
    Nonempty
      (H.smoothDegTwo ≃g matchingLeafAttach (hexCarbonNanosheet r) (hexCarbonMatching r)) := by
  classical
  rcases hH with ⟨hSi, ⟨e₀⟩⟩
  have hConn_del : (H.smoothDegTwo).deletePendants.Connected :=
    e₀.symm.connected_iff.mp (connected_hexCarbonNanosheet hr)
  have hConn : (H.smoothDegTwo).Connected := by
    have hv₀ : Nonempty (H.smoothDegTwo).nonPendantSet := by
      have : Nonempty (HexCarbonVertex r) := (connected_hexCarbonNanosheet hr).nonempty
      exact ⟨e₀.symm this.some⟩
    have hreach_np : ∀ a : {v : V // H.degree v ≠ 2},
        ∃ b ∈ (H.smoothDegTwo).nonPendantSet, (H.smoothDegTwo).Reachable a b := fun a ↦ by
      by_cases ha : a ∈ (H.smoothDegTwo).nonPendantSet
      · exact ⟨a, ha, Reachable.refl a⟩
      · have hdeg1 : H.degree a.1 = 1 := by
          have ha4 : H.degree a.1 ≠ 4 := fun h4 ↦
            ha ((silicate_mem_nonPendantSet_iff hSi a).mpr h4)
          rcases hSi.1 a.1 with h1 | h2 | h4
          · exact h1
          · exact absurd h2 a.2
          · exact absurd h4 ha4
        obtain ⟨u, ⟨hau, hdu⟩, _⟩ := silicate_deg_one_unique_neighbor hSi hdeg1
        have hu2 : H.degree u ≠ 2 := by omega
        have hadj : (H.smoothDegTwo).Adj a ⟨u, hu2⟩ :=
          (smoothDegTwo_adj_of_indep (silicate_deg_two_indep hSi)).mpr
            ⟨fun h ↦ hau.ne (congrArg Subtype.val h), Or.inl hau⟩
        exact ⟨⟨u, hu2⟩, (silicate_mem_nonPendantSet_iff hSi ⟨u, hu2⟩).mpr hdu, hadj.reachable⟩
    have hinc : ∀ ⦃x y : (H.smoothDegTwo).nonPendantSet⦄,
        (H.smoothDegTwo).deletePendants.Reachable x y →
          (H.smoothDegTwo).Reachable x.1 y.1 := fun x y hxy ↦
      hxy.map (Embedding.induce (H.smoothDegTwo).nonPendantSet).toHom
    have : Nonempty {v : V // H.degree v ≠ 2} := ⟨hv₀.some.1⟩
    refine ⟨fun a b ↦ ?_⟩
    obtain ⟨a', ha', hra⟩ := hreach_np a
    obtain ⟨b', hb', hrb⟩ := hreach_np b
    exact hra.trans ((hinc (hConn_del ⟨a', ha'⟩ ⟨b', hb'⟩)).trans hrb.symm)
  have hCyc : ¬ (H.smoothDegTwo).IsAcyclic := by
    intro hacyc
    have hemb : hexCarbonNanosheet r ↪g H.smoothDegTwo :=
      (Embedding.induce (H.smoothDegTwo).nonPendantSet).comp e₀.symm.toEmbedding
    have : (hexCarbonNanosheet r).IsAcyclic := fun _ c hc ↦
      hacyc _ (hc.map (f := hemb.toHom) hemb.injective)
    exact not_isAcyclic_hexCarbonNanosheet hr this
  obtain ⟨isoDel⟩ := exists_iso_attachPendants_deletePendants hConn hCyc
  have hcnt : ∀ v : (H.smoothDegTwo).nonPendantSet,
      (H.smoothDegTwo).degree v.1 - (H.smoothDegTwo).deletePendants.degree v =
        matchingLeafCount (hexCarbonMatching r) (e₀ v) := fun v ↦ by
    have hv4 := (silicate_mem_nonPendantSet_iff hSi v).mp v.2
    have hdeg_eq : (H.smoothDegTwo).deletePendants.degree v =
        (hexCarbonNanosheet r).degree (e₀ v) := by
      rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun w _ ↦ e₀ w) ?_ ?_ ?_
      · intro w hw
        rw [mem_neighborFinset] at hw ⊢
        exact e₀.map_rel_iff.mpr hw
      · intro w₁ _ w₂ _ h
        exact e₀.injective h
      · intro y hy
        rw [mem_neighborFinset] at hy
        refine ⟨e₀.symm y, (mem_neighborFinset _ _ _).mpr ?_, e₀.apply_symm_apply y⟩
        have hy' : (hexCarbonNanosheet r).Adj (e₀ v) y := hy
        rw [← e₀.symm.map_rel_iff, e₀.symm_apply_apply] at hy'
        exact hy'
    rw [silicate_smoothDegTwo_degree_four hSi hv4 v.1.2, hdeg_eq]
    have h4 := degree_add_matchingLeafCount_hexCarbonMatching hr (e₀ v)
    omega
  exact ⟨isoDel.trans (attachPendantsCongr e₀ hcnt)⟩

private noncomputable def silicateDegFourEquiv {V : Type*} [Fintype V] {r : ℕ} {H : SimpleGraph V}
    [DecidableRel H.Adj] (hSi : IsSilicateSheet H)
    (e₀ : (H.smoothDegTwo).deletePendants ≃g hexCarbonNanosheet r) :
    {v : V // H.degree v = 4} ≃ HexCarbonVertex r where
  toFun v := e₀ ⟨⟨v.1, by have := v.2; omega⟩,
    (silicate_mem_nonPendantSet_iff hSi _).mpr v.2⟩
  invFun x := ⟨(e₀.symm x).1.1,
    (silicate_mem_nonPendantSet_iff hSi _).mp (e₀.symm x).2⟩
  left_inv v := Subtype.ext
    (congrArg (fun z : (H.smoothDegTwo).nonPendantSet ↦ z.1.1) (e₀.symm_apply_apply _))
  right_inv x := e₀.apply_symm_apply x

private lemma silicateDegFourEquiv_adj {V : Type*} [Fintype V] {r : ℕ} {H : SimpleGraph V}
    [DecidableRel H.Adj] (hSi : IsSilicateSheet H)
    (e₀ : (H.smoothDegTwo).deletePendants ≃g hexCarbonNanosheet r)
    (u v : {v : V // H.degree v = 4}) :
    (hexCarbonNanosheet r).Adj (silicateDegFourEquiv hSi e₀ u) (silicateDegFourEquiv hSi e₀ v) ↔
      u ≠ v ∧ ∃ o : V, H.degree o = 2 ∧ H.Adj u.1 o ∧ H.Adj o v.1 := by
  classical
  have he := e₀.symm.map_rel_iff
    (a := silicateDegFourEquiv hSi e₀ u) (b := silicateDegFourEquiv hSi e₀ v)
  have hu_eq : e₀.symm (silicateDegFourEquiv hSi e₀ u) = ⟨⟨u.1, by have := u.2; omega⟩,
      (silicate_mem_nonPendantSet_iff hSi _).mpr u.2⟩ := by
    dsimp [silicateDegFourEquiv]; rw [e₀.symm_apply_apply]
  have hv_eq : e₀.symm (silicateDegFourEquiv hSi e₀ v) = ⟨⟨v.1, by have := v.2; omega⟩,
      (silicate_mem_nonPendantSet_iff hSi _).mpr v.2⟩ := by
    dsimp [silicateDegFourEquiv]; rw [e₀.symm_apply_apply]
  rw [← he, hu_eq, hv_eq, deletePendants_adj,
    smoothDegTwo_adj_of_indep (silicate_deg_two_indep hSi)]
  refine and_congr
    ⟨fun h huv ↦ h (by cases huv; rfl),
      fun h huv ↦ h (by
        dsimp only at huv
        exact Subtype.ext (congrArg (Subtype.val : {x : V // H.degree x ≠ 2} → V) huv))⟩
    ⟨?_, Or.inr⟩
  rintro (huv | h)
  · exfalso; rcases hSi.2.1 huv with ⟨_, hn⟩ | ⟨hn, _⟩
    · exact hn v.2
    · exact hn u.2
  · exact h

private noncomputable def silicateEdgeOfDegTwoFun {V : Type*} [Fintype V] [DecidableEq V]
    {r : ℕ} {H : SimpleGraph V} [DecidableRel H.Adj] (hSi : IsSilicateSheet H)
    (e₀ : (H.smoothDegTwo).deletePendants ≃g hexCarbonNanosheet r)
    (o : {o : V // H.degree o = 2}) :
    {e : Sym2 (HexCarbonVertex r) // e ∈ (hexCarbonNanosheet r).edgeSet} :=
  let u := (silicate_deg_two_neighbors hSi o.2).choose
  let v := (silicate_deg_two_neighbors hSi o.2).choose_spec.choose
  have hsp := (silicate_deg_two_neighbors hSi o.2).choose_spec.choose_spec
  have huv : u ≠ v := hsp.1
  have hset : H.neighborFinset o.1 = {u, v} := hsp.2.1
  have hou : H.Adj u o.1 := ((mem_neighborFinset H o.1 u).mp
    (hset ▸ Finset.mem_insert_self u {v})).symm
  have hov : H.Adj o.1 v := (mem_neighborFinset H o.1 v).mp
    (hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
  have hadj : (hexCarbonNanosheet r).Adj
      (silicateDegFourEquiv hSi e₀ ⟨u, hsp.2.2.1⟩)
      (silicateDegFourEquiv hSi e₀ ⟨v, hsp.2.2.2⟩) :=
    (silicateDegFourEquiv_adj hSi e₀ _ _).mpr
      ⟨fun h ↦ huv (congrArg Subtype.val h), o.1, o.2, hou, hov⟩
  ⟨s(silicateDegFourEquiv hSi e₀ ⟨u, hsp.2.2.1⟩, silicateDegFourEquiv hSi e₀ ⟨v, hsp.2.2.2⟩),
    (hexCarbonNanosheet r).mem_edgeSet.mpr hadj⟩

private noncomputable def silicatePendParent {V : Type*} [Fintype V] {H : SimpleGraph V}
    [DecidableRel H.Adj] (hSi : IsSilicateSheet H) (p : V) (hp : H.degree p = 1) :
    {v : V // H.degree v = 4} :=
  let u := (silicate_deg_one_unique_neighbor hSi hp).choose
  ⟨u, (silicate_deg_one_unique_neighbor hSi hp).choose_spec.1.2⟩

private noncomputable def silicatePendFiberElem {V : Type*} [Fintype V] {r : ℕ}
    {H : SimpleGraph V} [DecidableRel H.Adj]
    (σ : {v : V // H.degree v = 4} ≃ HexCarbonVertex r)
    (c : HexCarbonVertex r → ℕ) (hc_eq : c = matchingLeafCount (hexCarbonMatching r))
    (pendFibEquiv : (u : {v : V // H.degree v = 4}) →
      {p : V // H.degree p = 1 ∧ H.Adj u.1 p} ≃ Fin (c (σ u)))
    (x : HexCarbonVertex r) (i : Fin (matchingLeafCount (hexCarbonMatching r) x)) :
    {p : V // H.degree p = 1 ∧ H.Adj (σ.symm x).1 p} :=
  let i₀ : Fin (c x) := Fin.cast (congrFun hc_eq x).symm i
  let i₁ : Fin (c (σ (σ.symm x))) := Fin.cast (congrArg c (σ.apply_symm_apply x).symm) i₀
  (pendFibEquiv (σ.symm x)).symm i₁

private noncomputable def silicateInvFun {V : Type*} [Fintype V] {r : ℕ} {H : SimpleGraph V}
    [DecidableRel H.Adj]
    (σ : {v : V // H.degree v = 4} ≃ HexCarbonVertex r)
    (edgeOfDegTwo : {o : V // H.degree o = 2} ≃
      {e : Sym2 (HexCarbonVertex r) // e ∈ (hexCarbonNanosheet r).edgeSet})
    (c : HexCarbonVertex r → ℕ) (hc_eq : c = matchingLeafCount (hexCarbonMatching r))
    (pendFibEquiv : (u : {v : V // H.degree v = 4}) →
      {p : V // H.degree p = 1 ∧ H.Adj u.1 p} ≃ Fin (c (σ u))) :
    HexSilicateVertex r → V
  | .inl (.inl x) => (σ.symm x).1
  | .inl (.inr e) => (edgeOfDegTwo.symm e).1
  | .inr ⟨.inl x, i⟩ => (silicatePendFiberElem σ c hc_eq pendFibEquiv x i).1
  | .inr ⟨.inr _, i⟩ => Fin.elim0 i

private noncomputable def silicateToFun {V : Type*} [Fintype V] {r : ℕ} {H : SimpleGraph V}
    [DecidableRel H.Adj] (hSi : IsSilicateSheet H)
    (σ : {v : V // H.degree v = 4} ≃ HexCarbonVertex r)
    (edgeOfDegTwo : {o : V // H.degree o = 2} ≃
      {e : Sym2 (HexCarbonVertex r) // e ∈ (hexCarbonNanosheet r).edgeSet})
    (c : HexCarbonVertex r → ℕ) (hc_eq : c = matchingLeafCount (hexCarbonMatching r))
    (pendFibEquiv : (u : {v : V // H.degree v = 4}) →
      {p : V // H.degree p = 1 ∧ H.Adj u.1 p} ≃ Fin (c (σ u)))
    (v : V) : HexSilicateVertex r :=
  if hv4 : H.degree v = 4 then .inl (.inl (σ ⟨v, hv4⟩))
  else if hv2 : H.degree v = 2 then .inl (.inr (edgeOfDegTwo ⟨v, hv2⟩))
  else
    have hv1 : H.degree v = 1 := (hSi.1 v).resolve_right fun h ↦ h.elim hv2 hv4
    have hadj : H.Adj (silicatePendParent hSi v hv1).1 v :=
      ((silicate_deg_one_unique_neighbor hSi hv1).choose_spec.1.1).symm
    let u := silicatePendParent hSi v hv1
    .inr ⟨.inl (σ u),
      Fin.cast (congrFun hc_eq (σ u)) (pendFibEquiv u ⟨v, hv1, hadj⟩)⟩

private theorem silicateLeftInv {V : Type*} [Fintype V] {r : ℕ} {H : SimpleGraph V}
    [DecidableRel H.Adj] (hSi : IsSilicateSheet H)
    (σ : {v : V // H.degree v = 4} ≃ HexCarbonVertex r)
    (edgeOfDegTwo : {o : V // H.degree o = 2} ≃
      {e : Sym2 (HexCarbonVertex r) // e ∈ (hexCarbonNanosheet r).edgeSet})
    (c : HexCarbonVertex r → ℕ) (hc_eq : c = matchingLeafCount (hexCarbonMatching r))
    (pendFibEquiv : (u : {v : V // H.degree v = 4}) →
      {p : V // H.degree p = 1 ∧ H.Adj u.1 p} ≃ Fin (c (σ u)))
    (v : V) :
    silicateInvFun σ edgeOfDegTwo c hc_eq pendFibEquiv
      (silicateToFun hSi σ edgeOfDegTwo c hc_eq pendFibEquiv v) = v := by
  have hcast : ∀ {n m : ℕ} (h : n = m) (k : Fin n), HEq (Fin.cast h k) k := by
    rintro n _ rfl k; rfl
  by_cases hv4 : H.degree v = 4
  · dsimp only [silicateToFun]; rw [dite_eq_left hv4]; dsimp only [silicateInvFun]
    rw [σ.symm_apply_apply]
  · by_cases hv2 : H.degree v = 2
    · dsimp only [silicateToFun]; rw [dite_eq_right hv4, dite_eq_left hv2]
      dsimp only [silicateInvFun]; rw [edgeOfDegTwo.symm_apply_apply]
    · dsimp only [silicateToFun]; rw [dite_eq_right hv4, dite_eq_right hv2]
      dsimp only [silicateInvFun, silicatePendFiberElem]
      have hv1 : H.degree v = 1 := (hSi.1 v).resolve_right fun h ↦ h.elim hv2 hv4
      have hadj : H.Adj (silicatePendParent hSi v hv1).1 v :=
        ((silicate_deg_one_unique_neighbor hSi hv1).choose_spec.1.1).symm
      set u := silicatePendParent hSi v hv1
      let j₀ : Fin (c (σ (σ.symm (σ u)))) :=
        Fin.cast (congrArg c (σ.apply_symm_apply (σ u)).symm)
          (Fin.cast (congrFun hc_eq (σ u)).symm
            (Fin.cast (congrFun hc_eq (σ u)) (pendFibEquiv u ⟨v, hv1, hadj⟩)))
      have hstep : ∀ (w : {v : V // H.degree v = 4}) (hw : w = σ.symm (σ u))
          (j : Fin (c (σ w))),
          HEq j (pendFibEquiv u ⟨v, hv1, hadj⟩) →
            ((pendFibEquiv w).symm j).1 = v := by
        intro w hw j hj
        cases hw
        have hu : σ.symm (σ u) = u := σ.symm_apply_apply u
        revert j
        rw [hu]
        intro j hj
        obtain rfl := eq_of_heq hj
        exact congrArg Subtype.val ((pendFibEquiv u).symm_apply_apply _)
      exact hstep (σ.symm (σ u)) rfl j₀ ((hcast _ _).trans ((hcast _ _).trans (hcast _ _)))

private theorem silicateRightInv {V : Type*} [Fintype V] {r : ℕ} {H : SimpleGraph V}
    [DecidableRel H.Adj] (hSi : IsSilicateSheet H)
    (σ : {v : V // H.degree v = 4} ≃ HexCarbonVertex r)
    (edgeOfDegTwo : {o : V // H.degree o = 2} ≃
      {e : Sym2 (HexCarbonVertex r) // e ∈ (hexCarbonNanosheet r).edgeSet})
    (c : HexCarbonVertex r → ℕ) (hc_eq : c = matchingLeafCount (hexCarbonMatching r))
    (pendFibEquiv : (u : {v : V // H.degree v = 4}) →
      {p : V // H.degree p = 1 ∧ H.Adj u.1 p} ≃ Fin (c (σ u)))
    (z : HexSilicateVertex r) :
    silicateToFun hSi σ edgeOfDegTwo c hc_eq pendFibEquiv
      (silicateInvFun σ edgeOfDegTwo c hc_eq pendFibEquiv z) = z := by
  have hcast : ∀ {n m : ℕ} (h : n = m) (k : Fin n), HEq (Fin.cast h k) k := by
    rintro n _ rfl k; rfl
  rcases z with (x | e) | ⟨x | e, i⟩
  · have h4 : H.degree (σ.symm x).1 = 4 := (σ.symm x).2
    have hsub : (⟨(σ.symm x).1, h4⟩ : {v : V // H.degree v = 4}) = σ.symm x := Subtype.ext rfl
    dsimp only [silicateInvFun, silicateToFun]; rw [dite_eq_left h4, hsub, σ.apply_symm_apply]
  · have h2 : H.degree (edgeOfDegTwo.symm e).1 = 2 := (edgeOfDegTwo.symm e).2
    have h4 : H.degree (edgeOfDegTwo.symm e).1 ≠ 4 := by omega
    have hsub : (⟨(edgeOfDegTwo.symm e).1, h2⟩ : {o : V // H.degree o = 2}) =
        edgeOfDegTwo.symm e := Subtype.ext rfl
    dsimp only [silicateInvFun, silicateToFun]
    rw [dite_eq_right h4, dite_eq_left h2, hsub, edgeOfDegTwo.apply_symm_apply]
  · set i₀ : Fin (c x) := Fin.cast (congrFun hc_eq x).symm i
    set i' : Fin (c (σ (σ.symm x))) :=
      Fin.cast (congrArg c (σ.apply_symm_apply x).symm) i₀
    set y := (pendFibEquiv (σ.symm x)).symm i'
    have h1 : H.degree y.1 = 1 := y.2.1
    have h4 : H.degree y.1 ≠ 4 := by omega
    have h2 : H.degree y.1 ≠ 2 := by omega
    dsimp only [silicateInvFun, silicatePendFiberElem, silicateToFun]
    rw [dite_eq_right h4, dite_eq_right h2]
    have hpar : silicatePendParent hSi y.1 h1 = σ.symm x :=
      Subtype.ext ((silicate_deg_one_unique_neighbor hSi h1).choose_spec.2
        (σ.symm x).1 ⟨y.2.2.symm, (σ.symm x).2⟩).symm
    have hadj : H.Adj (silicatePendParent hSi y.1 h1).1 y.1 :=
      ((silicate_deg_one_unique_neighbor hSi h1).choose_spec.1.1).symm
    congr 1
    refine Sigma.ext (by dsimp only; rw [hpar, σ.apply_symm_apply]) ?_
    have hheq : ∀ (w : {v : V // H.degree v = 4}) (hw : w = σ.symm x)
        (hadj' : H.Adj w.1 y.1),
        HEq (Fin.cast (congrFun hc_eq (σ w)) (pendFibEquiv w ⟨y.1, h1, hadj'⟩)) i := by
      intro w hw hadj'
      cases hw
      have hy_eq : (⟨y.1, h1, hadj'⟩ : {p : V // H.degree p = 1 ∧ H.Adj (σ.symm x).1 p}) = y :=
        Subtype.ext rfl
      rw [hy_eq]
      have happly : pendFibEquiv (σ.symm x) y = i' :=
        (pendFibEquiv (σ.symm x)).apply_symm_apply i'
      rw [happly]
      exact ((hcast _ i').trans (hcast _ i₀)).trans (hcast _ i)
    exact hheq _ hpar hadj
  · exact Fin.elim0 i

private theorem silicateMapInv {V : Type*} [Fintype V] {r : ℕ} {H : SimpleGraph V}
    [DecidableRel H.Adj] (hSi : IsSilicateSheet H)
    (σ : {v : V // H.degree v = 4} ≃ HexCarbonVertex r)
    (edgeOfDegTwo : {o : V // H.degree o = 2} ≃
      {e : Sym2 (HexCarbonVertex r) // e ∈ (hexCarbonNanosheet r).edgeSet})
    (hmem_edgeOfDegTwo' : ∀ (e : {e : Sym2 (HexCarbonVertex r) //
        e ∈ (hexCarbonNanosheet r).edgeSet}) (u : {v : V // H.degree v = 4}),
      σ u ∈ e.1 ↔ H.Adj u.1 (edgeOfDegTwo.symm e).1)
    (c : HexCarbonVertex r → ℕ) (hc_eq : c = matchingLeafCount (hexCarbonMatching r))
    (pendFibEquiv : (u : {v : V // H.degree v = 4}) →
      {p : V // H.degree p = 1 ∧ H.Adj u.1 p} ≃ Fin (c (σ u)))
    (a b : HexSilicateVertex r) :
    H.Adj (silicateInvFun σ edgeOfDegTwo c hc_eq pendFibEquiv a)
      (silicateInvFun σ edgeOfDegTwo c hc_eq pendFibEquiv b) ↔
      (hexSilicateSheet r).Adj a b := by
  have hdeg4_ext : ∀ x y : {v : V // H.degree v = 4}, x.1 = y.1 → x = y :=
    fun _ _ h ↦ Subtype.ext h
  rcases a with (x₁ | e₁) | ⟨x₁ | e₁, i₁⟩ <;> rcases b with (x₂ | e₂) | ⟨x₂ | e₂, i₂⟩
  · rw [hexSilicateSheet_adj, matchingSubdivLeafAttach_def, attachPendants_adj_inl_inl]
    simp only [oneSubdivision_adj_inl_inl, iff_false]
    intro hadj
    rcases hSi.2.1 hadj with ⟨_, hn⟩ | ⟨hn, _⟩
    · exact hn (σ.symm x₂).2
    · exact hn (σ.symm x₁).2
  · rw [hexSilicateSheet_adj, matchingSubdivLeafAttach_def, attachPendants_adj_inl_inl,
      oneSubdivision_adj_inl_inr]
    have h1 := hmem_edgeOfDegTwo' e₂ (σ.symm x₁)
    rw [σ.apply_symm_apply] at h1
    exact h1.symm
  · rw [hexSilicateSheet_adj, matchingSubdivLeafAttach_def, attachPendants_adj_inl_inr]
    dsimp only [silicateInvFun]
    set y := silicatePendFiberElem σ c hc_eq pendFibEquiv x₂ i₂
    have hpar : H.Adj (σ.symm x₂).1 y.1 := y.2.2
    constructor
    · intro hadj
      have huniq := (silicate_deg_one_unique_neighbor hSi y.2.1).unique
        ⟨hadj.symm, (σ.symm x₁).2⟩ ⟨hpar.symm, (σ.symm x₂).2⟩
      have hsub : σ.symm x₁ = σ.symm x₂ := hdeg4_ext _ _ huniq
      have hσ : σ (σ.symm x₁) = x₂ := (congrArg σ hsub).trans (σ.apply_symm_apply x₂)
      exact congrArg Sum.inl ((σ.apply_symm_apply x₁).symm.trans hσ)
    · intro heq
      obtain rfl : x₁ = x₂ := Sum.inl.inj heq
      exact hpar
  · exact Fin.elim0 i₂
  · rw [hexSilicateSheet_adj, matchingSubdivLeafAttach_def, attachPendants_adj_inl_inl,
      oneSubdivision_adj_inr_inl]
    have h1 := hmem_edgeOfDegTwo' e₁ (σ.symm x₂)
    rw [σ.apply_symm_apply] at h1
    exact (H.adj_comm _ _).trans h1.symm
  · rw [hexSilicateSheet_adj, matchingSubdivLeafAttach_def, attachPendants_adj_inl_inl]
    simp only [oneSubdivision_adj_inr_inr, iff_false]
    dsimp only [silicateInvFun]
    intro hadj
    rcases hSi.2.1 hadj with ⟨h4, _⟩ | ⟨_, h4⟩
    · have := (edgeOfDegTwo.symm e₁).2; omega
    · have := (edgeOfDegTwo.symm e₂).2; omega
  · rw [hexSilicateSheet_adj, matchingSubdivLeafAttach_def, attachPendants_adj_inl_inr]
    dsimp only [silicateInvFun]
    refine ⟨fun hadj ↦ ?_, nofun⟩
    rcases hSi.2.1 hadj with ⟨h4, _⟩ | ⟨_, h4⟩
    · have := (edgeOfDegTwo.symm e₁).2; omega
    · have := (silicatePendFiberElem σ c hc_eq pendFibEquiv x₂ i₂).2.1; omega
  · exact Fin.elim0 i₂
  · rw [hexSilicateSheet_adj, matchingSubdivLeafAttach_def, attachPendants_adj_inr_inl]
    dsimp only [silicateInvFun]
    set y := silicatePendFiberElem σ c hc_eq pendFibEquiv x₁ i₁
    have hpar : H.Adj (σ.symm x₁).1 y.1 := y.2.2
    constructor
    · intro hadj
      have huniq := (silicate_deg_one_unique_neighbor hSi y.2.1).unique
        ⟨hadj, (σ.symm x₂).2⟩ ⟨hpar.symm, (σ.symm x₁).2⟩
      have hsub : σ.symm x₂ = σ.symm x₁ := hdeg4_ext _ _ huniq
      have hσ : σ (σ.symm x₂) = x₁ := (congrArg σ hsub).trans (σ.apply_symm_apply x₁)
      exact congrArg Sum.inl ((σ.apply_symm_apply x₂).symm.trans hσ)
    · intro heq
      obtain rfl : x₂ = x₁ := Sum.inl.inj heq
      exact hpar.symm
  · rw [hexSilicateSheet_adj, matchingSubdivLeafAttach_def, attachPendants_adj_inr_inl]
    dsimp only [silicateInvFun]
    refine ⟨fun hadj ↦ ?_, nofun⟩
    rcases hSi.2.1 hadj with ⟨h4, _⟩ | ⟨_, h4⟩
    · have := (silicatePendFiberElem σ c hc_eq pendFibEquiv x₁ i₁).2.1; omega
    · have := (edgeOfDegTwo.symm e₂).2; omega
  · rw [hexSilicateSheet_adj, matchingSubdivLeafAttach_def, attachPendants_adj_inr_inr, iff_false]
    dsimp only [silicateInvFun]
    intro hadj
    rcases hSi.2.1 hadj with ⟨h4, _⟩ | ⟨_, h4⟩
    · have := (silicatePendFiberElem σ c hc_eq pendFibEquiv x₁ i₁).2.1; omega
    · have := (silicatePendFiberElem σ c hc_eq pendFibEquiv x₂ i₂).2.1; omega
  · exact Fin.elim0 i₂
  · exact Fin.elim0 i₁
  · exact Fin.elim0 i₁
  · exact Fin.elim0 i₁
  · exact Fin.elim0 i₁

/-- **Exact reconstruction of `r`-layer hexagonal silicate sheets**: every `r`-layer hexagonal
silicate sheet `H` (`1 ≤ r`) is isomorphic to `hexSilicateSheet r`. -/
theorem iso_hexSilicateSheet {V : Type*} [Fintype V] {r : ℕ} (hr : 1 ≤ r) {H : SimpleGraph V}
    [DecidableRel H.Adj] (hH : IsHexagonalSilicateSheet r H) :
    Nonempty (H ≃g hexSilicateSheet r) := by
  classical
  rcases hH with ⟨hSi, ⟨e₀⟩⟩
  let σ : {v : V // H.degree v = 4} ≃ HexCarbonVertex r := silicateDegFourEquiv hSi e₀
  have hσ_adj : ∀ u v : {v : V // H.degree v = 4},
      (hexCarbonNanosheet r).Adj (σ u) (σ v) ↔
        u ≠ v ∧ ∃ o : V, H.degree o = 2 ∧ H.Adj u.1 o ∧ H.Adj o v.1 :=
    silicateDegFourEquiv_adj hSi e₀
  have hmem_edgeOfDegTwo : ∀ (o : {o : V // H.degree o = 2}) (u : {v : V // H.degree v = 4}),
      σ u ∈ (silicateEdgeOfDegTwoFun hSi e₀ o).1 ↔ H.Adj u.1 o.1 := by
    intro o u
    set a := (silicate_deg_two_neighbors hSi o.2).choose
    set b := (silicate_deg_two_neighbors hSi o.2).choose_spec.choose
    have hsp := (silicate_deg_two_neighbors hSi o.2).choose_spec.choose_spec
    have hset : H.neighborFinset o.1 = {a, b} := hsp.2.1
    change σ u ∈ s(σ ⟨a, hsp.2.2.1⟩, σ ⟨b, hsp.2.2.2⟩) ↔ H.Adj u.1 o.1
    simp only [Sym2.mem_iff, σ.injective.eq_iff, Subtype.ext_iff,
      H.adj_comm u.1 o.1, ← mem_neighborFinset H o.1 u.1, hset, Finset.mem_insert,
      Finset.mem_singleton]
  have hedge_inj : Function.Injective (silicateEdgeOfDegTwoFun hSi e₀) := fun o₁ o₂ h ↦
    Subtype.ext <| by
      refine hSi.2.2.2 o₁.2 o₂.2 ?_
      ext x
      rw [mem_neighborFinset, mem_neighborFinset, H.adj_comm o₁.1 x, H.adj_comm o₂.1 x]
      constructor <;> intro hx
      · have hx4 : H.degree x = 4 := by
          rcases hSi.2.1 hx with ⟨h4, _⟩ | ⟨_, h4⟩
          · exact h4
          · have := o₁.2; omega
        have hm := (hmem_edgeOfDegTwo o₁ ⟨x, hx4⟩).mpr hx
        rw [h] at hm
        exact (hmem_edgeOfDegTwo o₂ ⟨x, hx4⟩).mp hm
      · have hx4 : H.degree x = 4 := by
          rcases hSi.2.1 hx with ⟨h4, _⟩ | ⟨_, h4⟩
          · exact h4
          · have := o₂.2; omega
        have hm := (hmem_edgeOfDegTwo o₂ ⟨x, hx4⟩).mpr hx
        rw [← h] at hm
        exact (hmem_edgeOfDegTwo o₁ ⟨x, hx4⟩).mp hm
  have hedge_surj : Function.Surjective (silicateEdgeOfDegTwoFun hSi e₀) := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with | _ x y =>
    have hxy : (hexCarbonNanosheet r).Adj x y := (hexCarbonNanosheet r).mem_edgeSet.mp he
    have hxy' := (hσ_adj (σ.symm x) (σ.symm y)).mp
      (by simpa only [Equiv.apply_symm_apply] using hxy)
    obtain ⟨hne, o, ho2, huo, hov⟩ := hxy'
    refine ⟨⟨o, ho2⟩, Subtype.ext ?_⟩
    have hxmem : x ∈ (silicateEdgeOfDegTwoFun hSi e₀ ⟨o, ho2⟩).1 := by
      have : σ (σ.symm x) = x := σ.apply_symm_apply x
      rw [← this, hmem_edgeOfDegTwo]; exact huo
    have hymem : y ∈ (silicateEdgeOfDegTwoFun hSi e₀ ⟨o, ho2⟩).1 := by
      have : σ (σ.symm y) = y := σ.apply_symm_apply y
      rw [← this, hmem_edgeOfDegTwo]; exact hov.symm
    have hsub : ∀ (z : {e : Sym2 (HexCarbonVertex r) // e ∈ (hexCarbonNanosheet r).edgeSet}),
        x ∈ z.1 → y ∈ z.1 → z.1 = s(x, y) := by
      rintro ⟨e', _⟩ hx' hy'
      induction e' using Sym2.ind with | _ c d =>
      exact sym2_eq_of_two_mem hx' hy' hxy.ne
    exact hsub _ hxmem hymem
  let edgeOfDegTwo : {o : V // H.degree o = 2} ≃
      {e : Sym2 (HexCarbonVertex r) // e ∈ (hexCarbonNanosheet r).edgeSet} :=
    Equiv.ofBijective (silicateEdgeOfDegTwoFun hSi e₀) ⟨hedge_inj, hedge_surj⟩
  have hmem_edgeOfDegTwo' : ∀ (e : {e : Sym2 (HexCarbonVertex r) //
      e ∈ (hexCarbonNanosheet r).edgeSet}) (u : {v : V // H.degree v = 4}),
      σ u ∈ e.1 ↔ H.Adj u.1 (edgeOfDegTwo.symm e).1 := fun e u ↦ by
    have heq := edgeOfDegTwo.apply_symm_apply e
    have h1 := hmem_edgeOfDegTwo (edgeOfDegTwo.symm e) u
    change σ u ∈ (edgeOfDegTwo (edgeOfDegTwo.symm e)).1 ↔ _ at h1
    rwa [heq] at h1
  have hpend_card : ∀ u : {v : V // H.degree v = 4},
      Fintype.card {p : V // H.degree p = 1 ∧ H.Adj u.1 p} =
        matchingLeafCount (hexCarbonMatching r) (σ u) := fun u ↦ by
    rw [Fintype.card_subtype]
    have hdeg_sum : (Finset.univ.filter fun p : V ↦ H.degree p = 1 ∧ H.Adj u.1 p).card +
        (Finset.univ.filter fun o : V ↦ H.degree o = 2 ∧ H.Adj u.1 o).card = 4 := by
      have hpart : (Finset.univ.filter fun p : V ↦ H.degree p = 1 ∧ H.Adj u.1 p) =
          (H.neighborFinset u.1).filter (fun w ↦ H.degree w = 1) := by
        ext w; simp [mem_neighborFinset, and_comm]
      have hpart2 : (Finset.univ.filter fun o : V ↦ H.degree o = 2 ∧ H.Adj u.1 o) =
          (H.neighborFinset u.1).filter (fun w ↦ H.degree w ≠ 1) := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_neighborFinset]
        refine ⟨fun ⟨hw2, huw⟩ ↦ ⟨huw, by omega⟩, fun ⟨huw, hw1⟩ ↦ ⟨?_, huw⟩⟩
        rcases hSi.1 w with a | a | a
        · exact absurd a hw1
        · exact a
        · rcases hSi.2.1 huw with ⟨_, hn⟩ | ⟨hn, _⟩ <;> exact absurd a (by omega)
      rw [hpart, hpart2, Finset.card_filter_add_card_filter_not,
        card_neighborFinset_eq_degree, u.2]
    have hbridge : (Finset.univ.filter fun o : V ↦ H.degree o = 2 ∧ H.Adj u.1 o).card =
        (hexCarbonNanosheet r).degree (σ u) := by
      rw [← card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun o _ ↦
          if ho : H.degree o = 2 then
            let w' := (silicate_deg_two_neighbors hSi ho).choose
            if hw' : u.1 = w' then
              σ ⟨(silicate_deg_two_neighbors hSi ho).choose_spec.choose,
                (silicate_deg_two_neighbors hSi ho).choose_spec.choose_spec.2.2.2⟩
            else
              σ ⟨w', (silicate_deg_two_neighbors hSi ho).choose_spec.choose_spec.2.2.1⟩
          else σ u) ?_ ?_ ?_
      · intro o ho
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ho
        obtain ⟨ho2, huo⟩ := ho
        rw [dite_eq_left ho2, mem_neighborFinset]
        set w := (silicate_deg_two_neighbors hSi ho2).choose
        set v := (silicate_deg_two_neighbors hSi ho2).choose_spec.choose
        obtain ⟨hwv, hset, hdw, hdv⟩ := (silicate_deg_two_neighbors hSi ho2).choose_spec.choose_spec
        have humem : u.1 ∈ H.neighborFinset o := (mem_neighborFinset H o u.1).mpr huo.symm
        rw [hset, Finset.mem_insert, Finset.mem_singleton] at humem
        by_cases huw : u.1 = w
        · rw [dite_eq_left huw]
          have hov : H.Adj o v := (mem_neighborFinset H o v).mp
            (hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
          exact (hσ_adj u ⟨v, hdv⟩).mpr ⟨fun h ↦ hwv (huw.symm.trans (congrArg Subtype.val h)),
            o, ho2, huo, hov⟩
        · have huv : u.1 = v := humem.resolve_left huw
          rw [dite_eq_right huw]
          have how : H.Adj o w := (mem_neighborFinset H o w).mp (hset ▸ Finset.mem_insert_self w _)
          exact (hσ_adj u ⟨w, hdw⟩).mpr ⟨fun h ↦ huw (congrArg Subtype.val h), o, ho2, huo, how⟩
      · intro o₁ ho₁ o₂ ho₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ho₁ ho₂
        obtain ⟨ho₁_2, huo₁⟩ := ho₁
        obtain ⟨ho₂_2, huo₂⟩ := ho₂
        rw [dite_eq_left ho₁_2, dite_eq_left ho₂_2] at heq
        have extract_pair : ∀ (o : V) (ho : H.degree o = 2) (huo : H.Adj u.1 o),
            ∃ z : {v : V // H.degree v = 4},
              H.neighborFinset o = {u.1, z.1} ∧
              (if hw : u.1 = (silicate_deg_two_neighbors hSi ho).choose then
                σ ⟨(silicate_deg_two_neighbors hSi ho).choose_spec.choose,
                  (silicate_deg_two_neighbors hSi ho).choose_spec.choose_spec.2.2.2⟩
              else σ ⟨(silicate_deg_two_neighbors hSi ho).choose,
                (silicate_deg_two_neighbors hSi ho).choose_spec.choose_spec.2.2.1⟩) = σ z := by
          intro o ho huo
          set w := (silicate_deg_two_neighbors hSi ho).choose
          set v := (silicate_deg_two_neighbors hSi ho).choose_spec.choose
          obtain ⟨hwv, hset, hdw, hdv⟩ :=
            (silicate_deg_two_neighbors hSi ho).choose_spec.choose_spec
          by_cases huw : u.1 = w
          · refine ⟨⟨v, hdv⟩, ?_, ?_⟩
            · rw [hset, huw]
            · exact dite_eq_left huw
          · have humem : u.1 ∈ H.neighborFinset o := (mem_neighborFinset H o u.1).mpr huo.symm
            rw [hset, Finset.mem_insert, Finset.mem_singleton] at humem
            have huv : u.1 = v := humem.resolve_left huw
            refine ⟨⟨w, hdw⟩, ?_, ?_⟩
            · rw [hset, huv, Finset.pair_comm]
            · exact dite_eq_right huw
        obtain ⟨z₁, hs₁, hσ₁⟩ := extract_pair o₁ ho₁_2 huo₁
        obtain ⟨z₂, hs₂, hσ₂⟩ := extract_pair o₂ ho₂_2 huo₂
        have hz : z₁ = z₂ := σ.injective (hσ₁.symm.trans (heq.trans hσ₂))
        exact hSi.2.2.2 ho₁_2 ho₂_2 (hs₁.trans (hz ▸ hs₂.symm))
      · intro x hx
        rw [mem_neighborFinset] at hx
        have hxy := (hσ_adj u (σ.symm x)).mp (by simpa only [Equiv.apply_symm_apply] using hx)
        obtain ⟨hne, o, ho2, huo, hov⟩ := hxy
        refine ⟨o, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho2, huo⟩, ?_⟩
        rw [dite_eq_left ho2]
        set w := (silicate_deg_two_neighbors hSi ho2).choose
        set v := (silicate_deg_two_neighbors hSi ho2).choose_spec.choose
        obtain ⟨hwv, hset, hdw, hdv⟩ := (silicate_deg_two_neighbors hSi ho2).choose_spec.choose_spec
        have humem : u.1 ∈ H.neighborFinset o := (mem_neighborFinset H o u.1).mpr huo.symm
        have hvmem : (σ.symm x).1 ∈ H.neighborFinset o := (mem_neighborFinset H o _).mpr hov
        rw [hset, Finset.mem_insert, Finset.mem_singleton] at humem hvmem
        by_cases huw : u.1 = w
        · rw [dite_eq_left huw]
          have hveq : v = (σ.symm x).1 := by
            rcases hvmem with h1 | h1
            · exact absurd (huw.trans h1.symm) (fun h ↦ hne (Subtype.ext h))
            · exact h1.symm
          have hvsub : (⟨v, hdv⟩ : {v : V // H.degree v = 4}) = σ.symm x := Subtype.ext hveq
          rw [hvsub, σ.apply_symm_apply]
        · have huv : u.1 = v := humem.resolve_left huw
          rw [dite_eq_right huw]
          have hweq : w = (σ.symm x).1 := by
            rcases hvmem with h1 | h1
            · exact h1.symm
            · exact absurd (huv.trans h1.symm) (fun h ↦ hne (Subtype.ext h))
          have hwsub : (⟨w, hdw⟩ : {v : V // H.degree v = 4}) = σ.symm x := Subtype.ext hweq
          rw [hwsub, σ.apply_symm_apply]
    have h4 := degree_add_matchingLeafCount_hexCarbonMatching hr (σ u)
    omega
  obtain ⟨c, hc_eq⟩ : ∃ c : HexCarbonVertex r → ℕ, c = matchingLeafCount (hexCarbonMatching r) :=
    ⟨_, rfl⟩
  let pendFibEquiv (u : {v : V // H.degree v = 4}) :
      {p : V // H.degree p = 1 ∧ H.Adj u.1 p} ≃ Fin (c (σ u)) :=
    Fintype.equivFinOfCardEq ((hpend_card u).trans (congrFun hc_eq.symm (σ u)))
  refine ⟨{
    toFun := silicateToFun hSi σ edgeOfDegTwo c hc_eq pendFibEquiv
    invFun := silicateInvFun σ edgeOfDegTwo c hc_eq pendFibEquiv
    left_inv := silicateLeftInv hSi σ edgeOfDegTwo c hc_eq pendFibEquiv
    right_inv := silicateRightInv hSi σ edgeOfDegTwo c hc_eq pendFibEquiv
    map_rel_iff' := fun {a b} ↦ by
      have hleft := silicateLeftInv hSi σ edgeOfDegTwo c hc_eq pendFibEquiv
      conv_rhs => rw [← hleft a, ← hleft b]
      exact (silicateMapInv hSi σ edgeOfDegTwo hmem_edgeOfDegTwo' c hc_eq pendFibEquiv _ _).symm }⟩

end SilicateReconstruction

/-! ### 3. Main Theorem, Exact Value `3(r² + r)`, Cardinality, and Witnesses -/

section MainTheorem

/-- For every `r`-layer hexagonal silicate sheet `H` (`1 ≤ r`), the geodesic packing number equals
the geodesic transversal number: $\mathrm{gpack}(H) = \mathrm{gt}(H)$. -/
theorem lgt_ggt_sg {V : Type*} [Fintype V] {r : ℕ} (hr : 1 ≤ r) {H : SimpleGraph V}
    [DecidableRel H.Adj] (hH : IsHexagonalSilicateSheet r H) :
    H.geodesicPackingNum = H.geodesicTransversalNum := by
  obtain ⟨φ⟩ := iso_hexSilicateSheet hr hH
  rw [φ.geodesicPackingNum_eq, φ.geodesicTransversalNum_eq, hexSilicateSheet_def]
  rw [geodesicPackingNum_matchingSubdivLeafAttach (isMatchingSet_hexCarbonMatching hr),
    geodesicTransversalNum_matchingSubdivLeafAttach (isMatchingSet_hexCarbonMatching hr)
      (hexCarbonIndepTransversal_subset hr)
      forall_inter_card_eq_one_hexCarbonMatching
      (isIndepSet_hexCarbonIndepTransversal hr)]

/-- Smoothing invariance for every `r`-layer hexagonal silicate sheet `H` (`1 ≤ r`):
$\mathrm{gpack}(H) = \mathrm{gpack}(\mathrm{SM}(H))$ and
$\mathrm{gt}(H) = \mathrm{gt}(\mathrm{SM}(H))$. -/
theorem gpack_eq_gt_smoothDegTwo_hexagonalSilicateSheet {V : Type*} [Fintype V] {r : ℕ}
    (hr : 1 ≤ r) {H : SimpleGraph V} [DecidableRel H.Adj] (hH : IsHexagonalSilicateSheet r H) :
    H.geodesicPackingNum = H.smoothDegTwo.geodesicPackingNum ∧
      H.geodesicTransversalNum = H.smoothDegTwo.geodesicTransversalNum := by
  obtain ⟨φ⟩ := iso_hexSilicateSheet hr hH
  have hdeg := degree_add_matchingLeafCount_hexCarbonMatching hr
  have hne2 : ∀ v : HexCarbonVertex r,
      (hexCarbonNanosheet r).degree v + matchingLeafCount (hexCarbonMatching r) v ≠ 2 :=
    fun v ↦ by rw [hdeg v]; decide
  have hgpack : (hexSilicateSheet r).geodesicPackingNum =
      (hexSilicateSheet r).smoothDegTwo.geodesicPackingNum :=
    geodesicPackingNum_matchingSubdivLeafAttach_eq_smoothDegTwo
      (isMatchingSet_hexCarbonMatching hr) hne2
  have hgt : (hexSilicateSheet r).geodesicTransversalNum =
      (hexSilicateSheet r).smoothDegTwo.geodesicTransversalNum :=
    geodesicTransversalNum_matchingSubdivLeafAttach_eq_smoothDegTwo
      (isMatchingSet_hexCarbonMatching hr) hne2
      (hexCarbonIndepTransversal_subset hr) forall_inter_card_eq_one_hexCarbonMatching
      (isIndepSet_hexCarbonIndepTransversal hr)
  refine ⟨?_, ?_⟩
  · exact φ.geodesicPackingNum_eq.trans
      (hgpack.trans φ.smoothDegTwoCongr.geodesicPackingNum_eq.symm)
  · exact φ.geodesicTransversalNum_eq.trans
      (hgt.trans φ.smoothDegTwoCongr.geodesicTransversalNum_eq.symm)

/-- Exact geodesic transversal and geodesic packing numbers for every `r`-layer hexagonal silicate
sheet `H` (`1 ≤ r`): $\mathrm{gpack}(H) = \mathrm{gt}(H) = 3(r^2 + r)$. -/
theorem gt_hexagonalSilicateSheet {V : Type*} [Fintype V] {r : ℕ} (hr : 1 ≤ r)
    {H : SimpleGraph V} [DecidableRel H.Adj] (hH : IsHexagonalSilicateSheet r H) :
    H.geodesicPackingNum = 3 * (r ^ 2 + r) ∧ H.geodesicTransversalNum = 3 * (r ^ 2 + r) := by
  obtain ⟨φ⟩ := iso_hexSilicateSheet hr hH
  have hgpack : H.geodesicPackingNum = 3 * (r ^ 2 + r) := by
    rw [φ.geodesicPackingNum_eq, hexSilicateSheet_def,
      geodesicPackingNum_matchingSubdivLeafAttach (isMatchingSet_hexCarbonMatching hr),
      card_hexCarbonVertex, card_hexCarbonMatching hr]
    have hr2 : r ≤ r ^ 2 := by nlinarith
    have hmul : 3 * (r ^ 2 - r) = 3 * r ^ 2 - 3 * r := Nat.mul_sub_left_distrib 3 (r ^ 2) r
    omega
  exact ⟨hgpack, (lgt_ggt_sg hr hH).symm.trans hgpack⟩

/-- Exact vertex count of every `r`-layer hexagonal silicate sheet `H` (`1 ≤ r`):
`|V(H)| = 21 * r ^ 2 + 3 * r`. -/
theorem card_hexagonalSilicateSheet {V : Type*} [Fintype V] {r : ℕ} (hr : 1 ≤ r)
    {H : SimpleGraph V} [DecidableRel H.Adj] (hH : IsHexagonalSilicateSheet r H) :
    Fintype.card V = 21 * r ^ 2 + 3 * r := by
  obtain ⟨φ⟩ := iso_hexSilicateSheet hr hH
  exact (Fintype.card_congr φ.toEquiv).trans (card_hexSilicateVertex hr)

/-- Single-layer silicate vertex-count witness: `hexSilicateSheet 1` is a `1`-layer hexagonal
silicate sheet with `24` vertices (`24 ≠ 6 = 6 * 1 ^ 2`), whereas `hexCarbonNanosheet 1` has
`6 * 1 ^ 2 = 6` vertices. -/
theorem card_hexSilicateSheet_one :
    IsHexagonalSilicateSheet 1 (hexSilicateSheet 1) ∧
      Fintype.card (HexSilicateVertex 1) = 24 ∧
      Fintype.card (HexSilicateVertex 1) ≠ 6 * 1 ^ 2 ∧
      Fintype.card (HexCarbonVertex 1) = 6 * 1 ^ 2 := by
  have h1 := isHexagonalSilicateSheet_hexSilicateSheet (le_refl 1)
  have hV := card_hexSilicateVertex (le_refl 1)
  have hC := card_hexCarbonVertex 1
  exact ⟨h1, by omega, by omega, hC⟩

/-- Non-vacuity witness at layer `r = 1`: `hexSilicateSheet 1` satisfies
`IsHexagonalSilicateSheet 1`, has `24` vertices, empty layer matching (`card = 0`), and
`geodesicPackingNum = 6 = geodesicTransversalNum`. -/
theorem hexSilicateSheet_one_witness :
    IsHexagonalSilicateSheet 1 (hexSilicateSheet 1) ∧
      Fintype.card (HexSilicateVertex 1) = 24 ∧
      (hexCarbonMatching 1).card = 0 ∧
      (hexSilicateSheet 1).geodesicPackingNum = 6 ∧
      (hexSilicateSheet 1).geodesicTransversalNum = 6 ∧
      (hexSilicateSheet 1).geodesicPackingNum = (hexSilicateSheet 1).geodesicTransversalNum := by
  have h1 := isHexagonalSilicateSheet_hexSilicateSheet (le_refl 1)
  obtain ⟨hgpack, hgt⟩ := gt_hexagonalSilicateSheet (le_refl 1) h1
  exact ⟨h1, by simpa using card_hexSilicateVertex (le_refl 1),
    by simpa using card_hexCarbonMatching (le_refl 1),
    by simpa using hgpack, by simpa using hgt, lgt_ggt_sg (le_refl 1) h1⟩

/-- Non-vacuity witness at layer `r = 2`: `hexSilicateSheet 2` satisfies
`IsHexagonalSilicateSheet 2`, has `90` vertices (on a `24`-vertex carbon core), layer matching of
size `6`, and `geodesicPackingNum = 18 = geodesicTransversalNum`. -/
theorem hexSilicateSheet_two_witness :
    IsHexagonalSilicateSheet 2 (hexSilicateSheet 2) ∧
      Fintype.card (HexSilicateVertex 2) = 90 ∧
      Fintype.card (HexCarbonVertex 2) = 24 ∧
      (hexCarbonMatching 2).card = 6 ∧
      (hexSilicateSheet 2).geodesicPackingNum = 18 ∧
      (hexSilicateSheet 2).geodesicTransversalNum = 18 ∧
      (hexSilicateSheet 2).geodesicPackingNum = (hexSilicateSheet 2).geodesicTransversalNum := by
  have h2 := isHexagonalSilicateSheet_hexSilicateSheet (by decide : 1 ≤ 2)
  obtain ⟨hgpack, hgt⟩ := gt_hexagonalSilicateSheet (by decide : 1 ≤ 2) h2
  exact ⟨h2, by simpa using card_hexSilicateVertex (by decide : 1 ≤ 2),
    by simpa using card_hexCarbonVertex 2,
    by simpa using card_hexCarbonMatching (by decide : 1 ≤ 2),
    by simpa using hgpack, by simpa using hgt, lgt_ggt_sg (by decide : 1 ≤ 2) h2⟩

end MainTheorem

end Papers.arxiv_2109_09372
