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

public import Papers.arxiv_2111_09295.CubicalDiscreteMorse

import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Lex
import Mathlib.Logic.Relation
import Mathlib.Tactic

/-!
# Lower-Star Priority Queue Matching and Invariants

This module implements the deterministic priority-queue matching kernel of `ProcessLowerStars` on
finite lower stars `L(x)` ordered by lexicographically decreasing vertex-value lists `cellSignature`
from Lenseth and Goldfarb, *"Merging discrete Morse vector fields: a case of stubborn geometric
parallelization"*, `arXiv:2111.09295v2`, and proves its loop invariants, acyclicity, partition
properties, and vertex-star locality.

## Main declarations

- **Lower stars and lexicographic vertex-value signatures**:
  `lowerStar`, `mem_lowerStar_iff`, `lowerStar_subset`, `lowerStar_subset_cubicalStar_point`,
  `exists_unique_mem_lowerStar`, `cellSignature`, `injOn_cellSignature`, and
  `injOn_cellSignature_lowerStar`.
- **Lower-star matching kernel and invariants**:
  `lowerStarPairs`, `lowerStarCrits`, `lowerStarPairs_spec`,
  `lowerStar_eq_of_pointStar_eq`, and `lowerStarPairs_eq_of_star_eq`.

## Source correspondence

- Algorithm `ProcessLowerStars` (`stubbornly.tex`):
  `lowerStar`, `cellSignature`, `injOn_cellSignature`, `lowerStarPairs`, `lowerStarCrits`,
  `lowerStarPairs_spec`, `lowerStarPairs_eq_of_star_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2111_09295

section LowerStarMatching
variable {ι : Type*}
private lemma choose_eq_of_iff {α : Type*} {p q : α → Prop}
    (hp : ∃ x, p x) (hq : ∃ x, q x) (heq : ∀ x, p x ↔ q x) :
    Classical.choose hp = Classical.choose hq := by
  obtain rfl : p = q := funext fun x ↦ propext (heq x); rfl
private lemma eq_of_mem_verts_vertex {x y : ι → Bool} (h : x ∈ (Subcube.vertex y).verts) :
    x = y :=
  funext fun i ↦ h i (y i) (Subcube.vertex_apply y i)
private lemma transGen_head_elim {α : Type*} {r : α → α → Prop} {a c : α}
    (h : Relation.TransGen r a c) :
    r a c ∨ ∃ b : α, r a b ∧ Relation.TransGen r b c := by
  refine Relation.TransGen.rec (fun hac ↦ Or.inl hac) (fun {b _} _ hbc ih ↦ ?_) h
  rcases ih with h1 | ⟨x, hax, hxb⟩
  · exact Or.inr ⟨b, h1, Relation.TransGen.single hbc⟩
  · exact Or.inr ⟨x, hax, Relation.TransGen.tail hxb hbc⟩

theorem verts_finite_of_isFiniteDim {σ : Subcube ι} (hσ : σ.IsFiniteDim) :
    σ.verts.Finite := by
  classical
  let f : σ.verts → {e : Subcube ι // e ≤ σ} :=
    fun y ↦ ⟨Subcube.vertex y.1, Subcube.vertex_le_iff.mpr y.2⟩
  have hf : Function.Injective f := fun _ _ h ↦
    Subtype.ext (Subcube.vertex_injective (congrArg Subtype.val h))
  have : Finite {e : Subcube ι // e ≤ σ} := hσ.finite_Iic.to_subtype
  have : Finite σ.verts := Finite.of_injective f hf
  exact Set.toFinite σ.verts

/-- The lower star `L(x)` of a vertex `x` in `K` with respect to vertex function `g`: all cells
`σ ∈ K` containing `x` on which `x` maximizes `g`. -/
def lowerStar (K : CubicalComplex ι) (g : (ι → Bool) → ℝ) (x : ι → Bool) : Set (Subcube ι) :=
  {σ ∈ K.cells | x ∈ σ.verts ∧ ∀ y ∈ σ.verts, g y ≤ g x}

@[simp, grind =]
theorem mem_lowerStar_iff {K : CubicalComplex ι} {g : (ι → Bool) → ℝ} {x : ι → Bool}
    {σ : Subcube ι} :
    σ ∈ lowerStar K g x ↔ σ ∈ K.cells ∧ x ∈ σ.verts ∧ ∀ y ∈ σ.verts, g y ≤ g x := Iff.rfl

theorem lowerStar_subset (K : CubicalComplex ι) (g : (ι → Bool) → ℝ) (x : ι → Bool) :
    lowerStar K g x ⊆ K.cells :=
  fun _ h ↦ h.1

theorem lowerStar_subset_cubicalStar_point (K : CubicalComplex ι) (g : (ι → Bool) → ℝ)
    (x : ι → Bool) :
    lowerStar K g x ⊆ cubicalStar K (CubicalComplex.point x) :=
  fun σ ⟨hσK, hxσ, _⟩ ↦
    mem_cubicalStar_iff.mpr ⟨hσK, σ, hσK, ⟨x, by simp, hxσ⟩, le_rfl⟩

/-- When `g` is injective on `K.vertexSet`, the lower stars `{L(x) | x ∈ K.vertexSet}`
partition the cells of `K`. -/
theorem exists_unique_mem_lowerStar {K : CubicalComplex ι} {g : (ι → Bool) → ℝ}
    (hg : Set.InjOn g K.vertexSet) {σ : Subcube ι} (hσK : σ ∈ K.cells) :
    ∃! x : ι → Bool, x ∈ K.vertexSet ∧ σ ∈ lowerStar K g x := by
  classical
  have hfin : σ.verts.Finite := verts_finite_of_isFiniteDim (K.isFiniteDim_of_mem hσK)
  obtain ⟨y₀, hy₀⟩ := σ.verts_nonempty
  obtain ⟨x, hxV, hxmax⟩ := hfin.toFinset.exists_max_image g ⟨y₀, hfin.mem_toFinset.mpr hy₀⟩
  have hxσ : x ∈ σ.verts := hfin.mem_toFinset.mp hxV
  have hxK : x ∈ K.vertexSet := K.vertex_mem_of_mem_verts hσK hxσ
  refine ⟨x, ⟨hxK, hσK, hxσ, fun y hy ↦ hxmax y (hfin.mem_toFinset.mpr hy)⟩, ?_⟩
  rintro x' ⟨hx'K, _, hx'σ, hx'max⟩
  exact hg hx'K hxK (le_antisymm (hxmax x' (hfin.mem_toFinset.mpr hx'σ)) (hx'max x hxσ))

/-- Decreasing list `G(σ)` of distinct `g`-values attained on vertices of a finite-dimensional
subcube `σ`. -/
noncomputable def cellSignature (g : (ι → Bool) → ℝ) (σ : Subcube ι) : List ℝ := by
  classical
  exact if h : σ.IsFiniteDim then
    ((verts_finite_of_isFiniteDim h).toFinset.image g).sort (· ≥ ·)
  else []

theorem cellSignature_of_isFiniteDim [DecidableEq ℝ] (g : (ι → Bool) → ℝ) {σ : Subcube ι}
    (h : σ.IsFiniteDim) (instFin : Fintype σ.verts) :
    cellSignature g σ = (σ.verts.toFinset.image g).sort (· ≥ ·) := by
  classical
  unfold cellSignature; rw [dite_eq_left h]; congr 1; ext r; simp

/-- On a complex `K` where `g` is injective on `K.vertexSet`, the signature map `cellSignature g`
is injective on `K`. -/
theorem injOn_cellSignature {K : CubicalComplex ι} {g : (ι → Bool) → ℝ}
    (hg : Set.InjOn g K.vertexSet) :
    Set.InjOn (cellSignature g) K.cells := by
  classical
  intro σ₁ hσ₁ σ₂ hσ₂ heq
  have hfin₁ := K.isFiniteDim_of_mem hσ₁; have hfin₂ := K.isFiniteDim_of_mem hσ₂
  unfold cellSignature at heq; rw [dite_eq_left hfin₁, dite_eq_left hfin₂] at heq
  have himg : (verts_finite_of_isFiniteDim hfin₁).toFinset.image g =
      (verts_finite_of_isFiniteDim hfin₂).toFinset.image g := by
    ext r; have hmem := congrArg (r ∈ ·) heq; simp only [Finset.mem_sort] at hmem
    exact iff_of_eq hmem
  have hsub : ∀ {a b : Subcube ι} (ha : a ∈ K.cells) (hb : b ∈ K.cells)
      (hfa : a.IsFiniteDim) (hfb : b.IsFiniteDim),
      (verts_finite_of_isFiniteDim hfa).toFinset.image g =
        (verts_finite_of_isFiniteDim hfb).toFinset.image g → a.verts ⊆ b.verts := by
    intro a b ha hb hfa hfb him y hy
    obtain ⟨z, hzV, hgz⟩ := Finset.mem_image.mp
      (him ▸ Finset.mem_image_of_mem g ((verts_finite_of_isFiniteDim hfa).mem_toFinset.mpr hy))
    have hz : z ∈ b.verts := (verts_finite_of_isFiniteDim hfb).mem_toFinset.mp hzV
    exact (hg (K.vertex_mem_of_mem_verts ha hy) (K.vertex_mem_of_mem_verts hb hz) hgz.symm) ▸ hz
  exact Subcube.verts_injective
    (Set.Subset.antisymm (hsub hσ₁ hσ₂ hfin₁ hfin₂ himg) (hsub hσ₂ hσ₁ hfin₂ hfin₁ himg.symm))

theorem injOn_cellSignature_lowerStar {K : CubicalComplex ι} {g : (ι → Bool) → ℝ}
    (hg : Set.InjOn g K.vertexSet) (x : ι → Bool) :
    Set.InjOn (cellSignature g) (lowerStar K g x) :=
  (injOn_cellSignature hg).mono (lowerStar_subset K g x)
private theorem lex_irrefl : ∀ l : List ℝ, ¬ List.Lex (· < ·) l l
  | [], h => by cases h
  | _ :: _, .rel hlt => lt_irrefl _ hlt
  | _ :: xs, .cons h => lex_irrefl xs h
private theorem lex_trans : ∀ {l₁ l₂ l₃ : List ℝ},
    List.Lex (· < ·) l₁ l₂ → List.Lex (· < ·) l₂ l₃ → List.Lex (· < ·) l₁ l₃
  | _, _, _, .nil, .rel _ => .nil
  | _, _, _, .nil, .cons _ => .nil
  | _, _, _, .rel h₁₂, .rel h₂₃ => .rel (h₁₂.trans h₂₃)
  | _, _, _, .rel h₁₂, .cons _ => .rel h₁₂
  | _, _, _, .cons _, .rel h₂₃ => .rel h₂₃
  | _, _, _, .cons h₁, .cons h₂ => .cons (lex_trans h₁ h₂)

theorem exists_min_cellSignature (g : (ι → Bool) → ℝ)
    (S : Finset (Subcube ι)) (hS : S.Nonempty) :
    ∃ m ∈ S, ∀ c ∈ S, List.Lex (· < ·) (cellSignature g m) (cellSignature g c) ∨
      cellSignature g m = cellSignature g c := by
  classical
  induction S using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hS).elim
  | insert u s _ ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · refine ⟨u, Finset.mem_singleton_self u, fun c hc ↦ ?_⟩
      rw [Finset.mem_singleton.mp hc]; exact Or.inr rfl
    · obtain ⟨m, hmS, hmin⟩ := ih hs
      by_cases hlt : List.Lex (· < ·) (cellSignature g u) (cellSignature g m)
      · refine ⟨u, Finset.mem_insert_self u s, fun c hc ↦ ?_⟩
        rcases Finset.mem_insert.mp hc with rfl | hcs
        · exact Or.inr rfl
        · rcases hmin c hcs with hmc | hmc
          · exact Or.inl (lex_trans hlt hmc)
          · exact Or.inl (hmc ▸ hlt)
      · refine ⟨m, Finset.mem_insert_of_mem hmS, fun c hc ↦ ?_⟩
        rcases Finset.mem_insert.mp hc with rfl | hcs
        · rcases lt_trichotomy (cellSignature g c) (cellSignature g m) with h1 | h1 | h1
          · exact (hlt h1).elim
          · exact Or.inr h1.symm
          · exact Or.inl h1
        · exact hmin c hcs

/-- Chooses a cell minimizing the lexicographic signature `cellSignature g` over `S`. -/
noncomputable def minCellByG (g : (ι → Bool) → ℝ)
    (S : Finset (Subcube ι)) (hS : S.Nonempty) : Subcube ι :=
  Classical.choose (exists_min_cellSignature g S hS)
theorem minCellByG_mem {g : (ι → Bool) → ℝ} {S : Finset (Subcube ι)} (hS : S.Nonempty) :
    minCellByG g S hS ∈ S :=
  (Classical.choose_spec (exists_min_cellSignature g S hS)).1
theorem minCellByG_min {g : (ι → Bool) → ℝ} {S : Finset (Subcube ι)} (hS : S.Nonempty)
    {c : Subcube ι} (hc : c ∈ S) :
    List.Lex (· < ·) (cellSignature g (minCellByG g S hS)) (cellSignature g c) ∨
      cellSignature g (minCellByG g S hS) = cellSignature g c :=
  (Classical.choose_spec (exists_min_cellSignature g S hS)).2 c hc
private theorem minCellByG_congr {g₁ g₂ : (ι → Bool) → ℝ} {S : Finset (Subcube ι)}
    (hS : S.Nonempty) (hinj : Set.InjOn (cellSignature g₁) S)
    (hagree : ∀ c ∈ S, ∀ y ∈ c.verts, g₁ y = g₂ y) :
    minCellByG g₁ S hS = minCellByG g₂ S hS := by
  classical
  have hsig : ∀ c ∈ S, cellSignature g₁ c = cellSignature g₂ c := fun c hc ↦ by
    unfold cellSignature
    split_ifs with hfin
    · have himg : (verts_finite_of_isFiniteDim hfin).toFinset.image g₁ =
          (verts_finite_of_isFiniteDim hfin).toFinset.image g₂ := by
        ext r; simp only [Finset.mem_image, (verts_finite_of_isFiniteDim hfin).mem_toFinset]
        exact ⟨fun ⟨y, hy, hyr⟩ ↦ ⟨y, hy, (hagree c hc y hy) ▸ hyr⟩,
          fun ⟨y, hy, hyr⟩ ↦ ⟨y, hy, (hagree c hc y hy).symm ▸ hyr⟩⟩
      rw [himg]
    · rfl
  have hm₁ := minCellByG_mem (g := g₁) hS
  have hm₂ := minCellByG_mem (g := g₂) hS
  have hle₁ := minCellByG_min (g := g₁) hS hm₂
  have hle₂ := minCellByG_min (g := g₂) hS hm₁
  rw [← hsig _ hm₂, ← hsig _ hm₁] at hle₂
  have hseq : cellSignature g₁ (minCellByG g₁ S hS) = cellSignature g₁ (minCellByG g₂ S hS) := by
    rcases hle₁ with h1 | h1
    · rcases hle₂ with h2 | h2
      · exact (lex_irrefl _ (lex_trans h1 h2)).elim
      · exact h2.symm
    · exact h1
  exact hinj hm₁ hm₂ hseq

/-- Codimension-`1` faces of `τ` inside `L` that have not yet been inserted into `used`. -/
noncomputable def unpairedFacesIn [DecidableEq (Subcube ι)]
    (L used : Finset (Subcube ι)) (τ : Subcube ι) : Finset (Subcube ι) := by
  classical
  exact L.filter fun σ ↦ σ ≤ τ ∧ τ.dim = σ.dim + 1 ∧ σ ∉ used

@[simp]
theorem mem_unpairedFacesIn [DecidableEq (Subcube ι)]
    (σ : Subcube ι) {L used : Finset (Subcube ι)} {τ : Subcube ι} :
    σ ∈ unpairedFacesIn L used τ ↔ σ ∈ L ∧ σ ≤ τ ∧ τ.dim = σ.dim + 1 ∧ σ ∉ used := by
  classical
  unfold unpairedFacesIn
  exact Finset.mem_filter
private lemma unpairedFacesIn_insert [DecidableEq (Subcube ι)]
    (L used : Finset (Subcube ι)) (a γ : Subcube ι) :
    unpairedFacesIn L (insert a used) γ = (unpairedFacesIn L used γ).erase a := by
  ext v; simp only [mem_unpairedFacesIn, Finset.mem_erase, Finset.mem_insert, not_or]; tauto
private lemma unpairedFacesIn_mono_used [DecidableEq (Subcube ι)]
    (L : Finset (Subcube ι)) {u₁ u₂ : Finset (Subcube ι)} (hu : u₁ ⊆ u₂) (γ : Subcube ι) :
    unpairedFacesIn L u₂ γ ⊆ unpairedFacesIn L u₁ γ := fun _ hv ↦ by
  simp only [mem_unpairedFacesIn] at hv ⊢
  exact ⟨hv.1, hv.2.1, hv.2.2.1, fun h ↦ hv.2.2.2 (hu h)⟩

/-- Unused codimension-`1` cofaces of `δ` in `L` having exactly one remaining unpaired face. -/
noncomputable def readyCofacesIn [DecidableEq (Subcube ι)]
    (L used : Finset (Subcube ι)) (δ : Subcube ι) : Finset (Subcube ι) := by
  classical
  exact L.filter fun γ ↦ δ ≤ γ ∧ γ.dim = δ.dim + 1 ∧ γ ∉ used ∧
    (unpairedFacesIn L used γ).card = 1

@[simp]
theorem mem_readyCofacesIn [DecidableEq (Subcube ι)]
    (γ : Subcube ι) {L used : Finset (Subcube ι)} {δ : Subcube ι} :
    γ ∈ readyCofacesIn L used δ ↔
      γ ∈ L ∧ δ ≤ γ ∧ γ.dim = δ.dim + 1 ∧ γ ∉ used ∧ (unpairedFacesIn L used γ).card = 1 := by
  classical
  unfold readyCofacesIn
  exact Finset.mem_filter

/-- Finset of all cells appearing as the face or coface of at least one pair in `paired`. -/
noncomputable def usedCellsFinset [DecidableEq (Subcube ι)]
    (paired : Finset (CubicalCellPair ι)) : Finset (Subcube ι) :=
  paired.image CubicalCellPair.face ∪ paired.image CubicalCellPair.coface

theorem mem_usedCellsFinset_iff [DecidableEq (Subcube ι)]
    (paired : Finset (CubicalCellPair ι)) (σ : Subcube ι) :
    σ ∈ usedCellsFinset paired ↔ ∃ p ∈ paired, σ = p.face ∨ σ = p.coface := by
  simp only [usedCellsFinset, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
    · exact ⟨p, hp, Or.inl rfl⟩
    · exact ⟨p, hp, Or.inr rfl⟩
  · rintro ⟨p, hp, rfl | rfl⟩
    · exact Or.inl ⟨p, hp, rfl⟩
    · exact Or.inr ⟨p, hp, rfl⟩
private lemma card_sdiff_insert_two_lt {α : Type*} [DecidableEq α] (L u : Finset α)
    (a b : α) (haL : a ∈ L) (hau : a ∉ u) :
    (L \ insert a (insert b u)).card < (L \ u).card := by
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun z hz ↦ ?_, fun heq ↦ ?_⟩)
  · rw [Finset.mem_sdiff] at hz ⊢
    exact ⟨hz.1, fun h ↦ hz.2 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))⟩
  · have h1 := Finset.mem_sdiff.mpr ⟨haL, hau⟩
    rw [← heq, Finset.mem_sdiff] at h1; exact h1.2 (Finset.mem_insert_self a _)
private lemma card_sdiff_insert_one_lt {α : Type*} [DecidableEq α] (L u : Finset α)
    (a : α) (haL : a ∈ L) (hau : a ∉ u) :
    (L \ insert a u).card < (L \ u).card := by
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun z hz ↦ ?_, fun heq ↦ ?_⟩)
  · rw [Finset.mem_sdiff] at hz ⊢
    exact ⟨hz.1, fun h ↦ hz.2 (Finset.mem_insert_of_mem h)⟩
  · have h1 := Finset.mem_sdiff.mpr ⟨haL, hau⟩
    rw [← heq, Finset.mem_sdiff] at h1; exact h1.2 (Finset.mem_insert_self a u)

/-- Priority-queue loop executing `ProcessLowerStars` on a finite lower-star cell set `L`. -/
noncomputable def runLowerStarLoop [DecidableEq (Subcube ι)] (g : (ι → Bool) → ℝ)
    (L used pqOne pqZero : Finset (Subcube ι))
    (paired : Finset (CubicalCellPair ι)) (crit : Finset (Subcube ι)) :
    Finset (CubicalCellPair ι) × Finset (Subcube ι) := by
  classical
  exact if hsub : pqOne ⊆ L \ used ∧ pqZero ⊆ L \ used then
    if hpq1 : pqOne.Nonempty then
      let τ := minCellByG g pqOne hpq1
      let pqOne' := pqOne.erase τ
      let faces := unpairedFacesIn L used τ
      if hcard : faces.card = 1 then
        let hfacesNe : faces.Nonempty := Finset.card_pos.mp (hcard ▸ Nat.one_pos)
        let σ := Classical.choose hfacesNe
        if hpair : σ ≤ τ ∧ τ.dim = σ.dim + 1 then
          let p : CubicalCellPair ι := ⟨σ, τ, hpair.1, hpair.2⟩
          let used' := insert σ (insert τ used)
          let pqOne'' := (pqOne'.erase σ) ∪ readyCofacesIn L used' σ ∪ readyCofacesIn L used' τ
          let pqZero' := pqZero.erase σ
          runLowerStarLoop g L used' pqOne'' pqZero' (insert p paired) crit
        else (paired, crit)
      else
        runLowerStarLoop g L used pqOne' (insert τ pqZero) paired crit
    else if hpq0 : pqZero.Nonempty then
      let δ := minCellByG g pqZero hpq0
      let used' := insert δ used
      let pqZero' := pqZero.erase δ
      let pqOne' := readyCofacesIn L used' δ
      runLowerStarLoop g L used' pqOne' pqZero' paired (insert δ crit)
    else
      (paired, crit)
  else
    (paired, crit)
termination_by (L \ used).card * (L.card + 1) + pqOne.card
decreasing_by
  · have hσmem := (mem_unpairedFacesIn _).mp (Classical.choose_spec hfacesNe)
    have hcardU := card_sdiff_insert_two_lt L used σ τ hσmem.1 hσmem.2.2.2
    have hcardP : (((pqOne.erase τ).erase σ) ∪ readyCofacesIn L (insert σ (insert τ used)) σ ∪
        readyCofacesIn L (insert σ (insert τ used)) τ).card ≤ L.card := by
      refine Finset.card_le_card fun z hz ↦ ?_
      simp only [Finset.mem_union, mem_readyCofacesIn] at hz
      rcases hz with (hz | hz) | hz
      · exact (Finset.mem_sdiff.mp
          (hsub.1 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz)))).1
      · exact hz.1
      · exact hz.1
    nlinarith
  · have hlt := Finset.card_erase_lt_of_mem (minCellByG_mem (g := g) hpq1)
    omega
  · have hδmem := Finset.mem_sdiff.mp (hsub.2 (minCellByG_mem (g := g) hpq0))
    have hcardU := card_sdiff_insert_one_lt L used δ hδmem.1 hδmem.2
    have hcardP : (readyCofacesIn L (insert δ used) δ).card ≤ L.card :=
      Finset.card_le_card fun z hz ↦ ((mem_readyCofacesIn z).mp hz).1
    nlinarith
theorem runLowerStarLoop_eq_step1a [DecidableEq (Subcube ι)]
    (g : (ι → Bool) → ℝ) (L used pqOne pqZero : Finset (Subcube ι))
    (paired : Finset (CubicalCellPair ι)) (crit : Finset (Subcube ι))
    (hsub : pqOne ⊆ L \ used ∧ pqZero ⊆ L \ used) (hpq1 : pqOne.Nonempty)
    (hcard : (unpairedFacesIn L used (minCellByG g pqOne hpq1)).card = 1)
    (hpair : Classical.choose (Finset.card_pos.mp (hcard ▸ Nat.one_pos)) ≤
        minCellByG g pqOne hpq1 ∧ (minCellByG g pqOne hpq1).dim =
        (Classical.choose (Finset.card_pos.mp (hcard ▸ Nat.one_pos))).dim + 1) :
    runLowerStarLoop g L used pqOne pqZero paired crit =
      runLowerStarLoop g L
        (insert (Classical.choose (Finset.card_pos.mp (hcard ▸ Nat.one_pos)))
          (insert (minCellByG g pqOne hpq1) used))
        (((pqOne.erase (minCellByG g pqOne hpq1)).erase
          (Classical.choose (Finset.card_pos.mp (hcard ▸ Nat.one_pos)))) ∪
          readyCofacesIn L (insert (Classical.choose (Finset.card_pos.mp (hcard ▸ Nat.one_pos)))
            (insert (minCellByG g pqOne hpq1) used))
            (Classical.choose (Finset.card_pos.mp (hcard ▸ Nat.one_pos))) ∪
          readyCofacesIn L (insert (Classical.choose (Finset.card_pos.mp (hcard ▸ Nat.one_pos)))
            (insert (minCellByG g pqOne hpq1) used)) (minCellByG g pqOne hpq1))
        (pqZero.erase (Classical.choose (Finset.card_pos.mp (hcard ▸ Nat.one_pos))))
        (insert ⟨Classical.choose (Finset.card_pos.mp (hcard ▸ Nat.one_pos)),
          minCellByG g pqOne hpq1, hpair.1, hpair.2⟩ paired) crit := by
  classical
  conv_lhs => unfold runLowerStarLoop
  simp only [dite_eq_left hsub, dite_eq_left hpq1, dite_eq_left hcard, dite_eq_left hpair]
private lemma runLowerStarLoop_eq_step1a_neg [DecidableEq (Subcube ι)]
    (g : (ι → Bool) → ℝ) (L used pqOne pqZero : Finset (Subcube ι))
    (paired : Finset (CubicalCellPair ι)) (crit : Finset (Subcube ι))
    (hsub : pqOne ⊆ L \ used ∧ pqZero ⊆ L \ used) (hpq1 : pqOne.Nonempty)
    (hcard : (unpairedFacesIn L used (minCellByG g pqOne hpq1)).card = 1)
    (hpair : ¬ (Classical.choose (Finset.card_pos.mp (hcard ▸ Nat.one_pos)) ≤
        minCellByG g pqOne hpq1 ∧ (minCellByG g pqOne hpq1).dim =
        (Classical.choose (Finset.card_pos.mp (hcard ▸ Nat.one_pos))).dim + 1)) :
    runLowerStarLoop g L used pqOne pqZero paired crit = (paired, crit) := by
  classical
  conv_lhs => unfold runLowerStarLoop
  simp only [dite_eq_left hsub, dite_eq_left hpq1, dite_eq_left hcard, dite_eq_right hpair]
theorem runLowerStarLoop_eq_step1b [DecidableEq (Subcube ι)]
    (g : (ι → Bool) → ℝ) (L used pqOne pqZero : Finset (Subcube ι))
    (paired : Finset (CubicalCellPair ι)) (crit : Finset (Subcube ι))
    (hsub : pqOne ⊆ L \ used ∧ pqZero ⊆ L \ used) (hpq1 : pqOne.Nonempty)
    (hcard : (unpairedFacesIn L used (minCellByG g pqOne hpq1)).card ≠ 1) :
    runLowerStarLoop g L used pqOne pqZero paired crit =
      runLowerStarLoop g L used (pqOne.erase (minCellByG g pqOne hpq1))
        (insert (minCellByG g pqOne hpq1) pqZero) paired crit := by
  classical
  conv_lhs => unfold runLowerStarLoop
  simp only [dite_eq_left hsub, dite_eq_left hpq1, dite_eq_right hcard]
theorem runLowerStarLoop_eq_step2 [DecidableEq (Subcube ι)]
    (g : (ι → Bool) → ℝ) (L used pqOne pqZero : Finset (Subcube ι))
    (paired : Finset (CubicalCellPair ι)) (crit : Finset (Subcube ι))
    (hsub : pqOne ⊆ L \ used ∧ pqZero ⊆ L \ used)
    (hpq1 : ¬ pqOne.Nonempty) (hpq0 : pqZero.Nonempty) :
    runLowerStarLoop g L used pqOne pqZero paired crit =
      runLowerStarLoop g L (insert (minCellByG g pqZero hpq0) used)
        (readyCofacesIn L (insert (minCellByG g pqZero hpq0) used) (minCellByG g pqZero hpq0))
        (pqZero.erase (minCellByG g pqZero hpq0))
        paired (insert (minCellByG g pqZero hpq0) crit) := by
  classical
  conv_lhs => unfold runLowerStarLoop
  simp only [dite_eq_left hsub, dite_eq_right hpq1, dite_eq_left hpq0]
theorem runLowerStarLoop_eq_done [DecidableEq (Subcube ι)]
    (g : (ι → Bool) → ℝ) (L used pqOne pqZero : Finset (Subcube ι))
    (paired : Finset (CubicalCellPair ι)) (crit : Finset (Subcube ι))
    (hsub : pqOne ⊆ L \ used ∧ pqZero ⊆ L \ used)
    (hpq1 : ¬ pqOne.Nonempty) (hpq0 : ¬ pqZero.Nonempty) :
    runLowerStarLoop g L used pqOne pqZero paired crit = (paired, crit) := by
  classical
  conv_lhs => unfold runLowerStarLoop
  simp only [dite_eq_left hsub, dite_eq_right hpq1, dite_eq_right hpq0]
private lemma runLowerStarLoop_eq_stop [DecidableEq (Subcube ι)]
    (g : (ι → Bool) → ℝ) (L used pqOne pqZero : Finset (Subcube ι))
    (paired : Finset (CubicalCellPair ι)) (crit : Finset (Subcube ι))
    (hsub : ¬ (pqOne ⊆ L \ used ∧ pqZero ⊆ L \ used)) :
    runLowerStarLoop g L used pqOne pqZero paired crit = (paired, crit) := by
  classical
  conv_lhs => unfold runLowerStarLoop
  simp only [dite_eq_right hsub]
private lemma runLowerStarLoop_subst [DecidableEq (Subcube ι)] (g : (ι → Bool) → ℝ)
    (L : Finset (Subcube ι)) {u₁ u₂ p1₁ p1₂ p0₁ p0₂ : Finset (Subcube ι)}
    {pa₁ pa₂ : Finset (CubicalCellPair ι)} (cr : Finset (Subcube ι))
    (hu : u₁ = u₂) (hp1 : p1₁ = p1₂) (hp0 : p0₁ = p0₂) (hpa : pa₁ = pa₂) :
    runLowerStarLoop g L u₁ p1₁ p0₁ pa₁ cr = runLowerStarLoop g L u₂ p1₂ p0₂ pa₂ cr := by
  subst hu hp1 hp0 hpa; rfl

/-- Initializes and executes the `ProcessLowerStars` priority queues on a finite lower-star
finset `L` rooted at vertex `x`. -/
noncomputable def runLowerStarFinset [DecidableEq (Subcube ι)] (g : (ι → Bool) → ℝ)
    (x : ι → Bool) (L : Finset (Subcube ι)) :
    Finset (CubicalCellPair ι) × Finset (Subcube ι) := by
  classical
  let vx := Subcube.vertex x
  let cells1 := L.filter fun σ ↦ σ.dim = 1
  exact if hvx : vx ∈ L then
    if h1 : cells1.Nonempty then
      let τ₀ := minCellByG g cells1 h1
      if hpair : vx ≤ τ₀ ∧ τ₀.dim = vx.dim + 1 then
        let p₀ : CubicalCellPair ι := ⟨vx, τ₀, hpair.1, hpair.2⟩
        let used₀ : Finset (Subcube ι) := insert vx {τ₀}
        let pqZero₀ := cells1.erase τ₀
        let pqOne₀ := readyCofacesIn L used₀ τ₀
        runLowerStarLoop g L used₀ pqOne₀ pqZero₀ {p₀} ∅
      else (∅, ∅)
    else (∅, {vx})
  else (∅, ∅)

theorem runLowerStarFinset_of_nonempty [DecidableEq (Subcube ι)] (g : (ι → Bool) → ℝ)
    (x : ι → Bool) (L : Finset (Subcube ι)) (hvx : Subcube.vertex x ∈ L)
    (h1 : (L.filter fun σ ↦ σ.dim = 1).Nonempty)
    (hpair : Subcube.vertex x ≤ minCellByG g (L.filter fun σ ↦ σ.dim = 1) h1 ∧
      (minCellByG g (L.filter fun σ ↦ σ.dim = 1) h1).dim = (Subcube.vertex x).dim + 1) :
    runLowerStarFinset g x L =
      let τ₀ := minCellByG g (L.filter fun σ ↦ σ.dim = 1) h1
      let used₀ : Finset (Subcube ι) := insert (Subcube.vertex x) {τ₀}
      runLowerStarLoop g L used₀ (readyCofacesIn L used₀ τ₀)
        ((L.filter fun σ ↦ σ.dim = 1).erase τ₀)
        {⟨Subcube.vertex x, τ₀, hpair.1, hpair.2⟩} ∅ := by
  classical
  unfold runLowerStarFinset
  dsimp only
  simp only [dite_eq_left hvx, dite_eq_left h1, dite_eq_left hpair]

theorem runLowerStarFinset_of_not_nonempty [DecidableEq (Subcube ι)] (g : (ι → Bool) → ℝ)
    (x : ι → Bool) (L : Finset (Subcube ι)) (hvx : Subcube.vertex x ∈ L)
    (h1 : ¬ (L.filter fun σ ↦ σ.dim = 1).Nonempty) :
    runLowerStarFinset g x L = (∅, {Subcube.vertex x}) := by
  classical
  unfold runLowerStarFinset
  dsimp only
  simp only [dite_eq_left hvx, dite_eq_right h1]
private theorem runLowerStarLoop_congr [DecidableEq (Subcube ι)] {g₁ g₂ : (ι → Bool) → ℝ}
    (L used pqOne pqZero : Finset (Subcube ι))
    (paired : Finset (CubicalCellPair ι)) (crit : Finset (Subcube ι))
    (hinj : Set.InjOn (cellSignature g₁) L)
    (hagree : ∀ c ∈ L, ∀ y ∈ c.verts, g₁ y = g₂ y) :
    runLowerStarLoop g₁ L used pqOne pqZero paired crit =
      runLowerStarLoop g₂ L used pqOne pqZero paired crit := by
  have haux : ∀ (n : ℕ) (u p1 p0 : Finset (Subcube ι))
      (pa : Finset (CubicalCellPair ι)) (cr : Finset (Subcube ι)),
      (L \ u).card * (L.card + 1) + p1.card ≤ n →
      runLowerStarLoop g₁ L u p1 p0 pa cr = runLowerStarLoop g₂ L u p1 p0 pa cr := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro u p1 p0 pa cr hn
      by_cases hsub : p1 ⊆ L \ u ∧ p0 ⊆ L \ u
      · by_cases hpq1 : p1.Nonempty
        · have hpq1_sub : (p1 : Set (Subcube ι)) ⊆ L :=
            fun z hz ↦ (Finset.mem_sdiff.mp (hsub.1 hz)).1
          have hmin : minCellByG g₁ p1 hpq1 = minCellByG g₂ p1 hpq1 :=
            minCellByG_congr hpq1 (hinj.mono hpq1_sub) fun c hc y hy ↦ hagree c (hpq1_sub hc) y hy
          by_cases hcard : (unpairedFacesIn L u (minCellByG g₁ p1 hpq1)).card = 1
          · have hcard2 : (unpairedFacesIn L u (minCellByG g₂ p1 hpq1)).card = 1 := hmin ▸ hcard
            have hp1ne : (unpairedFacesIn L u (minCellByG g₁ p1 hpq1)).Nonempty :=
              Finset.card_pos.mp (hcard ▸ Nat.one_pos)
            have hp2ne : (unpairedFacesIn L u (minCellByG g₂ p1 hpq1)).Nonempty :=
              Finset.card_pos.mp (hcard2 ▸ Nat.one_pos)
            have hσ2 : Classical.choose hp2ne = Classical.choose hp1ne :=
              choose_eq_of_iff hp2ne hp1ne fun z ↦ by rw [hmin]
            by_cases hpair : Classical.choose hp1ne ≤ minCellByG g₁ p1 hpq1 ∧
                (minCellByG g₁ p1 hpq1).dim = (Classical.choose hp1ne).dim + 1
            · have hpair2 : Classical.choose hp2ne ≤ minCellByG g₂ p1 hpq1 ∧
                  (minCellByG g₂ p1 hpq1).dim = (Classical.choose hp2ne).dim + 1 := by
                rw [hσ2, ← hmin]; exact hpair
              rw [runLowerStarLoop_eq_step1a g₁ L u p1 p0 pa cr hsub hpq1 hcard hpair,
                runLowerStarLoop_eq_step1a g₂ L u p1 p0 pa cr hsub hpq1 hcard2 hpair2]
              have hσmem := (mem_unpairedFacesIn _).mp (Classical.choose_spec hp1ne)
              have hcardU := card_sdiff_insert_two_lt L u
                (Classical.choose hp1ne) (minCellByG g₁ p1 hpq1) hσmem.1 hσmem.2.2.2
              set σ₁ := Classical.choose hp1ne; set τ₁ := minCellByG g₁ p1 hpq1
              have hcardP : (((p1.erase τ₁).erase σ₁) ∪
                  readyCofacesIn L (insert σ₁ (insert τ₁ u)) σ₁ ∪
                  readyCofacesIn L (insert σ₁ (insert τ₁ u)) τ₁).card ≤ L.card := by
                refine Finset.card_le_card fun z hz ↦ ?_
                simp only [Finset.mem_union, mem_readyCofacesIn] at hz
                rcases hz with (hz | hz) | hz
                · exact (Finset.mem_sdiff.mp
                    (hsub.1 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz)))).1
                · exact hz.1
                · exact hz.1
              have hrec := ih _ (by nlinarith) (insert σ₁ (insert τ₁ u))
                (((p1.erase τ₁).erase σ₁) ∪ readyCofacesIn L (insert σ₁ (insert τ₁ u)) σ₁ ∪
                  readyCofacesIn L (insert σ₁ (insert τ₁ u)) τ₁)
                (p0.erase σ₁) (insert ⟨σ₁, τ₁, hpair.1, hpair.2⟩ pa) cr le_rfl
              exact hrec.trans (runLowerStarLoop_subst g₂ L cr (by rw [hσ2, ← hmin])
                (by simp_rw [hσ2, ← hmin]) (by rw [hσ2])
                (by congr 1; ext1 <;> [exact hσ2.symm; exact hmin]))
            · have hpair2 : ¬ (Classical.choose hp2ne ≤ minCellByG g₂ p1 hpq1 ∧
                  (minCellByG g₂ p1 hpq1).dim = (Classical.choose hp2ne).dim + 1) := by
                rw [hσ2, ← hmin]; exact hpair
              rw [runLowerStarLoop_eq_step1a_neg g₁ L u p1 p0 pa cr hsub hpq1 hcard hpair,
                runLowerStarLoop_eq_step1a_neg g₂ L u p1 p0 pa cr hsub hpq1 hcard2 hpair2]
          · have hcard2 : (unpairedFacesIn L u (minCellByG g₂ p1 hpq1)).card ≠ 1 := hmin ▸ hcard
            rw [runLowerStarLoop_eq_step1b g₁ L u p1 p0 pa cr hsub hpq1 hcard,
              runLowerStarLoop_eq_step1b g₂ L u p1 p0 pa cr hsub hpq1 hcard2, ← hmin]
            have hlt := Finset.card_erase_lt_of_mem (minCellByG_mem (g := g₁) hpq1)
            exact ih _ (by omega) _ _ _ _ _ le_rfl
        · by_cases hpq0 : p0.Nonempty
          · have hpq0_sub : (p0 : Set (Subcube ι)) ⊆ L :=
              fun z hz ↦ (Finset.mem_sdiff.mp (hsub.2 hz)).1
            have hmin : minCellByG g₁ p0 hpq0 = minCellByG g₂ p0 hpq0 :=
              minCellByG_congr hpq0 (hinj.mono hpq0_sub)
                fun c hc y hy ↦ hagree c (hpq0_sub hc) y hy
            rw [runLowerStarLoop_eq_step2 g₁ L u p1 p0 pa cr hsub hpq1 hpq0,
              runLowerStarLoop_eq_step2 g₂ L u p1 p0 pa cr hsub hpq1 hpq0, ← hmin]
            have hδmem := Finset.mem_sdiff.mp (hsub.2 (minCellByG_mem (g := g₁) hpq0))
            have hcardU := card_sdiff_insert_one_lt L u (minCellByG g₁ p0 hpq0) hδmem.1 hδmem.2
            have hcardP : (readyCofacesIn L (insert (minCellByG g₁ p0 hpq0) u)
                (minCellByG g₁ p0 hpq0)).card ≤ L.card :=
              Finset.card_le_card fun z hz ↦ ((mem_readyCofacesIn z).mp hz).1
            exact ih _ (by nlinarith) _ _ _ _ _ le_rfl
          · rw [runLowerStarLoop_eq_done g₁ L u p1 p0 pa cr hsub hpq1 hpq0,
              runLowerStarLoop_eq_done g₂ L u p1 p0 pa cr hsub hpq1 hpq0]
      · rw [runLowerStarLoop_eq_stop g₁ L u p1 p0 pa cr hsub,
          runLowerStarLoop_eq_stop g₂ L u p1 p0 pa cr hsub]
  exact haux _ used pqOne pqZero paired crit le_rfl
private theorem runLowerStarFinset_congr [DecidableEq (Subcube ι)] {g₁ g₂ : (ι → Bool) → ℝ}
    (x : ι → Bool) (L : Finset (Subcube ι)) (hinj : Set.InjOn (cellSignature g₁) L)
    (hagree : ∀ c ∈ L, ∀ y ∈ c.verts, g₁ y = g₂ y) :
    runLowerStarFinset g₁ x L = runLowerStarFinset g₂ x L := by
  classical
  unfold runLowerStarFinset; dsimp only
  by_cases hvx : Subcube.vertex x ∈ L
  · rw [dite_eq_left hvx, dite_eq_left hvx]
    by_cases h1 : (L.filter fun σ ↦ σ.dim = 1).Nonempty
    · rw [dite_eq_left h1, dite_eq_left h1]
      have h1_sub : ((L.filter fun σ ↦ σ.dim = 1) : Set (Subcube ι)) ⊆ L :=
        fun z hz ↦ (Finset.mem_filter.mp hz).1
      have hmin := minCellByG_congr h1 (hinj.mono h1_sub) fun c hc y hy ↦ hagree c (h1_sub hc) y hy
      by_cases hpair₁ : Subcube.vertex x ≤ minCellByG g₁ (L.filter fun σ ↦ σ.dim = 1) h1 ∧
          (minCellByG g₁ (L.filter fun σ ↦ σ.dim = 1) h1).dim = (Subcube.vertex x).dim + 1
      · have hpair₂ : Subcube.vertex x ≤ minCellByG g₂ (L.filter fun σ ↦ σ.dim = 1) h1 ∧
            (minCellByG g₂ (L.filter fun σ ↦ σ.dim = 1) h1).dim = (Subcube.vertex x).dim + 1 :=
          hmin ▸ hpair₁
        rw [dite_eq_left hpair₁, dite_eq_left hpair₂]
        exact (runLowerStarLoop_congr L _ _ _ _ _ hinj hagree).trans
          (runLowerStarLoop_subst g₂ L ∅ (by rw [hmin]) (by rw [hmin]) (by rw [hmin])
            (by congr 1; ext1 <;> [rfl; exact hmin]))
      · have hpair₂ : ¬ (Subcube.vertex x ≤ minCellByG g₂ (L.filter fun σ ↦ σ.dim = 1) h1 ∧
            (minCellByG g₂ (L.filter fun σ ↦ σ.dim = 1) h1).dim = (Subcube.vertex x).dim + 1) :=
          hmin ▸ hpair₁
        rw [dite_eq_right hpair₁, dite_eq_right hpair₂]
    · rw [dite_eq_right h1, dite_eq_right h1]
  · rw [dite_eq_right hvx, dite_eq_right hvx]

private structure LoopInv [DecidableEq (Subcube ι)] (L used pqOne pqZero : Finset (Subcube ι))
    (paired : Finset (CubicalCellPair ι)) (crit : Finset (Subcube ι)) : Prop where
  used_sub : used ⊆ L
  crit_sub : crit ⊆ used
  usedCells_sub : usedCellsFinset paired ⊆ used
  used_eq : used = usedCellsFinset paired ∪ crit
  disjoint_used_crit : Disjoint (usedCellsFinset paired) crit
  paired_in_L : ∀ p ∈ paired, p.face ∈ L ∧ p.coface ∈ L
  face_inj : ∀ ⦃p₁ p₂ : CubicalCellPair ι⦄, p₁ ∈ paired → p₂ ∈ paired → p₁.face = p₂.face → p₁ = p₂
  coface_inj : ∀ ⦃p₁ p₂ : CubicalCellPair ι⦄,
    p₁ ∈ paired → p₂ ∈ paired → p₁.coface = p₂.coface → p₁ = p₂
  disjoint_face_coface : ∀ ⦃p₁ p₂ : CubicalCellPair ι⦄,
    p₁ ∈ paired → p₂ ∈ paired → p₁.face ≠ p₂.coface
  closed_faces : ∀ u ∈ used, ∀ p ∈ paired, ∀ v ∈ L,
    u = p.face → v ≤ p.coface → p.coface.dim = v.dim + 1 → v ≠ p.face → v ∈ used
  acyclic : ∀ a : Subcube ι, ¬ Relation.TransGen (fun u v : Subcube ι ↦
    ∃ p ∈ paired, u = p.face ∧ v ≤ p.coface ∧ p.coface.dim = v.dim + 1 ∧ v ≠ p.face) a a
  pqOne_sub : pqOne ⊆ L \ used
  pqZero_sub : pqZero ⊆ L \ used
  disjoint_pq : Disjoint pqOne pqZero
  pqOne_card_le : ∀ τ ∈ pqOne, (unpairedFacesIn L used τ).card ≤ 1
  pqZero_card_eq : ∀ γ ∈ pqZero, (unpairedFacesIn L used γ).card = 0
  complete_le_one : ∀ γ ∈ L \ used, (unpairedFacesIn L used γ).card ≤ 1 →
    ((unpairedFacesIn L used γ).card = 1 → γ ∈ pqOne) ∧
    ((unpairedFacesIn L used γ).card = 0 → γ ∈ pqOne ∪ pqZero)
private lemma exists_codimOne_face_in_lowerStar {K : CubicalComplex ι} {g : (ι → Bool) → ℝ}
    {x : ι → Bool} {τ : Subcube ι} (hτ : τ ∈ lowerStar K g x) (hdim : 1 ≤ τ.dim) :
    ∃ ν ∈ lowerStar K g x, ν ≤ τ ∧ τ.dim = ν.dim + 1 := by
  classical
  have hfin := K.isFiniteDim_of_mem hτ.1
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (by rw [hfin.card_freeFinset]; omega)
  rw [Subcube.mem_freeFinset_iff] at hi
  have hντ : τ.facet i (x i) ≤ τ := Subcube.facet_le_of_mem_freeSet hi (x i)
  refine ⟨τ.facet i (x i), ⟨K.mem_of_le hτ.1 hντ, fun j b hj ↦ ?_,
    fun y hy ↦ hτ.2.2 y (Subcube.le_iff_verts_subset.mp hντ hy)⟩,
    hντ, (hfin.dim_facet_of_mem_freeSet hi (x i)).symm⟩
  by_cases hji : j = i
  · subst hji
    rw [Subcube.facet_apply_self] at hj; exact Option.some.inj hj
  · rw [Subcube.facet_apply_of_ne hji] at hj
    exact hτ.2.1 j b hj
private lemma exists_two_codimOne_faces_in_lowerStar {K : CubicalComplex ι} {g : (ι → Bool) → ℝ}
    {x : ι → Bool} {τ : Subcube ι} (hτ : τ ∈ lowerStar K g x) (hdim : 2 ≤ τ.dim) :
    ∃ ν₁ ∈ lowerStar K g x, ∃ ν₂ ∈ lowerStar K g x,
      ν₁ ≠ ν₂ ∧ ν₁ ≤ τ ∧ τ.dim = ν₁.dim + 1 ∧ ν₂ ≤ τ ∧ τ.dim = ν₂.dim + 1 := by
  classical
  have hfin := K.isFiniteDim_of_mem hτ.1
  obtain ⟨i₁, hi₁, i₂, hi₂, hne⟩ := Finset.one_lt_card.mp (by rw [hfin.card_freeFinset]; omega)
  have hf₁ : i₁ ∈ τ.freeSet := by simpa using hi₁
  have hf₂ : i₂ ∈ τ.freeSet := by simpa using hi₂
  have hmem : ∀ (i : ι) (hi : i ∈ τ.freeSet), τ.facet i (x i) ∈ lowerStar K g x ∧
      τ.facet i (x i) ≤ τ ∧ τ.dim = (τ.facet i (x i)).dim + 1 := by
    intro i hi
    have hle : τ.facet i (x i) ≤ τ := Subcube.facet_le_of_mem_freeSet hi (x i)
    refine ⟨⟨K.mem_of_le hτ.1 hle, fun j b hj ↦ ?_,
      fun y hy ↦ hτ.2.2 y (Subcube.le_iff_verts_subset.mp hle hy)⟩, hle,
      (hfin.dim_facet_of_mem_freeSet hi (x i)).symm⟩
    by_cases hji : j = i
    · subst hji
      rw [Subcube.facet_apply_self] at hj; exact Option.some.inj hj
    · rw [Subcube.facet_apply_of_ne hji] at hj
      exact hτ.2.1 j b hj
  refine ⟨τ.facet i₁ (x i₁), (hmem i₁ hf₁).1, τ.facet i₂ (x i₂), (hmem i₂ hf₂).1,
    fun heq ↦ ?_, (hmem i₁ hf₁).2.1, (hmem i₁ hf₁).2.2, (hmem i₂ hf₂).2.1, (hmem i₂ hf₂).2.2⟩
  have h1 := Subcube.facet_apply_self τ i₁ (x i₁)
  have h2 := @Subcube.facet_apply_of_ne ι τ i₂ i₁ hne (x i₂)
  have hfree : τ i₁ = none := hf₁
  rw [heq, h2, hfree] at h1
  cases h1
private lemma acyc_insert [DecidableEq (Subcube ι)]
    {L : Finset (Subcube ι)} {paired : Finset (CubicalCellPair ι)}
    {p₀ : CubicalCellPair ι} {used : Finset (Subcube ι)}
    (husedCells : usedCellsFinset paired ⊆ used) (hp₀L : p₀.face ∈ L ∧ p₀.coface ∈ L)
    (hpL : ∀ p ∈ paired, p.face ∈ L ∧ p.coface ∈ L) (hface_not : p₀.face ∉ used)
    (hclosed : ∀ u ∈ used, ∀ p ∈ paired, ∀ v ∈ L,
      u = p.face → v ≤ p.coface → p.coface.dim = v.dim + 1 → v ≠ p.face → v ∈ used)
    (hstep_p₀ : ∀ v ∈ L, v ≤ p₀.coface → p₀.coface.dim = v.dim + 1 → v ≠ p₀.face → v ∈ used)
    (hacyc : ∀ a : Subcube ι, ¬ Relation.TransGen (fun u v : Subcube ι ↦
      ∃ p ∈ paired, u = p.face ∧ v ≤ p.coface ∧ p.coface.dim = v.dim + 1 ∧ v ≠ p.face) a a) :
    ∀ a : Subcube ι, ¬ Relation.TransGen (fun u v : Subcube ι ↦
      ∃ p ∈ insert p₀ paired, u = p.face ∧ v ≤ p.coface ∧ p.coface.dim = v.dim + 1 ∧ v ≠ p.face)
        a a := by
  let S : Finset (CubicalCellPair ι) → Subcube ι → Subcube ι → Prop := fun P u v ↦
    ∃ p ∈ P, u = p.face ∧ v ≤ p.coface ∧ p.coface.dim = v.dim + 1 ∧ v ≠ p.face
  have hpL' : ∀ p ∈ insert p₀ paired, p.face ∈ L := fun p hp ↦
    (Finset.mem_insert.mp hp).elim (fun h ↦ h ▸ hp₀L.1) (fun h ↦ (hpL p h).1)
  have htrap : ∀ u v : Subcube ι, u ∈ used → v ∈ L → S (insert p₀ paired) u v →
      S paired u v ∧ v ∈ used := fun u v hu hvL ⟨p, hp, hu_eq, hvle, hdim, hvne⟩ ↦
    (Finset.mem_insert.mp hp).elim (fun h ↦ (hface_not (h ▸ hu_eq ▸ hu)).elim)
      (fun hp_old ↦ ⟨⟨p, hp_old, hu_eq, hvle, hdim, hvne⟩,
        hclosed u hu p hp_old v hvL hu_eq hvle hdim hvne⟩)
  have htrap_tg : ∀ u w : Subcube ι, u ∈ used → w ∈ L →
      Relation.TransGen (S (insert p₀ paired)) u w →
      Relation.TransGen (S paired) u w ∧ w ∈ used := by
    intro u w hu hwL huw
    induction huw using Relation.TransGen.head_induction_on with
    | single h1 =>
      obtain ⟨hsp, hw⟩ := htrap _ w hu hwL h1
      exact ⟨Relation.TransGen.single hsp, hw⟩
    | head hac hcw ih =>
      obtain ⟨hsp, hc⟩ := htrap _ _ hu (by
        rcases transGen_head_elim hcw with h | ⟨_, h, _⟩ <;>
          [obtain ⟨p, hp, hce, _⟩ := h; obtain ⟨p, hp, hce, _⟩ := h] <;> exact hce ▸ hpL' p hp) hac
      obtain ⟨hcb, hw⟩ := ih hc
      exact ⟨Relation.TransGen.head hsp hcb, hw⟩
  intro a haa
  have haL : a ∈ L := by
    rcases transGen_head_elim haa with h | ⟨_, h, _⟩ <;>
      [obtain ⟨p, hp, ha, _⟩ := h; obtain ⟨p, hp, ha, _⟩ := h] <;>
      exact ha ▸ hpL' p hp
  rcases transGen_head_elim haa with h | ⟨b, hab, hba⟩
  · obtain ⟨q, _, hfa, _, _, hne⟩ := h
    exact hne hfa
  · obtain ⟨q, hq, hfa, hble, hbdim, hbne⟩ := hab
    have hbL : b ∈ L := by
      rcases transGen_head_elim hba with h2 | ⟨_, h2, _⟩ <;>
        [obtain ⟨q2, hq2, hb2, _⟩ := h2; obtain ⟨q2, hq2, hb2, _⟩ := h2] <;>
        exact hb2 ▸ hpL' q2 hq2
    rcases Finset.mem_insert.mp hq with rfl | hq_old
    · exact hface_not (hfa ▸ (htrap_tg b a (hstep_p₀ b hbL hble hbdim hbne) haL hba).2)
    · have haus : a ∈ used :=
        hfa ▸ husedCells ((mem_usedCellsFinset_iff paired q.face).mpr ⟨q, hq_old, Or.inl rfl⟩)
      have haa' : Relation.TransGen (S (insert p₀ paired)) a a :=
        Relation.TransGen.head ⟨q, Finset.mem_insert_of_mem hq_old, hfa, hble, hbdim, hbne⟩ hba
      exact hacyc a (htrap_tg a a haus haL haa').1
private theorem loopInv_step1a [DecidableEq (Subcube ι)]
    (L : Finset (Subcube ι)) {g : (ι → Bool) → ℝ}
    {used pqOne pqZero : Finset (Subcube ι)} {paired : Finset (CubicalCellPair ι)}
    {crit : Finset (Subcube ι)}
    (hinv : LoopInv L used pqOne pqZero paired crit)
    (hpq1 : pqOne.Nonempty)
    (hcard : (unpairedFacesIn L used (minCellByG g pqOne hpq1)).card = 1)
    (hpair : Classical.choose (Finset.card_pos.mp (hcard ▸ Nat.one_pos)) ≤ minCellByG g pqOne hpq1 ∧
      (minCellByG g pqOne hpq1).dim =
        (Classical.choose (Finset.card_pos.mp (hcard ▸ Nat.one_pos))).dim + 1) :
    let τ := minCellByG g pqOne hpq1
    let σ := Classical.choose (Finset.card_pos.mp (hcard ▸ Nat.one_pos))
    let p : CubicalCellPair ι := ⟨σ, τ, hpair.1, hpair.2⟩
    let used' := insert σ (insert τ used)
    let pqOne'' := ((pqOne.erase τ).erase σ) ∪ readyCofacesIn L used' σ ∪ readyCofacesIn L used' τ
    let pqZero' := pqZero.erase σ
    LoopInv L used' pqOne'' pqZero' (insert p paired) crit := by
  classical
  intro τ σ p used' pqOne'' pqZero'
  have hfacesNe : (unpairedFacesIn L used τ).Nonempty := Finset.card_pos.mp (hcard ▸ Nat.one_pos)
  have hσspec := (mem_unpairedFacesIn σ).mp (Classical.choose_spec hfacesNe)
  have hσL : σ ∈ L := hσspec.1
  have hσdim : τ.dim = σ.dim + 1 := hσspec.2.2.1
  have hσnot : σ ∉ used := hσspec.2.2.2
  have hτmem : τ ∈ pqOne := minCellByG_mem hpq1
  have hτsdiff := hinv.pqOne_sub hτmem
  have hτL : τ ∈ L := (Finset.mem_sdiff.mp hτsdiff).1
  have hτnot : τ ∉ used := (Finset.mem_sdiff.mp hτsdiff).2
  have hστne : σ ≠ τ := fun h ↦ by rw [h] at hσdim; omega
  have huniq : ∀ v ∈ unpairedFacesIn L used τ, v = σ := fun v hv ↦
    Finset.card_le_one.mp hcard.le v hv σ (Classical.choose_spec hfacesNe)
  have hused'_sub : used' ⊆ L := fun z hz ↦ by
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hσL
    · rcases Finset.mem_insert.mp hz with rfl | hz <;> [exact hτL; exact hinv.used_sub hz]
  have hcrit'_sub : crit ⊆ used' := fun z hz ↦
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hinv.crit_sub hz))
  have husedCells'_sub : usedCellsFinset (insert p paired) ⊆ used' := fun z hz ↦ by
    rw [mem_usedCellsFinset_iff] at hz
    rcases hz with ⟨q, hq, hzq⟩
    obtain rfl | hqp := Finset.mem_insert.mp hq
    · rcases hzq with rfl | rfl
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (hinv.usedCells_sub ((mem_usedCellsFinset_iff paired z).mpr ⟨q, hqp, hzq⟩)))
  have hused'_eq : used' = usedCellsFinset (insert p paired) ∪ crit := by
    ext z; simp only [used', Finset.mem_insert, Finset.mem_union]
    rw [mem_usedCellsFinset_iff]
    constructor
    · rintro (rfl | rfl | hz)
      · exact Or.inl ⟨p, Finset.mem_insert_self p paired, Or.inl rfl⟩
      · exact Or.inl ⟨p, Finset.mem_insert_self p paired, Or.inr rfl⟩
      · have hz' := hinv.used_eq ▸ hz
        rw [Finset.mem_union, mem_usedCellsFinset_iff] at hz'
        rcases hz' with ⟨q, hq, hzq⟩ | hzc
        · exact Or.inl ⟨q, Finset.mem_insert_of_mem hq, hzq⟩
        · exact Or.inr hzc
    · rintro (⟨q, hq, hzq⟩ | hzc)
      · obtain rfl | hqp := Finset.mem_insert.mp hq
        · rcases hzq with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr
            (hinv.usedCells_sub ((mem_usedCellsFinset_iff paired z).mpr ⟨q, hqp, hzq⟩)))
      · exact Or.inr (Or.inr (hinv.crit_sub hzc))
  have hdisj_uc : Disjoint (usedCellsFinset (insert p paired)) crit := by
    rw [Finset.disjoint_left]
    intro z hz hzc
    have hzu : z ∈ used := hinv.crit_sub hzc
    rw [mem_usedCellsFinset_iff] at hz
    rcases hz with ⟨q, hq, hzq⟩
    obtain rfl | hqp := Finset.mem_insert.mp hq
    · rcases hzq with rfl | rfl <;> [exact hσnot hzu; exact hτnot hzu]
    · exact Finset.disjoint_left.mp hinv.disjoint_used_crit
        ((mem_usedCellsFinset_iff paired z).mpr ⟨q, hqp, hzq⟩) hzc
  have hq_in_used : ∀ q ∈ paired, q.face ∈ used ∧ q.coface ∈ used := fun q hq ↦
    ⟨hinv.usedCells_sub ((mem_usedCellsFinset_iff paired q.face).mpr ⟨q, hq, Or.inl rfl⟩),
     hinv.usedCells_sub ((mem_usedCellsFinset_iff paired q.coface).mpr ⟨q, hq, Or.inr rfl⟩)⟩
  have hface_inj : ∀ ⦃p₁ p₂ : CubicalCellPair ι⦄,
      p₁ ∈ insert p paired → p₂ ∈ insert p paired → p₁.face = p₂.face → p₁ = p₂ := by
    intro p₁ p₂ hp₁ hp₂ heq
    obtain rfl | hp₁' := Finset.mem_insert.mp hp₁ <;>
      obtain rfl | hp₂' := Finset.mem_insert.mp hp₂
    · rfl
    · have hf := (hq_in_used p₂ hp₂').1
      rw [← heq] at hf; exact (hσnot hf).elim
    · have hf := (hq_in_used p₁ hp₁').1
      rw [heq] at hf; exact (hσnot hf).elim
    · exact hinv.face_inj hp₁' hp₂' heq
  have hcoface_inj : ∀ ⦃p₁ p₂ : CubicalCellPair ι⦄,
      p₁ ∈ insert p paired → p₂ ∈ insert p paired → p₁.coface = p₂.coface → p₁ = p₂ := by
    intro p₁ p₂ hp₁ hp₂ heq
    obtain rfl | hp₁' := Finset.mem_insert.mp hp₁ <;>
      obtain rfl | hp₂' := Finset.mem_insert.mp hp₂
    · rfl
    · have hc := (hq_in_used p₂ hp₂').2
      rw [← heq] at hc; exact (hτnot hc).elim
    · have hc := (hq_in_used p₁ hp₁').2
      rw [heq] at hc; exact (hτnot hc).elim
    · exact hinv.coface_inj hp₁' hp₂' heq
  have hdisj_fc : ∀ ⦃p₁ p₂ : CubicalCellPair ι⦄,
      p₁ ∈ insert p paired → p₂ ∈ insert p paired → p₁.face ≠ p₂.coface := by
    intro p₁ p₂ hp₁ hp₂ heq
    obtain rfl | hp₁' := Finset.mem_insert.mp hp₁ <;>
      obtain rfl | hp₂' := Finset.mem_insert.mp hp₂
    · exact hστne heq
    · have hc := (hq_in_used p₂ hp₂').2
      rw [← heq] at hc; exact hσnot hc
    · have hf := (hq_in_used p₁ hp₁').1
      rw [heq] at hf; exact hτnot hf
    · exact hinv.disjoint_face_coface hp₁' hp₂' heq
  have hstep_p : ∀ v ∈ L, v ≤ p.coface → p.coface.dim = v.dim + 1 → v ≠ p.face → v ∈ used := by
    intro v hvL hvle hdim hvne
    by_contra hvnot
    exact hvne (huniq v ((mem_unpairedFacesIn v).mpr ⟨hvL, hvle, hdim, hvnot⟩))
  have hclosed' : ∀ u ∈ used', ∀ q ∈ insert p paired, ∀ v ∈ L,
      u = q.face → v ≤ q.coface → q.coface.dim = v.dim + 1 → v ≠ q.face → v ∈ used' := by
    intro u _ q hq v hvL hu_eq hvle hdim hvne
    obtain rfl | hqp := Finset.mem_insert.mp hq
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hstep_p v hvL hvle hdim hvne))
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (hinv.closed_faces u (hu_eq ▸ (hq_in_used q hqp).1) q hqp v hvL hu_eq hvle hdim hvne))
  have hacyc' := acyc_insert hinv.usedCells_sub ⟨hσL, hτL⟩ hinv.paired_in_L hσnot
    hinv.closed_faces hstep_p hinv.acyclic
  have hpqOne''_sub : pqOne'' ⊆ L \ used' := by
    intro γ hγ
    simp only [pqOne'', Finset.mem_union, mem_readyCofacesIn] at hγ
    rcases hγ with (hγ | hγ) | hγ
    · have hneσ : γ ≠ σ := Finset.ne_of_mem_erase hγ
      have hγ' := Finset.mem_of_mem_erase hγ
      have hneτ : γ ≠ τ := Finset.ne_of_mem_erase hγ'
      have hmem := hinv.pqOne_sub (Finset.mem_of_mem_erase hγ')
      rw [Finset.mem_sdiff] at hmem ⊢
      refine ⟨hmem.1, fun hu ↦ ?_⟩
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact hneσ rfl
      · rcases Finset.mem_insert.mp hu with rfl | hu
        · exact hneτ rfl
        · exact hmem.2 hu
    · exact Finset.mem_sdiff.mpr ⟨hγ.1, hγ.2.2.2.1⟩
    · exact Finset.mem_sdiff.mpr ⟨hγ.1, hγ.2.2.2.1⟩
  have hpqZero'_sub : pqZero' ⊆ L \ used' := by
    intro γ hγ
    have hmem := hinv.pqZero_sub (Finset.mem_of_mem_erase hγ)
    rw [Finset.mem_sdiff] at hmem ⊢
    refine ⟨hmem.1, fun hu ↦ ?_⟩
    rcases Finset.mem_insert.mp hu with rfl | hu
    · exact (Finset.ne_of_mem_erase hγ) rfl
    · rcases Finset.mem_insert.mp hu with rfl | hu
      · exact Finset.disjoint_left.mp hinv.disjoint_pq hτmem (Finset.mem_of_mem_erase hγ)
      · exact hmem.2 hu
  have hused_sub_used' : used ⊆ used' := fun z hz ↦
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz)
  have hpqZero'_card : ∀ γ ∈ pqZero', (unpairedFacesIn L used' γ).card = 0 := fun γ hγ ↦
    Nat.le_zero.mp ((Finset.card_le_card (unpairedFacesIn_mono_used L hused_sub_used' γ)).trans_eq
      (hinv.pqZero_card_eq γ (Finset.mem_of_mem_erase hγ)))
  have hdisj_pq' : Disjoint pqOne'' pqZero' := by
    rw [Finset.disjoint_left]
    intro γ hγ1 hγ0
    have h0 := hpqZero'_card γ hγ0
    simp only [pqOne'', Finset.mem_union, mem_readyCofacesIn] at hγ1
    rcases hγ1 with (hγ1 | hγ1) | hγ1
    · exact Finset.disjoint_left.mp hinv.disjoint_pq
        (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hγ1)) (Finset.mem_of_mem_erase hγ0)
    · omega
    · omega
  have hpqOne''_card : ∀ γ ∈ pqOne'', (unpairedFacesIn L used' γ).card ≤ 1 := by
    intro γ hγ
    simp only [pqOne'', Finset.mem_union, mem_readyCofacesIn] at hγ
    rcases hγ with (hγ | hγ) | hγ
    · exact (Finset.card_le_card (unpairedFacesIn_mono_used L hused_sub_used' γ)).trans
        (hinv.pqOne_card_le γ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hγ)))
    · exact hγ.2.2.2.2.le
    · exact hγ.2.2.2.2.le
  have hstep_diff : ∀ γ ∈ L \ used',
      ((unpairedFacesIn L used' γ).card = (unpairedFacesIn L used γ).card ∧
        ¬ (σ ≤ γ ∧ γ.dim = σ.dim + 1) ∧ ¬ (τ ≤ γ ∧ γ.dim = τ.dim + 1)) ∨
      ((unpairedFacesIn L used' γ).card + 1 = (unpairedFacesIn L used γ).card ∧
        ((σ ≤ γ ∧ γ.dim = σ.dim + 1) ∨ (τ ≤ γ ∧ γ.dim = τ.dim + 1))) := by
    intro γ hγ
    have hγL : γ ∈ L := (Finset.mem_sdiff.mp hγ).1
    have hγnot' : γ ∉ used' := (Finset.mem_sdiff.mp hγ).2
    have hγnot : γ ∉ used := fun h ↦ hγnot' (hused_sub_used' h)
    have hunp_eq : unpairedFacesIn L used' γ = ((unpairedFacesIn L used γ).erase τ).erase σ := by
      rw [unpairedFacesIn_insert, unpairedFacesIn_insert]
    have hnot_both : ¬ (τ ∈ unpairedFacesIn L used γ ∧ σ ∈ unpairedFacesIn L used γ) := by
      rintro ⟨hτu, hσu⟩
      simp only [mem_unpairedFacesIn] at hτu hσu
      omega
    by_cases hσf : σ ∈ unpairedFacesIn L used γ
    · have hcard1 : (unpairedFacesIn L used' γ).card + 1 = (unpairedFacesIn L used γ).card := by
        rw [hunp_eq, Finset.erase_eq_of_notMem fun h ↦ hnot_both ⟨h, hσf⟩]
        exact Finset.card_erase_add_one hσf
      simp only [mem_unpairedFacesIn] at hσf
      exact Or.inr ⟨hcard1, Or.inl ⟨hσf.2.1, hσf.2.2.1⟩⟩
    · have hσnf : σ ∉ (unpairedFacesIn L used γ).erase τ := fun h ↦ hσf (Finset.mem_of_mem_erase h)
      by_cases hτf : τ ∈ unpairedFacesIn L used γ
      · have hcard1 : (unpairedFacesIn L used' γ).card + 1 = (unpairedFacesIn L used γ).card := by
          rw [hunp_eq, Finset.erase_eq_of_notMem hσnf]; exact Finset.card_erase_add_one hτf
        simp only [mem_unpairedFacesIn] at hτf
        exact Or.inr ⟨hcard1, Or.inr ⟨hτf.2.1, hτf.2.2.1⟩⟩
      · have hcard0 : (unpairedFacesIn L used' γ).card = (unpairedFacesIn L used γ).card := by
          rw [hunp_eq, Finset.erase_eq_of_notMem hσnf, Finset.erase_eq_of_notMem hτf]
        exact Or.inl ⟨hcard0, fun ⟨h1, h2⟩ ↦ hσf ((mem_unpairedFacesIn σ).mpr ⟨hσL, h1, h2, hσnot⟩),
          fun ⟨h1, h2⟩ ↦ hτf ((mem_unpairedFacesIn τ).mpr ⟨hτL, h1, h2, hτnot⟩)⟩
  have hcomplete' : ∀ γ ∈ L \ used', (unpairedFacesIn L used' γ).card ≤ 1 →
      ((unpairedFacesIn L used' γ).card = 1 → γ ∈ pqOne'') ∧
      ((unpairedFacesIn L used' γ).card = 0 → γ ∈ pqOne'' ∪ pqZero') := by
    intro γ hγ _
    have hγL : γ ∈ L := (Finset.mem_sdiff.mp hγ).1
    have hγnot' : γ ∉ used' := (Finset.mem_sdiff.mp hγ).2
    have hγsdiff : γ ∈ L \ used := Finset.mem_sdiff.mpr ⟨hγL, fun h ↦ hγnot' (hused_sub_used' h)⟩
    have hneτ : γ ≠ τ := fun h ↦ hγnot' (h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have hneσ : γ ≠ σ := fun h ↦ hγnot' (h ▸ Finset.mem_insert_self _ _)
    rcases hstep_diff γ hγ with ⟨heq, _⟩ | ⟨hdrop, hfaces⟩
    · refine ⟨fun h1 ↦ ?_, fun h0 ↦ ?_⟩
      · have h1old : (unpairedFacesIn L used γ).card = 1 := heq ▸ h1
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_erase.mpr
          ⟨hneσ, Finset.mem_erase.mpr ⟨hneτ, (hinv.complete_le_one γ hγsdiff h1old.le).1 h1old⟩⟩))
      · have h0old : (unpairedFacesIn L used γ).card = 0 := heq ▸ h0
        rcases Finset.mem_union.mp
            ((hinv.complete_le_one γ hγsdiff (by omega)).2 h0old) with h1 | h0'
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_erase.mpr ⟨hneσ, Finset.mem_erase.mpr ⟨hneτ, h1⟩⟩)))
        · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hneσ, h0'⟩)
    · refine ⟨fun h1 ↦ ?_, fun h0 ↦ ?_⟩
      · rcases hfaces with ⟨hle, hdim⟩ | ⟨hle, hdim⟩
        · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
          rw [mem_readyCofacesIn]; exact ⟨hγL, hle, hdim, hγnot', h1⟩
        · refine Finset.mem_union_right _ ?_
          rw [mem_readyCofacesIn]; exact ⟨hγL, hle, hdim, hγnot', h1⟩
      · have h1old : (unpairedFacesIn L used γ).card = 1 := by omega
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_erase.mpr ⟨hneσ, Finset.mem_erase.mpr
            ⟨hneτ, (hinv.complete_le_one γ hγsdiff h1old.le).1 h1old⟩⟩)))
  refine ⟨hused'_sub, hcrit'_sub, husedCells'_sub, hused'_eq, hdisj_uc,
    fun q hq ↦ ?_, hface_inj, hcoface_inj, hdisj_fc, hclosed', hacyc', hpqOne''_sub,
    hpqZero'_sub, hdisj_pq', hpqOne''_card, hpqZero'_card, hcomplete'⟩
  obtain rfl | hqp := Finset.mem_insert.mp hq
  · exact ⟨hσL, hτL⟩
  · exact hinv.paired_in_L q hqp
private theorem loopInv_step1b [DecidableEq (Subcube ι)]
    (L : Finset (Subcube ι)) {g : (ι → Bool) → ℝ}
    {used pqOne pqZero : Finset (Subcube ι)} {paired : Finset (CubicalCellPair ι)}
    {crit : Finset (Subcube ι)}
    (hinv : LoopInv L used pqOne pqZero paired crit)
    (hpq1 : pqOne.Nonempty)
    (hcard : (unpairedFacesIn L used (minCellByG g pqOne hpq1)).card ≠ 1) :
    let τ := minCellByG g pqOne hpq1
    LoopInv L used (pqOne.erase τ) (insert τ pqZero) paired crit := by
  intro τ
  have hτmem : τ ∈ pqOne := minCellByG_mem hpq1
  have hτsdiff := hinv.pqOne_sub hτmem
  have hcard' : (unpairedFacesIn L used τ).card ≠ 1 := hcard
  have hτcard0 : (unpairedFacesIn L used τ).card = 0 := by
    have hle := hinv.pqOne_card_le τ hτmem; omega
  refine ⟨hinv.used_sub, hinv.crit_sub, hinv.usedCells_sub, hinv.used_eq, hinv.disjoint_used_crit,
    hinv.paired_in_L, hinv.face_inj, hinv.coface_inj, hinv.disjoint_face_coface,
    hinv.closed_faces, hinv.acyclic, (Finset.erase_subset _ _).trans hinv.pqOne_sub,
    Finset.insert_subset_iff.mpr ⟨hτsdiff, hinv.pqZero_sub⟩, ?_,
    fun γ hγ ↦ hinv.pqOne_card_le γ (Finset.mem_of_mem_erase hγ),
    fun γ hγ ↦ (Finset.mem_insert.mp hγ).elim (fun h ↦ h ▸ hτcard0) (hinv.pqZero_card_eq γ),
    fun γ hγ hle ↦ ?_⟩
  · rw [Finset.disjoint_left]
    intro γ hγ1 hγ0
    rcases Finset.mem_insert.mp hγ0 with rfl | hγ0
    · exact (Finset.ne_of_mem_erase hγ1) rfl
    · exact Finset.disjoint_left.mp hinv.disjoint_pq (Finset.mem_of_mem_erase hγ1) hγ0
  · have hcomp := hinv.complete_le_one γ hγ hle
    refine ⟨fun h1 ↦ Finset.mem_erase.mpr ⟨fun h ↦ hcard (by subst h; exact h1), hcomp.1 h1⟩,
      fun h0 ↦ ?_⟩
    by_cases hγτ : γ = τ
    · subst hγτ
      exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
    · rcases Finset.mem_union.mp (hcomp.2 h0) with h | h
      · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hγτ, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem h)
private theorem loopInv_step2 [DecidableEq (Subcube ι)]
    (L : Finset (Subcube ι)) {g : (ι → Bool) → ℝ}
    {used pqOne pqZero : Finset (Subcube ι)} {paired : Finset (CubicalCellPair ι)}
    {crit : Finset (Subcube ι)}
    (hinv : LoopInv L used pqOne pqZero paired crit)
    (hpq1 : ¬ pqOne.Nonempty) (hpq0 : pqZero.Nonempty) :
    let δ := minCellByG g pqZero hpq0
    let used' := insert δ used
    LoopInv L used' (readyCofacesIn L used' δ) (pqZero.erase δ) paired (insert δ crit) := by
  intro δ used'
  have hpq1_empty : pqOne = ∅ := Finset.not_nonempty_iff_eq_empty.mp hpq1
  have hδmem : δ ∈ pqZero := minCellByG_mem hpq0
  have hδsdiff := hinv.pqZero_sub hδmem
  have hδL : δ ∈ L := (Finset.mem_sdiff.mp hδsdiff).1
  have hδnot : δ ∉ used := (Finset.mem_sdiff.mp hδsdiff).2
  have hused'_eq : used' = usedCellsFinset paired ∪ insert δ crit := by
    ext z; simp only [used', Finset.mem_insert, Finset.mem_union]
    rw [hinv.used_eq, Finset.mem_union]
    tauto
  have hpqZero'_card : ∀ γ ∈ pqZero.erase δ, (unpairedFacesIn L used' γ).card = 0 := fun γ hγ ↦
    Nat.le_zero.mp ((Finset.card_le_card
      (unpairedFacesIn_mono_used L (Finset.subset_insert δ used) γ)).trans_eq
      (hinv.pqZero_card_eq γ (Finset.mem_of_mem_erase hγ)))
  refine ⟨Finset.insert_subset_iff.mpr ⟨hδL, hinv.used_sub⟩,
    Finset.insert_subset_insert δ hinv.crit_sub,
    hinv.usedCells_sub.trans (Finset.subset_insert δ used), hused'_eq,
    Finset.disjoint_insert_right.mpr
      ⟨fun h ↦ hδnot (hinv.usedCells_sub h), hinv.disjoint_used_crit⟩,
    hinv.paired_in_L, hinv.face_inj, hinv.coface_inj, hinv.disjoint_face_coface,
    fun u _ q hq v hvL hu_eq hvle hdim hvne ↦ Finset.mem_insert_of_mem (hinv.closed_faces u
      (hu_eq ▸ hinv.usedCells_sub
        ((mem_usedCellsFinset_iff paired q.face).mpr ⟨q, hq, Or.inl rfl⟩))
      q hq v hvL hu_eq hvle hdim hvne),
    hinv.acyclic,
    fun γ hγ ↦ by
      simp only [mem_readyCofacesIn] at hγ
      exact Finset.mem_sdiff.mpr ⟨hγ.1, hγ.2.2.2.1⟩,
    fun γ hγ ↦ by
      have hm := hinv.pqZero_sub (Finset.mem_of_mem_erase hγ)
      rw [Finset.mem_sdiff] at hm ⊢; exact ⟨hm.1, fun h ↦
        (Finset.mem_insert.mp h).elim (Finset.ne_of_mem_erase hγ) hm.2⟩,
    Finset.disjoint_left.mpr fun γ h1 h0 ↦ by
      have h0c := hpqZero'_card γ h0
      have h1c := ((mem_readyCofacesIn γ).mp h1).2.2.2.2
      rw [h0c] at h1c
      contradiction,
    fun γ hγ ↦ ((mem_readyCofacesIn γ).mp hγ).2.2.2.2.le,
    hpqZero'_card,
    fun γ hγ _ ↦ ?_⟩
  have hγL : γ ∈ L := (Finset.mem_sdiff.mp hγ).1
  have hγnot' : γ ∉ used' := (Finset.mem_sdiff.mp hγ).2
  have hγsdiff : γ ∈ L \ used :=
    Finset.mem_sdiff.mpr ⟨hγL, fun h ↦ hγnot' (Finset.mem_insert_of_mem h)⟩
  have hunp : unpairedFacesIn L used' γ = (unpairedFacesIn L used γ).erase δ :=
    unpairedFacesIn_insert L used δ γ
  by_cases hδf : δ ∈ unpairedFacesIn L used γ
  · have hcard : (unpairedFacesIn L used' γ).card + 1 = (unpairedFacesIn L used γ).card := by
      rw [hunp]; exact Finset.card_erase_add_one hδf
    simp only [mem_unpairedFacesIn] at hδf
    refine ⟨fun h1 ↦ (mem_readyCofacesIn γ).mpr ⟨hγL, hδf.2.1, hδf.2.2.1, hγnot', h1⟩, fun h0 ↦ ?_⟩
    have h1c : (unpairedFacesIn L used γ).card = 1 := by rw [← hcard, h0]
    have hpq1_γ := (hinv.complete_le_one γ hγsdiff h1c.le).1 h1c
    rw [hpq1_empty] at hpq1_γ; exact (Finset.notMem_empty γ hpq1_γ).elim
  · have hcard : (unpairedFacesIn L used' γ).card = (unpairedFacesIn L used γ).card := by
      rw [hunp, Finset.erase_eq_of_notMem hδf]
    refine ⟨fun h1 ↦ ?_, fun h0 ↦ ?_⟩
    · have h1c : (unpairedFacesIn L used γ).card = 1 := hcard.symm.trans h1
      have hpq1_γ := (hinv.complete_le_one γ hγsdiff h1c.le).1 h1c
      rw [hpq1_empty] at hpq1_γ; exact (Finset.notMem_empty γ hpq1_γ).elim
    · have h0c : (unpairedFacesIn L used γ).card = 0 := hcard.symm.trans h0
      have hpq_γ := (hinv.complete_le_one γ hγsdiff (by omega)).2 h0c
      rw [hpq1_empty, Finset.empty_union] at hpq_γ
      exact Finset.mem_union_right _ (Finset.mem_erase.mpr
        ⟨fun h ↦ hγnot' (h ▸ Finset.mem_insert_self _ _), hpq_γ⟩)
private theorem runLowerStarLoop_inv [DecidableEq (Subcube ι)]
    (L : Finset (Subcube ι)) {g : (ι → Bool) → ℝ}
    {used pqOne pqZero : Finset (Subcube ι)} {paired : Finset (CubicalCellPair ι)}
    {crit : Finset (Subcube ι)} (hinv : LoopInv L used pqOne pqZero paired crit) :
    let res := runLowerStarLoop g L used pqOne pqZero paired crit
    (∀ p ∈ res.1, p.face ∈ L ∧ p.coface ∈ L) ∧
    (∀ σ ∈ res.2, σ ∈ L) ∧
    (usedCellsFinset res.1 ∪ res.2 = L) ∧
    Disjoint (usedCellsFinset res.1) res.2 ∧
    (∀ ⦃p₁ p₂ : CubicalCellPair ι⦄, p₁ ∈ res.1 → p₂ ∈ res.1 → p₁.face = p₂.face → p₁ = p₂) ∧
    (∀ ⦃p₁ p₂ : CubicalCellPair ι⦄, p₁ ∈ res.1 → p₂ ∈ res.1 → p₁.coface = p₂.coface → p₁ = p₂) ∧
    (∀ ⦃p₁ p₂ : CubicalCellPair ι⦄, p₁ ∈ res.1 → p₂ ∈ res.1 → p₁.face ≠ p₂.coface) ∧
    (∀ a : Subcube ι, ¬ Relation.TransGen (fun u v : Subcube ι ↦
      ∃ p ∈ res.1, u = p.face ∧ v ≤ p.coface ∧ p.coface.dim = v.dim + 1 ∧ v ≠ p.face) a a) := by
  have haux : ∀ (n : ℕ) (u p1 p0 : Finset (Subcube ι))
      (pa : Finset (CubicalCellPair ι)) (cr : Finset (Subcube ι)),
      (L \ u).card * (L.card + 1) + p1.card ≤ n →
      LoopInv L u p1 p0 pa cr →
      let res := runLowerStarLoop g L u p1 p0 pa cr
      (∀ p ∈ res.1, p.face ∈ L ∧ p.coface ∈ L) ∧
      (∀ σ ∈ res.2, σ ∈ L) ∧
      (usedCellsFinset res.1 ∪ res.2 = L) ∧
      Disjoint (usedCellsFinset res.1) res.2 ∧
      (∀ ⦃p₁ p₂ : CubicalCellPair ι⦄, p₁ ∈ res.1 → p₂ ∈ res.1 → p₁.face = p₂.face → p₁ = p₂) ∧
      (∀ ⦃p₁ p₂ : CubicalCellPair ι⦄, p₁ ∈ res.1 → p₂ ∈ res.1 → p₁.coface = p₂.coface → p₁ = p₂) ∧
      (∀ ⦃p₁ p₂ : CubicalCellPair ι⦄, p₁ ∈ res.1 → p₂ ∈ res.1 → p₁.face ≠ p₂.coface) ∧
      (∀ a : Subcube ι, ¬ Relation.TransGen (fun u v : Subcube ι ↦
        ∃ p ∈ res.1, u = p.face ∧ v ≤ p.coface ∧ p.coface.dim = v.dim + 1 ∧ v ≠ p.face) a a) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro u p1 p0 pa cr hn hinv'
      have hsub : p1 ⊆ L \ u ∧ p0 ⊆ L \ u := ⟨hinv'.pqOne_sub, hinv'.pqZero_sub⟩
      by_cases hpq1 : p1.Nonempty
      · by_cases hcard : (unpairedFacesIn L u (minCellByG g p1 hpq1)).card = 1
        · have hm := (mem_unpairedFacesIn _).mp
            (Classical.choose_spec (Finset.card_pos.mp (hcard ▸ Nat.one_pos)))
          set σ₁ := Classical.choose (Finset.card_pos.mp (hcard ▸ Nat.one_pos))
          set τ₁ := minCellByG g p1 hpq1
          have hpair : σ₁ ≤ τ₁ ∧ τ₁.dim = σ₁.dim + 1 := ⟨hm.2.1, hm.2.2.1⟩
          rw [runLowerStarLoop_eq_step1a g L u p1 p0 pa cr hsub hpq1 hcard hpair]
          refine ih _ ?_ _ _ _ _ _ le_rfl (loopInv_step1a L hinv' hpq1 hcard hpair)
          have hcardU := card_sdiff_insert_two_lt L u σ₁ τ₁ hm.1 hm.2.2.2
          have hcardP : (((p1.erase τ₁).erase σ₁) ∪ readyCofacesIn L (insert σ₁ (insert τ₁ u)) σ₁ ∪
              readyCofacesIn L (insert σ₁ (insert τ₁ u)) τ₁).card ≤ L.card := by
            refine Finset.card_le_card fun z hz ↦ ?_
            simp only [Finset.mem_union, mem_readyCofacesIn] at hz
            rcases hz with (hz | hz) | hz
            · exact (Finset.mem_sdiff.mp
                (hinv'.pqOne_sub (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz)))).1
            · exact hz.1
            · exact hz.1
          nlinarith
        · rw [runLowerStarLoop_eq_step1b g L u p1 p0 pa cr hsub hpq1 hcard]
          refine ih _ ?_ _ _ _ _ _ le_rfl (loopInv_step1b L hinv' hpq1 hcard)
          have hlt := Finset.card_erase_lt_of_mem (minCellByG_mem (g := g) hpq1); omega
      · by_cases hpq0 : p0.Nonempty
        · rw [runLowerStarLoop_eq_step2 g L u p1 p0 pa cr hsub hpq1 hpq0]
          refine ih _ ?_ _ _ _ _ _ le_rfl (loopInv_step2 L hinv' hpq1 hpq0)
          have hδmem := Finset.mem_sdiff.mp (hinv'.pqZero_sub (minCellByG_mem (g := g) hpq0))
          have hcardU := card_sdiff_insert_one_lt L u (minCellByG g p0 hpq0) hδmem.1 hδmem.2
          have hcardP : (readyCofacesIn L (insert (minCellByG g p0 hpq0) u)
              (minCellByG g p0 hpq0)).card ≤ L.card :=
            Finset.card_le_card fun z hz ↦ ((mem_readyCofacesIn z).mp hz).1
          nlinarith
        · rw [runLowerStarLoop_eq_done g L u p1 p0 pa cr hsub hpq1 hpq0]
          have hpq1_empty : p1 = ∅ := Finset.not_nonempty_iff_eq_empty.mp hpq1
          have hpq0_empty : p0 = ∅ := Finset.not_nonempty_iff_eq_empty.mp hpq0
          have hused_eq_L : u = L := by
            by_contra hne
            have hnot : ¬ L ⊆ u := fun hsub ↦ hne (Finset.Subset.antisymm hinv'.used_sub hsub)
            obtain ⟨γ₀, hγ₀L, hγ₀not⟩ := Finset.not_subset.mp hnot
            obtain ⟨γ, hγmem, hγmin⟩ := Finset.exists_min_image (L \ u) Subcube.dim
              ⟨γ₀, Finset.mem_sdiff.mpr ⟨hγ₀L, hγ₀not⟩⟩
            have hunp0 : (unpairedFacesIn L u γ).card = 0 := by
              rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
              intro ν hν
              rw [mem_unpairedFacesIn] at hν
              have hle := hγmin ν (Finset.mem_sdiff.mpr ⟨hν.1, hν.2.2.2⟩); omega
            have hγpq := (hinv'.complete_le_one γ hγmem (by omega)).2 hunp0
            rw [hpq1_empty, hpq0_empty, Finset.empty_union] at hγpq
            exact Finset.notMem_empty γ hγpq
          exact ⟨hinv'.paired_in_L, fun σ hσ ↦ hinv'.used_sub (hinv'.crit_sub hσ),
            hinv'.used_eq.symm.trans hused_eq_L, hinv'.disjoint_used_crit, hinv'.face_inj,
            hinv'.coface_inj, hinv'.disjoint_face_coface, hinv'.acyclic⟩
  exact haux _ used pqOne pqZero paired crit le_rfl hinv
private lemma loopInv_init [DecidableEq (Subcube ι)]
    {K : CubicalComplex ι} {g : (ι → Bool) → ℝ} {x : ι → Bool}
    (L : Finset (Subcube ι)) (hL : ∀ σ : Subcube ι, σ ∈ L ↔ σ ∈ lowerStar K g x)
    (hvx : Subcube.vertex x ∈ L)
    (h1 : (L.filter fun σ : Subcube ι ↦ σ.dim = 1).Nonempty)
    (hpair : Subcube.vertex x ≤ minCellByG g (L.filter fun σ ↦ σ.dim = 1) h1 ∧
      (minCellByG g (L.filter fun σ ↦ σ.dim = 1) h1).dim = (Subcube.vertex x).dim + 1) :
    let vx := Subcube.vertex x
    let cells1 := L.filter fun σ ↦ σ.dim = 1
    let τ₀ := minCellByG g cells1 h1
    let p₀ : CubicalCellPair ι := ⟨vx, τ₀, hpair.1, hpair.2⟩
    let used₀ : Finset (Subcube ι) := insert vx {τ₀}
    LoopInv L used₀ (readyCofacesIn L used₀ τ₀) (cells1.erase τ₀) {p₀} ∅ := by
  classical
  intro vx cells1 τ₀ p₀ used₀
  have hτ₀mem : τ₀ ∈ cells1 := minCellByG_mem h1
  have hτ₀filt := Finset.mem_filter.mp hτ₀mem
  have hτ₀L : τ₀ ∈ L := hτ₀filt.1
  have hτ₀dim : τ₀.dim = 1 := hτ₀filt.2
  have hvxdim : vx.dim = 0 := Subcube.dim_vertex x
  have hvxτ₀ : vx ≠ τ₀ := fun h ↦ by have := congrArg Subcube.dim h; omega
  have hused₀_sub : used₀ ⊆ L := fun z hz ↦ by
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hvx
    · rw [Finset.mem_singleton.mp hz]
      exact hτ₀L
  have hused₀_eq : used₀ = usedCellsFinset {p₀} ∪ ∅ := by
    ext z; simp only [used₀, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union]
    rw [mem_usedCellsFinset_iff]
    constructor
    · rintro (rfl | rfl)
      · exact Or.inl ⟨p₀, Finset.mem_singleton_self p₀, Or.inl rfl⟩
      · exact Or.inl ⟨p₀, Finset.mem_singleton_self p₀, Or.inr rfl⟩
    · rintro (⟨q, hq, rfl | rfl⟩ | h)
      · rw [Finset.mem_singleton.mp hq]
        exact Or.inl rfl
      · rw [Finset.mem_singleton.mp hq]
        exact Or.inr rfl
      · exact (Finset.notMem_empty _ h).elim
  have hunp_dim1 : ∀ γ ∈ L \ used₀, γ.dim = 1 → (unpairedFacesIn L used₀ γ).card = 0 := by
    intro γ _ hγdim
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro ν hν
    rw [mem_unpairedFacesIn] at hν
    have hνlow : ν ∈ lowerStar K g x := (hL ν).mp hν.1
    obtain ⟨y, rfl⟩ := (K.isFiniteDim_of_mem hνlow.1).dim_eq_zero_iff.mp (by omega)
    rcases eq_of_mem_verts_vertex hνlow.2.1 with rfl
    exact hν.2.2.2 (Finset.mem_insert_self _ _)
  have hunp_ge2 : ∀ γ ∈ L \ used₀, 2 ≤ γ.dim →
      2 ≤ (unpairedFacesIn L used₀ γ).card + (if τ₀ ≤ γ ∧ γ.dim = τ₀.dim + 1 then 1 else 0) := by
    intro γ hγ hγdim
    obtain ⟨ν₁, hν₁, ν₂, hν₂, hne, hle₁, hd₁, hle₂, hd₂⟩ :=
      exists_two_codimOne_faces_in_lowerStar ((hL γ).mp (Finset.mem_sdiff.mp hγ).1) hγdim
    have hν₁vx : ν₁ ≠ vx := fun h ↦ by have := congrArg Subcube.dim h; rw [hvxdim] at this; omega
    have hν₂vx : ν₂ ≠ vx := fun h ↦ by have := congrArg Subcube.dim h; rw [hvxdim] at this; omega
    by_cases hτγ : τ₀ ≤ γ ∧ γ.dim = τ₀.dim + 1
    · have hcard1 : 1 ≤ (unpairedFacesIn L used₀ γ).card := Finset.one_le_card.mpr <| by
        by_cases h1τ : ν₁ = τ₀
        · refine ⟨ν₂, (mem_unpairedFacesIn ν₂).mpr ⟨(hL _).mpr hν₂, hle₂, hd₂, fun hu ↦ ?_⟩⟩
          rcases Finset.mem_insert.mp hu with rfl | hu
          · exact hν₂vx rfl
          · exact hne (h1τ.trans (Finset.mem_singleton.mp hu).symm)
        · refine ⟨ν₁, (mem_unpairedFacesIn ν₁).mpr ⟨(hL _).mpr hν₁, hle₁, hd₁, fun hu ↦ ?_⟩⟩
          rcases Finset.mem_insert.mp hu with rfl | hu
          · exact hν₁vx rfl
          · exact h1τ (Finset.mem_singleton.mp hu)
      rw [ite_eq_left hτγ]
      omega
    · have hmem : ∀ ν, ν ∈ lowerStar K g x → ν ≤ γ → γ.dim = ν.dim + 1 → ν ≠ vx →
          ν ∈ unpairedFacesIn L used₀ γ := fun ν hν hle hd hvne ↦
        (mem_unpairedFacesIn ν).mpr ⟨(hL _).mpr hν, hle, hd, fun hu ↦
          (Finset.mem_insert.mp hu).elim hvne
            fun hs ↦ hτγ ((Finset.mem_singleton.mp hs) ▸ ⟨hle, hd⟩)⟩
      rw [ite_eq_right hτγ]
      have hlt := Finset.one_lt_card.mpr ⟨ν₁, hmem ν₁ hν₁ hle₁ hd₁ hν₁vx,
        ν₂, hmem ν₂ hν₂ hle₂ hd₂ hν₂vx, hne⟩
      omega
  have hnot_vertex : ∀ v ∈ L, τ₀.dim = v.dim + 1 → v = vx := fun v hvL hvdim ↦ by
    have hvlow : v ∈ lowerStar K g x := (hL v).mp hvL
    obtain ⟨y, rfl⟩ := (K.isFiniteDim_of_mem hvlow.1).dim_eq_zero_iff.mp (by omega)
    rcases eq_of_mem_verts_vertex hvlow.2.1 with rfl
    rfl
  refine ⟨hused₀_sub, Finset.empty_subset _, fun z hz ↦ by
      rw [mem_usedCellsFinset_iff] at hz
      rcases hz with ⟨q, hq, rfl | rfl⟩ <;> rw [Finset.mem_singleton.mp hq]
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
    hused₀_eq, Finset.disjoint_empty_right _,
    fun q hq ↦ by rw [Finset.mem_singleton.mp hq]; exact ⟨hvx, hτ₀L⟩,
    fun p₁ p₂ h₁ h₂ _ ↦ (Finset.mem_singleton.mp h₁).trans (Finset.mem_singleton.mp h₂).symm,
    fun p₁ p₂ h₁ h₂ _ ↦ (Finset.mem_singleton.mp h₁).trans (Finset.mem_singleton.mp h₂).symm,
    fun p₁ p₂ h₁ h₂ heq ↦ by
      rw [Finset.mem_singleton.mp h₁, Finset.mem_singleton.mp h₂] at heq; exact hvxτ₀ heq,
    fun u _ q hq v hvL _ _ hvdim hvne ↦ by
      rw [Finset.mem_singleton.mp hq] at hvdim hvne; exact (hvne (hnot_vertex v hvL hvdim)).elim,
    acyc_insert (used := ∅) (paired := ∅) (Finset.empty_subset _) ⟨hvx, hτ₀L⟩
      (fun _ h ↦ (Finset.notMem_empty _ h).elim) (Finset.notMem_empty _)
      (fun _ h ↦ (Finset.notMem_empty _ h).elim)
      (fun v hvL _ hvdim hvne ↦ (hvne (hnot_vertex v hvL hvdim)).elim)
      (fun _ haa ↦ by
        rcases transGen_head_elim haa with h | ⟨_, h, _⟩ <;>
          [obtain ⟨_, hp, _⟩ := h; obtain ⟨_, hp, _⟩ := h] <;>
          exact Finset.notMem_empty _ hp),
    fun γ hγ ↦ by
      rw [mem_readyCofacesIn] at hγ; exact Finset.mem_sdiff.mpr ⟨hγ.1, hγ.2.2.2.1⟩,
    fun γ hγ ↦ by
      have hf := Finset.mem_filter.mp (Finset.mem_of_mem_erase hγ)
      exact Finset.mem_sdiff.mpr ⟨hf.1, fun hu ↦ (Finset.mem_insert.mp hu).elim
        (fun h ↦ by have := congrArg Subcube.dim h; rw [hvxdim] at this; omega)
        (fun h ↦ (Finset.ne_of_mem_erase hγ) (Finset.mem_singleton.mp h))⟩,
    Finset.disjoint_left.mpr fun γ h1_γ h0_γ ↦ by
      rw [mem_readyCofacesIn] at h1_γ
      have h0' := hunp_dim1 γ (Finset.mem_sdiff.mpr ⟨h1_γ.1, h1_γ.2.2.2.1⟩)
        (Finset.mem_filter.mp (Finset.mem_of_mem_erase h0_γ)).2
      omega,
    fun γ hγ ↦ ((mem_readyCofacesIn γ).mp hγ).2.2.2.2.le,
    fun γ hγ ↦ by
      have hf := Finset.mem_filter.mp (Finset.mem_of_mem_erase hγ)
      exact hunp_dim1 γ (Finset.mem_sdiff.mpr ⟨hf.1, fun hu ↦ (Finset.mem_insert.mp hu).elim
        (fun h ↦ by have := congrArg Subcube.dim h; rw [hvxdim] at this; omega)
        (fun h ↦ (Finset.ne_of_mem_erase hγ) (Finset.mem_singleton.mp h))⟩) hf.2,
    fun γ hγ _ ↦ by
      have hγL : γ ∈ L := (Finset.mem_sdiff.mp hγ).1
      have hγnot : γ ∉ used₀ := (Finset.mem_sdiff.mp hγ).2
      have hγlow : γ ∈ lowerStar K g x := (hL γ).mp hγL
      have hγdim_ne0 : γ.dim ≠ 0 := fun hd0 ↦ by
        obtain ⟨y, rfl⟩ := (K.isFiniteDim_of_mem hγlow.1).dim_eq_zero_iff.mp hd0
        rcases eq_of_mem_verts_vertex hγlow.2.1 with rfl
        exact hγnot (Finset.mem_insert_self _ _)
      rcases lt_trichotomy γ.dim 1 with _ | heq1 | _
      · omega
      · refine ⟨fun h1c ↦ by have := hunp_dim1 γ hγ heq1; omega, fun _ ↦
          Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨fun h ↦ hγnot
            (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr h)),
            Finset.mem_filter.mpr ⟨hγL, heq1⟩⟩)⟩
      · have h2 := hunp_ge2 γ hγ (by omega)
        refine ⟨fun h1c ↦ ?_, fun h0c ↦ ?_⟩
        · by_cases hτγ : τ₀ ≤ γ ∧ γ.dim = τ₀.dim + 1
          · exact (mem_readyCofacesIn γ).mpr ⟨hγL, hτγ.1, hτγ.2, hγnot, h1c⟩
          · rw [ite_eq_right hτγ] at h2; omega
        · rw [h0c] at h2; split_ifs at h2 <;> omega⟩
private theorem runLowerStarFinset_inv [DecidableEq (Subcube ι)]
    {K : CubicalComplex ι} {g : (ι → Bool) → ℝ} {x : ι → Bool}
    (L : Finset (Subcube ι)) (hL : ∀ σ : Subcube ι, σ ∈ L ↔ σ ∈ lowerStar K g x)
    (hxK : x ∈ K.vertexSet) :
    let res := runLowerStarFinset g x L
    (∀ p ∈ res.1, p.face ∈ lowerStar K g x ∧ p.coface ∈ lowerStar K g x) ∧
    (∀ σ ∈ res.2, σ ∈ lowerStar K g x) ∧
    (∀ σ : Subcube ι, σ ∈ lowerStar K g x ↔ σ ∈ usedCellsFinset res.1 ∪ res.2) ∧
    Disjoint (usedCellsFinset res.1) res.2 ∧
    (∀ ⦃p₁ p₂ : CubicalCellPair ι⦄, p₁ ∈ res.1 → p₂ ∈ res.1 → p₁.face = p₂.face → p₁ = p₂) ∧
    (∀ ⦃p₁ p₂ : CubicalCellPair ι⦄, p₁ ∈ res.1 → p₂ ∈ res.1 → p₁.coface = p₂.coface → p₁ = p₂) ∧
    (∀ ⦃p₁ p₂ : CubicalCellPair ι⦄, p₁ ∈ res.1 → p₂ ∈ res.1 → p₁.face ≠ p₂.coface) ∧
    (∀ a : Subcube ι, ¬ Relation.TransGen (fun u v : Subcube ι ↦
      ∃ p ∈ res.1, u = p.face ∧ v ≤ p.coface ∧ p.coface.dim = v.dim + 1 ∧ v ≠ p.face) a a) := by
  classical
  have hvx : Subcube.vertex x ∈ L := (hL (Subcube.vertex x)).mpr
    ⟨hxK, by simp, fun y hy ↦ by rw [eq_of_mem_verts_vertex hy]⟩
  unfold runLowerStarFinset; dsimp only; rw [dite_eq_left hvx]
  by_cases h1 : (L.filter fun σ ↦ σ.dim = 1).Nonempty
  · rw [dite_eq_left h1]
    set τ₀ := minCellByG g (L.filter fun σ ↦ σ.dim = 1) h1
    have hτ₀mem : τ₀ ∈ L.filter fun σ ↦ σ.dim = 1 := minCellByG_mem h1
    have hτ₀filt := Finset.mem_filter.mp hτ₀mem
    have hτ₀low : τ₀ ∈ lowerStar K g x := (hL τ₀).mp hτ₀filt.1
    have hpair : Subcube.vertex x ≤ τ₀ ∧ τ₀.dim = (Subcube.vertex x).dim + 1 :=
      ⟨Subcube.vertex_le_iff.mpr hτ₀low.2.1, by rw [hτ₀filt.2, Subcube.dim_vertex]⟩
    rw [dite_eq_left hpair]
    have hloop := @runLowerStarLoop_inv ι _ L g _ _ _ _ _ (loopInv_init L hL hvx h1 hpair)
    exact ⟨fun p hp ↦ ⟨(hL _).mp (hloop.1 p hp).1, (hL _).mp (hloop.1 p hp).2⟩,
      fun σ hσ ↦ (hL _).mp (hloop.2.1 σ hσ), fun σ ↦ (hL σ).symm.trans (by rw [hloop.2.2.1]),
      hloop.2.2.2.1, hloop.2.2.2.2.1, hloop.2.2.2.2.2.1, hloop.2.2.2.2.2.2.1,
      hloop.2.2.2.2.2.2.2⟩
  · rw [dite_eq_right h1]
    have honly : ∀ σ : Subcube ι, σ ∈ lowerStar K g x ↔ σ = Subcube.vertex x := fun σ ↦ by
      constructor
      · intro hσlow
        have hdim0 : σ.dim = 0 := by
          by_contra hd0
          have hex1 : ∃ σ₁ ∈ lowerStar K g x, σ₁.dim = 1 := by
            induction hn : σ.dim - 1 generalizing σ with
            | zero => exact ⟨σ, hσlow, by omega⟩
            | succ k ih =>
              obtain ⟨ν, hνlow, _, hdim⟩ := exists_codimOne_face_in_lowerStar hσlow (by omega)
              exact ih ν hνlow (by omega) (by omega)
          obtain ⟨σ₁, hσ₁low, hσ₁dim⟩ := hex1
          exact h1 ⟨σ₁, Finset.mem_filter.mpr ⟨(hL σ₁).mpr hσ₁low, hσ₁dim⟩⟩
        obtain ⟨y, rfl⟩ := (K.isFiniteDim_of_mem hσlow.1).dim_eq_zero_iff.mp hdim0
        rw [eq_of_mem_verts_vertex hσlow.2.1]
      · rintro rfl; exact (hL _).mp hvx
    exact ⟨fun _ h ↦ (Finset.notMem_empty _ h).elim,
      fun σ hσ ↦ (honly σ).mpr (Finset.mem_singleton.mp hσ),
      fun σ ↦ (honly σ).trans ⟨fun h ↦ by simp [h], fun h ↦ by
        rw [Finset.mem_union, mem_usedCellsFinset_iff, Finset.mem_singleton] at h
        rcases h with ⟨_, hp, _⟩ | rfl <;> [exact (Finset.notMem_empty _ hp).elim; rfl]⟩,
      Finset.disjoint_empty_left _, fun _ _ h ↦ (Finset.notMem_empty _ h).elim,
      fun _ _ h ↦ (Finset.notMem_empty _ h).elim, fun _ _ h ↦ (Finset.notMem_empty _ h).elim,
      fun _ haa ↦ by
        rcases transGen_head_elim haa with h | ⟨_, h, _⟩ <;>
          [obtain ⟨_, hp, _⟩ := h; obtain ⟨_, hp, _⟩ := h] <;> exact Finset.notMem_empty _ hp⟩

/-- Set of codimension-`1` cell pairs produced by `ProcessLowerStars` on the lower star of `x`. -/
noncomputable def lowerStarPairs (K : CubicalComplex ι) (g : (ι → Bool) → ℝ)
    (x : ι → Bool) : Set (CubicalCellPair ι) := by
  classical
  exact if hfin : (lowerStar K g x).Finite then
    ((runLowerStarFinset g x hfin.toFinset).1 : Set (CubicalCellPair ι)) else ∅

/-- Set of critical cells produced by `ProcessLowerStars` on the lower star of `x`. -/
noncomputable def lowerStarCrits (K : CubicalComplex ι) (g : (ι → Bool) → ℝ)
    (x : ι → Bool) : Set (Subcube ι) := by
  classical
  exact if hfin : (lowerStar K g x).Finite then
    ((runLowerStarFinset g x hfin.toFinset).2 : Set (Subcube ι)) else ∅

theorem lowerStarPairs_eq_of_finset [instDec : DecidableEq (Subcube ι)] {K : CubicalComplex ι}
    {g : (ι → Bool) → ℝ} {x : ι → Bool} {L : Finset (Subcube ι)}
    (hlow : lowerStar K g x = (L : Set (Subcube ι))) :
    lowerStarPairs K g x = ((runLowerStarFinset g x L).1 : Set (CubicalCellPair ι)) := by
  classical
  have hfin : (lowerStar K g x).Finite := hlow ▸ L.finite_toSet
  unfold lowerStarPairs; rw [dite_eq_left hfin]
  have hfeq : hfin.toFinset = L := by ext σ; simp [hlow]
  rw [hfeq]
  exact congrArg (fun d ↦ ((@runLowerStarFinset ι d g x L).1 : Set (CubicalCellPair ι)))
    (Subsingleton.elim _ instDec)

/-- Equality of lower stars on vertex `x` when two complexes share the same `1`-star at `x`
and two functions agree on its vertices. -/
theorem lowerStar_eq_of_pointStar_eq {K₁ K₂ : CubicalComplex ι}
    {g₁ g₂ : (ι → Bool) → ℝ} {x : ι → Bool}
    (hstar : cubicalStar K₁ (CubicalComplex.point x) = cubicalStar K₂ (CubicalComplex.point x))
    (hagree : ∀ v ∈ (cubicalStar K₁ (CubicalComplex.point x)).vertexSet, g₁ v = g₂ v) :
    lowerStar K₁ g₁ x = lowerStar K₂ g₂ x := by
  ext σ; simp only [mem_lowerStar_iff]; constructor
  · rintro ⟨hσK₁, hxσ, hmax⟩
    have hσst₁ := lowerStar_subset_cubicalStar_point K₁ g₁ x ⟨hσK₁, hxσ, hmax⟩
    have hvst₁ : ∀ y ∈ σ.verts, y ∈ (cubicalStar K₁ (CubicalComplex.point x)).vertexSet :=
      fun y hy ↦ (cubicalStar K₁ _).vertex_mem_of_mem_verts hσst₁ hy
    refine ⟨cubicalStar_le_left K₂ _ (hstar ▸ hσst₁), hxσ, fun y hy ↦ ?_⟩
    rw [← hagree y (hvst₁ y hy), ← hagree x (hvst₁ x hxσ)]; exact hmax y hy
  · rintro ⟨hσK₂, hxσ, hmax⟩
    have hσst₁ := hstar.symm ▸ lowerStar_subset_cubicalStar_point K₂ g₂ x ⟨hσK₂, hxσ, hmax⟩
    have hvst₁ : ∀ y ∈ σ.verts, y ∈ (cubicalStar K₁ (CubicalComplex.point x)).vertexSet :=
      fun y hy ↦ (cubicalStar K₁ _).vertex_mem_of_mem_verts hσst₁ hy
    refine ⟨cubicalStar_le_left K₁ _ hσst₁, hxσ, fun y hy ↦ ?_⟩
    rw [hagree y (hvst₁ y hy), hagree x (hvst₁ x hxσ)]; exact hmax y hy

/-- Local invariance of `lowerStarPairs K g x` under star-preserving changes away from `x[1]`. -/
theorem lowerStarPairs_eq_of_star_eq {K₁ K₂ : CubicalComplex ι}
    {g₁ g₂ : (ι → Bool) → ℝ} {x : ι → Bool} (hg₁ : Set.InjOn g₁ K₁.vertexSet)
    (hstar : cubicalStar K₁ (CubicalComplex.point x) = cubicalStar K₂ (CubicalComplex.point x))
    (hagree : ∀ v ∈ (cubicalStar K₁ (CubicalComplex.point x)).vertexSet, g₁ v = g₂ v) :
    lowerStarPairs K₁ g₁ x = lowerStarPairs K₂ g₂ x := by
  classical
  have hlow := lowerStar_eq_of_pointStar_eq hstar hagree
  unfold lowerStarPairs
  by_cases hfin₁ : (lowerStar K₁ g₁ x).Finite
  · have hfin₂ : (lowerStar K₂ g₂ x).Finite := hlow ▸ hfin₁
    rw [dite_eq_left hfin₁, dite_eq_left hfin₂]
    have hfeq : hfin₁.toFinset = hfin₂.toFinset := by
      ext σ; rw [hfin₁.mem_toFinset, hfin₂.mem_toFinset, hlow]
    rw [← hfeq, runLowerStarFinset_congr x hfin₁.toFinset
      (fun a ha b hb ↦ injOn_cellSignature_lowerStar hg₁ x
        (hfin₁.mem_toFinset.mp ha) (hfin₁.mem_toFinset.mp hb))
      (fun c hc y hy ↦ hagree y ((cubicalStar K₁ _).vertex_mem_of_mem_verts
        (lowerStar_subset_cubicalStar_point K₁ g₁ x (hfin₁.mem_toFinset.mp hc)) hy))]
  · rw [dite_eq_right hfin₁, dite_eq_right (show ¬ (lowerStar K₂ g₂ x).Finite from hlow ▸ hfin₁)]

/-- Membership in `lowerStarPairs K g x` implies both face and coface lie in `lowerStar K g x`. -/
theorem mem_lowerStar_of_mem_lowerStarPairs {K : CubicalComplex ι} {g : (ι → Bool) → ℝ}
    {x : ι → Bool} (hxK : x ∈ K.vertexSet) {p : CubicalCellPair ι}
    (hp : p ∈ lowerStarPairs K g x) : p.face ∈ lowerStar K g x ∧ p.coface ∈ lowerStar K g x := by
  classical
  unfold lowerStarPairs at hp
  split_ifs at hp with hfin
  · rw [Finset.mem_coe] at hp
    exact (runLowerStarFinset_inv hfin.toFinset (fun _ ↦ hfin.mem_toFinset) hxK).1 p hp
  · exact (Set.notMem_empty p hp).elim

/-- Specification of the priority-queue matching on the finite lower star of `x ∈ K.vertexSet`:
`lowerStarPairs K g x` and `lowerStarCrits K g x` form an acyclic, injective, disjoint matching
partitioning `lowerStar K g x`. -/
theorem lowerStarPairs_spec {K : CubicalComplex ι} (hK : K.cells.Finite)
    (g : (ι → Bool) → ℝ) {x : ι → Bool} (hxK : x ∈ K.vertexSet) :
    (∀ p ∈ lowerStarPairs K g x, p.face ∈ lowerStar K g x ∧ p.coface ∈ lowerStar K g x) ∧
    (∀ σ ∈ lowerStarCrits K g x, σ ∈ lowerStar K g x) ∧
    (∀ σ : Subcube ι, σ ∈ lowerStar K g x ↔
      (∃ p ∈ lowerStarPairs K g x, σ = p.face ∨ σ = p.coface) ∨ σ ∈ lowerStarCrits K g x) ∧
    (∀ σ ∈ lowerStarCrits K g x, ∀ p ∈ lowerStarPairs K g x, σ ≠ p.face ∧ σ ≠ p.coface) ∧
    (∀ ⦃p₁ p₂ : CubicalCellPair ι⦄,
      p₁ ∈ lowerStarPairs K g x → p₂ ∈ lowerStarPairs K g x → p₁.face = p₂.face → p₁ = p₂) ∧
    (∀ ⦃p₁ p₂ : CubicalCellPair ι⦄,
      p₁ ∈ lowerStarPairs K g x → p₂ ∈ lowerStarPairs K g x → p₁.coface = p₂.coface → p₁ = p₂) ∧
    (∀ ⦃p₁ p₂ : CubicalCellPair ι⦄,
      p₁ ∈ lowerStarPairs K g x → p₂ ∈ lowerStarPairs K g x → p₁.face ≠ p₂.coface) ∧
    (∀ a : Subcube ι, ¬ Relation.TransGen (fun u v : Subcube ι ↦ ∃ p ∈ lowerStarPairs K g x,
      u = p.face ∧ v ≤ p.coface ∧ p.coface.dim = v.dim + 1 ∧ v ≠ p.face) a a) := by
  classical
  have hfin : (lowerStar K g x).Finite := hK.subset (lowerStar_subset K g x)
  have hinv := runLowerStarFinset_inv hfin.toFinset (fun _ ↦ hfin.mem_toFinset) hxK
  have hp_eq : ∀ p, p ∈ lowerStarPairs K g x ↔ p ∈ (runLowerStarFinset g x hfin.toFinset).1 :=
    fun p ↦ by unfold lowerStarPairs; rw [dite_eq_left hfin, Finset.mem_coe]
  have hc_eq : ∀ σ, σ ∈ lowerStarCrits K g x ↔ σ ∈ (runLowerStarFinset g x hfin.toFinset).2 :=
    fun σ ↦ by unfold lowerStarCrits; rw [dite_eq_left hfin, Finset.mem_coe]
  simp_rw [hp_eq, hc_eq]
  exact ⟨hinv.1, hinv.2.1, fun σ ↦ by rw [hinv.2.2.1, Finset.mem_union, mem_usedCellsFinset_iff],
    fun σ hσ p hp ↦ ⟨fun h ↦ Finset.disjoint_left.mp hinv.2.2.2.1
        ((mem_usedCellsFinset_iff _ σ).mpr ⟨p, hp, Or.inl h⟩) hσ,
      fun h ↦ Finset.disjoint_left.mp hinv.2.2.2.1
        ((mem_usedCellsFinset_iff _ σ).mpr ⟨p, hp, Or.inr h⟩) hσ⟩,
    hinv.2.2.2.2.1, hinv.2.2.2.2.2.1, hinv.2.2.2.2.2.2.1, hinv.2.2.2.2.2.2.2⟩

end LowerStarMatching
end Papers.arxiv_2111_09295
