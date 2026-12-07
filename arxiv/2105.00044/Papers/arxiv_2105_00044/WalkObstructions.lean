module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hortensia Galeana-Sánchez, Miguel
   Tecpa-Galván, "On $(k,l,H)$-kernels by walks and the H-class digraph", arXiv:2105.00044 (v2),
   https://arxiv.org/abs/2105.00044. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_00044.Defs

/-!
# Walk Concatenation, Lemma 3.1, Obstruction-Index Walks, and Non-Isolated Transport

This module establishes the walk-level and $H$-class digraph tools needed across Sections 3–5 of
Hortensia Galeana-Sánchez and Miguel Tecpa-Galván, *On $(k,l,H)$-kernels by walks and the
$H$-class digraph* (`arXiv:2105.00044v2`):

1. **Walk concatenation (`Quiver.Path.comp`) and vertex indexing**:
   `walkVertex_comp_left`, `walkVertex_comp_right`, and `hLength_comp_eq_or_eq_succ`
   (Lemma 3.1(d)).
2. **Lemma 3.1 (`\label{obs1}`) and the Lemma 3.1(b) counterexample**:
   `inClassSet_adj_outClassSet` (Lemma 3.1(a)), `IsObstructionFree.existsUnique_mem_arcSpanVerts`
   (sharp repaired Lemma 3.1(b) requiring both nonzero in-degree and nonzero out-degree),
   `lemma3_1b_counterexample` (explicit finite counterexample on `Fin 3` when `d⁻(x) = 0`), and
   `IsHWalk.existsUnique_subset_of_length_pos` (Lemma 3.1(c)).
3. **Obstruction-index walk construction in $C_{\mathscr{F}}(D)$**:
   `exists_hClassWalk_of_nonempty_walkObstructionFinset`, converting any non-obstruction-free open
   walk in $D$ into a walk in $C_{\mathscr{F}}(D)$ of length $|O_H(W)|$.
4. **Non-loop simple cycle extraction from closed walks**:
   `exists_isDirectedCycle_of_closed_walk_of_ne`, showing that any closed walk whose first step
   moves to a distinct vertex contains a simple directed cycle of length at least $2$.
5. **Canonical transport to $D - W$ (`D.induce D.nonIsolatedSet`)**:
   `nonIsolatedClassPartition` and the digraph isomorphism `hClassDigraphNonIsolatedIso`.

## Main declarations

- `walkVertex_comp_left`, `walkVertex_comp_right`, `hLength_comp_eq_or_eq_succ`
- `inClassSet_adj_outClassSet`, `IsObstructionFree.existsUnique_mem_arcSpanVerts`,
  `lemma3_1b_counterexample`, `IsHWalk.existsUnique_subset_of_length_pos`
- `exists_hClassWalk_of_nonempty_walkObstructionFinset`
- `exists_isDirectedCycle_of_closed_walk_of_ne`
- `nonIsolatedClassPartition`, `isHClassPartition_nonIsolatedClassPartition`,
  `hClassDigraphNonIsolatedIso`

## Source correspondence

- `main.tex` (`arXiv:2105.00044v2`, Section 3):
  - `\label{obs1}` (Lemma 3.1(a)): `inClassSet_adj_outClassSet`
  - `\label{obs1}` (Lemma 3.1(b), repaired + counterexample):
    `IsObstructionFree.existsUnique_mem_arcSpanVerts`, `lemma3_1b_counterexample`
  - `\label{obs1}` (Lemma 3.1(c)): `IsHWalk.existsUnique_subset_of_length_pos`
  - `\label{obs1}` (Lemma 3.1(d)): `hLength_comp_eq_or_eq_succ`
  - Shared obstruction-index walk construction (lines 208–210, 398–409, 451–466, 498–500):
    `exists_hClassWalk_of_nonempty_walkObstructionFinset`
  - Shared closed-walk cycle reduction (lines 404, 408):
    `exists_isDirectedCycle_of_closed_walk_of_ne`

## Formalization notes

- Lemma 3.1(b) (`\label{obs1}`) states `d(x) ≠ 0` instead of `d⁻(x) ≠ 0` and `d⁺(x) ≠ 0`.
  `lemma3_1b_counterexample` constructs a 3-vertex loopless $H$-colored digraph where `x = 0` is
  obstruction-free with `d(0) = 2 ≠ 0` (`d⁻(0) = 0`) and lies in two distinct classes of
  $\mathscr{F}$; `IsObstructionFree.existsUnique_mem_arcSpanVerts` proves the sharp statement.
-/

@[expose] public section

open Finset Function Relation TauCeti

namespace Papers.arxiv_2105_00044

/-! ### 1. Walk Concatenation and Lemma 3.1(d) -/
section WalkConcat
variable {V C : Type*}

/-- Length of a concatenated walk `T₁.comp T₂`. -/
theorem length_comp_eq {D : Digraph V} {u v w : V}
    (T₁ : ArrowWalk D.AdjHom u v) (T₂ : ArrowWalk D.AdjHom v w) :
    (T₁.comp T₂).length = T₁.length + T₂.length := by
  induction T₂ with
  | nil => rfl
  | @cons b c p e ih =>
    let p' : ArrowWalk D.AdjHom v b := p
    change ((T₁.comp p' : ArrowWalk D.AdjHom u b).cons e).length =
      T₁.length + (p'.length + 1)
    change (T₁.comp p' : ArrowWalk D.AdjHom u b).length + 1 = T₁.length + (p'.length + 1)
    rw [ih]
    rfl

/-- Vertex indexing along `p.cons e` for indices `i ≤ p.length`. -/
theorem walkVertex_cons_of_le {D : Digraph V} {u v w : V}
    (p : ArrowWalk D.AdjHom u v) (e : D.AdjHom v w) {i : ℕ} (hi : i ≤ p.length) :
    walkVertex (p.cons e) i = walkVertex p i := by
  have hlen : (ArrowWalk.vertices p).length = p.length + 1 := by
    rw [ArrowWalk.vertices_eq_cons_map_target_arrows, List.length_cons, List.length_map,
      ArrowWalk.length_arrows]
  rw [walkVertex_def, walkVertex_def]
  simp only [ArrowWalk.vertices_cons, List.concat_eq_append, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left (by omega : i < (ArrowWalk.vertices p).length),
    List.getElem?_eq_getElem (by omega : i < (ArrowWalk.vertices p).length)]
  rfl

/-- Vertex indexing along a concatenated walk `T₁.comp T₂` on the left segment `i ≤ T₁.length`. -/
theorem walkVertex_comp_left {D : Digraph V} {u v w : V}
    (T₁ : ArrowWalk D.AdjHom u v) (T₂ : ArrowWalk D.AdjHom v w) {i : ℕ} (hi : i ≤ T₁.length) :
    walkVertex (T₁.comp T₂) i = walkVertex T₁ i := by
  induction T₂ with
  | nil => rfl
  | @cons b c p e ih =>
    let p' : ArrowWalk D.AdjHom v b := p
    have hi' : i ≤ (T₁.comp p' : ArrowWalk D.AdjHom u b).length := by
      rw [length_comp_eq]
      omega
    exact (walkVertex_cons_of_le (T₁.comp p' : ArrowWalk D.AdjHom u b) e hi').trans ih

/-- Vertex indexing along a concatenated walk `T₁.comp T₂` on the right segment
`T₁.length + j` (`j ≤ T₂.length`). -/
theorem walkVertex_comp_right {D : Digraph V} {u v w : V}
    (T₁ : ArrowWalk D.AdjHom u v) (T₂ : ArrowWalk D.AdjHom v w) {j : ℕ} (hj : j ≤ T₂.length) :
    walkVertex (T₁.comp T₂) (T₁.length + j) = walkVertex T₂ j := by
  induction T₂ generalizing j with
  | nil =>
    change j ≤ 0 at hj
    have hj0 : j = 0 := by omega
    subst hj0
    simp [walkVertex_length]
  | @cons b c p e ih =>
    let p' : ArrowWalk D.AdjHom v b := p
    change j ≤ p'.length + 1 at hj
    by_cases hjp : j ≤ p'.length
    · have hi' : T₁.length + j ≤ (T₁.comp p' : ArrowWalk D.AdjHom u b).length := by
        rw [length_comp_eq]
        omega
      exact (walkVertex_cons_of_le (T₁.comp p' : ArrowWalk D.AdjHom u b) e hi').trans
        ((ih hjp).trans (walkVertex_cons_of_le p' e hjp).symm)
    · have hj_eq : j = p'.length + 1 := by omega
      subst hj_eq
      have hlen1 :
          ((T₁.comp p' : ArrowWalk D.AdjHom u b).cons e).length = T₁.length + (p'.length + 1) := by
        change (T₁.comp p' : ArrowWalk D.AdjHom u b).length + 1 = T₁.length + (p'.length + 1)
        rw [length_comp_eq]
        omega
      rw [← hlen1]
      change walkVertex ((T₁.comp p' : ArrowWalk D.AdjHom u b).cons e)
        ((T₁.comp p' : ArrowWalk D.AdjHom u b).cons e).length =
        walkVertex (p'.cons e) (p'.cons e).length
      rw [walkVertex_length, walkVertex_length]

/-- If `u, v, w` are three pairwise distinct vertices in `D`, `T` is a `uv`-walk, and `T'` is a
`vw`-`H`-walk, then `l_H(T ∪ T')` equals either `l_H(T)` or `l_H(T) + 1`. -/
theorem hLength_comp_eq_or_eq_succ {D : Digraph V} {H : Digraph C} {ρ : V → V → C}
    {u v w : V} (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w)
    (T : ArrowWalk D.AdjHom u v) (T' : ArrowWalk D.AdjHom v w) (hT' : IsHWalk H ρ T') :
    hLength H ρ (T.comp T') = hLength H ρ T ∨ hLength H ρ (T.comp T') = hLength H ρ T + 1 := by
  have hlenT : 1 ≤ T.length := by
    cases T with
    | nil => exact (huv rfl).elim
    | cons _ _ => change 1 ≤ _ + 1; omega
  have hlenT' : 1 ≤ T'.length := by
    cases T' with
    | nil => exact (hvw rfl).elim
    | cons _ _ => change 1 ≤ _ + 1; omega
  have hlenComp : (T.comp T').length = T.length + T'.length := length_comp_eq T T'
  have hsub1 : walkObstructionFinset H ρ T ⊆ walkObstructionFinset H ρ (T.comp T') := by
    intro i hi
    obtain ⟨hi1, hiT, hobs⟩ := (mem_walkObstructionFinset_of_ne huv T).mp hi
    rw [mem_walkObstructionFinset_of_ne huw (T.comp T')]
    refine ⟨hi1, by omega, ?_⟩
    rw [walkVertex_comp_left T T' (by omega), walkVertex_comp_left T T' (by omega),
      walkVertex_comp_left T T' (by omega)]
    exact hobs
  have hsub2 : walkObstructionFinset H ρ (T.comp T') ⊆
      insert T.length (walkObstructionFinset H ρ T) := by
    intro i hi
    obtain ⟨hi1, hiComp, hobs⟩ := (mem_walkObstructionFinset_of_ne huw (T.comp T')).mp hi
    rw [Finset.mem_insert]
    by_cases hit : i = T.length
    · exact .inl hit
    · right
      by_cases hilt : i < T.length
      · rw [mem_walkObstructionFinset_of_ne huv T]
        refine ⟨hi1, hilt, ?_⟩
        rw [walkVertex_comp_left T T' (by omega), walkVertex_comp_left T T' (by omega),
          walkVertex_comp_left T T' (by omega)] at hobs
        exact hobs
      · exfalso
        have hgt : T.length < i := by omega
        let j := i - T.length
        have hj1 : 1 ≤ j := by omega
        have hjT' : j < T'.length := by omega
        have hi_eq : i = T.length + j := by omega
        have hi_sub : i - 1 = T.length + (j - 1) := by omega
        rw [hi_sub, hi_eq, Nat.add_assoc, walkVertex_comp_right T T' (by omega),
          walkVertex_comp_right T T' (by omega), walkVertex_comp_right T T' (by omega)] at hobs
        have hmemT' : j ∈ walkObstructionFinset H ρ T' :=
          (mem_walkObstructionFinset_of_ne hvw T').mpr ⟨hj1, hjT', hobs⟩
        rw [isHWalk_iff.mp hT'] at hmemT'
        exact Finset.notMem_empty j hmemT'
  have hnotmem : T.length ∉ walkObstructionFinset H ρ T := by
    intro hmem
    exact Nat.lt_irrefl _ ((mem_walkObstructionFinset_of_ne huv T).mp hmem).2.1
  rw [hLength_of_ne H ρ huw, hLength_of_ne H ρ huv]
  have hle : (walkObstructionFinset H ρ T).card ≤ (walkObstructionFinset H ρ (T.comp T')).card :=
    Finset.card_le_card hsub1
  have hge : (walkObstructionFinset H ρ (T.comp T')).card ≤
      (walkObstructionFinset H ρ T).card + 1 := by
    calc (walkObstructionFinset H ρ (T.comp T')).card
        ≤ (insert T.length (walkObstructionFinset H ρ T)).card := Finset.card_le_card hsub2
      _ = (walkObstructionFinset H ρ T).card + 1 := Finset.card_insert_of_notMem hnotmem
  omega

end WalkConcat

/-! ### 2. Lemma 3.1(a)–(c) and the Lemma 3.1(b) Counterexample -/
section LemmaThreeOne
variable {V C : Type*}

/-- If `F₁ ∈ N⁻_ℱ(x)` and `F₂ ∈ N⁺_ℱ(x)` in an `H`-class partition `ℱ` of `A(D)` (in particular
when `d⁻(x) ≠ 0` and `d⁺(x) ≠ 0`), then `(F₁, F₂)` is an arc of `C_ℱ(D)`. -/
theorem inClassSet_adj_outClassSet {D : Digraph V} {H : Digraph C} {ρ : V → V → C}
    {ℱ : Set (Set (V × V))} (hℱ : IsHClassPartition D H ρ ℱ) {x : V}
    {F₁ F₂ : ℱ} (hF₁ : F₁.1 ∈ inClassSet ℱ x) (hF₂ : F₂.1 ∈ outClassSet ℱ x) :
    (hClassDigraph D ℱ).Adj F₁ F₂ := by
  obtain ⟨_, u, hux⟩ := mem_inClassSet_iff.mp hF₁
  obtain ⟨_, w, hxw⟩ := mem_outClassSet_iff.mp hF₂
  exact ⟨u, x, w, hℱ.1 F₁.1 F₁.2 hux, hℱ.1 F₂.1 F₂.2 hxw, hux, hxw⟩

/-- If `x` is obstruction-free in `D` and has both nonzero in-degree (`∃ u, D.Adj u x`) and
nonzero out-degree (`∃ w, D.Adj x w`), then there is a unique class `F ∈ ℱ` such that
`x ∈ V(D⟨F⟩)`. -/
theorem IsObstructionFree.existsUnique_mem_arcSpanVerts {D : Digraph V} {H : Digraph C}
    {ρ : V → V → C} {ℱ : Set (Set (V × V))} (hℱ : IsHClassPartition D H ρ ℱ) {x : V}
    (hx : IsObstructionFree D H ρ x) (hin : ∃ u : V, D.Adj u x) (hout : ∃ w : V, D.Adj x w) :
    ∃! F : ℱ, x ∈ D.arcSpanVerts F.1 := by
  obtain ⟨u₀, hu₀x⟩ := hin
  obtain ⟨w₀, hxw₀⟩ := hout
  obtain ⟨F₀, hF₀, hux₀, hxw₀F⟩ := (hℱ.2.2.2.2 hu₀x hxw₀).mp (hx hu₀x hxw₀)
  refine ⟨⟨F₀, hF₀⟩, Digraph.mem_arcSpanVerts_iff.mpr ⟨w₀, .inl ⟨hxw₀, hxw₀F⟩⟩, fun G hGx ↦ ?_⟩
  obtain ⟨z, hxz | hzx⟩ := Digraph.mem_arcSpanVerts_iff.mp hGx
  · obtain ⟨F₁, hF₁, hux₁, hxzF₁⟩ := (hℱ.2.2.2.2 hu₀x hxz.1).mp (hx hu₀x hxz.1)
    have hF₀F₁ : F₀ = F₁ := hℱ.eq_of_mem hF₀ hF₁ hux₀ hux₁
    have hF₁G : F₁ = G.1 := hℱ.eq_of_mem hF₁ G.2 hxzF₁ hxz.2
    exact Subtype.ext (hF₁G.symm.trans hF₀F₁.symm)
  · obtain ⟨F₁, hF₁, hzxF₁, hxw₁⟩ := (hℱ.2.2.2.2 hzx.1 hxw₀).mp (hx hzx.1 hxw₀)
    have hF₀F₁ : F₀ = F₁ := hℱ.eq_of_mem hF₀ hF₁ hxw₀F hxw₁
    have hF₁G : F₁ = G.1 := hℱ.eq_of_mem hF₁ G.2 hzxF₁ hzx.2
    exact Subtype.ext (hF₁G.symm.trans hF₀F₁.symm)

/-- Finite counterexample showing uniqueness of `F ∈ ℱ` with `x ∈ V(D⟨F⟩)` fails without both
nonzero in-degree and nonzero out-degree: in the loopless 3-vertex digraph `D` with arcs
`{(0, 1), (0, 2)}`, color digraph `H = ⊥` on `Fin 2`, coloring `ρ(0, 1) = 0`, `ρ(0, 2) = 1`, and
`H`-class partition `ℱ = {{(0, 1)}, {(0, 2)}}`, vertex `0` is obstruction-free and non-isolated
(`d(0) = 2 ≠ 0`, `d⁻(0) = 0`), yet `0` belongs to `V(D⟨F⟩)` for two distinct classes in `ℱ`. -/
theorem lemma3_1b_counterexample :
    ∃ (D : Digraph (Fin 3)) (H : Digraph (Fin 2)) (ρ : Fin 3 → Fin 3 → Fin 2)
      (ℱ : Set (Set (Fin 3 × Fin 3))) (x : Fin 3),
      D.IsLoopless ∧
      IsHClassPartition D H ρ ℱ ∧
      IsObstructionFree D H ρ x ∧
      ¬ D.IsIsolatedVertex x ∧
      ∃ F₁ F₂ : ℱ, F₁ ≠ F₂ ∧ x ∈ D.arcSpanVerts F₁.1 ∧ x ∈ D.arcSpanVerts F₂.1 := by
  let D : Digraph (Fin 3) :=
    Digraph.ofArcSet {((0 : Fin 3), (1 : Fin 3)), ((0 : Fin 3), (2 : Fin 3))}
  let H : Digraph (Fin 2) := ⊥
  let ρ : Fin 3 → Fin 3 → Fin 2 := fun _ v ↦ if v = 1 then 0 else 1
  let F₁ : Set (Fin 3 × Fin 3) := {((0 : Fin 3), (1 : Fin 3))}
  let F₂ : Set (Fin 3 × Fin 3) := {((0 : Fin 3), (2 : Fin 3))}
  let ℱ : Set (Set (Fin 3 × Fin 3)) := {F₁, F₂}
  have hD_adj : ∀ u v : Fin 3, D.Adj u v ↔ (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) := by
    intro u v; simp [D, Digraph.ofArcSet_adj, Prod.mk.injEq]
  have hloopless : D.IsLoopless := by
    refine Digraph.isLoopless_iff.mpr fun u hu ↦ ?_
    rcases (hD_adj u u).mp hu with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> simp at h
  have hpart : IsHClassPartition D H ρ ℱ := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro F hF e he
      rcases hF with rfl | rfl <;> simp only [F₁, F₂, Set.mem_singleton_iff] at he <;>
        subst he <;> exact (hD_adj _ _).mpr (by simp)
    · intro F hF
      rcases hF with rfl | rfl
      · exact ⟨(0, 1), rfl⟩
      · exact ⟨(0, 2), rfl⟩
    · intro A hA B hB hne
      rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
      · exact (hne rfl).elim
      · exact Set.disjoint_singleton.mpr (by decide)
      · exact Set.disjoint_singleton.mpr (by decide)
      · exact (hne rfl).elim
    · ext ⟨u, v⟩
      simp only [ℱ, F₁, F₂, Set.sUnion_insert, Set.sUnion_singleton, Set.mem_union,
        Set.mem_singleton_iff, Prod.mk.injEq, Digraph.mem_arcSet_iff]
      rw [hD_adj]
    · intro u v w huv hvw
      exfalso
      rcases (hD_adj u v).mp huv with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
        rcases (hD_adj _ w).mp hvw with ⟨h0, _⟩ | ⟨h0, _⟩ <;> simp at h0
  have hobs : IsObstructionFree D H ρ 0 := by
    intro u w hu0 _
    rcases (hD_adj u 0).mp hu0 with ⟨_, h⟩ | ⟨_, h⟩ <;> simp at h
  have hnoniso : ¬ D.IsIsolatedVertex 0 := by
    intro hiso
    exact (Digraph.isIsolatedVertex_iff.mp hiso 1).1 ((hD_adj 0 1).mpr (.inl ⟨rfl, rfl⟩))
  refine ⟨D, H, ρ, ℱ, 0, hloopless, hpart, hobs, hnoniso,
    ⟨F₁, .inl rfl⟩, ⟨F₂, .inr rfl⟩, ?_, ?_, ?_⟩
  · intro heq
    have hF12 : F₁ = F₂ := congrArg Subtype.val heq
    have hmem : ((0 : Fin 3), (1 : Fin 3)) ∈ F₂ := hF12 ▸ rfl
    simp [F₂] at hmem
  · exact Digraph.mem_arcSpanVerts_iff.mpr
      ⟨1, .inl ⟨(hD_adj 0 1).mpr (.inl ⟨rfl, rfl⟩), rfl⟩⟩
  · exact Digraph.mem_arcSpanVerts_iff.mpr
      ⟨2, .inl ⟨(hD_adj 0 2).mpr (.inr ⟨rfl, rfl⟩), rfl⟩⟩

/-- If no index in `(i, j]` is an obstruction of `W`, then the `i`-th and `j`-th arcs of `W`
belong to the same class `F : ℱ`. -/
theorem eq_class_of_no_obstruction_between {D : Digraph V} {H : Digraph C} {ρ : V → V → C}
    {ℱ : Set (Set (V × V))} (hℱ : IsHClassPartition D H ρ ℱ) {s t : V}
    (W : ArrowWalk D.AdjHom s t) {i j : ℕ} (hij : i ≤ j) (hj : j < W.length)
    (hno : ∀ m : ℕ, i < m → m ≤ j → m ∉ walkObstructionFinset H ρ W)
    {F G : ℱ} (hiF : (walkVertex W i, walkVertex W (i + 1)) ∈ F.1)
    (hjG : (walkVertex W j, walkVertex W (j + 1)) ∈ G.1) : F = G := by
  induction j generalizing G with
  | zero =>
    have hi0 : i = 0 := by omega
    subst hi0
    exact Subtype.ext (hℱ.eq_of_mem F.2 G.2 hiF hjG)
  | succ j ih =>
    by_cases hle : i ≤ j
    · obtain ⟨Fmid, ⟨hFmid, hmid_mem⟩, -⟩ :=
        hℱ.existsUnique_mem (walkVertex_adj_succ W (by omega : j < W.length))
      have hF_mid : F = ⟨Fmid, hFmid⟩ :=
        ih (G := ⟨Fmid, hFmid⟩) hle (by omega) (fun m hm1 hm2 ↦ hno m hm1 (by omega)) hmid_mem
      have hnot_obs : j + 1 ∉ walkObstructionFinset H ρ W := hno (j + 1) (by omega) le_rfl
      have hadjH : H.Adj (ρ (walkVertex W j) (walkVertex W (j + 1)))
          (ρ (walkVertex W (j + 1)) (walkVertex W (j + 2))) := by
        by_cases hst : s = t
        · have hnot' := (mem_walkObstructionFinset_of_eq hst W).not.mp hnot_obs
          have h1 : predMod W.length (j + 1) = j := by rw [predMod_def]; simp
          have h2 : walkVertex W (succMod W.length (j + 1)) = walkVertex W (j + 2) := by
            rw [succMod_def]
            split_ifs with hwrap
            · calc walkVertex W 0 = s := walkVertex_zero W
                _ = t := hst
                _ = walkVertex W W.length := (walkVertex_length W).symm
                _ = walkVertex W (j + 2) := by rw [← hwrap]
            · rfl
          rw [h1, h2] at hnot'
          by_contra hnotH
          exact hnot' ⟨hj, hnotH⟩
        · have hnot' := (mem_walkObstructionFinset_of_ne hst W).not.mp hnot_obs
          simp only [Nat.add_sub_cancel] at hnot'
          by_contra hnotH
          exact hnot' ⟨by omega, hj, hnotH⟩
      obtain ⟨F', hF', h1, h2⟩ := (hℱ.2.2.2.2
        (walkVertex_adj_succ W (by omega : j < W.length))
        (walkVertex_adj_succ W hj)).mp hadjH
      have hmid_F' : Fmid = F' := hℱ.eq_of_mem hFmid hF' hmid_mem h1
      have hF'_G : F' = G.1 := hℱ.eq_of_mem hF' G.2 h2 hjG
      exact hF_mid.trans (Subtype.ext (hmid_F'.trans hF'_G))
    · have hi_eq : i = j + 1 := by omega
      subst hi_eq
      exact Subtype.ext (hℱ.eq_of_mem F.2 G.2 hiF hjG)

/-- If `W` is a walk of positive length in `D` with `O_H(W) = ∅` (`IsHWalk H ρ W`), then there is
a unique class `F ∈ ℱ` containing all arcs of `W`. -/
theorem IsHWalk.existsUnique_subset_of_length_pos {D : Digraph V} {H : Digraph C} {ρ : V → V → C}
    {ℱ : Set (Set (V × V))} (hℱ : IsHClassPartition D H ρ ℱ) {s t : V}
    {W : ArrowWalk D.AdjHom s t} (hW : IsHWalk H ρ W) (hlen : 1 ≤ W.length) :
    ∃! F : ℱ, ∀ i < W.length, (walkVertex W i, walkVertex W (i + 1)) ∈ F.1 := by
  obtain ⟨F₀, ⟨hF₀, h0_mem⟩, -⟩ :=
    hℱ.existsUnique_mem (walkVertex_adj_succ W (by omega : 0 < W.length))
  refine ⟨⟨F₀, hF₀⟩, fun i hi ↦ ?_, fun G hG ↦ ?_⟩
  · obtain ⟨Fi, ⟨hFi, hi_mem⟩, -⟩ := hℱ.existsUnique_mem (walkVertex_adj_succ W hi)
    have heq : (⟨F₀, hF₀⟩ : ℱ) = ⟨Fi, hFi⟩ :=
      eq_class_of_no_obstruction_between hℱ W (Nat.zero_le i) hi
        (fun m _ _ hmem ↦ by rw [isHWalk_iff.mp hW] at hmem; exact Finset.notMem_empty m hmem)
        h0_mem hi_mem
    exact (congrArg Subtype.val heq).symm ▸ hi_mem
  · exact Subtype.ext (hℱ.eq_of_mem G.2 hF₀ (hG 0 (by omega)) h0_mem)

end LemmaThreeOne

/-! ### 3. Obstruction-Index Walk Construction in $C_{\mathscr{F}}(D)$ -/
section ObstructionWalk
variable {V C : Type*}

/-- Build a walk in `C_ℱ(D)` from `F₀` through the classes of consecutive obstruction indices in a
strictly increasing list `αs`. -/
private theorem exists_hClassWalk_of_sorted_obstructions {D : Digraph V} {H : Digraph C}
    {ρ : V → V → C} {ℱ : Set (Set (V × V))} (hℱ : IsHClassPartition D H ρ ℱ) {s t : V}
    (hst : s ≠ t) (W : ArrowWalk D.AdjHom s t)
    (αs : List ℕ) (hsort : αs.Pairwise (· < ·))
    (hmem : ∀ m : ℕ, m ∈ αs ↔ m ∈ walkObstructionFinset H ρ W) :
    ∀ (k : ℕ) (hk : k < αs.length) (Fk : ℱ)
      (hFk : (walkVertex W αs[k], walkVertex W (αs[k] + 1)) ∈ Fk.1),
      ∃ (Flast : ℱ) (P : ArrowWalk (hClassDigraph D ℱ).AdjHom Fk Flast),
        P.length = αs.length - 1 - k ∧
        (walkVertex W αs[αs.length - 1], walkVertex W (αs[αs.length - 1] + 1)) ∈ Flast.1 := by
  intro k hk Fk hFk
  generalize hd : αs.length - 1 - k = d
  induction d generalizing k Fk with
  | zero =>
    have hk_last : k = αs.length - 1 := by omega
    refine ⟨Fk, .nil Fk, rfl, ?_⟩
    simpa [hk_last] using hFk
  | succ d ih =>
    have hk1 : k + 1 < αs.length := by omega
    let idx₁ := αs[k]
    let idx₂ := αs[k + 1]
    have hlt : idx₁ < idx₂ := List.Pairwise.rel_get_of_lt hsort (by omega : k < k + 1)
    have hobs₂ : idx₂ ∈ walkObstructionFinset H ρ W := (hmem idx₂).mp (List.getElem_mem hk1)
    obtain ⟨h1_idx₂, hlt_idx₂, _⟩ := (mem_walkObstructionFinset_of_ne hst W).mp hobs₂
    have hadj_prev : D.Adj (walkVertex W (idx₂ - 1)) (walkVertex W idx₂) := by
      conv_rhs => rw [← Nat.sub_add_cancel h1_idx₂]
      exact walkVertex_adj_succ W (by omega)
    have hadj_next : D.Adj (walkVertex W idx₂) (walkVertex W (idx₂ + 1)) :=
      walkVertex_adj_succ W hlt_idx₂
    obtain ⟨Fprev, ⟨hFprev, hprev_mem⟩, -⟩ := hℱ.existsUnique_mem hadj_prev
    obtain ⟨Fnext, ⟨hFnext, hnext_mem⟩, -⟩ := hℱ.existsUnique_mem hadj_next
    have hno_between : ∀ m : ℕ, idx₁ < m → m ≤ idx₂ - 1 →
        m ∉ walkObstructionFinset H ρ W := by
      intro m hm1 hm2 hm_obs
      have hm_mem : m ∈ αs := (hmem m).mpr hm_obs
      obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hm_mem
      by_cases hrk : r ≤ k
      · have hle : αs[r] ≤ idx₁ := by
          rcases lt_or_eq_of_le hrk with hlt' | rfl
          · exact le_of_lt (List.Pairwise.rel_get_of_lt hsort hlt')
          · exact le_rfl
        omega
      · have hge : idx₂ ≤ αs[r] := by
          rcases lt_or_eq_of_le (show k + 1 ≤ r by omega) with hlt' | rfl
          · exact le_of_lt (List.Pairwise.rel_get_of_lt hsort hlt')
          · exact le_rfl
        omega
    have hprev_mem' :
        (walkVertex W (idx₂ - 1), walkVertex W (idx₂ - 1 + 1)) ∈ Fprev :=
      (Nat.sub_add_cancel h1_idx₂).symm ▸ hprev_mem
    have hFk_eq : Fk = ⟨Fprev, hFprev⟩ :=
      eq_class_of_no_obstruction_between hℱ W (by omega : idx₁ ≤ idx₂ - 1)
        (by omega : idx₂ - 1 < W.length) hno_between hFk hprev_mem'
    have hadjC : (hClassDigraph D ℱ).Adj Fk ⟨Fnext, hFnext⟩ := by
      rw [hFk_eq]
      exact ⟨walkVertex W (idx₂ - 1), walkVertex W idx₂, walkVertex W (idx₂ + 1),
        hadj_prev, hadj_next, hprev_mem, hnext_mem⟩
    obtain ⟨Flast, P, hPlen, hFlast⟩ :=
      ih (k + 1) hk1 ⟨Fnext, hFnext⟩ (by simpa [idx₂] using hnext_mem) (by omega)
    refine ⟨Flast, ((ArrowWalk.nil Fk).cons ⟨hadjC⟩).comp P, ?_, hFlast⟩
    rw [length_comp_eq]
    change 1 + P.length = d + 1
    omega

/-- **Obstruction-index walk in `C_ℱ(D)`**: For any open walk `W : ArrowWalk D.AdjHom s t`
(`s ≠ t`) with `O_H(W) ≠ ∅`, let `F₀ : ℱ` be the class of `(walkVertex W 0, walkVertex W 1)`.
Then there exist `Flast : ℱ` and a walk `C' : ArrowWalk (hClassDigraph D ℱ).AdjHom F₀ Flast` such
that:
1. `C'.length = (walkObstructionFinset H ρ W).card` (so `hLength H ρ W = C'.length + 1`);
2. the final arc `(walkVertex W (W.length - 1), walkVertex W W.length)` belongs to `Flast.1`;
3. `1 ≤ C'.length` and `walkVertex C' 1 ≠ F₀`. -/
theorem exists_hClassWalk_of_nonempty_walkObstructionFinset {D : Digraph V} {H : Digraph C}
    {ρ : V → V → C} {ℱ : Set (Set (V × V))} (hℱ : IsHClassPartition D H ρ ℱ) {s t : V}
    (hst : s ≠ t) (W : ArrowWalk D.AdjHom s t) (hobs : (walkObstructionFinset H ρ W).Nonempty)
    {F₀ : ℱ} (hF₀ : (walkVertex W 0, walkVertex W 1) ∈ F₀.1) :
    ∃ (Flast : ℱ) (C' : ArrowWalk (hClassDigraph D ℱ).AdjHom F₀ Flast),
      C'.length = (walkObstructionFinset H ρ W).card ∧
      (walkVertex W (W.length - 1), walkVertex W W.length) ∈ Flast.1 ∧
      1 ≤ C'.length ∧
      walkVertex C' 1 ≠ F₀ := by
  let αs := (walkObstructionFinset H ρ W).sort (· ≤ ·)
  have hmem : ∀ m : ℕ, m ∈ αs ↔ m ∈ walkObstructionFinset H ρ W :=
    fun m ↦ Finset.mem_sort (· ≤ ·)
  have hlen : αs.length = (walkObstructionFinset H ρ W).card := Finset.length_sort (· ≤ ·)
  have hpos : 1 ≤ αs.length := by rw [hlen]; exact Finset.Nonempty.card_pos hobs
  have hsort : αs.Pairwise (· < ·) :=
    ((Finset.pairwise_sort (walkObstructionFinset H ρ W) (· ≤ ·)).and
      (List.nodup_iff_pairwise_ne.mp
        (Finset.sort_nodup (walkObstructionFinset H ρ W) (· ≤ ·)))).imp
      (fun h ↦ lt_of_le_of_ne h.1 h.2)
  let α₀ := αs[0]
  have hobs₀ : α₀ ∈ walkObstructionFinset H ρ W := (hmem α₀).mp (List.getElem_mem hpos)
  obtain ⟨h1_α₀, hlt_α₀, hnoH₀⟩ := (mem_walkObstructionFinset_of_ne hst W).mp hobs₀
  have hadj_prev₀ : D.Adj (walkVertex W (α₀ - 1)) (walkVertex W α₀) := by
    conv_rhs => rw [← Nat.sub_add_cancel h1_α₀]
    exact walkVertex_adj_succ W (by omega)
  have hadj_next₀ : D.Adj (walkVertex W α₀) (walkVertex W (α₀ + 1)) :=
    walkVertex_adj_succ W hlt_α₀
  obtain ⟨Fprev₀, ⟨hFprev₀, hprev₀_mem⟩, -⟩ := hℱ.existsUnique_mem hadj_prev₀
  obtain ⟨Fnext₀, ⟨hFnext₀, hnext₀_mem⟩, -⟩ := hℱ.existsUnique_mem hadj_next₀
  have hno_before₀ : ∀ m : ℕ, 0 < m → m ≤ α₀ - 1 → m ∉ walkObstructionFinset H ρ W := by
    intro m _ hm2 hm_obs
    obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp ((hmem m).mpr hm_obs)
    have hle : α₀ ≤ αs[r] := by
      rcases Nat.eq_zero_or_pos r with rfl | hrpos
      · exact le_rfl
      · exact le_of_lt (List.Pairwise.rel_get_of_lt hsort hrpos)
    omega
  have hprev₀_mem' :
      (walkVertex W (α₀ - 1), walkVertex W (α₀ - 1 + 1)) ∈ Fprev₀ :=
    (Nat.sub_add_cancel h1_α₀).symm ▸ hprev₀_mem
  have hF₀_eq : F₀ = ⟨Fprev₀, hFprev₀⟩ :=
    eq_class_of_no_obstruction_between hℱ W (Nat.zero_le _) (by omega : α₀ - 1 < W.length)
      hno_before₀ hF₀ hprev₀_mem'
  have hadjC₀ : (hClassDigraph D ℱ).Adj F₀ ⟨Fnext₀, hFnext₀⟩ := by
    rw [hF₀_eq]
    exact ⟨walkVertex W (α₀ - 1), walkVertex W α₀, walkVertex W (α₀ + 1),
      hadj_prev₀, hadj_next₀, hprev₀_mem, hnext₀_mem⟩
  have hne_F₀ : (⟨Fnext₀, hFnext₀⟩ : ℱ) ≠ F₀ := by
    intro heq
    have hmem₁ : (walkVertex W (α₀ - 1), walkVertex W α₀) ∈ F₀.1 := hF₀_eq ▸ hprev₀_mem
    rw [← heq] at hmem₁
    exact hnoH₀ ((hℱ.2.2.2.2 hadj_prev₀ hadj_next₀).mpr ⟨Fnext₀, hFnext₀, hmem₁, hnext₀_mem⟩)
  obtain ⟨Flast, P, hPlen, hFlast⟩ :=
    exists_hClassWalk_of_sorted_obstructions hℱ hst W αs hsort hmem 0 hpos
      ⟨Fnext₀, hFnext₀⟩ hnext₀_mem
  let step₀ : ArrowWalk (hClassDigraph D ℱ).AdjHom F₀ ⟨Fnext₀, hFnext₀⟩ :=
    (ArrowWalk.nil F₀).cons ⟨hadjC₀⟩
  let C' : ArrowWalk (hClassDigraph D ℱ).AdjHom F₀ Flast := step₀.comp P
  have hC'len : C'.length = αs.length := by
    dsimp [C', step₀]
    rw [length_comp_eq]
    change 1 + P.length = αs.length
    omega
  have hC'v1 : walkVertex C' 1 = ⟨Fnext₀, hFnext₀⟩ := by
    have h1 : 1 ≤ step₀.length := le_rfl
    change walkVertex (step₀.comp P) 1 = ⟨Fnext₀, hFnext₀⟩
    rw [walkVertex_comp_left step₀ P h1]
    exact walkVertex_length step₀
  let αlast := αs[αs.length - 1]
  have hobslast : αlast ∈ walkObstructionFinset H ρ W :=
    (hmem αlast).mp (List.getElem_mem (by omega))
  obtain ⟨h1_αlast, hlt_αlast, _⟩ := (mem_walkObstructionFinset_of_ne hst W).mp hobslast
  have hadj_end : D.Adj (walkVertex W (W.length - 1)) (walkVertex W W.length) := by
    have heq : (W.length - 1) + 1 = W.length := Nat.sub_add_cancel (by omega)
    conv_rhs => rw [← heq]
    exact walkVertex_adj_succ W (by omega)
  obtain ⟨Fend, ⟨hFend, hend_mem⟩, -⟩ := hℱ.existsUnique_mem hadj_end
  have hno_after : ∀ m : ℕ, αlast < m → m ≤ W.length - 1 → m ∉ walkObstructionFinset H ρ W := by
    intro m hm1 _ hm_obs
    obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp ((hmem m).mpr hm_obs)
    have hle : αs[r] ≤ αlast := by
      rcases lt_or_eq_of_le (show r ≤ αs.length - 1 by omega) with hlt' | heq
      · exact le_of_lt (List.Pairwise.rel_get_of_lt hsort hlt')
      · simp [αlast, heq]
    omega
  have hend_mem' :
      (walkVertex W (W.length - 1), walkVertex W (W.length - 1 + 1)) ∈ Fend :=
    (Nat.sub_add_cancel (by omega : 1 ≤ W.length)).symm ▸ hend_mem
  have hFlast_eq : Flast = ⟨Fend, hFend⟩ :=
    eq_class_of_no_obstruction_between hℱ W (by omega : αlast ≤ W.length - 1)
      (by omega : W.length - 1 < W.length) hno_after hFlast hend_mem'
  refine ⟨Flast, C', hC'len.trans hlen, ?_, ?_, ?_⟩
  · rw [hFlast_eq]; exact hend_mem
  · omega
  · rw [hC'v1]; exact hne_F₀

end ObstructionWalk

/-! ### 4. Non-Loop Simple Cycle Extraction from Closed Walks -/
section ClosedWalkCycle
variable {U : Type*}

/-- Build a walk in `G` from `walkVertex W a` to `walkVertex W b` (`a ≤ b ≤ W.length`) of length
`b - a` whose vertices match `walkVertex W (a + j)`. -/
private theorem exists_subwalk_walkVertex {G : Digraph U} {s t : U}
    (W : ArrowWalk G.AdjHom s t) :
    ∀ {a b : ℕ}, a ≤ b → b ≤ W.length →
      ∃ P : ArrowWalk G.AdjHom (walkVertex W a) (walkVertex W b),
        P.length = b - a ∧ ∀ j ≤ b - a, walkVertex P j = walkVertex W (a + j) := by
  intro a b hab hb
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero =>
    refine ⟨.nil _, by simp, fun j hj ↦ ?_⟩
    have hj0 : j = 0 := by omega
    subst hj0
    simp
  | succ d ih =>
    obtain ⟨P, hPlen, hPv⟩ := ih (by omega) (by omega)
    have hadj : G.Adj (walkVertex W (a + d)) (walkVertex W (a + d + 1)) :=
      walkVertex_adj_succ W (by omega)
    refine ⟨P.cons ⟨hadj⟩, ?_, fun j hj ↦ ?_⟩
    · change P.length + 1 = a + (d + 1) - a; omega
    · by_cases hjle : j ≤ d
      · exact (walkVertex_cons_of_le P ⟨hadj⟩ (by omega : j ≤ P.length)).trans (hPv j (by omega))
      · have hj_eq : j = d + 1 := by omega
        subst hj_eq
        have heq_len : (P.cons ⟨hadj⟩).length = d + 1 := by
          change P.length + 1 = d + 1; omega
        calc walkVertex (P.cons ⟨hadj⟩) (d + 1)
            = walkVertex (P.cons ⟨hadj⟩) (P.cons ⟨hadj⟩).length := by rw [heq_len]
          _ = walkVertex W (a + d + 1) := walkVertex_length (P.cons ⟨hadj⟩)

/-- Transport a walk along endpoint equalities while preserving length and `walkVertex`. -/
private def castArrowWalk {G : Digraph U} {a₁ a₂ b₁ b₂ : U} (ha : a₁ = a₂) (hb : b₁ = b₂)
    (W : ArrowWalk G.AdjHom a₁ b₁) : ArrowWalk G.AdjHom a₂ b₂ :=
  ha ▸ hb ▸ W

private theorem length_castArrowWalk {G : Digraph U} {a₁ a₂ b₁ b₂ : U} (ha : a₁ = a₂) (hb : b₁ = b₂)
    (W : ArrowWalk G.AdjHom a₁ b₁) : (castArrowWalk ha hb W).length = W.length := by
  subst ha; subst hb; rfl

private theorem walkVertex_castArrowWalk {G : Digraph U} {a₁ a₂ b₁ b₂ : U} (ha : a₁ = a₂)
    (hb : b₁ = b₂) (W : ArrowWalk G.AdjHom a₁ b₁) (i : ℕ) :
    walkVertex (castArrowWalk ha hb W) i = walkVertex W i := by
  subst ha; subst hb; rfl

/-- **Non-loop simple cycle extraction**: If `W : ArrowWalk G.AdjHom x x` is a closed walk in a
digraph `G` (possibly with loops) of positive length whose first step moves to a distinct vertex
`walkVertex W 1 ≠ x`, then `G` contains a simple directed cycle `L : List U` (`G.IsDirectedCycle L`)
with `2 ≤ L.length` (so `L` is not a loop) and `L.length ≤ W.length`. -/
theorem exists_isDirectedCycle_of_closed_walk_of_ne {G : Digraph U} {x : U}
    (W : ArrowWalk G.AdjHom x x) (hlen : 1 ≤ W.length) (hv1 : walkVertex W 1 ≠ x) :
    ∃ L : List U, G.IsDirectedCycle L ∧ 2 ≤ L.length ∧ L.length ≤ W.length := by
  generalize hn : W.length = n
  induction n using Nat.strongRecOn generalizing x W with
  | ind n ih =>
    subst hn
    have hlen2 : 2 ≤ W.length := by
      by_contra hlt1
      have hlen1 : W.length = 1 := by omega
      have hx1 : walkVertex W 1 = x := by
        rw [← hlen1, walkVertex_length]
      exact hv1 hx1
    let L : List U := List.ofFn fun i : Fin W.length ↦ walkVertex W i.val
    have hLlen : L.length = W.length := List.length_ofFn
    by_cases hnd : L.Nodup
    · refine ⟨L, ⟨?_, hnd, ?_, ?_⟩, by omega, by omega⟩
      · exact List.ne_nil_of_length_pos (by omega)
      · rw [List.isChain_iff_getElem]
        intro i hi
        simp only [L, List.getElem_ofFn, hLlen] at hi ⊢
        exact walkVertex_adj_succ W (by omega)
      · have hneL : L ≠ [] := List.ne_nil_of_length_pos (by omega)
        have hlast : L.getLast hneL = walkVertex W (W.length - 1) := by
          rw [List.getLast_eq_getElem]
          simp [L, hLlen]
        have hhead : L.head hneL = x := by
          rw [List.head_eq_getElem]
          simp [L]
        rw [hlast, hhead]
        have hadj_end : G.Adj (walkVertex W (W.length - 1)) (walkVertex W (W.length - 1 + 1)) :=
          walkVertex_adj_succ W (by omega)
        have heq_end : walkVertex W (W.length - 1 + 1) = x := by
          rw [Nat.sub_add_cancel (by omega : 1 ≤ W.length)]
          exact walkVertex_length W
        rwa [heq_end] at hadj_end
    · rw [List.nodup_ofFn, Function.not_injective_iff] at hnd
      obtain ⟨fi, fj, heq_ij, hij_ne⟩ := hnd
      let i : ℕ := fi.val
      let j : ℕ := fj.val
      have hi_lt : i < W.length := fi.isLt
      have hj_lt : j < W.length := fj.isLt
      have hij_val_ne : i ≠ j := Fin.val_ne_of_ne hij_ne
      have hv_eq : walkVertex W i = walkVertex W j := heq_ij
      wlog hij : i < j generalizing i j fi fj
      · exact this fj fi heq_ij.symm hij_ne.symm hj_lt hi_lt hij_val_ne.symm hv_eq.symm (by omega)
      by_cases hstep : walkVertex W (i + 1) ≠ walkVertex W i
      · obtain ⟨P, hPlen, hPv⟩ := exists_subwalk_walkVertex W (le_of_lt hij) (le_of_lt hj_lt)
        let P' : ArrowWalk G.AdjHom (walkVertex W i) (walkVertex W i) :=
          castArrowWalk rfl hv_eq.symm P
        have hP'len : P'.length = j - i := (length_castArrowWalk _ _ P).trans hPlen
        have hP'v1 : walkVertex P' 1 ≠ walkVertex W i := by
          rw [walkVertex_castArrowWalk, hPv 1 (by omega)]
          exact hstep
        obtain ⟨C, hC, hC2, hCle⟩ := ih (j - i) (by omega) P' (by omega) hP'v1 hP'len
        exact ⟨C, hC, hC2, hCle.trans (by omega)⟩
      · push Not at hstep
        have hi_pos : 0 < i := by
          by_contra hi0
          have hi_zero : i = 0 := by omega
          rw [hi_zero, walkVertex_zero W] at hstep
          exact hv1 hstep
        obtain ⟨P₁, hP₁len, hP₁v⟩ := exists_subwalk_walkVertex W (Nat.zero_le i) (le_of_lt hi_lt)
        obtain ⟨P₂, hP₂len, hP₂v⟩ := exists_subwalk_walkVertex W (le_of_lt hj_lt) le_rfl
        let Q₁ : ArrowWalk G.AdjHom x (walkVertex W i) :=
          castArrowWalk (walkVertex_zero W) rfl P₁
        let Q₂ : ArrowWalk G.AdjHom (walkVertex W i) x :=
          castArrowWalk hv_eq.symm (walkVertex_length W) P₂
        let Q : ArrowWalk G.AdjHom x x := Q₁.comp Q₂
        have hQlen : Q.length = W.length - (j - i) := by
          dsimp [Q]
          rw [length_comp_eq, length_castArrowWalk, length_castArrowWalk, hP₁len, hP₂len]
          omega
        have hQv1 : walkVertex Q 1 ≠ x := by
          have hle1 : 1 ≤ Q₁.length := by
            rw [length_castArrowWalk, hP₁len]; omega
          rw [walkVertex_comp_left Q₁ Q₂ hle1, walkVertex_castArrowWalk, hP₁v 1 (by omega),
            Nat.zero_add]
          exact hv1
        obtain ⟨C, hC, hC2, hCle⟩ := ih (W.length - (j - i)) (by omega) Q (by omega) hQv1 hQlen
        exact ⟨C, hC, hC2, hCle.trans (by omega)⟩

end ClosedWalkCycle

/-! ### 5. Canonical Transport to the Non-Isolated Subdigraph `D - W` -/
section NonIsolatedTransport
variable {V C : Type*}

/-- Lift an arc subset `F : Set (V × V)` of `D` to `D.induce D.nonIsolatedSet`. -/
def nonIsolatedArcSet (D : Digraph V) (F : Set (V × V)) :
    Set (D.nonIsolatedSet × D.nonIsolatedSet) :=
  {e | (e.1.1, e.2.1) ∈ F}

/-- Induced `H`-class partition on `D - W` (`D.induce D.nonIsolatedSet`). -/
def nonIsolatedClassPartition (D : Digraph V) (ℱ : Set (Set (V × V))) :
    Set (Set (D.nonIsolatedSet × D.nonIsolatedSet)) :=
  nonIsolatedArcSet D '' ℱ

private theorem mem_nonIsolatedSet_of_adj_left' {D : Digraph V} {u v : V} (h : D.Adj u v) :
    u ∈ D.nonIsolatedSet :=
  Digraph.mem_nonIsolatedSet_iff.mpr fun hiso ↦ (Digraph.isIsolatedVertex_iff.mp hiso v).1 h

private theorem mem_nonIsolatedSet_of_adj_right' {D : Digraph V} {u v : V} (h : D.Adj u v) :
    v ∈ D.nonIsolatedSet :=
  Digraph.mem_nonIsolatedSet_iff.mpr fun hiso ↦ (Digraph.isIsolatedVertex_iff.mp hiso u).2 h

theorem nonIsolatedArcSet_injective {D : Digraph V} {H : Digraph C} {ρ : V → V → C}
    {ℱ : Set (Set (V × V))} (hℱ : IsHClassPartition D H ρ ℱ) :
    Set.InjOn (nonIsolatedArcSet D) ℱ := by
  intro F₁ hF₁ F₂ hF₂ heq
  ext ⟨u, v⟩
  constructor
  · intro huv
    have hadj : D.Adj u v := hℱ.1 F₁ hF₁ huv
    let e : D.nonIsolatedSet × D.nonIsolatedSet :=
      (⟨u, mem_nonIsolatedSet_of_adj_left' hadj⟩, ⟨v, mem_nonIsolatedSet_of_adj_right' hadj⟩)
    have he₁ : e ∈ nonIsolatedArcSet D F₁ := huv
    rw [heq] at he₁
    exact he₁
  · intro huv
    have hadj : D.Adj u v := hℱ.1 F₂ hF₂ huv
    let e : D.nonIsolatedSet × D.nonIsolatedSet :=
      (⟨u, mem_nonIsolatedSet_of_adj_left' hadj⟩, ⟨v, mem_nonIsolatedSet_of_adj_right' hadj⟩)
    have he₂ : e ∈ nonIsolatedArcSet D F₂ := huv
    rw [← heq] at he₂
    exact he₂

/-- `nonIsolatedClassPartition D ℱ` is an `H`-class partition of `A(D - W)` under
`restrictColor ρ D.nonIsolatedSet`. -/
theorem isHClassPartition_nonIsolatedClassPartition {D : Digraph V} {H : Digraph C}
    {ρ : V → V → C} {ℱ : Set (Set (V × V))} (hℱ : IsHClassPartition D H ρ ℱ) :
    IsHClassPartition (D.induce D.nonIsolatedSet) H (restrictColor ρ D.nonIsolatedSet)
      (nonIsolatedClassPartition D ℱ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨F, hF, rfl⟩ ⟨u, v⟩ huv
    exact Digraph.induce_adj.mpr (hℱ.1 F hF huv)
  · rintro _ ⟨F, hF, rfl⟩
    obtain ⟨⟨u, v⟩, huv⟩ := hℱ.2.1 F hF
    have hadj : D.Adj u v := hℱ.1 F hF huv
    exact ⟨(⟨u, mem_nonIsolatedSet_of_adj_left' hadj⟩, ⟨v, mem_nonIsolatedSet_of_adj_right' hadj⟩),
      huv⟩
  · rintro _ ⟨F₁, hF₁, rfl⟩ _ ⟨F₂, hF₂, rfl⟩ hne
    rw [Set.disjoint_left]
    intro ⟨u, v⟩ h1 h2
    have hFne : F₁ ≠ F₂ := fun h ↦ hne (congrArg (nonIsolatedArcSet D) h)
    exact Set.disjoint_left.mp (hℱ.2.2.1 hF₁ hF₂ hFne) h1 h2
  · ext ⟨u, v⟩
    simp only [nonIsolatedClassPartition, nonIsolatedArcSet, Set.mem_sUnion, Set.mem_image,
      exists_exists_and_eq_and, Digraph.mem_arcSet_iff, Digraph.induce_adj]
    change (∃ a ∈ ℱ, (u.1, v.1) ∈ a) ↔ D.Adj u.1 v.1
    rw [← Set.mem_sUnion, hℱ.2.2.2.1, Digraph.mem_arcSet_iff]
  · intro u v w huv hvw
    rw [restrictColor_apply, restrictColor_apply,
      hℱ.2.2.2.2 (Digraph.induce_adj.mp huv) (Digraph.induce_adj.mp hvw)]
    simp only [nonIsolatedClassPartition, nonIsolatedArcSet, Set.mem_image,
      exists_exists_and_eq_and]
    rfl

/-- Canonical equivalence between `ℱ` and `nonIsolatedClassPartition D ℱ`. -/
noncomputable def nonIsolatedClassEquiv {D : Digraph V} {H : Digraph C} {ρ : V → V → C}
    {ℱ : Set (Set (V × V))} (hℱ : IsHClassPartition D H ρ ℱ) :
    ℱ ≃ nonIsolatedClassPartition D ℱ :=
  Equiv.Set.imageOfInjOn (nonIsolatedArcSet D) ℱ (nonIsolatedArcSet_injective hℱ)

@[simp] theorem nonIsolatedClassEquiv_apply_val {D : Digraph V} {H : Digraph C} {ρ : V → V → C}
    {ℱ : Set (Set (V × V))} (hℱ : IsHClassPartition D H ρ ℱ) (F : ℱ) :
    ((nonIsolatedClassEquiv hℱ F : nonIsolatedClassPartition D ℱ) :
      Set (D.nonIsolatedSet × D.nonIsolatedSet)) = nonIsolatedArcSet D F.1 := rfl

/-- Canonical digraph isomorphism `C_{ℱ_{D-W}}(D - W) ≃d C_ℱ(D)`. -/
noncomputable def hClassDigraphNonIsolatedIso {D : Digraph V} {H : Digraph C} {ρ : V → V → C}
    {ℱ : Set (Set (V × V))} (hℱ : IsHClassPartition D H ρ ℱ) :
    (hClassDigraph (D.induce D.nonIsolatedSet) (nonIsolatedClassPartition D ℱ)).Iso
      (hClassDigraph D ℱ) where
  toEquiv := (nonIsolatedClassEquiv hℱ).symm
  map_rel_iff' {A B} := by
    obtain ⟨F, rfl⟩ := (nonIsolatedClassEquiv hℱ).surjective A
    obtain ⟨G, rfl⟩ := (nonIsolatedClassEquiv hℱ).surjective B
    simp only [Equiv.symm_apply_apply, hClassDigraph_adj, nonIsolatedClassEquiv_apply_val]
    constructor
    · rintro ⟨u, v, w, huv, hvw, huF, hvG⟩
      exact ⟨⟨u, mem_nonIsolatedSet_of_adj_left' huv⟩,
        ⟨v, mem_nonIsolatedSet_of_adj_right' huv⟩,
        ⟨w, mem_nonIsolatedSet_of_adj_right' hvw⟩,
        Digraph.induce_adj.mpr huv, Digraph.induce_adj.mpr hvw, huF, hvG⟩
    · rintro ⟨u, v, w, huv, hvw, huF, hvG⟩
      exact ⟨u.1, v.1, w.1, Digraph.induce_adj.mp huv, Digraph.induce_adj.mp hvw, huF, hvG⟩

/-- Walk-preservativeness passes from `ℱ` on `D` to `nonIsolatedClassPartition D ℱ` on `D - W`. -/
theorem IsWalkPreservative.nonIsolated {D : Digraph V} {H : Digraph C} {ρ : V → V → C}
    {ℱ : Set (Set (V × V))} (hℱ : IsHClassPartition D H ρ ℱ) (hwp : IsWalkPreservative D ℱ) :
    IsWalkPreservative (D.induce D.nonIsolatedSet) (nonIsolatedClassPartition D ℱ) := by
  intro A B hadj z
  obtain ⟨F, rfl⟩ := (nonIsolatedClassEquiv hℱ).surjective A
  obtain ⟨G, rfl⟩ := (nonIsolatedClassEquiv hℱ).surjective B
  have hadjFG : (hClassDigraph D ℱ).Adj F G := by
    have h1 := (hClassDigraphNonIsolatedIso hℱ).map_rel_iff.mpr hadj
    simpa [hClassDigraphNonIsolatedIso] using h1
  have hzF : z.1.1 ∈ D.arcSpanVerts F.1 := by
    obtain ⟨u, hzu | huz⟩ := Digraph.mem_arcSpanVerts_iff.mp z.2
    · exact Digraph.mem_arcSpanVerts_iff.mpr ⟨u.1, .inl ⟨Digraph.induce_adj.mp hzu.1, hzu.2⟩⟩
    · exact Digraph.mem_arcSpanVerts_iff.mpr ⟨u.1, .inr ⟨Digraph.induce_adj.mp huz.1, huz.2⟩⟩
  obtain ⟨w, hwG, hreach⟩ := hwp hadjFG ⟨z.1.1, hzF⟩
  have hw_noniso : w.1 ∈ D.nonIsolatedSet :=
    Digraph.arcSpanVerts_subset_nonIsolatedSet (D := D) (F := G.1) hwG
  have hwG' : (⟨w.1, hw_noniso⟩ : D.nonIsolatedSet) ∈
      (D.induce D.nonIsolatedSet).arcSpanVerts (nonIsolatedClassEquiv hℱ G).1 := by
    obtain ⟨u, hwu | huw⟩ := Digraph.mem_arcSpanVerts_iff.mp hwG
    · exact Digraph.mem_arcSpanVerts_iff.mpr ⟨⟨u, mem_nonIsolatedSet_of_adj_right' hwu.1⟩,
        .inl ⟨Digraph.induce_adj.mpr hwu.1, hwu.2⟩⟩
    · exact Digraph.mem_arcSpanVerts_iff.mpr ⟨⟨u, mem_nonIsolatedSet_of_adj_left' huw.1⟩,
        .inr ⟨Digraph.induce_adj.mpr huw.1, huw.2⟩⟩
  have hwF' : (⟨w.1, hw_noniso⟩ : D.nonIsolatedSet) ∈
      (D.induce D.nonIsolatedSet).arcSpanVerts (nonIsolatedClassEquiv hℱ F).1 := by
    obtain ⟨u, hwu | huw⟩ := Digraph.mem_arcSpanVerts_iff.mp w.2
    · exact Digraph.mem_arcSpanVerts_iff.mpr ⟨⟨u, mem_nonIsolatedSet_of_adj_right' hwu.1⟩,
        .inl ⟨Digraph.induce_adj.mpr hwu.1, hwu.2⟩⟩
    · exact Digraph.mem_arcSpanVerts_iff.mpr ⟨⟨u, mem_nonIsolatedSet_of_adj_left' huw.1⟩,
        .inr ⟨Digraph.induce_adj.mpr huw.1, huw.2⟩⟩
  refine ⟨⟨⟨w.1, hw_noniso⟩, hwF'⟩, hwG', ?_⟩
  have hlift : ∀ {a b : D.arcSpanVerts F.1},
      ReflTransGen (D.arcInduce F.1).Adj a b →
      ∀ (ha : a.1 ∈ D.nonIsolatedSet) (hb : b.1 ∈ D.nonIsolatedSet)
        (ha' : (⟨a.1, ha⟩ : D.nonIsolatedSet) ∈
          (D.induce D.nonIsolatedSet).arcSpanVerts (nonIsolatedClassEquiv hℱ F).1)
        (hb' : (⟨b.1, hb⟩ : D.nonIsolatedSet) ∈
          (D.induce D.nonIsolatedSet).arcSpanVerts (nonIsolatedClassEquiv hℱ F).1),
        ReflTransGen ((D.induce D.nonIsolatedSet).arcInduce (nonIsolatedClassEquiv hℱ F).1).Adj
          ⟨⟨a.1, ha⟩, ha'⟩ ⟨⟨b.1, hb⟩, hb'⟩ := by
    intro a b hr
    induction hr with
    | refl =>
      intro ha hb ha' hb'
      exact .refl
    | @tail x y _ hxy ih =>
      intro ha hy ha' hy'
      have hx : x.1 ∈ D.nonIsolatedSet := mem_nonIsolatedSet_of_adj_left' hxy.1
      have hx' : (⟨x.1, hx⟩ : D.nonIsolatedSet) ∈
          (D.induce D.nonIsolatedSet).arcSpanVerts (nonIsolatedClassEquiv hℱ F).1 :=
        Digraph.mem_arcSpanVerts_iff.mpr ⟨⟨y.1, hy⟩,
          .inl ⟨Digraph.induce_adj.mpr hxy.1, hxy.2⟩⟩
      exact (ih ha hx ha' hx').tail ⟨Digraph.induce_adj.mpr hxy.1, hxy.2⟩
  exact hlift hreach z.1.2 hw_noniso z.2 hwF'

end NonIsolatedTransport

end Papers.arxiv_2105_00044
