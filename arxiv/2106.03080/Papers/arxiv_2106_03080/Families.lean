module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Jannesari, "On minimal doubly
   resolving sets in graphs", arXiv:2106.03080 (arXiv:2106.03080v2),
   https://arxiv.org/abs/2106.03080. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.StructuralDecomposition.Modular
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_2106_03080.BoundsAndTwins

import Mathlib.Tactic.Abel
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Doubly Resolving Numbers of Cycles, Complete Bipartite Graphs, and Split Joins

This module formalizes the exact doubly resolving numbers of cycle graphs, complete bipartite
graphs, and the join $K_2 \vee \overline{K_n}$ from Mohsen Jannesari, *On doubly resolving sets in
graphs* (`arXiv:2106.03080v2`), together with rotation automorphisms and vertex-transitive doubly
basis existence on cycles, built on the canonical `PaperLib` carriers
`SimpleGraph.DoublyResolves`, `SimpleGraph.IsDoublyResolvingSet`, `SimpleGraph.doublyMetricDim`,
`SimpleGraph.IsDoublyResolvingBasis`, and `SimpleGraph.AreTwins`:

1. **Cycle graphs**: connectedness (`connected_cycleGraph`), exact shortest-path distance formula
   (`dist_cycleGraph`), cyclic rotation automorphism (`cycleGraphAddIso`), odd/even doubly
   resolving numbers (`doublyMetricDim_cycleGraph_of_odd`, `doublyMetricDim_cycleGraph_of_even`),
   and existence of a doubly resolving basis containing any prescribed vertex
   (`exists_isDoublyResolvingBasis_mem_cycleGraph`).
2. **Complete bipartite graphs**: symmetry isomorphism (`completeBipartiteGraphComm`),
   connectedness (`connected_completeBipartiteGraph`), exact intra-part and cross-part distances,
   pairwise false-twin structure of the partite sets, and exact doubly resolving numbers over
   general finite types (`doublyMetricDim_completeBipartiteGraph`) and `Fin r` / `Fin s`
   (`doublyMetricDim_completeBipartiteGraph_fin`, `doublyMetricDim_completeBipartiteGraph_one_fin`,
   `doublyMetricDim_completeBipartiteGraph_two_fin`).
3. **Join $K_2 \vee \overline{K_n}$**: connectedness (`connected_join_completeGraph_compl`), exact
   distances, pairwise true-twin and false-twin structure on
   `(completeGraph X).join (completeGraph Y)ᶜ`, and the exact formula
   $\psi(K_2 \vee \overline{K_n}) = n + 1$ (`doublyMetricDim_join_completeGraph_two_compl`,
   `doublyMetricDim_join_completeGraph_two_compl_fin`).

## Source correspondence

* `` (`main.tex`, lines 136--143):
  `connected_cycleGraph`, `dist_cycleGraph`, `cycleGraphAddIso`,
  `doublyMetricDim_cycleGraph_of_odd`, `doublyMetricDim_cycleGraph_of_even`,
  `exists_isDoublyResolvingBasis_mem_cycleGraph`.
* `` (lines 195--228): `completeBipartiteGraphComm`,
  `connected_completeBipartiteGraph`, `dist_completeBipartiteGraph_inl_inl`,
  `dist_completeBipartiteGraph_inr_inr`, `dist_completeBipartiteGraph_inl_inr`,
  `dist_completeBipartiteGraph_inr_inl`, `doublyMetricDim_completeBipartiteGraph`,
  `doublyMetricDim_completeBipartiteGraph_fin`,
  `doublyMetricDim_completeBipartiteGraph_one_fin`,
  `doublyMetricDim_completeBipartiteGraph_two_fin`.
* `` (lines 259--270): `connected_join_completeGraph_compl`,
  `dist_join_completeGraph_compl_inl_inl`, `dist_join_completeGraph_compl_inr_inr`,
  `dist_join_completeGraph_compl_inl_inr`, `dist_join_completeGraph_compl_inr_inl`,
  `doublyMetricDim_join_completeGraph_two_compl`,
  `doublyMetricDim_join_completeGraph_two_compl_fin`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2106_03080

open SimpleGraph

/-! ### 1. Cycle Graphs -/

section CycleGraphs

/-- Connectedness of `cycleGraph n` whenever `1 ≤ n`. -/
theorem connected_cycleGraph {n : ℕ} (hn : 1 ≤ n) : (cycleGraph n).Connected := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact connected_cycleGraph_add_one

private lemma cycleGraph_adj_val_step {n : ℕ} (hn : 3 ≤ n) {u v : Fin n}
    (hadj : (cycleGraph n).Adj u v) :
    v.1 = u.1 + 1 ∨ u.1 = v.1 + 1 ∨ (u.1 = n - 1 ∧ v.1 = 0) ∨ (v.1 = n - 1 ∧ u.1 = 0) := by
  have : NeZero n := ⟨by omega⟩
  have h1 : (1 : Fin n).1 = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  have hsucc : ∀ {a b : Fin n}, b = a + 1 → b.1 = a.1 + 1 ∨ (a.1 = n - 1 ∧ b.1 = 0) := by
    rintro a b rfl
    rw [Fin.val_add, h1]
    by_cases hlt : a.1 + 1 < n
    · exact Or.inl (Nat.mod_eq_of_lt hlt)
    · have ha : a.1 + 1 = n := by have := a.isLt; omega
      exact Or.inr ⟨by omega, by rw [ha, Nat.mod_self]⟩
  rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with h | h
  · rcases hsucc h with h' | h'
    · exact Or.inl h'
    · exact Or.inr (Or.inr (Or.inl h'))
  · rcases hsucc h with h' | h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr (Or.inr h'))

private lemma walk_length_cycleGraph_ge {n : ℕ} (hn : 3 ≤ n) {i j : Fin n}
    (p : (cycleGraph n).Walk i j) :
    min (max i.1 j.1 - min i.1 j.1) (n - (max i.1 j.1 - min i.1 j.1)) ≤ p.length := by
  induction p with
  | nil => simp
  | @cons u v w hadj q ih =>
    have := u.isLt; have := v.isLt; have := w.isLt
    have := cycleGraph_adj_val_step hn hadj
    rw [Walk.length_cons]; omega

private lemma exists_walk_cycleGraph_arc {n : ℕ} (hn : 3 ≤ n) :
    ∀ (d : ℕ) (x y : Fin n), (y - x).1 = d → ∃ w : (cycleGraph n).Walk x y, w.length = d
  | 0, x, y, h => by
    have : NeZero n := ⟨by omega⟩
    obtain rfl : x = y := (sub_eq_zero.mp (Fin.ext (by simpa using h))).symm
    exact ⟨.nil, rfl⟩
  | d + 1, x, y, h => by
    have : NeZero n := ⟨by omega⟩
    have hv1 : (1 : Fin n).1 = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
    have h1 : (1 : Fin n) ≤ y - x := by rw [Fin.le_iff_val_le_val, hv1]; omega
    have hd' : (y - (x + 1)).1 = d := by
      have hdiff : y - (x + 1) = (y - x) - 1 := by abel
      rw [hdiff, Fin.sub_val_of_le h1, hv1]; omega
    obtain ⟨w', hw'⟩ := exists_walk_cycleGraph_arc hn d (x + 1) y hd'
    exact ⟨.cons (TauCeti.cycleGraph_adj_add_one hn x) w', by simp [hw']⟩

/-- Exact shortest-path distance in `cycleGraph n` for `3 ≤ n`: the minimum of the two arc lengths
around the cycle between `i` and `j`. -/
theorem dist_cycleGraph {n : ℕ} (hn : 3 ≤ n) (i j : Fin n) :
    (cycleGraph n).dist i j =
      min (max i.1 j.1 - min i.1 j.1) (n - (max i.1 j.1 - min i.1 j.1)) := by
  have hconn : (cycleGraph n).Connected := connected_cycleGraph (by omega)
  apply le_antisymm
  · obtain ⟨w₁, hw₁⟩ := exists_walk_cycleGraph_arc hn (j - i).1 i j rfl
    obtain ⟨w₂, hw₂⟩ := exists_walk_cycleGraph_arc hn (i - j).1 j i rfl
    have hle1 : (cycleGraph n).dist i j ≤ (j - i).1 := ((cycleGraph n).dist_le w₁).trans_eq hw₁
    have hle2 : (cycleGraph n).dist i j ≤ (i - j).1 := by
      rw [(cycleGraph n).dist_comm]; exact ((cycleGraph n).dist_le w₂).trans_eq hw₂
    by_cases hij : i = j
    · subst hij; simp
    · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
      · have h1 := Fin.sub_val_of_le (Fin.le_iff_val_le_val.mpr hlt.le)
        have h2 := Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr hlt)
        omega
      · have h1 := Fin.sub_val_of_le (Fin.le_iff_val_le_val.mpr hgt.le)
        have h2 := Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr hgt)
        omega
  · obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist i j
    rw [← hp]; exact walk_length_cycleGraph_ge hn p

/-- Cyclic rotation automorphism of `cycleGraph n` sending `v ↦ v + c`. -/
@[expose]
def cycleGraphAddIso (n : ℕ) [NeZero n] (c : Fin n) : cycleGraph n ≃g cycleGraph n where
  toEquiv := Equiv.addRight c
  map_rel_iff' := by
    intro a b
    change (cycleGraph n).Adj (a + c) (b + c) ↔ (cycleGraph n).Adj a b
    have h1 : (a + c) - (b + c) = a - b := by abel
    have h2 : (b + c) - (a + c) = b - a := by abel
    rw [cycleGraph_adj', cycleGraph_adj', h1, h2]

/-- Evaluation of `cycleGraphAddIso` at a vertex `v : Fin n`. -/
@[simp]
theorem cycleGraphAddIso_apply (n : ℕ) [NeZero n] (c v : Fin n) :
    cycleGraphAddIso n c v = v + c := rfl

/-- Evaluation of `(cycleGraphAddIso n c).symm` at a vertex `v : Fin n`. -/
@[simp]
theorem cycleGraphAddIso_symm_apply (n : ℕ) [NeZero n] (c v : Fin n) :
    (cycleGraphAddIso n c).symm v = v - c := by
  change (Equiv.addRight c).symm v = v - c
  simp [sub_eq_add_neg]

/-- The doubly resolving number of an odd cycle `cycleGraph n` (`3 ≤ n`, `Odd n`) equals `2`. -/
theorem doublyMetricDim_cycleGraph_of_odd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    (cycleGraph n).doublyMetricDim = 2 := by
  simp [doublyMetricDim_cycleGraph_eq hn, hodd]

/-- The doubly resolving number of an even cycle `cycleGraph n` (`3 ≤ n`, `Even n`) equals `3`. -/
theorem doublyMetricDim_cycleGraph_of_even {n : ℕ} (hn : 3 ≤ n) (heven : Even n) :
    (cycleGraph n).doublyMetricDim = 3 := by
  have hnot : ¬ Odd n := Nat.not_odd_iff_even.mpr heven
  simp [doublyMetricDim_cycleGraph_eq hn, hnot]

/-- By cyclic rotation invariance, every vertex `v₀ : Fin n` of `cycleGraph n` (`3 ≤ n`) belongs
to a doubly resolving basis of cardinality `if Odd n then 2 else 3`. -/
theorem exists_isDoublyResolvingBasis_mem_cycleGraph {n : ℕ} (hn : 3 ≤ n) (v₀ : Fin n) :
    ∃ B : Set (Fin n),
      (cycleGraph n).IsDoublyResolvingBasis B ∧ v₀ ∈ B ∧ B.ncard = (if Odd n then 2 else 3) := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨B₀, hB₀⟩ := exists_isDoublyResolvingBasis (cycleGraph n)
  have hcard₀ : B₀.ncard = if Odd n then 2 else 3 :=
    (((cycleGraph n).isDoublyResolvingBasis_iff B₀).mp hB₀).2.2.trans
      (doublyMetricDim_cycleGraph_eq hn)
  have hne : B₀.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty.mp hemp, Set.ncard_empty] at hcard₀
    split_ifs at hcard₀
  obtain ⟨b₀, hb₀⟩ := hne
  let e := cycleGraphAddIso n (v₀ - b₀)
  refine ⟨e '' B₀, (isDoublyResolvingBasis_image_iso_iff e).mpr hB₀, ?_, ?_⟩
  · exact ⟨b₀, hb₀, by rw [cycleGraphAddIso_apply]; abel⟩
  · rw [Set.ncard_image_of_injective _ e.injective, hcard₀]

end CycleGraphs

/-! ### 2. Complete Bipartite Graphs -/

section CompleteBipartiteGraphs

variable {X Y : Type*}

/-- Symmetry isomorphism `completeBipartiteGraph X Y ≃g completeBipartiteGraph Y X` swapping the
two partite sets. -/
@[expose]
def completeBipartiteGraphComm (X Y : Type*) :
    completeBipartiteGraph X Y ≃g completeBipartiteGraph Y X where
  toEquiv := Equiv.sumComm X Y
  map_rel_iff' := by
    intro a b
    cases a <;> cases b <;> simp [completeBipartiteGraph_adj, and_comm, or_comm]

/-- A complete bipartite graph `completeBipartiteGraph X Y` with both partite sets nonempty is
connected. -/
theorem connected_completeBipartiteGraph [Nonempty X] [Nonempty Y] :
    (completeBipartiteGraph X Y).Connected := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  refine (completeBipartiteGraph X Y).connected_iff_exists_forall_reachable.mpr
    ⟨.inl x₀, fun v ↦ ?_⟩
  rcases v with x | y
  · exact (by simp : (completeBipartiteGraph X Y).Adj (.inl x₀) (.inr y₀)).reachable.trans
      (by simp : (completeBipartiteGraph X Y).Adj (.inr y₀) (.inl x)).reachable
  · exact (by simp : (completeBipartiteGraph X Y).Adj (.inl x₀) (.inr y)).reachable

/-- Cross-part distance `1` from `Sum.inl x` to `Sum.inr y` in `completeBipartiteGraph X Y`. -/
theorem dist_completeBipartiteGraph_inl_inr (x : X) (y : Y) :
    (completeBipartiteGraph X Y).dist (.inl x) (.inr y) = 1 :=
  dist_eq_one_iff_adj.mpr (by simp)

/-- Cross-part distance `1` from `Sum.inr y` to `Sum.inl x` in `completeBipartiteGraph X Y`. -/
theorem dist_completeBipartiteGraph_inr_inl (y : Y) (x : X) :
    (completeBipartiteGraph X Y).dist (.inr y) (.inl x) = 1 :=
  dist_eq_one_iff_adj.mpr (by simp)

/-- Distance `2` between distinct left-part vertices in `completeBipartiteGraph X Y` when
`Nonempty Y`. -/
theorem dist_completeBipartiteGraph_inl_inl_of_ne [Nonempty Y] {x₁ x₂ : X} (h : x₁ ≠ x₂) :
    (completeBipartiteGraph X Y).dist (.inl x₁) (.inl x₂) = 2 := by
  have _ : Nonempty X := ⟨x₁⟩
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  apply le_antisymm
  · have h1 : (completeBipartiteGraph X Y).Adj (.inl x₁) (.inr y₀) := by simp
    have h2 : (completeBipartiteGraph X Y).Adj (.inr y₀) (.inl x₂) := by simp
    exact (completeBipartiteGraph X Y).dist_le (Walk.cons h1 (Walk.cons h2 .nil))
  · have hpos :=
      (connected_completeBipartiteGraph (X := X) (Y := Y)).pos_dist_of_ne (Sum.inl_injective.ne h)
    have hne1 : (completeBipartiteGraph X Y).dist (.inl x₁) (.inl x₂) ≠ 1 := by
      rw [ne_eq, dist_eq_one_iff_adj]; simp
    omega

/-- Distance `2` between distinct right-part vertices in `completeBipartiteGraph X Y` when
`Nonempty X`. -/
theorem dist_completeBipartiteGraph_inr_inr_of_ne [Nonempty X] {y₁ y₂ : Y} (h : y₁ ≠ y₂) :
    (completeBipartiteGraph X Y).dist (.inr y₁) (.inr y₂) = 2 := by
  rw [← (completeBipartiteGraphComm X Y).dist_eq (.inr y₁) (.inr y₂)]
  exact dist_completeBipartiteGraph_inl_inl_of_ne h

/-- Exact distance between two left-part vertices in `completeBipartiteGraph X Y` when `Nonempty Y`:
`0` if equal, `2` if distinct. -/
theorem dist_completeBipartiteGraph_inl_inl [DecidableEq X] [Nonempty Y] (x₁ x₂ : X) :
    (completeBipartiteGraph X Y).dist (.inl x₁) (.inl x₂) = if x₁ = x₂ then 0 else 2 := by
  split_ifs with h
  · subst h; simp
  · exact dist_completeBipartiteGraph_inl_inl_of_ne h

/-- Exact distance between two right-part vertices in `completeBipartiteGraph X Y` when
`Nonempty X`: `0` if equal, `2` if distinct. -/
theorem dist_completeBipartiteGraph_inr_inr [DecidableEq Y] [Nonempty X] (y₁ y₂ : Y) :
    (completeBipartiteGraph X Y).dist (.inr y₁) (.inr y₂) = if y₁ = y₂ then 0 else 2 := by
  split_ifs with h
  · subst h; simp
  · exact dist_completeBipartiteGraph_inr_inr_of_ne h

/-- Every two distinct vertices in the left part `Set.range Sum.inl` of
`completeBipartiteGraph X Y` are false twins. -/
theorem pairwise_isFalseTwin_completeBipartiteGraph_range_inl :
    (Set.range (Sum.inl : X → X ⊕ Y)).Pairwise (completeBipartiteGraph X Y).IsFalseTwin := by
  rintro _ ⟨x₁, rfl⟩ _ ⟨x₂, rfl⟩ hne
  exact ⟨hne, by simp, fun w _ _ ↦ by rcases w with x | y <;> simp⟩

/-- Every two distinct vertices in the right part `Set.range Sum.inr` of
`completeBipartiteGraph X Y` are false twins. -/
theorem pairwise_isFalseTwin_completeBipartiteGraph_range_inr :
    (Set.range (Sum.inr : Y → X ⊕ Y)).Pairwise (completeBipartiteGraph X Y).IsFalseTwin := by
  rintro _ ⟨y₁, rfl⟩ _ ⟨y₂, rfl⟩ hne
  exact ⟨hne, by simp, fun w _ _ ↦ by rcases w with x | y <;> simp⟩

/-- Every two distinct vertices in `Set.range Sum.inl` are twins in `completeBipartiteGraph X Y`. -/
theorem pairwise_areTwins_completeBipartiteGraph_range_inl :
    (Set.range (Sum.inl : X → X ⊕ Y)).Pairwise (completeBipartiteGraph X Y).AreTwins :=
  fun _ hu _ hv hne ↦ (pairwise_isFalseTwin_completeBipartiteGraph_range_inl hu hv hne).areTwins

/-- Every two distinct vertices in `Set.range Sum.inr` are twins in `completeBipartiteGraph X Y`. -/
theorem pairwise_areTwins_completeBipartiteGraph_range_inr :
    (Set.range (Sum.inr : Y → X ⊕ Y)).Pairwise (completeBipartiteGraph X Y).AreTwins :=
  fun _ hu _ hv hne ↦ (pairwise_isFalseTwin_completeBipartiteGraph_range_inr hu hv hne).areTwins

private lemma ncard_range_inl_eq [Fintype X] :
    (Set.range (Sum.inl : X → X ⊕ Y)).ncard = Fintype.card X := by
  rw [Set.ncard_range_of_injective Sum.inl_injective, Nat.card_eq_fintype_card]

private lemma ncard_range_inr_eq [Fintype Y] :
    (Set.range (Sum.inr : Y → X ⊕ Y)).ncard = Fintype.card Y := by
  rw [Set.ncard_range_of_injective Sum.inr_injective, Nat.card_eq_fintype_card]

private lemma ncard_eq_inter_range_inl_add_inr [Finite X] [Finite Y] (W : Set (X ⊕ Y)) :
    W.ncard = (W ∩ Set.range Sum.inl).ncard + (W ∩ Set.range Sum.inr).ncard := by
  have hdisj : Disjoint (W ∩ Set.range Sum.inl) (W ∩ Set.range Sum.inr) := by
    rw [Set.disjoint_left]
    rintro _ ⟨_, ⟨x, rfl⟩⟩ ⟨_, ⟨y, hy⟩⟩
    exact Sum.inl_ne_inr hy.symm
  have hunion : (W ∩ Set.range Sum.inl) ∪ (W ∩ Set.range Sum.inr) = W := by
    ext z; rcases z with x | y <;> simp
  rw [← Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hunion]

private lemma card_sub_one_le_inter_inl [Fintype X] [Finite Y] {G : SimpleGraph (X ⊕ Y)}
    (hpw : (Set.range (Sum.inl : X → X ⊕ Y)).Pairwise G.AreTwins)
    {W : Set (X ⊕ Y)} (hW : G.IsDoublyResolvingSet W) :
    Fintype.card X - 1 ≤ (W ∩ Set.range Sum.inl).ncard := by
  have h := ncard_sub_one_le_ncard_inter_of_pairwise_areTwins hpw hW
  rwa [ncard_range_inl_eq] at h

private lemma card_sub_one_le_inter_inr [Finite X] [Fintype Y] {G : SimpleGraph (X ⊕ Y)}
    (hpw : (Set.range (Sum.inr : Y → X ⊕ Y)).Pairwise G.AreTwins)
    {W : Set (X ⊕ Y)} (hW : G.IsDoublyResolvingSet W) :
    Fintype.card Y - 1 ≤ (W ∩ Set.range Sum.inr).ncard := by
  have h := ncard_sub_one_le_ncard_inter_of_pairwise_areTwins hpw hW
  rwa [ncard_range_inr_eq] at h

private lemma exists_ne_pair_of_three_le_card {Z : Type*} [Fintype Z] (hZ : 3 ≤ Fintype.card Z)
    (a b : Z) : ∃ z : Z, z ≠ b ∧ z ≠ a := by
  classical
  have hle : ({a, b} : Finset Z).card ≤ 2 := Finset.card_le_two
  have hpos : 0 < (({a, b} : Finset Z)ᶜ).card := by rw [Finset.card_compl]; omega
  obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos
  simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hz
  exact ⟨z, hz.2, hz.1⟩

private lemma exists_unique_left_and_missing_right [Fintype X] [Fintype Y]
    (hr1 : 1 ≤ Fintype.card X) (hr2 : Fintype.card X ≤ 2) (hs1 : 1 ≤ Fintype.card Y)
    {W : Set (X ⊕ Y)}
    (hWX : Fintype.card X - 1 ≤ (W ∩ Set.range Sum.inl).ncard)
    (hWY : Fintype.card Y - 1 ≤ (W ∩ Set.range Sum.inr).ncard)
    (hlt : ¬ Fintype.card X + Fintype.card Y - 1 ≤ W.ncard) :
    (∃ x₁ : X, ∀ x : X, (Sum.inl x : X ⊕ Y) ∈ W → x = x₁) ∧
      (∃ y₀ : Y, (Sum.inr y₀ : X ⊕ Y) ∉ W) := by
  classical
  have _ : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  have hSX_card : (Set.range (Sum.inl : X → X ⊕ Y)).ncard = Fintype.card X := ncard_range_inl_eq
  have hSY_card : (Set.range (Sum.inr : Y → X ⊕ Y)).ncard = Fintype.card Y := ncard_range_inr_eq
  have hW_split := ncard_eq_inter_range_inl_add_inr W
  have hWX_le : (W ∩ Set.range Sum.inl).ncard ≤ Fintype.card X := by
    rw [← hSX_card]; exact Set.ncard_le_ncard Set.inter_subset_right (Set.toFinite _)
  have hWY_le : (W ∩ Set.range Sum.inr).ncard ≤ Fintype.card Y := by
    rw [← hSY_card]; exact Set.ncard_le_ncard Set.inter_subset_right (Set.toFinite _)
  have hWX_eq : (W ∩ Set.range Sum.inl).ncard = Fintype.card X - 1 := by omega
  have hWY_eq : (W ∩ Set.range Sum.inr).ncard = Fintype.card Y - 1 := by omega
  refine ⟨?_, ?_⟩
  · rcases (by omega : Fintype.card X = 1 ∨ Fintype.card X = 2) with hx1 | hx2
    · obtain ⟨x₀⟩ := ‹Nonempty X›
      have hsubX : Subsingleton X := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      exact ⟨x₀, fun x _ ↦ @Subsingleton.elim X hsubX x x₀⟩
    · obtain ⟨z₁, hz₁⟩ := Set.ncard_eq_one.mp (by omega : (W ∩ Set.range Sum.inl).ncard = 1)
      obtain ⟨x₁, rfl⟩ := (hz₁ ▸ Set.mem_singleton z₁ : z₁ ∈ W ∩ Set.range Sum.inl).2
      refine ⟨x₁, fun x hx ↦ ?_⟩
      have hx_in : (Sum.inl x : X ⊕ Y) ∈ W ∩ Set.range Sum.inl := ⟨hx, ⟨x, rfl⟩⟩
      rw [hz₁, Set.mem_singleton_iff] at hx_in
      exact Sum.inl_injective hx_in
  · have hy_miss : (Set.range (Sum.inr : Y → X ⊕ Y) \ W).Nonempty := by
      by_contra hemp
      have hsub : Set.range (Sum.inr : Y → X ⊕ Y) ⊆ W := fun z hz ↦ by
        by_contra hzW; exact hemp ⟨z, hz, hzW⟩
      have h_eq : W ∩ Set.range Sum.inr = Set.range Sum.inr :=
        Set.inter_eq_self_of_subset_right hsub
      rw [h_eq, hSY_card] at hWY_eq; omega
    obtain ⟨_, ⟨y₀, rfl⟩, hy₀W⟩ := hy_miss
    exact ⟨y₀, hy₀W⟩

private lemma isDoublyResolvingSet_compl_pair_completeBipartite
    [Fintype X] [Fintype Y] (hr3 : 3 ≤ Fintype.card X) (hs3 : 3 ≤ Fintype.card Y)
    (x₀ : X) (y₀ : Y) :
    (completeBipartiteGraph X Y).IsDoublyResolvingSet
      (({Sum.inl x₀, Sum.inr y₀} : Set (X ⊕ Y))ᶜ) := by
  have _ : Nonempty X := ⟨x₀⟩
  have _ : Nonempty Y := ⟨y₀⟩
  have hconn : (completeBipartiteGraph X Y).Connected := connected_completeBipartiteGraph
  let Wf : Set (X ⊕ Y) := ({Sum.inl x₀, Sum.inr y₀} : Set (X ⊕ Y))ᶜ
  have hmem_inl : ∀ {x : X}, x ≠ x₀ → (Sum.inl x : X ⊕ Y) ∈ Wf := fun hx ↦ by simp [Wf, hx]
  have hmem_inr : ∀ {y : Y}, y ≠ y₀ → (Sum.inr y : X ⊕ Y) ∈ Wf := fun hy ↦ by simp [Wf, hy]
  have hcross : ∀ (a : X) (b : Y), ∃ w₁ ∈ Wf, ∃ w₂ ∈ Wf,
      (completeBipartiteGraph X Y).DoublyResolves w₁ w₂ (.inl a) (.inr b) := by
    intro a b
    obtain ⟨x', hx'a, hx'0⟩ := exists_ne_pair_of_three_le_card hr3 x₀ a
    obtain ⟨y', hy'b, hy'0⟩ := exists_ne_pair_of_three_le_card hs3 y₀ b
    refine ⟨.inl x', hmem_inl hx'0, .inr y', hmem_inr hy'0, ?_⟩
    rw [doublyResolves_iff_sub_ne_verts hconn, dist_completeBipartiteGraph_inr_inl,
      dist_completeBipartiteGraph_inl_inl_of_ne hx'a.symm,
      dist_completeBipartiteGraph_inr_inr_of_ne hy'b.symm, dist_completeBipartiteGraph_inl_inr]
    omega
  have hleft0 : ∀ {x : X}, x ≠ x₀ → ∃ w₁ ∈ Wf, ∃ w₂ ∈ Wf,
      (completeBipartiteGraph X Y).DoublyResolves w₁ w₂ (.inl x₀) (.inl x) := by
    intro x hx0
    obtain ⟨x', hx'x, hx'0⟩ := exists_ne_pair_of_three_le_card hr3 x₀ x
    refine ⟨.inl x, hmem_inl hx0, .inl x', hmem_inl hx'0, ?_⟩
    rw [doublyResolves_iff_sub_ne_verts hconn, SimpleGraph.dist_self,
      dist_completeBipartiteGraph_inl_inl_of_ne hx0.symm,
      dist_completeBipartiteGraph_inl_inl_of_ne hx'x.symm,
      dist_completeBipartiteGraph_inl_inl_of_ne hx'0.symm]
    omega
  have hright0 : ∀ {y : Y}, y ≠ y₀ → ∃ w₁ ∈ Wf, ∃ w₂ ∈ Wf,
      (completeBipartiteGraph X Y).DoublyResolves w₁ w₂ (.inr y₀) (.inr y) := by
    intro y hy0
    obtain ⟨y', hy'y, hy'0⟩ := exists_ne_pair_of_three_le_card hs3 y₀ y
    refine ⟨.inr y, hmem_inr hy0, .inr y', hmem_inr hy'0, ?_⟩
    rw [doublyResolves_iff_sub_ne_verts hconn, SimpleGraph.dist_self,
      dist_completeBipartiteGraph_inr_inr_of_ne hy0.symm,
      dist_completeBipartiteGraph_inr_inr_of_ne hy'y.symm,
      dist_completeBipartiteGraph_inr_inr_of_ne hy'0.symm]
    omega
  rw [isDoublyResolvingSet_iff_notMem]
  intro u v huv hnotMem
  rcases u with x₁ | y₁ <;> rcases v with x₂ | y₂
  · have hx12 : x₁ ≠ x₂ := fun h ↦ huv (congrArg Sum.inl h)
    by_cases hx₁0 : x₁ = x₀
    · subst hx₁0; exact hleft0 hx12.symm
    · have hx₂0 : x₂ = x₀ := by
        by_contra hne; rcases hnotMem with h1 | h2
        · exact h1 (hmem_inl hx₁0)
        · exact h2 (hmem_inl hne)
      subst hx₂0
      obtain ⟨w₁, hw₁, w₂, hw₂, hres⟩ := hleft0 hx12
      exact ⟨w₁, hw₁, w₂, hw₂,
        ((completeBipartiteGraph X Y).doublyResolves_comm_right _ _ _ _).mp hres⟩
  · exact hcross x₁ y₂
  · obtain ⟨w₁, hw₁, w₂, hw₂, hres⟩ := hcross x₂ y₁
    exact ⟨w₁, hw₁, w₂, hw₂,
      ((completeBipartiteGraph X Y).doublyResolves_comm_right _ _ _ _).mp hres⟩
  · have hy12 : y₁ ≠ y₂ := fun h ↦ huv (congrArg Sum.inr h)
    by_cases hy₁0 : y₁ = y₀
    · subst hy₁0; exact hright0 hy12.symm
    · have hy₂0 : y₂ = y₀ := by
        by_contra hne; rcases hnotMem with h1 | h2
        · exact h1 (hmem_inr hy₁0)
        · exact h2 (hmem_inr hne)
      subst hy₂0
      obtain ⟨w₁, hw₁, w₂, hw₂, hres⟩ := hright0 hy12
      exact ⟨w₁, hw₁, w₂, hw₂,
        ((completeBipartiteGraph X Y).doublyResolves_comm_right _ _ _ _).mp hres⟩

/-- Exact doubly resolving number of a complete bipartite graph `completeBipartiteGraph X Y` of
order `|X| + |Y| ≥ 3` with `1 ≤ |X| ≤ |Y|`: equal to `|X| + |Y| - 1` when `|X| ≤ 2`, and
`|X| + |Y| - 2` when `|X| ≥ 3`. -/
theorem doublyMetricDim_completeBipartiteGraph [Fintype X] [Fintype Y]
    (hr : 1 ≤ Fintype.card X) (hrs : Fintype.card X ≤ Fintype.card Y)
    (hn : 3 ≤ Fintype.card X + Fintype.card Y) :
    (completeBipartiteGraph X Y).doublyMetricDim =
      if Fintype.card X ≤ 2 then Fintype.card X + Fintype.card Y - 1
      else Fintype.card X + Fintype.card Y - 2 := by
  classical
  have _ : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  have _ : Nonempty Y := Fintype.card_pos_iff.mp (by omega)
  have hconn : (completeBipartiteGraph X Y).Connected := connected_completeBipartiteGraph
  have hcard_sum : Fintype.card (X ⊕ Y) = Fintype.card X + Fintype.card Y := Fintype.card_sum
  split_ifs with hr2
  · apply le_antisymm
    · simpa [hcard_sum] using doublyMetricDim_le_card_sub_one hconn (by omega)
    · rw [le_doublyMetricDim_iff]
      intro W hW
      by_contra hlt
      obtain ⟨⟨x₁, hx₁⟩, ⟨y₀, hy₀W⟩⟩ := exists_unique_left_and_missing_right hr hr2 (by omega)
        (card_sub_one_le_inter_inl pairwise_areTwins_completeBipartiteGraph_range_inl hW)
        (card_sub_one_le_inter_inr pairwise_areTwins_completeBipartiteGraph_range_inr hW) hlt
      refine not_isDoublyResolvingSet_of_forall_sub_eq hconn
        (u := .inl x₁) (v := .inr y₀) (c := 1) Sum.inl_ne_inr ?_ hW
      intro w hw
      rcases w with x | y
      · rw [hx₁ x hw]; simp
      · have hy_ne : y₀ ≠ y := fun h ↦ hy₀W (h ▸ hw)
        rw [dist_completeBipartiteGraph_inr_inr_of_ne hy_ne, dist_completeBipartiteGraph_inl_inr]
        omega
  · apply le_antisymm
    · obtain ⟨x₀⟩ := ‹Nonempty X›
      obtain ⟨y₀⟩ := ‹Nonempty Y›
      let Wf : Finset (X ⊕ Y) := ({Sum.inl x₀, Sum.inr y₀} : Finset (X ⊕ Y))ᶜ
      have hcardWf : Wf.card = Fintype.card X + Fintype.card Y - 2 := by
        rw [Finset.card_compl, Finset.card_pair Sum.inl_ne_inr, hcard_sum]
      have hWf_set : (Wf : Set (X ⊕ Y)) = ({Sum.inl x₀, Sum.inr y₀} : Set (X ⊕ Y))ᶜ := by
        ext z; simp [Wf, and_comm]
      exact (doublyMetricDim_le_of_isDoublyResolvingSet
        (hWf_set ▸ isDoublyResolvingSet_compl_pair_completeBipartite (by omega)
          (by omega) x₀ y₀)).trans_eq hcardWf
    · rw [le_doublyMetricDim_iff]
      intro W hW
      have hWX := card_sub_one_le_inter_inl pairwise_areTwins_completeBipartiteGraph_range_inl hW
      have hWY := card_sub_one_le_inter_inr pairwise_areTwins_completeBipartiteGraph_range_inr hW
      have hsplit := ncard_eq_inter_range_inl_add_inr W
      omega

/-- Exact doubly resolving number of `completeBipartiteGraph (Fin r) (Fin s)` for `1 ≤ r ≤ s` and
`3 ≤ r + s`. -/
theorem doublyMetricDim_completeBipartiteGraph_fin {r s : ℕ} (hr : 1 ≤ r) (hrs : r ≤ s)
    (hn : 3 ≤ r + s) :
    (completeBipartiteGraph (Fin r) (Fin s)).doublyMetricDim =
      if r ≤ 2 then r + s - 1 else r + s - 2 := by
  simpa using doublyMetricDim_completeBipartiteGraph
    (by simp [hr] : 1 ≤ Fintype.card (Fin r))
    (by simp [hrs] : Fintype.card (Fin r) ≤ Fintype.card (Fin s))
    (by simp [hn] : 3 ≤ Fintype.card (Fin r) + Fintype.card (Fin s))

/-- For every `n ≥ 3`, the star graph `completeBipartiteGraph (Fin 1) (Fin (n - 1))` has doubly
resolving number `n - 1`. -/
theorem doublyMetricDim_completeBipartiteGraph_one_fin {n : ℕ} (hn : 3 ≤ n) :
    (completeBipartiteGraph (Fin 1) (Fin (n - 1))).doublyMetricDim = n - 1 := by
  rw [doublyMetricDim_completeBipartiteGraph_fin (le_refl 1) (by omega) (by omega)]; simp

/-- For every `n ≥ 3`, the complete bipartite graph `completeBipartiteGraph (Fin 2) (Fin (n - 2))`
has doubly resolving number `n - 1`. -/
theorem doublyMetricDim_completeBipartiteGraph_two_fin {n : ℕ} (hn : 3 ≤ n) :
    (completeBipartiteGraph (Fin 2) (Fin (n - 2))).doublyMetricDim = n - 1 := by
  rcases eq_or_lt_of_le hn with rfl | hn4
  · rw [(completeBipartiteGraphComm (Fin 2) (Fin 1)).doublyMetricDim_eq]
    exact doublyMetricDim_completeBipartiteGraph_one_fin (by omega)
  · rw [doublyMetricDim_completeBipartiteGraph_fin (by omega) (by omega) (by omega)]
    simp; omega

end CompleteBipartiteGraphs

/-! ### 3. Split Join $K_2 \vee \overline{K_n}$ -/

section JoinCompleteGraphCompl

variable {X Y : Type*}

/-- Whenever `X` is nonempty, `(completeGraph X).join (completeGraph Y)ᶜ` is connected. -/
theorem connected_join_completeGraph_compl [Nonempty X] :
    ((completeGraph X).join (completeGraph Y)ᶜ).Connected := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  refine ((completeGraph X).join (completeGraph Y)ᶜ).connected_iff_exists_forall_reachable.mpr
    ⟨.inl x₀, fun v ↦ ?_⟩
  rcases v with x | y
  · by_cases hx : x = x₀
    · subst hx; exact Reachable.refl _
    · exact (by simp [Ne.symm hx] :
        ((completeGraph X).join (completeGraph Y)ᶜ).Adj (.inl x₀) (.inl x)).reachable
  · exact (join_adj_inl_inr x₀ y).reachable

/-- Cross-part distance `1` from `Sum.inl x` to `Sum.inr y` in
`(completeGraph X).join (completeGraph Y)ᶜ`. -/
theorem dist_join_completeGraph_compl_inl_inr (x : X) (y : Y) :
    ((completeGraph X).join (completeGraph Y)ᶜ).dist (.inl x) (.inr y) = 1 :=
  dist_eq_one_iff_adj.mpr (join_adj_inl_inr x y)

/-- Cross-part distance `1` from `Sum.inr y` to `Sum.inl x` in
`(completeGraph X).join (completeGraph Y)ᶜ`. -/
theorem dist_join_completeGraph_compl_inr_inl (y : Y) (x : X) :
    ((completeGraph X).join (completeGraph Y)ᶜ).dist (.inr y) (.inl x) = 1 :=
  dist_eq_one_iff_adj.mpr (join_adj_inr_inl y x)

/-- Distance `1` between distinct clique vertices in `(completeGraph X).join (completeGraph Y)ᶜ`. -/
theorem dist_join_completeGraph_compl_inl_inl_of_ne {x₁ x₂ : X} (h : x₁ ≠ x₂) :
    ((completeGraph X).join (completeGraph Y)ᶜ).dist (.inl x₁) (.inl x₂) = 1 :=
  dist_eq_one_iff_adj.mpr (by simp [h])

/-- Distance `2` between distinct independent-set vertices in
`(completeGraph X).join (completeGraph Y)ᶜ` when `Nonempty X`. -/
theorem dist_join_completeGraph_compl_inr_inr_of_ne [Nonempty X] {y₁ y₂ : Y} (h : y₁ ≠ y₂) :
    ((completeGraph X).join (completeGraph Y)ᶜ).dist (.inr y₁) (.inr y₂) = 2 := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  apply le_antisymm
  · exact ((completeGraph X).join (completeGraph Y)ᶜ).dist_le
      (Walk.cons (join_adj_inr_inl y₁ x₀) (Walk.cons (join_adj_inl_inr x₀ y₂) .nil))
  · have hpos :=
      (connected_join_completeGraph_compl (X := X) (Y := Y)).pos_dist_of_ne (Sum.inr_injective.ne h)
    have hne1 : ((completeGraph X).join (completeGraph Y)ᶜ).dist (.inr y₁) (.inr y₂) ≠ 1 := by
      rw [ne_eq, dist_eq_one_iff_adj]; simp
    omega

/-- Exact distance between two clique vertices in `(completeGraph X).join (completeGraph Y)ᶜ`:
`0` if equal, `1` if distinct. -/
theorem dist_join_completeGraph_compl_inl_inl [DecidableEq X] (x₁ x₂ : X) :
    ((completeGraph X).join (completeGraph Y)ᶜ).dist (.inl x₁) (.inl x₂) =
      if x₁ = x₂ then 0 else 1 := by
  split_ifs with h
  · subst h; simp
  · exact dist_join_completeGraph_compl_inl_inl_of_ne h

/-- Exact distance between two independent-set vertices in
`(completeGraph X).join (completeGraph Y)ᶜ` when `Nonempty X`: `0` if equal, `2` if distinct. -/
theorem dist_join_completeGraph_compl_inr_inr [DecidableEq Y] [Nonempty X] (y₁ y₂ : Y) :
    ((completeGraph X).join (completeGraph Y)ᶜ).dist (.inr y₁) (.inr y₂) =
      if y₁ = y₂ then 0 else 2 := by
  split_ifs with h
  · subst h; simp
  · exact dist_join_completeGraph_compl_inr_inr_of_ne h

/-- Every two distinct vertices in `Set.range Sum.inl` are true twins in
`(completeGraph X).join (completeGraph Y)ᶜ`. -/
theorem pairwise_isTrueTwin_join_completeGraph_compl_range_inl :
    (Set.range (Sum.inl : X → X ⊕ Y)).Pairwise
      ((completeGraph X).join (completeGraph Y)ᶜ).IsTrueTwin := by
  rintro _ ⟨x₁, rfl⟩ _ ⟨x₂, rfl⟩ hne
  have hx12 : x₁ ≠ x₂ := fun h ↦ hne (congrArg Sum.inl h)
  refine ⟨by simp [hx12], fun w hwu hwv ↦ ?_⟩
  rcases w with x | y
  · simp [Ne.symm (fun h ↦ hwu (congrArg Sum.inl h)),
      Ne.symm (fun h ↦ hwv (congrArg Sum.inl h))]
  · simp

/-- Every two distinct vertices in `Set.range Sum.inr` are false twins in
`(completeGraph X).join (completeGraph Y)ᶜ`. -/
theorem pairwise_isFalseTwin_join_completeGraph_compl_range_inr :
    (Set.range (Sum.inr : Y → X ⊕ Y)).Pairwise
      ((completeGraph X).join (completeGraph Y)ᶜ).IsFalseTwin := by
  rintro _ ⟨y₁, rfl⟩ _ ⟨y₂, rfl⟩ hne
  exact ⟨hne, by simp, fun w _ _ ↦ by rcases w with x | y <;> simp⟩

/-- Every two distinct vertices in `Set.range Sum.inl` are twins in
`(completeGraph X).join (completeGraph Y)ᶜ`. -/
theorem pairwise_areTwins_join_completeGraph_compl_range_inl :
    (Set.range (Sum.inl : X → X ⊕ Y)).Pairwise
      ((completeGraph X).join (completeGraph Y)ᶜ).AreTwins :=
  fun _ hu _ hv hne ↦ (pairwise_isTrueTwin_join_completeGraph_compl_range_inl hu hv hne).areTwins

/-- Every two distinct vertices in `Set.range Sum.inr` are twins in
`(completeGraph X).join (completeGraph Y)ᶜ`. -/
theorem pairwise_areTwins_join_completeGraph_compl_range_inr :
    (Set.range (Sum.inr : Y → X ⊕ Y)).Pairwise
      ((completeGraph X).join (completeGraph Y)ᶜ).AreTwins :=
  fun _ hu _ hv hne ↦ (pairwise_isFalseTwin_join_completeGraph_compl_range_inr hu hv hne).areTwins

/-- For finite vertex types `X` and `Y` with `|X| = 2` and `1 ≤ |Y|`, the join
`(completeGraph X).join (completeGraph Y)ᶜ` ($K_2 \vee \overline{K_n}$) has doubly resolving number
`|Y| + 1`. -/
theorem doublyMetricDim_join_completeGraph_two_compl [Fintype X] [Fintype Y]
    (hX : Fintype.card X = 2) (hY : 1 ≤ Fintype.card Y) :
    ((completeGraph X).join (completeGraph Y)ᶜ).doublyMetricDim = Fintype.card Y + 1 := by
  have _ : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  have _ : Nonempty Y := Fintype.card_pos_iff.mp hY
  have hconn : ((completeGraph X).join (completeGraph Y)ᶜ).Connected :=
    connected_join_completeGraph_compl
  have hcard : Fintype.card (X ⊕ Y) = Fintype.card Y + 2 := by rw [Fintype.card_sum, hX]; omega
  apply le_antisymm
  · have hle := doublyMetricDim_le_card_sub_one hconn (by omega : 3 ≤ Fintype.card (X ⊕ Y))
    omega
  · rw [le_doublyMetricDim_iff]
    intro W hW
    by_contra hlt
    obtain ⟨⟨x₁, hx₁⟩, ⟨y₀, hy₀W⟩⟩ := exists_unique_left_and_missing_right (by omega) (by omega) hY
      (card_sub_one_le_inter_inl pairwise_areTwins_join_completeGraph_compl_range_inl hW)
      (card_sub_one_le_inter_inr pairwise_areTwins_join_completeGraph_compl_range_inr hW)
      (by omega)
    refine not_isDoublyResolvingSet_of_forall_sub_eq hconn
      (u := .inl x₁) (v := .inr y₀) (c := 1) Sum.inl_ne_inr ?_ hW
    intro w hw
    rcases w with x | y
    · obtain rfl := hx₁ x hw
      rw [dist_join_completeGraph_compl_inr_inl, SimpleGraph.dist_self]; omega
    · have hy_ne : y₀ ≠ y := fun h ↦ hy₀W (h ▸ hw)
      rw [dist_join_completeGraph_compl_inr_inr_of_ne hy_ne,
        dist_join_completeGraph_compl_inl_inr]
      omega

/-- For every `n ≥ 1`, the split join `(completeGraph (Fin 2)).join (completeGraph (Fin n))ᶜ`
($K_2 \vee \overline{K_n}$) has doubly resolving number `n + 1`. -/
theorem doublyMetricDim_join_completeGraph_two_compl_fin {n : ℕ} (hn : 1 ≤ n) :
    ((completeGraph (Fin 2)).join (completeGraph (Fin n))ᶜ).doublyMetricDim = n + 1 := by
  simpa using doublyMetricDim_join_completeGraph_two_compl
    (Fintype.card_fin 2) (by simpa using hn : 1 ≤ Fintype.card (Fin n))

end JoinCompleteGraphCompl

end Papers.arxiv_2106_03080
