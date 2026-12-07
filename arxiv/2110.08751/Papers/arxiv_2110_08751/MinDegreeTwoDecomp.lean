module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jürgen Jost, Raffaella Mulas, Dong Zhang,
   "Petals and Books: The largest Laplacian spectral gap from 1", arXiv:2110.08751,
   https://arxiv.org/abs/2110.08751, DOI: https://doi.org/10.1002/jgt.22999. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jürgen Jost, Raffaella Mulas, and Dong Zhang,
"Petals and books: The largest Laplacian spectral gap from 1", arXiv:2110.08751 (v5),
https://arxiv.org/abs/2110.08751 (Journal of Graph Theory, https://doi.org/10.1002/jgt.22999).
Original paper copyright (c) 2023 Jürgen Jost, Raffaella Mulas, and Dong Zhang, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
or copyright holders is implied. See README.md.
-/

public import Papers.arxiv_2110_08751.PetalBookGraphs
public import Papers.arxiv_2110_08751.SpectralGap

import Papers.arxiv_2110_08751.MinDegreeThree
import Papers.arxiv_2110_08751.MinDegreeTwoPrelims
import Papers.arxiv_2110_08751.UpperBound

/-!
# Minimum-Degree `d = 2` Pivot Decomposition and Variational Parameter Collapse (`Section 3.2.2`)

This module formalizes the first half of the proof of Theorem 22 (``, lines
773–968) in Jürgen Jost, Raffaella Mulas, and Dong Zhang, *Petals and books: The largest Laplacian
spectral gap from 1* (`arXiv:2110.08751v5`):

1. **High-degree pivot existence**: if a connected finite simple graph `G` on `|V| ≥ 3` vertices
   with `G.minDegree = 2` and `G.normLapGapFromOne = 1 / 2` is neither a petal graph nor a
   bipartite book graph, then `G` has no vertex of degree `3`, contains no `3`-vertex path of
   degree-`2` vertices, and possesses a vertex `u` with `4 ≤ G.degree u` having at least one
   degree-`2` neighbor.
2. **Local neighborhood decomposition around `u`**: partitioning `N_2(u) = A ⊔ B` into `k`
   open-blade vertices `A` (whose degree-`2` partners `W` are non-adjacent to `u` and lead to
   hubs `X' = X'_1 ⊔ X'_2` of degree `≥ 4`) and `2 * l` closed-petal vertices `B` (paired by a
   fixed-point-free involution), and partitioning `N_{≥ 4}(u) = X'_2 ⊔ Y` into `q` hubs in `X'`
   and `r` remaining vertices `Y` (with pairwise distinct degree-`2` neighbors `Y'`).
3. **Variational parameter collapse (`MinDegreeTwoPivot`)**: testing the explicit local vector `f`
   (`2` at `u`, `-1` on `B ∪ W ∪ Y'`, `+1` / alternating `±1` on `A`, `0` elsewhere) in the
   extremal inequality `\eqref{eq:important-equa}` forces `q = 0`, `r = 0`, and either `k = 0`
   (pure petal configuration) or `l = 0` with `G.degree x' = #{v ∈ A | x v = x'}` for every
   `x' ∈ X'` (pure book-bundle configuration).

## Main declarations

- `Papers.arxiv_2110_08751.MinDegreeTwoPivot`: bundled local neighborhood decomposition around a
  high-degree pivot `u` after variational parameter collapse (`q = 0`, `r = 0`, `k = 0 ∨ l = 0`).
- `Papers.arxiv_2110_08751.nonempty_minDegreeTwoPivot_friendshipGraph`: explicit
  `MinDegreeTwoPivot` witness on `SimpleGraph.friendshipGraph m` for `2 ≤ m`.
- `Papers.arxiv_2110_08751.exists_minDegreeTwoPivot`: existence of `MinDegreeTwoPivot` for any
  connected counterexample candidate with `3 ≤ Fintype.card V`, `G.minDegree = 2`,
  `normLapGapFromOne G = 1 / 2`, `¬ IsPetalGraph G`, and `¬ IsBipartiteBookGraph G`.

## Source correspondence

Corresponds to `arXiv:2110.08751v5` (`Gap1.tex`), Section 3.2.2
(``, proof of Theorem 22 ``, lines 773–968):
`MinDegreeTwoPivot`, `exists_minDegreeTwoPivot`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2110_08751

open Finset SimpleGraph
open scoped symmDiff

/-! ### 1. Bundled Collapsed Pivot Configuration around `u` -/

/-- Collapsed local decomposition around a high-degree vertex `u` (`4 ≤ G.degree u`) in a
connected graph `G` with `G.minDegree = 2` and `normLapGapFromOne G = 1 / 2` that is neither a
petal graph nor a bipartite book graph (after variational elimination of `q` and `r`). -/
structure MinDegreeTwoPivot {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] where
  /-- High-degree pivot vertex. -/
  u : V
  /-- Pivot degree is at least `4`. -/
  four_le_degree_u : 4 ≤ G.degree u
  /-- Open-blade neighbors `A ⊆ N_2(u)` (count `k`). -/
  A : Finset V
  /-- Closed-petal neighbors `B ⊆ N_2(u)` (count `2 * l`). -/
  B : Finset V
  /-- `A` and `B` are disjoint. -/
  disjoint_AB : Disjoint A B
  /-- Every neighbor of `u` lies in `A ∪ B`. -/
  neighborFinset_u_eq : G.neighborFinset u = A ∪ B
  /-- Every vertex in `A` has degree `2`. -/
  degree_A_eq_two : ∀ v ∈ A, G.degree v = 2
  /-- Every vertex in `B` has degree `2`. -/
  degree_B_eq_two : ∀ v ∈ B, G.degree v = 2
  /-- Fixed-point-free involution pairing `B` into triangles with `u`. -/
  invB : V → V
  /-- `invB` maps `B` into `B`. -/
  invB_mem : ∀ v ∈ B, invB v ∈ B
  /-- `invB` is an involution on `B`. -/
  invB_invol : ∀ v ∈ B, invB (invB v) = v
  /-- `invB` has no fixed points on `B`. -/
  invB_ne : ∀ v ∈ B, invB v ≠ v
  /-- Every `v ∈ B` is adjacent to `invB v`. -/
  adj_invB : ∀ v ∈ B, G.Adj v (invB v)
  /-- Degree-`2` partner `w(v)` of `v ∈ A` (`N(v) = {u, w v}`). -/
  w : V → V
  /-- `w` is injective on `A`. -/
  injOn_w : Set.InjOn w A
  /-- `w(A)` is disjoint from `{u} ∪ A ∪ B`. -/
  disjoint_W : Disjoint (A.image w) (insert u (A ∪ B))
  /-- Every `v ∈ A` is adjacent to `w v`. -/
  adj_w : ∀ v ∈ A, G.Adj v (w v)
  /-- Every `w v` (`v ∈ A`) has degree `2`. -/
  degree_w_eq_two : ∀ v ∈ A, G.degree (w v) = 2
  /-- Opposite hub `x(v)` of `w(v)` for `v ∈ A` (`N(w v) = {v, x v}`). -/
  x : V → V
  /-- `x(A)` is disjoint from `{u} ∪ A ∪ B ∪ w(A)`. -/
  disjoint_X : Disjoint (A.image x) (insert u (A ∪ B ∪ A.image w))
  /-- Every `v ∈ A` has `w v` adjacent to `x v`. -/
  adj_x : ∀ v ∈ A, G.Adj (w v) (x v)
  /-- Every hub `x' ∈ x(A)` has degree at least `4`. -/
  four_le_degree_x : ∀ x' ∈ A.image x, 4 ≤ G.degree x'
  /-- Variational collapse: either `A = ∅` (`k = 0`) or `B = ∅` (`l = 0`). -/
  A_eq_empty_or_B_eq_empty : A = ∅ ∨ B = ∅
  /-- When `B = ∅`, every hub `x' ∈ x(A)` has degree equal to its fiber size
  `#{v ∈ A | x v = x'}`. -/
  degree_x_eq_fiber_card : B = ∅ → ∀ x' ∈ A.image x,
    G.degree x' = #(A.filter fun v ↦ x v = x')

/-- Explicit pure-petal `MinDegreeTwoPivot` instance on `SimpleGraph.friendshipGraph m` (`2 ≤ m`),
centered at the hub `.inl 0` with `A = ∅` and blade-swapping involution on `B`. -/
theorem nonempty_minDegreeTwoPivot_friendshipGraph {m : ℕ} (hm : 2 ≤ m) :
    Nonempty (MinDegreeTwoPivot (friendshipGraph m)) :=
  ⟨{ u := .inl 0
     four_le_degree_u := by rw [degree_friendshipGraph_inl]; omega
     A := ∅
     B := (friendshipGraph m).neighborFinset (.inl 0)
     disjoint_AB := Finset.disjoint_empty_left _
     neighborFinset_u_eq := (Finset.empty_union _).symm
     degree_A_eq_two := by simp
     degree_B_eq_two := by
       rintro (b | p) hv
       · exact (friendshipGraph_adj_inl.mp ((mem_neighborFinset _ _ _).mp hv)).elim
       · exact degree_friendshipGraph_inr m p
     invB := fun | .inl b => .inl b | .inr ⟨i, b⟩ => .inr ⟨i, 1 - b⟩
     invB_mem := by
       rintro (b | ⟨i, b⟩) hv
       · exact (friendshipGraph_adj_inl.mp ((mem_neighborFinset _ _ _).mp hv)).elim
       · exact (mem_neighborFinset _ _ _).mpr (friendshipGraph_adj_inl_inr 0 ⟨i, 1 - b⟩)
     invB_invol := by
       rintro (b | ⟨i, b⟩) _
       · rfl
       · simp only [Sum.inr.injEq, Sigma.mk.injEq, heq_eq_eq, true_and]; fin_cases b <;> rfl
     invB_ne := by
       rintro (b | ⟨i, b⟩) hv
       · exact (friendshipGraph_adj_inl.mp ((mem_neighborFinset _ _ _).mp hv)).elim
       · simp only [ne_eq, Sum.inr.injEq, Sigma.mk.injEq, heq_eq_eq, true_and]
         fin_cases b <;> decide
     adj_invB := by
       rintro (b | ⟨i, b⟩) hv
       · exact (friendshipGraph_adj_inl.mp ((mem_neighborFinset _ _ _).mp hv)).elim
       · exact friendshipGraph_adj_inr.mpr
           ⟨by simp only [ne_eq, Sigma.mk.injEq, heq_eq_eq, true_and]; fin_cases b <;> decide, rfl⟩
     w := id, injOn_w := by simp, disjoint_W := by simp, adj_w := by simp
     degree_w_eq_two := by simp, x := id, disjoint_X := by simp, adj_x := by simp
     four_le_degree_x := by simp, A_eq_empty_or_B_eq_empty := Or.inl rfl
     degree_x_eq_fiber_card := by simp }⟩

/-! ### 2. Local Neighborhood Helpers -/

section Helpers

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
private lemma no_deg_three {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (hN : 3 ≤ Fintype.card V) (hd : G.minDegree = 2)
    (hε : normLapGapFromOne G = 1 / 2)
    (hnb : ¬ IsBipartiteBookGraph G) (z : V) : G.degree z ≠ 3 :=
  Connected.degree_ne_three_of_not_isBipartiteBookGraph hG hN hd hε hnb z

omit [DecidableEq V] in
private lemma no_path_deg_two {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (hN : 3 ≤ Fintype.card V) (hd : G.minDegree = 2)
    (hε : normLapGapFromOne G = 1 / 2) (hnp : ¬ IsPetalGraph G)
    (hnb : ¬ IsBipartiteBookGraph G) {a b c : V} (hac : a ≠ c)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hda : G.degree a = 2)
    (hdb : G.degree b = 2) (hdc : G.degree c = 2) : False := by
  rcases Connected.isPetalGraph_or_isBipartiteBookGraph_of_path_deg_two hG hN hd hε
    ⟨a, b, c, hac, hab, hbc, hda, hdb, hdc⟩ with hp | hb
  · exact hnp hp
  · exact hnb hb

omit [DecidableEq V] in
private lemma exists_high_deg_with_deg_two_nbr {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (hN : 3 ≤ Fintype.card V) (hd : G.minDegree = 2)
    (hε : normLapGapFromOne G = 1 / 2) (hnp : ¬ IsPetalGraph G)
    (hnb : ¬ IsBipartiteBookGraph G) :
    ∃ u : V, 4 ≤ G.degree u ∧ (neighborFinsetDegTwo G u).Nonempty := by
  have hdeg_cases : ∀ z : V, G.degree z = 2 ∨ 4 ≤ G.degree z := fun z ↦ by
    have hmin := hd ▸ G.minDegree_le_degree z
    have hne3 := no_deg_three hG hN hd hε hnb z
    omega
  have hex4 : ∃ u₀ : V, 4 ≤ G.degree u₀ := by
    by_contra! hall
    have hall2 : ∀ z : V, G.degree z = 2 := fun z ↦
      (hdeg_cases z).resolve_right fun h4 ↦ by have := hall z; omega
    obtain ⟨v⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    classical
    obtain ⟨a, b, hab, hNv⟩ := Finset.card_eq_two.mp
      (by rw [G.card_neighborFinset_eq_degree, hall2 v])
    have hva : G.Adj v a := (G.mem_neighborFinset v a).mp (hNv ▸ Finset.mem_insert_self a {b})
    have hvb : G.Adj v b :=
      (G.mem_neighborFinset v b).mp (hNv ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
    exact no_path_deg_two hG hN hd hε hnp hnb hab hva.symm hvb (hall2 a) (hall2 v) (hall2 b)
  obtain ⟨u₀, hu₀⟩ := hex4
  by_contra! hno
  have hne : Nonempty V := ⟨u₀⟩
  obtain ⟨v₀, hv₀⟩ := G.exists_minimal_degree_vertex
  have hdv₀ : G.degree v₀ = 2 := by omega
  obtain ⟨p⟩ := hG.preconnected u₀ v₀
  suffices hwalk : ∀ {a b : V}, G.Walk a b → 4 ≤ G.degree a → 4 ≤ G.degree b by
    have := hwalk p hu₀; omega
  intro a b q
  induction q with
  | nil => exact id
  | @cons x y z hxy _ ih =>
    refine fun hx4 ↦ ih ((hdeg_cases y).resolve_left fun hy2 ↦ ?_)
    exact Finset.eq_empty_iff_forall_notMem.mp (hno x hx4) y
      (mem_neighborFinsetDegTwo.mpr ⟨hxy, hy2⟩)

private lemma exists_other_neighbor_deg_two {G : SimpleGraph V} [DecidableRel G.Adj]
    {a b : V} (ha : G.degree a = 2) (hab : G.Adj a b) :
    ∃ c : V, c ≠ b ∧ G.Adj a c ∧ G.neighborFinset a = {b, c} := by
  obtain ⟨x, y, hxy, hNa⟩ := Finset.card_eq_two.mp (by rw [G.card_neighborFinset_eq_degree, ha])
  have hb_mem : b ∈ ({x, y} : Finset V) := hNa ▸ (G.mem_neighborFinset a b).mpr hab
  rcases Finset.mem_insert.mp hb_mem with rfl | hby
  · refine ⟨y, hxy.symm, ?_, hNa⟩
    exact (G.mem_neighborFinset a y).mp
      (hNa ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
  · rcases Finset.mem_singleton.mp hby with rfl
    rw [Finset.pair_comm] at hNa
    refine ⟨x, hxy, ?_, hNa⟩
    exact (G.mem_neighborFinset a x).mp
      (hNa ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self x))

private noncomputable def otherNbr {G : SimpleGraph V} [DecidableRel G.Adj]
    {a b : V} (ha : G.degree a = 2) (hab : G.Adj a b) : V :=
  Classical.choose (exists_other_neighbor_deg_two ha hab)

private lemma otherNbr_spec {G : SimpleGraph V} [DecidableRel G.Adj]
    {a b : V} (ha : G.degree a = 2) (hab : G.Adj a b) :
    otherNbr ha hab ≠ b ∧ G.Adj a (otherNbr ha hab) ∧
      G.neighborFinset a = {b, otherNbr ha hab} :=
  Classical.choose_spec (exists_other_neighbor_deg_two ha hab)

private lemma otherNbr_eq_of_adj {G : SimpleGraph V} [DecidableRel G.Adj]
    {a b c : V} (ha : G.degree a = 2) (hab : G.Adj a b) (hac : G.Adj a c) (hcb : c ≠ b) :
    otherNbr ha hab = c := by
  obtain ⟨_, _, hNa⟩ := otherNbr_spec ha hab
  have hc_mem : c ∈ ({b, otherNbr ha hab} : Finset V) := hNa ▸ (G.mem_neighborFinset a c).mpr hac
  rcases Finset.mem_insert.mp hc_mem with rfl | hc2
  · exact (hcb rfl).elim
  · exact (Finset.mem_singleton.mp hc2).symm

private lemma cParam_bound {k l q r : ℕ} (hdeg : 4 ≤ k + 2 * l + q + r)
    (hineq : (2 : ℝ) * l + q + (3 / 4 : ℝ) * r ≤
      (if k ≤ 2 * l then ((2 * (l : ℝ) - k) ^ 2) else if Odd k then 1 else 0) /
        ((k + 2 * l + q + r : ℕ) : ℝ)) :
    q = 0 ∧ r = 0 ∧ (k = 0 ∨ l = 0) := by
  have hden_pos : (0 : ℝ) < (k + 2 * l + q + r : ℕ) := Nat.cast_pos.mpr (by omega)
  by_cases hkl : k ≤ 2 * l
  · simp only [hkl, ↓reduceIte] at hineq
    have hk_le : (k : ℝ) ≤ 2 * (l : ℝ) := by exact_mod_cast hkl
    have hcast : ((k + 2 * l + q + r : ℕ) : ℝ) = (k : ℝ) + 2 * (l : ℝ) + (q : ℝ) + (r : ℝ) := by
      push_cast; ring
    have hdiv_le : (2 * (l : ℝ) - k) ^ 2 / ((k + 2 * l + q + r : ℕ) : ℝ) ≤ 2 * (l : ℝ) := by
      rw [div_le_iff₀ hden_pos, hcast]; nlinarith
    have hqr_zero : q = 0 ∧ r = 0 :=
      ⟨Nat.cast_eq_zero.mp (by nlinarith : (q : ℝ) = 0),
        Nat.cast_eq_zero.mp (by nlinarith : (r : ℝ) = 0)⟩
    rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk_pos
    · exact ⟨hqr_zero.1, hqr_zero.2, Or.inl rfl⟩
    · exfalso
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk_pos
      have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast (show 1 ≤ l by omega)
      have hdiv_lt : (2 * (l : ℝ) - k) ^ 2 / ((k + 2 * l + q + r : ℕ) : ℝ) < 2 * (l : ℝ) := by
        rw [div_lt_iff₀ hden_pos, hcast]; nlinarith
      nlinarith
  · simp only [hkl, ↓reduceIte] at hineq
    have hnum_le1 : (if Odd k then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
    have hden_ge4 : (4 : ℝ) ≤ ((k + 2 * l + q + r : ℕ) : ℝ) := by exact_mod_cast hdeg
    have hdiv_le : (if Odd k then (1 : ℝ) else 0) / ((k + 2 * l + q + r : ℕ) : ℝ) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ hden_pos (by norm_num)]; linarith
    have hsum_le : (2 : ℝ) * l + q + (3 / 4 : ℝ) * r ≤ 1 / 4 := le_trans hineq hdiv_le
    have hl_nn : (0 : ℝ) ≤ l := Nat.cast_nonneg l
    have hq_nn : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    have hr_nn : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    have hl0 : l = 0 := by
      by_contra h; have : (1 : ℝ) ≤ l := by exact_mod_cast Nat.pos_of_ne_zero h
      linarith
    have hq0 : q = 0 := by
      by_contra h; have : (1 : ℝ) ≤ q := by exact_mod_cast Nat.pos_of_ne_zero h
      linarith
    have hr0 : r = 0 := by
      by_contra h; have : (1 : ℝ) ≤ r := by exact_mod_cast Nat.pos_of_ne_zero h
      linarith
    exact ⟨hq0, hr0, Or.inr hl0⟩

private lemma signA_add_B_sq (k l : ℕ) :
    ((∑ i : Fin k, (if i.1 < 2 * l then (1 : ℝ)
      else if Odd (i.1 - 2 * l + 1) then -1 else 1)) + -(2 * (l : ℝ))) ^ 2 =
    if k ≤ 2 * l then ((2 * (l : ℝ) - k) ^ 2) else if Odd k then 1 else 0 := by
  by_cases hkl : k ≤ 2 * l
  · simp only [hkl, ↓reduceIte]
    have h1 : ∀ i ∈ (Finset.univ : Finset (Fin k)),
        (if i.1 < 2 * l then (1 : ℝ) else if Odd (i.1 - 2 * l + 1) then -1 else 1) = 1 :=
      fun i _ ↦ by simp [lt_of_lt_of_le i.2 hkl]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  · simp only [hkl, ↓reduceIte]
    have hk_gt : 2 * l < k := by omega
    have hsplit : ∑ i : Fin k, (if i.1 < 2 * l then (1 : ℝ)
        else if Odd (i.1 - 2 * l + 1) then -1 else 1) =
        ∑ m ∈ Finset.range k, (if m < 2 * l then (1 : ℝ)
          else if Odd (m - 2 * l + 1) then -1 else 1) := by
      rw [← Fin.sum_univ_eq_sum_range]
    rw [hsplit, ← Finset.sum_range_add_sum_Ico _ (le_of_lt hk_gt)]
    have hleft : ∑ m ∈ Finset.range (2 * l), (if m < 2 * l then (1 : ℝ)
        else if Odd (m - 2 * l + 1) then -1 else 1) = 2 * (l : ℝ) := by
      have h1 : ∀ m ∈ Finset.range (2 * l), (if m < 2 * l then (1 : ℝ)
          else if Odd (m - 2 * l + 1) then -1 else 1) = 1 :=
        fun m hm ↦ by simp [Finset.mem_range.mp hm]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast; ring
    have hright : ∑ m ∈ Finset.Ico (2 * l) k, (if m < 2 * l then (1 : ℝ)
        else if Odd (m - 2 * l + 1) then -1 else 1) =
        ∑ t ∈ Finset.range (k - 2 * l), (if Odd (t + 1) then (-1 : ℝ) else 1) := by
      rw [Finset.sum_Ico_eq_sum_range]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      have hge : ¬ (2 * l + t < 2 * l) := by omega
      simp only [hge, ↓reduceIte]; congr 2; omega
    have halt : ∀ n : ℕ, ∑ t ∈ Finset.range n, (if Odd (t + 1) then (-1 : ℝ) else 1) =
        if Odd n then (-1 : ℝ) else 0 := by
      intro n; induction n with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        by_cases hm : Odd m
        · have hnot : ¬ Odd (m + 1) := by
            obtain ⟨a, rfl⟩ := hm; rintro ⟨b, hb⟩; omega
          simp only [hm, hnot, ↓reduceIte]; norm_num
        · have hodd : Odd (m + 1) := by
            rcases Nat.even_or_odd m with ⟨a, rfl⟩ | h'
            · exact ⟨a, by omega⟩
            · exact (hm h').elim
          simp only [hm, hodd, ↓reduceIte]; norm_num
    rw [hleft, hright, halt]
    have hodd_iff : Odd (k - 2 * l) ↔ Odd k := by
      constructor
      · rintro ⟨a, ha⟩; exact ⟨a + l, by omega⟩
      · rintro ⟨a, ha⟩; exact ⟨a - l, by omega⟩
    by_cases hok : Odd k
    · simp only [hodd_iff.mpr hok, hok, ↓reduceIte]; norm_num
    · simp only [show ¬ Odd (k - 2 * l) from fun h ↦ hok (hodd_iff.mp h), hok, ↓reduceIte]
      norm_num

/-! ### 3. Uncollapsed Pivot Decomposition and Variational Collapse -/

private structure RawDegTwoDecomp (G : SimpleGraph V) [DecidableRel G.Adj] where
  u : V
  four_le_degree_u : 4 ≤ G.degree u
  A : Finset V
  B : Finset V
  Bpos : Finset V
  X'₁ : Finset V
  X'₂ : Finset V
  Y : Finset V
  disjoint_AB : Disjoint A B
  disjoint_X' : Disjoint X'₁ X'₂
  disjoint_X'₂_Y : Disjoint X'₂ Y
  neighborFinset_u_eq : G.neighborFinset u = A ∪ B ∪ (X'₂ ∪ Y)
  disjoint_AB_ge4 : Disjoint (A ∪ B) (X'₂ ∪ Y)
  card_B_eq : #B = 2 * #Bpos
  degree_A_eq_two : ∀ v ∈ A, G.degree v = 2
  degree_B_eq_two : ∀ v ∈ B, G.degree v = 2
  four_le_degree_Y : ∀ y ∈ Y, 4 ≤ G.degree y
  adj_Y : ∀ y ∈ Y, G.Adj u y
  w : V → V
  invB_mem : ∀ v ∈ B, w v ∈ B
  invB_invol : ∀ v ∈ B, w (w v) = v
  invB_ne : ∀ v ∈ B, w v ≠ v
  adj_w_B : ∀ v ∈ B, G.Adj v (w v)
  adj_w_A : ∀ v ∈ A, G.Adj v (w v)
  neighborFinset_A_eq : ∀ v ∈ A, G.neighborFinset v = {u, w v}
  neighborFinset_B_eq : ∀ v ∈ B, G.neighborFinset v = {u, w v}
  degree_w_eq_two : ∀ v ∈ A, G.degree (w v) = 2
  injOn_w_A : Set.InjOn w A
  disjoint_W : Disjoint (A.image w) (insert u (A ∪ B))
  x : V → V
  X'_eq : A.image x = X'₁ ∪ X'₂
  adj_u_X'₂ : ∀ x' ∈ X'₂, G.Adj u x'
  not_adj_u_X'₁ : ∀ x' ∈ X'₁, ¬ G.Adj u x'
  disjoint_X : Disjoint (A.image x) (insert u (A ∪ B ∪ A.image w))
  adj_x : ∀ v ∈ A, G.Adj (w v) (x v)
  neighborFinset_w_eq : ∀ v ∈ A, G.neighborFinset (w v) = {v, x v}
  four_le_degree_x : ∀ x' ∈ A.image x, 4 ≤ G.degree x'
  yOf : V → V
  adj_yOf : ∀ y ∈ Y, G.Adj y (yOf y)
  degree_yOf_eq_two : ∀ y ∈ Y, G.degree (yOf y) = 2
  injOn_yOf : Set.InjOn yOf Y
  disjoint_Y' : Disjoint (Y.image yOf) (insert u (A ∪ B ∪ A.image w ∪ A.image x ∪ Y))

private lemma exists_rawDegTwoDecomp {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (hN : 3 ≤ Fintype.card V) (hd : G.minDegree = 2)
    (hε : normLapGapFromOne G = 1 / 2) (hnp : ¬ IsPetalGraph G)
    (hnb : ¬ IsBipartiteBookGraph G) :
    Nonempty (RawDegTwoDecomp G) := by
  let _ : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  obtain ⟨u, hdu4, hv₀_ne⟩ := exists_high_deg_with_deg_two_nbr hG hN hd hε hnp hnb
  have hdeg_cases : ∀ z : V, G.degree z = 2 ∨ 4 ≤ G.degree z := fun z ↦ by
    have hmin := hd ▸ G.minDegree_le_degree z
    have hne3 := no_deg_three hG hN hd hε hnb z
    omega
  have hNu_part : G.neighborFinset u = neighborFinsetDegTwo G u ∪ neighborFinsetDegGeFour G u := by
    ext z
    simp only [Finset.mem_union, mem_neighborFinsetDegTwo, mem_neighborFinsetDegGeFour,
      G.mem_neighborFinset]
    constructor
    · intro huz
      rcases hdeg_cases z with hz2 | hz4
      · exact Or.inl ⟨huz, hz2⟩
      · exact Or.inr ⟨huz, hz4⟩
    · rintro (⟨huz, _⟩ | ⟨huz, _⟩) <;> exact huz
  have hNu_disj24 : Disjoint (neighborFinsetDegTwo G u) (neighborFinsetDegGeFour G u) := by
    refine Finset.disjoint_left.mpr fun z hz2 hz4 ↦ ?_
    have h2 := (mem_neighborFinsetDegTwo.mp hz2).2
    have h4 := (mem_neighborFinsetDegGeFour.mp hz4).2
    omega
  let wRaw : V → V := fun v ↦
    if hv : v ∈ neighborFinsetDegTwo G u then
      otherNbr (mem_neighborFinsetDegTwo.mp hv).2 (mem_neighborFinsetDegTwo.mp hv).1.symm
    else v
  have hwRaw_spec : ∀ v ∈ neighborFinsetDegTwo G u,
      wRaw v ≠ u ∧ G.Adj v (wRaw v) ∧ G.neighborFinset v = {u, wRaw v} ∧
      G.degree (wRaw v) = 2 := by
    intro v hv
    have huv : G.Adj u v := (mem_neighborFinsetDegTwo.mp hv).1
    have hdv : G.degree v = 2 := (mem_neighborFinsetDegTwo.mp hv).2
    have hw_eq : wRaw v = otherNbr hdv huv.symm := by simp only [wRaw, hv, ↓reduceDIte]
    obtain ⟨hne_u, hvw, hNv⟩ := otherNbr_spec hdv huv.symm
    rw [← hw_eq] at hne_u hvw hNv
    obtain ⟨z, hzv, hdz2⟩ :=
      Connected.exists_adj_degree_eq_two_of_degree_eq_two hG hN hd hε hdv
    have hz_mem : z ∈ ({u, wRaw v} : Finset V) :=
      hNv ▸ (G.mem_neighborFinset v z).mpr hzv.symm
    have hzw : z = wRaw v := by
      rcases Finset.mem_insert.mp hz_mem with hzu | hzw'
      · rw [hzu] at hdz2; omega
      · exact Finset.mem_singleton.mp hzw'
    exact ⟨hne_u, hvw, hNv, hzw ▸ hdz2⟩
  let A : Finset V := (neighborFinsetDegTwo G u).filter fun v ↦ ¬ G.Adj u (wRaw v)
  let B : Finset V := (neighborFinsetDegTwo G u).filter fun v ↦ G.Adj u (wRaw v)
  have hAB_union : neighborFinsetDegTwo G u = A ∪ B := by
    ext v; simp only [A, B, Finset.mem_union, Finset.mem_filter]; tauto
  have hAB_disj : Disjoint A B :=
    Finset.disjoint_left.mpr fun v h1 h2 ↦ (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hB_inv_aux : ∀ v ∈ B, wRaw v ∈ B ∧ wRaw (wRaw v) = v := by
    intro v hvB
    have hv2 : v ∈ neighborFinsetDegTwo G u := (Finset.mem_filter.mp hvB).1
    have huw : G.Adj u (wRaw v) := (Finset.mem_filter.mp hvB).2
    have hvu_ne : v ≠ u := fun h ↦
      G.loopless.irrefl u (h ▸ (mem_neighborFinsetDegTwo.mp hv2).1)
    obtain ⟨_, hvw, _, hdw⟩ := hwRaw_spec v hv2
    have hw2 : wRaw v ∈ neighborFinsetDegTwo G u := mem_neighborFinsetDegTwo.mpr ⟨huw, hdw⟩
    have hww : wRaw (wRaw v) = v := by
      have hw_eq : wRaw (wRaw v) = otherNbr (mem_neighborFinsetDegTwo.mp hw2).2
          (mem_neighborFinsetDegTwo.mp hw2).1.symm := by simp only [wRaw, hw2, ↓reduceDIte]
      rw [hw_eq]
      exact otherNbr_eq_of_adj _ _ hvw.symm hvu_ne
    exact ⟨Finset.mem_filter.mpr ⟨hw2, by rw [hww]; exact (mem_neighborFinsetDegTwo.mp hv2).1⟩, hww⟩
  have hB_inv_mem : ∀ v ∈ B, wRaw v ∈ B := fun v hv ↦ (hB_inv_aux v hv).1
  have hB_inv_invol : ∀ v ∈ B, wRaw (wRaw v) = v := fun v hv ↦ (hB_inv_aux v hv).2
  have hB_inv_ne : ∀ v ∈ B, wRaw v ≠ v := fun v hvB h ↦ by
    have hadj := (hwRaw_spec v (Finset.mem_filter.mp hvB).1).2.1
    rw [h] at hadj
    exact G.loopless.irrefl v hadj
  have hB_adj : ∀ v ∈ B, G.Adj v (wRaw v) := fun v hvB ↦
    (hwRaw_spec v (Finset.mem_filter.mp hvB).1).2.1
  let Bpos : Finset V := B.filter fun v ↦ v < wRaw v
  let Bneg : Finset V := B.filter fun v ↦ wRaw v < v
  have hB_even : #B = 2 * #Bpos := by
    have hunion : B = Bpos ∪ Bneg := by
      ext v
      simp only [Bpos, Bneg, Finset.mem_union, Finset.mem_filter]
      refine ⟨fun hv ↦ ?_, fun h ↦ h.elim And.left And.left⟩
      rcases lt_trichotomy v (wRaw v) with hlt | heq | hgt
      · exact Or.inl ⟨hv, hlt⟩
      · exact (hB_inv_ne v hv heq.symm).elim
      · exact Or.inr ⟨hv, hgt⟩
    have hdisj : Disjoint Bpos Bneg := Finset.disjoint_left.mpr fun v h1 h2 ↦
      lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have himg : Bpos.image wRaw = Bneg := by
      ext z
      simp only [Bpos, Bneg, Finset.mem_image, Finset.mem_filter]
      refine ⟨fun ⟨v, ⟨hv, hlt⟩, heq⟩ ↦
          ⟨heq ▸ hB_inv_mem v hv, by rw [← heq, hB_inv_invol v hv]; exact hlt⟩,
        fun ⟨hz, hgt⟩ ↦ ⟨wRaw z, ⟨hB_inv_mem z hz, by rwa [hB_inv_invol z hz]⟩, hB_inv_invol z hz⟩⟩
    have hinj : Set.InjOn wRaw Bpos := fun v₁ h1 v₂ h2 heq ↦ by
      have hv₁ := (Finset.mem_filter.mp h1).1
      have hv₂ := (Finset.mem_filter.mp h2).1
      calc v₁ = wRaw (wRaw v₁) := (hB_inv_invol v₁ hv₁).symm
        _ = wRaw (wRaw v₂) := by rw [heq]
        _ = v₂ := hB_inv_invol v₂ hv₂
    rw [hunion, Finset.card_union_of_disjoint hdisj, ← himg, Finset.card_image_of_injOn hinj]
    omega
  let xRaw : V → V := fun v ↦
    if hv : v ∈ A then
      otherNbr (hwRaw_spec v (Finset.mem_filter.mp hv).1).2.2.2
        (hwRaw_spec v (Finset.mem_filter.mp hv).1).2.1.symm
    else v
  have hxRaw_spec : ∀ v ∈ A,
      xRaw v ≠ v ∧ G.Adj (wRaw v) (xRaw v) ∧ G.neighborFinset (wRaw v) = {v, xRaw v} ∧
      4 ≤ G.degree (xRaw v) ∧ xRaw v ≠ u := by
    intro v hvA
    have hv2 := (Finset.mem_filter.mp hvA).1
    have hnot_uw : ¬ G.Adj u (wRaw v) := (Finset.mem_filter.mp hvA).2
    obtain ⟨_, hvw, _, hdw⟩ := hwRaw_spec v hv2
    have hx_eq : xRaw v = otherNbr hdw hvw.symm := by simp only [xRaw, hvA, ↓reduceDIte]
    obtain ⟨hne_v, hwx, hNw⟩ := otherNbr_spec hdw hvw.symm
    rw [← hx_eq] at hne_v hwx hNw
    have hdx4 : 4 ≤ G.degree (xRaw v) := by
      rcases hdeg_cases (xRaw v) with hx2 | hx4
      · exact (no_path_deg_two hG hN hd hε hnp hnb hne_v.symm hvw hwx
          (mem_neighborFinsetDegTwo.mp hv2).2 hdw hx2).elim
      · exact hx4
    exact ⟨hne_v, hwx, hNw, hdx4, fun h ↦ hnot_uw (h ▸ hwx.symm)⟩
  have hinj_wRaw_A : Set.InjOn wRaw A := by
    intro v₁ hv₁ v₂ hv₂ heq
    obtain ⟨_, hvw₁, _, _⟩ := hwRaw_spec v₁ (Finset.mem_filter.mp hv₁).1
    obtain ⟨_, _, hNw₂, hdx₂, _⟩ := hxRaw_spec v₂ hv₂
    have hv₁_mem : v₁ ∈ ({v₂, xRaw v₂} : Finset V) :=
      hNw₂ ▸ heq ▸ (G.mem_neighborFinset (wRaw v₁) v₁).mpr hvw₁.symm
    rcases Finset.mem_insert.mp hv₁_mem with rfl | hx_eq
    · rfl
    · rw [Finset.mem_singleton.mp hx_eq] at hv₁
      have h2 := (mem_neighborFinsetDegTwo.mp (Finset.mem_filter.mp hv₁).1).2
      omega
  let W : Finset V := A.image wRaw
  have hdisj_W : Disjoint W (insert u (A ∪ B)) := by
    refine Finset.disjoint_left.mpr fun z hzW hzU ↦ ?_
    obtain ⟨v, hvA, rfl⟩ := Finset.mem_image.mp hzW
    have hnot_uw : ¬ G.Adj u (wRaw v) := (Finset.mem_filter.mp hvA).2
    rcases Finset.mem_insert.mp hzU with hzu | hzAB
    · exact (hwRaw_spec v (Finset.mem_filter.mp hvA).1).1 hzu
    · rw [← hAB_union] at hzAB
      exact hnot_uw (mem_neighborFinsetDegTwo.mp hzAB).1
  let X' : Finset V := A.image xRaw
  have hdisj_X : Disjoint X' (insert u (A ∪ B ∪ W)) := by
    refine Finset.disjoint_left.mpr fun z hzX hzU ↦ ?_
    obtain ⟨v, hvA, rfl⟩ := Finset.mem_image.mp hzX
    obtain ⟨_, _, _, hdx4, hxu⟩ := hxRaw_spec v hvA
    rcases Finset.mem_insert.mp hzU with hzu | hzABW
    · exact hxu hzu
    · rcases Finset.mem_union.mp hzABW with hzAB | hzW
      · rw [← hAB_union] at hzAB
        have h2 := (mem_neighborFinsetDegTwo.mp hzAB).2; omega
      · obtain ⟨v', hv'A, hv'_eq⟩ := Finset.mem_image.mp hzW
        have h2 := (hwRaw_spec v' (Finset.mem_filter.mp hv'A).1).2.2.2
        rw [← hv'_eq] at hdx4; omega
  let X'₁ : Finset V := X'.filter fun z ↦ ¬ G.Adj u z
  let X'₂ : Finset V := X'.filter fun z ↦ G.Adj u z
  have hX'_part : X' = X'₁ ∪ X'₂ := by
    ext z; simp only [X'₁, X'₂, Finset.mem_union, Finset.mem_filter]; tauto
  have hX'_disj : Disjoint X'₁ X'₂ :=
    Finset.disjoint_left.mpr fun z h1 h2 ↦ (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hX'₂_sub : X'₂ ⊆ neighborFinsetDegGeFour G u := by
    intro z hz
    obtain ⟨v, hvA, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hz).1
    exact mem_neighborFinsetDegGeFour.mpr ⟨(Finset.mem_filter.mp hz).2, (hxRaw_spec v hvA).2.2.2.1⟩
  let Y : Finset V := neighborFinsetDegGeFour G u \ X'₂
  have hge4_part : neighborFinsetDegGeFour G u = X'₂ ∪ Y :=
    (Finset.union_sdiff_of_subset hX'₂_sub).symm
  have hge4_disj : Disjoint X'₂ Y := Finset.disjoint_sdiff
  have hex_y' : ∀ y ∈ Y, ∃ y' : V, G.Adj y y' ∧ G.degree y' = 2 := by
    intro y hyY
    have hy4 : y ∈ neighborFinsetDegGeFour G u := (Finset.mem_sdiff.mp hyY).1
    have huy : G.Adj u y := (mem_neighborFinsetDegGeFour.mp hy4).1
    have hdy4 : 4 ≤ G.degree y := (mem_neighborFinsetDegGeFour.mp hy4).2
    obtain ⟨v₀, hv₀⟩ := hv₀_ne
    obtain ⟨_, hvw₀, hNv₀, hdw₀⟩ := hwRaw_spec v₀ hv₀
    have huv₀ : G.Adj u v₀ := (mem_neighborFinsetDegTwo.mp hv₀).1
    have hdv₀ : G.degree v₀ = 2 := (mem_neighborFinsetDegTwo.mp hv₀).2
    have hv₀y : v₀ ≠ y := fun h ↦ by rw [h] at hdv₀; omega
    have hinter : (G.neighborFinset v₀ ∩ G.neighborFinset y).Nonempty :=
      ⟨u, Finset.mem_inter.mpr
        ⟨(G.mem_neighborFinset v₀ u).mpr huv₀.symm, (G.mem_neighborFinset y u).mpr huy.symm⟩⟩
    have hsum := Connected.half_le_sum_symmDiff_of_normLapGapFromOne_ge_half
      hG hN hε.symm.le hv₀y hinter
    by_contra! hall4
    have hsub : symmDiff (G.neighborFinset v₀) (G.neighborFinset y) ⊆
        insert (wRaw v₀) (G.neighborFinset y) := by
      intro z hz
      rw [Finset.mem_symmDiff, hNv₀] at hz
      rcases hz with ⟨hz1, hz_not_y⟩ | ⟨hz2, _⟩
      · rcases Finset.mem_insert.mp hz1 with hzu | hzw₀
        · rw [hzu] at hz_not_y
          exact (hz_not_y ((G.mem_neighborFinset y u).mpr huy.symm)).elim
        · rw [Finset.mem_singleton.mp hzw₀]; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem hz2
    have hterm_le_zero : ∀ z ∈ G.neighborFinset y, ((G.degree z : ℝ)⁻¹ - 1 / 4) ≤ 0 := by
      intro z hz
      have hdz_ge4 : 4 ≤ G.degree z := by
        rcases hdeg_cases z with hz2 | hz4
        · exact (hall4 z ((G.mem_neighborFinset y z).mp hz) hz2).elim
        · exact hz4
      have hinv : (G.degree z : ℝ)⁻¹ ≤ (4 : ℝ)⁻¹ :=
        inv_anti₀ (by norm_num) (by exact_mod_cast hdz_ge4)
      norm_num at hinv; linarith
    have hle_sum : ∑ z ∈ symmDiff (G.neighborFinset v₀) (G.neighborFinset y),
        ((G.degree z : ℝ)⁻¹ - 1 / 4) ≤ 1 / 4 := by
      let S := symmDiff (G.neighborFinset v₀) (G.neighborFinset y)
      have hnonpos : ∀ z ∈ S, z ≠ wRaw v₀ → ((G.degree z : ℝ)⁻¹ - 1 / 4) ≤ 0 := fun z hz hne ↦ by
        rcases Finset.mem_insert.mp (hsub hz) with hzw | hzy
        · exact (hne hzw).elim
        · exact hterm_le_zero z hzy
      by_cases hwS : wRaw v₀ ∈ S
      · rw [← Finset.add_sum_erase _ _ hwS, hdw₀]
        have hrest : ∑ z ∈ S.erase (wRaw v₀), ((G.degree z : ℝ)⁻¹ - 1 / 4) ≤ 0 :=
          Finset.sum_nonpos fun z hz ↦
            hnonpos z (Finset.mem_of_mem_erase hz) (Finset.ne_of_mem_erase hz)
        norm_num at hrest ⊢; linarith
      · have hrest : ∑ z ∈ S, ((G.degree z : ℝ)⁻¹ - 1 / 4) ≤ 0 :=
          Finset.sum_nonpos fun z hz ↦ hnonpos z hz (fun h ↦ hwS (h ▸ hz))
        linarith
    linarith
  let yOf : V → V := fun y ↦ if hy : y ∈ Y then Classical.choose (hex_y' y hy) else y
  have hyOf_spec : ∀ y ∈ Y, G.Adj y (yOf y) ∧ G.degree (yOf y) = 2 := fun y hy ↦ by
    have heq : yOf y = Classical.choose (hex_y' y hy) := by simp only [yOf, hy, ↓reduceDIte]
    rw [heq]; exact Classical.choose_spec (hex_y' y hy)
  have hinj_yOf : Set.InjOn yOf Y := by
    intro y₁ hy₁ y₂ hy₂ heq
    by_contra hne
    obtain ⟨hyy₁, hdy'⟩ := hyOf_spec y₁ hy₁
    obtain ⟨hyy₂, _⟩ := hyOf_spec y₂ hy₂
    rw [← heq] at hyy₂
    have hNy' : G.neighborFinset (yOf y₁) = {y₁, y₂} := by
      symm
      refine Finset.eq_of_subset_of_card_le (fun z hz ↦ ?_) ?_
      · rcases Finset.mem_insert.mp hz with hzy₁ | hz2
        · rw [hzy₁]; exact (G.mem_neighborFinset (yOf y₁) y₁).mpr hyy₁.symm
        · rw [Finset.mem_singleton.mp hz2]; exact (G.mem_neighborFinset (yOf y₁) y₂).mpr hyy₂.symm
      · rw [Finset.card_pair hne, G.card_neighborFinset_eq_degree, hdy']
    obtain ⟨z, hzy', hdz2⟩ :=
      Connected.exists_adj_degree_eq_two_of_degree_eq_two hG hN hd hε hdy'
    have hz_mem : z ∈ ({y₁, y₂} : Finset V) :=
      hNy' ▸ (G.mem_neighborFinset (yOf y₁) z).mpr hzy'.symm
    have hdy₁4 := (mem_neighborFinsetDegGeFour.mp (Finset.mem_sdiff.mp hy₁).1).2
    have hdy₂4 := (mem_neighborFinsetDegGeFour.mp (Finset.mem_sdiff.mp hy₂).1).2
    rcases Finset.mem_insert.mp hz_mem with rfl | hz2
    · omega
    · rw [Finset.mem_singleton.mp hz2] at hdz2; omega
  let Y' : Finset V := Y.image yOf
  have hdisj_Y' : Disjoint Y' (insert u (A ∪ B ∪ W ∪ X' ∪ Y)) := by
    refine Finset.disjoint_left.mpr fun z hzY' hzU ↦ ?_
    obtain ⟨y, hyY, rfl⟩ := Finset.mem_image.mp hzY'
    obtain ⟨hyy', hdy'2⟩ := hyOf_spec y hyY
    have huy : G.Adj u y := (mem_neighborFinsetDegGeFour.mp (Finset.mem_sdiff.mp hyY).1).1
    have hdy4 : 4 ≤ G.degree y := (mem_neighborFinsetDegGeFour.mp (Finset.mem_sdiff.mp hyY).1).2
    rcases Finset.mem_insert.mp hzU with hzu | hzrest
    · rw [hzu] at hdy'2; omega
    · simp only [Finset.mem_union] at hzrest
      rcases hzrest with (((hzAB | hzW) | hzX) | hzY2)
      · rw [← Finset.mem_union, ← hAB_union] at hzAB
        have huy' : G.Adj u (yOf y) := (mem_neighborFinsetDegTwo.mp hzAB).1
        have huy_ne : u ≠ y := fun h ↦ G.loopless.irrefl y (h ▸ huy)
        have hNy' : G.neighborFinset (yOf y) = {u, y} := by
          symm
          refine Finset.eq_of_subset_of_card_le (fun a ha ↦ ?_) ?_
          · rcases Finset.mem_insert.mp ha with ha1 | ha2
            · rw [ha1]; exact (G.mem_neighborFinset (yOf y) u).mpr huy'.symm
            · rw [Finset.mem_singleton.mp ha2]; exact (G.mem_neighborFinset (yOf y) y).mpr hyy'.symm
          · rw [Finset.card_pair huy_ne, G.card_neighborFinset_eq_degree, hdy'2]
        obtain ⟨a, hay', hda2⟩ :=
          Connected.exists_adj_degree_eq_two_of_degree_eq_two hG hN hd hε hdy'2
        have ha_mem : a ∈ ({u, y} : Finset V) :=
          hNy' ▸ (G.mem_neighborFinset (yOf y) a).mpr hay'.symm
        rcases Finset.mem_insert.mp ha_mem with ha1 | ha2
        · rw [ha1] at hda2; omega
        · rw [Finset.mem_singleton.mp ha2] at hda2; omega
      · obtain ⟨v, hvA, hv_eq⟩ := Finset.mem_image.mp hzW
        obtain ⟨_, _, hNw, _, _⟩ := hxRaw_spec v hvA
        have hy_mem : y ∈ ({v, xRaw v} : Finset V) :=
          hNw ▸ hv_eq ▸ (G.mem_neighborFinset (yOf y) y).mpr hyy'.symm
        rcases Finset.mem_insert.mp hy_mem with rfl | hyx
        · have h2 := (mem_neighborFinsetDegTwo.mp (Finset.mem_filter.mp hvA).1).2; omega
        · have hyx_eq : y = xRaw v := Finset.mem_singleton.mp hyx
          rw [hyx_eq] at hyY huy
          exact (Finset.mem_sdiff.mp hyY).2
            (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem xRaw hvA, huy⟩)
      · obtain ⟨v, hvA, hv_eq⟩ := Finset.mem_image.mp hzX
        have h4 := (hxRaw_spec v hvA).2.2.2.1; rw [hv_eq] at h4; omega
      · have h4 := (mem_neighborFinsetDegGeFour.mp (Finset.mem_sdiff.mp hzY2).1).2; omega
  exact ⟨{
    u := u, four_le_degree_u := hdu4, A := A, B := B, Bpos := Bpos, X'₁ := X'₁, X'₂ := X'₂, Y := Y
    disjoint_AB := hAB_disj, disjoint_X' := hX'_disj, disjoint_X'₂_Y := hge4_disj
    neighborFinset_u_eq := by rw [hNu_part, hAB_union, hge4_part]
    disjoint_AB_ge4 := by rw [← hAB_union, ← hge4_part]; exact hNu_disj24
    card_B_eq := hB_even
    degree_A_eq_two := fun v hv ↦ (mem_neighborFinsetDegTwo.mp (Finset.mem_filter.mp hv).1).2
    degree_B_eq_two := fun v hv ↦ (mem_neighborFinsetDegTwo.mp (Finset.mem_filter.mp hv).1).2
    four_le_degree_Y := fun y hy ↦ (mem_neighborFinsetDegGeFour.mp (Finset.mem_sdiff.mp hy).1).2
    adj_Y := fun y hy ↦ (mem_neighborFinsetDegGeFour.mp (Finset.mem_sdiff.mp hy).1).1
    w := wRaw, invB_mem := hB_inv_mem, invB_invol := hB_inv_invol, invB_ne := hB_inv_ne
    adj_w_B := hB_adj, adj_w_A := fun v hv ↦ (hwRaw_spec v (Finset.mem_filter.mp hv).1).2.1
    neighborFinset_A_eq := fun v hv ↦ (hwRaw_spec v (Finset.mem_filter.mp hv).1).2.2.1
    neighborFinset_B_eq := fun v hv ↦ (hwRaw_spec v (Finset.mem_filter.mp hv).1).2.2.1
    degree_w_eq_two := fun v hv ↦ (hwRaw_spec v (Finset.mem_filter.mp hv).1).2.2.2
    injOn_w_A := hinj_wRaw_A, disjoint_W := hdisj_W, x := xRaw, X'_eq := hX'_part
    adj_u_X'₂ := fun x' hx' ↦ (Finset.mem_filter.mp hx').2
    not_adj_u_X'₁ := fun x' hx' ↦ (Finset.mem_filter.mp hx').2
    disjoint_X := hdisj_X, adj_x := fun v hv ↦ (hxRaw_spec v hv).2.1
    neighborFinset_w_eq := fun v hv ↦ (hxRaw_spec v hv).2.2.1
    four_le_degree_x := fun x' hx' ↦ by
      obtain ⟨v, hvA, rfl⟩ := Finset.mem_image.mp hx'; exact (hxRaw_spec v hvA).2.2.2.1
    yOf := yOf, adj_yOf := fun y hy ↦ (hyOf_spec y hy).1
    degree_yOf_eq_two := fun y hy ↦ (hyOf_spec y hy).2
    injOn_yOf := hinj_yOf, disjoint_Y' := hdisj_Y' }⟩

private lemma nat_eq_of_sub_sq_div_le_quarter {a D : ℕ} (ha1 : 1 ≤ a) (haD : a ≤ D)
    (hD4 : 4 ≤ D) (h : (a : ℝ) - (a : ℝ) ^ 2 / (D : ℝ) ≤ 1 / 4) : D = a := by
  by_contra hne
  have hlt : a + 1 ≤ D := by omega
  have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr (by omega)
  have hD4_r : (4 : ℝ) ≤ D := by exact_mod_cast hD4
  have hD_ge : (a : ℝ) + 1 ≤ D := by exact_mod_cast hlt
  have hmul_le : 4 * (a : ℝ) * ((D : ℝ) - (a : ℝ)) ≤ (D : ℝ) := by
    have hdiv : (4 * (a : ℝ) * (D : ℝ) - 4 * (a : ℝ) ^ 2) / (D : ℝ) ≤ 1 := by
      have hrew : (4 * (a : ℝ) * (D : ℝ) - 4 * (a : ℝ) ^ 2) / (D : ℝ) =
          4 * ((a : ℝ) - (a : ℝ) ^ 2 / (D : ℝ)) := by field_simp
      linarith
    rw [div_le_iff₀ hD_pos] at hdiv; linarith
  rcases eq_or_lt_of_le ha1 with rfl | ha2
  · push_cast at hmul_le; linarith
  · have ha2_r : (2 : ℝ) ≤ a := by exact_mod_cast ha2
    nlinarith

private lemma rawDegTwoDecomp_exists_zOf {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (hN : 3 ≤ Fintype.card V) (hd : G.minDegree = 2)
    (hε : normLapGapFromOne G = 1 / 2) (hnp : ¬ IsPetalGraph G)
    (hnb : ¬ IsBipartiteBookGraph G) (d : RawDegTwoDecomp G) :
    ∃ zOf : V → V,
      (∀ y ∈ d.Y, zOf y ≠ y ∧ G.Adj (d.yOf y) (zOf y) ∧
        G.neighborFinset (d.yOf y) = {y, zOf y} ∧ G.degree (zOf y) = 2) ∧
      Set.InjOn zOf d.Y ∧
      Disjoint (d.Y.image zOf)
        (insert d.u (d.A ∪ d.B ∪ d.A.image d.w ∪ d.X'₁ ∪ d.X'₂ ∪ d.Y)) := by
  have hdu4 : 4 ≤ G.degree d.u := d.four_le_degree_u
  let zOf : V → V := fun y ↦
    if hy : y ∈ d.Y then otherNbr (d.degree_yOf_eq_two y hy) (d.adj_yOf y hy).symm else y
  have hzOf_spec : ∀ y ∈ d.Y, zOf y ≠ y ∧ G.Adj (d.yOf y) (zOf y) ∧
      G.neighborFinset (d.yOf y) = {y, zOf y} ∧ G.degree (zOf y) = 2 := by
    intro y hy
    have hz_eq : zOf y = otherNbr (d.degree_yOf_eq_two y hy) (d.adj_yOf y hy).symm := by
      simp only [zOf, hy, ↓reduceDIte]
    obtain ⟨hne, hadj, hN_eq⟩ := otherNbr_spec (d.degree_yOf_eq_two y hy) (d.adj_yOf y hy).symm
    rw [← hz_eq] at hne hadj hN_eq
    obtain ⟨b, hby', hdb2⟩ :=
      Connected.exists_adj_degree_eq_two_of_degree_eq_two hG hN hd hε (d.degree_yOf_eq_two y hy)
    have hb_mem : b ∈ ({y, zOf y} : Finset V) :=
      hN_eq ▸ (G.mem_neighborFinset (d.yOf y) b).mpr hby'.symm
    have hdy4 := d.four_le_degree_Y y hy
    rcases Finset.mem_insert.mp hb_mem with hby | hbz
    · rw [hby] at hdb2; omega
    · exact ⟨hne, hadj, hN_eq, Finset.mem_singleton.mp hbz ▸ hdb2⟩
  have hinj_zOf : Set.InjOn zOf d.Y := by
    intro y₁ hy₁ y₂ hy₂ heq
    by_contra hne
    have hy'_ne : d.yOf y₁ ≠ d.yOf y₂ := fun h ↦ hne (d.injOn_yOf hy₁ hy₂ h)
    exact no_path_deg_two hG hN hd hε hnp hnb hy'_ne (hzOf_spec y₁ hy₁).2.1
      (heq ▸ (hzOf_spec y₂ hy₂).2.1.symm) (d.degree_yOf_eq_two y₁ hy₁)
      (hzOf_spec y₁ hy₁).2.2.2 (d.degree_yOf_eq_two y₂ hy₂)
  refine ⟨zOf, hzOf_spec, hinj_zOf, Finset.disjoint_left.mpr fun z hzZ hzS ↦ ?_⟩
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hzZ
  obtain ⟨_, hy'z, _, hdz2⟩ := hzOf_spec y hy
  have hy'Y' : d.yOf y ∈ d.Y.image d.yOf := Finset.mem_image_of_mem d.yOf hy
  simp only [Finset.mem_insert, Finset.mem_union] at hzS
  rcases hzS with hzu | (((((hzA | hzB) | hzW) | hzX1) | hzX2) | hzY)
  · rw [hzu] at hdz2; omega
  · have hy'_mem : d.yOf y ∈ ({d.u, d.w (zOf y)} : Finset V) :=
      d.neighborFinset_A_eq _ hzA ▸ (G.mem_neighborFinset _ _).mpr hy'z.symm
    rcases Finset.mem_insert.mp hy'_mem with h1 | h2
    · exact Finset.disjoint_left.mp d.disjoint_Y' hy'Y' (h1 ▸ Finset.mem_insert_self _ _)
    · exact Finset.disjoint_left.mp d.disjoint_Y' hy'Y' (Finset.mem_insert_of_mem
        (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_singleton.mp h2 ▸ Finset.mem_image_of_mem d.w hzA)))))
  · have hy'_mem : d.yOf y ∈ ({d.u, d.w (zOf y)} : Finset V) :=
      d.neighborFinset_B_eq _ hzB ▸ (G.mem_neighborFinset _ _).mpr hy'z.symm
    rcases Finset.mem_insert.mp hy'_mem with h1 | h2
    · exact Finset.disjoint_left.mp d.disjoint_Y' hy'Y' (h1 ▸ Finset.mem_insert_self _ _)
    · exact Finset.disjoint_left.mp d.disjoint_Y' hy'Y' (Finset.mem_insert_of_mem
        (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_singleton.mp h2 ▸ d.invB_mem _ hzB))))))
  · obtain ⟨v, hvA, hzw⟩ := Finset.mem_image.mp hzW
    have hv_ne : v ≠ d.yOf y := fun h ↦ Finset.disjoint_left.mp d.disjoint_Y' hy'Y'
      (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_union_left _ (h ▸ hvA))))))
    exact no_path_deg_two hG hN hd hε hnp hnb hv_ne (d.adj_w_A v hvA)
      (by rw [hzw]; exact hy'z.symm)
      (d.degree_A_eq_two v hvA) (d.degree_w_eq_two v hvA) (d.degree_yOf_eq_two y hy)
  · have := d.four_le_degree_x _ (d.X'_eq ▸ Finset.mem_union_left _ hzX1); omega
  · have := d.four_le_degree_x _ (d.X'_eq ▸ Finset.mem_union_right _ hzX2); omega
  · have := d.four_le_degree_Y _ hzY; omega

private lemma rawDegTwoDecomp_fib_bounds {G : SimpleGraph V} [DecidableRel G.Adj]
    (d : RawDegTwoDecomp G) {x' : V} (hx' : x' ∈ d.A.image d.x) :
    1 ≤ #(d.A.filter fun v ↦ d.x v = x') ∧ #(d.A.filter fun v ↦ d.x v = x') ≤ G.degree x' := by
  obtain ⟨v, hvA, rfl⟩ := Finset.mem_image.mp hx'
  refine ⟨Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hvA, rfl⟩⟩, ?_⟩
  rw [← G.card_neighborFinset_eq_degree,
    ← Finset.card_image_of_injOn (d.injOn_w_A.mono (Finset.filter_subset _ _))]
  refine Finset.card_le_card fun z hz ↦ ?_
  obtain ⟨v', hv'f, rfl⟩ := Finset.mem_image.mp hz
  exact (G.mem_neighborFinset (d.x v) (d.w v')).mpr
    ((Finset.mem_filter.mp hv'f).2 ▸ (d.adj_x v' (Finset.mem_filter.mp hv'f).1).symm)

private lemma rawDegTwoDecomp_rayleigh {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (hN : 3 ≤ Fintype.card V) (hd : G.minDegree = 2)
    (hε : normLapGapFromOne G = 1 / 2) (hnp : ¬ IsPetalGraph G)
    (hnb : ¬ IsBipartiteBookGraph G) (d : RawDegTwoDecomp G) :
    (2 : ℝ) * #d.Bpos + #d.X'₂ + (3 / 4 : ℝ) * #d.Y +
        ∑ x' ∈ d.X'₁, ((#(d.A.filter fun v ↦ d.x v = x') : ℝ) -
          (#(d.A.filter fun v ↦ d.x v = x') : ℝ) ^ 2 / (G.degree x' : ℝ)) ≤
      (if #d.A ≤ 2 * #d.Bpos then ((2 * (#d.Bpos : ℝ) - #d.A) ^ 2)
        else if Odd #d.A then 1 else 0) /
        ((#d.A + 2 * #d.Bpos + #d.X'₂ + #d.Y : ℕ) : ℝ) := by
  let _ : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  obtain ⟨zOf, hzOf_spec, hinj_zOf, hZ'_disj_S⟩ :=
    rawDegTwoDecomp_exists_zOf hG hN hd hε hnp hnb d
  let W : Finset V := d.A.image d.w
  let X' : Finset V := d.A.image d.x
  let Y' : Finset V := d.Y.image d.yOf
  let Z' : Finset V := d.Y.image zOf
  set k : ℕ := #d.A
  set l : ℕ := #d.Bpos
  set q : ℕ := #d.X'₂
  set r : ℕ := #d.Y
  have hdu_eq : G.degree d.u = k + 2 * l + q + r := by
    rw [← G.card_neighborFinset_eq_degree, d.neighborFinset_u_eq,
      Finset.card_union_of_disjoint d.disjoint_AB_ge4,
      Finset.card_union_of_disjoint d.disjoint_AB,
      Finset.card_union_of_disjoint d.disjoint_X'₂_Y, d.card_B_eq]
    dsimp [k, l, q, r]; omega
  let isoA : Fin k ≃o d.A := d.A.orderIsoOfFin rfl
  let signA : ℕ → ℝ := fun i ↦ if i < 2 * l then 1 else if Odd (i - 2 * l + 1) then -1 else 1
  let f : V → ℝ := fun z ↦
    if z = d.u then 2
    else if hz : z ∈ d.A then signA (isoA.symm ⟨z, hz⟩).1
    else if z ∈ d.B ∪ W ∪ Y' then -1
    else 0
  have hfu : f d.u = 2 := by simp [f]
  have hf_A : ∀ v : V, ∀ hv : v ∈ d.A, f v = signA (isoA.symm ⟨v, hv⟩).1 := fun v hv ↦ by
    have hvu : v ≠ d.u := fun h ↦ G.loopless.irrefl d.u (h ▸ (G.mem_neighborFinset d.u v).mp
      (d.neighborFinset_u_eq ▸ Finset.mem_union_left _ (Finset.mem_union_left _ hv)))
    simp [f, hvu, hv]
  have hf_A_sq : ∀ v ∈ d.A, f v ^ 2 = 1 := fun v hv ↦ by
    rw [hf_A v hv]; dsimp [signA]; split_ifs <;> norm_num
  have hu_not_ABWY' : d.u ∉ d.A ∪ d.B ∪ W ∪ Y' := by
    simp only [Finset.mem_union, not_or]
    refine ⟨⟨⟨fun h ↦ G.loopless.irrefl d.u ((G.mem_neighborFinset d.u d.u).mp
        (d.neighborFinset_u_eq ▸ Finset.mem_union_left _ (Finset.mem_union_left _ h))),
      fun h ↦ G.loopless.irrefl d.u ((G.mem_neighborFinset d.u d.u).mp
        (d.neighborFinset_u_eq ▸ Finset.mem_union_left _ (Finset.mem_union_right _ h)))⟩,
      fun h ↦ Finset.disjoint_left.mp d.disjoint_W h (Finset.mem_insert_self _ _)⟩,
      fun h ↦ Finset.disjoint_left.mp d.disjoint_Y' h (Finset.mem_insert_self _ _)⟩
  have hA_disj_BWY' : Disjoint d.A (d.B ∪ W ∪ Y') := by
    refine Finset.disjoint_left.mpr fun z hzA hzU ↦ ?_
    simp only [Finset.mem_union] at hzU
    rcases hzU with (hzB | hzW) | hzY'
    · exact Finset.disjoint_left.mp d.disjoint_AB hzA hzB
    · exact Finset.disjoint_left.mp d.disjoint_W hzW
        (Finset.mem_insert_of_mem (Finset.mem_union_left _ hzA))
    · exact Finset.disjoint_left.mp d.disjoint_Y' hzY'
        (Finset.mem_insert_of_mem (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hzA)))))
  have hf_BWY' : ∀ z ∈ d.B ∪ W ∪ Y', f z = -1 := fun z hz ↦ by
    have hz_mem : z ∈ d.A ∪ d.B ∪ W ∪ Y' := by simp only [Finset.mem_union] at hz ⊢; tauto
    have hzu : z ≠ d.u := fun h ↦ hu_not_ABWY' (h ▸ hz_mem)
    have hzA : z ∉ d.A := Finset.disjoint_right.mp hA_disj_BWY' hz
    simp only [f, hzu, ↓reduceIte, hzA, ↓reduceDIte, hz]
  have hf_zero : ∀ z ∉ insert d.u (d.A ∪ d.B ∪ W ∪ Y'), f z = 0 := fun z hz ↦ by
    simp only [Finset.mem_insert, Finset.mem_union, not_or] at hz
    have h3 : z ∉ d.B ∪ W ∪ Y' := by
      simp only [Finset.mem_union, not_or]; exact ⟨⟨hz.2.1.1.2, hz.2.1.2⟩, hz.2.2⟩
    simp only [f, hz.1, ↓reduceIte, hz.2.1.1.1, ↓reduceDIte, h3]
  have hB_disj_WY' : Disjoint d.B (W ∪ Y') := by
    refine Finset.disjoint_left.mpr fun z hzB hzWY' ↦ ?_
    rcases Finset.mem_union.mp hzWY' with hzW | hzY'
    · exact Finset.disjoint_left.mp d.disjoint_W hzW
        (Finset.mem_insert_of_mem (Finset.mem_union_right _ hzB))
    · exact Finset.disjoint_left.mp d.disjoint_Y' hzY'
        (Finset.mem_insert_of_mem (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hzB)))))
  have hW_disj_Y' : Disjoint W Y' :=
    Finset.disjoint_left.mpr fun _ hzW hzY' ↦ Finset.disjoint_left.mp d.disjoint_Y' hzY'
      (Finset.mem_insert_of_mem (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_union_right _ hzW))))
  have hden_f : normLapGapDen G f =
      4 * ((k : ℝ) + 2 * (l : ℝ) + (q : ℝ) + (r : ℝ)) + 2 * (2 * (k : ℝ) + 2 * (l : ℝ)) +
        2 * (r : ℝ) := by
    rw [normLapGapDen_apply G,
      ← Finset.sum_subset (Finset.subset_univ (insert d.u (d.A ∪ d.B ∪ W ∪ Y')))
        (fun z _ hz ↦ by rw [hf_zero z hz]; ring),
      Finset.sum_insert hu_not_ABWY', hfu, hdu_eq]
    have hrew : d.A ∪ d.B ∪ W ∪ Y' = d.A ∪ (d.B ∪ (W ∪ Y')) := by
      ext z; simp only [Finset.mem_union, or_assoc]
    rw [hrew, Finset.sum_union (Finset.disjoint_left.mpr fun z hzA hzU ↦
        Finset.disjoint_left.mp hA_disj_BWY' hzA (by simp only [Finset.mem_union] at hzU ⊢; tauto)),
      Finset.sum_union hB_disj_WY', Finset.sum_union hW_disj_Y']
    have hsumA : ∑ v ∈ d.A, (G.degree v : ℝ) * f v ^ 2 = 2 * (k : ℝ) := by
      have h1 : ∀ v ∈ d.A, (G.degree v : ℝ) * f v ^ 2 = 2 := fun v hv ↦ by
        rw [d.degree_A_eq_two v hv, hf_A_sq v hv]; norm_num
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]; ring
    have hsumB : ∑ v ∈ d.B, (G.degree v : ℝ) * f v ^ 2 = 4 * (l : ℝ) := by
      have h1 : ∀ v ∈ d.B, (G.degree v : ℝ) * f v ^ 2 = 2 := fun v hv ↦ by
        rw [d.degree_B_eq_two v hv,
          hf_BWY' v (Finset.mem_union_left _ (Finset.mem_union_left _ hv))]; norm_num
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, d.card_B_eq]; push_cast; ring
    have hsumW : ∑ z ∈ W, (G.degree z : ℝ) * f z ^ 2 = 2 * (k : ℝ) := by
      rw [Finset.sum_image d.injOn_w_A]
      have h1 : ∀ v ∈ d.A, (G.degree (d.w v) : ℝ) * f (d.w v) ^ 2 = 2 := fun v hv ↦ by
        rw [d.degree_w_eq_two v hv, hf_BWY' (d.w v) (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_image_of_mem d.w hv)))]; norm_num
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]; ring
    have hsumY' : ∑ z ∈ Y', (G.degree z : ℝ) * f z ^ 2 = 2 * (r : ℝ) := by
      rw [Finset.sum_image d.injOn_yOf]
      have h1 : ∀ y ∈ d.Y, (G.degree (d.yOf y) : ℝ) * f (d.yOf y) ^ 2 = 2 := fun y hy ↦ by
        rw [d.degree_yOf_eq_two y hy, hf_BWY' (d.yOf y)
          (Finset.mem_union_right _ (Finset.mem_image_of_mem d.yOf hy))]; norm_num
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]; ring
    rw [hsumA, hsumB, hsumW, hsumY']; push_cast; ring
  let fib : V → Finset V := fun x' ↦ d.A.filter fun v ↦ d.x v = x'
  let kOf : V → ℕ := fun x' ↦ #(fib x')
  have hkOf_sum : ∑ x' ∈ X', (kOf x' : ℝ) = (k : ℝ) := by
    have hnat : ∑ x' ∈ X', kOf x' = #d.A :=
      (Finset.card_eq_sum_card_fiberwise (f := d.x) (t := X')
        (fun v hv ↦ Finset.mem_image_of_mem d.x hv)).symm
    exact_mod_cast hnat
  let S_num : Finset V := insert d.u (d.A ∪ d.B ∪ W ∪ d.X'₁ ∪ d.X'₂ ∪ d.Y)
  have hadj_not_ABW : ∀ {z a : V}, z ∉ S_num → G.Adj z a →
      a ≠ d.u ∧ a ∉ d.A ∧ a ∉ d.B ∧ a ∉ W := by
    intro z a hzS hza
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro rfl
      have hmem := (G.mem_neighborFinset d.u z).mpr hza.symm
      rw [d.neighborFinset_u_eq] at hmem
      exact hzS (Finset.mem_insert_of_mem (by simp only [Finset.mem_union] at hmem ⊢; tauto))
    · intro haA
      have hz_mem : z ∈ ({d.u, d.w a} : Finset V) :=
        d.neighborFinset_A_eq a haA ▸ (G.mem_neighborFinset a z).mpr hza.symm
      rcases Finset.mem_insert.mp hz_mem with h1 | h2
      · exact hzS (h1 ▸ Finset.mem_insert_self _ _)
      · exact hzS (Finset.mem_insert_of_mem (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_singleton.mp h2 ▸ Finset.mem_image_of_mem d.w haA))))))
    · intro haB
      have hz_mem : z ∈ ({d.u, d.w a} : Finset V) :=
        d.neighborFinset_B_eq a haB ▸ (G.mem_neighborFinset a z).mpr hza.symm
      rcases Finset.mem_insert.mp hz_mem with h1 | h2
      · exact hzS (h1 ▸ Finset.mem_insert_self _ _)
      · exact hzS (Finset.mem_insert_of_mem (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_singleton.mp h2 ▸ d.invB_mem a haB)))))))
    · intro haW
      obtain ⟨v, hvA, rfl⟩ := Finset.mem_image.mp haW
      have hz_mem : z ∈ ({v, d.x v} : Finset V) :=
        d.neighborFinset_w_eq v hvA ▸ (G.mem_neighborFinset (d.w v) z).mpr hza.symm
      rcases Finset.mem_insert.mp hz_mem with h1 | h2
      · exact hzS (Finset.mem_insert_of_mem (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ (h1 ▸ hvA)))))))
      · have hx_mem : d.x v ∈ d.X'₁ ∪ d.X'₂ := d.X'_eq ▸ Finset.mem_image_of_mem d.x hvA
        rw [← Finset.mem_singleton.mp h2] at hx_mem
        exact hzS (Finset.mem_insert_of_mem (by simp only [Finset.mem_union] at hx_mem ⊢; tauto))
  have hnum_eq : normLapGapNum G f =
      (if k ≤ 2 * l then ((2 * (l : ℝ) - k) ^ 2) else if Odd k then 1 else 0) /
          ((k + 2 * l + q + r : ℕ) : ℝ) +
        (k : ℝ) + (l : ℝ) +
        (∑ x' ∈ d.X'₁, (kOf x' : ℝ) ^ 2 / (G.degree x' : ℝ)) +
        (∑ x' ∈ d.X'₂, ((kOf x' : ℝ) - 2) ^ 2 / (G.degree x' : ℝ)) +
        (r : ℝ) / 2 +
        (∑ y ∈ d.Y, (G.degree y : ℝ)⁻¹) := by
    rw [normLapGapNum_apply G, ← Finset.sum_subset (Finset.subset_univ (S_num ∪ Z'))]
    · rw [Finset.sum_union hZ'_disj_S.symm]
      have hu_not_rest : d.u ∉ d.A ∪ d.B ∪ W ∪ d.X'₁ ∪ d.X'₂ ∪ d.Y := by
        simp only [Finset.mem_union, not_or]
        refine ⟨⟨⟨⟨⟨fun h ↦ hu_not_ABWY' (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ h))),
          fun h ↦ hu_not_ABWY' (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_right _ h)))⟩,
          fun h ↦ hu_not_ABWY' (Finset.mem_union_left _ (Finset.mem_union_right _ h))⟩,
          fun h ↦ Finset.disjoint_left.mp d.disjoint_X
            (d.X'_eq ▸ Finset.mem_union_left _ h) (Finset.mem_insert_self _ _)⟩,
          fun h ↦ Finset.disjoint_left.mp d.disjoint_X
            (d.X'_eq ▸ Finset.mem_union_right _ h) (Finset.mem_insert_self _ _)⟩,
          fun h ↦ G.loopless.irrefl d.u (d.adj_Y d.u h)⟩
      have hA_disj_rest : Disjoint d.A (d.B ∪ W ∪ d.X'₁ ∪ d.X'₂ ∪ d.Y) := by
        refine Finset.disjoint_left.mpr fun z hzA hzU ↦ ?_
        have hz2 := d.degree_A_eq_two z hzA
        simp only [Finset.mem_union] at hzU
        rcases hzU with (((hzB | hzW) | hzX1) | hzX2) | hzY
        · exact Finset.disjoint_left.mp d.disjoint_AB hzA hzB
        · exact Finset.disjoint_left.mp d.disjoint_W hzW
            (Finset.mem_insert_of_mem (Finset.mem_union_left _ hzA))
        · exact Finset.disjoint_left.mp d.disjoint_X (d.X'_eq ▸ Finset.mem_union_left _ hzX1)
            (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _ hzA)))
        · exact Finset.disjoint_left.mp d.disjoint_X (d.X'_eq ▸ Finset.mem_union_right _ hzX2)
            (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _ hzA)))
        · have := d.four_le_degree_Y z hzY; omega
      have hB_disj_rest : Disjoint d.B (W ∪ d.X'₁ ∪ d.X'₂ ∪ d.Y) := by
        refine Finset.disjoint_left.mpr fun z hzB hzU ↦ ?_
        have hz2 := d.degree_B_eq_two z hzB
        simp only [Finset.mem_union] at hzU
        rcases hzU with ((hzW | hzX1) | hzX2) | hzY
        · exact Finset.disjoint_left.mp d.disjoint_W hzW
            (Finset.mem_insert_of_mem (Finset.mem_union_right _ hzB))
        · exact Finset.disjoint_left.mp d.disjoint_X (d.X'_eq ▸ Finset.mem_union_left _ hzX1)
            (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_right _ hzB)))
        · exact Finset.disjoint_left.mp d.disjoint_X (d.X'_eq ▸ Finset.mem_union_right _ hzX2)
            (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_right _ hzB)))
        · have := d.four_le_degree_Y z hzY; omega
      have hW_disj_rest : Disjoint W (d.X'₁ ∪ d.X'₂ ∪ d.Y) := by
        refine Finset.disjoint_left.mpr fun z hzW hzU ↦ ?_
        obtain ⟨v, hvA, rfl⟩ := Finset.mem_image.mp hzW
        have hz2 := d.degree_w_eq_two v hvA
        simp only [Finset.mem_union] at hzU
        rcases hzU with (hzX1 | hzX2) | hzY
        · exact Finset.disjoint_left.mp d.disjoint_X (d.X'_eq ▸ Finset.mem_union_left _ hzX1)
            (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem d.w hvA)))
        · exact Finset.disjoint_left.mp d.disjoint_X (d.X'_eq ▸ Finset.mem_union_right _ hzX2)
            (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem d.w hvA)))
        · have := d.four_le_degree_Y (d.w v) hzY; omega
      have hX1_disj_rest : Disjoint d.X'₁ (d.X'₂ ∪ d.Y) :=
        Finset.disjoint_left.mpr fun z hzX1 hzU ↦ (Finset.mem_union.mp hzU).elim
          (Finset.disjoint_left.mp d.disjoint_X' hzX1)
          (fun hzY ↦ d.not_adj_u_X'₁ z hzX1 (d.adj_Y z hzY))
      have hS_rew : d.A ∪ d.B ∪ W ∪ d.X'₁ ∪ d.X'₂ ∪ d.Y =
          d.A ∪ (d.B ∪ (W ∪ (d.X'₁ ∪ (d.X'₂ ∪ d.Y)))) := by
        ext z; simp only [Finset.mem_union, or_assoc]
      rw [Finset.sum_insert hu_not_rest, hS_rew,
        Finset.sum_union (Finset.disjoint_left.mpr fun z hzA hzU ↦
          Finset.disjoint_left.mp hA_disj_rest hzA
            (by simp only [Finset.mem_union] at hzU ⊢; tauto)),
        Finset.sum_union (Finset.disjoint_left.mpr fun z hzB hzU ↦
          Finset.disjoint_left.mp hB_disj_rest hzB
            (by simp only [Finset.mem_union] at hzU ⊢; tauto)),
        Finset.sum_union (Finset.disjoint_left.mpr fun z hzW hzU ↦
          Finset.disjoint_left.mp hW_disj_rest hzW
            (by simp only [Finset.mem_union] at hzU ⊢; tauto)),
        Finset.sum_union hX1_disj_rest, Finset.sum_union d.disjoint_X'₂_Y]
      have hf_X' : ∀ x' ∈ X', f x' = 0 := fun x' hx'X ↦ hf_zero x' (by
        simp only [Finset.mem_insert, Finset.mem_union, not_or]
        exact ⟨fun h ↦ Finset.disjoint_left.mp d.disjoint_X hx'X (h ▸ Finset.mem_insert_self _ _),
          ⟨⟨fun h ↦ Finset.disjoint_left.mp d.disjoint_X hx'X
              (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _ h))),
            fun h ↦ Finset.disjoint_left.mp d.disjoint_X hx'X
              (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_right _ h)))⟩,
            fun h ↦ Finset.disjoint_left.mp d.disjoint_X hx'X
              (Finset.mem_insert_of_mem (Finset.mem_union_right _ h))⟩,
          fun h ↦ Finset.disjoint_left.mp d.disjoint_Y' h
            (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_right _ hx'X)))⟩)
      have hterm_u : (G.degree d.u : ℝ)⁻¹ * (∑ z ∈ G.neighborFinset d.u, f z) ^ 2 =
          (if k ≤ 2 * l then ((2 * (l : ℝ) - k) ^ 2) else if Odd k then 1 else 0) /
            ((k + 2 * l + q + r : ℕ) : ℝ) := by
        rw [hdu_eq, d.neighborFinset_u_eq, Finset.sum_union d.disjoint_AB_ge4,
          Finset.sum_union d.disjoint_AB, Finset.sum_union d.disjoint_X'₂_Y]
        have hsum_A : ∑ v ∈ d.A, f v =
            ∑ i : Fin k, (if i.1 < 2 * l then (1 : ℝ)
              else if Odd (i.1 - 2 * l + 1) then -1 else 1) := by
          rw [← Finset.sum_coe_sort d.A, ← Equiv.sum_comp isoA.toEquiv]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [OrderIso.coe_toEquiv, hf_A (isoA i).1 (isoA i).2, Subtype.eta,
            OrderIso.symm_apply_apply, signA]
        have hsum_B : ∑ v ∈ d.B, f v = -(2 * (l : ℝ)) := by
          have h1 : ∀ v ∈ d.B, f v = -1 := fun v hv ↦
            hf_BWY' v (Finset.mem_union_left _ (Finset.mem_union_left _ hv))
          rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, d.card_B_eq]
          push_cast; ring
        have hsum_X'₂ : ∑ x' ∈ d.X'₂, f x' = 0 :=
          Finset.sum_eq_zero fun x' hx' ↦
            hf_X' x' (by dsimp [X']; rw [d.X'_eq]; exact Finset.mem_union_right _ hx')
        have hsum_Y : ∑ y ∈ d.Y, f y = 0 := by
          refine Finset.sum_eq_zero fun y hy ↦ hf_zero y ?_
          simp only [Finset.mem_insert, Finset.mem_union, not_or]
          have h4 := d.four_le_degree_Y y hy
          refine ⟨fun h ↦ G.loopless.irrefl d.u (h ▸ d.adj_Y y hy),
            ⟨⟨fun h ↦ ?_, fun h ↦ ?_⟩, fun h ↦ ?_⟩, fun h ↦ ?_⟩
          · have := d.degree_A_eq_two y h; omega
          · have := d.degree_B_eq_two y h; omega
          · obtain ⟨v, hvA, rfl⟩ := Finset.mem_image.mp h
            have := d.degree_w_eq_two v hvA; omega
          · obtain ⟨y', hy'Y, rfl⟩ := Finset.mem_image.mp h
            have := d.degree_yOf_eq_two y' hy'Y; omega
        rw [hsum_A, hsum_B, hsum_X'₂, hsum_Y, add_zero, add_zero, signA_add_B_sq, div_eq_inv_mul]
      have hterm_A : ∑ v ∈ d.A, (G.degree v : ℝ)⁻¹ * (∑ z ∈ G.neighborFinset v, f z) ^ 2 =
          (k : ℝ) / 2 := by
        have h1 : ∀ v ∈ d.A, (G.degree v : ℝ)⁻¹ * (∑ z ∈ G.neighborFinset v, f z) ^ 2 = 1 / 2 := by
          intro v hv
          have huw : d.u ≠ d.w v := fun h ↦
            Finset.disjoint_left.mp d.disjoint_W (Finset.mem_image_of_mem d.w hv)
              (h ▸ Finset.mem_insert_self _ _)
          rw [d.degree_A_eq_two v hv, d.neighborFinset_A_eq v hv, Finset.sum_pair huw, hfu,
            hf_BWY' (d.w v) (Finset.mem_union_left _
              (Finset.mem_union_right _ (Finset.mem_image_of_mem d.w hv)))]; norm_num
        rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]; ring
      have hterm_B : ∑ v ∈ d.B, (G.degree v : ℝ)⁻¹ * (∑ z ∈ G.neighborFinset v, f z) ^ 2 =
          (l : ℝ) := by
        have h1 : ∀ v ∈ d.B, (G.degree v : ℝ)⁻¹ * (∑ z ∈ G.neighborFinset v, f z) ^ 2 = 1 / 2 := by
          intro v hv
          have huw : d.u ≠ d.w v := fun h ↦ G.loopless.irrefl d.u
            (h ▸ (G.mem_neighborFinset d.u (d.w v)).mp (d.neighborFinset_u_eq ▸
              Finset.mem_union_left _ (Finset.mem_union_right _ (d.invB_mem v hv))))
          rw [d.degree_B_eq_two v hv, d.neighborFinset_B_eq v hv, Finset.sum_pair huw, hfu,
            hf_BWY' (d.w v) (Finset.mem_union_left _
              (Finset.mem_union_left _ (d.invB_mem v hv)))]; norm_num
        rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, d.card_B_eq]; push_cast; ring
      have hterm_W : ∑ z ∈ W, (G.degree z : ℝ)⁻¹ * (∑ a ∈ G.neighborFinset z, f a) ^ 2 =
          (k : ℝ) / 2 := by
        rw [Finset.sum_image d.injOn_w_A]
        have h1 : ∀ v ∈ d.A, (G.degree (d.w v) : ℝ)⁻¹ *
            (∑ a ∈ G.neighborFinset (d.w v), f a) ^ 2 = 1 / 2 := by
          intro v hv
          have hvx : v ≠ d.x v := fun h ↦
            Finset.disjoint_left.mp d.disjoint_X (Finset.mem_image_of_mem d.x hv)
              (h ▸ Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _ hv)))
          rw [d.degree_w_eq_two v hv, d.neighborFinset_w_eq v hv, Finset.sum_pair hvx,
            hf_X' (d.x v) (Finset.mem_image_of_mem d.x hv), add_zero, hf_A_sq v hv]; norm_num
        rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]; ring
      have hx'_nbr_sum : ∀ x' ∈ X',
          ∑ a ∈ G.neighborFinset x', f a =
            (if G.Adj d.u x' then (2 : ℝ) else 0) - (kOf x' : ℝ) := by
        intro x' hx'
        let Sx : Finset V :=
          if G.Adj d.u x' then insert d.u ((fib x').image d.w) else (fib x').image d.w
        have hSx_sub : Sx ⊆ G.neighborFinset x' := by
          dsimp [Sx]; split_ifs with hux'
          · intro a ha
            rcases Finset.mem_insert.mp ha with rfl | haW
            · exact (G.mem_neighborFinset x' d.u).mpr hux'.symm
            · obtain ⟨v, hvf, rfl⟩ := Finset.mem_image.mp haW
              exact (G.mem_neighborFinset x' (d.w v)).mpr
                ((Finset.mem_filter.mp hvf).2 ▸ (d.adj_x v (Finset.mem_filter.mp hvf).1).symm)
          · intro a haW
            obtain ⟨v, hvf, rfl⟩ := Finset.mem_image.mp haW
            exact (G.mem_neighborFinset x' (d.w v)).mpr
              ((Finset.mem_filter.mp hvf).2 ▸ (d.adj_x v (Finset.mem_filter.mp hvf).1).symm)
        rw [← Finset.sum_subset hSx_sub]
        · have hsum_fibW : ∑ a ∈ (fib x').image d.w, f a = -(kOf x' : ℝ) := by
            rw [Finset.sum_image (d.injOn_w_A.mono (Finset.filter_subset _ _))]
            have h1 : ∀ v ∈ fib x', f (d.w v) = -1 := fun v hv ↦
              hf_BWY' (d.w v) (Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_image_of_mem d.w (Finset.mem_filter.mp hv).1)))
            rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]; dsimp [kOf]; ring
          dsimp [Sx]; split_ifs with hux'
          · rw [Finset.sum_insert (fun huW ↦ by
              obtain ⟨v, hvf, hv_eq⟩ := Finset.mem_image.mp huW
              exact Finset.disjoint_left.mp d.disjoint_W
                (hv_eq ▸ Finset.mem_image_of_mem d.w (Finset.mem_filter.mp hvf).1)
                (Finset.mem_insert_self _ _)), hfu, hsum_fibW]; ring
          · rw [hsum_fibW]; ring
        · intro a ha haSx
          refine hf_zero a ?_
          simp only [Finset.mem_insert, Finset.mem_union, not_or]
          have hx'a : G.Adj x' a := (G.mem_neighborFinset x' a).mp ha
          have hdx'4 : 4 ≤ G.degree x' := d.four_le_degree_x x' hx'
          refine ⟨?_, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
          · rintro rfl
            apply haSx; dsimp [Sx]; simp only [hx'a.symm, ↓reduceIte]
            exact Finset.mem_insert_self _ _
          · intro haA
            have hx'_mem : x' ∈ ({d.u, d.w a} : Finset V) :=
              d.neighborFinset_A_eq a haA ▸ (G.mem_neighborFinset a x').mpr hx'a.symm
            rcases Finset.mem_insert.mp hx'_mem with hx'u | hx'w
            · exact Finset.disjoint_left.mp d.disjoint_X hx' (hx'u ▸ Finset.mem_insert_self _ _)
            · rw [Finset.mem_singleton.mp hx'w] at hdx'4
              have := d.degree_w_eq_two a haA; omega
          · intro haB
            have hx'_mem : x' ∈ ({d.u, d.w a} : Finset V) :=
              d.neighborFinset_B_eq a haB ▸ (G.mem_neighborFinset a x').mpr hx'a.symm
            rcases Finset.mem_insert.mp hx'_mem with hx'u | hx'w
            · exact Finset.disjoint_left.mp d.disjoint_X hx' (hx'u ▸ Finset.mem_insert_self _ _)
            · rw [Finset.mem_singleton.mp hx'w] at hdx'4
              have := d.degree_B_eq_two (d.w a) (d.invB_mem a haB); omega
          · intro haW
            obtain ⟨v, hvA, rfl⟩ := Finset.mem_image.mp haW
            have hx'_mem : x' ∈ ({v, d.x v} : Finset V) :=
              d.neighborFinset_w_eq v hvA ▸ (G.mem_neighborFinset (d.w v) x').mpr hx'a.symm
            rcases Finset.mem_insert.mp hx'_mem with rfl | hx'_eq
            · have := d.degree_A_eq_two x' hvA; omega
            · apply haSx
              have hvf : v ∈ fib x' :=
                Finset.mem_filter.mpr ⟨hvA, (Finset.mem_singleton.mp hx'_eq).symm⟩
              dsimp [Sx]; split_ifs
              · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem d.w hvf)
              · exact Finset.mem_image_of_mem d.w hvf
          · intro haY'
            obtain ⟨y, hyY, rfl⟩ := Finset.mem_image.mp haY'
            have hyy' := d.adj_yOf y hyY
            have hdy'2 := d.degree_yOf_eq_two y hyY
            have hyx' : y ≠ x' := fun h ↦ by
              have hx'X : x' ∈ d.X'₂ := (Finset.mem_union.mp (d.X'_eq ▸ hx')).elim
                (fun hx1 ↦ (d.not_adj_u_X'₁ x' hx1 (h ▸ d.adj_Y y hyY)).elim) id
              exact Finset.disjoint_left.mp d.disjoint_X'₂_Y hx'X (h ▸ hyY)
            have hNy' : G.neighborFinset (d.yOf y) = {y, x'} := by
              symm
              refine Finset.eq_of_subset_of_card_le (fun b hb ↦ ?_) ?_
              · rcases Finset.mem_insert.mp hb with hby | hbx'
                · rw [hby]; exact (G.mem_neighborFinset (d.yOf y) y).mpr hyy'.symm
                · rw [Finset.mem_singleton.mp hbx']
                  exact (G.mem_neighborFinset (d.yOf y) x').mpr hx'a.symm
              · rw [Finset.card_pair hyx', G.card_neighborFinset_eq_degree, hdy'2]
            obtain ⟨b, hby', hdb2⟩ :=
              Connected.exists_adj_degree_eq_two_of_degree_eq_two hG hN hd hε hdy'2
            have hb_mem : b ∈ ({y, x'} : Finset V) :=
              hNy' ▸ (G.mem_neighborFinset (d.yOf y) b).mpr hby'.symm
            have hdy4 := d.four_le_degree_Y y hyY
            rcases Finset.mem_insert.mp hb_mem with rfl | hbx'
            · omega
            · rw [Finset.mem_singleton.mp hbx'] at hdb2; omega
      have hterm_X'₁ : ∑ x' ∈ d.X'₁, (G.degree x' : ℝ)⁻¹ * (∑ a ∈ G.neighborFinset x', f a) ^ 2 =
          ∑ x' ∈ d.X'₁, (kOf x' : ℝ) ^ 2 / (G.degree x' : ℝ) := by
        refine Finset.sum_congr rfl fun x' hx' ↦ ?_
        have hx'X : x' ∈ X' := by dsimp [X']; rw [d.X'_eq]; exact Finset.mem_union_left _ hx'
        rw [hx'_nbr_sum x' hx'X, ite_eq_right_iff.mpr (fun h ↦ (d.not_adj_u_X'₁ x' hx' h).elim),
          div_eq_inv_mul]; ring
      have hterm_X'₂ : ∑ x' ∈ d.X'₂, (G.degree x' : ℝ)⁻¹ * (∑ a ∈ G.neighborFinset x', f a) ^ 2 =
          ∑ x' ∈ d.X'₂, ((kOf x' : ℝ) - 2) ^ 2 / (G.degree x' : ℝ) := by
        refine Finset.sum_congr rfl fun x' hx' ↦ ?_
        have hx'X : x' ∈ X' := by dsimp [X']; rw [d.X'_eq]; exact Finset.mem_union_right _ hx'
        rw [hx'_nbr_sum x' hx'X, ite_eq_left_iff.mpr (fun h ↦ (h (d.adj_u_X'₂ x' hx')).elim),
          div_eq_inv_mul]; ring
      have hterm_Y : ∑ y ∈ d.Y, (G.degree y : ℝ)⁻¹ * (∑ a ∈ G.neighborFinset y, f a) ^ 2 =
          ∑ y ∈ d.Y, (G.degree y : ℝ)⁻¹ := by
        refine Finset.sum_congr rfl fun y hy ↦ ?_
        have huy : G.Adj d.u y := d.adj_Y y hy
        have hyy' : G.Adj y (d.yOf y) := d.adj_yOf y hy
        have huy'_ne : d.u ≠ d.yOf y := fun h ↦
          Finset.disjoint_left.mp d.disjoint_Y' (h ▸ Finset.mem_image_of_mem d.yOf hy)
            (Finset.mem_insert_self _ _)
        have hsub_y : ({d.u, d.yOf y} : Finset V) ⊆ G.neighborFinset y := fun a ha ↦ by
          rcases Finset.mem_insert.mp ha with rfl | hay'
          · exact (G.mem_neighborFinset y d.u).mpr huy.symm
          · rw [Finset.mem_singleton.mp hay']; exact (G.mem_neighborFinset y (d.yOf y)).mpr hyy'
        rw [← Finset.sum_subset hsub_y]
        · rw [Finset.sum_pair huy'_ne, hfu,
            hf_BWY' (d.yOf y) (Finset.mem_union_right _ (Finset.mem_image_of_mem d.yOf hy))]; ring
        · intro a ha ha_not
          refine hf_zero a ?_
          simp only [Finset.mem_insert, Finset.mem_union, not_or] at ha_not ⊢
          have hya : G.Adj y a := (G.mem_neighborFinset y a).mp ha
          refine ⟨ha_not.1, ⟨⟨fun haA ↦ ?_, fun haB ↦ ?_⟩, fun haW ↦ ?_⟩, fun haY' ↦ ?_⟩
          · have hy_mem : y ∈ ({d.u, d.w a} : Finset V) :=
              d.neighborFinset_A_eq a haA ▸ (G.mem_neighborFinset a y).mpr hya.symm
            have hdy4 := d.four_le_degree_Y y hy
            rcases Finset.mem_insert.mp hy_mem with hyu | hyw
            · exact G.loopless.irrefl d.u (hyu ▸ huy)
            · rw [Finset.mem_singleton.mp hyw] at hdy4; have := d.degree_w_eq_two a haA; omega
          · have hy_mem : y ∈ ({d.u, d.w a} : Finset V) :=
              d.neighborFinset_B_eq a haB ▸ (G.mem_neighborFinset a y).mpr hya.symm
            have hdy4 := d.four_le_degree_Y y hy
            rcases Finset.mem_insert.mp hy_mem with hyu | hyw
            · exact G.loopless.irrefl d.u (hyu ▸ huy)
            · rw [Finset.mem_singleton.mp hyw] at hdy4
              have := d.degree_B_eq_two (d.w a) (d.invB_mem a haB); omega
          · obtain ⟨v, hvA, rfl⟩ := Finset.mem_image.mp haW
            have hy_mem : y ∈ ({v, d.x v} : Finset V) :=
              d.neighborFinset_w_eq v hvA ▸ (G.mem_neighborFinset (d.w v) y).mpr hya.symm
            rcases Finset.mem_insert.mp hy_mem with rfl | hyx
            · have := d.four_le_degree_Y y hy; have := d.degree_A_eq_two y hvA; omega
            · rw [Finset.mem_singleton.mp hyx] at hy
              rcases Finset.mem_union.mp (d.X'_eq ▸ Finset.mem_image_of_mem d.x hvA) with hx1 | hx2
              · exact d.not_adj_u_X'₁ (d.x v) hx1 (Finset.mem_singleton.mp hyx ▸ huy)
              · exact Finset.disjoint_left.mp d.disjoint_X'₂_Y hx2 hy
          · obtain ⟨y2, hy2Y, rfl⟩ := Finset.mem_image.mp haY'
            have hy2y : y2 ≠ y := fun h ↦ ha_not.2 (by rw [h]; exact Finset.mem_singleton_self _)
            have hy2y' := d.adj_yOf y2 hy2Y
            have hdy'2 := d.degree_yOf_eq_two y2 hy2Y
            have hNy' : G.neighborFinset (d.yOf y2) = {y2, y} := by
              symm
              refine Finset.eq_of_subset_of_card_le (fun b hb ↦ ?_) ?_
              · rcases Finset.mem_insert.mp hb with hby2 | hby
                · rw [hby2]; exact (G.mem_neighborFinset (d.yOf y2) y2).mpr hy2y'.symm
                · rw [Finset.mem_singleton.mp hby]
                  exact (G.mem_neighborFinset (d.yOf y2) y).mpr hya.symm
              · rw [Finset.card_pair hy2y, G.card_neighborFinset_eq_degree, hdy'2]
            obtain ⟨b, hby', hdb2⟩ :=
              Connected.exists_adj_degree_eq_two_of_degree_eq_two hG hN hd hε hdy'2
            have hb_mem : b ∈ ({y2, y} : Finset V) :=
              hNy' ▸ (G.mem_neighborFinset (d.yOf y2) b).mpr hby'.symm
            have hdy4 := d.four_le_degree_Y y hy
            have hdy24 := d.four_le_degree_Y y2 hy2Y
            rcases Finset.mem_insert.mp hb_mem with rfl | hby
            · omega
            · rw [Finset.mem_singleton.mp hby] at hdb2; omega
      have hterm_Z' : ∑ z ∈ Z', (G.degree z : ℝ)⁻¹ * (∑ a ∈ G.neighborFinset z, f a) ^ 2 =
          (r : ℝ) / 2 := by
        rw [Finset.sum_image hinj_zOf]
        have h1 : ∀ y ∈ d.Y, (G.degree (zOf y) : ℝ)⁻¹ *
            (∑ a ∈ G.neighborFinset (zOf y), f a) ^ 2 = 1 / 2 := by
          intro y hy
          obtain ⟨_, hy'z, _, hdz2⟩ := hzOf_spec y hy
          obtain ⟨c, hcy', hzc, hNz⟩ := exists_other_neighbor_deg_two hdz2 hy'z.symm
          have hfc : f c = 0 := hf_zero c (by
            have hnot := hadj_not_ABW
              (Finset.disjoint_left.mp hZ'_disj_S (Finset.mem_image_of_mem zOf hy)) hzc
            simp only [Finset.mem_insert, Finset.mem_union, not_or]
            refine ⟨hnot.1, ⟨⟨hnot.2.1, hnot.2.2.1⟩, hnot.2.2.2⟩, fun hcY' ↦ ?_⟩
            obtain ⟨y₂, hy₂, rfl⟩ := Finset.mem_image.mp hcY'
            exact no_path_deg_two hG hN hd hε hnp hnb hcy'.symm hy'z hzc
              (d.degree_yOf_eq_two y hy) hdz2 (d.degree_yOf_eq_two y₂ hy₂))
          rw [hdz2, hNz, Finset.sum_pair hcy'.symm,
            hf_BWY' (d.yOf y) (Finset.mem_union_right _ (Finset.mem_image_of_mem d.yOf hy)), hfc]
          norm_num
        rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]; ring
      rw [hterm_u, hterm_A, hterm_B, hterm_W, hterm_X'₁, hterm_X'₂, hterm_Y, hterm_Z']; ring
    · intro z _ hz_not
      simp only [Finset.mem_union, not_or] at hz_not
      have hsum0 : ∑ a ∈ G.neighborFinset z, f a = 0 := by
        refine Finset.sum_eq_zero fun a ha ↦ hf_zero a ?_
        have hza : G.Adj z a := (G.mem_neighborFinset z a).mp ha
        have hnot := hadj_not_ABW hz_not.1 hza
        simp only [Finset.mem_insert, Finset.mem_union, not_or]
        refine ⟨hnot.1, ⟨⟨hnot.2.1, hnot.2.2.1⟩, hnot.2.2.2⟩, fun haY' ↦ ?_⟩
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp haY'
        have hz_mem : z ∈ ({y, zOf y} : Finset V) :=
          (hzOf_spec y hy).2.2.1 ▸ (G.mem_neighborFinset (d.yOf y) z).mpr hza.symm
        rcases Finset.mem_insert.mp hz_mem with rfl | hzz
        · exact hz_not.1 (Finset.mem_insert_of_mem (Finset.mem_union_right _ hy))
        · exact hz_not.2 (Finset.mem_singleton.mp hzz ▸ Finset.mem_image_of_mem zOf hy)
      rw [hsum0]; ring
  have hray := Connected.quarter_mul_normLapGapDen_le_normLapGapNum_of_eq_half hG hN hε f
  rw [hden_f, hnum_eq] at hray
  have hX'₂_le : ∑ x' ∈ d.X'₂, ((kOf x' : ℝ) - 2) ^ 2 / (G.degree x' : ℝ) ≤
      ∑ x' ∈ d.X'₂, (kOf x' : ℝ) := by
    refine Finset.sum_le_sum fun x' hx' ↦ ?_
    have hx'X : x' ∈ X' := by dsimp [X']; rw [d.X'_eq]; exact Finset.mem_union_right _ hx'
    obtain ⟨h1, hle⟩ := rawDegTwoDecomp_fib_bounds d hx'X
    have hk1 : (1 : ℝ) ≤ kOf x' := by exact_mod_cast h1
    have hle_r : (kOf x' : ℝ) ≤ G.degree x' := by exact_mod_cast hle
    have hdeg_pos : (0 : ℝ) < G.degree x' := Nat.cast_pos.mpr (by omega)
    rw [div_le_iff₀ hdeg_pos]; nlinarith
  have hkOf_split : (∑ x' ∈ d.X'₁, (kOf x' : ℝ)) + (∑ x' ∈ d.X'₂, (kOf x' : ℝ)) = (k : ℝ) := by
    rw [← Finset.sum_union d.disjoint_X', ← d.X'_eq]; exact hkOf_sum
  have hdiff_X'₁ : ∑ x' ∈ d.X'₁, ((kOf x' : ℝ) - (kOf x' : ℝ) ^ 2 / (G.degree x' : ℝ)) =
      (∑ x' ∈ d.X'₁, (kOf x' : ℝ)) - ∑ x' ∈ d.X'₁, (kOf x' : ℝ) ^ 2 / (G.degree x' : ℝ) :=
    Finset.sum_sub_distrib _ _
  have hY_le : ∑ y ∈ d.Y, (G.degree y : ℝ)⁻¹ ≤ (1 / 4 : ℝ) * (r : ℝ) := by
    calc ∑ y ∈ d.Y, (G.degree y : ℝ)⁻¹
        ≤ ∑ _y ∈ d.Y, (1 / 4 : ℝ) := Finset.sum_le_sum fun y hy ↦ by
          have hinv : (G.degree y : ℝ)⁻¹ ≤ (4 : ℝ)⁻¹ :=
            inv_anti₀ (by norm_num) (by exact_mod_cast d.four_le_degree_Y y hy)
          norm_num at hinv; exact hinv
      _ = (1 / 4 : ℝ) * (r : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  change (2 : ℝ) * l + q + (3 / 4 : ℝ) * r +
      ∑ x' ∈ d.X'₁, ((kOf x' : ℝ) - (kOf x' : ℝ) ^ 2 / (G.degree x' : ℝ)) ≤
    (if k ≤ 2 * l then ((2 * (l : ℝ) - k) ^ 2) else if Odd k then 1 else 0) /
      ((k + 2 * l + q + r : ℕ) : ℝ)
  linarith

private lemma rawDegTwoDecomp_collapse {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (hN : 3 ≤ Fintype.card V) (hd : G.minDegree = 2)
    (hε : normLapGapFromOne G = 1 / 2) (hnp : ¬ IsPetalGraph G)
    (hnb : ¬ IsBipartiteBookGraph G) (d : RawDegTwoDecomp G) :
    Nonempty (MinDegreeTwoPivot G) := by
  have hmain := rawDegTwoDecomp_rayleigh hG hN hd hε hnp hnb d
  set k : ℕ := #d.A
  set l : ℕ := #d.Bpos
  set q : ℕ := #d.X'₂
  set r : ℕ := #d.Y
  have hdu_eq : G.degree d.u = k + 2 * l + q + r := by
    rw [← G.card_neighborFinset_eq_degree, d.neighborFinset_u_eq,
      Finset.card_union_of_disjoint d.disjoint_AB_ge4,
      Finset.card_union_of_disjoint d.disjoint_AB,
      Finset.card_union_of_disjoint d.disjoint_X'₂_Y, d.card_B_eq]
    dsimp [k, l, q, r]; omega
  have hterm_nonneg : ∀ z ∈ d.X'₁,
      0 ≤ (#(d.A.filter fun v ↦ d.x v = z) : ℝ) -
        (#(d.A.filter fun v ↦ d.x v = z) : ℝ) ^ 2 / (G.degree z : ℝ) := by
    intro z hz
    obtain ⟨h1, hle⟩ := rawDegTwoDecomp_fib_bounds d (d.X'_eq ▸ Finset.mem_union_left _ hz)
    have hdeg_pos : (0 : ℝ) < G.degree z := Nat.cast_pos.mpr (by omega)
    have hle_r : (#(d.A.filter fun v ↦ d.x v = z) : ℝ) ≤ G.degree z := by exact_mod_cast hle
    rw [sub_nonneg, div_le_iff₀ hdeg_pos]; nlinarith
  have hsum_nonneg := Finset.sum_nonneg hterm_nonneg
  have hcollapse_ineq : (2 : ℝ) * l + q + (3 / 4 : ℝ) * r ≤
      (if k ≤ 2 * l then ((2 * (l : ℝ) - k) ^ 2) else if Odd k then 1 else 0) /
        ((k + 2 * l + q + r : ℕ) : ℝ) := by linarith
  have hdeg_ge4 : 4 ≤ k + 2 * l + q + r := by have := d.four_le_degree_u; omega
  obtain ⟨hq0, hr0, hkl0⟩ := cParam_bound hdeg_ge4 hcollapse_ineq
  have hY_empty : d.Y = ∅ := Finset.card_eq_zero.mp hr0
  have hX'₂_empty : d.X'₂ = ∅ := Finset.card_eq_zero.mp hq0
  have hNu_AB : G.neighborFinset d.u = d.A ∪ d.B := by
    rw [d.neighborFinset_u_eq, hX'₂_empty, hY_empty, Finset.union_empty, Finset.union_empty]
  have hA_or_B : d.A = ∅ ∨ d.B = ∅ :=
    hkl0.imp Finset.card_eq_zero.mp fun hl0 ↦
      Finset.card_eq_zero.mp (by have := d.card_B_eq; omega)
  have hdeg_x_fib : d.B = ∅ → ∀ x' ∈ d.A.image d.x,
      G.degree x' = #(d.A.filter fun v ↦ d.x v = x') := by
    intro hB_emp x' hx'
    have hl_zero : l = 0 := by
      have : #d.B = 0 := Finset.card_eq_zero.mpr hB_emp
      have := d.card_B_eq; omega
    have hk_zero_if : (if k ≤ 2 * l then ((2 * (l : ℝ) - k) ^ 2) else if Odd k then 1 else 0) /
        ((k + 2 * l + q + r : ℕ) : ℝ) ≤ 1 / 4 := by
      rw [hl_zero, Nat.mul_zero]
      by_cases hk0 : k = 0
      · rw [hk0]; simp
      · simp only [show ¬ k ≤ 0 by omega, ↓reduceIte]
        have hnum_le : (if Odd k then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
        have hden_ge4 : (4 : ℝ) ≤ ((k + 0 + q + r : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 4 ≤ k + 2 * 0 + q + r)
        rw [div_le_div_iff₀ (Nat.cast_pos.mpr (by omega)) (by norm_num)]; linarith
    have hx'₁ : x' ∈ d.X'₁ := by
      have hmem : x' ∈ d.X'₁ ∪ d.X'₂ := d.X'_eq ▸ hx'
      rwa [hX'₂_empty, Finset.union_empty] at hmem
    have hsingle := Finset.single_le_sum hterm_nonneg hx'₁
    have hl_nn : (0 : ℝ) ≤ l := Nat.cast_nonneg l
    have hq_nn : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    have hr_nn : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    obtain ⟨h1, hle⟩ := rawDegTwoDecomp_fib_bounds d hx'
    exact nat_eq_of_sub_sq_div_le_quarter h1 hle (d.four_le_degree_x x' hx') (by linarith)
  exact ⟨{
    u := d.u, four_le_degree_u := d.four_le_degree_u, A := d.A, B := d.B
    disjoint_AB := d.disjoint_AB, neighborFinset_u_eq := hNu_AB
    degree_A_eq_two := d.degree_A_eq_two, degree_B_eq_two := d.degree_B_eq_two
    invB := d.w, invB_mem := d.invB_mem, invB_invol := d.invB_invol, invB_ne := d.invB_ne
    adj_invB := d.adj_w_B, w := d.w, injOn_w := d.injOn_w_A, disjoint_W := d.disjoint_W
    adj_w := d.adj_w_A, degree_w_eq_two := d.degree_w_eq_two, x := d.x, disjoint_X := d.disjoint_X
    adj_x := d.adj_x, four_le_degree_x := d.four_le_degree_x
    A_eq_empty_or_B_eq_empty := hA_or_B, degree_x_eq_fiber_card := hdeg_x_fib }⟩

/-- Pivot decomposition and variational collapse: any connected finite simple graph `G` on
`3 ≤ Fintype.card V` vertices with `G.minDegree = 2` and `normLapGapFromOne G = 1 / 2` that is
neither a petal graph nor a bipartite book graph admits a collapsed high-degree pivot configuration
`MinDegreeTwoPivot G`. -/
theorem exists_minDegreeTwoPivot {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (hN : 3 ≤ Fintype.card V) (hd : G.minDegree = 2)
    (hε : normLapGapFromOne G = 1 / 2) (hnp : ¬ IsPetalGraph G)
    (hnb : ¬ IsBipartiteBookGraph G) :
    Nonempty (MinDegreeTwoPivot G) := by
  obtain ⟨d⟩ := exists_rawDegTwoDecomp hG hN hd hε hnp hnb
  exact rawDegTwoDecomp_collapse hG hN hd hε hnp hnb d

end Helpers

end Papers.arxiv_2110_08751
