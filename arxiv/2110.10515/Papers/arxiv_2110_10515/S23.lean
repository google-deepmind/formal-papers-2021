module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debarun Ghosh, Ervin Győri, Addisu Paulos,
   Chuanqi Xiao, "Planar Tur\'an Number of Double Stars", arXiv:2110.10515,
   https://arxiv.org/abs/2110.10515. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_10515.Defs

import PaperLib.Combinatorics.StructuralDecomposition.PlanarCircumference
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Planar Turán Number of $S_{2,3}$ (`arXiv:2110.10515`, Section 3)

Formalizes Section 3 and Theorem 1(ii) of Debarun Ghosh, Ervin Győri, Addisu Paulos, and
Chuanqi Xiao, *Planar Turán Number of Double Stars* (`arXiv:2110.10515v3`) on canonical
`SimpleGraph`, `SimpleGraph.doubleStar`, `SimpleGraph.IsTopologicallyPlanar`, and
`SimpleGraph.planarExtremalNumber` carriers, under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2110.10515».doubleStar_isContained_of_le`,
  `Papers.«arxiv-2110.10515».doubleStar_two_two_isContained_two_three`:
  monotonicity of double-star subgraph containment (`S_{2,2} ⊑ S_{2,3}`).
* `Papers.«arxiv-2110.10515».free_doubleStar_two_two_completeBipartiteGraph_fin2`,
  `Papers.«arxiv-2110.10515».free_doubleStar_two_three_completeBipartiteGraph_fin2`,
  `Papers.«arxiv-2110.10515».card_edgeFinset_completeBipartiteGraph_fin2`:
  $S_{2,2}$-freeness, $S_{2,3}$-freeness, and exact edge count `2 * m` for $K_{2,m}$
  (combined with `SimpleGraph.isTopologicallyPlanar_completeBipartiteGraph_fin2`).
* `Papers.«arxiv-2110.10515».theorem_doublestarsmain_ii_lower`:
  lower bound $2n - 4 \le \mathrm{ex}_{\mathcal{P}}(n, S_{2,3})$ for all $n \ge 1$.
* `Papers.«arxiv-2110.10515».degree_le_two_of_adj_of_six_le_degree`,
  `Papers.«arxiv-2110.10515».degree_eq_two_of_outerEdgeCount_pos_of_degree_eq_five`,
  `Papers.«arxiv-2110.10515».theorem_2_3_upper_graph`:
  inductive upper bound $e(G) \le 2n$ for every $n$-vertex $S_{2,3}$-free topologically
  planar graph $G$.
* `Papers.«arxiv-2110.10515».theorem_doublestarsmain_ii_upper`,
  `Papers.«arxiv-2110.10515».theorem_doublestarsmain_ii`:
  upper bound $\mathrm{ex}_{\mathcal{P}}(n, S_{2,3}) \le 2n$ and combined Theorem 1(ii)
  bounds $2n - 4 \le \mathrm{ex}_{\mathcal{P}}(n, S_{2,3}) \le 2n$ for $n \ge 1$.

## Source correspondence

Corresponds to `main.tex` (`\ref{doublestarsmain}` item `(ii)`,
line 161, and `\section{Planar Tur\'an number of $S_{2,3}$}`, lines 257–282).

## Formalization notes

None for the results formalized in this module. (Line 274/277 of `main.tex` writes
`N(u) \cap \{v \cup N(v)\}` in prose for the outgoing neighbors of `u` outside `{v} \cup N(v)`,
and item `(ii)` on line 277 assumes the negation of item `(i)` so that every `u \in N(v)` has
`d(u) \ge 3`; both are clear from the surrounding argument.)
-/

@[expose] public section

namespace Papers.arxiv_2110_10515

open SimpleGraph Finset

section LowerBound

/-- If `a₁ ≤ a₂` and `b₁ ≤ b₂`, then `doubleStar a₁ b₁` embeds as a subgraph of
`doubleStar a₂ b₂`. -/
theorem doubleStar_isContained_of_le {a₁ a₂ b₁ b₂ : ℕ} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    doubleStar a₁ b₁ ⊑ doubleStar a₂ b₂ := by
  let φ : Option (Fin a₁) ⊕ Option (Fin b₁) → Option (Fin a₂) ⊕ Option (Fin b₂)
    | .inl none => .inl none
    | .inl (some i) => .inl (some (Fin.castLE ha i))
    | .inr none => .inr none
    | .inr (some j) => .inr (some (Fin.castLE hb j))
  have hφ_inj : Function.Injective φ := by
    rintro ((_ | i) | (_ | j)) ((_ | i') | (_ | j')) h <;>
      simp only [φ, Sum.inl.injEq, Sum.inr.injEq, Option.some.injEq, reduceCtorEq] at h
    · rfl
    · simp only [Fin.ext_iff, Fin.val_castLE] at h
      exact congrArg (Sum.inl ∘ some) (Fin.ext h)
    · rfl
    · simp only [Fin.ext_iff, Fin.val_castLE] at h
      exact congrArg (Sum.inr ∘ some) (Fin.ext h)
  refine ⟨⟨⟨φ, fun {x y} hadj ↦ ?_⟩, hφ_inj⟩⟩
  rcases x with (_ | i) | (_ | j) <;> rcases y with (_ | i') | (_ | j') <;>
    simp only [φ, doubleStar_adj_inl_inl, doubleStar_adj_inr_inr,
      doubleStar_adj_inl_inr, doubleStar_adj_inr_inl] at hadj ⊢
  all_goals simp_all

/-- The double star `doubleStar 2 2` is contained in `doubleStar 2 3`. -/
theorem doubleStar_two_two_isContained_two_three : doubleStar 2 2 ⊑ doubleStar 2 3 :=
  doubleStar_isContained_of_le le_rfl (by omega)

/-- Every left-part vertex `Sum.inl i` of `completeBipartiteGraph (Fin 2) (Fin m)` has degree `m`.
-/
theorem degree_completeBipartiteGraph_fin2_inl (m : ℕ)
    [DecidableRel (completeBipartiteGraph (Fin 2) (Fin m)).Adj] (i : Fin 2) :
    (completeBipartiteGraph (Fin 2) (Fin m)).degree (.inl i) = m := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hset : (completeBipartiteGraph (Fin 2) (Fin m)).neighborFinset (.inl i) =
      Finset.univ.image Sum.inr := by
    ext (a | b) <;> simp
  rw [hset, Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_fin]

/-- Every right-part vertex `Sum.inr j` of `completeBipartiteGraph (Fin 2) (Fin m)` has degree
`2`. -/
theorem degree_completeBipartiteGraph_fin2_inr (m : ℕ)
    [DecidableRel (completeBipartiteGraph (Fin 2) (Fin m)).Adj] (j : Fin m) :
    (completeBipartiteGraph (Fin 2) (Fin m)).degree (.inr j) = 2 := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hset : (completeBipartiteGraph (Fin 2) (Fin m)).neighborFinset (.inr j) =
      Finset.univ.image Sum.inl := by
    ext (a | b) <;> simp
  rw [hset, Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_fin]

/-- The complete bipartite graph `completeBipartiteGraph (Fin 2) (Fin m)` has exactly `2 * m`
edges. -/
theorem card_edgeFinset_completeBipartiteGraph_fin2 (m : ℕ)
    [DecidableRel (completeBipartiteGraph (Fin 2) (Fin m)).Adj] :
    (completeBipartiteGraph (Fin 2) (Fin m)).edgeFinset.card = 2 * m := by
  have hsum := (completeBipartiteGraph (Fin 2) (Fin m)).sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_sum_type] at hsum
  simp only [degree_completeBipartiteGraph_fin2_inl, degree_completeBipartiteGraph_fin2_inr,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  omega

/-- For every `m`, `completeBipartiteGraph (Fin 2) (Fin m)` is `(doubleStar 2 2)`-free (every edge
has a right-part endpoint of degree `2`, whereas both centers of `doubleStar 2 2` have degree
`3`). -/
theorem free_doubleStar_two_two_completeBipartiteGraph_fin2 (m : ℕ) :
    (doubleStar 2 2).Free (completeBipartiteGraph (Fin 2) (Fin m)) := by
  classical
  intro hcopy
  obtain ⟨u, v, huv, hdu, hdv, -⟩ :=
    doubleStar_isContained_iff_exists_adj_degree_card_union.mp hcopy
  rcases u with i | j <;> rcases v with i' | j'
  · simp at huv
  · have hdeg := degree_completeBipartiteGraph_fin2_inr m j'
    omega
  · have hdeg := degree_completeBipartiteGraph_fin2_inr m j
    omega
  · simp at huv

/-- For every `m`, `completeBipartiteGraph (Fin 2) (Fin m)` is `(doubleStar 2 3)`-free since
`doubleStar 2 2 ⊑ doubleStar 2 3`. -/
theorem free_doubleStar_two_three_completeBipartiteGraph_fin2 (m : ℕ) :
    (doubleStar 2 3).Free (completeBipartiteGraph (Fin 2) (Fin m)) :=
  fun hcopy ↦ free_doubleStar_two_two_completeBipartiteGraph_fin2 m
    (doubleStar_two_two_isContained_two_three.trans hcopy)

/-- Lower bound for the planar Turán number of `doubleStar 2 3`: for every `n ≥ 1`,
`2 * n - 4 ≤ planarExtremalNumber n (doubleStar 2 3)` (witnessed by `K_{2, n - 2}` when
`n ≥ 2`, and trivial for `n = 1`). -/
theorem theorem_doublestarsmain_ii_lower {n : ℕ} (hn : 1 ≤ n) :
    2 * (n : ℝ) - 4 ≤ (planarExtremalNumber n (doubleStar 2 3) : ℝ) := by
  classical
  by_cases hn1 : n = 1
  · subst hn1
    have hnonneg : (0 : ℝ) ≤ (planarExtremalNumber 1 (doubleStar 2 3) : ℝ) := Nat.cast_nonneg _
    simp only [Nat.cast_one]
    linarith
  · have hn2 : 2 ≤ n := by omega
    refine real_le_planarExtremalNumber_of_exists
      (G := completeBipartiteGraph (Fin 2) (Fin (n - 2))) ?_
      (isTopologicallyPlanar_completeBipartiteGraph_fin2 (n - 2))
      (free_doubleStar_two_three_completeBipartiteGraph_fin2 (n - 2)) ?_
    · rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
      omega
    · rw [card_edgeFinset_completeBipartiteGraph_fin2]
      have hcast : ((2 * (n - 2) : ℕ) : ℝ) = 2 * (n : ℝ) - 4 := by
        have hn2' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
        rw [Nat.cast_mul, Nat.cast_sub hn2]
        push_cast
        ring
      linarith

end LowerBound

section UpperBound

/-- If every vertex in a finite simple graph `G` has degree at most `4`, then
`G.edgeFinset.card ≤ 2 * Fintype.card V`. -/
theorem card_edgeFinset_le_two_mul_of_forall_degree_le_four {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v : V, G.degree v ≤ 4) :
    G.edgeFinset.card ≤ 2 * Fintype.card V := by
  have hsum := G.sum_degrees_eq_twice_card_edges
  have hle : ∑ v : V, G.degree v ≤ ∑ _v : V, 4 :=
    Finset.sum_le_sum fun v _ ↦ hdeg v
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hle
  omega

/-- In a `(doubleStar 2 3)`-free finite graph, every neighbor `u` of a vertex `v` of degree at
least `6` has degree at most `2` (otherwise `v` and `u` form the backbone of `doubleStar 3 2`). -/
theorem degree_le_two_of_adj_of_six_le_degree {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hfree : (doubleStar 2 3).Free G)
    {v u : V} (hv : 6 ≤ G.degree v) (hvu : G.Adj v u) : G.degree u ≤ 2 := by
  classical
  by_contra hgt
  have hdu : 2 + 1 ≤ G.degree u := by omega
  have hdv : 3 + 1 ≤ G.degree v := by omega
  have hfree' : (doubleStar 3 2).Free G := doubleStar_free_comm.mp hfree
  have hunion := card_union_neighborFinset_le_of_doubleStar_free hfree' hvu hdv hdu
  have hsub : insert v (G.neighborFinset v) ⊆ G.neighborFinset v ∪ G.neighborFinset u := by
    intro w hw
    rcases Finset.mem_insert.mp hw with hwv_eq | hwv
    · rw [hwv_eq]
      exact Finset.mem_union_right _ ((G.mem_neighborFinset u v).mpr hvu.symm)
    · exact Finset.mem_union_left _ hwv
  have hcard : G.degree v + 1 ≤ (G.neighborFinset v ∪ G.neighborFinset u).card := by
    have hvnot : v ∉ G.neighborFinset v := fun h ↦
      G.loopless.irrefl v ((G.mem_neighborFinset v v).mp h)
    calc
      G.degree v + 1 = (G.neighborFinset v).card + 1 := by
        rw [G.card_neighborFinset_eq_degree]
      _ = (insert v (G.neighborFinset v)).card := (Finset.card_insert_of_notMem hvnot).symm
      _ ≤ (G.neighborFinset v ∪ G.neighborFinset u).card := Finset.card_le_card hsub
  omega

/-- In a `(doubleStar 2 3)`-free finite graph, if `v` has degree `5` and a neighbor `u ∈ N(v)`
has at least one outer edge leaving `{v} ∪ N(v)`, then `G.degree u = 2`. -/
theorem degree_eq_two_of_outerEdgeCount_pos_of_degree_eq_five {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hfree : (doubleStar 2 3).Free G)
    {v u : V} (hv : G.degree v = 5) (hvu : u ∈ G.neighborFinset v)
    (hout : 0 < outerEdgeCount G (insert v (G.neighborFinset v)) u) :
    G.degree u = 2 := by
  let H : Finset V := insert v (G.neighborFinset v)
  rw [outerEdgeCount_def] at hout
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hout
  rcases Finset.mem_sdiff.mp hw with ⟨hwu, hwH⟩
  have hvw_ne : w ≠ v := fun h ↦ hwH (by subst h; exact Finset.mem_insert_self _ _)
  have hwv_not : w ∉ G.neighborFinset v := fun h ↦ hwH (Finset.mem_insert_of_mem h)
  have hv_not : v ∉ G.neighborFinset v := fun h ↦
    G.loopless.irrefl v ((G.mem_neighborFinset v v).mp h)
  have hvu_adj : G.Adj v u := (G.mem_neighborFinset v u).mp hvu
  have hdu_ge : 2 ≤ G.degree u := by
    have hsub : {v, w} ⊆ G.neighborFinset u := by
      intro x hx
      rcases Finset.mem_insert.mp hx with hxv | hx'
      · rw [hxv]
        exact (G.mem_neighborFinset u v).mpr hvu_adj.symm
      · rw [Finset.mem_singleton.mp hx']
        exact hwu
    rw [← G.card_neighborFinset_eq_degree]
    calc
      2 = ({v, w} : Finset V).card := (Finset.card_pair hvw_ne.symm).symm
      _ ≤ (G.neighborFinset u).card := Finset.card_le_card hsub
  have hdu_le : G.degree u ≤ 2 := by
    by_contra hgt
    have hdu : 2 + 1 ≤ G.degree u := by omega
    have hdv : 3 + 1 ≤ G.degree v := by omega
    have hfree' : (doubleStar 3 2).Free G := doubleStar_free_comm.mp hfree
    have hunion := card_union_neighborFinset_le_of_doubleStar_free hfree' hvu_adj hdv hdu
    have hsub : insert w (insert v (G.neighborFinset v)) ⊆
        G.neighborFinset v ∪ G.neighborFinset u := by
      intro x hx
      rcases Finset.mem_insert.mp hx with hxw | hx'
      · rw [hxw]
        exact Finset.mem_union_right _ hwu
      · rcases Finset.mem_insert.mp hx' with hxv | hxv
        · rw [hxv]
          exact Finset.mem_union_right _ ((G.mem_neighborFinset u v).mpr hvu_adj.symm)
        · exact Finset.mem_union_left _ hxv
    have hcard : 7 ≤ (G.neighborFinset v ∪ G.neighborFinset u).card := by
      calc
        7 = (G.neighborFinset v).card + 1 + 1 := by
          rw [G.card_neighborFinset_eq_degree, hv]
        _ = (insert v (G.neighborFinset v)).card + 1 := by
          rw [Finset.card_insert_of_notMem hv_not]
        _ = (insert w (insert v (G.neighborFinset v))).card :=
          (Finset.card_insert_of_notMem hwH).symm
        _ ≤ (G.neighborFinset v ∪ G.neighborFinset u).card := Finset.card_le_card hsub
    omega
  omega

private lemma theorem_2_3_upper_aux :
    ∀ (n : ℕ) {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = n → G.IsTopologicallyPlanar → (doubleStar 2 3).Free G →
      G.edgeFinset.card ≤ 2 * n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ G _ hcard hpl hfree
    classical
    by_cases hcase1 : ∃ v : V, 6 ≤ G.degree v
    · obtain ⟨v, hv⟩ := hcase1
      have hne : (G.neighborFinset v).Nonempty := by
        rw [← Finset.card_pos, G.card_neighborFinset_eq_degree]
        omega
      obtain ⟨u, hu⟩ := hne
      have hdu : G.degree u ≤ 2 :=
        degree_le_two_of_adj_of_six_le_degree hfree hv ((G.mem_neighborFinset v u).mp hu)
      let S : Finset V := ({u}ᶜ : Finset V)
      have hcardS : Fintype.card ↥(S : Set V) = n - 1 := by
        rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_coe_finset,
          Finset.card_compl, Finset.card_singleton, hcard]
      have hpos : 0 < n := by
        rw [← hcard]
        exact Fintype.card_pos_iff.mpr ⟨u⟩
      have hIH := ih (n - 1) (by omega) (G.induce (S : Set V)) hcardS
        (hpl.induce (S : Set V)) (free_induce hfree (S : Set V))
      have hdel := card_edgeFinset_erase_vertex G u
      change G.edgeFinset.card = (G.induce (S : Set V)).edgeFinset.card + G.degree u at hdel
      omega
    · push Not at hcase1
      by_cases hcase2 : ∃ v : V, G.degree v = 5
      · obtain ⟨v, hv⟩ := hcase2
        by_cases hdeg2 : ∃ u ∈ G.neighborFinset v, G.degree u ≤ 2
        · obtain ⟨u, _, hdu⟩ := hdeg2
          let S : Finset V := ({u}ᶜ : Finset V)
          have hcardS : Fintype.card ↥(S : Set V) = n - 1 := by
            rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_coe_finset,
              Finset.card_compl, Finset.card_singleton, hcard]
          have hpos : 0 < n := by
            rw [← hcard]
            exact Fintype.card_pos_iff.mpr ⟨u⟩
          have hIH := ih (n - 1) (by omega) (G.induce (S : Set V)) hcardS
            (hpl.induce (S : Set V)) (free_induce hfree (S : Set V))
          have hdel := card_edgeFinset_erase_vertex G u
          change G.edgeFinset.card = (G.induce (S : Set V)).edgeFinset.card + G.degree u at hdel
          omega
        · push Not at hdeg2
          let H : Finset V := insert v (G.neighborFinset v)
          have hv_not : v ∉ G.neighborFinset v := fun h ↦
            G.loopless.irrefl v ((G.mem_neighborFinset v v).mp h)
          have hHcard : H.card = 6 := by
            rw [Finset.card_insert_of_notMem hv_not, G.card_neighborFinset_eq_degree, hv]
          have hn6 : 6 ≤ n := by
            rw [← hcard, ← hHcard]
            exact Finset.card_le_univ H
          have hout_zero : ∀ x ∈ H, outerEdgeCount G H x = 0 := by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hxv
            · rw [outerEdgeCount_def, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
              exact Finset.subset_insert _ _
            · by_contra hpos
              have hdx := degree_eq_two_of_outerEdgeCount_pos_of_degree_eq_five
                hfree hv hxv (Nat.pos_of_ne_zero hpos)
              have := hdeg2 x hxv
              omega
          have hH_edges : (G.induce (H : Set V)).edgeFinset.card ≤ 12 := by
            have hcardH : Fintype.card ↥(H : Set V) = 6 := by
              rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_coe_finset, hHcard]
            have hle := card_edgeFinset_le_three_mul_sub_six
              (hpl.induce (H : Set V)) (by rw [hcardH]; omega)
            rw [hcardH] at hle
            omega
          let S : Finset V := (Hᶜ : Finset V)
          have hcardS : Fintype.card ↥(S : Set V) = n - 6 := by
            rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_coe_finset,
              Finset.card_compl, hHcard, hcard]
          have hIH := ih (n - 6) (by omega) (G.induce (S : Set V)) hcardS
            (hpl.induce (S : Set V)) (free_induce hfree (S : Set V))
          have hpart := card_edgeFinset_eq_induce_add_sum_outer G H
          have hsum0 : ∑ x ∈ H, outerEdgeCount G H x = 0 :=
            Finset.sum_eq_zero hout_zero
          change G.edgeFinset.card =
            (G.induce (S : Set V)).edgeFinset.card +
              (G.induce (H : Set V)).edgeFinset.card + ∑ x ∈ H, outerEdgeCount G H x at hpart
          omega
      · push Not at hcase2
        have hdeg4 : ∀ v : V, G.degree v ≤ 4 := fun v ↦ by
          have h5 := hcase1 v
          have hne := hcase2 v
          omega
        rw [← hcard]
        exact card_edgeFinset_le_two_mul_of_forall_degree_le_four G hdeg4

/-- Every `(doubleStar 2 3)`-free topologically planar finite simple graph `G` satisfies
`G.edgeFinset.card ≤ 2 * Fintype.card V`. -/
theorem theorem_2_3_upper_graph {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hpl : G.IsTopologicallyPlanar) (hfree : (doubleStar 2 3).Free G) :
    G.edgeFinset.card ≤ 2 * Fintype.card V :=
  theorem_2_3_upper_aux (Fintype.card V) G rfl hpl hfree

/-- Upper bound for the planar Turán number of `doubleStar 2 3`: for every `n`,
`planarExtremalNumber n (doubleStar 2 3) ≤ 2 * n`. -/
theorem theorem_doublestarsmain_ii_upper (n : ℕ) :
    (planarExtremalNumber n (doubleStar 2 3) : ℝ) ≤ 2 * (n : ℝ) := by
  refine planarExtremalNumber_doubleStar_le_real fun G _ hpl hfree ↦ ?_
  have hle : G.edgeFinset.card ≤ 2 * n := by
    simpa only [Fintype.card_fin] using theorem_2_3_upper_graph G hpl hfree
  exact_mod_cast hle

/-- Planar Turán bounds for `doubleStar 2 3`: for every `n ≥ 1`,
`2 * n - 4 ≤ planarExtremalNumber n (doubleStar 2 3) ≤ 2 * n`. -/
theorem theorem_doublestarsmain_ii {n : ℕ} (hn : 1 ≤ n) :
    2 * (n : ℝ) - 4 ≤ (planarExtremalNumber n (doubleStar 2 3) : ℝ) ∧
      (planarExtremalNumber n (doubleStar 2 3) : ℝ) ≤ 2 * (n : ℝ) :=
  ⟨theorem_doublestarsmain_ii_lower hn, theorem_doublestarsmain_ii_upper n⟩

end UpperBound

end Papers.arxiv_2110_10515
