module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jesse Geneson, Eunjeong Yi, "The distance-k
   dimension of graphs", arXiv:2106.08303v2, https://arxiv.org/abs/2106.08303. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import PaperLib.Combinatorics.SimpleGraph.DistanceKMetric
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Papers.arxiv_2106_08303.EdgeDeletion
public import Papers.arxiv_2106_08303.EdgeDeletionExamples

import Mathlib.Tactic.FinCases

/-!
# Unbounded Edge-Deletion Difference Construction (Figure 4)

Formalization of Figure 4, Theorem 6.10 (`main.tex`, lines 858--860),
and Theorem 6.5(b) in Section 6 of Jesse
Geneson and Eunjeong Yi, *"The distance-$k$ dimension of graphs"* (`arXiv:2106.08303v2`,
`main.tex`, lines 759--764 and 855--925):

* **Figure 4 graph (`fig4Graph`)**: exact distance formulas before and after deleting `e = s(u, v)`,
  giving `dim_k(G - e) = a + 1` (`distKDim_fig4Graph_del_edge`) and `dim_k(G) = 2 * a`
  (`distKDim_fig4Graph`) for `a ≥ 2` and `k ≥ 2`.
* **Theorem 6.10 (`main.tex`, lines 858--860)**: `thm_6_10`, showing `dim_k(G) - dim_k(G - e)` can
  be arbitrarily large for every `k ≥ 2`.
* **Theorem 6.5(b)**: `dim_edge_deletion_diff_unbounded`, showing
  `dim(G) - dim(G - e)` can be arbitrarily large.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2106_08303

open SimpleGraph Finset

/-! ### Figure 4, Theorem 6.10, and Theorem 6.5(b) -/

section FigureFour

/-- Vertex type of the graph in Figure 4: adjacent endpoints `u, v` of
the distinguished edge `e = s(u, v)`, together with `a` five-vertex gadgets `(x_i, y_i, z_i,
z'_i, t_i)`. -/
inductive Fig4Vert (a : ℕ) : Type
  | u | v
  | x (i : Fin a)
  | y (i : Fin a)
  | z (i : Fin a)
  | z' (i : Fin a)
  | t (i : Fin a)
deriving DecidableEq

instance instNonemptyFig4Vert (a : ℕ) : Nonempty (Fig4Vert a) := ⟨.u⟩

/-- Equivalence between `Fig4Vert a` and `Unit ⊕ Unit ⊕ (Fin a × Fin 5)`. -/
def fig4VertEquiv (a : ℕ) : Fig4Vert a ≃ Unit ⊕ Unit ⊕ (Fin a × Fin 5) where
  toFun
    | .u => .inl ()
    | .v => .inr (.inl ())
    | .x i => .inr (.inr (i, 0))
    | .y i => .inr (.inr (i, 1))
    | .z i => .inr (.inr (i, 2))
    | .z' i => .inr (.inr (i, 3))
    | .t i => .inr (.inr (i, 4))
  invFun
    | .inl () => .u
    | .inr (.inl ()) => .v
    | .inr (.inr (i, ⟨0, _⟩)) => .x i
    | .inr (.inr (i, ⟨1, _⟩)) => .y i
    | .inr (.inr (i, ⟨2, _⟩)) => .z i
    | .inr (.inr (i, ⟨3, _⟩)) => .z' i
    | .inr (.inr (i, ⟨4, _⟩)) => .t i
  left_inv p := by cases p <;> rfl
  right_inv p := by
    rcases p with ⟨⟩ | ⟨⟩ | ⟨i, ⟨k, hk⟩⟩
    · rfl
    · rfl
    · interval_cases k <;> rfl

instance instFintypeFig4Vert (a : ℕ) : Fintype (Fig4Vert a) :=
  Fintype.ofEquiv _ (fig4VertEquiv a).symm

/-- The graph `G` from Figure 4: `u ~ v`, `u ~ z_i`, `u ~ z'_i`,
`z_i ~ x_i, y_i`, `z'_i ~ x_i, y_i, t_i`, and `t_i ~ v`. -/
def fig4Graph (a : ℕ) : SimpleGraph (Fig4Vert a) where
  Adj p q := match p, q with
    | .u, .v | .v, .u => True
    | .u, .z _ | .z _, .u | .u, .z' _ | .z' _, .u => True
    | .v, .t _ | .t _, .v => True
    | .z i, .x j | .x j, .z i => i = j
    | .z i, .y j | .y j, .z i => i = j
    | .z' i, .x j | .x j, .z' i => i = j
    | .z' i, .y j | .y j, .z' i => i = j
    | .z' i, .t j | .t j, .z' i => i = j
    | _, _ => False
  symm.symm p q := by cases p <;> cases q <;> simp [eq_comm]
  loopless.irrefl p := by cases p <;> simp

private def fig4DelDist {a : ℕ} (p q : Fig4Vert a) : ℕ :=
  if p = q then 0
  else match p, q with
    | .u, .v | .v, .u => 3
    | .u, .z _ | .z _, .u | .u, .z' _ | .z' _, .u => 1
    | .u, .x _ | .x _, .u | .u, .y _ | .y _, .u | .u, .t _ | .t _, .u => 2
    | .v, .t _ | .t _, .v => 1
    | .v, .z' _ | .z' _, .v => 2
    | .v, .z _ | .z _, .v => 4
    | .v, .x _ | .x _, .v | .v, .y _ | .y _, .v => 3
    | .x i, .x j | .x i, .y j | .y i, .x j | .y i, .y j => if i = j then 2 else 4
    | .x i, .z j | .z j, .x i | .y i, .z j | .z j, .y i => if i = j then 1 else 3
    | .x i, .z' j | .z' j, .x i | .y i, .z' j | .z' j, .y i => if i = j then 1 else 3
    | .x i, .t j | .t j, .x i | .y i, .t j | .t j, .y i => if i = j then 2 else 4
    | .z _, .z _ | .z _, .z' _ | .z' _, .z _ | .z' _, .z' _ => 2
    | .z _, .t _ | .t _, .z _ => 3
    | .z' i, .t j | .t j, .z' i => if i = j then 1 else 3
    | .t _, .t _ => 2
    | _, _ => 0

private lemma fig4Graph_del_adj_iff {a : ℕ} (p q : Fig4Vert a) :
    ((fig4Graph a).deleteEdges {s(.u, .v)}).Adj p q ↔
      match p, q with
      | .u, .z _ | .z _, .u | .u, .z' _ | .z' _, .u => True
      | .v, .t _ | .t _, .v => True
      | .z i, .x j | .x j, .z i => i = j
      | .z i, .y j | .y j, .z i => i = j
      | .z' i, .x j | .x j, .z' i => i = j
      | .z' i, .y j | .y j, .z' i => i = j
      | .z' i, .t j | .t j, .z' i => i = j
      | _, _ => False := by
  dsimp [fig4Graph]
  rw [deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
  cases p <;> cases q <;> simp

private lemma fig4Graph_del_connected {a : ℕ} (ha : 1 ≤ a) :
    ((fig4Graph a).deleteEdges {s(.u, .v)}).Connected := by
  let H := (fig4Graph a).deleteEdges {s(.u, .v)}
  have hadj := @fig4Graph_del_adj_iff a
  let i₀ : Fin a := ⟨0, ha⟩
  have hu : ∀ p : Fig4Vert a, H.Reachable .u p := by
    intro p
    cases p with
    | u => exact Reachable.refl _
    | v => exact ((((hadj .u (.z' i₀)).mpr trivial).reachable.trans
        ((hadj (.z' i₀) (.t i₀)).mpr rfl).reachable).trans
        ((hadj (.t i₀) .v).mpr trivial).reachable)
    | x i => exact (((hadj .u (.z i)).mpr trivial).reachable.trans
        ((hadj (.z i) (.x i)).mpr rfl).reachable)
    | y i => exact (((hadj .u (.z i)).mpr trivial).reachable.trans
        ((hadj (.z i) (.y i)).mpr rfl).reachable)
    | z i => exact ((hadj .u (.z i)).mpr trivial).reachable
    | z' i => exact ((hadj .u (.z' i)).mpr trivial).reachable
    | t i => exact (((hadj .u (.z' i)).mpr trivial).reachable.trans
        ((hadj (.z' i) (.t i)).mpr rfl).reachable)
  exact ⟨fun p q ↦ (hu p).symm.trans (hu q)⟩

private lemma fig4Graph_del_dist_eq {a : ℕ} (ha : 1 ≤ a) (p q : Fig4Vert a) :
    ((fig4Graph a).deleteEdges {s(.u, .v)}).dist p q = fig4DelDist p q := by
  let H := (fig4Graph a).deleteEdges {s(.u, .v)}
  have hadj_iff := @fig4Graph_del_adj_iff a
  have hconn : H.Connected := fig4Graph_del_connected ha
  have h1 : ∀ {p q}, H.Adj p q → H.dist p q ≤ 1 := fun h ↦ (dist_eq_one_iff_adj.mpr h).le
  have h2 : ∀ {p r q}, H.Adj p r → H.Adj r q → H.dist p q ≤ 2 := fun h1' h2' ↦
    hconn.dist_triangle.trans (add_le_add (h1 h1') (h1 h2'))
  have h3 : ∀ {p r₁ r₂ q}, H.Adj p r₁ → H.Adj r₁ r₂ → H.Adj r₂ q → H.dist p q ≤ 3 :=
    fun a1 a2 a3 ↦ hconn.dist_triangle.trans (add_le_add (h2 a1 a2) (h1 a3))
  have h4 : ∀ {p r₁ r₂ r₃ q},
      H.Adj p r₁ → H.Adj r₁ r₂ → H.Adj r₂ r₃ → H.Adj r₃ q → H.dist p q ≤ 4 :=
    fun a1 a2 a3 a4 ↦ hconn.dist_triangle.trans (add_le_add (h3 a1 a2 a3) (h1 a4))
  let i₀ : Fin a := ⟨0, ha⟩
  refine le_antisymm ?_ ?_
  · change H.dist p q ≤ fig4DelDist p q
    by_cases hpq : p = q
    · subst hpq; simp [fig4DelDist]
    cases p <;> cases q
    all_goals try exact absurd rfl hpq
    all_goals simp only [fig4DelDist, hpq, ↓reduceIte]
    all_goals try (split_ifs with hi; subst hi)
    all_goals first
      | exact h1 ((hadj_iff _ _).mpr trivial) | exact h1 ((hadj_iff _ _).mpr rfl)
      | exact h2 ((hadj_iff _ .u).mpr trivial) ((hadj_iff .u _).mpr trivial)
      | exact h2 ((hadj_iff _ .v).mpr trivial) ((hadj_iff .v _).mpr trivial)
      | exact h2 ((hadj_iff _ (.z _)).mpr trivial) ((hadj_iff (.z _) _).mpr rfl)
      | exact h2 ((hadj_iff _ (.z _)).mpr rfl) ((hadj_iff (.z _) _).mpr trivial)
      | exact h2 ((hadj_iff _ (.z _)).mpr rfl) ((hadj_iff (.z _) _).mpr rfl)
      | exact h2 ((hadj_iff _ (.z' _)).mpr trivial) ((hadj_iff (.z' _) _).mpr rfl)
      | exact h2 ((hadj_iff _ (.z' _)).mpr rfl) ((hadj_iff (.z' _) _).mpr trivial)
      | exact h2 ((hadj_iff _ (.z' _)).mpr rfl) ((hadj_iff (.z' _) _).mpr rfl)
      | exact h2 ((hadj_iff _ (.t _)).mpr trivial) ((hadj_iff (.t _) _).mpr rfl)
      | exact h2 ((hadj_iff _ (.t _)).mpr rfl) ((hadj_iff (.t _) _).mpr trivial)
      | exact h3 ((hadj_iff _ .u).mpr trivial) ((hadj_iff .u (.z _)).mpr trivial)
          ((hadj_iff (.z _) _).mpr rfl)
      | exact h3 ((hadj_iff _ .u).mpr trivial) ((hadj_iff .u (.z' _)).mpr trivial)
          ((hadj_iff (.z' _) _).mpr rfl)
      | exact h3 ((hadj_iff _ (.z _)).mpr rfl) ((hadj_iff (.z _) .u).mpr trivial)
          ((hadj_iff .u _).mpr trivial)
      | exact h3 ((hadj_iff _ (.z' _)).mpr rfl) ((hadj_iff (.z' _) .u).mpr trivial)
          ((hadj_iff .u _).mpr trivial)
      | exact h3 ((hadj_iff _ (.z' _)).mpr rfl) ((hadj_iff (.z' _) (.t _)).mpr rfl)
          ((hadj_iff (.t _) _).mpr trivial)
      | exact h3 ((hadj_iff _ (.t _)).mpr trivial) ((hadj_iff (.t _) (.z' _)).mpr rfl)
          ((hadj_iff (.z' _) _).mpr rfl)
      | exact h3 ((hadj_iff .u (.z' i₀)).mpr trivial) ((hadj_iff (.z' i₀) (.t i₀)).mpr rfl)
          ((hadj_iff (.t i₀) .v).mpr trivial)
      | exact h3 ((hadj_iff .v (.t i₀)).mpr trivial) ((hadj_iff (.t i₀) (.z' i₀)).mpr rfl)
          ((hadj_iff (.z' i₀) .u).mpr trivial)
      | exact h4 ((hadj_iff _ (.z _)).mpr rfl) ((hadj_iff (.z _) .u).mpr trivial)
          ((hadj_iff .u (.z _)).mpr trivial) ((hadj_iff (.z _) _).mpr rfl)
      | exact h4 ((hadj_iff _ (.z' _)).mpr rfl) ((hadj_iff (.z' _) .u).mpr trivial)
          ((hadj_iff .u (.z' _)).mpr trivial) ((hadj_iff (.z' _) _).mpr rfl)
      | exact h4 ((hadj_iff .v (.t i₀)).mpr trivial) ((hadj_iff (.t i₀) (.z' i₀)).mpr rfl)
          ((hadj_iff (.z' i₀) .u).mpr trivial) ((hadj_iff .u (.z _)).mpr trivial)
      | exact h4 ((hadj_iff (.z _) .u).mpr trivial) ((hadj_iff .u (.z' i₀)).mpr trivial)
          ((hadj_iff (.z' i₀) (.t i₀)).mpr rfl) ((hadj_iff (.t i₀) .v).mpr trivial)
  · suffices ∀ k (w : H.Walk p q), w.length = k → fig4DelDist p q ≤ w.length by
      obtain ⟨w, hw⟩ := (hconn p q).exists_walk_length_eq_dist
      simpa [hw] using this w.length w rfl
    intro n
    induction n generalizing p with
    | zero => intro w hw; cases w with | nil => simp [fig4DelDist] | cons _ _ => simp at hw
    | succ m ih =>
      intro w hw
      cases w with
      | nil => simp at hw
      | @cons _ p₂ _ hp12 r =>
        rw [Walk.length_cons] at hw ⊢
        have ihq := ih (p := p₂) r (by omega)
        rw [hadj_iff] at hp12
        cases p <;> cases p₂
        all_goals try contradiction
        all_goals (
          try subst hp12
          cases q <;>
            simp only [fig4DelDist, reduceCtorEq, Fig4Vert.x.injEq, Fig4Vert.y.injEq,
              Fig4Vert.z.injEq, Fig4Vert.z'.injEq, Fig4Vert.t.injEq, ↓reduceIte] at ihq ⊢ <;>
            (try split_ifs at ihq ⊢) <;> omega)

private lemma fig4Graph_dist_eq {a : ℕ} (ha : 1 ≤ a) (p q : Fig4Vert a) :
    (fig4Graph a).dist p q =
      min (fig4DelDist p q)
        (min (fig4DelDist p .u + 1 + fig4DelDist .v q)
          (fig4DelDist p .v + 1 + fig4DelDist .u q)) := by
  have hadj0 : (fig4Graph a).Adj .u .v := trivial
  rw [dist_eq_min_deleteEdges (fig4Graph a) hadj0 (fig4Graph_del_connected ha) p q]
  simp only [fig4Graph_del_dist_eq ha]

private lemma fig4Graph_dist_x {a : ℕ} (ha : 1 ≤ a) (i : Fin a) (q : Fig4Vert a) :
    (fig4Graph a).dist (.x i) q =
      match q with
      | .z j => if i = j then 1 else 3
      | .z' j => if i = j then 1 else 3
      | .u => 2
      | .v => 3
      | .x j => if i = j then 0 else 4
      | .y j => if i = j then 2 else 4
      | .t j => if i = j then 2 else 4 := by
  rw [fig4Graph_dist_eq ha]
  cases q <;>
    simp only [fig4DelDist, reduceCtorEq, Fig4Vert.x.injEq, ↓reduceIte, Nat.min_def] <;>
    split_ifs <;> simp_all

private lemma fig4Graph_dist_z {a : ℕ} (ha : 1 ≤ a) (i : Fin a) (q : Fig4Vert a) :
    (fig4Graph a).dist (.z i) q =
      match q with
      | .u => 1
      | .v => 2
      | .x j => if i = j then 1 else 3
      | .y j => if i = j then 1 else 3
      | .z j => if i = j then 0 else 2
      | .z' _ => 2
      | .t _ => 3 := by
  rw [fig4Graph_dist_eq ha]
  cases q <;>
    simp only [fig4DelDist, reduceCtorEq, Fig4Vert.z.injEq, ↓reduceIte, Nat.min_def] <;>
    split_ifs <;> simp_all [eq_comm]

private lemma fig4_dist_min_eq_iff {d1 d2 k : ℕ} (hk : 2 ≤ k) :
    min d1 (k + 1) = min d2 (k + 1) ↔
      d1 = d2 ∨ (3 ≤ d1 ∧ 3 ≤ d2 ∧ k + 1 ≤ d1 ∧ k + 1 ≤ d2) := by
  simp only [Nat.min_def]; split_ifs <;> omega

/-- For `2 ≤ a` and `2 ≤ k`, `((fig4Graph a).deleteEdges {s(.u, .v)}).distKDim k = a + 1`. -/
theorem distKDim_fig4Graph_del_edge {a k : ℕ} (ha : 2 ≤ a) (hk : 2 ≤ k) :
    ((fig4Graph a).deleteEdges {s(.u, .v)}).distKDim k = a + 1 := by
  let H := (fig4Graph a).deleteEdges {s(.u, .v)}
  have hconn : H.Connected := fig4Graph_del_connected (by omega : 1 ≤ a)
  have hdistH : ∀ p q : Fig4Vert a, H.dist p q = fig4DelDist p q :=
    fig4Graph_del_dist_eq (by omega : 1 ≤ a)
  refine le_antisymm ?_ ?_
  · let S : Finset (Fig4Vert a) := insert .v (Finset.univ.image Fig4Vert.x)
    have hgen : H.IsDistKResolvingSet k (S : Set (Fig4Vert a)) := by
      rw [hconn.isDistKResolvingSet_iff_dist]
      intro p q hpq
      by_contra hall
      push Not at hall
      have hv : min (H.dist .v p) (k + 1) = min (H.dist .v q) (k + 1) :=
        hall .v (Finset.mem_coe.mpr (by simp [S]))
      have hx : ∀ i : Fin a, min (H.dist (.x i) p) (k + 1) = min (H.dist (.x i) q) (k + 1) :=
        fun i ↦ hall (.x i) (Finset.mem_coe.mpr (Finset.mem_insert_of_mem
          (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)))
      simp only [hdistH, fig4DelDist] at hv
      cases p <;> cases q <;> simp only [reduceCtorEq, ↓reduceIte] at hv
      all_goals try exact hpq rfl
      all_goals try {
        rw [fig4_dist_min_eq_iff hk] at hv
        rcases hv with hv | hv; all_goals omega }
      all_goals try {
        rename_i i j; by_cases hij : i = j
        · subst j
          first
          | exact hpq rfl
          | (have h1 := hx i
             simp only [hdistH, fig4DelDist, reduceCtorEq, ↓reduceIte] at h1
             rw [fig4_dist_min_eq_iff hk] at h1; rcases h1 with h1 | h1; all_goals omega)
        · have h1 := hx i; have h2 := hx j
          simp only [hdistH, fig4DelDist, reduceCtorEq, ↓reduceIte, hij, Fig4Vert.x.injEq] at h1 h2
          rw [fig4_dist_min_eq_iff hk] at h1
          rw [fig4_dist_min_eq_iff hk] at h2
          rcases h1 with h1 | h1; all_goals rcases h2 with h2 | h2; all_goals omega }
      all_goals {
        rename_i i
        let i' : Fin a := ⟨if i.1 = 0 then 1 else 0, by split_ifs <;> omega⟩
        have hi' : i' ≠ i := by simp only [ne_eq, Fin.ext_iff]; dsimp only [i']; split_ifs <;> omega
        have h1 := hx i; have h2 := hx i'
        simp only [hdistH, fig4DelDist, reduceCtorEq, ↓reduceIte, hi', Fig4Vert.x.injEq] at h1 h2
        first
        | (rw [fig4_dist_min_eq_iff hk] at h1; rcases h1 with h1 | h1; all_goals omega)
        | (rw [fig4_dist_min_eq_iff hk] at h2; rcases h2 with h2 | h2; all_goals omega) }
    calc H.distKDim k ≤ S.card := distKDim_le_of_isDistKResolvingSet hgen
      _ ≤ (Finset.univ.image Fig4Vert.x).card + 1 := Finset.card_insert_le _ _
      _ ≤ a + 1 := by have := Finset.card_image_le (s := (Finset.univ : Finset (Fin a)))
                        (f := Fig4Vert.x); simp at this; omega
  · obtain ⟨S, hcard, hS⟩ := H.exists_finset_card_eq_distKDim k
    rw [← hcard]
    let P : Fin a → Finset (Fig4Vert a) := fun i ↦ {.x i, .y i}
    have hdisj : Pairwise (Function.onFun Disjoint fun i ↦ S ∩ P i) := by
      intro i₁ i₂ hne; simp only [Function.onFun]; rw [Finset.disjoint_left]; intro p h1 h2
      have hp1 := (Finset.mem_inter.mp h1).2; have hp2 := (Finset.mem_inter.mp h2).2
      simp only [P, Finset.mem_insert, Finset.mem_singleton] at hp1 hp2
      rcases hp1 with rfl | rfl <;> rcases hp2 with h | h <;> cases h <;> exact hne rfl
    have hnonempty : ∀ i : Fin a, 1 ≤ (S ∩ P i).card := by
      intro i
      have htwin : H.IsTwin (.x i) (.y i) := by
        rw [isTwin_iff_forall_adj_of_ne]
        refine ⟨by simp, fun p _ _ ↦ ?_⟩
        dsimp [H, fig4Graph]
        rw [deleteEdges_adj, deleteEdges_adj, Set.mem_singleton_iff, Set.mem_singleton_iff,
          Sym2.eq_iff, Sym2.eq_iff]
        cases p <;> simp
      rcases htwin.exists_mem_of_isDistKResolvingSet hS with hx | hy
      · exact Finset.card_pos.mpr ⟨.x i, Finset.mem_inter.mpr ⟨hx, by simp [P]⟩⟩
      · exact Finset.card_pos.mpr ⟨.y i, Finset.mem_inter.mpr ⟨hy, by simp [P]⟩⟩
    have hbiUnion_sub : Finset.univ.biUnion (fun i ↦ S ∩ P i) ⊆ S := by
      intro p hp; rcases Finset.mem_biUnion.mp hp with ⟨i, _, hi⟩; exact (Finset.mem_inter.mp hi).1
    have hsum_le : ∑ i : Fin a, (S ∩ P i).card ≤ S.card := by
      rw [← Finset.card_biUnion (fun i _ j _ hij ↦ hdisj hij)]
      exact Finset.card_le_card hbiUnion_sub
    by_cases hsub : S ⊆ Finset.univ.biUnion P
    · exfalso
      let i₀ : Fin a := ⟨0, by omega⟩
      obtain ⟨s, hsS, hdiff⟩ := (hconn.isDistKResolvingSet_iff_dist k S).mp hS
        (show (.z i₀ : Fig4Vert a) ≠ .z' i₀ by simp)
      rcases Finset.mem_biUnion.mp (hsub (Finset.mem_coe.mp hsS)) with ⟨i, _, hsPi⟩
      simp only [P, Finset.mem_insert, Finset.mem_singleton] at hsPi
      apply hdiff
      rcases hsPi with rfl | rfl <;> (rw [hdistH, hdistH]; simp [fig4DelDist])
    · obtain ⟨w, hwS, hwNot⟩ := Finset.not_subset.mp hsub
      have hdisj_w : Disjoint {w} (Finset.univ.biUnion (fun i ↦ S ∩ P i)) := by
        rw [Finset.disjoint_singleton_left]; intro hw
        rcases Finset.mem_biUnion.mp hw with ⟨i, _, hi⟩
        exact hwNot (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, (Finset.mem_inter.mp hi).2⟩)
      have hcard2 := Finset.card_le_card (Finset.insert_subset hwS hbiUnion_sub)
      rw [Finset.card_insert_of_notMem (Finset.disjoint_singleton_left.mp hdisj_w),
        Finset.card_biUnion (fun i _ j _ hij ↦ hdisj hij)] at hcard2
      have hsum : a ≤ ∑ i : Fin a, (S ∩ P i).card := by
        calc a = ∑ _i : Fin a, 1 := by simp
          _ ≤ ∑ i : Fin a, (S ∩ P i).card := Finset.sum_le_sum fun i _ ↦ hnonempty i
      omega

/-- For `2 ≤ a` and `2 ≤ k`, `(fig4Graph a).distKDim k = 2 * a`. -/
theorem distKDim_fig4Graph {a k : ℕ} (ha : 2 ≤ a) (hk : 2 ≤ k) :
    (fig4Graph a).distKDim k = 2 * a := by
  let G := fig4Graph a
  have hconn : G.Connected :=
    (fig4Graph_del_connected (by omega : 1 ≤ a)).mono (deleteEdges_le _)
  refine le_antisymm ?_ ?_
  · let S : Finset (Fig4Vert a) :=
      Finset.univ.image Fig4Vert.x ∪ Finset.univ.image Fig4Vert.z
    have hgen : G.IsDistKResolvingSet k (S : Set (Fig4Vert a)) := by
      rw [hconn.isDistKResolvingSet_iff_dist]
      intro p q hpq
      by_contra hall
      push Not at hall
      have hx : ∀ i : Fin a, min (G.dist (.x i) p) (k + 1) = min (G.dist (.x i) q) (k + 1) :=
        fun i ↦ hall (.x i) (Finset.mem_coe.mpr (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)))
      have hz : ∀ i : Fin a, min (G.dist (.z i) p) (k + 1) = min (G.dist (.z i) q) (k + 1) :=
        fun i ↦ hall (.z i) (Finset.mem_coe.mpr (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)))
      simp only [G] at hx hz
      have hdx := fig4Graph_dist_x (by omega : 1 ≤ a)
      have hdz := fig4Graph_dist_z (by omega : 1 ≤ a)
      cases p <;> cases q
      all_goals try exact hpq rfl
      all_goals try {
        have h := hx ⟨0, by omega⟩; rw [hdx, hdx] at h; dsimp only at h
        try split_ifs at h with h0
        rw [fig4_dist_min_eq_iff hk] at h; rcases h with h | h; all_goals omega }
      all_goals try {
        rename_i i j; by_cases hij : i = j
        · subst j
          first
          | exact hpq rfl
          | (have h1 := hx i; have h2 := hz i; rw [hdx, hdx] at h1; rw [hdz, hdz] at h2
             dsimp only at h1 h2
             rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)] at h1
             try rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)] at h1
             try rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)] at h2
             try rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)] at h2
             rw [fig4_dist_min_eq_iff hk] at h1
             rw [fig4_dist_min_eq_iff hk] at h2
             rcases h1 with h1 | h1; all_goals rcases h2 with h2 | h2; all_goals omega)
        · have h1 := hx i; have h2 := hz i; rw [hdx, hdx] at h1; rw [hdz, hdz] at h2
          dsimp only at h1 h2
          rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)] at h1
          try rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)] at h2
          rw [ite_eq_right_of_eq_false _ _ (eq_false hij)] at h1
          try rw [ite_eq_right_of_eq_false _ _ (eq_false hij)] at h2
          rw [fig4_dist_min_eq_iff hk] at h1
          rw [fig4_dist_min_eq_iff hk] at h2
          rcases h1 with h1 | h1; all_goals rcases h2 with h2 | h2; all_goals omega }
      all_goals {
        rename_i i
        let i' : Fin a := ⟨if i.1 = 0 then 1 else 0, by split_ifs <;> omega⟩
        have hi' : i' ≠ i := by simp only [ne_eq, Fin.ext_iff]; dsimp only [i']; split_ifs <;> omega
        have h1 := hx i; have h2 := hz i; have h3 := hx i'
        rw [hdx, hdx] at h1 h3; rw [hdz, hdz] at h2; dsimp only at h1 h2 h3
        rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)] at h1
        try rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)] at h2
        rw [ite_eq_right_of_eq_false _ _ (eq_false hi')] at h3
        rw [fig4_dist_min_eq_iff hk] at h1
        rw [fig4_dist_min_eq_iff hk] at h2
        rw [fig4_dist_min_eq_iff hk] at h3
        rcases h1 with h1 | h1; all_goals rcases h2 with h2 | h2; all_goals rcases h3 with h3 | h3
        all_goals omega }
    calc G.distKDim k ≤ S.card := distKDim_le_of_isDistKResolvingSet hgen
      _ ≤ (Finset.univ.image Fig4Vert.x).card + (Finset.univ.image Fig4Vert.z).card :=
        Finset.card_union_le _ _
      _ ≤ 2 * a := by
        have h1 := Finset.card_image_le (s := (Finset.univ : Finset (Fin a))) (f := Fig4Vert.x)
        have h2 := Finset.card_image_le (s := (Finset.univ : Finset (Fin a))) (f := Fig4Vert.z)
        simp at h1 h2; omega
  · obtain ⟨S, hcard, hS⟩ := G.exists_finset_card_eq_distKDim k
    rw [← hcard]
    let A : Fin a → Finset (Fig4Vert a) := fun i ↦ {.x i, .y i}
    let B : Fin a → Finset (Fig4Vert a) := fun i ↦ {.z i, .z' i, .t i}
    have hA : ∀ i : Fin a, 1 ≤ (S ∩ A i).card := by
      intro i
      have htwin : G.IsTwin (.x i) (.y i) := by
        rw [isTwin_iff_forall_adj_of_ne]
        refine ⟨by simp, fun p _ _ ↦ ?_⟩
        dsimp [G, fig4Graph]
        cases p <;> simp
      rcases htwin.exists_mem_of_isDistKResolvingSet hS with hx | hy
      · exact Finset.card_pos.mpr ⟨.x i, Finset.mem_inter.mpr ⟨hx, by simp [A]⟩⟩
      · exact Finset.card_pos.mpr ⟨.y i, Finset.mem_inter.mpr ⟨hy, by simp [A]⟩⟩
    have hB : ∀ i : Fin a, 1 ≤ (S ∩ B i).card := by
      intro i
      obtain ⟨s, hsS, hdiff⟩ := (hconn.isDistKResolvingSet_iff_dist k S).mp hS
        (show (.z i : Fig4Vert a) ≠ .z' i by simp)
      refine Finset.card_pos.mpr ⟨s, Finset.mem_inter.mpr ⟨Finset.mem_coe.mp hsS, ?_⟩⟩
      by_contra hnot
      simp only [B, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      have heq : G.dist s (.z i) = G.dist s (.z' i) := by
        rw [fig4Graph_dist_eq (by omega), fig4Graph_dist_eq (by omega)]
        cases s with
        | u | v => simp [fig4DelDist]
        | x j | y j => by_cases hij : j = i <;> simp [fig4DelDist, hij]
        | z j =>
          have hij : j ≠ i := fun h ↦ hnot.1 (congrArg Fig4Vert.z h)
          simp [fig4DelDist, hij]
        | z' j =>
          have hij : j ≠ i := fun h ↦ hnot.2.1 (congrArg Fig4Vert.z' h)
          simp [fig4DelDist, hij]
        | t j =>
          have hij : j ≠ i := fun h ↦ hnot.2.2 (congrArg Fig4Vert.t h)
          simp [fig4DelDist, hij.symm]
      exact hdiff (by rw [heq])
    let f : Fin a ⊕ Fin a → Finset (Fig4Vert a) := Sum.elim (fun i ↦ S ∩ A i) (fun i ↦ S ∩ B i)
    have hdisj : Pairwise (Function.onFun Disjoint f) := by
      intro p q hpq
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      rcases p with i | i <;> rcases q with j | j
      · have hij : i ≠ j := fun h ↦ hpq (congrArg Sum.inl h)
        simp only [f, Sum.elim_inl, A, Finset.mem_inter, Finset.mem_insert,
          Finset.mem_singleton] at hw1 hw2
        rcases hw1.2 with rfl | rfl <;> rcases hw2.2 with h | h <;> cases h <;> exact hij rfl
      · simp only [f, Sum.elim_inl, Sum.elim_inr, A, B, Finset.mem_inter, Finset.mem_insert,
          Finset.mem_singleton] at hw1 hw2
        rcases hw1.2 with rfl | rfl <;> rcases hw2.2 with h | h | h <;> cases h
      · simp only [f, Sum.elim_inr, Sum.elim_inl, A, B, Finset.mem_inter, Finset.mem_insert,
          Finset.mem_singleton] at hw1 hw2
        rcases hw1.2 with rfl | rfl | rfl <;> rcases hw2.2 with h | h <;> cases h
      · have hij : i ≠ j := fun h ↦ hpq (congrArg Sum.inr h)
        simp only [f, Sum.elim_inr, B, Finset.mem_inter, Finset.mem_insert,
          Finset.mem_singleton] at hw1 hw2
        rcases hw1.2 with rfl | rfl | rfl <;> rcases hw2.2 with h | h | h <;> cases h <;>
          exact hij rfl
    have hsub : Finset.univ.biUnion f ⊆ S := by
      intro w hw; rcases Finset.mem_biUnion.mp hw with ⟨idx, _, hwi⟩
      rcases idx with i | i <;> exact (Finset.mem_inter.mp hwi).1
    calc 2 * a = (∑ _i : Fin a, 1) + (∑ _i : Fin a, 1) := by simp; omega
      _ ≤ (∑ i : Fin a, (S ∩ A i).card) + (∑ i : Fin a, (S ∩ B i).card) :=
        add_le_add (Finset.sum_le_sum fun i _ ↦ hA i) (Finset.sum_le_sum fun i _ ↦ hB i)
      _ = ∑ idx : Fin a ⊕ Fin a, (f idx).card := by simp [f, Fintype.sum_sum_type]
      _ = (Finset.univ.biUnion f).card :=
        (Finset.card_biUnion (fun i _ j _ hij ↦ hdisj hij)).symm
      _ ≤ S.card := Finset.card_le_card hsub

/-- **Theorem 6.10**: For every `k ≥ 2` and `N : ℕ`, there exist a finite connected graph `G`
and an edge `e = s(u₀, w₀)` with `G - e` connected such that
`G.distKDim k > (G.deleteEdges {s(u₀, w₀)}).distKDim k + N`. -/
theorem thm_6_10 {k : ℕ} (hk : 2 ≤ k) (N : ℕ) :
    ∃ (a : ℕ) (G : SimpleGraph (Fig4Vert a)) (u₀ w₀ : Fig4Vert a),
      G.Adj u₀ w₀ ∧ G.Connected ∧ (G.deleteEdges {s(u₀, w₀)}).Connected ∧
        G.distKDim k > (G.deleteEdges {s(u₀, w₀)}).distKDim k + N := by
  let a := N + 2
  refine ⟨a, fig4Graph a, .u, .v, trivial,
    (fig4Graph_del_connected (by omega)).mono (deleteEdges_le _),
    fig4Graph_del_connected (by omega), ?_⟩
  rw [distKDim_fig4Graph (by omega) hk, distKDim_fig4Graph_del_edge (by omega) hk]
  omega

/-- **Theorem 6.5(b)**: For every `N : ℕ`, there exist a finite
connected graph `G` and an edge `e = s(u₀, w₀)` with `G - e` connected such that
`G.metricDim > (G.deleteEdges {s(u₀, w₀)}).metricDim + N`. -/
theorem dim_edge_deletion_diff_unbounded (N : ℕ) :
    ∃ (a : ℕ) (G : SimpleGraph (Fig4Vert a)) (u₀ w₀ : Fig4Vert a),
      G.Adj u₀ w₀ ∧ G.Connected ∧ (G.deleteEdges {s(u₀, w₀)}).Connected ∧
        G.metricDim > (G.deleteEdges {s(u₀, w₀)}).metricDim + N := by
  let a := N + 2
  let G := fig4Graph a
  let H := G.deleteEdges {s(.u, .v)}
  have hconnH := fig4Graph_del_connected (by omega : 1 ≤ a)
  have hconnG := hconnH.mono (deleteEdges_le _)
  have hediamH : H.ediam ≤ ((6 + 1 : ℕ) : ℕ∞) := by
    rw [ediam_def]
    refine iSup_le fun ⟨p, q⟩ ↦ ?_
    rw [← (hconnH p q).coe_dist_eq_edist]
    have hd : H.dist p q = fig4DelDist p q := fig4Graph_del_dist_eq (by omega) p q
    have hle : fig4DelDist p q ≤ 4 := by
      cases p <;> cases q <;>
        simp only [fig4DelDist, reduceCtorEq, ↓reduceIte] <;> (try split_ifs) <;> omega
    rw [hd]
    exact Nat.cast_le.mpr (by omega)
  have hediamG : G.ediam ≤ ((6 + 1 : ℕ) : ℕ∞) :=
    (ediam_anti (deleteEdges_le _)).trans hediamH
  refine ⟨a, G, .u, .v, trivial, hconnG, hconnH, ?_⟩
  rw [← G.distKDim_eq_metricDim_of_ediam_le hediamG,
    ← H.distKDim_eq_metricDim_of_ediam_le hediamH,
    distKDim_fig4Graph (by omega) (by omega),
    distKDim_fig4Graph_del_edge (by omega) (by omega)]
  omega

end FigureFour

end Papers.arxiv_2106_08303
