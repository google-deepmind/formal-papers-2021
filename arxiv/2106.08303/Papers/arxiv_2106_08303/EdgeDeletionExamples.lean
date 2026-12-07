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

import Mathlib.Tactic.FinCases

/-!
# Sharpness Constructions for Edge Deletion (Figure 3)

Formalization of the Figure 3 sharpness family in Section 6 of Jesse Geneson and Eunjeong Yi,
*"The distance-$k$ dimension of graphs"*
(`arXiv:2106.08303v2`, `main.tex`, lines 790--852; see also
`Papers.arxiv_2106_08303.EdgeDeletionFig4` for Figure 4 and Theorem 6.10):

* **Remark 6.8(b) (`\label{kdim_edge_deletion12}`, sharpness for $k = 2$)**: `kdim_edge_deletion12`.
* **Remark 6.9 (`main.tex`, lines 794--805, sharpness for $k \ge 3$)**:
  `distKDim_fig3Graph_ge_three` and `kdim_edge_deletion_sharp`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2106_08303

open SimpleGraph Finset

/-! ### 4. Figure 3 and Remarks 6.8--6.9 Sharpness -/

section FigureThree

/-- Vertex type of the graph in Figure 3: spine `c0 - c1 - c2` with
`a`, `b`, and `c` leaves attached at `c0`, `c1`, and `c2` respectively. -/
inductive Fig3Vert (a b c : ℕ) : Type
  | c0 | c1 | c2
  | x (i : Fin a)
  | y (i : Fin b)
  | z (i : Fin c)
deriving DecidableEq

instance instNonemptyFig3Vert (a b c : ℕ) : Nonempty (Fig3Vert a b c) := ⟨.c0⟩

/-- Equivalence between `Fig3Vert a b c` and `Unit ⊕ Unit ⊕ Unit ⊕ Fin a ⊕ Fin b ⊕ Fin c`. -/
def fig3VertEquiv (a b c : ℕ) :
    Fig3Vert a b c ≃ Unit ⊕ Unit ⊕ Unit ⊕ Fin a ⊕ Fin b ⊕ Fin c where
  toFun
    | .c0 => .inl ()
    | .c1 => .inr (.inl ())
    | .c2 => .inr (.inr (.inl ()))
    | .x i => .inr (.inr (.inr (.inl i)))
    | .y i => .inr (.inr (.inr (.inr (.inl i))))
    | .z i => .inr (.inr (.inr (.inr (.inr i))))
  invFun
    | .inl () => .c0
    | .inr (.inl ()) => .c1
    | .inr (.inr (.inl ())) => .c2
    | .inr (.inr (.inr (.inl i))) => .x i
    | .inr (.inr (.inr (.inr (.inl i)))) => .y i
    | .inr (.inr (.inr (.inr (.inr i)))) => .z i
  left_inv u := by cases u <;> rfl
  right_inv u := by rcases u with ⟨⟩ | ⟨⟩ | ⟨⟩ | i | i | i <;> rfl

instance instFintypeFig3Vert (a b c : ℕ) : Fintype (Fig3Vert a b c) :=
  Fintype.ofEquiv _ (fig3VertEquiv a b c).symm

/-- The graph `G` from Figure 3, consisting of the caterpillar
`c0 - c1 - c2` with leaves `x_i, y_j, z_l` plus the edge `e = s(x_0, z_0)`. -/
def fig3Graph (a b c : ℕ) : SimpleGraph (Fig3Vert a b c) where
  Adj u w := match u, w with
    | .c0, .c1 | .c1, .c0 | .c1, .c2 | .c2, .c1 => True
    | .c0, .x _ | .x _, .c0 => True
    | .c1, .y _ | .y _, .c1 => True
    | .c2, .z _ | .z _, .c2 => True
    | .x i, .z j => i.1 = 0 ∧ j.1 = 0
    | .z j, .x i => i.1 = 0 ∧ j.1 = 0
    | _, _ => False
  symm.symm u w := by cases u <;> cases w <;> simp [and_comm]
  loopless.irrefl u := by cases u <;> simp

private def fig3DelDist {a b c : ℕ} (u w : Fig3Vert a b c) : ℕ :=
  if u = w then 0
  else match u, w with
    | .c0, .c1 | .c1, .c0 | .c1, .c2 | .c2, .c1 => 1
    | .c0, .c2 | .c2, .c0 => 2
    | .c0, .x _ | .x _, .c0 => 1
    | .c1, .x _ | .x _, .c1 => 2
    | .c2, .x _ | .x _, .c2 => 3
    | .c0, .y _ | .y _, .c0 => 2
    | .c1, .y _ | .y _, .c1 => 1
    | .c2, .y _ | .y _, .c2 => 2
    | .c0, .z _ | .z _, .c0 => 3
    | .c1, .z _ | .z _, .c1 => 2
    | .c2, .z _ | .z _, .c2 => 1
    | .x _, .x _ => 2
    | .y _, .y _ => 2
    | .z _, .z _ => 2
    | .x _, .y _ | .y _, .x _ => 3
    | .y _, .z _ | .z _, .y _ => 3
    | .x _, .z _ | .z _, .x _ => 4
    | _, _ => 0

private lemma fig3Graph_del_connected {a b c : ℕ} (ha : 1 ≤ a) (hc : 1 ≤ c) :
    ((fig3Graph a b c).deleteEdges {s(.x ⟨0, ha⟩, .z ⟨0, hc⟩)}).Connected := by
  let H := (fig3Graph a b c).deleteEdges {s(.x ⟨0, ha⟩, .z ⟨0, hc⟩)}
  have hadj : ∀ u w : Fig3Vert a b c, H.Adj u w ↔
      match u, w with
      | .c0, .c1 | .c1, .c0 | .c1, .c2 | .c2, .c1 => True
      | .c0, .x _ | .x _, .c0 => True
      | .c1, .y _ | .y _, .c1 => True
      | .c2, .z _ | .z _, .c2 => True
      | _, _ => False := by
    intro u w
    dsimp [H, fig3Graph]
    rw [deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
    cases u <;> cases w <;> simp [Fin.ext_iff]; tauto
  have hc0 : ∀ v : Fig3Vert a b c, H.Reachable .c0 v := by
    intro v
    cases v with
    | c0 => exact Reachable.refl _
    | c1 => exact ((hadj .c0 .c1).mpr trivial).reachable
    | c2 => exact (((hadj .c0 .c1).mpr trivial).reachable.trans
        ((hadj .c1 .c2).mpr trivial).reachable)
    | x i => exact ((hadj .c0 (.x i)).mpr trivial).reachable
    | y i => exact (((hadj .c0 .c1).mpr trivial).reachable.trans
        ((hadj .c1 (.y i)).mpr trivial).reachable)
    | z i => exact ((((hadj .c0 .c1).mpr trivial).reachable.trans
        ((hadj .c1 .c2).mpr trivial).reachable).trans
        ((hadj .c2 (.z i)).mpr trivial).reachable)
  exact ⟨fun u w ↦ (hc0 u).symm.trans (hc0 w)⟩

private lemma fig3Graph_del_dist_eq {a b c : ℕ} (ha : 1 ≤ a) (hc : 1 ≤ c)
    (u w : Fig3Vert a b c) :
    ((fig3Graph a b c).deleteEdges {s(.x ⟨0, ha⟩, .z ⟨0, hc⟩)}).dist u w = fig3DelDist u w := by
  let H := (fig3Graph a b c).deleteEdges {s(.x ⟨0, ha⟩, .z ⟨0, hc⟩)}
  have hadj_iff : ∀ u w : Fig3Vert a b c, H.Adj u w ↔
      match u, w with
      | .c0, .c1 | .c1, .c0 | .c1, .c2 | .c2, .c1 => True
      | .c0, .x _ | .x _, .c0 => True
      | .c1, .y _ | .y _, .c1 => True
      | .c2, .z _ | .z _, .c2 => True
      | _, _ => False := by
    intro u w
    dsimp [H, fig3Graph]
    rw [deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
    cases u <;> cases w <;> simp [Fin.ext_iff]; tauto
  have hconn : H.Connected := fig3Graph_del_connected ha hc
  have h1 : ∀ {u w}, H.Adj u w → H.dist u w ≤ 1 := fun h ↦ (dist_eq_one_iff_adj.mpr h).le
  have h2 : ∀ {u v w}, H.Adj u v → H.Adj v w → H.dist u w ≤ 2 := fun h1' h2' ↦
    hconn.dist_triangle.trans (add_le_add (h1 h1') (h1 h2'))
  have h3 : ∀ {u v₁ v₂ w}, H.Adj u v₁ → H.Adj v₁ v₂ → H.Adj v₂ w → H.dist u w ≤ 3 :=
    fun a1 a2 a3 ↦ hconn.dist_triangle.trans (add_le_add (h2 a1 a2) (h1 a3))
  have h4 : ∀ {u v₁ v₂ v₃ w},
      H.Adj u v₁ → H.Adj v₁ v₂ → H.Adj v₂ v₃ → H.Adj v₃ w → H.dist u w ≤ 4 :=
    fun a1 a2 a3 a4 ↦ hconn.dist_triangle.trans (add_le_add (h3 a1 a2 a3) (h1 a4))
  refine le_antisymm ?_ ?_
  · change H.dist u w ≤ fig3DelDist u w
    cases u <;> cases w <;>
      simp only [fig3DelDist, reduceCtorEq, ↓reduceIte, SimpleGraph.dist_self]
    all_goals try exact le_rfl
    all_goals try (split_ifs with heq; · simp [heq])
    all_goals first
      | exact h1 ((hadj_iff _ _).mpr trivial)
      | exact h2 ((hadj_iff _ .c0).mpr trivial) ((hadj_iff .c0 _).mpr trivial)
      | exact h2 ((hadj_iff _ .c1).mpr trivial) ((hadj_iff .c1 _).mpr trivial)
      | exact h2 ((hadj_iff _ .c2).mpr trivial) ((hadj_iff .c2 _).mpr trivial)
      | exact h3 ((hadj_iff _ .c0).mpr trivial) ((hadj_iff .c0 .c1).mpr trivial)
          ((hadj_iff .c1 _).mpr trivial)
      | exact h3 ((hadj_iff _ .c1).mpr trivial) ((hadj_iff .c1 .c0).mpr trivial)
          ((hadj_iff .c0 _).mpr trivial)
      | exact h3 ((hadj_iff _ .c1).mpr trivial) ((hadj_iff .c1 .c2).mpr trivial)
          ((hadj_iff .c2 _).mpr trivial)
      | exact h3 ((hadj_iff _ .c2).mpr trivial) ((hadj_iff .c2 .c1).mpr trivial)
          ((hadj_iff .c1 _).mpr trivial)
      | exact h4 ((hadj_iff (.x _) .c0).mpr trivial) ((hadj_iff .c0 .c1).mpr trivial)
          ((hadj_iff .c1 .c2).mpr trivial) ((hadj_iff .c2 (.z _)).mpr trivial)
      | exact h4 ((hadj_iff (.z _) .c2).mpr trivial) ((hadj_iff .c2 .c1).mpr trivial)
          ((hadj_iff .c1 .c0).mpr trivial) ((hadj_iff .c0 (.x _)).mpr trivial)
  · suffices ∀ k (p : H.Walk u w), p.length = k → fig3DelDist u w ≤ p.length by
      obtain ⟨p, hp⟩ := (hconn u w).exists_walk_length_eq_dist
      simpa [hp] using this p.length p rfl
    intro n
    induction n generalizing u with
    | zero =>
      intro p hp
      cases p with
      | nil => simp [fig3DelDist]
      | cons _ _ => simp at hp
    | succ m ih =>
      intro p hp
      cases p with
      | nil => simp at hp
      | @cons _ p₂ _ hp12 q =>
        rw [Walk.length_cons] at hp ⊢
        have hq_len : q.length = m := by omega
        have ihq := ih (u := p₂) q hq_len
        rw [hadj_iff] at hp12
        cases u <;> cases p₂ <;> cases w <;>
          simp only [fig3DelDist, reduceCtorEq, ↓reduceIte] at hp12 ihq ⊢ <;>
          (try split_ifs at ihq ⊢) <;> omega

/-- Distance formula in a graph `G` in terms of distances in `G - e` when `e = s(x₀, z₀)` is
a non-bridge edge of `G`. -/
theorem dist_eq_min_deleteEdges {V : Type*} (G : SimpleGraph V) {x₀ z₀ : V}
    (hadj : G.Adj x₀ z₀) (hconnH : (G.deleteEdges {s(x₀, z₀)}).Connected) (u w : V) :
    G.dist u w = min ((G.deleteEdges {s(x₀, z₀)}).dist u w)
      (min ((G.deleteEdges {s(x₀, z₀)}).dist u x₀ + 1 + (G.deleteEdges {s(x₀, z₀)}).dist z₀ w)
        ((G.deleteEdges {s(x₀, z₀)}).dist u z₀ + 1 + (G.deleteEdges {s(x₀, z₀)}).dist x₀ w)) := by
  let H := G.deleteEdges {s(x₀, z₀)}
  have hle : H ≤ G := deleteEdges_le _
  have hconnG : G.Connected := hconnH.mono hle
  have hmono : ∀ a b : V, G.dist a b ≤ H.dist a b := fun a b ↦ by
    rw [← Nat.cast_le (α := ℕ∞), (hconnG a b).coe_dist_eq_edist, (hconnH a b).coe_dist_eq_edist]
    exact edist_anti hle
  refine le_antisymm ?_ ?_
  · refine le_min (hmono u w) (le_min ?_ ?_)
    · calc G.dist u w ≤ G.dist u x₀ + G.dist x₀ w := hconnG.dist_triangle
        _ ≤ G.dist u x₀ + (G.dist x₀ z₀ + G.dist z₀ w) :=
          Nat.add_le_add_left (hconnG.dist_triangle (u := x₀) (v := z₀) (w := w)) _
        _ ≤ H.dist u x₀ + (1 + H.dist z₀ w) :=
          add_le_add (hmono u x₀)
            (add_le_add (dist_eq_one_iff_adj.mpr hadj).le (hmono z₀ w))
        _ = H.dist u x₀ + 1 + H.dist z₀ w := by omega
    · calc G.dist u w ≤ G.dist u z₀ + G.dist z₀ w := hconnG.dist_triangle
        _ ≤ G.dist u z₀ + (G.dist z₀ x₀ + G.dist x₀ w) :=
          Nat.add_le_add_left (hconnG.dist_triangle (u := z₀) (v := x₀) (w := w)) _
        _ ≤ H.dist u z₀ + (1 + H.dist x₀ w) :=
          add_le_add (hmono u z₀)
            (add_le_add (dist_eq_one_iff_adj.mpr hadj.symm).le (hmono x₀ w))
        _ = H.dist u z₀ + 1 + H.dist x₀ w := by omega
  · suffices ∀ k (p : G.Walk u w), p.length = k →
        min (H.dist u w) (min (H.dist u x₀ + 1 + H.dist z₀ w) (H.dist u z₀ + 1 + H.dist x₀ w)) ≤
          p.length by
      obtain ⟨p, hp⟩ := (hconnG u w).exists_walk_length_eq_dist
      simpa [hp] using this p.length p rfl
    intro n
    induction n generalizing u with
    | zero =>
      intro p hp
      cases p with
      | nil => simp
      | cons _ _ => simp at hp
    | succ m ih =>
      intro p hp
      cases p with
      | nil => simp at hp
      | @cons _ b _ hab q =>
        rw [Walk.length_cons] at hp ⊢
        have ihq := ih (u := b) q (by omega)
        by_cases he : s(u, b) = s(x₀, z₀)
        · rw [Sym2.eq_iff] at he
          rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · have h0 : H.dist u u = 0 := SimpleGraph.dist_self
            have h0' : H.dist b b = 0 := SimpleGraph.dist_self
            rcases le_total (H.dist b w)
                (min (H.dist b u + 1 + H.dist b w) (H.dist b b + 1 + H.dist u w)) with hm1 | hm1
            · rw [min_eq_left hm1] at ihq
              exact (min_le_right _ _).trans ((min_le_left _ _).trans (by omega))
            · rw [min_eq_right hm1] at ihq
              rcases le_total (H.dist b u + 1 + H.dist b w)
                  (H.dist b b + 1 + H.dist u w) with hm2 | hm2
              · rw [min_eq_left hm2] at ihq
                exact (min_le_right _ _).trans ((min_le_left _ _).trans (by omega))
              · rw [min_eq_right hm2] at ihq
                exact (min_le_left _ _).trans (by omega)
          · have h0 : H.dist u u = 0 := SimpleGraph.dist_self
            have h0' : H.dist b b = 0 := SimpleGraph.dist_self
            rcases le_total (H.dist b w)
                (min (H.dist b b + 1 + H.dist u w) (H.dist b u + 1 + H.dist b w)) with hm1 | hm1
            · rw [min_eq_left hm1] at ihq
              exact (min_le_right _ _).trans ((min_le_right _ _).trans (by omega))
            · rw [min_eq_right hm1] at ihq
              rcases le_total (H.dist b b + 1 + H.dist u w)
                  (H.dist b u + 1 + H.dist b w) with hm2 | hm2
              · rw [min_eq_left hm2] at ihq
                exact (min_le_left _ _).trans (by omega)
              · rw [min_eq_right hm2] at ihq
                exact (min_le_right _ _).trans ((min_le_right _ _).trans (by omega))
        · have habH : H.Adj u b := deleteEdges_adj.mpr ⟨hab, by simpa using he⟩
          have hstep : ∀ v : V, H.dist u v ≤ H.dist b v + 1 := fun v ↦ by
            have h1 : H.dist u b ≤ 1 := (dist_eq_one_iff_adj.mpr habH).le
            have htri := hconnH.dist_triangle (u := u) (v := b) (w := v)
            dsimp only [H] at h1 htri ⊢; omega
          have h1 := hstep w; have h2 := hstep x₀; have h3 := hstep z₀
          rcases le_total (H.dist b w)
              (min (H.dist b x₀ + 1 + H.dist z₀ w) (H.dist b z₀ + 1 + H.dist x₀ w)) with hm1 | hm1
          · rw [min_eq_left hm1] at ihq
            exact (min_le_left _ _).trans (by omega)
          · rw [min_eq_right hm1] at ihq
            rcases le_total (H.dist b x₀ + 1 + H.dist z₀ w)
                (H.dist b z₀ + 1 + H.dist x₀ w) with hm2 | hm2
            · rw [min_eq_left hm2] at ihq
              exact (min_le_right _ _).trans ((min_le_left _ _).trans (by omega))
            · rw [min_eq_right hm2] at ihq
              exact (min_le_right _ _).trans ((min_le_right _ _).trans (by omega))

private lemma fig3Graph_dist_eq {a b c : ℕ} (ha : 1 ≤ a) (hc : 1 ≤ c)
    (u w : Fig3Vert a b c) :
    (fig3Graph a b c).dist u w =
      min (fig3DelDist u w)
        (min (fig3DelDist u (.x ⟨0, ha⟩) + 1 + fig3DelDist (.z ⟨0, hc⟩) w)
          (fig3DelDist u (.z ⟨0, hc⟩) + 1 + fig3DelDist (.x ⟨0, ha⟩) w)) := by
  have hadj0 : (fig3Graph a b c).Adj (.x ⟨0, ha⟩) (.z ⟨0, hc⟩) := by
    dsimp [fig3Graph]; simp
  rw [dist_eq_min_deleteEdges (fig3Graph a b c) hadj0
    (fig3Graph_del_connected ha hc) u w]
  simp only [fig3Graph_del_dist_eq ha hc]

private lemma card_image_ge_one_le {α : Type*} [DecidableEq α] {m : ℕ} (hm : 1 ≤ m)
    (f : Fin m → α) :
    ((Finset.univ.filter fun i : Fin m ↦ 1 ≤ i.1).image f).card ≤ m - 1 := by
  calc ((Finset.univ.filter fun i : Fin m ↦ 1 ≤ i.1).image f).card
      ≤ (Finset.univ.filter fun i : Fin m ↦ 1 ≤ i.1).card := Finset.card_image_le
    _ = ((Finset.univ : Finset (Fin m)).erase ⟨0, by omega⟩).card := by
      congr 1; ext i; simp [Fin.ext_iff]; omega
    _ = m - 1 := by simp

private lemma eq_iff_of_dist_min_eq {V : Type*} (G : SimpleGraph V) (hconn : G.Connected)
    {k : ℕ} {u w : V} {S : Set V}
    (hall : ∀ v ∈ S, min (G.dist v u) (k + 1) = min (G.dist v w) (k + 1)) :
    ∀ s ∈ S, u = s ↔ w = s := fun s hs ↦ by
  have h := hall s hs
  constructor
  · rintro rfl
    by_contra hne
    have hdpos : 0 < G.dist u w := hconn.pos_dist_of_ne (Ne.symm hne)
    rw [G.dist_self] at h
    omega
  · rintro rfl
    by_contra hne
    have hdpos : 0 < G.dist w u := hconn.pos_dist_of_ne (Ne.symm hne)
    rw [G.dist_self] at h
    omega

private lemma ne_of_ge_one_mem_eq_iff {V : Type*} {m : ℕ} (f : Fin m → V)
    (hfinj : Function.Injective f) {i j : Fin m} (huw : f i ≠ f j)
    (hmem : ∀ r : Fin m, 1 ≤ r.1 → (f i = f r ↔ f j = f r)) : False := by
  by_cases hi0 : i.1 = 0 <;> by_cases hj0 : j.1 = 0
  · exact huw (by congr 1; ext; omega)
  · exact huw (congrArg f (hfinj ((hmem j (by omega)).mpr rfl)))
  · exact huw (congrArg f (hfinj ((hmem i (by omega)).mp rfl).symm))
  · exact huw (congrArg f (hfinj ((hmem i (by omega)).mp rfl).symm))

private lemma fig3_twin_bound {V : Type*} [DecidableEq V] {G : SimpleGraph V} {k : ℕ}
    {S Q : Finset V} (hS : G.IsDistKResolvingSet k (S : Set V))
    (htw : ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → G.IsTwin u v) :
    Q.card - 1 ≤ (S ∩ Q).card := by
  let U := Q.filter fun u ↦ u ∉ S
  have hU : U.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro u hu v hv
    by_contra hne
    rcases (htw u (Finset.mem_filter.mp hu).1 v (Finset.mem_filter.mp hv).1
      hne).exists_mem_of_isDistKResolvingSet hS with h1 | h2
    · exact (Finset.mem_filter.mp hu).2 h1
    · exact (Finset.mem_filter.mp hv).2 h2
  have hpart : (Q.filter fun u ↦ u ∈ S).card + U.card = Q.card := by
    simpa [U] using Finset.card_filter_add_card_filter_not (s := Q) (fun u ↦ u ∈ S)
  have hsubQ : (Q.filter fun u ↦ u ∈ S) ⊆ S ∩ Q := by
    intro u hu
    rcases Finset.mem_filter.mp hu with ⟨huQ, huS⟩
    exact Finset.mem_inter.mpr ⟨huS, huQ⟩
  calc Q.card - 1 ≤ (Q.filter fun u ↦ u ∈ S).card := by omega
    _ ≤ (S ∩ Q).card := Finset.card_le_card hsubQ

/-- For `2 ≤ a, b, c, k`,
`((fig3Graph a b c).deleteEdges {s(x_0, z_0)}).distKDim k = a + b + c - 3`. -/
theorem distKDim_fig3Graph_del_edge {a b c k : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (hk : 2 ≤ k) :
    ((fig3Graph a b c).deleteEdges {s(.x ⟨0, by omega⟩, .z ⟨0, by omega⟩)}).distKDim k =
      a + b + c - 3 := by
  let H := (fig3Graph a b c).deleteEdges {s(.x ⟨0, by omega⟩, .z ⟨0, by omega⟩)}
  have hconn : H.Connected := fig3Graph_del_connected (by omega : 1 ≤ a) (by omega : 1 ≤ c)
  refine le_antisymm ?_ ?_
  · let Sx : Finset (Fig3Vert a b c) := (Finset.univ.filter fun i : Fin a ↦ 1 ≤ i.1).image .x
    let Sy : Finset (Fig3Vert a b c) := (Finset.univ.filter fun i : Fin b ↦ 1 ≤ i.1).image .y
    let Sz : Finset (Fig3Vert a b c) := (Finset.univ.filter fun i : Fin c ↦ 1 ≤ i.1).image .z
    let S : Finset (Fig3Vert a b c) := Sx ∪ (Sy ∪ Sz)
    have hgen : H.IsDistKResolvingSet k (S : Set (Fig3Vert a b c)) := by
      rw [hconn.isDistKResolvingSet_iff_dist]
      intro u w huw
      by_contra hall
      push Not at hall
      have hx1 : min (H.dist (.x ⟨1, by omega⟩) u) (k + 1) =
          min (H.dist (.x ⟨1, by omega⟩) w) (k + 1) :=
        hall (.x ⟨1, by omega⟩) (Finset.mem_coe.mpr (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨⟨1, by omega⟩, by simp, rfl⟩)))
      have hy1 : min (H.dist (.y ⟨1, by omega⟩) u) (k + 1) =
          min (H.dist (.y ⟨1, by omega⟩) w) (k + 1) :=
        hall (.y ⟨1, by omega⟩) (Finset.mem_coe.mpr (Finset.mem_union_right _
          (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨1, by omega⟩, by simp, rfl⟩))))
      have hz1 : min (H.dist (.z ⟨1, by omega⟩) u) (k + 1) =
          min (H.dist (.z ⟨1, by omega⟩) w) (k + 1) :=
        hall (.z ⟨1, by omega⟩) (Finset.mem_coe.mpr (Finset.mem_union_right _
          (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨1, by omega⟩, by simp, rfl⟩))))
      have hself : ∀ s ∈ S, u = s ↔ w = s := fun s hs ↦
        eq_iff_of_dist_min_eq H hconn hall s (Finset.mem_coe.mpr hs)
      have hdist := fig3Graph_del_dist_eq (b := b) (by omega : 1 ≤ a) (by omega : 1 ≤ c)
      simp only [H, hdist, fig3DelDist, Nat.min_def] at hx1 hy1 hz1
      cases u <;> cases w <;> simp only [reduceCtorEq, ↓reduceIte] at hx1 hy1 hz1
      all_goals try exact huw rfl
      all_goals try (split_ifs at hx1 hy1 hz1 <;> omega)
      · rename_i i j
        exact ne_of_ge_one_mem_eq_iff Fig3Vert.x (fun _ _ h ↦ by cases h; rfl) huw
          (fun r hr ↦ hself (.x r) (Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩, rfl⟩)))
      · rename_i i j
        exact ne_of_ge_one_mem_eq_iff Fig3Vert.y (fun _ _ h ↦ by cases h; rfl) huw
          (fun r hr ↦ hself (.y r) (Finset.mem_union_right _ (Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩, rfl⟩))))
      · rename_i i j
        exact ne_of_ge_one_mem_eq_iff Fig3Vert.z (fun _ _ h ↦ by cases h; rfl) huw
          (fun r hr ↦ hself (.z r) (Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩, rfl⟩))))
    have hcx : Sx.card ≤ a - 1 := card_image_ge_one_le (by omega) Fig3Vert.x
    have hcy : Sy.card ≤ b - 1 := card_image_ge_one_le (by omega) Fig3Vert.y
    have hcz : Sz.card ≤ c - 1 := card_image_ge_one_le (by omega) Fig3Vert.z
    calc H.distKDim k ≤ S.card := distKDim_le_of_isDistKResolvingSet hgen
      _ ≤ Sx.card + (Sy.card + Sz.card) :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _)
      _ ≤ a + b + c - 3 := by omega
  · obtain ⟨S, hcard, hS⟩ := H.exists_finset_card_eq_distKDim k
    rw [← hcard]
    let L1 : Finset (Fig3Vert a b c) := Finset.univ.image Fig3Vert.x
    let L2 : Finset (Fig3Vert a b c) := Finset.univ.image Fig3Vert.y
    let L3 : Finset (Fig3Vert a b c) := Finset.univ.image Fig3Vert.z
    have hH_adj : ∀ u w : Fig3Vert a b c, H.Adj u w ↔
        match u, w with
        | .c0, .c1 | .c1, .c0 | .c1, .c2 | .c2, .c1 => True
        | .c0, .x _ | .x _, .c0 => True
        | .c1, .y _ | .y _, .c1 => True
        | .c2, .z _ | .z _, .c2 => True
        | _, _ => False := by
      intro u w; dsimp [H, fig3Graph]
      rw [deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
      cases u <;> cases w <;> simp [Fin.ext_iff]; tauto
    have hb1 : a - 1 ≤ (S ∩ L1).card := by
      have hL1 : L1.card = a := by
        rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl)]; simp
      have h := fig3_twin_bound hS (Q := L1) (fun u hu v hv huv ↦ by
        simp only [L1, Finset.mem_image, Finset.mem_univ, true_and] at hu hv
        rcases hu with ⟨i₁, rfl⟩; rcases hv with ⟨i₂, rfl⟩
        exact (isTwin_iff_forall_adj_of_ne H _ _).mpr ⟨huv, fun w _ _ ↦ by
          rw [hH_adj, hH_adj]; cases w <;> rfl⟩)
      omega
    have hb2 : b - 1 ≤ (S ∩ L2).card := by
      have hL2 : L2.card = b := by
        rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl)]; simp
      have h := fig3_twin_bound hS (Q := L2) (fun u hu v hv huv ↦ by
        simp only [L2, Finset.mem_image, Finset.mem_univ, true_and] at hu hv
        rcases hu with ⟨i₁, rfl⟩; rcases hv with ⟨i₂, rfl⟩
        exact (isTwin_iff_forall_adj_of_ne H _ _).mpr ⟨huv, fun w _ _ ↦ by
          rw [hH_adj, hH_adj]; cases w <;> rfl⟩)
      omega
    have hb3 : c - 1 ≤ (S ∩ L3).card := by
      have hL3 : L3.card = c := by
        rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl)]; simp
      have h := fig3_twin_bound hS (Q := L3) (fun u hu v hv huv ↦ by
        simp only [L3, Finset.mem_image, Finset.mem_univ, true_and] at hu hv
        rcases hu with ⟨i₁, rfl⟩; rcases hv with ⟨i₂, rfl⟩
        exact (isTwin_iff_forall_adj_of_ne H _ _).mpr ⟨huv, fun w _ _ ↦ by
          rw [hH_adj, hH_adj]; cases w <;> rfl⟩)
      omega
    have hd12 : Disjoint (S ∩ L1) (S ∩ L2) := by
      rw [Finset.disjoint_left]; intro u h1 h2
      simp only [L1, L2, Finset.mem_inter, Finset.mem_image] at h1 h2
      rcases h1.2 with ⟨_, _, rfl⟩; rcases h2.2 with ⟨_, _, h⟩; cases h
    have hd13 : Disjoint (S ∩ L1) (S ∩ L3) := by
      rw [Finset.disjoint_left]; intro u h1 h3
      simp only [L1, L3, Finset.mem_inter, Finset.mem_image] at h1 h3
      rcases h1.2 with ⟨_, _, rfl⟩; rcases h3.2 with ⟨_, _, h⟩; cases h
    have hd23 : Disjoint (S ∩ L2) (S ∩ L3) := by
      rw [Finset.disjoint_left]; intro u h2 h3
      simp only [L2, L3, Finset.mem_inter, Finset.mem_image] at h2 h3
      rcases h2.2 with ⟨_, _, rfl⟩; rcases h3.2 with ⟨_, _, h⟩; cases h
    have hsub : (S ∩ L1) ∪ ((S ∩ L2) ∪ (S ∩ L3)) ⊆ S := by
      intro u hu; simp only [Finset.mem_union, Finset.mem_inter] at hu; tauto
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hd12, hd13⟩),
      Finset.card_union_of_disjoint hd23] at hle
    omega

private lemma fig3Graph_dist_x0 {a b c : ℕ} (ha : 1 ≤ a) (hc : 1 ≤ c) (v : Fig3Vert a b c) :
    (fig3Graph a b c).dist (.x ⟨0, ha⟩) v =
      if v = .x ⟨0, ha⟩ then 0 else match v with
      | .c0 => 1
      | .z i => if i.1 = 0 then 1 else 3
      | .c1 | .c2 | .x _ => 2
      | .y _ => 3 := by
  rw [fig3Graph_dist_eq (b := b) ha hc]
  cases v with
  | c0 | c1 | c2 | y _ => simp [fig3DelDist]
  | x i =>
    by_cases hi : i = ⟨0, ha⟩
    · subst hi; simp [fig3DelDist]
    · have hne : (⟨0, ha⟩ : Fin a) ≠ i := Ne.symm hi
      simp [fig3DelDist, hi, hne]
  | z i =>
    by_cases hi : i.1 = 0
    · have : i = ⟨0, hc⟩ := Fin.ext hi
      subst this; simp [fig3DelDist]
    · have hne : (⟨0, hc⟩ : Fin c) ≠ i := fun h ↦ hi (congrArg Fin.val h).symm
      simp [fig3DelDist, hi, hne]

private lemma fig3Graph_dist_x2 {a b c : ℕ} (ha : 3 ≤ a) (hc : 1 ≤ c) (v : Fig3Vert a b c) :
    (fig3Graph a b c).dist (.x ⟨2, by omega⟩) v =
      if v = .x ⟨2, by omega⟩ then 0 else match v with
      | .c0 => 1
      | .c1 | .x _ => 2
      | .c2 | .y _ => 3
      | .z i => if i.1 = 0 then 3 else 4 := by
  rw [fig3Graph_dist_eq (b := b) (by omega) hc]
  cases v with
  | c0 | c1 | c2 | y _ => simp [fig3DelDist]
  | x i =>
    by_cases hi : i = ⟨2, by omega⟩
    · subst hi; simp [fig3DelDist]
    · have hne2 : (⟨2, by omega⟩ : Fin a) ≠ i := Ne.symm hi
      have hne0 : (⟨2, by omega⟩ : Fin a) ≠ ⟨0, by omega⟩ := by simp [Fin.ext_iff]
      by_cases hi0 : i = ⟨0, by omega⟩
      · subst hi0; simp [fig3DelDist, hi, hne2]
      · have h0i : (⟨0, by omega⟩ : Fin a) ≠ i := Ne.symm hi0
        simp [fig3DelDist, hi, hne2, hne0, h0i]
  | z i =>
    by_cases hi : i.1 = 0
    · have : i = ⟨0, hc⟩ := Fin.ext hi
      subst this
      have hne0 : (⟨2, by omega⟩ : Fin a) ≠ ⟨0, by omega⟩ := by simp [Fin.ext_iff]
      simp [fig3DelDist, hne0]
    · have hne0 : (⟨2, by omega⟩ : Fin a) ≠ ⟨0, by omega⟩ := by simp [Fin.ext_iff]
      have hne_z0 : (⟨0, hc⟩ : Fin c) ≠ i := fun h ↦ hi (congrArg Fin.val h).symm
      simp [fig3DelDist, hi, hne0, hne_z0]

private lemma fig3Graph_dist_y1 {a b c : ℕ} (ha : 1 ≤ a) (hb : 2 ≤ b) (hc : 1 ≤ c)
    (v : Fig3Vert a b c) :
    (fig3Graph a b c).dist (.y ⟨1, by omega⟩) v =
      if v = .y ⟨1, by omega⟩ then 0 else match v with
      | .c1 => 1
      | .c0 | .c2 | .y _ => 2
      | .x _ | .z _ => 3 := by
  rw [fig3Graph_dist_eq (b := b) ha hc]
  cases v with
  | c0 | c1 | c2 => simp [fig3DelDist]
  | x i => by_cases hi : i = ⟨0, ha⟩ <;> simp [fig3DelDist, hi, ne_comm.mp]
  | z i => by_cases hi : i = ⟨0, hc⟩ <;> simp [fig3DelDist, hi, ne_comm.mp]
  | y i =>
    by_cases hi : i = ⟨1, by omega⟩
    · subst hi; simp [fig3DelDist]
    · have hne : (⟨1, by omega⟩ : Fin b) ≠ i := Ne.symm hi
      simp [fig3DelDist, hi, hne]

private lemma fig3Graph_dist_z2 {a b c : ℕ} (ha : 1 ≤ a) (hc : 3 ≤ c) (v : Fig3Vert a b c) :
    (fig3Graph a b c).dist (.z ⟨2, by omega⟩) v =
      if v = .z ⟨2, by omega⟩ then 0 else match v with
      | .c2 => 1
      | .c1 | .z _ => 2
      | .c0 | .y _ => 3
      | .x i => if i.1 = 0 then 3 else 4 := by
  rw [fig3Graph_dist_eq (b := b) ha (by omega)]
  cases v with
  | c0 | c1 | c2 | y _ => simp [fig3DelDist]
  | x i =>
    by_cases hi : i.1 = 0
    · have : i = ⟨0, ha⟩ := Fin.ext hi
      subst this
      have hne0 : (⟨2, by omega⟩ : Fin c) ≠ ⟨0, by omega⟩ := by simp [Fin.ext_iff]
      simp [fig3DelDist, hne0]
    · have hne0 : (⟨2, by omega⟩ : Fin c) ≠ ⟨0, by omega⟩ := by simp [Fin.ext_iff]
      have hne_x0 : (⟨0, ha⟩ : Fin a) ≠ i := fun h ↦ hi (congrArg Fin.val h).symm
      simp [fig3DelDist, hi, hne0, hne_x0]
  | z i =>
    by_cases hi : i = ⟨2, by omega⟩
    · subst hi; simp [fig3DelDist]
    · have hne2 : (⟨2, by omega⟩ : Fin c) ≠ i := Ne.symm hi
      have hne0 : (⟨2, by omega⟩ : Fin c) ≠ ⟨0, by omega⟩ := by simp [Fin.ext_iff]
      by_cases hi0 : i = ⟨0, by omega⟩
      · subst hi0; simp [fig3DelDist, hi, hne2]
      · have h0i : (⟨0, by omega⟩ : Fin c) ≠ i := Ne.symm hi0
        simp [fig3DelDist, hi, hne2, hne0, h0i]

/-- **Remark 6.8 sharpness**: For `2 ≤ a, b, c`, `(fig3Graph a b c).distKDim 2 = a + b + c - 4`,
so `dim_2(G - e) = dim_2(G) + 1`. -/
theorem distKDim_two_fig3Graph {a b c : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) :
    (fig3Graph a b c).distKDim 2 = a + b + c - 4 := by
  let G := fig3Graph a b c
  have hconn : G.Connected :=
    (fig3Graph_del_connected (b := b) (by omega : 1 ≤ a) (by omega : 1 ≤ c)).mono (deleteEdges_le _)
  have hdist := fig3Graph_dist_eq (b := b) (by omega : 1 ≤ a) (by omega : 1 ≤ c)
  refine le_antisymm ?_ ?_
  · let Sx : Finset (Fig3Vert a b c) :=
      insert (.x ⟨0, by omega⟩) ((Finset.univ.filter fun i : Fin a ↦ 2 ≤ i.1).image Fig3Vert.x)
    let Sy : Finset (Fig3Vert a b c) :=
      (Finset.univ.filter fun i : Fin b ↦ 1 ≤ i.1).image Fig3Vert.y
    let Sz : Finset (Fig3Vert a b c) :=
      (Finset.univ.filter fun i : Fin c ↦ 2 ≤ i.1).image Fig3Vert.z
    let S : Finset (Fig3Vert a b c) := Sx ∪ (Sy ∪ Sz)
    have hgen : G.IsDistKResolvingSet 2 (S : Set (Fig3Vert a b c)) := by
      rw [hconn.isDistKResolvingSet_iff_dist]
      intro u w huw
      by_contra hall
      push Not at hall
      have hx0_mem : Fig3Vert.x ⟨0, by omega⟩ ∈ S := Finset.mem_union_left _ (by simp [Sx])
      have hy1_mem : Fig3Vert.y ⟨1, by omega⟩ ∈ S :=
        Finset.mem_union_right _
          (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨1, by omega⟩, by simp, rfl⟩))
      have hx0 : min (G.dist (.x ⟨0, by omega⟩) u) 3 = min (G.dist (.x ⟨0, by omega⟩) w) 3 :=
        hall _ (Finset.mem_coe.mpr hx0_mem)
      have hy1 : min (G.dist (.y ⟨1, by omega⟩) u) 3 = min (G.dist (.y ⟨1, by omega⟩) w) 3 :=
        hall _ (Finset.mem_coe.mpr hy1_mem)
      have hself : ∀ s ∈ S, u = s ↔ w = s := fun s hs ↦
        eq_iff_of_dist_min_eq G hconn hall s (Finset.mem_coe.mpr hs)
      rw [fig3Graph_dist_x0 (by omega) (by omega), fig3Graph_dist_x0 (by omega) (by omega)] at hx0
      rw [fig3Graph_dist_y1 (by omega) hb (by omega),
        fig3Graph_dist_y1 (by omega) hb (by omega)] at hy1
      simp only [Nat.min_def] at hx0 hy1
      have hpair : ∀ v : Fig3Vert a b c,
          (if (if v = .x ⟨0, by omega⟩ then 0 else match v with
              | .c0 => 1 | .z i => if i.1 = 0 then 1 else 3 | .c1 | .c2 | .x _ => 2 | .y _ => 3) ≤ 3
            then if v = .x ⟨0, by omega⟩ then 0 else match v with
              | .c0 => 1 | .z i => if i.1 = 0 then 1 else 3 | .c1 | .c2 | .x _ => 2 | .y _ => 3
            else 3) =
          if v = .x ⟨0, by omega⟩ then 0 else match v with
            | .c0 => 1 | .z i => if i.1 = 0 then 1 else 3 | .c1 | .c2 | .x _ => 2 | .y _ => 3 := by
        intro v; cases v <;> simp <;> split_ifs <;> omega
      have hpair_y : ∀ v : Fig3Vert a b c,
          (if (if v = .y ⟨1, by omega⟩ then 0 else match v with
              | .c1 => 1 | .c0 | .c2 | .y _ => 2 | .x _ | .z _ => 3) ≤ 3
            then if v = .y ⟨1, by omega⟩ then 0 else match v with
              | .c1 => 1 | .c0 | .c2 | .y _ => 2 | .x _ | .z _ => 3
            else 3) =
          if v = .y ⟨1, by omega⟩ then 0 else match v with
            | .c1 => 1 | .c0 | .c2 | .y _ => 2 | .x _ | .z _ => 3 := by
        intro v; cases v <;> simp; split_ifs <;> omega
      rw [hpair u, hpair w] at hx0
      rw [hpair_y u, hpair_y w] at hy1
      cases u <;> cases w <;> simp only [reduceCtorEq, ↓reduceIte] at hx0 hy1
      all_goals try exact huw rfl
      all_goals try omega
      all_goals try (split_ifs at hx0 <;> omega)
      all_goals try (split_ifs at hy1 <;> omega)
      · rename_i i j
        have hi : i.1 ≠ 0 := fun h ↦
          have hxi : (Fig3Vert.x i : Fig3Vert a b c) = .x ⟨0, by omega⟩ := by
            congr 1; ext; exact h
          huw (hxi.trans ((hself _ hx0_mem).mp hxi).symm)
        have hj : j.1 ≠ 0 := fun h ↦
          have hxj : (Fig3Vert.x j : Fig3Vert a b c) = .x ⟨0, by omega⟩ := by
            congr 1; ext; exact h
          huw (((hself _ hx0_mem).mpr hxj).trans hxj.symm)
        by_cases hi1 : i.1 = 1 <;> by_cases hj1 : j.1 = 1
        · exact huw (by congr 1; ext; omega)
        · exact absurd ((hself (.x j) (Finset.mem_union_left _ (Finset.mem_insert_of_mem
            (Finset.mem_image.mpr ⟨j, by simp; omega, rfl⟩)))).mpr rfl)
            (fun h ↦ huw (by cases h; rfl))
        · exact absurd ((hself (.x i) (Finset.mem_union_left _ (Finset.mem_insert_of_mem
            (Finset.mem_image.mpr ⟨i, by simp; omega, rfl⟩)))).mp rfl)
            (fun h ↦ huw (by cases h; rfl))
        · exact absurd ((hself (.x i) (Finset.mem_union_left _ (Finset.mem_insert_of_mem
            (Finset.mem_image.mpr ⟨i, by simp; omega, rfl⟩)))).mp rfl)
            (fun h ↦ huw (by cases h; rfl))
      · rename_i i j
        exact ne_of_ge_one_mem_eq_iff Fig3Vert.y (fun _ _ h ↦ by cases h; rfl) huw
          (fun r hr ↦ hself (.y r) (Finset.mem_union_right _ (Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩, rfl⟩))))
      · rename_i i j
        by_cases hi2 : 2 ≤ i.1
        · exact absurd ((hself (.z i) (Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi2⟩, rfl⟩)))).mp
            rfl) (fun h ↦ huw (by cases h; rfl))
        · by_cases hj2 : 2 ≤ j.1
          · exact absurd ((hself (.z j) (Finset.mem_union_right _ (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj2⟩, rfl⟩)))).mpr
              rfl) (fun h ↦ huw (by cases h; rfl))
          · by_cases hi0 : i.1 = 0 <;> by_cases hj0 : j.1 = 0
            · exact huw (by congr 1; ext; omega)
            · simp only [hi0, ↓reduceIte, hj0] at hx0; omega
            · simp only [hi0, ↓reduceIte, hj0] at hx0; omega
            · exact huw (by congr 1; ext; omega)
    have hcx : Sx.card ≤ a - 1 := by
      calc Sx.card ≤ ((Finset.univ.filter fun i : Fin a ↦ 2 ≤ i.1).image Fig3Vert.x).card + 1 :=
            Finset.card_insert_le _ _
        _ ≤ (Finset.univ.filter fun i : Fin a ↦ 2 ≤ i.1).card + 1 :=
          Nat.add_le_add_right Finset.card_image_le 1
        _ = ((Finset.univ : Finset (Fin a)) \ {⟨0, by omega⟩, ⟨1, by omega⟩}).card + 1 := by
          congr 2; ext i; simp [Fin.ext_iff]; omega
        _ = a - 2 + 1 := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin,
            Finset.card_pair (by simp [Fin.ext_iff])]
        _ = a - 1 := by omega
    have hcy : Sy.card ≤ b - 1 := card_image_ge_one_le (by omega) Fig3Vert.y
    have hcz : Sz.card ≤ c - 2 := by
      calc Sz.card ≤ (Finset.univ.filter fun i : Fin c ↦ 2 ≤ i.1).card := Finset.card_image_le
        _ = ((Finset.univ : Finset (Fin c)) \ {⟨0, by omega⟩, ⟨1, by omega⟩}).card := by
          congr 1; ext i; simp [Fin.ext_iff]; omega
        _ = c - 2 := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin,
            Finset.card_pair (by simp [Fin.ext_iff])]
    calc G.distKDim 2 ≤ S.card := distKDim_le_of_isDistKResolvingSet hgen
      _ ≤ Sx.card + (Sy.card + Sz.card) :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _)
      _ ≤ a + b + c - 4 := by omega
  · obtain ⟨S, hcard, hS⟩ := G.exists_finset_card_eq_distKDim 2
    rw [← hcard]
    let L1' : Finset (Fig3Vert a b c) :=
      (Finset.univ.filter fun i : Fin a ↦ 1 ≤ i.1).image Fig3Vert.x
    let L2 : Finset (Fig3Vert a b c) := Finset.univ.image Fig3Vert.y
    let L3' : Finset (Fig3Vert a b c) :=
      (Finset.univ.filter fun i : Fin c ↦ 1 ≤ i.1).image Fig3Vert.z
    have hL1'_card : L1'.card = a - 1 := by
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl)]
      have heq : (Finset.univ.filter fun i : Fin a ↦ 1 ≤ i.1) =
          (Finset.univ : Finset (Fin a)).erase ⟨0, by omega⟩ := by
        ext i; simp [Fin.ext_iff]; omega
      rw [heq]; simp
    have hL2_card : L2.card = b := by
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl)]; simp
    have hL3'_card : L3'.card = c - 1 := by
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl)]
      have heq : (Finset.univ.filter fun i : Fin c ↦ 1 ≤ i.1) =
          (Finset.univ : Finset (Fin c)).erase ⟨0, by omega⟩ := by
        ext i; simp [Fin.ext_iff]; omega
      rw [heq]; simp
    have hb1 : a - 2 ≤ (S ∩ L1').card := by
      have h := fig3_twin_bound hS (Q := L1') (fun u hu v hv huv ↦ by
        simp only [L1', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
        rcases hu with ⟨i₁, hi₁, rfl⟩; rcases hv with ⟨i₂, hi₂, rfl⟩
        rw [isTwin_iff_forall_adj_of_ne]
        refine ⟨huv, fun w hw1 hw2 ↦ ?_⟩
        dsimp [G, fig3Graph]; cases w <;> simp; omega)
      omega
    have hb2 : b - 1 ≤ (S ∩ L2).card := by
      have h := fig3_twin_bound hS (Q := L2) (fun u hu v hv huv ↦ by
        simp only [L2, Finset.mem_image, Finset.mem_univ, true_and] at hu hv
        rcases hu with ⟨i₁, rfl⟩; rcases hv with ⟨i₂, rfl⟩
        rw [isTwin_iff_forall_adj_of_ne]
        refine ⟨huv, fun w hw1 hw2 ↦ ?_⟩
        dsimp [G, fig3Graph]; cases w <;> simp)
      omega
    have hb3 : c - 2 ≤ (S ∩ L3').card := by
      have h := fig3_twin_bound hS (Q := L3') (fun u hu v hv huv ↦ by
        simp only [L3', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
        rcases hu with ⟨i₁, hi₁, rfl⟩; rcases hv with ⟨i₂, hi₂, rfl⟩
        rw [isTwin_iff_forall_adj_of_ne]
        refine ⟨huv, fun w hw1 hw2 ↦ ?_⟩
        dsimp [G, fig3Graph]; cases w <;> simp; omega)
      omega
    have hd12 : Disjoint (S ∩ L1') (S ∩ L2) := by
      rw [Finset.disjoint_left]; intro u h1 h2
      simp only [L1', L2, Finset.mem_inter, Finset.mem_image] at h1 h2
      rcases h1.2 with ⟨_, _, rfl⟩; rcases h2.2 with ⟨_, _, h⟩; cases h
    have hd13 : Disjoint (S ∩ L1') (S ∩ L3') := by
      rw [Finset.disjoint_left]; intro u h1 h3
      simp only [L1', L3', Finset.mem_inter, Finset.mem_image] at h1 h3
      rcases h1.2 with ⟨_, _, rfl⟩; rcases h3.2 with ⟨_, _, h⟩; cases h
    have hd23 : Disjoint (S ∩ L2) (S ∩ L3') := by
      rw [Finset.disjoint_left]; intro u h2 h3
      simp only [L2, L3', Finset.mem_inter, Finset.mem_image] at h2 h3
      rcases h2.2 with ⟨_, _, rfl⟩; rcases h3.2 with ⟨_, _, h⟩; cases h
    let T : Finset (Fig3Vert a b c) := (S ∩ L1') ∪ ((S ∩ L2) ∪ (S ∩ L3'))
    have hsub : T ⊆ S := by
      intro u hu; simp only [T, Finset.mem_union, Finset.mem_inter] at hu; tauto
    have hT_card : T.card = (S ∩ L1').card + ((S ∩ L2).card + (S ∩ L3').card) := by
      simp only [T]
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hd12, hd13⟩),
        Finset.card_union_of_disjoint hd23]
    have hle := Finset.card_le_card hsub
    by_cases hge4 : a + b + c - 4 ≤ S.card
    · exact hge4
    · exfalso
      have hTS : T = S := Finset.eq_of_subset_of_card_le hsub (by omega)
      have hL1_not : ¬ L1' ⊆ S := fun hsubL ↦ by
        have h1 : (S ∩ L1').card = a - 1 := by
          rw [Finset.inter_eq_right.mpr hsubL, hL1'_card]
        omega
      obtain ⟨u₀, hu₀_mem⟩ := Finset.sdiff_nonempty.mpr hL1_not
      rcases Finset.mem_sdiff.mp hu₀_mem with ⟨hu₀L1, hu₀S⟩
      simp only [L1', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hu₀L1
      rcases hu₀L1 with ⟨i₀, hi₀, rfl⟩
      have hne0 : (.x ⟨0, by omega⟩ : Fig3Vert a b c) ≠ .x i₀ := by
        intro heq
        have hval := congrArg Fin.val (Fig3Vert.x.inj heq)
        dsimp at hval
        omega
      obtain ⟨s, hsS, hdiff⟩ := (hconn.isDistKResolvingSet_iff_dist 2 S).mp hS hne0
      have hsT : s ∈ T := hTS.symm ▸ Finset.mem_coe.mp hsS
      apply hdiff
      simp only [T, Finset.mem_union, Finset.mem_inter, L1', L2, L3',
        Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hsT
      rcases hsT with ⟨hsS', i, hi, rfl⟩ | ⟨_, j, rfl⟩ | ⟨_, l, hl, rfl⟩
      · have hi_ne0 : i ≠ ⟨0, by omega⟩ := fun h ↦ by
          have hv := congrArg Fin.val h; dsimp at hv; omega
        have hi_nei0 : i ≠ i₀ := fun h ↦ hu₀S (h ▸ hsS')
        have h0_nei₀ : (⟨0, by omega⟩ : Fin a) ≠ i₀ := fun h ↦ by
          have hv := congrArg Fin.val h; dsimp at hv; omega
        have hd0 : G.dist (.x i) (.x ⟨0, by omega⟩) = 2 := by
          rw [hdist]; simp [fig3DelDist, hi_ne0]
        have hdi₀ : G.dist (.x i) (.x i₀) = 2 := by
          rw [hdist]; simp [fig3DelDist, hi_nei0, h0_nei₀]
        rw [hd0, hdi₀]
      · have h0_nei₀ : (⟨0, by omega⟩ : Fin a) ≠ i₀ := fun h ↦ by
          have hv := congrArg Fin.val h; dsimp at hv; omega
        have hd0 : G.dist (.y j) (.x ⟨0, by omega⟩) = 3 := by
          rw [hdist]; simp [fig3DelDist]
        have hdi₀ : G.dist (.y j) (.x i₀) = 3 := by
          rw [hdist]; simp [fig3DelDist, h0_nei₀]
        rw [hd0, hdi₀]
      · have hd0 : G.dist (.z l) (.x ⟨0, by omega⟩) = 3 := by
          rw [hdist]; simp [fig3DelDist]; split_ifs <;> simp_all [Fin.ext_iff]
        have hdi₀ : G.dist (.z l) (.x i₀) = 4 := by
          rw [hdist]; simp [fig3DelDist]; split_ifs <;> simp_all [Fin.ext_iff]
        rw [hd0, hdi₀]; rfl

/-- **Remark 6.8(b)** (`\label{kdim_edge_deletion12}`, sharpness for `k = 2`): For `2 ≤ a, b, c`,
the graph `G = fig3Graph a b c` and edge `e = s(x_0, z_0)` satisfy
`dim_2(G - e) = dim_2(G) + 1`. -/
theorem kdim_edge_deletion12 {a b c : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) :
    ((fig3Graph a b c).deleteEdges {s(.x ⟨0, by omega⟩, .z ⟨0, by omega⟩)}).distKDim 2 =
      (fig3Graph a b c).distKDim 2 + 1 := by
  rw [distKDim_fig3Graph_del_edge ha hb hc le_rfl, distKDim_two_fig3Graph ha hb hc]
  omega

/-- **Remark 6.9 (sharpness of Proposition 6.7)**: For `3 ≤ a, c`, `2 ≤ b`, and `3 ≤ k`,
`(fig3Graph a b c).distKDim k = a + b + c - 5`, so `dim_k(G - e) = dim_k(G) + 2`. -/
theorem distKDim_fig3Graph_ge_three {a b c k : ℕ} (ha : 3 ≤ a) (hb : 2 ≤ b) (hc : 3 ≤ c)
    (hk : 3 ≤ k) :
    (fig3Graph a b c).distKDim k = a + b + c - 5 := by
  let G := fig3Graph a b c
  have hadj : G.Adj (.x ⟨0, by omega⟩) (.z ⟨0, by omega⟩) := by dsimp [G, fig3Graph]; simp
  have hconn : G.Connected :=
    (fig3Graph_del_connected (b := b) (by omega : 1 ≤ a) (by omega : 1 ≤ c)).mono (deleteEdges_le _)
  refine le_antisymm ?_ ?_
  · let Sx : Finset (Fig3Vert a b c) :=
      (Finset.univ.filter fun i : Fin a ↦ 2 ≤ i.1).image Fig3Vert.x
    let Sy : Finset (Fig3Vert a b c) :=
      (Finset.univ.filter fun i : Fin b ↦ 1 ≤ i.1).image Fig3Vert.y
    let Sz : Finset (Fig3Vert a b c) :=
      (Finset.univ.filter fun i : Fin c ↦ 2 ≤ i.1).image Fig3Vert.z
    let S : Finset (Fig3Vert a b c) := Sx ∪ (Sy ∪ Sz)
    have hgen : G.IsDistKResolvingSet k (S : Set (Fig3Vert a b c)) := by
      rw [hconn.isDistKResolvingSet_iff_dist]
      intro u w huw
      by_contra hall
      push Not at hall
      have hx2_mem : Fig3Vert.x ⟨2, by omega⟩ ∈ S :=
        Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨2, by omega⟩, by simp, rfl⟩)
      have hy1_mem : Fig3Vert.y ⟨1, by omega⟩ ∈ S :=
        Finset.mem_union_right _
          (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨1, by omega⟩, by simp, rfl⟩))
      have hz2_mem : Fig3Vert.z ⟨2, by omega⟩ ∈ S :=
        Finset.mem_union_right _
          (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨2, by omega⟩, by simp, rfl⟩))
      have hx2 : min (G.dist (.x ⟨2, by omega⟩) u) (k + 1) =
          min (G.dist (.x ⟨2, by omega⟩) w) (k + 1) := hall _ (Finset.mem_coe.mpr hx2_mem)
      have hy1 : min (G.dist (.y ⟨1, by omega⟩) u) (k + 1) =
          min (G.dist (.y ⟨1, by omega⟩) w) (k + 1) := hall _ (Finset.mem_coe.mpr hy1_mem)
      have hz2 : min (G.dist (.z ⟨2, by omega⟩) u) (k + 1) =
          min (G.dist (.z ⟨2, by omega⟩) w) (k + 1) := hall _ (Finset.mem_coe.mpr hz2_mem)
      have hself : ∀ s ∈ S, u = s ↔ w = s := fun s hs ↦
        eq_iff_of_dist_min_eq G hconn hall s (Finset.mem_coe.mpr hs)
      rw [fig3Graph_dist_x2 ha (by omega), fig3Graph_dist_x2 ha (by omega)] at hx2
      rw [fig3Graph_dist_y1 (by omega) hb (by omega),
        fig3Graph_dist_y1 (by omega) hb (by omega)] at hy1
      rw [fig3Graph_dist_z2 (by omega) hc, fig3Graph_dist_z2 (by omega) hc] at hz2
      simp only [Nat.min_def] at hx2 hy1 hz2
      have hpair_x : ∀ v : Fig3Vert a b c,
          (if (if v = .x ⟨2, by omega⟩ then 0 else match v with
              | .c0 => 1 | .c1 | .x _ => 2 | .c2 | .y _ => 3
              | .z i => if i.1 = 0 then 3 else 4) ≤ k + 1
            then if v = .x ⟨2, by omega⟩ then 0 else match v with
              | .c0 => 1 | .c1 | .x _ => 2 | .c2 | .y _ => 3
              | .z i => if i.1 = 0 then 3 else 4
            else k + 1) =
          if v = .x ⟨2, by omega⟩ then 0 else match v with
            | .c0 => 1 | .c1 | .x _ => 2 | .c2 | .y _ => 3
            | .z i => if i.1 = 0 then 3 else 4 := by
        intro v; cases v <;> simp only [Fig3Vert.x.injEq, reduceCtorEq, ↓reduceIte] <;>
          split_ifs <;> omega
      have hpair_y : ∀ v : Fig3Vert a b c,
          (if (if v = .y ⟨1, by omega⟩ then 0 else match v with
              | .c1 => 1 | .c0 | .c2 | .y _ => 2 | .x _ | .z _ => 3) ≤ k + 1
            then if v = .y ⟨1, by omega⟩ then 0 else match v with
              | .c1 => 1 | .c0 | .c2 | .y _ => 2 | .x _ | .z _ => 3
            else k + 1) =
          if v = .y ⟨1, by omega⟩ then 0 else match v with
            | .c1 => 1 | .c0 | .c2 | .y _ => 2 | .x _ | .z _ => 3 := by
        intro v; cases v <;> simp only [Fig3Vert.y.injEq, reduceCtorEq, ↓reduceIte] <;>
          split_ifs <;> omega
      have hpair_z : ∀ v : Fig3Vert a b c,
          (if (if v = .z ⟨2, by omega⟩ then 0 else match v with
              | .c2 => 1 | .c1 | .z _ => 2 | .c0 | .y _ => 3
              | .x i => if i.1 = 0 then 3 else 4) ≤ k + 1
            then if v = .z ⟨2, by omega⟩ then 0 else match v with
              | .c2 => 1 | .c1 | .z _ => 2 | .c0 | .y _ => 3
              | .x i => if i.1 = 0 then 3 else 4
            else k + 1) =
          if v = .z ⟨2, by omega⟩ then 0 else match v with
            | .c2 => 1 | .c1 | .z _ => 2 | .c0 | .y _ => 3
            | .x i => if i.1 = 0 then 3 else 4 := by
        intro v; cases v <;> simp only [Fig3Vert.z.injEq, reduceCtorEq, ↓reduceIte] <;>
          split_ifs <;> omega
      rw [hpair_x u, hpair_x w] at hx2
      rw [hpair_y u, hpair_y w] at hy1
      rw [hpair_z u, hpair_z w] at hz2
      cases u <;> cases w <;> simp only [reduceCtorEq, ↓reduceIte] at hx2 hy1 hz2
      all_goals try exact huw rfl
      all_goals try omega
      all_goals try (split_ifs at hx2 <;> omega)
      all_goals try (split_ifs at hy1 <;> omega)
      · rename_i i j
        by_cases hi2 : 2 ≤ i.1
        · exact absurd ((hself (.x i) (Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi2⟩, rfl⟩))).mp
            rfl) (fun h ↦ huw (by cases h; rfl))
        · by_cases hj2 : 2 ≤ j.1
          · exact absurd ((hself (.x j) (Finset.mem_union_left _
              (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj2⟩, rfl⟩))).mpr
              rfl) (fun h ↦ huw (by cases h; rfl))
          · by_cases hi0 : i.1 = 0 <;> by_cases hj0 : j.1 = 0
            · exact huw (by congr 1; ext; omega)
            · simp only [hi0, ↓reduceIte, hj0] at hz2; omega
            · simp only [hi0, ↓reduceIte, hj0] at hz2; omega
            · exact huw (by congr 1; ext; omega)
      · rename_i i j
        exact ne_of_ge_one_mem_eq_iff Fig3Vert.y (fun _ _ h ↦ by cases h; rfl) huw
          (fun r hr ↦ hself (.y r) (Finset.mem_union_right _ (Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩, rfl⟩))))
      · rename_i i j
        by_cases hi2 : 2 ≤ i.1
        · exact absurd ((hself (.z i) (Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi2⟩, rfl⟩)))).mp
            rfl) (fun h ↦ huw (by cases h; rfl))
        · by_cases hj2 : 2 ≤ j.1
          · exact absurd ((hself (.z j) (Finset.mem_union_right _ (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj2⟩, rfl⟩)))).mpr
              rfl) (fun h ↦ huw (by cases h; rfl))
          · by_cases hi0 : i.1 = 0 <;> by_cases hj0 : j.1 = 0
            · exact huw (by congr 1; ext; omega)
            · simp only [hi0, ↓reduceIte, hj0] at hx2; omega
            · simp only [hi0, ↓reduceIte, hj0] at hx2; omega
            · exact huw (by congr 1; ext; omega)
    have hcx : Sx.card ≤ a - 2 := by
      calc Sx.card ≤ (Finset.univ.filter fun i : Fin a ↦ 2 ≤ i.1).card := Finset.card_image_le
        _ = ((Finset.univ : Finset (Fin a)) \ {⟨0, by omega⟩, ⟨1, by omega⟩}).card := by
          congr 1; ext i; simp [Fin.ext_iff]; omega
        _ = a - 2 := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin,
            Finset.card_pair (by simp [Fin.ext_iff])]
    have hcy : Sy.card ≤ b - 1 := card_image_ge_one_le (by omega) Fig3Vert.y
    have hcz : Sz.card ≤ c - 2 := by
      calc Sz.card ≤ (Finset.univ.filter fun i : Fin c ↦ 2 ≤ i.1).card := Finset.card_image_le
        _ = ((Finset.univ : Finset (Fin c)) \ {⟨0, by omega⟩, ⟨1, by omega⟩}).card := by
          congr 1; ext i; simp [Fin.ext_iff]; omega
        _ = c - 2 := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin,
            Finset.card_pair (by simp [Fin.ext_iff])]
    calc G.distKDim k ≤ S.card := distKDim_le_of_isDistKResolvingSet hgen
      _ ≤ Sx.card + (Sy.card + Sz.card) :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _)
      _ ≤ a + b + c - 5 := by omega
  · have hbound := kdim_edge_deletion (fig3Graph a b c) hadj k
    have hdel := distKDim_fig3Graph_del_edge (a := a) (b := b) (c := c) (k := k)
      (by omega) hb (by omega) (by omega)
    rw [hdel] at hbound; omega

/-- **Remark 6.9** (`main.tex`, lines 794--805, sharpness of Proposition 6.7): For `3 ≤ a, c`,
`2 ≤ b`, and `3 ≤ k`, deleting `e = s(x_0, z_0)` from `fig3Graph a b c` satisfies
`dim_k(G - e) = dim_k(G) + 2`. -/
theorem kdim_edge_deletion_sharp {a b c k : ℕ} (ha : 3 ≤ a) (hb : 2 ≤ b) (hc : 3 ≤ c)
    (hk : 3 ≤ k) :
    ((fig3Graph a b c).deleteEdges {s(.x ⟨0, by omega⟩, .z ⟨0, by omega⟩)}).distKDim k =
      (fig3Graph a b c).distKDim k + 2 := by
  rw [distKDim_fig3Graph_del_edge (by omega) hb (by omega) (by omega),
    distKDim_fig3Graph_ge_three ha hb hc hk]
  omega

end FigureThree


end Papers.arxiv_2106_08303
