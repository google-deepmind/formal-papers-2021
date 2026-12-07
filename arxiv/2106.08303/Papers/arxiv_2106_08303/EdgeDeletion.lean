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
public import Papers.arxiv_2106_08303.VertexDeletion

/-!
# General Edge-Deletion Upper and Lower Bounds

Formalization of the general edge-deletion inequalities in Section 6 of Jesse
Geneson and Eunjeong Yi, *"The distance-$k$ dimension of graphs"* (`arXiv:2106.08303v2`,
`main.tex`, lines 756--791):

* **Theorem 6.5(a)**: `dim_edge_deletion_upper`.
* **Theorem 6.6**: `adim_edge_deletion`.
* **Proposition 6.7**: `kdim_edge_deletion`.
* **Remark 6.8(a) (`\label{kdim_edge_deletion12}`, upper bound)**: `kdim_edge_deletion_one` and
  `kdim_two_edge_deletion_of_aligned`.

## Formalization Notes

In Remark 6.8 (`main.tex`, lines 787–791, `arXiv:2106.08303v2`), the upper bound
$\dim_2(G - e) \le \dim_2(G) + 1$ holds when all $e$-dependent pairs in the proof traverse
$e = uw$ in a single direction (`kdim_two_edge_deletion_of_aligned`); without that orientation
condition, $\dim_2(G - e)$ can reach $\dim_2(G) + 2$ even when both $G$ and $G - e$ are
connected (see `Papers/arxiv_2106_08303/ErrataCounterexamples.lean` and
`README.md#formalization-notes`).
-/

@[expose] public section

namespace Papers.arxiv_2106_08303

open SimpleGraph Finset

section GeneralDeletion

variable {V : Type*}

private lemma walk_deleteEdges_or {G : SimpleGraph V} {u w a b : V} (p : G.Walk a b) :
    (G.deleteEdges {s(u, w)}).edist a b ≤ p.length ∨
      ((G.deleteEdges {s(u, w)}).edist a u + 1 +
        (G.deleteEdges {s(u, w)}).edist w b ≤ p.length) ∨
      ((G.deleteEdges {s(u, w)}).edist a w + 1 +
        (G.deleteEdges {s(u, w)}).edist u b ≤ p.length) := by
  let H := G.deleteEdges {s(u, w)}
  induction p with
  | nil => left; simp
  | @cons x y z hxy q ih =>
    rw [Walk.length_cons, Nat.cast_add, Nat.cast_one]
    by_cases hxe : s(x, y) ∈ ({s(u, w)} : Set (Sym2 V))
    · simp only [Set.mem_singleton_iff, Sym2.eq_iff] at hxe
      rcases hxe with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases ih with h1 | h2 | h3
        · right; left
          calc H.edist x x + 1 + H.edist y z = 1 + H.edist y z := by simp
            _ ≤ 1 + (q.length : ℕ∞) := add_le_add le_rfl h1
            _ = (q.length : ℕ∞) + 1 := add_comm _ _
        · right; left
          calc H.edist x x + 1 + H.edist y z = 1 + H.edist y z := by simp
            _ ≤ (H.edist y x + 1) + H.edist y z := by
                have h1 : (1 : ℕ∞) ≤ H.edist y x + 1 := by
                  rw [add_comm]; exact le_self_add
                exact add_le_add h1 le_rfl
            _ ≤ (q.length : ℕ∞) := h2
            _ ≤ (q.length : ℕ∞) + 1 := le_self_add
        · left
          calc H.edist x z ≤ 1 + H.edist x z := by rw [add_comm]; exact le_self_add
            _ = H.edist y y + 1 + H.edist x z := by simp
            _ ≤ (q.length : ℕ∞) := h3
            _ ≤ (q.length : ℕ∞) + 1 := le_self_add
      · rcases ih with h1 | h2 | h3
        · right; right
          calc H.edist x x + 1 + H.edist y z = 1 + H.edist y z := by simp
            _ ≤ 1 + (q.length : ℕ∞) := add_le_add le_rfl h1
            _ = (q.length : ℕ∞) + 1 := add_comm _ _
        · left
          calc H.edist x z ≤ 1 + H.edist x z := by rw [add_comm]; exact le_self_add
            _ = H.edist y y + 1 + H.edist x z := by simp
            _ ≤ (q.length : ℕ∞) := h2
            _ ≤ (q.length : ℕ∞) + 1 := le_self_add
        · right; right
          calc H.edist x x + 1 + H.edist y z = 1 + H.edist y z := by simp
            _ ≤ (H.edist y x + 1) + H.edist y z := by
                have h1 : (1 : ℕ∞) ≤ H.edist y x + 1 := by
                  rw [add_comm]; exact le_self_add
                exact add_le_add h1 le_rfl
            _ ≤ (q.length : ℕ∞) := h3
            _ ≤ (q.length : ℕ∞) + 1 := le_self_add
    · have hadjH : H.Adj x y := deleteEdges_adj.mpr ⟨hxy, hxe⟩
      have hxy1 : H.edist x y = 1 := edist_eq_one_iff_adj.mpr hadjH
      rcases ih with h1 | h2 | h3
      · left
        calc H.edist x z ≤ H.edist x y + H.edist y z := H.edist_triangle
          _ = 1 + H.edist y z := by rw [hxy1]
          _ ≤ 1 + (q.length : ℕ∞) := add_le_add le_rfl h1
          _ = (q.length : ℕ∞) + 1 := add_comm _ _
      · right; left
        calc H.edist x u + 1 + H.edist w z
            ≤ (H.edist x y + H.edist y u) + 1 + H.edist w z :=
              add_le_add (add_le_add H.edist_triangle le_rfl) le_rfl
          _ = 1 + (H.edist y u + 1 + H.edist w z) := by rw [hxy1]; ac_rfl
          _ ≤ 1 + (q.length : ℕ∞) := add_le_add le_rfl h2
          _ = (q.length : ℕ∞) + 1 := add_comm _ _
      · right; right
        calc H.edist x w + 1 + H.edist u z
            ≤ (H.edist x y + H.edist y w) + 1 + H.edist u z :=
              add_le_add (add_le_add H.edist_triangle le_rfl) le_rfl
          _ = 1 + (H.edist y w + 1 + H.edist u z) := by rw [hxy1]; ac_rfl
          _ ≤ 1 + (q.length : ℕ∞) := add_le_add le_rfl h3
          _ = (q.length : ℕ∞) + 1 := add_comm _ _

private lemma edist_eq_min_deleteEdges {G : SimpleGraph V} {u w : V} (hadj : G.Adj u w)
    (a b : V) :
    G.edist a b =
      min ((G.deleteEdges {s(u, w)}).edist a b)
        (min ((G.deleteEdges {s(u, w)}).edist a u + 1 + (G.deleteEdges {s(u, w)}).edist w b)
          ((G.deleteEdges {s(u, w)}).edist a w + 1 + (G.deleteEdges {s(u, w)}).edist u b)) := by
  let H := G.deleteEdges {s(u, w)}
  have hleG : H ≤ G := deleteEdges_le _
  have hmono : ∀ x y : V, G.edist x y ≤ H.edist x y := fun x y ↦ edist_anti hleG
  refine le_antisymm ?_ ?_
  · refine le_min (hmono a b) (le_min ?_ ?_)
    · calc G.edist a b ≤ G.edist a u + G.edist u b := G.edist_triangle
        _ ≤ G.edist a u + (G.edist u w + G.edist w b) := add_le_add le_rfl G.edist_triangle
        _ = G.edist a u + 1 + G.edist w b := by rw [edist_eq_one_iff_adj.mpr hadj, add_assoc]
        _ ≤ H.edist a u + 1 + H.edist w b :=
          add_le_add (add_le_add (hmono a u) le_rfl) (hmono w b)
    · calc G.edist a b ≤ G.edist a w + G.edist w b := G.edist_triangle
        _ ≤ G.edist a w + (G.edist w u + G.edist u b) := add_le_add le_rfl G.edist_triangle
        _ = G.edist a w + 1 + G.edist u b := by rw [edist_eq_one_iff_adj.mpr hadj.symm, add_assoc]
        _ ≤ H.edist a w + 1 + H.edist u b :=
          add_le_add (add_le_add (hmono a w) le_rfl) (hmono u b)
  · by_cases hreach : G.Reachable a b
    · obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
      rw [← hreach.coe_dist_eq_edist, ← hp]
      rcases walk_deleteEdges_or (u := u) (w := w) p with h1 | h2 | h3
      · exact (min_le_left _ _).trans h1
      · exact (min_le_right _ _).trans ((min_le_left _ _).trans h2)
      · exact (min_le_right _ _).trans ((min_le_right _ _).trans h3)
    · rw [edist_eq_top_of_not_reachable hreach]
      exact le_top

private lemma enat_coe_min (m n : ℕ) : min (m : ℕ∞) (n : ℕ∞) = ((min m n : ℕ) : ℕ∞) := by
  rcases le_total m n with h | h
  · rw [min_eq_left h, min_eq_left (Nat.cast_le.mpr h)]
  · rw [min_eq_right h, min_eq_right (Nat.cast_le.mpr h)]

private lemma enat_coe_add (m n : ℕ) : (m : ℕ∞) + (n : ℕ∞) = ((m + n : ℕ) : ℕ∞) := rfl

private lemma min_add_one_add_min_eq (a b : ℕ∞) (c : ℕ) :
    min (min a (c : ℕ∞) + 1 + min b (c : ℕ∞)) (c : ℕ∞) = min (a + 1 + b) (c : ℕ∞) := by
  cases a using ENat.recTopCoe with
  | top =>
    cases b using ENat.recTopCoe with
    | top => simp
    | coe c =>
      simp only [top_add, min_top_left, min_eq_right_iff]
      exact le_self_add.trans le_self_add
  | coe m =>
    cases b using ENat.recTopCoe with
    | top => simp
    | coe n =>
      change min (min (m : ℕ∞) (c : ℕ∞) + (1 : ℕ) + min (n : ℕ∞) (c : ℕ∞)) (c : ℕ∞) =
        min ((m : ℕ∞) + (1 : ℕ) + (n : ℕ∞)) (c : ℕ∞)
      simp only [enat_coe_min, enat_coe_add, Nat.cast_inj]
      omega

private lemma edistK_eq_min_deleteEdges {G : SimpleGraph V} {u w : V} (hadj : G.Adj u w)
    (k : ℕ) (z x : V) :
    G.edistK k z x =
      min ((G.deleteEdges {s(u, w)}).edistK k z x)
        (min (min ((G.deleteEdges {s(u, w)}).edistK k u x + 1 +
                (G.deleteEdges {s(u, w)}).edistK k w z) ((k + 1 : ℕ) : ℕ∞))
          (min ((G.deleteEdges {s(u, w)}).edistK k w x + 1 +
                (G.deleteEdges {s(u, w)}).edistK k u z) ((k + 1 : ℕ) : ℕ∞))) := by
  let H := G.deleteEdges {s(u, w)}
  rw [edistK_def, edist_eq_min_deleteEdges hadj z x]
  have h1 : min (min (H.edist z x)
        (min (H.edist z u + 1 + H.edist w x) (H.edist z w + 1 + H.edist u x)))
      ((k + 1 : ℕ) : ℕ∞) =
      min (min (H.edist z x) ((k + 1 : ℕ) : ℕ∞))
        (min (min (H.edist z w + 1 + H.edist u x) ((k + 1 : ℕ) : ℕ∞))
          (min (H.edist z u + 1 + H.edist w x) ((k + 1 : ℕ) : ℕ∞))) := by
    have hassoc : ∀ p q r : ℕ∞,
        min (min p (min q r)) ((k + 1 : ℕ) : ℕ∞) =
          min (min p ((k + 1 : ℕ) : ℕ∞))
            (min (min r ((k + 1 : ℕ) : ℕ∞)) (min q ((k + 1 : ℕ) : ℕ∞))) := fun p q r ↦ by
      cases p using ENat.recTopCoe <;> cases q using ENat.recTopCoe <;>
        cases r using ENat.recTopCoe <;>
        simp only [min_top_left, min_top_right, enat_coe_min, Nat.cast_inj] <;> omega
    exact hassoc _ _ _
  rw [h1]
  have h2 : min (H.edist z x) ((k + 1 : ℕ) : ℕ∞) = H.edistK k z x := rfl
  have h3 : min (H.edist z w + 1 + H.edist u x) ((k + 1 : ℕ) : ℕ∞) =
      min (H.edistK k u x + 1 + H.edistK k w z) ((k + 1 : ℕ) : ℕ∞) := by
    rw [H.edist_comm (u := z) (v := w), ← min_add_one_add_min_eq]
    simp only [edistK_def, add_comm]
    ac_rfl
  have h4 : min (H.edist z u + 1 + H.edist w x) ((k + 1 : ℕ) : ℕ∞) =
      min (H.edistK k w x + 1 + H.edistK k u z) ((k + 1 : ℕ) : ℕ∞) := by
    rw [H.edist_comm (u := z) (v := u), ← min_add_one_add_min_eq]
    simp only [edistK_def, add_comm]
    ac_rfl
  rw [h2, h3, h4]

/-- **Theorem 6.5(a)**: For any finite graph `G` and any edge
`e = s(u, w)`, `(G.deleteEdges {s(u, w)}).metricDim ≤ G.metricDim + 2`. -/
theorem dim_edge_deletion_upper [Finite V] (G : SimpleGraph V) {u w : V} (hadj : G.Adj u w) :
    (G.deleteEdges {s(u, w)}).metricDim ≤ G.metricDim + 2 := by
  classical
  let H := G.deleteEdges {s(u, w)}
  obtain ⟨S, hcard, hS⟩ := G.exists_finset_card_eq_metricDim
  let S' : Finset V := insert u (insert w S)
  have hgen : H.IsMetricGenerator (S' : Set V) := by
    intro x y hxy
    by_contra hall
    push Not at hall
    have hux : H.edist u x = H.edist u y := hall u (by simp [S'])
    have hwx : H.edist w x = H.edist w y := hall w (by simp [S'])
    obtain ⟨z, hzS, hdiff⟩ := hS hxy
    have hzx : H.edist z x = H.edist z y := hall z (by simp [S', Finset.mem_coe.mp hzS])
    apply hdiff
    rw [edist_eq_min_deleteEdges hadj z x, edist_eq_min_deleteEdges hadj z y]
    dsimp only [H] at hux hwx hzx
    rw [edist_comm (u := z) (v := u), edist_comm (u := z) (v := w), hzx, hux, hwx]
  calc H.metricDim ≤ S'.card := metricDim_le_of_isMetricGenerator hgen
    _ ≤ (insert w S).card + 1 := Finset.card_insert_le u _
    _ ≤ S.card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le w S) 1
    _ = G.metricDim + 2 := by rw [hcard]

/-- **Proposition 6.7**: For any `k : ℕ`, any finite graph `G`,
and any edge `e = s(u, w)`, `(G.deleteEdges {s(u, w)}).distKDim k ≤ G.distKDim k + 2`. -/
theorem kdim_edge_deletion [Finite V] (G : SimpleGraph V) {u w : V} (hadj : G.Adj u w) (k : ℕ) :
    (G.deleteEdges {s(u, w)}).distKDim k ≤ G.distKDim k + 2 := by
  classical
  let H := G.deleteEdges {s(u, w)}
  obtain ⟨S, hcard, hS⟩ := G.exists_finset_card_eq_distKDim k
  let S' : Finset V := insert u (insert w S)
  have hgen : H.IsDistKResolvingSet k (S' : Set V) := by
    intro x y hxy
    by_contra hall
    push Not at hall
    have hux : H.edistK k u x = H.edistK k u y := hall u (by simp [S'])
    have hwx : H.edistK k w x = H.edistK k w y := hall w (by simp [S'])
    obtain ⟨z, hzS, hdiff⟩ := hS hxy
    have hzx : H.edistK k z x = H.edistK k z y := hall z (by simp [S', Finset.mem_coe.mp hzS])
    apply hdiff
    rw [edistK_eq_min_deleteEdges hadj k z x, edistK_eq_min_deleteEdges hadj k z y,
      hzx, hux, hwx]
  calc H.distKDim k ≤ S'.card := distKDim_le_of_isDistKResolvingSet hgen
    _ ≤ (insert w S).card + 1 := Finset.card_insert_le u _
    _ ≤ S.card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le w S) 1
    _ = G.distKDim k + 2 := by rw [hcard]

private lemma edistK_two_eq_of_adj_and_eq {G : SimpleGraph V} {u w z₁ a b : V}
    (hadj : G.Adj u w) (huz : (G.deleteEdges {s(u, w)}).Adj u z₁)
    (hua : (G.deleteEdges {s(u, w)}).edistK 2 u a = (G.deleteEdges {s(u, w)}).edistK 2 u b)
    (hwa : (G.deleteEdges {s(u, w)}).edistK 2 w a = (G.deleteEdges {s(u, w)}).edistK 2 w b)
    (hza : G.edistK 2 z₁ a = G.edistK 2 z₁ b) :
    (G.deleteEdges {s(u, w)}).edistK 2 z₁ a = (G.deleteEdges {s(u, w)}).edistK 2 z₁ b := by
  let H := G.deleteEdges {s(u, w)}
  have huz1 : H.distK 2 u z₁ = 1 := by
    rw [← Nat.cast_inj (R := ℕ∞), H.coe_distK_eq_edistK, edistK_def,
      edist_eq_one_iff_adj.mpr huz]
    decide
  have htri_a : H.distK 2 z₁ a ≤ 1 + H.distK 2 u a := by
    calc H.distK 2 z₁ a ≤ H.distK 2 z₁ u + H.distK 2 u a := H.distK_triangle 2 z₁ u a
      _ = 1 + H.distK 2 u a := by rw [H.distK_comm 2 z₁ u, huz1]
  have htri_b : H.distK 2 z₁ b ≤ 1 + H.distK 2 u b := by
    calc H.distK 2 z₁ b ≤ H.distK 2 z₁ u + H.distK 2 u b := H.distK_triangle 2 z₁ u b
      _ = 1 + H.distK 2 u b := by rw [H.distK_comm 2 z₁ u, huz1]
  rw [← H.coe_distK_eq_edistK, ← H.coe_distK_eq_edistK, Nat.cast_inj] at hua hwa ⊢
  rw [edistK_eq_min_deleteEdges hadj 2 z₁ a, edistK_eq_min_deleteEdges hadj 2 z₁ b] at hza
  rw [← H.coe_distK_eq_edistK 2 z₁ a, ← H.coe_distK_eq_edistK 2 z₁ b,
    ← H.coe_distK_eq_edistK 2 u a, ← H.coe_distK_eq_edistK 2 u b,
    ← H.coe_distK_eq_edistK 2 w a, ← H.coe_distK_eq_edistK 2 w b,
    ← H.coe_distK_eq_edistK 2 w z₁, ← H.coe_distK_eq_edistK 2 u z₁, huz1] at hza
  change min ((H.distK 2 z₁ a : ℕ) : ℕ∞)
      (min (min ((H.distK 2 u a : ℕ∞) + (1 : ℕ) + H.distK 2 w z₁) ((3 : ℕ) : ℕ∞))
        (min ((H.distK 2 w a : ℕ∞) + (1 : ℕ) + (1 : ℕ)) ((3 : ℕ) : ℕ∞))) =
    min ((H.distK 2 z₁ b : ℕ) : ℕ∞)
      (min (min ((H.distK 2 u b : ℕ∞) + (1 : ℕ) + H.distK 2 w z₁) ((3 : ℕ) : ℕ∞))
        (min ((H.distK 2 w b : ℕ∞) + (1 : ℕ) + (1 : ℕ)) ((3 : ℕ) : ℕ∞))) at hza
  simp only [enat_coe_add, enat_coe_min, Nat.cast_inj] at hza
  have hle_a : H.distK 2 z₁ a ≤ 3 := H.distK_le_add_one 2 z₁ a
  have hle_b : H.distK 2 z₁ b ≤ 3 := H.distK_le_add_one 2 z₁ b
  by_cases hdu0 : H.distK 2 u b = 0
  · have hub : u = b := (H.distK_eq_zero_iff 2).mp hdu0
    have hua0 : u = a := (H.distK_eq_zero_iff 2).mp (hua.trans hdu0)
    subst hua0; subst hub; rfl
  · by_cases hdw0 : H.distK 2 w b = 0
    · have hwb : w = b := (H.distK_eq_zero_iff 2).mp hdw0
      have hwa0 : w = a := (H.distK_eq_zero_iff 2).mp (hwa.trans hdw0)
      subst hwa0; subst hwb; rfl
    · omega

private lemma distK_eq_one_iff (H : SimpleGraph V) {k : ℕ} (hk : 1 ≤ k) (a b : V) :
    H.distK k a b = 1 ↔ H.Adj a b := by
  rw [← Nat.cast_inj (R := ℕ∞), H.coe_distK_eq_edistK, edistK_def]
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [edist_eq_one_iff_adj.mpr h]⟩
  have hne : a ≠ b := fun heq ↦ by subst heq; simp at h
  have hle1 : H.edist a b ≤ 1 := by
    rcases le_total (H.edist a b) ((k + 1 : ℕ) : ℕ∞) with h1 | h2
    · rw [min_eq_left h1] at h; exact h.le
    · rw [min_eq_right h2] at h; norm_cast at h; omega
  exact edist_eq_one_iff_adj.mp (le_antisymm hle1 (Order.one_le_iff_pos.mpr (edist_pos_of_ne hne)))

private lemma isDistKResolvingSet_insert_two [DecidableEq V] {G : SimpleGraph V} {u w : V}
    (hadj : G.Adj u w) {k : ℕ} {S : Finset V} (hS : G.IsDistKResolvingSet k (S : Set V)) :
    (G.deleteEdges {s(u, w)}).IsDistKResolvingSet k
      ((insert u (insert w S) : Finset V) : Set V) := by
  let H := G.deleteEdges {s(u, w)}
  intro x y hxy
  by_contra hall
  push Not at hall
  have hux : H.edistK k u x = H.edistK k u y := hall u (by simp)
  have hwx : H.edistK k w x = H.edistK k w y := hall w (by simp)
  obtain ⟨z, hzS, hdiff⟩ := hS hxy
  have hzx : H.edistK k z x = H.edistK k z y := hall z (by simp [Finset.mem_coe.mp hzS])
  apply hdiff
  rw [edistK_eq_min_deleteEdges hadj k z x, edistK_eq_min_deleteEdges hadj k z y, hzx, hux, hwx]

/-- **Remark 6.8** (`\label{kdim_edge_deletion12}`, `k = 1`): For any finite graph `G` and any edge
`e = s(u, w)`, `(G.deleteEdges {s(u, w)}).distKDim 1 ≤ G.distKDim 1 + 1`. -/
theorem kdim_edge_deletion_one [Finite V] (G : SimpleGraph V) {u w : V} (hadj : G.Adj u w) :
    (G.deleteEdges {s(u, w)}).distKDim 1 ≤ G.distKDim 1 + 1 := by
  classical
  let H := G.deleteEdges {s(u, w)}
  obtain ⟨S, hcard, hS⟩ := G.exists_finset_card_eq_distKDim 1
  by_cases hSu : H.IsDistKResolvingSet 1 ((insert u S : Finset V) : Set V)
  · calc H.distKDim 1 ≤ (insert u S).card := distKDim_le_of_isDistKResolvingSet hSu
      _ ≤ S.card + 1 := Finset.card_insert_le u S
      _ = G.distKDim 1 + 1 := by rw [hcard]
  · obtain ⟨x₁, y₁, hxy₁, hall₁⟩ := by
      have h := hSu; rw [isDistKResolvingSet_def] at h; push Not at h; exact h
    obtain ⟨z₁, hz₁S, hdiff₁⟩ := hS hxy₁
    have hzx₁ : H.edistK 1 z₁ x₁ = H.edistK 1 z₁ y₁ := hall₁ z₁ (by simp [Finset.mem_coe.mp hz₁S])
    have heq_of_ne_pair : ∀ {a b : V}, s(a, b) ≠ s(u, w) → G.edistK 1 a b = H.edistK 1 a b := by
      intro a b hne
      rcases eq_or_ne a b with rfl | hab
      · simp
      · by_cases hadj_ab : G.Adj a b
        · rw [(edistK_one_eq_one_iff G a b).mpr hadj_ab,
            (edistK_one_eq_one_iff H a b).mpr (deleteEdges_adj.mpr ⟨hadj_ab, hne⟩)]
        · rw [(edistK_one_eq_two_iff G a b).mpr ⟨hab, hadj_ab⟩,
            (edistK_one_eq_two_iff H a b).mpr ⟨hab, fun h ↦ hadj_ab (deleteEdges_adj.mp h).1⟩]
    have hz₁_uw : z₁ = u ∨ z₁ = w := by
      by_contra hnot
      push Not at hnot
      have hp1 : s(z₁, x₁) ≠ s(u, w) := by
        intro heq
        have hmem : z₁ ∈ s(u, w) := heq ▸ (by simp : z₁ ∈ s(z₁, x₁))
        simp only [Sym2.mem_iff] at hmem
        exact hmem.elim hnot.1 hnot.2
      have hp2 : s(z₁, y₁) ≠ s(u, w) := by
        intro heq
        have hmem : z₁ ∈ s(u, w) := heq ▸ (by simp : z₁ ∈ s(z₁, y₁))
        simp only [Sym2.mem_iff] at hmem
        exact hmem.elim hnot.1 hnot.2
      exact hdiff₁ ((heq_of_ne_pair hp1).trans (hzx₁.trans (heq_of_ne_pair hp2).symm))
    rcases hz₁_uw with hzu | hzw
    · have huS : u ∈ S := hzu ▸ Finset.mem_coe.mp hz₁S
      have hgen2 : H.IsDistKResolvingSet 1 ((insert w S : Finset V) : Set V) := by
        have heq : insert u (insert w S) = insert w S :=
          Finset.insert_eq_of_mem (Finset.mem_insert_of_mem huS)
        rw [← heq]
        exact isDistKResolvingSet_insert_two hadj hS
      calc H.distKDim 1 ≤ (insert w S).card := distKDim_le_of_isDistKResolvingSet hgen2
        _ ≤ S.card + 1 := Finset.card_insert_le w S
        _ = G.distKDim 1 + 1 := by rw [hcard]
    · have hwS : w ∈ S := hzw ▸ Finset.mem_coe.mp hz₁S
      have hgen2 : H.IsDistKResolvingSet 1 ((insert u S : Finset V) : Set V) := by
        have heq : insert u (insert w S) = insert u S := by
          rw [Finset.insert_comm u w S]
          exact Finset.insert_eq_of_mem (Finset.mem_insert_of_mem hwS)
        rw [← heq]
        exact isDistKResolvingSet_insert_two hadj hS
      exact absurd hgen2 hSu

private lemma distK_le_deleteEdges (G : SimpleGraph V) (u w : V) (k : ℕ) (a b : V) :
    G.distK k a b ≤ (G.deleteEdges {s(u, w)}).distK k a b := by
  rw [← Nat.cast_le (α := ℕ∞), G.coe_distK_eq_edistK,
    (G.deleteEdges {s(u, w)}).coe_distK_eq_edistK, edistK_def, edistK_def]
  exact min_le_min (edist_anti (deleteEdges_le _)) le_rfl

private lemma distK_two_eq_min_deleteEdges {G : SimpleGraph V} {u w : V} (hadj : G.Adj u w)
    (z x : V) :
    G.distK 2 z x =
      min ((G.deleteEdges {s(u, w)}).distK 2 z x)
        (min ((G.deleteEdges {s(u, w)}).distK 2 u x + 1 +
                (G.deleteEdges {s(u, w)}).distK 2 w z)
          ((G.deleteEdges {s(u, w)}).distK 2 w x + 1 +
                (G.deleteEdges {s(u, w)}).distK 2 u z)) := by
  let H := G.deleteEdges {s(u, w)}
  have h := edistK_eq_min_deleteEdges hadj 2 z x
  rw [← G.coe_distK_eq_edistK 2 z x, ← H.coe_distK_eq_edistK 2 z x,
    ← H.coe_distK_eq_edistK 2 u x, ← H.coe_distK_eq_edistK 2 w z,
    ← H.coe_distK_eq_edistK 2 w x, ← H.coe_distK_eq_edistK 2 u z] at h
  change ((G.distK 2 z x : ℕ) : ℕ∞) =
    min ((H.distK 2 z x : ℕ) : ℕ∞)
      (min (min ((H.distK 2 u x : ℕ∞) + (1 : ℕ) + H.distK 2 w z) ((3 : ℕ) : ℕ∞))
        (min ((H.distK 2 w x : ℕ∞) + (1 : ℕ) + H.distK 2 u z) ((3 : ℕ) : ℕ∞))) at h
  simp only [enat_coe_add, enat_coe_min, Nat.cast_inj] at h
  have hle : H.distK 2 z x ≤ 3 := H.distK_le_add_one 2 z x
  dsimp only [H] at h hle ⊢
  omega

/-- **Remark 6.8** (`\label{kdim_edge_deletion12}`, `k = 2` aligned traversal): For a finite
graph `G`, an edge `e = s(u, w)`, and a minimum distance-`2` resolving set `S` of `G`, if every
pair `(x, z)` with `z ∈ S` whose distance-`2` value increases upon deleting `e` satisfies the
single-orientation geodesic condition `G.distK 2 x u < G.distK 2 x w` assumed in Remark 6.8, then
`insert u S` is a distance-`2` resolving set of `G.deleteEdges {s(u, w)}` and
`(G.deleteEdges {s(u, w)}).distKDim 2 ≤ G.distKDim 2 + 1`. -/
theorem kdim_two_edge_deletion_of_aligned (G : SimpleGraph V) {u w : V}
    (hadj : G.Adj u w) (S : Finset V) (hcard : S.card = G.distKDim 2)
    (hS : G.IsDistKResolvingSet 2 (S : Set V))
    (horient : ∀ x z : V, z ∈ S →
      G.distK 2 x z ≠ (G.deleteEdges {s(u, w)}).distK 2 x z →
      G.distK 2 x u < G.distK 2 x w) :
    (G.deleteEdges {s(u, w)}).distKDim 2 ≤ G.distKDim 2 + 1 := by
  classical
  let H := G.deleteEdges {s(u, w)}
  have hgen : H.IsDistKResolvingSet 2 ((insert u S : Finset V) : Set V) := by
    rw [H.isDistKResolvingSet_iff_distK]
    intro x y hxy
    by_contra hall
    push Not at hall
    have hux : H.distK 2 x u = H.distK 2 y u := by
      rw [H.distK_comm 2 x u, H.distK_comm 2 y u]
      exact hall u (by simp)
    obtain ⟨z, hzS_coe, hdiff⟩ := (G.isDistKResolvingSet_iff_distK 2 _).mp hS hxy
    rw [G.distK_comm 2 z x, G.distK_comm 2 z y] at hdiff
    have hzS : z ∈ S := Finset.mem_coe.mp hzS_coe
    have hzx : H.distK 2 x z = H.distK 2 y z := by
      rw [H.distK_comm 2 x z, H.distK_comm 2 y z]
      exact hall z (by simp [hzS])
    have hdecomp : ∀ a : V,
        G.distK 2 a z ≠ (G.deleteEdges {s(u, w)}).distK 2 a z →
        G.distK 2 a z =
          (G.deleteEdges {s(u, w)}).distK 2 a u + 1 + (G.deleteEdges {s(u, w)}).distK 2 w z := by
      intro a ha
      have hlt : G.distK 2 a u < G.distK 2 a w := horient a z hzS ha
      have hmin := distK_two_eq_min_deleteEdges hadj z a
      rw [G.distK_comm 2 z a, H.distK_comm 2 z a,
        H.distK_comm 2 u a, H.distK_comm 2 w a] at hmin
      have hmono_u : G.distK 2 a u ≤ H.distK 2 a u := distK_le_deleteEdges G u w 2 a u
      have hmono_w : G.distK 2 a w ≤ H.distK 2 a w := distK_le_deleteEdges G u w 2 a w
      have hleH : H.distK 2 a z ≤ 3 := H.distK_le_add_one 2 a z
      dsimp only [H] at hmin ha hmono_u hmono_w hleH ⊢
      by_cases hbranch : G.distK 2 a z =
          (G.deleteEdges {s(u, w)}).distK 2 a w + 1 + (G.deleteEdges {s(u, w)}).distK 2 u z
      · have hwu : (G.deleteEdges {s(u, w)}).distK 2 a w ≤ 1 := by omega
        have huz0 : (G.deleteEdges {s(u, w)}).distK 2 u z = 0 := by omega
        have hgau0 : G.distK 2 a u = 0 := by omega
        have hau : a = u := (G.distK_eq_zero_iff 2).mp hgau0
        rw [hau] at hmin hbranch ⊢
        have huu0 : (G.deleteEdges {s(u, w)}).distK 2 u u = 0 :=
          (G.deleteEdges {s(u, w)}).distK_self 2 u
        omega
      · omega
    have huz : G.distK 2 u z ≤ 1 + H.distK 2 w z := by
      calc G.distK 2 u z ≤ G.distK 2 u w + G.distK 2 w z := G.distK_triangle 2 u w z
        _ ≤ 1 + H.distK 2 w z := by
          rw [(distK_eq_one_iff G (by decide) u w).mpr hadj]
          exact add_le_add le_rfl (distK_le_deleteEdges G u w 2 w z)
    dsimp only [H] at hux hzx huz
    by_cases hx_eq : G.distK 2 x z = (G.deleteEdges {s(u, w)}).distK 2 x z
    · by_cases hy_eq : G.distK 2 y z = (G.deleteEdges {s(u, w)}).distK 2 y z
      · exact hdiff (hx_eq.trans (hzx.trans hy_eq.symm))
      · have hy_d := hdecomp y hy_eq
        have htri : G.distK 2 x z ≤ G.distK 2 x u + G.distK 2 u z := G.distK_triangle 2 x u z
        have hmono_xu : G.distK 2 x u ≤ (G.deleteEdges {s(u, w)}).distK 2 x u :=
          distK_le_deleteEdges G u w 2 x u
        have hmono_yz : G.distK 2 y z ≤ (G.deleteEdges {s(u, w)}).distK 2 y z :=
          distK_le_deleteEdges G u w 2 y z
        omega
    · have hx_d := hdecomp x hx_eq
      by_cases hy_eq : G.distK 2 y z = (G.deleteEdges {s(u, w)}).distK 2 y z
      · have htri : G.distK 2 y z ≤ G.distK 2 y u + G.distK 2 u z := G.distK_triangle 2 y u z
        have hmono_yu : G.distK 2 y u ≤ (G.deleteEdges {s(u, w)}).distK 2 y u :=
          distK_le_deleteEdges G u w 2 y u
        have hmono_xz : G.distK 2 x z ≤ (G.deleteEdges {s(u, w)}).distK 2 x z :=
          distK_le_deleteEdges G u w 2 x z
        omega
      · have hy_d := hdecomp y hy_eq
        omega
  calc H.distKDim 2 ≤ (insert u S).card := distKDim_le_of_isDistKResolvingSet hgen
    _ ≤ S.card + 1 := Finset.card_insert_le u S
    _ = G.distKDim 2 + 1 := by rw [hcard]

private lemma adim_edge_deletion_lower [Finite V] (G : SimpleGraph V) {u w : V} (hadj : G.Adj u w) :
    G.distKDim 1 ≤ (G.deleteEdges {s(u, w)}).distKDim 1 + 1 := by
  classical
  let H := G.deleteEdges {s(u, w)}
  obtain ⟨S, hcard, hS⟩ := H.exists_finset_card_eq_distKDim 1
  have hed_eq_of_ne : ∀ {z v : V}, s(z, v) ≠ s(u, w) → G.edistK 1 z v = H.edistK 1 z v := by
    intro z v hne_pair
    rcases eq_or_ne z v with rfl | hzv
    · simp
    · by_cases hadj_zv : G.Adj z v
      · rw [(edistK_one_eq_one_iff G z v).mpr hadj_zv,
          (edistK_one_eq_one_iff H z v).mpr (deleteEdges_adj.mpr ⟨hadj_zv, hne_pair⟩)]
      · rw [(edistK_one_eq_two_iff G z v).mpr ⟨hzv, hadj_zv⟩,
          (edistK_one_eq_two_iff H z v).mpr ⟨hzv, fun h ↦ hadj_zv (deleteEdges_adj.mp h).1⟩]
  have hres_of_notMem : ∀ {a : V}, (a = u ∨ a = w) → a ∉ S →
      G.IsDistKResolvingSet 1 ((insert a S : Finset V) : Set V) := by
    intro a haw haS x y hxy
    by_contra hall
    push Not at hall
    have hax : G.edistK 1 a x = G.edistK 1 a y := hall a (by simp)
    have hxa : x ≠ a := fun h ↦ by
      rw [h, G.edistK_self] at hax
      exact hxy (h.trans ((G.edistK_eq_zero_iff 1).mp hax.symm))
    have hya : y ≠ a := fun h ↦ by
      rw [h, G.edistK_self] at hax
      exact hxy (((G.edistK_eq_zero_iff 1).mp hax).symm.trans h.symm)
    obtain ⟨z, hzS, hdiff⟩ := hS hxy
    have hza : z ≠ a := fun h ↦ haS (h ▸ Finset.mem_coe.mp hzS)
    have hpair_x : s(z, x) ≠ s(u, w) := by
      intro heq
      have hmem : a ∈ s(u, w) := by rcases haw with rfl | rfl <;> simp
      rw [← heq, Sym2.mem_iff] at hmem
      exact hmem.elim (fun h ↦ hza h.symm) (fun h ↦ hxa h.symm)
    have hpair_y : s(z, y) ≠ s(u, w) := by
      intro heq
      have hmem : a ∈ s(u, w) := by rcases haw with rfl | rfl <;> simp
      rw [← heq, Sym2.mem_iff] at hmem
      exact hmem.elim (fun h ↦ hza h.symm) (fun h ↦ hya h.symm)
    exact hdiff ((hed_eq_of_ne hpair_x).symm.trans
      ((hall z (by simp [Finset.mem_coe.mp hzS])).trans (hed_eq_of_ne hpair_y)))
  by_cases huS : u ∈ S
  · by_cases hwS : w ∈ S
    · have hgen : G.IsDistKResolvingSet 1 (S : Set V) := by
        intro x y hxy
        by_contra hall
        push Not at hall
        have hxu : x ≠ u := fun h ↦ by
          have h0 := hall u (Finset.mem_coe.mpr huS)
          rw [h, G.edistK_self] at h0
          exact hxy (h.trans ((G.edistK_eq_zero_iff 1).mp h0.symm))
        have hyu : y ≠ u := fun h ↦ by
          have h0 := hall u (Finset.mem_coe.mpr huS)
          rw [h, G.edistK_self] at h0
          exact hxy (((G.edistK_eq_zero_iff 1).mp h0).symm.trans h.symm)
        have hxw : x ≠ w := fun h ↦ by
          have h0 := hall w (Finset.mem_coe.mpr hwS)
          rw [h, G.edistK_self] at h0
          exact hxy (h.trans ((G.edistK_eq_zero_iff 1).mp h0.symm))
        have hyw : y ≠ w := fun h ↦ by
          have h0 := hall w (Finset.mem_coe.mpr hwS)
          rw [h, G.edistK_self] at h0
          exact hxy (((G.edistK_eq_zero_iff 1).mp h0).symm.trans h.symm)
        obtain ⟨z, hzS, hdiff⟩ := hS hxy
        have hpair_x : s(z, x) ≠ s(u, w) := by
          intro heq
          have hmem : u ∈ s(u, w) := by simp
          rw [← heq, Sym2.mem_iff] at hmem
          rcases hmem with huz' | hxw'
          · have hmem2 : w ∈ s(z, x) := heq ▸ (by simp : w ∈ s(u, w))
            rw [Sym2.mem_iff] at hmem2
            exact hmem2.elim (fun h ↦ hadj.ne (huz'.trans h.symm)) (fun h ↦ hxw h.symm)
          · exact hxu hxw'.symm
        have hpair_y : s(z, y) ≠ s(u, w) := by
          intro heq
          have hmem : u ∈ s(u, w) := by simp
          rw [← heq, Sym2.mem_iff] at hmem
          rcases hmem with huz' | hyw'
          · have hmem2 : w ∈ s(z, y) := heq ▸ (by simp : w ∈ s(u, w))
            rw [Sym2.mem_iff] at hmem2
            exact hmem2.elim (fun h ↦ hadj.ne (huz'.trans h.symm)) (fun h ↦ hyw h.symm)
          · exact hyu hyw'.symm
        exact hdiff ((hed_eq_of_ne hpair_x).symm.trans
          ((hall z hzS).trans (hed_eq_of_ne hpair_y)))
      calc G.distKDim 1 ≤ S.card := distKDim_le_of_isDistKResolvingSet hgen
        _ ≤ S.card + 1 := Nat.le_succ _
        _ = H.distKDim 1 + 1 := by rw [hcard]
    · calc G.distKDim 1 ≤ (insert w S).card :=
          distKDim_le_of_isDistKResolvingSet (hres_of_notMem (Or.inr rfl) hwS)
        _ ≤ S.card + 1 := Finset.card_insert_le w S
        _ = H.distKDim 1 + 1 := by rw [hcard]
  · calc G.distKDim 1 ≤ (insert u S).card :=
        distKDim_le_of_isDistKResolvingSet (hres_of_notMem (Or.inl rfl) huS)
      _ ≤ S.card + 1 := Finset.card_insert_le u S
      _ = H.distKDim 1 + 1 := by rw [hcard]

/-- **Theorem 6.6**: For any finite graph `G` and any edge
`e = s(u, w)`, `G.distKDim 1 ≤ (G.deleteEdges {s(u, w)}).distKDim 1 + 1` and
`(G.deleteEdges {s(u, w)}).distKDim 1 ≤ G.distKDim 1 + 1`. -/
theorem adim_edge_deletion [Finite V] (G : SimpleGraph V) {u w : V} (hadj : G.Adj u w) :
    G.distKDim 1 ≤ (G.deleteEdges {s(u, w)}).distKDim 1 + 1 ∧
      (G.deleteEdges {s(u, w)}).distKDim 1 ≤ G.distKDim 1 + 1 :=
  ⟨adim_edge_deletion_lower G hadj, kdim_edge_deletion_one G hadj⟩

end GeneralDeletion

end Papers.arxiv_2106_08303
