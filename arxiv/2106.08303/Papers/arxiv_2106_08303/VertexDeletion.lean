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
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Maps

import Mathlib.Tactic.FinCases

/-!
# Vertex Deletion on the Distance-$k$ Dimension of Graphs

Formalization of the vertex-deletion results in Section 6 (`\label{s:delete}`, Figure 2
`\label{fig_vdeletion}`) of Jesse Geneson and Eunjeong Yi, *"The distance-$k$ dimension of
graphs"* (`arXiv:2106.08303v2`, `main.tex`, lines 675--757):

* **Proposition 6.1**: `prop_6_1_a`, `prop_6_1_b`.
* **Proposition 6.2**: `adim_vdel`, `adim_vdel_sharp`,
  `adim_vdel_diff_unbounded`.
* **Corollary 6.3 (`main.tex`, lines 741--743)**: `cor_6_3`.
* **Proposition 6.4**: `prop_6_4`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2106_08303

open SimpleGraph Finset

/-! ### 1. General Vertex Deletion Bound -/

section GeneralDeletion

variable {V : Type*}

/-- Distance-`1` extended distance equals `1` if and only if the vertices are adjacent. -/
theorem edistK_one_eq_one_iff (G : SimpleGraph V) (x y : V) :
    G.edistK 1 x y = 1 ↔ G.Adj x y := by
  rw [edistK_def]
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [edist_eq_one_iff_adj.mpr h]⟩
  have hle : G.edist x y ≤ 1 := by
    have hmin : min (G.edist x y) ((2 : ℕ) : ℕ∞) = 1 := h
    rcases le_total (G.edist x y) ((2 : ℕ) : ℕ∞) with h1 | h2
    · rw [min_eq_left h1] at hmin; exact hmin.le
    · rw [min_eq_right h2] at hmin; exact absurd hmin (by decide)
  have hne : x ≠ y := fun heq ↦ by subst heq; simp at h
  exact edist_eq_one_iff_adj.mp (le_antisymm hle (Order.one_le_iff_pos.mpr (edist_pos_of_ne hne)))

/-- Distance-`1` extended distance equals `2` if and only if the vertices are distinct and
non-adjacent. -/
theorem edistK_one_eq_two_iff (G : SimpleGraph V) (x y : V) :
    G.edistK 1 x y = 2 ↔ x ≠ y ∧ ¬ G.Adj x y := by
  rw [← G.coe_distK_eq_edistK 1 x y]
  have hle : G.distK 1 x y ≤ 2 := G.distK_le_add_one 1 x y
  refine ⟨fun h ↦ ⟨fun heq ↦ by simp [heq] at h, fun hadj ↦ ?_⟩, fun ⟨hne, hnadj⟩ ↦ ?_⟩
  · have h1 : G.edistK 1 x y = 1 := (edistK_one_eq_one_iff G x y).mpr hadj
    rw [← G.coe_distK_eq_edistK] at h1
    norm_cast at h h1
    omega
  · have hne0 : G.distK 1 x y ≠ 0 := fun h0 ↦ hne ((G.distK_eq_zero_iff 1).mp h0)
    have hne1 : G.distK 1 x y ≠ 1 := fun h1 ↦ hnadj ((edistK_one_eq_one_iff G x y).mp
      (by rw [← G.coe_distK_eq_edistK, h1]; rfl))
    norm_cast
    omega

private lemma induce_ne_edistK_one (G : SimpleGraph V) (v : V) (x y : {u : V // u ≠ v}) :
    (G.induce {u : V | u ≠ v}).edistK 1 x y = G.edistK 1 x.1 y.1 := by
  let H := G.induce {u : V | u ≠ v}
  rcases eq_or_ne x y with rfl | hxy
  · simp
  · by_cases hadj : G.Adj x.1 y.1
    · have hadjH : H.Adj x y := hadj
      rw [(edistK_one_eq_one_iff H x y).mpr hadjH, (edistK_one_eq_one_iff G x.1 y.1).mpr hadj]
    · have hnadjH : ¬ H.Adj x y := hadj
      have hne1 : x.1 ≠ y.1 := Subtype.val_injective.ne hxy
      rw [(edistK_one_eq_two_iff H x y).mpr ⟨hxy, hnadjH⟩,
        (edistK_one_eq_two_iff G x.1 y.1).mpr ⟨hne1, hadj⟩]

/-- **Proposition 6.2(a)**: For any finite graph `G` and any vertex `v`,
`G.distKDim 1 ≤ (G.induce {u : V | u ≠ v}).distKDim 1 + 1`. -/
theorem adim_vdel [Finite V] (G : SimpleGraph V) (v : V) :
    G.distKDim 1 ≤ (G.induce {u : V | u ≠ v}).distKDim 1 + 1 := by
  classical
  let H := G.induce {u : V | u ≠ v}
  obtain ⟨S₀, hcard₀, hS₀⟩ := H.exists_finset_card_eq_distKDim 1
  let emb : {u : V // u ≠ v} ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let S : Finset V := insert v (S₀.map emb)
  have hgen : G.IsDistKResolvingSet 1 (S : Set V) := by
    intro x y hxy
    by_cases hxv : x = v
    · subst hxv
      refine ⟨x, Finset.mem_coe.mpr (Finset.mem_insert_self x _), fun h0 ↦ ?_⟩
      rw [G.edistK_self] at h0
      exact hxy ((G.edistK_eq_zero_iff 1).mp h0.symm)
    · by_cases hyv : y = v
      · subst hyv
        refine ⟨y, Finset.mem_coe.mpr (Finset.mem_insert_self y _), fun h0 ↦ ?_⟩
        rw [G.edistK_self] at h0
        exact hxy ((G.edistK_eq_zero_iff 1).mp h0).symm
      · let x' : {u : V // u ≠ v} := ⟨x, hxv⟩
        let y' : {u : V // u ≠ v} := ⟨y, hyv⟩
        have hxy' : x' ≠ y' := fun h ↦ hxy (congrArg Subtype.val h)
        obtain ⟨s', hs', hdiff⟩ := hS₀ hxy'
        refine ⟨s'.1, Finset.mem_coe.mpr (Finset.mem_insert_of_mem
          (Finset.mem_map.mpr ⟨s', Finset.mem_coe.mp hs', rfl⟩)), ?_⟩
        rwa [← induce_ne_edistK_one G v s' x', ← induce_ne_edistK_one G v s' y']
  calc G.distKDim 1 ≤ S.card := distKDim_le_of_isDistKResolvingSet hgen
    _ ≤ (S₀.map emb).card + 1 := Finset.card_insert_le v _
    _ = S₀.card + 1 := by rw [Finset.card_map]
    _ = H.distKDim 1 + 1 := by rw [hcard₀]

/-- The distance-`1` dimension of the complete graph `K_n` (`2 ≤ n`) equals `n - 1`. -/
theorem distKDim_one_completeGraph {n : ℕ} (hn : 2 ≤ n) :
    (⊤ : SimpleGraph (Fin n)).distKDim 1 = n - 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hconn : (⊤ : SimpleGraph (Fin n)).Connected := connected_top
  refine le_antisymm ?_ ?_
  · simpa using
      (⊤ : SimpleGraph (Fin n)).distKDim_le_card_sub_one_of_connected hconn (by simp; omega) 1
  · obtain ⟨S, hcard, hS⟩ := (⊤ : SimpleGraph (Fin n)).exists_finset_card_eq_distKDim 1
    rw [← hcard]
    by_contra hlt
    have hle : 2 ≤ (Finset.univ \ S).card := by
      have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
      simp at this
      omega
    obtain ⟨u, hu, w, hw, huw⟩ := Finset.one_lt_card.mp hle
    have htwin : (⊤ : SimpleGraph (Fin n)).IsTwin u w := by
      rw [isTwin_iff_forall_adj_of_ne]
      exact ⟨huw, fun z hzu hzw ↦ by simp [hzu.symm, hzw.symm]⟩
    rcases htwin.exists_mem_of_isDistKResolvingSet hS with huS | hwS
    · exact (Finset.mem_sdiff.mp hu).2 huS
    · exact (Finset.mem_sdiff.mp hw).2 hwS

/-- **Proposition 6.2(a) sharpness**: On `K_n` (`3 ≤ n`), deleting any vertex decreases the
distance-`1` dimension by `1`. -/
theorem adim_vdel_sharp {n : ℕ} (hn : 3 ≤ n) (v : Fin n) :
    (⊤ : SimpleGraph (Fin n)).distKDim 1 =
      ((⊤ : SimpleGraph (Fin n)).induce {u : Fin n | u ≠ v}).distKDim 1 + 1 := by
  let subEquiv : {u : Fin n // u ≠ v} ≃ (Finset.univ.erase v : Finset (Fin n)) :=
    { toFun := fun u ↦ ⟨u.1, Finset.mem_erase.mpr ⟨u.2, Finset.mem_univ _⟩⟩
      invFun := fun u ↦ ⟨u.1, (Finset.mem_erase.mp u.2).1⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hcard : Fintype.card {u : Fin n // u ≠ v} = n - 1 := by
    rw [Fintype.card_congr subEquiv, Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ v),
      Finset.card_univ, Fintype.card_fin]
  let e : {u : Fin n // u ≠ v} ≃ Fin (n - 1) := Fintype.equivFinOfCardEq hcard
  let iso : ((⊤ : SimpleGraph (Fin n)).induce {u : Fin n | u ≠ v}) ≃g
      (⊤ : SimpleGraph (Fin (n - 1))) :=
    { toEquiv := e
      map_rel_iff' := fun {a b} ↦ by
        simp only [comap_adj, Function.Embedding.coe_subtype, top_adj, ne_eq, Subtype.ext_iff,
          e.injective.ne_iff] }
  rw [iso.distKDim_eq 1, distKDim_one_completeGraph (by omega),
    distKDim_one_completeGraph (by omega)]
  omega

end GeneralDeletion
/-! ### 2. Wheel and Cycle Bounds -/
section WheelAndCycle
private def wheelGraphInduceNeHubIso (n : ℕ) :
    ((wheelGraph n).induce {u : Option (Fin n) | u ≠ none}) ≃g cycleGraph n where
  toFun
    | ⟨some i, _⟩ => i
    | ⟨none, h⟩ => absurd rfl h
  invFun i := ⟨some i, by simp⟩
  left_inv
    | ⟨some _, _⟩ => rfl
    | ⟨none, h⟩ => absurd rfl h
  right_inv _ := rfl
  map_rel_iff' := by
    intro ⟨a, ha⟩ ⟨b, hb⟩
    cases a <;> cases b <;> simp at ha hb ⊢
private lemma wheelGraph_connected (n : ℕ) : (wheelGraph n).Connected :=
  SimpleGraph.connected_wheelGraph n
private lemma wheelGraph_edist_le_two {n : ℕ} (x y : Option (Fin n)) :
    (wheelGraph n).edist x y ≤ 2 := by
  rcases x with _ | i <;> rcases y with _ | j
  · simp
  · exact (edist_eq_one_iff_adj.mpr (by simp)).le.trans (by norm_num)
  · exact (edist_eq_one_iff_adj.mpr (by simp)).le.trans (by norm_num)
  · calc (wheelGraph n).edist (some i) (some j)
        ≤ (wheelGraph n).edist (some i) none + (wheelGraph n).edist none (some j) :=
          (wheelGraph n).edist_triangle
      _ = 1 + 1 := by
        rw [edist_eq_one_iff_adj.mpr (by simp), edist_eq_one_iff_adj.mpr (by simp)]
      _ = 2 := by norm_num
private lemma wheelGraph_ediam_le_two (n : ℕ) : (wheelGraph n).ediam ≤ 2 :=
  ediam_def ▸ iSup_le fun ⟨x, y⟩ ↦ wheelGraph_edist_le_two x y
private lemma wheelGraph_dist_some_none {n : ℕ} (i : Fin n) :
    (wheelGraph n).dist (some i) none = 1 :=
  dist_eq_one_iff_adj.mpr (by simp)
private lemma wheelGraph_dist_none_some {n : ℕ} (i : Fin n) :
    (wheelGraph n).dist none (some i) = 1 :=
  dist_eq_one_iff_adj.mpr (by simp)

private lemma wheelGraph_dist_some_some (n : ℕ) (i j : Fin n) :
    (wheelGraph n).dist (some i) (some j) =
      if i = j then 0 else if (cycleGraph n).Adj i j then 1 else 2 := by
  split_ifs with hij hadj
  · subst hij; simp
  · exact dist_eq_one_iff_adj.mpr (wheelGraph_adj.mpr hadj)
  · have hconn := wheelGraph_connected n
    have hpos : 0 < (wheelGraph n).dist (some i) (some j) :=
      hconn.pos_dist_of_ne (by simp [hij])
    have hne1 : (wheelGraph n).dist (some i) (some j) ≠ 1 := fun h1 ↦
      hadj (wheelGraph_adj.mp (dist_eq_one_iff_adj.mp h1))
    have hle2 : (wheelGraph n).dist (some i) (some j) ≤ 2 := by
      rw [← Nat.cast_le (α := ℕ∞), (hconn (some i) (some j)).coe_dist_eq_edist]
      exact wheelGraph_edist_le_two _ _
    omega

private lemma wheelGraph_dist_some_some_ne_one {n : ℕ} {i j : Fin n}
    (h : (wheelGraph n).dist (some i) (some j) = 1) : (cycleGraph n).Adj i j := by
  rw [wheelGraph_dist_some_some] at h
  split_ifs at h <;> first | assumption | omega

private lemma wheelGraph_dist_some_some_eq_iff {n : ℕ} (i j₁ j₂ : Fin n) :
    (wheelGraph n).dist (some i) (some j₁) = (wheelGraph n).dist (some i) (some j₂) ↔
      (i = j₁ ↔ i = j₂) ∧ ((cycleGraph n).Adj i j₁ ↔ (cycleGraph n).Adj i j₂) := by
  rw [wheelGraph_dist_some_some, wheelGraph_dist_some_some]
  split_ifs <;> simp_all

private lemma cycleGraph_adj_iff_linear : ∀ {n : ℕ}, 3 ≤ n → ∀ (i j : Fin n),
    (cycleGraph n).Adj i j ↔
      j.1 = i.1 + 1 ∨ i.1 = j.1 + 1 ∨ (i.1 = 0 ∧ j.1 + 1 = n) ∨ (j.1 = 0 ∧ i.1 + 1 = n)
  | k + 3, _, i, j => by
    rw [cycleGraph_adj, sub_eq_iff_eq_add', sub_eq_iff_eq_add', eq_comm (a := j), eq_comm (a := i)]
    have h1 : ((1 : Fin (k + 3)) : ℕ) = 1 := by
      rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
    have hmod : ∀ x : Fin (k + 3),
        (x.1 + 1) % (k + 3) = if x.1 + 1 = k + 3 then 0 else x.1 + 1 := by
      intro x
      have hx := x.2
      split_ifs with h
      · rw [h, Nat.mod_self]
      · exact Nat.mod_eq_of_lt (by omega)
    simp only [Fin.ext_iff, Fin.val_add, h1, hmod]
    have hi := i.2
    have hj := j.2
    split_ifs <;> omega

private lemma wheelGraph_five_mul_not_hub {m : ℕ} (hm : 2 ≤ m) (j : Fin (5 * m))
    (h0 : ∀ (r : ℕ) (hr : r < m),
      (wheelGraph (5 * m)).dist (some ⟨5 * r, by omega⟩) none =
        (wheelGraph (5 * m)).dist (some ⟨5 * r, by omega⟩) (some j)) : False := by
  have hadj_iff := cycleGraph_adj_iff_linear (show 3 ≤ 5 * m by omega)
  have hj_lt : j.1 < 5 * m := j.2
  by_cases hj2 : j.1 ≤ 2
  · have hadj := wheelGraph_dist_some_some_ne_one
      ((h0 1 (by omega)).symm.trans (wheelGraph_dist_some_none _))
    rw [hadj_iff] at hadj; dsimp only at hadj
    rcases hadj with h | h | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  · by_cases hjlast : j.1 + 1 = 5 * m
    · have hadj := wheelGraph_dist_some_some_ne_one
        ((h0 1 (by omega)).symm.trans (wheelGraph_dist_some_none _))
      rw [hadj_iff] at hadj; dsimp only at hadj
      rcases hadj with h | h | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    · have hadj := wheelGraph_dist_some_some_ne_one
        ((h0 0 (by omega)).symm.trans (wheelGraph_dist_some_none _))
      rw [hadj_iff] at hadj; dsimp only at hadj
      rcases hadj with h | h | ⟨h, _⟩ | ⟨h, _⟩ <;> omega

private lemma wheelGraph_five_mul_rem_ge_three {m : ℕ} (hm : 2 ≤ m) {i j : Fin (5 * m)}
    (hij_val : i.1 ≠ j.1) {rv : ℕ} (hrv_lt : rv < m)
    (hrem : 2 < i.1 % 5) (hri : i.1 = 5 * rv + i.1 % 5)
    (hall₀ : ∀ (r : ℕ) (hr : r < m),
      (wheelGraph (5 * m)).dist (some ⟨5 * r, by omega⟩) (some i) =
        (wheelGraph (5 * m)).dist (some ⟨5 * r, by omega⟩) (some j))
    (hall₂ : ∀ (r : ℕ) (hr : r < m),
      (wheelGraph (5 * m)).dist (some ⟨5 * r + 2, by omega⟩) (some i) =
        (wheelGraph (5 * m)).dist (some ⟨5 * r + 2, by omega⟩) (some j)) : False := by
  have hadj_iff := cycleGraph_adj_iff_linear (show 3 ≤ 5 * m by omega)
  have hi_lt : i.1 < 5 * m := i.2
  have hj_lt : j.1 < 5 * m := j.2
  have hrem_lt : i.1 % 5 < 5 := Nat.mod_lt _ (by omega)
  have hd₀ := hall₀ rv hrv_lt
  have hd₂ := hall₂ rv hrv_lt
  rw [wheelGraph_dist_some_some_eq_iff, Fin.ext_iff, Fin.ext_iff, hadj_iff, hadj_iff] at hd₀ hd₂
  dsimp only at hd₀ hd₂
  interval_cases hrem_val : i.1 % 5
  · have hB := hd₂.2.mp (Or.inl (by omega))
    rcases hB with h | h | ⟨h, _⟩ | ⟨h, _⟩
    · omega
    · have hA := hd₀.2.mpr (Or.inl (by omega))
      rcases hA with h' | h' | ⟨h', _⟩ | ⟨h', _⟩ <;> omega
    · omega
    · omega
  · by_cases heq : rv + 1 = m
    · have hd₀' := hall₀ 0 (by omega)
      rw [wheelGraph_dist_some_some_eq_iff, Fin.ext_iff, Fin.ext_iff, hadj_iff, hadj_iff] at hd₀'
      dsimp only at hd₀'
      have hA' := hd₀'.2.mp (Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩)))
      rcases hA' with h | h | ⟨_, h⟩ | ⟨h, _⟩
      · have hd₂_zero := hall₂ 0 (by omega)
        rw [wheelGraph_dist_some_some_eq_iff, Fin.ext_iff, Fin.ext_iff,
          hadj_iff, hadj_iff] at hd₂_zero
        dsimp only at hd₂_zero
        have hB0 := hd₂_zero.2.mpr (Or.inr (Or.inl (by omega)))
        rcases hB0 with h' | h' | ⟨h', _⟩ | ⟨h', _⟩ <;> omega
      · omega
      · omega
      · omega
    · have hd₀' := hall₀ (rv + 1) (by omega)
      have hd₂' := hall₂ (rv + 1) (by omega)
      rw [wheelGraph_dist_some_some_eq_iff, Fin.ext_iff, Fin.ext_iff,
        hadj_iff, hadj_iff] at hd₀' hd₂'
      dsimp only at hd₀' hd₂'
      have hA' := hd₀'.2.mp (Or.inr (Or.inl (by omega)))
      rcases hA' with h | h | ⟨h, _⟩ | ⟨_, h⟩
      · have h1 := hd₂'.2.mpr (Or.inl (by omega))
        clear hd₀ hd₂ hd₀' hd₂' hall₀ hall₂
        rcases h1 with h' | h' | ⟨h', _⟩ | ⟨h', _⟩ <;> omega
      · clear hd₀ hd₂ hd₀' hd₂' hall₀ hall₂; omega
      · clear hd₀ hd₂ hd₀' hd₂' hall₀ hall₂; omega
      · clear hd₀ hd₂ hd₀' hd₂' hall₀ hall₂; omega

private lemma metricDim_wheelGraph_five_mul_le {m : ℕ} (hm : 2 ≤ m) :
    (wheelGraph (5 * m)).metricDim ≤ 2 * m := by
  let n := 5 * m
  have hn10 : 10 ≤ n := by omega
  have hadj_iff : ∀ a b : Fin n, (cycleGraph n).Adj a b ↔
      b.1 = a.1 + 1 ∨ a.1 = b.1 + 1 ∨ (a.1 = 0 ∧ b.1 + 1 = n) ∨ (b.1 = 0 ∧ a.1 + 1 = n) :=
    cycleGraph_adj_iff_linear (by omega)
  have hconn : (wheelGraph n).Connected := wheelGraph_connected n
  let emb₀ : Fin m ↪ Option (Fin n) :=
    ⟨fun r ↦ some ⟨5 * r.1, by omega⟩, fun r₁ r₂ h ↦ by
      simp only [Option.some.injEq, Fin.mk.injEq] at h; exact Fin.ext (by omega)⟩
  let emb₂ : Fin m ↪ Option (Fin n) :=
    ⟨fun r ↦ some ⟨5 * r.1 + 2, by omega⟩, fun r₁ r₂ h ↦ by
      simp only [Option.some.injEq, Fin.mk.injEq] at h; exact Fin.ext (by omega)⟩
  let S : Finset (Option (Fin n)) := Finset.univ.map emb₀ ∪ Finset.univ.map emb₂
  have hres : (wheelGraph n).IsDistKResolvingSet 5 (S : Set (Option (Fin n))) := by
    rw [hconn.isDistKResolvingSet_iff_dist]
    have hdist_diff : ∀ {x y : Option (Fin n)}, x ≠ y →
        ∃ s ∈ S, (wheelGraph n).dist s x ≠ (wheelGraph n).dist s y := by
      intro x y hxy
      by_contra hall
      push Not at hall
      have hall₀ : ∀ (r : ℕ) (hr : r < m),
          (wheelGraph n).dist (some ⟨5 * r, by omega⟩) x =
            (wheelGraph n).dist (some ⟨5 * r, by omega⟩) y :=
        fun r hr ↦ hall _ (Finset.mem_coe.mpr (Finset.mem_union_left _
          (Finset.mem_map.mpr ⟨⟨r, hr⟩, Finset.mem_univ _, rfl⟩)))
      have hall₂ : ∀ (r : ℕ) (hr : r < m),
          (wheelGraph n).dist (some ⟨5 * r + 2, by omega⟩) x =
            (wheelGraph n).dist (some ⟨5 * r + 2, by omega⟩) y :=
        fun r hr ↦ hall _ (Finset.mem_coe.mpr (Finset.mem_union_right _
          (Finset.mem_map.mpr ⟨⟨r, hr⟩, Finset.mem_univ _, rfl⟩)))
      rcases x with _ | i <;> rcases y with _ | j
      · exact hxy rfl
      · exact wheelGraph_five_mul_not_hub hm j hall₀
      · exact wheelGraph_five_mul_not_hub hm i fun r hr ↦ (hall₀ r hr).symm
      · have hij : i ≠ j := fun h ↦ hxy (congrArg some h)
        have hij_val : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
        have hi_lt : i.1 < 5 * m := i.2
        have hj_lt : j.1 < 5 * m := j.2
        obtain ⟨rv, hrv_lt, hri, hrem⟩ :
            ∃ rv < m, i.1 = 5 * rv + i.1 % 5 ∧ i.1 % 5 < 5 :=
          ⟨i.1 / 5, Nat.div_lt_of_lt_mul hi_lt, (Nat.div_add_mod i.1 5).symm,
            Nat.mod_lt _ (by omega)⟩
        have hd₀ := hall₀ rv hrv_lt
        have hd₂ := hall₂ rv hrv_lt
        rw [wheelGraph_dist_some_some_eq_iff, Fin.ext_iff, Fin.ext_iff,
          hadj_iff, hadj_iff] at hd₀ hd₂
        dsimp only [n] at hd₀ hd₂
        rcases Nat.lt_trichotomy (i.1 % 5) 2 with hlt2 | heq2 | hgt2
        · interval_cases hrem_val : i.1 % 5
          · have : 5 * rv = j.1 := hd₀.1.mp (by omega); omega
          · have hA := hd₀.2.mp (Or.inl (by omega))
            have hB := hd₂.2.mp (Or.inr (Or.inl (by omega)))
            rcases hA with h | h | ⟨h, _⟩ | ⟨h, _⟩ <;>
              rcases hB with h' | h' | ⟨h', _⟩ | ⟨h', _⟩ <;> omega
        · have : 5 * rv + 2 = j.1 := hd₂.1.mp (by omega); omega
        · exact wheelGraph_five_mul_rem_ge_three hm hij_val hrv_lt hgt2 hri hall₀ hall₂
    intro x y hxy
    obtain ⟨s, hsS, hd⟩ := hdist_diff hxy
    have hle1 : (wheelGraph n).dist s x ≤ 2 := by
      rw [← Nat.cast_le (α := ℕ∞), (hconn s x).coe_dist_eq_edist]
      exact wheelGraph_edist_le_two s x
    have hle2 : (wheelGraph n).dist s y ≤ 2 := by
      rw [← Nat.cast_le (α := ℕ∞), (hconn s y).coe_dist_eq_edist]
      exact wheelGraph_edist_le_two s y
    exact ⟨s, hsS, by omega⟩
  calc (wheelGraph n).metricDim ≤ S.card :=
        metricDim_le_of_isMetricGenerator hres.isMetricGenerator
    _ ≤ (Finset.univ.map emb₀).card + (Finset.univ.map emb₂).card := Finset.card_union_le _ _
    _ = 2 * m := by simp; omega

private lemma metricDim_wheelGraph_five_mul {m : ℕ} (hm : 2 ≤ m) :
    (wheelGraph (5 * m)).metricDim = 2 * m := by
  refine le_antisymm (metricDim_wheelGraph_five_mul_le hm) ?_
  let n := 5 * m
  have hn10 : 10 ≤ n := by omega
  have hadj_iff : ∀ a b : Fin n, (cycleGraph n).Adj a b ↔
      b.1 = a.1 + 1 ∨ a.1 = b.1 + 1 ∨ (a.1 = 0 ∧ b.1 + 1 = n) ∨ (b.1 = 0 ∧ a.1 + 1 = n) :=
    cycleGraph_adj_iff_linear (by omega)
  have hconn : (wheelGraph n).Connected := wheelGraph_connected n
  obtain ⟨S, hcard, hS⟩ := (wheelGraph n).exists_finset_card_eq_metricDim
  rw [← hcard]
  let C : Finset (Fin n) := Finset.univ.filter fun i ↦ (some i : Option (Fin n)) ∈ S
  have hCS : C.card ≤ S.card := by
    have hsub : C.image some ⊆ S := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
      exact (Finset.mem_filter.mp hi).2
    calc C.card = (C.image some).card :=
          (Finset.card_image_of_injective _ (Option.some_injective _)).symm
      _ ≤ S.card := Finset.card_le_card hsub
  let N : Fin n → Finset (Fin n) := fun j ↦
    C.filter fun i ↦ i = j ∨ (cycleGraph n).Adj i j
  have hC_res : ∀ {j₁ j₂ : Fin n}, j₁ ≠ j₂ →
      ∃ i ∈ C, (wheelGraph n).dist (some i) (some j₁) ≠
        (wheelGraph n).dist (some i) (some j₂) := by
    intro j₁ j₂ hj
    obtain ⟨s, hsS, hdiff⟩ := hS (show (some j₁ : Option (Fin n)) ≠ some j₂ by simp [hj])
    rcases s with _ | i
    · exfalso
      apply hdiff
      rw [← (hconn _ _).coe_dist_eq_edist, ← (hconn _ _).coe_dist_eq_edist,
        wheelGraph_dist_none_some, wheelGraph_dist_none_some]
    · refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, Finset.mem_coe.mp hsS⟩, ?_⟩
      intro heq
      apply hdiff
      rw [← (hconn _ _).coe_dist_eq_edist, ← (hconn _ _).coe_dist_eq_edist, heq]
  have hsum : ∑ j : Fin n, (N j).card = 3 * C.card := by
    simp only [N, Finset.card_filter]
    rw [Finset.sum_comm]
    have hfiber : ∀ i : Fin n,
        (∑ j : Fin n, if i = j ∨ (cycleGraph n).Adj i j then 1 else 0) = 3 := by
      intro i
      have hi := i.2
      let pPrev : Fin n := ⟨if i.1 = 0 then n - 1 else i.1 - 1, by split_ifs <;> omega⟩
      let pNext : Fin n := ⟨if i.1 + 1 = n then 0 else i.1 + 1, by split_ifs <;> omega⟩
      have hset : (Finset.univ.filter fun j : Fin n ↦ i = j ∨ (cycleGraph n).Adj i j) =
          {pPrev, i, pNext} := by
        ext j
        have hj := j.2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Fin.ext_iff, hadj_iff]
        dsimp only [n, pPrev, pNext] at *
        split_ifs at * <;> omega
      rw [← Finset.card_filter, hset]
      have h1 : pPrev ≠ i := by
        simp only [ne_eq, Fin.ext_iff]; dsimp only [n, pPrev] at *; split_ifs at * <;> omega
      have h2 : pPrev ≠ pNext := by
        simp only [ne_eq, Fin.ext_iff]
        dsimp only [n, pPrev, pNext] at *; split_ifs at * <;> omega
      have h3 : i ≠ pNext := by
        simp only [ne_eq, Fin.ext_iff]; dsimp only [n, pNext] at *; split_ifs at * <;> omega
      rw [Finset.card_insert_of_notMem (by simp [h1, h2]),
        Finset.card_insert_of_notMem (by simp [h3]), Finset.card_singleton]
    simp [hfiber, mul_comm]
  let A₀ : Finset (Fin n) := Finset.univ.filter fun j ↦ (N j).card = 0
  let A₁ : Finset (Fin n) := Finset.univ.filter fun j ↦ (N j).card = 1
  let A₂ : Finset (Fin n) := Finset.univ.filter fun j ↦ 2 ≤ (N j).card
  have hA₀ : A₀.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro j₁ hj₁ j₂ hj₂
    by_contra hne
    obtain ⟨i, hiC, hdiff⟩ := hC_res hne
    have h0₁ : (N j₁).card = 0 := (Finset.mem_filter.mp hj₁).2
    have h0₂ : (N j₂).card = 0 := (Finset.mem_filter.mp hj₂).2
    have hnot₁ : ¬ (i = j₁ ∨ (cycleGraph n).Adj i j₁) := fun h ↦
      Finset.card_ne_zero.mpr ⟨i, Finset.mem_filter.mpr ⟨hiC, h⟩⟩ h0₁
    have hnot₂ : ¬ (i = j₂ ∨ (cycleGraph n).Adj i j₂) := fun h ↦
      Finset.card_ne_zero.mpr ⟨i, Finset.mem_filter.mpr ⟨hiC, h⟩⟩ h0₂
    push Not at hnot₁ hnot₂
    apply hdiff
    rw [wheelGraph_dist_some_some, wheelGraph_dist_some_some]
    simp [hnot₁.1, hnot₁.2, hnot₂.1, hnot₂.2]
  have hA₁ : A₁.card ≤ 2 * C.card := by
    have hex : ∀ j ∈ A₁, ∃ p ∈ C ×ˢ (Finset.univ : Finset Bool),
        N j = {p.1} ∧ p.2 = decide (j = p.1) := by
      intro j hj
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hj).2
      have hiC : i ∈ C := (Finset.mem_filter.mp (hi ▸ Finset.mem_singleton_self i)).1
      exact ⟨(i, decide (j = i)), Finset.mem_product.mpr ⟨hiC, Finset.mem_univ _⟩, hi, rfl⟩
    choose f hf_mem hf_N hf_b using hex
    have hinj : Set.InjOn (fun j ↦ if h : j ∈ A₁ then f j h else (⟨0, by omega⟩, false))
        (A₁ : Set (Fin n)) := by
      intro j₁ hj₁ j₂ hj₂ heq
      have hj₁' : j₁ ∈ A₁ := Finset.mem_coe.mp hj₁
      have hj₂' : j₂ ∈ A₁ := Finset.mem_coe.mp hj₂
      simp only [hj₁', hj₂', ↓reduceDIte] at heq
      by_contra hne
      have hN₁ := hf_N j₁ hj₁'
      have hN₂ := hf_N j₂ hj₂'
      have hb₁ := hf_b j₁ hj₁'
      have hb₂ := hf_b j₂ hj₂'
      rw [heq] at hN₁ hb₁
      set p := f j₂ hj₂'
      have hdec : decide (j₁ = p.1) = decide (j₂ = p.1) := hb₁.symm.trans hb₂
      by_cases hj₁p : j₁ = p.1
      · have hj₂p : j₂ = p.1 := by simpa [hj₁p] using hdec.symm
        exact hne (hj₁p.trans hj₂p.symm)
      · have hj₂p : j₂ ≠ p.1 := by simpa [hj₁p] using hdec
        obtain ⟨i, hiC, hdiff⟩ := hC_res hne
        apply hdiff
        by_cases hip : i = p.1
        · have hadj₁ : (cycleGraph n).Adj p.1 j₁ := by
            have hmem : p.1 ∈ N j₁ := hN₁ ▸ Finset.mem_singleton_self p.1
            exact ((Finset.mem_filter.mp hmem).2).resolve_left (Ne.symm hj₁p)
          have hadj₂ : (cycleGraph n).Adj p.1 j₂ := by
            have hmem : p.1 ∈ N j₂ := hN₂ ▸ Finset.mem_singleton_self p.1
            exact ((Finset.mem_filter.mp hmem).2).resolve_left (Ne.symm hj₂p)
          rw [hip, wheelGraph_dist_some_some, wheelGraph_dist_some_some]
          simp [Ne.symm hj₁p, Ne.symm hj₂p, hadj₁, hadj₂]
        · have hnot₁ : ¬ (i = j₁ ∨ (cycleGraph n).Adj i j₁) := fun h ↦
            hip (Finset.mem_singleton.mp (hN₁ ▸ Finset.mem_filter.mpr ⟨hiC, h⟩))
          have hnot₂ : ¬ (i = j₂ ∨ (cycleGraph n).Adj i j₂) := fun h ↦
            hip (Finset.mem_singleton.mp (hN₂ ▸ Finset.mem_filter.mpr ⟨hiC, h⟩))
          push Not at hnot₁ hnot₂
          rw [wheelGraph_dist_some_some, wheelGraph_dist_some_some]
          simp [hnot₁.1, hnot₁.2, hnot₂.1, hnot₂.2]
    calc A₁.card = (A₁.image fun j ↦ if h : j ∈ A₁ then f j h else (⟨0, by omega⟩, false)).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (C ×ˢ (Finset.univ : Finset Bool)).card := by
          refine Finset.card_le_card fun x hx ↦ ?_
          rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
          simp only [hj, ↓reduceDIte]
          exact hf_mem j hj
      _ = 2 * C.card := by simp [mul_comm]
  have hpart_card : n = A₀.card + A₁.card + A₂.card := by
    have h1 : Finset.univ = A₀ ∪ (A₁ ∪ A₂) := by
      ext j; simp only [A₀, A₁, A₂, Finset.mem_univ, Finset.mem_union, Finset.mem_filter,
        true_and, true_iff]; omega
    have hd1 : Disjoint A₀ (A₁ ∪ A₂) := Finset.disjoint_left.mpr fun j hj0 hj12 ↦ by
      simp only [A₀, A₁, A₂, Finset.mem_union, Finset.mem_filter] at hj0 hj12; omega
    have hd2 : Disjoint A₁ A₂ := Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
      simp only [A₁, A₂, Finset.mem_filter] at hj1 hj2; omega
    calc n = (Finset.univ : Finset (Fin n)).card := (Finset.card_fin n).symm
      _ = (A₀ ∪ (A₁ ∪ A₂)).card := by rw [← h1]
      _ = A₀.card + (A₁.card + A₂.card) := by
        rw [Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2]
      _ = A₀.card + A₁.card + A₂.card := by omega
  have hsum_ge : A₁.card + 2 * A₂.card ≤ ∑ j : Fin n, (N j).card := by
    have h1 : Finset.univ = A₀ ∪ (A₁ ∪ A₂) := by
      ext j; simp only [A₀, A₁, A₂, Finset.mem_univ, Finset.mem_union, Finset.mem_filter,
        true_and, true_iff]; omega
    have hd1 : Disjoint A₀ (A₁ ∪ A₂) := Finset.disjoint_left.mpr fun j hj0 hj12 ↦ by
      simp only [A₀, A₁, A₂, Finset.mem_union, Finset.mem_filter] at hj0 hj12; omega
    have hd2 : Disjoint A₁ A₂ := Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
      simp only [A₁, A₂, Finset.mem_filter] at hj1 hj2; omega
    rw [h1, Finset.sum_union hd1, Finset.sum_union hd2]
    have hs1 : A₁.card ≤ ∑ j ∈ A₁, (N j).card := by
      calc A₁.card = ∑ _j ∈ A₁, 1 := by simp
        _ ≤ ∑ j ∈ A₁, (N j).card :=
          Finset.sum_le_sum fun j hj ↦ by have := (Finset.mem_filter.mp hj).2; omega
    have hs2 : 2 * A₂.card ≤ ∑ j ∈ A₂, (N j).card := by
      calc 2 * A₂.card = ∑ _j ∈ A₂, 2 := by simp [mul_comm]
        _ ≤ ∑ j ∈ A₂, (N j).card :=
          Finset.sum_le_sum fun j hj ↦ (Finset.mem_filter.mp hj).2
    omega
  omega

private lemma distKDim_wheelGraph_five_mul {m k : ℕ} (hm : 2 ≤ m) (hk : 1 ≤ k) :
    (wheelGraph (5 * m)).distKDim k = 2 * m := by
  have hdiam : (wheelGraph (5 * m)).ediam ≤ ((k + 1 : ℕ) : ℕ∞) :=
    (wheelGraph_ediam_le_two (5 * m)).trans (Nat.cast_le (α := ℕ∞).mpr (by omega : 2 ≤ k + 1))
  rw [(wheelGraph (5 * m)).distKDim_eq_metricDim_of_ediam_le hdiam,
    metricDim_wheelGraph_five_mul hm]

private def cycleCwDist (n : ℕ) (x y : Fin n) : ℕ :=
  if x.1 ≤ y.1 then min (y.1 - x.1) (n + x.1 - y.1) else min (x.1 - y.1) (n + y.1 - x.1)

private lemma exists_walk_zero_of_eq {V : Type*} {G : SimpleGraph V} {a b : V} (h : a = b) :
    ∃ p : G.Walk a b, p.length = 0 := by
  subst h; exact ⟨Walk.nil, rfl⟩

private lemma exists_cycleGraph_walk_add {n : ℕ} (hn : 3 ≤ n) (x : Fin n) :
    ∀ d : ℕ, ∃ p : (cycleGraph n).Walk x ⟨(x.1 + d) % n, Nat.mod_lt _ (by omega)⟩, p.length = d
  | 0 => exists_walk_zero_of_eq (Fin.ext (by simp [Nat.mod_eq_of_lt x.2]))
  | d + 1 => by
    obtain ⟨p, hp⟩ := exists_cycleGraph_walk_add hn x d
    let y₁ : Fin n := ⟨(x.1 + d) % n, Nat.mod_lt _ (by omega)⟩
    let y₂ : Fin n := ⟨(x.1 + (d + 1)) % n, Nat.mod_lt _ (by omega)⟩
    have hadj : (cycleGraph n).Adj y₁ y₂ := by
      rw [cycleGraph_adj_iff_linear hn]
      simp only [y₁, y₂]
      set m := (x.1 + d) % n
      have hm : m < n := Nat.mod_lt _ (by omega)
      have h2 : (x.1 + (d + 1)) % n = if m + 1 = n then 0 else m + 1 := by
        rw [← Nat.add_assoc, Nat.add_mod, Nat.mod_eq_of_lt (show 1 < n by omega)]
        change (m + 1) % n = _
        split_ifs with heq
        · rw [heq, Nat.mod_self]
        · exact Nat.mod_eq_of_lt (by omega)
      split_ifs at h2 with heq <;> omega
    exact ⟨p.append (Walk.cons hadj Walk.nil), by simp [hp]⟩

private lemma cycleCwDist_le_walk_length {n : ℕ} (hn : 3 ≤ n) {x y : Fin n}
    (p : (cycleGraph n).Walk x y) : cycleCwDist n x y ≤ p.length := by
  induction p with
  | nil => simp [cycleCwDist]
  | @cons a b c hab q ih =>
    rw [Walk.length_cons]
    rw [cycleGraph_adj_iff_linear hn] at hab
    have ha := a.2
    have hb := b.2
    have hc := c.2
    simp only [cycleCwDist] at ih ⊢
    rcases hab with h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> split_ifs at ih ⊢ <;> omega

private lemma cycleGraph_dist_eq_cwDist {n : ℕ} (hn : 3 ≤ n) (x y : Fin n) :
    (cycleGraph n).dist x y = cycleCwDist n x y := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hconn : (cycleGraph n).Connected := ⟨preconnected_cycleGraph⟩
  refine le_antisymm ?_ ?_
  · have hx := x.2
    have hy := y.2
    simp only [cycleCwDist]
    split_ifs with hxy
    · refine le_min ?_ ?_
      · obtain ⟨p, hp⟩ := exists_cycleGraph_walk_add hn x (y.1 - x.1)
        obtain ⟨q, hq⟩ := exists_walk_zero_of_eq (G := cycleGraph n)
          (a := ⟨(x.1 + (y.1 - x.1)) % n, Nat.mod_lt _ (by omega)⟩) (b := y)
          (Fin.ext (by dsimp only; rw [Nat.add_sub_of_le hxy, Nat.mod_eq_of_lt hy]))
        exact (dist_le (p.append q)).trans (by simp [hp, hq])
      · rw [SimpleGraph.dist_comm]
        obtain ⟨p, hp⟩ := exists_cycleGraph_walk_add hn y (n + x.1 - y.1)
        obtain ⟨q, hq⟩ := exists_walk_zero_of_eq (G := cycleGraph n)
          (a := ⟨(y.1 + (n + x.1 - y.1)) % n, Nat.mod_lt _ (by omega)⟩) (b := x)
          (Fin.ext (by
            dsimp only
            have hsum : y.1 + (n + x.1 - y.1) = x.1 + 1 * n := by omega
            rw [hsum, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx]))
        exact (dist_le (p.append q)).trans (by simp [hp, hq])
    · refine le_min ?_ ?_
      · rw [SimpleGraph.dist_comm]
        obtain ⟨p, hp⟩ := exists_cycleGraph_walk_add hn y (x.1 - y.1)
        obtain ⟨q, hq⟩ := exists_walk_zero_of_eq (G := cycleGraph n)
          (a := ⟨(y.1 + (x.1 - y.1)) % n, Nat.mod_lt _ (by omega)⟩) (b := x)
          (Fin.ext (by dsimp only; rw [Nat.add_sub_of_le (show y.1 ≤ x.1 by omega),
            Nat.mod_eq_of_lt hx]))
        exact (dist_le (p.append q)).trans (by simp [hp, hq])
      · obtain ⟨p, hp⟩ := exists_cycleGraph_walk_add hn x (n + y.1 - x.1)
        obtain ⟨q, hq⟩ := exists_walk_zero_of_eq (G := cycleGraph n)
          (a := ⟨(x.1 + (n + y.1 - x.1)) % n, Nat.mod_lt _ (by omega)⟩) (b := y)
          (Fin.ext (by
            dsimp only
            have hsum : x.1 + (n + y.1 - x.1) = y.1 + 1 * n := by omega
            rw [hsum, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy]))
        exact (dist_le (p.append q)).trans (by simp [hp, hq])
  · obtain ⟨p, hp⟩ := (hconn x y).exists_walk_length_eq_dist
    exact hp ▸ cycleCwDist_le_walk_length hn p

/-- On `C_n` with `n ≥ 3`, `metricDim ≤ 2`. -/
theorem metricDim_cycleGraph_le_two {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).metricDim ≤ 2 := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hconn : (cycleGraph n).Connected := ⟨preconnected_cycleGraph⟩
  let x₀ : Fin n := ⟨0, by omega⟩
  let x₁ : Fin n := ⟨1, by omega⟩
  let S : Finset (Fin n) := {x₀, x₁}
  have hgen : (cycleGraph n).IsMetricGenerator (S : Set (Fin n)) := by
    intro a b hab
    by_contra hall
    push Not at hall
    have hd0 : (cycleGraph n).dist x₀ a = (cycleGraph n).dist x₀ b := by
      have h := hall x₀ (by simp [S])
      rwa [← (hconn x₀ a).coe_dist_eq_edist, ← (hconn x₀ b).coe_dist_eq_edist, Nat.cast_inj] at h
    have hd1 : (cycleGraph n).dist x₁ a = (cycleGraph n).dist x₁ b := by
      have h := hall x₁ (by simp [S])
      rwa [← (hconn x₁ a).coe_dist_eq_edist, ← (hconn x₁ b).coe_dist_eq_edist, Nat.cast_inj] at h
    rw [cycleGraph_dist_eq_cwDist hn, cycleGraph_dist_eq_cwDist hn] at hd0 hd1
    have ha := a.2
    have hb := b.2
    have hab_val : a.1 ≠ b.1 := Fin.val_ne_of_ne hab
    simp only [cycleCwDist] at hd0 hd1
    dsimp only [x₀, x₁] at hd0 hd1
    split_ifs at hd0 hd1 <;> omega
  calc (cycleGraph n).metricDim ≤ S.card := metricDim_le_of_isMetricGenerator hgen
    _ ≤ 2 := Finset.card_le_two

private lemma cycleCwDist_add_mod {n : ℕ} (hn : 0 < n) (a : Fin n) {d : ℕ} (hd : d < n) :
    cycleCwDist n a ⟨(a.1 + d) % n, Nat.mod_lt _ hn⟩ = min d (n - d) := by
  have ha := a.2
  simp only [cycleCwDist]
  by_cases had : a.1 + d < n
  · rw [Nat.mod_eq_of_lt had]
    split_ifs
    · congr 1 <;> omega
    · omega
  · have hmod : (a.1 + d) % n = a.1 + d - n := by
      have h1 : a.1 + d = (a.1 + d - n) + 1 * n := by omega
      conv_lhs => rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    split_ifs
    · omega
    · rw [min_comm]
      congr 1 <;> omega

private lemma cycleCwDist_eq_d_iff {n : ℕ} (hn : 3 ≤ n) (a b : Fin n) {d : ℕ} (hd : 2 * d < n) :
    cycleCwDist n a b = d ↔ b.1 = (a.1 + d) % n ∨ b.1 = (a.1 + (n - d)) % n := by
  have ha := a.2; have hb := b.2
  constructor
  · intro h
    simp only [cycleCwDist] at h
    split_ifs at h with hab
    · rcases (by omega : b.1 - a.1 = d ∨ n + a.1 - b.1 = d) with h1 | h2
      · left; rw [show a.1 + d = b.1 by omega, Nat.mod_eq_of_lt hb]
      · right; rw [show a.1 + (n - d) = b.1 by omega, Nat.mod_eq_of_lt hb]
    · rcases (by omega : a.1 - b.1 = d ∨ n + b.1 - a.1 = d) with h1 | h2
      · right; rw [show a.1 + (n - d) = b.1 + 1 * n by omega,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]
      · left; rw [show a.1 + d = b.1 + 1 * n by omega,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]
  · rintro (h1 | h2)
    · rw [show b = ⟨(a.1 + d) % n, Nat.mod_lt _ (by omega)⟩ from Fin.ext h1,
        cycleCwDist_add_mod (by omega) a (by omega)]; omega
    · rcases eq_or_ne d 0 with rfl | hd0
      · simp at h2
        have hb_eq : b = a := Fin.ext (h2.trans (Nat.mod_eq_of_lt ha))
        subst hb_eq; simp [cycleCwDist]
      · rw [show b = ⟨(a.1 + (n - d)) % n, Nat.mod_lt _ (by omega)⟩ from Fin.ext h2,
          cycleCwDist_add_mod (by omega) a (by omega)]; omega

/-- For `1 ≤ k` and `2 ≤ q`, `distKDim (cycleGraph ((3 * k + 2) * q)) k ≤ 2 * q`. -/
theorem distKDim_cycleGraph_mul_le {k q : ℕ} (hk : 1 ≤ k) (hq : 2 ≤ q) :
    (cycleGraph ((3 * k + 2) * q)).distKDim k ≤ 2 * q := by
  let B := 3 * k + 2
  let n := B * q
  have hB_def : B = 3 * k + 2 := rfl
  have hn10 : 10 ≤ n := Nat.mul_le_mul (show 5 ≤ B by omega) hq
  have hn_ge : 6 * k + 4 ≤ n := by change 6 * k + 4 ≤ (3 * k + 2) * q; nlinarith
  have hBr_lt : ∀ r : Fin q, B * r.1 < n := fun r ↦
    Nat.mul_lt_mul_of_pos_left r.2 (by omega)
  have hBrB_lt : ∀ r : Fin q, B * r.1 + 2 * k + 1 < n := fun r ↦ by
    have h1 : B * (r.1 + 1) ≤ B * q := Nat.mul_le_mul_left B r.2
    have h2 : B * (r.1 + 1) = B * r.1 + B * 1 := Nat.mul_add B r.1 1
    change B * r.1 + 2 * k + 1 < B * q
    omega
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hconn : (cycleGraph n).Connected := ⟨preconnected_cycleGraph⟩
  let embA : Fin q ↪ Fin n :=
    ⟨fun r ↦ ⟨B * r.1, hBr_lt r⟩, fun r₁ r₂ h ↦ by
      simp only [Fin.mk.injEq] at h
      exact Fin.ext (Nat.eq_of_mul_eq_mul_left (by omega) h)⟩
  let embB : Fin q ↪ Fin n :=
    ⟨fun r ↦ ⟨B * r.1 + 2 * k + 1, hBrB_lt r⟩, fun r₁ r₂ h ↦ by
      simp only [Fin.mk.injEq] at h
      have h' : B * r₁.1 = B * r₂.1 := by omega
      exact Fin.ext (Nat.eq_of_mul_eq_mul_left (by omega) h')⟩
  let S : Finset (Fin n) := Finset.univ.map embA ∪ Finset.univ.map embB
  have hres : (cycleGraph n).IsDistKResolvingSet k (S : Set (Fin n)) := by
    rw [hconn.isDistKResolvingSet_iff_dist]
    intro x y hxy
    by_contra hall
    push Not at hall
    have hallA : ∀ r : Fin q,
        min (cycleCwDist n (embA r) x) (k + 1) = min (cycleCwDist n (embA r) y) (k + 1) := by
      intro r
      have h := hall (embA r) (Finset.mem_coe.mpr (Finset.mem_union_left _
        (Finset.mem_map.mpr ⟨r, Finset.mem_univ r, rfl⟩)))
      rwa [cycleGraph_dist_eq_cwDist (by omega), cycleGraph_dist_eq_cwDist (by omega)] at h
    have hallB : ∀ r : Fin q,
        min (cycleCwDist n (embB r) x) (k + 1) = min (cycleCwDist n (embB r) y) (k + 1) := by
      intro r
      have h := hall (embB r) (Finset.mem_coe.mpr (Finset.mem_union_right _
        (Finset.mem_map.mpr ⟨r, Finset.mem_univ r, rfl⟩)))
      rwa [cycleGraph_dist_eq_cwDist (by omega), cycleGraph_dist_eq_cwDist (by omega)] at h
    have hx_lt : x.1 < B * q := x.2
    let rx : Fin q := ⟨x.1 / B, Nat.div_lt_of_lt_mul hx_lt⟩
    have hrx : x.1 = B * rx.1 + x.1 % B := (Nat.div_add_mod x.1 B).symm
    have hdx : x.1 % B < B := Nat.mod_lt _ (by omega)
    have hBrx_upper : B * rx.1 + B ≤ n := by
      have h1 : B * (rx.1 + 1) ≤ B * q := Nat.mul_le_mul_left B rx.2
      have h2 : B * (rx.1 + 1) = B * rx.1 + B * 1 := Nat.mul_add B rx.1 1
      change B * rx.1 + B ≤ B * q
      omega
    have hBn : B ≤ n := by omega
    let rxNext : Fin q := ⟨(rx.1 + 1) % q, Nat.mod_lt _ (by omega)⟩
    let rxPrev : Fin q := ⟨(rx.1 + q - 1) % q, Nat.mod_lt _ (by omega)⟩
    have hrxNext_mod : (embA rxNext).1 = (B * rx.1 + B) % n := by
      change B * ((rx.1 + 1) % q) = (B * rx.1 + B) % (B * q)
      by_cases heq : rx.1 + 1 = q
      · have h1 : B * rx.1 + B = 1 * (B * q) := by
          have : rx.1 + 1 = 1 * q := by omega
          calc B * rx.1 + B = B * (rx.1 + 1) := by ring
            _ = B * (1 * q) := by rw [this]
            _ = 1 * (B * q) := by ring
        simp [heq, h1]
      · have hlt_q : rx.1 + 1 < q := by omega
        have hlt_n : B * rx.1 + B < B * q := by
          have : B * (rx.1 + 1) < B * q := Nat.mul_lt_mul_of_pos_left hlt_q (by omega)
          calc B * rx.1 + B = B * (rx.1 + 1) := by ring
            _ < B * q := this
        rw [Nat.mod_eq_of_lt hlt_q, Nat.mod_eq_of_lt hlt_n]; ring
    have hrxPrev_mod : (embB rxPrev).1 = (B * rx.1 + (n - (k + 1))) % n := by
      change B * ((rx.1 + q - 1) % q) + 2 * k + 1 = (B * rx.1 + (n - (k + 1))) % n
      by_cases h0 : rx.1 = 0
      · simp only [h0, zero_add, mul_zero]
        rw [Nat.mod_eq_of_lt (by omega)]
        have hval : B * (q - 1) + 2 * k + 1 = n - (k + 1) := by
          have hsub : B * (q - 1) + B = n := by
            have : (q - 1) + 1 = q := Nat.sub_add_cancel (by omega)
            calc B * (q - 1) + B = B * ((q - 1) + 1) := by ring
              _ = B * q := by rw [this]
          omega
        rw [hval, Nat.mod_eq_of_lt (by omega)]
      · have hlt : rx.1 + q - 1 = (rx.1 - 1) + 1 * q := by omega
        rw [hlt, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        have hsub : B * (rx.1 - 1) + B = B * rx.1 := by
          have : (rx.1 - 1) + 1 = rx.1 := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr h0)
          calc B * (rx.1 - 1) + B = B * ((rx.1 - 1) + 1) := by ring
            _ = B * rx.1 := by rw [this]
        have hsum : B * rx.1 + (n - (k + 1)) = (B * (rx.1 - 1) + 2 * k + 1) + 1 * n := by omega
        rw [hsum, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have hx_bound : x.1 < n := x.2
    have hy_bound : y.1 < n := y.2
    have hxy_val : x.1 ≠ y.1 := Fin.val_ne_of_ne hxy
    set dx := x.1 % B
    have hdist_of_mod : ∀ (a z : Fin n) (d : ℕ), d < n → z.1 = (a.1 + d) % n →
        cycleCwDist n a z = min d (n - d) := by
      intro a z d hd hz
      have hfin : z = ⟨(a.1 + d) % n, Nat.mod_lt _ (by omega)⟩ := Fin.ext hz
      rw [hfin, cycleCwDist_add_mod (by omega) a hd]
    by_cases hdx_k : dx ≤ k
    · have ha := hallA rx
      have hAx : cycleCwDist n (embA rx) x = dx := by
        have hx_mod : x.1 = ((embA rx).1 + dx) % n := by
          change x.1 = (B * rx.1 + dx) % n
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        rw [hdist_of_mod _ _ dx (by omega) hx_mod]; omega
      rw [hAx, min_eq_left (by omega)] at ha
      have hAy : cycleCwDist n (embA rx) y = dx := by omega
      rcases (cycleCwDist_eq_d_iff (by omega) (embA rx) y (by omega)).mp hAy with hy1 | hy2
      · apply hxy_val
        change y.1 = (B * rx.1 + dx) % n at hy1
        rw [hy1, Nat.mod_eq_of_lt (by omega)]; omega
      · have hdx_pos : 1 ≤ dx := by
          by_contra h0
          apply hxy_val
          change y.1 = (B * rx.1 + (n - dx)) % n at hy2
          have h1 : B * rx.1 + (n - dx) = (B * rx.1) + 1 * n := by omega
          rw [hy2, h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]; omega
        have hb := hallB rxPrev
        have hBx : cycleCwDist n (embB rxPrev) x = k + 1 + dx := by
          have hx_mod : x.1 = ((embB rxPrev).1 + (k + 1 + dx)) % n := by
            rw [hrxPrev_mod, Nat.mod_add_mod]
            have h1 : B * rx.1 + (n - (k + 1)) + (k + 1 + dx) = (B * rx.1 + dx) + 1 * n := by omega
            rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]; omega
          exact (hdist_of_mod (embB rxPrev) x (k + 1 + dx) (by omega) hx_mod).trans
            (min_eq_left (by omega))
        have hBy : cycleCwDist n (embB rxPrev) y = k + 1 - dx := by
          have hy_mod : y.1 = ((embB rxPrev).1 + (k + 1 - dx)) % n := by
            rw [hrxPrev_mod, Nat.mod_add_mod]
            have h1 : B * rx.1 + (n - (k + 1)) + (k + 1 - dx) = B * rx.1 + (n - dx) := by omega
            rw [h1]; exact hy2
          exact (hdist_of_mod (embB rxPrev) y (k + 1 - dx) (by omega) hy_mod).trans
            (min_eq_left (by omega))
        rw [hBx, hBy, min_eq_right (by omega), min_eq_left (by omega)] at hb; omega
    · by_cases hdx_2k1 : dx ≤ 2 * k + 1
      · by_cases hdx_eq : dx = 2 * k + 1
        · have hx_emb : x.1 = (embB rx).1 := by
            change x.1 = B * rx.1 + 2 * k + 1; omega
          have hb := hallB rx
          have hBx0 : cycleCwDist n (embB rx) x = 0 := by
            simp only [cycleCwDist, hx_emb]; simp
          rw [hBx0, min_eq_left (by omega)] at hb
          have hy_zero : cycleCwDist n (embB rx) y = 0 := by omega
          have ha := (embB rx).2
          simp only [cycleCwDist] at hy_zero
          apply hxy_val
          split_ifs at hy_zero <;> omega
        · obtain ⟨d', hd'_eq, hd'_pos, hd'_le⟩ : ∃ d', dx + d' = 2 * k + 1 ∧ 1 ≤ d' ∧ d' ≤ k :=
            ⟨2 * k + 1 - dx, by omega, by omega, by omega⟩
          have hmin_nd' : min (n - d') (n - (n - d')) = d' := by
            have hsub : n - (n - d') = d' := Nat.sub_sub_self (by omega)
            omega
          have hb := hallB rx
          have hBx : cycleCwDist n (embB rx) x = d' := by
            have hx_mod : x.1 = ((embB rx).1 + (n - d')) % n := by
              change x.1 = (B * rx.1 + 2 * k + 1 + (n - d')) % n
              have h1 : B * rx.1 + 2 * k + 1 + (n - d') = (B * rx.1 + dx) + 1 * n := by omega
              rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]; omega
            exact (hdist_of_mod (embB rx) x (n - d') (by omega) hx_mod).trans hmin_nd'
          rw [hBx, min_eq_left (by omega)] at hb
          have hBy : cycleCwDist n (embB rx) y = d' := by omega
          rcases (cycleCwDist_eq_d_iff (by omega) (embB rx) y (by omega)).mp hBy with hy1 | hy2
          · have ha := hallA rxNext
            have hAx : cycleCwDist n (embA rxNext) x = k + 1 + d' := by
              have hx_mod : x.1 = ((embA rxNext).1 + (n - (k + 1 + d'))) % n := by
                rw [hrxNext_mod, Nat.mod_add_mod]
                have h1 : B * rx.1 + B + (n - (k + 1 + d')) = (B * rx.1 + dx) + 1 * n := by omega
                rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]; omega
              exact (hdist_of_mod (embA rxNext) x (n - (k + 1 + d')) (by omega) hx_mod).trans
                ((min_eq_right (by omega)).trans (by omega))
            have hAy : cycleCwDist n (embA rxNext) y = k + 1 - d' := by
              have hy_mod : y.1 = ((embA rxNext).1 + (n - (k + 1 - d'))) % n := by
                rw [hrxNext_mod, Nat.mod_add_mod]
                have h1 : B * rx.1 + B + (n - (k + 1 - d')) =
                    (B * rx.1 + 2 * k + 1 + d') + 1 * n := by omega
                rw [h1, Nat.add_mul_mod_self_right]
                exact hy1
              exact (hdist_of_mod (embA rxNext) y (n - (k + 1 - d')) (by omega) hy_mod).trans
                ((min_eq_right (by omega)).trans (by omega))
            rw [hAx, hAy, min_eq_right (by omega), min_eq_left (by omega)] at ha; omega
          · apply hxy_val
            change y.1 = (B * rx.1 + 2 * k + 1 + (n - d')) % n at hy2
            have h1 : B * rx.1 + 2 * k + 1 + (n - d') = (B * rx.1 + dx) + 1 * n := by omega
            rw [hy2, h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]; omega
      · let d' := B - dx
        have hd'_bounds : 1 ≤ d' ∧ d' ≤ k := by dsimp only [d', dx] at *; omega
        have ha := hallA rxNext
        have hAx : cycleCwDist n (embA rxNext) x = d' := by
          have hx_mod : x.1 = ((embA rxNext).1 + (n - d')) % n := by
            rw [hrxNext_mod, Nat.mod_add_mod]
            have h1 : B * rx.1 + B + (n - d') = (B * rx.1 + dx) + 1 * n := by omega
            rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]; omega
          exact (hdist_of_mod (embA rxNext) x (n - d') (by omega) hx_mod).trans
            ((min_eq_right (by omega)).trans (by omega))
        rw [hAx, min_eq_left (by omega)] at ha
        have hAy : cycleCwDist n (embA rxNext) y = d' := by omega
        rcases (cycleCwDist_eq_d_iff (by omega) (embA rxNext) y (by omega)).mp hAy with hy1 | hy2
        · have hb := hallB rx
          have hBx : cycleCwDist n (embB rx) x = k + 1 - d' := by
            have hx_mod : x.1 = ((embB rx).1 + (k + 1 - d')) % n := by
              change x.1 = (B * rx.1 + 2 * k + 1 + (k + 1 - d')) % n
              have h1 : B * rx.1 + 2 * k + 1 + (k + 1 - d') = B * rx.1 + dx := by omega
              rw [h1, Nat.mod_eq_of_lt (by omega)]; omega
            exact (hdist_of_mod (embB rx) x (k + 1 - d') (by omega) hx_mod).trans
              (min_eq_left (by omega))
          have hBy : cycleCwDist n (embB rx) y = k + 1 + d' := by
            have hy_mod : y.1 = ((embB rx).1 + (k + 1 + d')) % n := by
              change y.1 = (B * rx.1 + 2 * k + 1 + (k + 1 + d')) % n
              have h1 : B * rx.1 + 2 * k + 1 + (k + 1 + d') = (B * rx.1 + B) + d' := by omega
              rw [h1, ← Nat.mod_add_mod, ← hrxNext_mod]; exact hy1
            exact (hdist_of_mod (embB rx) y (k + 1 + d') (by omega) hy_mod).trans
              (min_eq_left (by omega))
          rw [hBx, hBy, min_eq_left (by omega), min_eq_right (by omega)] at hb; omega
        · apply hxy_val
          rw [hrxNext_mod, Nat.mod_add_mod] at hy2
          have h1 : B * rx.1 + B + (n - d') = (B * rx.1 + dx) + 1 * n := by omega
          rw [hy2, h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]; omega
  calc (cycleGraph n).distKDim k ≤ S.card := distKDim_le_of_isDistKResolvingSet hres
    _ ≤ (Finset.univ.map embA).card + (Finset.univ.map embB).card := Finset.card_union_le _ _
    _ = 2 * q := by simp; omega

/-- **Proposition 6.1(a)**: For every `N : ℕ`, there exist a finite connected graph `G` and a
vertex `v` such that `G - v` is connected and
`G.metricDim > (G.induce {u | u ≠ v}).metricDim + N`. -/
theorem prop_6_1_a (N : ℕ) :
    ∃ (n : ℕ) (G : SimpleGraph (Option (Fin n))) (v : Option (Fin n)),
      G.Connected ∧ (G.induce {u : Option (Fin n) | u ≠ v}).Connected ∧
        G.metricDim > (G.induce {u : Option (Fin n) | u ≠ v}).metricDim + N := by
  refine ⟨5 * (N + 2), wheelGraph (5 * (N + 2)), none, wheelGraph_connected _,
    (wheelGraphInduceNeHubIso _).connected_iff.mpr ⟨preconnected_cycleGraph⟩, ?_⟩
  rw [(wheelGraphInduceNeHubIso _).metricDim_eq, metricDim_wheelGraph_five_mul (by omega)]
  have hcyc := metricDim_cycleGraph_le_two (by omega : 3 ≤ 5 * (N + 2))
  omega

/-- **Proposition 6.4**: For every `k ≥ 2` and `N : ℕ`, there exist a finite connected graph `G`
and a vertex `v` such that `G - v` is connected and
`G.distKDim k > (G.induce {u | u ≠ v}).distKDim k + N`. -/
theorem prop_6_4 {k : ℕ} (hk : 2 ≤ k) (N : ℕ) :
    ∃ (n : ℕ) (G : SimpleGraph (Option (Fin n))) (v : Option (Fin n)),
      G.Connected ∧ (G.induce {u : Option (Fin n) | u ≠ v}).Connected ∧
        G.distKDim k > (G.induce {u : Option (Fin n) | u ≠ v}).distKDim k + N := by
  let x := N + 1
  let n := 5 * (3 * k + 2) * x
  have hm2 : 2 ≤ (3 * k + 2) * x :=
    Nat.mul_le_mul (show 2 ≤ 3 * k + 2 by omega) (show 1 ≤ x by omega)
  refine ⟨n, wheelGraph n, none, wheelGraph_connected n,
    (wheelGraphInduceNeHubIso n).connected_iff.mpr ⟨preconnected_cycleGraph⟩, ?_⟩
  rw [(wheelGraphInduceNeHubIso n).distKDim_eq k]
  have hW : (wheelGraph n).distKDim k = 2 * ((3 * k + 2) * x) := by
    rw [show n = 5 * ((3 * k + 2) * x) by simp only [n]; ring]
    exact distKDim_wheelGraph_five_mul hm2 (by omega)
  have hC : (cycleGraph n).distKDim k ≤ 2 * (5 * x) := by
    rw [show n = (3 * k + 2) * (5 * x) by simp only [n]; ring]
    exact distKDim_cycleGraph_mul_le (by omega) (by omega)
  have hdiff : 2 * ((3 * k + 2) * x) ≥ 2 * (5 * x) + 6 * x := by nlinarith
  omega

end WheelAndCycle
/-! ### 3. Figure 2 and Vertex Deletion Lower Bounds -/
section FigureTwo

/-- Vertex type of the graph in Figure 2, having `3a + 2` vertices:
a common apex `top`, a vertex `hub` (`v`), and `a` triangles `(x_i, y_i, z_i)` indexed by
`j = 0, 1, 2`. -/
inductive Fig2Vert (a : ℕ) : Type
  | top | hub | tri (i : Fin a) (j : Fin 3)
deriving DecidableEq

/-- Equivalence between `Fig2Vert a` and `Unit ⊕ Unit ⊕ (Fin a × Fin 3)`. -/
def fig2VertEquiv (a : ℕ) : Fig2Vert a ≃ Unit ⊕ Unit ⊕ (Fin a × Fin 3) where
  toFun | .top => .inl () | .hub => .inr (.inl ()) | .tri i j => .inr (.inr (i, j))
  invFun | .inl () => .top | .inr (.inl ()) => .hub | .inr (.inr (i, j)) => .tri i j
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨⟩ | ⟨⟩ | ⟨i, j⟩ <;> rfl

instance instFintypeFig2Vert (a : ℕ) : Fintype (Fig2Vert a) :=
  Fintype.ofEquiv _ (fig2VertEquiv a).symm

/-- The graph `G` from Figure 2: `top` is adjacent to every `tri i j`,
`hub` (`v`) is adjacent only to `tri i 1` (`y_i`), and each `tri i` is a triangle. -/
def fig2Graph (a : ℕ) : SimpleGraph (Fig2Vert a) where
  Adj x y := match x, y with
    | .top, .tri _ _ | .tri _ _, .top => True
    | .hub, .tri _ j | .tri _ j, .hub => j = 1
    | .tri i₁ j₁, .tri i₂ j₂ => i₁ = i₂ ∧ j₁ ≠ j₂
    | _, _ => False
  symm := ⟨fun x y h ↦ by cases x <;> cases y <;> simp_all [eq_comm]⟩
  loopless := ⟨fun x h ↦ by cases x <;> simp at h⟩

private lemma fig2Graph_adj_tri_top {a : ℕ} (i : Fin a) (j : Fin 3) :
    (fig2Graph a).Adj (.tri i j) .top ↔ True := Iff.rfl
private lemma fig2Graph_adj_hub_tri {a : ℕ} (i : Fin a) (j : Fin 3) :
    (fig2Graph a).Adj .hub (.tri i j) ↔ j = 1 := Iff.rfl
private lemma fig2Graph_adj_tri_hub {a : ℕ} (i : Fin a) (j : Fin 3) :
    (fig2Graph a).Adj (.tri i j) .hub ↔ j = 1 := Iff.rfl
private lemma fig2Graph_adj_tri_tri {a : ℕ} (i₁ i₂ : Fin a) (j₁ j₂ : Fin 3) :
    (fig2Graph a).Adj (.tri i₁ j₁) (.tri i₂ j₂) ↔ i₁ = i₂ ∧ j₁ ≠ j₂ := Iff.rfl
private lemma fig2Graph_adj_hub_top {a : ℕ} : (fig2Graph a).Adj .hub .top ↔ False := Iff.rfl

private instance instDecidableRelFig2GraphAdj (a : ℕ) : DecidableRel (fig2Graph a).Adj
  | .top, .tri _ _ | .tri _ _, .top => isTrue trivial
  | .hub, .tri _ j | .tri _ j, .hub => inferInstanceAs (Decidable (j = 1))
  | .tri i₁ j₁, .tri i₂ j₂ => inferInstanceAs (Decidable (i₁ = i₂ ∧ j₁ ≠ j₂))
  | .top, .top | .top, .hub | .hub, .top | .hub, .hub => isFalse id

private lemma fig2Graph_edist_top {a : ℕ} (ha : 1 ≤ a) (x : Fig2Vert a) :
    (fig2Graph a).edist .top x ≤ 2 := by
  cases x with
  | top => simp
  | hub =>
    let y₀ : Fig2Vert a := .tri ⟨0, ha⟩ 1
    calc (fig2Graph a).edist .top .hub
        ≤ (fig2Graph a).edist .top y₀ + (fig2Graph a).edist y₀ .hub := (fig2Graph a).edist_triangle
      _ = 1 + 1 := by rw [edist_eq_one_iff_adj.mpr (by simp [fig2Graph, y₀]),
          edist_eq_one_iff_adj.mpr (by simp [fig2Graph, y₀])]
      _ = 2 := by norm_num
  | tri _ _ => exact (edist_eq_one_iff_adj.mpr (by simp [fig2Graph])).le.trans (by norm_num)

private lemma fig2Graph_edist_le_two {a : ℕ} (ha : 1 ≤ a) (x y : Fig2Vert a) :
    (fig2Graph a).edist x y ≤ 2 := by
  have hadj_top : ∀ i j, (fig2Graph a).edist (.tri i j) .top = 1 := fun _ _ ↦
    edist_eq_one_iff_adj.mpr (by simp [fig2Graph])
  have hhub_tri : ∀ i j, (fig2Graph a).edist .hub (.tri i j) ≤ 2 := by
    intro i j
    let yi : Fig2Vert a := .tri i 1
    by_cases hj : j = 1
    · subst hj; exact (edist_eq_one_iff_adj.mpr (by simp [fig2Graph])).le.trans (by norm_num)
    · calc (fig2Graph a).edist .hub (.tri i j)
            ≤ (fig2Graph a).edist .hub yi + (fig2Graph a).edist yi (.tri i j) :=
              (fig2Graph a).edist_triangle
        _ = 1 + 1 := by rw [edist_eq_one_iff_adj.mpr (by simp [fig2Graph, yi]),
            edist_eq_one_iff_adj.mpr (by simp [fig2Graph, yi, Ne.symm hj])]
        _ = 2 := by norm_num
  cases x with
  | top => exact fig2Graph_edist_top ha y
  | hub =>
    cases y with
    | top => rw [(fig2Graph a).edist_comm]; exact fig2Graph_edist_top ha .hub
    | hub => simp
    | tri i j => exact hhub_tri i j
  | tri i₁ j₁ =>
    cases y with
    | top => rw [hadj_top]; norm_num
    | hub => rw [(fig2Graph a).edist_comm]; exact hhub_tri i₁ j₁
    | tri i₂ j₂ =>
      have htop2 : (fig2Graph a).edist .top (.tri i₂ j₂) = 1 :=
        edist_eq_one_iff_adj.mpr (by simp [fig2Graph])
      calc (fig2Graph a).edist (.tri i₁ j₁) (.tri i₂ j₂)
            ≤ (fig2Graph a).edist (.tri i₁ j₁) .top + (fig2Graph a).edist .top (.tri i₂ j₂) :=
              (fig2Graph a).edist_triangle
        _ = 1 + 1 := by rw [hadj_top, htop2]
        _ = 2 := by norm_num
/-- `fig2Graph a` is connected for `1 ≤ a`. -/
theorem fig2Graph_connected {a : ℕ} (ha : 1 ≤ a) : (fig2Graph a).Connected := by
  have : Nonempty (Fig2Vert a) := ⟨.top⟩
  exact ⟨fun x y ↦ edist_ne_top_iff_reachable.mp
    (ne_top_of_le_ne_top (by norm_num) (fig2Graph_edist_le_two ha x y))⟩
private lemma fig2Graph_dist_eq {a : ℕ} (ha : 1 ≤ a) (x y : Fig2Vert a) :
    (fig2Graph a).dist x y = if x = y then 0 else if (fig2Graph a).Adj x y then 1 else 2 := by
  have hconn := fig2Graph_connected ha
  split_ifs with hxy hadj
  · subst hxy; simp
  · exact dist_eq_one_iff_adj.mpr hadj
  · have hpos := hconn.pos_dist_of_ne hxy
    have hne1 : (fig2Graph a).dist x y ≠ 1 := fun h1 ↦ hadj (dist_eq_one_iff_adj.mp h1)
    have hle2 : (fig2Graph a).dist x y ≤ 2 := by
      rw [← Nat.cast_le (α := ℕ∞), (hconn x y).coe_dist_eq_edist]
      exact fig2Graph_edist_le_two ha x y
    omega
private lemma fig2Graph_del_hub_edist_le_two {a : ℕ} (x y : {u : Fig2Vert a // u ≠ .hub}) :
    ((fig2Graph a).induce {u : Fig2Vert a | u ≠ .hub}).edist x y ≤ 2 := by
  let H := (fig2Graph a).induce {u : Fig2Vert a | u ≠ .hub}
  let topH : {u : Fig2Vert a // u ≠ .hub} := ⟨.top, by simp⟩
  have htop : ∀ z : {u : Fig2Vert a // u ≠ .hub}, H.edist topH z ≤ 1 := by
    rintro ⟨u, hu⟩
    cases u with
    | top => simp [topH]
    | hub => exact absurd rfl hu
    | tri i j => exact (edist_eq_one_iff_adj.mpr (by simp [H, topH, fig2Graph])).le
  calc H.edist x y ≤ H.edist x topH + H.edist topH y := H.edist_triangle
    _ = H.edist topH x + H.edist topH y := by rw [H.edist_comm]
    _ ≤ 1 + 1 := add_le_add (htop x) (htop y)
    _ = 2 := by norm_num
/-- Deleting `.hub` (`v`) from `fig2Graph a` leaves a connected graph. -/
theorem fig2Graph_del_hub_connected {a : ℕ} (_ha : 1 ≤ a) :
    ((fig2Graph a).induce {u : Fig2Vert a | u ≠ .hub}).Connected := by
  have : Nonempty {u : Fig2Vert a // u ≠ .hub} := ⟨⟨.top, by simp⟩⟩
  refine ⟨fun x y ↦ edist_ne_top_iff_reachable.mp
    (ne_top_of_le_ne_top (by norm_num) (fig2Graph_del_hub_edist_le_two x y))⟩
private lemma fig2Graph_del_hub_ediam_le_two {a : ℕ} (_ha : 1 ≤ a) :
    ((fig2Graph a).induce {u : Fig2Vert a | u ≠ .hub}).ediam ≤ 2 :=
  ediam_def ▸ iSup_le fun ⟨x, y⟩ ↦ fig2Graph_del_hub_edist_le_two x y
private lemma fig2Graph_del_hub_dist_eq {a : ℕ} (ha : 1 ≤ a)
    (x y : {u : Fig2Vert a // u ≠ .hub}) :
    ((fig2Graph a).induce {u : Fig2Vert a | u ≠ .hub}).dist x y =
      if x = y then 0 else if (fig2Graph a).Adj x.1 y.1 then 1 else 2 := by
  have hconn := fig2Graph_del_hub_connected ha
  split_ifs with hxy hadj
  · subst hxy; simp
  · exact dist_eq_one_iff_adj.mpr hadj
  · have hpos := hconn.pos_dist_of_ne hxy
    have hne1 : ((fig2Graph a).induce {u | u ≠ .hub}).dist x y ≠ 1 := fun h1 ↦
      hadj (show ((fig2Graph a).induce {u | u ≠ .hub}).Adj x y from dist_eq_one_iff_adj.mp h1)
    have hle2 : ((fig2Graph a).induce {u | u ≠ .hub}).dist x y ≤ 2 := by
      rw [← Nat.cast_le (α := ℕ∞), (hconn x y).coe_dist_eq_edist]
      exact (edist_le_ediam).trans (fig2Graph_del_hub_ediam_le_two ha)
    omega

/-- For `2 ≤ a`, `metricDim (fig2Graph a) = a + 1`. -/
theorem metricDim_fig2Graph {a : ℕ} (ha : 2 ≤ a) : (fig2Graph a).metricDim = a + 1 := by
  let G := fig2Graph a
  have hconn := fig2Graph_connected (by omega : 1 ≤ a)
  refine le_antisymm ?_ ?_
  · let S : Finset (Fig2Vert a) :=
      insert .hub (Finset.univ.image fun i : Fin a ↦ Fig2Vert.tri i 0)
    have hgen : G.IsMetricGenerator (S : Set (Fig2Vert a)) := by
      rw [hconn.isMetricGenerator_iff_dist]
      intro x y hxy
      by_contra hall
      push Not at hall
      have hhub : G.dist .hub x = G.dist .hub y := hall .hub (by simp [S])
      have htri0 : ∀ i : Fin a, G.dist (.tri i 0) x = G.dist (.tri i 0) y := fun i ↦
        hall (.tri i 0) (by simp [S])
      dsimp only [G] at hhub htri0
      rw [fig2Graph_dist_eq (by omega), fig2Graph_dist_eq (by omega)] at hhub
      cases x with
      | top =>
        cases y with
        | top => exact hxy rfl
        | hub =>
          simp only [fig2Graph_adj_hub_top, ↓reduceIte] at hhub
          simp at hhub
        | tri i₂ j₂ =>
          let i' : Fin a := ⟨if i₂.1 = 0 then 1 else 0, by split_ifs <;> omega⟩
          have hi' : i' ≠ i₂ := by simp only [ne_eq, Fin.ext_iff, i']; split_ifs <;> omega
          have h0 := htri0 i'
          rw [fig2Graph_dist_eq (by omega), fig2Graph_dist_eq (by omega)] at h0
          simp only [fig2Graph_adj_tri_top, fig2Graph_adj_tri_tri, reduceCtorEq, ↓reduceIte,
            Fig2Vert.tri.injEq, hi', false_and] at h0; omega
      | hub =>
        cases y with
        | top =>
          simp only [fig2Graph_adj_hub_top, ↓reduceIte] at hhub
          simp at hhub
        | hub => exact hxy rfl
        | tri i₂ j₂ =>
          have hj2 := j₂.2
          simp only [fig2Graph_adj_hub_tri, reduceCtorEq, ↓reduceIte] at hhub
          split_ifs at hhub
      | tri i₁ j₁ =>
        cases y with
        | top =>
          let i' : Fin a := ⟨if i₁.1 = 0 then 1 else 0, by split_ifs <;> omega⟩
          have hi' : i' ≠ i₁ := by simp only [ne_eq, Fin.ext_iff, i']; split_ifs <;> omega
          have h0 := htri0 i'
          rw [fig2Graph_dist_eq (by omega), fig2Graph_dist_eq (by omega)] at h0
          simp only [fig2Graph_adj_tri_tri, fig2Graph_adj_tri_top, reduceCtorEq, ↓reduceIte,
            Fig2Vert.tri.injEq, hi', false_and] at h0; omega
        | hub =>
          have hj1 := j₁.2
          simp only [fig2Graph_adj_hub_tri, reduceCtorEq, ↓reduceIte] at hhub
          split_ifs at hhub
        | tri i₂ j₂ =>
          have h0 := htri0 i₁
          rw [fig2Graph_dist_eq (by omega), fig2Graph_dist_eq (by omega)] at h0
          simp only [fig2Graph_adj_tri_tri] at h0
          simp only [fig2Graph_adj_hub_tri] at hhub
          by_cases hi : i₁ = i₂
          · subst hi
            have hj : j₁ ≠ j₂ := fun h ↦ hxy (by rw [h])
            have hj1 := j₁.2
            have hj2 := j₂.2
            have hj_val : j₁.1 ≠ j₂.1 := Fin.val_ne_of_ne hj
            simp only [reduceCtorEq, ↓reduceIte, Fig2Vert.tri.injEq, true_and] at hhub h0
            simp only [Fin.ext_iff] at hhub h0
            split_ifs at hhub h0 <;> omega
          · simp only [reduceCtorEq, ↓reduceIte, Fig2Vert.tri.injEq, true_and, hi, false_and]
              at hhub h0
            split_ifs at hhub h0 <;> omega
    calc G.metricDim ≤ S.card := metricDim_le_of_isMetricGenerator hgen
      _ ≤ (Finset.univ.image fun i : Fin a ↦ Fig2Vert.tri i 0).card + 1 :=
        Finset.card_insert_le _ _
      _ ≤ a + 1 := by have := Finset.card_image_le (s := (Finset.univ : Finset (Fin a)))
                        (f := fun i : Fin a ↦ Fig2Vert.tri i 0); simp at this; omega
  · obtain ⟨S, hcard, hS⟩ := G.exists_finset_card_eq_metricDim
    rw [← hcard]
    let B : Fin a → Finset (Fig2Vert a) := fun i ↦ {.tri i 0, .tri i 1, .tri i 2}
    have hdisj : ∀ ⦃i₁ i₂ : Fin a⦄, i₁ ≠ i₂ → Disjoint (B i₁) (B i₂) := fun i₁ i₂ hne ↦
      Finset.disjoint_left.mpr fun u hu₁ hu₂ ↦ by
        simp only [B, Finset.mem_insert, Finset.mem_singleton] at hu₁ hu₂
        rcases hu₁ with rfl | rfl | rfl <;> rcases hu₂ with h | h | h <;> cases h <;> exact hne rfl
    have hmem02 : ∀ i : Fin a, .tri i 0 ∈ S ∨ .tri i 2 ∈ S := by
      intro i
      have htwin : G.IsTwin (.tri i 0) (.tri i 2) := by
        rw [isTwin_iff_forall_adj_of_ne]
        refine ⟨by simp, fun u _ _ ↦ ?_⟩
        dsimp only [G]
        cases u with
        | top => rw [fig2Graph_adj_tri_top, fig2Graph_adj_tri_top]
        | hub => rw [fig2Graph_adj_tri_hub, fig2Graph_adj_tri_hub]; simp only [Fin.ext_iff]; omega
        | tri i' j' =>
          rw [fig2Graph_adj_tri_tri, fig2Graph_adj_tri_tri]
          by_cases hi : i = i' <;> simp_all [eq_comm]
      have hediam5 : G.ediam ≤ ((5 + 1 : ℕ) : ℕ∞) :=
        ediam_def ▸ iSup_le fun p ↦ (fig2Graph_edist_le_two (by omega) p.1 p.2).trans (by norm_num)
      exact htwin.exists_mem_of_isDistKResolvingSet (k := 5)
        ((G.isDistKResolvingSet_iff_isMetricGenerator_of_ediam_le hediam5 S).mpr hS)
    have heq1_le : ∀ i : Fin a, 1 ≤ (S ∩ B i).card := fun i ↦ by
      rcases hmem02 i with h0 | h2
      · exact Finset.card_pos.mpr ⟨.tri i 0, Finset.mem_inter.mpr ⟨h0, by simp [B]⟩⟩
      · exact Finset.card_pos.mpr ⟨.tri i 2, Finset.mem_inter.mpr ⟨h2, by simp [B]⟩⟩
    have hbiUnion_sub : Finset.univ.biUnion (fun i ↦ S ∩ B i) ⊆ S := fun u hu ↦ by
      rcases Finset.mem_biUnion.mp hu with ⟨i, _, hi⟩; exact (Finset.mem_inter.mp hi).1
    have hsum_le : ∑ i : Fin a, (S ∩ B i).card ≤ S.card :=
      (Finset.card_biUnion fun i _ j _ hij ↦ (hdisj hij).mono inf_le_right inf_le_right) ▸
        Finset.card_le_card hbiUnion_sub
    by_cases hex2 : ∃ i : Fin a, 2 ≤ (S ∩ B i).card
    · obtain ⟨i₀, hi₀⟩ := hex2
      have hsum : a + 1 ≤ ∑ i : Fin a, (S ∩ B i).card := by
        have hsplit :=
          Finset.add_sum_erase Finset.univ (fun i ↦ (S ∩ B i).card) (Finset.mem_univ i₀)
        have herase : a - 1 ≤ ∑ i ∈ Finset.univ.erase i₀, (S ∩ B i).card := by
          calc a - 1 = ∑ _i ∈ Finset.univ.erase i₀, 1 := by simp
            _ ≤ ∑ i ∈ Finset.univ.erase i₀, (S ∩ B i).card :=
              Finset.sum_le_sum fun i _ ↦ heq1_le i
        omega
      omega
    · push Not at hex2
      have heq1 : ∀ i : Fin a, (S ∩ B i).card = 1 := fun i ↦ by
        have := heq1_le i; have := hex2 i; omega
      by_cases hsub : S ⊆ Finset.univ.biUnion B
      · exfalso
        let i₀ : Fin a := ⟨0, by omega⟩
        obtain ⟨s₀, hs₀⟩ := Finset.card_eq_one.mp (heq1 i₀)
        have hs₀_mem : s₀ ∈ S ∩ B i₀ := hs₀ ▸ Finset.mem_singleton_self s₀
        have hs₀_ne1 : s₀ ≠ .tri i₀ 1 := by
          rintro rfl
          rcases hmem02 i₀ with h | h <;>
            cases Finset.mem_singleton.mp (hs₀ ▸ Finset.mem_inter.mpr ⟨h, by simp [B]⟩)
        let w₀ : Fig2Vert a := if s₀ = .tri i₀ 0 then .tri i₀ 2 else .tri i₀ 0
        have hw₀_ne : w₀ ≠ .tri i₀ 1 := by dsimp [w₀]; split_ifs <;> simp
        obtain ⟨s, hsS, hdiff⟩ := (hconn.isMetricGenerator_iff_dist S).mp hS hw₀_ne
        rcases Finset.mem_biUnion.mp (hsub (Finset.mem_coe.mp hsS)) with ⟨i, _, hsBi⟩
        by_cases hi : i = i₀
        · subst hi
          have hseq : s = s₀ :=
            Finset.mem_singleton.mp (hs₀ ▸ Finset.mem_inter.mpr ⟨Finset.mem_coe.mp hsS, hsBi⟩)
          subst hseq
          have hs₀B := (Finset.mem_inter.mp hs₀_mem).2
          simp only [B, Finset.mem_insert, Finset.mem_singleton] at hs₀B
          apply hdiff
          rw [fig2Graph_dist_eq (by omega), fig2Graph_dist_eq (by omega)]
          rcases hs₀B with rfl | h1 | rfl
          · simp only [w₀, ↓reduceIte, fig2Graph_adj_tri_tri, Fig2Vert.tri.injEq,
              true_and, Fin.ext_iff]; split_ifs <;> omega
          · exact absurd h1 hs₀_ne1
          · have hne20 : (Fig2Vert.tri i₀ 2 : Fig2Vert a) ≠ .tri i₀ 0 := by simp
            simp only [w₀, hne20, ↓reduceIte, fig2Graph_adj_tri_tri, Fig2Vert.tri.injEq,
              true_and, Fin.ext_iff]; split_ifs <;> omega
        · apply hdiff
          rw [fig2Graph_dist_eq (by omega), fig2Graph_dist_eq (by omega)]
          simp only [B, Finset.mem_insert, Finset.mem_singleton] at hsBi
          dsimp [w₀]
          by_cases hs0 : s₀ = .tri i₀ 0
          · rcases hsBi with rfl | rfl | rfl <;>
              simp only [hs0, ↓reduceIte, fig2Graph_adj_tri_tri, Fig2Vert.tri.injEq, hi, false_and]
          · rcases hsBi with rfl | rfl | rfl <;>
              simp only [hs0, ↓reduceIte, fig2Graph_adj_tri_tri, Fig2Vert.tri.injEq, hi, false_and]
      · obtain ⟨u, huS, huNot⟩ := Finset.not_subset.mp hsub
        have hnotMem : u ∉ Finset.univ.biUnion (fun i ↦ S ∩ B i) := fun hu ↦
          let ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hu
          huNot (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, (Finset.mem_inter.mp hi).2⟩)
        have hcard2 := Finset.card_le_card (Finset.insert_subset huS hbiUnion_sub)
        rw [Finset.card_insert_of_notMem hnotMem, Finset.card_biUnion
          fun i _ j _ hij ↦ (hdisj hij).mono inf_le_right inf_le_right] at hcard2
        have hsum : ∑ i : Fin a, (S ∩ B i).card = a := by simp [heq1]
        omega

/-- For `2 ≤ a`, `metricDim ((fig2Graph a).induce {u | u ≠ .hub}) = 2 * a`. -/
theorem metricDim_fig2Graph_del_hub {a : ℕ} (ha : 2 ≤ a) :
    ((fig2Graph a).induce {u : Fig2Vert a | u ≠ .hub}).metricDim = 2 * a := by
  let H := (fig2Graph a).induce {u : Fig2Vert a | u ≠ .hub}
  have hconn := fig2Graph_del_hub_connected (by omega : 1 ≤ a)
  refine le_antisymm ?_ ?_
  · let emb0 : Fin a ↪ {u : Fig2Vert a // u ≠ .hub} :=
      ⟨fun i ↦ ⟨.tri i 0, by simp⟩, fun i₁ i₂ h ↦ by injection h with h1; injection h1⟩
    let emb1 : Fin a ↪ {u : Fig2Vert a // u ≠ .hub} :=
      ⟨fun i ↦ ⟨.tri i 1, by simp⟩, fun i₁ i₂ h ↦ by injection h with h1; injection h1⟩
    let S : Finset {u : Fig2Vert a // u ≠ .hub} := Finset.univ.map emb0 ∪ Finset.univ.map emb1
    have hgen : H.IsMetricGenerator (S : Set {u : Fig2Vert a // u ≠ .hub}) := by
      rw [hconn.isMetricGenerator_iff_dist]
      intro ⟨x, hx⟩ ⟨y, hy⟩ hxy
      by_contra hall
      push Not at hall
      have h0 : ∀ i : Fin a, H.dist ⟨.tri i 0, by simp⟩ ⟨x, hx⟩ =
          H.dist ⟨.tri i 0, by simp⟩ ⟨y, hy⟩ := fun i ↦ hall (emb0 i) (by simp [S])
      have h1 : ∀ i : Fin a, H.dist ⟨.tri i 1, by simp⟩ ⟨x, hx⟩ =
          H.dist ⟨.tri i 1, by simp⟩ ⟨y, hy⟩ := fun i ↦ hall (emb1 i) (by simp [S])
      dsimp only [H] at h0 h1
      cases x with
      | top =>
        cases y with
        | top => exact hxy rfl
        | hub => exact absurd rfl hy
        | tri i₂ j₂ =>
          let i' : Fin a := ⟨if i₂.1 = 0 then 1 else 0, by split_ifs <;> omega⟩
          have hi' : i' ≠ i₂ := by simp only [ne_eq, Fin.ext_iff, i']; split_ifs <;> omega
          have hd := h0 i'
          rw [fig2Graph_del_hub_dist_eq (by omega), fig2Graph_del_hub_dist_eq (by omega)] at hd
          simp only [fig2Graph_adj_tri_top, fig2Graph_adj_tri_tri, Subtype.mk.injEq,
            reduceCtorEq, ↓reduceIte, Fig2Vert.tri.injEq, hi', false_and] at hd; omega
      | hub => exact absurd rfl hx
      | tri i₁ j₁ =>
        cases y with
        | top =>
          let i' : Fin a := ⟨if i₁.1 = 0 then 1 else 0, by split_ifs <;> omega⟩
          have hi' : i' ≠ i₁ := by simp only [ne_eq, Fin.ext_iff, i']; split_ifs <;> omega
          have hd := h0 i'
          rw [fig2Graph_del_hub_dist_eq (by omega), fig2Graph_del_hub_dist_eq (by omega)] at hd
          simp only [fig2Graph_adj_tri_tri, fig2Graph_adj_tri_top, Subtype.mk.injEq,
            reduceCtorEq, ↓reduceIte, Fig2Vert.tri.injEq, hi', false_and] at hd; omega
        | hub => exact absurd rfl hy
        | tri i₂ j₂ =>
          have hd0 := h0 i₁
          have hd1 := h1 i₁
          rw [fig2Graph_del_hub_dist_eq (by omega), fig2Graph_del_hub_dist_eq (by omega)] at hd0 hd1
          simp only [fig2Graph_adj_tri_tri] at hd0 hd1
          by_cases hi : i₁ = i₂
          · subst hi
            have hj : j₁ ≠ j₂ := fun h ↦ hxy (by cases h; rfl)
            have hj1 := j₁.2
            have hj2 := j₂.2
            have hj_val : j₁.1 ≠ j₂.1 := Fin.val_ne_of_ne hj
            simp only [Subtype.mk.injEq, Fig2Vert.tri.injEq, true_and] at hd0 hd1
            simp only [Fin.ext_iff] at hd0 hd1
            split_ifs at hd0 hd1 <;> omega
          · have hj1 := j₁.2
            simp only [Subtype.mk.injEq, Fig2Vert.tri.injEq, true_and, hi, false_and,
              ↓reduceIte] at hd0 hd1
            simp only [Fin.ext_iff] at hd0 hd1
            split_ifs at hd0 hd1 <;> omega
    calc H.metricDim ≤ S.card := metricDim_le_of_isMetricGenerator hgen
      _ ≤ (Finset.univ.map emb0).card + (Finset.univ.map emb1).card := Finset.card_union_le _ _
      _ = 2 * a := by simp; omega
  · obtain ⟨S, hcard, hS⟩ := H.exists_finset_card_eq_metricDim
    rw [← hcard]
    let B : Fin a → Finset {u : Fig2Vert a // u ≠ .hub} := fun i ↦
      {⟨.tri i 0, by simp⟩, ⟨.tri i 1, by simp⟩, ⟨.tri i 2, by simp⟩}
    have hdisj : ∀ ⦃i₁ i₂ : Fin a⦄, i₁ ≠ i₂ → Disjoint (B i₁) (B i₂) := fun i₁ i₂ hne ↦
      Finset.disjoint_left.mpr fun u hu₁ hu₂ ↦ by
        simp only [B, Finset.mem_insert, Finset.mem_singleton] at hu₁ hu₂
        rcases hu₁ with rfl | rfl | rfl <;> rcases hu₂ with h | h | h <;> cases h <;> exact hne rfl
    have hres5 : H.IsDistKResolvingSet 5 (S : Set {u : Fig2Vert a // u ≠ .hub}) :=
      (H.isDistKResolvingSet_iff_isMetricGenerator_of_ediam_le
        ((fig2Graph_del_hub_ediam_le_two (by omega)).trans (by norm_num)) S).mpr hS
    have hge2 : ∀ i : Fin a, 2 ≤ (S ∩ B i).card := by
      intro i
      let t0 : {u : Fig2Vert a // u ≠ .hub} := ⟨.tri i 0, by simp⟩
      let t1 : {u : Fig2Vert a // u ≠ .hub} := ⟨.tri i 1, by simp⟩
      let t2 : {u : Fig2Vert a // u ≠ .hub} := ⟨.tri i 2, by simp⟩
      have htwin : ∀ j₁ j₂ : Fin 3, j₁ ≠ j₂ →
          H.IsTwin ⟨.tri i j₁, by simp⟩ ⟨.tri i j₂, by simp⟩ := by
        intro j₁ j₂ hj
        rw [isTwin_iff_forall_adj_of_ne]
        refine ⟨by simp [hj], fun ⟨u, hu⟩ _ _ ↦ ?_⟩
        dsimp only [H]; rw [induce_adj, induce_adj]
        cases u with
        | top => rw [fig2Graph_adj_tri_top, fig2Graph_adj_tri_top]
        | hub => exact absurd rfl hu
        | tri i' j' =>
          rw [fig2Graph_adj_tri_tri, fig2Graph_adj_tri_tri]
          by_cases hi : i = i' <;> simp_all [eq_comm]
      have h01 := (htwin 0 1 (by decide)).exists_mem_of_isDistKResolvingSet hres5
      have h02 := (htwin 0 2 (by decide)).exists_mem_of_isDistKResolvingSet hres5
      have h12 := (htwin 1 2 (by decide)).exists_mem_of_isDistKResolvingSet hres5
      by_contra hlt
      have hle1 : ∀ x ∈ S, ∀ y ∈ S, x ∈ B i → y ∈ B i → x = y := fun x hx y hy hxB hyB ↦
        Finset.card_le_one.mp (by omega) x (Finset.mem_inter.mpr ⟨hx, hxB⟩)
          y (Finset.mem_inter.mpr ⟨hy, hyB⟩)
      by_cases c0 : t0 ∈ S <;> by_cases c1 : t1 ∈ S
      · exact absurd (hle1 _ c0 _ c1 (by simp [B, t0]) (by simp [B, t1])) (by simp [t0, t1])
      · exact absurd (hle1 _ c0 _ (h12.resolve_left c1) (by simp [B, t0]) (by simp [B]))
          (by simp [t0])
      · exact absurd (hle1 _ c1 _ (h02.resolve_left c0) (by simp [B, t1]) (by simp [B]))
          (by simp [t1])
      · exact c1 (h01.resolve_left c0)
    calc 2 * a = ∑ _i : Fin a, 2 := by simp [mul_comm]
      _ ≤ ∑ i : Fin a, (S ∩ B i).card := Finset.sum_le_sum fun i _ ↦ hge2 i
      _ = (Finset.univ.biUnion (fun i ↦ S ∩ B i)).card :=
        (Finset.card_biUnion fun i _ j _ hij ↦ (hdisj hij).mono inf_le_right inf_le_right).symm
      _ ≤ S.card := Finset.card_le_card fun u hu ↦
        let ⟨_, _, hi⟩ := Finset.mem_biUnion.mp hu; (Finset.mem_inter.mp hi).1
/-- For `2 ≤ a` and `1 ≤ k`, `distKDim (fig2Graph a) k = a + 1`. -/
theorem distKDim_fig2Graph {a k : ℕ} (ha : 2 ≤ a) (hk : 1 ≤ k) :
    (fig2Graph a).distKDim k = a + 1 :=
  ((fig2Graph a).distKDim_eq_metricDim_of_ediam_le
    (ediam_def ▸ iSup_le fun ⟨x, y⟩ ↦ (fig2Graph_edist_le_two (by omega) x y).trans
      (Nat.cast_le (α := ℕ∞).mpr (show 2 ≤ k + 1 by omega)))).trans (metricDim_fig2Graph ha)

/-- For `2 ≤ a` and `1 ≤ k`, `distKDim ((fig2Graph a).induce {u | u ≠ .hub}) k = 2 * a`. -/
theorem distKDim_fig2Graph_del_hub {a k : ℕ} (ha : 2 ≤ a) (hk : 1 ≤ k) :
    ((fig2Graph a).induce {u : Fig2Vert a | u ≠ .hub}).distKDim k = 2 * a :=
  (((fig2Graph a).induce {u : Fig2Vert a | u ≠ .hub}).distKDim_eq_metricDim_of_ediam_le
    ((fig2Graph_del_hub_ediam_le_two (by omega)).trans
      (Nat.cast_le (α := ℕ∞).mpr (show 2 ≤ k + 1 by omega)))).trans
    (metricDim_fig2Graph_del_hub ha)

/-- **Proposition 6.1(b)**: For every `N : ℕ`, there exist a finite connected graph `G` and a
vertex `v` such that `G - v` is connected and
`(G.induce {u | u ≠ v}).metricDim > G.metricDim + N`. -/
theorem prop_6_1_b (N : ℕ) :
    ∃ (a : ℕ) (G : SimpleGraph (Fig2Vert a)) (v : Fig2Vert a),
      G.Connected ∧ (G.induce {u : Fig2Vert a | u ≠ v}).Connected ∧
        (G.induce {u : Fig2Vert a | u ≠ v}).metricDim > G.metricDim + N :=
  ⟨N + 2, fig2Graph (N + 2), .hub, fig2Graph_connected (by omega),
    fig2Graph_del_hub_connected (by omega), by
    rw [metricDim_fig2Graph (by omega), metricDim_fig2Graph_del_hub (by omega)]; omega⟩
/-- **Corollary 6.3**: For every `k ≥ 1` and `N : ℕ`, there exist a finite connected graph `G` and a
vertex `v` such that `G - v` is connected and
`(G.induce {u | u ≠ v}).distKDim k > G.distKDim k + N`. -/
theorem cor_6_3 {k : ℕ} (hk : 1 ≤ k) (N : ℕ) :
    ∃ (a : ℕ) (G : SimpleGraph (Fig2Vert a)) (v : Fig2Vert a),
      G.Connected ∧ (G.induce {u : Fig2Vert a | u ≠ v}).Connected ∧
        (G.induce {u : Fig2Vert a | u ≠ v}).distKDim k > G.distKDim k + N :=
  ⟨N + 2, fig2Graph (N + 2), .hub, fig2Graph_connected (by omega),
    fig2Graph_del_hub_connected (by omega), by
    rw [distKDim_fig2Graph (by omega) hk, distKDim_fig2Graph_del_hub (by omega) hk]; omega⟩
/-- **Proposition 6.2(b)**: For every `N : ℕ`, there exist a finite connected graph `G` and a
vertex `v` such that `G - v` is connected and
`(G.induce {u | u ≠ v}).distKDim 1 > G.distKDim 1 + N`. -/
theorem adim_vdel_diff_unbounded (N : ℕ) :
    ∃ (a : ℕ) (G : SimpleGraph (Fig2Vert a)) (v : Fig2Vert a),
      G.Connected ∧ (G.induce {u : Fig2Vert a | u ≠ v}).Connected ∧
        (G.induce {u : Fig2Vert a | u ≠ v}).distKDim 1 > G.distKDim 1 + N :=
  cor_6_3 (le_refl 1) N
end FigureTwo
end Papers.arxiv_2106_08303
