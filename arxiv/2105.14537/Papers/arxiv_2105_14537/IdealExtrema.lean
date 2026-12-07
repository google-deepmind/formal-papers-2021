module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shai Haran,
"Meditations on the Farey Fractal", arXiv:2105.14537 (v2),
https://arxiv.org/abs/2105.14537. Original paper copyright (c) 2021 Shai Haran,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2105_14537.TriangleIdeals

import Mathlib.Tactic

/-!
# Local Extrema and Intertwining Theorem for Triangle Ideals

Formalization of the local extrema characterizations ((5.1)--(5.4)) of
Section 5 of Shai Haran, *Meditations on the Farey Fractal* (`arXiv:2105.14537v2`).

## Main declarations

- `Papers.arxiv_2105_14537.IdealSet.succ_treeLT_iff_upperChild_mem`,
  `Papers.arxiv_2105_14537.IdealSet.pred_treeLT_iff_lowerChild_mem`: exact tree-order
  orientation of consecutive boundary edges in $\partial c$.
- `Papers.arxiv_2105_14537.IdealSet.mem_maxSet_iff_adjacent_treeLT`,
  `Papers.arxiv_2105_14537.IdealSet.mem_maxSet_iff_eq_add_adjacent`: boundary-tree-maxima
  and mediant characterizations of $c^{\max}$ ((5.1)).
- `Papers.arxiv_2105_14537.IdealSet.Phi`,
  `Papers.arxiv_2105_14537.IdealSet.mem_Phi_iff_adjacent_treeLT`,
  `Papers.arxiv_2105_14537.IdealSet.exists_not_closed_Phi`,
  `Papers.arxiv_2105_14537.IdealSet.minSet`: local $\lideal$-minima $\Phi c$ and boundary
  extension $c^{\min} = \Phi c \amalg \{\underline{0}, \underline{\infty}\}$
  ((5.2)--(5.3)).
- `Papers.arxiv_2105_14537.IdealSet.card_maxSet_eq_card_Phi_add_one`,
  `Papers.arxiv_2105_14537.IdealSet.intertwining_maxSet_minSet`: strict intertwining of
  $c^{\max}$ and $c^{\min}$ along the boundary ordering for nonempty $\lideal$-sets
  ((5.4)).

## Source correspondence

- Equation (5.1): `Papers.arxiv_2105_14537.IdealSet.mem_maxSet_iff_adjacent_treeLT`,
  `Papers.arxiv_2105_14537.IdealSet.mem_maxSet_iff_eq_add_adjacent`.
- Equation (5.2): `Papers.arxiv_2105_14537.IdealSet.Phi`,
  `Papers.arxiv_2105_14537.IdealSet.mem_Phi_iff_adjacent_treeLT`.
- Equation (5.3): `Papers.arxiv_2105_14537.IdealSet.minSet`.
- Equation (5.4): `Papers.arxiv_2105_14537.IdealSet.card_maxSet_eq_card_Phi_add_one`,
  `Papers.arxiv_2105_14537.IdealSet.intertwining_maxSet_minSet`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_14537

namespace IdealSet

/-! ### Part 1: Boundary-Edge Tree Orientations and Local Maxima -/

private lemma treeDepth_le_of_treeLE {u w : PosRatPair} (h : u.TreeLE w) :
    u.treeDepth ≤ w.treeDepth := by
  rw [PosRatPair.treeLE_def] at h
  rcases h with ⟨k, rfl⟩
  rw [PosRatPair.treeDepth_iterate_mother]
  omega

private lemma eq_or_upperChild_treeLE_or_lowerChild_treeLE {v w : PosRatPair}
    (h : v.TreeLE w) :
    w = v ∨ v.upperChild.TreeLE w ∨ v.lowerChild.TreeLE w := by
  rcases lt_trichotomy v w with hlt | rfl | hlt
  · have hinf : v.treeInf w = v := PosRatPair.treeLE_iff_treeInf_eq_left.mp h
    have hc := (PosRatPair.lt_iff_treeInf_child_treeLE v w).mp hlt
    rw [hinf] at hc
    rcases hc with hup | hlo
    · exact Or.inr (Or.inl hup)
    · exfalso
      have hd := treeDepth_le_of_treeLE hlo
      rw [PosRatPair.treeDepth_lowerChild] at hd
      omega
  · exact Or.inl rfl
  · have hinf : w.treeInf v = v := by
      rw [PosRatPair.treeInf_comm]
      exact PosRatPair.treeLE_iff_treeInf_eq_left.mp h
    have hc := (PosRatPair.lt_iff_treeInf_child_treeLE w v).mp hlt
    rw [hinf] at hc
    rcases hc with hup | hlo
    · exfalso
      have hd := treeDepth_le_of_treeLE hup
      rw [PosRatPair.treeDepth_upperChild] at hd
      omega
    · exact Or.inr (Or.inr hlo)

private lemma vertex_mem_of_interior (c : IdealSet) {j : Fin (c.m + 1)}
    (hj0 : 0 < j.1) (hjm : j.1 < c.m) :
    ∃ w ∈ c, (w : FareyVertex) = c.vertex j :=
  c.vertex_posRat_of_ne (Fin.ne_of_val_ne hj0.ne') (Fin.ne_of_val_ne hjm.ne)

private lemma exists_index_eq_toVertex {c : IdealSet} {u : PosRatPair} (hu : u ∈ c) :
    ∃ k : Fin (c.m + 1), c.vertex k = (u : FareyVertex) :=
  c.mem_range_vertex_iff.mpr (Or.inr (Or.inr ⟨u, hu, rfl⟩))

private lemma between_index_absurd (c : IdealSet) {i₁ i₂ : Fin (c.m + 1)}
    (hadj : i₂.1 = i₁.1 + 1) {u : PosRatPair} (hu : u ∈ c)
    (h1 : c.vertex i₁ < (u : FareyVertex)) (h2 : (u : FareyVertex) < c.vertex i₂) : False := by
  obtain ⟨k, hk⟩ := c.exists_index_eq_toVertex hu
  have hk1 : i₁ < k := by
    by_contra hle
    exact h1.not_ge (hk ▸ c.strictMono_vertex.monotone (not_lt.mp hle))
  have hk2 : k < i₂ := by
    by_contra hle
    exact h2.not_ge (hk ▸ c.strictMono_vertex.monotone (not_lt.mp hle))
  have hlt1 : i₁.1 < k.1 := hk1
  have hlt2 : k.1 < i₂.1 := hk2
  omega

/-- Right-neighbor tree orientation for an interior boundary vertex: when $c_i = v \in c$, the
edge $[c_i, c_{i+1}]$ points up the Stern--Brocot tree ($c_i \lhd c_{i+1}$) if and only if
$v + v_+ \in c$. -/
theorem succ_treeLT_iff_upperChild_mem (c : IdealSet) {i : Fin (c.m + 1)} {v : PosRatPair}
    (hv : v ∈ c) (hi : c.vertex i = (v : FareyVertex)) (hlt : i.1 < c.m) :
    (c.vertex i).TreeLT (c.vertex ⟨i.1 + 1, by omega⟩) ↔ v.upperChild ∈ c := by
  let i₀ : Fin c.m := ⟨i.1, hlt⟩
  have he : IsFareyEdge (c.vertex i₀.castSucc) (c.vertex i₀.succ) := c.isFareyEdge_vertex i₀
  have hcast : c.vertex i₀.castSucc = c.vertex i := rfl
  have hsucc : c.vertex i₀.succ = c.vertex ⟨i.1 + 1, by omega⟩ := rfl
  rw [← hcast, ← hsucc]
  have hne : ¬ (c.vertex i₀.castSucc = FareyVertex.zero ∧
      c.vertex i₀.succ = FareyVertex.infty) := by
    rintro ⟨hz, _⟩
    rw [hcast, hi] at hz
    exact PosRatPair.toVertex_ne_zero v hz
  obtain ⟨hdich, hnot⟩ := he.treeLT_dichotomy hne
  constructor
  · intro hLT
    rcases hdich with ⟨_, w', hw', _⟩ | ⟨hR, _⟩
    · have hw_mem : w' ∈ c := by
        have hi1 : i.1 + 1 < c.m := by
          by_contra hlast
          have heq_last : i₀.succ = Fin.last c.m := Fin.ext (by simp [i₀]; omega)
          rw [heq_last, c.vertex_last] at hw'
          exact PosRatPair.toVertex_ne_infty w' hw'.symm
        obtain ⟨u, hu, hueq⟩ := c.vertex_mem_of_interior (j := ⟨i.1 + 1, by omega⟩)
          (by simp) hi1
        rwa [PosRatPair.toVertex_injective (hueq.trans hw')] at hu
      have hv_lt_w' : v < w' := by
        rw [← PosRatPair.toVertex_lt_toVertex, ← hi, ← hcast, ← hw']
        exact he.lt
      have hv_tree_w' : v.TreeLE w' := by
        rw [FareyVertex.treeLT_def] at hLT
        have hle := hLT.1
        rw [hcast, hi, hw', FareyVertex.coe_treeLE_coe] at hle
        exact hle
      rcases eq_or_upperChild_treeLE_or_lowerChild_treeLE hv_tree_w' with rfl | hup | hlo
      · exact absurd hv_lt_w' (lt_irrefl _)
      · exact c.closed_tree hw_mem hup
      · exact absurd (PosRatPair.lt_of_lowerChild_treeLE hlo) hv_lt_w'.asymm
    · exact absurd ⟨hLT, hR⟩ hnot
  · intro hup
    rcases hdich with ⟨hL, _⟩ | ⟨_, u', hu', hup_eq⟩
    · exact hL
    · exfalso
      have hu_eq : u' = v := PosRatPair.toVertex_injective (hu'.symm.trans (hcast ▸ hi))
      rw [hu_eq] at hup_eq
      have h1 : c.vertex i < (v.upperChild : FareyVertex) := by
        rw [hi, PosRatPair.toVertex_lt_toVertex]
        exact v.lt_upperChild
      have h2 : (v.upperChild : FareyVertex) < c.vertex ⟨i.1 + 1, by omega⟩ := by
        have hlt2 := v.upperChild.isFareyEdge_lower_upper.mediant_lt
        rw [PosRatPair.mediant_isFareyEdge_lower_upper, PosRatPair.upperVertex_upperChild] at hlt2
        rwa [← hsucc, hup_eq]
      exact c.between_index_absurd rfl hup h1 h2

/-- Left-neighbor tree orientation for an interior boundary vertex: when $c_i = v \in c$, the
edge $[c_{i-1}, c_i]$ points down the Stern--Brocot tree ($c_i \lhd c_{i-1}$) if and only if
$v + v_- \in c$. -/
theorem pred_treeLT_iff_lowerChild_mem (c : IdealSet) {i : Fin (c.m + 1)} {v : PosRatPair}
    (hv : v ∈ c) (hi : c.vertex i = (v : FareyVertex)) (hgt : 0 < i.1) :
    (c.vertex i).TreeLT (c.vertex ⟨i.1 - 1, by omega⟩) ↔ v.lowerChild ∈ c := by
  let i₀ : Fin c.m := ⟨i.1 - 1, by omega⟩
  have he : IsFareyEdge (c.vertex i₀.castSucc) (c.vertex i₀.succ) := c.isFareyEdge_vertex i₀
  have hcast : c.vertex i₀.castSucc = c.vertex ⟨i.1 - 1, by omega⟩ := rfl
  have hsucc : c.vertex i₀.succ = c.vertex i := by
    congr 1; exact Fin.ext (by simp [i₀]; omega)
  rw [← hcast, ← hsucc]
  have hne : ¬ (c.vertex i₀.castSucc = FareyVertex.zero ∧
      c.vertex i₀.succ = FareyVertex.infty) := by
    rintro ⟨_, hinf⟩
    rw [hsucc, hi] at hinf
    exact PosRatPair.toVertex_ne_infty v hinf
  obtain ⟨hdich, hnot⟩ := he.treeLT_dichotomy hne
  constructor
  · intro hLT
    rcases hdich with ⟨hL, _⟩ | ⟨_, u', hu', _⟩
    · exact absurd ⟨hL, hLT⟩ hnot
    · have hu_mem : u' ∈ c := by
        have hi0 : 0 < i.1 - 1 := by
          by_contra hfirst
          have heq_zero : i₀.castSucc = 0 := Fin.ext (by simp [i₀]; omega)
          rw [heq_zero, c.vertex_zero] at hu'
          exact PosRatPair.toVertex_ne_zero u' hu'.symm
        have him : i.1 - 1 < c.m := by omega
        obtain ⟨w, hw, hweq⟩ := c.vertex_mem_of_interior (j := ⟨i.1 - 1, by omega⟩) hi0 him
        rwa [PosRatPair.toVertex_injective (hweq.trans hu')] at hw
      have hu'_lt_v : u' < v := by
        rw [← PosRatPair.toVertex_lt_toVertex, ← hu', ← hi, ← hsucc]
        exact he.lt
      have hv_tree_u' : v.TreeLE u' := by
        rw [FareyVertex.treeLT_def] at hLT
        have hle := hLT.1
        rw [hsucc, hi, hu', FareyVertex.coe_treeLE_coe] at hle
        exact hle
      rcases eq_or_upperChild_treeLE_or_lowerChild_treeLE hv_tree_u' with rfl | hup | hlo
      · exact absurd hu'_lt_v (lt_irrefl _)
      · exact absurd (PosRatPair.lt_of_upperChild_treeLE hup) hu'_lt_v.asymm
      · exact c.closed_tree hu_mem hlo
  · intro hlo
    rcases hdich with ⟨_, w', hw', hlo_eq⟩ | ⟨hR, _⟩
    · exfalso
      have hw_eq : w' = v := PosRatPair.toVertex_injective (hw'.symm.trans (hsucc ▸ hi))
      rw [hw_eq] at hlo_eq
      have h1 : c.vertex ⟨i.1 - 1, by omega⟩ < (v.lowerChild : FareyVertex) := by
        have hlt1 := v.lowerChild.isFareyEdge_lower_upper.lt_mediant
        rw [PosRatPair.mediant_isFareyEdge_lower_upper, PosRatPair.lowerVertex_lowerChild] at hlt1
        rwa [← hcast, hlo_eq]
      have h2 : (v.lowerChild : FareyVertex) < c.vertex i := by
        rw [hi, PosRatPair.toVertex_lt_toVertex]
        exact v.lowerChild_lt
      exact c.between_index_absurd (i₁ := ⟨i.1 - 1, by omega⟩) (i₂ := i) (by simp; omega)
        hlo h1 h2
    · exact hR

private lemma interior_bounds_of_vertex_eq {c : IdealSet} {i : Fin (c.m + 1)} {v : PosRatPair}
    (hi : c.vertex i = (v : FareyVertex)) : 0 < i.1 ∧ i.1 < c.m := by
  have hi0 : 0 < i.1 := by
    by_contra h0
    have hiz : i = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
    rw [hiz, c.vertex_zero] at hi
    exact PosRatPair.toVertex_ne_zero v hi.symm
  have him : i.1 < c.m := by
    by_contra hm
    have hil : i = Fin.last c.m := Fin.ext (by simp only [Fin.val_last]; omega)
    rw [hil, c.vertex_last] at hi
    exact PosRatPair.toVertex_ne_infty v hi.symm
  exact ⟨hi0, him⟩

/-- Boundary-tree-maxima characterization ((5.1)): for $c_i = v \in c$,
$v \in c^{\max} \iff c_{i+1} \lhd c_i \land c_{i-1} \lhd c_i$. -/
theorem mem_maxSet_iff_adjacent_treeLT (c : IdealSet) {i : Fin (c.m + 1)} {v : PosRatPair}
    (hv : v ∈ c) (hi : c.vertex i = (v : FareyVertex)) :
    v ∈ c.maxSet ↔
      (∃ hlt : i.1 < c.m, (c.vertex ⟨i.1 + 1, by omega⟩).TreeLT (c.vertex i)) ∧
      (∃ hgt : 0 < i.1, (c.vertex ⟨i.1 - 1, by omega⟩).TreeLT (c.vertex i)) := by
  obtain ⟨hi0, him⟩ := interior_bounds_of_vertex_eq hi
  have hsucc := c.succ_treeLT_iff_upperChild_mem hv hi him
  have hpred := c.pred_treeLT_iff_lowerChild_mem hv hi hi0
  rw [mem_maxSet]
  have h1 : v.upperChild ∉ c ↔
      ∃ hlt : i.1 < c.m, (c.vertex ⟨i.1 + 1, by omega⟩).TreeLT (c.vertex i) := by
    refine ⟨fun hnot ↦ ⟨him, ?_⟩, ?_⟩
    · let i₀ : Fin c.m := ⟨i.1, him⟩
      have he : IsFareyEdge (c.vertex i₀.castSucc) (c.vertex i₀.succ) := c.isFareyEdge_vertex i₀
      have hne : ¬ (c.vertex i₀.castSucc = FareyVertex.zero ∧
          c.vertex i₀.succ = FareyVertex.infty) := by
        rintro ⟨hz, _⟩
        change c.vertex i = FareyVertex.zero at hz
        rw [hi] at hz
        exact PosRatPair.toVertex_ne_zero v hz
      rcases (he.treeLT_dichotomy hne).1 with ⟨hL, _⟩ | ⟨hR, _⟩
      · exact absurd (hsucc.mp hL) hnot
      · exact hR
    · rintro ⟨_, hLT⟩ hup
      exact FareyVertex.treeLT_asymm (hsucc.mpr hup) hLT
  have h2 : v.lowerChild ∉ c ↔
      ∃ hgt : 0 < i.1, (c.vertex ⟨i.1 - 1, by omega⟩).TreeLT (c.vertex i) := by
    refine ⟨fun hnot ↦ ⟨hi0, ?_⟩, ?_⟩
    · let i₀ : Fin c.m := ⟨i.1 - 1, by omega⟩
      have he : IsFareyEdge (c.vertex i₀.castSucc) (c.vertex i₀.succ) := c.isFareyEdge_vertex i₀
      have hcast : c.vertex i₀.castSucc = c.vertex ⟨i.1 - 1, by omega⟩ := rfl
      have hsucc' : c.vertex i₀.succ = c.vertex i := by
        congr 1; exact Fin.ext (by simp [i₀]; omega)
      have hne : ¬ (c.vertex i₀.castSucc = FareyVertex.zero ∧
          c.vertex i₀.succ = FareyVertex.infty) := by
        rintro ⟨_, hinf⟩
        rw [hsucc', hi] at hinf
        exact PosRatPair.toVertex_ne_infty v hinf
      rcases (he.treeLT_dichotomy hne).1 with ⟨hL, _⟩ | ⟨hR, _⟩
      · exact hcast ▸ hsucc' ▸ hL
      · exact absurd (hpred.mp (hcast ▸ hsucc' ▸ hR)) hnot
    · rintro ⟨_, hLT⟩ hlo
      exact FareyVertex.treeLT_asymm (hpred.mpr hlo) hLT
  exact ⟨fun ⟨_, hu, hl⟩ ↦ ⟨h1.mp hu, h2.mp hl⟩,
    fun ⟨hu, hl⟩ ↦ ⟨hv, h1.mpr hu, h2.mpr hl⟩⟩

private lemma eq_lowerVertex_upperVertex_of_mediant {u w : FareyVertex} (h : IsFareyEdge u w)
    {v : PosRatPair} (hx : v.x = u.x + w.x) (hy : v.y = u.y + w.y) :
    u = v.lowerVertex ∧ w = v.upperVertex := by
  let g : SL2Nat := sl2NatEquivFareyEdge.symm ⟨(u, w), h⟩
  have hu : FareyVertex.zero.act g = u := by
    rw [FareyVertex.zero_act, sl2NatEquivFareyEdge.apply_symm_apply]
  have hw : FareyVertex.infty.act g = w := by
    rw [FareyVertex.infty_act, sl2NatEquivFareyEdge.apply_symm_apply]
  have h1 : PosRatPair.one.act g = v := by
    ext
    · apply Int.ofNat_inj.mp
      simp only [PosRatPair.act_x, PosRatPair.one_x, PosRatPair.one_y, Nat.cast_one, one_mul,
        g, sl2NatEquivFareyEdge_symm_00, sl2NatEquivFareyEdge_symm_10]
      exact_mod_cast hx.symm
    · apply Int.ofNat_inj.mp
      simp only [PosRatPair.act_y, PosRatPair.one_x, PosRatPair.one_y, Nat.cast_one, one_mul,
        g, sl2NatEquivFareyEdge_symm_01, sl2NatEquivFareyEdge_symm_11]
      exact_mod_cast hy.symm
  have hg : g = v.toSL2Nat := by rw [← h1, PosRatPair.toSL2Nat_one_act]
  rw [hg] at hu hw
  rw [← PosRatPair.lowerVertex_def] at hu
  rw [← PosRatPair.upperVertex_def] at hw
  exact ⟨hu.symm, hw.symm⟩

/-- Mediant characterization of maximal leaves ((5.1)): for $c_i = v \in c$,
$v \in c^{\max} \iff c_i = c_{i+1} + c_{i-1}$ (coordinatewise $v = c_{i-1} + c_{i+1}$). -/
theorem mem_maxSet_iff_eq_add_adjacent (c : IdealSet) {i : Fin (c.m + 1)} {v : PosRatPair}
    (hv : v ∈ c) (hi : c.vertex i = (v : FareyVertex)) :
    v ∈ c.maxSet ↔
      ∃ (_ : 0 < i.1) (_ : i.1 < c.m),
        v.x = (c.vertex ⟨i.1 - 1, by omega⟩).x + (c.vertex ⟨i.1 + 1, by omega⟩).x ∧
        v.y = (c.vertex ⟨i.1 - 1, by omega⟩).y + (c.vertex ⟨i.1 + 1, by omega⟩).y := by
  obtain ⟨hi0, him⟩ := interior_bounds_of_vertex_eq hi
  have hsucc := c.succ_treeLT_iff_upperChild_mem hv hi him
  have hpred := c.pred_treeLT_iff_lowerChild_mem hv hi hi0
  rw [mem_maxSet]
  constructor
  · rintro ⟨_, hup_not, hlo_not⟩
    let iR : Fin c.m := ⟨i.1, him⟩
    have heR : IsFareyEdge (c.vertex iR.castSucc) (c.vertex iR.succ) := c.isFareyEdge_vertex iR
    have hneR : ¬ (c.vertex iR.castSucc = FareyVertex.zero ∧
        c.vertex iR.succ = FareyVertex.infty) := by
      rintro ⟨hz, _⟩
      change c.vertex i = FareyVertex.zero at hz
      rw [hi] at hz
      exact PosRatPair.toVertex_ne_zero v hz
    have hR : c.vertex ⟨i.1 + 1, by omega⟩ = v.upperVertex := by
      rcases (heR.treeLT_dichotomy hneR).1 with ⟨hL, _⟩ | ⟨_, u', hu', hup_eq⟩
      · exact absurd (hsucc.mp hL) hup_not
      · have : u' = v := PosRatPair.toVertex_injective (hu'.symm.trans hi)
        exact this ▸ hup_eq
    let iL : Fin c.m := ⟨i.1 - 1, by omega⟩
    have heL : IsFareyEdge (c.vertex iL.castSucc) (c.vertex iL.succ) := c.isFareyEdge_vertex iL
    have hcastL : c.vertex iL.castSucc = c.vertex ⟨i.1 - 1, by omega⟩ := rfl
    have hsuccL : c.vertex iL.succ = c.vertex i := by
      congr 1; exact Fin.ext (by simp [iL]; omega)
    have hneL : ¬ (c.vertex iL.castSucc = FareyVertex.zero ∧
        c.vertex iL.succ = FareyVertex.infty) := by
      rintro ⟨_, hinf⟩
      rw [hsuccL, hi] at hinf
      exact PosRatPair.toVertex_ne_infty v hinf
    have hL : c.vertex ⟨i.1 - 1, by omega⟩ = v.lowerVertex := by
      rcases (heL.treeLT_dichotomy hneL).1 with ⟨_, w', hw', hlo_eq⟩ | ⟨hR', _⟩
      · have : w' = v := PosRatPair.toVertex_injective (hw'.symm.trans (hsuccL ▸ hi))
        exact hcastL ▸ this ▸ hlo_eq
      · exact absurd (hpred.mp (hcastL ▸ hsuccL ▸ hR')) hlo_not
    have hm := v.mediant_isFareyEdge_lower_upper
    refine ⟨hi0, him, ?_, ?_⟩
    · rw [hL, hR]; exact (congrArg PosRatPair.x hm).symm
    · rw [hL, hR]; exact (congrArg PosRatPair.y hm).symm
  · rintro ⟨_, _, hx, hy⟩
    let u := c.vertex ⟨i.1 - 1, by omega⟩
    let w := c.vertex ⟨i.1 + 1, by omega⟩
    have heL : IsFareyEdge u (v : FareyVertex) := by
      rw [← hi]
      have h := c.isFareyEdge_vertex ⟨i.1 - 1, by omega⟩
      have h1 : (⟨i.1 - 1, by omega⟩ : Fin c.m).castSucc = ⟨i.1 - 1, by omega⟩ := rfl
      have h2 : (⟨i.1 - 1, by omega⟩ : Fin c.m).succ = i :=
        Fin.ext (by simp; omega)
      rwa [h1, h2] at h
    have hdet : IsFareyEdge u w := by
      rw [isFareyEdge_iff] at heL ⊢
      have hx' : (v.x : ℤ) = (u.x : ℤ) + (w.x : ℤ) := by exact_mod_cast hx
      have hy' : (v.y : ℤ) = (u.y : ℤ) + (w.y : ℤ) := by exact_mod_cast hy
      simp only [PosRatPair.toVertex_x, PosRatPair.toVertex_y] at heL
      rw [hx', hy'] at heL
      linear_combination heL
    obtain ⟨hu_eq, hw_eq⟩ := eq_lowerVertex_upperVertex_of_mediant hdet hx hy
    have hR : (c.vertex ⟨i.1 + 1, by omega⟩).TreeLT (c.vertex i) := by
      change w.TreeLT (c.vertex i)
      rw [hw_eq, hi]
      exact v.upperVertex_treeLT
    have hL : (c.vertex ⟨i.1 - 1, by omega⟩).TreeLT (c.vertex i) := by
      change u.TreeLT (c.vertex i)
      rw [hu_eq, hi]
      exact v.lowerVertex_treeLT
    have h1 := (c.mem_maxSet_iff_adjacent_treeLT hv hi).mpr ⟨⟨him, hR⟩, ⟨hi0, hL⟩⟩
    exact (mem_maxSet.mp h1)

/-! ### Part 2: Local Minima $\Phi c$ and $c^{\min}$ -/

/-- Local $\lideal$-minima $\Phi c = \{v \in c \mid v + v_+ \in c \land v + v_- \in c\}$
((5.2)). -/
@[expose] noncomputable def Phi (c : IdealSet) : Finset PosRatPair :=
  c.carrier.filter fun v ↦ v.upperChild ∈ c.carrier ∧ v.lowerChild ∈ c.carrier

lemma Phi_def (c : IdealSet) :
    c.Phi = c.carrier.filter fun v ↦ v.upperChild ∈ c.carrier ∧ v.lowerChild ∈ c.carrier := rfl

@[simp, grind =] lemma mem_Phi {c : IdealSet} {v : PosRatPair} :
    v ∈ c.Phi ↔ v ∈ c ∧ v.upperChild ∈ c ∧ v.lowerChild ∈ c := by
  simp [Phi_def]

lemma Phi_subset (c : IdealSet) : c.Phi ⊆ c.carrier := Finset.filter_subset _ _

@[simp, grind =] lemma Phi_empty : empty.Phi = ∅ := by ext; simp

@[simp, grind =] lemma Phi_root : root.Phi = ∅ := by
  ext v
  simp only [mem_Phi, mem_root, Finset.notMem_empty, iff_false, not_and]
  rintro rfl hup _
  exact PosRatPair.one.lt_upperChild.ne hup.symm

lemma disjoint_maxSet_Phi (c : IdealSet) : Disjoint c.maxSet c.Phi := by
  rw [Finset.disjoint_left]
  intro v hvmax hvphi
  rw [mem_maxSet] at hvmax
  rw [mem_Phi] at hvphi
  exact hvmax.2.1 hvphi.2.1

/-- Boundary-tree-minima characterization ((5.2)): for $c_i = v \in c$,
$v \in \Phi c \iff c_i \lhd c_{i+1} \land c_i \lhd c_{i-1}$. -/
theorem mem_Phi_iff_adjacent_treeLT (c : IdealSet) {i : Fin (c.m + 1)} {v : PosRatPair}
    (hv : v ∈ c) (hi : c.vertex i = (v : FareyVertex)) :
    v ∈ c.Phi ↔
      (∃ hlt : i.1 < c.m, (c.vertex i).TreeLT (c.vertex ⟨i.1 + 1, by omega⟩)) ∧
      (∃ hgt : 0 < i.1, (c.vertex i).TreeLT (c.vertex ⟨i.1 - 1, by omega⟩)) := by
  obtain ⟨hi0, him⟩ := interior_bounds_of_vertex_eq hi
  have hsucc := c.succ_treeLT_iff_upperChild_mem hv hi him
  have hpred := c.pred_treeLT_iff_lowerChild_mem hv hi hi0
  rw [mem_Phi]
  constructor
  · rintro ⟨_, hu, hl⟩
    exact ⟨⟨him, hsucc.mpr hu⟩, ⟨hi0, hpred.mpr hl⟩⟩
  · rintro ⟨⟨_, hu⟩, ⟨_, hl⟩⟩
    exact ⟨hv, hsucc.mp hu, hpred.mp hl⟩

/-- Witness that $\Phi c$ is not downward closed under $\unlhd$ in general: for
$c = \{\underline{1}, (1, 2), (2, 3), (1, 3)\}$, $(1, 2) \in \Phi c$ while
$M(1, 2) = \underline{1} \notin \Phi c$. -/
theorem exists_not_closed_Phi :
    ∃ c : IdealSet, ∃ v ∈ c.Phi, v.mother ∉ c.Phi := by
  let v₁ := PosRatPair.one.upperChild
  let c₀ := root.insertMotherClosed (w := v₁)
    (Or.inr (by simp [v₁, PosRatPair.mother_upperChild]))
  let c₁ := c₀.insertMotherClosed (w := v₁.upperChild)
    (Or.inr (by simp [c₀, v₁, PosRatPair.mother_upperChild]))
  let c := c₁.insertMotherClosed (w := v₁.lowerChild)
    (Or.inr (by simp [c₁, c₀, v₁, PosRatPair.mother_lowerChild]))
  refine ⟨c, v₁, ?_, ?_⟩
  · rw [mem_Phi]
    refine ⟨?_, ?_, ?_⟩ <;> simp [c, c₁, c₀, v₁]
  · rw [mem_Phi, not_and]
    intro _ ⟨_, hlo⟩
    have hm1 : v₁.mother = PosRatPair.one := PosRatPair.mother_upperChild _
    rw [hm1] at hlo
    have hmem : PosRatPair.one.lowerChild ∈ c := hlo
    simp only [c, c₁, c₀, v₁, mem_insertMotherClosed, mem_root] at hmem
    rcases hmem with h | h | h | h
    · exact absurd (congrArg PosRatPair.y h) (by simp)
    · exact absurd (congrArg PosRatPair.x h) (by simp)
    · exact absurd (congrArg PosRatPair.x h) (by simp)
    · exact PosRatPair.lowerChild_ne_one _ h

/-- Extended local-minima boundary set
$c^{\min} = \Phi c \amalg \{\underline{0}, \underline{\infty}\}$ inside $\mathcal{G}_0$
((5.3)). -/
@[expose] noncomputable def minSet (c : IdealSet) : Finset FareyVertex :=
  insert FareyVertex.zero (insert FareyVertex.infty (c.Phi.image PosRatPair.toVertex))

lemma minSet_def (c : IdealSet) :
    c.minSet =
      insert FareyVertex.zero (insert FareyVertex.infty (c.Phi.image PosRatPair.toVertex)) := rfl

lemma zero_mem_minSet (c : IdealSet) : FareyVertex.zero ∈ c.minSet := by
  simp [minSet_def]

lemma infty_mem_minSet (c : IdealSet) : FareyVertex.infty ∈ c.minSet := by
  simp [minSet_def]

@[simp, grind =] lemma mem_minSet {c : IdealSet} {u : FareyVertex} :
    u ∈ c.minSet ↔ u = FareyVertex.zero ∨ u = FareyVertex.infty ∨
      ∃ v ∈ c.Phi, (v : FareyVertex) = u := by
  simp [minSet_def]

@[grind =] lemma toVertex_mem_minSet_iff {c : IdealSet} {v : PosRatPair} :
    (v : FareyVertex) ∈ c.minSet ↔ v ∈ c.Phi := by
  simp [mem_minSet, PosRatPair.toVertex_ne_zero, PosRatPair.toVertex_ne_infty]

lemma card_minSet (c : IdealSet) : c.minSet.card = c.Phi.card + 2 := by
  rw [minSet_def]
  have hz : FareyVertex.zero ∉ insert FareyVertex.infty (c.Phi.image PosRatPair.toVertex) := by
    simp [FareyVertex.zero_lt_infty.ne, PosRatPair.toVertex_ne_zero]
  have hi : FareyVertex.infty ∉ c.Phi.image PosRatPair.toVertex := by
    simp [PosRatPair.toVertex_ne_infty]
  rw [Finset.card_insert_of_notMem hz, Finset.card_insert_of_notMem hi,
    Finset.card_image_of_injective _ PosRatPair.toVertex_injective]

/-! ### Part 3: Intertwining of $c^{\max}$ and $c^{\min}$ -/

private lemma range'_step_one_succ : ∀ s n : ℕ, List.range' s (n + 1) = List.range' s n ++ [s + n]
  | s, 0 => by simp
  | s, n + 1 => by
    rw [List.range'_succ, range'_step_one_succ (s + 1) n, List.range'_succ]
    simp [Nat.add_assoc, Nat.add_comm 1 n]

private def switchMaxIdxs (f : ℕ → Bool) (n : ℕ) : List ℕ :=
  (List.range' 1 n).filter fun k ↦ f (k - 1) && !(f k)

private def switchMinIdxs (f : ℕ → Bool) (n : ℕ) : List ℕ :=
  (List.range' 1 n).filter fun k ↦ !(f (k - 1)) && f k

private lemma switchMaxIdxs_succ (f : ℕ → Bool) (n : ℕ) :
    switchMaxIdxs f (n + 1) =
      switchMaxIdxs f n ++ (if f n = true ∧ f (n + 1) = false then [n + 1] else []) := by
  have hr : List.range' 1 (n + 1) = List.range' 1 n ++ [n + 1] := by
    rw [range'_step_one_succ, Nat.add_comm 1 n]
  rw [switchMaxIdxs, hr, List.filter_append]
  change switchMaxIdxs f n ++ [n + 1].filter (fun k ↦ f (k - 1) && !(f k)) = _
  congr 1
  cases h1 : f n <;> cases h2 : f (n + 1) <;> simp [h1, h2]

private lemma switchMinIdxs_succ (f : ℕ → Bool) (n : ℕ) :
    switchMinIdxs f (n + 1) =
      switchMinIdxs f n ++ (if f n = false ∧ f (n + 1) = true then [n + 1] else []) := by
  have hr : List.range' 1 (n + 1) = List.range' 1 n ++ [n + 1] := by
    rw [range'_step_one_succ, Nat.add_comm 1 n]
  rw [switchMinIdxs, hr, List.filter_append]
  change switchMinIdxs f n ++ [n + 1].filter (fun k ↦ !(f (k - 1)) && f k) = _
  congr 1
  cases h1 : f n <;> cases h2 : f (n + 1) <;> simp [h1, h2]

private lemma switchMaxIdxs_sortedLT (f : ℕ → Bool) (n : ℕ) : (switchMaxIdxs f n).SortedLT :=
  (List.sortedLT_iff_pairwise.mpr
    ((List.sortedLT_iff_pairwise.mp (List.sortedLT_range' 1 n (by omega))).filter _))

private lemma switchMinIdxs_sortedLT (f : ℕ → Bool) (n : ℕ) : (switchMinIdxs f n).SortedLT :=
  (List.sortedLT_iff_pairwise.mpr
    ((List.sortedLT_iff_pairwise.mp (List.sortedLT_range' 1 n (by omega))).filter _))

private lemma mem_range'_step_one {s n k : ℕ} : k ∈ List.range' s n ↔ s ≤ k ∧ k < s + n := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    rw [List.range'_succ, List.mem_cons, ih]
    omega

private lemma mem_switchMaxIdxs_iff (f : ℕ → Bool) (n k : ℕ) :
    k ∈ switchMaxIdxs f n ↔ 1 ≤ k ∧ k ≤ n ∧ f (k - 1) = true ∧ f k = false := by
  simp only [switchMaxIdxs, List.mem_filter, mem_range'_step_one, Bool.and_eq_true]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨h1, by omega, h3, by simpa using h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨h1, by omega⟩, h3, by simp [h4]⟩

private lemma mem_switchMinIdxs_iff (f : ℕ → Bool) (n k : ℕ) :
    k ∈ switchMinIdxs f n ↔ 1 ≤ k ∧ k ≤ n ∧ f (k - 1) = false ∧ f k = true := by
  simp only [switchMinIdxs, List.mem_filter, mem_range'_step_one, Bool.and_eq_true]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨h1, by omega, by simpa using h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨h1, by omega⟩, by simp [h3], h4⟩

private lemma bool_switches_aux (f : ℕ → Bool) (hf0 : f 0 = true) (n : ℕ) :
    (f n = true →
      (switchMaxIdxs f n).length = (switchMinIdxs f n).length ∧
      (∀ hm : 0 < (switchMinIdxs f n).length,
        (switchMinIdxs f n)[(switchMinIdxs f n).length - 1] ≤ n) ∧
      (∀ (p : ℕ) (hpA : p < (switchMaxIdxs f n).length)
          (hpB : p < (switchMinIdxs f n).length),
        (switchMaxIdxs f n)[p] < (switchMinIdxs f n)[p]) ∧
      (∀ (p : ℕ) (hpB : p < (switchMinIdxs f n).length)
          (hpA : p + 1 < (switchMaxIdxs f n).length),
        (switchMinIdxs f n)[p] < (switchMaxIdxs f n)[p + 1])) ∧
    (f n = false →
      (switchMaxIdxs f n).length = (switchMinIdxs f n).length + 1 ∧
      (∀ hm : (switchMinIdxs f n).length < (switchMaxIdxs f n).length,
        (switchMaxIdxs f n)[(switchMinIdxs f n).length] ≤ n) ∧
      (∀ (p : ℕ) (hpA : p < (switchMaxIdxs f n).length)
          (hpB : p < (switchMinIdxs f n).length),
        (switchMaxIdxs f n)[p] < (switchMinIdxs f n)[p]) ∧
      (∀ (p : ℕ) (hpB : p < (switchMinIdxs f n).length)
          (hpA : p + 1 < (switchMaxIdxs f n).length),
        (switchMinIdxs f n)[p] < (switchMaxIdxs f n)[p + 1])) := by
  induction n with
  | zero =>
    constructor
    · intro _
      simp [switchMaxIdxs, switchMinIdxs]
    · intro hf
      rw [hf0] at hf
      cases hf
  | succ n ih =>
    cases hfn : f n
    · obtain ⟨hlen, hlast, hlt1, hlt2⟩ := ih.2 hfn
      cases hfn1 : f (n + 1)
      · have hA : switchMaxIdxs f (n + 1) = switchMaxIdxs f n := by
          simp [switchMaxIdxs_succ, hfn, hfn1]
        have hB : switchMinIdxs f (n + 1) = switchMinIdxs f n := by
          simp [switchMinIdxs_succ, hfn, hfn1]
        refine ⟨(fun h ↦ nomatch h), fun _ ↦ ?_⟩
        simp only [hA, hB]
        exact ⟨hlen, fun hm ↦ (hlast hm).trans (Nat.le_succ n), hlt1, hlt2⟩
      · have hA : switchMaxIdxs f (n + 1) = switchMaxIdxs f n := by
          simp [switchMaxIdxs_succ, hfn, hfn1]
        have hB : switchMinIdxs f (n + 1) = switchMinIdxs f n ++ [n + 1] := by
          simp [switchMinIdxs_succ, hfn, hfn1]
        refine ⟨fun _ ↦ ?_, (fun h ↦ nomatch h)⟩
        refine ⟨by rw [hA, hB, List.length_append, List.length_singleton, hlen], ?_, ?_, ?_⟩
        · intro hm
          have heq : (switchMinIdxs f (n + 1))[(switchMinIdxs f (n + 1)).length - 1] = n + 1 := by
            simp only [hB, List.length_append, List.length_singleton, Nat.add_sub_cancel]
            rw [List.getElem_append_right le_rfl]
            simp
          rw [heq]
        · intro p hpA hpB
          simp only [hA] at hpA ⊢
          have hp' : p < (switchMinIdxs f n).length + 1 := by
            simpa [hB, List.length_append, List.length_singleton] using hpB
          by_cases hlt_p : p < (switchMinIdxs f n).length
          · have heq : (switchMinIdxs f (n + 1))[p] = (switchMinIdxs f n)[p] := by
              simp only [hB]; exact List.getElem_append_left hlt_p
            rw [heq]
            exact hlt1 p hpA hlt_p
          · have hpe : p = (switchMinIdxs f n).length := by omega
            have heq : (switchMinIdxs f (n + 1))[p] = n + 1 := by
              simp only [hB, hpe]; rw [List.getElem_append_right le_rfl]; simp
            rw [heq]
            have hlt_n := hlast (by omega)
            have hpk : (switchMaxIdxs f n)[p] =
                (switchMaxIdxs f n)[(switchMinIdxs f n).length] := by
              congr 1
            omega
        · intro p hpB hpA
          simp only [hA] at hpA ⊢
          have hp' : p < (switchMinIdxs f n).length := by omega
          have heq : (switchMinIdxs f (n + 1))[p] = (switchMinIdxs f n)[p] := by
            simp only [hB]; exact List.getElem_append_left hp'
          rw [heq]
          exact hlt2 p hp' hpA
    · obtain ⟨hlen, hlast, hlt1, hlt2⟩ := ih.1 hfn
      cases hfn1 : f (n + 1)
      · have hA : switchMaxIdxs f (n + 1) = switchMaxIdxs f n ++ [n + 1] := by
          simp [switchMaxIdxs_succ, hfn, hfn1]
        have hB : switchMinIdxs f (n + 1) = switchMinIdxs f n := by
          simp [switchMinIdxs_succ, hfn, hfn1]
        refine ⟨(fun h ↦ nomatch h), fun _ ↦ ?_⟩
        refine ⟨by rw [hA, hB, List.length_append, List.length_singleton, hlen], ?_, ?_, ?_⟩
        · intro hm
          have heq : (switchMaxIdxs f (n + 1))[(switchMinIdxs f (n + 1)).length] = n + 1 := by
            simp only [hA, hB, ← hlen]
            rw [List.getElem_append_right le_rfl]
            simp
          rw [heq]
        · intro p hpA hpB
          simp only [hB] at hpB ⊢
          have hlt_p : p < (switchMaxIdxs f n).length := by omega
          have heq : (switchMaxIdxs f (n + 1))[p] = (switchMaxIdxs f n)[p] := by
            simp only [hA]; exact List.getElem_append_left hlt_p
          rw [heq]
          exact hlt1 p hlt_p hpB
        · intro p hpB hpA
          simp only [hB] at hpB ⊢
          have hpA' : p + 1 < (switchMaxIdxs f n).length + 1 := by
            simpa [hA, List.length_append, List.length_singleton] using hpA
          by_cases hp1 : p + 1 < (switchMaxIdxs f n).length
          · have heq : (switchMaxIdxs f (n + 1))[p + 1] = (switchMaxIdxs f n)[p + 1] := by
              simp only [hA]; exact List.getElem_append_left hp1
            rw [heq]
            exact hlt2 p hpB hp1
          · have hpe : p + 1 = (switchMaxIdxs f n).length := by omega
            have heq : (switchMaxIdxs f (n + 1))[p + 1] = n + 1 := by
              simp only [hA, hpe]; rw [List.getElem_append_right le_rfl]; simp
            rw [heq]
            have hle := hlast (by omega)
            have hpl : p = (switchMinIdxs f n).length - 1 := by omega
            have hpk : (switchMinIdxs f n)[p] =
                (switchMinIdxs f n)[(switchMinIdxs f n).length - 1] := by
              congr 1
            omega
      · have hA : switchMaxIdxs f (n + 1) = switchMaxIdxs f n := by
          simp [switchMaxIdxs_succ, hfn, hfn1]
        have hB : switchMinIdxs f (n + 1) = switchMinIdxs f n := by
          simp [switchMinIdxs_succ, hfn, hfn1]
        refine ⟨fun _ ↦ ?_, fun h ↦ nomatch h⟩
        simp only [hA, hB]
        exact ⟨hlen, fun hm ↦ (hlast hm).trans (Nat.le_succ n), hlt1, hlt2⟩

private noncomputable def edgeUpDir (c : IdealSet) (k : ℕ) : Bool :=
  by
    classical
    exact if hk : k < c.m then
      decide ((c.vertex ⟨k, by omega⟩).TreeLT (c.vertex ⟨k + 1, by omega⟩))
    else false

private lemma edgeUpDir_eq_decide (c : IdealSet) {k : ℕ} (hk : k < c.m) :
    edgeUpDir c k =
      @decide ((c.vertex ⟨k, by omega⟩).TreeLT (c.vertex ⟨k + 1, by omega⟩))
        (FareyVertex.instDecidableRelTreeLT _ _) := by
  classical
  simp only [edgeUpDir, hk, ↓reduceDIte]

private lemma edgeUpDir_zero (c : IdealSet) (hc : c.carrier.Nonempty) :
    edgeUpDir c 0 = true := by
  have hm : 2 ≤ c.m := nonempty_iff_two_le_m.mp hc
  rw [edgeUpDir_eq_decide c (by omega), decide_eq_true_eq]
  obtain ⟨v, hv, hveq⟩ := c.vertex_mem_of_interior (j := ⟨1, by omega⟩) (by simp) (by simp; omega)
  have hz : (⟨0, by omega⟩ : Fin (c.m + 1)) = 0 := rfl
  rw [hz, c.vertex_zero, ← hveq, FareyVertex.treeLT_def, FareyVertex.treeLE_def]
  exact ⟨Or.inr (Or.inl ⟨Or.inl rfl, PosRatPair.toVertex_ne_zero v,
    PosRatPair.toVertex_ne_infty v⟩), (PosRatPair.toVertex_ne_zero v).symm⟩

private lemma edgeUpDir_last (c : IdealSet) (hc : c.carrier.Nonempty) :
    edgeUpDir c (c.m - 1) = false := by
  have hm : 2 ≤ c.m := nonempty_iff_two_le_m.mp hc
  rw [edgeUpDir_eq_decide c (by omega), decide_eq_false_iff_not]
  intro hLT
  have h1 : (⟨c.m - 1 + 1, by omega⟩ : Fin (c.m + 1)) = Fin.last c.m :=
    Fin.ext (by simp; omega)
  rw [h1, c.vertex_last, FareyVertex.treeLT_def, FareyVertex.treeLE_def] at hLT
  obtain ⟨w, _, hweq⟩ := c.vertex_mem_of_interior (j := ⟨c.m - 1, by omega⟩)
    (by simp; omega) (by simp; omega)
  rw [← hweq] at hLT
  rcases hLT.1 with hEq | ⟨h0i, hne0, hnei⟩ | ⟨_, w', _, hweq2, _⟩
  · exact PosRatPair.toVertex_ne_infty w hEq
  · rcases h0i with h0 | hi
    · exact PosRatPair.toVertex_ne_zero w h0
    · exact PosRatPair.toVertex_ne_infty w hi
  · exact PosRatPair.toVertex_ne_infty w' hweq2.symm

private lemma edgeUpDir_dichotomy (c : IdealSet) (hc : c.carrier.Nonempty) {k : ℕ} (hk : k < c.m) :
    edgeUpDir c k = false ↔
      (c.vertex ⟨k + 1, by omega⟩).TreeLT (c.vertex ⟨k, by omega⟩) := by
  have hm : 2 ≤ c.m := nonempty_iff_two_le_m.mp hc
  let i₀ : Fin c.m := ⟨k, hk⟩
  have he : IsFareyEdge (c.vertex i₀.castSucc) (c.vertex i₀.succ) := c.isFareyEdge_vertex i₀
  have hne : ¬ (c.vertex i₀.castSucc = FareyVertex.zero ∧
      c.vertex i₀.succ = FareyVertex.infty) := by
    rintro ⟨hz, hi⟩
    have h0 : i₀.castSucc = 0 := c.vertex_injective (hz.trans c.vertex_zero.symm)
    have hlast : i₀.succ = Fin.last c.m := c.vertex_injective (hi.trans c.vertex_last.symm)
    have : k = 0 := congrArg Fin.val h0
    have : k + 1 = c.m := congrArg Fin.val hlast
    omega
  obtain ⟨hdich, hnot⟩ := he.treeLT_dichotomy hne
  have hcast : c.vertex i₀.castSucc = c.vertex ⟨k, by omega⟩ := rfl
  have hsucc : c.vertex i₀.succ = c.vertex ⟨k + 1, by omega⟩ := rfl
  rw [edgeUpDir_eq_decide c hk, decide_eq_false_iff_not, ← hcast, ← hsucc]
  constructor
  · intro hnotL
    rcases hdich with ⟨hL, _⟩ | ⟨hR, _⟩
    · exact absurd hL hnotL
    · exact hR
  · intro hR hL
    exact hnot ⟨hL, hR⟩

private lemma interior_index_of_mem {c : IdealSet} {v : PosRatPair} (hv : v ∈ c) :
    ∃ k : Fin (c.m + 1), 0 < k.1 ∧ k.1 < c.m ∧ c.vertex k = (v : FareyVertex) := by
  obtain ⟨k, hk⟩ := c.exists_index_eq_toVertex hv
  obtain ⟨hk0, hkm⟩ := interior_bounds_of_vertex_eq hk
  exact ⟨k, hk0, hkm, hk⟩

private lemma mem_switchMaxIdxs_edgeUpDir_iff (c : IdealSet) (hc : c.carrier.Nonempty) (k : ℕ) :
    k ∈ switchMaxIdxs (edgeUpDir c) (c.m - 1) ↔
      ∃ hk : k < c.m + 1, ∃ v ∈ c.maxSet, c.vertex ⟨k, hk⟩ = (v : FareyVertex) := by
  have hm : 2 ≤ c.m := nonempty_iff_two_le_m.mp hc
  rw [mem_switchMaxIdxs_iff]
  constructor
  · rintro ⟨hk1, hkm, hprev, hcurr⟩
    have hk_lt : k < c.m := by omega
    obtain ⟨v, hv, hveq⟩ := c.vertex_mem_of_interior (j := ⟨k, by omega⟩) hk1 hk_lt
    refine ⟨by omega, v, (c.mem_maxSet_iff_adjacent_treeLT hv hveq.symm).mpr ⟨?_, ?_⟩, hveq.symm⟩
    · refine ⟨hk_lt, ?_⟩
      exact (edgeUpDir_dichotomy c hc hk_lt).mp hcurr
    · refine ⟨hk1, ?_⟩
      have hL : (c.vertex ⟨k - 1, by omega⟩).TreeLT (c.vertex ⟨k, by omega⟩) := by
        rw [edgeUpDir_eq_decide c (by omega), decide_eq_true_eq] at hprev
        have hidx : (⟨k - 1 + 1, by omega⟩ : Fin (c.m + 1)) = ⟨k, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rwa [hidx] at hprev
      exact hL
  · rintro ⟨hk, v, hvmax, hveq⟩
    have hv : v ∈ c := maxSet_subset c hvmax
    obtain ⟨hk1, hk_lt⟩ := interior_bounds_of_vertex_eq hveq
    dsimp only at hk1 hk_lt
    refine ⟨hk1, by omega, ?_, ?_⟩
    · rw [edgeUpDir_eq_decide c (by omega), decide_eq_true_eq]
      have hpred := ((c.mem_maxSet_iff_adjacent_treeLT hv hveq).mp hvmax).2.2
      have hidx : (⟨k - 1 + 1, by omega⟩ : Fin (c.m + 1)) = ⟨k, hk⟩ :=
        Fin.ext (by dsimp; omega)
      rwa [hidx]
    · rw [edgeUpDir_dichotomy c hc hk_lt]
      exact ((c.mem_maxSet_iff_adjacent_treeLT hv hveq).mp hvmax).1.2

private lemma mem_switchMinIdxs_edgeUpDir_iff (c : IdealSet) (hc : c.carrier.Nonempty) (k : ℕ) :
    k ∈ switchMinIdxs (edgeUpDir c) (c.m - 1) ↔
      ∃ hk : k < c.m + 1, ∃ v ∈ c.Phi, c.vertex ⟨k, hk⟩ = (v : FareyVertex) := by
  have hm : 2 ≤ c.m := nonempty_iff_two_le_m.mp hc
  rw [mem_switchMinIdxs_iff]
  constructor
  · rintro ⟨hk1, hkm, hprev, hcurr⟩
    have hk_lt : k < c.m := by omega
    obtain ⟨v, hv, hveq⟩ := c.vertex_mem_of_interior (j := ⟨k, by omega⟩) hk1 hk_lt
    refine ⟨by omega, v, (c.mem_Phi_iff_adjacent_treeLT hv hveq.symm).mpr ⟨?_, ?_⟩, hveq.symm⟩
    · refine ⟨hk_lt, ?_⟩
      rw [edgeUpDir_eq_decide c hk_lt, decide_eq_true_eq] at hcurr
      exact hcurr
    · refine ⟨hk1, ?_⟩
      have hR := (edgeUpDir_dichotomy c hc (k := k - 1) (by omega)).mp hprev
      have hidx : (⟨k - 1 + 1, by omega⟩ : Fin (c.m + 1)) = ⟨k, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rwa [hidx] at hR
  · rintro ⟨hk, v, hvphi, hveq⟩
    have hv : v ∈ c := Phi_subset c hvphi
    obtain ⟨hk1, hk_lt⟩ := interior_bounds_of_vertex_eq hveq
    dsimp only at hk1 hk_lt
    refine ⟨hk1, by omega, ?_, ?_⟩
    · rw [edgeUpDir_dichotomy c hc (k := k - 1) (by omega)]
      have hpred := ((c.mem_Phi_iff_adjacent_treeLT hv hveq).mp hvphi).2.2
      have hidx : (⟨k - 1 + 1, by omega⟩ : Fin (c.m + 1)) = ⟨k, hk⟩ :=
        Fin.ext (by dsimp; omega)
      rwa [hidx]
    · rw [edgeUpDir_eq_decide c hk_lt, decide_eq_true_eq]
      exact ((c.mem_Phi_iff_adjacent_treeLT hv hveq).mp hvphi).1.2

private lemma length_switchMaxIdxs_eq_card_maxSet (c : IdealSet) (hc : c.carrier.Nonempty) :
    (switchMaxIdxs (edgeUpDir c) (c.m - 1)).length = c.maxSet.card := by
  have hnodup := (switchMaxIdxs_sortedLT (edgeUpDir c) (c.m - 1)).nodup
  rw [← List.toFinset_card_of_nodup hnodup,
    ← Finset.card_image_of_injective c.maxSet PosRatPair.toVertex_injective]
  refine Finset.card_bij (t := c.maxSet.image PosRatPair.toVertex)
    (fun k hk ↦ c.vertex ⟨k, ((mem_switchMaxIdxs_edgeUpDir_iff c hc k).mp
      (List.mem_toFinset.mp hk)).choose⟩)
    ?_ ?_ ?_
  · intro k hk
    obtain ⟨hlt, v, hv, hveq⟩ := (mem_switchMaxIdxs_edgeUpDir_iff c hc k).mp
      (List.mem_toFinset.mp hk)
    exact Finset.mem_image.mpr ⟨v, hv, hveq.symm⟩
  · intro k₁ hk₁ k₂ hk₂ heq
    exact congrArg Fin.val (c.vertex_injective heq)
  · intro u hu
    rcases Finset.mem_image.mp hu with ⟨v, hv, rfl⟩
    obtain ⟨i, _, _, hi⟩ := interior_index_of_mem (maxSet_subset c hv)
    refine ⟨i.1, List.mem_toFinset.mpr ((mem_switchMaxIdxs_edgeUpDir_iff c hc i.1).mpr
      ⟨i.2, v, hv, hi⟩), ?_⟩
    exact hi

private lemma length_switchMinIdxs_eq_card_Phi (c : IdealSet) (hc : c.carrier.Nonempty) :
    (switchMinIdxs (edgeUpDir c) (c.m - 1)).length = c.Phi.card := by
  have hnodup := (switchMinIdxs_sortedLT (edgeUpDir c) (c.m - 1)).nodup
  rw [← List.toFinset_card_of_nodup hnodup,
    ← Finset.card_image_of_injective c.Phi PosRatPair.toVertex_injective]
  refine Finset.card_bij (t := c.Phi.image PosRatPair.toVertex)
    (fun k hk ↦ c.vertex ⟨k, ((mem_switchMinIdxs_edgeUpDir_iff c hc k).mp
      (List.mem_toFinset.mp hk)).choose⟩)
    ?_ ?_ ?_
  · intro k hk
    obtain ⟨hlt, v, hv, hveq⟩ := (mem_switchMinIdxs_edgeUpDir_iff c hc k).mp
      (List.mem_toFinset.mp hk)
    exact Finset.mem_image.mpr ⟨v, hv, hveq.symm⟩
  · intro k₁ hk₁ k₂ hk₂ heq
    exact congrArg Fin.val (c.vertex_injective heq)
  · intro u hu
    rcases Finset.mem_image.mp hu with ⟨v, hv, rfl⟩
    obtain ⟨i, _, _, hi⟩ := interior_index_of_mem (Phi_subset c hv)
    refine ⟨i.1, List.mem_toFinset.mpr ((mem_switchMinIdxs_edgeUpDir_iff c hc i.1).mpr
      ⟨i.2, v, hv, hi⟩), ?_⟩
    exact hi

/-- For every nonempty $\lideal$-set $c \ne \emptyset$, $\#c^{\max} = \#\Phi c + 1$
((5.4)). -/
theorem card_maxSet_eq_card_Phi_add_one {c : IdealSet} (hc : c.carrier.Nonempty) :
    c.maxSet.card = c.Phi.card + 1 := by
  have h := (bool_switches_aux (edgeUpDir c) (edgeUpDir_zero c hc) (c.m - 1)).2
    (edgeUpDir_last c hc)
  rw [← length_switchMaxIdxs_eq_card_maxSet c hc,
    ← length_switchMinIdxs_eq_card_Phi c hc]
  exact h.1

/-- Intertwining of $c^{\max}$ and $c^{\min}$ ((5.4)): for every nonempty $\lideal$-set
$c \in \mathcal{C}_m$ ($m \ge 2$) with $\ell = \#\Phi c$, there exist strictly increasing boundary
indices $0 < i_0 < j_1 < i_1 < \dots < j_\ell < i_\ell < m$ enumerating $c^{\max}$ (via $i_r$)
and the interior points of $c^{\min}$ (via $j_r$, completed by $j_0 = 0 \mapsto \underline{0}$ and
$j_{\ell+1} = m \mapsto \underline{\infty}$). -/
theorem intertwining_maxSet_minSet {c : IdealSet} (hc : c.carrier.Nonempty) :
    ∃ (iIdx : Fin (c.Phi.card + 1) → Fin (c.m + 1))
      (jIdx : Fin (c.Phi.card + 2) → Fin (c.m + 1)),
      StrictMono iIdx ∧
      StrictMono jIdx ∧
      jIdx 0 = 0 ∧
      jIdx (Fin.last (c.Phi.card + 1)) = Fin.last c.m ∧
      (∀ r : Fin (c.Phi.card + 1), jIdx r.castSucc < iIdx r ∧ iIdx r < jIdx r.succ) ∧
      ((c.maxSet.image PosRatPair.toVertex : Finset FareyVertex) =
        Finset.univ.image (fun r ↦ c.vertex (iIdx r))) ∧
      (c.minSet = Finset.univ.image (fun r ↦ c.vertex (jIdx r))) := by
  have hm : 2 ≤ c.m := nonempty_iff_two_le_m.mp hc
  let A := switchMaxIdxs (edgeUpDir c) (c.m - 1)
  let B := switchMinIdxs (edgeUpDir c) (c.m - 1)
  have hsw := (bool_switches_aux (edgeUpDir c) (edgeUpDir_zero c hc) (c.m - 1)).2
    (edgeUpDir_last c hc)
  have hAlen : A.length = c.Phi.card + 1 := by
    rw [length_switchMaxIdxs_eq_card_maxSet c hc, card_maxSet_eq_card_Phi_add_one hc]
  have hBlen : B.length = c.Phi.card := length_switchMinIdxs_eq_card_Phi c hc
  have hA_mem : ∀ (r : Fin (c.Phi.card + 1)),
      A[r.1]'(by rw [hAlen]; exact r.2) ∈ A := fun r ↦ List.getElem_mem _
  have hB_mem : ∀ (r : Fin c.Phi.card),
      B[r.1]'(by rw [hBlen]; exact r.2) ∈ B := fun r ↦ List.getElem_mem _
  let iIdx : Fin (c.Phi.card + 1) → Fin (c.m + 1) := fun r ↦
    ⟨A[r.1]'(by rw [hAlen]; exact r.2), by
      have h := (mem_switchMaxIdxs_iff (edgeUpDir c) (c.m - 1) _).mp (hA_mem r)
      omega⟩
  let jList : List ℕ := 0 :: (B ++ [c.m])
  have hjList_len : jList.length = c.Phi.card + 2 := by
    simp [jList, hBlen]
  have hj_lt : ∀ x ∈ jList, x < c.m + 1 := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hxt
    · omega
    · rcases List.mem_append.mp hxt with hxb | hxm
      · have h := (mem_switchMinIdxs_iff (edgeUpDir c) (c.m - 1) x).mp hxb
        omega
      · rw [List.mem_singleton.mp hxm]
        omega
  let jIdx : Fin (c.Phi.card + 2) → Fin (c.m + 1) := fun r ↦
    ⟨jList[r.1]'(by rw [hjList_len]; exact r.2), hj_lt _ (List.getElem_mem _)⟩
  refine ⟨iIdx, jIdx, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r₁ r₂ hr
    exact (switchMaxIdxs_sortedLT (edgeUpDir c) (c.m - 1)).pairwise.rel_get_of_lt hr
  · have hjSorted : jList.SortedLT := by
      rw [List.sortedLT_iff_pairwise]
      refine List.pairwise_cons.mpr ⟨fun x hx ↦ ?_, ?_⟩
      · rcases List.mem_append.mp hx with hxb | hxm
        · exact (mem_switchMinIdxs_iff (edgeUpDir c) (c.m - 1) x).mp hxb |>.1
        · rw [List.mem_singleton.mp hxm]; omega
      · refine List.pairwise_append.mpr ⟨(switchMinIdxs_sortedLT _ _).pairwise,
          List.pairwise_singleton _ _, fun x hx y hy ↦ ?_⟩
        rw [List.mem_singleton.mp hy]
        have := (mem_switchMinIdxs_iff (edgeUpDir c) (c.m - 1) x).mp hx
        omega
    intro r₁ r₂ hr
    exact hjSorted.pairwise.rel_get_of_lt hr
  · exact Fin.ext rfl
  · exact Fin.ext (by simp [jIdx, jList, hBlen])
  · intro r
    constructor
    · cases hr0 : r.1 with
      | zero =>
        change (jIdx r.castSucc).1 < (iIdx r).1
        simp only [jIdx, iIdx, Fin.val_castSucc, hr0, jList, List.getElem_cons_zero]
        exact ((mem_switchMaxIdxs_iff (edgeUpDir c) (c.m - 1) _).mp
          (hA_mem ⟨0, Nat.succ_pos _⟩)).1
      | succ s =>
        have hs : s < c.Phi.card := by omega
        have hlt := hsw.2.2.2 s (by rw [hBlen]; exact hs) (by rw [hAlen]; omega)
        have hj_eq : (jIdx r.castSucc).1 = B[s]'(by rw [hBlen]; exact hs) := by
          simp [jIdx, jList, hr0, List.getElem_append_left (by rw [hBlen]; exact hs)]
        change (jIdx r.castSucc).1 < (iIdx r).1
        rw [hj_eq]
        simpa [iIdx, hr0] using hlt
    · by_cases hrs : r.1 < c.Phi.card
      · have hlt := hsw.2.2.1 r.1 (by rw [hAlen]; exact r.2) (by rw [hBlen]; exact hrs)
        have hj_eq : (jIdx r.succ).1 = B[r.1]'(by rw [hBlen]; exact hrs) := by
          simp [jIdx, jList, List.getElem_append_left (by rw [hBlen]; exact hrs)]
        change (iIdx r).1 < (jIdx r.succ).1
        rw [hj_eq]
        exact hlt
      · have hre : r.1 = c.Phi.card := by omega
        have hj_eq : (jIdx r.succ).1 = c.m := by
          simp [jIdx, jList, hre, hBlen]
        have h := (mem_switchMaxIdxs_iff (edgeUpDir c) (c.m - 1) _).mp (hA_mem r)
        change (iIdx r).1 < (jIdx r.succ).1
        rw [hj_eq]
        change A[r.1]'(by rw [hAlen]; exact r.2) < c.m
        omega
  · ext u
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨v, hvmax, rfl⟩
      obtain ⟨k, _, _, hk⟩ := interior_index_of_mem (maxSet_subset c hvmax)
      have hmemA : k.1 ∈ A := (mem_switchMaxIdxs_edgeUpDir_iff c hc k.1).mpr
        ⟨k.2, v, hvmax, hk⟩
      obtain ⟨r, hr, hr_eq⟩ := List.mem_iff_getElem.mp hmemA
      refine ⟨⟨r, by rw [← hAlen]; exact hr⟩, ?_⟩
      have hi_eq : iIdx ⟨r, by rw [← hAlen]; exact hr⟩ = k := Fin.ext hr_eq
      rw [hi_eq, hk]
    · rintro ⟨r, rfl⟩
      obtain ⟨hlt, v, hvmax, hveq⟩ := (mem_switchMaxIdxs_edgeUpDir_iff c hc _).mp (hA_mem r)
      exact ⟨v, hvmax, hveq.symm⟩
  · ext u
    simp only [mem_minSet, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro (rfl | rfl | ⟨v, hvphi, rfl⟩)
      · exact ⟨0, by simp [jIdx, jList]⟩
      · exact ⟨Fin.last (c.Phi.card + 1), by
          have hl : jIdx (Fin.last (c.Phi.card + 1)) = Fin.last c.m :=
            Fin.ext (by simp [jIdx, jList, hBlen])
          rw [hl, c.vertex_last]⟩
      · obtain ⟨k, _, _, hk⟩ := interior_index_of_mem (Phi_subset c hvphi)
        have hmemB : k.1 ∈ B := (mem_switchMinIdxs_edgeUpDir_iff c hc k.1).mpr
          ⟨k.2, v, hvphi, hk⟩
        obtain ⟨r, hr, hr_eq⟩ := List.mem_iff_getElem.mp hmemB
        refine ⟨⟨r + 1, by rw [← hBlen]; omega⟩, ?_⟩
        have hj_eq : jIdx ⟨r + 1, by rw [← hBlen]; omega⟩ = k := by
          apply Fin.ext
          simp only [jIdx, jList, List.getElem_cons_succ, List.getElem_append_left hr]
          exact hr_eq
        rw [hj_eq, hk]
    · rintro ⟨r, rfl⟩
      cases hr0 : r.1 with
      | zero =>
        left
        have : r = 0 := Fin.ext hr0
        rw [this, show jIdx 0 = 0 from Fin.ext rfl, c.vertex_zero]
      | succ s =>
        by_cases hs : s < c.Phi.card
        · right; right
          have hmem : (jIdx r).1 = B[s]'(by rw [hBlen]; exact hs) := by
            simp [jIdx, jList, hr0, List.getElem_append_left (by rw [hBlen]; exact hs)]
          obtain ⟨hlt, v, hvphi, hveq⟩ := (mem_switchMinIdxs_edgeUpDir_iff c hc _).mp
            (hB_mem ⟨s, hs⟩)
          refine ⟨v, hvphi, ?_⟩
          have : c.vertex (jIdx r) = c.vertex ⟨B[s]'(by rw [hBlen]; exact hs), hlt⟩ := by
            congr 1; exact Fin.ext hmem
          rw [this, hveq]
        · right; left
          have hse : s = c.Phi.card := by omega
          have hl : r = Fin.last (c.Phi.card + 1) := Fin.ext (by simp [hr0, hse])
          rw [hl, show jIdx (Fin.last (c.Phi.card + 1)) = Fin.last c.m from
            Fin.ext (by simp [jIdx, jList, hBlen]), c.vertex_last]

end IdealSet

end Papers.arxiv_2105_14537
