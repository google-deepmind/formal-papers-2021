module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shai Haran,
"Meditations on the Farey Fractal", arXiv:2105.14537 (v2),
https://arxiv.org/abs/2105.14537. Original paper copyright (c) 2021 Shai Haran,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2105_14537.Coronas

import Mathlib.Tactic

/-!
# Corona Graph Structure and Closed Maximal Points

Formalization of the Inductive Principle, rooted corona graph `\mathcal{K}^1` ((7.1)),
and closed maximal points `\cl(c)` and deficiency `h^\circ(c)` ((7.2)--(7.3),
`fib.tex:1660–1687`, `2870–2891`) of Shai Haran, *Meditations on the Farey Fractal*
(`arXiv:2105.14537v2`), proved under standard Lean axioms.

## Main declarations

- `IdealSet.exists_eraseMax_isCorona`, `IdealSet.CoronaEdge`,
  `IdealSet.coronaEdge_iff_exists_eraseMax`, `IdealSet.coronaEdge_iff_exists_insertMediant`,
  `IdealSet.connected_coronaGraph`: inductive principle and connected rooted corona graph
  `\mathcal{K}^1` ((7.1)).
- `IdealSet.closedMax`, `IdealSet.mem_closedMax`, `IdealSet.mem_closedMax_iff`,
  `IdealSet.eq72_counterexample`, `IdealSet.hZero`, `IdealSet.card_closedMax_add_hZero`,
  `IdealSet.hZero_le_card_Phi`: closed points `\cl(c)`, repaired (7.2) characterization
  with counterexample at `m = 10`, and (7.3).

## Source correspondence

- `fib.tex:1662–1677` (Inductive Principle): `IdealSet.exists_eraseMax_isCorona`.
- `fib.tex:1682–1686` ((7.1)): `IdealSet.CoronaEdge`,
  `IdealSet.coronaEdge_iff_exists_eraseMax`, `IdealSet.coronaEdge_iff_exists_insertMediant`,
  `IdealSet.connected_coronaGraph`.
- `fib.tex:2871–2891` ((7.2)--(7.3)): `IdealSet.closedMax`,
  `IdealSet.mem_closedMax_iff`, `IdealSet.eq72_counterexample`, `IdealSet.hZero`,
  `IdealSet.card_closedMax_add_hZero`, `IdealSet.hZero_le_card_Phi`.

## Formalization Notes

- **Missing recursive closedness guard in Equation (7.2) (`arXiv:2105.14537v2`,
  `fib.tex:2872–2882`)**: For `c \in \mathcal{K}_m` and `c_j \in c^{\max}`, when
  `c_{j \mp 1}, c_{j \pm 1} \in c^{\min}` and `c_{j \mp 1} \lhd c_{j \pm 1} \lhd c_{j \pm 2}` with
  collinearity `c_{j \pm 1} = \frac{1}{2}(c_{j \pm 2} + c_{j \mp 1})`, removing `c_j` drops
  `c_{j \pm 1}` from `\Phi c`, so `c \setminus \{c_j\} \in \mathcal{K}_{m-1}` additionally
  requires `c_{j \pm 1} \in \cl(\Phi c)`. Witnessed at `m = 10` by `IdealSet.eq72_counterexample`.
-/

public section

namespace Papers.arxiv_2105_14537

namespace IdealSet

/-! ### Part 1: Boundary Helpers, Inductive Principle, and Connected Corona Graph -/

lemma interior_of_vertex_eq {c : IdealSet} {i : Fin (c.m + 1)} {v : PosRatPair}
    (hi : c.vertex i = (v : FareyVertex)) : 0 < i.1 ∧ i.1 < c.m := by
  have := i.2
  exact ⟨Nat.pos_of_ne_zero fun h0 ↦ PosRatPair.toVertex_ne_zero v
      (hi.symm.trans (by rw [show i = 0 from Fin.ext h0, c.vertex_zero])),
    Nat.lt_of_le_of_ne (by omega) fun hm ↦ PosRatPair.toVertex_ne_infty v
      (hi.symm.trans (by rw [show i = Fin.last c.m from Fin.ext hm, c.vertex_last]))⟩

private lemma mem_vertexList_iff (c : IdealSet) (x : FareyVertex) :
    x ∈ c.vertexList ↔
      x = FareyVertex.zero ∨ x = FareyVertex.infty ∨ ∃ v ∈ c, (v : FareyVertex) = x := by
  simp only [vertexList_def, List.mem_cons, List.mem_append, List.mem_map,
    List.mem_nil_iff, or_false, mem_sortedList]
  exact or_congr_right or_comm

lemma vertex_eraseMax {c : IdealSet} {v : PosRatPair} (hv : v ∈ c.maxSet)
    {k : Fin (c.m + 1)} (hk : c.vertex k = (v : FareyVertex))
    (j : Fin ((c.eraseMax hv).m + 1)) :
    (c.eraseMax hv).vertex j =
      c.vertex ⟨if j.1 < k.1 then j.1 else j.1 + 1, by
        have := j.2; have := m_eraseMax hv; have := c.one_le_m; split_ifs <;> omega⟩ := by
  have hlen : c.vertexList.length = c.m + 1 := c.length_vertexList
  have hk_len : k.1 < c.vertexList.length := by rw [hlen]; exact k.2
  have hv_list : (c.eraseMax hv).vertexList = c.vertexList.eraseIdx k.1 := by
    refine List.SortedLT.eq_of_mem_iff (c.eraseMax hv).sortedLT_vertexList
      (List.sortedLT_iff_pairwise.mpr
        (c.sortedLT_vertexList.pairwise.sublist (List.eraseIdx_sublist _ _))) fun x ↦ ?_
    have h1 : x ∈ (c.eraseMax hv).vertexList ↔ x ∈ c.vertexList ∧ x ≠ (v : FareyVertex) := by
      simp only [mem_vertexList_iff, mem_eraseMax (c := c)]
      exact ⟨fun h ↦ h.elim (fun h0 ↦ ⟨.inl h0, h0 ▸ (PosRatPair.toVertex_ne_zero v).symm⟩)
        (·.elim (fun hi ↦ ⟨.inr (.inl hi), hi ▸ (PosRatPair.toVertex_ne_infty v).symm⟩)
          fun ⟨u, ⟨hne, hu⟩, hux⟩ ↦ ⟨.inr (.inr ⟨u, hu, hux⟩),
            fun hxv ↦ hne (PosRatPair.toVertex_inj.mp (hux.trans hxv))⟩),
        fun ⟨hx, hne⟩ ↦ hx.elim .inl (·.elim (.inr ∘ .inl) fun ⟨u, hu, hux⟩ ↦
          .inr (.inr ⟨u, ⟨fun huv ↦ hne (hux.symm.trans (congrArg _ huv)), hu⟩, hux⟩))⟩
    have h2 : x ∈ c.vertexList.eraseIdx k.1 ↔ x ∈ c.vertexList ∧ x ≠ (v : FareyVertex) := by
      rw [List.mem_eraseIdx_iff_getElem, List.mem_iff_getElem]
      exact ⟨fun ⟨t, ht, hne, htx⟩ ↦ ⟨⟨t, ht, htx⟩, fun hxv ↦ hne (Fin.mk.inj
          (c.vertex_injective
            ((vertex_def c ⟨t, hlen ▸ ht⟩).trans (htx.trans (hxv.trans hk.symm)))))⟩,
        fun ⟨⟨t, ht, htx⟩, hne⟩ ↦ ⟨t, ht, fun htk ↦ hne (htx ▸ by subst htk; exact hk), htx⟩⟩
    exact h1.trans h2.symm
  have hj_len : j.1 < (c.vertexList.eraseIdx k.1).length := by
    have := c.one_le_m; have := m_eraseMax hv; have := j.2
    rw [List.length_eraseIdx_of_lt hk_len, hlen]; omega
  have hget : (c.eraseMax hv).vertex j = (c.vertexList.eraseIdx k.1)[j.1]'hj_len := Option.some.inj
    (by rw [vertex_def, ← List.getElem?_eq_getElem, hv_list, List.getElem?_eq_getElem hj_len])
  rw [hget, List.getElem_eraseIdx]; split_ifs <;> rfl

lemma eraseMax_adjacent_eq_lower_upper {c : IdealSet} {v : PosRatPair}
    (hv : v ∈ c.maxSet) {j : Fin (c.m + 1)} (hj : c.vertex j = (v : FareyVertex)) :
    c.vertex ⟨j.1 - 1, by have := (interior_of_vertex_eq hj).1; omega⟩ = v.lowerVertex ∧
      c.vertex ⟨j.1 + 1, by have := (interior_of_vertex_eq hj).2; omega⟩ = v.upperVertex := by
  obtain ⟨hj0, hjm⟩ := interior_of_vertex_eq hj
  have hadj := (c.mem_maxSet_iff_adjacent_treeLT (maxSet_subset c hv) hj).mp hv
  constructor
  · let iL : Fin c.m := ⟨j.1 - 1, by omega⟩
    have hsuccL : c.vertex iL.succ = c.vertex j := congrArg c.vertex (Fin.ext (by simp [iL]; omega))
    rcases ((c.isFareyEdge_vertex iL).treeLT_dichotomy fun ⟨_, hi⟩ ↦
        PosRatPair.toVertex_ne_infty v (hj ▸ hsuccL ▸ hi)).1 with ⟨_, w', hw', hlo⟩ | ⟨hR, _⟩
    · exact (PosRatPair.toVertex_injective (hw'.symm.trans (hsuccL ▸ hj))) ▸ hlo
    · exact absurd (hsuccL ▸ hadj.2.2) (FareyVertex.treeLT_asymm hR)
  · rcases ((c.isFareyEdge_vertex ⟨j.1, hjm⟩).treeLT_dichotomy fun ⟨hz, _⟩ ↦
        PosRatPair.toVertex_ne_zero v (hj ▸ hz)).1 with ⟨hL, _⟩ | ⟨_, u', hu', hup⟩
    · exact absurd hadj.1.2 (FareyVertex.treeLT_asymm hL)
    · exact (PosRatPair.toVertex_injective (hu'.symm.trans hj)) ▸ hup

private lemma edgeMat_eraseMax {b : IdealSet} {u : PosRatPair} (hu : u ∈ b.maxSet)
    {k : Fin (b.m + 1)} (hk : b.vertex k = (u : FareyVertex)) (j : Fin (b.eraseMax hu).m) :
    (b.eraseMax hu).edgeMat j =
      if _hj : j.1 < k.1 - 1 then
        b.edgeMat ⟨j.1, by have hm := m_eraseMax hu; have _ := j.2; omega⟩
      else if _hj0 : j.1 = k.1 - 1 then u.toSL2Nat
      else b.edgeMat ⟨j.1 + 1, by have hm := m_eraseMax hu; have _ := j.2; omega⟩ := by
  have hk_bd := interior_of_vertex_eq hk; have hadj := eraseMax_adjacent_eq_lower_upper hu hk
  split_ifs with h1 h2
  · apply sl2NatEquivFareyEdge.injective; apply Subtype.ext; apply Prod.ext <;>
      [simp only [sl2NatEquivFareyEdge_edgeMat, boundaryEdge_fst, vertex_eraseMax hu hk,
        Fin.val_castSucc];
       simp only [sl2NatEquivFareyEdge_edgeMat, boundaryEdge_snd, vertex_eraseMax hu hk,
        Fin.val_succ]] <;>
      exact congrArg b.vertex (Fin.ext (by dsimp; split_ifs <;> omega))
  · rw [← PosRatPair.toSL2Nat_one_act ((b.eraseMax hu).edgeMat j), one_act_edgeMat]; congr 1
    have hv1 : (b.eraseMax hu).vertex j.castSucc = u.lowerVertex := by
      simp only [vertex_eraseMax hu hk, Fin.val_castSucc, show j.1 < k.1 by omega, ↓reduceIte]
      rw [← hadj.1]; exact congrArg b.vertex (Fin.ext (by dsimp; omega))
    have hv2 : (b.eraseMax hu).vertex j.succ = u.upperVertex := by
      simp only [vertex_eraseMax hu hk, Fin.val_succ, show ¬ j.1 + 1 < k.1 by omega, ↓reduceIte]
      rw [← hadj.2]; exact congrArg b.vertex (Fin.ext (by dsimp; omega))
    conv_rhs => rw [← u.mediant_isFareyEdge_lower_upper]
    ext <;> simp [hv1, hv2]
  · apply sl2NatEquivFareyEdge.injective; apply Subtype.ext; apply Prod.ext <;>
      [simp only [sl2NatEquivFareyEdge_edgeMat, boundaryEdge_fst, vertex_eraseMax hu hk,
        Fin.val_castSucc];
       simp only [sl2NatEquivFareyEdge_edgeMat, boundaryEdge_snd, vertex_eraseMax hu hk,
        Fin.val_succ]] <;>
      exact congrArg b.vertex (Fin.ext (by dsimp; split_ifs <;> omega))

lemma vertex_insertMediant (c : IdealSet) (r : Fin c.m)
    (j : Fin ((c.insertMediant r).m + 1)) :
    (c.insertMediant r).vertex j =
      if h1 : j.1 ≤ r.1 then c.vertex ⟨j.1, by omega⟩
      else if _h2 : j.1 = r.1 + 1 then ((c.isFareyEdge_vertex r).mediant : FareyVertex)
      else c.vertex ⟨j.1 - 1, by have hm := m_insertMediant c r; have _ := j.2; omega⟩ := by
  have hlen : c.vertexList.length = c.m + 1 := c.length_vertexList
  have htake : (c.vertexList.take (r.1 + 1)).length = r.1 + 1 := by
    rw [List.length_take, hlen]; omega
  split_ifs with h1 _h2 <;> simp only [vertex_def, vertexList_insertMediant]
  · rw [List.getElem_append_left (by simp [htake]; omega), List.getElem_append_left (by omega),
      List.getElem_take]
  · rw [List.getElem_append_left (by simp [htake]; omega), List.getElem_append_right (by omega)]
    simp [htake]
  · rw [List.getElem_append_right (by simp [htake]; omega), List.getElem_drop]
    simp [htake]; congr 1; omega

lemma edgeMat_insertMediant (c : IdealSet) (r : Fin c.m) (s : Fin (c.insertMediant r).m) :
    (c.insertMediant r).edgeMat s =
      if hs1 : s.1 < r.1 then c.edgeMat ⟨s.1, by omega⟩
      else if hs2 : s.1 = r.1 then gMinus * c.edgeMat r
      else if _hs3 : s.1 = r.1 + 1 then gPlus * c.edgeMat r
      else c.edgeMat ⟨s.1 - 1, by have hm := m_insertMediant c r; have _ := s.2; omega⟩ := by
  have hzM : FareyVertex.zero.act gMinus = FareyVertex.zero := by
    ext <;> apply Int.ofNat_inj.mp <;> simp
  have hiM : FareyVertex.infty.act gMinus = (PosRatPair.one : FareyVertex) := by
    ext <;> apply Int.ofNat_inj.mp <;> simp
  have hzP : FareyVertex.zero.act gPlus = (PosRatPair.one : FareyVertex) := by
    ext <;> apply Int.ofNat_inj.mp <;> simp
  have hiP : FareyVertex.infty.act gPlus = FareyVertex.infty := by
    ext <;> apply Int.ofNat_inj.mp <;> simp
  apply sl2NatEquivFareyEdge.injective; apply Subtype.ext; apply Prod.ext
  · split_ifs with h1 h2 h3 <;>
      simp only [sl2NatEquivFareyEdge_edgeMat, boundaryEdge_fst, vertex_insertMediant,
        Fin.val_castSucc]
    · split_ifs <;> first | rfl | omega
    · split_ifs <;> try omega
      rw [← FareyVertex.zero_act, FareyVertex.act_mul, hzM, zero_act_edgeMat]
      exact congrArg c.vertex (Fin.ext (by simp [h2]))
    · split_ifs <;> try omega
      rw [← FareyVertex.zero_act, FareyVertex.act_mul, hzP, ← PosRatPair.toVertex_act,
        one_act_edgeMat]
    · split_ifs <;> first | rfl | omega
  · split_ifs with h1 h2 h3 <;>
      simp only [sl2NatEquivFareyEdge_edgeMat, boundaryEdge_snd, vertex_insertMediant, Fin.val_succ]
    · split_ifs <;> [rfl; omega; omega]
    · split_ifs <;> try omega
      rw [← FareyVertex.infty_act, FareyVertex.act_mul, hiM, ← PosRatPair.toVertex_act,
        one_act_edgeMat]
    · split_ifs <;> try omega
      rw [← FareyVertex.infty_act, FareyVertex.act_mul, hiP, infty_act_edgeMat]
      exact congrArg c.vertex (Fin.ext (by simp [h3]))
    · split_ifs <;> [omega; omega; exact congrArg c.vertex (Fin.ext (by dsimp; omega))]

lemma exists_insertMediant_eq_of_eraseMax {d : IdealSet} {v : PosRatPair}
    (hv : v ∈ d.maxSet) :
    ∃ j₀ : Fin (d.eraseMax hv).m,
      (d.eraseMax hv).insertMediant j₀ = d ∧
      ((d.eraseMax hv).isFareyEdge_vertex j₀).mediant = v := by
  have hvc : v ∈ d := maxSet_subset d hv
  obtain ⟨k, hk⟩ := d.mem_range_vertex_iff.mpr (.inr (.inr ⟨v, hvc, rfl⟩))
  obtain ⟨hk0, hkm, hvx, hvy⟩ := (d.mem_maxSet_iff_eq_add_adjacent hvc hk).mp hv
  let d' := d.eraseMax hv
  have hm' : d'.m = d.m - 1 := m_eraseMax hv
  let j₀ : Fin d'.m := ⟨k.1 - 1, by omega⟩
  have hbl : d'.vertex j₀.castSucc = d.vertex ⟨k.1 - 1, by omega⟩ :=
    (vertex_eraseMax hv hk j₀.castSucc).trans (congrArg d.vertex
      (Fin.ext (by dsimp [j₀]; split_ifs <;> omega)))
  have hbr : d'.vertex j₀.succ = d.vertex ⟨k.1 + 1, by omega⟩ :=
    (vertex_eraseMax hv hk j₀.succ).trans (congrArg d.vertex
      (Fin.ext (by dsimp [j₀]; split_ifs <;> omega)))
  have hmed : (d'.isFareyEdge_vertex j₀).mediant = v := by
    ext <;> simp [IsFareyEdge.mediant_x, IsFareyEdge.mediant_y, hbl, hbr, hvx, hvy]
  refine ⟨j₀, ?_, hmed⟩
  ext u; simp only [mem_carrier, mem_insertMediant, hmed, d', mem_eraseMax]
  exact ⟨fun h ↦ h.elim (· ▸ hvc) (·.2),
    fun hu ↦ by by_cases huv : u = v <;> [exact .inl huv; exact .inr ⟨huv, hu⟩]⟩

lemma eraseMax_intIdeal_eq {n : ℤ} (hn : n ≠ 0) {q : PosRatPair}
    (hq : q ∈ (intIdeal n).maxSet) :
    (intIdeal n).eraseMax hq = intIdeal (if 0 < n then n - 1 else n + 1) := by
  ext v; simp only [mem_carrier, mem_eraseMax]; split_ifs with hpos
  · have hq_eq : q = ⟨1, n.natAbs + 1, Nat.one_pos, Nat.succ_pos _, Nat.coprime_one_left _⟩ := by
      have h := maxSet_intIdeal_nonneg (m := n) (by omega)
      rw [h, Finset.mem_singleton] at hq; exact hq
    have hna : (n - 1).natAbs + 1 = n.natAbs := by omega
    rw [mem_intIdeal_nonneg (by omega), mem_intIdeal_nonneg (by omega), hq_eq]
    refine ⟨fun ⟨hne, hx, hy⟩ ↦ ⟨hx, ?_⟩, fun ⟨hx, hy⟩ ↦ ⟨?_, hx, by omega⟩⟩
    · by_contra hgt
      have hvy : v.y = n.natAbs + 1 := by omega
      exact hne (PosRatPair.ext hx (by simpa using hvy))
    · intro heq; have := congrArg PosRatPair.y heq; dsimp at this; omega
  · have hq_eq : q = ⟨n.natAbs + 1, 1, Nat.succ_pos _, Nat.one_pos, Nat.coprime_one_right _⟩ := by
      have h := maxSet_intIdeal_nonpos (m := n) (by omega)
      rw [h, Finset.mem_singleton] at hq; exact hq
    have hna : (n + 1).natAbs + 1 = n.natAbs := by omega
    rw [mem_intIdeal_nonpos (by omega), mem_intIdeal_nonpos (by omega), hq_eq]
    refine ⟨fun ⟨hne, hy, hx⟩ ↦ ⟨hy, ?_⟩, fun ⟨hy, hx⟩ ↦ ⟨?_, hy, by omega⟩⟩
    · by_contra hgt
      have hvx : v.x = n.natAbs + 1 := by omega
      exact hne (PosRatPair.ext (by simpa using hvx) hy)
    · intro heq; have := congrArg PosRatPair.x heq; dsimp at this; omega

lemma compVec_eraseMax_slot {b : IdealSet} (ν : Fin b.m → ℤ) {r : Fin b.m} (hr : ν r ≠ 0) :
    ∃ (v : PosRatPair) (hv : v ∈ (b.compVec ν).maxSet),
      (b.compVec ν).eraseMax hv =
        b.compVec (Function.update ν r (if 0 < ν r then ν r - 1 else ν r + 1)) := by
  obtain ⟨q, hq⟩ := maxSet_nonempty (⟨PosRatPair.one, one_mem_intIdeal (ν r)⟩ :
    (intIdeal (ν r)).carrier.Nonempty)
  have hact : ∀ z : PosRatPair, z.act (b.edgeMat r) ∈ b.compVec ν ↔ z ∈ intIdeal (ν r) :=
    fun z ↦ by
      have hb := between_edge_of_mem_act b r z
      rw [compVec_def, mem_comp_between_edge_iff b (fun j ↦ intIdeal (ν j)) r hb.1 hb.2]
      exact ⟨fun ⟨z', hz', hz'eq⟩ ↦
        (PosRatPair.strictMono_act (b.edgeMat r)).injective hz'eq ▸ hz', fun hz ↦ ⟨z, hz, rfl⟩⟩
  have hv : q.act (b.edgeMat r) ∈ (b.compVec ν).maxSet := by
    rw [mem_maxSet] at hq ⊢; refine ⟨(hact q).mpr hq.1, ?_, ?_⟩
    · rw [← PosRatPair.upperChild_act, hact]; exact hq.2.1
    · rw [← PosRatPair.lowerChild_act, hact]; exact hq.2.2
  refine ⟨q.act (b.edgeMat r), hv, ?_⟩
  ext w; simp only [mem_carrier, mem_eraseMax, compVec_def]
  rw [mem_comp_iff, mem_comp_iff]
  have hdisj := disjoint_comp_pieces b fun j ↦ intIdeal (ν j)
  constructor
  · rintro ⟨hne, hwb | ⟨j, z, hz, rfl⟩⟩
    · exact Or.inl hwb
    · by_cases hjr : j = r
      · subst hjr; refine Or.inr ⟨j, z, ?_, rfl⟩
        rw [Function.update_self, ← eraseMax_intIdeal_eq hr hq, mem_eraseMax]
        exact ⟨fun hzq ↦ hne (congrArg (·.act (b.edgeMat j)) hzq), hz⟩
      · exact Or.inr ⟨j, z, by simpa [Function.update_of_ne hjr] using hz, rfl⟩
  · rintro (hwb | ⟨j, z, hz, rfl⟩)
    · refine ⟨fun heq ↦ Finset.disjoint_left.mp hdisj.1 hwb ?_, Or.inl hwb⟩
      rw [heq]; exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, Finset.mem_image.mpr
        ⟨q, maxSet_subset _ hq, rfl⟩⟩
    · by_cases hjr : j = r
      · subst hjr; rw [Function.update_self, ← eraseMax_intIdeal_eq hr hq, mem_eraseMax] at hz
        exact ⟨fun heq ↦ hz.1 ((PosRatPair.strictMono_act (b.edgeMat j)).injective heq),
          Or.inr ⟨j, z, hz.2, rfl⟩⟩
      · rw [Function.update_of_ne hjr] at hz
        refine ⟨fun heq ↦ Finset.disjoint_left.mp (hdisj.2 hjr)
          (Finset.mem_image.mpr ⟨z, hz, rfl⟩)
          (Finset.mem_image.mpr ⟨q, maxSet_subset _ hq, heq.symm⟩),
          Or.inr ⟨j, z, hz, rfl⟩⟩

private lemma compVec_zero_eraseMax_phiMax {b : IdealSet} {u : PosRatPair} (hu : u ∈ b.maxSet) :
    ∃ (v : PosRatPair) (hv : v ∈ (b.compVec 0).maxSet),
      (b.compVec 0).eraseMax hv = (b.eraseMax hu).compVec (fun j ↦
        if ∃ (k : Fin (b.m + 1)), b.vertex k = (u : FareyVertex) ∧ j.1 = k.1 - 1
        then -1 else 0) := by
  obtain ⟨k, hk⟩ := b.mem_range_vertex_iff.mpr (.inr (.inr ⟨u, maxSet_subset b hu, rfl⟩))
  obtain ⟨hk0, hkm⟩ := interior_of_vertex_eq hk
  have hadj := eraseMax_adjacent_eq_lower_upper hu hk
  let r : Fin b.m := ⟨k.1, hkm⟩
  let v := (b.isFareyEdge_vertex r).mediant
  have hv_eq : v = u.upperChild := PosRatPair.toVertex_injective <| by
    ext <;> simp [v, IsFareyEdge.mediant_x, IsFareyEdge.mediant_y, show r.castSucc = k from rfl, hk,
      show r.succ = ⟨k.1 + 1, by omega⟩ from rfl, hadj.2, PosRatPair.upperChild_x,
      PosRatPair.upperChild_y]
  have hv_mem : v = PosRatPair.one.act (b.edgeMat r) := (one_act_edgeMat b r).symm
  have hact : ∀ z : PosRatPair, z.act (b.edgeMat r) ∈ b.compVec 0 ↔ z ∈ intIdeal 0 := fun z ↦ by
    have hb := between_edge_of_mem_act b r z
    rw [compVec_def]; simp only [Pi.zero_apply]
    rw [mem_comp_between_edge_iff b (fun _ ↦ intIdeal 0) r hb.1 hb.2]
    exact ⟨fun ⟨z', hz', hz'eq⟩ ↦
      (PosRatPair.strictMono_act (b.edgeMat r)).injective hz'eq ▸ hz', fun hz ↦ ⟨z, hz, rfl⟩⟩
  have h1max : PosRatPair.one ∈ (intIdeal 0).maxSet := by
    rw [maxSet_intIdeal_nonneg le_rfl, Finset.mem_singleton]; ext <;> simp
  have hv_max : v ∈ (b.compVec 0).maxSet := by
    rw [hv_mem, mem_maxSet]; refine ⟨(hact .one).mpr (one_mem_intIdeal 0), ?_, ?_⟩
    · rw [← PosRatPair.upperChild_act, hact]; exact (mem_maxSet.mp h1max).2.1
    · rw [← PosRatPair.lowerChild_act, hact]; exact (mem_maxSet.mp h1max).2.2
  let b' := b.eraseMax hu
  let ν' : Fin b'.m → ℤ := fun j ↦
    if ∃ (k' : Fin (b.m + 1)), b.vertex k' = (u : FareyVertex) ∧ j.1 = k'.1 - 1 then -1 else 0
  have hν'_eq : ∀ j : Fin b'.m, ν' j = if j.1 = k.1 - 1 then -1 else 0 := fun j ↦ by
    dsimp only [ν']; split_ifs with h1 h2 h2
    · rfl
    · obtain ⟨k', hk', hj'⟩ := h1
      have := congrArg Fin.val (b.vertex_injective (hk'.trans hk.symm)); omega
    · exact absurd ⟨k, hk, h2⟩ h1
    · rfl
  have hm_b' : b'.m = b.m - 1 := m_eraseMax hu
  refine ⟨v, hv_max, ?_⟩
  ext w; simp only [mem_carrier, mem_eraseMax, compVec_def, mem_comp_iff, Pi.zero_apply]
  have h1_neg : ∀ z : PosRatPair,
      z ∈ intIdeal (-1) ↔ z = PosRatPair.one ∨ z = PosRatPair.one.lowerChild := fun z ↦ by
    rw [mem_intIdeal_nonpos (by omega)]; have := z.x_pos
    refine ⟨fun ⟨hy, hx⟩ ↦ ?_, fun h ↦ h.elim (· ▸ by simp) (· ▸ by simp)⟩
    rcases (by omega : z.x = 1 ∨ z.x = 2) with h1 | h2
    · exact .inl (PosRatPair.ext h1 hy)
    · exact .inr (PosRatPair.ext (by simpa using h2) (by simpa using hy))
  constructor
  · rintro ⟨hne, hwb | ⟨j, z, hz, rfl⟩⟩
    · by_cases hwu : w = u
      · subst hwu; refine .inr ⟨⟨k.1 - 1, by rw [hm_b']; omega⟩, .one, ?_, ?_⟩
        · change PosRatPair.one ∈ intIdeal (ν' _)
          rw [hν'_eq, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]; exact one_mem_intIdeal (-1)
        · rw [edgeMat_eraseMax hu hk]; split_ifs <;> try (dsimp at *; omega)
          rw [PosRatPair.one_act_toSL2Nat]
      · exact .inl ⟨hwu, hwb⟩
    · rw [intIdeal_zero, mem_root] at hz; subst hz; rw [one_act_edgeMat] at hne ⊢
      rcases lt_trichotomy j.1 r.1 with hlt | heq | hgt
      · by_cases hjL : j.1 = k.1 - 1
        · refine .inr ⟨⟨k.1 - 1, by rw [hm_b']; omega⟩, PosRatPair.one.lowerChild, ?_, ?_⟩
          · change PosRatPair.one.lowerChild ∈ intIdeal (ν' _)
            rw [hν'_eq, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, h1_neg]; exact .inr rfl
          · rw [edgeMat_eraseMax hu hk]; split_ifs <;> try (dsimp at *; omega)
            rw [PosRatPair.lowerChild_act, PosRatPair.one_act_toSL2Nat]
            ext <;> simp [IsFareyEdge.mediant_x, IsFareyEdge.mediant_y,
              show j.castSucc = ⟨k.1 - 1, by omega⟩ from Fin.ext hjL,
              show j.succ = k from Fin.ext (by dsimp; omega), hk, hadj.1, add_comm]
        · refine .inr ⟨⟨j.1, by rw [hm_b']; omega⟩, .one, ?_, ?_⟩
          · change PosRatPair.one ∈ intIdeal (ν' _)
            rw [hν'_eq, ite_eq_right_iff.mpr (by dsimp; omega)]; exact one_mem_intIdeal 0
          · have hr1 : r.1 = k.1 := rfl; rw [hr1] at hlt
            simp only [edgeMat_eraseMax hu hk, show j.1 < k.1 - 1 by omega, ↓reduceDIte,
              one_act_edgeMat]
      · exact absurd (Fin.ext heq : j = r) fun heqr ↦
          hne (congrArg (fun t ↦ (b.isFareyEdge_vertex t).mediant) heqr)
      · have hj2 := j.2; have hr1 : r.1 = k.1 := rfl; rw [hr1] at hgt
        refine .inr ⟨⟨j.1 - 1, by rw [hm_b']; omega⟩, .one, ?_, ?_⟩
        · change PosRatPair.one ∈ intIdeal (ν' _)
          rw [hν'_eq, ite_eq_right_iff.mpr (by dsimp; omega)]; exact one_mem_intIdeal 0
        · simp only [edgeMat_eraseMax hu hk, show ¬ j.1 - 1 < k.1 - 1 by omega,
            show ¬ j.1 - 1 = k.1 - 1 by omega, ↓reduceDIte, one_act_edgeMat]
          exact congrArg (fun t : Fin b.m ↦ (b.isFareyEdge_vertex t).mediant)
            (Fin.ext (show j.1 - 1 + 1 = j.1 by omega))
  · rintro (hwb' | ⟨j, z, hz, rfl⟩)
    · exact ⟨fun heq ↦ mediant_notMem b r (by dsimp only [v] at heq; rw [← heq]; exact hwb'.2),
        .inl hwb'.2⟩
    · change z ∈ intIdeal (ν' j) at hz; rw [hν'_eq] at hz; split_ifs at hz with hj0
      · rw [h1_neg] at hz; rw [edgeMat_eraseMax hu hk]; split_ifs <;> try (dsimp at *; omega)
        rcases hz with rfl | rfl
        · rw [PosRatPair.one_act_toSL2Nat]
          exact ⟨fun heq ↦ mediant_notMem b r
            (by dsimp only [v] at heq; rw [← heq]; exact maxSet_subset b hu),
            .inl (maxSet_subset b hu)⟩
        · rw [PosRatPair.lowerChild_act, PosRatPair.one_act_toSL2Nat]
          refine ⟨fun heq ↦ ((PosRatPair.lowerChild_lt u).trans (PosRatPair.lt_upperChild u)).ne
            (heq.trans hv_eq), ?_⟩
          have heq_med : u.lowerChild = (b.isFareyEdge_vertex ⟨k.1 - 1, by omega⟩).mediant :=
            PosRatPair.toVertex_injective (by
              ext <;> simp [IsFareyEdge.mediant_x, IsFareyEdge.mediant_y,
                show (⟨k.1 - 1, by omega⟩ : Fin b.m).castSucc = ⟨k.1 - 1, by omega⟩ from rfl,
                show (⟨k.1 - 1, by omega⟩ : Fin b.m).succ = k from Fin.ext (by dsimp; omega),
                hk, hadj.1, add_comm])
          rw [heq_med, ← one_act_edgeMat]
          exact .inr ⟨⟨k.1 - 1, by omega⟩, .one, one_mem_intIdeal 0, rfl⟩
      · rw [intIdeal_zero, mem_root] at hz; subst hz
        have hm := m_eraseMax hu; have hj_lt := j.2; have hj2 : j.1 < b.m := by omega
        rw [edgeMat_eraseMax hu hk]; split_ifs with hlt <;> rw [one_act_edgeMat]
        · refine ⟨fun heq ↦ ?_, .inr ⟨⟨j.1, by omega⟩, .one, one_mem_intIdeal 0,
            one_act_edgeMat _ _⟩⟩
          have h1 := (between_edge_of_mem_act b r PosRatPair.one).1
          have h2 := (between_edge_of_mem_act b ⟨j.1, by omega⟩ PosRatPair.one).2
          dsimp only [v] at heq; rw [one_act_edgeMat, ← heq, ← one_act_edgeMat] at h1
          have : r.1 < j.1 + 1 := b.strictMono_vertex.lt_iff_lt.mp (h1.trans h2)
          dsimp [r] at this; omega
        · refine ⟨fun heq ↦ ?_, .inr ⟨⟨j.1 + 1, by omega⟩, .one, one_mem_intIdeal 0,
            one_act_edgeMat _ _⟩⟩
          have h1 := (between_edge_of_mem_act b ⟨j.1 + 1, by omega⟩ PosRatPair.one).1
          have h2 := (between_edge_of_mem_act b r PosRatPair.one).2
          dsimp only [v] at heq; rw [one_act_edgeMat, heq, ← one_act_edgeMat] at h1
          have : j.1 + 1 < r.1 + 1 := b.strictMono_vertex.lt_iff_lt.mp (h1.trans h2)
          dsimp [r] at this; omega

private lemma eraseMax_isCorona_of_eq {c d : IdealSet} (heq : c = d) {v : PosRatPair}
    (hv : v ∈ d.maxSet) (hd : (d.eraseMax hv).IsCorona) :
    ∃ (v' : PosRatPair) (hv' : v' ∈ c.maxSet), (c.eraseMax hv').IsCorona := by
  subst heq; exact ⟨v, hv, hd⟩

/-- Inductive reduction (`fib.tex:1662-1677`): every nonempty corona $c \in \mathcal{K}_m$
($m \ge 2$) admits a maximal point $v \in c^{\max}$ whose removal yields $c \setminus \{v\} \in
\mathcal{K}_{m-1}$. -/
theorem exists_eraseMax_isCorona {c : IdealSet} (hc : c.IsCorona) (hm : 1 < c.m) :
    ∃ (v : PosRatPair) (hv : v ∈ c.maxSet), (c.eraseMax hv).IsCorona := by
  suffices aux : ∀ n : ℕ, ∀ c : IdealSet, c.card ≤ n → c.IsCorona → 1 < c.m →
      ∃ (v : PosRatPair) (hv : v ∈ c.maxSet), (c.eraseMax hv).IsCorona from
    aux c.card c le_rfl hc hm
  intro n; induction n with
  | zero =>
    intro c hcn _ hm; have hc0 : c.card = 0 := by omega
    rw [m_def, ← card_def, hc0] at hm; omega
  | succ n ih =>
    intro c hcn hc hm
    have hc_ne : c.carrier.Nonempty := nonempty_iff_two_le_m.mpr hm
    let b := phiIdeal (isCorona_isStarSet hc); let ν := lambda (isCorona_isStarSet hc)
    have hb_cor : b.IsCorona := (isCorona_iff_phiIdeal c).mp hc |>.2
    have hceq : c = b.compVec ν := eq_compVec_lambda (isCorona_isStarSet hc) hc_ne
    by_cases hν0 : ∃ r : Fin b.m, ν r ≠ 0
    · obtain ⟨r, hr⟩ := hν0; obtain ⟨v, hv, her⟩ := compVec_eraseMax_slot ν hr
      exact eraseMax_isCorona_of_eq hceq hv (by rw [her, isCorona_compVec_iff]; exact hb_cor)
    · have hν : ν = 0 := funext fun r ↦ not_not.mp fun h ↦ hν0 ⟨r, h⟩
      rw [hν] at hceq
      rcases Finset.eq_empty_or_nonempty b.carrier with hb0 | hbne
      · have hbe : b = empty := IdealSet.ext hb0
        have hc_root : c = root := by
          have hc0 : c.carrier = (b.compVec 0).carrier := congrArg IdealSet.carrier hceq
          have h0 : (0 : Fin empty.m → ℤ) ⟨0, by rw [m_empty]; omega⟩ = 0 := rfl
          ext w; rw [hc0, hbe, compVec_def, empty_comp, h0, intIdeal_zero]
        have h1 : PosRatPair.one ∈ root.maxSet := by
          rw [← intIdeal_zero, maxSet_intIdeal_nonneg le_rfl, Finset.mem_singleton]; rfl
        have h1' : PosRatPair.one ∈ c.maxSet := hc_root ▸ h1
        exact ⟨.one, h1', (by
          rw [show c.eraseMax h1' = empty by ext w; simp [mem_eraseMax, hc_root]]
          exact isCorona_empty)⟩
      · have hm_b : 1 < b.m := by have := nonempty_iff_two_le_m.mp hbne; omega
        have hcard_b : b.card ≤ n := by
          have : c.m = 2 * b.m := by rw [hceq, m_compVec, vecL1Norm_def]; simp
          have := m_def c; have := m_def b; rw [← card_def] at *; omega
        obtain ⟨u, hu, hb'_cor⟩ := ih b hcard_b hb_cor hm_b
        obtain ⟨v, hv, her⟩ := compVec_zero_eraseMax_phiMax hu
        exact eraseMax_isCorona_of_eq hceq hv (by rw [her, isCorona_compVec_iff]; exact hb'_cor)

/-- Edge relation of the rooted corona graph $\mathcal{K}^1$ ((7.1)):
$c \subseteq c'$ and $\# c' = \# c + 1$. -/
@[expose] def CoronaEdge (c c' : Corona) : Prop :=
  c.1.carrier ⊆ c'.1.carrier ∧ c'.1.card = c.1.card + 1

lemma coronaEdge_def (c c' : Corona) :
    CoronaEdge c c' ↔ c.1.carrier ⊆ c'.1.carrier ∧ c'.1.card = c.1.card + 1 := Iff.rfl

/-- Erasing-maximal characterization of edges in $\mathcal{K}^1$ ((7.1)). -/
theorem coronaEdge_iff_exists_eraseMax (c c' : Corona) :
    CoronaEdge c c' ↔ ∃ (v : PosRatPair) (hv : v ∈ c'.1.maxSet), c'.1.eraseMax hv = c.1 := by
  constructor
  · rintro ⟨hsub, hcard⟩
    have hsdiff_card : (c'.1.carrier \ c.1.carrier).card = 1 := by
      rw [Finset.card_sdiff_of_subset hsub, ← card_def, ← card_def, hcard]; omega
    obtain ⟨v, hv_eq⟩ := Finset.card_eq_one.mp hsdiff_card
    obtain ⟨hvc', hvc⟩ := Finset.mem_sdiff.mp (hv_eq ▸ Finset.mem_singleton_self v)
    have hv_max : v ∈ c'.1.maxSet := by
      rw [mem_maxSet]; refine ⟨hvc', fun hup ↦ hvc ?_, fun hlo ↦ hvc ?_⟩
      · have hupc : v.upperChild ∈ c.1 := by_contra fun hnot ↦ v.lt_upperChild.ne'
          (Finset.mem_singleton.mp (hv_eq ▸ Finset.mem_sdiff.mpr ⟨hup, hnot⟩))
        simpa [PosRatPair.mother_upperChild] using c.1.closed_mother hupc
      · have hloc : v.lowerChild ∈ c.1 := by_contra fun hnot ↦ v.lowerChild_lt.ne
          (Finset.mem_singleton.mp (hv_eq ▸ Finset.mem_sdiff.mpr ⟨hlo, hnot⟩))
        simpa [PosRatPair.mother_lowerChild] using c.1.closed_mother hloc
    refine ⟨v, hv_max, IdealSet.ext (Finset.ext fun w ↦ ?_)⟩
    simp only [mem_carrier, mem_eraseMax]
    exact ⟨fun ⟨hne, hw⟩ ↦ by_contra fun hnot ↦
      hne (Finset.mem_singleton.mp (hv_eq ▸ Finset.mem_sdiff.mpr ⟨hw, hnot⟩)),
      fun hw ↦ ⟨fun heq ↦ hvc (heq ▸ hw), hsub hw⟩⟩
  · rintro ⟨v, hv, heq⟩
    refine ⟨fun w hw ↦ ((mem_eraseMax hv).mp (heq ▸ hw)).2, ?_⟩
    have hpos : 0 < c'.1.card := Finset.card_pos.mpr ⟨v, maxSet_subset _ hv⟩
    rw [← heq, card_eraseMax]; omega

/-- Mediant-insertion characterization of edges in $\mathcal{K}^1$ ((7.1)). -/
theorem coronaEdge_iff_exists_insertMediant (c c' : Corona) :
    CoronaEdge c c' ↔ ∃ i : Fin c.1.m, c.1.insertMediant i = c'.1 := by
  rw [coronaEdge_iff_exists_eraseMax]; constructor
  · rintro ⟨v, hv, heq⟩
    obtain ⟨j₀, hj₀, _⟩ := exists_insertMediant_eq_of_eraseMax hv
    refine ⟨j₀.cast (by rw [heq]), ?_⟩
    rcases c with ⟨c_set, hc_cor⟩; dsimp only at heq ⊢; subst heq; exact hj₀
  · rintro ⟨i, hi⟩
    refine ⟨_, hi ▸ mediant_mem_maxSet_insertMediant c.1 i, ?_⟩
    rcases c' with ⟨c'_set, hc'_cor⟩; dsimp only at hi ⊢; subst hi
    exact eraseMax_insertMediant_mediant c.1 i

/-- Connectedness of the rooted corona graph $\mathcal{K}^1$ ((7.1)): every corona is
reachable from the empty corona $\emptyset$ along edges in $\mathcal{K}^1$. -/
theorem connected_coronaGraph (c : Corona) :
    Relation.ReflTransGen CoronaEdge ⟨empty, isCorona_empty⟩ c := by
  suffices aux : ∀ n : ℕ, ∀ c : Corona, c.1.card ≤ n →
      Relation.ReflTransGen CoronaEdge ⟨empty, isCorona_empty⟩ c from
    aux c.1.card c le_rfl
  intro n; induction n with
  | zero =>
    intro c hc
    have h0 : c.1 = empty := IdealSet.ext (Finset.card_eq_zero.mp (by rw [card_def] at hc; omega))
    have heq : c = ⟨empty, isCorona_empty⟩ := Subtype.ext h0
    subst heq; exact Relation.ReflTransGen.refl
  | succ n ih =>
    intro c hc
    rcases Finset.eq_empty_or_nonempty c.1.carrier with h0 | hne
    · have heq : c = ⟨empty, isCorona_empty⟩ := Subtype.ext (IdealSet.ext h0)
      subst heq; exact Relation.ReflTransGen.refl
    · have hm : 1 < c.1.m := by have := nonempty_iff_two_le_m.mp hne; omega
      obtain ⟨v, hv, hcor⟩ := exists_eraseMax_isCorona c.2 hm
      let c₀ : Corona := ⟨c.1.eraseMax hv, hcor⟩
      have hcard₀ : c₀.1.card ≤ n := by
        rw [show c₀.1 = c.1.eraseMax hv from rfl, card_eraseMax, card_def]
        rw [card_def] at hc; omega
      exact (ih c₀ hcard₀).tail ((coronaEdge_iff_exists_eraseMax c₀ c).mpr ⟨v, hv, rfl⟩)

/-! ### Part 2: Closed Points `\cl(c)` ((7.2)--(7.3)) -/

/-- Carrier of `c \ {v}` given maximality of `v` in `c`. -/
@[expose] def eraseMaxCarrier (c : IdealSet) (v : PosRatPair)
    (hmax : ∀ w ∈ c, v.TreeLE w → w = v) : IdealSet where
  carrier := c.carrier.erase v
  closed_tree {u w} hw huw := by
    rw [Finset.mem_erase] at hw ⊢
    refine ⟨fun hu ↦ ?_, c.closed_tree hw.2 huw⟩
    subst hu
    exact hw.1 (hmax w hw.2 huw)

/-- An interior vertex equal to the sum of its adjacent vertices lies in `c.maxSet`. -/
lemma mem_maxSet_of_interior_add {c : IdealSet} {i : Fin (c.m + 1)}
    (hi0 : 0 < i.1) (him : i.1 < c.m) (hxy : 0 < (c.vertex i).x ∧ 0 < (c.vertex i).y)
    (hadd : (c.vertex i).x =
        (c.vertex ⟨i.1 - 1, by have := i.2; omega⟩).x + (c.vertex ⟨i.1 + 1, by omega⟩).x ∧
      (c.vertex i).y =
        (c.vertex ⟨i.1 - 1, by have := i.2; omega⟩).y + (c.vertex ⟨i.1 + 1, by omega⟩).y) :
    (⟨(c.vertex i).x, (c.vertex i).y, hxy.1, hxy.2, (c.vertex i).coprime⟩ : PosRatPair) ∈
      c.maxSet := by
  obtain ⟨w, hw, hweq⟩ := vertex_posRat_of_interior hi0 him
  have hvw : w = ⟨(c.vertex i).x, (c.vertex i).y, hxy.1, hxy.2, (c.vertex i).coprime⟩ :=
    PosRatPair.toVertex_injective (by ext <;> simp [hweq])
  have hwx : w.x = (c.vertex i).x := congrArg FareyVertex.x hweq
  have hwy : w.y = (c.vertex i).y := congrArg FareyVertex.y hweq
  rw [← hvw]; exact (c.mem_maxSet_iff_eq_add_adjacent hw hweq.symm).mpr
    ⟨hi0, him, by rw [hwx]; exact hadd.1, by rw [hwy]; exact hadd.2⟩

/-- Computable finset of closed maximal points $\cl(c) = \{v \in c^{\max} \mid c \setminus \{v\}
\in \mathcal{K}_{m-1}\}$ ((7.3)). -/
@[expose] def closedMax (c : IdealSet) : Finset PosRatPair :=
  ((List.finRange (c.m + 1)).filterMap fun i ↦
    if hi0 : 0 < i.1 then if him : i.1 < c.m then
      if hxy : 0 < (c.vertex i).x ∧ 0 < (c.vertex i).y then
        if hadd : (c.vertex i).x =
            (c.vertex ⟨i.1 - 1, by have := i.2; omega⟩).x + (c.vertex ⟨i.1 + 1, by omega⟩).x ∧
            (c.vertex i).y =
            (c.vertex ⟨i.1 - 1, by have := i.2; omega⟩).y + (c.vertex ⟨i.1 + 1, by omega⟩).y then
          let v : PosRatPair :=
            ⟨(c.vertex i).x, (c.vertex i).y, hxy.1, hxy.2, (c.vertex i).coprime⟩
          let c' : IdealSet := eraseMaxCarrier c v fun w hw hvw ↦
            (mem_maxSet_iff_treeLE_maximal.mp (mem_maxSet_of_interior_add hi0 him hxy hadd)).2
              w hw hvw
          if isCoronaBoolAux c.card c' then some v else none
        else none else none else none else none).toFinset

@[simp] theorem mem_closedMax {c : IdealSet} {v : PosRatPair} :
    v ∈ c.closedMax ↔ ∃ hv : v ∈ c.maxSet, (c.eraseMax hv).IsCorona := by
  simp only [closedMax, List.mem_toFinset, List.mem_filterMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨i, hi_some⟩
    split_ifs at hi_some with hi0 him hxy hadd hcor; cases hi_some
    let v₀ : PosRatPair := ⟨(c.vertex i).x, (c.vertex i).y, hxy.1, hxy.2, (c.vertex i).coprime⟩
    have hv : v₀ ∈ c.maxSet := mem_maxSet_of_interior_add hi0 him hxy hadd
    have hc'_eq : eraseMaxCarrier c v₀ (fun w hw hvw ↦
        (mem_maxSet_iff_treeLE_maximal.mp hv).2 w hw hvw) = c.eraseMax hv := by
      ext u; simp only [mem_carrier, eraseMaxCarrier, mem_eraseMax, Finset.mem_erase]
    have hcard : (c.eraseMax hv).card < c.card := by
      rw [card_eraseMax hv, card_def]; have := Finset.card_pos.mpr ⟨_, maxSet_subset c hv⟩; omega
    exact ⟨hv, by rwa [← isCoronaBoolAux_eq_true_iff c.card (c.eraseMax hv) hcard, ← hc'_eq]⟩
  · rintro ⟨hv, hcor⟩
    have hvc : v ∈ c := maxSet_subset c hv
    obtain ⟨i, hi⟩ := c.mem_range_vertex_iff.mpr (.inr (.inr ⟨v, hvc, rfl⟩))
    obtain ⟨hi0, him, hx, hy⟩ := (c.mem_maxSet_iff_eq_add_adjacent hvc hi).mp hv
    have hxy : 0 < (c.vertex i).x ∧ 0 < (c.vertex i).y := by rw [hi]; exact ⟨v.x_pos, v.y_pos⟩
    have hadd : (c.vertex i).x =
          (c.vertex ⟨i.1 - 1, by have := i.2; omega⟩).x + (c.vertex ⟨i.1 + 1, by omega⟩).x ∧
        (c.vertex i).y =
          (c.vertex ⟨i.1 - 1, by have := i.2; omega⟩).y + (c.vertex ⟨i.1 + 1, by omega⟩).y := by
      rw [hi]; exact ⟨hx, hy⟩
    let v₀ : PosRatPair := ⟨(c.vertex i).x, (c.vertex i).y, hxy.1, hxy.2, (c.vertex i).coprime⟩
    have hv_eq : v₀ = v := PosRatPair.toVertex_injective (by ext <;> simp [v₀, hi])
    have hv₀ : v₀ ∈ c.maxSet := hv_eq ▸ hv
    have hc'_eq : eraseMaxCarrier c v₀ (fun w hw hvw ↦
        (mem_maxSet_iff_treeLE_maximal.mp hv₀).2 w hw hvw) = c.eraseMax hv := by
      ext u; simp only [mem_carrier, eraseMaxCarrier, mem_eraseMax, Finset.mem_erase, hv_eq]
    have hcard : (c.eraseMax hv).card < c.card := by
      rw [card_eraseMax hv, card_def]; have := Finset.card_pos.mpr ⟨v, hvc⟩; omega
    have hbool : isCoronaBoolAux c.card (eraseMaxCarrier c v₀ (fun w hw hvw ↦
        (mem_maxSet_iff_treeLE_maximal.mp hv₀).2 w hw hvw)) = true := by
      rw [hc'_eq]; exact (isCoronaBoolAux_eq_true_iff c.card (c.eraseMax hv) hcard).mpr hcor
    exact ⟨i, by split_ifs; exact congrArg some hv_eq⟩

lemma closedMax_subset_maxSet (c : IdealSet) : c.closedMax ⊆ c.maxSet := fun _ hv ↦
  (mem_closedMax.mp hv).1

lemma closedMax_isCorona {c : IdealSet} {v : PosRatPair} (hv : v ∈ c.closedMax) :
    (c.eraseMax (c.closedMax_subset_maxSet hv)).IsCorona := (mem_closedMax.mp hv).2

/-- Filter characterization of `IdealSet.closedMax`. -/
theorem closedMax_eq_filter (c : IdealSet) :
    c.closedMax = c.maxSet.filter fun v ↦
      if hv : v ∈ c.maxSet then @decide (c.eraseMax hv).IsCorona (instDecidablePredIsCorona _)
      else false := by
  ext v; simp only [mem_closedMax, Finset.mem_filter]; constructor
  · rintro ⟨hv, hcor⟩; exact ⟨hv, by simp [hv, hcor]⟩
  · rintro ⟨hv, hd⟩; simp only [hv, ↓reduceDIte, decide_eq_true_eq] at hd; exact ⟨hv, hd⟩

@[simp] theorem closedMax_empty : empty.closedMax = ∅ := by
  ext v; simp only [mem_closedMax, Finset.notMem_empty, iff_false]
  rintro ⟨hv, _⟩; exact absurd hv (by simp [maxSet_empty])

/-- Deficiency invariant $h^\circ(c) = 1 + \#\Phi c - \#\cl(c)$ ((7.3)). -/
@[expose] noncomputable def hZero (c : IdealSet) : ℕ := 1 + c.Phi.card - c.closedMax.card

lemma hZero_def (c : IdealSet) : c.hZero = 1 + c.Phi.card - c.closedMax.card := rfl

@[simp] theorem hZero_empty : empty.hZero = 1 := by simp [hZero_def]

/-- Closed-point count identity ((7.3)): $\#\cl(c) + h^\circ(c) = 1 + \#\Phi c$. -/
theorem card_closedMax_add_hZero (c : IdealSet) :
    c.closedMax.card + c.hZero = 1 + c.Phi.card := by
  rw [hZero_def]
  rcases Finset.eq_empty_or_nonempty c.carrier with h0 | hne
  · have hce : c = empty := IdealSet.ext h0; subst hce; simp
  · have hle : c.closedMax.card ≤ 1 + c.Phi.card := by
      have h1 := Finset.card_le_card (closedMax_subset_maxSet c)
      rw [card_maxSet_eq_card_Phi_add_one hne] at h1; omega
    omega

/-- Upper bound $h^\circ(c) \le \#\Phi c$ for nonempty coronas ((7.3)). -/
theorem hZero_le_card_Phi {c : IdealSet} (hc : c.IsCorona) (hcn : c.carrier.Nonempty) :
    c.hZero ≤ c.Phi.card := by
  have hm : 1 < c.m := by have := nonempty_iff_two_le_m.mp hcn; omega
  obtain ⟨v, hv, hcor⟩ := exists_eraseMax_isCorona hc hm
  have hv_cl : v ∈ c.closedMax := mem_closedMax.mpr ⟨hv, hcor⟩
  have hpos : 1 ≤ c.closedMax.card := Finset.card_pos.mpr ⟨v, hv_cl⟩
  rw [hZero_def]; omega

lemma notMem_of_between_edge {c : IdealSet} {i : Fin c.m} {u : PosRatPair}
    (h1 : c.vertex i.castSucc < (u : FareyVertex))
    (h2 : (u : FareyVertex) < c.vertex i.succ) : u ∉ c := by
  intro hu; rcases c.mem_range_vertex_iff.mpr (.inr (.inr ⟨_, hu, rfl⟩)) with ⟨k, hk⟩
  have : i.1 < k.1 := c.strictMono_vertex.lt_iff_lt.mp (hk ▸ h1)
  have : k.1 < i.1 + 1 := c.strictMono_vertex.lt_iff_lt.mp (hk ▸ h2); omega

lemma mem_compVec_maxSet_locate {b : IdealSet} (ν : Fin b.m → ℤ) {v : PosRatPair}
    (hv : v ∈ (b.compVec ν).maxSet) :
    ∃ (r : Fin b.m) (w : PosRatPair), w ∈ (intIdeal (ν r)).maxSet ∧ w.act (b.edgeMat r) = v := by
  have hvc : v ∈ b.compVec ν := maxSet_subset _ hv
  have hnot_b : v ∉ b := fun hvb ↦
    Finset.disjoint_left.mp (disjoint_maxSet_Phi (b.compVec ν)) hv (by rw [Phi_compVec]; exact hvb)
  rw [compVec_def, mem_comp_iff] at hvc
  rcases hvc with hvb | ⟨r, w, hw, rfl⟩
  · exact absurd hvb hnot_b
  · have hact : ∀ z : PosRatPair, z.act (b.edgeMat r) ∈ b.compVec ν ↔ z ∈ intIdeal (ν r) :=
      fun z ↦ by
        have hb := between_edge_of_mem_act b r z
        rw [compVec_def, mem_comp_between_edge_iff b (fun j ↦ intIdeal (ν j)) r hb.1 hb.2]
        exact ⟨fun ⟨z', hz', hz'eq⟩ ↦
          (PosRatPair.strictMono_act (b.edgeMat r)).injective hz'eq ▸ hz', fun hz ↦ ⟨z, hz, rfl⟩⟩
    rw [mem_maxSet] at hv
    refine ⟨r, w, mem_maxSet.mpr ⟨hw, ?_, ?_⟩, rfl⟩
    · rw [← hact, PosRatPair.upperChild_act]; exact hv.2.1
    · rw [← hact, PosRatPair.lowerChild_act]; exact hv.2.2

lemma vertex_adj_of_no_between {c : IdealSet} {j₁ j₂ : Fin (c.m + 1)} (hlt : j₁ < j₂)
    (hno : ∀ u ∈ c, ¬ (c.vertex j₁ < (u : FareyVertex) ∧ (u : FareyVertex) < c.vertex j₂)) :
    j₂.1 = j₁.1 + 1 := by
  by_contra hne
  have hlt1 : j₁.1 + 1 < j₂.1 := by omega
  have h1m : j₁.1 + 1 < c.m := by have := j₂.2; omega
  obtain ⟨u, hu, hueq⟩ := vertex_posRat_of_interior (c := c) (i := ⟨j₁.1 + 1, by omega⟩)
    (Nat.succ_pos _) h1m
  refine hno u hu ⟨?_, ?_⟩
  · rw [hueq]; exact c.strictMono_vertex (Fin.lt_def.mpr (by dsimp; omega))
  · rw [hueq]; exact c.strictMono_vertex (Fin.lt_def.mpr hlt1)

lemma compVec_slot_neighbors {b : IdealSet} (ν : Fin b.m → ℤ) (r : Fin b.m)
    {w : PosRatPair} (hw : w ∈ (intIdeal (ν r)).maxSet) {j : Fin ((b.compVec ν).m + 1)}
    (hj : (b.compVec ν).vertex j = (w.act (b.edgeMat r) : FareyVertex)) :
    let c := b.compVec ν
    let j_pred : Fin (c.m + 1) := ⟨j.1 - 1, by dsimp [c]; have := j.2; omega⟩
    let j_succ : Fin (c.m + 1) :=
      ⟨j.1 + 1, by dsimp [c]; have := (interior_of_vertex_eq hj).2; omega⟩
    (ν r = 0 → c.vertex j_pred = b.vertex r.castSucc ∧ c.vertex j_succ = b.vertex r.succ) ∧
    (0 < ν r → c.vertex j_pred ∉ c.minSet) ∧
    (ν r < 0 → c.vertex j_succ ∉ c.minSet) := by
  intro c j_pred j_succ
  have hb_mem : ∀ s : Fin (b.m + 1), b.vertex s ∈ Set.range c.vertex := fun s ↦ by
    rcases b.mem_range_vertex_iff.mp (Set.mem_range_self s) with h0 | hi | ⟨u, hu, hueq⟩
    · rw [h0]; exact c.mem_range_vertex_iff.mpr (.inl rfl)
    · rw [hi]; exact c.mem_range_vertex_iff.mpr (.inr (.inl rfl))
    · have huc : u ∈ c := by
        change u ∈ b.compVec ν; rw [compVec_def]; exact mem_comp_iff.mpr (.inl hu)
      rw [← hueq]; exact c.mem_range_vertex_iff.mpr (.inr (.inr ⟨u, huc, rfl⟩))
  obtain ⟨kL, hkL⟩ := hb_mem r.castSucc
  obtain ⟨kR, hkR⟩ := hb_mem r.succ
  have hbt := between_edge_of_mem_act b r w
  have hkL_lt : kL < j := c.strictMono_vertex.lt_iff_lt.mp (by rw [hkL, hj]; exact hbt.1)
  have hj_lt_kR : j < kR := c.strictMono_vertex.lt_iff_lt.mp (by rw [hkR, hj]; exact hbt.2)
  have hslot : ∀ u ∈ c, b.vertex r.castSucc < (u : FareyVertex) →
      (u : FareyVertex) < b.vertex r.succ → ∃ z ∈ intIdeal (ν r), z.act (b.edgeMat r) = u :=
    fun u hu h1 h2 ↦ by
      dsimp only [c] at hu; rw [compVec_def] at hu
      exact (mem_comp_between_edge_iff b _ r h1 h2).mp hu
  have hnot_min : ∀ z ∈ intIdeal (ν r), (z.act (b.edgeMat r) : FareyVertex) ∉ c.minSet :=
    fun z hz hm ↦ by
      rw [toVertex_mem_minSet_iff, Phi_compVec] at hm
      exact Finset.disjoint_left.mp (disjoint_comp_pieces b fun s ↦ intIdeal (ν s)).1 hm
        (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, Finset.mem_image.mpr ⟨z, hz, rfl⟩⟩)
  refine ⟨fun h0 ↦ ?_, fun hpos ↦ ?_, fun hneg ↦ ?_⟩
  · have hw1 : w = PosRatPair.one := by
      have := maxSet_intIdeal_nonneg (m := ν r) (by omega)
      rw [this, Finset.mem_singleton] at hw; subst hw; ext <;> simp [h0]
    have hnoL : ∀ u ∈ c, ¬ (c.vertex kL < (u : FareyVertex) ∧ (u : FareyVertex) < c.vertex j) :=
      fun u hu ⟨h1, h2⟩ ↦ by
        obtain ⟨z, hz, rfl⟩ := hslot u hu (hkL ▸ h1) ((hj ▸ h2).trans hbt.2)
        rw [h0, intIdeal_zero, mem_root] at hz; subst hz; subst hw1; exact (hj ▸ h2).ne rfl
    have hnoR : ∀ u ∈ c, ¬ (c.vertex j < (u : FareyVertex) ∧ (u : FareyVertex) < c.vertex kR) :=
      fun u hu ⟨h1, h2⟩ ↦ by
        obtain ⟨z, hz, rfl⟩ := hslot u hu (hbt.1.trans (hj ▸ h1)) (hkR ▸ h2)
        rw [h0, intIdeal_zero, mem_root] at hz; subst hz; subst hw1; exact (hj ▸ h1).ne' rfl
    have := vertex_adj_of_no_between hkL_lt hnoL; have := vertex_adj_of_no_between hj_lt_kR hnoR
    exact ⟨(congrArg c.vertex (Fin.ext (by dsimp [j_pred]; omega))).trans hkL,
      (congrArg c.vertex (Fin.ext (by dsimp [j_succ]; omega))).trans hkR⟩
  · have hw_eq : w = ⟨1, (ν r).natAbs + 1, Nat.one_pos, Nat.succ_pos _, Nat.coprime_one_left _⟩ :=
      Finset.mem_singleton.mp (maxSet_intIdeal_nonneg hpos.le ▸ hw)
    let z' : PosRatPair := ⟨1, (ν r).natAbs, Nat.one_pos, Int.natAbs_pos.mpr hpos.ne',
      Nat.coprime_one_left _⟩
    have hz' : z' ∈ intIdeal (ν r) := (mem_intIdeal_nonneg hpos.le).mpr ⟨rfl, by simp [z']⟩
    have hz'_mem : z'.act (b.edgeMat r) ∈ c := by
      change z'.act (b.edgeMat r) ∈ b.compVec ν
      rw [compVec_def]; exact mem_comp_iff.mpr (.inr ⟨r, z', hz', rfl⟩)
    obtain ⟨kp, hkp⟩ :=
      c.mem_range_vertex_iff.mpr (.inr (.inr ⟨z'.act (b.edgeMat r), hz'_mem, rfl⟩))
    have hkp_lt : kp < j := c.strictMono_vertex.lt_iff_lt.mp (by
      rw [hkp, hj, PosRatPair.toVertex_lt_toVertex]
      exact PosRatPair.strictMono_act _ (PosRatPair.lt_iff.mpr (by simp [z', hw_eq])))
    have hno : ∀ u ∈ c, ¬ (c.vertex kp < (u : FareyVertex) ∧ (u : FareyVertex) < c.vertex j) :=
      fun u hu ⟨h1, h2⟩ ↦ by
        rw [hkp] at h1; rw [hj] at h2
        obtain ⟨z, hz, rfl⟩ := hslot u hu ((between_edge_of_mem_act b r z').1.trans h1)
          (h2.trans hbt.2)
        have hlt1 := (PosRatPair.strictMono_act (b.edgeMat r)).lt_iff_lt.mp h1
        have hlt2 := (PosRatPair.strictMono_act (b.edgeMat r)).lt_iff_lt.mp h2
        rw [mem_intIdeal_nonneg hpos.le] at hz
        rw [PosRatPair.lt_iff] at hlt1 hlt2; simp [z', hw_eq, hz.1] at hlt1 hlt2; omega
    have := vertex_adj_of_no_between hkp_lt hno
    rw [show j_pred = kp from Fin.ext (by dsimp [j_pred]; omega), hkp]; exact hnot_min z' hz'
  · have hw_eq : w = ⟨(ν r).natAbs + 1, 1, Nat.succ_pos _, Nat.one_pos, Nat.coprime_one_right _⟩ :=
      Finset.mem_singleton.mp (maxSet_intIdeal_nonpos hneg.le ▸ hw)
    let z' : PosRatPair := ⟨(ν r).natAbs, 1, Int.natAbs_pos.mpr hneg.ne, Nat.one_pos,
      Nat.coprime_one_right _⟩
    have hz' : z' ∈ intIdeal (ν r) := (mem_intIdeal_nonpos hneg.le).mpr ⟨rfl, by simp [z']⟩
    have hz'_mem : z'.act (b.edgeMat r) ∈ c := by
      change z'.act (b.edgeMat r) ∈ b.compVec ν
      rw [compVec_def]; exact mem_comp_iff.mpr (.inr ⟨r, z', hz', rfl⟩)
    obtain ⟨ks, hks⟩ :=
      c.mem_range_vertex_iff.mpr (.inr (.inr ⟨z'.act (b.edgeMat r), hz'_mem, rfl⟩))
    have hj_lt : j < ks := c.strictMono_vertex.lt_iff_lt.mp (by
      rw [hks, hj, PosRatPair.toVertex_lt_toVertex]
      exact PosRatPair.strictMono_act _ (PosRatPair.lt_iff.mpr (by simp [z', hw_eq])))
    have hno : ∀ u ∈ c, ¬ (c.vertex j < (u : FareyVertex) ∧ (u : FareyVertex) < c.vertex ks) :=
      fun u hu ⟨h1, h2⟩ ↦ by
        rw [hj] at h1; rw [hks] at h2
        obtain ⟨z, hz, rfl⟩ := hslot u hu (hbt.1.trans h1)
          (h2.trans (between_edge_of_mem_act b r z').2)
        have hlt1 := (PosRatPair.strictMono_act (b.edgeMat r)).lt_iff_lt.mp h1
        have hlt2 := (PosRatPair.strictMono_act (b.edgeMat r)).lt_iff_lt.mp h2
        rw [mem_intIdeal_nonpos hneg.le] at hz
        rw [PosRatPair.lt_iff] at hlt1 hlt2; simp [z', hw_eq, hz.1] at hlt1 hlt2; omega
    have := vertex_adj_of_no_between hj_lt hno
    rw [show j_succ = ks from Fin.ext (by dsimp [j_succ]; omega), hks]; exact hnot_min z' hz'

private lemma phi_eraseMax_of_upperChild {c b : IdealSet} {u : PosRatPair}
    (hphi : c.Phi = b.carrier) (_hu : u ∈ b) (hv_max : u.upperChild ∈ c.maxSet) :
    (c.eraseMax hv_max).Phi = b.carrier.erase u := by
  ext z; simp only [mem_Phi, mem_eraseMax, Finset.mem_erase, mem_carrier]; constructor
  · rintro ⟨⟨_, hzc⟩, ⟨hup_ne, hup⟩, ⟨_, hlo⟩⟩
    exact ⟨fun hzu ↦ hup_ne (hzu ▸ rfl),
      (by change z ∈ b.carrier; rw [← hphi]; exact mem_Phi.mpr ⟨hzc, hup, hlo⟩)⟩
  · rintro ⟨hzu, hzb⟩
    have hzp := mem_Phi.mp (hphi ▸ hzb : z ∈ c.Phi)
    have hdisj : u.upperChild ≠ z := fun heq ↦
      Finset.disjoint_left.mp (disjoint_maxSet_Phi c) (heq ▸ hv_max) (mem_Phi.mpr hzp)
    refine ⟨⟨hdisj.symm, hzp.1⟩, ⟨fun heq ↦ hzu ?_, hzp.2.1⟩, ⟨fun heq ↦ ?_, hzp.2.2⟩⟩
    · exact PosRatPair.mother_upperChild z ▸ (congrArg PosRatPair.mother heq).trans
        (PosRatPair.mother_upperChild u)
    · have := congrArg PosRatPair.cfSignBool heq; simp at this

private lemma phi_eraseMax_of_lowerChild {c b : IdealSet} {w : PosRatPair}
    (hphi : c.Phi = b.carrier) (_hw : w ∈ b) (hv_max : w.lowerChild ∈ c.maxSet) :
    (c.eraseMax hv_max).Phi = b.carrier.erase w := by
  ext z; simp only [mem_Phi, mem_eraseMax, Finset.mem_erase, mem_carrier]; constructor
  · rintro ⟨⟨_, hzc⟩, ⟨_, hup⟩, ⟨hlo_ne, hlo⟩⟩
    exact ⟨fun hzw ↦ hlo_ne (hzw ▸ rfl),
      (by change z ∈ b.carrier; rw [← hphi]; exact mem_Phi.mpr ⟨hzc, hup, hlo⟩)⟩
  · rintro ⟨hzw, hzb⟩
    have hzp := mem_Phi.mp (hphi ▸ hzb : z ∈ c.Phi)
    have hdisj : w.lowerChild ≠ z := fun heq ↦
      Finset.disjoint_left.mp (disjoint_maxSet_Phi c) (heq ▸ hv_max) (mem_Phi.mpr hzp)
    refine ⟨⟨hdisj.symm, hzp.1⟩, ⟨fun heq ↦ ?_, hzp.2.1⟩, ⟨fun heq ↦ hzw ?_, hzp.2.2⟩⟩
    · have := congrArg PosRatPair.cfSignBool heq; simp at this
    · exact PosRatPair.mother_lowerChild z ▸ (congrArg PosRatPair.mother heq).trans
        (PosRatPair.mother_lowerChild w)

private lemma isStarSet_eraseMax_of_dropPhi {c : IdealSet} (hc : c.IsStarSet) {v : PosRatPair}
    (hv : v ∈ c.maxSet) {j : Fin (c.m + 1)} (hj : c.vertex j = (v : FareyVertex))
    (hminL : c.vertex ⟨j.1 - 1, by have := j.2; omega⟩ ∈ c.minSet)
    (hminR : c.vertex ⟨j.1 + 1, by have := (interior_of_vertex_eq hj).2; omega⟩ ∈ c.minSet)
    {u' : PosRatPair} (hphi_drop : (c.eraseMax hv).Phi = c.Phi.erase u')
    (hu'_not_max : u' ∉ (c.eraseMax hv).maxSet)
    {j' : Fin ((c.eraseMax hv).m + 1)} (hj'0 : 0 < j'.1) (hj'm : j'.1 < (c.eraseMax hv).m)
    (hj'_eq : (c.eraseMax hv).vertex j' = (u' : FareyVertex)) :
    (c.eraseMax hv).IsStarSet ↔
      2 * ((c.eraseMax hv).vertex j').x =
        ((c.eraseMax hv).vertex ⟨j'.1 - 1, by have := j'.2; omega⟩).x +
          ((c.eraseMax hv).vertex ⟨j'.1 + 1, by omega⟩).x ∧
      2 * ((c.eraseMax hv).vertex j').y =
        ((c.eraseMax hv).vertex ⟨j'.1 - 1, by have := j'.2; omega⟩).y +
          ((c.eraseMax hv).vertex ⟨j'.1 + 1, by omega⟩).y := by
  let c' := c.eraseMax hv; have hm' : c'.m = c.m - 1 := m_eraseMax hv
  have hj_bd := interior_of_vertex_eq hj; constructor
  · intro hc'
    rcases ((isStarSet_iff_mem c').mp hc') j' hj'0 hj'm u'
        (by rcases c'.mem_range_vertex_iff.mp ⟨j', hj'_eq⟩ with h0 | hi | ⟨w, hw, hweq⟩
            · exact absurd h0 (PosRatPair.toVertex_ne_zero u')
            · exact absurd hi (PosRatPair.toVertex_ne_infty u')
            · rwa [PosRatPair.toVertex_inj.mp hweq] at hw) hj'_eq with hmax | hphi | hcol
    · exact absurd hmax hu'_not_max
    · rw [hphi_drop, Finset.mem_erase] at hphi; exact absurd rfl hphi.1
    · rw [hj'_eq]; exact hcol
  · intro hcol; rw [isStarSet_iff_mem]; intro i hi0 him w hw' hwi'
    by_cases hij : i = j'
    · subst hij; have hwu := PosRatPair.toVertex_injective (hwi'.symm.trans hj'_eq); subst hwu
      rw [show w.x = (c'.vertex i).x by simpa using congrArg FareyVertex.x hj'_eq.symm,
        show w.y = (c'.vertex i).y by simpa using congrArg FareyVertex.y hj'_eq.symm]
      exact .inr (.inr hcol)
    · have hm := m_eraseMax hv; have hi_lt := i.2
      let idx : Fin (c.m + 1) := ⟨if i.1 < j.1 then i.1 else i.1 + 1, by split_ifs <;> omega⟩
      have hidx0 : 0 < idx.1 := by dsimp [idx]; split_ifs <;> omega
      have hidxm : idx.1 < c.m := by dsimp [idx]; split_ifs <;> omega
      have hwc : w ∈ c := ((mem_eraseMax hv).mp hw').2
      have hidx_w : c.vertex idx = (w : FareyVertex) := (vertex_eraseMax hv hj i).symm.trans hwi'
      rcases ((isStarSet_iff_mem c).mp hc) idx hidx0 hidxm w hwc hidx_w with hmax | hphi | hcol_c
      · exact .inl (mem_maxSet.mpr (by rw [mem_maxSet] at hmax; exact ⟨hw',
          fun hup ↦ hmax.2.1 ((mem_eraseMax hv).mp hup).2,
          fun hlo ↦ hmax.2.2 ((mem_eraseMax hv).mp hlo).2⟩))
      · exact .inr (.inl (by rw [hphi_drop, Finset.mem_erase]; exact
          ⟨fun hwu ↦ hij (c'.vertex_injective (by rw [hwi', hwu, hj'_eq])), hphi⟩))
      · right; right
        have hnot_min : (w : FareyVertex) ∉ c.minSet := fun hm_w ↦ by
          have hphi_w : w ∈ c.Phi := (toVertex_mem_minSet_iff (c := c) (v := w)).mp hm_w
          have hpos := (c.mem_Phi_iff_friezeIndex_pos hwc hidx_w).mp hphi_w
          have hfp := c.friezePattern_eq_add_friezeIndices hwc hidx_w
          have hsum_x : (c.vertex ⟨idx.1 - 1, by omega⟩).x + (c.vertex ⟨idx.1 + 1, by omega⟩).x =
              c.friezePattern idx * w.x := by
            have hx := congrArg PosRatPair.x w.mediant_isFareyEdge_lower_upper
            rw [c.vertex_pred_eq_negFinElem hwc hidx_w,
              c.vertex_succ_eq_posFinElem hwc hidx_w hidxm, hfp]
            simp only [IsFareyEdge.mediant_x, PosRatPair.negFinElem_x,
              PosRatPair.posFinElem_x] at hx ⊢
            linear_combination hx
          have := Nat.mul_right_cancel w.x_pos (hsum_x.symm.trans hcol_c.1.symm); omega
        have hneL : idx.1 ≠ j.1 - 1 := fun heq ↦ hnot_min (hidx_w ▸ congrArg c.vertex
          (Fin.ext heq : idx = ⟨j.1 - 1, by have := j.2; omega⟩) ▸ hminL)
        have hneR : idx.1 ≠ j.1 + 1 := fun heq ↦ hnot_min (hidx_w ▸ congrArg c.vertex
          (Fin.ext heq : idx = ⟨j.1 + 1, by omega⟩) ▸ hminR)
        have hprev : c'.vertex ⟨i.1 - 1, by omega⟩ =
            c.vertex ⟨idx.1 - 1, by have := idx.2; omega⟩ :=
          (vertex_eraseMax hv hj ⟨i.1 - 1, by omega⟩).trans (congrArg c.vertex
            (Fin.ext (by dsimp [idx] at hneL hneR ⊢; split_ifs at hneL hneR ⊢ <;> omega)))
        have hnext : c'.vertex ⟨i.1 + 1, by omega⟩ = c.vertex ⟨idx.1 + 1, by omega⟩ :=
          (vertex_eraseMax hv hj ⟨i.1 + 1, by omega⟩).trans (congrArg c.vertex
            (Fin.ext (by dsimp [idx] at hneL hneR ⊢; split_ifs at hneL hneR ⊢ <;> omega)))
        rw [hprev, hnext]; exact hcol_c

/-- Repaired closed-points characterization ((7.2)): for $c \in \mathcal{K}_m$ and
$v = c_j \in c^{\max}$, $v \in \cl(c)$ iff it is not the case that both neighbors $c_{j-1},
c_{j+1}$ lie in $c^{\min}$ and satisfy $c_{j \pm 1} \lhd c_{j \mp 1} \lhd c_{j \mp 2}$ where
either $c_{j \mp 1}$ fails collinearity with $c_{j \pm 1}$ and $c_{j \mp 2}$ OR
$c_{j \mp 1} \notin \cl(\Phi c)$. -/
theorem mem_closedMax_iff {c : IdealSet} (hc : c.IsCorona) {v : PosRatPair}
    (hv : v ∈ c.maxSet) {j : Fin (c.m + 1)} (hj : c.vertex j = (v : FareyVertex)) :
    v ∈ c.closedMax ↔
      ¬ (let j_pred : Fin (c.m + 1) := ⟨j.1 - 1, by have := j.2; omega⟩
         let j_succ : Fin (c.m + 1) := ⟨j.1 + 1, by have := (interior_of_vertex_eq hj).2; omega⟩
         c.vertex j_pred ∈ c.minSet ∧ c.vertex j_succ ∈ c.minSet ∧
           ((∃ _ : 2 ≤ j.1,
               let j_pred2 : Fin (c.m + 1) := ⟨j.1 - 2, by have := j.2; omega⟩
               (c.vertex j_succ).TreeLT (c.vertex j_pred) ∧
               (c.vertex j_pred).TreeLT (c.vertex j_pred2) ∧
               (¬ (2 * (c.vertex j_pred).x = (c.vertex j_succ).x + (c.vertex j_pred2).x ∧
                   2 * (c.vertex j_pred).y = (c.vertex j_succ).y + (c.vertex j_pred2).y) ∨
                 ∃ u ∈ c.Phi, (u : FareyVertex) = c.vertex j_pred ∧
                   u ∉ (phiIdeal (isCorona_isStarSet hc)).closedMax)) ∨
            (∃ _ : j.1 + 2 ≤ c.m,
               let j_succ2 : Fin (c.m + 1) := ⟨j.1 + 2, by omega⟩
               (c.vertex j_pred).TreeLT (c.vertex j_succ) ∧
               (c.vertex j_succ).TreeLT (c.vertex j_succ2) ∧
               (¬ (2 * (c.vertex j_succ).x = (c.vertex j_succ2).x + (c.vertex j_pred).x ∧
                   2 * (c.vertex j_succ).y = (c.vertex j_succ2).y + (c.vertex j_pred).y) ∨
                 ∃ w ∈ c.Phi, (w : FareyVertex) = c.vertex j_succ ∧
                   w ∉ (phiIdeal (isCorona_isStarSet hc)).closedMax)))) := by
  rw [mem_closedMax]
  obtain ⟨b, ν, hb_cor, rfl⟩ : ∃ (b : IdealSet) (ν : Fin b.m → ℤ), b.IsCorona ∧ c = b.compVec ν :=
    ⟨phiIdeal (isCorona_isStarSet hc), lambda (isCorona_isStarSet hc),
      ((isCorona_iff_phiIdeal c).mp hc).2,
      eq_compVec_lambda (isCorona_isStarSet hc) ⟨v, maxSet_subset c hv⟩⟩
  rename' hv => hv₁, j => j₁, hj => hj₁
  have hstar₁ : (b.compVec ν).IsStarSet := isCorona_isStarSet hc
  have hphi_b : (b.compVec ν).Phi = b.carrier := Phi_compVec b ν
  have hphi_eq : phiIdeal hstar₁ = b := IdealSet.ext hphi_b
  rw [show phiIdeal (isCorona_isStarSet hc) = b from hphi_eq]
  have hj_bd := interior_of_vertex_eq hj₁
  have hj₁_lt := j₁.2
  obtain ⟨r, w, hw, hw_act⟩ := mem_compVec_maxSet_locate ν hv₁
  have hj_comp : (b.compVec ν).vertex j₁ = (w.act (b.edgeMat r) : FareyVertex) := by
    rw [hj₁, hw_act]
  have hnb := compVec_slot_neighbors ν r hw hj_comp
  by_cases hνr : ν r ≠ 0
  · obtain ⟨v', hv', her⟩ := compVec_eraseMax_slot ν hνr
    have hv_eq_v' : v = v' := by
      have hsing : ∀ q ∈ (intIdeal (ν r)).maxSet, q = w := by
        rcases lt_or_gt_of_ne hνr with hneg | hpos
        · intro q hq
          rw [maxSet_intIdeal_nonpos hneg.le, Finset.mem_singleton] at hq hw; rw [hq, hw]
        · intro q hq
          rw [maxSet_intIdeal_nonneg hpos.le, Finset.mem_singleton] at hq hw; rw [hq, hw]
      obtain ⟨r', w', hw', hw'_act⟩ := mem_compVec_maxSet_locate ν hv'
      have hrr' : r' = r := by_contra fun hne ↦ by
        have hmem_er : v' ∈ (b.compVec ν).eraseMax hv' := by
          rw [her, compVec_def, mem_comp_iff]
          exact Or.inr ⟨r', w',
            by simpa [Function.update_of_ne hne] using maxSet_subset _ hw', hw'_act⟩
        exact ((mem_eraseMax hv').mp hmem_er).1 rfl
      subst hrr'; rw [← hw_act, ← hw'_act, hsing w' hw']
    subst hv_eq_v'
    refine iff_of_true ⟨hv', by rw [her, isCorona_compVec_iff]; exact hb_cor⟩
      fun ⟨hminL, hminR, _⟩ ↦ ?_
    rcases lt_or_gt_of_ne hνr with hneg | hpos
    · exact absurd hminR (hnb.2.2 hneg)
    · exact absurd hminL (hnb.2.1 hpos)
  · push Not at hνr
    obtain ⟨hpred_c, hsucc_c⟩ := hnb.1 hνr
    have hw1 : w = PosRatPair.one := by
      have := maxSet_intIdeal_nonneg (m := ν r) (by omega)
      rw [this, Finset.mem_singleton] at hw; subst hw; ext <;> simp [hνr]
    have hv_med : v = (b.isFareyEdge_vertex r).mediant := by
      rw [← hw_act, hw1, one_act_edgeMat]
    have hmin_b : ∀ s : Fin (b.m + 1), b.vertex s ∈ (b.compVec ν).minSet := fun s ↦ by
      rcases b.mem_range_vertex_iff.mp (Set.mem_range_self s) with h0 | hi | ⟨u, hu, hueq⟩
      · rw [h0]; exact (b.compVec ν).zero_mem_minSet
      · rw [hi]; exact (b.compVec ν).infty_mem_minSet
      · rw [← hueq, toVertex_mem_minSet_iff, hphi_b]; exact hu
    have cor_of_drop : ∀ {u' : PosRatPair} {P : Prop}, u' ∈ b →
        ((b.compVec ν).eraseMax hv₁).Phi = (b.compVec ν).Phi.erase u' →
        (((b.compVec ν).eraseMax hv₁).IsStarSet ↔ P) →
        (((b.compVec ν).eraseMax hv₁).IsCorona ↔ P ∧ u' ∈ b.closedMax) := by
      intro u' P hu'_b hdrop hstar_iff
      rw [isCorona_iff_phiIdeal]; constructor
      · rintro ⟨hc's, hphi_cor⟩
        have hu'_max_b : u' ∈ b.maxSet := by
          rw [mem_maxSet]; refine ⟨hu'_b, fun hup ↦ ?_, fun hlo ↦ ?_⟩
          · have hmo := (phiIdeal hc's).closed_mother (show u'.upperChild ∈ phiIdeal hc's by
              change _ ∈ ((b.compVec ν).eraseMax hv₁).Phi
              rw [hdrop, hphi_b, Finset.mem_erase]; exact ⟨(PosRatPair.lt_upperChild u').ne', hup⟩)
            rw [PosRatPair.mother_upperChild] at hmo
            change u' ∈ ((b.compVec ν).eraseMax hv₁).Phi at hmo
            rw [hdrop, Finset.mem_erase] at hmo; exact hmo.1 rfl
          · have hmo := (phiIdeal hc's).closed_mother (show u'.lowerChild ∈ phiIdeal hc's by
              change _ ∈ ((b.compVec ν).eraseMax hv₁).Phi
              rw [hdrop, hphi_b, Finset.mem_erase]; exact ⟨(PosRatPair.lowerChild_lt u').ne, hlo⟩)
            rw [PosRatPair.mother_lowerChild] at hmo
            change u' ∈ ((b.compVec ν).eraseMax hv₁).Phi at hmo
            rw [hdrop, Finset.mem_erase] at hmo; exact hmo.1 rfl
        refine ⟨hstar_iff.mp hc's, mem_closedMax.mpr ⟨hu'_max_b, ?_⟩⟩
        rwa [← show phiIdeal hc's = b.eraseMax hu'_max_b from IdealSet.ext
          (by change ((b.compVec ν).eraseMax hv₁).Phi = b.carrier.erase u'; rw [hdrop, hphi_b])]
      · rintro ⟨hcol, hu'_cl⟩
        have hc's := hstar_iff.mpr hcol
        have hu'_max_b := closedMax_subset_maxSet b hu'_cl
        refine ⟨hc's, ?_⟩
        rw [show phiIdeal hc's = b.eraseMax hu'_max_b from IdealSet.ext
          (by change ((b.compVec ν).eraseMax hv₁).Phi = b.carrier.erase u'; rw [hdrop, hphi_b])]
        exact (mem_closedMax.mp hu'_cl).2
    by_cases hroot : b.vertex r.castSucc = FareyVertex.zero ∧ b.vertex r.succ = FareyVertex.infty
    · have hr0 : r.castSucc = 0 := b.vertex_injective (hroot.1.trans b.vertex_zero.symm)
      have hrL : r.succ = Fin.last b.m := b.vertex_injective (hroot.2.trans b.vertex_last.symm)
      have hbm : b.m = 1 := by
        have := congrArg Fin.val hr0; have := congrArg Fin.val hrL
        simp [Fin.val_last] at *; omega
      have hcm : (b.compVec ν).m = 2 := by
        have hnorm : vecL1Norm ν = 0 := by
          rw [vecL1Norm_def]; exact Finset.sum_eq_zero fun i _ ↦ by
            rw [show i = r from Fin.ext (by have := i.2; omega), hνr]; rfl
        rw [m_compVec, hnorm]; omega
      have her' : ((b.compVec ν).eraseMax hv₁).IsCorona := by
        rw [show (b.compVec ν).eraseMax hv₁ = empty from
          eq_empty_iff_m_eq_one.mpr (by rw [m_eraseMax, hcm])]; exact isCorona_empty
      refine iff_of_true ⟨hv₁, her'⟩ fun ⟨_, _, hdisj⟩ ↦ ?_
      rcases hdisj with ⟨h2, _⟩ | ⟨h2, _⟩ <;> omega
    · rcases ((b.isFareyEdge_vertex r).treeLT_dichotomy hroot).1 with
          ⟨hLR, u', hu'_eq, hu'_lo⟩ | ⟨hRL, u', hu'_eq, hu'_up⟩
      · have hu'_b : u' ∈ b := by
          rcases b.mem_range_vertex_iff.mp ⟨r.succ, hu'_eq⟩ with h0 | hi | ⟨z, hz, hzeq⟩
          · exact absurd h0 (PosRatPair.toVertex_ne_zero u')
          · exact absurd hi (PosRatPair.toVertex_ne_infty u')
          · rwa [PosRatPair.toVertex_inj.mp hzeq] at hz
        have hu'_phi : u' ∈ (b.compVec ν).Phi := hphi_b ▸ hu'_b
        have hsucc_u' : (b.compVec ν).vertex ⟨j₁.1 + 1, by omega⟩ = (u' : FareyVertex) :=
          hsucc_c.trans hu'_eq
        have hj2_le : j₁.1 + 2 ≤ (b.compVec ν).m := by
          have := (interior_of_vertex_eq hsucc_u').2; dsimp at this; omega
        have hv_lo : v = u'.lowerChild := PosRatPair.toVertex_injective <| by
          ext <;> simp [hv_med, IsFareyEdge.mediant_x, IsFareyEdge.mediant_y, hu'_eq, hu'_lo,
            PosRatPair.lowerChild_x, PosRatPair.lowerChild_y, add_comm]
        have hphi_drop : ((b.compVec ν).eraseMax hv₁).Phi = (b.compVec ν).Phi.erase u' := by
          rw [hphi_b]; subst hv_lo; exact phi_eraseMax_of_lowerChild hphi_b hu'_b hv₁
        let c' := (b.compVec ν).eraseMax hv₁
        have hm_c' : c'.m = (b.compVec ν).m - 1 := m_eraseMax hv₁
        let j' : Fin (c'.m + 1) := ⟨j₁.1, by omega⟩
        have hj'_eq : c'.vertex j' = (u' : FareyVertex) :=
          (vertex_eraseMax hv₁ hj₁ j').trans (by
            simp only [j', lt_self_iff_false, ↓reduceIte]; exact hsucc_u')
        have hj'_prev : c'.vertex ⟨j₁.1 - 1, by omega⟩ =
            (b.compVec ν).vertex ⟨j₁.1 - 1, by omega⟩ :=
          (vertex_eraseMax hv₁ hj₁ ⟨j₁.1 - 1, by change _ < c'.m + 1; omega⟩).trans
            (congrArg (b.compVec ν).vertex (Fin.ext (by dsimp; split_ifs <;> omega)))
        have hj'_next : c'.vertex ⟨j₁.1 + 1, by omega⟩ =
            (b.compVec ν).vertex ⟨j₁.1 + 2, by omega⟩ :=
          (vertex_eraseMax hv₁ hj₁ ⟨j₁.1 + 1, by change _ < c'.m + 1; omega⟩).trans
            (congrArg (b.compVec ν).vertex (Fin.ext (by dsimp; split_ifs <;> omega)))
        have hu'_not_max : u' ∉ c'.maxSet := by
          rw [mem_maxSet]; rintro ⟨_, hup, _⟩
          exact hup ((mem_eraseMax hv₁).mpr ⟨fun heq ↦
            ((PosRatPair.lowerChild_lt u').trans (PosRatPair.lt_upperChild u')).ne'
              (hv_lo ▸ heq), (mem_Phi.mp hu'_phi).2.1⟩)
        have hstar_iff : c'.IsStarSet ↔
            2 * ((b.compVec ν).vertex ⟨j₁.1 + 1, by omega⟩).x =
              ((b.compVec ν).vertex ⟨j₁.1 + 2, by omega⟩).x +
                ((b.compVec ν).vertex ⟨j₁.1 - 1, by omega⟩).x ∧
            2 * ((b.compVec ν).vertex ⟨j₁.1 + 1, by omega⟩).y =
              ((b.compVec ν).vertex ⟨j₁.1 + 2, by omega⟩).y +
                ((b.compVec ν).vertex ⟨j₁.1 - 1, by omega⟩).y := by
          rw [isStarSet_eraseMax_of_dropPhi hstar₁ hv₁ hj₁ (hpred_c ▸ hmin_b r.castSucc)
            (hsucc_c ▸ hmin_b r.succ) hphi_drop hu'_not_max hj_bd.1
            (by change j₁.1 < c'.m; omega) hj'_eq, hj'_eq]
          change 2 * (u' : FareyVertex).x =
              (c'.vertex ⟨j₁.1 - 1, by omega⟩).x + (c'.vertex ⟨j₁.1 + 1, by omega⟩).x ∧
            2 * (u' : FareyVertex).y =
              (c'.vertex ⟨j₁.1 - 1, by omega⟩).y + (c'.vertex ⟨j₁.1 + 1, by omega⟩).y ↔ _
          rw [hj'_prev, hj'_next, hsucc_u',
            add_comm ((b.compVec ν).vertex ⟨j₁.1 - 1, _⟩).x,
            add_comm ((b.compVec ν).vertex ⟨j₁.1 - 1, _⟩).y]
        have hcor_iff := cor_of_drop hu'_b hphi_drop hstar_iff
        have hlt_12 : ((b.compVec ν).vertex ⟨j₁.1 - 1, by omega⟩).TreeLT
            ((b.compVec ν).vertex ⟨j₁.1 + 1, by omega⟩) := by rw [hpred_c, hsucc_c]; exact hLR
        have hlt_23 : ((b.compVec ν).vertex ⟨j₁.1 + 1, by omega⟩).TreeLT
            ((b.compVec ν).vertex ⟨j₁.1 + 2, by omega⟩) :=
          (((b.compVec ν).mem_Phi_iff_adjacent_treeLT
            (Phi_subset _ hu'_phi) hsucc_u').mp hu'_phi).1.2
        refine ⟨fun ⟨_, hc'⟩ ↦ ?_, fun hnot ↦ ⟨hv₁, ?_⟩⟩
        · obtain ⟨hcol, hu'_cl⟩ := hcor_iff.mp hc'
          rintro ⟨_, _, ⟨_, hRL', _, _⟩ | ⟨_, _, _, hncol | ⟨w', _, hweq, hw'_ncl⟩⟩⟩
          · exact FareyVertex.treeLT_asymm hlt_12 hRL'
          · exact hncol hcol
          · exact hw'_ncl (PosRatPair.toVertex_injective (hweq.trans hsucc_u') ▸ hu'_cl)
        · apply hcor_iff.mpr; by_contra hnand; rw [not_and_or] at hnand
          exact hnot ⟨hpred_c ▸ hmin_b r.castSucc, hsucc_c ▸ hmin_b r.succ,
            .inr ⟨hj2_le, hlt_12, hlt_23,
              hnand.elim .inl fun hu'_ncl ↦ .inr ⟨u', hu'_phi, hsucc_u'.symm, hu'_ncl⟩⟩⟩
      · have hu'_b : u' ∈ b := by
          rcases b.mem_range_vertex_iff.mp ⟨r.castSucc, hu'_eq⟩ with h0 | hi | ⟨z, hz, hzeq⟩
          · exact absurd h0 (PosRatPair.toVertex_ne_zero u')
          · exact absurd hi (PosRatPair.toVertex_ne_infty u')
          · rwa [PosRatPair.toVertex_inj.mp hzeq] at hz
        have hu'_phi : u' ∈ (b.compVec ν).Phi := hphi_b ▸ hu'_b
        have hpred_u' : (b.compVec ν).vertex ⟨j₁.1 - 1, by omega⟩ =
            (u' : FareyVertex) := hpred_c.trans hu'_eq
        have hj2_ge : 2 ≤ j₁.1 := by
          have := (interior_of_vertex_eq hpred_u').1; dsimp at this; omega
        have hv_up : v = u'.upperChild := PosRatPair.toVertex_injective <| by
          ext <;> simp [hv_med, IsFareyEdge.mediant_x, IsFareyEdge.mediant_y, hu'_eq, hu'_up,
            PosRatPair.upperChild_x, PosRatPair.upperChild_y]
        have hphi_drop : ((b.compVec ν).eraseMax hv₁).Phi = (b.compVec ν).Phi.erase u' := by
          rw [hphi_b]; subst hv_up; exact phi_eraseMax_of_upperChild hphi_b hu'_b hv₁
        let c' := (b.compVec ν).eraseMax hv₁
        have hm_c' : c'.m = (b.compVec ν).m - 1 := m_eraseMax hv₁
        let j' : Fin (c'.m + 1) := ⟨j₁.1 - 1, by omega⟩
        have hj'_eq : c'.vertex j' = (u' : FareyVertex) :=
          (vertex_eraseMax hv₁ hj₁ j').trans (by
            simp only [j', show j₁.1 - 1 < j₁.1 by omega, ↓reduceIte]; exact hpred_u')
        have hj'_prev : c'.vertex ⟨j₁.1 - 2, by omega⟩ =
            (b.compVec ν).vertex ⟨j₁.1 - 2, by omega⟩ :=
          (vertex_eraseMax hv₁ hj₁ ⟨j₁.1 - 2, by change _ < c'.m + 1; omega⟩).trans
            (congrArg (b.compVec ν).vertex (Fin.ext (by dsimp; split_ifs <;> omega)))
        have hj'_next : c'.vertex ⟨j₁.1, by omega⟩ =
            (b.compVec ν).vertex ⟨j₁.1 + 1, by omega⟩ :=
          (vertex_eraseMax hv₁ hj₁ ⟨j₁.1, by change _ < c'.m + 1; omega⟩).trans
            (congrArg (b.compVec ν).vertex (Fin.ext (by dsimp; split_ifs <;> omega)))
        have hu'_not_max : u' ∉ c'.maxSet := by
          rw [mem_maxSet]; rintro ⟨_, _, hlo⟩
          exact hlo ((mem_eraseMax hv₁).mpr ⟨fun heq ↦
            ((PosRatPair.lowerChild_lt u').trans (PosRatPair.lt_upperChild u')).ne
              (hv_up ▸ heq), (mem_Phi.mp hu'_phi).2.2⟩)
        have hstar_iff : c'.IsStarSet ↔
            2 * ((b.compVec ν).vertex ⟨j₁.1 - 1, by omega⟩).x =
              ((b.compVec ν).vertex ⟨j₁.1 + 1, by omega⟩).x +
                ((b.compVec ν).vertex ⟨j₁.1 - 2, by omega⟩).x ∧
            2 * ((b.compVec ν).vertex ⟨j₁.1 - 1, by omega⟩).y =
              ((b.compVec ν).vertex ⟨j₁.1 + 1, by omega⟩).y +
                ((b.compVec ν).vertex ⟨j₁.1 - 2, by omega⟩).y := by
          rw [isStarSet_eraseMax_of_dropPhi hstar₁ hv₁ hj₁ (hpred_c ▸ hmin_b r.castSucc)
            (hsucc_c ▸ hmin_b r.succ) hphi_drop hu'_not_max (by dsimp [j']; omega)
            (by change j₁.1 - 1 < c'.m; omega) hj'_eq, hj'_eq]; dsimp only [j']
          rw [show (⟨j₁.1 - 1 - 1, by omega⟩ : Fin (c'.m + 1)) = ⟨j₁.1 - 2, by omega⟩ from
              Fin.ext (by dsimp; omega),
            show (⟨j₁.1 - 1 + 1, by omega⟩ : Fin (c'.m + 1)) = ⟨j₁.1, by omega⟩ from
              Fin.ext (by dsimp; omega),
            hj'_prev, hj'_next, hpred_u',
            add_comm ((b.compVec ν).vertex ⟨j₁.1 - 2, _⟩).x,
            add_comm ((b.compVec ν).vertex ⟨j₁.1 - 2, _⟩).y]
        have hcor_iff := cor_of_drop hu'_b hphi_drop hstar_iff
        have hlt_21 : ((b.compVec ν).vertex ⟨j₁.1 + 1, by omega⟩).TreeLT
            ((b.compVec ν).vertex ⟨j₁.1 - 1, by omega⟩) := by rw [hpred_c, hsucc_c]; exact hRL
        have hlt_10 : ((b.compVec ν).vertex ⟨j₁.1 - 1, by omega⟩).TreeLT
            ((b.compVec ν).vertex ⟨j₁.1 - 2, by omega⟩) :=
          (((b.compVec ν).mem_Phi_iff_adjacent_treeLT
            (Phi_subset _ hu'_phi) hpred_u').mp hu'_phi).2.2
        refine ⟨fun ⟨_, hc'⟩ ↦ ?_, fun hnot ↦ ⟨hv₁, ?_⟩⟩
        · obtain ⟨hcol, hu'_cl⟩ := hcor_iff.mp hc'
          rintro ⟨_, _, ⟨_, _, _, hncol | ⟨u, _, hueq, hu_ncl⟩⟩ | ⟨_, hLR', _, _⟩⟩
          · exact hncol hcol
          · exact hu_ncl (PosRatPair.toVertex_injective (hueq.trans hpred_u') ▸ hu'_cl)
          · exact FareyVertex.treeLT_asymm hlt_21 hLR'
        · apply hcor_iff.mpr; by_contra hnand; rw [not_and_or] at hnand
          exact hnot ⟨hpred_c ▸ hmin_b r.castSucc, hsucc_c ▸ hmin_b r.succ,
            .inl ⟨hj2_ge, hlt_21, hlt_10,
              hnand.elim .inl fun hu'_ncl ↦ .inr ⟨u', hu'_phi, hpred_u'.symm, hu'_ncl⟩⟩⟩

private lemma not_isStarSet_of_one_left {d : IdealSet} (h1 : PosRatPair.one ∈ d)
    (hlo : PosRatPair.one.lowerChild ∉ d) (hup : PosRatPair.one.upperChild ∈ d)
    (hmid : (⟨2, 3, by decide, by decide, by decide⟩ : PosRatPair) ∈ d)
    (hmin : ∀ z ∈ d, PosRatPair.one ≤ z) : ¬ d.IsStarSet := by
  intro hd
  obtain ⟨k, hk⟩ := d.mem_range_vertex_iff.mpr (.inr (.inr ⟨.one, h1, rfl⟩))
  obtain ⟨hk0, hkm⟩ := interior_of_vertex_eq hk
  have hk1 : k.1 = 1 := by
    simpa using vertex_adj_of_no_between (c := d) (j₁ := 0) (j₂ := k) (Fin.lt_def.mpr hk0)
      fun z hz ⟨_, hlt⟩ ↦ not_lt_of_ge (hmin z hz) (PosRatPair.toVertex_lt_toVertex.mp (hk ▸ hlt))
  have hdm : 2 < d.m := by
    obtain ⟨ku, hku⟩ := d.mem_range_vertex_iff.mpr
      (.inr (.inr ⟨PosRatPair.one.upperChild, hup, rfl⟩))
    have hlt : k < ku := d.strictMono_vertex.lt_iff_lt.mp
      (by rw [hk, hku, PosRatPair.toVertex_lt_toVertex]; exact PosRatPair.lt_upperChild .one)
    have := (interior_of_vertex_eq hku).2; omega
  rcases ((isStarSet_iff_mem d).mp hd) k hk0 hkm .one h1 hk with hmax | hphi | ⟨hx, hy⟩
  · exact (mem_maxSet.mp hmax).2.1 hup
  · exact hlo (mem_Phi.mp hphi).2.2
  · have hv0 : d.vertex ⟨k.1 - 1, by omega⟩ = FareyVertex.zero := by
      rw [show (⟨k.1 - 1, by omega⟩ : Fin (d.m + 1)) = 0 from Fin.ext (by dsimp; omega)]
      exact d.vertex_zero
    rw [hv0] at hx hy; simp at hx hy
    have hv2 : d.vertex ⟨2, by omega⟩ = (⟨1, 2, by decide⟩ : FareyVertex) := by
      rw [show (⟨2, by omega⟩ : Fin (d.m + 1)) = ⟨k.1 + 1, by omega⟩ from Fin.ext (by dsimp; omega)]
      ext <;> dsimp <;> omega
    have hk_eq : d.vertex ⟨1, by omega⟩ = (PosRatPair.one : FareyVertex) := by
      rw [show (⟨1, by omega⟩ : Fin (d.m + 1)) = k from Fin.ext hk1.symm]; exact hk
    exact notMem_of_between_edge (c := d) (i := ⟨1, by omega⟩)
      (u := ⟨2, 3, by decide, by decide, by decide⟩)
      (by rw [Fin.castSucc_mk, hk_eq]; decide) (by rw [Fin.succ_mk, hv2]; decide) hmid

/-- Counterexample at $m = 10$ to the unguarded literal statement of (7.2)
(`arXiv:2105.14537v2`, `fib.tex:2872–2887`): for $b = \mathrm{root} \circ (0, -1) \in \mathcal{K}_5$
and $c = b \circ 0 \in \mathcal{K}_{10}$, the maximal point $v = (3, 1) = c_1 \in c^{\max}$ has
$v \notin \cl(c)$ ($c \setminus \{v\} \notin \mathcal{K}_9$), yet neither unguarded exception clause
of (7.2) holds because $c_2 = (2, 1) \in c^{\min}$ is collinear with $c_0 = (1, 0)$ and
$c_3 = (3, 2)$, failing closedness solely because $(2, 1) \notin \cl(\Phi c) = \cl(b)$. -/
theorem eq72_counterexample :
    ∃ (c : IdealSet) (_ : c.IsCorona) (v : PosRatPair) (hv : v ∈ c.maxSet)
      (j : Fin (c.m + 1)) (hj : c.vertex j = (v : FareyVertex)),
      c.m = 10 ∧ v ∉ c.closedMax ∧ ¬ (c.eraseMax hv).IsCorona ∧
      ¬ (let j_pred : Fin (c.m + 1) := ⟨j.1 - 1, by have := j.2; omega⟩
         let j_succ : Fin (c.m + 1) := ⟨j.1 + 1, by have := (interior_of_vertex_eq hj).2; omega⟩
         c.vertex j_pred ∈ c.minSet ∧ c.vertex j_succ ∈ c.minSet ∧
           ((∃ _ : 2 ≤ j.1,
               let j_pred2 : Fin (c.m + 1) := ⟨j.1 - 2, by have := j.2; omega⟩
               (c.vertex j_succ).TreeLT (c.vertex j_pred) ∧
               (c.vertex j_pred).TreeLT (c.vertex j_pred2) ∧
               ¬ (2 * (c.vertex j_pred).x = (c.vertex j_succ).x + (c.vertex j_pred2).x ∧
                  2 * (c.vertex j_pred).y = (c.vertex j_succ).y + (c.vertex j_pred2).y)) ∨
            (∃ _ : j.1 + 2 ≤ c.m,
               let j_succ2 : Fin (c.m + 1) := ⟨j.1 + 2, by omega⟩
               (c.vertex j_pred).TreeLT (c.vertex j_succ) ∧
               (c.vertex j_succ).TreeLT (c.vertex j_succ2) ∧
               ¬ (2 * (c.vertex j_succ).x = (c.vertex j_succ2).x + (c.vertex j_pred).x ∧
                  2 * (c.vertex j_succ).y = (c.vertex j_succ2).y + (c.vertex j_pred).y)))) := by
  have hm_r : root.m = 2 := m_root
  let r0 : Fin root.m := ⟨0, by omega⟩; let r1 : Fin root.m := ⟨1, by omega⟩
  let rk1 : Fin (root.m + 1) := ⟨1, by omega⟩
  let ν₀ : Fin root.m → ℤ := fun i ↦ if i.1 = 0 then 0 else -1
  obtain ⟨b, hb_def⟩ : ∃ b, root.compVec ν₀ = b := ⟨_, rfl⟩
  obtain ⟨c, hc_def⟩ : ∃ c, b.compVec 0 = c := ⟨_, rfl⟩
  have hb_cor : b.IsCorona := hb_def ▸ (isCorona_compVec_iff root ν₀).mpr isCorona_root
  have hc_cor : c.IsCorona := hc_def ▸ (isCorona_compVec_iff b 0).mpr hb_cor
  have huniv : (Finset.univ : Finset (Fin root.m)) = {r0, r1} := by
    ext i; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff,
      Fin.ext_iff]; dsimp [r0, r1]; have := i.2; omega
  have hr01 : r0 ≠ r1 := fun h ↦ by have := congrArg Fin.val h; dsimp [r0, r1] at this; omega
  have hnorm : vecL1Norm ν₀ = 1 := by
    rw [vecL1Norm_def, huniv, Finset.sum_pair hr01]; simp [ν₀, r0, r1]
  have hb_m : b.m = 5 := by rw [← hb_def, m_compVec, hnorm, hm_r]
  have hc_m : c.m = 10 := by rw [← hc_def, m_compVec, hb_m, vecL1Norm_def]; simp
  let u : PosRatPair := ⟨2, 1, by decide, Nat.one_pos, by decide⟩
  let v : PosRatPair := ⟨3, 1, by decide, Nat.one_pos, by decide⟩
  let p32 : PosRatPair := ⟨3, 2, by decide, by decide, by decide⟩
  have hr1 : root.vertex rk1 = (PosRatPair.one : FareyVertex) := by
    obtain ⟨k, hk⟩ := root.mem_range_vertex_iff.mpr (.inr (.inr ⟨.one, mem_root.mpr rfl, rfl⟩))
    obtain ⟨hk0, hkm⟩ := interior_of_vertex_eq hk
    rw [show rk1 = k from Fin.ext (by dsimp [rk1]; omega)]; exact hk
  have hw0 : PosRatPair.one ∈ (intIdeal (0 : ℤ)).maxSet := by
    rw [maxSet_intIdeal_nonneg le_rfl, Finset.mem_singleton]; ext <;> simp
  have hu_act : PosRatPair.one.act (root.edgeMat r0) = u := by
    rw [one_act_edgeMat]; ext <;> (
      simp only [IsFareyEdge.mediant_x, IsFareyEdge.mediant_y]
      rw [show r0.castSucc = 0 from rfl, root.vertex_zero, show r0.succ = rk1 from rfl, hr1]; rfl)
  have hu_b : u ∈ b := by
    rw [← hb_def, ← hu_act, compVec_def]
    exact mem_comp_iff.mpr (.inr ⟨r0, .one, one_mem_intIdeal _, rfl⟩)
  obtain ⟨kb, hkb⟩ := b.mem_range_vertex_iff.mpr (.inr (.inr ⟨u, hu_b, rfl⟩))
  have ⟨hnb_b1, hnb_b2⟩ : b.vertex ⟨kb.1 - 1, by have := kb.2; omega⟩ = root.vertex r0.castSucc ∧
      b.vertex ⟨kb.1 + 1, by have := (interior_of_vertex_eq hkb).2; omega⟩ = root.vertex r0.succ :=
    by subst hb_def; exact (compVec_slot_neighbors ν₀ r0 hw0
        (hkb.trans (congrArg _ hu_act.symm))).1 rfl
  have hkb1 : kb.1 = 1 := by
    have h0 := b.vertex_injective (hnb_b1.trans (root.vertex_zero.trans b.vertex_zero.symm))
    have := (interior_of_vertex_eq hkb).1; have := congrArg Fin.val h0; dsimp at this; omega
  have hb1 : b.vertex ⟨1, by omega⟩ = (u : FareyVertex) :=
    (congrArg b.vertex (Fin.ext hkb1.symm)).trans hkb
  have hb2 : b.vertex ⟨2, by omega⟩ = (PosRatPair.one : FareyVertex) := by
    have := (interior_of_vertex_eq hkb).2
    rw [show (⟨2, by omega⟩ : Fin (b.m + 1)) = ⟨kb.1 + 1, by omega⟩ from
      Fin.ext (by dsimp; omega), hnb_b2]; exact hr1
  have hv_act : PosRatPair.one.act (b.edgeMat ⟨0, by omega⟩) = v := by
    rw [one_act_edgeMat]; ext <;> (
      simp only [IsFareyEdge.mediant_x, IsFareyEdge.mediant_y]
      rw [show (⟨0, _⟩ : Fin b.m).castSucc = 0 from rfl, b.vertex_zero,
        show (⟨0, _⟩ : Fin b.m).succ = ⟨1, by omega⟩ from rfl, hb1]; rfl)
  have hv_c : v ∈ c := by
    rw [← hc_def, ← hv_act, compVec_def]
    exact mem_comp_iff.mpr (.inr ⟨⟨0, by omega⟩, .one, one_mem_intIdeal 0, rfl⟩)
  obtain ⟨j, hj⟩ := c.mem_range_vertex_iff.mpr (.inr (.inr ⟨v, hv_c, rfl⟩))
  have ⟨hnb_c01, hnb_c02⟩ :
      c.vertex ⟨j.1 - 1, by have := j.2; omega⟩ = b.vertex (⟨0, by omega⟩ : Fin b.m).castSucc ∧
      c.vertex ⟨j.1 + 1, by have := (interior_of_vertex_eq hj).2; omega⟩ =
        b.vertex (⟨0, by omega⟩ : Fin b.m).succ := by
    subst hc_def; exact (compVec_slot_neighbors 0 ⟨0, by omega⟩ hw0
      (hj.trans (congrArg _ hv_act.symm))).1 rfl
  have hj1 : j.1 = 1 := by
    have h0 := c.vertex_injective (hnb_c01.trans (b.vertex_zero.trans c.vertex_zero.symm))
    have := (interior_of_vertex_eq hj).1; have := congrArg Fin.val h0; dsimp at this; omega
  have hc2 : c.vertex ⟨2, by omega⟩ = (u : FareyVertex) := by
    have := (interior_of_vertex_eq hj).2
    rw [show (⟨2, by omega⟩ : Fin (c.m + 1)) = ⟨j.1 + 1, by omega⟩ from
      Fin.ext (by dsimp; omega), hnb_c02]; exact hb1
  have hp32_act : PosRatPair.one.act (b.edgeMat ⟨1, by omega⟩) = p32 := by
    rw [one_act_edgeMat]; ext <;> (
      simp only [IsFareyEdge.mediant_x, IsFareyEdge.mediant_y]
      rw [show (⟨1, _⟩ : Fin b.m).castSucc = ⟨1, by omega⟩ from rfl, hb1,
        show (⟨1, _⟩ : Fin b.m).succ = ⟨2, by omega⟩ from rfl, hb2]; rfl)
  have hp32_c : p32 ∈ c := by
    rw [← hc_def, ← hp32_act, compVec_def]
    exact mem_comp_iff.mpr (.inr ⟨⟨1, by omega⟩, .one, one_mem_intIdeal 0, rfl⟩)
  obtain ⟨j₃, hj₃⟩ := c.mem_range_vertex_iff.mpr (.inr (.inr ⟨p32, hp32_c, rfl⟩))
  have hnb_c11 : c.vertex ⟨j₃.1 - 1, by have := j₃.2; omega⟩ =
      b.vertex (⟨1, by omega⟩ : Fin b.m).castSucc := by
    subst hc_def; exact ((compVec_slot_neighbors 0 ⟨1, by omega⟩ hw0
      (hj₃.trans (congrArg _ hp32_act.symm))).1 rfl).1
  have hj₃3 : j₃.1 = 3 := by
    have h2 := c.vertex_injective (hnb_c11.trans (hb1.trans hc2.symm))
    have := congrArg Fin.val h2; dsimp at this; omega
  have hc3 : c.vertex ⟨3, by omega⟩ = (p32 : FareyVertex) :=
    (congrArg c.vertex (Fin.ext hj₃3.symm)).trans hj₃
  have hv_max : v ∈ c.maxSet := by
    have hxy : 0 < (c.vertex j).x ∧ 0 < (c.vertex j).y := by rw [hj]; exact ⟨v.x_pos, v.y_pos⟩
    rw [show v = ⟨(c.vertex j).x, (c.vertex j).y, hxy.1, hxy.2, (c.vertex j).coprime⟩ from
      PosRatPair.ext (by simp [hj]) (by simp [hj])]
    exact mem_maxSet_of_interior_add (c := c) (i := j) (by omega) (by omega) hxy (by
      rw [hj, show (⟨j.1 - 1, _⟩ : Fin (c.m + 1)) = 0 from Fin.ext (by dsimp; omega), c.vertex_zero,
        show (⟨j.1 + 1, _⟩ : Fin (c.m + 1)) = ⟨2, by omega⟩ from Fin.ext (by dsimp; omega), hc2]
      decide)
  have hr1_succ : r1.succ = Fin.last root.m := Fin.ext rfl
  have hlo1 := (PosRatPair.lowerVertex_eq_zero_iff .one).mpr rfl
  have hup1 := (PosRatPair.upperVertex_eq_infty_iff .one).mpr rfl
  have hu_ncl : u ∉ b.closedMax := by
    rw [mem_closedMax]; rintro ⟨hu_max, hcor_b⟩
    refine not_isStarSet_of_one_left ?_ ?_ ?_ ?_ ?_ (isCorona_isStarSet hcor_b)
    · exact (mem_eraseMax hu_max).mpr ⟨by decide, by
        rw [← hb_def, compVec_def]; exact mem_comp_iff.mpr (.inl (mem_root.mpr rfl))⟩
    · exact fun hm ↦ ((mem_eraseMax hu_max).mp hm).1
        (by ext <;> simp [u, PosRatPair.lowerChild_x, PosRatPair.lowerChild_y, hlo1])
    · refine (mem_eraseMax hu_max).mpr ⟨fun h ↦ by
        have := congrArg PosRatPair.x h; simp [u, PosRatPair.upperChild_x, hup1] at this, ?_⟩
      rw [← hb_def, compVec_def]; refine mem_comp_iff.mpr (.inr ⟨r1, .one, one_mem_intIdeal _, ?_⟩)
      rw [one_act_edgeMat]; ext <;> (
        simp only [IsFareyEdge.mediant_x, IsFareyEdge.mediant_y, PosRatPair.upperChild_x,
          PosRatPair.upperChild_y, hup1]
        rw [show r1.castSucc = rk1 from rfl, hr1, hr1_succ, root.vertex_last]; rfl)
    · refine (mem_eraseMax hu_max).mpr ⟨by decide, ?_⟩
      rw [← hb_def, compVec_def]; refine mem_comp_iff.mpr (.inr ⟨r1, u, ?_, ?_⟩)
      · simp only [ν₀, r1, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
        rw [mem_intIdeal_nonpos (by omega)]; decide
      · ext <;> apply Int.ofNat_inj.mp <;> (
          simp only [PosRatPair.act_x, PosRatPair.act_y, edgeMat_00, edgeMat_01, edgeMat_10,
            edgeMat_11]
          rw [show r1.castSucc = rk1 from rfl, hr1, hr1_succ, root.vertex_last]; decide)
    · intro z hz; obtain ⟨hz_ne, hzb⟩ := (mem_eraseMax hu_max).mp hz
      rw [← hb_def, compVec_def, mem_comp_iff] at hzb; rcases hzb with hzr | ⟨r, q, hq, rfl⟩
      · rw [mem_root.mp hzr]
      · rcases Finset.mem_insert.mp (huniv ▸ Finset.mem_univ r) with rfl | hr1_mem
        · simp only [ν₀, r0, ↓reduceIte, intIdeal_zero, mem_root] at hq; subst hq
          exact absurd hu_act hz_ne
        · rw [Finset.mem_singleton.mp hr1_mem]; exact (PosRatPair.toVertex_lt_toVertex.mp
            (hr1 ▸ show root.vertex rk1 < _ from (between_edge_of_mem_act root r1 q).1)).le
  have hc_phi : c.Phi = b.carrier := hc_def ▸ Phi_compVec b 0
  have hu_lo : u = PosRatPair.one.lowerChild := by
    ext <;> simp [u, PosRatPair.lowerChild_x, PosRatPair.lowerChild_y, hlo1]
  have hv_ncl : v ∉ c.closedMax := by
    rw [mem_closedMax_iff hc_cor hv_max hj]; push Not
    refine ⟨?_, ?_, .inr ⟨by omega, ?_, ?_, .inr ⟨u, hc_phi ▸ hu_b, ?_, ?_⟩⟩⟩
    · rw [show (⟨j.1 - 1, _⟩ : Fin (c.m + 1)) = 0 from Fin.ext (by dsimp; omega), c.vertex_zero]
      exact c.zero_mem_minSet
    · rw [show (⟨j.1 + 1, _⟩ : Fin (c.m + 1)) = ⟨2, by omega⟩ from Fin.ext (by dsimp; omega),
        hc2, toVertex_mem_minSet_iff, hc_phi]; exact hu_b
    · rw [show (⟨j.1 - 1, _⟩ : Fin (c.m + 1)) = 0 from Fin.ext (by dsimp; omega), c.vertex_zero,
        show (⟨j.1 + 1, _⟩ : Fin (c.m + 1)) = ⟨2, by omega⟩ from Fin.ext (by dsimp; omega), hc2]
      exact ((PosRatPair.lowerVertex_eq_zero_iff u).mpr rfl) ▸ u.lowerVertex_treeLT
    · rw [show (⟨j.1 + 1, _⟩ : Fin (c.m + 1)) = ⟨2, by omega⟩ from Fin.ext (by dsimp; omega), hc2,
        show (⟨j.1 + 2, _⟩ : Fin (c.m + 1)) = ⟨3, by omega⟩ from Fin.ext (by dsimp; omega), hc3,
        FareyVertex.treeLT_def, FareyVertex.coe_treeLE_coe, PosRatPair.treeLE_def]
      have hup_u : u.upperVertex = (PosRatPair.one : FareyVertex) :=
        hu_lo ▸ PosRatPair.upperVertex_lowerChild .one
      refine ⟨⟨1, ?_⟩, by decide⟩; rw [show p32 = u.upperChild by
        ext <;> simp [p32, u, PosRatPair.upperChild_x, PosRatPair.upperChild_y, hup_u]]
      exact PosRatPair.mother_upperChild u
    · rw [show (⟨j.1 + 1, _⟩ : Fin (c.m + 1)) = ⟨2, by omega⟩ from Fin.ext (by dsimp; omega), hc2]
    · rwa [show phiIdeal (isCorona_isStarSet hc_cor) = b from IdealSet.ext hc_phi]
  refine ⟨c, hc_cor, v, hv_max, j, hj, hc_m, hv_ncl,
    fun hcor ↦ hv_ncl (mem_closedMax.mpr ⟨hv_max, hcor⟩), ?_⟩
  rintro ⟨_, _, ⟨h2, _⟩ | ⟨_, _, _, hncol⟩⟩ <;> [omega; refine hncol ?_]
  rw [show (⟨j.1 + 1, _⟩ : Fin (c.m + 1)) = ⟨2, by omega⟩ from Fin.ext (by dsimp; omega), hc2,
    show (⟨j.1 + 2, _⟩ : Fin (c.m + 1)) = ⟨3, by omega⟩ from Fin.ext (by dsimp; omega), hc3,
    show (⟨j.1 - 1, _⟩ : Fin (c.m + 1)) = 0 from Fin.ext (by dsimp; omega), c.vertex_zero]; decide
end IdealSet
end Papers.arxiv_2105_14537
