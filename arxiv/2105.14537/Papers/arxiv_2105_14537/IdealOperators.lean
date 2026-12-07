module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shai Haran,
"Meditations on the Farey Fractal", arXiv:2105.14537 (v2),
https://arxiv.org/abs/2105.14537. Original paper copyright (c) 2021 Shai Haran,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Mathlib.GroupTheory.FreeAbelianGroup
public import Papers.arxiv_2105_14537.IdealExtrema

import Mathlib.Tactic

/-!
# Creation, Annihilation, and Number Operators and Planar Operad Structure

Formalization of Section 5.1 ((5.7)--(5.10)) and Section 5.2
(Proposition 1) of Shai Haran, *Meditations on the Farey Fractal* (`arXiv:2105.14537v2`).

## Main declarations

- `IdealSet.insertMediant`, `IdealSet.IdealDeg`, `IdealSet.creationOp`,
  `IdealSet.annihilationOp`, `IdealSet.dOp`, `IdealSet.numberOp`, `IdealSet.numberOp_of`:
  degree-graded $\lideal$-sets $\mathcal{C}_m$, mediant insertion $c \cup \{c_i + c_{i+1}\}$,
  creation $d^\star$, annihilation $d$, and diagonalization
  $N[c] = (m - \#c^{\max}) \cdot [c]$ ((5.7)--(5.10)).
- `PosRatPair.upperChild_act`, `PosRatPair.lowerChild_act`,
  `PosRatPair.mother_act_of_ne_one`, `PosRatPair.treeLE_act`: right $\mathrm{SL}_2(\mathbb{N})$
  equivariance of offsprings, mother, and tree partial order.
- `IdealSet.edgeMat`, `IdealSet.comp`, `IdealSet.compEdgeEquiv`, `IdealSet.edgeMat_comp`,
  `IdealSet.comp_assoc`, `IdealSet.empty_comp`, `IdealSet.comp_empty`: planar operad
  composition $c \circ b$, associativity, and unit laws (Proposition 1), with unit and root
  checks cross-referencing `IdealSet.m_empty`, `IdealSet.m_root`, `IdealSet.Phi_empty`, and
  `IdealSet.Phi_root`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_14537

namespace IdealSet

/-! ### Part 1: Mediant Insertion, Creation, Annihilation, and Number Operators -/

private lemma mem_vertexList_iff (c : IdealSet) (x : FareyVertex) :
    x ∈ c.vertexList ↔
      x = FareyVertex.zero ∨ x = FareyVertex.infty ∨ ∃ v ∈ c, (v : FareyVertex) = x := by
  simp only [vertexList_def, List.mem_cons, List.mem_append, List.mem_map,
    List.mem_nil_iff, or_false, mem_sortedList]
  exact or_congr_right or_comm

private lemma notMem_of_between_edge {c : IdealSet} {i : Fin c.m} {u : PosRatPair}
    (h1 : c.vertex i.castSucc < (u : FareyVertex))
    (h2 : (u : FareyVertex) < c.vertex i.succ) : u ∉ c := by
  intro hu; rcases c.mem_range_vertex_iff.mpr (.inr (.inr ⟨_, hu, rfl⟩)) with ⟨k, hk⟩
  have : i.1 < k.1 := c.strictMono_vertex.lt_iff_lt.mp (hk ▸ h1)
  have : k.1 < i.1 + 1 := c.strictMono_vertex.lt_iff_lt.mp (hk ▸ h2); omega

private lemma toSL2Nat_mediant {u w : FareyVertex} (h : IsFareyEdge u w) :
    h.mediant.toSL2Nat = sl2NatEquivFareyEdge.symm ⟨(u, w), h⟩ := by
  have h1 : PosRatPair.one.act (sl2NatEquivFareyEdge.symm ⟨(u, w), h⟩) = h.mediant := by
    ext <;> apply Int.ofNat_inj.mp <;> simp
  rw [← h1, PosRatPair.toSL2Nat_one_act]

private lemma lowerVertex_mediant {u w : FareyVertex} (h : IsFareyEdge u w) :
    h.mediant.lowerVertex = u := by
  rw [PosRatPair.lowerVertex_def, toSL2Nat_mediant, FareyVertex.zero_act,
    sl2NatEquivFareyEdge.apply_symm_apply]

private lemma upperVertex_mediant {u w : FareyVertex} (h : IsFareyEdge u w) :
    h.mediant.upperVertex = w := by
  rw [PosRatPair.upperVertex_def, toSL2Nat_mediant, FareyVertex.infty_act,
    sl2NatEquivFareyEdge.apply_symm_apply]

lemma mediant_one_or_mother_mem (c : IdealSet) (i : Fin c.m) :
    (c.isFareyEdge_vertex i).mediant = PosRatPair.one ∨
      (c.isFareyEdge_vertex i).mediant.mother ∈ c := by
  by_cases h1 : (c.isFareyEdge_vertex i).mediant = PosRatPair.one
  · exact .inl h1
  · right; have hm := PosRatPair.toVertex_mother_of_ne_one h1
    rw [lowerVertex_mediant (c.isFareyEdge_vertex i),
      upperVertex_mediant (c.isFareyEdge_vertex i)] at hm
    have hmem : ∀ k : Fin (c.m + 1), ∀ v : PosRatPair, c.vertex k = (v : FareyVertex) → v ∈ c := by
      intro k v hk; rcases c.mem_range_vertex_iff.mp ⟨k, hk⟩ with h0 | hi | ⟨u, hu, hueq⟩
      · exact absurd h0 (PosRatPair.toVertex_ne_zero v)
      · exact absurd hi (PosRatPair.toVertex_ne_infty v)
      · rwa [PosRatPair.toVertex_inj.mp hueq] at hu
    split_ifs at hm <;> exact hmem _ _ hm.symm

/-- Subdividing the $i$-th boundary edge $[c_i, c_{i+1}]$ by inserting its mediant
$c_i + c_{i+1}$ into the $\lideal$-set $c$ ((5.7)). -/
@[expose] def insertMediant (c : IdealSet) (i : Fin c.m) : IdealSet :=
  c.insertMotherClosed (mediant_one_or_mother_mem c i)

@[simp] theorem mem_insertMediant {c : IdealSet} {i : Fin c.m} {v : PosRatPair} :
    v ∈ c.insertMediant i ↔ v = (c.isFareyEdge_vertex i).mediant ∨ v ∈ c :=
  mem_insertMotherClosed _

/-- The mediant $c_i + c_{i+1}$ of a boundary edge of $c$ does not belong to $c$. -/
theorem mediant_notMem (c : IdealSet) (i : Fin c.m) :
    (c.isFareyEdge_vertex i).mediant ∉ c :=
  notMem_of_between_edge (c.isFareyEdge_vertex i).lt_mediant (c.isFareyEdge_vertex i).mediant_lt

@[simp] theorem m_insertMediant (c : IdealSet) (i : Fin c.m) :
    (c.insertMediant i).m = c.m + 1 :=
  m_insertMotherClosed _ (mediant_notMem c i)

/-- The newly inserted mediant $c_i + c_{i+1}$ is $\unlhd$-maximal in $c \cup \{c_i + c_{i+1}\}$. -/
theorem mediant_mem_maxSet_insertMediant (c : IdealSet) (i : Fin c.m) :
    (c.isFareyEdge_vertex i).mediant ∈ (c.insertMediant i).maxSet := by
  set w := (c.isFareyEdge_vertex i).mediant
  rw [mem_maxSet]; refine ⟨mem_insertMediant.mpr (.inl rfl), ?_, ?_⟩
  · intro hup; rcases mem_insertMediant.mp hup with heq | hc
    · exact w.lt_upperChild.ne' heq
    · have hlt := w.upperChild.isFareyEdge_lower_upper.mediant_lt
      rw [PosRatPair.mediant_isFareyEdge_lower_upper, PosRatPair.upperVertex_upperChild,
        upperVertex_mediant (c.isFareyEdge_vertex i)] at hlt
      exact notMem_of_between_edge
        ((c.isFareyEdge_vertex i).lt_mediant.trans (PosRatPair.lt_upperChild w)) hlt hc
  · intro hlo; rcases mem_insertMediant.mp hlo with heq | hc
    · exact w.lowerChild_lt.ne heq
    · have hlt := w.lowerChild.isFareyEdge_lower_upper.lt_mediant
      rw [PosRatPair.mediant_isFareyEdge_lower_upper, PosRatPair.lowerVertex_lowerChild,
        lowerVertex_mediant (c.isFareyEdge_vertex i)] at hlt
      exact notMem_of_between_edge hlt ((PosRatPair.toVertex_lt_toVertex.mpr
        w.lowerChild_lt).trans (c.isFareyEdge_vertex i).mediant_lt) hc

@[simp] theorem eraseMax_insertMediant_mediant (c : IdealSet) (i : Fin c.m) :
    (c.insertMediant i).eraseMax (mediant_mem_maxSet_insertMediant c i) = c := by
  ext v; simp only [mem_carrier, mem_eraseMax, mem_insertMediant]
  exact ⟨fun ⟨hne, h⟩ ↦ h.resolve_left hne, fun hv ↦ ⟨fun h ↦ mediant_notMem c i (h ▸ hv), .inr hv⟩⟩

/-- Boundary vertex list of $c \cup \{c_i + c_{i+1}\}$ splits at position $i + 1$. -/
theorem vertexList_insertMediant (c : IdealSet) (i : Fin c.m) :
    (c.insertMediant i).vertexList =
      c.vertexList.take (i.1 + 1) ++ [((c.isFareyEdge_vertex i).mediant : FareyVertex)] ++
        c.vertexList.drop (i.1 + 1) := by
  set w : FareyVertex := ((c.isFareyEdge_vertex i).mediant : FareyVertex)
  set l := c.vertexList.take (i.1 + 1); set r := c.vertexList.drop (i.1 + 1)
  have hlen : c.vertexList.length = c.m + 1 := c.length_vertexList
  have hsplit : l ++ r = c.vertexList := List.take_append_drop (i.1 + 1) c.vertexList
  have hl_lt : ∀ x ∈ l, x < w := fun x hx ↦ by
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
    have hk_lt : k < i.1 + 1 := lt_of_lt_of_le hk (List.length_take_le _ _)
    rw [List.getElem_take]; change c.vertex ⟨k, by omega⟩ < w
    exact (c.strictMono_vertex.monotone (Fin.mk_le_mk.mpr (by omega : k ≤ i.1))).trans_lt
      (c.isFareyEdge_vertex i).lt_mediant
  have hr_gt : ∀ y ∈ r, w < y := fun y hy ↦ by
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hy
    have hk_lt : i.1 + 1 + k < c.vertexList.length := by rw [List.length_drop] at hk; omega
    rw [List.getElem_drop]; change w < c.vertex ⟨i.1 + 1 + k, by omega⟩
    exact (c.isFareyEdge_vertex i).mediant_lt.trans_le
      (c.strictMono_vertex.monotone (Fin.mk_le_mk.mpr (by omega : i.1 + 1 ≤ i.1 + 1 + k)))
  have htarget_sorted : (l ++ [w] ++ r).SortedLT := by
    rw [List.sortedLT_iff_pairwise, List.append_assoc]
    refine List.pairwise_append.mpr ⟨c.sortedLT_vertexList.pairwise.sublist (List.take_sublist _ _),
      List.pairwise_cons.mpr
        ⟨hr_gt, c.sortedLT_vertexList.pairwise.sublist (List.drop_sublist _ _)⟩,
      fun x hx y hy ↦ (List.mem_cons.mp hy).elim (· ▸ hl_lt x hx)
        (fun hyr ↦ (hl_lt x hx).trans (hr_gt y hyr))⟩
  refine List.SortedLT.eq_of_mem_iff (sortedLT_vertexList _) htarget_sorted fun x ↦ ?_
  have h1 : x ∈ (c.insertMediant i).vertexList ↔ x = w ∨ x ∈ c.vertexList := by
    simp only [mem_vertexList_iff, mem_insertMediant, w]
    exact ⟨fun h ↦ h.elim (.inr ∘ .inl) (·.elim (.inr ∘ .inr ∘ .inl) fun ⟨v, hv, hvx⟩ ↦
        hv.elim (fun hvw ↦ .inl (hvx ▸ congrArg _ hvw))
          (fun hvc ↦ .inr (.inr (.inr ⟨v, hvc, hvx⟩)))),
      fun h ↦ h.elim (fun hxw ↦ .inr (.inr ⟨_, .inl rfl, hxw.symm⟩))
        (·.elim .inl (·.elim (.inr ∘ .inl) fun ⟨v, hv, hvx⟩ ↦ .inr (.inr ⟨v, .inr hv, hvx⟩)))⟩
  exact h1.trans (by rw [← hsplit]; simp [List.mem_append]; tauto)

/-- Maximal leaves of $c \cup \{w\}$ where $w = c_i + c_{i+1}$ ((5.7)--(5.8)):
$w$ becomes maximal, while $w.\mathrm{mother}$ ceases to be maximal if it was in $c^{\max}$. -/
theorem maxSet_insertMediant (c : IdealSet) (i : Fin c.m) :
    (c.insertMediant i).maxSet =
      insert (c.isFareyEdge_vertex i).mediant
        (c.maxSet.erase (c.isFareyEdge_vertex i).mediant.mother) := by
  set w := (c.isFareyEdge_vertex i).mediant
  ext u; rw [mem_maxSet, Finset.mem_insert, Finset.mem_erase, mem_maxSet]
  constructor
  · rintro ⟨hu, hup, hlo⟩; rcases mem_insertMediant.mp hu with rfl | huc
    · exact .inl rfl
    · right
      have hw1 : w ≠ PosRatPair.one := fun h ↦ by
        have hmed : w ∈ c := h ▸ one_mem_of_nonempty ⟨u, huc⟩; exact mediant_notMem c i hmed
      refine ⟨fun hmo ↦ ?_, huc, fun h ↦ hup (mem_insertMediant.mpr (.inr h)),
        fun h ↦ hlo (mem_insertMediant.mpr (.inr h))⟩
      have hset : w ∈ ({z : PosRatPair | z ≠ .one ∧ z.mother = u} : Set PosRatPair) :=
        ⟨hw1, hmo.symm⟩
      rw [PosRatPair.setOf_ne_one_and_mother_eq] at hset
      rcases hset with h | h <;> [exact hup (mem_insertMediant.mpr (.inl h.symm));
        exact hlo (mem_insertMediant.mpr (.inl h.symm))]
  · rintro (rfl | ⟨hne_mo, huc, hup, hlo⟩)
    · exact mem_maxSet.mp (mediant_mem_maxSet_insertMediant c i)
    · refine ⟨mem_insertMediant.mpr (.inr huc), fun h ↦ ?_, fun h ↦ ?_⟩
      · rcases mem_insertMediant.mp h with heq | hc
        · exact hne_mo ((PosRatPair.mother_upperChild u).symm.trans (congrArg _ heq))
        · exact hup hc
      · rcases mem_insertMediant.mp h with heq | hc
        · exact hne_mo ((PosRatPair.mother_lowerChild u).symm.trans (congrArg _ heq))
        · exact hlo hc

/-- Degree-$m$ $\lideal$-sets $\mathcal{C}_m = \{c \in \mathcal{C} \mid c.m = m\}$
((4.4), (5.7)). -/
abbrev IdealDeg (m : ℕ) : Type := {c : IdealSet // c.m = m}

/-- Creation operator $d^\star : \mathbb{Z}\mathcal{C}_m \to \mathbb{Z}\mathcal{C}_{m+1}$,
sending $[c] \mapsto \sum_{i=1}^m [c \cup \{c_i + c_{i-1}\}]$ ((5.7)). -/
@[expose] def creationOp (m : ℕ) :
    FreeAbelianGroup (IdealDeg m) →+ FreeAbelianGroup (IdealDeg (m + 1)) :=
  FreeAbelianGroup.lift fun c ↦
    ∑ i : Fin c.1.m, FreeAbelianGroup.of ⟨c.1.insertMediant i, by rw [m_insertMediant, c.2]⟩

@[simp] theorem creationOp_of (m : ℕ) (c : IdealDeg m) :
    creationOp m (FreeAbelianGroup.of c) =
      ∑ i : Fin c.1.m, FreeAbelianGroup.of ⟨c.1.insertMediant i, by rw [m_insertMediant, c.2]⟩ :=
  FreeAbelianGroup.lift_apply_of _ c

theorem creationOp_of_fin (m : ℕ) (c : IdealDeg m) :
    creationOp m (FreeAbelianGroup.of c) =
      ∑ i : Fin m, FreeAbelianGroup.of
        ⟨c.1.insertMediant (Fin.cast c.2.symm i), by rw [m_insertMediant, c.2]⟩ := by
  rw [creationOp_of]; exact (Equiv.sum_comp (finCongr c.2.symm) _).symm

/-- Annihilation operator $d : \mathbb{Z}\mathcal{C}_{m+1} \to \mathbb{Z}\mathcal{C}_m$,
sending $[c] \mapsto \sum_{v \in c^{\max}} [c \setminus \{v\}]$ ((5.8)). -/
@[expose] noncomputable def annihilationOp (m : ℕ) :
    FreeAbelianGroup (IdealDeg (m + 1)) →+ FreeAbelianGroup (IdealDeg m) :=
  FreeAbelianGroup.lift fun c ↦
    ∑ v ∈ c.1.maxSet.attach,
      FreeAbelianGroup.of ⟨c.1.eraseMax v.2, by rw [m_eraseMax v.2, c.2, Nat.add_sub_cancel]⟩

@[simp] theorem annihilationOp_of (m : ℕ) (c : IdealDeg (m + 1)) :
    annihilationOp m (FreeAbelianGroup.of c) =
      ∑ v ∈ c.1.maxSet.attach,
        FreeAbelianGroup.of ⟨c.1.eraseMax v.2, by rw [m_eraseMax v.2, c.2, Nat.add_sub_cancel]⟩ :=
  FreeAbelianGroup.lift_apply_of _ c

/-- Degree-indexed annihilation operator $d : \mathbb{Z}\mathcal{C}_m \to
\mathbb{Z}\mathcal{C}_{m-1}$ ((5.8)). -/
@[expose] noncomputable def dOp (m : ℕ) :
    FreeAbelianGroup (IdealDeg m) →+ FreeAbelianGroup (IdealDeg (m - 1)) :=
  FreeAbelianGroup.lift fun c ↦
    ∑ v ∈ c.1.maxSet.attach, FreeAbelianGroup.of ⟨c.1.eraseMax v.2, by rw [m_eraseMax v.2, c.2]⟩

@[simp] theorem dOp_of (m : ℕ) (c : IdealDeg m) :
    dOp m (FreeAbelianGroup.of c) =
      ∑ v ∈ c.1.maxSet.attach,
        FreeAbelianGroup.of ⟨c.1.eraseMax v.2, by rw [m_eraseMax v.2, c.2]⟩ :=
  FreeAbelianGroup.lift_apply_of _ c

theorem dOp_succ (m : ℕ) : dOp (m + 1) = annihilationOp m := by ext c; simp

theorem annihilationOp_zero : annihilationOp 0 = 0 := by
  ext c; have hc : c.1.maxSet = ∅ := (eq_empty_iff_m_eq_one.mpr c.2) ▸ maxSet_empty
  rw [annihilationOp_of]; exact Finset.sum_eq_zero fun v _ ↦ False.elim (by simpa [hc] using v.2)

/-- Number operator $N = d \circ d^\star - d^\star \circ d$ on $\mathbb{Z}\mathcal{C}_{m+1}$
((5.9)). -/
@[expose] noncomputable def numberOp (m : ℕ) :
    FreeAbelianGroup (IdealDeg (m + 1)) →+ FreeAbelianGroup (IdealDeg (m + 1)) :=
  (annihilationOp (m + 1)).comp (creationOp (m + 1)) -
    (creationOp m).comp (annihilationOp m)

private lemma vertex_eraseMax {c : IdealSet} {v : PosRatPair} (hv : v ∈ c.maxSet)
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

private lemma sum_attach_eq_sum_dite {α M : Type*} [DecidableEq α] [AddCommMonoid M]
    (s : Finset α) (f : s → M) :
    (∑ a ∈ s.attach, f a) = ∑ a ∈ s, if h : a ∈ s then f ⟨a, h⟩ else 0 := by
  rw [← Finset.sum_attach s (fun a ↦ if h : a ∈ s then f ⟨a, h⟩ else 0)]
  exact Finset.sum_congr rfl fun a _ ↦ by simp [a.2]

private lemma numberOp_of_empty (c : IdealDeg 1) :
    numberOp 0 (FreeAbelianGroup.of c) =
      (((0 + 1 : ℕ) : ℤ) - (c.1.maxSet.card : ℤ)) • FreeAbelianGroup.of c := by
  have hc_eq : c = ⟨empty, m_empty⟩ := Subtype.ext (eq_empty_iff_m_eq_one.mpr c.2)
  subst hc_eq; set i0 : Fin empty.m := Fin.cast m_empty.symm 0
  have hmax0 : (empty.insertMediant i0).maxSet = {(empty.isFareyEdge_vertex i0).mediant} := by
    rw [maxSet_insertMediant, maxSet_empty, Finset.erase_empty]; rfl
  have h1 : annihilationOp 1 (creationOp 1 (FreeAbelianGroup.of ⟨empty, m_empty⟩)) =
      FreeAbelianGroup.of ⟨empty, m_empty⟩ := by
    rw [creationOp_of_fin, Fin.sum_univ_one, annihilationOp_of, sum_attach_eq_sum_dite,
      Finset.sum_congr hmax0 (fun _ _ ↦ rfl), Finset.sum_singleton]
    split_ifs with hcond
    · exact congrArg FreeAbelianGroup.of (Subtype.ext (eraseMax_insertMediant_mediant empty i0))
    · exact absurd (mediant_mem_maxSet_insertMediant empty i0) hcond
  rw [numberOp, AddMonoidHom.sub_apply, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, h1,
    annihilationOp_zero, AddMonoidHom.zero_apply, map_zero]
  simp [maxSet_empty]

private lemma mediant_mother_eq_iff_indices (c : IdealSet) (hc : c.carrier.Nonempty)
    {v : PosRatPair} (hv : v ∈ c.maxSet) {k : Fin (c.m + 1)}
    (hk : c.vertex k = (v : FareyVertex)) (i : Fin c.m) :
    (c.isFareyEdge_vertex i).mediant.mother = v ↔ i.1 = k.1 - 1 ∨ i.1 = k.1 := by
  have hm2 : 2 ≤ c.m := nonempty_iff_two_le_m.mp hc
  have hne1 : (c.isFareyEdge_vertex i).mediant ≠ PosRatPair.one := fun h ↦
    mediant_notMem c i (h ▸ one_mem_of_nonempty hc)
  obtain ⟨hk0, hkm, hvx, hvy⟩ := (c.mem_maxSet_iff_eq_add_adjacent (maxSet_subset c hv) hk).mp hv
  have he_bridge : IsFareyEdge (c.vertex ⟨k.1 - 1, by omega⟩) (c.vertex ⟨k.1 + 1, by omega⟩) := by
    rw [isFareyEdge_iff]; have hL := isFareyEdge_iff.mp (c.isFareyEdge_vertex ⟨k.1 - 1, by omega⟩)
    rw [show (⟨k.1 - 1, by omega⟩ : Fin c.m).castSucc = ⟨k.1 - 1, by omega⟩ from rfl,
      show (⟨k.1 - 1, by omega⟩ : Fin c.m).succ = k from Fin.ext (by simp; omega), hk,
      PosRatPair.toVertex_x, PosRatPair.toVertex_y] at hL
    zify at hvx hvy; rw [hvx, hvy] at hL; linear_combination hL
  have hmed_v : he_bridge.mediant = v := by ext <;> simp [hvx, hvy]
  have hv_lo : v.lowerVertex = c.vertex ⟨k.1 - 1, by omega⟩ :=
    hmed_v ▸ lowerVertex_mediant he_bridge
  have hv_up : v.upperVertex = c.vertex ⟨k.1 + 1, by omega⟩ :=
    hmed_v ▸ upperVertex_mediant he_bridge
  rw [← show (c.isFareyEdge_vertex i).mediant ∈
      ({z : PosRatPair | z ≠ .one ∧ z.mother = v} : Set PosRatPair) ↔
      (c.isFareyEdge_vertex i).mediant.mother = v by simp [hne1],
    PosRatPair.setOf_ne_one_and_mother_eq]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (hup | hlo)
    · right
      have h1 : c.vertex k < ((c.isFareyEdge_vertex i).mediant : FareyVertex) := by
        rw [hk, hup, PosRatPair.toVertex_lt_toVertex]; exact v.lt_upperChild
      have h2 :
          ((c.isFareyEdge_vertex i).mediant : FareyVertex) < c.vertex ⟨k.1 + 1, by omega⟩ := by
        rw [hup, ← hv_up, ← PosRatPair.upperVertex_upperChild v]
        have hlt := v.upperChild.isFareyEdge_lower_upper.mediant_lt
        rwa [PosRatPair.mediant_isFareyEdge_lower_upper] at hlt
      have : k.1 < i.1 + 1 := c.strictMono_vertex.lt_iff_lt.mp
        (h1.trans (c.isFareyEdge_vertex i).mediant_lt)
      have : i.1 < k.1 + 1 := c.strictMono_vertex.lt_iff_lt.mp
        ((c.isFareyEdge_vertex i).lt_mediant.trans h2); omega
    · left
      have h1 :
          c.vertex ⟨k.1 - 1, by omega⟩ < ((c.isFareyEdge_vertex i).mediant : FareyVertex) := by
        rw [hlo, ← hv_lo, ← PosRatPair.lowerVertex_lowerChild v]
        have hlt := v.lowerChild.isFareyEdge_lower_upper.lt_mediant
        rwa [PosRatPair.mediant_isFareyEdge_lower_upper] at hlt
      have h2 : ((c.isFareyEdge_vertex i).mediant : FareyVertex) < c.vertex k := by
        rw [hk, hlo, PosRatPair.toVertex_lt_toVertex]; exact v.lowerChild_lt
      have : k.1 - 1 < i.1 + 1 := c.strictMono_vertex.lt_iff_lt.mp
        (h1.trans (c.isFareyEdge_vertex i).mediant_lt)
      have : i.1 < k.1 := c.strictMono_vertex.lt_iff_lt.mp
        ((c.isFareyEdge_vertex i).lt_mediant.trans h2); omega
  · rintro (hi | hi)
    · right; ext <;> simp only [PosRatPair.lowerChild_x, PosRatPair.lowerChild_y,
        IsFareyEdge.mediant_x, IsFareyEdge.mediant_y, show i.castSucc = ⟨k.1 - 1, by omega⟩ from
          Fin.ext hi, show i.succ = k from Fin.ext (by dsimp; omega), hk, hv_lo,
        PosRatPair.toVertex_x, PosRatPair.toVertex_y, add_comm]
    · left; ext <;> simp only [PosRatPair.upperChild_x, PosRatPair.upperChild_y,
        IsFareyEdge.mediant_x, IsFareyEdge.mediant_y, show i.castSucc = k from Fin.ext hi,
        show i.succ = ⟨k.1 + 1, by omega⟩ from Fin.ext (by dsimp; omega), hk, hv_up,
        PosRatPair.toVertex_x, PosRatPair.toVertex_y]

private lemma numberOp_of_nonempty (m : ℕ) (c : IdealDeg (m + 1)) (hc : c.1.carrier.Nonempty) :
    numberOp m (FreeAbelianGroup.of c) =
      (((m + 1 : ℕ) : ℤ) - (c.1.maxSet.card : ℤ)) • FreeAbelianGroup.of c := by
  classical
  set d := c.1; have hm_eq : d.m = m + 1 := c.2; have hm2 : 2 ≤ d.m := nonempty_iff_two_le_m.mp hc
  let term : Fin d.m → PosRatPair → FreeAbelianGroup (IdealDeg (m + 1)) := fun i v ↦
    if h : v ∈ d.maxSet ∧ v ≠ (d.isFareyEdge_vertex i).mediant.mother then
      FreeAbelianGroup.of ⟨(d.insertMediant i).eraseMax (by
        rw [maxSet_insertMediant]
        exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨h.2, h.1⟩)),
        by rw [m_eraseMax, m_insertMediant, hm_eq]; omega⟩
    else 0
  have hA : annihilationOp (m + 1) (creationOp (m + 1) (FreeAbelianGroup.of c)) =
      ((m + 1 : ℕ) : ℤ) • FreeAbelianGroup.of c + ∑ v ∈ d.maxSet, ∑ i : Fin d.m, term i v := by
    rw [creationOp_of, map_sum]
    have hsplit : ∀ i : Fin d.m, annihilationOp (m + 1)
        (FreeAbelianGroup.of ⟨d.insertMediant i, by rw [m_insertMediant, hm_eq]⟩) =
        FreeAbelianGroup.of c + ∑ v ∈ d.maxSet, term i v := by
      intro i; rw [annihilationOp_of, sum_attach_eq_sum_dite]
      set w := (d.isFareyEdge_vertex i).mediant
      have hw_not : w ∉ d.maxSet.erase w.mother := fun h ↦
        mediant_notMem d i (maxSet_subset d (Finset.mem_erase.mp h).2)
      rw [Finset.sum_congr (maxSet_insertMediant d i) (fun _ _ ↦ rfl), Finset.sum_insert hw_not]
      have hfst : (if h : w ∈ (d.insertMediant i).maxSet then FreeAbelianGroup.of
            ⟨(d.insertMediant i).eraseMax h, by rw [m_eraseMax h, m_insertMediant, hm_eq]; omega⟩
          else 0) = FreeAbelianGroup.of c := by
        split_ifs with hcond
        · exact congrArg FreeAbelianGroup.of (Subtype.ext (eraseMax_insertMediant_mediant d i))
        · exact absurd (mediant_mem_maxSet_insertMediant d i) hcond
      rw [hfst]; congr 1; rw [← Finset.filter_ne', Finset.sum_filter]
      refine Finset.sum_congr rfl fun v hv ↦ ?_; dsimp only [term]
      by_cases hne : v = w.mother
      · split_ifs <;> first | rfl | contradiction | exact absurd hne ‹v ∈ d.maxSet ∧ _›.2
      · have hmem' : v ∈ (d.insertMediant i).maxSet := by
          rw [maxSet_insertMediant]; exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne, hv⟩)
        split_ifs <;> first | rfl | contradiction |
          exact absurd (⟨hv, hne⟩ : v ∈ d.maxSet ∧ v ≠ w.mother) ‹_›
    rw [Finset.sum_congr rfl fun i _ ↦ hsplit i, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, natCast_zsmul, Finset.sum_comm]
    nth_rw 1 [hm_eq]
  have hB : creationOp m (annihilationOp m (FreeAbelianGroup.of c)) =
      (d.maxSet.card : ℤ) • FreeAbelianGroup.of c + ∑ v ∈ d.maxSet, ∑ i : Fin d.m, term i v := by
    rw [annihilationOp_of, map_sum, sum_attach_eq_sum_dite]
    have hsplitB : ∀ v : PosRatPair,
        (if hv : v ∈ d.maxSet then
          creationOp m (FreeAbelianGroup.of ⟨d.eraseMax hv, by rw [m_eraseMax hv, hm_eq]; simp⟩)
        else 0) =
        if v ∈ d.maxSet then FreeAbelianGroup.of c + ∑ i : Fin d.m, term i v else 0 := by
      intro v; split_ifs with hv
      · rw [creationOp_of]; set d' := d.eraseMax hv; have hm' : d'.m = d.m - 1 := m_eraseMax hv
        have hvc : v ∈ d := maxSet_subset d hv
        rcases d.mem_range_vertex_iff.mpr (.inr (.inr ⟨v, hvc, rfl⟩)) with ⟨k, hk⟩
        obtain ⟨hk0, hkm, hvx, hvy⟩ := (d.mem_maxSet_iff_eq_add_adjacent hvc hk).mp hv
        let j₀ : Fin d'.m := ⟨k.1 - 1, by omega⟩
        have hbl : d'.vertex j₀.castSucc = d.vertex ⟨k.1 - 1, by omega⟩ :=
          (vertex_eraseMax hv hk j₀.castSucc).trans (congrArg d.vertex
            (Fin.ext (by dsimp only [j₀]; simp only [Fin.val_castSucc]; split_ifs <;> omega)))
        have hbr : d'.vertex j₀.succ = d.vertex ⟨k.1 + 1, by omega⟩ :=
          (vertex_eraseMax hv hk j₀.succ).trans (congrArg d.vertex
            (Fin.ext (by dsimp only [j₀]; simp only [Fin.val_succ]; split_ifs <;> omega)))
        have hmed_j0 : (d'.isFareyEdge_vertex j₀).mediant = v := by
          ext <;> simp [IsFareyEdge.mediant_x, IsFareyEdge.mediant_y, hbl, hbr, hvx, hvy]
        have hins_j0 : d'.insertMediant j₀ = d := by
          ext u; simp only [mem_carrier, mem_insertMediant, hmed_j0, d', mem_eraseMax]
          exact ⟨fun h ↦ h.elim (· ▸ hvc) (·.2),
            fun hu ↦ by by_cases huv : u = v <;> [exact .inl huv; exact .inr ⟨huv, hu⟩]⟩
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀),
          show FreeAbelianGroup.of ⟨d'.insertMediant j₀,
              by rw [m_insertMediant, hm', hm_eq]; omega⟩ =
            FreeAbelianGroup.of c from congrArg FreeAbelianGroup.of (Subtype.ext hins_j0)]
        congr 1
        let skip : Fin d'.m → Fin d.m := fun j ↦
          if j.1 < k.1 - 1 then ⟨j.1, by omega⟩ else ⟨j.1 + 1, by omega⟩
        have hterm_eq : ∀ i : Fin d.m,
            term i v = if i.1 ≠ k.1 - 1 ∧ i.1 ≠ k.1 then term i v else 0 := fun i ↦ by
          by_cases hi : i.1 ≠ k.1 - 1 ∧ i.1 ≠ k.1
          · simp [hi]
          · simp [term, hi, (mediant_mother_eq_iff_indices d hc hv hk i).mpr (by omega)]
        rw [Finset.sum_congr rfl (fun i _ ↦ hterm_eq i), ← Finset.sum_filter]
        refine Finset.sum_bij (fun j _ ↦ skip j) ?_ ?_ ?_ ?_
        · intro j hj; have hj' : j.1 ≠ k.1 - 1 := Fin.val_ne_of_ne (Finset.mem_erase.mp hj).1
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, by dsimp only [skip]; split_ifs <;> dsimp <;> omega⟩
        · intro j₁ _ j₂ _ heq; have heq1 := congrArg Fin.val heq; dsimp only [skip] at heq1
          split_ifs at heq1 <;> exact Fin.ext (by dsimp at heq1; omega)
        · intro i hi; rcases Finset.mem_filter.mp hi with ⟨_, hi1, hi2⟩
          by_cases hlt : i.1 < k.1 - 1
          · exact ⟨⟨i.1, by omega⟩, Finset.mem_erase.mpr
              ⟨Fin.ne_of_val_ne (by dsimp [j₀]; omega), Finset.mem_univ _⟩,
              Fin.ext (by dsimp only [skip]; split_ifs; rfl)⟩
          · refine ⟨⟨i.1 - 1, by omega⟩, Finset.mem_erase.mpr
              ⟨Fin.ne_of_val_ne (by dsimp [j₀]; omega), Finset.mem_univ _⟩, Fin.ext ?_⟩
            dsimp only [skip]; split_ifs
            · exfalso; omega
            · dsimp; omega
        · intro j hj; have hj' : j.1 ≠ k.1 - 1 := Fin.val_ne_of_ne (Finset.mem_erase.mp hj).1
          have hne_mo : v ≠ (d.isFareyEdge_vertex (skip j)).mediant.mother := by
            rw [ne_comm, ne_eq, mediant_mother_eq_iff_indices d hc hv hk]
            dsimp only [skip]; split_ifs <;> dsimp <;> omega
          have hvl : d'.vertex j.castSucc = d.vertex (skip j).castSucc :=
            (vertex_eraseMax hv hk j.castSucc).trans (congrArg d.vertex
              (Fin.ext (by simp only [Fin.val_castSucc, skip]; split_ifs <;> dsimp <;> omega)))
          have hvr : d'.vertex j.succ = d.vertex (skip j).succ :=
            (vertex_eraseMax hv hk j.succ).trans (congrArg d.vertex
              (Fin.ext (by simp only [Fin.val_succ, skip]; split_ifs <;> dsimp <;> omega)))
          have hmed_eq : (d'.isFareyEdge_vertex j).mediant =
              (d.isFareyEdge_vertex (skip j)).mediant := by
            ext <;> simp [IsFareyEdge.mediant_x, IsFareyEdge.mediant_y, hvl, hvr]
          have hins_eq : d'.insertMediant j = (d.insertMediant (skip j)).eraseMax (by
              rw [maxSet_insertMediant]
              exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne_mo, hv⟩)) := by
            ext u; simp only [mem_carrier, mem_insertMediant, mem_eraseMax, hmed_eq, d']
            exact ⟨fun h ↦ h.elim (fun heq ↦ ⟨fun h' ↦ mediant_notMem d (skip j)
              (by rw [← heq, h']; exact hvc), .inl heq⟩) (fun ⟨hne, hu⟩ ↦ ⟨hne, .inr hu⟩),
              fun ⟨hne, h⟩ ↦ h.elim .inl (fun hu ↦ .inr ⟨hne, hu⟩)⟩
          dsimp only [term]; split_ifs with hcond
          · exact congrArg FreeAbelianGroup.of (Subtype.ext hins_eq)
          · exact absurd ⟨hv, hne_mo⟩ hcond
      · rfl
    rw [Finset.sum_congr rfl (fun v _ ↦ hsplitB v), ← Finset.sum_filter,
      Finset.filter_mem_eq_inter, Finset.inter_self, Finset.sum_add_distrib, Finset.sum_const,
      natCast_zsmul]
  rw [numberOp, AddMonoidHom.sub_apply, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, hA, hB,
    add_sub_add_right_eq_sub, ← sub_smul]

/-- Diagonalization of the number operator ((5.10)): for every $c \in \mathcal{C}_{m+1}$,
$N[c] = ((m + 1) - \#c^{\max}) \cdot [c]$. -/
theorem numberOp_of (m : ℕ) (c : IdealDeg (m + 1)) :
    numberOp m (FreeAbelianGroup.of c) =
      (((m + 1 : ℕ) : ℤ) - (c.1.maxSet.card : ℤ)) • FreeAbelianGroup.of c := by
  rcases Finset.eq_empty_or_nonempty c.1.carrier with h0 | hc
  · have hc0 : c.1 = empty := IdealSet.ext h0
    have hm0 : m = 0 := by have := c.2; rw [hc0, m_empty] at this; omega
    subst hm0; exact numberOp_of_empty c
  · exact numberOp_of_nonempty m c hc

/-- Diagonal action of `numberOp m` on arbitrary combinations in $\mathbb{Z}\mathcal{C}_{m+1}$
((5.10)). -/
theorem numberOp_apply (m : ℕ) (x : FreeAbelianGroup (IdealDeg (m + 1))) :
    numberOp m x = FreeAbelianGroup.lift (fun c : IdealDeg (m + 1) ↦
      (((m + 1 : ℕ) : ℤ) - (c.1.maxSet.card : ℤ)) • FreeAbelianGroup.of c) x :=
  FreeAbelianGroup.lift_unique _ (numberOp m) (numberOp_of m)

end IdealSet

/-! ### Part 2: $\mathrm{SL}_2(\mathbb{N})$ Tree Equivariance and Planar Operad Structure -/

namespace PosRatPair

/-- Right $\mathrm{SL}_2(\mathbb{N})$-equivariance of the upper Stern--Brocot offspring. -/
theorem upperChild_act (v : PosRatPair) (g : SL2Nat) :
    v.upperChild.act g = (v.act g).upperChild := by
  apply sl2NatEquivPosRatPair.symm.injective
  change (v.upperChild.act g).toSL2Nat = (v.act g).upperChild.toSL2Nat
  rw [toSL2Nat_act, toSL2Nat_upperChild, toSL2Nat_upperChild, toSL2Nat_act, mul_assoc]

/-- Right $\mathrm{SL}_2(\mathbb{N})$-equivariance of the lower Stern--Brocot offspring. -/
theorem lowerChild_act (v : PosRatPair) (g : SL2Nat) :
    v.lowerChild.act g = (v.act g).lowerChild := by
  apply sl2NatEquivPosRatPair.symm.injective
  change (v.lowerChild.act g).toSL2Nat = (v.act g).lowerChild.toSL2Nat
  rw [toSL2Nat_act, toSL2Nat_lowerChild, toSL2Nat_lowerChild, toSL2Nat_act, mul_assoc]

/-- Right $\mathrm{SL}_2(\mathbb{N})$-equivariance of the mother map away from $\underline{1}$. -/
theorem mother_act_of_ne_one {v : PosRatPair} (hv : v ≠ PosRatPair.one) (g : SL2Nat) :
    (v.act g).mother = v.mother.act g := by
  cases hs : v.cfSignBool
  · conv_lhs => rw [eq_upperChild_mother_of_ne_one hv hs, upperChild_act, mother_upperChild]
  · conv_lhs => rw [eq_lowerChild_mother_of_ne_one hv hs, lowerChild_act, mother_lowerChild]

/-- Preservation of the Stern--Brocot tree partial order $\unlhd$ under
$\mathrm{SL}_2(\mathbb{N})$. -/
theorem treeLE_act {u v : PosRatPair} (h : u.TreeLE v) (g : SL2Nat) :
    (u.act g).TreeLE (v.act g) := by
  rw [treeLE_iff_exists_mul_toSL2Nat] at h ⊢; rcases h with ⟨k, hk⟩
  exact ⟨k, by rw [toSL2Nat_act, toSL2Nat_act, hk, mul_assoc]⟩

end PosRatPair

namespace IdealSet

/-- Unimodular matrix $g_i = \begin{pmatrix} c_i \\ c_{i+1} \end{pmatrix} \in
\mathrm{SL}_2(\mathbb{N})$ attached to the $i$-th boundary edge of $c$ (Proposition 1). -/
@[expose] def edgeMat (c : IdealSet) (i : Fin c.m) : SL2Nat :=
  sl2NatEquivFareyEdge.symm (c.boundaryEdge i)

@[simp] lemma sl2NatEquivFareyEdge_edgeMat (c : IdealSet) (i : Fin c.m) :
    sl2NatEquivFareyEdge (c.edgeMat i) = c.boundaryEdge i :=
  sl2NatEquivFareyEdge.apply_symm_apply _

lemma zero_act_edgeMat (c : IdealSet) (i : Fin c.m) :
    FareyVertex.zero.act (c.edgeMat i) = c.vertex i.castSucc := by simp

lemma infty_act_edgeMat (c : IdealSet) (i : Fin c.m) :
    FareyVertex.infty.act (c.edgeMat i) = c.vertex i.succ := by simp

lemma one_act_edgeMat (c : IdealSet) (i : Fin c.m) :
    PosRatPair.one.act (c.edgeMat i) = (c.isFareyEdge_vertex i).mediant := by
  ext <;> apply Int.ofNat_inj.mp <;> simp [edgeMat, boundaryEdge_def]

lemma edgeMat_empty : empty.edgeMat ⟨0, empty.one_le_m⟩ = 1 := by
  apply sl2NatEquivFareyEdge.injective; apply Subtype.ext; apply Prod.ext
  · rw [sl2NatEquivFareyEdge_edgeMat, boundaryEdge_fst, ← FareyVertex.zero_act 1,
      FareyVertex.act_one]; exact empty.vertex_zero
  · rw [sl2NatEquivFareyEdge_edgeMat, boundaryEdge_snd, ← FareyVertex.infty_act 1,
      FareyVertex.act_one, show (⟨0, empty.one_le_m⟩ : Fin empty.m).succ = Fin.last empty.m from
      Fin.ext (by simp [m_empty]), empty.vertex_last]

private lemma treeLE_act_closed (c : IdealSet) (i : Fin c.m) (b : IdealSet) {u w : PosRatPair}
    (hu : u ∈ b) (hw : w.TreeLE (u.act (c.edgeMat i))) :
    w ∈ c ∨ ∃ u' ∈ b, u'.act (c.edgeMat i) = w := by
  rw [PosRatPair.treeLE_def] at hw; rcases hw with ⟨k, rfl⟩
  have haux : ∀ n : ℕ, ∀ u ∈ b,
      (∃ u' ∈ b, u'.act (c.edgeMat i) = PosRatPair.mother^[n] (u.act (c.edgeMat i))) ∨
        PosRatPair.mother^[n] (u.act (c.edgeMat i)) ∈ c := by
    intro n; induction n with
    | zero => intro u hu; exact .inl ⟨u, hu, rfl⟩
    | succ n ih =>
      intro u hu; rcases ih u hu with ⟨u', hu', heq⟩ | hmem
      · rw [Function.iterate_succ_apply', ← heq]
        by_cases hu1 : u' = PosRatPair.one
        · subst hu1; rw [one_act_edgeMat]
          exact (mediant_one_or_mother_mem c i).elim
            (fun h1 ↦ .inl ⟨.one, hu', by rw [one_act_edgeMat, h1, PosRatPair.mother_one]⟩) .inr
        · exact .inl ⟨u'.mother, b.closed_mother hu',
            (PosRatPair.mother_act_of_ne_one hu1 (c.edgeMat i)).symm⟩
      · exact .inr (by rw [Function.iterate_succ_apply']; exact c.closed_mother hmem)
  exact (haux k u hu).symm

/-- Planar operad composition $c \circ b \in \mathcal{C}$ of $c \in \mathcal{C}_m$ with
$b : \mathrm{Fin}\,c.m \to \mathcal{C}$ (Proposition 1), replacing each boundary edge
$[c_i, c_{i+1}]$ by the $\mathrm{SL}_2(\mathbb{N})$-shifted path of $b(i)$. -/
@[expose] noncomputable def comp (c : IdealSet) (b : Fin c.m → IdealSet) : IdealSet where
  carrier := c.carrier ∪ Finset.univ.biUnion fun i ↦ (b i).carrier.image (·.act (c.edgeMat i))
  closed_tree {w z} hz hwz := by
    rw [Finset.mem_union, Finset.mem_biUnion] at hz ⊢
    rcases hz with hzc | ⟨i, -, hzi⟩
    · exact .inl (c.closed_tree hzc hwz)
    · rcases Finset.mem_image.mp hzi with ⟨u, hu, rfl⟩
      exact (treeLE_act_closed c i (b i) hu hwz).elim .inl
        fun ⟨u', hu', heq⟩ ↦ .inr ⟨i, Finset.mem_univ _, Finset.mem_image.mpr ⟨u', hu', heq⟩⟩

@[simp] theorem mem_comp_iff {c : IdealSet} {b : Fin c.m → IdealSet} {v : PosRatPair} :
    v ∈ c.comp b ↔ v ∈ c ∨ ∃ i : Fin c.m, ∃ u ∈ b i, u.act (c.edgeMat i) = v := by
  change v ∈ c.carrier ∪ _ ↔ _; simp

/-- Every shifted element $u \cdot g_i$ lies strictly between the endpoints of $[c_i, c_{i+1}]$. -/
theorem between_edge_of_mem_act (c : IdealSet) (i : Fin c.m) (u : PosRatPair) :
    c.vertex i.castSucc < (u.act (c.edgeMat i) : FareyVertex) ∧
      (u.act (c.edgeMat i) : FareyVertex) < c.vertex i.succ :=
  ⟨by simpa [PosRatPair.toVertex_act] using
      FareyVertex.strictMono_act (c.edgeMat i) u.zero_lt_toVertex,
    by simpa [PosRatPair.toVertex_act] using
      FareyVertex.strictMono_act (c.edgeMat i) u.toVertex_lt_infty⟩

/-- Disjointness of $c$ from all shifted pieces and pairwise disjointness across slots. -/
theorem disjoint_comp_pieces (c : IdealSet) (b : Fin c.m → IdealSet) :
    Disjoint c.carrier (Finset.univ.biUnion fun i ↦ (b i).carrier.image (·.act (c.edgeMat i))) ∧
      Pairwise fun i₁ i₂ : Fin c.m ↦
        Disjoint ((b i₁).carrier.image (·.act (c.edgeMat i₁)))
          ((b i₂).carrier.image (·.act (c.edgeMat i₂))) := by
  refine ⟨Finset.disjoint_left.mpr fun v hvc hbi ↦ ?_, fun i₁ i₂ hne ↦ Finset.disjoint_left.mpr ?_⟩
  · rcases Finset.mem_biUnion.mp hbi with ⟨i, -, hvi⟩
    rcases Finset.mem_image.mp hvi with ⟨u, -, rfl⟩
    exact notMem_of_between_edge
      (between_edge_of_mem_act c i u).1 (between_edge_of_mem_act c i u).2 hvc
  · intro v hv₁ hv₂; rcases Finset.mem_image.mp hv₁ with ⟨u₁, -, rfl⟩
    rcases Finset.mem_image.mp hv₂ with ⟨u₂, -, heq⟩
    obtain ⟨h1L, h1R⟩ := between_edge_of_mem_act c i₁ u₁
    obtain ⟨h2L, h2R⟩ := between_edge_of_mem_act c i₂ u₂; rw [← heq] at h1L h1R
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (h1R.trans_le (c.strictMono_vertex.monotone (Fin.mk_le_mk.mpr hlt))).not_gt h2L
    · exact (h2R.trans_le (c.strictMono_vertex.monotone (Fin.mk_le_mk.mpr hgt))).not_gt h1L

/-- Degree additivity $(c \circ b).m = \sum_{i=1}^m b(i).m$ (Proposition 1). -/
@[simp] theorem m_comp (c : IdealSet) (b : Fin c.m → IdealSet) :
    (c.comp b).m = ∑ i : Fin c.m, (b i).m := by
  obtain ⟨hdisj, hpair⟩ := disjoint_comp_pieces c b
  have hcarr : (c.comp b).carrier =
      c.carrier ∪ Finset.univ.biUnion fun i ↦ (b i).carrier.image (·.act (c.edgeMat i)) := rfl
  have hcard : (c.comp b).card = c.card + ∑ i : Fin c.m, (b i).card := by
    rw [card_def, hcarr, Finset.card_union_of_disjoint hdisj,
      Finset.card_biUnion (fun i₁ _ i₂ _ hne ↦ hpair hne)]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦
      Finset.card_image_of_injective _ (PosRatPair.strictMono_act (c.edgeMat i)).injective
  have hsum : ∑ i : Fin c.m, (b i).m = (∑ i : Fin c.m, (b i).card) + c.m := by
    rw [Finset.sum_congr rfl fun i _ ↦ (b i).m_def, Finset.sum_add_distrib]; simp [card_def]
  have h1 := (c.comp b).m_def; have h2 := c.m_def
  rw [← (c.comp b).card_def] at h1; rw [← c.card_def] at h2; omega

private lemma sortedLT_flatMap_of_lt {n : ℕ} (seg : Fin n → List FareyVertex)
    (hseg : ∀ i : Fin n, (seg i).SortedLT)
    (hlt : ∀ ⦃i₁ i₂ : Fin n⦄, i₁ < i₂ → ∀ x ∈ seg i₁, ∀ y ∈ seg i₂, x < y) :
    ((List.finRange n).flatMap seg).SortedLT := by
  have aux : ∀ l : List (Fin n), l.SortedLT →
      (∀ i ∈ l, (seg i).SortedLT) → (l.flatMap seg).SortedLT := by
    intro l hl hs; induction l with
    | nil => exact List.sortedLT_nil
    | cons a t ih =>
      rw [List.sortedLT_iff_pairwise] at hl ⊢; rw [List.pairwise_cons] at hl
      rw [List.flatMap_cons, List.pairwise_append]
      refine ⟨(hs a (by simp)).pairwise,
        (ih (List.sortedLT_iff_pairwise.mpr hl.2) (fun i hi ↦ hs i (by simp [hi]))).pairwise,
        fun x hx y hy ↦ ?_⟩
      rcases List.mem_flatMap.mp hy with ⟨b, hbt, hyb⟩; exact hlt (hl.1 b hbt) x hx y hyb
  exact aux (List.finRange n) (List.sortedLT_finRange n) (fun i _ ↦ hseg i)

/-- Boundary vertex list of $c \circ b$ concatenates the shifted boundary tails of $b(i)$
(Proposition 1). -/
theorem vertexList_comp (c : IdealSet) (b : Fin c.m → IdealSet) :
    (c.comp b).vertexList =
      FareyVertex.zero ::
        ((List.finRange c.m).flatMap fun i ↦ (b i).vertexList.tail.map (·.act (c.edgeMat i))) := by
  let seg : Fin c.m → List FareyVertex := fun i ↦ (b i).vertexList.tail.map (·.act (c.edgeMat i))
  have hseg_sorted : ∀ i : Fin c.m, (seg i).SortedLT := fun i ↦ by
    rw [List.sortedLT_iff_pairwise, List.pairwise_map]
    exact ((b i).sortedLT_vertexList.pairwise.sublist (List.tail_sublist _)).imp
      (fun h ↦ FareyVertex.strictMono_act (c.edgeMat i) h)
  have hseg_bounds : ∀ i : Fin c.m, ∀ x ∈ seg i, c.vertex i.castSucc < x ∧ x ≤ c.vertex i.succ := by
    intro i x hx; rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
    have hy_mem : y ∈ (b i).sortedList.map PosRatPair.toVertex ++ [FareyVertex.infty] := by
      simpa [vertexList_def] using hy
    rcases List.mem_append.mp hy_mem with hym | hyi
    · rcases List.mem_map.mp hym with ⟨u, -, rfl⟩
      exact ⟨(between_edge_of_mem_act c i u).1, (between_edge_of_mem_act c i u).2.le⟩
    · rcases List.mem_singleton.mp hyi with rfl
      rw [infty_act_edgeMat]; exact ⟨(c.isFareyEdge_vertex i).lt, le_rfl⟩
  have htarget_sorted : (FareyVertex.zero :: (List.finRange c.m).flatMap seg).SortedLT := by
    rw [List.sortedLT_iff_pairwise]; refine List.pairwise_cons.mpr ⟨fun x hx ↦ ?_, ?_⟩
    · rcases List.mem_flatMap.mp hx with ⟨i, -, hxi⟩
      exact (c.strictMono_vertex.monotone (Fin.zero_le _)).trans_lt (hseg_bounds i x hxi).1
    · exact (sortedLT_flatMap_of_lt seg hseg_sorted fun i₁ i₂ hlt x hx y hy ↦
        (hseg_bounds i₁ x hx).2.trans_lt <| (c.strictMono_vertex.monotone
          (Fin.mk_le_mk.mpr hlt)).trans_lt (hseg_bounds i₂ y hy).1).pairwise
  apply List.SortedLT.eq_of_mem_iff (c.comp b).sortedLT_vertexList htarget_sorted
  intro x; dsimp only [seg]; rw [mem_vertexList_iff]
  simp only [mem_comp_iff, vertexList_def, List.tail_cons, List.mem_cons, List.mem_flatMap,
    List.mem_finRange, true_and, List.mem_map, List.mem_append, List.mem_nil_iff, or_false,
    mem_sortedList]
  constructor
  · rintro (rfl | rfl | ⟨v, hvc | ⟨i, u, hub, rfl⟩, rfl⟩)
    · exact .inl rfl
    · refine .inr ⟨⟨c.m - 1, Nat.sub_lt c.one_le_m Nat.one_pos⟩, .infty, .inr rfl, ?_⟩
      rw [infty_act_edgeMat, show (⟨c.m - 1, Nat.sub_lt c.one_le_m Nat.one_pos⟩ : Fin c.m).succ =
        Fin.last c.m from Fin.ext (by simp; have := c.one_le_m; omega), c.vertex_last]
    · rcases c.mem_range_vertex_iff.mpr (.inr (.inr ⟨v, hvc, rfl⟩)) with ⟨k, hk⟩
      have hk0 : 0 < k.1 := Nat.pos_of_ne_zero fun h0 ↦
        PosRatPair.toVertex_ne_zero v (hk.symm.trans ((Fin.ext h0 : k = 0) ▸ c.vertex_zero))
      refine .inr ⟨⟨k.1 - 1, by omega⟩, .infty, .inr rfl, ?_⟩
      rw [infty_act_edgeMat, show (⟨k.1 - 1, by omega⟩ : Fin c.m).succ = k from
        Fin.ext (by simp; omega), hk]
    · exact .inr ⟨i, (u : FareyVertex), .inl ⟨u, hub, rfl⟩, rfl⟩
  · rintro (rfl | ⟨i, y, ⟨u, hu, rfl⟩ | rfl, rfl⟩)
    · exact .inl rfl
    · exact .inr (.inr ⟨u.act (c.edgeMat i), .inr ⟨i, u, hu, rfl⟩, rfl⟩)
    · rw [infty_act_edgeMat]
      rcases c.mem_range_vertex_iff.mp ⟨i.succ, rfl⟩ with h0 | hi | ⟨v, hv, hveq⟩
      · exact absurd h0 (c.isFareyEdge_vertex i).ne_zero_right
      · exact .inr (.inl hi)
      · exact .inr (.inr ⟨v, .inl hv, hveq⟩)

/-- Canonical edge-index bijection $(\Sigma_{i : \mathrm{Fin}\,c.m} \mathrm{Fin}\,b(i).m) \simeq
\mathrm{Fin}\,(c \circ b).m$ (Proposition 1). -/
@[expose] noncomputable def compEdgeEquiv (c : IdealSet) (b : Fin c.m → IdealSet) :
    (Σ i : Fin c.m, Fin (b i).m) ≃ Fin (c.comp b).m :=
  finSigmaFinEquiv.trans (finCongr (c.m_comp b).symm)

private lemma length_flatMap_finRange {α : Type*} :
    ∀ (n : ℕ) (seg : Fin n → List α) (len : Fin n → ℕ),
      (∀ i, (seg i).length = len i) →
      ((List.finRange n).flatMap seg).length = ∑ i : Fin n, len i
  | 0, _, _, _ => by simp
  | n + 1, seg, len, hlen => by
    rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map, List.length_append,
      Fin.sum_univ_succ, hlen 0,
      length_flatMap_finRange n (fun j ↦ seg j.succ) (fun j ↦ len j.succ) (fun i ↦ hlen i.succ)]

private lemma getElem_flatMap_finRange {α : Type*} :
    ∀ (n : ℕ) (seg : Fin n → List α) (len : Fin n → ℕ)
      (hlen : ∀ i, (seg i).length = len i) (i : Fin n) (t : ℕ) (ht : t < len i)
      (hbd : ∑ k : Fin i.1, len (Fin.castLE i.2.le k) + t < ((List.finRange n).flatMap seg).length),
      ((List.finRange n).flatMap seg)[∑ k : Fin i.1, len (Fin.castLE i.2.le k) + t]'hbd =
        (seg i)[t]'(hlen i ▸ ht)
  | 0, _, _, _, i, _, _, _ => i.elim0
  | n + 1, seg, len, hlen, ⟨iv, hiv⟩, t, ht, hbd => by
    cases iv with
    | zero =>
      have hsum : ∑ k : Fin 0, len (Fin.castLE (by omega) k) + t = t := by simp
      simp only [List.finRange_succ, List.flatMap_cons, List.flatMap_map, hsum] at hbd ⊢
      exact List.getElem_append_left (by simpa [hlen 0] using ht)
    | succ iv' =>
      have hcongr : ∑ k : Fin iv', len (Fin.castLE (by omega) k.succ) =
          ∑ k : Fin iv', len (Fin.castLE (by omega) k).succ := rfl
      have hsum : ∑ k : Fin (iv' + 1), len (Fin.castLE (by omega) k) + t =
          len 0 + (∑ k : Fin iv', len (Fin.castLE (by omega) k).succ + t) := by
        rw [Fin.sum_univ_succ]; simp only [Fin.castLE_zero]; rw [hcongr]; omega
      simp only [List.finRange_succ, List.flatMap_cons, List.flatMap_map, hsum] at hbd ⊢
      have hsub : ∑ k : Fin iv', len (Fin.castLE (by omega) k).succ + t <
          ((List.finRange n).flatMap (fun a ↦ seg a.succ)).length := by
        rw [List.length_append, hlen 0] at hbd; omega
      have hget : (seg 0 ++ (List.finRange n).flatMap (fun a ↦ seg a.succ))[
            len 0 + (∑ k : Fin iv', len (Fin.castLE (by omega) k).succ + t)]'hbd =
          ((List.finRange n).flatMap (fun a ↦ seg a.succ))[
            ∑ k : Fin iv', len (Fin.castLE (by omega) k).succ + t]'hsub := by
        rw [List.getElem_append_right (by rw [hlen 0]; omega)]; congr 1; rw [hlen 0]; omega
      exact hget.trans (getElem_flatMap_finRange n (fun a ↦ seg a.succ) (fun a ↦ len a.succ)
        (fun j ↦ hlen j.succ) ⟨iv', by omega⟩ t ht hsub)

/-- Edge matrix composition formula (Proposition 1):
$(c \circ b).\mathrm{edgeMat}(i, j) = b(i).\mathrm{edgeMat}(j) \cdot c.\mathrm{edgeMat}(i)$. -/
theorem edgeMat_comp (c : IdealSet) (b : Fin c.m → IdealSet) (i : Fin c.m) (j : Fin (b i).m) :
    (c.comp b).edgeMat (c.compEdgeEquiv b ⟨i, j⟩) = (b i).edgeMat j * c.edgeMat i := by
  let seg : Fin c.m → List FareyVertex := fun r ↦ (b r).vertexList.tail.map (·.act (c.edgeMat r))
  have hseg_len : ∀ r : Fin c.m, (seg r).length = (b r).m :=
    fun r ↦ by simp [seg, length_vertexList]
  have hflat_len : ((List.finRange c.m).flatMap seg).length = ∑ r : Fin c.m, (b r).m :=
    length_flatMap_finRange c.m seg (fun r ↦ (b r).m) hseg_len
  have hk_val : (c.compEdgeEquiv b ⟨i, j⟩ : ℕ) =
      ∑ r : Fin i.1, (b (Fin.castLE i.2.le r)).m + j.1 := by
    simp [compEdgeEquiv, finSigmaFinEquiv_apply]
  have hk_lt : (c.compEdgeEquiv b ⟨i, j⟩ : ℕ) < ∑ r : Fin c.m, (b r).m :=
    m_comp c b ▸ (c.compEdgeEquiv b ⟨i, j⟩).2
  have hget_seg : ∀ (r : Fin c.m) (t : ℕ) (ht : t < (b r).m),
      (seg r)[t]'(hseg_len r ▸ ht) = ((b r).vertex ⟨t + 1, by omega⟩).act (c.edgeMat r) :=
    fun r t ht ↦ by simp only [seg, List.getElem_map, List.getElem_tail, vertex_def]
  have hright : (c.comp b).vertex (c.compEdgeEquiv b ⟨i, j⟩).succ =
      ((b i).vertex j.succ).act (c.edgeMat i) := by
    rw [vertex_def]; simp only [vertexList_comp, Fin.val_succ, hk_val, List.getElem_cons_succ]
    exact (getElem_flatMap_finRange c.m seg (fun r ↦ (b r).m) hseg_len i j.1 j.2
      (by rw [hflat_len, ← hk_val]; exact hk_lt)).trans (hget_seg i j.1 j.2)
  have hleft : (c.comp b).vertex (c.compEdgeEquiv b ⟨i, j⟩).castSucc =
      ((b i).vertex j.castSucc).act (c.edgeMat i) := by
    cases hj0 : j.1 with
    | succ t =>
      have hk' : (c.compEdgeEquiv b ⟨i, j⟩).1 =
          (∑ r : Fin i.1, (b (Fin.castLE i.2.le r)).m + t) + 1 := by rw [hk_val, hj0]; omega
      rw [vertex_def]; simp only [vertexList_comp, Fin.val_castSucc, hk', List.getElem_cons_succ]
      have ht_lt : t < (b i).m := by have := j.2; omega
      refine (getElem_flatMap_finRange c.m seg (fun r ↦ (b r).m) hseg_len i t ht_lt
        (by rw [hflat_len]; omega)).trans ?_
      rw [hget_seg i t ht_lt, show (⟨t + 1, by omega⟩ : Fin ((b i).m + 1)) = j.castSucc from
        Fin.ext hj0.symm]
    | zero =>
      have hzero_b : (b i).vertex j.castSucc = FareyVertex.zero := by
        rw [show j.castSucc = 0 from Fin.ext (by simp [hj0]), (b i).vertex_zero]
      cases hi0 : i.1 with
      | zero =>
        have hsum0 : ∑ r : Fin i.1, (b (Fin.castLE i.2.le r)).m = 0 :=
          Finset.sum_eq_zero fun r _ ↦ by have hr : r.1 < i.1 := r.2; omega
        have hk0 : (c.compEdgeEquiv b ⟨i, j⟩).1 = 0 := by rw [hk_val, hsum0, hj0]
        rw [vertex_def]; simp only [vertexList_comp, Fin.val_castSucc, hk0, List.getElem_cons_zero]
        rw [hzero_b, zero_act_edgeMat, show i.castSucc = 0 from Fin.ext (by simp [hi0]),
          c.vertex_zero]
      | succ i' =>
        let ip : Fin c.m := ⟨i', by omega⟩
        have hsum_ip : ∑ r : Fin i.1, (b (Fin.castLE i.2.le r)).m =
            ∑ r : Fin ip.1, (b (Fin.castLE ip.2.le r)).m + (b ip).m := by
          rw [← (Equiv.sum_comp (finCongr hi0).symm
            (fun r : Fin i.1 ↦ (b (Fin.castLE i.2.le r)).m)), Fin.sum_univ_castSucc]; rfl
        have hm_ip : 1 ≤ (b ip).m := (b ip).one_le_m
        have hk' : (c.compEdgeEquiv b ⟨i, j⟩).1 =
            (∑ r : Fin ip.1, (b (Fin.castLE ip.2.le r)).m + ((b ip).m - 1)) + 1 := by
          rw [hk_val, hj0, hsum_ip]; omega
        rw [vertex_def]; simp only [vertexList_comp, Fin.val_castSucc, hk', List.getElem_cons_succ]
        refine (getElem_flatMap_finRange c.m seg (fun r ↦ (b r).m) hseg_len ip ((b ip).m - 1)
          (by omega) (by rw [hflat_len]; omega)).trans ?_
        rw [hget_seg ip ((b ip).m - 1) (by omega), show (⟨(b ip).m - 1 + 1, by omega⟩ :
            Fin ((b ip).m + 1)) = Fin.last (b ip).m from Fin.ext (by simp; omega),
          (b ip).vertex_last, infty_act_edgeMat, hzero_b, zero_act_edgeMat]
        exact congrArg c.vertex (Fin.ext (by simp [ip, hi0]))
  apply sl2NatEquivFareyEdge.injective; apply Subtype.ext; apply Prod.ext
  · rw [sl2NatEquivFareyEdge_edgeMat, boundaryEdge_fst, hleft, ← boundaryEdge_fst,
      ← sl2NatEquivFareyEdge_edgeMat (b i) j, ← FareyVertex.zero_act, ← FareyVertex.act_mul,
      FareyVertex.zero_act]
  · rw [sl2NatEquivFareyEdge_edgeMat, boundaryEdge_snd, hright, ← boundaryEdge_snd,
      ← sl2NatEquivFareyEdge_edgeMat (b i) j, ← FareyVertex.infty_act, ← FareyVertex.act_mul,
      FareyVertex.infty_act]

/-- Operad associativity $(c \circ b) \circ a = c \circ (b \circ a)$ (Proposition 1). -/
theorem comp_assoc (c : IdealSet) (b : Fin c.m → IdealSet) (a : Fin (c.comp b).m → IdealSet) :
    (c.comp b).comp a = c.comp fun i ↦ (b i).comp fun j ↦ a (c.compEdgeEquiv b ⟨i, j⟩) := by
  ext v; simp only [mem_carrier, mem_comp_iff]
  constructor
  · rintro ((hvc | ⟨i, w, hwb, rfl⟩) | ⟨k, u, huk, rfl⟩)
    · exact .inl hvc
    · exact .inr ⟨i, w, .inl hwb, rfl⟩
    · obtain ⟨⟨i, j⟩, rfl⟩ := (c.compEdgeEquiv b).surjective k
      rw [edgeMat_comp, PosRatPair.act_mul]
      exact .inr ⟨i, u.act ((b i).edgeMat j), .inr ⟨j, u, huk, rfl⟩, rfl⟩
  · rintro (hvc | ⟨i, w, hwb | ⟨j, u, huj, rfl⟩, rfl⟩)
    · exact .inl (.inl hvc)
    · exact .inl (.inr ⟨i, w, hwb, rfl⟩)
    · refine .inr ⟨c.compEdgeEquiv b ⟨i, j⟩, u, huj, ?_⟩; rw [edgeMat_comp, PosRatPair.act_mul]

/-- Left operad unit law $\emptyset \circ b = b_0$ (Proposition 1). -/
theorem empty_comp (b : Fin empty.m → IdealSet) : empty.comp b = b ⟨0, empty.one_le_m⟩ := by
  ext v; simp only [mem_carrier, mem_comp_iff, notMem_empty, false_or]
  constructor
  · rintro ⟨i, u, hu, rfl⟩
    have hm1 : empty.m = 1 := m_empty; have hilt : i.1 < empty.m := i.2
    have hi : i = ⟨0, empty.one_le_m⟩ := Fin.ext (by omega)
    subst hi; rw [edgeMat_empty, PosRatPair.act_one]; exact hu
  · intro hv; exact ⟨⟨0, empty.one_le_m⟩, v, hv, by rw [edgeMat_empty, PosRatPair.act_one]⟩

/-- Right operad unit law $c \circ \{\emptyset\}^m = c$ (Proposition 1). -/
@[simp] theorem comp_empty (c : IdealSet) : c.comp (fun _ ↦ empty) = c := by ext v; simp

/-! ### Part 3: Unit $\emptyset$ and Root $\{\underline{1}\}$ Sanity Properties -/

/-- $\mathcal{C}_1 = \{\emptyset\}$ (`fib.tex:1486`; see also `IdealSet.m_empty` and
`IdealSet.Phi_empty`). -/
instance instUniqueIdealDegOne : Unique (IdealDeg 1) where
  default := ⟨empty, m_empty⟩
  uniq c := Subtype.ext (eq_empty_iff_m_eq_one.mpr c.2)

/-- Boundary $\partial \emptyset = \{[\underline{0}, \underline{\infty}]\}$ (`fib.tex:1487`). -/
theorem boundaryEdges_empty :
    empty.boundaryEdges = [⟨(FareyVertex.zero, FareyVertex.infty), isFareyEdge_zero_infty⟩] := by
  refine List.ext_getElem (by simp) fun k hk _ ↦ ?_
  have hk0 : k = 0 := by simp at hk; omega
  subst hk0; apply Subtype.ext; apply Prod.ext <;>
    simp only [boundaryEdges_def, List.getElem_map, List.getElem_finRange, boundaryEdge_fst,
      boundaryEdge_snd, List.getElem_singleton]
  · rw [← empty.vertex_zero]; congr 1
  · rw [← empty.vertex_last]; congr 1

/-- Boundary $\partial\{\underline{1}\} = \{[\underline{0}, \underline{1}], [\underline{1},
\underline{\infty}]\}$ (`fib.tex:1489--1490`; see also `IdealSet.m_root` and
`IdealSet.Phi_root`). -/
theorem boundaryEdges_root :
    root.boundaryEdges =
      [⟨(FareyVertex.zero, FareyVertex.one), by decide⟩,
       ⟨(FareyVertex.one, FareyVertex.infty), by decide⟩] := by
  have hs : root.sortedList = [PosRatPair.one] := by
    apply List.SortedLT.eq_of_mem_iff root.sortedLT_sortedList
      (List.sortedLT_iff_pairwise.mpr (List.pairwise_singleton _ _))
    simp
  have hv1 : root.vertex 1 = FareyVertex.one := by simp [vertex_def, vertexList_def, hs]
  refine List.ext_getElem (by simp) fun k hk _ ↦ ?_
  have hk2 : k < 2 := by simpa using hk
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;>
    apply Subtype.ext <;> apply Prod.ext <;>
    simp only [boundaryEdges_def, List.getElem_map, List.getElem_finRange, boundaryEdge_fst,
      boundaryEdge_snd, List.getElem_cons_zero, List.getElem_cons_succ]
  · rw [← root.vertex_zero]; congr 1
  · rw [← hv1]; congr 1
  · rw [← hv1]; congr 1
  · rw [← root.vertex_last]; congr 1

theorem empty_insertMediant_zero : empty.insertMediant ⟨0, empty.one_le_m⟩ = root := by
  ext v; simp only [mem_carrier, mem_insertMediant, notMem_empty, or_false, mem_root]
  have hm : (empty.isFareyEdge_vertex ⟨0, empty.one_le_m⟩).mediant = PosRatPair.one := by
    ext <;> simp only [IsFareyEdge.mediant_x, IsFareyEdge.mediant_y,
      show (⟨0, empty.one_le_m⟩ : Fin empty.m).castSucc = 0 from Fin.ext rfl,
      show (⟨0, empty.one_le_m⟩ : Fin empty.m).succ = Fin.last empty.m from
        Fin.ext (by simp [m_empty]),
      vertex_zero, vertex_last, FareyVertex.zero_x, FareyVertex.zero_y, FareyVertex.infty_x,
      FareyVertex.infty_y, PosRatPair.one_x, PosRatPair.one_y]
  rw [hm]

theorem numberOp_empty :
    numberOp 0 (FreeAbelianGroup.of ⟨empty, m_empty⟩) = FreeAbelianGroup.of ⟨empty, m_empty⟩ := by
  simpa [maxSet_empty] using numberOp_of 0 ⟨empty, m_empty⟩

theorem numberOp_root :
    numberOp 1 (FreeAbelianGroup.of ⟨root, m_root⟩) = FreeAbelianGroup.of ⟨root, m_root⟩ := by
  have hmax : root.maxSet = {PosRatPair.one} := by
    ext u; simp only [mem_maxSet, mem_root, Finset.mem_singleton]
    exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ by subst h; exact ⟨rfl,
      PosRatPair.one.lt_upperChild.ne', PosRatPair.one.lowerChild_lt.ne⟩⟩
  simpa [hmax] using numberOp_of 1 ⟨root, m_root⟩

end IdealSet

end Papers.arxiv_2105_14537

end
