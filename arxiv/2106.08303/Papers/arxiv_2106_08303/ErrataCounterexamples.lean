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
public import Papers.arxiv_2106_08303.Characterization
public import Papers.arxiv_2106_08303.EdgeDeletion
public import Papers.arxiv_2106_08303.GeneralBounds

/-!
# Compiling Counterexamples for Source Discrepancies (`arXiv:2106.08303v2`)

Machine-checked counterexamples for the three boundary cases documented in
`README.md#formalization-notes`:

1. **Section 2, Remark 2.8 (`main.tex`, lines 230--232, `k = 2`)**:
   `ternaryGraph_two_S_not_isDistKResolvingSet` and `ternaryGraph_two_distKDim_ne_two` show that
   for `k = 2`, the `2 + 3^2 = 11`-vertex ternary construction `ternaryGraph 2` is not resolved
   by `S = {a_0, a_1}` (vertices `b_0` and `c_{(0,2)}` share distance-`2` code `(1, 3)`) and
   satisfies `(ternaryGraph 2).distKDim 2 ≠ 2`.
2. **Section 3, Theorem 3.3 (`\label{adimch}`, `main.tex`, lines 284--288, `n = 1`)**:
   `adimch_fin_one_counterexample` shows that `⊤ : SimpleGraph (Fin 1)` belongs to
   $\mathcal{H}_1 \setminus \mathcal{H}_0$ (`IsInAdimClass 1 ⊤ ∧ ¬ IsInAdimClass 0 ⊤`), yet
   `(⊤ : SimpleGraph (Fin 1)).distKDim 1 = 0 ≠ 1`.
3. **Section 6, Remark 6.8(a) (`main.tex`, lines 787--791, `k = 2`)**:
   `edgeDelTwoCounterexample` (`SimpleGraph (Fin 13)`) with edge `e = s(0, 4)` satisfies both
   `G.Connected` and `(G.deleteEdges {s(0, 4)}).Connected`, yet has `G.distKDim 2 = 5` and
   `(G.deleteEdges {s(0, 4)}).distKDim 2 = 7 = G.distKDim 2 + 2`, disproving the unrestricted
   inequality `dim_2(G - e) ≤ dim_2(G) + 1` (`not_kdim_two_edge_deletion_unrestricted`).
-/

@[expose] public section

namespace Papers.arxiv_2106_08303

open SimpleGraph Finset

section DecidableDistKTwo

private def distKTwoBool {V : Type*} [DecidableEq V] (adj : V → V → Bool)
    (elems : List V) (x y : V) : ℕ :=
  if x = y then 0
  else if adj x y then 1
  else if elems.any fun z ↦ adj x z && adj z y then 2
  else 3

private lemma distK_two_eq_distKTwoBool {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {adj : V → V → Bool} {elems : List V}
    (hadj_iff : ∀ u v : V, adj u v = true ↔ G.Adj u v)
    (helems : ∀ v : V, v ∈ elems) (x y : V) :
    G.distK 2 x y = distKTwoBool adj elems x y := by
  by_cases hxy : x = y
  · subst hxy; simp [distKTwoBool]
  · by_cases hadj : G.Adj x y
    · have hadj_b : adj x y = true := (hadj_iff x y).mpr hadj
      simp only [distKTwoBool, hxy, ↓reduceIte, hadj_b]
      rw [distK_eq_min_of_reachable hadj.reachable, G.dist_eq_one_iff_adj.mpr hadj]
      decide
    · have hadj_b : adj x y = false := Bool.eq_false_iff.mpr fun h ↦ hadj ((hadj_iff x y).mp h)
      have h2_iff : (elems.any fun z ↦ adj x z && adj z y) = true ↔
          ∃ z : V, G.Adj x z ∧ G.Adj z y := by
        simp only [List.any_eq_true, Bool.and_eq_true, hadj_iff]
        exact ⟨fun ⟨z, _, h1, h2⟩ ↦ ⟨z, h1, h2⟩, fun ⟨z, h1, h2⟩ ↦ ⟨z, helems z, h1, h2⟩⟩
      by_cases h2 : ∃ z : V, G.Adj x z ∧ G.Adj z y
      · have h2_b : (elems.any fun z ↦ adj x z && adj z y) = true := h2_iff.mpr h2
        simp only [distKTwoBool, hxy, ↓reduceIte, hadj_b, Bool.false_eq_true, h2_b]
        obtain ⟨z, hxz, hzy⟩ := h2
        let p : G.Walk x y := Walk.cons hxz (Walk.cons hzy Walk.nil)
        have hreach : G.Reachable x y := p.reachable
        have hle2 : G.dist x y ≤ 2 := dist_le p
        have hge2 : 2 ≤ G.dist x y := by
          by_contra hlt
          have hle1 : G.dist x y ≤ 1 := by omega
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
          · exact hxy (hreach.dist_eq_zero_iff.mp h0)
          · exact hadj (G.dist_eq_one_iff_adj.mp h1)
        rw [distK_eq_min_of_reachable hreach, le_antisymm hle2 hge2]
        decide
      · have h2_b : (elems.any fun z ↦ adj x z && adj z y) = false :=
          Bool.eq_false_iff.mpr fun h ↦ h2 (h2_iff.mp h)
        simp only [distKTwoBool, hxy, ↓reduceIte, hadj_b, Bool.false_eq_true, h2_b]
        by_cases hreach : G.Reachable x y
        · rw [distK_eq_min_of_reachable hreach]
          obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
          have hge3 : 3 ≤ G.dist x y := by
            rw [← hp]
            cases p with
            | nil => exact (hxy rfl).elim
            | cons h1 q1 =>
              cases q1 with
              | nil => exact (hadj h1).elim
              | cons h2' q2 =>
                cases q2 with
                | nil => exact (h2 ⟨_, h1, h2'⟩).elim
                | cons _ _ => simp
          omega
        · exact distK_eq_add_one_of_not_reachable hreach 2

private def isResolvingList {V : Type*} [DecidableEq V] (adj : V → V → Bool)
    (elems : List V) (L : List V) : Bool :=
  elems.all fun x ↦
    elems.all fun y ↦
      decide (x = y) ||
        L.any fun z ↦ decide (distKTwoBool adj elems x z ≠ distKTwoBool adj elems y z)

private lemma isResolvingList_eq_true_of_superset {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {adj : V → V → Bool} {elems : List V}
    (hadj_iff : ∀ u v : V, adj u v = true ↔ G.Adj u v)
    (helems : ∀ v : V, v ∈ elems) {S : Finset V} {L : List V}
    (hsub : ∀ z ∈ S, z ∈ L) (hS : G.IsDistKResolvingSet 2 (S : Set V)) :
    isResolvingList adj elems L = true := by
  rw [G.isDistKResolvingSet_iff_distK] at hS
  simp only [isResolvingList, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    List.any_eq_true]
  intro x _ y _
  by_cases hxy : x = y
  · exact Or.inl hxy
  · right
    obtain ⟨z, hzS, hne⟩ := hS hxy
    rw [G.distK_comm 2 z x, G.distK_comm 2 z y,
      distK_two_eq_distKTwoBool hadj_iff helems,
      distK_two_eq_distKTwoBool hadj_iff helems] at hne
    exact ⟨z, hsub z (Finset.mem_coe.mp hzS), hne⟩

private lemma exists_sublistsLen_superset {V : Type*} [Fintype V]
    {elems : List V} (hnodup : elems.Nodup) (helems : ∀ v : V, v ∈ elems)
    {S : Finset V} {m : ℕ} (hm : m ≤ Fintype.card V) (hcard : S.card ≤ m) :
    ∃ L ∈ elems.sublistsLen m, ∀ z ∈ S, z ∈ L := by
  classical
  obtain ⟨S', hSS', hS'card⟩ := Finset.exists_superset_card_eq hcard hm
  refine ⟨elems.filter (fun x ↦ decide (x ∈ S')), ?_, ?_⟩
  · rw [List.mem_sublistsLen]
    refine ⟨List.filter_sublist, ?_⟩
    have hperm : (elems.filter (fun x ↦ decide (x ∈ S'))).Perm S'.toList := by
      rw [List.perm_ext_iff_of_nodup (hnodup.filter _) S'.nodup_toList]
      intro x
      simp [helems x]
    rw [hperm.length_eq, Finset.length_toList, hS'card]
  · intro z hzS
    simp [helems z, hSS' hzS]

end DecidableDistKTwo

section Remark28Counterexample

private def ternaryTwoAdj : TernaryVert 2 → TernaryVert 2 → Bool
  | .inl (.inl i), .inl (.inr j) => decide (i = j)
  | .inl (.inl i), .inr w => decide (w.1 i = 0)
  | .inl (.inr i), .inl (.inl j) => decide (j = i)
  | .inl (.inr i), .inr w => decide (w.1 i = 1)
  | .inr w, .inl (.inl j) => decide (w.1 j = 0)
  | .inr w, .inl (.inr j) => decide (w.1 j = 1)
  | _, _ => false

private lemma ternaryTwoAdj_iff (u v : TernaryVert 2) :
    ternaryTwoAdj u v = true ↔ (ternaryGraph 2).Adj u v := by
  match u, v with
  | .inl (.inl i), .inl (.inr j) => exact decide_eq_true_iff
  | .inl (.inl i), .inr w => exact decide_eq_true_iff
  | .inl (.inr i), .inl (.inl j) => exact decide_eq_true_iff
  | .inl (.inr i), .inr w => exact decide_eq_true_iff
  | .inr w, .inl (.inl j) => exact decide_eq_true_iff
  | .inr w, .inl (.inr j) => exact decide_eq_true_iff
  | .inl (.inl _), .inl (.inl _) => exact ⟨Bool.noConfusion, False.elim⟩
  | .inl (.inr _), .inl (.inr _) => exact ⟨Bool.noConfusion, False.elim⟩
  | .inr _, .inr _ => exact ⟨Bool.noConfusion, False.elim⟩

private def mkTernaryTwoWord (a b : Fin 3) (h : ![a, b] ∉ Set.range (excludedTernaryWord 2)) :
    TernaryVert 2 :=
  .inr ⟨![a, b], h⟩

private def ternaryTwoElems : List (TernaryVert 2) :=
  [.inl (.inl 0), .inl (.inl 1), .inl (.inr 0), .inl (.inr 1),
   mkTernaryTwoWord 0 0 (by decide),
   mkTernaryTwoWord 0 2 (by decide),
   mkTernaryTwoWord 1 1 (by decide),
   mkTernaryTwoWord 1 2 (by decide),
   mkTernaryTwoWord 2 0 (by decide),
   mkTernaryTwoWord 2 1 (by decide),
   mkTernaryTwoWord 2 2 (by decide)]

private lemma ternaryTwoElems_nodup : ternaryTwoElems.Nodup := by decide

private lemma mem_ternaryTwoElems (v : TernaryVert 2) : v ∈ ternaryTwoElems := by
  rcases v with (i | i) | ⟨w, hw⟩
  · fin_cases i <;> decide
  · fin_cases i <;> decide
  · generalize ha : w 0 = a, hb : w 1 = b
    have hw_eq : w = ![a, b] := by
      ext j; fin_cases j <;> simp [ha, hb]
    subst hw_eq
    (fin_cases a) <;> (fin_cases b)
    all_goals
      first
      | exact absurd
          (by decide : (![_, _] : Fin 2 → Fin 3) ∈ Set.range (excludedTernaryWord 2)) hw
      | decide +revert

/-- Counterexample for **Remark 2.8** (`k = 2`): in `ternaryGraph 2`, the canonical set
`S = {a_0, a_1}` is not a distance-`2` resolving set (for instance, `b_0` and `c_{(0,2)}` share
the identical distance-`2` code `(1, 3)`). -/
theorem ternaryGraph_two_S_not_isDistKResolvingSet :
    ¬ (ternaryGraph 2).IsDistKResolvingSet 2
      (({Sum.inl (Sum.inl 0), Sum.inl (Sum.inl 1)} : Finset (TernaryVert 2)) :
        Set (TernaryVert 2)) := by
  intro hS
  have hsub : ∀ z ∈ ({Sum.inl (Sum.inl 0), Sum.inl (Sum.inl 1)} : Finset (TernaryVert 2)),
      z ∈ ([.inl (.inl 0), .inl (.inl 1)] : List (TernaryVert 2)) := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    exact hz
  have htrue := isResolvingList_eq_true_of_superset ternaryTwoAdj_iff mem_ternaryTwoElems hsub hS
  have hfalse :
      isResolvingList ternaryTwoAdj ternaryTwoElems [.inl (.inl 0), .inl (.inl 1)] = false := by
    decide
  rw [htrue] at hfalse
  cases hfalse

/-- Counterexample for **Remark 2.8** (`k = 2`): `(ternaryGraph 2).distKDim 2 ≠ 2`. -/
theorem ternaryGraph_two_distKDim_ne_two : (ternaryGraph 2).distKDim 2 ≠ 2 := by
  intro hdim
  obtain ⟨S, hcard, hS⟩ := (ternaryGraph 2).exists_finset_card_eq_distKDim 2
  rw [hdim] at hcard
  have hcard11 : 2 ≤ Fintype.card (TernaryVert 2) := by
    rw [card_ternaryVert]; decide
  obtain ⟨L, hLmem, hLsub⟩ :=
    exists_sublistsLen_superset ternaryTwoElems_nodup mem_ternaryTwoElems hcard11 hcard.le
  have htrue := isResolvingList_eq_true_of_superset ternaryTwoAdj_iff mem_ternaryTwoElems hLsub hS
  have hall : (ternaryTwoElems.sublistsLen 2).all
      (fun M ↦ !isResolvingList ternaryTwoAdj ternaryTwoElems M) = true := by decide
  rw [List.all_eq_true] at hall
  have hfalse := hall L hLmem
  simp [htrue] at hfalse

end Remark28Counterexample

section Remark68Counterexample

/-- Boolean adjacency predicate for `edgeDelTwoCounterexample` on `Fin 13`.
Side `A` has twin pair `{0, 10}` and twin triple `{1, 2, 3}` (a `K_3`) adjacent to `{0, 10, 8}`;
side `B` has twin pair `{4, 11}` and twin triple `{5, 6, 7}` (a `K_3`) adjacent to `{4, 11, 9}`;
`8 ~ 12 ~ 9` keeps `G - e` connected when `e = s(0, 4)` is deleted. -/
def edgeDelTwoAdjBool (u v : Fin 13) : Bool :=
  (u != v) &&
  (((u == 0 || u == 10 || u == 8) && (v == 1 || v == 2 || v == 3)) ||
   ((v == 0 || v == 10 || v == 8) && (u == 1 || u == 2 || u == 3)) ||
   ((u == 1 || u == 2 || u == 3) && (v == 1 || v == 2 || v == 3)) ||
   ((u == 4 || u == 11 || u == 9) && (v == 5 || v == 6 || v == 7)) ||
   ((v == 4 || v == 11 || v == 9) && (u == 5 || u == 6 || u == 7)) ||
   ((u == 5 || u == 6 || u == 7) && (v == 5 || v == 6 || v == 7)) ||
   (u == 0 && v == 4) || (u == 4 && v == 0) ||
   (u == 8 && v == 12) || (u == 12 && v == 8) ||
   (u == 9 && v == 12) || (u == 12 && v == 9))

private def edgeDelTwoDelAdjBool (u v : Fin 13) : Bool :=
  edgeDelTwoAdjBool u v && !((u == 0 && v == 4) || (u == 4 && v == 0))

/-- A 13-vertex connected graph witnessing `dim_2(G - e) = dim_2(G) + 2` with both `G` and
`G - e` connected (`e = s(0, 4)`): `dim_2(G) = 5` and `dim_2(G - e) = 7`. -/
def edgeDelTwoCounterexample : SimpleGraph (Fin 13) where
  Adj u v := edgeDelTwoAdjBool u v = true
  symm := ⟨fun u v ↦ by revert u v; decide⟩
  loopless := ⟨fun x ↦ by revert x; decide⟩

private lemma edgeDelTwoAdjBool_iff (u v : Fin 13) :
    edgeDelTwoAdjBool u v = true ↔ edgeDelTwoCounterexample.Adj u v := Iff.rfl

private lemma edgeDelTwoDelAdjBool_iff (u v : Fin 13) :
    edgeDelTwoDelAdjBool u v = true ↔ (edgeDelTwoCounterexample.deleteEdges {s(0, 4)}).Adj u v := by
  rw [deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
  change edgeDelTwoDelAdjBool u v = true ↔
    edgeDelTwoAdjBool u v = true ∧ ¬(u = 0 ∧ v = 4 ∨ u = 4 ∧ v = 0)
  revert u v
  decide

/-- The edge `s(0, 4)` belongs to `edgeDelTwoCounterexample`. -/
theorem edgeDelTwoCounterexample_adj : edgeDelTwoCounterexample.Adj 0 4 :=
  (edgeDelTwoAdjBool_iff 0 4).mp (by decide)

/-- Both `edgeDelTwoCounterexample` and `edgeDelTwoCounterexample.deleteEdges {s(0, 4)}` are
connected. -/
theorem edgeDelTwoCounterexample_del_connected :
    (edgeDelTwoCounterexample.deleteEdges {s(0, 4)}).Connected := by
  let H := edgeDelTwoCounterexample.deleteEdges {s(0, 4)}
  have h01 : H.Adj 0 1 := (edgeDelTwoDelAdjBool_iff 0 1).mp (by decide)
  have h12 : H.Adj 1 2 := (edgeDelTwoDelAdjBool_iff 1 2).mp (by decide)
  have h13 : H.Adj 1 3 := (edgeDelTwoDelAdjBool_iff 1 3).mp (by decide)
  have h18 : H.Adj 1 8 := (edgeDelTwoDelAdjBool_iff 1 8).mp (by decide)
  have h110 : H.Adj 1 10 := (edgeDelTwoDelAdjBool_iff 1 10).mp (by decide)
  have h812 : H.Adj 8 12 := (edgeDelTwoDelAdjBool_iff 8 12).mp (by decide)
  have h129 : H.Adj 12 9 := (edgeDelTwoDelAdjBool_iff 12 9).mp (by decide)
  have h95 : H.Adj 9 5 := (edgeDelTwoDelAdjBool_iff 9 5).mp (by decide)
  have h54 : H.Adj 5 4 := (edgeDelTwoDelAdjBool_iff 5 4).mp (by decide)
  have h56 : H.Adj 5 6 := (edgeDelTwoDelAdjBool_iff 5 6).mp (by decide)
  have h57 : H.Adj 5 7 := (edgeDelTwoDelAdjBool_iff 5 7).mp (by decide)
  have h511 : H.Adj 5 11 := (edgeDelTwoDelAdjBool_iff 5 11).mp (by decide)
  have hreach1 : ∀ v : Fin 13, H.Reachable 1 v := by
    intro v
    have r10 : H.Reachable 1 0 := h01.symm.reachable
    have r12 : H.Reachable 1 2 := h12.reachable
    have r13 : H.Reachable 1 3 := h13.reachable
    have r18 : H.Reachable 1 8 := h18.reachable
    have r112 : H.Reachable 1 12 := r18.trans h812.reachable
    have r19 : H.Reachable 1 9 := r112.trans h129.reachable
    have r15 : H.Reachable 1 5 := r19.trans h95.reachable
    fin_cases v
    · exact r10
    · exact Reachable.refl 1
    · exact r12
    · exact r13
    · exact r15.trans h54.reachable
    · exact r15
    · exact r15.trans h56.reachable
    · exact r15.trans h57.reachable
    · exact r18
    · exact r19
    · exact h110.reachable
    · exact r15.trans h511.reachable
    · exact r112
  exact ⟨fun u v ↦ (hreach1 u).symm.trans (hreach1 v)⟩

/-- `edgeDelTwoCounterexample` is connected. -/
theorem edgeDelTwoCounterexample_connected : edgeDelTwoCounterexample.Connected :=
  edgeDelTwoCounterexample_del_connected.mono (deleteEdges_le _)

private lemma isMetricGenerator_of_isDistKResolvingSet {V : Type*} {G : SimpleGraph V}
    {k : ℕ} {S : Set V} (hS : G.IsDistKResolvingSet k S) : G.IsMetricGenerator S := by
  intro x y hxy
  obtain ⟨z, hzS, hdiff⟩ := hS hxy
  exact ⟨z, hzS, fun heq ↦ hdiff (by simp only [edistK_def, heq])⟩

private lemma edgeDelTwo_twin_of_decide {u v : Fin 13} (hne : u ≠ v)
    (hadj : ∀ z : Fin 13, z ≠ u → z ≠ v →
      (edgeDelTwoAdjBool u z = true ↔ edgeDelTwoAdjBool v z = true)) :
    edgeDelTwoCounterexample.IsTwin u v := by
  rw [edgeDelTwoCounterexample.isTwin_iff_forall_adj_of_ne]
  exact ⟨hne, hadj⟩

private lemma edgeDelTwo_twin_12 : edgeDelTwoCounterexample.IsTwin 1 2 :=
  edgeDelTwo_twin_of_decide (by decide) (fun z h1 h2 ↦ by revert z h1 h2; decide)

private lemma edgeDelTwo_twin_13 : edgeDelTwoCounterexample.IsTwin 1 3 :=
  edgeDelTwo_twin_of_decide (by decide) (fun z h1 h2 ↦ by revert z h1 h2; decide)

private lemma edgeDelTwo_twin_23 : edgeDelTwoCounterexample.IsTwin 2 3 :=
  edgeDelTwo_twin_of_decide (by decide) (fun z h1 h2 ↦ by revert z h1 h2; decide)

private lemma edgeDelTwo_twin_56 : edgeDelTwoCounterexample.IsTwin 5 6 :=
  edgeDelTwo_twin_of_decide (by decide) (fun z h1 h2 ↦ by revert z h1 h2; decide)

private lemma edgeDelTwo_twin_57 : edgeDelTwoCounterexample.IsTwin 5 7 :=
  edgeDelTwo_twin_of_decide (by decide) (fun z h1 h2 ↦ by revert z h1 h2; decide)

private lemma edgeDelTwo_twin_67 : edgeDelTwoCounterexample.IsTwin 6 7 :=
  edgeDelTwo_twin_of_decide (by decide) (fun z h1 h2 ↦ by revert z h1 h2; decide)

private lemma edgeDelTwoDel_twin_of_decide {u v : Fin 13} (hne : u ≠ v)
    (hadj : ∀ z : Fin 13, z ≠ u → z ≠ v →
      (edgeDelTwoDelAdjBool u z = true ↔ edgeDelTwoDelAdjBool v z = true)) :
    (edgeDelTwoCounterexample.deleteEdges {s(0, 4)}).IsTwin u v := by
  rw [(edgeDelTwoCounterexample.deleteEdges {s(0, 4)}).isTwin_iff_forall_adj_of_ne]
  exact ⟨hne, fun z hzu hzv ↦ (edgeDelTwoDelAdjBool_iff u z).symm.trans
    ((hadj z hzu hzv).trans (edgeDelTwoDelAdjBool_iff v z))⟩

private lemma edgeDelTwoDel_twin_010 :
    (edgeDelTwoCounterexample.deleteEdges {s(0, 4)}).IsTwin 0 10 :=
  edgeDelTwoDel_twin_of_decide (by decide) (fun z h1 h2 ↦ by revert z h1 h2; decide)

private lemma edgeDelTwoDel_twin_411 :
    (edgeDelTwoCounterexample.deleteEdges {s(0, 4)}).IsTwin 4 11 :=
  edgeDelTwoDel_twin_of_decide (by decide) (fun z h1 h2 ↦ by revert z h1 h2; decide)

private lemma edgeDelTwoDel_twin_of_edgeDelTwo_twin {u v : Fin 13}
    (hu0 : u ≠ 0) (hu4 : u ≠ 4) (hv0 : v ≠ 0) (hv4 : v ≠ 4)
    (ht : edgeDelTwoCounterexample.IsTwin u v) :
    (edgeDelTwoCounterexample.deleteEdges {s(0, 4)}).IsTwin u v := by
  rw [(edgeDelTwoCounterexample.deleteEdges {s(0, 4)}).isTwin_iff_forall_adj_of_ne]
  obtain ⟨hne, h⟩ := (edgeDelTwoCounterexample.isTwin_iff_forall_adj_of_ne u v).mp ht
  refine ⟨hne, fun z hzu hzv ↦ ?_⟩
  simp only [deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
  have h1 : ¬(u = 0 ∧ z = 4 ∨ u = 4 ∧ z = 0) := by omega
  have h2 : ¬(v = 0 ∧ z = 4 ∨ v = 4 ∧ z = 0) := by omega
  simp only [h1, h2, not_false_eq_true, and_true]
  exact h z hzu hzv

private lemma card_inter_triple_ge_two {α : Type*} [DecidableEq α] {S : Finset α} {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h1 : ((S : Set α) ∩ {a, b}).Nonempty)
    (h2 : ((S : Set α) ∩ {a, c}).Nonempty)
    (h3 : ((S : Set α) ∩ {b, c}).Nonempty) :
    2 ≤ (S ∩ {a, b, c}).card := by
  have heq : S ∩ {a, b, c} = (S.filter fun x ↦ x = a ∨ x = b ∨ x = c) := by
    ext x; simp
  rw [heq]
  obtain ⟨x1, hx1S, hx1⟩ := h1
  obtain ⟨x2, hx2S, hx2⟩ := h2
  obtain ⟨x3, hx3S, hx3⟩ := h3
  replace hx1S : x1 ∈ S := Finset.mem_coe.mp hx1S
  replace hx2S : x2 ∈ S := Finset.mem_coe.mp hx2S
  replace hx3S : x3 ∈ S := Finset.mem_coe.mp hx3S
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx1 hx2 hx3
  rcases hx1 with rfl | rfl
  · rcases hx3 with rfl | rfl
    · exact Finset.one_lt_card.mpr ⟨x1, by simp [hx1S], x3, by simp [hx3S], hab⟩
    · exact Finset.one_lt_card.mpr ⟨x1, by simp [hx1S], x3, by simp [hx3S], hac⟩
  · rcases hx2 with rfl | rfl
    · exact Finset.one_lt_card.mpr ⟨x2, by simp [hx2S], x1, by simp [hx1S], hab⟩
    · exact Finset.one_lt_card.mpr ⟨x1, by simp [hx1S], x2, by simp [hx2S], hbc⟩

/-- `edgeDelTwoCounterexample.distKDim 2 = 5` (resolved by `{1, 2, 5, 6, 12}` and by no `4`-set). -/
theorem distKDim_two_edgeDelTwoCounterexample : edgeDelTwoCounterexample.distKDim 2 = 5 := by
  refine le_antisymm ?_ ?_
  · have hres : edgeDelTwoCounterexample.IsDistKResolvingSet 2
        (({1, 2, 5, 6, 12} : Finset (Fin 13)) : Set (Fin 13)) := by
      rw [edgeDelTwoCounterexample.isDistKResolvingSet_iff_distK]
      intro x y hxy
      have htrue :
          isResolvingList edgeDelTwoAdjBool (List.finRange 13) [1, 2, 5, 6, 12] = true := by
        decide
      simp only [isResolvingList, List.all_eq_true, List.mem_finRange, forall_true_left,
        Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at htrue
      rcases htrue x y with rfl | ⟨z, hzL, hne⟩
      · exact (hxy rfl).elim
      · refine ⟨z, ?_, ?_⟩
        · simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff]
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hzL
          exact hzL
        · rw [edgeDelTwoCounterexample.distK_comm 2 z x, edgeDelTwoCounterexample.distK_comm 2 z y,
            distK_two_eq_distKTwoBool edgeDelTwoAdjBool_iff List.mem_finRange,
            distK_two_eq_distKTwoBool edgeDelTwoAdjBool_iff List.mem_finRange]
          exact hne
    exact (distKDim_le_of_isDistKResolvingSet hres).trans_eq (by decide)
  · by_contra hlt
    obtain ⟨S, hcard, hS⟩ := edgeDelTwoCounterexample.exists_finset_card_eq_distKDim 2
    have hA : 2 ≤ (S ∩ {1, 2, 3}).card := card_inter_triple_ge_two (by decide) (by decide)
      (by decide)
      (obs_twin edgeDelTwo_twin_12 2 (isMetricGenerator_of_isDistKResolvingSet hS) hS).2
      (obs_twin edgeDelTwo_twin_13 2 (isMetricGenerator_of_isDistKResolvingSet hS) hS).2
      (obs_twin edgeDelTwo_twin_23 2 (isMetricGenerator_of_isDistKResolvingSet hS) hS).2
    have hB : 2 ≤ (S ∩ {5, 6, 7}).card := card_inter_triple_ge_two (by decide) (by decide)
      (by decide)
      (obs_twin edgeDelTwo_twin_56 2 (isMetricGenerator_of_isDistKResolvingSet hS) hS).2
      (obs_twin edgeDelTwo_twin_57 2 (isMetricGenerator_of_isDistKResolvingSet hS) hS).2
      (obs_twin edgeDelTwo_twin_67 2 (isMetricGenerator_of_isDistKResolvingSet hS) hS).2
    have hdisj : Disjoint (S ∩ {1, 2, 3}) (S ∩ {5, 6, 7}) :=
      Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
        omega
    have hunion_sub : (S ∩ {1, 2, 3}) ∪ (S ∩ {5, 6, 7}) ⊆ S :=
      Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
    have hle := Finset.card_le_card hunion_sub
    rw [Finset.card_union_of_disjoint hdisj] at hle
    have hScard4 : S.card = 4 := by omega
    have hSeq : S = (S ∩ {1, 2, 3}) ∪ (S ∩ {5, 6, 7}) :=
      (Finset.eq_of_subset_of_card_le hunion_sub
        (by rw [Finset.card_union_of_disjoint hdisj]; omega)).symm
    have hA_eq2 : (S ∩ {1, 2, 3}).card = 2 := by omega
    have hnot_all : ¬ ({1, 2, 3} ⊆ S) := by
      intro hsub3
      have h3 : ({1, 2, 3} : Finset (Fin 13)) ⊆ S ∩ {1, 2, 3} :=
        Finset.subset_inter hsub3 (Finset.Subset.refl _)
      have hc := Finset.card_le_card h3
      have hcard3 : ({1, 2, 3} : Finset (Fin 13)).card = 3 := by decide
      omega
    obtain ⟨x, hx3, hxS⟩ := Finset.not_subset.mp hnot_all
    have hSsub : ∀ z ∈ S, z ∈ ({1, 2, 3, 5, 6, 7} : Finset (Fin 13)) := by
      intro z hz
      rw [hSeq, Finset.mem_union] at hz
      rcases hz with hz1 | hz2
      · simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hz1 ⊢; omega
      · simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hz2 ⊢; omega
    have hx_ne8 : x ≠ 8 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx3
      omega
    obtain ⟨z, hzS_coe, hdiff⟩ := (edgeDelTwoCounterexample.isDistKResolvingSet_iff_distK 2 _).mp hS
      hx_ne8
    have hzS : z ∈ S := Finset.mem_coe.mp hzS_coe
    have hz6 := hSsub z hzS
    rw [edgeDelTwoCounterexample.distK_comm 2 z x, edgeDelTwoCounterexample.distK_comm 2 z 8,
      distK_two_eq_distKTwoBool edgeDelTwoAdjBool_iff List.mem_finRange,
      distK_two_eq_distKTwoBool edgeDelTwoAdjBool_iff List.mem_finRange] at hdiff
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx3 hz6
    rcases hx3 with rfl | rfl | rfl <;>
      rcases hz6 with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact absurd hzS hxS | exact hdiff (by decide)

/-- `(edgeDelTwoCounterexample.deleteEdges {s(0, 4)}).distKDim 2 = 7` (resolved by
`{0, 1, 2, 4, 5, 6, 12}` and by no `6`-set). -/
theorem distKDim_two_edgeDelTwoCounterexample_del :
    (edgeDelTwoCounterexample.deleteEdges {s(0, 4)}).distKDim 2 = 7 := by
  let H := edgeDelTwoCounterexample.deleteEdges {s(0, 4)}
  refine le_antisymm ?_ ?_
  · have hres : H.IsDistKResolvingSet 2
        (({0, 1, 2, 4, 5, 6, 12} : Finset (Fin 13)) : Set (Fin 13)) := by
      rw [H.isDistKResolvingSet_iff_distK]
      intro x y hxy
      have htrue :
          isResolvingList edgeDelTwoDelAdjBool (List.finRange 13) [0, 1, 2, 4, 5, 6, 12] = true :=
        by decide
      simp only [isResolvingList, List.all_eq_true, List.mem_finRange, forall_true_left,
        Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at htrue
      rcases htrue x y with rfl | ⟨z, hzL, hne⟩
      · exact (hxy rfl).elim
      · refine ⟨z, ?_, ?_⟩
        · simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff]
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hzL
          exact hzL
        · rw [H.distK_comm 2 z x, H.distK_comm 2 z y,
            distK_two_eq_distKTwoBool edgeDelTwoDelAdjBool_iff List.mem_finRange,
            distK_two_eq_distKTwoBool edgeDelTwoDelAdjBool_iff List.mem_finRange]
          exact hne
    exact (distKDim_le_of_isDistKResolvingSet hres).trans_eq (by decide)
  · by_contra hlt
    obtain ⟨S, hcard, hS⟩ := H.exists_finset_card_eq_distKDim 2
    dsimp only [H] at hcard
    have hA : 2 ≤ (S ∩ {1, 2, 3}).card := card_inter_triple_ge_two (by decide) (by decide)
      (by decide)
      (obs_twin (edgeDelTwoDel_twin_of_edgeDelTwo_twin (by decide) (by decide) (by decide)
        (by decide) edgeDelTwo_twin_12) 2 (isMetricGenerator_of_isDistKResolvingSet hS) hS).2
      (obs_twin (edgeDelTwoDel_twin_of_edgeDelTwo_twin (by decide) (by decide) (by decide)
        (by decide) edgeDelTwo_twin_13) 2 (isMetricGenerator_of_isDistKResolvingSet hS) hS).2
      (obs_twin (edgeDelTwoDel_twin_of_edgeDelTwo_twin (by decide) (by decide) (by decide)
        (by decide) edgeDelTwo_twin_23) 2 (isMetricGenerator_of_isDistKResolvingSet hS) hS).2
    have hB : 2 ≤ (S ∩ {5, 6, 7}).card := card_inter_triple_ge_two (by decide) (by decide)
      (by decide)
      (obs_twin (edgeDelTwoDel_twin_of_edgeDelTwo_twin (by decide) (by decide) (by decide)
        (by decide) edgeDelTwo_twin_56) 2 (isMetricGenerator_of_isDistKResolvingSet hS) hS).2
      (obs_twin (edgeDelTwoDel_twin_of_edgeDelTwo_twin (by decide) (by decide) (by decide)
        (by decide) edgeDelTwo_twin_57) 2 (isMetricGenerator_of_isDistKResolvingSet hS) hS).2
      (obs_twin (edgeDelTwoDel_twin_of_edgeDelTwo_twin (by decide) (by decide) (by decide)
        (by decide) edgeDelTwo_twin_67) 2 (isMetricGenerator_of_isDistKResolvingSet hS) hS).2
    have h010 : 1 ≤ (S ∩ {0, 10}).card := by
      obtain ⟨z, hzS, hz⟩ :=
        (obs_twin edgeDelTwoDel_twin_010 2 (isMetricGenerator_of_isDistKResolvingSet hS) hS).2
      exact Finset.card_pos.mpr ⟨z, Finset.mem_inter.mpr ⟨Finset.mem_coe.mp hzS, by simpa using hz⟩⟩
    have h411 : 1 ≤ (S ∩ {4, 11}).card := by
      obtain ⟨z, hzS, hz⟩ :=
        (obs_twin edgeDelTwoDel_twin_411 2 (isMetricGenerator_of_isDistKResolvingSet hS) hS).2
      exact Finset.card_pos.mpr ⟨z, Finset.mem_inter.mpr ⟨Finset.mem_coe.mp hzS, by simpa using hz⟩⟩
    let S_part := (S ∩ {1, 2, 3}) ∪ (S ∩ {5, 6, 7}) ∪ (S ∩ {0, 10}) ∪ (S ∩ {4, 11})
    have hsub : S_part ⊆ S := by
      intro z hz
      simp only [S_part, Finset.mem_union, Finset.mem_inter] at hz
      rcases hz with (((h | h) | h) | h) <;> exact h.1
    have hpart_card : S_part.card =
        (S ∩ {1, 2, 3}).card + (S ∩ {5, 6, 7}).card + (S ∩ {0, 10}).card + (S ∩ {4, 11}).card := by
      dsimp only [S_part]
      rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
        Finset.card_union_of_disjoint]
      · exact Finset.disjoint_left.mpr fun z h1 h2 ↦ by
          simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at h1 h2; omega
      · exact Finset.disjoint_left.mpr fun z h1 h2 ↦ by
          simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_insert,
            Finset.mem_singleton] at h1 h2; omega
      · exact Finset.disjoint_left.mpr fun z h1 h2 ↦ by
          simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_insert,
            Finset.mem_singleton] at h1 h2; omega
    have hle := Finset.card_le_card hsub
    have hScard6 : S.card = 6 := by omega
    have hSeq : S = S_part :=
      (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    have h010_eq1 : (S ∩ {0, 10}).card = 1 := by omega
    have hnot_both : ¬ ({0, 10} ⊆ S) := by
      intro hsub2
      have h2 : ({0, 10} : Finset (Fin 13)) ⊆ S ∩ {0, 10} :=
        Finset.subset_inter hsub2 (Finset.Subset.refl _)
      have hc := Finset.card_le_card h2
      have hcard2 : ({0, 10} : Finset (Fin 13)).card = 2 := by decide
      omega
    obtain ⟨uA, huA2, huAS⟩ := Finset.not_subset.mp hnot_both
    have hS10 : ∀ z ∈ S, z ∈ ({0, 1, 2, 3, 4, 5, 6, 7, 10, 11} : Finset (Fin 13)) := by
      intro z hz
      rw [hSeq] at hz
      simp only [S_part, Finset.mem_union, Finset.mem_inter, Finset.mem_insert,
        Finset.mem_singleton] at hz ⊢
      omega
    have huA_ne8 : uA ≠ 8 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at huA2
      omega
    obtain ⟨z, hzS_coe, hdiff⟩ := (H.isDistKResolvingSet_iff_distK 2 _).mp hS huA_ne8
    have hzS : z ∈ S := Finset.mem_coe.mp hzS_coe
    have hz10 := hS10 z hzS
    rw [H.distK_comm 2 z uA, H.distK_comm 2 z 8,
      distK_two_eq_distKTwoBool edgeDelTwoDelAdjBool_iff List.mem_finRange,
      distK_two_eq_distKTwoBool edgeDelTwoDelAdjBool_iff List.mem_finRange] at hdiff
    simp only [Finset.mem_insert, Finset.mem_singleton] at huA2 hz10
    rcases huA2 with rfl | rfl <;>
      rcases hz10 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact absurd hzS huAS | exact hdiff (by decide)

/-- Counterexample for **Remark 6.8(a)** (`k = 2`): there exists a connected finite graph `G` and
an edge `e = s(u, w)` with `G - e` connected such that `dim_2(G - e) = dim_2(G) + 2`. -/
theorem not_kdim_two_edge_deletion_unrestricted :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (u w : V),
      G.Adj u w ∧ G.Connected ∧ (G.deleteEdges {s(u, w)}).Connected ∧
        (G.deleteEdges {s(u, w)}).distKDim 2 = G.distKDim 2 + 2 :=
  ⟨Fin 13, inferInstance, edgeDelTwoCounterexample, 0, 4,
    edgeDelTwoCounterexample_adj, edgeDelTwoCounterexample_connected,
    edgeDelTwoCounterexample_del_connected,
    by rw [distKDim_two_edgeDelTwoCounterexample_del, distKDim_two_edgeDelTwoCounterexample]⟩

end Remark68Counterexample

section Theorem33Counterexample

/-- Counterexample for **Theorem 3.3** (`\label{adimch}`, `main.tex`, lines 284--288) when
`[Nontrivial V]` is omitted: `K_1 = (⊤ : SimpleGraph (Fin 1))` belongs to
$\mathcal{H}_1 \setminus \mathcal{H}_0$ (`IsInAdimClass 1 ⊤ ∧ ¬ IsInAdimClass 0 ⊤`), yet
`(⊤ : SimpleGraph (Fin 1)).distKDim 1 = 0 ≠ 1`. -/
theorem adimch_fin_one_counterexample :
    IsInAdimClass 1 (⊤ : SimpleGraph (Fin 1)) ∧
      ¬ IsInAdimClass 0 (⊤ : SimpleGraph (Fin 1)) ∧
      (⊤ : SimpleGraph (Fin 1)).distKDim 1 = 0 ∧
      (⊤ : SimpleGraph (Fin 1)).distKDim 1 ≠ 1 := by
  let U : Set (Fin 1 ⊕ (Fin 1 → Bool)) := {Sum.inl 0}
  have hU : ∀ i : Fin 1, Sum.inl i ∈ U := fun i ↦ by fin_cases i; simp [U]
  let e : (⊤ : SimpleGraph (Fin 1)) ≃g (bitBipartiteGraph (⊤ : SimpleGraph (Fin 1))
      (⊥ : SimpleGraph (Fin 1 → Bool))).induce U :=
    { toFun := fun _ ↦ ⟨Sum.inl 0, by simp [U]⟩
      invFun := fun _ ↦ 0
      left_inv := fun i ↦ by fin_cases i; rfl
      right_inv := fun ⟨x, hx⟩ ↦ by
        rcases Set.mem_singleton_iff.mp hx with rfl; rfl
      map_rel_iff' := fun {a b} ↦ by
        fin_cases a; fin_cases b; simp }
  have hdim0 : (⊤ : SimpleGraph (Fin 1)).distKDim 1 = 0 :=
    Nat.eq_zero_of_le_zero <| (distKDim_le_of_isDistKResolvingSet
      (S := (∅ : Finset (Fin 1))) fun x y hxy ↦ absurd (Subsingleton.elim x y) hxy).trans_eq rfl
  refine ⟨⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩,
    ⊤, ⊥, U, hU, ⟨e⟩⟩, isInAdimClass_zero _, hdim0, by omega⟩

end Theorem33Counterexample

end Papers.arxiv_2106_08303
