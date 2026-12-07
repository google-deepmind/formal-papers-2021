module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davood Bakhshesh, Michael A. Henning,
   Dinabandhu Pradhan, "On the coalition number of trees", arXiv:2111.08945 (v3),
   https://arxiv.org/abs/2111.08945. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_08945.PathCycleCoalition
public import Papers.arxiv_2111_08945.PathPartitionsMid
public import Papers.arxiv_2111_08945.PathPartitionsLarge

import Mathlib.Tactic.FinCases

/-!
# Coalition Graphs Defined by Paths and Absence of Universal Coalition Paths

Formalizes the main classification, empirical partition witnesses, discrepancy counterexamples,
exact counting formula, and non-universality theorem of Section 4 of `arXiv:2111.08945v3` under
standard Lean axioms:

1. **Equivalence of $\mathrm{CP}$-graphs and $\mathcal{F}$ (`isCPGraph_iff_isCPGraphFamily`)**:
   a graph $G$ is realizable as the coalition graph of a coalition partition of some path $P_k$
   ($k \ge 1$) if and only if $G$ is isomorphic to one of the $18$ graphs in `cpGraphFamily`.
2. **Empirical positive coalition partitions**: explicit coalition partitions certifying all seven
   empirically reported positive cells (`y`) on $P_5, P_6, P_7, P_8$.
3. **Discrepancy counterexamples** (see `README.md#formalization-notes`): formal refutation of
   `DefinesCPGraph 3 (⊤ : SimpleGraph (Fin 2))` (`not_definesCPGraph_three_top_fin_two`) —
   correcting cell $(K_2, P_3)$ of Table 1 and giving `ncPath 3 = 1` (`ncPath_three`) in
   Theorem 10, since in any coalition partition of $P_3$ the part containing the central vertex
   dominates $P_3$ and is isolated in the coalition graph — and non-disjointness of the printed
   $\lceil k/2 \rceil - 2$ sets for $2K_2$ in Proposition 9 when $k \ge 13$ is odd
   (`not_disjoint_twoK2_ceil_sets_odd`, `not_disjoint_twoK2_ceil_sets_thirteen`).
4. **Complete path-definability table (`cpGraphTable`, `definesCPGraph_cpGraphFamily_iff`)**:
   necessary and sufficient conditions on $(i, k) \in \mathrm{Fin}\ 18 \times \mathbb{N}$ for
   $P_k$ to define `(cpGraphFamily i).2`.
5. **Exact count $\mathrm{NC}(P_k)$ and non-existence of universal coalition paths**:
   `ncPath_three`, `ncPath_eq`, and `not_isUniversalCoalitionPath`.

## Main declarations

- **Empirical witnesses**: `definesCPGraph_eight_doubleStar_one_two`,
  `definesCPGraph_seven_doubleStar_one_two`, `definesCPGraph_seven_twoK2Graph`,
  `definesCPGraph_six_pathGraph_four`, `definesCPGraph_six_twoK2Graph`,
  `definesCPGraph_five_pathGraph_four`, `definesCPGraph_five_top_fin_three`.
- **Discrepancy counterexamples**: `not_definesCPGraph_three_top_fin_two`,
  `not_disjoint_twoK2_ceil_sets_odd`, `not_disjoint_twoK2_ceil_sets_thirteen`.
- **Complete characterization & Theorem 9**: `cpGraphTable`, `cpGraphTable_def`,
  `cpGraphTable_apply`, `cpGraphTable_eq_true_iff`, `definesCPGraph_cpGraphFamily_iff`,
  `isCPGraph_iff_isCPGraphFamily`.
- **Counting & non-universality**: `ncPath_three`, `ncPath_eq`,
  `not_isUniversalCoalitionPath`.

## Source correspondence

Corresponds to `coalition-31-October-2022-R2.tex`, Section 4:
- Theorem 9: `isCPGraph_iff_isCPGraphFamily`.
- Proposition 9 (printed formula check): `not_disjoint_twoK2_ceil_sets_odd`,
  `not_disjoint_twoK2_ceil_sets_thirteen`.
- Table 1 and empirical witnesses: `cpGraphTable`, `definesCPGraph_cpGraphFamily_iff`, and
  the seven `definesCPGraph_*` empirical witness theorems.
- Theorem 10: `ncPath_three`, `ncPath_eq`.
- Theorem 11 (non-universality): `not_isUniversalCoalitionPath`.
-/

public section

namespace Papers.arxiv_2111_08945

open SimpleGraph

/-! ### 1. Empirical Positive Coalition Partition Witnesses -/

section EmpiricalWitnesses

private def ds12EmpEquiv : Fin 5 ≃ Option (Fin 1) ⊕ Option (Fin 2) :=
  Equiv.mk
    (fun | 0 => .inl none | 1 => .inr none | 2 => .inr (some 0)
         | 3 => .inr (some 1) | 4 => .inl (some 0))
    (fun | .inl none => 0 | .inl (some _) => 4 | .inr none => 1
         | .inr (some 0) => 2 | .inr (some 1) => 3)
    (by decide) (by decide)

private def twoK2EmpEquiv : Fin 4 ≃ Fin 2 ⊕ Fin 2 :=
  Equiv.mk
    (fun | 0 => .inl 0 | 1 => .inr 0 | 2 => .inl 1 | 3 => .inr 1)
    (fun | .inl 0 => 0 | .inl 1 => 2 | .inr 0 => 1 | .inr 1 => 3)
    (by decide) (by decide)

/-- The path $P_8$ defines the double star $S(2,1)$ (`doubleStar 1 2`) via the partition
`{{0, 3}, {1, 5, 7}, {2}, {4}, {6}}`. -/
theorem definesCPGraph_eight_doubleStar_one_two : DefinesCPGraph 8 (doubleStar 1 2) :=
  definesCPGraph_of_surj (![0, 1, 2, 0, 3, 1, 4, 1] : Fin 8 → Fin 5) (by decide)
    ds12EmpEquiv (by decide) (by decide) (by decide)

/-- The path $P_7$ defines the double star $S(2,1)$ (`doubleStar 1 2`) via the partition
`{{0, 3}, {1, 5}, {2}, {4}, {6}}`. -/
theorem definesCPGraph_seven_doubleStar_one_two : DefinesCPGraph 7 (doubleStar 1 2) :=
  definesCPGraph_of_surj (![0, 1, 2, 0, 3, 1, 4] : Fin 7 → Fin 5) (by decide)
    ds12EmpEquiv (by decide) (by decide) (by decide)

/-- The path $P_7$ defines $2K_2$ (`twoK2Graph`) via the partition
`{{0, 6}, {1}, {2, 3}, {4, 5}}`. -/
theorem definesCPGraph_seven_twoK2Graph : DefinesCPGraph 7 twoK2Graph :=
  definesCPGraph_of_surj (![0, 1, 2, 2, 3, 3, 0] : Fin 7 → Fin 4) (by decide)
    twoK2EmpEquiv (by decide) (by decide) (by decide)

/-- The path $P_6$ defines $P_4$ (`pathGraph 4`) via the partition
`{{0, 3}, {1}, {2, 4}, {5}}`. -/
theorem definesCPGraph_six_pathGraph_four : DefinesCPGraph 6 (pathGraph 4) :=
  definesCPGraph_of_surj (![2, 0, 1, 2, 1, 3] : Fin 6 → Fin 4) (by decide)
    (Equiv.refl (Fin 4)) (by decide) (by decide) (by decide)

/-- The path $P_6$ defines $2K_2$ (`twoK2Graph`) via the partition
`{{0, 5}, {1}, {2, 3}, {4}}`. -/
theorem definesCPGraph_six_twoK2Graph : DefinesCPGraph 6 twoK2Graph :=
  definesCPGraph_of_surj (![0, 1, 2, 2, 3, 0] : Fin 6 → Fin 4) (by decide)
    twoK2EmpEquiv (by decide) (by decide) (by decide)

/-- The path $P_5$ defines $P_4$ (`pathGraph 4`) via the partition
`{{0}, {1}, {2, 3}, {4}}`. -/
theorem definesCPGraph_five_pathGraph_four : DefinesCPGraph 5 (pathGraph 4) :=
  definesCPGraph_of_surj (![0, 2, 1, 1, 3] : Fin 5 → Fin 4) (by decide)
    (Equiv.refl (Fin 4)) (by decide) (by decide) (by decide)

/-- The path $P_5$ defines $K_3$ (`⊤ : SimpleGraph (Fin 3)`) via the partition
`{{0, 4}, {1}, {2, 3}}`. -/
theorem definesCPGraph_five_top_fin_three : DefinesCPGraph 5 (⊤ : SimpleGraph (Fin 3)) :=
  definesCPGraph_of_surj (![0, 1, 2, 2, 0] : Fin 5 → Fin 3) (by decide)
    (Equiv.refl (Fin 3)) (by decide) (by decide) (by decide)

end EmpiricalWitnesses

/-! ### 2. Discrepancy Counterexamples -/

section ErrataCounterexamples

private lemma exists_dom_isolated_part_pathGraph_three
    (π : Finpartition (Finset.univ : Finset (Fin 3))) :
    ∃ P : π.parts, (1 : Fin 3) ∈ P.1 ∧
      (pathGraph 3).IsDominatingSet (P.1 : Set (Fin 3)) ∧
      ∀ Q : π.parts, ¬ ((pathGraph 3).coalitionGraph π).Adj P Q := by
  obtain ⟨A, hA, h1⟩ := π.exists_mem (Finset.mem_univ (1 : Fin 3))
  have hdom : (pathGraph 3).IsDominatingSet (A : Set (Fin 3)) := fun u hu ↦ by
    fin_cases u
    · exact ⟨1, h1, by decide⟩
    · exact absurd h1 hu
    · exact ⟨1, h1, by decide⟩
  exact ⟨⟨A, hA⟩, h1, hdom, fun Q hadj ↦ hadj.not_isDominatingSet_left hdom⟩

/-- The $3$-vertex path $P_3$ does not define $K_2$, because the part containing the middle
vertex `1 : Fin 3` dominates $P_3$ and is therefore isolated in $\mathrm{CG}(P_3, \pi)$. -/
theorem not_definesCPGraph_three_top_fin_two :
    ¬ DefinesCPGraph 3 (⊤ : SimpleGraph (Fin 2)) := by
  rintro ⟨π, _, ⟨e⟩⟩
  obtain ⟨P, _, _, hiso⟩ := exists_dom_isolated_part_pathGraph_three π
  have hadj : (⊤ : SimpleGraph (Fin 2)).Adj (e P) (Equiv.swap 0 1 (e P)) :=
    (by decide : ∀ u : Fin 2, (⊤ : SimpleGraph (Fin 2)).Adj u (Equiv.swap 0 1 u)) (e P)
  exact hiso (e.symm (Equiv.swap 0 1 (e P))) (e.map_rel_iff.mp (by simpa using hadj))

/-- For every odd $k \ge 13$, the $1$-indexed vertex sets $A = \{1, k - 3, k - 1\}$ and
$D = \{2i \mid 3 \le i \le \lceil k / 2 \rceil - 2\} \cup \{k - 2\}$ both contain $k - 3$ and
are therefore not disjoint. -/
theorem not_disjoint_twoK2_ceil_sets_odd {k : ℕ} (hk : 13 ≤ k) (hodd : k % 2 = 1) :
    ¬ Disjoint ({1, k - 3, k - 1} : Finset ℕ)
      ((Finset.Icc 3 ((k + 1) / 2 - 2)).image (2 * ·) ∪ {k - 2}) := by
  rw [Finset.not_disjoint_iff]
  refine ⟨k - 3, by simp, Finset.mem_union_left _ ?_⟩
  exact Finset.mem_image.mpr ⟨(k + 1) / 2 - 2, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, by omega⟩

/-- Concrete $0$-indexed specialization on $P_{13}$: the sets $\{0, 9, 11\}$ and
$\{5, 7, 9, 10\}$ in `Fin 13` overlap at `9` and are not disjoint. -/
theorem not_disjoint_twoK2_ceil_sets_thirteen :
    ¬ Disjoint ({0, 9, 11} : Finset (Fin 13)) {5, 7, 9, 10} := by
  decide

end ErrataCounterexamples

/-! ### 3. Negative Obstructions for Path-Defined $\mathrm{CP}$-Graphs -/

section NegativeObstructions

private lemma card_le_of_definesCPGraph {k : ℕ} {V : Type*} [Fintype V]
    {G : SimpleGraph V} (h : DefinesCPGraph k G) :
    Fintype.card V ≤ (pathGraph k).coalitionNumber ∧ Fintype.card V ≤ k := by
  obtain ⟨π, hπ, ⟨e⟩⟩ := h
  have hcard : Fintype.card V = π.parts.card := by simpa using (Fintype.card_congr e.toEquiv).symm
  exact ⟨hcard ▸ card_le_coalitionNumber_of_isCoalitionPartition hπ,
    hcard ▸ by simpa using π.card_parts_le_card⟩

private lemma not_definesCPGraph_of_card_five {k : ℕ} (hk : k = 4 ∨ k = 5)
    {V : Type*} [Fintype V] {G : SimpleGraph V} (hcard : Fintype.card V = 5) :
    ¬ DefinesCPGraph k G := fun hdef ↦ by
  have hc := (card_le_of_definesCPGraph hdef).1
  rw [hcard, coalitionNumber_pathGraph] at hc
  rcases hk with rfl | rfl <;> simp at hc

private lemma not_definesCPGraph_two_top_fin_two :
    ¬ DefinesCPGraph 2 (⊤ : SimpleGraph (Fin 2)) := by
  rintro ⟨π, _, ⟨e⟩⟩
  have hadj : ((pathGraph 2).coalitionGraph π).Adj (e.symm 0) (e.symm 1) :=
    e.symm.map_rel_iff.mpr (by decide : (⊤ : SimpleGraph (Fin 2)).Adj 0 1)
  obtain ⟨x, hx⟩ := π.nonempty_of_mem_parts (e.symm 0).2
  have hdom : (pathGraph 2).IsDominatingSet ((e.symm 0).1 : Set (Fin 2)) := fun u hu ↦ by
    refine ⟨x, hx, ?_⟩
    have hux : u ≠ x := fun h ↦ hu (h ▸ hx)
    fin_cases u <;> fin_cases x <;> first | exact absurd rfl hux | decide
  exact hadj.not_isDominatingSet_left hdom

private lemma not_definesCPGraph_three_bot_fin_two :
    ¬ DefinesCPGraph 3 (⊥ : SimpleGraph (Fin 2)) := by
  rintro ⟨π, hπ, ⟨e⟩⟩
  obtain ⟨P, _, hdomP, _⟩ := exists_dom_isolated_part_pathGraph_three π
  have hcardP : P.1.card = 1 := hπ.2 P.1 P.2 hdomP
  let Q : π.parts := e.symm (Equiv.swap 0 1 (e P))
  have hPQ : P.1 ≠ Q.1 := Subtype.coe_ne_coe.mpr fun h ↦
    (by decide : ∀ u : Fin 2, u ≠ Equiv.swap 0 1 u) (e P) (by simpa [Q] using congrArg e h)
  have hparts_eq : π.parts = {P.1, Q.1} := by
    have hc := Fintype.card_congr e.toEquiv
    rw [Fintype.card_coe, Fintype.card_fin] at hc
    exact (Finset.eq_of_subset_of_card_le
      (Finset.insert_subset P.2 (Finset.singleton_subset_iff.mpr Q.2))
      (by rw [Finset.card_pair hPQ, hc])).symm
  have hs : P.1.card + Q.1.card = 3 := by
    have hsum : ∑ B ∈ π.parts, B.card = 3 := by simpa using π.sum_card_parts
    rwa [hparts_eq, Finset.sum_pair hPQ] at hsum
  have hdomQ : (pathGraph 3).IsDominatingSet (Q.1 : Set (Fin 3)) :=
    (by decide : ∀ S : Finset (Fin 3), S.card = 2 →
      (pathGraph 3).IsDominatingSet (S : Set (Fin 3))) Q.1 (by omega)
  have hcardQ1 : Q.1.card = 1 := hπ.2 Q.1 Q.2 hdomQ
  omega

private def partOfFin {n : ℕ} (π : Finpartition (Finset.univ : Finset (Fin n)))
    (x : Fin n) : π.parts :=
  ⟨π.part x, π.part_mem.mpr (Finset.mem_univ x)⟩

private lemma partOfFin_surjective {n : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin n))) :
    Function.Surjective (partOfFin π) := fun P ↦ by
  obtain ⟨x, hx⟩ := π.nonempty_of_mem_parts P.2
  exact ⟨x, Subtype.ext (π.part_eq_of_mem P.2 hx)⟩

private lemma mem_part_iff_partOfFin_eq {n : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin n))) (P : π.parts) (x : Fin n) :
    x ∈ P.1 ↔ partOfFin π x = P :=
  ⟨fun hx ↦ Subtype.ext (π.part_eq_of_mem P.2 hx),
   fun h ↦ h ▸ (π.mem_part_self (a := x)).mpr (Finset.mem_univ x)⟩

private lemma not_definesCPGraph_four_of_card_four {i : Fin 18}
    (hcard : Fintype.card (cpGraphFamily i).1 = 4) (hi : i ≠ ⟨9, by decide⟩) :
    ¬ DefinesCPGraph 4 (cpGraphFamily i).2 := by
  rintro ⟨π, _, ⟨e⟩⟩
  have hc_parts : Fintype.card π.parts = 4 := (Fintype.card_congr e.toEquiv).trans hcard
  have hbij : Function.Bijective (partOfFin π) :=
    (Fintype.bijective_iff_surjective_and_card (partOfFin π)).mpr
      ⟨partOfFin_surjective π, by rw [Fintype.card_fin, hc_parts]⟩
  have hsing : ∀ u : Fin 4, (partOfFin π u).1 = {u} := fun u ↦ by
    ext z; simp only [mem_part_iff_partOfFin_eq, Finset.mem_singleton]
    exact ⟨fun h ↦ hbij.1 h, fun h ↦ h ▸ rfl⟩
  let ep : Fin 4 ≃ π.parts := Equiv.ofBijective (partOfFin π) hbij
  let hiso_c4 : (pathGraph 4).coalitionGraph π ≃g cycleGraph 4 :=
    { toEquiv := ep.symm.trans (Equiv.swap (1 : Fin 4) 2)
      map_rel_iff' := fun {A B} ↦ by
        obtain ⟨u, rfl⟩ := ep.surjective A; obtain ⟨v, rfl⟩ := ep.surjective B
        simp only [Equiv.trans_apply, Equiv.symm_apply_apply, coalitionGraph_adj_iff]
        change (cycleGraph 4).Adj (Equiv.swap 1 2 u) (Equiv.swap 1 2 v) ↔
          (pathGraph 4).IsCoalition ((partOfFin π u).1 : Set (Fin 4))
            ((partOfFin π v).1 : Set (Fin 4))
        rw [hsing u, hsing v]; fin_cases u <;> fin_cases v <;> decide }
  exact hi (cpGraphFamily_pairwise_not_iso ⟨e.symm.trans hiso_c4⟩)

private lemma not_isDominatingSet_part_of_four_le {k : ℕ} (hk : 4 ≤ k)
    {π : Finpartition (Finset.univ : Finset (Fin k))}
    (hπ : (pathGraph k).IsCoalitionPartition π) (P : π.parts) :
    ¬ (pathGraph k).IsDominatingSet (P.1 : Set (Fin k)) := by
  intro hdom
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp (hπ.2 P.1 P.2 hdom)
  rw [hu, Finset.coe_singleton] at hdom
  by_cases hu1 : u.val ≤ 1
  · obtain ⟨v, hv, hadj⟩ := hdom ⟨3, by omega⟩ (by simp [Fin.ext_iff]; omega)
    rw [Set.mem_singleton_iff.mp hv, pathGraph_adj] at hadj; dsimp only at hadj; omega
  · obtain ⟨v, hv, hadj⟩ := hdom ⟨0, by omega⟩ (by simp [Fin.ext_iff]; omega)
    rw [Set.mem_singleton_iff.mp hv, pathGraph_adj] at hadj; dsimp only at hadj; omega

private def domPredBool (k : ℕ) (p : Fin k → Bool) : Bool :=
  (List.finRange k).all fun v ↦
    p v || (List.finRange k).any fun w ↦
      p w && (v.val + 1 == w.val || w.val + 1 == v.val)

private lemma domPredBool_eq_true_iff {k : ℕ} (p : Fin k → Bool) :
    domPredBool k p = true ↔ (pathGraph k).IsDominatingSet {x : Fin k | p x = true} := by
  rw [domPredBool, List.all_eq_true]
  refine ⟨fun hall v hv ↦ ?_, fun hdom v _ ↦ ?_⟩
  · have h := hall v (List.mem_finRange v)
    rw [Bool.or_eq_true] at h
    rcases h with hpv | hany
    · exact absurd hpv hv
    · obtain ⟨w, _, hw⟩ := List.any_eq_true.mp hany
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hw
      exact ⟨w, hw.1, pathGraph_adj.mpr hw.2⟩
  · by_cases hpv : p v = true
    · exact Bool.or_inl hpv
    · obtain ⟨w, hw, hadj⟩ := hdom v hpv
      refine Bool.or_inr (List.any_eq_true.mpr ⟨w, List.mem_finRange w, ?_⟩)
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
      exact ⟨hw, pathGraph_adj.mp hadj⟩

private def succPart (m : ℕ) (a b : Fin (m + 1)) (j : Fin m) : Finset (Fin (m + 1)) :=
  if b.succAbove j = a then {a, b} else {b.succAbove j}

private def succAdjBool (m : ℕ) (a b : Fin (m + 1)) (i j : Fin m) : Bool :=
  (i != j) && domPredBool (m + 1) (fun x ↦ decide (x ∈ succPart m a b i ∪ succPart m a b j))

private def succDeg (m : ℕ) (a b : Fin (m + 1)) (i : Fin m) : ℕ :=
  (Finset.univ.filter fun j : Fin m ↦ succAdjBool m a b i j = true).card

private def succDegSig (m : ℕ) (a b : Fin (m + 1)) : ℕ × ℕ × ℕ × ℕ :=
  let cnt (d : ℕ) := (Finset.univ.filter fun i : Fin m ↦ succDeg m a b i = d).card
  (cnt 0, cnt 1, cnt 2, cnt 3)

private def succMatchBool (m : ℕ) (sig : ℕ × ℕ × ℕ × ℕ) (a b : Fin (m + 1)) : Bool :=
  decide (a < b) &&
  !domPredBool (m + 1) (fun x ↦ decide (x ∈ ({a, b} : Finset (Fin (m + 1))))) &&
  decide (succDegSig m a b = sig)

private def degTuple4 {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ℕ × ℕ × ℕ × ℕ :=
  let cnt (d : ℕ) := (Finset.univ.filter fun v : V ↦ G.degree v = d).card
  (cnt 0, cnt 1, cnt 2, cnt 3)

private lemma not_definesCPGraph_succ_of_no_match {m : ℕ} (hm : 3 ≤ m)
    {V : Type*} [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj]
    (hcard : Fintype.card V = m)
    (hno : ∀ a b : Fin (m + 1), succMatchBool m (degTuple4 H) a b = false) :
    ¬ DefinesCPGraph (m + 1) H := by
  rintro ⟨π, hπ, ⟨e⟩⟩
  have hc_parts : Fintype.card π.parts = m := (Fintype.card_congr e.toEquiv).trans hcard
  have hnot_inj : ¬ Function.Injective (partOfFin π) := fun hinj ↦ by
    have hle := Fintype.card_le_of_injective (partOfFin π) hinj
    rw [Fintype.card_fin, hc_parts] at hle; omega
  obtain ⟨u, v, huv_ne, huv_eq⟩ : ∃ u v : Fin (m + 1), u ≠ v ∧ partOfFin π u = partOfFin π v := by
    by_contra h; push Not at h
    exact hnot_inj fun u v huv ↦ by_contra fun hne ↦ h u v hne huv
  obtain ⟨a, b, hab, hab_eq⟩ : ∃ a b : Fin (m + 1), a < b ∧ partOfFin π a = partOfFin π b :=
    (lt_or_gt_of_ne huv_ne).elim (fun h ↦ ⟨u, v, h, huv_eq⟩) (fun h ↦ ⟨v, u, h, huv_eq.symm⟩)
  let g : Fin m → π.parts := fun j ↦ partOfFin π (b.succAbove j)
  have hg_surj : Function.Surjective g := fun P ↦ by
    obtain ⟨x, rfl⟩ := partOfFin_surjective π P
    by_cases hxb : x = b
    · obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq (ne_of_lt hab)
      exact ⟨j, by dsimp [g]; rw [hj, hab_eq, hxb]⟩
    · obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hxb
      exact ⟨j, by dsimp [g]; rw [hj]⟩
  have hg_bij : Function.Bijective g :=
    (Fintype.bijective_iff_surjective_and_card g).mpr
      ⟨hg_surj, by rw [Fintype.card_fin, hc_parts]⟩
  obtain ⟨j₀, hj₀⟩ := Fin.exists_succAbove_eq (ne_of_lt hab)
  have hg_part : ∀ j : Fin m, (g j).1 = succPart m a b j := fun j ↦ by
    ext z; rw [mem_part_iff_partOfFin_eq]
    by_cases hzb : z = b
    · subst z
      have hlhs : partOfFin π b = g j ↔ b.succAbove j = a := by
        have hb0 : partOfFin π b = g j₀ := by dsimp [g]; rw [hj₀, hab_eq]
        rw [hb0, hg_bij.1.eq_iff]
        exact ⟨fun h ↦ h ▸ hj₀, fun h ↦ Fin.succAbove_right_injective (hj₀.trans h.symm)⟩
      rw [hlhs]; dsimp only [succPart]
      split_ifs with hja <;> simp [hja, ne_of_gt hab]
    · obtain ⟨jz, hjz⟩ := Fin.exists_succAbove_eq hzb
      have hlhs : partOfFin π z = g j ↔ z = b.succAbove j := by
        have hz0 : partOfFin π z = g jz := by dsimp [g]; rw [hjz]
        rw [hz0, hg_bij.1.eq_iff]
        exact ⟨fun h ↦ by rw [← hjz, h], fun h ↦ Fin.succAbove_right_injective (hjz.trans h)⟩
      rw [hlhs]; dsimp only [succPart]
      split_ifs with hja <;> simp [hja, hzb]
  have hnd : ∀ P : π.parts, ¬ (pathGraph (m + 1)).IsDominatingSet (P.1 : Set (Fin (m + 1))) :=
    not_isDominatingSet_part_of_four_le (by omega) hπ
  let φ : Fin m ≃ V := (Equiv.ofBijective g hg_bij).trans e.toEquiv
  have hadj_φ : ∀ i j : Fin m, H.Adj (φ i) (φ j) ↔ succAdjBool m a b i j = true := fun i j ↦ by
    change H.Adj (e (g i)) (e (g j)) ↔ succAdjBool m a b i j = true
    rw [e.map_adj_iff, coalitionGraph_adj_iff, isCoalition_iff]
    simp only [succAdjBool, Bool.and_eq_true, bne_iff_ne, domPredBool_eq_true_iff]
    have hset : {x : Fin (m + 1) | decide (x ∈ succPart m a b i ∪ succPart m a b j) = true} =
        ((g i).1 : Set (Fin (m + 1))) ∪ ((g j).1 : Set (Fin (m + 1))) := by
      rw [hg_part i, hg_part j]; ext x; simp
    rw [hset]
    refine ⟨fun ⟨hd, _, _, hdom⟩ ↦ ⟨fun hij ↦ ?_, hdom⟩, fun ⟨hne, hdom⟩ ↦ ?_⟩
    · subst hij; obtain ⟨x, hx⟩ := π.nonempty_of_mem_parts (g i).2
      exact Set.disjoint_left.mp hd hx hx
    · exact ⟨Finset.disjoint_coe.mpr
        (π.disjoint (g i).2 (g j).2 (Subtype.coe_ne_coe.mpr (hg_bij.1.ne hne))),
        hnd (g i), hnd (g j), hdom⟩
  have hdeg_φ : ∀ i : Fin m, H.degree (φ i) = succDeg m a b i := fun i ↦ by
    rw [← H.card_neighborFinset_eq_degree]; dsimp only [succDeg]
    refine Finset.card_bij (fun v _ ↦ φ.symm v) (fun v hv ↦ ?_)
      (fun u _ v _ h ↦ φ.symm.injective h) (fun j hj ↦ ?_)
    · rw [mem_neighborFinset] at hv
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (hadj_φ i (φ.symm v)).mp (by simpa using hv)⟩
    · rw [Finset.mem_filter] at hj
      exact ⟨φ j, (mem_neighborFinset H (φ i) (φ j)).mpr ((hadj_φ i j).mpr hj.2),
        φ.symm_apply_apply j⟩
  have hcnt_eq : ∀ d : ℕ,
      (Finset.univ.filter fun i : Fin m ↦ succDeg m a b i = d).card =
        (Finset.univ.filter fun v : V ↦ H.degree v = d).card := fun d ↦ by
    refine Finset.card_bij (fun i _ ↦ φ i)
      (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (hdeg_φ i).trans (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ _ _ h ↦ φ.injective h) (fun v hv ↦ ?_)
    refine ⟨φ.symm v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, φ.apply_symm_apply v⟩
    rw [← hdeg_φ (φ.symm v), φ.apply_symm_apply]; exact (Finset.mem_filter.mp hv).2
  have hsig_eq : succDegSig m a b = degTuple4 H := by simp only [succDegSig, degTuple4, hcnt_eq]
  have hdom_ab_false :
      domPredBool (m + 1) (fun x ↦ decide (x ∈ ({a, b} : Finset (Fin (m + 1))))) = false := by
    rw [Bool.eq_false_iff, ne_eq, domPredBool_eq_true_iff]
    have hj_ab : succPart m a b j₀ = {a, b} := ite_eq_left_iff.mpr fun h ↦ absurd hj₀ h
    have hset : {x : Fin (m + 1) | decide (x ∈ ({a, b} : Finset (Fin (m + 1)))) = true} =
        ((g j₀).1 : Set (Fin (m + 1))) := by rw [hg_part j₀, hj_ab]; ext x; simp
    rw [hset]; exact hnd (g j₀)
  have hmatch : succMatchBool m (degTuple4 H) a b = true := by
    dsimp only [succMatchBool]; rw [hdom_ab_false]; simp [hab, hsig_eq]
  exact Bool.false_ne_true ((hno a b).symm.trans hmatch)

/-! #### Unique Two-Element Vertex-Cover Obstruction on $P_7$ and $P_8$ -/

private def pan4Fin5Equiv : Fin 5 ≃ Option (Fin 4) :=
  Equiv.mk
    (fun | 0 => some 0 | 1 => some 2 | 2 => some 1 | 3 => some 3 | 4 => none)
    (fun | some 0 => 0 | some 2 => 1 | some 1 => 2 | some 3 => 3 | none => 4)
    (by decide) (by decide)

private def pan4Fin5 : SimpleGraph (Fin 5) :=
  SimpleGraph.comap pan4Fin5Equiv (panGraph 4)

private instance instDecidableRelPan4Fin5 : DecidableRel pan4Fin5.Adj :=
  fun u v ↦ decidable_of_iff ((panGraph 4).Adj (pan4Fin5Equiv u) (pan4Fin5Equiv v)) Iff.rfl

private def pan4IsoFin5 : panGraph 4 ≃g pan4Fin5 where
  toEquiv := pan4Fin5Equiv.symm
  map_rel_iff' := by simp [pan4Fin5]

private def pan4AdjBool (u v : Fin 5) : Bool :=
  match u.val, v.val with
  | 0, 2 | 0, 3 | 0, 4 | 2, 0 | 3, 0 | 4, 0 => true
  | 1, 2 | 1, 3 | 2, 1 | 3, 1 => true
  | _, _ => false

private def bullAdjBool (u v : Fin 5) : Bool :=
  match u.val, v.val with
  | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 2, 0 | 3, 0 => true
  | 1, 2 | 1, 4 | 2, 1 | 4, 1 => true
  | _, _ => false

private def isCoalColorBool (k : ℕ) (adj : Fin 5 → Fin 5 → Bool) (f : Fin k → Fin 5) : Bool :=
  (List.finRange 5).all fun c₁ ↦ (List.finRange 5).all fun c₂ ↦
    !(c₁.val < c₂.val) || (domPredBool k (fun x ↦ f x == c₁ || f x == c₂) == adj c₁ c₂)

private lemma exists_coal_coloring_of_unique_cover {k : ℕ} (hk : 4 ≤ k)
    {H : SimpleGraph (Fin 5)} [DecidableRel H.Adj] (adj : Fin 5 → Fin 5 → Bool)
    (hadj : ∀ c₁ c₂ : Fin 5, adj c₁ c₂ = decide (H.Adj c₁ c₂))
    (hcov01 : ∀ w₀ w₁ : Fin 5,
      (∀ p q : Fin 5, adj p q = true → p = w₀ ∨ p = w₁ ∨ q = w₀ ∨ q = w₁) →
      (w₀ = 0 ∧ w₁ = 1) ∨ (w₀ = 1 ∧ w₁ = 0))
    (hdef : DefinesCPGraph k H) :
    ∃ f : Fin k → Fin 5, Function.Surjective f ∧
      isCoalColorBool k adj f = true ∧
      ((f ⟨0, by omega⟩ = 0 ∧ f ⟨1, by omega⟩ = 1) ∨
        (f ⟨0, by omega⟩ = 1 ∧ f ⟨1, by omega⟩ = 0)) ∧
      ((f ⟨k - 2, by omega⟩ = 0 ∧ f ⟨k - 1, by omega⟩ = 1) ∨
        (f ⟨k - 2, by omega⟩ = 1 ∧ f ⟨k - 1, by omega⟩ = 0)) := by
  obtain ⟨π, hπ, ⟨e⟩⟩ := hdef
  let f : Fin k → Fin 5 := fun x ↦ e (partOfFin π x)
  have hf_surj : Function.Surjective f := e.surjective.comp (partOfFin_surjective π)
  have hpart_set : ∀ c : Fin 5, {x : Fin k | f x = c} = ((e.symm c).1 : Set (Fin k)) := fun c ↦ by
    ext x; simp only [Set.mem_ofPred_eq, Finset.mem_coe, mem_part_iff_partOfFin_eq]
    exact ⟨fun h ↦ (e.symm_apply_eq.mpr h.symm).symm,
      fun h ↦ by dsimp only [f]; rw [h, e.apply_symm_apply]⟩
  have hnd : ∀ P : π.parts, ¬ (pathGraph k).IsDominatingSet (P.1 : Set (Fin k)) :=
    not_isDominatingSet_part_of_four_le hk hπ
  have hdom_iff : ∀ c₁ c₂ : Fin 5, c₁ ≠ c₂ →
      ((pathGraph k).IsDominatingSet {x : Fin k | f x = c₁ ∨ f x = c₂} ↔ H.Adj c₁ c₂) :=
    fun c₁ c₂ hne ↦ by
      have hunion : {x : Fin k | f x = c₁ ∨ f x = c₂} =
          ((e.symm c₁).1 : Set (Fin k)) ∪ ((e.symm c₂).1 : Set (Fin k)) := by
        rw [← hpart_set c₁, ← hpart_set c₂]; rfl
      rw [hunion, ← e.symm.map_rel_iff, coalitionGraph_adj_iff, isCoalition_iff]
      exact ⟨fun hdom ↦ ⟨Finset.disjoint_coe.mpr
        (π.disjoint (e.symm c₁).2 (e.symm c₂).2
          (Subtype.coe_ne_coe.mpr (e.symm.injective.ne hne))),
        hnd (e.symm c₁), hnd (e.symm c₂), hdom⟩, fun ⟨_, _, _, hdom⟩ ↦ hdom⟩
  have hbool : isCoalColorBool k adj f = true := by
    rw [isCoalColorBool, List.all_eq_true]; intro c₁ _
    rw [List.all_eq_true]; intro c₂ _
    by_cases hlt : c₁.val < c₂.val
    · simp only [hlt, decide_true, Bool.not_true, Bool.false_or, beq_iff_eq, hadj]
      rw [Bool.eq_iff_iff, domPredBool_eq_true_iff]
      have hset : {x : Fin k | (f x == c₁ || f x == c₂) = true} =
          {x : Fin k | f x = c₁ ∨ f x = c₂} := by ext x; simp [Bool.or_eq_true, beq_iff_eq]
      rw [hset, decide_eq_true_eq]
      exact hdom_iff c₁ c₂ (Fin.ne_of_lt hlt)
    · simp [hlt]
  have hend_cover : ∀ (u v : Fin k), (∀ w : Fin k, (pathGraph k).Adj u w → w = v) →
      (f u = 0 ∧ f v = 1) ∨ (f u = 1 ∧ f v = 0) := fun u v huv ↦ by
    refine hcov01 (f u) (f v) fun p q hpq ↦ ?_
    rw [hadj p q, decide_eq_true_eq] at hpq
    have hdom := (hdom_iff p q (H.ne_of_adj hpq)).mpr hpq
    by_cases hfu : f u = p ∨ f u = q
    · rcases hfu with h | h <;> tauto
    · obtain ⟨w, hw, hadj'⟩ := hdom u hfu
      rw [huv w hadj'] at hw; rcases hw with h | h <;> tauto
  have h01 := hend_cover ⟨0, by omega⟩ ⟨1, by omega⟩ fun w hw ↦ by
    rw [pathGraph_adj] at hw; ext; dsimp at hw ⊢; omega
  have hlast := hend_cover ⟨k - 1, by omega⟩ ⟨k - 2, by omega⟩ fun w hw ↦ by
    have := w.isLt; rw [pathGraph_adj] at hw; ext; dsimp at hw ⊢; omega
  refine ⟨f, hf_surj, hbool, h01, ?_⟩
  rcases hlast with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inr ⟨h2, h1⟩
  · exact Or.inl ⟨h2, h1⟩

private def color7 (bL bR : Bool) (c₂ c₃ c₄ : Fin 3) (x : Fin 7) : Fin 5 :=
  match x.val with
  | 0 => if bL then 1 else 0 | 1 => if bL then 0 else 1
  | 2 => ⟨c₂.val + 2, by omega⟩ | 3 => ⟨c₃.val + 2, by omega⟩ | 4 => ⟨c₄.val + 2, by omega⟩
  | 5 => if bR then 1 else 0 | _ => if bR then 0 else 1

private lemma val_lt_two_of_pair {u v : Fin 5} (h : (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0)) :
    u.val < 2 ∧ v.val < 2 := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

private lemma not_definesCPGraph_seven_of_unique_cover
    {H : SimpleGraph (Fin 5)} [DecidableRel H.Adj] (adj : Fin 5 → Fin 5 → Bool)
    (hadj : ∀ c₁ c₂ : Fin 5, adj c₁ c₂ = decide (H.Adj c₁ c₂))
    (hcov01 : ∀ w₀ w₁ : Fin 5,
      (∀ p q : Fin 5, adj p q = true → p = w₀ ∨ p = w₁ ∨ q = w₀ ∨ q = w₁) →
      (w₀ = 0 ∧ w₁ = 1) ∨ (w₀ = 1 ∧ w₁ = 0))
    (hno7 : ∀ (bL bR : Bool) (c₂ c₃ c₄ : Fin 3),
      isCoalColorBool 7 adj (color7 bL bR c₂ c₃ c₄) = false) :
    ¬ DefinesCPGraph 7 H := by
  intro hdef
  obtain ⟨f, hf_surj, hbool, hL₀, hR₀⟩ :=
    exists_coal_coloring_of_unique_cover (by omega) adj hadj hcov01 hdef
  have hL : (f 0 = 0 ∧ f 1 = 1) ∨ (f 0 = 1 ∧ f 1 = 0) := hL₀
  have hR : (f 5 = 0 ∧ f 6 = 1) ∨ (f 5 = 1 ∧ f 6 = 0) := hR₀
  obtain ⟨hl0, hl1⟩ := val_lt_two_of_pair hL
  obtain ⟨hr5, hr6⟩ := val_lt_two_of_pair hR
  let M : Finset (Fin 7) := {2, 3, 4}
  have hsub : ({2, 3, 4} : Finset (Fin 5)) ⊆ M.image f := by
    intro c hc; obtain ⟨x, rfl⟩ := hf_surj c
    have hc2 : 2 ≤ (f x).val := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc; omega
    refine Finset.mem_image.mpr ⟨x, ?_, rfl⟩
    by_contra hxM
    have hx_end : x = 0 ∨ x = 1 ∨ x = 5 ∨ x = 6 := by fin_cases x <;> simp [M] at hxM ⊢
    rcases hx_end with rfl | rfl | rfl | rfl <;> omega
  have himg_eq : M.image f = {2, 3, 4} :=
    (Finset.eq_of_subset_of_card_le hsub
      (Finset.card_image_le.trans (by decide : M.card ≤ ({2, 3, 4} : Finset (Fin 5)).card))).symm
  have hmemM : ∀ x ∈ M, 2 ≤ (f x).val := fun x hx ↦ by
    have hfx : f x ∈ ({2, 3, 4} : Finset (Fin 5)) := himg_eq ▸ Finset.mem_image_of_mem f hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hfx
    rcases hfx with h | h | h <;> simp [h]
  let c₂ : Fin 3 := ⟨(f 2).val - 2, by have := (f 2).isLt; omega⟩
  let c₃ : Fin 3 := ⟨(f 3).val - 2, by have := (f 3).isLt; omega⟩
  let c₄ : Fin 3 := ⟨(f 4).val - 2, by have := (f 4).isLt; omega⟩
  obtain ⟨bL, hf0, hf1⟩ :
      ∃ bL : Bool, f 0 = (if bL then 1 else 0) ∧ f 1 = (if bL then 0 else 1) :=
    hL.elim (fun h ↦ ⟨false, h⟩) (fun h ↦ ⟨true, h⟩)
  obtain ⟨bR, hf5, hf6⟩ :
      ∃ bR : Bool, f 5 = (if bR then 1 else 0) ∧ f 6 = (if bR then 0 else 1) :=
    hR.elim (fun h ↦ ⟨false, h⟩) (fun h ↦ ⟨true, h⟩)
  have hfeq : f = color7 bL bR c₂ c₃ c₄ := by
    have hf2 := hmemM 2 (by decide); have hf3 := hmemM 3 (by decide)
    have hf4 := hmemM 4 (by decide)
    funext x; fin_cases x
    · exact hf0
    · exact hf1
    · exact Fin.ext (by change (f 2).val = c₂.val + 2; dsimp [c₂]; omega)
    · exact Fin.ext (by change (f 3).val = c₃.val + 2; dsimp [c₃]; omega)
    · exact Fin.ext (by change (f 4).val = c₄.val + 2; dsimp [c₄]; omega)
    · exact hf5
    · exact hf6
  rw [hfeq] at hbool
  exact Bool.false_ne_true ((hno7 bL bR c₂ c₃ c₄).symm.trans hbool)

private def perm3Nat : Fin 6 → ℕ × ℕ × ℕ
  | ⟨0, _⟩ => (0, 1, 2) | ⟨1, _⟩ => (0, 2, 1) | ⟨2, _⟩ => (1, 0, 2)
  | ⟨3, _⟩ => (1, 2, 0) | ⟨4, _⟩ => (2, 0, 1) | ⟨5, _⟩ => (2, 1, 0)
  | ⟨_ + 6, h⟩ => absurd h (by omega)

private def succAboveNat (p i : ℕ) : ℕ :=
  if i < p then i else i + 1

private def midColor8 (pos : Fin 4) (q : Fin 6) (extra : Fin 5) (m : ℕ) : Fin 5 :=
  if m == succAboveNat pos.val (perm3Nat q).1 then 2
  else if m == succAboveNat pos.val (perm3Nat q).2.1 then 3
  else if m == succAboveNat pos.val (perm3Nat q).2.2 then 4
  else extra

private def color8 (bL bR : Bool) (pos : Fin 4) (q : Fin 6) (extra : Fin 5) (x : Fin 8) :
    Fin 5 :=
  match x.val with
  | 0 => if bL then 1 else 0 | 1 => if bL then 0 else 1
  | 2 => midColor8 pos q extra 0 | 3 => midColor8 pos q extra 1
  | 4 => midColor8 pos q extra 2 | 5 => midColor8 pos q extra 3
  | 6 => if bR then 1 else 0 | _ => if bR then 0 else 1

private lemma exists_perm3Nat_of_distinct :
    ∀ i₂ i₃ i₄ : Fin 4, i₂ ≠ i₃ → i₂ ≠ i₄ → i₃ ≠ i₄ →
      ∃ pq : Fin 4 × Fin 6,
        succAboveNat pq.1.val (perm3Nat pq.2).1 = i₂.val ∧
        succAboveNat pq.1.val (perm3Nat pq.2).2.1 = i₃.val ∧
        succAboveNat pq.1.val (perm3Nat pq.2).2.2 = i₄.val := by decide

private lemma midColor8_eval :
    ∀ (pos : Fin 4) (q : Fin 6) (extra : Fin 5),
      midColor8 pos q extra (succAboveNat pos.val (perm3Nat q).1) = 2 ∧
      midColor8 pos q extra (succAboveNat pos.val (perm3Nat q).2.1) = 3 ∧
      midColor8 pos q extra (succAboveNat pos.val (perm3Nat q).2.2) = 4 ∧
      midColor8 pos q extra pos.val = extra := by decide

private lemma fin4_mem_perm3Nat :
    ∀ (pos : Fin 4) (q : Fin 6) (m : Fin 4),
      m.val = succAboveNat pos.val (perm3Nat q).1 ∨
      m.val = succAboveNat pos.val (perm3Nat q).2.1 ∨
      m.val = succAboveNat pos.val (perm3Nat q).2.2 ∨
      m.val = pos.val := by decide

private lemma not_definesCPGraph_eight_of_unique_cover
    {H : SimpleGraph (Fin 5)} [DecidableRel H.Adj] (adj : Fin 5 → Fin 5 → Bool)
    (hadj : ∀ c₁ c₂ : Fin 5, adj c₁ c₂ = decide (H.Adj c₁ c₂))
    (hcov01 : ∀ w₀ w₁ : Fin 5,
      (∀ p q : Fin 5, adj p q = true → p = w₀ ∨ p = w₁ ∨ q = w₀ ∨ q = w₁) →
      (w₀ = 0 ∧ w₁ = 1) ∨ (w₀ = 1 ∧ w₁ = 0))
    (h00 : ∀ (pos : Fin 4) (q : Fin 6) (extra : Fin 5),
      isCoalColorBool 8 adj (color8 false false pos q extra) = false)
    (h01 : ∀ (pos : Fin 4) (q : Fin 6) (extra : Fin 5),
      isCoalColorBool 8 adj (color8 false true pos q extra) = false)
    (h10 : ∀ (pos : Fin 4) (q : Fin 6) (extra : Fin 5),
      isCoalColorBool 8 adj (color8 true false pos q extra) = false)
    (h11 : ∀ (pos : Fin 4) (q : Fin 6) (extra : Fin 5),
      isCoalColorBool 8 adj (color8 true true pos q extra) = false) :
    ¬ DefinesCPGraph 8 H := by
  intro hdef
  obtain ⟨f, hf_surj, hbool, hL₀, hR₀⟩ :=
    exists_coal_coloring_of_unique_cover (by omega) adj hadj hcov01 hdef
  have hL : (f 0 = 0 ∧ f 1 = 1) ∨ (f 0 = 1 ∧ f 1 = 0) := hL₀
  have hR : (f 6 = 0 ∧ f 7 = 1) ∨ (f 6 = 1 ∧ f 7 = 0) := hR₀
  obtain ⟨hl0, hl1⟩ := val_lt_two_of_pair hL
  obtain ⟨hr6, hr7⟩ := val_lt_two_of_pair hR
  have hex_mid : ∀ c : Fin 5, 2 ≤ c.val → ∃ m : Fin 4, f ⟨m.val + 2, by omega⟩ = c := by
    intro c hc2; obtain ⟨x, rfl⟩ := hf_surj c
    have hx_mid : 2 ≤ x.val ∧ x.val < 6 := by
      by_contra hnot
      have hx_end : x = 0 ∨ x = 1 ∨ x = 6 ∨ x = 7 := by fin_cases x <;> simp at hnot ⊢
      rcases hx_end with rfl | rfl | rfl | rfl <;> omega
    exact ⟨⟨x.val - 2, by omega⟩, congrArg f (Fin.ext (by dsimp; omega))⟩
  obtain ⟨i₂, hi₂⟩ := hex_mid 2 (by decide)
  obtain ⟨i₃, hi₃⟩ := hex_mid 3 (by decide)
  obtain ⟨i₄, hi₄⟩ := hex_mid 4 (by decide)
  obtain ⟨⟨pos, q⟩, hpq₂, hpq₃, hpq₄⟩ := exists_perm3Nat_of_distinct i₂ i₃ i₄
    (fun h ↦ by rw [h, hi₃] at hi₂; exact absurd hi₂ (by decide))
    (fun h ↦ by rw [h, hi₄] at hi₂; exact absurd hi₂ (by decide))
    (fun h ↦ by rw [h, hi₄] at hi₃; exact absurd hi₃ (by decide))
  dsimp only at hpq₂ hpq₃ hpq₄
  obtain ⟨extra, hextra⟩ : ∃ extra : Fin 5, f ⟨pos.val + 2, by omega⟩ = extra := ⟨_, rfl⟩
  obtain ⟨bL, hf0, hf1⟩ :
      ∃ bL : Bool, f 0 = (if bL then 1 else 0) ∧ f 1 = (if bL then 0 else 1) :=
    hL.elim (fun h ↦ ⟨false, h⟩) (fun h ↦ ⟨true, h⟩)
  obtain ⟨bR, hf6, hf7⟩ :
      ∃ bR : Bool, f 6 = (if bR then 1 else 0) ∧ f 7 = (if bR then 0 else 1) :=
    hR.elim (fun h ↦ ⟨false, h⟩) (fun h ↦ ⟨true, h⟩)
  have hmid_eq : ∀ m : Fin 4, f ⟨m.val + 2, by omega⟩ = midColor8 pos q extra m.val := fun m ↦ by
    obtain ⟨he₂, he₃, he₄, hep⟩ := midColor8_eval pos q extra
    have hstep (j : Fin 4) {c : Fin 5} {r : ℕ} (hj : f ⟨j.val + 2, by omega⟩ = c)
        (hm : m.val = succAboveNat pos.val r)
        (he : midColor8 pos q extra (succAboveNat pos.val r) = c)
        (hpq : succAboveNat pos.val r = j.val) :
        f ⟨m.val + 2, by omega⟩ = midColor8 pos q extra m.val := by
      have hfin : (⟨m.val + 2, by omega⟩ : Fin 8) = ⟨j.val + 2, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hfin, hj, hm, he]
    rcases fin4_mem_perm3Nat pos q m with hm | hm | hm | hm
    · exact hstep i₂ hi₂ hm he₂ hpq₂
    · exact hstep i₃ hi₃ hm he₃ hpq₃
    · exact hstep i₄ hi₄ hm he₄ hpq₄
    · have hfin : (⟨m.val + 2, by omega⟩ : Fin 8) = ⟨pos.val + 2, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hfin, hextra, hm, hep]
  have hfeq : f = color8 bL bR pos q extra := by
    funext x; fin_cases x
    · exact hf0
    · exact hf1
    · exact hmid_eq 0
    · exact hmid_eq 1
    · exact hmid_eq 2
    · exact hmid_eq 3
    · exact hf6
    · exact hf7
  rw [hfeq] at hbool
  cases bL <;> cases bR
  · exact Bool.false_ne_true ((h00 pos q extra).symm.trans hbool)
  · exact Bool.false_ne_true ((h01 pos q extra).symm.trans hbool)
  · exact Bool.false_ne_true ((h10 pos q extra).symm.trans hbool)
  · exact Bool.false_ne_true ((h11 pos q extra).symm.trans hbool)

private lemma not_definesCPGraph_seven_panGraph_four : ¬ DefinesCPGraph 7 (panGraph 4) := by
  rw [Iso.definesCPGraph_iff pan4IsoFin5]
  exact not_definesCPGraph_seven_of_unique_cover pan4AdjBool (by decide) (by decide) (by decide)

private lemma not_definesCPGraph_eight_panGraph_four : ¬ DefinesCPGraph 8 (panGraph 4) := by
  rw [Iso.definesCPGraph_iff pan4IsoFin5]
  exact not_definesCPGraph_eight_of_unique_cover pan4AdjBool (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

private lemma not_definesCPGraph_seven_bullGraph : ¬ DefinesCPGraph 7 bullGraph :=
  not_definesCPGraph_seven_of_unique_cover bullAdjBool (by decide) (by decide) (by decide)

private lemma not_definesCPGraph_eight_bullGraph : ¬ DefinesCPGraph 8 bullGraph :=
  not_definesCPGraph_eight_of_unique_cover bullAdjBool (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

end NegativeObstructions

/-! ### 4. Complete Table Characterization and Equivalence with $\mathcal{F}$ -/

section TableAndEquivalence

/-- Exact truth table determining whether the path $P_k$ defines `(cpGraphFamily i).2` for each
`i : Fin 18` and `k : ℕ`, incorporating the corrected `false` value at `(1, 3)` ($K_2$ on $P_3$).
-/
def cpGraphTable (i : Fin 18) (k : ℕ) : Bool :=
  match i.val with
  | 0 => k == 1 | 2 => k == 2 | 3 => k == 3
  | 1 | 4 | 9 => decide (4 ≤ k) | 5 | 8 | 10 => decide (5 ≤ k)
  | 6 | 7 | 11 | 12 => decide (6 ≤ k) | 15 | 16 => decide (7 ≤ k)
  | 13 | 14 => decide (9 ≤ k) | _ => decide (10 ≤ k)

/-- Definitional expansion of `cpGraphTable`. -/
lemma cpGraphTable_def :
    cpGraphTable = fun (i : Fin 18) (k : ℕ) ↦
      match i.val with
      | 0 => k == 1 | 2 => k == 2 | 3 => k == 3
      | 1 | 4 | 9 => decide (4 ≤ k) | 5 | 8 | 10 => decide (5 ≤ k)
      | 6 | 7 | 11 | 12 => decide (6 ≤ k) | 15 | 16 => decide (7 ≤ k)
      | 13 | 14 => decide (9 ≤ k) | _ => decide (10 ≤ k) := by
  rfl

/-- Evaluation formula for `cpGraphTable i k` in terms of `i.val`. -/
@[simp, grind =]
theorem cpGraphTable_apply (i : Fin 18) (k : ℕ) :
    cpGraphTable i k =
      match i.val with
      | 0 => k == 1 | 2 => k == 2 | 3 => k == 3
      | 1 | 4 | 9 => decide (4 ≤ k) | 5 | 8 | 10 => decide (5 ≤ k)
      | 6 | 7 | 11 | 12 => decide (6 ≤ k) | 15 | 16 => decide (7 ≤ k)
      | 13 | 14 => decide (9 ≤ k) | _ => decide (10 ≤ k) := by
  rfl

/-- Propositional characterization of `cpGraphTable i k = true`. -/
theorem cpGraphTable_eq_true_iff (i : Fin 18) (k : ℕ) :
    cpGraphTable i k = true ↔
      match i.val with
      | 0 => k = 1 | 2 => k = 2 | 3 => k = 3
      | 1 | 4 | 9 => 4 ≤ k | 5 | 8 | 10 => 5 ≤ k
      | 6 | 7 | 11 | 12 => 6 ≤ k | 15 | 16 => 7 ≤ k
      | 13 | 14 => 9 ≤ k | _ => 10 ≤ k := by
  fin_cases i <;> simp

private lemma card_cpGraphFamily_pos (i : Fin 18) : 1 ≤ Fintype.card (cpGraphFamily i).1 := by
  fin_cases i <;> decide

private lemma definesCPGraph_of_cpGraphTable {i : Fin 18} {k : ℕ}
    (h : cpGraphTable i k = true) : DefinesCPGraph k (cpGraphFamily i).2 := by
  revert h
  fin_cases i <;> intro h <;>
    simp only [cpGraphTable_apply, beq_iff_eq, decide_eq_true_eq] at h
  · subst h; exact definesCPGraph_one_top_fin_one
  · exact definesCPGraph_top_fin_two_of_four_le h
  · subst h; exact definesCPGraph_two_bot_fin_two
  · subst h; exact definesCPGraph_three_k1_union_k2
  · exact definesCPGraph_pathGraph_three_of_four_le h
  · by_cases hk5 : k = 5
    · subst hk5; exact definesCPGraph_five_top_fin_three
    · exact definesCPGraph_top_fin_three_of_six_le (by omega)
  · exact definesCPGraph_starGraph_four_of_six_le h
  · rcases (by omega : k = 6 ∨ k = 7 ∨ 8 ≤ k) with rfl | rfl | hk8
    · exact definesCPGraph_six_twoK2Graph
    · exact definesCPGraph_seven_twoK2Graph
    · exact definesCPGraph_twoK2Graph_of_eight_le hk8
  · rcases (by omega : k = 5 ∨ k = 6 ∨ 7 ≤ k) with rfl | rfl | hk7
    · exact definesCPGraph_five_pathGraph_four
    · exact definesCPGraph_six_pathGraph_four
    · exact definesCPGraph_pathGraph_four_of_seven_le hk7
  · exact definesCPGraph_cycleGraph_four_of_four_le h
  · exact definesCPGraph_panGraph_three_of_five_le h
  · exact definesCPGraph_diamondGraph_of_six_le h
  · exact definesCPGraph_pathGraph_two_sum_three_of_six_le h
  · exact definesCPGraph_panGraph_four_of_nine_le h
  · exact definesCPGraph_bullGraph_of_nine_le h
  · exact definesCPGraph_pathGraph_five_of_seven_le h
  · rcases (by omega : k = 7 ∨ k = 8 ∨ 9 ≤ k) with rfl | rfl | hk9
    · exact definesCPGraph_seven_doubleStar_one_two
    · exact definesCPGraph_eight_doubleStar_one_two
    · exact definesCPGraph_doubleStar_one_two_of_nine_le hk9
  · exact definesCPGraph_doubleStar_two_two_of_ten_le h

private lemma not_definesCPGraph_of_cpGraphTable_false {i : Fin 18} {k : ℕ}
    (hf : cpGraphTable i k = false) : ¬ DefinesCPGraph k (cpGraphFamily i).2 := by
  by_cases hk0 : k = 0
  · subst hk0; intro hdef
    have := (card_le_of_definesCPGraph hdef).2; have := card_cpGraphFamily_pos i; omega
  have hk1 : 1 ≤ k := by omega
  by_cases hi3 : 4 ≤ i.val ∧ k ≤ 3
  · exact not_definesCPGraph_of_le_three hk1 hi3.2 hi3.1
  revert hf hi3
  fin_cases i <;> intro hf hi3 <;>
    simp only [cpGraphTable_apply, beq_eq_false_iff_ne, ne_eq, decide_eq_false_iff_not,
      not_le, not_and] at hf hi3
  · exact not_definesCPGraph_top_fin_one_of_two_le (by omega)
  · rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl
    · exact fun h ↦ absurd (card_le_of_definesCPGraph h).2 (by decide)
    · exact not_definesCPGraph_two_top_fin_two
    · exact not_definesCPGraph_three_top_fin_two
  · rcases (by omega : k = 1 ∨ k = 3 ∨ 4 ≤ k) with rfl | rfl | hk4
    · exact fun h ↦ absurd (card_le_of_definesCPGraph h).2 (by decide)
    · exact not_definesCPGraph_three_bot_fin_two
    · exact not_definesCPGraph_bot_fin_two_of_four_le hk4
  · rcases (by omega : k ≤ 2 ∨ 4 ≤ k) with hk2 | hk4
    · exact fun h ↦ by have hc : 3 ≤ k := (card_le_of_definesCPGraph h).2; omega
    · exact not_definesCPGraph_k1_union_k2_of_four_le hk4
  · exfalso; omega
  · obtain rfl : k = 4 := by omega
    exact not_definesCPGraph_succ_of_no_match (m := 3) (by omega) (by decide) (by decide)
  · rcases (by omega : k = 4 ∨ k = 5) with rfl | rfl
    · exact not_definesCPGraph_four_of_card_four (i := ⟨6, by decide⟩) (by decide) (by decide)
    · exact not_definesCPGraph_succ_of_no_match (m := 4) (by omega) (by decide) (by decide)
  · rcases (by omega : k = 4 ∨ k = 5) with rfl | rfl
    · exact not_definesCPGraph_four_of_card_four (i := ⟨7, by decide⟩) (by decide) (by decide)
    · exact not_definesCPGraph_succ_of_no_match (m := 4) (by omega) (by decide) (by decide)
  · obtain rfl : k = 4 := by omega
    exact not_definesCPGraph_four_of_card_four (i := ⟨8, by decide⟩) (by decide) (by decide)
  · exfalso; omega
  · obtain rfl : k = 4 := by omega
    exact not_definesCPGraph_four_of_card_four (i := ⟨10, by decide⟩) (by decide) (by decide)
  · rcases (by omega : k = 4 ∨ k = 5) with rfl | rfl
    · exact not_definesCPGraph_four_of_card_four (i := ⟨11, by decide⟩) (by decide) (by decide)
    · exact not_definesCPGraph_succ_of_no_match (m := 4) (by omega) (by decide) (by decide)
  · exact not_definesCPGraph_of_card_five (by omega) (by decide)
  · rcases (by omega : (k = 4 ∨ k = 5) ∨ k = 6 ∨ k = 7 ∨ k = 8) with hk45 | rfl | rfl | rfl
    · exact not_definesCPGraph_of_card_five hk45 (by decide)
    · exact not_definesCPGraph_succ_of_no_match (m := 5) (by omega) (by decide) (by decide)
    · exact not_definesCPGraph_seven_panGraph_four
    · exact not_definesCPGraph_eight_panGraph_four
  · rcases (by omega : (k = 4 ∨ k = 5) ∨ k = 6 ∨ k = 7 ∨ k = 8) with hk45 | rfl | rfl | rfl
    · exact not_definesCPGraph_of_card_five hk45 (by decide)
    · exact not_definesCPGraph_succ_of_no_match (m := 5) (by omega) (by decide) (by decide)
    · exact not_definesCPGraph_seven_bullGraph
    · exact not_definesCPGraph_eight_bullGraph
  · rcases (by omega : (k = 4 ∨ k = 5) ∨ k = 6) with hk45 | rfl
    · exact not_definesCPGraph_of_card_five hk45 (by decide)
    · exact not_definesCPGraph_succ_of_no_match (m := 5) (by omega) (by decide) (by decide)
  · rcases (by omega : (k = 4 ∨ k = 5) ∨ k = 6) with hk45 | rfl
    · exact not_definesCPGraph_of_card_five hk45 (by decide)
    · exact not_definesCPGraph_succ_of_no_match (m := 5) (by omega) (by decide) (by decide)
  · have hk9 : k ≤ 9 := by omega
    intro hdef; have hc := (card_le_of_definesCPGraph hdef).1
    rw [coalitionNumber_pathGraph] at hc
    have h6 : Fintype.card (cpGraphFamily ⟨17, by decide⟩).1 = 6 := by decide
    rw [h6] at hc; split_ifs at hc <;> omega

/-- Complete characterization of which $\mathrm{CP}$-graphs in `cpGraphFamily` are defined by the
path $P_k$, for all `i : Fin 18` and `k : ℕ`. -/
theorem definesCPGraph_cpGraphFamily_iff (i : Fin 18) (k : ℕ) :
    DefinesCPGraph k (cpGraphFamily i).2 ↔ cpGraphTable i k = true := by
  cases h : cpGraphTable i k
  · exact iff_of_false (not_definesCPGraph_of_cpGraphTable_false h) Bool.false_ne_true
  · exact iff_of_true (definesCPGraph_of_cpGraphTable h) rfl

/-- A simple graph `G` is a $\mathrm{CP}$-graph (defined by some coalition partition of $P_k$ with
$k \ge 1$) if and only if `G` belongs to the $18$-graph family `IsCPGraphFamily`. -/
theorem isCPGraph_iff_isCPGraphFamily {V : Type*} (G : SimpleGraph V) :
    IsCPGraph G ↔ IsCPGraphFamily G := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨k, hk, π, hπ, ⟨e⟩⟩ := (isCPGraph_iff G).mp h
    exact (Iso.isCPGraphFamily_iff e).mp (isCPGraphFamily_coalitionGraph_pathGraph hk π hπ)
  · obtain ⟨i, ⟨e⟩⟩ := (isCPGraphFamily_iff G).mp h
    rw [Iso.isCPGraph_iff e, isCPGraph_iff]
    let w : Fin 18 → ℕ := fun j ↦ match j.val with | 0 => 1 | 2 => 2 | 3 => 3 | _ => 10
    have hw : ∀ j : Fin 18, 1 ≤ w j ∧ cpGraphTable j (w j) = true := by decide
    exact ⟨w i, (hw i).1, (definesCPGraph_cpGraphFamily_iff i (w i)).mpr (hw i).2⟩

end TableAndEquivalence

/-! ### 5. Exact Count $\mathrm{NC}(P_k)$ and Absence of Universal Coalition Paths -/

section CountingAndUniversality

private def ncPathExpected (k : ℕ) : ℕ :=
  match k with
  | 0 => 0 | 1 | 2 | 3 => 1 | 4 => 3 | 5 => 6 | 6 => 10
  | 7 | 8 => 12 | 9 => 14 | _ + 10 => 15

/-- Exact piecewise formula for $\mathrm{NC}(P_k)$, the number of pairwise non-isomorphic
$\mathrm{CP}$-graphs in `cpGraphFamily` defined by coalition partitions of $P_k$. -/
theorem ncPath_eq (k : ℕ) :
    ncPath k =
      match k with
      | 0 => 0 | 1 | 2 | 3 => 1 | 4 => 3 | 5 => 6 | 6 => 10
      | 7 | 8 => 12 | 9 => 14 | _ + 10 => 15 := by
  change ncPath k = ncPathExpected k
  have hcard (n : ℕ) : ncPath n = (Finset.univ.filter fun i : Fin 18 ↦ cpGraphTable i n).card :=
    ncPath_eq_card_of_iff n (Finset.univ.filter fun i : Fin 18 ↦ cpGraphTable i n) fun i ↦ by
      simp [definesCPGraph_cpGraphFamily_iff]
  by_cases hk10 : k < 10
  · rw [hcard k]
    exact (by decide : ∀ m : Fin 10,
      (Finset.univ.filter fun i : Fin 18 ↦ cpGraphTable i m.val).card = ncPathExpected m.val)
      ⟨k, hk10⟩
  · obtain ⟨d, rfl⟩ : ∃ d, k = d + 10 := ⟨k - 10, by omega⟩
    rw [hcard (d + 10)]
    have heq : (Finset.univ.filter fun i : Fin 18 ↦ cpGraphTable i (d + 10)) =
        (Finset.univ.filter fun i : Fin 18 ↦ cpGraphTable i 10) := by
      ext i; fin_cases i <;> simp
    rw [heq]
    exact (by decide : (Finset.univ.filter fun i : Fin 18 ↦ cpGraphTable i 10).card = 15)

/-- The path $P_3$ defines exactly $1$ $\mathrm{CP}$-graph ($K_1 \cup K_2$), not $2$. -/
theorem ncPath_three : ncPath 3 = 1 :=
  ncPath_eq 3

/-- No path $P_k$ is a universal coalition path. -/
theorem not_isUniversalCoalitionPath (k : ℕ) : ¬ IsUniversalCoalitionPath k := by
  rw [isUniversalCoalitionPath_iff_ncPath_eq, ncPath_eq]
  rintro ⟨_, h18⟩
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | d <;> (dsimp only at h18; omega)

end CountingAndUniversality

end Papers.arxiv_2111_08945
