module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samvel Kh. Darbinyan, Gregory Z. Gutin, "On
   d-panconnected tournaments with large semidegrees", arXiv:2112.08807 (v1),
   https://arxiv.org/abs/2112.08807, DOI: https://doi.org/10.1016/j.disc.2022.112931. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_08807.Preliminaries
public import Papers.arxiv_2112_08807.PathSurgeryLemmas

/-!
# Small-Order Tournament Panconnectivity, Family `G - S` 4-Cycles, and Order-Bound Errata

This module establishes the small-order tournament base cases (`p ≤ 5`, `p = 7`, `p = 8`), the
universal arc `4`-cycle property of the exceptional family $\mathcal{G} - S$, and the `p = 5`
counterexamples refuting the semidegree reformulation in Remark 2 when the order hypothesis is
omitted (`arXiv:2112.08807v1`, `main.tex`, Section 1, L77–161) under
standard Lean axioms:

1. **Regular tournaments of order at most `5`** (`hasDirectedCycleOfArc_three`,
   `isArcPancyclic_of_card_le_five`): every regular tournament of order `p ≤ 5` is arc pancyclic
   (Alspach's base cases `p ∈ {1, 3, 5}`).
2. **Regular tournaments of order `7`** (`isStronglyPanconnected_of_card_eq_seven`): every regular
   tournament of order `7` is strongly panconnected (Alspach–Reid–Roselle base case `p = 7`).
3. **Arc `4`-cycles in `IsFamilyGMinusS`** (`IsFamilyGMinusS.isTournament`,
   `IsFamilyGMinusS.hasDirectedCycleOfArc_four`,
   `IsFamilyGMinusS.isDArcPancyclic_four_of_isDStronglyPanconnected_four`): every arc of a
   tournament in `IsFamilyGMinusS` lies on a directed `4`-cycle, upgrading `4`-strong
   panconnectivity to `4`-arc pancyclicity.
4. **Almost regular tournaments of order `8`** (`isDArcPancyclic_four_of_card_eq_eight`): every
   almost regular tournament of order `8` is `4`-arc pancyclic (Jacobsen's base case `p = 8`).
5. **Order-bound necessity in Remark 2** (`remark_2_first_branch_without_order_false`,
   `remark_2_second_branch_repaired_family_without_order_false`): explicit `p = 5` counterexamples
   via `Digraph.cycTournamentFinFive` showing that both branches of Remark 2 fail without the
   order lower bound `p + i(T) ≥ 11`.

## Main declarations

- `Papers.arxiv_2112_08807.hasDirectedCycleOfArc_three`,
  `Papers.arxiv_2112_08807.isArcPancyclic_of_card_le_five`
- `Papers.arxiv_2112_08807.isStronglyPanconnected_of_card_eq_seven`
- `Papers.arxiv_2112_08807.IsFamilyGMinusS.isTournament`,
  `Papers.arxiv_2112_08807.IsFamilyGMinusS.hasDirectedCycleOfArc_four`,
  `Papers.arxiv_2112_08807.IsFamilyGMinusS.isDArcPancyclic_four_of_isDStronglyPanconnected_four`
- `Papers.arxiv_2112_08807.isDArcPancyclic_four_of_card_eq_eight`
- `Papers.arxiv_2112_08807.remark_2_first_branch_without_order_false`,
  `Papers.arxiv_2112_08807.remark_2_second_branch_repaired_family_without_order_false`

## Source correspondence

- `main.tex` (Section 1, , , Remark 2,
  consequences (i)–(iii), L86–161).

## Formalization Notes

- Remark 2 (`main.tex` L149–152) states the semidegree reformulation of  without
  repeating the order condition `p + m ≥ 11`; at `p = 5`, `Digraph.cycTournamentFinFive` (`d^± = 2`)
  satisfies both semidegree intervals (`6 ≤ 6 ≤ 6` and `9 ≤ 10 ≤ 11`) yet is neither `4`-strongly
  panconnected nor in `IsFamilyGMinusS`.
-/

public section

namespace Papers.arxiv_2112_08807

open Digraph Finset Function

/-! ### Section 1: Degree Saturation, Explicit Chains, and Path Surgery Helpers -/

section SmallOrderHelpers
variable {V : Type*}

private lemma ne_of_injOn_Icc {x : ℕ → V} {r i j : ℕ} (hinj : Set.InjOn x (Set.Icc 0 r))
    (hi : i ≤ r) (hj : j ≤ r) (hij : i ≠ j) : x i ≠ x j := fun heq ↦
  hij (hinj ⟨Nat.zero_le _, hi⟩ ⟨Nat.zero_le _, hj⟩ heq)

private lemma adj_of_outDegree_le_card [Fintype V] {T : Digraph V} (hT : T.IsTournament) {z u : V}
    {S : Finset V} (hdeg : T.outDegree z ≤ #S) (hdom : ∀ w ∈ S, T.Adj z w) (huz : u ≠ z)
    (huS : u ∉ S) : T.Adj u z := by
  classical
  refine (hT.adj_iff_not_adj huz).mpr fun hzu ↦ ?_
  have hle : #(insert u S) ≤ T.outDegree z := by
    rw [← card_outNeighborFinset_univ T z]
    refine card_le_outNeighborFinset_of_dominates (Finset.subset_univ _) fun w hw ↦ ?_
    exact (Finset.mem_insert.mp hw).elim (fun h ↦ h ▸ hzu) (hdom w)
  rw [Finset.card_insert_of_notMem huS] at hle
  omega

private lemma adj_of_inDegree_le_card [Fintype V] {T : Digraph V} (hT : T.IsTournament) {z u : V}
    {S : Finset V} (hdeg : T.inDegree z ≤ #S) (hdom : ∀ w ∈ S, T.Adj w z) (hzu : z ≠ u)
    (huS : u ∉ S) : T.Adj z u :=
  adj_of_outDegree_le_card (isTournament_reverse_iff.mpr hT) (by rwa [outDegree_reverse]) hdom
    hzu.symm huS

private lemma adj_of_outDegree_le_list [Fintype V] {T : Digraph V} (hT : T.IsTournament) {z u : V}
    (L : List V) (hdeg : T.outDegree z ≤ L.length) (hnodup : L.Nodup)
    (hdom : ∀ w ∈ L, T.Adj z w) (huz : u ≠ z) (huL : u ∉ L) : T.Adj u z := by
  classical
  exact adj_of_outDegree_le_card hT (S := L.toFinset)
    (by rwa [List.toFinset_card_of_nodup hnodup]) (fun w hw ↦ hdom w (List.mem_toFinset.mp hw))
    huz (fun h ↦ huL (List.mem_toFinset.mp h))

private lemma adj_of_outDegree_le_two [Fintype V] {T : Digraph V} (hT : T.IsTournament)
    {z a b u : V} (hdeg : T.outDegree z ≤ 2) (hab : a ≠ b) (hza : T.Adj z a) (hzb : T.Adj z b)
    (huz : u ≠ z) (hua : u ≠ a) (hub : u ≠ b) : T.Adj u z :=
  adj_of_outDegree_le_list hT [a, b] hdeg (by simp [hab])
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro _ (rfl | rfl) <;> assumption)
    huz (by simp [hua, hub])

private lemma adj_of_inDegree_le_two [Fintype V] {T : Digraph V} (hT : T.IsTournament)
    {z a b u : V} (hdeg : T.inDegree z ≤ 2) (hab : a ≠ b) (haz : T.Adj a z) (hbz : T.Adj b z)
    (hzu : z ≠ u) (hua : u ≠ a) (hub : u ≠ b) : T.Adj z u :=
  adj_of_outDegree_le_two (isTournament_reverse_iff.mpr hT) (by rwa [outDegree_reverse]) hab haz
    hbz hzu.symm hua hub

private lemma adj_of_outDegree_le_three [Fintype V] {T : Digraph V} (hT : T.IsTournament)
    {z a b c u : V} (hdeg : T.outDegree z ≤ 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hza : T.Adj z a) (hzb : T.Adj z b) (hzc : T.Adj z c)
    (huz : u ≠ z) (hua : u ≠ a) (hub : u ≠ b) (huc : u ≠ c) : T.Adj u z :=
  adj_of_outDegree_le_list hT [a, b, c] hdeg (by simp [hab, hac, hbc])
    (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro _ (rfl | rfl | rfl) <;> assumption)
    huz (by simp [hua, hub, huc])

private lemma adj_of_inDegree_le_three [Fintype V] {T : Digraph V} (hT : T.IsTournament)
    {z a b c u : V} (hdeg : T.inDegree z ≤ 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (haz : T.Adj a z) (hbz : T.Adj b z) (hcz : T.Adj c z)
    (hzu : z ≠ u) (hua : u ≠ a) (hub : u ≠ b) (huc : u ≠ c) : T.Adj z u :=
  adj_of_outDegree_le_three (isTournament_reverse_iff.mpr hT) (by rwa [outDegree_reverse]) hab hac
    hbc haz hbz hcz hzu.symm hua hub huc

private lemma adj_of_path_slice_out [Fintype V] {T : Digraph V} (hT : T.IsTournament) {x : ℕ → V}
    {r a b : ℕ} (hinj : Set.InjOn x (Set.Icc 0 r)) (hbr : b ≤ r) {z u : V}
    (hdeg : T.outDegree z ≤ b + 1 - a) (hdom : ∀ i, a ≤ i → i ≤ b → T.Adj z (x i))
    (huz : u ≠ z) (huP : ∀ i, a ≤ i → i ≤ b → u ≠ x i) : T.Adj u z := by
  classical
  have hcard : #((Finset.Icc a b).image x) = b + 1 - a := by
    rw [Finset.card_image_of_injOn fun i hi j hj h ↦ hinj
      ⟨Nat.zero_le _, (Finset.mem_Icc.mp hi).2.trans hbr⟩
      ⟨Nat.zero_le _, (Finset.mem_Icc.mp hj).2.trans hbr⟩ h, Nat.card_Icc]
  refine adj_of_outDegree_le_card hT (S := (Finset.Icc a b).image x) (hcard ▸ hdeg)
    (fun w hw ↦ ?_) huz (fun hmem ↦ ?_)
  · rcases Finset.mem_image.mp hw with ⟨i, hi, rfl⟩
    exact hdom i (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2
  · rcases Finset.mem_image.mp hmem with ⟨i, hi, heq⟩
    exact huP i (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2 heq.symm

private lemma adj_of_path_slice_in [Fintype V] {T : Digraph V} (hT : T.IsTournament) {x : ℕ → V}
    {r a b : ℕ} (hinj : Set.InjOn x (Set.Icc 0 r)) (hbr : b ≤ r) {z u : V}
    (hdeg : T.inDegree z ≤ b + 1 - a) (hdom : ∀ i, a ≤ i → i ≤ b → T.Adj (x i) z)
    (hzu : z ≠ u) (huP : ∀ i, a ≤ i → i ≤ b → u ≠ x i) : T.Adj z u :=
  adj_of_path_slice_out (isTournament_reverse_iff.mpr hT) hinj hbr
    (by rwa [outDegree_reverse]) hdom hzu.symm huP

private lemma adj_of_z_path3_in [Fintype V] {T : Digraph V} (hT : T.IsTournament) {x : ℕ → V}
    {r k a b c m : ℕ} (hinj : Set.InjOn x (Set.Icc 0 r)) {z : V} (hzP : ∀ i ≤ r, z ≠ x i)
    (hord : k ≤ r ∧ a < b ∧ b < c ∧ c ≤ r ∧ m ≤ r ∧ m ≠ k ∧ m ≠ a ∧ m ≠ b ∧ m ≠ c)
    (hdeg : T.inDegree (x k) ≤ 4) (hzk : T.Adj z (x k))
    (hak : T.Adj (x a) (x k)) (hbk : T.Adj (x b) (x k)) (hck : T.Adj (x c) (x k)) :
    T.Adj (x k) (x m) := by
  refine adj_of_outDegree_le_list (isTournament_reverse_iff.mpr hT) [z, x a, x b, x c]
    (by rwa [outDegree_reverse]) ?_ ?_ (ne_of_injOn_Icc hinj (by omega) (by omega) (by omega)) ?_
  · simp [hzP a (by omega), hzP b (by omega), hzP c (by omega),
      ne_of_injOn_Icc hinj (i := a) (j := b) (by omega) (by omega) (by omega),
      ne_of_injOn_Icc hinj (i := a) (j := c) (by omega) (by omega) (by omega),
      ne_of_injOn_Icc hinj (i := b) (j := c) (by omega) (by omega) (by omega)]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, reverse_adj]
    rintro _ (rfl | rfl | rfl | rfl) <;> assumption
  · simp [(hzP m (by omega)).symm,
      ne_of_injOn_Icc hinj (i := m) (j := a) (by omega) (by omega) (by omega),
      ne_of_injOn_Icc hinj (i := m) (j := b) (by omega) (by omega) (by omega),
      ne_of_injOn_Icc hinj (i := m) (j := c) (by omega) (by omega) (by omega)]

private lemma adj_of_z_path3_out [Fintype V] {T : Digraph V} (hT : T.IsTournament) {x : ℕ → V}
    {r k a b c m : ℕ} (hinj : Set.InjOn x (Set.Icc 0 r)) {z : V} (hzP : ∀ i ≤ r, z ≠ x i)
    (hord : k ≤ r ∧ a < b ∧ b < c ∧ c ≤ r ∧ m ≤ r ∧ m ≠ k ∧ m ≠ a ∧ m ≠ b ∧ m ≠ c)
    (hdeg : T.outDegree (x k) ≤ 4) (hkz : T.Adj (x k) z)
    (hka : T.Adj (x k) (x a)) (hkb : T.Adj (x k) (x b)) (hkc : T.Adj (x k) (x c)) :
    T.Adj (x m) (x k) :=
  adj_of_z_path3_in (isTournament_reverse_iff.mpr hT) hinj hzP hord
    (by rwa [inDegree_reverse]) hkz hka hkb hkc

private lemma adj_of_z2_path2_in [Fintype V] {T : Digraph V} (hT : T.IsTournament) {x : ℕ → V}
    {r k a b m : ℕ} (hinj : Set.InjOn x (Set.Icc 0 r)) {z₁ z₂ : V}
    (hz₁P : ∀ i ≤ r, z₁ ≠ x i) (hz₂P : ∀ i ≤ r, z₂ ≠ x i) (hz₁₂_ne : z₁ ≠ z₂)
    (hord : k ≤ r ∧ a < b ∧ b ≤ r ∧ m ≤ r ∧ m ≠ k ∧ m ≠ a ∧ m ≠ b)
    (hdeg : T.inDegree (x k) ≤ 4) (hz₁ : T.Adj z₁ (x k)) (hz₂ : T.Adj z₂ (x k))
    (hak : T.Adj (x a) (x k)) (hbk : T.Adj (x b) (x k)) : T.Adj (x k) (x m) := by
  refine adj_of_outDegree_le_list (isTournament_reverse_iff.mpr hT) [z₁, z₂, x a, x b]
    (by rwa [outDegree_reverse]) ?_ ?_ (ne_of_injOn_Icc hinj (by omega) (by omega) (by omega)) ?_
  · simp [hz₁₂_ne, hz₁P a (by omega), hz₁P b (by omega), hz₂P a (by omega), hz₂P b (by omega),
      ne_of_injOn_Icc hinj (i := a) (j := b) (by omega) (by omega) (by omega)]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, reverse_adj]
    rintro _ (rfl | rfl | rfl | rfl) <;> assumption
  · simp [(hz₁P m (by omega)).symm, (hz₂P m (by omega)).symm,
      ne_of_injOn_Icc hinj (i := m) (j := a) (by omega) (by omega) (by omega),
      ne_of_injOn_Icc hinj (i := m) (j := b) (by omega) (by omega) (by omega)]

private lemma adj_of_z2_path2_out [Fintype V] {T : Digraph V} (hT : T.IsTournament) {x : ℕ → V}
    {r k a b m : ℕ} (hinj : Set.InjOn x (Set.Icc 0 r)) {z₁ z₂ : V}
    (hz₁P : ∀ i ≤ r, z₁ ≠ x i) (hz₂P : ∀ i ≤ r, z₂ ≠ x i) (hz₁₂_ne : z₁ ≠ z₂)
    (hord : k ≤ r ∧ a < b ∧ b ≤ r ∧ m ≤ r ∧ m ≠ k ∧ m ≠ a ∧ m ≠ b)
    (hdeg : T.outDegree (x k) ≤ 4) (hz₁ : T.Adj (x k) z₁) (hz₂ : T.Adj (x k) z₂)
    (hka : T.Adj (x k) (x a)) (hkb : T.Adj (x k) (x b)) : T.Adj (x m) (x k) :=
  adj_of_z2_path2_in (isTournament_reverse_iff.mpr hT) hinj hz₁P hz₂P hz₁₂_ne hord
    (by rwa [inDegree_reverse]) hz₁ hz₂ hka hkb

private lemma hasPath3 {D : Digraph V} {u₀ u₁ u₂ u₃ : V}
    (h01_ne : u₀ ≠ u₁) (h02_ne : u₀ ≠ u₂) (h03_ne : u₀ ≠ u₃)
    (h12_ne : u₁ ≠ u₂) (h13_ne : u₁ ≠ u₃) (h23_ne : u₂ ≠ u₃)
    (h01 : D.Adj u₀ u₁) (h12 : D.Adj u₁ u₂) (h23 : D.Adj u₂ u₃) :
    D.HasDirectedPathOfLength u₀ u₃ 3 :=
  ⟨[u₀, u₁, u₂, u₃], ⟨⟨by simp, by simp [h01_ne, h02_ne, h03_ne, h12_ne, h13_ne, h23_ne],
    by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨h01, h12, h23⟩⟩,
    rfl, rfl⟩, rfl⟩

private lemma hasPath4 {D : Digraph V} {u₀ u₁ u₂ u₃ u₄ : V}
    (h01_ne : u₀ ≠ u₁) (h02_ne : u₀ ≠ u₂) (h03_ne : u₀ ≠ u₃) (h04_ne : u₀ ≠ u₄)
    (h12_ne : u₁ ≠ u₂) (h13_ne : u₁ ≠ u₃) (h14_ne : u₁ ≠ u₄)
    (h23_ne : u₂ ≠ u₃) (h24_ne : u₂ ≠ u₄) (h34_ne : u₃ ≠ u₄)
    (h01 : D.Adj u₀ u₁) (h12 : D.Adj u₁ u₂) (h23 : D.Adj u₂ u₃) (h34 : D.Adj u₃ u₄) :
    D.HasDirectedPathOfLength u₀ u₄ 4 :=
  ⟨[u₀, u₁, u₂, u₃, u₄], ⟨⟨by simp,
    by simp [h01_ne, h02_ne, h03_ne, h04_ne, h12_ne, h13_ne, h14_ne, h23_ne, h24_ne, h34_ne],
    by
      simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
      exact ⟨h01, h12, h23, h34⟩⟩, rfl, rfl⟩, rfl⟩

private lemma mem_nil_iff_false {α : Type*} {x : α} : x ∈ ([] : List α) ↔ False :=
  ⟨(fun h ↦ nomatch h), False.elim⟩

private lemma hasPath_insert {D : Digraph V} {x : ℕ → V} {r i : ℕ} {z : V}
    (hir : i < r) (hzP : ∀ j ≤ r, z ≠ x j) (hinj : Set.InjOn x (Set.Icc 0 r))
    (hadj : ∀ j < r, D.Adj (x j) (x (j + 1))) (h1 : D.Adj (x i) z) (h2 : D.Adj z (x (i + 1))) :
    D.HasDirectedPathOfLength (x 0) (x r) (r + 1) := by
  obtain ⟨Q, hQ, hlen, -⟩ :=
    exists_isDirectedPathFromTo_subset_of_blocks hzP hinj hadj
      [.inl (0, i), .inr z, .inl (i + 1, r)] (List.cons_ne_nil _ _)
      (by
        simp only [List.mem_cons]
        rintro _ (rfl | rfl | rfl | hnil) <;> first | nomatch hnil | rfl | (dsimp only; omega))
      (by
        rw [List.pairwise_cons, List.pairwise_cons, iff_true_intro (List.pairwise_singleton _ _)]
        simp only [List.mem_cons, mem_nil_iff_false, or_false, forall_eq_or_imp, forall_eq,
          and_true, true_and]
        omega)
      rfl rfl (.cons_cons h1 (.cons_cons h2 (.singleton _)))
      (by change (i + 1 - 0) + (1 + ((r + 1 - (i + 1)) + 0)) = r + 2; omega)
  exact ⟨Q, hQ, hlen⟩

private lemma hasPath_blocks_5 {D : Digraph V} {x : ℕ → V} {r : ℕ} {z : V}
    (hzP : ∀ j ≤ r, z ≠ x j) (hinj : Set.InjOn x (Set.Icc 0 r))
    (hadj : ∀ j < r, D.Adj (x j) (x (j + 1))) {c₀ a₁ c₁ a₂ c₂ a₃ : ℕ}
    (hord : a₂ = c₀ + 1 ∧ a₂ ≤ c₂ ∧ a₁ = c₂ + 1 ∧ a₁ ≤ c₁ ∧ a₃ = c₁ + 1 ∧ a₃ ≤ r)
    (h1 : D.Adj (x c₀) (x a₁)) (h2 : D.Adj (x c₁) z)
    (h3 : D.Adj z (x a₂)) (h4 : D.Adj (x c₂) (x a₃)) :
    D.HasDirectedPathOfLength (x 0) (x r) (r + 1) := by
  obtain ⟨Q, hQ, hlen, -⟩ := exists_path_blocks_5 hzP hinj hadj hord h1 h2 h3 h4
  exact ⟨Q, hQ, hlen⟩

private lemma hasPath_two_ext {D : Digraph V} {x : ℕ → V} {r a₁ c₁ a₂ c₂ : ℕ} {z₁ z₂ : V}
    (hz₁P : ∀ j ≤ r, z₁ ≠ x j) (hz₂P : ∀ j ≤ r, z₂ ≠ x j) (hz₁₂_ne : z₁ ≠ z₂)
    (hinj : Set.InjOn x (Set.Icc 0 r)) (hadj : ∀ j < r, D.Adj (x j) (x (j + 1)))
    (hord : a₂ = 1 ∧ 1 ≤ c₂ ∧ a₁ = c₂ + 2 ∧ a₁ ≤ c₁ ∧ c₁ + 1 = r)
    (h1 : D.Adj (x 0) (x a₁)) (h2 : D.Adj (x c₁) z₁) (h3 : D.Adj z₁ z₂)
    (h4 : D.Adj z₂ (x a₂)) (h5 : D.Adj (x c₂) (x r)) :
    D.HasDirectedPathOfLength (x 0) (x r) (r + 1) := by
  refine (hasDirectedPathOfLength_induce_compl_of_blocks (D := D) (S := (∅ : Set V))
      (fun _ _ h ↦ h) hinj hadj
      [.inl (0, 0), .inl (a₁, c₁), .inr z₁, .inr z₂, .inl (a₂, c₂), .inl (r, r)]
      (List.cons_ne_nil _ _) ?_ ?_ rfl rfl
      (.cons_cons h1 (.cons_cons h2 (.cons_cons h3 (.cons_cons h4 (.cons_cons h5 (.singleton _))))))
      ?_).map_subtypeVal
  · simp only [List.mem_cons]
    rintro _ (rfl | rfl | rfl | rfl | rfl | rfl | hnil)
    · dsimp only; omega
    · dsimp only; omega
    · exact ⟨fun h ↦ h, hz₁P⟩
    · exact ⟨fun h ↦ h, hz₂P⟩
    · dsimp only; omega
    · dsimp only; omega
    · nomatch hnil
  · rw [List.pairwise_cons, List.pairwise_cons, List.pairwise_cons, List.pairwise_cons,
      List.pairwise_cons, iff_true_intro (List.pairwise_singleton _ _)]
    simp only [List.mem_cons, mem_nil_iff_false, or_false, forall_eq_or_imp, forall_eq,
      and_true, true_and]
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, hz₁₂_ne, ?_⟩ <;> omega
  · change (0 + 1 - 0) + ((c₁ + 1 - a₁) + (1 + (1 + ((c₂ + 1 - a₂) + ((r + 1 - r) + 0))))) = r + 2
    omega

private lemma adj_z_ge_of_no_ext {T : Digraph V} (hT : T.IsTournament) {x : ℕ → V} {r : ℕ}
    (hinj : Set.InjOn x (Set.Icc 0 r)) (hadj : ∀ i < r, T.Adj (x i) (x (i + 1)))
    (hno : ¬ T.HasDirectedPathOfLength (x 0) (x r) (r + 1)) {z : V} (hzP : ∀ i ≤ r, z ≠ x i)
    {k : ℕ} (hkz : T.Adj (x k) z) : ∀ m, k ≤ m → m ≤ r → T.Adj (x m) z := by
  intro m hkm hmr
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
  induction d with
  | zero => simpa using hkz
  | succ d ih =>
    have hprev : T.Adj (x (k + d)) z := ih (Nat.le_add_right k d) (by omega)
    refine (hT.adj_iff_not_adj (hzP (k + d + 1) (by omega)).symm).mpr fun hzx ↦
      hno (hasPath_insert (by omega) hzP hinj hadj hprev hzx)

private lemma z_adj_le_of_no_ext {T : Digraph V} (hT : T.IsTournament) {x : ℕ → V} {r : ℕ}
    (hinj : Set.InjOn x (Set.Icc 0 r)) (hadj : ∀ i < r, T.Adj (x i) (x (i + 1)))
    (hno : ¬ T.HasDirectedPathOfLength (x 0) (x r) (r + 1)) {z : V} (hzP : ∀ i ≤ r, z ≠ x i)
    {k : ℕ} (hkr : k ≤ r) (hzk : T.Adj z (x k)) : ∀ m ≤ k, T.Adj z (x m) := by
  intro m hmk
  obtain ⟨hinj', hadj'⟩ := reverse_path_props hinj hadj
  have h := adj_z_ge_of_no_ext (T := T.reverse) (x := fun i ↦ x (r - i))
    (isTournament_reverse_iff.mpr hT) hinj' hadj'
    (fun hp ↦ hno (hasDirectedPathOfLength_reverse.mp (by simpa using hp)))
    (fun i hi ↦ hzP (r - i) (by omega)) (k := r - k) (by simpa [Nat.sub_sub_self hkr] using hzk)
    (r - m) (by omega) (by omega)
  simpa [Nat.sub_sub_self (hmk.trans hkr)] using h

private lemma adj_xk_z_of_outDegree_le [Fintype V] {T : Digraph V} (hT : T.IsTournament)
    {x : ℕ → V} {r k : ℕ} (hinj : Set.InjOn x (Set.Icc 0 r))
    (hadj : ∀ i < r, T.Adj (x i) (x (i + 1)))
    (hno : ¬ T.HasDirectedPathOfLength (x 0) (x r) (r + 1)) {z : V} (hzP : ∀ i ≤ r, z ≠ x i)
    (hkr : k ≤ r) (hdeg : T.outDegree z ≤ k) : T.Adj (x k) z := by
  refine (hT.adj_iff_not_adj (hzP k hkr).symm).mpr fun hzk ↦ ?_
  have hall := z_adj_le_of_no_ext hT hinj hadj hno hzP hkr hzk
  have hk0 : 0 < k := by
    by_contra hk0
    have hz0 : T.Adj z (x 0) := (Nat.eq_zero_of_not_pos hk0) ▸ hzk
    exact hT.isOriented.not_adj_symm hz0
      (adj_of_outDegree_le_card hT (S := ∅) (by rw [Finset.card_empty]; omega) (by simp)
        (hzP 0 (Nat.zero_le r)).symm (by simp))
  exact hT.isOriented.not_adj_symm hzk
    (adj_of_path_slice_out hT hinj (a := 0) (b := k - 1) (by omega) (by omega)
      (fun i _ hi ↦ hall i (by omega)) (hzP k hkr).symm
      (fun i _ hi ↦ ne_of_injOn_Icc hinj hkr (by omega) (by omega)))

private lemma adj_z_xk_of_inDegree_le [Fintype V] {T : Digraph V} (hT : T.IsTournament)
    {x : ℕ → V} {r k : ℕ} (hinj : Set.InjOn x (Set.Icc 0 r))
    (hadj : ∀ i < r, T.Adj (x i) (x (i + 1)))
    (hno : ¬ T.HasDirectedPathOfLength (x 0) (x r) (r + 1)) {z : V} (hzP : ∀ i ≤ r, z ≠ x i)
    (hkr : k ≤ r) (hdeg : T.inDegree z ≤ r - k) : T.Adj z (x k) := by
  obtain ⟨hinj', hadj'⟩ := reverse_path_props hinj hadj
  have h := adj_xk_z_of_outDegree_le (T := T.reverse) (x := fun i ↦ x (r - i))
    (isTournament_reverse_iff.mpr hT) hinj' hadj'
    (fun hp ↦ hno (hasDirectedPathOfLength_reverse.mp (by simpa using hp)))
    (fun i hi ↦ hzP (r - i) (by omega)) (k := r - k) (by omega) (by rwa [outDegree_reverse])
  simpa [Nat.sub_sub_self hkr] using h

private lemma adj_xk_z_of_adj_ext [Fintype V] {T : Digraph V} (hT : T.IsTournament) {x : ℕ → V}
    {r k : ℕ} (hinj : Set.InjOn x (Set.Icc 0 r)) (hadj : ∀ i < r, T.Adj (x i) (x (i + 1)))
    (hno : ¬ T.HasDirectedPathOfLength (x 0) (x r) (r + 1)) {z₁ z₂ : V}
    (hz₁P : ∀ i ≤ r, z₁ ≠ x i) (hz₂P : ∀ i ≤ r, z₂ ≠ x i) (hz₁₂_ne : z₁ ≠ z₂)
    (hz₁₂ : T.Adj z₁ z₂) (hkr : k ≤ r) (hdeg : T.outDegree z₁ ≤ k + 1) : T.Adj (x k) z₁ := by
  refine (hT.adj_iff_not_adj (hz₁P k hkr).symm).mpr fun hz₁k ↦ ?_
  have hall := z_adj_le_of_no_ext hT hinj hadj hno hz₁P hkr hz₁k
  exact hT.isOriented.not_adj_symm hz₁₂
    (adj_of_path_slice_out hT hinj (a := 0) (b := k) hkr (by omega)
      (fun i _ hi ↦ hall i hi) hz₁₂_ne.symm (fun i _ hi ↦ hz₂P i (hi.trans hkr)))

private lemma adj_z_xk_of_adj_ext [Fintype V] {T : Digraph V} (hT : T.IsTournament) {x : ℕ → V}
    {r k : ℕ} (hinj : Set.InjOn x (Set.Icc 0 r)) (hadj : ∀ i < r, T.Adj (x i) (x (i + 1)))
    (hno : ¬ T.HasDirectedPathOfLength (x 0) (x r) (r + 1)) {z₁ z₂ : V}
    (hz₁P : ∀ i ≤ r, z₁ ≠ x i) (hz₂P : ∀ i ≤ r, z₂ ≠ x i) (hz₁₂_ne : z₁ ≠ z₂)
    (hz₁₂ : T.Adj z₁ z₂) (hkr : k ≤ r) (hdeg : T.inDegree z₂ ≤ r + 1 - k) : T.Adj z₂ (x k) := by
  obtain ⟨hinj', hadj'⟩ := reverse_path_props hinj hadj
  have h := adj_xk_z_of_adj_ext (T := T.reverse) (x := fun i ↦ x (r - i))
    (isTournament_reverse_iff.mpr hT) hinj' hadj'
    (fun hp ↦ hno (hasDirectedPathOfLength_reverse.mp (by simpa using hp)))
    (fun i hi ↦ hz₂P (r - i) (by omega)) (fun i hi ↦ hz₁P (r - i) (by omega)) hz₁₂_ne.symm hz₁₂
    (k := r - k) (by omega) (by rw [outDegree_reverse]; omega)
  simpa [Nat.sub_sub_self hkr] using h

private lemma exists_compl_finset_of_path [Fintype V] {x : ℕ → V} {r : ℕ}
    (hinj : Set.InjOn x (Set.Icc 0 r)) :
    ∃ A : Finset V, #A = Fintype.card V - (r + 1) ∧
      (∀ z ∈ A, ∀ i ≤ r, z ≠ x i) ∧ (∀ i ≤ r, x i ∉ A) := by
  classical
  let Pset : Finset V := (Finset.Icc 0 r).image x
  have hP : #Pset = r + 1 := by
    rw [Finset.card_image_of_injOn fun i hi j hj h ↦
      hinj (Set.mem_Icc.mpr (Finset.mem_Icc.mp hi)) (Set.mem_Icc.mpr (Finset.mem_Icc.mp hj)) h,
      Nat.card_Icc]
    omega
  refine ⟨Finset.univ \ Pset, ?_, fun z hz i hi heq ↦ ?_, fun i hi hmem ↦ ?_⟩
  · rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hP]
  · exact (Finset.mem_sdiff.mp hz).2
      (Finset.mem_image.mpr ⟨i, Finset.mem_Icc.mpr ⟨Nat.zero_le i, hi⟩, heq.symm⟩)
  · exact (Finset.mem_sdiff.mp hmem).2
      (Finset.mem_image.mpr ⟨i, Finset.mem_Icc.mpr ⟨Nat.zero_le i, hi⟩, rfl⟩)

private lemma exists_unique_compl_of_path [Fintype V] {x : ℕ → V} {r : ℕ}
    (hcard : Fintype.card V = r + 2) (hinj : Set.InjOn x (Set.Icc 0 r)) :
    ∃ z : V, ∀ i ≤ r, z ≠ x i := by
  obtain ⟨A, hA_card, hzP, -⟩ := exists_compl_finset_of_path hinj
  obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp (show #A = 1 by omega)
  exact ⟨z, hzP z (hz_eq ▸ Finset.mem_singleton_self z)⟩

private lemma exists_adj_pair_compl_of_path [Fintype V] {T : Digraph V} (hT : T.IsTournament)
    {x : ℕ → V} {r : ℕ} (hcard : Fintype.card V = r + 3) (hinj : Set.InjOn x (Set.Icc 0 r)) :
    ∃ z₁ z₂ : V, z₁ ≠ z₂ ∧ (∀ i ≤ r, z₁ ≠ x i) ∧ (∀ i ≤ r, z₂ ≠ x i) ∧ T.Adj z₁ z₂ := by
  classical
  obtain ⟨A, hA_card, hzP, -⟩ := exists_compl_finset_of_path hinj
  obtain ⟨u₁, u₂, hu_ne, hA_eq⟩ := Finset.card_eq_two.mp (show #A = 2 by omega)
  have hu₁ : u₁ ∈ A := hA_eq ▸ by simp
  have hu₂ : u₂ ∈ A := hA_eq ▸ by simp
  rcases hT.adj_or_adj hu_ne with h12 | h21
  · exact ⟨u₁, u₂, hu_ne, hzP u₁ hu₁, hzP u₂ hu₂, h12⟩
  · exact ⟨u₂, u₁, hu_ne.symm, hzP u₂ hu₂, hzP u₁ hu₁, h21⟩

private lemma no_three_compl_pigeonhole [Fintype V] {T : Digraph V} (hT : T.IsTournament)
    {x : ℕ → V} {r : ℕ} (hr : 3 ≤ r) (hinj : Set.InjOn x (Set.Icc 0 r))
    (hadj : ∀ i < r, T.Adj (x i) (x (i + 1)))
    (hno : ¬ T.HasDirectedPathOfLength (x 0) (x r) (r + 1)) {A : Finset V} (hA_card : #A = 3)
    (hzP : ∀ z ∈ A, ∀ i ≤ r, z ≠ x i)
    (hdeg : ∀ z ∈ A, T.inDegree z ≤ r ∧ T.outDegree z ≤ r)
    (h02 : T.Adj (x 0) (x 2)) (h1r : T.Adj (x 1) (x r)) : False := by
  classical
  obtain ⟨a, b, c, hab, hac, hbc, hA⟩ := Finset.card_eq_three.mp hA_card
  have hcover : ∀ z ∈ A, ¬ T.Adj (x (r - 1)) z ∨ ¬ T.Adj z (x 1) := fun z hz ↦ by
    by_contra hboth
    push Not at hboth
    exact hno (hasPath_blocks_5 (hzP z hz) hinj hadj
      (c₀ := 0) (a₁ := 2) (c₁ := r - 1) (a₂ := 1) (c₂ := 1) (a₃ := r) (by omega)
      h02 hboth.1 hboth.2 h1r)
  have h₁ : ∀ z ∈ A, ¬ T.Adj (x (r - 1)) z → ∀ w ∈ A, w ≠ z → T.Adj w z :=
    fun z hz hzr w hw hwz ↦ by
      have hall := z_adj_le_of_no_ext hT hinj hadj hno (hzP z hz) (by omega)
        ((hT.adj_iff_not_adj (hzP z hz (r - 1) (by omega))).mpr hzr)
      exact adj_of_path_slice_out hT hinj (a := 0) (b := r - 1) (by omega)
        (by have := (hdeg z hz).2; omega) (fun i _ hi ↦ hall i hi) hwz
        (fun i _ hi ↦ hzP w hw i (by omega))
  have h₂ : ∀ z ∈ A, ¬ T.Adj z (x 1) → ∀ w ∈ A, w ≠ z → T.Adj z w :=
    fun z hz hz1 w hw hwz ↦ by
      have hall := adj_z_ge_of_no_ext hT hinj hadj hno (hzP z hz)
        ((hT.adj_iff_not_adj (hzP z hz 1 (by omega)).symm).mpr hz1)
      exact adj_of_path_slice_in hT hinj (a := 1) (b := r) le_rfl
        (by have := (hdeg z hz).1; omega) (fun i hi₁ hi₂ ↦ hall i hi₁ hi₂) hwz.symm
        (fun i _ hi₂ ↦ hzP w hw i hi₂)
  have ha : a ∈ A := hA ▸ by simp
  have hb : b ∈ A := hA ▸ by simp
  have hc : c ∈ A := hA ▸ by simp
  rcases hcover a ha with ha1 | ha2 <;> rcases hcover b hb with hb1 | hb2
  · exact hT.isOriented.not_adj_symm (h₁ a ha ha1 b hb hab.symm) (h₁ b hb hb1 a ha hab)
  · rcases hcover c hc with hc1 | hc2
    · exact hT.isOriented.not_adj_symm (h₁ a ha ha1 c hc hac.symm) (h₁ c hc hc1 a ha hac)
    · exact hT.isOriented.not_adj_symm (h₂ b hb hb2 c hc hbc.symm) (h₂ c hc hc2 b hb hbc)
  · rcases hcover c hc with hc1 | hc2
    · exact hT.isOriented.not_adj_symm (h₁ b hb hb1 c hc hbc.symm) (h₁ c hc hc1 b hb hbc)
    · exact hT.isOriented.not_adj_symm (h₂ a ha ha2 c hc hac.symm) (h₂ c hc hc2 a ha hac)
  · exact hT.isOriented.not_adj_symm (h₂ a ha ha2 b hb hab.symm) (h₂ b hb hb2 a ha hab)

end SmallOrderHelpers

/-! ### Section 2: Regular Tournaments of Order at Most `5` -/

section OrderLeFive
variable {V : Type*}

/-- Every directed arc `(u, v)` of a regular tournament lies on a directed `3`-cycle. -/
theorem hasDirectedCycleOfArc_three [Fintype V] {T : Digraph V}
    (hreg : T.IsRegularTournament) {u v : V} (huv : T.Adj u v) :
    T.HasDirectedCycleOfArc u v 3 := by
  obtain ⟨w, hwu, hwv, hvw, hwu_adj⟩ := hreg.exists_three_cycle_arc huv
  have hne : u ≠ v := hreg.isTournament.isLoopless.ne_of_adj huv
  rw [hasDirectedCycleOfArc_iff_adj_and_hasDirectedPathOfLength (by decide : 2 ≤ 3)]
  exact ⟨huv, ⟨[v, w, u], ⟨⟨by simp, by simp [hwv.symm, hne.symm, hwu],
    by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact ⟨hvw, hwu_adj⟩⟩,
    rfl, rfl⟩, rfl⟩⟩

/-- Every regular tournament of order at most `5` is arc pancyclic. -/
theorem isArcPancyclic_of_card_le_five [Fintype V] {T : Digraph V}
    (hreg : T.IsRegularTournament) (hcard : Fintype.card V ≤ 5) :
    T.IsArcPancyclic := by
  classical
  intro u v huv k hk3 hkcard
  rcases Nat.eq_or_lt_of_le hk3 with rfl | hk4
  · exact hasDirectedCycleOfArc_three hreg huv
  have hT := hreg.isTournament
  have hne : u ≠ v := hT.isLoopless.ne_of_adj huv
  have : Nonempty V := ⟨u⟩
  obtain ⟨n, hn_card, hdeg⟩ := hreg.exists_card_eq_two_mul_add_one
  have hcard5 : Fintype.card V = 5 := by omega
  have hdeg2 : ∀ w : V, T.inDegree w = 2 ∧ T.outDegree w = 2 := fun w ↦ by
    have hw := hdeg w; omega
  let A : Finset V := Finset.univ \ {u, v}
  have hA_card : #A = 3 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Finset.card_pair hne, hcard5]
  have hv_out_eq : outNeighborFinset T v A = outNeighborFinset T v Finset.univ := by
    ext w
    simp only [A, mem_outNeighborFinset, mem_sdiff, mem_univ, mem_insert, mem_singleton, true_and,
      not_or]
    refine ⟨fun h ↦ h.2, fun hvw ↦ ⟨⟨?_, (hT.isLoopless.ne_of_adj hvw).symm⟩, hvw⟩⟩
    exact fun hwu ↦ hT.isOriented.not_adj_symm huv (hwu ▸ hvw)
  have hvA_card : #(outNeighborFinset T v A) = 2 := by
    rw [hv_out_eq, card_outNeighborFinset_univ T, (hdeg2 v).2]
  have hdiff_card : #(A \ outNeighborFinset T v A) = 1 := by
    rw [Finset.card_sdiff_of_subset (outNeighborFinset_subset T v A), hA_card, hvA_card]
  obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hdiff_card
  obtain ⟨hcA, hc_not_out⟩ := Finset.mem_sdiff.mp (hc_eq ▸ Finset.mem_singleton_self c)
  obtain ⟨a₀, b₀, hab₀_ne, hab₀_eq⟩ := Finset.card_eq_two.mp hvA_card
  have hex_ab : ∃ a b : V, a ≠ b ∧ a ∈ outNeighborFinset T v A ∧ b ∈ outNeighborFinset T v A ∧
      T.Adj a b := by
    have ha₀ : a₀ ∈ outNeighborFinset T v A := hab₀_eq ▸ by simp
    have hb₀ : b₀ ∈ outNeighborFinset T v A := hab₀_eq ▸ by simp
    rcases hT.adj_or_adj hab₀_ne with hab | hba
    · exact ⟨a₀, b₀, hab₀_ne, ha₀, hb₀, hab⟩
    · exact ⟨b₀, a₀, hab₀_ne.symm, hb₀, ha₀, hba⟩
  obtain ⟨a, b, hab_ne, ha_mem, hb_mem, hab⟩ := hex_ab
  obtain ⟨haA, hva⟩ := mem_outNeighborFinset.mp ha_mem
  obtain ⟨hbA, hvb⟩ := mem_outNeighborFinset.mp hb_mem
  have hA_ne : ∀ {w : V}, w ∈ A → w ≠ u ∧ w ≠ v := fun hw ↦ by
    simpa only [A, mem_sdiff, mem_univ, mem_insert, mem_singleton, true_and, not_or] using hw
  obtain ⟨hau, hav⟩ := hA_ne haA
  obtain ⟨hbu, hbv⟩ := hA_ne hbA
  obtain ⟨hcu, hcv_ne⟩ := hA_ne hcA
  have hac_ne : a ≠ c := fun h ↦ hc_not_out (h ▸ ha_mem)
  have hbc_ne : b ≠ c := fun h ↦ hc_not_out (h ▸ hb_mem)
  have hcv : T.Adj c v := (hT.adj_iff_not_adj hcv_ne).mpr fun hvc ↦
    hc_not_out (mem_outNeighborFinset.mpr ⟨hcA, hvc⟩)
  rw [hasDirectedCycleOfArc_iff_adj_and_hasDirectedPathOfLength (by omega : 2 ≤ k)]
  refine ⟨huv, ?_⟩
  have hk_cases : k - 1 = 3 ∨ k - 1 = 4 := by omega
  rcases hT.adj_or_adj hcu.symm with huc | hcu_adj
  · have hau_adj : T.Adj a u :=
      adj_of_outDegree_le_two hT (by rw [(hdeg2 u).2]) hcv_ne.symm huv huc hau hav hac_ne
    have hbu_adj : T.Adj b u :=
      adj_of_outDegree_le_two hT (by rw [(hdeg2 u).2]) hcv_ne.symm huv huc hbu hbv hbc_ne
    rcases hk_cases with h3 | h4
    · rw [h3]; exact hasPath3 hav.symm hbv.symm hne.symm hab_ne hau hbu hva hab hbu_adj
    · rw [h4]
      rcases hT.adj_or_adj hac_ne.symm with hca | hac_adj
      · have hbc_adj : T.Adj b c :=
          adj_of_outDegree_le_two hT (by rw [(hdeg2 c).2]) hav.symm hcv hca hbc_ne hbv hab_ne.symm
        exact hasPath4 hbv.symm hcv_ne.symm hav.symm hne.symm hbc_ne hab_ne.symm hbu
          hac_ne.symm hcu hau hvb hbc_adj hca hau_adj
      · have hcb_adj : T.Adj c b :=
          adj_of_inDegree_le_two hT (by rw [(hdeg2 c).1]) hau.symm huc hac_adj hbc_ne.symm hbu
            hab_ne.symm
        exact hasPath4 hav.symm hcv_ne.symm hbv.symm hne.symm hac_ne hab_ne hau
          hbc_ne.symm hcu hbu hva hac_adj hcb_adj hbu_adj
  · have hbc_adj : T.Adj b c :=
      adj_of_outDegree_le_two hT (by rw [(hdeg2 c).2]) hne.symm hcv hcu_adj hbc_ne hbv hbu
    have hua_adj : T.Adj u a := by
      refine (hT.adj_iff_not_adj hau.symm).mpr fun hau_in ↦ ?_
      have hub : T.Adj u b :=
        adj_of_inDegree_le_two hT (by rw [(hdeg2 u).1]) hac_ne hau_in hcu_adj hbu.symm hab_ne.symm
          hbc_ne
      exact hT.isOriented.not_adj_symm hub
        (adj_of_inDegree_le_two hT (by rw [(hdeg2 b).1]) hav.symm hvb hab hbu hne hau.symm)
    have hbu_adj : T.Adj b u :=
      adj_of_outDegree_le_two hT (by rw [(hdeg2 u).2]) hav.symm huv hua_adj hbu hbv hab_ne.symm
    rcases hk_cases with h3 | h4
    · rw [h3]; exact hasPath3 hav.symm hbv.symm hne.symm hab_ne hau hbu hva hab hbu_adj
    · rw [h4]
      exact hasPath4 hav.symm hbv.symm hcv_ne.symm hne.symm hab_ne hac_ne hau
        hbc_ne hbu hcu hva hab hbc_adj hcu_adj

end OrderLeFive

/-! ### Section 3: Regular Tournaments of Order `7` -/

section OrderSeven
variable {V : Type*}

private lemma no_regular_seven_ext_three [Fintype V] {T : Digraph V} (hT : T.IsTournament)
    (hcard : Fintype.card V = 7) (hdeg : ∀ w : V, T.inDegree w = 3 ∧ T.outDegree w = 3)
    {x : ℕ → V} (hinj : Set.InjOn x (Set.Icc 0 3)) (hadj : ∀ i < 3, T.Adj (x i) (x (i + 1)))
    (hno : ¬ T.HasDirectedPathOfLength (x 0) (x 3) 4) : False := by
  obtain ⟨A, hA_card0, hzP, hxA⟩ := exists_compl_finset_of_path hinj
  have hA_card : #A = 3 := by omega
  have hA_x0 : ∀ z ∈ A, T.Adj z (x 0) := fun z hz ↦
    adj_z_xk_of_inDegree_le hT hinj hadj hno (hzP z hz) (by omega) (by rw [(hdeg z).1])
  have hx3_A : ∀ z ∈ A, T.Adj (x 3) z := fun z hz ↦
    adj_xk_z_of_outDegree_le hT hinj hadj hno (hzP z hz) le_rfl (by rw [(hdeg z).2])
  exact no_three_compl_pigeonhole hT le_rfl hinj hadj hno hA_card hzP
    (fun z _ ↦ ⟨(hdeg z).1.le, (hdeg z).2.le⟩)
    (adj_of_inDegree_le_card hT (S := A) (by rw [(hdeg (x 0)).1, hA_card]) hA_x0
      (ne_of_injOn_Icc hinj (by omega) (by omega) (by decide)) (hxA 2 (by omega)))
    (adj_of_outDegree_le_card hT (S := A) (by rw [(hdeg (x 3)).2, hA_card]) hx3_A
      (ne_of_injOn_Icc hinj (by omega) (by omega) (by decide)) (hxA 1 (by omega)))

private lemma no_regular_seven_ext_four [Fintype V] {T : Digraph V} (hT : T.IsTournament)
    (hcard : Fintype.card V = 7) (hdeg : ∀ w : V, T.inDegree w = 3 ∧ T.outDegree w = 3)
    {x : ℕ → V} (hinj : Set.InjOn x (Set.Icc 0 4)) (hadj : ∀ i < 4, T.Adj (x i) (x (i + 1)))
    (hno : ¬ T.HasDirectedPathOfLength (x 0) (x 4) 5) : False := by
  obtain ⟨z₁, z₂, hz₁₂_ne, hz₁P, hz₂P, hz₁₂⟩ := exists_adj_pair_compl_of_path hT hcard hinj
  have hx2_z₁ : T.Adj (x 2) z₁ :=
    adj_xk_z_of_adj_ext hT hinj hadj hno hz₁P hz₂P hz₁₂_ne hz₁₂ (by omega) (by rw [(hdeg z₁).2])
  have hz₁_in := adj_z_ge_of_no_ext hT hinj hadj hno hz₁P hx2_z₁
  have hz₁_x1 : T.Adj z₁ (x 1) :=
    adj_of_path_slice_in hT hinj (a := 2) (b := 4) le_rfl (by rw [(hdeg z₁).1])
      (fun i hi₁ hi₂ ↦ hz₁_in i hi₁ hi₂) (hz₁P 1 (by omega))
      (fun i hi₁ hi₂ ↦ ne_of_injOn_Icc hinj (by omega) hi₂ (by omega))
  have hz₂_x2 : T.Adj z₂ (x 2) :=
    adj_z_xk_of_adj_ext hT hinj hadj hno hz₁P hz₂P hz₁₂_ne hz₁₂ (by omega) (by rw [(hdeg z₂).1])
  have hz₂_out := z_adj_le_of_no_ext hT hinj hadj hno hz₂P (by omega) hz₂_x2
  have hx3_z₂ : T.Adj (x 3) z₂ :=
    adj_of_path_slice_out hT hinj (a := 0) (b := 2) (by omega) (by rw [(hdeg z₂).2])
      (fun i _ hi ↦ hz₂_out i hi) (hz₂P 3 (by omega)).symm
      (fun i _ hi ↦ ne_of_injOn_Icc hinj (by omega) (by omega) (by omega))
  have h14 : T.Adj (x 1) (x 4) :=
    adj_of_inDegree_le_three hT (by rw [(hdeg (x 1)).1])
      hz₁₂_ne (hz₁P 0 (by omega)) (hz₂P 0 (by omega)) hz₁_x1 (hz₂_out 1 (by omega))
      (hadj 0 (by omega)) (ne_of_injOn_Icc hinj (by omega) le_rfl (by decide))
      (hz₁P 4 le_rfl).symm (hz₂P 4 le_rfl).symm
      (ne_of_injOn_Icc hinj le_rfl (by omega) (by decide))
  have h03 : T.Adj (x 0) (x 3) :=
    adj_of_outDegree_le_three hT (by rw [(hdeg (x 3)).2])
      hz₁₂_ne (hz₁P 4 le_rfl) (hz₂P 4 le_rfl) (hz₁_in 3 (by omega) (by omega)) hx3_z₂
      (hadj 3 (by omega)) (ne_of_injOn_Icc hinj (by omega) (by omega) (by decide))
      (hz₁P 0 (by omega)).symm (hz₂P 0 (by omega)).symm
      (ne_of_injOn_Icc hinj (by omega) le_rfl (by decide))
  exact hno (hasPath_two_ext hz₁P hz₂P hz₁₂_ne hinj hadj
    (a₁ := 3) (c₁ := 3) (a₂ := 1) (c₂ := 1) (by omega)
    h03 (hz₁_in 3 (by omega) (by omega)) hz₁₂ (hz₂_out 1 (by omega)) h14)

private lemma no_regular_seven_ext_five [Fintype V] {T : Digraph V} (hT : T.IsTournament)
    (hcard : Fintype.card V = 7) (hdeg : ∀ w : V, T.inDegree w = 3 ∧ T.outDegree w = 3)
    {x : ℕ → V} (hinj : Set.InjOn x (Set.Icc 0 5)) (hadj : ∀ i < 5, T.Adj (x i) (x (i + 1)))
    (hno : ¬ T.HasDirectedPathOfLength (x 0) (x 5) 6) : False := by
  obtain ⟨z, hzP⟩ := exists_unique_compl_of_path hcard hinj
  have hx3_z : T.Adj (x 3) z :=
    adj_xk_z_of_outDegree_le hT hinj hadj hno hzP (by omega) (by rw [(hdeg z).2])
  have hz_in := adj_z_ge_of_no_ext hT hinj hadj hno hzP hx3_z
  have hz_x2 : T.Adj z (x 2) :=
    adj_z_xk_of_inDegree_le hT hinj hadj hno hzP (by omega) (by rw [(hdeg z).1])
  have hz_out := z_adj_le_of_no_ext hT hinj hadj hno hzP (by omega) hz_x2
  have h03_of_31 : T.Adj (x 3) (x 1) → T.Adj (x 0) (x 3) := fun h31 ↦
    adj_of_outDegree_le_three hT (by rw [(hdeg (x 3)).2])
      (hzP 4 (by omega)) (hzP 1 (by omega)) (ne_of_injOn_Icc hinj (by omega) (by omega) (by decide))
      hx3_z (hadj 3 (by omega)) h31 (ne_of_injOn_Icc hinj (by omega) (by omega) (by decide))
      (hzP 0 (by omega)).symm (ne_of_injOn_Icc hinj (by omega) (by omega) (by decide))
      (ne_of_injOn_Icc hinj (by omega) (by omega) (by decide))
  have h42 : T.Adj (x 4) (x 2) := by
    refine (hT.adj_iff_not_adj (ne_of_injOn_Icc hinj (by omega) (by omega) (by decide))).mpr
      fun h24 ↦ ?_
    have h31 : T.Adj (x 3) (x 1) :=
      (hT.adj_iff_not_adj (ne_of_injOn_Icc hinj (by omega) (by omega) (by decide))).mpr fun h13 ↦
        hno (hasPath_blocks_5 hzP hinj hadj
          (c₀ := 1) (a₁ := 3) (c₁ := 3) (a₂ := 2) (c₂ := 2) (a₃ := 4) (by omega)
          h13 hx3_z hz_x2 h24)
    exact hno (hasPath_blocks_5 hzP hinj hadj
      (c₀ := 0) (a₁ := 3) (c₁ := 3) (a₂ := 1) (c₂ := 2) (a₃ := 4) (by omega)
      (h03_of_31 h31) hx3_z (hz_out 1 (by omega)) h24)
  have h25 : T.Adj (x 2) (x 5) :=
    adj_of_inDegree_le_three hT (by rw [(hdeg (x 2)).1])
      (hzP 1 (by omega)) (hzP 4 (by omega)) (ne_of_injOn_Icc hinj (by omega) (by omega) (by decide))
      hz_x2 (hadj 1 (by omega)) h42 (ne_of_injOn_Icc hinj (by omega) le_rfl (by decide))
      (hzP 5 le_rfl).symm (ne_of_injOn_Icc hinj le_rfl (by omega) (by decide))
      (ne_of_injOn_Icc hinj le_rfl (by omega) (by decide))
  have h31 : T.Adj (x 3) (x 1) :=
    (hT.adj_iff_not_adj (ne_of_injOn_Icc hinj (by omega) (by omega) (by decide))).mpr fun h13 ↦
      hno (hasPath_blocks_5 hzP hinj hadj
        (c₀ := 1) (a₁ := 3) (c₁ := 4) (a₂ := 2) (c₂ := 2) (a₃ := 5) (by omega)
        h13 (hz_in 4 (by omega) (by omega)) hz_x2 h25)
  exact hno (hasPath_blocks_5 hzP hinj hadj
    (c₀ := 0) (a₁ := 3) (c₁ := 4) (a₂ := 1) (c₂ := 2) (a₃ := 5) (by omega)
    (h03_of_31 h31) (hz_in 4 (by omega) (by omega)) (hz_out 1 (by omega)) h25)

/-- Every regular tournament of order `7` is strongly panconnected. -/
theorem isStronglyPanconnected_of_card_eq_seven [Fintype V] {T : Digraph V}
    (hreg : T.IsRegularTournament) (hcard : Fintype.card V = 7) :
    T.IsStronglyPanconnected := by
  rw [isStronglyPanconnected_iff]
  refine isDStronglyPanconnected_of_extend (fun u v hne _ ↦ ?_) (fun u v _ r hr3 hr_up hpath ↦ ?_)
  · rcases lemma_3_2_i hreg (n := 3) (by omega) le_rfl (S := ∅) (by simp) hne
        (Finset.notMem_empty u) (Finset.notMem_empty v) with hp | hG
    · exact hp.map_subtypeVal
    · rw [isFamilyGTournament_iff] at hG
      obtain ⟨k, _, _, _, _, _, _, _, hpart⟩ := hG
      have hk := hpart.one_le_k
      have hc := hpart.card_eq
      rw [hcard] at hc; omega
  · by_contra hno
    have : Nonempty V := ⟨u⟩
    obtain ⟨n, hn_card, hdeg_n⟩ := hreg.exists_card_eq_two_mul_add_one
    have hdeg : ∀ w : V, T.inDegree w = 3 ∧ T.outDegree w = 3 := fun w ↦ by
      have hw := hdeg_n w; omega
    obtain ⟨x, rfl, rfl, hinj, hadj⟩ := hasDirectedPathOfLength_iff_indexed.mp hpath
    have hr_cases : r = 3 ∨ r = 4 ∨ r = 5 := by omega
    rcases hr_cases with rfl | rfl | rfl
    · exact no_regular_seven_ext_three hreg.isTournament hcard hdeg hinj hadj hno
    · exact no_regular_seven_ext_four hreg.isTournament hcard hdeg hinj hadj hno
    · exact no_regular_seven_ext_five hreg.isTournament hcard hdeg hinj hadj hno

end OrderSeven

/-! ### Section 4: Arc `4`-Cycles in `IsFamilyGMinusS` and Super-Tournament `3`-Paths -/

section FamilyGMinusSFourCycle
variable {V : Type*}

private lemma hasDirectedPathOfLength_three_of_regular_sum_super [Fintype V] {m n : ℕ}
    {H : Digraph V} {G : Digraph (V ⊕ Fin m)} (hreg : G.IsRegularTournament)
    (hcard : Fintype.card (V ⊕ Fin m) = 2 * n + 1) (hm : 1 ≤ m) (hmn : 3 * m + 1 ≤ n)
    (hadj : ∀ a b : V, G.Adj (.inl a) (.inl b) ↔ H.Adj a b) {u v : V} (huv : H.Adj u v) :
    H.HasDirectedPathOfLength v u 3 := by
  let S : Finset (V ⊕ Fin m) := Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩
  have hS_card : #S = m := by simp [S]
  have hG_uv : G.Adj (.inl u) (.inl v) := (hadj u v).mpr huv
  have hne : (.inl v : V ⊕ Fin m) ≠ .inl u :=
    (hreg.isTournament.isLoopless.ne_of_adj hG_uv).symm
  have hvS : (.inl v : V ⊕ Fin m) ∉ S := by simp [S]
  have huS : (.inl u : V ⊕ Fin m) ∉ S := by simp [S]
  rcases exists_hasDirectedPathOfLength_three_or_isFamilyGPartition hreg hcard (by omega)
      (hS_card.symm ▸ hmn) hne hvS huS with hpathG | ⟨z', A', B', C', hpart'⟩
  · obtain ⟨f, hf0, hf3, hfS, hfinj, hfadj⟩ :=
      (hasDirectedPathOfLength_induce_compl_iff hvS huS).mp hpathG
    let g : ℕ → V := fun i ↦ match f i with | .inl w => w | .inr _ => v
    have hfg : ∀ i ≤ 3, f i = .inl (g i) := fun i hi ↦ by
      cases hfi : f i with
      | inl w => simp [g, hfi]
      | inr j => exact absurd (hfi ▸ (by simp [S] : Sum.inr j ∈ S)) (hfS i hi)
    refine hasDirectedPathOfLength_iff_indexed.mpr
      ⟨g, Sum.inl.inj ((hfg 0 (by omega)).symm.trans hf0),
        Sum.inl.inj ((hfg 3 le_rfl).symm.trans hf3), fun i hi j hj heq ↦ ?_, fun i hi ↦ ?_⟩
    · exact hfinj hi hj (by rw [hfg i hi.2, hfg j hj.2, heq])
    · have hadjG := hfadj i hi
      rw [hfg i (by omega), hfg (i + 1) (by omega)] at hadjG
      exact (hadj (g i) (g (i + 1))).mp hadjG
  · exact absurd hpart'.x_adj_y (hreg.isTournament.isOriented.not_adj_symm hG_uv)

/-- Every digraph belonging to `IsFamilyGMinusS` is a tournament. -/
theorem IsFamilyGMinusS.isTournament [Fintype V] {H : Digraph V} (hH : IsFamilyGMinusS H) :
    H.IsTournament := by
  rw [isFamilyGMinusS_iff] at hH
  obtain ⟨_, G, _, _, _, _, _, _, hpart, hadj⟩ := hH
  have hGT := hpart.isRegularTournament.isTournament
  rw [isTournament_iff_isLoopless_and_forall_ne, isLoopless_iff]
  refine ⟨fun u hu ↦ hGT.isLoopless.not_adj_self (.inl u) ((hadj u u).mpr hu), fun u v hne ↦ ?_⟩
  rw [← hadj u v, ← hadj v u]
  exact hGT.adj_iff_not_adj (Sum.inl_injective.ne hne)

/-- Every arc `(u, v)` of a tournament `H` in `IsFamilyGMinusS` belongs to a directed `4`-cycle. -/
theorem IsFamilyGMinusS.hasDirectedCycleOfArc_four [Fintype V] {H : Digraph V}
    (hH : IsFamilyGMinusS H) {u v : V} (huv : H.Adj u v) :
    H.HasDirectedCycleOfArc u v 4 := by
  rw [isFamilyGMinusS_iff] at hH
  obtain ⟨k, G, _, _, _, _, _, _, hpart, hadj⟩ := hH
  rw [hasDirectedCycleOfArc_iff_adj_and_hasDirectedPathOfLength (by decide : 2 ≤ 4)]
  refine ⟨huv, hasDirectedPathOfLength_three_of_regular_sum_super (n := 3 * k + 1)
    hpart.isRegularTournament ?_ hpart.one_le_k le_rfl hadj huv⟩
  rw [hpart.card_eq]; omega

/-- Every `4`-strongly panconnected digraph in `IsFamilyGMinusS` is `4`-arc pancyclic. -/
theorem IsFamilyGMinusS.isDArcPancyclic_four_of_isDStronglyPanconnected_four [Fintype V]
    {H : Digraph V} (hH : IsFamilyGMinusS H) (hpan : H.IsDStronglyPanconnected 4) :
    H.IsDArcPancyclic 4 := by
  intro u v huv k hk4 hkcard
  rcases Nat.eq_or_lt_of_le hk4 with rfl | hk5
  · exact hH.hasDirectedCycleOfArc_four huv
  · exact (hH.isTournament.isLoopless.isDArcPancyclic_succ_of_isDStronglyPanconnected
      (by decide : 2 ≤ 4) hpan) huv k hk5 hkcard

end FamilyGMinusSFourCycle

/-! ### Section 5: Almost Regular Tournaments of Order `8` -/

section AlmostRegularEight
variable {V : Type*}

private lemma no_almost_regular_eight_ext_three [Fintype V] {T : Digraph V} (hT : T.IsTournament)
    (hcard : Fintype.card V = 8) (hdeg : ∀ w : V, T.inDegree w ≤ 4 ∧ T.outDegree w ≤ 4)
    {x : ℕ → V} (hinj : Set.InjOn x (Set.Icc 0 3)) (hadj : ∀ i < 3, T.Adj (x i) (x (i + 1)))
    (hclose : T.Adj (x 3) (x 0)) (hno : ¬ T.HasDirectedPathOfLength (x 0) (x 3) 4) : False := by
  classical
  obtain ⟨A, hA_card0, hzP, hxA⟩ := exists_compl_finset_of_path hinj
  have hA_card : #A = 4 := by omega
  have hsrc_dom : ∀ s ∈ A, T.Adj (x 0) s → ∀ w ∈ A, w ≠ s → T.Adj s w := fun s hs h0s w hw hws ↦ by
    have hall := adj_z_ge_of_no_ext hT hinj hadj hno (hzP s hs) h0s
    exact adj_of_path_slice_in hT hinj (a := 0) (b := 3) le_rfl (hdeg s).1
      (fun i _ hi ↦ hall i (Nat.zero_le i) hi) hws.symm (fun i _ hi ↦ hzP w hw i hi)
  have hsnk_dom : ∀ t ∈ A, T.Adj t (x 3) → ∀ w ∈ A, w ≠ t → T.Adj w t := fun t ht ht3 w hw hwt ↦ by
    have hall := z_adj_le_of_no_ext hT hinj hadj hno (hzP t ht) le_rfl ht3
    exact adj_of_path_slice_out hT hinj (a := 0) (b := 3) le_rfl (hdeg t).2
      (fun i _ hi ↦ hall i hi) hwt (fun i _ hi ↦ hzP w hw i hi)
  have hex_src : ∃ s₀ ∈ A, T.Adj (x 0) s₀ := by
    by_contra hnone; push Not at hnone
    exact hT.isOriented.not_adj_symm hclose
      (adj_of_inDegree_le_card hT (S := A) (by rw [hA_card]; exact (hdeg (x 0)).1)
        (fun w hw ↦ (hT.adj_iff_not_adj (hzP w hw 0 (by omega))).mpr (hnone w hw))
        (ne_of_injOn_Icc hinj (by omega) le_rfl (by decide)) (hxA 3 le_rfl))
  have hex_snk : ∃ t₀ ∈ A, T.Adj t₀ (x 3) := by
    by_contra hnone; push Not at hnone
    exact hT.isOriented.not_adj_symm hclose
      (adj_of_outDegree_le_card hT (S := A) (by rw [hA_card]; exact (hdeg (x 3)).2)
        (fun w hw ↦ (hT.adj_iff_not_adj (hzP w hw 3 le_rfl).symm).mpr (hnone w hw))
        (ne_of_injOn_Icc hinj (by omega) le_rfl (by decide)) (hxA 0 (by omega)))
  obtain ⟨s₀, hs₀A, hx0_s₀⟩ := hex_src
  obtain ⟨t₀, ht₀A, ht₀_x3⟩ := hex_snk
  have hst_ne : s₀ ≠ t₀ := fun heq ↦ hT.isOriented.not_adj_symm hx0_s₀
    (heq ▸ z_adj_le_of_no_ext hT hinj hadj hno (hzP t₀ ht₀A) le_rfl ht₀_x3 0 (by omega))
  have hrem_pos : 0 < #(A \ {s₀, t₀}) := by
    have hsub : ({s₀, t₀} : Finset V) ⊆ A := fun w hw ↦
      (Finset.mem_insert.mp hw).elim (fun h ↦ h ▸ hs₀A)
        (fun h ↦ (Finset.mem_singleton.mp h) ▸ ht₀A)
    rw [Finset.card_sdiff_of_subset hsub, hA_card, Finset.card_pair hst_ne]; omega
  obtain ⟨w, hw_mem⟩ := Finset.card_pos.mp hrem_pos
  obtain ⟨hwA, hw_not⟩ := Finset.mem_sdiff.mp hw_mem
  have hws₀ : w ≠ s₀ := fun h ↦ hw_not (by simp [h])
  have hwt₀ : w ≠ t₀ := fun h ↦ hw_not (by simp [h])
  exact hno (hasPath4
    (hzP s₀ hs₀A 0 (by omega)).symm (hzP w hwA 0 (by omega)).symm
    (hzP t₀ ht₀A 0 (by omega)).symm (ne_of_injOn_Icc hinj (by omega) le_rfl (by decide))
    hws₀.symm hst_ne (hzP s₀ hs₀A 3 le_rfl) hwt₀ (hzP w hwA 3 le_rfl) (hzP t₀ ht₀A 3 le_rfl)
    hx0_s₀ (hsrc_dom s₀ hs₀A hx0_s₀ w hwA hws₀) (hsnk_dom t₀ ht₀A ht₀_x3 w hwA hwt₀) ht₀_x3)

private lemma no_almost_regular_eight_ext_four [Fintype V] {T : Digraph V} (hT : T.IsTournament)
    (hcard : Fintype.card V = 8) (hdeg : ∀ w : V, T.inDegree w ≤ 4 ∧ T.outDegree w ≤ 4)
    {x : ℕ → V} (hinj : Set.InjOn x (Set.Icc 0 4)) (hadj : ∀ i < 4, T.Adj (x i) (x (i + 1)))
    (hclose : T.Adj (x 4) (x 0)) (hno : ¬ T.HasDirectedPathOfLength (x 0) (x 4) 5) : False := by
  classical
  obtain ⟨A, hA_card0, hzP, hxA⟩ := exists_compl_finset_of_path hinj
  have hA_card : #A = 3 := by omega
  have hA_x0 : ∀ z ∈ A, T.Adj z (x 0) := fun z hz ↦
    adj_z_xk_of_inDegree_le hT hinj hadj hno (hzP z hz) (by omega) (hdeg z).1
  have hx4_A : ∀ z ∈ A, T.Adj (x 4) z := fun z hz ↦
    adj_xk_z_of_outDegree_le hT hinj hadj hno (hzP z hz) le_rfl (hdeg z).2
  exact no_three_compl_pigeonhole hT (by omega) hinj hadj hno hA_card hzP (fun z _ ↦ hdeg z)
    (adj_of_inDegree_le_card hT (S := insert (x 4) A)
      (by rw [Finset.card_insert_of_notMem (hxA 4 le_rfl), hA_card]; exact (hdeg (x 0)).1)
      (fun w hw ↦ (Finset.mem_insert.mp hw).elim (fun h ↦ h ▸ hclose) (hA_x0 w))
      (ne_of_injOn_Icc hinj (by omega) (by omega) (by decide))
      (fun h ↦ (Finset.mem_insert.mp h).elim
        (ne_of_injOn_Icc hinj (by omega) le_rfl (by decide)) (hxA 2 (by omega))))
    (adj_of_outDegree_le_card hT (S := insert (x 0) A)
      (by rw [Finset.card_insert_of_notMem (hxA 0 (by omega)), hA_card]; exact (hdeg (x 4)).2)
      (fun w hw ↦ (Finset.mem_insert.mp hw).elim (fun h ↦ h ▸ hclose) (hx4_A w))
      (ne_of_injOn_Icc hinj (by omega) le_rfl (by decide))
      (fun h ↦ (Finset.mem_insert.mp h).elim
        (ne_of_injOn_Icc hinj (by omega) (by omega) (by decide)) (hxA 1 (by omega))))

private lemma bool_five_contra {P₂ P₃ P₄ Q₁ Q₂ Q₃ : Prop}
    (hP : (P₂ ∧ P₃) ∨ (P₂ ∧ P₄) ∨ (P₃ ∧ P₄)) (hQ : (Q₁ ∧ Q₂) ∨ (Q₁ ∧ Q₃) ∨ (Q₂ ∧ Q₃))
    (h21 : ¬ (P₂ ∧ Q₁)) (h31 : ¬ (P₃ ∧ Q₁)) (h32 : ¬ (P₃ ∧ Q₂))
    (h42 : ¬ (P₄ ∧ Q₂)) (h43 : ¬ (P₄ ∧ Q₃)) : False := by
  tauto

private lemma no_almost_regular_eight_ext_five [Fintype V] {T : Digraph V} (hT : T.IsTournament)
    (hcard : Fintype.card V = 8) (hdeg : ∀ w : V, T.inDegree w ≤ 4 ∧ T.outDegree w ≤ 4)
    {x : ℕ → V} (hinj : Set.InjOn x (Set.Icc 0 5)) (hadj : ∀ i < 5, T.Adj (x i) (x (i + 1)))
    (hclose : T.Adj (x 5) (x 0)) (hno : ¬ T.HasDirectedPathOfLength (x 0) (x 5) 6) : False := by
  obtain ⟨z₁, z₂, hz₁₂_ne, hz₁P, hz₂P, hz₁₂⟩ := exists_adj_pair_compl_of_path hT hcard hinj
  have hz₁_x0 := adj_z_xk_of_inDegree_le (k := 0) hT hinj hadj hno hz₁P (by omega)
    ((hdeg z₁).1.trans (by decide))
  have hz₂_x0 := adj_z_xk_of_inDegree_le (k := 0) hT hinj hadj hno hz₂P (by omega)
    ((hdeg z₂).1.trans (by decide))
  have hx5_z₁ := adj_xk_z_of_outDegree_le hT hinj hadj hno hz₁P le_rfl
    ((hdeg z₁).2.trans (by decide))
  have hx5_z₂ := adj_xk_z_of_outDegree_le hT hinj hadj hno hz₂P le_rfl
    ((hdeg z₂).2.trans (by decide))
  have hx3_z₁ := adj_xk_z_of_adj_ext (k := 3) hT hinj hadj hno hz₁P hz₂P hz₁₂_ne hz₁₂
    (by omega) (hdeg z₁).2
  have hz₁_in := adj_z_ge_of_no_ext hT hinj hadj hno hz₁P hx3_z₁
  have hz₁_x1 : T.Adj z₁ (x 1) := by
    rcases hT.adj_or_adj (hz₁P 2 (by omega)) with hz₁_2 | hx2_z₁
    · exact z_adj_le_of_no_ext hT hinj hadj hno hz₁P (by omega) hz₁_2 1 (by omega)
    · have hall := adj_z_ge_of_no_ext hT hinj hadj hno hz₁P hx2_z₁
      exact adj_of_path_slice_in hT hinj (a := 2) (b := 5) le_rfl (hdeg z₁).1
        (fun i hi₁ hi₂ ↦ hall i hi₁ hi₂) (hz₁P 1 (by omega))
        (fun i hi₁ hi₂ ↦ ne_of_injOn_Icc hinj (by omega) hi₂ (by omega))
  have hz₂_x2 := adj_z_xk_of_adj_ext (k := 2) hT hinj hadj hno hz₁P hz₂P hz₁₂_ne hz₁₂
    (by omega) (hdeg z₂).1
  have hz₂_out := z_adj_le_of_no_ext hT hinj hadj hno hz₂P (by omega) hz₂_x2
  have hx4_z₂ : T.Adj (x 4) z₂ := by
    rcases hT.adj_or_adj (hz₂P 3 (by omega)) with hz₂_3 | hx3_z₂
    · have hall := z_adj_le_of_no_ext hT hinj hadj hno hz₂P (by omega) hz₂_3
      exact adj_of_path_slice_out hT hinj (a := 0) (b := 3) (by omega) (hdeg z₂).2
        (fun i _ hi ↦ hall i hi) (hz₂P 4 (by omega)).symm
        (fun i _ hi ↦ ne_of_injOn_Icc hinj (by omega) (by omega) (by omega))
    · exact adj_z_ge_of_no_ext hT hinj hadj hno hz₂P hx3_z₂ 4 (by omega) (by omega)
  have hP_two : (T.Adj (x 0) (x 2) ∧ T.Adj (x 0) (x 3)) ∨
      (T.Adj (x 0) (x 2) ∧ T.Adj (x 0) (x 4)) ∨ (T.Adj (x 0) (x 3) ∧ T.Adj (x 0) (x 4)) := by
    rcases hT.adj_or_adj (ne_of_injOn_Icc hinj (by omega) (by omega) (by decide) : x 0 ≠ x 2) with
        h02 | h20
    · rcases hT.adj_or_adj (ne_of_injOn_Icc hinj (by omega) (by omega) (by decide) : x 0 ≠ x 3)
          with h03 | h30
      · exact .inl ⟨h02, h03⟩
      · exact .inr (.inl ⟨h02, adj_of_z2_path2_in hT hinj hz₁P hz₂P hz₁₂_ne
          (a := 3) (b := 5) (m := 4) (by omega) (hdeg (x 0)).1 hz₁_x0 hz₂_x0 h30 hclose⟩)
    · exact .inr (.inr
        ⟨adj_of_z2_path2_in hT hinj hz₁P hz₂P hz₁₂_ne
          (a := 2) (b := 5) (m := 3) (by omega) (hdeg (x 0)).1 hz₁_x0 hz₂_x0 h20 hclose,
         adj_of_z2_path2_in hT hinj hz₁P hz₂P hz₁₂_ne
          (a := 2) (b := 5) (m := 4) (by omega) (hdeg (x 0)).1 hz₁_x0 hz₂_x0 h20 hclose⟩)
  have hQ_two : (T.Adj (x 1) (x 5) ∧ T.Adj (x 2) (x 5)) ∨
      (T.Adj (x 1) (x 5) ∧ T.Adj (x 3) (x 5)) ∨ (T.Adj (x 2) (x 5) ∧ T.Adj (x 3) (x 5)) := by
    rcases hT.adj_or_adj (ne_of_injOn_Icc hinj (by omega) le_rfl (by decide) : x 1 ≠ x 5) with
        h15 | h51
    · rcases hT.adj_or_adj (ne_of_injOn_Icc hinj (by omega) le_rfl (by decide) : x 2 ≠ x 5) with
          h25 | h52
      · exact .inl ⟨h15, h25⟩
      · exact .inr (.inl ⟨h15, adj_of_z2_path2_out hT hinj hz₁P hz₂P hz₁₂_ne
          (a := 0) (b := 2) (m := 3) (by omega) (hdeg (x 5)).2 hx5_z₁ hx5_z₂ hclose h52⟩)
    · exact .inr (.inr
        ⟨adj_of_z2_path2_out hT hinj hz₁P hz₂P hz₁₂_ne
          (a := 0) (b := 1) (m := 2) (by omega) (hdeg (x 5)).2 hx5_z₁ hx5_z₂ hclose h51,
         adj_of_z2_path2_out hT hinj hz₁P hz₂P hz₁₂_ne
          (a := 0) (b := 1) (m := 3) (by omega) (hdeg (x 5)).2 hx5_z₁ hx5_z₂ hclose h51⟩)
  refine bool_five_contra hP_two hQ_two (fun ⟨h02, h15⟩ ↦ ?_) (fun ⟨h03, h15⟩ ↦ ?_)
    (fun ⟨h03, h25⟩ ↦ ?_) (fun ⟨h04, h25⟩ ↦ ?_) (fun ⟨h04, h35⟩ ↦ ?_)
  · exact hno (hasPath_blocks_5 hz₁P hinj hadj
      (c₀ := 0) (a₁ := 2) (c₁ := 4) (a₂ := 1) (c₂ := 1) (a₃ := 5) (by omega)
      h02 (hz₁_in 4 (by omega) (by omega)) hz₁_x1 h15)
  · exact hno (hasPath_two_ext hz₁P hz₂P hz₁₂_ne hinj hadj
      (a₁ := 3) (c₁ := 4) (a₂ := 1) (c₂ := 1) (by omega)
      h03 (hz₁_in 4 (by omega) (by omega)) hz₁₂ (hz₂_out 1 (by omega)) h15)
  · exact hno (hasPath_blocks_5 hz₁P hinj hadj
      (c₀ := 0) (a₁ := 3) (c₁ := 4) (a₂ := 1) (c₂ := 2) (a₃ := 5) (by omega)
      h03 (hz₁_in 4 (by omega) (by omega)) hz₁_x1 h25)
  · exact hno (hasPath_two_ext hz₁P hz₂P hz₁₂_ne hinj hadj
      (a₁ := 4) (c₁ := 4) (a₂ := 1) (c₂ := 2) (by omega)
      h04 (hz₁_in 4 (by omega) (by omega)) hz₁₂ (hz₂_out 1 (by omega)) h25)
  · exact hno (hasPath_blocks_5 hz₂P hinj hadj
      (c₀ := 0) (a₁ := 4) (c₁ := 4) (a₂ := 1) (c₂ := 3) (a₃ := 5) (by omega)
      h04 hx4_z₂ (hz₂_out 1 (by omega)) h35)

private lemma no_almost_regular_eight_ext_six_left [Fintype V] {T : Digraph V}
    (hT : T.IsTournament) (hdeg : ∀ w : V, T.inDegree w ≤ 4 ∧ T.outDegree w ≤ 4)
    {x : ℕ → V} (hinj : Set.InjOn x (Set.Icc 0 6)) (hadj : ∀ i < 6, T.Adj (x i) (x (i + 1)))
    (hclose : T.Adj (x 6) (x 0)) {z : V} (hzP : ∀ i ≤ 6, z ≠ x i)
    (hz_left : ∀ i ≤ 3, T.Adj z (x i)) (hz_right : ∀ i, 4 ≤ i → i ≤ 6 → T.Adj (x i) z)
    (hno : ¬ T.HasDirectedPathOfLength (x 0) (x 6) 7) : False := by
  have h2arc : ∀ {i a k : ℕ}, i ≤ 2 → i + 2 ≤ a → a ≤ k → 4 ≤ k → k ≤ 5 →
      T.Adj (x i) (x a) → T.Adj (x (k + 1)) (x (a - 1)) := by
    intro i a k hi ha₁ ha₂ hk₁ hk₂ hia
    refine (hT.adj_iff_not_adj (ne_of_injOn_Icc hinj (by omega) (by omega) (by omega))).mpr
      fun hak ↦ hno (hasPath_blocks_5 hzP hinj hadj
        (c₀ := i) (a₁ := a) (c₁ := k) (a₂ := i + 1) (c₂ := a - 1) (a₃ := k + 1) (by omega)
        hia (hz_right k hk₁ (by omega)) (hz_left (i + 1) (by omega)) hak)
  have hnoQ : ¬ ∃ Q : List V, T.IsDirectedPathFromTo Q (x 0) (x 6) ∧ Q.length = 8 ∧
      ∀ w ∈ Q, w = z ∨ ∃ i ≤ 6, w = x i := fun ⟨Q, hQ, hlen, _⟩ ↦ hno ⟨Q, hQ, hlen⟩
  have h20 : T.Adj (x 2) (x 0) := by
    refine (hT.adj_iff_not_adj (ne_of_injOn_Icc hinj (by omega) (by omega) (by decide))).mpr
      fun h02 ↦ ?_
    have h51 := h2arc (k := 4) (by omega) (by omega) (by omega) (by omega) (by omega) h02
    have h61 := h2arc (k := 5) (by omega) (by omega) (by omega) (by omega) (by omega) h02
    have h13 := adj_of_z_path3_in hT hinj hzP (a := 0) (b := 5) (c := 6) (m := 3) (by omega)
      (hdeg (x 1)).1 (hz_left 1 (by omega)) (hadj 0 (by omega)) h51 h61
    have h52 := h2arc (k := 4) (by omega) (by omega) (by omega) (by omega) (by omega) h13
    have h62 := h2arc (k := 5) (by omega) (by omega) (by omega) (by omega) (by omega) h13
    exact hT.isOriented.not_adj_symm h62
      (adj_of_z_path3_in hT hinj hzP (a := 0) (b := 1) (c := 5) (m := 6) (by omega) (hdeg (x 2)).1
        (hz_left 2 (by omega)) h02 (hadj 1 (by omega)) h52)
  have h30 : T.Adj (x 3) (x 0) := by
    refine (hT.adj_iff_not_adj (ne_of_injOn_Icc hinj (by omega) (by omega) (by decide))).mpr
      fun h03 ↦ ?_
    have h52 := h2arc (k := 4) (by omega) (by omega) (by omega) (by omega) (by omega) h03
    have h62 := h2arc (k := 5) (by omega) (by omega) (by omega) (by omega) (by omega) h03
    have h24 := adj_of_z_path3_in hT hinj hzP (a := 1) (b := 5) (c := 6) (m := 4) (by omega)
      (hdeg (x 2)).1 (hz_left 2 (by omega)) (hadj 1 (by omega)) h52 h62
    have h53 := h2arc (k := 4) (by omega) (by omega) (by omega) (by omega) (by omega) h24
    have h63 := h2arc (k := 5) (by omega) (by omega) (by omega) (by omega) (by omega) h24
    exact hT.isOriented.not_adj_symm h63
      (adj_of_z_path3_in hT hinj hzP (a := 0) (b := 2) (c := 5) (m := 6) (by omega) (hdeg (x 3)).1
        (hz_left 3 (by omega)) h03 (hadj 2 (by omega)) h53)
  have h04 := adj_of_z_path3_in hT hinj hzP (a := 2) (b := 3) (c := 6) (m := 4) (by omega)
    (hdeg (x 0)).1 (hz_left 0 (by omega)) h20 h30 hclose
  have h05 := adj_of_z_path3_in hT hinj hzP (a := 2) (b := 3) (c := 6) (m := 5) (by omega)
    (hdeg (x 0)).1 (hz_left 0 (by omega)) h20 h30 hclose
  have h63 := h2arc (k := 5) (by omega) (by omega) (by omega) (by omega) (by omega) h04
  have h64 := h2arc (k := 5) (by omega) (by omega) (by omega) (by omega) (by omega) h05
  have h62 : T.Adj (x 6) (x 2) :=
    (hT.adj_iff_not_adj (ne_of_injOn_Icc hinj le_rfl (by omega) (by decide))).mpr fun h26 ↦
      (lemma_3_3 hT hinj hadj (α := 3) ⟨by omega, by omega⟩ hzP hz_right hz_left hnoQ
        (s := 2) (t := 6) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ h26).1
        0 (by omega) 5 (by omega) (by omega) h05
  exact hT.isOriented.not_adj_symm h62
    (adj_of_z_path3_out hT hinj hzP (a := 0) (b := 3) (c := 4) (m := 2) (by omega) (hdeg (x 6)).2
      (hz_right 6 (by omega) le_rfl) hclose h63 h64)

private lemma no_almost_regular_eight_ext_six [Fintype V] {T : Digraph V} (hT : T.IsTournament)
    (hcard : Fintype.card V = 8) (hdeg : ∀ w : V, T.inDegree w ≤ 4 ∧ T.outDegree w ≤ 4)
    {x : ℕ → V} (hinj : Set.InjOn x (Set.Icc 0 6)) (hadj : ∀ i < 6, T.Adj (x i) (x (i + 1)))
    (hclose : T.Adj (x 6) (x 0)) (hno : ¬ T.HasDirectedPathOfLength (x 0) (x 6) 7) : False := by
  obtain ⟨z, hzP⟩ := exists_unique_compl_of_path hcard hinj
  have hx4_z := adj_xk_z_of_outDegree_le (k := 4) hT hinj hadj hno hzP (by omega) (hdeg z).2
  have hz_in := adj_z_ge_of_no_ext hT hinj hadj hno hzP hx4_z
  have hz_x2 := adj_z_xk_of_inDegree_le (k := 2) hT hinj hadj hno hzP (by omega) (hdeg z).1
  have hz_out := z_adj_le_of_no_ext hT hinj hadj hno hzP (by omega) hz_x2
  rcases hT.adj_or_adj (hzP 3 (by omega)) with hz3 | hx3z
  · exact no_almost_regular_eight_ext_six_left hT hdeg hinj hadj hclose hzP
      (z_adj_le_of_no_ext hT hinj hadj hno hzP (by omega) hz3)
      (fun i hi₁ hi₂ ↦ hz_in i hi₁ hi₂) hno
  · obtain ⟨hinj', hadj'⟩ := reverse_path_props hinj hadj
    have hz_in3 := adj_z_ge_of_no_ext hT hinj hadj hno hzP hx3z
    exact no_almost_regular_eight_ext_six_left (T := T.reverse) (x := fun i ↦ x (6 - i))
      (isTournament_reverse_iff.mpr hT)
      (fun w ↦ by rw [inDegree_reverse, outDegree_reverse]; exact ⟨(hdeg w).2, (hdeg w).1⟩)
      hinj' hadj' hclose (fun i hi ↦ hzP (6 - i) (by omega))
      (fun i hi ↦ hz_in3 (6 - i) (by omega) (by omega))
      (fun i hi₁ _ ↦ hz_out (6 - i) (by omega))
      (fun hp ↦ hno (hasDirectedPathOfLength_reverse.mp hp))

/-- Every almost regular tournament of order `8` is `4`-arc pancyclic. -/
theorem isDArcPancyclic_four_of_card_eq_eight [Fintype V]
    {T : Digraph V} (halm : T.IsAlmostRegularTournament) (hcard : Fintype.card V = 8) :
    T.IsDArcPancyclic 4 := by
  intro u v huv k hk4 hkcard
  have hT := halm.isTournament
  have : Nonempty V := ⟨u⟩
  obtain ⟨n, _, hn_card, hdeg_dich, _⟩ := halm.exists_card_eq_two_mul_and_degree_count
  have hdeg : ∀ w : V, T.inDegree w ≤ 4 ∧ T.outDegree w ≤ 4 := fun w ↦ by
    rcases hdeg_dich w with ⟨hi, ho⟩ | ⟨hi, ho⟩ <;> omega
  rw [hasDirectedCycleOfArc_iff_adj_and_hasDirectedPathOfLength (by omega : 2 ≤ k)]
  refine ⟨huv, forall_hasDirectedPathOfLength_of_extend (d := 3) (fun _ ↦ ?_)
    (fun r hr3 hr_up hpath ↦ ?_) (k - 1) (by omega) (by omega)⟩
  · obtain ⟨G, hGreg, hadj⟩ := hT.exists_regular_super_tournament_on_sum (m := 1)
      (le_of_eq halm.irregularity_eq) (by rw [hcard]; exact ⟨4, rfl⟩)
    exact hasDirectedPathOfLength_three_of_regular_sum_super (n := 4) hGreg
      (by rw [Fintype.card_sum, Fintype.card_fin, hcard]) le_rfl le_rfl hadj huv
  · by_contra hno
    obtain ⟨x, hx0, hxr, hinj, hadj⟩ := hasDirectedPathOfLength_iff_indexed.mp hpath
    have hclose : T.Adj (x r) (x 0) := by rwa [hxr, hx0]
    have hno' : ¬ T.HasDirectedPathOfLength (x 0) (x r) (r + 1) := by rwa [hx0, hxr]
    have hr_cases : r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 := by omega
    rcases hr_cases with rfl | rfl | rfl | rfl
    · exact no_almost_regular_eight_ext_three hT hcard hdeg hinj hadj hclose hno'
    · exact no_almost_regular_eight_ext_four hT hcard hdeg hinj hadj hclose hno'
    · exact no_almost_regular_eight_ext_five hT hcard hdeg hinj hadj hclose hno'
    · exact no_almost_regular_eight_ext_six hT hcard hdeg hinj hadj hclose hno'

end AlmostRegularEight

/-! ### Section 6: `p = 5` Errata Disproofs When Order Bound Is Omitted -/

section RemarkTwoOrderErrata

/-- Explicit `5`-vertex disproof showing that the `(p + 1) / 3 ≤ d^±(v) ≤ (2p - 4) / 3` semidegree
condition does not imply `4`-strong panconnectivity without an order lower bound, witnessed by
`Digraph.cycTournamentFinFive`. -/
theorem remark_2_first_branch_without_order_false :
    ¬ ∀ {V : Type} [Fintype V] (T : Digraph V),
      T.IsTournament →
      (∀ v : V,
        Fintype.card V + 1 ≤ 3 * T.outDegree v ∧
        3 * T.outDegree v ≤ 2 * Fintype.card V - 4 ∧
        Fintype.card V + 1 ≤ 3 * T.inDegree v ∧
        3 * T.inDegree v ≤ 2 * Fintype.card V - 4) →
      T.IsDStronglyPanconnected 4 := by
  intro h
  refine not_isDStronglyPanconnected_cycTournamentFinFive_four
    (h cycTournamentFinFive isTournament_cycTournamentFinFive fun v ↦ ?_)
  rw [Fintype.card_fin, outDegree_cycTournamentFinFive, inDegree_cycTournamentFinFive]
  decide

/-- Explicit `5`-vertex disproof showing that the `(2p - 1) / 5 ≤ d^±(v) ≤ (3p - 4) / 5` semidegree
condition does not imply `IsStronglyPanconnected ∨ IsFamilyGMinusS` without an order lower bound,
witnessed by `Digraph.cycTournamentFinFive`. -/
theorem remark_2_second_branch_repaired_family_without_order_false :
    ¬ ∀ {V : Type} [Fintype V] (T : Digraph V),
      T.IsTournament →
      (∀ v : V,
        2 * Fintype.card V - 1 ≤ 5 * T.outDegree v ∧
        5 * T.outDegree v ≤ 3 * Fintype.card V - 4 ∧
        2 * Fintype.card V - 1 ≤ 5 * T.inDegree v ∧
        5 * T.inDegree v ≤ 3 * Fintype.card V - 4) →
      (T.IsStronglyPanconnected ∨ IsFamilyGMinusS T) := by
  intro h
  have hsemi : ∀ v : Fin 5,
      2 * Fintype.card (Fin 5) - 1 ≤ 5 * cycTournamentFinFive.outDegree v ∧
      5 * cycTournamentFinFive.outDegree v ≤ 3 * Fintype.card (Fin 5) - 4 ∧
      2 * Fintype.card (Fin 5) - 1 ≤ 5 * cycTournamentFinFive.inDegree v ∧
      5 * cycTournamentFinFive.inDegree v ≤ 3 * Fintype.card (Fin 5) - 4 := fun v ↦ by
    rw [Fintype.card_fin, outDegree_cycTournamentFinFive, inDegree_cycTournamentFinFive]
    decide
  rcases h cycTournamentFinFive isTournament_cycTournamentFinFive hsemi with hpan | hG
  · exact not_isDStronglyPanconnected_cycTournamentFinFive_three hpan.isDStronglyPanconnected
  · obtain ⟨k, _, hcard, _⟩ := hG.exists_card_and_irregularity
    rw [Fintype.card_fin] at hcard; omega

end RemarkTwoOrderErrata

end Papers.arxiv_2112_08807
