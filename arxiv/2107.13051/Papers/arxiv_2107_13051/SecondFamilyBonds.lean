module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lauren Engelthaler, Isaac Hellerman, Tori
   Hudgins, "A combinatorial approach to counting primitive periodic and primitive pseudo orbits
   on circulant graphs", arXiv:2107.13051, https://arxiv.org/abs/2107.13051. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_13051.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Balanced Bond Sets and Absent-Arc-3 Characterization on $C_n^+(1, 3)$

Formalizes the shared bond-indicator identities, walk-sum trichotomy (`n`, `2n`, `3n`), walk-sum
`n` and `3n` boundary counts, and the bijective characterization of balanced bond sets with walk
sum `2n` via their absent-arc-`3` vertex sets on $C_n^+(1, 3)$ ($n > 3$) from Section 4.2 of
Engelthaler, Hellerman, and Hudgins (`arXiv:2107.13051v2`).

All proofs hold under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2107_13051.indLeft`, `Papers.arxiv_2107_13051.indRight`,
  `Papers.arxiv_2107_13051.origin_count_eq_indLeft_add_indRight`,
  `Papers.arxiv_2107_13051.origin_count_le_two_one_three`
- `Papers.arxiv_2107_13051.validBondSets`, `Papers.arxiv_2107_13051.validBondSetsWalkSum`,
  `Papers.arxiv_2107_13051.card_pseudoOrbits_onlyTwoEncounters_eq_card_validBondSets`,
  `Papers.arxiv_2107_13051.card_pseudoOrbits_noSelfIntersection_eq_card_validBondSets`
- `Papers.arxiv_2107_13051.validBondSets_walkSum_trichotomy`,
  `Papers.arxiv_2107_13051.card_validBondSets_eq_sum_walkSums`
- `Papers.arxiv_2107_13051.balanced_walkSum_two_mul_iff`,
  `Papers.arxiv_2107_13051.windowAbsentCount`,
  `Papers.arxiv_2107_13051.IsValidAbsentRightSet`,
  `Papers.arxiv_2107_13051.absentRightSet`,
  `Papers.arxiv_2107_13051.bondSetOfAbsentRight`,
  `Papers.arxiv_2107_13051.validAbsentRightSets`,
  `Papers.arxiv_2107_13051.card_validBondSetsWalkSum_two_eq_card_validAbsentRightSets`

## Source correspondence

- `arXiv:2107.13051` (`arXiv:2107.13051v2`, Section 4.2, lines 700–922):
  walk-sum decomposition and absent-arc-`3` reduction shared by self-intersection-free pseudo
  orbits (`N = 0`) and pseudo orbits with `N > 0` `2`-encounters of length zero on $C_n^+(1, 3)$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2107_13051

/-! ### 1. Bond Indicators and Balanced Bond Sets on `C_n^+(1, 3)` -/

/-- Indicator (`0` or `1`) for whether the step-`1` bond at `v` belongs to `B`. -/
def indLeft {n : ℕ} (B : Finset (Bond (Digraph.twoArcCirculant n 1 3))) (v : ZMod n) : ℕ :=
  if twoArcBondLeft v ∈ B then 1 else 0

theorem indLeft_def {n : ℕ} (B : Finset (Bond (Digraph.twoArcCirculant n 1 3))) (v : ZMod n) :
    indLeft B v = if twoArcBondLeft v ∈ B then 1 else 0 := by rfl

/-- Upper bound `indLeft B v ≤ 1` for the step-`1` bond indicator at `v`. -/
theorem indLeft_le_one {n : ℕ} (B : Finset (Bond (Digraph.twoArcCirculant n 1 3)))
    (v : ZMod n) : indLeft B v ≤ 1 := by
  rw [indLeft_def]; split_ifs <;> omega

/-- Indicator (`0` or `1`) for whether the step-`3` bond at `v` belongs to `B`. -/
def indRight {n : ℕ} (B : Finset (Bond (Digraph.twoArcCirculant n 1 3))) (v : ZMod n) : ℕ :=
  if twoArcBondRight v ∈ B then 1 else 0

theorem indRight_def {n : ℕ} (B : Finset (Bond (Digraph.twoArcCirculant n 1 3))) (v : ZMod n) :
    indRight B v = if twoArcBondRight v ∈ B then 1 else 0 := by rfl

/-- Upper bound `indRight B v ≤ 1` for the step-`3` bond indicator at `v`. -/
theorem indRight_le_one {n : ℕ} (B : Finset (Bond (Digraph.twoArcCirculant n 1 3)))
    (v : ZMod n) : indRight B v ≤ 1 := by
  rw [indRight_def]; split_ifs <;> omega

private lemma count_map_val_eq_card_filter {α β : Type*} [DecidableEq β]
    (B : Finset α) (f : α → β) (v : β) :
    (B.val.map f).count v = (B.filter (fun b ↦ f b = v)).card := by
  classical
  induction B using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    by_cases hfa : f a = v
    · rw [Finset.filter_insert, ite_eq_left_iff.mpr fun h ↦ (h hfa).elim,
        Finset.card_insert_of_notMem (by simp [ha]), ← ih, Finset.insert_val_of_notMem ha,
        Multiset.map_cons, hfa, Multiset.count_cons_self]
    · rw [Finset.filter_insert, ite_eq_right_iff.mpr fun h ↦ (hfa h).elim, ← ih,
        Finset.insert_val_of_notMem ha, Multiset.map_cons, Multiset.count_cons_of_ne (Ne.symm hfa)]

private lemma twoArcBondLeft_ne_right_any {n : ℕ} (hn : 3 < n) (u w : ZMod n) :
    twoArcBondLeft (a₁ := 1) (a₂ := 3) u ≠ twoArcBondRight (a₁ := 1) (a₂ := 3) w := by
  intro h
  have ha := congrArg Bond.arc h
  rw [twoArcBondLeft_arc (by omega), twoArcBondRight_arc hn] at ha; omega

private lemma filter_origin_eq_one_three {n : ℕ}
    (B : Finset (Bond (Digraph.twoArcCirculant n 1 3))) (v : ZMod n) :
    B.filter (fun b ↦ b.origin = v) =
      ({twoArcBondLeft v, twoArcBondRight v} : Finset _).filter (· ∈ B) := by
  ext b; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨fun ⟨hb, h⟩ ↦ ⟨h ▸ bond_eq_twoArcBondLeft_or_right b, hb⟩,
    fun h ↦ by rcases h with ⟨rfl | rfl, hb⟩ <;> exact ⟨hb, rfl⟩⟩

/-- Origin multiplicity of `v` in a bond set `B` on `C_n^+(1, 3)` (`3 < n`). -/
theorem origin_count_eq_indLeft_add_indRight {n : ℕ} (hn : 3 < n)
    (B : Finset (Bond (Digraph.twoArcCirculant n 1 3))) (v : ZMod n) :
    (B.val.map Bond.origin).count v = indLeft B v + indRight B v := by
  rw [count_map_val_eq_card_filter, filter_origin_eq_one_three]
  have hne := twoArcBondLeft_ne_twoArcBondRight (n := n) (a₁ := 1) (a₂ := 3) (by omega) hn v
  rw [Finset.filter_insert, Finset.filter_singleton, indLeft_def, indRight_def]
  split_ifs <;> simp_all

/-- Every vertex has origin multiplicity at most `2` in any bond set on `C_n^+(1, 3)` (`3 < n`). -/
theorem origin_count_le_two_one_three {n : ℕ} (hn : 3 < n)
    (B : Finset (Bond (Digraph.twoArcCirculant n 1 3))) (v : ZMod n) :
    (B.val.map Bond.origin).count v ≤ 2 := by
  rw [origin_count_eq_indLeft_add_indRight hn]
  have := indLeft_le_one B v; have := indRight_le_one B v; omega

private lemma term_count_eq_indLeft_add_indRight {n : ℕ} (hn : 3 < n)
    (B : Finset (Bond (Digraph.twoArcCirculant n 1 3))) (v : ZMod n) :
    (B.val.map Bond.term).count v = indLeft B (v - 1) + indRight B (v - 3) := by
  rw [count_map_val_eq_card_filter]
  have hf : B.filter (fun b ↦ b.term = v) =
      ({twoArcBondLeft (v - 1), twoArcBondRight (v - 3)} : Finset _).filter (· ∈ B) := by
    ext b; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hb, hterm⟩
      refine ⟨?_, hb⟩
      rcases bond_eq_twoArcBondLeft_or_right b with h1 | h2
      · left; rw [h1]; congr 1
        have ht : b.origin + 1 = v := by
          simpa [twoArcBondLeft_term] using (congrArg Bond.term h1).symm.trans hterm
        rw [← ht]; ring
      · right; rw [h2]; congr 1
        have ht : b.origin + 3 = v := by
          simpa [twoArcBondRight_term] using (congrArg Bond.term h2).symm.trans hterm
        rw [← ht]; ring
    · rintro ⟨rfl | rfl, hb⟩ <;> exact ⟨hb, by simp⟩
  rw [hf, Finset.filter_insert, Finset.filter_singleton, indLeft_def, indRight_def]
  have hne := twoArcBondLeft_ne_right_any hn (v - 1) (v - 3)
  split_ifs <;> simp_all

private lemma card_bondSet_eq_sum {n : ℕ} [NeZero n] (hn : 3 < n)
    (B : Finset (Bond (Digraph.twoArcCirculant n 1 3))) :
    B.card = ∑ v : ZMod n, (indLeft B v + indRight B v) := by
  rw [Finset.card_eq_sum_card_image Bond.origin B]; symm
  calc ∑ v : ZMod n, (indLeft B v + indRight B v)
      = ∑ v : ZMod n, (B.filter (fun b ↦ b.origin = v)).card :=
        Finset.sum_congr rfl fun v _ ↦ by
          rw [← count_map_val_eq_card_filter, origin_count_eq_indLeft_add_indRight hn]
    _ = ∑ v ∈ B.image Bond.origin, (B.filter (fun b ↦ b.origin = v)).card := by
        refine (Finset.sum_subset (Finset.subset_univ _) fun v _ hv ↦ ?_).symm
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro b hb rfl; exact hv (Finset.mem_image_of_mem _ hb)

private lemma walkSum_bondSet_eq_sum {n : ℕ} [NeZero n] (hn : 3 < n)
    (B : Finset (Bond (Digraph.twoArcCirculant n 1 3))) :
    (B.val.map Bond.arc).sum = ∑ v : ZMod n, (indLeft B v + 3 * indRight B v) := by
  have hsum_val : (B.val.map Bond.arc).sum = ∑ b ∈ B, b.arc := rfl
  rw [hsum_val, ← Finset.sum_fiberwise_of_maps_to (g := Bond.origin) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [filter_origin_eq_one_three]
  have hne := twoArcBondLeft_ne_twoArcBondRight (n := n) (a₁ := 1) (a₂ := 3) (by omega) hn v
  have ha1 : (twoArcBondLeft (n := n) (a₁ := 1) (a₂ := 3) v).arc = 1 :=
    twoArcBondLeft_arc (by omega) v
  have ha3 : (twoArcBondRight (n := n) (a₁ := 1) (a₂ := 3) v).arc = 3 :=
    twoArcBondRight_arc hn v
  rw [Finset.filter_insert, Finset.filter_singleton, indLeft_def, indRight_def]
  split_ifs with h1 h2 <;> simp [hne, ha1, ha3]

private lemma zmod_ne_zero_of_lt {n a : ℕ} (ha0 : 0 < a) (han : a < n) :
    ((a : ℕ) : ZMod n) ≠ 0 := fun h ↦ by
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt han, ZMod.val_zero] at hv; omega

private lemma passes_bondSet_eq_sum {n : ℕ} (hn : 3 < n)
    (B : Finset (Bond (Digraph.twoArcCirculant n 1 3))) (v : ZMod n) :
    B.val.countP (fun b ↦ decide ((v - b.origin).val < b.arc)) =
      indLeft B v + indRight B v + indRight B (v - 1) + indRight B (v - 2) := by
  have hcp : B.val.countP (fun b ↦ decide ((v - b.origin).val < b.arc)) =
      (B.filter (fun b ↦ (v - b.origin).val < b.arc)).card := by
    induction B using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.insert_val_of_notMem ha, Multiset.countP_cons, ih, Finset.filter_insert]
      by_cases h : (v - a.origin).val < a.arc
      · simp only [h, decide_true, ↓reduceIte]
        rw [Finset.card_insert_of_notMem (by simp [ha])]
      · simp [h]
  rw [hcp]
  let b1 := twoArcBondLeft (a₁ := 1) (a₂ := 3) v
  let b2 := twoArcBondRight (a₁ := 1) (a₂ := 3) v
  let b3 := twoArcBondRight (a₁ := 1) (a₂ := 3) (v - 1)
  let b4 := twoArcBondRight (a₁ := 1) (a₂ := 3) (v - 2)
  have hf : B.filter (fun b ↦ (v - b.origin).val < b.arc) =
      ({b1, b2, b3, b4} : Finset _).filter (· ∈ B) := by
    ext b; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    rw [bond_passes_iff_one_three hn]
    exact ⟨fun ⟨hb, hor⟩ ↦ ⟨hor, hb⟩, fun ⟨hor, hb⟩ ↦ ⟨hb, hor⟩⟩
  have h12 : b1 ≠ b2 := twoArcBondLeft_ne_right_any hn v v
  have h13 : b1 ≠ b3 := twoArcBondLeft_ne_right_any hn v (v - 1)
  have h14 : b1 ≠ b4 := twoArcBondLeft_ne_right_any hn v (v - 2)
  have h23 : b2 ≠ b3 := fun h ↦ zmod_ne_zero_of_lt (n := n) (a := 1) (by omega) (by omega) <| by
    have ho := congrArg Bond.origin h; dsimp [b2, b3] at ho
    push_cast; linear_combination ho
  have h24 : b2 ≠ b4 := fun h ↦ zmod_ne_zero_of_lt (n := n) (a := 2) (by omega) (by omega) <| by
    have ho := congrArg Bond.origin h; dsimp [b2, b4] at ho
    push_cast; linear_combination ho
  have h34 : b3 ≠ b4 := fun h ↦ zmod_ne_zero_of_lt (n := n) (a := 1) (by omega) (by omega) <| by
    have ho := congrArg Bond.origin h; dsimp [b3, b4] at ho
    push_cast; linear_combination ho
  have hcard_ins : ∀ (x : Bond (Digraph.twoArcCirculant n 1 3)) (s : Finset _), x ∉ s →
      ((insert x s).filter (· ∈ B)).card =
        (if x ∈ B then 1 else 0) + (s.filter (· ∈ B)).card := fun x s hxs ↦ by
    rw [Finset.filter_insert]; split_ifs <;> [rw [Finset.card_insert_of_notMem (by simp [hxs]),
      add_comm]; simp]
  rw [hf, hcard_ins b1 _ (by simp [h12, h13, h14]), hcard_ins b2 _ (by simp [h23, h24]),
    hcard_ins b3 _ (by simp [h34]), Finset.filter_singleton]
  have hc4 : (if b4 ∈ B then {b4} else (∅ : Finset _)).card = if b4 ∈ B then 1 else 0 := by
    split_ifs <;> simp
  rw [hc4, indLeft_def, indRight_def, indRight_def, indRight_def]
  dsimp only [b1, b2, b3, b4]; omega

/-- Finite set of balanced bond sets of size `l` on `C_n^+(1, 3)` having `N` repeated origins. -/
def validBondSets (n l N : ℕ) [NeZero n] :
    Finset (Finset (Bond (Digraph.twoArcCirculant n 1 3))) :=
  Finset.univ.filter fun B ↦
    B.card = l ∧ B.val.map Bond.origin = B.val.map Bond.term ∧
      ((B.val.map Bond.origin).toFinset.filter
        (fun v ↦ (B.val.map Bond.origin).count v = 2)).card = N

theorem validBondSets_def (n l N : ℕ) [NeZero n] :
    validBondSets n l N =
      Finset.univ.filter fun B ↦
        B.card = l ∧ B.val.map Bond.origin = B.val.map Bond.term ∧
          ((B.val.map Bond.origin).toFinset.filter
            (fun v ↦ (B.val.map Bond.origin).count v = 2)).card = N := by
  rfl

@[simp] theorem mem_validBondSets_iff {n l N : ℕ} [NeZero n]
    (B : Finset (Bond (Digraph.twoArcCirculant n 1 3))) :
    B ∈ validBondSets n l N ↔
      B.card = l ∧ B.val.map Bond.origin = B.val.map Bond.term ∧
        ((B.val.map Bond.origin).toFinset.filter
          (fun v ↦ (B.val.map Bond.origin).count v = 2)).card = N := by
  simp [validBondSets]

/-- Subset of `validBondSets n l N` consisting of bond sets with walk sum `α`. -/
def validBondSetsWalkSum (n l N α : ℕ) [NeZero n] :
    Finset (Finset (Bond (Digraph.twoArcCirculant n 1 3))) :=
  (validBondSets n l N).filter fun B ↦ (B.val.map Bond.arc).sum = α

theorem validBondSetsWalkSum_def (n l N α : ℕ) [NeZero n] :
    validBondSetsWalkSum n l N α =
      (validBondSets n l N).filter fun B ↦ (B.val.map Bond.arc).sum = α := by
  rfl

@[simp] theorem mem_validBondSetsWalkSum_iff {n l N α : ℕ} [NeZero n]
    (B : Finset (Bond (Digraph.twoArcCirculant n 1 3))) :
    B ∈ validBondSetsWalkSum n l N α ↔
      B ∈ validBondSets n l N ∧ (B.val.map Bond.arc).sum = α := by
  simp only [validBondSetsWalkSum, Finset.mem_filter]

/-- On `C_n^+(1, 3)` (`3 < n`), the number of pseudo orbits of length `l` with only `N`
`2`-encounters of length zero equals `2^N` times the cardinality of `validBondSets n l N`. -/
theorem card_pseudoOrbits_onlyTwoEncounters_eq_card_validBondSets
    {n l N : ℕ} [NeZero n] (hn : 3 < n) :
    Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant n 1 3) //
      p.length = l ∧ p.OnlyTwoEncountersOfLengthZero N } =
      2 ^ N * (validBondSets n l N).card := by
  classical
  let D := Digraph.twoArcCirculant n 1 3
  let S := validBondSets n l N
  let proj : { p : PseudoOrbit D // p.length = l ∧ p.OnlyTwoEncountersOfLengthZero N } → S :=
    fun p ↦ ⟨p.1.bonds.toFinset, by
      have hval : p.1.bonds.toFinset.val = p.1.bonds :=
        (Multiset.toFinset_val _).trans (Multiset.dedup_eq_self.mpr p.2.2.1)
      refine (mem_validBondSets_iff _).mpr ⟨?_, ?_, ?_⟩
      · rw [Finset.card_def, hval, p.1.card_bonds, p.2.1]
      · rw [hval, p.1.map_origin_bonds, p.1.map_term_bonds]
      · rw [hval, p.1.map_origin_bonds]; exact p.2.2.2.2⟩
  have hfiber : ∀ B : S,
      Fintype.card { p : { p : PseudoOrbit D //
        p.length = l ∧ p.OnlyTwoEncountersOfLengthZero N } // proj p = B } = 2 ^ N := fun B ↦ by
    have hB := (mem_validBondSets_iff B.1).mp B.2
    let e : { p : { p : PseudoOrbit D //
        p.length = l ∧ p.OnlyTwoEncountersOfLengthZero N } // proj p = B } ≃
        { q : PseudoOrbit D // q.bonds = B.1.val } :=
      { toFun := fun p ↦ ⟨p.1.1, by
          have hpB : p.1.1.bonds.toFinset = B.1 := congrArg Subtype.val p.2
          rw [← hpB, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr p.1.2.2.1]⟩
        invFun := fun q ↦ ⟨⟨q.1, by rw [← q.1.card_bonds, q.2, ← Finset.card_def, hB.1],
          onlyTwoEncountersOfLengthZero_of_bonds_eq q.2
            (origin_count_le_two_one_three hn B.1) hB.2.2⟩,
          Subtype.ext (by change q.1.bonds.toFinset = B.1; rw [q.2, Finset.val_toFinset])⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr e,
      card_pseudoOrbits_of_bonds_eq B.1 hB.2.1 (origin_count_le_two_one_three hn B.1), hB.2.2]
  calc Fintype.card { p : PseudoOrbit D // p.length = l ∧ p.OnlyTwoEncountersOfLengthZero N }
      = Fintype.card (Σ B : S, { p : { p : PseudoOrbit D //
          p.length = l ∧ p.OnlyTwoEncountersOfLengthZero N } // proj p = B }) :=
        Fintype.card_congr (Equiv.sigmaFiberEquiv proj).symm
    _ = ∑ B : S, Fintype.card { p : { p : PseudoOrbit D //
          p.length = l ∧ p.OnlyTwoEncountersOfLengthZero N } // proj p = B } := Fintype.card_sigma
    _ = 2 ^ N * S.card := by simp [hfiber, mul_comm]

/-- On `C_n^+(1, 3)` (`3 < n`), the number of self-intersection-free pseudo orbits of length `l`
equals the cardinality of `validBondSets n l 0`. -/
theorem card_pseudoOrbits_noSelfIntersection_eq_card_validBondSets
    {n l : ℕ} [NeZero n] (hn : 3 < n) :
    Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant n 1 3) //
      p.length = l ∧ p.NoSelfIntersection } = (validBondSets n l 0).card := by
  let e : { p : PseudoOrbit (Digraph.twoArcCirculant n 1 3) //
      p.length = l ∧ p.NoSelfIntersection } ≃
      { p : PseudoOrbit (Digraph.twoArcCirculant n 1 3) //
        p.length = l ∧ p.OnlyTwoEncountersOfLengthZero 0 } :=
    { toFun := fun p ↦ ⟨p.1, p.2.1,
        (PseudoOrbit.noSelfIntersection_iff_onlyTwoEncounters_zero p.1).mp p.2.2⟩
      invFun := fun p ↦ ⟨p.1, p.2.1,
        (PseudoOrbit.noSelfIntersection_iff_onlyTwoEncounters_zero p.1).mpr p.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e, card_pseudoOrbits_onlyTwoEncounters_eq_card_validBondSets hn,
    pow_zero, one_mul]

private lemma exists_pseudoOrbit_of_mem_validBondSets {n l N : ℕ} [NeZero n] (hn : 3 < n)
    {B : Finset (Bond (Digraph.twoArcCirculant n 1 3))} (hB : B ∈ validBondSets n l N) :
    ∃ p : PseudoOrbit (Digraph.twoArcCirculant n 1 3), p.bonds = B.val := by
  have hBm := (mem_validBondSets_iff B).mp hB
  have hpos : 0 < Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant n 1 3) //
      p.bonds = B.val } := by
    rw [card_pseudoOrbits_of_bonds_eq B hBm.2.1 (origin_count_le_two_one_three hn B)]
    positivity
  obtain ⟨⟨p, hp⟩⟩ := Fintype.card_pos_iff.mp hpos
  exact ⟨p, hp⟩

private lemma multiset_bond_arc_bounds {n : ℕ} (hn : 3 < n)
    (s : Multiset (Bond (Digraph.twoArcCirculant n 1 3))) :
    s.card ≤ (s.map Bond.arc).sum ∧ (s.map Bond.arc).sum ≤ 3 * s.card ∧
      ((s.map Bond.arc).sum = 3 * s.card ↔ ∀ b ∈ s, b.arc = 3) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons b s ih =>
    rcases bond_arc_twoArcCirculant (by omega) hn b with hb | hb
    · simp only [Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.mem_cons]
      refine ⟨by omega, by omega, ⟨fun h ↦ by omega, fun h ↦ ?_⟩⟩
      have := h b (Or.inl rfl); omega
    · simp only [Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.mem_cons]
      refine ⟨by omega, by omega, ⟨fun h x hx ↦ ?_, fun h ↦ ?_⟩⟩
      · rcases hx with rfl | hx <;> [exact hb; exact ih.2.2.mp (by omega) x hx]
      · have hs : (s.map Bond.arc).sum = 3 * s.card := ih.2.2.mpr fun x hx ↦ h x (Or.inr hx)
        omega

/-- Every nonempty valid bond set of size `l ≤ n` on `C_n^+(1, 3)` (`3 < n`) has walk sum `n`,
`2 * n`, or `3 * n`. -/
theorem validBondSets_walkSum_trichotomy {n l N : ℕ} [NeZero n] (hn : 3 < n) (hl0 : 0 < l)
    (hln : l ≤ n) {B : Finset (Bond (Digraph.twoArcCirculant n 1 3))}
    (hB : B ∈ validBondSets n l N) :
    (B.val.map Bond.arc).sum = n ∨ (B.val.map Bond.arc).sum = 2 * n ∨
      (B.val.map Bond.arc).sum = 3 * n := by
  obtain ⟨p, hp⟩ := exists_pseudoOrbit_of_mem_validBondSets hn hB
  obtain ⟨m, hm⟩ := pseudoOrbit_walkSum_mod_eq_zero p
  rw [PseudoOrbit.walkSum_def, hp] at hm
  have hbnd := multiset_bond_arc_bounds hn B.val
  have hcard : B.val.card = l := ((mem_validBondSets_iff B).mp hB).1
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun hm0 ↦ by rw [hm0, zero_mul] at hm; omega
  have hm_le : m ≤ 3 := le_of_not_gt fun hm4 ↦ by
    have : 4 * n ≤ m * n := Nat.mul_le_mul_right n hm4; omega
  interval_cases m <;> omega

/-- Walk-sum decomposition of `(validBondSets n l N).card` into walk sums `n`, `2 * n`, `3 * n`. -/
theorem card_validBondSets_eq_sum_walkSums {n l N : ℕ} [NeZero n] (hn : 3 < n) (hl0 : 0 < l)
    (hln : l ≤ n) :
    (validBondSets n l N).card =
      (validBondSetsWalkSum n l N n).card +
        (validBondSetsWalkSum n l N (2 * n)).card +
        (validBondSetsWalkSum n l N (3 * n)).card := by
  have hunion : validBondSets n l N =
      validBondSetsWalkSum n l N n ∪
        validBondSetsWalkSum n l N (2 * n) ∪
        validBondSetsWalkSum n l N (3 * n) := by
    ext B; simp only [Finset.mem_union, mem_validBondSetsWalkSum_iff]
    refine ⟨fun hB ↦ ?_, fun h ↦ ?_⟩
    · rcases validBondSets_walkSum_trichotomy hn hl0 hln hB with h1 | h2 | h3
      · exact Or.inl (Or.inl ⟨hB, h1⟩)
      · exact Or.inl (Or.inr ⟨hB, h2⟩)
      · exact Or.inr ⟨hB, h3⟩
    · rcases h with (⟨hB, _⟩ | ⟨hB, _⟩) | ⟨hB, _⟩ <;> exact hB
  have hd12 : Disjoint (validBondSetsWalkSum n l N n) (validBondSetsWalkSum n l N (2 * n)) := by
    rw [Finset.disjoint_left]; intro B h1 h2
    rw [mem_validBondSetsWalkSum_iff] at h1 h2; omega
  have hd123 : Disjoint (validBondSetsWalkSum n l N n ∪ validBondSetsWalkSum n l N (2 * n))
      (validBondSetsWalkSum n l N (3 * n)) := by
    rw [Finset.disjoint_left]; intro B h12 h3
    simp only [Finset.mem_union, mem_validBondSetsWalkSum_iff] at h12 h3
    rcases h12 with ⟨_, ha⟩ | ⟨_, ha⟩ <;> omega
  conv_lhs => rw [hunion]
  rw [Finset.card_union_of_disjoint hd123, Finset.card_union_of_disjoint hd12]

/-! ### 2. Walk Sum `n` and Walk Sum `3 * n` Cases -/

/-- No valid bond set with walk sum `n` can have `N > 0` repeated origins. -/
theorem card_validBondSetsWalkSum_one_of_pos {n l N : ℕ} [NeZero n] (hn : 3 < n) (hN : 0 < N) :
    (validBondSetsWalkSum n l N n).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro B hB
  obtain ⟨hBv, hsum⟩ := (mem_validBondSetsWalkSum_iff B).mp hB
  obtain ⟨p, hp⟩ := exists_pseudoOrbit_of_mem_validBondSets hn hBv
  have hpw : p.walkSum = 1 * n := by rw [PseudoOrbit.walkSum_def, hp, hsum, one_mul]
  have hloopless := Digraph.isLoopless_twoArcCirculant (n := n) (a₁ := 1) (a₂ := 3)
    (by omega) (by omega) hn
  have hcnt_le : ∀ v : ZMod n, (B.val.map Bond.origin).count v ≤ 1 := fun v ↦ by
    rw [← hp, p.map_origin_bonds]
    exact (p.count_vertices_le_passes hloopless v).trans (by rw [pseudoOrbit_passes_eq p hpw v])
  have hN0 : ((B.val.map Bond.origin).toFinset.filter
      (fun v ↦ (B.val.map Bond.origin).count v = 2)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro v _; have := hcnt_le v; omega
  have hBN := ((mem_validBondSets_iff B).mp hBv).2.2; omega

/-- No valid bond set of size `l < n` can attain walk sum `3 * n`. -/
theorem card_validBondSetsWalkSum_three_of_lt {n l N : ℕ} [NeZero n] (hn : 3 < n)
    (hlt : l < n) : (validBondSetsWalkSum n l N (3 * n)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro B hB
  obtain ⟨hBv, hsum⟩ := (mem_validBondSetsWalkSum_iff B).mp hB
  have hbnd := (multiset_bond_arc_bounds hn B.val).2.1
  have hcard : B.val.card = l := ((mem_validBondSets_iff B).mp hBv).1; omega

private lemma eq_univ_image_right_of_walkSum_three {n l : ℕ} [NeZero n] (hn : 3 < n)
    (hln : l ≤ n) {B : Finset (Bond (Digraph.twoArcCirculant n 1 3))} (hcard : B.card = l)
    (hsum : (B.val.map Bond.arc).sum = 3 * n) :
    l = n ∧ B = Finset.univ.image twoArcBondRight := by
  have hbnd := multiset_bond_arc_bounds hn B.val
  have hvc : B.val.card = l := hcard
  have hln_eq : l = n := by omega
  have hall3 : ∀ b ∈ B, b.arc = 3 := hbnd.2.2.mp (by omega)
  have hinj : Function.Injective (twoArcBondRight (n := n) (a₁ := 1) (a₂ := 3)) :=
    fun u w h ↦ congrArg Bond.origin h
  have hsub : B ⊆ Finset.univ.image twoArcBondRight := fun b hb ↦ by
    rcases bond_eq_twoArcBondLeft_or_right b with h1 | h2
    · have ha : b.arc = 1 := by conv_lhs => rw [h1, twoArcBondLeft_arc (by omega)]
      have := hall3 b hb; omega
    · exact Finset.mem_image.mpr ⟨b.origin, Finset.mem_univ _, h2.symm⟩
  refine ⟨hln_eq, Finset.eq_of_subset_of_card_le hsub ?_⟩
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, ZMod.card, hcard, hln_eq]

/-- No valid bond set of size `l ≤ n` with walk sum `3 * n` can have `N > 0` repeated origins. -/
theorem card_validBondSetsWalkSum_three_of_pos {n l N : ℕ} [NeZero n] (hn : 3 < n) (hln : l ≤ n)
    (hN : 0 < N) : (validBondSetsWalkSum n l N (3 * n)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro B hB
  obtain ⟨hBv, hsum⟩ := (mem_validBondSetsWalkSum_iff B).mp hB
  obtain ⟨hcard, _, hrep⟩ := (mem_validBondSets_iff B).mp hBv
  obtain ⟨_, rfl⟩ := eq_univ_image_right_of_walkSum_three hn hln hcard hsum
  have hcnt : ∀ v : ZMod n,
      (((Finset.univ.image (twoArcBondRight (n := n) (a₁ := 1) (a₂ := 3))).val.map
        Bond.origin)).count v = 1 := fun v ↦ by
    rw [origin_count_eq_indLeft_add_indRight hn, indLeft_def, indRight_def]
    have hmemR : twoArcBondRight v ∈
        Finset.univ.image (twoArcBondRight (n := n) (a₁ := 1) (a₂ := 3)) :=
      Finset.mem_image_of_mem _ (Finset.mem_univ v)
    have hmemL : twoArcBondLeft v ∉
        Finset.univ.image (twoArcBondRight (n := n) (a₁ := 1) (a₂ := 3)) := by
      rw [Finset.mem_image]; rintro ⟨w, _, hw⟩
      exact twoArcBondLeft_ne_right_any hn v w hw.symm
    simp [hmemL, hmemR]
  have h0 : (((Finset.univ.image (twoArcBondRight (n := n) (a₁ := 1) (a₂ := 3))).val.map
      Bond.origin).toFinset.filter (fun v ↦
        (((Finset.univ.image (twoArcBondRight (n := n) (a₁ := 1) (a₂ := 3))).val.map
          Bond.origin)).count v = 2)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro v _; rw [hcnt v]; omega
  omega

/-- There is a unique self-intersection-free valid bond set of size `n` with walk sum `3 * n`,
consisting of all `n` step-`3` bonds. -/
theorem card_validBondSetsWalkSum_three_full {n : ℕ} [NeZero n] (hn : 3 < n) :
    (validBondSetsWalkSum n n 0 (3 * n)).card = 1 := by
  let B₃ : Finset (Bond (Digraph.twoArcCirculant n 1 3)) := Finset.univ.image twoArcBondRight
  have hinj : Function.Injective (twoArcBondRight (n := n) (a₁ := 1) (a₂ := 3)) :=
    fun u w h ↦ congrArg Bond.origin h
  have hL : ∀ u : ZMod n, indLeft B₃ u = 0 := fun u ↦ by
    rw [indLeft_def, ite_eq_right_iff.mpr]; intro hm; rw [Finset.mem_image] at hm
    rcases hm with ⟨w, _, hw⟩; exact (twoArcBondLeft_ne_right_any hn u w hw.symm).elim
  have hR : ∀ u : ZMod n, indRight B₃ u = 1 := fun u ↦ by
    rw [indRight_def]; simp [B₃]
  rw [Finset.card_eq_one]; refine ⟨B₃, Finset.ext fun B ↦ ?_⟩
  simp only [Finset.mem_singleton, mem_validBondSetsWalkSum_iff, mem_validBondSets_iff]
  refine ⟨fun ⟨⟨hc, _, _⟩, hs⟩ ↦ (eq_univ_image_right_of_walkSum_three hn le_rfl hc hs).2, ?_⟩
  rintro rfl; refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, ZMod.card]
  · ext v; rw [origin_count_eq_indLeft_add_indRight hn, term_count_eq_indLeft_add_indRight hn,
      hL, hL, hR, hR]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro v _
    rw [origin_count_eq_indLeft_add_indRight hn, hL, hR]; omega
  · rw [walkSum_bondSet_eq_sum hn]; simp [hL, hR, mul_comm]

/-- Double-counting formula for self-intersection-free valid bond sets of size `0 < l ≤ n` with
walk sum `n` on `C_n^+(1, 3)` (`3 < n`). -/
theorem card_validBondSetsWalkSum_one_zero {n l : ℕ} [NeZero n] (hn : 3 < n)
    (hl0 : 0 < l) (hln : l ≤ n) :
    l * (validBondSetsWalkSum n l 0 n).card =
      n * fracChoose (l : ℤ) 1 ((n : ℤ) - (l : ℤ)) 2 := by
  classical
  let D := Digraph.twoArcCirculant n 1 3
  have hloopless := Digraph.isLoopless_twoArcCirculant (n := n) (a₁ := 1) (a₂ := 3)
    (by omega) (by omega) hn
  let BSet := validBondSetsWalkSum n l 0 n
  let Marked := Σ B : BSet, { b : Bond D // b ∈ B.1 }
  have hcard_M : Fintype.card Marked = l * BSet.card := by
    rw [Fintype.card_sigma]
    have hf : ∀ B : BSet, Fintype.card { b : Bond D // b ∈ B.1 } = l := fun B ↦ by
      rw [Fintype.card_coe]
      exact ((mem_validBondSets_iff B.1).mp ((mem_validBondSetsWalkSum_iff B.1).mp B.2).1).1
    simp [hf, mul_comm]
  let Param := ZMod n × { S : Finset (Fin l) // l + 2 * S.card = n }
  have hcard_P : Fintype.card Param = n * fracChoose (l : ℤ) 1 ((n : ℤ) - (l : ℤ)) 2 := by
    rw [Fintype.card_prod, ZMod.card]; congr 1
    by_cases hdvd : (2 : ℤ) ∣ ((n : ℤ) - (l : ℤ))
    · have hmod : (n - l) % 2 = 0 := by obtain ⟨q, hq⟩ := hdvd; omega
      let k := (n - l) / 2
      have hfc : fracChoose (l : ℤ) 1 ((n : ℤ) - (l : ℤ)) 2 = Nat.choose l k := by
        rw [fracChoose_eq_choose one_ne_zero two_ne_zero (one_dvd (l : ℤ)) hdvd
          (Nat.cast_nonneg l) (by omega)]
        have h1 : (l : ℤ).toNat / 1 = l := by simp
        have h2 : ((n : ℤ) - (l : ℤ)).toNat / 2 = k := by
          have : ((n : ℤ) - (l : ℤ)).toNat = n - l := by omega
          rw [this]
        rw [h1, h2]
      rw [hfc]
      let e : { S : Finset (Fin l) // l + 2 * S.card = n } ≃
          ((Finset.univ : Finset (Fin l)).powersetCard k) :=
        { toFun := fun S ↦ ⟨S.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by omega⟩⟩
          invFun := fun S ↦ ⟨S.1, by have := (Finset.mem_powersetCard.mp S.2).2; omega⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
        Fintype.card_fin]
    · rw [fracChoose_of_not_dvd_right hdvd, Fintype.card_eq_zero_iff]
      exact ⟨fun ⟨S, hS⟩ ↦ hdvd ⟨S.card, by omega⟩⟩
  rw [← hcard_M, ← hcard_P]
  let step : Finset (Fin l) → Fin l → ℕ := fun S i ↦ if i ∈ S then 3 else 1
  let pos : Finset (Fin l) → ℕ → ℕ := fun S m ↦
    ∑ j ∈ Finset.univ.filter (fun j : Fin l ↦ j.1 < m), step S j
  have hpos0 : ∀ S, pos S 0 = 0 := fun S ↦ by simp [pos]
  have hpos_succ : ∀ S (m : ℕ) (hm : m < l), pos S (m + 1) = pos S m + step S ⟨m, hm⟩ :=
    fun S m hm ↦ by
      have hf : Finset.univ.filter (fun j : Fin l ↦ j.1 < m + 1) =
          insert ⟨m, hm⟩ (Finset.univ.filter (fun j : Fin l ↦ j.1 < m)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      dsimp [pos]; rw [hf, Finset.sum_insert (by simp)]; ring
  have hpos_end : ∀ (S : Finset (Fin l)), l + 2 * S.card = n → pos S l = n := fun S hS ↦ by
    have hf : Finset.univ.filter (fun j : Fin l ↦ j.1 < l) = Finset.univ := by ext j; simp
    dsimp [pos]; rw [hf]
    have h1 : ∀ j : Fin l, step S j = 1 + 2 * (if j ∈ S then 1 else 0) := fun j ↦ by
      dsimp [step]; split_ifs <;> omega
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole]
    simp [Fintype.card_fin, hS]
  have hpos_mono : ∀ (S : Finset (Fin l)) {a b : ℕ}, a < b → b ≤ l → pos S a < pos S b := by
    intro S a b hab hbl; induction b with
    | zero => omega
    | succ b ih =>
      rw [hpos_succ S b (by omega)]
      have hst : 1 ≤ step S ⟨b, by omega⟩ := by dsimp [step]; split_ifs <;> omega
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hab) with hab' | rfl
      · have := ih hab' (by omega); omega
      · omega
  let bfun : ZMod n → Finset (Fin l) → Fin l → Bond D := fun v₀ S i ↦
    let u := v₀ + (pos S i.1 : ZMod n)
    if i ∈ S then twoArcBondRight u else twoArcBondLeft u
  have hbfun_orig : ∀ v₀ S i, (bfun v₀ S i).origin = v₀ + (pos S i.1 : ZMod n) := fun v₀ S i ↦ by
    dsimp [bfun]; split_ifs <;> simp
  have hbfun_arc : ∀ v₀ S i, (bfun v₀ S i).arc = step S i := fun v₀ S i ↦ by
    dsimp [bfun, step]
    split_ifs <;> [exact twoArcBondRight_arc hn _; exact twoArcBondLeft_arc (by omega) _]
  have hbfun_term : ∀ v₀ (S : Finset (Fin l)), l + 2 * S.card = n → ∀ i : Fin l,
      (bfun v₀ S i).term = v₀ + (pos S ((i.1 + 1) % l) : ZMod n) := fun v₀ S hS i ↦ by
    rw [← Bond.origin_add_arc, hbfun_orig, hbfun_arc]
    by_cases hi1 : i.1 + 1 < l
    · rw [Nat.mod_eq_of_lt hi1, hpos_succ S i.1 i.2]; push_cast; ring
    · have hieq : i.1 + 1 = l := by omega
      have hp := hpos_succ S i.1 i.2; rw [hieq, hpos_end S hS, Fin.eta] at hp
      rw [hieq, Nat.mod_self, hpos0, Nat.cast_zero, add_zero, add_assoc, ← Nat.cast_add, ← hp,
        ZMod.natCast_self, add_zero]
  let toMarked : Param → Marked := fun ⟨v₀, S, hS⟩ ↦
    have hu_inj : Function.Injective (fun i : Fin l ↦ v₀ + (pos S i.1 : ZMod n)) := fun i j hij ↦ by
      rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
      · have h1 := hpos_mono S hlt j.2.le
        have h2 := (hpos_mono S j.2 le_rfl).trans_eq (hpos_end S hS)
        exact (zmod_ne_zero_of_lt (n := n) (a := pos S j.1 - pos S i.1) (by omega) (by omega)
          (by rw [Nat.cast_sub (by omega)]; linear_combination -hij)).elim
      · exact Fin.ext heq
      · have h1 := hpos_mono S hgt i.2.le
        have h2 := (hpos_mono S i.2 le_rfl).trans_eq (hpos_end S hS)
        exact (zmod_ne_zero_of_lt (n := n) (a := pos S i.1 - pos S j.1) (by omega) (by omega)
          (by rw [Nat.cast_sub (by omega)]; linear_combination hij)).elim
    have hb_inj : Function.Injective (bfun v₀ S) := fun i j hij ↦
      hu_inj (by dsimp only; rw [← hbfun_orig, ← hbfun_orig, hij])
    let B := Finset.univ.image (bfun v₀ S)
    have hB_card : B.card = l := by
      rw [Finset.card_image_of_injective _ hb_inj, Finset.card_univ, Fintype.card_fin]
    have hB_bal : B.val.map Bond.origin = B.val.map Bond.term := by
      have hval : B.val = (Finset.univ.val.map (bfun v₀ S)) := Finset.image_val_of_injOn
        (fun i _ j _ h ↦ hb_inj h)
      rw [hval, Multiset.map_map, Multiset.map_map]
      let rotEquiv : Fin l ≃ Fin l :=
        { toFun := fun i ↦ ⟨(i.1 + 1) % l, Nat.mod_lt _ hl0⟩
          invFun := fun i ↦ ⟨(i.1 + (l - 1)) % l, Nat.mod_lt _ hl0⟩
          left_inv := fun i ↦ Fin.ext <| by
            dsimp only
            rw [Nat.mod_add_mod, show i.1 + 1 + (l - 1) = i.1 + l by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
          right_inv := fun i ↦ Fin.ext <| by
            dsimp only
            rw [Nat.mod_add_mod, show i.1 + (l - 1) + 1 = i.1 + l by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt i.2] }
      have hcomp : (Bond.term ∘ bfun v₀ S) = (Bond.origin ∘ bfun v₀ S) ∘ rotEquiv := by
        funext i; simp [Function.comp_apply, hbfun_term v₀ S hS, hbfun_orig, rotEquiv]
      conv_rhs => rw [hcomp, ← Multiset.map_map]
      have huniv_eq : Finset.univ.image rotEquiv = (Finset.univ : Finset (Fin l)) :=
        Finset.eq_univ_of_forall fun j ↦
          Finset.mem_image.mpr ⟨rotEquiv.symm j, Finset.mem_univ _, rotEquiv.apply_symm_apply j⟩
      have hval_rot := Finset.image_val_of_injOn (s := (Finset.univ : Finset (Fin l)))
        (fun i _ j _ h ↦ rotEquiv.injective h)
      rw [huniv_eq] at hval_rot
      exact congrArg (Multiset.map (Bond.origin ∘ bfun v₀ S)) hval_rot
    have hB_nodup_orig : (B.val.map Bond.origin).Nodup := by
      have hval : B.val = Finset.univ.val.map (bfun v₀ S) :=
        Finset.image_val_of_injOn (fun i _ j _ h ↦ hb_inj h)
      rw [hval, Multiset.map_map]
      exact Multiset.Nodup.map (fun i j h ↦ hu_inj (by simpa [hbfun_orig] using h))
        Finset.univ.nodup
    have hB_rep0 : ((B.val.map Bond.origin).toFinset.filter
        (fun v ↦ (B.val.map Bond.origin).count v = 2)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro v _
      have := Multiset.nodup_iff_count_le_one.mp hB_nodup_orig v; omega
    have hB_sum : (B.val.map Bond.arc).sum = n := by
      have hsum_eq : (B.val.map Bond.arc).sum = ∑ b ∈ B, b.arc := rfl
      rw [hsum_eq, Finset.sum_image (fun i _ j _ h ↦ hb_inj h)]
      calc ∑ i : Fin l, (bfun v₀ S i).arc
          = ∑ i : Fin l, step S i := Finset.sum_congr rfl fun i _ ↦ hbfun_arc v₀ S i
        _ = pos S l := by simp [pos]
        _ = n := hpos_end S hS
    ⟨⟨B, (mem_validBondSetsWalkSum_iff B).mpr
      ⟨(mem_validBondSets_iff B).mpr ⟨hB_card, hB_bal, hB_rep0⟩, hB_sum⟩⟩,
      ⟨bfun v₀ S ⟨0, hl0⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩⟩
  refine (Fintype.card_of_bijective (f := toMarked) ⟨?_, ?_⟩).symm
  · rintro ⟨v₁, S₁, hS₁⟩ ⟨v₂, S₂, hS₂⟩ heq
    have hb0_eq : bfun v₁ S₁ ⟨0, hl0⟩ = bfun v₂ S₂ ⟨0, hl0⟩ :=
      congrArg (fun x : Marked ↦ x.2.1) heq
    have hv_eq : v₁ = v₂ := by
      have ho := congrArg Bond.origin hb0_eq
      simpa [hbfun_orig, hpos0] using ho
    subst hv_eq
    have hB_eq : Finset.univ.image (bfun v₁ S₁) = Finset.univ.image (bfun v₁ S₂) :=
      congrArg (fun x : Marked ↦ x.1.1) heq
    have hu₁_inj : Function.Injective (fun i : Fin l ↦ v₁ + (pos S₁ i.1 : ZMod n)) :=
      fun i j hij ↦ by
        rcases lt_trichotomy i.1 j.1 with hlt | heq' | hgt
        · have h1 := hpos_mono S₁ hlt j.2.le
          have h2 := (hpos_mono S₁ j.2 le_rfl).trans_eq (hpos_end S₁ hS₁)
          exact (zmod_ne_zero_of_lt (n := n) (a := pos S₁ j.1 - pos S₁ i.1) (by omega) (by omega)
            (by rw [Nat.cast_sub (by omega)]; linear_combination -hij)).elim
        · exact Fin.ext heq'
        · have h1 := hpos_mono S₁ hgt i.2.le
          have h2 := (hpos_mono S₁ i.2 le_rfl).trans_eq (hpos_end S₁ hS₁)
          exact (zmod_ne_zero_of_lt (n := n) (a := pos S₁ i.1 - pos S₁ j.1) (by omega) (by omega)
            (by rw [Nat.cast_sub (by omega)]; linear_combination hij)).elim
    have huniq_orig : ∀ b₁ ∈ Finset.univ.image (bfun v₁ S₁),
        ∀ b₂ ∈ Finset.univ.image (bfun v₁ S₁), b₁.origin = b₂.origin → b₁ = b₂ := by
      intro b₁ hb₁ b₂ hb₂ horig
      obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp hb₁
      obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp hb₂
      rw [hbfun_orig, hbfun_orig] at horig
      rw [hu₁_inj horig]
    have hind : ∀ (k : ℕ) (hk : k ≤ l),
        pos S₁ k = pos S₂ k ∧
          ∀ (j : ℕ) (hj : j < k), (⟨j, by omega⟩ ∈ S₁ ↔ ⟨j, by omega⟩ ∈ S₂) := by
      intro k hk; induction k with
      | zero => exact ⟨by rw [hpos0, hpos0], fun _ hj ↦ by omega⟩
      | succ k ih =>
        obtain ⟨hpk, hjk⟩ := ih (by omega)
        have hmem1 : bfun v₁ S₁ ⟨k, hk⟩ ∈ Finset.univ.image (bfun v₁ S₁) :=
          Finset.mem_image_of_mem _ (Finset.mem_univ _)
        have hmem2 : bfun v₁ S₂ ⟨k, hk⟩ ∈ Finset.univ.image (bfun v₁ S₁) := by
          rw [hB_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
        have hbeqk : bfun v₁ S₁ ⟨k, hk⟩ = bfun v₁ S₂ ⟨k, hk⟩ :=
          huniq_orig _ hmem1 _ hmem2 (by rw [hbfun_orig, hbfun_orig, hpk])
        have harck := congrArg Bond.arc hbeqk
        rw [hbfun_arc, hbfun_arc] at harck
        have hiffk : (⟨k, hk⟩ ∈ S₁ ↔ ⟨k, hk⟩ ∈ S₂) := by
          dsimp [step] at harck
          by_cases h1 : ⟨k, hk⟩ ∈ S₁ <;> by_cases h2 : ⟨k, hk⟩ ∈ S₂ <;>
            simp only [h1, h2, ↓reduceIte] at harck ⊢ <;> omega
        refine ⟨by rw [hpos_succ S₁ k hk, hpos_succ S₂ k hk, hpk, harck], fun j hj ↦ ?_⟩
        by_cases hjeq : j = k
        · subst hjeq; exact hiffk
        · exact hjk j (by omega)
    refine Prod.ext rfl (Subtype.ext (Finset.ext fun i ↦ (hind l le_rfl).2 i.1 i.2))
  · rintro ⟨⟨B, hB⟩, ⟨b₀, hb₀⟩⟩
    obtain ⟨hBv, hsum⟩ := (mem_validBondSetsWalkSum_iff B).mp hB
    obtain ⟨hcard, _, _⟩ := (mem_validBondSets_iff B).mp hBv
    obtain ⟨p, hp⟩ := exists_pseudoOrbit_of_mem_validBondSets hn hBv
    have hpw : p.walkSum = n := by rw [PseudoOrbit.walkSum_def, hp, hsum]
    have horb1 : ∃ γ : PeriodicOrbit D, p.orbits = {γ} := by
      rcases p with ⟨s⟩
      have hw : (s.map PeriodicOrbit.walkSum).sum = n := by
        simpa [PseudoOrbit.walkSum_eq_sum] using hpw
      have hge : ∀ γ : PeriodicOrbit D, n ≤ γ.walkSum := fun γ ↦ by
        obtain ⟨m, hm⟩ := periodicOrbit_walkSum_mod_eq_zero γ
        have hpos := periodicOrbit_walkSum_pos hloopless γ
        have hm1 : 1 ≤ m := Nat.pos_of_ne_zero fun hm0 ↦ by simp [hm0] at hm; omega
        calc n = 1 * n := (one_mul n).symm
          _ ≤ m * n := Nat.mul_le_mul_right n hm1
          _ = γ.walkSum := hm.symm
      rcases Multiset.empty_or_exists_mem s with rfl | ⟨γ₁, hγ₁⟩
      · simp at hw; exact (NeZero.ne n hw.symm).elim
      · obtain ⟨s₁, rfl⟩ := Multiset.exists_cons_of_mem hγ₁
        rcases Multiset.empty_or_exists_mem s₁ with rfl | ⟨γ₂, hγ₂⟩
        · exact ⟨γ₁, rfl⟩
        · obtain ⟨s₂, rfl⟩ := Multiset.exists_cons_of_mem hγ₂
          have := hge γ₁; have := hge γ₂
          simp only [Multiset.map_cons, Multiset.sum_cons] at hw; omega
    obtain ⟨γ, hγ⟩ := horb1
    have hγb : γ.bonds = B.val := by rw [PseudoOrbit.bonds_def, hγ] at hp; simpa using hp
    induction γ using PeriodicOrbit.ind with | h c₀ =>
    rw [PeriodicOrbit.bonds_mk] at hγb
    have hb₀_mem : b₀ ∈ c₀.bonds := Multiset.mem_coe.mp (hγb.symm ▸ Finset.mem_val.mpr hb₀)
    obtain ⟨r, hr, hrb⟩ := List.getElem_of_mem hb₀_mem
    let c := c₀.rotate r
    have hcb : (c.bonds : Multiset (Bond D)) = B.val := by
      rw [Circuit.bonds_rotate, ← hγb]; exact Multiset.coe_eq_coe.mpr (List.rotate_perm _ _)
    have hcl : c.length = l := by
      simpa [hcard] using congrArg Multiset.card hcb
    have hcw : c.walkSum = n := by
      rw [Circuit.walkSum_def]
      simpa [hsum] using congrArg (fun m : Multiset (Bond D) ↦ (m.map Bond.arc).sum) hcb
    have hcb0 : c.bondAt ⟨0, c.length_pos⟩ = b₀ := by
      have h0 : c.bonds[0]'(by simp [c.length_pos]) = (c₀.bonds.rotate r)[0]'(by
          simp [c₀.length_pos]) := by simp [c]
      simp only [List.getElem_rotate, zero_add, Nat.mod_eq_of_lt hr, hrb] at h0
      simpa [Circuit.bonds_def] using h0
    let v₀ := b₀.origin
    let S : Finset (Fin l) :=
      Finset.univ.filter fun i ↦ (c.bondAt ⟨i.1, hcl.symm ▸ i.2⟩).arc = 3
    have harc_c : ∀ i : Fin l, (c.bondAt ⟨i.1, hcl.symm ▸ i.2⟩).arc = step S i := fun i ↦ by
      dsimp [S, step]
      rcases bond_arc_twoArcCirculant (by omega) hn (c.bondAt ⟨i.1, hcl.symm ▸ i.2⟩) with
        h1 | h3 <;> simp [*]
    have hS : l + 2 * S.card = n := by
      have h1 : ∀ j : Fin l, step S j = 1 + 2 * (if j ∈ S then 1 else 0) := fun j ↦ by
        dsimp [step]; split_ifs <;> omega
      have hsum_step : ∑ i : Fin l, step S i = l + 2 * S.card := by
        simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole]
        simp [Fintype.card_fin]
      rw [← hsum_step, ← hcw, Circuit.walkSum_def, Circuit.bonds_def, List.map_ofFn, List.sum_ofFn]
      exact Finset.sum_bij (fun i _ ↦ ⟨i.1, hcl.symm ▸ i.2⟩) (fun _ _ ↦ Finset.mem_univ _)
        (fun i₁ _ i₂ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
        (fun j _ ↦ ⟨⟨j.1, hcl ▸ j.2⟩, Finset.mem_univ _, rfl⟩)
        (fun i _ ↦ (harc_c i).symm)
    have hbond_eq : ∀ i : Fin l, c.bondAt ⟨i.1, hcl.symm ▸ i.2⟩ = bfun v₀ S i := by
      have horig_c : ∀ (k : ℕ) (hk : k < l),
          (c.bondAt ⟨k, hcl.symm ▸ hk⟩).origin = v₀ + (pos S k : ZMod n) := by
        intro k; induction k with
        | zero => intro hk; rw [hpos0, Nat.cast_zero, add_zero, hcb0]
        | succ k ih =>
          intro hk; have hk' : k < l := by omega
          have hstep_b := Bond.origin_add_arc (c.bondAt ⟨k, hcl.symm ▸ hk'⟩)
          rw [ih hk', harc_c ⟨k, hk'⟩, Circuit.bondAt_term] at hstep_b
          have hmod : (k + 1) % c.length = k + 1 := Nat.mod_eq_of_lt (hcl.symm ▸ hk)
          rw [Circuit.bondAt_origin]
          have hveq : c.vertices[k + 1]'(c.length_def ▸ hcl.symm ▸ hk) =
              c.vertices[(k + 1) % c.length]'(Nat.mod_lt _ c.length_pos) := by simp [hmod]
          rw [hveq, ← hstep_b, hpos_succ S k hk']; push_cast; ring
      intro i; have ho := horig_c i.1 i.2
      rcases bond_eq_twoArcBondLeft_or_right (c.bondAt ⟨i.1, hcl.symm ▸ i.2⟩) with hL | hR
      · have ha : (c.bondAt ⟨i.1, hcl.symm ▸ i.2⟩).arc = 1 := by
          conv_lhs => rw [hL, twoArcBondLeft_arc (by omega)]
        have hiS : i ∉ S := fun hi ↦ by rw [harc_c i] at ha; simp [step, hi] at ha
        dsimp [bfun]; rw [ite_eq_right_iff.mpr fun h ↦ (hiS h).elim, ← ho, ← hL]
      · have ha : (c.bondAt ⟨i.1, hcl.symm ▸ i.2⟩).arc = 3 := by
          conv_lhs => rw [hR, twoArcBondRight_arc hn]
        have hiS : i ∈ S := by
          by_contra hni; rw [harc_c i] at ha; simp [step, hni] at ha
        dsimp [bfun]; rw [ite_eq_left_iff.mpr fun h ↦ (h hiS).elim, ← ho, ← hR]
    have hB_eq' : Finset.univ.image (bfun v₀ S) = B := by
      ext x; rw [Finset.mem_image, ← Finset.mem_val, ← hcb, Multiset.mem_coe,
        Circuit.bonds_def, List.mem_ofFn]
      exact ⟨fun ⟨i, _, hi⟩ ↦ ⟨⟨i.1, hcl.symm ▸ i.2⟩, (hbond_eq i).trans hi⟩,
        fun ⟨j, hj⟩ ↦ ⟨⟨j.1, hcl ▸ j.2⟩, Finset.mem_univ _,
          (hbond_eq ⟨j.1, hcl ▸ j.2⟩).symm.trans hj⟩⟩
    have hmk_eq : ∀ {x y : Marked}, x.1.1 = y.1.1 → x.2.1 = y.2.1 → x = y := by
      rintro ⟨⟨_, _⟩, ⟨_, _⟩⟩ ⟨⟨_, _⟩, ⟨_, _⟩⟩ rfl rfl; rfl
    exact ⟨⟨v₀, S, hS⟩, hmk_eq hB_eq' ((hbond_eq ⟨0, hl0⟩).symm.trans hcb0)⟩

/-! ### 3. Walk Sum `2 * n` Characterization via Absent-Arc-`3` Sets -/

/-- On `C_n^+(1, 3)` (`3 < n`), a bond set `B` is balanced with walk sum `2 * n` if and only if
every vertex `v` satisfies
`indLeft B v + indRight B v + indRight B (v - 1) + indRight B (v - 2) = 2`. -/
theorem balanced_walkSum_two_mul_iff {n : ℕ} [NeZero n] (hn : 3 < n)
    (B : Finset (Bond (Digraph.twoArcCirculant n 1 3))) :
    (B.val.map Bond.origin = B.val.map Bond.term ∧ (B.val.map Bond.arc).sum = 2 * n) ↔
      ∀ v : ZMod n,
        indLeft B v + indRight B v + indRight B (v - 1) + indRight B (v - 2) = 2 := by
  constructor
  · rintro ⟨hbal, hsum⟩ v
    have hpos : 0 < Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant n 1 3) //
        p.bonds = B.val } := by
      rw [card_pseudoOrbits_of_bonds_eq B hbal (origin_count_le_two_one_three hn B)]; positivity
    obtain ⟨⟨p, hp⟩⟩ := Fintype.card_pos_iff.mp hpos
    have hpw : p.walkSum = 2 * n := by rw [PseudoOrbit.walkSum_def, hp, hsum]
    have hpass := pseudoOrbit_passes_eq p hpw v
    rwa [PseudoOrbit.passes_def, hp, passes_bondSet_eq_sum hn] at hpass
  · intro h2; refine ⟨?_, ?_⟩
    · ext v
      rw [origin_count_eq_indLeft_add_indRight hn, term_count_eq_indLeft_add_indRight hn]
      have hv := h2 v; have hv1 := h2 (v - 1)
      have heq2 : v - 1 - 1 = v - 2 := by ring
      have heq3 : v - 1 - 2 = v - 3 := by ring
      rw [heq2, heq3] at hv1; omega
    · rw [walkSum_bondSet_eq_sum hn]
      have hshift : ∀ c : ZMod n,
          ∑ v : ZMod n, indRight B (v - c) = ∑ v : ZMod n, indRight B v := fun c ↦
        Equiv.sum_comp (Equiv.subRight c) (indRight B)
      calc ∑ v : ZMod n, (indLeft B v + 3 * indRight B v)
          = (∑ v : ZMod n, indLeft B v) + 3 * ∑ v : ZMod n, indRight B v := by
            rw [Finset.sum_add_distrib, Finset.mul_sum]
        _ = (∑ v : ZMod n, indLeft B v) + (∑ v : ZMod n, indRight B v) +
              (∑ v : ZMod n, indRight B (v - 1)) + (∑ v : ZMod n, indRight B (v - 2)) := by
            rw [hshift 1, hshift 2]; omega
        _ = ∑ v : ZMod n,
              (indLeft B v + indRight B v + indRight B (v - 1) + indRight B (v - 2)) := by
            simp only [Finset.sum_add_distrib]
        _ = ∑ _v : ZMod n, 2 := Finset.sum_congr rfl fun v _ ↦ h2 v
        _ = 2 * n := by simp [ZMod.card, mul_comm]

/-- Number of elements of `Z` in the length-`3` window `{v - 2, v - 1, v}`. -/
def windowAbsentCount {n : ℕ} (Z : Finset (ZMod n)) (v : ZMod n) : ℕ :=
  (if v ∈ Z then 1 else 0) + (if v - 1 ∈ Z then 1 else 0) + (if v - 2 ∈ Z then 1 else 0)

theorem windowAbsentCount_def {n : ℕ} (Z : Finset (ZMod n)) (v : ZMod n) :
    windowAbsentCount Z v =
      (if v ∈ Z then 1 else 0) + (if v - 1 ∈ Z then 1 else 0) +
        (if v - 2 ∈ Z then 1 else 0) := by
  rfl

/-- Validity condition on the set `Z` of vertices lacking an outgoing arc-`3` bond in a
walk-sum-`2n` bond set: every window `{v - 2, v - 1, v}` contains `1` or `2` elements of `Z`. -/
def IsValidAbsentRightSet {n : ℕ} (Z : Finset (ZMod n)) : Prop :=
  ∀ v : ZMod n, 1 ≤ windowAbsentCount Z v ∧ windowAbsentCount Z v ≤ 2

theorem isValidAbsentRightSet_def {n : ℕ} (Z : Finset (ZMod n)) :
    IsValidAbsentRightSet Z =
      ∀ v : ZMod n, 1 ≤ windowAbsentCount Z v ∧ windowAbsentCount Z v ≤ 2 := by
  rfl

theorem isValidAbsentRightSet_iff {n : ℕ} (Z : Finset (ZMod n)) :
    IsValidAbsentRightSet Z ↔
      ∀ v : ZMod n, 1 ≤ windowAbsentCount Z v ∧ windowAbsentCount Z v ≤ 2 := by
  rfl

/-- Decidability of `IsValidAbsentRightSet`. -/
instance instDecidableIsValidAbsentRightSet {n : ℕ} [NeZero n] (Z : Finset (ZMod n)) :
    Decidable (IsValidAbsentRightSet Z) :=
  decidable_of_iff (∀ v : ZMod n, 1 ≤ windowAbsentCount Z v ∧ windowAbsentCount Z v ≤ 2)
    (Iff.of_eq (isValidAbsentRightSet_def Z).symm)

/-- Set of vertices `u : ZMod n` whose outgoing arc-`3` bond is absent from `B`. -/
def absentRightSet {n : ℕ} [NeZero n] (B : Finset (Bond (Digraph.twoArcCirculant n 1 3))) :
    Finset (ZMod n) :=
  Finset.univ.filter fun u ↦ twoArcBondRight u ∉ B

theorem absentRightSet_def {n : ℕ} [NeZero n]
    (B : Finset (Bond (Digraph.twoArcCirculant n 1 3))) :
    absentRightSet B = Finset.univ.filter fun u ↦ twoArcBondRight u ∉ B := by
  rfl

@[simp] theorem mem_absentRightSet_iff {n : ℕ} [NeZero n]
    (B : Finset (Bond (Digraph.twoArcCirculant n 1 3))) (u : ZMod n) :
    u ∈ absentRightSet B ↔ twoArcBondRight u ∉ B := by simp [absentRightSet]

/-- Reconstruction of the unique walk-sum-`2n` balanced bond set from its `absentRightSet`. -/
def bondSetOfAbsentRight (n : ℕ) [NeZero n] (Z : Finset (ZMod n)) :
    Finset (Bond (Digraph.twoArcCirculant n 1 3)) :=
  (Finset.univ.filter fun v ↦ 2 ≤ windowAbsentCount Z v).image twoArcBondLeft ∪
    (Finset.univ.filter fun u ↦ u ∉ Z).image twoArcBondRight

theorem bondSetOfAbsentRight_def (n : ℕ) [NeZero n] (Z : Finset (ZMod n)) :
    bondSetOfAbsentRight n Z =
      (Finset.univ.filter fun v ↦ 2 ≤ windowAbsentCount Z v).image twoArcBondLeft ∪
        (Finset.univ.filter fun u ↦ u ∉ Z).image twoArcBondRight := by
  rfl

/-- Step-`1` bond membership in `bondSetOfAbsentRight n Z`. -/
theorem mem_bondSetOfAbsentRight_left {n : ℕ} [NeZero n] (hn : 3 < n)
    (Z : Finset (ZMod n)) (v : ZMod n) :
    twoArcBondLeft v ∈ bondSetOfAbsentRight n Z ↔ 2 ≤ windowAbsentCount Z v := by
  rw [bondSetOfAbsentRight, Finset.mem_union, Finset.mem_image, Finset.mem_image]
  constructor
  · rintro (⟨w, hw, heq⟩ | ⟨w, _, heq⟩)
    · have : w = v := congrArg Bond.origin heq; subst this
      exact (Finset.mem_filter.mp hw).2
    · exact (twoArcBondLeft_ne_right_any hn v w heq.symm).elim
  · intro hv; exact Or.inl ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩

/-- Step-`3` bond membership in `bondSetOfAbsentRight n Z`. -/
theorem mem_bondSetOfAbsentRight_right {n : ℕ} [NeZero n] (hn : 3 < n)
    (Z : Finset (ZMod n)) (u : ZMod n) :
    twoArcBondRight u ∈ bondSetOfAbsentRight n Z ↔ u ∉ Z := by
  rw [bondSetOfAbsentRight, Finset.mem_union, Finset.mem_image, Finset.mem_image]
  constructor
  · rintro (⟨w, _, heq⟩ | ⟨w, hw, heq⟩)
    · exact (twoArcBondLeft_ne_right_any hn w u heq).elim
    · have : w = u := congrArg Bond.origin heq; subst this
      exact (Finset.mem_filter.mp hw).2
  · intro hu; exact Or.inr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩, rfl⟩

/-- Recovering `Z` as the absent-arc-`3` set of `bondSetOfAbsentRight n Z`. -/
theorem absentRightSet_bondSetOfAbsentRight {n : ℕ} [NeZero n] (hn : 3 < n)
    (Z : Finset (ZMod n)) : absentRightSet (bondSetOfAbsentRight n Z) = Z := by
  ext u; rw [mem_absentRightSet_iff, mem_bondSetOfAbsentRight_right hn, not_not]

/-- Structural properties of `absentRightSet B` for any balanced bond set `B` with walk sum
`2 * n` on `C_n^+(1, 3)` (`3 < n`), including reconstruction, cardinality `2 * Z.card`, and
characterization of repeated origins via adjacent elements in `Z`. -/
theorem balanced_walkSum_two_mul_absentRightSet_props {n : ℕ} [NeZero n] (hn : 3 < n)
    {B : Finset (Bond (Digraph.twoArcCirculant n 1 3))}
    (hbal : B.val.map Bond.origin = B.val.map Bond.term)
    (hsum : (B.val.map Bond.arc).sum = 2 * n) :
    IsValidAbsentRightSet (absentRightSet B) ∧
      B = bondSetOfAbsentRight n (absentRightSet B) ∧
      B.card = 2 * (absentRightSet B).card ∧
      ((B.val.map Bond.origin).toFinset.filter
        (fun v ↦ (B.val.map Bond.origin).count v = 2)).card =
        ((absentRightSet B).filter fun u ↦ u + 1 ∈ absentRightSet B).card := by
  let Z := absentRightSet B
  have h2 := (balanced_walkSum_two_mul_iff hn B).mp ⟨hbal, hsum⟩
  have hzR : ∀ u : ZMod n, indRight B u = if u ∈ Z then 0 else 1 := fun u ↦ by
    rw [indRight_def]; by_cases hu : twoArcBondRight u ∈ B <;> simp [Z, hu]
  have hwin : ∀ v : ZMod n,
      1 ≤ windowAbsentCount Z v ∧ windowAbsentCount Z v ≤ 2 ∧
        indLeft B v = windowAbsentCount Z v - 1 := fun v ↦ by
    have hv := h2 v; have hl := indLeft_le_one B v
    rw [hzR v, hzR (v - 1), hzR (v - 2)] at hv
    rw [windowAbsentCount_def]; split_ifs at hv ⊢ <;> omega
  have hcnt_v : ∀ v : ZMod n,
      (B.val.map Bond.origin).count v =
        (if v - 1 ∈ Z then 1 else 0) + (if v - 2 ∈ Z then 1 else 0) := fun v ↦ by
    have hw := hwin v
    rw [origin_count_eq_indLeft_add_indRight hn, hw.2.2, hzR v]
    have hwdef := windowAbsentCount_def Z v
    split_ifs at hwdef ⊢ <;> omega
  refine ⟨by rw [isValidAbsentRightSet_def]; exact fun v ↦ ⟨(hwin v).1, (hwin v).2.1⟩,
    ?_, ?_, ?_⟩
  · ext b
    rcases bond_eq_twoArcBondLeft_or_right b with hb | hb
    · rw [hb, mem_bondSetOfAbsentRight_left hn]
      obtain ⟨_, _, hw_ind⟩ := hwin b.origin
      change indLeft B b.origin = windowAbsentCount Z b.origin - 1 at hw_ind
      rw [indLeft_def] at hw_ind
      by_cases hmem : twoArcBondLeft b.origin ∈ B
      · simp only [hmem, ↓reduceIte] at hw_ind
        exact ⟨fun _ ↦ by change 2 ≤ windowAbsentCount Z b.origin; omega, fun _ ↦ hmem⟩
      · simp only [hmem, ↓reduceIte] at hw_ind
        exact ⟨fun h ↦ (hmem h).elim,
          fun h ↦ by change 2 ≤ windowAbsentCount Z b.origin at h; omega⟩
    · rw [hb, mem_bondSetOfAbsentRight_right hn, mem_absentRightSet_iff, not_not]
  · rw [card_bondSet_eq_sum hn]
    have h1 : ∀ v : ZMod n, indLeft B v + indRight B v =
        (if v - 1 ∈ Z then 1 else 0) + (if v - 2 ∈ Z then 1 else 0) := fun v ↦ by
      rw [← origin_count_eq_indLeft_add_indRight hn, hcnt_v]
    simp_rw [h1, Finset.sum_add_distrib]
    have hsh : ∀ c : ZMod n,
        (∑ v : ZMod n, if v - c ∈ Z then 1 else 0) = Z.card := fun c ↦ by
      have heq := Equiv.sum_comp (Equiv.subRight c) (fun u : ZMod n ↦ if u ∈ Z then 1 else 0)
      simp only [Equiv.subRight_apply] at heq
      rw [heq, Finset.sum_boole]; simp
    rw [hsh 1, hsh 2]; change Z.card + Z.card = 2 * Z.card; omega
  · have hrep_eq : (B.val.map Bond.origin).toFinset.filter
        (fun v ↦ (B.val.map Bond.origin).count v = 2) =
        (Z.filter fun u ↦ u + 1 ∈ Z).image (· + 2) := by
      ext v; simp only [Finset.mem_filter, Multiset.mem_toFinset, Finset.mem_image]
      constructor
      · rintro ⟨_, hc2⟩; rw [hcnt_v] at hc2
        have hv2 : v - 2 ∈ Z := by split_ifs at hc2 <;> omega
        have hv1 : v - 1 ∈ Z := by split_ifs at hc2 <;> omega
        exact ⟨v - 2, ⟨hv2, by convert hv1 using 1; ring⟩, by ring⟩
      · rintro ⟨u, ⟨hu1, hu2⟩, rfl⟩
        have hc2 : (B.val.map Bond.origin).count (u + 2) = 2 := by
          rw [hcnt_v]
          have e1 : u + 2 - 1 = u + 1 := by ring
          have e2 : u + 2 - 2 = u := by ring
          rw [e1, e2]; simp [hu1, hu2]
        exact ⟨Multiset.count_pos.mp (by omega), hc2⟩
    rw [hrep_eq, Finset.card_image_of_injective _ (add_left_injective 2)]

/-- Finite set of valid absent-arc-`3` vertex sets corresponding to
`validBondSetsWalkSum n l N (2 * n)`. -/
def validAbsentRightSets (n l N : ℕ) [NeZero n] : Finset (Finset (ZMod n)) :=
  Finset.univ.filter fun Z ↦
    IsValidAbsentRightSet Z ∧ 2 * Z.card = l ∧ (Z.filter fun u ↦ u + 1 ∈ Z).card = N

theorem validAbsentRightSets_def (n l N : ℕ) [NeZero n] :
    validAbsentRightSets n l N =
      Finset.univ.filter fun Z ↦
        IsValidAbsentRightSet Z ∧ 2 * Z.card = l ∧ (Z.filter fun u ↦ u + 1 ∈ Z).card = N := by
  rfl

@[simp] theorem mem_validAbsentRightSets_iff {n l N : ℕ} [NeZero n] (Z : Finset (ZMod n)) :
    Z ∈ validAbsentRightSets n l N ↔
      IsValidAbsentRightSet Z ∧ 2 * Z.card = l ∧ (Z.filter fun u ↦ u + 1 ∈ Z).card = N := by
  simp [validAbsentRightSets]

/-- Exact bijection count between `validBondSetsWalkSum n l N (2 * n)` and
`validAbsentRightSets n l N`. -/
theorem card_validBondSetsWalkSum_two_eq_card_validAbsentRightSets
    {n l N : ℕ} [NeZero n] (hn : 3 < n) :
    (validBondSetsWalkSum n l N (2 * n)).card = (validAbsentRightSets n l N).card := by
  refine Finset.card_bij (fun B _ ↦ absentRightSet B) ?_ ?_ ?_
  · intro B hB
    obtain ⟨hBv, hsum⟩ := (mem_validBondSetsWalkSum_iff B).mp hB
    obtain ⟨hcard, hbal, hrep⟩ := (mem_validBondSets_iff B).mp hBv
    obtain ⟨hvalid, _, hcardZ, hrepZ⟩ := balanced_walkSum_two_mul_absentRightSet_props hn hbal hsum
    exact (mem_validAbsentRightSets_iff _).mpr
      ⟨hvalid, hcardZ.symm.trans hcard, hrepZ.symm.trans hrep⟩
  · intro B₁ hB₁ B₂ hB₂ heq
    obtain ⟨hBv₁, hsum₁⟩ := (mem_validBondSetsWalkSum_iff B₁).mp hB₁
    obtain ⟨_, hbal₁, _⟩ := (mem_validBondSets_iff B₁).mp hBv₁
    obtain ⟨hBv₂, hsum₂⟩ := (mem_validBondSetsWalkSum_iff B₂).mp hB₂
    obtain ⟨_, hbal₂, _⟩ := (mem_validBondSets_iff B₂).mp hBv₂
    rw [(balanced_walkSum_two_mul_absentRightSet_props hn hbal₁ hsum₁).2.1,
      (balanced_walkSum_two_mul_absentRightSet_props hn hbal₂ hsum₂).2.1, heq]
  · intro Z hZ
    obtain ⟨hvalid, hcardZ, hrepZ⟩ := (mem_validAbsentRightSets_iff Z).mp hZ
    rw [isValidAbsentRightSet_def] at hvalid
    let B := bondSetOfAbsentRight n Z
    have habs : absentRightSet B = Z := absentRightSet_bondSetOfAbsentRight hn Z
    have h2 : ∀ v : ZMod n,
        indLeft B v + indRight B v + indRight B (v - 1) + indRight B (v - 2) = 2 := fun v ↦ by
      simp only [B, indLeft_def, indRight_def, mem_bondSetOfAbsentRight_left hn,
        mem_bondSetOfAbsentRight_right hn]
      have hv := hvalid v; have hwdef := windowAbsentCount_def Z v
      split_ifs at hwdef ⊢ <;> omega
    obtain ⟨hbal, hsum⟩ := (balanced_walkSum_two_mul_iff hn B).mpr h2
    obtain ⟨_, _, hcardB, hrepB⟩ := balanced_walkSum_two_mul_absentRightSet_props hn hbal hsum
    rw [habs] at hcardB hrepB
    exact ⟨B, (mem_validBondSetsWalkSum_iff B).mpr
      ⟨(mem_validBondSets_iff B).mpr ⟨hcardB.trans hcardZ, hbal, hrepB.trans hrepZ⟩, hsum⟩, habs⟩

end Papers.arxiv_2107_13051
