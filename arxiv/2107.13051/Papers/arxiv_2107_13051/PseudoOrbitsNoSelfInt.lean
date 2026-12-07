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

public import Papers.arxiv_2107_13051.SecondFamilyBonds
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Rat.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Self-Intersection-Free Pseudo Orbits on $C_n^+(1, 3)$

Formalizes the Category-3 vertex-pair progression and the exact
enumeration of self-intersection-free pseudo orbits and primitive pseudo orbits of length
$0 < l \le n$ on $C_n^+(1, 3)$ ($n > 3$) from Section 4.2 of Engelthaler, Hellerman, and Hudgins
(`arXiv:2107.13051v2`), building on the walk-sum trichotomy and absent-arc-$3$ characterization in
`SecondFamilyBonds.lean`.

All proofs hold under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2107_13051.IsCategoryThreePair`,
  `Papers.arxiv_2107_13051.isCategoryThreePair_iff_mem_absentRightSet`,
  `Papers.arxiv_2107_13051.categoryThreePair_progression`
- `Papers.arxiv_2107_13051.card_pseudoOrbits_noSelfIntersection_secondFamily`,
  `Papers.arxiv_2107_13051.card_primitivePseudoOrbits_noSelfIntersection_secondFamily`

## Source correspondence

- `arXiv:2107.13051` (`arXiv:2107.13051v2`, Section 4.2, lines 700–838):
  - `\label{thm:numPsOnoselfintsecondfamily}` (lines 704–837):
    `card_pseudoOrbits_noSelfIntersection_secondFamily` and
    `card_primitivePseudoOrbits_noSelfIntersection_secondFamily`.
  - `\label{fig:bondselection}` (lines 759–798): `IsCategoryThreePair`,
    `isCategoryThreePair_iff_mem_absentRightSet`, `categoryThreePair_progression`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2107_13051

/-! ### 1. Category-3 Vertex-Pair Progression -/

/-- A consecutive vertex pair `(v₀, v₀ + 1)` is of Category 3 in `B` if both `v₀` and `v₀ + 1`
appear once as origins in `B` while `(v₀, v₀ + 1) ∉ B`. -/
def IsCategoryThreePair {n : ℕ} (B : Finset (Bond (Digraph.twoArcCirculant n 1 3)))
    (v₀ : ZMod n) : Prop :=
  (B.val.map Bond.origin).count v₀ = 1 ∧
    (B.val.map Bond.origin).count (v₀ + 1) = 1 ∧
    twoArcBondLeft v₀ ∉ B

theorem isCategoryThreePair_def {n : ℕ} (B : Finset (Bond (Digraph.twoArcCirculant n 1 3)))
    (v₀ : ZMod n) :
    IsCategoryThreePair B v₀ =
      ((B.val.map Bond.origin).count v₀ = 1 ∧
        (B.val.map Bond.origin).count (v₀ + 1) = 1 ∧
        twoArcBondLeft v₀ ∉ B) := by
  rfl

theorem isCategoryThreePair_iff {n : ℕ} (B : Finset (Bond (Digraph.twoArcCirculant n 1 3)))
    (v₀ : ZMod n) :
    IsCategoryThreePair B v₀ ↔
      (B.val.map Bond.origin).count v₀ = 1 ∧
        (B.val.map Bond.origin).count (v₀ + 1) = 1 ∧
        twoArcBondLeft v₀ ∉ B := by
  rfl

/-- In a self-intersection-free balanced bond set `B` with walk sum `2 * n`, `(v₀, v₀ + 1)` is a
Category-3 pair if and only if `v₀ - 1 ∈ absentRightSet B`. -/
theorem isCategoryThreePair_iff_mem_absentRightSet {n l : ℕ} [NeZero n] (hn : 3 < n)
    {B : Finset (Bond (Digraph.twoArcCirculant n 1 3))}
    (hB : B ∈ validBondSetsWalkSum n l 0 (2 * n)) (v₀ : ZMod n) :
    IsCategoryThreePair B v₀ ↔ v₀ - 1 ∈ absentRightSet B := by
  obtain ⟨hBv, hsum⟩ := (mem_validBondSetsWalkSum_iff B).mp hB
  obtain ⟨_, hbal, hrep0⟩ := (mem_validBondSets_iff B).mp hBv
  have h2 := (balanced_walkSum_two_mul_iff hn B).mp ⟨hbal, hsum⟩
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hrep0
  have hle1 : ∀ v : ZMod n, indLeft B v + indRight B v ≤ 1 := fun v ↦ by
    have hle2 := origin_count_le_two_one_three hn B v
    rw [origin_count_eq_indLeft_add_indRight hn] at hle2
    by_contra hgt
    have hc2 : (B.val.map Bond.origin).count v = 2 := by
      rw [origin_count_eq_indLeft_add_indRight hn]; omega
    exact hrep0 (Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (by omega))) hc2
  rw [isCategoryThreePair_iff, origin_count_eq_indLeft_add_indRight hn,
    origin_count_eq_indLeft_add_indRight hn, mem_absentRightSet_iff]
  have hv0 := h2 v₀
  have hv1 := h2 (v₀ + 1)
  have e1 : v₀ + 1 - 1 = v₀ := by ring
  have e2 : v₀ + 1 - 2 = v₀ - 1 := by ring
  rw [e1, e2] at hv1
  have hb0 := hle1 v₀; have hb1 := hle1 (v₀ + 1)
  have r0 := indRight_le_one B v₀; have rm2 := indRight_le_one B (v₀ - 2)
  have dL0 := indLeft_def B v₀
  have dRm1 := indRight_def B (v₀ - 1)
  by_cases hRm1 : twoArcBondRight (v₀ - 1) ∈ B
  · simp only [hRm1, ↓reduceIte, not_true_eq_false, iff_false] at dRm1 ⊢
    rintro ⟨_, _, hnotL0⟩; simp only [hnotL0, ↓reduceIte] at dL0; omega
  · have hnotL0 : twoArcBondLeft v₀ ∉ B := fun hL0 ↦ by
      simp only [hL0, hRm1, ↓reduceIte] at dL0 dRm1; omega
    simp only [hRm1, hnotL0, ↓reduceIte, not_false_eq_true, and_true, iff_true] at dL0 dRm1 ⊢
    exact ⟨by omega, by omega⟩

/-- Category-3 vertex-pair progression: at any Category-3 pair `(v₀, v₀ + 1)`,
`(v₀, v₀ + 3) ∈ B`, and either `(v₀ + 1, v₀ + 2) ∈ B` advancing to the Category-3 pair
`(v₀ + 2, v₀ + 3)` (step `+2`), or `(v₀ + 1, v₀ + 4) ∈ B` skipping `v₀ + 2` and advancing to the
Category-3 pair `(v₀ + 3, v₀ + 4)` (step `+3`). -/
theorem categoryThreePair_progression {n l : ℕ} [NeZero n] (hn : 3 < n)
    {B : Finset (Bond (Digraph.twoArcCirculant n 1 3))}
    (hB : B ∈ validBondSetsWalkSum n l 0 (2 * n)) {v₀ : ZMod n}
    (hc : IsCategoryThreePair B v₀) :
    twoArcBondRight v₀ ∈ B ∧
      ((twoArcBondLeft (v₀ + 1) ∈ B ∧ twoArcBondRight (v₀ + 1) ∉ B ∧
          IsCategoryThreePair B (v₀ + 2)) ∨
        (twoArcBondRight (v₀ + 1) ∈ B ∧ twoArcBondLeft (v₀ + 1) ∉ B ∧
          (B.val.map Bond.origin).count (v₀ + 2) = 0 ∧ IsCategoryThreePair B (v₀ + 3))) := by
  rw [isCategoryThreePair_iff] at hc
  obtain ⟨hc0, hc1, hnotL0⟩ := hc
  rw [origin_count_eq_indLeft_add_indRight hn] at hc0 hc1
  have hR0 : twoArcBondRight v₀ ∈ B := by
    have dL := indLeft_def B v₀; have dR := indRight_def B v₀
    by_cases h : twoArcBondRight v₀ ∈ B <;> simp only [hnotL0, h, ↓reduceIte] at dL dR <;> omega
  refine ⟨hR0, ?_⟩
  obtain ⟨hBv, hsum⟩ := (mem_validBondSetsWalkSum_iff B).mp hB
  obtain ⟨_, hbal, _⟩ := (mem_validBondSets_iff B).mp hBv
  have h2 := (balanced_walkSum_two_mul_iff hn B).mp ⟨hbal, hsum⟩
  by_cases hL1 : twoArcBondLeft (v₀ + 1) ∈ B
  · left
    have hnotR1 : twoArcBondRight (v₀ + 1) ∉ B := by
      have dL := indLeft_def B (v₀ + 1); have dR := indRight_def B (v₀ + 1)
      intro hR1; simp only [hL1, hR1, ↓reduceIte] at dL dR; omega
    refine ⟨hL1, hnotR1, ?_⟩
    rw [isCategoryThreePair_iff_mem_absentRightSet hn hB, mem_absentRightSet_iff]
    rw [show v₀ + 2 - 1 = v₀ + 1 by ring]; exact hnotR1
  · right
    have hR1 : twoArcBondRight (v₀ + 1) ∈ B := by
      have dL := indLeft_def B (v₀ + 1); have dR := indRight_def B (v₀ + 1)
      by_contra hnotR1; simp only [hL1, hnotR1, ↓reduceIte] at dL dR; omega
    have hv2 := h2 (v₀ + 2)
    have e21 : v₀ + 2 - 1 = v₀ + 1 := by ring
    have e22 : v₀ + 2 - 2 = v₀ := by ring
    rw [e21, e22] at hv2
    have dR1 := indRight_def B (v₀ + 1); simp only [hR1, ↓reduceIte] at dR1
    have dR0 := indRight_def B v₀; simp only [hR0, ↓reduceIte] at dR0
    have hcnt2 : (B.val.map Bond.origin).count (v₀ + 2) = 0 := by
      rw [origin_count_eq_indLeft_add_indRight hn]; omega
    have hnotR2 : twoArcBondRight (v₀ + 2) ∉ B := by
      intro hR2
      have dR2 := indRight_def B (v₀ + 2); simp only [hR2, ↓reduceIte] at dR2; omega
    refine ⟨hR1, hL1, hcnt2, ?_⟩
    rw [isCategoryThreePair_iff_mem_absentRightSet hn hB, mem_absentRightSet_iff]
    rw [show v₀ + 3 - 1 = v₀ + 2 by ring]; exact hnotR2

/-! ### 2. Double-Counting `validAbsentRightSets n l 0` and Main Enumeration Theorems -/

private lemma zmod_ne_zero_of_lt {n a : ℕ} (ha0 : 0 < a) (han : a < n) :
    ((a : ℕ) : ZMod n) ≠ 0 := fun h ↦ by
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt han, ZMod.val_zero] at hv; omega

private lemma card_validAbsentRightSets_zero_nat {n l : ℕ} [NeZero n] (hn : 3 < n)
    (hl0 : 0 < l) (hln : l ≤ n) :
    l * (validAbsentRightSets n l 0).card =
      2 * n * fracChoose (l : ℤ) 2 ((n : ℤ) - (l : ℤ)) 1 := by
  classical
  by_cases heven : (2 : ℤ) ∣ (l : ℤ)
  · have hmod : l % 2 = 0 := by obtain ⟨q, hq⟩ := heven; omega
    let k := l / 2
    have hlk : 2 * k = l := by omega
    have hk0 : 0 < k := by omega
    have hfc : fracChoose (l : ℤ) 2 ((n : ℤ) - (l : ℤ)) 1 = Nat.choose k (n - l) := by
      rw [fracChoose_eq_choose two_ne_zero one_ne_zero heven (one_dvd ((n : ℤ) - (l : ℤ)))
        (Nat.cast_nonneg l) (by omega)]
      have h1 : (l : ℤ).toNat / 2 = k := by simp [k]
      have h2 : ((n : ℤ) - (l : ℤ)).toNat / 1 = n - l := by
        have : ((n : ℤ) - (l : ℤ)).toNat = n - l := by omega
        simp [this]
      rw [h1, h2]
    rw [hfc]
    suffices hmark : k * (validAbsentRightSets n l 0).card = n * Nat.choose k (n - l) by
      calc l * (validAbsentRightSets n l 0).card
          = 2 * (k * (validAbsentRightSets n l 0).card) := by rw [← hlk]; ring
        _ = 2 * n * Nat.choose k (n - l) := by rw [hmark]; ring
    let VSet := validAbsentRightSets n l 0
    let Marked := Σ Z : VSet, { u : ZMod n // u ∈ Z.1 }
    have hcard_M1 : Fintype.card Marked = k * VSet.card := by
      rw [Fintype.card_sigma]
      have hf : ∀ Z : VSet, Fintype.card { u : ZMod n // u ∈ Z.1 } = k := fun Z ↦ by
        rw [Fintype.card_coe]; have := ((mem_validAbsentRightSets_iff Z.1).mp Z.2).2.1; omega
      simp [hf, mul_comm]
    let Param := ZMod n × (Finset.univ : Finset (Fin k)).powersetCard (n - l)
    have hcard_P : Fintype.card Param = n * Nat.choose k (n - l) := by
      rw [Fintype.card_prod, ZMod.card, Fintype.card_coe, Finset.card_powersetCard,
        Finset.card_univ, Fintype.card_fin]
    rw [← hcard_M1, ← hcard_P]
    let step : Finset (Fin k) → Fin k → ℕ := fun S i ↦ if i ∈ S then 3 else 2
    let pos : Finset (Fin k) → ℕ → ℕ := fun S m ↦
      ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.1 < m), step S i
    have hpos_zero : ∀ S, pos S 0 = 0 := fun S ↦ by simp [pos]
    have hpos_succ : ∀ S (m : ℕ) (hm : m < k), pos S (m + 1) = pos S m + step S ⟨m, hm⟩ :=
      fun S m hm ↦ by
        have hf : Finset.univ.filter (fun i : Fin k ↦ i.1 < m + 1) =
            insert ⟨m, hm⟩ (Finset.univ.filter (fun i : Fin k ↦ i.1 < m)) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]; omega
        dsimp [pos]; rw [hf, Finset.sum_insert (by simp)]; ring
    have hpos_end : ∀ (S : Finset (Fin k)), S.card = n - l → pos S k = n := fun S hSc ↦ by
      have hf : Finset.univ.filter (fun i : Fin k ↦ i.1 < k) = Finset.univ := by ext i; simp
      dsimp [pos]; rw [hf]
      have h1 : ∀ i : Fin k, step S i = 2 + (if i ∈ S then 1 else 0) := fun i ↦ by
        dsimp [step]; split_ifs <;> omega
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_boole]
      simp [Fintype.card_fin, hSc]; omega
    have hpos_diff : ∀ (S : Finset (Fin k)), S.card = n - l →
        ∀ {a b : ℕ}, a < b → b ≤ k → 2 * (b - a) ≤ pos S b - pos S a := by
      intro S _ a b hab hbk; induction b with
      | zero => omega
      | succ b ih =>
        rw [hpos_succ S b (by omega)]
        have hst : 2 ≤ step S ⟨b, by omega⟩ := by dsimp [step]; split_ifs <;> omega
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hab) with hab' | rfl
        · have := ih hab' (by omega); omega
        · omega
    let toMarked : Param → Marked := fun ⟨u₀, S, hS⟩ ↦
      have hSc : S.card = n - l := (Finset.mem_powersetCard.mp hS).2
      let emb : Fin k → ZMod n := fun i ↦ u₀ + (pos S i.1 : ZMod n)
      let Z := Finset.univ.image emb
      have hpos_lt : ∀ i : Fin k, pos S i.1 + 2 ≤ n := fun i ↦ by
        have := hpos_diff S hSc i.2 le_rfl; have := hpos_end S hSc; omega
      have hinj : Function.Injective emb := fun i j hij ↦ by
        rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
        · have hd := hpos_diff S hSc hlt j.2.le; have hj := hpos_lt j
          exact (zmod_ne_zero_of_lt (n := n) (a := pos S j.1 - pos S i.1) (by omega) (by omega)
            (by rw [Nat.cast_sub (by omega)]; dsimp [emb] at hij; linear_combination -hij)).elim
        · exact Fin.ext heq
        · have hd := hpos_diff S hSc hgt i.2.le; have hi := hpos_lt i
          exact (zmod_ne_zero_of_lt (n := n) (a := pos S i.1 - pos S j.1) (by omega) (by omega)
            (by rw [Nat.cast_sub (by omega)]; dsimp [emb] at hij; linear_combination hij)).elim
      have hno_adj : ∀ u ∈ Z, u + 1 ∉ Z := by
        intro u hu hu1
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hu1
        rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
        · have hd := hpos_diff S hSc hlt j.2.le; have hj_lt := hpos_lt j
          exact zmod_ne_zero_of_lt (n := n) (a := pos S j.1 - pos S i.1 - 1) (by omega) (by omega)
            (by
              rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
              dsimp [emb] at hj; linear_combination hj)
        · exact zmod_ne_zero_of_lt (n := n) (a := 1) (by omega) (by omega) (by
            have hij : emb j = emb i := by rw [Fin.ext heq]
            push_cast; linear_combination hij - hj)
        · have hd := hpos_diff S hSc hgt i.2.le; have hi_lt := hpos_lt i
          exact zmod_ne_zero_of_lt (n := n) (a := n - 1 - (pos S i.1 - pos S j.1))
            (by omega) (by omega) (by
              rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega),
                ZMod.natCast_self, Nat.cast_one]
              dsimp [emb] at hj; linear_combination hj)
      have hvalid : IsValidAbsentRightSet Z := by
        rw [isValidAbsentRightSet_def]; intro v
        rw [windowAbsentCount_def]; refine ⟨?_, ?_⟩
        · let r := (v - u₀).val
          have hr_lt : r < pos S k := by rw [hpos_end S hSc]; exact ZMod.val_lt _
          have hex : ∃ m < k, pos S m ≤ r ∧ r < pos S (m + 1) := by
            by_contra hno
            have hall : ∀ m ≤ k, pos S m ≤ r := fun m hm ↦ by
              induction m with
              | zero => rw [hpos_zero]; exact Nat.zero_le _
              | succ m ih =>
                have hle_m := ih (by omega)
                exact le_of_not_gt fun hgt ↦ hno ⟨m, by omega, hle_m, hgt⟩
            exact lt_irrefl r (hr_lt.trans_le (hall k le_rfl))
          obtain ⟨m, hm, hle_r, hlt_r⟩ := hex
          rw [hpos_succ S m hm] at hlt_r
          have hstep3 : step S ⟨m, hm⟩ ≤ 3 := by dsimp [step]; split_ifs <;> omega
          have hmem_m : emb ⟨m, hm⟩ ∈ Z := Finset.mem_image_of_mem _ (Finset.mem_univ _)
          have hdiff_r : v - emb ⟨m, hm⟩ = ((r - pos S m : ℕ) : ZMod n) := by
            rw [Nat.cast_sub hle_r]
            have hr_cast : (r : ZMod n) = v - u₀ := ZMod.natCast_zmod_val (v - u₀)
            dsimp [emb]; rw [hr_cast]; ring
          have hcases : r - pos S m = 0 ∨ r - pos S m = 1 ∨ r - pos S m = 2 := by omega
          rcases hcases with h0 | h1 | h2
          · have hv_eq : v = emb ⟨m, hm⟩ := by
              rw [h0, Nat.cast_zero] at hdiff_r; exact sub_eq_zero.mp hdiff_r
            rw [hv_eq]; simp only [hmem_m, ↓reduceIte]; omega
          · have hv_eq : v - 1 = emb ⟨m, hm⟩ := by
              rw [h1, Nat.cast_one] at hdiff_r; linear_combination hdiff_r
            rw [hv_eq]; simp only [hmem_m, ↓reduceIte]; omega
          · have hv_eq : v - 2 = emb ⟨m, hm⟩ := by
              rw [h2] at hdiff_r; push_cast at hdiff_r; linear_combination hdiff_r
            rw [hv_eq]; simp only [hmem_m, ↓reduceIte]; omega
        · by_cases hv1 : v - 1 ∈ Z
          · have hnot0 : v ∉ Z := by have := hno_adj (v - 1) hv1; convert this using 2; ring
            have hnot2 : v - 2 ∉ Z := fun hm2 ↦
              hno_adj (v - 2) hm2 (by convert hv1 using 1; ring)
            simp [hv1, hnot0, hnot2]
          · split_ifs <;> omega
      have hZcard : Z.card = k := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
      ⟨⟨Z, (mem_validAbsentRightSets_iff Z).mpr ⟨hvalid, by omega, by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; exact hno_adj⟩⟩,
        ⟨u₀, Finset.mem_image.mpr ⟨⟨0, hk0⟩, Finset.mem_univ _, by simp [emb, hpos_zero]⟩⟩⟩
    refine (Fintype.card_of_bijective (f := toMarked) ⟨?_, ?_⟩).symm
    · rintro ⟨u₁, S₁, hS₁⟩ ⟨u₂, S₂, hS₂⟩ heq
      have hu_eq : u₁ = u₂ := congrArg (fun x : Marked ↦ x.2.1) heq
      subst hu_eq
      have hZ_eq : (toMarked ⟨u₁, S₁, hS₁⟩).1.1 = (toMarked ⟨u₁, S₂, hS₂⟩).1.1 :=
        congrArg (fun x : Marked ↦ x.1.1) heq
      have hSc₁ : S₁.card = n - l := (Finset.mem_powersetCard.mp hS₁).2
      have hSc₂ : S₂.card = n - l := (Finset.mem_powersetCard.mp hS₂).2
      have hinj_val : Function.Injective (fun u : ZMod n ↦ (u - u₁).val) :=
        fun a b h ↦ sub_left_inj.mp (ZMod.val_injective n h)
      have hpos_eq : ∀ (S : Finset (Fin k)) (hS : S ∈ Finset.univ.powersetCard (n - l)),
          (fun i : Fin k ↦ pos S i.1) =
            ((toMarked ⟨u₁, S, hS⟩).1.1.image (fun u ↦ (u - u₁).val)).orderEmbOfFin (by
              rw [Finset.card_image_of_injective _ hinj_val]
              have := ((mem_validAbsentRightSets_iff _).mp (toMarked ⟨u₁, S, hS⟩).1.2).2.1
              omega) := fun S hS ↦ by
        have hSc : S.card = n - l := (Finset.mem_powersetCard.mp hS).2
        apply Finset.orderEmbOfFin_unique
        · intro i; rw [Finset.mem_image]
          refine ⟨u₁ + (pos S i.1 : ZMod n), Finset.mem_image_of_mem _ (Finset.mem_univ i), ?_⟩
          have hlt : pos S i.1 < n := by
            have := hpos_diff S hSc i.2 le_rfl; have := hpos_end S hSc; omega
          simp [ZMod.val_natCast_of_lt hlt]
        · intro i j hij; dsimp only; have := hpos_diff S hSc hij j.2.le; omega
      have hfun_eq : (fun i : Fin k ↦ pos S₁ i.1) = (fun i : Fin k ↦ pos S₂ i.1) := by
        rw [hpos_eq S₁ hS₁, hpos_eq S₂ hS₂]; congr 1; simp [hZ_eq]
      refine Prod.ext rfl (Subtype.ext (Finset.ext fun i ↦ ?_))
      have hstep_eq : step S₁ i = step S₂ i := by
        have hp0 := congrFun hfun_eq i
        have s1 := hpos_succ S₁ i.1 i.2; rw [Fin.eta] at s1
        have s2 := hpos_succ S₂ i.1 i.2; rw [Fin.eta] at s2
        by_cases hi1 : i.1 + 1 < k
        · have hp1 := congrFun hfun_eq ⟨i.1 + 1, hi1⟩; simp only at hp1; omega
        · have hieq : i.1 + 1 = k := by omega
          rw [hieq, hpos_end S₁ hSc₁] at s1; rw [hieq, hpos_end S₂ hSc₂] at s2; omega
      dsimp [step] at hstep_eq
      by_cases h1 : i ∈ S₁ <;> by_cases h2 : i ∈ S₂ <;>
        simp only [h1, h2, ↓reduceIte] at hstep_eq ⊢ <;> omega
    · rintro ⟨⟨Z, hZ⟩, ⟨u₀, hu₀⟩⟩
      obtain ⟨hvalid, hZc2, hZno⟩ := (mem_validAbsentRightSets_iff Z).mp hZ
      rw [isValidAbsentRightSet_def] at hvalid
      have hZcard : Z.card = k := by omega
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hZno
      let T : Finset ℕ := Z.image (fun u ↦ (u - u₀).val)
      have hinj_val : Function.Injective (fun u : ZMod n ↦ (u - u₀).val) :=
        fun a b h ↦ sub_left_inj.mp (ZMod.val_injective n h)
      have hTcard : T.card = k := by rw [Finset.card_image_of_injective _ hinj_val, hZcard]
      have h0T : 0 ∈ T := Finset.mem_image.mpr ⟨u₀, hu₀, by simp⟩
      have hT_lt : ∀ t ∈ T, t < n := fun t ht ↦ by
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp ht; exact ZMod.val_lt _
      have hT_mem_iff : ∀ t < n, t ∈ T ↔ u₀ + (t : ZMod n) ∈ Z := fun t ht ↦ by
        simp only [T, Finset.mem_image]; constructor
        · rintro ⟨u, hu, hval⟩
          have : u - u₀ = (t : ZMod n) := by rw [← hval, ZMod.natCast_zmod_val]
          convert hu using 1; linear_combination -this
        · intro hu; exact ⟨u₀ + (t : ZMod n), hu, by simp [ZMod.val_natCast_of_lt ht]⟩
      let e := T.orderEmbOfFin hTcard
      have he0 : e ⟨0, hk0⟩ = 0 := by
        rw [Finset.orderEmbOfFin_zero hTcard hk0]
        exact le_antisymm (Finset.min'_le T 0 h0T) (Nat.zero_le _)
      let pos' : ℕ → ℕ := fun m ↦ if hm : m < k then e ⟨m, hm⟩ else n
      have hpos'_diff : ∀ i : Fin k, 2 ≤ pos' (i.1 + 1) - pos' i.1 ∧
          pos' (i.1 + 1) - pos' i.1 ≤ 3 := fun i ↦ by
        have hei_mem : e i ∈ T := Finset.orderEmbOfFin_mem T hTcard i
        have hei_lt : e i < n := hT_lt _ hei_mem
        have hei_Z : u₀ + (e i : ZMod n) ∈ Z := (hT_mem_iff (e i) hei_lt).mp hei_mem
        have hpos'_i : pos' i.1 = e i := by simp [pos', i.2]
        have hgt : e i < pos' (i.1 + 1) := by
          dsimp [pos']; split_ifs with hi1
          · exact e.strictMono (by simp [Fin.lt_def])
          · exact hei_lt
        have hge2 : 2 ≤ pos' (i.1 + 1) - e i := by
          by_contra hlt2
          have heq1 : pos' (i.1 + 1) = e i + 1 := by omega
          dsimp [pos'] at heq1; split_ifs at heq1 with hi1
          · have hmem1 : e ⟨i.1 + 1, hi1⟩ ∈ T := Finset.orderEmbOfFin_mem T hTcard _
            rw [heq1] at hmem1
            exact hZno hei_Z (by
              convert (hT_mem_iff (e i + 1) (hT_lt _ hmem1)).mp hmem1 using 1; push_cast; ring)
          · have hz_m1 : u₀ - 1 ∈ Z := by
              have hcast : ((n - 1 : ℕ) : ZMod n) = -1 := by
                rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub, Nat.cast_one]
              have : e i = n - 1 := by omega
              rw [this, hcast] at hei_Z; convert hei_Z using 1; ring
            exact hZno hz_m1 (by convert hu₀ using 1; ring)
        have hle3 : pos' (i.1 + 1) - e i ≤ 3 := by
          by_contra hgt3
          have hlt4 : e i + 3 < pos' (i.1 + 1) := by omega
          have hno_between : ∀ x, e i < x → x < pos' (i.1 + 1) → x ∉ T := fun x hx1 hx2 hxT ↦ by
            have hxr : x ∈ Set.range e := by rwa [Finset.range_orderEmbOfFin]
            obtain ⟨j, rfl⟩ := hxr
            by_cases hji : j ≤ i
            · exact lt_irrefl _ (hx1.trans_le (e.monotone hji))
            · have hij1 : i.1 + 1 ≤ j.1 := by rw [Fin.le_def] at hji; omega
              dsimp [pos'] at hx2; split_ifs at hx2 with hi1
              · exact lt_irrefl _ (hx2.trans_le (e.monotone hij1))
              · omega
          have hpos'_le_n : pos' (i.1 + 1) ≤ n := by
            dsimp [pos']; split_ifs with hi1
            · exact (hT_lt _ (Finset.orderEmbOfFin_mem T hTcard _)).le
            · exact le_rfl
          let v := u₀ + ((e i + 3 : ℕ) : ZMod n)
          have hv0 : v ∉ Z := fun h ↦
            hno_between _ (by omega) hlt4 ((hT_mem_iff (e i + 3) (by omega)).mpr h)
          have hv1 : v - 1 ∉ Z := fun h ↦
            hno_between _ (by omega) (by omega) ((hT_mem_iff (e i + 2) (by omega)).mpr
              (by convert h using 1; dsimp only [v]; push_cast; ring))
          have hv2 : v - 2 ∉ Z := fun h ↦
            hno_between _ (by omega) (by omega) ((hT_mem_iff (e i + 1) (by omega)).mpr
              (by convert h using 1; dsimp only [v]; push_cast; ring))
          have h1 := (hvalid v).1; rw [windowAbsentCount_def] at h1; simp [hv0, hv1, hv2] at h1
        rw [hpos'_i]; exact ⟨hge2, hle3⟩
      let S : Finset (Fin k) := Finset.univ.filter fun i ↦ pos' (i.1 + 1) - pos' i.1 = 3
      have hstep_eq : ∀ i : Fin k, step S i = pos' (i.1 + 1) - pos' i.1 := fun i ↦ by
        have := hpos'_diff i; dsimp [step, S]; simp only [Finset.mem_filter, Finset.mem_univ,
          true_and]; split_ifs <;> omega
      have hpos_eq' : ∀ m ≤ k, pos S m = pos' m := fun m hm ↦ by
        induction m with
        | zero =>
          rw [hpos_zero]; simp [pos', hk0, he0]
        | succ m ih =>
          rw [hpos_succ S m (by omega), ih (by omega), hstep_eq ⟨m, by omega⟩]
          have hd := (hpos'_diff ⟨m, by omega⟩).1; simp only at hd ⊢; omega
      have hSc : S.card = n - l := by
        have hsum_n : ∑ i : Fin k, step S i = n := by
          have hf : Finset.univ.filter (fun i : Fin k ↦ i.1 < k) = Finset.univ := by ext i; simp
          have hp := hpos_eq' k le_rfl
          simpa [pos, pos', hf] using hp
        have h1 : ∀ i : Fin k, step S i = 2 + (if i ∈ S then 1 else 0) := fun i ↦ by
          dsimp [step]; split_ifs <;> omega
        simp_rw [h1, Finset.sum_add_distrib, Finset.sum_boole] at hsum_n
        simp [Fintype.card_fin] at hsum_n; omega
      have hmk_eq : ∀ {x y : Marked}, x.1.1 = y.1.1 → x.2.1 = y.2.1 → x = y := by
        rintro ⟨⟨_, _⟩, ⟨_, _⟩⟩ ⟨⟨_, _⟩, ⟨_, _⟩⟩ rfl rfl; rfl
      refine ⟨⟨u₀, S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hSc⟩⟩,
        hmk_eq (Finset.ext fun u ↦ ?_) rfl⟩
      change u ∈ (Finset.univ.image fun i : Fin k ↦ u₀ + (pos S i.1 : ZMod n)) ↔ u ∈ Z
      rw [Finset.mem_image]; constructor
      · rintro ⟨i, _, rfl⟩
        rw [hpos_eq' i.1 i.2.le]; simp only [pos', i.2, ↓reduceDIte]
        have hmemT := Finset.orderEmbOfFin_mem T hTcard i
        exact (hT_mem_iff (e i) (hT_lt _ hmemT)).mp hmemT
      · intro hu
        have hmemT : (u - u₀).val ∈ T := Finset.mem_image_of_mem _ hu
        have hxr : (u - u₀).val ∈ Set.range e := by rwa [Finset.range_orderEmbOfFin]
        obtain ⟨i, hi⟩ := hxr
        refine ⟨i, Finset.mem_univ i, ?_⟩
        rw [hpos_eq' i.1 i.2.le]; simp only [pos', i.2, ↓reduceDIte, hi, ZMod.natCast_zmod_val]
        ring
  · rw [fracChoose_of_not_dvd_left heven, mul_zero]
    have hempty : validAbsentRightSets n l 0 = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro Z hZ
      have hZc := ((mem_validAbsentRightSets_iff Z).mp hZ).2.1
      exact heven ⟨Z.card, by omega⟩
    simp [hempty]

/-- Exact rational count of self-intersection-free pseudo orbits of length `0 < l ≤ n` on
`C_n^+(1, 3)` (`3 < n`). -/
theorem card_pseudoOrbits_noSelfIntersection_secondFamily
    {n l : ℕ} [NeZero n] (hn : 3 < n) (hl0 : 0 < l) (hln : l ≤ n) :
    (Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant n 1 3) //
      p.length = l ∧ p.NoSelfIntersection } : ℚ) =
      if l < n then
        ((n : ℚ) / (l : ℚ)) * (fracChoose (l : ℤ) 1 ((n : ℤ) - (l : ℤ)) 2 : ℚ) +
          ((2 * (n : ℚ)) / (l : ℚ)) * (fracChoose (l : ℤ) 2 ((n : ℤ) - (l : ℤ)) 1 : ℚ)
      else if Odd n then 2 else 4 := by
  rw [card_pseudoOrbits_noSelfIntersection_eq_card_validBondSets hn,
    card_validBondSets_eq_sum_walkSums hn hl0 hln,
    card_validBondSetsWalkSum_two_eq_card_validAbsentRightSets hn]
  have hl_ne : (l : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hl0.ne'
  have h1_nat := card_validBondSetsWalkSum_one_zero hn hl0 hln
  have h1_rat : ((validBondSetsWalkSum n l 0 n).card : ℚ) =
      ((n : ℚ) / (l : ℚ)) * (fracChoose (l : ℤ) 1 ((n : ℤ) - (l : ℤ)) 2 : ℚ) := by
    have hq : (l : ℚ) * ((validBondSetsWalkSum n l 0 n).card : ℚ) =
        (n : ℚ) * (fracChoose (l : ℤ) 1 ((n : ℤ) - (l : ℤ)) 2 : ℚ) := by exact_mod_cast h1_nat
    field_simp [hl_ne]; linarith
  have h2_nat := card_validAbsentRightSets_zero_nat hn hl0 hln
  have h2_rat : ((validAbsentRightSets n l 0).card : ℚ) =
      ((2 * (n : ℚ)) / (l : ℚ)) * (fracChoose (l : ℤ) 2 ((n : ℤ) - (l : ℤ)) 1 : ℚ) := by
    have hq : (l : ℚ) * ((validAbsentRightSets n l 0).card : ℚ) =
        2 * (n : ℚ) * (fracChoose (l : ℤ) 2 ((n : ℤ) - (l : ℤ)) 1 : ℚ) := by
      exact_mod_cast h2_nat
    field_simp [hl_ne]; linarith
  split_ifs with hlt hodd
  · rw [card_validBondSetsWalkSum_three_of_lt hn hlt, add_zero, Nat.cast_add, h1_rat, h2_rat]
  · have hln_eq : l = n := by omega
    subst hln_eq
    rw [card_validBondSetsWalkSum_three_full hn]
    push_cast
    rw [h1_rat, h2_rat, sub_self, div_self hl_ne]
    have hfc1 : fracChoose (l : ℤ) 1 0 2 = 1 := by
      rw [fracChoose_eq_choose one_ne_zero two_ne_zero (one_dvd (l : ℤ)) (dvd_zero 2)
        (Nat.cast_nonneg l) le_rfl]
      simp
    have hndvd2 : ¬ ((2 : ℤ) ∣ (l : ℤ)) := by obtain ⟨m, rfl⟩ := hodd; intro ⟨q, hq⟩; omega
    rw [hfc1, fracChoose_of_not_dvd_left hndvd2]; norm_num
  · have hln_eq : l = n := by omega
    subst hln_eq
    rw [card_validBondSetsWalkSum_three_full hn]
    push_cast
    rw [h1_rat, h2_rat, sub_self, div_self hl_ne]
    have hfc1 : fracChoose (l : ℤ) 1 0 2 = 1 := by
      rw [fracChoose_eq_choose one_ne_zero two_ne_zero (one_dvd (l : ℤ)) (dvd_zero 2)
        (Nat.cast_nonneg l) le_rfl]
      simp
    have heven : Even l := Nat.not_odd_iff_even.mp hodd
    have hdvd2 : (2 : ℤ) ∣ (l : ℤ) := by obtain ⟨m, rfl⟩ := heven; exact ⟨m, by push_cast; ring⟩
    have hfc2 : fracChoose (l : ℤ) 2 0 1 = 1 := by
      rw [fracChoose_eq_choose two_ne_zero one_ne_zero hdvd2 (dvd_zero 1)
        (Nat.cast_nonneg l) le_rfl]
      simp
    have hdiv2 : (2 * (l : ℚ)) / (l : ℚ) = 2 := by field_simp [hl_ne]
    rw [hfc1, hfc2, hdiv2]; norm_num

/-- Exact rational count of primitive self-intersection-free pseudo orbits of length `0 < l ≤ n`
on `C_n^+(1, 3)` (`3 < n`). -/
theorem card_primitivePseudoOrbits_noSelfIntersection_secondFamily
    {n l : ℕ} [NeZero n] (hn : 3 < n) (hl0 : 0 < l) (hln : l ≤ n) :
    (Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant n 1 3) //
      p.length = l ∧ p.IsPrimitive ∧ p.NoSelfIntersection } : ℚ) =
      if l < n then
        ((n : ℚ) / (l : ℚ)) * (fracChoose (l : ℤ) 1 ((n : ℤ) - (l : ℤ)) 2 : ℚ) +
          ((2 * (n : ℚ)) / (l : ℚ)) * (fracChoose (l : ℤ) 2 ((n : ℤ) - (l : ℤ)) 1 : ℚ)
      else if Odd n then 2 else 4 := by
  let e : { p : PseudoOrbit (Digraph.twoArcCirculant n 1 3) //
      p.length = l ∧ p.IsPrimitive ∧ p.NoSelfIntersection } ≃
      { p : PseudoOrbit (Digraph.twoArcCirculant n 1 3) //
        p.length = l ∧ p.NoSelfIntersection } :=
    { toFun := fun p ↦ ⟨p.1, p.2.1, p.2.2.2⟩
      invFun := fun p ↦ ⟨p.1, p.2.1, p.2.2.isPrimitive, p.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e, card_pseudoOrbits_noSelfIntersection_secondFamily hn hl0 hln]

end Papers.arxiv_2107_13051
