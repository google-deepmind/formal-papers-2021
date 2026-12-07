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
public import Mathlib.Data.Rat.Defs

import Papers.arxiv_2107_13051.PseudoOrbitsNoSelfInt
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Pseudo Orbits with `N > 0` 2-Encounters of Length Zero on $C_n^+(1, 3)$

Formalizes Proposition 4.5, Corollary 4.6, and Appendix B / Table 2 verification witnesses on
$C_n^+(1, 3)$
($n > 3$) from Section 4.2 and Appendix B of Engelthaler, Hellerman, and Hudgins
(`arXiv:2107.13051v2`), building on `SecondFamilyBonds.lean` and `PseudoOrbitsNoSelfInt.lean`.

All proofs hold under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2107_13051.card_pseudoOrbits_twoEncounters_secondFamily`,
  `Papers.arxiv_2107_13051.card_primitivePseudoOrbits_twoEncounters_secondFamily`
- `Papers.arxiv_2107_13051.max_twoEncounters_secondFamily`,
  `Papers.arxiv_2107_13051.max_twoEncounters_secondFamily_nat`
- `Papers.arxiv_2107_13051.appendixB_secondFamily_counts`,
  `Papers.arxiv_2107_13051.appendixB_n6_l6_geOneEncounter_witness`

## Source correspondence

- `arXiv:2107.13051` (`arXiv:2107.13051v2`, Section 4.2 & Appendix B):
  - Proposition 4.5 (`\label{thm:numPsOsecondfamily2enc,eq:numPsOsecondfamily2enc}`,
    lines 839–922): `card_pseudoOrbits_twoEncounters_secondFamily`,
    `card_primitivePseudoOrbits_twoEncounters_secondFamily`.
  - Corollary 4.6 (`\label{thm:max2enc}`, lines 924–940): `max_twoEncounters_secondFamily`,
    `max_twoEncounters_secondFamily_nat`.
  - Table 2 & Appendix B (lines 1059–1137 & 1466–2636): `appendixB_secondFamily_counts`,
    `appendixB_n6_l6_geOneEncounter_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2107_13051

/-! ### 1. Double-Counting `validAbsentRightSets n l N` for `N > 0` (Proposition 4.5) -/

private def twoEncGap {m : ℕ} (S₁ : Finset (Fin m)) (i : Fin m) : ℕ :=
  if i ∈ S₁ then 3 else 2

private def twoEncAStep {m : ℕ} (S₂ : Finset (Fin (m - 1))) (i : Fin m) : ℕ :=
  if h : i.1 < m - 1 then (if ⟨i.1, h⟩ ∈ S₂ then 1 else 0) else 1

private def twoEncWStep {m : ℕ} (S₁ : Finset (Fin m)) (S₂ : Finset (Fin (m - 1)))
    (i : Fin m) : ℕ :=
  twoEncGap S₁ i + twoEncAStep S₂ i

private def twoEncWPos {m : ℕ} (S₁ : Finset (Fin m)) (S₂ : Finset (Fin (m - 1)))
    (r : ℕ) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.1 < r), twoEncWStep S₁ S₂ i

private def twoEncTW {m : ℕ} (S₁ : Finset (Fin m)) (S₂ : Finset (Fin (m - 1))) : Finset ℕ :=
  Finset.univ.image (fun i : Fin m ↦ twoEncWPos S₁ S₂ i.1)

private def twoEncTA {m : ℕ} (S₁ : Finset (Fin m)) (S₂ : Finset (Fin (m - 1))) : Finset ℕ :=
  (Finset.univ.filter (fun i : Fin m ↦ twoEncAStep S₂ i = 1)).image
    (fun i : Fin m ↦ twoEncWPos S₁ S₂ i.1 + twoEncGap S₁ i)

private def twoEncT {m : ℕ} (S₁ : Finset (Fin m)) (S₂ : Finset (Fin (m - 1))) : Finset ℕ :=
  twoEncTW S₁ S₂ ∪ twoEncTA S₁ S₂

private def twoEncZof {n m : ℕ} (u₀ : ZMod n) (S₁ : Finset (Fin m))
    (S₂ : Finset (Fin (m - 1))) : Finset (ZMod n) :=
  (twoEncT S₁ S₂).image (fun t : ℕ ↦ (u₀ + 1) + (t : ZMod n))

private lemma twoEncGap_eq_two_or_three {m : ℕ} (S₁ : Finset (Fin m)) (i : Fin m) :
    twoEncGap S₁ i = 2 ∨ twoEncGap S₁ i = 3 := by
  dsimp [twoEncGap]; split_ifs <;> simp

private lemma twoEncGap_bounds {m : ℕ} (S₁ : Finset (Fin m)) (i : Fin m) :
    2 ≤ twoEncGap S₁ i ∧ twoEncGap S₁ i ≤ 3 := by
  rcases twoEncGap_eq_two_or_three S₁ i with h | h <;> omega

private lemma twoEncAStep_le_one {m : ℕ} (S₂ : Finset (Fin (m - 1))) (i : Fin m) :
    twoEncAStep S₂ i ≤ 1 := by
  dsimp [twoEncAStep]; split_ifs <;> omega

private lemma twoEncAStep_of_lt {m : ℕ} (S₂ : Finset (Fin (m - 1))) (i : Fin m)
    (h : i.1 < m - 1) : twoEncAStep S₂ i = if ⟨i.1, h⟩ ∈ S₂ then 1 else 0 := by
  simp only [twoEncAStep, h, ↓reduceDIte]

private lemma twoEncAStep_last {m : ℕ} (hm : 0 < m) (S₂ : Finset (Fin (m - 1))) :
    twoEncAStep S₂ ⟨m - 1, Nat.sub_lt hm one_pos⟩ = 1 := by
  simp only [twoEncAStep, lt_self_iff_false, ↓reduceDIte]

private lemma twoEncAStep_sum {m : ℕ} (hm : 0 < m) (S₂ : Finset (Fin (m - 1))) :
    ∑ i : Fin m, twoEncAStep S₂ i = S₂.card + 1 := by
  let last : Fin m := ⟨m - 1, Nat.sub_lt hm one_pos⟩
  rw [← Finset.add_sum_erase Finset.univ (twoEncAStep S₂) (Finset.mem_univ last),
    twoEncAStep_last hm S₂]
  have hrest : ∑ i ∈ Finset.univ.erase last, twoEncAStep S₂ i =
      ∑ j : Fin (m - 1), (if j ∈ S₂ then 1 else 0) := by
    refine Finset.sum_bij (fun i hi ↦ (⟨i.1, by
        have hne := (Finset.mem_erase.mp hi).1
        have hlt := i.2
        have hval : i.1 ≠ m - 1 := fun hv ↦ hne (Fin.ext hv)
        omega⟩ : Fin (m - 1)))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun i₁ _ i₂ _ h ↦ Fin.ext (congrArg (@Fin.val (m - 1)) h))
      (fun j _ ↦ ⟨⟨j.1, by omega⟩, Finset.mem_erase.mpr
        ⟨fun h ↦ by have := congrArg (@Fin.val m) h; dsimp [last] at this; omega,
          Finset.mem_univ _⟩,
        Fin.ext rfl⟩)
      fun i hi ↦ by
        have hne := (Finset.mem_erase.mp hi).1
        have hlt := i.2
        have hilt : i.1 < m - 1 := by
          have hval : i.1 ≠ m - 1 := fun hv ↦ hne (Fin.ext hv)
          omega
        rw [twoEncAStep_of_lt S₂ i hilt]
  rw [hrest, Finset.sum_boole, Nat.cast_id]
  simp [add_comm]

private lemma twoEncAStep_filter_card {m : ℕ} (hm : 0 < m) (S₂ : Finset (Fin (m - 1))) :
    (Finset.univ.filter (fun i : Fin m ↦ twoEncAStep S₂ i = 1)).card = S₂.card + 1 := by
  have h1 : ∀ i : Fin m, twoEncAStep S₂ i = if twoEncAStep S₂ i = 1 then 1 else 0 := fun i ↦ by
    have := twoEncAStep_le_one S₂ i; split_ifs <;> omega
  have hs : ∑ i : Fin m, twoEncAStep S₂ i =
      (Finset.univ.filter (fun i : Fin m ↦ twoEncAStep S₂ i = 1)).card := by
    conv_lhs => rw [Finset.sum_congr rfl fun i _ ↦ h1 i]
    rw [Finset.sum_boole, Nat.cast_id]
  rw [← hs, twoEncAStep_sum hm S₂]

private lemma twoEncWPos_zero {m : ℕ} (S₁ : Finset (Fin m)) (S₂ : Finset (Fin (m - 1))) :
    twoEncWPos S₁ S₂ 0 = 0 := by simp [twoEncWPos]

private lemma twoEncWPos_succ {m : ℕ} (S₁ : Finset (Fin m)) (S₂ : Finset (Fin (m - 1)))
    (r : ℕ) (hr : r < m) :
    twoEncWPos S₁ S₂ (r + 1) = twoEncWPos S₁ S₂ r + twoEncWStep S₁ S₂ ⟨r, hr⟩ := by
  have hf : Finset.univ.filter (fun i : Fin m ↦ i.1 < r + 1) =
      insert ⟨r, hr⟩ (Finset.univ.filter (fun i : Fin m ↦ i.1 < r)) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.ext_iff]; omega
  dsimp [twoEncWPos]; rw [hf, Finset.sum_insert (by simp)]; ring

private lemma twoEncWPos_end {n l N m : ℕ} (hm : 0 < m) (hN : 0 < N) (hml : 2 * m + 2 * N = l)
    (S₁ : Finset (Fin m)) (S₂ : Finset (Fin (m - 1)))
    (hS₁ : S₁.card = n - l + N) (hS₂ : S₂.card = N - 1) (hln : l ≤ n) :
    twoEncWPos S₁ S₂ m = n := by
  have hf : Finset.univ.filter (fun i : Fin m ↦ i.1 < m) = Finset.univ := by ext i; simp
  dsimp [twoEncWPos]; rw [hf]
  have hsum_gap : ∑ i : Fin m, twoEncGap S₁ i = 2 * m + S₁.card := by
    have h1 : ∀ i : Fin m, twoEncGap S₁ i = 2 + (if i ∈ S₁ then 1 else 0) := fun i ↦ by
      dsimp [twoEncGap]; split_ifs <;> omega
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_boole]
    simp [Fintype.card_fin, mul_comm]
  simp_rw [twoEncWStep, Finset.sum_add_distrib, hsum_gap, twoEncAStep_sum hm S₂, hS₁, hS₂]
  omega

private lemma twoEncWPos_lt_of_lt {m : ℕ} (S₁ : Finset (Fin m)) (S₂ : Finset (Fin (m - 1)))
    {a b : ℕ} (hab : a < b) (hbm : b ≤ m) :
    twoEncWPos S₁ S₂ a + 2 ≤ twoEncWPos S₁ S₂ b := by
  induction b with
  | zero => omega
  | succ b ih =>
    rw [twoEncWPos_succ S₁ S₂ b (by omega)]
    have hgap := (twoEncGap_bounds S₁ ⟨b, by omega⟩).1
    have hstep : 2 ≤ twoEncWStep S₁ S₂ ⟨b, by omega⟩ := by dsimp [twoEncWStep]; omega
    rcases eq_or_lt_of_le (show a ≤ b by omega) with rfl | hlt
    · omega
    · have := ih hlt (by omega); omega

private lemma twoEncWPos_le_of_le {m : ℕ} (S₁ : Finset (Fin m)) (S₂ : Finset (Fin (m - 1)))
    {a b : ℕ} (hab : a ≤ b) (hbm : b ≤ m) :
    twoEncWPos S₁ S₂ a ≤ twoEncWPos S₁ S₂ b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · have := twoEncWPos_lt_of_lt S₁ S₂ hlt hbm; omega

private lemma twoEncT_lt {n m : ℕ} (S₁ : Finset (Fin m)) (S₂ : Finset (Fin (m - 1)))
    (hend : twoEncWPos S₁ S₂ m = n) : ∀ t ∈ twoEncT S₁ S₂, t < n := by
  intro t ht
  rw [twoEncT, Finset.mem_union, twoEncTW, twoEncTA, Finset.mem_image, Finset.mem_image] at ht
  rcases ht with ⟨i, _, rfl⟩ | ⟨i, hi, rfl⟩
  · have := twoEncWPos_lt_of_lt S₁ S₂ i.2 le_rfl; omega
  · have ha : twoEncAStep S₂ i = 1 := (Finset.mem_filter.mp hi).2
    have hs := twoEncWPos_succ S₁ S₂ i.1 i.2
    rw [Fin.eta] at hs
    have hle := twoEncWPos_le_of_le S₁ S₂ (show i.1 + 1 ≤ m by omega) le_rfl
    dsimp [twoEncWStep] at hs; omega

private lemma twoEncTW_inj {m : ℕ} (S₁ : Finset (Fin m)) (S₂ : Finset (Fin (m - 1))) :
    Function.Injective (fun i : Fin m ↦ twoEncWPos S₁ S₂ i.1) := by
  intro i j hij; dsimp only at hij
  rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
  · have := twoEncWPos_lt_of_lt S₁ S₂ hlt j.2.le; omega
  · exact Fin.ext heq
  · have := twoEncWPos_lt_of_lt S₁ S₂ hgt i.2.le; omega

private lemma twoEncTA_inj {m : ℕ} (S₁ : Finset (Fin m)) (S₂ : Finset (Fin (m - 1))) :
    Function.Injective (fun i : Fin m ↦ twoEncWPos S₁ S₂ i.1 + twoEncGap S₁ i) := by
  intro i j hij
  have hmono : ∀ {a b : Fin m}, a.1 < b.1 →
      twoEncWPos S₁ S₂ a.1 + twoEncGap S₁ a < twoEncWPos S₁ S₂ b.1 + twoEncGap S₁ b :=
    fun {a b} hab ↦ by
      have hs := twoEncWPos_succ S₁ S₂ a.1 a.2; rw [Fin.eta] at hs
      have ha_le := twoEncAStep_le_one S₂ a
      have hbg := (twoEncGap_bounds S₁ b).1
      have hle := twoEncWPos_le_of_le S₁ S₂ (show a.1 + 1 ≤ b.1 by omega) b.2.le
      dsimp [twoEncWStep] at hs; omega
  rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
  · exact absurd hij (hmono hlt).ne
  · exact Fin.ext heq
  · exact absurd hij.symm (hmono hgt).ne

private lemma twoEncT_disjoint {m : ℕ} (S₁ : Finset (Fin m)) (S₂ : Finset (Fin (m - 1))) :
    Disjoint (twoEncTW S₁ S₂) (twoEncTA S₁ S₂) := by
  rw [Finset.disjoint_left]; intro t htW htA
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp htW
  obtain ⟨i, hi, hij⟩ := Finset.mem_image.mp htA
  have ha : twoEncAStep S₂ i = 1 := (Finset.mem_filter.mp hi).2
  have hgap := (twoEncGap_bounds S₁ i).1
  rcases le_or_gt j.1 i.1 with hji | hij_lt
  · have hle := twoEncWPos_le_of_le S₁ S₂ hji i.2.le; omega
  · have hs := twoEncWPos_succ S₁ S₂ i.1 i.2; rw [Fin.eta] at hs
    have hle := twoEncWPos_le_of_le S₁ S₂ (show i.1 + 1 ≤ j.1 by omega) j.2.le
    dsimp [twoEncWStep] at hs; omega

private lemma mem_twoEncZof_iff_of_lt {n m : ℕ} (u₀ : ZMod n) (S₁ : Finset (Fin m))
    (S₂ : Finset (Fin (m - 1))) (hend : twoEncWPos S₁ S₂ m = n) {t : ℕ} (ht : t < n) :
    (u₀ + 1) + (t : ZMod n) ∈ twoEncZof u₀ S₁ S₂ ↔ t ∈ twoEncT S₁ S₂ := by
  simp only [twoEncZof, Finset.mem_image]; constructor
  · rintro ⟨t', ht', heq⟩
    have ht'_lt := twoEncT_lt S₁ S₂ hend t' ht'
    have hveq : t' = t := by
      have := congrArg ZMod.val (by linear_combination heq : (t' : ZMod n) = t)
      rwa [ZMod.val_natCast_of_lt ht'_lt, ZMod.val_natCast_of_lt ht] at this
    rwa [← hveq]
  · intro htT; exact ⟨t, htT, rfl⟩

private lemma twoEncWPos_mem_twoEncZof {n m : ℕ} (hm : 0 < m) (u₀ : ZMod n)
    (S₁ : Finset (Fin m)) (S₂ : Finset (Fin (m - 1))) (hend : twoEncWPos S₁ S₂ m = n)
    {r : ℕ} (hr : r ≤ m) :
    (u₀ + 1) + (twoEncWPos S₁ S₂ r : ZMod n) ∈ twoEncZof u₀ S₁ S₂ := by
  rcases lt_or_eq_of_le hr with hr_lt | rfl
  · exact Finset.mem_image.mpr ⟨twoEncWPos S₁ S₂ r,
      Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨r, hr_lt⟩, Finset.mem_univ _, rfl⟩), rfl⟩
  · rw [hend, ZMod.natCast_self, add_zero]
    exact Finset.mem_image.mpr ⟨0, Finset.mem_union_left _ (Finset.mem_image.mpr
      ⟨⟨0, hm⟩, Finset.mem_univ _, twoEncWPos_zero S₁ S₂⟩), by simp⟩

private lemma twoEncGap_mem_twoEncZof {n m : ℕ} (hm : 0 < m) (u₀ : ZMod n)
    (S₁ : Finset (Fin m)) (S₂ : Finset (Fin (m - 1))) (hend : twoEncWPos S₁ S₂ m = n)
    (i : Fin m) :
    (u₀ + 1) + ((twoEncWPos S₁ S₂ i.1 + twoEncGap S₁ i : ℕ) : ZMod n) ∈
      twoEncZof u₀ S₁ S₂ := by
  by_cases ha : twoEncAStep S₂ i = 1
  · exact Finset.mem_image.mpr ⟨twoEncWPos S₁ S₂ i.1 + twoEncGap S₁ i,
      Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, rfl⟩), rfl⟩
  · have ha0 : twoEncAStep S₂ i = 0 := by have := twoEncAStep_le_one S₂ i; omega
    have hs := twoEncWPos_succ S₁ S₂ i.1 i.2; rw [Fin.eta] at hs
    have heq : twoEncWPos S₁ S₂ i.1 + twoEncGap S₁ i = twoEncWPos S₁ S₂ (i.1 + 1) := by
      dsimp [twoEncWStep] at hs; omega
    rw [heq]; exact twoEncWPos_mem_twoEncZof hm u₀ S₁ S₂ hend i.2

private lemma twoEncW_no_succ_mem_twoEncZof {n m : ℕ} (u₀ : ZMod n) (S₁ : Finset (Fin m))
    (S₂ : Finset (Fin (m - 1))) (hend : twoEncWPos S₁ S₂ m = n) (i : Fin m) :
    (u₀ + 1) + (twoEncWPos S₁ S₂ i.1 : ZMod n) + 1 ∉ twoEncZof u₀ S₁ S₂ := by
  intro hmem
  have hlt1 : twoEncWPos S₁ S₂ i.1 + 1 < n := by
    have := twoEncWPos_lt_of_lt S₁ S₂ i.2 le_rfl; omega
  have heq1 : (u₀ + 1) + (twoEncWPos S₁ S₂ i.1 : ZMod n) + 1 =
      (u₀ + 1) + ((twoEncWPos S₁ S₂ i.1 + 1 : ℕ) : ZMod n) := by push_cast; ring
  rw [heq1, mem_twoEncZof_iff_of_lt u₀ S₁ S₂ hend hlt1, twoEncT, Finset.mem_union,
    twoEncTW, twoEncTA, Finset.mem_image, Finset.mem_image] at hmem
  rcases hmem with ⟨j, _, hj⟩ | ⟨j, _, hj⟩
  · rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
    · have := twoEncWPos_lt_of_lt S₁ S₂ hlt j.2.le; omega
    · rw [heq] at hj; omega
    · have := twoEncWPos_lt_of_lt S₁ S₂ hgt i.2.le; omega
  · have hgap := (twoEncGap_bounds S₁ j).1
    rcases le_or_gt i.1 j.1 with hij | hji
    · have hle := twoEncWPos_le_of_le S₁ S₂ hij j.2.le; omega
    · have hs := twoEncWPos_succ S₁ S₂ j.1 j.2; rw [Fin.eta] at hs
      have ha := twoEncAStep_le_one S₂ j
      have hle := twoEncWPos_le_of_le S₁ S₂ (show j.1 + 1 ≤ i.1 by omega) i.2.le
      dsimp [twoEncWStep] at hs; omega

private lemma twoEncA_succ_mem_twoEncZof {n m : ℕ} (hm : 0 < m) (u₀ : ZMod n)
    (S₁ : Finset (Fin m)) (S₂ : Finset (Fin (m - 1))) (hend : twoEncWPos S₁ S₂ m = n)
    {i : Fin m} (ha : twoEncAStep S₂ i = 1) :
    (u₀ + 1) + ((twoEncWPos S₁ S₂ i.1 + twoEncGap S₁ i : ℕ) : ZMod n) + 1 ∈
      twoEncZof u₀ S₁ S₂ := by
  have hs := twoEncWPos_succ S₁ S₂ i.1 i.2; rw [Fin.eta] at hs
  have hsum : twoEncWPos S₁ S₂ i.1 + twoEncGap S₁ i + 1 = twoEncWPos S₁ S₂ (i.1 + 1) := by
    dsimp [twoEncWStep] at hs; omega
  have heq : (u₀ + 1) + ((twoEncWPos S₁ S₂ i.1 + twoEncGap S₁ i : ℕ) : ZMod n) + 1 =
      (u₀ + 1) + (twoEncWPos S₁ S₂ (i.1 + 1) : ZMod n) := by
    rw [← hsum]; push_cast; ring
  rw [heq]; exact twoEncWPos_mem_twoEncZof hm u₀ S₁ S₂ hend i.2

private lemma filter_succ_twoEncZof {n m : ℕ} (hm : 0 < m) (u₀ : ZMod n)
    (S₁ : Finset (Fin m)) (S₂ : Finset (Fin (m - 1))) (hend : twoEncWPos S₁ S₂ m = n) :
    (twoEncZof u₀ S₁ S₂).filter (fun x ↦ x + 1 ∈ twoEncZof u₀ S₁ S₂) =
      (twoEncTA S₁ S₂).image (fun t : ℕ ↦ (u₀ + 1) + (t : ZMod n)) := by
  ext x; rw [Finset.mem_filter]
  constructor
  · rintro ⟨hx, hsucc⟩
    rw [twoEncZof, Finset.mem_image] at hx
    obtain ⟨t, ht, rfl⟩ := hx
    rcases Finset.mem_union.mp ht with htW | htA
    · rw [twoEncTW, Finset.mem_image] at htW
      obtain ⟨i, _, rfl⟩ := htW
      exact (twoEncW_no_succ_mem_twoEncZof u₀ S₁ S₂ hend i hsucc).elim
    · exact Finset.mem_image.mpr ⟨t, htA, rfl⟩
  · intro hx
    rw [Finset.mem_image] at hx
    obtain ⟨t, htA, rfl⟩ := hx
    rw [twoEncTA, Finset.mem_image] at htA
    obtain ⟨i, hi, rfl⟩ := htA
    have ha := (Finset.mem_filter.mp hi).2
    refine ⟨Finset.mem_image.mpr ⟨_, Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨i, hi, rfl⟩), rfl⟩,
      twoEncA_succ_mem_twoEncZof hm u₀ S₁ S₂ hend ha⟩

private lemma filter_not_succ_twoEncZof {n m : ℕ} (hm : 0 < m) (u₀ : ZMod n)
    (S₁ : Finset (Fin m)) (S₂ : Finset (Fin (m - 1))) (hend : twoEncWPos S₁ S₂ m = n) :
    (twoEncZof u₀ S₁ S₂).filter (fun x ↦ x + 1 ∉ twoEncZof u₀ S₁ S₂) =
      (twoEncTW S₁ S₂).image (fun t : ℕ ↦ (u₀ + 1) + (t : ZMod n)) := by
  ext x; rw [Finset.mem_filter]
  constructor
  · rintro ⟨hx, hnot⟩
    rw [twoEncZof, Finset.mem_image] at hx
    obtain ⟨t, ht, rfl⟩ := hx
    rcases Finset.mem_union.mp ht with htW | htA
    · exact Finset.mem_image.mpr ⟨t, htW, rfl⟩
    · rw [twoEncTA, Finset.mem_image] at htA
      obtain ⟨i, hi, rfl⟩ := htA
      exact (hnot (twoEncA_succ_mem_twoEncZof hm u₀ S₁ S₂ hend
        (Finset.mem_filter.mp hi).2)).elim
  · intro hx
    rw [Finset.mem_image] at hx
    obtain ⟨t, htW, rfl⟩ := hx
    rw [twoEncTW, Finset.mem_image] at htW
    obtain ⟨i, hi, rfl⟩ := htW
    refine ⟨Finset.mem_image.mpr ⟨_, Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨i, hi, rfl⟩), rfl⟩,
      twoEncW_no_succ_mem_twoEncZof u₀ S₁ S₂ hend i⟩

private lemma isValidAbsentRightSet_twoEncZof {n m : ℕ} [NeZero n] (hm : 0 < m) (u₀ : ZMod n)
    (S₁ : Finset (Fin m)) (S₂ : Finset (Fin (m - 1))) (hend : twoEncWPos S₁ S₂ m = n) :
    IsValidAbsentRightSet (twoEncZof u₀ S₁ S₂) := by
  rw [isValidAbsentRightSet_def]; intro v; rw [windowAbsentCount_def]; refine ⟨?_, ?_⟩
  · let s := ((v - 2) - (u₀ + 1)).val
    have hs_lt : s < twoEncWPos S₁ S₂ m := by rw [hend]; exact ZMod.val_lt _
    have hex : ∃ r < m, twoEncWPos S₁ S₂ r ≤ s ∧ s < twoEncWPos S₁ S₂ (r + 1) := by
      by_contra hno
      have hall : ∀ r ≤ m, twoEncWPos S₁ S₂ r ≤ s := fun r hr ↦ by
        induction r with
        | zero => rw [twoEncWPos_zero]; exact Nat.zero_le _
        | succ r ih => exact le_of_not_gt fun hgt ↦ hno ⟨r, by omega, ih (by omega), hgt⟩
      exact lt_irrefl s (hs_lt.trans_le (hall m le_rfl))
    obtain ⟨r, hr, hle_s, hlt_s⟩ := hex
    rw [twoEncWPos_succ S₁ S₂ r hr] at hlt_s
    have hv2_eq : v - 2 = (u₀ + 1) + (s : ZMod n) := by rw [ZMod.natCast_zmod_val]; ring
    let s' := twoEncWPos S₁ S₂ r + twoEncGap S₁ ⟨r, hr⟩
    have hgap_le := (twoEncGap_bounds S₁ ⟨r, hr⟩).2
    have ha_bd := twoEncAStep_le_one S₂ ⟨r, hr⟩
    have hmem0 := twoEncWPos_mem_twoEncZof hm u₀ S₁ S₂ hend hr.le
    have hmemg := twoEncGap_mem_twoEncZof hm u₀ S₁ S₂ hend ⟨r, hr⟩
    have hcases : s = twoEncWPos S₁ S₂ r ∨ s' = s ∨ s' = s + 1 ∨ s' = s + 2 := by
      dsimp [twoEncWStep] at hlt_s; dsimp [s']; omega
    rcases hcases with h0 | h1 | h2 | h3
    · have hv2 : v - 2 ∈ twoEncZof u₀ S₁ S₂ := by rw [hv2_eq, h0]; exact hmem0
      simp only [hv2, ↓reduceIte]; omega
    · have hv2 : v - 2 ∈ twoEncZof u₀ S₁ S₂ := by rw [hv2_eq, ← h1]; exact hmemg
      simp only [hv2, ↓reduceIte]; omega
    · have hv1 : v - 1 ∈ twoEncZof u₀ S₁ S₂ := by
        have : v - 1 = (u₀ + 1) + (s' : ZMod n) := by
          rw [h2]; push_cast; linear_combination hv2_eq
        rw [this]; exact hmemg
      simp only [hv1, ↓reduceIte]; omega
    · have hv0 : v ∈ twoEncZof u₀ S₁ S₂ := by
        have : v = (u₀ + 1) + (s' : ZMod n) := by
          rw [h3]; push_cast; linear_combination hv2_eq
        rw [this]; exact hmemg
      simp only [hv0, ↓reduceIte]; omega
  · by_contra hgt2
    have hv0 : v ∈ twoEncZof u₀ S₁ S₂ := by split_ifs at hgt2 <;> omega
    have hv1 : v - 1 ∈ twoEncZof u₀ S₁ S₂ := by split_ifs at hgt2 <;> omega
    have hv2 : v - 2 ∈ twoEncZof u₀ S₁ S₂ := by split_ifs at hgt2 <;> omega
    have hv2A : v - 2 ∈ (twoEncZof u₀ S₁ S₂).filter (fun x ↦ x + 1 ∈ twoEncZof u₀ S₁ S₂) :=
      Finset.mem_filter.mpr ⟨hv2, by convert hv1 using 1; ring⟩
    rw [filter_succ_twoEncZof hm u₀ S₁ S₂ hend, Finset.mem_image] at hv2A
    obtain ⟨t, htA, htv⟩ := hv2A
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp htA
    have ha := (Finset.mem_filter.mp hi).2
    have hs := twoEncWPos_succ S₁ S₂ i.1 i.2; rw [Fin.eta] at hs
    have hsum : twoEncWPos S₁ S₂ i.1 + twoEncGap S₁ i + 1 = twoEncWPos S₁ S₂ (i.1 + 1) := by
      dsimp [twoEncWStep] at hs; omega
    have hv1_eq : v - 1 = (u₀ + 1) + (twoEncWPos S₁ S₂ (i.1 + 1) : ZMod n) := by
      have : v - 1 = (v - 2) + 1 := by ring
      rw [this, ← htv, ← hsum]; push_cast; ring
    by_cases hm1 : i.1 + 1 < m
    · exact twoEncW_no_succ_mem_twoEncZof u₀ S₁ S₂ hend ⟨i.1 + 1, hm1⟩
        (by convert hv0 using 1; rw [← hv1_eq]; ring)
    · have hmeq : i.1 + 1 = m := by omega
      rw [hmeq, hend, ZMod.natCast_self, add_zero] at hv1_eq
      have hno := twoEncW_no_succ_mem_twoEncZof u₀ S₁ S₂ hend ⟨0, hm⟩
      rw [twoEncWPos_zero, Nat.cast_zero, add_zero] at hno
      exact hno (by convert hv0 using 1; rw [← hv1_eq]; ring)

private lemma mem_filter_succ_twoEncZof_self {n m : ℕ} (hn : 3 < n) (hm : 0 < m)
    (u₀ : ZMod n) (S₁ : Finset (Fin m)) (S₂ : Finset (Fin (m - 1)))
    (hend : twoEncWPos S₁ S₂ m = n) :
    u₀ ∈ (twoEncZof u₀ S₁ S₂).filter (fun x ↦ x + 1 ∈ twoEncZof u₀ S₁ S₂) := by
  rw [filter_succ_twoEncZof hm u₀ S₁ S₂ hend, Finset.mem_image]
  refine ⟨twoEncWPos S₁ S₂ (m - 1) + twoEncGap S₁ ⟨m - 1, Nat.sub_lt hm one_pos⟩,
    Finset.mem_image.mpr ⟨⟨m - 1, Nat.sub_lt hm one_pos⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, twoEncAStep_last hm S₂⟩, rfl⟩, ?_⟩
  have hs := twoEncWPos_succ S₁ S₂ (m - 1) (Nat.sub_lt hm one_pos)
  rw [show m - 1 + 1 = m by omega, hend] at hs
  dsimp [twoEncWStep] at hs
  have ha1 := twoEncAStep_last hm S₂
  have hcast : ((twoEncWPos S₁ S₂ (m - 1) +
      twoEncGap S₁ ⟨m - 1, Nat.sub_lt hm one_pos⟩ : ℕ) : ZMod n) =
      ((n - 1 : ℕ) : ZMod n) := by congr 1; omega
  rw [hcast, Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub, Nat.cast_one]; ring

private lemma twoEncWPos_emb_card {n m : ℕ} [NeZero n] (hm : 0 < m) (u₀ : ZMod n)
    (S₁ : Finset (Fin m)) (S₂ : Finset (Fin (m - 1))) (hend : twoEncWPos S₁ S₂ m = n) :
    (((twoEncZof u₀ S₁ S₂).filter (fun x ↦ x + 1 ∉ twoEncZof u₀ S₁ S₂)).image
      (fun x ↦ (x - (u₀ + 1)).val)).card = m := by
  have hinj_val : Function.Injective (fun x : ZMod n ↦ (x - (u₀ + 1)).val) :=
    fun a b h ↦ sub_left_inj.mp (ZMod.val_injective n h)
  rw [filter_not_succ_twoEncZof hm u₀ S₁ S₂ hend,
    Finset.card_image_of_injective _ hinj_val, Finset.card_image_of_injOn,
    twoEncTW, Finset.card_image_of_injective _ (twoEncTW_inj S₁ S₂), Finset.card_univ,
    Fintype.card_fin]
  intro t₁ ht₁ t₂ ht₂ heq
  have h1 := twoEncT_lt S₁ S₂ hend t₁ (Finset.mem_union_left _ ht₁)
  have h2 := twoEncT_lt S₁ S₂ hend t₂ (Finset.mem_union_left _ ht₂)
  have hveq := congrArg ZMod.val (by linear_combination heq : (t₁ : ZMod n) = t₂)
  rwa [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hveq

private lemma twoEncWPos_eq_orderEmbOfFin {n m : ℕ} [NeZero n] (hm : 0 < m) (u₀ : ZMod n)
    (S₁ : Finset (Fin m)) (S₂ : Finset (Fin (m - 1))) (hend : twoEncWPos S₁ S₂ m = n) :
    (fun i : Fin m ↦ twoEncWPos S₁ S₂ i.1) =
      (((twoEncZof u₀ S₁ S₂).filter (fun x ↦ x + 1 ∉ twoEncZof u₀ S₁ S₂)).image
        (fun x ↦ (x - (u₀ + 1)).val)).orderEmbOfFin
          (twoEncWPos_emb_card hm u₀ S₁ S₂ hend) := by
  apply Finset.orderEmbOfFin_unique
  · intro i
    rw [filter_not_succ_twoEncZof hm u₀ S₁ S₂ hend, Finset.mem_image]
    refine ⟨(u₀ + 1) + (twoEncWPos S₁ S₂ i.1 : ZMod n), Finset.mem_image_of_mem _
      (Finset.mem_image_of_mem _ (Finset.mem_univ i)), ?_⟩
    have hlt := twoEncT_lt S₁ S₂ hend (twoEncWPos S₁ S₂ i.1)
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    simp [ZMod.val_natCast_of_lt hlt]
  · intro i j hij; dsimp only; have := twoEncWPos_lt_of_lt S₁ S₂ hij j.2.le; omega

private lemma mem_S₂_iff_pred_mem_twoEncZof {n m : ℕ} (u₀ : ZMod n)
    (S₁ : Finset (Fin m)) (S₂ : Finset (Fin (m - 1))) (hend : twoEncWPos S₁ S₂ m = n)
    (j : Fin (m - 1)) :
    j ∈ S₂ ↔ (u₀ + 1) + ((twoEncWPos S₁ S₂ (j.1 + 1) - 1 : ℕ) : ZMod n) ∈
      twoEncZof u₀ S₁ S₂ := by
  have hj_lt : j.1 < m := by omega
  have hs := twoEncWPos_succ S₁ S₂ j.1 hj_lt
  have hdiff := twoEncWPos_lt_of_lt S₁ S₂ (show j.1 < j.1 + 1 by omega) (by omega)
  have hle_m := twoEncWPos_le_of_le S₁ S₂ (show j.1 + 1 ≤ m by omega) le_rfl
  have hw_lt : twoEncWPos S₁ S₂ (j.1 + 1) - 1 < n := by omega
  rw [mem_twoEncZof_iff_of_lt u₀ S₁ S₂ hend hw_lt]
  constructor
  · intro hjB
    have ha1 : twoEncAStep S₂ ⟨j.1, hj_lt⟩ = 1 := by
      rw [twoEncAStep_of_lt S₂ ⟨j.1, hj_lt⟩ j.2]; simp [hjB]
    have heq : twoEncWPos S₁ S₂ (j.1 + 1) - 1 =
        twoEncWPos S₁ S₂ j.1 + twoEncGap S₁ ⟨j.1, hj_lt⟩ := by
      dsimp [twoEncWStep] at hs; omega
    rw [heq]; exact Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨⟨j.1, hj_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha1⟩, rfl⟩)
  · intro hmem; by_contra hjB
    have ha0 : twoEncAStep S₂ ⟨j.1, hj_lt⟩ = 0 := by
      rw [twoEncAStep_of_lt S₂ ⟨j.1, hj_lt⟩ j.2]; simp [hjB]
    have heq : twoEncWPos S₁ S₂ (j.1 + 1) - 1 =
        twoEncWPos S₁ S₂ j.1 + twoEncGap S₁ ⟨j.1, hj_lt⟩ - 1 := by
      dsimp [twoEncWStep] at hs; omega
    have hgap2 := (twoEncGap_bounds S₁ ⟨j.1, hj_lt⟩).1
    rw [twoEncT, Finset.mem_union, twoEncTW, twoEncTA, Finset.mem_image, Finset.mem_image] at hmem
    rcases hmem with ⟨i, _, hi⟩ | ⟨i, _, hi⟩
    · rcases le_or_gt i.1 j.1 with hij | hji
      · have := twoEncWPos_le_of_le S₁ S₂ hij hj_lt.le; omega
      · have := twoEncWPos_le_of_le S₁ S₂ (show j.1 + 1 ≤ i.1 by omega) i.2.le; omega
    · rcases lt_trichotomy i.1 j.1 with hij | hjeq | hji
      · have hs_i := twoEncWPos_succ S₁ S₂ i.1 i.2; rw [Fin.eta] at hs_i
        have ha_i := twoEncAStep_le_one S₂ i
        have := twoEncWPos_le_of_le S₁ S₂ (show i.1 + 1 ≤ j.1 by omega) hj_lt.le
        dsimp [twoEncWStep] at hs_i; omega
      · rw [show i = ⟨j.1, hj_lt⟩ from Fin.ext hjeq] at hi
        dsimp only at hi; omega
      · have hle := twoEncWPos_le_of_le S₁ S₂ (show j.1 + 1 ≤ i.1 by omega) i.2.le
        have hgi := (twoEncGap_bounds S₁ i).1
        omega

private lemma succ_mem_filter_not_of_valid {n : ℕ} {Z : Finset (ZMod n)}
    (hvalid : IsValidAbsentRightSet Z) {x : ZMod n}
    (hx : x ∈ Z.filter (fun y ↦ y + 1 ∈ Z)) :
    x + 1 ∈ Z.filter (fun y ↦ y + 1 ∉ Z) := by
  rw [isValidAbsentRightSet_def] at hvalid
  obtain ⟨hxZ, hx1Z⟩ := Finset.mem_filter.mp hx
  refine Finset.mem_filter.mpr ⟨hx1Z, fun hx2Z ↦ ?_⟩
  have hle2 := (hvalid (x + 2)).2
  rw [windowAbsentCount_def] at hle2
  have hx2Z' : x + 2 ∈ Z := by convert hx2Z using 1; ring
  have e1 : x + 2 - 1 = x + 1 := by ring
  have e2 : x + 2 - 2 = x := by ring
  rw [e1, e2] at hle2
  simp only [hx2Z', hx1Z, hxZ, ↓reduceIte] at hle2; omega

private lemma exists_param_of_validAbsentRightSet {n l N m : ℕ} [NeZero n] (hn : 3 < n)
    (hln : l ≤ n) (hN : 0 < N) (hm_pos : 0 < m) (hml : 2 * m + 2 * N = l)
    {Z : Finset (ZMod n)} (hZ : Z ∈ validAbsentRightSets n l N)
    {u₀ : ZMod n} (hu₀ : u₀ ∈ Z.filter (fun x ↦ x + 1 ∈ Z)) :
    ∃ (S₁ : Finset (Fin m)) (S₂ : Finset (Fin (m - 1))),
      S₁.card = n - l + N ∧ S₂.card = N - 1 ∧ twoEncZof u₀ S₁ S₂ = Z := by
  classical
  obtain ⟨hvalid, hZc2, hAcard⟩ := (mem_validAbsentRightSets_iff Z).mp hZ
  let w₀ := u₀ + 1
  let A := Z.filter (fun x ↦ x + 1 ∈ Z)
  let W := Z.filter (fun x ↦ x + 1 ∉ Z)
  have hA_eq_N : A.card = N := hAcard
  have hAW_card : A.card + W.card = Z.card :=
    Finset.card_filter_add_card_filter_not (fun x ↦ x + 1 ∈ Z)
  have hWcard : W.card = m := by omega
  have hA_to_W : ∀ x ∈ A, x + 1 ∈ W := fun x hx ↦ succ_mem_filter_not_of_valid hvalid hx
  have hw₀W : w₀ ∈ W := hA_to_W u₀ hu₀
  rw [isValidAbsentRightSet_def] at hvalid
  let T_Z : Finset ℕ := Z.image (fun x ↦ (x - w₀).val)
  let T_W : Finset ℕ := W.image (fun x ↦ (x - w₀).val)
  have hinj_val : Function.Injective (fun x : ZMod n ↦ (x - w₀).val) :=
    fun a b h ↦ sub_left_inj.mp (ZMod.val_injective n h)
  have hTW_card : T_W.card = m := by rw [Finset.card_image_of_injective _ hinj_val, hWcard]
  have h0TW : 0 ∈ T_W := Finset.mem_image.mpr ⟨w₀, hw₀W, by simp⟩
  have hTZ_lt : ∀ t ∈ T_Z, t < n := fun t ht ↦ by
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ht; exact ZMod.val_lt _
  have hTW_sub_TZ : T_W ⊆ T_Z := fun t ht ↦ by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mp hx).1
  have hTZ_mem_iff : ∀ t < n, t ∈ T_Z ↔ w₀ + (t : ZMod n) ∈ Z := fun t ht ↦ by
    simp only [T_Z, Finset.mem_image]; constructor
    · rintro ⟨x, hx, hval⟩
      have : x - w₀ = (t : ZMod n) := by rw [← hval, ZMod.natCast_zmod_val]
      convert hx using 1; linear_combination -this
    · intro hx; exact ⟨w₀ + (t : ZMod n), hx, by simp [ZMod.val_natCast_of_lt ht]⟩
  have hTW_mem_iff : ∀ t < n, t ∈ T_W ↔ w₀ + (t : ZMod n) ∈ W := fun t ht ↦ by
    simp only [T_W, Finset.mem_image]; constructor
    · rintro ⟨x, hx, hval⟩
      have : x - w₀ = (t : ZMod n) := by rw [← hval, ZMod.natCast_zmod_val]
      convert hx using 1; linear_combination -this
    · intro hx; exact ⟨w₀ + (t : ZMod n), hx, by simp [ZMod.val_natCast_of_lt ht]⟩
  have hnm1_TZ : n - 1 ∈ T_Z := by
    refine (hTZ_mem_iff (n - 1) (by omega)).mpr ?_
    have hcast : ((n - 1 : ℕ) : ZMod n) = -1 := by
      rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub, Nat.cast_one]
    rw [hcast]; convert (Finset.mem_filter.mp hu₀).1 using 1; dsimp [w₀]; ring
  have hnm1_not_TW : n - 1 ∉ T_W := fun h ↦ by
    have hw := (hTW_mem_iff (n - 1) (by omega)).mp h
    have hcast : ((n - 1 : ℕ) : ZMod n) = -1 := by
      rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub, Nat.cast_one]
    rw [hcast] at hw
    have h1 := (Finset.mem_filter.mp hw).2
    have hu0_1 : u₀ + 1 ∈ Z := (Finset.mem_filter.mp hu₀).2
    exact h1 (by convert hu0_1 using 1; dsimp [w₀]; ring)
  let e := T_W.orderEmbOfFin hTW_card
  have he0 : e ⟨0, hm_pos⟩ = 0 := by
    rw [Finset.orderEmbOfFin_zero hTW_card hm_pos]
    exact le_antisymm (Finset.min'_le T_W 0 h0TW) (Nat.zero_le _)
  let wPos' : ℕ → ℕ := fun r ↦ if hr : r < m then e ⟨r, hr⟩ else n
  have hwPos'_apply : ∀ i : Fin m, wPos' i.1 = e i := fun i ↦ by
    dsimp [wPos']; split_ifs with h <;> [rfl; exact absurd i.2 h]
  have hwPos'_zero : wPos' 0 = 0 := by
    have h := hwPos'_apply ⟨0, hm_pos⟩; dsimp only at h; rw [h, he0]
  have hwPos'_end : wPos' m = n := by dsimp [wPos']; split_ifs <;> [omega; rfl]
  have hwPos'_lt : ∀ i : Fin m, wPos' i.1 < n - 1 := fun i ↦ by
    have hmem : e i ∈ T_W := Finset.orderEmbOfFin_mem T_W hTW_card i
    have hlt : e i < n := hTZ_lt _ (hTW_sub_TZ hmem)
    have hne : e i ≠ n - 1 := fun heq ↦ hnm1_not_TW (heq ▸ hmem)
    rw [hwPos'_apply]; omega
  have hwPos'_step_pos : ∀ i : Fin m, wPos' i.1 < wPos' (i.1 + 1) := fun i ↦ by
    have hlt := hwPos'_lt i
    rw [hwPos'_apply] at hlt ⊢
    dsimp [wPos']; split_ifs with hi1
    · exact e.strictMono (by simp [Fin.lt_def])
    · omega
  have hwPos'_le_n : ∀ r ≤ m, wPos' r ≤ n := fun r hr ↦ by
    dsimp [wPos']; split_ifs with hr_lt
    · exact (hTZ_lt _ (hTW_sub_TZ (Finset.orderEmbOfFin_mem T_W hTW_card ⟨r, hr_lt⟩))).le
    · exact le_rfl
  have hwPos'_mono : ∀ {a b : ℕ}, a ≤ b → b ≤ m → wPos' a ≤ wPos' b := fun {a b} hab hbm ↦ by
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · dsimp [wPos']; split_ifs with ha hb hb
      · exact e.monotone (Fin.mk_le_mk.mpr hab)
      · exact (hTZ_lt _ (hTW_sub_TZ (Finset.orderEmbOfFin_mem T_W hTW_card ⟨a, ha⟩))).le
      · omega
      · exact le_rfl
  have hwPos'_pos_of_pos : ∀ r, 0 < r → r ≤ m → 1 ≤ wPos' r := fun r hr0 hrm ↦ by
    have h01 := hwPos'_step_pos ⟨0, hm_pos⟩; dsimp only at h01
    rw [hwPos'_zero, zero_add] at h01
    have h1r := hwPos'_mono (show 1 ≤ r by omega) hrm
    omega
  have hno_W_between : ∀ (i : Fin m) (x : ℕ),
      wPos' i.1 < x → x < wPos' (i.1 + 1) → x ∉ T_W := fun i x hx1 hx2 hxW ↦ by
    have hxr : x ∈ Set.range e := by rwa [Finset.range_orderEmbOfFin]
    obtain ⟨j, rfl⟩ := hxr
    rw [hwPos'_apply] at hx1
    by_cases hji : j ≤ i
    · exact lt_irrefl _ (hx1.trans_le (e.monotone hji))
    · have hij1 : i.1 + 1 ≤ j.1 := by rw [Fin.le_def] at hji; omega
      dsimp [wPos'] at hx2; split_ifs at hx2 with hi1
      · exact lt_irrefl _ (hx2.trans_le (e.monotone hij1))
      · omega
  let hasA' : Fin m → Prop := fun i ↦ w₀ + ((wPos' (i.1 + 1) - 1 : ℕ) : ZMod n) ∈ Z
  have hhasA'_last : hasA' ⟨m - 1, Nat.sub_lt hm_pos one_pos⟩ := by
    dsimp [hasA']; rw [show m - 1 + 1 = m by omega, hwPos'_end]
    exact (hTZ_mem_iff (n - 1) (by omega)).mp hnm1_TZ
  have hgap'_bounds : ∀ i : Fin m,
      let d := wPos' (i.1 + 1) - wPos' i.1 - (if hasA' i then 1 else 0)
      d = 2 ∨ d = 3 := fun i ↦ by
    let t := wPos' i.1
    let t' := wPos' (i.1 + 1)
    have ht_lt : t < n - 1 := hwPos'_lt i
    have ht'_le : t' ≤ n := hwPos'_le_n (i.1 + 1) i.2
    have ht_lt_t' : t < t' := hwPos'_step_pos i
    have htW : w₀ + (t : ZMod n) ∈ W := by
      have hemem : e i ∈ T_W := Finset.orderEmbOfFin_mem T_W hTW_card i
      rw [show t = e i from hwPos'_apply i]
      exact (hTW_mem_iff (e i) (hTZ_lt _ (hTW_sub_TZ hemem))).mp hemem
    have ht1_not_TZ : t + 1 ∉ T_Z := fun hmem ↦ by
      have hz := (hTZ_mem_iff (t + 1) (by omega)).mp hmem
      have hnot := (Finset.mem_filter.mp htW).2
      exact hnot (by convert hz using 1; push_cast; ring)
    have ht'Z : w₀ + (t' : ZMod n) ∈ Z := by
      dsimp [t', wPos']; split_ifs with hi1
      · have hemem := Finset.orderEmbOfFin_mem T_W hTW_card ⟨i.1 + 1, hi1⟩
        exact (Finset.mem_filter.mp ((hTW_mem_iff _ (hTZ_lt _ (hTW_sub_TZ hemem))).mp
          hemem)).1
      · rw [ZMod.natCast_self, add_zero]; exact (Finset.mem_filter.mp hw₀W).1
    have hge2 : 2 ≤ t' - t := by
      by_contra hlt2
      have hteq : t' = t + 1 := by omega
      dsimp [t', wPos'] at hteq; split_ifs at hteq with hi1
      · exact ht1_not_TZ (hteq ▸ hTW_sub_TZ (Finset.orderEmbOfFin_mem T_W hTW_card ⟨i.1 + 1, hi1⟩))
      · omega
    have hno_Z_mid : ∀ x, t < x → x < t' - 1 → x ∉ T_Z := fun x hx1 hx2 hxZ ↦ by
      have hz := (hTZ_mem_iff x (by omega)).mp hxZ
      by_cases hxW : w₀ + (x : ZMod n) ∈ W
      · exact hno_W_between i x hx1 (by omega) ((hTW_mem_iff x (by omega)).mpr hxW)
      · have hxA : w₀ + (x : ZMod n) ∈ A := Finset.mem_filter.mpr
          ⟨hz, by by_contra hnot; exact hxW (Finset.mem_filter.mpr ⟨hz, hnot⟩)⟩
        have hx1W : w₀ + ((x + 1 : ℕ) : ZMod n) ∈ W := by
          convert hA_to_W _ hxA using 1; push_cast; ring
        exact hno_W_between i (x + 1) (by omega) (by omega)
          ((hTW_mem_iff (x + 1) (by omega)).mpr hx1W)
    have hwin_ne0 : ∀ r, r + 3 < t' → r + 1 ∉ T_Z → r + 2 ∉ T_Z → r + 3 ∉ T_Z → False :=
      fun r hr3 h1 h2 h3 ↦ by
        let v := w₀ + ((r + 3 : ℕ) : ZMod n)
        have hle1 := (hvalid v).1; rw [windowAbsentCount_def] at hle1
        have hv0 : v ∉ Z := fun h ↦ h3 ((hTZ_mem_iff (r + 3) (by omega)).mpr h)
        have hv1 : v - 1 ∉ Z := fun h ↦ h2 ((hTZ_mem_iff (r + 2) (by omega)).mpr
          (by convert h using 1; dsimp [v]; push_cast; ring))
        have hv2 : v - 2 ∉ Z := fun h ↦ h1 ((hTZ_mem_iff (r + 1) (by omega)).mpr
          (by convert h using 1; dsimp [v]; push_cast; ring))
        simp [hv0, hv1, hv2] at hle1
    by_cases ha : hasA' i
    · simp only [ha, ↓reduceIte]
      have htm1_TZ : t' - 1 ∈ T_Z := (hTZ_mem_iff (t' - 1) (by omega)).mpr ha
      have hge3 : 3 ≤ t' - t := by
        by_contra hlt3
        have : t' - 1 = t + 1 := by omega
        rw [this] at htm1_TZ; exact ht1_not_TZ htm1_TZ
      have htm2_not_TZ : t' - 2 ∉ T_Z := fun hmem ↦ by
        have htm2Z := (hTZ_mem_iff (t' - 2) (by omega)).mp hmem
        have htm1Z : w₀ + ((t' - 1 : ℕ) : ZMod n) ∈ Z := ha
        have hle2 := (hvalid (w₀ + (t' : ZMod n))).2
        rw [windowAbsentCount_def] at hle2
        have e1 : w₀ + (t' : ZMod n) - 1 = w₀ + ((t' - 1 : ℕ) : ZMod n) := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        have e2 : w₀ + (t' : ZMod n) - 2 = w₀ + ((t' - 2 : ℕ) : ZMod n) := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        rw [e1, e2] at hle2
        simp only [ht'Z, htm1Z, htm2Z, ↓reduceIte] at hle2; omega
      have hle4 : t' - t ≤ 4 := by
        by_contra hgt4
        exact hwin_ne0 t (by omega) ht1_not_TZ
          (hno_Z_mid (t + 2) (by omega) (by omega))
          (hno_Z_mid (t + 3) (by omega) (by omega))
      omega
    · simp only [ha, ↓reduceIte]
      have htm1_not_TZ : t' - 1 ∉ T_Z := fun hmem ↦
        ha ((hTZ_mem_iff (t' - 1) (by omega)).mp hmem)
      have hle3 : t' - t ≤ 3 := by
        by_contra hgt3
        have h2 : t + 2 ∉ T_Z := by
          rcases eq_or_lt_of_le (show t + 2 ≤ t' - 1 by omega) with h | h
          · rw [h]; exact htm1_not_TZ
          · exact hno_Z_mid (t + 2) (by omega) h
        have h3 : t + 3 ∉ T_Z := by
          rcases eq_or_lt_of_le (show t + 3 ≤ t' - 1 by omega) with h | h
          · rw [h]; exact htm1_not_TZ
          · exact hno_Z_mid (t + 3) (by omega) h
        exact hwin_ne0 t (by omega) ht1_not_TZ h2 h3
      omega
  let S₂ : Finset (Fin (m - 1)) :=
    Finset.univ.filter (fun j : Fin (m - 1) ↦ hasA' ⟨j.1, by omega⟩)
  let S₁ : Finset (Fin m) := Finset.univ.filter
    (fun i : Fin m ↦ wPos' (i.1 + 1) - wPos' i.1 - (if hasA' i then 1 else 0) = 3)
  have haStep_eq : ∀ i : Fin m, (if hasA' i then 1 else 0) = twoEncAStep S₂ i := fun i ↦ by
    by_cases hilt : i.1 < m - 1
    · rw [twoEncAStep_of_lt S₂ i hilt]
      have hmem : ⟨i.1, hilt⟩ ∈ S₂ ↔ hasA' i := by simp [S₂]
      by_cases h1 : ⟨i.1, hilt⟩ ∈ S₂
      · simp [h1, hmem.mp h1]
      · have h2 : ¬ hasA' i := fun ha ↦ h1 (hmem.mpr ha)
        simp [h1, h2]
    · have him : i = ⟨m - 1, Nat.sub_lt hm_pos one_pos⟩ := Fin.ext (show i.1 = m - 1 by omega)
      rw [him, twoEncAStep_last hm_pos S₂]; simp [hhasA'_last]
  have hgap_eq : ∀ i : Fin m,
      twoEncGap S₁ i = wPos' (i.1 + 1) - wPos' i.1 - (if hasA' i then 1 else 0) := fun i ↦ by
    have hgb := hgap'_bounds i; dsimp only at hgb
    dsimp [twoEncGap, S₁]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs at hgb ⊢ <;> omega
  have hwStep_eq : ∀ i : Fin m, twoEncWStep S₁ S₂ i = wPos' (i.1 + 1) - wPos' i.1 := fun i ↦ by
    dsimp [twoEncWStep]; rw [hgap_eq i, ← haStep_eq i]
    have := hwPos'_step_pos i; have hgb := hgap'_bounds i; dsimp only at hgb
    split_ifs at * <;> omega
  have hwPos_eq_wPos' : ∀ r ≤ m, twoEncWPos S₁ S₂ r = wPos' r := fun r hr ↦ by
    induction r with
    | zero => rw [twoEncWPos_zero, hwPos'_zero]
    | succ r ih =>
      have hstep := hwStep_eq ⟨r, by omega⟩
      have hlt := hwPos'_step_pos ⟨r, by omega⟩
      dsimp only at hstep hlt
      rw [twoEncWPos_succ S₁ S₂ r (by omega), ih (by omega), hstep]; omega
  have hS₂_card : S₂.card = N - 1 := by
    have hA_eq_map : A = (Finset.univ.filter hasA').image
        (fun i : Fin m ↦ w₀ + ((wPos' (i.1 + 1) - 1 : ℕ) : ZMod n)) := by
      ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hx
        have hx1W : x + 1 ∈ W := hA_to_W x hx
        have hx1TW : (x + 1 - w₀).val ∈ T_W := Finset.mem_image_of_mem _ hx1W
        have hx1R : (x + 1 - w₀).val ∈ Set.range e := by rwa [Finset.range_orderEmbOfFin]
        obtain ⟨j, hj⟩ := hx1R
        have hxj : x + 1 = w₀ + (wPos' j.1 : ZMod n) := by
          have hval : (x + 1 - w₀).val = wPos' j.1 := by rw [hwPos'_apply, hj]
          have := ZMod.natCast_zmod_val (x + 1 - w₀)
          rw [hval] at this; linear_combination -this
        rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
        · have hj_eq : j = ⟨0, hm_pos⟩ := Fin.ext hj0
          rw [hj_eq, hwPos'_zero, Nat.cast_zero, add_zero] at hxj
          refine ⟨⟨m - 1, Nat.sub_lt hm_pos one_pos⟩, hhasA'_last, ?_⟩
          rw [show m - 1 + 1 = m by omega, hwPos'_end, Nat.cast_sub (by omega),
            ZMod.natCast_self, zero_sub, Nat.cast_one]
          linear_combination -hxj
        · have hpos := hwPos'_pos_of_pos j.1 hjpos j.2.le
          refine ⟨⟨j.1 - 1, by omega⟩, ?_, ?_⟩
          · dsimp [hasA']; rw [show j.1 - 1 + 1 = j.1 by omega]
            have hxeq : x = w₀ + ((wPos' j.1 - 1 : ℕ) : ZMod n) := by
              rw [Nat.cast_sub hpos, Nat.cast_one]; linear_combination hxj
            rw [← hxeq]; exact (Finset.mem_filter.mp hx).1
          · rw [show j.1 - 1 + 1 = j.1 by omega, Nat.cast_sub hpos, Nat.cast_one]
            linear_combination -hxj
      · rintro ⟨i, hi, rfl⟩
        refine Finset.mem_filter.mpr ⟨hi, ?_⟩
        have hpos : 1 ≤ wPos' (i.1 + 1) := by have := hwPos'_step_pos i; omega
        have heq : w₀ + ((wPos' (i.1 + 1) - 1 : ℕ) : ZMod n) + 1 =
            w₀ + (wPos' (i.1 + 1) : ZMod n) := by
          rw [Nat.cast_sub hpos, Nat.cast_one]; ring
        rw [heq]
        by_cases hi1 : i.1 + 1 < m
        · rw [hwPos'_apply ⟨i.1 + 1, hi1⟩]
          have hemem := Finset.orderEmbOfFin_mem T_W hTW_card ⟨i.1 + 1, hi1⟩
          exact (Finset.mem_filter.mp ((hTW_mem_iff _ (hTZ_lt _ (hTW_sub_TZ hemem))).mp
            hemem)).1
        · have hieq : i.1 + 1 = m := by omega
          rw [hieq, hwPos'_end, ZMod.natCast_self, add_zero]
          exact (Finset.mem_filter.mp hw₀W).1
    have hinj_a : Function.Injective
        (fun i : Fin m ↦ w₀ + ((wPos' (i.1 + 1) - 1 : ℕ) : ZMod n)) := fun i j hij ↦ by
      have hi_lt : wPos' (i.1 + 1) - 1 < n := by
        have := hwPos'_le_n (i.1 + 1) i.2; have := hwPos'_step_pos i; omega
      have hj_lt : wPos' (j.1 + 1) - 1 < n := by
        have := hwPos'_le_n (j.1 + 1) j.2; have := hwPos'_step_pos j; omega
      have hveq := congrArg ZMod.val (by linear_combination hij :
        ((wPos' (i.1 + 1) - 1 : ℕ) : ZMod n) = ((wPos' (j.1 + 1) - 1 : ℕ) : ZMod n))
      rw [ZMod.val_natCast_of_lt hi_lt, ZMod.val_natCast_of_lt hj_lt] at hveq
      have h1 : 1 ≤ wPos' (i.1 + 1) := by have := hwPos'_step_pos i; omega
      have h2 : 1 ≤ wPos' (j.1 + 1) := by have := hwPos'_step_pos j; omega
      have hpos_eq : wPos' (i.1 + 1) = wPos' (j.1 + 1) := by omega
      rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
      · have hle := hwPos'_mono (show i.1 + 1 ≤ j.1 by omega) j.2.le
        have hlt_j := hwPos'_step_pos j; omega
      · exact Fin.ext heq
      · have hle := hwPos'_mono (show j.1 + 1 ≤ i.1 by omega) i.2.le
        have hlt_i := hwPos'_step_pos i; omega
    have hcard_flt : (Finset.univ.filter hasA').card = N := by
      rw [← hA_eq_N, hA_eq_map, Finset.card_image_of_injective _ hinj_a]
    have hsum_ha : ∑ i : Fin m, (if hasA' i then 1 else 0) = N := by
      rw [← hcard_flt, Finset.sum_boole, Nat.cast_id]
    simp_rw [haStep_eq] at hsum_ha
    rw [twoEncAStep_sum hm_pos S₂] at hsum_ha; omega
  have hS₁_card : S₁.card = n - l + N := by
    have hsum_n : ∑ i : Fin m, twoEncWStep S₁ S₂ i = n := by
      have hf : Finset.univ.filter (fun i : Fin m ↦ i.1 < m) = Finset.univ := by ext i; simp
      have hp := hwPos_eq_wPos' m le_rfl
      simpa [twoEncWPos, hwPos'_end, hf] using hp
    have h1 : ∀ i : Fin m, twoEncGap S₁ i = 2 + (if i ∈ S₁ then 1 else 0) := fun i ↦ by
      dsimp [twoEncGap]; split_ifs <;> omega
    simp_rw [twoEncWStep, Finset.sum_add_distrib, h1, Finset.sum_add_distrib,
      Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter,
      twoEncAStep_sum hm_pos S₂, hS₂_card] at hsum_n
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      Nat.cast_id] at hsum_n
    omega
  have hZ_eq : twoEncZof u₀ S₁ S₂ = Z := by
    ext x; constructor
    · intro hx
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
      rcases Finset.mem_union.mp ht with htW | htA
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp htW
        rw [hwPos_eq_wPos' i.1 i.2.le, hwPos'_apply]
        have hemem := Finset.orderEmbOfFin_mem T_W hTW_card i
        exact (Finset.mem_filter.mp ((hTW_mem_iff _ (hTZ_lt _ (hTW_sub_TZ hemem))).mp
          hemem)).1
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp htA
        have ha1 := (Finset.mem_filter.mp hi).2
        have hs := twoEncWPos_succ S₁ S₂ i.1 i.2; rw [Fin.eta] at hs
        dsimp [twoEncWStep] at hs
        have hpos_eq : twoEncWPos S₁ S₂ i.1 + twoEncGap S₁ i = wPos' (i.1 + 1) - 1 := by
          rw [← hwPos_eq_wPos' (i.1 + 1) i.2]; omega
        rw [hpos_eq]
        by_cases hilt : i.1 < m - 1
        · rw [twoEncAStep_of_lt S₂ i hilt] at ha1
          by_cases hmem : ⟨i.1, hilt⟩ ∈ S₂
          · simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hmem; exact hmem
          · simp [hmem] at ha1
        · have him : i = ⟨m - 1, Nat.sub_lt hm_pos one_pos⟩ := Fin.ext (show i.1 = m - 1 by omega)
          rw [him]; exact hhasA'_last
    · intro hx
      by_cases hxW : x ∈ W
      · have hxTW : (x - w₀).val ∈ T_W := Finset.mem_image_of_mem _ hxW
        have hxR : (x - w₀).val ∈ Set.range e := by rwa [Finset.range_orderEmbOfFin]
        obtain ⟨i, hi⟩ := hxR
        refine Finset.mem_image.mpr ⟨twoEncWPos S₁ S₂ i.1, Finset.mem_union_left _
          (Finset.mem_image_of_mem _ (Finset.mem_univ i)), ?_⟩
        rw [hwPos_eq_wPos' i.1 i.2.le, hwPos'_apply, hi, ZMod.natCast_zmod_val]; dsimp [w₀]; ring
      · have hxA : x ∈ A := Finset.mem_filter.mpr
          ⟨hx, by by_contra hnot; exact hxW (Finset.mem_filter.mpr ⟨hx, hnot⟩)⟩
        have hx1W : x + 1 ∈ W := hA_to_W x hxA
        have hx1TW : (x + 1 - w₀).val ∈ T_W := Finset.mem_image_of_mem _ hx1W
        have hx1R : (x + 1 - w₀).val ∈ Set.range e := by rwa [Finset.range_orderEmbOfFin]
        obtain ⟨j, hj⟩ := hx1R
        have hxj : x + 1 = w₀ + (wPos' j.1 : ZMod n) := by
          have hval : (x + 1 - w₀).val = wPos' j.1 := by rw [hwPos'_apply, hj]
          have := ZMod.natCast_zmod_val (x + 1 - w₀)
          rw [hval] at this; linear_combination -this
        rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
        · have hj_eq : j = ⟨0, hm_pos⟩ := Fin.ext hj0
          rw [hj_eq, hwPos'_zero, Nat.cast_zero, add_zero] at hxj
          have hi := twoEncAStep_last hm_pos S₂
          refine Finset.mem_image.mpr ⟨twoEncWPos S₁ S₂ (m - 1) +
              twoEncGap S₁ ⟨m - 1, Nat.sub_lt hm_pos one_pos⟩,
            Finset.mem_union_right _ (Finset.mem_image.mpr
              ⟨⟨m - 1, Nat.sub_lt hm_pos one_pos⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩), ?_⟩
          have hs := twoEncWPos_succ S₁ S₂ (m - 1) (Nat.sub_lt hm_pos one_pos)
          rw [show m - 1 + 1 = m by omega, hwPos_eq_wPos' m le_rfl, hwPos'_end] at hs
          dsimp [twoEncWStep] at hs
          have hcast : ((twoEncWPos S₁ S₂ (m - 1) +
              twoEncGap S₁ ⟨m - 1, Nat.sub_lt hm_pos one_pos⟩ : ℕ) : ZMod n) =
              ((n - 1 : ℕ) : ZMod n) := by congr 1; omega
          rw [hcast, Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub, Nat.cast_one]
          linear_combination -hxj
        · have hilt : j.1 - 1 < m - 1 := by omega
          have him : j.1 - 1 < m := by omega
          have hpos1 := hwPos'_pos_of_pos j.1 hjpos j.2.le
          have hxj' : x = w₀ + ((wPos' j.1 - 1 : ℕ) : ZMod n) := by
            rw [Nat.cast_sub hpos1, Nat.cast_one]; linear_combination hxj
          have hjS₂ : ⟨j.1 - 1, hilt⟩ ∈ S₂ := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            dsimp [hasA']; rw [show j.1 - 1 + 1 = j.1 by omega, ← hxj']; exact hx
          have ha1 : twoEncAStep S₂ ⟨j.1 - 1, him⟩ = 1 := by
            rw [twoEncAStep_of_lt S₂ ⟨j.1 - 1, him⟩ hilt]; simp [hjS₂]
          refine Finset.mem_image.mpr ⟨twoEncWPos S₁ S₂ (j.1 - 1) +
              twoEncGap S₁ ⟨j.1 - 1, him⟩,
            Finset.mem_union_right _ (Finset.mem_image.mpr
              ⟨⟨j.1 - 1, him⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha1⟩, rfl⟩), ?_⟩
          have hs := twoEncWPos_succ S₁ S₂ (j.1 - 1) him
          rw [show j.1 - 1 + 1 = j.1 by omega, hwPos_eq_wPos' j.1 j.2.le] at hs
          dsimp [twoEncWStep] at hs
          rw [show twoEncWPos S₁ S₂ (j.1 - 1) + twoEncGap S₁ ⟨j.1 - 1, him⟩ =
            wPos' j.1 - 1 by omega]
          exact hxj'.symm
  exact ⟨S₁, S₂, hS₁_card, hS₂_card, hZ_eq⟩

private lemma orderEmbOfFin_eq_of_eq {s₁ s₂ : Finset ℕ} {m : ℕ}
    (hs : s₁ = s₂) (h₁ : s₁.card = m) (h₂ : s₂.card = m) :
    (s₁.orderEmbOfFin h₁ : Fin m → ℕ) = (s₂.orderEmbOfFin h₂ : Fin m → ℕ) := by
  subst hs; rfl

private lemma twoEncZof_injOn {n m : ℕ} (u₀ : ZMod n) (S₁ : Finset (Fin m))
    (S₂ : Finset (Fin (m - 1))) (hend : twoEncWPos S₁ S₂ m = n) :
    Set.InjOn (fun t : ℕ ↦ (u₀ + 1) + (t : ZMod n)) (twoEncT S₁ S₂) := by
  intro t₁ ht₁ t₂ ht₂ heq
  have h1 := twoEncT_lt S₁ S₂ hend t₁ ht₁
  have h2 := twoEncT_lt S₁ S₂ hend t₂ ht₂
  have hveq := congrArg ZMod.val (by linear_combination heq : (t₁ : ZMod n) = t₂)
  rwa [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hveq

private lemma twoEncZof_mem_validAbsentRightSets {n l N m : ℕ} [NeZero n]
    (hm : 0 < m) (hN : 0 < N) (hml : 2 * m + 2 * N = l) (hln : l ≤ n)
    (u₀ : ZMod n) (S₁ : Finset (Fin m)) (S₂ : Finset (Fin (m - 1)))
    (hS₁ : S₁.card = n - l + N) (hS₂ : S₂.card = N - 1) :
    twoEncZof u₀ S₁ S₂ ∈ validAbsentRightSets n l N := by
  have hend := twoEncWPos_end hm hN hml S₁ S₂ hS₁ hS₂ hln
  have hinj := twoEncZof_injOn u₀ S₁ S₂ hend
  have hTA : (twoEncTA S₁ S₂).card = N := by
    rw [twoEncTA, Finset.card_image_of_injective _ (twoEncTA_inj S₁ S₂),
      twoEncAStep_filter_card hm S₂]; omega
  have hZc : (twoEncZof u₀ S₁ S₂).card = m + N := by
    dsimp [twoEncZof]
    rw [Finset.card_image_of_injOn hinj, twoEncT,
      Finset.card_union_of_disjoint (twoEncT_disjoint S₁ S₂), twoEncTW,
      Finset.card_image_of_injective _ (twoEncTW_inj S₁ S₂), Finset.card_univ,
      Fintype.card_fin, hTA]
  have hAc : ((twoEncZof u₀ S₁ S₂).filter fun x ↦ x + 1 ∈ twoEncZof u₀ S₁ S₂).card = N := by
    rw [filter_succ_twoEncZof hm u₀ S₁ S₂ hend, Finset.card_image_of_injOn]
    · exact hTA
    · intro t₁ ht₁ t₂ ht₂ h
      exact hinj (Finset.mem_union_right _ ht₁) (Finset.mem_union_right _ ht₂) h
  exact (mem_validAbsentRightSets_iff _).mpr
    ⟨isValidAbsentRightSet_twoEncZof hm u₀ S₁ S₂ hend, by omega, hAc⟩

private abbrev TwoEncParam (n l N m : ℕ) :=
  ZMod n × (Finset.univ : Finset (Fin m)).powersetCard (n - l + N) ×
    (Finset.univ : Finset (Fin (m - 1))).powersetCard (N - 1)

private abbrev TwoEncMarked (n l N : ℕ) [NeZero n] :=
  Σ Z : validAbsentRightSets n l N, { u : ZMod n // u ∈ Z.1.filter (fun x ↦ x + 1 ∈ Z.1) }

private def twoEncToMarked {n l N m : ℕ} [NeZero n] (hn : 3 < n) (hm : 0 < m) (hN : 0 < N)
    (hml : 2 * m + 2 * N = l) (hln : l ≤ n) (p : TwoEncParam n l N m) :
    TwoEncMarked n l N :=
  let hS₁ := (Finset.mem_powersetCard.mp p.2.1.2).2
  let hS₂ := (Finset.mem_powersetCard.mp p.2.2.2).2
  ⟨⟨twoEncZof p.1 p.2.1.1 p.2.2.1,
    twoEncZof_mem_validAbsentRightSets hm hN hml hln p.1 p.2.1.1 p.2.2.1 hS₁ hS₂⟩,
   ⟨p.1, mem_filter_succ_twoEncZof_self hn hm p.1 p.2.1.1 p.2.2.1
     (twoEncWPos_end hm hN hml p.2.1.1 p.2.2.1 hS₁ hS₂ hln)⟩⟩

private lemma twoEncParam_inj {n l N m : ℕ} [NeZero n] (hm : 0 < m) (hN : 0 < N)
    (hml : 2 * m + 2 * N = l) (hln : l ≤ n)
    {u₀ : ZMod n} {S₁ S₁' : Finset (Fin m)} {S₂ S₂' : Finset (Fin (m - 1))}
    (hS₁ : S₁.card = n - l + N) (hS₂ : S₂.card = N - 1)
    (hS₁' : S₁'.card = n - l + N) (hS₂' : S₂'.card = N - 1)
    (hZ_eq : twoEncZof u₀ S₁ S₂ = twoEncZof u₀ S₁' S₂') :
    S₁ = S₁' ∧ S₂ = S₂' := by
  have hend1 := twoEncWPos_end hm hN hml S₁ S₂ hS₁ hS₂ hln
  have hend2 := twoEncWPos_end hm hN hml S₁' S₂' hS₁' hS₂' hln
  have hset_eq :
      ((twoEncZof u₀ S₁ S₂).filter (fun x ↦ x + 1 ∉ twoEncZof u₀ S₁ S₂)).image
        (fun x ↦ (x - (u₀ + 1)).val) =
      ((twoEncZof u₀ S₁' S₂').filter (fun x ↦ x + 1 ∉ twoEncZof u₀ S₁' S₂')).image
        (fun x ↦ (x - (u₀ + 1)).val) := by
    rw [hZ_eq]
  have hwPos_eq_fin : (fun i : Fin m ↦ twoEncWPos S₁ S₂ i.1) =
      (fun i : Fin m ↦ twoEncWPos S₁' S₂' i.1) := by
    rw [twoEncWPos_eq_orderEmbOfFin hm u₀ S₁ S₂ hend1,
      twoEncWPos_eq_orderEmbOfFin hm u₀ S₁' S₂' hend2]
    exact orderEmbOfFin_eq_of_eq hset_eq _ _
  have hwPos_eq_nat : ∀ r ≤ m, twoEncWPos S₁ S₂ r = twoEncWPos S₁' S₂' r := fun r hr ↦ by
    rcases lt_or_eq_of_le hr with hr_lt | rfl
    · exact congrFun hwPos_eq_fin ⟨r, hr_lt⟩
    · rw [hend1, hend2]
  have hS₂_eq : S₂ = S₂' := Finset.ext fun j ↦ by
    rw [mem_S₂_iff_pred_mem_twoEncZof u₀ S₁ S₂ hend1 j,
      mem_S₂_iff_pred_mem_twoEncZof u₀ S₁' S₂' hend2 j,
      hwPos_eq_nat (j.1 + 1) (by omega), hZ_eq]
  subst hS₂_eq
  have hS₁_eq : S₁ = S₁' := Finset.ext fun i ↦ by
    have hs1 := twoEncWPos_succ S₁ S₂ i.1 i.2; rw [Fin.eta] at hs1
    have hs2 := twoEncWPos_succ S₁' S₂ i.1 i.2; rw [Fin.eta] at hs2
    have hp0 := hwPos_eq_nat i.1 i.2.le
    have hp1 := hwPos_eq_nat (i.1 + 1) i.2
    dsimp [twoEncWStep] at hs1 hs2
    have hgap_eq : twoEncGap S₁ i = twoEncGap S₁' i := by omega
    dsimp [twoEncGap] at hgap_eq
    by_cases h1 : i ∈ S₁ <;> by_cases h2 : i ∈ S₁' <;>
      simp only [h1, h2, ↓reduceIte] at hgap_eq ⊢ <;> omega
  exact ⟨hS₁_eq, rfl⟩

private lemma card_validAbsentRightSets_pos_nat {n l N : ℕ} [NeZero n] (hn : 3 < n)
    (hl0 : 0 < l) (hln : l ≤ n) (hN : 0 < N) :
    N * (validAbsentRightSets n l N).card =
      n * fracChoose ((l : ℤ) - 2 * (N : ℤ)) 2 ((n : ℤ) - (l : ℤ) + (N : ℤ)) 1 *
        fracChoose ((l : ℤ) - 2 * (N : ℤ) - 2) 2 ((N : ℤ) - 1) 1 := by
  classical
  by_cases heven : (2 : ℤ) ∣ (l : ℤ)
  · have hmod : l % 2 = 0 := by obtain ⟨q, hq⟩ := heven; omega
    let k := l / 2
    have hlk : 2 * k = l := by omega
    have hk0 : 0 < k := by omega
    by_cases h2N : 2 * N ≤ k
    · let m := k - N
      have hm_pos : 0 < m := by omega
      have hmN : m + N = k := by omega
      have hml : 2 * m + 2 * N = l := by omega
      have hfc1 : fracChoose ((l : ℤ) - 2 * (N : ℤ)) 2 ((n : ℤ) - (l : ℤ) + (N : ℤ)) 1 =
          Nat.choose m (n - l + N) := by
        rw [fracChoose_eq_choose two_ne_zero one_ne_zero ⟨(m : ℤ), by omega⟩
          (one_dvd _) (by omega) (by omega)]
        have h1 : ((l : ℤ) - 2 * (N : ℤ)).toNat / 2 = m := by
          have : ((l : ℤ) - 2 * (N : ℤ)).toNat = 2 * m := by omega
          rw [this]; omega
        have h2 : ((n : ℤ) - (l : ℤ) + (N : ℤ)).toNat / 1 = n - l + N := by omega
        rw [h1, h2]
      have hfc2 : fracChoose ((l : ℤ) - 2 * (N : ℤ) - 2) 2 ((N : ℤ) - 1) 1 =
          Nat.choose (m - 1) (N - 1) := by
        rw [fracChoose_eq_choose two_ne_zero one_ne_zero ⟨((m - 1 : ℕ) : ℤ), by omega⟩
          (one_dvd _) (by omega) (by omega)]
        have h1 : ((l : ℤ) - 2 * (N : ℤ) - 2).toNat / 2 = m - 1 := by
          have : ((l : ℤ) - 2 * (N : ℤ) - 2).toNat = 2 * (m - 1) := by omega
          rw [this]; omega
        have h2 : ((N : ℤ) - 1).toNat / 1 = N - 1 := by omega
        rw [h1, h2]
      rw [hfc1, hfc2]
      have hcard_M : Fintype.card (TwoEncMarked n l N) = N * (validAbsentRightSets n l N).card := by
        rw [Fintype.card_sigma]
        trans (∑ _ : validAbsentRightSets n l N, N)
        · refine Finset.sum_congr rfl fun Z _ ↦ ?_
          refine Eq.trans ?_ ((mem_validAbsentRightSets_iff Z.1).mp Z.2).2.2
          convert Fintype.card_coe (Z.1.filter (fun x ↦ x + 1 ∈ Z.1))
        · rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul, mul_comm]
      have hcard_P : Fintype.card (TwoEncParam n l N m) =
          n * Nat.choose m (n - l + N) * Nat.choose (m - 1) (N - 1) := by
        rw [Fintype.card_prod, Fintype.card_prod, ZMod.card, Fintype.card_coe, Fintype.card_coe,
          Finset.card_powersetCard, Finset.card_powersetCard, Finset.card_univ, Finset.card_univ,
          Fintype.card_fin, Fintype.card_fin, mul_assoc]
      rw [← hcard_M, ← hcard_P]
      refine (Fintype.card_of_bijective
          (f := twoEncToMarked hn hm_pos hN hml hln) ⟨?_, ?_⟩).symm
      · rintro ⟨u₁, ⟨S₁, hS₁⟩, ⟨S₂, hS₂⟩⟩ ⟨u₂, ⟨S₁', hS₁'⟩, ⟨S₂', hS₂'⟩⟩ heq
        have hu_eq : u₁ = u₂ := congrArg (fun x : TwoEncMarked n l N ↦ x.2.1) heq
        subst hu_eq
        have hZ_eq : twoEncZof u₁ S₁ S₂ = twoEncZof u₁ S₁' S₂' :=
          congrArg (fun x : TwoEncMarked n l N ↦ x.1.1) heq
        obtain ⟨rfl, rfl⟩ := twoEncParam_inj hm_pos hN hml hln
          (Finset.mem_powersetCard.mp hS₁).2 (Finset.mem_powersetCard.mp hS₂).2
          (Finset.mem_powersetCard.mp hS₁').2 (Finset.mem_powersetCard.mp hS₂').2 hZ_eq
        rfl
      · rintro ⟨⟨Z, hZ⟩, ⟨u₀, hu₀⟩⟩
        obtain ⟨S₁, S₂, hS₁_card, hS₂_card, hZ_eq⟩ :=
          exists_param_of_validAbsentRightSet hn hln hN hm_pos hml hZ hu₀
        have hmk_eq : ∀ {x y : TwoEncMarked n l N},
            x.1.1 = y.1.1 → x.2.1 = y.2.1 → x = y := by
          rintro ⟨⟨_, _⟩, ⟨_, _⟩⟩ ⟨⟨_, _⟩, ⟨_, _⟩⟩ rfl rfl; rfl
        exact ⟨⟨u₀, ⟨S₁, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS₁_card⟩⟩,
          ⟨S₂, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS₂_card⟩⟩⟩, hmk_eq hZ_eq rfl⟩
    · have hempty : validAbsentRightSets n l N = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro Z hZ
        obtain ⟨hvalid, hZc2, hAcard⟩ := (mem_validAbsentRightSets_iff Z).mp hZ
        let A := Z.filter (fun x ↦ x + 1 ∈ Z)
        let W := Z.filter (fun x ↦ x + 1 ∉ Z)
        have hA_eq_N : A.card = N := hAcard
        have hAW_card : A.card + W.card = Z.card :=
          Finset.card_filter_add_card_filter_not (fun x ↦ x + 1 ∈ Z)
        have hsub : A.image (· + 1) ⊆ W := fun y hy ↦ by
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
          exact succ_mem_filter_not_of_valid hvalid hx
        have hle := (Finset.card_image_of_injective A (add_left_injective 1)).symm.le.trans
          (Finset.card_le_card hsub)
        omega
      have hfc2_zero : fracChoose ((l : ℤ) - 2 * (N : ℤ) - 2) 2 ((N : ℤ) - 1) 1 = 0 := by
        by_cases hleN : k ≤ N
        · exact fracChoose_of_neg_left (by omega)
        · rw [fracChoose_eq_choose two_ne_zero one_ne_zero ⟨((k - N - 1 : ℕ) : ℤ), by omega⟩
            (one_dvd _) (by omega) (by omega)]
          have h1 : ((l : ℤ) - 2 * (N : ℤ) - 2).toNat / 2 = k - N - 1 := by
            have : ((l : ℤ) - 2 * (N : ℤ) - 2).toNat = 2 * (k - N - 1) := by omega
            rw [this]; omega
          have h2 : ((N : ℤ) - 1).toNat / 1 = N - 1 := by omega
          rw [h1, h2]
          exact Nat.choose_eq_zero_of_lt (by omega)
      rw [hempty, Finset.card_empty, mul_zero, hfc2_zero, mul_zero]
  · have hndvd : ¬ (2 : ℤ) ∣ ((l : ℤ) - 2 * (N : ℤ)) := fun ⟨q, hq⟩ ↦
      heven ⟨q + N, by omega⟩
    rw [fracChoose_of_not_dvd_left hndvd, mul_zero, zero_mul]
    have hempty : validAbsentRightSets n l N = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro Z hZ
      have hZc := ((mem_validAbsentRightSets_iff Z).mp hZ).2.1
      exact heven ⟨Z.card, by omega⟩
    simp [hempty]

/-- Exact rational count of pseudo orbits of length `0 < l ≤ n` on `C_n^+(1, 3)` (`3 < n`)
having `N > 0` `2`-encounters of length zero and no other self-intersections. -/
theorem card_pseudoOrbits_twoEncounters_secondFamily
    {n l N : ℕ} [NeZero n] (hn : 3 < n) (hl0 : 0 < l) (hln : l ≤ n) (hN : 0 < N) :
    (Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant n 1 3) //
      p.length = l ∧ p.OnlyTwoEncountersOfLengthZero N } : ℚ) =
      (2 : ℚ) ^ N * ((n : ℚ) / (N : ℚ)) *
        (fracChoose ((l : ℤ) - 2 * (N : ℤ)) 2 ((n : ℤ) - (l : ℤ) + (N : ℤ)) 1 : ℚ) *
        (fracChoose ((l : ℤ) - 2 * (N : ℤ) - 2) 2 ((N : ℤ) - 1) 1 : ℚ) := by
  rw [card_pseudoOrbits_onlyTwoEncounters_eq_card_validBondSets hn,
    card_validBondSets_eq_sum_walkSums hn hl0 hln,
    card_validBondSetsWalkSum_one_of_pos hn hN,
    card_validBondSetsWalkSum_three_of_pos hn hln hN,
    card_validBondSetsWalkSum_two_eq_card_validAbsentRightSets hn,
    zero_add, add_zero]
  have hN_ne : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hnat := card_validAbsentRightSets_pos_nat hn hl0 hln hN
  have hq : (N : ℚ) * ((validAbsentRightSets n l N).card : ℚ) =
      (n : ℚ) * (fracChoose ((l : ℤ) - 2 * (N : ℤ)) 2 ((n : ℤ) - (l : ℤ) + (N : ℤ)) 1 : ℚ) *
        (fracChoose ((l : ℤ) - 2 * (N : ℤ) - 2) 2 ((N : ℤ) - 1) 1 : ℚ) := by
    exact_mod_cast hnat
  have hdiv : ((validAbsentRightSets n l N).card : ℚ) =
      ((n : ℚ) / (N : ℚ)) *
        (fracChoose ((l : ℤ) - 2 * (N : ℤ)) 2 ((n : ℤ) - (l : ℤ) + (N : ℤ)) 1 : ℚ) *
        (fracChoose ((l : ℤ) - 2 * (N : ℤ) - 2) 2 ((N : ℤ) - 1) 1 : ℚ) := by
    field_simp [hN_ne]; linarith
  push_cast
  rw [hdiv]
  ring

/-- Exact rational count of primitive pseudo orbits of length `0 < l ≤ n` on `C_n^+(1, 3)`
(`3 < n`) having `N > 0` `2`-encounters of length zero and no other self-intersections. -/
theorem card_primitivePseudoOrbits_twoEncounters_secondFamily
    {n l N : ℕ} [NeZero n] (hn : 3 < n) (hl0 : 0 < l) (hln : l ≤ n) (hN : 0 < N) :
    (Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant n 1 3) //
      p.length = l ∧ p.IsPrimitive ∧ p.OnlyTwoEncountersOfLengthZero N } : ℚ) =
      (2 : ℚ) ^ N * ((n : ℚ) / (N : ℚ)) *
        (fracChoose ((l : ℤ) - 2 * (N : ℤ)) 2 ((n : ℤ) - (l : ℤ) + (N : ℤ)) 1 : ℚ) *
        (fracChoose ((l : ℤ) - 2 * (N : ℤ) - 2) 2 ((N : ℤ) - 1) 1 : ℚ) := by
  let e : { p : PseudoOrbit (Digraph.twoArcCirculant n 1 3) //
      p.length = l ∧ p.IsPrimitive ∧ p.OnlyTwoEncountersOfLengthZero N } ≃
      { p : PseudoOrbit (Digraph.twoArcCirculant n 1 3) //
        p.length = l ∧ p.OnlyTwoEncountersOfLengthZero N } :=
    { toFun := fun p ↦ ⟨p.1, p.2.1, p.2.2.2⟩
      invFun := fun p ↦ ⟨p.1, p.2.1, p.2.2.isPrimitive, p.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e, card_pseudoOrbits_twoEncounters_secondFamily hn hl0 hln hN]

/-! ### 2. Maximum Number of 2-Encounters of Length Zero (Corollary 4.6) -/

/-- Natural-number upper bound on the number `N > 0` of `2`-encounters of length zero for a
pseudo orbit of length `0 < l ≤ n` on `C_n^+(1, 3)` (`3 < n`). -/
theorem max_twoEncounters_secondFamily_nat
    {n l N : ℕ} (hn : 3 < n) (hl0 : 0 < l) (hln : l ≤ n) (hN : 0 < N)
    (hex : ∃ p : PseudoOrbit (Digraph.twoArcCirculant n 1 3),
      p.length = l ∧ p.OnlyTwoEncountersOfLengthZero N) :
    2 * n + 4 * N ≤ 3 * l ∧ 4 * N ≤ 3 * l - 2 * n := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨p, hlen, hp⟩ := hex
  have hcard_pos : 0 < (Fintype.card { q : PseudoOrbit (Digraph.twoArcCirculant n 1 3) //
      q.length = l ∧ q.OnlyTwoEncountersOfLengthZero N } : ℚ) := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨⟨p, hlen, hp⟩⟩ :
      0 < Fintype.card { q : PseudoOrbit (Digraph.twoArcCirculant n 1 3) //
        q.length = l ∧ q.OnlyTwoEncountersOfLengthZero N })
  rw [card_pseudoOrbits_twoEncounters_secondFamily hn hl0 hln hN] at hcard_pos
  have hfc1_pos : 0 < fracChoose ((l : ℤ) - 2 * (N : ℤ)) 2 ((n : ℤ) - (l : ℤ) + (N : ℤ)) 1 := by
    by_contra h0
    have h0' : fracChoose ((l : ℤ) - 2 * (N : ℤ)) 2 ((n : ℤ) - (l : ℤ) + (N : ℤ)) 1 = 0 := by
      omega
    rw [h0', Nat.cast_zero, mul_zero, zero_mul] at hcard_pos
    exact lt_irrefl 0 hcard_pos
  obtain ⟨_, _, hdvd2, _, ha0, _, hle⟩ := fracChoose_pos_iff.mp hfc1_pos
  have h2m : ((l : ℤ) - 2 * (N : ℤ)).toNat / 2 * 2 = ((l : ℤ) - 2 * (N : ℤ)).toNat := by
    obtain ⟨q, hq⟩ := hdvd2
    have hq0 : 0 ≤ q := by omega
    have hto : ((l : ℤ) - 2 * (N : ℤ)).toNat = 2 * q.toNat := by omega
    rw [hto]; omega
  have hdiv1 : ((n : ℤ) - (l : ℤ) + (N : ℤ)).toNat / 1 = ((n : ℤ) - (l : ℤ) + (N : ℤ)).toNat :=
    Nat.div_one _
  rw [hdiv1] at hle
  have hmul : 2 * ((n : ℤ) - (l : ℤ) + (N : ℤ)).toNat ≤ ((l : ℤ) - 2 * (N : ℤ)).toNat := by
    omega
  have hnat1 : 2 * n + 4 * N ≤ 3 * l := by omega
  exact ⟨hnat1, by omega⟩

/-- Rational chain inequality `N ≤ (3l - 2n) / 4 ≤ l / 4 ≤ n / 4` for a pseudo orbit of length
`0 < l ≤ n` with `N > 0` `2`-encounters of length zero on `C_n^+(1, 3)` (`3 < n`). -/
theorem max_twoEncounters_secondFamily
    {n l N : ℕ} (hn : 3 < n) (hl0 : 0 < l) (hln : l ≤ n) (hN : 0 < N)
    (hex : ∃ p : PseudoOrbit (Digraph.twoArcCirculant n 1 3),
      p.length = l ∧ p.OnlyTwoEncountersOfLengthZero N) :
    (N : ℚ) ≤ (3 * (l : ℚ) - 2 * (n : ℚ)) / 4 ∧
      (3 * (l : ℚ) - 2 * (n : ℚ)) / 4 ≤ (l : ℚ) / 4 ∧
      (l : ℚ) / 4 ≤ (n : ℚ) / 4 := by
  have hnat := (max_twoEncounters_secondFamily_nat hn hl0 hln hN hex).1
  have hq1 : (2 * (n : ℚ) + 4 * (N : ℚ) ≤ 3 * (l : ℚ)) := by exact_mod_cast hnat
  have hq2 : (l : ℚ) ≤ (n : ℚ) := by exact_mod_cast hln
  refine ⟨by linarith, by linarith, by linarith⟩

/-! ### 3. Appendix B and Table 2 Verification Witnesses -/

private lemma primNSI_lt {n l c : ℕ} [NeZero n] (hn : 3 < n) (hl0 : 0 < l) (hlt : l < n)
    (heq : ((n : ℚ) / (l : ℚ)) * (fracChoose (l : ℤ) 1 ((n : ℤ) - (l : ℤ)) 2 : ℚ) +
      ((2 * (n : ℚ)) / (l : ℚ)) * (fracChoose (l : ℤ) 2 ((n : ℤ) - (l : ℤ)) 1 : ℚ) = (c : ℚ) := by
      simp only [fracChoose_def, Int.dvd_iff_emod_eq_zero]; norm_num [Nat.choose]) :
    Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant n 1 3) //
      p.length = l ∧ p.IsPrimitive ∧ p.NoSelfIntersection } = c :=
  (Nat.cast_inj (R := ℚ)).mp <|
    (card_primitivePseudoOrbits_noSelfIntersection_secondFamily hn hl0 hlt.le).trans
      (by simpa [hlt] using heq)

private lemma primNSI_odd {n : ℕ} [NeZero n] (hn : 3 < n) (hodd : Odd n) :
    Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant n 1 3) //
      p.length = n ∧ p.IsPrimitive ∧ p.NoSelfIntersection } = 2 :=
  (Nat.cast_inj (R := ℚ)).mp <|
    (card_primitivePseudoOrbits_noSelfIntersection_secondFamily hn (by omega) le_rfl).trans
      (by simp [hodd])

private lemma primNSI_even {n : ℕ} [NeZero n] (hn : 3 < n) (heven : ¬ Odd n) :
    Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant n 1 3) //
      p.length = n ∧ p.IsPrimitive ∧ p.NoSelfIntersection } = 4 :=
  (Nat.cast_inj (R := ℚ)).mp <|
    (card_primitivePseudoOrbits_noSelfIntersection_secondFamily hn (by omega) le_rfl).trans
      (by simp [heven])

private lemma primTwoEnc_eq {n l N c : ℕ} [NeZero n] (hn : 3 < n) (hl0 : 0 < l)
    (hln : l ≤ n) (hN : 0 < N)
    (heq : (2 : ℚ) ^ N * ((n : ℚ) / (N : ℚ)) *
      (fracChoose ((l : ℤ) - 2 * (N : ℤ)) 2 ((n : ℤ) - (l : ℤ) + (N : ℤ)) 1 : ℚ) *
      (fracChoose ((l : ℤ) - 2 * (N : ℤ) - 2) 2 ((N : ℤ) - 1) 1 : ℚ) = (c : ℚ) := by
      simp only [fracChoose_def, Int.dvd_iff_emod_eq_zero]; norm_num [Nat.choose]) :
    Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant n 1 3) //
      p.length = l ∧ p.IsPrimitive ∧ p.OnlyTwoEncountersOfLengthZero N } = c :=
  (Nat.cast_inj (R := ℚ)).mp <|
    (card_primitivePseudoOrbits_twoEncounters_secondFamily hn hl0 hln hN).trans heq

/-- Verification of Table 2 / Appendix B primitive pseudo-orbit counts on `C_n^+(1, 3)`
for `5 ≤ n ≤ 10` and `N ∈ {0, 1, 2}`. -/
theorem appendixB_secondFamily_counts :
    -- n = 5
    Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 5 1 3) //
      p.length = 3 ∧ p.IsPrimitive ∧ p.NoSelfIntersection } = 5 ∧
    Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 5 1 3) //
      p.length = 4 ∧ p.IsPrimitive ∧ p.NoSelfIntersection } = 5 ∧
    Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 5 1 3) //
      p.length = 5 ∧ p.IsPrimitive ∧ p.NoSelfIntersection } = 2 ∧
    Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 5 1 3) //
      p.length = 5 ∧ p.IsPrimitive ∧ p.OnlyTwoEncountersOfLengthZero 1 } = 0 ∧
    -- n = 6
    Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 6 1 3) //
      p.length = 2 ∧ p.IsPrimitive ∧ p.NoSelfIntersection } = 3 ∧
    Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 6 1 3) //
      p.length = 4 ∧ p.IsPrimitive ∧ p.NoSelfIntersection } = 9 ∧
    Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 6 1 3) //
      p.length = 6 ∧ p.IsPrimitive ∧ p.NoSelfIntersection } = 4 ∧
    Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 6 1 3) //
      p.length = 6 ∧ p.IsPrimitive ∧ p.OnlyTwoEncountersOfLengthZero 1 } = 24 ∧
    Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 6 1 3) //
      p.length = 6 ∧ p.IsPrimitive ∧ p.OnlyTwoEncountersOfLengthZero 2 } = 0 ∧
    -- n = 7
    Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 7 1 3) //
      p.length = 3 ∧ p.IsPrimitive ∧ p.NoSelfIntersection } = 7 ∧
    Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 7 1 3) //
      p.length = 5 ∧ p.IsPrimitive ∧ p.NoSelfIntersection } = 7 ∧
    Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 7 1 3) //
      p.length = 6 ∧ p.IsPrimitive ∧ p.NoSelfIntersection } = 7 ∧
    Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 7 1 3) //
      p.length = 6 ∧ p.IsPrimitive ∧ p.OnlyTwoEncountersOfLengthZero 1 } = 14 ∧
    Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 7 1 3) //
      p.length = 6 ∧ p.IsPrimitive ∧ p.OnlyTwoEncountersOfLengthZero 2 } = 0 ∧
    Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 7 1 3) //
      p.length = 7 ∧ p.IsPrimitive ∧ p.NoSelfIntersection } = 2 ∧
    -- n = 8
    Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 8 1 3) //
      p.length = 4 ∧ p.IsPrimitive ∧ p.NoSelfIntersection } = 12 ∧
    Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 8 1 3) //
      p.length = 6 ∧ p.IsPrimitive ∧ p.NoSelfIntersection } = 16 ∧
    Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 8 1 3) //
      p.length = 6 ∧ p.IsPrimitive ∧ p.OnlyTwoEncountersOfLengthZero 1 } = 0 ∧
    Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 8 1 3) //
      p.length = 8 ∧ p.IsPrimitive ∧ p.NoSelfIntersection } = 4 ∧
    Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 8 1 3) //
      p.length = 8 ∧ p.IsPrimitive ∧ p.OnlyTwoEncountersOfLengthZero 1 } = 48 ∧
    Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 8 1 3) //
      p.length = 8 ∧ p.IsPrimitive ∧ p.OnlyTwoEncountersOfLengthZero 2 } = 16 ∧
    -- n = 9
    Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 9 1 3) //
      p.length = 3 ∧ p.IsPrimitive ∧ p.NoSelfIntersection } = 3 ∧
    Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 9 1 3) //
      p.length = 5 ∧ p.IsPrimitive ∧ p.NoSelfIntersection } = 18 ∧
    Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 9 1 3) //
      p.length = 6 ∧ p.IsPrimitive ∧ p.NoSelfIntersection } = 3 ∧
    Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 9 1 3) //
      p.length = 7 ∧ p.IsPrimitive ∧ p.NoSelfIntersection } = 9 ∧
    Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 9 1 3) //
      p.length = 8 ∧ p.IsPrimitive ∧ p.NoSelfIntersection } = 9 ∧
    Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 9 1 3) //
      p.length = 8 ∧ p.IsPrimitive ∧ p.OnlyTwoEncountersOfLengthZero 1 } = 54 ∧
    Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 9 1 3) //
      p.length = 8 ∧ p.IsPrimitive ∧ p.OnlyTwoEncountersOfLengthZero 2 } = 0 ∧
    Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 9 1 3) //
      p.length = 9 ∧ p.IsPrimitive ∧ p.NoSelfIntersection } = 2 ∧
    -- n = 10
    Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 10 1 3) //
      p.length = 4 ∧ p.IsPrimitive ∧ p.NoSelfIntersection } = 10 ∧
    Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 10 1 3) //
      p.length = 6 ∧ p.IsPrimitive ∧ p.NoSelfIntersection } = 25 ∧
    Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 10 1 3) //
      p.length = 8 ∧ p.IsPrimitive ∧ p.NoSelfIntersection } = 25 ∧
    Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 10 1 3) //
      p.length = 8 ∧ p.IsPrimitive ∧ p.OnlyTwoEncountersOfLengthZero 1 } = 20 ∧
    Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 10 1 3) //
      p.length = 8 ∧ p.IsPrimitive ∧ p.OnlyTwoEncountersOfLengthZero 2 } = 0 ∧
    Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 10 1 3) //
      p.length = 10 ∧ p.IsPrimitive ∧ p.NoSelfIntersection } = 4 ∧
    Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 10 1 3) //
      p.length = 10 ∧ p.IsPrimitive ∧ p.OnlyTwoEncountersOfLengthZero 1 } = 80 ∧
    Fintype.card { p : PseudoOrbit (Digraph.twoArcCirculant 10 1 3) //
      p.length = 10 ∧ p.IsPrimitive ∧ p.OnlyTwoEncountersOfLengthZero 2 } = 120 := by
  refine ⟨
    primNSI_lt (by decide) (by decide) (by decide),
    primNSI_lt (by decide) (by decide) (by decide),
    primNSI_odd (by decide) (by decide),
    primTwoEnc_eq (by decide) (by decide) (by decide) (by decide),
    primNSI_lt (by decide) (by decide) (by decide),
    primNSI_lt (by decide) (by decide) (by decide),
    primNSI_even (by decide) (by decide),
    primTwoEnc_eq (by decide) (by decide) (by decide) (by decide),
    primTwoEnc_eq (by decide) (by decide) (by decide) (by decide),
    primNSI_lt (by decide) (by decide) (by decide),
    primNSI_lt (by decide) (by decide) (by decide),
    primNSI_lt (by decide) (by decide) (by decide),
    primTwoEnc_eq (by decide) (by decide) (by decide) (by decide),
    primTwoEnc_eq (by decide) (by decide) (by decide) (by decide),
    primNSI_odd (by decide) (by decide),
    primNSI_lt (by decide) (by decide) (by decide),
    primNSI_lt (by decide) (by decide) (by decide),
    primTwoEnc_eq (by decide) (by decide) (by decide) (by decide),
    primNSI_even (by decide) (by decide),
    primTwoEnc_eq (by decide) (by decide) (by decide) (by decide),
    primTwoEnc_eq (by decide) (by decide) (by decide) (by decide),
    primNSI_lt (by decide) (by decide) (by decide),
    primNSI_lt (by decide) (by decide) (by decide),
    primNSI_lt (by decide) (by decide) (by decide),
    primNSI_lt (by decide) (by decide) (by decide),
    primNSI_lt (by decide) (by decide) (by decide),
    primTwoEnc_eq (by decide) (by decide) (by decide) (by decide),
    primTwoEnc_eq (by decide) (by decide) (by decide) (by decide),
    primNSI_odd (by decide) (by decide),
    primNSI_lt (by decide) (by decide) (by decide),
    primNSI_lt (by decide) (by decide) (by decide),
    primNSI_lt (by decide) (by decide) (by decide),
    primTwoEnc_eq (by decide) (by decide) (by decide) (by decide),
    primTwoEnc_eq (by decide) (by decide) (by decide) (by decide),
    primNSI_even (by decide) (by decide),
    primTwoEnc_eq (by decide) (by decide) (by decide) (by decide),
    primTwoEnc_eq (by decide) (by decide) (by decide) (by decide)⟩

private def appendixBCircuitN6L6 : Circuit (Digraph.twoArcCirculant 6 1 3) where
  vertices := [(0 : ZMod 6), 1, 2, 3, 0, 3]
  nonempty := by simp
  chain := by
    refine List.isChain_cons_cons.mpr ⟨by decide, List.isChain_cons_cons.mpr ⟨by decide,
      List.isChain_cons_cons.mpr ⟨by decide, List.isChain_cons_cons.mpr ⟨by decide,
      List.isChain_cons_cons.mpr ⟨by decide, List.isChain_singleton _⟩⟩⟩⟩⟩
  closed := by decide

/-- Explicit Appendix B witness on `C_6^+(1, 3)` (`n = 6, l = 6`): the primitive circuit
`(0, 1, 2, 3, 0, 3)` gives a primitive pseudo orbit of length `6` that has a `2`-encounter of
length at least `1` (repeating bond `(3, 0)`), hence satisfies neither `NoSelfIntersection` nor
`OnlyTwoEncountersOfLengthZero N` for any `N`. -/
theorem appendixB_n6_l6_geOneEncounter_witness :
    ∃ p : PseudoOrbit (Digraph.twoArcCirculant 6 1 3),
      p.length = 6 ∧ p.IsPrimitive ∧ ¬ p.NoSelfIntersection ∧
        ∀ N : ℕ, ¬ p.OnlyTwoEncountersOfLengthZero N := by
  let c := appendixBCircuitN6L6
  let p : PseudoOrbit (Digraph.twoArcCirculant 6 1 3) := ⟨{PeriodicOrbit.mk c}⟩
  have hc_verts : c.vertices = [(0 : ZMod 6), 1, 2, 3, 0, 3] := rfl
  have hc_len : c.length = 6 := by simp [Circuit.length_def, hc_verts]
  have hprim_c : c.IsPrimitive := by
    intro d hd hlt hrot
    rw [hc_verts] at hrot
    rw [hc_len] at hlt
    have hcases : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl <;> exact absurd hrot (by decide)
  have hprim_p : p.IsPrimitive := by
    rw [PseudoOrbit.isPrimitive_def]
    refine ⟨Multiset.nodup_singleton _, fun γ hγ ↦ ?_⟩
    rw [Multiset.mem_singleton] at hγ; subst hγ
    exact (PeriodicOrbit.isPrimitive_mk c).mpr hprim_c
  have hnot_nodup : ¬ p.bonds.Nodup := by
    have hpb : p.bonds = (c.bonds : Multiset _) := by
      simp [p, PseudoOrbit.bonds_def, Multiset.map_singleton, Multiset.sum_singleton,
        PeriodicOrbit.bonds_mk]
    intro hnodup
    rw [hpb, Multiset.coe_nodup] at hnodup
    have h3 : c.bonds[3]'(by simp [hc_len]) = ⟨(3 : ZMod 6), 0, by decide⟩ := by
      rw [c.getElem_bonds]; ext1
      · change c.vertices[3]'(by simp [hc_verts]) = 3; simp [hc_verts]
      · change c.vertices[(3 + 1) % c.length]'(Nat.mod_lt _ c.length_pos) = 0
        simp [hc_verts, hc_len]
    have h5 : c.bonds[5]'(by simp [hc_len]) = ⟨(3 : ZMod 6), 0, by decide⟩ := by
      rw [c.getElem_bonds]; ext1
      · change c.vertices[5]'(by simp [hc_verts]) = 3; simp [hc_verts]
      · change c.vertices[(5 + 1) % c.length]'(Nat.mod_lt _ c.length_pos) = 0
        simp [hc_verts, hc_len]
    have hid := hnodup.getElem_inj_iff.mp (h3.trans h5.symm)
    omega
  refine ⟨p, ?_, hprim_p, ?_, fun N hN ↦ hnot_nodup hN.1⟩
  · simp [p, PseudoOrbit.length_def, hc_len]
  · intro hns; exact hnot_nodup (Multiset.Nodup.of_map Bond.origin (p.map_origin_bonds ▸ hns))

end Papers.arxiv_2107_13051
