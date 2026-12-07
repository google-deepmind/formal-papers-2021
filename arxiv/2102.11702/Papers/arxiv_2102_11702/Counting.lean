module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Green, "Lower bounds for corner-free
   sets", arXiv:2102.11702, https://arxiv.org/abs/2102.11702. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_11702.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counting Bounds for Corner-Free Slice-Sphere Sets

This module proves the cardinality lower bounds for the digit-slice boxes and corner-free sphere
slices `A_r` in Ben Green's lower bound for corner-free sets (`arXiv:2102.11702v2`), formalized
under standard Lean axioms:

- **Single-coordinate digit slice**: `digitSlice q` collects pairs `(a, b) ∈ {0, ..., q - 1}^2`
  with `q / 2 ≤ a + b < 3 * q / 2`, satisfying `(3 * q^2 - 4 * q - 3) / 4 ≤ (digitSlice q).card`
  and `(digitSlice q).card ≤ q^2` (`card_digitSlice_le`, `card_digitSlice_ge`).
- **Full `d`-dimensional digit-slice box**: `fullSliceBox q d` collects pairs
  `(x, y) ∈ {0, ..., q^d - 1}^2` whose base-`q` digits lie in `digitSlice q` at every coordinate,
  with exact cardinality `(digitSlice q).card ^ d` (`card_fullSliceBox`).
- **Off-diagonal slice box and pigeonhole sphere slice**: `sliceBoxOffDiag q d` removes the
  coordinate axes and diagonal from `fullSliceBox q d`, yielding
  `q^(2d) * (3 / 4 - 5 / q)^d ≤ (sliceBoxOffDiag q d).card` for `d ≥ 1` and `q ≥ 8`
  (`card_sliceBoxOffDiag_ge`), and by pigeonhole over `1 ≤ r ≤ d * (q - 1)^2` there exists `r`
  with `(q^d)^2 * (d * q^2)⁻¹ * (3 / 4 - 5 / q)^d ≤ (cornerFreeSet q d r).card`
  (`exists_pos_card_cornerFreeSet_ge`).

## Main declarations

* `Papers.arxiv_2102_11702.digitSlice`, `Papers.arxiv_2102_11702.digitSlice_def`,
  `Papers.arxiv_2102_11702.mem_digitSlice`
* `Papers.arxiv_2102_11702.card_digitSlice_le`,
  `Papers.arxiv_2102_11702.card_digitSlice_ge`
* `Papers.arxiv_2102_11702.fullSliceBox`, `Papers.arxiv_2102_11702.fullSliceBox_def`,
  `Papers.arxiv_2102_11702.mem_fullSliceBox`, `Papers.arxiv_2102_11702.card_fullSliceBox`
* `Papers.arxiv_2102_11702.sliceBoxOffDiag`,
  `Papers.arxiv_2102_11702.sliceBoxOffDiag_def`,
  `Papers.arxiv_2102_11702.mem_sliceBoxOffDiag`
* `Papers.arxiv_2102_11702.card_sliceBoxOffDiag_ge`
* `Papers.arxiv_2102_11702.exists_pos_card_cornerFreeSet_ge`

## Source correspondence

Corresponds to `main.tex`, counting and pigeonhole argument for
`#A_r` (`arXiv:2102.11702v2`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_11702

open Finset
open scoped BigOperators

private lemma slice_ineq_iff_real' (q a b : ℕ) :
    (q ≤ 2 * (a + b) ∧ 2 * (a + b) < 3 * q) ↔
      ((q : ℝ) / 2 ≤ (a : ℝ) + (b : ℝ) ∧ (a : ℝ) + (b : ℝ) < 3 * (q : ℝ) / 2) := by
  constructor
  · rintro ⟨h1, h2⟩
    have h1r : (q : ℝ) ≤ 2 * ((a : ℝ) + (b : ℝ)) := by exact_mod_cast h1
    have h2r : 2 * ((a : ℝ) + (b : ℝ)) < 3 * (q : ℝ) := by exact_mod_cast h2
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    have h1r : (q : ℝ) ≤ ((2 * (a + b) : ℕ) : ℝ) := by push_cast; linarith
    have h2r : ((2 * (a + b) : ℕ) : ℝ) < ((3 * q : ℕ) : ℝ) := by push_cast; linarith
    exact ⟨Nat.cast_le.mp h1r, Nat.cast_lt.mp h2r⟩

/-! ### 1. Single-coordinate digit slice -/

/-- The single-coordinate digit slice of pairs `(a, b) ∈ {0, ..., q - 1}^2` satisfying
`q / 2 ≤ a + b < 3 * q / 2`. -/
def digitSlice (q : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range q ×ˢ Finset.range q).filter
    (fun p ↦ q ≤ 2 * (p.1 + p.2) ∧ 2 * (p.1 + p.2) < 3 * q)

/-- Definitional unfolding of `digitSlice`. -/
lemma digitSlice_def (q : ℕ) :
    digitSlice q =
      (Finset.range q ×ˢ Finset.range q).filter
        (fun p ↦ q ≤ 2 * (p.1 + p.2) ∧ 2 * (p.1 + p.2) < 3 * q) :=
  rfl

private lemma mem_digitSlice_nat {q a b : ℕ} :
    (a, b) ∈ digitSlice q ↔ a < q ∧ b < q ∧ q ≤ 2 * (a + b) ∧ 2 * (a + b) < 3 * q := by
  simp only [digitSlice_def, mem_filter, mem_product, mem_range, and_assoc]

/-- Membership characterization for `digitSlice q`. -/
@[simp]
lemma mem_digitSlice {q a b : ℕ} :
    (a, b) ∈ digitSlice q ↔
      a < q ∧ b < q ∧ (q : ℝ) / 2 ≤ (a : ℝ) + (b : ℝ) ∧ (a : ℝ) + (b : ℝ) < 3 * (q : ℝ) / 2 := by
  simp only [mem_digitSlice_nat, slice_ineq_iff_real']

/-- Upper bound `(digitSlice q).card ≤ q ^ 2`. -/
theorem card_digitSlice_le (q : ℕ) : (digitSlice q).card ≤ q ^ 2 := by
  calc
    (digitSlice q).card ≤ (Finset.range q ×ˢ Finset.range q).card :=
      Finset.card_filter_le _ _
    _ = q ^ 2 := by
      rw [Finset.card_product, Finset.card_range, sq]

private lemma two_mul_sum_sub_eq (k : ℕ) :
    2 * ∑ a ∈ Finset.range k, (k - a) = k * (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ']
    simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
    linarith

/-- Lower bound `(3 * (q : ℝ) ^ 2 - 4 * (q : ℝ) - 3) / 4 ≤ ((digitSlice q).card : ℝ)`. -/
theorem card_digitSlice_ge (q : ℕ) :
    (3 * (q : ℝ) ^ 2 - 4 * (q : ℝ) - 3) / 4 ≤ ((digitSlice q).card : ℝ) := by
  let S := Finset.range q ×ˢ Finset.range q
  let low := S.filter (fun p ↦ 2 * (p.1 + p.2) < q)
  let high := S.filter (fun p ↦ 3 * q ≤ 2 * (p.1 + p.2))
  have hlow : ∀ a b, (a, b) ∈ low ↔ a < q ∧ b < q ∧ 2 * (a + b) < q := by
    intro a b
    simp [low, S, and_assoc]
  have hhigh : ∀ a b, (a, b) ∈ high ↔ a < q ∧ b < q ∧ 3 * q ≤ 2 * (a + b) := by
    intro a b
    simp [high, S, and_assoc]
  have hcov : S ⊆ low ∪ (digitSlice q ∪ high) := by
    intro ⟨a, b⟩ hab
    simp only [S, mem_product, mem_range] at hab
    rw [mem_union, mem_union, hlow, hhigh, mem_digitSlice_nat]
    omega
  have hcard_union : q ^ 2 ≤ low.card + ((digitSlice q).card + high.card) := by
    calc
      q ^ 2 = S.card := by simp [S, sq]
      _ ≤ (low ∪ (digitSlice q ∪ high)).card := Finset.card_le_card hcov
      _ ≤ low.card + (digitSlice q ∪ high).card := Finset.card_union_le _ _
      _ ≤ low.card + ((digitSlice q).card + high.card) :=
        Nat.add_le_add_left (Finset.card_union_le _ _) _
  have hhigh_le : high.card ≤ low.card := by
    refine Finset.card_le_card_of_injOn (fun p ↦ (q - 1 - p.1, q - 1 - p.2)) ?_ ?_
    · intro ⟨a, b⟩ hab
      simp only [Finset.mem_coe] at hab ⊢
      rw [hhigh] at hab
      rw [hlow]
      omega
    · intro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
      simp only [Finset.mem_coe] at h₁ h₂
      rw [hhigh] at h₁ h₂
      simp only [Prod.mk.injEq] at heq
      ext <;> omega
  let k := (q + 1) / 2
  have hlow_le : low.card ≤ ∑ a ∈ Finset.range k, (k - a) := by
    have hsigma :
        low.card ≤ ((Finset.range k).sigma (fun a ↦ Finset.range (k - a))).card := by
      refine Finset.card_le_card_of_injOn (fun p ↦ ⟨p.1, p.2⟩) ?_ ?_
      · intro ⟨a, b⟩ hab
        simp only [Finset.mem_coe] at hab ⊢
        rw [hlow] at hab
        rw [mem_sigma, mem_range, mem_range]
        dsimp only
        omega
      · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ heq
        cases heq
        rfl
    simpa [Finset.card_sigma] using hsigma
  have hnat : q ^ 2 ≤ (digitSlice q).card + k * (k + 1) := by
    have h2low : 2 * low.card ≤ k * (k + 1) := by
      rw [← two_mul_sum_sub_eq k]
      exact Nat.mul_le_mul_left 2 hlow_le
    omega
  have hreal : (q : ℝ) ^ 2 ≤ ((digitSlice q).card : ℝ) + (k : ℝ) * ((k : ℝ) + 1) := by
    exact_mod_cast hnat
  have hk_le : (k : ℝ) ≤ ((q : ℝ) + 1) / 2 := by
    have hk_nat : 2 * k ≤ q + 1 := Nat.mul_div_le (q + 1) 2
    have hk_r : 2 * (k : ℝ) ≤ (q : ℝ) + 1 := by exact_mod_cast hk_nat
    linarith
  have hk_prod :
      (k : ℝ) * ((k : ℝ) + 1) ≤ (((q : ℝ) + 1) / 2) * ((((q : ℝ) + 1) / 2) + 1) := by
    refine mul_le_mul hk_le (by linarith) (by positivity) (by positivity)
  linarith

/-! ### 2. Full `d`-dimensional digit-slice box -/

/-- The full `d`-dimensional digit-slice box of pairs `(x, y) ∈ {0, ..., q^d - 1}^2`
satisfying `q / 2 ≤ x_i + y_i < 3 * q / 2` for every coordinate `i : Fin d`. -/
def fullSliceBox (q d : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (q ^ d) ×ˢ Finset.range (q ^ d)).filter
    (fun p ↦ ∀ i : Fin d,
      q ≤ 2 * (digitsVec q d p.1 i + digitsVec q d p.2 i) ∧
      2 * (digitsVec q d p.1 i + digitsVec q d p.2 i) < 3 * q)

/-- Definitional unfolding of `fullSliceBox`. -/
lemma fullSliceBox_def (q d : ℕ) :
    fullSliceBox q d =
      (Finset.range (q ^ d) ×ˢ Finset.range (q ^ d)).filter
        (fun p ↦ ∀ i : Fin d,
          q ≤ 2 * (digitsVec q d p.1 i + digitsVec q d p.2 i) ∧
          2 * (digitsVec q d p.1 i + digitsVec q d p.2 i) < 3 * q) :=
  rfl

private lemma mem_fullSliceBox_nat {q d x y : ℕ} :
    (x, y) ∈ fullSliceBox q d ↔
      x < q ^ d ∧ y < q ^ d ∧
      ∀ i : Fin d,
        q ≤ 2 * (digitsVec q d x i + digitsVec q d y i) ∧
        2 * (digitsVec q d x i + digitsVec q d y i) < 3 * q := by
  simp only [fullSliceBox_def, mem_filter, mem_product, mem_range, and_assoc]

/-- Membership characterization for `fullSliceBox q d`. -/
@[simp]
lemma mem_fullSliceBox {q d x y : ℕ} :
    (x, y) ∈ fullSliceBox q d ↔
      x < q ^ d ∧ y < q ^ d ∧
      ∀ i : Fin d,
        (q : ℝ) / 2 ≤ (digitsVec q d x i : ℝ) + (digitsVec q d y i : ℝ) ∧
        (digitsVec q d x i : ℝ) + (digitsVec q d y i : ℝ) < 3 * (q : ℝ) / 2 := by
  simp only [mem_fullSliceBox_nat, slice_ineq_iff_real']

private lemma sum_digits_lt_pow {q d : ℕ} (hq : 0 < q) (c : Fin d → ℕ) (hc : ∀ i, c i < q) :
    ∑ i : Fin d, c i * q ^ (i : ℕ) < q ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ]
    have hterm : ∀ i : Fin d,
        c i.succ * q ^ ((i : ℕ) + 1) = (c i.succ * q ^ (i : ℕ)) * q := by
      intro i
      rw [pow_succ]
      ring
    simp_rw [hterm, ← sum_mul]
    have hS : ∑ i : Fin d, c i.succ * q ^ (i : ℕ) < q ^ d :=
      ih (fun i ↦ c i.succ) (fun i ↦ hc i.succ)
    have hpow : 1 ≤ q ^ d := Nat.one_le_pow d q hq
    have hc0 : c 0 < q := hc 0
    have hmul : (∑ i : Fin d, c i.succ * q ^ (i : ℕ)) * q ≤ (q ^ d - 1) * q :=
      Nat.mul_le_mul_right q (by omega)
    have hsum_eq : (q ^ d - 1) * q + q = q ^ (d + 1) := by
      rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left q hpow), pow_succ]
    linarith

private lemma digitsVec_sum_digits {q d : ℕ} (hq : 0 < q) (c : Fin d → ℕ) (hc : ∀ i, c i < q)
    (i : Fin d) :
    digitsVec q d (∑ j : Fin d, c j * q ^ (j : ℕ)) i = c i := by
  induction d with
  | zero => exact i.elim0
  | succ d ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ]
    have hterm : ∀ j : Fin d,
        c j.succ * q ^ ((j : ℕ) + 1) = (c j.succ * q ^ (j : ℕ)) * q := by
      intro j
      rw [pow_succ]
      ring
    simp_rw [hterm, ← sum_mul]
    cases i using Fin.cases with
    | zero =>
      rw [digitsVec_apply, Fin.val_zero, pow_zero, Nat.div_one, Nat.add_mul_mod_self_right]
      exact Nat.mod_eq_of_lt (hc 0)
    | succ i =>
      rw [digitsVec_apply, Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_right _ _ hq, Nat.div_eq_of_lt (hc 0), zero_add]
      simpa [digitsVec_apply] using ih (fun j ↦ c j.succ) (fun j ↦ hc j.succ) i

/-- Exact product formula `(fullSliceBox q d).card = (digitSlice q).card ^ d`. -/
theorem card_fullSliceBox (q d : ℕ) :
    (fullSliceBox q d).card = (digitSlice q).card ^ d := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · cases d with
    | zero =>
      have hbox : fullSliceBox 0 0 = {(0, 0)} := by
        ext ⟨x, y⟩
        simp [fullSliceBox_def]
      simp [hbox]
    | succ d =>
      have hbox : fullSliceBox 0 (d + 1) = ∅ := by
        ext ⟨x, y⟩
        simp [fullSliceBox_def]
      have hslice : digitSlice 0 = ∅ := by
        ext ⟨a, b⟩
        simp [digitSlice_def]
      simp [hbox, hslice]
  · let e : {p // p ∈ fullSliceBox q d} ≃ (Fin d → {ab // ab ∈ digitSlice q}) :=
      { toFun := fun ⟨⟨x, y⟩, hp⟩ i ↦
          ⟨(digitsVec q d x i, digitsVec q d y i), by
            rw [mem_fullSliceBox_nat] at hp
            rw [mem_digitSlice_nat]
            exact ⟨digitsVec_lt hq d x i, digitsVec_lt hq d y i, hp.2.2 i⟩⟩
        invFun := fun f ↦
          ⟨(∑ i : Fin d, (f i).1.1 * q ^ (i : ℕ), ∑ i : Fin d, (f i).1.2 * q ^ (i : ℕ)), by
            have hfst : ∀ i, (f i).1.1 < q := fun i ↦ (mem_digitSlice_nat.mp (f i).2).1
            have hsnd : ∀ i, (f i).1.2 < q := fun i ↦ (mem_digitSlice_nat.mp (f i).2).2.1
            rw [mem_fullSliceBox_nat]
            refine ⟨sum_digits_lt_pow hq _ hfst, sum_digits_lt_pow hq _ hsnd, fun i ↦ ?_⟩
            rw [digitsVec_sum_digits hq _ hfst i, digitsVec_sum_digits hq _ hsnd i]
            exact (mem_digitSlice_nat.mp (f i).2).2.2⟩
        left_inv := fun ⟨⟨x, y⟩, hp⟩ ↦ by
          rw [mem_fullSliceBox_nat] at hp
          ext
          · exact eval_digitsVec_eq hq hp.1
          · exact eval_digitsVec_eq hq hp.2.1
        right_inv := fun f ↦ by
          have hfst : ∀ i, (f i).1.1 < q := fun i ↦ (mem_digitSlice_nat.mp (f i).2).1
          have hsnd : ∀ i, (f i).1.2 < q := fun i ↦ (mem_digitSlice_nat.mp (f i).2).2.1
          ext i
          · exact digitsVec_sum_digits hq _ hfst i
          · exact digitsVec_sum_digits hq _ hsnd i }
    calc
      (fullSliceBox q d).card = Fintype.card {p // p ∈ fullSliceBox q d} :=
        (Fintype.card_coe _).symm
      _ = Fintype.card (Fin d → {ab // ab ∈ digitSlice q}) :=
        Fintype.card_congr e
      _ = (Fintype.card {ab // ab ∈ digitSlice q}) ^ d := by
        simp
      _ = (digitSlice q).card ^ d := by
        rw [Fintype.card_coe]

/-! ### 3. Off-diagonal slice box and pigeonhole sphere slice -/

/-- The off-diagonal slice box of pairs `(x, y) ∈ sliceBox q d` with `x ≠ y`. -/
def sliceBoxOffDiag (q d : ℕ) : Finset (ℕ × ℕ) :=
  (sliceBox q d).filter (fun p ↦ p.1 ≠ p.2)

/-- Definitional unfolding of `sliceBoxOffDiag`. -/
lemma sliceBoxOffDiag_def (q d : ℕ) :
    sliceBoxOffDiag q d = (sliceBox q d).filter (fun p ↦ p.1 ≠ p.2) :=
  rfl

/-- Membership characterization for `sliceBoxOffDiag q d`. -/
@[simp]
lemma mem_sliceBoxOffDiag {q d x y : ℕ} :
    (x, y) ∈ sliceBoxOffDiag q d ↔ (x, y) ∈ sliceBox q d ∧ x ≠ y := by
  simp [sliceBoxOffDiag_def]

private lemma sub_pow_add_pow_le {A B : ℝ} (hB : 0 ≤ B) (hBA : B ≤ A) {d : ℕ} (hd : 1 ≤ d) :
    (A - B) ^ d + B ^ d ≤ A ^ d := by
  induction d, hd using Nat.le_induction with
  | base => simp
  | succ d _ ih =>
    have hAB : 0 ≤ A - B := sub_nonneg.mpr hBA
    have hmul : ((A - B) ^ d + B ^ d) * A ≤ A ^ d * A :=
      mul_le_mul_of_nonneg_right ih (le_trans hB hBA)
    have hnonneg : 0 ≤ (A - B) ^ d * B + B ^ d * (A - B) := by positivity
    rw [pow_succ, pow_succ, pow_succ]
    linarith

/-- Lower bound `(q : ℝ) ^ (2 * d) * (3 / 4 - 5 / (q : ℝ)) ^ d ≤ ((sliceBoxOffDiag q d).card : ℝ)`
for `1 ≤ d` and `8 ≤ q`. -/
theorem card_sliceBoxOffDiag_ge {d q : ℕ} (hd : 1 ≤ d) (hq : 8 ≤ q) :
    (q : ℝ) ^ (2 * d) * (3 / 4 - 5 / (q : ℝ)) ^ d ≤ ((sliceBoxOffDiag q d).card : ℝ) := by
  let R := Finset.range (q ^ d)
  let S₁ := R.image (fun y ↦ (0, y))
  let S₂ := R.image (fun x ↦ (x, 0))
  let S₃ := R.image (fun x ↦ (x, x))
  have hsdiff_sub : fullSliceBox q d \ sliceBoxOffDiag q d ⊆ S₁ ∪ (S₂ ∪ S₃) := by
    intro ⟨x, y⟩ hxy
    rw [mem_sdiff, mem_fullSliceBox, mem_sliceBoxOffDiag, mem_sliceBox] at hxy
    rcases hxy with ⟨⟨hx, hy, hslice⟩, hnot⟩
    have hcases : x = 0 ∨ y = 0 ∨ x = y := by
      by_contra! hne
      rcases hne with ⟨hx0, hy0, hxy_ne⟩
      have hxIcc : x ∈ Finset.Icc 1 (q ^ d - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hyIcc : y ∈ Finset.Icc 1 (q ^ d - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      exact hnot ⟨⟨hxIcc, hyIcc, hslice⟩, hxy_ne⟩
    simp only [S₁, S₂, S₃, R, mem_union, mem_image, mem_range]
    rcases hcases with rfl | rfl | rfl
    · exact Or.inl ⟨y, hy, rfl⟩
    · exact Or.inr (Or.inl ⟨x, hx, rfl⟩)
    · exact Or.inr (Or.inr ⟨x, hx, rfl⟩)
  have hsdiff_card : (fullSliceBox q d \ sliceBoxOffDiag q d).card ≤ 3 * q ^ d := by
    calc
      (fullSliceBox q d \ sliceBoxOffDiag q d).card ≤ (S₁ ∪ (S₂ ∪ S₃)).card :=
        Finset.card_le_card hsdiff_sub
      _ ≤ S₁.card + (S₂ ∪ S₃).card := Finset.card_union_le _ _
      _ ≤ S₁.card + (S₂.card + S₃.card) :=
        Nat.add_le_add_left (Finset.card_union_le _ _) _
      _ ≤ R.card + (R.card + R.card) :=
        Nat.add_le_add Finset.card_image_le
          (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
      _ = 3 * q ^ d := by
        simp only [R, Finset.card_range]
        ring
  have hnat : (digitSlice q).card ^ d ≤ (sliceBoxOffDiag q d).card + 3 * q ^ d := by
    have hsub :
        fullSliceBox q d ⊆ sliceBoxOffDiag q d ∪ (fullSliceBox q d \ sliceBoxOffDiag q d) := by
      intro p hp
      by_cases hmem : p ∈ sliceBoxOffDiag q d
      · exact Finset.mem_union_left _ hmem
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hp, hmem⟩)
    calc
      (digitSlice q).card ^ d = (fullSliceBox q d).card := (card_fullSliceBox q d).symm
      _ ≤ (sliceBoxOffDiag q d ∪ (fullSliceBox q d \ sliceBoxOffDiag q d)).card :=
        Finset.card_le_card hsub
      _ ≤ (sliceBoxOffDiag q d).card + (fullSliceBox q d \ sliceBoxOffDiag q d).card :=
        Finset.card_union_le _ _
      _ ≤ (sliceBoxOffDiag q d).card + 3 * q ^ d :=
        Nat.add_le_add_left hsdiff_card _
  have hreal :
      ((digitSlice q).card : ℝ) ^ d ≤ ((sliceBoxOffDiag q d).card : ℝ) + 3 * (q : ℝ) ^ d := by
    exact_mod_cast hnat
  have h3pow : 3 * (q : ℝ) ^ d ≤ (3 * (q : ℝ)) ^ d := by
    have h3 : (3 : ℝ) ≤ 3 ^ d := by
      calc
        (3 : ℝ) = 3 ^ 1 := (pow_one 3).symm
        _ ≤ 3 ^ d := pow_le_pow_right₀ (by norm_num) hd
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right h3 (by positivity)
  have hq_ge : (8 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hbase_le :
      (q : ℝ) ^ 2 * (3 / 4 - 5 / (q : ℝ)) ≤ ((digitSlice q).card : ℝ) - 3 * (q : ℝ) := by
    have hslice_ge := card_digitSlice_ge q
    have hdiv_eq : (q : ℝ) ^ 2 * (3 / 4 - 5 / (q : ℝ)) = (3 * (q : ℝ) ^ 2 - 20 * (q : ℝ)) / 4 := by
      field_simp
      ring
    linarith
  have hbase_nonneg : 0 ≤ (q : ℝ) ^ 2 * (3 / 4 - 5 / (q : ℝ)) := by
    have hfrac : 5 / (q : ℝ) ≤ 5 / 8 := by
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hq_ge
    have hpos_factor : 0 ≤ 3 / 4 - 5 / (q : ℝ) := by linarith
    exact mul_nonneg (sq_nonneg _) hpos_factor
  have hBA : 3 * (q : ℝ) ≤ ((digitSlice q).card : ℝ) := by linarith
  have hpow_diff :
      (((digitSlice q).card : ℝ) - 3 * (q : ℝ)) ^ d + (3 * (q : ℝ)) ^ d ≤
        ((digitSlice q).card : ℝ) ^ d :=
    sub_pow_add_pow_le (by positivity) hBA hd
  calc
    (q : ℝ) ^ (2 * d) * (3 / 4 - 5 / (q : ℝ)) ^ d
        = ((q : ℝ) ^ 2 * (3 / 4 - 5 / (q : ℝ))) ^ d := by
          rw [mul_pow, ← pow_mul]
    _ ≤ (((digitSlice q).card : ℝ) - 3 * (q : ℝ)) ^ d :=
          pow_le_pow_left₀ hbase_nonneg hbase_le d
    _ ≤ ((digitSlice q).card : ℝ) ^ d - (3 * (q : ℝ)) ^ d := by linarith
    _ ≤ ((sliceBoxOffDiag q d).card : ℝ) := by linarith

/-- Pigeonhole existence of `r ∈ [1, d * (q - 1)^2]` such that `cornerFreeSet q d r` has
cardinality at least `(q^d)^2 * (d * q^2)⁻¹ * (3 / 4 - 5 / q)^d`, for `1 ≤ d` and `8 ≤ q`. -/
theorem exists_pos_card_cornerFreeSet_ge {d q : ℕ} (hd : 1 ≤ d) (hq : 8 ≤ q) :
    ∃ r : ℕ, 1 ≤ r ∧ r ≤ d * (q - 1) ^ 2 ∧
      ((q ^ d : ℕ) : ℝ) ^ 2 * ((d : ℝ) * (q : ℝ) ^ 2)⁻¹ * (3 / 4 - 5 / (q : ℝ)) ^ d ≤
        ((cornerFreeSet q d r).card : ℝ) := by
  have hq_pos : 0 < q := by omega
  let t := Finset.Icc 1 (d * (q - 1) ^ 2)
  have hmap : ∀ p ∈ sliceBoxOffDiag q d, piDistSq q d p.1 p.2 ∈ t := by
    intro ⟨x, y⟩ hxy
    rw [mem_sliceBoxOffDiag] at hxy
    rcases hxy with ⟨hslice, hne⟩
    have hIcc := sliceBox_subset_Icc q d hslice
    rw [Finset.mem_product] at hIcc
    have hx : x < q ^ d := lt_pow_of_mem_Icc hq_pos hIcc.1
    have hy : y < q ^ d := lt_pow_of_mem_Icc hq_pos hIcc.2
    have hge1 : 1 ≤ piDistSq q d x y := by
      by_contra! hlt
      have hzero : piDistSq q d x y = 0 := by omega
      rw [piDistSq_def, Finset.sum_eq_zero_iff] at hzero
      have hdigits : digitsVec q d x = digitsVec q d y := by
        ext i
        have hi := hzero i (Finset.mem_univ i)
        have hi_abs : Int.natAbs ((digitsVec q d x i : ℤ) - (digitsVec q d y i : ℤ)) = 0 :=
          sq_eq_zero_iff.mp hi
        omega
      exact hne (digitsVec_injOn hq_pos d hx hy hdigits)
    have hle : piDistSq q d x y ≤ d * (q - 1) ^ 2 := by
      rw [piDistSq_def]
      calc
        ∑ i : Fin d, Int.natAbs ((digitsVec q d x i : ℤ) - (digitsVec q d y i : ℤ)) ^ 2
            ≤ ∑ _i : Fin d, (q - 1) ^ 2 := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              have hdx : digitsVec q d x i < q := digitsVec_lt hq_pos d x i
              have hdy : digitsVec q d y i < q := digitsVec_lt hq_pos d y i
              have habs :
                  Int.natAbs ((digitsVec q d x i : ℤ) - (digitsVec q d y i : ℤ)) ≤ q - 1 := by
                omega
              exact Nat.pow_le_pow_left habs 2
        _ = d * (q - 1) ^ 2 := by
          simp [Finset.sum_const, smul_eq_mul]
    exact Finset.mem_Icc.mpr ⟨hge1, hle⟩
  have hsum_fib :
      (sliceBoxOffDiag q d).card ≤ ∑ r ∈ t, (cornerFreeSet q d r).card := by
    rw [Finset.card_eq_sum_card_fiberwise hmap]
    refine Finset.sum_le_sum fun r _ ↦ Finset.card_le_card ?_
    intro ⟨x, y⟩ hxy
    rw [Finset.mem_filter, mem_sliceBoxOffDiag] at hxy
    rw [mem_cornerFreeSet_iff_piDistSq]
    exact ⟨hxy.1.1, hxy.2⟩
  have ht_nonempty : t.Nonempty := by
    refine ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, ?_⟩⟩
    have hq1 : 1 ≤ (q - 1) ^ 2 := Nat.one_le_pow 2 (q - 1) (by omega)
    nlinarith
  have ht_card_pos : (0 : ℝ) < (t.card : ℝ) := by
    exact_mod_cast ht_nonempty.card_pos
  have hsum_real :
      ((sliceBoxOffDiag q d).card : ℝ) ≤ ∑ r ∈ t, ((cornerFreeSet q d r).card : ℝ) := by
    exact_mod_cast hsum_fib
  have hex :
      ∃ r ∈ t,
        ((sliceBoxOffDiag q d).card : ℝ) ≤ (t.card : ℝ) * ((cornerFreeSet q d r).card : ℝ) := by
    by_contra! hlt
    have hsum_lt :
        ∑ r ∈ t, (t.card : ℝ) * ((cornerFreeSet q d r).card : ℝ) <
          ∑ _r ∈ t, ((sliceBoxOffDiag q d).card : ℝ) :=
      Finset.sum_lt_sum_of_nonempty ht_nonempty hlt
    rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hsum_lt
    have hle_mul :
        (t.card : ℝ) * ((sliceBoxOffDiag q d).card : ℝ) ≤
          (t.card : ℝ) * ∑ r ∈ t, ((cornerFreeSet q d r).card : ℝ) :=
      mul_le_mul_of_nonneg_left hsum_real (le_of_lt ht_card_pos)
    linarith
  rcases hex with ⟨r, hr_mem, hr_card⟩
  rw [Finset.mem_Icc] at hr_mem
  refine ⟨r, hr_mem.1, hr_mem.2, ?_⟩
  have ht_card_le : (t.card : ℝ) ≤ (d : ℝ) * (q : ℝ) ^ 2 := by
    have ht_nat : t.card ≤ d * q ^ 2 := by
      have hsub_le : d * (q - 1) ^ 2 ≤ d * q ^ 2 :=
        Nat.mul_le_mul_left d (Nat.pow_le_pow_left (Nat.sub_le q 1) 2)
      rw [Nat.card_Icc]
      omega
    exact_mod_cast ht_nat
  have hdq_pos : (0 : ℝ) < (d : ℝ) * (q : ℝ) ^ 2 := by
    have hd_r : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hq_r : (8 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    positivity
  have hcard_dq :
      ((sliceBoxOffDiag q d).card : ℝ) ≤
        ((d : ℝ) * (q : ℝ) ^ 2) * ((cornerFreeSet q d r).card : ℝ) := by
    have hmul_le :
        (t.card : ℝ) * ((cornerFreeSet q d r).card : ℝ) ≤
          ((d : ℝ) * (q : ℝ) ^ 2) * ((cornerFreeSet q d r).card : ℝ) :=
      mul_le_mul_of_nonneg_right ht_card_le (Nat.cast_nonneg _)
    exact le_trans hr_card hmul_le
  have hbox_ge := card_sliceBoxOffDiag_ge hd hq
  have hpow_eq : ((q ^ d : ℕ) : ℝ) ^ 2 = (q : ℝ) ^ (2 * d) := by
    rw [Nat.cast_pow, ← pow_mul, mul_comm d 2]
  rw [hpow_eq]
  calc
    (q : ℝ) ^ (2 * d) * ((d : ℝ) * (q : ℝ) ^ 2)⁻¹ * (3 / 4 - 5 / (q : ℝ)) ^ d
        = ((q : ℝ) ^ (2 * d) * (3 / 4 - 5 / (q : ℝ)) ^ d) * ((d : ℝ) * (q : ℝ) ^ 2)⁻¹ := by
          ring
    _ ≤ ((sliceBoxOffDiag q d).card : ℝ) * ((d : ℝ) * (q : ℝ) ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_right hbox_ge (inv_nonneg.mpr (le_of_lt hdq_pos))
    _ ≤ (((d : ℝ) * (q : ℝ) ^ 2) * ((cornerFreeSet q d r).card : ℝ)) *
          ((d : ℝ) * (q : ℝ) ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_right hcard_dq (inv_nonneg.mpr (le_of_lt hdq_pos))
    _ = ((cornerFreeSet q d r).card : ℝ) := by
          field_simp

end Papers.arxiv_2102_11702
