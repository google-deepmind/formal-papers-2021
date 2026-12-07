module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Green, "Lower bounds for corner-free
   sets", arXiv:2102.11702, https://arxiv.org/abs/2102.11702. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.Additive.Corner.Defs
public import Papers.arxiv_2102_11702.Defs

import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Corner-Freeness of Slice-Sphere Sets

This module proves that the slice-sphere sets `cornerFreeSet q d r` defined in
`Papers.arxiv_2102_11702.Defs` are free of nontrivial corners in `ℕ²` and `ℤ²`:

- **Digit-wise additivity on slices**: `digitsVec_add_eq_of_slice` proves by strong induction on
  coordinate index that whenever `x + y' = x' + y` with `(x, y')` and `(x', y)` in the digit-sum
  slice `[q/2, 3q/2)^d`, their base-`q` digit vectors satisfy
  `x'_i + y_i = x_i + y'_i` for every `i : Fin d`.
- **Euclidean cocycle identity**: `piVec_add_eq_of_mem_cornerFreeSet` lifts digit-wise additivity
  to `piVec q d x' + piVec q d y = piVec q d x + piVec q d y'` for triples in `cornerFreeSet q d r`.
- **Parallelogram rigidity and corner-freeness**: `parallelogram_norm_sq_eq_zero` shows that
  `‖a‖^2 = ‖a + b‖^2 = ‖a - b‖^2 = r` in a real inner product space forces `b = 0`. Combining
  this with injectivity of `piVec q d` yields `isCornerFree_cornerFreeSet` and
  `isZCornerFree_cornerFreeSet`.

## Main declarations

* `Papers.arxiv_2102_11702.digitsVec_add_eq_of_slice`
* `Papers.arxiv_2102_11702.piVec_add_eq_of_mem_cornerFreeSet`
* `Papers.arxiv_2102_11702.parallelogram_norm_sq_eq_zero`
* `Papers.arxiv_2102_11702.isCornerFree_cornerFreeSet`
* `Papers.arxiv_2102_11702.isZCornerFree_cornerFreeSet`

## Source correspondence

Corresponds to `main.tex`, proof that the slice-sphere set `A_r`
contains no nontrivial corners (`arXiv:2102.11702v2`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_11702

open Finset
open scoped BigOperators

private lemma pos_of_mem_Icc_pow {q d x : ℕ} (hx : x ∈ Finset.Icc 1 (q ^ d - 1)) : 0 < q := by
  rw [Finset.mem_Icc] at hx
  by_contra hq
  have hq0 : q = 0 := by omega
  subst hq0
  rcases d with _ | d <;> simp at hx <;> omega

private lemma nat_add_eq_of_slice_and_mod {q a b u v : ℕ}
    (ha_lo : (q : ℝ) / 2 ≤ (a : ℝ)) (ha_hi : (a : ℝ) < 3 * (q : ℝ) / 2)
    (hb_lo : (q : ℝ) / 2 ≤ (b : ℝ)) (hb_hi : (b : ℝ) < 3 * (q : ℝ) / 2)
    (hmod : b + q * u = a + q * v) : a = b := by
  have hab : a < b + q := by
    have hr : (a : ℝ) < ((b + q : ℕ) : ℝ) := by
      push_cast
      linarith
    exact Nat.cast_lt.mp hr
  have hba : b < a + q := by
    have hr : (b : ℝ) < ((a + q : ℕ) : ℝ) := by
      push_cast
      linarith
    exact Nat.cast_lt.mp hr
  rcases lt_trichotomy u v with huv | rfl | huv
  · have hmul : q * (u + 1) ≤ q * v := Nat.mul_le_mul_left q (by omega)
    rw [mul_add, mul_one] at hmul
    omega
  · omega
  · have hmul : q * (v + 1) ≤ q * u := Nat.mul_le_mul_left q (by omega)
    rw [mul_add, mul_one] at hmul
    omega

private lemma high_digits_sum_decomp {q d : ℕ} (i : Fin d) (z : ℕ) :
    ∃ r : ℕ,
      (∑ k ∈ univ.filter (fun k : Fin d ↦ (i : ℕ) ≤ (k : ℕ)),
        digitsVec q d z k * q ^ (k : ℕ)) =
      (digitsVec q d z i + q * r) * q ^ (i : ℕ) := by
  let F : Finset (Fin d) := univ.filter (fun k : Fin d ↦ (i : ℕ) ≤ (k : ℕ))
  have hiF : i ∈ F := by simp [F]
  rw [← add_sum_erase F (fun k ↦ digitsVec q d z k * q ^ (k : ℕ)) hiF]
  have hdvd : q ^ ((i : ℕ) + 1) ∣
      ∑ k ∈ F.erase i, digitsVec q d z k * q ^ (k : ℕ) := by
    refine dvd_sum fun k hk ↦ ?_
    rw [mem_erase, mem_filter] at hk
    have hik : (i : ℕ) + 1 ≤ (k : ℕ) := by
      have hne : (k : ℕ) ≠ (i : ℕ) := fun h ↦ hk.1 (Fin.ext h)
      omega
    exact dvd_mul_of_dvd_right (pow_dvd_pow q hik) _
  rcases hdvd with ⟨r, hr⟩
  refine ⟨r, ?_⟩
  rw [hr, pow_succ']
  ring

/-- If `x + y' = x' + y` with `x, y, x', y' < q ^ d` (`0 < q`) and both `(x, y')` and `(x', y)`
have coordinate-wise digit sums in `[q / 2, 3 * q / 2)`, then `x'_i + y_i = x_i + y'_i` for
every coordinate `i : Fin d`. -/
theorem digitsVec_add_eq_of_slice {q d x y x' y' : ℕ}
    (hq : 0 < q) (hx : x < q ^ d) (hy : y < q ^ d) (hx' : x' < q ^ d) (hy' : y' < q ^ d)
    (hsum : x + y' = x' + y)
    (hxy' : ∀ i : Fin d, (q : ℝ) / 2 ≤ (digitsVec q d x i : ℝ) + (digitsVec q d y' i : ℝ) ∧
      (digitsVec q d x i : ℝ) + (digitsVec q d y' i : ℝ) < 3 * (q : ℝ) / 2)
    (hx'y : ∀ i : Fin d, (q : ℝ) / 2 ≤ (digitsVec q d x' i : ℝ) + (digitsVec q d y i : ℝ) ∧
      (digitsVec q d x' i : ℝ) + (digitsVec q d y i : ℝ) < 3 * (q : ℝ) / 2) :
    ∀ i : Fin d,
      digitsVec q d x' i + digitsVec q d y i = digitsVec q d x i + digitsVec q d y' i := by
  suffices h : ∀ j : ℕ, ∀ i : Fin d, (i : ℕ) < j →
      digitsVec q d x' i + digitsVec q d y i = digitsVec q d x i + digitsVec q d y' i from
    fun i ↦ h d i i.isLt
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro i hij
    let F_low : Finset (Fin d) := univ.filter (fun k : Fin d ↦ (k : ℕ) < (i : ℕ))
    let F_high : Finset (Fin d) := univ.filter (fun k : Fin d ↦ (i : ℕ) ≤ (k : ℕ))
    have hx_split := eval_digitsVec_split hq hx (i : ℕ)
    have hy'_split := eval_digitsVec_split hq hy' (i : ℕ)
    have hx'_split := eval_digitsVec_split hq hx' (i : ℕ)
    have hy_split := eval_digitsVec_split hq hy (i : ℕ)
    have hlow :
        (∑ k ∈ F_low, digitsVec q d x k * q ^ (k : ℕ)) +
          (∑ k ∈ F_low, digitsVec q d y' k * q ^ (k : ℕ)) =
        (∑ k ∈ F_low, digitsVec q d x' k * q ^ (k : ℕ)) +
          (∑ k ∈ F_low, digitsVec q d y k * q ^ (k : ℕ)) := by
      rw [← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun k hk ↦ ?_
      rw [mem_filter] at hk
      have hdigit := ih (i : ℕ) hij k hk.2
      rw [← add_mul, ← add_mul, hdigit]
    have hhigh :
        (∑ k ∈ F_high, digitsVec q d x k * q ^ (k : ℕ)) +
          (∑ k ∈ F_high, digitsVec q d y' k * q ^ (k : ℕ)) =
        (∑ k ∈ F_high, digitsVec q d x' k * q ^ (k : ℕ)) +
          (∑ k ∈ F_high, digitsVec q d y k * q ^ (k : ℕ)) := by
      change (∑ k ∈ F_low, digitsVec q d x k * q ^ (k : ℕ)) +
        (∑ k ∈ F_high, digitsVec q d x k * q ^ (k : ℕ)) = x at hx_split
      change (∑ k ∈ F_low, digitsVec q d y' k * q ^ (k : ℕ)) +
        (∑ k ∈ F_high, digitsVec q d y' k * q ^ (k : ℕ)) = y' at hy'_split
      change (∑ k ∈ F_low, digitsVec q d x' k * q ^ (k : ℕ)) +
        (∑ k ∈ F_high, digitsVec q d x' k * q ^ (k : ℕ)) = x' at hx'_split
      change (∑ k ∈ F_low, digitsVec q d y k * q ^ (k : ℕ)) +
        (∑ k ∈ F_high, digitsVec q d y k * q ^ (k : ℕ)) = y at hy_split
      omega
    obtain ⟨rx, hrx⟩ := high_digits_sum_decomp (q := q) i x
    obtain ⟨ry', hry'⟩ := high_digits_sum_decomp (q := q) i y'
    obtain ⟨rx', hrx'⟩ := high_digits_sum_decomp (q := q) i x'
    obtain ⟨ry, hry⟩ := high_digits_sum_decomp (q := q) i y
    change (∑ k ∈ F_high, digitsVec q d x k * q ^ (k : ℕ)) = _ at hrx
    change (∑ k ∈ F_high, digitsVec q d y' k * q ^ (k : ℕ)) = _ at hry'
    change (∑ k ∈ F_high, digitsVec q d x' k * q ^ (k : ℕ)) = _ at hrx'
    change (∑ k ∈ F_high, digitsVec q d y k * q ^ (k : ℕ)) = _ at hry
    rw [hrx, hry', hrx', hry] at hhigh
    have hmul_eq :
        ((digitsVec q d x i + digitsVec q d y' i) + q * (rx + ry')) * q ^ (i : ℕ) =
          ((digitsVec q d x' i + digitsVec q d y i) + q * (rx' + ry)) * q ^ (i : ℕ) := by
      calc
        ((digitsVec q d x i + digitsVec q d y' i) + q * (rx + ry')) * q ^ (i : ℕ)
          = (digitsVec q d x i + q * rx) * q ^ (i : ℕ) +
              (digitsVec q d y' i + q * ry') * q ^ (i : ℕ) := by ring
        _ = (digitsVec q d x' i + q * rx') * q ^ (i : ℕ) +
              (digitsVec q d y i + q * ry) * q ^ (i : ℕ) := hhigh
        _ = ((digitsVec q d x' i + digitsVec q d y i) + q * (rx' + ry)) * q ^ (i : ℕ) := by
          ring
    have hmod :
        (digitsVec q d x i + digitsVec q d y' i) + q * (rx + ry') =
          (digitsVec q d x' i + digitsVec q d y i) + q * (rx' + ry) :=
      Nat.mul_right_cancel (pow_pos hq (i : ℕ)) hmul_eq
    have h1 := hxy' i
    have h2 := hx'y i
    refine nat_add_eq_of_slice_and_mod ?_ ?_ ?_ ?_ hmod
    · push_cast; exact h2.1
    · push_cast; exact h2.2
    · push_cast; exact h1.1
    · push_cast; exact h1.2

/-- Cocycle additivity on `cornerFreeSet q d r`: whenever `(x, y)`, `(x', y)`, and `(x, y')` belong
to `cornerFreeSet q d r` and `x + y' = x' + y`, we have
`piVec q d x' + piVec q d y = piVec q d x + piVec q d y'`. -/
theorem piVec_add_eq_of_mem_cornerFreeSet {q d r x y x' y' : ℕ}
    (hxy : (x, y) ∈ cornerFreeSet q d r)
    (hx'y : (x', y) ∈ cornerFreeSet q d r)
    (hxy' : (x, y') ∈ cornerFreeSet q d r)
    (hsum : x + y' = x' + y) :
    piVec q d x' + piVec q d y = piVec q d x + piVec q d y' := by
  have hxy_s := (mem_sliceBox.mp (cornerFreeSet_subset_sliceBox q d r hxy))
  have hx'y_s := (mem_sliceBox.mp (cornerFreeSet_subset_sliceBox q d r hx'y))
  have hxy'_s := (mem_sliceBox.mp (cornerFreeSet_subset_sliceBox q d r hxy'))
  have hq : 0 < q := pos_of_mem_Icc_pow hxy_s.1
  have hx : x < q ^ d := lt_pow_of_mem_Icc hq hxy_s.1
  have hy : y < q ^ d := lt_pow_of_mem_Icc hq hxy_s.2.1
  have hx' : x' < q ^ d := lt_pow_of_mem_Icc hq hx'y_s.1
  have hy' : y' < q ^ d := lt_pow_of_mem_Icc hq hxy'_s.2.1
  have hdigits :=
    digitsVec_add_eq_of_slice hq hx hy hx' hy' hsum hxy'_s.2.2 hx'y_s.2.2
  ext i
  simp only [PiLp.add_apply, piVec_apply]
  exact_mod_cast hdigits i

/-- Parallelogram-law rigidity: in a real inner product space, if
`‖a‖ ^ 2 = ‖a + b‖ ^ 2 = ‖a - b‖ ^ 2 = r`, then `b = 0`. -/
theorem parallelogram_norm_sq_eq_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a b : E} {r : ℝ} (ha : ‖a‖ ^ 2 = r) (hab : ‖a + b‖ ^ 2 = r) (hsub : ‖a - b‖ ^ 2 = r) :
    b = 0 := by
  have hb : ‖b‖ = 0 := by
    nlinarith [parallelogram_law_with_norm ℝ a b,
      sq ‖a‖, sq ‖b‖, sq ‖a + b‖, sq ‖a - b‖]
  exact norm_eq_zero.mp hb

/-- Every slice-sphere set `cornerFreeSet q d r` is corner-free in `ℕ²`. -/
theorem isCornerFree_cornerFreeSet (q d r : ℕ) :
    IsCornerFree (cornerFreeSet q d r : Set (ℕ × ℕ)) := by
  intro x₁ y₁ x₂ y₂ hC
  have hx₁y₁ : (x₁, y₁) ∈ cornerFreeSet q d r := hC.fst_fst_mem
  have hx₁y₂ : (x₁, y₂) ∈ cornerFreeSet q d r := hC.fst_snd_mem
  have hx₂y₁ : (x₂, y₁) ∈ cornerFreeSet q d r := hC.snd_fst_mem
  have hcocycle : piVec q d x₂ + piVec q d y₁ = piVec q d x₁ + piVec q d y₂ :=
    piVec_add_eq_of_mem_cornerFreeSet hx₁y₁ hx₂y₁ hx₁y₂ hC.add_eq_add
  let a : EuclideanSpace ℝ (Fin d) := piVec q d x₁ - piVec q d y₁
  let b : EuclideanSpace ℝ (Fin d) := piVec q d x₂ - piVec q d x₁
  have ha : ‖a‖ ^ 2 = (r : ℝ) := (mem_cornerFreeSet.mp hx₁y₁).2
  have hab_eq : a + b = piVec q d x₂ - piVec q d y₁ := by
    simp only [a, b]
    abel
  have hsub_eq : a - b = piVec q d x₁ - piVec q d y₂ := by
    rw [← sub_eq_zero]
    calc
      (a - b) - (piVec q d x₁ - piVec q d y₂)
        = (piVec q d x₁ + piVec q d y₂) - (piVec q d x₂ + piVec q d y₁) := by
          simp only [a, b]
          abel
      _ = 0 := sub_eq_zero.mpr hcocycle.symm
  have hab : ‖a + b‖ ^ 2 = (r : ℝ) := by
    rw [hab_eq]
    exact (mem_cornerFreeSet.mp hx₂y₁).2
  have hsub : ‖a - b‖ ^ 2 = (r : ℝ) := by
    rw [hsub_eq]
    exact (mem_cornerFreeSet.mp hx₁y₂).2
  have hb : b = 0 := parallelogram_norm_sq_eq_zero ha hab hsub
  have hpi : piVec q d x₂ = piVec q d x₁ := sub_eq_zero.mp hb
  have hx₁Icc : x₁ ∈ Finset.Icc 1 (q ^ d - 1) :=
    (Finset.mem_product.mp (cornerFreeSet_subset_Icc q d r hx₁y₁)).1
  have hx₂Icc : x₂ ∈ Finset.Icc 1 (q ^ d - 1) :=
    (Finset.mem_product.mp (cornerFreeSet_subset_Icc q d r hx₂y₁)).1
  have hq : 0 < q := pos_of_mem_Icc_pow hx₁Icc
  have hx₁ : x₁ < q ^ d := lt_pow_of_mem_Icc hq hx₁Icc
  have hx₂ : x₂ < q ^ d := lt_pow_of_mem_Icc hq hx₂Icc
  exact (piVec_injOn hq d hx₂ hx₁ hpi).symm

/-- The canonical embedding of `cornerFreeSet q d r` into `ℤ²` satisfies `IsZCornerFree`. -/
theorem isZCornerFree_cornerFreeSet (q d r : ℕ) :
    IsZCornerFree
      (Prod.map (Nat.cast : ℕ → ℤ) (Nat.cast : ℕ → ℤ) '' (cornerFreeSet q d r : Set (ℕ × ℕ))) :=
  (isCornerFree_nat_iff_isZCornerFree (cornerFreeSet q d r)).mp
    (isCornerFree_cornerFreeSet q d r)

end Papers.arxiv_2102_11702
