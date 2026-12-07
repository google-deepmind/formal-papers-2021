module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erwin Kleinfeld, Yoav Segev, "Alternative
   rings whose associators are not zero-divisors", arXiv:2106.11100v2,
   https://arxiv.org/abs/2106.11100, DOI: https://doi.org/10.1007/s00013-021-01646-5. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Algebra.NonAssociative.Alternative

import TauCeti.Algebra.CayleyDickson.Quaternion
import TauCeti.Algebra.Ring.Associator

/-!
# Alternative Rings Whose Associators Are Not Zero Divisors: Preliminaries

This module formalizes Sections 2 and 3 (through Part (a) of the Main Theorem and Remark 3.2) of
Erwin Kleinfeld and Yoav Segev, *Alternative rings whose associators are not zero-divisors*,
`arXiv:2106.11100v2` (*Arch. Math.* 2021), over arbitrary non-unital, nonassociative rings
(`NonUnitalNonAssocRing R`) without characteristic assumptions.

Starting from the associator `(x, y, z) = (x * y) * z - x * (y * z)`, the ring commutator
`(x, y) = x * y - y * x`, the alternative laws `(x, y, y) = 0 = (y, y, x)`, the nucleus `N`, and
the commutative-associative center `C`, we establish Kleinfeld's associator-multiplication and
nuclear commutator identities, define left, right, and two-sided zero divisors, prove the
one-sided left-zero-divisor and right-zero-divisor refinements of Remark 3.2, and deduce Lemma 3.1
and Part (a) of the Main Theorem: every proper (nonassociative) alternative ring whose nonzero
associators are not zero divisors satisfies `N = C` and contains no zero divisors
(`NoZeroDivisors R`).

## Main declarations

- `ringCommutator`, `ringCommutator_def`, `ringCommutator_eq_zero_iff`, `op_ringCommutator`: the
  ring commutator `x * y - y * x` and its algebraic and opposite-ring properties.
- `isAlternative_iff_associator_self_right_and_left`,
  `associator_middle_and_right_eq_zero_of_mem_leftNucleus`,
  `mem_assocCenter_iff_mem_leftNucleus_and_ringCommutator_eq_zero`: characterizations of
  alternative rings, the nucleus, and the center.
- `associator_mul_self_right_identities`, `self_mul_associator_left_identities`,
  `associator_nucleus_mul_identities`, `ringCommutator_mem_nucleus_left`,
  `ringCommutator_mem_nucleus_right`, `mul_associator_comm_of_mem_nucleus`,
  `ringCommutator_sq_mul_associator_eq_zero`: associator and nuclear commutator identities in
  non-unital alternative rings.
- `IsLeftZeroDivisor`, `IsRightZeroDivisor`, `IsZeroDivisor`, `not_isZeroDivisor_iff`,
  `forall_not_isZeroDivisor_iff_noZeroDivisors`: left, right, and two-sided zero divisors and their
  equivalence with `NoZeroDivisors`.
- `nucleus_le_and_eq_assocCenter_of_associator`, `not_isZeroDivisor_of_mem_nucleus`,
  `not_isZeroDivisor_of_notMem_nucleus`, `not_isZeroDivisor_of_associator_not_isZeroDivisor`,
  `noZeroDivisors_of_associator_not_isZeroDivisor`, `not_isLeftZeroDivisor_of_associator`,
  `not_isRightZeroDivisor_of_associator`: centrality of the nucleus, absence of zero divisors on
  and outside the nucleus, Part (a) of the Main Theorem, and both one-sided zero-divisor
  refinements.

## Source correspondence

- `main.tex` (`arXiv:2106.11100v2`):
  - Definitions 2.1 (1)–(5) — `associator`, `ringCommutator`,
    `isAlternative_iff_associator_self_right_and_left`, `NonAssocRing.leftNucleus`,
    `associator_middle_and_right_eq_zero_of_mem_leftNucleus`, `NonAssocRing.nucleus`,
    `NonAssocRing.assocCenter`, `mem_assocCenter_iff_mem_leftNucleus_and_ringCommutator_eq_zero`
  - Lemma 2.2 (``) —
    (1) `associator_mul_self_eq_associator_mul_middle`,
    `associator_mul_middle_eq_associator_mul_right`, `associator_mul_self_right_identities`;
    (2) `self_mul_associator_eq_associator_mul_middle`,
    `associator_mul_middle_eq_associator_mul_right_self`, `self_mul_associator_left_identities`;
    (3) `associator_mul_nucleus_eq_nucleus_mul`, `associator_nucleus_mul_eq_associator_mul`,
    `associator_mul_eq_mul_associator_of_mem_nucleus`, `associator_nucleus_mul_identities`,
    `associator_leftNucleus_mul_identities`;
    (4) `ringCommutator_mem_nucleus_left`, `ringCommutator_mem_nucleus_right`;
    (5) `mul_associator_comm_of_mem_nucleus`, `ringCommutator_associator_eq_zero_of_mem_nucleus`;
    (6) `ringCommutator_mul_ringCommutator_mul_associator_eq_zero`,
    `ringCommutator_sq_mul_associator_eq_zero`
  - Lemma 3.1 (``) —
    (1) `nucleus_le_and_eq_assocCenter_of_associator`;
    (2) `not_isZeroDivisor_of_mem_nucleus`;
    (3) `not_isZeroDivisor_of_notMem_nucleus`;
    combined `nucleus_eq_assocCenter_and_not_isZeroDivisor`
  - Main Theorem Part (a) (``) —
    `not_isZeroDivisor_of_associator_not_isZeroDivisor`,
    `noZeroDivisors_of_associator_not_isZeroDivisor`
  - Remark 3.2 (``) — `IsLeftZeroDivisor`, `IsRightZeroDivisor`, `IsZeroDivisor`,
    `not_isZeroDivisor_iff`, `not_isLeftZeroDivisor_of_associator`,
    `noZeroDivisors_of_associator_not_isLeftZeroDivisor`, `not_isRightZeroDivisor_of_associator`,
    `noZeroDivisors_of_associator_not_isRightZeroDivisor`

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2106_11100

open NonAssocRing
open scoped Quaternion

/-! ### Commutator, alternative rings, nucleus, and center -/

section Defs

variable {R : Type*} [NonUnitalNonAssocRing R]

/-- The *ring commutator* `(x, y) = x * y - y * x` of two elements in a (not necessarily unital or
associative) ring `R`. -/
def ringCommutator (x y : R) : R := x * y - y * x

/-- Explicit formula for `ringCommutator`. -/
theorem ringCommutator_def (x y : R) : ringCommutator x y = x * y - y * x := by rfl

@[simp, grind =] theorem ringCommutator_self (x : R) : ringCommutator x x = 0 := sub_self (x * x)

@[simp, grind =] theorem ringCommutator_zero_left (x : R) : ringCommutator 0 x = 0 := by
  rw [ringCommutator_def, zero_mul, mul_zero, sub_self]

@[simp, grind =] theorem ringCommutator_zero_right (x : R) : ringCommutator x 0 = 0 := by
  rw [ringCommutator_def, mul_zero, zero_mul, sub_self]

@[simp, grind =] theorem ringCommutator_neg_left (x y : R) :
    ringCommutator (-x) y = -ringCommutator x y := by
  simp only [ringCommutator_def, neg_mul, mul_neg]; abel

@[simp, grind =] theorem ringCommutator_neg_right (x y : R) :
    ringCommutator x (-y) = -ringCommutator x y := by
  simp only [ringCommutator_def, mul_neg, neg_mul]; abel

/-- Skew-symmetry of the ring commutator: `ringCommutator y x = -ringCommutator x y`. -/
theorem ringCommutator_neg_swap (x y : R) : ringCommutator y x = -ringCommutator x y := by
  rw [ringCommutator_def, ringCommutator_def, neg_sub]

/-- The sum of `ringCommutator x y` and `ringCommutator y x` vanishes. -/
theorem ringCommutator_add_swap (x y : R) : ringCommutator x y + ringCommutator y x = 0 := by
  rw [ringCommutator_neg_swap x y, add_neg_cancel]

/-- Additivity of `ringCommutator` in its first argument. -/
theorem ringCommutator_add_left (x y z : R) :
    ringCommutator (x + y) z = ringCommutator x z + ringCommutator y z := by
  simp only [ringCommutator_def, add_mul, mul_add]; abel

/-- Additivity of `ringCommutator` in its second argument. -/
theorem ringCommutator_add_right (x y z : R) :
    ringCommutator x (y + z) = ringCommutator x y + ringCommutator x z := by
  simp only [ringCommutator_def, mul_add, add_mul]; abel

/-- Subtraction in the first argument of `ringCommutator`. -/
theorem ringCommutator_sub_left (x y z : R) :
    ringCommutator (x - y) z = ringCommutator x z - ringCommutator y z := by
  simp only [ringCommutator_def, sub_mul, mul_sub]; abel

/-- Subtraction in the second argument of `ringCommutator`. -/
theorem ringCommutator_sub_right (x y z : R) :
    ringCommutator x (y - z) = ringCommutator x y - ringCommutator x z := by
  simp only [ringCommutator_def, mul_sub, sub_mul]; abel

/-- Two elements commute if and only if their ring commutator vanishes. -/
@[simp, grind =] theorem ringCommutator_eq_zero_iff {x y : R} :
    ringCommutator x y = 0 ↔ x * y = y * x := by rw [ringCommutator_def, sub_eq_zero]

/-- In the opposite ring `Rᵐᵒᵖ`, `MulOpposite.op` reverses the arguments of `ringCommutator`. -/
@[simp] theorem op_ringCommutator (x y : R) :
    MulOpposite.op (ringCommutator x y) = ringCommutator (MulOpposite.op y) (MulOpposite.op x) := by
  simp only [ringCommutator_def, MulOpposite.op_sub, MulOpposite.op_mul]

/-- Formula for `ringCommutator` on elements of `Rᵐᵒᵖ` in terms of `MulOpposite.unop`. -/
theorem ringCommutator_op (x y : Rᵐᵒᵖ) :
    ringCommutator x y =
      MulOpposite.op (ringCommutator (MulOpposite.unop y) (MulOpposite.unop x)) := by
  simp only [op_ringCommutator, MulOpposite.op_unop]

private lemma not_associative_iff_exists_associator_ne_zero :
    ¬ Std.Associative (· * · : R → R → R) ↔ ∃ x y z : R, associator x y z ≠ 0 := by
  rw [← associator_eq_zero_iff_associative, funext_iff]
  simp only [Pi.zero_apply, funext_iff]
  push Not
  rfl

private lemma associative_op_iff :
    Std.Associative (· * · : Rᵐᵒᵖ → Rᵐᵒᵖ → Rᵐᵒᵖ) ↔ Std.Associative (· * · : R → R → R) := by
  refine ⟨fun ⟨h⟩ ↦ ⟨fun x y z ↦ ?_⟩, fun ⟨h⟩ ↦ ⟨fun x y z ↦ ?_⟩⟩
  · exact MulOpposite.op_injective (h (MulOpposite.op z) (MulOpposite.op y) (MulOpposite.op x)).symm
  · exact MulOpposite.unop_injective
      (h (MulOpposite.unop z) (MulOpposite.unop y) (MulOpposite.unop x)).symm

/-- In any flexible ring `R`, the associator on `Rᵐᵒᵖ` satisfies
`associator x y z = op (associator (unop x) (unop y) (unop z))`. -/
theorem associator_op_eq_op_associator [IsFlexible R] (x y z : Rᵐᵒᵖ) :
    associator x y z =
      MulOpposite.op
        (associator (MulOpposite.unop x) (MulOpposite.unop y) (MulOpposite.unop z)) := by
  rw [associator_op, associator_swap_outer (MulOpposite.unop x) (MulOpposite.unop y)
    (MulOpposite.unop z), MulOpposite.op_neg, neg_neg]

private lemma op_mem_nucleus_iff {x : R} : MulOpposite.op x ∈ nucleus Rᵐᵒᵖ ↔ x ∈ nucleus R := by
  simp only [mem_nucleus_iff, mem_leftNucleus_iff, mem_middleNucleus_iff, mem_rightNucleus_iff]
  refine ⟨fun ⟨hl, hm, hr⟩ ↦ ⟨fun y z ↦ ?_, fun y z ↦ ?_, fun y z ↦ ?_⟩,
    fun ⟨hl, hm, hr⟩ ↦ ⟨fun y z ↦ ?_, fun y z ↦ ?_, fun y z ↦ ?_⟩⟩
  · simpa only [associator_op, MulOpposite.unop_op, neg_eq_zero, MulOpposite.op_eq_zero_iff] using
      hr (MulOpposite.op z) (MulOpposite.op y)
  · simpa only [associator_op, MulOpposite.unop_op, neg_eq_zero, MulOpposite.op_eq_zero_iff] using
      hm (MulOpposite.op z) (MulOpposite.op y)
  · simpa only [associator_op, MulOpposite.unop_op, neg_eq_zero, MulOpposite.op_eq_zero_iff] using
      hl (MulOpposite.op z) (MulOpposite.op y)
  · simp only [associator_op, MulOpposite.unop_op, hr, MulOpposite.op_zero, neg_zero]
  · simp only [associator_op, MulOpposite.unop_op, hm, MulOpposite.op_zero, neg_zero]
  · simp only [associator_op, MulOpposite.unop_op, hl, MulOpposite.op_zero, neg_zero]

/-- A nonassociative ring `R` is alternative if and only if `(x, y, y) = 0` and `(y, y, x) = 0` for
all `x, y : R`. -/
theorem isAlternative_iff_associator_self_right_and_left :
    IsAlternative R ↔ ∀ x y : R, associator x y y = 0 ∧ associator y y x = 0 := by
  rw [isAlternative_iff_associator_eq_zero]
  exact ⟨fun ⟨hl, hr⟩ x y ↦ ⟨hr x y, hl y x⟩, fun h ↦ ⟨fun x y ↦ (h y x).2, fun x y ↦ (h x y).1⟩⟩

/-- In an alternative ring `R`, skew-symmetry of the associator implies that every element `n` of
`leftNucleus R` also satisfies `associator x n y = 0` and `associator x y n = 0` for all
`x, y : R`. -/
theorem associator_middle_and_right_eq_zero_of_mem_leftNucleus [IsAlternative R] {n : R}
    (hn : n ∈ leftNucleus R) (x y : R) : associator x n y = 0 ∧ associator x y n = 0 := by
  refine ⟨?_, ?_⟩
  · rw [associator_swap_left n x y, mem_leftNucleus_iff.mp hn x y, neg_zero]
  · rw [associator_cycle_left n x y, mem_leftNucleus_iff.mp hn x y]

/-- In an alternative ring `R`, membership in `leftNucleus R` coincides with membership in
`nucleus R`. -/
theorem mem_leftNucleus_iff_mem_nucleus [IsAlternative R] {n : R} :
    n ∈ leftNucleus R ↔ n ∈ nucleus R := by rw [leftNucleus_eq_nucleus R]

/-- Membership in `assocCenter R` characterized via `nucleus R` and vanishing of
`ringCommutator`. -/
theorem mem_assocCenter_iff_mem_nucleus_and_ringCommutator_eq_zero {c : R} :
    c ∈ assocCenter R ↔ c ∈ nucleus R ∧ ∀ x : R, ringCommutator c x = 0 := by
  simp only [mem_assocCenter_iff, ringCommutator_eq_zero_iff]

/-- In an alternative ring `R`, an element `c` lies in `assocCenter R` if and only if
`c ∈ leftNucleus R` and `ringCommutator c x = 0` for all `x : R`. -/
theorem mem_assocCenter_iff_mem_leftNucleus_and_ringCommutator_eq_zero [IsAlternative R] {c : R} :
    c ∈ assocCenter R ↔ c ∈ leftNucleus R ∧ ∀ x : R, ringCommutator c x = 0 := by
  rw [leftNucleus_eq_nucleus R, mem_assocCenter_iff_mem_nucleus_and_ringCommutator_eq_zero]

/-- In any nonassociative ring, `(n * x, y, z) = n * (x, y, z)` for every `n ∈ nucleus R`. -/
theorem associator_nucleus_mul_eq_mul_associator {n : R} (hn : n ∈ nucleus R) (x y z : R) :
    associator (n * x) y z = n * associator x y z := by
  have hln := mem_leftNucleus_iff.mp (nucleus_le_leftNucleus hn)
  have h := associator_cocycle n x y z
  rw [hln (x * y) z, hln x (y * z), hln x y, zero_mul, add_zero, sub_zero, add_zero,
    sub_eq_zero] at h
  exact h.symm

/-- For any nuclear element `n ∈ nucleus R` of a nonassociative ring `R`, the commutator map
`a ↦ ringCommutator a n` is a derivation:
`ringCommutator (a * b) n = a * ringCommutator b n + ringCommutator a n * b`. -/
theorem ringCommutator_mul_left_of_mem_nucleus {n : R} (hn : n ∈ nucleus R) (a b : R) :
    ringCommutator (a * b) n = a * ringCommutator b n + ringCommutator a n * b := by
  obtain ⟨hl, hm, hr⟩ := mem_nucleus_iff.mp hn
  have hln : n * a * b = n * (a * b) := mem_leftNucleus_iff_mul_assoc.mp hl a b
  have hmn : a * n * b = a * (n * b) := mem_middleNucleus_iff_mul_assoc.mp hm a b
  have hrn : a * b * n = a * (b * n) := mem_rightNucleus_iff_mul_assoc.mp hr a b
  simp only [ringCommutator_def, mul_sub, sub_mul, hrn, hmn, hln]; abel

end Defs

/-! ### Associator and nuclear commutator identities in alternative rings -/

section AlternativeIdentities

variable {R : Type*} [NonUnitalNonAssocRing R] [IsAlternative R]

/-- In an alternative ring, `(x, y, z) * x = (x, x * y, z)`. -/
theorem associator_mul_self_eq_associator_mul_middle (x y z : R) :
    associator x y z * x = associator x (x * y) z := by
  rw [← associator_mul_left_self x y z, associator_cycle_right (x * y) z x]

/-- In an alternative ring, `(x, x * y, z) = (x, y, x * z)`. -/
theorem associator_mul_middle_eq_associator_mul_right (x y z : R) :
    associator x (x * y) z = associator x y (x * z) :=
  (associator_mul_right_eq_mul_middle x y z).symm

/-- In an alternative ring, `(x, y, z) * x = (x, y, x * z)`. -/
theorem associator_mul_self_eq_associator_mul_right (x y z : R) :
    associator x y z * x = associator x y (x * z) :=
  (associator_mul_self_eq_associator_mul_middle x y z).trans
    (associator_mul_middle_eq_associator_mul_right x y z)

/-- Right-multiplication associator identities `(x, y, z) * x = (x, x * y, z) = (x, y, x * z)` in
an alternative ring. -/
theorem associator_mul_self_right_identities (x y z : R) :
    associator x y z * x = associator x (x * y) z ∧
      associator x (x * y) z = associator x y (x * z) :=
  ⟨associator_mul_self_eq_associator_mul_middle x y z,
    associator_mul_middle_eq_associator_mul_right x y z⟩

/-- In an alternative ring, `(x, y * x, z) = (x, y, z * x)`. -/
theorem associator_mul_middle_eq_associator_mul_right_self (x y z : R) :
    associator x (y * x) z = associator x y (z * x) := by
  apply neg_inj.mp
  rw [← associator_swap_outer x (y * x) z, ← associator_mul_left_eq_mul_middle x z y,
    associator_swap_outer x y (z * x)]

/-- In an alternative ring, `x * (x, y, z) = (x, y * x, z)`. -/
theorem self_mul_associator_eq_associator_mul_middle (x y z : R) :
    x * associator x y z = associator x (y * x) z := by
  rw [associator_mul_middle_eq_associator_mul_right_self, associator_mul_right_self]

/-- In an alternative ring, `x * (x, y, z) = (x, y, z * x)`. -/
theorem self_mul_associator_eq_associator_mul_right_self (x y z : R) :
    x * associator x y z = associator x y (z * x) :=
  (associator_mul_right_self x y z).symm

/-- Left-multiplication associator identities `x * (x, y, z) = (x, y * x, z) = (x, y, z * x)` in
an alternative ring. -/
theorem self_mul_associator_left_identities (x y z : R) :
    x * associator x y z = associator x (y * x) z ∧
      associator x (y * x) z = associator x y (z * x) :=
  ⟨self_mul_associator_eq_associator_mul_middle x y z,
    associator_mul_middle_eq_associator_mul_right_self x y z⟩

/-- In an alternative ring, `(x * n, y, z) = (x, y, z) * n` for every `n ∈ nucleus R`. -/
theorem associator_mul_nucleus_eq_associator_mul {n : R} (hn : n ∈ nucleus R) (x y z : R) :
    associator (x * n) y z = associator x y z * n := by
  have hrn := mem_rightNucleus_iff.mp (nucleus_le_rightNucleus hn)
  have h := associator_cocycle y z x n
  rw [hrn z x, hrn (y * z) x, hrn y (z * x), mul_zero, sub_zero, zero_add, zero_sub] at h
  rw [← associator_cycle_left (x * n) y z, neg_add_eq_zero.mp h, associator_cycle_left x y z]

/-- In an alternative ring, `(x * n, y, z) = n * (x, y, z)` for every `n ∈ nucleus R`. -/
theorem associator_mul_nucleus_eq_mul_associator {n : R} (hn : n ∈ nucleus R) (x y z : R) :
    associator (x * n) y z = n * associator x y z := by
  obtain ⟨hl, hm, _⟩ := mem_nucleus_iff.mp hn
  have h := associator_cocycle x n y z
  rw [mem_leftNucleus_iff.mp hl y z, mem_middleNucleus_iff.mp hm x (y * z),
    mem_middleNucleus_iff.mp hm x y, mul_zero, zero_mul, zero_sub, sub_zero, add_zero] at h
  rw [neg_add_eq_zero.mp h, associator_swap_left (n * y) x z,
    associator_nucleus_mul_eq_mul_associator hn y x z, associator_swap_left x y z, mul_neg,
    neg_neg]

/-- In an alternative ring, `(x * n, y, z) = (n * x, y, z)` for every `n ∈ nucleus R`. -/
theorem associator_mul_nucleus_eq_nucleus_mul {n : R} (hn : n ∈ nucleus R) (x y z : R) :
    associator (x * n) y z = associator (n * x) y z :=
  (associator_mul_nucleus_eq_mul_associator hn x y z).trans
    (associator_nucleus_mul_eq_mul_associator hn x y z).symm

/-- In an alternative ring, `(n * x, y, z) = (x, y, z) * n` for every `n ∈ nucleus R`. -/
theorem associator_nucleus_mul_eq_associator_mul {n : R} (hn : n ∈ nucleus R) (x y z : R) :
    associator (n * x) y z = associator x y z * n :=
  (associator_mul_nucleus_eq_nucleus_mul hn x y z).symm.trans
    (associator_mul_nucleus_eq_associator_mul hn x y z)

/-- In an alternative ring, `(x, y, z) * n = n * (x, y, z)` for every `n ∈ nucleus R`. -/
theorem associator_mul_eq_mul_associator_of_mem_nucleus {n : R} (hn : n ∈ nucleus R)
    (x y z : R) : associator x y z * n = n * associator x y z :=
  (associator_mul_nucleus_eq_associator_mul hn x y z).symm.trans
    (associator_mul_nucleus_eq_mul_associator hn x y z)

/-- Nuclear associator identities
`(x * n, y, z) = (n * x, y, z) = (x, y, z) * n = n * (x, y, z)` for `n ∈ nucleus R` in an
alternative ring. -/
theorem associator_nucleus_mul_identities {n : R} (hn : n ∈ nucleus R) (x y z : R) :
    associator (x * n) y z = associator (n * x) y z ∧
      associator (n * x) y z = associator x y z * n ∧
      associator x y z * n = n * associator x y z :=
  ⟨associator_mul_nucleus_eq_nucleus_mul hn x y z,
    associator_nucleus_mul_eq_associator_mul hn x y z,
    associator_mul_eq_mul_associator_of_mem_nucleus hn x y z⟩

/-- Nuclear associator identities
`(x * n, y, z) = (n * x, y, z) = (x, y, z) * n = n * (x, y, z)` for `n ∈ leftNucleus R` in an
alternative ring. -/
theorem associator_leftNucleus_mul_identities {n : R} (hn : n ∈ leftNucleus R) (x y z : R) :
    associator (x * n) y z = associator (n * x) y z ∧
      associator (n * x) y z = associator x y z * n ∧
      associator x y z * n = n * associator x y z :=
  associator_nucleus_mul_identities (mem_leftNucleus_iff_mem_nucleus.mp hn) x y z

/-- In an alternative ring, `[N, R] ⊆ N`: if `n ∈ nucleus R`, then `ringCommutator n w ∈ nucleus R`
for every `w : R`. -/
theorem ringCommutator_mem_nucleus_left {n : R} (hn : n ∈ nucleus R) (w : R) :
    ringCommutator n w ∈ nucleus R := by
  rw [← leftNucleus_eq_nucleus R, mem_leftNucleus_iff]
  intro y z
  have hsub : associator (n * w - w * n) y z =
      associator (n * w) y z - associator (w * n) y z := by
    simp only [associator_apply, sub_mul]; abel
  rw [ringCommutator_def, hsub, associator_mul_nucleus_eq_nucleus_mul hn w y z, sub_self]

/-- In an alternative ring, `[R, N] ⊆ N`: if `n ∈ nucleus R`, then `ringCommutator w n ∈ nucleus R`
for every `w : R`. -/
theorem ringCommutator_mem_nucleus_right {n : R} (hn : n ∈ nucleus R) (w : R) :
    ringCommutator w n ∈ nucleus R := by
  rw [ringCommutator_neg_swap n w]; exact neg_mem (ringCommutator_mem_nucleus_left hn w)

/-- Left-nucleus form of `[N, R] ⊆ N`: if `n ∈ leftNucleus R`, then
`ringCommutator n w ∈ leftNucleus R` for every `w : R`. -/
theorem ringCommutator_mem_leftNucleus_left {n : R} (hn : n ∈ leftNucleus R) (w : R) :
    ringCommutator n w ∈ leftNucleus R := by
  rw [leftNucleus_eq_nucleus R] at hn ⊢; exact ringCommutator_mem_nucleus_left hn w

/-- Left-nucleus form of `[R, N] ⊆ N`: if `n ∈ leftNucleus R`, then
`ringCommutator w n ∈ leftNucleus R` for every `w : R`. -/
theorem ringCommutator_mem_leftNucleus_right {n : R} (hn : n ∈ leftNucleus R) (w : R) :
    ringCommutator w n ∈ leftNucleus R := by
  rw [leftNucleus_eq_nucleus R] at hn ⊢; exact ringCommutator_mem_nucleus_right hn w

/-- Nuclear elements commute with associators in an alternative ring:
`n * associator x y z = associator x y z * n` for every `n ∈ nucleus R`. -/
theorem mul_associator_comm_of_mem_nucleus {n : R} (hn : n ∈ nucleus R) (x y z : R) :
    n * associator x y z = associator x y z * n :=
  (associator_mul_eq_mul_associator_of_mem_nucleus hn x y z).symm

/-- Left-nucleus elements commute with associators in an alternative ring. -/
theorem mul_associator_comm_of_mem_leftNucleus {n : R} (hn : n ∈ leftNucleus R) (x y z : R) :
    n * associator x y z = associator x y z * n :=
  mul_associator_comm_of_mem_nucleus (mem_leftNucleus_iff_mem_nucleus.mp hn) x y z

/-- The ring commutator of any nuclear element with any associator vanishes:
`ringCommutator n (associator x y z) = 0`. -/
theorem ringCommutator_associator_eq_zero_of_mem_nucleus {n : R} (hn : n ∈ nucleus R)
    (x y z : R) : ringCommutator n (associator x y z) = 0 :=
  ringCommutator_eq_zero_iff.mpr (mul_associator_comm_of_mem_nucleus hn x y z)

/-- Right-hand commutator form of nuclear-associator commutativity:
`ringCommutator (associator x y z) n = 0` for every `n ∈ nucleus R`. -/
theorem ringCommutator_associator_left_eq_zero_of_mem_nucleus {n : R} (hn : n ∈ nucleus R)
    (x y z : R) : ringCommutator (associator x y z) n = 0 :=
  ringCommutator_eq_zero_iff.mpr (associator_mul_eq_mul_associator_of_mem_nucleus hn x y z)

/-- In an alternative ring, `ringCommutator w n * associator w u z = 0` for every `n ∈ nucleus R`
and all `w, u, z : R`. -/
theorem ringCommutator_mul_associator_self_of_mem_nucleus {n : R} (hn : n ∈ nucleus R)
    (w u z : R) : ringCommutator w n * associator w u z = 0 := by
  have hd_mem : ringCommutator w n ∈ nucleus R := ringCommutator_mem_nucleus_right hn w
  have hder := ringCommutator_mul_left_of_mem_nucleus hn (associator w u z) w
  rw [associator_mul_self_eq_associator_mul_middle w u z,
    ringCommutator_associator_left_eq_zero_of_mem_nucleus hn w (w * u) z,
    ringCommutator_associator_left_eq_zero_of_mem_nucleus hn w u z, zero_mul, add_zero] at hder
  rw [mul_associator_comm_of_mem_nucleus hd_mem w u z, ← hder]

/-- Skew-symmetry of `ringCommutator a n * associator b y z` in `(a, b)` for `n ∈ nucleus R` in an
alternative ring:
`ringCommutator a n * associator b y z = -(ringCommutator b n * associator a y z)`. -/
theorem ringCommutator_mul_associator_swap_of_mem_nucleus {n : R} (hn : n ∈ nucleus R)
    (a b y z : R) :
    ringCommutator a n * associator b y z = -(ringCommutator b n * associator a y z) := by
  have h := ringCommutator_mul_associator_self_of_mem_nucleus hn (a + b) y z
  rw [ringCommutator_add_left, TauCeti.associator_add_left, add_mul, mul_add, mul_add,
    ringCommutator_mul_associator_self_of_mem_nucleus hn a y z,
    ringCommutator_mul_associator_self_of_mem_nucleus hn b y z, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

/-- In an alternative ring, `ringCommutator w n * (ringCommutator w n * associator x y z) = 0` for
every `n ∈ nucleus R` and all `w, x, y, z : R`. -/
theorem ringCommutator_mul_ringCommutator_mul_associator_eq_zero {n : R} (hn : n ∈ nucleus R)
    (w x y z : R) : ringCommutator w n * (ringCommutator w n * associator x y z) = 0 := by
  have hdx_mem : ringCommutator x n ∈ nucleus R := ringCommutator_mem_nucleus_right hn x
  have hstep : ringCommutator x n * associator w y z =
      associator w (ringCommutator x n * y) z := by
    rw [associator_swap_left y w z, mul_neg,
      ← associator_nucleus_mul_eq_mul_associator hdx_mem y w z,
      associator_swap_left w (ringCommutator x n * y) z, neg_neg]
  rw [ringCommutator_mul_associator_swap_of_mem_nucleus hn w x y z, hstep, mul_neg,
    ringCommutator_mul_associator_self_of_mem_nucleus hn w (ringCommutator x n * y) z, neg_zero]

/-- In an alternative ring, `(ringCommutator w n * ringCommutator w n) * associator x y z = 0` for
every `n ∈ nucleus R` and all `w, x, y, z : R`. -/
theorem ringCommutator_sq_mul_associator_eq_zero {n : R} (hn : n ∈ nucleus R) (w x y z : R) :
    ringCommutator w n * ringCommutator w n * associator x y z = 0 := by
  have hdw_left : ringCommutator w n ∈ leftNucleus R :=
    nucleus_le_leftNucleus (ringCommutator_mem_nucleus_right hn w)
  rw [mem_leftNucleus_iff_mul_assoc.mp hdw_left (ringCommutator w n) (associator x y z),
    ringCommutator_mul_ringCommutator_mul_associator_eq_zero hn w x y z]

/-- Left-nucleus version of `(ringCommutator w n * ringCommutator w n) * associator x y z = 0` in
an alternative ring. -/
theorem ringCommutator_sq_mul_associator_eq_zero_of_mem_leftNucleus {n : R}
    (hn : n ∈ leftNucleus R) (w x y z : R) :
    ringCommutator w n * ringCommutator w n * associator x y z = 0 :=
  ringCommutator_sq_mul_associator_eq_zero (mem_leftNucleus_iff_mem_nucleus.mp hn) w x y z

end AlternativeIdentities

/-! ### Left, right, and two-sided zero divisors -/

section ZeroDivisors

variable {R : Type*} [NonUnitalNonAssocRing R]

/-- A nonzero element `x : R` is a *left zero divisor* if there exists a nonzero `y : R` such that
`x * y = 0`. -/
def IsLeftZeroDivisor (x : R) : Prop := x ≠ 0 ∧ ∃ y : R, y ≠ 0 ∧ x * y = 0

/-- A nonzero element `x : R` is a *right zero divisor* if there exists a nonzero `y : R` such that
`y * x = 0`. -/
def IsRightZeroDivisor (x : R) : Prop := x ≠ 0 ∧ ∃ y : R, y ≠ 0 ∧ y * x = 0

/-- An element `x : R` is a *zero divisor* if it is either a left zero divisor or a right zero
divisor. -/
def IsZeroDivisor (x : R) : Prop := IsLeftZeroDivisor x ∨ IsRightZeroDivisor x

theorem isLeftZeroDivisor_def (x : R) :
    IsLeftZeroDivisor x = (x ≠ 0 ∧ ∃ y : R, y ≠ 0 ∧ x * y = 0) := by rfl

theorem isRightZeroDivisor_def (x : R) :
    IsRightZeroDivisor x = (x ≠ 0 ∧ ∃ y : R, y ≠ 0 ∧ y * x = 0) := by rfl

theorem isZeroDivisor_def (x : R) :
    IsZeroDivisor x = (IsLeftZeroDivisor x ∨ IsRightZeroDivisor x) := by rfl

@[grind =] theorem isLeftZeroDivisor_iff {x : R} :
    IsLeftZeroDivisor x ↔ x ≠ 0 ∧ ∃ y : R, y ≠ 0 ∧ x * y = 0 := by rfl

@[grind =] theorem isRightZeroDivisor_iff {x : R} :
    IsRightZeroDivisor x ↔ x ≠ 0 ∧ ∃ y : R, y ≠ 0 ∧ y * x = 0 := by rfl

@[grind =] theorem isZeroDivisor_iff {x : R} :
    IsZeroDivisor x ↔ IsLeftZeroDivisor x ∨ IsRightZeroDivisor x := by rfl

/-- Every left zero divisor is nonzero. -/
theorem IsLeftZeroDivisor.ne_zero {x : R} (h : IsLeftZeroDivisor x) : x ≠ 0 :=
  (isLeftZeroDivisor_iff.mp h).1

/-- Every right zero divisor is nonzero. -/
theorem IsRightZeroDivisor.ne_zero {x : R} (h : IsRightZeroDivisor x) : x ≠ 0 :=
  (isRightZeroDivisor_iff.mp h).1

/-- Every zero divisor is nonzero. -/
theorem IsZeroDivisor.ne_zero {x : R} (h : IsZeroDivisor x) : x ≠ 0 :=
  (isZeroDivisor_iff.mp h).elim IsLeftZeroDivisor.ne_zero IsRightZeroDivisor.ne_zero

/-- Every left zero divisor is a zero divisor. -/
theorem IsLeftZeroDivisor.isZeroDivisor {x : R} (h : IsLeftZeroDivisor x) : IsZeroDivisor x :=
  isZeroDivisor_iff.mpr (Or.inl h)

/-- Every right zero divisor is a zero divisor. -/
theorem IsRightZeroDivisor.isZeroDivisor {x : R} (h : IsRightZeroDivisor x) : IsZeroDivisor x :=
  isZeroDivisor_iff.mpr (Or.inr h)

@[simp] theorem not_isLeftZeroDivisor_zero : ¬ IsLeftZeroDivisor (0 : R) := fun h ↦ h.ne_zero rfl
@[simp] theorem not_isRightZeroDivisor_zero : ¬ IsRightZeroDivisor (0 : R) := fun h ↦ h.ne_zero rfl
@[simp] theorem not_isZeroDivisor_zero : ¬ IsZeroDivisor (0 : R) := fun h ↦ h.ne_zero rfl

/-- An element `x : R` is not a zero divisor if and only if it is neither a left zero divisor nor a
right zero divisor. -/
@[simp, grind =] theorem not_isZeroDivisor_iff {x : R} :
    ¬ IsZeroDivisor x ↔ ¬ IsLeftZeroDivisor x ∧ ¬ IsRightZeroDivisor x := by
  rw [isZeroDivisor_iff, not_or]

/-- Left cancellation against `0` for a nonzero element that is not a left zero divisor. -/
theorem eq_zero_of_mul_eq_zero_of_not_isLeftZeroDivisor {x y : R} (hx : x ≠ 0)
    (h : ¬ IsLeftZeroDivisor x) (hxy : x * y = 0) : y = 0 := by
  by_contra hy; exact h (isLeftZeroDivisor_iff.mpr ⟨hx, y, hy, hxy⟩)

/-- Right cancellation against `0` for a nonzero element that is not a right zero divisor. -/
theorem eq_zero_of_mul_eq_zero_of_not_isRightZeroDivisor {x y : R} (hx : x ≠ 0)
    (h : ¬ IsRightZeroDivisor x) (hyx : y * x = 0) : y = 0 := by
  by_contra hy; exact h (isRightZeroDivisor_iff.mpr ⟨hx, y, hy, hyx⟩)

/-- If `x ≠ 0` is not a left zero divisor and `y ≠ 0`, then `x * y ≠ 0`. -/
theorem mul_ne_zero_of_not_isLeftZeroDivisor {x y : R} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : ¬ IsLeftZeroDivisor x) : x * y ≠ 0 :=
  fun hxy ↦ hy (eq_zero_of_mul_eq_zero_of_not_isLeftZeroDivisor hx h hxy)

/-- If `x ≠ 0` is not a right zero divisor and `y ≠ 0`, then `y * x ≠ 0`. -/
theorem mul_ne_zero_of_not_isRightZeroDivisor {x y : R} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : ¬ IsRightZeroDivisor x) : y * x ≠ 0 :=
  fun hyx ↦ hy (eq_zero_of_mul_eq_zero_of_not_isRightZeroDivisor hx h hyx)

/-- Left zero divisors in `Rᵐᵒᵖ` correspond to right zero divisors in `R`. -/
@[simp, grind =] theorem isLeftZeroDivisor_op_iff {x : R} :
    IsLeftZeroDivisor (MulOpposite.op x) ↔ IsRightZeroDivisor x := by
  rw [isLeftZeroDivisor_iff, isRightZeroDivisor_iff, MulOpposite.op_ne_zero_iff]
  refine and_congr_right' ⟨fun ⟨y, hy0, hxy⟩ ↦ ⟨MulOpposite.unop y, ?_, ?_⟩,
    fun ⟨y, hy0, hyx⟩ ↦ ⟨MulOpposite.op y, ?_, ?_⟩⟩
  · rwa [MulOpposite.unop_ne_zero_iff]
  · exact MulOpposite.op_injective (by simpa only [MulOpposite.op_mul, MulOpposite.op_unop,
      MulOpposite.op_zero] using hxy)
  · rwa [MulOpposite.op_ne_zero_iff]
  · rw [← MulOpposite.op_mul, hyx, MulOpposite.op_zero]

/-- Right zero divisors in `Rᵐᵒᵖ` correspond to left zero divisors in `R`. -/
@[simp, grind =] theorem isRightZeroDivisor_op_iff {x : R} :
    IsRightZeroDivisor (MulOpposite.op x) ↔ IsLeftZeroDivisor x := by
  rw [isRightZeroDivisor_iff, isLeftZeroDivisor_iff, MulOpposite.op_ne_zero_iff]
  refine and_congr_right' ⟨fun ⟨y, hy0, hyx⟩ ↦ ⟨MulOpposite.unop y, ?_, ?_⟩,
    fun ⟨y, hy0, hxy⟩ ↦ ⟨MulOpposite.op y, ?_, ?_⟩⟩
  · rwa [MulOpposite.unop_ne_zero_iff]
  · exact MulOpposite.op_injective (by simpa only [MulOpposite.op_mul, MulOpposite.op_unop,
      MulOpposite.op_zero] using hyx)
  · rwa [MulOpposite.op_ne_zero_iff]
  · rw [← MulOpposite.op_mul, hxy, MulOpposite.op_zero]

/-- Two-sided zero divisors in `Rᵐᵒᵖ` correspond to two-sided zero divisors in `R`. -/
@[simp, grind =] theorem isZeroDivisor_op_iff {x : R} :
    IsZeroDivisor (MulOpposite.op x) ↔ IsZeroDivisor x := by
  rw [isZeroDivisor_iff, isZeroDivisor_iff, isLeftZeroDivisor_op_iff, isRightZeroDivisor_op_iff,
    or_comm]

/-- A ring `R` has no left zero divisors if and only if `NoZeroDivisors R` holds. -/
theorem forall_not_isLeftZeroDivisor_iff_noZeroDivisors :
    (∀ x : R, ¬ IsLeftZeroDivisor x) ↔ NoZeroDivisors R := by
  refine ⟨fun h ↦ ⟨fun {a b} hab ↦ ?_⟩, fun h x hx_lzd ↦ ?_⟩
  · by_cases ha : a = 0
    · exact Or.inl ha
    · exact Or.inr (eq_zero_of_mul_eq_zero_of_not_isLeftZeroDivisor ha (h a) hab)
  · obtain ⟨hx, y, hy, hxy⟩ := isLeftZeroDivisor_iff.mp hx_lzd
    rcases eq_zero_or_eq_zero_of_mul_eq_zero hxy with rfl | rfl
    · exact hx rfl
    · exact hy rfl

/-- A ring `R` has no right zero divisors if and only if `NoZeroDivisors R` holds. -/
theorem forall_not_isRightZeroDivisor_iff_noZeroDivisors :
    (∀ x : R, ¬ IsRightZeroDivisor x) ↔ NoZeroDivisors R := by
  refine ⟨fun h ↦ ⟨fun {a b} hab ↦ ?_⟩, fun h x hx_rzd ↦ ?_⟩
  · by_cases hb : b = 0
    · exact Or.inr hb
    · exact Or.inl (eq_zero_of_mul_eq_zero_of_not_isRightZeroDivisor hb (h b) hab)
  · obtain ⟨hx, y, hy, hyx⟩ := isRightZeroDivisor_iff.mp hx_rzd
    rcases eq_zero_or_eq_zero_of_mul_eq_zero hyx with rfl | rfl
    · exact hy rfl
    · exact hx rfl

/-- A ring `R` has no zero divisors (`∀ x, ¬ IsZeroDivisor x`) if and only if `NoZeroDivisors R`
holds. -/
theorem forall_not_isZeroDivisor_iff_noZeroDivisors :
    (∀ x : R, ¬ IsZeroDivisor x) ↔ NoZeroDivisors R := by
  simp only [not_isZeroDivisor_iff, forall_and,
    forall_not_isLeftZeroDivisor_iff_noZeroDivisors,
    forall_not_isRightZeroDivisor_iff_noZeroDivisors, and_self]

end ZeroDivisors

/-! ### Proper alternative rings whose associators are not zero divisors -/

section LeftZeroDivisorVariant

variable {R : Type*} [NonUnitalNonAssocRing R] [IsAlternative R]

/-- If `R` is a nonassociative alternative ring whose nonzero associators are not left zero
divisors, then `nucleus R ≤ assocCenter R`. -/
theorem nucleus_le_assocCenter_of_not_isLeftZeroDivisor
    (h_nonassoc : ¬ Std.Associative (· * · : R → R → R))
    (h_assoc_left : ∀ x y z : R, associator x y z ≠ 0 → ¬ IsLeftZeroDivisor (associator x y z)) :
    nucleus R ≤ assocCenter R := by
  obtain ⟨x₀, y₀, z₀, hu₀⟩ := not_associative_iff_exists_associator_ne_zero.mp h_nonassoc
  intro n hn
  refine mem_assocCenter_iff.mpr ⟨hn, fun w ↦ ?_⟩
  suffices hd0 : ringCommutator w n = 0 by exact (ringCommutator_eq_zero_iff.mp hd0).symm
  by_contra hd
  have hd_nuc : ringCommutator w n ∈ nucleus R := ringCommutator_mem_nucleus_right hn w
  have hu_mul : associator x₀ y₀ z₀ * ringCommutator w n ≠ 0 :=
    mul_ne_zero_of_not_isLeftZeroDivisor hu₀ hd (h_assoc_left x₀ y₀ z₀ hu₀)
  have hv_eq : associator (ringCommutator w n * x₀) y₀ z₀ =
      associator x₀ y₀ z₀ * ringCommutator w n :=
    associator_nucleus_mul_eq_associator_mul hd_nuc x₀ y₀ z₀
  have hv_ne : associator (ringCommutator w n * x₀) y₀ z₀ ≠ 0 := hv_eq.symm ▸ hu_mul
  have hv_mul_ne : associator (ringCommutator w n * x₀) y₀ z₀ * ringCommutator w n ≠ 0 :=
    mul_ne_zero_of_not_isLeftZeroDivisor hv_ne hd
      (h_assoc_left (ringCommutator w n * x₀) y₀ z₀ hv_ne)
  have hv_mul_eq : associator (ringCommutator w n * x₀) y₀ z₀ * ringCommutator w n = 0 := by
    rw [← mul_associator_comm_of_mem_nucleus hd_nuc (ringCommutator w n * x₀) y₀ z₀,
      associator_nucleus_mul_eq_mul_associator hd_nuc x₀ y₀ z₀,
      ringCommutator_mul_ringCommutator_mul_associator_eq_zero hn w x₀ y₀ z₀]
  exact hv_mul_ne hv_mul_eq

/-- If `R` is a nonassociative alternative ring whose nonzero associators are not left zero
divisors, then `nucleus R = assocCenter R`. -/
theorem nucleus_eq_assocCenter_of_not_isLeftZeroDivisor
    (h_nonassoc : ¬ Std.Associative (· * · : R → R → R))
    (h_assoc_left : ∀ x y z : R, associator x y z ≠ 0 → ¬ IsLeftZeroDivisor (associator x y z)) :
    nucleus R = assocCenter R :=
  le_antisymm (nucleus_le_assocCenter_of_not_isLeftZeroDivisor h_nonassoc h_assoc_left)
    assocCenter_le_nucleus

/-- If `R` is a nonassociative alternative ring whose nonzero associators are not left zero
divisors, then no nonzero nuclear element `n ∈ nucleus R` is a left zero divisor. -/
theorem not_isLeftZeroDivisor_of_mem_nucleus
    (h_nonassoc : ¬ Std.Associative (· * · : R → R → R))
    (h_assoc_left : ∀ x y z : R, associator x y z ≠ 0 → ¬ IsLeftZeroDivisor (associator x y z)) :
    ∀ n ∈ nucleus R, n ≠ 0 → ¬ IsLeftZeroDivisor n := by
  obtain ⟨x₀, y₀, z₀, hu₀⟩ := not_associative_iff_exists_associator_ne_zero.mp h_nonassoc
  intro n hn hn0 h_lzd
  obtain ⟨t, ht0, hnt⟩ := (isLeftZeroDivisor_iff.mp h_lzd).2
  have hun : associator x₀ y₀ z₀ * n ≠ 0 :=
    mul_ne_zero_of_not_isLeftZeroDivisor hu₀ hn0 (h_assoc_left x₀ y₀ z₀ hu₀)
  have hxn_eq : associator (x₀ * n) y₀ z₀ = associator x₀ y₀ z₀ * n :=
    associator_mul_nucleus_eq_associator_mul hn x₀ y₀ z₀
  have hxn_ne : associator (x₀ * n) y₀ z₀ ≠ 0 := hxn_eq.symm ▸ hun
  have h_mid : associator x₀ y₀ z₀ * n * t = associator x₀ y₀ z₀ * (n * t) :=
    mem_middleNucleus_iff_mul_assoc.mp (nucleus_le_middleNucleus hn) (associator x₀ y₀ z₀) t
  have hprod : associator (x₀ * n) y₀ z₀ * t = 0 := by rw [hxn_eq, h_mid, hnt, mul_zero]
  exact ht0 (eq_zero_of_mul_eq_zero_of_not_isLeftZeroDivisor hxn_ne
    (h_assoc_left (x₀ * n) y₀ z₀ hxn_ne) hprod)

/-- In an alternative ring whose nonzero associators are not left zero divisors, no element outside
`nucleus R` is a left zero divisor. -/
theorem not_isLeftZeroDivisor_of_notMem_nucleus
    (h_assoc_left : ∀ x y z : R, associator x y z ≠ 0 → ¬ IsLeftZeroDivisor (associator x y z)) :
    ∀ x : R, x ∉ nucleus R → ¬ IsLeftZeroDivisor x := by
  intro x hx_nuc h_lzd
  obtain ⟨hx0, t, ht0, hxt⟩ := isLeftZeroDivisor_iff.mp h_lzd
  rw [← leftNucleus_eq_nucleus R, mem_leftNucleus_iff] at hx_nuc
  push Not at hx_nuc
  obtain ⟨y, z, hu⟩ := hx_nuc
  let u : R := associator x y z
  have hux_ne : u * x ≠ 0 := mul_ne_zero_of_not_isLeftZeroDivisor hu hx0 (h_assoc_left x y z hu)
  have hux_eq : u * x = associator x (x * y) z :=
    associator_mul_self_eq_associator_mul_middle x y z
  have h_xxy_ne : associator x (x * y) z ≠ 0 := hux_eq ▸ hux_ne
  have hw_eq : associator u x t = associator x (x * y) z * t := by
    rw [associator_apply, hxt, mul_zero, sub_zero, hux_eq]
  by_cases hw : associator u x t = 0
  · rw [hw_eq] at hw
    exact ht0 (eq_zero_of_mul_eq_zero_of_not_isLeftZeroDivisor h_xxy_ne
      (h_assoc_left x (x * y) z h_xxy_ne) hw)
  · have hwx : associator u x t * x = 0 := by
      rw [associator_swap_left x u t, neg_mul, associator_mul_self_eq_associator_mul_right x u t,
        hxt, TauCeti.associator_zero_right, neg_zero]
    exact hx0 (eq_zero_of_mul_eq_zero_of_not_isLeftZeroDivisor hw (h_assoc_left u x t hw) hwx)

/-- Left-zero-divisor refinement: in a nonassociative alternative ring `R`, if no nonzero
associator is a left zero divisor, then `R` contains no left zero divisors. -/
theorem not_isLeftZeroDivisor_of_associator
    (h_nonassoc : ¬ Std.Associative (· * · : R → R → R))
    (h_assoc_left : ∀ x y z : R, associator x y z ≠ 0 → ¬ IsLeftZeroDivisor (associator x y z))
    (x : R) : ¬ IsLeftZeroDivisor x := by
  by_cases hx_nuc : x ∈ nucleus R
  · by_cases hx0 : x = 0
    · exact hx0 ▸ not_isLeftZeroDivisor_zero
    · exact not_isLeftZeroDivisor_of_mem_nucleus h_nonassoc h_assoc_left x hx_nuc hx0
  · exact not_isLeftZeroDivisor_of_notMem_nucleus h_assoc_left x hx_nuc

/-- Left-zero-divisor refinement (`NoZeroDivisors` form): if `R` is a nonassociative alternative
ring whose nonzero associators are not left zero divisors, then `NoZeroDivisors R` holds. -/
theorem noZeroDivisors_of_associator_not_isLeftZeroDivisor
    (h_nonassoc : ¬ Std.Associative (· * · : R → R → R))
    (h_assoc_left : ∀ x y z : R, associator x y z ≠ 0 → ¬ IsLeftZeroDivisor (associator x y z)) :
    NoZeroDivisors R :=
  forall_not_isLeftZeroDivisor_iff_noZeroDivisors.mp
    (not_isLeftZeroDivisor_of_associator h_nonassoc h_assoc_left)

end LeftZeroDivisorVariant

section RightZeroDivisorVariant

variable {R : Type*} [NonUnitalNonAssocRing R] [IsAlternative R]

private lemma associator_not_isLeftZeroDivisor_op_of_right
    (h_assoc_right : ∀ x y z : R, associator x y z ≠ 0 → ¬ IsRightZeroDivisor (associator x y z)) :
    ∀ x y z : Rᵐᵒᵖ, associator x y z ≠ 0 → ¬ IsLeftZeroDivisor (associator x y z) := by
  intro x y z hne
  rw [associator_op_eq_op_associator] at hne ⊢
  rw [MulOpposite.op_ne_zero_iff] at hne
  rw [isLeftZeroDivisor_op_iff]
  exact h_assoc_right (MulOpposite.unop x) (MulOpposite.unop y) (MulOpposite.unop z) hne

/-- In an alternative ring whose nonzero associators are not right zero divisors, no element
outside `nucleus R` is a right zero divisor. -/
theorem not_isRightZeroDivisor_of_notMem_nucleus
    (h_assoc_right : ∀ x y z : R, associator x y z ≠ 0 → ¬ IsRightZeroDivisor (associator x y z)) :
    ∀ x : R, x ∉ nucleus R → ¬ IsRightZeroDivisor x := by
  intro x hx_nuc
  rw [← isLeftZeroDivisor_op_iff]
  exact not_isLeftZeroDivisor_of_notMem_nucleus
    (associator_not_isLeftZeroDivisor_op_of_right h_assoc_right) (MulOpposite.op x)
    (fun h ↦ hx_nuc (op_mem_nucleus_iff.mp h))

/-- Right-zero-divisor refinement: in a nonassociative alternative ring `R`, if no nonzero
associator is a right zero divisor, then `R` contains no right zero divisors. -/
theorem not_isRightZeroDivisor_of_associator
    (h_nonassoc : ¬ Std.Associative (· * · : R → R → R))
    (h_assoc_right : ∀ x y z : R, associator x y z ≠ 0 → ¬ IsRightZeroDivisor (associator x y z))
    (x : R) : ¬ IsRightZeroDivisor x := by
  rw [← isLeftZeroDivisor_op_iff]
  exact not_isLeftZeroDivisor_of_associator
    (mt associative_op_iff.mp h_nonassoc)
    (associator_not_isLeftZeroDivisor_op_of_right h_assoc_right) (MulOpposite.op x)

/-- Right-zero-divisor refinement (`NoZeroDivisors` form): if `R` is a nonassociative alternative
ring whose nonzero associators are not right zero divisors, then `NoZeroDivisors R` holds. -/
theorem noZeroDivisors_of_associator_not_isRightZeroDivisor
    (h_nonassoc : ¬ Std.Associative (· * · : R → R → R))
    (h_assoc_right : ∀ x y z : R, associator x y z ≠ 0 → ¬ IsRightZeroDivisor (associator x y z)) :
    NoZeroDivisors R :=
  forall_not_isRightZeroDivisor_iff_noZeroDivisors.mp
    (not_isRightZeroDivisor_of_associator h_nonassoc h_assoc_right)

end RightZeroDivisorVariant

section MainZeroDivisorFree

variable {R : Type*} [NonUnitalNonAssocRing R] [IsAlternative R]

/-- In a nonassociative alternative ring `R` whose nonzero associators are not zero divisors,
`nucleus R ≤ assocCenter R` and hence `nucleus R = assocCenter R`. -/
theorem nucleus_le_and_eq_assocCenter_of_associator
    (h_nonassoc : ¬ Std.Associative (· * · : R → R → R))
    (h_assoc : ∀ x y z : R, associator x y z ≠ 0 → ¬ IsZeroDivisor (associator x y z)) :
    nucleus R ≤ assocCenter R ∧ nucleus R = assocCenter R := by
  have h_left : ∀ x y z : R, associator x y z ≠ 0 → ¬ IsLeftZeroDivisor (associator x y z) :=
    fun x y z h ↦ (not_isZeroDivisor_iff.mp (h_assoc x y z h)).1
  exact ⟨nucleus_le_assocCenter_of_not_isLeftZeroDivisor h_nonassoc h_left,
    nucleus_eq_assocCenter_of_not_isLeftZeroDivisor h_nonassoc h_left⟩

/-- In a nonassociative alternative ring `R` whose nonzero associators are not zero divisors,
`nucleus R = assocCenter R`. -/
theorem nucleus_eq_assocCenter_of_associator
    (h_nonassoc : ¬ Std.Associative (· * · : R → R → R))
    (h_assoc : ∀ x y z : R, associator x y z ≠ 0 → ¬ IsZeroDivisor (associator x y z)) :
    nucleus R = assocCenter R :=
  (nucleus_le_and_eq_assocCenter_of_associator h_nonassoc h_assoc).2

/-- In a nonassociative alternative ring `R` whose nonzero associators are not zero divisors,
every nonzero nuclear element `n ∈ nucleus R` is not a zero divisor. -/
theorem not_isZeroDivisor_of_mem_nucleus
    (h_nonassoc : ¬ Std.Associative (· * · : R → R → R))
    (h_assoc : ∀ x y z : R, associator x y z ≠ 0 → ¬ IsZeroDivisor (associator x y z)) :
    ∀ n ∈ nucleus R, n ≠ 0 → ¬ IsZeroDivisor n := by
  have h_left : ∀ x y z : R, associator x y z ≠ 0 → ¬ IsLeftZeroDivisor (associator x y z) :=
    fun x y z h ↦ (not_isZeroDivisor_iff.mp (h_assoc x y z h)).1
  have h_cen : nucleus R ≤ assocCenter R :=
    nucleus_le_assocCenter_of_not_isLeftZeroDivisor h_nonassoc h_left
  intro n hn hn0
  have hnl : ¬ IsLeftZeroDivisor n :=
    not_isLeftZeroDivisor_of_mem_nucleus h_nonassoc h_left n hn hn0
  refine not_isZeroDivisor_iff.mpr ⟨hnl, fun hr ↦ ?_⟩
  obtain ⟨t, ht0, htn⟩ := (isRightZeroDivisor_iff.mp hr).2
  refine hnl (isLeftZeroDivisor_iff.mpr ⟨hn0, t, ht0, ?_⟩)
  rw [(mem_assocCenter_iff.mp (h_cen hn)).2 t, htn]

/-- In an alternative ring `R` whose nonzero associators are not zero divisors, every element
`x ∉ nucleus R` is not a zero divisor (note that `x ∉ nucleus R` automatically witnesses
nonassociativity of `R`). -/
theorem not_isZeroDivisor_of_notMem_nucleus
    (h_assoc : ∀ x y z : R, associator x y z ≠ 0 → ¬ IsZeroDivisor (associator x y z)) :
    ∀ x : R, x ∉ nucleus R → ¬ IsZeroDivisor x := by
  intro x hx_nuc
  exact not_isZeroDivisor_iff.mpr
    ⟨not_isLeftZeroDivisor_of_notMem_nucleus
      (fun a b c h ↦ (not_isZeroDivisor_iff.mp (h_assoc a b c h)).1) x hx_nuc,
     not_isRightZeroDivisor_of_notMem_nucleus
      (fun a b c h ↦ (not_isZeroDivisor_iff.mp (h_assoc a b c h)).2) x hx_nuc⟩

/-- Combined three-part structure theorem for a nonassociative alternative ring `R` whose nonzero
associators are not zero divisors: `(1)` `nucleus R ≤ assocCenter R` and
`nucleus R = assocCenter R`; `(2)` no nonzero nuclear element is a zero divisor; and `(3)` no
non-nuclear element is a zero divisor. -/
theorem nucleus_eq_assocCenter_and_not_isZeroDivisor
    (h_nonassoc : ¬ Std.Associative (· * · : R → R → R))
    (h_assoc : ∀ x y z : R, associator x y z ≠ 0 → ¬ IsZeroDivisor (associator x y z)) :
    (nucleus R ≤ assocCenter R ∧ nucleus R = assocCenter R) ∧
      (∀ n ∈ nucleus R, n ≠ 0 → ¬ IsZeroDivisor n) ∧
      (∀ x : R, x ∉ nucleus R → ¬ IsZeroDivisor x) :=
  ⟨nucleus_le_and_eq_assocCenter_of_associator h_nonassoc h_assoc,
    not_isZeroDivisor_of_mem_nucleus h_nonassoc h_assoc,
    not_isZeroDivisor_of_notMem_nucleus h_assoc⟩

/-- If `R` is a nonassociative alternative ring whose nonzero associators are not zero divisors,
then `R` contains no zero divisors (`∀ x : R, ¬ IsZeroDivisor x`). -/
theorem not_isZeroDivisor_of_associator_not_isZeroDivisor
    (h_nonassoc : ¬ Std.Associative (· * · : R → R → R))
    (h_assoc : ∀ x y z : R, associator x y z ≠ 0 → ¬ IsZeroDivisor (associator x y z))
    (x : R) : ¬ IsZeroDivisor x := by
  by_cases hx_nuc : x ∈ nucleus R
  · by_cases hx0 : x = 0
    · exact hx0 ▸ not_isZeroDivisor_zero
    · exact not_isZeroDivisor_of_mem_nucleus h_nonassoc h_assoc x hx_nuc hx0
  · exact not_isZeroDivisor_of_notMem_nucleus h_assoc x hx_nuc

/-- If `R` is a nonassociative alternative ring whose nonzero associators are not zero divisors,
then `NoZeroDivisors R` holds. -/
theorem noZeroDivisors_of_associator_not_isZeroDivisor
    (h_nonassoc : ¬ Std.Associative (· * · : R → R → R))
    (h_assoc : ∀ x y z : R, associator x y z ≠ 0 → ¬ IsZeroDivisor (associator x y z)) :
    NoZeroDivisors R :=
  forall_not_isZeroDivisor_iff_noZeroDivisors.mp
    (not_isZeroDivisor_of_associator_not_isZeroDivisor h_nonassoc h_assoc)

end MainZeroDivisorFree

/-! ### Non-vacuity and hypothesis-sharpness benchmarks -/

section Benchmarks

/-- The integral Cayley–Dickson octonion ring `TauCeti.CayleyDickson ℍ[ℤ]` is a non-division,
alternative, nonassociative ring whose nonzero associators are not zero divisors, demonstrating
joint consistency of the hypotheses of the zero-divisor-free theorem on a genuine integral octonion
ring. -/
theorem cayleyDickson_quaternion_int_associator_not_isZeroDivisor :
    IsAlternative (TauCeti.CayleyDickson ℍ[ℤ]) ∧
      ¬ Std.Associative
          (· * · : TauCeti.CayleyDickson ℍ[ℤ] → TauCeti.CayleyDickson ℍ[ℤ] →
            TauCeti.CayleyDickson ℍ[ℤ]) ∧
      ∀ x y z : TauCeti.CayleyDickson ℍ[ℤ],
        associator x y z ≠ 0 → ¬ IsZeroDivisor (associator x y z) := by
  refine ⟨inferInstance, fun ⟨h⟩ ↦ ?_, fun x y z hne ↦ ?_⟩
  · have hi := congrArg (fun w : TauCeti.CayleyDickson ℍ[ℤ] ↦ w.snd.imK)
      (h ⟨⟨0, 1, 0, 0⟩, 0⟩ ⟨⟨0, 0, 1, 0⟩, 0⟩ ⟨0, 1⟩)
    norm_num at hi
  · refine not_isZeroDivisor_iff.mpr ⟨fun hl ↦ ?_, fun hr ↦ ?_⟩
    · obtain ⟨w, hw0, hw⟩ := (isLeftZeroDivisor_iff.mp hl).2
      exact (eq_zero_or_eq_zero_of_mul_eq_zero hw).elim hne hw0
    · obtain ⟨w, hw0, hw⟩ := (isRightZeroDivisor_iff.mp hr).2
      exact (eq_zero_or_eq_zero_of_mul_eq_zero hw).elim hw0 hne

/-- Contrapositive benchmark on Zorn's split octonion algebra `TauCeti.Octonion ℤ`: since
`TauCeti.Octonion ℤ` is alternative and nonassociative and contains the zero divisor
`⟨1, 0, 0, 0⟩`, it necessarily possesses a nonzero associator that is a left zero divisor. -/
theorem octonion_int_exists_associator_isLeftZeroDivisor :
    ∃ x y z : TauCeti.Octonion ℤ,
      associator x y z ≠ 0 ∧ IsLeftZeroDivisor (associator x y z) := by
  by_contra h
  push Not at h
  have hzd : IsLeftZeroDivisor (⟨1, 0, 0, 0⟩ : TauCeti.Octonion ℤ) :=
    isLeftZeroDivisor_iff.mpr ⟨fun h0 ↦ one_ne_zero (congrArg TauCeti.Octonion.a h0),
      ⟨0, 1, 0, 0⟩, fun h0 ↦ one_ne_zero (congrArg TauCeti.Octonion.b h0), by ext <;> simp⟩
  exact not_isLeftZeroDivisor_of_associator TauCeti.Octonion.not_associative h ⟨1, 0, 0, 0⟩ hzd

/-- Sharpness of the nonassociativity hypothesis: the associative product ring `ℤ × ℤ` is
alternative and vacuously satisfies
`∀ x y z, associator x y z ≠ 0 → ¬ IsZeroDivisor (associator x y z)`, yet `(1, 0)` is a zero
divisor in `ℤ × ℤ`. -/
theorem prod_int_associator_vacuous_with_isZeroDivisor :
    IsAlternative (ℤ × ℤ) ∧
      (∀ x y z : ℤ × ℤ, associator x y z ≠ 0 → ¬ IsZeroDivisor (associator x y z)) ∧
      IsZeroDivisor ((1, 0) : ℤ × ℤ) := by
  refine ⟨inferInstance, fun x y z hne ↦ ?_,
    isZeroDivisor_iff.mpr (Or.inl (isLeftZeroDivisor_iff.mpr
      ⟨by simp, (0, 1), by simp, by ext <;> simp⟩))⟩
  rw [associator_eq_zero] at hne
  exact False.elim (hne rfl)

end Benchmarks

end Papers.arxiv_2106_11100

end
