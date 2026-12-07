module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erwin Kleinfeld, Yoav Segev, "A short
   characterization of the Octonions", arXiv:2102.09800, https://arxiv.org/abs/2102.09800, DOI:
   https://doi.org/10.1080/00927872.2021.1943425. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Algebra.NonAssociative.Kleinfeld
public import Mathlib.RingTheory.SimpleRing.Defs

/-!
# Definitions and Hypotheses for *A short characterization of the Octonions*

Core definitions (Definitions 2.1), zero-divisor conventions (Remark 3.4), Section 3 Hypotheses
`(A)` and `(B)`, and Hypotheses 1.2 `(H1)`–`(H3)`, `(T1)`–`(T2)` from Erwin Kleinfeld and Yoav
Segev, *A short characterization of the Octonions* (`arXiv:2102.09800v4`).
-/

public section

namespace Papers.arxiv_2102_09800

open NonAssocRing

section Definitions

/-- The associator `(x, y, z) = (x * y) * z - x * (y * z)` in a nonassociative ring
(Definitions 2.1(1)). -/
def assoc {R : Type*} [NonUnitalNonAssocRing R] (x y z : R) : R :=
  associator x y z

/-- Definitional formula for `assoc`. -/
theorem assoc_def {R : Type*} [NonUnitalNonAssocRing R] (x y z : R) :
    assoc x y z = (x * y) * z - x * (y * z) := (rfl)

/-- Simplification of `assoc x y z` to `associator x y z`. -/
@[simp, grind =]
theorem assoc_apply {R : Type*} [NonUnitalNonAssocRing R] (x y z : R) :
    assoc x y z = associator x y z := (rfl)

/-- The additive commutator `(x, y) = x * y - y * x` in a nonassociative ring
(Definitions 2.1(2)). -/
def comm {R : Type*} [NonUnitalNonAssocRing R] (x y : R) : R :=
  x * y - y * x

/-- Definitional formula for `comm`. -/
theorem comm_def {R : Type*} [NonUnitalNonAssocRing R] (x y : R) :
    comm x y = x * y - y * x := (rfl)

/-- Simplification of `comm x y` to `x * y - y * x`. -/
@[simp, grind =]
theorem comm_apply {R : Type*} [NonUnitalNonAssocRing R] (x y : R) :
    comm x y = x * y - y * x := (rfl)

/-- A nonzero element `r` is *not a left zero divisor* if `r * y = 0 → y = 0` for all `y`
(Remark 3.4). -/
def IsNotLeftZeroDivisor {R : Type*} [NonUnitalNonAssocRing R] (r : R) : Prop :=
  r ≠ 0 ∧ ∀ y : R, r * y = 0 → y = 0

/-- Definitional characterization of `IsNotLeftZeroDivisor`. -/
theorem isNotLeftZeroDivisor_def {R : Type*} [NonUnitalNonAssocRing R] (r : R) :
    IsNotLeftZeroDivisor r ↔ r ≠ 0 ∧ ∀ y : R, r * y = 0 → y = 0 := Iff.rfl

/-- Simplification lemma for `IsNotLeftZeroDivisor`. -/
@[simp, grind =]
theorem isNotLeftZeroDivisor_iff {R : Type*} [NonUnitalNonAssocRing R] {r : R} :
    IsNotLeftZeroDivisor r ↔ r ≠ 0 ∧ ∀ y : R, r * y = 0 → y = 0 := Iff.rfl

/-- A nonzero element `r` is *not a right zero divisor* if `y * r = 0 → y = 0` for all `y`
(Remark 3.4). -/
def IsNotRightZeroDivisor {R : Type*} [NonUnitalNonAssocRing R] (r : R) : Prop :=
  r ≠ 0 ∧ ∀ y : R, y * r = 0 → y = 0

/-- Definitional characterization of `IsNotRightZeroDivisor`. -/
theorem isNotRightZeroDivisor_def {R : Type*} [NonUnitalNonAssocRing R] (r : R) :
    IsNotRightZeroDivisor r ↔ r ≠ 0 ∧ ∀ y : R, y * r = 0 → y = 0 := Iff.rfl

/-- Simplification lemma for `IsNotRightZeroDivisor`. -/
@[simp, grind =]
theorem isNotRightZeroDivisor_iff {R : Type*} [NonUnitalNonAssocRing R] {r : R} :
    IsNotRightZeroDivisor r ↔ r ≠ 0 ∧ ∀ y : R, y * r = 0 → y = 0 := Iff.rfl

/-- Following Remark 3.4 of Kleinfeld–Segev, a nonzero element `r` is *not a zero divisor* if it
is either not a left zero divisor or not a right zero divisor. -/
def IsNotZeroDivisor {R : Type*} [NonUnitalNonAssocRing R] (r : R) : Prop :=
  IsNotLeftZeroDivisor r ∨ IsNotRightZeroDivisor r

/-- Definitional characterization of `IsNotZeroDivisor`. -/
theorem isNotZeroDivisor_def {R : Type*} [NonUnitalNonAssocRing R] (r : R) :
    IsNotZeroDivisor r ↔ IsNotLeftZeroDivisor r ∨ IsNotRightZeroDivisor r := Iff.rfl

/-- Simplification lemma for `IsNotZeroDivisor`. -/
@[simp, grind =]
theorem isNotZeroDivisor_iff {R : Type*} [NonUnitalNonAssocRing R] {r : R} :
    IsNotZeroDivisor r ↔ IsNotLeftZeroDivisor r ∨ IsNotRightZeroDivisor r := Iff.rfl

/-- Any element satisfying `IsNotZeroDivisor r` is nonzero. -/
theorem IsNotZeroDivisor.ne_zero {R : Type*} [NonUnitalNonAssocRing R] {r : R}
    (hr : IsNotZeroDivisor r) : r ≠ 0 :=
  hr.elim And.left And.left

/-- Any element satisfying `IsNotZeroDivisor r` has `r * r ≠ 0` (Remark 3.4). -/
theorem IsNotZeroDivisor.mul_self_ne_zero {R : Type*} [NonUnitalNonAssocRing R] {r : R}
    (hr : IsNotZeroDivisor r) : r * r ≠ 0 :=
  fun hsq ↦ hr.elim (fun hl ↦ hl.1 (hl.2 r hsq)) (fun hr' ↦ hr'.1 (hr'.2 r hsq))

/-- The commutative center `Z = {z ∈ R | (z, R) = 0}` of a nonassociative ring
(Definitions 2.1(6)). -/
def commCenterSet (R : Type*) [NonUnitalNonAssocRing R] : Set R :=
  {z : R | ∀ x : R, comm z x = 0}

/-- Definitional characterization of `commCenterSet`. -/
theorem commCenterSet_def (R : Type*) [NonUnitalNonAssocRing R] :
    commCenterSet R = {z : R | ∀ x : R, comm z x = 0} := (rfl)

/-- Simplification lemma for membership in `commCenterSet R`. -/
@[simp, grind =]
theorem mem_commCenterSet_iff {R : Type*} [NonUnitalNonAssocRing R] {z : R} :
    z ∈ commCenterSet R ↔ ∀ x : R, comm z x = 0 := Iff.rfl

end Definitions

section Hypotheses

/-- **Hypothesis `(A)`** (Theorem 1.1(1) and Section 3): every nonzero commutator in `R` is not a
zero divisor in `R`. -/
def HypA (R : Type*) [NonUnitalNonAssocRing R] : Prop :=
  ∀ a b : R, comm a b ≠ 0 → IsNotZeroDivisor (comm a b)

/-- Definitional characterization of `HypA`. -/
theorem hypA_def (R : Type*) [NonUnitalNonAssocRing R] :
    HypA R ↔ ∀ a b : R, comm a b ≠ 0 → IsNotZeroDivisor (comm a b) := Iff.rfl

/-- Simplification lemma for `HypA`. -/
@[simp, grind =]
theorem hypA_iff {R : Type*} [NonUnitalNonAssocRing R] :
    HypA R ↔ ∀ a b : R, comm a b ≠ 0 → IsNotZeroDivisor (comm a b) := Iff.rfl

/-- **Hypothesis `(B)`** (Theorem 1.1(2) and Section 3): for all `x ∈ R` and `y, z` in the
commutative center `commCenterSet R`, `(x * y) * z = x * (y * z)`. -/
def HypB (R : Type*) [NonUnitalNonAssocRing R] : Prop :=
  ∀ x : R, ∀ y z : commCenterSet R, (x * y) * z = x * (y * z)

/-- Definitional characterization of `HypB`. -/
theorem hypB_def (R : Type*) [NonUnitalNonAssocRing R] :
    HypB R ↔ ∀ x : R, ∀ y z : commCenterSet R, (x * y) * z = x * (y * z) := Iff.rfl

/-- Simplification lemma for `HypB`. -/
@[simp, grind =]
theorem hypB_iff {R : Type*} [NonUnitalNonAssocRing R] :
    HypB R ↔ ∀ x : R, ∀ y z : commCenterSet R, (x * y) * z = x * (y * z) := Iff.rfl

/-- **Hypothesis `(H1)`** (Hypotheses 1.2(H1)): identical to Hypothesis `(A)`. -/
def HypH1 (R : Type*) [NonUnitalNonAssocRing R] : Prop :=
  HypA R

/-- Definitional characterization of `HypH1`. -/
theorem hypH1_def (R : Type*) [NonUnitalNonAssocRing R] : HypH1 R ↔ HypA R := Iff.rfl

/-- Simplification lemma for `HypH1`. -/
@[simp, grind =]
theorem hypH1_iff {R : Type*} [NonUnitalNonAssocRing R] : HypH1 R ↔ HypA R := Iff.rfl

/-- **Hypothesis `(H2)`** (Hypotheses 1.2(H2)): no nonzero commutator of `R` is nilpotent, and
nonzero elements of `NonAssocRing.nucleus R` are not zero divisors in `R`. -/
def HypH2 (R : Type*) [NonUnitalNonAssocRing R] : Prop :=
  (∀ a b : R, comm a b ≠ 0 → ∀ n : ℕ, rightMulPow (comm a b) n ≠ 0) ∧
    (∀ n ∈ NonAssocRing.nucleus R, n ≠ 0 → IsNotZeroDivisor n)

/-- Definitional characterization of `HypH2`. -/
theorem hypH2_def (R : Type*) [NonUnitalNonAssocRing R] :
    HypH2 R ↔
      (∀ a b : R, comm a b ≠ 0 → ∀ n : ℕ, rightMulPow (comm a b) n ≠ 0) ∧
        (∀ n ∈ NonAssocRing.nucleus R, n ≠ 0 → IsNotZeroDivisor n) := Iff.rfl

/-- Simplification lemma for `HypH2`. -/
@[simp, grind =]
theorem hypH2_iff {R : Type*} [NonUnitalNonAssocRing R] :
    HypH2 R ↔
      (∀ a b : R, comm a b ≠ 0 → ∀ n : ℕ, rightMulPow (comm a b) n ≠ 0) ∧
        (∀ n ∈ NonAssocRing.nucleus R, n ≠ 0 → IsNotZeroDivisor n) := Iff.rfl

/-- **Hypothesis `(H3)`** (Hypotheses 1.2(H3)): no nonzero commutator of `R` is nilpotent, `R` has
a two-sided identity, and `NonAssocRing.nucleus R` is a simple ring. -/
def HypH3 (R : Type*) [NonUnitalNonAssocRing R] : Prop :=
  (∀ a b : R, comm a b ≠ 0 → ∀ n : ℕ, rightMulPow (comm a b) n ≠ 0) ∧
    (∃ e : R, (∀ x : R, e * x = x) ∧ (∀ x : R, x * e = x)) ∧
    IsSimpleRing (NonAssocRing.nucleus R)

/-- Definitional characterization of `HypH3`. -/
theorem hypH3_def (R : Type*) [NonUnitalNonAssocRing R] :
    HypH3 R ↔
      (∀ a b : R, comm a b ≠ 0 → ∀ n : ℕ, rightMulPow (comm a b) n ≠ 0) ∧
        (∃ e : R, (∀ x : R, e * x = x) ∧ (∀ x : R, x * e = x)) ∧
        IsSimpleRing (NonAssocRing.nucleus R) := Iff.rfl

/-- Simplification lemma for `HypH3`. -/
@[simp, grind =]
theorem hypH3_iff {R : Type*} [NonUnitalNonAssocRing R] :
    HypH3 R ↔
      (∀ a b : R, comm a b ≠ 0 → ∀ n : ℕ, rightMulPow (comm a b) n ≠ 0) ∧
        (∃ e : R, (∀ x : R, e * x = x) ∧ (∀ x : R, x * e = x)) ∧
        IsSimpleRing (NonAssocRing.nucleus R) := Iff.rfl

/-- Unital-typeclass form of **Hypothesis `(H3)`** when `[NonAssocRing R]` is already given. -/
def HypH3Unital (R : Type*) [NonAssocRing R] : Prop :=
  (∀ a b : R, comm a b ≠ 0 → ∀ n : ℕ, rightMulPow (comm a b) n ≠ 0) ∧
    IsSimpleRing (NonAssocRing.nucleus R)

/-- Definitional characterization of `HypH3Unital`. -/
theorem hypH3Unital_def (R : Type*) [NonAssocRing R] :
    HypH3Unital R ↔
      (∀ a b : R, comm a b ≠ 0 → ∀ n : ℕ, rightMulPow (comm a b) n ≠ 0) ∧
        IsSimpleRing (NonAssocRing.nucleus R) := Iff.rfl

/-- Simplification lemma for `HypH3Unital`. -/
@[simp, grind =]
theorem hypH3Unital_iff {R : Type*} [NonAssocRing R] :
    HypH3Unital R ↔
      (∀ a b : R, comm a b ≠ 0 → ∀ n : ℕ, rightMulPow (comm a b) n ≠ 0) ∧
        IsSimpleRing (NonAssocRing.nucleus R) := Iff.rfl

/-- **Hypothesis `(T1)`** (Hypotheses 1.2(T1)): `(R, +)` has no `3`-torsion. -/
def HypT1 (R : Type*) [NonUnitalNonAssocRing R] : Prop :=
  ∀ x : R, (3 : ℕ) • x = 0 → x = 0

/-- Definitional characterization of `HypT1`. -/
theorem hypT1_def (R : Type*) [NonUnitalNonAssocRing R] :
    HypT1 R ↔ ∀ x : R, (3 : ℕ) • x = 0 → x = 0 := Iff.rfl

/-- Simplification lemma for `HypT1`. -/
@[simp, grind =]
theorem hypT1_iff {R : Type*} [NonUnitalNonAssocRing R] :
    HypT1 R ↔ ∀ x : R, (3 : ℕ) • x = 0 → x = 0 := Iff.rfl

/-- **Hypothesis `(T2)`** (Hypotheses 1.2(T2)): every commutative non-unital subring of `R` is
associative, and `(R, +)` has no `2`-torsion. -/
def HypT2 (R : Type*) [NonUnitalNonAssocRing R] : Prop :=
  (∀ S : NonUnitalSubring R, (∀ a b : S, a * b = b * a) → Std.Associative (· * · : S → S → S)) ∧
    (∀ x : R, (2 : ℕ) • x = 0 → x = 0)

/-- Definitional characterization of `HypT2`. -/
theorem hypT2_def (R : Type*) [NonUnitalNonAssocRing R] :
    HypT2 R ↔
      (∀ S : NonUnitalSubring R, (∀ a b : S, a * b = b * a) →
        Std.Associative (· * · : S → S → S)) ∧
      (∀ x : R, (2 : ℕ) • x = 0 → x = 0) := Iff.rfl

/-- Simplification lemma for `HypT2`. -/
@[simp, grind =]
theorem hypT2_iff {R : Type*} [NonUnitalNonAssocRing R] :
    HypT2 R ↔
      (∀ S : NonUnitalSubring R, (∀ a b : S, a * b = b * a) →
        Std.Associative (· * · : S → S → S)) ∧
      (∀ x : R, (2 : ℕ) • x = 0 → x = 0) := Iff.rfl

end Hypotheses

end Papers.arxiv_2102_09800

end
