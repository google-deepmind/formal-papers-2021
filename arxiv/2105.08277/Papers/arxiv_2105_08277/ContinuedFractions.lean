module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takao Komatsu, "Asymmetric Circular Graph
   with Hosoya Index and Negative Continued Fractions", arXiv:2105.08277,
   https://arxiv.org/abs/2105.08277. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Algebra.ContinuedFractions.ContinuantsRecurrence
public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Generalized and Negative Continued Fractions

Formalization of the generalized continued fraction continuant recurrences, unreduced fraction
arithmetic, constant-coefficient negative continued fractions, positive continued fraction
conversions, and Binet-type characteristic-root closed forms used by Komatsu (`arXiv:2105.08277v2`).

## Main declarations

- `Papers.arxiv_2105_08277.continuantNum`, `Papers.arxiv_2105_08277.continuantDen`:
  three-term numerator and denominator continuant recurrences for generalized continued fractions.
- `Papers.arxiv_2105_08277.genContFractOfSeq`:
  embedding into Mathlib's `GenContFract` together with `continuantNum_eq_genContFract_nums`,
  `continuantDen_eq_genContFract_dens`, and `genContFractOfSeq_convs_eq`.
- `Papers.arxiv_2105_08277.unreducedAdd`, `Papers.arxiv_2105_08277.unreducedSub`,
  `Papers.arxiv_2105_08277.evalGenCFPair`, `Papers.arxiv_2105_08277.evalNegCFPair`:
  unreduced numerator-denominator evaluation of finite generalized and negative continued
  fractions.
- `Papers.arxiv_2105_08277.lucasRecSeq`, `Papers.arxiv_2105_08277.evalNegCFConst`,
  `Papers.arxiv_2105_08277.remark2PosDenSeq`, `Papers.arxiv_2105_08277.remark2PosNumSeq`:
  constant-coefficient negative continued fraction evaluation and positive generalized continued
  fraction conversion.
- `Papers.arxiv_2105_08277.charRootPos`, `Papers.arxiv_2105_08277.charRootNeg`,
  `Papers.arxiv_2105_08277.lucasRecSeq_eq_binet`:
  Binet-type closed form for the three-term linear recurrence `u_{n+2} = M u_{n+1} - r s u_n`.

## Source correspondence

- Generalized continued fraction continuants (``, ``, lines 132–151 of
  `main.tex`).
- Unreduced fraction arithmetic and Remark (1) examples (lines 333–343).
- Constant-coefficient negative continued fraction, benzene example, and Remark (2) conversion to
  a positive generalized continued fraction (``, lines 319–361).
- Characteristic roots and Binet closed form (lines 325–328, 427–431).

## Formalization Notes

None for the continued-fraction identities formalized in this module.
-/

@[expose] public section

namespace Papers.arxiv_2105_08277

/-! ### Generalized Continued Fraction Continuants -/

section Continuants

variable {K : Type*} [Semiring K]

/-- Numerator continuant `p_n` of the generalized continued fraction
`a 0 + b 1 / (a 1 + b 2 / (a 2 + ... + b n / a n))`, defined by
`p 0 = a 0`, `p 1 = a 0 * a 1 + b 1`, and `p (n + 2) = a (n + 2) * p (n + 1) + b (n + 2) * p n`. -/
def continuantNum (a b : ℕ → K) : ℕ → K
  | 0 => a 0
  | 1 => a 0 * a 1 + b 1
  | n + 2 => a (n + 2) * continuantNum a b (n + 1) + b (n + 2) * continuantNum a b n

/-- Denominator continuant `q_n` of the generalized continued fraction
`a 0 + b 1 / (a 1 + b 2 / (a 2 + ... + b n / a n))`, defined by
`q 0 = 1`, `q 1 = a 1`, and `q (n + 2) = a (n + 2) * q (n + 1) + b (n + 2) * q n`. -/
def continuantDen (a b : ℕ → K) : ℕ → K
  | 0 => 1
  | 1 => a 1
  | n + 2 => a (n + 2) * continuantDen a b (n + 1) + b (n + 2) * continuantDen a b n

@[simp]
theorem continuantNum_zero (a b : ℕ → K) : continuantNum a b 0 = a 0 := rfl

@[simp]
theorem continuantNum_one (a b : ℕ → K) : continuantNum a b 1 = a 0 * a 1 + b 1 := rfl

@[simp]
theorem continuantNum_succ_succ (a b : ℕ → K) (n : ℕ) :
    continuantNum a b (n + 2) =
      a (n + 2) * continuantNum a b (n + 1) + b (n + 2) * continuantNum a b n := rfl

@[simp]
theorem continuantDen_zero (a b : ℕ → K) : continuantDen a b 0 = 1 := rfl

@[simp]
theorem continuantDen_one (a b : ℕ → K) : continuantDen a b 1 = a 1 := rfl

@[simp]
theorem continuantDen_succ_succ (a b : ℕ → K) (n : ℕ) :
    continuantDen a b (n + 2) =
      a (n + 2) * continuantDen a b (n + 1) + b (n + 2) * continuantDen a b n := rfl

/-- The `n`-th numerator continuant depends only on `a k` (`0 ≤ k ≤ n`) and
`b k` (`1 ≤ k ≤ n`). -/
theorem continuantNum_congr {a₁ a₂ b₁ b₂ : ℕ → K} {n : ℕ}
    (ha : ∀ k ≤ n, a₁ k = a₂ k) (hb : ∀ k, 1 ≤ k → k ≤ n → b₁ k = b₂ k) :
    continuantNum a₁ b₁ n = continuantNum a₂ b₂ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | m
    · exact ha 0 (Nat.zero_le 0)
    · rw [continuantNum_one, continuantNum_one, ha 0 (Nat.zero_le 1), ha 1 le_rfl,
        hb 1 le_rfl le_rfl]
    · simp only [continuantNum_succ_succ]
      rw [ha (m + 2) le_rfl, hb (m + 2) (by omega) le_rfl,
        ih (m + 1) (by omega) (fun k hk ↦ ha k (by omega)) (fun k h1 hk ↦ hb k h1 (by omega)),
        ih m (by omega) (fun k hk ↦ ha k (by omega)) (fun k h1 hk ↦ hb k h1 (by omega))]

/-- The `n`-th denominator continuant depends only on `a k` (`1 ≤ k ≤ n`) and
`b k` (`1 ≤ k ≤ n`). -/
theorem continuantDen_congr {a₁ a₂ b₁ b₂ : ℕ → K} {n : ℕ}
    (ha : ∀ k, 1 ≤ k → k ≤ n → a₁ k = a₂ k) (hb : ∀ k, 1 ≤ k → k ≤ n → b₁ k = b₂ k) :
    continuantDen a₁ b₁ n = continuantDen a₂ b₂ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | m
    · rfl
    · exact ha 1 le_rfl le_rfl
    · simp only [continuantDen_succ_succ]
      rw [ha (m + 2) (by omega) le_rfl, hb (m + 2) (by omega) le_rfl,
        ih (m + 1) (by omega) (fun k h1 hk ↦ ha k h1 (by omega))
          (fun k h1 hk ↦ hb k h1 (by omega)),
        ih m (by omega) (fun k h1 hk ↦ ha k h1 (by omega)) (fun k h1 hk ↦ hb k h1 (by omega))]

end Continuants

section CommContinuants

variable {K : Type*} [CommSemiring K]

private theorem continuant_shift_pair (a b : ℕ → K) (n : ℕ) :
    continuantNum a b (n + 1) =
        a 0 * continuantNum (fun k ↦ a (k + 1)) (fun k ↦ b (k + 1)) n +
          b 1 * continuantDen (fun k ↦ a (k + 1)) (fun k ↦ b (k + 1)) n ∧
      continuantDen a b (n + 1) =
        continuantNum (fun k ↦ a (k + 1)) (fun k ↦ b (k + 1)) n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | m
    · simp
    · constructor
      · change a 2 * continuantNum a b 1 + b 2 * continuantNum a b 0 =
          a 0 * (a 1 * a 2 + b 2) + b 1 * a 2
        rw [continuantNum_one, continuantNum_zero]
        ring
      · change a 2 * continuantDen a b 1 + b 2 * continuantDen a b 0 = a 1 * a 2 + b 2
        rw [continuantDen_one, continuantDen_zero]
        ring
    · obtain ⟨ih1_num, ih1_den⟩ := ih (m + 1) (by omega)
      obtain ⟨ih0_num, ih0_den⟩ := ih m (by omega)
      constructor
      · calc
          continuantNum a b (m + 3)
              = a (m + 3) * continuantNum a b (m + 2) + b (m + 3) * continuantNum a b (m + 1) :=
            rfl
          _ = a (m + 3) * (a 0 * continuantNum (fun k ↦ a (k + 1)) (fun k ↦ b (k + 1)) (m + 1) +
                b 1 * continuantDen (fun k ↦ a (k + 1)) (fun k ↦ b (k + 1)) (m + 1)) +
              b (m + 3) * (a 0 * continuantNum (fun k ↦ a (k + 1)) (fun k ↦ b (k + 1)) m +
                b 1 * continuantDen (fun k ↦ a (k + 1)) (fun k ↦ b (k + 1)) m) := by
            rw [ih1_num, ih0_num]
          _ = a 0 * continuantNum (fun k ↦ a (k + 1)) (fun k ↦ b (k + 1)) (m + 2) +
                b 1 * continuantDen (fun k ↦ a (k + 1)) (fun k ↦ b (k + 1)) (m + 2) := by
            simp only [continuantNum_succ_succ, continuantDen_succ_succ]
            ring
      · calc
          continuantDen a b (m + 3)
              = a (m + 3) * continuantDen a b (m + 2) + b (m + 3) * continuantDen a b (m + 1) :=
            rfl
          _ = a (m + 3) * continuantNum (fun k ↦ a (k + 1)) (fun k ↦ b (k + 1)) (m + 1) +
              b (m + 3) * continuantNum (fun k ↦ a (k + 1)) (fun k ↦ b (k + 1)) m := by
            rw [ih1_den, ih0_den]
          _ = continuantNum (fun k ↦ a (k + 1)) (fun k ↦ b (k + 1)) (m + 2) := rfl

/-- Shifting a generalized continued fraction by one step relates `continuantNum a b (n + 1)` to
the continuants of the shifted sequences `a (k + 1)` and `b (k + 1)`. -/
theorem continuantNum_succ_eq_shift (a b : ℕ → K) (n : ℕ) :
    continuantNum a b (n + 1) =
      a 0 * continuantNum (fun k ↦ a (k + 1)) (fun k ↦ b (k + 1)) n +
        b 1 * continuantDen (fun k ↦ a (k + 1)) (fun k ↦ b (k + 1)) n :=
  (continuant_shift_pair a b n).1

/-- Shifting a generalized continued fraction by one step identifies `continuantDen a b (n + 1)`
with `continuantNum` of the shifted sequences `a (k + 1)` and `b (k + 1)`. -/
theorem continuantDen_succ_eq_shift (a b : ℕ → K) (n : ℕ) :
    continuantDen a b (n + 1) =
      continuantNum (fun k ↦ a (k + 1)) (fun k ↦ b (k + 1)) n :=
  (continuant_shift_pair a b n).2

end CommContinuants

section GenContFractBridge

/-- Embed two sequences `(a, b)` representing `a 0 + b 1 / (a 1 + b 2 / (a 2 + ...))` into
Mathlib's `GenContFract K`, where partial numerator `k` is `b (k + 1)` and partial denominator
`k` is `a (k + 1)`. -/
def genContFractOfSeq {K : Type*} (a b : ℕ → K) : GenContFract K where
  h := a 0
  s := ⟨fun k ↦ some ⟨b (k + 1), a (k + 1)⟩, fun h ↦ by cases h⟩

@[simp]
theorem genContFractOfSeq_h {K : Type*} (a b : ℕ → K) :
    (genContFractOfSeq a b).h = a 0 := rfl

@[simp]
theorem genContFractOfSeq_s_get? {K : Type*} (a b : ℕ → K) (k : ℕ) :
    (genContFractOfSeq a b).s.get? k = some ⟨b (k + 1), a (k + 1)⟩ := rfl

/-- Over any division ring, `continuantDen a b n` coincides with the `n`-th denominator
`(genContFractOfSeq a b).dens n` of Mathlib's `GenContFract`. -/
theorem continuantDen_eq_genContFract_dens {K : Type*} [DivisionRing K]
    (a b : ℕ → K) (n : ℕ) :
    continuantDen a b n = (genContFractOfSeq a b).dens n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | m
    · simp
    · rw [continuantDen_one,
        GenContFract.first_den_eq (genContFractOfSeq_s_get? a b 0)]
    · rw [continuantDen_succ_succ,
        GenContFract.dens_recurrence (genContFractOfSeq_s_get? a b (m + 1))
          (ih m (by omega)).symm (ih (m + 1) (by omega)).symm]

/-- Over any field, `continuantNum a b n` coincides with the `n`-th numerator
`(genContFractOfSeq a b).nums n` of Mathlib's `GenContFract`. -/
theorem continuantNum_eq_genContFract_nums {K : Type*} [Field K]
    (a b : ℕ → K) (n : ℕ) :
    continuantNum a b n = (genContFractOfSeq a b).nums n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | m
    · simp
    · rw [continuantNum_one,
        GenContFract.first_num_eq (genContFractOfSeq_s_get? a b 0),
        genContFractOfSeq_h, mul_comm]
    · rw [continuantNum_succ_succ,
        GenContFract.nums_recurrence (genContFractOfSeq_s_get? a b (m + 1))
          (ih m (by omega)).symm (ih (m + 1) (by omega)).symm]

/-- Over any field, the `n`-th convergent `(genContFractOfSeq a b).convs n` equals the quotient
`continuantNum a b n / continuantDen a b n`. -/
theorem genContFractOfSeq_convs_eq {K : Type*} [Field K] (a b : ℕ → K) (n : ℕ) :
    (genContFractOfSeq a b).convs n = continuantNum a b n / continuantDen a b n := by
  rw [GenContFract.conv_eq_num_div_den, continuantNum_eq_genContFract_nums,
    continuantDen_eq_genContFract_dens]

end GenContFractBridge

/-! ### Unreduced Fraction Arithmetic and Continued Fraction Evaluation -/

section UnreducedArithmetic

/-- Unreduced fraction addition `(a, b) + (c, d) = (a * d + b * c, b * d)` without canceling
common factors. -/
def unreducedAdd {K : Type*} [Add K] [Mul K] (x y : K × K) : K × K :=
  (x.1 * y.2 + x.2 * y.1, x.2 * y.2)

/-- Unreduced fraction subtraction `(a, b) - (c, d) = (a * d - b * c, b * d)` without canceling
common factors. -/
def unreducedSub {K : Type*} [Sub K] [Mul K] (x y : K × K) : K × K :=
  (x.1 * y.2 - x.2 * y.1, x.2 * y.2)

@[simp]
theorem unreducedAdd_fst {K : Type*} [Add K] [Mul K] (x y : K × K) :
    (unreducedAdd x y).1 = x.1 * y.2 + x.2 * y.1 := rfl

@[simp]
theorem unreducedAdd_snd {K : Type*} [Add K] [Mul K] (x y : K × K) :
    (unreducedAdd x y).2 = x.2 * y.2 := rfl

@[simp]
theorem unreducedSub_fst {K : Type*} [Sub K] [Mul K] (x y : K × K) :
    (unreducedSub x y).1 = x.1 * y.2 - x.2 * y.1 := rfl

@[simp]
theorem unreducedSub_snd {K : Type*} [Sub K] [Mul K] (x y : K × K) :
    (unreducedSub x y).2 = x.2 * y.2 := rfl

/-- First numerical illustration of unreduced fraction addition: `(2, 3) + (3, 3) = (15, 9)`. -/
theorem unreducedAdd_remark_ex1 : unreducedAdd (2, 3) (3, 3) = (15, 9) := rfl

/-- Second numerical illustration of unreduced fraction addition: `(3, 4) + (5, 6) = (38, 24)`. -/
theorem unreducedAdd_remark_ex2 : unreducedAdd (3, 4) (5, 6) = (38, 24) := rfl

/-- Bottom-up unreduced evaluation of the finite generalized continued fraction
`a 0 + b 1 / (a 1 + ... + b n / a n)` as a numerator-denominator pair. -/
def evalGenCFPair {K : Type*} [Semiring K] (a b : ℕ → K) : ℕ → K × K
  | 0 => (a 0, 1)
  | n + 1 =>
    let tail := evalGenCFPair (fun k ↦ a (k + 1)) (fun k ↦ b (k + 1)) n
    unreducedAdd (a 0, 1) (b 1 * tail.2, tail.1)

@[simp]
theorem evalGenCFPair_zero {K : Type*} [Semiring K] (a b : ℕ → K) :
    evalGenCFPair a b 0 = (a 0, 1) := rfl

@[simp]
theorem evalGenCFPair_succ {K : Type*} [Semiring K] (a b : ℕ → K) (n : ℕ) :
    evalGenCFPair a b (n + 1) =
      let tail := evalGenCFPair (fun k ↦ a (k + 1)) (fun k ↦ b (k + 1)) n
      unreducedAdd (a 0, 1) (b 1 * tail.2, tail.1) := rfl

/-- Adding `c` to the head term `a 0` shifts the unreduced pair of a finite generalized continued
fraction by `unreducedAdd (c, 1)`. -/
theorem evalGenCFPair_add_head {K : Type*} [Semiring K] (a b : ℕ → K) (c : K) (n : ℕ) :
    evalGenCFPair (fun k ↦ if k = 0 then a 0 + c else a k) b n =
      unreducedAdd (c, 1) (evalGenCFPair a b n) := by
  cases n with
  | zero =>
    ext <;> simp [add_comm]
  | succ m =>
    ext <;> simp [add_mul, add_assoc, add_left_comm]

/-- Over any commutative semiring, bottom-up unreduced evaluation `evalGenCFPair a b n` yields
precisely the continuant pair `(continuantNum a b n, continuantDen a b n)`. -/
theorem evalGenCFPair_eq_continuant {K : Type*} [CommSemiring K] (a b : ℕ → K) (n : ℕ) :
    evalGenCFPair a b n = (continuantNum a b n, continuantDen a b n) := by
  induction n generalizing a b with
  | zero => rfl
  | succ m ih =>
    have ih' := ih (fun k ↦ a (k + 1)) (fun k ↦ b (k + 1))
    ext
    · simp only [evalGenCFPair_succ, ih', unreducedAdd_fst, one_mul,
        continuantNum_succ_eq_shift]
    · simp only [evalGenCFPair_succ, ih', unreducedAdd_snd, one_mul,
        continuantDen_succ_eq_shift]

/-- Numerator continuant `p_n` of the negative continued fraction
`a 0 - b 1 / (a 1 - b 2 / (a 2 - ... - b n / a n))`, defined by
`p 0 = a 0`, `p 1 = a 0 * a 1 - b 1`, and `p (n + 2) = a (n + 2) * p (n + 1) - b (n + 2) * p n`. -/
def negContinuantNum {K : Type*} [Ring K] (a b : ℕ → K) : ℕ → K
  | 0 => a 0
  | 1 => a 0 * a 1 - b 1
  | n + 2 => a (n + 2) * negContinuantNum a b (n + 1) - b (n + 2) * negContinuantNum a b n

/-- Denominator continuant `q_n` of the negative continued fraction
`a 0 - b 1 / (a 1 - b 2 / (a 2 - ... - b n / a n))`, defined by
`q 0 = 1`, `q 1 = a 1`, and `q (n + 2) = a (n + 2) * q (n + 1) - b (n + 2) * q n`. -/
def negContinuantDen {K : Type*} [Ring K] (a b : ℕ → K) : ℕ → K
  | 0 => 1
  | 1 => a 1
  | n + 2 => a (n + 2) * negContinuantDen a b (n + 1) - b (n + 2) * negContinuantDen a b n

@[simp]
theorem negContinuantNum_zero {K : Type*} [Ring K] (a b : ℕ → K) :
    negContinuantNum a b 0 = a 0 := rfl

@[simp]
theorem negContinuantNum_one {K : Type*} [Ring K] (a b : ℕ → K) :
    negContinuantNum a b 1 = a 0 * a 1 - b 1 := rfl

@[simp]
theorem negContinuantNum_succ_succ {K : Type*} [Ring K] (a b : ℕ → K) (n : ℕ) :
    negContinuantNum a b (n + 2) =
      a (n + 2) * negContinuantNum a b (n + 1) - b (n + 2) * negContinuantNum a b n := rfl

@[simp]
theorem negContinuantDen_zero {K : Type*} [Ring K] (a b : ℕ → K) :
    negContinuantDen a b 0 = 1 := rfl

@[simp]
theorem negContinuantDen_one {K : Type*} [Ring K] (a b : ℕ → K) :
    negContinuantDen a b 1 = a 1 := rfl

@[simp]
theorem negContinuantDen_succ_succ {K : Type*} [Ring K] (a b : ℕ → K) (n : ℕ) :
    negContinuantDen a b (n + 2) =
      a (n + 2) * negContinuantDen a b (n + 1) - b (n + 2) * negContinuantDen a b n := rfl

/-- Negative continued fraction numerator continuants equal generalized continued fraction
numerator continuants with negated partial numerators. -/
theorem negContinuantNum_eq_continuantNum_neg {K : Type*} [Ring K] (a b : ℕ → K) (n : ℕ) :
    negContinuantNum a b n = continuantNum a (fun k ↦ -b k) n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | m
    · rfl
    · simp [sub_eq_add_neg]
    · simp only [negContinuantNum_succ_succ, continuantNum_succ_succ,
        ih (m + 1) (by omega), ih m (by omega), neg_mul, sub_eq_add_neg]

/-- Negative continued fraction denominator continuants equal generalized continued fraction
denominator continuants with negated partial numerators. -/
theorem negContinuantDen_eq_continuantDen_neg {K : Type*} [Ring K] (a b : ℕ → K) (n : ℕ) :
    negContinuantDen a b n = continuantDen a (fun k ↦ -b k) n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | m
    · rfl
    · rfl
    · simp only [negContinuantDen_succ_succ, continuantDen_succ_succ,
        ih (m + 1) (by omega), ih m (by omega), neg_mul, sub_eq_add_neg]

/-- Bottom-up unreduced evaluation of the finite negative continued fraction
`a 0 - b 1 / (a 1 - b 2 / (a 2 - ... - b n / a n))` as a numerator-denominator pair. -/
def evalNegCFPair {K : Type*} [Ring K] (a b : ℕ → K) : ℕ → K × K
  | 0 => (a 0, 1)
  | n + 1 =>
    let tail := evalNegCFPair (fun k ↦ a (k + 1)) (fun k ↦ b (k + 1)) n
    unreducedSub (a 0, 1) (b 1 * tail.2, tail.1)

@[simp]
theorem evalNegCFPair_zero {K : Type*} [Ring K] (a b : ℕ → K) :
    evalNegCFPair a b 0 = (a 0, 1) := rfl

@[simp]
theorem evalNegCFPair_succ {K : Type*} [Ring K] (a b : ℕ → K) (n : ℕ) :
    evalNegCFPair a b (n + 1) =
      let tail := evalNegCFPair (fun k ↦ a (k + 1)) (fun k ↦ b (k + 1)) n
      unreducedSub (a 0, 1) (b 1 * tail.2, tail.1) := rfl

/-- Unreduced evaluation of a finite negative continued fraction equals `evalGenCFPair` with
negated partial numerators. -/
theorem evalNegCFPair_eq_evalGenCFPair_neg {K : Type*} [Ring K] (a b : ℕ → K) (n : ℕ) :
    evalNegCFPair a b n = evalGenCFPair a (fun k ↦ -b k) n := by
  induction n generalizing a b with
  | zero => rfl
  | succ m ih =>
    have ih' := ih (fun k ↦ a (k + 1)) (fun k ↦ b (k + 1))
    ext <;> simp [ih', sub_eq_add_neg]

/-- Over any commutative ring, unreduced evaluation `evalNegCFPair a b n` yields
`(negContinuantNum a b n, negContinuantDen a b n)`. -/
theorem evalNegCFPair_eq_negContinuant {K : Type*} [CommRing K] (a b : ℕ → K) (n : ℕ) :
    evalNegCFPair a b n = (negContinuantNum a b n, negContinuantDen a b n) := by
  rw [evalNegCFPair_eq_evalGenCFPair_neg, evalGenCFPair_eq_continuant,
    negContinuantNum_eq_continuantNum_neg, negContinuantDen_eq_continuantDen_neg]

/-- Three-term recurrence `p_{n+2} = a (n + 2) * p_{n+1} - b (n + 2) * p_n` for the unreduced
numerator `(evalNegCFPair a b n).1`. -/
theorem evalNegCFPair_fst_recurrence {K : Type*} [CommRing K] (a b : ℕ → K) (n : ℕ) :
    (evalNegCFPair a b (n + 2)).1 =
      a (n + 2) * (evalNegCFPair a b (n + 1)).1 - b (n + 2) * (evalNegCFPair a b n).1 := by
  rw [evalNegCFPair_eq_negContinuant, evalNegCFPair_eq_negContinuant,
    evalNegCFPair_eq_negContinuant]
  exact negContinuantNum_succ_succ a b n

/-- Three-term recurrence `q_{n+2} = a (n + 2) * q_{n+1} - b (n + 2) * q_n` for the unreduced
denominator `(evalNegCFPair a b n).2`. -/
theorem evalNegCFPair_snd_recurrence {K : Type*} [CommRing K] (a b : ℕ → K) (n : ℕ) :
    (evalNegCFPair a b (n + 2)).2 =
      a (n + 2) * (evalNegCFPair a b (n + 1)).2 - b (n + 2) * (evalNegCFPair a b n).2 := by
  rw [evalNegCFPair_eq_negContinuant, evalNegCFPair_eq_negContinuant,
    evalNegCFPair_eq_negContinuant]
  exact negContinuantDen_succ_succ a b n

end UnreducedArithmetic

/-! ### Constant-Coefficient Negative CF and Positive CF Conversion -/

section ConstantNegativeCF

/-- Linear recurrence `u 0 = 2`, `u 1 = M`, `u (n + 2) = M * u (n + 1) - rs * u n` governing
the Hosoya index of the staggered circular graph `U_{n,m}^{(r,s)}`. -/
def lucasRecSeq {K : Type*} [Ring K] (M rs : K) : ℕ → K
  | 0 => 2
  | 1 => M
  | n + 2 => M * lucasRecSeq M rs (n + 1) - rs * lucasRecSeq M rs n

@[simp]
theorem lucasRecSeq_zero {K : Type*} [Ring K] (M rs : K) : lucasRecSeq M rs 0 = 2 := rfl

@[simp]
theorem lucasRecSeq_one {K : Type*} [Ring K] (M rs : K) : lucasRecSeq M rs 1 = M := rfl

@[simp]
theorem lucasRecSeq_succ_succ {K : Type*} [Ring K] (M rs : K) (n : ℕ) :
    lucasRecSeq M rs (n + 2) = M * lucasRecSeq M rs (n + 1) - rs * lucasRecSeq M rs n := rfl

/-- Partial denominator sequence `(M, M, ..., M, 2)` of length `n + 1` for the `n`-step
constant-coefficient negative continued fraction `M - rs/M - ... - rs/M - M/2`. -/
def negCFConstDenSeq {K : Type*} [Semiring K] (M : K) (n k : ℕ) : K :=
  if k = n then 2 else M

/-- Partial numerator sequence `(_, rs, ..., rs, M)` for the `n`-step constant-coefficient
negative continued fraction `M - rs/M - ... - rs/M - M/2`. -/
def negCFConstNumSeq {K : Type*} (M rs : K) (n k : ℕ) : K :=
  if k = n then M else rs

/-- Unreduced numerator-denominator pair of the `n`-step negative continued fraction
`M - rs/M - ... - rs/M - M/2` (with `n` copies of `M` before `- M/2`, for `n ≥ 1`). -/
def evalNegCFConst {K : Type*} [Ring K] (M rs : K) (n : ℕ) : K × K :=
  evalNegCFPair (negCFConstDenSeq M n) (negCFConstNumSeq M rs n) n

private theorem negCFConstDenSeq_shift {K : Type*} [Semiring K] (M : K) (n : ℕ) :
    (fun k ↦ negCFConstDenSeq M (n + 1) (k + 1)) = negCFConstDenSeq M n :=
  funext fun _ ↦ if_congr Nat.add_right_cancel_iff rfl rfl

private theorem negCFConstNumSeq_shift {K : Type*} (M rs : K) (n : ℕ) :
    (fun k ↦ negCFConstNumSeq M rs (n + 1) (k + 1)) = negCFConstNumSeq M rs n :=
  funext fun _ ↦ if_congr Nat.add_right_cancel_iff rfl rfl

/-- For every `n : ℕ`, the `(n + 1)`-step negative continued fraction `M - rs/M - ... - M/2`
evaluates without reduction to `(u_{n+1}, u_n)` where `u_k = lucasRecSeq M rs k`. -/
theorem evalNegCFConst_succ_eq_lucasRecSeq {K : Type*} [CommRing K] (M rs : K) (n : ℕ) :
    evalNegCFConst M rs (n + 1) = (lucasRecSeq M rs (n + 1), lucasRecSeq M rs n) := by
  induction n with
  | zero =>
    ext
    · simp [evalNegCFConst, negCFConstDenSeq, negCFConstNumSeq]
      ring
    · simp [evalNegCFConst, negCFConstDenSeq, negCFConstNumSeq]
  | succ m ih =>
    unfold evalNegCFConst
    rw [evalNegCFPair_succ, negCFConstDenSeq_shift, negCFConstNumSeq_shift]
    change unreducedSub (negCFConstDenSeq M (m + 2) 0, 1)
      (negCFConstNumSeq M rs (m + 2) 1 * (evalNegCFConst M rs (m + 1)).2,
        (evalNegCFConst M rs (m + 1)).1) = _
    rw [ih]
    ext
    · simp [negCFConstDenSeq, negCFConstNumSeq]
    · simp [negCFConstDenSeq, negCFConstNumSeq]

/-- Benzene numerical check (`M = 7`, `rs = 2`, `n = 3`): `7 - 2 / (7 - 2 / (7 - 7 / 2))`
evaluates without reduction to `(301, 45)`. -/
theorem evalNegCFConst_benzene : evalNegCFConst (7 : ℤ) 2 3 = (301, 45) := by
  rw [evalNegCFConst_succ_eq_lucasRecSeq]
  rfl

/-- Partial denominator sequence `a_0, ..., a_{2n-2}` of the length-`(2n - 1)` positive
generalized continued fraction equivalent to `evalNegCFConst M rs n`: `a_0 = M - 1`,
`a_{2k+1} = 1`, `a_{2k+2} = M - rs - 1` for `2k + 2 < 2n - 2`, and `a_{2n-2} = M - 2rs`. -/
def remark2PosDenSeq {K : Type*} [Ring K] (M rs : K) (n k : ℕ) : K :=
  if k = 0 then M - 1
  else if k = 2 * n - 2 then M - 2 * rs
  else if Even k then M - rs - 1
  else 1

/-- Partial numerator sequence `b_1, ..., b_{2n-2}` of the length-`(2n - 1)` positive generalized
continued fraction equivalent to `evalNegCFConst M rs n`: `b_{2k+1} = 1`, `b_{2k+2} = rs` for
`2k + 2 < 2n - 2`, and `b_{2n-2} = 2rs`. -/
def remark2PosNumSeq {K : Type*} [Ring K] (rs : K) (n k : ℕ) : K :=
  if k = 2 * n - 2 then 2 * rs
  else if Even k then rs
  else 1

private theorem remark2PosDenSeq_zero {K : Type*} [Ring K] (M rs : K) (n : ℕ) :
    remark2PosDenSeq M rs n 0 = M - 1 := rfl

private theorem remark2PosDenSeq_one {K : Type*} [Ring K] (M rs : K) {n : ℕ} (hn : 2 ≤ n) :
    remark2PosDenSeq M rs n 1 = 1 := by
  have h1 : (1 : ℕ) ≠ 2 * n - 2 := by omega
  simp [remark2PosDenSeq, h1]

private theorem remark2PosDenSeq_two_eq {K : Type*} [Ring K] (M rs : K) :
    remark2PosDenSeq M rs 2 2 = M - 2 * rs := rfl

private theorem remark2PosNumSeq_one {K : Type*} [Ring K] (rs : K) {n : ℕ} (hn : 2 ≤ n) :
    remark2PosNumSeq rs n 1 = 1 := by
  have h1 : (1 : ℕ) ≠ 2 * n - 2 := by omega
  simp [remark2PosNumSeq, h1]

private theorem remark2PosNumSeq_two_eq {K : Type*} [Ring K] (rs : K) :
    remark2PosNumSeq rs 2 2 = 2 * rs := rfl

private theorem remark2PosNumSeq_two_of_gt {K : Type*} [Ring K] (rs : K) {n : ℕ} (hn : 3 ≤ n) :
    remark2PosNumSeq rs n 2 = rs := by
  have h2 : (2 : ℕ) ≠ 2 * n - 2 := by omega
  simp [remark2PosNumSeq, h2]

private theorem remark2PosDenSeq_shift2 {K : Type*} [Ring K] (M rs : K) {n : ℕ} (hn : 2 ≤ n) :
    (fun k ↦ remark2PosDenSeq M rs (n + 1) (k + 2)) =
      fun k ↦ if k = 0 then remark2PosDenSeq M rs n 0 + (-rs)
        else remark2PosDenSeq M rs n k := by
  funext k
  rcases k with _ | m
  · have h2 : (2 : ℕ) ≠ 2 * (n + 1) - 2 := by omega
    have hev2 : Even (2 : ℕ) := by decide
    simp only [remark2PosDenSeq, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte,
      h2, hev2]
    abel
  · have hm0 : m + 1 ≠ 0 := Nat.succ_ne_zero m
    have hm2 : m + 3 ≠ 0 := Nat.succ_ne_zero (m + 2)
    have hidx : (m + 3 = 2 * (n + 1) - 2) ↔ (m + 1 = 2 * n - 2) := by omega
    have hev : Even (m + 3) ↔ Even (m + 1) := by
      simp only [Nat.even_iff]
      omega
    simp only [remark2PosDenSeq, hm0, hm2, ↓reduceIte, hidx, hev]

private theorem remark2PosNumSeq_shift2 {K : Type*} [Ring K] (rs : K) {n : ℕ} (hn : 2 ≤ n) :
    (fun k ↦ remark2PosNumSeq rs (n + 1) (k + 2)) = remark2PosNumSeq rs n := by
  funext k
  have hidx : (k + 2 = 2 * (n + 1) - 2) ↔ (k = 2 * n - 2) := by omega
  have hev : Even (k + 2) ↔ Even k := by
    simp only [Nat.even_iff]
    omega
  simp only [remark2PosNumSeq, hidx, hev]

/-- For every `n ≥ 2`, the length-`(2n - 1)` positive generalized continued fraction defined by
`remark2PosDenSeq` and `remark2PosNumSeq` evaluates without reduction to
`(lucasRecSeq M rs n, lucasRecSeq M rs (n - 1))`. -/
theorem evalGenCFPair_remark2_eq_lucasRecSeq {K : Type*} [CommRing K] (M rs : K)
    {n : ℕ} (hn : 2 ≤ n) :
    evalGenCFPair (remark2PosDenSeq M rs n) (remark2PosNumSeq rs n) (2 * n - 2) =
      (lucasRecSeq M rs n, lucasRecSeq M rs (n - 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction m with
  | zero =>
    change evalGenCFPair (remark2PosDenSeq M rs 2) (remark2PosNumSeq rs 2) 2 =
      (lucasRecSeq M rs 2, lucasRecSeq M rs 1)
    rw [evalGenCFPair_succ, evalGenCFPair_succ, evalGenCFPair_zero]
    have hd0 : remark2PosDenSeq M rs 2 0 = M - 1 := remark2PosDenSeq_zero M rs 2
    have hd1 : (fun k ↦ remark2PosDenSeq M rs 2 (k + 1)) 0 = 1 :=
      remark2PosDenSeq_one M rs (le_refl 2)
    have hd2 : (fun k ↦ remark2PosDenSeq M rs 2 (k + 1 + 1)) 0 = M - 2 * rs :=
      remark2PosDenSeq_two_eq M rs
    have hn1 : remark2PosNumSeq rs 2 1 = 1 := remark2PosNumSeq_one rs (le_refl 2)
    have hn2 : (fun k ↦ remark2PosNumSeq rs 2 (k + 1)) 1 = 2 * rs :=
      remark2PosNumSeq_two_eq rs
    ext
    · simp only [hd0, hd1, hd2, hn1, hn2, unreducedAdd_fst, unreducedAdd_snd,
        lucasRecSeq_succ_succ, lucasRecSeq_zero]
      rw [lucasRecSeq_one]
      ring
    · simp only [hd0, hd1, hd2, hn1, hn2, unreducedAdd_fst, unreducedAdd_snd]
      rw [lucasRecSeq_one]
      ring
  | succ k ih =>
    have hadd : 2 + (k + 1) = (2 + k) + 1 := (Nat.add_assoc 2 k 1).symm
    rw [hadd]
    have hk : 2 ≤ 2 + k := by omega
    have hlen : 2 * ((2 + k) + 1) - 2 = (2 * (2 + k) - 2) + 2 := by omega
    rw [hlen, evalGenCFPair_succ, evalGenCFPair_succ]
    have hshift1 : (fun i ↦ remark2PosDenSeq M rs ((2 + k) + 1) (i + 1 + 1)) =
        fun i ↦ remark2PosDenSeq M rs ((2 + k) + 1) (i + 2) := rfl
    have hshift2 : (fun i ↦ remark2PosNumSeq rs ((2 + k) + 1) (i + 1 + 1)) =
        fun i ↦ remark2PosNumSeq rs ((2 + k) + 1) (i + 2) := rfl
    rw [hshift1, hshift2, remark2PosDenSeq_shift2 M rs hk, remark2PosNumSeq_shift2 rs hk,
      evalGenCFPair_add_head, ih]
    have hd0 : remark2PosDenSeq M rs ((2 + k) + 1) 0 = M - 1 :=
      remark2PosDenSeq_zero M rs ((2 + k) + 1)
    have hd1 : (fun i ↦ remark2PosDenSeq M rs ((2 + k) + 1) (i + 1)) 0 = 1 :=
      remark2PosDenSeq_one M rs (by omega)
    have hn1 : remark2PosNumSeq rs ((2 + k) + 1) 1 = 1 :=
      remark2PosNumSeq_one rs (by omega)
    have hn2 : (fun i ↦ remark2PosNumSeq rs ((2 + k) + 1) (i + 1)) 1 = rs :=
      remark2PosNumSeq_two_of_gt rs (by omega)
    have hsub1 : (2 + k) - 1 = 1 + k := by omega
    have hsub2 : 2 + k = (1 + k) + 1 := by omega
    have hsub3 : (2 + k) + 1 - 1 = 2 + k := by omega
    ext
    · simp only [hd0, hd1, hn1, hn2, unreducedAdd_fst, unreducedAdd_snd]
      rw [hsub1, hsub2, lucasRecSeq_succ_succ]
      ring
    · simp only [hd1, hn1, hn2, unreducedAdd_fst, unreducedAdd_snd]
      rw [hsub3]
      ring

/-- Continuant numerator of `(remark2PosDenSeq M rs n, remark2PosNumSeq rs n)` equals
`lucasRecSeq M rs n` for all `n ≥ 2`. -/
theorem continuantNum_remark2_eq_lucasRecSeq {K : Type*} [CommRing K] (M rs : K)
    {n : ℕ} (hn : 2 ≤ n) :
    continuantNum (remark2PosDenSeq M rs n) (remark2PosNumSeq rs n) (2 * n - 2) =
      lucasRecSeq M rs n := by
  have h := evalGenCFPair_remark2_eq_lucasRecSeq M rs hn
  rw [evalGenCFPair_eq_continuant] at h
  exact congrArg Prod.fst h

/-- Continuant denominator of `(remark2PosDenSeq M rs n, remark2PosNumSeq rs n)` equals
`lucasRecSeq M rs (n - 1)` for all `n ≥ 2`. -/
theorem continuantDen_remark2_eq_lucasRecSeq {K : Type*} [CommRing K] (M rs : K)
    {n : ℕ} (hn : 2 ≤ n) :
    continuantDen (remark2PosDenSeq M rs n) (remark2PosNumSeq rs n) (2 * n - 2) =
      lucasRecSeq M rs (n - 1) := by
  have h := evalGenCFPair_remark2_eq_lucasRecSeq M rs hn
  rw [evalGenCFPair_eq_continuant] at h
  exact congrArg Prod.snd h

/-- When `0 < rs` and `2 * rs < M` in `ℤ`, every partial denominator `remark2PosDenSeq M rs n k`
is strictly positive. -/
theorem remark2PosDenSeq_int_pos {M rs : ℤ} (hrs : 0 < rs) (hM : 2 * rs < M) (n k : ℕ) :
    0 < remark2PosDenSeq M rs n k := by
  unfold remark2PosDenSeq
  split_ifs <;> omega

/-- When `0 < rs` in `ℤ`, every partial numerator `remark2PosNumSeq rs n k` is strictly positive. -/
theorem remark2PosNumSeq_int_pos {rs : ℤ} (hrs : 0 < rs) (n k : ℕ) :
    0 < remark2PosNumSeq rs n k := by
  unfold remark2PosNumSeq
  split_ifs <;> omega

end ConstantNegativeCF

/-! ### Binet Closed Form for the Three-Term Recurrence -/

section BinetClosedForm

/-- Larger characteristic root `(M + √(M² - 4rs)) / 2` of `x² - M x + rs = 0`. -/
noncomputable def charRootPos (M r s : ℝ) : ℝ :=
  (M + Real.sqrt (M ^ 2 - 4 * r * s)) / 2

/-- Smaller characteristic root `(M - √(M² - 4rs)) / 2` of `x² - M x + rs = 0`. -/
noncomputable def charRootNeg (M r s : ℝ) : ℝ :=
  (M - Real.sqrt (M ^ 2 - 4 * r * s)) / 2

/-- Sum of the two characteristic roots equals `M`. -/
theorem charRootPos_add_charRootNeg (M r s : ℝ) :
    charRootPos M r s + charRootNeg M r s = M := by
  unfold charRootPos charRootNeg
  ring

/-- Product of the two characteristic roots equals `r * s` when `4 * r * s ≤ M ^ 2`. -/
theorem charRootPos_mul_charRootNeg {M r s : ℝ} (h : 4 * r * s ≤ M ^ 2) :
    charRootPos M r s * charRootNeg M r s = r * s := by
  unfold charRootPos charRootNeg
  have hsq : Real.sqrt (M ^ 2 - 4 * r * s) ^ 2 = M ^ 2 - 4 * r * s :=
    Real.sq_sqrt (sub_nonneg.mpr h)
  calc
    (M + Real.sqrt (M ^ 2 - 4 * r * s)) / 2 * ((M - Real.sqrt (M ^ 2 - 4 * r * s)) / 2)
        = (M ^ 2 - Real.sqrt (M ^ 2 - 4 * r * s) ^ 2) / 4 := by ring
    _ = r * s := by rw [hsq]; ring

/-- The root `charRootPos M r s` satisfies `α ^ 2 = M * α - r * s` when `4 * r * s ≤ M ^ 2`. -/
theorem charRootPos_sq {M r s : ℝ} (h : 4 * r * s ≤ M ^ 2) :
    charRootPos M r s ^ 2 = M * charRootPos M r s - r * s := by
  have hadd := charRootPos_add_charRootNeg M r s
  have hmul := charRootPos_mul_charRootNeg h
  linear_combination charRootPos M r s * hadd - hmul

/-- The root `charRootNeg M r s` satisfies `β ^ 2 = M * β - r * s` when `4 * r * s ≤ M ^ 2`. -/
theorem charRootNeg_sq {M r s : ℝ} (h : 4 * r * s ≤ M ^ 2) :
    charRootNeg M r s ^ 2 = M * charRootNeg M r s - r * s := by
  have hadd := charRootPos_add_charRootNeg M r s
  have hmul := charRootPos_mul_charRootNeg h
  linear_combination charRootNeg M r s * hadd - hmul

/-- The power sum `α ^ n + β ^ n` satisfies the three-term recurrence
`u (n + 2) = M * u (n + 1) - r * s * u n` when `4 * r * s ≤ M ^ 2`. -/
theorem charRoot_pow_sum_recurrence {M r s : ℝ} (h : 4 * r * s ≤ M ^ 2) (n : ℕ) :
    charRootPos M r s ^ (n + 2) + charRootNeg M r s ^ (n + 2) =
      M * (charRootPos M r s ^ (n + 1) + charRootNeg M r s ^ (n + 1)) -
        r * s * (charRootPos M r s ^ n + charRootNeg M r s ^ n) := by
  have hα := charRootPos_sq h
  have hβ := charRootNeg_sq h
  calc
    charRootPos M r s ^ (n + 2) + charRootNeg M r s ^ (n + 2)
        = charRootPos M r s ^ 2 * charRootPos M r s ^ n +
            charRootNeg M r s ^ 2 * charRootNeg M r s ^ n := by ring
    _ = (M * charRootPos M r s - r * s) * charRootPos M r s ^ n +
          (M * charRootNeg M r s - r * s) * charRootNeg M r s ^ n := by rw [hα, hβ]
    _ = M * (charRootPos M r s ^ (n + 1) + charRootNeg M r s ^ (n + 1)) -
          r * s * (charRootPos M r s ^ n + charRootNeg M r s ^ n) := by ring

/-- Binet closed form: for `4 * r * s ≤ M ^ 2` and all `n : ℕ`,
`lucasRecSeq M (r * s) n = charRootPos M r s ^ n + charRootNeg M r s ^ n`. -/
theorem lucasRecSeq_eq_binet {M r s : ℝ} (h : 4 * r * s ≤ M ^ 2) (n : ℕ) :
    lucasRecSeq M (r * s) n = charRootPos M r s ^ n + charRootNeg M r s ^ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | m
    · simp [lucasRecSeq_zero]
      norm_num
    · simp [lucasRecSeq_one, charRootPos_add_charRootNeg]
    · rw [lucasRecSeq_succ_succ, ih (m + 1) (by omega), ih m (by omega),
        ← charRoot_pow_sum_recurrence h m]

/-- Benzene Binet check (`M = 7`, `r = 2`, `s = 1`, `n = 3`):
`((7 + √41) / 2) ^ 3 + ((7 - √41) / 2) ^ 3 = 301`. -/
theorem lucasRecSeq_benzene_binet :
    charRootPos 7 2 1 ^ 3 + charRootNeg 7 2 1 ^ 3 = 301 := by
  rw [← lucasRecSeq_eq_binet (by norm_num)]
  simp only [lucasRecSeq_succ_succ, lucasRecSeq_one, lucasRecSeq_zero]
  norm_num

end BinetClosedForm

end Papers.arxiv_2105_08277
