module

/- Source paper attribution (adapted work):
Franziskus Wiesnet and Nils Köpp, "Limits of real numbers in the binary signed digit
representation", arXiv:2103.15702 (https://arxiv.org/abs/2103.15702),
DOI 10.46298/lmcs-18(3:24)2022, Copyright © 2021–2022 Franziskus Wiesnet and Nils Köpp,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/, legalcode
https://creativecommons.org/licenses/by/4.0/legalcode). Provided as-is without warranties
(see Section 5 of CC BY 4.0). Adapted into an AI-generated Lean 4 formalization with
modifications; no endorsement by the original authors is implied. -/

public import PaperLib.Analysis.Calculus.SignedDigit.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Stream.Init

/-!
# Core Types and Predicates for Binary Signed-Digit Limits

This module defines the core constructive Cauchy-real, convergence-modulus, choice-principle,
and finite signed-digit list-sum interfaces used to formalize limits of binary signed-digit streams:

1. **Cauchy representations of reals**: `Papers.arxiv_2103_15702.RatCauchy` (rational sequence
   `seq : ℕ → ℚ` and positive-integer modulus `mod : ℕ+ → ℕ`), `RatCauchy.const`,
   `RatCauchy.Represents`, and the set `CauchyRealSet` of Cauchy-representable reals.
2. **Choice principles**: `DependentChoice` (`DC`) and `CountableChoice` (`CC`) on `ℕ → α`
   together with their constructive realizers `dcRealizer` and `ccRealizer`.
3. **Modulus-based convergence and lookahead tags**: `IsCauchyModulus` and
   `ConvergesWithModulus` for real sequences `xs : ℕ → ℝ` with modulus `M : ℕ+ → ℕ`, and the
   three-way branch tag `TripleCase`.
4. **Finite signed-digit prefix sums**: `sdListSum` on `List Real.SignedDigit`, together with
   its closed-form finite sum formula (`sdListSum_eq_sum`), compatibility with
   `Real.ratPartialSumSignedDigit` (`sdListSum_take`), and right-extension formula
   (`sdListSum_append_singleton`).
5. **Non-vacuity and separation checks**: constant Cauchy representations
   (`RatCauchy.const_represents`, `ratCast_mem_cauchyRealSet`), the alternating non-constant stream
   `thirdStream` evaluating to `1 / 3` with witness `thirdRatCauchy`, and positive/negative checks
   on `RatCauchy.Represents`, `IsCauchyModulus`, `ConvergesWithModulus`, and `sdListSum`.

## Main declarations

- `Papers.arxiv_2103_15702.RatCauchy`, `Papers.arxiv_2103_15702.RatCauchy.const`,
  `Papers.arxiv_2103_15702.RatCauchy.Represents`, `Papers.arxiv_2103_15702.CauchyRealSet`.
- `Papers.arxiv_2103_15702.DependentChoice`, `Papers.arxiv_2103_15702.dcRealizer`,
  `Papers.arxiv_2103_15702.dependentChoice`, `Papers.arxiv_2103_15702.CountableChoice`,
  `Papers.arxiv_2103_15702.ccRealizer`, `Papers.arxiv_2103_15702.countableChoice`.
- `Papers.arxiv_2103_15702.IsCauchyModulus`, `Papers.arxiv_2103_15702.ConvergesWithModulus`,
  `Papers.arxiv_2103_15702.TripleCase`.
- `Papers.arxiv_2103_15702.sdListSum`, `Papers.arxiv_2103_15702.sdListSum_eq_sum`,
  `Papers.arxiv_2103_15702.sdListSum_take`,
  `Papers.arxiv_2103_15702.sdListSum_append_singleton`.
- `Papers.arxiv_2103_15702.RatCauchy.const_represents`,
  `Papers.arxiv_2103_15702.ratCast_mem_cauchyRealSet`, `Papers.arxiv_2103_15702.thirdStream`,
  `Papers.arxiv_2103_15702.evalSignedDigit_thirdStream`,
  `Papers.arxiv_2103_15702.thirdRatCauchy`,
  `Papers.arxiv_2103_15702.thirdRatCauchy_represents`.

## Source correspondence

- `limit.tex` (`arXiv:2103.15702v5`):
  - Section ``, Subsection 2.4 (`Cauchy reals and signed digit streams`):
    - ``: `RatCauchy` (`data Rea = RealConstr (Nat -> Rational) (Pos -> Nat)`),
      `RatCauchy.Represents`, `CauchyRealSet` (`x ∈ R`).
    - ``: `DependentChoice`, `dcRealizer`, `dependentChoice`,
      `CountableChoice`, `ccRealizer`, `countableChoice`.
  - Section `` (`Convergence theorem`), Definition `Convergence`:
    `IsCauchyModulus` (`Cauchy(xs, M)`), `ConvergesWithModulus` (`Conv(xs, x, M)`).
  - Section ``, Subsection 4.2 (`Multiplication`), `Sum`:
    `sdListSum`, `sdListSum_nil`, `sdListSum_cons`, `sdListSum_eq_sum`, `sdListSum_take`,
    `sdListSum_append_singleton`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2103_15702

open Real PaperLib.Real
open scoped Stream'

/-! ### Cauchy real representations -/

section RatCauchy

/-- Constructive representation of a real number by a sequence of rationals `seq` and a
modulus map `mod : ℕ+ → ℕ`. -/
@[ext]
structure RatCauchy where
  /-- Approximating sequence of rational numbers. -/
  seq : ℕ → ℚ
  /-- Precision modulus mapping positive accuracy indices to threshold indices. -/
  mod : ℕ+ → ℕ

namespace RatCauchy

/-- Default Cauchy representation of `0`. -/
instance instInhabitedRatCauchy : Inhabited RatCauchy :=
  ⟨⟨fun _ ↦ 0, fun _ ↦ 0⟩⟩

/-- Constant rational sequence with identically zero modulus. -/
@[expose]
def const (q : ℚ) : RatCauchy :=
  ⟨fun _ ↦ q, fun _ ↦ 0⟩

/-- Definitional expansion of `RatCauchy.const`. -/
lemma const_def (q : ℚ) : const q = ⟨fun _ ↦ q, fun _ ↦ 0⟩ :=
  rfl

/-- Sequence projection of `RatCauchy.const q` at index `n`. -/
@[simp]
lemma seq_const (q : ℚ) (n : ℕ) : (const q).seq n = q :=
  rfl

/-- Modulus projection of `RatCauchy.const q` at precision `p`. -/
@[simp]
lemma mod_const (q : ℚ) (p : ℕ+) : (const q).mod p = 0 :=
  rfl

/-- Eta rule for `RatCauchy`. -/
@[simp]
lemma eta (r : RatCauchy) : (⟨r.seq, r.mod⟩ : RatCauchy) = r :=
  rfl

/-- `r.Represents x` asserts that `r.mod` is monotone and `r.seq n` approximates `x` within
`2^{-(p + 1)}` for all `n ≥ r.mod p`. -/
@[expose]
def Represents (r : RatCauchy) (x : ℝ) : Prop :=
  Monotone r.mod ∧
    ∀ p : ℕ+, ∀ n : ℕ, r.mod p ≤ n → |x - (r.seq n : ℝ)| < (2 : ℝ) ^ (-((p : ℤ) + 1))

end RatCauchy

/-- Definitional expansion of `RatCauchy.Represents`. -/
lemma ratCauchy_represents_def (r : RatCauchy) (x : ℝ) :
    r.Represents x =
      (Monotone r.mod ∧
        ∀ p : ℕ+, ∀ n : ℕ, r.mod p ≤ n → |x - (r.seq n : ℝ)| < (2 : ℝ) ^ (-((p : ℤ) + 1))) :=
  rfl

@[simp, grind =]
lemma ratCauchy_represents_iff {r : RatCauchy} {x : ℝ} :
    r.Represents x ↔
      Monotone r.mod ∧
        ∀ p : ℕ+, ∀ n : ℕ, r.mod p ≤ n → |x - (r.seq n : ℝ)| < (2 : ℝ) ^ (-((p : ℤ) + 1)) :=
  Iff.rfl

/-- Set of real numbers admitting a constructive Cauchy representation `RatCauchy`. -/
@[expose]
def CauchyRealSet : Set ℝ :=
  {x : ℝ | ∃ r : RatCauchy, r.Represents x}

/-- Definitional expansion of `CauchyRealSet`. -/
lemma cauchyRealSet_def : CauchyRealSet = {x : ℝ | ∃ r : RatCauchy, r.Represents x} :=
  rfl

@[simp, grind =]
lemma mem_cauchyRealSet_iff {x : ℝ} : x ∈ CauchyRealSet ↔ ∃ r : RatCauchy, r.Represents x :=
  Iff.rfl

end RatCauchy

/-! ### Choice principles (``) -/

section ChoicePrinciples

/-- Dependent choice principle (`DC` in ``) for sequences `ℕ → α`. -/
@[expose]
def DependentChoice {α : Type*} (P : ℕ → α → Prop) : Prop :=
  (∃ a : α, P 0 a) →
    (∀ n : ℕ, ∀ a : α, P n a → ∃ a' : α, P (n + 1) a') →
    ∃ f : ℕ → α, ∀ n : ℕ, P n (f n)

/-- Definitional expansion of `DependentChoice`. -/
lemma dependentChoice_def {α : Type*} (P : ℕ → α → Prop) :
    DependentChoice P =
      ((∃ a : α, P 0 a) →
        (∀ n : ℕ, ∀ a : α, P n a → ∃ a' : α, P (n + 1) a') →
        ∃ f : ℕ → α, ∀ n : ℕ, P n (f n)) :=
  rfl

/-- Constructive realizer for dependent choice via `Nat.rec` (`natRec` in ``). -/
@[expose]
def dcRealizer {α : Type*} {P : ℕ → α → Sort*}
    (h0 : Σ' a : α, P 0 a)
    (hstep : ∀ (n : ℕ) (a : α), P n a → Σ' a' : α, P (n + 1) a') :
    Σ' f : ℕ → α, ∀ n : ℕ, P n (f n) :=
  ⟨fun n ↦ (Nat.rec (motive := fun k ↦ Σ' a : α, P k a) h0
      (fun k ih ↦ hstep k ih.1 ih.2) n).1,
    fun n ↦ (Nat.rec (motive := fun k ↦ Σ' a : α, P k a) h0
      (fun k ih ↦ hstep k ih.1 ih.2) n).2⟩

/-- Dependent choice holds for all predicates on `ℕ → α`. -/
theorem dependentChoice {α : Type*} (P : ℕ → α → Prop) : DependentChoice P := by
  intro ⟨a0, ha0⟩ hstep
  choose next hnext using hstep
  let rec seq : (n : ℕ) → {a : α // P n a}
    | 0 => ⟨a0, ha0⟩
    | n + 1 => ⟨next n (seq n).1 (seq n).2, hnext n (seq n).1 (seq n).2⟩
  exact ⟨fun n ↦ (seq n).1, fun n ↦ (seq n).2⟩

/-- Countable choice principle (`CC` in ``) for sequences `ℕ → α`. -/
@[expose]
def CountableChoice {α : Type*} (P : ℕ → α → Prop) : Prop :=
  (∀ n : ℕ, ∃ a : α, P n a) → ∃ f : ℕ → α, ∀ n : ℕ, P n (f n)

/-- Definitional expansion of `CountableChoice`. -/
lemma countableChoice_def {α : Type*} (P : ℕ → α → Prop) :
    CountableChoice P = ((∀ n : ℕ, ∃ a : α, P n a) → ∃ f : ℕ → α, ∀ n : ℕ, P n (f n)) :=
  rfl

/-- Constructive realizer for countable choice via componentwise projection
(``). -/
@[expose]
def ccRealizer {α : Type*} {P : ℕ → α → Sort*}
    (F : ∀ n : ℕ, Σ' a : α, P n a) :
    Σ' f : ℕ → α, ∀ n : ℕ, P n (f n) :=
  ⟨fun n ↦ (F n).1, fun n ↦ (F n).2⟩

/-- Countable choice holds for all predicates on `ℕ → α`. -/
theorem countableChoice {α : Type*} (P : ℕ → α → Prop) : CountableChoice P :=
  fun h ↦ ⟨fun n ↦ Classical.choose (h n), fun n ↦ Classical.choose_spec (h n)⟩

end ChoicePrinciples

/-! ### Modulus-based Cauchy and convergence predicates -/

section ConvergencePredicates

/-- Predicate asserting that `xs : ℕ → ℝ` is Cauchy with modulus `M : ℕ+ → ℕ`. -/
@[expose]
def IsCauchyModulus (xs : ℕ → ℝ) (M : ℕ+ → ℕ) : Prop :=
  ∀ p : ℕ+, ∀ m n : ℕ, M p ≤ m → M p ≤ n → |xs m - xs n| ≤ (2 : ℝ) ^ (-(p : ℤ))

/-- Definitional expansion of `IsCauchyModulus`. -/
lemma isCauchyModulus_def (xs : ℕ → ℝ) (M : ℕ+ → ℕ) :
    IsCauchyModulus xs M =
      (∀ p : ℕ+, ∀ m n : ℕ, M p ≤ m → M p ≤ n → |xs m - xs n| ≤ (2 : ℝ) ^ (-(p : ℤ))) :=
  rfl

@[simp, grind =]
lemma isCauchyModulus_iff {xs : ℕ → ℝ} {M : ℕ+ → ℕ} :
    IsCauchyModulus xs M ↔
      ∀ p : ℕ+, ∀ m n : ℕ, M p ≤ m → M p ≤ n → |xs m - xs n| ≤ (2 : ℝ) ^ (-(p : ℤ)) :=
  Iff.rfl

/-- Predicate asserting that `xs : ℕ → ℝ` converges to `x : ℝ` with modulus `M : ℕ+ → ℕ`. -/
@[expose]
def ConvergesWithModulus (xs : ℕ → ℝ) (x : ℝ) (M : ℕ+ → ℕ) : Prop :=
  ∀ p : ℕ+, ∀ n : ℕ, M p ≤ n → |x - xs n| ≤ (2 : ℝ) ^ (-(p : ℤ))

/-- Definitional expansion of `ConvergesWithModulus`. -/
lemma convergesWithModulus_def (xs : ℕ → ℝ) (x : ℝ) (M : ℕ+ → ℕ) :
    ConvergesWithModulus xs x M =
      (∀ p : ℕ+, ∀ n : ℕ, M p ≤ n → |x - xs n| ≤ (2 : ℝ) ^ (-(p : ℤ))) :=
  rfl

@[simp, grind =]
lemma convergesWithModulus_iff {xs : ℕ → ℝ} {x : ℝ} {M : ℕ+ → ℕ} :
    ConvergesWithModulus xs x M ↔
      ∀ p : ℕ+, ∀ n : ℕ, M p ≤ n → |x - xs n| ≤ (2 : ℝ) ^ (-(p : ℤ)) :=
  Iff.rfl

/-- Three-way branch tag partitioning signed-digit prefixes into `[1 / 8, 1]` (`caseR`),
`[-1 / 4, 1 / 4]` (`caseM`), and `[-1, -1 / 8]` (`caseL`). -/
inductive TripleCase : Type
  /-- Positive branch corresponding to `[1 / 8, 1]`. -/
  | caseR
  /-- Middle branch corresponding to `[-1 / 4, 1 / 4]`. -/
  | caseM
  /-- Negative branch corresponding to `[-1, -1 / 8]`. -/
  | caseL
  deriving DecidableEq, Repr

/-- Default branch tag `TripleCase.caseM`. -/
instance instInhabitedTripleCase : Inhabited TripleCase :=
  ⟨.caseM⟩

end ConvergencePredicates

/-! ### Finite signed-digit list sums -/

section ListSum

/-- Rational value of a finite list of signed binary digits `d_0 :: ... :: d_{n-1}`, computing
`∑ i, d_i * 2^{-(i + 1)}`. -/
@[expose]
def sdListSum : List SignedDigit → ℚ
  | .nil => 0
  | .cons d l => ((d.toInt : ℚ) + sdListSum l) / 2

/-- Empty signed-digit list evaluates to `0`. -/
@[simp]
lemma sdListSum_nil : sdListSum [] = 0 :=
  rfl

/-- Cons step for `sdListSum`: prepending `d` computes `(d + sdListSum l) / 2`. -/
@[simp]
lemma sdListSum_cons (d : SignedDigit) (l : List SignedDigit) :
    sdListSum (d :: l) = ((d.toInt : ℚ) + sdListSum l) / 2 :=
  rfl

/-- Closed-form expression for `sdListSum` as a finite dyadic sum over list indices. -/
theorem sdListSum_eq_sum (l : List SignedDigit) :
    sdListSum l = ∑ i : Fin l.length, ((l.get i).toInt : ℚ) * (2 : ℚ) ^ (-((i : ℤ) + 1)) := by
  induction l with
  | nil => simp
  | cons d l ih =>
    rw [sdListSum_cons, ih]
    have hrhs :
        (∑ i : Fin (d :: l).length,
          (((d :: l).get i).toInt : ℚ) * (2 : ℚ) ^ (-((i : ℤ) + 1))) =
        (d.toInt : ℚ) * (2 : ℚ) ^ (-((0 : ℤ) + 1)) +
          ∑ i : Fin l.length,
            ((l.get i).toInt : ℚ) * (2 : ℚ) ^ (-((((i : ℕ) + 1 : ℕ) : ℤ) + 1)) := by
      simpa [Fin.val_zero, Fin.val_succ] using
        Fin.sum_univ_succ (fun i : Fin (l.length + 1) ↦
          (((d :: l).get i).toInt : ℚ) * (2 : ℚ) ^ (-((i : ℤ) + 1)))
    have hsum :
        (∑ i : Fin l.length,
          ((l.get i).toInt : ℚ) * (2 : ℚ) ^ (-((((i : ℕ) + 1 : ℕ) : ℤ) + 1))) =
        (∑ i : Fin l.length, ((l.get i).toInt : ℚ) * (2 : ℚ) ^ (-((i : ℤ) + 1))) / 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hpow :
          (2 : ℚ) ^ (-((((i : ℕ) + 1 : ℕ) : ℤ) + 1)) =
            (2 : ℚ) ^ (-((i : ℤ) + 1)) / 2 := by
        rw [Nat.cast_add, Nat.cast_one, neg_add, neg_add,
          zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
        norm_num [div_eq_mul_inv]
      rw [hpow, mul_div_assoc]
    rw [hrhs, hsum]
    norm_num
    ring

/-- Appending a single digit `d` to `l` adds `d * 2^{-(l.length + 1)}` to `sdListSum`. -/
theorem sdListSum_append_singleton (l : List SignedDigit) (d : SignedDigit) :
    sdListSum (l ++ [d]) = sdListSum l + (d.toInt : ℚ) * (2 : ℚ) ^ (-((l.length : ℤ) + 1)) := by
  induction l with
  | nil =>
    rw [List.nil_append, sdListSum_cons, sdListSum_nil, List.length_nil]
    norm_num
    ring
  | cons a l ih =>
    rw [List.cons_append, sdListSum_cons, ih, sdListSum_cons, List.length_cons]
    have hpow :
        (2 : ℚ) ^ (-(((l.length + 1 : ℕ) : ℤ) + 1)) =
          (2 : ℚ) ^ (-((l.length : ℤ) + 1)) / 2 := by
      rw [Nat.cast_add, Nat.cast_one, neg_add, neg_add,
        zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
      norm_num [div_eq_mul_inv]
    rw [hpow]
    ring

/-- Evaluating `sdListSum` on the `n`-element prefix `u.take n` coincides with
`Real.ratPartialSumSignedDigit u n`. -/
theorem sdListSum_take (u : Stream' SignedDigit) (n : ℕ) :
    sdListSum (u.take n) = ratPartialSumSignedDigit u n := by
  induction n with
  | zero =>
    rw [Stream'.take_zero, sdListSum_nil, ratPartialSumSignedDigit_zero]
  | succ n ih =>
    rw [Stream'.take_succ', sdListSum_append_singleton, Stream'.length_take, ih,
      ratPartialSumSignedDigit_succ]

end ListSum

/-! ### Non-vacuity and separation checks -/

section NonVacuity

/-- Constant rational Cauchy representation `RatCauchy.const q` represents `(q : ℝ)`. -/
theorem RatCauchy.const_represents (q : ℚ) : (RatCauchy.const q).Represents (q : ℝ) := by
  rw [ratCauchy_represents_iff]
  refine ⟨fun _ _ _ ↦ le_rfl, fun p n _ ↦ ?_⟩
  simp only [RatCauchy.seq_const, sub_self, abs_zero]
  exact zpow_pos (by norm_num) _

/-- Every rational number belongs to `CauchyRealSet`. -/
theorem ratCast_mem_cauchyRealSet (q : ℚ) : (q : ℝ) ∈ CauchyRealSet :=
  ⟨RatCauchy.const q, RatCauchy.const_represents q⟩

/-- Non-vacuity / separation check: `RatCauchy.const q` does not represent any `x ≠ (q : ℝ)`. -/
theorem RatCauchy.not_const_represents_ne {q : ℚ} {x : ℝ} (h : (q : ℝ) ≠ x) :
    ¬ (RatCauchy.const q).Represents x := by
  intro hr
  rw [ratCauchy_represents_iff] at hr
  have hpos : 0 < |x - (q : ℝ)| := abs_pos.mpr (sub_ne_zero.mpr h.symm)
  obtain ⟨p, hp⟩ := exists_pow_lt_of_lt_one hpos (by norm_num : (1 : ℝ) / 2 < 1)
  let m : ℕ+ := ⟨p + 1, Nat.succ_pos p⟩
  have hm : (RatCauchy.const q).mod m ≤ 0 := by rw [RatCauchy.mod_const]
  have hlt := hr.2 m 0 hm
  rw [RatCauchy.seq_const] at hlt
  have hpow : (2 : ℝ) ^ (-((m : ℤ) + 1)) ≤ (1 / 2 : ℝ) ^ p := by
    have hexp : -((m : ℤ) + 1) = -((p + 2 : ℕ) : ℤ) := by
      have hm_val : (m : ℕ) = p + 1 := rfl
      omega
    rw [hexp, zpow_neg, zpow_natCast, ← inv_pow, ← one_div]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  exact not_lt_of_ge hpow (hp.trans hlt)

/-- Separation check for `Monotone r.mod`: a constant `0` sequence with non-monotone modulus does
not represent `0`. -/
theorem not_represents_of_non_monotone_mod :
    ¬ ({ seq := fun _ ↦ 0, mod := fun p ↦ if p = 1 then 1 else 0 } : RatCauchy).Represents 0 := by
  intro hr
  rw [ratCauchy_represents_iff] at hr
  have hle : (1 : ℕ+) ≤ 2 := by decide
  have hmono := hr.1 hle
  simp at hmono

/-- Non-constant alternating signed-digit stream `1, -1, 1, -1, ...` representing `1 / 3`. -/
@[expose]
def thirdStream : Stream' SignedDigit :=
  fun n ↦ if n % 2 = 0 then .one else .negOne

/-- Definitional expansion of `thirdStream`. -/
lemma thirdStream_def (n : ℕ) :
    thirdStream.get n = if n % 2 = 0 then .one else .negOne :=
  rfl

/-- Periodic head-tail expansion of `thirdStream`. -/
theorem thirdStream_eq : thirdStream = .one :: .negOne :: thirdStream := by
  ext n
  rcases n with _ | _ | n
  · rfl
  · rfl
  · have hmod : (n + 2) % 2 = n % 2 := by omega
    change thirdStream.get (n + 2) = thirdStream.get n
    simp [thirdStream_def, hmod]

/-- Tail-tail identity for `thirdStream`. -/
private lemma thirdStream_tail_tail : thirdStream.tail.tail = thirdStream := by
  conv_lhs => rw [thirdStream_eq, Stream'.tail_cons, Stream'.tail_cons]

/-- `thirdStream` evaluates to the non-dyadic rational `1 / 3`. -/
theorem evalSignedDigit_thirdStream : evalSignedDigit thirdStream = 1 / 3 := by
  have h := congrArg evalSignedDigit thirdStream_eq
  simp only [evalSignedDigit_cons, SignedDigit.toReal_one, SignedDigit.toReal_negOne] at h
  linarith

/-- Non-constant constructive Cauchy representation witness for `1 / 3` using prefix sums of
`thirdStream` and modulus `p ↦ (p : ℕ) + 1`. -/
@[expose]
def thirdRatCauchy : RatCauchy where
  seq := ratPartialSumSignedDigit thirdStream
  mod p := (p : ℕ) + 1

/-- Definitional sequence projection of `thirdRatCauchy`. -/
@[simp]
lemma thirdRatCauchy_seq (n : ℕ) : thirdRatCauchy.seq n = ratPartialSumSignedDigit thirdStream n :=
  rfl

/-- Definitional modulus projection of `thirdRatCauchy`. -/
@[simp]
lemma thirdRatCauchy_mod (p : ℕ+) : thirdRatCauchy.mod p = (p : ℕ) + 1 :=
  rfl

private lemma abs_evalSignedDigit_thirdStream_drop (n : ℕ) :
    |evalSignedDigit (thirdStream.drop n)| = 1 / 3 := by
  have htail : evalSignedDigit thirdStream.tail = -1 / 3 := by
    have h := evalSignedDigit_tail thirdStream
    have hhead : thirdStream.head = .one := rfl
    rw [hhead, evalSignedDigit_thirdStream, SignedDigit.toReal_one] at h
    linarith
  have hcases : thirdStream.drop n = thirdStream ∨ thirdStream.drop n = thirdStream.tail := by
    induction n with
    | zero => exact Or.inl rfl
    | succ n ih =>
      rw [← Stream'.tail_drop']
      rcases ih with h | h
      · exact Or.inr (congrArg Stream'.tail h)
      · exact Or.inl ((congrArg Stream'.tail h).trans thirdStream_tail_tail)
  rcases hcases with h | h
  · rw [h, evalSignedDigit_thirdStream]
    norm_num
  · rw [h, htail]
    norm_num

/-- `thirdRatCauchy` represents `1 / 3`. -/
theorem thirdRatCauchy_represents : thirdRatCauchy.Represents (1 / 3) := by
  rw [ratCauchy_represents_iff]
  refine ⟨fun a b hab ↦ ?_, fun p n hn ↦ ?_⟩
  · have hnat : (a : ℕ) ≤ (b : ℕ) := (PNat.coe_le_coe a b).mpr hab
    simp only [thirdRatCauchy_mod]
    omega
  · simp only [thirdRatCauchy_seq, thirdRatCauchy_mod] at hn ⊢
    rw [ratCast_ratPartialSumSignedDigit, ← evalSignedDigit_thirdStream,
      evalSignedDigit_eq_partialSum_add thirdStream n, add_sub_cancel_left, abs_mul,
      abs_of_nonneg (zpow_nonneg (by norm_num) _), abs_evalSignedDigit_thirdStream_drop]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(n : ℤ)) := zpow_pos (by norm_num) _
    have hle : (2 : ℝ) ^ (-(n : ℤ)) ≤ (2 : ℝ) ^ (-((p : ℤ) + 1)) := by
      refine zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) ?_
      omega
    linarith

/-- `1 / 3` belongs to `CauchyRealSet` via `thirdRatCauchy`. -/
theorem one_div_three_mem_cauchyRealSet : (1 / 3 : ℝ) ∈ CauchyRealSet :=
  ⟨thirdRatCauchy, thirdRatCauchy_represents⟩

/-- Concrete evaluation check on `sdListSum`. -/
theorem sdListSum_one_negOne : sdListSum [.one, .negOne] = 1 / 4 := by
  simp only [sdListSum_cons, sdListSum_nil, SignedDigit.toInt_one, SignedDigit.toInt_negOne]
  norm_num

/-- Non-vacuity check: partial sums of `thirdStream` converge to `1 / 3` with modulus
`p ↦ (p : ℕ)`. -/
theorem convergesWithModulus_thirdStream :
    ConvergesWithModulus (partialSumSignedDigit thirdStream) (1 / 3) (fun p ↦ (p : ℕ)) := by
  rw [convergesWithModulus_iff]
  intro p n hn
  rw [← evalSignedDigit_thirdStream]
  refine (abs_evalSignedDigit_sub_partialSum_le thirdStream n).trans ?_
  refine zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) ?_
  omega

/-- Non-vacuity check: partial sums of `thirdStream` form a Cauchy sequence with modulus
`p ↦ (p : ℕ) + 1`. -/
theorem isCauchyModulus_thirdStream :
    IsCauchyModulus (partialSumSignedDigit thirdStream) (fun p ↦ (p : ℕ) + 1) := by
  rw [isCauchyModulus_iff]
  intro p m n hm hn
  have hm' : |evalSignedDigit thirdStream - partialSumSignedDigit thirdStream m| ≤
      (2 : ℝ) ^ (-((p : ℤ) + 1)) :=
    (abs_evalSignedDigit_sub_partialSum_le thirdStream m).trans
      (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega))
  have hn' : |evalSignedDigit thirdStream - partialSumSignedDigit thirdStream n| ≤
      (2 : ℝ) ^ (-((p : ℤ) + 1)) :=
    (abs_evalSignedDigit_sub_partialSum_le thirdStream n).trans
      (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega))
  have htri : |partialSumSignedDigit thirdStream m - partialSumSignedDigit thirdStream n| ≤
      |evalSignedDigit thirdStream - partialSumSignedDigit thirdStream m| +
        |evalSignedDigit thirdStream - partialSumSignedDigit thirdStream n| := by
    rw [abs_sub_comm (evalSignedDigit thirdStream)]
    exact abs_sub_le (partialSumSignedDigit thirdStream m) (evalSignedDigit thirdStream)
      (partialSumSignedDigit thirdStream n)
  have hadd : (2 : ℝ) ^ (-((p : ℤ) + 1)) + (2 : ℝ) ^ (-((p : ℤ) + 1)) =
      (2 : ℝ) ^ (-(p : ℤ)) := by
    rw [neg_add, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    norm_num
    ring
  linarith

/-- Negative check: the alternating sequence `(-1)^n` admits no Cauchy modulus. -/
theorem not_isCauchyModulus_alternating (M : ℕ+ → ℕ) :
    ¬ IsCauchyModulus (fun n : ℕ ↦ (-1 : ℝ) ^ n) M := by
  intro hc
  rw [isCauchyModulus_iff] at hc
  have h := hc 1 (M 1) (M 1 + 1) le_rfl (Nat.le_succ _)
  have hdiff : |(-1 : ℝ) ^ M 1 - (-1 : ℝ) ^ (M 1 + 1)| = 2 := by
    rw [pow_succ, show (-1 : ℝ) ^ M 1 - (-1 : ℝ) ^ M 1 * (-1) = 2 * (-1 : ℝ) ^ M 1 by ring,
      abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one]
    norm_num
  rw [hdiff] at h
  norm_num at h

/-- Negative check: `ConvergesWithModulus` fails for the wrong limit. -/
theorem not_convergesWithModulus_wrong_limit :
    ¬ ConvergesWithModulus (partialSumSignedDigit thirdStream) 0 (fun p ↦ (p : ℕ)) := by
  intro hc
  rw [convergesWithModulus_iff] at hc
  have h := hc 3 3 le_rfl
  have hbound : |(1 / 3 : ℝ) - partialSumSignedDigit thirdStream 3| ≤ (2 : ℝ) ^ (-(3 : ℤ)) := by
    rw [← evalSignedDigit_thirdStream]
    exact abs_evalSignedDigit_sub_partialSum_le thirdStream 3
  have htri : |(1 / 3 : ℝ)| ≤ |(1 / 3 : ℝ) - partialSumSignedDigit thirdStream 3| +
      |(0 : ℝ) - partialSumSignedDigit thirdStream 3| := by
    rw [abs_sub_comm (0 : ℝ)]
    simpa only [sub_zero] using
      abs_sub_le (1 / 3 : ℝ) (partialSumSignedDigit thirdStream 3) 0
  norm_num at h hbound htri
  linarith

/-- Negative check: `ConvergesWithModulus` fails when the modulus is too small even if the limit
is right. -/
theorem not_convergesWithModulus_too_fast_modulus :
    ¬ ConvergesWithModulus (fun n : ℕ ↦ (2 : ℝ) ^ (-(n : ℤ))) 0 (fun _ ↦ 0) := by
  intro hc
  rw [convergesWithModulus_iff] at hc
  have h := hc 1 0 le_rfl
  norm_num at h

end NonVacuity

end Papers.arxiv_2103_15702
