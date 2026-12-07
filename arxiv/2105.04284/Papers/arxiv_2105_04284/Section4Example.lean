module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sartaj Ul Hasan, Mohit Pal, Pantelimon
   Stanica, "Boomerang uniformity of a class of power maps", arXiv:2105.04284 (v3),
   https://arxiv.org/abs/2105.04284, DOI: https://doi.org/10.1007/s10623-021-00944-x. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2105_04284.Defs

import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Section 4 Concrete Example: $x \mapsto x^{45}$ on $\mathbb{F}_{2^8}$

This module formalizes the concluding-remarks example from Section 4 of Hasan, Pal, and Stănică:
the power map $x \mapsto x^{45}$ on $\mathbb{F}_{2^8}$ is not a permutation, is locally-APN, has
differential uniformity $14$, and has boomerang uniformity $2$.

The proof constructs a private concrete model of
$\mathbb{F}_{2^8} \cong \mathbb{F}_2[X]/(X^8 + X^4 + X^3 + X^2 + 1)$ over `Bool` tuples,
establishes its field axioms algebraically using $\mathbb{F}_2$-linearity of multiplication by $X$
together with finite kernel verification of multiplicative inverses, computes the $a = 1$
Difference Distribution Table (DDT) profile in a single $256$-element pass via a depth-$8$ binary
trie and a pigeonhole counting argument, deduces $\mathcal{B}_f(1, b) = \Delta_f(1, b)$ for all
$b \neq 0$ algebraically from the DDT, and transfers every property to `GaloisField 2 8` via
`FiniteField.ringEquivOfCardEq`. All results are proved unconditionally under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2105_04284.example_gf256_pow_fortyfive_bct_eq_ddt`: for $f(x) = x^{45}$ on
  `GaloisField 2 8`, $\mathcal{B}_f(a, b) = \Delta_f(a, b)$ for all $a, b \neq 0$.
- `Papers.arxiv_2105_04284.example_gf256_pow_fortyfive`: $x \mapsto x^{45}$ on
  `GaloisField 2 8` is not bijective, is locally-APN, has differential uniformity $14$, and has
  boomerang uniformity $2$.
- `Papers.arxiv_2105_04284.example_pow_fortyfive_of_card_256`: field-polymorphic corollary over
  any finite field $F$ with $\lvert F \rvert = 2^8$.

## Source correspondence

- `main.tex` line 455 (Section 4).

## Formalization notes

- None in this module.
-/

namespace Papers.arxiv_2105_04284

/-! ### Private Concrete Model of $\mathbb{F}_{2^8}$ -/

/-- Concrete elements of $\mathbb{F}_2[X]/(X^8 + X^4 + X^3 + X^2 + 1)$ represented by their eight
coefficient bits $b_0 + b_1 X + \dots + b_7 X^7$. -/
private structure GF256 where
  b0 : Bool
  b1 : Bool
  b2 : Bool
  b3 : Bool
  b4 : Bool
  b5 : Bool
  b6 : Bool
  b7 : Bool
  deriving DecidableEq

private def gfZero : GF256 :=
  ⟨false, false, false, false, false, false, false, false⟩

private def gfOne : GF256 :=
  ⟨true, false, false, false, false, false, false, false⟩

private def gfIsZero (a : GF256) : Bool :=
  !(a.b0 || a.b1 || a.b2 || a.b3 || a.b4 || a.b5 || a.b6 || a.b7)

private def gfIsOne (a : GF256) : Bool :=
  a.b0 && !(a.b1 || a.b2 || a.b3 || a.b4 || a.b5 || a.b6 || a.b7)

private def gfEq (a b : GF256) : Bool :=
  (a.b0 == b.b0) && (a.b1 == b.b1) && (a.b2 == b.b2) && (a.b3 == b.b3) &&
    (a.b4 == b.b4) && (a.b5 == b.b5) && (a.b6 == b.b6) && (a.b7 == b.b7)

private def gfAdd (a b : GF256) : GF256 :=
  ⟨xor a.b0 b.b0, xor a.b1 b.b1, xor a.b2 b.b2, xor a.b3 b.b3,
   xor a.b4 b.b4, xor a.b5 b.b5, xor a.b6 b.b6, xor a.b7 b.b7⟩

/-- Multiplication by $X$ modulo $X^8 + X^4 + X^3 + X^2 + 1$. -/
private def xtime (a : GF256) : GF256 :=
  ⟨a.b7, a.b0, xor a.b1 a.b7, xor a.b2 a.b7, xor a.b3 a.b7, a.b4, a.b5, a.b6⟩

/-- Frobenius squaring $a \mapsto a^2$ modulo $X^8 + X^4 + X^3 + X^2 + 1$. -/
private def gfSq (a : GF256) : GF256 :=
  ⟨xor (xor a.b0 a.b4) (xor a.b6 a.b7),
   a.b7,
   xor (xor a.b1 a.b4) (xor a.b5 a.b6),
   xor a.b4 a.b6,
   xor (xor a.b2 a.b4) (xor a.b5 a.b7),
   a.b5,
   xor (xor a.b3 a.b5) a.b6,
   a.b6⟩

private def gfMul (a b : GF256) : GF256 :=
  let t1 := xtime b
  let t2 := xtime t1
  let t3 := xtime t2
  let t4 := xtime t3
  let t5 := xtime t4
  let t6 := xtime t5
  let t7 := xtime t6
  let s0 := cond a.b0 b gfZero
  let s1 := cond a.b1 t1 gfZero
  let s2 := cond a.b2 t2 gfZero
  let s3 := cond a.b3 t3 gfZero
  let s4 := cond a.b4 t4 gfZero
  let s5 := cond a.b5 t5 gfZero
  let s6 := cond a.b6 t6 gfZero
  let s7 := cond a.b7 t7 gfZero
  gfAdd (gfAdd (gfAdd s0 s1) (gfAdd s2 s3)) (gfAdd (gfAdd s4 s5) (gfAdd s6 s7))

/-- Fast computation of $a^{254}$ in `GF256`, yielding $a^{-1}$ for $a \ne 0$ and $0$ for
$a = 0$. -/
private def gfInv (a : GF256) : GF256 :=
  let a2 := gfSq a
  let a3 := gfMul a2 a
  let a6 := gfSq a3
  let a12 := gfSq a6
  let a15 := gfMul a12 a3
  let a30 := gfSq a15
  let a60 := gfSq a30
  let a120 := gfSq a60
  let a127 := gfMul (gfMul a120 a6) a
  gfSq a127

private theorem gfIsZero_iff (a : GF256) : gfIsZero a = true ↔ a = gfZero := by
  cases a
  simp [gfIsZero, gfZero, and_assoc]

private theorem gfIsOne_iff (a : GF256) : gfIsOne a = true ↔ a = gfOne := by
  cases a
  simp [gfIsOne, gfOne, and_assoc]

private theorem gfEq_iff (a b : GF256) : gfEq a b = true ↔ a = b := by
  cases a; cases b
  simp [gfEq, and_assoc]

private theorem xor_interchange (a b c d : Bool) :
    xor (xor a b) (xor c d) = xor (xor a c) (xor b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

private theorem gfAdd_assoc (a b c : GF256) :
    gfAdd (gfAdd a b) c = gfAdd a (gfAdd b c) := by
  cases a; cases b; cases c
  simp only [gfAdd, Bool.xor_assoc]

private theorem gfAdd_comm (a b : GF256) : gfAdd a b = gfAdd b a := by
  cases a; cases b
  simp only [gfAdd, Bool.xor_comm]

private theorem gfZero_add (a : GF256) : gfAdd gfZero a = a := by
  cases a
  simp only [gfAdd, gfZero, Bool.false_xor]

private theorem gfAdd_zero (a : GF256) : gfAdd a gfZero = a := by
  cases a
  simp only [gfAdd, gfZero, Bool.xor_false]

private theorem gfAdd_self (a : GF256) : gfAdd a a = gfZero := by
  cases a
  simp only [gfAdd, gfZero, Bool.xor_self]

private local instance instZeroGF256 : Zero GF256 := ⟨gfZero⟩
private local instance instAddGF256 : Add GF256 := ⟨gfAdd⟩
private local instance instNegGF256 : Neg GF256 := ⟨id⟩
private local instance instSubGF256 : Sub GF256 := ⟨gfAdd⟩

private local instance instAddCommGroupGF256 : AddCommGroup GF256 where
  add_assoc := gfAdd_assoc
  zero_add := gfZero_add
  add_zero := gfAdd_zero
  add_comm := gfAdd_comm
  neg_add_cancel := gfAdd_self
  sub_eq_add_neg _ _ := rfl
  nsmul := nsmulRec
  zsmul := zsmulRec

private theorem gfAdd_eq (a b : GF256) : gfAdd a b = a + b := rfl

private theorem xtime_zero : xtime gfZero = gfZero := rfl

private theorem xtime_add (a b : GF256) : xtime (a + b) = xtime a + xtime b := by
  cases a; cases b
  simp only [HAdd.hAdd, Add.add, gfAdd, xtime, GF256.mk.injEq, true_and, and_true]
  exact ⟨xor_interchange .., xor_interchange .., xor_interchange ..⟩

private theorem xtime_iter_add (k : ℕ) (a b : GF256) :
    xtime^[k] (a + b) = xtime^[k] a + xtime^[k] b := by
  induction k generalizing a b with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply]
    rw [xtime_add, ih]

private theorem cond_xor (p q : Bool) (x : GF256) :
    cond (xor p q) x gfZero = cond p x gfZero + cond q x gfZero := by
  cases p <;> cases q <;> simp [HAdd.hAdd, Add.add, gfZero_add, gfAdd_zero, gfAdd_self]

private theorem cond_add (p : Bool) (x y : GF256) :
    cond p (x + y) gfZero = cond p x gfZero + cond p y gfZero := by
  cases p <;> simp [HAdd.hAdd, Add.add, gfZero_add]

private theorem xtime_cond (p : Bool) (x : GF256) :
    xtime (cond p x gfZero) = cond p (xtime x) gfZero := by
  cases p <;> simp [xtime_zero]

private theorem gfMul_add_left (a b c : GF256) :
    gfMul (a + b) c = gfMul a c + gfMul b c := by
  simp only [gfMul, gfAdd_eq]
  change (((cond (xor a.b0 b.b0) c gfZero + cond (xor a.b1 b.b1) (xtime c) gfZero) +
      (cond (xor a.b2 b.b2) (xtime (xtime c)) gfZero +
        cond (xor a.b3 b.b3) (xtime (xtime (xtime c))) gfZero)) +
    ((cond (xor a.b4 b.b4) (xtime (xtime (xtime (xtime c)))) gfZero +
        cond (xor a.b5 b.b5) (xtime (xtime (xtime (xtime (xtime c))))) gfZero) +
      (cond (xor a.b6 b.b6) (xtime (xtime (xtime (xtime (xtime (xtime c)))))) gfZero +
        cond (xor a.b7 b.b7) (xtime (xtime (xtime (xtime (xtime (xtime (xtime c)))))))
          gfZero))) = _
  simp only [cond_xor]
  abel

private theorem gfMul_add_right (a b c : GF256) :
    gfMul a (b + c) = gfMul a b + gfMul a c := by
  simp only [gfMul, gfAdd_eq, xtime_add, cond_add]
  abel

private theorem gfMul_xtime_right (a b : GF256) :
    gfMul a (xtime b) = xtime (gfMul a b) := by
  simp only [gfMul, gfAdd_eq, xtime_add, xtime_cond]

private def basisSum (a : GF256) : GF256 :=
  ((cond a.b0 gfOne gfZero + cond a.b1 (xtime gfOne) gfZero) +
    (cond a.b2 (xtime^[2] gfOne) gfZero + cond a.b3 (xtime^[3] gfOne) gfZero)) +
  ((cond a.b4 (xtime^[4] gfOne) gfZero + cond a.b5 (xtime^[5] gfOne) gfZero) +
    (cond a.b6 (xtime^[6] gfOne) gfZero + cond a.b7 (xtime^[7] gfOne) gfZero))

private theorem gfDecomp (a : GF256) : a = basisSum a := by
  cases a with
  | mk b0 b1 b2 b3 b4 b5 b6 b7 =>
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
      cases b4 <;> cases b5 <;> cases b6 <;> cases b7 <;> rfl

private theorem gfMul_one_left (a : GF256) : gfMul gfOne a = a := by
  simp only [gfMul, gfOne, gfAdd_eq, Bool.cond_true, Bool.cond_false]
  change (((a + 0) + (0 + 0)) + ((0 + 0) + (0 + 0))) = a
  abel

private theorem gfMul_one_right (a : GF256) : gfMul a gfOne = a :=
  (gfDecomp a).symm

private theorem xtime_eight_one :
    xtime^[8] gfOne = gfOne + xtime^[2] gfOne + xtime^[3] gfOne + xtime^[4] gfOne := rfl

private theorem xtime_eight_iter (k : ℕ) :
    xtime^[8] (xtime^[k] gfOne) =
      xtime^[k] gfOne + xtime^[2] (xtime^[k] gfOne) +
        xtime^[3] (xtime^[k] gfOne) + xtime^[4] (xtime^[k] gfOne) := by
  induction k with
  | zero => exact xtime_eight_one
  | succ k ih =>
    have hcomm : ∀ m x, xtime^[m] (xtime x) = xtime (xtime^[m] x) := fun m x ↦ by
      rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']
    have hstep : xtime^[k + 1] gfOne = xtime (xtime^[k] gfOne) :=
      Function.iterate_succ_apply' xtime k gfOne
    rw [hstep, hcomm 8, hcomm 2, hcomm 3, hcomm 4, ih]
    simp only [xtime_add]

private theorem xtime_eight (b : GF256) :
    xtime^[8] b = b + xtime^[2] b + xtime^[3] b + xtime^[4] b := by
  have hcond : ∀ (p : Bool) (k : ℕ),
      xtime^[8] (cond p (xtime^[k] gfOne) gfZero) =
        cond p (xtime^[k] gfOne) gfZero +
          xtime^[2] (cond p (xtime^[k] gfOne) gfZero) +
          xtime^[3] (cond p (xtime^[k] gfOne) gfZero) +
          xtime^[4] (cond p (xtime^[k] gfOne) gfZero) := by
    intro p k
    cases p
    · rfl
    · simpa using xtime_eight_iter k
  conv_lhs => rw [gfDecomp b]
  conv_rhs => rw [gfDecomp b]
  simp only [basisSum, xtime_iter_add]
  have h0 := hcond b.b0 0
  have h1 := hcond b.b1 1
  simp only [Function.iterate_zero_apply, Function.iterate_one] at h0 h1
  rw [h0, h1, hcond b.b2 2, hcond b.b3 3, hcond b.b4 4, hcond b.b5 5, hcond b.b6 6, hcond b.b7 7]
  abel

private theorem gfMul_xtime_left (a b : GF256) :
    gfMul (xtime a) b = xtime (gfMul a b) := by
  have hxa : xtime a =
      ⟨a.b7, a.b0, xor a.b1 a.b7, xor a.b2 a.b7, xor a.b3 a.b7, a.b4, a.b5, a.b6⟩ := rfl
  conv_lhs => rw [hxa]
  simp only [gfMul, gfAdd_eq, cond_xor, xtime_add, xtime_cond]
  have h8 : cond a.b7 (xtime (xtime (xtime (xtime (xtime (xtime (xtime (xtime b)))))))) gfZero =
      cond a.b7 b gfZero +
      cond a.b7 (xtime (xtime b)) gfZero +
      cond a.b7 (xtime (xtime (xtime b))) gfZero +
      cond a.b7 (xtime (xtime (xtime (xtime b)))) gfZero := by
    cases a.b7
    · rfl
    · simpa [Function.iterate_succ_apply'] using xtime_eight b
  rw [h8]
  abel

private theorem gfMul_xtime_iter_left (k : ℕ) (a b : GF256) :
    gfMul (xtime^[k] a) b = xtime^[k] (gfMul a b) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', gfMul_xtime_left, ih]

private theorem gfMul_xtime_iter_right (k : ℕ) (a b : GF256) :
    gfMul a (xtime^[k] b) = xtime^[k] (gfMul a b) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', gfMul_xtime_right, ih]

private theorem gfMul_zero_left (b : GF256) : gfMul gfZero b = gfZero := rfl

private theorem gfMul_zero_right (a : GF256) : gfMul a gfZero = gfZero := by
  simp only [gfMul, xtime_zero, Bool.cond_self]
  rfl

private theorem gfMul_comm (a b : GF256) : gfMul a b = gfMul b a := by
  have hcond : ∀ (p : Bool) (k : ℕ),
      gfMul (cond p (xtime^[k] gfOne) gfZero) b =
        gfMul b (cond p (xtime^[k] gfOne) gfZero) := by
    intro p k
    cases p
    · simp only [Bool.cond_false, gfMul_zero_left, gfMul_zero_right]
    · simp only [Bool.cond_true, gfMul_xtime_iter_left, gfMul_xtime_iter_right,
        gfMul_one_left, gfMul_one_right]
  conv_lhs => rw [gfDecomp a]
  conv_rhs => rw [gfDecomp a]
  simp only [basisSum, gfMul_add_left, gfMul_add_right]
  have h0 := hcond a.b0 0
  have h1 := hcond a.b1 1
  simp only [Function.iterate_zero_apply, Function.iterate_one] at h0 h1
  rw [h0, h1, hcond a.b2 2, hcond a.b3 3, hcond a.b4 4, hcond a.b5 5, hcond a.b6 6, hcond a.b7 7]

private theorem gfMul_assoc (a b c : GF256) :
    gfMul (gfMul a b) c = gfMul a (gfMul b c) := by
  have hcond : ∀ (p : Bool) (k : ℕ),
      gfMul (gfMul (cond p (xtime^[k] gfOne) gfZero) b) c =
        gfMul (cond p (xtime^[k] gfOne) gfZero) (gfMul b c) := by
    intro p k
    cases p
    · simp only [Bool.cond_false, gfMul_zero_left]
    · simp only [Bool.cond_true, gfMul_xtime_iter_left, gfMul_one_left]
  conv_lhs => rw [gfDecomp a]
  conv_rhs => rw [gfDecomp a]
  simp only [basisSum, gfMul_add_left]
  have h0 := hcond a.b0 0
  have h1 := hcond a.b1 1
  simp only [Function.iterate_zero_apply, Function.iterate_one] at h0 h1
  rw [h0, h1, hcond a.b2 2, hcond a.b3 3, hcond a.b4 4, hcond a.b5 5, hcond a.b6 6, hcond a.b7 7]

/-! ### Depth-8 Bit Tuples, Tree Traversals, and Field Structure on `GF256` -/

private abbrev BitTuple : ℕ → Type
  | 0 => Unit
  | n + 1 => Bool × BitTuple n

private local instance instDecidableEqBitTuple : ∀ n, DecidableEq (BitTuple n)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | n + 1 =>
    let _ := instDecidableEqBitTuple n
    inferInstanceAs (DecidableEq (Bool × BitTuple n))

private local instance instFintypeBitTuple : ∀ n, Fintype (BitTuple n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n + 1 =>
    let _ := instFintypeBitTuple n
    inferInstanceAs (Fintype (Bool × BitTuple n))

private def forallTuple : ∀ {n : ℕ}, (BitTuple n → Bool) → Bool
  | 0, p => p ()
  | _ + 1, p => forallTuple (fun xs ↦ p (false, xs)) && forallTuple (fun xs ↦ p (true, xs))

private def countTuple : ∀ {n : ℕ}, (BitTuple n → Bool) → ℕ
  | 0, p => cond (p ()) 1 0
  | _ + 1, p => countTuple (fun xs ↦ p (false, xs)) + countTuple (fun xs ↦ p (true, xs))

private def foldTuple : ∀ {n : ℕ} {α : Type}, (α → BitTuple n → α) → α → α
  | 0, _, f, acc => f acc ()
  | _ + 1, _, f, acc =>
    foldTuple (fun a xs ↦ f a (true, xs)) (foldTuple (fun a xs ↦ f a (false, xs)) acc)

private theorem forallTuple_eq_true :
    ∀ {n : ℕ} {p : BitTuple n → Bool}, forallTuple p = true → ∀ x : BitTuple n, p x = true
  | 0, _, h, () => h
  | _ + 1, p, h, (b, xs) => by
    simp only [forallTuple, Bool.and_eq_true] at h
    cases b
    · exact forallTuple_eq_true h.1 xs
    · exact forallTuple_eq_true h.2 xs

private theorem countTuple_eq_card :
    ∀ {n : ℕ} (p : BitTuple n → Bool),
      countTuple p = (Finset.univ.filter fun x : BitTuple n ↦ p x = true).card
  | 0, p => by
    simp only [countTuple, Finset.card_filter]
    change cond (p ()) 1 0 = ∑ x : Unit, if p x = true then 1 else 0
    rw [Fintype.sum_unique]
    cases p () <;> rfl
  | _ + 1, p => by
    simp only [countTuple, countTuple_eq_card, Finset.card_filter]
    change (∑ x, if p (false, x) = true then 1 else 0) +
        (∑ x, if p (true, x) = true then 1 else 0) =
      ∑ x : Bool × BitTuple _, if p x = true then 1 else 0
    rw [Fintype.sum_prod_type, Fintype.sum_bool, add_comm]

private def toTuple (a : GF256) : BitTuple 8 :=
  (a.b0, a.b1, a.b2, a.b3, a.b4, a.b5, a.b6, a.b7, ())

private def ofTuple (t : BitTuple 8) : GF256 :=
  let (b0, b1, b2, b3, b4, b5, b6, b7, ()) := t
  ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩

private theorem ofTuple_toTuple (a : GF256) : ofTuple (toTuple a) = a := by
  cases a; rfl

private theorem toTuple_ofTuple (t : BitTuple 8) : toTuple (ofTuple t) = t := by
  rcases t with ⟨b0, b1, b2, b3, b4, b5, b6, b7, ⟨⟩⟩
  rfl

private def equivBitTuple : GF256 ≃ BitTuple 8 where
  toFun := toTuple
  invFun := ofTuple
  left_inv := ofTuple_toTuple
  right_inv := toTuple_ofTuple

private theorem toTuple_injective : Function.Injective toTuple :=
  equivBitTuple.injective

private local instance instFintypeGF256 : Fintype GF256 :=
  Fintype.ofEquiv (BitTuple 8) equivBitTuple.symm

private theorem card_bitTuple : ∀ n : ℕ, Fintype.card (BitTuple n) = 2 ^ n
  | 0 => rfl
  | n + 1 => by
    change Fintype.card (Bool × BitTuple n) = 2 ^ (n + 1)
    rw [Fintype.card_prod, Fintype.card_bool, card_bitTuple n, pow_succ']

private theorem card_gf256 : Fintype.card GF256 = 256 := by
  rw [Fintype.card_congr equivBitTuple, card_bitTuple]
  norm_num

private theorem gfInv_check :
    forallTuple (n := 8) (fun t ↦
      let a := ofTuple t
      gfIsZero a || gfIsOne (gfMul a (gfInv a))) = true := by
  decide

private theorem gfSq_check :
    forallTuple (n := 8) (fun t ↦
      let a := ofTuple t
      gfEq (gfSq a) (gfMul a a)) = true := by
  decide

private theorem gfMul_inv_cancel (a : GF256) (ha : a ≠ gfZero) :
    gfMul a (gfInv a) = gfOne := by
  have h := forallTuple_eq_true gfInv_check (toTuple a)
  dsimp only at h
  rw [ofTuple_toTuple a] at h
  simp only [Bool.or_eq_true, gfIsZero_iff, gfIsOne_iff] at h
  exact h.resolve_left ha

private local instance instFieldGF256 : Field GF256 where
  mul := gfMul
  one := gfOne
  inv := gfInv
  mul_assoc := gfMul_assoc
  one_mul := gfMul_one_left
  mul_one := gfMul_one_right
  left_distrib := gfMul_add_right
  right_distrib := gfMul_add_left
  zero_mul := gfMul_zero_left
  mul_zero := gfMul_zero_right
  mul_comm := gfMul_comm
  exists_pair_ne := ⟨gfZero, gfOne, by decide⟩
  mul_inv_cancel a ha := gfMul_inv_cancel a ha
  inv_zero := rfl
  nnqsmul := _
  nnqsmul_def := fun _ _ ↦ rfl
  qsmul := _
  qsmul_def := fun _ _ ↦ rfl

private local instance instCharPGF256 : CharP GF256 2 := by
  refine CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero ?_
  change gfAdd gfOne gfOne = gfZero
  decide

private theorem gfMul_eq (a b : GF256) : gfMul a b = a * b := rfl

private theorem gfSq_eq (a : GF256) : gfSq a = a * a := by
  have h := forallTuple_eq_true gfSq_check (toTuple a)
  dsimp only at h
  rw [ofTuple_toTuple a, gfEq_iff] at h
  exact h

/-! ### Depth-8 Binary Trie for Single-Pass Image Cardinality -/

private inductive BitTree : ℕ → Type
  | leaf : Bool → BitTree 0
  | node {n : ℕ} : BitTree n → BitTree n → BitTree (n + 1)

private def BitTree.empty : (n : ℕ) → BitTree n
  | 0 => .leaf false
  | n + 1 => .node (empty n) (empty n)

private def BitTree.set : {n : ℕ} → BitTree n → BitTuple n → BitTree n
  | 0, .leaf _, () => .leaf true
  | _ + 1, .node l r, (false, bs) => .node (l.set bs) r
  | _ + 1, .node l r, (true, bs) => .node l (r.set bs)

private def BitTree.union : {n : ℕ} → BitTree n → BitTree n → BitTree n
  | 0, .leaf a, .leaf b => .leaf (a || b)
  | _ + 1, .node l1 r1, .node l2 r2 => .node (l1.union l2) (r1.union r2)

private def BitTree.mem : {n : ℕ} → BitTree n → BitTuple n → Bool
  | 0, .leaf b, () => b
  | _ + 1, .node l _, (false, bs) => l.mem bs
  | _ + 1, .node _ r, (true, bs) => r.mem bs

private def BitTree.count : {n : ℕ} → BitTree n → ℕ
  | 0, .leaf b => cond b 1 0
  | _ + 1, .node l r => l.count + r.count

private def unionTuple : ∀ {n : ℕ}, (BitTuple n → BitTree 8) → BitTree 8
  | 0, f => f ()
  | _ + 1, f => (unionTuple (fun xs ↦ f (false, xs))).union (unionTuple (fun xs ↦ f (true, xs)))

private theorem BitTree.mem_empty :
    ∀ {n : ℕ} (x : BitTuple n), (BitTree.empty n).mem x = false
  | 0, () => rfl
  | _ + 1, (false, bs) => BitTree.mem_empty bs
  | _ + 1, (true, bs) => BitTree.mem_empty bs

private theorem BitTree.mem_union :
    ∀ {n : ℕ} (t1 t2 : BitTree n) (y : BitTuple n),
      (t1.union t2).mem y = (t1.mem y || t2.mem y)
  | 0, .leaf _, .leaf _, () => rfl
  | _ + 1, .node l1 _, .node l2 _, (false, ys) => BitTree.mem_union l1 l2 ys
  | _ + 1, .node _ r1, .node _ r2, (true, ys) => BitTree.mem_union r1 r2 ys

private theorem BitTree.mem_set_iff :
    ∀ {n : ℕ} (t : BitTree n) (x y : BitTuple n),
      (t.set x).mem y = true ↔ y = x ∨ t.mem y = true
  | 0, .leaf _, (), () => by simp [BitTree.set, BitTree.mem]
  | _ + 1, .node l r, (false, xs), (false, ys) => by
    simp [BitTree.set, BitTree.mem, BitTree.mem_set_iff l xs ys]
  | _ + 1, .node l r, (false, xs), (true, ys) => by
    simp [BitTree.set, BitTree.mem]
  | _ + 1, .node l r, (true, xs), (false, ys) => by
    simp [BitTree.set, BitTree.mem]
  | _ + 1, .node l r, (true, xs), (true, ys) => by
    simp [BitTree.set, BitTree.mem, BitTree.mem_set_iff r xs ys]

private theorem BitTree.count_eq_card :
    ∀ {n : ℕ} (t : BitTree n),
      t.count = (Finset.univ.filter fun x : BitTuple n ↦ t.mem x = true).card
  | 0, .leaf b => by
    cases b
    · simp [BitTree.count, BitTree.mem]
    · simp [BitTree.count, BitTree.mem]
  | _ + 1, .node l r => by
    simp only [BitTree.count, BitTree.count_eq_card l, BitTree.count_eq_card r,
      Finset.card_filter]
    change (∑ x, if l.mem x = true then 1 else 0) +
        (∑ x, if r.mem x = true then 1 else 0) =
      ∑ p : Bool × BitTuple _, if (BitTree.node l r).mem p = true then 1 else 0
    rw [Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
    rfl

private theorem BitTree.mem_foldTuple_set :
    ∀ {n : ℕ} (g : BitTuple n → BitTuple 8) (t : BitTree 8) (y : BitTuple 8),
      (foldTuple (fun acc x ↦ acc.set (g x)) t).mem y = true ↔
        (∃ x : BitTuple n, g x = y) ∨ t.mem y = true
  | 0, g, t, y => by
    rw [foldTuple, BitTree.mem_set_iff]
    exact ⟨fun h ↦ h.imp (fun hx ↦ ⟨(), hx.symm⟩) id,
      fun h ↦ h.imp (fun ⟨(), hx⟩ ↦ hx.symm) id⟩
  | _ + 1, g, t, y => by
    simp only [foldTuple, BitTree.mem_foldTuple_set]
    constructor
    · rintro (⟨xs, h⟩ | ⟨xs, h⟩ | ht)
      · exact Or.inl ⟨(true, xs), h⟩
      · exact Or.inl ⟨(false, xs), h⟩
      · exact Or.inr ht
    · rintro (⟨⟨b, xs⟩, h⟩ | ht)
      · cases b
        · exact Or.inr (Or.inl ⟨xs, h⟩)
        · exact Or.inl ⟨xs, h⟩
      · exact Or.inr (Or.inr ht)

private theorem BitTree.mem_unionTuple :
    ∀ {n : ℕ} (f : BitTuple n → BitTree 8) (y : BitTuple 8),
      (unionTuple f).mem y = true ↔ ∃ x : BitTuple n, (f x).mem y = true
  | 0, f, y => ⟨fun h ↦ ⟨(), h⟩, fun ⟨(), h⟩ ↦ h⟩
  | _ + 1, f, y => by
    simp only [unionTuple, BitTree.mem_union, Bool.or_eq_true, BitTree.mem_unionTuple]
    constructor
    · rintro (⟨xs, h⟩ | ⟨xs, h⟩)
      · exact ⟨(false, xs), h⟩
      · exact ⟨(true, xs), h⟩
    · rintro ⟨⟨b, xs⟩, h⟩
      cases b
      · exact Or.inl ⟨xs, h⟩
      · exact Or.inr ⟨xs, h⟩

private def ofTwoNibbles (hi lo : BitTuple 4) : GF256 :=
  let (b0, b1, b2, b3, ()) := hi
  let (b4, b5, b6, b7, ()) := lo
  ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩

/-! ### Fast Power Map $x \mapsto x^{45}$ and Single-Pass DDT Computation on `GF256` -/

private def pow45 (x : GF256) : GF256 :=
  let x2 := gfSq x
  let x4 := gfSq x2
  let x5 := gfMul x4 x
  let x8 := gfSq x4
  let x13 := gfMul x8 x5
  let x16 := gfSq x8
  let x32 := gfSq x16
  gfMul x32 x13

private theorem pow45_eq (x : GF256) : x ^ 45 = pow45 x := by
  simp only [pow45, gfSq_eq, gfMul_eq]
  ring

private def d1Pow45 (x : GF256) : GF256 :=
  gfAdd (pow45 (gfAdd x gfOne)) (pow45 x)

private theorem derivative_pow45_eq (x : GF256) :
    derivative (fun z : GF256 ↦ z ^ 45) 1 x = d1Pow45 x := by
  rw [derivative_apply_charTwo, pow45_eq, pow45_eq]
  rfl

private def d1ImageTree : BitTree 8 :=
  unionTuple (n := 4) fun hi ↦
    foldTuple (n := 4)
      (fun acc lo ↦ acc.set (toTuple (d1Pow45 (ofTwoNibbles hi lo))))
      (BitTree.empty 8)

private theorem count_d1Zero_tuple :
    countTuple (n := 8) (fun t ↦ gfIsZero (d1Pow45 (ofTuple t))) = 14 := by
  decide

private theorem pow45_eq_one_on_d1Zero_tuple :
    forallTuple (n := 8) (fun t ↦
      let x := ofTuple t
      !gfIsZero (d1Pow45 x) || gfIsOne (pow45 x)) = true := by
  decide

private theorem count_d1ImageTree : d1ImageTree.count = 122 := by
  decide

private theorem ddtEntry_pow45_one_zero :
    ddtEntry (fun x : GF256 ↦ x ^ 45) 1 0 = 14 := by
  rw [ddtEntry_eq_card_filter]
  have hcard : (Finset.univ.filter fun x : GF256 ↦
      derivative (fun z : GF256 ↦ z ^ 45) 1 x = 0).card =
      (Finset.univ.filter fun t : BitTuple 8 ↦ gfIsZero (d1Pow45 (ofTuple t)) = true).card := by
    refine Finset.card_bij (fun x _ ↦ toTuple x) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, derivative_pow45_eq] at hx ⊢
      rw [ofTuple_toTuple x, gfIsZero_iff]
      exact hx
    · intro x _ y _ hxy
      exact toTuple_injective hxy
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, gfIsZero_iff] at ht
      refine ⟨ofTuple t, ?_, toTuple_ofTuple t⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, derivative_pow45_eq]
      exact ht
  rw [hcard, ← countTuple_eq_card, count_d1Zero_tuple]

private theorem pow45_eq_one_of_d1_eq_zero {x : GF256} (hx : d1Pow45 x = 0) :
    x ^ 45 = 1 := by
  have h := forallTuple_eq_true pow45_eq_one_on_d1Zero_tuple (toTuple x)
  dsimp only at h
  rw [ofTuple_toTuple x] at h
  simp only [Bool.or_eq_true, Bool.not_eq_true', gfIsOne_iff] at h
  have h0 : gfIsZero (d1Pow45 x) = true := (gfIsZero_iff (d1Pow45 x)).mpr hx
  rw [pow45_eq]
  exact h.resolve_left (by simp [h0])

private theorem card_image_d1Pow45 :
    (Finset.univ.image d1Pow45).card = 122 := by
  have hbij : (Finset.univ.image d1Pow45).card =
      (Finset.univ.filter fun y : BitTuple 8 ↦ d1ImageTree.mem y = true).card := by
    refine Finset.card_bij (fun x _ ↦ toTuple x) ?_ ?_ ?_
    · intro b hb
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hb
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [d1ImageTree, BitTree.mem_unionTuple]
      cases x with
      | mk b0 b1 b2 b3 b4 b5 b6 b7 =>
        refine ⟨(b0, b1, b2, b3, ()), ?_⟩
        rw [BitTree.mem_foldTuple_set]
        exact Or.inl ⟨(b4, b5, b6, b7, ()), rfl⟩
    · intro x _ y _ hxy
      exact toTuple_injective hxy
    · intro y hy
      have hy' : d1ImageTree.mem y = true := (Finset.mem_filter.mp hy).2
      rw [d1ImageTree, BitTree.mem_unionTuple] at hy'
      obtain ⟨hi, hhi⟩ := hy'
      rw [BitTree.mem_foldTuple_set, BitTree.mem_empty] at hhi
      rcases hhi with ⟨lo, rfl⟩ | hbot
      · exact ⟨d1Pow45 (ofTwoNibbles hi lo),
          Finset.mem_image.mpr ⟨ofTwoNibbles hi lo, Finset.mem_univ _, rfl⟩, rfl⟩
      · cases hbot
  rw [hbij, ← BitTree.count_eq_card, count_d1ImageTree]

private theorem ddtEntry_pow45_one_eq_two_of_mem_image {b : GF256}
    (hb0 : b ≠ 0) (hb : b ∈ Finset.univ.image d1Pow45) :
    ddtEntry (fun x : GF256 ↦ x ^ 45) 1 b = 2 := by
  let I : Finset GF256 := (Finset.univ.image d1Pow45).erase 0
  have h0mem : (0 : GF256) ∈ Finset.univ.image d1Pow45 := by
    have hpos : 0 < (Finset.univ.filter fun x : GF256 ↦
        derivative (fun z : GF256 ↦ z ^ 45) 1 x = 0).card := by
      rw [← ddtEntry_eq_card_filter, ddtEntry_pow45_one_zero]
      omega
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, derivative_pow45_eq] at hx
    exact Finset.mem_image.mpr ⟨x, Finset.mem_univ x, hx⟩
  have hIcard : I.card = 121 := by
    rw [Finset.card_erase_of_mem h0mem, card_image_d1Pow45]
  have hge2 : ∀ c ∈ I, 2 ≤ ddtEntry (fun x : GF256 ↦ x ^ 45) 1 c := by
    intro c hc
    have hc_img : c ∈ Finset.univ.image d1Pow45 := Finset.mem_of_mem_erase hc
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hc_img
    have hpos : 0 < ddtEntry (fun z : GF256 ↦ z ^ 45) 1 (d1Pow45 x) := by
      rw [ddtEntry_eq_card_filter]
      refine Finset.card_pos.mpr ⟨x, ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, derivative_pow45_eq]
    have heven := even_ddtEntry (fun z : GF256 ↦ z ^ 45)
      (one_ne_zero : (1 : GF256) ≠ 0) (d1Pow45 x)
    rcases heven with ⟨k, hk⟩
    omega
  have hzero_outside : ∀ c : GF256, c ∉ Finset.univ.image d1Pow45 →
      ddtEntry (fun x : GF256 ↦ x ^ 45) 1 c = 0 := by
    intro c hc
    rw [ddtEntry_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _ hx
    rw [derivative_pow45_eq] at hx
    exact hc (Finset.mem_image.mpr ⟨x, Finset.mem_univ x, hx⟩)
  have hsum_all : ∑ c : GF256, ddtEntry (fun x : GF256 ↦ x ^ 45) 1 c = 256 := by
    rw [sum_ddtEntry_eq_card, card_gf256]
  have hsum_img : ∑ c ∈ Finset.univ.image d1Pow45, ddtEntry (fun x : GF256 ↦ x ^ 45) 1 c = 256 := by
    rw [← hsum_all]
    exact Finset.sum_subset (Finset.subset_univ _) (fun c _ hc ↦ hzero_outside c hc)
  have hsum_I : ∑ c ∈ I, ddtEntry (fun x : GF256 ↦ x ^ 45) 1 c = ∑ _c ∈ I, 2 := by
    have hsplit : ddtEntry (fun x : GF256 ↦ x ^ 45) 1 0 +
        ∑ c ∈ I, ddtEntry (fun x : GF256 ↦ x ^ 45) 1 c =
        ∑ c ∈ Finset.univ.image d1Pow45, ddtEntry (fun x : GF256 ↦ x ^ 45) 1 c :=
      Finset.add_sum_erase (Finset.univ.image d1Pow45)
        (fun c ↦ ddtEntry (fun x : GF256 ↦ x ^ 45) 1 c) h0mem
    rw [ddtEntry_pow45_one_zero, hsum_img] at hsplit
    simp only [Finset.sum_const, smul_eq_mul, hIcard]
    omega
  exact ((Finset.sum_eq_sum_iff_of_le hge2).mp hsum_I.symm b
    (Finset.mem_erase.mpr ⟨hb0, hb⟩)).symm

private theorem ddtEntry_pow45_one_le_two {b : GF256} (hb : b ≠ 0) :
    ddtEntry (fun x : GF256 ↦ x ^ 45) 1 b ≤ 2 := by
  by_cases hmem : b ∈ Finset.univ.image d1Pow45
  · exact le_of_eq (ddtEntry_pow45_one_eq_two_of_mem_image hb hmem)
  · rw [ddtEntry_eq_card_filter, Finset.card_eq_zero.mpr]
    · omega
    · rw [Finset.filter_eq_empty_iff]
      intro x _ hx
      rw [derivative_pow45_eq] at hx
      exact hmem (Finset.mem_image.mpr ⟨x, Finset.mem_univ x, hx⟩)

private theorem ddtEntry_pow45_one_one :
    ddtEntry (fun x : GF256 ↦ x ^ 45) 1 1 = 2 := by
  apply ddtEntry_pow45_one_eq_two_of_mem_image one_ne_zero
  refine Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, ?_⟩
  rw [← derivative_pow45_eq, derivative_apply_charTwo]
  simp

/-! ### Algebraic Proof of $\mathcal{B}_f(1, b) = \Delta_f(1, b)$ on `GF256` -/

private theorem bct_sol_eq_add_one {x y b : GF256} (hb : b ≠ 0)
    (h1 : x ^ 45 + y ^ 45 = b) (h2 : (x + 1) ^ 45 + (y + 1) ^ 45 = b) :
    y = x + 1 := by
  have hd : d1Pow45 x = d1Pow45 y := by
    rw [← derivative_pow45_eq, ← derivative_pow45_eq,
      derivative_apply_charTwo, derivative_apply_charTwo]
    have hsum : ((x + 1) ^ 45 + x ^ 45) + ((y + 1) ^ 45 + y ^ 45) = 0 := by
      have hrearr : ((x + 1) ^ 45 + x ^ 45) + ((y + 1) ^ 45 + y ^ 45) =
          (x ^ 45 + y ^ 45) + ((x + 1) ^ 45 + (y + 1) ^ 45) := by abel
      rw [hrearr, h1, h2, CharTwo.add_self_eq_zero]
    exact CharTwo.add_eq_zero.mp hsum
  by_cases h0 : d1Pow45 x = 0
  · have hx1 : x ^ 45 = 1 := pow45_eq_one_of_d1_eq_zero h0
    have hy1 : y ^ 45 = 1 := pow45_eq_one_of_d1_eq_zero (hd.symm.trans h0)
    rw [hx1, hy1, CharTwo.add_self_eq_zero] at h1
    exact absurd h1.symm hb
  · let F : Finset GF256 := Finset.univ.filter fun z : GF256 ↦ d1Pow45 z = d1Pow45 x
    have hxF : x ∈ F := by simp [F]
    have hx1F : x + 1 ∈ F := by
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, ← derivative_pow45_eq]
      exact derivative_add_right (fun z : GF256 ↦ z ^ 45) 1 x
    have hyF : y ∈ F := by simp [F, hd.symm]
    have hne : x ≠ x + 1 := by
      intro heq
      have : (0 : GF256) = 1 := by simpa using congrArg (fun z ↦ z + x) heq
      exact zero_ne_one this
    have hsub : ({x, x + 1} : Finset GF256) ⊆ F := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hxF
      · exact hx1F
    have hFcard : F.card ≤ 2 := by
      have hEq : F.card = ddtEntry (fun z : GF256 ↦ z ^ 45) 1 (d1Pow45 x) := by
        rw [ddtEntry_eq_card_filter]
        apply congrArg Finset.card
        ext z
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, derivative_pow45_eq]
      rw [hEq]
      exact ddtEntry_pow45_one_le_two h0
    have hpairCard : ({x, x + 1} : Finset GF256).card = 2 := Finset.card_pair hne
    have hFeq : ({x, x + 1} : Finset GF256) = F :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    have hyPair : y ∈ ({x, x + 1} : Finset GF256) := hFeq.symm ▸ hyF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hyPair
    rcases hyPair with rfl | rfl
    · rw [CharTwo.add_self_eq_zero] at h1
      exact absurd h1.symm hb
    · rfl

private theorem bctEntry_pow45_one_eq_ddtEntry {b : GF256} (hb : b ≠ 0) :
    bctEntry (fun x : GF256 ↦ x ^ 45) 1 b = ddtEntry (fun x : GF256 ↦ x ^ 45) 1 b := by
  rw [bctEntry_eq_card_add_charTwo, ddtEntry_def]
  refine Nat.card_congr ?_
  refine
    { toFun := fun p ↦ ⟨p.1.1, ?_⟩
      invFun := fun x ↦ ⟨(x.1, x.1 + 1), ?_, ?_⟩
      left_inv := fun p ↦ ?_
      right_inv := fun x ↦ rfl }
  · have hy : p.1.2 = p.1.1 + 1 := bct_sol_eq_add_one hb p.2.1 p.2.2
    rw [derivative_apply_charTwo, add_comm, ← hy]
    exact p.2.1
  · have hx := x.2
    rw [derivative_apply_charTwo, add_comm] at hx
    exact hx
  · have hx := x.2
    rw [derivative_apply_charTwo] at hx
    have h11 : x.1 + 1 + 1 = x.1 := by
      rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
    rw [h11]
    exact hx
  · apply Subtype.ext
    apply Prod.ext
    · rfl
    · exact (bct_sol_eq_add_one hb p.2.1 p.2.2).symm

private def zetaWitness : GF256 :=
  ⟨false, true, false, true, false, false, false, false⟩

private theorem zetaWitness_ne_one : zetaWitness ≠ 1 := by
  decide

private theorem zetaWitness_pow45 : zetaWitness ^ 45 = 1 := by
  rw [pow45_eq]
  exact (gfIsOne_iff (pow45 zetaWitness)).mp (by decide)

private noncomputable def gf256EquivGaloisField : GF256 ≃+* GaloisField 2 8 :=
  let _ : Fintype (GaloisField 2 8) := Fintype.ofFinite (GaloisField 2 8)
  FiniteField.ringEquivOfCardEq (by
    rw [card_gf256, ← Nat.card_eq_fintype_card, GaloisField.card 2 8 (by norm_num)]
    norm_num)

/-! ### Public Theorems on `GaloisField 2 8` -/

public section

/-- For the power map $f(x) = x^{45}$ on $\mathbb{F}_{2^8}$, every nonzero entry of the Boomerang
Connectivity Table equals the corresponding entry of the Difference Distribution Table:
$\mathcal{B}_f(a, b) = \Delta_f(a, b)$ for all $a, b \in \mathbb{F}_{2^8}^*$. -/
theorem example_gf256_pow_fortyfive_bct_eq_ddt {a b : GaloisField 2 8}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    bctEntry (fun x : GaloisField 2 8 ↦ x ^ 45) a b =
      ddtEntry (fun x : GaloisField 2 8 ↦ x ^ 45) a b := by
  rw [bctEntry_pow_eq_bctEntry_one 45 ha b, ddtEntry_pow_eq_ddtEntry_one 45 ha b]
  let e := gf256EquivGaloisField
  let c : GF256 := e.symm (b / a ^ 45)
  have hc : c ≠ 0 := by
    intro h0
    have hdiv : b / a ^ 45 = 0 := by
      have := congrArg e h0
      simpa [c] using this
    exact (div_ne_zero hb (pow_ne_zero 45 ha)) hdiv
  have h1 : bctEntry (fun x : GaloisField 2 8 ↦ x ^ 45) 1 (b / a ^ 45) =
      bctEntry (fun x : GF256 ↦ x ^ 45) 1 c := by
    have h := Function.boomerangTableCount_pow_ringEquiv e 45 1 c
    simpa [c] using h
  have h2 : ddtEntry (fun x : GaloisField 2 8 ↦ x ^ 45) 1 (b / a ^ 45) =
      ddtEntry (fun x : GF256 ↦ x ^ 45) 1 c := by
    have h := Function.diffTableCount_pow_ringEquiv e 45 1 c
    simpa [c] using h
  rw [h1, h2]
  exact bctEntry_pow45_one_eq_ddtEntry hc

/-- The power map $x \mapsto x^{45}$ on $\mathbb{F}_{2^8}$ is not bijective, is locally-APN, has
differential uniformity $14$, and has boomerang uniformity $2$. -/
theorem example_gf256_pow_fortyfive :
    ¬ Function.Bijective (fun x : GaloisField 2 8 ↦ x ^ 45) ∧
      IsLocallyAPN (fun x : GaloisField 2 8 ↦ x ^ 45) ∧
      diffUniformity (fun x : GaloisField 2 8 ↦ x ^ 45) = 14 ∧
      boomerangUniformity (fun x : GaloisField 2 8 ↦ x ^ 45) = 2 := by
  let e := gf256EquivGaloisField
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hbij
    have hpow : (e zetaWitness) ^ 45 = (e 1) ^ 45 := by
      rw [← map_pow, ← map_pow, zetaWitness_pow45, one_pow]
    have heq : e zetaWitness = e 1 := hbij.1 hpow
    exact zetaWitness_ne_one (e.injective heq)
  · have hloc : IsLocallyAPN (fun x : GaloisField 2 8 ↦ x ^ 45) ↔
        IsLocallyAPN (fun x : GF256 ↦ x ^ 45) :=
      Function.isLocallyAPN_pow_ringEquiv e 45
    rw [hloc, isLocallyAPN_iff]
    intro b hb0 _
    exact ddtEntry_pow45_one_le_two hb0
  · have hdu : diffUniformity (fun x : GaloisField 2 8 ↦ x ^ 45) =
        diffUniformity (fun x : GF256 ↦ x ^ 45) :=
      Function.differentialUniformity_pow_ringEquiv e 45
    rw [hdu]
    refine le_antisymm ?_ ?_
    · rw [diffUniformity_pow_le_iff]
      intro b
      by_cases hb : b = 0
      · rw [hb, ddtEntry_pow45_one_zero]
      · exact (ddtEntry_pow45_one_le_two hb).trans (by omega)
    · rw [← ddtEntry_pow45_one_zero]
      exact ddtEntry_le_diffUniformity (fun x : GF256 ↦ x ^ 45) one_ne_zero 0
  · have hbu : boomerangUniformity (fun x : GaloisField 2 8 ↦ x ^ 45) =
        boomerangUniformity (fun x : GF256 ↦ x ^ 45) :=
      Function.boomerangUniformity_pow_ringEquiv e 45
    rw [hbu]
    refine le_antisymm ?_ ?_
    · rw [boomerangUniformity_pow_le_iff]
      intro b hb
      rw [bctEntry_pow45_one_eq_ddtEntry hb]
      exact ddtEntry_pow45_one_le_two hb
    · rw [← ddtEntry_pow45_one_one, ← bctEntry_pow45_one_eq_ddtEntry one_ne_zero]
      exact bctEntry_le_boomerangUniformity (fun x : GF256 ↦ x ^ 45) one_ne_zero one_ne_zero

/-- For any finite field $F$ with $\lvert F \rvert = 2^8$, the power map $x \mapsto x^{45}$ is not
bijective, is locally-APN, has differential uniformity $14$, and has boomerang uniformity $2$. -/
theorem example_pow_fortyfive_of_card_256 {F : Type*} [Field F] [Finite F]
    (hcard : Nat.card F = 2 ^ 8) :
    ¬ Function.Bijective (fun x : F ↦ x ^ 45) ∧
      IsLocallyAPN (fun x : F ↦ x ^ 45) ∧
      diffUniformity (fun x : F ↦ x ^ 45) = 14 ∧
      boomerangUniformity (fun x : F ↦ x ^ 45) = 2 := by
  let e : F ≃+* GaloisField 2 8 :=
    let _ : Fintype F := Fintype.ofFinite F
    let _ : Fintype (GaloisField 2 8) := Fintype.ofFinite (GaloisField 2 8)
    FiniteField.ringEquivOfCardEq (by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard,
        GaloisField.card 2 8 (by norm_num)])
  obtain ⟨hbij, hloc, hdu, hbu⟩ := example_gf256_pow_fortyfive
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hf
    apply hbij
    have hcomp : (fun x : GaloisField 2 8 ↦ x ^ 45) =
        e ∘ (fun x : F ↦ x ^ 45) ∘ e.symm := by
      ext y
      simp only [Function.comp_apply, map_pow, e.apply_symm_apply]
    rw [hcomp]
    exact e.bijective.comp (hf.comp e.symm.bijective)
  · exact (Function.isLocallyAPN_pow_ringEquiv e 45).mp hloc
  · exact (Function.differentialUniformity_pow_ringEquiv e 45).symm.trans hdu
  · exact (Function.boomerangUniformity_pow_ringEquiv e 45).symm.trans hbu

end

end Papers.arxiv_2105_04284
