module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seong-Joon Park, Yongwoo Lee, Jong-Seon No,
   "Iterative DNA Coding Scheme With GC Balance and Run-Length Constraints Using a Greedy
   Algorithm", arXiv:2103.03540 (v3), https://arxiv.org/abs/2103.03540, DOI:
   https://doi.org/10.23919/JCN.2022.000008. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_03540.GCBalanceProb
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Theorem 2, Table 4 Minimum $\alpha$ Thresholds, and Table 6 Iteration Summary

This module formalizes the computable polynomial evaluation bridge, algebraic threshold
equivalences, **Theorem 2** (`main.tex:870–891`), **Table 4** (`main.tex:811–823`), and
**Table 6** (`main.tex:1008–1024`) of Seong-Joon Park, Yongwoo Lee, and Jong-Seon No, *"Iterative
DNA Coding Scheme With GC Balance and Run-Length Constraints Using a Greedy Algorithm"*
(`arXiv:2103.03540v3`):

1. **Computable list-convolution bridge**:
   - Exact coefficient-list arithmetic (`polyAddNat`, `polyScaleAddNat`, `polyMulNat`,
     `polyPowNat`, `windowSumNat`, `singleIterGCNumerator`) proved equal to `Polynomial ℚ`
     coefficients of `strandGCDistPoly n` and `exactStrandGCDistPoly 200`.
2. **Theorem 2 (`main.tex:870–891`)**:
   - Algebraic threshold equivalence `one_sub_pow_four_ge_iff_real`:
     $1 - (1 - p)^4 \ge 1 - \epsilon \iff p \ge 1 - \epsilon^{1/4}$.
   - `thm_randomization_gc_balance_200`: for $n = 200, I = 4$, every $\alpha \ge 0.05$ achieves
     $p(\alpha, 200) \ge 9 / 10$ and $p_{GC}(\alpha, 200, 4) \ge 1 - 10^{-4}$ (with sharpness at
     $\alpha = 0.045$ and $\alpha = 0.04$).
   - `thm_randomization_gc_balance_200_prob`: the same $n = 200, I = 4, \alpha \ge 0.05$ bound
     proved directly on the canonical uniform probability space `Fin 4 → Fin 34 → Fin 2048` for
     exact length-$200$ strands `strandPrefix 200`.
3. **Table 4 (`main.tex:811–823`) and Table 6 (`main.tex:1008–1024`)**:
   - Uncentered literal Eq. (3)–(4) bounds `table4_min_alpha_I4`, `table4_min_alpha_I8`, and
     decimal-place sharpness `table4_min_alpha_sharp` for $n \in \{150, 200, 250, 300\}$.
   - Explicit disproof and sharp repair for $n = 100$ under the literal Eq. (3)–(4) polynomial
     (`table4_n100_literal_disproof`, `table4_n100_literal_repair`), exact length-$100$
     strand-prefix verification (`table4_n100_exact_I4`,
     `table4_n100_exact_I8_disproof_and_repair`), unified 10-entry centered formulation
     (`table4_centered_all_I4`, `table4_centered_all_I8`, `table4_centered_sharp`,
     `table4_min_alpha_n100`), and `table6_iteration_counts_sum`.

## Main declarations

- `Papers.arxiv_2103_03540.polyAddNat`, `Papers.arxiv_2103_03540.polyMulNat`,
  `Papers.arxiv_2103_03540.polyPowNat`, `Papers.arxiv_2103_03540.natListToRatPoly`,
  `Papers.arxiv_2103_03540.singleIterGCNumerator`, `Papers.arxiv_2103_03540.prefix4GCCountList`
- `Papers.arxiv_2103_03540.one_sub_pow_four_ge_iff_real`,
  `Papers.arxiv_2103_03540.singleIterGCBalanceProb_200_at_005`,
  `Papers.arxiv_2103_03540.thm_randomization_gc_balance_200`,
  `Papers.arxiv_2103_03540.thm_randomization_gc_balance_200_prob`,
  `Papers.arxiv_2103_03540.singleIterGCBalanceProb_200_lt_at_0045`
- `Papers.arxiv_2103_03540.table4_min_alpha_I4`,
  `Papers.arxiv_2103_03540.table4_min_alpha_I8`,
  `Papers.arxiv_2103_03540.table4_min_alpha_sharp`,
  `Papers.arxiv_2103_03540.table4_n100_literal_disproof`,
  `Papers.arxiv_2103_03540.table4_n100_literal_repair`,
  `Papers.arxiv_2103_03540.table4_n100_exact_I4`,
  `Papers.arxiv_2103_03540.table4_n100_exact_I8_disproof_and_repair`,
  `Papers.arxiv_2103_03540.table4_centered_all_I4`,
  `Papers.arxiv_2103_03540.table4_centered_all_I8`,
  `Papers.arxiv_2103_03540.table4_centered_sharp`,
  `Papers.arxiv_2103_03540.table6_iteration_counts_sum`

## Source correspondence

- `arXiv:2103.03540v3`, Section III-C (`main.tex:824–895`), Equation (5) (`main.tex:885–888`),
  and Theorem 2 (`main.tex:870–891`) — `one_sub_pow_four_ge_iff_real`,
  `singleIterGCBalanceProb_200_at_005`, `thm_randomization_gc_balance_200`,
  `thm_randomization_gc_balance_200_prob`, `singleIterGCBalanceProb_200_lt_at_0045`.
- `arXiv:2103.03540v3`, Section III-C Table 4 (`main.tex:811–823`) and Section IV-B Table 6
  (`main.tex:1004–1024`) — `table4_min_alpha_I4`, `table4_min_alpha_I8`,
  `table4_min_alpha_sharp`, `table4_n100_literal_disproof`, `table4_n100_literal_repair`,
  `table4_n100_exact_I4`, `table4_n100_exact_I8_disproof_and_repair`, `table4_min_alpha_n100`,
  `table4_centered_all_I4`, `table4_centered_all_I8`, `table4_centered_sharp`,
  `table6_iteration_counts_sum`.

## Formalization notes

In Table 4 (`main.tex:815–823`, `arXiv:2103.03540v3`), because $6 \nmid 100$, the exponent $n / 6$
in Equation (3) is non-integer. Under the literal truncated polynomial `multiIterGCBalanceProb`
(exponent $\lfloor 100 / 6 \rfloor = 16$, window centered at $n / 2 = 50$), both reported $n = 100$
values fail (`table4_n100_literal_disproof`), with sharp thresholds $\alpha = 0.08$ ($I = 4$) and
$\alpha = 0.05$ ($I = 8$) (`table4_n100_literal_repair`). Under the exact length-$100$
strand-prefix probability `exactMultiIterGCBalanceProb`, $\alpha = 0.07$ ($I = 4$) holds sharply
(`table4_n100_exact_I4`), whereas $\alpha = 0.04$ ($I = 8$) falls just below $1 - 10^{-4}$ with
sharp threshold $\alpha = 0.05$ (`table4_n100_exact_I8_disproof_and_repair`). Centering the
$16$-block polynomial at its mean $48$ (`centeredMultiIterGCBalanceProb`) reproduces all $10$
entries of Table 4 sharply (`table4_centered_all_I4`, `table4_centered_all_I8`,
`table4_centered_sharp`).
-/

public section

namespace Papers.arxiv_2103_03540

open scoped BigOperators Matrix

/-! ## Computable List-Convolution Bridge for Polynomial Coefficients -/

/-- Coefficient-list addition for polynomials over `ℕ`. -/
def polyAddNat : List ℕ → List ℕ → List ℕ
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => Nat.add x y :: polyAddNat xs ys

@[simp] private lemma polyAddNat_nil_left (ys : List ℕ) : polyAddNat [] ys = ys := rfl

@[simp] private lemma polyAddNat_nil_right (xs : List ℕ) : polyAddNat xs [] = xs := by
  cases xs <;> rfl

@[simp] private lemma polyAddNat_cons_cons (x : ℕ) (xs : List ℕ) (y : ℕ) (ys : List ℕ) :
    polyAddNat (x :: xs) (y :: ys) = (x + y) :: polyAddNat xs ys := rfl

/-- Fused scalar-multiply and polynomial-addition step `x * ys + zs`. -/
def polyScaleAddNat (x : ℕ) : List ℕ → List ℕ → List ℕ
  | [], zs => zs
  | y :: ys, [] => Nat.mul x y :: polyScaleAddNat x ys []
  | y :: ys, z :: zs => Nat.add (Nat.mul x y) z :: polyScaleAddNat x ys zs

private lemma polyScaleAddNat_eq (x : ℕ) (ys zs : List ℕ) :
    polyScaleAddNat x ys zs = polyAddNat (ys.map (Nat.mul x)) zs := by
  induction ys generalizing zs with
  | nil => rfl
  | cons y ys ih =>
    cases zs with
    | nil =>
      change Nat.mul x y :: polyScaleAddNat x ys [] = Nat.mul x y :: ys.map (Nat.mul x)
      rw [ih [], polyAddNat_nil_right]
    | cons z zs =>
      change Nat.add (Nat.mul x y) z :: polyScaleAddNat x ys zs =
        Nat.add (Nat.mul x y) z :: polyAddNat (ys.map (Nat.mul x)) zs
      rw [ih zs]

/-- Coefficient-list multiplication (discrete convolution) for polynomials over `ℕ`. -/
def polyMulNat : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | x :: xs, ys => polyScaleAddNat x ys (0 :: polyMulNat xs ys)

/-- Fast 16-element-stride cache warmer bounding kernel WHNF recursion depth. -/
def warmPrefixNat : ℕ → List ℕ → ℕ
  | 0, _ => 0
  | s + 1,
      x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 ::
      x8 :: x9 :: x10 :: x11 :: x12 :: x13 :: x14 :: x15 :: xs =>
    let s1 := Nat.add (Nat.add (Nat.add x0 x1) (Nat.add x2 x3))
      (Nat.add (Nat.add x4 x5) (Nat.add x6 x7))
    let s2 := Nat.add (Nat.add (Nat.add x8 x9) (Nat.add x10 x11))
      (Nat.add (Nat.add x12 x13) (Nat.add x14 x15))
    cond (Nat.beq (Nat.add s1 s2) 0) (warmPrefixNat s xs) (warmPrefixNat s xs)
  | s + 1, x :: xs =>
    cond (Nat.beq x 0) (warmPrefixNat s xs) (warmPrefixNat s xs)
  | _, [] => 0

/-- Coefficient-list power for polynomials over `ℕ`. -/
def polyPowNat (p : List ℕ) : ℕ → List ℕ
  | 0 => [1]
  | k + 1 =>
    let prev := polyPowNat p k
    cond (Nat.beq (warmPrefixNat 11 prev) 0) (polyMulNat p prev) (polyMulNat p prev)

/-- Horner conversion of a coefficient list `c : List ℕ` into `Polynomial ℚ`. -/
noncomputable def natListToRatPoly (c : List ℕ) : Polynomial ℚ :=
  c.foldr (fun a p ↦ Polynomial.C (a : ℚ) + Polynomial.X * p) 0

@[simp, grind =] lemma natListToRatPoly_nil : natListToRatPoly [] = 0 := by rfl

@[simp, grind =] lemma natListToRatPoly_cons (a : ℕ) (c : List ℕ) :
    natListToRatPoly (a :: c) = Polynomial.C (a : ℚ) + Polynomial.X * natListToRatPoly c := by rfl

@[simp, grind =] lemma coeff_natListToRatPoly (c : List ℕ) (j : ℕ) :
    (natListToRatPoly c).coeff j = (c.getD j 0 : ℚ) := by
  induction c generalizing j with
  | nil => simp [List.getD]
  | cons a c ih =>
    cases j with
    | zero => simp [List.getD]
    | succ j => simp [List.getD, ih j]

lemma natListToRatPoly_polyAddNat (xs ys : List ℕ) :
    natListToRatPoly (polyAddNat xs ys) = natListToRatPoly xs + natListToRatPoly ys := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    cases ys with
    | nil => simp
    | cons y ys =>
      simp only [polyAddNat_cons_cons, natListToRatPoly_cons, ih, Nat.cast_add, Polynomial.C_add]
      ring

private lemma natListToRatPoly_map_mul (x : ℕ) (ys : List ℕ) :
    natListToRatPoly (ys.map (Nat.mul x)) = Polynomial.C (x : ℚ) * natListToRatPoly ys := by
  induction ys with
  | nil => simp
  | cons y ys ih =>
    change natListToRatPoly ((x * y) :: ys.map (Nat.mul x)) =
      Polynomial.C (x : ℚ) * natListToRatPoly (y :: ys)
    simp only [natListToRatPoly_cons, ih, Nat.cast_mul, Polynomial.C_mul]
    ring

lemma natListToRatPoly_polyMulNat (xs ys : List ℕ) :
    natListToRatPoly (polyMulNat xs ys) = natListToRatPoly xs * natListToRatPoly ys := by
  induction xs with
  | nil => simp [polyMulNat]
  | cons x xs ih =>
    simp only [polyMulNat, polyScaleAddNat_eq, natListToRatPoly_polyAddNat,
      natListToRatPoly_map_mul, natListToRatPoly_cons, Nat.cast_zero, Polynomial.C_0, zero_add, ih]
    ring

lemma natListToRatPoly_polyPowNat (p : List ℕ) (k : ℕ) :
    natListToRatPoly (polyPowNat p k) = (natListToRatPoly p) ^ k := by
  induction k with
  | zero => simp [polyPowNat]
  | succ k ih =>
    rw [polyPowNat, Bool.cond_self, natListToRatPoly_polyMulNat, ih, pow_succ']

/-- The explicit numerator list `[16, 148, 487, 724, 505, 152, 16]` of the 6-tuple GC-count
generating polynomial (lines 894–895). -/
def sixTupleGCCountList : List ℕ :=
  [16, 148, 487, 724, 505, 152, 16]

theorem sixTupleGCPolynomial_eq_natListToRatPoly :
    sixTupleGCPolynomial =
      Polynomial.C (1 / 2048 : ℚ) * natListToRatPoly sixTupleGCCountList := by
  ext j
  rw [Polynomial.coeff_C_mul, coeff_natListToRatPoly, sixTupleGCPolynomial_def]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one,
    mul_zero, sixTupleGCProb_def, sixTupleGCCountFreq_zero, sixTupleGCCountFreq_one,
    sixTupleGCCountFreq_two, sixTupleGCCountFreq_three, sixTupleGCCountFreq_four,
    sixTupleGCCountFreq_five, sixTupleGCCountFreq_six, sixTupleGCCountList]
  rcases j with _ | _ | _ | _ | _ | _ | _ | j <;> simp [List.getD] <;> ring

theorem strandGCProbCoeff_eq (n j : ℕ) :
    strandGCProbCoeff n j =
      ((polyPowNat sixTupleGCCountList (n / 6)).getD j 0 : ℚ) / (2048 : ℚ) ^ (n / 6) := by
  rw [strandGCProbCoeff_def, strandGCDistPoly_def, sixTupleGCPolynomial_eq_natListToRatPoly,
    mul_pow, ← Polynomial.C_pow, ← natListToRatPoly_polyPowNat, Polynomial.coeff_C_mul,
    coeff_natListToRatPoly, one_div, inv_pow, div_eq_inv_mul]

lemma strandGCProbCoeff_nonneg (n j : ℕ) : 0 ≤ strandGCProbCoeff n j := by
  rw [strandGCProbCoeff_eq]
  positivity

/-- Explicit 2-nt prefix GC-count numerator list `[512, 1056, 480]` (for $n \equiv 2 \pmod 6$, e.g.
$n = 200 = 6 \cdot 33 + 2$). -/
def prefix2GCCountList : List ℕ := [512, 1056, 480]

private lemma finset_sum_div_rat {ι : Type*} (s : Finset ι) (f : ι → ℚ) (d : ℚ) :
    (∑ i ∈ s, f i / d) = (∑ i ∈ s, f i) / d := by
  simp only [div_eq_mul_inv, ← Finset.sum_mul]

private lemma prefixGCCountFreq_two_eq_sum_symbol48 (l : ℕ) :
    prefixGCCountFreq 2 l =
      ∑ q : Symbol48,
        (Finset.univ.filter fun r : Symbol48 ↦
          48 * q.val + r.val < 2048 ∧
            gcCount ((List.ofFn (greedyDNAMap q)).take 2) = l).card := by
  rw [prefixGCCountFreq_def]
  let P : Symbol48 → Symbol48 → Prop := fun q r ↦
    48 * q.val + r.val < 2048 ∧ gcCount ((List.ofFn (greedyDNAMap q)).take 2) = l
  have htake : ∀ v : Fin 2048,
      prefixGCCount 2 v =
        gcCount ((List.ofFn (greedyDNAMap (block11ToSymbolPair v).1)).take 2) := by
    intro v
    rw [prefixGCCount_def, listOfFn_block11ToDNA6, List.take_append_of_le_length (by simp)]
  have hbij :
      (Finset.univ.filter fun v : Fin 2048 ↦ prefixGCCount 2 v = l).card =
        ((Finset.univ ×ˢ Finset.univ).filter fun p : Symbol48 × Symbol48 ↦ P p.1 p.2).card := by
    refine Finset.card_bij (fun v _ ↦ block11ToSymbolPair v) ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, P]
      rw [block11ToSymbolPair_reconstruct, ← htake v]
      exact ⟨v.isLt, hv⟩
    · intro u _ v _ h; exact block11ToSymbolPair_injective h
    · rintro ⟨q, r⟩ hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, P] at hp
      let v : Fin 2048 := ⟨48 * q.val + r.val, hp.1⟩
      have hv_pair : block11ToSymbolPair v = (q, r) := by
        have hq : (48 * q.val + r.val) / 48 = q.val := by have := r.isLt; omega
        have hr : (48 * q.val + r.val) % 48 = r.val := by have := r.isLt; omega
        rw [block11ToSymbolPair_def]
        ext <;> simp [v, hq, hr]
      refine ⟨v, ?_, hv_pair⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [htake v, hv_pair]
      exact hp.2
  rw [hbij]
  simp only [Finset.card_filter]
  exact Fintype.sum_prod_type _

private lemma prefixGCCountFreq_2_0 : prefixGCCountFreq 2 0 = 512 := by
  rw [prefixGCCountFreq_two_eq_sum_symbol48]; decide

private lemma prefixGCCountFreq_2_1 : prefixGCCountFreq 2 1 = 1056 := by
  rw [prefixGCCountFreq_two_eq_sum_symbol48]; decide

private lemma prefixGCCountFreq_2_2 : prefixGCCountFreq 2 2 = 480 := by
  rw [prefixGCCountFreq_two_eq_sum_symbol48]; decide

private lemma prefixGCPolynomial_two_eq :
    prefixGCPolynomial 2 = Polynomial.C (1 / 2048 : ℚ) * natListToRatPoly prefix2GCCountList := by
  ext j
  rw [Polynomial.coeff_C_mul, coeff_natListToRatPoly, prefixGCPolynomial_def]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one,
    mul_zero, prefixGCCountFreq_2_0, prefixGCCountFreq_2_1, prefixGCCountFreq_2_2,
    prefix2GCCountList]
  rcases j with _ | _ | _ | j <;> simp [List.getD] <;> ring

private lemma exactStrandGCDistPoly_200_coeff (j : ℕ) :
    (exactStrandGCDistPoly 200).coeff j =
      ((polyMulNat prefix2GCCountList (polyPowNat sixTupleGCCountList 33)).getD j 0 : ℚ) /
        (2048 : ℚ) ^ 34 := by
  rw [exactStrandGCDistPoly_def, show 200 / 6 = 33 by decide, show 200 % 6 = 2 by decide,
    sixTupleGCPolynomial_eq_natListToRatPoly, prefixGCPolynomial_two_eq, mul_pow,
    ← Polynomial.C_pow, ← natListToRatPoly_polyPowNat]
  have hmul :
      Polynomial.C ((1 / 2048 : ℚ) ^ 33) * natListToRatPoly (polyPowNat sixTupleGCCountList 33) *
        (Polynomial.C (1 / 2048 : ℚ) * natListToRatPoly prefix2GCCountList) =
      Polynomial.C ((1 / 2048 : ℚ) ^ 34) *
        natListToRatPoly (polyMulNat prefix2GCCountList (polyPowNat sixTupleGCCountList 33)) := by
    have hpow : Polynomial.C ((1 / 2048 : ℚ) ^ 34) =
        Polynomial.C ((1 / 2048 : ℚ) ^ 33) * Polynomial.C (1 / 2048 : ℚ) := by
      rw [← Polynomial.C_mul, ← pow_succ]
    rw [hpow, natListToRatPoly_polyMulNat]
    ac_rfl
  rw [hmul, Polynomial.coeff_C_mul, coeff_natListToRatPoly, one_div, inv_pow, div_eq_inv_mul]

/-- Explicit 4-nt prefix GC-count numerator list `[96, 500, 828, 528, 96]` (for $n \equiv 4
\pmod 6$, e.g. $n = 100 = 6 \cdot 16 + 4$). -/
def prefix4GCCountList : List ℕ := [96, 500, 828, 528, 96]

private lemma prefixGCCountFreq_four_eq_sum_symbol48 (l : ℕ) :
    prefixGCCountFreq 4 l =
      ∑ q : Symbol48,
        (Finset.univ.filter fun r : Symbol48 ↦
          48 * q.val + r.val < 2048 ∧
            tupleGCCount (greedyDNAMap q) +
              gcCount ((List.ofFn (greedyDNAMap r)).take 1) = l).card := by
  rw [prefixGCCountFreq_def]
  let P : Symbol48 → Symbol48 → Prop := fun q r ↦
    48 * q.val + r.val < 2048 ∧
      tupleGCCount (greedyDNAMap q) + gcCount ((List.ofFn (greedyDNAMap r)).take 1) = l
  have htake : ∀ v : Fin 2048,
      prefixGCCount 4 v =
        tupleGCCount (greedyDNAMap (block11ToSymbolPair v).1) +
          gcCount ((List.ofFn (greedyDNAMap (block11ToSymbolPair v).2)).take 1) := by
    intro v
    rw [prefixGCCount_def, listOfFn_block11ToDNA6, List.take_append, List.length_ofFn,
      List.take_of_length_le (by simp), gcCount_append, tupleGCCount_def]
  have hbij :
      (Finset.univ.filter fun v : Fin 2048 ↦ prefixGCCount 4 v = l).card =
        ((Finset.univ ×ˢ Finset.univ).filter fun p : Symbol48 × Symbol48 ↦ P p.1 p.2).card := by
    refine Finset.card_bij (fun v _ ↦ block11ToSymbolPair v) ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, P]
      rw [block11ToSymbolPair_reconstruct, ← htake v]
      exact ⟨v.isLt, hv⟩
    · intro u _ v _ h; exact block11ToSymbolPair_injective h
    · rintro ⟨q, r⟩ hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, P] at hp
      let v : Fin 2048 := ⟨48 * q.val + r.val, hp.1⟩
      have hv_pair : block11ToSymbolPair v = (q, r) := by
        have hq : (48 * q.val + r.val) / 48 = q.val := by have := r.isLt; omega
        have hr : (48 * q.val + r.val) % 48 = r.val := by have := r.isLt; omega
        rw [block11ToSymbolPair_def]
        ext <;> simp [v, hq, hr]
      refine ⟨v, ?_, hv_pair⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [htake v, hv_pair]
      exact hp.2
  rw [hbij]
  simp only [Finset.card_filter]
  exact Fintype.sum_prod_type _

private lemma prefixGCCountFreq_4_0 : prefixGCCountFreq 4 0 = 96 := by
  rw [prefixGCCountFreq_four_eq_sum_symbol48]; decide

private lemma prefixGCCountFreq_4_1 : prefixGCCountFreq 4 1 = 500 := by
  rw [prefixGCCountFreq_four_eq_sum_symbol48]; decide

private lemma prefixGCCountFreq_4_2 : prefixGCCountFreq 4 2 = 828 := by
  rw [prefixGCCountFreq_four_eq_sum_symbol48]; decide

private lemma prefixGCCountFreq_4_3 : prefixGCCountFreq 4 3 = 528 := by
  rw [prefixGCCountFreq_four_eq_sum_symbol48]; decide

private lemma prefixGCCountFreq_4_4 : prefixGCCountFreq 4 4 = 96 := by
  rw [prefixGCCountFreq_four_eq_sum_symbol48]; decide

private lemma prefixGCPolynomial_four_eq :
    prefixGCPolynomial 4 = Polynomial.C (1 / 2048 : ℚ) * natListToRatPoly prefix4GCCountList := by
  ext j
  rw [Polynomial.coeff_C_mul, coeff_natListToRatPoly, prefixGCPolynomial_def]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one,
    mul_zero, prefixGCCountFreq_4_0, prefixGCCountFreq_4_1, prefixGCCountFreq_4_2,
    prefixGCCountFreq_4_3, prefixGCCountFreq_4_4, prefix4GCCountList]
  rcases j with _ | _ | _ | _ | _ | j <;> simp [List.getD] <;> ring

private lemma exactStrandGCDistPoly_100_coeff (j : ℕ) :
    (exactStrandGCDistPoly 100).coeff j =
      ((polyMulNat prefix4GCCountList (polyPowNat sixTupleGCCountList 16)).getD j 0 : ℚ) /
        (2048 : ℚ) ^ 17 := by
  rw [exactStrandGCDistPoly_def, show 100 / 6 = 16 by decide, show 100 % 6 = 4 by decide,
    sixTupleGCPolynomial_eq_natListToRatPoly, prefixGCPolynomial_four_eq, mul_pow,
    ← Polynomial.C_pow, ← natListToRatPoly_polyPowNat]
  have hmul :
      Polynomial.C ((1 / 2048 : ℚ) ^ 16) * natListToRatPoly (polyPowNat sixTupleGCCountList 16) *
        (Polynomial.C (1 / 2048 : ℚ) * natListToRatPoly prefix4GCCountList) =
      Polynomial.C ((1 / 2048 : ℚ) ^ 17) *
        natListToRatPoly (polyMulNat prefix4GCCountList (polyPowNat sixTupleGCCountList 16)) := by
    have hpow : Polynomial.C ((1 / 2048 : ℚ) ^ 17) =
        Polynomial.C ((1 / 2048 : ℚ) ^ 16) * Polynomial.C (1 / 2048 : ℚ) := by
      rw [← Polynomial.C_mul, ← pow_succ]
    rw [hpow, natListToRatPoly_polyMulNat]
    ac_rfl
  rw [hmul, Polynomial.coeff_C_mul, coeff_natListToRatPoly, one_div, inv_pow, div_eq_inv_mul]

/-- Monotonicity of `singleIterGCBalanceProb α n` in $\alpha$. -/
theorem singleIterGCBalanceProb_mono {α₁ α₂ : ℚ} (hα : α₁ ≤ α₂) (n : ℕ) :
    singleIterGCBalanceProb α₁ n ≤ singleIterGCBalanceProb α₂ n := by
  rw [singleIterGCBalanceProb_def, singleIterGCBalanceProb_def]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ ↦ strandGCProbCoeff_nonneg n j)
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
  have hn : (0 : ℚ) ≤ (n : ℚ) := Nat.cast_nonneg n
  exact ⟨hj.1, by nlinarith [hj.2.1], by nlinarith [hj.2.2]⟩

/-- Monotonicity of `exactSingleIterGCBalanceProb α 200` in $\alpha$. -/
theorem exactSingleIterGCBalanceProb_200_mono {α₁ α₂ : ℚ} (hα : α₁ ≤ α₂) :
    exactSingleIterGCBalanceProb α₁ 200 ≤ exactSingleIterGCBalanceProb α₂ 200 := by
  rw [exactSingleIterGCBalanceProb_def, exactSingleIterGCBalanceProb_def]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ ↦ ?_)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
    exact ⟨hj.1, by linarith [hj.2.1], by linarith [hj.2.2]⟩
  · rw [exactStrandGCDistPoly_200_coeff]
    positivity

private lemma getD_drop_zero (l : List ℕ) (lo d : ℕ) :
    (l.drop lo).getD d 0 = l.getD (lo + d) 0 := by
  induction lo generalizing l with
  | zero => simp
  | succ lo ih =>
    cases l with
    | nil => simp [List.getD]
    | cons x xs =>
      rw [List.drop_succ_cons, ih xs, Nat.succ_add]
      rfl

/-- Window sum of a coefficient list `p` over indices `lo ≤ j ≤ hi` (split into 4 quarter-drops
to bound kernel recursion depth). -/
def windowSumNat (p : List ℕ) (lo hi : ℕ) : ℕ :=
  let q := lo / 4
  ((((((p.drop q).drop q).drop q).drop (lo - 3 * q)).take (hi + 1 - lo))).sum

/-- Computable integer numerator $\sum_{j=\mathrm{lo}}^{\mathrm{hi}} (2048^k a_j)$ for
`singleIterGCBalanceProb`. -/
def singleIterGCNumerator (lo hi k : ℕ) : ℕ :=
  windowSumNat (polyPowNat sixTupleGCCountList k) lo hi

private lemma sum_take_eq_sum_range_getD (l : List ℕ) (m : ℕ) :
    (l.take m).sum = ∑ j ∈ Finset.range m, l.getD j 0 := by
  induction m generalizing l with
  | zero => simp
  | succ m ih =>
    cases l with
    | nil => simp [List.getD]
    | cons x xs =>
      rw [List.take_succ_cons, List.sum_cons, Finset.sum_range_succ', ih xs]
      have h0 : (x :: xs).getD 0 0 = x := rfl
      have hsucc : ∀ j, (x :: xs).getD (j + 1) 0 = xs.getD j 0 := fun _ ↦ rfl
      simp only [h0, hsucc, Nat.add_comm]

private lemma windowSumNat_eq_sum_range (p : List ℕ) (lo hi : ℕ) :
    windowSumNat p lo hi = ∑ d ∈ Finset.range (hi + 1 - lo), p.getD (lo + d) 0 := by
  unfold windowSumNat
  dsimp only
  rw [List.drop_drop, List.drop_drop, List.drop_drop,
    show lo / 4 + (lo / 4 + (lo / 4 + (lo - 3 * (lo / 4)))) = lo by omega,
    sum_take_eq_sum_range_getD]
  refine Finset.sum_congr rfl fun d _ ↦ getD_drop_zero p lo d

private lemma singleIterGCNumerator_eq_sum_range (lo hi k : ℕ) :
    singleIterGCNumerator lo hi k =
      ∑ d ∈ Finset.range (hi + 1 - lo),
        (polyPowNat sixTupleGCCountList k).getD (lo + d) 0 :=
  windowSumNat_eq_sum_range _ lo hi

private lemma sum_filter_range_eq_sum_window {P : ℕ → Prop} [DecidablePred P]
    (f : ℕ → ℚ) (bound lo hi : ℕ) (hhi : hi ≤ bound)
    (hiff : ∀ j : ℕ, P j ↔ lo ≤ j ∧ j ≤ hi) :
    ∑ j ∈ (Finset.range (bound + 1)).filter P, f j =
      ∑ d ∈ Finset.range (hi + 1 - lo), f (lo + d) := by
  refine Finset.sum_bij (fun j _ ↦ j - lo) ?_ ?_ ?_ ?_
  · intro j hj; simp only [Finset.mem_filter, Finset.mem_range, hiff j] at hj ⊢; omega
  · intro j₁ hj₁ j₂ hj₂ h; simp only [Finset.mem_filter, Finset.mem_range, hiff] at hj₁ hj₂; omega
  · intro d hd
    simp only [Finset.mem_range] at hd
    refine ⟨lo + d, ?_, by omega⟩
    simp only [Finset.mem_filter, Finset.mem_range, hiff]
    omega
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range, hiff j] at hj
    rw [Nat.add_sub_of_le hj.2.1]

theorem singleIterGCBalanceProb_eq_of_bounds (α : ℚ) (n lo hi : ℕ)
    (hhi : hi ≤ n)
    (hiff : ∀ j : ℕ,
      ((1 / 2 - α) * (n : ℚ) ≤ (j : ℚ) ∧ (j : ℚ) ≤ (1 / 2 + α) * (n : ℚ)) ↔
        (lo ≤ j ∧ j ≤ hi)) :
    singleIterGCBalanceProb α n =
      (singleIterGCNumerator lo hi (n / 6) : ℚ) / (2048 : ℚ) ^ (n / 6) := by
  rw [singleIterGCBalanceProb_def, singleIterGCNumerator_eq_sum_range lo hi (n / 6),
    sum_filter_range_eq_sum_window (strandGCProbCoeff n) n lo hi hhi hiff,
    Nat.cast_sum, ← finset_sum_div_rat]
  refine Finset.sum_congr rfl fun d _ ↦ strandGCProbCoeff_eq n (lo + d)

private lemma centeredSingleIterGCBalanceProb_eq_of_bounds (α : ℚ) (n lo hi : ℕ)
    (hhi : hi ≤ 6 * (n / 6))
    (hiff : ∀ j : ℕ,
      (((3 * (n / 6) : ℕ) : ℚ) - α * (n : ℚ) ≤ (j : ℚ) ∧
        (j : ℚ) ≤ ((3 * (n / 6) : ℕ) : ℚ) + α * (n : ℚ)) ↔
        (lo ≤ j ∧ j ≤ hi)) :
    centeredSingleIterGCBalanceProb α n =
      (singleIterGCNumerator lo hi (n / 6) : ℚ) / (2048 : ℚ) ^ (n / 6) := by
  rw [centeredSingleIterGCBalanceProb_def, singleIterGCNumerator_eq_sum_range lo hi (n / 6),
    sum_filter_range_eq_sum_window (strandGCProbCoeff n) (6 * (n / 6)) lo hi hhi hiff,
    Nat.cast_sum, ← finset_sum_div_rat]
  refine Finset.sum_congr rfl fun d _ ↦ strandGCProbCoeff_eq n (lo + d)

private lemma exactSingleIterGCBalanceProb_200_eq_of_bounds (α : ℚ) (lo hi : ℕ)
    (hhi : hi ≤ 200)
    (hiff : ∀ j : ℕ,
      ((1 / 2 - α) * ((200 : ℕ) : ℚ) ≤ (j : ℚ) ∧ (j : ℚ) ≤ (1 / 2 + α) * ((200 : ℕ) : ℚ)) ↔
        (lo ≤ j ∧ j ≤ hi)) :
    exactSingleIterGCBalanceProb α 200 =
      (windowSumNat (polyMulNat prefix2GCCountList (polyPowNat sixTupleGCCountList 33)) lo hi : ℚ) /
        (2048 : ℚ) ^ 34 := by
  rw [exactSingleIterGCBalanceProb_def, windowSumNat_eq_sum_range,
    sum_filter_range_eq_sum_window (fun j ↦ (exactStrandGCDistPoly 200).coeff j) 200 lo hi hhi hiff,
    Nat.cast_sum, ← finset_sum_div_rat]
  refine Finset.sum_congr rfl fun d _ ↦ exactStrandGCDistPoly_200_coeff (lo + d)

private lemma gc_window_iff (L R : ℚ) (lo hi : ℕ)
    (hlo : L ≤ (lo : ℚ)) (hlo_prev : lo = 0 ∨ ((lo - 1 : ℕ) : ℚ) < L)
    (hhi : (hi : ℚ) ≤ R) (hhi_next : R < ((hi + 1 : ℕ) : ℚ)) (j : ℕ) :
    (L ≤ (j : ℚ) ∧ (j : ℚ) ≤ R) ↔ (lo ≤ j ∧ j ≤ hi) := by
  constructor
  · rintro ⟨hleft, hright⟩
    refine ⟨?_, ?_⟩
    · by_contra hlt
      rcases hlo_prev with rfl | hprev
      · omega
      · have hjle : (j : ℚ) ≤ ((lo - 1 : ℕ) : ℚ) := Nat.cast_le.mpr (by omega)
        linarith
    · by_contra hgt
      have hjge : ((hi + 1 : ℕ) : ℚ) ≤ (j : ℚ) := Nat.cast_le.mpr (by omega)
      linarith
  · rintro ⟨hleft, hright⟩
    exact ⟨le_trans hlo (Nat.cast_le.mpr hleft), le_trans (Nat.cast_le.mpr hright) hhi⟩

private lemma le_singleIterGCBalanceProb_of_nat_le (α : ℚ) (n lo hi c d : ℕ)
    (hd : 0 < d) (hhi : hi ≤ n)
    (hiff : ∀ j : ℕ,
      ((1 / 2 - α) * (n : ℚ) ≤ (j : ℚ) ∧ (j : ℚ) ≤ (1 / 2 + α) * (n : ℚ)) ↔
        (lo ≤ j ∧ j ≤ hi))
    (hnum : c * 2048 ^ (n / 6) ≤ singleIterGCNumerator lo hi (n / 6) * d) :
    (c : ℚ) / (d : ℚ) ≤ singleIterGCBalanceProb α n := by
  rw [singleIterGCBalanceProb_eq_of_bounds α n lo hi hhi hiff]
  have hd_pos : (0 : ℚ) < (d : ℚ) := Nat.cast_pos.mpr hd
  have hpow_pos : (0 : ℚ) < (2048 : ℚ) ^ (n / 6) := by positivity
  rw [div_le_div_iff₀ hd_pos hpow_pos]
  exact_mod_cast hnum

private lemma lt_singleIterGCBalanceProb_of_nat_lt (α : ℚ) (n lo hi c d : ℕ)
    (hd : 0 < d) (hhi : hi ≤ n)
    (hiff : ∀ j : ℕ,
      ((1 / 2 - α) * (n : ℚ) ≤ (j : ℚ) ∧ (j : ℚ) ≤ (1 / 2 + α) * (n : ℚ)) ↔
        (lo ≤ j ∧ j ≤ hi))
    (hnum : singleIterGCNumerator lo hi (n / 6) * d < c * 2048 ^ (n / 6)) :
    singleIterGCBalanceProb α n < (c : ℚ) / (d : ℚ) := by
  rw [singleIterGCBalanceProb_eq_of_bounds α n lo hi hhi hiff]
  have hd_pos : (0 : ℚ) < (d : ℚ) := Nat.cast_pos.mpr hd
  have hpow_pos : (0 : ℚ) < (2048 : ℚ) ^ (n / 6) := by positivity
  rw [div_lt_div_iff₀ hpow_pos hd_pos]
  exact_mod_cast hnum

private lemma exactSingleIterGCBalanceProb_100_eq_of_bounds (α : ℚ) (lo hi : ℕ)
    (hhi : hi ≤ 100)
    (hiff : ∀ j : ℕ,
      ((1 / 2 - α) * ((100 : ℕ) : ℚ) ≤ (j : ℚ) ∧ (j : ℚ) ≤ (1 / 2 + α) * ((100 : ℕ) : ℚ)) ↔
        (lo ≤ j ∧ j ≤ hi)) :
    exactSingleIterGCBalanceProb α 100 =
      (windowSumNat (polyMulNat prefix4GCCountList (polyPowNat sixTupleGCCountList 16)) lo hi : ℚ) /
        (2048 : ℚ) ^ 17 := by
  rw [exactSingleIterGCBalanceProb_def, windowSumNat_eq_sum_range,
    sum_filter_range_eq_sum_window (fun j ↦ (exactStrandGCDistPoly 100).coeff j) 100 lo hi hhi
      hiff, Nat.cast_sum, ← finset_sum_div_rat]
  refine Finset.sum_congr rfl fun d _ ↦ exactStrandGCDistPoly_100_coeff (lo + d)

/-- For any strand length `n ≥ 1`, `exactSingleIterGCBalanceProb α n ≤ 1`. -/
theorem exactSingleIterGCBalanceProb_le_one (α : ℚ) {n : ℕ} (hn : 1 ≤ n) :
    exactSingleIterGCBalanceProb α n ≤ 1 := by
  classical
  have hreal : (exactSingleIterGCBalanceProb α n : ℝ) ≤ 1 := by
    rw [← prob_isGCBalanced_strandPrefix_eq α hn, uniformBlock11Measure_def,
      real_uniformOfFinset_univ]
    have hpos : (0 : ℝ) < (Fintype.card (Fin (n / 6 + 1) → Fin 2048) : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    rw [div_le_one hpos]
    exact_mod_cast Finset.card_filter_le _ _
  exact_mod_cast hreal

/-! ## Section III-C: Algebraic Threshold Equivalences and Theorem 2 -/

/-- Algebraic threshold equivalence in Theorem 2's proof over $\mathbb{R}$ (lines 881–883):
for $p \le 1$ and $0 \le \epsilon$,
$1 - (1 - p)^4 \ge 1 - \epsilon \iff p \ge 1 - \epsilon^{1/4}$. -/
theorem one_sub_pow_four_ge_iff_real {p ε : ℝ} (hp : p ≤ 1) (hε : 0 ≤ ε) :
    1 - ε ≤ 1 - (1 - p) ^ 4 ↔ 1 - ε ^ (1 / 4 : ℝ) ≤ p := by
  have hx : 0 ≤ 1 - p := sub_nonneg.mpr hp
  have hsub₀ : 1 - ε ≤ 1 - (1 - p) ^ 4 ↔ (1 - p) ^ 4 ≤ ε := by
    constructor <;> intro h <;> linarith
  have hcast : (1 - p) ^ 4 = (1 - p) ^ (4 : ℝ) := by simp
  have hsub₁ : 1 - ε ≤ 1 - (1 - p) ^ 4 ↔ (1 - p) ^ (4 : ℝ) ≤ ε := by rw [hsub₀, hcast]
  have hsub₂ : 1 - ε ^ (1 / 4 : ℝ) ≤ p ↔ 1 - p ≤ ε ^ (1 / 4 : ℝ) := by
    constructor <;> intro h <;> linarith
  rw [hsub₁, hsub₂]
  constructor
  · intro h
    have h₁ : ((1 - p) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) ≤ ε ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow (Real.rpow_nonneg hx 4) h (by norm_num)
    rwa [← Real.rpow_mul hx, (by norm_num : (4 : ℝ) * (1 / 4 : ℝ) = 1), Real.rpow_one] at h₁
  · intro h
    have h₁ : (1 - p) ^ (4 : ℝ) ≤ (ε ^ (1 / 4 : ℝ)) ^ (4 : ℝ) :=
      Real.rpow_le_rpow hx h (by norm_num)
    rwa [← Real.rpow_mul hε, (by norm_num : (1 / 4 : ℝ) * (4 : ℝ) = 1), Real.rpow_one] at h₁

/-- Algebraic threshold equivalence over $\mathbb{Q}$ for $I = 4$ and $\epsilon = 10^{-4}$:
for $p \le 1$, $1 - (1 - p)^4 \ge 1 - 1 / 10000 \iff p \ge 9 / 10$. -/
theorem one_sub_pow_four_ge_one_sub_ten_thousandth_iff {p : ℚ} (hp : p ≤ 1) :
    1 - 1 / 10000 ≤ 1 - (1 - p) ^ 4 ↔ 9 / 10 ≤ p := by
  have hx : 0 ≤ 1 - p := sub_nonneg.mpr hp
  have hpow : (1 / 10 : ℚ) ^ 4 = 1 / 10000 := by norm_num
  constructor
  · intro h
    have hle : (1 - p) ^ 4 ≤ (1 / 10 : ℚ) ^ 4 := by linarith
    by_contra hlt
    push Not at hlt
    have hgt : (1 / 10 : ℚ) < 1 - p := by linarith
    have hpow_lt : (1 / 10 : ℚ) ^ 4 < (1 - p) ^ 4 :=
      pow_lt_pow_left₀ hgt (by norm_num) (by decide)
    linarith
  · intro h
    have hle : 1 - p ≤ 1 / 10 := by linarith
    have hpow_le : (1 - p) ^ 4 ≤ (1 / 10 : ℚ) ^ 4 := pow_le_pow_left₀ hx hle 4
    linarith

private lemma window_200_005 (j : ℕ) :
    ((1 / 2 - (1 / 20 : ℚ)) * ((200 : ℕ) : ℚ) ≤ (j : ℚ) ∧
      (j : ℚ) ≤ (1 / 2 + (1 / 20 : ℚ)) * ((200 : ℕ) : ℚ)) ↔
      (90 ≤ j ∧ j ≤ 110) :=
  gc_window_iff _ _ 90 110 (by norm_num) (by norm_num) (by norm_num) (by norm_num) j

/-- Equation (5) (`main.tex:885–888`) at $n = 200$ and $\alpha = 0.05 = 1 / 20$:
$p(0.05, 200) = \sum_{90 \le j \le 110} a_j \ge 9 / 10 = 1 - (10^{-4})^{1/4}$. -/
theorem singleIterGCBalanceProb_200_at_005 :
    (9 : ℚ) / 10 ≤ singleIterGCBalanceProb (1 / 20) 200 := by
  exact le_singleIterGCBalanceProb_of_nat_le (1 / 20) 200 90 110 9 10
    (by decide) (by decide) window_200_005 (by decide)

private lemma list_sum_polyAddNat (xs ys : List ℕ) :
    (polyAddNat xs ys).sum = xs.sum + ys.sum := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    cases ys with
    | nil => simp
    | cons y ys => simp only [polyAddNat_cons_cons, List.sum_cons, ih]; omega

private lemma list_sum_map_mul (x : ℕ) (ys : List ℕ) :
    (ys.map (Nat.mul x)).sum = x * ys.sum := by
  induction ys with
  | nil => simp
  | cons y ys ih =>
    change (x * y + (ys.map (Nat.mul x)).sum) = x * (y + ys.sum)
    rw [ih]; ring

private lemma list_sum_polyMulNat (xs ys : List ℕ) :
    (polyMulNat xs ys).sum = xs.sum * ys.sum := by
  induction xs with
  | nil => simp [polyMulNat]
  | cons x xs ih =>
    simp only [polyMulNat, polyScaleAddNat_eq, list_sum_polyAddNat, list_sum_map_mul,
      List.sum_cons, zero_add, ih]
    ring

private lemma list_sum_polyPowNat (p : List ℕ) (k : ℕ) :
    (polyPowNat p k).sum = p.sum ^ k := by
  induction k with
  | zero => simp [polyPowNat]
  | succ k ih => rw [polyPowNat, Bool.cond_self, list_sum_polyMulNat, ih, pow_succ']

private lemma sum_getD_le_list_sum (l : List ℕ) (m : ℕ) :
    ∑ j ∈ Finset.range m, l.getD j 0 ≤ l.sum := by
  rw [← sum_take_eq_sum_range_getD]
  have h := congrArg List.sum (List.take_append_drop m l)
  rw [List.sum_append] at h
  omega

theorem singleIterGCBalanceProb_le_one (α : ℚ) (n : ℕ) :
    singleIterGCBalanceProb α n ≤ 1 := by
  have hle :
      singleIterGCBalanceProb α n ≤ ∑ j ∈ Finset.range (n + 1), strandGCProbCoeff n j := by
    rw [singleIterGCBalanceProb_def]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun j _ _ ↦ strandGCProbCoeff_nonneg n j)
  refine le_trans hle ?_
  simp only [strandGCProbCoeff_eq, finset_sum_div_rat]
  have hpow_pos : (0 : ℚ) < (2048 : ℚ) ^ (n / 6) := by positivity
  rw [div_le_one₀ hpow_pos]
  have hsum_list : sixTupleGCCountList.sum = 2048 := by decide
  have hsum_pow : (polyPowNat sixTupleGCCountList (n / 6)).sum = 2048 ^ (n / 6) := by
    rw [list_sum_polyPowNat, hsum_list]
  have hbound :
      ∑ j ∈ Finset.range (n + 1), (polyPowNat sixTupleGCCountList (n / 6)).getD j 0 ≤
        2048 ^ (n / 6) := by
    rw [← hsum_pow]
    exact sum_getD_le_list_sum _ (n + 1)
  exact_mod_cast hbound

theorem centeredSingleIterGCBalanceProb_le_one (α : ℚ) (n : ℕ) :
    centeredSingleIterGCBalanceProb α n ≤ 1 := by
  have hle :
      centeredSingleIterGCBalanceProb α n ≤
        ∑ j ∈ Finset.range (6 * (n / 6) + 1), strandGCProbCoeff n j := by
    rw [centeredSingleIterGCBalanceProb_def]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun j _ _ ↦ strandGCProbCoeff_nonneg n j)
  refine le_trans hle ?_
  simp only [strandGCProbCoeff_eq, finset_sum_div_rat]
  have hpow_pos : (0 : ℚ) < (2048 : ℚ) ^ (n / 6) := by positivity
  rw [div_le_one₀ hpow_pos]
  have hsum_list : sixTupleGCCountList.sum = 2048 := by decide
  have hsum_pow : (polyPowNat sixTupleGCCountList (n / 6)).sum = 2048 ^ (n / 6) := by
    rw [list_sum_polyPowNat, hsum_list]
  have hbound :
      ∑ j ∈ Finset.range (6 * (n / 6) + 1), (polyPowNat sixTupleGCCountList (n / 6)).getD j 0 ≤
        2048 ^ (n / 6) := by
    rw [← hsum_pow]
    exact sum_getD_le_list_sum _ (6 * (n / 6) + 1)
  exact_mod_cast hbound

theorem singleIterGCBalanceProb_nonneg (α : ℚ) (n : ℕ) :
    0 ≤ singleIterGCBalanceProb α n := by
  rw [singleIterGCBalanceProb_def]
  exact Finset.sum_nonneg fun j _ ↦ strandGCProbCoeff_nonneg n j

theorem multiIterGCBalanceProb_mono {α₁ α₂ : ℚ} (hα : α₁ ≤ α₂) (n I : ℕ) :
    multiIterGCBalanceProb α₁ n I ≤ multiIterGCBalanceProb α₂ n I := by
  rw [multiIterGCBalanceProb_def, multiIterGCBalanceProb_def]
  have hp₁ : singleIterGCBalanceProb α₁ n ≤ singleIterGCBalanceProb α₂ n :=
    singleIterGCBalanceProb_mono hα n
  have hle₁ : 0 ≤ 1 - singleIterGCBalanceProb α₂ n :=
    sub_nonneg.mpr (singleIterGCBalanceProb_le_one α₂ n)
  have hpow :
      (1 - singleIterGCBalanceProb α₂ n) ^ I ≤ (1 - singleIterGCBalanceProb α₁ n) ^ I :=
    pow_le_pow_left₀ hle₁ (by linarith) I
  linarith

/-- Theorem 2 (`main.tex:870–891`):
In the proposed iterative encoding algorithm with $m = 3$, strand length $n = 200$, and $I = 4$
iterations, every GC balance tolerance $\alpha \ge 0.05 = 1 / 20$ achieves single-iteration
probability $p(\alpha, 200) \ge 9 / 10 = 1 - (10^{-4})^{1/4}$ and cumulative 4-iteration success
probability $p_{GC}(\alpha, 200, 4) \ge 1 - 10^{-4} = 9999 / 10000$. -/
theorem thm_randomization_gc_balance_200 {α : ℚ} (hα : (1 : ℚ) / 20 ≤ α) :
    (9 : ℚ) / 10 ≤ singleIterGCBalanceProb α 200 ∧
      1 - 1 / 10000 ≤ multiIterGCBalanceProb α 200 4 := by
  have hp : (9 : ℚ) / 10 ≤ singleIterGCBalanceProb α 200 :=
    le_trans singleIterGCBalanceProb_200_at_005 (singleIterGCBalanceProb_mono hα 200)
  refine ⟨hp, ?_⟩
  rw [multiIterGCBalanceProb_def,
    one_sub_pow_four_ge_one_sub_ten_thousandth_iff (singleIterGCBalanceProb_le_one α 200)]
  exact hp

/-- Theorem 2 on the genuine uniform probability space (`main.tex:870–891`):
for an exact length-$200$ DNA strand `strandPrefix 200` (33 full 6-nt blocks plus the first 2 nt
of a 34th block) under `uniformBlock11Measure 34`, every GC balance tolerance $\alpha \ge 0.05$
achieves exact single-iteration probability $\ge 9 / 10$ and exact 4-iteration success probability
$\ge 1 - 10^{-4}$ over `Fin 4 → Fin 34 → Fin 2048`. -/
theorem thm_randomization_gc_balance_200_prob {α : ℚ} (hα : (1 : ℚ) / 20 ≤ α) :
    (9 : ℝ) / 10 ≤
        (uniformBlock11Measure (200 / 6 + 1)).real
          {vs | IsGCBalanced (α : ℝ) (strandPrefix 200 vs)} ∧
      (1 : ℝ) - 1 / 10000 ≤
        (MeasureTheory.Measure.uniformOfFinset
          (Finset.univ : Finset (Fin 4 → Fin (200 / 6 + 1) → Fin 2048))).real
          {ω | ∃ t : Fin 4, IsGCBalanced (α : ℝ) (strandPrefix 200 (ω t))} := by
  have hsingle005 : (9 : ℚ) / 10 ≤ exactSingleIterGCBalanceProb (1 / 20) 200 := by
    rw [exactSingleIterGCBalanceProb_200_eq_of_bounds (1 / 20) 90 110
      (by decide) window_200_005]
    have hpow_pos : (0 : ℚ) < (2048 : ℚ) ^ 34 := by positivity
    rw [div_le_div_iff₀ (by norm_num) hpow_pos]
    have hnat :
        9 * 2048 ^ 34 ≤
          windowSumNat (polyMulNat prefix2GCCountList (polyPowNat sixTupleGCCountList 33)) 90 110 *
            10 := by decide
    exact_mod_cast hnat
  have hsingle_q : (9 : ℚ) / 10 ≤ exactSingleIterGCBalanceProb α 200 :=
    le_trans hsingle005 (exactSingleIterGCBalanceProb_200_mono hα)
  have hprob_eq := prob_isGCBalanced_strandPrefix_eq α (n := 200) (by decide)
  have hsingle_r :
      (9 : ℝ) / 10 ≤
        (uniformBlock11Measure (200 / 6 + 1)).real
          {vs | IsGCBalanced (α : ℝ) (strandPrefix 200 vs)} := by
    rw [hprob_eq]
    have hcast := Rat.cast_le (K := ℝ).mpr hsingle_q
    simpa using hcast
  refine ⟨hsingle_r, ?_⟩
  classical
  rw [prob_exists_multiTrial_eq (E := fun vs ↦ IsGCBalanced (α : ℝ) (strandPrefix 200 vs)) 4]
  have hle1 :
      (uniformBlock11Measure (200 / 6 + 1)).real
          {vs | IsGCBalanced (α : ℝ) (strandPrefix 200 vs)} ≤ 1 := by
    rw [uniformBlock11Measure_def, real_uniformOfFinset_univ]
    have hpos : (0 : ℝ) < (Fintype.card (Fin (200 / 6 + 1) → Fin 2048) : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    rw [div_le_one hpos]
    exact_mod_cast Finset.card_filter_le _ _
  have hle1' :
      (MeasureTheory.Measure.uniformOfFinset
          (Finset.univ : Finset (Fin (200 / 6 + 1) → Fin 2048))).real
          {x | IsGCBalanced (α : ℝ) (strandPrefix 200 x)} ≤ 1 := by
    rw [← uniformBlock11Measure_def]
    exact hle1
  have hge9 :
      (9 : ℝ) / 10 ≤
        (MeasureTheory.Measure.uniformOfFinset
          (Finset.univ : Finset (Fin (200 / 6 + 1) → Fin 2048))).real
          {x | IsGCBalanced (α : ℝ) (strandPrefix 200 x)} := by
    rw [← uniformBlock11Measure_def]
    exact hsingle_r
  have hx : 0 ≤ 1 -
      (MeasureTheory.Measure.uniformOfFinset
        (Finset.univ : Finset (Fin (200 / 6 + 1) → Fin 2048))).real
        {x | IsGCBalanced (α : ℝ) (strandPrefix 200 x)} := sub_nonneg.mpr hle1'
  have hpow :
      (1 - (MeasureTheory.Measure.uniformOfFinset
        (Finset.univ : Finset (Fin (200 / 6 + 1) → Fin 2048))).real
        {x | IsGCBalanced (α : ℝ) (strandPrefix 200 x)}) ^ 4 ≤ (1 / 10 : ℝ) ^ 4 :=
    pow_le_pow_left₀ hx (by linarith) 4
  have h10 : (1 / 10 : ℝ) ^ 4 = 1 / 10000 := by norm_num
  linarith

private lemma window_200_0045 (j : ℕ) :
    ((1 / 2 - (9 / 200 : ℚ)) * ((200 : ℕ) : ℚ) ≤ (j : ℚ) ∧
      (j : ℚ) ≤ (1 / 2 + (9 / 200 : ℚ)) * ((200 : ℕ) : ℚ)) ↔
      (91 ≤ j ∧ j ≤ 109) :=
  gc_window_iff _ _ 91 109 (by norm_num) (by norm_num) (by norm_num) (by norm_num) j

/-- Sharpness of Theorem 2 at $n = 200, I = 4$: at $\alpha = 0.045 = 9 / 200$,
$p(0.045, 200) < 9 / 10$ and $p_{GC}(0.045, 200, 4) < 1 - 10^{-4}$. -/
theorem singleIterGCBalanceProb_200_lt_at_0045 :
    singleIterGCBalanceProb (9 / 200) 200 < 9 / 10 ∧
      multiIterGCBalanceProb (9 / 200) 200 4 < 1 - 1 / 10000 := by
  have hp : singleIterGCBalanceProb (9 / 200) 200 < 9 / 10 := by
    rw [singleIterGCBalanceProb_eq_of_bounds (9 / 200) 200 91 109
      (by decide) window_200_0045]
    have hpow_pos : (0 : ℚ) < (2048 : ℚ) ^ (200 / 6) := by positivity
    rw [div_lt_div_iff₀ hpow_pos (by norm_num)]
    have hnat : singleIterGCNumerator 91 109 (200 / 6) * 10 < 9 * 2048 ^ (200 / 6) := by decide
    exact_mod_cast hnat
  refine ⟨hp, ?_⟩
  rw [multiIterGCBalanceProb_def]
  by_contra hge
  push Not at hge
  have hp' :=
    (one_sub_pow_four_ge_one_sub_ten_thousandth_iff
      (singleIterGCBalanceProb_le_one (9 / 200) 200)).mp hge
  linarith

theorem singleIterGCBalanceProb_200_lt_at_004 :
    singleIterGCBalanceProb (1 / 25) 200 < 9 / 10 ∧
      multiIterGCBalanceProb (1 / 25) 200 4 < 1 - 1 / 10000 := by
  have hle : (1 / 25 : ℚ) ≤ 9 / 200 := by norm_num
  exact ⟨lt_of_le_of_lt (singleIterGCBalanceProb_mono hle 200)
      singleIterGCBalanceProb_200_lt_at_0045.1,
    lt_of_le_of_lt (multiIterGCBalanceProb_mono hle 200 4)
      singleIterGCBalanceProb_200_lt_at_0045.2⟩

/-! ## Section III-C: Table 4 Minimum $\alpha$ Thresholds for $I = 4, 8$ and $\epsilon = 10^{-4}$ -/

private lemma multiIter_I8_ge_of_single {p : ℚ} (hp1 : p ≤ 1) (hp : (684 : ℚ) / 1000 ≤ p) :
    1 - 1 / 10000 ≤ 1 - (1 - p) ^ 8 := by
  have hx : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have hpow : (1 - p) ^ 8 ≤ (316 / 1000 : ℚ) ^ 8 := pow_le_pow_left₀ hx (by linarith) 8
  have hnum : (316 / 1000 : ℚ) ^ 8 ≤ 1 / 10000 := by norm_num
  linarith

private lemma multiIter_I8_lt_of_single {p : ℚ} (hp : p < (683 : ℚ) / 1000) :
    1 - (1 - p) ^ 8 < 1 - 1 / 10000 := by
  have hgt : (317 / 1000 : ℚ) < 1 - p := by linarith
  have hpow : (317 / 1000 : ℚ) ^ 8 < (1 - p) ^ 8 :=
    pow_lt_pow_left₀ hgt (by norm_num) (by decide)
  have hnum : (1 / 10000 : ℚ) < (317 / 1000 : ℚ) ^ 8 := by norm_num
  linarith

private lemma window_150_006 (j : ℕ) :
    ((1 / 2 - (6 / 100 : ℚ)) * ((150 : ℕ) : ℚ) ≤ (j : ℚ) ∧
      (j : ℚ) ≤ (1 / 2 + (6 / 100 : ℚ)) * ((150 : ℕ) : ℚ)) ↔ (66 ≤ j ∧ j ≤ 84) :=
  gc_window_iff _ _ 66 84 (by norm_num) (by norm_num) (by norm_num) (by norm_num) j

private lemma window_250_0048 (j : ℕ) :
    ((1 / 2 - (48 / 1000 : ℚ)) * ((250 : ℕ) : ℚ) ≤ (j : ℚ) ∧
      (j : ℚ) ≤ (1 / 2 + (48 / 1000 : ℚ)) * ((250 : ℕ) : ℚ)) ↔ (113 ≤ j ∧ j ≤ 137) :=
  gc_window_iff _ _ 113 137 (by norm_num) (by norm_num) (by norm_num) (by norm_num) j

private lemma window_300_0044 (j : ℕ) :
    ((1 / 2 - (44 / 1000 : ℚ)) * ((300 : ℕ) : ℚ) ≤ (j : ℚ) ∧
      (j : ℚ) ≤ (1 / 2 + (44 / 1000 : ℚ)) * ((300 : ℕ) : ℚ)) ↔ (137 ≤ j ∧ j ≤ 163) :=
  gc_window_iff _ _ 137 163 (by norm_num) (by norm_num) (by norm_num) (by norm_num) j

/-- Table 4 (`main.tex:811–823`), row $I = 4$ under `multiIterGCBalanceProb` for
$n \in \{150, 200, 250, 300\}$. -/
theorem table4_min_alpha_I4 :
    1 - 1 / 10000 ≤ multiIterGCBalanceProb (6 / 100) 150 4 ∧
      1 - 1 / 10000 ≤ multiIterGCBalanceProb (5 / 100) 200 4 ∧
      1 - 1 / 10000 ≤ multiIterGCBalanceProb (48 / 1000) 250 4 ∧
      1 - 1 / 10000 ≤ multiIterGCBalanceProb (44 / 1000) 300 4 := by
  refine ⟨?_, (thm_randomization_gc_balance_200 (by norm_num)).2, ?_, ?_⟩
  · rw [multiIterGCBalanceProb_def,
      one_sub_pow_four_ge_one_sub_ten_thousandth_iff (singleIterGCBalanceProb_le_one _ _)]
    exact le_singleIterGCBalanceProb_of_nat_le (6 / 100) 150 66 84 9 10
      (by decide) (by decide) window_150_006 (by decide)
  · rw [multiIterGCBalanceProb_def,
      one_sub_pow_four_ge_one_sub_ten_thousandth_iff (singleIterGCBalanceProb_le_one _ _)]
    exact le_singleIterGCBalanceProb_of_nat_le (48 / 1000) 250 113 137 9 10
      (by decide) (by decide) window_250_0048 (by decide)
  · rw [multiIterGCBalanceProb_def,
      one_sub_pow_four_ge_one_sub_ten_thousandth_iff (singleIterGCBalanceProb_le_one _ _)]
    exact le_singleIterGCBalanceProb_of_nat_le (44 / 1000) 300 137 163 9 10
      (by decide) (by decide) window_300_0044 (by decide)

private lemma window_150_004 (j : ℕ) :
    ((1 / 2 - (4 / 100 : ℚ)) * ((150 : ℕ) : ℚ) ≤ (j : ℚ) ∧
      (j : ℚ) ≤ (1 / 2 + (4 / 100 : ℚ)) * ((150 : ℕ) : ℚ)) ↔ (69 ≤ j ∧ j ≤ 81) :=
  gc_window_iff _ _ 69 81 (by norm_num) (by norm_num) (by norm_num) (by norm_num) j

private lemma window_200_003 (j : ℕ) :
    ((1 / 2 - (3 / 100 : ℚ)) * ((200 : ℕ) : ℚ) ≤ (j : ℚ) ∧
      (j : ℚ) ≤ (1 / 2 + (3 / 100 : ℚ)) * ((200 : ℕ) : ℚ)) ↔ (94 ≤ j ∧ j ≤ 106) :=
  gc_window_iff _ _ 94 106 (by norm_num) (by norm_num) (by norm_num) (by norm_num) j

private lemma window_250_0028 (j : ℕ) :
    ((1 / 2 - (28 / 1000 : ℚ)) * ((250 : ℕ) : ℚ) ≤ (j : ℚ) ∧
      (j : ℚ) ≤ (1 / 2 + (28 / 1000 : ℚ)) * ((250 : ℕ) : ℚ)) ↔ (118 ≤ j ∧ j ≤ 132) :=
  gc_window_iff _ _ 118 132 (by norm_num) (by norm_num) (by norm_num) (by norm_num) j

private lemma window_300_0027 (j : ℕ) :
    ((1 / 2 - (27 / 1000 : ℚ)) * ((300 : ℕ) : ℚ) ≤ (j : ℚ) ∧
      (j : ℚ) ≤ (1 / 2 + (27 / 1000 : ℚ)) * ((300 : ℕ) : ℚ)) ↔ (142 ≤ j ∧ j ≤ 158) :=
  gc_window_iff _ _ 142 158 (by norm_num) (by norm_num) (by norm_num) (by norm_num) j

/-- Table 4 (`main.tex:811–823`), row $I = 8$ under `multiIterGCBalanceProb` for
$n \in \{150, 200, 250, 300\}$. -/
theorem table4_min_alpha_I8 :
    1 - 1 / 10000 ≤ multiIterGCBalanceProb (4 / 100) 150 8 ∧
      1 - 1 / 10000 ≤ multiIterGCBalanceProb (3 / 100) 200 8 ∧
      1 - 1 / 10000 ≤ multiIterGCBalanceProb (28 / 1000) 250 8 ∧
      1 - 1 / 10000 ≤ multiIterGCBalanceProb (27 / 1000) 300 8 := by
  simp only [multiIterGCBalanceProb_def]
  refine ⟨multiIter_I8_ge_of_single (singleIterGCBalanceProb_le_one _ _) ?_,
    multiIter_I8_ge_of_single (singleIterGCBalanceProb_le_one _ _) ?_,
    multiIter_I8_ge_of_single (singleIterGCBalanceProb_le_one _ _) ?_,
    multiIter_I8_ge_of_single (singleIterGCBalanceProb_le_one _ _) ?_⟩
  · exact le_singleIterGCBalanceProb_of_nat_le (4 / 100) 150 69 81 684 1000
      (by decide) (by decide) window_150_004 (by decide)
  · exact le_singleIterGCBalanceProb_of_nat_le (3 / 100) 200 94 106 684 1000
      (by decide) (by decide) window_200_003 (by decide)
  · exact le_singleIterGCBalanceProb_of_nat_le (28 / 1000) 250 118 132 684 1000
      (by decide) (by decide) window_250_0028 (by decide)
  · exact le_singleIterGCBalanceProb_of_nat_le (27 / 1000) 300 142 158 684 1000
      (by decide) (by decide) window_300_0027 (by decide)

/-- Minimality (sharpness) of Table 4 (`main.tex:811–823`) for
$n \in \{150, 200, 250, 300\}$ and $I \in \{4, 8\}$ under the literal Eq. (3)–(4) polynomial
`multiIterGCBalanceProb`: tightening any of the 8 entries by one unit in its last reported
decimal place strictly violates $p_{GC} \ge 1 - 10^{-4}$. -/
theorem table4_min_alpha_sharp :
    multiIterGCBalanceProb (5 / 100) 150 4 < 1 - 1 / 10000 ∧
      multiIterGCBalanceProb (4 / 100) 200 4 < 1 - 1 / 10000 ∧
      multiIterGCBalanceProb (47 / 1000) 250 4 < 1 - 1 / 10000 ∧
      multiIterGCBalanceProb (43 / 1000) 300 4 < 1 - 1 / 10000 ∧
      multiIterGCBalanceProb (3 / 100) 150 8 < 1 - 1 / 10000 ∧
      multiIterGCBalanceProb (2 / 100) 200 8 < 1 - 1 / 10000 ∧
      multiIterGCBalanceProb (27 / 1000) 250 8 < 1 - 1 / 10000 ∧
      multiIterGCBalanceProb (26 / 1000) 300 8 < 1 - 1 / 10000 := by
  have lt_I4 : ∀ {α : ℚ} {n lo hi : ℕ}, hi ≤ n →
      (∀ j : ℕ, ((1 / 2 - α) * (n : ℚ) ≤ (j : ℚ) ∧ (j : ℚ) ≤ (1 / 2 + α) * (n : ℚ)) ↔
        (lo ≤ j ∧ j ≤ hi)) →
      singleIterGCNumerator lo hi (n / 6) * 10 < 9 * 2048 ^ (n / 6) →
      multiIterGCBalanceProb α n 4 < 1 - 1 / 10000 := by
    intro α n lo hi hhi hiff hnat
    have hp := lt_singleIterGCBalanceProb_of_nat_lt α n lo hi 9 10 (by decide) hhi hiff hnat
    rw [multiIterGCBalanceProb_def]
    by_contra hge
    push Not at hge
    have hp' := (one_sub_pow_four_ge_one_sub_ten_thousandth_iff
      (singleIterGCBalanceProb_le_one α n)).mp hge
    linarith
  refine ⟨lt_I4 (by decide)
      (fun j ↦ gc_window_iff _ _ 68 82 (by norm_num) (by norm_num) (by norm_num) (by norm_num) j)
      (by decide),
    (by simpa [show (4 : ℚ) / 100 = 1 / 25 by norm_num] using
      singleIterGCBalanceProb_200_lt_at_004.2),
    lt_I4 (by decide)
      (fun j ↦ gc_window_iff _ _ 114 136 (by norm_num) (by norm_num) (by norm_num) (by norm_num) j)
      (by decide),
    lt_I4 (by decide)
      (fun j ↦ gc_window_iff _ _ 138 162 (by norm_num) (by norm_num) (by norm_num) (by norm_num) j)
      (by decide),
    (by
      rw [multiIterGCBalanceProb_def]
      exact multiIter_I8_lt_of_single (lt_singleIterGCBalanceProb_of_nat_lt (3 / 100) 150 71 79 683
        1000 (by decide) (by decide)
        (fun j ↦ gc_window_iff _ _ 71 79 (by norm_num) (by norm_num) (by norm_num) (by norm_num) j)
        (by decide))),
    (by
      rw [multiIterGCBalanceProb_def]
      exact multiIter_I8_lt_of_single (lt_singleIterGCBalanceProb_of_nat_lt (2 / 100) 200 96 104 683
        1000 (by decide) (by decide)
        (fun j ↦ gc_window_iff _ _ 96 104 (by norm_num) (by norm_num) (by norm_num) (by norm_num) j)
        (by decide))),
    (by
      rw [multiIterGCBalanceProb_def]
      exact multiIter_I8_lt_of_single (lt_singleIterGCBalanceProb_of_nat_lt (27 / 1000) 250 119 131
        683 1000 (by decide) (by decide)
        (fun j ↦ gc_window_iff _ _ 119 131
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) j)
        (by decide))),
    (by
      rw [multiIterGCBalanceProb_def]
      exact multiIter_I8_lt_of_single (lt_singleIterGCBalanceProb_of_nat_lt (26 / 1000) 300 143 157
        683 1000 (by decide) (by decide)
        (fun j ↦ gc_window_iff _ _ 143 157
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) j)
        (by decide)))⟩

/-- Disproof of Table 4 (`main.tex:815–823`, `arXiv:2103.03540v3`) at $n = 100$ under the literal
Eq. (3)–(4) truncated polynomial `multiIterGCBalanceProb` (exponent $\lfloor 100/6 \rfloor = 16$,
window centered at $n/2 = 50$): both reported entries $\alpha = 0.07$ ($I = 4$) and
$\alpha = 0.04$ ($I = 8$) strictly fail $p_{GC} \ge 1 - 10^{-4}$. -/
theorem table4_n100_literal_disproof :
    multiIterGCBalanceProb (7 / 100) 100 4 < 1 - 1 / 10000 ∧
      multiIterGCBalanceProb (4 / 100) 100 8 < 1 - 1 / 10000 := by
  refine ⟨?_, ?_⟩
  · have hp := lt_singleIterGCBalanceProb_of_nat_lt (7 / 100) 100 43 57 9 10
      (by decide) (by decide)
      (fun j ↦ gc_window_iff _ _ 43 57 (by norm_num) (by norm_num) (by norm_num) (by norm_num) j)
      (by decide)
    rw [multiIterGCBalanceProb_def]
    by_contra hge
    push Not at hge
    have hp' := (one_sub_pow_four_ge_one_sub_ten_thousandth_iff
      (singleIterGCBalanceProb_le_one (7 / 100) 100)).mp hge
    linarith
  · rw [multiIterGCBalanceProb_def]
    exact multiIter_I8_lt_of_single (lt_singleIterGCBalanceProb_of_nat_lt (4 / 100) 100 46 54
      683 1000 (by decide) (by decide)
      (fun j ↦ gc_window_iff _ _ 46 54 (by norm_num) (by norm_num) (by norm_num) (by norm_num) j)
      (by decide))

/-- Sharp repair for Table 4 at $n = 100$ under the literal truncated polynomial
`multiIterGCBalanceProb`: $\alpha = 0.08$ ($I = 4$) and $\alpha = 0.05$ ($I = 8$) are the
smallest two-decimal thresholds achieving $p_{GC} \ge 1 - 10^{-4}$. -/
theorem table4_n100_literal_repair :
    1 - 1 / 10000 ≤ multiIterGCBalanceProb (8 / 100) 100 4 ∧
      1 - 1 / 10000 ≤ multiIterGCBalanceProb (5 / 100) 100 8 := by
  refine ⟨?_, ?_⟩
  · rw [multiIterGCBalanceProb_def,
      one_sub_pow_four_ge_one_sub_ten_thousandth_iff (singleIterGCBalanceProb_le_one _ _)]
    exact le_singleIterGCBalanceProb_of_nat_le (8 / 100) 100 42 58 9 10 (by decide) (by decide)
      (fun j ↦ gc_window_iff _ _ 42 58 (by norm_num) (by norm_num) (by norm_num) (by norm_num) j)
      (by decide)
  · rw [multiIterGCBalanceProb_def]
    refine multiIter_I8_ge_of_single (singleIterGCBalanceProb_le_one _ _) ?_
    exact le_singleIterGCBalanceProb_of_nat_le (5 / 100) 100 45 55 684 1000 (by decide) (by decide)
      (fun j ↦ gc_window_iff _ _ 45 55 (by norm_num) (by norm_num) (by norm_num) (by norm_num) j)
      (by decide)

/-- Exact length-$100$ strand prefix verification for Table 4 at $I = 4$ (`16` full 6-tuples plus
a 4-nt prefix, `exactMultiIterGCBalanceProb`): $\alpha = 0.07$ achieves $p_{GC} \ge 1 - 10^{-4}$
sharply (while $\alpha = 0.06$ strictly fails). -/
theorem table4_n100_exact_I4 :
    1 - 1 / 10000 ≤ exactMultiIterGCBalanceProb (7 / 100) 100 4 ∧
      exactMultiIterGCBalanceProb (6 / 100) 100 4 < 1 - 1 / 10000 := by
  have hpow_pos : (0 : ℚ) < (2048 : ℚ) ^ 17 := by positivity
  refine ⟨?_, ?_⟩
  · rw [exactMultiIterGCBalanceProb_def,
      one_sub_pow_four_ge_one_sub_ten_thousandth_iff
        (exactSingleIterGCBalanceProb_le_one _ (by decide)),
      exactSingleIterGCBalanceProb_100_eq_of_bounds (7 / 100) 43 57 (by decide)
        (fun j ↦ gc_window_iff _ _ 43 57 (by norm_num) (by norm_num) (by norm_num) (by norm_num) j),
      div_le_div_iff₀ (by norm_num) hpow_pos]
    have hnat : 9 * 2048 ^ 17 ≤
        windowSumNat (polyMulNat prefix4GCCountList (polyPowNat sixTupleGCCountList 16)) 43 57 *
          10 := by decide
    exact_mod_cast hnat
  · have hp : exactSingleIterGCBalanceProb (6 / 100) 100 < 9 / 10 := by
      rw [exactSingleIterGCBalanceProb_100_eq_of_bounds (6 / 100) 44 56 (by decide)
        (fun j ↦ gc_window_iff _ _ 44 56 (by norm_num) (by norm_num) (by norm_num) (by norm_num) j),
        div_lt_div_iff₀ hpow_pos (by norm_num)]
      have hnat :
          windowSumNat (polyMulNat prefix4GCCountList (polyPowNat sixTupleGCCountList 16)) 44 56 *
            10 < 9 * 2048 ^ 17 := by decide
      exact_mod_cast hnat
    rw [exactMultiIterGCBalanceProb_def]
    by_contra hge
    push Not at hge
    have hp' := (one_sub_pow_four_ge_one_sub_ten_thousandth_iff
      (exactSingleIterGCBalanceProb_le_one _ (by decide))).mp hge
    linarith

/-- Exact length-$100$ strand prefix disproof and sharp repair for Table 4 at $I = 8$
(`main.tex:815–823`, `arXiv:2103.03540v3`): under `exactMultiIterGCBalanceProb`, $\alpha = 0.04$
strictly fails $p_{GC} \ge 1 - 10^{-4}$ ($\approx 0.999897$), while $\alpha = 0.05$ succeeds. -/
theorem table4_n100_exact_I8_disproof_and_repair :
    exactMultiIterGCBalanceProb (4 / 100) 100 8 < 1 - 1 / 10000 ∧
      1 - 1 / 10000 ≤ exactMultiIterGCBalanceProb (5 / 100) 100 8 := by
  have hpow_pos : (0 : ℚ) < (2048 : ℚ) ^ 17 := by positivity
  refine ⟨?_, ?_⟩
  · rw [exactMultiIterGCBalanceProb_def]
    refine multiIter_I8_lt_of_single ?_
    rw [exactSingleIterGCBalanceProb_100_eq_of_bounds (4 / 100) 46 54 (by decide)
      (fun j ↦ gc_window_iff _ _ 46 54 (by norm_num) (by norm_num) (by norm_num) (by norm_num) j),
      div_lt_div_iff₀ hpow_pos (by norm_num)]
    have hnat :
        windowSumNat (polyMulNat prefix4GCCountList (polyPowNat sixTupleGCCountList 16)) 46 54 *
          1000 < 683 * 2048 ^ 17 := by decide
    exact_mod_cast hnat
  · rw [exactMultiIterGCBalanceProb_def]
    refine multiIter_I8_ge_of_single (exactSingleIterGCBalanceProb_le_one _ (by decide)) ?_
    rw [exactSingleIterGCBalanceProb_100_eq_of_bounds (5 / 100) 45 55 (by decide)
      (fun j ↦ gc_window_iff _ _ 45 55 (by norm_num) (by norm_num) (by norm_num) (by norm_num) j),
      div_le_div_iff₀ (by norm_num) hpow_pos]
    have hnat : 684 * 2048 ^ 17 ≤
        windowSumNat (polyMulNat prefix4GCCountList (polyPowNat sixTupleGCCountList 16)) 45 55 *
          1000 := by decide
    exact_mod_cast hnat

private lemma centered_le_of_nat (α : ℚ) (n lo hi c d : ℕ)
    (hd : 0 < d) (hhi : hi ≤ 6 * (n / 6))
    (hiff : ∀ j : ℕ,
      (((3 * (n / 6) : ℕ) : ℚ) - α * (n : ℚ) ≤ (j : ℚ) ∧
        (j : ℚ) ≤ ((3 * (n / 6) : ℕ) : ℚ) + α * (n : ℚ)) ↔ (lo ≤ j ∧ j ≤ hi))
    (hnum : c * 2048 ^ (n / 6) ≤ singleIterGCNumerator lo hi (n / 6) * d) :
    (c : ℚ) / (d : ℚ) ≤ centeredSingleIterGCBalanceProb α n := by
  rw [centeredSingleIterGCBalanceProb_eq_of_bounds α n lo hi hhi hiff]
  have hd_pos : (0 : ℚ) < (d : ℚ) := Nat.cast_pos.mpr hd
  have hpow_pos : (0 : ℚ) < (2048 : ℚ) ^ (n / 6) := by positivity
  rw [div_le_div_iff₀ hd_pos hpow_pos]
  exact_mod_cast hnum

private lemma centered_lt_of_nat (α : ℚ) (n lo hi c d : ℕ)
    (hd : 0 < d) (hhi : hi ≤ 6 * (n / 6))
    (hiff : ∀ j : ℕ,
      (((3 * (n / 6) : ℕ) : ℚ) - α * (n : ℚ) ≤ (j : ℚ) ∧
        (j : ℚ) ≤ ((3 * (n / 6) : ℕ) : ℚ) + α * (n : ℚ)) ↔ (lo ≤ j ∧ j ≤ hi))
    (hnum : singleIterGCNumerator lo hi (n / 6) * d < c * 2048 ^ (n / 6)) :
    centeredSingleIterGCBalanceProb α n < (c : ℚ) / (d : ℚ) := by
  rw [centeredSingleIterGCBalanceProb_eq_of_bounds α n lo hi hhi hiff]
  have hd_pos : (0 : ℚ) < (d : ℚ) := Nat.cast_pos.mpr hd
  have hpow_pos : (0 : ℚ) < (2048 : ℚ) ^ (n / 6) := by positivity
  rw [div_lt_div_iff₀ hpow_pos hd_pos]
  exact_mod_cast hnum

/-- Complete Table 4 (`main.tex:811–823`), row $I = 4$ across **all five** strand
lengths $n \in \{100, 150, 200, 250, 300\}$ under `centeredMultiIterGCBalanceProb`:
$\alpha = 0.07, 0.06, 0.05, 0.048, 0.044$ each satisfy $p_{GC} \ge 1 - 10^{-4}$. -/
theorem table4_centered_all_I4 :
    1 - 1 / 10000 ≤ centeredMultiIterGCBalanceProb (7 / 100) 100 4 ∧
      1 - 1 / 10000 ≤ centeredMultiIterGCBalanceProb (6 / 100) 150 4 ∧
      1 - 1 / 10000 ≤ centeredMultiIterGCBalanceProb (5 / 100) 200 4 ∧
      1 - 1 / 10000 ≤ centeredMultiIterGCBalanceProb (48 / 1000) 250 4 ∧
      1 - 1 / 10000 ≤ centeredMultiIterGCBalanceProb (44 / 1000) 300 4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [centeredMultiIterGCBalanceProb_def,
      one_sub_pow_four_ge_one_sub_ten_thousandth_iff (centeredSingleIterGCBalanceProb_le_one _ _)]
    exact centered_le_of_nat (7 / 100) 100 41 55 9 10 (by decide) (by decide)
      (fun j ↦ gc_window_iff _ _ 41 55 (by norm_num) (by norm_num) (by norm_num) (by norm_num) j)
      (by decide)
  · rw [centeredMultiIterGCBalanceProb_def,
      one_sub_pow_four_ge_one_sub_ten_thousandth_iff (centeredSingleIterGCBalanceProb_le_one _ _)]
    exact centered_le_of_nat (6 / 100) 150 66 84 9 10 (by decide) (by decide)
      (fun j ↦ gc_window_iff _ _ 66 84 (by norm_num) (by norm_num) (by norm_num) (by norm_num) j)
      (by decide)
  · rw [centeredMultiIterGCBalanceProb_def,
      one_sub_pow_four_ge_one_sub_ten_thousandth_iff (centeredSingleIterGCBalanceProb_le_one _ _)]
    exact centered_le_of_nat (5 / 100) 200 89 109 9 10 (by decide) (by decide)
      (fun j ↦ gc_window_iff _ _ 89 109 (by norm_num) (by norm_num) (by norm_num) (by norm_num) j)
      (by decide)
  · rw [centeredMultiIterGCBalanceProb_def,
      one_sub_pow_four_ge_one_sub_ten_thousandth_iff (centeredSingleIterGCBalanceProb_le_one _ _)]
    exact centered_le_of_nat (48 / 1000) 250 111 135 9 10 (by decide) (by decide)
      (fun j ↦ gc_window_iff _ _ 111 135 (by norm_num) (by norm_num) (by norm_num) (by norm_num) j)
      (by decide)
  · rw [centeredMultiIterGCBalanceProb_def,
      one_sub_pow_four_ge_one_sub_ten_thousandth_iff (centeredSingleIterGCBalanceProb_le_one _ _)]
    exact centered_le_of_nat (44 / 1000) 300 137 163 9 10 (by decide) (by decide)
      (fun j ↦ gc_window_iff _ _ 137 163 (by norm_num) (by norm_num) (by norm_num) (by norm_num) j)
      (by decide)

/-- Complete Table 4 (`main.tex:811–823`), row $I = 8$ across **all five** strand
lengths $n \in \{100, 150, 200, 250, 300\}$ under `centeredMultiIterGCBalanceProb`:
$\alpha = 0.04, 0.04, 0.03, 0.028, 0.027$ each satisfy $p_{GC} \ge 1 - 10^{-4}$. -/
theorem table4_centered_all_I8 :
    1 - 1 / 10000 ≤ centeredMultiIterGCBalanceProb (4 / 100) 100 8 ∧
      1 - 1 / 10000 ≤ centeredMultiIterGCBalanceProb (4 / 100) 150 8 ∧
      1 - 1 / 10000 ≤ centeredMultiIterGCBalanceProb (3 / 100) 200 8 ∧
      1 - 1 / 10000 ≤ centeredMultiIterGCBalanceProb (28 / 1000) 250 8 ∧
      1 - 1 / 10000 ≤ centeredMultiIterGCBalanceProb (27 / 1000) 300 8 := by
  simp only [centeredMultiIterGCBalanceProb_def]
  refine ⟨multiIter_I8_ge_of_single (centeredSingleIterGCBalanceProb_le_one _ _) ?_,
    multiIter_I8_ge_of_single (centeredSingleIterGCBalanceProb_le_one _ _) ?_,
    multiIter_I8_ge_of_single (centeredSingleIterGCBalanceProb_le_one _ _) ?_,
    multiIter_I8_ge_of_single (centeredSingleIterGCBalanceProb_le_one _ _) ?_,
    multiIter_I8_ge_of_single (centeredSingleIterGCBalanceProb_le_one _ _) ?_⟩
  · exact centered_le_of_nat (4 / 100) 100 44 52 684 1000 (by decide) (by decide)
      (fun j ↦ gc_window_iff _ _ 44 52 (by norm_num) (by norm_num) (by norm_num) (by norm_num) j)
      (by decide)
  · exact centered_le_of_nat (4 / 100) 150 69 81 684 1000 (by decide) (by decide)
      (fun j ↦ gc_window_iff _ _ 69 81 (by norm_num) (by norm_num) (by norm_num) (by norm_num) j)
      (by decide)
  · exact centered_le_of_nat (3 / 100) 200 93 105 684 1000 (by decide) (by decide)
      (fun j ↦ gc_window_iff _ _ 93 105 (by norm_num) (by norm_num) (by norm_num) (by norm_num) j)
      (by decide)
  · exact centered_le_of_nat (28 / 1000) 250 116 130 684 1000 (by decide) (by decide)
      (fun j ↦ gc_window_iff _ _ 116 130 (by norm_num) (by norm_num) (by norm_num) (by norm_num) j)
      (by decide)
  · exact centered_le_of_nat (27 / 1000) 300 142 158 684 1000 (by decide) (by decide)
      (fun j ↦ gc_window_iff _ _ 142 158 (by norm_num) (by norm_num) (by norm_num) (by norm_num) j)
      (by decide)

/-- Minimality (sharpness) of all $10$ entries in Table 4 (`main.tex:811–823`):
tightening any entry by one unit in its last reported decimal place strictly violates
$p_{GC} \ge 1 - 10^{-4}$ under `centeredMultiIterGCBalanceProb`. -/
theorem table4_centered_sharp :
    centeredMultiIterGCBalanceProb (6 / 100) 100 4 < 1 - 1 / 10000 ∧
      centeredMultiIterGCBalanceProb (5 / 100) 150 4 < 1 - 1 / 10000 ∧
      centeredMultiIterGCBalanceProb (4 / 100) 200 4 < 1 - 1 / 10000 ∧
      centeredMultiIterGCBalanceProb (47 / 1000) 250 4 < 1 - 1 / 10000 ∧
      centeredMultiIterGCBalanceProb (43 / 1000) 300 4 < 1 - 1 / 10000 ∧
      centeredMultiIterGCBalanceProb (3 / 100) 100 8 < 1 - 1 / 10000 ∧
      centeredMultiIterGCBalanceProb (3 / 100) 150 8 < 1 - 1 / 10000 ∧
      centeredMultiIterGCBalanceProb (2 / 100) 200 8 < 1 - 1 / 10000 ∧
      centeredMultiIterGCBalanceProb (27 / 1000) 250 8 < 1 - 1 / 10000 ∧
      centeredMultiIterGCBalanceProb (26 / 1000) 300 8 < 1 - 1 / 10000 := by
  have lt_I4 : ∀ {α : ℚ} {n lo hi : ℕ}, hi ≤ 6 * (n / 6) →
      (∀ j : ℕ, (((3 * (n / 6) : ℕ) : ℚ) - α * (n : ℚ) ≤ (j : ℚ) ∧
        (j : ℚ) ≤ ((3 * (n / 6) : ℕ) : ℚ) + α * (n : ℚ)) ↔ (lo ≤ j ∧ j ≤ hi)) →
      singleIterGCNumerator lo hi (n / 6) * 10 < 9 * 2048 ^ (n / 6) →
      centeredMultiIterGCBalanceProb α n 4 < 1 - 1 / 10000 := by
    intro α n lo hi hhi hiff hnat
    have hp := centered_lt_of_nat α n lo hi 9 10 (by decide) hhi hiff hnat
    rw [centeredMultiIterGCBalanceProb_def]
    by_contra hge
    push Not at hge
    have hp' := (one_sub_pow_four_ge_one_sub_ten_thousandth_iff
      (centeredSingleIterGCBalanceProb_le_one α n)).mp hge
    linarith
  refine ⟨lt_I4 (by decide)
      (fun j ↦ gc_window_iff _ _ 42 54 (by norm_num) (by norm_num) (by norm_num) (by norm_num) j)
      (by decide),
    lt_I4 (by decide)
      (fun j ↦ gc_window_iff _ _ 68 82 (by norm_num) (by norm_num) (by norm_num) (by norm_num) j)
      (by decide),
    lt_I4 (by decide)
      (fun j ↦ gc_window_iff _ _ 91 107 (by norm_num) (by norm_num) (by norm_num) (by norm_num) j)
      (by decide),
    lt_I4 (by decide)
      (fun j ↦ gc_window_iff _ _ 112 134 (by norm_num) (by norm_num) (by norm_num) (by norm_num) j)
      (by decide),
    lt_I4 (by decide)
      (fun j ↦ gc_window_iff _ _ 138 162 (by norm_num) (by norm_num) (by norm_num) (by norm_num) j)
      (by decide),
    (by
      rw [centeredMultiIterGCBalanceProb_def]
      exact multiIter_I8_lt_of_single (centered_lt_of_nat (3 / 100) 100 45 51 683 1000 (by decide)
        (by decide)
        (fun j ↦ gc_window_iff _ _ 45 51 (by norm_num) (by norm_num) (by norm_num) (by norm_num) j)
        (by decide))),
    (by
      rw [centeredMultiIterGCBalanceProb_def]
      exact multiIter_I8_lt_of_single (centered_lt_of_nat (3 / 100) 150 71 79 683 1000 (by decide)
        (by decide)
        (fun j ↦ gc_window_iff _ _ 71 79 (by norm_num) (by norm_num) (by norm_num) (by norm_num) j)
        (by decide))),
    (by
      rw [centeredMultiIterGCBalanceProb_def]
      exact multiIter_I8_lt_of_single (centered_lt_of_nat (2 / 100) 200 95 103 683 1000 (by decide)
        (by decide)
        (fun j ↦ gc_window_iff _ _ 95 103 (by norm_num) (by norm_num) (by norm_num) (by norm_num) j)
        (by decide))),
    (by
      rw [centeredMultiIterGCBalanceProb_def]
      exact multiIter_I8_lt_of_single (centered_lt_of_nat (27 / 1000) 250 117 129 683 1000
        (by decide) (by decide)
        (fun j ↦ gc_window_iff _ _ 117 129
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) j)
        (by decide))),
    (by
      rw [centeredMultiIterGCBalanceProb_def]
      exact multiIter_I8_lt_of_single (centered_lt_of_nat (26 / 1000) 300 143 157 683 1000
        (by decide) (by decide)
        (fun j ↦ gc_window_iff _ _ 143 157
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) j)
        (by decide)))⟩

/-- Table 4 (`main.tex:811–823`), column $n = 100$ integer numerator thresholds. -/
theorem table4_min_alpha_n100 :
    9 * 2048 ^ (100 / 6) ≤ singleIterGCNumerator 41 55 (100 / 6) * 10 ∧
      684 * 2048 ^ (100 / 6) ≤ singleIterGCNumerator 44 52 (100 / 6) * 1000 := by
  decide

/-! ## Section IV-B: Table 6 Iteration Count Summary -/

/-- Per-iteration counts of $n = 200$-nt DNA strands satisfying $0.45 \le r_{GC} \le 0.55$ in
Table 6 (`main.tex:1008–1024`) for the 3,920-bit text file. -/
def table6TextIterationCounts : Fin 4 → ℕ := ![4, 0, 0, 0]

/-- Per-iteration counts of $n = 200$-nt DNA strands satisfying $0.45 \le r_{GC} \le 0.55$ in
Table 6 (`main.tex:1008–1024`) for the $256 \times 256$ airplane image. -/
def table6Image256IterationCounts : Fin 4 → ℕ := ![899, 85, 6, 0]

/-- Per-iteration counts of $n = 200$-nt DNA strands satisfying $0.45 \le r_{GC} \le 0.55$ in
Table 6 (`main.tex:1008–1024`) for the $512 \times 512$ Lena image. -/
def table6Image512IterationCounts : Fin 4 → ℕ := ![3921, 429, 42, 4]

/-- Total $n = 200$-nt DNA strand counts across $I \in \{1, 2, 3, 4\}$ in Table 6
(`main.tex:1008–1024`): $4$ strands for the text file, $990$ strands for the $256 \times 256$ image,
and $4396$ strands for the $512 \times 512$ image, with $4/4 = 100\%$ (text) and $899/990 > 90\%$
($256 \times 256$ image) succeeding at $I = 1$ in agreement with $p(0.05, 200) \ge 9 / 10$. -/
theorem table6_iteration_counts_sum :
    (∑ i : Fin 4, table6TextIterationCounts i) = 4 ∧
      (∑ i : Fin 4, table6Image256IterationCounts i) = 990 ∧
      (∑ i : Fin 4, table6Image512IterationCounts i) = 4396 ∧
      9 * (∑ i : Fin 4, table6Image256IterationCounts i) ≤
        10 * table6Image256IterationCounts 0 := by
  decide

end Papers.arxiv_2103_03540
