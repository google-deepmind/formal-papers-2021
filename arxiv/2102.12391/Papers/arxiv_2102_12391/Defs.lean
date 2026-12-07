module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roudy El Haddad, "Repeated Sums and
   Binomial Coefficients", arXiv:2102.12391 (v2), https://arxiv.org/abs/2102.12391, DOI:
   https://doi.org/10.30538/psrp-odam2021.0057. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.GroupWithZero.Action
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Data.Int.Basic
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.Tactic.Linarith

/-!
# Core Definitions for Repeated Sums and Binomial Coefficients

This module defines the fundamental operators studied in Roudy El Haddad,
*Repeated Sums and Binomial Coefficients* (`arXiv:2102.12391v2`):
iterated sums `repeatedSum`, bivariate-inner iterated sums `repeatedBiSeqSum`,
backward differences `backwardDiff` and `iterBackwardDiff`, repeated sequences
`IsRepeatedSequence`, `repeatedSeq`, and `unityRepeatedSeq`, together with
evaluation lemmas and bridges to `Mathlib`'s `harmonic`.

## Main declarations

- `Papers.arxiv_2102_12391.repeatedSum`: the `m`-fold repeated sum $S_{m,q,n}(a)$.
- `Papers.arxiv_2102_12391.repeatedBiSeqSum`: the `(k + 1)`-fold repeated sum whose
  innermost summand depends on both `N₂` and `N₁`.
- `Papers.arxiv_2102_12391.backwardDiff` and `iterBackwardDiff`: backward difference
  operators $\Delta x_n = x_n - x_{n-1}$ and $\Delta^m x_n$.
- `Papers.arxiv_2102_12391.IsRepeatedSequence`, `repeatedSeq`, and `unityRepeatedSeq`:
  sequences with constant `m`-th backward difference on positive indices and zero extension
  on nonpositive indices.
- `Papers.arxiv_2102_12391.sum_Icc_inv_eq_harmonic`: bridge from `∑ i ∈ Finset.Icc 1 n, (i : ℚ)⁻¹`
  to `harmonic n`.

## Source correspondence

- Definitions 3.1, 3.2, 3.4, 3.5 and Remarks (lines 340–387 of `Repeated_Sums_2.tex`).
- Recursive definition of $S_{m,q,n}$ in Section 5.1 (lines 934–944 of `Repeated_Sums_2.tex`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2102_12391

public section

/-- The `m`-fold repeated sum $S_{m,q,n}(a) = \sum_{N_m=q}^n \cdots \sum_{N_1=q}^{N_2} a_{N_1}$
of a sequence `a : ℕ → α`, defined recursively by $S_{0,q,n}(a) = a_n$ and
$S_{m+1,q,n}(a) = \sum_{N=q}^n S_{m,q,N}(a)$. -/
@[expose] def repeatedSum {α : Type*} [AddCommMonoid α] (a : ℕ → α) : ℕ → ℕ → ℕ → α
  | 0, _, n => a n
  | m + 1, q, n => ∑ N ∈ Finset.Icc q n, repeatedSum a m q N

@[simp]
theorem repeatedSum_zero {α : Type*} [AddCommMonoid α] (a : ℕ → α) (q n : ℕ) :
    repeatedSum a 0 q n = a n :=
  rfl

@[simp]
theorem repeatedSum_succ {α : Type*} [AddCommMonoid α] (a : ℕ → α) (m q n : ℕ) :
    repeatedSum a (m + 1) q n = ∑ N ∈ Finset.Icc q n, repeatedSum a m q N :=
  rfl

/-- A 1-fold repeated sum is an ordinary interval sum over `Finset.Icc q n`. -/
theorem repeatedSum_one {α : Type*} [AddCommMonoid α] (a : ℕ → α) (q n : ℕ) :
    repeatedSum a 1 q n = ∑ N ∈ Finset.Icc q n, a N :=
  rfl

/-- Any positive-order repeated sum vanishes when the upper bound is strictly less than the lower
bound. -/
theorem repeatedSum_eq_zero_of_lt {α : Type*} [AddCommMonoid α] (a : ℕ → α) (m : ℕ)
    {q n : ℕ} (hqn : n < q) :
    repeatedSum a (m + 1) q n = 0 := by
  simp [Finset.Icc_eq_empty_of_lt hqn]

/-- Evaluating a repeated sum at equal lower and upper bounds returns `a q`. -/
@[simp]
theorem repeatedSum_self {α : Type*} [AddCommMonoid α] (a : ℕ → α) (m q : ℕ) :
    repeatedSum a m q q = a q := by
  induction m with
  | zero => rfl
  | succ m ih => simp [ih]

/-- Repeated summation distributes over pointwise addition. -/
theorem repeatedSum_add {α : Type*} [AddCommMonoid α] (a b : ℕ → α) (m q n : ℕ) :
    repeatedSum (fun i ↦ a i + b i) m q n = repeatedSum a m q n + repeatedSum b m q n := by
  induction m generalizing n with
  | zero => rfl
  | succ m ih =>
    simp only [repeatedSum_succ, ih, Finset.sum_add_distrib]

/-- Scalar multiplication pulls out of a repeated sum. -/
theorem repeatedSum_smul {R α : Type*} [Semiring R] [AddCommMonoid α] [Module R α]
    (c : R) (a : ℕ → α) (m q n : ℕ) :
    repeatedSum (fun i ↦ c • a i) m q n = c • repeatedSum a m q n := by
  induction m generalizing n with
  | zero => rfl
  | succ m ih =>
    simp only [repeatedSum_succ, ih, ← Finset.smul_sum]

/-- Left multiplication by a constant pulls out of a repeated sum. -/
theorem repeatedSum_mul_left {R : Type*} [NonUnitalNonAssocSemiring R]
    (c : R) (a : ℕ → R) (m q n : ℕ) :
    repeatedSum (fun i ↦ c * a i) m q n = c * repeatedSum a m q n := by
  induction m generalizing n with
  | zero => rfl
  | succ m ih =>
    simp only [repeatedSum_succ, ih, ← Finset.mul_sum]

/-- Right multiplication by a constant pulls out of a repeated sum. -/
theorem repeatedSum_mul_right {R : Type*} [NonUnitalNonAssocSemiring R]
    (a : ℕ → R) (c : R) (m q n : ℕ) :
    repeatedSum (fun i ↦ a i * c) m q n = repeatedSum a m q n * c := by
  induction m generalizing n with
  | zero => rfl
  | succ m ih =>
    simp only [repeatedSum_succ, ih, ← Finset.sum_mul]

/-- Congruence for `repeatedSum` on `Finset.Icc q n` when `q ≤ n`. -/
theorem repeatedSum_congr {α : Type*} [AddCommMonoid α] {a b : ℕ → α} (m : ℕ)
    {q n : ℕ} (hqn : q ≤ n) (h : ∀ i, q ≤ i → i ≤ n → a i = b i) :
    repeatedSum a m q n = repeatedSum b m q n := by
  induction m generalizing n with
  | zero => exact h n hqn (le_refl n)
  | succ m ih =>
    simp only [repeatedSum_succ]
    refine Finset.sum_congr rfl fun N hN ↦ ?_
    rw [Finset.mem_Icc] at hN
    exact ih hN.1 fun i hqi hiN ↦ h i hqi (hiN.trans hN.2)

/-- Congruence for positive-order `repeatedSum` without assuming `q ≤ n`. -/
theorem repeatedSum_succ_congr {α : Type*} [AddCommMonoid α] {a b : ℕ → α} (m q n : ℕ)
    (h : ∀ i, q ≤ i → i ≤ n → a i = b i) :
    repeatedSum a (m + 1) q n = repeatedSum b (m + 1) q n := by
  by_cases hqn : q ≤ n
  · exact repeatedSum_congr (m + 1) hqn h
  · have hlt : n < q := Nat.lt_of_not_ge hqn
    rw [repeatedSum_eq_zero_of_lt a m hlt, repeatedSum_eq_zero_of_lt b m hlt]

/-- Shifting the lower bound of a repeated sum from `q` to `0`. -/
theorem repeatedSum_shift {α : Type*} [AddCommMonoid α] (a : ℕ → α) (m q n : ℕ) :
    repeatedSum (fun i ↦ a (i + q)) m 0 n = repeatedSum a m q (n + q) := by
  induction m generalizing n with
  | zero => rfl
  | succ m ih =>
    simp only [repeatedSum_succ]
    have hIcc : Finset.Icc q (n + q) = (Finset.Icc 0 n).image (· + q) := by
      ext x
      simp only [Finset.mem_Icc, zero_le, true_and, Finset.mem_image]
      constructor
      · intro ⟨hqx, hxn⟩
        exact ⟨x - q, by omega, by omega⟩
      · rintro ⟨y, hyn, rfl⟩
        exact ⟨by omega, by omega⟩
    rw [hIcc, Finset.sum_image (fun x _ y _ h ↦ Nat.add_right_cancel h)]
    exact Finset.sum_congr rfl fun N _ ↦ ih N

/-- Shifting a repeated sum with lower bound `q ≤ n` to lower bound `0` and upper bound `n - q`. -/
theorem repeatedSum_shift_of_le {α : Type*} [AddCommMonoid α] (a : ℕ → α) (m : ℕ)
    {q n : ℕ} (hqn : q ≤ n) :
    repeatedSum a m q n = repeatedSum (fun i ↦ a (i + q)) m 0 (n - q) := by
  rw [repeatedSum_shift, Nat.sub_add_cancel hqn]

/-- Composing a `k`-fold repeated sum with an `m`-fold repeated sum yields the `(k + m)`-fold
repeated sum. -/
theorem repeatedSum_add_order {α : Type*} [AddCommMonoid α] (a : ℕ → α) (k m q n : ℕ) :
    repeatedSum (fun N ↦ repeatedSum a m q N) k q n = repeatedSum a (k + m) q n := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    simp only [repeatedSum_succ, Nat.succ_add, ih]

/-- Casting a natural-number repeated sum into any `AddCommMonoidWithOne`. -/
theorem repeatedSum_cast {R : Type*} [AddCommMonoidWithOne R] (a : ℕ → ℕ) (m q n : ℕ) :
    ((repeatedSum a m q n : ℕ) : R) = repeatedSum (fun i ↦ (a i : R)) m q n := by
  induction m generalizing n with
  | zero => rfl
  | succ m ih =>
    simp only [repeatedSum_succ, Nat.cast_sum, ih]

/-- The `(k + 1)`-fold repeated sum
$\sum_{N_{k+1}=q}^n \cdots \sum_{N_2=q}^{N_3} \sum_{N_1=q}^{N_2} f(N_2, N_1)$
whose summand depends on the two innermost indices `N₂` and `N₁` (with `N₂ = n` when `k = 0`). -/
@[expose] def repeatedBiSeqSum {α : Type*} [AddCommMonoid α] (f : ℕ → ℕ → α) : ℕ → ℕ → ℕ → α
  | 0, q, n => ∑ N₁ ∈ Finset.Icc q n, f n N₁
  | k + 1, q, n => ∑ N ∈ Finset.Icc q n, repeatedBiSeqSum f k q N

@[simp]
theorem repeatedBiSeqSum_zero {α : Type*} [AddCommMonoid α] (f : ℕ → ℕ → α) (q n : ℕ) :
    repeatedBiSeqSum f 0 q n = ∑ N₁ ∈ Finset.Icc q n, f n N₁ :=
  rfl

@[simp]
theorem repeatedBiSeqSum_succ {α : Type*} [AddCommMonoid α] (f : ℕ → ℕ → α) (k q n : ℕ) :
    repeatedBiSeqSum f (k + 1) q n = ∑ N ∈ Finset.Icc q n, repeatedBiSeqSum f k q N :=
  rfl

/-- Expressing `repeatedBiSeqSum` as a `repeatedSum` of the innermost sum. -/
theorem repeatedBiSeqSum_eq_repeatedSum {α : Type*} [AddCommMonoid α]
    (f : ℕ → ℕ → α) (k q n : ℕ) :
    repeatedBiSeqSum f k q n = repeatedSum (fun N₂ ↦ ∑ N₁ ∈ Finset.Icc q N₂, f N₂ N₁) k q n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    simp only [repeatedBiSeqSum_succ, repeatedSum_succ, ih]

/-- The first backward difference $\Delta x_n = x_n - x_{n-1}$ of an integer-indexed sequence. -/
@[expose] def backwardDiff {G : Type*} [Sub G] (x : ℤ → G) (n : ℤ) : G :=
  x n - x (n - 1)

/-- The `m`-th backward difference $\Delta^m x_n$ of an integer-indexed sequence, defined
recursively by $\Delta^0 x_n = x_n$ and $\Delta^{m+1} x_n = \Delta^m x_n - \Delta^m x_{n-1}$. -/
@[expose] def iterBackwardDiff {G : Type*} [AddCommGroup G] : ℕ → (ℤ → G) → ℤ → G
  | 0, x => x
  | m + 1, x => backwardDiff (iterBackwardDiff m x)

@[simp]
theorem backwardDiff_apply {G : Type*} [Sub G] (x : ℤ → G) (n : ℤ) :
    backwardDiff x n = x n - x (n - 1) :=
  rfl

@[simp]
theorem iterBackwardDiff_zero {G : Type*} [AddCommGroup G] (x : ℤ → G) (n : ℤ) :
    iterBackwardDiff 0 x n = x n :=
  rfl

@[simp]
theorem iterBackwardDiff_succ {G : Type*} [AddCommGroup G] (m : ℕ) (x : ℤ → G) (n : ℤ) :
    iterBackwardDiff (m + 1) x n = iterBackwardDiff m x n - iterBackwardDiff m x (n - 1) :=
  rfl

/-- Composition law for iterated backward differences: $\Delta^{a+b} x = \Delta^a(\Delta^b x)$. -/
theorem iterBackwardDiff_add {G : Type*} [AddCommGroup G] (a b : ℕ) (x : ℤ → G) :
    iterBackwardDiff (a + b) x = iterBackwardDiff a (iterBackwardDiff b x) := by
  induction a with
  | zero =>
    rw [Nat.zero_add]
    rfl
  | succ a ih =>
    rw [Nat.succ_add]
    ext n
    simp [ih]

/-- Predicate asserting that `x : ℤ → G` is a repeated sequence of degree `m` with constant
`m`-th backward difference `δ` on positive indices (`x i = 0` for `i ≤ 0` and
`Δ^m x n = δ` for all `n ≥ 1`). -/
@[expose] def IsRepeatedSequence {G : Type*} [AddCommGroup G] (m : ℕ) (δ : G) (x : ℤ → G) : Prop :=
  (∀ i : ℤ, i ≤ 0 → x i = 0) ∧ (∀ n : ℕ, 1 ≤ n → iterBackwardDiff m x n = δ)

@[simp]
theorem isRepeatedSequence_iff {G : Type*} [AddCommGroup G] (m : ℕ) (δ : G) (x : ℤ → G) :
    IsRepeatedSequence m δ x ↔
      (∀ i : ℤ, i ≤ 0 → x i = 0) ∧ (∀ n : ℕ, 1 ≤ n → iterBackwardDiff m x n = δ) :=
  Iff.rfl

/-- The canonical repeated sequence $x_{n,m}^{(\delta)}$ of degree `m` and `m`-th difference `δ`,
extended by `0` for `n ≤ 0` and equal to `repeatedSum (fun _ ↦ (1 : ℕ)) m 1 n • δ` for
`n ≥ 1`. -/
@[expose] def repeatedSeq {G : Type*} [AddCommGroup G] (m : ℕ) (δ : G) (i : ℤ) : G :=
  if 1 ≤ i then repeatedSum (fun _ ↦ (1 : ℕ)) m 1 i.toNat • δ else 0

/-- The unity repeated sequence $\hat{x}_{n,m}$ of degree `m`, whose `m`-th backward difference
equals `1` for all `n ≥ 1` (and `0` for `n ≤ 0`). -/
@[expose] def unityRepeatedSeq {R : Type*} [Ring R] (m : ℕ) (i : ℤ) : R :=
  repeatedSeq m (1 : R) i

@[simp]
theorem repeatedSeq_of_nonpos {G : Type*} [AddCommGroup G] (m : ℕ) (δ : G)
    {i : ℤ} (hi : i ≤ 0) :
    repeatedSeq m δ i = 0 := by
  have hnot : ¬ (1 : ℤ) ≤ i := by omega
  simp [repeatedSeq, hnot]

@[simp]
theorem repeatedSeq_ofNat {G : Type*} [AddCommGroup G] (m : ℕ) (δ : G)
    {n : ℕ} (hn : 1 ≤ n) :
    repeatedSeq m δ n = repeatedSum (fun _ ↦ (1 : ℕ)) m 1 n • δ := by
  have h1 : (1 : ℤ) ≤ (n : ℤ) := Int.ofNat_le.mpr hn
  simp [repeatedSeq, h1]

@[simp]
theorem unityRepeatedSeq_of_nonpos {R : Type*} [Ring R] (m : ℕ) {i : ℤ} (hi : i ≤ 0) :
    unityRepeatedSeq (R := R) m i = 0 :=
  repeatedSeq_of_nonpos m (1 : R) hi

@[simp]
theorem unityRepeatedSeq_ofNat {R : Type*} [Ring R] (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    unityRepeatedSeq (R := R) m n = ((repeatedSum (fun _ ↦ (1 : ℕ)) m 1 n : ℕ) : R) := by
  simp [unityRepeatedSeq, repeatedSeq_ofNat m (1 : R) hn]

/-- Bridge between `Finset.Icc 1 n` reciprocal sums and `Mathlib`'s `harmonic`. -/
theorem sum_Icc_inv_eq_harmonic (n : ℕ) :
    (∑ i ∈ Finset.Icc 1 n, (i : ℚ)⁻¹) = harmonic n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, harmonic_succ]

/-- Expressing a shifted reciprocal sum `∑ i ∈ Finset.Icc (a + 1) b, (i : ℚ)⁻¹` as
`harmonic b - harmonic a` for `a ≤ b`. -/
theorem sum_Icc_succ_inv_eq_harmonic_sub {a b : ℕ} (hab : a ≤ b) :
    (∑ i ∈ Finset.Icc (a + 1) b, (i : ℚ)⁻¹) = harmonic b - harmonic a := by
  have hdisj : Disjoint (Finset.Icc 1 a) (Finset.Icc (a + 1) b) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_Icc] at hx1 hx2
    omega
  have hunion : Finset.Icc 1 a ∪ Finset.Icc (a + 1) b = Finset.Icc 1 b := by
    ext x
    simp only [Finset.mem_union, Finset.mem_Icc]
    omega
  have hsum := Finset.sum_union hdisj (f := fun i : ℕ ↦ (i : ℚ)⁻¹)
  rw [hunion, sum_Icc_inv_eq_harmonic b, sum_Icc_inv_eq_harmonic a] at hsum
  linarith

end

end Papers.arxiv_2102_12391
