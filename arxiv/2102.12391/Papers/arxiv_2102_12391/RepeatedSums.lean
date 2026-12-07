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

public import Mathlib.Data.Nat.Choose.Sum
public import Papers.arxiv_2102_12391.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reduction and Variation Formulas for Repeated Sums

This module formalizes Section 5 of Roudy El Haddad, *Repeated Sums and Binomial Coefficients*
(`arXiv:2102.12391v2`, lines 931–1233 of `Repeated_Sums_2.tex`), establishing variation formulas,
binomial reduction formulas for repeated sums and repeated binomial-sequence sums, and
harmonic-sum identities, all verified under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2102_12391.theorem_5_variation_all` and `theorem_5_variation_partial`:
  complete and partial variation formulas expressing $S_{m,q,n+1}(a)$ in terms of $S_{k,q,n}(a)$.
- `Papers.arxiv_2102_12391.theorem_5_1` and `corollary_5_1`: binomial reduction of an
  `m`-fold repeated sum to a single weighted sum.
- `Papers.arxiv_2102_12391.theorem_5_2`, `theorem_5_3`, `lemma_5_1`, `lemma_5_2`, and
  `theorem_5_4`: repeated harmonic sum reductions and reciprocal-product harmonic identities.
- `Papers.arxiv_2102_12391.theorem_5_6`, `corollary_5_3`, `theorem_5_5`, and `corollary_5_2`:
  reduction formulas for repeated binomial-sequence sums.

## Source correspondence

- Section 5.1.1 (lines 945–992): `theorem_5_variation_all`, `theorem_5_variation_partial`.
- Section 5.1.2 (lines 993–1027): `theorem_5_1` (``),
  `corollary_5_1` (``).
- Section 5.1.3 (lines 1028–1186): `theorem_5_2` (``), `theorem_5_3` (``),
  `lemma_5_1` (``), `lemma_5_2` (``), `theorem_5_4` (``).
- Section 5.2 (lines 1187–1232): `theorem_5_6` (``), `corollary_5_3` (``),
  `theorem_5_5` (``), `corollary_5_2` (``).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2102_12391

public section

/-! ### Private Helpers -/

/-- Swapping the order of summation in a triangular double sum over `Finset.Icc`. -/
private theorem sum_Icc_Icc_swap {β : Type*} [AddCommMonoid β]
    (f : ℕ → ℕ → β) (q n : ℕ) :
    ∑ N₂ ∈ Finset.Icc q n, ∑ N₁ ∈ Finset.Icc q N₂, f N₂ N₁ =
      ∑ N₁ ∈ Finset.Icc q n, ∑ N₂ ∈ Finset.Icc N₁ n, f N₂ N₁ := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_Icc] at hp ⊢
    omega
  · intro p₁ _ p₂ _ h
    cases p₁
    cases p₂
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
    rcases h with ⟨rfl, rfl⟩
    rfl
  · intro b hb
    simp only [Finset.mem_sigma, Finset.mem_Icc] at hb
    refine ⟨⟨b.2, b.1⟩, ?_, rfl⟩
    simp only [Finset.mem_sigma, Finset.mem_Icc]
    omega
  · intro p _
    rfl

/-- Hockey-stick identity `∑ j ∈ Finset.Icc 0 d, (j + m).choose m = (d + m + 1).choose (m + 1)`. -/
private theorem sum_Icc_zero_choose_add (d m : ℕ) :
    ∑ j ∈ Finset.Icc 0 d, (j + m).choose m = (d + m + 1).choose (m + 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_Icc_succ_top (Nat.zero_le _), ih,
      show d + 1 + m = d + m + 1 by omega]
    conv_rhs =>
      rw [show d + m + 1 + 1 = (d + m + 1) + 1 by omega, Nat.choose_succ_succ]
    rw [Nat.add_comm]

/-- Reindexing the hockey-stick identity to `∑ N ∈ Finset.Icc i n, (N + m - i).choose m`. -/
private theorem sum_Icc_choose_sub_add {i n : ℕ} (hin : i ≤ n) (m : ℕ) :
    ∑ N ∈ Finset.Icc i n, (N + m - i).choose m = (n + m + 1 - i).choose (m + 1) := by
  have hIcc : Finset.Icc i n = (Finset.Icc 0 (n - i)).image (· + i) := by
    ext x
    simp only [Finset.mem_Icc, zero_le, true_and, Finset.mem_image]
    constructor
    · intro ⟨hix, hxn⟩
      exact ⟨x - i, by omega, by omega⟩
    · rintro ⟨y, hyn, rfl⟩
      exact ⟨by omega, by omega⟩
  rw [hIcc, Finset.sum_image (fun x _ y _ h ↦ Nat.add_right_cancel h)]
  have hcongr : ∑ j ∈ Finset.Icc 0 (n - i), (j + i + m - i).choose m =
      ∑ j ∈ Finset.Icc 0 (n - i), (j + m).choose m := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    omega
  rw [hcongr, sum_Icc_zero_choose_add]
  congr 1
  omega

/-- Distributing a sum of natural numbers on the left of scalar multiplication. -/
private theorem sum_nsmul_left {ι : Type*} {M : Type*} [AddCommMonoid M]
    (s : Finset ι) (f : ι → ℕ) (x : M) :
    (∑ i ∈ s, f i) • x = ∑ i ∈ s, f i • x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_nsmul, ih]

/-- Pascal-type recurrence for
`((n + m).choose m : ℚ) * ∑ i ∈ Finset.Icc (m + 1) (n + m), (i : ℚ)⁻¹`. -/
private theorem choose_harmonic_rhs_succ (m n : ℕ) :
    ((n + 1 + (m + 1)).choose (m + 1) : ℚ) *
        (∑ i ∈ Finset.Icc (m + 2) (n + 1 + (m + 1)), (i : ℚ)⁻¹) =
      ((n + (m + 1)).choose (m + 1) : ℚ) *
          (∑ i ∈ Finset.Icc (m + 2) (n + (m + 1)), (i : ℚ)⁻¹) +
        ((n + 1 + m).choose m : ℚ) *
          (∑ i ∈ Finset.Icc (m + 1) (n + 1 + m), (i : ℚ)⁻¹) := by
  rw [sum_Icc_succ_inv_eq_harmonic_sub (by omega : m + 1 ≤ n + 1 + (m + 1)),
    sum_Icc_succ_inv_eq_harmonic_sub (by omega : m + 1 ≤ n + (m + 1)),
    sum_Icc_succ_inv_eq_harmonic_sub (by omega : m ≤ n + 1 + m)]
  have h1 : n + 1 + (m + 1) = (n + 1 + m) + 1 := by omega
  have h2 : n + 1 + m = (n + m) + 1 := by omega
  have h3 : n + (m + 1) = n + m + 1 := by omega
  have hchoose : ((n + 1 + (m + 1)).choose (m + 1) : ℚ) =
      ((n + (m + 1)).choose (m + 1) : ℚ) + ((n + 1 + m).choose m : ℚ) := by
    rw [show n + 1 + (m + 1) = (n + (m + 1)) + 1 by omega,
      show n + 1 + m = n + (m + 1) by omega, Nat.choose_succ_succ]
    push_cast
    ring
  have hchoose_mul :
      ((n + 1 + (m + 1)).choose (m + 1) : ℚ) * ((n + 1 + (m + 1) : ℕ) : ℚ)⁻¹ =
        ((n + 1 + m).choose m : ℚ) * ((m + 1 : ℕ) : ℚ)⁻¹ := by
    have hnat : (n + 1 + (m + 1)).choose (m + 1) * (m + 1) =
        (n + 1 + m).choose m * (n + 1 + (m + 1)) := by
      rw [show n + 1 + (m + 1) = (n + 1 + m) + 1 by omega, ← Nat.add_one_mul_choose_eq,
        Nat.mul_comm]
    have hq : ((n + 1 + (m + 1)).choose (m + 1) : ℚ) * ((m + 1 : ℕ) : ℚ) =
        ((n + 1 + m).choose m : ℚ) * ((n + 1 + (m + 1) : ℕ) : ℚ) := by
      exact_mod_cast hnat
    have hm1 : ((m + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hnm2 : ((n + 1 + (m + 1) : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
    linarith
  conv_lhs =>
    arg 2
    rw [h1, harmonic_succ (n + 1 + m), harmonic_succ m]
  conv_rhs =>
    arg 1
    arg 2
    rw [h3, harmonic_succ m]
  rw [hchoose]
  have hHarmEq : harmonic (n + 1 + m) = harmonic (n + m + 1) := by rw [h2]
  rw [hHarmEq]
  have hsub :
      (((n + (m + 1)).choose (m + 1) : ℚ) + ((n + 1 + m).choose m : ℚ)) *
          (harmonic (n + m + 1) + ((n + 1 + m + 1 : ℕ) : ℚ)⁻¹ -
            (harmonic m + ((m + 1 : ℕ) : ℚ)⁻¹)) =
        ((n + (m + 1)).choose (m + 1) : ℚ) *
            (harmonic (n + m + 1) - (harmonic m + ((m + 1 : ℕ) : ℚ)⁻¹)) +
          ((n + 1 + m).choose m : ℚ) * (harmonic (n + m + 1) - harmonic m) +
          (((n + (m + 1)).choose (m + 1) : ℚ) + ((n + 1 + m).choose m : ℚ)) *
            ((n + 1 + m + 1 : ℕ) : ℚ)⁻¹ -
          ((n + 1 + m).choose m : ℚ) * ((m + 1 : ℕ) : ℚ)⁻¹ := by
    ring
  rw [hsub, ← hchoose, ← h1, hchoose_mul]
  ring

/-- Binomial quotient identity
`((n + m - i).choose m : ℚ) / ((n + m).choose m : ℚ) = (n.choose i : ℚ) / ((n + m).choose i : ℚ)`.
-/
private theorem choose_div_choose_eq {i n : ℕ} (hin : i ≤ n) (m : ℕ) :
    ((n + m - i).choose m : ℚ) / ((n + m).choose m : ℚ) =
      (n.choose i : ℚ) / ((n + m).choose i : ℚ) := by
  have hmul : (n + m).choose n * n.choose i = (n + m).choose i * (n + m - i).choose (n - i) :=
    Nat.choose_mul hin
  have hsym1 : (n + m).choose n = (n + m).choose m := by
    rw [← Nat.choose_symm (by omega : n ≤ n + m)]
    congr 1
    omega
  have hsym2 : (n + m - i).choose (n - i) = (n + m - i).choose m := by
    rw [← Nat.choose_symm (by omega : n - i ≤ n + m - i)]
    congr 1
    omega
  rw [hsym1, hsym2] at hmul
  have hq : ((n + m).choose m : ℚ) * (n.choose i : ℚ) =
      ((n + m).choose i : ℚ) * ((n + m - i).choose m : ℚ) := by
    exact_mod_cast hmul
  have hd1 : ((n + m).choose m : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hd2 : ((n + m).choose i : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  field_simp
  linarith

/-- Product expansion `(n.choose i : ℚ) / ((n + m).choose i : ℚ)` as a finite product over
`Finset.range i`. -/
private theorem choose_div_choose_eq_prod {i n : ℕ} (hin : i ≤ n) (m : ℕ) :
    (n.choose i : ℚ) / ((n + m).choose i : ℚ) =
      ∏ k ∈ Finset.range i, ((n - k : ℕ) : ℚ) / ((n + m - k : ℕ) : ℚ) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Finset.prod_range_succ, ← ih (by omega)]
    have h1 : n.choose (i + 1) * (i + 1) = n.choose i * (n - i) := by
      rw [Nat.mul_comm, ← Nat.choose_succ_right_eq n i, Nat.mul_comm]
    have h2 : (n + m).choose (i + 1) * (i + 1) = (n + m).choose i * (n + m - i) := by
      rw [Nat.mul_comm, ← Nat.choose_succ_right_eq (n + m) i, Nat.mul_comm]
    have hq1 : (n.choose (i + 1) : ℚ) * ((i + 1 : ℕ) : ℚ) =
        (n.choose i : ℚ) * ((n - i : ℕ) : ℚ) := by
      exact_mod_cast h1
    have hq2 : ((n + m).choose (i + 1) : ℚ) * ((i + 1 : ℕ) : ℚ) =
        ((n + m).choose i : ℚ) * ((n + m - i : ℕ) : ℚ) := by
      exact_mod_cast h2
    have hi1 : ((i + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hd1 : ((n + m).choose i : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    have hd2 : ((n + m).choose (i + 1) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    have hd3 : ((n + m - i : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
    apply mul_right_cancel₀ hi1
    calc
      (n.choose (i + 1) : ℚ) * ((n + m).choose i : ℚ) * ((n + m - i : ℕ) : ℚ) *
          ((i + 1 : ℕ) : ℚ)
        = ((n.choose (i + 1) : ℚ) * ((i + 1 : ℕ) : ℚ)) *
            (((n + m).choose i : ℚ) * ((n + m - i : ℕ) : ℚ)) := by ring
      _ = ((n.choose i : ℚ) * ((n - i : ℕ) : ℚ)) *
            (((n + m).choose (i + 1) : ℚ) * ((i + 1 : ℕ) : ℚ)) := by rw [hq1, hq2]
      _ = ((n + m).choose (i + 1) : ℚ) * (n.choose i : ℚ) * ((n - i : ℕ) : ℚ) *
            ((i + 1 : ℕ) : ℚ) := by ring

/-- Splitting `Finset.Icc 1 (a + b)` at `a`. -/
private theorem sum_Icc_one_add {β : Type*} [AddCommMonoid β] (f : ℕ → β) (a b : ℕ) :
    ∑ i ∈ Finset.Icc 1 (a + b), f i =
      (∑ i ∈ Finset.Icc 1 a, f i) + ∑ i ∈ Finset.Icc (a + 1) (a + b), f i := by
  have hdisj : Disjoint (Finset.Icc 1 a) (Finset.Icc (a + 1) (a + b)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_Icc] at hx1 hx2
    omega
  have hunion : Finset.Icc 1 a ∪ Finset.Icc (a + 1) (a + b) = Finset.Icc 1 (a + b) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_Icc]
    omega
  rw [← hunion, Finset.sum_union hdisj]

/-- Reflecting `Finset.Icc (a + 1) (a + b)` onto `Finset.Icc 1 b` via `i ↦ a + b + 1 - i`. -/
private theorem sum_Icc_reflect {β : Type*} [AddCommMonoid β] (f : ℕ → β) (a b : ℕ) :
    ∑ i ∈ Finset.Icc (a + 1) (a + b), f i = ∑ i ∈ Finset.Icc 1 b, f (a + b + 1 - i) := by
  refine Finset.sum_bij (fun i _ ↦ a + b + 1 - i) ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_Icc] at hi ⊢
    omega
  · intro i₁ hi₁ i₂ hi₂ h
    rw [Finset.mem_Icc] at hi₁ hi₂
    omega
  · intro j hj
    rw [Finset.mem_Icc] at hj
    refine ⟨a + b + 1 - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro i hi
    rw [Finset.mem_Icc] at hi
    congr 1
    omega

/-! ### Section 5.1.1: Variation Formulas -/

/-- Complete variation formula expressing `repeatedSum a (m + 1) q (n + 1)` as the sum of
repeated sums of orders `1` through `m + 1` up to `n` plus the zero-order term `a (n + 1)`. -/
theorem theorem_5_variation_all {α : Type*} [AddCommMonoid α]
    (a : ℕ → α) (m q n : ℕ) (hqn : q ≤ n) :
    repeatedSum a (m + 1) q (n + 1) =
      (∑ k ∈ Finset.Icc 1 (m + 1), repeatedSum a k q n) + repeatedSum a 0 q (n + 1) := by
  induction m with
  | zero =>
    rw [repeatedSum_succ, Finset.sum_Icc_succ_top (by omega : q ≤ n + 1),
      Finset.Icc_self, Finset.sum_singleton, repeatedSum_succ]
  | succ m ih =>
    rw [repeatedSum_succ, Finset.sum_Icc_succ_top (by omega : q ≤ n + 1),
      ← repeatedSum_succ, ih,
      Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1 + 1)]
    ac_rfl

/-- Partial variation formula expressing `repeatedSum a (m + 1) q (n + 1)` in terms of
repeated sums of orders `p + 2` through `m + 1` up to `n` plus the `(p + 1)`-fold repeated sum
up to `n + 1`. -/
theorem theorem_5_variation_partial {α : Type*} [AddCommMonoid α]
    (a : ℕ → α) (m p q n : ℕ) (hqn : q ≤ n) (hpm : p ≤ m) :
    repeatedSum a (m + 1) q (n + 1) =
      (∑ k ∈ Finset.Icc (p + 2) (m + 1), repeatedSum a k q n) +
        repeatedSum a (p + 1) q (n + 1) := by
  induction m, hpm using Nat.le_induction with
  | base =>
    simp
  | succ m hpm ih =>
    rw [repeatedSum_succ, Finset.sum_Icc_succ_top (by omega : q ≤ n + 1),
      ← repeatedSum_succ, ih,
      Finset.sum_Icc_succ_top (by omega : p + 2 ≤ m + 1 + 1)]
    ac_rfl

/-! ### Section 5.1.2: Reduction Formula -/

/-- Binomial reduction formula expressing an `(m + 1)`-fold repeated sum on `[q, n]` as a single
sum weighted by `(n + m - i).choose m`. -/
theorem theorem_5_1 {α : Type*} [AddCommMonoid α]
    (a : ℕ → α) (m q n : ℕ) (hqn : q ≤ n) :
    repeatedSum a (m + 1) q n =
      ∑ i ∈ Finset.Icc q n, (n + m - i).choose m • a i := by
  induction m generalizing n with
  | zero =>
    rw [repeatedSum_one]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp
  | succ m ih =>
    rw [repeatedSum_succ]
    have hcongr : ∑ N ∈ Finset.Icc q n, repeatedSum a (m + 1) q N =
        ∑ N ∈ Finset.Icc q n, ∑ i ∈ Finset.Icc q N, (N + m - i).choose m • a i := by
      refine Finset.sum_congr rfl fun N hN ↦ ?_
      rw [Finset.mem_Icc] at hN
      exact ih N hN.1
    rw [hcongr, sum_Icc_Icc_swap]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    rw [← sum_nsmul_left, sum_Icc_choose_sub_add hi.2 m]
    congr 2

/-- Specialization of the binomial reduction formula to repeated sums starting at `1`. -/
theorem corollary_5_1 {α : Type*} [AddCommMonoid α]
    (a : ℕ → α) (m n : ℕ) (hn : 1 ≤ n) :
    repeatedSum a (m + 1) 1 n =
      ∑ i ∈ Finset.Icc 1 n, (n + m - i).choose m • a i :=
  theorem_5_1 a m 1 n hn

/-! ### Section 5.1.3: Application to Harmonic Sums and Repeated Harmonic Sums -/

/-- Reduction of an `(m + 1)`-fold repeated harmonic sum to a weighted reciprocal sum and a
shifted harmonic sum multiplied by `(n + m).choose m`. -/
theorem theorem_5_2 (m n : ℕ) (hn : 1 ≤ n) :
    (repeatedSum (fun N₁ ↦ (N₁ : ℚ)⁻¹) (m + 1) 1 n =
      ∑ i ∈ Finset.Icc 1 n, ((n + m - i).choose m : ℚ) * (i : ℚ)⁻¹) ∧
    (∑ i ∈ Finset.Icc 1 n, ((n + m - i).choose m : ℚ) * (i : ℚ)⁻¹ =
      ((n + m).choose m : ℚ) * ∑ i ∈ Finset.Icc (m + 1) (n + m), (i : ℚ)⁻¹) := by
  have hfirst : ∀ m n : ℕ, 1 ≤ n →
      repeatedSum (fun N₁ ↦ (N₁ : ℚ)⁻¹) (m + 1) 1 n =
        ∑ i ∈ Finset.Icc 1 n, ((n + m - i).choose m : ℚ) * (i : ℚ)⁻¹ := by
    intro m' n' hn'
    rw [corollary_5_1 (fun N₁ ↦ (N₁ : ℚ)⁻¹) m' n' hn']
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [nsmul_eq_mul]
  refine ⟨hfirst m n hn, ?_⟩
  rw [← hfirst m n hn]
  induction m generalizing n with
  | zero =>
    rw [repeatedSum_one]
    simp
  | succ m ihm =>
    induction n, hn using Nat.le_induction with
    | base =>
      have h1 : repeatedSum (fun N₁ ↦ (N₁ : ℚ)⁻¹) (m + 2) 1 1 = 1 := by
        rw [repeatedSum_self]
        norm_num
      have h2 : ((1 + (m + 1)).choose (m + 1) : ℚ) *
          ∑ i ∈ Finset.Icc (m + 2) (1 + (m + 1)), (i : ℚ)⁻¹ = 1 := by
        rw [show 1 + (m + 1) = m + 2 by omega, Finset.Icc_self, Finset.sum_singleton,
          show m + 2 = (m + 1) + 1 by omega, Nat.choose_succ_self_right]
        push_cast
        have hm2 : ((m : ℚ) + 1 + 1) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℚ) m]
        field_simp
      rw [h1, h2]
    | succ n hn ihn =>
      rw [repeatedSum_succ, Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1),
        ← repeatedSum_succ, ihn, ihm (n + 1) (by omega),
        ← choose_harmonic_rhs_succ m n]

/-- Binomial-quotient and finite-product representations of the shifted harmonic sum
`∑ i ∈ Finset.Icc (1 + m) (n + m), (i : ℚ)⁻¹`. -/
theorem theorem_5_3 (m n : ℕ) (hn : 1 ≤ n) :
    (∑ i ∈ Finset.Icc 1 n, ((n.choose i : ℚ) / ((n + m).choose i : ℚ)) * (i : ℚ)⁻¹ =
      ∑ i ∈ Finset.Icc 1 n,
        (∏ k ∈ Finset.range i, ((n - k : ℕ) : ℚ) / ((n + m - k : ℕ) : ℚ)) * (i : ℚ)⁻¹) ∧
    (∑ i ∈ Finset.Icc 1 n,
        (∏ k ∈ Finset.range i, ((n - k : ℕ) : ℚ) / ((n + m - k : ℕ) : ℚ)) * (i : ℚ)⁻¹ =
      ∑ i ∈ Finset.Icc (1 + m) (n + m), (i : ℚ)⁻¹) := by
  have h1 : ∑ i ∈ Finset.Icc 1 n, ((n.choose i : ℚ) / ((n + m).choose i : ℚ)) * (i : ℚ)⁻¹ =
      ∑ i ∈ Finset.Icc 1 n,
        (∏ k ∈ Finset.range i, ((n - k : ℕ) : ℚ) / ((n + m - k : ℕ) : ℚ)) * (i : ℚ)⁻¹ := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    rw [choose_div_choose_eq_prod hi.2 m]
  refine ⟨h1, ?_⟩
  rw [← h1]
  have ht52 := (theorem_5_2 m n hn).2
  have hd : ((n + m).choose m : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hdiv :
      (∑ i ∈ Finset.Icc 1 n, ((n + m - i).choose m : ℚ) * (i : ℚ)⁻¹) / ((n + m).choose m : ℚ) =
        ∑ i ∈ Finset.Icc (1 + m) (n + m), (i : ℚ)⁻¹ := by
    rw [ht52, mul_div_cancel_left₀ _ hd, Nat.add_comm 1 m]
  rw [← hdiv, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_Icc] at hi
  rw [← div_eq_mul_inv, ← choose_div_choose_eq hi.2 m]
  ring

/-- Even-length harmonic sum identity pairing `i` with `2 * k + 1 - i`. -/
theorem lemma_5_1 (k : ℕ) (hk : 1 ≤ k) :
    (∑ i ∈ Finset.Icc 1 (2 * k), (i : ℚ)⁻¹ =
      (2 * k + 1 : ℚ) * ∑ i ∈ Finset.Icc 1 k, (((2 * k + 1 - i) * i : ℕ) : ℚ)⁻¹) ∧
    ((2 * k + 1 : ℚ) * ∑ i ∈ Finset.Icc 1 k, (((2 * k + 1 - i) * i : ℕ) : ℚ)⁻¹ =
      ((2 * k + 1 : ℚ) / 2) * ∑ i ∈ Finset.Icc 1 (2 * k), (((2 * k + 1 - i) * i : ℕ) : ℚ)⁻¹) := by
  have hsplit1 : ∑ i ∈ Finset.Icc 1 (2 * k), (i : ℚ)⁻¹ =
      (2 * k + 1 : ℚ) * ∑ i ∈ Finset.Icc 1 k, (((2 * k + 1 - i) * i : ℕ) : ℚ)⁻¹ := by
    rw [show 2 * k = k + k by omega, sum_Icc_one_add, sum_Icc_reflect,
      show k + k + 1 = 2 * k + 1 by omega, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    have hi0 : (i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hci0 : ((2 * k + 1 - i : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsum : ((2 * k + 1 - i : ℕ) : ℚ) + (i : ℚ) = (2 * k + 1 : ℚ) := by
      have hnat : (2 * k + 1 - i) + i = 2 * k + 1 := by omega
      exact_mod_cast hnat
    have hmul : (((2 * k + 1 - i) * i : ℕ) : ℚ) = ((2 * k + 1 - i : ℕ) : ℚ) * (i : ℚ) := by
      push_cast
      ring
    rw [hmul]
    field_simp
    linarith
  have hsplit2 : ∑ i ∈ Finset.Icc 1 (2 * k), (((2 * k + 1 - i) * i : ℕ) : ℚ)⁻¹ =
      2 * ∑ i ∈ Finset.Icc 1 k, (((2 * k + 1 - i) * i : ℕ) : ℚ)⁻¹ := by
    rw [show 2 * k = k + k by omega, sum_Icc_one_add, sum_Icc_reflect,
      show k + k + 1 = 2 * k + 1 by omega]
    have hsym :
        ∑ i ∈ Finset.Icc 1 k,
            (((2 * k + 1 - (2 * k + 1 - i)) * (2 * k + 1 - i) : ℕ) : ℚ)⁻¹ =
          ∑ i ∈ Finset.Icc 1 k, (((2 * k + 1 - i) * i : ℕ) : ℚ)⁻¹ := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_Icc] at hi
      congr 2
      have hsub : 2 * k + 1 - (2 * k + 1 - i) = i := by omega
      rw [hsub, Nat.mul_comm]
    rw [hsym]
    ring
  refine ⟨hsplit1, ?_⟩
  rw [hsplit2]
  ring

/-- Odd-length harmonic sum identity pairing `i` with `2 * k - i`. -/
theorem lemma_5_2 (k : ℕ) (hk : 1 ≤ k) :
    (∑ i ∈ Finset.Icc 1 (2 * k - 1), (i : ℚ)⁻¹ =
      (2 * k : ℚ) * ∑ i ∈ Finset.Icc 1 k, (((2 * k - i) * i : ℕ) : ℚ)⁻¹ - (k : ℚ)⁻¹) ∧
    ((2 * k : ℚ) * ∑ i ∈ Finset.Icc 1 k, (((2 * k - i) * i : ℕ) : ℚ)⁻¹ - (k : ℚ)⁻¹ =
      (2 * k : ℚ) * ∑ i ∈ Finset.Icc 1 (k - 1), (((2 * k - i) * i : ℕ) : ℚ)⁻¹ + (k : ℚ)⁻¹) ∧
    ((2 * k : ℚ) * ∑ i ∈ Finset.Icc 1 (k - 1), (((2 * k - i) * i : ℕ) : ℚ)⁻¹ + (k : ℚ)⁻¹ =
      (k : ℚ) * ∑ i ∈ Finset.Icc 1 (2 * k - 1), (((2 * k - i) * i : ℕ) : ℚ)⁻¹) := by
  have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmid :
      (2 * k : ℚ) * ∑ i ∈ Finset.Icc 1 k, (((2 * k - i) * i : ℕ) : ℚ)⁻¹ - (k : ℚ)⁻¹ =
        (2 * k : ℚ) * ∑ i ∈ Finset.Icc 1 (k - 1), (((2 * k - i) * i : ℕ) : ℚ)⁻¹ + (k : ℚ)⁻¹ := by
    have hk_eq : k = (k - 1) + 1 := by omega
    conv_lhs => rw [hk_eq, Finset.sum_Icc_succ_top (by omega : 1 ≤ (k - 1) + 1), ← hk_eq]
    have hdiag : (((2 * k - k) * k : ℕ) : ℚ) = (k : ℚ) * (k : ℚ) := by
      rw [show 2 * k - k = k by omega]
      push_cast
      ring
    rw [hdiag]
    field_simp
    ring
  have hfirst :
      ∑ i ∈ Finset.Icc 1 (2 * k - 1), (i : ℚ)⁻¹ =
        (2 * k : ℚ) * ∑ i ∈ Finset.Icc 1 (k - 1), (((2 * k - i) * i : ℕ) : ℚ)⁻¹ + (k : ℚ)⁻¹ := by
    have hk_eq : k = (k - 1) + 1 := by omega
    rw [show 2 * k - 1 = k + (k - 1) by omega, sum_Icc_one_add, sum_Icc_reflect,
      show k + (k - 1) + 1 = 2 * k by omega]
    conv_lhs =>
      arg 1
      rw [hk_eq, Finset.sum_Icc_succ_top (by omega : 1 ≤ (k - 1) + 1), ← hk_eq]
    have hpair :
        (∑ i ∈ Finset.Icc 1 (k - 1), (i : ℚ)⁻¹) +
            ∑ i ∈ Finset.Icc 1 (k - 1), ((2 * k - i : ℕ) : ℚ)⁻¹ =
          (2 * k : ℚ) * ∑ i ∈ Finset.Icc 1 (k - 1), (((2 * k - i) * i : ℕ) : ℚ)⁻¹ := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_Icc] at hi
      have hi0 : (i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hci0 : ((2 * k - i : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hsum : ((2 * k - i : ℕ) : ℚ) + (i : ℚ) = (2 * k : ℚ) := by
        have hnat : (2 * k - i) + i = 2 * k := by omega
        exact_mod_cast hnat
      have hmul : (((2 * k - i) * i : ℕ) : ℚ) = ((2 * k - i : ℕ) : ℚ) * (i : ℚ) := by
        push_cast
        ring
      rw [hmul]
      field_simp
      linarith
    linarith
  have hlast :
      (k : ℚ) * ∑ i ∈ Finset.Icc 1 (2 * k - 1), (((2 * k - i) * i : ℕ) : ℚ)⁻¹ =
        (2 * k : ℚ) * ∑ i ∈ Finset.Icc 1 (k - 1), (((2 * k - i) * i : ℕ) : ℚ)⁻¹ + (k : ℚ)⁻¹ := by
    rw [show 2 * k - 1 = k + (k - 1) by omega, sum_Icc_one_add, sum_Icc_reflect,
      show k + (k - 1) + 1 = 2 * k by omega]
    have hsym :
        ∑ i ∈ Finset.Icc 1 (k - 1),
            (((2 * k - (2 * k - i)) * (2 * k - i) : ℕ) : ℚ)⁻¹ =
          ∑ i ∈ Finset.Icc 1 (k - 1), (((2 * k - i) * i : ℕ) : ℚ)⁻¹ := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_Icc] at hi
      congr 2
      have hsub : 2 * k - (2 * k - i) = i := by omega
      rw [hsub, Nat.mul_comm]
    have hk_eq : k = (k - 1) + 1 := by omega
    rw [hsym]
    conv_lhs =>
      arg 2
      arg 1
      rw [hk_eq, Finset.sum_Icc_succ_top (by omega : 1 ≤ (k - 1) + 1), ← hk_eq]
    have hdiag : (((2 * k - k) * k : ℕ) : ℚ) = (k : ℚ) * (k : ℚ) := by
      rw [show 2 * k - k = k by omega]
      push_cast
      ring
    rw [hdiag]
    field_simp
    ring
  exact ⟨hfirst.trans hmid.symm, hmid, hlast.symm⟩

/-- General harmonic sum identity relating the reciprocal-product sum over `Finset.Icc 1 n` to
the `n`-th harmonic sum `∑ i ∈ Finset.Icc 1 n, (i : ℚ)⁻¹` for all `n ≥ 1`. -/
theorem theorem_5_4 (n : ℕ) (hn : 1 ≤ n) :
    ((n + 1 : ℚ) / 2) * ∑ i ∈ Finset.Icc 1 n, (((n + 1 - i) * i : ℕ) : ℚ)⁻¹ =
      ∑ i ∈ Finset.Icc 1 n, (i : ℚ)⁻¹ := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hk : 1 ≤ k := by omega
    have hl := lemma_5_1 k hk
    have h2k : k + k = 2 * k := by omega
    rw [h2k]
    have hcast : (((2 * k : ℕ) : ℚ) + 1) = (2 * (k : ℚ) + 1) := by
      push_cast
      ring
    rw [hcast]
    exact (hl.1.trans hl.2).symm
  · have hk : 1 ≤ k + 1 := by omega
    have hl := lemma_5_2 (k + 1) hk
    have hodd : 2 * k + 1 = 2 * (k + 1) - 1 := by omega
    have hcoeff : ((2 * k + 1 : ℕ) + 1 : ℚ) / 2 = ((k + 1 : ℕ) : ℚ) := by
      push_cast
      ring
    rw [hcoeff, hodd]
    exact (hl.1.trans (hl.2.1.trans hl.2.2)).symm

/-! ### Section 5.2: Reduction of the Repeated Binomial-Sequence Sum -/

/-- General reduction formula for a `(k + 1)`-fold repeated binomial-sequence sum on `[q, n]`. -/
theorem theorem_5_6 {α : Type*} [AddCommMonoid α]
    (a : ℕ → α) (k m q n : ℕ) (hqn : q ≤ n) :
    repeatedBiSeqSum (fun N₂ N₁ ↦ ((N₂ - N₁) + m).choose m • a N₁) k q n =
      ∑ N ∈ Finset.Icc q n, ((n - N) + m + k).choose (m + k) • a N := by
  rw [repeatedBiSeqSum_eq_repeatedSum]
  have hinner : ∀ N₂, q ≤ N₂ → N₂ ≤ n →
      (∑ N₁ ∈ Finset.Icc q N₂, ((N₂ - N₁) + m).choose m • a N₁) =
        repeatedSum a (m + 1) q N₂ := by
    intro N₂ hqN₂ _
    rw [theorem_5_1 a m q N₂ hqN₂]
    refine Finset.sum_congr rfl fun N₁ hN₁ ↦ ?_
    rw [Finset.mem_Icc] at hN₁
    congr 2
    omega
  cases k with
  | zero =>
    rw [repeatedSum_zero, hinner n hqn (le_refl n), theorem_5_1 a (m + 0) q n hqn]
    refine Finset.sum_congr rfl fun N hN ↦ ?_
    rw [Finset.mem_Icc] at hN
    congr 2
    omega
  | succ k =>
    rw [repeatedSum_succ_congr k q n hinner, repeatedSum_add_order,
      show k + 1 + (m + 1) = (m + (k + 1)) + 1 by omega,
      theorem_5_1 a (m + (k + 1)) q n hqn]
    refine Finset.sum_congr rfl fun N hN ↦ ?_
    rw [Finset.mem_Icc] at hN
    congr 2
    omega

/-- Specialization of the repeated binomial-sequence reduction formula to sums starting at `1`. -/
theorem corollary_5_3 {α : Type*} [AddCommMonoid α]
    (a : ℕ → α) (k m n : ℕ) (hn : 1 ≤ n) :
    repeatedBiSeqSum (fun N₂ N₁ ↦ ((N₂ - N₁) + m).choose m • a N₁) k 1 n =
      ∑ N ∈ Finset.Icc 1 n, ((n - N) + m + k).choose (m + k) • a N :=
  theorem_5_6 a k m 1 n hn

/-- Reduction of a double binomial-sequence sum on `[q, n]` to a single weighted sum. -/
theorem theorem_5_5 {α : Type*} [AddCommMonoid α]
    (a : ℕ → α) (m q n : ℕ) (hqn : q ≤ n) :
    ∑ N₂ ∈ Finset.Icc q n, ∑ N₁ ∈ Finset.Icc q N₂, ((N₂ - N₁) + m).choose m • a N₁ =
      ∑ N ∈ Finset.Icc q n, ((n - N) + (m + 1)).choose (m + 1) • a N :=
  theorem_5_6 a 1 m q n hqn

/-- Specialization of the double binomial-sequence sum reduction to sums starting at `1`. -/
theorem corollary_5_2 {α : Type*} [AddCommMonoid α]
    (a : ℕ → α) (m n : ℕ) (hn : 1 ≤ n) :
    ∑ N₂ ∈ Finset.Icc 1 n, ∑ N₁ ∈ Finset.Icc 1 N₂, ((N₂ - N₁) + m).choose m • a N₁ =
      ∑ N ∈ Finset.Icc 1 n, ((n - N) + (m + 1)).choose (m + 1) • a N :=
  theorem_5_5 a m 1 n hn

end

end Papers.arxiv_2102_12391
