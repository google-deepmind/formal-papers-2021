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
# Reduction of Binomial-Harmonic Sums

This module formalizes Section 4 of Roudy El Haddad, *Repeated Sums and Binomial Coefficients*
(`arXiv:2102.12391v2`), deriving closed-form reduction formulas for single and iterated
binomial-harmonic sums and expressing the repeated harmonic sum in terms of a shifted harmonic
sum, verified under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2102_12391.theorem_4_1`: reduction of a single binomial-harmonic sum on
  `Finset.Icc p n`.
- `Papers.arxiv_2102_12391.corollary_4_1`: specialization of the single binomial-harmonic
  reduction to lower bound `p = 1`.
- `Papers.arxiv_2102_12391.theorem_4_2`: reduction of a `(k + 1)`-fold repeated
  binomial-harmonic sum on `Finset.Icc p n`.
- `Papers.arxiv_2102_12391.corollary_4_2`: specialization of the repeated binomial-harmonic
  reduction to lower bound `p = 1`.
- `Papers.arxiv_2102_12391.corollary_4_3`: reduction of the `(m + 1)`-fold repeated harmonic
  sum to a single shifted harmonic sum.

## Source correspondence

- Section 4.1 (``, ``, lines 733–844 of `Repeated_Sums_2.tex`).
- Section 4.2 (``, ``, ``, lines 845–930 of
  `Repeated_Sums_2.tex`).
-/

namespace Papers.arxiv_2102_12391

public section

private lemma choose_mul_inv_eq (a m : ℕ) :
    ((a + m + 1).choose (m + 1) : ℚ) * ((a + m + 1 : ℕ) : ℚ)⁻¹ =
      ((a + m).choose m : ℚ) * ((m + 1 : ℕ) : ℚ)⁻¹ := by
  have hnat : ((a + m + 1).choose (m + 1) : ℚ) * ((m + 1 : ℕ) : ℚ) =
      ((a + m + 1 : ℕ) : ℚ) * ((a + m).choose m : ℚ) := by
    exact_mod_cast (Nat.add_one_mul_choose_eq (a + m) m).symm
  have ha : ((a + m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have hm : ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  field_simp
  linarith

private lemma sum_Icc_bot {a b : ℕ} (hab : a ≤ b) (f : ℕ → ℚ) :
    ∑ i ∈ Finset.Icc a b, f i = f a + ∑ i ∈ Finset.Icc (a + 1) b, f i := by
  have hins : insert a (Finset.Icc (a + 1) b) = Finset.Icc a b := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  have hnotmem : a ∉ Finset.Icc (a + 1) b := by simp
  rw [← hins, Finset.sum_insert hnotmem]

private lemma sum_Icc_top {a b : ℕ} (hab : a ≤ b + 1) (f : ℕ → ℚ) :
    ∑ i ∈ Finset.Icc a (b + 1), f i = (∑ i ∈ Finset.Icc a b, f i) + f (b + 1) := by
  have hins : insert (b + 1) (Finset.Icc a b) = Finset.Icc a (b + 1) := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  have hnotmem : b + 1 ∉ Finset.Icc a b := by simp
  rw [← hins, Finset.sum_insert hnotmem, add_comm]

private lemma sum_Icc_sub_add_choose (j : ℕ) {p n : ℕ} (hpn : p ≤ n) :
    ∑ N ∈ Finset.Icc p n, (N - p + j).choose j = (n - p + j + 1).choose (j + 1) := by
  induction n, hpn using Nat.le_induction with
  | base =>
    simp
  | succ n hpn ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    have hidx : n + 1 - p + j = n - p + j + 1 := by omega
    rw [hidx, Nat.add_comm]
    exact (Nat.choose_succ_succ' (n - p + j + 1) j).symm

/-- Reduction formula for a binomial-harmonic sum on `Finset.Icc p n` for `p ≤ n`. -/
theorem theorem_4_1 (m p n : ℕ) (hpn : p ≤ n) :
    ∑ N ∈ Finset.Icc p n, ((N + m).choose m : ℚ) * ∑ i ∈ Finset.Icc (1 + m) (N + m), (i : ℚ)⁻¹ =
      ((n + m + 1).choose (m + 1) : ℚ) * ∑ i ∈ Finset.Icc (2 + m) (n + m + 1), (i : ℚ)⁻¹ -
        ((p + m).choose (m + 1) : ℚ) * ∑ i ∈ Finset.Icc (2 + m) (p + m), (i : ℚ)⁻¹ := by
  induction n, hpn using Nat.le_induction with
  | base =>
    rw [Finset.Icc_self, Finset.sum_singleton]
    cases p with
    | zero =>
      have h2 : Finset.Icc (2 + m) (m + 1) = ∅ := Finset.Icc_eq_empty_of_lt (by omega)
      simp [h2]
    | succ p =>
      have htop :
          (∑ i ∈ Finset.Icc (2 + m) (p + 1 + m + 1), (i : ℚ)⁻¹) =
            (∑ i ∈ Finset.Icc (2 + m) (p + 1 + m), (i : ℚ)⁻¹) +
              ((p + 1 + m + 1 : ℕ) : ℚ)⁻¹ :=
        sum_Icc_top (by omega) (fun i : ℕ ↦ (i : ℚ)⁻¹)
      have hbot :
          (∑ i ∈ Finset.Icc (1 + m) (p + 1 + m), (i : ℚ)⁻¹) =
            ((1 + m : ℕ) : ℚ)⁻¹ + ∑ i ∈ Finset.Icc (2 + m) (p + 1 + m), (i : ℚ)⁻¹ := by
        have h := sum_Icc_bot (by omega : 1 + m ≤ p + 1 + m) (fun i : ℕ ↦ (i : ℚ)⁻¹)
        have h2 : 1 + m + 1 = 2 + m := by omega
        rwa [h2] at h
      have hpascal :
          ((p + 1 + m + 1).choose (m + 1) : ℚ) =
            ((p + 1 + m).choose m : ℚ) + ((p + 1 + m).choose (m + 1) : ℚ) := by
        exact_mod_cast Nat.choose_succ_succ' (p + 1 + m) m
      have hinv := choose_mul_inv_eq (p + 1) m
      have h1m : ((1 + m : ℕ) : ℚ) = ((m + 1 : ℕ) : ℚ) := by
        exact_mod_cast Nat.add_comm 1 m
      rw [htop, hbot, h1m, mul_add, mul_add, hinv, hpascal]
      ring
  | succ n hpn ih =>
    rw [Finset.sum_Icc_succ_top (by omega : p ≤ n + 1), ih]
    have hnm1 : n + 1 + m = n + m + 1 := by omega
    rw [hnm1]
    have hbot :
        (∑ i ∈ Finset.Icc (1 + m) (n + m + 1), (i : ℚ)⁻¹) =
          ((1 + m : ℕ) : ℚ)⁻¹ + ∑ i ∈ Finset.Icc (2 + m) (n + m + 1), (i : ℚ)⁻¹ := by
      have h := sum_Icc_bot (by omega : 1 + m ≤ n + m + 1) (fun i : ℕ ↦ (i : ℚ)⁻¹)
      have h2 : 1 + m + 1 = 2 + m := by omega
      rwa [h2] at h
    have htop :
        (∑ i ∈ Finset.Icc (2 + m) (n + m + 1 + 1), (i : ℚ)⁻¹) =
          (∑ i ∈ Finset.Icc (2 + m) (n + m + 1), (i : ℚ)⁻¹) + ((n + m + 1 + 1 : ℕ) : ℚ)⁻¹ :=
      sum_Icc_top (by omega : 2 + m ≤ n + m + 1 + 1) (fun i : ℕ ↦ (i : ℚ)⁻¹)
    have hpascal :
        ((n + m + 1 + 1).choose (m + 1) : ℚ) =
          ((n + m + 1).choose m : ℚ) + ((n + m + 1).choose (m + 1) : ℚ) := by
      exact_mod_cast Nat.choose_succ_succ' (n + m + 1) m
    have hinv :
        ((n + m + 1 + 1).choose (m + 1) : ℚ) * ((n + m + 1 + 1 : ℕ) : ℚ)⁻¹ =
          ((n + m + 1).choose m : ℚ) * ((m + 1 : ℕ) : ℚ)⁻¹ := by
      have h := choose_mul_inv_eq (n + 1) m
      have h1 : n + 1 + m = n + m + 1 := by omega
      rwa [h1] at h
    have h1m : ((1 + m : ℕ) : ℚ) = ((m + 1 : ℕ) : ℚ) := by
      exact_mod_cast Nat.add_comm 1 m
    rw [hbot, htop, h1m, mul_add, mul_add, hinv, hpascal]
    ring

/-- Reduction formula for a binomial-harmonic sum starting at `1`. -/
theorem corollary_4_1 (m n : ℕ) (hn : 1 ≤ n) :
    ∑ N ∈ Finset.Icc 1 n, ((N + m).choose m : ℚ) * ∑ i ∈ Finset.Icc (1 + m) (N + m), (i : ℚ)⁻¹ =
      ((n + m + 1).choose (m + 1) : ℚ) * ∑ i ∈ Finset.Icc (2 + m) (n + m + 1), (i : ℚ)⁻¹ := by
  rw [theorem_4_1 m 1 n hn]
  simp

/-- Reduction formula for a `(k + 1)`-fold repeated binomial-harmonic sum on `Finset.Icc p n`. -/
theorem theorem_4_2 (k m p n : ℕ) (hpn : p ≤ n) :
    repeatedSum
      (fun N₁ ↦ ((N₁ + m).choose m : ℚ) * ∑ i ∈ Finset.Icc (1 + m) (N₁ + m), (i : ℚ)⁻¹)
      (k + 1) p n =
    ((n + m + (k + 1)).choose (m + (k + 1)) : ℚ) *
      ∑ i ∈ Finset.Icc (1 + m + (k + 1)) (n + m + (k + 1)), (i : ℚ)⁻¹ -
    ∑ j ∈ Finset.Icc 0 k,
      ((n - p + j).choose j : ℚ) *
        ((p + m + (k + 1) - j - 1).choose (m + (k + 1) - j) : ℚ) *
        ∑ i ∈ Finset.Icc (1 + m + (k + 1) - j) (p + m + (k + 1) - j - 1), (i : ℚ)⁻¹ := by
  induction k generalizing n with
  | zero =>
    rw [repeatedSum_one, Finset.Icc_self, Finset.sum_singleton, theorem_4_1 m p n hpn]
    have h1 : 1 + m + (0 + 1) = 2 + m := by omega
    have h5 : m + (0 + 1) - 0 = m + 1 := by omega
    simp [h1, h5]
  | succ k ih =>
    rw [repeatedSum_succ]
    have hcongr :
        (∑ N ∈ Finset.Icc p n,
          repeatedSum
            (fun N₁ ↦ ((N₁ + m).choose m : ℚ) * ∑ i ∈ Finset.Icc (1 + m) (N₁ + m), (i : ℚ)⁻¹)
            (k + 1) p N) =
        ∑ N ∈ Finset.Icc p n,
          (((N + m + (k + 1)).choose (m + (k + 1)) : ℚ) *
            ∑ i ∈ Finset.Icc (1 + m + (k + 1)) (N + m + (k + 1)), (i : ℚ)⁻¹ -
          ∑ j ∈ Finset.Icc 0 k,
            ((N - p + j).choose j : ℚ) *
              ((p + m + (k + 1) - j - 1).choose (m + (k + 1) - j) : ℚ) *
              ∑ i ∈ Finset.Icc (1 + m + (k + 1) - j) (p + m + (k + 1) - j - 1), (i : ℚ)⁻¹) := by
      refine Finset.sum_congr rfl fun N hN ↦ ?_
      exact ih N (Finset.mem_Icc.mp hN).1
    rw [hcongr, Finset.sum_sub_distrib]
    have hfirst :
        (∑ N ∈ Finset.Icc p n,
          ((N + m + (k + 1)).choose (m + (k + 1)) : ℚ) *
            ∑ i ∈ Finset.Icc (1 + m + (k + 1)) (N + m + (k + 1)), (i : ℚ)⁻¹) =
        ((n + m + (k + 1 + 1)).choose (m + (k + 1 + 1)) : ℚ) *
          ∑ i ∈ Finset.Icc (1 + m + (k + 1 + 1)) (n + m + (k + 1 + 1)), (i : ℚ)⁻¹ -
        ((p + m + (k + 1)).choose (m + (k + 1 + 1)) : ℚ) *
          ∑ i ∈ Finset.Icc (1 + m + (k + 1 + 1)) (p + m + (k + 1)), (i : ℚ)⁻¹ := by
      have h41 := theorem_4_1 (m + (k + 1)) p n hpn
      have ha1 : ∀ N : ℕ, N + (m + (k + 1)) = N + m + (k + 1) := fun N ↦ by omega
      have ha4 : m + (k + 1) + 1 = m + (k + 1 + 1) := by omega
      have ha5 : 2 + m + (k + 1) = 1 + m + (k + 1 + 1) := by omega
      simp_rw [ha1] at h41
      rw [ha4, ha5] at h41
      exact h41
    have hsecond :
        (∑ N ∈ Finset.Icc p n, ∑ j ∈ Finset.Icc 0 k,
          ((N - p + j).choose j : ℚ) *
            ((p + m + (k + 1) - j - 1).choose (m + (k + 1) - j) : ℚ) *
            ∑ i ∈ Finset.Icc (1 + m + (k + 1) - j) (p + m + (k + 1) - j - 1), (i : ℚ)⁻¹) =
        ∑ j ∈ Finset.Icc 1 (k + 1),
          ((n - p + j).choose j : ℚ) *
            ((p + m + (k + 1 + 1) - j - 1).choose (m + (k + 1 + 1) - j) : ℚ) *
            ∑ i ∈ Finset.Icc (1 + m + (k + 1 + 1) - j) (p + m + (k + 1 + 1) - j - 1),
              (i : ℚ)⁻¹ := by
      rw [Finset.sum_comm]
      have hinner :
          (∑ j ∈ Finset.Icc 0 k, ∑ N ∈ Finset.Icc p n,
            ((N - p + j).choose j : ℚ) *
              ((p + m + (k + 1) - j - 1).choose (m + (k + 1) - j) : ℚ) *
              ∑ i ∈ Finset.Icc (1 + m + (k + 1) - j) (p + m + (k + 1) - j - 1), (i : ℚ)⁻¹) =
          ∑ j ∈ Finset.Icc 0 k,
            ((n - p + (j + 1)).choose (j + 1) : ℚ) *
              ((p + m + (k + 1 + 1) - (j + 1) - 1).choose (m + (k + 1 + 1) - (j + 1)) : ℚ) *
              ∑ i ∈ Finset.Icc (1 + m + (k + 1 + 1) - (j + 1))
                (p + m + (k + 1 + 1) - (j + 1) - 1), (i : ℚ)⁻¹ := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.sum_mul, ← Finset.sum_mul]
        have hhs :
            (∑ N ∈ Finset.Icc p n, ((N - p + j).choose j : ℚ)) =
              ((n - p + (j + 1)).choose (j + 1) : ℚ) := by
          have hnat := sum_Icc_sub_add_choose j hpn
          have h1 : n - p + j + 1 = n - p + (j + 1) := by omega
          rw [h1] at hnat
          exact_mod_cast hnat
        have hb1 : p + m + (k + 1) - j - 1 = p + m + (k + 1 + 1) - (j + 1) - 1 := by omega
        have hb2 : m + (k + 1) - j = m + (k + 1 + 1) - (j + 1) := by omega
        have hb3 : 1 + m + (k + 1) - j = 1 + m + (k + 1 + 1) - (j + 1) := by omega
        rw [hhs, hb1, hb2, hb3]
      rw [hinner]
      have hIcc : Finset.Icc 1 (k + 1) = (Finset.Icc 0 k).image (· + 1) := by
        ext x
        simp only [Finset.mem_Icc, zero_le, true_and, Finset.mem_image]
        constructor
        · intro ⟨hx1, hxk⟩
          exact ⟨x - 1, by omega, by omega⟩
        · rintro ⟨y, hyk, rfl⟩
          exact ⟨by omega, by omega⟩
      rw [hIcc, Finset.sum_image (fun x _ y _ h ↦ Nat.add_right_cancel h)]
    rw [hfirst, hsecond]
    have hsplit :
        (∑ j ∈ Finset.Icc 0 (k + 1),
          ((n - p + j).choose j : ℚ) *
            ((p + m + (k + 1 + 1) - j - 1).choose (m + (k + 1 + 1) - j) : ℚ) *
            ∑ i ∈ Finset.Icc (1 + m + (k + 1 + 1) - j) (p + m + (k + 1 + 1) - j - 1),
              (i : ℚ)⁻¹) =
        ((p + m + (k + 1)).choose (m + (k + 1 + 1)) : ℚ) *
          ∑ i ∈ Finset.Icc (1 + m + (k + 1 + 1)) (p + m + (k + 1)), (i : ℚ)⁻¹ +
        ∑ j ∈ Finset.Icc 1 (k + 1),
          ((n - p + j).choose j : ℚ) *
            ((p + m + (k + 1 + 1) - j - 1).choose (m + (k + 1 + 1) - j) : ℚ) *
            ∑ i ∈ Finset.Icc (1 + m + (k + 1 + 1) - j) (p + m + (k + 1 + 1) - j - 1),
              (i : ℚ)⁻¹ := by
      rw [sum_Icc_bot (Nat.zero_le (k + 1))]
      have h0c : m + (k + 1 + 1) - 0 = m + (k + 1 + 1) := by omega
      have h0d : 1 + m + (k + 1 + 1) - 0 = 1 + m + (k + 1 + 1) := by omega
      simp [h0c, h0d]
    rw [hsplit]
    ring

/-- Reduction formula for a `(k + 1)`-fold repeated binomial-harmonic sum starting at `1`. -/
theorem corollary_4_2 (k m n : ℕ) (hn : 1 ≤ n) :
    repeatedSum
      (fun N₁ ↦ ((N₁ + m).choose m : ℚ) * ∑ i ∈ Finset.Icc (1 + m) (N₁ + m), (i : ℚ)⁻¹)
      (k + 1) 1 n =
    ((n + m + (k + 1)).choose (m + (k + 1)) : ℚ) *
      ∑ i ∈ Finset.Icc (1 + m + (k + 1)) (n + m + (k + 1)), (i : ℚ)⁻¹ := by
  rw [theorem_4_2 k m 1 n hn]
  have hvanish :
      (∑ j ∈ Finset.Icc 0 k,
        ((n - 1 + j).choose j : ℚ) *
          ((1 + m + (k + 1) - j - 1).choose (m + (k + 1) - j) : ℚ) *
          ∑ i ∈ Finset.Icc (1 + m + (k + 1) - j) (1 + m + (k + 1) - j - 1), (i : ℚ)⁻¹) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjk : j ≤ k := (Finset.mem_Icc.mp hj).2
    have hemp : Finset.Icc (1 + m + (k + 1) - j) (1 + m + (k + 1) - j - 1) = ∅ :=
      Finset.Icc_eq_empty_of_lt (by omega)
    simp [hemp]
  rw [hvanish, sub_zero]

/-- Expression for the `(m + 1)`-fold repeated harmonic sum in terms of a single shifted
harmonic sum. -/
theorem corollary_4_3 (m n : ℕ) (hn : 1 ≤ n) :
    repeatedSum (fun N₁ ↦ (N₁ : ℚ)⁻¹) (m + 1) 1 n =
      ((n + m).choose m : ℚ) * ∑ N ∈ Finset.Icc (1 + m) (n + m), (N : ℚ)⁻¹ := by
  cases m with
  | zero =>
    rw [repeatedSum_one]
    simp
  | succ k =>
    have h42 := corollary_4_2 k 0 n hn
    have hinner :
        (fun N₁ : ℕ ↦ ((N₁ + 0).choose 0 : ℚ) * ∑ i ∈ Finset.Icc (1 + 0) (N₁ + 0), (i : ℚ)⁻¹) =
          fun N₁ : ℕ ↦ repeatedSum (fun j ↦ (j : ℚ)⁻¹) 1 1 N₁ := by
      ext N₁
      rw [repeatedSum_one]
      simp
    rw [hinner, repeatedSum_add_order] at h42
    simpa [Nat.add_assoc] using h42

end

end Papers.arxiv_2102_12391
