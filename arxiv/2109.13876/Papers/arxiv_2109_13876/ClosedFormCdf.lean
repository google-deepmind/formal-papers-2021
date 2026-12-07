module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Mathews, Cameron Crowe, Rami Vanguri,
   Margaret Callahan, Travis Hollmann, Saad Nadeem, "An exact test for significance of clusters
   in binary data", arXiv:2109.13876, https://arxiv.org/abs/2109.13876. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2109_13876.IntersectionCounting

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Closed-Form Cumulative Distribution Function

This module formalizes Section 2.3 (Part 2: binomial product identity, alternating binomial sums,
and the `O(n)` closed-form tail cumulative distribution function of the incidence statistic) of
Mathews, Crowe, Vanguri, Callahan, Hollmann, and Nadeem,
*An exact test for significance of clusters in binary data* (`arXiv:2109.13876`).

## Main declarations

- **Binomial identities**:
  - `lemma_choose_mul_choose_eq`: binomial product identity
    `\binom{a}{b} \binom{b}{c} = \binom{a - c}{a - b} \binom{a}{c}` for `b ≤ a`.
  - `lemma_alternating_sum_choose`, `lemma_alternating_sum_choose_nat`,
    `alternating_sum_choose_Icc`: alternating binomial sum identities over `Iic l` and `Icc a b`.
- **Closed-form tail CDF**:
  - `maxComplementFreq`, `cdfNumerator`, `cdfDenominator`, `cdfDenominator_pos`, `cdfRat`:
    maximum complement feature frequency `M = \max_j (n - v_j)` and the closed-form `O(n)`
    numerator, positive denominator, and rational tail CDF `\sum_{u=i}^n p(I = u)`.
  - `theorem_cdf_count_formula`, `theorem_cdf_count_formula_nat`: exact `O(n)` alternating-sum
    formulas for the number of `n × k` binary configurations with column sums `v` and incidence
    `I ≥ i`.
  - `theorem_cdf_formula`, `theorem_cdf_rat_eq`, `cdf_toReal_eq_rat`: real-valued and rational
    closed-form formulas for the upper-tail cumulative distribution function
    `\sum_{u=i}^n p(I = u)`.
- **Concrete `4 × 3` benchmark verification**:
  - `example_cdfDenominator_val`, `example_cdfNumerator_zero`..`three`,
    `example_cdfRat_zero`..`three`, `example_tail_pmf_rat_sum_zero`..`three`, and
    `example_tail_pmf_real_sum_zero`..`three`: exact evaluations on `exampleColSums3 = (3, 2, 3)`
    for `i = 0, 1, 2, 3`.

## Source correspondence

- **Section 2.3 (Lemma 4)**: `lemma_choose_mul_choose_eq`.
- **Section 2.3 (Lemma 5)**: `lemma_alternating_sum_choose`, `lemma_alternating_sum_choose_nat`,
  `alternating_sum_choose_Icc`.
- **Section 2.3 (Theorem 6)**: `maxComplementFreq`, `cdfNumerator`,
  `cdfDenominator`, `theorem_cdf_count_formula`, `theorem_cdf_count_formula_nat`,
  `theorem_cdf_formula`, `cdfRat`, `theorem_cdf_rat_eq`.

## Formalization Notes

- In `arXiv:2109.13876v2`, Section 2.3 prints the inner product index upper bound in the
  closed-form CDF numerator of Theorem 6 as `j = m` instead of `j = k` (matching the same
  typographical upper bound in Theorem 1, Theorem 2, and Corollary 3). We formalize the
  mathematically valid `j : Fin k` product here.
-/

@[expose] public section

namespace Papers.arxiv_2109_13876

open scoped BigOperators

/-! ### Binomial product and alternating-sum identities -/

/-- Binomial product identity `\binom{a}{b} \binom{b}{c} = \binom{a - c}{a - b} \binom{a}{c}`
for `b ≤ a`. -/
theorem lemma_choose_mul_choose_eq {a b c : ℕ} (hba : b ≤ a) :
    a.choose b * b.choose c = (a - c).choose (a - b) * a.choose c := by
  rcases le_or_gt c b with hcb | hbc
  · rw [Nat.choose_mul hcb, mul_comm (a.choose c),
      ← Nat.choose_symm (by omega : b - c ≤ a - c)]
    congr 2
    omega
  · rw [Nat.choose_eq_zero_of_lt hbc, mul_zero]
    rcases le_or_gt c a with hca | hac
    · rw [Nat.choose_eq_zero_of_lt (by omega : a - c < a - b), zero_mul]
    · rw [Nat.choose_eq_zero_of_lt hac, mul_zero]

/-- Alternating binomial sum identity `\sum_{h=0}^l (-1)^h \binom{g}{h} = (-1)^l \binom{g - 1}{l}`
for an arbitrary integer `g` and natural upper bound `l`. -/
theorem lemma_alternating_sum_choose (g : ℤ) (l : ℕ) :
    ∑ h ∈ Finset.Iic l, (-1 : ℤ) ^ h * intChoose g h = (-1 : ℤ) ^ l * intChoose (g - 1) l := by
  induction l with
  | zero =>
    have h0 : (Finset.Iic 0 : Finset ℕ) = {0} := rfl
    rw [h0, Finset.sum_singleton]
    simp
  | succ l ih =>
    rw [← Nat.range_succ_eq_Iic, Finset.sum_range_succ, Nat.range_succ_eq_Iic, ih]
    have hpascal := intChoose_succ_succ (g - 1) (l : ℤ)
    have hg : g - 1 + 1 = g := sub_add_cancel g 1
    have hl : (l : ℤ) + 1 = ((l + 1 : ℕ) : ℤ) := rfl
    rw [hg, hl] at hpascal
    rw [hpascal, pow_succ (-1 : ℤ) l]
    ring

/-- Natural-number alternating binomial sum identity
`\sum_{h=0}^l (-1)^h \binom{g + 1}{h} = (-1)^l \binom{g}{l}`. -/
theorem lemma_alternating_sum_choose_nat (g l : ℕ) :
    ∑ h ∈ Finset.Iic l, (-1 : ℤ) ^ h * ((g + 1).choose h : ℤ) =
      (-1 : ℤ) ^ l * (g.choose l : ℤ) := by
  have h := lemma_alternating_sum_choose ((g + 1 : ℕ) : ℤ) l
  have hg : ((g + 1 : ℕ) : ℤ) - 1 = (g : ℤ) := by omega
  rw [hg, intChoose_natCast] at h
  simpa only [intChoose_natCast] using h

/-- Alternating binomial sum over an interval `[a, b]` for `a ≤ b + 1`. -/
theorem alternating_sum_choose_Icc (g : ℤ) {a b : ℕ} (hab : a ≤ b + 1) :
    ∑ u ∈ Finset.Icc a b, (-1 : ℤ) ^ u * intChoose g u =
      (-1 : ℤ) ^ b * intChoose (g - 1) b + (-1 : ℤ) ^ a * intChoose (g - 1) ((a : ℤ) - 1) := by
  cases a with
  | zero =>
    have hIcc : Finset.Icc 0 b = Finset.Iic b := by
      ext u
      simp
    have hneg : ((0 : ℕ) : ℤ) - 1 = -1 := by omega
    rw [hIcc, lemma_alternating_sum_choose, pow_zero, one_mul, hneg,
      intChoose_neg_right (by decide : (-1 : ℤ) < 0), add_zero]
  | succ a' =>
    have ha'b : a' ≤ b := Nat.lt_succ_iff.mp hab
    have hdisj : Disjoint (Finset.Iic a') (Finset.Icc (a' + 1) b) := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      rw [Finset.mem_Iic] at hu1
      rw [Finset.mem_Icc] at hu2
      omega
    have hunion : Finset.Iic a' ∪ Finset.Icc (a' + 1) b = Finset.Iic b := by
      ext u
      simp only [Finset.mem_union, Finset.mem_Iic, Finset.mem_Icc]
      omega
    have hsum := Finset.sum_union hdisj (f := fun u : ℕ ↦ (-1 : ℤ) ^ u * intChoose g u)
    rw [hunion, lemma_alternating_sum_choose g b, lemma_alternating_sum_choose g a'] at hsum
    have ha'1 : ((a' + 1 : ℕ) : ℤ) - 1 = (a' : ℤ) := by omega
    calc
      ∑ u ∈ Finset.Icc (a' + 1) b, (-1 : ℤ) ^ u * intChoose g u
        = (-1 : ℤ) ^ b * intChoose (g - 1) b - (-1 : ℤ) ^ a' * intChoose (g - 1) a' :=
          eq_sub_of_add_eq' hsum.symm
      _ = (-1 : ℤ) ^ b * intChoose (g - 1) b +
            (-1 : ℤ) ^ (a' + 1) * intChoose (g - 1) (((a' + 1 : ℕ) : ℤ) - 1) := by
          rw [ha'1, pow_succ (-1 : ℤ) a']
          ring

/-! ### Closed-form tail CDF definitions and identities -/

/-- The maximum complement feature frequency `M = \max_j (n - v_j)` across all `k > 0` features.
-/
def maxComplementFreq (n k : ℕ) (hk : 0 < k) (v : Fin k → ℕ) : ℕ :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hk)) fun j ↦ n - v j

theorem maxComplementFreq_def (n k : ℕ) (hk : 0 < k) (v : Fin k → ℕ) :
    maxComplementFreq n k hk v =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hk))
        fun j ↦ n - v j :=
  rfl

private lemma exists_eq_maxComplementFreq (n k : ℕ) (hk : 0 < k) (v : Fin k → ℕ) :
    ∃ j : Fin k, maxComplementFreq n k hk v = n - v j := by
  rcases Finset.exists_mem_eq_sup'
    (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hk)) (fun j ↦ n - v j) with
    ⟨j, _, hj⟩
  exact ⟨j, hj⟩

private lemma maxComplementFreq_le (n k : ℕ) (hk : 0 < k) (v : Fin k → ℕ) :
    maxComplementFreq n k hk v ≤ n := by
  rcases exists_eq_maxComplementFreq n k hk v with ⟨j₀, hj₀⟩
  omega

private lemma exists_eq_sub_maxComplementFreq {n k : ℕ} (hk : 0 < k) {v : Fin k → ℕ}
    (hv : ∀ j, v j ≤ n) :
    ∃ j : Fin k, v j = n - maxComplementFreq n k hk v := by
  rcases exists_eq_maxComplementFreq n k hk v with ⟨j₀, hj₀⟩
  have hv0 : v j₀ ≤ n := hv j₀
  exact ⟨j₀, by omega⟩

private lemma prod_choose_eq_zero_of_lt_maxComplementFreq {n k : ℕ} (hk : 0 < k) (v : Fin k → ℕ)
    {m : ℕ} (hm : m < maxComplementFreq n k hk v) :
    (∏ j : Fin k, (m.choose (n - v j) : ℤ)) = 0 := by
  rcases exists_eq_maxComplementFreq n k hk v with ⟨j₀, hj₀⟩
  refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
  rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]

/-- Closed-form `O(n)` numerator `N` for the upper-tail cumulative count
`\sum_{u=i}^n |\{M : \mathrm{colSums}(M) = v,\, I(M) = u\}|`. -/
def cdfNumerator (n k : ℕ) (hk : 0 < k) (v : Fin k → ℕ) (i : ℕ) : ℤ :=
  let M := maxComplementFreq n k hk v
  ∑ m ∈ Finset.Icc M (n - i),
    (-1 : ℤ) ^ m * (n.choose m : ℤ) *
      ((-1 : ℤ) ^ M * intChoose ((n : ℤ) - m - 1) ((n : ℤ) - M) +
        (-1 : ℤ) ^ (n - i) * intChoose ((n : ℤ) - m - 1) ((i : ℤ) - 1)) *
      ∏ j : Fin k, (m.choose (n - v j) : ℤ)

theorem cdfNumerator_def (n k : ℕ) (hk : 0 < k) (v : Fin k → ℕ) (i : ℕ) :
    cdfNumerator n k hk v i =
      let M := maxComplementFreq n k hk v
      ∑ m ∈ Finset.Icc M (n - i),
        (-1 : ℤ) ^ m * (n.choose m : ℤ) *
          ((-1 : ℤ) ^ M * intChoose ((n : ℤ) - m - 1) ((n : ℤ) - M) +
            (-1 : ℤ) ^ (n - i) * intChoose ((n : ℤ) - m - 1) ((i : ℤ) - 1)) *
          ∏ j : Fin k, (m.choose (n - v j) : ℤ) :=
  rfl

/-- Total fixed-marginal configuration count denominator `D = \prod_{j=1}^k \binom{n}{v_j}`. -/
def cdfDenominator (n k : ℕ) (v : Fin k → ℕ) : ℕ :=
  ∏ j : Fin k, n.choose (v j)

theorem cdfDenominator_def (n k : ℕ) (v : Fin k → ℕ) :
    cdfDenominator n k v = ∏ j : Fin k, n.choose (v j) :=
  rfl

/-- When `v_j ≤ n` for all `j`, the denominator `cdfDenominator n k v` is strictly positive. -/
theorem cdfDenominator_pos {n k : ℕ} {v : Fin k → ℕ} (hv : ∀ j, v j ≤ n) :
    0 < cdfDenominator n k v := by
  rw [cdfDenominator_def]
  exact Finset.prod_pos fun j _ ↦ Nat.choose_pos (hv j)

private lemma neg_one_pow_add_two_mul (a b : ℕ) :
    (-1 : ℤ) ^ (a + 2 * b) = (-1 : ℤ) ^ a := by
  rw [pow_add, pow_mul, neg_one_sq, one_pow, mul_one]

private lemma inner_sum_extend_Iic_to_Icc {n k : ℕ} (hk : 0 < k) (v : Fin k → ℕ)
    {i u : ℕ} (hiu : i ≤ u) :
    (∑ m ∈ Finset.Iic (n - u),
        (-1 : ℤ) ^ (n - u + m) * ((n - u).choose m : ℤ) *
          ∏ j : Fin k, (m.choose (n - v j) : ℤ)) =
      ∑ m ∈ Finset.Icc (maxComplementFreq n k hk v) (n - i),
        (-1 : ℤ) ^ (n - u + m) * ((n - u).choose m : ℤ) *
          ∏ j : Fin k, (m.choose (n - v j) : ℤ) := by
  set M := maxComplementFreq n k hk v
  let f : ℕ → ℤ := fun m ↦
    (-1 : ℤ) ^ (n - u + m) * ((n - u).choose m : ℤ) * ∏ j : Fin k, (m.choose (n - v j) : ℤ)
  change ∑ m ∈ Finset.Iic (n - u), f m = ∑ m ∈ Finset.Icc M (n - i), f m
  have h1 : ∑ m ∈ Finset.Iic (n - u), f m = ∑ m ∈ Finset.Iic (n - i), f m := by
    refine Finset.sum_subset_zero_on_sdiff (Finset.Iic_subset_Iic.mpr (by omega)) ?_ fun _ _ ↦ rfl
    intro m hm
    rw [Finset.mem_sdiff, Finset.mem_Iic, Finset.mem_Iic] at hm
    have hch : (n - u).choose m = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [f, hch]
  have h2 : ∑ m ∈ Finset.Icc M (n - i), f m = ∑ m ∈ Finset.Iic (n - i), f m := by
    refine Finset.sum_subset_zero_on_sdiff Finset.Icc_subset_Iic_self ?_ fun _ _ ↦ rfl
    intro m hm
    rw [Finset.mem_sdiff, Finset.mem_Iic, Finset.mem_Icc] at hm
    have hmM : m < M := by omega
    have hprod : (∏ j : Fin k, (m.choose (n - v j) : ℤ)) = 0 :=
      prod_choose_eq_zero_of_lt_maxComplementFreq hk v hmM
    simp [f, hprod]
  exact h1.trans h2.symm

private lemma theorem_cdf_count_formula_of_le {n k : ℕ} (hk : 0 < k) {v : Fin k → ℕ}
    (hv : ∀ j, v j ≤ n) {i : ℕ} (hin : i ≤ n) :
    ∑ u ∈ Finset.Icc i n, ((configsWithIncidence n k v u).card : ℤ) = cdfNumerator n k hk v i := by
  set M := maxComplementFreq n k hk v
  have hMn : M ≤ n := maxComplementFreq_le n k hk v
  rcases exists_eq_sub_maxComplementFreq hk hv with ⟨j₀, hj₀⟩
  by_cases hiM : i ≤ n - M
  · set umax := n - M
    have humax_le : umax ≤ n := Nat.sub_le n M
    have htrunc :
        ∑ u ∈ Finset.Icc i n, ((configsWithIncidence n k v u).card : ℤ) =
          ∑ u ∈ Finset.Icc i umax, ((configsWithIncidence n k v u).card : ℤ) := by
      symm
      refine Finset.sum_subset_zero_on_sdiff (Finset.Icc_subset_Icc_right humax_le) ?_
        fun _ _ ↦ rfl
      intro u hu
      rw [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Icc] at hu
      have hcard0 : (configsWithIncidence n k v u).card = 0 :=
        card_configsWithIncidence_eq_zero_of_lt ⟨j₀, by omega⟩
      rw [hcard0, Nat.cast_zero]
    rw [htrunc]
    have hexpand :
        ∑ u ∈ Finset.Icc i umax, ((configsWithIncidence n k v u).card : ℤ) =
          ∑ u ∈ Finset.Icc i umax, ∑ m ∈ Finset.Icc M (n - i),
            (n.choose u : ℤ) * ((-1 : ℤ) ^ (n - u + m) * ((n - u).choose m : ℤ) *
              ∏ j : Fin k, (m.choose (n - v j) : ℤ)) := by
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      rw [Finset.mem_Icc] at hu
      rw [card_configsWithIncidence_formula_nat hv, inner_sum_extend_Iic_to_Icc hk v hu.1,
        Finset.mul_sum]
    rw [hexpand, Finset.sum_comm, cdfNumerator_def]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_Icc] at hm
    have hmn : m ≤ n := by omega
    have hterm :
        (∑ u ∈ Finset.Icc i umax,
            (n.choose u : ℤ) * ((-1 : ℤ) ^ (n - u + m) * ((n - u).choose m : ℤ) *
              ∏ j : Fin k, (m.choose (n - v j) : ℤ))) =
          ((-1 : ℤ) ^ n * (-1 : ℤ) ^ m * (n.choose m : ℤ) *
              ∏ j : Fin k, (m.choose (n - v j) : ℤ)) *
            ∑ u ∈ Finset.Icc i umax, (-1 : ℤ) ^ u * intChoose ((n : ℤ) - m) u := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      rw [Finset.mem_Icc] at hu
      have hun : u ≤ n := by omega
      have hsign : (-1 : ℤ) ^ (n - u + m) = (-1 : ℤ) ^ n * (-1 : ℤ) ^ m * (-1 : ℤ) ^ u := by
        have heq : n + m + u = (n - u + m) + 2 * u := by omega
        rw [← neg_one_pow_add_two_mul (n - u + m) u, ← heq, pow_add, pow_add]
      have hbinom : n.choose u * (n - u).choose m = n.choose m * (n - m).choose u := by
        rw [← Nat.choose_symm hun, lemma_choose_mul_choose_eq (Nat.sub_le n u),
          Nat.sub_sub_self hun, mul_comm]
      have hbinomZ : (n.choose u : ℤ) * ((n - u).choose m : ℤ) =
          (n.choose m : ℤ) * intChoose ((n : ℤ) - m) u := by
        have hcast : ((n.choose u * (n - u).choose m : ℕ) : ℤ) =
            ((n.choose m * (n - m).choose u : ℕ) : ℤ) := by
          exact_mod_cast hbinom
        push_cast at hcast
        rw [hcast, ← Int.ofNat_sub hmn, intChoose_natCast]
      calc
        (n.choose u : ℤ) * ((-1 : ℤ) ^ (n - u + m) * ((n - u).choose m : ℤ) *
            ∏ j : Fin k, (m.choose (n - v j) : ℤ))
          = (-1 : ℤ) ^ (n - u + m) * ((n.choose u : ℤ) * ((n - u).choose m : ℤ)) *
              ∏ j : Fin k, (m.choose (n - v j) : ℤ) := by ring
        _ = ((-1 : ℤ) ^ n * (-1 : ℤ) ^ m * (-1 : ℤ) ^ u) *
              ((n.choose m : ℤ) * intChoose ((n : ℤ) - m) u) *
              ∏ j : Fin k, (m.choose (n - v j) : ℤ) := by rw [hsign, hbinomZ]
        _ = ((-1 : ℤ) ^ n * (-1 : ℤ) ^ m * (n.choose m : ℤ) *
                ∏ j : Fin k, (m.choose (n - v j) : ℤ)) *
              ((-1 : ℤ) ^ u * intChoose ((n : ℤ) - m) u) := by ring
    rw [hterm, alternating_sum_choose_Icc ((n : ℤ) - m) (by omega : i ≤ umax + 1)]
    have hsignM : (-1 : ℤ) ^ n * (-1 : ℤ) ^ umax = (-1 : ℤ) ^ M := by
      have heq : n + umax = M + 2 * umax := by omega
      rw [← pow_add, heq, neg_one_pow_add_two_mul]
    have hsignI : (-1 : ℤ) ^ n * (-1 : ℤ) ^ i = (-1 : ℤ) ^ (n - i) := by
      have heq : n + i = (n - i) + 2 * i := by omega
      rw [← pow_add, heq, neg_one_pow_add_two_mul]
    have humaxZ : (umax : ℤ) = (n : ℤ) - M := Int.ofNat_sub hMn
    rw [humaxZ]
    calc
      ((-1 : ℤ) ^ n * (-1 : ℤ) ^ m * (n.choose m : ℤ) *
            ∏ j : Fin k, (m.choose (n - v j) : ℤ)) *
          ((-1 : ℤ) ^ umax * intChoose ((n : ℤ) - m - 1) ((n : ℤ) - M) +
            (-1 : ℤ) ^ i * intChoose ((n : ℤ) - m - 1) ((i : ℤ) - 1))
        = (-1 : ℤ) ^ m * (n.choose m : ℤ) *
            (((-1 : ℤ) ^ n * (-1 : ℤ) ^ umax) * intChoose ((n : ℤ) - m - 1) ((n : ℤ) - M) +
              ((-1 : ℤ) ^ n * (-1 : ℤ) ^ i) * intChoose ((n : ℤ) - m - 1) ((i : ℤ) - 1)) *
            ∏ j : Fin k, (m.choose (n - v j) : ℤ) := by ring
      _ = (-1 : ℤ) ^ m * (n.choose m : ℤ) *
            ((-1 : ℤ) ^ M * intChoose ((n : ℤ) - m - 1) ((n : ℤ) - M) +
              (-1 : ℤ) ^ (n - i) * intChoose ((n : ℤ) - m - 1) ((i : ℤ) - 1)) *
            ∏ j : Fin k, (m.choose (n - v j) : ℤ) := by rw [hsignM, hsignI]
  · have hniM : n - i < M := by omega
    rw [cdfNumerator_def]
    dsimp only
    rw [Finset.Icc_eq_empty_of_lt hniM, Finset.sum_empty]
    refine Finset.sum_eq_zero fun u hu ↦ ?_
    rw [Finset.mem_Icc] at hu
    have hcard0 : (configsWithIncidence n k v u).card = 0 :=
      card_configsWithIncidence_eq_zero_of_lt ⟨j₀, by omega⟩
    rw [hcard0, Nat.cast_zero]

/-- Closed-form `O(n)` alternating-sum formula for the number of `n × k` binary configurations
with column sums `v` and incidence at least `i`, for `n > 0` and `k > 0`. -/
theorem theorem_cdf_count_formula {n k : ℕ} (hn : 0 < n) (hk : 0 < k) {v : Fin k → ℕ}
    (hv : ∀ j, v j ≤ n) (i : ℕ) :
    ∑ u ∈ Finset.Icc i n, ((configsWithIncidence n k v u).card : ℤ) = cdfNumerator n k hk v i := by
  rcases le_or_gt i n with hin | hni
  · exact theorem_cdf_count_formula_of_le hk hv hin
  · have hIcc : Finset.Icc i n = ∅ := Finset.Icc_eq_empty_of_lt hni
    rw [hIcc, Finset.sum_empty, cdfNumerator_def]
    dsimp only
    set M := maxComplementFreq n k hk v
    have hni0 : n - i = 0 := Nat.sub_eq_zero_of_le (le_of_lt hni)
    rw [hni0]
    rcases Nat.eq_zero_or_pos M with hM0 | hMpos
    · rw [hM0, Finset.Icc_self, Finset.sum_singleton]
      simp only [CharP.cast_eq_zero, sub_zero]
      have h0n : 0 ≤ (n : ℤ) - 1 := by omega
      have hch1 : intChoose ((n : ℤ) - 1) (n : ℤ) = 0 :=
        intChoose_eq_zero_of_lt h0n (by omega)
      have hch2 : intChoose ((n : ℤ) - 1) ((i : ℤ) - 1) = 0 :=
        intChoose_eq_zero_of_lt h0n (by omega)
      rw [hch1, hch2]
      ring
    · rw [Finset.Icc_eq_empty_of_lt hMpos, Finset.sum_empty]

/-- Natural-number binomial closed-form `O(n)` formula for the upper-tail configuration count
when `n > 0`, `k > 0`, and `1 ≤ i`. -/
theorem theorem_cdf_count_formula_nat {n k : ℕ} (hn : 0 < n) (hk : 0 < k) {v : Fin k → ℕ}
    (hv : ∀ j, v j ≤ n) {i : ℕ} (hi : 1 ≤ i) :
    ∑ u ∈ Finset.Icc i n, ((configsWithIncidence n k v u).card : ℤ) =
      let M := maxComplementFreq n k hk v
      ∑ m ∈ Finset.Icc M (n - i),
        (-1 : ℤ) ^ m * (n.choose m : ℤ) *
          ((-1 : ℤ) ^ M * ((n - m - 1).choose (n - M) : ℤ) +
            (-1 : ℤ) ^ (n - i) * ((n - m - 1).choose (i - 1) : ℤ)) *
          ∏ j : Fin k, (m.choose (n - v j) : ℤ) := by
  rw [theorem_cdf_count_formula hn hk hv i, cdfNumerator_def]
  set M := maxComplementFreq n k hk v
  have hMn : M ≤ n := maxComplementFreq_le n k hk v
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [Finset.mem_Icc] at hm
  have hm1 : m + 1 ≤ n := by omega
  have h1 : (n : ℤ) - m - 1 = ((n - m - 1 : ℕ) : ℤ) := by omega
  have h2 : (n : ℤ) - M = ((n - M : ℕ) : ℤ) := by omega
  have h3 : (i : ℤ) - 1 = ((i - 1 : ℕ) : ℤ) := by omega
  rw [h1, h2, h3, intChoose_natCast, intChoose_natCast]

/-- Closed-form `O(n)` formula for the real-valued upper-tail cumulative distribution function
`\sum_{u=i}^n p(I = u)` of the incidence statistic under the fixed-marginal null model. -/
theorem theorem_cdf_formula {n k : ℕ} (hn : 0 < n) (hk : 0 < k) {v : Fin k → ℕ}
    (hv : ∀ j, v j ≤ n) (i : ℕ) :
    ∑ u ∈ Finset.Icc i n, (incidencePMF n k v hv u).toReal =
      (cdfNumerator n k hk v i : ℝ) / (cdfDenominator n k v : ℝ) := by
  have hsum :
      ∑ u ∈ Finset.Icc i n, (incidencePMF n k v hv u).toReal =
        (∑ u ∈ Finset.Icc i n, ((configsWithIncidence n k v u).card : ℝ)) /
          (cdfDenominator n k v : ℝ) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [incidencePMF_apply_eq_div, cdfDenominator_def, Nat.cast_prod]
  have hcast := congrArg (Int.cast : ℤ → ℝ) (theorem_cdf_count_formula hn hk hv i)
  push_cast at hcast
  rw [hsum, hcast]

/-- Exact rational expression `N / D` for the upper-tail cumulative distribution function
`\sum_{u=i}^n p(I = u)`. -/
def cdfRat (n k : ℕ) (hk : 0 < k) (v : Fin k → ℕ) (i : ℕ) : ℚ :=
  (cdfNumerator n k hk v i : ℚ) / (cdfDenominator n k v : ℚ)

theorem cdfRat_def (n k : ℕ) (hk : 0 < k) (v : Fin k → ℕ) (i : ℕ) :
    cdfRat n k hk v i = (cdfNumerator n k hk v i : ℚ) / (cdfDenominator n k v : ℚ) :=
  rfl

/-- Exact rational equality between the summed PMF `\sum_{u=i}^n \mathrm{incidencePMFRat}(u)` and
the `O(n)` closed-form rational CDF `cdfRat`. -/
theorem theorem_cdf_rat_eq {n k : ℕ} (hn : 0 < n) (hk : 0 < k) {v : Fin k → ℕ}
    (hv : ∀ j, v j ≤ n) (i : ℕ) :
    ∑ u ∈ Finset.Icc i n, incidencePMFRat n k v u = cdfRat n k hk v i := by
  have hsum :
      ∑ u ∈ Finset.Icc i n, incidencePMFRat n k v u =
        (∑ u ∈ Finset.Icc i n, ((configsWithIncidence n k v u).card : ℚ)) /
          (cdfDenominator n k v : ℚ) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [incidencePMFRat_eq_div, cdfDenominator_def, Nat.cast_prod]
  have hcast := congrArg (Int.cast : ℤ → ℚ) (theorem_cdf_count_formula hn hk hv i)
  push_cast at hcast
  rw [hsum, hcast, cdfRat_def]

theorem cdf_toReal_eq_rat {n k : ℕ} (hn : 0 < n) (hk : 0 < k) {v : Fin k → ℕ}
    (hv : ∀ j, v j ≤ n) (i : ℕ) :
    ∑ u ∈ Finset.Icc i n, (incidencePMF n k v hv u).toReal = (cdfRat n k hk v i : ℝ) := by
  rw [theorem_cdf_formula hn hk hv i, cdfRat_def]
  push_cast
  rfl

/-! ### Concrete 4 × 3 tail CDF benchmark verification -/

private lemma example_maxComplementFreq :
    maxComplementFreq 4 3 (by decide) exampleColSums3 = 2 := by
  decide

theorem example_cdfDenominator_val :
    cdfDenominator 4 3 exampleColSums3 = 96 := by
  rw [cdfDenominator_def, Fin.prod_univ_three]
  decide

theorem example_cdfNumerator_zero :
    cdfNumerator 4 3 (by decide) exampleColSums3 0 = 96 := by
  rw [cdfNumerator_def, example_maxComplementFreq]
  decide

theorem example_cdfNumerator_one :
    cdfNumerator 4 3 (by decide) exampleColSums3 1 = 84 := by
  rw [cdfNumerator_def, example_maxComplementFreq]
  decide

theorem example_cdfNumerator_two :
    cdfNumerator 4 3 (by decide) exampleColSums3 2 = 24 := by
  rw [cdfNumerator_def, example_maxComplementFreq]
  decide

theorem example_cdfNumerator_three :
    cdfNumerator 4 3 (by decide) exampleColSums3 3 = 0 := by
  rw [cdfNumerator_def, example_maxComplementFreq]
  decide

theorem example_cdfRat_zero :
    cdfRat 4 3 (by decide) exampleColSums3 0 = 1 := by
  rw [cdfRat_def, example_cdfNumerator_zero, example_cdfDenominator_val]
  norm_num

theorem example_cdfRat_one :
    cdfRat 4 3 (by decide) exampleColSums3 1 = 7 / 8 := by
  rw [cdfRat_def, example_cdfNumerator_one, example_cdfDenominator_val]
  norm_num

theorem example_cdfRat_two :
    cdfRat 4 3 (by decide) exampleColSums3 2 = 1 / 4 := by
  rw [cdfRat_def, example_cdfNumerator_two, example_cdfDenominator_val]
  norm_num

theorem example_cdfRat_three :
    cdfRat 4 3 (by decide) exampleColSums3 3 = 0 := by
  rw [cdfRat_def, example_cdfNumerator_three, example_cdfDenominator_val]
  norm_num

theorem example_tail_pmf_rat_sum_zero :
    ∑ u ∈ Finset.Icc 0 4, incidencePMFRat 4 3 exampleColSums3 u = 1 := by
  rw [theorem_cdf_rat_eq (by decide) (by decide) exampleColSums3_le_four 0, example_cdfRat_zero]

theorem example_tail_pmf_rat_sum_one :
    ∑ u ∈ Finset.Icc 1 4, incidencePMFRat 4 3 exampleColSums3 u = 7 / 8 := by
  rw [theorem_cdf_rat_eq (by decide) (by decide) exampleColSums3_le_four 1, example_cdfRat_one]

theorem example_tail_pmf_rat_sum_two :
    ∑ u ∈ Finset.Icc 2 4, incidencePMFRat 4 3 exampleColSums3 u = 1 / 4 := by
  rw [theorem_cdf_rat_eq (by decide) (by decide) exampleColSums3_le_four 2, example_cdfRat_two]

theorem example_tail_pmf_rat_sum_three :
    ∑ u ∈ Finset.Icc 3 4, incidencePMFRat 4 3 exampleColSums3 u = 0 := by
  rw [theorem_cdf_rat_eq (by decide) (by decide) exampleColSums3_le_four 3, example_cdfRat_three]

theorem example_tail_pmf_real_sum_zero :
    ∑ u ∈ Finset.Icc 0 4,
      (incidencePMF 4 3 exampleColSums3 exampleColSums3_le_four u).toReal = 1 := by
  rw [cdf_toReal_eq_rat (by decide) (by decide) exampleColSums3_le_four 0, example_cdfRat_zero]
  norm_num

theorem example_tail_pmf_real_sum_one :
    ∑ u ∈ Finset.Icc 1 4,
      (incidencePMF 4 3 exampleColSums3 exampleColSums3_le_four u).toReal = 7 / 8 := by
  rw [cdf_toReal_eq_rat (by decide) (by decide) exampleColSums3_le_four 1, example_cdfRat_one]
  norm_num

theorem example_tail_pmf_real_sum_two :
    ∑ u ∈ Finset.Icc 2 4,
      (incidencePMF 4 3 exampleColSums3 exampleColSums3_le_four u).toReal = 1 / 4 := by
  rw [cdf_toReal_eq_rat (by decide) (by decide) exampleColSums3_le_four 2, example_cdfRat_two]
  norm_num

theorem example_tail_pmf_real_sum_three :
    ∑ u ∈ Finset.Icc 3 4,
      (incidencePMF 4 3 exampleColSums3 exampleColSums3_le_four u).toReal = 0 := by
  rw [cdf_toReal_eq_rat (by decide) (by decide) exampleColSums3_le_four 3, example_cdfRat_three]
  norm_num

end Papers.arxiv_2109_13876
