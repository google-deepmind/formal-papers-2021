module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bart Jacobs, "Urns & Tubes",
   arXiv:2110.02155, https://arxiv.org/abs/2110.02155, DOI:
   https://doi.org/10.32408/compositionality-4-4. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_02155.FirstFull
public import Papers.arxiv_2110_02155.NegativeMMO

import Mathlib.Tactic.FinCases

/-!
# Bivariate Number-Theoretic Corollaries

Combinatorial and analytic series identities extracted from the normalization of bivariate
(two-tube) first-full and negative draw distributions for Bart Jacobs, *Urns & Tubes*
(`arXiv:2110.02155v2`), covering Section 9.

## Main declarations

- **Denominator positivity**:
  - `multichoose_add_pos` and `multichoose_add_pos_right`: strict positivity of
    `(a + b).multichoose K` whenever `0 < a` (respectively `0 < b`), ensuring all fractional Pólya
    terms in the bivariate Pólya identities have strictly positive denominators.
- **Bivariate first-full identities**:
  - `bivariate_firstFull_multinomial`: for `0 < n`, `0 < m`, and `0 ≤ r`, `0 ≤ s`, `r + s = 1`,
    `r ^ n * ∑ j < m, n.multichoose j * s ^ j + s ^ m * ∑ i < n, m.multichoose i * r ^ i = 1`.
  - `bivariate_firstFull_hypergeometric`: for `0 < n ≤ N` and `0 < m ≤ M`,
    `∑ j < m, n.multichoose j * (N - n + (M - j)).choose (N - n) +
    ∑ i < n, m.multichoose i * (N - i + (M - m)).choose (M - m) = (N + M).choose N`.
  - `bivariate_firstFull_polya`: for `0 < n`, `0 < m`, `0 < N`, and `0 < M`,
    `n * N.multichoose n * ∑ j < m, M.multichoose j / (n + j).multichoose (N + M) +
    m * M.multichoose m * ∑ i < n, N.multichoose i / (i + m).multichoose (N + M) = N + M`.
- **Bivariate negative identities**:
  - `hasSum_bivariate_negative_multinomial` and `bivariate_negative_multinomial`: for `0 < n`,
    `0 < m`, and `0 < r`, `0 < s`, `r + s = 1`, `HasSum` and `tsum` forms of
    `∑_{i ≥ 0} (n.multichoose (m + i) * s ^ i + m.multichoose (n + i) * r ^ i) =
    1 / (r ^ n * s ^ m)`.
  - `bivariate_negative_hypergeometric`: for `0 < n ≤ N` and `0 < m ≤ M`,
    `∑_{j ≤ M - m} n.multichoose (m + j) * (N - n + (M - m - j)).choose (N - n) +
    ∑_{i ≤ N - n} m.multichoose (n + i) * (N - n - i + (M - m)).choose (M - m) =
    (N + M).choose N`.
  - `summable_bivariate_negative_polya_left`, `summable_bivariate_negative_polya_right`,
    `bivariate_negative_polya`, `hasSum_bivariate_negative_polya_nat_add`, and
    `bivariate_negative_polya_nat_add`: summability and exact value `N + M` of the bivariate
    negative Pólya tail series in both `{j : ℕ // m ≤ j}` subtype form and shifted-`ℕ` form.
- **Concrete benchmarks**:
  - `bivariate_corollaries_benchmarks`: concrete non-degenerate instances verifying all six
    bivariate identities on explicit two-tube parameters.

## Source correspondence

- **Section 9**:
  - Corollary `\label{BinFirstFullCor}`:
    - Item `\label{BinFirstFullCorMulnom}`: `bivariate_firstFull_multinomial`.
    - Item `\label{BinFirstFullCorHypgeom}`: `bivariate_firstFull_hypergeometric`.
    - Item `\label{BinFirstFullCorPolya}`: `bivariate_firstFull_polya`.
  - Corollary `\label{BinNegativeCor}`:
    - Item `\label{BinNegativeCorMulnom}`: `hasSum_bivariate_negative_multinomial`,
      `bivariate_negative_multinomial`.
    - Item `\label{BinNegativeCorHypgeom}`: `bivariate_negative_hypergeometric`.
    - Item `\label{BinNegativeCorPolya}`: `summable_bivariate_negative_polya_left`,
      `summable_bivariate_negative_polya_right`, `bivariate_negative_polya`,
      `hasSum_bivariate_negative_polya_nat_add`, `bivariate_negative_polya_nat_add`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2110_02155

open scoped ENNReal Finset

noncomputable section

section BivariateHelpers

/-- Every multichoose denominator `(a + b).multichoose K` is strictly positive when `0 < a`. -/
theorem multichoose_add_pos {a : ℕ} (ha : 0 < a) (b K : ℕ) :
    0 < (a + b).multichoose K := by
  rw [Nat.multichoose_eq]
  exact Nat.choose_pos (by omega)

/-- Every multichoose denominator `(a + b).multichoose K` is strictly positive when `0 < b`. -/
theorem multichoose_add_pos_right (a : ℕ) {b : ℕ} (hb : 0 < b) (K : ℕ) :
    0 < (a + b).multichoose K := by
  rw [add_comm]
  exact multichoose_add_pos hb a K

private abbrev binPair (a b : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b

@[simp]
private lemma binPair_zero (a b : ℕ) : binPair a b 0 = a := by
  simp [binPair]

@[simp]
private lemma binPair_one (a b : ℕ) : binPair a b 1 = b := by
  simp [binPair]

@[simp]
private lemma degree_binPair (a b : ℕ) : (binPair a b).degree = a + b := by
  simp [binPair]

private lemma binPair_ne_zero_left {a : ℕ} (ha : 0 < a) (b : ℕ) : binPair a b ≠ 0 := by
  intro h
  have h0 := DFunLike.congr_fun h 0
  simp at h0
  omega

private lemma unitMultiset_le_binPair {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    unitMultiset (Fin 2) ≤ binPair a b := by
  intro i
  fin_cases i <;> simp [unitMultiset_apply] <;> omega

private lemma binPair_le_binPair {a b A B : ℕ} (ha : a ≤ A) (hb : b ≤ B) :
    binPair a b ≤ binPair A B := by
  intro i
  fin_cases i <;> simp [ha, hb]

private lemma binPair_tsub (A B a b : ℕ) :
    binPair A B - binPair a b = binPair (A - a) (B - b) := by
  ext i
  fin_cases i <;> simp [Finsupp.tsub_apply]

private lemma binPair_add (A B a b : ℕ) :
    binPair A B + binPair a b = binPair (A + a) (B + b) := by
  ext i
  fin_cases i <;> simp [add_left_comm, add_comm]

private lemma support_binPair_of_pos {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    (binPair a b).support = Finset.univ := by
  ext i
  fin_cases i <;> simp [Finsupp.mem_support_iff, ha.ne', hb.ne']

private lemma multinomial_binPair (a b : ℕ) :
    (binPair a b).multinomial = (a + b).choose a := by
  have h1 := multisetFactorial_mul_multinomial (binPair a b)
  rw [degree_binPair, multisetFactorial_eq_prod_of_support_subset (Finset.subset_univ _),
    Fin.prod_univ_two, binPair_zero, binPair_one] at h1
  have h2 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a b)
  rw [Nat.add_sub_cancel_left] at h2
  refine Nat.eq_of_mul_eq_mul_left (Nat.mul_pos a.factorial_pos b.factorial_pos) ?_
  calc a.factorial * b.factorial * (binPair a b).multinomial
      = (a + b).factorial := h1
    _ = a.factorial * b.factorial * (a + b).choose a := by rw [← h2]; ring

private lemma multisetChoose_binPair (A B a b : ℕ) :
    multisetChoose (binPair A B) (binPair a b) = A.choose a * B.choose b := by
  rw [multisetChoose_eq_prod_univ, Fin.prod_univ_two, binPair_zero, binPair_zero,
    binPair_one, binPair_one]

private lemma multisetMultichoose_binPair {A B : ℕ} (hA : 0 < A) (hB : 0 < B) (a b : ℕ) :
    multisetMultichoose (binPair A B) (binPair a b) = A.multichoose a * B.multichoose b := by
  rw [multisetMultichoose_def, support_binPair_of_pos hA hB, Fin.prod_univ_two,
    binPair_zero, binPair_zero, binPair_one, binPair_one]

private lemma binaryPMF_ofReal_toReal_zero {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hrs : r + s = 1) :
    (binaryPMF (ENNReal.ofReal r) (ENNReal.ofReal_le_one.mpr (by linarith)) 0).toReal = r := by
  rw [binaryPMF_zero, ENNReal.toReal_ofReal hr]

private lemma binaryPMF_ofReal_toReal_one {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hrs : r + s = 1) :
    (binaryPMF (ENNReal.ofReal r) (ENNReal.ofReal_le_one.mpr (by linarith)) 1).toReal = s := by
  have h1 : (1 : ℝ≥0∞) - ENNReal.ofReal r = ENNReal.ofReal s := by
    have hs_eq : s = 1 - r := by linarith
    rw [hs_eq, ← ENNReal.ofReal_one, ENNReal.ofReal_sub 1 hr]
  rw [binaryPMF_one, h1, ENNReal.toReal_ofReal hs]

private lemma binaryPMF_ofReal_ne_zero {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hrs : r + s = 1)
    (c : Fin 2) :
    binaryPMF (ENNReal.ofReal r) (ENNReal.ofReal_le_one.mpr (by linarith)) c ≠ 0 := by
  fin_cases c
  · change binaryPMF (ENNReal.ofReal r) _ 0 ≠ 0
    rw [binaryPMF_zero]
    exact (ENNReal.ofReal_pos.mpr hr).ne'
  · change binaryPMF (ENNReal.ofReal r) _ 1 ≠ 0
    have h1 : (1 : ℝ≥0∞) - ENNReal.ofReal r = ENNReal.ofReal s := by
      have hs_eq : s = 1 - r := by linarith
      rw [hs_eq, ← ENNReal.ofReal_one, ENNReal.ofReal_sub 1 hr.le]
    rw [binaryPMF_one, h1]
    exact (ENNReal.ofReal_pos.mpr hs).ne'

private lemma hg_cross_eq (n' k A B : ℕ) :
    (n' + A + 1).choose n' * (k + B).choose k * (A + 1) *
        (n' + k + A + B + 1).choose (n' + A + 1) =
      (n' + k).choose k * (A + B).choose A *
        (n' + k + A + B + 1).choose (n' + k) * (A + B + 1) := by
  have hpos : 0 < n'.factorial * A.factorial * k.factorial * B.factorial := by positivity
  refine Nat.eq_of_mul_eq_mul_left hpos ?_
  have hc1 := Nat.choose_mul_factorial_mul_factorial (by omega : n' ≤ n' + A + 1)
  rw [show n' + A + 1 - n' = A + 1 by omega, Nat.factorial_succ A] at hc1
  have hc2 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right k B)
  rw [Nat.add_sub_cancel_left] at hc2
  have hc3 := Nat.choose_mul_factorial_mul_factorial (by omega : n' + A + 1 ≤ n' + k + A + B + 1)
  rw [show n' + k + A + B + 1 - (n' + A + 1) = k + B by omega] at hc3
  have hd1 := Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ n' + k)
  rw [show n' + k - k = n' by omega] at hd1
  have hd2 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right A B)
  rw [Nat.add_sub_cancel_left] at hd2
  have hd3 := Nat.choose_mul_factorial_mul_factorial (by omega : n' + k ≤ n' + k + A + B + 1)
  rw [show n' + k + A + B + 1 - (n' + k) = A + B + 1 by omega] at hd3
  calc n'.factorial * A.factorial * k.factorial * B.factorial *
        ((n' + A + 1).choose n' * (k + B).choose k * (A + 1) *
          (n' + k + A + B + 1).choose (n' + A + 1))
      = ((n' + A + 1).choose n' * n'.factorial * ((A + 1) * A.factorial)) *
          ((k + B).choose k * k.factorial * B.factorial) *
          (n' + k + A + B + 1).choose (n' + A + 1) := by ring
    _ = (n' + A + 1).factorial * (k + B).factorial *
          (n' + k + A + B + 1).choose (n' + A + 1) := by rw [hc1, hc2]
    _ = (n' + k + A + B + 1).choose (n' + A + 1) *
          (n' + A + 1).factorial * (k + B).factorial := by ring
    _ = (n' + k + A + B + 1).factorial := hc3
    _ = (n' + k + A + B + 1).choose (n' + k) *
          (n' + k).factorial * (A + B + 1).factorial := hd3.symm
    _ = (n' + k + A + B + 1).choose (n' + k) *
          ((n' + k).choose k * k.factorial * n'.factorial) *
          ((A + B + 1) * ((A + B).choose A * A.factorial * B.factorial)) := by
          rw [← hd1, Nat.factorial_succ (A + B), ← hd2]
    _ = n'.factorial * A.factorial * k.factorial * B.factorial *
          ((n' + k).choose k * (A + B).choose A *
            (n' + k + A + B + 1).choose (n' + k) * (A + B + 1)) := by ring

private lemma hg_term_real_eq {n N M k : ℕ} (hn : 0 < n) (hN : n ≤ N) (hk : k ≤ M) :
    ((N.choose (n - 1) : ℝ) * (M.choose k : ℝ) / ((N + M).choose (n - 1 + k) : ℝ)) *
        (((N - (n - 1) : ℕ) : ℝ) / ((N + M - (n - 1 + k) : ℕ) : ℝ)) =
      ((n.multichoose k : ℝ) * ((N - n + (M - k)).choose (N - n) : ℝ)) /
        ((N + M).choose N : ℝ) := by
  set n' := n - 1
  set A := N - n
  set B := M - k
  have hN_eq : N = n' + A + 1 := by omega
  have hM_eq : M = k + B := by omega
  have hNM_eq : N + M = n' + k + A + B + 1 := by omega
  have hsub1 : N - (n - 1) = A + 1 := by omega
  have hsub2 : N + M - (n - 1 + k) = A + B + 1 := by omega
  have hmc : n.multichoose k = (n' + k).choose k := by
    rw [Nat.multichoose_eq, show n + k - 1 = n' + k by omega]
  have hd1_pos : (0 : ℝ) < ((N + M).choose (n - 1 + k) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : n - 1 + k ≤ N + M)
  have hd2_pos : (0 : ℝ) < ((N + M - (n - 1 + k) : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < N + M - (n - 1 + k))
  have hd3_pos : (0 : ℝ) < ((N + M).choose N : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.le_add_right N M)
  rw [div_mul_div_comm, div_eq_div_iff (mul_pos hd1_pos hd2_pos).ne' hd3_pos.ne']
  have hnat : (N.choose (n - 1) * M.choose k) * (N - (n - 1)) * (N + M).choose N =
      (n.multichoose k * (A + B).choose A) *
        ((N + M).choose (n - 1 + k) * (N + M - (n - 1 + k))) := by
    rw [hmc, hsub1, hsub2, show n - 1 = n' from rfl, hNM_eq, hN_eq, hM_eq]
    simpa [mul_assoc] using hg_cross_eq n' k A B
  have hcast : (((N.choose (n - 1) * M.choose k) * (N - (n - 1)) * (N + M).choose N : ℕ) : ℝ) =
      (((n.multichoose k * (A + B).choose A) *
        ((N + M).choose (n - 1 + k) * (N + M - (n - 1 + k))) : ℕ) : ℝ) := by
    exact_mod_cast hnat
  push_cast at hcast
  linarith

private lemma mul_multichoose_add_eq' {a r : ℕ} (ha : 0 < a) :
    a.multichoose r * (a + r) = (r + 1) * a.multichoose (r + 1) := by
  have h := Nat.add_one_mul_choose_eq (a + r - 1) r
  rw [show a + r - 1 + 1 = a + r by omega] at h
  rw [Nat.multichoose_eq, Nat.multichoose_eq, show a + (r + 1) - 1 = a + r by omega]
  linarith

private lemma mul_multichoose_comm {P Q : ℕ} (hP : 0 < P) (hQ : 0 < Q) :
    Q * P.multichoose Q = P * Q.multichoose P := by
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le' hP
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hQ
  change (q + 1) * (p + 1).multichoose (q + 1) = (p + 1) * (q + 1).multichoose (p + 1)
  have h1 := Nat.add_one_mul_choose_eq (p + q) q
  have h2 := Nat.add_one_mul_choose_eq (p + q) p
  have hsymm : (p + q).choose q = (p + q).choose p := by
    rw [← Nat.choose_symm (Nat.le_add_left q p), Nat.add_sub_cancel]
  rw [Nat.multichoose_eq, Nat.multichoose_eq,
    show p + 1 + (q + 1) - 1 = p + q + 1 by omega,
    show q + 1 + (p + 1) - 1 = p + q + 1 by omega]
  calc (q + 1) * (p + q + 1).choose (q + 1)
      = (p + q + 1) * (p + q).choose q := by rw [mul_comm, ← h1]
    _ = (p + q + 1) * (p + q).choose p := by rw [hsymm]
    _ = (p + 1) * (p + q + 1).choose (p + 1) := by rw [h2, mul_comm]

private lemma polya_term_real_eq {n N M k : ℕ} (hn : 0 < n) (hN : 0 < N) (hM : 0 < M) :
    ((N.multichoose (n - 1) * M.multichoose k : ℕ) : ℝ) /
        ((N + M).multichoose (n - 1 + k) : ℝ) *
        (((N + (n - 1) : ℕ) : ℝ) / ((N + M + (n - 1 + k) : ℕ) : ℝ)) =
      (1 / (N + M : ℝ)) *
        ((n : ℝ) * (N.multichoose n : ℝ) *
          ((M.multichoose k : ℝ) / ((n + k).multichoose (N + M) : ℝ))) := by
  have hnum : N.multichoose (n - 1) * (N + (n - 1)) = n * N.multichoose n := by
    simpa [show n - 1 + 1 = n by omega] using mul_multichoose_add_eq' (r := n - 1) hN
  have hden : (N + M).multichoose (n - 1 + k) * (N + M + (n - 1 + k)) =
      (N + M) * (n + k).multichoose (N + M) := by
    calc (N + M).multichoose (n - 1 + k) * (N + M + (n - 1 + k))
        = (n + k) * (N + M).multichoose (n + k) := by
            simpa [show n - 1 + k + 1 = n + k by omega] using
              mul_multichoose_add_eq' (r := n - 1 + k) (Nat.add_pos_left hN M)
      _ = (N + M) * (n + k).multichoose (N + M) :=
            mul_multichoose_comm (Nat.add_pos_left hN M) (by omega)
  have hd1 : ((N + M).multichoose (n - 1 + k) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (multichoose_add_pos hN M (n - 1 + k)).ne'
  have hd2 : ((N + M + (n - 1 + k) : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by omega)
  have hd3 : (N + M : ℝ) ≠ 0 := by positivity
  have hd4 : ((n + k).multichoose (N + M) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (multichoose_add_pos hn k (N + M)).ne'
  rw [div_mul_div_comm, one_div_mul_eq_div, mul_div_assoc', div_div,
    div_eq_div_iff (mul_ne_zero hd1 hd2) (mul_ne_zero hd4 hd3)]
  have hnat : (N.multichoose (n - 1) * M.multichoose k) * (N + (n - 1)) *
      ((n + k).multichoose (N + M) * (N + M)) =
      (n * N.multichoose n * M.multichoose k) *
        ((N + M).multichoose (n - 1 + k) * (N + M + (n - 1 + k))) := by
    calc (N.multichoose (n - 1) * M.multichoose k) * (N + (n - 1)) *
          ((n + k).multichoose (N + M) * (N + M))
        = (N.multichoose (n - 1) * (N + (n - 1))) * M.multichoose k *
            ((N + M) * (n + k).multichoose (N + M)) := by ring
      _ = (n * N.multichoose n * M.multichoose k) *
            ((N + M).multichoose (n - 1 + k) * (N + M + (n - 1 + k))) := by
            rw [hnum, ← hden]
  have hcast : (((N.multichoose (n - 1) * M.multichoose k) * (N + (n - 1)) *
      ((n + k).multichoose (N + M) * (N + M)) : ℕ) : ℝ) =
      (((n * N.multichoose n * M.multichoose k) *
        ((N + M).multichoose (n - 1 + k) * (N + M + (n - 1 + k))) : ℕ) : ℝ) := by
    exact_mod_cast hnat
  push_cast at hcast ⊢
  linear_combination hcast

private lemma negDraws_binPair_zero {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (i : ℕ) :
    negDraws (n + m + i) (binPair n m) 0 = {binPair (n - 1) (m + i)} := by
  ext φ
  rw [mem_negDraws_iff, Finset.mem_singleton]
  refine ⟨fun ⟨hdeg, hle, h0⟩ ↦ ?_, fun h ↦ ?_⟩
  · simp only [binPair_zero] at h0
    have h1le : m ≤ φ 1 := by
      have := hle 1
      simpa [Finsupp.tsub_apply] using this
    have hdeg' : φ 0 + φ 1 = n + m + i - 1 := by
      simpa [Finsupp.degree_eq_sum, Fin.sum_univ_two] using hdeg
    ext c
    fin_cases c
    · simpa using h0
    · simp; omega
  · subst h
    refine ⟨by simp; omega, fun c ↦ ?_, by simp⟩
    fin_cases c <;> simp [Finsupp.tsub_apply]

private lemma negDraws_binPair_one {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (i : ℕ) :
    negDraws (n + m + i) (binPair n m) 1 = {binPair (n + i) (m - 1)} := by
  ext φ
  rw [mem_negDraws_iff, Finset.mem_singleton]
  refine ⟨fun ⟨hdeg, hle, h1⟩ ↦ ?_, fun h ↦ ?_⟩
  · simp only [binPair_one] at h1
    have h0le : n ≤ φ 0 := by
      have := hle 0
      simpa [Finsupp.tsub_apply] using this
    have hdeg' : φ 0 + φ 1 = n + m + i - 1 := by
      simpa [Finsupp.degree_eq_sum, Fin.sum_univ_two] using hdeg
    ext c
    fin_cases c
    · simp; omega
    · simpa using h1
  · subst h
    refine ⟨by simp; omega, fun c ↦ ?_, by simp⟩
    fin_cases c <;> simp [Finsupp.tsub_apply]

private lemma hasSum_toReal_of_tsum_eq_one {f : ℕ → ℝ≥0∞} (hsum : ∑' k, f k = 1) :
    HasSum (fun k ↦ (f k).toReal) 1 := by
  have htop : ∑' k, f k ≠ ⊤ := by rw [hsum]; exact ENNReal.one_ne_top
  have h := ENNReal.hasSum_toReal htop
  have hpt : ∀ k, f k ≠ ⊤ := fun k ↦
    ne_top_of_le_ne_top htop (Summable.le_tsum CompleteLattice.summable k fun _ _ ↦ bot_le)
  rwa [← ENNReal.tsum_toReal_eq hpt, hsum, ENNReal.toReal_one] at h

private lemma hasSum_shift_of_zero_below {g : ℕ → ℝ} {K : ℕ}
    (hz : ∀ k < K, g k = 0) (hg : HasSum g 1) :
    HasSum (fun i : ℕ ↦ g (K + i)) 1 := by
  have hsum0 : ∑ k ∈ Finset.range K, g k = 0 :=
    Finset.sum_eq_zero fun k hk ↦ hz k (Finset.mem_range.mp hk)
  have hshift := (hasSum_nat_add_iff' K).mpr hg
  rw [hsum0, sub_zero] at hshift
  simpa [add_comm] using hshift

private lemma hasSum_cancel_mul_left {C : ℝ} {f : ℕ → ℝ} (hC : C ≠ 0)
    (h : HasSum (fun i ↦ C * f i) 1) : HasSum f (1 / C) := by
  have hm := h.mul_left (1 / C)
  rw [mul_one] at hm
  exact hm.congr_fun fun i ↦ by rw [← mul_assoc, one_div_mul_cancel hC, one_mul]

private lemma hasSum_cancel_inv_left {C : ℝ} {f : ℕ → ℝ} (hC : C ≠ 0)
    (h : HasSum (fun i ↦ (1 / C) * f i) 1) : HasSum f C := by
  have hm := h.mul_left C
  rw [mul_one] at hm
  exact hm.congr_fun fun i ↦ by rw [← mul_assoc, mul_one_div_cancel hC, one_mul]

private lemma summable_cancel_mul_left {C : ℝ} {f : ℕ → ℝ} (hC : C ≠ 0)
    (h : Summable (fun i ↦ C * f i)) : Summable f :=
  (h.mul_left (1 / C)).congr fun i ↦ by rw [← mul_assoc, one_div_mul_cancel hC, one_mul]

end BivariateHelpers

section BivariateFirstFull

/-- Bivariate multinomial first-full identity: for `0 < n`, `0 < m`, and probabilities
`r, s ∈ [0, 1]` with `r + s = 1`,
`r ^ n * ∑ j < m, n.multichoose j * s ^ j + s ^ m * ∑ i < n, m.multichoose i * r ^ i = 1`. -/
theorem bivariate_firstFull_multinomial {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (hrs : r + s = 1) :
    r ^ n * (∑ j ∈ Finset.range m, (n.multichoose j : ℝ) * s ^ j) +
      s ^ m * (∑ i ∈ Finset.range n, (m.multichoose i : ℝ) * r ^ i) = 1 := by
  set ω : PMF (Fin 2) := binaryPMF (ENNReal.ofReal r) (ENNReal.ofReal_le_one.mpr (by linarith))
  set τ : Fin 2 →₀ ℕ := binPair n m
  have hω0 : (ω 0).toReal = r := binaryPMF_ofReal_toReal_zero hr hs hrs
  have hω1 : (ω 1).toReal = s := binaryPMF_ofReal_toReal_one hr hs hrs
  have hsum1 := sum_mnffProb_eq_one ω (unitMultiset_le_binPair hn hm)
  rw [Fin.sum_univ_two] at hsum1
  have hreal : (mnffProb ω τ 0).toReal + (mnffProb ω τ 1).toReal = 1 := by
    rw [← ENNReal.toReal_add (mnffProb_ne_top ω τ 0) (mnffProb_ne_top ω τ 1), hsum1,
      ENNReal.toReal_one]
  have h0 : (mnffProb ω τ 0).toReal =
      r ^ n * ∑ j ∈ Finset.range m, (n.multichoose j : ℝ) * s ^ j := by
    rw [toReal_mnffProb_apply, sum_firstFullDraws_fin2_zero (by simpa [τ] using hn), Finset.mul_sum]
    simp only [τ, binPair_zero, binPair_one]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change ((binPair (n - 1) j).multinomial : ℝ) *
        (∏ y : Fin 2, (ω y).toReal ^ (binPair (n - 1) j) y) * (ω 0).toReal =
      r ^ n * ((n.multichoose j : ℝ) * s ^ j)
    have hmc : (n - 1 + j).choose (n - 1) = n.multichoose j := by
      rw [← Nat.choose_symm (Nat.le_add_right (n - 1) j), Nat.add_sub_cancel_left,
        Nat.multichoose_eq, show n + j - 1 = n - 1 + j by omega]
    have hpow : r ^ (n - 1) * r = r ^ n := by rw [← pow_succ, Nat.sub_add_cancel hn]
    rw [multinomial_binPair, hmc, Fin.prod_univ_two, binPair_zero, binPair_one, hω0, hω1]
    linear_combination ((n.multichoose j : ℝ) * s ^ j) * hpow
  have h1 : (mnffProb ω τ 1).toReal =
      s ^ m * ∑ i ∈ Finset.range n, (m.multichoose i : ℝ) * r ^ i := by
    rw [toReal_mnffProb_apply, sum_firstFullDraws_fin2_one (by simpa [τ] using hm), Finset.mul_sum]
    simp only [τ, binPair_zero, binPair_one]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ((binPair i (m - 1)).multinomial : ℝ) *
        (∏ y : Fin 2, (ω y).toReal ^ (binPair i (m - 1)) y) * (ω 1).toReal =
      s ^ m * ((m.multichoose i : ℝ) * r ^ i)
    have hmc : (i + (m - 1)).choose i = m.multichoose i := by
      rw [Nat.multichoose_eq, show m + i - 1 = i + (m - 1) by omega]
    have hpow : s ^ (m - 1) * s = s ^ m := by rw [← pow_succ, Nat.sub_add_cancel hm]
    rw [multinomial_binPair, hmc, Fin.prod_univ_two, binPair_zero, binPair_one, hω0, hω1]
    linear_combination ((m.multichoose i : ℝ) * r ^ i) * hpow
  linarith

/-- Bivariate hypergeometric first-full identity: for `0 < n ≤ N` and `0 < m ≤ M`,
`∑ j < m, n.multichoose j * (N - n + (M - j)).choose (N - n) +
∑ i < n, m.multichoose i * (N - i + (M - m)).choose (M - m) = (N + M).choose N`. -/
theorem bivariate_firstFull_hypergeometric {n m N M : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hN : n ≤ N) (hM : m ≤ M) :
    (∑ j ∈ Finset.range m, n.multichoose j * (N - n + (M - j)).choose (N - n)) +
      (∑ i ∈ Finset.range n, m.multichoose i * (N - i + (M - m)).choose (M - m)) =
      (N + M).choose N := by
  set υ : Fin 2 →₀ ℕ := binPair N M
  set τ : Fin 2 →₀ ℕ := binPair n m
  have hτ : unitMultiset (Fin 2) ≤ τ := unitMultiset_le_binPair hn hm
  have hυ : τ ≤ υ := binPair_le_binPair hN hM
  have hsum1 := sum_hgffProb_eq_one υ τ hτ hυ
  rw [Fin.sum_univ_two] at hsum1
  have hreal : (hgffProb υ τ hτ hυ 0).toReal + (hgffProb υ τ hτ hυ 1).toReal = 1 := by
    rw [← ENNReal.toReal_add (hgffProb_ne_top υ τ hτ hυ 0) (hgffProb_ne_top υ τ hτ hυ 1), hsum1,
      ENNReal.toReal_one]
  have h0 : (hgffProb υ τ hτ hυ 0).toReal =
      (∑ j ∈ Finset.range m, (n.multichoose j * (N - n + (M - j)).choose (N - n) : ℝ)) /
        ((N + M).choose N : ℝ) := by
    rw [toReal_hgffProb_apply, sum_firstFullDraws_fin2_zero (by simpa [τ] using hn), Finset.sum_div]
    simp only [τ, binPair_zero, binPair_one]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjM : j ≤ M := (Finset.mem_range.mp hj).le.trans hM
    change ((multisetChoose υ (binPair (n - 1) j) : ℝ) /
          (υ.degree.choose (binPair (n - 1) j).degree : ℝ)) *
        (((υ - binPair (n - 1) j) 0 : ℝ) / ((υ - binPair (n - 1) j).degree : ℝ)) = _
    rw [multisetChoose_binPair, Nat.cast_mul, degree_binPair, degree_binPair, binPair_tsub,
      binPair_zero, degree_binPair, show N - (n - 1) + (M - j) = N + M - (n - 1 + j) by omega]
    exact hg_term_real_eq hn hN hjM
  have h1 : (hgffProb υ τ hτ hυ 1).toReal =
      (∑ i ∈ Finset.range n, (m.multichoose i * (N - i + (M - m)).choose (M - m) : ℝ)) /
        ((N + M).choose N : ℝ) := by
    rw [toReal_hgffProb_apply, sum_firstFullDraws_fin2_one (by simpa [τ] using hm), Finset.sum_div]
    simp only [τ, binPair_zero, binPair_one]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hiN : i ≤ N := (Finset.mem_range.mp hi).le.trans hN
    change ((multisetChoose υ (binPair i (m - 1)) : ℝ) /
          (υ.degree.choose (binPair i (m - 1)).degree : ℝ)) *
        (((υ - binPair i (m - 1)) 1 : ℝ) / ((υ - binPair i (m - 1)).degree : ℝ)) = _
    have hsymm : (M + N).choose M = (N + M).choose N := by
      rw [add_comm M N, ← Nat.choose_symm (Nat.le_add_right N M), Nat.add_sub_cancel_left]
    rw [multisetChoose_binPair, Nat.mul_comm (N.choose i), Nat.cast_mul, degree_binPair,
      degree_binPair, show (N + M).choose (i + (m - 1)) = (M + N).choose (m - 1 + i) by
        rw [add_comm N M, add_comm i (m - 1)],
      binPair_tsub, binPair_one, degree_binPair,
      show N - i + (M - (m - 1)) = M + N - (m - 1 + i) by omega]
    have hstep := hg_term_real_eq hm hM hiN
    rw [hsymm, add_comm (M - m) (N - i)] at hstep
    exact hstep
  have hd_pos : (0 : ℝ) < ((N + M).choose N : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.le_add_right N M)
  rw [h0, h1, ← add_div, div_eq_iff hd_pos.ne', one_mul] at hreal
  exact_mod_cast hreal

/-- Bivariate Pólya first-full identity: for `0 < n`, `0 < m`, `0 < N`, and `0 < M`,
`n * N.multichoose n * ∑ j < m, M.multichoose j / (n + j).multichoose (N + M) +
m * M.multichoose m * ∑ i < n, N.multichoose i / (i + m).multichoose (N + M) = N + M`. -/
theorem bivariate_firstFull_polya {n m N M : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hN : 0 < N) (hM : 0 < M) :
    (n : ℝ) * (N.multichoose n : ℝ) *
        (∑ j ∈ Finset.range m,
          (M.multichoose j : ℝ) / ((n + j).multichoose (N + M) : ℝ)) +
      (m : ℝ) * (M.multichoose m : ℝ) *
        (∑ i ∈ Finset.range n,
          (N.multichoose i : ℝ) / ((i + m).multichoose (N + M) : ℝ)) =
      (N + M : ℝ) := by
  set υ : Fin 2 →₀ ℕ := binPair N M
  set τ : Fin 2 →₀ ℕ := binPair n m
  have hυ : unitMultiset (Fin 2) ≤ υ := unitMultiset_le_binPair hN hM
  have hτ : unitMultiset (Fin 2) ≤ τ := unitMultiset_le_binPair hn hm
  have hυ0 : υ ≠ 0 := ne_zero_of_unitMultiset_le hυ
  have hsum1 := sum_plffProb_eq_one υ τ hυ hτ
  rw [Fin.sum_univ_two] at hsum1
  have hreal : (plffProb υ τ hυ0 0).toReal + (plffProb υ τ hυ0 1).toReal = 1 := by
    rw [← ENNReal.toReal_add (plffProb_ne_top υ τ hυ0 0) (plffProb_ne_top υ τ hυ0 1), hsum1,
      ENNReal.toReal_one]
  have hsupp_pos : ∀ φ : Fin 2 →₀ ℕ, ∀ y ∈ φ.support, υ y ≠ 0 := fun _ y _ ↦ by
    fin_cases y <;> simp [υ, hN.ne', hM.ne']
  have h0 : (plffProb υ τ hυ0 0).toReal =
      (1 / (N + M : ℝ)) * ((n : ℝ) * (N.multichoose n : ℝ) *
        ∑ j ∈ Finset.range m, (M.multichoose j : ℝ) / ((n + j).multichoose (N + M) : ℝ)) := by
    rw [toReal_plffProb_apply, sum_firstFullDraws_fin2_zero (by simpa [τ] using hn),
      Finset.mul_sum, Finset.mul_sum]
    simp only [τ, binPair_zero, binPair_one]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ite_eq_left (hsupp_pos _)]
    change ((multisetMultichoose υ (binPair (n - 1) j) : ℝ) /
          (υ.degree.multichoose (binPair (n - 1) j).degree : ℝ)) *
        (((υ + binPair (n - 1) j) 0 : ℝ) / ((υ + binPair (n - 1) j).degree : ℝ)) = _
    rw [multisetMultichoose_binPair hN hM, degree_binPair, degree_binPair, binPair_add,
      binPair_zero, degree_binPair, show N + (n - 1) + (M + j) = N + M + (n - 1 + j) by omega]
    simpa [Nat.cast_add] using polya_term_real_eq hn hN hM (k := j)
  have h1 : (plffProb υ τ hυ0 1).toReal =
      (1 / (N + M : ℝ)) * ((m : ℝ) * (M.multichoose m : ℝ) *
        ∑ i ∈ Finset.range n, (N.multichoose i : ℝ) / ((i + m).multichoose (N + M) : ℝ)) := by
    rw [toReal_plffProb_apply, sum_firstFullDraws_fin2_one (by simpa [τ] using hm),
      Finset.mul_sum, Finset.mul_sum]
    simp only [τ, binPair_zero, binPair_one]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ite_eq_left (hsupp_pos _)]
    change ((multisetMultichoose υ (binPair i (m - 1)) : ℝ) /
          (υ.degree.multichoose (binPair i (m - 1)).degree : ℝ)) *
        (((υ + binPair i (m - 1)) 1 : ℝ) / ((υ + binPair i (m - 1)).degree : ℝ)) = _
    rw [multisetMultichoose_binPair hN hM, Nat.mul_comm (N.multichoose i), degree_binPair,
      degree_binPair, add_comm i (m - 1), binPair_add, binPair_one, degree_binPair,
      show N + i + (M + (m - 1)) = N + M + (m - 1 + i) by omega]
    have hstep := polya_term_real_eq hm hM hN (k := i)
    rw [add_comm M N, add_comm m i, add_comm (M : ℝ) (N : ℝ)] at hstep
    exact hstep
  have hd_pos : (0 : ℝ) < (N + M : ℝ) := by positivity
  rw [h0, h1, ← mul_add, one_div_mul_eq_div, div_eq_iff hd_pos.ne', one_mul] at hreal
  exact hreal

end BivariateFirstFull

section BivariateNegative

/-- `HasSum` convergence for the bivariate negative multinomial identity: for `0 < n`, `0 < m`, and
probabilities `r, s ∈ (0, 1)` with `r + s = 1`, the series
`∑_{i ≥ 0} (n.multichoose (m + i) * s ^ i + m.multichoose (n + i) * r ^ i)` converges to
`1 / (r ^ n * s ^ m)`. -/
theorem hasSum_bivariate_negative_multinomial {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hrs : r + s = 1) :
    HasSum (fun i : ℕ ↦ (n.multichoose (m + i) : ℝ) * s ^ i +
      (m.multichoose (n + i) : ℝ) * r ^ i) (1 / (r ^ n * s ^ m)) := by
  set ω : PMF (Fin 2) := binaryPMF (ENNReal.ofReal r) (ENNReal.ofReal_le_one.mpr (by linarith))
  set τ : Fin 2 →₀ ℕ := binPair n m
  have hω0 : (ω 0).toReal = r := binaryPMF_ofReal_toReal_zero hr.le hs.le hrs
  have hω1 : (ω 1).toReal = s := binaryPMF_ofReal_toReal_one hr.le hs.le hrs
  have hsupp : (τ.support : Set (Fin 2)) ⊆ ω.support := fun c _ ↦ by
    rw [PMF.mem_support_iff]
    exact binaryPMF_ofReal_ne_zero hr hs hrs c
  have htsum1 := sum_negMultinomial_eq_one ω (binPair_ne_zero_left hn m) hsupp
  have hshift : HasSum (fun i : ℕ ↦ (negMultinomial ω τ (n + m + i)).toReal) 1 :=
    hasSum_shift_of_zero_below
      (fun k hk ↦ by
        rw [negMultinomial_eq_zero_of_lt_degree ω (by simpa [τ] using hk), ENNReal.toReal_zero])
      (hasSum_toReal_of_tsum_eq_one htsum1)
  have hterm : ∀ i : ℕ, (negMultinomial ω τ (n + m + i)).toReal =
      (r ^ n * s ^ m) * ((n.multichoose (m + i) : ℝ) * s ^ i +
        (m.multichoose (n + i) : ℝ) * r ^ i) := fun i ↦ by
    have hk_eq : n + m + i = (n + m + i - 1) + 1 := by omega
    rw [hk_eq, negMultinomial_succ, support_binPair_of_pos hn hm, Fin.sum_univ_two,
      ← hk_eq, negDraws_binPair_zero hn hm i, negDraws_binPair_one hn hm i,
      Finset.sum_singleton, Finset.sum_singleton]
    have hdeg0 : (binPair (n - 1) (m + i)).degree = n + m + i - 1 := by simp; omega
    have hdeg1 : (binPair (n + i) (m - 1)).degree = n + m + i - 1 := by simp; omega
    have hmc0 : (n - 1 + (m + i)).choose (n - 1) = n.multichoose (m + i) := by
      rw [← Nat.choose_symm (Nat.le_add_right (n - 1) (m + i)), Nat.add_sub_cancel_left,
        Nat.multichoose_eq, show n + (m + i) - 1 = n - 1 + (m + i) by omega]
    have hmc1 : (n + i + (m - 1)).choose (n + i) = m.multichoose (n + i) := by
      rw [Nat.multichoose_eq, show m + (n + i) - 1 = n + i + (m - 1) by omega]
    have hf0 : multinomialPMF (n + m + i - 1) ω (binPair (n - 1) (m + i)) * ω 0 ≠ ⊤ :=
      ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)
    have hf1 : multinomialPMF (n + m + i - 1) ω (binPair (n + i) (m - 1)) * ω 1 ≠ ⊤ :=
      ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)
    rw [ENNReal.toReal_add hf0 hf1, ENNReal.toReal_mul, ENNReal.toReal_mul,
      multinomialPMF_apply_fintype _ ω hdeg0, multinomialPMF_apply_fintype _ ω hdeg1,
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
      ENNReal.toReal_prod, ENNReal.toReal_prod, multinomial_binPair, multinomial_binPair,
      hmc0, hmc1, Fin.prod_univ_two, Fin.prod_univ_two]
    simp only [ENNReal.toReal_pow, binPair_zero, binPair_one, hω0, hω1]
    have hpow_r : r ^ (n - 1) * r = r ^ n := by rw [← pow_succ, Nat.sub_add_cancel hn]
    have hpow_s : s ^ (m - 1) * s = s ^ m := by rw [← pow_succ, Nat.sub_add_cancel hm]
    rw [pow_add s m i, pow_add r n i]
    linear_combination
      ((n.multichoose (m + i) : ℝ) * (s ^ m * s ^ i)) * hpow_r +
      ((m.multichoose (n + i) : ℝ) * (r ^ n * r ^ i)) * hpow_s
  simp_rw [hterm] at hshift
  exact hasSum_cancel_mul_left (mul_pos (pow_pos hr n) (pow_pos hs m)).ne' hshift

/-- Bivariate negative multinomial identity: for `0 < n`, `0 < m`, and `0 < r`, `0 < s` with
`r + s = 1`,
`∑' i, (n.multichoose (m + i) * s ^ i + m.multichoose (n + i) * r ^ i) = 1 / (r ^ n * s ^ m)`. -/
theorem bivariate_negative_multinomial {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hrs : r + s = 1) :
    (∑' i : ℕ, ((n.multichoose (m + i) : ℝ) * s ^ i +
      (m.multichoose (n + i) : ℝ) * r ^ i)) = 1 / (r ^ n * s ^ m) :=
  (hasSum_bivariate_negative_multinomial hn hm hr hs hrs).tsum_eq

/-- Bivariate negative hypergeometric identity: for `0 < n ≤ N` and `0 < m ≤ M`,
`∑_{j ≤ M - m} n.multichoose (m + j) * (N - n + (M - m - j)).choose (N - n) +
∑_{i ≤ N - n} m.multichoose (n + i) * (N - n - i + (M - m)).choose (M - m) =
(N + M).choose N`. -/
theorem bivariate_negative_hypergeometric {n m N M : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hN : n ≤ N) (hM : m ≤ M) :
    (∑ j ∈ Finset.range (M - m + 1),
        n.multichoose (m + j) * (N - n + (M - m - j)).choose (N - n)) +
      (∑ i ∈ Finset.range (N - n + 1),
        m.multichoose (n + i) * (N - n - i + (M - m)).choose (M - m)) =
      (N + M).choose N := by
  set υ : Fin 2 →₀ ℕ := binPair N M
  set τ : Fin 2 →₀ ℕ := binPair n m
  have hυ : τ ≤ υ := binPair_le_binPair hN hM
  have hsum1 := sum_negHypergeometric_eq_one υ τ (binPair_ne_zero_left hn m) hυ
  have hlen : υ.degree + 1 = (n + m) + ((N - n) + (M - m) + 1) := by
    rw [degree_binPair]; omega
  rw [hlen, Finset.sum_range_add] at hsum1
  have hlow : ∑ k ∈ Finset.range (n + m), negHypergeometric υ τ hυ k = 0 :=
    Finset.sum_eq_zero fun k hk ↦
      negHypergeometric_eq_zero_of_lt_degree υ τ hυ (by simpa [τ] using Finset.mem_range.mp hk)
  rw [hlow, zero_add] at hsum1
  have hreal : ∑ d ∈ Finset.range ((N - n) + (M - m) + 1),
      (negHypergeometric υ τ hυ (n + m + d)).toReal = 1 := by
    have hfin : ∀ d ∈ Finset.range ((N - n) + (M - m) + 1),
        negHypergeometric υ τ hυ (n + m + d) ≠ ⊤ := fun d _ ↦ by
      rw [← negHypergeometricPMF_apply υ τ (binPair_ne_zero_left hn m) hυ]
      exact PMF.apply_ne_top _ _
    rw [← ENNReal.toReal_sum hfin, hsum1, ENNReal.toReal_one]
  set D := (N - n) + (M - m) + 1
  have hsplit : ∀ d ∈ Finset.range D,
      (negHypergeometric υ τ hυ (n + m + d)).toReal =
        (if d ≤ M - m then
          ((n.multichoose (m + d) * (N - n + (M - m - d)).choose (N - n) : ℕ) : ℝ) /
            ((N + M).choose N : ℝ)
        else 0) +
        (if d ≤ N - n then
          ((m.multichoose (n + d) * (N - n - d + (M - m)).choose (M - m) : ℕ) : ℝ) /
            ((N + M).choose N : ℝ)
        else 0) := by
    intro d hd
    have hd_lt : d < D := Finset.mem_range.mp hd
    have hk0 : n + m + d ≠ 0 := by omega
    have hdeg_le : n + m + d - 1 ≤ υ.degree := by rw [degree_binPair]; omega
    rw [negHypergeometric_apply_pos υ τ hυ hk0 hdeg_le, support_binPair_of_pos hn hm,
      Fin.sum_univ_two, negDraws_binPair_zero hn hm d, negDraws_binPair_one hn hm d]
    set g : (Fin 2 →₀ ℕ) → Fin 2 → ℝ≥0∞ := fun φ x ↦
      hypergeometricPMF (n + m + d - 1) υ hdeg_le φ *
        (((υ - φ) x : ℝ≥0∞) / ((υ - φ).degree : ℝ≥0∞))
    have hg_fin : ∀ φ x, g φ x ≠ ⊤ := fun φ x ↦ by
      by_cases hφ : φ ≤ υ
      · by_cases h0 : (υ - φ).degree = 0
        · have hz := (Finsupp.degree_eq_zero_iff _).mp h0
          have hx0 : (υ - φ) x = 0 := by simp [hz]
          dsimp only [g]
          rw [hx0, Nat.cast_zero, ENNReal.zero_div, mul_zero]
          exact ENNReal.zero_ne_top
        · exact ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
            (ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (Nat.cast_ne_zero.mpr h0))
      · dsimp only [g]
        rw [hypergeometricPMF_apply]
        by_cases hd' : φ.degree = n + m + d - 1
        · have hmc0 : multisetChoose υ φ = 0 := by
            rw [multisetChoose_eq_prod_univ]
            obtain ⟨c, hc⟩ := not_forall.mp hφ
            rw [not_le] at hc
            exact Finset.prod_eq_zero (Finset.mem_univ c) (Nat.choose_eq_zero_of_lt hc)
          simp [hd', hmc0]
        · simp [hd']
    have hs0_fin : (∑ φ ∈ ({binPair (n - 1) (m + d)} : Finset _).filter (· ≤ υ), g φ 0) ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr fun φ _ ↦ hg_fin φ 0
    have hs1_fin : (∑ φ ∈ ({binPair (n + d) (m - 1)} : Finset _).filter (· ≤ υ), g φ 1) ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr fun φ _ ↦ hg_fin φ 1
    change ((∑ φ ∈ ({binPair (n - 1) (m + d)} : Finset _).filter (· ≤ υ), g φ 0) +
        (∑ φ ∈ ({binPair (n + d) (m - 1)} : Finset _).filter (· ≤ υ), g φ 1)).toReal = _
    rw [ENNReal.toReal_add hs0_fin hs1_fin]
    congr 1
    · by_cases hdM : d ≤ M - m
      · have hle0 : binPair (n - 1) (m + d) ≤ υ :=
          binPair_le_binPair (by omega) (by omega)
        rw [Finset.filter_singleton, ite_eq_left hle0, ite_eq_left hdM, Finset.sum_singleton]
        have hdeg0 : (binPair (n - 1) (m + d)).degree = n + m + d - 1 := by simp; omega
        dsimp only [g, υ]
        rw [ENNReal.toReal_mul, hypergeometricPMF_apply, ite_eq_left hdeg0,
          ENNReal.toReal_div, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
          ENNReal.toReal_natCast, ENNReal.toReal_natCast, multisetChoose_binPair, Nat.cast_mul,
          degree_binPair, binPair_tsub, binPair_zero, degree_binPair,
          show n + m + d - 1 = n - 1 + (m + d) by omega,
          show N - (n - 1) + (M - (m + d)) = N + M - (n - 1 + (m + d)) by omega,
          Nat.cast_mul]
        have hstep := hg_term_real_eq hn hN (by omega : m + d ≤ M)
        rwa [show M - (m + d) = M - m - d by omega] at hstep
      · have hnle0 : ¬ binPair (n - 1) (m + d) ≤ υ := fun h ↦ by
          have h1 := h 1; simp [υ] at h1; omega
        rw [Finset.filter_singleton, ite_eq_right hnle0, ite_eq_right hdM, Finset.sum_empty,
          ENNReal.toReal_zero]
    · by_cases hdN : d ≤ N - n
      · have hle1 : binPair (n + d) (m - 1) ≤ υ :=
          binPair_le_binPair (by omega) (by omega)
        rw [Finset.filter_singleton, ite_eq_left hle1, ite_eq_left hdN, Finset.sum_singleton]
        have hdeg1 : (binPair (n + d) (m - 1)).degree = n + m + d - 1 := by simp; omega
        have hsymm : (M + N).choose M = (N + M).choose N := by
          rw [add_comm M N, ← Nat.choose_symm (Nat.le_add_right N M), Nat.add_sub_cancel_left]
        dsimp only [g, υ]
        rw [ENNReal.toReal_mul, hypergeometricPMF_apply, ite_eq_left hdeg1,
          ENNReal.toReal_div, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
          ENNReal.toReal_natCast, ENNReal.toReal_natCast, multisetChoose_binPair,
          Nat.mul_comm (N.choose (n + d)), Nat.cast_mul, degree_binPair, binPair_tsub,
          binPair_one, degree_binPair,
          show (N + M).choose (n + m + d - 1) = (M + N).choose (m - 1 + (n + d)) by
            rw [add_comm N M, show n + m + d - 1 = m - 1 + (n + d) by omega],
          show N - (n + d) + (M - (m - 1)) = M + N - (m - 1 + (n + d)) by omega,
          Nat.cast_mul]
        have hstep := hg_term_real_eq hm hM (by omega : n + d ≤ N)
        rwa [hsymm, show N - (n + d) = N - n - d by omega,
          add_comm (M - m) (N - n - d)] at hstep
      · have hnle1 : ¬ binPair (n + d) (m - 1) ≤ υ := fun h ↦ by
          have h0 := h 0; simp [υ] at h0; omega
        rw [Finset.filter_singleton, ite_eq_right hnle1, ite_eq_right hdN, Finset.sum_empty,
          ENNReal.toReal_zero]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib] at hreal
  have htrunc0 : (∑ d ∈ Finset.range D,
      if d ≤ M - m then
        ((n.multichoose (m + d) * (N - n + (M - m - d)).choose (N - n) : ℕ) : ℝ) /
          ((N + M).choose N : ℝ)
      else 0) =
      (∑ j ∈ Finset.range (M - m + 1),
        (n.multichoose (m + j) * (N - n + (M - m - j)).choose (N - n) : ℝ)) /
        ((N + M).choose N : ℝ) := by
    rw [Finset.sum_div, ← Finset.sum_subset (Finset.range_mono (by omega : M - m + 1 ≤ D))]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)), Nat.cast_mul]
    · intro d _ hd_not
      rw [ite_eq_right (by rw [Finset.mem_range] at hd_not; omega)]
  have htrunc1 : (∑ d ∈ Finset.range D,
      if d ≤ N - n then
        ((m.multichoose (n + d) * (N - n - d + (M - m)).choose (M - m) : ℕ) : ℝ) /
          ((N + M).choose N : ℝ)
      else 0) =
      (∑ i ∈ Finset.range (N - n + 1),
        (m.multichoose (n + i) * (N - n - i + (M - m)).choose (M - m) : ℝ)) /
        ((N + M).choose N : ℝ) := by
    rw [Finset.sum_div, ← Finset.sum_subset (Finset.range_mono (by omega : N - n + 1 ≤ D))]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)), Nat.cast_mul]
    · intro d _ hd_not
      rw [ite_eq_right (by rw [Finset.mem_range] at hd_not; omega)]
  have hd_pos : (0 : ℝ) < ((N + M).choose N : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.le_add_right N M)
  rw [htrunc0, htrunc1, ← add_div, div_eq_iff hd_pos.ne', one_mul] at hreal
  exact_mod_cast hreal

/-- `HasSum` convergence for the bivariate negative Pólya identity in shifted-`ℕ` coordinates: for
`0 < n`, `0 < m`, `0 < N`, and `0 < M`, the combined negative Pólya series sums to `N + M`. -/
theorem hasSum_bivariate_negative_polya_nat_add {n m N M : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hN : 0 < N) (hM : 0 < M) :
    HasSum (fun k : ℕ ↦
      (n : ℝ) * (N.multichoose n : ℝ) *
        ((M.multichoose (m + k) : ℝ) / ((n + (m + k)).multichoose (N + M) : ℝ)) +
      (m : ℝ) * (M.multichoose m : ℝ) *
        ((N.multichoose (n + k) : ℝ) / ((n + k + m).multichoose (N + M) : ℝ)))
      (N + M : ℝ) := by
  set υ : Fin 2 →₀ ℕ := binPair N M
  set τ : Fin 2 →₀ ℕ := binPair n m
  have hυ0 : υ ≠ 0 := binPair_ne_zero_left hN M
  have hτ0 : τ ≠ 0 := binPair_ne_zero_left hn m
  have hsupp : τ.support ⊆ υ.support := by
    rw [support_binPair_of_pos hn hm, support_binPair_of_pos hN hM]
  have htsum1 := sum_negPolya_eq_one υ τ hυ0 hτ0 hsupp
  have hshift : HasSum (fun k : ℕ ↦ (negPolya υ τ hυ0 (n + m + k)).toReal) 1 :=
    hasSum_shift_of_zero_below
      (fun k hk ↦ by
        rw [negPolya_eq_zero_of_lt_degree υ τ hυ0 (by simpa [τ] using hk), ENNReal.toReal_zero])
      (hasSum_toReal_of_tsum_eq_one htsum1)
  have hterm : ∀ k : ℕ, (negPolya υ τ hυ0 (n + m + k)).toReal =
      (1 / ((N + M : ℕ) : ℝ)) *
        ((n : ℝ) * (N.multichoose n : ℝ) *
          ((M.multichoose (m + k) : ℝ) / ((n + (m + k)).multichoose (N + M) : ℝ)) +
        (m : ℝ) * (M.multichoose m : ℝ) *
          ((N.multichoose (n + k) : ℝ) / ((n + k + m).multichoose (N + M) : ℝ))) := fun k ↦ by
    have hk_eq : n + m + k = (n + m + k - 1) + 1 := by omega
    rw [hk_eq, negPolya_succ, support_binPair_of_pos hn hm, Fin.sum_univ_two,
      ← hk_eq, negDraws_binPair_zero hn hm k, negDraws_binPair_one hn hm k,
      Finset.sum_singleton, Finset.sum_singleton]
    have hmem0 : binPair (n - 1) (m + k) ∈ drawsSupp υ.support (n + m + k - 1) := by
      rw [mem_drawsSupp_iff, support_binPair_of_pos hN hM]
      exact ⟨Finset.subset_univ _, by simp; omega⟩
    have hmem1 : binPair (n + k) (m - 1) ∈ drawsSupp υ.support (n + m + k - 1) := by
      rw [mem_drawsSupp_iff, support_binPair_of_pos hN hM]
      exact ⟨Finset.subset_univ _, by simp; omega⟩
    have hf0 : polyaPMF (n + m + k - 1) υ hυ0 (binPair (n - 1) (m + k)) *
        flrnPMF (υ + binPair (n - 1) (m + k)) (add_ne_zero_of_left_ne_zero hυ0 _) 0 ≠ ⊤ :=
      ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)
    have hf1 : polyaPMF (n + m + k - 1) υ hυ0 (binPair (n + k) (m - 1)) *
        flrnPMF (υ + binPair (n + k) (m - 1)) (add_ne_zero_of_left_ne_zero hυ0 _) 1 ≠ ⊤ :=
      ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)
    rw [ENNReal.toReal_add hf0 hf1, ENNReal.toReal_mul, ENNReal.toReal_mul,
      polyaPMF_apply_of_mem_drawsSupp hmem0, polyaPMF_apply_of_mem_drawsSupp hmem1,
      flrnPMF_apply, flrnPMF_apply,
      ENNReal.toReal_div, ENNReal.toReal_div, ENNReal.toReal_div, ENNReal.toReal_div]
    dsimp only [υ]
    rw [multisetMultichoose_binPair hN hM, multisetMultichoose_binPair hN hM,
      degree_binPair, binPair_add, binPair_add, binPair_zero, binPair_one,
      degree_binPair, degree_binPair]
    simp only [ENNReal.toReal_natCast]
    have ht0 := polya_term_real_eq hn hN hM (k := m + k)
    have ht1 := polya_term_real_eq hm hM hN (k := n + k)
    rw [show n - 1 + (m + k) = n + m + k - 1 by omega,
      show N + M + (n + m + k - 1) = N + (n - 1) + (M + (m + k)) by omega] at ht0
    rw [Nat.mul_comm (M.multichoose (m - 1)), add_comm M N,
      show m - 1 + (n + k) = n + m + k - 1 by omega,
      show N + M + (n + m + k - 1) = N + (n + k) + (M + (m - 1)) by omega,
      add_comm m (n + k)] at ht1
    rw [Nat.cast_add N M, ht0, ht1]
    have hcomm : ((M : ℝ) + (N : ℝ)) = ((N : ℝ) + (M : ℝ)) := add_comm _ _
    rw [hcomm, mul_add]
  simp_rw [hterm, Nat.cast_add] at hshift
  have hNM_pos : (0 : ℝ) < (N + M : ℝ) := by positivity
  exact hasSum_cancel_inv_left hNM_pos.ne' hshift

private def natGeEquiv (m : ℕ) : ℕ ≃ {j : ℕ // m ≤ j} where
  toFun k := ⟨m + k, Nat.le_add_right m k⟩
  invFun j := j.1 - m
  left_inv k := Nat.add_sub_cancel_left m k
  right_inv j := Subtype.ext (Nat.add_sub_of_le j.2)

/-- Summability of the tail series `∑_{j ≥ m} M.multichoose j / (n + j).multichoose (N + M)` for
`0 < n`, `0 < m`, `0 < N`, and `0 < M`. -/
theorem summable_bivariate_negative_polya_left {n m N M : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hN : 0 < N) (hM : 0 < M) :
    Summable (fun j : {j : ℕ // m ≤ j} ↦
      (M.multichoose j.1 : ℝ) / ((n + j.1).multichoose (N + M) : ℝ)) := by
  rw [← (natGeEquiv m).summable_iff]
  have hsum := (hasSum_bivariate_negative_polya_nat_add hn hm hN hM).summable
  have hScaled : Summable (fun k : ℕ ↦ ((n : ℝ) * (N.multichoose n : ℝ)) *
      ((M.multichoose (m + k) : ℝ) / ((n + (m + k)).multichoose (N + M) : ℝ))) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun _ ↦ le_add_of_nonneg_right (by positivity)) hsum
  have hc : (n : ℝ) * (N.multichoose n : ℝ) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne')
      (Nat.cast_ne_zero.mpr (by simpa using (multichoose_add_pos hN 0 n).ne'))
  exact summable_cancel_mul_left hc hScaled

/-- Summability of the tail series `∑_{i ≥ n} N.multichoose i / (i + m).multichoose (N + M)` for
`0 < n`, `0 < m`, `0 < N`, and `0 < M`. -/
theorem summable_bivariate_negative_polya_right {n m N M : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hN : 0 < N) (hM : 0 < M) :
    Summable (fun i : {i : ℕ // n ≤ i} ↦
      (N.multichoose i.1 : ℝ) / ((i.1 + m).multichoose (N + M) : ℝ)) := by
  have h := summable_bivariate_negative_polya_left hm hn hM hN
  refine h.congr fun i ↦ ?_
  rw [add_comm M N, add_comm m i.1]

/-- Shifted-`ℕ` `tsum` form of the bivariate negative Pólya identity for `0 < n`, `0 < m`,
`0 < N`, and `0 < M`. -/
theorem bivariate_negative_polya_nat_add {n m N M : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hN : 0 < N) (hM : 0 < M) :
    (n : ℝ) * (N.multichoose n : ℝ) *
        (∑' j : ℕ, (M.multichoose (m + j) : ℝ) / ((n + (m + j)).multichoose (N + M) : ℝ)) +
      (m : ℝ) * (M.multichoose m : ℝ) *
        (∑' i : ℕ, (N.multichoose (n + i) : ℝ) / ((n + i + m).multichoose (N + M) : ℝ)) =
      (N + M : ℝ) := by
  have hsL : Summable (fun j : ℕ ↦
      (M.multichoose (m + j) : ℝ) / ((n + (m + j)).multichoose (N + M) : ℝ)) :=
    (natGeEquiv m).summable_iff.mpr (summable_bivariate_negative_polya_left hn hm hN hM)
  have hsR : Summable (fun i : ℕ ↦
      (N.multichoose (n + i) : ℝ) / ((n + i + m).multichoose (N + M) : ℝ)) :=
    (natGeEquiv n).summable_iff.mpr (summable_bivariate_negative_polya_right hn hm hN hM)
  have htsum := (hasSum_bivariate_negative_polya_nat_add hn hm hN hM).tsum_eq
  rw [Summable.tsum_add (hsL.mul_left ((n : ℝ) * (N.multichoose n : ℝ)))
    (hsR.mul_left ((m : ℝ) * (M.multichoose m : ℝ))),
    tsum_mul_left, tsum_mul_left] at htsum
  exact htsum

/-- Bivariate negative Pólya identity: for `0 < n`, `0 < m`, `0 < N`, and `0 < M`,
`n * N.multichoose n * ∑_{j ≥ m} M.multichoose j / (n + j).multichoose (N + M) +
m * M.multichoose m * ∑_{i ≥ n} N.multichoose i / (i + m).multichoose (N + M) = N + M`. -/
theorem bivariate_negative_polya {n m N M : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hN : 0 < N) (hM : 0 < M) :
    (n : ℝ) * (N.multichoose n : ℝ) *
        (∑' j : {j : ℕ // m ≤ j},
          (M.multichoose j.1 : ℝ) / ((n + j.1).multichoose (N + M) : ℝ)) +
      (m : ℝ) * (M.multichoose m : ℝ) *
        (∑' i : {i : ℕ // n ≤ i},
          (N.multichoose i.1 : ℝ) / ((i.1 + m).multichoose (N + M) : ℝ)) =
      (N + M : ℝ) := by
  have hL : (∑' j : {j : ℕ // m ≤ j},
        (M.multichoose j.1 : ℝ) / ((n + j.1).multichoose (N + M) : ℝ)) =
      ∑' j : ℕ, (M.multichoose (m + j) : ℝ) / ((n + (m + j)).multichoose (N + M) : ℝ) :=
    ((natGeEquiv m).tsum_eq _).symm
  have hR : (∑' i : {i : ℕ // n ≤ i},
        (N.multichoose i.1 : ℝ) / ((i.1 + m).multichoose (N + M) : ℝ)) =
      ∑' i : ℕ, (N.multichoose (n + i) : ℝ) / ((n + i + m).multichoose (N + M) : ℝ) :=
    ((natGeEquiv n).tsum_eq _).symm
  rw [hL, hR]
  exact bivariate_negative_polya_nat_add hn hm hN hM

end BivariateNegative

section BivariateBenchmarks

/-- Non-vacuity and sanity benchmarks instantiating all six bivariate first-full and negative
identities on concrete non-degenerate two-tube configurations (`n = 2, m = 3`, `r = 1/3, s = 2/3`,
`N = 4, M = 5`). -/
theorem bivariate_corollaries_benchmarks :
    ((1 / 3 : ℝ) ^ 2 *
        (∑ j ∈ Finset.range 3, ((2 : ℕ).multichoose j : ℝ) * (2 / 3 : ℝ) ^ j) +
      (2 / 3 : ℝ) ^ 3 *
        (∑ i ∈ Finset.range 2, ((3 : ℕ).multichoose i : ℝ) * (1 / 3 : ℝ) ^ i) = 1) ∧
    ((∑ j ∈ Finset.range 3, (2 : ℕ).multichoose j * (4 - 2 + (5 - j)).choose (4 - 2)) +
      (∑ i ∈ Finset.range 2, (3 : ℕ).multichoose i * (4 - i + (5 - 3)).choose (5 - 3)) =
      (4 + 5).choose 4) ∧
    ((2 : ℝ) * ((4 : ℕ).multichoose 2 : ℝ) *
        (∑ j ∈ Finset.range 3,
          ((5 : ℕ).multichoose j : ℝ) / (((2 + j).multichoose (4 + 5) : ℕ) : ℝ)) +
      (3 : ℝ) * ((5 : ℕ).multichoose 3 : ℝ) *
        (∑ i ∈ Finset.range 2,
          ((4 : ℕ).multichoose i : ℝ) / (((i + 3).multichoose (4 + 5) : ℕ) : ℝ)) = 9) ∧
    ((∑' i : ℕ, (((2 : ℕ).multichoose (3 + i) : ℝ) * (2 / 3 : ℝ) ^ i +
        ((3 : ℕ).multichoose (2 + i) : ℝ) * (1 / 3 : ℝ) ^ i)) =
      1 / ((1 / 3 : ℝ) ^ 2 * (2 / 3 : ℝ) ^ 3)) ∧
    ((∑ j ∈ Finset.range (5 - 3 + 1),
        (2 : ℕ).multichoose (3 + j) * (4 - 2 + (5 - 3 - j)).choose (4 - 2)) +
      (∑ i ∈ Finset.range (4 - 2 + 1),
        (3 : ℕ).multichoose (2 + i) * (4 - 2 - i + (5 - 3)).choose (5 - 3)) =
      (4 + 5).choose 4) ∧
    ((2 : ℝ) * ((4 : ℕ).multichoose 2 : ℝ) *
        (∑' j : {j : ℕ // 3 ≤ j},
          ((5 : ℕ).multichoose j.1 : ℝ) / (((2 + j.1).multichoose (4 + 5) : ℕ) : ℝ)) +
      (3 : ℝ) * ((5 : ℕ).multichoose 3 : ℝ) *
        (∑' i : {i : ℕ // 2 ≤ i},
          ((4 : ℕ).multichoose i.1 : ℝ) / (((i.1 + 3).multichoose (4 + 5) : ℕ) : ℝ)) = 9) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact bivariate_firstFull_multinomial (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num)
  · exact bivariate_firstFull_hypergeometric (by decide) (by decide) (by decide) (by decide)
  · exact (bivariate_firstFull_polya (n := 2) (m := 3) (N := 4) (M := 5)
      (by decide) (by decide) (by decide) (by decide)).trans (by norm_num)
  · exact bivariate_negative_multinomial (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num)
  · exact bivariate_negative_hypergeometric (by decide) (by decide) (by decide) (by decide)
  · exact (bivariate_negative_polya (n := 2) (m := 3) (N := 4) (M := 5)
      (by decide) (by decide) (by decide) (by decide)).trans (by norm_num)

end BivariateBenchmarks

end

end Papers.arxiv_2110_02155
