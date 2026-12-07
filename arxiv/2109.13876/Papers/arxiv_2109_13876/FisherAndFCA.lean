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

public import PaperLib.Order.CompleteLattice.FormalConcept
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Order.Concept
public import Papers.arxiv_2109_13876.ClosedFormCdf

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Fisher's Exact Test Equivalence, Formal Concept Analysis, and Printed Formula Errata

This module formalizes Section 5 (equivalence with Fisher's exact test for `k = 2`), Appendix A
(Formal Concept Analysis maximal bicluster correspondence, Galois connection, concept closure
invariance, and concept lattice structure), Section 3.4 (brute-force finite configuration
verification), and the compiled-source discrepancy counterexamples for
Mathews, Crowe, Vanguri, Callahan, Hollmann, and Nadeem,
*An exact test for significance of clusters in binary data* (`arXiv:2109.13876`).

## Main declarations

- **Section 5 (Fisher's exact test for two features)**:
  - `ContingencyTableTwoByTwo`, `ContingencyTableTwoByTwo.ofIncidence`,
    `ContingencyTableTwoByTwo.ofMatrix`: `2 × 2` integer contingency tables and canonical
    constructions from incidence statistics and `n × 2` binary matrices, with marginal conservation
    lemmas (`rowSum1_ofIncidence`, `rowSum2_ofIncidence`, `colSum1_ofIncidence`,
    `colSum2_ofIncidence`, `total_ofIncidence`).
  - `fisherExactPMFRat`, `fisherExactPMF`, `fisherExactPMFRat_eq_ofIncidence`: rational and real
    hypergeometric PMF of Fisher's exact test.
  - `twoFeatures_count_eq_fisher`, `incidencePMFRat_twoFeatures_eq_fisher`,
    `incidencePMF_twoFeatures_eq_fisher`, `cdf_twoFeatures_eq_fisher_tail`: exact agreement of the
    `k = 2` coincidence test counts, PMF, and upper-tail CDF with Fisher's exact test.
- **Appendix A (Formal Concept Analysis bicluster identification)**:
  - `matrixRel`, `IsMaximalBicluster`: binary formal context relation `(s, f) ↦ Mbar s f = true`
    and maximal all-ones bicluster predicate.
  - `coe_signatureSamples_eq_lowerPolar`, `isMaximalBicluster_iff_concept`, `signatureConcept`:
    identification of signature sample sets with lower polars, maximal biclusters with formal
    concepts `(S, F)`, and signatures with generated formal concepts.
  - `signatureSamples_intentClosure_eq`, `incidence_intentClosure_eq`,
    `extentClosure_signatureSamples_eq`, `isMaximalBicluster_iff_intentClosure`: invariance of
    displaying samples and incidence under intent closure, extent closure stability, and closure
    characterization of maximal biclusters.
  - `matrixConceptOrderIsoCompleteIrred`, `exampleMaximalBicluster4x3`: order isomorphism of the
    concept lattice of `Mbar` with the reduced context of completely join- and meet-irreducible
    concepts, and concrete instantiation on `exampleMatrix4x3`.
- **Section 3.4 & Printed-Formula Errata Counterexamples**:
  - `printedEmptyInterFormula`, `printedIntersectionCountFormula`, `printedIncidencePMFRat`,
    `printedCdfNumerator`: exact formalizations of the printed `arXiv:2109.13876v2` formulas with
    upper product index `j = m`.
  - `erratum_theorem1_counterexample`, `erratum_theorem2_counterexample`,
    `erratum_corollary3_counterexample`, `erratum_theorem6_counterexample`: explicit compiling
    counterexamples on valid binary matrix configurations, together with brute-force finite
    enumeration checks.

## Source correspondence

- **Section 5**: `ContingencyTableTwoByTwo`, `fisherExactPMFRat`, `fisherExactPMF`,
  `twoFeatures_count_eq_fisher`, `incidencePMFRat_twoFeatures_eq_fisher`,
  `incidencePMF_twoFeatures_eq_fisher`, `cdf_twoFeatures_eq_fisher_tail`.
- **Appendix A**: `matrixRel`, `IsMaximalBicluster`,
  `coe_signatureSamples_eq_lowerPolar`, `isMaximalBicluster_iff_concept`, `signatureConcept`,
  `signatureSamples_intentClosure_eq`, `incidence_intentClosure_eq`,
  `extentClosure_signatureSamples_eq`, `isMaximalBicluster_iff_intentClosure`,
  `matrixConceptOrderIsoCompleteIrred`, `exampleMaximalBicluster4x3`.
- **Section 3.4**: brute-force finite enumeration checks against `configsWithIncidence`,
  `incidencePMFRat`, and `cdfRat`.

## Formalization Notes

- In `arXiv:2109.13876v2`, Section 2.3 prints the inner product upper index in Theorem 1,
  Theorem 2, Corollary 3, and Theorem 6 as `j = m` instead of `j = k`. For `m > k` the printed
  product exceeds the `k`-element feature index domain (modeled via `Fin (min m k)` below), and
  even when `m ≤ k` (for `m < k`) it omits the remaining `k - m` feature factors, yielding false
  counts and invalid probabilities (`-1 / 9 < 0` and `17 / 16 > 1`). In addition, Section 2.3
  writes `f(t) = g(1, t)` instead of `g(1, t) = f(t)^n`
  (`erratum_bivariate_specialization_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2109_13876

open scoped BigOperators

/-! ### Section 5: Equivalence with Fisher's Exact Test for `k = 2` -/

/-- A `2 × 2` integer contingency table with non-negative entries `a11`, `a10`, `a01`, `a00`. -/
@[ext]
structure ContingencyTableTwoByTwo where
  /-- Count of samples positive for both features. -/
  a11 : ℕ
  /-- Count of samples positive for feature 1 and negative for feature 2. -/
  a10 : ℕ
  /-- Count of samples negative for feature 1 and positive for feature 2. -/
  a01 : ℕ
  /-- Count of samples negative for both features. -/
  a00 : ℕ
  deriving DecidableEq

/-- First row marginal sum `a11 + a10` of a `2 × 2` contingency table. -/
def ContingencyTableTwoByTwo.rowSum1 (T : ContingencyTableTwoByTwo) : ℕ :=
  T.a11 + T.a10

/-- Second row marginal sum `a01 + a00` of a `2 × 2` contingency table. -/
def ContingencyTableTwoByTwo.rowSum2 (T : ContingencyTableTwoByTwo) : ℕ :=
  T.a01 + T.a00

/-- First column marginal sum `a11 + a01` of a `2 × 2` contingency table. -/
def ContingencyTableTwoByTwo.colSum1 (T : ContingencyTableTwoByTwo) : ℕ :=
  T.a11 + T.a01

/-- Second column marginal sum `a10 + a00` of a `2 × 2` contingency table. -/
def ContingencyTableTwoByTwo.colSum2 (T : ContingencyTableTwoByTwo) : ℕ :=
  T.a10 + T.a00

/-- Grand total `a11 + a10 + a01 + a00` of a `2 × 2` contingency table. -/
def ContingencyTableTwoByTwo.total (T : ContingencyTableTwoByTwo) : ℕ :=
  T.a11 + T.a10 + T.a01 + T.a00

theorem ContingencyTableTwoByTwo.rowSum1_def (T : ContingencyTableTwoByTwo) :
    T.rowSum1 = T.a11 + T.a10 :=
  rfl

theorem ContingencyTableTwoByTwo.rowSum2_def (T : ContingencyTableTwoByTwo) :
    T.rowSum2 = T.a01 + T.a00 :=
  rfl

theorem ContingencyTableTwoByTwo.colSum1_def (T : ContingencyTableTwoByTwo) :
    T.colSum1 = T.a11 + T.a01 :=
  rfl

theorem ContingencyTableTwoByTwo.colSum2_def (T : ContingencyTableTwoByTwo) :
    T.colSum2 = T.a10 + T.a00 :=
  rfl

theorem ContingencyTableTwoByTwo.total_def (T : ContingencyTableTwoByTwo) :
    T.total = T.a11 + T.a10 + T.a01 + T.a00 :=
  rfl

/-- Construct the `2 × 2` contingency table induced by sample size `n`, two feature frequencies
`v1` and `v2`, and joint incidence `i`. -/
def ContingencyTableTwoByTwo.ofIncidence (n v1 v2 i : ℕ) : ContingencyTableTwoByTwo where
  a11 := i
  a10 := v1 - i
  a01 := v2 - i
  a00 := n - (v1 + v2 - i)

@[simp]
theorem ContingencyTableTwoByTwo.ofIncidence_a11 (n v1 v2 i : ℕ) :
    (ContingencyTableTwoByTwo.ofIncidence n v1 v2 i).a11 = i :=
  rfl

@[simp]
theorem ContingencyTableTwoByTwo.ofIncidence_a10 (n v1 v2 i : ℕ) :
    (ContingencyTableTwoByTwo.ofIncidence n v1 v2 i).a10 = v1 - i :=
  rfl

@[simp]
theorem ContingencyTableTwoByTwo.ofIncidence_a01 (n v1 v2 i : ℕ) :
    (ContingencyTableTwoByTwo.ofIncidence n v1 v2 i).a01 = v2 - i :=
  rfl

@[simp]
theorem ContingencyTableTwoByTwo.ofIncidence_a00 (n v1 v2 i : ℕ) :
    (ContingencyTableTwoByTwo.ofIncidence n v1 v2 i).a00 = n - (v1 + v2 - i) :=
  rfl

@[simp]
theorem ContingencyTableTwoByTwo.rowSum1_ofIncidence {n v1 v2 i : ℕ} (hi1 : i ≤ v1) :
    (ContingencyTableTwoByTwo.ofIncidence n v1 v2 i).rowSum1 = v1 := by
  rw [ContingencyTableTwoByTwo.rowSum1_def, ContingencyTableTwoByTwo.ofIncidence_a11,
    ContingencyTableTwoByTwo.ofIncidence_a10]
  omega

@[simp]
theorem ContingencyTableTwoByTwo.rowSum2_ofIncidence {n v1 v2 i : ℕ} (hi2 : i ≤ v2)
    (hsum : v1 + v2 - i ≤ n) :
    (ContingencyTableTwoByTwo.ofIncidence n v1 v2 i).rowSum2 = n - v1 := by
  rw [ContingencyTableTwoByTwo.rowSum2_def, ContingencyTableTwoByTwo.ofIncidence_a01,
    ContingencyTableTwoByTwo.ofIncidence_a00]
  omega

@[simp]
theorem ContingencyTableTwoByTwo.colSum1_ofIncidence {n v1 v2 i : ℕ} (hi2 : i ≤ v2) :
    (ContingencyTableTwoByTwo.ofIncidence n v1 v2 i).colSum1 = v2 := by
  rw [ContingencyTableTwoByTwo.colSum1_def, ContingencyTableTwoByTwo.ofIncidence_a11,
    ContingencyTableTwoByTwo.ofIncidence_a01]
  omega

@[simp]
theorem ContingencyTableTwoByTwo.colSum2_ofIncidence {n v1 v2 i : ℕ} (hi1 : i ≤ v1)
    (hsum : v1 + v2 - i ≤ n) :
    (ContingencyTableTwoByTwo.ofIncidence n v1 v2 i).colSum2 = n - v2 := by
  rw [ContingencyTableTwoByTwo.colSum2_def, ContingencyTableTwoByTwo.ofIncidence_a10,
    ContingencyTableTwoByTwo.ofIncidence_a00]
  omega

@[simp]
theorem ContingencyTableTwoByTwo.total_ofIncidence {n v1 v2 i : ℕ} (hi1 : i ≤ v1)
    (hi2 : i ≤ v2) (hsum : v1 + v2 - i ≤ n) :
    (ContingencyTableTwoByTwo.ofIncidence n v1 v2 i).total = n := by
  rw [ContingencyTableTwoByTwo.total_def, ContingencyTableTwoByTwo.ofIncidence_a11,
    ContingencyTableTwoByTwo.ofIncidence_a10, ContingencyTableTwoByTwo.ofIncidence_a01,
    ContingencyTableTwoByTwo.ofIncidence_a00]
  omega

/-- Construct the `2 × 2` contingency table directly from an `n × 2` binary matrix `M`. -/
def ContingencyTableTwoByTwo.ofMatrix {n : ℕ} (M : Matrix (Fin n) (Fin 2) Bool) :
    ContingencyTableTwoByTwo where
  a11 := (Finset.univ.filter fun s ↦ M s 0 = true ∧ M s 1 = true).card
  a10 := (Finset.univ.filter fun s ↦ M s 0 = true ∧ M s 1 = false).card
  a01 := (Finset.univ.filter fun s ↦ M s 0 = false ∧ M s 1 = true).card
  a00 := (Finset.univ.filter fun s ↦ M s 0 = false ∧ M s 1 = false).card

private lemma card_filter_and_true_add_false {n : ℕ} (p q : Fin n → Bool) :
    (Finset.univ.filter fun s ↦ p s = true ∧ q s = true).card +
      (Finset.univ.filter fun s ↦ p s = true ∧ q s = false).card =
      (Finset.univ.filter fun s ↦ p s = true).card := by
  have hdisj : Disjoint (Finset.univ.filter fun s ↦ p s = true ∧ q s = true)
      (Finset.univ.filter fun s ↦ p s = true ∧ q s = false) := by
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs1 hs2
    rw [hs1.2] at hs2
    exact Bool.false_ne_true hs2.2.symm
  have hunion : (Finset.univ.filter fun s ↦ p s = true ∧ q s = true) ∪
      (Finset.univ.filter fun s ↦ p s = true ∧ q s = false) =
      Finset.univ.filter fun s ↦ p s = true := by
    ext s
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases q s <;> simp
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

private lemma card_filter_true_add_false {n : ℕ} (p : Fin n → Bool) :
    (Finset.univ.filter fun s ↦ p s = true).card +
      (Finset.univ.filter fun s ↦ p s = false).card = n := by
  have hdisj : Disjoint (Finset.univ.filter fun s ↦ p s = true)
      (Finset.univ.filter fun s ↦ p s = false) := by
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs1 hs2
    rw [hs1] at hs2
    exact Bool.false_ne_true hs2.symm
  have hunion : (Finset.univ.filter fun s ↦ p s = true) ∪
      (Finset.univ.filter fun s ↦ p s = false) = Finset.univ := by
    ext s
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    cases p s <;> simp
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]

private lemma ofMatrix_a11_eq {n : ℕ} (M : Matrix (Fin n) (Fin 2) Bool) :
    (ContingencyTableTwoByTwo.ofMatrix M).a11 = incidenceStat M := by
  rw [incidenceStat_def]
  change (Finset.univ.filter fun s ↦ M s 0 = true ∧ M s 1 = true).card =
    (displayingSamples M).card
  congr 1
  ext s
  simp [Fin.forall_fin_two]

private lemma ofMatrix_row1_eq {n : ℕ} (M : Matrix (Fin n) (Fin 2) Bool) :
    (ContingencyTableTwoByTwo.ofMatrix M).a11 + (ContingencyTableTwoByTwo.ofMatrix M).a10 =
      colSums M 0 := by
  rw [colSums_apply]
  exact card_filter_and_true_add_false (fun s ↦ M s 0) (fun s ↦ M s 1)

private lemma ofMatrix_col1_eq {n : ℕ} (M : Matrix (Fin n) (Fin 2) Bool) :
    (ContingencyTableTwoByTwo.ofMatrix M).a11 + (ContingencyTableTwoByTwo.ofMatrix M).a01 =
      colSums M 1 := by
  rw [colSums_apply]
  have hswap1 : (Finset.univ.filter fun s ↦ M s 0 = true ∧ M s 1 = true) =
      Finset.univ.filter fun s ↦ M s 1 = true ∧ M s 0 = true := by
    ext s; simp [and_comm]
  have hswap2 : (Finset.univ.filter fun s ↦ M s 0 = false ∧ M s 1 = true) =
      Finset.univ.filter fun s ↦ M s 1 = true ∧ M s 0 = false := by
    ext s; simp [and_comm]
  change (Finset.univ.filter fun s ↦ M s 0 = true ∧ M s 1 = true).card +
      (Finset.univ.filter fun s ↦ M s 0 = false ∧ M s 1 = true).card =
    (Finset.univ.filter fun s ↦ M s 1 = true).card
  rw [hswap1, hswap2]
  exact card_filter_and_true_add_false (fun s ↦ M s 1) (fun s ↦ M s 0)

private lemma card_filter_false_and_true_add_false {n : ℕ} (p q : Fin n → Bool) :
    (Finset.univ.filter fun s ↦ p s = false ∧ q s = true).card +
      (Finset.univ.filter fun s ↦ p s = false ∧ q s = false).card =
      (Finset.univ.filter fun s ↦ p s = false).card := by
  have h := card_filter_and_true_add_false (fun s ↦ decide (p s = false)) q
  simpa only [decide_eq_true_eq] using h

private lemma ofMatrix_total_eq {n : ℕ} (M : Matrix (Fin n) (Fin 2) Bool) :
    (ContingencyTableTwoByTwo.ofMatrix M).total = n := by
  rw [ContingencyTableTwoByTwo.total_def]
  have hrow1 : (ContingencyTableTwoByTwo.ofMatrix M).a11 +
      (ContingencyTableTwoByTwo.ofMatrix M).a10 =
      (Finset.univ.filter fun s ↦ M s 0 = true).card :=
    card_filter_and_true_add_false (fun s ↦ M s 0) (fun s ↦ M s 1)
  have hrow2 : (ContingencyTableTwoByTwo.ofMatrix M).a01 +
      (ContingencyTableTwoByTwo.ofMatrix M).a00 =
      (Finset.univ.filter fun s ↦ M s 0 = false).card :=
    card_filter_false_and_true_add_false (fun s ↦ M s 0) (fun s ↦ M s 1)
  have htot := card_filter_true_add_false (fun s ↦ M s 0)
  omega

theorem colSums_add_sub_incidenceStat_le {n : ℕ} (M : Matrix (Fin n) (Fin 2) Bool) :
    colSums M 0 + colSums M 1 - incidenceStat M ≤ n := by
  have h1 := ofMatrix_a11_eq M
  have h2 := ofMatrix_row1_eq M
  have h3 := ofMatrix_col1_eq M
  have h4 := ofMatrix_total_eq M
  rw [ContingencyTableTwoByTwo.total_def] at h4
  omega

theorem ContingencyTableTwoByTwo.ofMatrix_eq_ofIncidence {n : ℕ}
    (M : Matrix (Fin n) (Fin 2) Bool) :
    ContingencyTableTwoByTwo.ofMatrix M =
      ContingencyTableTwoByTwo.ofIncidence n (colSums M 0) (colSums M 1) (incidenceStat M) := by
  have h1 := ofMatrix_a11_eq M
  have h2 := ofMatrix_row1_eq M
  have h3 := ofMatrix_col1_eq M
  have h4 := ofMatrix_total_eq M
  rw [ContingencyTableTwoByTwo.total_def] at h4
  ext
  · exact h1
  · rw [ContingencyTableTwoByTwo.ofIncidence_a10]; omega
  · rw [ContingencyTableTwoByTwo.ofIncidence_a01]; omega
  · rw [ContingencyTableTwoByTwo.ofIncidence_a00]; omega

/-- Rational hypergeometric probability mass function of Fisher's exact test for a `2 × 2`
contingency table with sample size `n`, feature frequencies `v1` and `v2`, and joint count `i`.
-/
def fisherExactPMFRat (n v1 v2 i : ℕ) : ℚ :=
  if i ≤ v1 ∧ i ≤ v2 then
    ((v1.choose i : ℚ) * ((n - v1).choose (v2 - i) : ℚ)) / (n.choose v2 : ℚ)
  else 0

theorem fisherExactPMFRat_def (n v1 v2 i : ℕ) :
    fisherExactPMFRat n v1 v2 i =
      if i ≤ v1 ∧ i ≤ v2 then
        ((v1.choose i : ℚ) * ((n - v1).choose (v2 - i) : ℚ)) / (n.choose v2 : ℚ)
      else 0 :=
  rfl

/-- Real-valued probability mass function of Fisher's exact test for `k = 2`. -/
def fisherExactPMF (n v1 v2 i : ℕ) : ℝ :=
  (fisherExactPMFRat n v1 v2 i : ℝ)

theorem fisherExactPMF_def (n v1 v2 i : ℕ) :
    fisherExactPMF n v1 v2 i = (fisherExactPMFRat n v1 v2 i : ℝ) :=
  rfl

/-- Express `fisherExactPMFRat` directly in terms of the row, column, and grand totals of the
induced `2 × 2` contingency table `ContingencyTableTwoByTwo.ofIncidence`. -/
theorem fisherExactPMFRat_eq_ofIncidence (n v1 v2 i : ℕ) (hi1 : i ≤ v1) (hi2 : i ≤ v2)
    (hsum : v1 + v2 - i ≤ n) :
    let T := ContingencyTableTwoByTwo.ofIncidence n v1 v2 i
    fisherExactPMFRat n v1 v2 i =
      ((T.rowSum1.choose T.a11 : ℚ) * (T.rowSum2.choose T.a01 : ℚ)) /
        (T.total.choose T.colSum1 : ℚ) := by
  intro T
  rw [fisherExactPMFRat_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hi1, hi2⟩ h]
  rw [ContingencyTableTwoByTwo.rowSum1_ofIncidence hi1,
    ContingencyTableTwoByTwo.rowSum2_ofIncidence hi2 hsum,
    ContingencyTableTwoByTwo.colSum1_ofIncidence hi2,
    ContingencyTableTwoByTwo.total_ofIncidence hi1 hi2 hsum]
  rfl

private lemma alternating_sum_choose_mul_choose (a r b : ℕ) (hb : b ≤ a + r) :
    ∑ m ∈ Finset.Iic (a + r),
      (-1 : ℤ) ^ (a + r + m) * (r.choose (a + r - m) : ℤ) * (m.choose b : ℤ) =
    (a.choose (a + r - b) : ℤ) := by
  have hrev :
      (∑ m ∈ Finset.Iic (a + r),
        (-1 : ℤ) ^ (a + r + m) * (r.choose (a + r - m) : ℤ) * (m.choose b : ℤ)) =
      ∑ k ∈ Finset.Iic (a + r),
        (-1 : ℤ) ^ k * (r.choose k : ℤ) * ((a + r - k).choose b : ℤ) := by
    refine Finset.sum_bij (fun k _ ↦ a + r - k) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_Iic] at hk ⊢
      omega
    · intro k₁ hk₁ k₂ hk₂ h
      rw [Finset.mem_Iic] at hk₁ hk₂
      omega
    · intro m hm
      rw [Finset.mem_Iic] at hm
      exact ⟨a + r - m, Finset.mem_Iic.mpr (by omega), by omega⟩
    · intro k hk
      rw [Finset.mem_Iic] at hk
      have hksub : a + r - (a + r - k) = k := by omega
      have hpow : a + r + k = (a + r - k) + 2 * k := by omega
      rw [hksub, hpow, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
  have htrunc :
      (∑ k ∈ Finset.Iic (a + r),
        (-1 : ℤ) ^ k * (r.choose k : ℤ) * ((a + r - k).choose b : ℤ)) =
      ∑ k ∈ Finset.Iic r,
        (-1 : ℤ) ^ k * (r.choose k : ℤ) * ((a + r - k).choose b : ℤ) := by
    symm
    refine Finset.sum_subset_zero_on_sdiff (Finset.Iic_subset_Iic.mpr (Nat.le_add_left r a)) ?_
      fun _ _ ↦ rfl
    intro k hk
    rw [Finset.mem_sdiff, Finset.mem_Iic, Finset.mem_Iic] at hk
    have hch : r.choose k = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [hch]
  rw [hrev, htrunc]
  have hvand :
      (∑ k ∈ Finset.Iic r,
        (-1 : ℤ) ^ k * (r.choose k : ℤ) * ((a + r - k).choose b : ℤ)) =
      ∑ k ∈ Finset.Iic r, ∑ uw ∈ Finset.antidiagonal b,
        (-1 : ℤ) ^ k * (r.choose k : ℤ) *
          ((a.choose uw.1 : ℤ) * ((r - k).choose uw.2 : ℤ)) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Iic] at hk
    have hsub : a + r - k = a + (r - k) := by omega
    rw [hsub, Nat.add_choose_eq, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun uw _ ↦ ?_
    rw [Nat.cast_mul]
  rw [hvand, Finset.sum_comm]
  have hinner (uw : ℕ × ℕ) :
      (∑ k ∈ Finset.Iic r,
        (-1 : ℤ) ^ k * (r.choose k : ℤ) * ((a.choose uw.1 : ℤ) * ((r - k).choose uw.2 : ℤ))) =
      if uw.2 = r then (a.choose uw.1 : ℤ) else 0 := by
    have hfactor :
        (∑ k ∈ Finset.Iic r,
          (-1 : ℤ) ^ k * (r.choose k : ℤ) * ((a.choose uw.1 : ℤ) * ((r - k).choose uw.2 : ℤ))) =
        (a.choose uw.1 : ℤ) * (r.choose uw.2 : ℤ) *
          ∑ k ∈ Finset.Iic r, (-1 : ℤ) ^ k * ((r - uw.2).choose k : ℤ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_Iic] at hk
      have hbinom : r.choose k * (r - k).choose uw.2 = (r - uw.2).choose k * r.choose uw.2 := by
        rw [← Nat.choose_symm hk, lemma_choose_mul_choose_eq (Nat.sub_le r k),
          Nat.sub_sub_self hk]
      have hbinomZ : (r.choose k : ℤ) * ((r - k).choose uw.2 : ℤ) =
          ((r - uw.2).choose k : ℤ) * (r.choose uw.2 : ℤ) := by
        exact_mod_cast hbinom
      calc
        (-1 : ℤ) ^ k * (r.choose k : ℤ) * ((a.choose uw.1 : ℤ) * ((r - k).choose uw.2 : ℤ))
          = (a.choose uw.1 : ℤ) * ((-1 : ℤ) ^ k *
              ((r.choose k : ℤ) * ((r - k).choose uw.2 : ℤ))) := by ring
        _ = (a.choose uw.1 : ℤ) * ((-1 : ℤ) ^ k *
              (((r - uw.2).choose k : ℤ) * (r.choose uw.2 : ℤ))) := by rw [hbinomZ]
        _ = (a.choose uw.1 : ℤ) * (r.choose uw.2 : ℤ) *
              ((-1 : ℤ) ^ k * ((r - uw.2).choose k : ℤ)) := by ring
    rw [hfactor]
    rcases lt_trichotomy uw.2 r with hlt | heq | hgt
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (ne_of_lt hlt)]
      have htrunc2 :
          (∑ k ∈ Finset.Iic r, (-1 : ℤ) ^ k * ((r - uw.2).choose k : ℤ)) =
          ∑ k ∈ Finset.Iic (r - uw.2), (-1 : ℤ) ^ k * ((r - uw.2).choose k : ℤ) := by
        symm
        refine Finset.sum_subset_zero_on_sdiff (Finset.Iic_subset_Iic.mpr (Nat.sub_le r uw.2)) ?_
          fun _ _ ↦ rfl
        intro k hk
        rw [Finset.mem_sdiff, Finset.mem_Iic, Finset.mem_Iic] at hk
        have hch : (r - uw.2).choose k = 0 := Nat.choose_eq_zero_of_lt (by omega)
        simp [hch]
      obtain ⟨d, hd⟩ : ∃ d, r - uw.2 = d + 1 := ⟨r - uw.2 - 1, by omega⟩
      rw [htrunc2, hd, lemma_alternating_sum_choose_nat d (d + 1),
        Nat.choose_eq_zero_of_lt (Nat.lt_succ_self d), Nat.cast_zero, mul_zero, mul_zero]
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd heq h, heq, Nat.sub_self, Nat.choose_self,
        Nat.cast_one, mul_one]
      have htrunc2 :
          (∑ k ∈ Finset.Iic r, (-1 : ℤ) ^ k * ((0 : ℕ).choose k : ℤ)) =
          ∑ k ∈ Finset.Iic 0, (-1 : ℤ) ^ k * ((0 : ℕ).choose k : ℤ) := by
        symm
        refine Finset.sum_subset_zero_on_sdiff (Finset.Iic_subset_Iic.mpr (Nat.zero_le r)) ?_
          fun _ _ ↦ rfl
        intro k hk
        rw [Finset.mem_sdiff, Finset.mem_Iic, Finset.mem_Iic] at hk
        have hch : (0 : ℕ).choose k = 0 := Nat.choose_eq_zero_of_lt (by omega)
        simp [hch]
      have h0 : (Finset.Iic 0 : Finset ℕ) = {0} := rfl
      rw [htrunc2, h0, Finset.sum_singleton]
      simp
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (ne_of_gt hgt),
        Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero, mul_zero, zero_mul]
  simp_rw [hinner]
  rcases le_or_gt r b with hrb | hbr
  · have hmem : (b - r, r) ∈ Finset.antidiagonal b := by
      rw [Finset.mem_antidiagonal]
      omega
    rw [Finset.sum_eq_single_of_mem (b - r, r) hmem]
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, ← Nat.choose_symm (by omega : b - r ≤ a)]
      congr 2
      omega
    · intro uw huw hne
      rw [Finset.mem_antidiagonal] at huw
      refine ite_eq_right_iff.mpr fun h2 ↦ absurd ?_ hne
      ext <;> omega
  · have hzero : (∑ uw ∈ Finset.antidiagonal b,
        if uw.2 = r then (a.choose uw.1 : ℤ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun uw huw ↦ ?_
      rw [Finset.mem_antidiagonal] at huw
      exact ite_eq_right_iff.mpr fun h2 ↦ absurd h2 (by omega)
    rw [hzero, Nat.choose_eq_zero_of_lt (by omega : a < a + r - b), Nat.cast_zero]

/-- Exact binomial count of `n × 2` binary matrix configurations with column marginals `v` and
joint incidence `i`, matching the numerator of Fisher's exact test. -/
theorem twoFeatures_count_eq_fisher {n : ℕ} {v : Fin 2 → ℕ} (hv : ∀ j, v j ≤ n)
    {i : ℕ} (hi : i ≤ v 1) :
    (configsWithIncidence n 2 v i).card =
      n.choose (v 0) * (v 0).choose i * (n - v 0).choose (v 1 - i) := by
  rcases lt_or_ge (v 0) i with hv0 | hi0
  · rw [card_configsWithIncidence_eq_zero_of_lt ⟨0, hv0⟩,
      Nat.choose_eq_zero_of_lt hv0, mul_zero, zero_mul]
  · have hin : i ≤ n := hi0.trans (hv 0)
    apply (Nat.cast_inj (R := ℤ)).mp
    rw [card_configsWithIncidence_formula_nat hv (i := i)]
    simp_rw [Fin.prod_univ_two, Nat.cast_mul]
    have hinner :
        (∑ m ∈ Finset.Iic (n - i), (-1 : ℤ) ^ (n - i + m) * ((n - i).choose m : ℤ) *
          ((m.choose (n - v 0) : ℤ) * (m.choose (n - v 1) : ℤ))) =
        ((n - i).choose (n - v 0) : ℤ) * ((n - v 0).choose (v 1 - i) : ℤ) := by
      have hfactor :
          (∑ m ∈ Finset.Iic (n - i), (-1 : ℤ) ^ (n - i + m) * ((n - i).choose m : ℤ) *
            ((m.choose (n - v 0) : ℤ) * (m.choose (n - v 1) : ℤ))) =
          ((n - i).choose (n - v 0) : ℤ) *
            ∑ m ∈ Finset.Iic ((n - v 0) + (v 0 - i)),
              (-1 : ℤ) ^ ((n - v 0) + (v 0 - i) + m) *
                ((v 0 - i).choose ((n - v 0) + (v 0 - i) - m) : ℤ) *
                (m.choose (n - v 1) : ℤ) := by
        have hadd : (n - v 0) + (v 0 - i) = n - i := by
          have hv0n : v 0 ≤ n := hv 0
          omega
        rw [hadd, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        rw [Finset.mem_Iic] at hm
        have hbinom : (n - i).choose m * m.choose (n - v 0) =
            (v 0 - i).choose (n - i - m) * (n - i).choose (n - v 0) := by
          rw [lemma_choose_mul_choose_eq hm]
          congr 2
          have hv0n : v 0 ≤ n := hv 0
          omega
        have hbinomZ : ((n - i).choose m : ℤ) * (m.choose (n - v 0) : ℤ) =
            ((v 0 - i).choose (n - i - m) : ℤ) * ((n - i).choose (n - v 0) : ℤ) := by
          exact_mod_cast hbinom
        calc
          (-1 : ℤ) ^ (n - i + m) * ((n - i).choose m : ℤ) *
              ((m.choose (n - v 0) : ℤ) * (m.choose (n - v 1) : ℤ))
            = (-1 : ℤ) ^ (n - i + m) *
                (((n - i).choose m : ℤ) * (m.choose (n - v 0) : ℤ)) *
                (m.choose (n - v 1) : ℤ) := by ring
          _ = (-1 : ℤ) ^ (n - i + m) *
                (((v 0 - i).choose (n - i - m) : ℤ) * ((n - i).choose (n - v 0) : ℤ)) *
                (m.choose (n - v 1) : ℤ) := by rw [hbinomZ]
          _ = ((n - i).choose (n - v 0) : ℤ) *
                ((-1 : ℤ) ^ (n - i + m) * ((v 0 - i).choose (n - i - m) : ℤ) *
                  (m.choose (n - v 1) : ℤ)) := by ring
      have hv1n : v 1 ≤ n := hv 1
      have hv0n : v 0 ≤ n := hv 0
      have hb : n - v 1 ≤ (n - v 0) + (v 0 - i) := by omega
      have hsub : (n - v 0) + (v 0 - i) - (n - v 1) = v 1 - i := by omega
      rw [hfactor, alternating_sum_choose_mul_choose (n - v 0) (v 0 - i) (n - v 1) hb, hsub]
    have hpref : n.choose i * (n - i).choose (n - v 0) = n.choose (v 0) * (v 0).choose i := by
      have hv0n : v 0 ≤ n := hv 0
      rw [← Nat.choose_symm hin, lemma_choose_mul_choose_eq (Nat.sub_le n i)]
      have h1 : n - (n - v 0) = v 0 := by omega
      have h2 : n - (n - i) = i := by omega
      rw [h1, h2, Nat.choose_symm hv0n, mul_comm]
    have hprefZ : (n.choose i : ℤ) * ((n - i).choose (n - v 0) : ℤ) =
        (n.choose (v 0) : ℤ) * ((v 0).choose i : ℤ) := by
      exact_mod_cast hpref
    rw [hinner, ← mul_assoc, hprefZ]

/-- Exact rational equality between the `k = 2` coincidence test PMF and Fisher's exact test
PMF for all sample sizes `n`, column marginals `v`, and incidence values `i`. -/
theorem incidencePMFRat_twoFeatures_eq_fisher {n : ℕ} {v : Fin 2 → ℕ} (hv : ∀ j, v j ≤ n)
    (i : ℕ) :
    incidencePMFRat n 2 v i = fisherExactPMFRat n (v 0) (v 1) i := by
  rw [incidencePMFRat_eq_div, Fin.prod_univ_two, fisherExactPMFRat_def]
  by_cases hi : i ≤ v 0 ∧ i ≤ v 1
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h, twoFeatures_count_eq_fisher hv hi.2]
    push_cast
    have hne0 : (n.choose (v 0) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (hv 0)))
    rw [mul_assoc, mul_div_mul_left _ _ hne0]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi]
    have hlt : ∃ j : Fin 2, v j < i := by
      by_cases hi0 : i ≤ v 0
      · exact ⟨1, by omega⟩
      · exact ⟨0, by omega⟩
    rw [card_configsWithIncidence_eq_zero_of_lt hlt, Nat.cast_zero, zero_div]

/-- Exact real-valued equality between the `k = 2` coincidence test PMF and Fisher's exact test
PMF. -/
theorem incidencePMF_twoFeatures_eq_fisher {n : ℕ} {v : Fin 2 → ℕ} (hv : ∀ j, v j ≤ n) (i : ℕ) :
    (incidencePMF n 2 v hv i).toReal = fisherExactPMF n (v 0) (v 1) i := by
  rw [incidencePMF_toReal_eq_rat, incidencePMFRat_twoFeatures_eq_fisher hv, fisherExactPMF_def]

/-- Exact agreement of the upper-tail cumulative distribution function (`p`-value) for `k = 2`
with the one-sided upper tail of Fisher's exact test. -/
theorem cdf_twoFeatures_eq_fisher_tail {n : ℕ} {v : Fin 2 → ℕ} (hv : ∀ j, v j ≤ n) (i : ℕ) :
    ∑ u ∈ Finset.Icc i n, (incidencePMF n 2 v hv u).toReal =
      ∑ u ∈ Finset.Icc i n, fisherExactPMF n (v 0) (v 1) u :=
  Finset.sum_congr rfl fun u _ ↦ incidencePMF_twoFeatures_eq_fisher hv u

/-! ### Appendix A: Formal Concept Analysis Bicluster Identification -/

/-- The incidence relation `Mbar s f = true` defining the formal context `(Fin N, Fin K, Mbar)`
associated with an `N × K` binary data matrix. -/
def matrixRel {N K : ℕ} (Mbar : Matrix (Fin N) (Fin K) Bool) : Fin N → Fin K → Prop :=
  fun s f ↦ Mbar s f = true

theorem matrixRel_def {N K : ℕ} (Mbar : Matrix (Fin N) (Fin K) Bool) :
    matrixRel Mbar = fun s f ↦ Mbar s f = true :=
  rfl

@[simp, grind =]
theorem matrixRel_apply {N K : ℕ} (Mbar : Matrix (Fin N) (Fin K) Bool) (s : Fin N) (f : Fin K) :
    matrixRel Mbar s f ↔ Mbar s f = true :=
  Iff.rfl

/-- A pair `(F, S)` of a feature subset `F` and a sample subset `S` is a maximal all-ones
bicluster in `Mbar` if every entry in `S × F` is `true`, `S` cannot be strictly enlarged while
preserving all-`true` on `F`, and `F` cannot be strictly enlarged while preserving all-`true` on
`S`. -/
def IsMaximalBicluster {N K : ℕ} (Mbar : Matrix (Fin N) (Fin K) Bool) (F : Finset (Fin K))
    (S : Finset (Fin N)) : Prop :=
  (∀ s ∈ S, ∀ f ∈ F, Mbar s f = true) ∧
    (∀ S' : Finset (Fin N), S ⊆ S' → (∀ s ∈ S', ∀ f ∈ F, Mbar s f = true) → S' = S) ∧
    (∀ F' : Finset (Fin K), F ⊆ F' → (∀ s ∈ S, ∀ f ∈ F', Mbar s f = true) → F' = F)

theorem isMaximalBicluster_def {N K : ℕ} (Mbar : Matrix (Fin N) (Fin K) Bool)
    (F : Finset (Fin K)) (S : Finset (Fin N)) :
    IsMaximalBicluster Mbar F S =
      ((∀ s ∈ S, ∀ f ∈ F, Mbar s f = true) ∧
        (∀ S' : Finset (Fin N), S ⊆ S' → (∀ s ∈ S', ∀ f ∈ F, Mbar s f = true) → S' = S) ∧
        (∀ F' : Finset (Fin K), F ⊆ F' → (∀ s ∈ S, ∀ f ∈ F', Mbar s f = true) → F' = F)) :=
  rfl

/-- The sample set `signatureSamples Mbar F` displaying signature `F` coincides with the lower
polar `F'` in the formal context `(Fin N, Fin K, matrixRel Mbar)`. -/
theorem coe_signatureSamples_eq_lowerPolar {N K : ℕ} (Mbar : Matrix (Fin N) (Fin K) Bool)
    (F : Finset (Fin K)) :
    (signatureSamples Mbar F : Set (Fin N)) = lowerPolar (matrixRel Mbar) (F : Set (Fin K)) := by
  ext s
  simp only [Finset.mem_coe, mem_signatureSamples_iff, mem_lowerPolar_iff, matrixRel_apply]

/-- A feature-sample pair `(F, S)` is a maximal bicluster of `Mbar` if and only if `(S, F)` is
a formal concept of `(Fin N, Fin K, matrixRel Mbar)`, i.e., `lowerPolar F = S` and
`upperPolar S = F`. -/
theorem isMaximalBicluster_iff_concept {N K : ℕ} (Mbar : Matrix (Fin N) (Fin K) Bool)
    (F : Finset (Fin K)) (S : Finset (Fin N)) :
    IsMaximalBicluster Mbar F S ↔
      lowerPolar (matrixRel Mbar) (F : Set (Fin K)) = (S : Set (Fin N)) ∧
        upperPolar (matrixRel Mbar) (S : Set (Fin N)) = (F : Set (Fin K)) := by
  rw [isMaximalBicluster_def]
  constructor
  · rintro ⟨hall, hSmax, hFmax⟩
    refine ⟨?_, ?_⟩
    · have hsub : (S : Set (Fin N)) ⊆ lowerPolar (matrixRel Mbar) (F : Set (Fin K)) := by
        intro s hs
        rw [mem_lowerPolar_iff]
        intro f hf
        exact hall s hs f hf
      let S' : Finset (Fin N) := S ∪ signatureSamples Mbar F
      have hSS' : S ⊆ S' := Finset.subset_union_left
      have hS'true : ∀ s ∈ S', ∀ f ∈ F, Mbar s f = true := by
        intro s hs f hf
        rcases Finset.mem_union.mp hs with hsS | hsSig
        · exact hall s hsS f hf
        · exact (mem_signatureSamples_iff Mbar F s).1 hsSig f hf
      have hS'eq : S' = S := hSmax S' hSS' hS'true
      refine Set.Subset.antisymm ?_ hsub
      intro s hs
      rw [mem_lowerPolar_iff] at hs
      have hmemSig : s ∈ signatureSamples Mbar F := (mem_signatureSamples_iff Mbar F s).2 hs
      have hmemS' : s ∈ S' := Finset.mem_union_right S hmemSig
      rw [hS'eq] at hmemS'
      exact hmemS'
    · have hsub : (F : Set (Fin K)) ⊆ upperPolar (matrixRel Mbar) (S : Set (Fin N)) := by
        intro f hf
        rw [mem_upperPolar_iff]
        intro s hs
        exact hall s hs f hf
      let F' : Finset (Fin K) := F ∪ Finset.univ.filter fun f ↦ ∀ s ∈ S, Mbar s f = true
      have hFF' : F ⊆ F' := Finset.subset_union_left
      have hF'true : ∀ s ∈ S, ∀ f ∈ F', Mbar s f = true := by
        intro s hs f hf
        rcases Finset.mem_union.mp hf with hfF | hfFil
        · exact hall s hs f hfF
        · exact (Finset.mem_filter.mp hfFil).2 s hs
      have hF'eq : F' = F := hFmax F' hFF' hF'true
      refine Set.Subset.antisymm ?_ hsub
      intro f hf
      rw [mem_upperPolar_iff] at hf
      have hmemFil : f ∈ Finset.univ.filter fun f ↦ ∀ s ∈ S, Mbar s f = true :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ f, hf⟩
      have hmemF' : f ∈ F' := Finset.mem_union_right F hmemFil
      rw [hF'eq] at hmemF'
      exact hmemF'
  · rintro ⟨hlow, hup⟩
    have hall : ∀ s ∈ S, ∀ f ∈ F, Mbar s f = true := by
      intro s hs f hf
      have hs' : s ∈ lowerPolar (matrixRel Mbar) (F : Set (Fin K)) := by
        rw [hlow]
        exact hs
      exact (mem_lowerPolar_iff.1 hs') hf
    refine ⟨hall, fun S' hSS' hS'true ↦ ?_, fun F' hFF' hF'true ↦ ?_⟩
    · refine Finset.Subset.antisymm (fun s hs' ↦ ?_) hSS'
      have hsLow : s ∈ lowerPolar (matrixRel Mbar) (F : Set (Fin K)) :=
        mem_lowerPolar_iff.2 fun f hf ↦ hS'true s hs' f hf
      rw [hlow] at hsLow
      exact hsLow
    · refine Finset.Subset.antisymm (fun f hf' ↦ ?_) hFF'
      have hfUp : f ∈ upperPolar (matrixRel Mbar) (S : Set (Fin N)) :=
        mem_upperPolar_iff.2 fun s hs ↦ hF'true s hs f hf'
      rw [hup] at hfUp
      exact hfUp

/-- The formal concept generated by a feature signature `F` in the binary data matrix `Mbar`,
with extent `signatureSamples Mbar F` and intent `upperPolar (matrixRel Mbar) (signatureSamples
Mbar F)`. -/
noncomputable def signatureConcept {N K : ℕ} (Mbar : Matrix (Fin N) (Fin K) Bool)
    (F : Finset (Fin K)) : Concept (Fin N) (Fin K) (matrixRel Mbar) where
  extent := (signatureSamples Mbar F : Set (Fin N))
  intent := upperPolar (matrixRel Mbar) (signatureSamples Mbar F : Set (Fin N))
  upperPolar_extent := rfl
  lowerPolar_intent := by
    rw [coe_signatureSamples_eq_lowerPolar, lowerPolar_upperPolar_lowerPolar]

@[simp, grind =]
theorem signatureConcept_extent {N K : ℕ} (Mbar : Matrix (Fin N) (Fin K) Bool)
    (F : Finset (Fin K)) :
    (signatureConcept Mbar F).extent = (signatureSamples Mbar F : Set (Fin N)) :=
  rfl

@[simp, grind =]
theorem signatureConcept_intent {N K : ℕ} (Mbar : Matrix (Fin N) (Fin K) Bool)
    (F : Finset (Fin K)) :
    (signatureConcept Mbar F).intent =
      upperPolar (matrixRel Mbar) (signatureSamples Mbar F : Set (Fin N)) :=
  rfl

/-- Decidable membership predicate for the intent of `signatureConcept Mbar F`. -/
instance decidableMemSignatureConceptIntent {N K : ℕ} (Mbar : Matrix (Fin N) (Fin K) Bool)
    (F : Finset (Fin K)) :
    DecidablePred (· ∈ (signatureConcept Mbar F).intent) :=
  fun f ↦ decidable_of_iff (∀ s : Fin N, s ∈ signatureSamples Mbar F → Mbar s f = true) (by
    dsimp only
    rw [signatureConcept_intent, mem_upperPolar_iff]
    simp only [Finset.mem_coe, matrixRel_apply])

/-- Decidable membership predicate for the intent closure of `F` under `matrixRel Mbar`. -/
instance decidableMemMatrixRelIntentClosure {N K : ℕ} (Mbar : Matrix (Fin N) (Fin K) Bool)
    (F : Finset (Fin K)) :
    DecidablePred (· ∈ intentClosure (matrixRel Mbar) (F : Set (Fin K))) :=
  fun f ↦ decidable_of_iff
    (∀ s : Fin N, s ∈ signatureSamples Mbar F → Mbar s f = true) (by
      dsimp only
      rw [intentClosure_apply, ← coe_signatureSamples_eq_lowerPolar, mem_upperPolar_iff]
      simp only [Finset.mem_coe, matrixRel_apply])

/-- Every signature `F` induces a maximal all-ones bicluster pairing the intent of
`signatureConcept Mbar F` with `signatureSamples Mbar F`. -/
theorem isMaximalBicluster_signatureConcept {N K : ℕ} (Mbar : Matrix (Fin N) (Fin K) Bool)
    (F : Finset (Fin K)) :
    IsMaximalBicluster Mbar (signatureConcept Mbar F).intent.toFinset
      (signatureSamples Mbar F) := by
  rw [isMaximalBicluster_iff_concept, Set.coe_toFinset]
  exact ⟨(signatureConcept Mbar F).lowerPolar_intent,
    (signatureConcept Mbar F).upperPolar_extent⟩

/-- Closing a feature signature `F` under the FCA Galois closure operator `intentClosure` leaves
the set of displaying samples unchanged. -/
theorem signatureSamples_intentClosure_eq {N K : ℕ} (Mbar : Matrix (Fin N) (Fin K) Bool)
    (F : Finset (Fin K)) :
    signatureSamples Mbar (intentClosure (matrixRel Mbar) (F : Set (Fin K))).toFinset =
      signatureSamples Mbar F := by
  rw [← Finset.coe_inj, coe_signatureSamples_eq_lowerPolar, coe_signatureSamples_eq_lowerPolar,
    Set.coe_toFinset, intentClosure_apply, lowerPolar_upperPolar_lowerPolar]

/-- Closing a feature signature `F` under `intentClosure` preserves its incidence statistic
`|(signatureSamples Mbar F)|`. -/
theorem incidence_intentClosure_eq {N K : ℕ} (Mbar : Matrix (Fin N) (Fin K) Bool)
    (F : Finset (Fin K)) :
    (signatureSamples Mbar (intentClosure (matrixRel Mbar) (F : Set (Fin K))).toFinset).card =
      (signatureSamples Mbar F).card :=
  congrArg Finset.card (signatureSamples_intentClosure_eq Mbar F)

/-- Every displaying sample set `signatureSamples Mbar F` is closed under `extentClosure`. -/
theorem extentClosure_signatureSamples_eq {N K : ℕ} (Mbar : Matrix (Fin N) (Fin K) Bool)
    (F : Finset (Fin K)) :
    extentClosure (matrixRel Mbar) (signatureSamples Mbar F : Set (Fin N)) =
      (signatureSamples Mbar F : Set (Fin N)) := by
  rw [coe_signatureSamples_eq_lowerPolar, extentClosure_apply, lowerPolar_upperPolar_lowerPolar]

/-- A feature-sample pair `(F, S)` is a maximal all-ones bicluster of `Mbar` if and only if
`S` is the displaying sample set of `F` and `F` is closed under `intentClosure`. -/
theorem isMaximalBicluster_iff_intentClosure {N K : ℕ} (Mbar : Matrix (Fin N) (Fin K) Bool)
    (F : Finset (Fin K)) (S : Finset (Fin N)) :
    IsMaximalBicluster Mbar F S ↔
      S = signatureSamples Mbar F ∧
        (intentClosure (matrixRel Mbar) (F : Set (Fin K))).toFinset = F := by
  rw [isMaximalBicluster_iff_concept]
  constructor
  · rintro ⟨hlow, hup⟩
    have hS : S = signatureSamples Mbar F := by
      rw [← Finset.coe_inj, coe_signatureSamples_eq_lowerPolar, hlow]
    refine ⟨hS, ?_⟩
    rw [← Finset.coe_inj, Set.coe_toFinset, intentClosure_apply,
      ← coe_signatureSamples_eq_lowerPolar, ← hS, hup]
  · rintro ⟨rfl, hclos⟩
    refine ⟨(coe_signatureSamples_eq_lowerPolar Mbar F).symm, ?_⟩
    have hset : ((intentClosure (matrixRel Mbar) (F : Set (Fin K))).toFinset : Set (Fin K)) =
        intentClosure (matrixRel Mbar) (F : Set (Fin K)) :=
      Set.coe_toFinset _
    rw [coe_signatureSamples_eq_lowerPolar, ← intentClosure_apply, ← hset, hclos]

/-- In any finite complete lattice, the completely join-irreducible elements are join-dense. -/
theorem isSupDense_completeSupIrred {L : Type*} [CompleteLattice L] [Finite L] :
    IsSupDense {x : L | CompleteSupIrred x} := by
  classical
  rw [isSupDense_iff_eq_sSup]
  have hstrong : ∀ (n : ℕ) (z : L),
      (Set.toFinite {w : L | w < z}).toFinset.card = n →
      z = sSup {x ∈ {x : L | CompleteSupIrred x} | x ≤ z} := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro z hzcard
      by_cases hirr : CompleteSupIrred z
      · exact le_antisymm (le_sSup ⟨hirr, le_rfl⟩) (sSup_le fun _ hx ↦ hx.2)
      · have hnotlt : ¬ sSup {w : L | w < z} < z := by
          rwa [← completeSupIrred_iff_sSup_lt]
        have hle : sSup {w : L | w < z} ≤ z := sSup_le fun _ hw ↦ hw.le
        have hzeq : z = sSup {w : L | w < z} := (eq_of_le_of_not_lt hle hnotlt).symm
        refine le_antisymm ?_ (sSup_le fun _ hx ↦ hx.2)
        calc
          z = sSup {w : L | w < z} := hzeq
          _ ≤ sSup {x ∈ {x : L | CompleteSupIrred x} | x ≤ z} := by
            refine sSup_le fun w hw ↦ ?_
            have hwfin := Set.toFinite {u : L | u < w}
            have hzfin := Set.toFinite {u : L | u < z}
            have hltw : hwfin.toFinset.card < n := by
              rw [← hzcard]
              refine Finset.card_lt_card
                (Finset.ssubset_iff_subset_ne.mpr ⟨fun u hu ↦ ?_, fun heq ↦ ?_⟩)
              · exact hzfin.mem_toFinset.mpr ((hwfin.mem_toFinset.mp hu).trans hw)
              · have hwmem : w ∈ hzfin.toFinset := hzfin.mem_toFinset.mpr hw
                rw [← heq] at hwmem
                exact lt_irrefl w (hwfin.mem_toFinset.mp hwmem)
            have hweq : w = sSup {x ∈ {x : L | CompleteSupIrred x} | x ≤ w} := ih _ hltw w rfl
            calc
              w ≤ sSup {x ∈ {x : L | CompleteSupIrred x} | x ≤ w} := hweq.le
              _ ≤ sSup {x ∈ {x : L | CompleteSupIrred x} | x ≤ z} :=
                sSup_le_sSup fun x hx ↦ ⟨hx.1, hx.2.trans hw.le⟩
  exact fun z ↦ hstrong _ z rfl

/-- In any finite complete lattice, the completely meet-irreducible elements are meet-dense. -/
theorem isInfDense_completeInfIrred {L : Type*} [CompleteLattice L] [Finite L] :
    IsInfDense {y : L | CompleteInfIrred y} := by
  rw [isInfDense_iff_eq_sInf]
  intro z
  refine le_antisymm (le_sInf fun _ hy ↦ hy.2) ?_
  rw [← OrderDual.toDual_le_toDual]
  have hdual : OrderDual.toDual z =
      sSup {x ∈ {x : Lᵒᵈ | CompleteSupIrred x} | x ≤ OrderDual.toDual z} :=
    isSupDense_iff_eq_sSup.mp isSupDense_completeSupIrred (OrderDual.toDual z)
  rw [hdual]
  refine sSup_le fun x hx ↦ ?_
  rw [← OrderDual.toDual_ofDual x, OrderDual.toDual_le_toDual]
  refine sInf_le ⟨completeSupIrred_ofDual.mp hx.1, ?_⟩
  rw [← OrderDual.toDual_le_toDual, OrderDual.toDual_ofDual]
  exact hx.2

/-- Canonical order isomorphism identifying the complete concept lattice of a binary matrix `Mbar`
with the concept lattice of its reduced context of completely join-irreducible and completely
meet-irreducible concepts. -/
noncomputable def matrixConceptOrderIsoCompleteIrred {N K : ℕ}
    (Mbar : Matrix (Fin N) (Fin K) Bool) :
    Concept (Fin N) (Fin K) (matrixRel Mbar) ≃o
      Concept {x : Concept (Fin N) (Fin K) (matrixRel Mbar) | CompleteSupIrred x}
        {y : Concept (Fin N) (Fin K) (matrixRel Mbar) | CompleteInfIrred y}
        (fun x y ↦ (x : Concept (Fin N) (Fin K) (matrixRel Mbar)) ≤ y) :=
  have : Finite (Concept (Fin N) (Fin K) (matrixRel Mbar)) :=
    Finite.of_injective _ Concept.extent_injective
  Concept.orderIsoOfCompleteIrred isSupDense_completeSupIrred isInfDense_completeInfIrred

/-- Concrete maximal bicluster instantiation on `exampleMatrix4x3`: feature set `{0, 2}` and
sample set `{0, 1}` form a maximal all-ones bicluster matching `exampleSignature4x3`. -/
theorem exampleMaximalBicluster4x3 :
    IsMaximalBicluster exampleMatrix4x3 {0, 2} {0, 1} := by
  rw [isMaximalBicluster_iff_concept]
  refine ⟨?_, ?_⟩
  · ext s
    simp only [mem_lowerPolar_iff, Finset.mem_coe, matrixRel_apply]
    fin_cases s <;> decide
  · ext f
    simp only [mem_upperPolar_iff, Finset.mem_coe, matrixRel_apply]
    fin_cases f <;> decide

/-- The formal concept generated by `{0, 2}` in `exampleMatrix4x3` has extent `{0, 1}` and
intent `{0, 2}`. -/
theorem exampleSignatureConcept4x3_extent_intent :
    (signatureConcept exampleMatrix4x3 {0, 2}).extent =
        (({0, 1} : Finset (Fin 4)) : Set (Fin 4)) ∧
      (signatureConcept exampleMatrix4x3 {0, 2}).intent =
        (({0, 2} : Finset (Fin 3)) : Set (Fin 3)) := by
  have hbic := (isMaximalBicluster_iff_concept exampleMatrix4x3 {0, 2} {0, 1}).1
    exampleMaximalBicluster4x3
  refine ⟨?_, ?_⟩
  · rw [signatureConcept_extent, coe_signatureSamples_eq_lowerPolar]
    exact hbic.1
  · rw [signatureConcept_intent, coe_signatureSamples_eq_lowerPolar, hbic.1]
    exact hbic.2

/-! ### Section 3.4 & Printed-Formula Errata Counterexamples -/

/-- Exact formalization of the printed empty-intersection alternating-sum formula in
`arXiv:2109.13876v2`, where the inner product upper index is printed as `j = m` (modeled over
`Fin (min m k)`). -/
def printedEmptyInterFormula (n k : ℕ) (v : Fin k → ℕ) : ℤ :=
  ∑ m ∈ Finset.Iic n, (-1 : ℤ) ^ (n + m) * (n.choose m : ℤ) *
    ∏ j : Fin (min m k),
      intChoose m ((n : ℤ) - v ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.min_le_right m k)⟩)

theorem printedEmptyInterFormula_def (n k : ℕ) (v : Fin k → ℕ) :
    printedEmptyInterFormula n k v =
      ∑ m ∈ Finset.Iic n, (-1 : ℤ) ^ (n + m) * (n.choose m : ℤ) *
        ∏ j : Fin (min m k),
          intChoose m ((n : ℤ) - v ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.min_le_right m k)⟩) :=
  rfl

/-- Exact formalization of the printed general-incidence configuration count formula in
`arXiv:2109.13876v2` with inner product upper index `j = m` (modeled over `Fin (min m k)`). -/
def printedIntersectionCountFormula (n k : ℕ) (v : Fin k → ℕ) (i : ℕ) : ℤ :=
  (n.choose i : ℤ) *
    ∑ m ∈ Finset.Iic (n - i), (-1 : ℤ) ^ (n - i + m) * ((n - i).choose m : ℤ) *
      ∏ j : Fin (min m k),
        intChoose m ((n : ℤ) - v ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.min_le_right m k)⟩)

theorem printedIntersectionCountFormula_def (n k : ℕ) (v : Fin k → ℕ) (i : ℕ) :
    printedIntersectionCountFormula n k v i =
      (n.choose i : ℤ) *
        ∑ m ∈ Finset.Iic (n - i), (-1 : ℤ) ^ (n - i + m) * ((n - i).choose m : ℤ) *
          ∏ j : Fin (min m k),
            intChoose m ((n : ℤ) - v ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.min_le_right m k)⟩) :=
  rfl

/-- Exact formalization of the printed rational PMF formula in `arXiv:2109.13876v2` with inner
product upper index `j = m` (modeled over `Fin (min m k)`). -/
def printedIncidencePMFRat (n k : ℕ) (v : Fin k → ℕ) (i : ℕ) : ℚ :=
  (printedIntersectionCountFormula n k v i : ℚ) /
    (∏ j : Fin k, (n.choose (v j) : ℚ))

theorem printedIncidencePMFRat_def (n k : ℕ) (v : Fin k → ℕ) (i : ℕ) :
    printedIncidencePMFRat n k v i =
      (printedIntersectionCountFormula n k v i : ℚ) /
        (∏ j : Fin k, (n.choose (v j) : ℚ)) :=
  rfl

/-- Exact formalization of the printed closed-form CDF numerator `N` in `arXiv:2109.13876v2`
with inner product upper index `j = m` (modeled over `Fin (min m k)`). -/
def printedCdfNumerator (n k : ℕ) (hk : 0 < k) (v : Fin k → ℕ) (i : ℕ) : ℤ :=
  let M := maxComplementFreq n k hk v
  ∑ m ∈ Finset.Icc M (n - i),
    (-1 : ℤ) ^ m * (n.choose m : ℤ) *
      ((-1 : ℤ) ^ M * intChoose ((n : ℤ) - m - 1) ((n : ℤ) - M) +
        (-1 : ℤ) ^ (n - i) * intChoose ((n : ℤ) - m - 1) ((i : ℤ) - 1)) *
      ∏ j : Fin (min m k),
        intChoose m ((n : ℤ) - v ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.min_le_right m k)⟩)

theorem printedCdfNumerator_def (n k : ℕ) (hk : 0 < k) (v : Fin k → ℕ) (i : ℕ) :
    printedCdfNumerator n k hk v i =
      let M := maxComplementFreq n k hk v
      ∑ m ∈ Finset.Icc M (n - i),
        (-1 : ℤ) ^ m * (n.choose m : ℤ) *
          ((-1 : ℤ) ^ M * intChoose ((n : ℤ) - m - 1) ((n : ℤ) - M) +
            (-1 : ℤ) ^ (n - i) * intChoose ((n : ℤ) - m - 1) ((i : ℤ) - 1)) *
          ∏ j : Fin (min m k),
            intChoose m ((n : ℤ) - v ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.min_le_right m k)⟩) :=
  rfl

/-- Counterexample to the printed empty-intersection alternating-sum formula (`j = m` instead of
`j = k`) on `(n, k) = (2, 2)` with column marginals `v = (1, 1)`. -/
theorem erratum_theorem1_counterexample :
    emptyInterCount 2 2 ![1, 1] = 2 ∧
      printedEmptyInterFormula 2 2 ![1, 1] = 3 ∧
      emptyInterCount 2 2 ![1, 1] ≠ printedEmptyInterFormula 2 2 ![1, 1] := by
  have h1 : emptyInterCount 2 2 ![1, 1] = 2 := by
    rw [emptyInterCount_eq_sum_nat (fun j ↦ by fin_cases j <;> decide)]
    decide
  have h2 : printedEmptyInterFormula 2 2 ![1, 1] = 3 := by
    rw [printedEmptyInterFormula_def]
    decide
  exact ⟨h1, h2, by omega⟩

/-- Counterexample to the printed general-incidence configuration count formula (`j = m` instead of
`j = k`) on `(n, k) = (3, 2)`, `v = (2, 2)`, `i = 0`, where the printed formula yields `-1`. -/
theorem erratum_theorem2_counterexample :
    (configsWithIncidence 3 2 ![2, 2] 0).card = 0 ∧
      printedIntersectionCountFormula 3 2 ![2, 2] 0 = -1 ∧
      ((configsWithIncidence 3 2 ![2, 2] 0).card : ℤ) ≠
        printedIntersectionCountFormula 3 2 ![2, 2] 0 := by
  have h1 : (configsWithIncidence 3 2 ![2, 2] 0).card = 0 := by
    apply (Nat.cast_inj (R := ℤ)).mp
    rw [card_configsWithIncidence_formula_nat (fun j ↦ by fin_cases j <;> decide)]
    decide
  have h2 : printedIntersectionCountFormula 3 2 ![2, 2] 0 = -1 := by
    rw [printedIntersectionCountFormula_def]
    decide
  exact ⟨h1, h2, by omega⟩

/-- Counterexample to the printed PMF formula (`j = m` instead of `j = k`) on `(n, k) = (3, 2)`,
`v = (2, 2)`, `i = 0`, where the printed formula yields the negative value `-1 / 9`. -/
theorem erratum_corollary3_counterexample :
    incidencePMFRat 3 2 ![2, 2] 0 = 0 ∧
      printedIncidencePMFRat 3 2 ![2, 2] 0 = -1 / 9 ∧
      printedIncidencePMFRat 3 2 ![2, 2] 0 < 0 := by
  have h1 : incidencePMFRat 3 2 ![2, 2] 0 = 0 := by
    rw [incidencePMFRat_eq_div, erratum_theorem2_counterexample.1, Nat.cast_zero, zero_div]
  have h2 : printedIncidencePMFRat 3 2 ![2, 2] 0 = -1 / 9 := by
    rw [printedIncidencePMFRat_def, erratum_theorem2_counterexample.2.1]
    have hden : (∏ j : Fin 2, ((3 : ℕ).choose ((![2, 2] : Fin 2 → ℕ) j) : ℚ)) = 9 := by
      rw [Fin.prod_univ_two]
      norm_num
    rw [hden]
    norm_num
  exact ⟨h1, h2, by linarith⟩

/-- Counterexample to the printed general-incidence count and PMF formulas in the regime `m ≤ k`
(where no index truncation occurs) on `(n, k) = (4, 3)`, `v = (3, 3, 3)`, `i = 1`, where the
printed PMF exceeds `1` (`17 / 16 > 1`). -/
theorem erratum_theorem2_corollary3_noTrunc_counterexample :
    (configsWithIncidence 4 3 ![3, 3, 3] 1).card = 24 ∧
      printedIntersectionCountFormula 4 3 ![3, 3, 3] 1 = 68 ∧
      incidencePMFRat 4 3 ![3, 3, 3] 1 = 3 / 8 ∧
      printedIncidencePMFRat 4 3 ![3, 3, 3] 1 = 17 / 16 ∧
      1 < printedIncidencePMFRat 4 3 ![3, 3, 3] 1 := by
  have h1 : (configsWithIncidence 4 3 ![3, 3, 3] 1).card = 24 := by
    apply (Nat.cast_inj (R := ℤ)).mp
    rw [card_configsWithIncidence_formula_nat (fun j ↦ by fin_cases j <;> decide)]
    decide
  have h2 : printedIntersectionCountFormula 4 3 ![3, 3, 3] 1 = 68 := by
    rw [printedIntersectionCountFormula_def]
    decide
  have hden : (∏ j : Fin 3, ((4 : ℕ).choose ((![3, 3, 3] : Fin 3 → ℕ) j) : ℚ)) = 64 := by
    rw [Fin.prod_univ_three]
    norm_num
  have h3 : incidencePMFRat 4 3 ![3, 3, 3] 1 = 3 / 8 := by
    rw [incidencePMFRat_eq_div, h1, hden]
    norm_num
  have h4 : printedIncidencePMFRat 4 3 ![3, 3, 3] 1 = 17 / 16 := by
    rw [printedIncidencePMFRat_def, h2, hden]
    norm_num
  exact ⟨h1, h2, h3, h4, by linarith⟩

/-- Counterexample to the printed closed-form CDF numerator `N` (`j = m` instead of `j = k`) on
`(n, k) = (4, 3)`, `v = (3, 3, 3)`, `i = 1`. -/
theorem erratum_theorem6_counterexample :
    cdfNumerator 4 3 (by decide) ![3, 3, 3] 1 = 64 ∧
      printedCdfNumerator 4 3 (by decide) ![3, 3, 3] 1 = 88 ∧
      cdfNumerator 4 3 (by decide) ![3, 3, 3] 1 ≠
        printedCdfNumerator 4 3 (by decide) ![3, 3, 3] 1 := by
  have hM : maxComplementFreq 4 3 (by decide) ![3, 3, 3] = 1 := by
    decide
  have h1 : cdfNumerator 4 3 (by decide) ![3, 3, 3] 1 = 64 := by
    rw [cdfNumerator_def, hM]
    decide
  have h2 : printedCdfNumerator 4 3 (by decide) ![3, 3, 3] 1 = 88 := by
    rw [printedCdfNumerator_def, hM]
    decide
  exact ⟨h1, h2, by omega⟩

private lemma coeff_single_two_featurePoly_one :
    MvPowerSeries.coeff (Finsupp.single (0 : Fin 1) 2) (featurePoly 1) = 0 := by
  rw [featurePoly_def, Fin.prod_univ_one, map_add, MvPowerSeries.coeff_one,
    MvPowerSeries.coeff_X]
  have hne0 : (Finsupp.single (0 : Fin 1) 2) ≠ 0 := by
    intro h0
    have := DFunLike.congr_fun h0 0
    simp at this
  have hne1 : (Finsupp.single (0 : Fin 1) 2) ≠ Finsupp.single 0 1 := by
    intro h12
    have := DFunLike.congr_fun h12 0
    simp at this
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne0),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hne1), add_zero]

/-- Counterexample to the printed bivariate specialization `f(t) = g(1, t)` (omitting the
exponent `n` in `g(1, t) = f(t)^n`) at `(n, k) = (2, 1)`, comparing `t₀^2` coefficients. -/
theorem erratum_bivariate_specialization_counterexample :
    MvPowerSeries.coeff (Finsupp.single (0 : Fin 1) 2)
        (MvPolynomial.aeval
          (Sum.elim (fun _ : Fin 2 ↦ (1 : MvPowerSeries (Fin 1) ℤ)) MvPowerSeries.X)
          (bivariateGenPoly 2 1)) = 1 ∧
      MvPowerSeries.coeff (Finsupp.single (0 : Fin 1) 2) (featurePoly 1) = 0 ∧
      featurePoly 1 ^ 2 ≠ featurePoly 1 := by
  have h2 : MvPowerSeries.coeff (Finsupp.single (0 : Fin 1) 2) (featurePoly 1) = 0 :=
    coeff_single_two_featurePoly_one
  have h1 : MvPowerSeries.coeff (Finsupp.single (0 : Fin 1) 2)
      (MvPolynomial.aeval
        (Sum.elim (fun _ : Fin 2 ↦ (1 : MvPowerSeries (Fin 1) ℤ)) MvPowerSeries.X)
        (bivariateGenPoly 2 1)) = 1 := by
    rw [aeval_bivariateGenPoly]
    have hsq : featurePoly 1 ^ 2 =
        1 + (2 : ℤ) • MvPowerSeries.X 0 + MvPowerSeries.X 0 ^ 2 := by
      rw [featurePoly_def, Fin.prod_univ_one]
      ring
    have hX2 : (MvPowerSeries.X (0 : Fin 1) : MvPowerSeries (Fin 1) ℤ) ^ 2 =
        MvPowerSeries.monomial (Finsupp.single 0 2) 1 := by
      have hX0 : (MvPowerSeries.X (0 : Fin 1) : MvPowerSeries (Fin 1) ℤ) =
          MvPowerSeries.monomial (Finsupp.single 0 1) 1 := rfl
      rw [sq, hX0, MvPowerSeries.monomial_mul_monomial, one_mul, ← Finsupp.single_add]
    have hadd : featurePoly 1 ^ 2 =
        featurePoly 1 + MvPowerSeries.X 0 + MvPowerSeries.X 0 ^ 2 := by
      rw [hsq, featurePoly_def, Fin.prod_univ_one]
      module
    rw [hadd, map_add, map_add, h2, zero_add, MvPowerSeries.coeff_X, hX2,
      MvPowerSeries.coeff_monomial, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    have hne1 : (Finsupp.single (0 : Fin 1) 2) ≠ Finsupp.single 0 1 := by
      intro h12
      have := DFunLike.congr_fun h12 0
      simp at this
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne1), zero_add]
  have hne : featurePoly 1 ^ 2 ≠ featurePoly 1 := by
    intro heq
    have hcoeff := congrArg (MvPowerSeries.coeff (Finsupp.single (0 : Fin 1) 2)) heq
    rw [← aeval_bivariateGenPoly 2 1, h1, h2] at hcoeff
    exact one_ne_zero hcoeff
  exact ⟨h1, h2, hne⟩

/-! ### Section 3.4: Brute-Force Finite Configuration Verification -/

/-- Brute-force enumeration check of `(configsWithIncidence 3 2 ![2, 1] i).card` against
Fisher's exact test PMF and the closed-form rational CDF for `i = 0, 1, 2`. -/
theorem bruteForce_verification_3x2 :
    (configsWithIncidence 3 2 ![2, 1] 0).card = 3 ∧
      (configsWithIncidence 3 2 ![2, 1] 1).card = 6 ∧
      (configsWithIncidence 3 2 ![2, 1] 2).card = 0 ∧
      incidencePMFRat 3 2 ![2, 1] 0 = fisherExactPMFRat 3 2 1 0 ∧
      incidencePMFRat 3 2 ![2, 1] 1 = fisherExactPMFRat 3 2 1 1 ∧
      cdfRat 3 2 (by decide) ![2, 1] 1 = 2 / 3 := by
  have hc0 : (configsWithIncidence 3 2 ![2, 1] 0).card = 3 := by decide
  have hc1 : (configsWithIncidence 3 2 ![2, 1] 1).card = 6 := by decide
  have hc2 : (configsWithIncidence 3 2 ![2, 1] 2).card = 0 := by decide
  have hv : ∀ j : Fin 2, (![2, 1] : Fin 2 → ℕ) j ≤ 3 := fun j ↦ by fin_cases j <;> decide
  have hp0 : incidencePMFRat 3 2 ![2, 1] 0 = fisherExactPMFRat 3 2 1 0 :=
    incidencePMFRat_twoFeatures_eq_fisher hv 0
  have hp1 : incidencePMFRat 3 2 ![2, 1] 1 = fisherExactPMFRat 3 2 1 1 :=
    incidencePMFRat_twoFeatures_eq_fisher hv 1
  have hcdf : cdfRat 3 2 (by decide) ![2, 1] 1 = 2 / 3 := by
    rw [← theorem_cdf_rat_eq (by decide) (by decide) hv 1]
    have hIcc : Finset.Icc 1 3 = {1, 2, 3} := rfl
    rw [hIcc, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    rw [incidencePMFRat_eq_div, incidencePMFRat_eq_div, incidencePMFRat_eq_div, hc1, hc2]
    have hc3 : (configsWithIncidence 3 2 ![2, 1] 3).card = 0 := by decide
    have hden : (∏ j : Fin 2, ((3 : ℕ).choose ((![2, 1] : Fin 2 → ℕ) j) : ℚ)) = 9 := by
      rw [Fin.prod_univ_two]
      norm_num
    rw [hc3, hden]
    norm_num
  exact ⟨hc0, hc1, hc2, hp0, hp1, hcdf⟩

/-- Brute-force enumeration check of `(configsWithIncidence 3 3 ![2, 2, 1] i).card` against
the closed-form PMF and rational tail CDF for `i = 0, 1, 2, 3`. -/
theorem bruteForce_verification_3x3 :
    (configsWithIncidence 3 3 ![2, 2, 1] 0).card = 15 ∧
      (configsWithIncidence 3 3 ![2, 2, 1] 1).card = 12 ∧
      (configsWithIncidence 3 3 ![2, 2, 1] 2).card = 0 ∧
      incidencePMFRat 3 3 ![2, 2, 1] 0 = 5 / 9 ∧
      incidencePMFRat 3 3 ![2, 2, 1] 1 = 4 / 9 ∧
      cdfRat 3 3 (by decide) ![2, 2, 1] 1 = 4 / 9 := by
  have hc0 : (configsWithIncidence 3 3 ![2, 2, 1] 0).card = 15 := by decide
  have hc1 : (configsWithIncidence 3 3 ![2, 2, 1] 1).card = 12 := by decide
  have hc2 : (configsWithIncidence 3 3 ![2, 2, 1] 2).card = 0 := by decide
  have hc3 : (configsWithIncidence 3 3 ![2, 2, 1] 3).card = 0 := by decide
  have hden : (∏ j : Fin 3, ((3 : ℕ).choose ((![2, 2, 1] : Fin 3 → ℕ) j) : ℚ)) = 27 := by
    rw [Fin.prod_univ_three]
    norm_num
  have hp0 : incidencePMFRat 3 3 ![2, 2, 1] 0 = 5 / 9 := by
    rw [incidencePMFRat_eq_div, hc0, hden]
    norm_num
  have hp1 : incidencePMFRat 3 3 ![2, 2, 1] 1 = 4 / 9 := by
    rw [incidencePMFRat_eq_div, hc1, hden]
    norm_num
  have hv : ∀ j : Fin 3, (![2, 2, 1] : Fin 3 → ℕ) j ≤ 3 := fun j ↦ by fin_cases j <;> decide
  have hcdf : cdfRat 3 3 (by decide) ![2, 2, 1] 1 = 4 / 9 := by
    rw [← theorem_cdf_rat_eq (by decide) (by decide) hv 1]
    have hIcc : Finset.Icc 1 3 = {1, 2, 3} := rfl
    rw [hIcc, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    rw [hp1, incidencePMFRat_eq_div, incidencePMFRat_eq_div, hc2, hc3, hden]
    norm_num
  exact ⟨hc0, hc1, hc2, hp0, hp1, hcdf⟩

end Papers.arxiv_2109_13876
