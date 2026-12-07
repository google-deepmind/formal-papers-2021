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

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Basic.Real.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.RingTheory.Binomial
public import Mathlib.RingTheory.MvPowerSeries.Substitution
public import Papers.arxiv_2109_13876.Configurations

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Intersection Counting and Null-Model PMF

This module formalizes Section 2.3 (Part 1: empty-intersection generating functions, exact
intersection counting, and the fixed-marginal null-model PMF) of Mathews, Crowe, Vanguri,
Callahan, Hollmann, and Nadeem,
*An exact test for significance of clusters in binary data* (`arXiv:2109.13876`).

## Main declarations

- **Extended integer binomial coefficients**:
  - `intChoose`: integer-valued binomial coefficient `\binom{a}{b}` extended by `0` for `b < 0`,
    together with `intChoose_def`, `intChoose_neg_right`, `intChoose_of_nonneg`,
    `intChoose_natCast`, `intChoose_zero_right`, `intChoose_one_right`, `intChoose_succ_succ`,
    `intChoose_neg_one_left`, and `intChoose_eq_zero_of_lt`.
- **Empty-intersection counting**:
  - `featurePoly`, `allFeaturesMonomial`, `emptyInterCount`: generating series
    `f(t) = ∏ j, (1 + t_j)`, all-features monomial `t₁ ⋯ tₖ`, and coefficients `a(n, v)` of
    `(f(t) - t₁ ⋯ tₖ)ⁿ`.
  - `emptyInterCount_eq_card_configs`, `emptyInterCount_eq_card_colSubsets`: combinatorial
    interpretation of `a(n, v)` as the number of `n × k` binary configurations with column sums `v`
    and empty mutual intersection (`I = 0`).
  - `emptyInterCount_eq_sum`, `emptyInterCount_eq_sum_nat`: alternating-sum formula for `a(n, v)`.
  - `bivariateGenPoly`, `aeval_bivariateGenPoly`, `subst_bivariateGenPoly`: bivariate polynomial
    `g(s, t) = ∏ u, ∏ j, (1 + s_u t_j)` specializing at `s = 1` to `f(t)ⁿ`.
- **Exact incidence counting**:
  - `card_configsWithIncidence_eq_choose_mul_emptyInterCount`: reduction of configurations with
    column sums `v` and incidence `i` to `\binom{n}{i} a(n - i, v - i)`.
  - `card_configsWithIncidence_eq_zero_of_lt`: vanishing when `v_j < i` for some `j`.
  - `card_configsWithIncidence_formula`, `card_configsWithIncidence_formula_nat`: closed alternating
    sum for the number of `n × k` configurations with column sums `v` and incidence `i`.
- **Fixed-marginal null model and incidence PMF**:
  - `nullConfigPMF`, `incidencePMF`, `incidencePMFRat`: uniform null distribution over
    `n × k` binary configurations with fixed column marginals `v`, induced PMF of the incidence
    statistic `I`, and exact rational PMF formula.
  - `nullConfigPMF_colSums_ae_eq`, `incidencePMF_apply_eq_div`, `incidencePMF_apply_eq_zero_of_lt`,
    `incidencePMF_formula`, `incidencePMFRat_eq_div`, `incidencePMF_toReal_eq_rat`: null-model
    marginal invariance and exact PMF formulas.

## Source correspondence

- **Section 2.3 (Theorem 1)**: `featurePoly`, `allFeaturesMonomial`, `emptyInterCount`,
  `emptyInterCount_eq_card_configs`, `emptyInterCount_eq_card_colSubsets`, `emptyInterCount_eq_sum`,
  `emptyInterCount_eq_sum_nat`.
- **Section 2.3 (Bivariate specialization)**: `bivariateGenPoly`, `aeval_bivariateGenPoly`,
  `subst_bivariateGenPoly`.
- **Section 2.3 (Theorem 2)**: `card_configsWithIncidence_eq_choose_mul_emptyInterCount`,
  `card_configsWithIncidence_eq_zero_of_lt`, `card_configsWithIncidence_formula`,
  `card_configsWithIncidence_formula_nat`.
- **Section 2.3 (Null model and Corollary 3)**: `nullConfigPMF`, `incidencePMF`,
  `nullConfigPMF_colSums_ae_eq`, `incidencePMF_apply_eq_div`, `incidencePMF_apply_eq_zero_of_lt`,
  `incidencePMF_formula`, `incidencePMFRat`, `incidencePMFRat_eq_div`,
  `incidencePMF_toReal_eq_rat`.

## Formalization Notes

- In `arXiv:2109.13876v2`, Section 2.3 prints the inner product index upper bound in the
  alternating-sum formulas of Theorem 1, Theorem 2, and Corollary 3 as `j = m` instead of `j = k`
  (whereas the intermediate steps of Theorem 1's proof correctly write `j = 1` to `j = k`).
  We formalize the mathematically valid `j : Fin k` product here.
-/

@[expose] public section

namespace Papers.arxiv_2109_13876

open scoped BigOperators ENNReal

/-! ### Extended integer binomial coefficients -/

/-- Extended integer binomial coefficient `intChoose a b`, equal to `Ring.choose a b.toNat` for
`0 ≤ b` and `0` for `b < 0`. -/
def intChoose (a b : ℤ) : ℤ :=
  if 0 ≤ b then Ring.choose a b.toNat else 0

theorem intChoose_def (a b : ℤ) :
    intChoose a b = if 0 ≤ b then Ring.choose a b.toNat else 0 :=
  rfl

theorem intChoose_neg_right {a b : ℤ} (hb : b < 0) : intChoose a b = 0 := by
  rw [intChoose_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hb)

theorem intChoose_of_nonneg {a b : ℤ} (hb : 0 ≤ b) :
    intChoose a b = Ring.choose a b.toNat := by
  rw [intChoose_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hb h

@[simp]
theorem intChoose_natCast (a b : ℕ) :
    intChoose (a : ℤ) (b : ℤ) = (Nat.choose a b : ℤ) := by
  rw [intChoose_of_nonneg (Int.natCast_nonneg b), Int.toNat_natCast, Ring.choose_natCast]

@[simp]
theorem intChoose_zero_right (a : ℤ) : intChoose a 0 = 1 := by
  rw [intChoose_of_nonneg le_rfl, Int.toNat_zero, Ring.choose_zero_right]

@[simp]
theorem intChoose_one_right (a : ℤ) : intChoose a 1 = a := by
  rw [intChoose_of_nonneg zero_le_one, Int.toNat_one, Ring.choose_one_right]

theorem intChoose_succ_succ (a b : ℤ) :
    intChoose (a + 1) (b + 1) = intChoose a b + intChoose a (b + 1) := by
  rcases lt_trichotomy b (-1) with hb | rfl | hb
  · have hb1 : b + 1 < 0 := by omega
    rw [intChoose_neg_right (by omega), intChoose_neg_right (by omega), intChoose_neg_right hb1,
      add_zero]
  · rw [show (-1 : ℤ) + 1 = 0 by rfl, intChoose_zero_right, intChoose_zero_right,
      intChoose_neg_right (by decide), zero_add]
  · have hb0 : 0 ≤ b := by omega
    have hb1 : 0 ≤ b + 1 := by omega
    rw [intChoose_of_nonneg hb1, intChoose_of_nonneg hb0, intChoose_of_nonneg hb1,
      Int.toNat_add hb0 zero_le_one, Int.toNat_one, Ring.choose_succ_succ]

private lemma intChoose_neg_one_nat (n : ℕ) :
    intChoose (-1) (n : ℤ) = (-1 : ℤ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := intChoose_succ_succ (-1 : ℤ) (n : ℤ)
    have h0 : (-1 : ℤ) + 1 = ((0 : ℕ) : ℤ) := rfl
    have h1 : (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) := rfl
    rw [h0, h1, intChoose_natCast, Nat.choose_zero_succ, Nat.cast_zero, ih] at h
    rw [pow_succ, mul_neg_one]
    omega

theorem intChoose_neg_one_left {b : ℤ} (hb : 0 ≤ b) :
    intChoose (-1) b = (-1 : ℤ) ^ b.toNat := by
  rw [← Int.toNat_of_nonneg hb]
  exact intChoose_neg_one_nat b.toNat

theorem intChoose_eq_zero_of_lt {a b : ℤ} (ha : 0 ≤ a) (hab : a < b) :
    intChoose a b = 0 := by
  have hb : 0 ≤ b := le_trans ha (le_of_lt hab)
  rw [← Int.toNat_of_nonneg ha, ← Int.toNat_of_nonneg hb, intChoose_natCast,
    Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]

/-! ### Generating functions and empty-intersection counting -/

/-- The generating polynomial `f(t) = ∏ j, (1 + t_j)` in `ℤ[[t₁, ..., tₖ]]` enumerating all
feature subsets `J ⊆ {1, ..., k}`. -/
noncomputable def featurePoly (k : ℕ) : MvPowerSeries (Fin k) ℤ :=
  ∏ j : Fin k, (1 + MvPowerSeries.X j)

theorem featurePoly_def (k : ℕ) :
    featurePoly k = ∏ j : Fin k, (1 + MvPowerSeries.X j) :=
  rfl

/-- The all-features multiplicity-free monomial `t₁ ⋯ tₖ` in `ℤ[[t₁, ..., tₖ]]`. -/
noncomputable def allFeaturesMonomial (k : ℕ) : MvPowerSeries (Fin k) ℤ :=
  ∏ j : Fin k, MvPowerSeries.X j

theorem allFeaturesMonomial_def (k : ℕ) :
    allFeaturesMonomial k = ∏ j : Fin k, MvPowerSeries.X j :=
  rfl

private lemma prod_X_eq_featureMonomial (k : ℕ) (J : Finset (Fin k)) :
    (∏ j ∈ J, MvPowerSeries.X j : MvPowerSeries (Fin k) ℤ) = featureMonomial k J := by
  rw [featureMonomial_eq_monomial]
  simpa [MvPowerSeries.X] using
    MvPowerSeries.prod_monomial (R := ℤ) (fun j : Fin k ↦ Finsupp.single j 1)
      (fun _ ↦ 1) J

theorem allFeaturesMonomial_eq_featureMonomial (k : ℕ) :
    allFeaturesMonomial k = featureMonomial k Finset.univ := by
  rw [allFeaturesMonomial_def]
  exact prod_X_eq_featureMonomial k Finset.univ

/-- The integer `a(n, v)` defined as the coefficient of `t₁^{v₁} ⋯ tₖ^{vₖ}` in
`(f(t) - t₁ ⋯ tₖ)ⁿ`. -/
noncomputable def emptyInterCount (n k : ℕ) (v : Fin k → ℕ) : ℤ :=
  MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm v)
    ((featurePoly k - allFeaturesMonomial k) ^ n)

theorem emptyInterCount_def (n k : ℕ) (v : Fin k → ℕ) :
    emptyInterCount n k v =
      MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm v)
        ((featurePoly k - allFeaturesMonomial k) ^ n) :=
  rfl

theorem featurePoly_eq_sum_featureMonomial (k : ℕ) :
    featurePoly k = ∑ J : Finset (Fin k), featureMonomial k J := by
  rw [featurePoly_def, Finset.prod_one_add, Finset.powerset_univ]
  exact Finset.sum_congr rfl fun J _ ↦ prod_X_eq_featureMonomial k J

theorem featurePoly_sub_all_eq_sum (k : ℕ) :
    featurePoly k - allFeaturesMonomial k =
      ∑ J ∈ Finset.univ.erase Finset.univ, featureMonomial k J := by
  rw [featurePoly_eq_sum_featureMonomial, allFeaturesMonomial_eq_featureMonomial,
    ← Finset.sum_erase_eq_sub (Finset.mem_univ (Finset.univ : Finset (Fin k)))]

private lemma equivFunOnFinite_symm_eq_sum {k : ℕ} (v : Fin k → ℕ) :
    Finsupp.equivFunOnFinite.symm v = ∑ j : Fin k, Finsupp.single j (v j) := by
  ext j
  simp [Finsupp.single_apply]

private lemma coeff_prod_featureMonomial_eq_ite (n k : ℕ)
    (J : Fin n → Finset (Fin k)) (v : Fin k → ℕ) :
    MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm v)
        (∏ s : Fin n, featureMonomial k (J s)) =
      if colSums (rowSubsetsEquivMatrix n k J) = v then 1 else 0 := by
  rw [prod_featureMonomial_eq, MvPowerSeries.coeff_monomial, equivFunOnFinite_symm_eq_sum]
  refine if_congr ?_ rfl rfl
  constructor
  · intro h
    ext j
    have hj := DFunLike.congr_fun h j
    simpa [Finsupp.single_apply] using hj.symm
  · rintro rfl
    rfl

/-- Combinatorial interpretation of `a(n, v)` as the number of `n × k` binary configurations
with column sums `v` and empty mutual intersection (`I = 0`). -/
theorem emptyInterCount_eq_card_configs (n k : ℕ) (v : Fin k → ℕ) :
    emptyInterCount n k v = ((configsWithIncidence n k v 0).card : ℤ) := by
  classical
  rw [emptyInterCount_def, featurePoly_sub_all_eq_sum, Finset.sum_pow', map_sum]
  simp_rw [coeff_prod_featureMonomial_eq_ite, ← Finset.sum_filter]
  rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 1
  refine Finset.card_bij (fun J _ ↦ rowSubsetsEquivMatrix n k J) ?_ ?_ ?_
  · intro J hJ
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_erase, ne_eq,
      Finset.mem_univ, and_true] at hJ
    rw [mem_configsWithIncidence_iff]
    refine ⟨hJ.2, ?_⟩
    rw [incidenceStat_def, Finset.card_eq_zero, displayingSamples_eq_empty_iff_row_ne_univ]
    simpa using hJ.1
  · intro J₁ _ J₂ _ h
    exact (rowSubsetsEquivMatrix n k).injective h
  · intro M hM
    rw [mem_configsWithIncidence_iff, incidenceStat_def, Finset.card_eq_zero,
      displayingSamples_eq_empty_iff_row_ne_univ] at hM
    refine ⟨(rowSubsetsEquivMatrix n k).symm M, ?_,
      (rowSubsetsEquivMatrix n k).apply_symm_apply M⟩
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_erase, ne_eq,
      Finset.mem_univ, and_true, (rowSubsetsEquivMatrix n k).apply_symm_apply]
    exact ⟨hM.2, hM.1⟩

/-- Combinatorial interpretation of `a(n, v)` in terms of `k`-tuples of sample subsets
`(U₁, ..., Uₖ)` with `|U_j| = v_j` and empty mutual intersection. -/
theorem emptyInterCount_eq_card_colSubsets (n k : ℕ) (v : Fin k → ℕ) :
    emptyInterCount n k v =
      ((Finset.univ.filter fun U : Fin k → Finset (Fin n) ↦
        (∀ j, (U j).card = v j) ∧ (∀ s : Fin n, ¬ ∀ j, s ∈ U j)).card : ℤ) := by
  classical
  rw [emptyInterCount_eq_card_configs]
  congr 1
  symm
  refine Finset.card_bij (fun U _ ↦ colSubsetsEquivMatrix n k U) ?_ ?_ ?_
  · intro U hU
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hU
    rw [mem_configsWithIncidence_iff]
    refine ⟨funext fun j ↦ ?_, ?_⟩
    · rw [colSums_colSubsetsEquivMatrix, hU.1 j]
    · rw [incidenceStat_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro s hs
      rw [mem_displayingSamples_iff] at hs
      exact hU.2 s fun j ↦ decide_eq_true_eq.mp (by simpa using hs j)
  · intro U₁ _ U₂ _ h
    exact (colSubsetsEquivMatrix n k).injective h
  · intro M hM
    rw [mem_configsWithIncidence_iff] at hM
    refine ⟨(colSubsetsEquivMatrix n k).symm M, ?_,
      (colSubsetsEquivMatrix n k).apply_symm_apply M⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun j ↦ ?_, fun s hs ↦ ?_⟩
    · have hj : colSums (colSubsetsEquivMatrix n k ((colSubsetsEquivMatrix n k).symm M)) j =
          v j := by
        rw [(colSubsetsEquivMatrix n k).apply_symm_apply, hM.1]
      rwa [colSums_colSubsetsEquivMatrix] at hj
    · have hmem : s ∈ displayingSamples M := by
        rw [mem_displayingSamples_iff]
        intro j
        exact (mem_colSubsetsEquivMatrix_symm n k M j s).mp (hs j)
      have hcard : (displayingSamples M).card = 0 := by
        rw [← incidenceStat_def, hM.2]
      rw [Finset.card_eq_zero] at hcard
      rw [hcard] at hmem
      exact Finset.notMem_empty s hmem

private lemma X_pow_eq_monomial {k : ℕ} (j : Fin k) (d : ℕ) :
    (MvPowerSeries.X j : MvPowerSeries (Fin k) ℤ) ^ d =
      MvPowerSeries.monomial (Finsupp.single j d) 1 := by
  induction d with
  | zero =>
    rw [pow_zero, Finsupp.single_zero, MvPowerSeries.monomial_zero_one]
  | succ d ih =>
    rw [pow_succ, ih, MvPowerSeries.X, MvPowerSeries.monomial_mul_monomial, mul_one,
      Finsupp.single_add]

private lemma sum_range_choose_eq_intChoose (m r x : ℕ) :
    (∑ u ∈ Finset.range (m + 1), if x = u + r then (m.choose u : ℤ) else 0) =
      intChoose m ((m + r : ℤ) - x) := by
  rcases lt_or_ge x r with hxr | hrx
  · have hzero : ∑ u ∈ Finset.range (m + 1),
        (if x = u + r then (m.choose u : ℤ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
    rw [hzero, eq_comm]
    exact intChoose_eq_zero_of_lt (Int.natCast_nonneg m) (by omega)
  · rcases le_or_gt x (m + r) with hxmr | hmrx
    · have hxmem : x - r ∈ Finset.range (m + 1) := by
        rw [Finset.mem_range]
        omega
      rw [Finset.sum_eq_single_of_mem (x - r) hxmem]
      · have heq : x = (x - r) + r := by omega
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd heq h)]
        have hsub : (m + r : ℤ) - x = ((m + r - x : ℕ) : ℤ) := by omega
        rw [hsub, intChoose_natCast, ← Nat.choose_symm (by omega : x - r ≤ m)]
        congr 2
        omega
      · intro u _ hu
        exact ite_eq_right_iff.mpr fun h ↦ absurd (by omega : u = x - r) hu
    · have hzero : ∑ u ∈ Finset.range (m + 1),
          (if x = u + r then (m.choose u : ℤ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun u hu ↦ ?_
        rw [Finset.mem_range] at hu
        exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
      rw [hzero, eq_comm]
      exact intChoose_neg_right (by omega)

private lemma prod_zsmul_X_pow {k : ℕ} (s : Finset (Fin k)) (c : Fin k → ℤ) (e : Fin k → ℕ) :
    (∏ j ∈ s, c j • (MvPowerSeries.X j : MvPowerSeries (Fin k) ℤ) ^ e j) =
      (∏ j ∈ s, c j) • MvPowerSeries.monomial (∑ j ∈ s, Finsupp.single j (e j)) 1 := by
  induction s using Finset.induction_on with
  | empty => simp [MvPowerSeries.monomial_zero_one]
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.sum_insert hj, ih,
      X_pow_eq_monomial, smul_mul_smul_comm, MvPowerSeries.monomial_mul_monomial, mul_one]

private lemma coeff_featurePoly_pow_mul_allFeatures_pow (m r k : ℕ) (v : Fin k → ℕ) :
    MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm v)
        ((featurePoly k) ^ m * (allFeaturesMonomial k) ^ r) =
      ∏ j : Fin k, intChoose m ((m + r : ℤ) - v j) := by
  classical
  have hprod : (featurePoly k) ^ m * (allFeaturesMonomial k) ^ r =
      ∏ j : Fin k, ((1 + MvPowerSeries.X j) ^ m * (MvPowerSeries.X j) ^ r) := by
    rw [featurePoly_def, allFeaturesMonomial_def, ← Finset.prod_pow, ← Finset.prod_pow,
      ← Finset.prod_mul_distrib]
  have hexp (j : Fin k) :
      (1 + MvPowerSeries.X j : MvPowerSeries (Fin k) ℤ) ^ m * (MvPowerSeries.X j) ^ r =
        ∑ u ∈ Finset.range (m + 1),
          (m.choose u : ℤ) • (MvPowerSeries.X j) ^ (u + r) := by
    rw [add_comm 1 (MvPowerSeries.X j), add_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [one_pow, mul_one, mul_comm (MvPowerSeries.X j ^ u), ← nsmul_eq_mul, natCast_zsmul,
      smul_mul_assoc, ← pow_add]
  rw [hprod]
  simp_rw [hexp]
  rw [Finset.prod_univ_sum, map_sum]
  have hterm (u : Fin k → ℕ) :
      MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm v)
          (∏ j : Fin k, (m.choose (u j) : ℤ) • (MvPowerSeries.X j) ^ (u j + r)) =
        ∏ j : Fin k, (if v j = u j + r then (m.choose (u j) : ℤ) else 0) := by
    rw [prod_zsmul_X_pow Finset.univ (fun j ↦ (m.choose (u j) : ℤ)) (fun j ↦ u j + r),
      map_smul, smul_eq_mul, ← equivFunOnFinite_symm_eq_sum, MvPowerSeries.coeff_monomial]
    by_cases hv : v = fun j ↦ u j + r
    · subst hv
      simp
    · have hne : Finsupp.equivFunOnFinite.symm v ≠
          Finsupp.equivFunOnFinite.symm (fun j ↦ u j + r) :=
        Finsupp.equivFunOnFinite.symm.injective.ne hv
      have hex : ∃ j, v j ≠ u j + r := by
        by_contra h
        push Not at h
        exact hv (funext h)
      rcases hex with ⟨j₀, hj₀⟩
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), mul_zero, eq_comm]
      exact Finset.prod_eq_zero (Finset.mem_univ j₀) (ite_eq_right_iff.mpr fun h ↦ absurd h hj₀)
  simp_rw [hterm]
  rw [← Finset.prod_univ_sum (fun _ : Fin k ↦ Finset.range (m + 1))
    (fun j u_j ↦ if v j = u_j + r then (m.choose u_j : ℤ) else 0)]
  exact Finset.prod_congr rfl fun j _ ↦ sum_range_choose_eq_intChoose m r (v j)

private lemma neg_one_pow_sub_eq_add {n m : ℕ} (hm : m ≤ n) :
    (-1 : ℤ) ^ (n - m) = (-1 : ℤ) ^ (n + m) := by
  have hnm : n + m = (n - m) + 2 * m := by omega
  rw [hnm, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]

/-- Alternating-sum formula for `a(n, v)` using extended integer binomial coefficients. -/
theorem emptyInterCount_eq_sum (n k : ℕ) (v : Fin k → ℕ) :
    emptyInterCount n k v =
      ∑ m ∈ Finset.Iic n, (-1 : ℤ) ^ (n + m) * (n.choose m : ℤ) *
        ∏ j : Fin k, intChoose m ((n : ℤ) - v j) := by
  rw [emptyInterCount_def, sub_eq_add_neg, add_pow, Nat.range_succ_eq_Iic, map_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [Finset.mem_Iic] at hm
  have hterm :
      (featurePoly k) ^ m * (-allFeaturesMonomial k) ^ (n - m) *
          (n.choose m : MvPowerSeries (Fin k) ℤ) =
        ((-1 : ℤ) ^ (n + m) * (n.choose m : ℤ)) •
          ((featurePoly k) ^ m * (allFeaturesMonomial k) ^ (n - m)) := by
    rw [← neg_one_pow_sub_eq_add hm, zsmul_eq_mul]
    push_cast
    ring
  rw [hterm, map_smul, smul_eq_mul, coeff_featurePoly_pow_mul_allFeatures_pow]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hmn : (m : ℤ) + ((n - m : ℕ) : ℤ) = (n : ℤ) := by omega
  rw [hmn]

/-- Natural-number binomial alternating-sum formula for `a(n, v)` when `v_j ≤ n` for all `j`. -/
theorem emptyInterCount_eq_sum_nat {n k : ℕ} {v : Fin k → ℕ} (hv : ∀ j, v j ≤ n) :
    emptyInterCount n k v =
      ∑ m ∈ Finset.Iic n, (-1 : ℤ) ^ (n + m) * (n.choose m : ℤ) *
        ∏ j : Fin k, ((m.choose (n - v j) : ℕ) : ℤ) := by
  rw [emptyInterCount_eq_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [← Int.ofNat_sub (hv j), intChoose_natCast]

/-- The bivariate generating polynomial `g(s, t) = ∏ u, ∏ j, (1 + s_u t_j)` in
`ℤ[s₁, ..., sₙ, t₁, ..., tₖ]`. -/
noncomputable def bivariateGenPoly (n k : ℕ) : MvPolynomial (Fin n ⊕ Fin k) ℤ :=
  ∏ u : Fin n, ∏ j : Fin k, (1 + MvPolynomial.X (Sum.inl u) * MvPolynomial.X (Sum.inr j))

theorem bivariateGenPoly_def (n k : ℕ) :
    bivariateGenPoly n k =
      ∏ u : Fin n, ∏ j : Fin k, (1 + MvPolynomial.X (Sum.inl u) * MvPolynomial.X (Sum.inr j)) :=
  rfl

/-- Specializing `s_u = 1` in `g(s, t)` yields `f(t)ⁿ` in `ℤ[[t₁, ..., tₖ]]`. -/
theorem aeval_bivariateGenPoly (n k : ℕ) :
    MvPolynomial.aeval
        (Sum.elim (fun _ : Fin n ↦ (1 : MvPowerSeries (Fin k) ℤ)) MvPowerSeries.X)
        (bivariateGenPoly n k) =
      featurePoly k ^ n := by
  rw [bivariateGenPoly_def, map_prod]
  simp only [map_prod, map_add, map_one, map_mul, MvPolynomial.aeval_X, Sum.elim_inl,
    Sum.elim_inr, one_mul, ← featurePoly_def, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

/-- Power-series substitution specialization of `g(s, t)` at `s_u = 1` yielding `f(t)ⁿ`. -/
theorem subst_bivariateGenPoly (n k : ℕ) :
    MvPowerSeries.subst
        (Sum.elim (fun _ : Fin n ↦ (1 : MvPowerSeries (Fin k) ℤ)) MvPowerSeries.X)
        (bivariateGenPoly n k : MvPowerSeries (Fin n ⊕ Fin k) ℤ) =
      featurePoly k ^ n := by
  rw [MvPowerSeries.subst_coe, aeval_bivariateGenPoly]

/-! ### Exact intersection counting for general incidence `i` -/

private def restrictRowsByCompl {n k i : ℕ} (X : Finset (Fin n)) (hXc : Xᶜ.card = n - i)
    (M : Matrix (Fin n) (Fin k) Bool) : Matrix (Fin (n - i)) (Fin k) Bool :=
  Matrix.of fun r j ↦ M (Xᶜ.orderIsoOfFin hXc r).1 j

private def extendRowsFromCompl {n k i : ℕ} (X : Finset (Fin n)) (hXc : Xᶜ.card = n - i)
    (M' : Matrix (Fin (n - i)) (Fin k) Bool) : Matrix (Fin n) (Fin k) Bool :=
  Matrix.of fun s j ↦
    if hs : s ∈ X then true else M' ((Xᶜ.orderIsoOfFin hXc).symm ⟨s, Finset.mem_compl.mpr hs⟩) j

private lemma colSums_restrictRowsByCompl {n k i : ℕ} {X : Finset (Fin n)}
    (hXc : Xᶜ.card = n - i) {M : Matrix (Fin n) (Fin k) Bool}
    (hdisp : displayingSamples M = X) (j : Fin k) :
    colSums (restrictRowsByCompl X hXc M) j = colSums M j - X.card := by
  have hdisj : Disjoint X (Xᶜ.filter fun s ↦ M s j = true) :=
    Finset.disjoint_left.mpr fun s hs hsc ↦
      (Finset.mem_compl.mp (Finset.mem_filter.mp hsc).1) hs
  have hunion : (Finset.univ.filter fun s : Fin n ↦ M s j = true) =
      X ∪ (Xᶜ.filter fun s ↦ M s j = true) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_compl]
    by_cases hs : s ∈ X
    · have htrue : M s j = true := by
        rw [← hdisp, mem_displayingSamples_iff] at hs
        exact hs j
      simp [hs, htrue]
    · simp [hs]
  have hcol : colSums M j = X.card + (Xᶜ.filter fun s ↦ M s j = true).card := by
    rw [colSums_apply, hunion, Finset.card_union_of_disjoint hdisj]
  have hbij : (Finset.univ.filter fun r : Fin (n - i) ↦
      restrictRowsByCompl X hXc M r j = true).card =
      (Xᶜ.filter fun s ↦ M s j = true).card := by
    refine Finset.card_bij (fun r _ ↦ (Xᶜ.orderIsoOfFin hXc r).1) ?_ ?_ ?_
    · intro r hr
      exact Finset.mem_filter.mpr
        ⟨(Xᶜ.orderIsoOfFin hXc r).2, (Finset.mem_filter.mp hr).2⟩
    · intro r₁ _ r₂ _ h
      exact (Xᶜ.orderIsoOfFin hXc).injective (Subtype.ext h)
    · intro s hs
      rcases Finset.mem_filter.mp hs with ⟨hsc, hMs⟩
      refine ⟨(Xᶜ.orderIsoOfFin hXc).symm ⟨s, hsc⟩, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        change M (Xᶜ.orderIsoOfFin hXc ((Xᶜ.orderIsoOfFin hXc).symm ⟨s, hsc⟩)).1 j = true
        rw [OrderIso.apply_symm_apply]
        exact hMs
      · rw [OrderIso.apply_symm_apply]
  rw [colSums_apply, hbij, hcol, Nat.add_sub_cancel_left]

private lemma displayingSamples_restrictRowsByCompl {n k i : ℕ} {X : Finset (Fin n)}
    (hXc : Xᶜ.card = n - i) {M : Matrix (Fin n) (Fin k) Bool}
    (hdisp : displayingSamples M = X) :
    displayingSamples (restrictRowsByCompl X hXc M) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro r hr
  rw [mem_displayingSamples_iff] at hr
  have hmem : (Xᶜ.orderIsoOfFin hXc r).1 ∈ displayingSamples M := by
    rw [mem_displayingSamples_iff]
    exact hr
  rw [hdisp] at hmem
  exact (Finset.mem_compl.mp (Xᶜ.orderIsoOfFin hXc r).2) hmem

private lemma extendRowsFromCompl_apply_of_mem {n k i : ℕ} {X : Finset (Fin n)}
    (hXc : Xᶜ.card = n - i) (M' : Matrix (Fin (n - i)) (Fin k) Bool)
    {s : Fin n} (hs : s ∈ X) (j : Fin k) :
    extendRowsFromCompl X hXc M' s j = true := by
  rw [extendRowsFromCompl, Matrix.of_apply]
  split_ifs
  rfl

private lemma extendRowsFromCompl_apply_of_notMem {n k i : ℕ} {X : Finset (Fin n)}
    (hXc : Xᶜ.card = n - i) (M' : Matrix (Fin (n - i)) (Fin k) Bool)
    {s : Fin n} (hs : s ∉ X) (j : Fin k) :
    extendRowsFromCompl X hXc M' s j =
      M' ((Xᶜ.orderIsoOfFin hXc).symm ⟨s, Finset.mem_compl.mpr hs⟩) j := by
  rw [extendRowsFromCompl, Matrix.of_apply]
  split_ifs
  rfl

private lemma displayingSamples_extendRowsFromCompl {n k i : ℕ} {X : Finset (Fin n)}
    (hXc : Xᶜ.card = n - i) {M' : Matrix (Fin (n - i)) (Fin k) Bool}
    (hdisp' : displayingSamples M' = ∅) :
    displayingSamples (extendRowsFromCompl X hXc M') = X := by
  ext s
  rw [mem_displayingSamples_iff]
  by_cases hs : s ∈ X
  · simp [extendRowsFromCompl_apply_of_mem hXc M' hs, hs]
  · simp only [extendRowsFromCompl_apply_of_notMem hXc M' hs, hs, iff_false, not_forall]
    let r := (Xᶜ.orderIsoOfFin hXc).symm ⟨s, Finset.mem_compl.mpr hs⟩
    have hr : r ∉ displayingSamples M' := by
      rw [hdisp']
      exact Finset.notMem_empty r
    rw [mem_displayingSamples_iff, not_forall] at hr
    exact hr

private lemma colSums_extendRowsFromCompl {n k i : ℕ} {X : Finset (Fin n)}
    (hXc : Xᶜ.card = n - i) {M' : Matrix (Fin (n - i)) (Fin k) Bool} (j : Fin k) :
    colSums (extendRowsFromCompl X hXc M') j = X.card + colSums M' j := by
  have hdisj : Disjoint X (Xᶜ.filter fun s ↦ extendRowsFromCompl X hXc M' s j = true) :=
    Finset.disjoint_left.mpr fun s hs hsc ↦
      (Finset.mem_compl.mp (Finset.mem_filter.mp hsc).1) hs
  have hunion : (Finset.univ.filter fun s : Fin n ↦ extendRowsFromCompl X hXc M' s j = true) =
      X ∪ (Xᶜ.filter fun s ↦ extendRowsFromCompl X hXc M' s j = true) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_compl]
    by_cases hs : s ∈ X
    · simp [extendRowsFromCompl_apply_of_mem hXc M' hs, hs]
    · simp [hs]
  have hbij : (Xᶜ.filter fun s ↦ extendRowsFromCompl X hXc M' s j = true).card =
      colSums M' j := by
    rw [colSums_apply]
    refine Finset.card_bij
      (fun s hsc ↦ (Xᶜ.orderIsoOfFin hXc).symm ⟨s, (Finset.mem_filter.mp hsc).1⟩) ?_ ?_ ?_
    · intro s hsc
      rcases Finset.mem_filter.mp hsc with ⟨hsc', hval⟩
      have hs : s ∉ X := Finset.mem_compl.mp hsc'
      rw [extendRowsFromCompl_apply_of_notMem hXc M' hs] at hval
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hval⟩
    · intro s₁ hsc₁ s₂ hsc₂ h
      exact congrArg Subtype.val ((Xᶜ.orderIsoOfFin hXc).symm.injective h)
    · intro r hr
      have hs : (Xᶜ.orderIsoOfFin hXc r).1 ∉ X :=
        Finset.mem_compl.mp (Xᶜ.orderIsoOfFin hXc r).2
      refine ⟨(Xᶜ.orderIsoOfFin hXc r).1,
        Finset.mem_filter.mpr ⟨(Xᶜ.orderIsoOfFin hXc r).2, ?_⟩, ?_⟩
      · rw [extendRowsFromCompl_apply_of_notMem hXc M' hs]
        have hsub : (⟨(Xᶜ.orderIsoOfFin hXc r).1, Finset.mem_compl.mpr hs⟩ : {x // x ∈ Xᶜ}) =
            Xᶜ.orderIsoOfFin hXc r := rfl
        rw [hsub, OrderIso.symm_apply_apply]
        exact (Finset.mem_filter.mp hr).2
      · exact OrderIso.symm_apply_apply (Xᶜ.orderIsoOfFin hXc) r
  rw [colSums_apply, hunion, Finset.card_union_of_disjoint hdisj, hbij]

private lemma card_filter_displayingSamples_eq {n k i : ℕ} {v : Fin k → ℕ}
    (hi : i ≤ n) (hiv : ∀ j, i ≤ v j) {X : Finset (Fin n)} (hX : X.card = i) :
    ((configsWithIncidence n k v i).filter fun M ↦ displayingSamples M = X).card =
      (configsWithIncidence (n - i) k (fun j ↦ v j - i) 0).card := by
  have hcard : Fintype.card (Fin n) = n - i + i := by
    rw [Fintype.card_fin, Nat.sub_add_cancel hi]
  have hXc : Xᶜ.card = n - i := by
    rw [Finset.card_compl, hcard, hX, Nat.add_sub_cancel]
  refine Finset.card_bij (fun M _ ↦ restrictRowsByCompl X hXc M) ?_ ?_ ?_
  · intro M hM
    rw [Finset.mem_filter, mem_configsWithIncidence_iff] at hM
    rcases hM with ⟨⟨hcol, _⟩, hdisp⟩
    rw [mem_configsWithIncidence_iff]
    refine ⟨funext fun j ↦ ?_, ?_⟩
    · rw [colSums_restrictRowsByCompl hXc hdisp j, hcol, hX]
    · rw [incidenceStat_def, displayingSamples_restrictRowsByCompl hXc hdisp, Finset.card_empty]
  · intro M₁ hM₁ M₂ hM₂ h
    rw [Finset.mem_filter] at hM₁ hM₂
    ext s j
    by_cases hs : s ∈ X
    · have h1 : M₁ s j = true := by
        rw [← hM₁.2, mem_displayingSamples_iff] at hs
        exact hs j
      have h2 : M₂ s j = true := by
        rw [← hM₂.2, mem_displayingSamples_iff] at hs
        exact hs j
      rw [h1, h2]
    · have hs' : s ∈ Xᶜ := Finset.mem_compl.mpr hs
      let r := (Xᶜ.orderIsoOfFin hXc).symm ⟨s, hs'⟩
      have hr := congrFun (congrFun h r) j
      change M₁ (Xᶜ.orderIsoOfFin hXc r).1 j = M₂ (Xᶜ.orderIsoOfFin hXc r).1 j at hr
      rw [OrderIso.apply_symm_apply] at hr
      exact hr
  · intro M' hM'
    rw [mem_configsWithIncidence_iff, incidenceStat_def, Finset.card_eq_zero] at hM'
    rcases hM' with ⟨hcol', hdisp'⟩
    have hdisp : displayingSamples (extendRowsFromCompl X hXc M') = X :=
      displayingSamples_extendRowsFromCompl hXc hdisp'
    refine ⟨extendRowsFromCompl X hXc M', ?_, ?_⟩
    · rw [Finset.mem_filter, mem_configsWithIncidence_iff]
      refine ⟨⟨funext fun j ↦ ?_, ?_⟩, hdisp⟩
      · rw [colSums_extendRowsFromCompl hXc j, hX, hcol', Nat.add_sub_cancel' (hiv j)]
      · rw [incidenceStat_def, hdisp, hX]
    · ext r j
      have hr : (Xᶜ.orderIsoOfFin hXc r).1 ∉ X :=
        Finset.mem_compl.mp (Xᶜ.orderIsoOfFin hXc r).2
      change extendRowsFromCompl X hXc M' (Xᶜ.orderIsoOfFin hXc r).1 j = M' r j
      rw [extendRowsFromCompl_apply_of_notMem hXc M' hr]
      have hsub : (⟨(Xᶜ.orderIsoOfFin hXc r).1, Finset.mem_compl.mpr hr⟩ : {x // x ∈ Xᶜ}) =
          Xᶜ.orderIsoOfFin hXc r := rfl
      rw [hsub, OrderIso.symm_apply_apply]

/-- Counting configurations with column sums `v` and exact incidence `i` via partitioning by the
`i`-element displaying sample set `X`. -/
theorem card_configsWithIncidence_eq_choose_mul_emptyInterCount {n k i : ℕ} {v : Fin k → ℕ}
    (hi : i ≤ n) (hiv : ∀ j, i ≤ v j) :
    ((configsWithIncidence n k v i).card : ℤ) =
      (n.choose i : ℤ) * emptyInterCount (n - i) k (fun j ↦ v j - i) := by
  have hpart : (configsWithIncidence n k v i).card =
      ∑ X ∈ (Finset.univ : Finset (Fin n)).powersetCard i,
        ((configsWithIncidence n k v i).filter fun M ↦ displayingSamples M = X).card := by
    refine Finset.card_eq_sum_card_fiberwise fun M hM ↦ ?_
    rw [Finset.mem_coe, mem_configsWithIncidence_iff] at hM
    rw [Finset.mem_coe, Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, by rw [← incidenceStat_def, hM.2]⟩
  have hsum : (configsWithIncidence n k v i).card =
      n.choose i * (configsWithIncidence (n - i) k (fun j ↦ v j - i) 0).card := by
    rw [hpart]
    have hcongr : ∑ X ∈ (Finset.univ : Finset (Fin n)).powersetCard i,
          ((configsWithIncidence n k v i).filter fun M ↦ displayingSamples M = X).card =
        ∑ _X ∈ (Finset.univ : Finset (Fin n)).powersetCard i,
          (configsWithIncidence (n - i) k (fun j ↦ v j - i) 0).card := by
      refine Finset.sum_congr rfl fun X hX ↦ ?_
      rw [Finset.mem_powersetCard] at hX
      exact card_filter_displayingSamples_eq hi hiv hX.2
    rw [hcongr, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
  rw [hsum, Nat.cast_mul, emptyInterCount_eq_card_configs]

/-- If `v_j < i` for some feature `j`, no binary configuration can have column sums `v` and
incidence `i`. -/
theorem card_configsWithIncidence_eq_zero_of_lt {n k i : ℕ} {v : Fin k → ℕ}
    (h : ∃ j, v j < i) :
    (configsWithIncidence n k v i).card = 0 := by
  rcases h with ⟨j, hj⟩
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro M hM
  rw [mem_configsWithIncidence_iff] at hM
  have hle : incidenceStat M ≤ colSums M j := incidenceStat_le_colSum M j
  rw [hM.1, hM.2] at hle
  omega

/-- Closed alternating-sum formula for the number of `n × k` binary configurations with column
sums `v` and incidence `i`. -/
theorem card_configsWithIncidence_formula (n k i : ℕ) (v : Fin k → ℕ) :
    ((configsWithIncidence n k v i).card : ℤ) =
      (n.choose i : ℤ) *
        ∑ m ∈ Finset.Iic (n - i), (-1 : ℤ) ^ (n - i + m) * ((n - i).choose m : ℤ) *
          ∏ j : Fin k, intChoose m ((n : ℤ) - v j) := by
  by_cases hin : i ≤ n
  · by_cases hiv : ∀ j, i ≤ v j
    · rw [card_configsWithIncidence_eq_choose_mul_emptyInterCount hin hiv, emptyInterCount_eq_sum]
      congr 1
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      congr 1
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hsub : ((n - i : ℕ) : ℤ) - ((v j - i : ℕ) : ℤ) = (n : ℤ) - v j := by
        have hvj : i ≤ v j := hiv j
        omega
      rw [hsub]
    · push Not at hiv
      rw [card_configsWithIncidence_eq_zero_of_lt hiv, Nat.cast_zero, eq_comm, mul_eq_zero]
      right
      rcases hiv with ⟨j₀, hj₀⟩
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      rw [Finset.mem_Iic] at hm
      have hprod0 : ∏ j : Fin k, intChoose m ((n : ℤ) - v j) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
        exact intChoose_eq_zero_of_lt (Int.natCast_nonneg m) (by omega)
      rw [hprod0, mul_zero]
  · have hni : n < i := Nat.lt_of_not_ge hin
    have hempty : configsWithIncidence n k v i = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro M hM
      rw [mem_configsWithIncidence_iff] at hM
      have hle : incidenceStat M ≤ n := incidenceStat_le_rows M
      omega
    rw [hempty, Finset.card_empty, Nat.cast_zero, Nat.choose_eq_zero_of_lt hni, Nat.cast_zero,
      zero_mul]

/-- Natural-number binomial alternating-sum formula for the number of `n × k` binary
configurations with column sums `v` and incidence `i`, assuming `v_j ≤ n` for all `j`. -/
theorem card_configsWithIncidence_formula_nat {n k i : ℕ} {v : Fin k → ℕ}
    (hv : ∀ j, v j ≤ n) :
    ((configsWithIncidence n k v i).card : ℤ) =
      (n.choose i : ℤ) *
        ∑ m ∈ Finset.Iic (n - i), (-1 : ℤ) ^ (n - i + m) * ((n - i).choose m : ℤ) *
          ∏ j : Fin k, ((m.choose (n - v j) : ℕ) : ℤ) := by
  rw [card_configsWithIncidence_formula]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [← Int.ofNat_sub (hv j), intChoose_natCast]

/-! ### Fixed-marginal null model and incidence PMF -/

/-- The uniform null-model probability mass function over `n × k` binary configuration
matrices with prescribed column sums `v`. -/
noncomputable def nullConfigPMF (n k : ℕ) (v : Fin k → ℕ) (hv : ∀ j, v j ≤ n) :
    PMF (Matrix (Fin n) (Fin k) Bool) :=
  PMF.ofFinset
    (fun M ↦ if M ∈ fixedColSumsConfigs n k v then
      ((fixedColSumsConfigs n k v).card : ℝ≥0∞)⁻¹ else 0)
    (fixedColSumsConfigs n k v)
    (by
      have hne : (fixedColSumsConfigs n k v).Nonempty := fixedColSumsConfigs_nonempty n k v hv
      have hpos : 0 < (fixedColSumsConfigs n k v).card := Finset.card_pos.mpr hne
      have hne0 : ((fixedColSumsConfigs n k v).card : ℝ≥0∞) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos)
      have htop : ((fixedColSumsConfigs n k v).card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
      rw [Finset.sum_congr rfl (fun M hM ↦ ite_eq_left_iff.mpr fun h ↦ absurd hM h),
        Finset.sum_const, nsmul_eq_mul, ENNReal.mul_inv_cancel hne0 htop])
    (fun M hM ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hM)

@[simp]
theorem nullConfigPMF_apply (n k : ℕ) (v : Fin k → ℕ) (hv : ∀ j, v j ≤ n)
    (M : Matrix (Fin n) (Fin k) Bool) :
    nullConfigPMF n k v hv M =
      if M ∈ fixedColSumsConfigs n k v then
        ((fixedColSumsConfigs n k v).card : ℝ≥0∞)⁻¹
      else 0 :=
  rfl

@[simp]
theorem support_nullConfigPMF (n k : ℕ) (v : Fin k → ℕ) (hv : ∀ j, v j ≤ n) :
    (nullConfigPMF n k v hv).support =
      (fixedColSumsConfigs n k v : Set (Matrix (Fin n) (Fin k) Bool)) := by
  ext M
  simp only [PMF.mem_support_iff, nullConfigPMF_apply, Finset.mem_coe]
  by_cases hM : M ∈ fixedColSumsConfigs n k v
  · simp [hM, ENNReal.natCast_ne_top]
  · simp [hM]

/-- The probability mass function of the incidence statistic `I` under the fixed-marginal null
model `nullConfigPMF n k v hv`. -/
noncomputable def incidencePMF (n k : ℕ) (v : Fin k → ℕ) (hv : ∀ j, v j ≤ n) : PMF ℕ :=
  (nullConfigPMF n k v hv).map incidenceStat

/-- Under the null model, the column sums equal `v` almost surely. -/
theorem nullConfigPMF_colSums_ae_eq (n k : ℕ) (v : Fin k → ℕ) (hv : ∀ j, v j ≤ n) :
    ∀ᵐ M ∂(nullConfigPMF n k v hv).toMeasure, colSums M = v := by
  rw [MeasureTheory.ae_iff]
  have hmeas : MeasurableSet {M : Matrix (Fin n) (Fin k) Bool | colSums M ≠ v} :=
    MeasurableSet.of_discrete
  rw [PMF.toMeasure_apply_eq_zero_iff _ hmeas, support_nullConfigPMF]
  rw [Set.disjoint_left]
  intro M hM hne
  rw [Finset.mem_coe, mem_fixedColSumsConfigs_iff] at hM
  exact hne hM

private theorem incidencePMF_apply_ennreal (n k : ℕ) (v : Fin k → ℕ) (hv : ∀ j, v j ≤ n)
    (i : ℕ) :
    incidencePMF n k v hv i =
      ((configsWithIncidence n k v i).card : ℝ≥0∞) /
        (∏ j : Fin k, (n.choose (v j) : ℝ≥0∞)) := by
  classical
  rw [incidencePMF, PMF.map_apply, tsum_fintype]
  have hterm (M : Matrix (Fin n) (Fin k) Bool) :
      (if i = incidenceStat M then nullConfigPMF n k v hv M else 0) =
        if M ∈ configsWithIncidence n k v i then
          ((fixedColSumsConfigs n k v).card : ℝ≥0∞)⁻¹
        else 0 := by
    by_cases hM : colSums M = v <;> by_cases hi : incidenceStat M = i
    · have hi' : i = incidenceStat M := hi.symm
      simp [hM, hi']
    · have hi' : i ≠ incidenceStat M := Ne.symm hi
      simp [hi, hi']
    · simp [hM]
    · have hi' : i ≠ incidenceStat M := Ne.symm hi
      simp [hM, hi']
  refine Eq.trans (Finset.sum_congr rfl fun M _ ↦ by convert hterm M) ?_
  rw [← Finset.sum_filter, Finset.filter_univ_mem, Finset.sum_const, nsmul_eq_mul,
    div_eq_mul_inv, card_fixedColSumsConfigs]
  push_cast
  rfl

/-- Probability mass `p(I = i)` as the ratio of favorable to total fixed-marginal configurations. -/
theorem incidencePMF_apply_eq_div (n k : ℕ) (v : Fin k → ℕ) (hv : ∀ j, v j ≤ n) (i : ℕ) :
    (incidencePMF n k v hv i).toReal =
      ((configsWithIncidence n k v i).card : ℝ) / (∏ j : Fin k, (n.choose (v j) : ℝ)) := by
  rw [incidencePMF_apply_ennreal, ENNReal.toReal_div, ENNReal.toReal_natCast]
  congr 1
  rw [ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ENNReal.toReal_natCast _

/-- If `v_j < i` for some feature `j`, the null-model probability `p(I = i)` vanishes. -/
theorem incidencePMF_apply_eq_zero_of_lt {n k i : ℕ} {v : Fin k → ℕ}
    (hv : ∀ j, v j ≤ n) (h : ∃ j, v j < i) :
    incidencePMF n k v hv i = 0 := by
  rw [incidencePMF_apply_ennreal, card_configsWithIncidence_eq_zero_of_lt h, Nat.cast_zero,
    ENNReal.zero_div]

/-- Closed alternating-sum formula for the null-model PMF `p(I = i)` of the incidence
statistic. -/
theorem incidencePMF_formula (n k : ℕ) (v : Fin k → ℕ) (hv : ∀ j, v j ≤ n) (i : ℕ) :
    (incidencePMF n k v hv i).toReal =
      ((n.choose i : ℝ) *
        ∑ m ∈ Finset.Iic (n - i), (-1 : ℝ) ^ (n - i + m) * ((n - i).choose m : ℝ) *
          ∏ j : Fin k, (m.choose (n - v j) : ℝ)) /
        (∏ j : Fin k, (n.choose (v j) : ℝ)) := by
  rw [incidencePMF_apply_eq_div]
  have hcast := congrArg (Int.cast : ℤ → ℝ) (card_configsWithIncidence_formula_nat hv (i := i))
  push_cast at hcast
  rw [hcast]

/-- Exact rational expression for the null-model PMF `p(I = i)`. -/
def incidencePMFRat (n k : ℕ) (v : Fin k → ℕ) (i : ℕ) : ℚ :=
  ((n.choose i : ℚ) *
    ∑ m ∈ Finset.Iic (n - i), (-1 : ℚ) ^ (n - i + m) * ((n - i).choose m : ℚ) *
      ∏ j : Fin k, (intChoose m ((n : ℤ) - v j) : ℚ)) /
    (∏ j : Fin k, (n.choose (v j) : ℚ))

theorem incidencePMFRat_def (n k : ℕ) (v : Fin k → ℕ) (i : ℕ) :
    incidencePMFRat n k v i =
      ((n.choose i : ℚ) *
        ∑ m ∈ Finset.Iic (n - i), (-1 : ℚ) ^ (n - i + m) * ((n - i).choose m : ℚ) *
          ∏ j : Fin k, (intChoose m ((n : ℤ) - v j) : ℚ)) /
        (∏ j : Fin k, (n.choose (v j) : ℚ)) :=
  rfl

theorem incidencePMFRat_eq_nat {n k : ℕ} {v : Fin k → ℕ} (hv : ∀ j, v j ≤ n) (i : ℕ) :
    incidencePMFRat n k v i =
      ((n.choose i : ℚ) *
        ∑ m ∈ Finset.Iic (n - i), (-1 : ℚ) ^ (n - i + m) * ((n - i).choose m : ℚ) *
          ∏ j : Fin k, (m.choose (n - v j) : ℚ)) /
        (∏ j : Fin k, (n.choose (v j) : ℚ)) := by
  simp only [incidencePMFRat_def]
  congr 2
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [← Int.ofNat_sub (hv j), intChoose_natCast, Int.cast_natCast]

/-- Express `incidencePMFRat` as the ratio of favorable configurations to total fixed-marginal
configurations in `ℚ`. -/
theorem incidencePMFRat_eq_div (n k : ℕ) (v : Fin k → ℕ) (i : ℕ) :
    incidencePMFRat n k v i =
      ((configsWithIncidence n k v i).card : ℚ) / (∏ j : Fin k, (n.choose (v j) : ℚ)) := by
  rw [incidencePMFRat_def]
  have hcast := congrArg (Int.cast : ℤ → ℚ) (card_configsWithIncidence_formula n k i v)
  push_cast at hcast
  rw [hcast]

/-- The real-valued null-model PMF coincides with the coercion of `incidencePMFRat`. -/
theorem incidencePMF_toReal_eq_rat (n k : ℕ) (v : Fin k → ℕ) (hv : ∀ j, v j ≤ n) (i : ℕ) :
    (incidencePMF n k v hv i).toReal = (incidencePMFRat n k v i : ℝ) := by
  rw [incidencePMF_formula, incidencePMFRat_eq_nat hv]
  push_cast
  rfl

/-! ### Concrete 4 × 3 benchmark verification -/

theorem exampleColSums3_le_four : ∀ j : Fin 3, exampleColSums3 j ≤ 4 := by
  decide

theorem example_emptyInterCount_val :
    emptyInterCount 4 3 exampleColSums3 = 12 := by
  rw [emptyInterCount_eq_sum_nat exampleColSums3_le_four]
  decide

theorem example_configsWithIncidence_card_zero :
    (configsWithIncidence 4 3 exampleColSums3 0).card = 12 := by
  apply (Nat.cast_inj (R := ℤ)).mp
  rw [card_configsWithIncidence_formula_nat exampleColSums3_le_four]
  decide

theorem example_configsWithIncidence_card_one :
    (configsWithIncidence 4 3 exampleColSums3 1).card = 60 := by
  apply (Nat.cast_inj (R := ℤ)).mp
  rw [card_configsWithIncidence_formula_nat exampleColSums3_le_four]
  decide

theorem example_configsWithIncidence_card_two :
    (configsWithIncidence 4 3 exampleColSums3 2).card = 24 := by
  apply (Nat.cast_inj (R := ℤ)).mp
  rw [card_configsWithIncidence_formula_nat exampleColSums3_le_four]
  decide

theorem example_configsWithIncidence_card_three :
    (configsWithIncidence 4 3 exampleColSums3 3).card = 0 := by
  exact card_configsWithIncidence_eq_zero_of_lt ⟨1, by decide⟩

private lemma prod_choose_exampleColSums3 :
    (∏ j : Fin 3, (Nat.choose 4 (exampleColSums3 j) : ℚ)) = 96 := by
  have hnat : (∏ j : Fin 3, Nat.choose 4 (exampleColSums3 j)) = 96 := by
    rw [Fin.prod_univ_three]
    decide
  exact_mod_cast hnat

theorem example_incidencePMFRat_zero :
    incidencePMFRat 4 3 exampleColSums3 0 = 1 / 8 := by
  rw [incidencePMFRat_eq_div, example_configsWithIncidence_card_zero, prod_choose_exampleColSums3]
  norm_num

theorem example_incidencePMFRat_one :
    incidencePMFRat 4 3 exampleColSums3 1 = 5 / 8 := by
  rw [incidencePMFRat_eq_div, example_configsWithIncidence_card_one, prod_choose_exampleColSums3]
  norm_num

theorem example_incidencePMFRat_two :
    incidencePMFRat 4 3 exampleColSums3 2 = 1 / 4 := by
  rw [incidencePMFRat_eq_div, example_configsWithIncidence_card_two, prod_choose_exampleColSums3]
  norm_num

theorem example_incidencePMFRat_three :
    incidencePMFRat 4 3 exampleColSums3 3 = 0 := by
  rw [incidencePMFRat_eq_div, example_configsWithIncidence_card_three, prod_choose_exampleColSums3]
  norm_num

end Papers.arxiv_2109_13876
