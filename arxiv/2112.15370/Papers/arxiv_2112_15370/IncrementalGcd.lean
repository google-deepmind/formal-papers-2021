module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hoon Hong, Jing Yang, "Subresultant of
   several univariate polynomials", arXiv:2112.15370 (v4), https://arxiv.org/abs/2112.15370.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_15370.Defs
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.RingTheory.Polynomial.Content

import Mathlib.Algebra.BigOperators.Fin

/-!
# Incremental GCD Chain, Cofactors, and Cofactor Degrees

This module formalizes the incremental GCD chain, incremental cofactors, and incremental cofactor
degree vector from Hoon Hong and Jing Yang, *Subresultant of several univariate polynomials*
(`arXiv:2112.15370v4`), under standard Lean axioms:

- **Incremental GCDs and cofactors**: `incrementalGcd` ($G_i = \gcd(F_0, \dots, F_i)$ normalized
  to be monic when $F_0 \ne 0$), `polyTupleGcd` ($\gcd(F_0, \dots, F_t)$), `incrementalCofactor`
  ($C_i = G_i / G_{i+1}$), and `icdeg` ($\mathrm{icdeg}(F)_i = \deg C_i$).
- **Structural API**: monicity, nonvanishing, divisibility along the chain, uniqueness from
  monicity and common-divisor characterization, degree antitonicity, prefix-sum telescoping
  identities, coprimality of $C_i$ with $F_{i+1} / G_{i+1}$, and nonnegativity of
  `deltaZero F (icdeg F)`.

## Main declarations

- `Papers.arxiv_2112_15370.incrementalGcd`, `Papers.arxiv_2112_15370.polyTupleGcd`,
  `Papers.arxiv_2112_15370.incrementalCofactor`, `Papers.arxiv_2112_15370.icdeg`:
  incremental monic GCD chain, tuple GCD, incremental cofactors, and cofactor degree vector.
- `Papers.arxiv_2112_15370.incrementalGcd_zero_eq`,
  `Papers.arxiv_2112_15370.incrementalGcd_zero`, `Papers.arxiv_2112_15370.incrementalGcd_succ`,
  `Papers.arxiv_2112_15370.incrementalGcd_monic`,
  `Papers.arxiv_2112_15370.incrementalGcd_ne_zero`,
  `Papers.arxiv_2112_15370.polyTupleGcd_monic`,
  `Papers.arxiv_2112_15370.polyTupleGcd_ne_zero`,
  `Papers.arxiv_2112_15370.incrementalGcd_dvd`, `Papers.arxiv_2112_15370.dvd_incrementalGcd`,
  `Papers.arxiv_2112_15370.polyTupleGcd_dvd`, `Papers.arxiv_2112_15370.dvd_polyTupleGcd`,
  `Papers.arxiv_2112_15370.incrementalGcd_eq_of_monic`,
  `Papers.arxiv_2112_15370.incrementalGcd_mul_incrementalCofactor`,
  `Papers.arxiv_2112_15370.incrementalCofactor_monic`,
  `Papers.arxiv_2112_15370.incrementalCofactor_ne_zero`,
  `Papers.arxiv_2112_15370.natDegree_incrementalGcd_antitone`,
  `Papers.arxiv_2112_15370.natDegree_incrementalGcd_zero`,
  `Papers.arxiv_2112_15370.icdeg_eq_sub`,
  `Papers.arxiv_2112_15370.sum_icdeg_prefix_add_natDegree`,
  `Papers.arxiv_2112_15370.sum_icdeg_eq`, `Papers.arxiv_2112_15370.sum_icdeg_le`,
  `Papers.arxiv_2112_15370.isCoprime_incrementalCofactor_div`,
  `Papers.arxiv_2112_15370.deltaZero_icdeg_nonneg`: structural API for incremental GCDs,
  cofactors, and cofactor degrees.

## Source correspondence

- Specification file: `paper.tex` (`arXiv:2112.15370v4`)
- : parametric GCD application section.
- : `incrementalGcd`, `polyTupleGcd`, `incrementalCofactor`, `icdeg`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Polynomial

namespace Papers.arxiv_2112_15370

/-! ### Incremental GCD, cofactors, and cofactor degrees -/

/-- The sequence of monic incremental GCDs $G_i = \gcd(F_0, \dots, F_i)$ of a polynomial tuple
$F = (F_0, \dots, F_t)$ over a field $K$, normalized so that $G_0$ is the monic normalization
of $F_0$ and $G_{i+1} = \gcd(G_i, F_{i+1})$. -/
noncomputable def incrementalGcd {K : Type*} [Field K] {t : ℕ}
    (F : Fin (t + 1) → K[X]) : Fin (t + 1) → K[X] := by
  classical
  exact Fin.induction (motive := fun _ ↦ K[X]) (normalize (F 0))
    (fun i g ↦ GCDMonoid.gcd g (F i.succ))

/-- The monic greatest common divisor $\gcd(F_0, \dots, F_t)$ of a polynomial tuple $F$, defined
as the final entry `incrementalGcd F (Fin.last t)`. -/
noncomputable def polyTupleGcd {K : Type*} [Field K] {t : ℕ}
    (F : Fin (t + 1) → K[X]) : K[X] :=
  incrementalGcd F (Fin.last t)

/-- Definitional unfolding of `polyTupleGcd`. -/
theorem polyTupleGcd_def {K : Type*} [Field K] {t : ℕ} (F : Fin (t + 1) → K[X]) :
    polyTupleGcd F = incrementalGcd F (Fin.last t) := by
  rfl

/-- The $i$-th incremental cofactor $C_i = G_i / G_{i+1}$ along the incremental GCD chain of
$F = (F_0, \dots, F_t)$. -/
noncomputable def incrementalCofactor {K : Type*} [Field K] {t : ℕ}
    (F : Fin (t + 1) → K[X]) (i : Fin t) : K[X] :=
  incrementalGcd F i.castSucc / incrementalGcd F i.succ

/-- Definitional unfolding of `incrementalCofactor`. -/
theorem incrementalCofactor_def {K : Type*} [Field K] {t : ℕ}
    (F : Fin (t + 1) → K[X]) (i : Fin t) :
    incrementalCofactor F i = incrementalGcd F i.castSucc / incrementalGcd F i.succ := by
  rfl

/-- The incremental cofactor degree tuple $\mathrm{icdeg}(F) = (\deg C_1, \dots, \deg C_t)$ of a
polynomial tuple $F = (F_0, \dots, F_t)$. -/
noncomputable def icdeg {K : Type*} [Field K] {t : ℕ}
    (F : Fin (t + 1) → K[X]) : Fin t → ℕ :=
  fun i ↦ (incrementalCofactor F i).natDegree

/-- Definitional unfolding of `icdeg`. -/
theorem icdeg_def {K : Type*} [Field K] {t : ℕ} (F : Fin (t + 1) → K[X]) :
    icdeg F = fun i ↦ (incrementalCofactor F i).natDegree := by
  rfl

/-- Pointwise evaluation of `icdeg`. -/
theorem icdeg_apply {K : Type*} [Field K] {t : ℕ} (F : Fin (t + 1) → K[X]) (i : Fin t) :
    icdeg F i = (incrementalCofactor F i).natDegree := by
  rfl

private lemma polynomial_normalize_eq {K : Type*} [Field K] [DecidableEq K] (p : K[X]) :
    normalize p = p * Polynomial.C p.leadingCoeff⁻¹ := by
  by_cases hp : p = 0
  · simp [hp]
  · rw [normalize_apply, Polynomial.coe_normUnit_of_ne_zero hp]

/-- Explicit leading-coefficient inverse formula for the initial entry `incrementalGcd F 0`. -/
theorem incrementalGcd_zero_eq {K : Type*} [Field K] {t : ℕ} (F : Fin (t + 1) → K[X]) :
    incrementalGcd F 0 = F 0 * Polynomial.C (F 0).leadingCoeff⁻¹ := by
  classical
  dsimp [incrementalGcd]
  rw [polynomial_normalize_eq]

/-- Characterization of `incrementalGcd F 0` as `normalize (F 0)` given decidable equality. -/
theorem incrementalGcd_zero {K : Type*} [Field K] [DecidableEq K] {t : ℕ}
    (F : Fin (t + 1) → K[X]) :
    incrementalGcd F 0 = normalize (F 0) := by
  rw [incrementalGcd_zero_eq, polynomial_normalize_eq]

/-- Recursive step characterization of `incrementalGcd` as `GCDMonoid.gcd` given decidable
equality. -/
theorem incrementalGcd_succ {K : Type*} [Field K] [DecidableEq K] {t : ℕ}
    (F : Fin (t + 1) → K[X]) (i : Fin t) :
    incrementalGcd F i.succ = GCDMonoid.gcd (incrementalGcd F i.castSucc) (F i.succ) := by
  dsimp [incrementalGcd]
  have hdec : Classical.decEq K = ‹DecidableEq K› := Subsingleton.elim _ _
  congr!

/-- Each entry `incrementalGcd F i` is monic whenever $F_0 \ne 0$. -/
theorem incrementalGcd_monic {K : Type*} [Field K] {t : ℕ}
    (F : Fin (t + 1) → K[X]) (hF₀ : F 0 ≠ 0) (i : Fin (t + 1)) :
    (incrementalGcd F i).Monic := by
  classical
  induction i using Fin.induction with
  | zero =>
    rw [incrementalGcd_zero]
    exact Polynomial.monic_normalize hF₀
  | succ i ih =>
    rw [incrementalGcd_succ]
    have hne : GCDMonoid.gcd (incrementalGcd F i.castSucc) (F i.succ) ≠ 0 := by
      intro h0
      rw [gcd_eq_zero_iff] at h0
      exact ih.ne_zero h0.1
    rw [← normalize_gcd (incrementalGcd F i.castSucc) (F i.succ)]
    exact Polynomial.monic_normalize hne

/-- Each entry `incrementalGcd F i` is nonzero whenever $F_0 \ne 0$. -/
theorem incrementalGcd_ne_zero {K : Type*} [Field K] {t : ℕ}
    (F : Fin (t + 1) → K[X]) (hF₀ : F 0 ≠ 0) (i : Fin (t + 1)) :
    incrementalGcd F i ≠ 0 :=
  (incrementalGcd_monic F hF₀ i).ne_zero

/-- The tuple GCD `polyTupleGcd F` is monic whenever $F_0 \ne 0$. -/
theorem polyTupleGcd_monic {K : Type*} [Field K] {t : ℕ}
    (F : Fin (t + 1) → K[X]) (hF₀ : F 0 ≠ 0) :
    (polyTupleGcd F).Monic :=
  incrementalGcd_monic F hF₀ (Fin.last t)

/-- The tuple GCD `polyTupleGcd F` is nonzero whenever $F_0 \ne 0$. -/
theorem polyTupleGcd_ne_zero {K : Type*} [Field K] {t : ℕ}
    (F : Fin (t + 1) → K[X]) (hF₀ : F 0 ≠ 0) :
    polyTupleGcd F ≠ 0 :=
  (polyTupleGcd_monic F hF₀).ne_zero

/-- Each `incrementalGcd F i.succ` divides `incrementalGcd F i.castSucc`. -/
theorem incrementalGcd_succ_dvd {K : Type*} [Field K] {t : ℕ}
    (F : Fin (t + 1) → K[X]) (i : Fin t) :
    incrementalGcd F i.succ ∣ incrementalGcd F i.castSucc := by
  classical
  rw [incrementalGcd_succ]
  exact GCDMonoid.gcd_dvd_left _ _

/-- Each `incrementalGcd F i.succ` divides $F_{i+1}$. -/
theorem incrementalGcd_dvd_succ_poly {K : Type*} [Field K] {t : ℕ}
    (F : Fin (t + 1) → K[X]) (i : Fin t) :
    incrementalGcd F i.succ ∣ F i.succ := by
  classical
  rw [incrementalGcd_succ]
  exact GCDMonoid.gcd_dvd_right _ _

/-- Monotonicity with respect to divisibility along the incremental GCD chain. -/
theorem incrementalGcd_dvd_of_le {K : Type*} [Field K] {t : ℕ}
    (F : Fin (t + 1) → K[X]) {j i : Fin (t + 1)} (hji : j ≤ i) :
    incrementalGcd F i ∣ incrementalGcd F j := by
  induction i using Fin.induction with
  | zero =>
    have hj : j = 0 := Fin.le_zero_iff.mp hji
    subst hj
    exact dvd_rfl
  | succ i ih =>
    rcases lt_or_eq_of_le hji with hlt | rfl
    · have hj : j ≤ i.castSucc := by
        rw [Fin.le_def, Fin.val_castSucc]
        rw [Fin.lt_def, Fin.val_succ] at hlt
        omega
      exact (incrementalGcd_succ_dvd F i).trans (ih hj)
    · exact dvd_rfl

/-- Every `incrementalGcd F i` divides $F_j$ for all $j \le i$. -/
theorem incrementalGcd_dvd {K : Type*} [Field K] {t : ℕ}
    (F : Fin (t + 1) → K[X]) {i j : Fin (t + 1)} (hji : j ≤ i) :
    incrementalGcd F i ∣ F j := by
  refine (incrementalGcd_dvd_of_le F hji).trans ?_
  refine Fin.cases ?_ (fun k ↦ ?_) j
  · classical
    rw [incrementalGcd_zero]
    exact (normalize_associated (F 0)).dvd
  · exact incrementalGcd_dvd_succ_poly F k

/-- Any polynomial dividing $F_j$ for all $j \le i$ divides `incrementalGcd F i`. -/
theorem dvd_incrementalGcd {K : Type*} [Field K] {t : ℕ}
    (F : Fin (t + 1) → K[X]) {i : Fin (t + 1)} {D : K[X]}
    (hD : ∀ j ≤ i, D ∣ F j) :
    D ∣ incrementalGcd F i := by
  classical
  induction i using Fin.induction with
  | zero =>
    rw [incrementalGcd_zero, dvd_normalize_iff]
    exact hD 0 le_rfl
  | succ i ih =>
    rw [incrementalGcd_succ]
    refine GCDMonoid.dvd_gcd ?_ (hD i.succ le_rfl)
    exact ih fun j hj ↦ hD j (hj.trans (Fin.castSucc_le_succ i))

/-- Uniqueness of `incrementalGcd F i` as the unique monic common divisor of $F_0, \dots, F_i$
divisible by every common divisor when $F_0 \ne 0$. -/
theorem incrementalGcd_eq_of_monic {K : Type*} [Field K] {t : ℕ}
    (F : Fin (t + 1) → K[X]) (hF₀ : F 0 ≠ 0) {i : Fin (t + 1)} {g : K[X]}
    (hg : g.Monic) (hdvd : ∀ j ≤ i, g ∣ F j)
    (hgreat : ∀ d : K[X], (∀ j ≤ i, d ∣ F j) → d ∣ g) :
    incrementalGcd F i = g :=
  Polynomial.eq_of_monic_of_associated (incrementalGcd_monic F hF₀ i) hg
    (associated_of_dvd_dvd (hgreat _ fun _ hj ↦ incrementalGcd_dvd F hj)
      (dvd_incrementalGcd F hdvd))

/-- The tuple GCD `polyTupleGcd F` divides every polynomial $F_j$ in the tuple. -/
theorem polyTupleGcd_dvd {K : Type*} [Field K] {t : ℕ}
    (F : Fin (t + 1) → K[X]) (j : Fin (t + 1)) :
    polyTupleGcd F ∣ F j :=
  incrementalGcd_dvd F (Fin.le_last j)

/-- Any common divisor of all polynomials $F_j$ divides `polyTupleGcd F`. -/
theorem dvd_polyTupleGcd {K : Type*} [Field K] {t : ℕ}
    (F : Fin (t + 1) → K[X]) {D : K[X]} (hD : ∀ j : Fin (t + 1), D ∣ F j) :
    D ∣ polyTupleGcd F :=
  dvd_incrementalGcd F fun j _ ↦ hD j

/-- Multiplication identity $G_{i+1} C_i = G_i$ for incremental cofactors. -/
theorem incrementalGcd_mul_incrementalCofactor {K : Type*} [Field K] {t : ℕ}
    (F : Fin (t + 1) → K[X]) (i : Fin t) :
    incrementalGcd F i.succ * incrementalCofactor F i = incrementalGcd F i.castSucc := by
  have hdvd := incrementalGcd_succ_dvd F i
  by_cases h0 : incrementalGcd F i.succ = 0
  · rw [h0, zero_mul]
    rw [h0, zero_dvd_iff] at hdvd
    exact hdvd.symm
  · rw [incrementalCofactor_def]
    exact EuclideanDomain.mul_div_cancel' h0 hdvd

/-- Each incremental cofactor $C_i$ is monic whenever $F_0 \ne 0$. -/
theorem incrementalCofactor_monic {K : Type*} [Field K] {t : ℕ}
    (F : Fin (t + 1) → K[X]) (hF₀ : F 0 ≠ 0) (i : Fin t) :
    (incrementalCofactor F i).Monic := by
  have h1 := incrementalGcd_monic F hF₀ i.succ
  have h2 := incrementalGcd_monic F hF₀ i.castSucc
  rw [← incrementalGcd_mul_incrementalCofactor F i] at h2
  exact h1.of_mul_monic_left h2

/-- Each incremental cofactor $C_i$ is nonzero whenever $F_0 \ne 0$. -/
theorem incrementalCofactor_ne_zero {K : Type*} [Field K] {t : ℕ}
    (F : Fin (t + 1) → K[X]) (hF₀ : F 0 ≠ 0) (i : Fin t) :
    incrementalCofactor F i ≠ 0 :=
  (incrementalCofactor_monic F hF₀ i).ne_zero

/-- The degree sequence $i \mapsto \deg G_i$ is antitone along the incremental GCD chain whenever
$F_0 \ne 0$. -/
theorem natDegree_incrementalGcd_antitone {K : Type*} [Field K] {t : ℕ}
    (F : Fin (t + 1) → K[X]) (hF₀ : F 0 ≠ 0) :
    Antitone (fun i ↦ (incrementalGcd F i).natDegree) := by
  intro j i hji
  exact Polynomial.natDegree_le_of_dvd (incrementalGcd_dvd_of_le F hji)
    (incrementalGcd_ne_zero F hF₀ j)

/-- Degree identity $\deg G_0 = \deg F_0$ for the initial entry of the incremental GCD chain. -/
theorem natDegree_incrementalGcd_zero {K : Type*} [Field K] {t : ℕ}
    (F : Fin (t + 1) → K[X]) :
    (incrementalGcd F 0).natDegree = (F 0).natDegree := by
  classical
  rw [incrementalGcd_zero, Polynomial.natDegree_normalize]

/-- Difference formula $\mathrm{icdeg}(F)_i = \deg G_i - \deg G_{i+1}$ whenever $F_0 \ne 0$. -/
theorem icdeg_eq_sub {K : Type*} [Field K] {t : ℕ}
    (F : Fin (t + 1) → K[X]) (hF₀ : F 0 ≠ 0) (i : Fin t) :
    icdeg F i =
      (incrementalGcd F i.castSucc).natDegree - (incrementalGcd F i.succ).natDegree := by
  have hmul := incrementalGcd_mul_incrementalCofactor F i
  have h1 := incrementalGcd_ne_zero F hF₀ i.succ
  have h2 := incrementalCofactor_ne_zero F hF₀ i
  have hdeg : (incrementalGcd F i.succ).natDegree + (incrementalCofactor F i).natDegree =
      (incrementalGcd F i.castSucc).natDegree := by
    rw [← Polynomial.natDegree_mul h1 h2, hmul]
  rw [icdeg_apply]
  omega

/-- Prefix telescoping identity $\sum_{j < k} \mathrm{icdeg}(F)_j + \deg G_k = \deg F_0$ whenever
$F_0 \ne 0$. -/
theorem sum_icdeg_prefix_add_natDegree {K : Type*} [Field K] {t : ℕ}
    (F : Fin (t + 1) → K[X]) (hF₀ : F 0 ≠ 0) (k : Fin (t + 1)) :
    (∑ j ∈ Finset.univ.filter (fun j : Fin t ↦ j.castSucc < k), icdeg F j) +
        (incrementalGcd F k).natDegree =
      (F 0).natDegree := by
  induction k using Fin.induction with
  | zero =>
    have hfilt : Finset.univ.filter (fun j : Fin t ↦ j.castSucc < 0) = ∅ := by
      ext j; simp
    rw [hfilt, Finset.sum_empty, zero_add, natDegree_incrementalGcd_zero]
  | succ i ih =>
    have hfilt :
        Finset.univ.filter (fun j : Fin t ↦ j.castSucc < i.succ) =
          insert i (Finset.univ.filter (fun j : Fin t ↦ j.castSucc < i.castSucc)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      simp only [Fin.lt_def, Fin.val_succ, Fin.val_castSucc, Fin.ext_iff]
      omega
    have hnotmem :
        i ∉ Finset.univ.filter (fun j : Fin t ↦ j.castSucc < i.castSucc) := by
      simp
    have hle := natDegree_incrementalGcd_antitone F hF₀ (Fin.castSucc_le_succ i)
    dsimp only at hle
    have hic := icdeg_eq_sub F hF₀ i
    rw [hfilt, Finset.sum_insert hnotmem]
    omega

/-- Telescoping sum identity $\sum_{i = 1}^t \mathrm{icdeg}(F)_i = \deg F_0 - \deg \gcd(F)$
whenever $F_0 \ne 0$. -/
theorem sum_icdeg_eq {K : Type*} [Field K] {t : ℕ}
    (F : Fin (t + 1) → K[X]) (hF₀ : F 0 ≠ 0) :
    ∑ i : Fin t, icdeg F i = (F 0).natDegree - (polyTupleGcd F).natDegree := by
  have h := sum_icdeg_prefix_add_natDegree F hF₀ (Fin.last t)
  have huniv : Finset.univ.filter (fun j : Fin t ↦ j.castSucc < Fin.last t) = Finset.univ := by
    ext j
    simp [Fin.castSucc_lt_last]
  rw [huniv, ← polyTupleGcd_def] at h
  omega

/-- Degree bound $|\mathrm{icdeg}(F)| \le \deg F_0$ whenever $F_0 \ne 0$. -/
theorem sum_icdeg_le {K : Type*} [Field K] {t : ℕ}
    (F : Fin (t + 1) → K[X]) (hF₀ : F 0 ≠ 0) :
    ∑ i : Fin t, icdeg F i ≤ (F 0).natDegree := by
  rw [sum_icdeg_eq F hF₀]
  exact Nat.sub_le _ _

/-- Coprimality $\gcd(C_i, F_{i+1} / G_{i+1}) = 1$ for every incremental cofactor $C_i$ whenever
$F_0 \ne 0$. -/
theorem isCoprime_incrementalCofactor_div {K : Type*} [Field K] {t : ℕ}
    (F : Fin (t + 1) → K[X]) (hF₀ : F 0 ≠ 0) (i : Fin t) :
    IsCoprime (incrementalCofactor F i) (F i.succ / incrementalGcd F i.succ) := by
  classical
  rw [incrementalCofactor_def, incrementalGcd_succ]
  refine isCoprime_div_gcd_div_gcd_of_gcd_ne_zero ?_
  rw [← incrementalGcd_succ]
  exact incrementalGcd_ne_zero F hF₀ i.succ

/-- Nonnegativity $0 \le \delta_0(F, \mathrm{icdeg}(F))$ whenever $F_0 \ne 0$. -/
theorem deltaZero_icdeg_nonneg {K : Type*} [Field K] {t : ℕ}
    (F : Fin (t + 1) → K[X]) (hF₀ : F 0 ≠ 0) :
    0 ≤ deltaZero F (icdeg F) := by
  classical
  by_cases hall : ∀ i : Fin t, icdeg F i = 0
  · have hsum0 : ∑ i : Fin t, (icdeg F i : ℤ) = 0 := by
      simp [hall]
    have h1 := le_deltaZero_one_sub_sum F (icdeg F)
    rw [hsum0, sub_zero] at h1
    omega
  · push Not at hall
    let S : Finset (Fin t) := Finset.univ.filter (fun i : Fin t ↦ icdeg F i ≠ 0)
    have hS : S.Nonempty := by
      obtain ⟨i, hi⟩ := hall
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    let i₀ : Fin t := S.min' hS
    have hi₀_mem : i₀ ∈ S := Finset.min'_mem S hS
    have hi₀_ne : icdeg F i₀ ≠ 0 := (Finset.mem_filter.mp hi₀_mem).2
    have hprev : ∀ j : Fin t, j < i₀ → icdeg F j = 0 := by
      intro j hj
      by_contra hne
      have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩
      exact (not_lt_of_ge (Finset.min'_le S j hjS)) hj
    have hsum_prev :
        ∑ j ∈ Finset.univ.filter (fun j : Fin t ↦ j.castSucc < i₀.castSucc),
          icdeg F j = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      exact hprev j (Fin.castSucc_lt_castSucc_iff.mp (Finset.mem_filter.mp hj).2)
    have he_prev : (incrementalGcd F i₀.castSucc).natDegree = (F 0).natDegree := by
      have h := sum_icdeg_prefix_add_natDegree F hF₀ i₀.castSucc
      rw [hsum_prev, zero_add] at h
      exact h
    have hFi₀_ne : F i₀.succ ≠ 0 := by
      intro h0
      have hGeq : incrementalGcd F i₀.succ = incrementalGcd F i₀.castSucc := by
        rw [incrementalGcd_succ, h0, gcd_zero_right]
        exact (incrementalGcd_monic F hF₀ i₀.castSucc).normalize_eq_self
      have hic0 : icdeg F i₀ = 0 := by
        rw [icdeg_eq_sub F hF₀ i₀, hGeq, Nat.sub_self]
      exact hi₀_ne hic0
    have hdvd_deg : (incrementalGcd F i₀.succ).natDegree ≤ (F i₀.succ).natDegree :=
      Polynomial.natDegree_le_of_dvd (incrementalGcd_dvd_succ_poly F i₀) hFi₀_ne
    have hle_succ := le_deltaZero_succ F (icdeg F) i₀
    have hic_eq : icdeg F i₀ = (F 0).natDegree - (incrementalGcd F i₀.succ).natDegree := by
      rw [icdeg_eq_sub F hF₀ i₀, he_prev]
    have hle_d0 : (incrementalGcd F i₀.succ).natDegree ≤ (F 0).natDegree := by
      have h := natDegree_incrementalGcd_antitone F hF₀ (Fin.zero_le i₀.succ)
      dsimp only at h
      rwa [natDegree_incrementalGcd_zero] at h
    omega

end Papers.arxiv_2112_15370

end
