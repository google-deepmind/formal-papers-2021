module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trung Pham, Christopher Hoyle,
   "Reliability-based topology optimization under random-field material model",
   arXiv:2112.14802v1, https://arxiv.org/abs/2112.14802. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Moments.PolynomialChaos.MultiIndex
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.RingTheory.Polynomial.Hermite.Gaussian
public import TauCeti.Probability.Distributions.Gaussian.Hermite.Pi.Parseval

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.Hermite.Orthogonality

/-!
# Stochastic Response Surface Method and Multivariate Hermite Polynomials

Formalization of Section 3.2.3 (Stochastic Response Surface Method) of Pham and Hoyle (2021),
*Reliability-based topology optimization under random-field material model* (`arXiv:2112.14802v1`),
on canonical multivariate Hermite polynomial, Gaussian `L²(γⁿ)`, and total-degree multi-index
carriers.

## Main declarations

* Multidimensional Rodrigues Hermite polynomials and multi-index factorization:
  `coordPartialDeriv`, `iterCoordPartialDeriv`, `stdGaussianKernel`, `rodriguesHermite`,
  `idxMultiplicity`, `multiHermite`, `rodriguesHermite_eq_multiHermite`, `rodriguesHermite_perm`,
  and `nonincreasingTupleEquivDeg`.
* Total-degree `p` stochastic response surface and `L²(γⁿ)` moments and chaos convergence:
  `hermiteSrs`, `card_totalDegFinset_srs`, `card_totalDegFinset_two_three`, `stdNormalPi`,
  `integral_multiHermite_mul_multiHermite`, `integral_hermiteSrs`,
  `integral_sq_hermiteSrs_sub_mean`, `srsChaosCoeff`, `hasSum_multiHermite_chaos`,
  `tendsto_hermiteSrs_Lp`, and `tsum_sq_srsChaosCoeff_mul_factorialProd`.
* Explicit `n = 2, p = 3` 10-term expansion:
  `srsBasisN2P3`, `equivTotalDegN2P3`, `srsBasisN2P3_eq_multiHermite`,
  `srsBasisN2P3_eq_rodriguesHermite`, `sum_srsBasisN2P3_eq_hermiteSrs`,
  `integral_sum_srsBasisN2P3`, and `integral_sq_sum_srsBasisN2P3_sub_mean`.
* Collocation linear systems, normal equations, 10-point unisolvence, and collinear
  non-uniqueness:
  `srsDesignMatrixN2P3`, `existsUnique_collocation_of_isUnit_det`,
  `srsDesignMatrixN2P3_gram_posDef`, `existsUnique_leastSquares_normalEq`,
  `existsUnique_leastSquares_minimizer_seventeen`, `unisolventPtsN2P3`,
  `srsDesignMatrixN2P3_unisolvent_det_ne_zero`, `collinearPtsN2P3`, and
  `srsDesignMatrixN2P3_collinear_det_eq_zero`.

## Source correspondence

Corresponds to `rbto.tex`, Section 3.2.3 (lines 175–204):
* Eq. (12): `rodriguesHermite`, `multiHermite`, `rodriguesHermite_eq_multiHermite`.
* Eq. (13): `hermiteSrs`, `nonincreasingTupleEquivDeg`, `integral_hermiteSrs`,
  `integral_sq_hermiteSrs_sub_mean`, `tendsto_hermiteSrs_Lp`.
* Eq. (14): `srsBasisN2P3`, `equivTotalDegN2P3`, `sum_srsBasisN2P3_eq_hermiteSrs`,
  `integral_sum_srsBasisN2P3`, `integral_sq_sum_srsBasisN2P3_sub_mean`.
* Collocation equations and 17-point least-squares regression: `srsDesignMatrixN2P3`,
  `existsUnique_collocation_of_isUnit_det`, `existsUnique_leastSquares_normalEq`,
  `existsUnique_leastSquares_minimizer_seventeen`, `unisolventPtsN2P3`, `collinearPtsN2P3`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_14802

open MeasureTheory PaperLib Polynomial ProbabilityTheory
open scoped BigOperators Matrix

section RodriguesHermite

/-- Directional coordinate partial derivative of `F : (Fin n → ℝ) → ℝ` along coordinate `i`
at `α`. -/
noncomputable def coordPartialDeriv {n : ℕ} (i : Fin n) (F : (Fin n → ℝ) → ℝ)
    (α : Fin n → ℝ) : ℝ :=
  deriv (fun t : ℝ ↦ F (Function.update α i t)) (α i)

/-- Definitional formula for `coordPartialDeriv`. -/
theorem coordPartialDeriv_def {n : ℕ} (i : Fin n) (F : (Fin n → ℝ) → ℝ) (α : Fin n → ℝ) :
    coordPartialDeriv i F α = deriv (fun t : ℝ ↦ F (Function.update α i t)) (α i) := by rfl

/-- Iterated coordinate partial derivative of `F : (Fin n → ℝ) → ℝ` along an index list `idx`,
applying `coordPartialDeriv` from the head of `idx` after differentiating along its tail. -/
noncomputable def iterCoordPartialDeriv {n : ℕ} :
    List (Fin n) → ((Fin n → ℝ) → ℝ) → (Fin n → ℝ) → ℝ
  | [], F, α => F α
  | i :: rest, F, α => coordPartialDeriv i (iterCoordPartialDeriv rest F) α

/-- Base case for `iterCoordPartialDeriv` on the empty index list. -/
@[simp, grind =] theorem iterCoordPartialDeriv_nil {n : ℕ} (F : (Fin n → ℝ) → ℝ)
    (α : Fin n → ℝ) : iterCoordPartialDeriv [] F α = F α := by rfl

/-- Recursive step for `iterCoordPartialDeriv` along a nonempty index list. -/
@[simp, grind =] theorem iterCoordPartialDeriv_cons {n : ℕ} (i : Fin n) (rest : List (Fin n))
    (F : (Fin n → ℝ) → ℝ) (α : Fin n → ℝ) :
    iterCoordPartialDeriv (i :: rest) F α =
      coordPartialDeriv i (iterCoordPartialDeriv rest F) α := by rfl

/-- Standard multivariate Gaussian bell kernel `exp (-(∑ j, α j ^ 2) / 2)` on `ℝⁿ`. -/
noncomputable def stdGaussianKernel {n : ℕ} (α : Fin n → ℝ) : ℝ :=
  Real.exp (-(∑ j : Fin n, α j ^ 2) / 2)

/-- Definitional formula for `stdGaussianKernel`. -/
theorem stdGaussianKernel_def {n : ℕ} (α : Fin n → ℝ) :
    stdGaussianKernel α = Real.exp (-(∑ j : Fin n, α j ^ 2) / 2) := by rfl

/-- `stdGaussianKernel` is strictly positive everywhere. -/
theorem stdGaussianKernel_pos {n : ℕ} (α : Fin n → ℝ) : 0 < stdGaussianKernel α := Real.exp_pos _

/-- `stdGaussianKernel` is everywhere nonzero. -/
theorem stdGaussianKernel_ne_zero {n : ℕ} (α : Fin n → ℝ) : stdGaussianKernel α ≠ 0 :=
  (stdGaussianKernel_pos α).ne'

/-- Product factorization of the standard multivariate Gaussian bell kernel into univariate
Gaussian factors. -/
theorem stdGaussianKernel_eq_prod {n : ℕ} (α : Fin n → ℝ) :
    stdGaussianKernel α = ∏ j : Fin n, Real.exp (-(α j ^ 2 / 2)) := by
  rw [stdGaussianKernel_def, ← Real.exp_sum]
  congr 1
  rw [Finset.sum_neg_distrib, ← Finset.sum_div, neg_div]

/-- Multidimensional Rodrigues Hermite polynomial associated to an index tuple `idx` of length
`p`: `(-1)^p exp((∑ j, α j ^ 2) / 2) ∂^p_{idx} exp(-(∑ j, α j ^ 2) / 2)`. -/
noncomputable def rodriguesHermite {n : ℕ} (idx : List (Fin n)) (α : Fin n → ℝ) : ℝ :=
  (-1 : ℝ) ^ idx.length * Real.exp ((∑ j : Fin n, α j ^ 2) / 2) *
    iterCoordPartialDeriv idx stdGaussianKernel α

/-- Definitional formula for `rodriguesHermite`. -/
theorem rodriguesHermite_def {n : ℕ} (idx : List (Fin n)) (α : Fin n → ℝ) :
    rodriguesHermite idx α =
      (-1 : ℝ) ^ idx.length * Real.exp ((∑ j : Fin n, α j ^ 2) / 2) *
        iterCoordPartialDeriv idx stdGaussianKernel α := by rfl

/-- Order-zero Rodrigues Hermite polynomial equals `1`. -/
@[simp, grind =]
theorem rodriguesHermite_nil {n : ℕ} (α : Fin n → ℝ) : rodriguesHermite [] α = 1 := by
  rw [rodriguesHermite_def, List.length_nil, pow_zero, one_mul, iterCoordPartialDeriv_nil,
    stdGaussianKernel_def, ← Real.exp_add]
  simp [neg_div]

/-- Multiplicity multi-index counting how many times each coordinate `j : Fin n` occurs in
`idx : List (Fin n)`. -/
noncomputable def idxMultiplicity {n : ℕ} : List (Fin n) → (Fin n →₀ ℕ)
  | [] => 0
  | i :: rest => Finsupp.single i 1 + idxMultiplicity rest

/-- Multiplicity multi-index of the empty index list is `0`. -/
@[simp, grind =] theorem idxMultiplicity_nil {n : ℕ} :
    idxMultiplicity ([] : List (Fin n)) = 0 := by rfl

/-- Multiplicity multi-index step on `i :: rest`. -/
@[simp, grind =] theorem idxMultiplicity_cons {n : ℕ} (i : Fin n) (rest : List (Fin n)) :
    idxMultiplicity (i :: rest) = Finsupp.single i 1 + idxMultiplicity rest := by rfl

/-- The value of `idxMultiplicity idx` at coordinate `j` is `idx.count j`. -/
@[simp, grind =] theorem idxMultiplicity_apply {n : ℕ} (idx : List (Fin n)) (j : Fin n) :
    idxMultiplicity idx j = idx.count j := by
  induction idx with
  | nil => simp
  | cons i rest ih =>
    rw [idxMultiplicity_cons, Finsupp.add_apply, Finsupp.single_apply, ih, List.count_cons]
    by_cases h : i = j
    · subst h; simp [add_comm]
    · simp [h]

/-- Total degree of `idxMultiplicity idx` equals `idx.length`. -/
@[simp, grind =] theorem idxMultiplicity_degree {n : ℕ} (idx : List (Fin n)) :
    (idxMultiplicity idx).degree = idx.length := by
  induction idx with
  | nil => simp
  | cons i rest ih =>
    rw [idxMultiplicity_cons, Finsupp.degree_eq_weight_one, map_add,
      ← Finsupp.degree_eq_weight_one, ih]
    simp [Finsupp.degree_single, add_comm]

/-- Permutation invariance of `idxMultiplicity`. -/
theorem idxMultiplicity_perm {n : ℕ} {idx₁ idx₂ : List (Fin n)} (h : idx₁.Perm idx₂) :
    idxMultiplicity idx₁ = idxMultiplicity idx₂ := by
  ext j; rw [idxMultiplicity_apply, idxMultiplicity_apply]; exact h.count_eq j

/-- Multi-index product of univariate probabilists' Hermite polynomials `∏ j, H_{k j}(α j)`. -/
noncomputable def multiHermite {n : ℕ} (k : Fin n →₀ ℕ) (α : Fin n → ℝ) : ℝ :=
  ∏ j : Fin n, aeval (α j) (hermite (k j))

/-- Definitional formula for `multiHermite`. -/
theorem multiHermite_def {n : ℕ} (k : Fin n →₀ ℕ) (α : Fin n → ℝ) :
    multiHermite k α = ∏ j : Fin n, aeval (α j) (hermite (k j)) := by rfl

/-- Degree-zero multi-index Hermite polynomial is identically `1`. -/
@[simp, grind =] theorem multiHermite_zero {n : ℕ} (α : Fin n → ℝ) :
    multiHermite (0 : Fin n →₀ ℕ) α = 1 := by simp [multiHermite_def]

private theorem hasDerivAt_hermite_mul_gaussian (m : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ aeval t (hermite m) * Real.exp (-(t ^ 2 / 2)))
      (-(aeval x (hermite (m + 1)) * Real.exp (-(x ^ 2 / 2)))) x := by
  have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
  have harg : HasDerivAt (fun t : ℝ ↦ -(t ^ 2 / 2)) (-x) x := by
    have h := (hsq.div_const 2).neg
    rwa [show -(2 * x / 2) = -x from by ring] at h
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-(t ^ 2 / 2)))
      (Real.exp (-(x ^ 2 / 2)) * (-x)) x := harg.exp
  have hmul := ((hermite m).hasDerivAt_aeval x).mul hexp
  have hval : aeval x (derivative (hermite m)) * Real.exp (-(x ^ 2 / 2)) +
      aeval x (hermite m) * (Real.exp (-(x ^ 2 / 2)) * (-x)) =
      -(aeval x (hermite (m + 1)) * Real.exp (-(x ^ 2 / 2))) := by
    rw [hermite_succ, map_sub, map_mul, aeval_X]; ring
  rwa [hval] at hmul

/-- Iterated coordinate partial derivative of `stdGaussianKernel` along any index list `idx`:
`∂^p_{idx} exp(-(∑ j, α j ^ 2) / 2) = (-1)^p multiHermite (idxMultiplicity idx) α * kernel(α)`. -/
theorem iterCoordPartialDeriv_stdGaussianKernel {n : ℕ} (idx : List (Fin n)) (α : Fin n → ℝ) :
    iterCoordPartialDeriv idx stdGaussianKernel α =
      (-1 : ℝ) ^ idx.length * multiHermite (idxMultiplicity idx) α * stdGaussianKernel α := by
  induction idx generalizing α with
  | nil => simp
  | cons i rest ih =>
    rw [iterCoordPartialDeriv_cons, coordPartialDeriv_def]
    let cH : ℝ := ∏ j ∈ Finset.univ.erase i, aeval (α j) (hermite (idxMultiplicity rest j))
    let cG : ℝ := ∏ j ∈ Finset.univ.erase i, Real.exp (-(α j ^ 2 / 2))
    let C : ℝ := (-1 : ℝ) ^ rest.length * cH * cG
    have hfun : (fun t : ℝ ↦ iterCoordPartialDeriv rest stdGaussianKernel (Function.update α i t)) =
        fun t : ℝ ↦ C * (aeval t (hermite (idxMultiplicity rest i)) * Real.exp (-(t ^ 2 / 2))) := by
      ext t
      rw [ih (Function.update α i t)]
      have hmH : multiHermite (idxMultiplicity rest) (Function.update α i t) =
          aeval t (hermite (idxMultiplicity rest i)) * cH := by
        rw [multiHermite_def, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
        exact congrArg _ (Finset.prod_congr rfl fun j hj ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])
      have hmG : stdGaussianKernel (Function.update α i t) = Real.exp (-(t ^ 2 / 2)) * cG := by
        rw [stdGaussianKernel_eq_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
          Function.update_self]
        exact congrArg _ (Finset.prod_congr rfl fun j hj ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])
      rw [hmH, hmG]; dsimp only [C]; ring
    rw [hfun, ((hasDerivAt_hermite_mul_gaussian (idxMultiplicity rest i) (α i)).const_mul C).deriv]
    have hH : multiHermite (idxMultiplicity (i :: rest)) α =
        aeval (α i) (hermite (idxMultiplicity rest i + 1)) * cH := by
      rw [multiHermite_def, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
        idxMultiplicity_cons, Finsupp.add_apply, Finsupp.single_eq_same, add_comm 1]
      exact congrArg _ (Finset.prod_congr rfl fun j hj ↦ by
        simp [(Finset.ne_of_mem_erase hj).symm])
    have hG : stdGaussianKernel α = Real.exp (-(α i ^ 2 / 2)) * cG := by
      rw [stdGaussianKernel_eq_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    rw [hH, hG, List.length_cons, pow_succ]; dsimp only [C]; ring

/-- **Rodrigues–product equivalence**: the multidimensional Rodrigues Hermite polynomial along
`idx` equals the coordinatewise product `multiHermite (idxMultiplicity idx)`. -/
theorem rodriguesHermite_eq_multiHermite {n : ℕ} (idx : List (Fin n)) (α : Fin n → ℝ) :
    rodriguesHermite idx α = multiHermite (idxMultiplicity idx) α := by
  rw [rodriguesHermite_def, iterCoordPartialDeriv_stdGaussianKernel]
  have hexp : Real.exp ((∑ j : Fin n, α j ^ 2) / 2) * stdGaussianKernel α = 1 := by
    rw [stdGaussianKernel_def, ← Real.exp_add]; simp [neg_div]
  calc
    (-1 : ℝ) ^ idx.length * Real.exp ((∑ j : Fin n, α j ^ 2) / 2) *
        ((-1 : ℝ) ^ idx.length * multiHermite (idxMultiplicity idx) α * stdGaussianKernel α)
      = ((-1 : ℝ) ^ idx.length * (-1 : ℝ) ^ idx.length) *
          (Real.exp ((∑ j : Fin n, α j ^ 2) / 2) * stdGaussianKernel α) *
          multiHermite (idxMultiplicity idx) α := by ring
    _ = 1 * 1 * multiHermite (idxMultiplicity idx) α := by
        rw [← mul_pow, show (-1 : ℝ) * (-1 : ℝ) = 1 by norm_num, one_pow, hexp]
    _ = multiHermite (idxMultiplicity idx) α := by ring

/-- Permutation invariance of `rodriguesHermite`: reordering differentiation indices leaves the
multidimensional Hermite polynomial unchanged. -/
theorem rodriguesHermite_perm {n : ℕ} {idx₁ idx₂ : List (Fin n)} (h : idx₁.Perm idx₂) :
    rodriguesHermite idx₁ = rodriguesHermite idx₂ := by
  ext α; rw [rodriguesHermite_eq_multiHermite, rodriguesHermite_eq_multiHermite,
    idxMultiplicity_perm h]

/-- Canonical nonincreasing coordinate-index tuple `i₁ ≥ i₂ ≥ ... ≥ i_d` realizing a given
multi-index `k : Fin n →₀ ℕ`. -/
def nonincreasingIdx {n : ℕ} (k : Fin n →₀ ℕ) : List (Fin n) :=
  (List.finRange n).reverse.flatMap fun i ↦ List.replicate (k i) i

/-- Definitional formula for `nonincreasingIdx`. -/
theorem nonincreasingIdx_def {n : ℕ} (k : Fin n →₀ ℕ) :
    nonincreasingIdx k = (List.finRange n).reverse.flatMap fun i ↦ List.replicate (k i) i := by rfl

/-- `nonincreasingIdx k` is sorted in nonincreasing order (`· ≥ ·`). -/
theorem pairwise_nonincreasingIdx {n : ℕ} (k : Fin n →₀ ℕ) :
    (nonincreasingIdx k).Pairwise (· ≥ ·) := by
  rw [nonincreasingIdx_def, List.pairwise_flatMap]
  refine ⟨fun i _ ↦ by simp [List.pairwise_replicate], ?_⟩
  have hrev : (List.finRange n).reverse.Pairwise (· > ·) :=
    List.pairwise_reverse.mpr (List.pairwise_lt_finRange n)
  refine hrev.imp fun {a b} hab x hx y hy ↦ ?_
  rw [List.mem_replicate] at hx hy; rw [hx.2, hy.2]; exact hab.le

/-- `idxMultiplicity` recovers `k` from `nonincreasingIdx k`. -/
@[simp, grind =] theorem idxMultiplicity_nonincreasingIdx {n : ℕ} (k : Fin n →₀ ℕ) :
    idxMultiplicity (nonincreasingIdx k) = k := by
  ext j
  rw [idxMultiplicity_apply, nonincreasingIdx_def, List.count_flatMap]
  simp only [Function.comp_def]
  have hsum : ((List.finRange n).reverse.map fun i ↦ (List.replicate (k i) i).count j).sum =
      ((List.finRange n).map fun i ↦ (List.replicate (k i) i).count j).sum := by
    rw [List.map_reverse, List.sum_reverse]
  rw [hsum]
  have hterm : ∀ i : Fin n, (List.replicate (k i) i).count j = if i = j then k j else 0 := by
    intro i; by_cases hij : i = j
    · subst hij; simp
    · simp [List.count_replicate, hij]
  simp_rw [hterm]
  rw [← Fin.sum_univ_def, Finset.sum_ite_eq' Finset.univ j (fun _ ↦ k j)]; simp

/-- Length of `nonincreasingIdx k` equals the total degree `k.degree`. -/
@[simp, grind =] theorem length_nonincreasingIdx {n : ℕ} (k : Fin n →₀ ℕ) :
    (nonincreasingIdx k).length = k.degree := by
  rw [← idxMultiplicity_degree (nonincreasingIdx k), idxMultiplicity_nonincreasingIdx]

/-- Every nonincreasing coordinate-index list equals `nonincreasingIdx (idxMultiplicity idx)`. -/
theorem nonincreasingIdx_idxMultiplicity {n : ℕ} {idx : List (Fin n)}
    (hidx : idx.Pairwise (· ≥ ·)) : nonincreasingIdx (idxMultiplicity idx) = idx := by
  have hperm : (nonincreasingIdx (idxMultiplicity idx)).Perm idx := by
    rw [List.perm_iff_count]; intro j
    rw [← idxMultiplicity_apply, idxMultiplicity_nonincreasingIdx, idxMultiplicity_apply]
  exact hperm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ ↦ le_antisymm h₂ h₁)
    (pairwise_nonincreasingIdx _) hidx

/-- Bijection between nonincreasing coordinate-index tuples of length `d` and multi-indices of
total degree `d`, explaining the summation order in the SRS expansion. -/
noncomputable def nonincreasingTupleEquivDeg (n d : ℕ) :
    {idx : List (Fin n) // idx.Pairwise (· ≥ ·) ∧ idx.length = d} ≃
      (Finset.univ : Finset (Fin n)).finsuppAntidiag d where
  toFun p := ⟨idxMultiplicity p.1, by
    rw [Finset.mem_finsuppAntidiag']
    refine ⟨?_, Finset.subset_univ _⟩
    change (idxMultiplicity p.1).degree = d; rw [idxMultiplicity_degree, p.2.2]⟩
  invFun k := ⟨nonincreasingIdx k.1, pairwise_nonincreasingIdx k.1, by
    rw [length_nonincreasingIdx]; exact (Finset.mem_finsuppAntidiag'.mp k.2).1⟩
  left_inv p := Subtype.ext (nonincreasingIdx_idxMultiplicity p.2.1)
  right_inv k := Subtype.ext (idxMultiplicity_nonincreasingIdx k.1)

end RodriguesHermite

section TotalDegreeSRS

/-- General `n`-variate total-degree `p` Hermite stochastic response surface (SRS) expansion. -/
noncomputable def hermiteSrs {n : ℕ} (p : ℕ) (coeff : (Fin n →₀ ℕ) → ℝ) (α : Fin n → ℝ) : ℝ :=
  ∑ k ∈ Finsupp.totalDegFinset (Fin n) p, coeff k * multiHermite k α

/-- Definitional formula for `hermiteSrs`. -/
theorem hermiteSrs_def {n : ℕ} (p : ℕ) (coeff : (Fin n →₀ ℕ) → ℝ) (α : Fin n → ℝ) :
    hermiteSrs p coeff α =
      ∑ k ∈ Finsupp.totalDegFinset (Fin n) p, coeff k * multiHermite k α := by rfl

/-- Number of basis terms in the `n`-variate total-degree `p` Hermite SRS expansion. -/
theorem card_totalDegFinset_srs (n p : ℕ) :
    (Finsupp.totalDegFinset (Fin n) p).card = (n + p).choose p :=
  Finsupp.card_totalDegFinset_fin n p

/-- For `n = 2` and `p = 3`, the total-degree Hermite SRS basis has exactly `10` terms. -/
theorem card_totalDegFinset_two_three : (Finsupp.totalDegFinset (Fin 2) 3).card = 10 := by
  rw [card_totalDegFinset_srs]; decide

/-- Standard `n`-dimensional normal product probability measure `γⁿ = (N(0, 1))ⁿ` on
`Fin n → ℝ`. -/
noncomputable abbrev stdNormalPi (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ : Fin n ↦ (gaussianReal 0 1 : Measure ℝ)

/-- Definitional formula for `stdNormalPi`. -/
theorem stdNormalPi_def (n : ℕ) :
    stdNormalPi n = Measure.pi fun _ : Fin n ↦ (gaussianReal 0 1 : Measure ℝ) := by rfl

/-- Factorial normalization constant `∏ j, (k j)!` of a multi-index `k : Fin n →₀ ℕ`. -/
def hermiteFactorialProd {n : ℕ} (k : Fin n →₀ ℕ) : ℝ := ∏ j : Fin n, ((k j).factorial : ℝ)

/-- Definitional formula for `hermiteFactorialProd`. -/
theorem hermiteFactorialProd_def {n : ℕ} (k : Fin n →₀ ℕ) :
    hermiteFactorialProd k = ∏ j : Fin n, ((k j).factorial : ℝ) := by rfl

/-- `hermiteFactorialProd k` is strictly positive for every multi-index `k`. -/
theorem hermiteFactorialProd_pos {n : ℕ} (k : Fin n →₀ ℕ) : 0 < hermiteFactorialProd k :=
  Finset.prod_pos fun j _ ↦ Nat.cast_pos.mpr (k j).factorial_pos

/-- Factorial normalization constant at `k = 0` equals `1`. -/
@[simp, grind =] theorem hermiteFactorialProd_zero {n : ℕ} :
    hermiteFactorialProd (0 : Fin n →₀ ℕ) = 1 := by simp [hermiteFactorialProd_def]

/-- Almost-everywhere identification of `multiHermite k` with the scaled
`TauCeti.gaussianHermitePiBasis` vector in `L²(stdNormalPi n)`. -/
theorem coeFn_gaussianHermitePiBasis_multiHermite {n : ℕ} (k : Fin n →₀ ℕ) :
    (fun α : Fin n → ℝ ↦ Real.sqrt (hermiteFactorialProd k) *
        TauCeti.gaussianHermitePiBasis ℝ (Fin n) k α)
      =ᵐ[stdNormalPi n] multiHermite k := by
  have hsqrt : Real.sqrt (hermiteFactorialProd k) =
      ∏ j : Fin n, Real.sqrt (((k j).factorial : ℝ)) := by
    rw [hermiteFactorialProd_def, Real.sqrt_prod _ fun j _ ↦ Nat.cast_nonneg _]
  filter_upwards [TauCeti.coeFn_gaussianHermitePiBasis ℝ (Fin n) k] with α hα
  rw [hα, hsqrt, ← Finset.prod_mul_distrib, multiHermite_def]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hpos : Real.sqrt (((k j).factorial : ℝ)) ≠ 0 :=
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (k j).factorial_pos)).ne'
  rw [Algebra.algebraMap_self_apply]
  exact mul_div_cancel₀ _ hpos

private theorem memLp_multiHermite_pi {n : ℕ} (k : Fin n →₀ ℕ) :
    MemLp (multiHermite k) 2 (Measure.pi fun _ : Fin n ↦ (gaussianReal 0 1 : Measure ℝ)) := by
  have hL2 : MemLp (fun α : Fin n → ℝ ↦ Real.sqrt (hermiteFactorialProd k) *
      TauCeti.gaussianHermitePiBasis ℝ (Fin n) k α) 2
      (Measure.pi fun _ : Fin n ↦ (gaussianReal 0 1 : Measure ℝ)) :=
    (Lp.memLp (TauCeti.gaussianHermitePiBasis ℝ (Fin n) k)).const_mul _
  exact hL2.ae_eq (coeFn_gaussianHermitePiBasis_multiHermite k)

/-- Every multi-index Hermite product `multiHermite k` lies in `L²(stdNormalPi n)`. -/
theorem memLp_multiHermite {n : ℕ} (k : Fin n →₀ ℕ) :
    MemLp (multiHermite k) 2 (stdNormalPi n) := memLp_multiHermite_pi k

/-- Every multi-index Hermite product `multiHermite k` is integrable against `stdNormalPi n`. -/
theorem integrable_multiHermite {n : ℕ} (k : Fin n →₀ ℕ) :
    Integrable (multiHermite k) (stdNormalPi n) := (memLp_multiHermite k).integrable one_le_two

/-- Every product `multiHermite k * multiHermite m` is integrable against `stdNormalPi n`. -/
theorem integrable_multiHermite_mul {n : ℕ} (k m : Fin n →₀ ℕ) :
    Integrable (fun α ↦ multiHermite k α * multiHermite m α) (stdNormalPi n) :=
  (memLp_multiHermite k).integrable_mul (memLp_multiHermite m)

/-- **Orthogonality of multi-index Hermite polynomials** under `stdNormalPi n`:
`∫ α, multiHermite k α * multiHermite m α ∂(stdNormalPi n) = if k = m then ∏ j, (k j)! else 0`. -/
theorem integral_multiHermite_mul_multiHermite {n : ℕ} (k m : Fin n →₀ ℕ) :
    (∫ α, multiHermite k α * multiHermite m α ∂(stdNormalPi n)) =
      if k = m then ∏ j : Fin n, ((k j).factorial : ℝ) else 0 := by
  have hprod :
      (∫ α, multiHermite k α * multiHermite m α ∂(stdNormalPi n)) =
        ∏ j : Fin n, ∫ x : ℝ, aeval x (hermite (k j)) * aeval x (hermite (m j))
          ∂(gaussianReal 0 1) := by
    rw [stdNormalPi_def]; simp_rw [multiHermite_def, ← Finset.prod_mul_distrib]
    exact integral_fintype_prod_eq_prod
      (fun j x ↦ aeval x (hermite (k j)) * aeval x (hermite (m j)))
  rw [hprod]; simp_rw [TauCeti.integral_hermite_mul_hermite_gaussianReal]
  by_cases hkm : k = m
  · subst hkm; simp
  · rw [ite_eq_right hkm]
    have hex : ∃ j : Fin n, k j ≠ m j := by
      by_contra h; push Not at h; exact hkm (Finsupp.ext h)
    obtain ⟨j, hj⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

/-- Expectation of a multi-index Hermite polynomial under `stdNormalPi n`: `1` at `k = 0` and `0`
otherwise. -/
theorem integral_multiHermite {n : ℕ} (k : Fin n →₀ ℕ) :
    (∫ α, multiHermite k α ∂(stdNormalPi n)) = if k = 0 then 1 else 0 := by
  have h := integral_multiHermite_mul_multiHermite k 0
  simp only [multiHermite_zero, mul_one] at h
  rw [h]; split_ifs with hk
  · subst hk; simp
  · rfl

/-- Every finite total-degree Hermite SRS expansion belongs to `L²(stdNormalPi n)`. -/
theorem memLp_hermiteSrs {n : ℕ} (p : ℕ) (coeff : (Fin n →₀ ℕ) → ℝ) :
    MemLp (hermiteSrs p coeff) 2 (stdNormalPi n) :=
  memLp_finsetSum _ fun k _ ↦ (memLp_multiHermite k).const_mul (coeff k)

/-- **Analytic mean of a Hermite SRS expansion** under `stdNormalPi n`: the expectation equals the
constant coefficient `coeff 0`. -/
theorem integral_hermiteSrs {n : ℕ} (p : ℕ) (coeff : (Fin n →₀ ℕ) → ℝ) :
    (∫ α, hermiteSrs p coeff α ∂(stdNormalPi n)) = coeff 0 := by
  simp_rw [hermiteSrs_def]
  rw [integral_finsetSum _ fun k _ ↦ (integrable_multiHermite k).const_mul (coeff k)]
  simp_rw [integral_const_mul, integral_multiHermite, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (0 : Fin n →₀ ℕ)]
  · simp
  · intro k _ hk; simp [hk]
  · intro h; exact absurd (Finsupp.zero_mem_totalDegFinset p) h

/-- **Analytic variance of a Hermite SRS expansion** under `stdNormalPi n`: the centered second
moment equals the sum of squared non-constant coefficients weighted by `∏ j, (k j)!`. -/
theorem integral_sq_hermiteSrs_sub_mean {n : ℕ} (p : ℕ) (coeff : (Fin n →₀ ℕ) → ℝ) :
    (∫ α, (hermiteSrs p coeff α - coeff 0) ^ 2 ∂(stdNormalPi n)) =
      ∑ k ∈ (Finsupp.totalDegFinset (Fin n) p).erase 0,
        coeff k ^ 2 * ∏ j : Fin n, ((k j).factorial : ℝ) := by
  let S := Finsupp.totalDegFinset (Fin n) p
  have hzero : (0 : Fin n →₀ ℕ) ∈ S := Finsupp.zero_mem_totalDegFinset p
  have hdiff : ∀ α : Fin n → ℝ,
      hermiteSrs p coeff α - coeff 0 = ∑ k ∈ S.erase 0, coeff k * multiHermite k α := fun α ↦ by
    rw [hermiteSrs_def, ← Finset.add_sum_erase S (fun k ↦ coeff k * multiHermite k α) hzero,
      multiHermite_zero, mul_one]; ring
  have hsq : ∀ α : Fin n → ℝ, (hermiteSrs p coeff α - coeff 0) ^ 2 =
      ∑ k ∈ S.erase 0, ∑ m ∈ S.erase 0,
        (coeff k * coeff m) * (multiHermite k α * multiHermite m α) := fun α ↦ by
    rw [hdiff α, sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by ring
  simp_rw [hsq]
  rw [integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun m _ ↦
      (integrable_multiHermite_mul k m).const_mul (coeff k * coeff m)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [integral_finsetSum _ fun m _ ↦
    (integrable_multiHermite_mul k m).const_mul (coeff k * coeff m)]
  simp_rw [integral_const_mul, integral_multiHermite_mul_multiHermite, mul_ite, mul_zero]
  rw [Finset.sum_eq_single k]
  · simp [sq]
  · intro m _ hmk; simp [Ne.symm hmk]
  · intro h; exact absurd hk h

/-- Multi-index Hermite chaos coefficient `(∫ α, multiHermite k α * z α) / ∏ j, (k j)!` of a
square-integrable random variable `z ∈ L²(stdNormalPi n)`. -/
noncomputable def srsChaosCoeff {n : ℕ} (z : Lp ℝ 2 (stdNormalPi n)) (k : Fin n →₀ ℕ) : ℝ :=
  (∫ α, multiHermite k α * z α ∂(stdNormalPi n)) / hermiteFactorialProd k

/-- Definitional formula for `srsChaosCoeff`. -/
theorem srsChaosCoeff_def {n : ℕ} (z : Lp ℝ 2 (stdNormalPi n)) (k : Fin n →₀ ℕ) :
    srsChaosCoeff z k =
      (∫ α, multiHermite k α * z α ∂(stdNormalPi n)) / hermiteFactorialProd k := by rfl

/-- Direct specialization of `TauCeti.hasSum_gaussianHermitePi_expansion` to `ℝ` and
`stdNormalPi n`. -/
theorem hasSum_gaussianHermitePi_stdNormalPi {n : ℕ} (z : Lp ℝ 2 (stdNormalPi n)) :
    HasSum (fun a : Fin n → ℕ ↦
      (∫ α : Fin n → ℝ, (∏ j, aeval (α j) (hermite (a j)) / Real.sqrt ((a j).factorial : ℝ)) *
          z α ∂(stdNormalPi n)) •
        TauCeti.L2piMul fun j ↦ TauCeti.gaussianHermiteHilbertBasis ℝ (a j)) z := by
  simpa only [stdNormalPi_def, Algebra.algebraMap_self_apply] using
    TauCeti.hasSum_gaussianHermitePi_expansion (𝕜 := ℝ) (ι := Fin n) z

private theorem integral_prod_hermite_div_sqrt_eq {n : ℕ}
    (z : Lp ℝ 2 (Measure.pi fun _ : Fin n ↦ (gaussianReal 0 1 : Measure ℝ)))
    (k : Fin n →₀ ℕ) :
    (∫ α : Fin n → ℝ, (∏ j, aeval (α j) (hermite (k j)) / Real.sqrt ((k j).factorial : ℝ)) *
        z α ∂(Measure.pi fun _ : Fin n ↦ (gaussianReal 0 1 : Measure ℝ))) =
      (Real.sqrt (hermiteFactorialProd k))⁻¹ *
        ∫ α : Fin n → ℝ, multiHermite k α * z α
          ∂(Measure.pi fun _ : Fin n ↦ (gaussianReal 0 1 : Measure ℝ)) := by
  have hsqrt_prod : Real.sqrt (hermiteFactorialProd k) =
      ∏ j : Fin n, Real.sqrt (((k j).factorial : ℝ)) := by
    rw [hermiteFactorialProd_def, Real.sqrt_prod _ fun j _ ↦ Nat.cast_nonneg _]
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun α ↦ ?_)
  dsimp only; rw [multiHermite_def, Finset.prod_div_distrib, ← hsqrt_prod]; ring

private theorem hasSum_multiHermite_chaos_pi {n : ℕ}
    (z : Lp ℝ 2 (Measure.pi fun _ : Fin n ↦ (gaussianReal 0 1 : Measure ℝ))) :
    HasSum (fun k : Fin n →₀ ℕ ↦
      ((∫ α, multiHermite k α * z α
          ∂(Measure.pi fun _ : Fin n ↦ (gaussianReal 0 1 : Measure ℝ))) /
        hermiteFactorialProd k) • (memLp_multiHermite_pi k).toLp (multiHermite k)) z := by
  have hexp := TauCeti.hasSum_gaussianHermitePi_expansion (𝕜 := ℝ) (ι := Fin n) z
  simp only [Algebra.algebraMap_self_apply] at hexp
  have hbase := (Equiv.hasSum_iff Finsupp.equivFunOnFinite).mpr hexp
  refine hbase.congr_fun fun k ↦ ?_
  have hsqrt_ne : Real.sqrt (hermiteFactorialProd k) ≠ 0 :=
    (Real.sqrt_pos.mpr (hermiteFactorialProd_pos k)).ne'
  have hvec : (TauCeti.L2piMul fun j ↦ TauCeti.gaussianHermiteHilbertBasis ℝ (k j)) =
      (Real.sqrt (hermiteFactorialProd k))⁻¹ • (memLp_multiHermite_pi k).toLp (multiHermite k) := by
    rw [← TauCeti.gaussianHermitePiBasis_apply ℝ (Fin n) k]
    refine Lp.ext ?_
    have hba := coeFn_gaussianHermitePiBasis_multiHermite k
    dsimp only [stdNormalPi] at hba
    filter_upwards [Lp.coeFn_smul (Real.sqrt (hermiteFactorialProd k))⁻¹
        ((memLp_multiHermite_pi k).toLp (multiHermite k)),
      (memLp_multiHermite_pi k).coeFn_toLp, hba] with α hsmul hto hbasis
    rw [hsmul, Pi.smul_apply, smul_eq_mul, hto, ← hbasis, ← mul_assoc,
      inv_mul_cancel₀ hsqrt_ne, one_mul]
  simp only [Function.comp_def, Finsupp.equivFunOnFinite_apply]
  rw [integral_prod_hermite_div_sqrt_eq z k, hvec, smul_smul, div_eq_mul_inv]
  have hsq : (Real.sqrt (hermiteFactorialProd k))⁻¹ * (Real.sqrt (hermiteFactorialProd k))⁻¹ =
      (hermiteFactorialProd k)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (hermiteFactorialProd_pos k).le]
  rw [mul_comm _ ((Real.sqrt (hermiteFactorialProd k))⁻¹), ← mul_assoc, hsq, mul_comm]

/-- Unnormalized `L²(stdNormalPi n)` Hermite chaos expansion of `z` summed over multi-indices
`k : Fin n →₀ ℕ`. -/
theorem hasSum_multiHermite_chaos {n : ℕ} (z : Lp ℝ 2 (stdNormalPi n)) :
    HasSum (fun k : Fin n →₀ ℕ ↦
      srsChaosCoeff z k • (memLp_multiHermite k).toLp (multiHermite k)) z :=
  hasSum_multiHermite_chaos_pi z

private theorem toLp_hermiteSrs_eq_sum {n : ℕ} (p : ℕ) (coeff : (Fin n →₀ ℕ) → ℝ) :
    (memLp_hermiteSrs p coeff).toLp (hermiteSrs p coeff) =
      ∑ k ∈ Finsupp.totalDegFinset (Fin n) p,
        coeff k • (memLp_multiHermite k).toLp (multiHermite k) := by
  rw [Lp.ext_iff]
  have hsum_ae :
      ⇑(∑ k ∈ Finsupp.totalDegFinset (Fin n) p,
          coeff k • (memLp_multiHermite k).toLp (multiHermite k)) =ᵐ[stdNormalPi n]
        hermiteSrs p coeff := by
    refine (Lp.coeFn_finsetSum _ _).trans ?_
    have hterm : ∀ k ∈ Finsupp.totalDegFinset (Fin n) p,
        ⇑(coeff k • (memLp_multiHermite k).toLp (multiHermite k)) =ᵐ[stdNormalPi n]
          fun α ↦ coeff k * multiHermite k α := fun k _ ↦ by
      filter_upwards [Lp.coeFn_smul (coeff k) ((memLp_multiHermite k).toLp (multiHermite k)),
        (memLp_multiHermite k).coeFn_toLp] with α hs ht
      rw [hs, Pi.smul_apply, smul_eq_mul, ht]
    filter_upwards [eventuallyEq_sum hterm] with α hα
    simpa [hermiteSrs_def] using hα
  exact (memLp_hermiteSrs p coeff).coeFn_toLp.trans hsum_ae.symm

/-- Convergence of the truncated total-degree `p` Hermite SRS approximation to `z` in
`L²(stdNormalPi n)` as `p → ∞`. -/
theorem tendsto_hermiteSrs_Lp {n : ℕ} (z : Lp ℝ 2 (stdNormalPi n)) :
    Filter.Tendsto
      (fun p : ℕ ↦ (memLp_hermiteSrs p (srsChaosCoeff z)).toLp (hermiteSrs p (srsChaosCoeff z)))
      Filter.atTop (nhds z) := by
  have htend_set :
      Filter.Tendsto (fun p : ℕ ↦ Finsupp.totalDegFinset (Fin n) p)
        Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    exact fun s ↦ ⟨s.sup Finsupp.degree, fun p hp k hk ↦
      Finsupp.mem_totalDegFinset_iff.mpr ((Finset.le_sup hk).trans hp)⟩
  have hbase : Filter.Tendsto
      (fun s : Finset (Fin n →₀ ℕ) ↦
        ∑ k ∈ s, srsChaosCoeff z k • (memLp_multiHermite k).toLp (multiHermite k))
      Filter.atTop (nhds z) := hasSum_multiHermite_chaos z
  exact (hbase.comp htend_set).congr fun p ↦ (toLp_hermiteSrs_eq_sum p (srsChaosCoeff z)).symm

private theorem tsum_sq_srsChaosCoeff_pi {n : ℕ}
    (z : Lp ℝ 2 (Measure.pi fun _ : Fin n ↦ (gaussianReal 0 1 : Measure ℝ))) :
    (∑' k : Fin n →₀ ℕ,
      ((∫ α, multiHermite k α * z α
          ∂(Measure.pi fun _ : Fin n ↦ (gaussianReal 0 1 : Measure ℝ))) /
        hermiteFactorialProd k) ^ 2 * ∏ j : Fin n, ((k j).factorial : ℝ)) = ‖z‖ ^ 2 := by
  have hparseval :=
    TauCeti.tsum_norm_sq_integral_prod_hermite_mul_pi_gaussianReal (𝕜 := ℝ) (ι := Fin n) z
  simp only [Algebra.algebraMap_self_apply, Real.norm_eq_abs, sq_abs] at hparseval
  rw [← hparseval, ← Equiv.tsum_eq Finsupp.equivFunOnFinite]
  refine tsum_congr fun k ↦ ?_
  simp only [Finsupp.equivFunOnFinite_apply]
  rw [integral_prod_hermite_div_sqrt_eq z k, mul_pow, inv_pow,
    Real.sq_sqrt (hermiteFactorialProd_pos k).le, div_pow, hermiteFactorialProd_def]
  field_simp [(hermiteFactorialProd_pos k).ne']

/-- Parseval identity for `srsChaosCoeff z` in `L²(stdNormalPi n)`. -/
theorem tsum_sq_srsChaosCoeff_mul_factorialProd {n : ℕ} (z : Lp ℝ 2 (stdNormalPi n)) :
    (∑' k : Fin n →₀ ℕ, srsChaosCoeff z k ^ 2 * ∏ j : Fin n, ((k j).factorial : ℝ)) =
      ‖z‖ ^ 2 := tsum_sq_srsChaosCoeff_pi z

end TotalDegreeSRS

section ExplicitN2P3

/-- The 10-element bivariate Hermite basis of total degree `≤ 3` in the exact order of the
paper's `n = 2, p = 3` SRS expansion. -/
def srsBasisN2P3 (α : Fin 2 → ℝ) (r : Fin 10) : ℝ :=
  match r with
  | ⟨0, _⟩ => 1 | ⟨1, _⟩ => α 0 | ⟨2, _⟩ => α 1 | ⟨3, _⟩ => α 0 ^ 2 - 1 | ⟨4, _⟩ => α 1 ^ 2 - 1
  | ⟨5, _⟩ => α 0 * α 1 | ⟨6, _⟩ => α 0 ^ 3 - 3 * α 0 | ⟨7, _⟩ => α 1 ^ 3 - 3 * α 1
  | ⟨8, _⟩ => α 0 * α 1 ^ 2 - α 0 | ⟨9, _⟩ => α 0 ^ 2 * α 1 - α 1

/-- Definitional formula for `srsBasisN2P3`. -/
theorem srsBasisN2P3_def (α : Fin 2 → ℝ) (r : Fin 10) :
    srsBasisN2P3 α r =
      match r with
      | ⟨0, _⟩ => 1 | ⟨1, _⟩ => α 0 | ⟨2, _⟩ => α 1 | ⟨3, _⟩ => α 0 ^ 2 - 1
      | ⟨4, _⟩ => α 1 ^ 2 - 1 | ⟨5, _⟩ => α 0 * α 1 | ⟨6, _⟩ => α 0 ^ 3 - 3 * α 0
      | ⟨7, _⟩ => α 1 ^ 3 - 3 * α 1 | ⟨8, _⟩ => α 0 * α 1 ^ 2 - α 0
      | ⟨9, _⟩ => α 0 ^ 2 * α 1 - α 1 := by rfl

/-- Evaluation of `srsBasisN2P3` at index `0`. -/
@[simp, grind =] theorem srsBasisN2P3_0 (α : Fin 2 → ℝ) : srsBasisN2P3 α 0 = 1 := by rfl
/-- Evaluation of `srsBasisN2P3` at index `1`. -/
@[simp, grind =] theorem srsBasisN2P3_1 (α : Fin 2 → ℝ) : srsBasisN2P3 α 1 = α 0 := by rfl
/-- Evaluation of `srsBasisN2P3` at index `2`. -/
@[simp, grind =] theorem srsBasisN2P3_2 (α : Fin 2 → ℝ) : srsBasisN2P3 α 2 = α 1 := by rfl
/-- Evaluation of `srsBasisN2P3` at index `3`. -/
@[simp, grind =] theorem srsBasisN2P3_3 (α : Fin 2 → ℝ) : srsBasisN2P3 α 3 = α 0 ^ 2 - 1 := by rfl
/-- Evaluation of `srsBasisN2P3` at index `4`. -/
@[simp, grind =] theorem srsBasisN2P3_4 (α : Fin 2 → ℝ) : srsBasisN2P3 α 4 = α 1 ^ 2 - 1 := by rfl
/-- Evaluation of `srsBasisN2P3` at index `5`. -/
@[simp, grind =] theorem srsBasisN2P3_5 (α : Fin 2 → ℝ) : srsBasisN2P3 α 5 = α 0 * α 1 := by rfl
/-- Evaluation of `srsBasisN2P3` at index `6`. -/
@[simp, grind =] theorem srsBasisN2P3_6 (α : Fin 2 → ℝ) :
    srsBasisN2P3 α 6 = α 0 ^ 3 - 3 * α 0 := by rfl
/-- Evaluation of `srsBasisN2P3` at index `7`. -/
@[simp, grind =] theorem srsBasisN2P3_7 (α : Fin 2 → ℝ) :
    srsBasisN2P3 α 7 = α 1 ^ 3 - 3 * α 1 := by rfl
/-- Evaluation of `srsBasisN2P3` at index `8`. -/
@[simp, grind =] theorem srsBasisN2P3_8 (α : Fin 2 → ℝ) :
    srsBasisN2P3 α 8 = α 0 * α 1 ^ 2 - α 0 := by rfl
/-- Evaluation of `srsBasisN2P3` at index `9`. -/
@[simp, grind =] theorem srsBasisN2P3_9 (α : Fin 2 → ℝ) :
    srsBasisN2P3 α 9 = α 0 ^ 2 * α 1 - α 1 := by rfl

/-- Multi-index in `Fin 2 →₀ ℕ` with exponents `(a, b)`. -/
noncomputable def fin2MultiIndex (a b : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 a + Finsupp.single 1 b

private theorem fin2_degree_eq (k : Fin 2 →₀ ℕ) : k.degree = k 0 + k 1 := by
  rw [Finsupp.degree_apply]
  exact (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ by
    simp [Finsupp.notMem_support_iff.mp hi]).trans (Fin.sum_univ_two k)

/-- Multi-index in `Fin 2 →₀ ℕ` corresponding to the `r`-th term of `srsBasisN2P3`. -/
noncomputable def n2p3MultiIndex : Fin 10 → (Fin 2 →₀ ℕ)
  | ⟨0, _⟩ => fin2MultiIndex 0 0 | ⟨1, _⟩ => fin2MultiIndex 1 0 | ⟨2, _⟩ => fin2MultiIndex 0 1
  | ⟨3, _⟩ => fin2MultiIndex 2 0 | ⟨4, _⟩ => fin2MultiIndex 0 2 | ⟨5, _⟩ => fin2MultiIndex 1 1
  | ⟨6, _⟩ => fin2MultiIndex 3 0 | ⟨7, _⟩ => fin2MultiIndex 0 3 | ⟨8, _⟩ => fin2MultiIndex 1 2
  | ⟨9, _⟩ => fin2MultiIndex 2 1

/-- Explicit bijection between `Fin 10` (in the order of `srsBasisN2P3`) and
`Finsupp.totalDegFinset (Fin 2) 3`. -/
noncomputable def equivTotalDegN2P3 : Fin 10 ≃ Finsupp.totalDegFinset (Fin 2) 3 where
  toFun r := ⟨n2p3MultiIndex r, by
    rw [Finsupp.mem_totalDegFinset_iff, fin2_degree_eq]
    fin_cases r <;> simp [n2p3MultiIndex, fin2MultiIndex]⟩
  invFun k :=
    match (k.1 0, k.1 1) with
    | (0, 0) => 0 | (1, 0) => 1 | (0, 1) => 2 | (2, 0) => 3 | (0, 2) => 4
    | (1, 1) => 5 | (3, 0) => 6 | (0, 3) => 7 | (1, 2) => 8 | (2, 1) => 9 | (_, _) => 0
  left_inv r := by fin_cases r <;> simp [n2p3MultiIndex, fin2MultiIndex]
  right_inv k := by
    obtain ⟨k, hk⟩ := k
    have hdeg : k 0 + k 1 ≤ 3 := by
      simpa [Finsupp.mem_totalDegFinset_iff, fin2_degree_eq] using hk
    have hk0 : k 0 ≤ 3 := by omega
    have hk1 : k 1 ≤ 3 := by omega
    interval_cases h0 : k 0 <;> interval_cases h1 : k 1 <;> (try omega) <;>
      ext i <;> fin_cases i <;> simp [n2p3MultiIndex, fin2MultiIndex, h0, h1]

/-- At index `0`, `equivTotalDegN2P3 0` is the zero multi-index. -/
@[simp, grind =]
theorem equivTotalDegN2P3_zero : (equivTotalDegN2P3 0 : Fin 2 →₀ ℕ) = 0 := by
  ext i; fin_cases i <;> simp [equivTotalDegN2P3, n2p3MultiIndex, fin2MultiIndex]

/-- Nonincreasing coordinate-index tuple corresponding to each of the 10 terms of
`srsBasisN2P3`. -/
def n2p3IndexList : Fin 10 → List (Fin 2)
  | ⟨0, _⟩ => [] | ⟨1, _⟩ => [0] | ⟨2, _⟩ => [1] | ⟨3, _⟩ => [0, 0] | ⟨4, _⟩ => [1, 1]
  | ⟨5, _⟩ => [1, 0] | ⟨6, _⟩ => [0, 0, 0] | ⟨7, _⟩ => [1, 1, 1] | ⟨8, _⟩ => [1, 1, 0]
  | ⟨9, _⟩ => [1, 0, 0]

/-- Each basis function `srsBasisN2P3 α r` equals the multi-index Hermite product
`multiHermite (equivTotalDegN2P3 r).1 α`. -/
theorem srsBasisN2P3_eq_multiHermite (r : Fin 10) (α : Fin 2 → ℝ) :
    srsBasisN2P3 α r = multiHermite (equivTotalDegN2P3 r).1 α := by
  fin_cases r <;>
    simp [equivTotalDegN2P3, n2p3MultiIndex, fin2MultiIndex, multiHermite_def,
      Fin.prod_univ_two] <;> ring

/-- Each basis function `srsBasisN2P3 α r` equals the multidimensional Rodrigues Hermite
polynomial `rodriguesHermite (n2p3IndexList r) α`. -/
theorem srsBasisN2P3_eq_rodriguesHermite (r : Fin 10) (α : Fin 2 → ℝ) :
    srsBasisN2P3 α r = rodriguesHermite (n2p3IndexList r) α := by
  rw [srsBasisN2P3_eq_multiHermite, rodriguesHermite_eq_multiHermite]
  congr 1
  fin_cases r <;> ext i <;> fin_cases i <;>
    simp [n2p3IndexList, equivTotalDegN2P3, n2p3MultiIndex, fin2MultiIndex]

/-- Multi-index coefficient map on `Fin 2 →₀ ℕ` induced by a 10-vector `a : Fin 10 → ℝ` via
`equivTotalDegN2P3`. -/
noncomputable def coeffOfN2P3 (a : Fin 10 → ℝ) (k : Fin 2 →₀ ℕ) : ℝ :=
  if hk : k ∈ Finsupp.totalDegFinset (Fin 2) 3 then a (equivTotalDegN2P3.symm ⟨k, hk⟩) else 0

/-- Definitional formula for `coeffOfN2P3`. -/
theorem coeffOfN2P3_def (a : Fin 10 → ℝ) (k : Fin 2 →₀ ℕ) :
    coeffOfN2P3 a k =
      if hk : k ∈ Finsupp.totalDegFinset (Fin 2) 3 then
        a (equivTotalDegN2P3.symm ⟨k, hk⟩) else 0 := by rfl

/-- Evaluation of `coeffOfN2P3 a` at `(equivTotalDegN2P3 r).1` recovers `a r`. -/
@[simp, grind =]
theorem coeffOfN2P3_equiv (a : Fin 10 → ℝ) (r : Fin 10) :
    coeffOfN2P3 a (equivTotalDegN2P3 r).1 = a r := by
  rw [coeffOfN2P3_def]; split_ifs with hk
  · simp
  · exact absurd (equivTotalDegN2P3 r).2 hk

/-- Evaluation of `coeffOfN2P3 a` at `0` is `a 0`. -/
@[simp, grind =]
theorem coeffOfN2P3_zero (a : Fin 10 → ℝ) : coeffOfN2P3 a 0 = a 0 := by
  simpa only [equivTotalDegN2P3_zero] using coeffOfN2P3_equiv a 0

/-- Identification of the 10-term `n = 2, p = 3` SRS expansion with `hermiteSrs 3`. -/
theorem sum_srsBasisN2P3_eq_hermiteSrs (a : Fin 10 → ℝ) (α : Fin 2 → ℝ) :
    (∑ r : Fin 10, a r * srsBasisN2P3 α r) = hermiteSrs 3 (coeffOfN2P3 a) α := by
  rw [hermiteSrs_def, ← Finset.sum_coe_sort (Finsupp.totalDegFinset (Fin 2) 3)
    (fun k ↦ coeffOfN2P3 a k * multiHermite k α)]
  refine Fintype.sum_equiv equivTotalDegN2P3 (fun r ↦ a r * srsBasisN2P3 α r)
    (fun k ↦ coeffOfN2P3 a k.1 * multiHermite k.1 α) fun r ↦ ?_
  rw [coeffOfN2P3_equiv, srsBasisN2P3_eq_multiHermite]

/-- Rewriting `hermiteSrs 3 coeff α` as a 10-term sum over `srsBasisN2P3`. -/
theorem hermiteSrs_n2p3_eq_sum (coeff : (Fin 2 →₀ ℕ) → ℝ) (α : Fin 2 → ℝ) :
    hermiteSrs 3 coeff α =
      ∑ r : Fin 10, coeff (equivTotalDegN2P3 r).1 * srsBasisN2P3 α r := by
  rw [hermiteSrs_def, ← Finset.sum_coe_sort (Finsupp.totalDegFinset (Fin 2) 3)
    (fun k ↦ coeff k * multiHermite k α)]
  refine Fintype.sum_equiv equivTotalDegN2P3.symm
    (fun k ↦ coeff k.1 * multiHermite k.1 α)
    (fun r ↦ coeff (equivTotalDegN2P3 r).1 * srsBasisN2P3 α r) fun k ↦ ?_
  rw [srsBasisN2P3_eq_multiHermite]; simp

/-- Closed-form SRSM mean for `n = 2, p = 3` under `stdNormalPi 2`: `E[z] = a 0`. -/
theorem integral_sum_srsBasisN2P3 (a : Fin 10 → ℝ) :
    (∫ α, (∑ r : Fin 10, a r * srsBasisN2P3 α r) ∂(stdNormalPi 2)) = a 0 := by
  simp_rw [sum_srsBasisN2P3_eq_hermiteSrs, integral_hermiteSrs, coeffOfN2P3_zero]

private theorem sum_fin_ten (f : Fin 10 → ℝ) :
    (∑ r : Fin 10, f r) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
  repeat rw [Fin.sum_univ_succ]
  simp [add_assoc]

/-- Closed-form SRSM variance for `n = 2, p = 3` under `stdNormalPi 2`:
`Var[z] = a₁² + a₂² + 2a₃² + 2a₄² + a₅² + 6a₆² + 6a₇² + 2a₈² + 2a₉²`. -/
theorem integral_sq_sum_srsBasisN2P3_sub_mean (a : Fin 10 → ℝ) :
    (∫ α, ((∑ r : Fin 10, a r * srsBasisN2P3 α r) - a 0) ^ 2 ∂(stdNormalPi 2)) =
      a 1 ^ 2 + a 2 ^ 2 + 2 * a 3 ^ 2 + 2 * a 4 ^ 2 + a 5 ^ 2 +
        6 * a 6 ^ 2 + 6 * a 7 ^ 2 + 2 * a 8 ^ 2 + 2 * a 9 ^ 2 := by
  simp_rw [sum_srsBasisN2P3_eq_hermiteSrs]
  rw [← coeffOfN2P3_zero a, integral_sq_hermiteSrs_sub_mean]
  let S := Finsupp.totalDegFinset (Fin 2) 3
  have hzero : (0 : Fin 2 →₀ ℕ) ∈ S := Finsupp.zero_mem_totalDegFinset 3
  have hsub :
      (∑ k ∈ S.erase 0, coeffOfN2P3 a k ^ 2 * ∏ j : Fin 2, ((k j).factorial : ℝ)) =
        (∑ k ∈ S, coeffOfN2P3 a k ^ 2 * ∏ j : Fin 2, ((k j).factorial : ℝ)) -
          (coeffOfN2P3 a 0 ^ 2 * ∏ j : Fin 2, (((0 : Fin 2 →₀ ℕ) j).factorial : ℝ)) := by
    rw [← Finset.add_sum_erase S _ hzero]; ring
  rw [hsub, ← Finset.sum_coe_sort S
    (fun k ↦ coeffOfN2P3 a k ^ 2 * ∏ j : Fin 2, ((k j).factorial : ℝ))]
  have hsum :
      (∑ k : S, coeffOfN2P3 a k.1 ^ 2 * ∏ j : Fin 2, ((k.1 j).factorial : ℝ)) =
        ∑ r : Fin 10, a r ^ 2 * hermiteFactorialProd (equivTotalDegN2P3 r).1 := by
    refine Fintype.sum_equiv equivTotalDegN2P3.symm _ _ fun k ↦ ?_
    simp [coeffOfN2P3_def, hermiteFactorialProd_def]
  rw [hsum, sum_fin_ten, coeffOfN2P3_zero]
  have hfac : ∀ r : Fin 10, hermiteFactorialProd (equivTotalDegN2P3 r).1 =
      (![1, 1, 1, 2, 2, 1, 6, 6, 2, 2] : Fin 10 → ℝ) r := fun r ↦ by
    fin_cases r <;>
      simp [hermiteFactorialProd_def, Fin.prod_univ_two, equivTotalDegN2P3, n2p3MultiIndex,
        fin2MultiIndex] <;>
      norm_num
  simp_rw [hfac]; simp; ring

end ExplicitN2P3

section CollocationAndUnisolvence

/-- The `m × 10` SRS collocation design matrix for `n = 2, p = 3` at sample points
`pts : Fin m → Fin 2 → ℝ`. -/
def srsDesignMatrixN2P3 {m : ℕ} (pts : Fin m → Fin 2 → ℝ) : Matrix (Fin m) (Fin 10) ℝ :=
  Matrix.of fun q r ↦ srsBasisN2P3 (pts q) r

/-- Definitional formula for `srsDesignMatrixN2P3`. -/
theorem srsDesignMatrixN2P3_def {m : ℕ} (pts : Fin m → Fin 2 → ℝ) :
    srsDesignMatrixN2P3 pts = Matrix.of fun q r ↦ srsBasisN2P3 (pts q) r := by rfl

/-- Entrywise evaluation of `srsDesignMatrixN2P3`. -/
@[simp, grind =] theorem srsDesignMatrixN2P3_apply {m : ℕ} (pts : Fin m → Fin 2 → ℝ)
    (q : Fin m) (r : Fin 10) : srsDesignMatrixN2P3 pts q r = srsBasisN2P3 (pts q) r := by rfl

/-- Applying `srsDesignMatrixN2P3 pts` to a coefficient vector `a` evaluates the `n = 2, p = 3`
SRS expansion at each collocation point `pts q`. -/
theorem srsDesignMatrixN2P3_mulVec_apply {m : ℕ} (pts : Fin m → Fin 2 → ℝ)
    (a : Fin 10 → ℝ) (q : Fin m) :
    (srsDesignMatrixN2P3 pts *ᵥ a) q = ∑ r : Fin 10, a r * srsBasisN2P3 (pts q) r := by
  change (∑ r : Fin 10, srsBasisN2P3 (pts q) r * a r) = _
  exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _

/-- For `m = 10` collocation points with invertible design matrix `IsUnit A.det`, the linear
collocation system `A *ᵥ a = z` has a unique solution for every target vector `z`. -/
theorem existsUnique_collocation_of_isUnit_det {pts : Fin 10 → Fin 2 → ℝ}
    (hdet : IsUnit (srsDesignMatrixN2P3 pts).det) (z : Fin 10 → ℝ) :
    ∃! a : Fin 10 → ℝ, srsDesignMatrixN2P3 pts *ᵥ a = z := by
  let A := srsDesignMatrixN2P3 pts
  refine ⟨A⁻¹ *ᵥ z, ?_, ?_⟩
  · change A *ᵥ (A⁻¹ *ᵥ z) = z
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hdet, Matrix.one_mulVec]
  · intro a ha
    rw [← ha, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hdet, Matrix.one_mulVec]

/-- Whenever `srsDesignMatrixN2P3 pts` has trivial kernel, the normal-equation Gram matrix
`Aᵀ * A` is positive definite. -/
theorem srsDesignMatrixN2P3_gram_posDef {m : ℕ} {pts : Fin m → Fin 2 → ℝ}
    (hinj : Function.Injective (srsDesignMatrixN2P3 pts).mulVec) :
    ((srsDesignMatrixN2P3 pts)ᵀ * srsDesignMatrixN2P3 pts).PosDef := by
  simpa using Matrix.PosDef.conjTranspose_mul_self (srsDesignMatrixN2P3 pts) hinj

/-- Any sample set whose `n = 2, p = 3` SRS design matrix has trivial kernel necessarily has
at least `10` collocation points. -/
theorem ten_le_of_srsDesignMatrixN2P3_mulVec_injective {m : ℕ} {pts : Fin m → Fin 2 → ℝ}
    (hinj : Function.Injective (srsDesignMatrixN2P3 pts).mulVec) : 10 ≤ m := by
  have hle := LinearMap.finrank_le_finrank_of_injective
    (f := (srsDesignMatrixN2P3 pts).mulVecLin) hinj
  simpa [Module.finrank_fin_fun] using hle

private theorem sum_sq_sub_eq_of_normalEq {m : ℕ} (A : Matrix (Fin m) (Fin 10) ℝ)
    {a z : Fin 10 → ℝ} {y : Fin m → ℝ} (hnorm : (Aᵀ * A) *ᵥ a = Aᵀ *ᵥ y) :
    (∑ q : Fin m, (A *ᵥ z - y) q ^ 2) =
      (∑ q : Fin m, (A *ᵥ a - y) q ^ 2) + ∑ q : Fin m, (A *ᵥ (z - a)) q ^ 2 := by
  let r : Fin m → ℝ := A *ᵥ a - y
  let d : Fin m → ℝ := A *ᵥ (z - a)
  have hrd : r ⬝ᵥ d = 0 := by
    dsimp only [r, d]
    rw [Matrix.dotProduct_mulVec, Matrix.sub_vecMul, ← Matrix.mulVec_transpose A (A *ᵥ a),
      ← Matrix.mulVec_transpose A y, Matrix.mulVec_mulVec, hnorm, sub_self, zero_dotProduct]
  have hsplit : A *ᵥ z - y = r + d := by
    ext q; dsimp only [r, d]; simp only [Pi.add_apply, Pi.sub_apply, Matrix.mulVec_sub]; ring
  calc
    (∑ q : Fin m, (A *ᵥ z - y) q ^ 2)
      = ∑ q : Fin m, (r q ^ 2 + 2 * (r q * d q) + d q ^ 2) :=
        Finset.sum_congr rfl fun q _ ↦ by rw [hsplit, Pi.add_apply]; ring
    _ = (∑ q : Fin m, r q ^ 2) + 2 * (r ⬝ᵥ d) + ∑ q : Fin m, d q ^ 2 := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]; rfl
    _ = (∑ q : Fin m, (A *ᵥ a - y) q ^ 2) + ∑ q : Fin m, (A *ᵥ (z - a)) q ^ 2 := by
        rw [hrd, mul_zero, add_zero]

/-- **Least-squares normal equations**: when `srsDesignMatrixN2P3 pts` has trivial kernel,
`(Aᵀ * A) *ᵥ a = Aᵀ *ᵥ z` has a unique solution, and it globally minimizes the squared Euclidean
residual `∑ q, (A *ᵥ b - z) q ^ 2`. -/
theorem existsUnique_leastSquares_normalEq {m : ℕ} {pts : Fin m → Fin 2 → ℝ}
    (hinj : Function.Injective (srsDesignMatrixN2P3 pts).mulVec) (z : Fin m → ℝ) :
    ∃! a : Fin 10 → ℝ,
      ((srsDesignMatrixN2P3 pts)ᵀ * srsDesignMatrixN2P3 pts) *ᵥ a =
        (srsDesignMatrixN2P3 pts)ᵀ *ᵥ z ∧
      ∀ b : Fin 10 → ℝ,
        (∑ q : Fin m, (srsDesignMatrixN2P3 pts *ᵥ a - z) q ^ 2) ≤
          ∑ q : Fin m, (srsDesignMatrixN2P3 pts *ᵥ b - z) q ^ 2 := by
  let A := srsDesignMatrixN2P3 pts
  have hpos : (Aᵀ * A).PosDef := srsDesignMatrixN2P3_gram_posDef hinj
  have hdet : IsUnit (Aᵀ * A).det := (Matrix.isUnit_iff_isUnit_det _).mp hpos.isUnit
  let a := (Aᵀ * A)⁻¹ *ᵥ (Aᵀ *ᵥ z)
  have ha_eq : (Aᵀ * A) *ᵥ a = Aᵀ *ᵥ z := by
    dsimp only [a]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  refine ⟨a, ⟨ha_eq, fun b ↦ ?_⟩, fun a' ha' ↦ hpos.mulVec_injective (ha'.1.trans ha_eq.symm)⟩
  rw [sum_sq_sub_eq_of_normalEq A (z := b) ha_eq]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun q _ ↦ sq_nonneg _)

/-- Strict optimality of the normal-equation solution: any `b ≠ a` strictly increases the
sum of squared collocation residuals when `A.mulVec` is injective. -/
theorem leastSquares_strict_min_of_normalEq {m : ℕ} {pts : Fin m → Fin 2 → ℝ}
    (hinj : Function.Injective (srsDesignMatrixN2P3 pts).mulVec) {a : Fin 10 → ℝ}
    {z : Fin m → ℝ}
    (hnorm : ((srsDesignMatrixN2P3 pts)ᵀ * srsDesignMatrixN2P3 pts) *ᵥ a =
      (srsDesignMatrixN2P3 pts)ᵀ *ᵥ z)
    {b : Fin 10 → ℝ} (hba : b ≠ a) :
    (∑ q : Fin m, (srsDesignMatrixN2P3 pts *ᵥ a - z) q ^ 2) <
      ∑ q : Fin m, (srsDesignMatrixN2P3 pts *ᵥ b - z) q ^ 2 := by
  rw [sum_sq_sub_eq_of_normalEq (srsDesignMatrixN2P3 pts) (z := b) hnorm]
  have hne : srsDesignMatrixN2P3 pts *ᵥ (b - a) ≠ 0 := fun h0 ↦
    hba (sub_eq_zero.mp (hinj (h0.trans (Matrix.mulVec_zero _).symm)))
  have hpos : 0 < ∑ q : Fin m, (srsDesignMatrixN2P3 pts *ᵥ (b - a)) q ^ 2 := by
    obtain ⟨q₀, hq₀⟩ := Function.ne_iff.mp hne
    exact Finset.sum_pos' (fun q _ ↦ sq_nonneg _) ⟨q₀, Finset.mem_univ q₀, sq_pos_of_ne_zero hq₀⟩
  linarith

/-- Specialization of least-squares normal equations to `m = 17` collocation points as used in
the paper's `n = 2, p = 3` SRSM construction. -/
theorem existsUnique_leastSquares_minimizer_seventeen {pts : Fin 17 → Fin 2 → ℝ}
    (hinj : Function.Injective (srsDesignMatrixN2P3 pts).mulVec) (z : Fin 17 → ℝ) :
    ∃! a : Fin 10 → ℝ,
      ∀ b : Fin 10 → ℝ,
        (∑ q : Fin 17, (srsDesignMatrixN2P3 pts *ᵥ a - z) q ^ 2) ≤
          ∑ q : Fin 17, (srsDesignMatrixN2P3 pts *ᵥ b - z) q ^ 2 := by
  obtain ⟨a, ha, _⟩ := existsUnique_leastSquares_normalEq hinj z
  refine ⟨a, ha.2, fun a' ha' ↦ ?_⟩
  by_contra hne
  have hlt := leastSquares_strict_min_of_normalEq hinj ha.1 hne
  have hle := ha' a
  linarith

/-- Concrete 10-point principal lattice `{(i, j) | i + j ≤ 3}` in `ℝ²`, providing a
unisolvent sample set for the 10-term `n = 2, p = 3` Hermite SRS basis. -/
def unisolventPtsN2P3 : Fin 10 → Fin 2 → ℝ
  | ⟨0, _⟩ => ![0, 0] | ⟨1, _⟩ => ![1, 0] | ⟨2, _⟩ => ![2, 0] | ⟨3, _⟩ => ![3, 0]
  | ⟨4, _⟩ => ![0, 1] | ⟨5, _⟩ => ![1, 1] | ⟨6, _⟩ => ![2, 1] | ⟨7, _⟩ => ![0, 2]
  | ⟨8, _⟩ => ![1, 2] | ⟨9, _⟩ => ![0, 3]

/-- Definitional formula for `unisolventPtsN2P3`. -/
theorem unisolventPtsN2P3_def :
    unisolventPtsN2P3 = fun q ↦
      match q with
      | ⟨0, _⟩ => ![0, 0] | ⟨1, _⟩ => ![1, 0] | ⟨2, _⟩ => ![2, 0] | ⟨3, _⟩ => ![3, 0]
      | ⟨4, _⟩ => ![0, 1] | ⟨5, _⟩ => ![1, 1] | ⟨6, _⟩ => ![2, 1] | ⟨7, _⟩ => ![0, 2]
      | ⟨8, _⟩ => ![1, 2] | ⟨9, _⟩ => ![0, 3] := by rfl

/-- The 10 points of `unisolventPtsN2P3` are pairwise distinct. -/
theorem unisolventPtsN2P3_injective : Function.Injective unisolventPtsN2P3 := by
  intro q₁ q₂ hq
  fin_cases q₁ <;> fin_cases q₂ <;>
    first | rfl | (exfalso; simp [unisolventPtsN2P3, funext_iff, Fin.forall_fin_two] at hq)

/-- The `10 × 10` SRS design matrix at `unisolventPtsN2P3` has trivial kernel. -/
theorem srsDesignMatrixN2P3_unisolvent_mulVec_injective :
    Function.Injective (srsDesignMatrixN2P3 unisolventPtsN2P3).mulVec := by
  have hker : ∀ a : Fin 10 → ℝ, srsDesignMatrixN2P3 unisolventPtsN2P3 *ᵥ a = 0 → a = 0 := by
    intro a ha
    have hpt (q : Fin 10) : ∑ r : Fin 10, a r * srsBasisN2P3 (unisolventPtsN2P3 q) r = 0 := by
      rw [← srsDesignMatrixN2P3_mulVec_apply]; exact congrFun ha q
    have h0 : a 0 - a 3 - a 4 = 0 := by
      have h := hpt 0; rw [sum_fin_ten] at h; simp [unisolventPtsN2P3] at h; linarith
    have h1 : a 0 + a 1 - a 4 - 2 * a 6 - a 8 = 0 := by
      have h := hpt 1; rw [sum_fin_ten] at h; simp [unisolventPtsN2P3] at h; norm_num at h; linarith
    have h2 : a 0 + 2 * a 1 + 3 * a 3 - a 4 + 2 * a 6 - 2 * a 8 = 0 := by
      have h := hpt 2; rw [sum_fin_ten] at h; simp [unisolventPtsN2P3] at h; norm_num at h; linarith
    have h3 : a 0 + 3 * a 1 + 8 * a 3 - a 4 + 18 * a 6 - 3 * a 8 = 0 := by
      have h := hpt 3; rw [sum_fin_ten] at h; simp [unisolventPtsN2P3] at h; norm_num at h; linarith
    have h4 : a 0 + a 2 - a 3 - 2 * a 7 - a 9 = 0 := by
      have h := hpt 4; rw [sum_fin_ten] at h; simp [unisolventPtsN2P3] at h; norm_num at h; linarith
    have h5 : a 0 + a 1 + a 2 + a 5 - 2 * a 6 - 2 * a 7 = 0 := by
      have h := hpt 5; rw [sum_fin_ten] at h; simp [unisolventPtsN2P3] at h; norm_num at h; linarith
    have h6 : a 0 + 2 * a 1 + a 2 + 3 * a 3 + 2 * a 5 + 2 * a 6 - 2 * a 7 + 3 * a 9 = 0 := by
      have h := hpt 6; rw [sum_fin_ten] at h; simp [unisolventPtsN2P3] at h; norm_num at h; linarith
    have h7 : a 0 + 2 * a 2 - a 3 + 3 * a 4 + 2 * a 7 - 2 * a 9 = 0 := by
      have h := hpt 7; rw [sum_fin_ten] at h; simp [unisolventPtsN2P3] at h; norm_num at h; linarith
    have h8 : a 0 + a 1 + 2 * a 2 + 3 * a 4 + 2 * a 5 - 2 * a 6 + 2 * a 7 + 3 * a 8 = 0 := by
      have h := hpt 8; rw [sum_fin_ten] at h; simp [unisolventPtsN2P3] at h; norm_num at h; linarith
    have h9 : a 0 + 3 * a 2 - a 3 + 8 * a 4 + 18 * a 7 - 3 * a 9 = 0 := by
      have h := hpt 9; rw [sum_fin_ten] at h; simp [unisolventPtsN2P3] at h; norm_num at h; linarith
    have ha6 : a 6 = 0 := (by linarith); have ha3 : a 3 = 0 := (by linarith)
    have ha9 : a 9 = 0 := (by linarith); have ha8 : a 8 = 0 := (by linarith)
    have ha1 : a 1 = 0 := (by linarith); have ha5 : a 5 = 0 := (by linarith)
    have ha7 : a 7 = 0 := (by linarith); have ha4 : a 4 = 0 := (by linarith)
    have ha2 : a 2 = 0 := (by linarith); have ha0 : a 0 = 0 := (by linarith)
    exact funext fun r ↦ match r with
      | ⟨0, _⟩ => ha0
      | ⟨1, _⟩ => ha1
      | ⟨2, _⟩ => ha2
      | ⟨3, _⟩ => ha3
      | ⟨4, _⟩ => ha4
      | ⟨5, _⟩ => ha5
      | ⟨6, _⟩ => ha6
      | ⟨7, _⟩ => ha7
      | ⟨8, _⟩ => ha8
      | ⟨9, _⟩ => ha9
  intro a b hab
  have hsub : srsDesignMatrixN2P3 unisolventPtsN2P3 *ᵥ (a - b) = 0 := by
    rw [Matrix.mulVec_sub, hab, sub_self]
  exact sub_eq_zero.mp (hker (a - b) hsub)

/-- The `10 × 10` SRS design matrix at `unisolventPtsN2P3` is nonsingular (`det ≠ 0`). -/
theorem srsDesignMatrixN2P3_unisolvent_det_ne_zero :
    (srsDesignMatrixN2P3 unisolventPtsN2P3).det ≠ 0 := by
  have hunit : IsUnit (srsDesignMatrixN2P3 unisolventPtsN2P3) :=
    Matrix.mulVec_injective_iff_isUnit.mp srsDesignMatrixN2P3_unisolvent_mulVec_injective
  exact ((Matrix.isUnit_iff_isUnit_det _).mp hunit).ne_zero

/-- Unique interpolation theorem on `unisolventPtsN2P3` for any response vector `z : Fin 10 → ℝ`. -/
theorem existsUnique_collocation_unisolventPtsN2P3 (z : Fin 10 → ℝ) :
    ∃! a : Fin 10 → ℝ, srsDesignMatrixN2P3 unisolventPtsN2P3 *ᵥ a = z :=
  existsUnique_collocation_of_isUnit_det
    (isUnit_iff_ne_zero.mpr srsDesignMatrixN2P3_unisolvent_det_ne_zero) z

/-- Ten pairwise distinct collinear realizations `![q, 0]` (`q : Fin 10`) on the line `α₁ = 0`. -/
def collinearPtsN2P3 (q : Fin 10) : Fin 2 → ℝ := ![((q : ℕ) : ℝ), 0]

/-- Definitional formula for `collinearPtsN2P3`. -/
theorem collinearPtsN2P3_def (q : Fin 10) : collinearPtsN2P3 q = ![((q : ℕ) : ℝ), 0] := by rfl

/-- All ten points of `collinearPtsN2P3` are pairwise distinct. -/
theorem collinearPtsN2P3_injective : Function.Injective collinearPtsN2P3 := by
  intro q₁ q₂ hq
  have h0 : ((q₁ : ℕ) : ℝ) = ((q₂ : ℕ) : ℝ) := by simpa [collinearPtsN2P3] using congrFun hq 0
  exact Fin.ext (Nat.cast_injective h0)

/-- Any collocation sample lying on `α₁ = 0` annihilates the nonzero basis vector `e₂`
corresponding to `α₁`. -/
theorem srsDesignMatrixN2P3_kernel_of_second_coord_zero {m : ℕ} {pts : Fin m → Fin 2 → ℝ}
    (hzero : ∀ q : Fin m, pts q 1 = 0) : srsDesignMatrixN2P3 pts *ᵥ (Pi.single 2 (1 : ℝ)) = 0 := by
  ext q; rw [srsDesignMatrixN2P3_mulVec_apply, Pi.zero_apply, Finset.sum_eq_single (2 : Fin 10)]
  · simp [hzero q]
  · intro r _ hr; simp [hr]
  · intro h; exact absurd (Finset.mem_univ (2 : Fin 10)) h

/-- **Collinear sharpness theorem**: the 10 pairwise distinct collinear points `collinearPtsN2P3`
yield a singular collocation matrix (`det = 0`), showing that pairwise distinctness of 10
realizations alone does not guarantee unique SRS coefficients. -/
theorem srsDesignMatrixN2P3_collinear_det_eq_zero :
    (srsDesignMatrixN2P3 collinearPtsN2P3).det = 0 := by
  by_contra hdet
  have hunit : IsUnit (srsDesignMatrixN2P3 collinearPtsN2P3) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
  have hinj : Function.Injective (srsDesignMatrixN2P3 collinearPtsN2P3).mulVec :=
    Matrix.mulVec_injective_of_isUnit hunit
  have hker :=
    srsDesignMatrixN2P3_kernel_of_second_coord_zero (pts := collinearPtsN2P3) (fun _ ↦ rfl)
  have h2 : Pi.single (2 : Fin 10) (1 : ℝ) = 0 := hinj (hker.trans (Matrix.mulVec_zero _).symm)
  have hval := congrFun h2 2; simp at hval

/-- Non-uniqueness of coefficients on `collinearPtsN2P3`: any solution `a` can be perturbed by
`e₂` without changing `srsDesignMatrixN2P3 collinearPtsN2P3 *ᵥ a`. -/
theorem srsDesignMatrixN2P3_collinear_not_unique (z a : Fin 10 → ℝ)
    (ha : srsDesignMatrixN2P3 collinearPtsN2P3 *ᵥ a = z) :
    ∃ a' : Fin 10 → ℝ, a' ≠ a ∧ srsDesignMatrixN2P3 collinearPtsN2P3 *ᵥ a' = z := by
  refine ⟨a + Pi.single 2 (1 : ℝ), ?_, ?_⟩
  · intro heq; have h2 := congrFun heq 2; simp at h2
  · rw [Matrix.mulVec_add, ha, srsDesignMatrixN2P3_kernel_of_second_coord_zero
      (pts := collinearPtsN2P3) (fun _ ↦ rfl), add_zero]

end CollocationAndUnisolvence

end Papers.arxiv_2112_14802
