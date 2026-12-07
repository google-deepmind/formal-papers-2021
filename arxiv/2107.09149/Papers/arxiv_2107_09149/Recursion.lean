module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faqruddin Ali Azam, Edward Richmond, "On
   the Generating Function for Intervals in Young's Lattice", arXiv:2107.09149,
   https://arxiv.org/abs/2107.09149, DOI: https://doi.org/10.37236/11407. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.PowerSeries.PiTopology
public import Papers.arxiv_2107_09149.Rationality
public import Papers.arxiv_2107_09149.Staircase

/-!
# Explicit Closed Forms for $Q_1, Q_2$ and $y = 0$ Partition Product Specializations

This module establishes the explicit rational formulas for $Q_1(x_1, y)$ and $Q_2(x_1, x_2, y)$ and
derives the $y = 0$ recursion together with the finite and infinite multivariate and univariate
partition generating-series product identities for $Q_k$ and $Q = \sum_{k=0}^\infty Q_k$, under
standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2107.09149».cleared_genSeries_one`,
  `Papers.«arxiv-2107.09149».genSeries_one_eq_div`, `Papers.«arxiv-2107.09149».genRatFunc_one`,
  `Papers.«arxiv-2107.09149».cleared_genSeries_two`,
  `Papers.«arxiv-2107.09149».genSeries_two_eq_div`, `Papers.«arxiv-2107.09149».genRatFunc_two`:
  explicit closed-form rational expressions for $Q_1(x_1, y)$ and $Q_2(x_1, x_2, y)$.
- `Papers.«arxiv-2107.09149».genSeriesYZero`, `Papers.«arxiv-2107.09149».coeff_genSeriesYZero`,
  `Papers.«arxiv-2107.09149».genSeriesYZero_recursion_commRing`,
  `Papers.«arxiv-2107.09149».genSeriesYZero_recursion`,
  `Papers.«arxiv-2107.09149».genSeriesYZero_mul_prod`,
  `Papers.«arxiv-2107.09149».genSeriesYZero_eq_prod_inv`,
  `Papers.«arxiv-2107.09149».subst_diagZeroSubst_genSeries_eq_prod_inv`: $y = 0$ recursion and
  finite multivariate and univariate partition product formulas.
- `Papers.«arxiv-2107.09149».fullGenSeriesYZero`,
  `Papers.«arxiv-2107.09149».hasSum_fullGenSeriesYZero_prod`,
  `Papers.«arxiv-2107.09149».hasSum_fullGenSeriesYZero_prod_field`,
  `Papers.«arxiv-2107.09149».hasProd_fullGenSeriesYZero`,
  `Papers.«arxiv-2107.09149».hasProd_fullGenSeriesYZero_field`,
  `Papers.«arxiv-2107.09149».hasProd_countPartitions_powerSeries`,
  `Papers.«arxiv-2107.09149».hasProd_countPartitions_powerSeries_field`: infinite-variable $y = 0$
  sum and product formulas for $Q$ and Euler's partition generating-series product.

## Source correspondence

Source file: `main_v3.tex` (`arXiv:2107.09149v1`):
- Section 2, Example 2.2 (p. 3, lines 251–256): `cleared_genSeries_one`, `genSeries_one_eq_div`,
  `genRatFunc_one`, `cleared_genSeries_two`, `genSeries_two_eq_div`, `genRatFunc_two`.
- Section 2, `\label{Eq:y_is_0_recursion}` and finite $y = 0$ specializations (pp. 3–4,
  lines 258–267): `genSeriesYZero_recursion_commRing`, `genSeriesYZero_recursion`,
  `genSeriesYZero_mul_prod`, `genSeriesYZero_eq_prod_inv`,
  `subst_diagZeroSubst_genSeries_eq_prod_inv`.
- Section 2, infinite-variable $Q$ specializations at $y = 0$ (p. 5, lines 312–317):
  `hasSum_fullGenSeriesYZero_prod`, `hasSum_fullGenSeriesYZero_prod_field`,
  `hasProd_fullGenSeriesYZero`, `hasProd_fullGenSeriesYZero_field`,
  `hasProd_countPartitions_powerSeries`, `hasProd_countPartitions_powerSeries_field`.

## Formalization notes

None.
-/

@[expose] public section

open scoped BigOperators Polynomial PowerSeries MvPowerSeries.WithPiTopology
  PowerSeries.WithPiTopology

namespace Papers.arxiv_2107_09149

/-! ### 1. Explicit Closed Forms for $Q_1(x_1, y)$ and $Q_2(x_1, x_2, y)$ -/

private theorem coeToMvPowerSeries_injective {σ R : Type*} [CommRing R] :
    Function.Injective (MvPolynomial.coeToMvPowerSeries.ringHom (σ := σ) (R := R)) := by
  intro p q h
  ext d
  simpa [MvPolynomial.coeff_coe] using congrArg (MvPowerSeries.coeff d) h

/-- Cleared-denominator identity for $Q_1(x_1, y)$ over any commutative ring `R`:
$$(1 - x_1)(1 - x_1 y) Q_1(x_1, y) = x_1 + (x_1 - x_1^2) y.$$ -/
theorem cleared_genSeries_one (R : Type*) [CommRing R] :
    let x₁ : MvPowerSeries (Fin 2) R := MvPowerSeries.X 0
    let y : MvPowerSeries (Fin 2) R := MvPowerSeries.X 1
    (1 - x₁) * (1 - x₁ * y) * genSeries R 1 = x₁ + (x₁ - x₁ ^ 2) * y := by
  dsimp only
  have hrec := genSeries_recursion_commRing R (k := 1) le_rfl
  have hp1 : squareFreeMonomial R 1 1 = MvPowerSeries.X 0 := by
    rw [squareFreeMonomial_def]
    have hf : Finset.univ.filter (fun i : Fin 1 ↦ i.1 < 1) = {0} := by decide
    rw [hf, Finset.prod_singleton]; rfl
  have hIcc : Finset.Icc 1 1 = {1} := by decide
  have hrange : Finset.range 1 = {0} := by decide
  rw [hp1, hIcc, Finset.sum_singleton, hrange, Finset.sum_singleton, dite_eq_left (by omega),
    genSeries_zero, map_one, ← MvPowerSeries.substAlgHom_apply (R := R)
      (hasSubst_substParamZ R 1 le_rfl), map_one, mul_one, pow_one] at hrec
  have hlast : (Fin.last 1 : Fin 2) = 1 := rfl
  have hcast : (Fin.castSucc ⟨0, Nat.zero_lt_one⟩ : Fin 2) = 0 := rfl
  rw [hlast, hcast, mul_one, mul_one] at hrec
  have hinv := one_sub_yrPow_mul_invOneSubYRPow R 1 (r := 1) le_rfl
  rw [hp1, hlast, pow_one, mul_comm (MvPowerSeries.X 1) (MvPowerSeries.X 0)] at hinv
  calc (1 - MvPowerSeries.X 0) * (1 - MvPowerSeries.X 0 * MvPowerSeries.X 1) * genSeries R 1
      = (1 - MvPowerSeries.X 0 * MvPowerSeries.X 1) * ((1 - MvPowerSeries.X 0) * genSeries R 1) :=
        by ring
    _ = (1 - MvPowerSeries.X 0 * MvPowerSeries.X 1) *
          (MvPowerSeries.X 0 +
            invOneSubYRPow R 1 1 * (MvPowerSeries.X 1 * MvPowerSeries.X 0)) := by rw [hrec]
    _ = (1 - MvPowerSeries.X 0 * MvPowerSeries.X 1) * MvPowerSeries.X 0 +
          ((1 - MvPowerSeries.X 0 * MvPowerSeries.X 1) * invOneSubYRPow R 1 1) *
            (MvPowerSeries.X 1 * MvPowerSeries.X 0) := by ring
    _ = MvPowerSeries.X 0 + (MvPowerSeries.X 0 - MvPowerSeries.X 0 ^ 2) * MvPowerSeries.X 1 := by
      rw [hinv, one_mul]; ring

/-- Explicit rational generating-series formula for $Q_1(x_1, y)$ over a field `K`:
$$Q_1(x_1, y) = \frac{x_1 + (x_1 - x_1^2) y}{(1 - x_1)(1 - x_1 y)}.$$ -/
theorem genSeries_one_eq_div (K : Type*) [Field K] :
    let x₁ : MvPowerSeries (Fin 2) K := MvPowerSeries.X 0
    let y : MvPowerSeries (Fin 2) K := MvPowerSeries.X 1
    genSeries K 1 = (x₁ + (x₁ - x₁ ^ 2) * y) / ((1 - x₁) * (1 - x₁ * y)) := by
  dsimp only
  set den : MvPowerSeries (Fin 2) K :=
    (1 - MvPowerSeries.X 0) * (1 - MvPowerSeries.X 0 * MvPowerSeries.X 1)
  have hc : MvPowerSeries.constantCoeff den ≠ 0 := by simp [den]
  have hunit : IsUnit den := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff]; simp [den]
  refine hunit.mul_left_cancel ?_
  rw [cleared_genSeries_one K, mul_comm den, mvPowerSeries_div_mul_cancel _ hc]

/-- Explicit formula for `genRatFunc K 1` in `FractionRing (MvPolynomial (Fin 2) K)`. -/
theorem genRatFunc_one (K : Type*) [Field K] :
    let alg := algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K))
    let x₁ := alg (MvPolynomial.X 0)
    let y := alg (MvPolynomial.X 1)
    genRatFunc K 1 = (x₁ + (x₁ - x₁ ^ 2) * y) / ((1 - x₁) * (1 - x₁ * y)) := by
  dsimp only
  have hp1 : polySquareFreeMonomial K 1 1 = MvPolynomial.X 0 := by
    rw [polySquareFreeMonomial_def]
    have hf : Finset.univ.filter (fun i : Fin 1 ↦ i.1 < 1) = {0} := by decide
    rw [hf, Finset.prod_singleton]; rfl
  have hD1 : genDenPoly K 1 =
      (1 - MvPolynomial.X 0) * (1 - MvPolynomial.X 0 * MvPolynomial.X 1) := by
    rw [genDenPoly_def]
    have h1 : Finset.Icc 1 1 = {1} := by decide
    have h01 : Finset.Icc 0 1 = {0, 1} := by decide
    rw [h1, Finset.prod_singleton, h01, Finset.prod_pair (by decide), hp1]
    have hlast : (Fin.last 1 : Fin 2) = 1 := rfl
    rw [hlast]; ring
  have hN1 : genNumPoly K 1 =
      MvPolynomial.X 0 + (MvPolynomial.X 0 - MvPolynomial.X 0 ^ 2) * MvPolynomial.X 1 := by
    refine coeToMvPowerSeries_injective ?_
    rw [MvPolynomial.coeToMvPowerSeries.ringHom_apply,
      ← genDenPoly_mul_genSeries_eq_genNumPoly K 1, hD1]
    change MvPolynomial.coeToMvPowerSeries.ringHom _ * _ = _
    simp only [map_mul, map_sub, map_add, map_one, map_pow,
      MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_X]
    exact cleared_genSeries_one K
  rw [genRatFunc_def, hN1, hD1]
  simp only [map_add, map_sub, map_mul, map_pow, map_one]

/-- Cleared-denominator identity for $Q_2(x_1, x_2, y)$ over any commutative ring `R`. -/
theorem cleared_genSeries_two (R : Type*) [CommRing R] :
    let x₁ : MvPowerSeries (Fin 3) R := MvPowerSeries.X 0
    let x₂ : MvPowerSeries (Fin 3) R := MvPowerSeries.X 1
    let y : MvPowerSeries (Fin 3) R := MvPowerSeries.X 2
    (1 - x₁) * (1 - x₁ * x₂) * (1 - x₁ * y) * (1 - x₁ * x₂ * y) * (1 - x₁ * x₂ * y ^ 2) *
        genSeries R 2 =
      x₁ * x₂ + (x₁ * x₂ - x₁ ^ 2 * x₂ - x₁ ^ 2 * x₂ ^ 2) * y +
        (x₁ * x₂ - x₁ ^ 2 * x₂ ^ 2) * y ^ 2 + (x₁ ^ 3 * x₂ ^ 3 - x₁ ^ 2 * x₂ ^ 2) * y ^ 3 := by
  dsimp only
  set x₁ : MvPowerSeries (Fin 3) R := MvPowerSeries.X 0
  set x₂ : MvPowerSeries (Fin 3) R := MvPowerSeries.X 1
  set y : MvPowerSeries (Fin 3) R := MvPowerSeries.X 2
  have hp21 : squareFreeMonomial R 2 1 = x₁ := by
    rw [squareFreeMonomial_def]
    have hf : Finset.univ.filter (fun i : Fin 2 ↦ i.1 < 1) = {0} := by decide
    rw [hf, Finset.prod_singleton]; rfl
  have hp22 : squareFreeMonomial R 2 2 = x₁ * x₂ := by
    rw [squareFreeMonomial_def]
    have hf : Finset.univ.filter (fun i : Fin 2 ↦ i.1 < 2) = {0, 1} := by decide
    rw [hf, Finset.prod_pair (by decide)]; rfl
  have hQ1_ren : (1 - x₁) * (1 - x₁ * y) *
      MvPowerSeries.rename (embedVars (by decide : 1 ≤ 2)) (genSeries R 1) =
      x₁ + (x₁ - x₁ ^ 2) * y := by
    have h := congrArg (MvPowerSeries.rename (embedVars (by decide : 1 ≤ 2)))
      (cleared_genSeries_one R)
    simpa [map_mul, map_add, map_sub, map_pow,
      show embedVars (by decide : 1 ≤ 2) 0 = 0 from rfl,
      show embedVars (by decide : 1 ≤ 2) 1 = 2 from rfl, x₁, y] using h
  have hQ1_Z1 : (1 - x₁ * x₂ * y) * (1 - x₁ * x₂ * y ^ 2) *
      MvPowerSeries.subst (substParamZ R 2 1) (genSeries R 1) =
      x₁ * x₂ * y + (x₁ * x₂ * y - (x₁ * x₂ * y) ^ 2) * y := by
    have h := congrArg (MvPowerSeries.substAlgHom (R := R) (hasSubst_substParamZ R 2 (r := 1)
      le_rfl)) (cleared_genSeries_one R)
    have hz0 : substParamZ R 2 1 0 = x₁ * x₂ * y := by
      have h0 : (0 : Fin (2 - 1 + 1)) = Fin.castSucc ⟨0, Nat.zero_lt_one⟩ := rfl
      rw [h0, substParamZ_castSucc_zero R 2 1 Nat.zero_lt_one, hp22, pow_one]
      change y * (x₁ * x₂) = x₁ * x₂ * y; ring
    have hz1 : substParamZ R 2 1 1 = y := by
      have h1 : (1 : Fin (2 - 1 + 1)) = Fin.last (2 - 1) := rfl
      rw [h1, substParamZ_last R 2 1]; rfl
    simp only [map_mul, map_add, map_sub, map_one, map_pow,
      MvPowerSeries.substAlgHom_apply,
      MvPowerSeries.subst_X (hasSubst_substParamZ R 2 (r := 1) le_rfl), hz0, hz1] at h
    convert h using 2; ring
  have hrec := genSeries_recursion_commRing R (k := 2) (by decide)
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  have hr1 : Finset.range 1 = {0} := by decide
  have hr2 : Finset.range 2 = {0, 1} := by decide
  rw [hp22, hIcc, Finset.sum_pair (by decide), hr1, Finset.sum_singleton,
    hr2, Finset.sum_pair (by decide), dite_eq_left (by decide), dite_eq_left (by decide),
    genSeries_zero, map_one,
    ← MvPowerSeries.substAlgHom_apply (R := R) (hasSubst_substParamZ R 2 (r := 2) (by decide)),
    map_one, mul_one] at hrec
  have hcast1 : (Fin.castSucc ⟨1, by decide⟩ : Fin 3) = 1 := rfl
  have hlast2 : (Fin.last 2 : Fin 3) = 2 := rfl
  rw [hcast1, hlast2, pow_one, mul_one] at hrec
  have hinv1 := one_sub_yrPow_mul_invOneSubYRPow R 2 (r := 1) le_rfl
  rw [hlast2, pow_one, hp21] at hinv1
  have hinv2 := one_sub_yrPow_mul_invOneSubYRPow R 2 (r := 2) (by decide)
  rw [hlast2, hp22] at hinv2
  set Q₁ := MvPowerSeries.rename (embedVars (by decide : 1 ≤ 2)) (genSeries R 1)
  set QZ₁ := MvPowerSeries.subst (substParamZ R 2 1) (genSeries R 1)
  calc (1 - x₁) * (1 - x₁ * x₂) * (1 - x₁ * y) * (1 - x₁ * x₂ * y) * (1 - x₁ * x₂ * y ^ 2) *
        genSeries R 2
      = (1 - x₁) * (1 - x₁ * y) * (1 - x₁ * x₂ * y) * (1 - x₁ * x₂ * y ^ 2) *
          ((1 - x₁ * x₂) * genSeries R 2) := by ring
    _ = (1 - x₁) * (1 - x₁ * y) * (1 - x₁ * x₂ * y) * (1 - x₁ * x₂ * y ^ 2) *
          (x₂ * Q₁ + (invOneSubYRPow R 2 1 * (y * (x₁ * x₂) * QZ₁) +
            invOneSubYRPow R 2 2 * (y ^ 2 * (x₁ * x₂) * (1 + Q₁)))) := by rw [hrec]
    _ = x₂ * ((1 - x₁) * (1 - x₁ * y) * Q₁) * (1 - x₁ * x₂ * y) * (1 - x₁ * x₂ * y ^ 2) +
          ((1 - y * x₁) * invOneSubYRPow R 2 1) * y * x₁ * x₂ *
            ((1 - x₁ * x₂ * y) * (1 - x₁ * x₂ * y ^ 2) * QZ₁) * (1 - x₁) +
          ((1 - y ^ 2 * (x₁ * x₂)) * invOneSubYRPow R 2 2) * y ^ 2 * x₁ * x₂ *
            ((1 - x₁) * (1 - x₁ * y) + (1 - x₁) * (1 - x₁ * y) * Q₁) *
            (1 - x₁ * x₂ * y) := by ring
    _ = x₁ * x₂ + (x₁ * x₂ - x₁ ^ 2 * x₂ - x₁ ^ 2 * x₂ ^ 2) * y +
          (x₁ * x₂ - x₁ ^ 2 * x₂ ^ 2) * y ^ 2 +
          (x₁ ^ 3 * x₂ ^ 3 - x₁ ^ 2 * x₂ ^ 2) * y ^ 3 := by
      rw [hQ1_ren, hQ1_Z1, hinv1, hinv2]; ring

/-- Explicit rational generating-series formula for $Q_2(x_1, x_2, y)$ over a field `K`. -/
theorem genSeries_two_eq_div (K : Type*) [Field K] :
    let x₁ : MvPowerSeries (Fin 3) K := MvPowerSeries.X 0
    let x₂ : MvPowerSeries (Fin 3) K := MvPowerSeries.X 1
    let y : MvPowerSeries (Fin 3) K := MvPowerSeries.X 2
    genSeries K 2 =
      (x₁ * x₂ + (x₁ * x₂ - x₁ ^ 2 * x₂ - x₁ ^ 2 * x₂ ^ 2) * y +
        (x₁ * x₂ - x₁ ^ 2 * x₂ ^ 2) * y ^ 2 + (x₁ ^ 3 * x₂ ^ 3 - x₁ ^ 2 * x₂ ^ 2) * y ^ 3) /
      ((1 - x₁) * (1 - x₁ * x₂) * (1 - x₁ * y) * (1 - x₁ * x₂ * y) * (1 - x₁ * x₂ * y ^ 2)) := by
  dsimp only
  set den : MvPowerSeries (Fin 3) K :=
    (1 - MvPowerSeries.X 0) * (1 - MvPowerSeries.X 0 * MvPowerSeries.X 1) *
      (1 - MvPowerSeries.X 0 * MvPowerSeries.X 2) *
      (1 - MvPowerSeries.X 0 * MvPowerSeries.X 1 * MvPowerSeries.X 2) *
      (1 - MvPowerSeries.X 0 * MvPowerSeries.X 1 * MvPowerSeries.X 2 ^ 2)
  have hc : MvPowerSeries.constantCoeff den ≠ 0 := by simp [den]
  have hunit : IsUnit den := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff]; simp [den]
  refine hunit.mul_left_cancel ?_
  rw [cleared_genSeries_two K, mul_comm den, mvPowerSeries_div_mul_cancel _ hc]

/-- Explicit formula for `genRatFunc K 2` in `FractionRing (MvPolynomial (Fin 3) K)`. -/
theorem genRatFunc_two (K : Type*) [Field K] :
    let alg := algebraMap (MvPolynomial (Fin 3) K) (FractionRing (MvPolynomial (Fin 3) K))
    let x₁ := alg (MvPolynomial.X 0)
    let x₂ := alg (MvPolynomial.X 1)
    let y := alg (MvPolynomial.X 2)
    genRatFunc K 2 =
      (x₁ * x₂ + (x₁ * x₂ - x₁ ^ 2 * x₂ - x₁ ^ 2 * x₂ ^ 2) * y +
        (x₁ * x₂ - x₁ ^ 2 * x₂ ^ 2) * y ^ 2 + (x₁ ^ 3 * x₂ ^ 3 - x₁ ^ 2 * x₂ ^ 2) * y ^ 3) /
      ((1 - x₁) * (1 - x₁ * x₂) * (1 - x₁ * y) * (1 - x₁ * x₂ * y) * (1 - x₁ * x₂ * y ^ 2)) := by
  dsimp only
  have hp1 : polySquareFreeMonomial K 2 1 = MvPolynomial.X 0 := by
    rw [polySquareFreeMonomial_def]
    have hf : Finset.univ.filter (fun i : Fin 2 ↦ i.1 < 1) = {0} := by decide
    rw [hf, Finset.prod_singleton]; rfl
  have hp2 : polySquareFreeMonomial K 2 2 = MvPolynomial.X 0 * MvPolynomial.X 1 := by
    rw [polySquareFreeMonomial_def]
    have hf : Finset.univ.filter (fun i : Fin 2 ↦ i.1 < 2) = {0, 1} := by decide
    rw [hf, Finset.prod_pair (by decide)]; rfl
  have hD2 : genDenPoly K 2 =
      (1 - MvPolynomial.X 0) * (1 - MvPolynomial.X 0 * MvPolynomial.X 1) *
        (1 - MvPolynomial.X 0 * MvPolynomial.X 2) *
        (1 - MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2) *
        (1 - MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 ^ 2) := by
    rw [genDenPoly_def]
    have h12 : Finset.Icc 1 2 = {1, 2} := by decide
    have h01 : Finset.Icc 0 1 = {0, 1} := by decide
    have h02 : Finset.Icc 0 2 = {0, 1, 2} := by decide
    rw [h12, Finset.prod_pair (by decide), h01, Finset.prod_pair (by decide), h02,
      Finset.prod_insert (by decide), Finset.prod_pair (by decide), hp1, hp2]
    have hlast : (Fin.last 2 : Fin 3) = 2 := rfl
    rw [hlast]; ring
  have hN2 : genNumPoly K 2 =
      MvPolynomial.X 0 * MvPolynomial.X 1 +
        (MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 -
          MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2) * MvPolynomial.X 2 +
        (MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2) *
          MvPolynomial.X 2 ^ 2 +
        (MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 ^ 3 -
          MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2) * MvPolynomial.X 2 ^ 3 := by
    refine coeToMvPowerSeries_injective ?_
    rw [MvPolynomial.coeToMvPowerSeries.ringHom_apply,
      ← genDenPoly_mul_genSeries_eq_genNumPoly K 2, hD2]
    change MvPolynomial.coeToMvPowerSeries.ringHom _ * _ = _
    simp only [map_mul, map_sub, map_add, map_one, map_pow,
      MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_X]
    exact cleared_genSeries_two K
  rw [genRatFunc_def, hN2, hD2]
  simp only [map_add, map_sub, map_mul, map_pow, map_one]

/-! ### 2. $y = 0$ Specialization & Finite Partition Product Formulas -/

/-- Substitution family `(X 0, ..., X (k - 1), 0)` setting $y = 0$ in `MvPowerSeries (Fin k) R`. -/
noncomputable def yZeroSubst (R : Type*) [CommRing R] (k : ℕ) (s : Fin (k + 1)) :
    MvPowerSeries (Fin k) R :=
  Fin.lastCases 0 MvPowerSeries.X s

theorem yZeroSubst_def (R : Type*) [CommRing R] (k : ℕ) (s : Fin (k + 1)) :
    yZeroSubst R k s = Fin.lastCases 0 MvPowerSeries.X s := rfl

@[simp, grind =]
theorem yZeroSubst_last (R : Type*) [CommRing R] (k : ℕ) :
    yZeroSubst R k (Fin.last k) = 0 := by
  rw [yZeroSubst_def, Fin.lastCases_last]

@[simp, grind =]
theorem yZeroSubst_castSucc (R : Type*) [CommRing R] (k : ℕ) (i : Fin k) :
    yZeroSubst R k (Fin.castSucc i) = MvPowerSeries.X i := by
  rw [yZeroSubst_def, Fin.lastCases_castSucc]

theorem hasSubst_yZeroSubst (R : Type*) [CommRing R] (k : ℕ) :
    MvPowerSeries.HasSubst (yZeroSubst R k) :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero fun s ↦ by
    cases s using Fin.lastCases <;> simp

/-- Generating series $Q_k(x_1, \dots, x_k, 0) = \sum_{\lambda \in \Lambda(k)} \mathbf{x}^\lambda$
in `MvPowerSeries (Fin k) R`. -/
noncomputable def genSeriesYZero (R : Type*) [CommRing R] (k : ℕ) : MvPowerSeries (Fin k) R :=
  MvPowerSeries.subst (yZeroSubst R k) (genSeries R k)

theorem genSeriesYZero_def (R : Type*) [CommRing R] (k : ℕ) :
    genSeriesYZero R k = MvPowerSeries.subst (yZeroSubst R k) (genSeries R k) := rfl

@[simp, grind =]
theorem genSeriesYZero_zero (R : Type*) [CommRing R] : genSeriesYZero R 0 = 1 := by
  rw [genSeriesYZero_def, genSeries_zero,
    ← MvPowerSeries.substAlgHom_apply (R := R) (hasSubst_yZeroSubst R 0), map_one]

/-- Coefficient formula confirming $Q_k(x_1, \dots, x_k, 0) =
\sum_{\lambda \in \Lambda(k)} \mathbf{x}^\lambda$. -/
@[simp]
theorem coeff_genSeriesYZero (R : Type*) [CommRing R] (k : ℕ) (d : Fin k →₀ ℕ) :
    MvPowerSeries.coeff d (genSeriesYZero R k) =
      if Antitone (fun i : Fin k ↦ d i) ∧ ∀ i : Fin k, 1 ≤ d i then 1 else 0 := by
  rw [genSeriesYZero_def, MvPowerSeries.coeff_subst (hasSubst_yZeroSubst R k)]
  let e₀ : Fin (k + 1) →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (Fin.lastCases 0 fun i : Fin k ↦ d i)
  have hprod_eq : ∀ e : Fin (k + 1) →₀ ℕ, e (Fin.last k) = 0 →
      (e.prod fun s p ↦ yZeroSubst R k s ^ p) =
        MvPowerSeries.monomial (Finsupp.equivFunOnFinite.symm fun i : Fin k ↦ e i.castSucc) 1 := by
    intro e he0
    rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_castSucc,
      yZeroSubst_last, he0, pow_zero, mul_one]
    simp only [yZeroSubst_castSucc]
    have hmon : ∀ i : Fin k, (MvPowerSeries.X i : MvPowerSeries (Fin k) R) ^ e i.castSucc =
        MvPowerSeries.monomial (Finsupp.single i (e i.castSucc)) 1 := fun i ↦ by
      rw [MvPowerSeries.X_def, monomial_one_pow, Finsupp.smul_single, smul_eq_mul, mul_one]
    simp_rw [hmon]
    have hfin : ∀ s : Finset (Fin k),
        (∏ i ∈ s, (MvPowerSeries.monomial (Finsupp.single i (e i.castSucc)) 1 :
          MvPowerSeries (Fin k) R)) =
        MvPowerSeries.monomial (∑ i ∈ s, Finsupp.single i (e i.castSucc)) 1 := by
      intro s; induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ihs =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, ihs,
          MvPowerSeries.monomial_mul_monomial, one_mul]
    rw [hfin]
    congr 2; ext j
    rw [Finsupp.finsetSum_apply, Finset.sum_eq_single j]
    · simp
    · intro b _ hb; exact Finsupp.single_eq_of_ne hb.symm
    · intro hnj; exact absurd (Finset.mem_univ j) hnj
  rw [finsum_eq_single _ e₀]
  · have he₀_last : e₀ (Fin.last k) = 0 := by simp [e₀]
    have he₀_cast : (Finsupp.equivFunOnFinite.symm fun i : Fin k ↦ e₀ i.castSucc) = d := by
      ext i; simp [e₀]
    rw [hprod_eq e₀ he₀_last, he₀_cast, MvPowerSeries.coeff_monomial_same, smul_eq_mul, mul_one,
      coeff_genSeries]
    dsimp only
    rw [he₀_cast, he₀_last]
    split_ifs with hv
    · rw [coeff_intervalPoly_zero, map_one]
    · rfl
  · intro e he_ne
    by_cases he0 : e (Fin.last k) = 0
    · rw [hprod_eq e he0, MvPowerSeries.coeff_monomial]
      have hne_d : d ≠ (Finsupp.equivFunOnFinite.symm fun i : Fin k ↦ e i.castSucc) := by
        intro h_eq
        apply he_ne; ext s
        cases s using Fin.lastCases with
        | last => simp [e₀, he0]
        | cast i =>
          have hi := congrArg (fun f : Fin k →₀ ℕ ↦ f i) h_eq
          simpa [e₀] using hi.symm
      rw [ite_eq_right hne_d, smul_zero]
    · rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_castSucc,
        yZeroSubst_last, zero_pow he0, mul_zero, map_zero, smul_zero]

/-- Square-free monomial $p_m = x_1 \cdots x_m \in R\llbracket x_1, \dots, x_k \rrbracket$. -/
noncomputable def xSquareFreeMonomial (R : Type*) [CommRing R] (k m : ℕ) :
    MvPowerSeries (Fin k) R :=
  ∏ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.1 < m), MvPowerSeries.X i

theorem xSquareFreeMonomial_def (R : Type*) [CommRing R] (k m : ℕ) :
    xSquareFreeMonomial R k m =
      ∏ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.1 < m), MvPowerSeries.X i := rfl

@[simp]
theorem xSquareFreeMonomial_zero_right (R : Type*) [CommRing R] (k : ℕ) :
    xSquareFreeMonomial R k 0 = 1 := by
  simp [xSquareFreeMonomial_def]

private theorem subst_yZeroSubst_squareFreeMonomial (R : Type*) [CommRing R] (k m : ℕ) :
    MvPowerSeries.subst (yZeroSubst R k) (squareFreeMonomial R k m) =
      xSquareFreeMonomial R k m := by
  rw [squareFreeMonomial_def, xSquareFreeMonomial_def,
    ← MvPowerSeries.substAlgHom_apply (R := R) (hasSubst_yZeroSubst R k), map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [MvPowerSeries.substAlgHom_apply, MvPowerSeries.subst_X (hasSubst_yZeroSubst R k),
    yZeroSubst_castSucc]

private theorem subst_rename_of_injective {σ τ υ R : Type*} [CommRing R] [Finite σ] {g : σ → τ}
    (hg : Function.Injective g) {a : τ → MvPowerSeries υ R} (ha : MvPowerSeries.HasSubst a)
    (p : MvPowerSeries σ R) :
    MvPowerSeries.subst a (MvPowerSeries.rename g p) = MvPowerSeries.subst (a ∘ g) p := by
  rw [MvPowerSeries.rename_eq_subst g,
    MvPowerSeries.subst_comp_subst_apply (MvPowerSeries.HasSubst.X.comp_injective hg) ha]
  congr 1; funext s
  rw [Function.comp_apply, MvPowerSeries.subst_X ha, Function.comp_apply]

private theorem rename_subst_of_injective {σ τ υ R : Type*} [CommRing R] [Finite τ]
    {a : σ → MvPowerSeries τ R} (ha : MvPowerSeries.HasSubst a) {g : τ → υ}
    (hg : Function.Injective g) (p : MvPowerSeries σ R) :
    MvPowerSeries.rename g (MvPowerSeries.subst a p) =
      MvPowerSeries.subst (MvPowerSeries.rename g ∘ a) p := by
  rw [MvPowerSeries.rename_eq_subst g,
    MvPowerSeries.subst_comp_subst_apply ha (MvPowerSeries.HasSubst.X.comp_injective hg)]
  congr 1; funext s
  rw [Function.comp_apply, ← MvPowerSeries.rename_eq_subst g]

private theorem subst_yZeroSubst_rename_embedVars (R : Type*) [CommRing R] {i k : ℕ} (hik : i ≤ k)
    (f : MvPowerSeries (Fin (i + 1)) R) :
    MvPowerSeries.subst (yZeroSubst R k) (MvPowerSeries.rename (embedVars hik) f) =
      MvPowerSeries.rename (Fin.castLE hik) (MvPowerSeries.subst (yZeroSubst R i) f) := by
  rw [subst_rename_of_injective (embedVars hik).injective (hasSubst_yZeroSubst R k),
    rename_subst_of_injective (hasSubst_yZeroSubst R i) (Fin.castLE_injective hik)]
  congr 1; funext s
  cases s using Fin.lastCases with
  | last => simp
  | cast r =>
    rw [Function.comp_apply, embedVars_castSucc, yZeroSubst_castSucc,
      Function.comp_apply, yZeroSubst_castSucc, MvPowerSeries.rename_X]

/-- Recursion at $y = 0$ over any commutative ring `R` (`1 ≤ k`):
$$(1 - p_k) Q_k(x_1, \dots, x_k, 0) = x_k Q_{k-1}(x_1, \dots, x_{k-1}, 0).$$ -/
theorem genSeriesYZero_recursion_commRing (R : Type*) [CommRing R] {k : ℕ} (hk : 1 ≤ k) :
    (1 - xSquareFreeMonomial R k k) * genSeriesYZero R k =
      MvPowerSeries.X ⟨k - 1, by omega⟩ *
        MvPowerSeries.rename (Fin.castLE (Nat.sub_le k 1)) (genSeriesYZero R (k - 1)) := by
  have h := congrArg (MvPowerSeries.substAlgHom (R := R) (hasSubst_yZeroSubst R k))
    (genSeries_recursion_commRing R hk)
  simp only [map_mul, map_sub, map_one, map_add, map_sum, map_pow,
    MvPowerSeries.substAlgHom_apply, MvPowerSeries.subst_X (hasSubst_yZeroSubst R k),
    subst_yZeroSubst_squareFreeMonomial, subst_yZeroSubst_rename_embedVars] at h
  have hzero_sum : ∑ x ∈ Finset.Icc 1 k,
      MvPowerSeries.subst (yZeroSubst R k) (invOneSubYRPow R k x) *
        (yZeroSubst R k (Fin.last k) ^ x * xSquareFreeMonomial R k k *
          (∑ i ∈ Finset.range x,
            MvPowerSeries.subst (yZeroSubst R k)
              (if hik : i ≤ k then MvPowerSeries.rename (embedVars hik) (genSeries R i) else 0)) *
          MvPowerSeries.subst (yZeroSubst R k)
            (MvPowerSeries.subst (substParamZ R k x) (genSeries R (k - x)))) = 0 := by
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    have hr0 : r ≠ 0 := by have := (Finset.mem_Icc.mp hr).1; omega
    simp [zero_pow hr0]
  rw [hzero_sum, add_zero, yZeroSubst_castSucc, ← genSeriesYZero_def, ← genSeriesYZero_def] at h
  exact h

/-- Recursion at $y = 0$ over a field `K` (`1 ≤ k`):
$$Q_k(x_1, \dots, x_k, 0) = \frac{x_k}{1 - p_k} Q_{k-1}(x_1, \dots, x_{k-1}, 0).$$ -/
theorem genSeriesYZero_recursion (K : Type*) [Field K] {k : ℕ} (hk : 1 ≤ k) :
    genSeriesYZero K k =
      (MvPowerSeries.X ⟨k - 1, by omega⟩ / (1 - xSquareFreeMonomial K k k)) *
        MvPowerSeries.rename (Fin.castLE (Nat.sub_le k 1)) (genSeriesYZero K (k - 1)) := by
  have hc0 : MvPowerSeries.constantCoeff (xSquareFreeMonomial K k k) = 0 := by
    rw [xSquareFreeMonomial_def, map_prod]
    exact Finset.prod_eq_zero (i := ⟨0, by omega⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩) (by simp)
  have hc : MvPowerSeries.constantCoeff (1 - xSquareFreeMonomial K k k) ≠ 0 := by
    rw [map_sub, map_one, hc0, sub_zero]; exact one_ne_zero
  have hunit : IsUnit (1 - xSquareFreeMonomial K k k) := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff, map_sub, map_one, hc0, sub_zero]
    exact isUnit_one
  refine hunit.mul_left_cancel ?_
  rw [genSeriesYZero_recursion_commRing K hk, ← mul_assoc, mul_comm (1 - xSquareFreeMonomial K k k),
    mvPowerSeries_div_mul_cancel _ hc]

/-- Finite multivariate product identity over any commutative ring `R`:
$$Q_k(x_1, \dots, x_k, 0) \cdot \prod_{m=1}^k (1 - p_m) = p_k.$$ -/
theorem genSeriesYZero_mul_prod (R : Type*) [CommRing R] (k : ℕ) :
    genSeriesYZero R k * ∏ m ∈ Finset.Icc 1 k, (1 - xSquareFreeMonomial R k m) =
      xSquareFreeMonomial R k k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hren_prod : MvPowerSeries.rename (Fin.castLE (Nat.le_succ k))
        (∏ m ∈ Finset.Icc 1 k, (1 - xSquareFreeMonomial R k m)) =
        ∏ m ∈ Finset.Icc 1 k, (1 - xSquareFreeMonomial R (k + 1) m) := by
      rw [map_prod]
      refine Finset.prod_congr rfl fun m hm ↦ ?_
      have hmk := (Finset.mem_Icc.mp hm).2
      rw [map_sub, map_one, xSquareFreeMonomial_def, xSquareFreeMonomial_def, map_prod]
      congr 1
      refine Finset.prod_bij (fun i _ ↦ Fin.castLE (Nat.le_succ k) i) ?_ ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi
      · intro i₁ _ i₂ _ h; exact Fin.castLE_injective (Nat.le_succ k) h
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact ⟨⟨j.1, lt_of_lt_of_le hj hmk⟩, by simp [hj], Fin.ext rfl⟩
      · intro i _; simp
    have hren_ih := congrArg (MvPowerSeries.rename (Fin.castLE (Nat.le_succ k))) ih
    rw [map_mul, hren_prod] at hren_ih
    have hpk_succ : MvPowerSeries.X ⟨k, Nat.lt_succ_self k⟩ *
        MvPowerSeries.rename (Fin.castLE (Nat.le_succ k)) (xSquareFreeMonomial R k k) =
        xSquareFreeMonomial R (k + 1) (k + 1) := by
      rw [xSquareFreeMonomial_def, xSquareFreeMonomial_def, map_prod]
      have h1 : Finset.univ.filter (fun i : Fin k ↦ i.1 < k) = Finset.univ :=
        Finset.filter_true_of_mem fun i _ ↦ i.isLt
      have h2 : Finset.univ.filter (fun i : Fin (k + 1) ↦ i.1 < k + 1) = Finset.univ :=
        Finset.filter_true_of_mem fun i _ ↦ i.isLt
      rw [h1, h2, Fin.prod_univ_castSucc]
      simp only [MvPowerSeries.rename_X]
      change MvPowerSeries.X (Fin.last k) * (∏ i : Fin k, MvPowerSeries.X i.castSucc) = _
      exact mul_comm _ _
    rw [hsplit, Finset.prod_insert (by simp), ← mul_assoc,
      mul_comm (genSeriesYZero R (k + 1)), genSeriesYZero_recursion_commRing R (Nat.succ_pos k),
      mul_assoc]
    change MvPowerSeries.X ⟨k, Nat.lt_succ_self k⟩ *
      (MvPowerSeries.rename (Fin.castLE (Nat.le_succ k)) (genSeriesYZero R k) *
        ∏ m ∈ Finset.Icc 1 k, (1 - xSquareFreeMonomial R (k + 1) m)) = _
    rw [hren_ih, hpk_succ]

/-- Classical finite multivariate product formula over a field `K`:
$$\sum_{\lambda \in \Lambda(k)} \mathbf{x}^\lambda = p_k \cdot \prod_{m=1}^k (1 - p_m)^{-1}.$$ -/
theorem genSeriesYZero_eq_prod_inv (K : Type*) [Field K] (k : ℕ) :
    genSeriesYZero K k =
      xSquareFreeMonomial K k k * ∏ m ∈ Finset.Icc 1 k, (1 - xSquareFreeMonomial K k m)⁻¹ := by
  have hc_ne : ∀ m ∈ Finset.Icc 1 k,
      MvPowerSeries.constantCoeff (1 - xSquareFreeMonomial K k m) ≠ 0 := fun m hm ↦ by
    have hm1 := (Finset.mem_Icc.mp hm).1
    have hmk := (Finset.mem_Icc.mp hm).2
    have hc0 : MvPowerSeries.constantCoeff (xSquareFreeMonomial K k m) = 0 := by
      rw [xSquareFreeMonomial_def, map_prod]
      exact Finset.prod_eq_zero (i := ⟨0, by omega⟩)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm1⟩) (by simp)
    rw [map_sub, map_one, hc0, sub_zero]; exact one_ne_zero
  have hunit : IsUnit (∏ m ∈ Finset.Icc 1 k, (1 - xSquareFreeMonomial K k m)) :=
    Finset.prod_induction _ IsUnit (fun _ _ ha hb ↦ ha.mul hb) isUnit_one fun m hm ↦ by
      rw [MvPowerSeries.isUnit_iff_constantCoeff]; exact (hc_ne m hm).isUnit
  refine hunit.mul_right_cancel ?_
  rw [genSeriesYZero_mul_prod K k, mul_assoc, ← Finset.prod_mul_distrib]
  have h1 : (∏ m ∈ Finset.Icc 1 k,
      (1 - xSquareFreeMonomial K k m)⁻¹ * (1 - xSquareFreeMonomial K k m)) = 1 :=
    Finset.prod_eq_one fun m hm ↦ MvPowerSeries.inv_mul_cancel _ (hc_ne m hm)
  rw [h1, mul_one]

/-- Univariate cleared-denominator identity over any commutative ring `R`:
$$\left(\sum_{n=0}^\infty c_{k, n} X^n\right) \cdot \prod_{m=1}^k (1 - X^m) = X^k.$$ -/
theorem subst_diagZeroSubst_genSeries_mul_prod (R : Type*) [CommRing R] (k : ℕ) :
    (PowerSeries.mk fun n ↦ (countPartitionsOfLen k n : R)) *
        ∏ m ∈ Finset.Icc 1 k, (1 - (PowerSeries.X : R⟦X⟧) ^ m) =
      (PowerSeries.X : R⟦X⟧) ^ k := by
  let diagX : Fin k → R⟦X⟧ := fun _ ↦ PowerSeries.X
  have hdiag : MvPowerSeries.HasSubst diagX :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ ↦ PowerSeries.constantCoeff_X
  have hcomp : MvPowerSeries.subst diagX (genSeriesYZero R k) =
      MvPowerSeries.subst (diagZeroSubst R k) (genSeries R k) := by
    rw [genSeriesYZero_def, MvPowerSeries.subst_comp_subst_apply (hasSubst_yZeroSubst R k) hdiag]
    congr 1; funext s
    cases s using Fin.lastCases with
    | last =>
      rw [yZeroSubst_last, ← MvPowerSeries.substAlgHom_apply (R := R) hdiag, map_zero]
      change (0 : R⟦X⟧) = (Fin.lastCases 0 (fun _ ↦ PowerSeries.X) : Fin (k + 1) → R⟦X⟧)
        (Fin.last k)
      dsimp only
      rw [Fin.lastCases_last]
    | cast i =>
      rw [yZeroSubst_castSucc, MvPowerSeries.subst_X hdiag]
      change diagX i = (Fin.lastCases 0 (fun _ ↦ PowerSeries.X) : Fin (k + 1) → R⟦X⟧) i.castSucc
      dsimp only
      rw [Fin.lastCases_castSucc]
  have hmon : ∀ m ≤ k, MvPowerSeries.subst diagX (xSquareFreeMonomial R k m) =
      (PowerSeries.X : R⟦X⟧) ^ m := fun m hmk ↦ by
    rw [xSquareFreeMonomial_def, ← MvPowerSeries.substAlgHom_apply (R := R) hdiag, map_prod]
    have hcard : (Finset.univ.filter (fun i : Fin k ↦ i.1 < m)).card = m := by
      have hbij : (Finset.univ.filter (fun i : Fin k ↦ i.1 < m)).card = (Finset.range m).card :=
        Finset.card_bij (fun i _ ↦ i.1)
          (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
          (fun _ _ _ _ h ↦ Fin.ext h)
          (fun b hb ↦ ⟨⟨b, lt_of_lt_of_le (Finset.mem_range.mp hb) hmk⟩,
            by simp [Finset.mem_range.mp hb], rfl⟩)
      simpa using hbij
    simp [MvPowerSeries.subst_X hdiag, diagX, hcard]
  have hmul := congrArg (MvPowerSeries.substAlgHom (R := R) hdiag) (genSeriesYZero_mul_prod R k)
  simp only [map_mul, map_prod, map_sub, map_one, MvPowerSeries.substAlgHom_apply] at hmul
  rw [hcomp, subst_diagZeroSubst_genSeries R k, hmon k le_rfl] at hmul
  have hprod_eq : (∏ x ∈ Finset.Icc 1 k, (1 - MvPowerSeries.subst diagX
        (xSquareFreeMonomial R k x))) =
      ∏ m ∈ Finset.Icc 1 k, (1 - (PowerSeries.X : R⟦X⟧) ^ m) :=
    Finset.prod_congr rfl fun m hm ↦ by rw [hmon m (Finset.mem_Icc.mp hm).2]
  rwa [hprod_eq] at hmul

/-- Univariate classical formula over a field `K`:
$$\sum_{n=0}^\infty c_{k, n} X^n = X^k \cdot \prod_{m=1}^k (1 - X^m)^{-1}.$$ -/
theorem subst_diagZeroSubst_genSeries_eq_prod_inv (K : Type*) [Field K] (k : ℕ) :
    (PowerSeries.mk fun n ↦ (countPartitionsOfLen k n : K)) =
      (PowerSeries.X : K⟦X⟧) ^ k *
        ∏ m ∈ Finset.Icc 1 k, (1 - (PowerSeries.X : K⟦X⟧) ^ m)⁻¹ := by
  have hc_ne : ∀ m ∈ Finset.Icc 1 k,
      PowerSeries.constantCoeff (1 - (PowerSeries.X : K⟦X⟧) ^ m) ≠ 0 := fun m hm ↦ by
    have hm0 : m ≠ 0 := by have := (Finset.mem_Icc.mp hm).1; omega
    rw [map_sub, map_one, map_pow, PowerSeries.constantCoeff_X, zero_pow hm0, sub_zero]
    exact one_ne_zero
  have hunit : IsUnit (∏ m ∈ Finset.Icc 1 k, (1 - (PowerSeries.X : K⟦X⟧) ^ m)) :=
    Finset.prod_induction _ IsUnit (fun _ _ ha hb ↦ ha.mul hb) isUnit_one fun m hm ↦ by
      rw [PowerSeries.isUnit_iff_constantCoeff]; exact (hc_ne m hm).isUnit
  refine hunit.mul_right_cancel ?_
  rw [subst_diagZeroSubst_genSeries_mul_prod K k, mul_assoc, ← Finset.prod_mul_distrib]
  have h1 : (∏ m ∈ Finset.Icc 1 k,
      (1 - (PowerSeries.X : K⟦X⟧) ^ m)⁻¹ * (1 - (PowerSeries.X : K⟦X⟧) ^ m)) = 1 :=
    Finset.prod_eq_one fun m hm ↦ PowerSeries.inv_mul_cancel _ (hc_ne m hm)
  rw [h1, mul_one]

/-! ### 3. Infinite-Variable Specializations for $Q = \sum_{k=0}^\infty Q_k$ -/

/-- Substitution `Option ℕ → MvPowerSeries ℕ R` sending `none ↦ 0` ($y \mapsto 0$) and
`some i ↦ X i` ($x_{i+1} \mapsto x_{i+1}$). -/
noncomputable def yZeroSubstInf (R : Type*) [CommRing R] : Option ℕ → MvPowerSeries ℕ R
  | none => 0
  | some i => MvPowerSeries.X i

theorem hasSubst_yZeroSubstInf (R : Type*) [CommRing R] :
    MvPowerSeries.HasSubst (yZeroSubstInf R) where
  const_coeff s := by cases s <;> simp [yZeroSubstInf, IsNilpotent.zero]
  coeff_zero d := by
    refine Set.Subsingleton.finite fun s₁ hs₁ s₂ hs₂ ↦ ?_
    simp only [Set.mem_ofPred_eq, ne_eq] at hs₁ hs₂
    cases s₁ with
    | none => simp [yZeroSubstInf] at hs₁
    | some i₁ =>
      cases s₂ with
      | none => simp [yZeroSubstInf] at hs₂
      | some i₂ =>
        simp only [yZeroSubstInf, MvPowerSeries.coeff_X] at hs₁ hs₂
        split_ifs at hs₁ with h1
        · split_ifs at hs₂ with h2
          · rw [h1] at h2
            exact congrArg some (Finsupp.single_left_injective one_ne_zero h2)
          · exact absurd rfl hs₂
        · exact absurd rfl hs₁

/-- Infinite-variable $y = 0$ specialization $Q(x_1, x_2, \dots, 0) = \sum_{\lambda \in \Lambda}
\mathbf{x}^\lambda \in R\llbracket x_0, x_1, \dots \rrbracket$. -/
noncomputable def fullGenSeriesYZero (R : Type*) [CommRing R] : MvPowerSeries ℕ R :=
  MvPowerSeries.subst (yZeroSubstInf R) (fullGenSeries R)

/-- Square-free monomial $p_k = x_0 \cdots x_{k-1} \in R\llbracket x_0, x_1, \dots \rrbracket$. -/
noncomputable def infSquareFreeMonomial (R : Type*) [CommRing R] (k : ℕ) : MvPowerSeries ℕ R :=
  ∏ i ∈ Finset.range k, MvPowerSeries.X i

/-- Geometric inverse series $(1 - p_m)^{-1} = \sum_{s=0}^\infty p_m^s$ in `MvPowerSeries ℕ R`. -/
noncomputable def invOneSubInfMonomial (R : Type*) [CommRing R] (m : ℕ) : MvPowerSeries ℕ R :=
  fun e ↦ if e 0 • (∑ i ∈ Finset.range m, Finsupp.single i 1) = e then 1 else 0

private theorem coeff_invOneSubInfMonomial (R : Type*) [CommRing R] (m : ℕ) (e : ℕ →₀ ℕ) :
    MvPowerSeries.coeff e (invOneSubInfMonomial R m) =
      if e 0 • (∑ i ∈ Finset.range m, Finsupp.single i 1) = e then 1 else 0 := rfl

private theorem infSquareFreeMonomial_eq_monomial (R : Type*) [CommRing R] (m : ℕ) :
    infSquareFreeMonomial R m =
      MvPowerSeries.monomial (∑ i ∈ Finset.range m, Finsupp.single i 1) 1 := by
  rw [infSquareFreeMonomial]
  induction m with
  | zero => simp [MvPowerSeries.monomial_zero_eq_C]
  | succ m ih =>
    rw [Finset.prod_range_succ, Finset.sum_range_succ, ih, MvPowerSeries.X_def,
      MvPowerSeries.monomial_mul_monomial, one_mul]

private theorem one_sub_infSquareFreeMonomial_mul_inv (R : Type*) [CommRing R] {m : ℕ}
    (hm : 1 ≤ m) :
    (1 - infSquareFreeMonomial R m) * invOneSubInfMonomial R m = 1 := by
  ext e
  rw [sub_mul, one_mul, map_sub, infSquareFreeMonomial_eq_monomial,
    MvPowerSeries.coeff_monomial_mul, one_mul, MvPowerSeries.coeff_one, coeff_invOneSubInfMonomial]
  set pmExp : ℕ →₀ ℕ := ∑ i ∈ Finset.range m, Finsupp.single i 1
  have hpm0 : pmExp 0 = 1 := by
    rw [Finsupp.finsetSum_apply, Finset.sum_eq_single 0]
    · exact Finsupp.single_eq_same
    · intro i _ hi; exact Finsupp.single_eq_of_ne hi.symm
    · intro hni; exact absurd (Finset.mem_range.mpr hm) hni
  by_cases he0 : e = 0
  · subst he0
    have hnot : ¬(pmExp ≤ 0) := fun hle ↦ by have := hle 0; rw [hpm0] at this; simp at this
    rw [Finsupp.coe_zero, Pi.zero_apply, zero_smul, ite_eq_left rfl, ite_eq_right hnot, sub_zero]
  · rw [ite_eq_right he0]
    by_cases hex : e 0 • pmExp = e
    · have hs1 : 1 ≤ e 0 := by
        rcases Nat.eq_zero_or_pos (e 0) with h0 | hpos
        · rw [h0, zero_smul] at hex; exact absurd hex.symm he0
        · exact hpos
      have hle : pmExp ≤ e := by
        rw [← hex]; intro x; rw [Finsupp.smul_apply, smul_eq_mul]
        exact Nat.le_mul_of_pos_left _ hs1
      have hsub : e - pmExp = (e 0 - 1) • pmExp := by
        conv_lhs => rw [← hex]
        ext x; rw [Finsupp.tsub_apply, Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul,
          smul_eq_mul, ← Nat.sub_one_mul]
      have hsub0 : (e - pmExp) 0 = e 0 - 1 := by rw [Finsupp.tsub_apply, hpm0]
      rw [ite_eq_left hex, ite_eq_left hle, coeff_invOneSubInfMonomial, hsub0, hsub,
        ite_eq_left rfl, sub_self]
    · rw [ite_eq_right hex]
      split_ifs with hle
      · rw [coeff_invOneSubInfMonomial]
        split_ifs with hex'
        · exfalso; apply hex
          have hsub0 : (e - pmExp) 0 + 1 = e 0 := by
            rw [Finsupp.tsub_apply, hpm0]
            have := hle 0; rw [hpm0] at this; omega
          rw [← hsub0, add_smul, one_smul, hex', tsub_add_cancel_of_le hle]
        · exact sub_zero 0
      · exact sub_zero 0

theorem invOneSubInfMonomial_eq_inv (K : Type*) [Field K] {m : ℕ} (hm : 1 ≤ m) :
    invOneSubInfMonomial K m = (1 - infSquareFreeMonomial K m)⁻¹ := by
  have hc : MvPowerSeries.constantCoeff (1 - infSquareFreeMonomial K m) ≠ 0 := by
    rw [map_sub, map_one, infSquareFreeMonomial, map_prod,
      Finset.prod_eq_zero (i := 0) (Finset.mem_range.mpr hm) (by simp), sub_zero]
    exact one_ne_zero
  have hunit : IsUnit (1 - infSquareFreeMonomial K m) := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff]; exact hc.isUnit
  refine hunit.mul_left_cancel ?_
  rw [one_sub_infSquareFreeMonomial_mul_inv K hm, MvPowerSeries.mul_inv_cancel _ hc]

private theorem rename_genSeriesYZero_eq_term (R : Type*) [CommRing R] (k : ℕ) :
    MvPowerSeries.subst (yZeroSubstInf R)
        (MvPowerSeries.rename (embedVarsInf k) (genSeries R k)) =
      infSquareFreeMonomial R k * ∏ m ∈ Finset.Icc 1 k, invOneSubInfMonomial R m := by
  have hren : MvPowerSeries.subst (yZeroSubstInf R)
      (MvPowerSeries.rename (embedVarsInf k) (genSeries R k)) =
      MvPowerSeries.rename (Fin.val : Fin k → ℕ) (genSeriesYZero R k) := by
    rw [genSeriesYZero_def,
      subst_rename_of_injective (embedVarsInf k).injective (hasSubst_yZeroSubstInf R),
      rename_subst_of_injective (hasSubst_yZeroSubst R k) Fin.val_injective]
    congr 1; funext s
    cases s using Fin.lastCases <;> simp [yZeroSubstInf]
  rw [hren]
  have hunit : IsUnit (∏ m ∈ Finset.Icc 1 k, (1 - infSquareFreeMonomial R m)) :=
    Finset.prod_induction _ IsUnit (fun _ _ ha hb ↦ ha.mul hb) isUnit_one fun m hm ↦ by
      have hm1 := (Finset.mem_Icc.mp hm).1
      rw [MvPowerSeries.isUnit_iff_constantCoeff, map_sub, map_one, infSquareFreeMonomial, map_prod,
        Finset.prod_eq_zero (i := 0) (Finset.mem_range.mpr hm1) (by simp), sub_zero]
      exact isUnit_one
  refine hunit.mul_right_cancel ?_
  have hren_prod : MvPowerSeries.rename (Fin.val : Fin k → ℕ)
      (∏ m ∈ Finset.Icc 1 k, (1 - xSquareFreeMonomial R k m)) =
      ∏ m ∈ Finset.Icc 1 k, (1 - infSquareFreeMonomial R m) := by
    rw [map_prod]
    refine Finset.prod_congr rfl fun m hm ↦ ?_
    have hmk := (Finset.mem_Icc.mp hm).2
    rw [map_sub, map_one, xSquareFreeMonomial_def, infSquareFreeMonomial, map_prod]
    congr 1
    refine Finset.prod_bij (fun i _ ↦ i.1) ?_ ?_ ?_ ?_
    · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    · intro _ _ _ _ h; exact Fin.ext h
    · intro j hj; exact ⟨⟨j, lt_of_lt_of_le (Finset.mem_range.mp hj) hmk⟩,
        by simp [Finset.mem_range.mp hj], rfl⟩
    · intro i _; simp
  have hren_pk : MvPowerSeries.rename (Fin.val : Fin k → ℕ) (xSquareFreeMonomial R k k) =
      infSquareFreeMonomial R k := by
    rw [xSquareFreeMonomial_def, infSquareFreeMonomial, map_prod]
    refine Finset.prod_bij (fun i _ ↦ i.1) ?_ ?_ ?_ ?_
    · intro i _; exact Finset.mem_range.mpr i.isLt
    · intro _ _ _ _ h; exact Fin.ext h
    · intro j hj; exact ⟨⟨j, Finset.mem_range.mp hj⟩, by simp, rfl⟩
    · intro i _; simp
  have hmul := congrArg (MvPowerSeries.rename (Fin.val : Fin k → ℕ)) (genSeriesYZero_mul_prod R k)
  rw [map_mul, hren_prod, hren_pk] at hmul
  rw [hmul, mul_assoc, ← Finset.prod_mul_distrib]
  have h1 : (∏ m ∈ Finset.Icc 1 k,
      invOneSubInfMonomial R m * (1 - infSquareFreeMonomial R m)) = 1 :=
    Finset.prod_eq_one fun m hm ↦ by
      rw [mul_comm, one_sub_infSquareFreeMonomial_mul_inv R (Finset.mem_Icc.mp hm).1]
  rw [h1, mul_one]

private theorem coeff_subst_yZeroSubstInf {R : Type*} [CommRing R] (e : ℕ →₀ ℕ)
    (F : MvPowerSeries (Option ℕ) R) :
    MvPowerSeries.coeff e (MvPowerSeries.subst (yZeroSubstInf R) F) =
      MvPowerSeries.coeff (Finsupp.embDomain ⟨some, Option.some_injective ℕ⟩ e) F := by
  let embSome : ℕ ↪ Option ℕ := ⟨some, Option.some_injective ℕ⟩
  let d₀ := Finsupp.embDomain embSome e
  have hprod_some : ∀ (d : Option ℕ →₀ ℕ) (s : Finset (Option ℕ)), none ∉ s →
      (∏ a ∈ s, yZeroSubstInf R a ^ d a) =
        MvPowerSeries.monomial
          (∑ a ∈ s, Option.elim a 0 fun i ↦ Finsupp.single i (d (some i))) 1 := by
    intro d s hs_none
    classical
    induction s using Finset.induction_on with
    | empty => simp [MvPowerSeries.monomial_zero_eq_C]
    | insert a s ha ihs =>
      have ha_none : a ≠ none := fun h ↦ hs_none (h ▸ Finset.mem_insert_self a s)
      have hs' : none ∉ s := fun h ↦ hs_none (Finset.mem_insert_of_mem h)
      rcases Option.ne_none_iff_exists'.mp ha_none with ⟨i, rfl⟩
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ihs hs']
      simp only [yZeroSubstInf, Option.elim_some]
      rw [MvPowerSeries.X_def, monomial_one_pow, Finsupp.smul_single, smul_eq_mul, mul_one,
        MvPowerSeries.monomial_mul_monomial, one_mul]
  rw [MvPowerSeries.coeff_subst (hasSubst_yZeroSubstInf R), finsum_eq_single _ d₀]
  · have hd₀_none : none ∉ d₀.support := by
      rw [Finsupp.mem_support_iff, not_not]
      exact Finsupp.embDomain_of_notMem_range embSome e none (by rintro ⟨i, hi⟩; cases hi)
    rw [Finsupp.prod, hprod_some d₀ d₀.support hd₀_none]
    have hsum_e : (∑ a ∈ d₀.support, Option.elim a 0 fun i ↦ Finsupp.single i (d₀ (some i))) =
        e := by
      ext j
      rw [Finsupp.finsetSum_apply]
      by_cases hj : e j = 0
      · rw [hj, Finset.sum_eq_zero]
        intro a ha
        cases a with
        | none => exact absurd ha hd₀_none
        | some i =>
          simp only [Option.elim_some]
          by_cases hij : i = j
          · subst hij
            change (Finsupp.single i (d₀ (embSome i))) i = 0
            rw [Finsupp.embDomain_apply_self, hj]; simp
          · exact Finsupp.single_eq_of_ne (Ne.symm hij)
      · have hmem : some j ∈ d₀.support := by
          rw [Finsupp.mem_support_iff]
          change d₀ (embSome j) ≠ 0
          rwa [Finsupp.embDomain_apply_self]
        rw [Finset.sum_eq_single (some j)]
        · simp only [Option.elim_some, Finsupp.single_eq_same]
          change d₀ (embSome j) = e j
          exact Finsupp.embDomain_apply_self _ _ _
        · intro b hb hne
          cases b with
          | none => exact absurd hb hd₀_none
          | some i =>
            simp only [Option.elim_some]
            exact Finsupp.single_eq_of_ne fun hij ↦ hne (congrArg some hij.symm)
        · intro hni; exact absurd hmem hni
    rw [hsum_e, MvPowerSeries.coeff_monomial_same, smul_eq_mul, mul_one]
  · intro d hd_ne
    by_cases hd_none : none ∈ d.support
    · rw [Finsupp.prod, Finset.prod_eq_zero hd_none]
      · simp
      · rw [Finsupp.mem_support_iff] at hd_none
        simp [yZeroSubstInf, zero_pow hd_none]
    · rw [Finsupp.prod, hprod_some d d.support hd_none, MvPowerSeries.coeff_monomial]
      have hne_e : e ≠ (∑ a ∈ d.support, Option.elim a 0 fun i ↦ Finsupp.single i (d (some i))) :=
        fun heq ↦ hd_ne <| Finsupp.ext fun s ↦ by
          cases s with
          | none =>
            have h1 : d none = 0 := not_not.mp (Finsupp.mem_support_iff.not.mp hd_none)
            have h2 : d₀ none = 0 :=
              Finsupp.embDomain_of_notMem_range embSome e none (by rintro ⟨i, hi⟩; cases hi)
            rw [h1, h2]
          | some j =>
            have hj := congrArg (fun f : ℕ →₀ ℕ ↦ f j) heq
            rw [Finsupp.finsetSum_apply] at hj
            change d (some j) = d₀ (embSome j)
            rw [Finsupp.embDomain_apply_self, hj]
            by_cases hmem : some j ∈ d.support
            · rw [Finset.sum_eq_single (some j)]
              · simp
              · intro b hb hne
                cases b with
                | none => exact absurd hb hd_none
                | some i =>
                  simp only [Option.elim_some]
                  exact Finsupp.single_eq_of_ne fun hij ↦ hne (congrArg some hij.symm)
              · intro hni; exact absurd hmem hni
            · have hdj : d (some j) = 0 := not_not.mp (Finsupp.mem_support_iff.not.mp hmem)
              rw [hdj, Finset.sum_eq_zero]
              intro b hb
              cases b with
              | none => exact absurd hb hd_none
              | some i =>
                simp only [Option.elim_some]
                by_cases hij : i = j
                · subst hij; exact absurd hb hmem
                · exact Finsupp.single_eq_of_ne (Ne.symm hij)
      rw [ite_eq_right hne_e, smul_zero]

private theorem coeff_infSquareFreeMonomial_mul_eq_zero_of_gt {R : Type*} [CommRing R]
    {e : ℕ →₀ ℕ} {k : ℕ} (hk : e.support.sup (· + 1) < k) (G : MvPowerSeries ℕ R) :
    MvPowerSeries.coeff e (infSquareFreeMonomial R k * G) = 0 := by
  rw [infSquareFreeMonomial_eq_monomial, MvPowerSeries.coeff_monomial_mul, one_mul]
  have hnot : ¬((∑ i ∈ Finset.range k, Finsupp.single i 1) ≤ e) := by
    intro hle
    have h1 := hle (k - 1)
    rw [Finsupp.finsetSum_apply, Finset.sum_eq_single (k - 1)] at h1
    · rw [Finsupp.single_eq_same] at h1
      have hmem : k - 1 ∈ e.support := Finsupp.mem_support_iff.mpr (by omega)
      have hsup : (k - 1) + 1 ≤ e.support.sup (· + 1) := Finset.le_sup (f := (· + 1)) hmem
      omega
    · intro b _ hb; exact Finsupp.single_eq_of_ne hb.symm
    · intro hni; exact absurd (Finset.mem_range.mpr (by omega)) hni
  exact ite_eq_right hnot

private theorem sum_infSquareFreeMonomial_mul_prod (R : Type*) [CommRing R] (N : ℕ) :
    (∑ k ∈ Finset.range (N + 1),
        infSquareFreeMonomial R k * ∏ m ∈ Finset.Icc 1 k, invOneSubInfMonomial R m) =
      ∏ m ∈ Finset.Icc 1 N, invOneSubInfMonomial R m := by
  induction N with
  | zero => simp [infSquareFreeMonomial]
  | succ N ih =>
    have hsplit : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [Finset.sum_range_succ, ih, hsplit, Finset.prod_insert (by simp)]
    set P := ∏ m ∈ Finset.Icc 1 N, invOneSubInfMonomial R m
    have hinv := one_sub_infSquareFreeMonomial_mul_inv R (m := N + 1) (Nat.succ_pos N)
    calc P + infSquareFreeMonomial R (N + 1) * (invOneSubInfMonomial R (N + 1) * P)
        = P * (((1 - infSquareFreeMonomial R (N + 1)) * invOneSubInfMonomial R (N + 1)) +
            infSquareFreeMonomial R (N + 1) * invOneSubInfMonomial R (N + 1)) := by
          rw [hinv]; ring
      _ = P * (((1 - infSquareFreeMonomial R (N + 1)) + infSquareFreeMonomial R (N + 1)) *
            invOneSubInfMonomial R (N + 1)) := by ring
      _ = invOneSubInfMonomial R (N + 1) * P := by ring

/-- Infinite sum representation of $Q(x_1, x_2, \dots, 0)$ over any commutative ring `R`:
$$Q(x_1, x_2, \dots, 0) =
\sum'_{k=0}^\infty \left(p_k \cdot \prod_{m=1}^k (1 - p_m)^{-1}\right).$$ -/
theorem hasSum_fullGenSeriesYZero_prod (R : Type*) [CommRing R] [TopologicalSpace R] :
    HasSum (fun k : ℕ ↦ infSquareFreeMonomial R k * ∏ m ∈ Finset.Icc 1 k, invOneSubInfMonomial R m)
      (fullGenSeriesYZero R) := by
  rw [MvPowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]
  intro e
  set N := e.support.sup (· + 1)
  have hcoeff_full : MvPowerSeries.coeff e (fullGenSeriesYZero R) =
      ∑ k ∈ Finset.range (N + 1),
        MvPowerSeries.coeff e
          (infSquareFreeMonomial R k * ∏ m ∈ Finset.Icc 1 k, invOneSubInfMonomial R m) := by
    rw [fullGenSeriesYZero, coeff_subst_yZeroSubstInf, coeff_fullGenSeries_eq_finsum]
    have hterm : ∀ k : ℕ,
        MvPowerSeries.coeff (Finsupp.embDomain ⟨some, Option.some_injective ℕ⟩ e)
          (MvPowerSeries.rename (embedVarsInf k) (genSeries R k)) =
        MvPowerSeries.coeff e
          (infSquareFreeMonomial R k * ∏ m ∈ Finset.Icc 1 k, invOneSubInfMonomial R m) := by
      intro k
      rw [← coeff_subst_yZeroSubstInf, rename_genSeriesYZero_eq_term]
    simp_rw [hterm]
    refine finsum_eq_sum_of_support_subset _ (s := Finset.range (N + 1)) fun k hk ↦ ?_
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hge
    exact hk (coeff_infSquareFreeMonomial_mul_eq_zero_of_gt (by omega) _)
  rw [HasSum]
  refine tendsto_atTop_of_eventually_const (i₀ := Finset.range (N + 1)) fun s hs ↦ ?_
  rw [hcoeff_full]
  symm
  exact Finset.sum_subset hs fun k _ hk_not ↦
    coeff_infSquareFreeMonomial_mul_eq_zero_of_gt
      (by rw [Finset.mem_range] at hk_not; omega) _

/-- Infinite sum representation of $Q(x_1, x_2, \dots, 0)$ over a field `K`. -/
theorem hasSum_fullGenSeriesYZero_prod_field (K : Type*) [Field K] [TopologicalSpace K] :
    HasSum (fun k : ℕ ↦
        infSquareFreeMonomial K k * ∏ m ∈ Finset.Icc 1 k, (1 - infSquareFreeMonomial K m)⁻¹)
      (fullGenSeriesYZero K) := by
  refine (hasSum_fullGenSeriesYZero_prod K).congr_fun fun k ↦ ?_
  congr 1
  exact Finset.prod_congr rfl fun m hm ↦
    (invOneSubInfMonomial_eq_inv K (Finset.mem_Icc.mp hm).1).symm

private theorem coeff_mul_invOneSubInfMonomial_of_eq_zero {R : Type*} [CommRing R]
    {e : ℕ →₀ ℕ} {m : ℕ} (hem : e m = 0) (F : MvPowerSeries ℕ R) :
    MvPowerSeries.coeff e (F * invOneSubInfMonomial R (m + 1)) = MvPowerSeries.coeff e F := by
  rw [MvPowerSeries.coeff_mul, Finset.sum_eq_single (e, 0)]
  · rw [coeff_invOneSubInfMonomial, Finsupp.coe_zero, Pi.zero_apply, zero_smul,
      ite_eq_left rfl, mul_one]
  · rintro ⟨u, v⟩ hp hne
    rw [Finset.mem_antidiagonal] at hp; dsimp only at hp ⊢
    rw [coeff_invOneSubInfMonomial]
    split_ifs with hex
    · rcases Nat.eq_zero_or_pos (v 0) with hv0 | hv_pos
      · exfalso; apply hne
        rw [hv0, zero_smul] at hex
        subst hex
        rw [add_zero] at hp
        exact Prod.ext hp rfl
      · exfalso
        have hm_eq := congrArg (fun f : ℕ →₀ ℕ ↦ f m) hp
        rw [← hex, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.finsetSum_apply,
          Finset.sum_eq_single m (fun b _ hb ↦ Finsupp.single_eq_of_ne hb.symm)
            (fun hni ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) hni),
          Finsupp.single_eq_same, hem] at hm_eq
        omega
    · exact mul_zero _
  · intro hni; exact absurd (Finset.mem_antidiagonal.mpr (add_zero e)) hni

/-- Infinite product identity for $Q(x_1, x_2, \dots, 0)$ over any commutative ring `R`:
$$Q(x_1, x_2, \dots, 0) = \prod'_{k=0}^\infty (1 - p_{k+1})^{-1}.$$ -/
theorem hasProd_fullGenSeriesYZero (R : Type*) [CommRing R] [TopologicalSpace R] :
    HasProd (fun k : ℕ ↦ invOneSubInfMonomial R (k + 1)) (fullGenSeriesYZero R) := by
  rw [HasProd, MvPowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
  intro e
  set N := e.support.sup (· + 1)
  refine tendsto_atTop_of_eventually_const (i₀ := Finset.range N) fun s hs ↦ ?_
  have hs_split : s = Finset.range N ∪ (s \ Finset.range N) :=
    (Finset.union_sdiff_of_subset hs).symm
  rw [hs_split, Finset.prod_union Finset.disjoint_sdiff]
  have hdrop : ∀ t : Finset ℕ, (∀ m ∈ t, N ≤ m) →
      ∀ F : MvPowerSeries ℕ R,
        MvPowerSeries.coeff e (F * ∏ m ∈ t, invOneSubInfMonomial R (m + 1)) =
          MvPowerSeries.coeff e F := by
    intro t ht
    classical
    induction t using Finset.induction_on with
    | empty => intro F; simp
    | insert a t ha iht =>
      intro F
      have haN : N ≤ a := ht a (Finset.mem_insert_self a t)
      have hea : e a = 0 := by
        by_contra hne
        have hsup := Finset.le_sup (f := (· + 1)) (Finsupp.mem_support_iff.mpr hne)
        dsimp only [N] at haN; omega
      rw [Finset.prod_insert ha, ← mul_assoc,
        iht (fun m hm ↦ ht m (Finset.mem_insert_of_mem hm)) _,
        coeff_mul_invOneSubInfMonomial_of_eq_zero hea]
  rw [hdrop (s \ Finset.range N) (fun m hm ↦ by
    have := (Finset.mem_sdiff.mp hm).2; rw [Finset.mem_range] at this; omega)]
  have hprod_Icc : (∏ m ∈ Finset.range N, invOneSubInfMonomial R (m + 1)) =
      ∏ m ∈ Finset.Icc 1 N, invOneSubInfMonomial R m :=
    Finset.prod_bij (fun m _ ↦ m + 1)
      (fun m hm ↦ Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hm; omega⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun b hb ↦ ⟨b - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hb; omega),
        by rw [Finset.mem_Icc] at hb; omega⟩)
      (fun _ _ ↦ rfl)
  rw [hprod_Icc, ← sum_infSquareFreeMonomial_mul_prod R N, map_sum,
    fullGenSeriesYZero, coeff_subst_yZeroSubstInf, coeff_fullGenSeries_eq_finsum]
  symm
  have hterm : ∀ k : ℕ,
      MvPowerSeries.coeff (Finsupp.embDomain ⟨some, Option.some_injective ℕ⟩ e)
        (MvPowerSeries.rename (embedVarsInf k) (genSeries R k)) =
      MvPowerSeries.coeff e
        (infSquareFreeMonomial R k * ∏ m ∈ Finset.Icc 1 k, invOneSubInfMonomial R m) := by
    intro k; rw [← coeff_subst_yZeroSubstInf, rename_genSeriesYZero_eq_term]
  simp_rw [hterm]
  refine finsum_eq_sum_of_support_subset _ (s := Finset.range (N + 1)) fun k hk ↦ ?_
  rw [Finset.mem_coe, Finset.mem_range]
  by_contra hge
  exact hk (coeff_infSquareFreeMonomial_mul_eq_zero_of_gt (by omega) _)

/-- Infinite product identity for $Q(x_1, x_2, \dots, 0)$ over a field `K`:
$$Q(x_1, x_2, \dots, 0) = \prod'_{k=0}^\infty (1 - p_{k+1})^{-1}.$$ -/
theorem hasProd_fullGenSeriesYZero_field (K : Type*) [Field K] [TopologicalSpace K] :
    HasProd (fun k : ℕ ↦ (1 - infSquareFreeMonomial K (k + 1))⁻¹) (fullGenSeriesYZero K) :=
  (hasProd_fullGenSeriesYZero K).congr_fun fun k ↦
    (invOneSubInfMonomial_eq_inv K (Nat.succ_pos k)).symm

/-- Geometric inverse series $(1 - X^m)^{-1} = \sum_{s=0}^\infty X^{sm}$ in
`R⟦X⟧`. -/
noncomputable def invOneSubXPow (R : Type*) [CommRing R] (m : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ if m ∣ n then 1 else 0

private theorem one_sub_X_pow_mul_invOneSubXPow (R : Type*) [CommRing R] {m : ℕ} (hm : 1 ≤ m) :
    (1 - (PowerSeries.X : R⟦X⟧) ^ m) * invOneSubXPow R m = 1 := by
  ext n
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_one,
    invOneSubXPow, PowerSeries.coeff_mk]
  by_cases hn0 : n = 0
  · subst hn0
    rw [ite_eq_left (dvd_zero m), ite_eq_right (by omega), ite_eq_left rfl, sub_zero]
  · rw [ite_eq_right hn0]
    by_cases hle : m ≤ n
    · rw [ite_eq_left hle, PowerSeries.coeff_mk]
      have hdvd_iff : (m ∣ n - m) ↔ (m ∣ n) := by
        refine ⟨fun h ↦ ?_, fun h ↦ Nat.dvd_sub h (dvd_refl m)⟩
        have hadd := dvd_add h (dvd_refl m)
        rwa [Nat.sub_add_cancel hle] at hadd
      by_cases hd : m ∣ n
      · rw [ite_eq_left hd, ite_eq_left (hdvd_iff.mpr hd), sub_self]
      · rw [ite_eq_right hd, ite_eq_right (hdvd_iff.not.mpr hd), sub_zero]
    · have hndvd : ¬(m ∣ n) := fun hdvd ↦ hle (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdvd)
      rw [ite_eq_right hndvd, ite_eq_right hle, sub_zero]

theorem invOneSubXPow_eq_inv (K : Type*) [Field K] {m : ℕ} (hm : 1 ≤ m) :
    invOneSubXPow K m = (1 - (PowerSeries.X : K⟦X⟧) ^ m)⁻¹ := by
  have hc : PowerSeries.constantCoeff (1 - (PowerSeries.X : K⟦X⟧) ^ m) ≠ 0 := by
    rw [map_sub, map_one, map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega), sub_zero]
    exact one_ne_zero
  have hunit : IsUnit (1 - (PowerSeries.X : K⟦X⟧) ^ m) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]; exact hc.isUnit
  refine hunit.mul_left_cancel ?_
  rw [one_sub_X_pow_mul_invOneSubXPow K hm, PowerSeries.mul_inv_cancel _ hc]

private theorem colLen_zero_le_card_local (lam : YoungDiagram) : lam.colLen 0 ≤ lam.card := by
  rw [YoungDiagram.card_eq_sum_range_rowLen lam le_rfl]
  calc lam.colLen 0 = ∑ _i ∈ Finset.range (lam.colLen 0), 1 := by simp
    _ ≤ ∑ i ∈ Finset.range (lam.colLen 0), lam.rowLen i :=
      Finset.sum_le_sum fun i hi ↦
        (mem_partitionsOfLen_iff_rowLen.mp rfl).1 i (Finset.mem_range.mp hi)

private theorem countPartitions_eq_sum_countPartitionsOfLen (n : ℕ) :
    countPartitions n = ∑ k ∈ Finset.range (n + 1), countPartitionsOfLen k n := by
  simp_rw [countPartitionsOfLen_eq_card_finset]
  have hdisj : (Finset.range (n + 1) : Set ℕ).PairwiseDisjoint fun k ↦
      shiftedPartitionFinset k 0 n := by
    intro k₁ _ k₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro lam h1 h2
    exact hne ((mem_shiftedPartitionFinset_iff.mp h1).1.symm.trans
      (mem_shiftedPartitionFinset_iff.mp h2).1)
  rw [← Finset.card_biUnion hdisj]
  have heq : (Finset.range (n + 1)).biUnion (fun k ↦ shiftedPartitionFinset k 0 n) =
      (Finset.Iic (rectDiagram n n)).filter (fun lam ↦ lam.card = n) := by
    ext lam
    simp only [Finset.mem_biUnion, Finset.mem_range, mem_shiftedPartitionFinset_iff, zero_mul,
      add_zero, Finset.mem_filter, Finset.mem_Iic, le_rectDiagram_iff, YoungDiagram.fitsInBox_iff]
    refine ⟨fun ⟨_, _, _, hc⟩ ↦ ⟨⟨?_, ?_⟩, hc⟩, fun ⟨_, hc⟩ ↦ ⟨lam.colLen 0, ?_, rfl, hc⟩⟩
    · exact (colLen_zero_le_card_local lam).trans hc.le
    · rw [← YoungDiagram.colLen_transpose]
      exact (colLen_zero_le_card_local lam.transpose).trans
        (by rw [YoungDiagram.card_transpose]; exact hc.le)
    · have := colLen_zero_le_card_local lam; omega
  rw [heq, countPartitions_def, ← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun lam ↦ ?_)
  simp only [Finset.mem_filter, Finset.mem_Iic, le_rectDiagram_iff,
    YoungDiagram.fitsInBox_iff]
  refine ⟨fun hc ↦ ⟨⟨(colLen_zero_le_card_local lam).trans hc.le, ?_⟩, hc⟩, fun h ↦ h.2⟩
  rw [← YoungDiagram.colLen_transpose]
  exact (colLen_zero_le_card_local lam.transpose).trans
    (by rw [YoungDiagram.card_transpose]; exact hc.le)

/-- Euler's infinite product formula for the partition generating series over any commutative
ring `R`:
$$\sum_{n=0}^\infty c_n X^n = \prod'_{k=0}^\infty (1 - X^{k+1})^{-1}.$$ -/
theorem hasProd_countPartitions_powerSeries (R : Type*) [CommRing R] [TopologicalSpace R] :
    HasProd (fun k : ℕ ↦ invOneSubXPow R (k + 1))
      (PowerSeries.mk fun n ↦ (countPartitions n : R)) := by
  have htel : ∀ N : ℕ,
      (∑ k ∈ Finset.range (N + 1),
        (PowerSeries.X : R⟦X⟧) ^ k * ∏ m ∈ Finset.Icc 1 k, invOneSubXPow R m) =
      ∏ m ∈ Finset.Icc 1 N, invOneSubXPow R m := by
    intro N; induction N with
    | zero => simp
    | succ N ih =>
      have hsplit : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [Finset.sum_range_succ, ih, hsplit, Finset.prod_insert (by simp)]
      set P := ∏ m ∈ Finset.Icc 1 N, invOneSubXPow R m
      have hinv := one_sub_X_pow_mul_invOneSubXPow R (m := N + 1) (Nat.succ_pos N)
      calc P + (PowerSeries.X : R⟦X⟧) ^ (N + 1) * (invOneSubXPow R (N + 1) * P)
          = P * (((1 - (PowerSeries.X : R⟦X⟧) ^ (N + 1)) * invOneSubXPow R (N + 1)) +
              (PowerSeries.X : R⟦X⟧) ^ (N + 1) * invOneSubXPow R (N + 1)) := by
            rw [hinv]; ring
        _ = invOneSubXPow R (N + 1) * P := by ring
  have hterm : ∀ k : ℕ,
      (PowerSeries.X : R⟦X⟧) ^ k * (∏ m ∈ Finset.Icc 1 k, invOneSubXPow R m) =
        PowerSeries.mk fun n ↦ (countPartitionsOfLen k n : R) := by
    intro k
    have hunit : IsUnit (∏ m ∈ Finset.Icc 1 k, (1 - (PowerSeries.X : R⟦X⟧) ^ m)) :=
      Finset.prod_induction _ IsUnit (fun _ _ ha hb ↦ ha.mul hb) isUnit_one fun m hm ↦ by
        have hm0 : m ≠ 0 := by have := (Finset.mem_Icc.mp hm).1; omega
        rw [PowerSeries.isUnit_iff_constantCoeff, map_sub, map_one, map_pow,
          PowerSeries.constantCoeff_X, zero_pow hm0, sub_zero]
        exact isUnit_one
    refine hunit.mul_right_cancel ?_
    rw [subst_diagZeroSubst_genSeries_mul_prod R k, mul_assoc, ← Finset.prod_mul_distrib]
    have h1 : (∏ m ∈ Finset.Icc 1 k,
        invOneSubXPow R m * (1 - (PowerSeries.X : R⟦X⟧) ^ m)) = 1 :=
      Finset.prod_eq_one fun m hm ↦ by
        rw [mul_comm, one_sub_X_pow_mul_invOneSubXPow R (Finset.mem_Icc.mp hm).1]
    rw [h1, mul_one]
  have hstab : ∀ {n m : ℕ}, n ≤ m → ∀ F : R⟦X⟧,
      PowerSeries.coeff n (F * invOneSubXPow R (m + 1)) = PowerSeries.coeff n F := by
    intro n m hnm F
    rw [PowerSeries.coeff_mul, Finset.sum_eq_single (n, 0)]
    · rw [invOneSubXPow, PowerSeries.coeff_mk, ite_eq_left (dvd_zero _), mul_one]
    · rintro ⟨u, v⟩ hp hne
      rw [Finset.mem_antidiagonal] at hp; dsimp only at hp ⊢
      rw [invOneSubXPow, PowerSeries.coeff_mk]
      split_ifs with hdvd
      · exfalso
        rcases Nat.eq_zero_or_pos v with rfl | hv_pos
        · exact hne (Prod.ext (by omega) rfl)
        · have hle := Nat.le_of_dvd hv_pos hdvd
          omega
      · exact mul_zero _
    · intro hni; exact absurd (Finset.mem_antidiagonal.mpr (add_zero n)) hni
  rw [HasProd, PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
  intro n
  refine tendsto_atTop_of_eventually_const (i₀ := Finset.range n) fun s hs ↦ ?_
  have hs_split : s = Finset.range n ∪ (s \ Finset.range n) :=
    (Finset.union_sdiff_of_subset hs).symm
  rw [hs_split, Finset.prod_union Finset.disjoint_sdiff]
  have hdrop : ∀ t : Finset ℕ, (∀ m ∈ t, n ≤ m) →
      ∀ F : R⟦X⟧, PowerSeries.coeff n (F * ∏ m ∈ t, invOneSubXPow R (m + 1)) =
        PowerSeries.coeff n F := by
    intro t ht
    classical
    induction t using Finset.induction_on with
    | empty => intro F; simp
    | insert a t ha iht =>
      intro F
      rw [Finset.prod_insert ha, ← mul_assoc,
        iht (fun m hm ↦ ht m (Finset.mem_insert_of_mem hm)) _,
        hstab (ht a (Finset.mem_insert_self a t))]
  rw [hdrop (s \ Finset.range n) (fun m hm ↦ by
    have := (Finset.mem_sdiff.mp hm).2; rw [Finset.mem_range] at this; omega)]
  have hprod_Icc : (∏ m ∈ Finset.range n, invOneSubXPow R (m + 1)) =
      ∏ m ∈ Finset.Icc 1 n, invOneSubXPow R m :=
    Finset.prod_bij (fun m _ ↦ m + 1)
      (fun m hm ↦ Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hm; omega⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun b hb ↦ ⟨b - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hb; omega),
        by rw [Finset.mem_Icc] at hb; omega⟩)
      (fun _ _ ↦ rfl)
  rw [hprod_Icc, ← htel n, map_sum, PowerSeries.coeff_mk,
    countPartitions_eq_sum_countPartitionsOfLen n, Nat.cast_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hterm k, PowerSeries.coeff_mk]

/-- Euler's infinite product formula for the partition generating series over a field `K`:
$$\sum_{n=0}^\infty c_n X^n = \prod'_{k=0}^\infty (1 - X^{k+1})^{-1}.$$ -/
theorem hasProd_countPartitions_powerSeries_field (K : Type*) [Field K] [TopologicalSpace K] :
    HasProd (fun k : ℕ ↦ (1 - (PowerSeries.X : K⟦X⟧) ^ (k + 1))⁻¹)
      (PowerSeries.mk fun n ↦ (countPartitions n : K)) :=
  (hasProd_countPartitions_powerSeries K).congr_fun fun k ↦
    (invOneSubXPow_eq_inv K (Nat.succ_pos k)).symm

end Papers.arxiv_2107_09149
