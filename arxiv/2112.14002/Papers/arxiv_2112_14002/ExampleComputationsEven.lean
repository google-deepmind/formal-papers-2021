/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raymond Centner, "Optimal Polynomial
   Approximants in $L^p$", arXiv:2112.14002v3, https://arxiv.org/abs/2112.14002. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_14002.Computations
public import Papers.arxiv_2112_14002.Defs
public import Papers.arxiv_2112_14002.ExampleComputations

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TauCeti.Analysis.Calculus.Deriv.Polynomial

/-!
# Optimal Polynomial Approximants in $L^p$: Example 6.4 ($p = 4$ System and Even-$p$ Bounds)

This module completes the formalization of Example 6.4 (`\label{ex6.6}`, `main.tex:914-968`) of
Raymond Centner's paper *Optimal Polynomial Approximants in $L^p$* (`arXiv:2112.14002v3`) under
standard Lean axioms:

- `example_one_sub_X_deg_one_four_poly` and `example_one_sub_X_deg_one_four_system`:
  for $p = 4$, $n = 1$, $f(z) = 1 - z$, and $Q(z) = a_1 z + a_0$ with real coefficients, the
  Theorem 6.3 auxiliary polynomial
  $P(z) = (Q(z)f(z) - 1)^2 R(z) (z - 1)$ has exact expanded form and vanishes in its $3$rd and
  $4$th derivatives at $z = 0$ if and only if $(a_0, a_1)$ solves the coupled nonlinear cubic
  system reported in Example 6.4(ii) (`main.tex:957-965`):
  $$-24 a_1^3 + 78 a_1^2 a_0 - 72 a_1 a_0^2 + 36 a_0^3 - 36 a_1^2 + 60 a_1 a_0 - 54 a_0^2
    - 12 a_1 + 30 a_0 - 6 = 0,$$
  $$144 a_1^3 - 288 a_1^2 a_0 + 312 a_1 a_0^2 - 96 a_0^3 + 72 a_1^2 - 288 a_1 a_0 + 120 a_0^2
    + 96 a_1 - 48 a_0 = 0.$$
- `evenOpaPoly`, `evenOpaPoly_coeff_one_eq_zero`, and `example_one_sub_X_deg_one_even_bracket`:
  for every even integer $p = 2m$ ($m \ge 1$), the $L^p$ orthogonality equation reduces to the
  strictly decreasing degree-$(2m-1)$ univariate polynomial equation
  $$\sum_{d=0}^{2m-1} (-1)^d \binom{2m - 1}{d} \binom{2d + 1}{d} a_1^d = 0,$$
  yielding verified exact rational interval brackets for Parts (ii)–(vii) ($p \in \{4, 6, 8, 10,
  20, 30\}$) together with a verification that the paper's printed coefficients for $p = 20$ and
  $p = 30$ violate the exact identity $a_0 + a_1 = 1$.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real ComplexConjugate Polynomial

namespace Papers.arxiv_2112_14002

/-! ### Part (ii) ($p = 4$): Exact Theorem 6.3 Polynomial and Nonlinear Cubic System -/

/-- The explicit expanded Theorem 6.3 auxiliary polynomial $P(z)$ for $f(z) = 1 - z$, $n = 1$,
$p = 4$, and real coefficients $Q(z) = a_1 z + a_0$. -/
noncomputable def exampleFourAuxPoly (a₀ a₁ : ℝ) : ℂ[X] :=
  Polynomial.C ((a₀ : ℂ) ^ 2 * (a₁ : ℂ) - 2 * (a₀ : ℂ) * (a₁ : ℂ) + (a₁ : ℂ)) +
  Polynomial.C ((a₀ : ℂ) ^ 3 - 4 * (a₀ : ℂ) ^ 2 * (a₁ : ℂ) - 2 * (a₀ : ℂ) ^ 2 +
    2 * (a₀ : ℂ) * (a₁ : ℂ) ^ 2 + 6 * (a₀ : ℂ) * (a₁ : ℂ) + (a₀ : ℂ) -
    2 * (a₁ : ℂ) ^ 2 - 2 * (a₁ : ℂ)) * Polynomial.X +
  Polynomial.C (-4 * (a₀ : ℂ) ^ 3 + 8 * (a₀ : ℂ) ^ 2 * (a₁ : ℂ) + 7 * (a₀ : ℂ) ^ 2 -
    8 * (a₀ : ℂ) * (a₁ : ℂ) ^ 2 - 8 * (a₀ : ℂ) * (a₁ : ℂ) - 4 * (a₀ : ℂ) +
    (a₁ : ℂ) ^ 3 + 6 * (a₁ : ℂ) ^ 2 + (a₁ : ℂ) + 1) * Polynomial.X ^ 2 +
  Polynomial.C (6 * (a₀ : ℂ) ^ 3 - 12 * (a₀ : ℂ) ^ 2 * (a₁ : ℂ) - 9 * (a₀ : ℂ) ^ 2 +
    13 * (a₀ : ℂ) * (a₁ : ℂ) ^ 2 + 10 * (a₀ : ℂ) * (a₁ : ℂ) + 5 * (a₀ : ℂ) -
    4 * (a₁ : ℂ) ^ 3 - 6 * (a₁ : ℂ) ^ 2 - 2 * (a₁ : ℂ) - 1) * Polynomial.X ^ 3 +
  Polynomial.C (-4 * (a₀ : ℂ) ^ 3 + 13 * (a₀ : ℂ) ^ 2 * (a₁ : ℂ) + 5 * (a₀ : ℂ) ^ 2 -
    12 * (a₀ : ℂ) * (a₁ : ℂ) ^ 2 - 12 * (a₀ : ℂ) * (a₁ : ℂ) - 2 * (a₀ : ℂ) +
    6 * (a₁ : ℂ) ^ 3 + 3 * (a₁ : ℂ) ^ 2 + 4 * (a₁ : ℂ)) * Polynomial.X ^ 4 +
  Polynomial.C ((a₀ : ℂ) ^ 3 - 8 * (a₀ : ℂ) ^ 2 * (a₁ : ℂ) - (a₀ : ℂ) ^ 2 +
    8 * (a₀ : ℂ) * (a₁ : ℂ) ^ 2 + 8 * (a₀ : ℂ) * (a₁ : ℂ) -
    4 * (a₁ : ℂ) ^ 3 - 3 * (a₁ : ℂ) ^ 2 - 2 * (a₁ : ℂ)) * Polynomial.X ^ 5 +
  Polynomial.C (2 * (a₀ : ℂ) ^ 2 * (a₁ : ℂ) - 4 * (a₀ : ℂ) * (a₁ : ℂ) ^ 2 -
    2 * (a₀ : ℂ) * (a₁ : ℂ) + (a₁ : ℂ) ^ 3 + 3 * (a₁ : ℂ) ^ 2) * Polynomial.X ^ 6 +
  Polynomial.C ((a₀ : ℂ) * (a₁ : ℂ) ^ 2 - (a₁ : ℂ) ^ 2) * Polynomial.X ^ 7

private lemma conjReversePoly_one_sub_X :
    conjReversePoly 1 (1 - Polynomial.X : ℂ[X]) = Polynomial.X - 1 := by
  rw [conjReversePoly_def, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.sub_zero, Nat.sub_self, pow_one, pow_zero, Polynomial.coeff_sub,
    Polynomial.coeff_one, Polynomial.coeff_X, mul_one]
  norm_num [Polynomial.C_neg]
  ring

private lemma conjReversePoly_G_four (a₀ a₁ : ℝ) :
    conjReversePoly 2 (-Polynomial.C (a₁ : ℂ) * Polynomial.X ^ 2 +
      Polynomial.C ((a₁ : ℂ) - (a₀ : ℂ)) * Polynomial.X + Polynomial.C ((a₀ : ℂ) - 1)) =
      Polynomial.C ((a₀ : ℂ) - 1) * Polynomial.X ^ 2 +
        Polynomial.C ((a₁ : ℂ) - (a₀ : ℂ)) * Polynomial.X - Polynomial.C (a₁ : ℂ) := by
  rw [conjReversePoly_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have hpoly : (-Polynomial.C (a₁ : ℂ) * Polynomial.X ^ 2 +
      Polynomial.C ((a₁ : ℂ) - (a₀ : ℂ)) * Polynomial.X + Polynomial.C ((a₀ : ℂ) - 1)) =
      Polynomial.C (-(a₁ : ℂ)) * Polynomial.X ^ 2 +
        Polynomial.C ((a₁ : ℂ) - (a₀ : ℂ)) * Polynomial.X ^ 1 +
        Polynomial.C ((a₀ : ℂ) - 1) * Polynomial.X ^ 0 := by
    simp [Polynomial.C_neg]
  have h0 : (-Polynomial.C (a₁ : ℂ) * Polynomial.X ^ 2 +
      Polynomial.C ((a₁ : ℂ) - (a₀ : ℂ)) * Polynomial.X + Polynomial.C ((a₀ : ℂ) - 1)).coeff 0 =
      (a₀ : ℂ) - 1 := by
    rw [hpoly]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow]
    norm_num
  have h1 : (-Polynomial.C (a₁ : ℂ) * Polynomial.X ^ 2 +
      Polynomial.C ((a₁ : ℂ) - (a₀ : ℂ)) * Polynomial.X + Polynomial.C ((a₀ : ℂ) - 1)).coeff 1 =
      (a₁ : ℂ) - (a₀ : ℂ) := by
    rw [hpoly]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow]
    norm_num
  have h2 : (-Polynomial.C (a₁ : ℂ) * Polynomial.X ^ 2 +
      Polynomial.C ((a₁ : ℂ) - (a₀ : ℂ)) * Polynomial.X + Polynomial.C ((a₀ : ℂ) - 1)).coeff 2 =
      -(a₁ : ℂ) := by
    rw [hpoly]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow]
    norm_num
  rw [h0, h1, h2]
  have hs0 : star ((a₀ : ℂ) - 1) = (a₀ : ℂ) - 1 := by simp
  have hs1 : star ((a₁ : ℂ) - (a₀ : ℂ)) = (a₁ : ℂ) - (a₀ : ℂ) := by simp
  have hs2 : star (-(a₁ : ℂ)) = -(a₁ : ℂ) := by simp
  rw [hs0, hs1, hs2]
  simp only [Nat.sub_zero, Nat.reduceSub, Nat.sub_self, pow_one, pow_zero, mul_one,
    Polynomial.C_neg]
  ring

/-- **Example 6.4(ii), Step 1 (`main.tex:933-949`)**: For $f(z) = 1 - z$, $n = 1$, $p = 4$, and real
$Q(z) = a_1 z + a_0$, the Theorem 6.3 polynomials $G$, $R$, and $P = G^2 R (z - 1)$ equal the
exact formulas in Example 6.4(ii) and expand to `exampleFourAuxPoly a₀ a₁`. -/
theorem example_one_sub_X_deg_one_four_poly (a₀ a₁ : ℝ) :
    let f : ℂ[X] := 1 - Polynomial.X
    let Q : ℂ[X] := Polynomial.C (a₁ : ℂ) * Polynomial.X + Polynomial.C (a₀ : ℂ)
    let G : ℂ[X] := Q * f - 1
    let R : ℂ[X] := conjReversePoly (1 + 1) G
    let P : ℂ[X] := G ^ (4 / 2) * R ^ (4 / 2 - 1) * conjReversePoly 1 f
    G = -Polynomial.C (a₁ : ℂ) * Polynomial.X ^ 2 +
        Polynomial.C ((a₁ : ℂ) - (a₀ : ℂ)) * Polynomial.X + Polynomial.C ((a₀ : ℂ) - 1) ∧
      R = Polynomial.C ((a₀ : ℂ) - 1) * Polynomial.X ^ 2 +
        Polynomial.C ((a₁ : ℂ) - (a₀ : ℂ)) * Polynomial.X - Polynomial.C (a₁ : ℂ) ∧
      P = exampleFourAuxPoly a₀ a₁ := by
  intro f Q G R P
  have hG : G = -Polynomial.C (a₁ : ℂ) * Polynomial.X ^ 2 +
      Polynomial.C ((a₁ : ℂ) - (a₀ : ℂ)) * Polynomial.X + Polynomial.C ((a₀ : ℂ) - 1) := by
    simp only [G, Q, f, map_sub, map_one]
    ring
  have hR : R = Polynomial.C ((a₀ : ℂ) - 1) * Polynomial.X ^ 2 +
      Polynomial.C ((a₁ : ℂ) - (a₀ : ℂ)) * Polynomial.X - Polynomial.C (a₁ : ℂ) := by
    change conjReversePoly 2 G = _
    rw [hG, conjReversePoly_G_four]
  refine ⟨hG, hR, ?_⟩
  simp only [P, Nat.reduceDiv, Nat.reduceSub, pow_one, hG, hR, f, conjReversePoly_one_sub_X,
    exampleFourAuxPoly, map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat, map_one]
  ring

private lemma integral_finset_sum_circleMeasure {ι : Type*} (s : Finset ι)
    (f : ι → AddCircle (1 : ℝ) → ℂ) (hf : ∀ i ∈ s, Integrable (f i) circleMeasure) :
    ∫ θ : AddCircle (1 : ℝ), (∑ i ∈ s, f i θ) ∂circleMeasure =
      ∑ i ∈ s, ∫ θ : AddCircle (1 : ℝ), f i θ ∂circleMeasure := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have ha_int : Integrable (f a) circleMeasure := hf a (Finset.mem_insert_self a s)
    have hs_int : Integrable (fun θ ↦ ∑ i ∈ s, f i θ) circleMeasure := by
      suffices h : ∀ t : Finset ι, (∀ i ∈ t, Integrable (f i) circleMeasure) →
          Integrable (fun θ ↦ ∑ i ∈ t, f i θ) circleMeasure from
        h s (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      intro t ht
      induction t using Finset.induction_on with
      | empty => simp
      | insert b u hb ih2 =>
        simp only [Finset.sum_insert hb]
        exact (ht b (Finset.mem_insert_self b u)).add
          (ih2 (fun i hi ↦ ht i (Finset.mem_insert_of_mem hi)))
    rw [integral_add ha_int hs_int, ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

/-- **Example 6.4(ii), Step 2 (`main.tex:951-965`)**: For $f(z) = 1 - z$, $n = 1$, $p = 4$, and
real $Q(z) = a_1 z + a_0$, $Q = q_{1,4}[f, 1]$ if and only if $(a_0, a_1)$ satisfies the coupled
nonlinear cubic system:
$$-24 a_1^3 + 78 a_1^2 a_0 - 72 a_1 a_0^2 + 36 a_0^3 - 36 a_1^2 + 60 a_1 a_0 - 54 a_0^2
  - 12 a_1 + 30 a_0 - 6 = 0,$$
$$144 a_1^3 - 288 a_1^2 a_0 + 312 a_1 a_0^2 - 96 a_0^3 + 72 a_1^2 - 288 a_1 a_0 + 120 a_0^2
  + 96 a_1 - 48 a_0 = 0.$$ -/
theorem example_one_sub_X_deg_one_four_system (a₀ a₁ : ℝ) :
    let _ : Fact ((1 : ℝ) ≤ (4 : ℕ)) := ⟨by norm_num⟩
    let Q : ℂ[X] := Polynomial.C (a₁ : ℂ) * Polynomial.X + Polynomial.C (a₀ : ℂ)
    let hf_lp : polyToLp (ENNReal.ofReal (4 : ℕ)) (1 - Polynomial.X) ≠ 0 := by
      simpa using polyToLp_one_sub_X_ne_zero 4
    (Q = opa (ENNReal.ofReal (4 : ℕ)) (one_lt_ofReal (by norm_num)) ENNReal.ofReal_ne_top 1
        (polyToLp (ENNReal.ofReal (4 : ℕ)) (1 - Polynomial.X))
        (constOneLp (ENNReal.ofReal (4 : ℕ))) hf_lp) ↔
      (-24 * a₁ ^ 3 + 78 * a₁ ^ 2 * a₀ - 72 * a₁ * a₀ ^ 2 + 36 * a₀ ^ 3 -
          36 * a₁ ^ 2 + 60 * a₁ * a₀ - 54 * a₀ ^ 2 - 12 * a₁ + 30 * a₀ - 6 = 0 ∧
        144 * a₁ ^ 3 - 288 * a₁ ^ 2 * a₀ + 312 * a₁ * a₀ ^ 2 - 96 * a₀ ^ 3 +
          72 * a₁ ^ 2 - 288 * a₁ * a₀ + 120 * a₀ ^ 2 + 96 * a₁ - 48 * a₀ = 0) := by
  let _ : Fact ((1 : ℝ) ≤ (4 : ℕ)) := ⟨by norm_num⟩
  set Q : ℂ[X] := Polynomial.C (a₁ : ℂ) * Polynomial.X + Polynomial.C (a₀ : ℂ)
  have hf_lp : polyToLp (ENNReal.ofReal (4 : ℕ)) (1 - Polynomial.X) ≠ 0 := by
    simpa using polyToLp_one_sub_X_ne_zero 4
  have hQ_mem : Q ∈ polySubspace 1 := mem_polySubspace_one_of_coeffs (a₀ : ℂ) (a₁ : ℂ)
  have hf_deg : (1 - Polynomial.X : ℂ[X]).natDegree ≤ 1 :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
  have hthm := (eq_opa_iff_iteratedDeriv_poly_eq_zero 1 1 hQ_mem hf_deg 4 (by norm_num)
    (by decide : Even 4) hf_lp).symm
  obtain ⟨_, _, hP_eq⟩ := example_one_sub_X_deg_one_four_poly a₀ a₁
  have hrange : ∀ k, (4 / 2) * (1 + 1) - 1 ≤ k → k ≤ (4 / 2) * (1 + 1) → k = 3 ∨ k = 4 := by
    intro k hk1 hk2
    omega
  have hc3 : (exampleFourAuxPoly a₀ a₁).coeff 3 =
      6 * (a₀ : ℂ) ^ 3 - 12 * (a₀ : ℂ) ^ 2 * (a₁ : ℂ) - 9 * (a₀ : ℂ) ^ 2 +
        13 * (a₀ : ℂ) * (a₁ : ℂ) ^ 2 + 10 * (a₀ : ℂ) * (a₁ : ℂ) + 5 * (a₀ : ℂ) -
        4 * (a₁ : ℂ) ^ 3 - 6 * (a₁ : ℂ) ^ 2 - 2 * (a₁ : ℂ) - 1 := by
    have heq : exampleFourAuxPoly a₀ a₁ =
        Polynomial.C ((a₀ : ℂ) ^ 2 * (a₁ : ℂ) - 2 * (a₀ : ℂ) * (a₁ : ℂ) + (a₁ : ℂ)) +
        Polynomial.C ((a₀ : ℂ) ^ 3 - 4 * (a₀ : ℂ) ^ 2 * (a₁ : ℂ) - 2 * (a₀ : ℂ) ^ 2 +
          2 * (a₀ : ℂ) * (a₁ : ℂ) ^ 2 + 6 * (a₀ : ℂ) * (a₁ : ℂ) + (a₀ : ℂ) -
          2 * (a₁ : ℂ) ^ 2 - 2 * (a₁ : ℂ)) * Polynomial.X ^ 1 +
        Polynomial.C (-4 * (a₀ : ℂ) ^ 3 + 8 * (a₀ : ℂ) ^ 2 * (a₁ : ℂ) + 7 * (a₀ : ℂ) ^ 2 -
          8 * (a₀ : ℂ) * (a₁ : ℂ) ^ 2 - 8 * (a₀ : ℂ) * (a₁ : ℂ) - 4 * (a₀ : ℂ) +
          (a₁ : ℂ) ^ 3 + 6 * (a₁ : ℂ) ^ 2 + (a₁ : ℂ) + 1) * Polynomial.X ^ 2 +
        Polynomial.C (6 * (a₀ : ℂ) ^ 3 - 12 * (a₀ : ℂ) ^ 2 * (a₁ : ℂ) - 9 * (a₀ : ℂ) ^ 2 +
          13 * (a₀ : ℂ) * (a₁ : ℂ) ^ 2 + 10 * (a₀ : ℂ) * (a₁ : ℂ) + 5 * (a₀ : ℂ) -
          4 * (a₁ : ℂ) ^ 3 - 6 * (a₁ : ℂ) ^ 2 - 2 * (a₁ : ℂ) - 1) * Polynomial.X ^ 3 +
        Polynomial.C (-4 * (a₀ : ℂ) ^ 3 + 13 * (a₀ : ℂ) ^ 2 * (a₁ : ℂ) + 5 * (a₀ : ℂ) ^ 2 -
          12 * (a₀ : ℂ) * (a₁ : ℂ) ^ 2 - 12 * (a₀ : ℂ) * (a₁ : ℂ) - 2 * (a₀ : ℂ) +
          6 * (a₁ : ℂ) ^ 3 + 3 * (a₁ : ℂ) ^ 2 + 4 * (a₁ : ℂ)) * Polynomial.X ^ 4 +
        Polynomial.C ((a₀ : ℂ) ^ 3 - 8 * (a₀ : ℂ) ^ 2 * (a₁ : ℂ) - (a₀ : ℂ) ^ 2 +
          8 * (a₀ : ℂ) * (a₁ : ℂ) ^ 2 + 8 * (a₀ : ℂ) * (a₁ : ℂ) -
          4 * (a₁ : ℂ) ^ 3 - 3 * (a₁ : ℂ) ^ 2 - 2 * (a₁ : ℂ)) * Polynomial.X ^ 5 +
        Polynomial.C (2 * (a₀ : ℂ) ^ 2 * (a₁ : ℂ) - 4 * (a₀ : ℂ) * (a₁ : ℂ) ^ 2 -
          2 * (a₀ : ℂ) * (a₁ : ℂ) + (a₁ : ℂ) ^ 3 + 3 * (a₁ : ℂ) ^ 2) * Polynomial.X ^ 6 +
        Polynomial.C ((a₀ : ℂ) * (a₁ : ℂ) ^ 2 - (a₁ : ℂ) ^ 2) * Polynomial.X ^ 7 := by
      simp [exampleFourAuxPoly]
    rw [heq]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X_pow]
    norm_num
  have hd3 : iteratedDeriv 3 (fun z : ℂ ↦ (exampleFourAuxPoly a₀ a₁).eval z) 0 =
      (((-24 * a₁ ^ 3 + 78 * a₁ ^ 2 * a₀ - 72 * a₁ * a₀ ^ 2 + 36 * a₀ ^ 3 -
        36 * a₁ ^ 2 + 60 * a₁ * a₀ - 54 * a₀ ^ 2 - 12 * a₁ + 30 * a₀ - 6 : ℝ)) : ℂ) := by
    rw [Polynomial.iteratedDeriv_eval_zero, hc3]
    norm_num [Nat.factorial]
    ring
  have hc4 : (exampleFourAuxPoly a₀ a₁).coeff 4 =
      -4 * (a₀ : ℂ) ^ 3 + 13 * (a₀ : ℂ) ^ 2 * (a₁ : ℂ) + 5 * (a₀ : ℂ) ^ 2 -
        12 * (a₀ : ℂ) * (a₁ : ℂ) ^ 2 - 12 * (a₀ : ℂ) * (a₁ : ℂ) - 2 * (a₀ : ℂ) +
        6 * (a₁ : ℂ) ^ 3 + 3 * (a₁ : ℂ) ^ 2 + 4 * (a₁ : ℂ) := by
    have heq : exampleFourAuxPoly a₀ a₁ =
        Polynomial.C ((a₀ : ℂ) ^ 2 * (a₁ : ℂ) - 2 * (a₀ : ℂ) * (a₁ : ℂ) + (a₁ : ℂ)) +
        Polynomial.C ((a₀ : ℂ) ^ 3 - 4 * (a₀ : ℂ) ^ 2 * (a₁ : ℂ) - 2 * (a₀ : ℂ) ^ 2 +
          2 * (a₀ : ℂ) * (a₁ : ℂ) ^ 2 + 6 * (a₀ : ℂ) * (a₁ : ℂ) + (a₀ : ℂ) -
          2 * (a₁ : ℂ) ^ 2 - 2 * (a₁ : ℂ)) * Polynomial.X ^ 1 +
        Polynomial.C (-4 * (a₀ : ℂ) ^ 3 + 8 * (a₀ : ℂ) ^ 2 * (a₁ : ℂ) + 7 * (a₀ : ℂ) ^ 2 -
          8 * (a₀ : ℂ) * (a₁ : ℂ) ^ 2 - 8 * (a₀ : ℂ) * (a₁ : ℂ) - 4 * (a₀ : ℂ) +
          (a₁ : ℂ) ^ 3 + 6 * (a₁ : ℂ) ^ 2 + (a₁ : ℂ) + 1) * Polynomial.X ^ 2 +
        Polynomial.C (6 * (a₀ : ℂ) ^ 3 - 12 * (a₀ : ℂ) ^ 2 * (a₁ : ℂ) - 9 * (a₀ : ℂ) ^ 2 +
          13 * (a₀ : ℂ) * (a₁ : ℂ) ^ 2 + 10 * (a₀ : ℂ) * (a₁ : ℂ) + 5 * (a₀ : ℂ) -
          4 * (a₁ : ℂ) ^ 3 - 6 * (a₁ : ℂ) ^ 2 - 2 * (a₁ : ℂ) - 1) * Polynomial.X ^ 3 +
        Polynomial.C (-4 * (a₀ : ℂ) ^ 3 + 13 * (a₀ : ℂ) ^ 2 * (a₁ : ℂ) + 5 * (a₀ : ℂ) ^ 2 -
          12 * (a₀ : ℂ) * (a₁ : ℂ) ^ 2 - 12 * (a₀ : ℂ) * (a₁ : ℂ) - 2 * (a₀ : ℂ) +
          6 * (a₁ : ℂ) ^ 3 + 3 * (a₁ : ℂ) ^ 2 + 4 * (a₁ : ℂ)) * Polynomial.X ^ 4 +
        Polynomial.C ((a₀ : ℂ) ^ 3 - 8 * (a₀ : ℂ) ^ 2 * (a₁ : ℂ) - (a₀ : ℂ) ^ 2 +
          8 * (a₀ : ℂ) * (a₁ : ℂ) ^ 2 + 8 * (a₀ : ℂ) * (a₁ : ℂ) -
          4 * (a₁ : ℂ) ^ 3 - 3 * (a₁ : ℂ) ^ 2 - 2 * (a₁ : ℂ)) * Polynomial.X ^ 5 +
        Polynomial.C (2 * (a₀ : ℂ) ^ 2 * (a₁ : ℂ) - 4 * (a₀ : ℂ) * (a₁ : ℂ) ^ 2 -
          2 * (a₀ : ℂ) * (a₁ : ℂ) + (a₁ : ℂ) ^ 3 + 3 * (a₁ : ℂ) ^ 2) * Polynomial.X ^ 6 +
        Polynomial.C ((a₀ : ℂ) * (a₁ : ℂ) ^ 2 - (a₁ : ℂ) ^ 2) * Polynomial.X ^ 7 := by
      simp [exampleFourAuxPoly]
    rw [heq]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X_pow]
    norm_num
  have hd4 : iteratedDeriv 4 (fun z : ℂ ↦ (exampleFourAuxPoly a₀ a₁).eval z) 0 =
      (((144 * a₁ ^ 3 - 288 * a₁ ^ 2 * a₀ + 312 * a₁ * a₀ ^ 2 - 96 * a₀ ^ 3 +
        72 * a₁ ^ 2 - 288 * a₁ * a₀ + 120 * a₀ ^ 2 + 96 * a₁ - 48 * a₀ : ℝ)) : ℂ) := by
    rw [Polynomial.iteratedDeriv_eval_zero, hc4]
    norm_num [Nat.factorial]
    ring
  change (Q = opa (ENNReal.ofReal (4 : ℕ)) (one_lt_ofReal (by norm_num)) ENNReal.ofReal_ne_top 1
      (polyToLp (ENNReal.ofReal (4 : ℕ)) (1 - Polynomial.X))
      (constOneLp (ENNReal.ofReal (4 : ℕ))) hf_lp) ↔ _
  rw [hthm, hP_eq]
  constructor
  · intro h
    have h3 := h 3 (by norm_num) (by norm_num)
    have h4 := h 4 (by norm_num) (by norm_num)
    rw [hd3, Complex.ofReal_eq_zero] at h3
    rw [hd4, Complex.ofReal_eq_zero] at h4
    exact ⟨h3, h4⟩
  · rintro ⟨h3, h4⟩ k hk1 hk2
    rcases hrange k hk1 hk2 with rfl | rfl
    · rw [hd3, h3, Complex.ofReal_zero]
    · rw [hd4, h4, Complex.ofReal_zero]

/-! ### Exact Even-$p$ Polynomial Equation & Verified Rational Interval Brackets (Parts ii–vii) -/

private def evenOpaPolyRatAux : ℕ → ℕ → ℚ → ℚ
  | _, 0, _ => 0
  | n, d + 1, x =>
      evenOpaPolyRatAux n d x +
        ((((-1 : ℤ) ^ d * (Nat.choose n d : ℤ) * (Nat.choose (2 * d + 1) d : ℤ) : ℤ) : ℚ) *
          x ^ d)

private lemma evenOpaPolyRatAux_eq_sum (n k : ℕ) (x : ℚ) :
    evenOpaPolyRatAux n k x =
      ∑ d ∈ Finset.range k,
        (-1 : ℚ) ^ d * (Nat.choose n d : ℚ) * (Nat.choose (2 * d + 1) d : ℚ) * x ^ d := by
  induction k with
  | zero => simp [evenOpaPolyRatAux]
  | succ k ih =>
    rw [evenOpaPolyRatAux, ih, Finset.sum_range_succ]
    push_cast
    rfl

/-- Exact rational univariate polynomial whose unique real root is the $z$-coefficient $a_1$ of
$q_{1, 2m}[1 - z, 1](z) = a_1 z + (1 - a_1)$ for even integer $p = 2m$ ($m \ge 1$). -/
def evenOpaPolyRat (m : ℕ) (x : ℚ) : ℚ :=
  evenOpaPolyRatAux (2 * m - 1) (2 * m) x

/-- Exact real univariate polynomial
$g_m(x) = \sum_{d=0}^{2m-1} (-1)^d \binom{2m - 1}{d} \binom{2d + 1}{d} x^d$ whose unique real root
is
the $z$-coefficient $a_1$ of $q_{1, 2m}[1 - z, 1]$ for even integer $p = 2m$ ($m \ge 1$). -/
noncomputable def evenOpaPoly (m : ℕ) (x : ℝ) : ℝ :=
  ∑ d ∈ Finset.range (2 * m),
    (-1 : ℝ) ^ d * (Nat.choose (2 * m - 1) d : ℝ) * (Nat.choose (2 * d + 1) d : ℝ) * x ^ d

theorem evenOpaPolyRat_cast (m : ℕ) (x : ℚ) :
    (evenOpaPolyRat m x : ℝ) = evenOpaPoly m (x : ℝ) := by
  rw [evenOpaPolyRat, evenOpaPolyRatAux_eq_sum]
  simp only [evenOpaPoly, Rat.cast_sum, Rat.cast_mul, Rat.cast_pow, Rat.cast_neg,
    Rat.cast_one, Rat.cast_natCast]

private lemma coeff_sum_finset {ι : Type*} (s : Finset ι) (f : ι → ℂ[X]) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha _ => simp [Finset.sum_insert ha]

private lemma integral_two_sub_z_sub_star_pow (k : ℕ) :
    ∫ θ : AddCircle (1 : ℝ), ((2 - circleZ θ - star (circleZ θ)) ^ k : ℂ) ∂circleMeasure =
      ((Nat.choose (2 * k) k : ℕ) : ℂ) := by
  have hpoly : ∫ θ : AddCircle (1 : ℝ), ((2 - circleZ θ -
    star (circleZ θ)) ^ k : ℂ) ∂circleMeasure =
      (-1 : ℂ) ^ k * ∫ θ : AddCircle (1 : ℝ),
        ((Polynomial.X - 1 : ℂ[X]) ^ (2 * k)).eval (circleZ θ) *
          star (circleZ θ ^ k) ∂circleMeasure := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
    set z : ℂ := circleZ θ
    have hzz : z * star z = 1 := circleZ_mul_star θ
    have hbase : 2 - z - star z = -(z - 1) ^ 2 * star z := by
      calc 2 - z - star z
          = 2 * (z * star z) - z ^ 2 * star z - star z := by
              rw [hzz, mul_one]
              calc 2 - z - star z
                  = 2 - z * (z * star z) - star z := by rw [hzz, mul_one]
                _ = 2 - z ^ 2 * star z - star z := by ring
        _ = -(z - 1) ^ 2 * star z := by ring
    simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one]
    rw [hbase, mul_pow, neg_pow, ← pow_mul, mul_comm 2 k, ← star_pow]
    ring
  rw [hpoly, integral_poly_eval_mul_star_circleZ_pow]
  have hcoeff : ((Polynomial.X - 1 : ℂ[X]) ^ (2 * k)).coeff k =
      (-1 : ℂ) ^ k * ((Nat.choose (2 * k) k : ℕ) : ℂ) := by
    rw [← Polynomial.C_1, sub_eq_add_neg, add_pow, coeff_sum_finset]
    rw [Finset.sum_eq_single k]
    · have hC : ((-Polynomial.C (1 : ℂ)) ^ (2 * k - k) *
          ((Nat.choose (2 * k) k : ℕ) : ℂ[X])) =
          Polynomial.C ((-1 : ℂ) ^ k * ((Nat.choose (2 * k) k : ℕ) : ℂ)) := by
        have hk : 2 * k - k = k := by omega
        rw [hk, ← Polynomial.C_neg, ← Polynomial.C_pow, ← map_natCast Polynomial.C,
          ← Polynomial.C_mul]
      rw [mul_assoc, hC, mul_comm (Polynomial.X ^ k), Polynomial.coeff_C_mul_X_pow]
      simp
    · intro b _ hbk
      have hC : ((-Polynomial.C (1 : ℂ)) ^ (2 * k - b) *
          ((Nat.choose (2 * k) b : ℕ) : ℂ[X])) =
          Polynomial.C ((-1 : ℂ) ^ (2 * k - b) * ((Nat.choose (2 * k) b : ℕ) : ℂ)) := by
        rw [← Polynomial.C_neg, ← Polynomial.C_pow, ← map_natCast Polynomial.C,
          ← Polynomial.C_mul]
      rw [mul_assoc, hC, mul_comm (Polynomial.X ^ b), Polynomial.coeff_C_mul_X_pow]
      split_ifs with hkb
      · omega
      · rfl
    · intro hk
      exact False.elim (hk (Finset.mem_range.mpr (by omega)))
  rw [hcoeff, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

private lemma evenOpaResidual_eq_two_mul_poly {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    ∫ θ : AddCircle (1 : ℝ),
        (1 - 2 * x * (1 - (circleZ θ).re)) ^ (2 * m - 1) *
          ‖1 - circleZ θ‖ ^ 2 ∂circleMeasure =
      2 * evenOpaPoly m x := by
  have hcast :
      ((∫ θ : AddCircle (1 : ℝ),
          (1 - 2 * x * (1 - (circleZ θ).re)) ^ (2 * m - 1) *
            ‖1 - circleZ θ‖ ^ 2 ∂circleMeasure : ℝ) : ℂ) =
      ∫ θ : AddCircle (1 : ℝ),
        ((1 - (x : ℂ) * (2 - circleZ θ - star (circleZ θ))) ^ (2 * m - 1) *
          (2 - circleZ θ - star (circleZ θ))) ∂circleMeasure := by
    have hofR := (integral_ofReal (𝕜 := ℂ) (μ := circleMeasure)
      (f := fun θ : AddCircle (1 : ℝ) ↦
        (1 - 2 * x * (1 - (circleZ θ).re)) ^ (2 * m - 1) * ‖1 - circleZ θ‖ ^ 2)).symm
    refine hofR.trans (integral_congr_ae (Eventually.of_forall fun θ ↦ ?_))
    set z : ℂ := circleZ θ
    have hzz : z * star z = 1 := circleZ_mul_star θ
    have hre : ((2 * (1 - z.re) : ℝ) : ℂ) = 2 - z - star z := by
      have hzre : ((z.re : ℝ) : ℂ) = (z + star z) / 2 := by
        rw [Complex.star_def, Complex.add_conj]
        push_cast
        ring
      push_cast
      rw [hzre]
      ring
    have hsq : ((‖1 - z‖ ^ 2 : ℝ) : ℂ) = 2 - z - star z := by
      have h1 : ((‖1 - z‖ ^ 2 : ℝ) : ℂ) = (1 - z) * star (1 - z) := by
        rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
      rw [h1, star_sub, star_one]
      calc (1 - z) * (1 - star z) = 1 - z - star z + z * star z := by ring
        _ = 2 - z - star z := by rw [hzz]; ring
    have hx2 : 2 * (x : ℂ) * (1 - ((z.re : ℝ) : ℂ)) = (x : ℂ) * (2 - z - star z) := by
      rw [← hre]
      push_cast
      ring
    change (((1 - 2 * x * (1 - z.re)) ^ (2 * m - 1) * ‖1 - z‖ ^ 2 : ℝ) : ℂ) =
      (1 - (x : ℂ) * (2 - z - star z)) ^ (2 * m - 1) * (2 - z - star z)
    rw [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_sub, Complex.ofReal_one,
      Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_sub,
      Complex.ofReal_one, hsq, hx2]
  have hexpand :
      (fun θ : AddCircle (1 : ℝ) ↦
        (1 - (x : ℂ) * (2 - circleZ θ - star (circleZ θ))) ^ (2 * m - 1) *
          (2 - circleZ θ - star (circleZ θ))) =
      fun θ : AddCircle (1 : ℝ) ↦
        ∑ d ∈ Finset.range (2 * m),
          ((-1 : ℂ) ^ d * ((Nat.choose (2 * m - 1) d : ℕ) : ℂ) * (x : ℂ) ^ d) *
            (2 - circleZ θ - star (circleZ θ)) ^ (d + 1) := by
    funext θ
    set u : ℂ := 2 - circleZ θ - star (circleZ θ)
    rw [sub_eq_add_neg, add_comm (1 : ℂ) _, add_pow, Finset.sum_mul]
    have hlen : 2 * m - 1 + 1 = 2 * m := by omega
    rw [hlen]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    calc
      ((-( (x : ℂ) * u)) ^ d * (1 : ℂ) ^ (2 * m - 1 - d) *
          ((Nat.choose (2 * m - 1) d : ℕ) : ℂ)) * u
          = ((Nat.choose (2 * m - 1) d : ℕ) : ℂ) * ((-( (x : ℂ) * u)) ^ d * u) := by
            rw [one_pow, mul_one]; ring
      _ = ((Nat.choose (2 * m - 1) d : ℕ) : ℂ) *
            (((-1 : ℂ) ^ d * (x : ℂ) ^ d) * (u ^ d * u)) := by
            rw [neg_pow, mul_pow]
            ring
      _ = ((-1 : ℂ) ^ d * ((Nat.choose (2 * m - 1) d : ℕ) : ℂ) * (x : ℂ) ^ d) *
            u ^ (d + 1) := by
            rw [← pow_succ]
            ring
  have hint_term : ∀ d : ℕ,
      Integrable (fun θ : AddCircle (1 : ℝ) ↦
        ((-1 : ℂ) ^ d * ((Nat.choose (2 * m - 1) d : ℕ) : ℂ) * (x : ℂ) ^ d) *
          (2 - circleZ θ - star (circleZ θ)) ^ (d + 1)) circleMeasure := by
    intro d
    have hcont : Continuous fun θ : AddCircle (1 : ℝ) ↦
        ((-1 : ℂ) ^ d * ((Nat.choose (2 * m - 1) d : ℕ) : ℂ) * (x : ℂ) ^ d) *
          (2 - circleZ θ - star (circleZ θ)) ^ (d + 1) :=
      continuous_const.mul
        (((continuous_const.sub PolydiscHardyCore.continuous_circleChar).sub
          (continuous_star.comp PolydiscHardyCore.continuous_circleChar)).pow (d + 1))
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsumC :
      ∫ θ : AddCircle (1 : ℝ),
        ((1 - (x : ℂ) * (2 - circleZ θ - star (circleZ θ))) ^ (2 * m - 1) *
          (2 - circleZ θ - star (circleZ θ))) ∂circleMeasure =
      ((2 * evenOpaPoly m x : ℝ) : ℂ) := by
    rw [hexpand, integral_finset_sum_circleMeasure _ _ (fun d _ ↦ hint_term d)]
    simp_rw [integral_const_mul, integral_two_sub_z_sub_star_pow]
    simp only [evenOpaPoly, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_sum,
      Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_natCast,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    have hchoose : Nat.choose (2 * (d + 1)) (d + 1) = 2 * Nat.choose (2 * d + 1) d := by
      have h1 : 2 * (d + 1) = (2 * d + 1) + 1 := by omega
      have hsymm : Nat.choose (2 * d + 1) (d + 1) = Nat.choose (2 * d + 1) d := by
        have h := @Nat.choose_symm_add d (d + 1)
        simpa [Nat.add_assoc, Nat.two_mul] using h.symm
      rw [h1, Nat.choose_succ_succ (2 * d + 1) d, hsymm]
      omega
    have hchooseC : ((Nat.choose (2 * (d + 1)) (d + 1) : ℕ) : ℂ) =
        2 * ((Nat.choose (2 * d + 1) d : ℕ) : ℂ) := by
      exact_mod_cast hchoose
    rw [hchooseC]
    ring
  rw [hsumC, Complex.ofReal_inj] at hcast
  exact hcast

/-- For every even integer $p = 2m$ ($m \ge 1$), the $z$-coefficient $a_1$ of
$q_{1, 2m}[1 - z, 1](z) = a_1 z + a_0$ is a root of `evenOpaPoly m`. -/
theorem evenOpaPoly_coeff_one_eq_zero {m : ℕ} (hm : 1 ≤ m) :
    let p : ℕ := 2 * m
    let _ : Fact ((1 : ℝ) ≤ (p : ℝ)) := ⟨by exact_mod_cast (by omega : 1 ≤ p)⟩
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
    let p' : ℝ≥0∞ := ENNReal.ofReal (p : ℝ)
    let Q := opa p' (one_lt_ofReal hp1) ENNReal.ofReal_ne_top 1
      (polyToLp p' (1 - Polynomial.X)) (constOneLp p') (polyToLp_one_sub_X_ne_zero (p : ℝ))
    evenOpaPoly m (Q.coeff 1).re = 0 := by
  intro p _ hp1 p' Q
  have hprob : IsProbabilityMeasure circleMeasure := isProbabilityMeasure_circleMeasure
  have hQ_mem : Q ∈ polySubspace 1 :=
    opa_mem_polySubspace (one_lt_ofReal hp1) ENNReal.ofReal_ne_top 1
      (polyToLp p' (1 - Polynomial.X)) (constOneLp p') (polyToLp_one_sub_X_ne_zero (p : ℝ))
  obtain ⟨him0, him1, hsum1⟩ := example_one_sub_X_deg_one_real_and_sum_eq_one hp1
  set a₀ : ℝ := (Q.coeff 0).re
  set a₁ : ℝ := (Q.coeff 1).re
  have ha0C : Q.coeff 0 = (a₀ : ℂ) := Complex.ext rfl him0
  have ha1C : Q.coeff 1 = (a₁ : ℂ) := Complex.ext rfl him1
  have hQ_eq : Q = Polynomial.C (a₁ : ℂ) * Polynomial.X + Polynomial.C (a₀ : ℂ) := by
    rw [poly_deg_one_eq hQ_mem, ha0C, ha1C]
  let F : LpCircle p' := polyMulLp p' (polyToLp p' (1 - Polynomial.X)) Q - constOneLp p'
  have hint_orth : ∀ k : ℕ,
      Integrable (fun θ : AddCircle (1 : ℝ) ↦
        ((‖(F : AddCircle (1 : ℝ) → ℂ) θ‖ ^ ((p : ℝ) - 1) : ℝ) : ℂ) *
        complexSgn ((F : AddCircle (1 : ℝ) → ℂ) θ) *
        star (circleZ θ ^ k) *
        star ((polyToLp p' (1 - Polynomial.X) : LpCircle p') θ)) circleMeasure := by
    intro k
    have hcont : Continuous fun θ : AddCircle (1 : ℝ) ↦
        (((1 - 2 * a₁ * (1 - (circleZ θ).re)) ^ (2 * m - 1) : ℝ) : ℂ) *
          (-circleZ θ * star (circleZ θ ^ k) * star (1 - circleZ θ)) := by
      refine (Complex.continuous_ofReal.comp
        ((continuous_const.sub (continuous_const.mul (continuous_const.sub
          (Complex.continuous_re.comp PolydiscHardyCore.continuous_circleChar)))).pow
          (2 * m - 1))).mul ?_
      exact ((PolydiscHardyCore.continuous_circleChar.neg.mul
        (continuous_star.comp (PolydiscHardyCore.continuous_circleChar.pow k))).mul
        (continuous_star.comp (continuous_const.sub PolydiscHardyCore.continuous_circleChar)))
    refine (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).congr ?_
    filter_upwards [Lp.coeFn_sub (polyMulLp p' (polyToLp p' (1 - Polynomial.X)) Q)
        (constOneLp p'),
      polyMulLp_ae_eq p' (polyToLp p' (1 - Polynomial.X)) Q,
      polyToLp_ae_eq p' (1 - Polynomial.X), constOneLp_ae_eq p'] with θ hsub hmul hf h1
    have hFθ : (F : AddCircle (1 : ℝ) → ℂ) θ = Q.eval (circleZ θ) * (1 - circleZ θ) - 1 := by
      dsimp only [F]
      rw [hsub, Pi.sub_apply, hmul, hf, h1]
      simp
    have hfθ : (polyToLp p' (1 - Polynomial.X) : LpCircle p') θ = 1 - circleZ θ := by
      rw [hf]
      simp
    rw [hFθ, hfθ, norm_rpow_mul_complexSgn]
    set z : ℂ := circleZ θ
    have hzz : z * star z = 1 := circleZ_mul_star θ
    have hre : ((z.re : ℝ) : ℂ) = (z + star z) / 2 := by
      rw [Complex.star_def, Complex.add_conj]
      push_cast
      ring
    set tR : ℝ := 1 - 2 * a₁ * (1 - z.re)
    have htC : (tR : ℂ) = 1 - 2 * (a₁ : ℂ) * (1 - (z + star z) / 2) := by
      simp only [tR]
      push_cast
      rw [hre]
    have ha0_eq : (a₀ : ℂ) = 1 - (a₁ : ℂ) := by
      change ((Q.coeff 0).re : ℂ) = 1 - ((Q.coeff 1).re : ℂ)
      rw [← ha0C, ← ha1C]
      linear_combination hsum1
    have hQF : Q.eval z * (1 - z) - 1 = -z * (tR : ℂ) := by
      rw [hQ_eq]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      calc
        ((a₁ : ℂ) * z + (a₀ : ℂ)) * (1 - z) - 1
            = ((a₁ : ℂ) * z + (1 - (a₁ : ℂ))) * (1 - z) - 1 := by rw [ha0_eq]
        _ = -z * (1 - 2 * (a₁ : ℂ) * (1 - (z + star z) / 2)) -
              (a₁ : ℂ) * (1 - z * star z) := by ring
        _ = -z * (1 - 2 * (a₁ : ℂ) * (1 - (z + star z) / 2)) := by
              rw [hzz, sub_self, mul_zero, sub_zero]
        _ = -z * (tR : ℂ) := by rw [htC]
    have hnormF : ‖Q.eval z * (1 - z) - 1‖ = |tR| := by
      rw [hQF, norm_mul, norm_neg, PolydiscHardyCore.norm_circleChar, one_mul, Complex.norm_real,
        Real.norm_eq_abs]
    have hp_sub : (p : ℝ) - 2 = ((2 * (m - 1) : ℕ) : ℝ) := by
      have : p - 2 = 2 * (m - 1) := by omega
      rw [← this, Nat.cast_sub (by omega : 2 ≤ p), Nat.cast_ofNat]
    have hpow_even : ((|tR| ^ ((p : ℝ) - 2) : ℝ) : ℂ) * (tR : ℂ) =
        ((tR ^ (2 * m - 1) : ℝ) : ℂ) := by
      rw [hp_sub, Real.rpow_natCast, pow_mul, sq_abs, ← pow_mul]
      have hexp : 2 * (m - 1) + 1 = 2 * m - 1 := by omega
      push_cast
      rw [← pow_succ, hexp]
    rw [hnormF, hQF]
    calc
      ((tR ^ (2 * m - 1) : ℝ) : ℂ) * (-z * star (z ^ k) * star (1 - z))
          = (((|tR| ^ ((p : ℝ) - 2) : ℝ) : ℂ) * (tR : ℂ)) *
              (-z * star (z ^ k) * star (1 - z)) := by rw [hpow_even]
      _ = ((|tR| ^ ((p : ℝ) - 2) : ℝ) : ℂ) * (-z * (tR : ℂ)) * star (z ^ k) * star (1 - z) := by
            ring
  have hae_sub :
      (fun θ : AddCircle (1 : ℝ) ↦
        ((‖(F : AddCircle (1 : ℝ) → ℂ) θ‖ ^ ((p : ℝ) - 1) : ℝ) : ℂ) *
          complexSgn ((F : AddCircle (1 : ℝ) → ℂ) θ) *
          star (circleZ θ ^ 0) *
          star ((polyToLp p' (1 - Polynomial.X) : LpCircle p') θ) -
        ((‖(F : AddCircle (1 : ℝ) → ℂ) θ‖ ^ ((p : ℝ) - 1) : ℝ) : ℂ) *
          complexSgn ((F : AddCircle (1 : ℝ) → ℂ) θ) *
          star (circleZ θ ^ 1) *
          star ((polyToLp p' (1 - Polynomial.X) : LpCircle p') θ)) =ᵐ[circleMeasure]
      fun θ : AddCircle (1 : ℝ) ↦
        (((1 - 2 * a₁ * (1 - (circleZ θ).re)) ^ (2 * m - 1) *
          ‖1 - circleZ θ‖ ^ 2 : ℝ) : ℂ) := by
    filter_upwards [Lp.coeFn_sub (polyMulLp p' (polyToLp p' (1 - Polynomial.X)) Q)
        (constOneLp p'),
      polyMulLp_ae_eq p' (polyToLp p' (1 - Polynomial.X)) Q,
      polyToLp_ae_eq p' (1 - Polynomial.X), constOneLp_ae_eq p'] with θ hsub hmul hf h1
    have hFθ : (F : AddCircle (1 : ℝ) → ℂ) θ = Q.eval (circleZ θ) * (1 - circleZ θ) - 1 := by
      dsimp only [F]
      rw [hsub, Pi.sub_apply, hmul, hf, h1]
      simp
    have hfθ : (polyToLp p' (1 - Polynomial.X) : LpCircle p') θ = 1 - circleZ θ := by
      rw [hf]
      simp
    rw [hFθ, hfθ, norm_rpow_mul_complexSgn]
    set z : ℂ := circleZ θ
    have hzz : z * star z = 1 := circleZ_mul_star θ
    have hre : ((z.re : ℝ) : ℂ) = (z + star z) / 2 := by
      rw [Complex.star_def, Complex.add_conj]
      push_cast
      ring
    set tR : ℝ := 1 - 2 * a₁ * (1 - z.re)
    have htC : (tR : ℂ) = 1 - 2 * (a₁ : ℂ) * (1 - (z + star z) / 2) := by
      simp only [tR]
      push_cast
      rw [hre]
    have ha0_eq : (a₀ : ℂ) = 1 - (a₁ : ℂ) := by
      change ((Q.coeff 0).re : ℂ) = 1 - ((Q.coeff 1).re : ℂ)
      rw [← ha0C, ← ha1C]
      linear_combination hsum1
    have hQF : Q.eval z * (1 - z) - 1 = -z * (tR : ℂ) := by
      rw [hQ_eq]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      calc
        ((a₁ : ℂ) * z + (a₀ : ℂ)) * (1 - z) - 1
            = ((a₁ : ℂ) * z + (1 - (a₁ : ℂ))) * (1 - z) - 1 := by rw [ha0_eq]
        _ = -z * (1 - 2 * (a₁ : ℂ) * (1 - (z + star z) / 2)) -
              (a₁ : ℂ) * (1 - z * star z) := by ring
        _ = -z * (1 - 2 * (a₁ : ℂ) * (1 - (z + star z) / 2)) := by
              rw [hzz, sub_self, mul_zero, sub_zero]
        _ = -z * (tR : ℂ) := by rw [htC]
    have hnormF : ‖Q.eval z * (1 - z) - 1‖ = |tR| := by
      rw [hQF, norm_mul, norm_neg, PolydiscHardyCore.norm_circleChar, one_mul, Complex.norm_real,
        Real.norm_eq_abs]
    have hsq1z : ((‖1 - z‖ ^ 2 : ℝ) : ℂ) = 2 - z - star z := by
      have h1' : ((‖1 - z‖ ^ 2 : ℝ) : ℂ) = (1 - z) * star (1 - z) := by
        rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
      rw [h1', star_sub, star_one]
      calc (1 - z) * (1 - star z) = 1 - z - star z + z * star z := by ring
        _ = 2 - z - star z := by rw [hzz]; ring
    have hdiff_star :
        -z * ((star (z ^ 0) - star (z ^ 1)) * star (1 - z)) = 2 - z - star z := by
      simp only [pow_zero, pow_one, star_one, star_sub]
      calc
        -z * ((1 - star z) * (1 - star z))
            = -(z - z * star z) * (1 - star z) := by ring
        _ = -(z - 1) * (1 - star z) := by rw [hzz]
        _ = -z + (z * star z) + 1 - star z := by ring
        _ = 2 - z - star z := by rw [hzz]; ring
    have hp_sub : (p : ℝ) - 2 = ((2 * (m - 1) : ℕ) : ℝ) := by
      have : p - 2 = 2 * (m - 1) := by omega
      rw [← this, Nat.cast_sub (by omega : 2 ≤ p), Nat.cast_ofNat]
    have hpow_even : ((|tR| ^ ((p : ℝ) - 2) : ℝ) : ℂ) * (tR : ℂ) =
        ((tR ^ (2 * m - 1) : ℝ) : ℂ) := by
      rw [hp_sub, Real.rpow_natCast, pow_mul, sq_abs, ← pow_mul]
      have hexp : 2 * (m - 1) + 1 = 2 * m - 1 := by omega
      push_cast
      rw [← pow_succ, hexp]
    rw [hnormF, hQF, Complex.ofReal_mul, hsq1z]
    calc
      ((|tR| ^ ((p : ℝ) - 2) : ℝ) : ℂ) * (-z * (tR : ℂ)) * star (z ^ 0) * star (1 - z) -
          ((|tR| ^ ((p : ℝ) - 2) : ℝ) : ℂ) * (-z * (tR : ℂ)) * star (z ^ 1) * star (1 - z)
          = (((|tR| ^ ((p : ℝ) - 2) : ℝ) : ℂ) * (tR : ℂ)) *
              (-z * ((star (z ^ 0) - star (z ^ 1)) * star (1 - z))) := by ring
      _ = ((tR ^ (2 * m - 1) : ℝ) : ℂ) * (2 - z - star z) := by
            rw [hpow_even, hdiff_star]
  have horth_F : ∀ k ≤ 1,
      ∫ θ : AddCircle (1 : ℝ),
        ((‖(F : AddCircle (1 : ℝ) → ℂ) θ‖ ^ ((p : ℝ) - 1) : ℝ) : ℂ) *
          complexSgn ((F : AddCircle (1 : ℝ) → ℂ) θ) *
          star (circleZ θ ^ k) *
          star ((polyToLp p' (1 - Polynomial.X) : LpCircle p') θ) ∂circleMeasure = 0 := by
    intro k hk
    have horth := (eq_opa_iff_integral_eq_zero hp1 1 (polyToLp p' (1 - Polynomial.X))
      (constOneLp p') (polyToLp_one_sub_X_ne_zero (p : ℝ)) hQ_mem).mpr rfl k hk
    have horth' :
        ∫ θ, ((‖((polyMulLp p' (polyToLp p' (1 - Polynomial.X)) Q : AddCircle (1 : ℝ) → ℂ) -
            (constOneLp p' : AddCircle (1 : ℝ) → ℂ)) θ‖ ^ ((p : ℝ) - 1) : ℝ) : ℂ) *
          complexSgn (((polyMulLp p' (polyToLp p' (1 - Polynomial.X)) Q :
            AddCircle (1 : ℝ) → ℂ) - (constOneLp p' : AddCircle (1 : ℝ) → ℂ)) θ) *
          star (circleZ θ ^ k) *
          star ((polyToLp p' (1 - Polynomial.X) : LpCircle p') θ) ∂circleMeasure = 0 := by
      simpa only [p', p] using horth
    rw [← horth']
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (polyMulLp p' (polyToLp p' (1 - Polynomial.X)) Q)
      (constOneLp p')] with θ hsub
    dsimp only [F]
    rw [hsub]
  have hsub_zero :
      ∫ θ : AddCircle (1 : ℝ),
        (((1 - 2 * a₁ * (1 - (circleZ θ).re)) ^ (2 * m - 1) *
          ‖1 - circleZ θ‖ ^ 2 : ℝ) : ℂ) ∂circleMeasure = 0 := by
    have hsub :
        ∫ θ : AddCircle (1 : ℝ),
          (((‖(F : AddCircle (1 : ℝ) → ℂ) θ‖ ^ ((p : ℝ) - 1) : ℝ) : ℂ) *
            complexSgn ((F : AddCircle (1 : ℝ) → ℂ) θ) *
            star (circleZ θ ^ 0) *
            star ((polyToLp p' (1 - Polynomial.X) : LpCircle p') θ) -
          ((‖(F : AddCircle (1 : ℝ) → ℂ) θ‖ ^ ((p : ℝ) - 1) : ℝ) : ℂ) *
            complexSgn ((F : AddCircle (1 : ℝ) → ℂ) θ) *
            star (circleZ θ ^ 1) *
            star ((polyToLp p' (1 - Polynomial.X) : LpCircle p') θ)) ∂circleMeasure = 0 := by
      rw [integral_sub (hint_orth 0) (hint_orth 1), horth_F 0 (by norm_num),
        horth_F 1 (by norm_num), sub_self]
    exact (integral_congr_ae hae_sub).symm.trans hsub
  have hint_eq := integral_ofReal (𝕜 := ℂ) (μ := circleMeasure)
    (f := fun θ : AddCircle (1 : ℝ) ↦
      (1 - 2 * a₁ * (1 - (circleZ θ).re)) ^ (2 * m - 1) * ‖1 - circleZ θ‖ ^ 2)
  have hsub_zero' := Complex.ofReal_eq_zero.mp (hint_eq.symm.trans hsub_zero)
  rw [evenOpaResidual_eq_two_mul_poly hm a₁] at hsub_zero'
  change (2 * evenOpaPoly m a₁ : ℝ) = 0 at hsub_zero'
  linarith

private lemma strictAnti_evenOpaPoly {m : ℕ} (hm : 1 ≤ m) : StrictAnti (evenOpaPoly m) := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have : IsProbabilityMeasure circleMeasure := isProbabilityMeasure_circleMeasure
  intro x y hxy
  rw [← mul_lt_mul_iff_right₀ (two_pos : (0 : ℝ) < 2), ← evenOpaResidual_eq_two_mul_poly hm x,
    ← evenOpaResidual_eq_two_mul_poly hm y]
  let f : AddCircle (1 : ℝ) → ℝ := fun θ ↦
    (1 - 2 * y * (1 - (circleZ θ).re)) ^ (2 * m - 1) * ‖1 - circleZ θ‖ ^ 2
  let g : AddCircle (1 : ℝ) → ℝ := fun θ ↦
    (1 - 2 * x * (1 - (circleZ θ).re)) ^ (2 * m - 1) * ‖1 - circleZ θ‖ ^ 2
  have hf_cont : Continuous f :=
    ((continuous_const.sub (continuous_const.mul (continuous_const.sub
      (Complex.continuous_re.comp PolydiscHardyCore.continuous_circleChar)))).pow
      (2 * m - 1)).mul
      (((continuous_const.sub PolydiscHardyCore.continuous_circleChar).norm).pow 2)
  have hg_cont : Continuous g :=
    ((continuous_const.sub (continuous_const.mul (continuous_const.sub
      (Complex.continuous_re.comp PolydiscHardyCore.continuous_circleChar)))).pow
      (2 * m - 1)).mul
      (((continuous_const.sub PolydiscHardyCore.continuous_circleChar).norm).pow 2)
  have hle : f ≤ g := fun θ ↦ by
    have hu_nn : 0 ≤ 1 - (circleZ θ).re := by
      have hre : (circleZ θ).re ≤ 1 := by
        calc (circleZ θ).re ≤ ‖circleZ θ‖ := Complex.re_le_norm _
          _ = 1 := PolydiscHardyCore.norm_circleChar θ
      linarith
    have harg : 1 - 2 * y * (1 - (circleZ θ).re) ≤ 1 - 2 * x * (1 - (circleZ θ).re) := by
      have := mul_le_mul_of_nonneg_right hxy.le hu_nn
      linarith
    have hodd : Odd (2 * m - 1) := ⟨m - 1, by omega⟩
    exact mul_le_mul_of_nonneg_right (hodd.strictMono_pow.monotone harg) (sq_nonneg _)
  have hθ0 : f ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) < g ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) := by
    have hz : circleZ ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) = -1 := by
      change PolydiscHardyCore.circleChar ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) = -1
      rw [PolydiscHardyCore.circleChar_coe_real,
        show 2 * (Real.pi : ℂ) * Complex.I * ((1 / 2 : ℝ) : ℂ) = (Real.pi : ℂ) * Complex.I by
          push_cast; ring,
        Complex.exp_pi_mul_I]
    have hre : (circleZ ((1 / 2 : ℝ) : AddCircle (1 : ℝ))).re = -1 := by rw [hz]; simp
    have hnorm : ‖1 - circleZ ((1 / 2 : ℝ) : AddCircle (1 : ℝ))‖ = 2 := by
      rw [hz]
      norm_num
    simp only [f, g, hre, hnorm]
    have harg : 1 - 2 * y * (1 - (-1 : ℝ)) < 1 - 2 * x * (1 - (-1 : ℝ)) := by linarith
    have hodd : Odd (2 * m - 1) := ⟨m - 1, by omega⟩
    nlinarith [hodd.strictMono_pow harg]
  have hopen : IsOpen {θ : AddCircle (1 : ℝ) | f θ < g θ} :=
    isOpen_lt hf_cont hg_cont
  have hpos_meas : 0 < circleMeasure {θ : AddCircle (1 : ℝ) | f θ < g θ} := by
    have hvol : circleMeasure = (volume : Measure (AddCircle (1 : ℝ))) :=
      circleMeasure_eq_volume
    rw [hvol]
    exact hopen.measure_pos volume ⟨((1 / 2 : ℝ) : AddCircle (1 : ℝ)), hθ0⟩
  have hint_sub : Integrable (fun θ ↦ g θ - f θ) circleMeasure :=
    (hg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).sub
      (hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  have hsub_pos : 0 < ∫ θ, (g θ - f θ) ∂circleMeasure := by
    rw [integral_pos_iff_support_of_nonneg (fun θ ↦ sub_nonneg.mpr (hle θ)) hint_sub]
    have hsup_eq : Function.support (fun θ ↦ g θ - f θ) = {θ | f θ < g θ} := by
      ext θ
      simp only [Function.mem_support, ne_eq, sub_eq_zero, Set.mem_ofPred_eq]
      exact ⟨fun hne ↦ lt_of_le_of_ne (hle θ) (Ne.symm hne), fun hlt ↦ hlt.ne'⟩
    rwa [hsup_eq]
  rw [integral_sub (hg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))] at hsub_pos
  linarith

/-- Bracket theorem: for any even integer $p = 2m$ ($m \ge 1$) and any rational bounds
$0 < \ell < u$, if `evenOpaPolyRat m l > 0` and `evenOpaPolyRat m u < 0`, then the real
coefficients $(a_0, a_1)$ and unique root $z_0 = -a_0 / a_1$ of $q_{1, 2m}[1 - z, 1](z) = a_1 z +
a_0$
satisfy $a_0 + a_1 = 1$, $\ell < a_1 < u$, $1 - u < a_0 < 1 - \ell$, and
$-(1 - \ell) / \ell < z_0 < -(1 - u) / u$. -/
theorem example_one_sub_X_deg_one_even_bracket {m : ℕ} (hm : 1 ≤ m) {l u : ℚ}
    (hl0 : 0 < l) (hl : 0 < evenOpaPolyRat m l) (hu : evenOpaPolyRat m u < 0) :
    let _ : Fact ((1 : ℝ) ≤ ((2 * m : ℕ) : ℝ)) := ⟨by exact_mod_cast (by omega : 1 ≤ 2 * m)⟩
    have hp1 : (1 : ℝ) < ((2 * m : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < 2 * m)
    let Q := opa (ENNReal.ofReal ((2 * m : ℕ) : ℝ)) (one_lt_ofReal hp1) ENNReal.ofReal_ne_top 1
      (polyToLp (ENNReal.ofReal ((2 * m : ℕ) : ℝ)) (1 - Polynomial.X))
      (constOneLp (ENNReal.ofReal ((2 * m : ℕ) : ℝ)))
      (polyToLp_one_sub_X_ne_zero ((2 * m : ℕ) : ℝ))
    (l : ℝ) < (Q.coeff 1).re ∧ (Q.coeff 1).re < (u : ℝ) ∧
      (1 - (u : ℝ)) < (Q.coeff 0).re ∧ (Q.coeff 0).re < (1 - (l : ℝ)) ∧
      ∃ z₀ : ℝ, Q.eval (z₀ : ℂ) = 0 ∧
        -((1 - (l : ℝ)) / (l : ℝ)) < z₀ ∧ z₀ < -((1 - (u : ℝ)) / (u : ℝ)) := by
  intro _ hp1 Q
  let p : ℕ := 2 * m
  let p' : ℝ≥0∞ := ENNReal.ofReal (p : ℝ)
  obtain ⟨him0, him1, hsum1⟩ := example_one_sub_X_deg_one_real_and_sum_eq_one hp1
  have hQ_mem : Q ∈ polySubspace 1 :=
    opa_mem_polySubspace (one_lt_ofReal hp1) ENNReal.ofReal_ne_top 1
      (polyToLp p' (1 - Polynomial.X)) (constOneLp p') (polyToLp_one_sub_X_ne_zero (p : ℝ))
  set a₀ : ℝ := (Q.coeff 0).re
  set a₁ : ℝ := (Q.coeff 1).re
  have ha0C : Q.coeff 0 = (a₀ : ℂ) := Complex.ext rfl him0
  have ha1C : Q.coeff 1 = (a₁ : ℂ) := Complex.ext rfl him1
  have hsumR : a₀ + a₁ = 1 := by
    have h := congrArg Complex.re hsum1
    rw [Complex.add_re, Complex.one_re] at h
    exact h
  have hroot : evenOpaPoly m a₁ = 0 := evenOpaPoly_coeff_one_eq_zero hm
  have hanti := strictAnti_evenOpaPoly hm
  have hlR : 0 < evenOpaPoly m (l : ℝ) := by
    rw [← evenOpaPolyRat_cast]
    exact_mod_cast hl
  have huR : evenOpaPoly m (u : ℝ) < 0 := by
    rw [← evenOpaPolyRat_cast]
    exact_mod_cast hu
  have hla₁ : (l : ℝ) < a₁ := by
    by_contra hle
    push Not at hle
    have := hanti.antitone hle
    linarith
  have ha₁u : a₁ < (u : ℝ) := by
    by_contra hle
    push Not at hle
    have := hanti.antitone hle
    linarith
  have hl0R : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl0
  have ha₁_pos : 0 < a₁ := hl0R.trans hla₁
  have hu_pos : (0 : ℝ) < (u : ℝ) := hl0R.trans (hla₁.trans ha₁u)
  refine ⟨hla₁, ha₁u, by linarith, by linarith, -(a₀ / a₁), ?_, ?_, ?_⟩
  · rw [poly_deg_one_eq hQ_mem, ha0C, ha1C]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    have ha₁C_ne : (a₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha₁_pos.ne'
    push_cast
    field_simp [ha₁C_ne]
    ring
  · have hsum_a0 : a₀ = 1 - a₁ := by linarith
    rw [hsum_a0, neg_lt_neg_iff, div_lt_div_iff₀ ha₁_pos hl0R]
    nlinarith
  · have hsum_a0 : a₀ = 1 - a₁ := by linarith
    rw [hsum_a0, neg_lt_neg_iff, div_lt_div_iff₀ hu_pos ha₁_pos]
    nlinarith

/-- Helper corollary specializing `example_one_sub_X_deg_one_even_bracket` to a concrete even
exponent `p = 2 * m` with `Fact ((1 : ℝ) ≤ (p : ℕ))` in context. -/
private lemma even_bracket_spec {m p : ℕ} (hm : 1 ≤ m) (hpm : p = 2 * m)
    [Fact ((1 : ℝ) ≤ (p : ℕ))] {l u : ℚ}
    (hl0 : 0 < l) (hl : 0 < evenOpaPolyRat m l) (hu : evenOpaPolyRat m u < 0) :
    let hp1 : (1 : ℝ) < (p : ℕ) := by exact_mod_cast (by omega : 1 < p)
    let Q := opa (ENNReal.ofReal (p : ℕ)) (one_lt_ofReal hp1) ENNReal.ofReal_ne_top 1
      (polyToLp (ENNReal.ofReal (p : ℕ)) (1 - Polynomial.X))
      (constOneLp (ENNReal.ofReal (p : ℕ)))
      (polyToLp_one_sub_X_ne_zero (p : ℕ))
    (l : ℝ) < (Q.coeff 1).re ∧ (Q.coeff 1).re < (u : ℝ) ∧
      (1 - (u : ℝ)) < (Q.coeff 0).re ∧ (Q.coeff 0).re < (1 - (l : ℝ)) := by
  subst hpm
  intro hp1 Q
  obtain ⟨h1, h2, h3, h4, _⟩ := example_one_sub_X_deg_one_even_bracket hm hl0 hl hu
  exact ⟨h1, h2, h3, h4⟩

/-- **Example 6.4(ii)–(v) (`main.tex:918-921`)**: Verified exact 11-decimal-place brackets for
$q_{1,p}[1 - z, 1](z) = a_1 z + a_0$ and its root $z_0 = -a_0 / a_1$ for $p \in \{4, 6, 8, 10\}$,
confirming all printed values in Example 6.4(ii)–(v) (with $a_0 \approx 0.6265611581$ for $p = 4$
and exact 10-decimal agreement for $p = 6, 8, 10$). -/
theorem example_one_sub_X_deg_one_parts_ii_to_v_approx :
    (let _ : Fact ((1 : ℝ) ≤ (4 : ℕ)) := ⟨by norm_num⟩
     let Q4 := opa (ENNReal.ofReal 4) (one_lt_ofReal (by norm_num)) ENNReal.ofReal_ne_top 1
       (polyToLp (ENNReal.ofReal 4) (1 - Polynomial.X)) (constOneLp (ENNReal.ofReal 4))
       (polyToLp_one_sub_X_ne_zero 4)
     (0.37343884190 : ℝ) < (Q4.coeff 1).re ∧ (Q4.coeff 1).re < (0.37343884191 : ℝ) ∧
       (0.62656115809 : ℝ) < (Q4.coeff 0).re ∧ (Q4.coeff 0).re < (0.62656115810 : ℝ)) ∧
    (let _ : Fact ((1 : ℝ) ≤ (6 : ℕ)) := ⟨by norm_num⟩
     let Q6 := opa (ENNReal.ofReal 6) (one_lt_ofReal (by norm_num)) ENNReal.ofReal_ne_top 1
       (polyToLp (ENNReal.ofReal 6) (1 - Polynomial.X)) (constOneLp (ENNReal.ofReal 6))
       (polyToLp_one_sub_X_ne_zero 6)
     (0.39648231217 : ℝ) < (Q6.coeff 1).re ∧ (Q6.coeff 1).re < (0.39648231218 : ℝ) ∧
       (0.60351768782 : ℝ) < (Q6.coeff 0).re ∧ (Q6.coeff 0).re < (0.60351768783 : ℝ)) ∧
    (let _ : Fact ((1 : ℝ) ≤ (8 : ℕ)) := ⟨by norm_num⟩
     let Q8 := opa (ENNReal.ofReal 8) (one_lt_ofReal (by norm_num)) ENNReal.ofReal_ne_top 1
       (polyToLp (ENNReal.ofReal 8) (1 - Polynomial.X)) (constOneLp (ENNReal.ofReal 8))
       (polyToLp_one_sub_X_ne_zero 8)
     (0.41170759619 : ℝ) < (Q8.coeff 1).re ∧ (Q8.coeff 1).re < (0.41170759620 : ℝ) ∧
       (0.58829240380 : ℝ) < (Q8.coeff 0).re ∧ (Q8.coeff 0).re < (0.58829240381 : ℝ)) ∧
    (let _ : Fact ((1 : ℝ) ≤ (10 : ℕ)) := ⟨by norm_num⟩
     let Q10 := opa (ENNReal.ofReal 10) (one_lt_ofReal (by norm_num)) ENNReal.ofReal_ne_top 1
       (polyToLp (ENNReal.ofReal 10) (1 - Polynomial.X)) (constOneLp (ENNReal.ofReal 10))
       (polyToLp_one_sub_X_ne_zero 10)
     (0.42262905851 : ℝ) < (Q10.coeff 1).re ∧ (Q10.coeff 1).re < (0.42262905852 : ℝ) ∧
       (0.57737094148 : ℝ) < (Q10.coeff 0).re ∧ (Q10.coeff 0).re < (0.57737094149 : ℝ)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · let _ : Fact ((1 : ℝ) ≤ (4 : ℕ)) := ⟨by norm_num⟩
    obtain ⟨h1, h2, h3, h4⟩ := even_bracket_spec (m := 2) (p := 4) (by omega) rfl
      (l := 37343884190 / 10 ^ 11) (u := 37343884191 / 10 ^ 11)
      (by norm_num) (by norm_num [evenOpaPolyRat, evenOpaPolyRatAux, Nat.choose])
      (by norm_num [evenOpaPolyRat, evenOpaPolyRatAux, Nat.choose])
    exact ⟨by norm_num at h1 ⊢; exact h1, by norm_num at h2 ⊢; exact h2,
      by norm_num at h3 ⊢; exact h3, by norm_num at h4 ⊢; exact h4⟩
  · let _ : Fact ((1 : ℝ) ≤ (6 : ℕ)) := ⟨by norm_num⟩
    obtain ⟨h1, h2, h3, h4⟩ := even_bracket_spec (m := 3) (p := 6) (by omega) rfl
      (l := 39648231217 / 10 ^ 11) (u := 39648231218 / 10 ^ 11)
      (by norm_num) (by norm_num [evenOpaPolyRat, evenOpaPolyRatAux, Nat.choose])
      (by norm_num [evenOpaPolyRat, evenOpaPolyRatAux, Nat.choose])
    exact ⟨by norm_num at h1 ⊢; exact h1, by norm_num at h2 ⊢; exact h2,
      by norm_num at h3 ⊢; exact h3, by norm_num at h4 ⊢; exact h4⟩
  · let _ : Fact ((1 : ℝ) ≤ (8 : ℕ)) := ⟨by norm_num⟩
    obtain ⟨h1, h2, h3, h4⟩ := even_bracket_spec (m := 4) (p := 8) (by omega) rfl
      (l := 41170759619 / 10 ^ 11) (u := 41170759620 / 10 ^ 11)
      (by norm_num) (by norm_num [evenOpaPolyRat, evenOpaPolyRatAux, Nat.choose])
      (by norm_num [evenOpaPolyRat, evenOpaPolyRatAux, Nat.choose])
    exact ⟨by norm_num at h1 ⊢; exact h1, by norm_num at h2 ⊢; exact h2,
      by norm_num at h3 ⊢; exact h3, by norm_num at h4 ⊢; exact h4⟩
  · let _ : Fact ((1 : ℝ) ≤ (10 : ℕ)) := ⟨by norm_num⟩
    obtain ⟨h1, h2, h3, h4⟩ := even_bracket_spec (m := 5) (p := 10) (by omega) rfl
      (l := 42262905851 / 10 ^ 11) (u := 42262905852 / 10 ^ 11)
      (by norm_num) (by norm_num [evenOpaPolyRat, evenOpaPolyRatAux, Nat.choose])
      (by norm_num [evenOpaPolyRat, evenOpaPolyRatAux, Nat.choose])
    exact ⟨by norm_num at h1 ⊢; exact h1, by norm_num at h2 ⊢; exact h2,
      by norm_num at h3 ⊢; exact h3, by norm_num at h4 ⊢; exact h4⟩

/-- **Example 6.4(vi)–(vii) (`main.tex:922-923`, Case-1 Numerical Erratum & Verified Brackets)**:
For $p = 20$ and $p = 30$, the exact sum identity `example_one_sub_X_deg_one_real_and_sum_eq_one`
gives $a_0 + a_1 = 1$, which contradicts the printed numerical approximations in Example 6.4(vi)
($0.4336619002 + 0.5313377953 = 0.9649996955 \neq 1$) and Example 6.4(vii)
($0.2117474393 + 0.2701449218 = 0.4818923611 \neq 1$). The true 11-decimal-place brackets for
$q_{1,p}[1 - z, 1](z) = a_1 z + a_0$ and its root $z_0 = -a_0 / a_1$ are
- $p = 20$: $a_1 \in (0.45075888196, 0.45075888197)$, $a_0 \in (0.54924111803, 0.54924111804)$,
  $z_0 \in (-1.2184810, -1.2184809)$;
- $p = 30$: $a_1 \in (0.46310542040, 0.46310542041)$, $a_0 \in (0.53689457959, 0.53689457960)$,
  $z_0 \in (-1.1593356, -1.1593355)$. -/
theorem example_one_sub_X_deg_one_parts_vi_vii_erratum :
    (0.4336619002 : ℝ) + 0.5313377953 ≠ 1 ∧
    (0.2117474393 : ℝ) + 0.2701449218 ≠ 1 ∧
    (let _ : Fact ((1 : ℝ) ≤ (20 : ℕ)) := ⟨by norm_num⟩
     let Q20 := opa (ENNReal.ofReal 20) (one_lt_ofReal (by norm_num)) ENNReal.ofReal_ne_top 1
       (polyToLp (ENNReal.ofReal 20) (1 - Polynomial.X)) (constOneLp (ENNReal.ofReal 20))
       (polyToLp_one_sub_X_ne_zero 20)
     Q20.coeff 0 + Q20.coeff 1 = 1 ∧
       (0.45075888196 : ℝ) < (Q20.coeff 1).re ∧ (Q20.coeff 1).re < (0.45075888197 : ℝ) ∧
       (0.54924111803 : ℝ) < (Q20.coeff 0).re ∧ (Q20.coeff 0).re < (0.54924111804 : ℝ)) ∧
    (let _ : Fact ((1 : ℝ) ≤ (30 : ℕ)) := ⟨by norm_num⟩
     let Q30 := opa (ENNReal.ofReal 30) (one_lt_ofReal (by norm_num)) ENNReal.ofReal_ne_top 1
       (polyToLp (ENNReal.ofReal 30) (1 - Polynomial.X)) (constOneLp (ENNReal.ofReal 30))
       (polyToLp_one_sub_X_ne_zero 30)
     Q30.coeff 0 + Q30.coeff 1 = 1 ∧
       (0.46310542040 : ℝ) < (Q30.coeff 1).re ∧ (Q30.coeff 1).re < (0.46310542041 : ℝ) ∧
       (0.53689457959 : ℝ) < (Q30.coeff 0).re ∧ (Q30.coeff 0).re < (0.53689457960 : ℝ)) := by
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · let _ : Fact ((1 : ℝ) ≤ (20 : ℕ)) := ⟨by norm_num⟩
    have hsum := (example_one_sub_X_deg_one_real_and_sum_eq_one (p := (20 : ℕ))
      (by norm_num)).2.2
    obtain ⟨h1, h2, h3, h4⟩ := even_bracket_spec (m := 10) (p := 20) (by omega) rfl
      (l := 45075888196 / 10 ^ 11) (u := 45075888197 / 10 ^ 11)
      (by norm_num) (by norm_num [evenOpaPolyRat, evenOpaPolyRatAux, Nat.choose])
      (by norm_num [evenOpaPolyRat, evenOpaPolyRatAux, Nat.choose])
    exact ⟨hsum, by norm_num at h1 ⊢; exact h1, by norm_num at h2 ⊢; exact h2,
      by norm_num at h3 ⊢; exact h3, by norm_num at h4 ⊢; exact h4⟩
  · let _ : Fact ((1 : ℝ) ≤ (30 : ℕ)) := ⟨by norm_num⟩
    have hsum := (example_one_sub_X_deg_one_real_and_sum_eq_one (p := (30 : ℕ))
      (by norm_num)).2.2
    obtain ⟨h1, h2, h3, h4⟩ := even_bracket_spec (m := 15) (p := 30) (by omega) rfl
      (l := 46310542040 / 10 ^ 11) (u := 46310542041 / 10 ^ 11)
      (by norm_num) (by norm_num [evenOpaPolyRat, evenOpaPolyRatAux, Nat.choose])
      (by norm_num [evenOpaPolyRat, evenOpaPolyRatAux, Nat.choose])
    exact ⟨hsum, by norm_num at h1 ⊢; exact h1, by norm_num at h2 ⊢; exact h2,
      by norm_num at h3 ⊢; exact h3, by norm_num at h4 ⊢; exact h4⟩

end Papers.arxiv_2112_14002
