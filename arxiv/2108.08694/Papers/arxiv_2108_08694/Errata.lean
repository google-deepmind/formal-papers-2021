module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emir Syahreza Fadhilla, Bobby Eka Gunara,
   Ardian Nata Atmaja, "BPS Skyrmions of Generalized Skyrme Model In Higher Dimensions",
   arXiv:2108.08694 (v3), https://arxiv.org/abs/2108.08694. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.ContinuumStrain
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.Filter.Basic
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.Topology.Basic
public import Papers.arxiv_2108_08694.BPSBounds
public import Papers.arxiv_2108_08694.ChiralAndStrain
public import Papers.arxiv_2108_08694.FirstSubmodelAsymptotics
public import Papers.arxiv_2108_08694.FirstSubmodelSolutions
public import Papers.arxiv_2108_08694.HedgehogAnsatz
public import Papers.arxiv_2108_08694.HedgehogWindingAndLagrangian
public import Papers.arxiv_2108_08694.SkyrmeModel

import PaperLib.Analysis.Matrix.CauchyBinetMinors
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.RingTheory.MvPolynomial.Symmetric.Eval
import Mathlib.Topology.Order.IntermediateValue

/-!
# Formalization Notes Counterexamples for `arXiv:2108.08694v3`

This module formalizes compiling, genuine-carrier counterexamples (satisfying all standing
assumptions of the paper) for verified mathematical discrepancies in `arXiv:2108.08694v3`, proved
under standard Lean axioms:

1. **Girard–Newton recurrence**: `e_{k-1}` printed instead of `e_{k-i}`, falsified on
   `MvPolynomial (Fin 2) ℝ` at `k = 2`, `(1, 1)`, alongside repaired `newtonGirardRecurrence`.
2. **Radial-angular strain rank-1 projection**: `x̃ x̃ᵀ / r²` printed instead of `x xᵀ / r²`,
   falsified on `radialSkyrmeAnsatz` with a `d = 2` degree-2 hedgehog map and radial profile
   `2 * arctan (2 / r²)`, contrasted with `rightCauchyGreen_radialSkyrmeAnsatz`.
3. **BPS discriminant coefficient system**: omission of `k = 1` (`0 = K₀ γ₀ γ₁ V`), wrong
   upper index `k = d` in the zero-coefficient system, and omitted `K_{d-1} = B²` factor in the
   top `γ₀ γ_d V` term, falsified on `windingK` and the radial discriminant polynomial.
4. **`s = d` hypergeometric conservation law**: reversed `∓` sign on the radial `(r / 2)^d` term
   relative to the `s = d` implicit function's negative derivative, falsified on closed-form `d = 2,
   s = 2` solutions for both `σ = -1` and `σ = +1` branches.
5. **Self-duality eigenvalue equivalence**: missing non-degeneracy hypothesis allowing `≥ d / 2 + 1`
   vanishing eigenvalues (`hedgehogStrainEigenvaluesEven 2 ![1, 1] 1 0`), and missing global
   sign-product condition `0 < (-σ) * ∏ λᵢ` even when all `λᵢ ≠ 0` (falsified on `![1, 1, 1, 1]`
   and `![-1, 1, 1, 1]`).
6. **Middle-degree sum-of-squares identity**: printed binomial factor `C(2, d / 2)` instead of
   `C(d, d / 2)`, falsified in `d = 4` and `d = 6` alongside
   `Matrix.middle_esymm_sum_sq_decomposition`.
7. **`windingK` equality characterization**: `w_k = 1` vs `w_k² = 1` and omitted `1 ≤ n ≤ d - 1`
   bounds, falsified at `d = 4, n = 1, w = ![-1, -1]` and `d = 4, n = 4, w = ![2, 2]`.
8. **`s ≠ d` hypergeometric termination and pole conditions**: non-termination of `₂F₁` in odd
   spatial dimension (`d = 3, s = 1`) and denominator pole `(2 + d - s) / 2 = 0` at `(d, s) =
   (4, 6)` falsifying the unguarded derivative formula at `θ = π / 2`.
9. **Arbitrary-`R` asymptotic energy bound for `s > d`**: explicit global `d = 1, s = 3` Bogomolnyi
   Skyrmion strictly exceeding the asymptotic profile and energy density for all `r ≥ 2`, and
   strictly exceeding the asymptotic tail integral on `(R, ∞)` for every `R ≥ 2`.
-/

public section

noncomputable section

open Finset Set
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2108_08694

/-! ### 1. Girard–Newton Recurrence Typo -/

section GirardNewtonErratum

/-- **Counterexample to the printed Girard–Newton recurrence (`e_{k-1}` vs `e_{k-i}`)**:
for `σ = Fin 2`, `R = ℝ`, `k = 2`, the printed RHS sums `(-1)^(i-1) * e₁ * p_i`, which vanishes
at `![1, 1]` whereas `2 * e₂(1, 1) = 2` (and `newtonGirardRecurrence 2` restores `2`). -/
theorem erratum_girard_newton_counterexample :
    let lhs : MvPolynomial (Fin 2) ℝ :=
      (2 : MvPolynomial (Fin 2) ℝ) * MvPolynomial.esymm (Fin 2) ℝ 2
    let printedRhs : MvPolynomial (Fin 2) ℝ :=
      ∑ i ∈ Finset.Icc 1 2,
        (-1 : MvPolynomial (Fin 2) ℝ) ^ (i - 1) * MvPolynomial.esymm (Fin 2) ℝ (2 - 1) *
          MvPolynomial.psum (Fin 2) ℝ i
    let repairedRhs : MvPolynomial (Fin 2) ℝ :=
      ∑ i ∈ Finset.Icc 1 2,
        (-1 : MvPolynomial (Fin 2) ℝ) ^ (i - 1) * MvPolynomial.esymm (Fin 2) ℝ (2 - i) *
          MvPolynomial.psum (Fin 2) ℝ i
    lhs.eval ![1, 1] = 2 ∧
      printedRhs.eval ![1, 1] = 0 ∧
      repairedRhs.eval ![1, 1] = 2 ∧
      lhs ≠ printedRhs ∧
      lhs = repairedRhs := by
  intro lhs printedRhs repairedRhs
  have he0 : (MvPolynomial.esymm (Fin 2) ℝ 0).eval ![1, 1] = 1 := by simp
  have he1 : (MvPolynomial.esymm (Fin 2) ℝ 1).eval ![1, 1] = 2 := by
    rw [MvPolynomial.esymm_one]
    simp [Fin.sum_univ_two]; norm_num
  have he2 : (MvPolynomial.esymm (Fin 2) ℝ 2).eval ![1, 1] = 1 := by
    simp only [MvPolynomial.esymm, map_sum, map_prod, MvPolynomial.eval_X]
    rw [show (Finset.univ : Finset (Fin 2)).powersetCard 2 = {Finset.univ} by decide,
      Finset.sum_singleton, Fin.prod_univ_two]
    norm_num
  have hp1 : (MvPolynomial.psum (Fin 2) ℝ 1).eval ![1, 1] = 2 := by
    simp [MvPolynomial.psum, Fin.sum_univ_two]; norm_num
  have hp2 : (MvPolynomial.psum (Fin 2) ℝ 2).eval ![1, 1] = 2 := by
    simp [MvPolynomial.psum, Fin.sum_univ_two]; norm_num
  have hIcc : (Finset.Icc 1 2 : Finset ℕ) = {1, 2} := by decide
  have hlhs_eval : lhs.eval ![1, 1] = 2 := by
    simp only [lhs, map_mul, map_ofNat, he2]; norm_num
  have hpr_eval : printedRhs.eval ![1, 1] = 0 := by
    simp only [printedRhs, hIcc, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), map_add, map_mul,
      map_pow, map_neg, map_one, hp1, hp2, he1]
    norm_num
  have hrep : lhs = repairedRhs := newtonGirardRecurrence (σ := Fin 2) (R := ℝ) 2
  have hrep_eval : repairedRhs.eval ![1, 1] = 2 := by rw [← hrep, hlhs_eval]
  have hne : lhs ≠ printedRhs := fun h ↦ by
    have hev := congrArg (fun p : MvPolynomial (Fin 2) ℝ ↦ p.eval ![1, 1]) h
    rw [hlhs_eval, hpr_eval] at hev
    norm_num at hev
  exact ⟨hlhs_eval, hpr_eval, hrep_eval, hne, hrep⟩

end GirardNewtonErratum

/-! ### 2. Radial-Angular Strain Rank-1 Projection Typo -/

section RadialStrainErratum

private lemma differentiableAt_windingTwoUnitVec {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    DifferentiableAt ℝ
      (fun y : EuclideanSpace ℝ (Fin 2) ↦
        if y = 0 then WithLp.toLp 2 ![1, 0]
        else WithLp.toLp 2 ![(y 0 ^ 2 - y 1 ^ 2) / ‖y‖ ^ 2, 2 * y 0 * y 1 / ‖y‖ ^ 2])
      x := by
  let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun y ↦
    WithLp.toLp 2 ![(y 0 ^ 2 - y 1 ^ 2) / ‖y‖ ^ 2, 2 * y 0 * y 1 / ‖y‖ ^ 2]
  have hp : ∀ i : Fin 2, DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y i) x :=
    differentiableAt_pi.mp (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap.differentiableAt
  have hp0 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) x := hp 0
  have hp1 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) x := hp 1
  have hnsq_ne : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  have hnsq_eq : (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) = fun y ↦ y 0 ^ 2 + y 1 ^ 2 := by
    ext y
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial]; ring
  have hnsq : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) x := by
    rw [hnsq_eq]
    exact (hp0.pow 2).add (hp1.pow 2)
  have hinv : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ (‖y‖ ^ 2)⁻¹) x := by
    simpa only [Function.comp_def] using (hasDerivAt_inv hnsq_ne).differentiableAt.comp x hnsq
  have h0 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦
      (y 0 ^ 2 - y 1 ^ 2) / ‖y‖ ^ 2) x := by
    simp_rw [div_eq_mul_inv]
    exact ((hp0.pow 2).sub (hp1.pow 2)).mul hinv
  have h1 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦
      2 * y 0 * y 1 / ‖y‖ ^ 2) x := by
    simp_rw [div_eq_mul_inv]
    exact ((hp0.const_mul 2).mul hp1).mul hinv
  have hg : DifferentiableAt ℝ g x := by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.differentiableAt.comp x ?_
    refine differentiableAt_pi.mpr fun i ↦ ?_
    fin_cases i
    · exact h0
    · exact h1
  have hev : (fun y : EuclideanSpace ℝ (Fin 2) ↦
      if y = 0 then WithLp.toLp 2 ![1, 0]
      else WithLp.toLp 2 ![(y 0 ^ 2 - y 1 ^ 2) / ‖y‖ ^ 2, 2 * y 0 * y 1 / ‖y‖ ^ 2]) =ᶠ[nhds x]
      g := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    simp [g, hy]
  exact hg.congr_of_eventuallyEq hev

/-- **Counterexample to printed radial strain rank-1 projection (`x̃ x̃ᵀ / r²` vs `x xᵀ / r²`)**:
on `d = 2` with the genuine winding-2 hedgehog unit vector `n(y) = ((y₀²-y₁²)/r², 2y₀y₁/r²)` and
the `d = 2, B = 2` second-submodel BPS profile `ξ(r) = 2 arctan(2 / r²)` evaluated at
`x = (1, 1)` (`‖x‖² = 2`), all standing assumptions hold (`∀ y, ‖n y‖² = 1`,
`∀ t > 0, n(tx) = n(x)`), yet `D₀₀` differs from the printed `x̃₀² / r²` formula by `3 / 4`. -/
theorem erratum_radialStrain_projection_counterexample :
    let n : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun y ↦
      if y = 0 then WithLp.toLp 2 ![1, 0]
      else WithLp.toLp 2 ![(y 0 ^ 2 - y 1 ^ 2) / ‖y‖ ^ 2, 2 * y 0 * y 1 / ‖y‖ ^ 2]
    let ξ : ℝ → ℝ := fun r ↦ 2 * Real.arctan (2 / r ^ 2)
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    x ≠ 0 ∧ (∀ y, ‖n y‖ ^ 2 = 1) ∧ (∀ y, ‖radialSkyrmeAnsatz ξ n y‖ ^ 2 = 1) ∧
      (∀ t : ℝ, 0 < t → n (t • x) = n x) ∧
      DifferentiableAt ℝ ξ ‖x‖ ∧ DifferentiableAt ℝ n x ∧
      Matrix.rightCauchyGreen (skyrmeJacobian (radialSkyrmeAnsatz ξ n) x) 0 0 -
        ((Real.sin (ξ ‖x‖) / ‖x‖) ^ 2 * radialTildeStrainMatrix n x 0 0 +
          (deriv ξ ‖x‖ ^ 2 - (Real.sin (ξ ‖x‖) / ‖x‖) ^ 2) *
            (radialTildeMap n x 0 * radialTildeMap n x 0 / ‖x‖ ^ 2)) = 3 / 4 ∧
      Matrix.rightCauchyGreen (skyrmeJacobian (radialSkyrmeAnsatz ξ n) x) 0 0 ≠
        (Real.sin (ξ ‖x‖) / ‖x‖) ^ 2 * radialTildeStrainMatrix n x 0 0 +
          (deriv ξ ‖x‖ ^ 2 - (Real.sin (ξ ‖x‖) / ‖x‖) ^ 2) *
            (radialTildeMap n x 0 * radialTildeMap n x 0 / ‖x‖ ^ 2) := by
  intro n ξ x
  have hx0 : x 0 = 1 := rfl
  have hx1 : x 1 = 1 := rfl
  have hx_norm_sq : ‖x‖ ^ 2 = 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
    simp [x]
    norm_num
  have hx_ne : x ≠ 0 := fun h ↦ by
    have : ‖x‖ ^ 2 = 0 := by rw [h]; simp
    linarith
  have hsphere : ∀ y, ‖n y‖ ^ 2 = 1 := by
    intro y
    by_cases hy : y = 0
    · rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
      simp [n, hy]
    · have hy_sq : y 0 ^ 2 + y 1 ^ 2 = ‖y‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
        simp only [RCLike.inner_apply, conj_trivial]; ring
      have hnsq_ne : ‖y‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hy)
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
      simp only [n, hy, ↓reduceIte, RCLike.inner_apply, conj_trivial, WithLp.ofLp_toLp,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have hnum : (y 0 ^ 2 - y 1 ^ 2) ^ 2 + (2 * y 0 * y 1) ^ 2 = (y 0 ^ 2 + y 1 ^ 2) ^ 2 := by
        ring
      calc
        ((y 0 ^ 2 - y 1 ^ 2) / ‖y‖ ^ 2) * ((y 0 ^ 2 - y 1 ^ 2) / ‖y‖ ^ 2) +
            (2 * y 0 * y 1 / ‖y‖ ^ 2) * (2 * y 0 * y 1 / ‖y‖ ^ 2) =
            ((y 0 ^ 2 - y 1 ^ 2) ^ 2 + (2 * y 0 * y 1) ^ 2) / (‖y‖ ^ 2) ^ 2 := by ring
        _ = (‖y‖ ^ 2) ^ 2 / (‖y‖ ^ 2) ^ 2 := by rw [hnum, hy_sq]
        _ = 1 := div_self (pow_ne_zero 2 hnsq_ne)
  have hphi_sphere : ∀ y, ‖radialSkyrmeAnsatz ξ n y‖ ^ 2 = 1 := fun y ↦
    norm_sq_radialSkyrmeAnsatz ξ (hsphere y)
  have hhom : ∀ t : ℝ, 0 < t → n (t • x) = n x := by
    intro t ht
    have htx_ne : t • x ≠ 0 := smul_ne_zero ht.ne' hx_ne
    have htx_norm : ‖t • x‖ ^ 2 = t ^ 2 * ‖x‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht, mul_pow]
    simp only [n, htx_ne, hx_ne, ↓reduceIte, PiLp.smul_apply, smul_eq_mul, htx_norm]
    ext i
    fin_cases i <;> simp <;> field_simp [ht.ne', (show ‖x‖ ^ 2 ≠ 0 by linarith)]
  have hr_ne : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx_ne
  have hξ_hasDeriv : HasDerivAt ξ (-(2 * (2 / ‖x‖ ^ 3))) ‖x‖ := by
    have hinv : HasDerivAt (fun r : ℝ ↦ 2 / r ^ 2) (-(4 / ‖x‖ ^ 3)) ‖x‖ := by
      have hp : HasDerivAt (fun r : ℝ ↦ (r ^ 2)⁻¹)
          (-(2 * ‖x‖) / (‖x‖ ^ 2) ^ 2) ‖x‖ :=
        (((hasDerivAt_id ‖x‖).pow 2).inv (pow_ne_zero 2 hr_ne)).congr_deriv (by simp)
      have hm := hp.const_mul (2 : ℝ)
      refine hm.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r ↦ by
        simp [div_eq_mul_inv]) |>.congr_deriv ?_
      field_simp [hr_ne]; ring
    have harctan := hinv.arctan.const_mul 2
    have harg : 2 / ‖x‖ ^ 2 = 1 := by rw [hx_norm_sq]; norm_num
    refine (harctan.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    rw [harg]; ring
  have hξ_diff : DifferentiableAt ℝ ξ ‖x‖ := hξ_hasDeriv.differentiableAt
  have hn_diff : DifferentiableAt ℝ n x := differentiableAt_windingTwoUnitVec hx_ne
  have hsin_val : Real.sin (ξ ‖x‖) = 1 := by
    have harg : 2 / ‖x‖ ^ 2 = 1 := by rw [hx_norm_sq]; norm_num
    simp only [ξ, harg, Real.arctan_one]
    rw [show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  have hderiv_sq : deriv ξ ‖x‖ ^ 2 = 2 := by
    rw [hξ_hasDeriv.deriv]
    have h24 : (-(2 * (2 / ‖x‖ ^ 3))) ^ 2 = 16 / (‖x‖ ^ 2) ^ 3 := by ring
    rw [h24, hx_norm_sq]; norm_num
  have hsin_div_sq : (Real.sin (ξ ‖x‖) / ‖x‖) ^ 2 = 1 / 2 := by
    rw [hsin_val, div_pow, one_pow, hx_norm_sq]
  have htilde0 : radialTildeMap n x 0 = 0 := by
    simp only [radialTildeMap_apply, PiLp.smul_apply, smul_eq_mul, n, hx_ne, ↓reduceIte,
      Matrix.cons_val_zero, hx0, hx1]
    norm_num
  have hrepaired := rightCauchyGreen_radialSkyrmeAnsatz hx_ne hsphere hξ_diff hn_diff 0 0
  have hdiff_eq :
      Matrix.rightCauchyGreen (skyrmeJacobian (radialSkyrmeAnsatz ξ n) x) 0 0 -
        ((Real.sin (ξ ‖x‖) / ‖x‖) ^ 2 * radialTildeStrainMatrix n x 0 0 +
          (deriv ξ ‖x‖ ^ 2 - (Real.sin (ξ ‖x‖) / ‖x‖) ^ 2) *
            (radialTildeMap n x 0 * radialTildeMap n x 0 / ‖x‖ ^ 2)) = 3 / 4 := by
    rw [hrepaired, hderiv_sq, hsin_div_sq, htilde0, hx0, hx_norm_sq]
    norm_num
  have hne : Matrix.rightCauchyGreen (skyrmeJacobian (radialSkyrmeAnsatz ξ n) x) 0 0 ≠
      (Real.sin (ξ ‖x‖) / ‖x‖) ^ 2 * radialTildeStrainMatrix n x 0 0 +
        (deriv ξ ‖x‖ ^ 2 - (Real.sin (ξ ‖x‖) / ‖x‖) ^ 2) *
          (radialTildeMap n x 0 * radialTildeMap n x 0 / ‖x‖ ^ 2) := by
    intro heq
    rw [heq, sub_self] at hdiff_eq
    norm_num at hdiff_eq
  exact ⟨hx_ne, hsphere, hphi_sphere, hhom, hξ_diff, hn_diff, hdiff_eq, hne⟩

end RadialStrainErratum

/-! ### 3. BPS Discriminant Polynomial Coefficient System Errors -/

section BpsDiscriminantErratum

/-- Exact radial BPS discriminant residual from `ℒ_eff - ℒ_BPS` at radial coordinate `r`:
`Q² / (4 r^{2(d-1)}) - (∑_{n=1}^d γ_n (sin ξ / r)^{2(n-1)} K_{n-1}) *`
`(γ₀ V + ∑_{m=1}^d γ_m (sin ξ / r)^{2m} K_m)`. -/
def bpsDiscriminantResidual (d : ℕ) (γ₀ : ℝ) (γ : ℕ → ℝ) (V Q ξ r : ℝ)
    (w : Fin (d / 2) → ℤ) : ℝ :=
  Q ^ 2 / (4 * r ^ (2 * (d - 1))) -
    (∑ n ∈ Finset.Icc 1 d,
        γ n * (Real.sin ξ / r) ^ (2 * (n - 1)) * windingK d (n - 1) w) *
      (γ₀ * V + ∑ m ∈ Finset.Icc 1 d,
        γ m * (Real.sin ξ / r) ^ (2 * m) * windingK d m w)

theorem bpsDiscriminantResidual_def (d : ℕ) (γ₀ : ℝ) (γ : ℕ → ℝ) (V Q ξ r : ℝ)
    (w : Fin (d / 2) → ℤ) :
    bpsDiscriminantResidual d γ₀ γ V Q ξ r w =
      Q ^ 2 / (4 * r ^ (2 * (d - 1))) -
        (∑ n ∈ Finset.Icc 1 d,
            γ n * (Real.sin ξ / r) ^ (2 * (n - 1)) * windingK d (n - 1) w) *
          (γ₀ * V + ∑ m ∈ Finset.Icc 1 d,
            γ m * (Real.sin ξ / r) ^ (2 * m) * windingK d m w) := by rfl

@[simp]
theorem bpsDiscriminantResidual_apply (d : ℕ) (γ₀ : ℝ) (γ : ℕ → ℝ) (V Q ξ r : ℝ)
    (w : Fin (d / 2) → ℤ) :
    bpsDiscriminantResidual d γ₀ γ V Q ξ r w =
      Q ^ 2 / (4 * r ^ (2 * (d - 1))) -
        (∑ n ∈ Finset.Icc 1 d,
            γ n * (Real.sin ξ / r) ^ (2 * (n - 1)) * windingK d (n - 1) w) *
          (γ₀ * V + ∑ m ∈ Finset.Icc 1 d,
            γ m * (Real.sin ξ / r) ^ (2 * m) * windingK d m w) := by rfl

/-- Order-`k` polynomial coefficient `(sin ξ / r)^{2(k-1)}` in the product
`(∑_{n=1}^d γ_n u^{n-1} K_{n-1})(γ₀ V + ∑_{m=1}^d γ_m u^m K_m)` of the BPS discriminant:
`K_{k-1} γ₀ γ_k V` (for `1 ≤ k ≤ d`) plus `∑_{n+m=k, 1 ≤ n, m ≤ d} γ_n γ_m K_{n-1} K_m`. -/
def bpsDiscriminantCoeff (d k : ℕ) (γ₀ : ℝ) (γ : ℕ → ℝ) (V : ℝ)
    (w : Fin (d / 2) → ℤ) : ℝ :=
  (if k ≤ d then windingK d (k - 1) w * γ₀ * γ k * V else 0) +
    ∑ n ∈ Finset.Icc 1 d, ∑ m ∈ Finset.Icc 1 d,
      if n + m = k then γ n * γ m * windingK d (n - 1) w * windingK d m w else 0

theorem bpsDiscriminantCoeff_def (d k : ℕ) (γ₀ : ℝ) (γ : ℕ → ℝ) (V : ℝ)
    (w : Fin (d / 2) → ℤ) :
    bpsDiscriminantCoeff d k γ₀ γ V w =
      (if k ≤ d then windingK d (k - 1) w * γ₀ * γ k * V else 0) +
        ∑ n ∈ Finset.Icc 1 d, ∑ m ∈ Finset.Icc 1 d,
          if n + m = k then γ n * γ m * windingK d (n - 1) w * windingK d m w else 0 := by rfl

@[simp]
theorem bpsDiscriminantCoeff_apply (d k : ℕ) (γ₀ : ℝ) (γ : ℕ → ℝ) (V : ℝ)
    (w : Fin (d / 2) → ℤ) :
    bpsDiscriminantCoeff d k γ₀ γ V w =
      (if k ≤ d then windingK d (k - 1) w * γ₀ * γ k * V else 0) +
        ∑ n ∈ Finset.Icc 1 d, ∑ m ∈ Finset.Icc 1 d,
          if n + m = k then γ n * γ m * windingK d (n - 1) w * windingK d m w else 0 := by rfl

private lemma windingK_two_zero (w : Fin 1 → ℤ) : windingK 2 0 w = 1 := by
  rw [windingK_even even_two]; norm_num

private lemma windingK_two_one (w : Fin 1 → ℤ) : windingK 2 1 w = (w 0 : ℝ) ^ 2 := by
  rw [windingK_even even_two, show (1 + 1 : ℕ) = 2 by rfl, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp [MvPolynomial.esymm_one]

private lemma windingK_two_two (w : Fin 1 → ℤ) : windingK 2 2 w = 0 :=
  windingK_top_eq_zero (by decide : 1 ≤ 2) w

/-- **Counterexample to the omission of `k = 1` (`0 = K₀ γ₀ γ₁ V`)**:
in `d = 2` with `w = fun _ ↦ 2`, `γ₀ = 1`, `V = 1`, `γ₁ = 1`, `γ₂ = 0`, `ξ = π / 2`, and `Q = 4`,
the printed system with `k ∈ Ico 2 d` (`∅`), `k ∈ Icc (d + 1) (2d)`, and the `Q² / 4` equation is
satisfied, yet the true `r⁰` (`k = 1`) coefficient is `1 ≠ 0` and the radial discriminant residual
at `r = 1` equals `-1 ≠ 0`. -/
theorem erratum_bps_discriminant_missing_k1 :
    let d : ℕ := 2
    let γ₀ : ℝ := 1
    let γ : ℕ → ℝ := fun n ↦ if n = 1 then 1 else 0
    let V : ℝ := 1
    let w : Fin (d / 2) → ℤ := fun _ ↦ 2
    let Q : ℝ := 4
    (∀ k ∈ Finset.Ico 2 d, bpsDiscriminantCoeff d k γ₀ γ V w = 0) ∧
      (∀ k ∈ Finset.Icc (d + 1) (2 * d), bpsDiscriminantCoeff d k γ₀ γ V w = 0) ∧
      Real.sin (Real.pi / 2) ^ (2 * (d - 1)) *
        (γ₀ * γ d * V + ∑ n ∈ Finset.Icc 1 d, ∑ m ∈ Finset.Icc 1 d,
          if n + m = d then γ n * γ m * windingK d (n - 1) w * windingK d m w else 0) =
        Q ^ 2 / 4 ∧
      bpsDiscriminantCoeff d 1 γ₀ γ V w = 1 ∧
      bpsDiscriminantResidual d γ₀ γ V Q (Real.pi / 2) 1 w = -1 := by
  intro d γ₀ γ V w Q
  have hIco : Finset.Ico 2 d = ∅ := by decide
  have hIcc1 : (Finset.Icc 1 d : Finset ℕ) = {1, 2} := by decide
  have hIcc2 : (Finset.Icc (d + 1) (2 * d) : Finset ℕ) = {3, 4} := by decide
  refine ⟨fun k hk ↦ (by rw [hIco] at hk; exact (Finset.notMem_empty k hk).elim), ?_, ?_, ?_, ?_⟩
  · intro k hk
    rw [hIcc2, Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl <;>
    · simp only [bpsDiscriminantCoeff_apply, d, γ₀, γ, V, w, hIcc1]
      rw [ite_eq_right_iff.mpr fun h ↦ by omega]
      simp [Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
  · simp only [Real.sin_pi_div_two, one_pow, one_mul, d, γ₀, γ, V, w, Q, hIcc1,
      Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), windingK_two_one]
    norm_num
  · simp only [bpsDiscriminantCoeff_apply, d, γ₀, γ, V, w, hIcc1,
      Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
    norm_num
  · simp only [bpsDiscriminantResidual_apply, Real.sin_pi_div_two, d, γ₀, γ, V, w, Q, hIcc1,
      Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), windingK_two_one, windingK_two_two]
    norm_num

/-- **Counterexample to the upper index `k = d` in the zero-coefficient system**:
taking `k ∈ Icc 2 d` literally contradicts the valid First Submodel itself (`d = 2, γ₀ = 1,
γ₁ = 0, γ₂ = 1, V = 1, w = fun _ ↦ 2`) at `k = 2`, giving `K₁ γ₀ γ₂ V = 4 ≠ 0`. -/
theorem erratum_bps_discriminant_upper_bound_d :
    let d : ℕ := 2
    let γ₀ : ℝ := 1
    let γ : ℕ → ℝ := fun n ↦ if n = 2 then 1 else 0
    let V : ℝ := 1
    let w : Fin (d / 2) → ℤ := fun _ ↦ 2
    bpsDiscriminantCoeff d d γ₀ γ V w = 4 ∧
      bpsDiscriminantCoeff d d γ₀ γ V w ≠ 0 := by
  intro d γ₀ γ V w
  have hIcc1 : (Finset.Icc 1 d : Finset ℕ) = {1, 2} := by decide
  have hK1 : windingK 2 1 (fun _ : Fin 1 ↦ (2 : ℤ)) = 4 := by
    rw [windingK_two_one]; norm_num
  have hval : bpsDiscriminantCoeff d d γ₀ γ V w = 4 := by
    simp only [bpsDiscriminantCoeff_apply, d, γ₀, γ, V, w, hIcc1,
      Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h), show (2 - 1 : ℕ) = 1 by rfl, hK1]
    norm_num
  exact ⟨hval, by rw [hval]; norm_num⟩

/-- **Counterexample to the omitted `B² = K_{d-1}` factor in the top `γ₀ γ_d V` equation**:
in `d = 4` with `w = ![1, 2]` (`B = 2`, `K₃ = 4`), `γ₀ = 1`, `γ₄ = 1`, `γ₁ = γ₂ = γ₃ = 0`,
`V = 1`, and `sin ξ = 1`, the exact `Q² / 4` coefficient is `K₃ γ₀ γ₄ V = 4`, whereas the printed
formula without `K_{d-1}` evaluates to `γ₀ γ₄ V = 1 ≠ 4`. -/
theorem erratum_bps_discriminant_missing_Kpred :
    let d : ℕ := 4
    let γ₀ : ℝ := 1
    let γ : ℕ → ℝ := fun n ↦ if n = 4 then 1 else 0
    let V : ℝ := 1
    let w : Fin (d / 2) → ℤ := fun i ↦ if i.val = 0 then 1 else 2
    let Q : ℝ := 4
    windingK d (d - 1) w = 4 ∧
      Real.sin (Real.pi / 2) ^ (2 * (d - 1)) * bpsDiscriminantCoeff d d γ₀ γ V w = 4 ∧
      bpsDiscriminantResidual d γ₀ γ V Q (Real.pi / 2) 1 w = 0 ∧
      Real.sin (Real.pi / 2) ^ (2 * (d - 1)) *
        (γ₀ * γ d * V + ∑ n ∈ Finset.Icc 1 d, ∑ m ∈ Finset.Icc 1 d,
          if n + m = d then γ n * γ m * windingK d (n - 1) w * windingK d m w else 0) = 1 ∧
      Real.sin (Real.pi / 2) ^ (2 * (d - 1)) *
        (γ₀ * γ d * V + ∑ n ∈ Finset.Icc 1 d, ∑ m ∈ Finset.Icc 1 d,
          if n + m = d then γ n * γ m * windingK d (n - 1) w * windingK d m w else 0) ≠
        Q ^ 2 / 4 := by
  intro d γ₀ γ V w Q
  have hK3 : windingK d (d - 1) w = 4 := by
    rw [windingK_pred_eq_prod_sq (by decide : 1 ≤ d)]
    have heq : (Finset.univ : Finset (Fin (d / 2))) = {⟨0, by decide⟩, ⟨1, by decide⟩} := by
      decide
    rw [heq, Finset.prod_pair (by decide)]
    simp [w]; norm_num
  have hK4 : windingK d d w = 0 := windingK_top_eq_zero (by decide) w
  have hIcc4 : (Finset.Icc 1 d : Finset ℕ) = {1, 2, 3, 4} := by decide
  have hsum_cross :
      (∑ n ∈ Finset.Icc 1 d, ∑ m ∈ Finset.Icc 1 d,
        if n + m = d then γ n * γ m * windingK d (n - 1) w * windingK d m w else 0) = 0 := by
    refine Finset.sum_eq_zero fun n hn ↦ Finset.sum_eq_zero fun m hm ↦ ?_
    rw [Finset.mem_Icc] at hn hm
    by_cases hn4 : n = 4
    · subst hn4; rw [ite_eq_right_iff]; intro h; dsimp only [d] at h; omega
    · simp [γ, hn4]
  have hexact : Real.sin (Real.pi / 2) ^ (2 * (d - 1)) *
      bpsDiscriminantCoeff d d γ₀ γ V w = 4 := by
    rw [bpsDiscriminantCoeff_apply, ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h),
      hsum_cross, add_zero, hK3]
    simp [Real.sin_pi_div_two, d, γ₀, γ, V]
  have hres : bpsDiscriminantResidual d γ₀ γ V Q (Real.pi / 2) 1 w = 0 := by
    rw [bpsDiscriminantResidual_apply]
    have hs1 : (∑ n ∈ Finset.Icc 1 d,
        γ n * (Real.sin (Real.pi / 2) / 1) ^ (2 * (n - 1)) * windingK d (n - 1) w) = 4 := by
      rw [hIcc4, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
      have h4d : (4 - 1 : ℕ) = d - 1 := rfl
      simp only [γ, Real.sin_pi_div_two, div_one, one_pow]
      split_ifs <;> try omega
      simpa only [one_mul, zero_mul, add_zero, zero_add, h4d] using hK3
    have hs2 : (∑ m ∈ Finset.Icc 1 d,
        γ m * (Real.sin (Real.pi / 2) / 1) ^ (2 * m) * windingK d m w) = 0 := by
      rw [hIcc4, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
      have h4d : (4 : ℕ) = d := rfl
      simp only [γ, Real.sin_pi_div_two, div_one, one_pow]
      split_ifs <;> try omega
      simpa only [one_mul, zero_mul, add_zero, zero_add, h4d] using hK4
    rw [hs1, hs2]
    norm_num [d, γ₀, V, Q]
  have hprinted : Real.sin (Real.pi / 2) ^ (2 * (d - 1)) *
      (γ₀ * γ d * V + ∑ n ∈ Finset.Icc 1 d, ∑ m ∈ Finset.Icc 1 d,
        if n + m = d then γ n * γ m * windingK d (n - 1) w * windingK d m w else 0) = 1 := by
    rw [hsum_cross, add_zero]
    simp [Real.sin_pi_div_two, d, γ₀, γ, V]
  refine ⟨hK3, hexact, hres, hprinted, ?_⟩
  rw [hprinted]; norm_num [Q]

end BpsDiscriminantErratum

/-! ### 4. Reversed `∓` Sign in the `s = d` Implicit Conservation Law -/

section FirstSubmodelImplicitEqErratum

private lemma exp_sub_one_div_four_div_sqrt_two_lt_one {r : ℝ}
    (hr : r ∈ Set.Ioo (1 / 2 : ℝ) (5 / 4)) :
    Real.exp ((r ^ 2 - 1) / 4) / Real.sqrt 2 < 1 := by
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  rw [div_lt_one hs2]
  have h14 : Real.exp ((r ^ 2 - 1) / 4) ≤ Real.exp (1 / 4) :=
    Real.exp_le_exp.mpr (by nlinarith [hr.1, hr.2])
  have hexp_lt : Real.exp (1 / 4 : ℝ) < 4 / 3 := by
    have h := Real.add_one_lt_exp (show (-1 / 4 : ℝ) ≠ 0 by norm_num)
    have hinv : (Real.exp (-1 / 4 : ℝ))⁻¹ < (3 / 4 : ℝ)⁻¹ :=
      inv_strictAnti₀ (by norm_num) (by linarith)
    rw [← Real.exp_neg] at hinv
    linarith [show (-(-1 / 4 : ℝ)) = 1 / 4 by norm_num, show (3 / 4 : ℝ)⁻¹ = 4 / 3 by norm_num]
  have h43 : (4 / 3 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4 / 3)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

private lemma hasDerivAt_two_mul_arcsin_exp_neg_sq_div_four {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun t : ℝ ↦ 2 * Real.arcsin (Real.exp (-(t ^ 2 / 4))))
      (-(r * Real.exp (-(r ^ 2 / 4)) / Real.sqrt (1 - Real.exp (-(r ^ 2 / 4)) ^ 2))) r := by
  have harg_pos : 0 < r ^ 2 / 4 := by positivity
  have hexp_lt : Real.exp (-(r ^ 2 / 4)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hexp_pos : 0 < Real.exp (-(r ^ 2 / 4)) := Real.exp_pos _
  have hu : HasDerivAt (fun t : ℝ ↦ Real.exp (-(t ^ 2 / 4)))
      (-(r / 2) * Real.exp (-(r ^ 2 / 4))) r := by
    have hp : HasDerivAt (fun t : ℝ ↦ -(t ^ 2 / 4)) (-(r / 2)) r := by
      refine (((hasDerivAt_pow 2 r).div_const 4).neg).congr_deriv ?_; ring
    simpa [mul_comm] using hp.exp
  have harc := (Real.hasDerivAt_arcsin (by linarith) hexp_lt.ne).comp r hu
  refine (harc.const_mul 2).congr_deriv ?_
  ring

private lemma hasDerivAt_two_mul_arcsin_exp_sub_one_div_four {r : ℝ}
    (hr : r ∈ Set.Ioo (1 / 2 : ℝ) (5 / 4)) :
    HasDerivAt (fun t : ℝ ↦ 2 * Real.arcsin (Real.exp ((t ^ 2 - 1) / 4) / Real.sqrt 2))
      (r * (Real.exp ((r ^ 2 - 1) / 4) / Real.sqrt 2) /
        Real.sqrt (1 - (Real.exp ((r ^ 2 - 1) / 4) / Real.sqrt 2) ^ 2)) r := by
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hu_pos : 0 < Real.exp ((r ^ 2 - 1) / 4) / Real.sqrt 2 :=
    div_pos (Real.exp_pos _) hs2_pos
  have hu_lt : Real.exp ((r ^ 2 - 1) / 4) / Real.sqrt 2 < 1 :=
    exp_sub_one_div_four_div_sqrt_two_lt_one hr
  have hu : HasDerivAt (fun t : ℝ ↦ Real.exp ((t ^ 2 - 1) / 4) / Real.sqrt 2)
      ((r / 2) * Real.exp ((r ^ 2 - 1) / 4) / Real.sqrt 2) r := by
    have hp : HasDerivAt (fun t : ℝ ↦ (t ^ 2 - 1) / 4) (r / 2) r := by
      refine (((hasDerivAt_pow 2 r).sub_const 1).div_const 4).congr_deriv ?_; ring
    simpa [mul_comm] using hp.exp.div_const (Real.sqrt 2)
  have harc := (Real.hasDerivAt_arcsin (by linarith) hu_lt.ne).comp r hu
  refine (harc.const_mul 2).congr_deriv ?_
  ring

private lemma bogomolnyi_dimTwo_eq_of_sin_half {σ : ℝ} {ξ : ℝ → ℝ} {r : ℝ}
    (hr : 0 < r) (hu_pos : 0 < Real.sin (ξ r / 2)) (hcos_pos : 0 < Real.cos (ξ r / 2))
    (hderiv : deriv ξ r = σ * r * Real.sin (ξ r / 2) / Real.cos (ξ r / 2)) :
    IsFirstSubmodelBogomolnyiPm σ 2 1 1 1 2 ξ r := by
  have hsin_full : Real.sin (ξ r) = 2 * Real.sin (ξ r / 2) * Real.cos (ξ r / 2) := by
    simpa [show 2 * (ξ r / 2) = ξ r by ring] using Real.sin_two_mul (ξ r / 2)
  have hpot := (pionMassPotential_eq_two_pow_mul_sin_rpow 2 (ξ r) hu_pos.le).2
  rw [isFirstSubmodelBogomolnyiPm_iff, one_mul, show (2 - 1 : ℕ) = 1 from rfl, pow_one,
    div_self one_ne_zero, Real.sqrt_one, mul_one, hpot, hderiv, hsin_full]
  have hr2 : (2 : ℝ) ^ (2 / 2 : ℝ) = 2 := by norm_num
  have hrp : Real.sin (ξ r / 2) ^ (2 : ℝ) = Real.sin (ξ r / 2) ^ 2 := Real.rpow_two _
  rw [hr2, hrp]
  field_simp [hr.ne', hcos_pos.ne']
  ring

/-- **Counterexample to the `∓` sign in eq. (`\eqref{18'}`) for `s = d`**:
in `d = 2, s = 2, B = 1, γ₀ = 1, γ₂ = 1`, along both the genuine closed-form Skyrmion branch
(`σ = -1`, `ξMinus r = 2 arcsin(exp(-r² / 4))` on `(0, ∞)`) and the `σ = +1` branch
(`ξPlus r = 2 arcsin(exp((r² - 1) / 4) / √2)` on `(1/2, 5/4)`), the true invariant
`firstSubmodelImplicitEq 2 (ξ t) + σ * √(2² · 1 / (2² · 1)) * (t / 2)²` has zero derivative,
whereas subtracting `σ * ... * (t / 2)²` (the printed `∓` sign) yields derivatives `1 ≠ 0`
(for `σ = -1`) and `-1 ≠ 0` (for `σ = 1`) at `r = 1`. -/
theorem erratum_firstSubmodel_implicitEq_sign_counterexample :
    let ξMinus : ℝ → ℝ := fun r ↦ 2 * Real.arcsin (Real.exp (-(r ^ 2 / 4)))
    let ξPlus : ℝ → ℝ := fun r ↦ 2 * Real.arcsin (Real.exp ((r ^ 2 - 1) / 4) / Real.sqrt 2)
    let c := Real.sqrt ((2 : ℝ) ^ (2 : ℕ) * 1 / ((2 : ℝ) ^ 2 * 1))
    DifferentiableOn ℝ ξMinus (Set.Ioi 0) ∧
      (∀ r ∈ Set.Ioi (0 : ℝ), ξMinus r ∈ Set.Ioo 0 Real.pi) ∧
      (∀ r ∈ Set.Ioi (0 : ℝ), IsFirstSubmodelBogomolnyiPm (-1) 2 1 1 1 2 ξMinus r) ∧
      (∀ r ∈ Set.Ioi (0 : ℝ),
        deriv (fun t ↦ firstSubmodelImplicitEq 2 (ξMinus t) + (-1) * c * (t / 2) ^ 2) r = 0) ∧
      deriv (fun t ↦ firstSubmodelImplicitEq 2 (ξMinus t) - (-1) * c * (t / 2) ^ 2) 1 = 1 ∧
      DifferentiableOn ℝ ξPlus (Set.Ioo (1 / 2) (5 / 4)) ∧
      (∀ r ∈ Set.Ioo (1 / 2 : ℝ) (5 / 4), ξPlus r ∈ Set.Ioo 0 Real.pi) ∧
      (∀ r ∈ Set.Ioo (1 / 2 : ℝ) (5 / 4),
        IsFirstSubmodelBogomolnyiPm 1 2 1 1 1 2 ξPlus r) ∧
      (∀ r ∈ Set.Ioo (1 / 2 : ℝ) (5 / 4),
        deriv (fun t ↦ firstSubmodelImplicitEq 2 (ξPlus t) + 1 * c * (t / 2) ^ 2) r = 0) ∧
      deriv (fun t ↦ firstSubmodelImplicitEq 2 (ξPlus t) - 1 * c * (t / 2) ^ 2) 1 = -1 := by
  intro ξMinus ξPlus c
  have hc : c = 1 := by dsimp only [c]; norm_num
  have hdiffM : DifferentiableOn ℝ ξMinus (Set.Ioi 0) := fun r (hr : 0 < r) ↦
    (hasDerivAt_two_mul_arcsin_exp_neg_sq_div_four hr).differentiableAt.differentiableWithinAt
  have hmemM : ∀ r ∈ Set.Ioi (0 : ℝ), ξMinus r ∈ Set.Ioo 0 Real.pi := fun r (hr : 0 < r) ↦ by
    have hpos : 0 < Real.exp (-(r ^ 2 / 4)) := Real.exp_pos _
    have hlt : Real.exp (-(r ^ 2 / 4)) < 1 :=
      Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
    exact ⟨by linarith [Real.arcsin_pos.mpr hpos],
      by linarith [Real.arcsin_lt_pi_div_two.mpr hlt]⟩
  have hbogM : ∀ r ∈ Set.Ioi (0 : ℝ), IsFirstSubmodelBogomolnyiPm (-1) 2 1 1 1 2 ξMinus r :=
    fun r (hr : 0 < r) ↦ by
      have hpos : 0 < Real.exp (-(r ^ 2 / 4)) := Real.exp_pos _
      have hlt : Real.exp (-(r ^ 2 / 4)) < 1 :=
        Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
      have hu_eq : Real.sin (ξMinus r / 2) = Real.exp (-(r ^ 2 / 4)) := by
        rw [show ξMinus r / 2 = Real.arcsin (Real.exp (-(r ^ 2 / 4))) by dsimp [ξMinus]; ring]
        exact Real.sin_arcsin (by linarith) hlt.le
      have hcos_eq : Real.cos (ξMinus r / 2) = Real.sqrt (1 - Real.exp (-(r ^ 2 / 4)) ^ 2) := by
        rw [show ξMinus r / 2 = Real.arcsin (Real.exp (-(r ^ 2 / 4))) by dsimp [ξMinus]; ring]
        exact Real.cos_arcsin _
      have hcos_pos : 0 < Real.cos (ξMinus r / 2) := by
        rw [hcos_eq]
        exact Real.sqrt_pos.mpr (by nlinarith)
      refine bogomolnyi_dimTwo_eq_of_sin_half hr (hu_eq ▸ hpos) hcos_pos ?_
      rw [(hasDerivAt_two_mul_arcsin_exp_neg_sq_div_four hr).deriv, hu_eq, hcos_eq]; ring
  have hrepM_Ioo : ∀ b > (0 : ℝ), ∀ r ∈ Set.Ioo (0 : ℝ) b,
      deriv (fun t ↦ firstSubmodelImplicitEq 2 (ξMinus t) + (-1) * c * (t / 2) ^ 2) r = 0 :=
    fun b hb ↦ by
      simpa only [Nat.cast_ofNat] using
        (firstSubmodelImplicitEq_const_of_bogomolnyiPm (σ := -1) (d := 2) (γ₀ := 1) (γd := 1)
          (a := 0) (b := b) (ξ := ξMinus) (by decide) one_pos one_pos
          (hdiffM.mono Set.Ioo_subset_Ioi_self)
          (fun r hr ↦ hmemM r hr.1) (fun r hr ↦ hbogM r hr.1)).1
  have hrepM : ∀ r ∈ Set.Ioi (0 : ℝ),
      deriv (fun t ↦ firstSubmodelImplicitEq 2 (ξMinus t) + (-1) * c * (t / 2) ^ 2) r = 0 :=
    fun r (hr : 0 < r) ↦ hrepM_Ioo (r + 1) (by linarith) r ⟨hr, by linarith⟩
  have hsqM : HasDerivAt (fun t : ℝ ↦ (-1) * c * (t / 2) ^ 2) (-1 / 2) 1 := by
    refine ((((hasDerivAt_id (1 : ℝ)).div_const 2).pow 2).const_mul ((-1) * c)).congr_deriv ?_
    rw [hc]; norm_num
  have hhasM1 : HasDerivAt (fun t ↦ firstSubmodelImplicitEq 2 (ξMinus t))
      (1 / 2 : ℝ) 1 := by
    have himp0 := (hasDerivAt_firstSubmodelImplicitEq (d := 2) (by decide)
      (hmemM 1 (by norm_num))).comp 1
      (hasDerivAt_two_mul_arcsin_exp_neg_sq_div_four (by norm_num))
    have hsum := himp0.add hsqM
    have hsum_eq :
        deriv (firstSubmodelImplicitEq 2 ∘ ξMinus + fun t : ℝ ↦ (-1) * c * (t / 2) ^ 2) 1 = 0 :=
      hrepM 1 (by norm_num)
    rw [hsum.deriv] at hsum_eq
    exact himp0.congr_deriv (by linarith)
  have hprM1 : deriv (fun t ↦ firstSubmodelImplicitEq 2 (ξMinus t) - (-1) * c * (t / 2) ^ 2) 1 =
      1 :=
    ((hhasM1.sub hsqM).congr_deriv (by ring : (1 / 2 : ℝ) - (-1 / 2) = 1)).deriv
  have hdiffP : DifferentiableOn ℝ ξPlus (Set.Ioo (1 / 2) (5 / 4)) := fun r hr ↦
    (hasDerivAt_two_mul_arcsin_exp_sub_one_div_four hr).differentiableAt.differentiableWithinAt
  have hmemP : ∀ r ∈ Set.Ioo (1 / 2 : ℝ) (5 / 4), ξPlus r ∈ Set.Ioo 0 Real.pi := fun r hr ↦ by
    have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hpos : 0 < Real.exp ((r ^ 2 - 1) / 4) / Real.sqrt 2 := div_pos (Real.exp_pos _) hs2
    have hlt : Real.exp ((r ^ 2 - 1) / 4) / Real.sqrt 2 < 1 :=
      exp_sub_one_div_four_div_sqrt_two_lt_one hr
    exact ⟨by linarith [Real.arcsin_pos.mpr hpos],
      by linarith [Real.arcsin_lt_pi_div_two.mpr hlt]⟩
  have hbogP : ∀ r ∈ Set.Ioo (1 / 2 : ℝ) (5 / 4),
      IsFirstSubmodelBogomolnyiPm 1 2 1 1 1 2 ξPlus r := fun r hr ↦ by
    have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hpos : 0 < Real.exp ((r ^ 2 - 1) / 4) / Real.sqrt 2 := div_pos (Real.exp_pos _) hs2
    have hlt : Real.exp ((r ^ 2 - 1) / 4) / Real.sqrt 2 < 1 :=
      exp_sub_one_div_four_div_sqrt_two_lt_one hr
    have hu_eq : Real.sin (ξPlus r / 2) = Real.exp ((r ^ 2 - 1) / 4) / Real.sqrt 2 := by
      rw [show ξPlus r / 2 = Real.arcsin (Real.exp ((r ^ 2 - 1) / 4) / Real.sqrt 2) by
        dsimp [ξPlus]; ring]
      exact Real.sin_arcsin (by linarith) hlt.le
    have hcos_eq : Real.cos (ξPlus r / 2) =
        Real.sqrt (1 - (Real.exp ((r ^ 2 - 1) / 4) / Real.sqrt 2) ^ 2) := by
      rw [show ξPlus r / 2 = Real.arcsin (Real.exp ((r ^ 2 - 1) / 4) / Real.sqrt 2) by
        dsimp [ξPlus]; ring]
      exact Real.cos_arcsin _
    have hcos_pos : 0 < Real.cos (ξPlus r / 2) := by
      rw [hcos_eq]
      exact Real.sqrt_pos.mpr (by nlinarith)
    refine bogomolnyi_dimTwo_eq_of_sin_half (by linarith [hr.1]) (hu_eq ▸ hpos) hcos_pos ?_
    rw [(hasDerivAt_two_mul_arcsin_exp_sub_one_div_four hr).deriv, hu_eq, hcos_eq]; ring
  have hrepP : ∀ r ∈ Set.Ioo (1 / 2 : ℝ) (5 / 4),
      deriv (fun t ↦ firstSubmodelImplicitEq 2 (ξPlus t) + 1 * c * (t / 2) ^ 2) r = 0 := by
    simpa only [Nat.cast_ofNat] using
      (firstSubmodelImplicitEq_const_of_bogomolnyiPm (σ := 1) (d := 2) (γ₀ := 1) (γd := 1)
        (a := 1 / 2) (b := 5 / 4) (ξ := ξPlus) (by decide) one_pos one_pos
        hdiffP hmemP hbogP).1
  have h1_mem : (1 : ℝ) ∈ Set.Ioo (1 / 2 : ℝ) (5 / 4) := ⟨by norm_num, by norm_num⟩
  have hsqP : HasDerivAt (fun t : ℝ ↦ 1 * c * (t / 2) ^ 2) (1 / 2) 1 := by
    refine ((((hasDerivAt_id (1 : ℝ)).div_const 2).pow 2).const_mul (1 * c)).congr_deriv ?_
    rw [hc]; norm_num
  have hhasP1 : HasDerivAt (fun t ↦ firstSubmodelImplicitEq 2 (ξPlus t))
      (-1 / 2 : ℝ) 1 := by
    have himp0 := (hasDerivAt_firstSubmodelImplicitEq (d := 2) (by decide)
      (hmemP 1 h1_mem)).comp 1 (hasDerivAt_two_mul_arcsin_exp_sub_one_div_four h1_mem)
    have hsum := himp0.add hsqP
    have hsum_eq :
        deriv (firstSubmodelImplicitEq 2 ∘ ξPlus + fun t : ℝ ↦ 1 * c * (t / 2) ^ 2) 1 = 0 :=
      hrepP 1 h1_mem
    rw [hsum.deriv] at hsum_eq
    exact himp0.congr_deriv (by linarith)
  have hprP1 : deriv (fun t ↦ firstSubmodelImplicitEq 2 (ξPlus t) - 1 * c * (t / 2) ^ 2) 1 =
      -1 :=
    ((hhasP1.sub hsqP).congr_deriv (by ring : (-1 / 2 : ℝ) - (1 / 2) = -1)).deriv
  exact ⟨hdiffM, hmemM, hbogM, hrepM, hprM1, hdiffP, hmemP, hbogP, hrepP, hprP1⟩

end FirstSubmodelImplicitEqErratum

/-! ### 5. Self-Duality Equivalence Without Non-Degeneracy Hypothesis -/

section SelfDualityErratum

/-- **Counterexample to the self-duality equivalence without a nonzero eigenvalue assumption**:
in `d = 4` (`k = 2`), the degenerate strain eigenvalues `lam = ![1, 0, 0, 0]` (realized by
`hedgehogStrainEigenvaluesEven 2 ![1, 1] (deriv (fun t ↦ π - t) π) (sin (π - π) / π)`) satisfy
every `2`-subset self-duality equation `∏_{i ∈ S} λᵢ ± ∏_{j ∉ S} λⱼ = 0`, yet
`λ₀² = 1 ≠ 0 = λ₁²`. -/
theorem erratum_selfDuality_missing_nonzero_counterexample :
    let ξ : ℝ → ℝ := fun t ↦ Real.pi - t
    let w : Fin 2 → ℤ := ![1, 1]
    let lam : Fin 4 → ℝ := ![1, 0, 0, 0]
    (∀ i : Fin 4, lam i ^ 2 = hedgehogStrainEigenvaluesEven 2 w (deriv ξ Real.pi)
      (Real.sin (ξ Real.pi) / Real.pi) i) ∧
      (∀ S ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2,
        (∏ i ∈ S, lam i - ∏ j ∈ Finset.univ \ S, lam j = 0) ∧
        (∏ i ∈ S, lam i + ∏ j ∈ Finset.univ \ S, lam j = 0)) ∧
      lam 0 ^ 2 = 1 ∧ lam 1 ^ 2 = 0 ∧ lam 0 ^ 2 ≠ lam 1 ^ 2 := by
  intro ξ w lam
  have hderiv : deriv ξ Real.pi = -1 := by
    have h : HasDerivAt ξ (-1) Real.pi :=
      (((hasDerivAt_const Real.pi Real.pi).sub (hasDerivAt_id Real.pi)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
    exact h.deriv
  have hsin : Real.sin (ξ Real.pi) / Real.pi = 0 := by simp [ξ]
  have heig : ∀ i : Fin 4, lam i ^ 2 = hedgehogStrainEigenvaluesEven 2 w (deriv ξ Real.pi)
      (Real.sin (ξ Real.pi) / Real.pi) i := by
    intro i
    rw [hderiv, hsin]
    fin_cases i <;> simp [lam, hedgehogStrainEigenvaluesEven_apply]
  have hsd : ∀ S ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2,
      (∏ i ∈ S, lam i - ∏ j ∈ Finset.univ \ S, lam j = 0) ∧
      (∏ i ∈ S, lam i + ∏ j ∈ Finset.univ \ S, lam j = 0) := by
    intro S hS
    have hcard : S.card = 2 := (Finset.mem_powersetCard.mp hS).2
    have hcard_c : (Finset.univ \ S : Finset (Fin 4)).card = 2 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ,
        Fintype.card_fin, hcard]
    have hex_S : ∃ i ∈ S, i ≠ 0 := by
      by_contra hnone
      push Not at hnone
      have hsub : S ⊆ ({0} : Finset (Fin 4)) := fun i hi ↦ Finset.mem_singleton.mpr (hnone i hi)
      have hle := Finset.card_le_card hsub
      rw [hcard, Finset.card_singleton] at hle
      omega
    have hex_Sc : ∃ j ∈ Finset.univ \ S, j ≠ 0 := by
      by_contra hnone
      push Not at hnone
      have hsub : Finset.univ \ S ⊆ ({0} : Finset (Fin 4)) :=
        fun j hj ↦ Finset.mem_singleton.mpr (hnone j hj)
      have hle := Finset.card_le_card hsub
      rw [hcard_c, Finset.card_singleton] at hle
      omega
    obtain ⟨i, hiS, hi0⟩ := hex_S
    obtain ⟨j, hjS, hj0⟩ := hex_Sc
    have hpi : lam i = 0 := by fin_cases i <;> simp_all [lam]
    have hpj : lam j = 0 := by fin_cases j <;> simp_all [lam]
    rw [Finset.prod_eq_zero hiS hpi, Finset.prod_eq_zero hjS hpj]
    norm_num
  have hl0 : lam 0 ^ 2 = 1 := by simp [lam]
  have hl1 : lam 1 ^ 2 = 0 := by simp [lam]
  exact ⟨heig, hsd, hl0, hl1, by rw [hl0, hl1]; norm_num⟩

/-- **Counterexample to the self-duality converse with all eigenvalues nonzero (`L277–286`)**:
even when `∀ i, λᵢ ≠ 0` and `∀ i j, λᵢ² = λⱼ²`, a fixed sign branch of eq. (277) can fail
depending on the global sign product `∏ λᵢ` (see `secondSubmodel_selfDual_iff_of_ne_zero`).
In `d = 4` (`k = 2`), `lamPlus = ![1, 1, 1, 1]` satisfies the `-` branch for all `|S| = 2` yet
fails the `+` branch (`2 ≠ 0` at `{0, 1}`), while `lamMinus = ![-1, 1, 1, 1]` satisfies the `+`
branch for all `|S| = 2` yet fails the `-` branch (`-2 ≠ 0` at `{0, 1}`). -/
theorem erratum_selfDuality_nonzero_converse_counterexample :
    let lamPlus : Fin 4 → ℝ := ![1, 1, 1, 1]
    let lamMinus : Fin 4 → ℝ := ![-1, 1, 1, 1]
    (∀ i, lamPlus i ≠ 0) ∧ (∀ i j, lamPlus i ^ 2 = lamPlus j ^ 2) ∧
      (∀ i : Fin 4, lamPlus i ^ 2 = hedgehogStrainEigenvaluesEven 2 ![1, 1] 1 1 i) ∧
      (∀ S ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2,
        ∏ i ∈ S, lamPlus i - ∏ j ∈ Finset.univ \ S, lamPlus j = 0) ∧
      ∏ i ∈ ({0, 1} : Finset (Fin 4)), lamPlus i +
        ∏ j ∈ ({2, 3} : Finset (Fin 4)), lamPlus j = 2 ∧
      ¬ (∀ S ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2,
        ∏ i ∈ S, lamPlus i + ∏ j ∈ Finset.univ \ S, lamPlus j = 0) ∧
      (∀ i, lamMinus i ≠ 0) ∧ (∀ i j, lamMinus i ^ 2 = lamMinus j ^ 2) ∧
      (∀ i : Fin 4, lamMinus i ^ 2 = hedgehogStrainEigenvaluesEven 2 ![1, 1] (-1) 1 i) ∧
      (∀ S ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2,
        ∏ i ∈ S, lamMinus i + ∏ j ∈ Finset.univ \ S, lamMinus j = 0) ∧
      ∏ i ∈ ({0, 1} : Finset (Fin 4)), lamMinus i -
        ∏ j ∈ ({2, 3} : Finset (Fin 4)), lamMinus j = -2 ∧
      ¬ (∀ S ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2,
        ∏ i ∈ S, lamMinus i - ∏ j ∈ Finset.univ \ S, lamMinus j = 0) := by
  intro lamPlus lamMinus
  have hp_ne : ∀ i, lamPlus i ≠ 0 := fun i ↦ by fin_cases i <;> simp [lamPlus]
  have hp_sq1 : ∀ i, lamPlus i ^ 2 = 1 := fun i ↦ by fin_cases i <;> simp [lamPlus]
  have hp_sq : ∀ i j, lamPlus i ^ 2 = lamPlus j ^ 2 := fun i j ↦ by rw [hp_sq1 i, hp_sq1 j]
  have hp_eig : ∀ i : Fin 4,
      lamPlus i ^ 2 = hedgehogStrainEigenvaluesEven 2 ![1, 1] 1 1 i := fun i ↦ by
    fin_cases i <;> simp [lamPlus, hedgehogStrainEigenvaluesEven_apply]
  have hp_minus : ∀ S ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2,
      ∏ i ∈ S, lamPlus i - ∏ j ∈ Finset.univ \ S, lamPlus j = 0 := by
    intro S _
    have h1 : lamPlus = fun _ ↦ (1 : ℝ) := by ext i; fin_cases i <;> simp [lamPlus]
    rw [h1]; simp
  have hp_fail_val : ∏ i ∈ ({0, 1} : Finset (Fin 4)), lamPlus i +
      ∏ j ∈ ({2, 3} : Finset (Fin 4)), lamPlus j = 2 := by
    rw [Finset.prod_pair (by decide), Finset.prod_pair (by decide)]; simp [lamPlus]; norm_num
  have hcomp : (Finset.univ \ ({0, 1} : Finset (Fin 4))) = {2, 3} := by decide
  have hp_fail : ¬ (∀ S ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2,
      ∏ i ∈ S, lamPlus i + ∏ j ∈ Finset.univ \ S, lamPlus j = 0) := fun h ↦ by
    have h01 := h {0, 1} (by decide); rw [hcomp] at h01; linarith
  have hm_ne : ∀ i, lamMinus i ≠ 0 := fun i ↦ by fin_cases i <;> simp [lamMinus]
  have hm_sq1 : ∀ i, lamMinus i ^ 2 = 1 := fun i ↦ by fin_cases i <;> simp [lamMinus]
  have hm_sq : ∀ i j, lamMinus i ^ 2 = lamMinus j ^ 2 := fun i j ↦ by rw [hm_sq1 i, hm_sq1 j]
  have hm_eig : ∀ i : Fin 4,
      lamMinus i ^ 2 = hedgehogStrainEigenvaluesEven 2 ![1, 1] (-1) 1 i := fun i ↦ by
    fin_cases i <;> simp [lamMinus, hedgehogStrainEigenvaluesEven_apply]
  have hm_prod : ∏ i : Fin 4, lamMinus i = -1 := by rw [Fin.prod_univ_four]; simp [lamMinus]
  have hm_plus : ∀ S ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2,
      ∏ i ∈ S, lamMinus i + ∏ j ∈ Finset.univ \ S, lamMinus j = 0 := by
    simpa only [one_mul] using
      (secondSubmodel_selfDual_iff_of_ne_zero 2 (by decide) hm_ne (σ := 1) (one_pow 2)).mpr
        ⟨hm_sq, by rw [hm_prod]; norm_num⟩
  have hm_fail_val : ∏ i ∈ ({0, 1} : Finset (Fin 4)), lamMinus i -
      ∏ j ∈ ({2, 3} : Finset (Fin 4)), lamMinus j = -2 := by
    rw [Finset.prod_pair (by decide), Finset.prod_pair (by decide)]; simp [lamMinus]; norm_num
  have hm_fail : ¬ (∀ S ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2,
      ∏ i ∈ S, lamMinus i - ∏ j ∈ Finset.univ \ S, lamMinus j = 0) := fun h ↦ by
    have h01 := h {0, 1} (by decide); rw [hcomp] at h01; linarith
  exact ⟨hp_ne, hp_sq, hp_eig, hp_minus, hp_fail_val, hp_fail,
    hm_ne, hm_sq, hm_eig, hm_plus, hm_fail_val, hm_fail⟩

end SelfDualityErratum

/-! ### 6. Wrong Binomial Factor `C(2, d / 2)` in the Middle-Degree Sum-of-Squares Identity -/

section MiddleEsymmErratum

/-- **Counterexample to `C(2, d / 2)` in the second-submodel sum-of-squares expansion**:
even summing over the `C(d, d / 2) / 2` unordered complementary pairs, the true decomposition
(via `Matrix.middle_esymm_sum_sq_decomposition`) uses `C(d, d / 2)` rather than `C(2, d / 2)`.
For unit hedgehog eigenvalues `lam₄ = ![1, 1, 1, 1]` (`d = 4`) and `lam₆ = ![1, 1, 1, 1, 1, 1]`
(`d = 6`), the sum of squares vanishes identically, whereas the printed RHS evaluates to
`6 - C(2, 2) = 5 ≠ 0` in `d = 4` and `20 - C(2, 3) = 20 ≠ 0` in `d = 6` (and the printed energy
integrand gives `1 ≠ 6` and `0 ≠ 20`). -/
theorem erratum_middle_esymm_binomial_counterexample :
    let lam4 : Fin 4 → ℝ := ![1, 1, 1, 1]
    let lam6 : Fin 6 → ℝ := ![1, 1, 1, 1, 1, 1]
    (∀ i : Fin 4, lam4 i ^ 2 = hedgehogStrainEigenvaluesEven 2 ![1, 1] 1 1 i) ∧
      (∀ i : Fin 6, lam6 i ^ 2 = hedgehogStrainEigenvaluesEven 3 ![1, 1, 1] 1 1 i) ∧
      (1 / 2 : ℝ) * ∑ S ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2,
          ((∏ i ∈ S, lam4 i) - (∏ j ∈ Finset.univ \ S, lam4 j)) ^ 2 = 0 ∧
      (MvPolynomial.esymm (Fin 4) ℝ 2).eval (fun i ↦ lam4 i ^ 2) -
        (Nat.choose 4 2 : ℝ) * ∏ i : Fin 4, lam4 i = 0 ∧
      (MvPolynomial.esymm (Fin 4) ℝ 2).eval (fun i ↦ lam4 i ^ 2) -
        (Nat.choose 2 2 : ℝ) * ∏ i : Fin 4, lam4 i = 5 ∧
      (0 + (Nat.choose 2 2 : ℝ) * ∏ i : Fin 4, lam4 i ≠
        (MvPolynomial.esymm (Fin 4) ℝ 2).eval (fun i ↦ lam4 i ^ 2)) ∧
      (1 / 2 : ℝ) * ∑ S ∈ (Finset.univ : Finset (Fin 6)).powersetCard 3,
          ((∏ i ∈ S, lam6 i) - (∏ j ∈ Finset.univ \ S, lam6 j)) ^ 2 = 0 ∧
      (MvPolynomial.esymm (Fin 6) ℝ 3).eval (fun i ↦ lam6 i ^ 2) -
        (Nat.choose 6 3 : ℝ) * ∏ i : Fin 6, lam6 i = 0 ∧
      (MvPolynomial.esymm (Fin 6) ℝ 3).eval (fun i ↦ lam6 i ^ 2) -
        (Nat.choose 2 3 : ℝ) * ∏ i : Fin 6, lam6 i = 20 ∧
      (0 + (Nat.choose 2 3 : ℝ) * ∏ i : Fin 6, lam6 i ≠
        (MvPolynomial.esymm (Fin 6) ℝ 3).eval (fun i ↦ lam6 i ^ 2)) := by
  intro lam4 lam6
  have hl4_ones : lam4 = fun _ ↦ (1 : ℝ) := by
    ext i; fin_cases i <;> simp [lam4]
  have hl6_ones : lam6 = fun _ ↦ (1 : ℝ) := by
    ext i; fin_cases i <;> simp [lam6]
  have he4 : ∀ i : Fin 4, lam4 i ^ 2 = hedgehogStrainEigenvaluesEven 2 ![1, 1] 1 1 i := by
    intro i; fin_cases i <;> simp [lam4, hedgehogStrainEigenvaluesEven_apply]
  have he6 : ∀ i : Fin 6, lam6 i ^ 2 = hedgehogStrainEigenvaluesEven 3 ![1, 1, 1] 1 1 i := by
    intro i; fin_cases i <;> simp [lam6, hedgehogStrainEigenvaluesEven_apply]
  have hsos4 : (1 / 2 : ℝ) * ∑ S ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2,
      ((∏ i ∈ S, lam4 i) - (∏ j ∈ Finset.univ \ S, lam4 j)) ^ 2 = 0 := by
    rw [hl4_ones]; simp
  have hsos6 : (1 / 2 : ℝ) * ∑ S ∈ (Finset.univ : Finset (Fin 6)).powersetCard 3,
      ((∏ i ∈ S, lam6 i) - (∏ j ∈ Finset.univ \ S, lam6 j)) ^ 2 = 0 := by
    rw [hl6_ones]; simp
  have hdecomp4 := Matrix.middle_esymm_sum_sq_decomposition 2 lam4
  have hdecomp6 := Matrix.middle_esymm_sum_sq_decomposition 3 lam6
  have hrep4 : (MvPolynomial.esymm (Fin 4) ℝ 2).eval (fun i ↦ lam4 i ^ 2) -
      (Nat.choose 4 2 : ℝ) * ∏ i : Fin 4, lam4 i = 0 := by
    have hsum0 : ∑ S ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2,
        ((∏ i ∈ S, lam4 i) - (∏ j ∈ Finset.univ \ S, lam4 j)) ^ 2 = 0 := by linarith
    rw [hsum0] at hdecomp4
    linarith
  have hrep6 : (MvPolynomial.esymm (Fin 6) ℝ 3).eval (fun i ↦ lam6 i ^ 2) -
      (Nat.choose 6 3 : ℝ) * ∏ i : Fin 6, lam6 i = 0 := by
    have hsum0 : ∑ S ∈ (Finset.univ : Finset (Fin 6)).powersetCard 3,
        ((∏ i ∈ S, lam6 i) - (∏ j ∈ Finset.univ \ S, lam6 j)) ^ 2 = 0 := by linarith
    rw [hsum0] at hdecomp6
    linarith
  have hprod4 : ∏ i : Fin 4, lam4 i = 1 := by rw [hl4_ones]; simp
  have hprod6 : ∏ i : Fin 6, lam6 i = 1 := by rw [hl6_ones]; simp
  have hes4 : (MvPolynomial.esymm (Fin 4) ℝ 2).eval (fun i ↦ lam4 i ^ 2) = 6 := by
    have hc42 : (Nat.choose 4 2 : ℝ) = 6 := by exact_mod_cast (by decide : Nat.choose 4 2 = 6)
    rw [hprod4, hc42] at hrep4; linarith
  have hes6 : (MvPolynomial.esymm (Fin 6) ℝ 3).eval (fun i ↦ lam6 i ^ 2) = 20 := by
    have hc63 : (Nat.choose 6 3 : ℝ) = 20 := by exact_mod_cast (by decide : Nat.choose 6 3 = 20)
    rw [hprod6, hc63] at hrep6; linarith
  have hc22 : (Nat.choose 2 2 : ℝ) = 1 := by exact_mod_cast (by decide : Nat.choose 2 2 = 1)
  have hc23 : (Nat.choose 2 3 : ℝ) = 0 := by exact_mod_cast (by decide : Nat.choose 2 3 = 0)
  have hpr4 : (MvPolynomial.esymm (Fin 4) ℝ 2).eval (fun i ↦ lam4 i ^ 2) -
      (Nat.choose 2 2 : ℝ) * ∏ i : Fin 4, lam4 i = 5 := by
    rw [hes4, hprod4, hc22]; norm_num
  have hpr6 : (MvPolynomial.esymm (Fin 6) ℝ 3).eval (fun i ↦ lam6 i ^ 2) -
      (Nat.choose 2 3 : ℝ) * ∏ i : Fin 6, lam6 i = 20 := by
    rw [hes6, hprod6, hc23]; norm_num
  refine ⟨he4, he6, hsos4, hrep4, hpr4, ?_, hsos6, hrep6, hpr6, ?_⟩
  · rw [hes4, hprod4, hc22]; norm_num
  · rw [hes6, hprod6, hc23]; norm_num

end MiddleEsymmErratum

/-! ### 7. Winding-Number Equality Characterization (`L210`, eq. (208)) -/

section WindingKEqualityErratum

/-- **Counterexample to the `windingK` equality characterization (`L210`, eq. (208))**:
the claim that `{}_d K_n = C^d_n - C^{d-1}_{n-1}` holds only when `n_k = 1` for all `k` fails
both for sign flips (`w = ![-1, -1]` at `d = 4, n = 1`, where `windingK 4 1 w = 3`) and at the
boundary degree `n = d` (`w₂ = ![2, 2]` at `d = 4, n = 4`, where `windingK 4 4 w₂ = 0` for all
`w₂`, even with `w₂ k ^ 2 ≠ 1`). See `windingK_eq_choose_iff` for the exact characterization. -/
theorem erratum_windingK_equality_counterexample :
    let w : Fin (4 / 2) → ℤ := ![-1, -1]
    let w₂ : Fin (4 / 2) → ℤ := ![2, 2]
    (∀ k, w k ≠ 0) ∧ w 0 ≠ 1 ∧ w ≠ ![1, 1] ∧
      windingK 4 1 w = (Nat.choose 4 1 : ℝ) - (Nat.choose 3 0 : ℝ) ∧
      windingK 4 1 w = 3 ∧
      (∀ k, w₂ k ≠ 0) ∧ (∀ k, w₂ k ^ 2 ≠ 1) ∧
      windingK 4 4 w₂ = (Nat.choose 4 4 : ℝ) - (Nat.choose 3 3 : ℝ) ∧
      windingK 4 4 w₂ = 0 := by
  intro w w₂
  have hw_ne : ∀ k, w k ≠ 0 := fun k ↦ by fin_cases k <;> simp [w]
  have hw0 : w 0 ≠ 1 := by simp [w]
  have hw_neq : w ≠ ![1, 1] := fun h ↦ by simpa [w] using congrFun h 0
  have hw_sq : ∀ k, w k ^ 2 = 1 := fun k ↦ by fin_cases k <;> simp [w]
  have hK41 : windingK 4 1 w = 3 := by
    rw [windingK_of_sq_eq_one (by decide : 1 ≤ 4) hw_sq]
    norm_num [Nat.choose]
  have hK41_eq : windingK 4 1 w = (Nat.choose 4 1 : ℝ) - (Nat.choose 3 0 : ℝ) := by
    rw [hK41]; norm_num [Nat.choose]
  have hw2_ne : ∀ k, w₂ k ≠ 0 := fun k ↦ by fin_cases k <;> simp [w₂]
  have hw2_sq : ∀ k, w₂ k ^ 2 ≠ 1 := fun k ↦ by fin_cases k <;> simp [w₂]
  have hK44 : windingK 4 4 w₂ = 0 := windingK_top_eq_zero (by decide : 1 ≤ 4) w₂
  have hK44_eq : windingK 4 4 w₂ = (Nat.choose 4 4 : ℝ) - (Nat.choose 3 3 : ℝ) := by
    rw [hK44]; norm_num [Nat.choose]
  exact ⟨hw_ne, hw0, hw_neq, hK41_eq, hK41, hw2_ne, hw2_sq, hK44_eq, hK44⟩

end WindingKEqualityErratum

/-! ### 8. `s ≠ d` Hypergeometric Termination and Pole Failure (`L330`, eq. (18)) -/

section FirstSubmodelImplicitNeErratum

/-- **Counterexample to hypergeometric termination and unguarded differentiation (`L330`,
eq. (18))**:
(a) at `d = 3, s = 1`, every term of `ordinaryHypergeometricSeries ℝ (-1/2) 1 2` is nonzero, so
the `₂F₁` series does not terminate in odd spatial dimension;
(b) at `d = 4, s = 6`, `(2 + 4 - 6) / 2 = 0` hits a hypergeometric denominator pole
(`∀ n ≥ 1, (ascPochhammer ℝ n).eval 0 = 0`, collapsing `₂F₁(-1, -1; 0; z) = 1`), and
`deriv (firstSubmodelImplicitNe 4 6) (π / 2) = 1` whereas the unguarded derivative formula
evaluates to `1 / 2 ≠ 1`. -/
theorem erratum_firstSubmodel_implicitNe_termination_and_pole_counterexample :
    (∀ n : ℕ, ordinaryHypergeometricSeries ℝ (1 - (3 : ℝ) / 2) (((3 : ℝ) - 1) / 2)
      ((2 + (3 : ℝ) - 1) / 2) n ≠ 0) ∧
    ((2 + (4 : ℝ) - 6) / 2 = 0) ∧
    (∀ n : ℕ, 1 ≤ n → (ascPochhammer ℝ n).eval 0 = 0) ∧
    (∀ z : ℝ, ordinaryHypergeometric (-1 : ℝ) (-1 : ℝ) (0 : ℝ) z = 1) ∧
    deriv (firstSubmodelImplicitNe 4 6) (Real.pi / 2) = 1 ∧
    Real.sin (Real.pi / 2) ^ 3 /
      ((2 : ℝ) ^ (4 : ℝ) * Real.sin (Real.pi / 2 / 2) ^ (6 : ℝ)) = 1 / 2 ∧
    deriv (firstSubmodelImplicitNe 4 6) (Real.pi / 2) ≠
      Real.sin (Real.pi / 2) ^ 3 /
        ((2 : ℝ) ^ (4 : ℝ) * Real.sin (Real.pi / 2 / 2) ^ (6 : ℝ)) := by
  have hnonterm : ∀ n : ℕ, ordinaryHypergeometricSeries ℝ (1 - (3 : ℝ) / 2)
      (((3 : ℝ) - 1) / 2) ((2 + (3 : ℝ) - 1) / 2) n ≠ 0 := by
    simpa using firstSubmodelImplicitNe_series_odd_dim_ne_zero (by decide : Odd 3) 1 (by norm_num)
  have hpoch0 : ∀ n : ℕ, 1 ≤ n → (ascPochhammer ℝ n).eval (0 : ℝ) = 0 := fun n hn ↦
    ascPochhammer_ne_zero_eval_zero ℝ (by omega : n ≠ 0)
  have h2F1_pole : ∀ z : ℝ, ordinaryHypergeometric (-1 : ℝ) (-1 : ℝ) (0 : ℝ) z = 1 := fun z ↦ by
    rw [ordinaryHypergeometric_eq_tsum]; dsimp only
    rw [tsum_eq_single 0] <;> simp (config := { contextual := true })
      [ascPochhammer_ne_zero_eval_zero]
  have hpi4_sin_pos : 0 < Real.sin (Real.pi / 4) := by rw [Real.sin_pi_div_four]; positivity
  have hderiv_pi2 : deriv (firstSubmodelImplicitNe 4 6) (Real.pi / 2) = 1 := by
    have hev : firstSubmodelImplicitNe 4 6 =ᶠ[nhds (Real.pi / 2)]
        fun θ : ℝ ↦ -(1 / 2 : ℝ) * Real.sin (θ / 2) ^ (-2 : ℝ) :=
      Filter.Eventually.of_forall fun θ ↦ by
        rw [firstSubmodelImplicitNe_apply, show (1 - ((4 : ℕ) : ℝ) / 2) = -1 by norm_num,
          show (((4 : ℕ) : ℝ) - 6) / 2 = -1 by norm_num,
          show (2 + ((4 : ℕ) : ℝ) - 6) / 2 = 0 by norm_num,
          show ((4 : ℕ) : ℝ) - 6 = -2 by norm_num, h2F1_pole, mul_one]; ring
    have hs_half : HasDerivAt (fun θ : ℝ ↦ Real.sin (θ / 2))
        (Real.cos (Real.pi / 2 / 2) * (1 / 2)) (Real.pi / 2) := by
      simpa only [Function.comp_def, id_eq, mul_one, one_div] using
        (Real.hasDerivAt_sin (Real.pi / 2 / 2)).comp (Real.pi / 2)
          ((hasDerivAt_id (Real.pi / 2)).div_const 2)
    have hrpow : HasDerivAt (fun u : ℝ ↦ u ^ (-2 : ℝ))
        ((-2 : ℝ) * Real.sin (Real.pi / 2 / 2) ^ (-2 - 1 : ℝ)) (Real.sin (Real.pi / 2 / 2)) :=
      Real.hasDerivAt_rpow_const (Or.inl (by
        rw [show Real.pi / 2 / 2 = Real.pi / 4 by ring]; exact hpi4_sin_pos.ne'))
    have hcomp : HasDerivAt (fun θ : ℝ ↦ -(1 / 2 : ℝ) * Real.sin (θ / 2) ^ (-2 : ℝ))
        1 (Real.pi / 2) := by
      refine ((hrpow.comp (Real.pi / 2) hs_half).const_mul (-(1 / 2 : ℝ))).congr_deriv ?_
      rw [show Real.pi / 2 / 2 = Real.pi / 4 by ring, Real.cos_pi_div_four,
        ← Real.sin_pi_div_four]
      have hrp : Real.sin (Real.pi / 4) ^ (-2 - 1 : ℝ) * Real.sin (Real.pi / 4) = 2 := by
        have hsq : Real.sin (Real.pi / 4) ^ 2 = 1 / 2 := by
          rw [Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
        rw [show (-2 - 1 : ℝ) = -3 by norm_num, ← Real.rpow_add_one hpi4_sin_pos.ne',
          show (-3 + 1 : ℝ) = -2 by norm_num, Real.rpow_neg hpi4_sin_pos.le,
          show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, hsq]; norm_num
      rw [show -(1 / 2 : ℝ) * ((-2 : ℝ) * Real.sin (Real.pi / 4) ^ (-2 - 1 : ℝ) *
          (Real.sin (Real.pi / 4) * (1 / 2))) =
          (1 / 2 : ℝ) * (Real.sin (Real.pi / 4) ^ (-2 - 1 : ℝ) * Real.sin (Real.pi / 4)) by ring,
        hrp]; norm_num
    exact (hcomp.congr_of_eventuallyEq hev).deriv
  have hformula : Real.sin (Real.pi / 2) ^ 3 /
      ((2 : ℝ) ^ (4 : ℝ) * Real.sin (Real.pi / 2 / 2) ^ (6 : ℝ)) = 1 / 2 := by
    have h24 : (2 : ℝ) ^ (4 : ℝ) = 16 := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
    have hs6 : Real.sin (Real.pi / 2 / 2) ^ (6 : ℝ) = 1 / 8 := by
      rw [show Real.pi / 2 / 2 = Real.pi / 4 by ring, Real.sin_pi_div_four,
        show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_pow,
        show Real.sqrt 2 ^ 6 = (Real.sqrt 2 ^ 2) ^ 3 by ring, Real.sq_sqrt (by norm_num)]; norm_num
    rw [Real.sin_pi_div_two, h24, hs6]; norm_num
  refine ⟨hnonterm, by norm_num, hpoch0, h2F1_pole, hderiv_pi2, hformula, ?_⟩
  rw [hderiv_pi2, hformula]; norm_num

end FirstSubmodelImplicitNeErratum

/-! ### 9. False Arbitrary-`R` Asymptotic Bound for `s > d` (`L369–371`) -/

section FirstSubmodelArbitraryRErratum

open Filter MeasureTheory
open scoped Topology

private noncomputable def firstSubmodelCriticalF (u : ℝ) : ℝ :=
  (Real.cos u / Real.sin u ^ 2 - Real.log (Real.tan (u / 2))) / (2 * Real.sqrt 2)

private lemma firstSubmodelCriticalF_pi_div_two : firstSubmodelCriticalF (Real.pi / 2) = 0 := by
  simp only [firstSubmodelCriticalF, Real.cos_pi_div_two, zero_div,
    show Real.pi / 2 / 2 = Real.pi / 4 by ring, Real.tan_pi_div_four, Real.log_one, sub_zero]

private lemma hasDerivAt_firstSubmodelCriticalF {u : ℝ} (hu : u ∈ Set.Ioc 0 (Real.pi / 2)) :
    HasDerivAt firstSubmodelCriticalF (-1 / (Real.sqrt 2 * Real.sin u ^ 3)) u := by
  have hsin := Real.sin_pos_of_pos_of_lt_pi hu.1 (hu.2.trans_lt (by linarith [Real.pi_pos]))
  have hs2 := Real.sin_pos_of_pos_of_lt_pi (by linarith [hu.1] : 0 < u / 2)
    (by linarith [hu.2, Real.pi_pos])
  have hc2 : 0 < Real.cos (u / 2) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [hu.1, Real.pi_pos], by linarith [hu.2, Real.pi_pos]⟩
  have hsin2 : HasDerivAt (fun x : ℝ ↦ Real.sin x ^ 2) (2 * Real.sin u * Real.cos u) u :=
    ((Real.hasDerivAt_sin u).pow 2).congr_deriv (by ring)
  have htan : HasDerivAt (fun x : ℝ ↦ Real.tan (x / 2)) (1 / (2 * Real.cos (u / 2) ^ 2)) u := by
    have h := (Real.hasDerivAt_tan hc2.ne').comp u ((hasDerivAt_id u).div_const 2)
    exact h.congr_deriv (by ring)
  have hlog : HasDerivAt (fun x : ℝ ↦ Real.log (Real.tan (x / 2))) (1 / Real.sin u) u := by
    have htp : 0 < Real.tan (u / 2) := by rw [Real.tan_eq_sin_div_cos]; exact div_pos hs2 hc2
    refine ((Real.hasDerivAt_log htp.ne').comp u htan).congr_deriv ?_
    have h2 : Real.sin u = 2 * Real.sin (u / 2) * Real.cos (u / 2) := by
      simpa only [show 2 * (u / 2) = u by ring] using Real.sin_two_mul (u / 2)
    rw [Real.tan_eq_sin_div_cos, h2]; field_simp [hs2.ne', hc2.ne']
  have hnum : (-Real.sin u * Real.sin u ^ 2 - Real.cos u * (2 * Real.sin u * Real.cos u)) /
      (Real.sin u ^ 2) ^ 2 - 1 / Real.sin u = -2 / Real.sin u ^ 3 := by
    field_simp [hsin.ne']; linear_combination -2 * Real.sin_sq_add_cos_sq u
  refine (((Real.hasDerivAt_cos u).div hsin2 (pow_ne_zero 2 hsin.ne')).sub hlog |>.div_const
    (2 * Real.sqrt 2)).congr_deriv ?_
  rw [hnum]; field_simp [hsin.ne', (Real.sqrt_pos.mpr (by norm_num) : 0 < Real.sqrt 2).ne']

private lemma strictAntiOn_firstSubmodelCriticalF :
    StrictAntiOn firstSubmodelCriticalF (Set.Ioc 0 (Real.pi / 2)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 (Real.pi / 2))
    (fun _ hu ↦ (hasDerivAt_firstSubmodelCriticalF hu).continuousAt.continuousWithinAt)
    fun u hu ↦ ?_
  rw [interior_Ioc] at hu; rw [(hasDerivAt_firstSubmodelCriticalF ⟨hu.1, hu.2.le⟩).deriv]
  have hsin := Real.sin_pos_of_pos_of_lt_pi hu.1 (hu.2.trans (by linarith [Real.pi_pos]))
  exact div_neg_of_neg_of_pos (by norm_num)
    (mul_pos (Real.sqrt_pos.mpr (by norm_num)) (pow_pos hsin 3))

private lemma tendsto_firstSubmodelCriticalF_nhdsGT_zero :
    Tendsto firstSubmodelCriticalF (𝓝[>] 0) atTop := by
  have htan0 : Tendsto (fun u : ℝ ↦ Real.tan (u / 2)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : ContinuousAt (fun u : ℝ ↦ Real.tan (u / 2)) 0 :=
        ContinuousAt.comp (g := Real.tan) (f := fun u : ℝ ↦ u / 2)
          (Real.hasDerivAt_tan (by simp : Real.cos ((0 : ℝ) / 2) ≠ 0)).continuousAt
          ((continuous_id (X := ℝ)).div_const 2).continuousAt
      simpa only [zero_div, Real.tan_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < Real.pi / 2)] with u hu
      rw [Real.tan_eq_sin_div_cos]
      exact div_pos
        (Real.sin_pos_of_pos_of_lt_pi (by linarith [hu.1]) (by linarith [hu.2, Real.pi_pos]))
        (Real.cos_pos_of_mem_Ioo ⟨by linarith [hu.1, Real.pi_pos], by linarith [hu.2, Real.pi_pos]⟩)
  have hlog_top : Tendsto (fun u : ℝ ↦ -Real.log (Real.tan (u / 2)) / (2 * Real.sqrt 2))
      (𝓝[>] 0) atTop := by
    simpa only [Function.comp_def, div_eq_inv_mul] using
      (tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp htan0)).const_mul_atTop
        (inv_pos.mpr (by positivity : 0 < 2 * Real.sqrt 2))
  refine tendsto_atTop_mono' (𝓝[>] 0) ?_ hlog_top
  filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < Real.pi / 2)] with u hu
  have hterm : 0 ≤ Real.cos u / Real.sin u ^ 2 := div_nonneg
    (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hu.1, Real.pi_pos], hu.2.le⟩) (sq_nonneg _)
  dsimp only [firstSubmodelCriticalF]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity : 0 ≤ 2 * Real.sqrt 2)

private lemma exists_firstSubmodelCriticalU {r : ℝ} (hr : 0 ≤ r) :
    ∃ v ∈ Set.Ioc 0 (Real.pi / 2), firstSubmodelCriticalF v = r := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · exact ⟨Real.pi / 2, ⟨by positivity, le_rfl⟩, firstSubmodelCriticalF_pi_div_two⟩
  · obtain ⟨δ, hδ_gt, hδ_mem⟩ :=
      ((tendsto_firstSubmodelCriticalF_nhdsGT_zero.eventually (eventually_gt_atTop r)).and
        (Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < Real.pi / 2))).exists
    have hsub : Set.Icc δ (Real.pi / 2) ⊆ Set.Ioc 0 (Real.pi / 2) := fun _ hv ↦
      ⟨hδ_mem.1.trans_le hv.1, hv.2⟩
    obtain ⟨v, hv_mem, hv_eq⟩ := intermediate_value_Icc' hδ_mem.2.le
      (fun _ hv ↦ (hasDerivAt_firstSubmodelCriticalF (hsub hv)).continuousAt.continuousWithinAt)
      ⟨by rw [firstSubmodelCriticalF_pi_div_two]; exact hr, hδ_gt.le⟩
    exact ⟨v, hsub hv_mem, hv_eq⟩

private noncomputable def firstSubmodelCriticalU (r : ℝ) : ℝ :=
  if hr : 0 ≤ r then Classical.choose (exists_firstSubmodelCriticalU hr) else Real.pi / 2

private lemma firstSubmodelCriticalU_spec {r : ℝ} (hr : 0 ≤ r) :
    firstSubmodelCriticalU r ∈ Set.Ioc 0 (Real.pi / 2) ∧
      firstSubmodelCriticalF (firstSubmodelCriticalU r) = r := by
  simp only [firstSubmodelCriticalU, hr, ↓reduceDIte]
  exact Classical.choose_spec (exists_firstSubmodelCriticalU hr)

private lemma firstSubmodelCriticalU_zero : firstSubmodelCriticalU 0 = Real.pi / 2 :=
  strictAntiOn_firstSubmodelCriticalF.injOn (firstSubmodelCriticalU_spec le_rfl).1
    ⟨by positivity, le_rfl⟩
    (by rw [(firstSubmodelCriticalU_spec le_rfl).2, firstSubmodelCriticalF_pi_div_two])

private lemma firstSubmodelCriticalU_mem_Ioo {r : ℝ} (hr : 0 < r) :
    firstSubmodelCriticalU r ∈ Set.Ioo 0 (Real.pi / 2) := by
  have h := firstSubmodelCriticalU_spec hr.le
  refine ⟨h.1.1, lt_of_le_of_ne h.1.2 fun heq ↦ ?_⟩
  rw [heq, firstSubmodelCriticalF_pi_div_two] at h; linarith

private lemma strictAntiOn_firstSubmodelCriticalU :
    StrictAntiOn firstSubmodelCriticalU (Set.Ici 0) := by
  intro r₁ hr₁ r₂ hr₂ h12; by_contra hle; push Not at hle
  have hF := strictAntiOn_firstSubmodelCriticalF.antitoneOn
    (firstSubmodelCriticalU_spec hr₁).1 (firstSubmodelCriticalU_spec hr₂).1 hle
  rw [(firstSubmodelCriticalU_spec hr₁).2, (firstSubmodelCriticalU_spec hr₂).2] at hF; linarith

private lemma firstSubmodelCriticalU_F {v : ℝ} (hv : v ∈ Set.Ioc 0 (Real.pi / 2)) :
    firstSubmodelCriticalU (firstSubmodelCriticalF v) = v := by
  have hFnn : 0 ≤ firstSubmodelCriticalF v := by
    rw [← firstSubmodelCriticalF_pi_div_two]
    exact strictAntiOn_firstSubmodelCriticalF.antitoneOn hv ⟨by positivity, le_rfl⟩ hv.2
  exact strictAntiOn_firstSubmodelCriticalF.injOn (firstSubmodelCriticalU_spec hFnn).1 hv
    (firstSubmodelCriticalU_spec hFnn).2

private lemma neg_neg_fun (f : ℝ → ℝ) : (-fun x : ℝ ↦ -f x) = f := funext fun _ ↦ neg_neg _

private lemma continuousWithinAt_firstSubmodelCriticalU_zero :
    ContinuousWithinAt firstSubmodelCriticalU (Set.Ici 0) 0 := by
  have hmono : StrictMonoOn (fun r ↦ -firstSubmodelCriticalU r) (Set.Ici 0) := fun _ ha _ hb h ↦
    neg_lt_neg (strictAntiOn_firstSubmodelCriticalU ha hb h)
  have himg : Set.Ico (-(Real.pi / 2)) 0 ⊆ (fun r ↦ -firstSubmodelCriticalU r) '' Set.Ici 0 :=
    fun y hy ↦
      have hv : -y ∈ Set.Ioc 0 (Real.pi / 2) := ⟨neg_pos.mpr hy.2, neg_le.mp hy.1⟩
      ⟨firstSubmodelCriticalF (-y), firstSubmodelCriticalF_pi_div_two ▸
        strictAntiOn_firstSubmodelCriticalF.antitoneOn hv ⟨by positivity, le_rfl⟩ hv.2,
        by dsimp only; rw [firstSubmodelCriticalU_F hv, neg_neg]⟩
  have hnhds :
      (fun r ↦ -firstSubmodelCriticalU r) '' Set.Ici 0 ∈ 𝓝[≥] (-firstSubmodelCriticalU 0) := by
    rw [firstSubmodelCriticalU_zero]
    exact mem_of_superset (Ico_mem_nhdsGE (neg_lt_zero.mpr (by positivity))) himg
  have hneg :=
    (hmono.continuousWithinAt_right_of_image_mem_nhdsWithin self_mem_nhdsWithin hnhds).neg
  rwa [neg_neg_fun] at hneg

private lemma continuousAt_firstSubmodelCriticalU {r : ℝ} (hr : 0 < r) :
    ContinuousAt firstSubmodelCriticalU r := by
  have hmono : StrictMonoOn (fun t ↦ -firstSubmodelCriticalU t) (Set.Ioi 0) := fun _ ha _ hb h ↦
    neg_lt_neg (strictAntiOn_firstSubmodelCriticalU ha.le hb.le h)
  have himg : Set.Ioo (-(Real.pi / 2)) 0 ⊆ (fun t ↦ -firstSubmodelCriticalU t) '' Set.Ioi 0 :=
    fun y hy ↦
      have hv : -y ∈ Set.Ioo 0 (Real.pi / 2) := ⟨neg_pos.mpr hy.2, neg_lt.mp hy.1⟩
      ⟨firstSubmodelCriticalF (-y), firstSubmodelCriticalF_pi_div_two ▸
        strictAntiOn_firstSubmodelCriticalF ⟨hv.1, hv.2.le⟩ ⟨by positivity, le_rfl⟩ hv.2,
        by dsimp only; rw [firstSubmodelCriticalU_F ⟨hv.1, hv.2.le⟩, neg_neg]⟩
  have hu := firstSubmodelCriticalU_mem_Ioo hr
  have hnhds : (fun t ↦ -firstSubmodelCriticalU t) '' Set.Ioi 0 ∈ 𝓝 (-firstSubmodelCriticalU r) :=
    mem_of_superset (isOpen_Ioo.mem_nhds ⟨neg_lt_neg hu.2, neg_lt_zero.mpr hu.1⟩) himg
  have hneg := (hmono.continuousAt_of_image_mem_nhds (Ioi_mem_nhds hr) hnhds).neg
  rwa [neg_neg_fun] at hneg

private lemma hasDerivAt_firstSubmodelCriticalU {r : ℝ} (hr : 0 < r) :
    HasDerivAt firstSubmodelCriticalU
      (-(Real.sqrt 2 * Real.sin (firstSubmodelCriticalU r) ^ 3)) r := by
  have hu := firstSubmodelCriticalU_mem_Ioo hr
  have hsin := Real.sin_pos_of_pos_of_lt_pi hu.1 (hu.2.trans (by linarith [Real.pi_pos]))
  have hf'_ne : (-1 / (Real.sqrt 2 * Real.sin (firstSubmodelCriticalU r) ^ 3) : ℝ) ≠ 0 :=
    div_ne_zero (by norm_num) (mul_pos (Real.sqrt_pos.mpr (by norm_num)) (pow_pos hsin 3)).ne'
  have hinv := (hasDerivAt_firstSubmodelCriticalF ⟨hu.1, hu.2.le⟩).of_local_left_inverse
    (continuousAt_firstSubmodelCriticalU hr) hf'_ne
    (Eventually.mono (Ioi_mem_nhds hr) fun _ ht ↦ (firstSubmodelCriticalU_spec (le_of_lt ht)).2)
  exact hinv.congr_deriv (by rw [neg_div, inv_neg, one_div, inv_inv])

private lemma tendsto_firstSubmodelCriticalU_atTop :
    Tendsto firstSubmodelCriticalU atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  let v : ℝ := min (ε / 2) (Real.pi / 4)
  have hv_mem : v ∈ Set.Ioc 0 (Real.pi / 2) :=
    ⟨lt_min (by linarith) (by positivity), (min_le_right _ _).trans (by linarith [Real.pi_pos])⟩
  refine ⟨firstSubmodelCriticalF v, fun r hr ↦ ?_⟩
  have hr0 : 0 ≤ r := (firstSubmodelCriticalF_pi_div_two ▸
    strictAntiOn_firstSubmodelCriticalF hv_mem ⟨by positivity, le_rfl⟩
      (lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.pi_pos]))).le.trans hr
  have hu_le : firstSubmodelCriticalU r ≤ v := by
    by_contra hlt; push Not at hlt
    have hF := strictAntiOn_firstSubmodelCriticalF hv_mem (firstSubmodelCriticalU_spec hr0).1 hlt
    rw [(firstSubmodelCriticalU_spec hr0).2] at hF; linarith
  rw [Real.dist_eq, sub_zero, abs_of_pos (firstSubmodelCriticalU_spec hr0).1.1]
  exact lt_of_le_of_lt (hu_le.trans (min_le_left _ _)) (by linarith)

private lemma firstSubmodelCriticalF_half_lt_two : firstSubmodelCriticalF (1 / 2) < 2 := by
  have hsin_gt : (23 / 48 : ℝ) < Real.sin (1 / 2) := by
    linarith [Real.sin_gt_sub_cube (by norm_num : (0 : ℝ) < 1 / 2)]
  have hsin_sq : (23 / 48 : ℝ) ^ 2 < Real.sin (1 / 2) ^ 2 :=
    pow_lt_pow_left₀ hsin_gt (by norm_num) (by norm_num)
  have hcos_pos : 0 < Real.cos (1 / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
  have hcos_lt : Real.cos (1 / 2) < 9 / 10 := by nlinarith [Real.sin_sq_add_cos_sq (1 / 2)]
  have hquot_lt : Real.cos (1 / 2) / Real.sin (1 / 2) ^ 2 < 10368 / 2645 := by
    rw [div_lt_iff₀ (pow_pos (by linarith) 2)]; nlinarith
  have hneg_log_lt : -Real.log (Real.tan (1 / 4)) < 2 * 0.6931471808 := by
    have hlt := Real.log_lt_log (by norm_num)
      (Real.lt_tan (by norm_num : (0 : ℝ) < 1 / 4) (by linarith [Real.pi_gt_three]))
    rw [one_div, Real.log_inv, Real.log_four_eq] at hlt; linarith [Real.log_two_lt_d9]
  have hs2 : (5.31 : ℝ) < 4 * Real.sqrt 2 := by
    nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  dsimp only [firstSubmodelCriticalF]
  rw [div_lt_iff₀ (by positivity : 0 < 2 * Real.sqrt 2), show (1 / 2 / 2 : ℝ) = 1 / 4 by norm_num]
  linarith [show 2 * (2 * Real.sqrt 2) = 4 * Real.sqrt 2 by ring]

private lemma one_lt_two_sqrt_two_mul_F_sin_sq {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1 / 2) :
    1 < 2 * Real.sqrt 2 * firstSubmodelCriticalF u * Real.sin u ^ 2 := by
  let t : ℝ := u / 2
  have ht_pos : 0 < t := by dsimp [t]; linarith
  have hsin_pos := Real.sin_pos_of_pos_of_lt_pi ht_pos (by dsimp [t]; linarith [Real.pi_gt_three])
  have hsin_le : Real.sin t ≤ 1 / 4 := (Real.sin_le ht_pos.le).trans (by dsimp [t]; linarith)
  have hcos_pos : 0 < Real.cos t :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by dsimp [t]; linarith [Real.pi_gt_three]⟩
  have hcos_sq : (15 / 16 : ℝ) ≤ Real.cos t ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq t, pow_le_pow_left₀ hsin_pos.le hsin_le 2]
  have hlog_gt : 1 < Real.log (1 / Real.tan t) := by
    have hcos_gt : (3 / 4 : ℝ) < Real.cos t := by nlinarith
    have hinv : (3 : ℝ) < 1 / Real.tan t := by
      rw [Real.tan_eq_sin_div_cos, one_div_div]; exact (lt_div_iff₀ hsin_pos).mpr (by nlinarith)
    exact (Real.lt_log_iff_exp_lt (by linarith)).mpr (Real.exp_one_lt_three.trans hinv)
  have hu_sin : Real.sin u = 2 * Real.sin t * Real.cos t := by
    simpa only [t, show 2 * (u / 2) = u by ring] using Real.sin_two_mul (u / 2)
  have hu_cos : Real.cos u = 1 - 2 * Real.sin t ^ 2 := by
    have h := Real.cos_two_mul t; rw [show 2 * t = u by dsimp [t]; ring] at h
    linarith [Real.sin_sq_add_cos_sq t]
  have hsinu_ne : Real.sin u ≠ 0 := by
    rw [hu_sin]; exact mul_ne_zero (mul_ne_zero two_ne_zero hsin_pos.ne') hcos_pos.ne'
  have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hid : 2 * Real.sqrt 2 * firstSubmodelCriticalF u * Real.sin u ^ 2 - 1 =
      2 * Real.sin t ^ 2 * (2 * Real.cos t ^ 2 * Real.log (1 / Real.tan t) - 1) := by
    dsimp only [firstSubmodelCriticalF]
    have h2 : 2 * Real.sqrt 2 * ((Real.cos u / Real.sin u ^ 2 - Real.log (Real.tan t)) /
        (2 * Real.sqrt 2)) * Real.sin u ^ 2 =
        Real.cos u - Real.sin u ^ 2 * Real.log (Real.tan t) := by field_simp [hs2_ne, hsinu_ne]
    rw [show u / 2 = t from rfl, h2, hu_cos, hu_sin, show Real.log (Real.tan t) =
      -Real.log (1 / Real.tan t) by rw [one_div, Real.log_inv, neg_neg]]; ring
  have hbracket : 0 < 2 * Real.cos t ^ 2 * Real.log (1 / Real.tan t) - 1 := by nlinarith
  linarith [mul_pos (mul_pos two_pos (sq_pos_of_pos hsin_pos)) hbracket]

private lemma firstSubmodelCriticalU_lt_half {r : ℝ} (hr : 2 ≤ r) :
    firstSubmodelCriticalU r < 1 / 2 := by
  have hr_pos : 0 < r := by linarith
  have hu_mem := firstSubmodelCriticalU_mem_Ioo hr_pos
  by_contra hle; push Not at hle
  have hF := strictAntiOn_firstSubmodelCriticalF.antitoneOn
    ⟨by norm_num, by linarith [Real.pi_gt_three]⟩ ⟨hu_mem.1, hu_mem.2.le⟩ hle
  rw [(firstSubmodelCriticalU_spec hr_pos.le).2] at hF
  linarith [firstSubmodelCriticalF_half_lt_two]

private lemma firstSubmodelCriticalProfile_bogomolnyi {r : ℝ} (hr : 0 < r) :
    let ξ : ℝ → ℝ := fun t ↦ 2 * firstSubmodelCriticalU t
    ξ r ∈ Set.Ioo 0 Real.pi ∧
      HasDerivAt ξ (-(2 * Real.sqrt 2 * Real.sin (firstSubmodelCriticalU r) ^ 3)) r ∧
      IsFirstSubmodelBogomolnyiPm (-1) 1 1 1 1 3 ξ r := by
  intro ξ
  have hu_mem := firstSubmodelCriticalU_mem_Ioo hr
  have hsin := Real.sin_pos_of_pos_of_lt_pi hu_mem.1 (hu_mem.2.trans (by linarith [Real.pi_pos]))
  have hξ_deriv : HasDerivAt ξ (-(2 * Real.sqrt 2 * Real.sin (firstSubmodelCriticalU r) ^ 3)) r :=
    ((hasDerivAt_firstSubmodelCriticalU hr).const_mul 2).congr_deriv (by ring)
  have hbog : IsFirstSubmodelBogomolnyiPm (-1) 1 1 1 1 3 ξ r := by
    have hpot := (pionMassPotential_eq_two_pow_mul_sin_rpow 3 (ξ r)
      (by dsimp only [ξ]; ring_nf; exact hsin.le)).2
    rw [isFirstSubmodelBogomolnyiPm_iff, one_mul, show (1 - 1 : ℕ) = 0 from rfl, pow_zero,
      one_mul, div_self one_ne_zero, Real.sqrt_one, mul_one, hpot, hξ_deriv.deriv,
      show ξ r / 2 = firstSubmodelCriticalU r by dsimp [ξ]; ring,
      show (2 : ℝ) ^ (3 / 2 : ℝ) = 2 * Real.sqrt 2 by
        rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num), Real.rpow_one,
          ← Real.sqrt_eq_rpow],
      show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
  exact ⟨⟨by dsimp [ξ]; linarith [hu_mem.1], by dsimp [ξ]; linarith [hu_mem.2]⟩, hξ_deriv, hbog⟩

private lemma firstSubmodelCriticalProfile_pointwise_gt {r : ℝ} (hr : 2 ≤ r) :
    let ξ : ℝ → ℝ := fun t ↦ 2 * firstSubmodelCriticalU t
    firstSubmodelAsymptoticProfile 1 1 1 3 r < ξ r ∧
      firstSubmodelAsymptoticEnergyDensity 1 1 1 3 r <
        firstSubmodelGeneralEnergyDensity 1 1 1 1 (pionMassPotential 3) ξ r := by
  intro ξ
  have hr_pos : 0 < r := by linarith
  have hu_mem := firstSubmodelCriticalU_mem_Ioo hr_pos
  have hsin := Real.sin_pos_of_pos_of_lt_pi hu_mem.1 (hu_mem.2.trans (by linarith [Real.pi_pos]))
  have hprod_gt : 1 < 2 * Real.sqrt 2 * r * Real.sin (firstSubmodelCriticalU r) ^ 2 := by
    have h := one_lt_two_sqrt_two_mul_F_sin_sq hu_mem.1 (firstSubmodelCriticalU_lt_half hr).le
    rwa [(firstSubmodelCriticalU_spec hr_pos.le).2] at h
  have hcube : 1 < 16 * Real.sqrt 2 * r ^ 3 * Real.sin (firstSubmodelCriticalU r) ^ 6 := by
    have hc : 1 < (2 * Real.sqrt 2 * r * Real.sin (firstSubmodelCriticalU r) ^ 2) ^ 3 := by
      simpa only [one_pow] using pow_lt_pow_left₀ hprod_gt zero_le_one (by norm_num)
    refine hc.trans_eq ?_
    have hsq2 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, Real.sq_sqrt (by norm_num)]
    calc (2 * Real.sqrt 2 * r * Real.sin (firstSubmodelCriticalU r) ^ 2) ^ 3
        = 8 * Real.sqrt 2 ^ 3 * r ^ 3 * Real.sin (firstSubmodelCriticalU r) ^ 6 := by ring
      _ = 16 * Real.sqrt 2 * r ^ 3 * Real.sin (firstSubmodelCriticalU r) ^ 6 := by
          rw [hsq2]; ring
  have hε_asymp : firstSubmodelAsymptoticEnergyDensity 1 1 1 3 r = Real.sqrt 2 / (2 * r ^ 3) := by
    rw [firstSubmodelAsymptoticEnergyDensity_eq (d := 1) (by norm_num) hr_pos.le]
    simp only [Nat.cast_one, div_self one_ne_zero, Real.sqrt_one, mul_one]
    rw [show (2 : ℝ) ^ (3 / 2 : ℝ) = 2 * Real.sqrt 2 by
        rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num),
          Real.rpow_one, ← Real.sqrt_eq_rpow],
      show (3 - 1 : ℝ) = 2 by norm_num, show (2 * 3 / 2 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, Real.rpow_neg hr_pos.le, Real.rpow_natCast,
      show 2 * Real.sqrt 2 / 2 = Real.sqrt 2 by ring,
      show Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 by rw [pow_succ, Real.sq_sqrt (by norm_num)]]
    ring
  have hε_gen : firstSubmodelGeneralEnergyDensity 1 1 1 1 (pionMassPotential 3) ξ r =
      16 * Real.sin (firstSubmodelCriticalU r) ^ 6 := by
    rw [firstSubmodelGeneralEnergyDensity_pionMassPotential,
      (firstSubmodelPm_energyDensity_equipartition (σ := -1) (by norm_num) zero_le_one one_pos
        (firstSubmodelCriticalProfile_bogomolnyi hr_pos).2.2).2,
      (pionMassPotential_eq_two_pow_mul_sin_rpow 3 (ξ r)
        (by dsimp only [ξ]; ring_nf; exact hsin.le)).1,
      show ξ r / 2 = firstSubmodelCriticalU r by dsimp [ξ]; ring,
      show (2 * 3 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num; ring
  have hε_lt : firstSubmodelAsymptoticEnergyDensity 1 1 1 3 r <
      firstSubmodelGeneralEnergyDensity 1 1 1 1 (pionMassPotential 3) ξ r := by
    rw [hε_asymp, hε_gen, div_lt_iff₀ (by positivity : 0 < 2 * r ^ 3)]
    have hmul := mul_lt_mul_of_pos_right hcube (by positivity : 0 < Real.sqrt 2)
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    linarith [show 16 * Real.sqrt 2 * r ^ 3 * Real.sin (firstSubmodelCriticalU r) ^ 6 *
        Real.sqrt 2 = 16 * Real.sin (firstSubmodelCriticalU r) ^ 6 * (2 * r ^ 3) by
      calc _ = 16 * (Real.sqrt 2 * Real.sqrt 2) * r ^ 3 *
          Real.sin (firstSubmodelCriticalU r) ^ 6 := by ring
        _ = _ := by rw [hsq2]; ring]
  have hprof_lt : firstSubmodelAsymptoticProfile 1 1 1 3 r < ξ r := by
    have hprof_nn : 0 ≤ firstSubmodelAsymptoticProfile 1 1 1 3 r := by
      rw [firstSubmodelAsymptoticProfile_apply]
      exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hr_pos.le _)
    have h2 : firstSubmodelAsymptoticEnergyDensity 1 1 1 3 r =
        (1 / 4 : ℝ) * firstSubmodelAsymptoticProfile 1 1 1 3 r ^ 6 := by
      rw [firstSubmodelAsymptoticEnergyDensity_apply]; norm_num
    have h6 : firstSubmodelAsymptoticProfile 1 1 1 3 r ^ 6 <
        (2 * Real.sin (firstSubmodelCriticalU r)) ^ 6 := by
      linarith [show (1 / 4 : ℝ) * (2 * Real.sin (firstSubmodelCriticalU r)) ^ 6 =
        16 * Real.sin (firstSubmodelCriticalU r) ^ 6 by ring]
    exact ((pow_lt_pow_iff_left₀ hprof_nn (mul_nonneg zero_le_two hsin.le)
      (by norm_num)).mp h6).trans (mul_lt_mul_of_pos_left (Real.sin_lt hu_mem.1) two_pos)
  exact ⟨hprof_lt, hε_lt⟩

private lemma integrableOn_firstSubmodelCriticalProfile :
    IntegrableOn (fun r : ℝ ↦ r ^ (1 - 1) * firstSubmodelGeneralEnergyDensity 1 1 1 1
      (pionMassPotential 3) (fun t ↦ 2 * firstSubmodelCriticalU t) r) (Set.Ioi 0) volume := by
  let ξ : ℝ → ℝ := fun t ↦ 2 * firstSubmodelCriticalU t
  have hξ_cont : ContinuousOn ξ (Set.Ici 0) := fun r hr ↦ by
    rcases eq_or_lt_of_le (hr : 0 ≤ r) with rfl | hr_pos
    · exact continuousWithinAt_const.mul continuousWithinAt_firstSubmodelCriticalU_zero
    · exact ((hasDerivAt_firstSubmodelCriticalU hr_pos).const_mul 2
        |>.differentiableAt.continuousAt).continuousWithinAt
  have hξ_diff : DifferentiableOn ℝ ξ (Set.Ici 2) := fun r hr ↦
    ((hasDerivAt_firstSubmodelCriticalU (by have : 2 ≤ r := hr; linarith)).const_mul 2
      |>.differentiableAt.differentiableWithinAt)
  have hξ_range : ∀ r ∈ Set.Ici (2 : ℝ), ξ r ∈ Set.Ioc 0 (Real.pi / 2) := fun r hr ↦
    ⟨by dsimp [ξ]; linarith [(firstSubmodelCriticalU_mem_Ioo (by have : 2 ≤ r := hr; linarith)).1],
      by dsimp [ξ]; linarith [firstSubmodelCriticalU_lt_half hr, Real.pi_gt_three]⟩
  simpa only [firstSubmodelGeneralEnergyDensity_pionMassPotential] using
    integrableOn_firstSubmodelEnergyDensity_Ioi_of_gt (d := 1) (s := 3) (γ₀ := 1)
      (γd := 1) (R := 2) le_rfl (by norm_num) one_pos one_pos (by norm_num)
      hξ_cont hξ_diff hξ_range fun _ hr ↦ (firstSubmodelCriticalProfile_bogomolnyi hr).2.2

/-- **Counterexample to the arbitrary-`R` asymptotic upper bound (`L369–371`)**:
for `d = 1, s = 3, γ₀ = 1, γ₁ = 1, B = 1`, there exists an explicit global finite-energy unit-charge
Bogomolnyi Skyrmion `ξ` on `[0, ∞)` (`ξ 0 = π`, `ξ(r) → 0`, strictly decreasing) that strictly
exceeds `firstSubmodelAsymptoticProfile 1 1 1 3` and
`firstSubmodelAsymptoticEnergyDensity 1 1 1 3` for all `r ≥ 2`, and whose tail energy strictly
exceeds the asymptotic tail energy on `(R, ∞)` for EVERY `R ≥ 2`. -/
theorem erratum_firstSubmodel_arbitrary_R_energy_bound_counterexample :
    ∃ ξ : ℝ → ℝ,
      ξ 0 = Real.pi ∧ ContinuousWithinAt ξ (Set.Ici 0) 0 ∧ StrictAntiOn ξ (Set.Ici 0) ∧
      Tendsto ξ atTop (𝓝 0) ∧
      (∀ r > (0 : ℝ), ξ r ∈ Set.Ioo 0 Real.pi ∧ DifferentiableAt ℝ ξ r ∧
        IsFirstSubmodelBogomolnyiPm (-1) 1 1 1 1 3 ξ r) ∧
      (∀ r ≥ (2 : ℝ),
        firstSubmodelAsymptoticProfile 1 1 1 3 r < ξ r ∧
        firstSubmodelAsymptoticEnergyDensity 1 1 1 3 r <
          firstSubmodelGeneralEnergyDensity 1 1 1 1 (pionMassPotential 3) ξ r) ∧
      IntegrableOn (fun r : ℝ ↦ r ^ (1 - 1) *
        firstSubmodelGeneralEnergyDensity 1 1 1 1 (pionMassPotential 3) ξ r) (Set.Ioi 0) volume ∧
      (∀ R ≥ (2 : ℝ),
        IntegrableOn (fun r : ℝ ↦ r ^ (1 - 1) *
          firstSubmodelAsymptoticEnergyDensity 1 1 1 3 r) (Set.Ioi R) volume ∧
        IntegrableOn (fun r : ℝ ↦ r ^ (1 - 1) *
          firstSubmodelGeneralEnergyDensity 1 1 1 1 (pionMassPotential 3) ξ r) (Set.Ioi R) volume ∧
        (∫ r in Set.Ioi R, r ^ (1 - 1) * firstSubmodelAsymptoticEnergyDensity 1 1 1 3 r) <
          ∫ r in Set.Ioi R,
            r ^ (1 - 1) * firstSubmodelGeneralEnergyDensity 1 1 1 1 (pionMassPotential 3) ξ r) := by
  let ξ : ℝ → ℝ := fun r ↦ 2 * firstSubmodelCriticalU r
  refine ⟨ξ, by dsimp [ξ]; rw [firstSubmodelCriticalU_zero]; ring,
    continuousWithinAt_const.mul continuousWithinAt_firstSubmodelCriticalU_zero,
    fun r₁ hr₁ r₂ hr₂ h12 ↦ mul_lt_mul_of_pos_left
      (strictAntiOn_firstSubmodelCriticalU hr₁ hr₂ h12) two_pos,
    by simpa only [mul_zero] using tendsto_firstSubmodelCriticalU_atTop.const_mul 2,
    fun r hr ↦ let ⟨hm, hd, hb⟩ := firstSubmodelCriticalProfile_bogomolnyi hr
      ⟨hm, hd.differentiableAt, hb⟩,
    fun _ hr ↦ firstSubmodelCriticalProfile_pointwise_gt hr,
    integrableOn_firstSubmodelCriticalProfile, fun R hR ↦ ?_⟩
  let f : ℝ → ℝ := fun r ↦ r ^ (1 - 1) * firstSubmodelAsymptoticEnergyDensity 1 1 1 3 r
  let g : ℝ → ℝ := fun r ↦
    r ^ (1 - 1) * firstSubmodelGeneralEnergyDensity 1 1 1 1 (pionMassPotential 3) ξ r
  have hf_int : IntegrableOn f (Set.Ioi R) volume :=
    (integrableOn_firstSubmodelAsymptoticEnergyDensity (d := 1) (γ₀ := 1) (γd := 1) (s := 3)
      le_rfl (by norm_num) (by linarith)).mono_set Set.Ioi_subset_Ici_self
  have hg_int : IntegrableOn g (Set.Ioi R) volume :=
    integrableOn_firstSubmodelCriticalProfile.mono_set (Set.Ioi_subset_Ioi (by linarith))
  have hdiff_pos : ∀ r ∈ Set.Ioi R, 0 < g r - f r := fun r hr ↦ by
    have hr2 : 2 ≤ r := by have : R < r := hr; linarith
    dsimp only [f, g]; simp only [Nat.sub_self, pow_zero, one_mul]
    linarith [(firstSubmodelCriticalProfile_pointwise_gt hr2).2]
  have hint_pos : 0 < ∫ r in Set.Ioi R, (g r - f r) := by
    refine (setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr ↦ (hdiff_pos r hr).le)
      (hg_int.sub hf_int)).mpr ?_
    have hinter : Function.support (fun r ↦ g r - f r) ∩ Set.Ioi R = Set.Ioi R :=
      Set.ext fun r ↦ ⟨fun h ↦ h.2, fun hr ↦ ⟨(hdiff_pos r hr).ne', hr⟩⟩
    rw [hinter, Real.volume_Ioi]; exact ENNReal.zero_lt_top
  rw [integral_sub hg_int hf_int] at hint_pos
  exact ⟨hf_int, hg_int, sub_pos.mp hint_pos⟩

end FirstSubmodelArbitraryRErratum

end Papers.arxiv_2108_08694
