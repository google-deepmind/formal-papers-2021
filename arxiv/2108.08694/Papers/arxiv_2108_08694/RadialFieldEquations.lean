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

public import PaperLib.Analysis.Matrix.CauchyBinetMinors
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Data.Matrix.Basic
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Papers.arxiv_2108_08694.FirstSubmodelSolutions
public import Papers.arxiv_2108_08694.HedgehogAnsatz
public import Papers.arxiv_2108_08694.HedgehogWindingAndLagrangian
public import Papers.arxiv_2108_08694.SkyrmeModel

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.RingTheory.MvPolynomial.Symmetric.Eval
import TauCeti.RingTheory.MvPolynomial.Symmetric.Sum

/-!
# Radial Euler–Lagrange Field Equations (Appendices B.1 and B.2)

Formalization of Appendices B.1 and B.2 (lines 542–603) of Fadhilla–Gunara–Atmaja
(`arXiv:2108.08694v3`) under standard Lean axioms:

- **Appendix B.1**: Sphere-constraint projection identity `sphereConstraint_projection_identity`,
  radial potential projection identity, repaired radial field equation `firstSubmodelRadialEL`
  (restoring the `(d - 1)!` factor in line 563 (`\eqref{FielEqSubmodFirst}`)), equivalence with the
  simplified ODE (line 567) and first-integral identity (line 571) for arbitrary
  `ContDiff ℝ 2 ξ`, conservation law to line 575, and verification on
  `IsFirstSubmodelBogomolnyiPm`.
- **Appendix B.2**: Cofactor contractions `skyrmeCofactorH_hedgehogEven_zero_zero` and
  `sum_diag_skyrmeCofactorH_hedgehogEven` (line 589), repaired radial Euler–Lagrange equation
  `secondSubmodelRadialEL` (restoring `(N - 1)! * N!` in line 593 (`\eqref{FielEqSubmodScnd}`)),
  exact reduction along `2 * arctan ((r₀ / r) ^ α)` to
  `-(N!)^2 * cos(ξ r) * (sin(ξ r) / r)^(2 * N) * (α^2 K_{N-1} - K_N)` and rational-power forms
  correcting line 601, and exact solution at `α = √(K_N / K_{N-1})`.
-/

public section

namespace Papers.arxiv_2108_08694

open Finset Set
open scoped ContDiff Matrix Topology

/-! ### 1. Appendix B.1: Sphere-Constraint Projection and First Submodel Field Equations -/

section AppendixB1

private lemma differentiableAt_finset_prod {ι E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (s : Finset ι) (f : ι → E → ℝ) (x : E)
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) :
    DifferentiableAt ℝ (fun y ↦ ∏ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [differentiableAt_const]
  | @insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma differentiableAt_skyrmeJacobian_entry {d : ℕ}
    {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (d + 1))}
    (hC2 : ContDiff ℝ 2 φ) (x : EuclideanSpace ℝ (Fin d)) (b : Fin (d + 1)) (i : Fin d) :
    DifferentiableAt ℝ (fun y ↦ skyrmeJacobian φ y b i) x := by
  have hvi := (((hC2.fderiv_right (by norm_num)).differentiable one_ne_zero) x).clm_apply
    (differentiableAt_const (EuclideanSpace.single i 1))
  rw [show (fun y ↦ skyrmeJacobian φ y b i) = fun y ↦ (EuclideanSpace.proj b :
      EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ) (fderiv ℝ φ y (EuclideanSpace.single i 1)) by
    ext y; rw [skyrmeJacobian_apply]; rfl]
  exact (EuclideanSpace.proj b : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ).differentiableAt.comp
    x hvi

private lemma fderiv_skyrmeJacobian_entry {d : ℕ}
    {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (d + 1))}
    (hC2 : ContDiff ℝ 2 φ) (x v : EuclideanSpace ℝ (Fin d)) (b : Fin (d + 1)) (i : Fin d) :
    fderiv ℝ (fun y ↦ skyrmeJacobian φ y b i) x v =
      fderiv ℝ (fun y ↦ fderiv ℝ φ y (EuclideanSpace.single i 1)) x v b := by
  have hvi := (((hC2.fderiv_right (by norm_num)).differentiable one_ne_zero) x).clm_apply
    (differentiableAt_const (EuclideanSpace.single i 1))
  let pb : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ := EuclideanSpace.proj b
  have hcomp : HasFDerivAt (fun y ↦ skyrmeJacobian φ y b i)
      (pb.comp (fderiv ℝ (fun y ↦ fderiv ℝ φ y (EuclideanSpace.single i 1)) x)) x := by
    convert pb.hasFDerivAt.comp x hvi.hasFDerivAt using 1
    ext y; rw [Function.comp_apply, skyrmeJacobian_apply]; rfl
  rw [hcomp.fderiv]; rfl

private lemma differentiableAt_rightCauchyGreen_skyrmeJacobian {d : ℕ}
    {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (d + 1))}
    (hC2 : ContDiff ℝ 2 φ) (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    DifferentiableAt ℝ (fun y ↦ Matrix.rightCauchyGreen (skyrmeJacobian φ y) i j) x := by
  simp_rw [Matrix.rightCauchyGreen_apply]
  exact DifferentiableAt.fun_sum fun a _ ↦
    (differentiableAt_skyrmeJacobian_entry hC2 x a i).mul
      (differentiableAt_skyrmeJacobian_entry hC2 x a j)

/-- Any `ContDiff ℝ 2` sphere-valued map makes `skyrmeCofactorH n d (Jᵀ J)` differentiable at
every point `x`. -/
theorem differentiableAt_skyrmeCofactorH {d : ℕ} (n : ℕ)
    {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (d + 1))}
    (hC2 : ContDiff ℝ 2 φ) (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    DifferentiableAt ℝ
      (fun y ↦ skyrmeCofactorH n d (Matrix.rightCauchyGreen (skyrmeJacobian φ y)) i j) x := by
  simp_rw [skyrmeCofactorH_def]
  refine DifferentiableAt.fun_sum fun σ _ ↦ DifferentiableAt.fun_sum fun τ _ ↦ ?_
  split_ifs
  · exact (differentiableAt_const _).mul (differentiableAt_finset_prod _ _ x fun m _ ↦
      differentiableAt_rightCauchyGreen_skyrmeJacobian hC2 x (σ m) (τ m))
  · exact differentiableAt_const 0

/-- **Sphere-constraint Euler–Lagrange projection identity**
(line 547 (`\eqref{dynEq1}`) → line 559): multiplying `(δ^{cb} - φ^c φ^b)` into
`α * ∑_j ∂_j (∑_i φ^b_i H_i^j) - β * dV_b` yields
`α * (∑_j ∂_j (∑_i φ^c_i H_i^j) + φ^c ∑_{i, j} H_i^j D_{ij}) - β * (dV_c - φ^c ∑_b φ^b dV_b)`. -/
theorem sphereConstraint_projection_identity {d : ℕ}
    {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (d + 1))}
    (hsphere : ∀ y, ‖φ y‖ ^ 2 = 1) (hC2 : ContDiff ℝ 2 φ)
    (H : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hH : ∀ i j, DifferentiableAt ℝ (fun y ↦ H y i j) x)
    (dV : Fin (d + 1) → ℝ) (α β : ℝ) (c : Fin (d + 1)) :
    ∑ b : Fin (d + 1), ((if c = b then (1 : ℝ) else 0) - φ x c * φ x b) *
        (α * ∑ j : Fin d,
          fderiv ℝ (fun y ↦ ∑ i : Fin d, skyrmeJacobian φ y b i * H y i j) x
            (EuclideanSpace.single j 1) - β * dV b) =
      α * (∑ j : Fin d,
          fderiv ℝ (fun y ↦ ∑ i : Fin d, skyrmeJacobian φ y c i * H y i j) x
            (EuclideanSpace.single j 1) +
        φ x c * ∑ j : Fin d, ∑ i : Fin d,
          H x i j * Matrix.rightCauchyGreen (skyrmeJacobian φ x) i j) -
      β * (dV c - φ x c * ∑ b : Fin (d + 1), φ x b * dV b) := by
  have hdiff_φ : Differentiable ℝ φ := hC2.differentiable (by decide)
  let F : Fin (d + 1) → ℝ := fun b ↦
    α * ∑ j : Fin d,
      fderiv ℝ (fun y ↦ ∑ i : Fin d, skyrmeJacobian φ y b i * H y i j) x
        (EuclideanSpace.single j 1) - β * dV b
  have hproj : (∑ b : Fin (d + 1), ((if c = b then (1 : ℝ) else 0) - φ x c * φ x b) * F b) =
      F c - φ x c * ∑ b : Fin (d + 1), φ x b * F b := by
    simp_rw [sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ↓reduceIte, mul_assoc, ← Finset.mul_sum]
  have hdiv_sum : ∀ b : Fin (d + 1), ∀ j : Fin d,
      fderiv ℝ (fun y ↦ ∑ i : Fin d, skyrmeJacobian φ y b i * H y i j) x
        (EuclideanSpace.single j 1) =
        ∑ i : Fin d, (fderiv ℝ (fun y ↦ fderiv ℝ φ y (EuclideanSpace.single i 1)) x
          (EuclideanSpace.single j 1) b * H x i j +
          skyrmeJacobian φ x b i * fderiv ℝ (fun y ↦ H y i j) x (EuclideanSpace.single j 1)) := by
    intro b j
    have hsum_fd : HasFDerivAt (fun y ↦ ∑ i : Fin d, skyrmeJacobian φ y b i * H y i j)
        (∑ i : Fin d, fderiv ℝ (fun y ↦ skyrmeJacobian φ y b i * H y i j) x) x :=
      HasFDerivAt.fun_sum fun i _ ↦
        ((differentiableAt_skyrmeJacobian_entry hC2 x b i).mul (hH i j)).hasFDerivAt
    rw [hsum_fd.fderiv, sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hmul : HasFDerivAt (fun y ↦ skyrmeJacobian φ y b i * H y i j)
        (skyrmeJacobian φ x b i • fderiv ℝ (fun y ↦ H y i j) x +
          H x i j • fderiv ℝ (fun y ↦ skyrmeJacobian φ y b i) x) x :=
      (differentiableAt_skyrmeJacobian_entry hC2 x b i).hasFDerivAt.mul (hH i j).hasFDerivAt
    rw [hmul.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, fderiv_skyrmeJacobian_entry hC2]; ring
  have hinner_div : (∑ b : Fin (d + 1), φ x b * ∑ j : Fin d,
      fderiv ℝ (fun y ↦ ∑ i : Fin d, skyrmeJacobian φ y b i * H y i j) x
        (EuclideanSpace.single j 1)) =
      -(∑ j : Fin d, ∑ i : Fin d,
        H x i j * Matrix.rightCauchyGreen (skyrmeJacobian φ x) i j) := by
    simp_rw [hdiv_sum, Finset.mul_sum]; rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hexp : (∑ b : Fin (d + 1), φ x b *
        (fderiv ℝ (fun y ↦ fderiv ℝ φ y (EuclideanSpace.single i 1)) x
          (EuclideanSpace.single j 1) b * H x i j +
        skyrmeJacobian φ x b i * fderiv ℝ (fun y ↦ H y i j) x (EuclideanSpace.single j 1))) =
        (∑ b : Fin (d + 1), φ x b * fderiv ℝ (fun y ↦ fderiv ℝ φ y (EuclideanSpace.single i 1)) x
          (EuclideanSpace.single j 1) b) * H x i j +
        (∑ b : Fin (d + 1), φ x b * fderiv ℝ φ x (EuclideanSpace.single i 1) b) *
          fderiv ℝ (fun y ↦ H y i j) x (EuclideanSpace.single j 1) := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul, skyrmeJacobian_apply]
    rw [hexp, skyrmeField_inner_secondDeriv_eq_neg_strain hsphere hC2 x i j,
      skyrmeField_inner_deriv_eq_zero hsphere (hdiff_φ x) i, zero_mul, add_zero]; ring
  have hsum_F : (∑ b : Fin (d + 1), φ x b * F b) =
      α * -(∑ j : Fin d, ∑ i : Fin d,
        H x i j * Matrix.rightCauchyGreen (skyrmeJacobian φ x) i j) -
      β * ∑ b : Fin (d + 1), φ x b * dV b := by
    rw [← hinner_div]
    simp_rw [F, mul_sub, Finset.sum_sub_distrib, mul_left_comm (φ x _), ← Finset.mul_sum]
  change ∑ b : Fin (d + 1), ((if c = b then (1 : ℝ) else 0) - φ x c * φ x b) * F b = _
  rw [hproj, hsum_F]; dsimp only [F]; ring

/-- Cofactor-tensor specialization of `sphereConstraint_projection_identity` for `H(n, d)`
(line 547 (`\eqref{dynEq1}`) → line 559 at `n = d` and line 581 → line 585 (`\eqref{dynEq2}`) at
`n = d / 2`). -/
theorem sphereConstraint_projection_cofactorH {d : ℕ} (n : ℕ)
    {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (d + 1))}
    (hsphere : ∀ y, ‖φ y‖ ^ 2 = 1) (hC2 : ContDiff ℝ 2 φ)
    (x : EuclideanSpace ℝ (Fin d)) (dV : Fin (d + 1) → ℝ) (α β : ℝ) (c : Fin (d + 1)) :
    ∑ b : Fin (d + 1), ((if c = b then (1 : ℝ) else 0) - φ x c * φ x b) *
        (α * ∑ j : Fin d,
          fderiv ℝ (fun y ↦ ∑ i : Fin d, skyrmeJacobian φ y b i *
            skyrmeCofactorH n d (Matrix.rightCauchyGreen (skyrmeJacobian φ y)) i j) x
            (EuclideanSpace.single j 1) - β * dV b) =
      α * (∑ j : Fin d,
          fderiv ℝ (fun y ↦ ∑ i : Fin d, skyrmeJacobian φ y c i *
            skyrmeCofactorH n d (Matrix.rightCauchyGreen (skyrmeJacobian φ y)) i j) x
            (EuclideanSpace.single j 1) +
        φ x c * ∑ j : Fin d, ∑ i : Fin d,
          skyrmeCofactorH n d (Matrix.rightCauchyGreen (skyrmeJacobian φ x)) i j *
            Matrix.rightCauchyGreen (skyrmeJacobian φ x) i j) -
      β * (dV c - φ x c * ∑ b : Fin (d + 1), φ x b * dV b) :=
  sphereConstraint_projection_identity hsphere hC2
    (fun y i j ↦ skyrmeCofactorH n d (Matrix.rightCauchyGreen (skyrmeJacobian φ y)) i j)
    (differentiableAt_skyrmeCofactorH n hC2 x) dV α β c

/-- Directional derivative of a potential `y ↦ W (y 0)` depending only on `φ^0`. -/
theorem radialPotential_fderiv_apply {d : ℕ} (W : ℝ → ℝ)
    {ψ : EuclideanSpace ℝ (Fin (d + 1))} (hW : DifferentiableAt ℝ W (ψ 0)) (b : Fin (d + 1)) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin (d + 1)) ↦ W (y 0)) ψ (EuclideanSpace.single b 1) =
      if b = 0 then deriv W (ψ 0) else 0 := by
  let p0 : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hcomp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (d + 1)) ↦ W (p0 y))
      ((deriv W (ψ 0)) • p0) ψ := by
    convert hW.hasDerivAt.comp_hasFDerivAt ψ p0.hasFDerivAt; rfl
  rw [show (fun y : EuclideanSpace ℝ (Fin (d + 1)) ↦ W (y 0)) = fun y ↦ W (p0 y) from rfl,
    hcomp.fderiv, smul_apply, smul_eq_mul]
  change deriv W (ψ 0) * EuclideanSpace.single b 1 0 = _
  by_cases hb : b = 0
  · subst hb; simp
  · simp [hb, Ne.symm hb]

/-- Radial potential projection sum (prose line 561):
`∑ b, ψ b * ∂_b (y ↦ W (y 0)) = ψ 0 * deriv W (ψ 0)`. -/
theorem radialPotential_projection_sum {d : ℕ} (W : ℝ → ℝ)
    {ψ : EuclideanSpace ℝ (Fin (d + 1))} (hW : DifferentiableAt ℝ W (ψ 0)) :
    ∑ b : Fin (d + 1), ψ b * fderiv ℝ (fun y : EuclideanSpace ℝ (Fin (d + 1)) ↦ W (y 0)) ψ
        (EuclideanSpace.single b 1) = ψ 0 * deriv W (ψ 0) := by
  simp_rw [radialPotential_fderiv_apply W hW, mul_ite, mul_zero, Finset.sum_ite_eq']; simp

/-- Projected radial potential components along `φ^0 = cos ξ` with `V θ = W (cos θ)`. -/
theorem radialPotential_projected_components {d : ℕ} (W V : ℝ → ℝ)
    (hVW : ∀ θ, V θ = W (Real.cos θ)) {ξ : ℝ} (hsin : Real.sin ξ ≠ 0)
    (hW : DifferentiableAt ℝ W (Real.cos ξ)) {ψ : EuclideanSpace ℝ (Fin (d + 1))}
    (hψ0 : ψ 0 = Real.cos ξ) :
    (∑ b : Fin (d + 1), ψ b * fderiv ℝ (fun y : EuclideanSpace ℝ (Fin (d + 1)) ↦ W (y 0)) ψ
        (EuclideanSpace.single b 1) = -deriv V ξ * (Real.cos ξ / Real.sin ξ)) ∧
    (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin (d + 1)) ↦ W (y 0)) ψ (EuclideanSpace.single 0 1) -
        ψ 0 * ∑ b : Fin (d + 1), ψ b * fderiv ℝ (fun y : EuclideanSpace ℝ (Fin (d + 1)) ↦ W (y 0))
          ψ (EuclideanSpace.single b 1) = -Real.sin ξ * deriv V ξ) ∧
    (∀ a : Fin d, fderiv ℝ (fun y : EuclideanSpace ℝ (Fin (d + 1)) ↦ W (y 0)) ψ
          (EuclideanSpace.single a.succ 1) -
        ψ a.succ * ∑ b : Fin (d + 1), ψ b *
          fderiv ℝ (fun y : EuclideanSpace ℝ (Fin (d + 1)) ↦ W (y 0)) ψ
            (EuclideanSpace.single b 1) = ψ a.succ * (Real.cos ξ / Real.sin ξ) * deriv V ξ) := by
  have hW' : DifferentiableAt ℝ W (ψ 0) := hψ0 ▸ hW
  have hderiv_V : deriv V ξ = deriv W (Real.cos ξ) * (-Real.sin ξ) := by
    rw [show V = fun t ↦ W (Real.cos t) from funext hVW]
    exact (hW.hasDerivAt.comp ξ (Real.hasDerivAt_cos ξ)).deriv
  have hW_val : deriv W (Real.cos ξ) = -deriv V ξ / Real.sin ξ := by
    rw [hderiv_V]; field_simp [hsin]
  have hsum : (∑ b : Fin (d + 1), ψ b * fderiv ℝ (fun y : EuclideanSpace ℝ (Fin (d + 1)) ↦
      W (y 0)) ψ (EuclideanSpace.single b 1)) = -deriv V ξ * (Real.cos ξ / Real.sin ξ) := by
    rw [radialPotential_projection_sum W hW', hψ0, hW_val]; ring
  refine ⟨hsum, ?_, fun a ↦ ?_⟩
  · rw [radialPotential_fderiv_apply W hW' 0, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
      hsum, hψ0, hW_val]
    field_simp [hsin]; linear_combination deriv V ξ * Real.sin_sq_add_cos_sq ξ
  · rw [radialPotential_fderiv_apply W hW' a.succ,
      ite_eq_right_iff.mpr (fun h ↦ (Fin.succ_ne_zero a h).elim), hsum]; ring

/-- Repaired radial Euler–Lagrange expression for the first BPS Skyrme submodel (line 563
(`\eqref{FielEqSubmodFirst}`) with the omitted `(d - 1)!` factor restored on the divergence
term). -/
noncomputable def firstSubmodelRadialEL (d : ℕ) (B γ₀ γd : ℝ) (V : ℝ → ℝ)
    (ξ : ℝ → ℝ) (r : ℝ) : ℝ :=
  (2 * γd / (Nat.factorial (d - 1) : ℝ)) *
    (-(1 / r ^ (d - 1)) * deriv (fun t : ℝ ↦
        t ^ (d - 1) * Real.sin (ξ t) * deriv ξ t *
          ((Nat.factorial (d - 1) : ℝ) * B ^ 2 * (Real.sin (ξ t) / t) ^ (2 * (d - 1)))) r +
      (Nat.factorial d : ℝ) * Real.cos (ξ r) * B ^ 2 * (Real.sin (ξ r) / r) ^ (2 * (d - 1)) *
        deriv ξ r ^ 2) +
    γ₀ * deriv V (ξ r) * Real.sin (ξ r)

/-- Definitional equation for `firstSubmodelRadialEL`. -/
theorem firstSubmodelRadialEL_def (d : ℕ) (B γ₀ γd : ℝ) (V : ℝ → ℝ) (ξ : ℝ → ℝ) (r : ℝ) :
    firstSubmodelRadialEL d B γ₀ γd V ξ r =
      (2 * γd / (Nat.factorial (d - 1) : ℝ)) *
        (-(1 / r ^ (d - 1)) * deriv (fun t : ℝ ↦
            t ^ (d - 1) * Real.sin (ξ t) * deriv ξ t *
              ((Nat.factorial (d - 1) : ℝ) * B ^ 2 * (Real.sin (ξ t) / t) ^ (2 * (d - 1)))) r +
          (Nat.factorial d : ℝ) * Real.cos (ξ r) * B ^ 2 *
            (Real.sin (ξ r) / r) ^ (2 * (d - 1)) * deriv ξ r ^ 2) +
        γ₀ * deriv V (ξ r) * Real.sin (ξ r) := by rfl

/-- Evaluation formula for `firstSubmodelRadialEL`. -/
@[simp]
theorem firstSubmodelRadialEL_apply (d : ℕ) (B γ₀ γd : ℝ) (V : ℝ → ℝ) (ξ : ℝ → ℝ) (r : ℝ) :
    firstSubmodelRadialEL d B γ₀ γd V ξ r =
      (2 * γd / (Nat.factorial (d - 1) : ℝ)) *
        (-(1 / r ^ (d - 1)) * deriv (fun t : ℝ ↦
            t ^ (d - 1) * Real.sin (ξ t) * deriv ξ t *
              ((Nat.factorial (d - 1) : ℝ) * B ^ 2 * (Real.sin (ξ t) / t) ^ (2 * (d - 1)))) r +
          (Nat.factorial d : ℝ) * Real.cos (ξ r) * B ^ 2 *
            (Real.sin (ξ r) / r) ^ (2 * (d - 1)) * deriv ξ r ^ 2) +
        γ₀ * deriv V (ξ r) * Real.sin (ξ r) := by rfl

private lemma differentiable_deriv_of_contDiff {ξ : ℝ → ℝ} (hC2 : ContDiff ℝ 2 ξ) :
    Differentiable ℝ (deriv ξ) := fun x ↦ by
  rw [show deriv ξ = fun y : ℝ ↦ fderiv ℝ ξ y 1 from funext fun _ ↦ fderiv_apply_one_eq_deriv.symm]
  exact (((hC2.fderiv_right (by norm_num)).differentiable one_ne_zero) x).clm_apply
    (differentiableAt_const 1)

private lemma differentiableAt_firstSubmodelMomentum (d : ℕ) (B : ℝ) {ξ : ℝ → ℝ}
    (hC2 : ContDiff ℝ 2 ξ) {r : ℝ} (hr : r ≠ 0) :
    DifferentiableAt ℝ (fun t ↦ B * (Real.sin (ξ t) / t) ^ (d - 1) * deriv ξ t) r :=
  ((((Real.differentiableAt_sin).comp r ((hC2.differentiable (by decide)) r)).div
    differentiableAt_id hr).pow (d - 1) |>.const_mul B).mul
    (differentiable_deriv_of_contDiff hC2 r)

/-- Exact cancellation reducing the repaired radial Euler–Lagrange expression
(line 563 (`\eqref{FielEqSubmodFirst}`)) to
`-2 * γ_d * (sin^d ξ / r^{d-1}) * B * d/dr(B (sin ξ / r)^{d-1} ξ') + γ₀ V'(ξ) sin ξ`
for any `ContDiff ℝ 2 ξ` and `r ≠ 0` (`1 ≤ d`). -/
theorem firstSubmodelRadialEL_eq {d : ℕ} (hd : 1 ≤ d) (B γ₀ γd : ℝ) (V : ℝ → ℝ)
    {ξ : ℝ → ℝ} (hC2 : ContDiff ℝ 2 ξ) {r : ℝ} (hr : r ≠ 0) :
    firstSubmodelRadialEL d B γ₀ γd V ξ r =
      -2 * γd * (Real.sin (ξ r) ^ d / r ^ (d - 1)) * B *
        deriv (fun t ↦ B * (Real.sin (ξ t) / t) ^ (d - 1) * deriv ξ t) r +
        γ₀ * deriv V (ξ r) * Real.sin (ξ r) := by
  have hdiff_ξ : Differentiable ℝ ξ := hC2.differentiable (by decide)
  have hdiff_g := differentiableAt_firstSubmodelMomentum d B hC2 hr
  have hsin : HasDerivAt (fun t ↦ Real.sin (ξ t)) (Real.cos (ξ r) * deriv ξ r) r := by
    simpa only [Function.comp_def] using (Real.hasDerivAt_sin (ξ r)).comp r (hdiff_ξ r).hasDerivAt
  have hfg : HasDerivAt (fun t ↦ ((Nat.factorial (d - 1) : ℝ) * (B * Real.sin (ξ t) ^ d)) *
        (B * (Real.sin (ξ t) / t) ^ (d - 1) * deriv ξ t))
      ((Nat.factorial (d - 1) : ℝ) * (B * ((d : ℝ) * Real.sin (ξ r) ^ (d - 1) *
          (Real.cos (ξ r) * deriv ξ r))) * (B * (Real.sin (ξ r) / r) ^ (d - 1) * deriv ξ r) +
        (Nat.factorial (d - 1) : ℝ) * (B * Real.sin (ξ r) ^ d) *
          deriv (fun t ↦ B * (Real.sin (ξ t) / t) ^ (d - 1) * deriv ξ t) r) r :=
    (((hsin.pow d).const_mul B).const_mul _).mul hdiff_g.hasDerivAt
  have heq : (fun t : ℝ ↦ t ^ (d - 1) * Real.sin (ξ t) * deriv ξ t *
        ((Nat.factorial (d - 1) : ℝ) * B ^ 2 * (Real.sin (ξ t) / t) ^ (2 * (d - 1)))) =ᶠ[𝓝 r]
      fun t : ℝ ↦ ((Nat.factorial (d - 1) : ℝ) * (B * Real.sin (ξ t) ^ d)) *
        (B * (Real.sin (ξ t) / t) ^ (d - 1) * deriv ξ t) := by
    filter_upwards [isOpen_ne.mem_nhds hr] with t (ht : t ≠ 0)
    have hpow : Real.sin (ξ t) * Real.sin (ξ t) ^ (d - 1) = Real.sin (ξ t) ^ d := by
      rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hd]
    rw [show 2 * (d - 1) = (d - 1) + (d - 1) by omega, pow_add, div_pow]
    field_simp [pow_ne_zero (d - 1) ht]; rw [← hpow]; ring
  rw [firstSubmodelRadialEL_def, heq.deriv_eq, hfg.deriv]
  have hfac_d : (Nat.factorial d : ℝ) = (d : ℝ) * (Nat.factorial (d - 1) : ℝ) := by
    exact_mod_cast (Nat.mul_factorial_pred (by omega)).symm
  rw [hfac_d, show 2 * (d - 1) = (d - 1) + (d - 1) by omega, pow_add, div_pow]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (d - 1)), pow_ne_zero (d - 1) hr]; ring

/-- Equivalence of the repaired radial Euler–Lagrange equation
(line 563 (`\eqref{FielEqSubmodFirst}`)) and the simplified ODE (line 567) for any
`ContDiff ℝ 2 ξ` when `γd ≠ 0`, `r ≠ 0`, and `sin (ξ r) ≠ 0`. -/
theorem firstSubmodelRadialEL_eq_zero_iff {d : ℕ} (hd : 1 ≤ d) (B γ₀ γd : ℝ) (V : ℝ → ℝ)
    {ξ : ℝ → ℝ} (hC2 : ContDiff ℝ 2 ξ) (hγd : γd ≠ 0) {r : ℝ} (hr : r ≠ 0)
    (hsin : Real.sin (ξ r) ≠ 0) :
    firstSubmodelRadialEL d B γ₀ γd V ξ r = 0 ↔
      B * (Real.sin (ξ r) / r) ^ (d - 1) *
          deriv (fun t ↦ B * (Real.sin (ξ t) / t) ^ (d - 1) * deriv ξ t) r =
        (γ₀ / (2 * γd)) * deriv V (ξ r) := by
  rw [firstSubmodelRadialEL_eq hd B γ₀ γd V hC2 hr]
  have hpow_d : Real.sin (ξ r) ^ d = Real.sin (ξ r) * Real.sin (ξ r) ^ (d - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hd, pow_succ']
  rw [show -2 * γd * (Real.sin (ξ r) ^ d / r ^ (d - 1)) * B *
      deriv (fun t ↦ B * (Real.sin (ξ t) / t) ^ (d - 1) * deriv ξ t) r +
      γ₀ * deriv V (ξ r) * Real.sin (ξ r) =
    -Real.sin (ξ r) * (2 * γd * (B * (Real.sin (ξ r) / r) ^ (d - 1) *
      deriv (fun t ↦ B * (Real.sin (ξ t) / t) ^ (d - 1) * deriv ξ t) r) -
      γ₀ * deriv V (ξ r)) by rw [hpow_d, div_pow]; ring,
    mul_eq_zero, or_iff_right (neg_ne_zero.mpr hsin), sub_eq_zero]
  exact ⟨fun h ↦ by field_simp [hγd]; linarith,
    fun h ↦ by have h' := congrArg (2 * γd * ·) h; field_simp [hγd] at h'; linarith⟩

/-- Multiplying line 567 by `ξ'(r)` yields the first-integral identity at line 571. -/
theorem firstSubmodelRadialEL_mul_deriv_eq {d : ℕ} (B γ₀ γd : ℝ) (V : ℝ → ℝ)
    {ξ : ℝ → ℝ} (hC2 : ContDiff ℝ 2 ξ) {r : ℝ} (hr : r ≠ 0) (hV : DifferentiableAt ℝ V (ξ r))
    (hode : B * (Real.sin (ξ r) / r) ^ (d - 1) *
        deriv (fun t ↦ B * (Real.sin (ξ t) / t) ^ (d - 1) * deriv ξ t) r =
      (γ₀ / (2 * γd)) * deriv V (ξ r)) :
    (1 / 2 : ℝ) * deriv (fun t ↦ (B * (Real.sin (ξ t) / t) ^ (d - 1) * deriv ξ t) ^ 2) r =
      (γ₀ / (2 * γd)) * deriv (fun t ↦ V (ξ t)) r := by
  have hdiff_ξ : Differentiable ℝ ξ := hC2.differentiable (by decide)
  have hg2 : HasDerivAt (fun t ↦ (B * (Real.sin (ξ t) / t) ^ (d - 1) * deriv ξ t) ^ 2)
      (2 * (B * (Real.sin (ξ r) / r) ^ (d - 1) * deriv ξ r) *
        deriv (fun t ↦ B * (Real.sin (ξ t) / t) ^ (d - 1) * deriv ξ t) r) r :=
    ((differentiableAt_firstSubmodelMomentum d B hC2 hr).hasDerivAt.pow 2).congr_deriv (by ring)
  have hVcomp : HasDerivAt (fun t ↦ V (ξ t)) (deriv V (ξ r) * deriv ξ r) r := by
    simpa only [Function.comp_def] using hV.hasDerivAt.comp r (hdiff_ξ r).hasDerivAt
  rw [hg2.deriv, hVcomp.deriv]; linear_combination deriv ξ r * hode

/-- First-integral conservation law (line 571 → line 575): any function satisfying line 571 on
`(a, b)` preserves `(B (sin ξ / r)^{d-1} ξ')^2 - (γ₀ / γd) V(ξ)` as a constant `c`. -/
theorem firstSubmodel_conserved_of_firstIntegral {d : ℕ} (B γ₀ γd a b : ℝ) (V ξ : ℝ → ℝ)
    (hdiff_g : DifferentiableOn ℝ (fun t ↦ B * (Real.sin (ξ t) / t) ^ (d - 1) * deriv ξ t)
      (Set.Ioo a b))
    (hdiff_V : ∀ r ∈ Set.Ioo a b, DifferentiableAt ℝ (fun t ↦ V (ξ t)) r)
    (hfi : ∀ r ∈ Set.Ioo a b,
      (1 / 2 : ℝ) * deriv (fun t ↦ (B * (Real.sin (ξ t) / t) ^ (d - 1) * deriv ξ t) ^ 2) r =
        (γ₀ / (2 * γd)) * deriv (fun t ↦ V (ξ t)) r) :
    ∃ c : ℝ, ∀ r ∈ Set.Ioo a b,
      (B * (Real.sin (ξ r) / r) ^ (d - 1) * deriv ξ r) ^ 2 - (γ₀ / γd) * V (ξ r) = c := by
  let F : ℝ → ℝ := fun t ↦
    (B * (Real.sin (ξ t) / t) ^ (d - 1) * deriv ξ t) ^ 2 - (γ₀ / γd) * V (ξ t)
  have hF_diff : DifferentiableOn ℝ F (Set.Ioo a b) := (hdiff_g.pow 2).sub
    (DifferentiableOn.const_mul (fun r hr ↦ (hdiff_V r hr).differentiableWithinAt) _)
  have hF_deriv : ∀ r ∈ Set.Ioo a b, deriv F r = 0 := fun r hr ↦ by
    have hF : HasDerivAt F (deriv (fun t ↦ (B * (Real.sin (ξ t) / t) ^ (d - 1) * deriv ξ t) ^ 2) r
        - (γ₀ / γd) * deriv (fun t ↦ V (ξ t)) r) r :=
      ((hdiff_g.differentiableAt (isOpen_Ioo.mem_nhds hr)).pow 2).hasDerivAt.sub
        ((hdiff_V r hr).hasDerivAt.const_mul _)
    have h := hfi r hr
    rw [show γ₀ / (2 * γd) = (γ₀ / γd) / 2 by rw [mul_comm 2 γd, div_div]] at h
    rw [hF.deriv]; linarith
  exact isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo hF_diff hF_deriv

/-- Zero-constant specialization of `firstSubmodel_conserved_of_firstIntegral` yielding the signed
Bogomolnyi equation (line 575). -/
theorem firstSubmodel_bogomolnyi_of_zero_const {d : ℕ} {B γ₀ γd : ℝ} {V ξ : ℝ → ℝ} {r : ℝ}
    (hγ₀ : 0 ≤ γ₀) (hγd : 0 < γd) (hV : 0 ≤ V (ξ r))
    (hzero : (B * (Real.sin (ξ r) / r) ^ (d - 1) * deriv ξ r) ^ 2 - (γ₀ / γd) * V (ξ r) = 0) :
    ∃ σ : ℝ, σ ^ 2 = 1 ∧
      B * (Real.sin (ξ r) / r) ^ (d - 1) * deriv ξ r -
        σ * Real.sqrt (γ₀ / γd) * Real.sqrt (V (ξ r)) = 0 := by
  have hsq : (B * (Real.sin (ξ r) / r) ^ (d - 1) * deriv ξ r) ^ 2 =
      (Real.sqrt (γ₀ / γd) * Real.sqrt (V (ξ r))) ^ 2 := by
    rw [mul_pow (Real.sqrt (γ₀ / γd)), Real.sq_sqrt (div_nonneg hγ₀ hγd.le), Real.sq_sqrt hV]
    linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
  · exact ⟨1, one_pow 2, by linarith⟩
  · exact ⟨-1, by norm_num, by linarith⟩

private lemma cos_lt_one_of_sin_ne_zero {θ : ℝ} (hsin : Real.sin θ ≠ 0) : Real.cos θ < 1 :=
  lt_of_le_of_ne (Real.cos_le_one θ) fun h ↦ by
    have hsc := Real.sin_sq_add_cos_sq θ
    rw [h, one_pow] at hsc; exact hsin (sq_eq_zero_iff.mp (by linarith))

private lemma differentiableAt_pionMassPotential_of_sin_ne_zero (s θ : ℝ)
    (hsin : Real.sin θ ≠ 0) : DifferentiableAt ℝ (pionMassPotential s) θ := by
  have hcos_lt := cos_lt_one_of_sin_ne_zero hsin
  have h1 : HasDerivAt (fun t ↦ 1 - Real.cos t) (Real.sin θ) θ := by
    convert (hasDerivAt_const θ (1 : ℝ)).sub (Real.hasDerivAt_cos θ) using 1; ring
  rw [show pionMassPotential s = fun t ↦ (1 - Real.cos t) ^ s
    from funext (pionMassPotential_apply s)]
  exact ((Real.hasDerivAt_rpow_const (p := s) (Or.inl (by linarith))).comp θ h1).differentiableAt

/-- Verification that any `IsFirstSubmodelBogomolnyiPm σ d B γ₀ γd s ξ` solution on `(a, b)`
(`ContDiff ℝ 2 ξ`, `σ² = 1`, `0 ≤ γ₀`, `0 < γd`, `r > 0`, `sin(ξ r) ≠ 0`) satisfies line 571,
line 567, and the repaired radial Euler–Lagrange equation (line 563
(`\eqref{FielEqSubmodFirst}`)). -/
theorem firstSubmodel_bogomolnyiPm_satisfies_EL {σ : ℝ} {d : ℕ} {B γ₀ γd s a b : ℝ}
    {ξ : ℝ → ℝ} (hd : 1 ≤ d) (hσ : σ ^ 2 = 1) (hγ₀ : 0 ≤ γ₀) (hγd : 0 < γd)
    (hC2 : ContDiff ℝ 2 ξ) {r : ℝ} (hr : r ∈ Set.Ioo a b) (hr0 : 0 < r)
    (hsin : Real.sin (ξ r) ≠ 0)
    (hbog : ∀ t ∈ Set.Ioo a b, IsFirstSubmodelBogomolnyiPm σ d B γ₀ γd s ξ t) :
    ((1 / 2 : ℝ) * deriv (fun t ↦ (B * (Real.sin (ξ t) / t) ^ (d - 1) * deriv ξ t) ^ 2) r =
        (γ₀ / (2 * γd)) * deriv (fun t ↦ pionMassPotential s (ξ t)) r) ∧
      (B * (Real.sin (ξ r) / r) ^ (d - 1) *
          deriv (fun t ↦ B * (Real.sin (ξ t) / t) ^ (d - 1) * deriv ξ t) r =
        (γ₀ / (2 * γd)) * deriv (pionMassPotential s) (ξ r)) ∧
      firstSubmodelRadialEL d B γ₀ γd (pionMassPotential s) ξ r = 0 := by
  have hdiff_ξ : Differentiable ℝ ξ := hC2.differentiable (by decide)
  have hdiff_V := differentiableAt_pionMassPotential_of_sin_ne_zero s (ξ r) hsin
  have hdiff_g := differentiableAt_firstSubmodelMomentum d B hC2 hr0.ne'
  have heq_nbhd : (fun t ↦ (B * (Real.sin (ξ t) / t) ^ (d - 1) * deriv ξ t) ^ 2) =ᶠ[𝓝 r]
      fun t ↦ (γ₀ / γd) * pionMassPotential s (ξ t) := by
    filter_upwards [isOpen_Ioo.mem_nhds hr] with t ht
    have ht_eq := hbog t ht; rw [isFirstSubmodelBogomolnyiPm_iff, sub_eq_zero] at ht_eq
    rw [ht_eq, mul_pow, mul_pow, hσ, one_mul, Real.sq_sqrt (div_nonneg hγ₀ hγd.le),
      Real.sq_sqrt (pionMassPotential_nonneg s (ξ t))]
  have h225 : (1 / 2 : ℝ) * deriv (fun t ↦ (B * (Real.sin (ξ t) / t) ^ (d - 1) *
      deriv ξ t) ^ 2) r = (γ₀ / (2 * γd)) * deriv (fun t ↦ pionMassPotential s (ξ t)) r := by
    have hdV : HasDerivAt (fun t ↦ (γ₀ / γd) * pionMassPotential s (ξ t))
        ((γ₀ / γd) * deriv (fun t ↦ pionMassPotential s (ξ t)) r) r := by
      simpa only [Function.comp_def] using (hdiff_V.comp r (hdiff_ξ r)).hasDerivAt.const_mul _
    rw [heq_nbhd.deriv_eq, hdV.deriv]; ring
  have h221 : B * (Real.sin (ξ r) / r) ^ (d - 1) *
      deriv (fun t ↦ B * (Real.sin (ξ t) / t) ^ (d - 1) * deriv ξ t) r =
      (γ₀ / (2 * γd)) * deriv (pionMassPotential s) (ξ r) := by
    rcases eq_or_lt_of_le hγ₀ with rfl | hγ₀_pos
    · have hg_zero : (fun t ↦ B * (Real.sin (ξ t) / t) ^ (d - 1) * deriv ξ t) =ᶠ[𝓝 r]
          fun _ ↦ (0 : ℝ) := by
        filter_upwards [isOpen_Ioo.mem_nhds hr] with t ht
        simpa [isFirstSubmodelBogomolnyiPm_iff] using hbog t ht
      rw [hg_zero.deriv_eq, deriv_const, mul_zero, zero_div, zero_mul]
    · have hcos_lt := cos_lt_one_of_sin_ne_zero hsin
      have hVpos : 0 < pionMassPotential s (ξ r) := by
        rw [pionMassPotential_apply]; exact Real.rpow_pos_of_pos (by linarith) s
      have hg_ne : B * (Real.sin (ξ r) / r) ^ (d - 1) * deriv ξ r ≠ 0 := by
        have hbr := hbog r hr; rw [isFirstSubmodelBogomolnyiPm_iff, sub_eq_zero] at hbr; rw [hbr]
        exact mul_ne_zero (mul_ne_zero (fun h ↦ by rw [h] at hσ; norm_num at hσ)
          (Real.sqrt_pos.mpr (div_pos hγ₀_pos hγd)).ne') (Real.sqrt_pos.mpr hVpos).ne'
      have hg2 : HasDerivAt (fun t ↦ (B * (Real.sin (ξ t) / t) ^ (d - 1) * deriv ξ t) ^ 2)
          (2 * (B * (Real.sin (ξ r) / r) ^ (d - 1) * deriv ξ r) *
            deriv (fun t ↦ B * (Real.sin (ξ t) / t) ^ (d - 1) * deriv ξ t) r) r :=
        (hdiff_g.hasDerivAt.pow 2).congr_deriv (by ring)
      have hVcomp : HasDerivAt (fun t ↦ pionMassPotential s (ξ t))
          (deriv (pionMassPotential s) (ξ r) * deriv ξ r) r := by
        simpa only [Function.comp_def] using hdiff_V.hasDerivAt.comp r (hdiff_ξ r).hasDerivAt
      rw [hg2.deriv, hVcomp.deriv] at h225
      exact mul_right_cancel₀ (right_ne_zero_of_mul hg_ne) (by linarith)
  exact ⟨h225, h221, (firstSubmodelRadialEL_eq_zero_iff hd B γ₀ γd (pionMassPotential s) hC2
    hγd.ne' hr0.ne' hsin).mpr h221⟩

end AppendixB1

/-! ### 2. Appendix B.2: Cofactor Contractions and Second Submodel Field Equations -/

section AppendixB2

private lemma update_zero_hedgehogEven {N : ℕ} (hN : 1 ≤ N) (w : Fin N → ℤ)
    (xiDeriv sinDivR : ℝ) :
    Function.update (hedgehogStrainEigenvaluesEven N w xiDeriv sinDivR) ⟨0, by omega⟩ 0 =
      hedgehogStrainEigenvaluesEven N w 0 sinDivR := by
  ext k; by_cases hk : k = ⟨0, by omega⟩
  · subst hk; simp [hedgehogStrainEigenvaluesEven_apply]
  · rw [Function.update_of_ne hk]; simp [hedgehogStrainEigenvaluesEven_apply, Fin.val_ne_of_ne hk]

private lemma esymm_hedgehogEven_update_zero {N : ℕ} (hN : 1 ≤ N) (w : Fin N → ℤ)
    (xiDeriv sinDivR : ℝ) :
    (MvPolynomial.esymm (Fin (2 * N)) ℝ (N - 1)).eval
        (Function.update (hedgehogStrainEigenvaluesEven N w xiDeriv sinDivR) ⟨0, by omega⟩ 0) =
      sinDivR ^ (2 * (N - 1)) * windingK (2 * N) (N - 1) (w ∘ Fin.cast (by omega)) := by
  rw [update_zero_hedgehogEven hN]
  rcases Nat.eq_or_lt_of_le hN with rfl | hN2
  · simp
  · rw [esymm_hedgehogStrainEigenvaluesEven hN (by omega), zero_pow (by norm_num), zero_mul,
      zero_mul, zero_add]

/-- Radial diagonal cofactor entry `H₀⁰(N, 2N)` for the even-dimensional hedgehog strain tensor:
`skyrmeCofactorH N (2 * N) (Matrix.diagonal lam) 0 0 =
  (N - 1)! * N! * sinDivR ^ (2 * (N - 1)) * {}_{2N}K_{N - 1}(w)`. -/
theorem skyrmeCofactorH_hedgehogEven_zero_zero {N : ℕ} (hN : 1 ≤ N) (w : Fin N → ℤ)
    (xiDeriv sinDivR : ℝ) :
    skyrmeCofactorH N (2 * N)
        (Matrix.diagonal (hedgehogStrainEigenvaluesEven N w xiDeriv sinDivR))
        ⟨0, by omega⟩ ⟨0, by omega⟩ =
      (Nat.factorial (N - 1) : ℝ) * (Nat.factorial N : ℝ) *
        sinDivR ^ (2 * (N - 1)) * windingK (2 * N) (N - 1) (w ∘ Fin.cast (by omega)) := by
  rw [skyrmeCofactorH_diagonal hN (by omega), ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
    show 2 * N - N = N by omega, esymm_hedgehogEven_update_zero hN]; ring

/-- Cofactor-strain contraction `H_i^j(N, 2N) D_j^i` on `hedgehogStrainEigenvaluesEven`
(line 589 of `arXiv:2108.08694v3`). -/
theorem sum_diag_skyrmeCofactorH_hedgehogEven {N : ℕ} (hN : 1 ≤ N) (w : Fin N → ℤ)
    (xiDeriv sinDivR : ℝ) :
    ∑ i : Fin (2 * N),
        hedgehogStrainEigenvaluesEven N w xiDeriv sinDivR i *
          skyrmeCofactorH N (2 * N)
            (Matrix.diagonal (hedgehogStrainEigenvaluesEven N w xiDeriv sinDivR)) i i =
      (Nat.factorial N : ℝ) ^ 2 *
        (windingK (2 * N) (N - 1) (w ∘ Fin.cast (by omega)) * xiDeriv ^ 2 +
          windingK (2 * N) N (w ∘ Fin.cast (by omega)) * sinDivR ^ 2) *
        sinDivR ^ (2 * (N - 1)) := by
  rw [sum_diag_skyrmeCofactorH hN (by omega),
    esymm_hedgehogStrainEigenvaluesEven hN hN w xiDeriv sinDivR, show 2 * N - N = N by omega,
    show sinDivR ^ (2 * N) = sinDivR ^ 2 * sinDivR ^ (2 * (N - 1)) by
      rw [← pow_add, show 2 + 2 * (N - 1) = 2 * N by omega]]; ring

/-- Repaired radial Euler–Lagrange expression for the second BPS Skyrme submodel in even spatial
dimension `2 * N` (line 593 (`\eqref{FielEqSubmodScnd}`) with the omitted `(N - 1)! * N!` factor
restored on the divergence term). -/
noncomputable def secondSubmodelRadialEL (N : ℕ) (K_sub K_half : ℝ)
    (ξ : ℝ → ℝ) (r : ℝ) : ℝ :=
  -(1 / r ^ (2 * N - 1)) * deriv (fun t : ℝ ↦
      t ^ (2 * N - 1) * Real.sin (ξ t) * deriv ξ t *
        ((Nat.factorial (N - 1) : ℝ) * (Nat.factorial N : ℝ) * K_sub *
          (Real.sin (ξ t) / t) ^ (2 * N - 2))) r +
    Real.cos (ξ r) * (Nat.factorial N : ℝ) ^ 2 *
      (K_sub * deriv ξ r ^ 2 + K_half * (Real.sin (ξ r) / r) ^ 2) *
      (Real.sin (ξ r) / r) ^ (2 * N - 2)

/-- Definitional equation for `secondSubmodelRadialEL`. -/
theorem secondSubmodelRadialEL_def (N : ℕ) (K_sub K_half : ℝ) (ξ : ℝ → ℝ) (r : ℝ) :
    secondSubmodelRadialEL N K_sub K_half ξ r =
      -(1 / r ^ (2 * N - 1)) * deriv (fun t : ℝ ↦
          t ^ (2 * N - 1) * Real.sin (ξ t) * deriv ξ t *
            ((Nat.factorial (N - 1) : ℝ) * (Nat.factorial N : ℝ) * K_sub *
              (Real.sin (ξ t) / t) ^ (2 * N - 2))) r +
        Real.cos (ξ r) * (Nat.factorial N : ℝ) ^ 2 *
          (K_sub * deriv ξ r ^ 2 + K_half * (Real.sin (ξ r) / r) ^ 2) *
          (Real.sin (ξ r) / r) ^ (2 * N - 2) := by rfl

/-- Evaluation formula for `secondSubmodelRadialEL`. -/
@[simp]
theorem secondSubmodelRadialEL_apply (N : ℕ) (K_sub K_half : ℝ) (ξ : ℝ → ℝ) (r : ℝ) :
    secondSubmodelRadialEL N K_sub K_half ξ r =
      -(1 / r ^ (2 * N - 1)) * deriv (fun t : ℝ ↦
          t ^ (2 * N - 1) * Real.sin (ξ t) * deriv ξ t *
            ((Nat.factorial (N - 1) : ℝ) * (Nat.factorial N : ℝ) * K_sub *
              (Real.sin (ξ t) / t) ^ (2 * N - 2))) r +
        Real.cos (ξ r) * (Nat.factorial N : ℝ) ^ 2 *
          (K_sub * deriv ξ r ^ 2 + K_half * (Real.sin (ξ r) / r) ^ 2) *
          (Real.sin (ξ r) / r) ^ (2 * N - 2) := by rfl

private lemma sin_two_mul_arctan_aux (u : ℝ) :
    Real.sin (2 * Real.arctan u) = 2 * u / (1 + u ^ 2) := by
  have hden : 0 < 1 + u ^ 2 := by positivity
  rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan, mul_assoc, div_mul_div_comm,
    mul_one, ← sq, Real.sq_sqrt hden.le]; ring

private lemma cos_two_mul_arctan_aux (u : ℝ) :
    Real.cos (2 * Real.arctan u) = (1 - u ^ 2) / (1 + u ^ 2) := by
  have hden : 0 < 1 + u ^ 2 := by positivity
  rw [Real.cos_two_mul, Real.cos_arctan, div_pow, one_pow, Real.sq_sqrt hden.le]
  field_simp [hden.ne']; ring

private lemma hasDerivAt_arctanProfile {α r₀ r : ℝ} (hr₀ : 0 < r₀) (hr : 0 < r) :
    HasDerivAt (fun t : ℝ ↦ 2 * Real.arctan ((r₀ / t) ^ α))
      (-(α * (Real.sin (2 * Real.arctan ((r₀ / r) ^ α)) / r))) r := by
  have hdiv : HasDerivAt (fun t : ℝ ↦ r₀ / t) (-(r₀ / r ^ 2)) r := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_inv hr.ne').const_mul r₀).congr_deriv (by ring)
  have hu : HasDerivAt (fun t : ℝ ↦ (r₀ / t) ^ α) (α * (r₀ / r) ^ (α - 1) * (-(r₀ / r ^ 2))) r :=
    ((Real.hasDerivAt_rpow_const (p := α) (Or.inl (div_pos hr₀ hr).ne')).comp r hdiv).congr_deriv
      (by ring)
  refine (hu.arctan.const_mul 2).congr_deriv ?_; rw [sin_two_mul_arctan_aux]
  set u : ℝ := (r₀ / r) ^ α; have h1u : 1 + u ^ 2 ≠ 0 := by positivity
  have hsub : (r₀ / r) ^ (α - 1) * (r₀ / r) = u := by
    rw [← Real.rpow_add_one (div_pos hr₀ hr).ne', sub_add_cancel]
  calc 2 * (1 / (1 + u ^ 2) * (α * (r₀ / r) ^ (α - 1) * (-(r₀ / r ^ 2))))
      = -(α * (2 * ((r₀ / r) ^ (α - 1) * (r₀ / r)) / ((1 + u ^ 2) * r))) := by
        field_simp [hr.ne', h1u]
    _ = -(α * (2 * u / (1 + u ^ 2) / r)) := by rw [hsub]; field_simp [hr.ne', h1u]

/-- Exact evaluation of the repaired radial Euler–Lagrange equation
(line 593 (`\eqref{FielEqSubmodScnd}`)) along any solution `ξ` of the second-submodel Bogomolnyi
equation `ξ'(t) = -α * sin(ξ(t)) / t` on `(0, ∞)`. -/
theorem secondSubmodelRadialEL_of_bogomolnyi_eq {N : ℕ} (hN : 1 ≤ N)
    (K_sub K_half α : ℝ) {ξ : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hbog : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt ξ (-(α * (Real.sin (ξ t) / t))) t) :
    secondSubmodelRadialEL N K_sub K_half ξ r =
      -(Nat.factorial N : ℝ) ^ 2 * Real.cos (ξ r) * (Real.sin (ξ r) / r) ^ (2 * N) *
        (α ^ 2 * K_sub - K_half) := by
  have heq : (fun t : ℝ ↦ t ^ (2 * N - 1) * Real.sin (ξ t) * deriv ξ t *
        ((Nat.factorial (N - 1) : ℝ) * (Nat.factorial N : ℝ) * K_sub *
          (Real.sin (ξ t) / t) ^ (2 * N - 2))) =ᶠ[𝓝 r]
      fun t : ℝ ↦ -((Nat.factorial (N - 1) : ℝ) * (Nat.factorial N : ℝ) * K_sub * α) *
        Real.sin (ξ t) ^ (2 * N) := by
    filter_upwards [isOpen_Ioi.mem_nhds hr] with t (ht : 0 < t)
    rw [(hbog t ht).deriv, div_pow, show t ^ (2 * N - 1) = t ^ (2 * N - 2) * t by
        rw [← pow_succ, show 2 * N - 2 + 1 = 2 * N - 1 by omega],
      show Real.sin (ξ t) ^ (2 * N) = Real.sin (ξ t) ^ 2 * Real.sin (ξ t) ^ (2 * N - 2) by
        rw [← pow_add, show 2 + (2 * N - 2) = 2 * N by omega]]
    field_simp [ht.ne', pow_ne_zero (2 * N - 2) ht.ne']
  have hsin_ξ : HasDerivAt (fun t ↦ Real.sin (ξ t))
      (Real.cos (ξ r) * -(α * (Real.sin (ξ r) / r))) r := by
    simpa only [Function.comp_def] using (Real.hasDerivAt_sin (ξ r)).comp r (hbog r hr)
  have hd_full : HasDerivAt (fun t : ℝ ↦
        -((Nat.factorial (N - 1) : ℝ) * (Nat.factorial N : ℝ) * K_sub * α) *
          Real.sin (ξ t) ^ (2 * N)) (-((Nat.factorial (N - 1) : ℝ) * (Nat.factorial N : ℝ) *
        K_sub * α) * (((2 * N : ℕ) : ℝ) * Real.sin (ξ r) ^ (2 * N - 1) *
          (Real.cos (ξ r) * -(α * (Real.sin (ξ r) / r))))) r := (hsin_ξ.pow (2 * N)).const_mul _
  rw [secondSubmodelRadialEL_def, heq.deriv_eq, hd_full.deriv, (hbog r hr).deriv]
  have hfac : (Nat.factorial N : ℝ) = (N : ℝ) * (Nat.factorial (N - 1) : ℝ) := by
    exact_mod_cast (Nat.mul_factorial_pred (by omega)).symm
  have hS1 : Real.sin (ξ r) ^ (2 * N - 1) = Real.sin (ξ r) ^ (2 * N - 2) * Real.sin (ξ r) := by
    rw [← pow_succ, show 2 * N - 2 + 1 = 2 * N - 1 by omega]
  have hS2 : Real.sin (ξ r) ^ (2 * N) = Real.sin (ξ r) ^ (2 * N - 2) * Real.sin (ξ r) ^ 2 := by
    rw [← pow_add, show 2 * N - 2 + 2 = 2 * N by omega]
  have hr1 : r ^ (2 * N - 1) = r ^ (2 * N - 2) * r := by
    rw [← pow_succ, show 2 * N - 2 + 1 = 2 * N - 1 by omega]
  have hr2 : r ^ (2 * N) = r ^ (2 * N - 2) * r ^ 2 := by
    rw [← pow_add, show 2 * N - 2 + 2 = 2 * N by omega]
  simp_rw [div_pow]; rw [hS1, hS2, hr1, hr2, hfac]; push_cast
  field_simp [hr.ne', pow_ne_zero (2 * N - 2) hr.ne']; ring

/-- Exact reduction of the repaired radial Euler–Lagrange equation
(line 593 (`\eqref{FielEqSubmodScnd}`)) along `ξ(r) = 2 * arctan ((r₀ / r) ^ α)`
(`1 ≤ N`, `0 < r₀`, `0 < r`), giving both the trigonometric factorization and the explicit
rational-power expressions in `r₀, r, α` (correcting line 601). -/
theorem secondSubmodelRadialEL_arctanProfile_eq {N : ℕ} (hN : 1 ≤ N)
    (K_sub K_half α r₀ r : ℝ) (hr₀ : 0 < r₀) (hr : 0 < r) :
    let ξ : ℝ → ℝ := fun t ↦ 2 * Real.arctan ((r₀ / t) ^ α);
    secondSubmodelRadialEL N K_sub K_half ξ r =
        -(Nat.factorial N : ℝ) ^ 2 * (Real.cos (ξ r) * (Real.sin (ξ r) / r) ^ (2 * N)) *
          (α ^ 2 * K_sub - K_half) ∧
      secondSubmodelRadialEL N K_sub K_half ξ r =
        (Nat.factorial N : ℝ) ^ 2 * ((2 : ℝ) ^ (2 * N) / r ^ (2 * N)) *
          ((-1 + (r₀ / r) ^ (2 * α)) / (1 + (r₀ / r) ^ (2 * α))) *
          (1 / ((r / r₀) ^ α + (r₀ / r) ^ α)) ^ (2 * N) *
          (α ^ 2 * K_sub - K_half) ∧
      secondSubmodelRadialEL N K_sub K_half ξ r =
        (Nat.factorial N : ℝ) ^ 2 * (2 : ℝ) ^ (2 * N) * (r₀ ^ (2 * α) - r ^ (2 * α)) *
          (r₀ ^ α * r ^ (α - 1)) ^ (2 * N) / (r₀ ^ (2 * α) + r ^ (2 * α)) ^ (2 * N + 1) *
          (α ^ 2 * K_sub - K_half) := by
  intro ξ
  have h1 : secondSubmodelRadialEL N K_sub K_half ξ r =
      -(Nat.factorial N : ℝ) ^ 2 * (Real.cos (ξ r) * (Real.sin (ξ r) / r) ^ (2 * N)) *
        (α ^ 2 * K_sub - K_half) := by
    rw [secondSubmodelRadialEL_of_bogomolnyi_eq hN K_sub K_half α hr
      (fun t ht ↦ hasDerivAt_arctanProfile hr₀ ht)]; ring
  set u : ℝ := (r₀ / r) ^ α
  have hsq_p : ∀ {x : ℝ}, 0 ≤ x → (x ^ α) ^ 2 = x ^ (2 * α) := fun hx ↦ by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; congr 1; norm_cast; ring
  have hcos : -Real.cos (ξ r) = (-1 + (r₀ / r) ^ (2 * α)) / (1 + (r₀ / r) ^ (2 * α)) := by
    rw [show ξ r = 2 * Real.arctan u from rfl, cos_two_mul_arctan_aux, hsq_p (div_pos hr₀ hr).le]
    ring
  have hsin_sym : Real.sin (ξ r) / r = (2 / r) * (1 / ((r / r₀) ^ α + (r₀ / r) ^ α)) := by
    rw [show ξ r = 2 * Real.arctan u from rfl, sin_two_mul_arctan_aux, show (r / r₀) ^ α = u⁻¹ from
      by dsimp only [u]; rw [← Real.inv_rpow (div_pos hr₀ hr).le, inv_div]]
    have hu_pos : 0 < u := Real.rpow_pos_of_pos (div_pos hr₀ hr) α
    have h1u : 1 + u ^ 2 ≠ 0 := by positivity
    have hsum : u⁻¹ + u ≠ 0 := by positivity
    field_simp [hu_pos.ne', h1u, hsum]; ring
  have hfactor : -(Nat.factorial N : ℝ) ^ 2 * (Real.cos (ξ r) * (Real.sin (ξ r) / r) ^ (2 * N)) *
      (α ^ 2 * K_sub - K_half) = (Nat.factorial N : ℝ) ^ 2 * (-Real.cos (ξ r)) *
        (Real.sin (ξ r) / r) ^ (2 * N) * (α ^ 2 * K_sub - K_half) := by ring
  have hr2α_ne : r ^ (2 * α) ≠ 0 := (Real.rpow_pos_of_pos hr (2 * α)).ne'
  have hden : r₀ ^ (2 * α) + r ^ (2 * α) ≠ 0 := by positivity
  have hsin_pow : Real.sin (ξ r) / r =
      2 * (r₀ ^ α * r ^ (α - 1)) / (r₀ ^ (2 * α) + r ^ (2 * α)) := by
    rw [show ξ r = 2 * Real.arctan u from rfl, sin_two_mul_arctan_aux]
    dsimp only [u]; rw [Real.div_rpow hr₀.le hr.le, div_pow, hsq_p hr₀.le, hsq_p hr.le]
    have hsq : r ^ (2 * α) = r ^ α * r ^ α := by rw [← hsq_p hr.le, sq]
    field_simp [hr.ne', (Real.rpow_pos_of_pos hr α).ne', hr2α_ne, hden]
    rw [hsq, mul_assoc _ r (r ^ (α - 1)), show r * r ^ (α - 1) = r ^ α from by
      rw [mul_comm, ← Real.rpow_add_one hr.ne', sub_add_cancel]]; ring
  have hcos_pow : -Real.cos (ξ r) =
      (r₀ ^ (2 * α) - r ^ (2 * α)) / (r₀ ^ (2 * α) + r ^ (2 * α)) := by
    rw [hcos, Real.div_rpow hr₀.le hr.le]; field_simp [hr2α_ne, hden]; ring
  refine ⟨h1, ?_, ?_⟩
  · rw [h1, hfactor, hcos, hsin_sym, mul_pow, div_pow]; ring
  · rw [h1, hfactor, hcos_pow, hsin_pow, div_pow, mul_pow, pow_succ]; field_simp [hden]; ring

/-- Setting `α = √(K_half / K_sub)` (`0 < K_sub`, `0 ≤ K_half`) makes `2 * arctan ((r₀ / t) ^ α)`
solve the repaired full Euler–Lagrange equation (line 593 (`\eqref{FielEqSubmodScnd}`)) for all
`r > 0`. -/
theorem secondSubmodelRadialEL_arctanProfile_eq_zero {N : ℕ} (hN : 1 ≤ N)
    {K_sub K_half r₀ r : ℝ} (hKsub : 0 < K_sub) (hKhalf : 0 ≤ K_half)
    (hr₀ : 0 < r₀) (hr : 0 < r) :
    let α := Real.sqrt (K_half / K_sub);
    secondSubmodelRadialEL N K_sub K_half (fun t ↦ 2 * Real.arctan ((r₀ / t) ^ α)) r = 0 := by
  intro α
  rw [(secondSubmodelRadialEL_arctanProfile_eq hN K_sub K_half α r₀ r hr₀ hr).1,
    show α ^ 2 * K_sub - K_half = 0 by
      dsimp only [α]; rw [Real.sq_sqrt (div_nonneg hKhalf hKsub.le)]; field_simp [hKsub.ne']; ring,
    mul_zero]

/-- Winding-number specialization: for any nonzero winding vector `w`,
`α = √({}_{2N}K_N(w) / {}_{2N}K_{N-1}(w))` solves the repaired field equation
(line 593 (`\eqref{FielEqSubmodScnd}`)) for `r > 0`. -/
theorem secondSubmodelRadialEL_winding_eq_zero {N : ℕ} (hN : 1 ≤ N)
    (w : Fin ((2 * N) / 2) → ℤ) (hw : ∀ j, w j ≠ 0) {r₀ r : ℝ} (hr₀ : 0 < r₀) (hr : 0 < r) :
    let K_sub := windingK (2 * N) (N - 1) w;
    let K_half := windingK (2 * N) N w;
    let α := Real.sqrt (K_half / K_sub);
    secondSubmodelRadialEL N K_sub K_half (fun t ↦ 2 * Real.arctan ((r₀ / t) ^ α)) r = 0 :=
  secondSubmodelRadialEL_arctanProfile_eq_zero hN
    (windingK_pos (by omega) (by omega) hw) (windingK_pos (by omega) (by omega) hw).le hr₀ hr

end AppendixB2


end Papers.arxiv_2108_08694
