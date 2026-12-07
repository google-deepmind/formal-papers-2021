module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angèle Bouley, Claudio Landim,
   "Thermodynamics of Nonequilibrium Driven Diffusive Systems in Mild Contact with Boundary
   Reservoirs", arXiv:2112.01091, https://arxiv.org/abs/2112.01091, DOI:
   https://doi.org/10.1007/s10955-022-02948-w. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_01091.BoundaryHamiltonian

import PaperLib.Geometry.MeasureTheory.ReducedBoundary.Measurability
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# Bulk Hamiltonian and Functional Variations

This module formalizes the bulk Hamiltonian formalism, the current vector field, and Gâteaux
variations with respect to `F` and `ρ` from Section 2 of Angèle Bouley and
Claudio Landim, *Thermodynamics of nonequilibrium driven diffusive systems in weak contact with
boundary reservoirs* (`arXiv:2112.01091v2`):

1. **Current and bulk/total Hamiltonians** (`current`, `bulkHamiltonian`, `hamiltonian`): the
   macroscopic current $J_E(\rho) = -D(\rho)\nabla\rho + \sigma(\rho) E$ (`\eqref{3-20}`), the bulk
   Hamiltonian $\mathcal{H}^{\mathrm{bulk}}_E(\rho, F)$ (`\eqref{3-00}`), the total Hamiltonian
   $\mathcal{H}_{E,\lambda} = \mathcal{H}^{\mathrm{bulk}}_E + \mathcal{H}^{\mathrm{bd}}_\lambda$,
   and the quadratic-current decomposition `\eqref{3-24}`.
2. **Bulk and total Gâteaux variations** (`bulkHamiltonianDerivF`, `bulkHamiltonianDerivRho`,
   `hasDerivAt_bulkHamiltonian_add_smul_right`, `hasDerivAt_hamiltonian_add_smul_right`,
   `hasDerivAt_bulkHamiltonian_add_smul_left`, `hasDerivAt_hamiltonian_add_smul_left`):
   integration by parts on bounded Lipschitz domains along $F$ and $\rho$, using the symmetry of
   the diffusivity matrix $D(\rho)$ and mobility $\sigma(\rho)$.

## Main declarations

* `Papers.arxiv_2112_01091.current`, `Papers.arxiv_2112_01091.current_apply`,
  `Papers.arxiv_2112_01091.bulkHamiltonian`, `Papers.arxiv_2112_01091.hamiltonian`,
  `Papers.arxiv_2112_01091.bulkHamiltonian_eq_current_add`.
* `Papers.arxiv_2112_01091.inner_toEuclideanLin_comm`,
  `Papers.arxiv_2112_01091.bulkHamiltonianDerivF`,
  `Papers.arxiv_2112_01091.bulkHamiltonianDerivRho`,
  `Papers.arxiv_2112_01091.hasDerivAt_bulkHamiltonian_add_smul_right`,
  `Papers.arxiv_2112_01091.hasDerivAt_hamiltonian_add_smul_right`,
  `Papers.arxiv_2112_01091.hasDerivAt_bulkHamiltonian_add_smul_left`,
  `Papers.arxiv_2112_01091.hasDerivAt_hamiltonian_add_smul_left`.

## Source correspondence

* `main.tex`, Section 2 (`\label{sec0}`, lines 296–401, 624–635):
  - `\eqref{3-00}` — `bulkHamiltonian`, `hamiltonian`.
  - `\eqref{3-20}` — `current`.
  - `\eqref{3-24}` — `bulkHamiltonian_integrand_eq_current`,
    `bulkHamiltonian_eq_current_add`.
  - Functional derivatives and boundary terms (lines 360–401) —
    `hasDerivAt_hamiltonian_add_smul_right`, `hasDerivAt_hamiltonian_add_smul_left`.

## Formalization Notes

None for the bulk Hamiltonian and Gâteaux variations of Section 2.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Gradient InnerProductSpace Matrix Topology

namespace Papers.arxiv_2112_01091

/-! ### 1. Matrix Symmetry, Current, and Bulk/Total Hamiltonians -/

section BulkDefinitions

variable {d : ℕ}

/-- A real Hermitian (symmetric) `d × d` matrix defines a self-adjoint linear operator on
`EuclideanSpace ℝ (Fin d)`. -/
theorem inner_toEuclideanLin_comm {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian)
    (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪Matrix.toEuclideanLin A u, v⟫_ℝ = ⟪u, Matrix.toEuclideanLin A v⟫_ℝ := by
  rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    hA.eq]

/-- Macroscopic current `\eqref{3-20}`: `J_E(ρ)(x) = -D(ρ(x)) ∇ρ(x) + σ(ρ(x)) E(x)`. -/
def current (M : DiffusiveMedium d)
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (rho : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  -(Matrix.toEuclideanLin (M.diffusivity (rho x)) (∇ rho x)) +
    Matrix.toEuclideanLin (M.mobility (rho x)) (E x)

/-- Definitional expansion of `current`. -/
theorem current_def (M : DiffusiveMedium d)
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (rho : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    current M E rho x =
      -(Matrix.toEuclideanLin (M.diffusivity (rho x)) (∇ rho x)) +
        Matrix.toEuclideanLin (M.mobility (rho x)) (E x) :=
  rfl

/-- Pointwise evaluation of `current`. -/
@[simp, grind =]
theorem current_apply (M : DiffusiveMedium d)
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (rho : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    current M E rho x =
      -(Matrix.toEuclideanLin (M.diffusivity (rho x)) (∇ rho x)) +
        Matrix.toEuclideanLin (M.mobility (rho x)) (E x) :=
  rfl

/-- Bulk Hamiltonian `\eqref{3-00}`:
`ℋ^{bulk}_E(ρ, F) = ∫_Ω (-⟪D(ρ) ∇ρ, ∇F⟫ + ⟪σ(ρ)(E + ∇F), ∇F⟫) dx`. -/
def bulkHamiltonian (M : DiffusiveMedium d)
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (rho F : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ x in M.domain,
    (-⟪Matrix.toEuclideanLin (M.diffusivity (rho x)) (∇ rho x), ∇ F x⟫_ℝ +
      ⟪Matrix.toEuclideanLin (M.mobility (rho x)) (E x + ∇ F x), ∇ F x⟫_ℝ)

/-- Definitional expansion of `bulkHamiltonian`. -/
theorem bulkHamiltonian_def (M : DiffusiveMedium d)
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (rho F : EuclideanSpace ℝ (Fin d) → ℝ) :
    bulkHamiltonian M E rho F =
      ∫ x in M.domain,
        (-⟪Matrix.toEuclideanLin (M.diffusivity (rho x)) (∇ rho x), ∇ F x⟫_ℝ +
          ⟪Matrix.toEuclideanLin (M.mobility (rho x)) (E x + ∇ F x), ∇ F x⟫_ℝ) :=
  rfl

/-- Total Hamiltonian `\eqref{3-00}`: `ℋ_{E, λ}(ρ, F) = ℋ^{bulk}_E(ρ, F) + ℋ^{bd}_λ(ρ, F)`. -/
def hamiltonian (M : DiffusiveMedium d)
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (lam rho F : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  bulkHamiltonian M E rho F + bdHamiltonian M lam rho F

/-- Definitional expansion of `hamiltonian`. -/
theorem hamiltonian_def (M : DiffusiveMedium d)
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (lam rho F : EuclideanSpace ℝ (Fin d) → ℝ) :
    hamiltonian M E lam rho F = bulkHamiltonian M E rho F + bdHamiltonian M lam rho F :=
  rfl

/-- Pointwise evaluation of `hamiltonian`. -/
@[simp, grind =]
theorem hamiltonian_apply (M : DiffusiveMedium d)
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (lam rho F : EuclideanSpace ℝ (Fin d) → ℝ) :
    hamiltonian M E lam rho F = bulkHamiltonian M E rho F + bdHamiltonian M lam rho F :=
  rfl

/-- At zero momentum `F = 0`, `bulkHamiltonian M E rho 0 = 0`. -/
@[simp, grind =]
theorem bulkHamiltonian_zero (M : DiffusiveMedium d)
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (rho : EuclideanSpace ℝ (Fin d) → ℝ) :
    bulkHamiltonian M E rho 0 = 0 := by
  simp [bulkHamiltonian_def]

/-- Pointwise `\eqref{3-24}` integrand identity:
`-⟪D(ρ) ∇ρ, ∇F⟫ + ⟪σ(ρ)(E + ∇F), ∇F⟫ = ⟪J_E(ρ), ∇F⟫ + ⟪∇F, σ(ρ) ∇F⟫`. -/
theorem bulkHamiltonian_integrand_eq_current (M : DiffusiveMedium d)
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (rho F : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    -⟪Matrix.toEuclideanLin (M.diffusivity (rho x)) (∇ rho x), ∇ F x⟫_ℝ +
        ⟪Matrix.toEuclideanLin (M.mobility (rho x)) (E x + ∇ F x), ∇ F x⟫_ℝ =
      ⟪current M E rho x, ∇ F x⟫_ℝ +
        ⟪∇ F x, Matrix.toEuclideanLin (M.mobility (rho x)) (∇ F x)⟫_ℝ := by
  rw [current_apply, map_add, inner_add_left, inner_add_left, inner_neg_left,
    real_inner_comm (Matrix.toEuclideanLin (M.mobility (rho x)) (∇ F x)) (∇ F x)]
  ring

/-- Split integral form of `bulkHamiltonian` (`\eqref{3-00}`) under integrability. -/
theorem bulkHamiltonian_eq_sub_add_integral (M : DiffusiveMedium d)
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (rho F : EuclideanSpace ℝ (Fin d) → ℝ)
    (h1 : IntegrableOn
      (fun x ↦ ⟪Matrix.toEuclideanLin (M.diffusivity (rho x)) (∇ rho x), ∇ F x⟫_ℝ) M.domain)
    (h2 : IntegrableOn
      (fun x ↦ ⟪Matrix.toEuclideanLin (M.mobility (rho x)) (E x + ∇ F x), ∇ F x⟫_ℝ) M.domain) :
    bulkHamiltonian M E rho F =
      -(∫ x in M.domain,
          ⟪Matrix.toEuclideanLin (M.diffusivity (rho x)) (∇ rho x), ∇ F x⟫_ℝ) +
        ∫ x in M.domain,
          ⟪Matrix.toEuclideanLin (M.mobility (rho x)) (E x + ∇ F x), ∇ F x⟫_ℝ := by
  rw [bulkHamiltonian_def]
  simpa only [Pi.neg_apply, integral_neg] using integral_add h1.neg h2

/-- **Equation `\eqref{3-24}`:** `ℋ^{bulk}_E(ρ, F) = ∫_Ω ⟪J_E(ρ), ∇F⟫ + ∫_Ω ⟪∇F, σ(ρ) ∇F⟫`. -/
theorem bulkHamiltonian_eq_current_add (M : DiffusiveMedium d)
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (rho F : EuclideanSpace ℝ (Fin d) → ℝ)
    (h1 : IntegrableOn (fun x ↦ ⟪current M E rho x, ∇ F x⟫_ℝ) M.domain)
    (h2 : IntegrableOn
      (fun x ↦ ⟪∇ F x, Matrix.toEuclideanLin (M.mobility (rho x)) (∇ F x)⟫_ℝ) M.domain) :
    bulkHamiltonian M E rho F =
      (∫ x in M.domain, ⟪current M E rho x, ∇ F x⟫_ℝ) +
        ∫ x in M.domain, ⟪∇ F x, Matrix.toEuclideanLin (M.mobility (rho x)) (∇ F x)⟫_ℝ := by
  rw [bulkHamiltonian_def]
  simp_rw [bulkHamiltonian_integrand_eq_current]
  exact integral_add h1 h2

/-- Bulk functional derivative with respect to `F`:
`(δℋ^{bulk}_E / δF)(ρ, F) = -∇ · (J_E(ρ) + 2 σ(ρ) ∇F)`. -/
def bulkHamiltonianDerivF (M : DiffusiveMedium d)
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (rho F : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -(divergence
    (fun y ↦ current M E rho y + (2 : ℝ) • Matrix.toEuclideanLin (M.mobility (rho y)) (∇ F y)) x)

/-- Definitional expansion of `bulkHamiltonianDerivF`. -/
theorem bulkHamiltonianDerivF_def (M : DiffusiveMedium d)
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (rho F : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    bulkHamiltonianDerivF M E rho F x =
      -(divergence
        (fun y ↦ current M E rho y +
          (2 : ℝ) • Matrix.toEuclideanLin (M.mobility (rho y)) (∇ F y)) x) :=
  rfl

/-- Bulk functional derivative with respect to `ρ`:
`(δℋ^{bulk}_E / δρ)(ρ, F) = Tr[D(ρ) Hess F] + ⟪σ'(ρ)(E + ∇F), ∇F⟫`. -/
def bulkHamiltonianDerivRho (M : DiffusiveMedium d)
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (rho F : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  hessianTrace (M.diffusivity (rho x)) F x +
    ⟪Matrix.toEuclideanLin (mobilityDeriv M (rho x)) (E x + ∇ F x), ∇ F x⟫_ℝ

/-- Definitional expansion of `bulkHamiltonianDerivRho`. -/
theorem bulkHamiltonianDerivRho_def (M : DiffusiveMedium d)
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (rho F : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    bulkHamiltonianDerivRho M E rho F x =
      hessianTrace (M.diffusivity (rho x)) F x +
        ⟪Matrix.toEuclideanLin (mobilityDeriv M (rho x)) (E x + ∇ F x), ∇ F x⟫_ℝ :=
  rfl

/-- At zero momentum `F = 0`, `bulkHamiltonianDerivRho M E rho 0 x = 0`. -/
@[simp, grind =]
theorem bulkHamiltonianDerivRho_zero (M : DiffusiveMedium d)
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (rho : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    bulkHamiltonianDerivRho M E rho 0 x = 0 := by
  have hzero : (∇ (0 : EuclideanSpace ℝ (Fin d) → ℝ)) = 0 := gradient_const' 0
  simp [bulkHamiltonianDerivRho_def, hessianTrace_def, hzero]

end BulkDefinitions

/-! ### 2. Regularity Helpers and Pointwise Divergence Computations -/

section CalculusHelpers

variable {d : ℕ}

private lemma contDiffOn_gradient_of_isOpen
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiffOn ℝ 2 f U) :
    ContDiffOn ℝ 1 (∇ f) U := by
  have hfd : ContDiffOn ℝ 1 (fderiv ℝ f) U := hf.fderiv_of_isOpen hU (by norm_num)
  have heq : ∇ f = fun x ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
      (fderiv ℝ f x) := by
    ext x; rfl
  rw [heq]
  exact ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.toContinuousLinearMap
    |>.contDiff).comp_contDiffOn hfd

private lemma contDiffOn_toEuclideanLin_comp
    {U : Set (EuclideanSpace ℝ (Fin d))} {W : Set ℝ}
    (A : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (hA : ∀ i j, ContDiffOn ℝ 1 (fun r ↦ A r i j) W)
    {rho : EuclideanSpace ℝ (Fin d) → ℝ} (hrho : ContDiffOn ℝ 1 rho U) (hmaps : MapsTo rho U W)
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hv : ContDiffOn ℝ 1 v U) :
    ContDiffOn ℝ 1 (fun x ↦ Matrix.toEuclideanLin (A (rho x)) (v x)) U := by
  refine (contDiffOn_piLp' (p := 2) fun i ↦ ?_)
  have hcoord : (fun x ↦ (Matrix.toEuclideanLin (A (rho x)) (v x)) i) =
      fun x ↦ ∑ j : Fin d, A (rho x) i j * v x j := by
    ext x
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  rw [hcoord]
  refine ContDiffOn.sum fun j _ ↦ ?_
  have hAcomp : ContDiffOn ℝ 1 (fun x ↦ A (rho x) i j) U := (hA i j).comp hrho hmaps
  have hvj : ContDiffOn ℝ 1 (fun x ↦ v x j) U :=
    (contDiffOn_piLp_apply (p := 2)).comp hv (fun _ _ ↦ mem_univ _)
  exact hAcomp.mul hvj

private lemma continuousOn_toEuclideanLin_comp
    {U : Set (EuclideanSpace ℝ (Fin d))} {W : Set ℝ}
    (A : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (hA : ∀ i j, ContinuousOn (fun r ↦ A r i j) W)
    {rho : EuclideanSpace ℝ (Fin d) → ℝ} (hrho : ContinuousOn rho U) (hmaps : MapsTo rho U W)
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hv : ContinuousOn v U) :
    ContinuousOn (fun x ↦ Matrix.toEuclideanLin (A (rho x)) (v x)) U := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm
  have heq : (fun x ↦ Matrix.toEuclideanLin (A (rho x)) (v x)) =
      fun x ↦ e (fun i ↦ ∑ j : Fin d, A (rho x) i j * v x j) := by
    ext x i
    simp [e, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  rw [heq]
  refine e.continuous.comp_continuousOn (continuousOn_pi.mpr fun i ↦ ?_)
  exact continuousOn_finsetSum _ fun j _ ↦
    ((hA i j).comp hrho hmaps).mul
      ((PiLp.continuous_apply 2 _ j).continuousOn.comp hv (fun _ _ ↦ mem_univ _))

private lemma contDiffOn_current (M : DiffusiveMedium d) (hM : IsDiffusiveMedium M)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hE : ContDiffOn ℝ 1 E U)
    {rho : EuclideanSpace ℝ (Fin d) → ℝ} (hrho : ContDiffOn ℝ 2 rho U)
    (hmaps : MapsTo rho U M.densityRange) :
    ContDiffOn ℝ 1 (current M E rho) U := by
  have hrho1 : ContDiffOn ℝ 1 rho U := hrho.of_le (by norm_num)
  have hg : ContDiffOn ℝ 1 (∇ rho) U := contDiffOn_gradient_of_isOpen hU hrho
  have hD : ContDiffOn ℝ 1 (fun x ↦ Matrix.toEuclideanLin (M.diffusivity (rho x)) (∇ rho x)) U :=
    contDiffOn_toEuclideanLin_comp M.diffusivity hM.contDiffOn_diffusivity hrho1 hmaps hg
  have hS : ContDiffOn ℝ 1 (fun x ↦ Matrix.toEuclideanLin (M.mobility (rho x)) (E x)) U :=
    contDiffOn_toEuclideanLin_comp M.mobility hM.contDiffOn_mobility hrho1 hmaps hE
  have heq : current M E rho =
      fun x ↦ -(Matrix.toEuclideanLin (M.diffusivity (rho x)) (∇ rho x)) +
        Matrix.toEuclideanLin (M.mobility (rho x)) (E x) :=
    funext fun x ↦ current_def M E rho x
  rw [heq]
  exact hD.neg.add hS

private lemma continuousOn_fderiv_of_isOpen_one
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hφ : ContDiffOn ℝ 1 φ U) :
    ContinuousOn (fderiv ℝ φ) U := fun _ hx ↦
  ((hφ.contDiffAt (hU.mem_nhds hx)).continuousAt_fderiv one_ne_zero).continuousWithinAt

private lemma continuousOn_gradient_of_contDiffOn_one
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiffOn ℝ 1 f U) :
    ContinuousOn (∇ f) U := by
  have hfd : ContinuousOn (fderiv ℝ f) U := fun _ hx ↦
    ((hf.contDiffAt (hU.mem_nhds hx)).continuousAt_fderiv one_ne_zero).continuousWithinAt
  have heq : ∇ f = fun x ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
      (fderiv ℝ f x) := by
    ext x; rfl
  rw [heq]
  exact ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous).comp_continuousOn
    hfd

private lemma continuousOn_entryDeriv_of_isOpen {W : Set ℝ} (hW : IsOpen W)
    {g : ℝ → ℝ} (hg : ContDiffOn ℝ 1 g W) :
    ContinuousOn (deriv g) W := by
  have hfd : ContinuousOn (fderiv ℝ g) W := fun _ hx ↦
    ((hg.contDiffAt (hW.mem_nhds hx)).continuousAt_fderiv one_ne_zero).continuousWithinAt
  have heq : deriv g = fun x ↦ fderiv ℝ g x 1 := rfl
  rw [heq]
  exact hfd.clm_apply continuousOn_const

private lemma continuousOn_trace_fderiv_of_contDiffOn
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hφ : ContDiffOn ℝ 1 φ U) :
    ContinuousOn (fun x ↦ LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
      (fderiv ℝ φ x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))) U := by
  let b := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin d))
  have heq : (fun x ↦ LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
        (fderiv ℝ φ x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))) =
      fun x ↦ ∑ i, ⟪b i, (fderiv ℝ φ x) (b i)⟫_ℝ := funext fun x ↦
    LinearMap.trace_eq_sum_inner (fderiv ℝ φ x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] _) b
  rw [heq]
  exact continuousOn_finsetSum _ fun i _ ↦ continuous_inner.comp_continuousOn
    (continuousOn_const.prodMk ((continuousOn_fderiv_of_isOpen_one hU hφ).clm_apply
      continuousOn_const))

private lemma diffusivityDeriv_symm (M : DiffusiveMedium d) (hM : IsDiffusiveMedium M)
    {r : ℝ} (hr : r ∈ M.densityRange) (i j : Fin d) :
    diffusivityDeriv M r i j = diffusivityDeriv M r j i := by
  simp only [diffusivityDeriv_apply]
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [hM.isOpen_densityRange.mem_nhds hr] with s hs
  have hHerm : (M.diffusivity s).IsHermitian := (hM.posDef_diffusivity hs).isHermitian
  simpa using congrArg (fun m : Matrix (Fin d) (Fin d) ℝ ↦ m i j) hHerm.eq.symm

private lemma hasFDerivAt_piLp_coord
    {w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {x : EuclideanSpace ℝ (Fin d)}
    (hw : DifferentiableAt ℝ w x) (i : Fin d) :
    HasFDerivAt (fun y ↦ w y i)
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).comp
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).toContinuousLinearMap).comp
        (fderiv ℝ w x)) x :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).toContinuousLinearMap).hasFDerivAt.comp
    x hw.hasFDerivAt

private lemma fderiv_piLp_coord
    {w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {x : EuclideanSpace ℝ (Fin d)}
    (hw : DifferentiableAt ℝ w x) (i : Fin d) (v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun y ↦ w y i) x v = (fderiv ℝ w x v) i := by
  simpa using congrArg (fun T : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦ T v)
    (hasFDerivAt_piLp_coord hw i).fderiv

private lemma divergence_diffusivity_grad (M : DiffusiveMedium d) (hM : IsDiffusiveMedium M)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {rho F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hrho : ContDiffOn ℝ 1 rho U) (hmaps : MapsTo rho U M.densityRange)
    (hF : ContDiffOn ℝ 2 F U) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U) :
    divergence (fun y ↦ Matrix.toEuclideanLin (M.diffusivity (rho y)) (∇ F y)) x =
      ⟪Matrix.toEuclideanLin (diffusivityDeriv M (rho x)) (∇ rho x), ∇ F x⟫_ℝ +
        hessianTrace (M.diffusivity (rho x)) F x := by
  let X := EuclideanSpace ℝ (Fin d)
  let w : X → X := fun y ↦ Matrix.toEuclideanLin (M.diffusivity (rho y)) (∇ F y)
  have hgF : ContDiffOn ℝ 1 (∇ F) U := contDiffOn_gradient_of_isOpen hU hF
  have hw_cd : ContDiffOn ℝ 1 w U :=
    contDiffOn_toEuclideanLin_comp M.diffusivity hM.contDiffOn_diffusivity hrho hmaps hgF
  have hw_diff : DifferentiableAt ℝ w x :=
    (hw_cd.differentiableOn one_ne_zero x hx).differentiableAt (hU.mem_nhds hx)
  have hrho_diff : DifferentiableAt ℝ rho x :=
    (hrho.differentiableOn one_ne_zero x hx).differentiableAt (hU.mem_nhds hx)
  have hgF_diff : DifferentiableAt ℝ (∇ F) x :=
    (hgF.differentiableOn one_ne_zero x hx).differentiableAt (hU.mem_nhds hx)
  have htr_w : divergence w x = ∑ i : Fin d,
      fderiv ℝ (fun y ↦ ∑ j : Fin d, M.diffusivity (rho y) i j * (∇ F y j)) x
        (EuclideanSpace.single i 1) := by
    rw [divergence_def, LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin d) ℝ)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left, starRingEnd_apply,
      star_trivial, one_mul, ContinuousLinearMap.coe_coe]
    have hpi : (fderiv ℝ w x (EuclideanSpace.single i 1)).ofLp i =
        fderiv ℝ (fun y ↦ w y i) x (EuclideanSpace.single i 1) :=
      (fderiv_piLp_coord hw_diff i (EuclideanSpace.single i 1)).symm
    rw [hpi]
    have hwi : (fun y ↦ w y i) =
        fun y ↦ ∑ j : Fin d, M.diffusivity (rho y) i j * (∇ F y j) := by
      ext y; simp [w, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    rw [hwi]
  have hsum_terms : ∀ i : Fin d,
      fderiv ℝ (fun y ↦ ∑ j : Fin d, M.diffusivity (rho y) i j * (∇ F y j)) x
          (EuclideanSpace.single i 1) =
        ∑ j : Fin d, (diffusivityDeriv M (rho x) i j * (∇ rho x i) * (∇ F x j) +
          M.diffusivity (rho x) i j * (fderiv ℝ (∇ F) x (EuclideanSpace.single i 1) j)) := by
    intro i
    have hsummand : ∀ j : Fin d, HasFDerivAt
        (fun y ↦ M.diffusivity (rho y) i j * (∇ F y j))
        (M.diffusivity (rho x) i j • (fderiv ℝ (fun y ↦ (∇ F y j)) x) +
          (∇ F x j) • (diffusivityDeriv M (rho x) i j •
            InnerProductSpace.toDual ℝ X (∇ rho x))) x := by
      intro j
      have hr_at : HasDerivAt (fun r : ℝ ↦ M.diffusivity r i j)
          (diffusivityDeriv M (rho x) i j) (rho x) := by
        rw [diffusivityDeriv_apply]
        exact ((hM.contDiffOn_diffusivity i j).differentiableOn one_ne_zero (rho x)
          (hmaps hx)).differentiableAt (hM.isOpen_densityRange.mem_nhds (hmaps hx)) |>.hasDerivAt
      have hDcomp : HasFDerivAt (fun y ↦ M.diffusivity (rho y) i j)
          (diffusivityDeriv M (rho x) i j • InnerProductSpace.toDual ℝ X (∇ rho x)) x :=
        hr_at.comp_hasFDerivAt x hrho_diff.hasGradientAt.hasFDerivAt
      have hgFj : HasFDerivAt (fun y ↦ ∇ F y j) (fderiv ℝ (fun y ↦ ∇ F y j) x) x :=
        ((hasFDerivAt_piLp_coord hgF_diff j).differentiableAt).hasFDerivAt
      exact hDcomp.mul hgFj
    have htot := HasFDerivAt.sum fun j (_ : j ∈ Finset.univ) ↦ hsummand j
    have hev := congrArg (fun T : X →L[ℝ] ℝ ↦ T (EuclideanSpace.single i 1)) htot.fderiv
    have hfun : (fun y ↦ ∑ j : Fin d, M.diffusivity (rho y) i j * (∇ F y j)) =
        ∑ j : Fin d, fun y ↦ M.diffusivity (rho y) i j * (∇ F y j) := by
      ext y; simp
    rw [hfun, hev]
    simp only [FunLike.coe_sum, Finset.sum_apply, add_apply, smul_apply, smul_eq_mul,
      InnerProductSpace.toDual_apply_apply, fderiv_piLp_coord hgF_diff]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial, one_mul]
    ring
  rw [htr_w]
  simp_rw [hsum_terms, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_comm]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [diffusivityDeriv_symm M hM (hmaps hx) i j]
    ring
  · rw [hessianTrace_def, LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin d) ℝ)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left, starRingEnd_apply,
      star_trivial, one_mul, LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

private lemma exists_ball_mapsTo_of_isCompact
    {U : Set (EuclideanSpace ℝ (Fin d))} {K : Set (EuclideanSpace ℝ (Fin d))} {W : Set ℝ}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) (hW : IsOpen W)
    {rho η : EuclideanSpace ℝ (Fin d) → ℝ} (hrho : ContinuousOn rho U) (hη : ContinuousOn η U)
    (hmaps : MapsTo rho U W) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, ∀ ε ∈ ball (0 : ℝ) δ, rho x + ε * η x ∈ W := by
  let X := EuclideanSpace ℝ (Fin d)
  let g : ℝ × X → ℝ := fun p ↦ rho p.2 + p.1 * η p.2
  have hg_cont : ContinuousOn g (Set.univ ×ˢ U) :=
    (hrho.comp continuousOn_snd (fun _ hp ↦ (Set.mem_prod.mp hp).2)).add
      (continuousOn_fst.mul (hη.comp continuousOn_snd (fun _ hp ↦ (Set.mem_prod.mp hp).2)))
  let N : Set (ℝ × X) := (Set.univ ×ˢ U) ∩ g ⁻¹' W
  have hN_open : IsOpen N := hg_cont.isOpen_inter_preimage (isOpen_univ.prod hU) hW
  have hNK : ({(0 : ℝ)} : Set ℝ) ×ˢ K ⊆ N := fun p hp ↦ by
    rcases hp with ⟨hp1, hp2⟩
    have hp1' : p.1 = 0 := by simpa using hp1
    refine ⟨⟨mem_univ _, hKU hp2⟩, ?_⟩
    simpa [g, hp1'] using hmaps (hKU hp2)
  obtain ⟨u, v, hu_open, _, hu0, hvK, huv⟩ :=
    generalized_tube_lemma isCompact_singleton hK hN_open hNK
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hu_open 0 (hu0 (mem_singleton 0))
  refine ⟨δ, hδ, fun x hx ε hε ↦ ?_⟩
  have hmem : (ε, x) ∈ N := huv (Set.mk_mem_prod (hball hε) (hvK hx))
  exact hmem.2

private lemma continuousOn_product_inner_toEuclideanLin
    {U : Set (EuclideanSpace ℝ (Fin d))} {K : Set (EuclideanSpace ℝ (Fin d))} {W : Set ℝ}
    {δ : ℝ} (hKU : K ⊆ U) (A : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (hA : ∀ i j, ContinuousOn (fun r ↦ A r i j) W)
    {rho η : EuclideanSpace ℝ (Fin d) → ℝ} (hrho : ContinuousOn rho U) (hη : ContinuousOn η U)
    (h_maps : ∀ p ∈ closedBall (0 : ℝ) δ ×ˢ K, rho p.2 + p.1 * η p.2 ∈ W)
    {v w : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hv : ContinuousOn v (closedBall (0 : ℝ) δ ×ˢ K))
    (hw : ContinuousOn w (closedBall (0 : ℝ) δ ×ˢ K)) :
    ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      ⟪Matrix.toEuclideanLin (A (rho p.2 + p.1 * η p.2)) (v p), w p⟫_ℝ)
      (closedBall (0 : ℝ) δ ×ˢ K) := by
  let X := EuclideanSpace ℝ (Fin d)
  let P : Set (ℝ × X) := closedBall (0 : ℝ) δ ×ˢ K
  have heq : (fun p : ℝ × X ↦
      ⟪Matrix.toEuclideanLin (A (rho p.2 + p.1 * η p.2)) (v p), w p⟫_ℝ) =
      fun p : ℝ × X ↦ ∑ i : Fin d, ∑ j : Fin d,
        A (rho p.2 + p.1 * η p.2) i j * (v p j * w p i) := by
    ext p
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [heq]
  have hr_cont : ContinuousOn (fun p : ℝ × X ↦ rho p.2 + p.1 * η p.2) P :=
    (hrho.comp continuousOn_snd (fun _ hp ↦ hKU (Set.mem_prod.mp hp).2)).add
      (continuousOn_fst.mul
        (hη.comp continuousOn_snd (fun _ hp ↦ hKU (Set.mem_prod.mp hp).2)))
  refine continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun j _ ↦ ?_
  exact ((hA i j).comp hr_cont h_maps).mul
    (((PiLp.continuous_apply 2 _ j).continuousOn.comp hv (fun _ _ ↦ mem_univ _)).mul
      ((PiLp.continuous_apply 2 _ i).continuousOn.comp hw (fun _ _ ↦ mem_univ _)))

private lemma isFiniteMeasure_euclideanSurface {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain Ω) :
    IsFiniteMeasure (TauCeti.PDE.euclideanSurfaceMeasure Ω) := by
  rw [isFiniteMeasure_iff]
  have hlt := TauCeti.PDE.euclideanSurfaceMeasure_frontier_lt_top_of_isBoundedLipschitzDomain hΩ
  simpa [TauCeti.PDE.euclideanSurfaceMeasure_univ, TauCeti.PDE.euclideanSurfaceMeasure_def,
    Measure.restrict_apply_univ] using hlt

private lemma integrable_mul_inner_outerUnitNormal
    {Ω U : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsBoundedLipschitzDomain Ω)
    (hΩU : closure Ω ⊆ U)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousOn f U)
    {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hφ : ContinuousOn φ U) :
    Integrable (fun y ↦ f y * ⟪φ y, outerUnitNormal Ω y⟫_ℝ)
      (TauCeti.PDE.euclideanSurfaceMeasure Ω) := by
  let X := EuclideanSpace ℝ (Fin d)
  let σ : Measure X := TauCeti.PDE.euclideanSurfaceMeasure Ω
  have : IsFiniteMeasure σ := isFiniteMeasure_euclideanSurface hΩ
  have hKc : IsCompact (closure Ω) :=
    isCompact_of_isClosed_isBounded isClosed_closure
      (isBoundedLipschitzDomain_iff.mp hΩ).1.closure
  have hKfr : IsCompact (frontier Ω) :=
    hKc.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hfrU : frontier Ω ⊆ U := frontier_subset_closure.trans hΩU
  have hσ_eq : σ.restrict (frontier Ω) = σ := by
    rw [show σ = (μHE[d - 1] : Measure X).restrict (frontier Ω) from
        TauCeti.PDE.euclideanSurfaceMeasure_def Ω,
      Measure.restrict_restrict isClosed_frontier.measurableSet, inter_self]
  have hf_m : AEStronglyMeasurable f σ := by
    rw [← hσ_eq]
    exact (hf.mono hfrU).aestronglyMeasurable isClosed_frontier.measurableSet
  have hφ_m : AEStronglyMeasurable φ σ := by
    rw [← hσ_eq]
    exact (hφ.mono hfrU).aestronglyMeasurable isClosed_frontier.measurableSet
  have hnb_m : AEStronglyMeasurable (TauCeti.outerNormalBorel volume (⊤ : Opens X) Ω) σ :=
    (TauCeti.measurable_outerNormalBorel (μ := volume) (Ω := (⊤ : Opens X))
      (s := Ω)).aestronglyMeasurable
  have hfr_ae : ∀ᵐ y ∂σ, y ∈ frontier Ω := by
    rw [show σ = (μHE[d - 1] : Measure X).restrict (frontier Ω) from
      TauCeti.PDE.euclideanSurfaceMeasure_def Ω]
    exact ae_restrict_mem isClosed_frontier.measurableSet
  have hrb_ae : ∀ᵐ y ∂σ, y ∈ TauCeti.reducedBoundary volume (⊤ : Opens X) Ω := by
    have hae1 : ∀ᵐ y ∂(μHE[d - 1] : Measure X),
        (y ∈ TauCeti.reducedBoundary volume (⊤ : Opens X) Ω ↔ y ∈ frontier Ω) := by
      simpa only [eventuallyEqSet_iff] using hΩ.reducedBoundary_ae_eq_frontier
    have hae2 : ∀ᵐ y ∂σ,
        (y ∈ TauCeti.reducedBoundary volume (⊤ : Opens X) Ω ↔ y ∈ frontier Ω) := by
      rw [show σ = (μHE[d - 1] : Measure X).restrict (frontier Ω) from
        TauCeti.PDE.euclideanSurfaceMeasure_def Ω]
      exact ae_restrict_of_ae hae1
    filter_upwards [hae2, hfr_ae] with y hy_iff hy_fr
    exact hy_iff.mpr hy_fr
  have hmeas : AEStronglyMeasurable (fun y ↦ f y * ⟪φ y, outerUnitNormal Ω y⟫_ℝ) σ := by
    refine (hf_m.mul (continuous_inner.comp_aestronglyMeasurable (hφ_m.prodMk hnb_m))).congr ?_
    filter_upwards [hrb_ae] with y hy
    dsimp only [Pi.mul_apply]
    rw [TauCeti.outerNormalBorel_of_mem hy, outerUnitNormal_def]
  obtain ⟨Cf, hCf⟩ := hKfr.exists_bound_of_continuousOn (hf.mono hfrU)
  obtain ⟨Cφ, hCφ⟩ := hKfr.exists_bound_of_continuousOn (hφ.mono hfrU)
  change Integrable (fun y ↦ f y * ⟪φ y, outerUnitNormal Ω y⟫_ℝ) σ
  rw [← Measure.restrict_univ (μ := σ)]
  refine (Measure.integrableOn_of_bounded (measure_ne_top σ univ) hmeas
    (M := max Cf 0 * max Cφ 0) ?_).integrable
  rw [Measure.restrict_univ]
  filter_upwards [hrb_ae, hfr_ae] with y hy_rb hy_fr
  have hn : ‖outerUnitNormal Ω y‖ = 1 := by
    rw [outerUnitNormal_def]; exact TauCeti.norm_outerNormal hy_rb
  calc ‖f y * ⟪φ y, outerUnitNormal Ω y⟫_ℝ‖
      = ‖f y‖ * ‖⟪φ y, outerUnitNormal Ω y⟫_ℝ‖ := norm_mul _ _
    _ ≤ ‖f y‖ * (‖φ y‖ * ‖outerUnitNormal Ω y‖) :=
        mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (norm_nonneg _)
    _ = ‖f y‖ * ‖φ y‖ := by rw [hn, mul_one]
    _ ≤ max Cf 0 * max Cφ 0 :=
        mul_le_mul ((hCf y hy_fr).trans (le_max_left _ _))
          ((hCφ y hy_fr).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _)

private lemma integrable_of_bounded_frontier
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsBoundedLipschitzDomain Ω)
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : AEStronglyMeasurable g (TauCeti.PDE.euclideanSurfaceMeasure Ω))
    {C : ℝ} (hbd : ∀ y ∈ frontier Ω, ‖g y‖ ≤ C) :
    Integrable g (TauCeti.PDE.euclideanSurfaceMeasure Ω) := by
  have : IsFiniteMeasure (TauCeti.PDE.euclideanSurfaceMeasure Ω) :=
    isFiniteMeasure_euclideanSurface hΩ
  have hfr_ae : ∀ᵐ y ∂TauCeti.PDE.euclideanSurfaceMeasure Ω, y ∈ frontier Ω := by
    rw [TauCeti.PDE.euclideanSurfaceMeasure_def]
    exact ae_restrict_mem isClosed_frontier.measurableSet
  rw [← Measure.restrict_univ (μ := TauCeti.PDE.euclideanSurfaceMeasure Ω)]
  refine (Measure.integrableOn_of_bounded
    (measure_ne_top (TauCeti.PDE.euclideanSurfaceMeasure Ω) univ) hg (M := C) ?_).integrable
  rw [Measure.restrict_univ]
  exact hfr_ae.mono hbd

private lemma hasDerivAt_inner_toEuclideanLin_comp
    {W : Set ℝ} (hW : IsOpen W)
    (A : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (hA : ∀ i j, ContDiffOn ℝ 1 (fun t ↦ A t i j) W)
    {r η ε : ℝ} (hr : r + ε * η ∈ W)
    (u v w : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt
      (fun s : ℝ ↦ ⟪Matrix.toEuclideanLin (A (r + s * η)) (u + s • v), w⟫_ℝ)
      (η * ⟪Matrix.toEuclideanLin
          (Matrix.of fun i j ↦ deriv (fun t ↦ A t i j) (r + ε * η)) (u + ε • v), w⟫_ℝ +
        ⟪Matrix.toEuclideanLin (A (r + ε * η)) v, w⟫_ℝ) ε := by
  have hsum_fn : (fun s : ℝ ↦ ⟪Matrix.toEuclideanLin (A (r + s * η)) (u + s • v), w⟫_ℝ) =
      fun s : ℝ ↦ ∑ i : Fin d, ∑ j : Fin d,
        A (r + s * η) i j * ((u j + s * v j) * w i) := by
    ext s
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hsum_fn]
  have hterm : ∀ i j : Fin d, HasDerivAt
      (fun s : ℝ ↦ A (r + s * η) i j * ((u j + s * v j) * w i))
      ((deriv (fun t ↦ A t i j) (r + ε * η) * η) * ((u j + ε * v j) * w i) +
        A (r + ε * η) i j * (v j * w i)) ε := fun i j ↦ by
    have hA_at : HasDerivAt (fun t : ℝ ↦ A t i j)
        (deriv (fun t ↦ A t i j) (r + ε * η)) (r + ε * η) :=
      ((hA i j).differentiableOn one_ne_zero (r + ε * η) hr).differentiableAt
        (hW.mem_nhds hr) |>.hasDerivAt
    have hr_at : HasDerivAt (fun s : ℝ ↦ r + s * η) η ε := by
      simpa [one_mul] using ((hasDerivAt_id ε).mul_const η).const_add r
    have hAcomp : HasDerivAt (fun s : ℝ ↦ A (r + s * η) i j)
        (deriv (fun t ↦ A t i j) (r + ε * η) * η) ε := by
      simpa only [Function.comp_def] using hA_at.comp ε hr_at
    have hlin : HasDerivAt (fun s : ℝ ↦ (u j + s * v j) * w i) (v j * w i) ε := by
      have hu : HasDerivAt (fun s : ℝ ↦ u j + s * v j) (v j) ε := by
        simpa [one_mul] using ((hasDerivAt_id ε).mul_const (v j)).const_add (u j)
      exact hu.mul_const (w i)
    exact hAcomp.mul hlin
  have htot := HasDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦
    HasDerivAt.sum fun j (_ : j ∈ Finset.univ) ↦ hterm i j
  convert htot using 1
  · ext s; simp
  · simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul]
    simp_rw [Finset.mul_sum, Finset.sum_add_distrib]
    congr 1 <;>
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma hasGradientAt_add_smul {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (c : ℝ) :
    HasGradientAt (f + c • g) (∇ f x + c • ∇ g x) x := by
  rw [HasGradientAt, HasGradientAtFilter, map_add, map_smul]
  exact hf.hasGradientAt.hasFDerivAt.add (hg.hasGradientAt.hasFDerivAt.const_smul c)

private lemma hasDerivAt_integral_bulkPerturb_rho (M : DiffusiveMedium d) (hM : IsDiffusiveMedium M)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hΩU : closure M.domain ⊆ U)
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (rho F η : EuclideanSpace ℝ (Fin d) → ℝ)
    (hE : ContinuousOn E U) (hrho : ContDiffOn ℝ 1 rho U)
    (hmaps : MapsTo rho U M.densityRange)
    (hF : ContDiffOn ℝ 2 F U) (hη : ContDiffOn ℝ 1 η U) :
    HasDerivAt (fun ε : ℝ ↦ bulkHamiltonian M E (rho + ε • η) F)
      (∫ x in M.domain,
        -(η x * ⟪Matrix.toEuclideanLin (diffusivityDeriv M (rho x)) (∇ rho x), ∇ F x⟫_ℝ +
            ⟪Matrix.toEuclideanLin (M.diffusivity (rho x)) (∇ η x), ∇ F x⟫_ℝ) +
          η x * ⟪Matrix.toEuclideanLin (mobilityDeriv M (rho x)) (E x + ∇ F x), ∇ F x⟫_ℝ)
      0 := by
  let X := EuclideanSpace ℝ (Fin d)
  let hΩ := hM.isBoundedLipschitzDomain
  have hKc := hM.isCompact_closure_domain
  obtain ⟨δ₁, hδ₁, hδ₁_maps⟩ := exists_ball_mapsTo_of_isCompact hU hKc hΩU hM.isOpen_densityRange
    hrho.continuousOn hη.continuousOn hmaps
  let δ : ℝ := δ₁ / 2
  have hδ : 0 < δ := half_pos hδ₁
  have hδ_maps : ∀ p ∈ closedBall (0 : ℝ) δ ×ˢ closure M.domain,
      rho p.2 + p.1 * η p.2 ∈ M.densityRange := fun p hp ↦ by
    have hε' : p.1 ∈ ball (0 : ℝ) δ₁ := by
      have hp1 := hp.1
      rw [mem_closedBall, Real.dist_eq, sub_zero] at hp1
      rw [mem_ball, Real.dist_eq, sub_zero]
      exact hp1.trans_lt (half_lt_self hδ₁)
    exact hδ₁_maps p.2 hp.2 p.1 hε'
  let Φ : ℝ → X → ℝ := fun ε x ↦
    -⟪Matrix.toEuclideanLin (M.diffusivity ((rho + ε • η) x)) (∇ (rho + ε • η) x), ∇ F x⟫_ℝ +
      ⟪Matrix.toEuclideanLin (M.mobility ((rho + ε • η) x)) (E x + ∇ F x), ∇ F x⟫_ℝ
  let Φ' : ℝ → X → ℝ := fun ε x ↦
    -(η x * ⟪Matrix.toEuclideanLin (diffusivityDeriv M (rho x + ε * η x))
          (∇ rho x + ε • ∇ η x), ∇ F x⟫_ℝ +
        ⟪Matrix.toEuclideanLin (M.diffusivity (rho x + ε * η x)) (∇ η x), ∇ F x⟫_ℝ) +
      η x * ⟪Matrix.toEuclideanLin (mobilityDeriv M (rho x + ε * η x))
        (E x + ∇ F x), ∇ F x⟫_ℝ
  have hgρ_c : ContinuousOn (∇ rho) U := continuousOn_gradient_of_contDiffOn_one hU hrho
  have hgη_c : ContinuousOn (∇ η) U := continuousOn_gradient_of_contDiffOn_one hU hη
  have hgF_c : ContinuousOn (∇ F) U := (contDiffOn_gradient_of_isOpen hU hF).continuousOn
  let Kprod : Set (ℝ × X) := closedBall (0 : ℝ) δ ×ˢ closure M.domain
  have hKprod : IsCompact Kprod := (isCompact_closedBall 0 δ).prod hKc
  have hη_K : ContinuousOn (fun p : ℝ × X ↦ η p.2) Kprod :=
    hη.continuousOn.comp continuousOn_snd (fun _ hp ↦ hΩU (Set.mem_prod.mp hp).2)
  have hgF_K : ContinuousOn (fun p : ℝ × X ↦ ∇ F p.2) Kprod :=
    hgF_c.comp continuousOn_snd (fun _ hp ↦ hΩU (Set.mem_prod.mp hp).2)
  have hgη_K : ContinuousOn (fun p : ℝ × X ↦ ∇ η p.2) Kprod :=
    hgη_c.comp continuousOn_snd (fun _ hp ↦ hΩU (Set.mem_prod.mp hp).2)
  have hgρ_K : ContinuousOn (fun p : ℝ × X ↦ ∇ rho p.2 + p.1 • ∇ η p.2) Kprod :=
    (hgρ_c.comp continuousOn_snd (fun _ hp ↦ hΩU (Set.mem_prod.mp hp).2)).add
      (continuousOn_fst.smul hgη_K)
  have hEF_K : ContinuousOn (fun p : ℝ × X ↦ E p.2 + ∇ F p.2) Kprod :=
    (hE.comp continuousOn_snd (fun _ hp ↦ hΩU (Set.mem_prod.mp hp).2)).add hgF_K
  have hcoord := fun (A : ℝ → Matrix (Fin d) (Fin d) ℝ)
      (hA : ∀ i j, ContinuousOn (fun r ↦ A r i j) M.densityRange)
      (v w : ℝ × X → X) (hv : ContinuousOn v Kprod) (hw : ContinuousOn w Kprod) ↦
    continuousOn_product_inner_toEuclideanLin hΩU A hA hrho.continuousOn hη.continuousOn
      hδ_maps hv hw
  have hΦ'_cont : ContinuousOn (fun p : ℝ × X ↦ Φ' p.1 p.2) Kprod := by
    have hc1 := hη_K.mul (hcoord (diffusivityDeriv M) (fun i j ↦ by
      simp_rw [diffusivityDeriv_apply]
      exact continuousOn_entryDeriv_of_isOpen hM.isOpen_densityRange
        (hM.contDiffOn_diffusivity i j)) _ _ hgρ_K hgF_K)
    have hc2 := hcoord M.diffusivity
      (fun i j ↦ (hM.contDiffOn_diffusivity i j).continuousOn) _ _ hgη_K hgF_K
    have hc3 := hη_K.mul (hcoord (mobilityDeriv M) (fun i j ↦ by
      simp_rw [mobilityDeriv_apply]
      exact continuousOn_entryDeriv_of_isOpen hM.isOpen_densityRange
        (hM.contDiffOn_mobility i j)) _ _ hEF_K hgF_K)
    exact (hc1.add hc2).neg.add hc3
  obtain ⟨C, hC⟩ := hKprod.exists_bound_of_continuousOn hΦ'_cont
  have hΦ_meas : ∀ᶠ ε in 𝓝 (0 : ℝ),
      AEStronglyMeasurable (Φ ε) (volume.restrict M.domain) := by
    filter_upwards [ball_mem_nhds 0 hδ] with ε hε
    have heq : EqOn (Φ ε) (fun x ↦
        -⟪Matrix.toEuclideanLin (M.diffusivity (rho x + ε * η x)) (∇ rho x + ε • ∇ η x),
            ∇ F x⟫_ℝ +
          ⟪Matrix.toEuclideanLin (M.mobility (rho x + ε * η x)) (E x + ∇ F x),
            ∇ F x⟫_ℝ) M.domain := fun x hx ↦ by
      have hxU : x ∈ U := hΩU (subset_closure hx)
      have hρx : DifferentiableAt ℝ rho x :=
        (hrho.differentiableOn one_ne_zero x hxU).differentiableAt (hU.mem_nhds hxU)
      have hηx : DifferentiableAt ℝ η x :=
        (hη.differentiableOn one_ne_zero x hxU).differentiableAt (hU.mem_nhds hxU)
      have hga : HasGradientAt (rho + ε • η) (∇ rho x + ε • ∇ η x) x :=
        hasGradientAt_add_smul hρx hηx ε
      simp only [Φ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hga.gradient]
    have hD_c := (hcoord M.diffusivity
      (fun i j ↦ (hM.contDiffOn_diffusivity i j).continuousOn) _ _ hgρ_K hgF_K).comp
        (continuousOn_const.prodMk continuousOn_id) (fun x hx ↦ ⟨ball_subset_closedBall hε, hx⟩)
    have hS_c := (hcoord M.mobility
      (fun i j ↦ (hM.contDiffOn_mobility i j).continuousOn) _ _ hEF_K hgF_K).comp
        (continuousOn_const.prodMk continuousOn_id) (fun x hx ↦ ⟨ball_subset_closedBall hε, hx⟩)
    exact ((hD_c.neg.add hS_c).mono subset_closure |>.aestronglyMeasurable
      hΩ.isOpen.measurableSet).congr
        ((ae_restrict_iff' hΩ.isOpen.measurableSet).mpr (Eventually.of_forall fun x hx ↦
          (heq hx).symm))
  have hΦ_int0 : IntegrableOn (Φ 0) M.domain := by
    have h0_cont : ContinuousOn (Φ 0) (closure M.domain) := by
      have heq : EqOn (Φ 0) (fun x ↦
          -⟪Matrix.toEuclideanLin (M.diffusivity (rho x + 0 * η x)) (∇ rho x + (0 : ℝ) • ∇ η x),
              ∇ F x⟫_ℝ +
            ⟪Matrix.toEuclideanLin (M.mobility (rho x + 0 * η x)) (E x + ∇ F x),
              ∇ F x⟫_ℝ) (closure M.domain) := fun x _ ↦ by
        simp [Φ]
      have hD_c := (hcoord M.diffusivity
        (fun i j ↦ (hM.contDiffOn_diffusivity i j).continuousOn) _ _ hgρ_K hgF_K).comp
          (continuousOn_const.prodMk continuousOn_id)
          (fun x hx ↦ ⟨mem_closedBall_self hδ.le, hx⟩)
      have hS_c := (hcoord M.mobility
        (fun i j ↦ (hM.contDiffOn_mobility i j).continuousOn) _ _ hEF_K hgF_K).comp
          (continuousOn_const.prodMk continuousOn_id)
          (fun x hx ↦ ⟨mem_closedBall_self hδ.le, hx⟩)
      exact (hD_c.neg.add hS_c).congr (fun x hx ↦ heq hx)
    exact (h0_cont.integrableOn_compact hKc).mono_set subset_closure
  have hΦ'_meas : AEStronglyMeasurable (Φ' 0) (volume.restrict M.domain) :=
    ((hΦ'_cont.comp (continuousOn_const.prodMk continuousOn_id)
      (fun x hx ↦ ⟨mem_closedBall_self hδ.le, hx⟩)).mono subset_closure).aestronglyMeasurable
      hΩ.isOpen.measurableSet
  have hbd : ∀ᵐ x ∂(volume.restrict M.domain), ∀ ε ∈ ball (0 : ℝ) δ, ‖Φ' ε x‖ ≤ C := by
    filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet] with x hx ε hε
    exact hC (ε, x) ⟨ball_subset_closedBall hε, subset_closure hx⟩
  have hdiff : ∀ᵐ x ∂(volume.restrict M.domain), ∀ ε ∈ ball (0 : ℝ) δ,
      HasDerivAt (fun s ↦ Φ s x) (Φ' ε x) ε := by
    filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet] with x hx ε hε
    have hxU : x ∈ U := hΩU (subset_closure hx)
    have hr_in : rho x + ε * η x ∈ M.densityRange :=
      hδ_maps (ε, x) ⟨ball_subset_closedBall hε, subset_closure hx⟩
    have hρx : DifferentiableAt ℝ rho x :=
      (hrho.differentiableOn one_ne_zero x hxU).differentiableAt (hU.mem_nhds hxU)
    have hηx : DifferentiableAt ℝ η x :=
      (hη.differentiableOn one_ne_zero x hxU).differentiableAt (hU.mem_nhds hxU)
    have hgrad : ∀ s : ℝ, ∇ (rho + s • η) x = ∇ rho x + s • ∇ η x := fun s ↦
      (hasGradientAt_add_smul hρx hηx s).gradient
    have hfun : (fun s : ℝ ↦ Φ s x) = fun s : ℝ ↦
        -⟪Matrix.toEuclideanLin (M.diffusivity (rho x + s * η x))
            (∇ rho x + s • ∇ η x), ∇ F x⟫_ℝ +
          ⟪Matrix.toEuclideanLin (M.mobility (rho x + s * η x))
            (E x + ∇ F x + s • (0 : X)), ∇ F x⟫_ℝ := by
      ext s; simp only [Φ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hgrad s, smul_zero, add_zero]
    rw [hfun]
    have hd1 := (hasDerivAt_inner_toEuclideanLin_comp hM.isOpen_densityRange M.diffusivity
      hM.contDiffOn_diffusivity hr_in (∇ rho x) (∇ η x) (∇ F x)).neg
    have hd2 := hasDerivAt_inner_toEuclideanLin_comp hM.isOpen_densityRange M.mobility
      hM.contDiffOn_mobility hr_in (E x + ∇ F x) 0 (∇ F x)
    have hdD : ∀ r : ℝ, (Matrix.of fun i j ↦ deriv (fun t ↦ M.diffusivity t i j) r) =
        diffusivityDeriv M r := fun r ↦ by ext i j; simp
    have hdM : ∀ r : ℝ, (Matrix.of fun i j ↦ deriv (fun t ↦ M.mobility t i j) r) =
        mobilityDeriv M r := fun r ↦ by ext i j; simp
    convert hd1.add hd2 using 1
    simp only [Φ', hdD, hdM, smul_zero, add_zero, map_zero, inner_zero_left]
  have : IsFiniteMeasure (volume.restrict M.domain) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (isBoundedLipschitzDomain_iff.mp hΩ).1.measure_lt_top⟩
  have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds 0 hδ)
    hΦ_meas hΦ_int0 hΦ'_meas hbd (integrable_const C) hdiff).2
  have hbulk_eq : (fun ε : ℝ ↦ bulkHamiltonian M E (rho + ε • η) F) =
      fun ε : ℝ ↦ ∫ x in M.domain, Φ ε x :=
    rfl
  rw [hbulk_eq]
  convert hderiv using 1
  refine setIntegral_congr_fun hΩ.isOpen.measurableSet fun x _ ↦ ?_
  simp [Φ']

end CalculusHelpers

/-! ### 3. Gâteaux Derivatives Along `F` and `ρ` -/

section Variations

variable {d : ℕ}

/-- **Bulk $F$-variation:** Gâteaux derivative of `ℋ^{bulk}_E(ρ, F)` along `ψ`. -/
theorem hasDerivAt_bulkHamiltonian_add_smul_right (M : DiffusiveMedium d) (hM : IsDiffusiveMedium M)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hΩU : closure M.domain ⊆ U)
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (rho F ψ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hE : ContDiffOn ℝ 1 E U) (hrho : ContDiffOn ℝ 2 rho U)
    (hmaps : MapsTo rho U M.densityRange)
    (hF : ContDiffOn ℝ 2 F U) (hψ : ContDiffOn ℝ 1 ψ U) :
    HasDerivAt (fun ε : ℝ ↦ bulkHamiltonian M E rho (F + ε • ψ))
      ((∫ x in M.domain, ψ x * bulkHamiltonianDerivF M E rho F x) +
        ∫ y, ψ y * ⟪current M E rho y +
            (2 : ℝ) • Matrix.toEuclideanLin (M.mobility (rho y)) (∇ F y),
          outerUnitNormal M.domain y⟫_ℝ
          ∂TauCeti.PDE.euclideanSurfaceMeasure M.domain) 0 := by
  let X := EuclideanSpace ℝ (Fin d)
  let hΩ := hM.isBoundedLipschitzDomain
  have hKc := hM.isCompact_closure_domain
  let φ : X → X :=
    fun x ↦ current M E rho x + (2 : ℝ) • Matrix.toEuclideanLin (M.mobility (rho x)) (∇ F x)
  have hrho1 : ContDiffOn ℝ 1 rho U := hrho.of_le (by norm_num)
  have hcur : ContDiffOn ℝ 1 (current M E rho) U := contDiffOn_current M hM hU hE hrho hmaps
  have hgF : ContDiffOn ℝ 1 (∇ F) U := contDiffOn_gradient_of_isOpen hU hF
  have hgρ_c : ContinuousOn (∇ rho) U := (contDiffOn_gradient_of_isOpen hU hrho).continuousOn
  have hgF_c : ContinuousOn (∇ F) U := hgF.continuousOn
  have hgψ_c : ContinuousOn (∇ ψ) U := continuousOn_gradient_of_contDiffOn_one hU hψ
  have hφ : ContDiffOn ℝ 1 φ U := by
    have hS : ContDiffOn ℝ 1 (fun x ↦ Matrix.toEuclideanLin (M.mobility (rho x)) (∇ F x)) U :=
      contDiffOn_toEuclideanLin_comp M.mobility hM.contDiffOn_mobility hrho1 hmaps hgF
    exact hcur.add (hS.const_smul (2 : ℝ))
  let f0 : X → ℝ := fun x ↦
    -⟪Matrix.toEuclideanLin (M.diffusivity (rho x)) (∇ rho x), ∇ F x⟫_ℝ +
      ⟪Matrix.toEuclideanLin (M.mobility (rho x)) (E x + ∇ F x), ∇ F x⟫_ℝ
  let f1 : X → ℝ := fun x ↦ ⟪∇ ψ x, φ x⟫_ℝ
  let f2 : X → ℝ := fun x ↦ ⟪Matrix.toEuclideanLin (M.mobility (rho x)) (∇ ψ x), ∇ ψ x⟫_ℝ
  have hDcont := continuousOn_toEuclideanLin_comp M.diffusivity
    (fun i j ↦ (hM.contDiffOn_diffusivity i j).continuousOn) hrho1.continuousOn hmaps hgρ_c
  have hS_EF := continuousOn_toEuclideanLin_comp M.mobility
    (fun i j ↦ (hM.contDiffOn_mobility i j).continuousOn) hrho1.continuousOn hmaps
    (hE.continuousOn.add hgF_c)
  have hS_ψ := continuousOn_toEuclideanLin_comp M.mobility
    (fun i j ↦ (hM.contDiffOn_mobility i j).continuousOn) hrho1.continuousOn hmaps hgψ_c
  have hf0_int : IntegrableOn f0 M.domain :=
    (((continuous_inner.comp_continuousOn (hDcont.prodMk hgF_c)).neg.add
      (continuous_inner.comp_continuousOn (hS_EF.prodMk hgF_c))).mono hΩU).integrableOn_compact
        hKc |>.mono_set subset_closure
  have hf1_int : IntegrableOn f1 M.domain :=
    ((continuous_inner.comp_continuousOn (hgψ_c.prodMk hφ.continuousOn)).mono
      hΩU).integrableOn_compact hKc |>.mono_set subset_closure
  have hf2_int : IntegrableOn f2 M.domain :=
    ((continuous_inner.comp_continuousOn (hS_ψ.prodMk hgψ_c)).mono hΩU).integrableOn_compact
      hKc |>.mono_set subset_closure
  have hpoly : ∀ ε : ℝ, bulkHamiltonian M E rho (F + ε • ψ) =
      (∫ x in M.domain, f0 x) + ε * (∫ x in M.domain, f1 x) +
        ε ^ 2 * (∫ x in M.domain, f2 x) := fun ε ↦ by
    have hpt : EqOn (fun x ↦
        -⟪Matrix.toEuclideanLin (M.diffusivity (rho x)) (∇ rho x), ∇ (F + ε • ψ) x⟫_ℝ +
          ⟪Matrix.toEuclideanLin (M.mobility (rho x)) (E x + ∇ (F + ε • ψ) x),
            ∇ (F + ε • ψ) x⟫_ℝ)
        (fun x ↦ f0 x + ε * f1 x + ε ^ 2 * f2 x) M.domain := fun x hx ↦ by
      have hxU : x ∈ U := hΩU (subset_closure hx)
      have hFx : DifferentiableAt ℝ F x :=
        (hF.differentiableOn (by norm_num) x hxU).differentiableAt (hU.mem_nhds hxU)
      have hψx : DifferentiableAt ℝ ψ x :=
        (hψ.differentiableOn one_ne_zero x hxU).differentiableAt (hU.mem_nhds hxU)
      have hga : HasGradientAt (F + ε • ψ) (∇ F x + ε • ∇ ψ x) x :=
        hasGradientAt_add_smul hFx hψx ε
      have hHerm : (M.mobility (rho x)).IsHermitian :=
        (hM.posDef_mobility (hmaps hxU)).isHermitian
      have hsymm : ⟪Matrix.toEuclideanLin (M.mobility (rho x)) (∇ ψ x), ∇ F x⟫_ℝ =
          ⟪Matrix.toEuclideanLin (M.mobility (rho x)) (∇ F x), ∇ ψ x⟫_ℝ := by
        rw [inner_toEuclideanLin_comm hHerm, real_inner_comm]
      dsimp only
      rw [hga.gradient]
      dsimp only [f0, f1, f2, φ]
      simp only [current_apply, map_add, map_smul, inner_add_left, inner_add_right,
        inner_neg_right, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial, hsymm]
      rw [real_inner_comm (∇ ψ x) (Matrix.toEuclideanLin (M.diffusivity (rho x)) (∇ rho x)),
        real_inner_comm (∇ ψ x) (Matrix.toEuclideanLin (M.mobility (rho x)) (E x)),
        real_inner_comm (∇ ψ x) (Matrix.toEuclideanLin (M.mobility (rho x)) (∇ F x))]
      ring
    rw [bulkHamiltonian_def, setIntegral_congr_fun hΩ.isOpen.measurableSet hpt]
    have h1 := integral_add (hf0_int.add (hf1_int.const_mul ε)) (hf2_int.const_mul (ε ^ 2))
    have h2 := integral_add hf0_int (hf1_int.const_mul ε)
    dsimp only [Pi.add_apply] at h1
    rw [h1, h2, integral_const_mul, integral_const_mul]
  have hderiv_poly : HasDerivAt
      (fun ε : ℝ ↦ (∫ x in M.domain, f0 x) + ε * (∫ x in M.domain, f1 x) +
        ε ^ 2 * (∫ x in M.domain, f2 x)) (∫ x in M.domain, f1 x) 0 := by
    have h1 : HasDerivAt (fun ε : ℝ ↦ (∫ x in M.domain, f0 x) + ε * (∫ x in M.domain, f1 x))
        (∫ x in M.domain, f1 x) 0 := by
      simpa [one_mul] using
        ((hasDerivAt_id (0 : ℝ)).mul_const (∫ x in M.domain, f1 x)).const_add
          (∫ x in M.domain, f0 x)
    have h2 : HasDerivAt (fun ε : ℝ ↦ ε ^ 2 * (∫ x in M.domain, f2 x)) 0 0 := by
      simpa using ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (∫ x in M.domain, f2 x))
    convert h1.add h2 using 1
    simp
  have hgg := hΩ.integral_inner_gradient_add_mul_trace_eq_surface hU hΩU hψ hφ
  have hdiv_int : IntegrableOn (fun x ↦ ψ x * divergence φ x) M.domain :=
    ((hψ.continuousOn.mul (continuousOn_trace_fderiv_of_contDiffOn hU hφ)).mono
      hΩU).integrableOn_compact hKc |>.mono_set subset_closure
  have hf1_eq : (∫ x in M.domain, f1 x) =
      (∫ x in M.domain, ψ x * bulkHamiltonianDerivF M E rho F x) +
        ∫ y, ψ y * ⟪φ y, outerUnitNormal M.domain y⟫_ℝ
          ∂TauCeti.PDE.euclideanSurfaceMeasure M.domain := by
    have heq_f : (∫ x in M.domain, ψ x * bulkHamiltonianDerivF M E rho F x) =
        -(∫ x in M.domain, ψ x * divergence φ x) := by
      rw [← integral_neg]
      refine setIntegral_congr_fun hΩ.isOpen.measurableSet fun x _ ↦ ?_
      rw [bulkHamiltonianDerivF_def]
      dsimp only [φ]
      ring
    rw [heq_f]
    have hgg' : (∫ x in M.domain, f1 x) + (∫ x in M.domain, ψ x * divergence φ x) =
        ∫ y, ψ y * ⟪φ y, outerUnitNormal M.domain y⟫_ℝ
          ∂TauCeti.PDE.euclideanSurfaceMeasure M.domain := by
      simpa only [f1, divergence_def, outerUnitNormal_def] using hgg
    linarith [hgg']
  rw [← hf1_eq]
  simpa only [hpoly] using hderiv_poly

/-- **Total $F$-variation:** Gâteaux derivative of the total Hamiltonian `ℋ_{E, λ}(ρ, F)` along
`ψ`, combining the bulk divergence/current term with the boundary derivative `δℋ^{bd}_λ / δF`. -/
theorem hasDerivAt_hamiltonian_add_smul_right (M : DiffusiveMedium d) (hM : IsDiffusiveMedium M)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hΩU : closure M.domain ⊆ U)
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (lam rho F ψ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hE : ContDiffOn ℝ 1 E U) (hrho : ContDiffOn ℝ 2 rho U)
    (hmaps : MapsTo rho U M.densityRange)
    (hF : ContDiffOn ℝ 2 F U) (hψ : ContDiffOn ℝ 1 ψ U)
    {δ : ℝ} (hδ : 0 < δ)
    (h_int : ∀ y ∈ frontier M.domain, ∀ ε ∈ ball (0 : ℝ) δ,
      IsFiniteMeasure (M.bdJumpMeasure (lam y) (rho y)) ∧
      ∃ pLo pHi : ℝ, pLo < F y + ε * ψ y ∧ F y + ε * ψ y < pHi ∧
        Integrable (fun x : ℝ ↦ Real.exp (pLo * x)) (M.bdJumpMeasure (lam y) (rho y)) ∧
        Integrable (fun x : ℝ ↦ Real.exp (pHi * x)) (M.bdJumpMeasure (lam y) (rho y)))
    (h_meas : ∀ᶠ ε in 𝓝 (0 : ℝ), AEStronglyMeasurable
      (fun y ↦ bdMoment M (lam y) (rho y) ((F + ε • ψ) y) * M.kappa y)
      (TauCeti.PDE.euclideanSurfaceMeasure M.domain))
    (h_int0 : Integrable (fun y ↦ bdMoment M (lam y) (rho y) (F y) * M.kappa y)
      (TauCeti.PDE.euclideanSurfaceMeasure M.domain))
    (h_meas' : AEStronglyMeasurable
      (fun y ↦ ψ y * bdHamiltonianDerivF M lam rho F y)
      (TauCeti.PDE.euclideanSurfaceMeasure M.domain))
    {C : ℝ} (hbound : ∀ y ∈ frontier M.domain, ∀ ε ∈ ball (0 : ℝ) δ,
      ‖ψ y * bdHamiltonianDerivF M lam rho (F + ε • ψ) y‖ ≤ C) :
    HasDerivAt (fun ε : ℝ ↦ hamiltonian M E lam rho (F + ε • ψ))
      ((∫ x in M.domain, ψ x * bulkHamiltonianDerivF M E rho F x) +
        ∫ y, ψ y * (⟪current M E rho y +
            (2 : ℝ) • Matrix.toEuclideanLin (M.mobility (rho y)) (∇ F y),
          outerUnitNormal M.domain y⟫_ℝ + bdHamiltonianDerivF M lam rho F y)
          ∂TauCeti.PDE.euclideanSurfaceMeasure M.domain) 0 := by
  let hΩ := hM.isBoundedLipschitzDomain
  have hbulk := hasDerivAt_bulkHamiltonian_add_smul_right M hM hU hΩU E rho F ψ hE hrho hmaps
    hF hψ
  have hbd := hasDerivAt_bdHamiltonian_add_smul_right M hΩ lam rho F ψ hδ h_int h_meas h_int0
    h_meas' hbound
  have hcur : ContDiffOn ℝ 1 (current M E rho) U := contDiffOn_current M hM hU hE hrho hmaps
  have hgF : ContDiffOn ℝ 1 (∇ F) U := contDiffOn_gradient_of_isOpen hU hF
  have hφ_c : ContinuousOn
      (fun y ↦ current M E rho y +
        (2 : ℝ) • Matrix.toEuclideanLin (M.mobility (rho y)) (∇ F y)) U := by
    have hS : ContDiffOn ℝ 1 (fun x ↦ Matrix.toEuclideanLin (M.mobility (rho x)) (∇ F x)) U :=
      contDiffOn_toEuclideanLin_comp M.mobility hM.contDiffOn_mobility
        (hrho.of_le (by norm_num)) hmaps hgF
    exact (hcur.add (hS.const_smul (2 : ℝ))).continuousOn
  have hi1 : Integrable
      (fun y ↦ ψ y * ⟪current M E rho y +
          (2 : ℝ) • Matrix.toEuclideanLin (M.mobility (rho y)) (∇ F y),
        outerUnitNormal M.domain y⟫_ℝ)
      (TauCeti.PDE.euclideanSurfaceMeasure M.domain) :=
    integrable_mul_inner_outerUnitNormal hΩ hΩU hψ.continuousOn hφ_c
  have hi2 : Integrable (fun y ↦ ψ y * bdHamiltonianDerivF M lam rho F y)
      (TauCeti.PDE.euclideanSurfaceMeasure M.domain) :=
    integrable_of_bounded_frontier hΩ h_meas' fun y hy ↦ by
      simpa only [zero_smul, add_zero] using hbound y hy 0 (mem_ball_self hδ)
  have hsum : (fun ε : ℝ ↦ hamiltonian M E lam rho (F + ε • ψ)) =
      fun ε : ℝ ↦ bulkHamiltonian M E rho (F + ε • ψ) + bdHamiltonian M lam rho (F + ε • ψ) :=
    rfl
  rw [hsum]
  convert hbulk.add hbd using 1
  rw [add_assoc, ← integral_add hi1 hi2]
  simp_rw [mul_add]

/-- **Bulk $ρ$-variation:** Gâteaux derivative of `ℋ^{bulk}_E(ρ, F)` along `η`. -/
theorem hasDerivAt_bulkHamiltonian_add_smul_left (M : DiffusiveMedium d) (hM : IsDiffusiveMedium M)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hΩU : closure M.domain ⊆ U)
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (rho F η : EuclideanSpace ℝ (Fin d) → ℝ)
    (hE : ContinuousOn E U) (hrho : ContDiffOn ℝ 1 rho U)
    (hmaps : MapsTo rho U M.densityRange)
    (hF : ContDiffOn ℝ 2 F U) (hη : ContDiffOn ℝ 1 η U) :
    HasDerivAt (fun ε : ℝ ↦ bulkHamiltonian M E (rho + ε • η) F)
      ((∫ x in M.domain, η x * bulkHamiltonianDerivRho M E rho F x) -
        ∫ y, η y * ⟪Matrix.toEuclideanLin (M.diffusivity (rho y)) (∇ F y),
            outerUnitNormal M.domain y⟫_ℝ
          ∂TauCeti.PDE.euclideanSurfaceMeasure M.domain) 0 := by
  let X := EuclideanSpace ℝ (Fin d)
  let hΩ := hM.isBoundedLipschitzDomain
  have hKc := hM.isCompact_closure_domain
  have hderiv := hasDerivAt_integral_bulkPerturb_rho M hM hU hΩU E rho F η hE hrho hmaps hF hη
  have hgF : ContDiffOn ℝ 1 (∇ F) U := contDiffOn_gradient_of_isOpen hU hF
  have hgρ_c : ContinuousOn (∇ rho) U := continuousOn_gradient_of_contDiffOn_one hU hrho
  have hgη_c : ContinuousOn (∇ η) U := continuousOn_gradient_of_contDiffOn_one hU hη
  have hgF_c : ContinuousOn (∇ F) U := hgF.continuousOn
  let w : X → X := fun x ↦ Matrix.toEuclideanLin (M.diffusivity (rho x)) (∇ F x)
  have hw_cd : ContDiffOn ℝ 1 w U :=
    contDiffOn_toEuclideanLin_comp M.diffusivity hM.contDiffOn_diffusivity hrho hmaps hgF
  have hgg := hΩ.integral_inner_gradient_add_mul_trace_eq_surface hU hΩU hη hw_cd
  let t1 : X → ℝ := fun x ↦ η x * ⟪Matrix.toEuclideanLin (diffusivityDeriv M (rho x))
    (∇ rho x), ∇ F x⟫_ℝ
  let t2 : X → ℝ := fun x ↦ ⟪Matrix.toEuclideanLin (M.diffusivity (rho x)) (∇ η x), ∇ F x⟫_ℝ
  let t3 : X → ℝ := fun x ↦ η x * ⟪Matrix.toEuclideanLin (mobilityDeriv M (rho x))
    (E x + ∇ F x), ∇ F x⟫_ℝ
  let th : X → ℝ := fun x ↦ η x * hessianTrace (M.diffusivity (rho x)) F x
  have ht1_int : IntegrableOn t1 M.domain := by
    have hc := continuousOn_toEuclideanLin_comp (diffusivityDeriv M) (fun i j ↦ by
      simp_rw [diffusivityDeriv_apply]
      exact continuousOn_entryDeriv_of_isOpen hM.isOpen_densityRange
        (hM.contDiffOn_diffusivity i j)) hrho.continuousOn hmaps hgρ_c
    exact ((hη.continuousOn.mul (continuous_inner.comp_continuousOn (hc.prodMk hgF_c))).mono
      hΩU).integrableOn_compact hKc |>.mono_set subset_closure
  have ht2_int : IntegrableOn t2 M.domain := by
    have hc := continuousOn_toEuclideanLin_comp M.diffusivity
      (fun i j ↦ (hM.contDiffOn_diffusivity i j).continuousOn) hrho.continuousOn hmaps hgη_c
    exact ((continuous_inner.comp_continuousOn (hc.prodMk hgF_c)).mono
      hΩU).integrableOn_compact hKc |>.mono_set subset_closure
  have ht3_int : IntegrableOn t3 M.domain := by
    have hc := continuousOn_toEuclideanLin_comp (mobilityDeriv M) (fun i j ↦ by
      simp_rw [mobilityDeriv_apply]
      exact continuousOn_entryDeriv_of_isOpen hM.isOpen_densityRange
        (hM.contDiffOn_mobility i j)) hrho.continuousOn hmaps (hE.add hgF_c)
    exact ((hη.continuousOn.mul (continuous_inner.comp_continuousOn (hc.prodMk hgF_c))).mono
      hΩU).integrableOn_compact hKc |>.mono_set subset_closure
  have hΦ'0_eq : (∫ x in M.domain, -(t1 x + t2 x) + t3 x) =
      -(∫ x in M.domain, t1 x) - (∫ x in M.domain, t2 x) + (∫ x in M.domain, t3 x) := by
    have h1 := integral_add (ht1_int.add ht2_int).neg ht3_int
    have h2 := integral_add ht1_int ht2_int
    dsimp only [Pi.add_apply, Pi.neg_apply] at h1
    rw [h1, integral_neg, h2]
    ring
  have ht2_eq : (∫ x in M.domain, t2 x) = ∫ x in M.domain, ⟪∇ η x, w x⟫_ℝ := by
    refine setIntegral_congr_fun hΩ.isOpen.measurableSet fun x hx ↦ ?_
    have hHerm : (M.diffusivity (rho x)).IsHermitian :=
      (hM.posDef_diffusivity (hmaps (hΩU (subset_closure hx)))).isHermitian
    exact inner_toEuclideanLin_comm hHerm (∇ η x) (∇ F x)
  have hdiv_int : IntegrableOn
      (fun x ↦ η x * LinearMap.trace ℝ X (fderiv ℝ w x : X →ₗ[ℝ] X)) M.domain :=
    ((hη.continuousOn.mul (continuousOn_trace_fderiv_of_contDiffOn hU hw_cd)).mono
      hΩU).integrableOn_compact hKc |>.mono_set subset_closure
  have hpt : EqOn (fun x ↦ η x * LinearMap.trace ℝ X (fderiv ℝ w x : X →ₗ[ℝ] X))
      (fun x ↦ t1 x + th x) M.domain := fun x hx ↦ by
    change η x * divergence w x = _
    rw [divergence_diffusivity_grad M hM hU hrho hmaps hF (hΩU (subset_closure hx))]
    simp only [t1, th, mul_add]
  have hth_int : IntegrableOn th M.domain := by
    have hpt_sub : EqOn th
        (fun x ↦ η x * LinearMap.trace ℝ X (fderiv ℝ w x : X →ₗ[ℝ] X) - t1 x) M.domain :=
      fun x hx ↦ eq_sub_of_add_eq' (hpt hx).symm
    exact (integrableOn_congr_fun hpt_sub hΩ.isOpen.measurableSet).mpr (hdiv_int.sub ht1_int)
  have hdiv_eq : (∫ x in M.domain, η x * LinearMap.trace ℝ X (fderiv ℝ w x : X →ₗ[ℝ] X)) =
      (∫ x in M.domain, t1 x) + (∫ x in M.domain, th x) := by
    rw [setIntegral_congr_fun hΩ.isOpen.measurableSet hpt]
    exact integral_add ht1_int hth_int
  have hbulk_deriv_eq : (∫ x in M.domain, η x * bulkHamiltonianDerivRho M E rho F x) =
      (∫ x in M.domain, th x) + (∫ x in M.domain, t3 x) := by
    rw [← integral_add hth_int ht3_int]
    refine setIntegral_congr_fun hΩ.isOpen.measurableSet fun x _ ↦ ?_
    simp only [bulkHamiltonianDerivRho_def, th, t3, mul_add]
  rw [← ht2_eq, hdiv_eq] at hgg
  simp_rw [← outerUnitNormal_def] at hgg
  have hres_eq : (∫ x in M.domain, -(t1 x + t2 x) + t3 x) =
      (∫ x in M.domain, η x * bulkHamiltonianDerivRho M E rho F x) -
        ∫ y, η y * ⟪Matrix.toEuclideanLin (M.diffusivity (rho y)) (∇ F y),
            outerUnitNormal M.domain y⟫_ℝ
          ∂TauCeti.PDE.euclideanSurfaceMeasure M.domain := by
    linarith [hΦ'0_eq, hbulk_deriv_eq, hgg]
  rw [← hres_eq]
  exact hderiv

/-- **Total $ρ$-variation:** Gâteaux derivative of the total Hamiltonian `ℋ_{E, λ}(ρ, F)` along
`η`, combining the bulk Hessian/mobility-derivative term with `-D(ρ) ∇F · n + δℋ^{bd}_λ / δρ`
on the boundary. -/
theorem hasDerivAt_hamiltonian_add_smul_left (M : DiffusiveMedium d) (hM : IsDiffusiveMedium M)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hΩU : closure M.domain ⊆ U)
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (lam rho F η : EuclideanSpace ℝ (Fin d) → ℝ)
    (hE : ContinuousOn E U) (hrho : ContDiffOn ℝ 1 rho U)
    (hmaps : MapsTo rho U M.densityRange)
    (hF : ContDiffOn ℝ 2 F U) (hη : ContDiffOn ℝ 1 η U)
    {δ : ℝ} (hδ : 0 < δ)
    (h_diff_r : ∀ y ∈ frontier M.domain, ∀ ε ∈ ball (0 : ℝ) δ,
      DifferentiableAt ℝ (fun r ↦ bdMoment M (lam y) r (F y)) (rho y + ε * η y))
    (h_meas : ∀ᶠ ε in 𝓝 (0 : ℝ), AEStronglyMeasurable
      (fun y ↦ bdMoment M (lam y) ((rho + ε • η) y) (F y) * M.kappa y)
      (TauCeti.PDE.euclideanSurfaceMeasure M.domain))
    (h_int0 : Integrable (fun y ↦ bdMoment M (lam y) (rho y) (F y) * M.kappa y)
      (TauCeti.PDE.euclideanSurfaceMeasure M.domain))
    (h_meas' : AEStronglyMeasurable
      (fun y ↦ η y * bdHamiltonianDerivRho M lam rho F y)
      (TauCeti.PDE.euclideanSurfaceMeasure M.domain))
    {C : ℝ} (hbound : ∀ y ∈ frontier M.domain, ∀ ε ∈ ball (0 : ℝ) δ,
      ‖η y * bdHamiltonianDerivRho M lam (rho + ε • η) F y‖ ≤ C) :
    HasDerivAt (fun ε : ℝ ↦ hamiltonian M E lam (rho + ε • η) F)
      ((∫ x in M.domain, η x * bulkHamiltonianDerivRho M E rho F x) +
        ∫ y, η y * (-⟪Matrix.toEuclideanLin (M.diffusivity (rho y)) (∇ F y),
            outerUnitNormal M.domain y⟫_ℝ + bdHamiltonianDerivRho M lam rho F y)
          ∂TauCeti.PDE.euclideanSurfaceMeasure M.domain) 0 := by
  let hΩ := hM.isBoundedLipschitzDomain
  have hbulk := hasDerivAt_bulkHamiltonian_add_smul_left M hM hU hΩU E rho F η hE hrho hmaps
    hF hη
  have hbd := hasDerivAt_bdHamiltonian_add_smul_left M hΩ lam rho F η hδ h_diff_r h_meas h_int0
    h_meas' hbound
  have hgF : ContDiffOn ℝ 1 (∇ F) U := contDiffOn_gradient_of_isOpen hU hF
  have hw_c : ContinuousOn
      (fun y ↦ Matrix.toEuclideanLin (M.diffusivity (rho y)) (∇ F y)) U :=
    (contDiffOn_toEuclideanLin_comp M.diffusivity hM.contDiffOn_diffusivity
      hrho hmaps hgF).continuousOn
  have hi1 : Integrable
      (fun y ↦ η y * ⟪Matrix.toEuclideanLin (M.diffusivity (rho y)) (∇ F y),
        outerUnitNormal M.domain y⟫_ℝ)
      (TauCeti.PDE.euclideanSurfaceMeasure M.domain) :=
    integrable_mul_inner_outerUnitNormal hΩ hΩU hη.continuousOn hw_c
  have hi2 : Integrable (fun y ↦ η y * bdHamiltonianDerivRho M lam rho F y)
      (TauCeti.PDE.euclideanSurfaceMeasure M.domain) :=
    integrable_of_bounded_frontier hΩ h_meas' fun y hy ↦ by
      simpa only [zero_smul, add_zero] using hbound y hy 0 (mem_ball_self hδ)
  have hsum : (fun ε : ℝ ↦ hamiltonian M E lam (rho + ε • η) F) =
      fun ε : ℝ ↦ bulkHamiltonian M E (rho + ε • η) F + bdHamiltonian M lam (rho + ε • η) F :=
    rfl
  rw [hsum]
  convert hbulk.add hbd using 1
  have h1 := integral_add hi1.neg hi2
  dsimp only [Pi.add_apply, Pi.neg_apply] at h1
  rw [integral_neg] at h1
  have hind : (∫ y, η y * (-⟪Matrix.toEuclideanLin (M.diffusivity (rho y)) (∇ F y),
        outerUnitNormal M.domain y⟫_ℝ + bdHamiltonianDerivRho M lam rho F y)
        ∂TauCeti.PDE.euclideanSurfaceMeasure M.domain) =
      -(∫ y, η y * ⟪Matrix.toEuclideanLin (M.diffusivity (rho y)) (∇ F y),
        outerUnitNormal M.domain y⟫_ℝ ∂TauCeti.PDE.euclideanSurfaceMeasure M.domain) +
        ∫ y, η y * bdHamiltonianDerivRho M lam rho F y
          ∂TauCeti.PDE.euclideanSurfaceMeasure M.domain := by
    rw [← h1]
    exact integral_congr_ae (Eventually.of_forall fun y ↦ by ring)
  rw [hind]; ring

end Variations

end Papers.arxiv_2112_01091

end
