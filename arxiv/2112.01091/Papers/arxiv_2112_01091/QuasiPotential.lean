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

public import Papers.arxiv_2112_01091.HamiltonEquations

import PaperLib.Data.EReal.Lattice
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Action Functional, Quasi-Potential, Equilibrium Quasi-Potential, and Adjoint Currents

This module formalizes the second half of Section 2 (`\label{sec0}`, lines 449–732) of Angèle
Bouley and Claudio Landim, *Thermodynamics of nonequilibrium driven diffusive systems in weak
contact with boundary reservoirs* (`arXiv:2112.01091v2`) under standard Lean axioms:

1. **Positive-definite inverse mobility operators** (`posDef_toEuclideanLin_inv_cancel_left`,
   `posDef_toEuclideanLin_inv_cancel_right`, `inner_toEuclideanLin_inv_nonneg`,
   `inner_toEuclideanLin_inv_eq_zero_iff`) and zero-momentum Hamiltonian evaluations
   (`bdHamiltonian_zero`, `hamiltonian_zero`).
2. **Action functional, quasi-potential, and Hamilton–Jacobi equation** (`domainInner`,
   `lagrangianOn`, `lagrangianExt`, `actionFunctional`, `actionFunctionalIic`,
   `IsAdmissibleQuasiPath`, `quasiPotential`, `SolvesHamiltonJacobi`).
3. **Equilibrium states and equilibrium quasi-potential** (`IsEquilibriumState`,
   `eqQuasiPotential`, `eqQuasiPotentialDeriv`, `hasDerivAt_eqQuasiPotential_add_smul`,
   `solvesHamiltonJacobi_eqQuasiPotentialDeriv`).
4. **Adjoint Hamiltonian, adjoint hydrodynamic equation, and symmetric/anti-symmetric currents**
   (`adjointBulkHamiltonian`, `adjointBdHamiltonian`, `adjointHamiltonian`, `adjointLagrangianOn`,
   `adjointLagrangianOn_eq`, `adjointCurrent`, `adjointBulkHamiltonian_eq_adjointCurrent_add`,
   `SolvesAdjointHydrodynamicEq`, `symmCurrent`, `antiSymmCurrent`,
   `symmCurrent_eqQuasiPotentialDeriv_eq_current`,
   `integral_antiSymm_inv_mobility_symm_eq_bdHamiltonian`).

## Source correspondence

* `main.tex`, Section 2 (`\label{sec0}`, lines 449–732):
  - `\eqref{3-17}`, `\eqref{3-11}` — `domainInner`, `lagrangianOn`, `lagrangianExt`,
    `actionFunctional`, `actionFunctionalIic`.
  - `\eqref{3-07}`, `\eqref{3-12}` — `IsAdmissibleQuasiPath`, `quasiPotential`,
    `quasiPotential_self_eq_zero`, `SolvesHamiltonJacobi`,
    `domainInner_le_lagrangianOn_of_solvesHamiltonJacobi`.
  - `\eqref{x9}`, `\eqref{bl02}`, Remark (lines 515–521) — `IsEquilibriumState`,
    `IsEquilibriumState.eq_gradient_freeEnergyDeriv`,
    `IsEquilibriumState.freeEnergyDeriv_eq_lam_frontier`,
    `IsStationaryProfile.current_normal_ne_zero_iff`.
  - `\eqref{x10}`, `\eqref{x12}` (lines 523–563) — `eqQuasiPotential`, `eqQuasiPotentialDeriv`,
    `hasDerivAt_eqQuasiPotential_add_smul`, `bulkHamiltonian_eqQuasiPotentialDeriv_eq_zero`,
    `bdHamiltonian_eqQuasiPotentialDeriv_eq_zero`, `solvesHamiltonJacobi_eqQuasiPotentialDeriv`.
  - `\eqref{3-18}`, `\eqref{3-19}`, `\eqref{3-22}`, `\eqref{3-21}` — `adjointHamiltonian`,
    `adjointLagrangianOn`, `adjointLagrangianOn_eq`, `adjointCurrent`,
    `adjointBulkHamiltonian_eq_adjointCurrent_add`, `SolvesAdjointHydrodynamicEq`,
    `hasDerivAt_adjointHamiltonian_zero_add_smul_right`.
  - `\eqref{3-25}`, `\eqref{3-15}` — `symmCurrent`, `antiSymmCurrent`,
    `symmCurrent_eqQuasiPotentialDeriv_eq_current`, `bulkHamiltonian_eq_neg_integral_antiSymm_symm`,
    `integral_antiSymm_inv_mobility_symm_eq_bdHamiltonian`.

## Formalization Notes

None for the quasi-potential, equilibrium quasi-potential, and adjoint formalism of Section 2.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal Gradient InnerProductSpace Matrix Topology

namespace Papers.arxiv_2112_01091

/-! ### 1. Positive-Definite Inverse Mobility Helpers and Zero-Momentum Hamiltonians -/

section PosDefHelpers

variable {d : ℕ}

private lemma inner_toEuclideanLin_eq_dotProduct (A : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    ⟪v, Matrix.toEuclideanLin A v⟫_ℝ = star v.ofLp ⬝ᵥ (A *ᵥ v.ofLp) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
    Matrix.toLpLin_apply, dotProduct, Pi.star_apply, star_trivial]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Left inverse identity on `EuclideanSpace ℝ (Fin d)` for `A⁻¹` when `A.PosDef`. -/
theorem posDef_toEuclideanLin_inv_cancel_left {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    (v : EuclideanSpace ℝ (Fin d)) :
    Matrix.toEuclideanLin A⁻¹ (Matrix.toEuclideanLin A v) = v := by
  have hdet : A.det ≠ 0 := hA.det_pos.ne'
  rw [← Matrix.toEuclideanCLE_apply A hdet v, ← Matrix.toEuclideanCLE_symm_apply A hdet]
  exact (Matrix.toEuclideanCLE A hdet).symm_apply_apply v

/-- Right inverse identity on `EuclideanSpace ℝ (Fin d)` for `A⁻¹` when `A.PosDef`. -/
theorem posDef_toEuclideanLin_inv_cancel_right {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    (v : EuclideanSpace ℝ (Fin d)) :
    Matrix.toEuclideanLin A (Matrix.toEuclideanLin A⁻¹ v) = v := by
  have hdet : A.det ≠ 0 := hA.det_pos.ne'
  rw [← Matrix.toEuclideanCLE_symm_apply A hdet v, ← Matrix.toEuclideanCLE_apply A hdet]
  exact (Matrix.toEuclideanCLE A hdet).apply_symm_apply v

private lemma posDef_toEuclideanLin_injective {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) :
    Function.Injective (Matrix.toEuclideanLin A) :=
  Function.LeftInverse.injective (posDef_toEuclideanLin_inv_cancel_left hA)

private lemma inner_toEuclideanLin_inv_pos {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    {v : EuclideanSpace ℝ (Fin d)} (hv : v ≠ 0) :
    0 < ⟪v, Matrix.toEuclideanLin A⁻¹ v⟫_ℝ := by
  rw [inner_toEuclideanLin_eq_dotProduct]
  exact hA.inv.dotProduct_mulVec_pos fun h0 ↦ hv (by ext i; exact congrFun h0 i)

/-- Nonnegativity of the quadratic form `⟪v, A⁻¹ v⟫_ℝ` for a positive-definite matrix `A`. -/
theorem inner_toEuclideanLin_inv_nonneg {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    (v : EuclideanSpace ℝ (Fin d)) : 0 ≤ ⟪v, Matrix.toEuclideanLin A⁻¹ v⟫_ℝ := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · exact (inner_toEuclideanLin_inv_pos hA hv).le

/-- Definiteness of the inverse quadratic form: `⟪v, A⁻¹ v⟫_ℝ = 0` iff `v = 0` when `A.PosDef`. -/
theorem inner_toEuclideanLin_inv_eq_zero_iff {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    {v : EuclideanSpace ℝ (Fin d)} : ⟪v, Matrix.toEuclideanLin A⁻¹ v⟫_ℝ = 0 ↔ v = 0 :=
  ⟨fun h0 ↦ by by_contra hv; exact (inner_toEuclideanLin_inv_pos hA hv).ne' h0,
    by rintro rfl; simp⟩

/-- At zero momentum `F = 0`, the boundary Hamiltonian vanishes. -/
@[simp, grind =]
theorem bdHamiltonian_zero (M : DiffusiveMedium d) (lam rho : EuclideanSpace ℝ (Fin d) → ℝ) :
    bdHamiltonian M lam rho 0 = 0 := by rw [bdHamiltonian_def]; simp

/-- At zero momentum `F = 0`, the total Hamiltonian vanishes. -/
@[grind =]
theorem hamiltonian_zero (M : DiffusiveMedium d)
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (lam rho : EuclideanSpace ℝ (Fin d) → ℝ) : hamiltonian M E lam rho 0 = 0 := by
  rw [hamiltonian_def, bulkHamiltonian_zero, bdHamiltonian_zero, add_zero]

end PosDefHelpers

/-! ### 2. Action Functional, Quasi-Potential, and Hamilton–Jacobi Equation -/

section ActionAndQuasiPotential

variable {d : ℕ}

/-- Spatial pairing `∫_Ω G(x) F(x) dx` over a domain `Ω ⊆ ℝ^d`. -/
def domainInner (Ω : Set (EuclideanSpace ℝ (Fin d))) (G F : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ x in Ω, G x * F x

/-- Definitional expansion of `domainInner`. -/
theorem domainInner_def (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (G F : EuclideanSpace ℝ (Fin d) → ℝ) : domainInner Ω G F = ∫ x in Ω, G x * F x := by rfl

/-- Right-zero evaluation of `domainInner`. -/
@[simp, grind =]
theorem domainInner_zero_right (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (G : EuclideanSpace ℝ (Fin d) → ℝ) : domainInner Ω G 0 = 0 := by rw [domainInner_def]; simp

/-- Left-zero evaluation of `domainInner`. -/
@[simp, grind =]
theorem domainInner_zero_left (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (F : EuclideanSpace ℝ (Fin d) → ℝ) : domainInner Ω 0 F = 0 := by rw [domainInner_def]; simp

/-- Symmetry of `domainInner`. -/
theorem domainInner_comm (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (G F : EuclideanSpace ℝ (Fin d) → ℝ) : domainInner Ω G F = domainInner Ω F G := by
  simp_rw [domainInner_def, mul_comm]

/-- Left negation in `domainInner`. -/
@[simp, grind =]
theorem domainInner_neg_left (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (G F : EuclideanSpace ℝ (Fin d) → ℝ) : domainInner Ω (-G) F = -domainInner Ω G F := by
  simp_rw [domainInner_def, Pi.neg_apply, neg_mul, integral_neg]

/-- Right negation in `domainInner`. -/
@[simp, grind =]
theorem domainInner_neg_right (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (G F : EuclideanSpace ℝ (Fin d) → ℝ) : domainInner Ω G (-F) = -domainInner Ω G F := by
  simp_rw [domainInner_def, Pi.neg_apply, mul_neg, integral_neg]

/-- Legendre–Fenchel Lagrangian `ℒ_{E, λ}(ρ, G) = sup_{F ∈ ℱ} (∫_Ω G F dx - ℋ_{E, λ}(ρ, F))`
relative to a class `ℱ` of momentum test functions. -/
def lagrangianOn (M : DiffusiveMedium d)
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (lam : EuclideanSpace ℝ (Fin d) → ℝ) (ℱ : Set (EuclideanSpace ℝ (Fin d) → ℝ))
    (rho G : EuclideanSpace ℝ (Fin d) → ℝ) : EReal :=
  ⨆ F ∈ ℱ, ((domainInner M.domain G F - hamiltonian M E lam rho F : ℝ) : EReal)

/-- Definitional expansion of `lagrangianOn`. -/
theorem lagrangianOn_def (M : DiffusiveMedium d)
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (lam : EuclideanSpace ℝ (Fin d) → ℝ) (ℱ : Set (EuclideanSpace ℝ (Fin d) → ℝ))
    (rho G : EuclideanSpace ℝ (Fin d) → ℝ) :
    lagrangianOn M E lam ℱ rho G =
      ⨆ F ∈ ℱ, ((domainInner M.domain G F - hamiltonian M E lam rho F : ℝ) : EReal) := by rfl

/-- Unconstrained Legendre–Fenchel Lagrangian `ℒ_{E, λ}(ρ, G)` over all `F : ℝ^d → ℝ`. -/
def lagrangianExt (M : DiffusiveMedium d)
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (lam rho G : EuclideanSpace ℝ (Fin d) → ℝ) : EReal :=
  lagrangianOn M E lam Set.univ rho G

/-- Definitional expansion of `lagrangianExt`. -/
theorem lagrangianExt_def (M : DiffusiveMedium d)
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (lam rho G : EuclideanSpace ℝ (Fin d) → ℝ) :
    lagrangianExt M E lam rho G = lagrangianOn M E lam Set.univ rho G := by rfl

/-- Fenchel–Young lower bound for any admissible test momentum `F ∈ ℱ`. -/
theorem le_lagrangianOn_of_mem (M : DiffusiveMedium d)
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (lam : EuclideanSpace ℝ (Fin d) → ℝ) {ℱ : Set (EuclideanSpace ℝ (Fin d) → ℝ)}
    (rho G : EuclideanSpace ℝ (Fin d) → ℝ) {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : F ∈ ℱ) :
    ((domainInner M.domain G F - hamiltonian M E lam rho F : ℝ) : EReal) ≤
      lagrangianOn M E lam ℱ rho G := by
  rw [lagrangianOn_def]
  exact le_biSup (fun F' ↦ ((domainInner M.domain G F' - hamiltonian M E lam rho F' : ℝ) : EReal))
    hF

/-- Nonnegativity of `lagrangianOn` whenever `0 ∈ ℱ`, witnessed by `F = 0`. -/
theorem lagrangianOn_nonneg (M : DiffusiveMedium d)
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (lam : EuclideanSpace ℝ (Fin d) → ℝ)
    {ℱ : Set (EuclideanSpace ℝ (Fin d) → ℝ)} (h0 : (0 : EuclideanSpace ℝ (Fin d) → ℝ) ∈ ℱ)
    (rho G : EuclideanSpace ℝ (Fin d) → ℝ) : 0 ≤ lagrangianOn M E lam ℱ rho G := by
  have hle := le_lagrangianOn_of_mem M E lam rho G h0
  rw [domainInner_zero_right, hamiltonian_zero, sub_zero, EReal.coe_zero] at hle
  exact hle

/-- Nonnegativity of `lagrangianExt`. -/
theorem lagrangianExt_nonneg (M : DiffusiveMedium d)
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (lam rho G : EuclideanSpace ℝ (Fin d) → ℝ) : 0 ≤ lagrangianExt M E lam rho G := by
  rw [lagrangianExt_def]; exact lagrangianOn_nonneg M E lam (mem_univ 0) rho G

/-- At zero velocity `G = 0`, `lagrangianOn M E lam ℱ rhoBar 0 = 0` whenever `0 ∈ ℱ` and the
Hamiltonian is nonnegative on `ℱ` at `rhoBar`. -/
theorem lagrangianOn_zero_eq_zero (M : DiffusiveMedium d)
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (lam : EuclideanSpace ℝ (Fin d) → ℝ)
    {ℱ : Set (EuclideanSpace ℝ (Fin d) → ℝ)} (h0 : (0 : EuclideanSpace ℝ (Fin d) → ℝ) ∈ ℱ)
    {rhoBar : EuclideanSpace ℝ (Fin d) → ℝ} (hH : ∀ F ∈ ℱ, 0 ≤ hamiltonian M E lam rhoBar F) :
    lagrangianOn M E lam ℱ rhoBar 0 = 0 := by
  refine le_antisymm ?_ (lagrangianOn_nonneg M E lam h0 rhoBar 0)
  rw [lagrangianOn_def]
  refine iSup₂_le fun F hF ↦ ?_
  rw [domainInner_zero_left, zero_sub, EReal.coe_nonpos]
  exact neg_nonpos.mpr (hH F hF)

/-- Action functional `I^{E, λ}_{[T₁, T₂]}(u) = ∫_{T₁}^{T₂} ℒ_{E, λ}(u(t), ∂_t u(t)) dt` on a
compact time interval `[T₁, T₂]`. -/
def actionFunctional (M : DiffusiveMedium d)
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (lam : EuclideanSpace ℝ (Fin d) → ℝ) (ℱ : Set (EuclideanSpace ℝ (Fin d) → ℝ))
    (T₁ T₂ : ℝ) (u u_dt : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : EReal :=
  (∫⁻ t in Set.Icc T₁ T₂, (lagrangianOn M E lam ℱ (u t) (u_dt t)).toENNReal).toEReal

/-- Definitional expansion of `actionFunctional`. -/
theorem actionFunctional_def (M : DiffusiveMedium d)
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (lam : EuclideanSpace ℝ (Fin d) → ℝ) (ℱ : Set (EuclideanSpace ℝ (Fin d) → ℝ))
    (T₁ T₂ : ℝ) (u u_dt : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    actionFunctional M E lam ℱ T₁ T₂ u u_dt =
      (∫⁻ t in Set.Icc T₁ T₂, (lagrangianOn M E lam ℱ (u t) (u_dt t)).toENNReal).toEReal := by rfl

/-- Semi-infinite action functional `I^{E, λ}_{(-∞, 0]}(u)` on `(-∞, 0]`. -/
def actionFunctionalIic (M : DiffusiveMedium d)
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (lam : EuclideanSpace ℝ (Fin d) → ℝ) (ℱ : Set (EuclideanSpace ℝ (Fin d) → ℝ))
    (u u_dt : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : EReal :=
  (∫⁻ t in Set.Iic (0 : ℝ), (lagrangianOn M E lam ℱ (u t) (u_dt t)).toENNReal).toEReal

/-- Definitional expansion of `actionFunctionalIic`. -/
theorem actionFunctionalIic_def (M : DiffusiveMedium d)
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (lam : EuclideanSpace ℝ (Fin d) → ℝ) (ℱ : Set (EuclideanSpace ℝ (Fin d) → ℝ))
    (u u_dt : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    actionFunctionalIic M E lam ℱ u u_dt =
      (∫⁻ t in Set.Iic (0 : ℝ), (lagrangianOn M E lam ℱ (u t) (u_dt t)).toENNReal).toEReal := by
  rfl

/-- Nonnegativity of `actionFunctional`. -/
theorem actionFunctional_nonneg (M : DiffusiveMedium d)
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (lam : EuclideanSpace ℝ (Fin d) → ℝ) (ℱ : Set (EuclideanSpace ℝ (Fin d) → ℝ))
    (T₁ T₂ : ℝ) (u u_dt : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ actionFunctional M E lam ℱ T₁ T₂ u u_dt := by
  rw [actionFunctional_def]; exact EReal.coe_ennreal_nonneg _

/-- Nonnegativity of `actionFunctionalIic`. -/
theorem actionFunctionalIic_nonneg (M : DiffusiveMedium d)
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (lam : EuclideanSpace ℝ (Fin d) → ℝ) (ℱ : Set (EuclideanSpace ℝ (Fin d) → ℝ))
    (u u_dt : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ actionFunctionalIic M E lam ℱ u u_dt := by
  rw [actionFunctionalIic_def]; exact EReal.coe_ennreal_nonneg _

/-- Admissibility predicate for a trajectory `(u, u_dt)` on `(-∞, 0]` connecting the stationary
attractor `rhoBar` at `-∞` to `gamma` at time `0`. -/
def IsAdmissibleQuasiPath (M : DiffusiveMedium d) (rhoBar gamma : EuclideanSpace ℝ (Fin d) → ℝ)
    (u u_dt : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  u 0 = gamma ∧
  (∀ t ≤ 0, ∀ x ∈ M.domain, HasDerivAt (fun s ↦ u s x) (u_dt t x) t) ∧
  (∀ x ∈ M.domain, Tendsto (fun t ↦ u t x) atBot (𝓝 (rhoBar x)))

/-- Definitional expansion of `IsAdmissibleQuasiPath`. -/
theorem isAdmissibleQuasiPath_def (M : DiffusiveMedium d)
    (rhoBar gamma : EuclideanSpace ℝ (Fin d) → ℝ)
    (u u_dt : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    IsAdmissibleQuasiPath M rhoBar gamma u u_dt =
      (u 0 = gamma ∧
      (∀ t ≤ 0, ∀ x ∈ M.domain, HasDerivAt (fun s ↦ u s x) (u_dt t x) t) ∧
      (∀ x ∈ M.domain, Tendsto (fun t ↦ u t x) atBot (𝓝 (rhoBar x)))) := by rfl

/-- Characterization of `IsAdmissibleQuasiPath`. -/
@[simp, grind =]
theorem isAdmissibleQuasiPath_iff {M : DiffusiveMedium d}
    {rhoBar gamma : EuclideanSpace ℝ (Fin d) → ℝ}
    {u u_dt : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} :
    IsAdmissibleQuasiPath M rhoBar gamma u u_dt ↔
      u 0 = gamma ∧
      (∀ t ≤ 0, ∀ x ∈ M.domain, HasDerivAt (fun s ↦ u s x) (u_dt t x) t) ∧
      (∀ x ∈ M.domain, Tendsto (fun t ↦ u t x) atBot (𝓝 (rhoBar x))) := by rfl

/-- The constant trajectory `u(t) = rhoBar` with `u_dt = 0` is an admissible path from `rhoBar` to
itself. -/
theorem isAdmissibleQuasiPath_const (M : DiffusiveMedium d)
    (rhoBar : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsAdmissibleQuasiPath M rhoBar rhoBar (fun _ ↦ rhoBar) 0 :=
  isAdmissibleQuasiPath_iff.mpr
    ⟨rfl, fun t _ x _ ↦ hasDerivAt_const t (rhoBar x), fun _ _ ↦ tendsto_const_nhds⟩

/-- Quasi-potential `V_{E, λ}(γ) = inf_u I^{E, λ}_{(-∞, 0]}(u)` over admissible paths from
`rhoBar` to `gamma`. -/
def quasiPotential (M : DiffusiveMedium d)
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (lam : EuclideanSpace ℝ (Fin d) → ℝ) (ℱ : Set (EuclideanSpace ℝ (Fin d) → ℝ))
    (rhoBar gamma : EuclideanSpace ℝ (Fin d) → ℝ) : EReal :=
  ⨅ p : {q : (ℝ → EuclideanSpace ℝ (Fin d) → ℝ) × (ℝ → EuclideanSpace ℝ (Fin d) → ℝ) //
      IsAdmissibleQuasiPath M rhoBar gamma q.1 q.2},
    actionFunctionalIic M E lam ℱ p.1.1 p.1.2

/-- Definitional expansion of `quasiPotential`. -/
theorem quasiPotential_def (M : DiffusiveMedium d)
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (lam : EuclideanSpace ℝ (Fin d) → ℝ) (ℱ : Set (EuclideanSpace ℝ (Fin d) → ℝ))
    (rhoBar gamma : EuclideanSpace ℝ (Fin d) → ℝ) :
    quasiPotential M E lam ℱ rhoBar gamma =
      ⨅ p : {q : (ℝ → EuclideanSpace ℝ (Fin d) → ℝ) × (ℝ → EuclideanSpace ℝ (Fin d) → ℝ) //
          IsAdmissibleQuasiPath M rhoBar gamma q.1 q.2},
        actionFunctionalIic M E lam ℱ p.1.1 p.1.2 := by rfl

/-- Nonnegativity of the quasi-potential `V_{E, λ}(γ) ≥ 0`. -/
theorem quasiPotential_nonneg (M : DiffusiveMedium d)
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (lam : EuclideanSpace ℝ (Fin d) → ℝ) (ℱ : Set (EuclideanSpace ℝ (Fin d) → ℝ))
    (rhoBar gamma : EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ quasiPotential M E lam ℱ rhoBar gamma := by
  rw [quasiPotential_def]; exact le_iInf fun p ↦ actionFunctionalIic_nonneg M E lam ℱ p.1.1 p.1.2

/-- At the stationary attractor `gamma = rhoBar`, the quasi-potential vanishes whenever `0 ∈ ℱ`
and `ℋ_{E, λ}(rhoBar, F) ≥ 0` for all `F ∈ ℱ`. -/
theorem quasiPotential_self_eq_zero (M : DiffusiveMedium d)
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (lam : EuclideanSpace ℝ (Fin d) → ℝ)
    {ℱ : Set (EuclideanSpace ℝ (Fin d) → ℝ)} (h0 : (0 : EuclideanSpace ℝ (Fin d) → ℝ) ∈ ℱ)
    {rhoBar : EuclideanSpace ℝ (Fin d) → ℝ} (hH : ∀ F ∈ ℱ, 0 ≤ hamiltonian M E lam rhoBar F) :
    quasiPotential M E lam ℱ rhoBar rhoBar = 0 := by
  refine le_antisymm ?_ (quasiPotential_nonneg M E lam ℱ rhoBar rhoBar)
  rw [quasiPotential_def]
  refine (iInf_le _ ⟨((fun _ ↦ rhoBar), 0), isAdmissibleQuasiPath_const M rhoBar⟩).trans ?_
  rw [actionFunctionalIic_def]
  have hL : (lagrangianOn M E lam ℱ rhoBar 0).toENNReal = 0 := by
    rw [lagrangianOn_zero_eq_zero M E lam h0 hH, EReal.toENNReal_zero]
  simp [hL]

/-- Stationary Hamilton–Jacobi equation `ℋ_{E, λ}(ρ, (δV / δρ)(ρ)) = 0` for a functional
derivative operator `VDeriv`. -/
def SolvesHamiltonJacobi (M : DiffusiveMedium d)
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (lam : EuclideanSpace ℝ (Fin d) → ℝ)
    (VDeriv : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (rho : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  hamiltonian M E lam rho (VDeriv rho) = 0

/-- Definitional expansion of `SolvesHamiltonJacobi`. -/
theorem solvesHamiltonJacobi_def (M : DiffusiveMedium d)
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (lam : EuclideanSpace ℝ (Fin d) → ℝ)
    (VDeriv : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (rho : EuclideanSpace ℝ (Fin d) → ℝ) :
    SolvesHamiltonJacobi M E lam VDeriv rho = (hamiltonian M E lam rho (VDeriv rho) = 0) := by rfl

/-- Characterization of `SolvesHamiltonJacobi`. -/
@[simp, grind =]
theorem solvesHamiltonJacobi_iff {M : DiffusiveMedium d}
    {E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {lam : EuclideanSpace ℝ (Fin d) → ℝ}
    {VDeriv : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    {rho : EuclideanSpace ℝ (Fin d) → ℝ} :
    SolvesHamiltonJacobi M E lam VDeriv rho ↔ hamiltonian M E lam rho (VDeriv rho) = 0 := by rfl

/-- Fenchel–Young lower bound at a solution of the Hamilton–Jacobi equation: if `VDeriv rho ∈ ℱ`
and `SolvesHamiltonJacobi M E lam VDeriv rho`, then `∫_Ω G · VDeriv(ρ) dx ≤ ℒ_{E, λ}(ρ, G)`. -/
theorem domainInner_le_lagrangianOn_of_solvesHamiltonJacobi (M : DiffusiveMedium d)
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (lam : EuclideanSpace ℝ (Fin d) → ℝ) {ℱ : Set (EuclideanSpace ℝ (Fin d) → ℝ)}
    {VDeriv : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    {rho : EuclideanSpace ℝ (Fin d) → ℝ} (G : EuclideanSpace ℝ (Fin d) → ℝ)
    (hmem : VDeriv rho ∈ ℱ) (hHJ : SolvesHamiltonJacobi M E lam VDeriv rho) :
    ((domainInner M.domain G (VDeriv rho) : ℝ) : EReal) ≤ lagrangianOn M E lam ℱ rho G := by
  have hle := le_lagrangianOn_of_mem M E lam rho G hmem
  rw [solvesHamiltonJacobi_iff.mp hHJ, sub_zero] at hle; exact hle

end ActionAndQuasiPotential

/-! ### 3. Equilibrium States and Equilibrium Quasi-Potential -/

section EquilibriumQuasiPotential

variable {d : ℕ}

/-- Equilibrium state predicate: `rhoBar` is a stationary profile for `(E, λ)` with vanishing
macroscopic current `J_E(rhoBar) = 0` on `Ω` and `∂Ω`. -/
def IsEquilibriumState (M : DiffusiveMedium d)
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (lam rhoBar : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  IsStationaryProfile M E lam rhoBar ∧
  (∀ x ∈ M.domain, current M E rhoBar x = 0) ∧
  (∀ y ∈ frontier M.domain, current M E rhoBar y = 0)

/-- Definitional expansion of `IsEquilibriumState`. -/
theorem isEquilibriumState_def (M : DiffusiveMedium d)
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (lam rhoBar : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsEquilibriumState M E lam rhoBar =
      (IsStationaryProfile M E lam rhoBar ∧
      (∀ x ∈ M.domain, current M E rhoBar x = 0) ∧
      (∀ y ∈ frontier M.domain, current M E rhoBar y = 0)) := by rfl

/-- Characterization of `IsEquilibriumState`. -/
@[simp, grind =]
theorem isEquilibriumState_iff {M : DiffusiveMedium d}
    {E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {lam rhoBar : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsEquilibriumState M E lam rhoBar ↔
      IsStationaryProfile M E lam rhoBar ∧
      (∀ x ∈ M.domain, current M E rhoBar x = 0) ∧
      (∀ y ∈ frontier M.domain, current M E rhoBar y = 0) := by rfl

/-- Stationary-profile projection from `IsEquilibriumState`. -/
theorem IsEquilibriumState.isStationaryProfile {M : DiffusiveMedium d}
    {E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {lam rhoBar : EuclideanSpace ℝ (Fin d) → ℝ}
    (heq : IsEquilibriumState M E lam rhoBar) : IsStationaryProfile M E lam rhoBar :=
  (isEquilibriumState_iff.mp heq).1

/-- Interior current-vanishing projection from `IsEquilibriumState`. -/
theorem IsEquilibriumState.current_eq_zero_domain {M : DiffusiveMedium d}
    {E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {lam rhoBar : EuclideanSpace ℝ (Fin d) → ℝ}
    (heq : IsEquilibriumState M E lam rhoBar) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ M.domain) :
    current M E rhoBar x = 0 :=
  (isEquilibriumState_iff.mp heq).2.1 x hx

/-- Boundary current-vanishing projection from `IsEquilibriumState`. -/
theorem IsEquilibriumState.current_eq_zero_frontier {M : DiffusiveMedium d}
    {E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {lam rhoBar : EuclideanSpace ℝ (Fin d) → ℝ}
    (heq : IsEquilibriumState M E lam rhoBar) {y : EuclideanSpace ℝ (Fin d)}
    (hy : y ∈ frontier M.domain) : current M E rhoBar y = 0 :=
  (isEquilibriumState_iff.mp heq).2.2 y hy

/-- Chain rule for `HasGradientAt` of the composite chemical potential `z ↦ f'(ρ(z))`. -/
theorem hasGradientAt_freeEnergyDeriv_comp {M : DiffusiveMedium d} (hM : IsDiffusiveMedium M)
    {rho : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hrho : DifferentiableAt ℝ rho x) (hr : rho x ∈ M.densityRange) :
    HasGradientAt (fun z ↦ freeEnergyDeriv M (rho z))
      (freeEnergySecondDeriv M (rho x) • ∇ rho x) x := by
  have hdf_cd : ContDiffOn ℝ 1 (deriv M.freeEnergy) M.densityRange :=
    hM.contDiffOn_freeEnergy.deriv_of_isOpen hM.isOpen_densityRange (by norm_num)
  have hfe : freeEnergyDeriv M = deriv M.freeEnergy := funext (freeEnergyDeriv_def M)
  have hdf_at : HasDerivAt (freeEnergyDeriv M) (freeEnergySecondDeriv M (rho x)) (rho x) := by
    rw [hfe, freeEnergySecondDeriv_def]
    exact ((hdf_cd.differentiableOn one_ne_zero (rho x) hr).differentiableAt
      (hM.isOpen_densityRange.mem_nhds hr)).hasDerivAt
  rw [HasGradientAt, HasGradientAtFilter, map_smul]
  exact hdf_at.comp_hasFDerivAt x hrho.hasGradientAt.hasFDerivAt

/-- Chain rule for the gradient `∇(f' ∘ ρ)(x) = f''(ρ(x)) • ∇ρ(x)`. -/
theorem gradient_freeEnergyDeriv_comp {M : DiffusiveMedium d} (hM : IsDiffusiveMedium M)
    {rho : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hrho : DifferentiableAt ℝ rho x) (hr : rho x ∈ M.densityRange) :
    ∇ (fun z ↦ freeEnergyDeriv M (rho z)) x = freeEnergySecondDeriv M (rho x) • ∇ rho x :=
  (hasGradientAt_freeEnergyDeriv_comp hM hrho hr).gradient

/-- Local Einstein gradient identity `σ(ρ(x)) ∇(f' ∘ ρ)(x) = D(ρ(x)) ∇ρ(x)`. -/
theorem mobility_grad_freeEnergyDeriv_eq_diffusivity_grad {M : DiffusiveMedium d}
    (hM : IsDiffusiveMedium M) {rho : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hrho : DifferentiableAt ℝ rho x)
    (hr : rho x ∈ M.densityRange) :
    Matrix.toEuclideanLin (M.mobility (rho x)) (∇ (fun z ↦ freeEnergyDeriv M (rho z)) x) =
      Matrix.toEuclideanLin (M.diffusivity (rho x)) (∇ rho x) := by
  rw [gradient_freeEnergyDeriv_comp hM hrho hr, hM.hasEinsteinRelation (rho x) hr, map_smul,
    map_smul, LinearMap.smul_apply]

/-- Equilibrium bulk field relation: in an equilibrium state, `E(x) = ∇(f'(rhoBar))(x)` for all
`x ∈ M.domain`. -/
theorem IsEquilibriumState.eq_gradient_freeEnergyDeriv {M : DiffusiveMedium d}
    {E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {lam rhoBar : EuclideanSpace ℝ (Fin d) → ℝ}
    (heq : IsEquilibriumState M E lam rhoBar) (hM : IsDiffusiveMedium M)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hΩU : closure M.domain ⊆ U)
    (hrhoBar : ContDiffOn ℝ 1 rhoBar U) (hmapsBar : MapsTo rhoBar U M.densityRange)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ M.domain) :
    E x = ∇ (fun z ↦ freeEnergyDeriv M (rhoBar z)) x := by
  have hxU : x ∈ U := hΩU (subset_closure hx)
  have hdiff : DifferentiableAt ℝ rhoBar x :=
    (hrhoBar.differentiableOn one_ne_zero x hxU).differentiableAt (hU.mem_nhds hxU)
  have hr : rhoBar x ∈ M.densityRange := hmapsBar hxU
  have hcur := heq.current_eq_zero_domain hx
  rw [current_apply, ← mobility_grad_freeEnergyDeriv_eq_diffusivity_grad hM hdiff hr,
    neg_add_eq_zero] at hcur
  exact posDef_toEuclideanLin_injective (hM.posDef_mobility hr) hcur.symm

/-- Equilibrium boundary potential relation: in an equilibrium state, `f'(rhoBar(y)) = λ(y)` for
all `y ∈ ∂Ω`. -/
theorem IsEquilibriumState.freeEnergyDeriv_eq_lam_frontier {M : DiffusiveMedium d}
    {E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {lam rhoBar : EuclideanSpace ℝ (Fin d) → ℝ}
    (heq : IsEquilibriumState M E lam rhoBar) (hM : IsDiffusiveMedium M)
    (hbd : IsEquilibriumBoundary M) {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ frontier M.domain)
    (hl : lam y ∈ M.potentialRange) (hr : rhoBar y ∈ M.densityRange) :
    freeEnergyDeriv M (rhoBar y) = lam y := by
  have hstat := (isStationaryProfile_iff.mp heq.isStationaryProfile).2 y hy
  rw [heq.current_eq_zero_frontier hy, inner_zero_left, eq_comm, neg_eq_zero] at hstat
  exact (hbd.bdHamiltonianDerivF_zero_eq_zero_iff hM hl hr).mp hstat

/-- For any stationary profile `rhoBar`, the normal boundary current `J_E(rhoBar) · n` vanishes at
`y ∈ ∂Ω` if and only if `f'(rhoBar(y)) = λ(y)`. -/
theorem IsStationaryProfile.current_normal_eq_zero_iff {M : DiffusiveMedium d}
    {E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {lam rhoBar : EuclideanSpace ℝ (Fin d) → ℝ}
    (hstat : IsStationaryProfile M E lam rhoBar) (hM : IsDiffusiveMedium M)
    (hbd : IsEquilibriumBoundary M) {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ frontier M.domain)
    (hl : lam y ∈ M.potentialRange) (hr : rhoBar y ∈ M.densityRange) :
    ⟪current M E rhoBar y, outerUnitNormal M.domain y⟫_ℝ = 0 ↔
      freeEnergyDeriv M (rhoBar y) = lam y := by
  rw [(isStationaryProfile_iff.mp hstat).2 y hy, neg_eq_zero]
  exact hbd.bdHamiltonianDerivF_zero_eq_zero_iff hM hl hr

/-- Nonequilibrium boundary characterization: for any stationary profile `rhoBar`, a nonvanishing
normal boundary current `J_E(rhoBar) · n ≠ 0` at `y ∈ ∂Ω` is equivalent to
`f'(rhoBar(y)) ≠ λ(y)`. -/
theorem IsStationaryProfile.current_normal_ne_zero_iff {M : DiffusiveMedium d}
    {E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {lam rhoBar : EuclideanSpace ℝ (Fin d) → ℝ}
    (hstat : IsStationaryProfile M E lam rhoBar) (hM : IsDiffusiveMedium M)
    (hbd : IsEquilibriumBoundary M) {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ frontier M.domain)
    (hl : lam y ∈ M.potentialRange) (hr : rhoBar y ∈ M.densityRange) :
    ⟪current M E rhoBar y, outerUnitNormal M.domain y⟫_ℝ ≠ 0 ↔
      freeEnergyDeriv M (rhoBar y) ≠ lam y :=
  not_congr (hstat.current_normal_eq_zero_iff hM hbd hy hl hr)

/-- Equilibrium quasi-potential functional
`V_{E, λ}(ρ) = ∫_Ω (f(ρ) - f(rhoBar) - f'(rhoBar) (ρ - rhoBar)) dx`. -/
def eqQuasiPotential (M : DiffusiveMedium d) (rhoBar rho : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ x in M.domain,
    (M.freeEnergy (rho x) - M.freeEnergy (rhoBar x) -
      freeEnergyDeriv M (rhoBar x) * (rho x - rhoBar x))

/-- Definitional expansion of `eqQuasiPotential`. -/
theorem eqQuasiPotential_def (M : DiffusiveMedium d)
    (rhoBar rho : EuclideanSpace ℝ (Fin d) → ℝ) :
    eqQuasiPotential M rhoBar rho =
      ∫ x in M.domain,
        (M.freeEnergy (rho x) - M.freeEnergy (rhoBar x) -
          freeEnergyDeriv M (rhoBar x) * (rho x - rhoBar x)) := by rfl

/-- Functional derivative `(δV_{E, λ} / δρ)(ρ)(x) = f'(ρ(x)) - f'(rhoBar(x))` of the equilibrium
quasi-potential. -/
def eqQuasiPotentialDeriv (M : DiffusiveMedium d) (rhoBar rho : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  freeEnergyDeriv M (rho x) - freeEnergyDeriv M (rhoBar x)

/-- Definitional expansion of `eqQuasiPotentialDeriv`. -/
theorem eqQuasiPotentialDeriv_def (M : DiffusiveMedium d)
    (rhoBar rho : EuclideanSpace ℝ (Fin d) → ℝ) :
    eqQuasiPotentialDeriv M rhoBar rho =
      fun x ↦ freeEnergyDeriv M (rho x) - freeEnergyDeriv M (rhoBar x) := by rfl

/-- Pointwise evaluation of `eqQuasiPotentialDeriv`. -/
@[simp, grind =]
theorem eqQuasiPotentialDeriv_apply (M : DiffusiveMedium d)
    (rhoBar rho : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    eqQuasiPotentialDeriv M rhoBar rho x =
      freeEnergyDeriv M (rho x) - freeEnergyDeriv M (rhoBar x) := by rfl

/-- The equilibrium quasi-potential vanishes at `rho = rhoBar`. -/
@[simp, grind =]
theorem eqQuasiPotential_self (M : DiffusiveMedium d) (rhoBar : EuclideanSpace ℝ (Fin d) → ℝ) :
    eqQuasiPotential M rhoBar rhoBar = 0 := by
  rw [eqQuasiPotential_def]; simp

/-- The functional derivative `eqQuasiPotentialDeriv` vanishes at `rho = rhoBar`. -/
theorem eqQuasiPotentialDeriv_self (M : DiffusiveMedium d)
    (rhoBar : EuclideanSpace ℝ (Fin d) → ℝ) :
    eqQuasiPotentialDeriv M rhoBar rhoBar = 0 := by
  ext x; simp

private lemma exists_ball_mapsTo_of_isCompact
    {U : Set (EuclideanSpace ℝ (Fin d))} {K : Set (EuclideanSpace ℝ (Fin d))} {W : Set ℝ}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) (hW : IsOpen W)
    {rho η : EuclideanSpace ℝ (Fin d) → ℝ} (hrho : ContinuousOn rho U) (hη : ContinuousOn η U)
    (hmaps : MapsTo rho U W) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, ∀ ε ∈ ball (0 : ℝ) δ, rho x + ε * η x ∈ W := by
  let g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦ rho p.2 + p.1 * η p.2
  have hg_cont : ContinuousOn g (Set.univ ×ˢ U) :=
    (hrho.comp continuousOn_snd (fun _ hp ↦ (Set.mem_prod.mp hp).2)).add
      (continuousOn_fst.mul (hη.comp continuousOn_snd (fun _ hp ↦ (Set.mem_prod.mp hp).2)))
  have hN_open : IsOpen ((Set.univ ×ˢ U) ∩ g ⁻¹' W) :=
    hg_cont.isOpen_inter_preimage (isOpen_univ.prod hU) hW
  have hNK : ({(0 : ℝ)} : Set ℝ) ×ˢ K ⊆ (Set.univ ×ˢ U) ∩ g ⁻¹' W := fun p ⟨hp1, hp2⟩ ↦ by
    have hp1' : p.1 = 0 := by simpa using hp1
    exact ⟨⟨mem_univ _, hKU hp2⟩, by simpa [g, hp1'] using hmaps (hKU hp2)⟩
  obtain ⟨u, v, hu_open, _, hu0, hvK, huv⟩ :=
    generalized_tube_lemma isCompact_singleton hK hN_open hNK
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hu_open 0 (hu0 (mem_singleton 0))
  exact ⟨δ, hδ, fun x hx ε hε ↦ (huv (Set.mk_mem_prod (hball hε) (hvK hx))).2⟩

/-- Gâteaux derivative of `eqQuasiPotential`: differentiating `eqQuasiPotential M rhoBar` at `rho`
in direction `η` yields `∫_Ω η(x) (f'(ρ(x)) - f'(rhoBar(x))) dx`. -/
theorem hasDerivAt_eqQuasiPotential_add_smul (M : DiffusiveMedium d) (hM : IsDiffusiveMedium M)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hΩU : closure M.domain ⊆ U)
    {rhoBar rho η : EuclideanSpace ℝ (Fin d) → ℝ}
    (hrhoBar : ContinuousOn rhoBar U) (hmapsBar : MapsTo rhoBar U M.densityRange)
    (hrho : ContinuousOn rho U) (hmaps : MapsTo rho U M.densityRange)
    (hη : ContinuousOn η U) :
    HasDerivAt (fun ε : ℝ ↦ eqQuasiPotential M rhoBar (rho + ε • η))
      (∫ x in M.domain, η x * eqQuasiPotentialDeriv M rhoBar rho x) 0 := by
  let X := EuclideanSpace ℝ (Fin d)
  let hΩ := hM.isBoundedLipschitzDomain
  have hKc := hM.isCompact_closure_domain
  obtain ⟨δ₁, hδ₁, hδ₁_maps⟩ := exists_ball_mapsTo_of_isCompact hU hKc hΩU hM.isOpen_densityRange
    hrho hη hmaps
  let δ : ℝ := δ₁ / 2
  have hδ : 0 < δ := half_pos hδ₁
  have hδ_maps : ∀ p ∈ closedBall (0 : ℝ) δ ×ˢ closure M.domain,
      rho p.2 + p.1 * η p.2 ∈ M.densityRange := fun p hp ↦ by
    have hp1 := hp.1
    rw [mem_closedBall, Real.dist_eq, sub_zero] at hp1
    exact hδ₁_maps p.2 hp.2 p.1
      (by rw [mem_ball, Real.dist_eq, sub_zero]; exact hp1.trans_lt (half_lt_self hδ₁))
  have hf_cont : ContinuousOn M.freeEnergy M.densityRange := hM.contDiffOn_freeEnergy.continuousOn
  have hfe : freeEnergyDeriv M = deriv M.freeEnergy := funext (freeEnergyDeriv_def M)
  have hdf_cont : ContinuousOn (freeEnergyDeriv M) M.densityRange := by
    rw [hfe]
    exact hM.contDiffOn_freeEnergy.continuousOn_deriv_of_isOpen hM.isOpen_densityRange
      (by norm_num)
  let Φ : ℝ → X → ℝ := fun ε x ↦
    M.freeEnergy ((rho + ε • η) x) - M.freeEnergy (rhoBar x) -
      freeEnergyDeriv M (rhoBar x) * ((rho + ε • η) x - rhoBar x)
  let Φ' : ℝ → X → ℝ := fun ε x ↦
    η x * (freeEnergyDeriv M (rho x + ε * η x) - freeEnergyDeriv M (rhoBar x))
  let Kprod : Set (ℝ × X) := closedBall (0 : ℝ) δ ×ˢ closure M.domain
  have hη_K : ContinuousOn (fun p : ℝ × X ↦ η p.2) Kprod :=
    hη.comp continuousOn_snd (fun _ hp ↦ hΩU (Set.mem_prod.mp hp).2)
  have hr_K : ContinuousOn (fun p : ℝ × X ↦ rho p.2 + p.1 * η p.2) Kprod :=
    (hrho.comp continuousOn_snd (fun _ hp ↦ hΩU (Set.mem_prod.mp hp).2)).add
      (continuousOn_fst.mul hη_K)
  have hbar_K : ContinuousOn (fun p : ℝ × X ↦ rhoBar p.2) Kprod :=
    hrhoBar.comp continuousOn_snd (fun _ hp ↦ hΩU (Set.mem_prod.mp hp).2)
  have hΦ'_cont : ContinuousOn (fun p : ℝ × X ↦ Φ' p.1 p.2) Kprod :=
    hη_K.mul ((hdf_cont.comp hr_K hδ_maps).sub
      (hdf_cont.comp hbar_K (fun _ hp ↦ hmapsBar (hΩU (Set.mem_prod.mp hp).2))))
  obtain ⟨C, hC⟩ := ((isCompact_closedBall 0 δ).prod hKc).exists_bound_of_continuousOn hΦ'_cont
  have hΦ_cont_ε : ∀ ε ∈ closedBall (0 : ℝ) δ, ContinuousOn (Φ ε) (closure M.domain) :=
    fun ε hε ↦ by
      have hr_ε : ContinuousOn (fun x ↦ rho x + ε * η x) (closure M.domain) :=
        (hrho.mono hΩU).add (continuousOn_const.mul (hη.mono hΩU))
      have hmaps_ε : MapsTo (fun x ↦ rho x + ε * η x) (closure M.domain) M.densityRange :=
        fun x hx ↦ hδ_maps (ε, x) ⟨hε, hx⟩
      have hmapsBar_cl : MapsTo rhoBar (closure M.domain) M.densityRange :=
        fun x hx ↦ hmapsBar (hΩU hx)
      have hc := ((hf_cont.comp hr_ε hmaps_ε).sub
        (hf_cont.comp (hrhoBar.mono hΩU) hmapsBar_cl)).sub
        ((hdf_cont.comp (hrhoBar.mono hΩU) hmapsBar_cl).mul (hr_ε.sub (hrhoBar.mono hΩU)))
      exact hc.congr fun x _ ↦ by simp [Φ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hΦ_meas : ∀ᶠ ε in 𝓝 (0 : ℝ),
      AEStronglyMeasurable (Φ ε) (volume.restrict M.domain) := by
    filter_upwards [ball_mem_nhds 0 hδ] with ε hε
    exact ((hΦ_cont_ε ε (ball_subset_closedBall hε)).mono subset_closure).aestronglyMeasurable
      hΩ.isOpen.measurableSet
  have hΦ_int0 : IntegrableOn (Φ 0) M.domain :=
    ((hΦ_cont_ε 0 (mem_closedBall_self hδ.le)).integrableOn_compact hKc).mono_set subset_closure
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
    have hr_in : rho x + ε * η x ∈ M.densityRange :=
      hδ_maps (ε, x) ⟨ball_subset_closedBall hε, subset_closure hx⟩
    have hf_at : HasDerivAt M.freeEnergy (freeEnergyDeriv M (rho x + ε * η x))
        (rho x + ε * η x) := by
      rw [freeEnergyDeriv_def]
      exact ((hM.contDiffOn_freeEnergy.differentiableOn (by norm_num) _ hr_in).differentiableAt
        (hM.isOpen_densityRange.mem_nhds hr_in)).hasDerivAt
    have hlin : HasDerivAt (fun s : ℝ ↦ rho x + s * η x) (η x) ε := by
      simpa [one_mul] using ((hasDerivAt_id ε).mul_const (η x)).const_add (rho x)
    have h1 := (hf_at.comp ε hlin).sub_const (M.freeEnergy (rhoBar x))
    have h2 := (hlin.sub_const (rhoBar x)).const_mul (freeEnergyDeriv M (rhoBar x))
    convert h1.sub h2 using 1
    · ext s; simp [Φ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    · dsimp only [Function.comp_def, Φ']; ring
  have : IsFiniteMeasure (volume.restrict M.domain) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (isBoundedLipschitzDomain_iff.mp hΩ).1.measure_lt_top⟩
  have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds 0 hδ)
    hΦ_meas hΦ_int0 hΦ'_meas hbd (integrable_const C) hdiff).2
  have heq : (fun ε : ℝ ↦ eqQuasiPotential M rhoBar (rho + ε • η)) =
      fun ε : ℝ ↦ ∫ x in M.domain, Φ ε x := funext fun _ ↦ eqQuasiPotential_def _ _ _
  rw [heq]
  convert hderiv using 1
  exact setIntegral_congr_fun hΩ.isOpen.measurableSet fun x _ ↦ by simp [Φ']

/-- Gradient of `eqQuasiPotentialDeriv M rhoBar rho` at a point `x ∈ U`. -/
theorem gradient_eqQuasiPotentialDeriv {M : DiffusiveMedium d} (hM : IsDiffusiveMedium M)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {rhoBar rho : EuclideanSpace ℝ (Fin d) → ℝ}
    (hrhoBar : ContDiffOn ℝ 1 rhoBar U) (hmapsBar : MapsTo rhoBar U M.densityRange)
    (hrho : ContDiffOn ℝ 1 rho U) (hmaps : MapsTo rho U M.densityRange)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U) :
    ∇ (eqQuasiPotentialDeriv M rhoBar rho) x =
      ∇ (fun z ↦ freeEnergyDeriv M (rho z)) x -
        ∇ (fun z ↦ freeEnergyDeriv M (rhoBar z)) x := by
  have hd_rho : DifferentiableAt ℝ rho x :=
    (hrho.differentiableOn one_ne_zero x hx).differentiableAt (hU.mem_nhds hx)
  have hd_bar : DifferentiableAt ℝ rhoBar x :=
    (hrhoBar.differentiableOn one_ne_zero x hx).differentiableAt (hU.mem_nhds hx)
  have hg1 := hasGradientAt_freeEnergyDeriv_comp hM hd_rho (hmaps hx)
  have hg2 := hasGradientAt_freeEnergyDeriv_comp hM hd_bar (hmapsBar hx)
  have hsub : HasGradientAt (eqQuasiPotentialDeriv M rhoBar rho)
      (freeEnergySecondDeriv M (rho x) • ∇ rho x -
        freeEnergySecondDeriv M (rhoBar x) • ∇ rhoBar x) x := by
    rw [eqQuasiPotentialDeriv_def, HasGradientAt, HasGradientAtFilter, map_sub]
    exact hg1.hasFDerivAt.sub hg2.hasFDerivAt
  rw [hsub.gradient, hg1.gradient, hg2.gradient]

/-- In an equilibrium state, the bulk Hamiltonian evaluated at `f'(ρ) - f'(rhoBar)` vanishes. -/
theorem bulkHamiltonian_eqQuasiPotentialDeriv_eq_zero (M : DiffusiveMedium d)
    (hM : IsDiffusiveMedium M) {E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {lam rhoBar rho : EuclideanSpace ℝ (Fin d) → ℝ} (heq : IsEquilibriumState M E lam rhoBar)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hΩU : closure M.domain ⊆ U)
    (hrhoBar : ContDiffOn ℝ 1 rhoBar U) (hmapsBar : MapsTo rhoBar U M.densityRange)
    (hrho : ContDiffOn ℝ 1 rho U) (hmaps : MapsTo rho U M.densityRange) :
    bulkHamiltonian M E rho (eqQuasiPotentialDeriv M rhoBar rho) = 0 := by
  rw [bulkHamiltonian_def]
  have hpt : EqOn (fun x ↦
      -⟪Matrix.toEuclideanLin (M.diffusivity (rho x)) (∇ rho x),
          ∇ (eqQuasiPotentialDeriv M rhoBar rho) x⟫_ℝ +
        ⟪Matrix.toEuclideanLin (M.mobility (rho x))
            (E x + ∇ (eqQuasiPotentialDeriv M rhoBar rho) x),
          ∇ (eqQuasiPotentialDeriv M rhoBar rho) x⟫_ℝ)
      (fun _ ↦ (0 : ℝ)) M.domain := fun x hx ↦ by
    have hxU : x ∈ U := hΩU (subset_closure hx)
    have hd_rho : DifferentiableAt ℝ rho x :=
      (hrho.differentiableOn one_ne_zero x hxU).differentiableAt (hU.mem_nhds hxU)
    have hE_eq := heq.eq_gradient_freeEnergyDeriv hM hU hΩU hrhoBar hmapsBar hx
    have hgrad := gradient_eqQuasiPotentialDeriv hM hU hrhoBar hmapsBar hrho hmaps hxU
    have hsum : E x + ∇ (eqQuasiPotentialDeriv M rhoBar rho) x =
        ∇ (fun z ↦ freeEnergyDeriv M (rho z)) x := by rw [hE_eq, hgrad]; abel
    dsimp only
    rw [hsum, mobility_grad_freeEnergyDeriv_eq_diffusivity_grad hM hd_rho (hmaps hxU),
      neg_add_cancel]
  rw [setIntegral_congr_fun hM.isBoundedLipschitzDomain.isOpen.measurableSet hpt, integral_zero]

/-- In an equilibrium state, `bdHamiltonian` at `f'(ρ) - f'(rhoBar)` coincides with
`bdHamiltonian` at `f'(ρ) - λ`. -/
theorem bdHamiltonian_eqQuasiPotentialDeriv_eq_sub_lam (M : DiffusiveMedium d)
    (hM : IsDiffusiveMedium M) (hbd : IsEquilibriumBoundary M)
    {E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {lam rhoBar rho : EuclideanSpace ℝ (Fin d) → ℝ} (heq : IsEquilibriumState M E lam rhoBar)
    (hlam : MapsTo lam (frontier M.domain) M.potentialRange)
    (hmapsBar : MapsTo rhoBar (frontier M.domain) M.densityRange) :
    bdHamiltonian M lam rho (eqQuasiPotentialDeriv M rhoBar rho) =
      bdHamiltonian M lam rho (fun y ↦ freeEnergyDeriv M (rho y) - lam y) := by
  simp_rw [bdHamiltonian_def]
  have hfr_ae : ∀ᵐ y ∂TauCeti.PDE.euclideanSurfaceMeasure M.domain, y ∈ frontier M.domain := by
    rw [TauCeti.PDE.euclideanSurfaceMeasure_def]
    exact ae_restrict_mem isClosed_frontier.measurableSet
  refine integral_congr_ae (hfr_ae.mono fun y hy ↦ ?_)
  dsimp only
  rw [eqQuasiPotentialDeriv_apply,
    heq.freeEnergyDeriv_eq_lam_frontier hM hbd hy (hlam hy) (hmapsBar hy)]

/-- In an equilibrium state, the boundary Hamiltonian evaluated at `f'(ρ) - f'(rhoBar)` vanishes. -/
theorem bdHamiltonian_eqQuasiPotentialDeriv_eq_zero (M : DiffusiveMedium d)
    (hM : IsDiffusiveMedium M) (hbd : IsEquilibriumBoundary M)
    {E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {lam rhoBar rho : EuclideanSpace ℝ (Fin d) → ℝ} (heq : IsEquilibriumState M E lam rhoBar)
    (hlam : MapsTo lam (frontier M.domain) M.potentialRange)
    (hmapsBar : MapsTo rhoBar (frontier M.domain) M.densityRange)
    (hmaps : MapsTo rho (frontier M.domain) M.densityRange) :
    bdHamiltonian M lam rho (eqQuasiPotentialDeriv M rhoBar rho) = 0 := by
  rw [bdHamiltonian_eqQuasiPotentialDeriv_eq_sub_lam M hM hbd heq hlam hmapsBar, bdHamiltonian_def]
  have hfr_ae : ∀ᵐ y ∂TauCeti.PDE.euclideanSurfaceMeasure M.domain, y ∈ frontier M.domain := by
    rw [TauCeti.PDE.euclideanSurfaceMeasure_def]
    exact ae_restrict_mem isClosed_frontier.measurableSet
  have hae : (fun y ↦ bdMoment M (lam y) (rho y) (freeEnergyDeriv M (rho y) - lam y) * M.kappa y)
      =ᵐ[TauCeti.PDE.euclideanSurfaceMeasure M.domain] 0 := by
    refine hfr_ae.mono fun y hy ↦ ?_
    dsimp only
    rw [(isEquilibriumBoundary_iff.mp hbd (lam y) (hlam hy) (rho y) (hmaps hy)).2.1, zero_mul,
      Pi.zero_apply]
  rw [integral_congr_ae hae, Pi.zero_def, integral_zero]

/-- In an equilibrium state, `eqQuasiPotentialDeriv M rhoBar` solves the stationary
Hamilton–Jacobi equation at every admissible `C¹` profile `rho`. -/
theorem solvesHamiltonJacobi_eqQuasiPotentialDeriv (M : DiffusiveMedium d)
    (hM : IsDiffusiveMedium M) (hbd : IsEquilibriumBoundary M)
    {E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {lam rhoBar rho : EuclideanSpace ℝ (Fin d) → ℝ} (heq : IsEquilibriumState M E lam rhoBar)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hΩU : closure M.domain ⊆ U)
    (hlam : MapsTo lam (frontier M.domain) M.potentialRange)
    (hrhoBar : ContDiffOn ℝ 1 rhoBar U) (hmapsBar : MapsTo rhoBar U M.densityRange)
    (hrho : ContDiffOn ℝ 1 rho U) (hmaps : MapsTo rho U M.densityRange) :
    SolvesHamiltonJacobi M E lam (eqQuasiPotentialDeriv M rhoBar) rho := by
  have hfrU : frontier M.domain ⊆ U := frontier_subset_closure.trans hΩU
  rw [solvesHamiltonJacobi_iff, hamiltonian_def,
    bulkHamiltonian_eqQuasiPotentialDeriv_eq_zero M hM heq hU hΩU hrhoBar hmapsBar hrho hmaps,
    bdHamiltonian_eqQuasiPotentialDeriv_eq_zero M hM hbd heq hlam (hmapsBar.mono_left hfrU)
      (hmaps.mono_left hfrU),
    add_zero]

end EquilibriumQuasiPotential

/-! ### 4. Adjoint Hamiltonian, Adjoint Hydrodynamic PDE, and Currents -/

section AdjointAndCurrents

variable {d : ℕ}

/-- Adjoint bulk Hamiltonian `ℋ^{†, bulk}_{E, λ}(ρ, F) = ℋ^{bulk}_E(ρ, VDeriv(ρ) - F)`. -/
def adjointBulkHamiltonian (M : DiffusiveMedium d)
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (VDeriv : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (rho F : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  bulkHamiltonian M E rho (VDeriv rho - F)

/-- Definitional expansion of `adjointBulkHamiltonian`. -/
theorem adjointBulkHamiltonian_def (M : DiffusiveMedium d)
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (VDeriv : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (rho F : EuclideanSpace ℝ (Fin d) → ℝ) :
    adjointBulkHamiltonian M E VDeriv rho F = bulkHamiltonian M E rho (VDeriv rho - F) := by rfl

/-- Adjoint boundary Hamiltonian `ℋ^{†, bd}_{E, λ}(ρ, F) = ℋ^{bd}_λ(ρ, VDeriv(ρ) - F)`. -/
def adjointBdHamiltonian (M : DiffusiveMedium d) (lam : EuclideanSpace ℝ (Fin d) → ℝ)
    (VDeriv : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (rho F : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  bdHamiltonian M lam rho (VDeriv rho - F)

/-- Definitional expansion of `adjointBdHamiltonian`. -/
theorem adjointBdHamiltonian_def (M : DiffusiveMedium d) (lam : EuclideanSpace ℝ (Fin d) → ℝ)
    (VDeriv : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (rho F : EuclideanSpace ℝ (Fin d) → ℝ) :
    adjointBdHamiltonian M lam VDeriv rho F = bdHamiltonian M lam rho (VDeriv rho - F) := by rfl

/-- Total adjoint Hamiltonian `ℋ^†_{E, λ}(ρ, F) = ℋ_{E, λ}(ρ, VDeriv(ρ) - F)`. -/
def adjointHamiltonian (M : DiffusiveMedium d)
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (lam : EuclideanSpace ℝ (Fin d) → ℝ)
    (VDeriv : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (rho F : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  hamiltonian M E lam rho (VDeriv rho - F)

/-- Definitional expansion of `adjointHamiltonian`. -/
theorem adjointHamiltonian_def (M : DiffusiveMedium d)
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (lam : EuclideanSpace ℝ (Fin d) → ℝ)
    (VDeriv : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (rho F : EuclideanSpace ℝ (Fin d) → ℝ) :
    adjointHamiltonian M E lam VDeriv rho F = hamiltonian M E lam rho (VDeriv rho - F) := by rfl

/-- Decomposition of `adjointHamiltonian` into bulk and boundary adjoint Hamiltonians. -/
theorem adjointHamiltonian_eq_add (M : DiffusiveMedium d)
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (lam : EuclideanSpace ℝ (Fin d) → ℝ)
    (VDeriv : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (rho F : EuclideanSpace ℝ (Fin d) → ℝ) :
    adjointHamiltonian M E lam VDeriv rho F =
      adjointBulkHamiltonian M E VDeriv rho F + adjointBdHamiltonian M lam VDeriv rho F := by
  rw [adjointHamiltonian_def, hamiltonian_def, adjointBulkHamiltonian_def,
    adjointBdHamiltonian_def]

/-- Evaluation of `adjointHamiltonian` at `F = 0`. -/
@[simp, grind =]
theorem adjointHamiltonian_zero (M : DiffusiveMedium d)
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (lam : EuclideanSpace ℝ (Fin d) → ℝ)
    (VDeriv : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (rho : EuclideanSpace ℝ (Fin d) → ℝ) :
    adjointHamiltonian M E lam VDeriv rho 0 = hamiltonian M E lam rho (VDeriv rho) := by
  rw [adjointHamiltonian_def, sub_zero]

/-- When `VDeriv` solves the Hamilton–Jacobi equation at `rho`, `adjointHamiltonian` vanishes at
`F = 0`. -/
theorem adjointHamiltonian_zero_eq_zero_of_solvesHamiltonJacobi (M : DiffusiveMedium d)
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (lam : EuclideanSpace ℝ (Fin d) → ℝ)
    {VDeriv : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    {rho : EuclideanSpace ℝ (Fin d) → ℝ} (hHJ : SolvesHamiltonJacobi M E lam VDeriv rho) :
    adjointHamiltonian M E lam VDeriv rho 0 = 0 := by
  rw [adjointHamiltonian_zero, solvesHamiltonJacobi_iff.mp hHJ]

/-- Adjoint Lagrangian `ℒ^†_{E, λ}(ρ, γ) = sup_{F ∈ ℱ} (∫_Ω γ F dx - ℋ^†_{E, λ}(ρ, F))` relative
to a test momentum class `ℱ`. -/
def adjointLagrangianOn (M : DiffusiveMedium d)
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (lam : EuclideanSpace ℝ (Fin d) → ℝ)
    (VDeriv : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ℱ : Set (EuclideanSpace ℝ (Fin d) → ℝ)) (rho gamma : EuclideanSpace ℝ (Fin d) → ℝ) : EReal :=
  ⨆ F ∈ ℱ, ((domainInner M.domain gamma F - adjointHamiltonian M E lam VDeriv rho F : ℝ) : EReal)

/-- Definitional expansion of `adjointLagrangianOn`. -/
theorem adjointLagrangianOn_def (M : DiffusiveMedium d)
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (lam : EuclideanSpace ℝ (Fin d) → ℝ)
    (VDeriv : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ℱ : Set (EuclideanSpace ℝ (Fin d) → ℝ)) (rho gamma : EuclideanSpace ℝ (Fin d) → ℝ) :
    adjointLagrangianOn M E lam VDeriv ℱ rho gamma =
      ⨆ F ∈ ℱ,
        ((domainInner M.domain gamma F - adjointHamiltonian M E lam VDeriv rho F : ℝ) : EReal) := by
  rfl

/-- Unconstrained adjoint Lagrangian over `Set.univ`. -/
def adjointLagrangianExt (M : DiffusiveMedium d)
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (lam : EuclideanSpace ℝ (Fin d) → ℝ)
    (VDeriv : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (rho gamma : EuclideanSpace ℝ (Fin d) → ℝ) : EReal :=
  adjointLagrangianOn M E lam VDeriv Set.univ rho gamma

/-- Definitional expansion of `adjointLagrangianExt`. -/
theorem adjointLagrangianExt_def (M : DiffusiveMedium d)
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (lam : EuclideanSpace ℝ (Fin d) → ℝ)
    (VDeriv : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (rho gamma : EuclideanSpace ℝ (Fin d) → ℝ) :
    adjointLagrangianExt M E lam VDeriv rho gamma =
      adjointLagrangianOn M E lam VDeriv Set.univ rho gamma := by rfl

/-- Time-reversal duality between the adjoint and forward Lagrangians: when `ℱ` is invariant under
`F ↦ VDeriv rho - F` and the spatial pairings with `gamma` are integrable on `M.domain`,
`ℒ^†_{E, λ}(ρ, γ) = ℒ_{E, λ}(ρ, -γ) + ∫_Ω VDeriv(ρ) γ dx`. -/
theorem adjointLagrangianOn_eq (M : DiffusiveMedium d)
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (lam : EuclideanSpace ℝ (Fin d) → ℝ)
    (VDeriv : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    {ℱ : Set (EuclideanSpace ℝ (Fin d) → ℝ)} {rho gamma : EuclideanSpace ℝ (Fin d) → ℝ}
    (hℱ_symm : ∀ F, F ∈ ℱ ↔ VDeriv rho - F ∈ ℱ)
    (hV_int : IntegrableOn (fun x ↦ VDeriv rho x * gamma x) M.domain)
    (hℱ_int : ∀ F ∈ ℱ, IntegrableOn (fun x ↦ gamma x * F x) M.domain) :
    adjointLagrangianOn M E lam VDeriv ℱ rho gamma =
      lagrangianOn M E lam ℱ rho (-gamma) +
        ((domainInner M.domain (VDeriv rho) gamma : ℝ) : EReal) := by
  have hreidx : adjointLagrangianOn M E lam VDeriv ℱ rho gamma =
      ⨆ F' ∈ ℱ, ((domainInner M.domain gamma (VDeriv rho - F') -
        hamiltonian M E lam rho F' : ℝ) : EReal) := by
    rw [adjointLagrangianOn_def]
    refine le_antisymm (iSup₂_le fun F hF ↦ ?_) (iSup₂_le fun F' hF' ↦ ?_)
    · have hF' : VDeriv rho - F ∈ ℱ := (hℱ_symm F).mp hF
      have hsub := sub_sub_cancel (VDeriv rho) F
      rw [adjointHamiltonian_def]
      simpa only [hsub] using le_biSup
        (fun G ↦ ((domainInner M.domain gamma (VDeriv rho - G) -
          hamiltonian M E lam rho G : ℝ) : EReal)) hF'
    · have hF : VDeriv rho - F' ∈ ℱ :=
        (hℱ_symm (VDeriv rho - F')).mpr (by rwa [sub_sub_cancel])
      have hle := le_biSup (fun G ↦
        ((domainInner M.domain gamma G - adjointHamiltonian M E lam VDeriv rho G : ℝ) : EReal)) hF
      simpa only [adjointHamiltonian_def, sub_sub_cancel] using hle
  rw [hreidx]
  have hterm : ∀ F' ∈ ℱ,
      ((domainInner M.domain gamma (VDeriv rho - F') - hamiltonian M E lam rho F' : ℝ) : EReal) =
        ((domainInner M.domain (-gamma) F' - hamiltonian M E lam rho F' : ℝ) : EReal) +
          ((domainInner M.domain (VDeriv rho) gamma : ℝ) : EReal) := fun F' hF' ↦ by
    have hsub : domainInner M.domain gamma (VDeriv rho - F') =
        domainInner M.domain (VDeriv rho) gamma - domainInner M.domain gamma F' := by
      simp_rw [domainInner_def]
      have hpt : (fun x ↦ gamma x * (VDeriv rho - F') x) =
          fun x ↦ VDeriv rho x * gamma x - gamma x * F' x := by
        ext x; simp only [Pi.sub_apply]; ring
      rw [hpt, integral_sub hV_int (hℱ_int F' hF')]
    rw [hsub, domainInner_neg_left, ← EReal.coe_add]
    congr 1
    ring
  let g : (EuclideanSpace ℝ (Fin d) → ℝ) → EReal :=
    fun F' ↦ ((domainInner M.domain (-gamma) F' - hamiltonian M E lam rho F' : ℝ) : EReal)
  have hsup_eq : (⨆ F' ∈ ℱ,
      ((domainInner M.domain gamma (VDeriv rho - F') - hamiltonian M E lam rho F' : ℝ) : EReal)) =
      ⨆ p : ℱ, (g p.1 + ((domainInner M.domain (VDeriv rho) gamma : ℝ) : EReal)) := by
    rw [← iSup_subtype'']
    exact iSup_congr fun p ↦ hterm p.1 p.2
  rw [hsup_eq, ← EReal.iSup_add_coe, iSup_subtype'' ℱ g, ← lagrangianOn_def]

/-- Adjoint current `J^†_{E, λ}(ρ)(x) = -J_E(ρ)(x) - 2 σ(ρ(x)) ∇(VDeriv(ρ))(x)`. -/
def adjointCurrent (M : DiffusiveMedium d)
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (VDeriv : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (rho : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  -current M E rho x - (2 : ℝ) • Matrix.toEuclideanLin (M.mobility (rho x)) (∇ (VDeriv rho) x)

/-- Definitional expansion of `adjointCurrent`. -/
theorem adjointCurrent_def (M : DiffusiveMedium d)
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (VDeriv : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (rho : EuclideanSpace ℝ (Fin d) → ℝ) :
    adjointCurrent M E VDeriv rho = fun x ↦
      -current M E rho x -
        (2 : ℝ) • Matrix.toEuclideanLin (M.mobility (rho x)) (∇ (VDeriv rho) x) := by rfl

/-- Pointwise evaluation of `adjointCurrent`. -/
@[simp, grind =]
theorem adjointCurrent_apply (M : DiffusiveMedium d)
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (VDeriv : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (rho : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    adjointCurrent M E VDeriv rho x =
      -current M E rho x -
        (2 : ℝ) • Matrix.toEuclideanLin (M.mobility (rho x)) (∇ (VDeriv rho) x) := by rfl

private lemma continuousOn_gradient_of_contDiffOn_one
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiffOn ℝ 1 f U) :
    ContinuousOn (∇ f) U := by
  have hfd : ContinuousOn (fderiv ℝ f) U := fun _ hx ↦
    ((hf.contDiffAt (hU.mem_nhds hx)).continuousAt_fderiv one_ne_zero).continuousWithinAt
  have heq : ∇ f = fun x ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
      (fderiv ℝ f x) := funext fun _ ↦ rfl
  rw [heq]
  exact ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous).comp_continuousOn
    hfd

private lemma continuousOn_toEuclideanLin_comp
    {U : Set (EuclideanSpace ℝ (Fin d))} {W : Set ℝ} (A : ℝ → Matrix (Fin d) (Fin d) ℝ)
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

/-- Quadratic-current decomposition of the adjoint bulk Hamiltonian: up to the `F`-independent
integral `∫_Ω ⟪J_E(ρ) + σ(ρ) ∇(VDeriv(ρ)), ∇(VDeriv(ρ))⟫ dx`, `adjointBulkHamiltonian` has the
same structure as `bulkHamiltonian` with `J_E(ρ)` replaced by `J^†_{E, λ}(ρ)`. -/
theorem adjointBulkHamiltonian_eq_adjointCurrent_add (M : DiffusiveMedium d)
    (hM : IsDiffusiveMedium M)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hΩU : closure M.domain ⊆ U)
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (VDeriv : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (rho F : EuclideanSpace ℝ (Fin d) → ℝ)
    (hE : ContinuousOn E U) (hrho : ContDiffOn ℝ 1 rho U) (hmaps : MapsTo rho U M.densityRange)
    (hV : ContDiffOn ℝ 1 (VDeriv rho) U) (hF : ContDiffOn ℝ 1 F U) :
    adjointBulkHamiltonian M E VDeriv rho F =
      (∫ x in M.domain, ⟪adjointCurrent M E VDeriv rho x, ∇ F x⟫_ℝ) +
        (∫ x in M.domain, ⟪∇ F x, Matrix.toEuclideanLin (M.mobility (rho x)) (∇ F x)⟫_ℝ) +
        ∫ x in M.domain,
          ⟪current M E rho x + Matrix.toEuclideanLin (M.mobility (rho x)) (∇ (VDeriv rho) x),
            ∇ (VDeriv rho) x⟫_ℝ := by
  let hΩ := hM.isBoundedLipschitzDomain
  have hKc := hM.isCompact_closure_domain
  have hgρ : ContinuousOn (∇ rho) U := continuousOn_gradient_of_contDiffOn_one hU hrho
  have hgV : ContinuousOn (∇ (VDeriv rho)) U := continuousOn_gradient_of_contDiffOn_one hU hV
  have hgF : ContinuousOn (∇ F) U := continuousOn_gradient_of_contDiffOn_one hU hF
  have hcur_c : ContinuousOn (current M E rho) U := by
    have hD := continuousOn_toEuclideanLin_comp M.diffusivity
      (fun i j ↦ (hM.contDiffOn_diffusivity i j).continuousOn) hrho.continuousOn hmaps hgρ
    have hS := continuousOn_toEuclideanLin_comp M.mobility
      (fun i j ↦ (hM.contDiffOn_mobility i j).continuousOn) hrho.continuousOn hmaps hE
    exact (hD.neg.add hS).congr fun x _ ↦ (current_apply M E rho x).symm
  have hSV_c := continuousOn_toEuclideanLin_comp M.mobility
    (fun i j ↦ (hM.contDiffOn_mobility i j).continuousOn) hrho.continuousOn hmaps hgV
  have hSF_c := continuousOn_toEuclideanLin_comp M.mobility
    (fun i j ↦ (hM.contDiffOn_mobility i j).continuousOn) hrho.continuousOn hmaps hgF
  have hadj_c : ContinuousOn (adjointCurrent M E VDeriv rho) U := by
    rw [adjointCurrent_def]
    exact hcur_c.neg.sub (hSV_c.const_smul (2 : ℝ))
  let i1 := fun x ↦ ⟪adjointCurrent M E VDeriv rho x, ∇ F x⟫_ℝ
  let i2 := fun x ↦ ⟪∇ F x, Matrix.toEuclideanLin (M.mobility (rho x)) (∇ F x)⟫_ℝ
  let i3 := fun x ↦
    ⟪current M E rho x + Matrix.toEuclideanLin (M.mobility (rho x)) (∇ (VDeriv rho) x),
      ∇ (VDeriv rho) x⟫_ℝ
  have hi1 : IntegrableOn i1 M.domain :=
    ((continuous_inner.comp_continuousOn (hadj_c.prodMk hgF)).mono hΩU).integrableOn_compact
      hKc |>.mono_set subset_closure
  have hi2 : IntegrableOn i2 M.domain :=
    ((continuous_inner.comp_continuousOn (hgF.prodMk hSF_c)).mono hΩU).integrableOn_compact
      hKc |>.mono_set subset_closure
  have hi3 : IntegrableOn i3 M.domain :=
    ((continuous_inner.comp_continuousOn ((hcur_c.add hSV_c).prodMk hgV)).mono
      hΩU).integrableOn_compact hKc |>.mono_set subset_closure
  have hpt : EqOn (fun x ↦
      -⟪Matrix.toEuclideanLin (M.diffusivity (rho x)) (∇ rho x), ∇ (VDeriv rho - F) x⟫_ℝ +
        ⟪Matrix.toEuclideanLin (M.mobility (rho x)) (E x + ∇ (VDeriv rho - F) x),
          ∇ (VDeriv rho - F) x⟫_ℝ)
      (fun x ↦ i1 x + i2 x + i3 x) M.domain := fun x hx ↦ by
    have hxU : x ∈ U := hΩU (subset_closure hx)
    have hVx : DifferentiableAt ℝ (VDeriv rho) x :=
      (hV.differentiableOn one_ne_zero x hxU).differentiableAt (hU.mem_nhds hxU)
    have hFx : DifferentiableAt ℝ F x :=
      (hF.differentiableOn one_ne_zero x hxU).differentiableAt (hU.mem_nhds hxU)
    have hgsub : HasGradientAt (VDeriv rho - F) (∇ (VDeriv rho) x - ∇ F x) x := by
      rw [HasGradientAt, HasGradientAtFilter, map_sub]
      exact hVx.hasGradientAt.hasFDerivAt.sub hFx.hasGradientAt.hasFDerivAt
    have hHerm : (M.mobility (rho x)).IsHermitian :=
      (hM.posDef_mobility (hmaps hxU)).isHermitian
    have hsymm : ⟪∇ F x, Matrix.toEuclideanLin (M.mobility (rho x)) (∇ (VDeriv rho) x)⟫_ℝ =
        ⟪Matrix.toEuclideanLin (M.mobility (rho x)) (∇ (VDeriv rho) x), ∇ F x⟫_ℝ :=
      real_inner_comm _ _
    have hsymmV :
        ⟪∇ (VDeriv rho) x, Matrix.toEuclideanLin (M.mobility (rho x)) (∇ (VDeriv rho) x)⟫_ℝ =
        ⟪Matrix.toEuclideanLin (M.mobility (rho x)) (∇ (VDeriv rho) x), ∇ (VDeriv rho) x⟫_ℝ :=
      real_inner_comm _ _
    have hsymmFV : ⟪∇ (VDeriv rho) x, Matrix.toEuclideanLin (M.mobility (rho x)) (∇ F x)⟫_ℝ =
        ⟪Matrix.toEuclideanLin (M.mobility (rho x)) (∇ (VDeriv rho) x), ∇ F x⟫_ℝ :=
      (inner_toEuclideanLin_comm hHerm _ _).symm
    dsimp only [i1, i2, i3]
    rw [bulkHamiltonian_integrand_eq_current, hgsub.gradient, adjointCurrent_apply]
    simp only [map_sub, inner_sub_left, inner_sub_right, inner_add_left, inner_neg_left,
      inner_smul_left, starRingEnd_apply, star_trivial, hsymm, hsymmV, hsymmFV]
    ring
  rw [adjointBulkHamiltonian_def, bulkHamiltonian_def,
    setIntegral_congr_fun hΩ.isOpen.measurableSet hpt]
  have hs1 := integral_add (hi1.add hi2) hi3
  have hs2 := integral_add hi1 hi2
  dsimp only [Pi.add_apply] at hs1 hs2
  rw [hs1, hs2]

/-- Classical solution predicate for the adjoint hydrodynamic equation:
`∂_t u + ∇ · J^†_{E(t), λ(t)}(u) = 0` on `M.domain` and
`J^†_{E(t), λ(t)}(u) · n = δℋ^{bd}_{λ(t)} / δF (u, VDeriv(t)(u))` on `∂Ω`. -/
def SolvesAdjointHydrodynamicEq (M : DiffusiveMedium d)
    (E : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (lam : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (VDeriv : ℝ → (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (I : Set ℝ) (u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  (∀ t ∈ I, ∀ x ∈ M.domain,
    HasDerivAt (fun s ↦ u s x) (-(divergence (adjointCurrent M (E t) (VDeriv t) (u t)) x)) t) ∧
  (∀ t ∈ I, ∀ y ∈ frontier M.domain,
    ⟪adjointCurrent M (E t) (VDeriv t) (u t) y, outerUnitNormal M.domain y⟫_ℝ =
      bdHamiltonianDerivF M (lam t) (u t) (VDeriv t (u t)) y)

/-- Definitional expansion of `SolvesAdjointHydrodynamicEq`. -/
theorem solvesAdjointHydrodynamicEq_def (M : DiffusiveMedium d)
    (E : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (lam : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (VDeriv : ℝ → (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (I : Set ℝ) (u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    SolvesAdjointHydrodynamicEq M E lam VDeriv I u =
      ((∀ t ∈ I, ∀ x ∈ M.domain,
        HasDerivAt (fun s ↦ u s x)
          (-(divergence (adjointCurrent M (E t) (VDeriv t) (u t)) x)) t) ∧
      (∀ t ∈ I, ∀ y ∈ frontier M.domain,
        ⟪adjointCurrent M (E t) (VDeriv t) (u t) y, outerUnitNormal M.domain y⟫_ℝ =
          bdHamiltonianDerivF M (lam t) (u t) (VDeriv t (u t)) y)) := by rfl

/-- Characterization of `SolvesAdjointHydrodynamicEq`. -/
@[simp, grind =]
theorem solvesAdjointHydrodynamicEq_iff {M : DiffusiveMedium d}
    {E : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {lam : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {VDeriv : ℝ → (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    {I : Set ℝ} {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} :
    SolvesAdjointHydrodynamicEq M E lam VDeriv I u ↔
      (∀ t ∈ I, ∀ x ∈ M.domain,
        HasDerivAt (fun s ↦ u s x)
          (-(divergence (adjointCurrent M (E t) (VDeriv t) (u t)) x)) t) ∧
      (∀ t ∈ I, ∀ y ∈ frontier M.domain,
        ⟪adjointCurrent M (E t) (VDeriv t) (u t) y, outerUnitNormal M.domain y⟫_ℝ =
          bdHamiltonianDerivF M (lam t) (u t) (VDeriv t (u t)) y) := by rfl

/-- Gâteaux `F`-variation of `adjointHamiltonian` at `F = 0` along `ψ`, recovering the bulk drift
`-∇ · J^†_{E, λ}(ρ)` and the boundary residual `J^†_{E, λ}(ρ) · n - δℋ^{bd}_λ / δF (ρ, VDeriv(ρ))`
of the adjoint hydrodynamic equation. -/
theorem hasDerivAt_adjointHamiltonian_zero_add_smul_right (M : DiffusiveMedium d)
    (hM : IsDiffusiveMedium M)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hΩU : closure M.domain ⊆ U)
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (lam : EuclideanSpace ℝ (Fin d) → ℝ)
    (VDeriv : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (rho ψ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hE : ContDiffOn ℝ 1 E U) (hrho : ContDiffOn ℝ 2 rho U) (hmaps : MapsTo rho U M.densityRange)
    (hV : ContDiffOn ℝ 2 (VDeriv rho) U) (hψ : ContDiffOn ℝ 1 ψ U) {δ : ℝ} (hδ : 0 < δ)
    (h_int : ∀ y ∈ frontier M.domain, ∀ ε ∈ ball (0 : ℝ) δ,
      IsFiniteMeasure (M.bdJumpMeasure (lam y) (rho y)) ∧
      ∃ pLo pHi : ℝ, pLo < VDeriv rho y - ε * ψ y ∧ VDeriv rho y - ε * ψ y < pHi ∧
        Integrable (fun x : ℝ ↦ Real.exp (pLo * x)) (M.bdJumpMeasure (lam y) (rho y)) ∧
        Integrable (fun x : ℝ ↦ Real.exp (pHi * x)) (M.bdJumpMeasure (lam y) (rho y)))
    (h_meas : ∀ᶠ ε in 𝓝 (0 : ℝ), AEStronglyMeasurable
      (fun y ↦ bdMoment M (lam y) (rho y) ((VDeriv rho - ε • ψ) y) * M.kappa y)
      (TauCeti.PDE.euclideanSurfaceMeasure M.domain))
    (h_int0 : Integrable (fun y ↦ bdMoment M (lam y) (rho y) (VDeriv rho y) * M.kappa y)
      (TauCeti.PDE.euclideanSurfaceMeasure M.domain))
    (h_meas' : AEStronglyMeasurable
      (fun y ↦ ψ y * bdHamiltonianDerivF M lam rho (VDeriv rho) y)
      (TauCeti.PDE.euclideanSurfaceMeasure M.domain))
    {C : ℝ} (hbound : ∀ y ∈ frontier M.domain, ∀ ε ∈ ball (0 : ℝ) δ,
      ‖ψ y * bdHamiltonianDerivF M lam rho (VDeriv rho - ε • ψ) y‖ ≤ C) :
    HasDerivAt (fun ε : ℝ ↦ adjointHamiltonian M E lam VDeriv rho (0 + ε • ψ))
      ((∫ x in M.domain, ψ x * (-(divergence (adjointCurrent M E VDeriv rho) x))) +
        ∫ y, ψ y * (⟪adjointCurrent M E VDeriv rho y, outerUnitNormal M.domain y⟫_ℝ -
            bdHamiltonianDerivF M lam rho (VDeriv rho) y)
          ∂TauCeti.PDE.euclideanSurfaceMeasure M.domain) 0 := by
  have hsub_eq : ∀ ε : ℝ, VDeriv rho - (0 + ε • ψ) = VDeriv rho + ε • (-ψ) := fun ε ↦ by
    ext x; simp [sub_eq_add_neg]
  have h_int' : ∀ y ∈ frontier M.domain, ∀ ε ∈ ball (0 : ℝ) δ,
      IsFiniteMeasure (M.bdJumpMeasure (lam y) (rho y)) ∧
      ∃ pLo pHi : ℝ, pLo < VDeriv rho y + ε * (-ψ) y ∧ VDeriv rho y + ε * (-ψ) y < pHi ∧
        Integrable (fun x : ℝ ↦ Real.exp (pLo * x)) (M.bdJumpMeasure (lam y) (rho y)) ∧
        Integrable (fun x : ℝ ↦ Real.exp (pHi * x)) (M.bdJumpMeasure (lam y) (rho y)) :=
    fun y hy ε hε ↦ by simpa only [Pi.neg_apply, mul_neg, ← sub_eq_add_neg] using h_int y hy ε hε
  have h_meas1 : ∀ᶠ ε in 𝓝 (0 : ℝ), AEStronglyMeasurable
      (fun y ↦ bdMoment M (lam y) (rho y) ((VDeriv rho + ε • (-ψ)) y) * M.kappa y)
      (TauCeti.PDE.euclideanSurfaceMeasure M.domain) :=
    h_meas.mono fun ε hε ↦ hε.congr (Eventually.of_forall fun y ↦ by simp [sub_eq_add_neg])
  have h_meas2 := h_meas'.neg.congr (Eventually.of_forall fun y ↦
    (neg_mul (ψ y) (bdHamiltonianDerivF M lam rho (VDeriv rho) y)).symm)
  have hbound' : ∀ y ∈ frontier M.domain, ∀ ε ∈ ball (0 : ℝ) δ,
      ‖(-ψ) y * bdHamiltonianDerivF M lam rho (VDeriv rho + ε • (-ψ)) y‖ ≤ C := fun y hy ε hε ↦ by
    have heq_f : VDeriv rho + ε • (-ψ) = VDeriv rho - ε • ψ := by ext z; simp [sub_eq_add_neg]
    rw [heq_f, Pi.neg_apply, neg_mul, norm_neg]
    exact hbound y hy ε hε
  have hbase := hasDerivAt_hamiltonian_add_smul_right M hM hU hΩU E lam rho (VDeriv rho) (-ψ)
    hE hrho hmaps hV hψ.neg hδ h_int' h_meas1 h_int0 h_meas2 hbound'
  have hfun : (fun ε : ℝ ↦ adjointHamiltonian M E lam VDeriv rho (0 + ε • ψ)) =
      fun ε : ℝ ↦ hamiltonian M E lam rho (VDeriv rho + ε • (-ψ)) := by
    ext ε; rw [adjointHamiltonian_def, hsub_eq]
  rw [hfun]
  convert hbase using 1
  congr 1
  · refine setIntegral_congr_fun hM.isBoundedLipschitzDomain.isOpen.measurableSet fun x _ ↦ ?_
    have hφ_neg : (fun z ↦ current M E rho z +
          (2 : ℝ) • Matrix.toEuclideanLin (M.mobility (rho z)) (∇ (VDeriv rho) z)) =
        -adjointCurrent M E VDeriv rho := by
      ext z i
      simp only [adjointCurrent_apply, Pi.neg_apply, PiLp.add_apply, PiLp.neg_apply,
        PiLp.sub_apply]
      ring
    have hdiv_neg : divergence (-adjointCurrent M E VDeriv rho) x =
        -divergence (adjointCurrent M E VDeriv rho) x := by
      rw [divergence_def, fderiv_neg, ContinuousLinearMap.toLinearMap_neg, map_neg,
        ← divergence_def]
    rw [bulkHamiltonianDerivF_def, hφ_neg, hdiv_neg]
    simp only [Pi.neg_apply]; ring
  · refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    have hcur_neg : current M E rho y +
          (2 : ℝ) • Matrix.toEuclideanLin (M.mobility (rho y)) (∇ (VDeriv rho) y) =
        -adjointCurrent M E VDeriv rho y := by
      ext i
      simp only [adjointCurrent_apply, PiLp.add_apply, PiLp.neg_apply, PiLp.sub_apply]; ring
    dsimp only
    rw [hcur_neg, inner_neg_left]; simp only [Pi.neg_apply]; ring

/-- Along the Hamilton–Jacobi locus, the total `ρ`-variation of `adjointHamiltonian` at `F = 0`
vanishes identically, so `F = 0` is invariant under the adjoint momentum equation. -/
theorem hasDerivAt_adjointHamiltonian_zero_add_smul_left (M : DiffusiveMedium d)
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (lam : EuclideanSpace ℝ (Fin d) → ℝ)
    (VDeriv : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (rho η : EuclideanSpace ℝ (Fin d) → ℝ)
    (hHJ : ∀ᶠ ε in 𝓝 (0 : ℝ), SolvesHamiltonJacobi M E lam VDeriv (rho + ε • η)) :
    HasDerivAt (fun ε : ℝ ↦ adjointHamiltonian M E lam VDeriv (rho + ε • η) 0) 0 0 :=
  (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
    (hHJ.mono fun _ hε ↦ adjointHamiltonian_zero_eq_zero_of_solvesHamiltonJacobi M E lam hε)

/-- Symmetric current `J^s_{E, λ}(ρ)(x) = -σ(ρ(x)) ∇(VDeriv(ρ))(x)`. -/
def symmCurrent (M : DiffusiveMedium d)
    (VDeriv : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (rho : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  -(Matrix.toEuclideanLin (M.mobility (rho x)) (∇ (VDeriv rho) x))

/-- Definitional expansion of `symmCurrent`. -/
theorem symmCurrent_def (M : DiffusiveMedium d)
    (VDeriv : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (rho : EuclideanSpace ℝ (Fin d) → ℝ) :
    symmCurrent M VDeriv rho =
      fun x ↦ -(Matrix.toEuclideanLin (M.mobility (rho x)) (∇ (VDeriv rho) x)) := by rfl

/-- Pointwise evaluation of `symmCurrent`. -/
@[simp, grind =]
theorem symmCurrent_apply (M : DiffusiveMedium d)
    (VDeriv : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (rho : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    symmCurrent M VDeriv rho x =
      -(Matrix.toEuclideanLin (M.mobility (rho x)) (∇ (VDeriv rho) x)) := by rfl

/-- Anti-symmetric current `J^a_{E, λ}(ρ)(x) = (1 / 2) (J_E(ρ)(x) - J^†_{E, λ}(ρ)(x))`. -/
def antiSymmCurrent (M : DiffusiveMedium d)
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (VDeriv : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (rho : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (1 / 2 : ℝ) • (current M E rho x - adjointCurrent M E VDeriv rho x)

/-- Definitional expansion of `antiSymmCurrent`. -/
theorem antiSymmCurrent_def (M : DiffusiveMedium d)
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (VDeriv : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (rho : EuclideanSpace ℝ (Fin d) → ℝ) :
    antiSymmCurrent M E VDeriv rho =
      fun x ↦ (1 / 2 : ℝ) • (current M E rho x - adjointCurrent M E VDeriv rho x) := by rfl

/-- Pointwise evaluation of `antiSymmCurrent`. -/
@[simp, grind =]
theorem antiSymmCurrent_apply (M : DiffusiveMedium d)
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (VDeriv : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (rho : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    antiSymmCurrent M E VDeriv rho x =
      (1 / 2 : ℝ) • (current M E rho x - adjointCurrent M E VDeriv rho x) := by rfl

/-- Explicit expression `J^a_{E, λ}(ρ) = J_E(ρ) + σ(ρ) ∇(VDeriv(ρ))` for the anti-symmetric
current. -/
theorem antiSymmCurrent_eq_current_add_mobility_grad (M : DiffusiveMedium d)
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (VDeriv : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (rho : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    antiSymmCurrent M E VDeriv rho x =
      current M E rho x + Matrix.toEuclideanLin (M.mobility (rho x)) (∇ (VDeriv rho) x) := by
  ext i
  simp only [antiSymmCurrent_apply, adjointCurrent_apply, PiLp.smul_apply, PiLp.sub_apply,
    PiLp.neg_apply, PiLp.add_apply, smul_eq_mul]; ring

/-- Decomposition `J_E(ρ) = J^s_{E, λ}(ρ) + J^a_{E, λ}(ρ)` of the current into symmetric and
anti-symmetric parts. -/
theorem current_eq_symmCurrent_add_antiSymmCurrent (M : DiffusiveMedium d)
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (VDeriv : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (rho : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    current M E rho x = symmCurrent M VDeriv rho x + antiSymmCurrent M E VDeriv rho x := by
  rw [antiSymmCurrent_eq_current_add_mobility_grad, symmCurrent_apply]; abel

/-- Decomposition `J^†_{E, λ}(ρ) = J^s_{E, λ}(ρ) - J^a_{E, λ}(ρ)` of the adjoint current. -/
theorem adjointCurrent_eq_symmCurrent_sub_antiSymmCurrent (M : DiffusiveMedium d)
    (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (VDeriv : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (rho : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    adjointCurrent M E VDeriv rho x =
      symmCurrent M VDeriv rho x - antiSymmCurrent M E VDeriv rho x := by
  ext i
  simp only [adjointCurrent_apply, symmCurrent_apply, antiSymmCurrent_eq_current_add_mobility_grad,
    PiLp.sub_apply, PiLp.neg_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- When `VDeriv rhoBar = 0` (at a minimizer of the quasi-potential), the symmetric current
vanishes identically. -/
theorem symmCurrent_eq_zero_of_vDeriv_eq_zero (M : DiffusiveMedium d)
    {VDeriv : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    {rhoBar : EuclideanSpace ℝ (Fin d) → ℝ} (hV : VDeriv rhoBar = 0) :
    symmCurrent M VDeriv rhoBar = 0 := by
  funext x
  have hzero : (∇ (0 : EuclideanSpace ℝ (Fin d) → ℝ)) = 0 := gradient_const' 0
  rw [symmCurrent_apply, hV, hzero, Pi.zero_apply, map_zero, neg_zero]

/-- In an equilibrium state `rhoBar`, the symmetric current associated with
`eqQuasiPotentialDeriv M rhoBar` equals the full current `J_E(ρ)` on `M.domain`. -/
theorem symmCurrent_eqQuasiPotentialDeriv_eq_current (M : DiffusiveMedium d)
    (hM : IsDiffusiveMedium M) {E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {lam rhoBar rho : EuclideanSpace ℝ (Fin d) → ℝ} (heq : IsEquilibriumState M E lam rhoBar)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hΩU : closure M.domain ⊆ U)
    (hrhoBar : ContDiffOn ℝ 1 rhoBar U) (hmapsBar : MapsTo rhoBar U M.densityRange)
    (hrho : ContDiffOn ℝ 1 rho U) (hmaps : MapsTo rho U M.densityRange)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ M.domain) :
    symmCurrent M (eqQuasiPotentialDeriv M rhoBar) rho x = current M E rho x := by
  have hxU : x ∈ U := hΩU (subset_closure hx)
  have hd_rho : DifferentiableAt ℝ rho x :=
    (hrho.differentiableOn one_ne_zero x hxU).differentiableAt (hU.mem_nhds hxU)
  rw [symmCurrent_apply, gradient_eqQuasiPotentialDeriv hM hU hrhoBar hmapsBar hrho hmaps hxU,
    map_sub, mobility_grad_freeEnergyDeriv_eq_diffusivity_grad hM hd_rho (hmaps hxU),
    ← heq.eq_gradient_freeEnergyDeriv hM hU hΩU hrhoBar hmapsBar hx, current_apply]
  abel

/-- In an equilibrium state `rhoBar`, the anti-symmetric current associated with
`eqQuasiPotentialDeriv M rhoBar` vanishes on `M.domain`. -/
theorem antiSymmCurrent_eqQuasiPotentialDeriv_eq_zero (M : DiffusiveMedium d)
    (hM : IsDiffusiveMedium M) {E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {lam rhoBar rho : EuclideanSpace ℝ (Fin d) → ℝ} (heq : IsEquilibriumState M E lam rhoBar)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hΩU : closure M.domain ⊆ U)
    (hrhoBar : ContDiffOn ℝ 1 rhoBar U) (hmapsBar : MapsTo rhoBar U M.densityRange)
    (hrho : ContDiffOn ℝ 1 rho U) (hmaps : MapsTo rho U M.densityRange)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ M.domain) :
    antiSymmCurrent M E (eqQuasiPotentialDeriv M rhoBar) rho x = 0 := by
  have hcur := current_eq_symmCurrent_add_antiSymmCurrent M E (eqQuasiPotentialDeriv M rhoBar) rho x
  rw [symmCurrent_eqQuasiPotentialDeriv_eq_current M hM heq hU hΩU hrhoBar hmapsBar hrho hmaps hx]
    at hcur
  simpa using eq_sub_of_add_eq' hcur.symm

/-- Representation of `bulkHamiltonian M E rho (VDeriv rho)` in terms of the anti-symmetric and
symmetric currents: `ℋ^{bulk}_E(ρ, VDeriv(ρ)) = -∫_Ω ⟪J^a_{E, λ}(ρ), σ(ρ)⁻¹ J^s_{E, λ}(ρ)⟫ dx`. -/
theorem bulkHamiltonian_eq_neg_integral_antiSymm_symm (M : DiffusiveMedium d)
    (hM : IsDiffusiveMedium M) (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (VDeriv : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (rho : EuclideanSpace ℝ (Fin d) → ℝ) (hmaps : MapsTo rho M.domain M.densityRange) :
    bulkHamiltonian M E rho (VDeriv rho) =
      -∫ x in M.domain,
        ⟪antiSymmCurrent M E VDeriv rho x,
          Matrix.toEuclideanLin (M.mobility (rho x))⁻¹ (symmCurrent M VDeriv rho x)⟫_ℝ := by
  rw [bulkHamiltonian_def, ← integral_neg]
  refine setIntegral_congr_fun hM.isBoundedLipschitzDomain.isOpen.measurableSet fun x hx ↦ ?_
  rw [bulkHamiltonian_integrand_eq_current, symmCurrent_apply, map_neg,
    posDef_toEuclideanLin_inv_cancel_left (hM.posDef_mobility (hmaps hx)), inner_neg_right,
    neg_neg, antiSymmCurrent_eq_current_add_mobility_grad, inner_add_left,
    real_inner_comm (∇ (VDeriv rho) x)
      (Matrix.toEuclideanLin (M.mobility (rho x)) (∇ (VDeriv rho) x))]

/-- Weak-contact pairing relation between the anti-symmetric and symmetric currents under the
Hamilton–Jacobi equation:
`∫_Ω ⟪J^a_{E, λ}(ρ), σ(ρ)⁻¹ J^s_{E, λ}(ρ)⟫ dx = ℋ^{bd}_λ(ρ, VDeriv(ρ))`. -/
theorem integral_antiSymm_inv_mobility_symm_eq_bdHamiltonian (M : DiffusiveMedium d)
    (hM : IsDiffusiveMedium M) (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (lam : EuclideanSpace ℝ (Fin d) → ℝ)
    (VDeriv : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (rho : EuclideanSpace ℝ (Fin d) → ℝ) (hmaps : MapsTo rho M.domain M.densityRange)
    (hHJ : SolvesHamiltonJacobi M E lam VDeriv rho) :
    (∫ x in M.domain,
        ⟪antiSymmCurrent M E VDeriv rho x,
          Matrix.toEuclideanLin (M.mobility (rho x))⁻¹ (symmCurrent M VDeriv rho x)⟫_ℝ) =
      bdHamiltonian M lam rho (VDeriv rho) := by
  have h0 : bulkHamiltonian M E rho (VDeriv rho) + bdHamiltonian M lam rho (VDeriv rho) = 0 := by
    rw [← hamiltonian_def]; exact solvesHamiltonJacobi_iff.mp hHJ
  rw [bulkHamiltonian_eq_neg_integral_antiSymm_symm M hM E VDeriv rho hmaps] at h0
  linarith

/-- Expanded surface-integral form of the weak-contact current pairing relation under the
Hamilton–Jacobi equation. -/
theorem integral_antiSymm_inv_mobility_symm_eq_surface_integral (M : DiffusiveMedium d)
    (hM : IsDiffusiveMedium M) (E : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (lam : EuclideanSpace ℝ (Fin d) → ℝ)
    (VDeriv : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (rho : EuclideanSpace ℝ (Fin d) → ℝ) (hmaps : MapsTo rho M.domain M.densityRange)
    (hHJ : SolvesHamiltonJacobi M E lam VDeriv rho) :
    (∫ x in M.domain,
        ⟪antiSymmCurrent M E VDeriv rho x,
          Matrix.toEuclideanLin (M.mobility (rho x))⁻¹ (symmCurrent M VDeriv rho x)⟫_ℝ) =
      ∫ y, bdMoment M (lam y) (rho y) (VDeriv rho y) * M.kappa y
        ∂TauCeti.PDE.euclideanSurfaceMeasure M.domain := by
  rw [integral_antiSymm_inv_mobility_symm_eq_bdHamiltonian M hM E lam VDeriv rho hmaps hHJ,
    bdHamiltonian_def]

end AdjointAndCurrents

end Papers.arxiv_2112_01091

end
