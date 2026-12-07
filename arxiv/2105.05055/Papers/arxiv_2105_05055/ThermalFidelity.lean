module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Michał Białończyk, Fernando Javier Gómez-Ruiz, Adolfo del Campo,
"Uhlmann Fidelity and Fidelity Susceptibility for Integrable Spin Chains at Finite
Temperature: Exact Results", arXiv:2105.05055 (v2), https://arxiv.org/abs/2105.05055,
New J. Phys. 23, 093033 (2021), https://doi.org/10.1088/1367-2630/ac23f0.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_05055.XYGibbsState

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Exact and PPA Thermal Uhlmann Fidelity of the Quantum XY Chain

This module formalizes Section 4 (``, ``,
``, ``, ``) and the XY
chain equal-Hamiltonian Gibbs fidelity formulas of Section 5 (``) of Białończyk,
Gómez-Ruiz, and del Campo, *Uhlmann Fidelity and Fidelity Susceptibility for Integrable Spin Chains
at Finite Temperature: Exact Results*, New J. Phys. 23, 093033 (2021) (`arXiv:2105.05055v2`), under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2105_05055.xyModeU`, `Papers.arxiv_2105_05055.xyModeV`,
  `Papers.arxiv_2105_05055.xyModeULiteral`, `Papers.arxiv_2105_05055.xyModeVLiteral`:
  repaired and literal Bogoliubov mode thermal parameters $u_k(\rho \mid \sigma)$ and
  $v_k(\rho \mid \sigma)$ for the periodic XY spin chain.
* `Papers.arxiv_2105_05055.xyFidelityPosUnnorm`, `Papers.arxiv_2105_05055.xyFidelityNegUnnorm`,
  `Papers.arxiv_2105_05055.xyFidelity`, `Papers.arxiv_2105_05055.xyPPAFidelity`:
  unnormalized positive- and negative-parity sector fidelities, exact thermal Uhlmann fidelity
  $F(\rho_{\mathrm{Gibbs}}, \sigma_{\mathrm{Gibbs}})$, and Positive Parity Approximation fidelity
  $F_F^+(\rho_{\mathrm{Gibbs}}, \sigma_{\mathrm{Gibbs}})$.
* `Papers.arxiv_2105_05055.uhlmannFidelity_xyModeGibbsPosBlock`,
  `Papers.arxiv_2105_05055.uhlmannFidelity_xyPosSectorUnnormGibbs`,
  `Papers.arxiv_2105_05055.uhlmannFidelity_xyNegSectorUnnormGibbs`,
  `Papers.arxiv_2105_05055.uhlmannFidelity_xyUnnormGibbs`,
  `Papers.arxiv_2105_05055.uhlmannFidelity_xyGibbsDensity`: exact operator-theoretic Uhlmann
  fidelity proofs for each parity sector and for the normalized canonical Gibbs density matrix
  `xyGibbsDensity`, together with `xyFidelityLiteral_one_ne_uhlmannFidelity`.
* `Papers.arxiv_2105_05055.xyModeU_sq_add_xyModeV_sq_eq_re_trace`,
  `Papers.arxiv_2105_05055.xyModeU_sq_add_xyModeV_sq_of_ne_zero`,
  `Papers.arxiv_2105_05055.xyFidelity_same_hamiltonian`,
  `Papers.arxiv_2105_05055.xyPPAFidelity_same_hamiltonian`: branch-cut-free trace and smooth
  dispersion formulas for $u_k^2 + v_k^2$, equal-Hamiltonian Gibbs fidelity in terms of partition
  functions, self-fidelity, infinite-temperature fidelity, exchange symmetry, and field-reflection
  symmetry.

## Source correspondence

* Section 4 (``, ``, ``,
  ``, ``): `xyModeU`, `xyModeV`,
  `xyModeULiteral`, `xyModeVLiteral`, `xyFidelityPosUnnorm`, `xyFidelityNegUnnorm`, `xyFidelity`,
  `xyPPAFidelity`, `uhlmannFidelity_xyModeGibbsPosBlock`,
  `uhlmannFidelity_xyPosSectorUnnormGibbs`, `uhlmannFidelity_xyNegSectorUnnormGibbs`,
  `uhlmannFidelity_xyUnnormGibbs`, `uhlmannFidelity_xyGibbsDensity`,
  `xyFidelityLiteral_one_ne_uhlmannFidelity`, `xyFidelity_self`, `xyPPAFidelity_self`,
  `xyFidelity_zero_temp_inv`, `xyPPAFidelity_zero_temp_inv`, `xyFidelity_symm`,
  `xyPPAFidelity_symm`, `xyFidelity_neg_field`, `xyPPAFidelity_neg_field`.
* Section 5 (``): `xyFidelity_same_hamiltonian`, `xyPPAFidelity_same_hamiltonian`.

## Formalization Notes

* Propagating the halved hyperbolic arguments $(\beta^\rho \epsilon_k^\rho \pm
  \beta^\sigma \epsilon_k^\sigma)/2$ printed for $u_k(\rho \mid \sigma)$ and $v_k(\rho \mid \sigma)$
  in Section 4 (``) into the many-body formula (``)
  yields `xyFidelityLiteral`, which fails to reproduce the unit self-fidelity of the normalized
  canonical Gibbs density matrix even for the two-spin Ising chain ($m = \beta = \gamma = g = 1$):
  `xyFidelityLiteral 1 1 1 1 1 1 1 < 1 = uhlmannFidelity (xyGibbsDensity 1 1 1 1)
  (xyGibbsDensity 1 1 1 1)` (`xyFidelityLiteral_one_lt_one`,
  `xyFidelityLiteral_one_ne_uhlmannFidelity`). With the repaired arguments
  $\beta_1 \epsilon_k(\gamma_1, g_1) \pm \beta_2 \epsilon_k(\gamma_2, g_2)$ (`xyModeU`, `xyModeV`),
  `xyFidelity` equals the operator-theoretic Uhlmann fidelity identically for all system sizes and
  real parameters (`uhlmannFidelity_xyGibbsDensity`).
-/

public section
noncomputable section

open scoped ComplexOrder Matrix MatrixOrder

namespace Papers.arxiv_2105_05055

/-! ### 1. XY Mode Thermal Parameters and Exact / PPA Fidelity Formulas -/

section ModeParametersAndFormulas

/-- Repaired Bogoliubov thermal parameter $u_k(\rho \mid \sigma)$ for mode momentum $k$, with
hyperbolic argument $\beta_1 \epsilon_k(\gamma_1, g_1) + \beta_2 \epsilon_k(\gamma_2, g_2)$. -/
def xyModeU (β₁ γ₁ g₁ β₂ γ₂ g₂ k : ℝ) : ℝ :=
  modeFidelityU β₁ (xyModeEnergy γ₁ g₁ k) (xyBogoliubovAngle γ₁ g₁ k)
    β₂ (xyModeEnergy γ₂ g₂ k) (xyBogoliubovAngle γ₂ g₂ k)

/-- Definitional expansion of `xyModeU`. -/
theorem xyModeU_def (β₁ γ₁ g₁ β₂ γ₂ g₂ k : ℝ) :
    xyModeU β₁ γ₁ g₁ β₂ γ₂ g₂ k =
      modeFidelityU β₁ (xyModeEnergy γ₁ g₁ k) (xyBogoliubovAngle γ₁ g₁ k)
        β₂ (xyModeEnergy γ₂ g₂ k) (xyBogoliubovAngle γ₂ g₂ k) := by rfl

/-- Repaired Bogoliubov thermal parameter $v_k(\rho \mid \sigma)$ for mode momentum $k$, with
hyperbolic argument $\beta_1 \epsilon_k(\gamma_1, g_1) - \beta_2 \epsilon_k(\gamma_2, g_2)$. -/
def xyModeV (β₁ γ₁ g₁ β₂ γ₂ g₂ k : ℝ) : ℝ :=
  modeFidelityV β₁ (xyModeEnergy γ₁ g₁ k) (xyBogoliubovAngle γ₁ g₁ k)
    β₂ (xyModeEnergy γ₂ g₂ k) (xyBogoliubovAngle γ₂ g₂ k)

/-- Definitional expansion of `xyModeV`. -/
theorem xyModeV_def (β₁ γ₁ g₁ β₂ γ₂ g₂ k : ℝ) :
    xyModeV β₁ γ₁ g₁ β₂ γ₂ g₂ k =
      modeFidelityV β₁ (xyModeEnergy γ₁ g₁ k) (xyBogoliubovAngle γ₁ g₁ k)
        β₂ (xyModeEnergy γ₂ g₂ k) (xyBogoliubovAngle γ₂ g₂ k) := by rfl

/-- Literal Bogoliubov thermal parameter $u_k$ with halved hyperbolic argument
$(\beta_1 \epsilon_k(\gamma_1, g_1) + \beta_2 \epsilon_k(\gamma_2, g_2)) / 2$. -/
def xyModeULiteral (β₁ γ₁ g₁ β₂ γ₂ g₂ k : ℝ) : ℝ :=
  modeFidelityULiteral β₁ (xyModeEnergy γ₁ g₁ k) (xyBogoliubovAngle γ₁ g₁ k)
    β₂ (xyModeEnergy γ₂ g₂ k) (xyBogoliubovAngle γ₂ g₂ k)

/-- Definitional expansion of `xyModeULiteral`. -/
theorem xyModeULiteral_def (β₁ γ₁ g₁ β₂ γ₂ g₂ k : ℝ) :
    xyModeULiteral β₁ γ₁ g₁ β₂ γ₂ g₂ k =
      modeFidelityULiteral β₁ (xyModeEnergy γ₁ g₁ k) (xyBogoliubovAngle γ₁ g₁ k)
        β₂ (xyModeEnergy γ₂ g₂ k) (xyBogoliubovAngle γ₂ g₂ k) := by rfl

/-- Literal Bogoliubov thermal parameter $v_k$ with halved hyperbolic argument
$(\beta_1 \epsilon_k(\gamma_1, g_1) - \beta_2 \epsilon_k(\gamma_2, g_2)) / 2$. -/
def xyModeVLiteral (β₁ γ₁ g₁ β₂ γ₂ g₂ k : ℝ) : ℝ :=
  modeFidelityVLiteral β₁ (xyModeEnergy γ₁ g₁ k) (xyBogoliubovAngle γ₁ g₁ k)
    β₂ (xyModeEnergy γ₂ g₂ k) (xyBogoliubovAngle γ₂ g₂ k)

/-- Definitional expansion of `xyModeVLiteral`. -/
theorem xyModeVLiteral_def (β₁ γ₁ g₁ β₂ γ₂ g₂ k : ℝ) :
    xyModeVLiteral β₁ γ₁ g₁ β₂ γ₂ g₂ k =
      modeFidelityVLiteral β₁ (xyModeEnergy γ₁ g₁ k) (xyBogoliubovAngle γ₁ g₁ k)
        β₂ (xyModeEnergy γ₂ g₂ k) (xyBogoliubovAngle γ₂ g₂ k) := by rfl

/-- Positive-parity unnormalized Gibbs fidelity $F^+(\tilde\rho_{\mathrm{Gibbs}},
\tilde\sigma_{\mathrm{Gibbs}})$ for even chain length $N = 2m$. -/
def xyFidelityPosUnnorm (m : ℕ) (β₁ γ₁ g₁ β₂ γ₂ g₂ : ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    ((∏ j : Fin m, (Real.sqrt (xyModeU β₁ γ₁ g₁ β₂ γ₂ g₂ (posMomentum m j) ^ 2 +
        xyModeV β₁ γ₁ g₁ β₂ γ₂ g₂ (posMomentum m j) ^ 2) + 2)) +
      (∏ j : Fin m, (Real.sqrt (xyModeU β₁ γ₁ g₁ β₂ γ₂ g₂ (posMomentum m j) ^ 2 +
        xyModeV β₁ γ₁ g₁ β₂ γ₂ g₂ (posMomentum m j) ^ 2) - 2)))

/-- Definitional expansion of `xyFidelityPosUnnorm`. -/
theorem xyFidelityPosUnnorm_def (m : ℕ) (β₁ γ₁ g₁ β₂ γ₂ g₂ : ℝ) :
    xyFidelityPosUnnorm m β₁ γ₁ g₁ β₂ γ₂ g₂ =
      (1 / 2 : ℝ) *
        ((∏ j : Fin m, (Real.sqrt (xyModeU β₁ γ₁ g₁ β₂ γ₂ g₂ (posMomentum m j) ^ 2 +
            xyModeV β₁ γ₁ g₁ β₂ γ₂ g₂ (posMomentum m j) ^ 2) + 2)) +
          (∏ j : Fin m, (Real.sqrt (xyModeU β₁ γ₁ g₁ β₂ γ₂ g₂ (posMomentum m j) ^ 2 +
            xyModeV β₁ γ₁ g₁ β₂ γ₂ g₂ (posMomentum m j) ^ 2) - 2))) := by rfl

/-- Negative-parity unnormalized Gibbs fidelity $F^-(\tilde\rho_{\mathrm{Gibbs}},
\tilde\sigma_{\mathrm{Gibbs}})$ for even chain length $N = 2m$. -/
def xyFidelityNegUnnorm (m : ℕ) (β₁ γ₁ g₁ β₂ γ₂ g₂ : ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    (4 * Real.cosh ((β₁ * xyBoundaryEnergyZero g₁ + β₂ * xyBoundaryEnergyZero g₂) / 2) *
        Real.cosh ((β₁ * xyBoundaryEnergyPi g₁ + β₂ * xyBoundaryEnergyPi g₂) / 2) *
        (∏ j : Fin (m - 1), (Real.sqrt (xyModeU β₁ γ₁ g₁ β₂ γ₂ g₂ (negMomentum m j) ^ 2 +
          xyModeV β₁ γ₁ g₁ β₂ γ₂ g₂ (negMomentum m j) ^ 2) + 2)) -
      4 * Real.sinh ((β₁ * xyBoundaryEnergyZero g₁ + β₂ * xyBoundaryEnergyZero g₂) / 2) *
        Real.sinh ((β₁ * xyBoundaryEnergyPi g₁ + β₂ * xyBoundaryEnergyPi g₂) / 2) *
        (∏ j : Fin (m - 1), (Real.sqrt (xyModeU β₁ γ₁ g₁ β₂ γ₂ g₂ (negMomentum m j) ^ 2 +
          xyModeV β₁ γ₁ g₁ β₂ γ₂ g₂ (negMomentum m j) ^ 2) - 2)))

/-- Definitional expansion of `xyFidelityNegUnnorm`. -/
theorem xyFidelityNegUnnorm_def (m : ℕ) (β₁ γ₁ g₁ β₂ γ₂ g₂ : ℝ) :
    xyFidelityNegUnnorm m β₁ γ₁ g₁ β₂ γ₂ g₂ =
      (1 / 2 : ℝ) *
        (4 * Real.cosh ((β₁ * xyBoundaryEnergyZero g₁ + β₂ * xyBoundaryEnergyZero g₂) / 2) *
            Real.cosh ((β₁ * xyBoundaryEnergyPi g₁ + β₂ * xyBoundaryEnergyPi g₂) / 2) *
            (∏ j : Fin (m - 1), (Real.sqrt (xyModeU β₁ γ₁ g₁ β₂ γ₂ g₂ (negMomentum m j) ^ 2 +
              xyModeV β₁ γ₁ g₁ β₂ γ₂ g₂ (negMomentum m j) ^ 2) + 2)) -
          4 * Real.sinh ((β₁ * xyBoundaryEnergyZero g₁ + β₂ * xyBoundaryEnergyZero g₂) / 2) *
            Real.sinh ((β₁ * xyBoundaryEnergyPi g₁ + β₂ * xyBoundaryEnergyPi g₂) / 2) *
            (∏ j : Fin (m - 1), (Real.sqrt (xyModeU β₁ γ₁ g₁ β₂ γ₂ g₂ (negMomentum m j) ^ 2 +
              xyModeV β₁ γ₁ g₁ β₂ γ₂ g₂ (negMomentum m j) ^ 2) - 2))) := by rfl

/-- Exact thermal Uhlmann fidelity $F(\beta_1, \gamma_1, g_1 \mid \beta_2, \gamma_2, g_2)$ between
two canonical Gibbs states of the periodic XY chain of length $N = 2m$. -/
def xyFidelity (m : ℕ) (β₁ γ₁ g₁ β₂ γ₂ g₂ : ℝ) : ℝ :=
  (xyFidelityPosUnnorm m β₁ γ₁ g₁ β₂ γ₂ g₂ + xyFidelityNegUnnorm m β₁ γ₁ g₁ β₂ γ₂ g₂) /
    Real.sqrt (xyPartitionFunction m β₁ γ₁ g₁ * xyPartitionFunction m β₂ γ₂ g₂)

/-- Definitional expansion of `xyFidelity`. -/
theorem xyFidelity_def (m : ℕ) (β₁ γ₁ g₁ β₂ γ₂ g₂ : ℝ) :
    xyFidelity m β₁ γ₁ g₁ β₂ γ₂ g₂ =
      (xyFidelityPosUnnorm m β₁ γ₁ g₁ β₂ γ₂ g₂ + xyFidelityNegUnnorm m β₁ γ₁ g₁ β₂ γ₂ g₂) /
        Real.sqrt (xyPartitionFunction m β₁ γ₁ g₁ * xyPartitionFunction m β₂ γ₂ g₂) := by rfl

/-- Positive Parity Approximation (PPA) thermal fidelity
$F_F^+(\beta_1, \gamma_1, g_1 \mid \beta_2, \gamma_2, g_2)$ for even chain length $N = 2m$. -/
def xyPPAFidelity (m : ℕ) (β₁ γ₁ g₁ β₂ γ₂ g₂ : ℝ) : ℝ :=
  (∏ j : Fin m, (Real.sqrt (xyModeU β₁ γ₁ g₁ β₂ γ₂ g₂ (posMomentum m j) ^ 2 +
      xyModeV β₁ γ₁ g₁ β₂ γ₂ g₂ (posMomentum m j) ^ 2) + 2)) /
    Real.sqrt (partitionPosFermionic m β₁ γ₁ g₁ * partitionPosFermionic m β₂ γ₂ g₂)

/-- Definitional expansion of `xyPPAFidelity`. -/
theorem xyPPAFidelity_def (m : ℕ) (β₁ γ₁ g₁ β₂ γ₂ g₂ : ℝ) :
    xyPPAFidelity m β₁ γ₁ g₁ β₂ γ₂ g₂ =
      (∏ j : Fin m, (Real.sqrt (xyModeU β₁ γ₁ g₁ β₂ γ₂ g₂ (posMomentum m j) ^ 2 +
          xyModeV β₁ γ₁ g₁ β₂ γ₂ g₂ (posMomentum m j) ^ 2) + 2)) /
        Real.sqrt (partitionPosFermionic m β₁ γ₁ g₁ * partitionPosFermionic m β₂ γ₂ g₂) := by rfl

end ModeParametersAndFormulas

/-! ### 2. Exact Operator-Theoretic Uhlmann Fidelity Proofs and Many-Body Counterexample -/

section OperatorUhlmannFidelity

/-- Single-mode positive-parity thermal block Uhlmann fidelity:
$F(\tilde\rho_k^{(p)}, \tilde\sigma_k^{(p)}) = \sqrt{u_k^2 + v_k^2}$. -/
theorem uhlmannFidelity_xyModeGibbsPosBlock (β₁ γ₁ g₁ β₂ γ₂ g₂ k : ℝ) :
    uhlmannFidelity (xyModeGibbsPosBlock β₁ γ₁ g₁ k) (xyModeGibbsPosBlock β₂ γ₂ g₂ k) =
      Real.sqrt (xyModeU β₁ γ₁ g₁ β₂ γ₂ g₂ k ^ 2 + xyModeV β₁ γ₁ g₁ β₂ γ₂ g₂ k ^ 2) := by
  rw [xyModeGibbsPosBlock_eq_exp_modeTracelessBlock,
    xyModeGibbsPosBlock_eq_exp_modeTracelessBlock, uhlmannFidelity_exp_modeTracelessBlock,
    xyModeU_def, xyModeV_def]

/-- Positive-parity sector unnormalized Gibbs fidelity identity:
`uhlmannFidelity (xyPosSectorUnnormGibbs m β₁ γ₁ g₁) (xyPosSectorUnnormGibbs m β₂ γ₂ g₂)`
equals `xyFidelityPosUnnorm m β₁ γ₁ g₁ β₂ γ₂ g₂`. -/
theorem uhlmannFidelity_xyPosSectorUnnormGibbs (m : ℕ) (β₁ γ₁ g₁ β₂ γ₂ g₂ : ℝ) :
    uhlmannFidelity (xyPosSectorUnnormGibbs m β₁ γ₁ g₁) (xyPosSectorUnnormGibbs m β₂ γ₂ g₂) =
      xyFidelityPosUnnorm m β₁ γ₁ g₁ β₂ γ₂ g₂ := by
  rw [xyPosSectorUnnormGibbs_def, xyPosSectorUnnormGibbs_def,
    uhlmannFidelity_posParityTensor
      (fun j ↦ posSemidef_xyModeGibbsPosBlock β₁ γ₁ g₁ (posMomentum m j))
      (fun _ ↦ Matrix.PosSemidef.one)
      (fun j ↦ posSemidef_xyModeGibbsPosBlock β₂ γ₂ g₂ (posMomentum m j))
      (fun _ ↦ Matrix.PosSemidef.one)]
  simp only [uhlmannFidelity_xyModeGibbsPosBlock, uhlmannFidelity_one_fin_two,
    xyFidelityPosUnnorm_def]

private lemma posSemidef_fin_one_exp' (r : ℝ) :
    (Matrix.of fun _ _ : Fin 1 ↦ (Real.exp r : ℂ)).PosSemidef := by
  have hdiag : (Matrix.of fun _ _ : Fin 1 ↦ (Real.exp r : ℂ)) =
      Matrix.diagonal (fun _ : Fin 1 ↦ (Real.exp r : ℂ)) := by
    ext i j; fin_cases i; fin_cases j; rfl
  rw [hdiag]
  exact (Matrix.posDef_diagonal_iff.mpr fun _ ↦
    RCLike.ofReal_pos.mpr (Real.exp_pos r)).posSemidef

private lemma posSemidef_xyNegModeGibbsPosBlock (m : ℕ) (β γ g : ℝ) (i : NegModeIdx m) :
    (xyNegModeGibbsPosBlock m β γ g i).PosSemidef := by
  rcases i with j | (_ | _)
  · rw [xyNegModeGibbsPosBlock_inl]; exact posSemidef_xyModeGibbsPosBlock β γ g (negMomentum m j)
  · rw [xyNegModeGibbsPosBlock_inr_false]; exact posSemidef_fin_one_exp' _
  · rw [xyNegModeGibbsPosBlock_inr_true]; exact posSemidef_fin_one_exp' _

private lemma posSemidef_xyNegModeGibbsNegBlock (m : ℕ) (β g : ℝ) (i : NegModeIdx m) :
    (xyNegModeGibbsNegBlock m β g i).PosSemidef := by
  rcases i with j | (_ | _)
  · rw [xyNegModeGibbsNegBlock_inl]; exact Matrix.PosSemidef.one
  · rw [xyNegModeGibbsNegBlock_inr_false]; exact posSemidef_fin_one_exp' _
  · rw [xyNegModeGibbsNegBlock_inr_true]; exact posSemidef_fin_one_exp' _

private lemma uhlmannFidelity_fin_one_exp (a b : ℝ) :
    uhlmannFidelity (Matrix.of fun _ _ : Fin 1 ↦ (Real.exp a : ℂ))
      (Matrix.of fun _ _ : Fin 1 ↦ (Real.exp b : ℂ)) = Real.exp ((a + b) / 2) := by
  calc uhlmannFidelity (Matrix.of fun _ _ : Fin 1 ↦ (Real.exp a : ℂ))
        (Matrix.of fun _ _ : Fin 1 ↦ (Real.exp b : ℂ))
      = Real.sqrt (Real.exp a * Real.exp b) :=
        uhlmannFidelity_fin_one (Real.exp_pos a).le (Real.exp_pos b).le
    _ = Real.sqrt (Real.exp ((a + b) / 2) * Real.exp ((a + b) / 2)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring
    _ = Real.exp ((a + b) / 2) := Real.sqrt_mul_self (Real.exp_pos _).le

/-- Negative-parity sector unnormalized Gibbs fidelity identity:
`uhlmannFidelity (xyNegSectorUnnormGibbs m β₁ γ₁ g₁) (xyNegSectorUnnormGibbs m β₂ γ₂ g₂)` equals
`xyFidelityNegUnnorm m β₁ γ₁ g₁ β₂ γ₂ g₂`. -/
theorem uhlmannFidelity_xyNegSectorUnnormGibbs (m : ℕ) (β₁ γ₁ g₁ β₂ γ₂ g₂ : ℝ) :
    uhlmannFidelity (xyNegSectorUnnormGibbs m β₁ γ₁ g₁) (xyNegSectorUnnormGibbs m β₂ γ₂ g₂) =
      xyFidelityNegUnnorm m β₁ γ₁ g₁ β₂ γ₂ g₂ := by
  rw [xyNegSectorUnnormGibbs_def, xyNegSectorUnnormGibbs_def,
    uhlmannFidelity_negParityTensor (posSemidef_xyNegModeGibbsPosBlock m β₁ γ₁ g₁)
      (posSemidef_xyNegModeGibbsNegBlock m β₁ g₁) (posSemidef_xyNegModeGibbsPosBlock m β₂ γ₂ g₂)
      (posSemidef_xyNegModeGibbsNegBlock m β₂ g₂),
    Fintype.prod_sum_type, Fintype.prod_bool, Fintype.prod_sum_type, Fintype.prod_bool]
  simp only [xyNegModeGibbsPosBlock_inl, xyNegModeGibbsPosBlock_inr_false,
    xyNegModeGibbsPosBlock_inr_true, xyNegModeGibbsNegBlock_inl, xyNegModeGibbsNegBlock_inr_false,
    xyNegModeGibbsNegBlock_inr_true, uhlmannFidelity_xyModeGibbsPosBlock,
    uhlmannFidelity_one_fin_two, uhlmannFidelity_fin_one_exp]
  rw [show (β₁ * (1 - g₁) + β₂ * (1 - g₂)) / 2 = -((β₁ * (g₁ - 1) + β₂ * (g₂ - 1)) / 2) by ring,
    show (-β₁ * (g₁ + 1) + -β₂ * (g₂ + 1)) / 2 = -((β₁ * (g₁ + 1) + β₂ * (g₂ + 1)) / 2) by ring,
    xyFidelityNegUnnorm_def, xyBoundaryEnergyZero_def, xyBoundaryEnergyZero_def,
    xyBoundaryEnergyPi_def, xyBoundaryEnergyPi_def, Real.cosh_eq, Real.cosh_eq, Real.sinh_eq,
    Real.sinh_eq]
  ring

/-- Direct-sum unnormalized Gibbs fidelity identity:
`uhlmannFidelity (xyUnnormGibbs m β₁ γ₁ g₁) (xyUnnormGibbs m β₂ γ₂ g₂)` equals the sum of
`xyFidelityPosUnnorm` and `xyFidelityNegUnnorm`. -/
theorem uhlmannFidelity_xyUnnormGibbs (m : ℕ) (β₁ γ₁ g₁ β₂ γ₂ g₂ : ℝ) :
    uhlmannFidelity (xyUnnormGibbs m β₁ γ₁ g₁) (xyUnnormGibbs m β₂ γ₂ g₂) =
      xyFidelityPosUnnorm m β₁ γ₁ g₁ β₂ γ₂ g₂ + xyFidelityNegUnnorm m β₁ γ₁ g₁ β₂ γ₂ g₂ := by
  rw [xyUnnormGibbs_def, xyUnnormGibbs_def,
    uhlmannFidelity_fromBlocks_zero (posSemidef_xyPosSectorUnnormGibbs m β₁ γ₁ g₁)
      (posSemidef_xyNegSectorUnnormGibbs m β₁ γ₁ g₁)
      (posSemidef_xyPosSectorUnnormGibbs m β₂ γ₂ g₂)
      (posSemidef_xyNegSectorUnnormGibbs m β₂ γ₂ g₂),
    uhlmannFidelity_xyPosSectorUnnormGibbs, uhlmannFidelity_xyNegSectorUnnormGibbs]

/-- Exact operator-theoretic Uhlmann fidelity theorem for the canonical Gibbs state of the
periodic XY chain:
`uhlmannFidelity (xyGibbsDensity m β₁ γ₁ g₁) (xyGibbsDensity m β₂ γ₂ g₂) =
xyFidelity m β₁ γ₁ g₁ β₂ γ₂ g₂`. -/
theorem uhlmannFidelity_xyGibbsDensity (m : ℕ) (β₁ γ₁ g₁ β₂ γ₂ g₂ : ℝ) :
    uhlmannFidelity (xyGibbsDensity m β₁ γ₁ g₁) (xyGibbsDensity m β₂ γ₂ g₂) =
      xyFidelity m β₁ γ₁ g₁ β₂ γ₂ g₂ := by
  rw [xyGibbsDensity_def, xyGibbsDensity_def,
    uhlmannFidelity_inv_smul (xyPartitionFunction_pos m β₁ γ₁ g₁)
      (xyPartitionFunction_pos m β₂ γ₂ g₂) (posSemidef_xyUnnormGibbs m β₁ γ₁ g₁)
      (posSemidef_xyUnnormGibbs m β₂ γ₂ g₂),
    uhlmannFidelity_xyUnnormGibbs, xyFidelity_def]

/-- Literal positive-parity unnormalized expression built with `xyModeULiteral` and
`xyModeVLiteral`. -/
def xyFidelityPosUnnormLiteral (m : ℕ) (β₁ γ₁ g₁ β₂ γ₂ g₂ : ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    ((∏ j : Fin m, (Real.sqrt (xyModeULiteral β₁ γ₁ g₁ β₂ γ₂ g₂ (posMomentum m j) ^ 2 +
        xyModeVLiteral β₁ γ₁ g₁ β₂ γ₂ g₂ (posMomentum m j) ^ 2) + 2)) +
      (∏ j : Fin m, (Real.sqrt (xyModeULiteral β₁ γ₁ g₁ β₂ γ₂ g₂ (posMomentum m j) ^ 2 +
        xyModeVLiteral β₁ γ₁ g₁ β₂ γ₂ g₂ (posMomentum m j) ^ 2) - 2)))

/-- Literal negative-parity unnormalized expression built with `xyModeULiteral` and
`xyModeVLiteral`. -/
def xyFidelityNegUnnormLiteral (m : ℕ) (β₁ γ₁ g₁ β₂ γ₂ g₂ : ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    (4 * Real.cosh ((β₁ * xyBoundaryEnergyZero g₁ + β₂ * xyBoundaryEnergyZero g₂) / 2) *
        Real.cosh ((β₁ * xyBoundaryEnergyPi g₁ + β₂ * xyBoundaryEnergyPi g₂) / 2) *
        (∏ j : Fin (m - 1), (Real.sqrt (xyModeULiteral β₁ γ₁ g₁ β₂ γ₂ g₂ (negMomentum m j) ^ 2 +
          xyModeVLiteral β₁ γ₁ g₁ β₂ γ₂ g₂ (negMomentum m j) ^ 2) + 2)) -
      4 * Real.sinh ((β₁ * xyBoundaryEnergyZero g₁ + β₂ * xyBoundaryEnergyZero g₂) / 2) *
        Real.sinh ((β₁ * xyBoundaryEnergyPi g₁ + β₂ * xyBoundaryEnergyPi g₂) / 2) *
        (∏ j : Fin (m - 1), (Real.sqrt (xyModeULiteral β₁ γ₁ g₁ β₂ γ₂ g₂ (negMomentum m j) ^ 2 +
          xyModeVLiteral β₁ γ₁ g₁ β₂ γ₂ g₂ (negMomentum m j) ^ 2) - 2)))

/-- Literal many-body thermal fidelity formula built with `xyModeULiteral` and `xyModeVLiteral`. -/
def xyFidelityLiteral (m : ℕ) (β₁ γ₁ g₁ β₂ γ₂ g₂ : ℝ) : ℝ :=
  (xyFidelityPosUnnormLiteral m β₁ γ₁ g₁ β₂ γ₂ g₂ +
      xyFidelityNegUnnormLiteral m β₁ γ₁ g₁ β₂ γ₂ g₂) /
    Real.sqrt (xyPartitionFunction m β₁ γ₁ g₁ * xyPartitionFunction m β₂ γ₂ g₂)

/-- Definitional expansion of `xyFidelityLiteral`. -/
theorem xyFidelityLiteral_def (m : ℕ) (β₁ γ₁ g₁ β₂ γ₂ g₂ : ℝ) :
    xyFidelityLiteral m β₁ γ₁ g₁ β₂ γ₂ g₂ =
      (xyFidelityPosUnnormLiteral m β₁ γ₁ g₁ β₂ γ₂ g₂ +
          xyFidelityNegUnnormLiteral m β₁ γ₁ g₁ β₂ γ₂ g₂) /
        Real.sqrt (xyPartitionFunction m β₁ γ₁ g₁ * xyPartitionFunction m β₂ γ₂ g₂) := by rfl

end OperatorUhlmannFidelity

/-! ### 3. Algebraic Identities, Exchange Symmetry, and Field-Reflection Invariance -/

section AlgebraicAndSymmetry

/-- Lower bound $4 \le u_k^2 + v_k^2$ for all XY mode parameters. -/
theorem four_le_xyModeU_sq_add_xyModeV_sq (β₁ γ₁ g₁ β₂ γ₂ g₂ k : ℝ) :
    4 ≤ xyModeU β₁ γ₁ g₁ β₂ γ₂ g₂ k ^ 2 + xyModeV β₁ γ₁ g₁ β₂ γ₂ g₂ k ^ 2 :=
  four_le_modeFidelityU_sq_add_modeFidelityV_sq _ _ _ _ _ _

/-- Branch-cut-free trace representation of $u_k^2 + v_k^2$:
$u_k^2 + v_k^2 = \mathrm{Re}\,\mathrm{Tr}(\tilde\rho_k^{(p)} \tilde\sigma_k^{(p)}) + 2$. -/
theorem xyModeU_sq_add_xyModeV_sq_eq_re_trace (β₁ γ₁ g₁ β₂ γ₂ g₂ k : ℝ) :
    xyModeU β₁ γ₁ g₁ β₂ γ₂ g₂ k ^ 2 + xyModeV β₁ γ₁ g₁ β₂ γ₂ g₂ k ^ 2 =
      RCLike.re (xyModeGibbsPosBlock β₁ γ₁ g₁ k * xyModeGibbsPosBlock β₂ γ₂ g₂ k).trace + 2 := by
  rw [xyModeGibbsPosBlock_eq_exp_modeTracelessBlock,
    xyModeGibbsPosBlock_eq_exp_modeTracelessBlock, xyModeU_def, xyModeV_def,
    re_trace_mul_exp_modeTracelessBlock_add_two]

/-- Explicit Bogoliubov-angle-free formula for $u_k^2 + v_k^2$ whenever both mode energies
$\epsilon_k(\gamma_1, g_1)$ and $\epsilon_k(\gamma_2, g_2)$ are nonzero. -/
theorem xyModeU_sq_add_xyModeV_sq_of_ne_zero {γ₁ g₁ γ₂ g₂ k : ℝ} (β₁ β₂ : ℝ)
    (hε₁ : xyModeEnergy γ₁ g₁ k ≠ 0) (hε₂ : xyModeEnergy γ₂ g₂ k ≠ 0) :
    xyModeU β₁ γ₁ g₁ β₂ γ₂ g₂ k ^ 2 + xyModeV β₁ γ₁ g₁ β₂ γ₂ g₂ k ^ 2 =
      2 * Real.cosh (2 * β₁ * xyModeEnergy γ₁ g₁ k) *
          Real.cosh (2 * β₂ * xyModeEnergy γ₂ g₂ k) +
        2 * Real.sinh (2 * β₁ * xyModeEnergy γ₁ g₁ k) *
          Real.sinh (2 * β₂ * xyModeEnergy γ₂ g₂ k) *
          (((g₁ - Real.cos k) * (g₂ - Real.cos k) + γ₁ * γ₂ * Real.sin k ^ 2) /
            (xyModeEnergy γ₁ g₁ k * xyModeEnergy γ₂ g₂ k)) + 2 := by
  rw [xyModeU_sq_add_xyModeV_sq_eq_re_trace, xyModeGibbsPosBlock_eq_exp_modeTracelessBlock,
    xyModeGibbsPosBlock_eq_exp_modeTracelessBlock, exp_neg_two_mul_smul_modeTracelessBlock,
    exp_neg_two_mul_smul_modeTracelessBlock]
  set ε₁ := xyModeEnergy γ₁ g₁ k; set ε₂ := xyModeEnergy γ₂ g₂ k
  set ϑ₁ := xyBogoliubovAngle γ₁ g₁ k; set ϑ₂ := xyBogoliubovAngle γ₂ g₂ k
  set B₁ := modeTracelessBlock (Real.cos ϑ₁) (Real.sin ϑ₁)
  set B₂ := modeTracelessBlock (Real.cos ϑ₂) (Real.sin ϑ₂)
  set c₁ := Real.cosh (2 * β₁ * ε₁); set s₁ := Real.sinh (2 * β₁ * ε₁)
  set c₂ := Real.cosh (2 * β₂ * ε₂); set s₂ := Real.sinh (2 * β₂ * ε₂)
  have hmul : ((c₁ : ℂ) • 1 - (s₁ : ℂ) • B₁) * ((c₂ : ℂ) • 1 - (s₂ : ℂ) • B₂) =
      (c₁ * c₂ : ℂ) • 1 - (c₁ * s₂ : ℂ) • B₂ - (s₁ * c₂ : ℂ) • B₁ +
        (s₁ * s₂ : ℂ) • (B₁ * B₂) := by
    rw [sub_mul, mul_sub, mul_sub]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_one, Matrix.one_mul,
      mul_comm (c₂ : ℂ), mul_comm (s₂ : ℂ)]
    abel
  have htr1 : (1 : Matrix (Fin 2) (Fin 2) ℂ).trace = ((2 : ℝ) : ℂ) := by
    rw [Matrix.trace_one, Fintype.card_fin]; norm_num
  rw [hmul, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_smul,
    Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, htr1, trace_modeTracelessBlock,
    trace_modeTracelessBlock, trace_modeTracelessBlock_trig_mul]
  simp only [smul_eq_mul, mul_zero, sub_zero]
  norm_cast
  rw [RCLike.re_eq_complex_re, Complex.ofReal_re, Real.cos_sub,
    cos_xyBogoliubovAngle_of_ne_zero hε₁, cos_xyBogoliubovAngle_of_ne_zero hε₂,
    sin_xyBogoliubovAngle_of_ne_zero hε₁, sin_xyBogoliubovAngle_of_ne_zero hε₂]
  dsimp only [c₁, s₁, c₂, s₂, ε₁, ε₂] at *
  field_simp [hε₁, hε₂]

/-- Symmetry of $u_k^2 + v_k^2$ under exchanging $(\beta_1, \gamma_1, g_1)$ and
$(\beta_2, \gamma_2, g_2)$. -/
theorem xyModeU_sq_add_xyModeV_sq_symm (β₁ γ₁ g₁ β₂ γ₂ g₂ k : ℝ) :
    xyModeU β₂ γ₂ g₂ β₁ γ₁ g₁ k ^ 2 + xyModeV β₂ γ₂ g₂ β₁ γ₁ g₁ k ^ 2 =
      xyModeU β₁ γ₁ g₁ β₂ γ₂ g₂ k ^ 2 + xyModeV β₁ γ₁ g₁ β₂ γ₂ g₂ k ^ 2 := by
  rw [xyModeU_def, xyModeV_def, xyModeU_def, xyModeV_def]
  exact modeFidelityU_sq_add_modeFidelityV_sq_symm _ _ _ _ _ _

private lemma modeFidelity_sq_of_left_zero (ε₂ φ β₂ : ℝ) :
    (2 * Real.cosh (0 + β₂ * ε₂) * Real.cos φ) ^ 2 +
        (2 * Real.cosh (0 - β₂ * ε₂) * Real.sin φ) ^ 2 =
      4 * Real.cosh (β₂ * ε₂) ^ 2 := by
  rw [zero_add, zero_sub, Real.cosh_neg]
  linear_combination 4 * Real.cosh (β₂ * ε₂) ^ 2 * Real.cos_sq_add_sin_sq φ

private lemma modeFidelity_sq_of_right_zero (ε₁ φ β₁ : ℝ) :
    (2 * Real.cosh (β₁ * ε₁ + 0) * Real.cos φ) ^ 2 +
        (2 * Real.cosh (β₁ * ε₁ - 0) * Real.sin φ) ^ 2 =
      4 * Real.cosh (β₁ * ε₁) ^ 2 := by
  rw [add_zero, sub_zero]
  linear_combination 4 * Real.cosh (β₁ * ε₁) ^ 2 * Real.cos_sq_add_sin_sq φ

/-- Combined momentum-and-field reflection symmetry of $u_k^2 + v_k^2$: replacing
$(g_1, g_2, k)$ by $(-g_1, -g_2, \pi - k)$ preserves $u_k^2 + v_k^2$. -/
theorem xyModeU_sq_add_xyModeV_sq_pi_sub_neg_field (β₁ γ₁ g₁ β₂ γ₂ g₂ k : ℝ) :
    xyModeU β₁ γ₁ (-g₁) β₂ γ₂ (-g₂) (Real.pi - k) ^ 2 +
        xyModeV β₁ γ₁ (-g₁) β₂ γ₂ (-g₂) (Real.pi - k) ^ 2 =
      xyModeU β₁ γ₁ g₁ β₂ γ₂ g₂ k ^ 2 + xyModeV β₁ γ₁ g₁ β₂ γ₂ g₂ k ^ 2 := by
  have he₁ := xyModeEnergy_pi_sub γ₁ g₁ k
  have he₂ := xyModeEnergy_pi_sub γ₂ g₂ k
  rcases eq_or_ne (xyModeEnergy γ₁ g₁ k) 0 with hε₁ | hε₁
  · rw [xyModeU_def, xyModeV_def, xyModeU_def, xyModeV_def, modeFidelityU_def, modeFidelityV_def,
      modeFidelityU_def, modeFidelityV_def, he₁, he₂, hε₁, mul_zero,
      modeFidelity_sq_of_left_zero, modeFidelity_sq_of_left_zero]
  · rcases eq_or_ne (xyModeEnergy γ₂ g₂ k) 0 with hε₂ | hε₂
    · rw [xyModeU_def, xyModeV_def, xyModeU_def, xyModeV_def, modeFidelityU_def, modeFidelityV_def,
        modeFidelityU_def, modeFidelityV_def, he₁, he₂, hε₂, mul_zero,
        modeFidelity_sq_of_right_zero, modeFidelity_sq_of_right_zero]
    · rw [xyModeU_sq_add_xyModeV_sq_of_ne_zero β₁ β₂ (he₁.symm ▸ hε₁) (he₂.symm ▸ hε₂),
        xyModeU_sq_add_xyModeV_sq_of_ne_zero β₁ β₂ hε₁ hε₂, he₁, he₂,
        Real.cos_pi_sub, Real.sin_pi_sub]
      ring

/-- Exchange symmetry of the exact thermal fidelity:
$F(\beta_2, \gamma_2, g_2 \mid \beta_1, \gamma_1, g_1) =
F(\beta_1, \gamma_1, g_1 \mid \beta_2, \gamma_2, g_2)$. -/
theorem xyFidelity_symm (m : ℕ) (β₁ γ₁ g₁ β₂ γ₂ g₂ : ℝ) :
    xyFidelity m β₂ γ₂ g₂ β₁ γ₁ g₁ = xyFidelity m β₁ γ₁ g₁ β₂ γ₂ g₂ := by
  have hpos : xyFidelityPosUnnorm m β₂ γ₂ g₂ β₁ γ₁ g₁ =
      xyFidelityPosUnnorm m β₁ γ₁ g₁ β₂ γ₂ g₂ := by
    simp only [xyFidelityPosUnnorm_def, xyModeU_sq_add_xyModeV_sq_symm]
  have hneg : xyFidelityNegUnnorm m β₂ γ₂ g₂ β₁ γ₁ g₁ =
      xyFidelityNegUnnorm m β₁ γ₁ g₁ β₂ γ₂ g₂ := by
    simp only [xyFidelityNegUnnorm_def, xyModeU_sq_add_xyModeV_sq_symm]
    rw [add_comm (β₂ * xyBoundaryEnergyZero g₂), add_comm (β₂ * xyBoundaryEnergyPi g₂)]
  rw [xyFidelity_def, xyFidelity_def, hpos, hneg,
    mul_comm (xyPartitionFunction m β₂ γ₂ g₂) (xyPartitionFunction m β₁ γ₁ g₁)]

/-- Exchange symmetry of the PPA thermal fidelity:
$F_F^+(\beta_2, \gamma_2, g_2 \mid \beta_1, \gamma_1, g_1) =
F_F^+(\beta_1, \gamma_1, g_1 \mid \beta_2, \gamma_2, g_2)$. -/
theorem xyPPAFidelity_symm (m : ℕ) (β₁ γ₁ g₁ β₂ γ₂ g₂ : ℝ) :
    xyPPAFidelity m β₂ γ₂ g₂ β₁ γ₁ g₁ = xyPPAFidelity m β₁ γ₁ g₁ β₂ γ₂ g₂ := by
  simp only [xyPPAFidelity_def, xyModeU_sq_add_xyModeV_sq_symm,
    mul_comm (partitionPosFermionic m β₂ γ₂ g₂) (partitionPosFermionic m β₁ γ₁ g₁)]

private lemma prod_momentum_neg_field {n : ℕ} {f : Fin n → ℝ}
    (hf : ∀ j, f (Fin.rev j) = Real.pi - f j) (β₁ γ₁ g₁ β₂ γ₂ g₂ c : ℝ) :
    (∏ j : Fin n, (Real.sqrt (xyModeU β₁ γ₁ (-g₁) β₂ γ₂ (-g₂) (f j) ^ 2 +
          xyModeV β₁ γ₁ (-g₁) β₂ γ₂ (-g₂) (f j) ^ 2) + c)) =
      ∏ j : Fin n, (Real.sqrt (xyModeU β₁ γ₁ g₁ β₂ γ₂ g₂ (f j) ^ 2 +
          xyModeV β₁ γ₁ g₁ β₂ γ₂ g₂ (f j) ^ 2) + c) :=
  Fintype.prod_equiv Fin.revPerm _ _ fun j ↦ by
    have hswap := xyModeU_sq_add_xyModeV_sq_pi_sub_neg_field β₁ γ₁ (-g₁) β₂ γ₂ (-g₂) (f j)
    rw [neg_neg, neg_neg] at hswap
    rw [Fin.revPerm_apply, hf, hswap]

/-- Field-reflection invariance of the exact thermal fidelity:
$F(\beta_1, \gamma_1, -g_1 \mid \beta_2, \gamma_2, -g_2) =
F(\beta_1, \gamma_1, g_1 \mid \beta_2, \gamma_2, g_2)$. -/
theorem xyFidelity_neg_field (m : ℕ) (β₁ γ₁ g₁ β₂ γ₂ g₂ : ℝ) :
    xyFidelity m β₁ γ₁ (-g₁) β₂ γ₂ (-g₂) = xyFidelity m β₁ γ₁ g₁ β₂ γ₂ g₂ := by
  have hpos : xyFidelityPosUnnorm m β₁ γ₁ (-g₁) β₂ γ₂ (-g₂) =
      xyFidelityPosUnnorm m β₁ γ₁ g₁ β₂ γ₂ g₂ := by
    simp only [xyFidelityPosUnnorm_def, sub_eq_add_neg _ (2 : ℝ),
      prod_momentum_neg_field (posMomentum_rev m)]
  have hneg : xyFidelityNegUnnorm m β₁ γ₁ (-g₁) β₂ γ₂ (-g₂) =
      xyFidelityNegUnnorm m β₁ γ₁ g₁ β₂ γ₂ g₂ := by
    simp only [xyFidelityNegUnnorm_def, sub_eq_add_neg _ (2 : ℝ),
      prod_momentum_neg_field (negMomentum_rev m), xyBoundaryEnergyZero_neg, xyBoundaryEnergyPi_neg]
    rw [show (β₁ * -xyBoundaryEnergyPi g₁ + β₂ * -xyBoundaryEnergyPi g₂) / 2 =
        -((β₁ * xyBoundaryEnergyPi g₁ + β₂ * xyBoundaryEnergyPi g₂) / 2) by ring,
      show (β₁ * -xyBoundaryEnergyZero g₁ + β₂ * -xyBoundaryEnergyZero g₂) / 2 =
        -((β₁ * xyBoundaryEnergyZero g₁ + β₂ * xyBoundaryEnergyZero g₂) / 2) by ring,
      Real.cosh_neg, Real.cosh_neg, Real.sinh_neg, Real.sinh_neg]
    ring
  rw [xyFidelity_def, xyFidelity_def, hpos, hneg, xyPartitionFunction_neg_field,
    xyPartitionFunction_neg_field]

/-- Field-reflection invariance of the PPA thermal fidelity:
$F_F^+(\beta_1, \gamma_1, -g_1 \mid \beta_2, \gamma_2, -g_2) =
F_F^+(\beta_1, \gamma_1, g_1 \mid \beta_2, \gamma_2, g_2)$. -/
theorem xyPPAFidelity_neg_field (m : ℕ) (β₁ γ₁ g₁ β₂ γ₂ g₂ : ℝ) :
    xyPPAFidelity m β₁ γ₁ (-g₁) β₂ γ₂ (-g₂) = xyPPAFidelity m β₁ γ₁ g₁ β₂ γ₂ g₂ := by
  rw [xyPPAFidelity_def, xyPPAFidelity_def, prod_momentum_neg_field (posMomentum_rev m),
    partitionPosFermionic_neg_field, partitionPosFermionic_neg_field]

end AlgebraicAndSymmetry

/-! ### 4. Equal-Hamiltonian Gibbs Fidelity, Self-Fidelity, and Infinite Temperature -/

section EqualHamiltonianAndNormalization

private lemma sqrt_xyModeU_sq_add_xyModeV_sq_same (β₁ β₂ γ g k : ℝ) :
    Real.sqrt (xyModeU β₁ γ g β₂ γ g k ^ 2 + xyModeV β₁ γ g β₂ γ g k ^ 2) =
      2 * Real.cosh (2 * (((β₁ + β₂) / 2) * xyModeEnergy γ g k)) := by
  rw [xyModeU_def, xyModeV_def, modeFidelityU_def, modeFidelityV_def, sub_self, zero_div,
    Real.cos_zero, Real.sin_zero, mul_one, mul_zero, sq (0 : ℝ), mul_zero, add_zero,
    Real.sqrt_sq (by positivity)]
  congr 2; ring

private lemma two_cosh_two_mul_add_two' (x : ℝ) :
    2 * Real.cosh (2 * x) + 2 = (2 * Real.cosh x) * (2 * Real.cosh x) := by
  rw [Real.cosh_two_mul]; linear_combination -2 * Real.cosh_sq_sub_sinh_sq x

private lemma two_cosh_two_mul_sub_two' (x : ℝ) :
    2 * Real.cosh (2 * x) - 2 = (2 * Real.sinh x) * (2 * Real.sinh x) := by
  rw [Real.cosh_two_mul]; linear_combination 2 * Real.cosh_sq_sub_sinh_sq x

/-- Exact commuting Gibbs fidelity formula for the periodic XY chain at equal $(\gamma, g)$:
$F(\beta_1, \gamma, g \mid \beta_2, \gamma, g) =
Z((\beta_1 + \beta_2)/2, \gamma, g) / \sqrt{Z(\beta_1, \gamma, g)\,Z(\beta_2, \gamma, g)}$. -/
theorem xyFidelity_same_hamiltonian (m : ℕ) (β₁ β₂ γ g : ℝ) :
    xyFidelity m β₁ γ g β₂ γ g =
      xyPartitionFunction m ((β₁ + β₂) / 2) γ g /
        Real.sqrt (xyPartitionFunction m β₁ γ g * xyPartitionFunction m β₂ γ g) := by
  set βm : ℝ := (β₁ + β₂) / 2
  have hpos : xyFidelityPosUnnorm m β₁ γ g β₂ γ g =
      (partitionPosFermionic m βm γ g + partitionPosBoundary m βm γ g) / 2 := by
    rw [xyFidelityPosUnnorm_def, partitionPosFermionic_def, partitionPosBoundary_def,
      Fintype.prod_sum_type, Fintype.prod_sum_type]
    simp only [sqrt_xyModeU_sq_add_xyModeV_sq_same, fullPosMomentum_apply_inl,
      fullPosMomentum_apply_inr, xyModeEnergy_neg, ← Finset.prod_mul_distrib,
      two_cosh_two_mul_add_two', two_cosh_two_mul_sub_two']
    dsimp only [βm]; ring
  have hneg : xyFidelityNegUnnorm m β₁ γ g β₂ γ g =
      (partitionNegFermionic m βm γ g - partitionNegBoundary m βm γ g) / 2 := by
    rw [xyFidelityNegUnnorm_def, partitionNegFermionic_def, partitionNegBoundary_def,
      Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_bool,
      Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_bool]
    simp only [sqrt_xyModeU_sq_add_xyModeV_sq_same, fullNegModeEnergy_apply_inl_inl,
      fullNegModeEnergy_apply_inl_inr, fullNegModeEnergy_apply_inr_false,
      fullNegModeEnergy_apply_inr_true, ← Finset.prod_mul_distrib,
      two_cosh_two_mul_add_two', two_cosh_two_mul_sub_two']
    rw [show (β₁ * xyBoundaryEnergyZero g + β₂ * xyBoundaryEnergyZero g) / 2 =
        βm * xyBoundaryEnergyZero g by dsimp only [βm]; ring,
      show (β₁ * xyBoundaryEnergyPi g + β₂ * xyBoundaryEnergyPi g) / 2 =
        βm * xyBoundaryEnergyPi g by dsimp only [βm]; ring]
    dsimp only [βm]; ring
  rw [xyFidelity_def, hpos, hneg, xyPartitionFunction_def m βm γ g]; congr 1; ring

/-- PPA commuting Gibbs fidelity formula at equal $(\gamma, g)$:
$F_F^+(\beta_1, \gamma, g \mid \beta_2, \gamma, g) =
Z_F^+((\beta_1 + \beta_2)/2, \gamma, g) /
\sqrt{Z_F^+(\beta_1, \gamma, g)\,Z_F^+(\beta_2, \gamma, g)}$. -/
theorem xyPPAFidelity_same_hamiltonian (m : ℕ) (β₁ β₂ γ g : ℝ) :
    xyPPAFidelity m β₁ γ g β₂ γ g =
      partitionPosFermionic m ((β₁ + β₂) / 2) γ g /
        Real.sqrt (partitionPosFermionic m β₁ γ g * partitionPosFermionic m β₂ γ g) := by
  rw [xyPPAFidelity_def, partitionPosFermionic_def m ((β₁ + β₂) / 2) γ g, Fintype.prod_sum_type]
  simp only [sqrt_xyModeU_sq_add_xyModeV_sq_same, fullPosMomentum_apply_inl,
    fullPosMomentum_apply_inr, xyModeEnergy_neg, ← Finset.prod_mul_distrib,
    two_cosh_two_mul_add_two']

/-- Self-fidelity normalization $F(\beta, \gamma, g \mid \beta, \gamma, g) = 1$ for `xyFidelity`. -/
@[simp]
theorem xyFidelity_self (m : ℕ) (β γ g : ℝ) : xyFidelity m β γ g β γ g = 1 := by
  have hz : 0 < xyPartitionFunction m β γ g := xyPartitionFunction_pos m β γ g
  rw [xyFidelity_same_hamiltonian, show (β + β) / 2 = β by ring,
    Real.sqrt_mul_self hz.le, div_self hz.ne']

/-- At $m = 1, \beta = \gamma = g = 1$, the literal halved-argument fidelity formula strictly
underestimates unit self-fidelity: `xyFidelityLiteral 1 1 1 1 1 1 1 < 1`. -/
theorem xyFidelityLiteral_one_lt_one : xyFidelityLiteral 1 1 1 1 1 1 1 < 1 := by
  suffices hlt : xyFidelityLiteral 1 1 1 1 1 1 1 < xyFidelity 1 1 1 1 1 1 1 by
    rwa [xyFidelity_self] at hlt
  rw [xyFidelityLiteral_def, xyFidelity_def]
  have hZ : 0 < Real.sqrt (xyPartitionFunction 1 1 1 1 * xyPartitionFunction 1 1 1 1) :=
    Real.sqrt_pos.mpr (mul_pos (xyPartitionFunction_pos 1 1 1 1) (xyPartitionFunction_pos 1 1 1 1))
  refine div_lt_div_of_pos_right ?_ hZ
  have hneg : xyFidelityNegUnnormLiteral 1 1 1 1 1 1 1 = xyFidelityNegUnnorm 1 1 1 1 1 1 1 := by
    simp [xyFidelityNegUnnormLiteral, xyFidelityNegUnnorm_def]
  rw [hneg]
  suffices hpos : xyFidelityPosUnnormLiteral 1 1 1 1 1 1 1 < xyFidelityPosUnnorm 1 1 1 1 1 1 1 by
    linarith
  set ε : ℝ := xyModeEnergy 1 1 (posMomentum 1 0)
  have hε : 0 < ε := xyModeEnergy_pos_of_mem_Ioo one_ne_zero (posMomentum_mem_Ioo 1 0) 1
  have hlhs : xyFidelityPosUnnormLiteral 1 1 1 1 1 1 1 = 2 * Real.cosh ε := by
    simp only [xyFidelityPosUnnormLiteral, Fin.prod_univ_one, Fin.isValue, xyModeULiteral_def,
      xyModeVLiteral_def, modeFidelityULiteral_def, modeFidelityVLiteral_def, one_mul, sub_self,
      zero_div, Real.cos_zero, Real.sin_zero, mul_zero, mul_one]
    dsimp only [ε]
    rw [add_self_div_two, sq (0 : ℝ), mul_zero, add_zero, Real.sqrt_sq (by positivity)]; ring
  have hrhs : xyFidelityPosUnnorm 1 1 1 1 1 1 1 = 2 * Real.cosh (2 * ε) := by
    simp only [xyFidelityPosUnnorm_def, Fin.prod_univ_one, Fin.isValue, xyModeU_def, xyModeV_def,
      modeFidelityU_def, modeFidelityV_def, one_mul, sub_self, zero_div, Real.cos_zero,
      Real.sin_zero, mul_zero, mul_one, ← two_mul]
    dsimp only [ε]
    rw [sq (0 : ℝ), mul_zero, add_zero, Real.sqrt_sq (by positivity)]; ring
  rw [hlhs, hrhs]
  nlinarith [Real.one_lt_cosh.mpr hε.ne', Real.cosh_two_mul ε, Real.cosh_sq_sub_sinh_sq ε]

/-- Many-body counterexample to the halved hyperbolic arguments in $u_k, v_k$: at $m = 1$,
$\beta = \gamma = g = 1$, `xyFidelityLiteral 1 1 1 1 1 1 1` disagrees with the operator-theoretic
Uhlmann self-fidelity of `xyGibbsDensity 1 1 1 1`. -/
theorem xyFidelityLiteral_one_ne_uhlmannFidelity :
    xyFidelityLiteral 1 1 1 1 1 1 1 ≠
      uhlmannFidelity (xyGibbsDensity 1 1 1 1) (xyGibbsDensity 1 1 1 1) := by
  rw [uhlmannFidelity_self_of_isDensityMatrix (isDensityMatrix_xyGibbsDensity 1 1 1 1)]
  exact xyFidelityLiteral_one_lt_one.ne

/-- Self-fidelity normalization $F_F^+(\beta, \gamma, g \mid \beta, \gamma, g) = 1$ for
`xyPPAFidelity`. -/
@[simp]
theorem xyPPAFidelity_self (m : ℕ) (β γ g : ℝ) : xyPPAFidelity m β γ g β γ g = 1 := by
  have hz : 0 < partitionPosFermionic m β γ g := partitionPosFermionic_pos m β γ g
  rw [xyPPAFidelity_same_hamiltonian, show (β + β) / 2 = β by ring,
    Real.sqrt_mul_self hz.le, div_self hz.ne']

private lemma xyModeU_sq_add_xyModeV_sq_zero_temp_inv (γ₁ g₁ γ₂ g₂ k : ℝ) :
    xyModeU 0 γ₁ g₁ 0 γ₂ g₂ k ^ 2 + xyModeV 0 γ₁ g₁ 0 γ₂ g₂ k ^ 2 =
      xyModeU 0 γ₁ g₁ 0 γ₁ g₁ k ^ 2 + xyModeV 0 γ₁ g₁ 0 γ₁ g₁ k ^ 2 := by
  simp only [xyModeU_def, xyModeV_def, modeFidelityU_def, modeFidelityV_def, zero_mul, add_zero,
    sub_zero, Real.cosh_zero, mul_one]
  linarith [Real.cos_sq_add_sin_sq ((xyBogoliubovAngle γ₁ g₁ k - xyBogoliubovAngle γ₂ g₂ k) / 2),
    Real.cos_sq_add_sin_sq ((xyBogoliubovAngle γ₁ g₁ k - xyBogoliubovAngle γ₁ g₁ k) / 2)]

/-- Infinite-temperature identity $F(0, \gamma_1, g_1 \mid 0, \gamma_2, g_2) = 1$ for
`xyFidelity`. -/
@[simp]
theorem xyFidelity_zero_temp_inv (m : ℕ) (γ₁ g₁ γ₂ g₂ : ℝ) :
    xyFidelity m 0 γ₁ g₁ 0 γ₂ g₂ = 1 := by
  have hZ : xyPartitionFunction m 0 γ₂ g₂ = xyPartitionFunction m 0 γ₁ g₁ := by
    simp [xyPartitionFunction_def, partitionPosFermionic_def, partitionPosBoundary_def,
      partitionNegFermionic_def, partitionNegBoundary_def]
  have hpos : xyFidelityPosUnnorm m 0 γ₁ g₁ 0 γ₂ g₂ = xyFidelityPosUnnorm m 0 γ₁ g₁ 0 γ₁ g₁ := by
    simp only [xyFidelityPosUnnorm_def, xyModeU_sq_add_xyModeV_sq_zero_temp_inv]
  have hneg : xyFidelityNegUnnorm m 0 γ₁ g₁ 0 γ₂ g₂ = xyFidelityNegUnnorm m 0 γ₁ g₁ 0 γ₁ g₁ := by
    simp only [xyFidelityNegUnnorm_def, xyModeU_sq_add_xyModeV_sq_zero_temp_inv, zero_mul]
  rw [xyFidelity_def, hpos, hneg, hZ, ← xyFidelity_def, xyFidelity_self]

/-- Infinite-temperature identity $F_F^+(0, \gamma_1, g_1 \mid 0, \gamma_2, g_2) = 1$ for
`xyPPAFidelity`. -/
@[simp]
theorem xyPPAFidelity_zero_temp_inv (m : ℕ) (γ₁ g₁ γ₂ g₂ : ℝ) :
    xyPPAFidelity m 0 γ₁ g₁ 0 γ₂ g₂ = 1 := by
  have hZ : partitionPosFermionic m 0 γ₂ g₂ = partitionPosFermionic m 0 γ₁ g₁ := by
    simp [partitionPosFermionic_def]
  rw [xyPPAFidelity_def]
  simp only [xyModeU_sq_add_xyModeV_sq_zero_temp_inv, hZ, ← xyPPAFidelity_def, xyPPAFidelity_self]

end EqualHamiltonianAndNormalization

end Papers.arxiv_2105_05055
