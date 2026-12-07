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

public import PaperLib.InformationTheory.QuantumEntropy.Gibbs

import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# General Fidelity Susceptibilities and Two-Level Approximation Fidelity

This module formalizes the general thermal and field fidelity susceptibility operators from
Section 1 (``, ``, lines 100–103) and Section 5
(``, lines 535, 630), together with the Two-Level Approximation (TLA) partition
function, normalized two-level Gibbs density matrix, and equal-temperature TLA field fidelity from
Section 5.1 (``, ``,
``, lines 540–565) of Białończyk, Gómez-Ruiz, and del Campo,
*Uhlmann Fidelity and Fidelity Susceptibility for Integrable Spin Chains at Finite Temperature:
Exact Results*, New J. Phys. 23, 093033 (2021) (`arXiv:2105.05055v2`).

## Main declarations

* `Papers.arxiv_2105_05055.thermalFidelitySusceptibility`,
  `Papers.arxiv_2105_05055.fieldFidelitySusceptibility`: general thermal and field fidelity
  susceptibility operators $\xi(\beta, g)$ and $\chi(\beta, g)$, together with vanishing under
  constant-one fidelity (`fieldFidelitySusceptibility_eq_zero_of_forall_eq_one`) and evenness in
  the driving field (`fieldFidelitySusceptibility_neg`).
* `Papers.arxiv_2105_05055.tlaPartitionFunction`,
  `Papers.arxiv_2105_05055.tlaWeightMatrix`,
  `Papers.arxiv_2105_05055.isDensityMatrix_tlaWeightMatrix`,
  `Papers.arxiv_2105_05055.tlaWeightMatrix_eq_gibbsDensity`,
  `Papers.arxiv_2105_05055.tlaFieldFidelity`: TLA partition function $Z_{\mathrm{TLA}}$,
  normalized 2-level Gibbs density matrix $\rho_{\mathrm{TLA}}$, and equal-temperature TLA
  field fidelity $F_{\mathrm{TLA}}$, with the gap-ratio identity
  `inv_one_add_exp_neg_add_inv_one_add_exp`, self-fidelity normalization
  `tlaFieldFidelity_self`, and field-reversal symmetry `tlaFieldFidelity_neg`.

## Source correspondence

* Section 1 (``, ``) and Section 5 (``):
  `thermalFidelitySusceptibility`, `fieldFidelitySusceptibility`,
  `fieldFidelitySusceptibility_eq_zero_of_forall_eq_one`, `fieldFidelitySusceptibility_neg`.
* Section 5.1 (``, ``,
  ``): `tlaPartitionFunction`, `tlaWeightMatrix`,
  `isDensityMatrix_tlaWeightMatrix`, `tlaWeightMatrix_eq_gibbsDensity`, `tlaFieldFidelity`,
  `tlaFieldFidelity_self`, `tlaFieldFidelity_neg`.

## Formalization Notes

None.
-/

public section
noncomputable section

open scoped ComplexOrder Matrix

namespace Papers.arxiv_2105_05055

/-! ### 1. General Thermal and Field Fidelity Susceptibility Operators -/

section GeneralSusceptibility

/-- The thermal fidelity susceptibility
$\xi(\beta, g) =
-\left.\frac{d^2}{d\delta^2} F(\beta, g \mid \beta + \delta, g)\right|_{\delta = 0}$
associated with a two-state fidelity functional `F : ℝ → ℝ → ℝ → ℝ → ℝ`. -/
def thermalFidelitySusceptibility (F : ℝ → ℝ → ℝ → ℝ → ℝ) (β g : ℝ) : ℝ :=
  -deriv (deriv (fun δ ↦ F β g (β + δ) g)) 0

/-- Definitional expansion of `Papers.arxiv_2105_05055.thermalFidelitySusceptibility`. -/
theorem thermalFidelitySusceptibility_def (F : ℝ → ℝ → ℝ → ℝ → ℝ) (β g : ℝ) :
    thermalFidelitySusceptibility F β g =
      -deriv (deriv (fun δ ↦ F β g (β + δ) g)) 0 := by rfl

/-- The field fidelity susceptibility
$\chi(\beta, g) =
-\left.\frac{d^2}{d\delta^2} F(\beta, g \mid \beta, g + \delta)\right|_{\delta = 0}$
associated with a two-state fidelity functional `F : ℝ → ℝ → ℝ → ℝ → ℝ`. -/
def fieldFidelitySusceptibility (F : ℝ → ℝ → ℝ → ℝ → ℝ) (β g : ℝ) : ℝ :=
  -deriv (deriv (fun δ ↦ F β g β (g + δ))) 0

/-- Definitional expansion of `Papers.arxiv_2105_05055.fieldFidelitySusceptibility`. -/
theorem fieldFidelitySusceptibility_def (F : ℝ → ℝ → ℝ → ℝ → ℝ) (β g : ℝ) :
    fieldFidelitySusceptibility F β g =
      -deriv (deriv (fun δ ↦ F β g β (g + δ))) 0 := by rfl

/-- If `F β g β (g + δ) = 1` for every perturbation `δ` (as at infinite temperature
$\beta = 0$), then the field fidelity susceptibility vanishes. -/
theorem fieldFidelitySusceptibility_eq_zero_of_forall_eq_one
    (F : ℝ → ℝ → ℝ → ℝ → ℝ) (β g : ℝ) (hF : ∀ δ, F β g β (g + δ) = 1) :
    fieldFidelitySusceptibility F β g = 0 := by
  have hfun : (fun δ ↦ F β g β (g + δ)) = fun _ ↦ (1 : ℝ) := funext hF
  rw [fieldFidelitySusceptibility_def, hfun]
  simp

/-- If an equal-temperature fidelity functional `F` is invariant under reversing both fields
`(g₁, g₂) ↦ (-g₁, -g₂)`, then its field fidelity susceptibility is an even function of `g`. -/
theorem fieldFidelitySusceptibility_neg
    (F : ℝ → ℝ → ℝ → ℝ → ℝ) (β g : ℝ)
    (hF : ∀ g₁ g₂, F β (-g₁) β (-g₂) = F β g₁ β g₂) :
    fieldFidelitySusceptibility F β (-g) = fieldFidelitySusceptibility F β g := by
  let φ : ℝ → ℝ := fun δ ↦ F β g β (g + δ)
  have hshift : (fun δ ↦ F β (-g) β (-g + δ)) = fun δ ↦ φ (-δ) := by
    ext δ
    have hneg : -g + δ = -(g + (-δ)) := by ring
    rw [hneg, hF g (g + (-δ))]
  have hd1 : deriv (fun δ ↦ φ (-δ)) = fun δ ↦ -deriv φ (-δ) := by
    ext δ
    exact deriv_comp_neg φ δ
  have hd2 : deriv (deriv (fun δ ↦ φ (-δ))) 0 = deriv (deriv φ) 0 := by
    rw [hd1, deriv.fun_neg, deriv_comp_neg (deriv φ) 0, neg_zero, neg_neg]
  rw [fieldFidelitySusceptibility_def, hshift, hd2, fieldFidelitySusceptibility_def]

end GeneralSusceptibility

/-! ### 2. Two-Level Approximation Gibbs State and Field Fidelity -/

section TLAGibbs

/-- The Two-Level Approximation (TLA) partition function
$Z_{\mathrm{TLA}}(\beta) = e^{-\beta E_0^+} + e^{-\beta E_0^-}$
built from the lowest positive- and negative-parity energies `Epos` and `Eneg`. -/
def tlaPartitionFunction (β Epos Eneg : ℝ) : ℝ :=
  Real.exp (-β * Epos) + Real.exp (-β * Eneg)

/-- Definitional expansion of `Papers.arxiv_2105_05055.tlaPartitionFunction`. -/
theorem tlaPartitionFunction_def (β Epos Eneg : ℝ) :
    tlaPartitionFunction β Epos Eneg = Real.exp (-β * Epos) + Real.exp (-β * Eneg) := by rfl

/-- The TLA partition function is strictly positive for all real parameters. -/
theorem tlaPartitionFunction_pos (β Epos Eneg : ℝ) :
    0 < tlaPartitionFunction β Epos Eneg := by
  rw [tlaPartitionFunction_def]
  positivity

/-- The normalized positive-parity ground-state Boltzmann weight in the TLA equals
$1 / (1 + e^{-\beta \Delta})$ for $\Delta = E_{\mathrm{neg}} - E_{\mathrm{pos}}$. -/
theorem exp_neg_mul_div_tlaPartitionFunction_pos (β Epos Eneg : ℝ) :
    Real.exp (-β * Epos) / tlaPartitionFunction β Epos Eneg =
      1 / (1 + Real.exp (-β * (Eneg - Epos))) := by
  rw [tlaPartitionFunction_def]
  have hpos : Real.exp (-β * Epos) ≠ 0 := (Real.exp_pos _).ne'
  have hratio : Real.exp (-β * Eneg) =
      Real.exp (-β * Epos) * Real.exp (-β * (Eneg - Epos)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hratio]
  have hden : 1 + Real.exp (-β * (Eneg - Epos)) ≠ 0 := by positivity
  field_simp

/-- The normalized negative-parity ground-state Boltzmann weight in the TLA equals
$1 / (1 + e^{\beta \Delta})$ for $\Delta = E_{\mathrm{neg}} - E_{\mathrm{pos}}$. -/
theorem exp_neg_mul_div_tlaPartitionFunction_neg (β Epos Eneg : ℝ) :
    Real.exp (-β * Eneg) / tlaPartitionFunction β Epos Eneg =
      1 / (1 + Real.exp (β * (Eneg - Epos))) := by
  rw [tlaPartitionFunction_def]
  have hneg : Real.exp (-β * Eneg) ≠ 0 := (Real.exp_pos _).ne'
  have hratio : Real.exp (-β * Epos) =
      Real.exp (-β * Eneg) * Real.exp (β * (Eneg - Epos)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hratio]
  have hden : 1 + Real.exp (β * (Eneg - Epos)) ≠ 0 := by positivity
  field_simp
  ring

/-- The two TLA Boltzmann weights sum to `1`:
$(1 + e^{-\beta\Delta})^{-1} + (1 + e^{\beta\Delta})^{-1} = 1$. -/
theorem inv_one_add_exp_neg_add_inv_one_add_exp (β Δ : ℝ) :
    1 / (1 + Real.exp (-β * Δ)) + 1 / (1 + Real.exp (β * Δ)) = 1 := by
  have hmul : -β * Δ = -(β * Δ) := by ring
  rw [hmul, Real.exp_neg]
  have hexp : Real.exp (β * Δ) ≠ 0 := (Real.exp_pos _).ne'
  have h1 : 1 + (Real.exp (β * Δ))⁻¹ ≠ 0 := by positivity
  have h2 : 1 + Real.exp (β * Δ) ≠ 0 := by positivity
  field_simp
  ring

/-- The Two-Level Approximation (TLA) density matrix $\rho_{\mathrm{TLA}}(\beta, g)$ represented
in the orthonormal two-level basis $\{\ket{g^+}, \ket{g^-}\}$ of the lowest positive- and
negative-parity eigenstates. -/
def tlaWeightMatrix (β Epos Eneg : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal
    ![((Real.exp (-β * Epos) / tlaPartitionFunction β Epos Eneg : ℝ) : ℂ),
      ((Real.exp (-β * Eneg) / tlaPartitionFunction β Epos Eneg : ℝ) : ℂ)]

/-- Definitional expansion of `Papers.arxiv_2105_05055.tlaWeightMatrix`. -/
theorem tlaWeightMatrix_def (β Epos Eneg : ℝ) :
    tlaWeightMatrix β Epos Eneg =
      Matrix.diagonal
        ![((Real.exp (-β * Epos) / tlaPartitionFunction β Epos Eneg : ℝ) : ℂ),
          ((Real.exp (-β * Eneg) / tlaPartitionFunction β Epos Eneg : ℝ) : ℂ)] := by rfl

@[simp, grind =]
theorem tlaWeightMatrix_apply_zero_zero (β Epos Eneg : ℝ) :
    tlaWeightMatrix β Epos Eneg 0 0 =
      ((Real.exp (-β * Epos) / tlaPartitionFunction β Epos Eneg : ℝ) : ℂ) := by
  simp [tlaWeightMatrix_def]

@[simp, grind =]
theorem tlaWeightMatrix_apply_one_one (β Epos Eneg : ℝ) :
    tlaWeightMatrix β Epos Eneg 1 1 =
      ((Real.exp (-β * Eneg) / tlaPartitionFunction β Epos Eneg : ℝ) : ℂ) := by
  simp [tlaWeightMatrix_def]

@[simp, grind =]
theorem tlaWeightMatrix_apply_zero_one (β Epos Eneg : ℝ) :
    tlaWeightMatrix β Epos Eneg 0 1 = 0 := by
  simp [tlaWeightMatrix_def]

@[simp, grind =]
theorem tlaWeightMatrix_apply_one_zero (β Epos Eneg : ℝ) :
    tlaWeightMatrix β Epos Eneg 1 0 = 0 := by
  simp [tlaWeightMatrix_def]

/-- The TLA density matrix `tlaWeightMatrix` is a valid quantum density matrix (positive
semidefinite with unit trace). -/
theorem isDensityMatrix_tlaWeightMatrix (β Epos Eneg : ℝ) :
    (tlaWeightMatrix β Epos Eneg).IsDensityMatrix := by
  rw [Matrix.isDensityMatrix_iff]
  refine ⟨?_, ?_⟩
  · rw [tlaWeightMatrix_def, Matrix.posSemidef_diagonal_iff]
    intro i
    fin_cases i
    · change (0 : ℂ) ≤ ((Real.exp (-β * Epos) / tlaPartitionFunction β Epos Eneg : ℝ) : ℂ)
      rw [Complex.zero_le_real]
      exact div_nonneg (Real.exp_pos _).le (tlaPartitionFunction_pos β Epos Eneg).le
    · change (0 : ℂ) ≤ ((Real.exp (-β * Eneg) / tlaPartitionFunction β Epos Eneg : ℝ) : ℂ)
      rw [Complex.zero_le_real]
      exact div_nonneg (Real.exp_pos _).le (tlaPartitionFunction_pos β Epos Eneg).le
  · rw [tlaWeightMatrix_def, Matrix.trace_diagonal, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← Complex.ofReal_add, ← add_div, ← tlaPartitionFunction_def,
      div_self (tlaPartitionFunction_pos β Epos Eneg).ne', Complex.ofReal_one]

/-- `tlaWeightMatrix β Epos Eneg` coincides with the canonical Gibbs density matrix
`Matrix.gibbsDensity` of the diagonal two-level Hamiltonian `diag(Epos, Eneg)` at temperature
parameter `β⁻¹`. -/
theorem tlaWeightMatrix_eq_gibbsDensity (β Epos Eneg : ℝ) :
    tlaWeightMatrix β Epos Eneg =
      Matrix.gibbsDensity (Matrix.diagonal ![(Epos : ℂ), (Eneg : ℂ)]) β⁻¹ := by
  rw [Matrix.gibbsDensity_def, inv_inv, tlaWeightMatrix_def]
  have hK : -(β • Matrix.diagonal ![(Epos : ℂ), (Eneg : ℂ)]) =
      Matrix.diagonal ![((-β * Epos : ℝ) : ℂ), ((-β * Eneg : ℝ) : ℂ)] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mul_comm]
  rw [hK, Matrix.exp_diagonal]
  have hexp_vec : NormedSpace.exp ![((-β * Epos : ℝ) : ℂ), ((-β * Eneg : ℝ) : ℂ)] =
      ![((Real.exp (-β * Epos) : ℝ) : ℂ), ((Real.exp (-β * Eneg) : ℝ) : ℂ)] := by
    funext i
    rw [Pi.coe_exp]
    fin_cases i <;>
      simp [← Complex.exp_eq_exp_ℂ, Complex.ofReal_exp]
  rw [hexp_vec, Matrix.trace_diagonal, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ← Complex.ofReal_add]
  have hre : RCLike.re (((Real.exp (-β * Epos) + Real.exp (-β * Eneg) : ℝ) : ℂ)) =
      tlaPartitionFunction β Epos Eneg := by
    rw [← tlaPartitionFunction_def]
    rfl
  rw [hre]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.diagonal, Complex.real_smul, div_eq_inv_mul, mul_comm]

/-- The TLA Uhlmann fidelity $F_{\mathrm{TLA}}(\beta, g_1 \mid \beta, g_2)$ between two
equal-temperature truncated Gibbs states with symmetry-breaking gap `Δ` and ground-state sector
fidelities `F0pos` and `F0neg`. -/
def tlaFieldFidelity (Δ : ℝ → ℝ) (F0pos F0neg : ℝ → ℝ → ℝ) (β g₁ g₂ : ℝ) : ℝ :=
  (1 / Real.sqrt (1 + Real.exp (-β * Δ g₁))) *
      (F0pos g₁ g₂ / Real.sqrt (1 + Real.exp (-β * Δ g₂))) +
    (1 / Real.sqrt (1 + Real.exp (β * Δ g₁))) *
      (F0neg g₁ g₂ / Real.sqrt (1 + Real.exp (β * Δ g₂)))

/-- Definitional expansion of `Papers.arxiv_2105_05055.tlaFieldFidelity`. -/
theorem tlaFieldFidelity_def (Δ : ℝ → ℝ) (F0pos F0neg : ℝ → ℝ → ℝ) (β g₁ g₂ : ℝ) :
    tlaFieldFidelity Δ F0pos F0neg β g₁ g₂ =
      (1 / Real.sqrt (1 + Real.exp (-β * Δ g₁))) *
          (F0pos g₁ g₂ / Real.sqrt (1 + Real.exp (-β * Δ g₂))) +
        (1 / Real.sqrt (1 + Real.exp (β * Δ g₁))) *
          (F0neg g₁ g₂ / Real.sqrt (1 + Real.exp (β * Δ g₂))) := by rfl

/-- When both ground-state sector fidelities satisfy $F_0^{\pm}(g \mid g) = 1$, the TLA field
fidelity evaluates to `1` at equal fields $g_1 = g_2 = g$. -/
theorem tlaFieldFidelity_self {Δ : ℝ → ℝ} {F0pos F0neg : ℝ → ℝ → ℝ} {β g : ℝ}
    (hpos : F0pos g g = 1) (hneg : F0neg g g = 1) :
    tlaFieldFidelity Δ F0pos F0neg β g g = 1 := by
  rw [tlaFieldFidelity_def, hpos, hneg]
  have hp : 0 ≤ 1 + Real.exp (-β * Δ g) := by positivity
  have hn : 0 ≤ 1 + Real.exp (β * Δ g) := by positivity
  have hsqp : Real.sqrt (1 + Real.exp (-β * Δ g)) * Real.sqrt (1 + Real.exp (-β * Δ g)) =
      1 + Real.exp (-β * Δ g) := Real.mul_self_sqrt hp
  have hsqn : Real.sqrt (1 + Real.exp (β * Δ g)) * Real.sqrt (1 + Real.exp (β * Δ g)) =
      1 + Real.exp (β * Δ g) := Real.mul_self_sqrt hn
  rw [div_mul_div_comm, one_mul, hsqp, div_mul_div_comm, one_mul, hsqn]
  exact inv_one_add_exp_neg_add_inv_one_add_exp β (Δ g)

/-- If the symmetry-breaking gap `Δ` and both ground-state sector fidelities `F0pos`, `F0neg`
are symmetric under field reversal, then `tlaFieldFidelity` is invariant under
`(g₁, g₂) ↦ (-g₁, -g₂)`. -/
theorem tlaFieldFidelity_neg {Δ : ℝ → ℝ} {F0pos F0neg : ℝ → ℝ → ℝ}
    (hΔ : ∀ g, Δ (-g) = Δ g)
    (hpos : ∀ g₁ g₂, F0pos (-g₁) (-g₂) = F0pos g₁ g₂)
    (hneg : ∀ g₁ g₂, F0neg (-g₁) (-g₂) = F0neg g₁ g₂)
    (β g₁ g₂ : ℝ) :
    tlaFieldFidelity Δ F0pos F0neg β (-g₁) (-g₂) =
      tlaFieldFidelity Δ F0pos F0neg β g₁ g₂ := by
  simp only [tlaFieldFidelity_def, hΔ, hpos, hneg]

end TLAGibbs

end Papers.arxiv_2105_05055
