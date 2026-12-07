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

public import Papers.arxiv_2105_05055.GroundSusceptibility
public import Papers.arxiv_2105_05055.TwoLevelFidelity

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.Calculus.Taylor.Basic

/-!
# Two-Level Approximation Gibbs State, Field Fidelity Susceptibility, and Critical Scaling

This module formalizes Section 5.1 (``, ``,
``, ``, ``, lines 540–643)
of Białończyk, Gómez-Ruiz, and del Campo, *Uhlmann Fidelity and Fidelity Susceptibility for
Integrable Spin Chains at Finite Temperature: Exact Results*, New J. Phys. 23, 093033 (2021)
(`arXiv:2105.05055v2`), constructing the genuine rank-2 Two-Level Approximation (TLA) Gibbs density
matrix on the parity-graded Ising sector Hilbert space, deriving its operator-theoretic Uhlmann
fidelity, evaluating the TLA field fidelity susceptibility and gap-variation remainder $R(\beta)$,
proving the quadratic $N^2$ critical peak scaling, and establishing the high-temperature failure
limit $\lim_{\beta \to 0} \chi_{\mathrm{TLA}}(\beta) = \frac{1}{96}(2N^2 - 3N + 1)$.

## Main declarations

* `Papers.arxiv_2105_05055.isingTLAPartitionFunction`,
  `Papers.arxiv_2105_05055.isingTLAGibbsDensity`,
  `Papers.arxiv_2105_05055.isDensityMatrix_isingTLAGibbsDensity`,
  `Papers.arxiv_2105_05055.uhlmannFidelity_isingTLAGibbsDensity`,
  `Papers.arxiv_2105_05055.uhlmannFidelity_isingTLAGibbsDensity_same_temp`: Ising TLA partition
  function $Z_{\mathrm{TLA}}(\beta, g)$, rank-2 truncated Gibbs density matrix
  $\rho_{\mathrm{TLA}}(\beta, g)$ on the parity-graded direct-sum Hilbert space, density-matrix
  validity, and operator-theoretic Uhlmann fidelity derivation of ``.
* `Papers.arxiv_2105_05055.tlaGapRemainderDeriv`,
  `Papers.arxiv_2105_05055.tlaGapRemainderExpanded`,
  `Papers.arxiv_2105_05055.tlaGapRemainderExpanded_eq_cosh`,
  `Papers.arxiv_2105_05055.tlaGapRemainderDeriv_eq_expanded`,
  `Papers.arxiv_2105_05055.tlaFieldFidelity_secondDeriv_eq`: gap-variation remainder $R(\beta)$,
  cancellation of $\Delta''$ terms, $\cosh^{-2}$ reduction, and TLA susceptibility differentiation.
* `Papers.arxiv_2105_05055.tlaScaledBeta`,
  `Papers.arxiv_2105_05055.tlaCriticalSusceptibility`,
  `Papers.arxiv_2105_05055.tendsto_tlaCriticalSusceptibility_zero`,
  `Papers.arxiv_2105_05055.tendsto_tlaCriticalSusceptibility_div_sq_atTop`: rescaled inverse
  temperature $x(\beta) = \frac{\pi}{4N}\beta$, asymptotic critical TLA susceptibility,
  high-temperature limit ``, and quadratic $N^2$ scaling along $\beta_N = 4N / \pi$.
* `Papers.arxiv_2105_05055.fieldFidelitySusceptibility_isingTLAGibbsDensity`,
  `Papers.arxiv_2105_05055.uhlmannFidelity_isingTLAGibbsDensity_taylor_isLittleO`,
  `Papers.arxiv_2105_05055.fieldFidelitySusceptibility_isingTLAGibbsDensity_one`,
  `Papers.arxiv_2105_05055.tendsto_fieldFidelitySusceptibility_isingTLAGibbsDensity_one_zero`:
  callback-free field fidelity susceptibility, second-order Peano Taylor expansion, critical-point
  evaluation at $g = 1$, and high-temperature limit for the exact-gap Ising TLA Gibbs density
  matrix.

## Source correspondence

* Section 5.1 (``, ``,
  ``): `isingTLAPartitionFunction`, `isingTLAGibbsDensity`,
  `isDensityMatrix_isingTLAGibbsDensity`, `uhlmannFidelity_isingTLAGibbsDensity`,
  `uhlmannFidelity_isingTLAGibbsDensity_same_temp`.
* Section 5.1 (``, ``, lines 580–640):
  `tlaGapRemainderDeriv`, `tlaGapRemainderExpanded`, `tlaGapRemainderExpanded_eq_cosh`,
  `tlaGapRemainderDeriv_eq_expanded`, `tlaFieldFidelity_secondDeriv_eq`,
  `fieldFidelitySusceptibility_tlaFieldFidelity`, `tlaScaledBeta`,
  `tlaGapRemainderExpanded_critical`, `tlaCriticalSusceptibility`,
  `tlaCriticalSusceptibility_eq_secondDeriv`, `tlaCriticalSusceptibility_zero`,
  `tendsto_tlaCriticalSusceptibility_zero`, `tendsto_tlaCriticalSusceptibility_div_sq_atTop`,
  `fieldFidelitySusceptibility_isingTLAGibbsDensity`,
  `uhlmannFidelity_isingTLAGibbsDensity_taylor_isLittleO`,
  `fieldFidelitySusceptibility_isingTLAGibbsDensity_one`,
  `tendsto_fieldFidelitySusceptibility_isingTLAGibbsDensity_one_zero`.

## Formalization Notes

None in this module.
-/

public section
noncomputable section

open Asymptotics Filter Set
open scoped ComplexOrder ContDiff Matrix MatrixOrder Topology

namespace Papers.arxiv_2105_05055

/-! ### 1. Rank-2 Ising TLA Gibbs Density Matrix and Operator Uhlmann Fidelity -/

section IsingTLAGibbs

/-- Transverse-field Ising Two-Level Approximation (TLA) partition function
$Z_{\mathrm{TLA}}(\beta, g) = e^{-\beta E_0^+(1, g)} + e^{-\beta E_0^-(1, g)}$ for even chain
length $N = 2m$. -/
def isingTLAPartitionFunction (m : ℕ) (β g : ℝ) : ℝ :=
  tlaPartitionFunction β (posGroundEnergy m 1 g) (negGroundEnergy m 1 g)

/-- Definitional expansion of `isingTLAPartitionFunction`. -/
theorem isingTLAPartitionFunction_def (m : ℕ) (β g : ℝ) :
    isingTLAPartitionFunction m β g =
      tlaPartitionFunction β (posGroundEnergy m 1 g) (negGroundEnergy m 1 g) := by rfl

/-- Strict positivity of `isingTLAPartitionFunction`. -/
theorem isingTLAPartitionFunction_pos (m : ℕ) (β g : ℝ) :
    0 < isingTLAPartitionFunction m β g :=
  tlaPartitionFunction_pos β (posGroundEnergy m 1 g) (negGroundEnergy m 1 g)

/-- Field-reversal symmetry $Z_{\mathrm{TLA}}(\beta, -g) = Z_{\mathrm{TLA}}(\beta, g)$. -/
theorem isingTLAPartitionFunction_neg_field (m : ℕ) (β g : ℝ) :
    isingTLAPartitionFunction m β (-g) = isingTLAPartitionFunction m β g := by
  rw [isingTLAPartitionFunction_def, isingTLAPartitionFunction_def, posGroundEnergy_neg_field,
    negGroundEnergy_neg_field]

/-- Genuine rank-2 truncated Gibbs density matrix $\rho_{\mathrm{TLA}}(\beta, g)$ of the
transverse-field Ising chain ($N = 2m$) on the parity-graded direct-sum Hilbert space, built from
the orthogonal sector ground-state projections $\ket{g^+}\bra{g^+}$ and $\ket{g^-}\bra{g^-}$
weighted by their Boltzmann factors. -/
def isingTLAGibbsDensity (m : ℕ) (β g : ℝ) :
    Matrix
      (ParityTensorIdx (fun _ : Fin m ↦ Fin 2) (fun _ : Fin m ↦ Fin 2) ⊕
        ParityTensorIdx (NegModeDim m) (NegModeDim m))
      (ParityTensorIdx (fun _ : Fin m ↦ Fin 2) (fun _ : Fin m ↦ Fin 2) ⊕
        ParityTensorIdx (NegModeDim m) (NegModeDim m)) ℂ :=
  Matrix.fromBlocks
    (((Real.exp (-β * posGroundEnergy m 1 g) / isingTLAPartitionFunction m β g : ℝ) : ℂ) •
      pureStateProj (isingPosSectorGroundVec m g))
    0 0
    (((Real.exp (-β * negGroundEnergy m 1 g) / isingTLAPartitionFunction m β g : ℝ) : ℂ) •
      pureStateProj (isingNegSectorGroundVec m g))

/-- Definitional expansion of `isingTLAGibbsDensity`. -/
theorem isingTLAGibbsDensity_def (m : ℕ) (β g : ℝ) :
    isingTLAGibbsDensity m β g =
      Matrix.fromBlocks
        (((Real.exp (-β * posGroundEnergy m 1 g) / isingTLAPartitionFunction m β g : ℝ) : ℂ) •
          pureStateProj (isingPosSectorGroundVec m g))
        0 0
        (((Real.exp (-β * negGroundEnergy m 1 g) / isingTLAPartitionFunction m β g : ℝ) : ℂ) •
          pureStateProj (isingNegSectorGroundVec m g)) := by rfl

private lemma ofReal_smul_posSemidef {n : Type*} {w : ℝ} (hw : 0 ≤ w)
    {A : Matrix n n ℂ} (hA : A.PosSemidef) : ((w : ℂ) • A).PosSemidef := by
  have heq : (w : ℂ) • A = w • A := by ext i j; simp [Complex.real_smul]
  rw [heq]
  exact hA.smul hw

/-- Positive semidefiniteness of `isingTLAGibbsDensity m β g`. -/
theorem posSemidef_isingTLAGibbsDensity (m : ℕ) (β g : ℝ) :
    (isingTLAGibbsDensity m β g).PosSemidef := by
  rw [isingTLAGibbsDensity_def]
  have hz : 0 ≤ isingTLAPartitionFunction m β g := (isingTLAPartitionFunction_pos m β g).le
  exact posSemidef_fromBlocks_zero
    (ofReal_smul_posSemidef (div_nonneg (Real.exp_pos _).le hz) (posSemidef_pureStateProj _))
    (ofReal_smul_posSemidef (div_nonneg (Real.exp_pos _).le hz) (posSemidef_pureStateProj _))

/-- Unit trace normalization $\mathrm{Tr}(\rho_{\mathrm{TLA}}(\beta, g)) = 1$. -/
@[simp]
theorem trace_isingTLAGibbsDensity (m : ℕ) (β g : ℝ) :
    (isingTLAGibbsDensity m β g).trace = 1 := by
  have hz : isingTLAPartitionFunction m β g ≠ 0 := (isingTLAPartitionFunction_pos m β g).ne'
  have htr : ∀ {dp dn : Type} [Fintype dp] [Fintype dn]
      (A : Matrix dp dp ℂ) (D : Matrix dn dn ℂ),
      (Matrix.fromBlocks A 0 0 D).trace = A.trace + D.trace := by
    intro _ _ _ _ A D; simp [Matrix.trace]
  rw [isingTLAGibbsDensity_def, htr, Matrix.trace_smul, Matrix.trace_smul,
    trace_pureStateProj, trace_pureStateProj, norm_isingPosSectorGroundVec,
    norm_isingNegSectorGroundVec, one_pow, Complex.ofReal_one, smul_eq_mul, mul_one, smul_eq_mul,
    mul_one, ← Complex.ofReal_add, ← add_div, ← tlaPartitionFunction_def,
    ← isingTLAPartitionFunction_def, div_self hz, Complex.ofReal_one]

/-- `isingTLAGibbsDensity m β g` is a valid quantum density matrix (positive semidefinite with unit
trace). -/
theorem isDensityMatrix_isingTLAGibbsDensity (m : ℕ) (β g : ℝ) :
    (isingTLAGibbsDensity m β g).IsDensityMatrix :=
  Matrix.isDensityMatrix_iff.mpr
    ⟨posSemidef_isingTLAGibbsDensity m β g, trace_isingTLAGibbsDensity m β g⟩

/-- General operator-theoretic Uhlmann fidelity between two Ising TLA Gibbs density matrices at
arbitrary inverse temperatures $\beta_1, \beta_2$ and transverse fields $g_1, g_2$. -/
theorem uhlmannFidelity_isingTLAGibbsDensity (m : ℕ) (β₁ g₁ β₂ g₂ : ℝ) :
    uhlmannFidelity (isingTLAGibbsDensity m β₁ g₁) (isingTLAGibbsDensity m β₂ g₂) =
      Real.sqrt
          ((Real.exp (-β₁ * posGroundEnergy m 1 g₁) / isingTLAPartitionFunction m β₁ g₁) *
            (Real.exp (-β₂ * posGroundEnergy m 1 g₂) / isingTLAPartitionFunction m β₂ g₂)) *
        isingPosGroundOverlap m g₁ g₂ +
      Real.sqrt
          ((Real.exp (-β₁ * negGroundEnergy m 1 g₁) / isingTLAPartitionFunction m β₁ g₁) *
            (Real.exp (-β₂ * negGroundEnergy m 1 g₂) / isingTLAPartitionFunction m β₂ g₂)) *
        isingNegGroundOverlap m g₁ g₂ := by
  have hwpos (β g : ℝ) :
      0 ≤ Real.exp (-β * posGroundEnergy m 1 g) / isingTLAPartitionFunction m β g :=
    div_nonneg (Real.exp_pos _).le (isingTLAPartitionFunction_pos m β g).le
  have hwneg (β g : ℝ) :
      0 ≤ Real.exp (-β * negGroundEnergy m 1 g) / isingTLAPartitionFunction m β g :=
    div_nonneg (Real.exp_pos _).le (isingTLAPartitionFunction_pos m β g).le
  rw [isingTLAGibbsDensity_def, isingTLAGibbsDensity_def,
    uhlmannFidelity_fromBlocks_zero
      (ofReal_smul_posSemidef (hwpos β₁ g₁) (posSemidef_pureStateProj _))
      (ofReal_smul_posSemidef (hwneg β₁ g₁) (posSemidef_pureStateProj _))
      (ofReal_smul_posSemidef (hwpos β₂ g₂) (posSemidef_pureStateProj _))
      (ofReal_smul_posSemidef (hwneg β₂ g₂) (posSemidef_pureStateProj _)),
    uhlmannFidelity_smul (hwpos β₁ g₁) (hwpos β₂ g₂)
      (posSemidef_pureStateProj _) (posSemidef_pureStateProj _),
    uhlmannFidelity_smul (hwneg β₁ g₁) (hwneg β₂ g₂)
      (posSemidef_pureStateProj _) (posSemidef_pureStateProj _),
    uhlmannFidelity_pureStateProj
      (norm_isingPosSectorGroundVec m g₁) (norm_isingPosSectorGroundVec m g₂),
    uhlmannFidelity_pureStateProj
      (norm_isingNegSectorGroundVec m g₁) (norm_isingNegSectorGroundVec m g₂),
    pureStateOverlapFidelity_isingPosSectorGroundVec,
    pureStateOverlapFidelity_isingNegSectorGroundVec]

/-- Operator-theoretic Uhlmann fidelity derivation of the equal-temperature TLA field fidelity
formula (``): for all $m$, $\beta$, and fields $g_1, g_2$,
`uhlmannFidelity (isingTLAGibbsDensity m β g₁) (isingTLAGibbsDensity m β g₂)` equals
`tlaFieldFidelity (isingSymmetryGap m) (isingPosGroundOverlap m) (isingNegGroundOverlap m) β g₁ g₂`.
-/
theorem uhlmannFidelity_isingTLAGibbsDensity_same_temp (m : ℕ) (β g₁ g₂ : ℝ) :
    uhlmannFidelity (isingTLAGibbsDensity m β g₁) (isingTLAGibbsDensity m β g₂) =
      tlaFieldFidelity (isingSymmetryGap m) (isingPosGroundOverlap m) (isingNegGroundOverlap m)
        β g₁ g₂ := by
  rw [uhlmannFidelity_isingTLAGibbsDensity, isingTLAPartitionFunction_def,
    isingTLAPartitionFunction_def, exp_neg_mul_div_tlaPartitionFunction_pos,
    exp_neg_mul_div_tlaPartitionFunction_pos, exp_neg_mul_div_tlaPartitionFunction_neg,
    exp_neg_mul_div_tlaPartitionFunction_neg, ← isingSymmetryGap_def, ← isingSymmetryGap_def,
    tlaFieldFidelity_def]
  have hsqrt_div (x y F0 : ℝ) (hx : 0 ≤ x) :
      Real.sqrt ((1 / x) * (1 / y)) * F0 = (1 / Real.sqrt x) * (F0 / Real.sqrt y) := by
    rw [Real.sqrt_mul (div_nonneg zero_le_one hx), one_div, one_div, Real.sqrt_inv, Real.sqrt_inv]
    ring
  rw [hsqrt_div _ _ _ (by positivity), hsqrt_div _ _ _ (by positivity)]

/-- Field-reversal invariance of the equal-temperature Ising TLA Uhlmann fidelity:
`uhlmannFidelity (isingTLAGibbsDensity m β (-g₁)) (isingTLAGibbsDensity m β (-g₂)) =`
`uhlmannFidelity (isingTLAGibbsDensity m β g₁) (isingTLAGibbsDensity m β g₂)`. -/
theorem uhlmannFidelity_isingTLAGibbsDensity_same_temp_neg (m : ℕ) (β g₁ g₂ : ℝ) :
    uhlmannFidelity (isingTLAGibbsDensity m β (-g₁)) (isingTLAGibbsDensity m β (-g₂)) =
      uhlmannFidelity (isingTLAGibbsDensity m β g₁) (isingTLAGibbsDensity m β g₂) := by
  rw [uhlmannFidelity_isingTLAGibbsDensity_same_temp,
    uhlmannFidelity_isingTLAGibbsDensity_same_temp]
  exact tlaFieldFidelity_neg (isingSymmetryGap_neg_field m) (isingPosGroundOverlap_neg m)
    (isingNegGroundOverlap_neg m) β g₁ g₂

end IsingTLAGibbs

/-! ### 2. TLA Field Susceptibility Differentiation, Gap Remainder, and Critical Scaling -/

section TLASusceptibility

/-- Second-derivative remainder term $R(\beta)$ arising from the field dependence of the
symmetry-breaking gap $\Delta(g + \delta)$ in the TLA field fidelity susceptibility. -/
def tlaGapRemainderDeriv (β Δ₀ : ℝ) (Δ : ℝ → ℝ) : ℝ :=
  -deriv (deriv (fun δ ↦
    1 / (Real.sqrt (1 + Real.exp (-β * Δ₀)) * Real.sqrt (1 + Real.exp (-β * Δ δ))) +
      1 / (Real.sqrt (1 + Real.exp (β * Δ₀)) * Real.sqrt (1 + Real.exp (β * Δ δ))))) 0

/-- Definitional expansion of `tlaGapRemainderDeriv`. -/
theorem tlaGapRemainderDeriv_def (β Δ₀ : ℝ) (Δ : ℝ → ℝ) :
    tlaGapRemainderDeriv β Δ₀ Δ =
      -deriv (deriv (fun δ ↦
        1 / (Real.sqrt (1 + Real.exp (-β * Δ₀)) * Real.sqrt (1 + Real.exp (-β * Δ δ))) +
          1 / (Real.sqrt (1 + Real.exp (β * Δ₀)) * Real.sqrt (1 + Real.exp (β * Δ δ))))) 0 := by
  rfl

/-- Explicit four-term expanded form of the TLA gap-variation remainder $R(\beta)$ in terms of
`β`, the gap `Δ₀`, and its first derivative `Δ'`. -/
def tlaGapRemainderExpanded (β Δ₀ Δ' : ℝ) : ℝ :=
  (β ^ 2 * Real.exp (β * Δ₀) * Δ' ^ 2) / (2 * (Real.exp (β * Δ₀) + 1) ^ 2) -
    (3 * β ^ 2 * Real.exp (β * Δ₀) * Δ' ^ 2) / (4 * (Real.exp (β * Δ₀) + 1) ^ 3) +
    (β ^ 2 * Real.exp (-β * Δ₀) * Δ' ^ 2) / (2 * (Real.exp (-β * Δ₀) + 1) ^ 2) -
    (3 * β ^ 2 * Real.exp (-β * Δ₀) * Δ' ^ 2) / (4 * (Real.exp (-β * Δ₀) + 1) ^ 3)

/-- Definitional expansion of `tlaGapRemainderExpanded`. -/
theorem tlaGapRemainderExpanded_def (β Δ₀ Δ' : ℝ) :
    tlaGapRemainderExpanded β Δ₀ Δ' =
      (β ^ 2 * Real.exp (β * Δ₀) * Δ' ^ 2) / (2 * (Real.exp (β * Δ₀) + 1) ^ 2) -
        (3 * β ^ 2 * Real.exp (β * Δ₀) * Δ' ^ 2) / (4 * (Real.exp (β * Δ₀) + 1) ^ 3) +
        (β ^ 2 * Real.exp (-β * Δ₀) * Δ' ^ 2) / (2 * (Real.exp (-β * Δ₀) + 1) ^ 2) -
        (3 * β ^ 2 * Real.exp (-β * Δ₀) * Δ' ^ 2) / (4 * (Real.exp (-β * Δ₀) + 1) ^ 3) := by
  rfl

/-- Exact hyperbolic reduction of `tlaGapRemainderExpanded` to
$\frac{\beta^2 \Delta'^2}{16 \cosh^2(\beta\Delta_0 / 2)}$. -/
theorem tlaGapRemainderExpanded_eq_cosh (β Δ₀ Δ' : ℝ) :
    tlaGapRemainderExpanded β Δ₀ Δ' =
      (β ^ 2 * Δ' ^ 2) / (16 * Real.cosh (β * Δ₀ / 2) ^ 2) := by
  rw [tlaGapRemainderExpanded_def, Real.cosh_eq]
  have h1 : Real.exp (β * Δ₀ / 2) ^ 2 = Real.exp (β * Δ₀) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have h2 : Real.exp (-(β * Δ₀ / 2)) = (Real.exp (β * Δ₀ / 2))⁻¹ := Real.exp_neg _
  have h3 : Real.exp (-β * Δ₀) = (Real.exp (β * Δ₀))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  have hhalf : Real.exp (β * Δ₀ / 2) ≠ 0 := (Real.exp_pos _).ne'
  have hexp : Real.exp (β * Δ₀) ≠ 0 := (Real.exp_pos _).ne'
  rw [h3, h2]
  have hcosh : ((Real.exp (β * Δ₀ / 2) + (Real.exp (β * Δ₀ / 2))⁻¹) / 2) ^ 2 =
      (Real.exp (β * Δ₀) + 1) ^ 2 / (4 * Real.exp (β * Δ₀)) := by
    rw [← h1]; field_simp; ring
  rw [hcosh]
  have hd1 : Real.exp (β * Δ₀) + 1 ≠ 0 := by positivity
  have hd2 : (Real.exp (β * Δ₀))⁻¹ + 1 ≠ 0 := by positivity
  field_simp
  ring

private lemma contDiffAt_inv_sqrt_one_add_exp {a : ℝ} {Δ : ℝ → ℝ}
    (hΔ : ContDiffAt ℝ 2 Δ 0) :
    ContDiffAt ℝ 2 (fun δ ↦ 1 / Real.sqrt (1 + Real.exp (a * Δ δ))) 0 := by
  have hexp : ContDiffAt ℝ 2 (fun δ ↦ 1 + Real.exp (a * Δ δ)) 0 :=
    contDiffAt_const.add ((contDiffAt_const.mul hΔ).exp)
  have hne : 1 + Real.exp (a * Δ 0) ≠ 0 := by positivity
  have hsqrt : ContDiffAt ℝ 2 (fun δ ↦ Real.sqrt (1 + Real.exp (a * Δ δ))) 0 := hexp.sqrt hne
  have hsne : Real.sqrt (1 + Real.exp (a * Δ 0)) ≠ 0 := by positivity
  exact contDiffAt_const.div hsqrt hsne

private lemma second_deriv_add_zero {u v : ℝ → ℝ}
    (hu : ContDiffAt ℝ 2 u 0) (hv : ContDiffAt ℝ 2 v 0) :
    deriv (deriv (fun δ ↦ u δ + v δ)) 0 = deriv (deriv u) 0 + deriv (deriv v) 0 := by
  have huev : ∀ᶠ δ in 𝓝 (0 : ℝ), DifferentiableAt ℝ u δ :=
    (hu.eventually (by simp)).mono fun δ hδ ↦ hδ.differentiableAt (by norm_num)
  have hvev : ∀ᶠ δ in 𝓝 (0 : ℝ), DifferentiableAt ℝ v δ :=
    (hv.eventually (by simp)).mono fun δ hδ ↦ hδ.differentiableAt (by norm_num)
  have hd_eq : deriv (fun δ ↦ u δ + v δ) =ᶠ[𝓝 0] fun δ ↦ deriv u δ + deriv v δ := by
    filter_upwards [huev, hvev] with δ hdu hdv
    exact deriv_fun_add hdu hdv
  have hdu' : DifferentiableAt ℝ (deriv u) 0 :=
    (hu.derivWithin (by norm_num)).differentiableAt one_ne_zero
  have hdv' : DifferentiableAt ℝ (deriv v) 0 :=
    (hv.derivWithin (by norm_num)).differentiableAt one_ne_zero
  rw [hd_eq.deriv_eq, deriv_fun_add hdu' hdv']

private lemma second_deriv_mul_of_val_zero_deriv_zero {f A : ℝ → ℝ}
    (hf : ContDiffAt ℝ 2 f 0) (hA : ContDiffAt ℝ 2 A 0)
    (hf0 : f 0 = 0) (hf'0 : deriv f 0 = 0) :
    deriv (deriv (fun δ ↦ f δ * A δ)) 0 = deriv (deriv f) 0 * A 0 := by
  have hfev : ∀ᶠ δ in 𝓝 (0 : ℝ), DifferentiableAt ℝ f δ :=
    (hf.eventually (by simp)).mono fun δ hδ ↦ hδ.differentiableAt (by norm_num)
  have hAev : ∀ᶠ δ in 𝓝 (0 : ℝ), DifferentiableAt ℝ A δ :=
    (hA.eventually (by simp)).mono fun δ hδ ↦ hδ.differentiableAt (by norm_num)
  have hd_eq : deriv (fun δ ↦ f δ * A δ) =ᶠ[𝓝 0]
      fun δ ↦ deriv f δ * A δ + f δ * deriv A δ := by
    filter_upwards [hfev, hAev] with δ hdf hdA
    exact deriv_fun_mul hdf hdA
  have hdf' : DifferentiableAt ℝ (deriv f) 0 :=
    (hf.derivWithin (by norm_num)).differentiableAt one_ne_zero
  have hdA' : DifferentiableAt ℝ (deriv A) 0 :=
    (hA.derivWithin (by norm_num)).differentiableAt one_ne_zero
  have hf1 : DifferentiableAt ℝ f 0 := hf.differentiableAt (by norm_num)
  have hA1 : DifferentiableAt ℝ A 0 := hA.differentiableAt (by norm_num)
  rw [hd_eq.deriv_eq, ((hdf'.hasDerivAt.fun_mul hA1.hasDerivAt).fun_add
    (hf1.hasDerivAt.fun_mul hdA'.hasDerivAt)).deriv, hf0, hf'0]
  ring

private lemma second_deriv_tlaGap_branch {a Δ₀ : ℝ} {Δ : ℝ → ℝ}
    (hΔ : ContDiffAt ℝ 2 Δ 0) (hΔ0 : Δ 0 = Δ₀) :
    -(1 / Real.sqrt (1 + Real.exp (a * Δ₀))) *
        deriv (deriv (fun δ ↦ 1 / Real.sqrt (1 + Real.exp (a * Δ δ)))) 0 =
      (a * deriv (deriv Δ) 0 * Real.exp (a * Δ₀)) / (2 * (Real.exp (a * Δ₀) + 1) ^ 2) +
        (a ^ 2 * Real.exp (a * Δ₀) * deriv Δ 0 ^ 2) / (2 * (Real.exp (a * Δ₀) + 1) ^ 2) -
        (3 * a ^ 2 * Real.exp (a * Δ₀) ^ 2 * deriv Δ 0 ^ 2) /
          (4 * (Real.exp (a * Δ₀) + 1) ^ 3) := by
  have hΔev : ∀ᶠ δ in 𝓝 (0 : ℝ), DifferentiableAt ℝ Δ δ :=
    (hΔ.eventually (by simp)).mono fun δ hδ ↦ hδ.differentiableAt (by norm_num)
  let g : ℝ → ℝ := fun δ ↦
    -(a / 2) * (deriv Δ δ * Real.exp (a * Δ δ) /
      ((1 + Real.exp (a * Δ δ)) * Real.sqrt (1 + Real.exp (a * Δ δ))))
  have hd_ev : ∀ᶠ δ in 𝓝 (0 : ℝ),
      HasDerivAt (fun t ↦ 1 / Real.sqrt (1 + Real.exp (a * Δ t))) (g δ) δ := by
    filter_upwards [hΔev] with δ hδ
    have hvpos : 0 < 1 + Real.exp (a * Δ δ) := by positivity
    have hsqrt_ne : Real.sqrt (1 + Real.exp (a * Δ δ)) ≠ 0 := (Real.sqrt_pos.mpr hvpos).ne'
    have hexp_d : HasDerivAt (fun t ↦ 1 + Real.exp (a * Δ t))
        (a * Real.exp (a * Δ δ) * deriv Δ δ) δ := by
      have hd := (hδ.hasDerivAt.const_mul a).exp
      convert hd.const_add (1 : ℝ) using 1
      ring
    have hsqrt_d : HasDerivAt (fun t ↦ Real.sqrt (1 + Real.exp (a * Δ t)))
        ((a * Real.exp (a * Δ δ) * deriv Δ δ) / (2 * Real.sqrt (1 + Real.exp (a * Δ δ)))) δ :=
      hexp_d.sqrt hvpos.ne'
    have hinv_d : HasDerivAt (fun t ↦ 1 / Real.sqrt (1 + Real.exp (a * Δ t)))
        (-((a * Real.exp (a * Δ δ) * deriv Δ δ) / (2 * Real.sqrt (1 + Real.exp (a * Δ δ)))) /
          Real.sqrt (1 + Real.exp (a * Δ δ)) ^ 2) δ := by
      simpa only [one_div] using hsqrt_d.fun_inv hsqrt_ne
    convert hinv_d using 1
    have hsq : Real.sqrt (1 + Real.exp (a * Δ δ)) ^ 2 = 1 + Real.exp (a * Δ δ) :=
      Real.sq_sqrt hvpos.le
    dsimp only [g]
    rw [hsq]
    field_simp
  have hd_eq : deriv (fun δ ↦ 1 / Real.sqrt (1 + Real.exp (a * Δ δ))) =ᶠ[𝓝 0] g :=
    hd_ev.mono fun δ hδ ↦ hδ.deriv
  rw [hd_eq.deriv_eq]
  have hΔ1 : HasDerivAt Δ (deriv Δ 0) 0 := (hΔ.differentiableAt (by norm_num)).hasDerivAt
  have hΔ2 : HasDerivAt (deriv Δ) (deriv (deriv Δ) 0) 0 :=
    ((hΔ.derivWithin (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
  have hexp0 : HasDerivAt (fun δ ↦ Real.exp (a * Δ δ)) (a * deriv Δ 0 * Real.exp (a * Δ 0)) 0 := by
    simpa [mul_comm, mul_assoc, mul_left_comm] using (hΔ1.const_mul a).exp
  have hnum : HasDerivAt (fun δ ↦ deriv Δ δ * Real.exp (a * Δ δ))
      (deriv (deriv Δ) 0 * Real.exp (a * Δ 0) +
        deriv Δ 0 * (a * deriv Δ 0 * Real.exp (a * Δ 0))) 0 :=
    hΔ2.fun_mul hexp0
  have hvpos0 : 0 < 1 + Real.exp (a * Δ 0) := by positivity
  have hv0 : HasDerivAt (fun δ ↦ 1 + Real.exp (a * Δ δ))
      (a * deriv Δ 0 * Real.exp (a * Δ 0)) 0 :=
    hexp0.const_add (1 : ℝ)
  have hsqrt0 : HasDerivAt (fun δ ↦ Real.sqrt (1 + Real.exp (a * Δ δ)))
      ((a * deriv Δ 0 * Real.exp (a * Δ 0)) / (2 * Real.sqrt (1 + Real.exp (a * Δ 0)))) 0 :=
    hv0.sqrt hvpos0.ne'
  have hden : HasDerivAt
      (fun δ ↦ (1 + Real.exp (a * Δ δ)) * Real.sqrt (1 + Real.exp (a * Δ δ)))
      ((a * deriv Δ 0 * Real.exp (a * Δ 0)) * Real.sqrt (1 + Real.exp (a * Δ 0)) +
        (1 + Real.exp (a * Δ 0)) *
          ((a * deriv Δ 0 * Real.exp (a * Δ 0)) / (2 * Real.sqrt (1 + Real.exp (a * Δ 0))))) 0 :=
    hv0.fun_mul hsqrt0
  have hden_ne : (1 + Real.exp (a * Δ 0)) * Real.sqrt (1 + Real.exp (a * Δ 0)) ≠ 0 := by positivity
  have hquo := (hnum.fun_div hden hden_ne).const_mul (-(a / 2))
  change HasDerivAt g _ 0 at hquo
  rw [hquo.deriv, hΔ0]
  have hvpos : 0 < 1 + Real.exp (a * Δ₀) := by positivity
  have hsq : Real.sqrt (1 + Real.exp (a * Δ₀)) ^ 2 = 1 + Real.exp (a * Δ₀) :=
    Real.sq_sqrt hvpos.le
  have hs_ne : Real.sqrt (1 + Real.exp (a * Δ₀)) ≠ 0 := (Real.sqrt_pos.mpr hvpos).ne'
  have hv_ne : Real.exp (a * Δ₀) + 1 ≠ 0 := by positivity
  have hcancel : (1 + Real.exp (a * Δ₀)) *
      (a * deriv Δ 0 * Real.exp (a * Δ₀) / (2 * Real.sqrt (1 + Real.exp (a * Δ₀)))) =
      (a * deriv Δ 0 * Real.exp (a * Δ₀) / 2) * Real.sqrt (1 + Real.exp (a * Δ₀)) := by
    calc (1 + Real.exp (a * Δ₀)) *
          (a * deriv Δ 0 * Real.exp (a * Δ₀) / (2 * Real.sqrt (1 + Real.exp (a * Δ₀))))
        = Real.sqrt (1 + Real.exp (a * Δ₀)) ^ 2 *
            (a * deriv Δ 0 * Real.exp (a * Δ₀) / (2 * Real.sqrt (1 + Real.exp (a * Δ₀)))) := by
          rw [hsq]
      _ = (a * deriv Δ 0 * Real.exp (a * Δ₀) / 2) * Real.sqrt (1 + Real.exp (a * Δ₀)) := by
          field_simp
  have hden_sq : ((1 + Real.exp (a * Δ₀)) * Real.sqrt (1 + Real.exp (a * Δ₀))) ^ 2 =
      (1 + Real.exp (a * Δ₀)) ^ 3 := by
    rw [mul_pow, hsq]; ring
  rw [hcancel, hden_sq]
  field_simp
  ring

private lemma tlaGapRemainderDeriv_eq_expanded_of_contDiffAt
    {β Δ₀ : ℝ} {Δ : ℝ → ℝ} (hΔ : ContDiffAt ℝ 2 Δ 0) (hΔ0 : Δ 0 = Δ₀) :
    tlaGapRemainderDeriv β Δ₀ Δ = tlaGapRemainderExpanded β Δ₀ (deriv Δ 0) := by
  rw [tlaGapRemainderDeriv_def]
  let c₁ : ℝ := 1 / Real.sqrt (1 + Real.exp (-β * Δ₀))
  let c₂ : ℝ := 1 / Real.sqrt (1 + Real.exp (β * Δ₀))
  let f₁ : ℝ → ℝ := fun δ ↦ c₁ * (1 / Real.sqrt (1 + Real.exp (-β * Δ δ)))
  let f₂ : ℝ → ℝ := fun δ ↦ c₂ * (1 / Real.sqrt (1 + Real.exp (β * Δ δ)))
  have hfun : (fun δ ↦
      1 / (Real.sqrt (1 + Real.exp (-β * Δ₀)) * Real.sqrt (1 + Real.exp (-β * Δ δ))) +
        1 / (Real.sqrt (1 + Real.exp (β * Δ₀)) * Real.sqrt (1 + Real.exp (β * Δ δ)))) =
      fun δ ↦ f₁ δ + f₂ δ := by
    ext δ; simp only [f₁, f₂, c₁, c₂]; ring
  have hf₁_cd : ContDiffAt ℝ 2 f₁ 0 :=
    contDiffAt_const.mul (contDiffAt_inv_sqrt_one_add_exp (a := -β) hΔ)
  have hf₂_cd : ContDiffAt ℝ 2 f₂ 0 :=
    contDiffAt_const.mul (contDiffAt_inv_sqrt_one_add_exp (a := β) hΔ)
  rw [hfun, second_deriv_add_zero hf₁_cd hf₂_cd]
  have hd1 : deriv (deriv f₁) 0 =
      c₁ * deriv (deriv (fun δ ↦ 1 / Real.sqrt (1 + Real.exp (-β * Δ δ)))) 0 := by
    have h1 : deriv f₁ = fun δ ↦ c₁ * deriv (fun t ↦ 1 / Real.sqrt (1 + Real.exp (-β * Δ t))) δ :=
      funext fun δ ↦ deriv_const_mul_field c₁
    rw [h1, deriv_const_mul_field]
  have hd2 : deriv (deriv f₂) 0 =
      c₂ * deriv (deriv (fun δ ↦ 1 / Real.sqrt (1 + Real.exp (β * Δ δ)))) 0 := by
    have h2 : deriv f₂ = fun δ ↦ c₂ * deriv (fun t ↦ 1 / Real.sqrt (1 + Real.exp (β * Δ t))) δ :=
      funext fun δ ↦ deriv_const_mul_field c₂
    rw [h2, deriv_const_mul_field]
  have hneg_add : -(deriv (deriv f₁) 0 + deriv (deriv f₂) 0) =
      (-c₁ * deriv (deriv (fun δ ↦ 1 / Real.sqrt (1 + Real.exp (-β * Δ δ)))) 0) +
        (-c₂ * deriv (deriv (fun δ ↦ 1 / Real.sqrt (1 + Real.exp (β * Δ δ)))) 0) := by
    rw [hd1, hd2]; ring
  rw [hneg_add]
  have hb1 := second_deriv_tlaGap_branch (a := -β) hΔ hΔ0
  have hb2 := second_deriv_tlaGap_branch (a := β) hΔ hΔ0
  change -c₁ * deriv (deriv (fun δ ↦ 1 / Real.sqrt (1 + Real.exp (-β * Δ δ)))) 0 = _ at hb1
  change -c₂ * deriv (deriv (fun δ ↦ 1 / Real.sqrt (1 + Real.exp (β * Δ δ)))) 0 = _ at hb2
  rw [hb1, hb2, tlaGapRemainderExpanded_def]
  have hexp : Real.exp (-β * Δ₀) = (Real.exp (β * Δ₀))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  have hne : Real.exp (β * Δ₀) ≠ 0 := (Real.exp_pos _).ne'
  have hd1' : Real.exp (β * Δ₀) + 1 ≠ 0 := by positivity
  have hd2' : (Real.exp (β * Δ₀))⁻¹ + 1 ≠ 0 := by positivity
  rw [hexp]
  field_simp
  ring

/-- Cancellation of $\Delta''(0)$ and exact evaluation of the TLA gap-variation remainder: for any
twice continuously differentiable gap function `Δ : ℝ → ℝ` with `Δ 0 = Δ₀`, the second derivative
`deriv (deriv Δ) 0` cancels identically and
`tlaGapRemainderDeriv β Δ₀ Δ = tlaGapRemainderExpanded β Δ₀ (deriv Δ 0)`. -/
theorem tlaGapRemainderDeriv_eq_expanded {β Δ₀ : ℝ} {Δ : ℝ → ℝ}
    (hΔ : ContDiff ℝ 2 Δ) (hΔ0 : Δ 0 = Δ₀) :
    tlaGapRemainderDeriv β Δ₀ Δ = tlaGapRemainderExpanded β Δ₀ (deriv Δ 0) :=
  tlaGapRemainderDeriv_eq_expanded_of_contDiffAt hΔ.contDiffAt hΔ0

/-- Full TLA susceptibility second-derivative decomposition: differentiating the equal-temperature
TLA fidelity twice at `δ = 0` decomposes into the Boltzmann-weighted positive- and negative-parity
ground-state susceptibilities plus `tlaGapRemainderExpanded`. -/
theorem tlaFieldFidelity_secondDeriv_eq
    {β Δ₀ χ0pos χ0neg : ℝ} {F0pos_δ F0neg_δ Δ_δ : ℝ → ℝ}
    (hFpos_diff : ContDiffAt ℝ 2 F0pos_δ 0)
    (hFneg_diff : ContDiffAt ℝ 2 F0neg_δ 0)
    (hΔ_diff : ContDiffAt ℝ 2 Δ_δ 0)
    (hFpos_val : F0pos_δ 0 = 1) (hFpos_d1 : deriv F0pos_δ 0 = 0)
    (hFpos_d2 : -deriv (deriv F0pos_δ) 0 = χ0pos)
    (hFneg_val : F0neg_δ 0 = 1) (hFneg_d1 : deriv F0neg_δ 0 = 0)
    (hFneg_d2 : -deriv (deriv F0neg_δ) 0 = χ0neg)
    (hΔ_val : Δ_δ 0 = Δ₀) :
    -deriv (deriv (fun δ ↦
      (1 / Real.sqrt (1 + Real.exp (-β * Δ₀))) *
          (F0pos_δ δ / Real.sqrt (1 + Real.exp (-β * Δ_δ δ))) +
        (1 / Real.sqrt (1 + Real.exp (β * Δ₀))) *
          (F0neg_δ δ / Real.sqrt (1 + Real.exp (β * Δ_δ δ))))) 0 =
      χ0pos / (1 + Real.exp (-β * Δ₀)) + χ0neg / (1 + Real.exp (β * Δ₀)) +
        tlaGapRemainderExpanded β Δ₀ (deriv Δ_δ 0) := by
  let A : ℝ → ℝ := fun δ ↦
    1 / (Real.sqrt (1 + Real.exp (-β * Δ₀)) * Real.sqrt (1 + Real.exp (-β * Δ_δ δ)))
  let B : ℝ → ℝ := fun δ ↦
    1 / (Real.sqrt (1 + Real.exp (β * Δ₀)) * Real.sqrt (1 + Real.exp (β * Δ_δ δ)))
  let fp : ℝ → ℝ := fun δ ↦ F0pos_δ δ - 1
  let fn : ℝ → ℝ := fun δ ↦ F0neg_δ δ - 1
  have hA_cd : ContDiffAt ℝ 2 A 0 := by
    have hA' : A = fun δ ↦
        (1 / Real.sqrt (1 + Real.exp (-β * Δ₀))) *
          (1 / Real.sqrt (1 + Real.exp (-β * Δ_δ δ))) := by ext δ; ring
    rw [hA']
    exact contDiffAt_const.mul (contDiffAt_inv_sqrt_one_add_exp (a := -β) hΔ_diff)
  have hB_cd : ContDiffAt ℝ 2 B 0 := by
    have hB' : B = fun δ ↦
        (1 / Real.sqrt (1 + Real.exp (β * Δ₀))) *
          (1 / Real.sqrt (1 + Real.exp (β * Δ_δ δ))) := by ext δ; ring
    rw [hB']
    exact contDiffAt_const.mul (contDiffAt_inv_sqrt_one_add_exp (a := β) hΔ_diff)
  have hfp_cd : ContDiffAt ℝ 2 fp 0 := hFpos_diff.sub contDiffAt_const
  have hfn_cd : ContDiffAt ℝ 2 fn 0 := hFneg_diff.sub contDiffAt_const
  have hfun : (fun δ ↦
      (1 / Real.sqrt (1 + Real.exp (-β * Δ₀))) *
          (F0pos_δ δ / Real.sqrt (1 + Real.exp (-β * Δ_δ δ))) +
        (1 / Real.sqrt (1 + Real.exp (β * Δ₀))) *
          (F0neg_δ δ / Real.sqrt (1 + Real.exp (β * Δ_δ δ)))) =
      fun δ ↦ (fp δ * A δ + fn δ * B δ) + (A δ + B δ) := by
    ext δ; simp only [fp, fn, A, B]; ring
  rw [hfun,
    second_deriv_add_zero ((hfp_cd.mul hA_cd).add (hfn_cd.mul hB_cd)) (hA_cd.add hB_cd),
    second_deriv_add_zero (hfp_cd.mul hA_cd) (hfn_cd.mul hB_cd)]
  have hfp0 : fp 0 = 0 := by simp [fp, hFpos_val]
  have hfn0 : fn 0 = 0 := by simp [fn, hFneg_val]
  have hfp'0 : deriv fp 0 = 0 := by
    have h : fp = fun δ ↦ F0pos_δ δ - 1 := rfl
    rw [h, deriv_sub_const, hFpos_d1]
  have hfn'0 : deriv fn 0 = 0 := by
    have h : fn = fun δ ↦ F0neg_δ δ - 1 := rfl
    rw [h, deriv_sub_const, hFneg_d1]
  have hfp''0 : deriv (deriv fp) 0 = -χ0pos := by
    have hd : deriv fp = deriv F0pos_δ := funext fun _ ↦ deriv_sub_const 1
    rw [hd, ← hFpos_d2, neg_neg]
  have hfn''0 : deriv (deriv fn) 0 = -χ0neg := by
    have hd : deriv fn = deriv F0neg_δ := funext fun _ ↦ deriv_sub_const 1
    rw [hd, ← hFneg_d2, neg_neg]
  rw [second_deriv_mul_of_val_zero_deriv_zero hfp_cd hA_cd hfp0 hfp'0,
    second_deriv_mul_of_val_zero_deriv_zero hfn_cd hB_cd hfn0 hfn'0, hfp''0, hfn''0]
  have hrem : -deriv (deriv (fun δ ↦ A δ + B δ)) 0 =
      tlaGapRemainderExpanded β Δ₀ (deriv Δ_δ 0) := by
    simpa only [tlaGapRemainderDeriv_def, A, B] using
      tlaGapRemainderDeriv_eq_expanded_of_contDiffAt hΔ_diff hΔ_val
  have hA0 : A 0 = 1 / (1 + Real.exp (-β * Δ₀)) := by
    have hp : 0 ≤ 1 + Real.exp (-β * Δ₀) := by positivity
    simp only [A, hΔ_val, Real.mul_self_sqrt hp]
  have hB0 : B 0 = 1 / (1 + Real.exp (β * Δ₀)) := by
    have hn : 0 ≤ 1 + Real.exp (β * Δ₀) := by positivity
    simp only [B, hΔ_val, Real.mul_self_sqrt hn]
  rw [hA0, hB0]
  linear_combination hrem

/-- Field fidelity susceptibility of `tlaFieldFidelity` evaluated via
`tlaFieldFidelity_secondDeriv_eq`. -/
theorem fieldFidelitySusceptibility_tlaFieldFidelity
    {Δ : ℝ → ℝ} {F0pos F0neg : ℝ → ℝ → ℝ} {β g χ0pos χ0neg : ℝ}
    (hFpos_diff : ContDiffAt ℝ 2 (fun δ ↦ F0pos g (g + δ)) 0)
    (hFneg_diff : ContDiffAt ℝ 2 (fun δ ↦ F0neg g (g + δ)) 0)
    (hΔ_diff : ContDiffAt ℝ 2 (fun δ ↦ Δ (g + δ)) 0)
    (hFpos_val : F0pos g g = 1) (hFpos_d1 : deriv (fun δ ↦ F0pos g (g + δ)) 0 = 0)
    (hFpos_d2 : -deriv (deriv (fun δ ↦ F0pos g (g + δ))) 0 = χ0pos)
    (hFneg_val : F0neg g g = 1) (hFneg_d1 : deriv (fun δ ↦ F0neg g (g + δ)) 0 = 0)
    (hFneg_d2 : -deriv (deriv (fun δ ↦ F0neg g (g + δ))) 0 = χ0neg) :
    fieldFidelitySusceptibility
        (fun _ g₁ _ g₂ ↦ tlaFieldFidelity Δ F0pos F0neg β g₁ g₂) β g =
      χ0pos / (1 + Real.exp (-β * Δ g)) + χ0neg / (1 + Real.exp (β * Δ g)) +
        tlaGapRemainderExpanded β (Δ g) (deriv (fun δ ↦ Δ (g + δ)) 0) := by
  rw [fieldFidelitySusceptibility_def]
  simp_rw [tlaFieldFidelity_def]
  exact tlaFieldFidelity_secondDeriv_eq hFpos_diff hFneg_diff hΔ_diff
    (by simpa only [add_zero] using hFpos_val) hFpos_d1 hFpos_d2
    (by simpa only [add_zero] using hFneg_val) hFneg_d1 hFneg_d2 (by rw [add_zero])

/-- Rescaled inverse temperature $x(\beta) = \frac{\pi}{4N}\beta$ at the critical point. -/
def tlaScaledBeta (N : ℕ) (β : ℝ) : ℝ :=
  (Real.pi / (4 * (N : ℝ))) * β

/-- Definitional expansion of `tlaScaledBeta`. -/
theorem tlaScaledBeta_def (N : ℕ) (β : ℝ) :
    tlaScaledBeta N β = (Real.pi / (4 * (N : ℝ))) * β := by rfl

@[simp, grind =]
theorem tlaScaledBeta_zero (N : ℕ) : tlaScaledBeta N 0 = 0 := by
  simp [tlaScaledBeta_def]

/-- Critical scaling form of the TLA gap-variation remainder $R(x(\beta))$ for $N \ne 0$ under the
asymptotic critical gap $\Delta_0 = \frac{\pi}{2N}$ and $\Delta'_c = \frac{\pi}{4N} + 1$. -/
theorem tlaGapRemainderExpanded_critical {N : ℕ} (hN : N ≠ 0) (β : ℝ) :
    tlaGapRemainderExpanded β (Real.pi / (2 * (N : ℝ))) (Real.pi / (4 * (N : ℝ)) + 1) =
      (tlaScaledBeta N β ^ 2 / (16 * Real.cosh (tlaScaledBeta N β) ^ 2)) *
        ((16 / Real.pi ^ 2) * (N : ℝ) ^ 2 + (8 / Real.pi) * (N : ℝ) + 1) := by
  rw [tlaGapRemainderExpanded_eq_cosh, tlaScaledBeta_def]
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have harg : β * (Real.pi / (2 * (N : ℝ))) / 2 = Real.pi / (4 * (N : ℝ)) * β := by ring
  rw [harg]
  have hcosh : Real.cosh (Real.pi / (4 * (N : ℝ)) * β) ≠ 0 := (Real.cosh_pos _).ne'
  field_simp
  ring

/-- Critical TLA fidelity susceptibility $\chi_{\mathrm{TLA}}(\beta)$ at system size `N`
(``). -/
def tlaCriticalSusceptibility (N : ℕ) (β : ℝ) : ℝ :=
  ((1 / 32 : ℝ) * (N : ℝ) * ((N : ℝ) - 1)) /
      (1 + Real.exp (-β * (Real.pi / (2 * (N : ℝ))))) +
    ((1 / 96 : ℝ) * ((N : ℝ) ^ 2 - 3 * (N : ℝ) + 2)) /
      (1 + Real.exp (β * (Real.pi / (2 * (N : ℝ))))) +
    (tlaScaledBeta N β ^ 2 / (16 * Real.cosh (tlaScaledBeta N β) ^ 2)) *
      ((16 / Real.pi ^ 2) * (N : ℝ) ^ 2 + (8 / Real.pi) * (N : ℝ) + 1)

/-- Definitional expansion of `tlaCriticalSusceptibility`. -/
theorem tlaCriticalSusceptibility_def (N : ℕ) (β : ℝ) :
    tlaCriticalSusceptibility N β =
      ((1 / 32 : ℝ) * (N : ℝ) * ((N : ℝ) - 1)) /
          (1 + Real.exp (-β * (Real.pi / (2 * (N : ℝ))))) +
        ((1 / 96 : ℝ) * ((N : ℝ) ^ 2 - 3 * (N : ℝ) + 2)) /
          (1 + Real.exp (β * (Real.pi / (2 * (N : ℝ))))) +
        (tlaScaledBeta N β ^ 2 / (16 * Real.cosh (tlaScaledBeta N β) ^ 2)) *
          ((16 / Real.pi ^ 2) * (N : ℝ) ^ 2 + (8 / Real.pi) * (N : ℝ) + 1) := by rfl

/-- For `N ≠ 0`, `tlaCriticalSusceptibility N β` equals the general TLA susceptibility
decomposition evaluated at $\chi_0^+ = \frac{1}{32}N(N-1)$, $\chi_0^- = \frac{1}{96}(N^2 - 3N + 2)$,
$\Delta_0 = \frac{\pi}{2N}$, and $\Delta'_c = \frac{\pi}{4N} + 1$. -/
theorem tlaCriticalSusceptibility_eq_secondDeriv {N : ℕ} (hN : N ≠ 0) (β : ℝ) :
    tlaCriticalSusceptibility N β =
      ((1 / 32 : ℝ) * (N : ℝ) * ((N : ℝ) - 1)) /
          (1 + Real.exp (-β * (Real.pi / (2 * (N : ℝ))))) +
        ((1 / 96 : ℝ) * ((N : ℝ) ^ 2 - 3 * (N : ℝ) + 2)) /
          (1 + Real.exp (β * (Real.pi / (2 * (N : ℝ))))) +
        tlaGapRemainderExpanded β (Real.pi / (2 * (N : ℝ))) (Real.pi / (4 * (N : ℝ)) + 1) := by
  rw [tlaCriticalSusceptibility_def, tlaGapRemainderExpanded_critical hN β]

/-- At infinite temperature $\beta = 0$, `tlaCriticalSusceptibility N 0` evaluates to
$\frac{1}{96}(2N^2 - 3N + 1)$. -/
theorem tlaCriticalSusceptibility_zero (N : ℕ) :
    tlaCriticalSusceptibility N 0 =
      (1 / 96 : ℝ) * (2 * (N : ℝ) ^ 2 - 3 * (N : ℝ) + 1) := by
  rw [tlaCriticalSusceptibility_def, tlaScaledBeta_zero]
  norm_num
  ring

/-- Continuity of `tlaCriticalSusceptibility N` on `ℝ`. -/
@[fun_prop]
theorem continuous_tlaCriticalSusceptibility (N : ℕ) :
    Continuous (tlaCriticalSusceptibility N) := by
  simp_rw [funext (tlaCriticalSusceptibility_def N), funext (tlaScaledBeta_def N)]
  refine Continuous.add (Continuous.add ?_ ?_) ?_
  · exact continuous_const.div (continuous_const.add (by fun_prop)) fun _ ↦ by positivity
  · exact continuous_const.div (continuous_const.add (by fun_prop)) fun _ ↦ by positivity
  · refine Continuous.mul (Continuous.div (by fun_prop) ?_ fun _ ↦ ?_) continuous_const
    · exact continuous_const.mul ((Real.continuous_cosh.comp (by fun_prop)).pow 2)
    · exact mul_ne_zero (by norm_num) (pow_ne_zero 2 (Real.cosh_pos _).ne')

/-- High-temperature failure limit of the asymptotic critical TLA susceptibility (``):
$\lim_{\beta \to 0} \chi_{\mathrm{TLA}}(\beta) = \frac{1}{96}(2N^2 - 3N + 1)$. -/
theorem tendsto_tlaCriticalSusceptibility_zero (N : ℕ) :
    Filter.Tendsto (tlaCriticalSusceptibility N) (nhds 0)
      (nhds ((1 / 96 : ℝ) * (2 * (N : ℝ) ^ 2 - 3 * (N : ℝ) + 1))) := by
  rw [← tlaCriticalSusceptibility_zero N]
  exact (continuous_tlaCriticalSusceptibility N).continuousAt

/-- Quadratic $N^2$ enhancement of `tlaCriticalSusceptibility` along the linear inverse-temperature
scaling $\beta_N = \frac{4N}{\pi}$ (where $x(\beta_N) = 1$):
$\lim_{N \to \infty} \chi_{\mathrm{TLA}}(4N/\pi) / N^2$ converges to a strictly positive constant.
-/
theorem tendsto_tlaCriticalSusceptibility_div_sq_atTop :
    Filter.Tendsto
      (fun N : ℕ ↦ tlaCriticalSusceptibility N (4 * (N : ℝ) / Real.pi) / (N : ℝ) ^ 2)
      Filter.atTop
      (nhds ((1 / 32 : ℝ) / (1 + Real.exp (-2)) + (1 / 96 : ℝ) / (1 + Real.exp 2) +
        1 / (Real.pi ^ 2 * Real.cosh 1 ^ 2))) := by
  have hinv1 : Filter.Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hinv2 : Filter.Tendsto (fun N : ℕ ↦ ((N : ℝ) ^ 2)⁻¹) Filter.atTop (nhds 0) := by
    simpa [inv_pow] using hinv1.pow 2
  let c₀ : ℝ := (1 / 32 : ℝ) / (1 + Real.exp (-2)) + (1 / 96 : ℝ) / (1 + Real.exp 2) +
    1 / (Real.pi ^ 2 * Real.cosh 1 ^ 2)
  let c₁ : ℝ := -(1 / 32 : ℝ) / (1 + Real.exp (-2)) - (3 / 96 : ℝ) / (1 + Real.exp 2) +
    1 / (2 * Real.pi * Real.cosh 1 ^ 2)
  let c₂ : ℝ := (2 / 96 : ℝ) / (1 + Real.exp 2) + 1 / (16 * Real.cosh 1 ^ 2)
  have hlim : Filter.Tendsto (fun N : ℕ ↦ c₀ + c₁ * (N : ℝ)⁻¹ + c₂ * ((N : ℝ) ^ 2)⁻¹)
      Filter.atTop (nhds c₀) := by
    have h := (tendsto_const_nhds (x := c₀)).add (hinv1.const_mul c₁)
    have h' := h.add (hinv2.const_mul c₂)
    simpa [mul_zero, add_zero] using h'
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN)
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hcosh : Real.cosh 1 ≠ 0 := (Real.cosh_pos 1).ne'
  have he1 : 1 + Real.exp (-2) ≠ 0 := by positivity
  have he2 : 1 + Real.exp 2 ≠ 0 := by positivity
  rw [tlaCriticalSusceptibility_def, tlaScaledBeta_def]
  have hx : Real.pi / (4 * (N : ℝ)) * (4 * (N : ℝ) / Real.pi) = 1 := by field_simp
  have hm : -(4 * (N : ℝ) / Real.pi) * (Real.pi / (2 * (N : ℝ))) = -2 := by field_simp; ring
  have hp : 4 * (N : ℝ) / Real.pi * (Real.pi / (2 * (N : ℝ))) = 2 := by field_simp; ring
  rw [hx, hm, hp]
  dsimp only [c₀, c₁, c₂]
  field_simp
  ring

/-- Strict positivity of the thermodynamic $N^2$-scaling coefficient
$\lim_{N \to \infty} \chi_{\mathrm{TLA}}(4N/\pi) / N^2 > 0$. -/
theorem tlaCriticalSusceptibility_peak_coeff_pos :
    0 < (1 / 32 : ℝ) / (1 + Real.exp (-2)) + (1 / 96 : ℝ) / (1 + Real.exp 2) +
      1 / (Real.pi ^ 2 * Real.cosh 1 ^ 2) := by
  have hcosh : 0 < Real.cosh 1 := Real.cosh_pos 1
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

end TLASusceptibility

/-! ### 3. Callback-Free Ising TLA Susceptibility, Taylor Series, and Critical Limits -/

section IsingTLASusceptibility

/-- Exact field fidelity susceptibility of the rank-2 Ising TLA Gibbs density matrix
`isingTLAGibbsDensity m β g` for arbitrary chain size $N = 2m$, inverse temperature $\beta$, and
transverse field $g$. -/
theorem fieldFidelitySusceptibility_isingTLAGibbsDensity (m : ℕ) (β g : ℝ) :
    fieldFidelitySusceptibility
        (fun β₁ g₁ β₂ g₂ ↦
          uhlmannFidelity (isingTLAGibbsDensity m β₁ g₁) (isingTLAGibbsDensity m β₂ g₂))
        β g =
      isingPosGroundSusceptibility m g / (1 + Real.exp (-β * isingSymmetryGap m g)) +
        isingNegGroundSusceptibility m g / (1 + Real.exp (β * isingSymmetryGap m g)) +
        (β ^ 2 * deriv (isingSymmetryGap m) g ^ 2) /
          (16 * Real.cosh (β * isingSymmetryGap m g / 2) ^ 2) := by
  have hsame :
      fieldFidelitySusceptibility
          (fun β₁ g₁ β₂ g₂ ↦
            uhlmannFidelity (isingTLAGibbsDensity m β₁ g₁) (isingTLAGibbsDensity m β₂ g₂))
          β g =
        fieldFidelitySusceptibility
          (fun _ g₁ _ g₂ ↦ tlaFieldFidelity (isingSymmetryGap m) (isingPosGroundOverlap m)
            (isingNegGroundOverlap m) β g₁ g₂)
          β g := by
    simp only [fieldFidelitySusceptibility_def, uhlmannFidelity_isingTLAGibbsDensity_same_temp]
  have hΔ_cd : ContDiffAt ℝ 2 (fun δ ↦ isingSymmetryGap m (g + δ)) 0 :=
    ((contDiff_isingSymmetryGap m).comp (contDiff_const.add contDiff_id)).contDiffAt
  have hFpos_d2 :
      -deriv (deriv (fun δ ↦ isingPosGroundOverlap m g (g + δ))) 0 =
        isingPosGroundSusceptibility m g := by
    rw [← fieldFidelitySusceptibility_def (fun _ g₁ _ g₂ ↦ isingPosGroundOverlap m g₁ g₂) 0 g,
      fieldFidelitySusceptibility_isingPosGroundOverlap]
  have hFneg_d2 :
      -deriv (deriv (fun δ ↦ isingNegGroundOverlap m g (g + δ))) 0 =
        isingNegGroundSusceptibility m g := by
    rw [← fieldFidelitySusceptibility_def (fun _ g₁ _ g₂ ↦ isingNegGroundOverlap m g₁ g₂) 0 g,
      fieldFidelitySusceptibility_isingNegGroundOverlap]
  have hΔ_shift : deriv (fun δ ↦ isingSymmetryGap m (g + δ)) 0 = deriv (isingSymmetryGap m) g := by
    have heq : (fun δ ↦ isingSymmetryGap m (g + δ)) = fun δ ↦ isingSymmetryGap m (δ + g) := by
      ext δ; rw [add_comm]
    rw [heq, deriv_comp_add_const, zero_add]
  rw [hsame, fieldFidelitySusceptibility_tlaFieldFidelity
    (contDiff_two_isingPosGroundOverlap m g).contDiffAt
    (contDiff_two_isingNegGroundOverlap m g).contDiffAt hΔ_cd
    (isingPosGroundOverlap_self m g) (deriv_isingPosGroundOverlap_zero m g) hFpos_d2
    (isingNegGroundOverlap_self m g) (deriv_isingNegGroundOverlap_zero m g) hFneg_d2,
    hΔ_shift, tlaGapRemainderExpanded_eq_cosh]

/-- Second-order Peano Taylor expansion of the equal-temperature Ising TLA Uhlmann fidelity around
`δ = 0`, derived from `isingPosGroundOverlap_taylor_isLittleO` and
`isingNegGroundOverlap_taylor_isLittleO`:
$F_{\mathrm{TLA}}(\beta, g \mid \beta, g + \delta) =
1 - \frac{1}{2}\chi_{\mathrm{TLA}}(\beta, g)\delta^2 + o(\delta^2)$. -/
theorem uhlmannFidelity_isingTLAGibbsDensity_taylor_isLittleO (m : ℕ) (β g : ℝ) :
    (fun δ ↦ uhlmannFidelity (isingTLAGibbsDensity m β g) (isingTLAGibbsDensity m β (g + δ)) -
        (1 - (1 / 2 : ℝ) *
          fieldFidelitySusceptibility
            (fun β₁ g₁ β₂ g₂ ↦
              uhlmannFidelity (isingTLAGibbsDensity m β₁ g₁) (isingTLAGibbsDensity m β₂ g₂))
            β g * δ ^ 2)) =o[𝓝 (0 : ℝ)]
      (fun δ ↦ δ ^ 2) := by
  set Δ₀ := isingSymmetryGap m g
  let A : ℝ → ℝ := fun δ ↦ 1 / (Real.sqrt (1 + Real.exp (-β * Δ₀)) *
    Real.sqrt (1 + Real.exp (-β * isingSymmetryGap m (g + δ))))
  let B : ℝ → ℝ := fun δ ↦ 1 / (Real.sqrt (1 + Real.exp (β * Δ₀)) *
    Real.sqrt (1 + Real.exp (β * isingSymmetryGap m (g + δ))))
  have hΔ : ContDiff ℝ 2 (fun δ ↦ isingSymmetryGap m (g + δ)) :=
    (contDiff_isingSymmetryGap m).comp (contDiff_const.add contDiff_id)
  have hcd_branch (a : ℝ) : ContDiff ℝ 2
      (fun δ ↦ 1 / Real.sqrt (1 + Real.exp (a * isingSymmetryGap m (g + δ)))) :=
    contDiff_const.div
      ((contDiff_const.add ((contDiff_const.mul hΔ).exp)).sqrt fun _ ↦ by positivity)
      fun _ ↦ by positivity
  have hA : ContDiff ℝ 2 A := by
    have hA' : A = fun δ ↦ (1 / Real.sqrt (1 + Real.exp (-β * Δ₀))) *
        (1 / Real.sqrt (1 + Real.exp (-β * isingSymmetryGap m (g + δ)))) := by ext δ; ring
    rw [hA']; exact contDiff_const.mul (hcd_branch (-β))
  have hB : ContDiff ℝ 2 B := by
    have hB' : B = fun δ ↦ (1 / Real.sqrt (1 + Real.exp (β * Δ₀))) *
        (1 / Real.sqrt (1 + Real.exp (β * isingSymmetryGap m (g + δ)))) := by ext δ; ring
    rw [hB']; exact contDiff_const.mul (hcd_branch β)
  let Φ : ℝ → ℝ := fun δ ↦
    uhlmannFidelity (isingTLAGibbsDensity m β g) (isingTLAGibbsDensity m β (g + δ))
  have hΦ_eq : Φ = fun δ ↦ isingPosGroundOverlap m g (g + δ) * A δ +
      isingNegGroundOverlap m g (g + δ) * B δ := by
    ext δ
    simp only [Φ, A, B, Δ₀, uhlmannFidelity_isingTLAGibbsDensity_same_temp, tlaFieldFidelity_def]
    ring
  have h2_ne : (2 : WithTop ℕ∞) ≠ 0 := by decide
  have hA_b : A =O[𝓝 (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) :=
    (hA.continuous.tendsto 0).isBigO_one ℝ
  have hB_b : B =O[𝓝 (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) :=
    (hB.continuous.tendsto 0).isBigO_one ℝ
  have hop :=
    ((isingPosGroundOverlap_taylor_isLittleO m g).mul_isBigO hA_b).congr_right fun _ ↦ mul_one _
  have hon :=
    ((isingNegGroundOverlap_taylor_isLittleO m g).mul_isBigO hB_b).congr_right fun _ ↦ mul_one _
  have hA_sub : (fun δ ↦ A δ - A 0) =o[𝓝 (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) :=
    (Asymptotics.isLittleO_one_iff ℝ).mpr (tendsto_sub_nhds_zero_iff.mpr (hA.continuous.tendsto 0))
  have hB_sub : (fun δ ↦ B δ - B 0) =o[𝓝 (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) :=
    (Asymptotics.isLittleO_one_iff ℝ).mpr (tendsto_sub_nhds_zero_iff.mpr (hB.continuous.tendsto 0))
  have hopA := ((Asymptotics.isBigO_const_mul_self (-(1 / 2 * isingPosGroundSusceptibility m g))
    (fun δ : ℝ ↦ δ ^ 2) (𝓝 0)).mul_isLittleO hA_sub).congr_right fun _ ↦ mul_one _
  have honB := ((Asymptotics.isBigO_const_mul_self (-(1 / 2 * isingNegGroundSusceptibility m g))
    (fun δ : ℝ ↦ δ ^ 2) (𝓝 0)).mul_isLittleO hB_sub).congr_right fun _ ↦ mul_one _
  have hA0 : A 0 = 1 / (1 + Real.exp (-β * Δ₀)) := by
    have hp : 0 ≤ 1 + Real.exp (-β * Δ₀) := by positivity
    simp only [A, Δ₀, add_zero, Real.mul_self_sqrt hp]
  have hB0 : B 0 = 1 / (1 + Real.exp (β * Δ₀)) := by
    have hn : 0 ≤ 1 + Real.exp (β * Δ₀) := by positivity
    simp only [B, Δ₀, add_zero, Real.mul_self_sqrt hn]
  have hAB0 : A 0 + B 0 = 1 := by
    rw [hA0, hB0]; exact inv_one_add_exp_neg_add_inv_one_add_exp β Δ₀
  have hdAB : deriv (fun δ ↦ A δ + B δ) 0 = 0 := by
    have hc1 := ((hΔ.differentiable h2_ne 0).hasDerivAt.const_mul (-β)).exp.const_add 1
    have hc2 := ((hΔ.differentiable h2_ne 0).hasDerivAt.const_mul β).exp.const_add 1
    have hs1 := (hc1.sqrt (by positivity)).fun_inv (by positivity)
    have hs2 := (hc2.sqrt (by positivity)).fun_inv (by positivity)
    have hsum := (hs1.const_mul (1 / Real.sqrt (1 + Real.exp (-β * Δ₀)))).fun_add
      (hs2.const_mul (1 / Real.sqrt (1 + Real.exp (β * Δ₀))))
    have hfun_eq : (fun δ ↦ A δ + B δ) = fun x ↦
        1 / Real.sqrt (1 + Real.exp (-β * Δ₀)) *
          (Real.sqrt (1 + Real.exp (-β * isingSymmetryGap m (g + x))))⁻¹ +
        1 / Real.sqrt (1 + Real.exp (β * Δ₀)) *
          (Real.sqrt (1 + Real.exp (β * isingSymmetryGap m (g + x))))⁻¹ := by
      ext x; simp only [A, B, one_div]; ring
    rw [hfun_eq]
    refine (hsum.congr_deriv ?_).deriv
    simp only [add_zero]
    set u := β * Δ₀
    have hp : 0 < 1 + Real.exp (-u) := by positivity
    have hn : 0 < 1 + Real.exp u := by positivity
    have hsp4 : Real.sqrt (1 + Real.exp (-u)) ^ 4 = (1 + Real.exp (-u)) ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt hp.le]
    have hsn4 : Real.sqrt (1 + Real.exp u) ^ 4 = (1 + Real.exp u) ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt hn.le]
    have hsp_ne : Real.sqrt (1 + Real.exp (-u)) ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
    have hsn_ne : Real.sqrt (1 + Real.exp u) ≠ 0 := (Real.sqrt_pos.mpr hn).ne'
    have hexp : Real.exp (-u) = (Real.exp u)⁻¹ := Real.exp_neg u
    have hu_ne : Real.exp u ≠ 0 := (Real.exp_pos u).ne'
    have harg : -β * isingSymmetryGap m g = -u := by dsimp [u, Δ₀]; ring
    rw [harg]
    field_simp [hsp_ne, hsn_ne]
    rw [hsp4, hsn4, hexp]
    field_simp [hu_ne]
    ring
  have hd2AB : deriv (deriv (fun δ ↦ A δ + B δ)) 0 =
      -((β ^ 2 * deriv (isingSymmetryGap m) g ^ 2) /
        (16 * Real.cosh (β * Δ₀ / 2) ^ 2)) := by
    have hrem : -deriv (deriv (fun δ ↦ A δ + B δ)) 0 =
        tlaGapRemainderExpanded β Δ₀ (deriv (fun δ ↦ isingSymmetryGap m (g + δ)) 0) := by
      simpa only [tlaGapRemainderDeriv_def, A, B] using
        tlaGapRemainderDeriv_eq_expanded hΔ (by simp [Δ₀])
    have hshift : deriv (fun δ ↦ isingSymmetryGap m (g + δ)) 0 = deriv (isingSymmetryGap m) g := by
      have heq : (fun δ ↦ isingSymmetryGap m (g + δ)) = fun δ ↦ isingSymmetryGap m (δ + g) := by
        ext δ; rw [add_comm]
      rw [heq, deriv_comp_add_const, zero_add]
    rw [hshift, tlaGapRemainderExpanded_eq_cosh] at hrem
    linarith
  have hoAB : (fun δ ↦ (A δ + B δ) - taylorWithinEval (fun t ↦ A t + B t) 2 Set.univ 0 δ) =o[𝓝 0]
      (fun δ ↦ δ ^ 2) :=
    (taylor_isLittleO_univ (x₀ := (0 : ℝ)) (n := 2) (hA.add hB)).congr_right fun δ ↦ by ring
  refine ((((hop.add hon).add hopA).add honB).add hoAB).congr'
    (Filter.Eventually.of_forall fun δ ↦ ?_) (Filter.Eventually.of_forall fun _ ↦ rfl)
  dsimp only [Pi.add_apply]
  rw [TauCeti.taylorWithinEval_univ_two, hdAB, hd2AB,
    fieldFidelitySusceptibility_isingTLAGibbsDensity]
  have hΦ_δ : uhlmannFidelity (isingTLAGibbsDensity m β g) (isingTLAGibbsDensity m β (g + δ)) =
      isingPosGroundOverlap m g (g + δ) * A δ + isingNegGroundOverlap m g (g + δ) * B δ :=
    congr_fun hΦ_eq δ
  have hAB0' : (A 0 + B 0) = 1 := hAB0
  rw [hΦ_δ]
  dsimp only [Δ₀] at hA0 hB0 hAB0' ⊢
  linear_combination -(1 : ℝ) * hAB0' +
    ((1 / 2 : ℝ) * isingPosGroundSusceptibility m g * δ ^ 2) * hA0 +
    ((1 / 2 : ℝ) * isingNegGroundSusceptibility m g * δ ^ 2) * hB0

/-- Field-evenness $\chi_{\mathrm{TLA}}(\beta, -g) = \chi_{\mathrm{TLA}}(\beta, g)$ of the Ising TLA
field fidelity susceptibility. -/
theorem fieldFidelitySusceptibility_isingTLAGibbsDensity_neg (m : ℕ) (β g : ℝ) :
    fieldFidelitySusceptibility
        (fun β₁ g₁ β₂ g₂ ↦
          uhlmannFidelity (isingTLAGibbsDensity m β₁ g₁) (isingTLAGibbsDensity m β₂ g₂))
        β (-g) =
      fieldFidelitySusceptibility
        (fun β₁ g₁ β₂ g₂ ↦
          uhlmannFidelity (isingTLAGibbsDensity m β₁ g₁) (isingTLAGibbsDensity m β₂ g₂))
        β g :=
  fieldFidelitySusceptibility_neg _ β g fun g₁ g₂ ↦
    uhlmannFidelity_isingTLAGibbsDensity_same_temp_neg m β g₁ g₂

/-- Exact critical-point evaluation of the Ising TLA field fidelity susceptibility at $g = 1$ for
even chain length $N = 2m$ ($m \ge 1$). -/
theorem fieldFidelitySusceptibility_isingTLAGibbsDensity_one (m : ℕ) (hm : 0 < m) (β : ℝ) :
    fieldFidelitySusceptibility
        (fun β₁ g₁ β₂ g₂ ↦
          uhlmannFidelity (isingTLAGibbsDensity m β₁ g₁) (isingTLAGibbsDensity m β₂ g₂))
        β 1 =
      ((1 / 32 : ℝ) * (2 * (m : ℝ)) * (2 * (m : ℝ) - 1)) /
          (1 + Real.exp (-β * (2 * Real.tan (Real.pi / (4 * (2 * (m : ℝ))))))) +
        ((1 / 96 : ℝ) * ((2 * (m : ℝ)) ^ 2 - 3 * (2 * (m : ℝ)) + 2)) /
          (1 + Real.exp (β * (2 * Real.tan (Real.pi / (4 * (2 * (m : ℝ))))))) +
        (β ^ 2 * (Real.tan (Real.pi / (4 * (2 * (m : ℝ)))) + 1) ^ 2) /
          (16 * Real.cosh (β * Real.tan (Real.pi / (4 * (2 * (m : ℝ))))) ^ 2) := by
  rw [fieldFidelitySusceptibility_isingTLAGibbsDensity, isingPosGroundSusceptibility_one hm,
    isingNegGroundSusceptibility_one hm, isingSymmetryGap_one m hm, deriv_isingSymmetryGap_one m hm]
  congr 3
  ring_nf

/-- Infinite-temperature value ($\beta = 0$) of the Ising TLA field fidelity susceptibility at
general field $g$: equal to the arithmetic mean $(\chi_0^+(g) + \chi_0^-(g)) / 2$. -/
theorem fieldFidelitySusceptibility_isingTLAGibbsDensity_zero (m : ℕ) (g : ℝ) :
    fieldFidelitySusceptibility
        (fun β₁ g₁ β₂ g₂ ↦
          uhlmannFidelity (isingTLAGibbsDensity m β₁ g₁) (isingTLAGibbsDensity m β₂ g₂))
        0 g =
      (isingPosGroundSusceptibility m g + isingNegGroundSusceptibility m g) / 2 := by
  rw [fieldFidelitySusceptibility_isingTLAGibbsDensity]
  norm_num
  ring

/-- Continuity in $\beta$ of the Ising TLA field fidelity susceptibility for any $m$ and $g$. -/
@[fun_prop]
theorem continuous_fieldFidelitySusceptibility_isingTLAGibbsDensity (m : ℕ) (g : ℝ) :
    Continuous (fun β ↦ fieldFidelitySusceptibility
      (fun β₁ g₁ β₂ g₂ ↦
        uhlmannFidelity (isingTLAGibbsDensity m β₁ g₁) (isingTLAGibbsDensity m β₂ g₂))
      β g) := by
  simp_rw [fieldFidelitySusceptibility_isingTLAGibbsDensity]
  refine Continuous.add (Continuous.add ?_ ?_) ?_
  · exact continuous_const.div (continuous_const.add (by fun_prop)) fun _ ↦ by positivity
  · exact continuous_const.div (continuous_const.add (by fun_prop)) fun _ ↦ by positivity
  · refine Continuous.div (by fun_prop) ?_ fun _ ↦ ?_
    · exact continuous_const.mul ((Real.continuous_cosh.comp (by fun_prop)).pow 2)
    · exact mul_ne_zero (by norm_num) (pow_ne_zero 2 (Real.cosh_pos _).ne')

/-- High-temperature failure limit (``) for the exact-gap Ising TLA Gibbs density
matrix at $g = 1$ ($m \ge 1$, chain length $N = 2m$):
$\lim_{\beta \to 0} \chi_{\mathrm{TLA}}(\beta, 1) = \frac{1}{96}(2(2m)^2 - 3(2m) + 1)$. -/
theorem tendsto_fieldFidelitySusceptibility_isingTLAGibbsDensity_one_zero
    (m : ℕ) (hm : 0 < m) :
    Filter.Tendsto
      (fun β ↦ fieldFidelitySusceptibility
        (fun β₁ g₁ β₂ g₂ ↦
          uhlmannFidelity (isingTLAGibbsDensity m β₁ g₁) (isingTLAGibbsDensity m β₂ g₂))
        β 1)
      (nhds 0)
      (nhds ((1 / 96 : ℝ) * (2 * (2 * (m : ℝ)) ^ 2 - 3 * (2 * (m : ℝ)) + 1))) := by
  have hval :
      fieldFidelitySusceptibility
          (fun β₁ g₁ β₂ g₂ ↦
            uhlmannFidelity (isingTLAGibbsDensity m β₁ g₁) (isingTLAGibbsDensity m β₂ g₂))
          0 1 =
        (1 / 96 : ℝ) * (2 * (2 * (m : ℝ)) ^ 2 - 3 * (2 * (m : ℝ)) + 1) := by
    rw [fieldFidelitySusceptibility_isingTLAGibbsDensity_zero,
      isingPosGroundSusceptibility_one hm, isingNegGroundSusceptibility_one hm]
    ring
  rw [← hval]
  exact (continuous_fieldFidelitySusceptibility_isingTLAGibbsDensity m 1).continuousAt

end IsingTLASusceptibility

end Papers.arxiv_2105_05055
