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

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2105_05055.ThermalFidelity
public import Papers.arxiv_2105_05055.TwoLevelFidelity

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.Calculus.Taylor.Basic
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Exact and PPA Thermal and Field Fidelity Susceptibilities of the XY Chain

This module formalizes Section 5 (``, ``, ``,
``, ``) of Białończyk, Gómez-Ruiz, and del Campo,
*Uhlmann Fidelity and Fidelity Susceptibility for Integrable Spin Chains at Finite Temperature:
Exact Results*, New J. Phys. 23, 093033 (2021) (`arXiv:2105.05055v2`), covering the general
commuting Gibbs Uhlmann fidelity theorem, exact and Positive Parity Approximation (PPA) Ising field
and thermal fidelity susceptibilities, joint smoothness, second-order Taylor expansions,
field-reflection evenness, infinite-temperature vanishing, continuity in inverse temperature, and
high-temperature limits, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2105_05055.uhlmannFidelity_gibbsDensity_same_hamiltonian`: general
  operator-theoretic commuting Gibbs fidelity formula for `Matrix.gibbsDensity H β₁⁻¹` and
  `Matrix.gibbsDensity H β₂⁻¹`.
* `Papers.arxiv_2105_05055.xyIsingFieldSusceptibility`,
  `Papers.arxiv_2105_05055.xyIsingPPASusceptibility`: exact and PPA transverse-field Ising
  ($\gamma = 1$) field fidelity susceptibilities $\chi(\beta, g)$ and $\chi_F^+(\beta, g)$.
* `Papers.arxiv_2105_05055.xyThermalSusceptibility`,
  `Papers.arxiv_2105_05055.xyPPAThermalSusceptibility`,
  `Papers.arxiv_2105_05055.xyThermalSusceptibility_eq_partition`,
  `Papers.arxiv_2105_05055.xyPPAThermalSusceptibility_eq_partition`: exact and PPA thermal
  fidelity susceptibilities $\xi(\beta, \gamma, g)$ and $\xi_F^+(\beta, \gamma, g)$ and their
  partition-function representations.
* `Papers.arxiv_2105_05055.contDiff_xyFidelity_ising_perturbation`,
  `Papers.arxiv_2105_05055.contDiff_xyPPAFidelity_ising_perturbation`,
  `Papers.arxiv_2105_05055.xyFidelity_ising_taylor_isLittleO`,
  `Papers.arxiv_2105_05055.xyPPAFidelity_ising_taylor_isLittleO`: joint $C^\infty$ smoothness and
  second-order Peano Taylor expansions in field perturbations $\delta$.
* `Papers.arxiv_2105_05055.xyIsingFieldSusceptibility_neg`,
  `Papers.arxiv_2105_05055.xyIsingPPASusceptibility_neg`,
  `Papers.arxiv_2105_05055.xyIsingFieldSusceptibility_zero`,
  `Papers.arxiv_2105_05055.xyIsingPPASusceptibility_zero`,
  `Papers.arxiv_2105_05055.tendsto_xyIsingFieldSusceptibility_zero`,
  `Papers.arxiv_2105_05055.tendsto_xyIsingPPASusceptibility_zero`: evenness in $g$,
  infinite-temperature vanishing, continuity in $\beta$, and the exact high-temperature limits
  $\lim_{\beta \to 0} \chi(\beta, g) = 0$ and $\lim_{\beta \to 0} \chi_F^+(\beta, g) = 0$.

## Source correspondence

* Section 5 (``, ``, ``,
  ``, ``): `uhlmannFidelity_gibbsDensity_same_hamiltonian`,
  `xyIsingFieldSusceptibility`, `xyIsingPPASusceptibility`, `xyThermalSusceptibility`,
  `xyPPAThermalSusceptibility`, `xyThermalSusceptibility_eq_partition`,
  `xyPPAThermalSusceptibility_eq_partition`, `contDiff_xyFidelity_ising_perturbation`,
  `contDiff_xyPPAFidelity_ising_perturbation`, `xyFidelity_ising_taylor_isLittleO`,
  `xyPPAFidelity_ising_taylor_isLittleO`, `xyIsingFieldSusceptibility_neg`,
  `xyIsingPPASusceptibility_neg`, `xyIsingFieldSusceptibility_zero`,
  `xyIsingPPASusceptibility_zero`, `contDiff_xyIsingFieldSusceptibility`,
  `contDiff_xyIsingPPASusceptibility`, `continuous_xyIsingFieldSusceptibility`,
  `continuous_xyIsingPPASusceptibility`, `tendsto_xyIsingFieldSusceptibility_zero`,
  `tendsto_xyIsingPPASusceptibility_zero`.
-/

public section
noncomputable section

open Asymptotics Filter NormedSpace
open scoped ComplexOrder ContDiff Matrix MatrixOrder Topology

namespace Papers.arxiv_2105_05055

/-! ### 1. General Commuting Gibbs Uhlmann Fidelity -/

section CommutingGibbsOperator

private lemma cfc_sqrt_exp_hermitian {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    CFC.sqrt (exp A) = exp ((1 / 2 : ℝ) • A) := by
  have hhalf : ((1 / 2 : ℝ) • A).IsHermitian := hA.smul (IsSelfAdjoint.all (1 / 2 : ℝ))
  exact CFC.sqrt_unique (Matrix.exp_eq_mul_exp_half A).symm hhalf.posDef_exp.posSemidef.nonneg

/-- General operator-theoretic commuting Gibbs Uhlmann fidelity theorem: for any Hermitian
Hamiltonian $H$ on a nonempty finite index type $n$ and inverse temperatures $\beta_1, \beta_2$,
the Uhlmann fidelity between `Matrix.gibbsDensity H β₁⁻¹` and `Matrix.gibbsDensity H β₂⁻¹` equals
$\mathrm{Re}\,\mathrm{Tr}(e^{-((\beta_1 + \beta_2)/2) H}) /
\sqrt{\mathrm{Re}\,\mathrm{Tr}(e^{-\beta_1 H})\,\mathrm{Re}\,\mathrm{Tr}(e^{-\beta_2 H})}$. -/
theorem uhlmannFidelity_gibbsDensity_same_hamiltonian {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {H : Matrix n n ℂ} (hH : H.IsHermitian) (β₁ β₂ : ℝ) :
    uhlmannFidelity (Matrix.gibbsDensity H β₁⁻¹) (Matrix.gibbsDensity H β₂⁻¹) =
      RCLike.re (exp (-(((β₁ + β₂) / 2 : ℝ) • H))).trace /
        Real.sqrt (RCLike.re (exp (-(β₁ • H))).trace *
          RCLike.re (exp (-(β₂ • H))).trace) := by
  open scoped Matrix.Norms.Operator in
  let _ : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.linftyOpNormedAlgebra
  set K₁ : Matrix n n ℂ := -(β₁ • H); set K₂ : Matrix n n ℂ := -(β₂ • H)
  have hK₁ : K₁.IsHermitian := (hH.smul (IsSelfAdjoint.all β₁)).neg
  have hK₂ : K₂.IsHermitian := (hH.smul (IsSelfAdjoint.all β₂)).neg
  have hreal_smul (r : ℝ) (M : Matrix n n ℂ) : r • M = (r : ℂ) • M := by
    ext i j; simp [Complex.real_smul]
  have hg₁ : Matrix.gibbsDensity H β₁⁻¹ = ((RCLike.re (exp K₁).trace : ℝ) : ℂ)⁻¹ • exp K₁ := by
    rw [Matrix.gibbsDensity_def, inv_inv, hreal_smul, Complex.ofReal_inv]
  have hg₂ : Matrix.gibbsDensity H β₂⁻¹ = ((RCLike.re (exp K₂).trace : ℝ) : ℂ)⁻¹ • exp K₂ := by
    rw [Matrix.gibbsDensity_def, inv_inv, hreal_smul, Complex.ofReal_inv]
  rw [hg₁, hg₂, uhlmannFidelity_inv_smul hK₁.re_trace_exp_pos hK₂.re_trace_exp_pos
    hK₁.posDef_exp.posSemidef hK₂.posDef_exp.posSemidef]
  congr 1
  rw [uhlmannFidelity_def, uhlmannSandwich_def, cfc_sqrt_exp_hermitian hK₁]
  have hcomm₁ : Commute ((1 / 2 : ℝ) • K₁) K₂ := by
    dsimp only [K₁, K₂]
    exact ((((Commute.refl H).smul_left β₁).neg_left.smul_left (1 / 2 : ℝ)).smul_right
      β₂).neg_right
  have hcomm₂ : Commute (((1 / 2 : ℝ) • K₁) + K₂) ((1 / 2 : ℝ) • K₁) :=
    Commute.add_left (Commute.refl _) hcomm₁.symm
  have hprod : exp ((1 / 2 : ℝ) • K₁) * exp K₂ * exp ((1 / 2 : ℝ) • K₁) =
      exp (-((β₁ + β₂ : ℝ) • H)) := by
    rw [← Matrix.exp_add_of_commute _ _ hcomm₁, ← Matrix.exp_add_of_commute _ _ hcomm₂]
    congr 1; dsimp only [K₁, K₂]; ext i j
    simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, Complex.real_smul]
    push_cast; ring
  have hK₁₂ : (-((β₁ + β₂ : ℝ) • H)).IsHermitian :=
    (hH.smul (IsSelfAdjoint.all (β₁ + β₂))).neg
  have hhalf_eq : (1 / 2 : ℝ) • (-((β₁ + β₂ : ℝ) • H)) = -(((β₁ + β₂) / 2 : ℝ) • H) := by
    ext i j; simp only [Matrix.neg_apply, Matrix.smul_apply, Complex.real_smul]; push_cast; ring
  rw [hprod, cfc_sqrt_exp_hermitian hK₁₂, hhalf_eq]

end CommutingGibbsOperator

/-! ### 2. Exact and PPA Ising Field and Thermal Fidelity Susceptibilities -/

section IsingSusceptibility

/-- Exact transverse-field Ising ($\gamma = 1$) field fidelity susceptibility $\chi(\beta, g)$ for
even chain length $N = 2m$. -/
def xyIsingFieldSusceptibility (m : ℕ) (β g : ℝ) : ℝ :=
  fieldFidelitySusceptibility (fun β₁ g₁ β₂ g₂ ↦ xyFidelity m β₁ 1 g₁ β₂ 1 g₂) β g

/-- Definitional expansion of `xyIsingFieldSusceptibility`. -/
theorem xyIsingFieldSusceptibility_def (m : ℕ) (β g : ℝ) :
    xyIsingFieldSusceptibility m β g =
      fieldFidelitySusceptibility (fun β₁ g₁ β₂ g₂ ↦ xyFidelity m β₁ 1 g₁ β₂ 1 g₂) β g := by rfl

/-- Positive Parity Approximation (PPA) Ising ($\gamma = 1$) field fidelity susceptibility
$\chi_F^+(\beta, g)$ for even chain length $N = 2m$. -/
def xyIsingPPASusceptibility (m : ℕ) (β g : ℝ) : ℝ :=
  fieldFidelitySusceptibility (fun β₁ g₁ β₂ g₂ ↦ xyPPAFidelity m β₁ 1 g₁ β₂ 1 g₂) β g

/-- Definitional expansion of `xyIsingPPASusceptibility`. -/
theorem xyIsingPPASusceptibility_def (m : ℕ) (β g : ℝ) :
    xyIsingPPASusceptibility m β g =
      fieldFidelitySusceptibility (fun β₁ g₁ β₂ g₂ ↦ xyPPAFidelity m β₁ 1 g₁ β₂ 1 g₂) β g := by rfl

/-- Exact thermal fidelity susceptibility $\xi(\beta, \gamma, g)$ of the periodic XY chain of
length $N = 2m$. -/
def xyThermalSusceptibility (m : ℕ) (β γ g : ℝ) : ℝ :=
  thermalFidelitySusceptibility (fun β₁ g₁ β₂ g₂ ↦ xyFidelity m β₁ γ g₁ β₂ γ g₂) β g

/-- Definitional expansion of `xyThermalSusceptibility`. -/
theorem xyThermalSusceptibility_def (m : ℕ) (β γ g : ℝ) :
    xyThermalSusceptibility m β γ g =
      thermalFidelitySusceptibility (fun β₁ g₁ β₂ g₂ ↦ xyFidelity m β₁ γ g₁ β₂ γ g₂) β g := by rfl

/-- PPA thermal fidelity susceptibility $\xi_F^+(\beta, \gamma, g)$ of the periodic XY chain of
length $N = 2m$. -/
def xyPPAThermalSusceptibility (m : ℕ) (β γ g : ℝ) : ℝ :=
  thermalFidelitySusceptibility (fun β₁ g₁ β₂ g₂ ↦ xyPPAFidelity m β₁ γ g₁ β₂ γ g₂) β g

/-- Definitional expansion of `xyPPAThermalSusceptibility`. -/
theorem xyPPAThermalSusceptibility_def (m : ℕ) (β γ g : ℝ) :
    xyPPAThermalSusceptibility m β γ g =
      thermalFidelitySusceptibility (fun β₁ g₁ β₂ g₂ ↦ xyPPAFidelity m β₁ γ g₁ β₂ γ g₂) β g := by
  rfl

/-- Partition-function expression for `xyThermalSusceptibility` via commuting Gibbs fidelity. -/
theorem xyThermalSusceptibility_eq_partition (m : ℕ) (β γ g : ℝ) :
    xyThermalSusceptibility m β γ g =
      -deriv (deriv (fun δ ↦
        xyPartitionFunction m ((β + (β + δ)) / 2) γ g /
          Real.sqrt (xyPartitionFunction m β γ g * xyPartitionFunction m (β + δ) γ g))) 0 := by
  rw [xyThermalSusceptibility_def, thermalFidelitySusceptibility_def]
  simp_rw [xyFidelity_same_hamiltonian]

/-- Partition-function expression for `xyPPAThermalSusceptibility` via commuting PPA fidelity. -/
theorem xyPPAThermalSusceptibility_eq_partition (m : ℕ) (β γ g : ℝ) :
    xyPPAThermalSusceptibility m β γ g =
      -deriv (deriv (fun δ ↦
        partitionPosFermionic m ((β + (β + δ)) / 2) γ g /
          Real.sqrt (partitionPosFermionic m β γ g * partitionPosFermionic m (β + δ) γ g))) 0 := by
  rw [xyPPAThermalSusceptibility_def, thermalFidelitySusceptibility_def]
  simp_rw [xyPPAFidelity_same_hamiltonian]

private lemma contDiff_finset_prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (s : Finset ι) {f : ι → E → ℝ} {n : WithTop ℕ∞}
    (hf : ∀ i ∈ s, ContDiff ℝ n (f i)) :
    ContDiff ℝ n (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [contDiff_const]
  | @insert a s ha ih =>
      simp_rw [Finset.prod_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).mul
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma contDiff_xyModeEnergy_ising {k : ℝ} (hk : k ∈ Set.Ioo 0 Real.pi) :
    ContDiff ℝ ∞ (fun g : ℝ ↦ xyModeEnergy 1 g k) := by
  rw [funext fun g ↦ xyModeEnergy_def 1 g k]
  have hsin : 0 < Real.sin k := Real.sin_pos_of_pos_of_lt_pi hk.1 hk.2
  have hinner : ContDiff ℝ ∞ (fun g : ℝ ↦ (g - Real.cos k) ^ 2 + (1 * Real.sin k) ^ 2) := by
    fun_prop
  exact hinner.sqrt fun g ↦
    (by nlinarith [sq_nonneg (g - Real.cos k), sq_pos_of_pos hsin] :
      0 < (g - Real.cos k) ^ 2 + (1 * Real.sin k) ^ 2).ne'

private lemma contDiff_sqrt_xyModeU_sq_add_xyModeV_sq_ising {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℝ} (hk : k ∈ Set.Ioo 0 Real.pi)
    {β₁ g₁ β₂ g₂ : E → ℝ} (hβ₁ : ContDiff ℝ ∞ β₁) (hg₁ : ContDiff ℝ ∞ g₁)
    (hβ₂ : ContDiff ℝ ∞ β₂) (hg₂ : ContDiff ℝ ∞ g₂) :
    ContDiff ℝ ∞ (fun x ↦
      Real.sqrt (xyModeU (β₁ x) 1 (g₁ x) (β₂ x) 1 (g₂ x) k ^ 2 +
        xyModeV (β₁ x) 1 (g₁ x) (β₂ x) 1 (g₂ x) k ^ 2)) := by
  have he₁ : ContDiff ℝ ∞ (fun x ↦ xyModeEnergy 1 (g₁ x) k) :=
    (contDiff_xyModeEnergy_ising hk).comp hg₁
  have he₂ : ContDiff ℝ ∞ (fun x ↦ xyModeEnergy 1 (g₂ x) k) :=
    (contDiff_xyModeEnergy_ising hk).comp hg₂
  have hne₁ (x : E) : xyModeEnergy 1 (g₁ x) k ≠ 0 :=
    (xyModeEnergy_pos_of_mem_Ioo one_ne_zero hk (g₁ x)).ne'
  have hne₂ (x : E) : xyModeEnergy 1 (g₂ x) k ≠ 0 :=
    (xyModeEnergy_pos_of_mem_Ioo one_ne_zero hk (g₂ x)).ne'
  have hsq_eq : (fun x ↦ xyModeU (β₁ x) 1 (g₁ x) (β₂ x) 1 (g₂ x) k ^ 2 +
        xyModeV (β₁ x) 1 (g₁ x) (β₂ x) 1 (g₂ x) k ^ 2) =
      fun x ↦
        2 * Real.cosh (2 * β₁ x * xyModeEnergy 1 (g₁ x) k) *
            Real.cosh (2 * β₂ x * xyModeEnergy 1 (g₂ x) k) +
          2 * Real.sinh (2 * β₁ x * xyModeEnergy 1 (g₁ x) k) *
            Real.sinh (2 * β₂ x * xyModeEnergy 1 (g₂ x) k) *
            (((g₁ x - Real.cos k) * (g₂ x - Real.cos k) + 1 * 1 * Real.sin k ^ 2) /
              (xyModeEnergy 1 (g₁ x) k * xyModeEnergy 1 (g₂ x) k)) + 2 :=
    funext fun x ↦ xyModeU_sq_add_xyModeV_sq_of_ne_zero (β₁ x) (β₂ x) (hne₁ x) (hne₂ x)
  have hsq : ContDiff ℝ ∞ (fun x ↦ xyModeU (β₁ x) 1 (g₁ x) (β₂ x) 1 (g₂ x) k ^ 2 +
      xyModeV (β₁ x) 1 (g₁ x) (β₂ x) 1 (g₂ x) k ^ 2) := by
    rw [hsq_eq]
    have hc₁ : ContDiff ℝ ∞ (fun x ↦ Real.cosh (2 * β₁ x * xyModeEnergy 1 (g₁ x) k)) :=
      ((contDiff_const.mul hβ₁).mul he₁).cosh
    have hc₂ : ContDiff ℝ ∞ (fun x ↦ Real.cosh (2 * β₂ x * xyModeEnergy 1 (g₂ x) k)) :=
      ((contDiff_const.mul hβ₂).mul he₂).cosh
    have hs₁ : ContDiff ℝ ∞ (fun x ↦ Real.sinh (2 * β₁ x * xyModeEnergy 1 (g₁ x) k)) :=
      ((contDiff_const.mul hβ₁).mul he₁).sinh
    have hs₂ : ContDiff ℝ ∞ (fun x ↦ Real.sinh (2 * β₂ x * xyModeEnergy 1 (g₂ x) k)) :=
      ((contDiff_const.mul hβ₂).mul he₂).sinh
    have hnum : ContDiff ℝ ∞
        (fun x ↦ (g₁ x - Real.cos k) * (g₂ x - Real.cos k) + 1 * 1 * Real.sin k ^ 2) :=
      ((hg₁.sub contDiff_const).mul (hg₂.sub contDiff_const)).add contDiff_const
    have hquot : ContDiff ℝ ∞
        (fun x ↦ ((g₁ x - Real.cos k) * (g₂ x - Real.cos k) + 1 * 1 * Real.sin k ^ 2) /
          (xyModeEnergy 1 (g₁ x) k * xyModeEnergy 1 (g₂ x) k)) :=
      hnum.div (he₁.mul he₂) fun x ↦ mul_ne_zero (hne₁ x) (hne₂ x)
    exact (((contDiff_const.mul hc₁).mul hc₂).add
      (((contDiff_const.mul hs₁).mul hs₂).mul hquot)).add contDiff_const
  exact hsq.sqrt fun x ↦
    (by linarith [four_le_xyModeU_sq_add_xyModeV_sq (β₁ x) 1 (g₁ x) (β₂ x) 1 (g₂ x) k] :
      0 < xyModeU (β₁ x) 1 (g₁ x) (β₂ x) 1 (g₂ x) k ^ 2 +
        xyModeV (β₁ x) 1 (g₁ x) (β₂ x) 1 (g₂ x) k ^ 2).ne'

private lemma contDiff_partitionPosFermionic_ising {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (m : ℕ) {β g : E → ℝ}
    (hβ : ContDiff ℝ ∞ β) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun x ↦ partitionPosFermionic m (β x) 1 (g x)) := by
  have heq : (fun x ↦ partitionPosFermionic m (β x) 1 (g x)) =
      fun x ↦ (∏ j : Fin m, 2 * Real.cosh (β x * xyModeEnergy 1 (g x) (posMomentum m j))) *
        (∏ j : Fin m, 2 * Real.cosh (β x * xyModeEnergy 1 (g x) (posMomentum m j))) := by
    ext x
    rw [partitionPosFermionic_def, Fintype.prod_sum_type]
    simp only [fullPosMomentum_apply_inl, fullPosMomentum_apply_inr, xyModeEnergy_neg]
  rw [heq]
  have hfac : ContDiff ℝ ∞
      (fun x ↦ ∏ j : Fin m, 2 * Real.cosh (β x * xyModeEnergy 1 (g x) (posMomentum m j))) :=
    contDiff_finset_prod Finset.univ fun j _ ↦
      contDiff_const.mul
        ((hβ.mul ((contDiff_xyModeEnergy_ising (posMomentum_mem_Ioo m j)).comp hg)).cosh)
  exact hfac.mul hfac

private lemma contDiff_xyPartitionFunction_ising {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (m : ℕ) {β g : E → ℝ}
    (hβ : ContDiff ℝ ∞ β) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun x ↦ xyPartitionFunction m (β x) 1 (g x)) := by
  have hpf : ContDiff ℝ ∞ (fun x ↦ partitionPosFermionic m (β x) 1 (g x)) :=
    contDiff_partitionPosFermionic_ising m hβ hg
  have hpb : ContDiff ℝ ∞ (fun x ↦ partitionPosBoundary m (β x) 1 (g x)) := by
    have heq : (fun x ↦ partitionPosBoundary m (β x) 1 (g x)) =
        fun x ↦ (∏ j : Fin m, 2 * Real.sinh (β x * xyModeEnergy 1 (g x) (posMomentum m j))) *
          (∏ j : Fin m, 2 * Real.sinh (β x * xyModeEnergy 1 (g x) (posMomentum m j))) := by
      ext x
      rw [partitionPosBoundary_def, Fintype.prod_sum_type]
      simp only [fullPosMomentum_apply_inl, fullPosMomentum_apply_inr, xyModeEnergy_neg]
    rw [heq]
    have hfac : ContDiff ℝ ∞
        (fun x ↦ ∏ j : Fin m, 2 * Real.sinh (β x * xyModeEnergy 1 (g x) (posMomentum m j))) :=
      contDiff_finset_prod Finset.univ fun j _ ↦
        contDiff_const.mul
          ((hβ.mul ((contDiff_xyModeEnergy_ising (posMomentum_mem_Ioo m j)).comp hg)).sinh)
    exact hfac.mul hfac
  have hnf : ContDiff ℝ ∞ (fun x ↦ partitionNegFermionic m (β x) 1 (g x)) := by
    have heq : (fun x ↦ partitionNegFermionic m (β x) 1 (g x)) =
        fun x ↦ ((∏ j : Fin (m - 1),
            2 * Real.cosh (β x * xyModeEnergy 1 (g x) (negMomentum m j))) *
          (∏ j : Fin (m - 1),
            2 * Real.cosh (β x * xyModeEnergy 1 (g x) (negMomentum m j)))) *
          ((2 * Real.cosh (β x * (g x - 1))) * (2 * Real.cosh (β x * (g x + 1)))) := by
      ext x
      rw [partitionNegFermionic_def, Fintype.prod_sum_type, Fintype.prod_sum_type,
        Fintype.prod_bool]
      simp only [fullNegModeEnergy_apply_inl_inl, fullNegModeEnergy_apply_inl_inr,
        fullNegModeEnergy_apply_inr_false, fullNegModeEnergy_apply_inr_true,
        xyBoundaryEnergyZero_def, xyBoundaryEnergyPi_def]
      ring
    rw [heq]
    have hfac : ContDiff ℝ ∞ (fun x ↦ ∏ j : Fin (m - 1),
        2 * Real.cosh (β x * xyModeEnergy 1 (g x) (negMomentum m j))) :=
      contDiff_finset_prod Finset.univ fun j _ ↦
        contDiff_const.mul
          ((hβ.mul ((contDiff_xyModeEnergy_ising (negMomentum_mem_Ioo m j)).comp hg)).cosh)
    have hb : ContDiff ℝ ∞
        (fun x ↦ (2 * Real.cosh (β x * (g x - 1))) * (2 * Real.cosh (β x * (g x + 1)))) :=
      (contDiff_const.mul ((hβ.mul (hg.sub contDiff_const)).cosh)).mul
        (contDiff_const.mul ((hβ.mul (hg.add contDiff_const)).cosh))
    exact (hfac.mul hfac).mul hb
  have hnb : ContDiff ℝ ∞ (fun x ↦ partitionNegBoundary m (β x) 1 (g x)) := by
    have heq : (fun x ↦ partitionNegBoundary m (β x) 1 (g x)) =
        fun x ↦ ((∏ j : Fin (m - 1),
            2 * Real.sinh (β x * xyModeEnergy 1 (g x) (negMomentum m j))) *
          (∏ j : Fin (m - 1),
            2 * Real.sinh (β x * xyModeEnergy 1 (g x) (negMomentum m j)))) *
          ((2 * Real.sinh (β x * (g x - 1))) * (2 * Real.sinh (β x * (g x + 1)))) := by
      ext x
      rw [partitionNegBoundary_def, Fintype.prod_sum_type, Fintype.prod_sum_type,
        Fintype.prod_bool]
      simp only [fullNegModeEnergy_apply_inl_inl, fullNegModeEnergy_apply_inl_inr,
        fullNegModeEnergy_apply_inr_false, fullNegModeEnergy_apply_inr_true,
        xyBoundaryEnergyZero_def, xyBoundaryEnergyPi_def]
      ring
    rw [heq]
    have hfac : ContDiff ℝ ∞ (fun x ↦ ∏ j : Fin (m - 1),
        2 * Real.sinh (β x * xyModeEnergy 1 (g x) (negMomentum m j))) :=
      contDiff_finset_prod Finset.univ fun j _ ↦
        contDiff_const.mul
          ((hβ.mul ((contDiff_xyModeEnergy_ising (negMomentum_mem_Ioo m j)).comp hg)).sinh)
    have hb : ContDiff ℝ ∞
        (fun x ↦ (2 * Real.sinh (β x * (g x - 1))) * (2 * Real.sinh (β x * (g x + 1)))) :=
      (contDiff_const.mul ((hβ.mul (hg.sub contDiff_const)).sinh)).mul
        (contDiff_const.mul ((hβ.mul (hg.add contDiff_const)).sinh))
    exact (hfac.mul hfac).mul hb
  have hz_eq : (fun x ↦ xyPartitionFunction m (β x) 1 (g x)) =
      fun x ↦ (partitionPosFermionic m (β x) 1 (g x) + partitionPosBoundary m (β x) 1 (g x) +
        partitionNegFermionic m (β x) 1 (g x) - partitionNegBoundary m (β x) 1 (g x)) / 2 :=
    funext fun x ↦ xyPartitionFunction_def m (β x) 1 (g x)
  rw [hz_eq]
  exact (((hpf.add hpb).add hnf).sub hnb).div_const 2

private lemma contDiff_xyFidelity_ising_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ℕ) {β₁ g₁ β₂ g₂ : E → ℝ} (hβ₁ : ContDiff ℝ ∞ β₁) (hg₁ : ContDiff ℝ ∞ g₁)
    (hβ₂ : ContDiff ℝ ∞ β₂) (hg₂ : ContDiff ℝ ∞ g₂) :
    ContDiff ℝ ∞ (fun x ↦ xyFidelity m (β₁ x) 1 (g₁ x) (β₂ x) 1 (g₂ x)) := by
  have hpos : ContDiff ℝ ∞ (fun x ↦ xyFidelityPosUnnorm m (β₁ x) 1 (g₁ x) (β₂ x) 1 (g₂ x)) := by
    have hp1 : ContDiff ℝ ∞ (fun x ↦ ∏ j : Fin m,
        (Real.sqrt (xyModeU (β₁ x) 1 (g₁ x) (β₂ x) 1 (g₂ x) (posMomentum m j) ^ 2 +
          xyModeV (β₁ x) 1 (g₁ x) (β₂ x) 1 (g₂ x) (posMomentum m j) ^ 2) + 2)) :=
      contDiff_finset_prod Finset.univ fun j _ ↦
        (contDiff_sqrt_xyModeU_sq_add_xyModeV_sq_ising (posMomentum_mem_Ioo m j)
          hβ₁ hg₁ hβ₂ hg₂).add contDiff_const
    have hp2 : ContDiff ℝ ∞ (fun x ↦ ∏ j : Fin m,
        (Real.sqrt (xyModeU (β₁ x) 1 (g₁ x) (β₂ x) 1 (g₂ x) (posMomentum m j) ^ 2 +
          xyModeV (β₁ x) 1 (g₁ x) (β₂ x) 1 (g₂ x) (posMomentum m j) ^ 2) - 2)) :=
      contDiff_finset_prod Finset.univ fun j _ ↦
        (contDiff_sqrt_xyModeU_sq_add_xyModeV_sq_ising (posMomentum_mem_Ioo m j)
          hβ₁ hg₁ hβ₂ hg₂).sub contDiff_const
    have heq : (fun x ↦ xyFidelityPosUnnorm m (β₁ x) 1 (g₁ x) (β₂ x) 1 (g₂ x)) =
        fun x ↦ (1 / 2 : ℝ) *
          ((∏ j : Fin m,
              (Real.sqrt (xyModeU (β₁ x) 1 (g₁ x) (β₂ x) 1 (g₂ x) (posMomentum m j) ^ 2 +
                xyModeV (β₁ x) 1 (g₁ x) (β₂ x) 1 (g₂ x) (posMomentum m j) ^ 2) + 2)) +
            (∏ j : Fin m,
              (Real.sqrt (xyModeU (β₁ x) 1 (g₁ x) (β₂ x) 1 (g₂ x) (posMomentum m j) ^ 2 +
                xyModeV (β₁ x) 1 (g₁ x) (β₂ x) 1 (g₂ x) (posMomentum m j) ^ 2) - 2))) :=
      funext fun x ↦ xyFidelityPosUnnorm_def m (β₁ x) 1 (g₁ x) (β₂ x) 1 (g₂ x)
    rw [heq]
    exact contDiff_const.mul (hp1.add hp2)
  have hneg : ContDiff ℝ ∞ (fun x ↦ xyFidelityNegUnnorm m (β₁ x) 1 (g₁ x) (β₂ x) 1 (g₂ x)) := by
    have hn1 : ContDiff ℝ ∞ (fun x ↦ ∏ j : Fin (m - 1),
        (Real.sqrt (xyModeU (β₁ x) 1 (g₁ x) (β₂ x) 1 (g₂ x) (negMomentum m j) ^ 2 +
          xyModeV (β₁ x) 1 (g₁ x) (β₂ x) 1 (g₂ x) (negMomentum m j) ^ 2) + 2)) :=
      contDiff_finset_prod Finset.univ fun j _ ↦
        (contDiff_sqrt_xyModeU_sq_add_xyModeV_sq_ising (negMomentum_mem_Ioo m j)
          hβ₁ hg₁ hβ₂ hg₂).add contDiff_const
    have hn2 : ContDiff ℝ ∞ (fun x ↦ ∏ j : Fin (m - 1),
        (Real.sqrt (xyModeU (β₁ x) 1 (g₁ x) (β₂ x) 1 (g₂ x) (negMomentum m j) ^ 2 +
          xyModeV (β₁ x) 1 (g₁ x) (β₂ x) 1 (g₂ x) (negMomentum m j) ^ 2) - 2)) :=
      contDiff_finset_prod Finset.univ fun j _ ↦
        (contDiff_sqrt_xyModeU_sq_add_xyModeV_sq_ising (negMomentum_mem_Ioo m j)
          hβ₁ hg₁ hβ₂ hg₂).sub contDiff_const
    have ha0 : ContDiff ℝ ∞ (fun x ↦
        (β₁ x * xyBoundaryEnergyZero (g₁ x) + β₂ x * xyBoundaryEnergyZero (g₂ x)) / 2) := by
      simp_rw [xyBoundaryEnergyZero_def]
      exact ((hβ₁.mul (hg₁.sub contDiff_const)).add
        (hβ₂.mul (hg₂.sub contDiff_const))).div_const 2
    have hapi : ContDiff ℝ ∞ (fun x ↦
        (β₁ x * xyBoundaryEnergyPi (g₁ x) + β₂ x * xyBoundaryEnergyPi (g₂ x)) / 2) := by
      simp_rw [xyBoundaryEnergyPi_def]
      exact ((hβ₁.mul (hg₁.add contDiff_const)).add
        (hβ₂.mul (hg₂.add contDiff_const))).div_const 2
    have heq : (fun x ↦ xyFidelityNegUnnorm m (β₁ x) 1 (g₁ x) (β₂ x) 1 (g₂ x)) =
        fun x ↦ (1 / 2 : ℝ) *
          (4 * Real.cosh ((β₁ x * xyBoundaryEnergyZero (g₁ x) +
                β₂ x * xyBoundaryEnergyZero (g₂ x)) / 2) *
              Real.cosh ((β₁ x * xyBoundaryEnergyPi (g₁ x) +
                β₂ x * xyBoundaryEnergyPi (g₂ x)) / 2) *
              (∏ j : Fin (m - 1),
                (Real.sqrt (xyModeU (β₁ x) 1 (g₁ x) (β₂ x) 1 (g₂ x) (negMomentum m j) ^ 2 +
                  xyModeV (β₁ x) 1 (g₁ x) (β₂ x) 1 (g₂ x) (negMomentum m j) ^ 2) + 2)) -
            4 * Real.sinh ((β₁ x * xyBoundaryEnergyZero (g₁ x) +
                β₂ x * xyBoundaryEnergyZero (g₂ x)) / 2) *
              Real.sinh ((β₁ x * xyBoundaryEnergyPi (g₁ x) +
                β₂ x * xyBoundaryEnergyPi (g₂ x)) / 2) *
              (∏ j : Fin (m - 1),
                (Real.sqrt (xyModeU (β₁ x) 1 (g₁ x) (β₂ x) 1 (g₂ x) (negMomentum m j) ^ 2 +
                  xyModeV (β₁ x) 1 (g₁ x) (β₂ x) 1 (g₂ x) (negMomentum m j) ^ 2) - 2))) :=
      funext fun x ↦ xyFidelityNegUnnorm_def m (β₁ x) 1 (g₁ x) (β₂ x) 1 (g₂ x)
    rw [heq]
    exact contDiff_const.mul
      ((((contDiff_const.mul ha0.cosh).mul hapi.cosh).mul hn1).sub
        (((contDiff_const.mul ha0.sinh).mul hapi.sinh).mul hn2))
  have hz₁ := contDiff_xyPartitionFunction_ising m hβ₁ hg₁
  have hz₂ := contDiff_xyPartitionFunction_ising m hβ₂ hg₂
  have hden : ContDiff ℝ ∞
      (fun x ↦ Real.sqrt (xyPartitionFunction m (β₁ x) 1 (g₁ x) *
        xyPartitionFunction m (β₂ x) 1 (g₂ x))) :=
    (hz₁.mul hz₂).sqrt fun x ↦ mul_ne_zero
      (xyPartitionFunction_pos m (β₁ x) 1 (g₁ x)).ne'
      (xyPartitionFunction_pos m (β₂ x) 1 (g₂ x)).ne'
  have heq : (fun x ↦ xyFidelity m (β₁ x) 1 (g₁ x) (β₂ x) 1 (g₂ x)) =
      fun x ↦ (xyFidelityPosUnnorm m (β₁ x) 1 (g₁ x) (β₂ x) 1 (g₂ x) +
          xyFidelityNegUnnorm m (β₁ x) 1 (g₁ x) (β₂ x) 1 (g₂ x)) /
        Real.sqrt (xyPartitionFunction m (β₁ x) 1 (g₁ x) *
          xyPartitionFunction m (β₂ x) 1 (g₂ x)) :=
    funext fun x ↦ xyFidelity_def m (β₁ x) 1 (g₁ x) (β₂ x) 1 (g₂ x)
  rw [heq]
  exact (hpos.add hneg).div hden fun x ↦
    (Real.sqrt_pos.mpr (mul_pos (xyPartitionFunction_pos m (β₁ x) 1 (g₁ x))
      (xyPartitionFunction_pos m (β₂ x) 1 (g₂ x)))).ne'

private lemma contDiff_xyPPAFidelity_ising_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ℕ) {β₁ g₁ β₂ g₂ : E → ℝ} (hβ₁ : ContDiff ℝ ∞ β₁) (hg₁ : ContDiff ℝ ∞ g₁)
    (hβ₂ : ContDiff ℝ ∞ β₂) (hg₂ : ContDiff ℝ ∞ g₂) :
    ContDiff ℝ ∞ (fun x ↦ xyPPAFidelity m (β₁ x) 1 (g₁ x) (β₂ x) 1 (g₂ x)) := by
  have hnum : ContDiff ℝ ∞ (fun x ↦ ∏ j : Fin m,
      (Real.sqrt (xyModeU (β₁ x) 1 (g₁ x) (β₂ x) 1 (g₂ x) (posMomentum m j) ^ 2 +
        xyModeV (β₁ x) 1 (g₁ x) (β₂ x) 1 (g₂ x) (posMomentum m j) ^ 2) + 2)) :=
    contDiff_finset_prod Finset.univ fun j _ ↦
      (contDiff_sqrt_xyModeU_sq_add_xyModeV_sq_ising (posMomentum_mem_Ioo m j)
        hβ₁ hg₁ hβ₂ hg₂).add contDiff_const
  have hz₁ := contDiff_partitionPosFermionic_ising m hβ₁ hg₁
  have hz₂ := contDiff_partitionPosFermionic_ising m hβ₂ hg₂
  have hden : ContDiff ℝ ∞
      (fun x ↦ Real.sqrt (partitionPosFermionic m (β₁ x) 1 (g₁ x) *
        partitionPosFermionic m (β₂ x) 1 (g₂ x))) :=
    (hz₁.mul hz₂).sqrt fun x ↦ mul_ne_zero
      (partitionPosFermionic_pos m (β₁ x) 1 (g₁ x)).ne'
      (partitionPosFermionic_pos m (β₂ x) 1 (g₂ x)).ne'
  have heq : (fun x ↦ xyPPAFidelity m (β₁ x) 1 (g₁ x) (β₂ x) 1 (g₂ x)) =
      fun x ↦ (∏ j : Fin m,
          (Real.sqrt (xyModeU (β₁ x) 1 (g₁ x) (β₂ x) 1 (g₂ x) (posMomentum m j) ^ 2 +
            xyModeV (β₁ x) 1 (g₁ x) (β₂ x) 1 (g₂ x) (posMomentum m j) ^ 2) + 2)) /
        Real.sqrt (partitionPosFermionic m (β₁ x) 1 (g₁ x) *
          partitionPosFermionic m (β₂ x) 1 (g₂ x)) :=
    funext fun x ↦ xyPPAFidelity_def m (β₁ x) 1 (g₁ x) (β₂ x) 1 (g₂ x)
  rw [heq]
  exact hnum.div hden fun x ↦
    (Real.sqrt_pos.mpr (mul_pos (partitionPosFermionic_pos m (β₁ x) 1 (g₁ x))
      (partitionPosFermionic_pos m (β₂ x) 1 (g₂ x)))).ne'

/-- Joint $C^\infty$ smoothness of the perturbed exact Ising thermal fidelity
$(\beta, \delta) \mapsto F(\beta, 1, g \mid \beta, 1, g + \delta)$ on $\mathbb{R} \times
\mathbb{R}$. -/
theorem contDiff_xyFidelity_ising_perturbation (m : ℕ) (g : ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ xyFidelity m p.1 1 g p.1 1 (g + p.2)) :=
  contDiff_xyFidelity_ising_comp m contDiff_fst contDiff_const contDiff_fst
    (contDiff_const.add contDiff_snd)

/-- Joint $C^\infty$ smoothness of the perturbed PPA Ising thermal fidelity
$(\beta, \delta) \mapsto F_F^+(\beta, 1, g \mid \beta, 1, g + \delta)$ on $\mathbb{R} \times
\mathbb{R}$. -/
theorem contDiff_xyPPAFidelity_ising_perturbation (m : ℕ) (g : ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ xyPPAFidelity m p.1 1 g p.1 1 (g + p.2)) :=
  contDiff_xyPPAFidelity_ising_comp m contDiff_fst contDiff_const contDiff_fst
    (contDiff_const.add contDiff_snd)

private lemma deriv_shift_zero_of_symm_diag {G : ℝ × ℝ → ℝ} (hG : ContDiff ℝ 1 G)
    (hsym : ∀ x y, G (x, y) = G (y, x)) (hdiag : ∀ x, G (x, x) = 1) (g : ℝ) :
    deriv (fun δ ↦ G (g, g + δ)) 0 = 0 := by
  have hd : HasFDerivAt G (fderiv ℝ G (g, g)) (g, g) :=
    (hG.differentiable one_ne_zero (g, g)).hasFDerivAt
  set L : ℝ × ℝ →L[ℝ] ℝ := fderiv ℝ G (g, g)
  have h1 : HasDerivAt (fun t ↦ G (t, g)) (L (1, 0)) g := by
    have hγ : HasDerivAt (fun t : ℝ ↦ (t, g)) (1, 0) g := by
      simpa using ((hasFDerivAt_id (𝕜 := ℝ) g).prodMk (hasFDerivAt_const (𝕜 := ℝ) g g)).hasDerivAt
    exact hd.comp_hasDerivAt_of_eq g hγ rfl
  have h2 : HasDerivAt (fun t ↦ G (g, t)) (L (0, 1)) g := by
    have hγ : HasDerivAt (fun t : ℝ ↦ (g, t)) (0, 1) g := by
      simpa using ((hasFDerivAt_const (𝕜 := ℝ) g g).prodMk (hasFDerivAt_id (𝕜 := ℝ) g)).hasDerivAt
    exact hd.comp_hasDerivAt_of_eq g hγ rfl
  have heq12 : L (1, 0) = L (0, 1) := by
    have hfun : (fun t ↦ G (t, g)) = fun t ↦ G (g, t) := funext fun t ↦ hsym t g
    rw [← h1.deriv, hfun, h2.deriv]
  have hdiag_deriv : HasDerivAt (fun t ↦ G (t, t)) (L (1, 1)) g := by
    have hγ : HasDerivAt (fun t : ℝ ↦ (t, t)) (1, 1) g := by
      simpa using ((hasFDerivAt_id (𝕜 := ℝ) g).prodMk (hasFDerivAt_id (𝕜 := ℝ) g)).hasDerivAt
    exact hd.comp_hasDerivAt_of_eq g hγ rfl
  have hsum : L (1, 1) = 0 := by
    have hfun : (fun t ↦ G (t, t)) = fun _ ↦ (1 : ℝ) := funext hdiag
    rw [← hdiag_deriv.deriv, hfun, deriv_const]
  have hL01 : L (0, 1) = 0 := by
    have hadd : L (1, 1) = L (1, 0) + L (0, 1) := by
      rw [show ((1 : ℝ), (1 : ℝ)) = (1, 0) + (0, 1) by ext <;> simp, map_add]
    linarith
  have h2' : HasDerivAt (fun t ↦ G (g, t)) (L (0, 1)) (g + 0) := by
    simpa only [add_zero] using h2
  have hshift : HasDerivAt (fun δ ↦ G (g, g + δ)) (L (0, 1) * (0 + 1)) 0 :=
    h2'.comp 0 ((hasDerivAt_const (0 : ℝ) g).add (hasDerivAt_id (0 : ℝ)))
  rw [hshift.deriv, hL01, zero_mul]

private lemma fieldFidelity_taylor_isLittleO (F : ℝ → ℝ → ℝ → ℝ → ℝ) {β g : ℝ}
    (hG : ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ F β q.1 β q.2))
    (hsym : ∀ g₁ g₂, F β g₁ β g₂ = F β g₂ β g₁)
    (hself : ∀ x, F β x β x = 1) :
    (fun δ ↦ F β g β (g + δ) - (1 - (fieldFidelitySusceptibility F β g / 2) * δ ^ 2)) =o[nhds 0]
      (fun δ ↦ δ ^ 2) := by
  let φ : ℝ → ℝ := fun δ ↦ F β g β (g + δ)
  have hφ : ContDiff ℝ 2 φ :=
    hG.comp (contDiff_const.prodMk (contDiff_const.add contDiff_id))
  have hφ0 : φ 0 = 1 := by simp [φ, hself]
  have hφ'0 : deriv φ 0 = 0 :=
    deriv_shift_zero_of_symm_diag (hG.of_le (by norm_num)) hsym hself g
  have ho := taylor_isLittleO_univ (x₀ := (0 : ℝ)) (n := 2) hφ
  refine ho.congr' (Filter.Eventually.of_forall fun δ ↦ ?_)
    (Filter.Eventually.of_forall fun δ ↦ by ring)
  dsimp only []
  rw [TauCeti.taylorWithinEval_univ_two, hφ0, hφ'0, fieldFidelitySusceptibility_def]
  dsimp only [φ]
  ring

/-- Second-order Taylor expansion of the exact Ising thermal fidelity in a field perturbation:
$F(\beta, 1, g \mid \beta, 1, g + \delta) = 1 - \frac{1}{2}\chi(\beta, g)\delta^2 + o(\delta^2)$. -/
theorem xyFidelity_ising_taylor_isLittleO (m : ℕ) (β g : ℝ) :
    (fun δ ↦ xyFidelity m β 1 g β 1 (g + δ) -
        (1 - (xyIsingFieldSusceptibility m β g / 2) * δ ^ 2)) =o[nhds 0]
      (fun δ ↦ δ ^ 2) := by
  rw [xyIsingFieldSusceptibility_def]
  refine fieldFidelity_taylor_isLittleO (fun β₁ g₁ β₂ g₂ ↦ xyFidelity m β₁ 1 g₁ β₂ 1 g₂) ?_
    (fun g₁ g₂ ↦ xyFidelity_symm m β 1 g₂ β 1 g₁) (fun x ↦ xyFidelity_self m β 1 x)
  exact (contDiff_xyFidelity_ising_comp m contDiff_const contDiff_fst
    contDiff_const contDiff_snd).of_le (by simp)

/-- Second-order Taylor expansion of the PPA Ising thermal fidelity in a field perturbation:
$F_F^+(\beta, 1, g \mid \beta, 1, g + \delta) =
1 - \frac{1}{2}\chi_F^+(\beta, g)\delta^2 + o(\delta^2)$. -/
theorem xyPPAFidelity_ising_taylor_isLittleO (m : ℕ) (β g : ℝ) :
    (fun δ ↦ xyPPAFidelity m β 1 g β 1 (g + δ) -
        (1 - (xyIsingPPASusceptibility m β g / 2) * δ ^ 2)) =o[nhds 0]
      (fun δ ↦ δ ^ 2) := by
  rw [xyIsingPPASusceptibility_def]
  refine fieldFidelity_taylor_isLittleO (fun β₁ g₁ β₂ g₂ ↦ xyPPAFidelity m β₁ 1 g₁ β₂ 1 g₂) ?_
    (fun g₁ g₂ ↦ xyPPAFidelity_symm m β 1 g₂ β 1 g₁) (fun x ↦ xyPPAFidelity_self m β 1 x)
  exact (contDiff_xyPPAFidelity_ising_comp m contDiff_const contDiff_fst
    contDiff_const contDiff_snd).of_le (by simp)

/-- Evenness of the exact Ising field fidelity susceptibility in the transverse field:
$\chi(\beta, -g) = \chi(\beta, g)$. -/
theorem xyIsingFieldSusceptibility_neg (m : ℕ) (β g : ℝ) :
    xyIsingFieldSusceptibility m β (-g) = xyIsingFieldSusceptibility m β g :=
  fieldFidelitySusceptibility_neg _ β g fun g₁ g₂ ↦ xyFidelity_neg_field m β 1 g₁ β 1 g₂

/-- Evenness of the PPA Ising field fidelity susceptibility in the transverse field:
$\chi_F^+(\beta, -g) = \chi_F^+(\beta, g)$. -/
theorem xyIsingPPASusceptibility_neg (m : ℕ) (β g : ℝ) :
    xyIsingPPASusceptibility m β (-g) = xyIsingPPASusceptibility m β g :=
  fieldFidelitySusceptibility_neg _ β g fun g₁ g₂ ↦ xyPPAFidelity_neg_field m β 1 g₁ β 1 g₂

/-- Infinite-temperature vanishing of the exact Ising field fidelity susceptibility:
$\chi(0, g) = 0$. -/
@[simp]
theorem xyIsingFieldSusceptibility_zero (m : ℕ) (g : ℝ) :
    xyIsingFieldSusceptibility m 0 g = 0 :=
  fieldFidelitySusceptibility_eq_zero_of_forall_eq_one _ 0 g
    fun δ ↦ xyFidelity_zero_temp_inv m 1 g 1 (g + δ)

/-- Infinite-temperature vanishing of the PPA Ising field fidelity susceptibility:
$\chi_F^+(0, g) = 0$. -/
@[simp]
theorem xyIsingPPASusceptibility_zero (m : ℕ) (g : ℝ) :
    xyIsingPPASusceptibility m 0 g = 0 :=
  fieldFidelitySusceptibility_eq_zero_of_forall_eq_one _ 0 g
    fun δ ↦ xyPPAFidelity_zero_temp_inv m 1 g 1 (g + δ)

private lemma contDiff_deriv_snd_infty {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ deriv (fun δ ↦ f (p.1, δ)) p.2) := by
  have h1 : ContDiff ℝ 1 f := hf.of_le (by simp)
  have heq : (fun p : ℝ × ℝ ↦ deriv (fun δ ↦ f (p.1, δ)) p.2) =
      fun p ↦ ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ)) (fderiv ℝ f p) := by
    ext p
    have hγ : HasDerivAt (fun δ : ℝ ↦ (p.1, δ)) (0, 1) p.2 := by
      simpa using
        ((hasFDerivAt_const (𝕜 := ℝ) p.1 p.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) p.2)).hasDerivAt
    have hd : HasDerivAt (fun δ : ℝ ↦ f (p.1, δ))
        (fderiv ℝ f p ((0 : ℝ), (1 : ℝ))) p.2 :=
      (h1.differentiable one_ne_zero p).hasFDerivAt.comp_hasDerivAt_of_eq p.2 hγ (by ext <;> simp)
    exact hd.deriv
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp (hf.fderiv_right (by simp))

/-- Smoothness ($C^\infty$) of `β ↦ xyIsingFieldSusceptibility m β g` on $\mathbb{R}$. -/
theorem contDiff_xyIsingFieldSusceptibility (m : ℕ) (g : ℝ) :
    ContDiff ℝ ∞ (fun β : ℝ ↦ xyIsingFieldSusceptibility m β g) := by
  have hd2 := contDiff_deriv_snd_infty
    (contDiff_deriv_snd_infty (contDiff_xyFidelity_ising_perturbation m g))
  have heq : (fun β : ℝ ↦ xyIsingFieldSusceptibility m β g) =
      fun β : ℝ ↦ -(fun p : ℝ × ℝ ↦
        deriv (fun δ ↦ deriv (fun τ ↦ xyFidelity m p.1 1 g p.1 1 (g + τ)) δ) p.2) (β, 0) :=
    funext fun β ↦ by rw [xyIsingFieldSusceptibility_def, fieldFidelitySusceptibility_def]
  rw [heq]
  exact (hd2.comp (contDiff_id.prodMk contDiff_const)).neg

/-- Smoothness ($C^\infty$) of `β ↦ xyIsingPPASusceptibility m β g` on $\mathbb{R}$. -/
theorem contDiff_xyIsingPPASusceptibility (m : ℕ) (g : ℝ) :
    ContDiff ℝ ∞ (fun β : ℝ ↦ xyIsingPPASusceptibility m β g) := by
  have hd2 := contDiff_deriv_snd_infty
    (contDiff_deriv_snd_infty (contDiff_xyPPAFidelity_ising_perturbation m g))
  have heq : (fun β : ℝ ↦ xyIsingPPASusceptibility m β g) =
      fun β : ℝ ↦ -(fun p : ℝ × ℝ ↦
        deriv (fun δ ↦ deriv (fun τ ↦ xyPPAFidelity m p.1 1 g p.1 1 (g + τ)) δ) p.2) (β, 0) :=
    funext fun β ↦ by rw [xyIsingPPASusceptibility_def, fieldFidelitySusceptibility_def]
  rw [heq]
  exact (hd2.comp (contDiff_id.prodMk contDiff_const)).neg

/-- Continuity of `β ↦ xyIsingFieldSusceptibility m β g` on $\mathbb{R}$. -/
theorem continuous_xyIsingFieldSusceptibility (m : ℕ) (g : ℝ) :
    Continuous (fun β : ℝ ↦ xyIsingFieldSusceptibility m β g) :=
  (contDiff_xyIsingFieldSusceptibility m g).continuous

/-- Continuity of `β ↦ xyIsingPPASusceptibility m β g` on $\mathbb{R}$. -/
theorem continuous_xyIsingPPASusceptibility (m : ℕ) (g : ℝ) :
    Continuous (fun β : ℝ ↦ xyIsingPPASusceptibility m β g) :=
  (contDiff_xyIsingPPASusceptibility m g).continuous

/-- Exact high-temperature limit of the Ising field fidelity susceptibility:
$\lim_{\beta \to 0} \chi(\beta, g) = 0$. -/
theorem tendsto_xyIsingFieldSusceptibility_zero (m : ℕ) (g : ℝ) :
    Filter.Tendsto (fun β ↦ xyIsingFieldSusceptibility m β g) (nhds 0) (nhds 0) := by
  simpa only [xyIsingFieldSusceptibility_zero] using
    (continuous_xyIsingFieldSusceptibility m g).tendsto 0

/-- Exact high-temperature limit of the PPA Ising field fidelity susceptibility:
$\lim_{\beta \to 0} \chi_F^+(\beta, g) = 0$. -/
theorem tendsto_xyIsingPPASusceptibility_zero (m : ℕ) (g : ℝ) :
    Filter.Tendsto (fun β ↦ xyIsingPPASusceptibility m β g) (nhds 0) (nhds 0) := by
  simpa only [xyIsingPPASusceptibility_zero] using
    (continuous_xyIsingPPASusceptibility m g).tendsto 0

end IsingSusceptibility

end Papers.arxiv_2105_05055
