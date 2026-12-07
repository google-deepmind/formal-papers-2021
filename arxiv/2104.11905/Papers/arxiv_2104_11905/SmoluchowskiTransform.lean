module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Garbaczewski, Vladimir A.
   Stephanovich, "Superharmonic double-well systems with zero-energy ground states: Relevance
   for diffusive relaxation scenarios", arXiv:2104.11905 (v3), https://arxiv.org/abs/2104.11905,
   DOI: https://doi.org/10.5506/APhysPolB.53.3-A2. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_11905.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Smoluchowski–Schrödinger Ground-State Transformation and Superharmonic Double-Wells

This module formalizes Section I of Piotr Garbaczewski and Vladimir A. Stephanovich,
*Superharmonic double-well systems with zero-energy ground states: Relevance for diffusive
relaxation scenarios* (`arXiv:2104.11905v3`), proved entirely under standard Lean axioms:

1. **Operator formulas and stationary Boltzmann density** (Section I, Remark):
   explicit formulas for `smoluchowskiFokkerPlanckOp` and `smoluchowskiGenerator`, positivity
   and derivatives of `boltzmannWeight`, `boltzmannPdf`, and `groundStateWavefn`, the
   logarithmic drift relation `D (log ρ_*)' = -U'`, and stationarity `L^* ρ_* = 0`.
2. **Feynman–Kac potential and zero-energy ground state** (Eq. (2), Remark):
   the identity `𝒱 = D (ρ_*^{1/2})'' / ρ_*^{1/2}` and the zero-energy eigenvalue equation
   `Ĥ ρ_*^{1/2} = 0`.
3. **Ground-state similarity transformation and spectral relaxation** (Eq. (1)):
   the intertwining identities `L^* (ψ ρ_*^{1/2}) = -(Ĥ ψ) ρ_*^{1/2}` and
   `L (ψ / ρ_*^{1/2}) = -(Ĥ ψ) / ρ_*^{1/2}`, the resulting spectral equivalences, and
   exponential relaxation of eigenmodes.
4. **Darboux factorization, spectral non-negativity, and simplicity of the ground state**:
   the pointwise and integrated Dirichlet-form identity, non-negativity of `L²` eigenvalues,
   and uniqueness (up to scalar multiples) of the zero-energy ground state.
5. **Monomial confining potentials and superharmonic double-well geometry** (Eqs. (3)–(4), (9)):
   the induced superharmonic potential `𝒱(x) = a x^{2m-2} - b x^{m-2}`, integrability and
   normalization of the Boltzmann density and ground state, evenness, critical points, strict
   local maximum at `x = 0`, global double-well minima at `± |x_min|`, unimodality of the
   ground state, and a concrete quartic non-vacuity check (`m = 4, κ = 16`).
-/

public section

namespace Papers.arxiv_2104_11905

open Filter MeasureTheory ProbabilityTheory Real Set

/-! ### Part 1: Operator formulas, Boltzmann density, and conservative drift -/

/-- Explicit second-order form of the constant-diffusion Smoluchowski–Fokker–Planck operator. -/
theorem smoluchowskiFokkerPlanckOp_eq (D : ℝ) (b ρ : ℝ → ℝ) (x : ℝ) :
    smoluchowskiFokkerPlanckOp D b ρ x =
      D * deriv (deriv ρ) x - deriv (fun y ↦ b y * ρ y) x := by
  rw [smoluchowskiFokkerPlanckOp_apply, fokkerPlanckAdjoint_apply]
  have h1 : deriv (fun y ↦ 2 * D * ρ y) = fun y ↦ 2 * D * deriv ρ y := by
    funext y
    exact deriv_const_mul_field (2 * D)
  rw [h1, deriv_const_mul_field (2 * D)]
  ring

/-- Explicit second-order form of the constant-diffusion Smoluchowski generator. -/
theorem smoluchowskiGenerator_eq (D : ℝ) (b f : ℝ → ℝ) (x : ℝ) :
    smoluchowskiGenerator D b f x = D * deriv (deriv f) x + b x * deriv f x := by
  rw [smoluchowskiGenerator_apply, diffusionGenerator_apply]
  ring

/-- The Boltzmann weight `exp (-U x / D)` is strictly positive everywhere. -/
theorem boltzmannWeight_pos (D : ℝ) (U : ℝ → ℝ) (x : ℝ) :
    0 < boltzmannWeight D U x := by
  rw [boltzmannWeight_apply]
  exact Real.exp_pos _

/-- The stationary Boltzmann density `ρ_*(x)` is strictly positive when the partition function is
positive. -/
theorem boltzmannPdf_pos {D : ℝ} {U : ℝ → ℝ} (hZ : 0 < partitionFunction D U) (x : ℝ) :
    0 < boltzmannPdf D U x := by
  rw [boltzmannPdf_apply]
  exact div_pos (boltzmannWeight_pos D U x) hZ

/-- The ground-state wavefunction `ρ_*^{1/2}(x)` is strictly positive when the partition function
is positive. -/
theorem groundStateWavefn_pos {D : ℝ} {U : ℝ → ℝ} (hZ : 0 < partitionFunction D U) (x : ℝ) :
    0 < groundStateWavefn D U x := by
  rw [groundStateWavefn_apply]
  exact Real.sqrt_pos.mpr (boltzmannPdf_pos hZ x)

/-- Squaring the ground-state wavefunction recovers the stationary Boltzmann density. -/
theorem groundStateWavefn_sq {D : ℝ} {U : ℝ → ℝ} (hZ : 0 < partitionFunction D U) (x : ℝ) :
    groundStateWavefn D U x ^ 2 = boltzmannPdf D U x := by
  rw [groundStateWavefn_apply]
  exact Real.sq_sqrt (boltzmannPdf_pos hZ x).le

private theorem hasDerivAt_boltzmannWeight {D : ℝ} {U : ℝ → ℝ} {x : ℝ}
    (hU : DifferentiableAt ℝ U x) :
    HasDerivAt (boltzmannWeight D U) ((-deriv U x / D) * boltzmannWeight D U x) x := by
  rw [boltzmannWeight_def]
  have h1 : HasDerivAt (fun y ↦ -U y / D) (-deriv U x / D) x :=
    (hU.hasDerivAt.neg).div_const D
  simpa [mul_comm] using h1.exp

private theorem hasDerivAt_boltzmannPdf {D : ℝ} {U : ℝ → ℝ} {x : ℝ}
    (hU : DifferentiableAt ℝ U x) :
    HasDerivAt (boltzmannPdf D U) ((-deriv U x / D) * boltzmannPdf D U x) x := by
  rw [boltzmannPdf_def]
  have h := (hasDerivAt_boltzmannWeight (D := D) hU).div_const (partitionFunction D U)
  simpa [mul_div_assoc] using h

/-- The derivative of the Boltzmann density satisfies `ρ_*'(x) = (-U'(x) / D) ρ_*(x)`. -/
theorem deriv_boltzmannPdf {D : ℝ} {U : ℝ → ℝ} {x : ℝ} (hU : DifferentiableAt ℝ U x) :
    deriv (boltzmannPdf D U) x = (-deriv U x / D) * boltzmannPdf D U x :=
  (hasDerivAt_boltzmannPdf hU).deriv

/-- The conservative drift is recovered from the logarithmic derivative of the Boltzmann density:
`D (log ρ_*)'(x) = -U'(x)`. -/
theorem deriv_log_boltzmannPdf {D : ℝ} {U : ℝ → ℝ} {x : ℝ} (hD : D ≠ 0)
    (hZ : 0 < partitionFunction D U) (hU : DifferentiableAt ℝ U x) :
    D * deriv (fun y ↦ Real.log (boltzmannPdf D U y)) x = -deriv U x := by
  have hρ := hasDerivAt_boltzmannPdf (D := D) hU
  have hpos : boltzmannPdf D U x ≠ 0 := (boltzmannPdf_pos hZ x).ne'
  have hlog : HasDerivAt (fun y ↦ Real.log (boltzmannPdf D U y))
      (((-deriv U x / D) * boltzmannPdf D U x) / boltzmannPdf D U x) x :=
    hρ.log hpos
  rw [hlog.deriv]
  field_simp [hD, hpos]

/-- The Boltzmann density is stationary for the Smoluchowski–Fokker–Planck operator with
conservative drift `b(x) = -U'(x)`. -/
theorem smoluchowskiFokkerPlanckOp_boltzmannPdf_eq_zero {D : ℝ} {U : ℝ → ℝ} (hD : D ≠ 0)
    (hU : ContDiff ℝ 2 U) (x : ℝ) :
    smoluchowskiFokkerPlanckOp D (fun y ↦ -deriv U y) (boltzmannPdf D U) x = 0 := by
  rw [smoluchowskiFokkerPlanckOp_eq]
  have hU1 : Differentiable ℝ U := hU.differentiable (by decide)
  have hflux : (fun y ↦ -deriv U y * boltzmannPdf D U y) =
      fun y ↦ D * deriv (boltzmannPdf D U) y := by
    funext y
    rw [deriv_boltzmannPdf (hU1 y)]
    field_simp [hD]
  rw [hflux, deriv_const_mul_field D, sub_self]

/-! ### Part 2: Feynman–Kac potential and zero-energy ground state -/

private theorem groundStateWavefn_eq_exp_div_sqrt {D : ℝ} {U : ℝ → ℝ} :
    groundStateWavefn D U =
      fun x ↦ Real.exp (-U x / (2 * D)) / Real.sqrt (partitionFunction D U) := by
  funext x
  rw [groundStateWavefn_apply, boltzmannPdf_apply, boltzmannWeight_apply,
    Real.sqrt_div (Real.exp_pos _).le]
  congr 1
  have hsq : Real.exp (-U x / (2 * D)) ^ 2 = Real.exp (-U x / D) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  rw [← hsq, Real.sqrt_sq (Real.exp_pos _).le]

private theorem contDiff_boltzmannPdf {D : ℝ} {U : ℝ → ℝ} (hU : ContDiff ℝ 2 U) :
    ContDiff ℝ 2 (boltzmannPdf D U) := by
  rw [boltzmannPdf_def, boltzmannWeight_def]
  exact (Real.contDiff_exp.comp (hU.neg.div_const D)).div_const _

private theorem contDiff_groundStateWavefn {D : ℝ} {U : ℝ → ℝ} (hU : ContDiff ℝ 2 U) :
    ContDiff ℝ 2 (groundStateWavefn D U) := by
  rw [groundStateWavefn_eq_exp_div_sqrt]
  exact (Real.contDiff_exp.comp (hU.neg.div_const (2 * D))).div_const _

private theorem hasDerivAt_groundStateWavefn {D : ℝ} {U : ℝ → ℝ} {x : ℝ}
    (hU : DifferentiableAt ℝ U x) :
    HasDerivAt (groundStateWavefn D U)
      (-(deriv U x / (2 * D)) * groundStateWavefn D U x) x := by
  rw [groundStateWavefn_eq_exp_div_sqrt]
  have h1 : HasDerivAt (fun y ↦ -U y / (2 * D)) (-deriv U x / (2 * D)) x :=
    (hU.hasDerivAt.neg).div_const (2 * D)
  have h2 := h1.exp.div_const (Real.sqrt (partitionFunction D U))
  convert h2 using 1
  ring

/-- The derivative of the ground-state wavefunction satisfies
`(ρ_*^{1/2})'(x) = -(U'(x) / (2 D)) ρ_*^{1/2}(x)`. -/
theorem deriv_groundStateWavefn {D : ℝ} {U : ℝ → ℝ} {x : ℝ}
    (hU : DifferentiableAt ℝ U x) :
    deriv (groundStateWavefn D U) x =
      -(deriv U x / (2 * D)) * groundStateWavefn D U x :=
  (hasDerivAt_groundStateWavefn hU).deriv

private theorem deriv_deriv_groundStateWavefn {D : ℝ} {U : ℝ → ℝ}
    (hU : ContDiff ℝ 2 U) (x : ℝ) :
    deriv (deriv (groundStateWavefn D U)) x =
      ((deriv U x) ^ 2 / (4 * D ^ 2) - deriv (deriv U) x / (2 * D)) *
        groundStateWavefn D U x := by
  have hU1 : Differentiable ℝ U := hU.differentiable (by decide)
  have hU2 : DifferentiableAt ℝ (deriv U) x :=
    (((contDiff_succ_iff_deriv (n := 1)).mp hU).2.2.differentiable (by decide)) x
  have hφ' : deriv (groundStateWavefn D U) =
      fun y ↦ -(deriv U y / (2 * D)) * groundStateWavefn D U y := by
    funext y
    exact deriv_groundStateWavefn (hU1 y)
  rw [hφ']
  have h1 : HasDerivAt (fun y ↦ -(deriv U y / (2 * D))) (-(deriv (deriv U) x / (2 * D))) x :=
    (hU2.hasDerivAt.div_const (2 * D)).neg
  have h2 := hasDerivAt_groundStateWavefn (D := D) (hU1 x)
  have h12 : HasDerivAt (fun y ↦ -(deriv U y / (2 * D)) * groundStateWavefn D U y)
      (-(deriv (deriv U) x / (2 * D)) * groundStateWavefn D U x +
        -(deriv U x / (2 * D)) * (-(deriv U x / (2 * D)) * groundStateWavefn D U x)) x :=
    h1.mul h2
  rw [h12.deriv]
  ring

/-- The Feynman–Kac potential equals `D (ρ_*^{1/2})'' / ρ_*^{1/2}`. -/
theorem feynmanKacPotential_eq_div_groundState {D : ℝ} {U : ℝ → ℝ} (hD : D ≠ 0)
    (hZ : 0 < partitionFunction D U) (hU : ContDiff ℝ 2 U) (x : ℝ) :
    feynmanKacPotential D U x =
      D * deriv (deriv (groundStateWavefn D U)) x / groundStateWavefn D U x := by
  have hφ : groundStateWavefn D U x ≠ 0 := (groundStateWavefn_pos hZ x).ne'
  rw [feynmanKacPotential_apply, deriv_deriv_groundStateWavefn hU x]
  have hneg : deriv (fun y ↦ -deriv U y) x = -deriv (deriv U) x := by
    exact deriv.neg
  rw [hneg]
  field_simp [hD, hφ]
  ring

/-- The ground-state wavefunction `ρ_*^{1/2}` is a zero-energy eigenfunction of the affiliated
Schrödinger operator `Ĥ`. -/
theorem schrodingerOp_groundStateWavefn_eq_zero {D : ℝ} {U : ℝ → ℝ} (hD : D ≠ 0)
    (hZ : 0 < partitionFunction D U) (hU : ContDiff ℝ 2 U) (x : ℝ) :
    schrodingerOp D (feynmanKacPotential D U) (groundStateWavefn D U) x = 0 := by
  have hφ : groundStateWavefn D U x ≠ 0 := (groundStateWavefn_pos hZ x).ne'
  rw [schrodingerOp_apply, feynmanKacPotential_eq_div_groundState hD hZ hU x]
  field_simp [hφ]
  ring

/-! ### Part 3: Ground-state similarity transformation and spectral correspondence -/

private theorem deriv_mul_eq {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
    deriv (fun y ↦ f y * g y) = fun y ↦ deriv f y * g y + f y * deriv g y := by
  funext y
  exact (((hf.differentiable (by decide) y).hasDerivAt).mul
    ((hg.differentiable (by decide) y).hasDerivAt)).deriv

private theorem deriv_deriv_mul_eq {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (x : ℝ) :
    deriv (deriv (fun y ↦ f y * g y)) x =
      deriv (deriv f) x * g x + 2 * deriv f x * deriv g x + f x * deriv (deriv g) x := by
  rw [deriv_mul_eq hf hg]
  have hf1 : DifferentiableAt ℝ f x := hf.differentiable (by decide) x
  have hg1 : DifferentiableAt ℝ g x := hg.differentiable (by decide) x
  have hf2 : DifferentiableAt ℝ (deriv f) x :=
    (((contDiff_succ_iff_deriv (n := 1)).mp hf).2.2.differentiable (by decide)) x
  have hg2 : DifferentiableAt ℝ (deriv g) x :=
    (((contDiff_succ_iff_deriv (n := 1)).mp hg).2.2.differentiable (by decide)) x
  have h1 := hf2.hasDerivAt.mul hg1.hasDerivAt
  have h2 := hf1.hasDerivAt.mul hg2.hasDerivAt
  have h12 : HasDerivAt (fun y ↦ deriv f y * g y + f y * deriv g y)
      ((deriv (deriv f) x * g x + deriv f x * deriv g x) +
        (deriv f x * deriv g x + f x * deriv (deriv g) x)) x :=
    h1.add h2
  rw [h12.deriv]
  ring

/-- Ground-state similarity intertwining between the Smoluchowski–Fokker–Planck operator and the
affiliated Schrödinger operator: `L^* (ψ ρ_*^{1/2}) = -(Ĥ ψ) ρ_*^{1/2}`. -/
theorem fokkerPlanckOp_mul_groundState {D : ℝ} {U ψ : ℝ → ℝ} (hD : D ≠ 0)
    (hZ : 0 < partitionFunction D U) (hU : ContDiff ℝ 2 U) (hψ : ContDiff ℝ 2 ψ) (x : ℝ) :
    smoluchowskiFokkerPlanckOp D (fun y ↦ -deriv U y)
      (fun y ↦ ψ y * groundStateWavefn D U y) x =
      -schrodingerOp D (feynmanKacPotential D U) ψ x * groundStateWavefn D U x := by
  have hφC : ContDiff ℝ 2 (groundStateWavefn D U) := contDiff_groundStateWavefn hU
  have hU1 : Differentiable ℝ U := hU.differentiable (by decide)
  have hψ1 : DifferentiableAt ℝ ψ x := hψ.differentiable (by decide) x
  have hφ2 : DifferentiableAt ℝ (deriv (groundStateWavefn D U)) x :=
    (((contDiff_succ_iff_deriv (n := 1)).mp hφC).2.2.differentiable (by decide)) x
  have hφ : groundStateWavefn D U x ≠ 0 := (groundStateWavefn_pos hZ x).ne'
  rw [smoluchowskiFokkerPlanckOp_eq, deriv_deriv_mul_eq hψ hφC x]
  have hdrift : (fun y ↦ -deriv U y * (ψ y * groundStateWavefn D U y)) =
      fun y ↦ 2 * D * (ψ y * deriv (groundStateWavefn D U) y) := by
    funext y
    rw [deriv_groundStateWavefn (hU1 y)]
    field_simp [hD]
  have hprod : HasDerivAt (fun y ↦ ψ y * deriv (groundStateWavefn D U) y)
      (deriv ψ x * deriv (groundStateWavefn D U) x +
        ψ x * deriv (deriv (groundStateWavefn D U)) x) x :=
    hψ1.hasDerivAt.mul hφ2.hasDerivAt
  rw [hdrift, deriv_const_mul_field (2 * D), hprod.deriv]
  rw [schrodingerOp_apply, feynmanKacPotential_eq_div_groundState hD hZ hU x]
  field_simp [hφ]
  ring

/-- Ground-state similarity intertwining between the diffusion generator and the affiliated
Schrödinger operator: `L (ψ / ρ_*^{1/2}) = -(Ĥ ψ) / ρ_*^{1/2}`. -/
theorem generator_div_groundState {D : ℝ} {U ψ : ℝ → ℝ} (hD : D ≠ 0)
    (hZ : 0 < partitionFunction D U) (hU : ContDiff ℝ 2 U) (hψ : ContDiff ℝ 2 ψ) (x : ℝ) :
    smoluchowskiGenerator D (fun y ↦ -deriv U y)
      (fun y ↦ ψ y / groundStateWavefn D U y) x =
      -schrodingerOp D (feynmanKacPotential D U) ψ x / groundStateWavefn D U x := by
  set φ := groundStateWavefn D U
  set u := fun y ↦ ψ y / φ y
  have hφC : ContDiff ℝ 2 φ := contDiff_groundStateWavefn hU
  have hφ_ne : ∀ y, φ y ≠ 0 := fun y ↦ (groundStateWavefn_pos hZ y).ne'
  have huC : ContDiff ℝ 2 u := hψ.div hφC hφ_ne
  have hψ_eq : ψ = fun y ↦ u y * φ y := by
    funext y
    exact (div_mul_cancel₀ (ψ y) (hφ_ne y)).symm
  have hψ2 : deriv (deriv ψ) x =
      deriv (deriv u) x * φ x + 2 * deriv u x * deriv φ x + u x * deriv (deriv φ) x := by
    conv_lhs => rw [hψ_eq]
    exact deriv_deriv_mul_eq huC hφC x
  have hφ' : deriv φ x = -(deriv U x / (2 * D)) * φ x :=
    deriv_groundStateWavefn (hU.differentiable (by decide) x)
  rw [smoluchowskiGenerator_eq, schrodingerOp_apply,
    feynmanKacPotential_eq_div_groundState hD hZ hU x, hψ2, hφ']
  have hφx : φ x ≠ 0 := hφ_ne x
  have hux : u x * φ x = ψ x := div_mul_cancel₀ (ψ x) hφx
  change D * deriv (deriv u) x + -deriv U x * deriv u x =
    -(-D * (deriv (deriv u) x * φ x + 2 * deriv u x * (-(deriv U x / (2 * D)) * φ x) +
      u x * deriv (deriv φ) x) + D * deriv (deriv φ) x / φ x * ψ x) / φ x
  rw [← hux]
  field_simp [hD, hφx]
  ring

/-- Eigenvalue equivalence between the Smoluchowski–Fokker–Planck operator and the affiliated
Schrödinger operator under multiplication by `ρ_*^{1/2}`. -/
theorem fokkerPlanck_eigen_iff_schrodinger_eigen {D lam : ℝ} {U ψ : ℝ → ℝ} (hD : D ≠ 0)
    (hZ : 0 < partitionFunction D U) (hU : ContDiff ℝ 2 U) (hψ : ContDiff ℝ 2 ψ) :
    (∀ x, smoluchowskiFokkerPlanckOp D (fun y ↦ -deriv U y)
        (fun y ↦ ψ y * groundStateWavefn D U y) x =
        -lam * (ψ x * groundStateWavefn D U x)) ↔
      (∀ x, schrodingerOp D (feynmanKacPotential D U) ψ x = lam * ψ x) := by
  constructor <;> intro h x
  · have hx := h x
    rw [fokkerPlanckOp_mul_groundState hD hZ hU hψ x] at hx
    have hφ : groundStateWavefn D U x ≠ 0 := (groundStateWavefn_pos hZ x).ne'
    have hx' : (-schrodingerOp D (feynmanKacPotential D U) ψ x) * groundStateWavefn D U x =
        (-lam * ψ x) * groundStateWavefn D U x := by
      linarith
    linarith [mul_right_cancel₀ hφ hx']
  · rw [fokkerPlanckOp_mul_groundState hD hZ hU hψ x, h x]
    ring

/-- Eigenvalue equivalence between the diffusion generator and the affiliated Schrödinger operator
under division by `ρ_*^{1/2}`. -/
theorem generator_eigen_iff_schrodinger_eigen {D lam : ℝ} {U ψ : ℝ → ℝ} (hD : D ≠ 0)
    (hZ : 0 < partitionFunction D U) (hU : ContDiff ℝ 2 U) (hψ : ContDiff ℝ 2 ψ) :
    (∀ x, smoluchowskiGenerator D (fun y ↦ -deriv U y)
        (fun y ↦ ψ y / groundStateWavefn D U y) x =
        -lam * (ψ x / groundStateWavefn D U x)) ↔
      (∀ x, schrodingerOp D (feynmanKacPotential D U) ψ x = lam * ψ x) := by
  constructor <;> intro h x
  · have hx := h x
    rw [generator_div_groundState hD hZ hU hψ x] at hx
    have hφ : groundStateWavefn D U x ≠ 0 := (groundStateWavefn_pos hZ x).ne'
    have hx' : -schrodingerOp D (feynmanKacPotential D U) ψ x = -lam * ψ x := by
      have hmul := congrArg (· * groundStateWavefn D U x) hx
      field_simp [hφ] at hmul
      linarith
    linarith
  · rw [generator_div_groundState hD hZ hU hψ x, h x]
    ring

private theorem schrodingerOp_const_mul (D : ℝ) (V : ℝ → ℝ) (c : ℝ) (ψ : ℝ → ℝ) (x : ℝ) :
    schrodingerOp D V (fun y ↦ c * ψ y) x = c * schrodingerOp D V ψ x := by
  rw [schrodingerOp_apply, schrodingerOp_apply]
  have h1 : deriv (fun y ↦ c * ψ y) = fun y ↦ c * deriv ψ y := by
    funext y
    exact deriv_const_mul_field c
  rw [h1, deriv_const_mul_field c]
  ring

/-- Spectral relaxation of an eigenmode: an eigenfunction `ψ` of `Ĥ` with eigenvalue `lam`
generates both a solution `ρ(x, t) = exp (-lam t) ψ(x) ρ_*^{1/2}(x)` of the
Smoluchowski–Fokker–Planck equation and a solution `Ψ(x, t) = exp (-lam t) ψ(x)` of the
generalized Schrödinger diffusion equation. -/
theorem spectral_relaxation_mode {D lam : ℝ} {U ψ : ℝ → ℝ} (hD : D ≠ 0)
    (hZ : 0 < partitionFunction D U) (hU : ContDiff ℝ 2 U) (hψ : ContDiff ℝ 2 ψ)
    (heig : ∀ x, schrodingerOp D (feynmanKacPotential D U) ψ x = lam * ψ x) (x t : ℝ) :
    deriv (fun s ↦ Real.exp (-lam * s) * (ψ x * groundStateWavefn D U x)) t =
      smoluchowskiFokkerPlanckOp D (fun y ↦ -deriv U y)
        (fun y ↦ Real.exp (-lam * t) * (ψ y * groundStateWavefn D U y)) x ∧
    deriv (fun s ↦ Real.exp (-lam * s) * ψ x) t =
      -schrodingerOp D (feynmanKacPotential D U) (fun y ↦ Real.exp (-lam * t) * ψ y) x := by
  have hexp : HasDerivAt (fun s ↦ Real.exp (-lam * s)) (Real.exp (-lam * t) * (-lam)) t := by
    have h1 : HasDerivAt (fun s ↦ -lam * s) (-lam) t := by
      simpa using (hasDerivAt_id t).const_mul (-lam)
    exact h1.exp
  constructor
  · rw [(hexp.mul_const (ψ x * groundStateWavefn D U x)).deriv]
    rw [smoluchowskiFokkerPlanckOp_apply, fokkerPlanckAdjoint_const_mul,
      ← smoluchowskiFokkerPlanckOp_apply,
      fokkerPlanckOp_mul_groundState hD hZ hU hψ x, heig x]
    ring
  · rw [(hexp.mul_const (ψ x)).deriv, schrodingerOp_const_mul, heig x]
    ring

/-! ### Part 4: Darboux factorization, non-negative spectrum, and ground-state simplicity -/

/-- Pointwise Darboux / Dirichlet-form factorization of `ψ (Ĥ ψ)` in terms of the ratio
`u = ψ / ρ_*^{1/2}`. -/
theorem schrodingerOp_darboux_factorization {D : ℝ} {U ψ : ℝ → ℝ} (hD : D ≠ 0)
    (hZ : 0 < partitionFunction D U) (hU : ContDiff ℝ 2 U) (hψ : ContDiff ℝ 2 ψ) (x : ℝ) :
    let u := fun y ↦ ψ y / groundStateWavefn D U y
    ψ x * schrodingerOp D (feynmanKacPotential D U) ψ x =
      D * boltzmannPdf D U x * (deriv u x) ^ 2 -
        D * deriv (fun y ↦ boltzmannPdf D U y * u y * deriv u y) x := by
  intro u
  set φ := groundStateWavefn D U
  set ρ := boltzmannPdf D U
  have hφC : ContDiff ℝ 2 φ := contDiff_groundStateWavefn hU
  have hφ_ne : ∀ y, φ y ≠ 0 := fun y ↦ (groundStateWavefn_pos hZ y).ne'
  have huC : ContDiff ℝ 2 u := hψ.div hφC hφ_ne
  have hρC : ContDiff ℝ 2 ρ := contDiff_boltzmannPdf hU
  have hρ1 : DifferentiableAt ℝ ρ x := hρC.differentiable (by decide) x
  have hu1 : DifferentiableAt ℝ u x := huC.differentiable (by decide) x
  have hu2 : DifferentiableAt ℝ (deriv u) x :=
    (((contDiff_succ_iff_deriv (n := 1)).mp huC).2.2.differentiable (by decide)) x
  have hflux : deriv (fun y ↦ ρ y * u y * deriv u y) x =
      (deriv ρ x * u x + ρ x * deriv u x) * deriv u x + ρ x * u x * deriv (deriv u) x :=
    ((hρ1.hasDerivAt.mul hu1.hasDerivAt).mul hu2.hasDerivAt).deriv
  have hgen := generator_div_groundState hD hZ hU hψ x
  rw [smoluchowskiGenerator_eq] at hgen
  have hsch : schrodingerOp D (feynmanKacPotential D U) ψ x =
      -(D * deriv (deriv u) x + (-deriv U x) * deriv u x) * φ x := by
    have hmul := congrArg (· * φ x) hgen
    have hφx : φ x ≠ 0 := hφ_ne x
    have hdiv : -schrodingerOp D (feynmanKacPotential D U) ψ x / φ x * φ x =
        -schrodingerOp D (feynmanKacPotential D U) ψ x := div_mul_cancel₀ _ hφx
    change (D * deriv (deriv u) x + -deriv U x * deriv u x) * φ x =
      -schrodingerOp D (feynmanKacPotential D U) ψ x / φ x * φ x at hmul
    rw [hdiv] at hmul
    linarith
  have hρ' : deriv ρ x = (-deriv U x / D) * ρ x :=
    deriv_boltzmannPdf (hU.differentiable (by decide) x)
  have hsq : φ x ^ 2 = ρ x := groundStateWavefn_sq hZ x
  have hψ_eq : ψ x = u x * φ x := (div_mul_cancel₀ (ψ x) (hφ_ne x)).symm
  change ψ x * schrodingerOp D (feynmanKacPotential D U) ψ x =
    D * ρ x * (deriv u x) ^ 2 - D * deriv (fun y ↦ ρ y * u y * deriv u y) x
  rw [hflux, hsch, hρ', hψ_eq, ← hsq]
  field_simp [hD]
  ring

/-- Integrated Darboux identity on a compact interval `[a, b]`. -/
theorem intervalIntegral_mul_schrodingerOp_eq {D : ℝ} {U ψ : ℝ → ℝ} (hD : D ≠ 0)
    (hZ : 0 < partitionFunction D U) (hU : ContDiff ℝ 2 U) (hψ : ContDiff ℝ 2 ψ) (a b : ℝ) :
    let u := fun y ↦ ψ y / groundStateWavefn D U y
    (∫ x in a..b, ψ x * schrodingerOp D (feynmanKacPotential D U) ψ x) =
      D * (∫ x in a..b, boltzmannPdf D U x * (deriv u x) ^ 2) -
        D * (boltzmannPdf D U b * u b * deriv u b - boltzmannPdf D U a * u a * deriv u a) := by
  intro u
  set φ := groundStateWavefn D U
  set ρ := boltzmannPdf D U
  have hφC : ContDiff ℝ 2 φ := contDiff_groundStateWavefn hU
  have hφ_ne : ∀ y, φ y ≠ 0 := fun y ↦ (groundStateWavefn_pos hZ y).ne'
  have huC : ContDiff ℝ 2 u := hψ.div hφC hφ_ne
  have hρC : ContDiff ℝ 2 ρ := contDiff_boltzmannPdf hU
  have hρ_cont : Continuous ρ := hρC.continuous
  have hρ'_cont : Continuous (deriv ρ) := ((contDiff_succ_iff_deriv (n := 1)).mp hρC).2.2.continuous
  have hu_cont : Continuous u := huC.continuous
  have hu'_cont : Continuous (deriv u) := ((contDiff_succ_iff_deriv (n := 1)).mp huC).2.2.continuous
  have hu''_cont : Continuous (deriv (deriv u)) :=
    ((contDiff_succ_iff_deriv (n := 0)).mp
      ((contDiff_succ_iff_deriv (n := 1)).mp huC).2.2).2.2.continuous
  have hF_deriv : ∀ y, HasDerivAt (fun z ↦ ρ z * u z * deriv u z)
      ((deriv ρ y * u y + ρ y * deriv u y) * deriv u y + ρ y * u y * deriv (deriv u) y) y := by
    intro y
    have hρ1 : DifferentiableAt ℝ ρ y := hρC.differentiable (by decide) y
    have hu1 : DifferentiableAt ℝ u y := huC.differentiable (by decide) y
    have hu2 : DifferentiableAt ℝ (deriv u) y :=
      (((contDiff_succ_iff_deriv (n := 1)).mp huC).2.2.differentiable (by decide)) y
    exact (hρ1.hasDerivAt.mul hu1.hasDerivAt).mul hu2.hasDerivAt
  have hF'_eq : (fun y ↦ deriv (fun z ↦ ρ z * u z * deriv u z) y) =
      fun y ↦ (deriv ρ y * u y + ρ y * deriv u y) * deriv u y +
        ρ y * u y * deriv (deriv u) y := by
    funext y
    exact (hF_deriv y).deriv
  have hF'_cont : Continuous (fun y ↦ deriv (fun z ↦ ρ z * u z * deriv u z) y) := by
    rw [hF'_eq]
    exact (((hρ'_cont.mul hu_cont).add (hρ_cont.mul hu'_cont)).mul hu'_cont).add
      ((hρ_cont.mul hu_cont).mul hu''_cont)
  have hdir_cont : Continuous (fun y ↦ ρ y * (deriv u y) ^ 2) :=
    hρ_cont.mul (hu'_cont.pow 2)
  have hpt : (fun x ↦ ψ x * schrodingerOp D (feynmanKacPotential D U) ψ x) =
      fun x ↦ D * (ρ x * (deriv u x) ^ 2) -
        D * deriv (fun y ↦ ρ y * u y * deriv u y) x := by
    funext x
    have hx := schrodingerOp_darboux_factorization hD hZ hU hψ x
    dsimp only at hx
    linarith
  rw [hpt, intervalIntegral.integral_sub
    ((hdir_cont.const_mul D).intervalIntegrable a b)
    ((hF'_cont.const_mul D).intervalIntegrable a b),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  congr 2
  have hftc : (∫ x in a..b,
      ((deriv ρ x * u x + ρ x * deriv u x) * deriv u x + ρ x * u x * deriv (deriv u) x)) =
      ρ b * u b * deriv u b - ρ a * u a * deriv u a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ hF_deriv x)
      ((by rw [← hF'_eq]; exact hF'_cont : Continuous _).intervalIntegrable a b)
  rw [hF'_eq, hftc]

private theorem integral_mul_schrodingerOp_eigen_eq {D lam : ℝ} {U ψ : ℝ → ℝ} (hD : D ≠ 0)
    (hZ : 0 < partitionFunction D U) (hU : ContDiff ℝ 2 U) (hψ : ContDiff ℝ 2 ψ)
    (heig : ∀ x, schrodingerOp D (feynmanKacPotential D U) ψ x = lam * ψ x)
    (hL2 : Integrable (fun x ↦ ψ x ^ 2))
    (hTop : Tendsto
      (fun y ↦ boltzmannPdf D U y * (ψ y / groundStateWavefn D U y) *
        deriv (fun z ↦ ψ z / groundStateWavefn D U z) y) atTop (nhds 0))
    (hBot : Tendsto
      (fun y ↦ boltzmannPdf D U y * (ψ y / groundStateWavefn D U y) *
        deriv (fun z ↦ ψ z / groundStateWavefn D U z) y) atBot (nhds 0))
    (hDir : Integrable (fun y ↦ boltzmannPdf D U y *
      (deriv (fun z ↦ ψ z / groundStateWavefn D U z) y) ^ 2)) :
    lam * ∫ x : ℝ, ψ x ^ 2 =
      D * ∫ y : ℝ, boltzmannPdf D U y *
        (deriv (fun z ↦ ψ z / groundStateWavefn D U z) y) ^ 2 := by
  set u := fun z ↦ ψ z / groundStateWavefn D U z
  set F := fun y ↦ boltzmannPdf D U y * u y * deriv u y
  have h_eq : ∀ R : ℝ,
      lam * (∫ x in (-R)..R, ψ x ^ 2) =
        D * (∫ x in (-R)..R, boltzmannPdf D U x * (deriv u x) ^ 2) -
          D * (F R - F (-R)) := by
    intro R
    have hI := intervalIntegral_mul_schrodingerOp_eq hD hZ hU hψ (-R) R
    have hlhs : (∫ x in (-R)..R, ψ x * schrodingerOp D (feynmanKacPotential D U) ψ x) =
        lam * ∫ x in (-R)..R, ψ x ^ 2 := by
      have hfn : (fun x ↦ ψ x * schrodingerOp D (feynmanKacPotential D U) ψ x) =
          fun x ↦ lam * ψ x ^ 2 := by
        funext x
        rw [heig x]
        ring
      rw [hfn, intervalIntegral.integral_const_mul]
    rw [← hlhs]
    exact hI
  have h_lhs : Tendsto (fun R : ℝ ↦ lam * ∫ x in (-R)..R, ψ x ^ 2) atTop
      (nhds (lam * ∫ x : ℝ, ψ x ^ 2)) :=
    (intervalIntegral_tendsto_integral hL2 tendsto_neg_atTop_atBot tendsto_id).const_mul lam
  have h_dir : Tendsto (fun R : ℝ ↦ D * ∫ x in (-R)..R, boltzmannPdf D U x * (deriv u x) ^ 2)
      atTop (nhds (D * ∫ y : ℝ, boltzmannPdf D U y * (deriv u y) ^ 2)) :=
    (intervalIntegral_tendsto_integral hDir tendsto_neg_atTop_atBot tendsto_id).const_mul D
  have h_bdry : Tendsto (fun R : ℝ ↦ D * (F R - F (-R))) atTop (nhds 0) := by
    have hFneg : Tendsto (fun R : ℝ ↦ F (-R)) atTop (nhds 0) :=
      hBot.comp tendsto_neg_atTop_atBot
    simpa using (hTop.sub hFneg).const_mul D
  have h_rhs : Tendsto
      (fun R : ℝ ↦ D * (∫ x in (-R)..R, boltzmannPdf D U x * (deriv u x) ^ 2) -
        D * (F R - F (-R)))
      atTop (nhds (D * ∫ y : ℝ, boltzmannPdf D U y * (deriv u y) ^ 2)) := by
    simpa using h_dir.sub h_bdry
  exact tendsto_nhds_unique (h_lhs.congr h_eq) h_rhs

/-- Non-negativity of the spectrum of the affiliated Schrödinger operator `Ĥ`: every nontrivial
`L²` eigenfunction with vanishing boundary probability flux has eigenvalue `lam ≥ 0`. -/
theorem schrodingerOp_eigenvalue_nonneg {D lam : ℝ} {U ψ : ℝ → ℝ} (hD : 0 < D)
    (hZ : 0 < partitionFunction D U) (hU : ContDiff ℝ 2 U) (hψ : ContDiff ℝ 2 ψ)
    (heig : ∀ x, schrodingerOp D (feynmanKacPotential D U) ψ x = lam * ψ x)
    (hL2 : Integrable (fun x ↦ ψ x ^ 2)) (hne : ∃ x₀, ψ x₀ ≠ 0)
    (hTop : Tendsto
      (fun y ↦ boltzmannPdf D U y * (ψ y / groundStateWavefn D U y) *
        deriv (fun z ↦ ψ z / groundStateWavefn D U z) y) atTop (nhds 0))
    (hBot : Tendsto
      (fun y ↦ boltzmannPdf D U y * (ψ y / groundStateWavefn D U y) *
        deriv (fun z ↦ ψ z / groundStateWavefn D U z) y) atBot (nhds 0))
    (hDir : Integrable (fun y ↦ boltzmannPdf D U y *
      (deriv (fun z ↦ ψ z / groundStateWavefn D U z) y) ^ 2)) :
    0 ≤ lam := by
  have hE := integral_mul_schrodingerOp_eigen_eq hD.ne' hZ hU hψ heig hL2 hTop hBot hDir
  have hdir_nonneg : 0 ≤ ∫ y : ℝ, boltzmannPdf D U y *
      (deriv (fun z ↦ ψ z / groundStateWavefn D U z) y) ^ 2 :=
    integral_nonneg fun y ↦ mul_nonneg (boltzmannPdf_pos hZ y).le (sq_nonneg _)
  have hnorm_pos : 0 < ∫ x : ℝ, ψ x ^ 2 := by
    rcases hne with ⟨x₀, hx₀⟩
    exact integral_pos_of_integrable_nonneg_ne_zero (hψ.continuous.pow 2) hL2
      (fun x ↦ sq_nonneg _) (pow_ne_zero 2 hx₀)
  have hprod : 0 ≤ lam * ∫ x : ℝ, ψ x ^ 2 := by
    rw [hE]
    exact mul_nonneg hD.le hdir_nonneg
  exact nonneg_of_mul_nonneg_left hprod hnorm_pos

/-- Simplicity of the zero-energy ground state: every smooth zero-energy eigenfunction of `Ĥ`
with finite Dirichlet energy and vanishing boundary flux is a constant multiple of `ρ_*^{1/2}`. -/
theorem schrodingerOp_zero_eigenfunction_eq_const_mul_groundState {D : ℝ} {U ψ : ℝ → ℝ}
    (hD : 0 < D) (hZ : 0 < partitionFunction D U) (hU : ContDiff ℝ 2 U) (hψ : ContDiff ℝ 2 ψ)
    (heig : ∀ x, schrodingerOp D (feynmanKacPotential D U) ψ x = 0)
    (hTop : Tendsto
      (fun y ↦ boltzmannPdf D U y * (ψ y / groundStateWavefn D U y) *
        deriv (fun z ↦ ψ z / groundStateWavefn D U z) y) atTop (nhds 0))
    (hBot : Tendsto
      (fun y ↦ boltzmannPdf D U y * (ψ y / groundStateWavefn D U y) *
        deriv (fun z ↦ ψ z / groundStateWavefn D U z) y) atBot (nhds 0))
    (hDir : Integrable (fun y ↦ boltzmannPdf D U y *
      (deriv (fun z ↦ ψ z / groundStateWavefn D U z) y) ^ 2)) :
    ∃ c : ℝ, ∀ x, ψ x = c * groundStateWavefn D U x := by
  set φ := groundStateWavefn D U
  set u := fun z ↦ ψ z / φ z
  set F := fun y ↦ boltzmannPdf D U y * u y * deriv u y
  have hφC : ContDiff ℝ 2 φ := contDiff_groundStateWavefn hU
  have hφ_ne : ∀ y, φ y ≠ 0 := fun y ↦ (groundStateWavefn_pos hZ y).ne'
  have huC : ContDiff ℝ 2 u := hψ.div hφC hφ_ne
  have h_eq : ∀ R : ℝ,
      (0 : ℝ) = D * (∫ x in (-R)..R, boltzmannPdf D U x * (deriv u x) ^ 2) -
        D * (F R - F (-R)) := by
    intro R
    have hI := intervalIntegral_mul_schrodingerOp_eq hD.ne' hZ hU hψ (-R) R
    have hlhs : (∫ x in (-R)..R, ψ x * schrodingerOp D (feynmanKacPotential D U) ψ x) = 0 := by
      simp only [heig, mul_zero, intervalIntegral.integral_zero]
    rw [hlhs] at hI
    exact hI
  have h_dir : Tendsto (fun R : ℝ ↦ D * ∫ x in (-R)..R, boltzmannPdf D U x * (deriv u x) ^ 2)
      atTop (nhds (D * ∫ y : ℝ, boltzmannPdf D U y * (deriv u y) ^ 2)) :=
    (intervalIntegral_tendsto_integral hDir tendsto_neg_atTop_atBot tendsto_id).const_mul D
  have h_bdry : Tendsto (fun R : ℝ ↦ D * (F R - F (-R))) atTop (nhds 0) := by
    simpa using (hTop.sub (hBot.comp tendsto_neg_atTop_atBot)).const_mul D
  have h_rhs : Tendsto
      (fun R : ℝ ↦ D * (∫ x in (-R)..R, boltzmannPdf D U x * (deriv u x) ^ 2) -
        D * (F R - F (-R)))
      atTop (nhds (D * ∫ y : ℝ, boltzmannPdf D U y * (deriv u y) ^ 2)) := by
    simpa using h_dir.sub h_bdry
  have hzero : D * ∫ y : ℝ, boltzmannPdf D U y * (deriv u y) ^ 2 = 0 :=
    tendsto_nhds_unique h_rhs (tendsto_const_nhds.congr h_eq)
  have hint_zero : ∫ y : ℝ, boltzmannPdf D U y * (deriv u y) ^ 2 = 0 :=
    (mul_eq_zero.mp hzero).resolve_left hD.ne'
  have hcont : Continuous (fun y ↦ boltzmannPdf D U y * (deriv u y) ^ 2) :=
    (contDiff_boltzmannPdf hU).continuous.mul
      ((((contDiff_succ_iff_deriv (n := 1)).mp huC).2.2.continuous).pow 2)
  have hae : (fun y ↦ boltzmannPdf D U y * (deriv u y) ^ 2) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun y ↦ mul_nonneg (boltzmannPdf_pos hZ y).le (sq_nonneg _))
      hDir).mp hint_zero
  have hall : ∀ y, boltzmannPdf D U y * (deriv u y) ^ 2 = 0 := fun y ↦
    congrFun (hcont.ae_eq_iff_eq volume continuous_const |>.mp hae) y
  have hdu : ∀ y, deriv u y = 0 := fun y ↦ by
    have hsq0 : (deriv u y) ^ 2 = 0 :=
      (mul_eq_zero.mp (hall y)).resolve_left (boltzmannPdf_pos hZ y).ne'
    exact pow_eq_zero_iff (by decide) |>.mp hsq0
  refine ⟨u 0, fun x ↦ ?_⟩
  have hconst : u x = u 0 := is_const_of_deriv_eq_zero (huC.differentiable (by decide)) hdu x 0
  have hmul := congrArg (· * φ x) hconst
  dsimp only [u] at hmul
  rw [div_mul_cancel₀ (ψ x) (hφ_ne x)] at hmul
  exact hmul

/-! ### Part 5: Monomial confining potentials and superharmonic double-well geometry -/

/-- The Feynman–Kac potential induced by the monomial confining potential `U(x) = (κ / m) x^m`
at `D = 1` equals `superharmonicPotential m κ`. -/
theorem feynmanKacPotential_monomial {m : ℕ} (hm : 2 ≤ m) (κ x : ℝ) :
    feynmanKacPotential 1 (monomialPotential m κ) x = superharmonicPotential m κ x := by
  have hm_ne : (m : ℝ) ≠ 0 := by positivity
  have hderiv1 : deriv (monomialPotential m κ) = fun y ↦ κ * y ^ (m - 1) := by
    funext y
    rw [monomialPotential_def]
    have h1 : HasDerivAt (fun z : ℝ ↦ (κ / (m : ℝ)) * z ^ m)
        ((κ / (m : ℝ)) * ((m : ℝ) * y ^ (m - 1))) y :=
      (hasDerivAt_pow m y).const_mul (κ / (m : ℝ))
    rw [h1.deriv]
    field_simp [hm_ne]
  have hderiv2 : deriv (fun y ↦ -deriv (monomialPotential m κ) y) x =
      -κ * ((m : ℝ) - 1) * x ^ (m - 2) := by
    rw [hderiv1]
    have h1 : HasDerivAt (fun y : ℝ ↦ -(κ * y ^ (m - 1)))
        (-(κ * (((m - 1 : ℕ) : ℝ) * x ^ (m - 1 - 1)))) x :=
      ((hasDerivAt_pow (m - 1) x).const_mul κ).neg
    rw [h1.deriv, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    have hsub : m - 1 - 1 = m - 2 := by omega
    rw [hsub]
    ring
  rw [feynmanKacPotential_apply, superharmonicPotential_apply, hderiv2, hderiv1]
  have hexp : (x ^ (m - 1)) ^ 2 = x ^ (m - 2) * x ^ m := by
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  linear_combination (κ ^ 2 / 4) * hexp

/-- Expanded polynomial form `𝒱(x) = (κ² / 4) x^{2m-2} - (κ (m - 1) / 2) x^{m-2}` of the
superharmonic double-well potential. -/
theorem superharmonicPotential_eq_poly {m : ℕ} (hm : 2 ≤ m) (κ x : ℝ) :
    superharmonicPotential m κ x =
      (κ ^ 2 / 4) * x ^ (2 * m - 2) - (κ * ((m : ℝ) - 1) / 2) * x ^ (m - 2) := by
  rw [superharmonicPotential_apply]
  have hexp : x ^ (m - 2) * x ^ m = x ^ (2 * m - 2) := by
    rw [← pow_add]
    congr 1
    omega
  linear_combination (κ ^ 2 / 4) * hexp

/-- For even `m ≥ 2` and `κ > 0`, the Boltzmann weight `exp (-U(x))` of `U(x) = (κ / m) x^m` is
integrable on `ℝ`. -/
theorem integrable_boltzmannWeight_monomial {m : ℕ} (heven : Even m) (hm : 2 ≤ m)
    {κ : ℝ} (hκ : 0 < κ) :
    Integrable (boltzmannWeight 1 (monomialPotential m κ)) := by
  set c := κ / (m : ℝ)
  have hc : 0 < c := by positivity
  have hexp_abs : Integrable (fun x : ℝ ↦ Real.exp (-c * |x|)) := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
    constructor
    · refine (integrableOn_exp_mul_Iic hc 0).congr_fun (fun x hx ↦ ?_) measurableSet_Iic
      rw [abs_of_nonpos hx]; ring_nf
    · refine (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0).congr_fun
        (fun x hx ↦ ?_) measurableSet_Ioi
      rw [abs_of_pos hx]
  have hdom : Integrable (fun x : ℝ ↦ Real.exp c * Real.exp (-c * |x|)) :=
    hexp_abs.const_mul (Real.exp c)
  have hcont : Continuous (boltzmannWeight 1 (monomialPotential m κ)) := by
    rw [boltzmannWeight_def, monomialPotential_def]
    fun_prop
  refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (boltzmannWeight_pos 1 (monomialPotential m κ) x).le,
    boltzmannWeight_apply, monomialPotential_apply, div_one, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hpow : |x| - 1 ≤ x ^ m := by
    have hxm : x ^ m = |x| ^ m := (heven.pow_abs x).symm
    rw [hxm]
    by_cases hx : |x| ≤ 1
    · have h0 : (0 : ℝ) ≤ |x| ^ m := pow_nonneg (abs_nonneg x) m
      linarith
    · push Not at hx
      have h1 : |x| ^ 1 ≤ |x| ^ m := pow_le_pow_right₀ hx.le (by omega)
      simp only [pow_one] at h1
      linarith
  have hmul : c * (|x| - 1) ≤ c * x ^ m := mul_le_mul_of_nonneg_left hpow hc.le
  change -(c * x ^ m) ≤ c + -c * |x|
  linarith

/-- For even `m ≥ 2` and `κ > 0`, the partition function of `U(x) = (κ / m) x^m` is strictly
positive. -/
theorem partitionFunction_monomial_pos {m : ℕ} (heven : Even m) (hm : 2 ≤ m)
    {κ : ℝ} (hκ : 0 < κ) :
    0 < partitionFunction 1 (monomialPotential m κ) := by
  rw [partitionFunction_def]
  have hcont : Continuous (boltzmannWeight 1 (monomialPotential m κ)) := by
    rw [boltzmannWeight_def, monomialPotential_def]
    fun_prop
  exact integral_pos_of_integrable_nonneg_ne_zero hcont
    (integrable_boltzmannWeight_monomial heven hm hκ)
    (fun x ↦ (boltzmannWeight_pos 1 (monomialPotential m κ) x).le)
    (boltzmannWeight_pos 1 (monomialPotential m κ) 0).ne'

/-- `L¹(ℝ)` normalization of the Boltzmann probability density for monomial confining potentials. -/
theorem integral_boltzmannPdf_monomial_eq_one {m : ℕ} (heven : Even m) (hm : 2 ≤ m)
    {κ : ℝ} (hκ : 0 < κ) :
    ∫ x : ℝ, boltzmannPdf 1 (monomialPotential m κ) x = 1 := by
  have hZ := partitionFunction_monomial_pos heven hm hκ
  simp_rw [boltzmannPdf_apply]
  rw [integral_div, ← partitionFunction_def, div_self hZ.ne']

/-- `L²(ℝ)` normalization of the ground-state wavefunction for monomial confining potentials. -/
theorem integral_groundStateWavefn_sq_monomial_eq_one {m : ℕ} (heven : Even m) (hm : 2 ≤ m)
    {κ : ℝ} (hκ : 0 < κ) :
    ∫ x : ℝ, groundStateWavefn 1 (monomialPotential m κ) x ^ 2 = 1 := by
  have hZ := partitionFunction_monomial_pos heven hm hκ
  simp_rw [groundStateWavefn_sq hZ]
  exact integral_boltzmannPdf_monomial_eq_one heven hm hκ

/-- Evenness of the superharmonic double-well potential for even `m ≥ 2`. -/
theorem superharmonicPotential_neg {m : ℕ} (heven : Even m) (hm : 2 ≤ m) (κ x : ℝ) :
    superharmonicPotential m κ (-x) = superharmonicPotential m κ x := by
  have heven2 : Even (m - 2) := by
    rcases heven with ⟨k, rfl⟩
    exact ⟨k - 1, by omega⟩
  rw [superharmonicPotential_apply, superharmonicPotential_apply,
    heven.neg_pow x, heven2.neg_pow x]

/-- For `m ≥ 3`, the superharmonic double-well potential vanishes at the origin. -/
theorem superharmonicPotential_zero {m : ℕ} (hm : 3 ≤ m) (κ : ℝ) :
    superharmonicPotential m κ 0 = 0 := by
  rw [superharmonicPotential_apply, zero_pow (by omega : m - 2 ≠ 0)]
  ring

/-- Derivative of the superharmonic double-well potential for `m ≥ 3`. -/
theorem deriv_superharmonicPotential {m : ℕ} (hm : 3 ≤ m) (κ x : ℝ) :
    deriv (superharmonicPotential m κ) x =
      (κ / 2) * x ^ (m - 3) *
        (κ * ((m : ℝ) - 1) * x ^ m - ((m : ℝ) - 1) * ((m : ℝ) - 2)) := by
  have hfun : superharmonicPotential m κ =
      fun y ↦ (κ ^ 2 / 4) * y ^ (2 * m - 2) - (κ * ((m : ℝ) - 1) / 2) * y ^ (m - 2) := by
    funext y
    exact superharmonicPotential_eq_poly (by omega) κ y
  rw [hfun]
  have h1 : HasDerivAt (fun y : ℝ ↦ (κ ^ 2 / 4) * y ^ (2 * m - 2))
      ((κ ^ 2 / 4) * (((2 * m - 2 : ℕ) : ℝ) * x ^ (2 * m - 2 - 1))) x :=
    (hasDerivAt_pow (2 * m - 2) x).const_mul _
  have h2 : HasDerivAt (fun y : ℝ ↦ (κ * ((m : ℝ) - 1) / 2) * y ^ (m - 2))
      ((κ * ((m : ℝ) - 1) / 2) * (((m - 2 : ℕ) : ℝ) * x ^ (m - 2 - 1))) x :=
    (hasDerivAt_pow (m - 2) x).const_mul _
  have hsubd : HasDerivAt
      (fun y : ℝ ↦ (κ ^ 2 / 4) * y ^ (2 * m - 2) - (κ * ((m : ℝ) - 1) / 2) * y ^ (m - 2))
      ((κ ^ 2 / 4) * (((2 * m - 2 : ℕ) : ℝ) * x ^ (2 * m - 2 - 1)) -
        (κ * ((m : ℝ) - 1) / 2) * (((m - 2 : ℕ) : ℝ) * x ^ (m - 2 - 1))) x :=
    h1.sub h2
  rw [hsubd.deriv]
  have hcast1 : ((2 * m - 2 : ℕ) : ℝ) = 2 * ((m : ℝ) - 1) := by
    rw [Nat.cast_sub (by omega : 2 ≤ 2 * m), Nat.cast_mul, Nat.cast_ofNat]
    ring
  have hcast2 : ((m - 2 : ℕ) : ℝ) = (m : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ m), Nat.cast_ofNat]
  have hexp1 : x ^ (2 * m - 2 - 1) = x ^ (m - 3) * x ^ m := by
    rw [← pow_add]
    congr 1
    omega
  have hexp2 : m - 2 - 1 = m - 3 := by omega
  rw [hcast1, hcast2, hexp1, hexp2]
  ring

private theorem minLocation_pos {m : ℕ} (hm : 3 ≤ m) {κ : ℝ} (hκ : 0 < κ) :
    0 < minLocation m κ := by
  rw [minLocation_def]
  have hnum : (0 : ℝ) < (m : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  exact Real.rpow_pos_of_pos (div_pos hnum hκ) _

private theorem minLocation_pow {m : ℕ} (hm : 3 ≤ m) {κ : ℝ} (hκ : 0 < κ) :
    minLocation m κ ^ m = ((m : ℝ) - 2) / κ := by
  rw [minLocation_def]
  have hnum : (0 : ℝ) < (m : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hm_ne : (m : ℝ) ≠ 0 := by positivity
  rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos hnum hκ).le,
    one_div_mul_cancel hm_ne, Real.rpow_one]

/-- Critical points of the superharmonic double-well potential: for even `m ≥ 4` and `κ > 0`,
`𝒱'(x) = 0` holds if and only if `x = 0` or `|x| = |x_min|`. -/
theorem deriv_superharmonicPotential_eq_zero_iff {m : ℕ} (heven : Even m) (hm : 4 ≤ m)
    {κ : ℝ} (hκ : 0 < κ) (x : ℝ) :
    deriv (superharmonicPotential m κ) x = 0 ↔ x = 0 ∨ |x| = minLocation m κ := by
  rw [deriv_superharmonicPotential (by omega)]
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hκ2 : κ / 2 ≠ 0 := by positivity
  have hmin_pos := minLocation_pos (by omega : 3 ≤ m) hκ
  have hmin_pow := minLocation_pow (by omega : 3 ≤ m) hκ
  rw [mul_eq_zero, mul_eq_zero, or_iff_right hκ2]
  constructor
  · rintro (hx | hfac)
    · left
      exact (pow_eq_zero_iff (by omega : m - 3 ≠ 0)).mp hx
    · right
      have hpow : |x| ^ m = minLocation m κ ^ m := by
        rw [heven.pow_abs, hmin_pow]
        have h1 : κ * ((m : ℝ) - 1) * x ^ m = ((m : ℝ) - 1) * ((m : ℝ) - 2) := by linarith
        have h2 : κ * x ^ m = (m : ℝ) - 2 :=
          mul_left_cancel₀ hm1.ne' (by linarith)
        field_simp [hκ.ne']
        linarith
      exact (pow_left_inj₀ (abs_nonneg x) hmin_pos.le (by omega : m ≠ 0)).mp hpow
  · rintro (rfl | hx)
    · left
      exact zero_pow (by omega : m - 3 ≠ 0)
    · right
      have hpow : x ^ m = ((m : ℝ) - 2) / κ := by
        rw [← heven.pow_abs, hx, hmin_pow]
      rw [hpow]
      field_simp [hκ.ne']
      ring

/-- Strict local maximum at the origin: for even `m ≥ 4` and `κ > 0`, the superharmonic
double-well potential is strictly negative on the punctured neighborhood
`0 < |x| < (2 (m - 1) / κ)^{1 / m}` around `x = 0` (where `𝒱(0) = 0`). -/
theorem superharmonicPotential_isLocalMax_zero {m : ℕ} (heven : Even m) (hm : 4 ≤ m)
    {κ : ℝ} (hκ : 0 < κ) {x : ℝ} (hx0 : 0 < |x|)
    (hx : |x| < (2 * ((m : ℝ) - 1) / κ) ^ ((1 : ℝ) / (m : ℝ))) :
    superharmonicPotential m κ x < 0 := by
  have heven2 : Even (m - 2) := by
    rcases heven with ⟨k, rfl⟩
    exact ⟨k - 1, by omega⟩
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hm_ne : (m : ℝ) ≠ 0 := by positivity
  have hpow_pos : 0 < x ^ (m - 2) := by
    rw [← heven2.pow_abs]
    exact pow_pos hx0 (m - 2)
  have hpow_lt : x ^ m < 2 * ((m : ℝ) - 1) / κ := by
    rw [← heven.pow_abs]
    have hlt := pow_lt_pow_left₀ hx (abs_nonneg x) (by omega : m ≠ 0)
    have hrhs : ((2 * ((m : ℝ) - 1) / κ) ^ ((1 : ℝ) / (m : ℝ))) ^ m =
        2 * ((m : ℝ) - 1) / κ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2 * ((m : ℝ) - 1) / κ),
        one_div_mul_cancel hm_ne, Real.rpow_one]
    rwa [hrhs] at hlt
  have hfac_neg : (κ / 2) * x ^ m - ((m : ℝ) - 1) < 0 := by
    have hmul : (κ / 2) * x ^ m < (κ / 2) * (2 * ((m : ℝ) - 1) / κ) :=
      mul_lt_mul_of_pos_left hpow_lt (by positivity)
    have hrhs : (κ / 2) * (2 * ((m : ℝ) - 1) / κ) = (m : ℝ) - 1 := by
      field_simp [hκ.ne']
    linarith
  rw [superharmonicPotential_apply]
  exact mul_neg_of_pos_of_neg (mul_pos (by positivity) hpow_pos) hfac_neg

private theorem superharmonicPotential_strictAntiOn {m : ℕ} (hm : 4 ≤ m) {κ : ℝ} (hκ : 0 < κ) :
    StrictAntiOn (superharmonicPotential m κ) (Icc 0 (minLocation m κ)) := by
  have hcont : Continuous (superharmonicPotential m κ) := by
    rw [superharmonicPotential_def]
    fun_prop
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) hcont.continuousOn fun x hx ↦ ?_
  rw [interior_Icc] at hx
  rw [deriv_superharmonicPotential (by omega)]
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hpow : x ^ m < minLocation m κ ^ m := pow_lt_pow_left₀ hx.2 hx.1.le (by omega : m ≠ 0)
  rw [minLocation_pow (by omega : 3 ≤ m) hκ] at hpow
  have hmul : κ * x ^ m < (m : ℝ) - 2 := by
    have h := mul_lt_mul_of_pos_left hpow hκ
    rwa [mul_div_cancel₀ _ hκ.ne'] at h
  have hneg : κ * ((m : ℝ) - 1) * x ^ m - ((m : ℝ) - 1) * ((m : ℝ) - 2) < 0 := by
    nlinarith
  exact mul_neg_of_pos_of_neg (mul_pos (by positivity) (pow_pos hx.1 _)) hneg

private theorem superharmonicPotential_strictMonoOn {m : ℕ} (hm : 4 ≤ m) {κ : ℝ} (hκ : 0 < κ) :
    StrictMonoOn (superharmonicPotential m κ) (Ici (minLocation m κ)) := by
  have hcont : Continuous (superharmonicPotential m κ) := by
    rw [superharmonicPotential_def]
    fun_prop
  have hmin_pos := minLocation_pos (by omega : 3 ≤ m) hκ
  refine strictMonoOn_of_deriv_pos (convex_Ici _) hcont.continuousOn fun x hx ↦ ?_
  rw [interior_Ici] at hx
  rw [deriv_superharmonicPotential (by omega)]
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hx_pos : 0 < x := hmin_pos.trans hx
  have hpow : minLocation m κ ^ m < x ^ m :=
    pow_lt_pow_left₀ hx hmin_pos.le (by omega : m ≠ 0)
  rw [minLocation_pow (by omega : 3 ≤ m) hκ] at hpow
  have hmul : (m : ℝ) - 2 < κ * x ^ m := by
    have h := mul_lt_mul_of_pos_left hpow hκ
    rwa [mul_div_cancel₀ _ hκ.ne'] at h
  have hpos : 0 < κ * ((m : ℝ) - 1) * x ^ m - ((m : ℝ) - 1) * ((m : ℝ) - 2) := by
    nlinarith
  exact mul_pos (mul_pos (by positivity) (pow_pos hx_pos _)) hpos

private theorem superharmonicPotential_abs {m : ℕ} (heven : Even m) (hm : 2 ≤ m) (κ x : ℝ) :
    superharmonicPotential m κ |x| = superharmonicPotential m κ x := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
  · rw [abs_of_nonpos hx, superharmonicPotential_neg heven hm]

/-- Global double-well minimum value is strictly negative for even `m ≥ 4` and `κ > 0`. -/
theorem superharmonicPotential_minLocation_neg {m : ℕ} (hm : 4 ≤ m) {κ : ℝ} (hκ : 0 < κ) :
    superharmonicPotential m κ (minLocation m κ) < 0 := by
  have hanti := superharmonicPotential_strictAntiOn hm hκ
  have hmin_pos := minLocation_pos (by omega : 3 ≤ m) hκ
  have hlt := hanti (left_mem_Icc.mpr hmin_pos.le) (right_mem_Icc.mpr hmin_pos.le) hmin_pos
  rwa [superharmonicPotential_zero (by omega)] at hlt

/-- Global double-well minimization: for even `m ≥ 4` and `κ > 0`, the superharmonic potential
achieves its global minimum at `± |x_min|`, with equality if and only if `|x| = |x_min|`, and
the minimum value is strictly negative. -/
theorem superharmonicPotential_minLocation_le {m : ℕ} (heven : Even m) (hm : 4 ≤ m)
    {κ : ℝ} (hκ : 0 < κ) (x : ℝ) :
    superharmonicPotential m κ (minLocation m κ) ≤ superharmonicPotential m κ x ∧
      (superharmonicPotential m κ x = superharmonicPotential m κ (minLocation m κ) ↔
        |x| = minLocation m κ) ∧
      superharmonicPotential m κ (minLocation m κ) < 0 := by
  have hanti := superharmonicPotential_strictAntiOn hm hκ
  have hmono := superharmonicPotential_strictMonoOn hm hκ
  have hneg := superharmonicPotential_minLocation_neg hm hκ
  have hmin_pos := minLocation_pos (by omega : 3 ≤ m) hκ
  rw [← superharmonicPotential_abs heven (by omega) κ x]
  rcases lt_trichotomy |x| (minLocation m κ) with hlt | heq | hgt
  · have hstrict : superharmonicPotential m κ (minLocation m κ) <
        superharmonicPotential m κ |x| :=
      hanti ⟨abs_nonneg x, hlt.le⟩ (right_mem_Icc.mpr hmin_pos.le) hlt
    exact ⟨hstrict.le, ⟨fun h ↦ absurd h hstrict.ne', fun h ↦ absurd h hlt.ne⟩, hneg⟩
  · exact ⟨heq ▸ le_rfl, ⟨fun _ ↦ heq, fun _ ↦ congrArg _ heq⟩, hneg⟩
  · have hstrict : superharmonicPotential m κ (minLocation m κ) <
        superharmonicPotential m κ |x| :=
      hmono self_mem_Ici hgt.le hgt
    exact ⟨hstrict.le, ⟨fun h ↦ absurd h hstrict.ne', fun h ↦ absurd h hgt.ne'⟩, hneg⟩

/-- Unimodality of the ground-state wavefunction: for even `m ≥ 2` and `κ > 0`, `ρ_*^{1/2}` is
strictly increasing on `(-∞, 0]`, strictly decreasing on `[0, ∞)`, and attains its unique global
maximum at `x = 0`. -/
theorem groundStateWavefn_monomial_unimodal {m : ℕ} (heven : Even m) (hm : 2 ≤ m)
    {κ : ℝ} (hκ : 0 < κ) :
    StrictMonoOn (groundStateWavefn 1 (monomialPotential m κ)) (Iic 0) ∧
      StrictAntiOn (groundStateWavefn 1 (monomialPotential m κ)) (Ici 0) ∧
      ∀ x, x ≠ 0 →
        groundStateWavefn 1 (monomialPotential m κ) x <
          groundStateWavefn 1 (monomialPotential m κ) 0 := by
  have hZ := partitionFunction_monomial_pos heven hm hκ
  have hcm : (0 : ℝ) < κ / (m : ℝ) := by positivity
  have hmono : StrictMonoOn (groundStateWavefn 1 (monomialPotential m κ)) (Iic 0) := by
    intro a ha b hb hab
    simp only [groundStateWavefn_apply, boltzmannPdf_apply, boltzmannWeight_apply,
      monomialPotential_apply, div_one]
    apply Real.sqrt_lt_sqrt (div_nonneg (Real.exp_pos _).le hZ.le)
    apply div_lt_div_of_pos_right _ hZ
    apply Real.exp_lt_exp.mpr
    have hpow : b ^ m < a ^ m := by
      rw [← heven.neg_pow b, ← heven.neg_pow a]
      exact pow_lt_pow_left₀ (neg_lt_neg hab) (neg_nonneg.mpr hb) (by omega : m ≠ 0)
    nlinarith
  have hanti : StrictAntiOn (groundStateWavefn 1 (monomialPotential m κ)) (Ici 0) := by
    intro a ha b hb hab
    simp only [groundStateWavefn_apply, boltzmannPdf_apply, boltzmannWeight_apply,
      monomialPotential_apply, div_one]
    apply Real.sqrt_lt_sqrt (div_nonneg (Real.exp_pos _).le hZ.le)
    apply div_lt_div_of_pos_right _ hZ
    apply Real.exp_lt_exp.mpr
    have hpow : a ^ m < b ^ m := pow_lt_pow_left₀ hab ha (by omega : m ≠ 0)
    nlinarith
  refine ⟨hmono, hanti, fun x hx ↦ ?_⟩
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · exact hmono hlt.le self_mem_Iic hlt
  · exact hanti self_mem_Ici hgt.le hgt

/-- Concrete quartic non-vacuity check (`m = 4, κ = 16`, i.e., `U(x) = 4 x⁴`): the ground-state
wavefunction is an exact zero-energy eigenfunction of the affiliated superharmonic Schrödinger
operator. -/
theorem schrodingerOp_superharmonic_quartic_groundState (x : ℝ) :
    schrodingerOp 1 (superharmonicPotential 4 16)
      (groundStateWavefn 1 (monomialPotential 4 16)) x = 0 := by
  have heven : Even (4 : ℕ) := ⟨2, rfl⟩
  have hZ : 0 < partitionFunction 1 (monomialPotential 4 16) :=
    partitionFunction_monomial_pos heven (by decide) (by norm_num)
  have hU : ContDiff ℝ 2 (monomialPotential 4 16) := by
    rw [monomialPotential_def]
    exact contDiff_const.mul (contDiff_id.pow 4)
  have hV : superharmonicPotential 4 16 = feynmanKacPotential 1 (monomialPotential 4 16) := by
    funext y
    exact (feynmanKacPotential_monomial (by decide) 16 y).symm
  rw [hV]
  exact schrodingerOp_groundStateWavefn_eq_zero one_ne_zero hZ hU x

end Papers.arxiv_2104_11905
