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

public import PaperLib.Probability.Diffusion.StationaryFokkerPlanck
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Shared Definitions for Superharmonic Double-Well Systems (`arXiv:2104.11905v3`)

This module collects the canonical definitions and evaluation API for the formalization of
Piotr Garbaczewski and Vladimir A. Stephanovich, *Superharmonic double-well systems with
zero-energy ground states: Relevance for diffusive relaxation scenarios* (`arXiv:2104.11905v3`),
Sections I–IV:

- The one-dimensional Smoluchowski–Fokker–Planck operator `smoluchowskiFokkerPlanckOp` and
  diffusion generator `smoluchowskiGenerator`, defined directly in terms of the canonical
  `ProbabilityTheory.fokkerPlanckAdjoint` and `ProbabilityTheory.diffusionGenerator` carriers,
  together with the affiliated Schrödinger operator `schrodingerOp` (Eqs. (1)–(2) and Remark).
- The Boltzmann equilibrium weight, partition function, probability density, ground-state
  wavefunction `groundStateWavefn`, and induced Feynman–Kac potential `feynmanKacPotential`.
- The monomial confining potentials `monomialPotential` and induced superharmonic double-well
  potentials `superharmonicPotential`, minimum location `minLocation`, boundary distance
  `boundaryDistance`, and signed deviation `signedDeviation` (Eqs. (3)–(4), (9), (11)).
- The rectangular double-well potential `rectWellPotential` on `[0, π]`, the zero-energy
  width–height relation `rectWellBarrierWidth` / `rectWellBarrierHeight` (Eqs. (25)–(26)),
  and the piecewise even trial and ground-state wavefunctions (Eqs. (16)–(27)).
- The Neumann and Dirichlet Laplacian eigenpairs on `[-L, L]` (Remarks 1–2) and the contracted
  Neumann-cut half-width and eigenvalues (Section IV.C).

## Main declarations

- `smoluchowskiFokkerPlanckOp`, `smoluchowskiGenerator`, `schrodingerOp`
- `boltzmannWeight`, `partitionFunction`, `boltzmannPdf`, `groundStateWavefn`,
  `feynmanKacPotential`
- `monomialPotential`, `superharmonicPotential`, `minLocation`, `boundaryDistance`,
  `signedDeviation`
- `rectWellPotential`, `rectWellRescaled`, `rectWellBarrierWidth`, `rectWellBarrierHeight`,
  `rectWellGroundState`, `rectWellEvenTrial`, `rectWellAboveBarrierTrial`
- `neumannEigenvalue`, `neumannEigenfunction`, `dirichletEigenvalue`,
  `dirichletEigenfunction`, `neumannCutHalfWidth`, `neumannCutEigenvalue`
-/

public section

namespace Papers.arxiv_2104_11905

open MeasureTheory ProbabilityTheory Real

/-! ### Section I: Smoluchowski–Fokker–Planck and Schrödinger operators -/

/-- The one-dimensional Smoluchowski–Fokker–Planck operator
`L^* ρ = D Δ ρ - ∇ (b ρ)` with constant diffusion coefficient `D` and drift `b`,
defined via the canonical `ProbabilityTheory.fokkerPlanckAdjoint` with variance `2 * D`. -/
noncomputable def smoluchowskiFokkerPlanckOp (D : ℝ) (b ρ : ℝ → ℝ) (x : ℝ) : ℝ :=
  fokkerPlanckAdjoint b (fun _ ↦ 2 * D) ρ x

theorem smoluchowskiFokkerPlanckOp_def (D : ℝ) (b ρ : ℝ → ℝ) :
    smoluchowskiFokkerPlanckOp D b ρ = fun x ↦ fokkerPlanckAdjoint b (fun _ ↦ 2 * D) ρ x := by
  rfl

@[simp]
theorem smoluchowskiFokkerPlanckOp_apply (D : ℝ) (b ρ : ℝ → ℝ) (x : ℝ) :
    smoluchowskiFokkerPlanckOp D b ρ x = fokkerPlanckAdjoint b (fun _ ↦ 2 * D) ρ x := by
  rfl

/-- The one-dimensional diffusion generator `L f = D Δ f + b ∇ f` with constant diffusion
coefficient `D` and drift `b`, defined via `ProbabilityTheory.diffusionGenerator`. -/
noncomputable def smoluchowskiGenerator (D : ℝ) (b f : ℝ → ℝ) (x : ℝ) : ℝ :=
  diffusionGenerator b (fun _ ↦ 2 * D) f x

theorem smoluchowskiGenerator_def (D : ℝ) (b f : ℝ → ℝ) :
    smoluchowskiGenerator D b f = fun x ↦ diffusionGenerator b (fun _ ↦ 2 * D) f x := by
  rfl

@[simp]
theorem smoluchowskiGenerator_apply (D : ℝ) (b f : ℝ → ℝ) (x : ℝ) :
    smoluchowskiGenerator D b f x = diffusionGenerator b (fun _ ↦ 2 * D) f x := by
  rfl

/-- The one-dimensional Schrödinger-type operator `Ĥ ψ = -D ψ'' + V ψ` (Eq. (1) with `D = 1`,
Remark lines 42–43 for general `D > 0`, and Section III.B `Ĥ_rect` with `D = 1/2`). -/
noncomputable def schrodingerOp (D : ℝ) (V ψ : ℝ → ℝ) (x : ℝ) : ℝ :=
  -D * deriv (deriv ψ) x + V x * ψ x

theorem schrodingerOp_def (D : ℝ) (V ψ : ℝ → ℝ) :
    schrodingerOp D V ψ = fun x ↦ -D * deriv (deriv ψ) x + V x * ψ x := by
  rfl

@[simp]
theorem schrodingerOp_apply (D : ℝ) (V ψ : ℝ → ℝ) (x : ℝ) :
    schrodingerOp D V ψ x = -D * deriv (deriv ψ) x + V x * ψ x := by
  rfl

/-- The unnormalized Boltzmann weight `exp (-U x / D)` for confining potential `U` and
diffusion coefficient `D`. -/
noncomputable def boltzmannWeight (D : ℝ) (U : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.exp (-U x / D)

theorem boltzmannWeight_def (D : ℝ) (U : ℝ → ℝ) :
    boltzmannWeight D U = fun x ↦ Real.exp (-U x / D) := by
  rfl

@[simp]
theorem boltzmannWeight_apply (D : ℝ) (U : ℝ → ℝ) (x : ℝ) :
    boltzmannWeight D U x = Real.exp (-U x / D) := by
  rfl

/-- The `L¹(ℝ)` normalization constant (partition function)
`Z = ∫ x, exp (-U x / D) dx` (Section I, line 21; Fig. 1 caption, line 131). -/
noncomputable def partitionFunction (D : ℝ) (U : ℝ → ℝ) : ℝ :=
  ∫ x : ℝ, boltzmannWeight D U x

theorem partitionFunction_def (D : ℝ) (U : ℝ → ℝ) :
    partitionFunction D U = ∫ x : ℝ, boltzmannWeight D U x := by
  rfl

/-- The stationary Boltzmann probability density `ρ_*(x) = Z⁻¹ exp (-U x / D)`
(Section I, line 21). -/
noncomputable def boltzmannPdf (D : ℝ) (U : ℝ → ℝ) (x : ℝ) : ℝ :=
  boltzmannWeight D U x / partitionFunction D U

theorem boltzmannPdf_def (D : ℝ) (U : ℝ → ℝ) :
    boltzmannPdf D U = fun x ↦ boltzmannWeight D U x / partitionFunction D U := by
  rfl

@[simp]
theorem boltzmannPdf_apply (D : ℝ) (U : ℝ → ℝ) (x : ℝ) :
    boltzmannPdf D U x = boltzmannWeight D U x / partitionFunction D U := by
  rfl

/-- The zero-energy ground-state wavefunction `ρ_*^{1/2}(x) = √(ρ_*(x))` of the affiliated
Schrödinger operator `Ĥ` (Section I, lines 23–28). -/
noncomputable def groundStateWavefn (D : ℝ) (U : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.sqrt (boltzmannPdf D U x)

theorem groundStateWavefn_def (D : ℝ) (U : ℝ → ℝ) :
    groundStateWavefn D U = fun x ↦ Real.sqrt (boltzmannPdf D U x) := by
  rfl

@[simp]
theorem groundStateWavefn_apply (D : ℝ) (U : ℝ → ℝ) (x : ℝ) :
    groundStateWavefn D U x = Real.sqrt (boltzmannPdf D U x) := by
  rfl

/-- The induced Feynman–Kac potential `𝒱(x) = (1/2) (b(x)² / (2 D) + b'(x))` where
`b(x) = -U'(x)` is the conservative drift (Eq. (2) for `D = 1`, Remark lines 42–43 for
general `D > 0`). -/
noncomputable def feynmanKacPotential (D : ℝ) (U : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ((-deriv U x) ^ 2 / (2 * D) + deriv (fun y ↦ -deriv U y) x)

theorem feynmanKacPotential_def (D : ℝ) (U : ℝ → ℝ) :
    feynmanKacPotential D U =
      fun x ↦ (1 / 2 : ℝ) * ((-deriv U x) ^ 2 / (2 * D) + deriv (fun y ↦ -deriv U y) x) := by
  rfl

@[simp]
theorem feynmanKacPotential_apply (D : ℝ) (U : ℝ → ℝ) (x : ℝ) :
    feynmanKacPotential D U x =
      (1 / 2 : ℝ) * ((-deriv U x) ^ 2 / (2 * D) + deriv (fun y ↦ -deriv U y) x) := by
  rfl

/-! ### Sections I–II: Monomial confining potentials and superharmonic double-wells -/

/-- The confining monomial potential `U(x) = (κ / m) x^m` (Eq. (3)). The three benchmark
choices `κ = 1, m, m²` give `x^m / m`, `x^m`, and `m x^m`. -/
noncomputable def monomialPotential (m : ℕ) (κ x : ℝ) : ℝ :=
  (κ / (m : ℝ)) * x ^ m

theorem monomialPotential_def (m : ℕ) (κ : ℝ) :
    monomialPotential m κ = fun x ↦ (κ / (m : ℝ)) * x ^ m := by
  rfl

@[simp]
theorem monomialPotential_apply (m : ℕ) (κ x : ℝ) :
    monomialPotential m κ x = (κ / (m : ℝ)) * x ^ m := by
  rfl

/-- The induced superharmonic double-well potential
`𝒱(x) = (κ / 2) x^{m - 2} [(κ / 2) x^m - (m - 1)]` (Eqs. (3)–(4)). -/
noncomputable def superharmonicPotential (m : ℕ) (κ x : ℝ) : ℝ :=
  (κ / 2) * x ^ (m - 2) * ((κ / 2) * x ^ m - ((m : ℝ) - 1))

theorem superharmonicPotential_def (m : ℕ) (κ : ℝ) :
    superharmonicPotential m κ =
      fun x ↦ (κ / 2) * x ^ (m - 2) * ((κ / 2) * x ^ m - ((m : ℝ) - 1)) := by
  rfl

@[simp]
theorem superharmonicPotential_apply (m : ℕ) (κ x : ℝ) :
    superharmonicPotential m κ x =
      (κ / 2) * x ^ (m - 2) * ((κ / 2) * x ^ m - ((m : ℝ) - 1)) := by
  rfl

/-- The positive minimum location `|x_min| = ((m - 2) / κ)^{1 / m}` of the superharmonic
double-well potential `𝒱(x)` for even `m > 2` and `κ > 0` (Eq. (9)). -/
noncomputable def minLocation (m : ℕ) (κ : ℝ) : ℝ :=
  (((m : ℝ) - 2) / κ) ^ ((1 : ℝ) / (m : ℝ))

theorem minLocation_def (m : ℕ) (κ : ℝ) :
    minLocation m κ = (((m : ℝ) - 2) / κ) ^ ((1 : ℝ) / (m : ℝ)) := by
  rfl

/-- The unsigned distance `Δ(m) = |1 - |x_min||` between `|x_min|` and the endpoint `1`
(Eq. (11)). -/
noncomputable def boundaryDistance (m : ℕ) (κ : ℝ) : ℝ :=
  |1 - minLocation m κ|

theorem boundaryDistance_def (m : ℕ) (κ : ℝ) :
    boundaryDistance m κ = |1 - minLocation m κ| := by
  rfl

/-- The signed deviation `δ(m) = 1 - x_min` with `x_min > 0` (Section II.B, line 211;
Fig. 4). -/
noncomputable def signedDeviation (m : ℕ) (κ : ℝ) : ℝ :=
  1 - minLocation m κ

theorem signedDeviation_def (m : ℕ) (κ : ℝ) :
    signedDeviation m κ = 1 - minLocation m κ := by
  rfl

/-! ### Section III: Rectangular double-well potential and eigenfunctions on `[0, π]` -/

/-- The rectangular double-well potential on `[0, π]` with barrier width `a ∈ (0, π)` and
barrier height `V₀ > 0`: `V(x) = V₀` on `[(π - a) / 2, (π + a) / 2]` and `0` elsewhere
(Section III.A, lines 310–311). -/
noncomputable def rectWellPotential (a V₀ x : ℝ) : ℝ :=
  if (Real.pi - a) / 2 ≤ x ∧ x ≤ (Real.pi + a) / 2 then V₀ else 0

theorem rectWellPotential_def (a V₀ : ℝ) :
    rectWellPotential a V₀ =
      fun x ↦ if (Real.pi - a) / 2 ≤ x ∧ x ≤ (Real.pi + a) / 2 then V₀ else 0 := by
  rfl

@[simp]
theorem rectWellPotential_apply (a V₀ x : ℝ) :
    rectWellPotential a V₀ x =
      if (Real.pi - a) / 2 ≤ x ∧ x ≤ (Real.pi + a) / 2 then V₀ else 0 := by
  rfl

/-- The rectangular double-well potential mapped from `[0, π]` to `[-1, 1]` via the affine
change of variables `y = (π / 2) (x + 1)` (Section IV.A, lines 414–480). -/
noncomputable def rectWellRescaled (a V₀ x : ℝ) : ℝ :=
  rectWellPotential a V₀ ((Real.pi / 2) * (x + 1))

theorem rectWellRescaled_def (a V₀ : ℝ) :
    rectWellRescaled a V₀ = fun x ↦ rectWellPotential a V₀ ((Real.pi / 2) * (x + 1)) := by
  rfl

@[simp]
theorem rectWellRescaled_apply (a V₀ x : ℝ) :
    rectWellRescaled a V₀ x = rectWellPotential a V₀ ((Real.pi / 2) * (x + 1)) := by
  rfl

/-- The zero-energy barrier width `a(V₀) = π (1 - 1 / √(2 V₀))` as a function of barrier
height `V₀ > 1/2` (Eq. (25)). -/
noncomputable def rectWellBarrierWidth (V₀ : ℝ) : ℝ :=
  Real.pi * (1 - 1 / Real.sqrt (2 * V₀))

theorem rectWellBarrierWidth_def (V₀ : ℝ) :
    rectWellBarrierWidth V₀ = Real.pi * (1 - 1 / Real.sqrt (2 * V₀)) := by
  rfl

/-- The zero-energy barrier height `V₀(a) = π² / (2 (π - a)²)` as a function of barrier
width `a ∈ (0, π)` (Eq. (26)). -/
noncomputable def rectWellBarrierHeight (a : ℝ) : ℝ :=
  Real.pi ^ 2 / (2 * (Real.pi - a) ^ 2)

theorem rectWellBarrierHeight_def (a : ℝ) :
    rectWellBarrierHeight a = Real.pi ^ 2 / (2 * (Real.pi - a) ^ 2) := by
  rfl

/-- The exact even piecewise ground-state eigenfunction of `Ĥ_rect - V₀(a)` on `[0, π]`
at the zero-energy transition `E = V₀(a)` (`𝒦 = 0`, Section III.B, lines 392–398):
sine tails in the two wells matching a constant plateau `β` across the barrier. -/
noncomputable def rectWellGroundState (a β x : ℝ) : ℝ :=
  if x < (Real.pi - a) / 2 then
    β * Real.sin (Real.pi * x / (Real.pi - a))
  else if x ≤ (Real.pi + a) / 2 then
    β
  else
    β * Real.sin (Real.pi * (Real.pi - x) / (Real.pi - a))

theorem rectWellGroundState_def (a β : ℝ) :
    rectWellGroundState a β = fun x ↦
      if x < (Real.pi - a) / 2 then
        β * Real.sin (Real.pi * x / (Real.pi - a))
      else if x ≤ (Real.pi + a) / 2 then
        β
      else
        β * Real.sin (Real.pi * (Real.pi - x) / (Real.pi - a)) := by
  rfl

@[simp]
theorem rectWellGroundState_apply (a β x : ℝ) :
    rectWellGroundState a β x =
      if x < (Real.pi - a) / 2 then
        β * Real.sin (Real.pi * x / (Real.pi - a))
      else if x ≤ (Real.pi + a) / 2 then
        β
      else
        β * Real.sin (Real.pi * (Real.pi - x) / (Real.pi - a)) := by
  rfl

/-- The piecewise even trial eigenfunction of `Ĥ_rect` in the tunneling regime `E ≤ V₀`
(Eqs. (16)–(19) with the corrected even right-well branch `α sin(k (π - x))` on
`((π + a) / 2, π]`). -/
noncomputable def rectWellEvenTrial (a k K α β x : ℝ) : ℝ :=
  if x < (Real.pi - a) / 2 then
    α * Real.sin (k * x)
  else if x ≤ (Real.pi + a) / 2 then
    β * Real.cosh (K * (x - Real.pi / 2))
  else
    α * Real.sin (k * (Real.pi - x))

theorem rectWellEvenTrial_def (a k K α β : ℝ) :
    rectWellEvenTrial a k K α β = fun x ↦
      if x < (Real.pi - a) / 2 then
        α * Real.sin (k * x)
      else if x ≤ (Real.pi + a) / 2 then
        β * Real.cosh (K * (x - Real.pi / 2))
      else
        α * Real.sin (k * (Real.pi - x)) := by
  rfl

@[simp]
theorem rectWellEvenTrial_apply (a k K α β x : ℝ) :
    rectWellEvenTrial a k K α β x =
      if x < (Real.pi - a) / 2 then
        α * Real.sin (k * x)
      else if x ≤ (Real.pi + a) / 2 then
        β * Real.cosh (K * (x - Real.pi / 2))
      else
        α * Real.sin (k * (Real.pi - x)) := by
  rfl

/-- The piecewise even trial eigenfunction of `Ĥ_rect` in the above-barrier regime `E > V₀`,
obtained by replacing `cosh (K (x - π/2))` with `cos (K̃ (x - π/2))` (Section III.B,
line 364). -/
noncomputable def rectWellAboveBarrierTrial (a k K α β x : ℝ) : ℝ :=
  if x < (Real.pi - a) / 2 then
    α * Real.sin (k * x)
  else if x ≤ (Real.pi + a) / 2 then
    β * Real.cos (K * (x - Real.pi / 2))
  else
    α * Real.sin (k * (Real.pi - x))

theorem rectWellAboveBarrierTrial_def (a k K α β : ℝ) :
    rectWellAboveBarrierTrial a k K α β = fun x ↦
      if x < (Real.pi - a) / 2 then
        α * Real.sin (k * x)
      else if x ≤ (Real.pi + a) / 2 then
        β * Real.cos (K * (x - Real.pi / 2))
      else
        α * Real.sin (k * (Real.pi - x)) := by
  rfl

@[simp]
theorem rectWellAboveBarrierTrial_apply (a k K α β x : ℝ) :
    rectWellAboveBarrierTrial a k K α β x =
      if x < (Real.pi - a) / 2 then
        α * Real.sin (k * x)
      else if x ≤ (Real.pi + a) / 2 then
        β * Real.cos (K * (x - Real.pi / 2))
      else
        α * Real.sin (k * (Real.pi - x)) := by
  rfl

/-! ### Section IV: Neumann/Dirichlet Laplacians on `[-L, L]` and the Neumann cut -/

/-- The `n`-th eigenvalue `E_n = n² (π / (2 L))²` of the Neumann Laplacian `-Δ_𝒩` on
`[-L, L]` (`n = 0, 1, 2, ...`, Section IV.A, Remark 1). -/
noncomputable def neumannEigenvalue (L : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) ^ 2 * (Real.pi / (2 * L)) ^ 2

theorem neumannEigenvalue_def (L : ℝ) (n : ℕ) :
    neumannEigenvalue L n = (n : ℝ) ^ 2 * (Real.pi / (2 * L)) ^ 2 := by
  rfl

/-- The `n`-th `L²([-L, L])`-normalized eigenfunction of the Neumann Laplacian `-Δ_𝒩` on
`[-L, L]` (Section IV.A, Remark 1): `1 / √(2 L)` for `n = 0` and
`(1 / √L) cos ((n π / (2 L)) (x + L))` for `n ≥ 1`. -/
noncomputable def neumannEigenfunction (L : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  if n = 0 then
    1 / Real.sqrt (2 * L)
  else
    (1 / Real.sqrt L) * Real.cos ((n : ℝ) * Real.pi / (2 * L) * (x + L))

theorem neumannEigenfunction_def (L : ℝ) (n : ℕ) :
    neumannEigenfunction L n = fun x ↦
      if n = 0 then
        1 / Real.sqrt (2 * L)
      else
        (1 / Real.sqrt L) * Real.cos ((n : ℝ) * Real.pi / (2 * L) * (x + L)) := by
  rfl

@[simp]
theorem neumannEigenfunction_apply (L : ℝ) (n : ℕ) (x : ℝ) :
    neumannEigenfunction L n x =
      if n = 0 then
        1 / Real.sqrt (2 * L)
      else
        (1 / Real.sqrt L) * Real.cos ((n : ℝ) * Real.pi / (2 * L) * (x + L)) := by
  rfl

/-- The `n`-th positive eigenvalue `E_n = n² (π / (2 L))²` (`n ≥ 1`) of the Dirichlet
Laplacian `-Δ_𝒟` on `[-L, L]` (Section IV.A, Remark 2). -/
noncomputable def dirichletEigenvalue (L : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) ^ 2 * (Real.pi / (2 * L)) ^ 2

theorem dirichletEigenvalue_def (L : ℝ) (n : ℕ) :
    dirichletEigenvalue L n = (n : ℝ) ^ 2 * (Real.pi / (2 * L)) ^ 2 := by
  rfl

/-- The `n`-th `L²([-L, L])`-normalized eigenfunction `(1 / √L) sin ((n π / (2 L)) (x + L))`
(`n ≥ 1`) of the Dirichlet Laplacian `-Δ_𝒟` on `[-L, L]` (Section IV.A, Remark 2). -/
noncomputable def dirichletEigenfunction (L : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (1 / Real.sqrt L) * Real.sin ((n : ℝ) * Real.pi / (2 * L) * (x + L))

theorem dirichletEigenfunction_def (L : ℝ) (n : ℕ) :
    dirichletEigenfunction L n =
      fun x ↦ (1 / Real.sqrt L) * Real.sin ((n : ℝ) * Real.pi / (2 * L) * (x + L)) := by
  rfl

@[simp]
theorem dirichletEigenfunction_apply (L : ℝ) (n : ℕ) (x : ℝ) :
    dirichletEigenfunction L n x =
      (1 / Real.sqrt L) * Real.sin ((n : ℝ) * Real.pi / (2 * L) * (x + L)) := by
  rfl

/-- The half-width `L_cut(m, κ) = 1 - 2 Δ(m, κ)` of the contracted Neumann-cut interval
`[-1 + 2 Δ, 1 - 2 Δ]` (Section IV.C, lines 572–574). -/
noncomputable def neumannCutHalfWidth (m : ℕ) (κ : ℝ) : ℝ :=
  1 - 2 * boundaryDistance m κ

theorem neumannCutHalfWidth_def (m : ℕ) (κ : ℝ) :
    neumannCutHalfWidth m κ = 1 - 2 * boundaryDistance m κ := by
  rfl

/-- The `n`-th eigenvalue of the Neumann cut `-Δ_𝒩` on `[-1 + 2 Δ, 1 - 2 Δ]`
(Section IV.C, lines 572–597). -/
noncomputable def neumannCutEigenvalue (m : ℕ) (κ : ℝ) (n : ℕ) : ℝ :=
  neumannEigenvalue (neumannCutHalfWidth m κ) n

theorem neumannCutEigenvalue_def (m : ℕ) (κ : ℝ) (n : ℕ) :
    neumannCutEigenvalue m κ n = neumannEigenvalue (neumannCutHalfWidth m κ) n := by
  rfl

end Papers.arxiv_2104_11905
