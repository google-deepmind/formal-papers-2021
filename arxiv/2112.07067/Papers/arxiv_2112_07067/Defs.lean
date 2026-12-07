module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harish S. Bhat, Kevin Collins, Prachi
   Gupta, Christine M. Isborn, "Dynamic Learning of Correlation Potentials for a Time-Dependent
   Kohn-Sham System", arXiv:2112.07067 (v2), https://arxiv.org/abs/2112.07067. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Definitions for Discretized 1D/2D TDKS and TDSE Systems

Core mathematical objects for the spatially one-dimensional time-dependent Kohn-Sham (TDKS)
and two-dimensional time-dependent Schrödinger (TDSE) discretizations in
Bhat–Collins–Gupta–Isborn (`arXiv:2112.07067v2`, Sections 2 and Appendix A.1–A.2).

## Main declarations

- `electronDensity` / `discreteElectronDensity`: 1D electron density $n = 2|\phi|^2$.
- `softCoulombExt` / `softCoulombEE`: soft-Coulomb external and electron-electron potentials.
- `spatialGrid` / `interactionMatrix`: equispaced spatial grid $x_j = L_{\min} + j \Delta x$
  and symmetric quadrature interaction matrix $W_{j,j'}$.
- `discreteLaplacian` / `kineticOperator`: fourth-order finite-difference Laplacian $\Delta$
  and kinetic operator $\mathcal{K} = -\frac{1}{2}\Delta$.
- `discreteLaplacian2D` / `kineticOperator2D` / `kineticPropagatorTaylor4`: 2D Kronecker
  Laplacian $\Delta_2 = \Delta \otimes_K I + I \otimes_K \Delta$ and fourth-order Taylor
  kinetic propagator.
- `effectivePotentialVec` / `effectivePotentialDiag`: effective potential vector
  $\boldsymbol{v}$ and
  diagonal matrix $V$.
- `kineticPropagator` / `potentialPropagator` / `strangMatrix` / `tdksPropagator`:
  second-order Strang-split TDKS propagator $\boldsymbol{F}_{\Delta t}$.
- `effectiveMemoryPotentialVec` / `tdksMemoryPropagator`: two-step memory TDKS propagator.
- `splitReal` / `splitImag` / `joinComplex`: real/imaginary splitting $\boldsymbol{\phi} =
  \boldsymbol{\phi}^R + i\boldsymbol{\phi}^I$.

## Source correspondence

- `adjtdks.tex`, Section 2 (Eqs. (3)–(4), (7)–(8), (12)).
- `adjtdks.tex`, Appendix A.1–A.2 (Eqs. (19)–(23)).
-/

public section

namespace Papers.arxiv_2112_07067

open scoped Matrix Kronecker

/-- Continuous 1D electron density `n(x) = 2 |φ(x)|^2` generated from a Kohn-Sham orbital. -/
def electronDensity (φ : ℝ → ℂ) (x : ℝ) : ℝ :=
  2 * Complex.normSq (φ x)

theorem electronDensity_def (φ : ℝ → ℂ) (x : ℝ) :
    electronDensity φ x = 2 * Complex.normSq (φ x) := by
  unfold electronDensity; rfl

/-- Discrete 1D electron density vector `n_j = 2 |φ_j|^2` on a `(J + 1)`-point grid. -/
def discreteElectronDensity {J : ℕ} (φ : Fin (J + 1) → ℂ) (j : Fin (J + 1)) : ℝ :=
  2 * Complex.normSq (φ j)

theorem discreteElectronDensity_def {J : ℕ} (φ : Fin (J + 1) → ℂ) (j : Fin (J + 1)) :
    discreteElectronDensity φ j = 2 * Complex.normSq (φ j) := by
  unfold discreteElectronDensity; rfl

/-- Soft-Coulomb external nuclear potential `v^{ext}(x) = -((x + 10)^2 + 1)^{-1/2}`. -/
noncomputable def softCoulombExt (x : ℝ) : ℝ :=
  -(((x + 10) ^ 2 + 1) ^ (-(1 / 2 : ℝ)))

theorem softCoulombExt_def (x : ℝ) :
    softCoulombExt x = -(((x + 10) ^ 2 + 1) ^ (-(1 / 2 : ℝ))) := by
  unfold softCoulombExt; rfl

/-- Soft-Coulomb electron-electron interaction `W^{ee}(x', x) = ((x' - x)^2 + 1)^{-1/2}`. -/
noncomputable def softCoulombEE (x' x : ℝ) : ℝ :=
  (((x' - x) ^ 2 + 1) ^ (-(1 / 2 : ℝ)))

theorem softCoulombEE_def (x' x : ℝ) :
    softCoulombEE x' x = (((x' - x) ^ 2 + 1) ^ (-(1 / 2 : ℝ))) := by
  unfold softCoulombEE; rfl

/-- Equispaced spatial grid point `x_j = L_min + j * Δx` for `j ∈ {0, ..., J}`. -/
def spatialGrid {J : ℕ} (Lmin dx : ℝ) (j : Fin (J + 1)) : ℝ :=
  Lmin + (j : ℝ) * dx

@[simp]
theorem spatialGrid_apply {J : ℕ} (Lmin dx : ℝ) (j : Fin (J + 1)) :
    spatialGrid Lmin dx j = Lmin + (j : ℝ) * dx := by
  unfold spatialGrid; rfl

/-- Symmetric interaction matrix `W_{j,j'} = ((x_{j'} - x_j)^2 + 1)^{-1/2} * Δx`. -/
noncomputable def interactionMatrix {J : ℕ} (Lmin dx : ℝ) :
    Matrix (Fin (J + 1)) (Fin (J + 1)) ℝ :=
  Matrix.of fun j j' ↦ softCoulombEE (spatialGrid Lmin dx j') (spatialGrid Lmin dx j) * dx

@[simp]
theorem interactionMatrix_apply {J : ℕ} (Lmin dx : ℝ) (j j' : Fin (J + 1)) :
    interactionMatrix (J := J) Lmin dx j j' =
      softCoulombEE (spatialGrid Lmin dx j') (spatialGrid Lmin dx j) * dx := by
  unfold interactionMatrix; rfl

/-- Fourth-order finite-difference Laplacian matrix `Δ` on `(J + 1)` grid points with
stencil `(-1, 16, -30, 16, -1) / (12 * Δx^2)`. -/
noncomputable def discreteLaplacian (J : ℕ) (dx : ℝ) :
    Matrix (Fin (J + 1)) (Fin (J + 1)) ℝ :=
  Matrix.of fun j j' ↦
    let d : ℤ := (j : ℤ) - (j' : ℤ)
    (if d = 0 then (-30 : ℝ)
      else if d = 1 ∨ d = -1 then (16 : ℝ)
      else if d = 2 ∨ d = -2 then (-1 : ℝ)
      else 0) / (12 * dx ^ 2)

theorem discreteLaplacian_def (J : ℕ) (dx : ℝ) (j j' : Fin (J + 1)) :
    discreteLaplacian J dx j j' =
      (let d : ℤ := (j : ℤ) - (j' : ℤ)
       (if d = 0 then (-30 : ℝ)
         else if d = 1 ∨ d = -1 then (16 : ℝ)
         else if d = 2 ∨ d = -2 then (-1 : ℝ)
         else 0) / (12 * dx ^ 2)) := by
  unfold discreteLaplacian; rfl

/-- Spatially discretized kinetic operator `K = -(1/2) Δ`. -/
noncomputable def kineticOperator (J : ℕ) (dx : ℝ) :
    Matrix (Fin (J + 1)) (Fin (J + 1)) ℝ :=
  (-(1 / 2 : ℝ)) • discreteLaplacian J dx

@[simp]
theorem kineticOperator_apply (J : ℕ) (dx : ℝ) (j j' : Fin (J + 1)) :
    kineticOperator J dx j j' = -(1 / 2 : ℝ) * discreteLaplacian J dx j j' := by
  unfold kineticOperator; rfl

/-- Two-dimensional fourth-order discrete Laplacian `Δ_2 = Δ ⊗_K I + I ⊗_K Δ`. -/
noncomputable def discreteLaplacian2D (J : ℕ) (dx : ℝ) :
    Matrix (Fin (J + 1) × Fin (J + 1)) (Fin (J + 1) × Fin (J + 1)) ℝ :=
  discreteLaplacian J dx ⊗ₖ (1 : Matrix (Fin (J + 1)) (Fin (J + 1)) ℝ) +
    (1 : Matrix (Fin (J + 1)) (Fin (J + 1)) ℝ) ⊗ₖ discreteLaplacian J dx

theorem discreteLaplacian2D_def (J : ℕ) (dx : ℝ) :
    discreteLaplacian2D J dx =
      discreteLaplacian J dx ⊗ₖ (1 : Matrix (Fin (J + 1)) (Fin (J + 1)) ℝ) +
        (1 : Matrix (Fin (J + 1)) (Fin (J + 1)) ℝ) ⊗ₖ discreteLaplacian J dx := by
  unfold discreteLaplacian2D; rfl

/-- Two-dimensional discrete kinetic operator `K_2 = -(1/2) Δ_2`. -/
noncomputable def kineticOperator2D (J : ℕ) (dx : ℝ) :
    Matrix (Fin (J + 1) × Fin (J + 1)) (Fin (J + 1) × Fin (J + 1)) ℝ :=
  (-(1 / 2 : ℝ)) • discreteLaplacian2D J dx

theorem kineticOperator2D_def (J : ℕ) (dx : ℝ) :
    kineticOperator2D J dx = (-(1 / 2 : ℝ)) • discreteLaplacian2D J dx := by
  unfold kineticOperator2D; rfl

/-- Fourth-order series approximation `∑_{m=0}^4 (-i K Δt / 2)^m / m!` to the kinetic
propagator `exp(-i K Δt / 2)`. -/
noncomputable def kineticPropagatorTaylor4 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι ℝ) (dt : ℝ) : Matrix ι ι ℂ :=
  let A : Matrix ι ι ℂ := (-Complex.I * (dt / 2 : ℝ)) • K.map Complex.ofReal
  ∑ m ∈ Finset.range 5, ((Nat.factorial m : ℂ)⁻¹) • (A ^ m)

theorem kineticPropagatorTaylor4_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι ℝ) (dt : ℝ) :
    kineticPropagatorTaylor4 K dt =
      let A : Matrix ι ι ℂ := (-Complex.I * (dt / 2 : ℝ)) • K.map Complex.ofReal
      ∑ m ∈ Finset.range 5, ((Nat.factorial m : ℂ)⁻¹) • (A ^ m) := by
  unfold kineticPropagatorTaylor4; rfl

/-- Effective potential vector `v(φ, v^C)_q = v^{ext}(x_q) + ∑_s W_{q,s} w_s |φ_s|^2 + v^C_q`
for pointwise correlation potential values `v^C`. -/
noncomputable def effectivePotentialVec {J : ℕ} (Lmin dx : ℝ) (w : Fin (J + 1) → ℝ)
    (φ : Fin (J + 1) → ℂ) (vC : Fin (J + 1) → ℝ) (q : Fin (J + 1)) : ℝ :=
  softCoulombExt (spatialGrid Lmin dx q) +
    (∑ s : Fin (J + 1), interactionMatrix (J := J) Lmin dx q s * (Complex.normSq (φ s) * w s)) +
    vC q

@[simp]
theorem effectivePotentialVec_apply {J : ℕ} (Lmin dx : ℝ) (w : Fin (J + 1) → ℝ)
    (φ : Fin (J + 1) → ℂ) (vC : Fin (J + 1) → ℝ) (q : Fin (J + 1)) :
    effectivePotentialVec Lmin dx w φ vC q =
      softCoulombExt (spatialGrid Lmin dx q) +
        (∑ s : Fin (J + 1),
          interactionMatrix (J := J) Lmin dx q s * (Complex.normSq (φ s) * w s)) +
        vC q := by
  unfold effectivePotentialVec; rfl

/-- Effective diagonal potential matrix `V(φ, v^C) = diag(v(φ, v^C))` over `ℂ`. -/
noncomputable def effectivePotentialDiag {J : ℕ} (Lmin dx : ℝ) (w : Fin (J + 1) → ℝ)
    (φ : Fin (J + 1) → ℂ) (vC : Fin (J + 1) → ℝ) :
    Matrix (Fin (J + 1)) (Fin (J + 1)) ℂ :=
  Matrix.diagonal fun q ↦ (effectivePotentialVec Lmin dx w φ vC q : ℂ)

theorem effectivePotentialDiag_def {J : ℕ} (Lmin dx : ℝ) (w : Fin (J + 1) → ℝ)
    (φ : Fin (J + 1) → ℂ) (vC : Fin (J + 1) → ℝ) :
    effectivePotentialDiag Lmin dx w φ vC =
      Matrix.diagonal fun q ↦ (effectivePotentialVec Lmin dx w φ vC q : ℂ) := by
  unfold effectivePotentialDiag; rfl

/-- Kinetic half-step propagator matrix `P_K = exp(-i K Δt / 2)`. -/
noncomputable def kineticPropagator {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι ℝ) (dt : ℝ) : Matrix ι ι ℂ :=
  NormedSpace.exp ((-Complex.I * (dt / 2 : ℝ)) • K.map Complex.ofReal)

theorem kineticPropagator_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι ℝ) (dt : ℝ) :
    kineticPropagator K dt =
      NormedSpace.exp ((-Complex.I * (dt / 2 : ℝ)) • K.map Complex.ofReal) := by
  unfold kineticPropagator; rfl

/-- Diagonal potential propagator matrix `exp(-i V Δt)` for a real potential vector `v`. -/
noncomputable def potentialPropagator {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → ℝ) (dt : ℝ) : Matrix ι ι ℂ :=
  NormedSpace.exp ((-Complex.I * (dt : ℂ)) • Matrix.diagonal fun q ↦ (v q : ℂ))

theorem potentialPropagator_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → ℝ) (dt : ℝ) :
    potentialPropagator v dt =
      NormedSpace.exp ((-Complex.I * (dt : ℂ)) • Matrix.diagonal fun q ↦ (v q : ℂ)) := by
  unfold potentialPropagator; rfl

/-- Second-order Strang splitting matrix `P_K exp(-i V Δt) P_K`. -/
noncomputable def strangMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι ℝ) (v : ι → ℝ) (dt : ℝ) : Matrix ι ι ℂ :=
  kineticPropagator K dt * potentialPropagator v dt * kineticPropagator K dt

theorem strangMatrix_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι ℝ) (v : ι → ℝ) (dt : ℝ) :
    strangMatrix K v dt =
      kineticPropagator K dt * potentialPropagator v dt * kineticPropagator K dt := by
  unfold strangMatrix; rfl

/-- Discrete-time TDKS propagator `F_{Δt}(φ, v^C) = P_K exp(-i V(φ, v^C) Δt) P_K φ`
for pointwise correlation potential `v^C`. -/
noncomputable def tdksPropagator {J : ℕ} (Lmin dx dt : ℝ) (w : Fin (J + 1) → ℝ)
    (φ : Fin (J + 1) → ℂ) (vC : Fin (J + 1) → ℝ) : Fin (J + 1) → ℂ :=
  strangMatrix (kineticOperator J dx) (effectivePotentialVec Lmin dx w φ vC) dt *ᵥ φ

theorem tdksPropagator_def {J : ℕ} (Lmin dx dt : ℝ) (w : Fin (J + 1) → ℝ)
    (φ : Fin (J + 1) → ℂ) (vC : Fin (J + 1) → ℝ) :
    tdksPropagator Lmin dx dt w φ vC =
      strangMatrix (kineticOperator J dx) (effectivePotentialVec Lmin dx w φ vC) dt *ᵥ φ := by
  unfold tdksPropagator; rfl

/-- Two-step memory TDKS propagator `F_{Δt}(φ, φ'; θ)` using correlation potential model
`v^C(φ, φ'; θ)`. -/
noncomputable def tdksMemoryPropagator {J : ℕ} {Θ : Type*} (Lmin dx dt : ℝ) (w : Fin (J + 1) → ℝ)
    (vCModel : (Fin (J + 1) → ℂ) → (Fin (J + 1) → ℂ) → Θ → Fin (J + 1) → ℝ)
    (φ φ' : Fin (J + 1) → ℂ) (θ : Θ) : Fin (J + 1) → ℂ :=
  tdksPropagator Lmin dx dt w φ (vCModel φ φ' θ)

theorem tdksMemoryPropagator_def {J : ℕ} {Θ : Type*} (Lmin dx dt : ℝ) (w : Fin (J + 1) → ℝ)
    (vCModel : (Fin (J + 1) → ℂ) → (Fin (J + 1) → ℂ) → Θ → Fin (J + 1) → ℝ)
    (φ φ' : Fin (J + 1) → ℂ) (θ : Θ) :
    tdksMemoryPropagator Lmin dx dt w vCModel φ φ' θ =
      tdksPropagator Lmin dx dt w φ (vCModel φ φ' θ) := by
  unfold tdksMemoryPropagator; rfl

/-- Real part vector `φ^R` of a complex state vector `φ`. -/
def splitReal {ι : Type*} (φ : ι → ℂ) (j : ι) : ℝ := (φ j).re

@[simp]
theorem splitReal_apply {ι : Type*} (φ : ι → ℂ) (j : ι) :
    splitReal φ j = (φ j).re := by
  unfold splitReal; rfl

/-- Imaginary part vector `φ^I` of a complex state vector `φ`. -/
def splitImag {ι : Type*} (φ : ι → ℂ) (j : ι) : ℝ := (φ j).im

@[simp]
theorem splitImag_apply {ι : Type*} (φ : ι → ℂ) (j : ι) :
    splitImag φ j = (φ j).im := by
  unfold splitImag; rfl

/-- Reconstruct complex state vector `φ^R + i φ^I` from real and imaginary parts. -/
def joinComplex {ι : Type*} (φR φI : ι → ℝ) (j : ι) : ℂ :=
  ⟨φR j, φI j⟩

@[simp]
theorem joinComplex_apply {ι : Type*} (φR φI : ι → ℝ) (j : ι) :
    joinComplex φR φI j = ⟨φR j, φI j⟩ := by
  unfold joinComplex; rfl

@[simp]
theorem joinComplex_splitReal_splitImag {ι : Type*} (φ : ι → ℂ) :
    joinComplex (splitReal φ) (splitImag φ) = φ := by
  ext j
  simp

@[simp]
theorem splitReal_joinComplex {ι : Type*} (φR φI : ι → ℝ) :
    splitReal (joinComplex φR φI) = φR := by
  ext j; simp

@[simp]
theorem splitImag_joinComplex {ι : Type*} (φR φI : ι → ℝ) :
    splitImag (joinComplex φR φI) = φI := by
  ext j; simp

end Papers.arxiv_2112_07067
