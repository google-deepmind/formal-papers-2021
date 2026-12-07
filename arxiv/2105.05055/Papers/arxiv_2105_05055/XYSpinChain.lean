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

public import Papers.arxiv_2105_05055.ModeThermalFidelity
public import TauCeti.LinearAlgebra.Matrix.Pauli
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Periodic Quantum XY Spin Chain, Bogoliubov Dispersion, and Critical Gaps

This module formalizes the periodic quantum XY spin-chain Hamiltonian, spin-chain parity symmetry,
positive- and negative-parity momentum grids for even chain length $N = 2m$, Bogoliubov
quasiparticle dispersion and angles, single-mode positive-parity diagonalization, sector
ground-state energies, and the Ising symmetry-breaking and dynamical gaps from Section 2
(``) and Section 5.1 (``) of Białończyk, Gómez-Ruiz, and del Campo,
*Uhlmann Fidelity and Fidelity Susceptibility for Integrable Spin Chains at Finite Temperature:
Exact Results*, New J. Phys. 23, 093033 (2021) (`arXiv:2105.05055v2`).

## Main declarations

* `Papers.arxiv_2105_05055.pauliX`, `Papers.arxiv_2105_05055.pauliY`,
  `Papers.arxiv_2105_05055.pauliZ`, `Papers.arxiv_2105_05055.spinChainParity`,
  `Papers.arxiv_2105_05055.xySpinHamiltonian`: single-qubit Pauli matrices defined via
  `TauCeti.pauli`, the $N$-spin parity operator $P = \bigotimes_i \sigma_i^z$, and the periodic XY
  spin-chain Hamiltonian $H(\gamma, g)$, together with Hermiticity and parity commutation
  (`commute_xySpinHamiltonian_spinChainParity`).
* `Papers.arxiv_2105_05055.posMomentum`, `Papers.arxiv_2105_05055.FullPosMomentumIdx`,
  `Papers.arxiv_2105_05055.fullPosMomentum`, `Papers.arxiv_2105_05055.negMomentum`,
  `Papers.arxiv_2105_05055.NegModeIdx`, `Papers.arxiv_2105_05055.FullNegMomentumIdx`,
  `Papers.arxiv_2105_05055.fullNegMomentum`: positive- and negative-parity momentum grids for
  even system size $N = 2m$.
* `Papers.arxiv_2105_05055.xyModeEnergy`, `Papers.arxiv_2105_05055.xyBogoliubovAngle`,
  `Papers.arxiv_2105_05055.xyBoundaryEnergyZero`, `Papers.arxiv_2105_05055.xyBoundaryEnergyPi`,
  `Papers.arxiv_2105_05055.fullNegModeEnergy`: quasiparticle dispersion $\epsilon_k(\gamma, g)$,
  canonical Bogoliubov angle $\vartheta_k(\gamma, g)$, and boundary mode energies $\epsilon_0,
  \epsilon_\pi$.
* `Papers.arxiv_2105_05055.xyModeHamiltonianPosBlock`,
  `Papers.arxiv_2105_05055.bogoliubovGroundVec`,
  `Papers.arxiv_2105_05055.bogoliubovExcitedVec`: $2 \times 2$ positive-parity mode Hamiltonian
  block and its Bogoliubov eigenbasis diagonalization.
* `Papers.arxiv_2105_05055.posGroundEnergy`, `Papers.arxiv_2105_05055.negGroundEnergy`,
  `Papers.arxiv_2105_05055.isingSymmetryGap`, `Papers.arxiv_2105_05055.isingDynamicalGap`:
  sector ground-state energies, closed-form critical symmetry-breaking gap
  $\Delta(1) = 2 \tan(\pi / (4N))$, critical derivative $\Delta'_c = \Delta(1)/2 + 1 \to 1$,
  smoothness `contDiff_isingSymmetryGap`, and dynamical gap.

## Source correspondence

* Section 1 & Section 2 (``, ``): `pauliX`, `pauliY`,
  `pauliZ`, `spinChainParity`, `xySpinHamiltonian`, `isHermitian_xySpinHamiltonian`,
  `commute_xySpinHamiltonian_spinChainParity`.
* Section 2 (``, ``, ``,
  ``, ``, ``,
  ``, ``): `posMomentum`,
  `fullPosMomentum`, `negMomentum`, `fullNegMomentum`, `xyModeEnergy`, `xyBogoliubovAngle`,
  `xyBoundaryEnergyZero`, `xyBoundaryEnergyPi`, `xyModeHamiltonianPosBlock`,
  `bogoliubovGroundVec`, `bogoliubovExcitedVec`, `posGroundEnergy`, `negGroundEnergy`,
  `isingSymmetryGap`, `isingSymmetryGap_one`, `isingDynamicalGap`, `isingDynamicalGap_one`.
* Section 5.1 (``): `hasDerivAt_isingSymmetryGap_one`, `deriv_isingSymmetryGap_one`,
  `tendsto_deriv_isingSymmetryGap_one`, `contDiff_isingSymmetryGap`.

## Formalization Notes

None in this module.
-/

public section
noncomputable section

open Filter
open scoped ComplexOrder Kronecker Matrix Topology

namespace Papers.arxiv_2105_05055

/-! ### 1. Pauli Matrices, Spin-Chain Parity Operator, and XY Spin Hamiltonian -/

section PauliAndSpinChain

/-- Single-qubit Pauli-$X$ matrix $\sigma^x$ on `Fin 2`, defined via `TauCeti.pauli ![1, 0, 0]`. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli ![1, 0, 0]

/-- Definitional expansion of `pauliX` in terms of `TauCeti.pauli`. -/
theorem pauliX_def : pauliX = TauCeti.pauli ![1, 0, 0] := by rfl

@[simp, grind =]
theorem pauliX_apply (i j : Fin 2) : pauliX i j = if i = j then 0 else 1 := by
  fin_cases i <;> fin_cases j <;> simp [pauliX_def, TauCeti.pauli_apply]

/-- Single-qubit Pauli-$Y$ matrix $\sigma^y$ on `Fin 2`, defined via `TauCeti.pauli ![0, 1, 0]`. -/
def pauliY : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli ![0, 1, 0]

/-- Definitional expansion of `pauliY` in terms of `TauCeti.pauli`. -/
theorem pauliY_def : pauliY = TauCeti.pauli ![0, 1, 0] := by rfl

@[simp, grind =]
theorem pauliY_apply (i j : Fin 2) :
    pauliY i j = if i = j then 0 else if i = 0 then -Complex.I else Complex.I := by
  fin_cases i <;> fin_cases j <;> simp [pauliY_def, TauCeti.pauli_apply]

/-- Single-qubit Pauli-$Z$ matrix $\sigma^z$ on `Fin 2`, defined via `TauCeti.pauli ![0, 0, 1]`. -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli ![0, 0, 1]

/-- Definitional expansion of `pauliZ` in terms of `TauCeti.pauli`. -/
theorem pauliZ_def : pauliZ = TauCeti.pauli ![0, 0, 1] := by rfl

@[simp, grind =]
theorem pauliZ_apply (i j : Fin 2) :
    pauliZ i j = if i = j then (if i = 0 then 1 else -1) else 0 := by
  fin_cases i <;> fin_cases j <;> simp [pauliZ_def, TauCeti.pauli_apply]

/-- Diagonal representation of `pauliZ`. -/
theorem pauliZ_eq_diagonal :
    pauliZ = Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then (1 : ℂ) else -1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- `pauliX` is Hermitian. -/
theorem isHermitian_pauliX : pauliX.IsHermitian := TauCeti.isHermitian_pauli ![1, 0, 0]

/-- `pauliY` is Hermitian. -/
theorem isHermitian_pauliY : pauliY.IsHermitian := TauCeti.isHermitian_pauli ![0, 1, 0]

/-- `pauliZ` is Hermitian. -/
theorem isHermitian_pauliZ : pauliZ.IsHermitian := TauCeti.isHermitian_pauli ![0, 0, 1]

@[simp]
theorem pauliX_mul_self : pauliX * pauliX = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

@[simp]
theorem pauliY_mul_self : pauliY * pauliY = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

@[simp]
theorem pauliZ_mul_self : pauliZ * pauliZ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

@[simp]
theorem trace_pauliX : pauliX.trace = 0 := TauCeti.trace_pauli ![1, 0, 0]

@[simp]
theorem trace_pauliY : pauliY.trace = 0 := TauCeti.trace_pauli ![0, 1, 0]

@[simp]
theorem trace_pauliZ : pauliZ.trace = 0 := TauCeti.trace_pauli ![0, 0, 1]

/-- Anticommutation $\sigma^z \sigma^x = -\sigma^x \sigma^z$. -/
theorem pauliZ_mul_pauliX : pauliZ * pauliX = -(pauliX * pauliZ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Anticommutation $\sigma^z \sigma^y = -\sigma^y \sigma^z$. -/
theorem pauliZ_mul_pauliY : pauliZ * pauliY = -(pauliY * pauliZ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The $N$-spin parity operator $P = \bigotimes_{i \in \mathrm{Fin}\,N} \sigma_i^z$. -/
def spinChainParity (N : ℕ) : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ :=
  Matrix.piKronecker (fun _ : Fin N ↦ pauliZ)

/-- Definitional expansion of `spinChainParity`. -/
theorem spinChainParity_def (N : ℕ) :
    spinChainParity N = Matrix.piKronecker (fun _ : Fin N ↦ pauliZ) := by rfl

/-- `spinChainParity N` is diagonal with entries $\prod_i (\sigma^z)_{x_i, x_i}$. -/
theorem spinChainParity_eq_diagonal (N : ℕ) :
    spinChainParity N =
      Matrix.diagonal fun x : Fin N → Fin 2 ↦ ∏ i : Fin N, if x i = 0 then (1 : ℂ) else -1 := by
  ext x y; by_cases h : x = y
  · subst h; simp [spinChainParity_def, Matrix.piKronecker_apply]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    rw [spinChainParity_def, Matrix.piKronecker_apply, Matrix.diagonal_apply_ne _ h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

@[simp, grind =]
theorem spinChainParity_apply (N : ℕ) (x y : Fin N → Fin 2) :
    spinChainParity N x y =
      if x = y then ∏ i : Fin N, (if x i = 0 then (1 : ℂ) else -1) else 0 := by
  rw [spinChainParity_eq_diagonal]; by_cases h : x = y <;> simp [Matrix.diagonal, h]

/-- `spinChainParity N` is Hermitian. -/
theorem isHermitian_spinChainParity (N : ℕ) : (spinChainParity N).IsHermitian :=
  Matrix.IsHermitian.piKronecker fun _ ↦ isHermitian_pauliZ

/-- `spinChainParity N` is an involution: $P^2 = I$. -/
@[simp]
theorem spinChainParity_mul_self (N : ℕ) :
    spinChainParity N * spinChainParity N = 1 := by
  rw [spinChainParity_def, Matrix.piKronecker_mul]
  simpa only [pauliZ_mul_self] using (Matrix.piKronecker_one :
    Matrix.piKronecker (fun _ : Fin N ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1)

/-- Every diagonal entry of `spinChainParity N` lies in `{1, -1}`. -/
theorem spinChainParity_diag_mem (N : ℕ) (x : Fin N → Fin 2) :
    spinChainParity N x x ∈ ({(1 : ℂ), -1} : Set ℂ) := by
  simp only [spinChainParity_apply, ↓reduceIte]
  let f : Fin N → ℂ := fun i ↦ if x i = 0 then 1 else -1
  refine Finset.univ.prod_induction f (fun z ↦ z ∈ ({(1 : ℂ), -1} : Set ℂ))
    (fun {a b} ha hb ↦ ?_) (Or.inl rfl) fun i _ ↦ ?_
  · rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp
  · dsimp only [f]; split_ifs <;> simp

/-- The periodic quantum XY spin-chain Hamiltonian $H(\gamma, g)$ on $N$ qubits with periodic
index shift `i + 1` in `Fin N`. -/
def xySpinHamiltonian (N : ℕ) [NeZero N] (γ g : ℝ) :
    Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ :=
  -∑ i : Fin N, (((1 + γ) / 2 : ℝ) : ℂ) •
      (Matrix.subsystemLift (α := fun _ ↦ Fin 2) i pauliX *
        Matrix.subsystemLift (α := fun _ ↦ Fin 2) (i + 1) pauliX) -
    ∑ i : Fin N, (((1 - γ) / 2 : ℝ) : ℂ) •
      (Matrix.subsystemLift (α := fun _ ↦ Fin 2) i pauliY *
        Matrix.subsystemLift (α := fun _ ↦ Fin 2) (i + 1) pauliY) -
    (g : ℂ) • ∑ i : Fin N, Matrix.subsystemLift (α := fun _ ↦ Fin 2) i pauliZ

/-- Definitional expansion of `xySpinHamiltonian`. -/
theorem xySpinHamiltonian_def (N : ℕ) [NeZero N] (γ g : ℝ) :
    xySpinHamiltonian N γ g =
      -∑ i : Fin N, (((1 + γ) / 2 : ℝ) : ℂ) •
          (Matrix.subsystemLift (α := fun _ ↦ Fin 2) i pauliX *
            Matrix.subsystemLift (α := fun _ ↦ Fin 2) (i + 1) pauliX) -
        ∑ i : Fin N, (((1 - γ) / 2 : ℝ) : ℂ) •
          (Matrix.subsystemLift (α := fun _ ↦ Fin 2) i pauliY *
            Matrix.subsystemLift (α := fun _ ↦ Fin 2) (i + 1) pauliY) -
        (g : ℂ) • ∑ i : Fin N, Matrix.subsystemLift (α := fun _ ↦ Fin 2) i pauliZ := by rfl

private lemma isHermitian_subsystemLift_mul_self_pair {N : ℕ} (A : Matrix (Fin 2) (Fin 2) ℂ)
    (hA : A.IsHermitian) (i j : Fin N) :
    (Matrix.subsystemLift (α := fun _ ↦ Fin 2) i A *
      Matrix.subsystemLift (α := fun _ ↦ Fin 2) j A).IsHermitian := by
  by_cases hij : i = j
  · subst hij; rw [← Matrix.subsystemLift_mul]
    exact Matrix.IsHermitian.subsystemLift i
      (by rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, hA.eq])
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, ← Matrix.subsystemLift_conjTranspose,
      ← Matrix.subsystemLift_conjTranspose, hA.eq,
      (Matrix.commute_subsystemLift_of_ne (α := fun _ ↦ Fin 2) hij A A).eq]

/-- `xySpinHamiltonian N γ g` is Hermitian. -/
theorem isHermitian_xySpinHamiltonian (N : ℕ) [NeZero N] (γ g : ℝ) :
    (xySpinHamiltonian N γ g).IsHermitian := by
  rw [xySpinHamiltonian_def, Matrix.IsHermitian, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_sub, Matrix.conjTranspose_neg, Matrix.conjTranspose_smul,
    Complex.star_def, Complex.conj_ofReal]
  have hterm (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : A.IsHermitian) (c : ℝ) :
      (∑ i : Fin N, (c : ℂ) • (Matrix.subsystemLift (α := fun _ ↦ Fin 2) i A *
        Matrix.subsystemLift (α := fun _ ↦ Fin 2) (i + 1) A))ᴴ =
      ∑ i : Fin N, (c : ℂ) • (Matrix.subsystemLift (α := fun _ ↦ Fin 2) i A *
        Matrix.subsystemLift (α := fun _ ↦ Fin 2) (i + 1) A) := by
    rw [Matrix.conjTranspose_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
        (isHermitian_subsystemLift_mul_self_pair A hA i (i + 1)).eq]
  have hz : (∑ i : Fin N, Matrix.subsystemLift (α := fun _ ↦ Fin 2) i pauliZ)ᴴ =
      ∑ i : Fin N, Matrix.subsystemLift (α := fun _ ↦ Fin 2) i pauliZ := by
    rw [Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (Matrix.IsHermitian.subsystemLift i isHermitian_pauliZ).eq
  rw [hterm pauliX isHermitian_pauliX, hterm pauliY isHermitian_pauliY, hz]

private lemma sitePerm_spinChainParity_mul {N : ℕ} (i : Fin N) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    spinChainParity N * Matrix.subsystemLift (α := fun _ ↦ Fin 2) i A =
      Matrix.submatrix (Matrix.piKronecker (fun _ : {j : Fin N // j ≠ i} ↦ pauliZ) ⊗ₖ
          (pauliZ * A))
        (Matrix.piSplitRight i (fun _ ↦ Fin 2)) (Matrix.piSplitRight i (fun _ ↦ Fin 2)) := by
  have hsite : Matrix.sitePerm i
      (spinChainParity N * Matrix.subsystemLift (α := fun _ ↦ Fin 2) i A) =
      Matrix.piKronecker (fun _ : {j : Fin N // j ≠ i} ↦ pauliZ) ⊗ₖ (pauliZ * A) := by
    rw [Matrix.sitePerm_mul, spinChainParity_def, Matrix.sitePerm_piKronecker,
      Matrix.sitePerm_subsystemLift_self, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  simpa [Matrix.sitePerm_def] using congrArg (fun M ↦ M.submatrix
    (Matrix.piSplitRight i (fun _ ↦ Fin 2)) (Matrix.piSplitRight i (fun _ ↦ Fin 2))) hsite

private lemma sitePerm_subsystemLift_mul_parity {N : ℕ} (i : Fin N)
    (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.subsystemLift (α := fun _ ↦ Fin 2) i A * spinChainParity N =
      Matrix.submatrix (Matrix.piKronecker (fun _ : {j : Fin N // j ≠ i} ↦ pauliZ) ⊗ₖ
          (A * pauliZ))
        (Matrix.piSplitRight i (fun _ ↦ Fin 2)) (Matrix.piSplitRight i (fun _ ↦ Fin 2)) := by
  have hsite : Matrix.sitePerm i
      (Matrix.subsystemLift (α := fun _ ↦ Fin 2) i A * spinChainParity N) =
      Matrix.piKronecker (fun _ : {j : Fin N // j ≠ i} ↦ pauliZ) ⊗ₖ (A * pauliZ) := by
    rw [Matrix.sitePerm_mul, spinChainParity_def, Matrix.sitePerm_piKronecker,
      Matrix.sitePerm_subsystemLift_self, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  simpa [Matrix.sitePerm_def] using congrArg (fun M ↦ M.submatrix
    (Matrix.piSplitRight i (fun _ ↦ Fin 2)) (Matrix.piSplitRight i (fun _ ↦ Fin 2))) hsite

private lemma commute_pair_spinChainParity {N : ℕ} {A : Matrix (Fin 2) (Fin 2) ℂ}
    (hanti : pauliZ * A = -(A * pauliZ)) (i j : Fin N) :
    Commute (Matrix.subsystemLift (α := fun _ ↦ Fin 2) i A *
      Matrix.subsystemLift (α := fun _ ↦ Fin 2) j A) (spinChainParity N) := by
  have hswap (k : Fin N) :
      Matrix.subsystemLift (α := fun _ ↦ Fin 2) k A * spinChainParity N =
        -(spinChainParity N * Matrix.subsystemLift (α := fun _ ↦ Fin 2) k A) := by
    rw [sitePerm_spinChainParity_mul, sitePerm_subsystemLift_mul_parity, hanti]
    ext a b; simp [Matrix.kroneckerMap_apply]
  rw [Commute, SemiconjBy]
  calc (Matrix.subsystemLift (α := fun _ ↦ Fin 2) i A *
        Matrix.subsystemLift (α := fun _ ↦ Fin 2) j A) * spinChainParity N
      = -((Matrix.subsystemLift (α := fun _ ↦ Fin 2) i A * spinChainParity N) *
          Matrix.subsystemLift (α := fun _ ↦ Fin 2) j A) := by
          rw [Matrix.mul_assoc, hswap j, Matrix.mul_neg, Matrix.mul_assoc]
    _ = spinChainParity N * (Matrix.subsystemLift (α := fun _ ↦ Fin 2) i A *
          Matrix.subsystemLift (α := fun _ ↦ Fin 2) j A) := by
          rw [hswap i, neg_mul, neg_neg, Matrix.mul_assoc]

/-- The periodic XY Hamiltonian `xySpinHamiltonian N γ g` commutes with `spinChainParity N`. -/
theorem commute_xySpinHamiltonian_spinChainParity (N : ℕ) [NeZero N] (γ g : ℝ) :
    Commute (xySpinHamiltonian N γ g) (spinChainParity N) := by
  rw [xySpinHamiltonian_def]
  have hx := Commute.sum_left Finset.univ (fun i : Fin N ↦ (((1 + γ) / 2 : ℝ) : ℂ) •
      (Matrix.subsystemLift (α := fun _ ↦ Fin 2) i pauliX *
        Matrix.subsystemLift (α := fun _ ↦ Fin 2) (i + 1) pauliX))
    (spinChainParity N) fun i _ ↦
      (commute_pair_spinChainParity pauliZ_mul_pauliX i (i + 1)).smul_left _
  have hy := Commute.sum_left Finset.univ (fun i : Fin N ↦ (((1 - γ) / 2 : ℝ) : ℂ) •
      (Matrix.subsystemLift (α := fun _ ↦ Fin 2) i pauliY *
        Matrix.subsystemLift (α := fun _ ↦ Fin 2) (i + 1) pauliY))
    (spinChainParity N) fun i _ ↦
      (commute_pair_spinChainParity pauliZ_mul_pauliY i (i + 1)).smul_left _
  have hz := Commute.sum_left Finset.univ
    (fun i : Fin N ↦ Matrix.subsystemLift (α := fun _ ↦ Fin 2) i pauliZ) (spinChainParity N)
    fun i _ ↦ by rw [Commute, SemiconjBy, sitePerm_spinChainParity_mul,
      sitePerm_subsystemLift_mul_parity]
  exact ((hx.neg_left.sub_left hy).sub_left (hz.smul_left _))

end PauliAndSpinChain

/-! ### 2. Positive and Negative Parity Momentum Grids for Even $N = 2m$ -/

section Momenta

/-- Positive-parity positive momenta $\mathbf{k}^+ = \{(2j + 1)\pi / (2m)\}_{j \in \mathrm{Fin}\,m}$
for even chain length $N = 2m$. -/
def posMomentum (m : ℕ) (j : Fin m) : ℝ := ((2 * (j : ℝ) + 1) * Real.pi) / (2 * (m : ℝ))

/-- Definitional expansion of `posMomentum`. -/
theorem posMomentum_def (m : ℕ) (j : Fin m) :
    posMomentum m j = ((2 * (j : ℝ) + 1) * Real.pi) / (2 * (m : ℝ)) := by rfl

/-- Index type for the full signed positive-parity momentum set
$\mathbf{K}^+ = \mathbf{k}^+ \cup (-\mathbf{k}^+)$. -/
abbrev FullPosMomentumIdx (m : ℕ) : Type := Fin m ⊕ Fin m

/-- Full signed positive-parity momentum map $\mathbf{K}^+$. -/
def fullPosMomentum (m : ℕ) : FullPosMomentumIdx m → ℝ
  | Sum.inl j => posMomentum m j
  | Sum.inr j => -posMomentum m j

/-- Expresses `fullPosMomentum m` via `Sum.elim`. -/
theorem fullPosMomentum_def (m : ℕ) :
    fullPosMomentum m = Sum.elim (posMomentum m) (fun j ↦ -posMomentum m j) := by
  funext k; rcases k with j | j <;> rfl

@[simp, grind =]
theorem fullPosMomentum_apply_inl (m : ℕ) (j : Fin m) :
    fullPosMomentum m (Sum.inl j) = posMomentum m j := by rfl

@[simp, grind =]
theorem fullPosMomentum_apply_inr (m : ℕ) (j : Fin m) :
    fullPosMomentum m (Sum.inr j) = -posMomentum m j := by rfl

/-- Negative-parity interior positive momenta
$\mathbf{k}^- = \{2(j + 1)\pi / (2m)\}_{j \in \mathrm{Fin}\,(m - 1)}$. -/
def negMomentum (m : ℕ) (j : Fin (m - 1)) : ℝ :=
  (2 * ((j : ℝ) + 1) * Real.pi) / (2 * (m : ℝ))

/-- Definitional expansion of `negMomentum`. -/
theorem negMomentum_def (m : ℕ) (j : Fin (m - 1)) :
    negMomentum m j = (2 * ((j : ℝ) + 1) * Real.pi) / (2 * (m : ℝ)) := by rfl

/-- Mode index type for $\mathbf{k}^- \cup \{0, \pi\}$ (`false` represents $0$, `true` represents
$\pi$). -/
abbrev NegModeIdx (m : ℕ) : Type := Fin (m - 1) ⊕ Bool

/-- Index type for the full signed negative-parity momentum set
$\mathbf{K}^- = \mathbf{k}^- \cup (-\mathbf{k}^-) \cup \{0, \pi\}$. -/
abbrev FullNegMomentumIdx (m : ℕ) : Type := (Fin (m - 1) ⊕ Fin (m - 1)) ⊕ Bool

/-- Full signed negative-parity momentum map $\mathbf{K}^-$. -/
def fullNegMomentum (m : ℕ) : FullNegMomentumIdx m → ℝ
  | Sum.inl (Sum.inl j) => negMomentum m j
  | Sum.inl (Sum.inr j) => -negMomentum m j
  | Sum.inr false => 0
  | Sum.inr true => Real.pi

/-- Expresses `fullNegMomentum m` via `Sum.elim`. -/
theorem fullNegMomentum_def (m : ℕ) :
    fullNegMomentum m =
      Sum.elim (Sum.elim (negMomentum m) (fun j ↦ -negMomentum m j))
        (fun b ↦ if b then Real.pi else 0) := by
  funext k; rcases k with (j | j) | (_ | _) <;> rfl

@[simp, grind =]
theorem fullNegMomentum_apply_inl_inl (m : ℕ) (j : Fin (m - 1)) :
    fullNegMomentum m (Sum.inl (Sum.inl j)) = negMomentum m j := by rfl

@[simp, grind =]
theorem fullNegMomentum_apply_inl_inr (m : ℕ) (j : Fin (m - 1)) :
    fullNegMomentum m (Sum.inl (Sum.inr j)) = -negMomentum m j := by rfl

@[simp, grind =]
theorem fullNegMomentum_apply_inr_false (m : ℕ) :
    fullNegMomentum m (Sum.inr false) = 0 := by rfl

@[simp, grind =]
theorem fullNegMomentum_apply_inr_true (m : ℕ) :
    fullNegMomentum m (Sum.inr true) = Real.pi := by rfl

/-- Reflection symmetry of positive-parity momenta under `Fin.rev`. -/
theorem posMomentum_rev (m : ℕ) (j : Fin m) :
    posMomentum m (Fin.rev j) = Real.pi - posMomentum m j := by
  have hj : (j : ℕ) < m := j.isLt
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrev : ((Fin.rev j : ℕ) : ℝ) = (m : ℝ) - 1 - (j : ℝ) := by
    rw [Fin.val_rev, Nat.cast_sub (by omega)]; push_cast; ring
  rw [posMomentum_def, posMomentum_def, hrev]; field_simp; ring

/-- Reflection symmetry of negative-parity interior momenta under `Fin.rev`. -/
theorem negMomentum_rev (m : ℕ) (j : Fin (m - 1)) :
    negMomentum m (Fin.rev j) = Real.pi - negMomentum m j := by
  have hj : (j : ℕ) < m - 1 := j.isLt
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrev : ((Fin.rev j : ℕ) : ℝ) = (m : ℝ) - 2 - (j : ℝ) := by
    rw [Fin.val_rev, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  rw [negMomentum_def, negMomentum_def, hrev]; field_simp; ring

/-- Every positive-parity momentum is strictly positive. -/
theorem posMomentum_pos (m : ℕ) (j : Fin m) : 0 < posMomentum m j := by
  rw [posMomentum_def]; have hm : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt j.isLt)
  positivity

/-- Every positive-parity momentum lies strictly below $\pi$. -/
theorem posMomentum_lt_pi (m : ℕ) (j : Fin m) : posMomentum m j < Real.pi := by
  rw [posMomentum_def]; have hm : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt j.isLt)
  have hlt : (j : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast j.isLt
  rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos]

/-- Every positive-parity momentum lies strictly inside $(0, \pi)$. -/
theorem posMomentum_mem_Ioo (m : ℕ) (j : Fin m) : posMomentum m j ∈ Set.Ioo 0 Real.pi :=
  ⟨posMomentum_pos m j, posMomentum_lt_pi m j⟩

/-- Every negative-parity interior momentum is strictly positive. -/
theorem negMomentum_pos (m : ℕ) (j : Fin (m - 1)) : 0 < negMomentum m j := by
  have hj : (j : ℕ) < m - 1 := j.isLt; rw [negMomentum_def]
  have hm : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega); positivity

/-- Every negative-parity interior momentum lies strictly below $\pi$. -/
theorem negMomentum_lt_pi (m : ℕ) (j : Fin (m - 1)) : negMomentum m j < Real.pi := by
  have hj : (j : ℕ) < m - 1 := j.isLt; rw [negMomentum_def]
  have hm : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlt : (j : ℝ) + 1 < (m : ℝ) := by exact_mod_cast (by omega : j.1 + 1 < m)
  rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos]

/-- Every negative-parity interior momentum lies strictly inside $(0, \pi)$. -/
theorem negMomentum_mem_Ioo (m : ℕ) (j : Fin (m - 1)) : negMomentum m j ∈ Set.Ioo 0 Real.pi :=
  ⟨negMomentum_pos m j, negMomentum_lt_pi m j⟩

end Momenta

/-! ### 3. Quasiparticle Dispersion, Bogoliubov Angles, Ground Energies, and Critical Gaps -/

section DispersionAndBogoliubov

/-- Quasiparticle dispersion $\epsilon_k(\gamma, g) = \sqrt{(g - \cos k)^2 + (\gamma \sin k)^2}$. -/
def xyModeEnergy (γ g k : ℝ) : ℝ := Real.sqrt ((g - Real.cos k) ^ 2 + (γ * Real.sin k) ^ 2)

/-- Definitional expansion of `xyModeEnergy`. -/
theorem xyModeEnergy_def (γ g k : ℝ) :
    xyModeEnergy γ g k = Real.sqrt ((g - Real.cos k) ^ 2 + (γ * Real.sin k) ^ 2) := by rfl

/-- `xyModeEnergy γ g k` is nonnegative. -/
theorem xyModeEnergy_nonneg (γ g k : ℝ) : 0 ≤ xyModeEnergy γ g k := Real.sqrt_nonneg _

/-- Squared quasiparticle dispersion identity. -/
theorem xyModeEnergy_sq (γ g k : ℝ) :
    xyModeEnergy γ g k ^ 2 = (g - Real.cos k) ^ 2 + (γ * Real.sin k) ^ 2 :=
  Real.sq_sqrt (by positivity)

@[simp]
theorem xyModeEnergy_neg (γ g k : ℝ) : xyModeEnergy γ g (-k) = xyModeEnergy γ g k := by
  rw [xyModeEnergy_def, xyModeEnergy_def, Real.cos_neg, Real.sin_neg]; ring_nf

/-- Field-and-momentum reflection symmetry $\epsilon_{\pi - k}(\gamma, -g) = \epsilon_k(\gamma, g)$.
-/
theorem xyModeEnergy_pi_sub (γ g k : ℝ) :
    xyModeEnergy γ (-g) (Real.pi - k) = xyModeEnergy γ g k := by
  rw [xyModeEnergy_def, xyModeEnergy_def, Real.cos_pi_sub, Real.sin_pi_sub]; congr 1; ring

/-- Whenever $\gamma \ne 0$ and $k \in (0, \pi)$, the quasiparticle energy $\epsilon_k(\gamma, g)$
is strictly positive for all $g \in \mathbb{R}$. -/
theorem xyModeEnergy_pos_of_mem_Ioo {γ k : ℝ} (hγ : γ ≠ 0) (hk : k ∈ Set.Ioo 0 Real.pi) (g : ℝ) :
    0 < xyModeEnergy γ g k := by
  rw [xyModeEnergy_def]
  have hsin : 0 < Real.sin k := Real.sin_pos_of_pos_of_lt_pi hk.1 hk.2
  have hmul : (γ * Real.sin k) ^ 2 > 0 := sq_pos_of_ne_zero (mul_ne_zero hγ hsin.ne')
  exact Real.sqrt_pos.mpr (by nlinarith [sq_nonneg (g - Real.cos k)])

/-- At $(\gamma, g) = (1, 1)$ and for $k \in [0, 2\pi]$, $\epsilon_k(1, 1) = 2 \sin(k / 2)$. -/
theorem xyModeEnergy_one_one {k : ℝ} (hk0 : 0 ≤ k) (hk2pi : k ≤ 2 * Real.pi) :
    xyModeEnergy 1 1 k = 2 * Real.sin (k / 2) := by
  have hid : (1 - Real.cos k) ^ 2 + (1 * Real.sin k) ^ 2 = 4 * ((1 - Real.cos k) / 2) := by
    have hcs := Real.cos_sq_add_sin_sq k
    linarith [show (1 - Real.cos k) ^ 2 + (1 * Real.sin k) ^ 2 =
      2 - 2 * Real.cos k + (Real.cos k ^ 2 + Real.sin k ^ 2 - 1) by ring]
  rw [xyModeEnergy_def, hid, Real.sqrt_mul (by norm_num),
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
    Real.sin_half_eq_sqrt hk0 hk2pi]

/-- Canonical Bogoliubov angle $\vartheta_k(\gamma, g) = \arg((g - \cos k) + \mathrm{i} \gamma
\sin k)$, satisfying $\epsilon_k \cos\vartheta_k = g - \cos k$ and
$\epsilon_k \sin\vartheta_k = \gamma \sin k$ for all real parameters. -/
def xyBogoliubovAngle (γ g k : ℝ) : ℝ :=
  Complex.arg ⟨g - Real.cos k, γ * Real.sin k⟩

/-- Definitional expansion of `xyBogoliubovAngle`. -/
theorem xyBogoliubovAngle_def (γ g k : ℝ) :
    xyBogoliubovAngle γ g k = Complex.arg ⟨g - Real.cos k, γ * Real.sin k⟩ := by rfl

/-- Unconditional cosine Bogoliubov relation $\cos\vartheta_k \cdot \epsilon_k = g - \cos k$. -/
theorem cos_xyBogoliubovAngle_mul_xyModeEnergy (γ g k : ℝ) :
    Real.cos (xyBogoliubovAngle γ g k) * xyModeEnergy γ g k = g - Real.cos k := by
  let z : ℂ := ⟨g - Real.cos k, γ * Real.sin k⟩
  have hnorm : ‖z‖ = xyModeEnergy γ g k := by
    rw [Complex.norm_def, Complex.normSq_apply, xyModeEnergy_def]; simp only [z, ← sq]
  rw [xyBogoliubovAngle_def, mul_comm, ← hnorm]
  exact Complex.norm_mul_cos_arg z

/-- Unconditional sine Bogoliubov relation $\sin\vartheta_k \cdot \epsilon_k = \gamma \sin k$. -/
theorem sin_xyBogoliubovAngle_mul_xyModeEnergy (γ g k : ℝ) :
    Real.sin (xyBogoliubovAngle γ g k) * xyModeEnergy γ g k = γ * Real.sin k := by
  let z : ℂ := ⟨g - Real.cos k, γ * Real.sin k⟩
  have hnorm : ‖z‖ = xyModeEnergy γ g k := by
    rw [Complex.norm_def, Complex.normSq_apply, xyModeEnergy_def]; simp only [z, ← sq]
  rw [xyBogoliubovAngle_def, mul_comm, ← hnorm]
  exact Complex.norm_mul_sin_arg z

/-- Ratio form of $\cos\vartheta_k$ whenever $\epsilon_k(\gamma, g) \ne 0$. -/
theorem cos_xyBogoliubovAngle_of_ne_zero {γ g k : ℝ} (hε : xyModeEnergy γ g k ≠ 0) :
    Real.cos (xyBogoliubovAngle γ g k) = (g - Real.cos k) / xyModeEnergy γ g k :=
  eq_div_of_mul_eq hε (cos_xyBogoliubovAngle_mul_xyModeEnergy γ g k)

/-- Ratio form of $\sin\vartheta_k$ whenever $\epsilon_k(\gamma, g) \ne 0$. -/
theorem sin_xyBogoliubovAngle_of_ne_zero {γ g k : ℝ} (hε : xyModeEnergy γ g k ≠ 0) :
    Real.sin (xyBogoliubovAngle γ g k) = (γ * Real.sin k) / xyModeEnergy γ g k :=
  eq_div_of_mul_eq hε (sin_xyBogoliubovAngle_mul_xyModeEnergy γ g k)

/-- Existence of a Bogoliubov angle $\vartheta \in \mathbb{R}$ satisfying the dispersion relations.
-/
theorem exists_bogoliubovAngle (γ g k : ℝ) :
    ∃ ϑ : ℝ,
      Real.cos ϑ * xyModeEnergy γ g k = g - Real.cos k ∧
      Real.sin ϑ * xyModeEnergy γ g k = γ * Real.sin k :=
  ⟨xyBogoliubovAngle γ g k, cos_xyBogoliubovAngle_mul_xyModeEnergy γ g k,
    sin_xyBogoliubovAngle_mul_xyModeEnergy γ g k⟩

/-- Boundary mode energy $\epsilon_0(g) = g - 1$ at momentum $k = 0$. -/
def xyBoundaryEnergyZero (g : ℝ) : ℝ := g - 1

/-- Definitional expansion of `xyBoundaryEnergyZero`. -/
theorem xyBoundaryEnergyZero_def (g : ℝ) : xyBoundaryEnergyZero g = g - 1 := by rfl

/-- Boundary mode energy $\epsilon_\pi(g) = g + 1$ at momentum $k = \pi$. -/
def xyBoundaryEnergyPi (g : ℝ) : ℝ := g + 1

/-- Definitional expansion of `xyBoundaryEnergyPi`. -/
theorem xyBoundaryEnergyPi_def (g : ℝ) : xyBoundaryEnergyPi g = g + 1 := by rfl

/-- Field negation swaps $\epsilon_0(-g) = -\epsilon_\pi(g)$. -/
theorem xyBoundaryEnergyZero_neg (g : ℝ) :
    xyBoundaryEnergyZero (-g) = -xyBoundaryEnergyPi g := by
  rw [xyBoundaryEnergyZero_def, xyBoundaryEnergyPi_def]; ring

/-- Field negation swaps $\epsilon_\pi(-g) = -\epsilon_0(g)$. -/
theorem xyBoundaryEnergyPi_neg (g : ℝ) :
    xyBoundaryEnergyPi (-g) = -xyBoundaryEnergyZero g := by
  rw [xyBoundaryEnergyZero_def, xyBoundaryEnergyPi_def]; ring

/-- Signed-momentum excitation energies across $\mathbf{K}^-$. -/
def fullNegModeEnergy (m : ℕ) (γ g : ℝ) : FullNegMomentumIdx m → ℝ
  | Sum.inl (Sum.inl j) => xyModeEnergy γ g (negMomentum m j)
  | Sum.inl (Sum.inr j) => xyModeEnergy γ g (negMomentum m j)
  | Sum.inr false => xyBoundaryEnergyZero g
  | Sum.inr true => xyBoundaryEnergyPi g

/-- Expresses `fullNegModeEnergy` via `Sum.elim`. -/
theorem fullNegModeEnergy_def (m : ℕ) (γ g : ℝ) :
    fullNegModeEnergy m γ g =
      Sum.elim (Sum.elim (fun j ↦ xyModeEnergy γ g (negMomentum m j))
          (fun j ↦ xyModeEnergy γ g (negMomentum m j)))
        (fun b ↦ if b then xyBoundaryEnergyPi g else xyBoundaryEnergyZero g) := by
  funext k; rcases k with (j | j) | (_ | _) <;> rfl

@[simp, grind =]
theorem fullNegModeEnergy_apply_inl_inl (m : ℕ) (γ g : ℝ) (j : Fin (m - 1)) :
    fullNegModeEnergy m γ g (Sum.inl (Sum.inl j)) = xyModeEnergy γ g (negMomentum m j) := by rfl

@[simp, grind =]
theorem fullNegModeEnergy_apply_inl_inr (m : ℕ) (γ g : ℝ) (j : Fin (m - 1)) :
    fullNegModeEnergy m γ g (Sum.inl (Sum.inr j)) = xyModeEnergy γ g (negMomentum m j) := by rfl

@[simp, grind =]
theorem fullNegModeEnergy_apply_inr_false (m : ℕ) (γ g : ℝ) :
    fullNegModeEnergy m γ g (Sum.inr false) = xyBoundaryEnergyZero g := by rfl

@[simp, grind =]
theorem fullNegModeEnergy_apply_inr_true (m : ℕ) (γ g : ℝ) :
    fullNegModeEnergy m γ g (Sum.inr true) = xyBoundaryEnergyPi g := by rfl

/-- The $2 \times 2$ positive-parity mode Hamiltonian block
$H_k^{(p)}(\gamma, g) = 2 \begin{pmatrix} \cos k - g & \gamma \sin k \\ \gamma \sin k & g - \cos k
\end{pmatrix}$. -/
def xyModeHamiltonianPosBlock (γ g k : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    if i = 0 then
      if j = 0 then ((2 * (Real.cos k - g) : ℝ) : ℂ) else ((2 * (γ * Real.sin k) : ℝ) : ℂ)
    else
      if j = 0 then ((2 * (γ * Real.sin k) : ℝ) : ℂ) else ((2 * (g - Real.cos k) : ℝ) : ℂ)

/-- Definitional expansion of `xyModeHamiltonianPosBlock`. -/
theorem xyModeHamiltonianPosBlock_def (γ g k : ℝ) :
    xyModeHamiltonianPosBlock γ g k = Matrix.of fun i j ↦
      if i = 0 then
        if j = 0 then ((2 * (Real.cos k - g) : ℝ) : ℂ) else ((2 * (γ * Real.sin k) : ℝ) : ℂ)
      else
        if j = 0 then ((2 * (γ * Real.sin k) : ℝ) : ℂ) else ((2 * (g - Real.cos k) : ℝ) : ℂ) := by
  rfl

@[simp, grind =]
theorem xyModeHamiltonianPosBlock_apply (γ g k : ℝ) (i j : Fin 2) :
    xyModeHamiltonianPosBlock γ g k i j =
      if i = 0 then
        if j = 0 then ((2 * (Real.cos k - g) : ℝ) : ℂ) else ((2 * (γ * Real.sin k) : ℝ) : ℂ)
      else
        if j = 0 then ((2 * (γ * Real.sin k) : ℝ) : ℂ) else ((2 * (g - Real.cos k) : ℝ) : ℂ) := by
  rfl

/-- Expresses `xyModeHamiltonianPosBlock γ g k` as
`(2 : ℂ) • modeTracelessBlock (g - cos k) (γ sin k)`. -/
theorem xyModeHamiltonianPosBlock_eq_modeTracelessBlock (γ g k : ℝ) :
    xyModeHamiltonianPosBlock γ g k =
      (2 : ℂ) • modeTracelessBlock (g - Real.cos k) (γ * Real.sin k) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte,
      xyModeHamiltonianPosBlock_apply, Matrix.smul_apply, smul_eq_mul,
      modeTracelessBlock_apply_zero_zero, modeTracelessBlock_apply_zero_one,
      modeTracelessBlock_apply_one_zero, modeTracelessBlock_apply_one_one] <;>
    push_cast <;> ring

/-- Expresses `xyModeHamiltonianPosBlock γ g k` in terms of `xyModeEnergy` and `xyBogoliubovAngle`.
-/
theorem xyModeHamiltonianPosBlock_eq_bogoliubov_modeTracelessBlock (γ g k : ℝ) :
    xyModeHamiltonianPosBlock γ g k =
      (2 : ℂ) • modeTracelessBlock
        (xyModeEnergy γ g k * Real.cos (xyBogoliubovAngle γ g k))
        (xyModeEnergy γ g k * Real.sin (xyBogoliubovAngle γ g k)) := by
  rw [xyModeHamiltonianPosBlock_eq_modeTracelessBlock,
    mul_comm (xyModeEnergy γ g k) (Real.cos _), cos_xyBogoliubovAngle_mul_xyModeEnergy,
    mul_comm (xyModeEnergy γ g k) (Real.sin _), sin_xyBogoliubovAngle_mul_xyModeEnergy]

/-- `xyModeHamiltonianPosBlock γ g k` is Hermitian. -/
theorem isHermitian_xyModeHamiltonianPosBlock (γ g k : ℝ) :
    (xyModeHamiltonianPosBlock γ g k).IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [-Complex.ofReal_cos, -Complex.ofReal_sin, -Complex.ofReal_mul, -Complex.ofReal_sub]

@[simp]
theorem trace_xyModeHamiltonianPosBlock (γ g k : ℝ) :
    (xyModeHamiltonianPosBlock γ g k).trace = 0 := by
  rw [xyModeHamiltonianPosBlock_eq_modeTracelessBlock, Matrix.trace_smul, trace_modeTracelessBlock,
    smul_zero]

/-- Bogoliubov ground-state pair vector $(\cos(\vartheta/2), -\sin(\vartheta/2))^T$. -/
def bogoliubovGroundVec (ϑ : ℝ) : Fin 2 → ℂ :=
  fun i ↦ if i = 0 then (Real.cos (ϑ / 2) : ℂ) else (-Real.sin (ϑ / 2) : ℂ)

/-- Definitional expansion of `bogoliubovGroundVec`. -/
theorem bogoliubovGroundVec_def (ϑ : ℝ) : bogoliubovGroundVec ϑ =
    fun i ↦ if i = 0 then (Real.cos (ϑ / 2) : ℂ) else (-Real.sin (ϑ / 2) : ℂ) := by rfl

@[simp, grind =]
theorem bogoliubovGroundVec_apply (ϑ : ℝ) (i : Fin 2) : bogoliubovGroundVec ϑ i =
    if i = 0 then (Real.cos (ϑ / 2) : ℂ) else (-Real.sin (ϑ / 2) : ℂ) := by rfl

/-- Bogoliubov excited pair vector $(\sin(\vartheta/2), \cos(\vartheta/2))^T$. -/
def bogoliubovExcitedVec (ϑ : ℝ) : Fin 2 → ℂ :=
  fun i ↦ if i = 0 then (Real.sin (ϑ / 2) : ℂ) else (Real.cos (ϑ / 2) : ℂ)

/-- Definitional expansion of `bogoliubovExcitedVec`. -/
theorem bogoliubovExcitedVec_def (ϑ : ℝ) : bogoliubovExcitedVec ϑ =
    fun i ↦ if i = 0 then (Real.sin (ϑ / 2) : ℂ) else (Real.cos (ϑ / 2) : ℂ) := by rfl

@[simp, grind =]
theorem bogoliubovExcitedVec_apply (ϑ : ℝ) (i : Fin 2) : bogoliubovExcitedVec ϑ i =
    if i = 0 then (Real.sin (ϑ / 2) : ℂ) else (Real.cos (ϑ / 2) : ℂ) := by rfl

/-- Unit-norm identity $\langle v_g(\vartheta), v_g(\vartheta) \rangle = 1$ for
`bogoliubovGroundVec`. -/
theorem bogoliubovGroundVec_dotProduct_self (ϑ : ℝ) :
    star (bogoliubovGroundVec ϑ) ⬝ᵥ bogoliubovGroundVec ϑ = 1 := by
  simp only [Matrix.vec2_dotProduct, Fin.isValue, Pi.star_apply, bogoliubovGroundVec_apply,
    ↓reduceIte, Complex.star_def, Complex.conj_ofReal, one_ne_zero, map_neg, mul_neg, neg_mul,
    neg_neg]
  norm_cast
  linarith [Real.cos_sq_add_sin_sq (ϑ / 2), sq (Real.cos (ϑ / 2)), sq (Real.sin (ϑ / 2))]

/-- Unit-norm identity $\langle v_e(\vartheta), v_e(\vartheta) \rangle = 1$ for
`bogoliubovExcitedVec`. -/
theorem bogoliubovExcitedVec_dotProduct_self (ϑ : ℝ) :
    star (bogoliubovExcitedVec ϑ) ⬝ᵥ bogoliubovExcitedVec ϑ = 1 := by
  simp only [Matrix.vec2_dotProduct, Fin.isValue, Pi.star_apply, bogoliubovExcitedVec_apply,
    ↓reduceIte, Complex.star_def, Complex.conj_ofReal, one_ne_zero]
  norm_cast
  linarith [Real.sin_sq_add_cos_sq (ϑ / 2), sq (Real.sin (ϑ / 2)), sq (Real.cos (ϑ / 2))]

/-- Orthogonality $\langle v_g(\vartheta), v_e(\vartheta) \rangle = 0$ between
`bogoliubovGroundVec` and `bogoliubovExcitedVec`. -/
theorem bogoliubovGroundVec_dotProduct_excitedVec (ϑ : ℝ) :
    star (bogoliubovGroundVec ϑ) ⬝ᵥ bogoliubovExcitedVec ϑ = 0 := by
  simp only [Matrix.vec2_dotProduct, Fin.isValue, Pi.star_apply, bogoliubovGroundVec_apply,
    ↓reduceIte, Complex.star_def, Complex.conj_ofReal, bogoliubovExcitedVec_apply, one_ne_zero,
    map_neg, neg_mul]
  norm_cast
  ring

private lemma bogoliubov_cos_sub (ϑ : ℝ) :
    Real.cos ϑ * Real.cos (ϑ / 2) + Real.sin ϑ * Real.sin (ϑ / 2) = Real.cos (ϑ / 2) := by
  rw [← Real.cos_sub, show ϑ - ϑ / 2 = ϑ / 2 by ring]

private lemma bogoliubov_sin_sub (ϑ : ℝ) :
    Real.sin ϑ * Real.cos (ϑ / 2) - Real.cos ϑ * Real.sin (ϑ / 2) = Real.sin (ϑ / 2) := by
  rw [← Real.sin_sub, show ϑ - ϑ / 2 = ϑ / 2 by ring]

/-- Bogoliubov ground-state eigenvector identity for `xyModeHamiltonianPosBlock` with eigenvalue
$-2 \epsilon_k(\gamma, g)$. -/
theorem xyModeHamiltonianPosBlock_mulVec_bogoliubovGroundVec {γ g k ϑ : ℝ}
    (hcos : Real.cos ϑ * xyModeEnergy γ g k = g - Real.cos k)
    (hsin : Real.sin ϑ * xyModeEnergy γ g k = γ * Real.sin k) :
    xyModeHamiltonianPosBlock γ g k *ᵥ bogoliubovGroundVec ϑ =
      ((-2 * xyModeEnergy γ g k : ℝ) : ℂ) • bogoliubovGroundVec ϑ := by
  have hc : Real.cos k - g = -(Real.cos ϑ * xyModeEnergy γ g k) := by linarith
  ext i; fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.mulVec, Matrix.vec2_dotProduct,
      xyModeHamiltonianPosBlock_apply, bogoliubovGroundVec_apply, one_ne_zero, ↓reduceIte,
      Pi.smul_apply, smul_eq_mul, neg_mul, mul_neg]
    norm_cast
    rw [hc, ← hsin]; linear_combination -2 * xyModeEnergy γ g k * bogoliubov_cos_sub ϑ
  · simp only [Fin.mk_one, Fin.isValue, Matrix.mulVec, Matrix.vec2_dotProduct,
      xyModeHamiltonianPosBlock_apply, bogoliubovGroundVec_apply, one_ne_zero, ↓reduceIte,
      Pi.smul_apply, smul_eq_mul, neg_mul, mul_neg]
    norm_cast
    rw [← hcos, ← hsin]; linear_combination 2 * xyModeEnergy γ g k * bogoliubov_sin_sub ϑ

/-- Bogoliubov excited-state eigenvector identity for `xyModeHamiltonianPosBlock` with eigenvalue
$2 \epsilon_k(\gamma, g)$. -/
theorem xyModeHamiltonianPosBlock_mulVec_bogoliubovExcitedVec {γ g k ϑ : ℝ}
    (hcos : Real.cos ϑ * xyModeEnergy γ g k = g - Real.cos k)
    (hsin : Real.sin ϑ * xyModeEnergy γ g k = γ * Real.sin k) :
    xyModeHamiltonianPosBlock γ g k *ᵥ bogoliubovExcitedVec ϑ =
      ((2 * xyModeEnergy γ g k : ℝ) : ℂ) • bogoliubovExcitedVec ϑ := by
  have hc : Real.cos k - g = -(Real.cos ϑ * xyModeEnergy γ g k) := by linarith
  ext i; fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.mulVec, Matrix.vec2_dotProduct,
      xyModeHamiltonianPosBlock_apply, bogoliubovExcitedVec_apply, one_ne_zero, ↓reduceIte,
      Pi.smul_apply, smul_eq_mul]
    norm_cast
    rw [hc, ← hsin]; linear_combination 2 * xyModeEnergy γ g k * bogoliubov_sin_sub ϑ
  · simp only [Fin.mk_one, Fin.isValue, Matrix.mulVec, Matrix.vec2_dotProduct,
      xyModeHamiltonianPosBlock_apply, bogoliubovExcitedVec_apply, one_ne_zero, ↓reduceIte,
      Pi.smul_apply, smul_eq_mul]
    norm_cast
    rw [← hcos, ← hsin]; linear_combination 2 * xyModeEnergy γ g k * bogoliubov_cos_sub ϑ

/-- Ground-state energy in the positive-parity subspace
$E_0^+(\gamma, g) = -2 \sum_{k \in \mathbf{k}^+} \epsilon_k(\gamma, g)$. -/
def posGroundEnergy (m : ℕ) (γ g : ℝ) : ℝ :=
  -2 * ∑ j : Fin m, xyModeEnergy γ g (posMomentum m j)

/-- Definitional expansion of `posGroundEnergy`. -/
theorem posGroundEnergy_def (m : ℕ) (γ g : ℝ) :
    posGroundEnergy m γ g = -2 * ∑ j : Fin m, xyModeEnergy γ g (posMomentum m j) := by rfl

/-- Ground-state energy in the negative-parity subspace
$E_0^-(\gamma, g) = -2 \sum_{k \in \mathbf{k}^-} \epsilon_k(\gamma, g) - 2$. -/
def negGroundEnergy (m : ℕ) (γ g : ℝ) : ℝ :=
  -2 * ∑ j : Fin (m - 1), xyModeEnergy γ g (negMomentum m j) - 2

/-- Definitional expansion of `negGroundEnergy`. -/
theorem negGroundEnergy_def (m : ℕ) (γ g : ℝ) :
    negGroundEnergy m γ g =
      -2 * ∑ j : Fin (m - 1), xyModeEnergy γ g (negMomentum m j) - 2 := by rfl

/-- Field-reversal invariance $E_0^+(\gamma, -g) = E_0^+(\gamma, g)$. -/
theorem posGroundEnergy_neg_field (m : ℕ) (γ g : ℝ) :
    posGroundEnergy m γ (-g) = posGroundEnergy m γ g := by
  rw [posGroundEnergy_def, posGroundEnergy_def]
  congr 1
  exact Fintype.sum_equiv Fin.revPerm _ _ fun j ↦ by
    rw [Fin.revPerm_apply, posMomentum_rev, ← xyModeEnergy_pi_sub, neg_neg]

/-- Field-reversal invariance $E_0^-(\gamma, -g) = E_0^-(\gamma, g)$. -/
theorem negGroundEnergy_neg_field (m : ℕ) (γ g : ℝ) :
    negGroundEnergy m γ (-g) = negGroundEnergy m γ g := by
  rw [negGroundEnergy_def, negGroundEnergy_def]
  congr 2
  exact Fintype.sum_equiv Fin.revPerm _ _ fun j ↦ by
    rw [Fin.revPerm_apply, negMomentum_rev, ← xyModeEnergy_pi_sub, neg_neg]

/-- Symmetry-breaking energy gap $\Delta(g) = E_0^-(1, g) - E_0^+(1, g)$ in the transverse-field
Ising model ($\gamma = 1$) at system size $N = 2m$. -/
def isingSymmetryGap (m : ℕ) (g : ℝ) : ℝ := negGroundEnergy m 1 g - posGroundEnergy m 1 g

/-- Definitional expansion of `isingSymmetryGap`. -/
theorem isingSymmetryGap_def (m : ℕ) (g : ℝ) :
    isingSymmetryGap m g = negGroundEnergy m 1 g - posGroundEnergy m 1 g := by rfl

/-- Field-reversal symmetry $\Delta(-g) = \Delta(g)$ of `isingSymmetryGap`. -/
theorem isingSymmetryGap_neg_field (m : ℕ) (g : ℝ) :
    isingSymmetryGap m (-g) = isingSymmetryGap m g := by
  rw [isingSymmetryGap_def, isingSymmetryGap_def, negGroundEnergy_neg_field,
    posGroundEnergy_neg_field]

/-- Smoothness (`ContDiff ℝ 2`) of `isingSymmetryGap m` on all of `ℝ`. -/
theorem contDiff_isingSymmetryGap (m : ℕ) : ContDiff ℝ 2 (isingSymmetryGap m) := by
  have hmode {k : ℝ} (hk : k ∈ Set.Ioo 0 Real.pi) : ContDiff ℝ 2 (fun g ↦ xyModeEnergy 1 g k) := by
    have hsin : 0 < Real.sin k := Real.sin_pos_of_pos_of_lt_pi hk.1 hk.2
    have hinner : ContDiff ℝ 2 (fun g : ℝ ↦ (g - Real.cos k) ^ 2 + (1 * Real.sin k) ^ 2) := by
      fun_prop
    exact hinner.sqrt fun g ↦
      (by nlinarith [sq_nonneg (g - Real.cos k), sq_pos_of_pos hsin] :
        0 < (g - Real.cos k) ^ 2 + (1 * Real.sin k) ^ 2).ne'
  have hpos : ContDiff ℝ 2 (posGroundEnergy m 1) := by
    rw [funext (posGroundEnergy_def m 1)]
    exact contDiff_const.mul (ContDiff.sum fun j _ ↦ hmode (posMomentum_mem_Ioo m j))
  have hneg : ContDiff ℝ 2 (negGroundEnergy m 1) := by
    rw [funext (negGroundEnergy_def m 1)]
    exact (contDiff_const.mul (ContDiff.sum fun j _ ↦ hmode (negMomentum_mem_Ioo m j))).sub
      contDiff_const
  rw [funext (isingSymmetryGap_def m)]
  exact hneg.sub hpos

private lemma one_sub_cos_eq_two_sin_sq_half (x : ℝ) :
    1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 := by
  have hcos := Real.cos_two_mul (x / 2); have hcs := Real.cos_sq_add_sin_sq (x / 2)
  rw [show 2 * (x / 2) = x by ring] at hcos; linarith

private lemma sqrt_two_div_two_mul_self : Real.sqrt 2 / 2 * (Real.sqrt 2 / 2) = 1 / 2 := by
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  calc _ = (Real.sqrt 2 * Real.sqrt 2) / 4 := by ring
    _ = 1 / 2 := by rw [h2]; norm_num

private lemma sin_alpha_pos {m : ℕ} (hm : 0 < m) : 0 < Real.sin (Real.pi / (4 * (m : ℝ))) := by
  have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
  calc Real.pi / (4 * (m : ℝ)) ≤ Real.pi / 4 :=
        div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by linarith)
    _ < Real.pi := by linarith [Real.pi_pos]

private lemma sum_sin_posMomentum {m : ℕ} (hm : 0 < m) :
    ∑ j : Fin m, Real.sin (posMomentum m j / 2) =
      1 / (2 * Real.sin (Real.pi / (4 * (m : ℝ)))) := by
  let α : ℝ := Real.pi / (4 * (m : ℝ))
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hsin_pos : 0 < Real.sin α := sin_alpha_pos hm
  have htele := Real.sin_mul_sum_sin m (2 * α) α
  have hsum_eq : ∑ j : Fin m, Real.sin (posMomentum m j / 2) =
      ∑ j ∈ Finset.range m, Real.sin (2 * α * (j : ℝ) + α) := by
    simp_rw [posMomentum_def]
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦
      Real.sin (((2 * (j : ℝ) + 1) * Real.pi) / (2 * (m : ℝ)) / 2))]
    exact Finset.sum_congr rfl fun j _ ↦ by congr 1; dsimp only [α]; field_simp; ring
  have ha2 : 2 * α / 2 = α := by ring
  have hma : (m : ℝ) * (2 * α) / 2 = Real.pi / 4 := by dsimp only [α]; field_simp
  have hm1a : ((m : ℝ) - 1) * (2 * α) / 2 + α = Real.pi / 4 := by
    dsimp only [α]; field_simp; ring
  rw [ha2, hma, hm1a, Real.sin_pi_div_four, sqrt_two_div_two_mul_self, ← hsum_eq] at htele
  exact eq_div_of_mul_eq (by positivity) (by linarith)

private lemma sum_sin_negMomentum {m : ℕ} (hm : 0 < m) :
    ∑ j : Fin (m - 1), Real.sin (negMomentum m j / 2) =
      Real.cos (Real.pi / (4 * (m : ℝ))) / (2 * Real.sin (Real.pi / (4 * (m : ℝ)))) - 1 / 2 := by
  let α : ℝ := Real.pi / (4 * (m : ℝ))
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hsin_pos : 0 < Real.sin α := sin_alpha_pos hm
  have htele := Real.sin_mul_sum_sin (m - 1) (2 * α) (2 * α)
  have hsum_eq : ∑ j : Fin (m - 1), Real.sin (negMomentum m j / 2) =
      ∑ j ∈ Finset.range (m - 1), Real.sin (2 * α * (j : ℝ) + 2 * α) := by
    simp_rw [negMomentum_def]
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦
      Real.sin ((2 * ((j : ℝ) + 1) * Real.pi) / (2 * (m : ℝ)) / 2))]
    exact Finset.sum_congr rfl fun j _ ↦ by congr 1; dsimp only [α]; field_simp; ring
  have hm_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub hm, Nat.cast_one]
  have ha2 : 2 * α / 2 = α := by ring
  have hm1 : ((m - 1 : ℕ) : ℝ) * (2 * α) / 2 = Real.pi / 4 - α := by
    rw [hm_cast]; dsimp only [α]; field_simp
  have hm2 : (((m - 1 : ℕ) : ℝ) - 1) * (2 * α) / 2 + 2 * α = Real.pi / 4 := by
    rw [hm_cast]; dsimp only [α]; field_simp; ring
  rw [ha2, hm1, hm2, Real.sin_sub, Real.sin_pi_div_four, Real.cos_pi_div_four] at htele
  have hrhs : (Real.sqrt 2 / 2 * Real.cos α - Real.sqrt 2 / 2 * Real.sin α) * (Real.sqrt 2 / 2) =
      (Real.cos α - Real.sin α) / 2 := by
    calc _ = (Real.sqrt 2 / 2 * (Real.sqrt 2 / 2)) * (Real.cos α - Real.sin α) := by ring
      _ = (Real.cos α - Real.sin α) / 2 := by rw [sqrt_two_div_two_mul_self]; ring
  rw [hrhs, ← hsum_eq] at htele
  have hdiv : ∑ j : Fin (m - 1), Real.sin (negMomentum m j / 2) =
      (Real.cos α - Real.sin α) / 2 / Real.sin α := eq_div_of_mul_eq hsin_pos.ne' (by linarith)
  rw [hdiv]; change _ = Real.cos α / (2 * Real.sin α) - 1 / 2; field_simp [hsin_pos.ne']

/-- Closed-form positive-parity ground-state energy at $(\gamma, g) = (1, 1)$ for $m \ge 1$. -/
theorem posGroundEnergy_one_one (m : ℕ) (hm : 0 < m) :
    posGroundEnergy m 1 1 = -2 / Real.sin (Real.pi / (4 * (m : ℝ))) := by
  rw [posGroundEnergy_def]
  simp_rw [fun j : Fin m ↦ xyModeEnergy_one_one (posMomentum_pos m j).le
    ((posMomentum_lt_pi m j).le.trans (by linarith [Real.pi_pos])),
    ← Finset.mul_sum, sum_sin_posMomentum hm]; ring

/-- Closed-form negative-parity ground-state energy at $(\gamma, g) = (1, 1)$ for $m \ge 1$. -/
theorem negGroundEnergy_one_one (m : ℕ) (hm : 0 < m) :
    negGroundEnergy m 1 1 =
      -2 * Real.cos (Real.pi / (4 * (m : ℝ))) / Real.sin (Real.pi / (4 * (m : ℝ))) := by
  rw [negGroundEnergy_def]
  simp_rw [fun j : Fin (m - 1) ↦ xyModeEnergy_one_one (negMomentum_pos m j).le
    ((negMomentum_lt_pi m j).le.trans (by linarith [Real.pi_pos])),
    ← Finset.mul_sum, sum_sin_negMomentum hm]; ring

private lemma pi_div_eight_m_lt_pi_div_two {m : ℕ} (hm : 0 < m) :
    Real.pi / (4 * (2 * (m : ℝ))) < Real.pi / 2 := by
  have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  calc Real.pi / (4 * (2 * (m : ℝ))) ≤ Real.pi / 8 :=
        div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by linarith)
    _ < Real.pi / 2 := by linarith [Real.pi_pos]

/-- Exact critical symmetry-breaking gap for $N = 2m$ spins ($m \ge 1$):
$\Delta(1) = 2 \tan(\pi / (4N)) = 2 \tan(\pi / (8m))$. -/
theorem isingSymmetryGap_one (m : ℕ) (hm : 0 < m) :
    isingSymmetryGap m 1 = 2 * Real.tan (Real.pi / (4 * (2 * (m : ℝ)))) := by
  let α : ℝ := Real.pi / (4 * (m : ℝ))
  have hhalf_pos : 0 < α / 2 := by dsimp only [α]; positivity
  have hhalf_lt : α / 2 < Real.pi / 2 := by
    rw [show α / 2 = Real.pi / (4 * (2 * (m : ℝ))) by dsimp only [α]; ring]
    exact pi_div_eight_m_lt_pi_div_two hm
  have hsin_half : Real.sin (α / 2) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi hhalf_pos (by linarith [Real.pi_pos])).ne'
  have hcos_half : Real.cos (α / 2) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hhalf_lt⟩).ne'
  have hα : Real.pi / (4 * (2 * (m : ℝ))) = α / 2 := by dsimp only [α]; ring
  rw [isingSymmetryGap_def, negGroundEnergy_one_one m hm, posGroundEnergy_one_one m hm, hα,
    Real.tan_eq_sin_div_cos]
  change -2 * Real.cos α / Real.sin α - -2 / Real.sin α =
    2 * (Real.sin (α / 2) / Real.cos (α / 2))
  have h2 : Real.sin α = 2 * Real.sin (α / 2) * Real.cos (α / 2) := by
    have hsin := Real.sin_two_mul (α / 2); rwa [show 2 * (α / 2) = α by ring] at hsin
  calc -2 * Real.cos α / Real.sin α - -2 / Real.sin α
      = 2 * (1 - Real.cos α) / Real.sin α := by ring
    _ = 2 * (2 * Real.sin (α / 2) ^ 2) / (2 * Real.sin (α / 2) * Real.cos (α / 2)) := by
          rw [one_sub_cos_eq_two_sin_sq_half, h2]
    _ = 2 * (Real.sin (α / 2) / Real.cos (α / 2)) := by field_simp [hsin_half, hcos_half]

/-- Positivity of the critical Ising symmetry-breaking gap ($0 < \Delta(1)$ for $m \ge 1$). -/
theorem isingSymmetryGap_one_pos (m : ℕ) (hm : 0 < m) : 0 < isingSymmetryGap m 1 := by
  rw [isingSymmetryGap_one m hm]
  exact mul_pos (by norm_num) (Real.tan_pos_of_pos_of_lt_pi_div_two
    (by positivity) (pi_div_eight_m_lt_pi_div_two hm))

private lemma hasDerivAt_xyModeEnergy_one_at_one {k : ℝ} (hk0 : 0 < k) (hkpi : k < Real.pi) :
    HasDerivAt (fun g ↦ xyModeEnergy 1 g k) ((1 / 2) * xyModeEnergy 1 1 k) 1 := by
  have hk2pi : k ≤ 2 * Real.pi := hkpi.le.trans (by linarith [Real.pi_pos])
  have hval : xyModeEnergy 1 1 k = 2 * Real.sin (k / 2) := xyModeEnergy_one_one hk0.le hk2pi
  have he_pos : 0 < xyModeEnergy 1 1 k := by
    rw [hval]
    exact mul_pos (by norm_num) (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
  have hsq_pos : 0 < (1 - Real.cos k) ^ 2 + (1 * Real.sin k) ^ 2 := by
    rw [← xyModeEnergy_sq]; exact sq_pos_of_pos he_pos
  have hinner : HasDerivAt (fun g : ℝ ↦ (g - Real.cos k) ^ 2 + (1 * Real.sin k) ^ 2)
      (2 * (1 - Real.cos k)) 1 := by
    simpa using (((hasDerivAt_id (1 : ℝ)).sub_const (Real.cos k)).pow 2).add_const
      ((1 * Real.sin k) ^ 2)
  have hsqrt := hinner.sqrt hsq_pos.ne'
  have hderiv_eq : (2 * (1 - Real.cos k)) / (2 * Real.sqrt ((1 - Real.cos k) ^ 2 +
      (1 * Real.sin k) ^ 2)) = (1 / 2) * xyModeEnergy 1 1 k := by
    change (2 * (1 - Real.cos k)) / (2 * xyModeEnergy 1 1 k) = (1 / 2) * xyModeEnergy 1 1 k
    rw [hval, one_sub_cos_eq_two_sin_sq_half]
    have hsin0 : Real.sin (k / 2) ≠ 0 := by
      have : 0 < 2 * Real.sin (k / 2) := hval ▸ he_pos; linarith
    field_simp [hsin0]
  simpa only [xyModeEnergy_def, hderiv_eq] using hsqrt

/-- First derivative of the symmetry-breaking gap at the critical point $g = 1$:
$\Delta'_c = \frac{d}{dg}\Delta(g)\big|_{g = 1} = \frac{1}{2}\Delta(1) + 1$. -/
theorem hasDerivAt_isingSymmetryGap_one (m : ℕ) :
    HasDerivAt (isingSymmetryGap m) (isingSymmetryGap m 1 / 2 + 1) 1 := by
  have hpos : HasDerivAt (fun g ↦ posGroundEnergy m 1 g)
      (-2 * ∑ j : Fin m, (1 / 2) * xyModeEnergy 1 1 (posMomentum m j)) 1 := by
    have hsum : HasDerivAt (fun g ↦ ∑ j : Fin m, xyModeEnergy 1 g (posMomentum m j))
        (∑ j : Fin m, (1 / 2) * xyModeEnergy 1 1 (posMomentum m j)) 1 := by
      simpa only [Finset.sum_fn] using HasDerivAt.sum (u := Finset.univ)
        (A := fun (j : Fin m) (g : ℝ) ↦ xyModeEnergy 1 g (posMomentum m j)) fun j _ ↦
          hasDerivAt_xyModeEnergy_one_at_one (posMomentum_pos m j) (posMomentum_lt_pi m j)
    simpa only [posGroundEnergy_def] using hsum.const_mul (-2)
  have hneg : HasDerivAt (fun g ↦ negGroundEnergy m 1 g)
      (-2 * ∑ j : Fin (m - 1), (1 / 2) * xyModeEnergy 1 1 (negMomentum m j)) 1 := by
    have hsum : HasDerivAt (fun g ↦ ∑ j : Fin (m - 1), xyModeEnergy 1 g (negMomentum m j))
        (∑ j : Fin (m - 1), (1 / 2) * xyModeEnergy 1 1 (negMomentum m j)) 1 := by
      simpa only [Finset.sum_fn] using HasDerivAt.sum (u := Finset.univ)
        (A := fun (j : Fin (m - 1)) (g : ℝ) ↦ xyModeEnergy 1 g (negMomentum m j)) fun j _ ↦
          hasDerivAt_xyModeEnergy_one_at_one (negMomentum_pos m j) (negMomentum_lt_pi m j)
    simpa only [negGroundEnergy_def] using (hsum.const_mul (-2)).sub_const 2
  have hval : (-2 * ∑ j : Fin (m - 1), (1 / 2) * xyModeEnergy 1 1 (negMomentum m j)) -
      (-2 * ∑ j : Fin m, (1 / 2) * xyModeEnergy 1 1 (posMomentum m j)) =
      isingSymmetryGap m 1 / 2 + 1 := by
    simp only [isingSymmetryGap_def, negGroundEnergy_def, posGroundEnergy_def, ← Finset.mul_sum]
    ring
  have hsub : HasDerivAt (isingSymmetryGap m)
      ((-2 * ∑ j : Fin (m - 1), (1 / 2) * xyModeEnergy 1 1 (negMomentum m j)) -
        (-2 * ∑ j : Fin m, (1 / 2) * xyModeEnergy 1 1 (posMomentum m j))) 1 :=
    hneg.fun_sub hpos
  rwa [hval] at hsub

/-- Closed-form derivative of the Ising symmetry-breaking gap at $g = 1$ for $m \ge 1$:
$\Delta'_c = \tan(\pi / (8m)) + 1$. -/
theorem deriv_isingSymmetryGap_one (m : ℕ) (hm : 0 < m) :
    deriv (isingSymmetryGap m) 1 = Real.tan (Real.pi / (4 * (2 * (m : ℝ)))) + 1 := by
  rw [(hasDerivAt_isingSymmetryGap_one m).deriv, isingSymmetryGap_one m hm]; ring

/-- Thermodynamic limit of the critical symmetry-breaking gap derivative:
$\lim_{m \to \infty} \Delta'_c(2m) = 1$. -/
theorem tendsto_deriv_isingSymmetryGap_one :
    Filter.Tendsto (fun m : ℕ ↦ deriv (isingSymmetryGap m) 1) Filter.atTop (nhds 1) := by
  have harg : Filter.Tendsto (fun m : ℕ ↦ Real.pi / (4 * (2 * (m : ℝ))))
      Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (((tendsto_const_nhds (x := (2 : ℝ))).pos_mul_atTop
      (by norm_num) tendsto_natCast_atTop_atTop).const_mul_atTop (by norm_num))
  have htan : ContinuousAt Real.tan 0 := Real.continuousAt_tan.mpr (by rw [Real.cos_zero]; norm_num)
  have hconst : Filter.Tendsto (fun m : ℕ ↦ Real.tan (Real.pi / (4 * (2 * (m : ℝ)))) + 1)
      Filter.atTop (nhds (Real.tan 0 + 1)) := (htan.tendsto.comp harg).add tendsto_const_nhds
  rw [Real.tan_zero, zero_add] at hconst
  refine hconst.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with m hm
  exact (deriv_isingSymmetryGap_one m hm).symm

/-- Dynamical gap $\mathrm{gap}(g) = \sqrt{g^2 - 2g \cos(\pi / (2m)) + 1}$ in the positive-parity
Ising subspace ($\gamma = 1$, $N = 2m$). -/
def isingDynamicalGap (m : ℕ) (g : ℝ) : ℝ :=
  Real.sqrt (g ^ 2 - 2 * g * Real.cos (Real.pi / (2 * (m : ℝ))) + 1)

/-- Definitional expansion of `isingDynamicalGap`. -/
theorem isingDynamicalGap_def (m : ℕ) (g : ℝ) :
    isingDynamicalGap m g =
      Real.sqrt (g ^ 2 - 2 * g * Real.cos (Real.pi / (2 * (m : ℝ))) + 1) := by rfl

/-- For $m \ge 1$, the dynamical gap equals the lowest positive-momentum quasiparticle energy
$\epsilon_{\pi / (2m)}(1, g)$. -/
theorem isingDynamicalGap_eq_xyModeEnergy (m : ℕ) (hm : 0 < m) (g : ℝ) :
    isingDynamicalGap m g = xyModeEnergy 1 g (posMomentum m ⟨0, hm⟩) := by
  have hk : posMomentum m ⟨0, hm⟩ = Real.pi / (2 * (m : ℝ)) := by simp [posMomentum_def]
  rw [isingDynamicalGap_def, hk, xyModeEnergy_def]; congr 1
  have hcs := Real.cos_sq_add_sin_sq (Real.pi / (2 * (m : ℝ)))
  linarith [show (g - Real.cos (Real.pi / (2 * (m : ℝ)))) ^ 2 +
      (1 * Real.sin (Real.pi / (2 * (m : ℝ)))) ^ 2 =
    g ^ 2 - 2 * g * Real.cos (Real.pi / (2 * (m : ℝ))) +
      (Real.cos (Real.pi / (2 * (m : ℝ))) ^ 2 + Real.sin (Real.pi / (2 * (m : ℝ))) ^ 2) by ring]

/-- Closed-form Ising dynamical gap at $g = 1$ for $m \ge 1$:
$\mathrm{gap}(1) = 2 \sin(\pi / (4m))$. -/
theorem isingDynamicalGap_one (m : ℕ) (hm : 0 < m) :
    isingDynamicalGap m 1 = 2 * Real.sin (Real.pi / (4 * (m : ℝ))) := by
  rw [isingDynamicalGap_eq_xyModeEnergy m hm 1,
    xyModeEnergy_one_one (posMomentum_pos m ⟨0, hm⟩).le
      ((posMomentum_lt_pi m ⟨0, hm⟩).le.trans (by linarith [Real.pi_pos]))]
  simp only [posMomentum_def, Nat.cast_zero, mul_zero, zero_add, one_mul]; ring_nf

end DispersionAndBogoliubov

end Papers.arxiv_2105_05055
