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

public import Papers.arxiv_2105_05055.XYSpinChain

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.Matrix.Exponential.Block
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Canonical Gibbs State and Exact Partition Function of the Quantum XY Chain

This module formalizes Section 3, Example 1 (``, ``,
``, ``) of Białończyk, Gómez-Ruiz, and del Campo,
*Uhlmann Fidelity and Fidelity Susceptibility for Integrable Spin Chains at Finite Temperature:
Exact Results*, New J. Phys. 23, 093033 (2021) (`arXiv:2105.05055v2`), constructing the
parity-decomposed mode and sector Hamiltonians, unnormalized Gibbs blocks, exact four-part
partition function $Z(\beta, \gamma, g)$, Positive Parity Approximation (PPA) partition function
$Z_F^+(\beta, \gamma, g)$, and normalized canonical Gibbs density matrix.

## Main declarations

* `Papers.arxiv_2105_05055.xyModeHamiltonian`,
  `Papers.arxiv_2105_05055.xyBoundaryHamiltonianZero`,
  `Papers.arxiv_2105_05055.xyBoundaryHamiltonianPi`: parity-graded single-mode and boundary
  Hamiltonian matrices $H_k(\gamma, g)$, $H_0(g)$, and $H_\pi(g)$.
* `Papers.arxiv_2105_05055.xyModeGibbsPosBlock`, `Papers.arxiv_2105_05055.xyModeGibbs`,
  `Papers.arxiv_2105_05055.xyBoundaryGibbsZero`, `Papers.arxiv_2105_05055.xyBoundaryGibbsPi`,
  `Papers.arxiv_2105_05055.xyBoundaryGibbsPiLiteral`: unnormalized single-mode and boundary
  Gibbs blocks, matrix-exponential identities (`exp_xyModeHamiltonian`,
  `exp_xyBoundaryHamiltonianZero`, `exp_xyBoundaryHamiltonianPi`), and counterexamples to the
  transposed exponent signs in $\tilde\rho_\pi$ (`xyBoundaryGibbsPiLiteral_ne_exp`,
  `xyBoundaryGibbsPiLiteral_one_one_ne_exp`).
* `Papers.arxiv_2105_05055.xyPosSectorHamiltonian`,
  `Papers.arxiv_2105_05055.xyPosSectorUnnormGibbs`,
  `Papers.arxiv_2105_05055.xyNegSectorHamiltonian`,
  `Papers.arxiv_2105_05055.xyNegSectorUnnormGibbs`,
  `Papers.arxiv_2105_05055.xyUnnormGibbs`: positive- and negative-parity sector Hamiltonians and
  parity-projected unnormalized Gibbs matrices.
* `Papers.arxiv_2105_05055.partitionPosFermionic`,
  `Papers.arxiv_2105_05055.partitionPosBoundary`,
  `Papers.arxiv_2105_05055.partitionNegFermionic`,
  `Papers.arxiv_2105_05055.partitionNegBoundary`,
  `Papers.arxiv_2105_05055.xyPartitionFunction`,
  `Papers.arxiv_2105_05055.xyGibbsDensity`: four-term partition function decomposition
  $Z = \frac{1}{2}(Z_F^+ + Z_B^+ + Z_F^- - Z_B^-)$, exact trace identity `trace_xyUnnormGibbs`,
  positivity `xyPartitionFunction_pos`, field reflection symmetry `xyPartitionFunction_neg_field`,
  and normalized Gibbs density matrix `isDensityMatrix_xyGibbsDensity`.

## Source correspondence

* Section 3, Example 1 (``, ``,
  ``, ``): `xyModeHamiltonian`,
  `xyBoundaryHamiltonianZero`, `xyBoundaryHamiltonianPi`, `xyModeGibbsPosBlock`, `xyModeGibbs`,
  `xyBoundaryGibbsZero`, `xyBoundaryGibbsPi`, `xyBoundaryGibbsPiLiteral`,
  `xyBoundaryGibbsPiLiteral_ne_exp`, `xyPosSectorHamiltonian`, `xyPosSectorUnnormGibbs`,
  `posParityProj_mul_exp_xyPosSectorHamiltonian`, `xyNegSectorHamiltonian`,
  `xyNegSectorUnnormGibbs`, `negParityProj_mul_exp_xyNegSectorHamiltonian`, `xyUnnormGibbs`,
  `partitionPosFermionic`, `partitionPosBoundary`, `partitionNegFermionic`, `partitionNegBoundary`,
  `xyPartitionFunction`, `trace_xyUnnormGibbs`, `xyGibbsDensity`, `isDensityMatrix_xyGibbsDensity`.

## Formalization Notes

* In Section 3, Example 1, the unnormalized boundary Gibbs matrix at momentum $\pi$ is printed as
  $\tilde\rho_\pi = \mathrm{diag}(\exp[-\beta(g+1)], \exp[\beta(g+1)])$. Since
  $H_\pi(g) = \mathrm{diag}(-1 - g, 1 + g)$, its exponential is
  $\exp(-\beta H_\pi(g)) = \mathrm{diag}(\exp[\beta(g+1)], \exp[-\beta(g+1)])$
  (`exp_xyBoundaryHamiltonianPi`), which is also required to obtain the minus sign on the negative
  boundary term in `` (`trace_xyNegSectorUnnormGibbs`). Whenever
  $\beta(g + 1) \ne 0$, the literal matrix differs from $\exp(-\beta H_\pi(g))$
  (`xyBoundaryGibbsPiLiteral_ne_exp`, `xyBoundaryGibbsPiLiteral_one_one_ne_exp`).
-/

public section
noncomputable section

open NormedSpace
open scoped ComplexOrder Matrix MatrixOrder

namespace Papers.arxiv_2105_05055

section CanonicalGibbs

private lemma smul_fromBlocks_zero {α β : Type*} (c : ℂ)
    (A : Matrix α α ℂ) (B : Matrix β β ℂ) :
    c • Matrix.fromBlocks A 0 0 B = Matrix.fromBlocks (c • A) 0 0 (c • B) := by
  ext i j; rcases i with i | i <;> rcases j with j | j <;> simp

/-- Single-mode $4 \times 4$ parity-graded Hamiltonian $H_k(\gamma, g) = H_k^{(p)}(\gamma, g)
\oplus 0$. -/
def xyModeHamiltonian (γ g k : ℝ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  parityModeMatrix (xyModeHamiltonianPosBlock γ g k) 0

/-- Definitional expansion of `xyModeHamiltonian`. -/
theorem xyModeHamiltonian_def (γ g k : ℝ) :
    xyModeHamiltonian γ g k = parityModeMatrix (xyModeHamiltonianPosBlock γ g k) 0 := by rfl

/-- Boundary mode $2 \times 2$ Hamiltonian $H_0(g) = \mathrm{diag}(1 - g, g - 1)$ at momentum
$k = 0$. -/
def xyBoundaryHamiltonianZero (g : ℝ) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ :=
  parityModeMatrix (Matrix.of fun _ _ ↦ ((1 - g : ℝ) : ℂ))
    (Matrix.of fun _ _ ↦ ((g - 1 : ℝ) : ℂ))

/-- Definitional expansion of `xyBoundaryHamiltonianZero`. -/
theorem xyBoundaryHamiltonianZero_def (g : ℝ) :
    xyBoundaryHamiltonianZero g =
      parityModeMatrix (Matrix.of fun _ _ ↦ ((1 - g : ℝ) : ℂ))
        (Matrix.of fun _ _ ↦ ((g - 1 : ℝ) : ℂ)) := by rfl

/-- Boundary mode $2 \times 2$ Hamiltonian $H_\pi(g) = \mathrm{diag}(-1 - g, 1 + g)$ at momentum
$k = \pi$. -/
def xyBoundaryHamiltonianPi (g : ℝ) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ :=
  parityModeMatrix (Matrix.of fun _ _ ↦ ((-1 - g : ℝ) : ℂ))
    (Matrix.of fun _ _ ↦ ((1 + g : ℝ) : ℂ))

/-- Definitional expansion of `xyBoundaryHamiltonianPi`. -/
theorem xyBoundaryHamiltonianPi_def (g : ℝ) :
    xyBoundaryHamiltonianPi g =
      parityModeMatrix (Matrix.of fun _ _ ↦ ((-1 - g : ℝ) : ℂ))
        (Matrix.of fun _ _ ↦ ((1 + g : ℝ) : ℂ)) := by rfl

/-- The $2 \times 2$ positive-parity mode Gibbs block
$\tilde{\rho}_k^{(p)} = \exp(-\beta H_k^{(p)}(\gamma, g))$. -/
def xyModeGibbsPosBlock (β γ g k : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  exp ((- (β : ℂ)) • xyModeHamiltonianPosBlock γ g k)

/-- Definitional expansion of `xyModeGibbsPosBlock`. -/
theorem xyModeGibbsPosBlock_def (β γ g k : ℝ) :
    xyModeGibbsPosBlock β γ g k =
      exp ((- (β : ℂ)) • xyModeHamiltonianPosBlock γ g k) := by rfl

/-- Expresses `xyModeGibbsPosBlock β γ g k` as the thermal exponential of `modeTracelessBlock` in
terms of `xyModeEnergy` and `xyBogoliubovAngle`. -/
theorem xyModeGibbsPosBlock_eq_exp_modeTracelessBlock (β γ g k : ℝ) :
    xyModeGibbsPosBlock β γ g k =
      exp ((-2 * β : ℂ) • modeTracelessBlock
        (xyModeEnergy γ g k * Real.cos (xyBogoliubovAngle γ g k))
        (xyModeEnergy γ g k * Real.sin (xyBogoliubovAngle γ g k))) := by
  rw [xyModeGibbsPosBlock_def, xyModeHamiltonianPosBlock_eq_bogoliubov_modeTracelessBlock,
    smul_smul]
  congr 2
  ring

@[simp]
theorem trace_xyModeGibbsPosBlock (β γ g k : ℝ) :
    (xyModeGibbsPosBlock β γ g k).trace =
      ((2 * Real.cosh (2 * β * xyModeEnergy γ g k) : ℝ) : ℂ) := by
  rw [xyModeGibbsPosBlock_eq_exp_modeTracelessBlock, exp_neg_two_mul_smul_modeTracelessBlock,
    Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, trace_modeTracelessBlock, smul_zero,
    sub_zero, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
  push_cast
  ring

@[simp]
theorem det_xyModeGibbsPosBlock (β γ g k : ℝ) : (xyModeGibbsPosBlock β γ g k).det = 1 := by
  rw [xyModeGibbsPosBlock_eq_exp_modeTracelessBlock]
  exact det_exp_neg_two_mul_smul_modeTracelessBlock β (xyModeEnergy γ g k) (xyBogoliubovAngle γ g k)

/-- `xyModeGibbsPosBlock β γ g k` is positive semidefinite. -/
theorem posSemidef_xyModeGibbsPosBlock (β γ g k : ℝ) :
    (xyModeGibbsPosBlock β γ g k).PosSemidef := by
  rw [xyModeGibbsPosBlock_eq_exp_modeTracelessBlock]
  exact posSemidef_exp_neg_two_mul_smul_modeTracelessBlock β (xyModeEnergy γ g k)
    (xyBogoliubovAngle γ g k)

/-- Single-mode $4 \times 4$ unnormalized Gibbs matrix
$\tilde{\rho}_k = \tilde{\rho}_k^{(p)} \oplus \mathbb{I}_2$. -/
def xyModeGibbs (β γ g k : ℝ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  parityModeMatrix (xyModeGibbsPosBlock β γ g k) 1

/-- Definitional expansion of `xyModeGibbs`. -/
theorem xyModeGibbs_def (β γ g k : ℝ) :
    xyModeGibbs β γ g k = parityModeMatrix (xyModeGibbsPosBlock β γ g k) 1 := by rfl

/-- Matrix-exponential evaluation $\exp(-\beta H_k(\gamma, g)) = \tilde{\rho}_k$. -/
theorem exp_xyModeHamiltonian (β γ g k : ℝ) :
    exp ((- (β : ℂ)) • xyModeHamiltonian γ g k) = xyModeGibbs β γ g k := by
  have hsmul : (- (β : ℂ)) • xyModeHamiltonian γ g k =
      Matrix.fromBlocks ((- (β : ℂ)) • xyModeHamiltonianPosBlock γ g k) 0 0 0 := by
    rw [xyModeHamiltonian_def, parityModeMatrix_def, smul_fromBlocks_zero, smul_zero]
  rw [hsmul, Matrix.exp_fromBlocks_diagonal, NormedSpace.exp_zero, xyModeGibbs_def,
    parityModeMatrix_def, xyModeGibbsPosBlock_def]

private lemma exp_fin_one_const (r : ℝ) :
    exp (Matrix.of fun _ _ : Fin 1 ↦ (r : ℂ)) =
      Matrix.of fun _ _ : Fin 1 ↦ (Real.exp r : ℂ) := by
  have hdiag : (Matrix.of fun _ _ : Fin 1 ↦ (r : ℂ)) =
      Matrix.diagonal (fun _ : Fin 1 ↦ (r : ℂ)) := by
    ext i j; fin_cases i; fin_cases j; rfl
  rw [hdiag, Matrix.exp_diagonal]
  ext i j; fin_cases i; fin_cases j; simp [Pi.coe_exp, Complex.exp_eq_exp_ℂ, Complex.ofReal_exp]

private lemma exp_neg_smul_fin_one_const (β a b : ℝ) (hab : -β * a = b) :
    exp ((- (β : ℂ)) • Matrix.of fun _ _ : Fin 1 ↦ (a : ℂ)) =
      Matrix.of fun _ _ : Fin 1 ↦ (Real.exp b : ℂ) := by
  have harg : (- (β : ℂ)) • Matrix.of (fun _ _ : Fin 1 ↦ (a : ℂ)) =
      Matrix.of fun _ _ : Fin 1 ↦ (b : ℂ) := by
    ext i j; simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]; exact_mod_cast hab
  rw [harg, exp_fin_one_const]

/-- Boundary mode $2 \times 2$ unnormalized Gibbs matrix
$\tilde{\rho}_0 = \mathrm{diag}(e^{\beta(g-1)}, e^{\beta(1-g)})$. -/
def xyBoundaryGibbsZero (β g : ℝ) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ :=
  parityModeMatrix (Matrix.of fun _ _ ↦ (Real.exp (β * (g - 1)) : ℂ))
    (Matrix.of fun _ _ ↦ (Real.exp (β * (1 - g)) : ℂ))

/-- Definitional expansion of `xyBoundaryGibbsZero`. -/
theorem xyBoundaryGibbsZero_def (β g : ℝ) :
    xyBoundaryGibbsZero β g =
      parityModeMatrix (Matrix.of fun _ _ ↦ (Real.exp (β * (g - 1)) : ℂ))
        (Matrix.of fun _ _ ↦ (Real.exp (β * (1 - g)) : ℂ)) := by rfl

/-- Matrix-exponential evaluation $\exp(-\beta H_0(g)) = \tilde{\rho}_0$. -/
theorem exp_xyBoundaryHamiltonianZero (β g : ℝ) :
    exp ((- (β : ℂ)) • xyBoundaryHamiltonianZero g) = xyBoundaryGibbsZero β g := by
  rw [xyBoundaryHamiltonianZero_def, parityModeMatrix_def, smul_fromBlocks_zero,
    Matrix.exp_fromBlocks_diagonal,
    exp_neg_smul_fin_one_const β (1 - g) (β * (g - 1)) (by ring),
    exp_neg_smul_fin_one_const β (g - 1) (β * (1 - g)) (by ring),
    xyBoundaryGibbsZero_def, parityModeMatrix_def]

/-- Repaired boundary mode $2 \times 2$ unnormalized Gibbs matrix
$\tilde{\rho}_\pi = \mathrm{diag}(e^{\beta(g+1)}, e^{-\beta(g+1)})$. -/
def xyBoundaryGibbsPi (β g : ℝ) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ :=
  parityModeMatrix (Matrix.of fun _ _ ↦ (Real.exp (β * (g + 1)) : ℂ))
    (Matrix.of fun _ _ ↦ (Real.exp (-β * (g + 1)) : ℂ))

/-- Definitional expansion of `xyBoundaryGibbsPi`. -/
theorem xyBoundaryGibbsPi_def (β g : ℝ) :
    xyBoundaryGibbsPi β g =
      parityModeMatrix (Matrix.of fun _ _ ↦ (Real.exp (β * (g + 1)) : ℂ))
        (Matrix.of fun _ _ ↦ (Real.exp (-β * (g + 1)) : ℂ)) := by rfl

/-- Matrix-exponential evaluation $\exp(-\beta H_\pi(g)) = \tilde{\rho}_\pi$. -/
theorem exp_xyBoundaryHamiltonianPi (β g : ℝ) :
    exp ((- (β : ℂ)) • xyBoundaryHamiltonianPi g) = xyBoundaryGibbsPi β g := by
  rw [xyBoundaryHamiltonianPi_def, parityModeMatrix_def, smul_fromBlocks_zero,
    Matrix.exp_fromBlocks_diagonal,
    exp_neg_smul_fin_one_const β (-1 - g) (β * (g + 1)) (by ring),
    exp_neg_smul_fin_one_const β (1 + g) (-β * (g + 1)) (by ring),
    xyBoundaryGibbsPi_def, parityModeMatrix_def]

/-- Literal boundary matrix $\mathrm{diag}(e^{-\beta(g+1)}, e^{\beta(g+1)})$ with transposed
exponent signs relative to $H_\pi(g) = \mathrm{diag}(-1 - g, 1 + g)$. -/
def xyBoundaryGibbsPiLiteral (β g : ℝ) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ :=
  parityModeMatrix (Matrix.of fun _ _ ↦ (Real.exp (-β * (g + 1)) : ℂ))
    (Matrix.of fun _ _ ↦ (Real.exp (β * (g + 1)) : ℂ))

/-- Definitional expansion of `xyBoundaryGibbsPiLiteral`. -/
theorem xyBoundaryGibbsPiLiteral_def (β g : ℝ) :
    xyBoundaryGibbsPiLiteral β g =
      parityModeMatrix (Matrix.of fun _ _ ↦ (Real.exp (-β * (g + 1)) : ℂ))
        (Matrix.of fun _ _ ↦ (Real.exp (β * (g + 1)) : ℂ)) := by rfl

/-- Disproof of the literal transposed signs for $\tilde\rho_\pi$: whenever $\beta(g + 1) \ne 0$,
`xyBoundaryGibbsPiLiteral β g ≠ exp (-(β : ℂ) • xyBoundaryHamiltonianPi g)`. -/
theorem xyBoundaryGibbsPiLiteral_ne_exp {β g : ℝ} (h : β * (g + 1) ≠ 0) :
    xyBoundaryGibbsPiLiteral β g ≠
      exp ((- (β : ℂ)) • xyBoundaryHamiltonianPi g) := by
  intro heq; rw [exp_xyBoundaryHamiltonianPi] at heq
  have hentry := congr_fun₂ heq (Sum.inl 0) (Sum.inl 0)
  rw [xyBoundaryGibbsPiLiteral_def, xyBoundaryGibbsPi_def, parityModeMatrix_apply_inl_inl,
    parityModeMatrix_apply_inl_inl] at hentry
  have hre := congrArg Complex.re hentry
  simp only [Matrix.of_apply, Complex.ofReal_re] at hre
  exact h (by linarith [Real.exp_injective hre])

/-- Concrete counterexample at $\beta = 1, g = 1$ showing that `xyBoundaryGibbsPiLiteral 1 1` does
not equal $\exp(-H_\pi(1))$. -/
theorem xyBoundaryGibbsPiLiteral_one_one_ne_exp :
    xyBoundaryGibbsPiLiteral 1 1 ≠
      exp ((- (1 : ℂ)) • xyBoundaryHamiltonianPi 1) :=
  xyBoundaryGibbsPiLiteral_ne_exp (by norm_num)

/-- Positive-parity sector multi-factor Kronecker-sum Hamiltonian. -/
def xyPosSectorHamiltonian (m : ℕ) (γ g : ℝ) :
    Matrix (ParityTensorIdx (fun _ : Fin m ↦ Fin 2) (fun _ : Fin m ↦ Fin 2))
      (ParityTensorIdx (fun _ : Fin m ↦ Fin 2) (fun _ : Fin m ↦ Fin 2)) ℂ :=
  Matrix.multiKroneckerSum (fun j : Fin m ↦ xyModeHamiltonian γ g (posMomentum m j))

/-- Definitional expansion of `xyPosSectorHamiltonian`. -/
theorem xyPosSectorHamiltonian_def (m : ℕ) (γ g : ℝ) : xyPosSectorHamiltonian m γ g =
    Matrix.multiKroneckerSum (fun j : Fin m ↦ xyModeHamiltonian γ g (posMomentum m j)) := by rfl

/-- Positive-parity sector unnormalized Gibbs matrix
$\mathcal{P}\!\left(\bigotimes_{k \in \mathbf{k}^+} \tilde{\rho}_k\right)$. -/
def xyPosSectorUnnormGibbs (m : ℕ) (β γ g : ℝ) :
    Matrix (ParityTensorIdx (fun _ : Fin m ↦ Fin 2) (fun _ : Fin m ↦ Fin 2))
      (ParityTensorIdx (fun _ : Fin m ↦ Fin 2) (fun _ : Fin m ↦ Fin 2)) ℂ :=
  posParityTensor (fun j : Fin m ↦ xyModeGibbsPosBlock β γ g (posMomentum m j))
    (fun _ : Fin m ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ))

/-- Definitional expansion of `xyPosSectorUnnormGibbs`. -/
theorem xyPosSectorUnnormGibbs_def (m : ℕ) (β γ g : ℝ) :
    xyPosSectorUnnormGibbs m β γ g =
      posParityTensor (fun j : Fin m ↦ xyModeGibbsPosBlock β γ g (posMomentum m j))
        (fun _ : Fin m ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by rfl

/-- Projecting $\exp(-\beta H_{\mathrm{pos}})$ onto the positive-parity subspace yields
`xyPosSectorUnnormGibbs`. -/
theorem posParityProj_mul_exp_xyPosSectorHamiltonian (m : ℕ) (β γ g : ℝ) :
    posParityProj * exp ((- (β : ℂ)) • xyPosSectorHamiltonian m γ g) =
      xyPosSectorUnnormGibbs m β γ g := by
  rw [xyPosSectorHamiltonian_def, ← Matrix.multiKroneckerSum_smul]
  have hblocks : ((- (β : ℂ)) • fun j : Fin m ↦ xyModeHamiltonian γ g (posMomentum m j)) =
      fun j : Fin m ↦ Matrix.fromBlocks
        ((- (β : ℂ)) • xyModeHamiltonianPosBlock γ g (posMomentum m j)) 0 0
        (0 : Matrix (Fin 2) (Fin 2) ℂ) := by
    funext j; simp only [Pi.smul_apply, xyModeHamiltonian_def, parityModeMatrix_def,
      smul_fromBlocks_zero, smul_zero]
  rw [hblocks, posParityProj_mul_exp_multiKroneckerSum, xyPosSectorUnnormGibbs_def]
  congr 1; funext j; exact NormedSpace.exp_zero

/-- Fiber dimension type (`Fin 2` on interior pair modes, `Fin 1` on $0$ and $\pi$ boundary modes)
for `NegModeIdx m = Fin (m - 1) ⊕ Bool`. -/
abbrev NegModeDim (m : ℕ) (i : NegModeIdx m) : Type :=
  Fin (match i with | Sum.inl _ => 2 | Sum.inr _ => 1)

theorem card_negModeDim_inl (m : ℕ) (j : Fin (m - 1)) :
    Fintype.card (NegModeDim m (Sum.inl j)) = 2 := by
  simp [NegModeDim]

theorem card_negModeDim_inr (m : ℕ) (b : Bool) :
    Fintype.card (NegModeDim m (Sum.inr b)) = 1 := by
  simp [NegModeDim]

/-- Positive-parity mode Hamiltonian blocks for the negative-parity sector. -/
def xyNegModeHamPosBlock (m : ℕ) (γ g : ℝ) :
    ∀ i : NegModeIdx m, Matrix (NegModeDim m i) (NegModeDim m i) ℂ
  | Sum.inl j => xyModeHamiltonianPosBlock γ g (negMomentum m j)
  | Sum.inr false => Matrix.of fun _ _ ↦ ((1 - g : ℝ) : ℂ)
  | Sum.inr true => Matrix.of fun _ _ ↦ ((-1 - g : ℝ) : ℂ)

@[simp, grind =]
theorem xyNegModeHamPosBlock_inl (m : ℕ) (γ g : ℝ) (j : Fin (m - 1)) :
    xyNegModeHamPosBlock m γ g (Sum.inl j) = xyModeHamiltonianPosBlock γ g (negMomentum m j) := by
  rfl

@[simp, grind =]
theorem xyNegModeHamPosBlock_inr_false (m : ℕ) (γ g : ℝ) :
    xyNegModeHamPosBlock m γ g (Sum.inr false) = Matrix.of fun _ _ ↦ ((1 - g : ℝ) : ℂ) := by rfl

@[simp, grind =]
theorem xyNegModeHamPosBlock_inr_true (m : ℕ) (γ g : ℝ) :
    xyNegModeHamPosBlock m γ g (Sum.inr true) = Matrix.of fun _ _ ↦ ((-1 - g : ℝ) : ℂ) := by rfl

/-- Negative-parity mode Hamiltonian blocks for the negative-parity sector. -/
def xyNegModeHamNegBlock (m : ℕ) (g : ℝ) :
    ∀ i : NegModeIdx m, Matrix (NegModeDim m i) (NegModeDim m i) ℂ
  | Sum.inl _ => 0
  | Sum.inr false => Matrix.of fun _ _ ↦ ((g - 1 : ℝ) : ℂ)
  | Sum.inr true => Matrix.of fun _ _ ↦ ((1 + g : ℝ) : ℂ)

@[simp, grind =]
theorem xyNegModeHamNegBlock_inl (m : ℕ) (g : ℝ) (j : Fin (m - 1)) :
    xyNegModeHamNegBlock m g (Sum.inl j) = 0 := by rfl

@[simp, grind =]
theorem xyNegModeHamNegBlock_inr_false (m : ℕ) (g : ℝ) :
    xyNegModeHamNegBlock m g (Sum.inr false) = Matrix.of fun _ _ ↦ ((g - 1 : ℝ) : ℂ) := by rfl

@[simp, grind =]
theorem xyNegModeHamNegBlock_inr_true (m : ℕ) (g : ℝ) :
    xyNegModeHamNegBlock m g (Sum.inr true) = Matrix.of fun _ _ ↦ ((1 + g : ℝ) : ℂ) := by rfl

/-- Positive-parity unnormalized Gibbs blocks for the negative-parity sector. -/
def xyNegModeGibbsPosBlock (m : ℕ) (β γ g : ℝ) :
    ∀ i : NegModeIdx m, Matrix (NegModeDim m i) (NegModeDim m i) ℂ
  | Sum.inl j => xyModeGibbsPosBlock β γ g (negMomentum m j)
  | Sum.inr false => Matrix.of fun _ _ ↦ (Real.exp (β * (g - 1)) : ℂ)
  | Sum.inr true => Matrix.of fun _ _ ↦ (Real.exp (β * (g + 1)) : ℂ)

@[simp, grind =]
theorem xyNegModeGibbsPosBlock_inl (m : ℕ) (β γ g : ℝ) (j : Fin (m - 1)) :
    xyNegModeGibbsPosBlock m β γ g (Sum.inl j) =
      xyModeGibbsPosBlock β γ g (negMomentum m j) := by rfl

@[simp, grind =]
theorem xyNegModeGibbsPosBlock_inr_false (m : ℕ) (β γ g : ℝ) :
    xyNegModeGibbsPosBlock m β γ g (Sum.inr false) =
      Matrix.of fun _ _ ↦ (Real.exp (β * (g - 1)) : ℂ) := by rfl

@[simp, grind =]
theorem xyNegModeGibbsPosBlock_inr_true (m : ℕ) (β γ g : ℝ) :
    xyNegModeGibbsPosBlock m β γ g (Sum.inr true) =
      Matrix.of fun _ _ ↦ (Real.exp (β * (g + 1)) : ℂ) := by rfl

/-- Negative-parity unnormalized Gibbs blocks for the negative-parity sector. -/
def xyNegModeGibbsNegBlock (m : ℕ) (β g : ℝ) :
    ∀ i : NegModeIdx m, Matrix (NegModeDim m i) (NegModeDim m i) ℂ
  | Sum.inl _ => 1
  | Sum.inr false => Matrix.of fun _ _ ↦ (Real.exp (β * (1 - g)) : ℂ)
  | Sum.inr true => Matrix.of fun _ _ ↦ (Real.exp (-β * (g + 1)) : ℂ)

@[simp, grind =]
theorem xyNegModeGibbsNegBlock_inl (m : ℕ) (β g : ℝ) (j : Fin (m - 1)) :
    xyNegModeGibbsNegBlock m β g (Sum.inl j) = 1 := by rfl

@[simp, grind =]
theorem xyNegModeGibbsNegBlock_inr_false (m : ℕ) (β g : ℝ) :
    xyNegModeGibbsNegBlock m β g (Sum.inr false) =
      Matrix.of fun _ _ ↦ (Real.exp (β * (1 - g)) : ℂ) := by rfl

@[simp, grind =]
theorem xyNegModeGibbsNegBlock_inr_true (m : ℕ) (β g : ℝ) :
    xyNegModeGibbsNegBlock m β g (Sum.inr true) =
      Matrix.of fun _ _ ↦ (Real.exp (-β * (g + 1)) : ℂ) := by rfl

/-- Negative-parity sector multi-factor Kronecker-sum Hamiltonian. -/
def xyNegSectorHamiltonian (m : ℕ) (γ g : ℝ) :
    Matrix (ParityTensorIdx (NegModeDim m) (NegModeDim m))
      (ParityTensorIdx (NegModeDim m) (NegModeDim m)) ℂ :=
  Matrix.multiKroneckerSum
    (fun i : NegModeIdx m ↦
      Matrix.fromBlocks (xyNegModeHamPosBlock m γ g i) 0 0 (xyNegModeHamNegBlock m g i))

/-- Definitional expansion of `xyNegSectorHamiltonian`. -/
theorem xyNegSectorHamiltonian_def (m : ℕ) (γ g : ℝ) :
    xyNegSectorHamiltonian m γ g = Matrix.multiKroneckerSum (fun i : NegModeIdx m ↦
      Matrix.fromBlocks (xyNegModeHamPosBlock m γ g i) 0 0 (xyNegModeHamNegBlock m g i)) := by rfl

/-- Negative-parity sector unnormalized Gibbs matrix
$\mathcal{N}\!\left(\bigotimes_{k \in \mathbf{k}^- \cup \{0, \pi\}} \tilde{\rho}_k\right)$. -/
def xyNegSectorUnnormGibbs (m : ℕ) (β γ g : ℝ) :
    Matrix (ParityTensorIdx (NegModeDim m) (NegModeDim m))
      (ParityTensorIdx (NegModeDim m) (NegModeDim m)) ℂ :=
  negParityTensor (xyNegModeGibbsPosBlock m β γ g) (xyNegModeGibbsNegBlock m β g)

/-- Definitional expansion of `xyNegSectorUnnormGibbs`. -/
theorem xyNegSectorUnnormGibbs_def (m : ℕ) (β γ g : ℝ) :
    xyNegSectorUnnormGibbs m β γ g =
      negParityTensor (xyNegModeGibbsPosBlock m β γ g) (xyNegModeGibbsNegBlock m β g) := by rfl

/-- Projecting $\exp(-\beta H_{\mathrm{neg}})$ onto the negative-parity subspace yields
`xyNegSectorUnnormGibbs`. -/
theorem negParityProj_mul_exp_xyNegSectorHamiltonian (m : ℕ) (β γ g : ℝ) :
    negParityProj * exp ((- (β : ℂ)) • xyNegSectorHamiltonian m γ g) =
      xyNegSectorUnnormGibbs m β γ g := by
  rw [xyNegSectorHamiltonian_def, ← Matrix.multiKroneckerSum_smul]
  have hblocks : ((- (β : ℂ)) • fun i : NegModeIdx m ↦
      Matrix.fromBlocks (xyNegModeHamPosBlock m γ g i) 0 0 (xyNegModeHamNegBlock m g i)) =
      fun i : NegModeIdx m ↦ Matrix.fromBlocks ((- (β : ℂ)) • xyNegModeHamPosBlock m γ g i) 0 0
        ((- (β : ℂ)) • xyNegModeHamNegBlock m g i) := by
    funext i; simp only [Pi.smul_apply, smul_fromBlocks_zero]
  rw [hblocks, negParityProj_mul_exp_multiKroneckerSum, xyNegSectorUnnormGibbs_def]
  congr 1 <;> funext i <;> rcases i with j | (_ | _)
  · rfl
  · exact exp_neg_smul_fin_one_const β (1 - g) (β * (g - 1)) (by ring)
  · exact exp_neg_smul_fin_one_const β (-1 - g) (β * (g + 1)) (by ring)
  · simp only [xyNegModeHamNegBlock, xyNegModeGibbsNegBlock, smul_zero, NormedSpace.exp_zero]
  · exact exp_neg_smul_fin_one_const β (g - 1) (β * (1 - g)) (by ring)
  · exact exp_neg_smul_fin_one_const β (1 + g) (-β * (g + 1)) (by ring)

/-- Full parity-decomposed unnormalized Gibbs state
$\tilde{\rho}_{\mathrm{Gibbs}}(\beta, \gamma, g) =
\tilde{\rho}_{\mathrm{Gibbs}}^+ \oplus \tilde{\rho}_{\mathrm{Gibbs}}^-$. -/
def xyUnnormGibbs (m : ℕ) (β γ g : ℝ) :
    Matrix
      (ParityTensorIdx (fun _ : Fin m ↦ Fin 2) (fun _ : Fin m ↦ Fin 2) ⊕
        ParityTensorIdx (NegModeDim m) (NegModeDim m))
      (ParityTensorIdx (fun _ : Fin m ↦ Fin 2) (fun _ : Fin m ↦ Fin 2) ⊕
        ParityTensorIdx (NegModeDim m) (NegModeDim m)) ℂ :=
  Matrix.fromBlocks (xyPosSectorUnnormGibbs m β γ g) 0 0 (xyNegSectorUnnormGibbs m β γ g)

/-- Definitional expansion of `xyUnnormGibbs`. -/
theorem xyUnnormGibbs_def (m : ℕ) (β γ g : ℝ) :
    xyUnnormGibbs m β γ g =
      Matrix.fromBlocks (xyPosSectorUnnormGibbs m β γ g) 0 0 (xyNegSectorUnnormGibbs m β γ g) := by
  rfl

private lemma posSemidef_fin_one_exp (r : ℝ) :
    (Matrix.of fun _ _ : Fin 1 ↦ (Real.exp r : ℂ)).PosSemidef := by
  have hdiag : (Matrix.of fun _ _ : Fin 1 ↦ (Real.exp r : ℂ)) =
      Matrix.diagonal (fun _ : Fin 1 ↦ (Real.exp r : ℂ)) := by
    ext i j; fin_cases i; fin_cases j; rfl
  rw [hdiag]; exact (Matrix.posDef_diagonal_iff.mpr fun _ ↦
    RCLike.ofReal_pos.mpr (Real.exp_pos r)).posSemidef

/-- `xyPosSectorUnnormGibbs m β γ g` is positive semidefinite. -/
theorem posSemidef_xyPosSectorUnnormGibbs (m : ℕ) (β γ g : ℝ) :
    (xyPosSectorUnnormGibbs m β γ g).PosSemidef :=
  posSemidef_posParityTensor (fun j ↦ posSemidef_xyModeGibbsPosBlock β γ g (posMomentum m j))
    (fun _ ↦ Matrix.PosSemidef.one)

/-- `xyNegSectorUnnormGibbs m β γ g` is positive semidefinite. -/
theorem posSemidef_xyNegSectorUnnormGibbs (m : ℕ) (β γ g : ℝ) :
    (xyNegSectorUnnormGibbs m β γ g).PosSemidef := by
  refine posSemidef_negParityTensor (fun i ↦ ?_) (fun i ↦ ?_) <;> rcases i with _ | (_ | _)
  · exact posSemidef_xyModeGibbsPosBlock β γ g (negMomentum m _)
  · exact posSemidef_fin_one_exp _
  · exact posSemidef_fin_one_exp _
  · exact Matrix.PosSemidef.one
  all_goals exact posSemidef_fin_one_exp _

/-- `xyUnnormGibbs m β γ g` is positive semidefinite. -/
theorem posSemidef_xyUnnormGibbs (m : ℕ) (β γ g : ℝ) :
    (xyUnnormGibbs m β γ g).PosSemidef :=
  posSemidef_fromBlocks_zero (posSemidef_xyPosSectorUnnormGibbs m β γ g)
    (posSemidef_xyNegSectorUnnormGibbs m β γ g)

/-- Positive fermionic partition term
$Z_F^+(\beta, \gamma, g) = \prod_{k \in \mathbf{K}^+} 2 \cosh(\beta \epsilon_k(\gamma, g))$. -/
def partitionPosFermionic (m : ℕ) (β γ g : ℝ) : ℝ :=
  ∏ k : FullPosMomentumIdx m, 2 * Real.cosh (β * xyModeEnergy γ g (fullPosMomentum m k))

/-- Definitional expansion of `partitionPosFermionic`. -/
theorem partitionPosFermionic_def (m : ℕ) (β γ g : ℝ) : partitionPosFermionic m β γ g =
    ∏ k : FullPosMomentumIdx m, 2 * Real.cosh (β * xyModeEnergy γ g (fullPosMomentum m k)) := by rfl

/-- Positive boundary partition term
$Z_B^+(\beta, \gamma, g) = \prod_{k \in \mathbf{K}^+} 2 \sinh(\beta \epsilon_k(\gamma, g))$. -/
def partitionPosBoundary (m : ℕ) (β γ g : ℝ) : ℝ :=
  ∏ k : FullPosMomentumIdx m, 2 * Real.sinh (β * xyModeEnergy γ g (fullPosMomentum m k))

/-- Definitional expansion of `partitionPosBoundary`. -/
theorem partitionPosBoundary_def (m : ℕ) (β γ g : ℝ) : partitionPosBoundary m β γ g =
    ∏ k : FullPosMomentumIdx m, 2 * Real.sinh (β * xyModeEnergy γ g (fullPosMomentum m k)) := by rfl

/-- Negative fermionic partition term
$Z_F^-(\beta, \gamma, g) = \prod_{k \in \mathbf{K}^-} 2 \cosh(\beta \epsilon_k(\gamma, g))$. -/
def partitionNegFermionic (m : ℕ) (β γ g : ℝ) : ℝ :=
  ∏ k : FullNegMomentumIdx m, 2 * Real.cosh (β * fullNegModeEnergy m γ g k)

/-- Definitional expansion of `partitionNegFermionic`. -/
theorem partitionNegFermionic_def (m : ℕ) (β γ g : ℝ) :
    partitionNegFermionic m β γ g =
      ∏ k : FullNegMomentumIdx m, 2 * Real.cosh (β * fullNegModeEnergy m γ g k) := by rfl

/-- Negative boundary partition term
$Z_B^-(\beta, \gamma, g) = \prod_{k \in \mathbf{K}^-} 2 \sinh(\beta \epsilon_k(\gamma, g))$. -/
def partitionNegBoundary (m : ℕ) (β γ g : ℝ) : ℝ :=
  ∏ k : FullNegMomentumIdx m, 2 * Real.sinh (β * fullNegModeEnergy m γ g k)

/-- Definitional expansion of `partitionNegBoundary`. -/
theorem partitionNegBoundary_def (m : ℕ) (β γ g : ℝ) :
    partitionNegBoundary m β γ g =
      ∏ k : FullNegMomentumIdx m, 2 * Real.sinh (β * fullNegModeEnergy m γ g k) := by rfl

/-- Exact canonical partition function
$Z(\beta, \gamma, g) = \frac{1}{2}(Z_F^+ + Z_B^+ + Z_F^- - Z_B^-)$ for even chain length
$N = 2m$. -/
def xyPartitionFunction (m : ℕ) (β γ g : ℝ) : ℝ :=
  (partitionPosFermionic m β γ g + partitionPosBoundary m β γ g +
    partitionNegFermionic m β γ g - partitionNegBoundary m β γ g) / 2

/-- Definitional expansion of `xyPartitionFunction`. -/
theorem xyPartitionFunction_def (m : ℕ) (β γ g : ℝ) :
    xyPartitionFunction m β γ g =
      (partitionPosFermionic m β γ g + partitionPosBoundary m β γ g +
        partitionNegFermionic m β γ g - partitionNegBoundary m β γ g) / 2 := by rfl

private lemma exp_mul_exp_neg (x : ℝ) : Real.exp x * Real.exp (-x) = 1 := by
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

private lemma two_cosh_two_mul_add_two (x : ℝ) :
    2 * Real.cosh (2 * x) + 2 = (2 * Real.cosh x) * (2 * Real.cosh x) := by
  rw [Real.cosh_eq, Real.cosh_eq]
  have hexp : Real.exp (2 * x) = Real.exp x * Real.exp x := by rw [two_mul, Real.exp_add]
  have hexpn : Real.exp (-(2 * x)) = Real.exp (-x) * Real.exp (-x) := by
    rw [show -(2 * x) = -x + -x by ring, Real.exp_add]
  rw [hexp, hexpn]; nlinarith [exp_mul_exp_neg x]

private lemma two_cosh_two_mul_sub_two (x : ℝ) :
    2 * Real.cosh (2 * x) - 2 = (2 * Real.sinh x) * (2 * Real.sinh x) := by
  rw [Real.cosh_eq, Real.sinh_eq]
  have hexp : Real.exp (2 * x) = Real.exp x * Real.exp x := by rw [two_mul, Real.exp_add]
  have hexpn : Real.exp (-(2 * x)) = Real.exp (-x) * Real.exp (-x) := by
    rw [show -(2 * x) = -x + -x by ring, Real.exp_add]
  rw [hexp, hexpn]; nlinarith [exp_mul_exp_neg x]

private lemma exp_add_exp_neg_eq_two_cosh (x : ℝ) :
    Real.exp x + Real.exp (-x) = 2 * Real.cosh x := by rw [Real.cosh_eq]; ring

private lemma exp_sub_exp_neg_eq_two_sinh (x : ℝ) :
    Real.exp x - Real.exp (-x) = 2 * Real.sinh x := by rw [Real.sinh_eq]; ring

/-- Positive-parity sector trace formula:
$\mathrm{Tr}\,\tilde{\rho}_{\mathrm{Gibbs}}^+ = \frac{1}{2}(Z_F^+ + Z_B^+)$. -/
theorem trace_xyPosSectorUnnormGibbs (m : ℕ) (β γ g : ℝ) :
    (xyPosSectorUnnormGibbs m β γ g).trace =
      (((partitionPosFermionic m β γ g + partitionPosBoundary m β γ g) / 2 : ℝ) : ℂ) := by
  rw [xyPosSectorUnnormGibbs_def, trace_posParityTensor]
  have htr1 : (1 : Matrix (Fin 2) (Fin 2) ℂ).trace = ((2 : ℝ) : ℂ) := by
    rw [Matrix.trace_one, Fintype.card_fin]; norm_num
  have hplus : ∏ j : Fin m, ((xyModeGibbsPosBlock β γ g (posMomentum m j)).trace +
        (1 : Matrix (Fin 2) (Fin 2) ℂ).trace) = (partitionPosFermionic m β γ g : ℂ) := by
    simp only [trace_xyModeGibbsPosBlock, htr1, ← Complex.ofReal_add, ← Complex.ofReal_prod]
    refine congrArg ((↑) : ℝ → ℂ) ?_
    rw [partitionPosFermionic_def, Fintype.prod_sum_type]
    simp only [fullPosMomentum_apply_inl, fullPosMomentum_apply_inr, xyModeEnergy_neg]
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ by
      simpa only [mul_assoc] using two_cosh_two_mul_add_two (β * xyModeEnergy γ g (posMomentum m j))
  have hminus : ∏ j : Fin m, ((xyModeGibbsPosBlock β γ g (posMomentum m j)).trace -
        (1 : Matrix (Fin 2) (Fin 2) ℂ).trace) = (partitionPosBoundary m β γ g : ℂ) := by
    simp only [trace_xyModeGibbsPosBlock, htr1, ← Complex.ofReal_sub, ← Complex.ofReal_prod]
    refine congrArg ((↑) : ℝ → ℂ) ?_
    rw [partitionPosBoundary_def, Fintype.prod_sum_type]
    simp only [fullPosMomentum_apply_inl, fullPosMomentum_apply_inr, xyModeEnergy_neg]
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ by
      simpa only [mul_assoc] using two_cosh_two_mul_sub_two (β * xyModeEnergy γ g (posMomentum m j))
  rw [hplus, hminus]; push_cast; ring

/-- Negative-parity sector trace formula:
$\mathrm{Tr}\,\tilde{\rho}_{\mathrm{Gibbs}}^- = \frac{1}{2}(Z_F^- - Z_B^-)$. -/
theorem trace_xyNegSectorUnnormGibbs (m : ℕ) (β γ g : ℝ) :
    (xyNegSectorUnnormGibbs m β γ g).trace =
      (((partitionNegFermionic m β γ g - partitionNegBoundary m β γ g) / 2 : ℝ) : ℂ) := by
  rw [xyNegSectorUnnormGibbs_def, trace_negParityTensor]
  have htr1 : (1 : Matrix (Fin 2) (Fin 2) ℂ).trace = ((2 : ℝ) : ℂ) := by
    rw [Matrix.trace_one, Fintype.card_fin]; norm_num
  have htr_fin1 (r : ℝ) : (Matrix.of fun _ _ : Fin 1 ↦ (r : ℂ)).trace = (r : ℂ) := by
    simp [Matrix.trace]
  have hplus : ∏ i : NegModeIdx m,
      ((xyNegModeGibbsPosBlock m β γ g i).trace + (xyNegModeGibbsNegBlock m β g i).trace) =
      (partitionNegFermionic m β γ g : ℂ) := by
    rw [Fintype.prod_sum_type, Fintype.prod_bool]
    simp only [xyNegModeGibbsPosBlock, xyNegModeGibbsNegBlock, trace_xyModeGibbsPosBlock, htr1,
      htr_fin1, ← Complex.ofReal_add, ← Complex.ofReal_prod, ← Complex.ofReal_mul]
    refine congrArg ((↑) : ℝ → ℂ) ?_
    rw [partitionNegFermionic_def, Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_bool]
    simp only [fullNegModeEnergy_apply_inl_inl, fullNegModeEnergy_apply_inl_inr,
      fullNegModeEnergy_apply_inr_false, fullNegModeEnergy_apply_inr_true]
    rw [← Finset.prod_mul_distrib]; congr 1
    · exact Finset.prod_congr rfl fun j _ ↦ by
        simpa only [mul_assoc] using
          two_cosh_two_mul_add_two (β * xyModeEnergy γ g (negMomentum m j))
    · rw [show -β * (g + 1) = -(β * (g + 1)) by ring, show β * (1 - g) = -(β * (g - 1)) by ring,
        exp_add_exp_neg_eq_two_cosh, exp_add_exp_neg_eq_two_cosh,
        xyBoundaryEnergyPi_def, xyBoundaryEnergyZero_def]
  have hminus : ∏ i : NegModeIdx m,
      ((xyNegModeGibbsPosBlock m β γ g i).trace - (xyNegModeGibbsNegBlock m β g i).trace) =
      (partitionNegBoundary m β γ g : ℂ) := by
    rw [Fintype.prod_sum_type, Fintype.prod_bool]
    simp only [xyNegModeGibbsPosBlock, xyNegModeGibbsNegBlock, trace_xyModeGibbsPosBlock, htr1,
      htr_fin1, ← Complex.ofReal_sub, ← Complex.ofReal_prod, ← Complex.ofReal_mul]
    refine congrArg ((↑) : ℝ → ℂ) ?_
    rw [partitionNegBoundary_def, Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_bool]
    simp only [fullNegModeEnergy_apply_inl_inl, fullNegModeEnergy_apply_inl_inr,
      fullNegModeEnergy_apply_inr_false, fullNegModeEnergy_apply_inr_true]
    rw [← Finset.prod_mul_distrib]; congr 1
    · exact Finset.prod_congr rfl fun j _ ↦ by
        simpa only [mul_assoc] using
          two_cosh_two_mul_sub_two (β * xyModeEnergy γ g (negMomentum m j))
    · rw [show -β * (g + 1) = -(β * (g + 1)) by ring, show β * (1 - g) = -(β * (g - 1)) by ring,
        exp_sub_exp_neg_eq_two_sinh, exp_sub_exp_neg_eq_two_sinh,
        xyBoundaryEnergyPi_def, xyBoundaryEnergyZero_def]
  rw [hplus, hminus]; push_cast; ring

/-- Exact four-term partition function theorem:
$\mathrm{Tr}\,\tilde{\rho}_{\mathrm{Gibbs}}(\beta, \gamma, g) = Z(\beta, \gamma, g)$. -/
theorem trace_xyUnnormGibbs (m : ℕ) (β γ g : ℝ) :
    (xyUnnormGibbs m β γ g).trace = (xyPartitionFunction m β γ g : ℂ) := by
  have htr : (Matrix.fromBlocks (xyPosSectorUnnormGibbs m β γ g) 0 0
      (xyNegSectorUnnormGibbs m β γ g)).trace =
      (xyPosSectorUnnormGibbs m β γ g).trace + (xyNegSectorUnnormGibbs m β γ g).trace := by
    simp [Matrix.trace]
  rw [xyUnnormGibbs_def, htr, trace_xyPosSectorUnnormGibbs,
    trace_xyNegSectorUnnormGibbs, xyPartitionFunction_def]
  push_cast; ring

/-- Strict positivity of the positive-fermionic (PPA) partition function
$Z_F^+(\beta, \gamma, g) > 0$. -/
theorem partitionPosFermionic_pos (m : ℕ) (β γ g : ℝ) : 0 < partitionPosFermionic m β γ g :=
  Finset.prod_pos fun k _ ↦ mul_pos (by norm_num) (Real.cosh_pos _)

private lemma abs_sinh_lt_cosh (x : ℝ) : |Real.sinh x| < Real.cosh x := by
  have hsq : Real.cosh x ^ 2 - Real.sinh x ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq x
  have hpos : 0 < Real.cosh x := Real.cosh_pos x
  have hsq_abs : |Real.sinh x| ^ 2 = Real.sinh x ^ 2 := sq_abs _
  nlinarith

private lemma abs_prod_two_sinh_lt_prod_two_cosh {ι : Type*} [Fintype ι]
    (hι : (Finset.univ : Finset ι).Nonempty) (f : ι → ℝ) :
    |∏ i : ι, 2 * Real.sinh (f i)| < ∏ i : ι, 2 * Real.cosh (f i) := by
  by_cases h0 : ∃ i : ι, 2 * Real.sinh (f i) = 0
  · obtain ⟨i, hi⟩ := h0
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hi, abs_zero]
    exact Finset.prod_pos fun _ _ ↦ mul_pos (by norm_num) (Real.cosh_pos _)
  · push Not at h0; rw [Finset.abs_prod]
    refine Finset.prod_lt_prod_of_nonempty₀ (fun i _ ↦ abs_pos.mpr (h0 i)) (fun i _ ↦ ?_) hι
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_lt_mul_of_pos_left (abs_sinh_lt_cosh _) (by norm_num)

/-- Strict positivity of the exact canonical partition function $Z(\beta, \gamma, g) > 0$. -/
theorem xyPartitionFunction_pos (m : ℕ) (β γ g : ℝ) : 0 < xyPartitionFunction m β γ g := by
  have hpos_sector : 0 < partitionPosFermionic m β γ g + partitionPosBoundary m β γ g := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [partitionPosFermionic_def, partitionPosBoundary_def]
    · have hne : (Finset.univ : Finset (FullPosMomentumIdx m)).Nonempty :=
        ⟨Sum.inl ⟨0, hm⟩, Finset.mem_univ _⟩
      have hle := abs_prod_two_sinh_lt_prod_two_cosh hne
        (fun k ↦ β * xyModeEnergy γ g (fullPosMomentum m k))
      rw [← partitionPosBoundary_def, ← partitionPosFermionic_def] at hle
      linarith [neg_abs_le (partitionPosBoundary m β γ g)]
  have hneg_sector : 0 < partitionNegFermionic m β γ g - partitionNegBoundary m β γ g := by
    have hne : (Finset.univ : Finset (FullNegMomentumIdx m)).Nonempty :=
      ⟨Sum.inr false, Finset.mem_univ _⟩
    have hle := abs_prod_two_sinh_lt_prod_two_cosh hne (fun k ↦ β * fullNegModeEnergy m γ g k)
    rw [← partitionNegBoundary_def, ← partitionNegFermionic_def] at hle
    linarith [le_abs_self (partitionNegBoundary m β γ g)]
  rw [xyPartitionFunction_def]; linarith

/-- Field reflection symmetry $Z(\beta, \gamma, -g) = Z(\beta, \gamma, g)$. -/
theorem xyPartitionFunction_neg_field (m : ℕ) (β γ g : ℝ) :
    xyPartitionFunction m β γ (-g) = xyPartitionFunction m β γ g := by
  have hswap (γ g k : ℝ) : xyModeEnergy γ g (Real.pi - k) = xyModeEnergy γ (-g) k := by
    rw [← xyModeEnergy_pi_sub, sub_sub_cancel]
  have hpos_eq (f : ℝ → ℝ) :
      (∏ j : Fin m, f (β * xyModeEnergy γ (-g) (posMomentum m j))) =
        ∏ j : Fin m, f (β * xyModeEnergy γ g (posMomentum m j)) :=
    Fintype.prod_equiv Fin.revPerm _ _ fun j ↦ by rw [Fin.revPerm_apply, posMomentum_rev, hswap]
  have hneg_eq (f : ℝ → ℝ) :
      (∏ j : Fin (m - 1), f (β * xyModeEnergy γ (-g) (negMomentum m j))) =
        ∏ j : Fin (m - 1), f (β * xyModeEnergy γ g (negMomentum m j)) :=
    Fintype.prod_equiv Fin.revPerm _ _ fun j ↦ by rw [Fin.revPerm_apply, negMomentum_rev, hswap]
  have hpos_prod (f : ℝ → ℝ) :
      (∏ k : FullPosMomentumIdx m, 2 * f (β * xyModeEnergy γ (-g) (fullPosMomentum m k))) =
        ∏ k : FullPosMomentumIdx m, 2 * f (β * xyModeEnergy γ g (fullPosMomentum m k)) := by
    rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
    simp only [fullPosMomentum_apply_inl, fullPosMomentum_apply_inr, xyModeEnergy_neg]
    rw [hpos_eq (fun x ↦ 2 * f x)]
  have hneg_prod (f : ℝ → ℝ) (hpar : (∀ x, f (-x) = f x) ∨ (∀ x, f (-x) = -f x)) :
      (∏ k : FullNegMomentumIdx m, 2 * f (β * fullNegModeEnergy m γ (-g) k)) =
        ∏ k : FullNegMomentumIdx m, 2 * f (β * fullNegModeEnergy m γ g k) := by
    rw [Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_sum_type,
      Fintype.prod_bool, Fintype.prod_bool]
    simp only [fullNegModeEnergy_apply_inl_inl, fullNegModeEnergy_apply_inl_inr,
      fullNegModeEnergy_apply_inr_false, fullNegModeEnergy_apply_inr_true,
      xyBoundaryEnergyZero_neg, xyBoundaryEnergyPi_neg, mul_neg]
    rcases hpar with hpar | hpar <;> simp only [hpar] <;>
      · rw [hneg_eq (fun x ↦ 2 * f x)]; ring
  rw [xyPartitionFunction_def, partitionPosFermionic_def, partitionPosBoundary_def,
    partitionNegFermionic_def, partitionNegBoundary_def, hpos_prod Real.cosh, hpos_prod Real.sinh,
    hneg_prod Real.cosh (Or.inl Real.cosh_neg), hneg_prod Real.sinh (Or.inr Real.sinh_neg),
    xyPartitionFunction_def, partitionPosFermionic_def, partitionPosBoundary_def,
    partitionNegFermionic_def, partitionNegBoundary_def]

/-- Field reflection symmetry of the positive-fermionic (PPA) partition function:
$Z_F^+(\beta, \gamma, -g) = Z_F^+(\beta, \gamma, g)$. -/
theorem partitionPosFermionic_neg_field (m : ℕ) (β γ g : ℝ) :
    partitionPosFermionic m β γ (-g) = partitionPosFermionic m β γ g := by
  have hswap (γ g k : ℝ) : xyModeEnergy γ g (Real.pi - k) = xyModeEnergy γ (-g) k := by
    rw [← xyModeEnergy_pi_sub, sub_sub_cancel]
  rw [partitionPosFermionic_def, partitionPosFermionic_def, Fintype.prod_sum_type,
    Fintype.prod_sum_type]
  simp only [fullPosMomentum_apply_inl, fullPosMomentum_apply_inr, xyModeEnergy_neg]
  have heq : (∏ j : Fin m, 2 * Real.cosh (β * xyModeEnergy γ (-g) (posMomentum m j))) =
      ∏ j : Fin m, 2 * Real.cosh (β * xyModeEnergy γ g (posMomentum m j)) :=
    Fintype.prod_equiv Fin.revPerm _ _ fun j ↦ by rw [Fin.revPerm_apply, posMomentum_rev, hswap]
  rw [heq]

/-- Normalized canonical Gibbs density matrix
$\rho_{\mathrm{Gibbs}}(\beta, \gamma, g) = Z(\beta, \gamma, g)^{-1}
\tilde{\rho}_{\mathrm{Gibbs}}(\beta, \gamma, g)$. -/
def xyGibbsDensity (m : ℕ) (β γ g : ℝ) :
    Matrix
      (ParityTensorIdx (fun _ : Fin m ↦ Fin 2) (fun _ : Fin m ↦ Fin 2) ⊕
        ParityTensorIdx (NegModeDim m) (NegModeDim m))
      (ParityTensorIdx (fun _ : Fin m ↦ Fin 2) (fun _ : Fin m ↦ Fin 2) ⊕
        ParityTensorIdx (NegModeDim m) (NegModeDim m)) ℂ :=
  ((xyPartitionFunction m β γ g : ℂ)⁻¹) • xyUnnormGibbs m β γ g

/-- Definitional expansion of `xyGibbsDensity`. -/
theorem xyGibbsDensity_def (m : ℕ) (β γ g : ℝ) : xyGibbsDensity m β γ g =
    ((xyPartitionFunction m β γ g : ℂ)⁻¹) • xyUnnormGibbs m β γ g := by rfl

/-- The normalized canonical Gibbs matrix `xyGibbsDensity m β γ g` is a quantum density matrix
(`PosSemidef` and unit trace). -/
theorem isDensityMatrix_xyGibbsDensity (m : ℕ) (β γ g : ℝ) :
    (xyGibbsDensity m β γ g).IsDensityMatrix := by
  have hz : 0 < xyPartitionFunction m β γ g := xyPartitionFunction_pos m β γ g
  refine Matrix.isDensityMatrix_iff.mpr ⟨?_, ?_⟩
  · have hsmul : xyGibbsDensity m β γ g =
        ((xyPartitionFunction m β γ g)⁻¹ : ℝ) • xyUnnormGibbs m β γ g := by
      ext i j; simp [xyGibbsDensity_def, Complex.real_smul]
    rw [hsmul]; exact (posSemidef_xyUnnormGibbs m β γ g).smul (inv_nonneg.mpr hz.le)
  · rw [xyGibbsDensity_def, Matrix.trace_smul, trace_xyUnnormGibbs, smul_eq_mul,
      ← Complex.ofReal_inv, ← Complex.ofReal_mul, inv_mul_cancel₀ hz.ne', Complex.ofReal_one]

end CanonicalGibbs

end Papers.arxiv_2105_05055
