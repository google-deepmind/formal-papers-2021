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

public import Papers.arxiv_2105_05055.ParityTensor

import TauCeti.Analysis.Matrix.Exponential.Block
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Exponentials, Square Roots, and Traces of Parity-Projected Tensor Products

This module formalizes Propositions 2 and 3 of Section 3 (``) and the
parity-projected square-root and Uhlmann sandwich commutation identities of Section 4
(``) of Białończyk, Gómez-Ruiz, and del Campo, *Uhlmann Fidelity and Fidelity
Susceptibility for Integrable Spin Chains at Finite Temperature: Exact Results*,
New J. Phys. 23, 093033 (2021) (`arXiv:2105.05055v2`).

## Main declarations

* `Papers.arxiv_2105_05055.posParityProj_mul_exp_multiKroneckerSum`,
  `Papers.arxiv_2105_05055.negParityProj_mul_exp_multiKroneckerSum`: parity-projected
  exponentials of multi-factor Kronecker sums of parity-preserving mode operators.
* `Papers.arxiv_2105_05055.posSemidef_posParityTensor`,
  `Papers.arxiv_2105_05055.posSemidef_negParityTensor`,
  `Papers.arxiv_2105_05055.posParityTensor_sqrt_mul_self`,
  `Papers.arxiv_2105_05055.negParityTensor_sqrt_mul_self`,
  `Papers.arxiv_2105_05055.cfc_sqrt_posParityTensor`,
  `Papers.arxiv_2105_05055.cfc_sqrt_negParityTensor`,
  `Papers.arxiv_2105_05055.cfc_sqrt_sandwich_posParityTensor`,
  `Papers.arxiv_2105_05055.cfc_sqrt_sandwich_negParityTensor`: positive semidefiniteness,
  square-root commutation, and Uhlmann fidelity sandwich commutation.
* `Papers.arxiv_2105_05055.exp_posParityTensor_ne_posParityTensor_exp`,
  `Papers.arxiv_2105_05055.posParityProj_mul_exp_posParityTensor_ne_posParityTensor_exp`: explicit
  counterexamples to the literal tensor-product exponential notation in Proposition 2.
* `Papers.arxiv_2105_05055.trace_posParityTensor`,
  `Papers.arxiv_2105_05055.trace_negParityTensor`: closed-form traces of positive and negative
  parity-projected tensor products.

## Source correspondence

* Section 3 (``), Proposition 2 (``):
  `posParityProj_mul_exp_multiKroneckerSum`, `negParityProj_mul_exp_multiKroneckerSum`,
  `exp_posParityTensor_ne_posParityTensor_exp`,
  `posParityProj_mul_exp_posParityTensor_ne_posParityTensor_exp`.
* Section 3 (``), Proposition 3 (``, ``,
  ``): `trace_posParityTensor`, `trace_negParityTensor`.
* Section 4 (``), ``: `posParityTensor_sqrt_mul_self`,
  `negParityTensor_sqrt_mul_self`, `cfc_sqrt_posParityTensor`, `cfc_sqrt_negParityTensor`,
  `cfc_sqrt_sandwich_posParityTensor`, `cfc_sqrt_sandwich_negParityTensor`.

## Formalization Notes

* In Section 3, Proposition 2 (``), the printed identities
  $\exp \mathcal{P}(\bigotimes_{i=1}^n O_{k_i}) = \mathcal{P}(\bigotimes_{i=1}^n \exp O_{k_i})$ and
  $\exp \mathcal{N}(\bigotimes_{i=1}^n O_{k_i}) = \mathcal{N}(\bigotimes_{i=1}^n \exp O_{k_i})$
  fail literally with the tensor product inside $\exp(\cdot)$ both because $\exp(0) = I$ on the
  complementary parity sector (`exp_posParityTensor_ne_posParityTensor_exp`) and because tensor
  products multiply rather than add eigenvalues across $n \ge 2$ modes
  (`posParityProj_mul_exp_posParityTensor_ne_posParityTensor_exp`). As used in Example 1
  (``), the valid generator is the multi-factor Kronecker sum of
  mode operators (`posParityProj_mul_exp_multiKroneckerSum`,
  `negParityProj_mul_exp_multiKroneckerSum`).
-/

public section
noncomputable section

open NormedSpace
open scoped ComplexOrder Kronecker Matrix MatrixOrder

namespace Papers.arxiv_2105_05055

section ParityCalculus
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {dp dn : ι → Type*}
  [∀ i, Fintype (dp i)] [∀ i, Fintype (dn i)]
  [∀ i, DecidableEq (dp i)] [∀ i, DecidableEq (dn i)]

/-! ### 1. Exponentials of Multi-Factor Kronecker Sums -/

/-- Projecting the matrix exponential of a multi-factor Kronecker sum of block-diagonal mode
operators $O_i = O_i^{(p)} \oplus O_i^{(n)}$ onto the positive-parity subspace yields
$\mathcal{P}(\bigotimes_i \exp O_i)$. -/
theorem posParityProj_mul_exp_multiKroneckerSum
    (Op : ∀ i, Matrix (dp i) (dp i) ℂ) (On : ∀ i, Matrix (dn i) (dn i) ℂ) :
    posParityProj *
        exp (Matrix.multiKroneckerSum (fun i ↦ Matrix.fromBlocks (Op i) 0 0 (On i))) =
      posParityTensor (fun i ↦ exp (Op i)) (fun i ↦ exp (On i)) := by
  rw [Matrix.exp_multiKroneckerSum, posParityTensor_def]
  congr 2; funext i
  exact Matrix.exp_fromBlocks_diagonal (Op i) (On i)

/-- Projecting the matrix exponential of a multi-factor Kronecker sum of block-diagonal mode
operators $O_i = O_i^{(p)} \oplus O_i^{(n)}$ onto the negative-parity subspace yields
$\mathcal{N}(\bigotimes_i \exp O_i)$. -/
theorem negParityProj_mul_exp_multiKroneckerSum
    (Op : ∀ i, Matrix (dp i) (dp i) ℂ) (On : ∀ i, Matrix (dn i) (dn i) ℂ) :
    negParityProj *
        exp (Matrix.multiKroneckerSum (fun i ↦ Matrix.fromBlocks (Op i) 0 0 (On i))) =
      negParityTensor (fun i ↦ exp (Op i)) (fun i ↦ exp (On i)) := by
  rw [Matrix.exp_multiKroneckerSum, negParityTensor_def]
  congr 2; funext i
  exact Matrix.exp_fromBlocks_diagonal (Op i) (On i)

/-! ### 2. Positive Semidefiniteness, Square Roots, and Uhlmann Sandwiches -/

/-- Positive semidefiniteness of `posParityTensor Op On` for positive semidefinite mode blocks
`Op i` and `On i`. -/
theorem posSemidef_posParityTensor
    {Op : ∀ i, Matrix (dp i) (dp i) ℂ} {On : ∀ i, Matrix (dn i) (dn i) ℂ}
    (hOp : ∀ i, (Op i).PosSemidef) (hOn : ∀ i, (On i).PosSemidef) :
    (posParityTensor Op On).PosSemidef := by
  have hM : (Matrix.piKronecker (fun i ↦ Matrix.fromBlocks (Op i) 0 0 (On i))).PosSemidef :=
    Matrix.PosSemidef.piKronecker fun i ↦ posSemidef_fromBlocks_zero (hOp i) (hOn i)
  have hconj : posParityTensor Op On =
      posParityProjᴴ *
        Matrix.piKronecker (fun i ↦ Matrix.fromBlocks (Op i) 0 0 (On i)) *
        posParityProj := by
    rw [posParityProj_conjTranspose, Matrix.mul_assoc,
      (commute_posParityProj_piKronecker_fromBlocks Op On).symm.eq,
      ← Matrix.mul_assoc, posParityProj_mul_self, posParityTensor_def]
  rw [hconj]
  exact hM.conjTranspose_mul_mul_same posParityProj

/-- Positive semidefiniteness of `negParityTensor Op On` for positive semidefinite mode blocks
`Op i` and `On i`. -/
theorem posSemidef_negParityTensor
    {Op : ∀ i, Matrix (dp i) (dp i) ℂ} {On : ∀ i, Matrix (dn i) (dn i) ℂ}
    (hOp : ∀ i, (Op i).PosSemidef) (hOn : ∀ i, (On i).PosSemidef) :
    (negParityTensor Op On).PosSemidef := by
  have hM : (Matrix.piKronecker (fun i ↦ Matrix.fromBlocks (Op i) 0 0 (On i))).PosSemidef :=
    Matrix.PosSemidef.piKronecker fun i ↦ posSemidef_fromBlocks_zero (hOp i) (hOn i)
  have hconj : negParityTensor Op On =
      negParityProjᴴ *
        Matrix.piKronecker (fun i ↦ Matrix.fromBlocks (Op i) 0 0 (On i)) *
        negParityProj := by
    rw [negParityProj_conjTranspose, Matrix.mul_assoc,
      (commute_negParityProj_piKronecker_fromBlocks Op On).symm.eq,
      ← Matrix.mul_assoc, negParityProj_mul_self, negParityTensor_def]
  rw [hconj]
  exact hM.conjTranspose_mul_mul_same negParityProj

/-- Square of the positive parity-projected tensor product of CFC square roots:
$(\mathcal{P}(\bigotimes_i \sqrt{O_i}))^2 = \mathcal{P}(\bigotimes_i O_i)$ for positive
semidefinite mode operators $O_i = O_i^{(p)} \oplus O_i^{(n)}$. -/
theorem posParityTensor_sqrt_mul_self
    {Op : ∀ i, Matrix (dp i) (dp i) ℂ} {On : ∀ i, Matrix (dn i) (dn i) ℂ}
    (hOp : ∀ i, (Op i).PosSemidef) (hOn : ∀ i, (On i).PosSemidef) :
    posParityTensor (fun i ↦ CFC.sqrt (Op i)) (fun i ↦ CFC.sqrt (On i)) *
        posParityTensor (fun i ↦ CFC.sqrt (Op i)) (fun i ↦ CFC.sqrt (On i)) =
      posParityTensor Op On := by
  rw [posParityTensor_mul_posParityTensor]
  congr 1 <;> funext i
  · exact CFC.sqrt_mul_sqrt_self (Op i) (hOp i).nonneg
  · exact CFC.sqrt_mul_sqrt_self (On i) (hOn i).nonneg

/-- Square of the negative parity-projected tensor product of CFC square roots:
$(\mathcal{N}(\bigotimes_i \sqrt{O_i}))^2 = \mathcal{N}(\bigotimes_i O_i)$ for positive
semidefinite mode operators $O_i = O_i^{(p)} \oplus O_i^{(n)}$. -/
theorem negParityTensor_sqrt_mul_self
    {Op : ∀ i, Matrix (dp i) (dp i) ℂ} {On : ∀ i, Matrix (dn i) (dn i) ℂ}
    (hOp : ∀ i, (Op i).PosSemidef) (hOn : ∀ i, (On i).PosSemidef) :
    negParityTensor (fun i ↦ CFC.sqrt (Op i)) (fun i ↦ CFC.sqrt (On i)) *
        negParityTensor (fun i ↦ CFC.sqrt (Op i)) (fun i ↦ CFC.sqrt (On i)) =
      negParityTensor Op On := by
  rw [negParityTensor_mul_negParityTensor]
  congr 1 <;> funext i
  · exact CFC.sqrt_mul_sqrt_self (Op i) (hOp i).nonneg
  · exact CFC.sqrt_mul_sqrt_self (On i) (hOn i).nonneg

/-- Square-root commutation for the positive parity-projected tensor product:
$\sqrt{\mathcal{P}(\bigotimes_i O_i)} = \mathcal{P}(\bigotimes_i \sqrt{O_i})$ for positive
semidefinite mode operators $O_i = O_i^{(p)} \oplus O_i^{(n)}$. -/
theorem cfc_sqrt_posParityTensor
    {Op : ∀ i, Matrix (dp i) (dp i) ℂ} {On : ∀ i, Matrix (dn i) (dn i) ℂ}
    (hOp : ∀ i, (Op i).PosSemidef) (hOn : ∀ i, (On i).PosSemidef) :
    CFC.sqrt (posParityTensor Op On) =
      posParityTensor (fun i ↦ CFC.sqrt (Op i)) (fun i ↦ CFC.sqrt (On i)) :=
  CFC.sqrt_unique (posParityTensor_sqrt_mul_self hOp hOn)
    (posSemidef_posParityTensor
      (fun i ↦ Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Op i)))
      (fun i ↦ Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (On i)))).nonneg

/-- Square-root commutation for the negative parity-projected tensor product:
$\sqrt{\mathcal{N}(\bigotimes_i O_i)} = \mathcal{N}(\bigotimes_i \sqrt{O_i})$ for positive
semidefinite mode operators $O_i = O_i^{(p)} \oplus O_i^{(n)}$. -/
theorem cfc_sqrt_negParityTensor
    {Op : ∀ i, Matrix (dp i) (dp i) ℂ} {On : ∀ i, Matrix (dn i) (dn i) ℂ}
    (hOp : ∀ i, (Op i).PosSemidef) (hOn : ∀ i, (On i).PosSemidef) :
    CFC.sqrt (negParityTensor Op On) =
      negParityTensor (fun i ↦ CFC.sqrt (Op i)) (fun i ↦ CFC.sqrt (On i)) :=
  CFC.sqrt_unique (negParityTensor_sqrt_mul_self hOp hOn)
    (posSemidef_negParityTensor
      (fun i ↦ Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Op i)))
      (fun i ↦ Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (On i)))).nonneg

/-- Uhlmann fidelity sandwich commutation for positive parity-projected tensor products: for
positive semidefinite mode operators $\rho_i, \sigma_i$,
$\sqrt{\sqrt{\mathcal{P}(\bigotimes_i \rho_i)}\,\mathcal{P}(\bigotimes_i \sigma_i)\,
\sqrt{\mathcal{P}(\bigotimes_i \rho_i)}} =
\mathcal{P}(\bigotimes_i \sqrt{\sqrt{\rho_i}\,\sigma_i\,\sqrt{\rho_i}})$. -/
theorem cfc_sqrt_sandwich_posParityTensor
    {ρp σp : ∀ i, Matrix (dp i) (dp i) ℂ} {ρn σn : ∀ i, Matrix (dn i) (dn i) ℂ}
    (hρp : ∀ i, (ρp i).PosSemidef) (hρn : ∀ i, (ρn i).PosSemidef)
    (hσp : ∀ i, (σp i).PosSemidef) (hσn : ∀ i, (σn i).PosSemidef) :
    CFC.sqrt (CFC.sqrt (posParityTensor ρp ρn) * posParityTensor σp σn *
        CFC.sqrt (posParityTensor ρp ρn)) =
      posParityTensor (fun i ↦ CFC.sqrt (CFC.sqrt (ρp i) * σp i * CFC.sqrt (ρp i)))
        (fun i ↦ CFC.sqrt (CFC.sqrt (ρn i) * σn i * CFC.sqrt (ρn i))) := by
  have hsand_p (i : ι) : (CFC.sqrt (ρp i) * σp i * CFC.sqrt (ρp i)).PosSemidef := by
    have h := (hσp i).conjTranspose_mul_mul_same (CFC.sqrt (ρp i))
    rwa [(Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (ρp i))).isHermitian.eq] at h
  have hsand_n (i : ι) : (CFC.sqrt (ρn i) * σn i * CFC.sqrt (ρn i)).PosSemidef := by
    have h := (hσn i).conjTranspose_mul_mul_same (CFC.sqrt (ρn i))
    rwa [(Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (ρn i))).isHermitian.eq] at h
  rw [cfc_sqrt_posParityTensor hρp hρn, posParityTensor_mul_posParityTensor,
    posParityTensor_mul_posParityTensor, cfc_sqrt_posParityTensor hsand_p hsand_n]

/-- Uhlmann fidelity sandwich commutation for negative parity-projected tensor products: for
positive semidefinite mode operators $\rho_i, \sigma_i$,
$\sqrt{\sqrt{\mathcal{N}(\bigotimes_i \rho_i)}\,\mathcal{N}(\bigotimes_i \sigma_i)\,
\sqrt{\mathcal{N}(\bigotimes_i \rho_i)}} =
\mathcal{N}(\bigotimes_i \sqrt{\sqrt{\rho_i}\,\sigma_i\,\sqrt{\rho_i}})$. -/
theorem cfc_sqrt_sandwich_negParityTensor
    {ρp σp : ∀ i, Matrix (dp i) (dp i) ℂ} {ρn σn : ∀ i, Matrix (dn i) (dn i) ℂ}
    (hρp : ∀ i, (ρp i).PosSemidef) (hρn : ∀ i, (ρn i).PosSemidef)
    (hσp : ∀ i, (σp i).PosSemidef) (hσn : ∀ i, (σn i).PosSemidef) :
    CFC.sqrt (CFC.sqrt (negParityTensor ρp ρn) * negParityTensor σp σn *
        CFC.sqrt (negParityTensor ρp ρn)) =
      negParityTensor (fun i ↦ CFC.sqrt (CFC.sqrt (ρp i) * σp i * CFC.sqrt (ρp i)))
        (fun i ↦ CFC.sqrt (CFC.sqrt (ρn i) * σn i * CFC.sqrt (ρn i))) := by
  have hsand_p (i : ι) : (CFC.sqrt (ρp i) * σp i * CFC.sqrt (ρp i)).PosSemidef := by
    have h := (hσp i).conjTranspose_mul_mul_same (CFC.sqrt (ρp i))
    rwa [(Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (ρp i))).isHermitian.eq] at h
  have hsand_n (i : ι) : (CFC.sqrt (ρn i) * σn i * CFC.sqrt (ρn i)).PosSemidef := by
    have h := (hσn i).conjTranspose_mul_mul_same (CFC.sqrt (ρn i))
    rwa [(Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (ρn i))).isHermitian.eq] at h
  rw [cfc_sqrt_negParityTensor hρp hρn, negParityTensor_mul_negParityTensor,
    negParityTensor_mul_negParityTensor, cfc_sqrt_negParityTensor hsand_p hsand_n]

/-! ### 3. Counterexamples to Literal Tensor-Product Exponential Notation -/

/-- Counterexample on `ι = Fin 1` with zero mode blocks showing that
$\exp(\mathcal{P}(0)) = I \ne P_+ = \mathcal{P}(\exp 0)$, because $\exp(\mathcal{P}(0))$ evaluates
to $e^0 = 1$ on the negative-parity sector whereas $\mathcal{P}(\exp 0)$ vanishes there. -/
theorem exp_posParityTensor_ne_posParityTensor_exp :
    let Op : ∀ _ : Fin 1, Matrix (Fin 1) (Fin 1) ℂ := fun _ ↦ 0
    let On : ∀ _ : Fin 1, Matrix (Fin 1) (Fin 1) ℂ := fun _ ↦ 0
    exp (posParityTensor Op On) ≠
      posParityTensor (fun i ↦ exp (Op i)) (fun i ↦ exp (On i)) := by
  intro Op On h
  have h0 : posParityTensor Op On = 0 := by
    ext x y; simp [posParityTensor_apply, Op, On]
  let x₀ : ParityTensorIdx (fun _ : Fin 1 ↦ Fin 1) (fun _ : Fin 1 ↦ Fin 1) :=
    fun _ ↦ Sum.inr 0
  have hentry := congr_fun₂ h x₀ x₀
  rw [h0, NormedSpace.exp_zero, Matrix.one_apply_eq, posParityTensor_apply] at hentry
  have hsign : configParitySign x₀ = -1 := by
    simp [configParitySign_def, x₀]
  rw [hsign] at hentry
  norm_num at hentry

/-- Counterexample on `ι = Fin 2` with identity mode blocks showing that even after projecting onto
the positive-parity subspace by `posParityProj`,
$P_+ \exp(\mathcal{P}(I \otimes I)) \ne \mathcal{P}(\exp I \otimes \exp I)$ because the diagonal
entry on an even-parity configuration is $e^1$ on the left and $e^2$ on the right. -/
theorem posParityProj_mul_exp_posParityTensor_ne_posParityTensor_exp :
    let Op : ∀ _ : Fin 2, Matrix (Fin 1) (Fin 1) ℂ := fun _ ↦ 1
    let On : ∀ _ : Fin 2, Matrix (Fin 1) (Fin 1) ℂ := fun _ ↦ 1
    posParityProj * exp (posParityTensor Op On) ≠
      posParityTensor (fun i ↦ exp (Op i)) (fun i ↦ exp (On i)) := by
  intro Op On h
  let xp : ParityTensorIdx (fun _ : Fin 2 ↦ Fin 1) (fun _ : Fin 2 ↦ Fin 1) :=
    fun _ ↦ Sum.inl 0
  have hsign : configParitySign xp = 1 := by
    simp [configParitySign_def, xp]
  have hP : posParityTensor Op On = posParityProj := by
    rw [posParityTensor_def, show (fun i : Fin 2 ↦ Matrix.fromBlocks (Op i) 0 0 (On i)) =
      fun _ ↦ (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ) from funext fun _ ↦ by
        simp [Op, On, Matrix.fromBlocks_one], Matrix.piKronecker_one, Matrix.mul_one]
  have hexp1 : exp (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0 = exp (1 : ℂ) := by
    have hdiag : (1 : Matrix (Fin 1) (Fin 1) ℂ) = Matrix.diagonal (fun _ ↦ (1 : ℂ)) := by
      ext i j; fin_cases i; fin_cases j; rfl
    rw [hdiag, Matrix.exp_diagonal, Matrix.diagonal_apply_eq, Pi.coe_exp]
  have hlhs : ((posParityProj * exp (posParityTensor Op On) :
      Matrix (ParityTensorIdx _ _) (ParityTensorIdx _ _) ℂ)) xp xp = exp (1 : ℂ) := by
    rw [hP, posParityProj_def, Matrix.exp_diagonal, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_apply_eq, Pi.coe_exp, hsign]
    norm_num
  have hrhs : posParityTensor (fun i ↦ exp (Op i)) (fun i ↦ exp (On i)) xp xp =
      exp (1 : ℂ) * exp (1 : ℂ) := by
    simp [posParityTensor_apply, hsign, xp, Op, hexp1, sq]
  have hentry := congr_fun₂ h xp xp
  rw [hlhs, hrhs] at hentry
  have hre : (exp (1 : ℂ)).re = Real.exp 1 := by
    rw [← Complex.exp_eq_exp_ℂ, ← Complex.ofReal_one, Complex.exp_ofReal_re]
  have hne0 : exp (1 : ℂ) ≠ 0 := by
    intro h0
    have := congrArg Complex.re h0
    rw [hre, Complex.zero_re] at this
    exact (Real.exp_pos 1).ne' this
  have hne1 : exp (1 : ℂ) ≠ 1 := by
    intro h1
    have := congrArg Complex.re h1
    rw [hre, Complex.one_re] at this
    linarith [Real.one_lt_exp_iff.mpr zero_lt_one]
  exact hne1 (mul_left_cancel₀ hne0 (by linear_combination -hentry))

/-! ### 4. Traces of Parity-Projected Tensor Products -/

/-- Closed-form trace of the positive parity-projected tensor product:
$\mathrm{Tr}\,\mathcal{P}\!\left(\bigotimes_{i \in \iota} O_i\right) = \frac{1}{2}\left(
\prod_{i \in \iota} (\mathrm{Tr}\,O_i^{(p)} + \mathrm{Tr}\,O_i^{(n)}) +
\prod_{i \in \iota} (\mathrm{Tr}\,O_i^{(p)} - \mathrm{Tr}\,O_i^{(n)})\right)$. -/
theorem trace_posParityTensor
    (Op : ∀ i, Matrix (dp i) (dp i) ℂ) (On : ∀ i, Matrix (dn i) (dn i) ℂ) :
    (posParityTensor Op On).trace =
      (1 / 2 : ℂ) *
        (∏ i : ι, ((Op i).trace + (On i).trace) +
          ∏ i : ι, ((Op i).trace - (On i).trace)) := by
  rw [posParityTensor_eq_half_smul_add, Matrix.trace_smul, Matrix.trace_add,
    Matrix.trace_piKronecker, Matrix.trace_piKronecker, smul_eq_mul]
  have htr : ∀ (i : ι) (A : Matrix (dp i) (dp i) ℂ) (D : Matrix (dn i) (dn i) ℂ),
      (Matrix.fromBlocks A 0 0 D).trace = A.trace + D.trace := by
    intro i A D; simp [Matrix.trace]
  congr 2 <;> refine Finset.prod_congr rfl fun i _ ↦ ?_
  · exact htr i (Op i) (On i)
  · rw [htr i, Matrix.trace_neg, sub_eq_add_neg]

/-- Closed-form trace of the negative parity-projected tensor product:
$\mathrm{Tr}\,\mathcal{N}\!\left(\bigotimes_{i \in \iota} O_i\right) = \frac{1}{2}\left(
\prod_{i \in \iota} (\mathrm{Tr}\,O_i^{(p)} + \mathrm{Tr}\,O_i^{(n)}) -
\prod_{i \in \iota} (\mathrm{Tr}\,O_i^{(p)} - \mathrm{Tr}\,O_i^{(n)})\right)$. -/
theorem trace_negParityTensor
    (Op : ∀ i, Matrix (dp i) (dp i) ℂ) (On : ∀ i, Matrix (dn i) (dn i) ℂ) :
    (negParityTensor Op On).trace =
      (1 / 2 : ℂ) *
        (∏ i : ι, ((Op i).trace + (On i).trace) -
          ∏ i : ι, ((Op i).trace - (On i).trace)) := by
  rw [negParityTensor_eq_half_smul_sub, Matrix.trace_smul, Matrix.trace_sub,
    Matrix.trace_piKronecker, Matrix.trace_piKronecker, smul_eq_mul]
  congr 2 <;> refine Finset.prod_congr rfl fun i _ ↦ ?_
  · simp [Matrix.trace]
  · have htr : (Matrix.fromBlocks (Op i) 0 0 (-On i)).trace =
        (Op i).trace + (-On i).trace := by simp [Matrix.trace]
    rw [htr, Matrix.trace_neg, sub_eq_add_neg]

end ParityCalculus
end Papers.arxiv_2105_05055
