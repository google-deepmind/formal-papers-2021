module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sahil Gopalkrishna Naik, Edwin Peter Lobo,
   Samrat Sen, Ramkrishna Patra, Mir Alimuddin, Tamal Guha, Some Sankar Bhattacharya, Manik
   Banik, "Composition of multipartite quantum systems: perspective from time-like paradigm",
   arXiv:2107.08675 (v2), https://arxiv.org/abs/2107.08675. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumEntropy.BlochSphere
public import Papers.arxiv_2107_08675.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two-Qubit $SEP$ Encoding States $\Omega[12]$, Base Measurement $\{E_1, E_2\}$, and Unitaries

This module formalizes the single-qubit Bloch states, the 12-state separable encoding ensemble
$\Omega[12]$, the binary $SEP$ measurement $\{E_1, E_2\}$, and the local unitary conjugation
framework on `Matrix.HermFrobenius (Fin 2 × Fin 2)` under standard Lean axioms:

1. **Pauli eigenstates and 12-state ensemble $\Omega[12]$**: single-qubit Bloch states, Pauli axes
   and unit eigenvectors with eigenvalues $\pm 1$, rank-one Bloch projectors, and the normalized
   12-state family `omega12State` in `sepTheory (Fin 2) (Fin 2)`.
2. **Base $SEP$ measurement $\{E_1, E_2\}$**: explicit $4 \times 4$ Hermitian matrices `sepBaseE1`
   and `sepBaseE2`, the Bloch expectation identities `(1 ± (n₁ m₁ - n₃ m₃)) / 2`, block-positivity
   and measurement validity in `sepTheory (Fin 2) (Fin 2)`, and perfect discrimination of
   $\{\omega_{xx}, \omega_{zz}\}$.
3. **Local unitary conjugation**: invariance of the $SEP$ effect cone and $SEP$ measurements under
   local unitaries $U_A \otimes U_B$, the eight single-qubit unitaries
   $A_0^y, A_0^z, B_0^x, B_0^y, A_1^y, A_1^z, B_1^x, B_1^y$, and their Pauli Bloch conjugation
   laws.

## Main declarations

- `hermBlochState`, `PauliAxis`, `pauliBlochVec`, `pauliEigenVec`, `pauli_mulVec_pauliEigenVec`,
  `pauliSingleState`, `vecMulVec_pauliEigenVec`, `Omega12Idx`, `omega12Equiv`, `omega12State`,
  `omega12Fin`, `omega12State_isNormalizedState`.
- `sepBaseE1`, `sepBaseE2`, `sepBaseE1_add_sepBaseE2`, `eq_sepm_E1`, `eq_sepm_E2`,
  `sepBaseE1_mem_maxSepProperCone`, `sepBaseE2_mem_maxSepProperCone`, `sepBaseMeasurement`,
  `sepBaseMeasurement_isMeasurement`, `sepBaseE1_E2_omega_xx_zz`.
- `observation_local_unitary_sepEffectCone`, `localUnitaryConj_sepMeasurement_isMeasurement`,
  `unitaryA0y`, `unitaryA0z`, `unitaryB0x`, `unitaryB0y`, `unitaryA1y`, `unitaryA1z`,
  `unitaryB1x`, `unitaryB1y`.

## Source correspondence

- `Manuscript.tex` (`arXiv:2107.08675v2`):
  - Theorem 1 outline (line 227) and Supplemental proof (lines 475–509): $\Omega[12]$,
    $E_1, E_2$, Eq. ``, and discrimination of $\{\omega_{xx}, \omega_{zz}\}$.
  - Supplemental Observation and unitaries $\mathcal{U}$ (lines 511–550):
    `observation_local_unitary_sepEffectCone` and `unitaryA0y`–`unitaryB1y`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2107_08675

open Complex Matrix QuantumInformation
open scoped ComplexOrder InnerProductSpace Kronecker

/-! ### 1. Bundled Bloch states, Pauli eigenstates, and $\Omega[12]$ -/

/-- Bundled single-qubit Bloch operator $\frac{1}{2}(I + \vec{n}\cdot\vec{\sigma})$ in
`Matrix.HermFrobenius (Fin 2)`. -/
def hermBlochState (v : Fin 3 → ℝ) : Matrix.HermFrobenius (Fin 2) :=
  Matrix.HermFrobenius.ofIsHermitian (blochState v) (isHermitian_blochState v)

/-- Underlying matrix of `hermBlochState v`. -/
@[simp]
theorem toMatrix_hermBlochState (v : Fin 3 → ℝ) :
    (hermBlochState v).toMatrix = blochState v := by
  rfl

/-- `hermBlochState v` belongs to `ProperCone.hermPsdCone (Fin 2)` iff `v ⬝ᵥ v ≤ 1`. -/
theorem hermBlochState_mem_hermPsdCone_iff (v : Fin 3 → ℝ) :
    hermBlochState v ∈ ProperCone.hermPsdCone (Fin 2) ↔ v ⬝ᵥ v ≤ 1 := by
  rw [ProperCone.mem_hermPsdCone_iff, toMatrix_hermBlochState, posSemidef_blochState_iff]

/-- Trace pairing of `hermUnit (Fin 2)` with `hermBlochState v` is identically `1`. -/
@[simp]
theorem inner_hermUnit_hermBlochState (v : Fin 3 → ℝ) :
    ⟪hermUnit (Fin 2), hermBlochState v⟫_ℝ = 1 := by
  rw [inner_hermUnit_left, toMatrix_hermBlochState, trace_blochState, Complex.one_re]

private lemma blochState_apply (v : Fin 3 → ℝ) :
    blochState v =
      Matrix.of ![![((1 / 2 + v 2 / 2 : ℝ) : ℂ), ((v 0 / 2 : ℝ) : ℂ) - ((v 1 / 2 : ℝ) : ℂ) * I],
        ![((v 0 / 2 : ℝ) : ℂ) + ((v 1 / 2 : ℝ) : ℂ) * I, ((1 / 2 - v 2 / 2 : ℝ) : ℂ)]] := by
  rw [blochState_def, blochMatrix_apply]
  ext i j
  fin_cases i <;> fin_cases j <;> (apply Complex.ext <;> simp <;> ring)

private lemma sqrt2_div2_mul : (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) = 1 / 2 := by
  ring_nf
  rw [Real.sq_sqrt (by norm_num)]
  norm_num

/-- Pauli coordinate axes $\kappa \in \{x, y, z\}$. -/
inductive PauliAxis : Type
  | x
  | y
  | z
  deriving DecidableEq, Repr

/-- Explicit `Fintype` enumeration of the three Pauli axes `x`, `y`, `z`. -/
instance instFintypePauliAxis : Fintype PauliAxis where
  elems := {.x, .y, .z}
  complete a := by cases a <;> simp

/-- Signed unit Bloch vector along axis `κ` (`true` for $+1$ eigenstate $\ket{\kappa}$, `false` for
$-1$ eigenstate $\ket{\bar{\kappa}}$). -/
def pauliBlochVec (κ : PauliAxis) (s : Bool) : Fin 3 → ℝ :=
  let sgn : ℝ := if s then 1 else -1
  match κ with
  | .x => ![sgn, 0, 0]
  | .y => ![0, sgn, 0]
  | .z => ![0, 0, sgn]

/-- `x`-axis evaluation of `pauliBlochVec`. -/
@[simp]
theorem pauliBlochVec_x (s : Bool) :
    pauliBlochVec .x s = ![if s then 1 else -1, 0, 0] := by
  rfl

/-- `y`-axis evaluation of `pauliBlochVec`. -/
@[simp]
theorem pauliBlochVec_y (s : Bool) :
    pauliBlochVec .y s = ![0, if s then 1 else -1, 0] := by
  rfl

/-- `z`-axis evaluation of `pauliBlochVec`. -/
@[simp]
theorem pauliBlochVec_z (s : Bool) :
    pauliBlochVec .z s = ![0, 0, if s then 1 else -1] := by
  rfl

/-- Every `pauliBlochVec κ s` lies on the unit Bloch sphere (`v ⬝ᵥ v = 1`). -/
@[simp]
theorem dotProduct_pauliBlochVec_self (κ : PauliAxis) (s : Bool) :
    pauliBlochVec κ s ⬝ᵥ pauliBlochVec κ s = 1 := by
  cases κ <;> cases s <;> simp [pauliBlochVec, dotProduct, Fin.sum_univ_three]

/-- Unit-norm state vector $\ket{\kappa}$ (`s = true`) or $\ket{\bar{\kappa}}$ (`s = false`) in
$\mathbb{C}^2$. -/
def pauliEigenVec (κ : PauliAxis) (s : Bool) : Fin 2 → ℂ :=
  let invSqrt2 : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
  match κ, s with
  | .x, true => ![invSqrt2, invSqrt2]
  | .x, false => ![invSqrt2, -invSqrt2]
  | .y, true => ![invSqrt2, Complex.I * invSqrt2]
  | .y, false => ![invSqrt2, -(Complex.I * invSqrt2)]
  | .z, true => ![1, 0]
  | .z, false => ![0, 1]

/-- Explicit formula for `pauliEigenVec`. -/
theorem pauliEigenVec_def (κ : PauliAxis) (s : Bool) :
    pauliEigenVec κ s =
      let invSqrt2 : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
      match κ, s with
      | .x, true => ![invSqrt2, invSqrt2]
      | .x, false => ![invSqrt2, -invSqrt2]
      | .y, true => ![invSqrt2, Complex.I * invSqrt2]
      | .y, false => ![invSqrt2, -(Complex.I * invSqrt2)]
      | .z, true => ![1, 0]
      | .z, false => ![0, 1] := by
  rfl

/-- Each `pauliEigenVec κ s` has unit Euclidean norm (`star ψ ⬝ᵥ ψ = 1`). -/
theorem dotProduct_pauliEigenVec_self (κ : PauliAxis) (s : Bool) :
    star (pauliEigenVec κ s) ⬝ᵥ pauliEigenVec κ s = 1 := by
  cases κ <;> cases s <;>
    apply Complex.ext <;>
    simp [pauliEigenVec, dotProduct, Fin.sum_univ_two, sqrt2_div2_mul] <;>
    ring

/-- `pauliEigenVec κ s` is an eigenvector of the Pauli operator $\sigma_\kappa$ with eigenvalue
$+1$ (`s = true`) or $-1$ (`s = false`). -/
theorem pauli_mulVec_pauliEigenVec (κ : PauliAxis) (s : Bool) :
    TauCeti.pauli (pauliBlochVec κ true) *ᵥ pauliEigenVec κ s =
      (if s then (1 : ℂ) else -1) • pauliEigenVec κ s := by
  ext i
  cases κ <;> cases s <;> fin_cases i <;> (
    apply Complex.ext <;>
      simp [pauliBlochVec, pauliEigenVec, TauCeti.pauli_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two])

/-- Single-qubit Pauli eigenprojector $\ket{\alpha}\bra{\alpha}$ bundled in
`Matrix.HermFrobenius (Fin 2)`. -/
def pauliSingleState (κ : PauliAxis) (s : Bool) : Matrix.HermFrobenius (Fin 2) :=
  hermBlochState (pauliBlochVec κ s)

/-- Definitional unfolding of `pauliSingleState` as a Bloch state. -/
theorem pauliSingleState_def (κ : PauliAxis) (s : Bool) :
    pauliSingleState κ s = hermBlochState (pauliBlochVec κ s) := by
  rfl

/-- Rank-one projector identity
$\ket{\alpha}\bra{\alpha} = \frac{1}{2}(I + \vec{n}\cdot\vec{\sigma})$ for all six Pauli
eigenstates. -/
theorem vecMulVec_pauliEigenVec (κ : PauliAxis) (s : Bool) :
    Matrix.vecMulVec (pauliEigenVec κ s) (star (pauliEigenVec κ s)) =
      (pauliSingleState κ s).toMatrix := by
  ext i j
  cases κ <;> cases s <;> fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;>
    simp [pauliSingleState, blochState_apply, pauliBlochVec, pauliEigenVec,
      Matrix.vecMulVec_apply, sqrt2_div2_mul] <;>
    ring

/-- Every `pauliSingleState κ s` lies in `ProperCone.hermPsdCone (Fin 2)`. -/
theorem pauliSingleState_mem_hermPsdCone (κ : PauliAxis) (s : Bool) :
    pauliSingleState κ s ∈ ProperCone.hermPsdCone (Fin 2) := by
  rw [pauliSingleState, hermBlochState_mem_hermPsdCone_iff, dotProduct_pauliBlochVec_self]

/-- Index type for the 12 two-qubit $SEP$ encoding states
$\Omega[12] = \{\ket{\kappa\kappa}, \ket{\kappa\bar{\kappa}}, \ket{\bar{\kappa}\kappa},
\ket{\bar{\kappa}\bar{\kappa}}\}_{\kappa \in \{x, y, z\}}$. -/
abbrev Omega12Idx : Type := PauliAxis × Bool × Bool

/-- Explicit bijection between `Fin 12` and `Omega12Idx`. -/
def omega12Equiv : Fin 12 ≃ Omega12Idx :=
  have hcard : Fintype.card Omega12Idx = 12 := by decide
  (Fintype.equivFinOfCardEq hcard).symm

/-- Two-qubit product state $\omega_{\alpha\beta} = \ket{\alpha}\bra{\alpha} \otimes
\ket{\beta}\bra{\beta} \in \Omega[12]$. -/
def omega12State (idx : Omega12Idx) : Matrix.HermFrobenius (Fin 2 × Fin 2) :=
  hermKronecker (pauliSingleState idx.1 idx.2.1) (pauliSingleState idx.1 idx.2.2)

/-- Definitional unfolding of `omega12State` as a Kronecker product of `pauliSingleState`s. -/
theorem omega12State_def (idx : Omega12Idx) :
    omega12State idx =
      hermKronecker (pauliSingleState idx.1 idx.2.1) (pauliSingleState idx.1 idx.2.2) := by
  rfl

/-- `Fin 12`-indexed enumeration of $\Omega[12]$. -/
def omega12Fin (k : Fin 12) : Matrix.HermFrobenius (Fin 2 × Fin 2) :=
  omega12State (omega12Equiv k)

/-- Function-level unfolding of `omega12Fin`. -/
theorem omega12Fin_def : omega12Fin = omega12State ∘ omega12Equiv := by
  rfl

/-- Pointwise evaluation of `omega12Fin`. -/
@[simp]
theorem omega12Fin_apply (k : Fin 12) : omega12Fin k = omega12State (omega12Equiv k) := by
  rfl

/-- Every state in $\Omega[12]$ is a normalized state of `sepTheory (Fin 2) (Fin 2)`. -/
theorem omega12State_isNormalizedState (idx : Omega12Idx) :
    (sepTheory (Fin 2) (Fin 2)).IsNormalizedState (omega12State idx) := by
  rw [StateEffectSpace.isNormalizedState_iff, sepTheory_stateCone, sepTheory_unit]
  refine ⟨mem_sepProperCone_iff.mpr (hermKronecker_mem_sepConvexCone
    (pauliSingleState_mem_hermPsdCone idx.1 idx.2.1)
    (pauliSingleState_mem_hermPsdCone idx.1 idx.2.2)), ?_⟩
  rw [omega12State, ← hermKronecker_unit, inner_hermKronecker]
  simp [pauliSingleState]

/-! ### 2. Base $SEP$ measurement $\{E_1, E_2\}$ and Bloch expectation identity -/

/-- Underlying $4 \times 4$ matrix of the first base $SEP$ measurement operator $E_1$. -/
def sepBaseE1Matrix : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  fun p q =>
    match p, q with
    | (0, 0), (1, 1) => 1 / 2
    | (1, 1), (0, 0) => 1 / 2
    | (0, 1), (0, 1) => 1
    | (0, 1), (1, 0) => 1 / 2
    | (1, 0), (0, 1) => 1 / 2
    | (1, 0), (1, 0) => 1
    | _, _ => 0

/-- Entrywise evaluation of `sepBaseE1Matrix`. -/
theorem sepBaseE1Matrix_apply (p q : Fin 2 × Fin 2) :
    sepBaseE1Matrix p q =
      match p, q with
      | (0, 0), (1, 1) => 1 / 2
      | (1, 1), (0, 0) => 1 / 2
      | (0, 1), (0, 1) => 1
      | (0, 1), (1, 0) => 1 / 2
      | (1, 0), (0, 1) => 1 / 2
      | (1, 0), (1, 0) => 1
      | _, _ => 0 := by
  rfl

/-- Underlying $4 \times 4$ matrix of the second base $SEP$ measurement operator $E_2$. -/
def sepBaseE2Matrix : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  fun p q =>
    match p, q with
    | (0, 0), (0, 0) => 1
    | (0, 0), (1, 1) => -(1 / 2)
    | (1, 1), (0, 0) => -(1 / 2)
    | (1, 1), (1, 1) => 1
    | (0, 1), (1, 0) => -(1 / 2)
    | (1, 0), (0, 1) => -(1 / 2)
    | _, _ => 0

/-- Entrywise evaluation of `sepBaseE2Matrix`. -/
theorem sepBaseE2Matrix_apply (p q : Fin 2 × Fin 2) :
    sepBaseE2Matrix p q =
      match p, q with
      | (0, 0), (0, 0) => 1
      | (0, 0), (1, 1) => -(1 / 2)
      | (1, 1), (0, 0) => -(1 / 2)
      | (1, 1), (1, 1) => 1
      | (0, 1), (1, 0) => -(1 / 2)
      | (1, 0), (0, 1) => -(1 / 2)
      | _, _ => 0 := by
  rfl

private lemma isHermitian_sepBaseE1Matrix : sepBaseE1Matrix.IsHermitian := by
  rw [Matrix.IsHermitian]
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂ <;>
    simp [sepBaseE1Matrix, Matrix.conjTranspose_apply]

private lemma isHermitian_sepBaseE2Matrix : sepBaseE2Matrix.IsHermitian := by
  rw [Matrix.IsHermitian]
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂ <;>
    simp [sepBaseE2Matrix, Matrix.conjTranspose_apply]

/-- Bundled Hermitian operator $E_1 \in \mathcal{T}(\mathbb{C}^2 \otimes \mathbb{C}^2)$. -/
def sepBaseE1 : Matrix.HermFrobenius (Fin 2 × Fin 2) :=
  Matrix.HermFrobenius.ofIsHermitian sepBaseE1Matrix isHermitian_sepBaseE1Matrix

/-- Underlying matrix of `sepBaseE1`. -/
@[simp]
theorem toMatrix_sepBaseE1 : sepBaseE1.toMatrix = sepBaseE1Matrix := by
  rfl

/-- Bundled Hermitian operator $E_2 \in \mathcal{T}(\mathbb{C}^2 \otimes \mathbb{C}^2)$. -/
def sepBaseE2 : Matrix.HermFrobenius (Fin 2 × Fin 2) :=
  Matrix.HermFrobenius.ofIsHermitian sepBaseE2Matrix isHermitian_sepBaseE2Matrix

/-- Underlying matrix of `sepBaseE2`. -/
@[simp]
theorem toMatrix_sepBaseE2 : sepBaseE2.toMatrix = sepBaseE2Matrix := by
  rfl

/-- Resolution of the identity $E_1 + E_2 = \mathbf{1}$. -/
theorem sepBaseE1_add_sepBaseE2 : sepBaseE1 + sepBaseE2 = hermUnit (Fin 2 × Fin 2) := by
  apply Matrix.HermFrobenius.toMatrix_injective
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂ <;>
    simp [sepBaseE1, sepBaseE2, sepBaseE1Matrix, sepBaseE2Matrix]

private lemma inner_sepBaseE1_blochMatrix (a₀ b₀ : ℝ) (va vb : Fin 3 → ℝ) :
    ⟪hermKronecker
        (Matrix.HermFrobenius.ofIsHermitian (blochMatrix a₀ va) (isHermitian_blochMatrix a₀ va))
        (Matrix.HermFrobenius.ofIsHermitian (blochMatrix b₀ vb) (isHermitian_blochMatrix b₀ vb)),
      sepBaseE1⟫_ℝ =
      2 * (a₀ * b₀ + va 0 * vb 0 - va 2 * vb 2) := by
  rw [real_inner_comm, Matrix.HermFrobenius.inner_eq_re_trace_mul]
  simp only [sepBaseE1, Matrix.HermFrobenius.toMatrix_ofIsHermitian, toMatrix_hermKronecker,
    blochMatrix_apply, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Fin.sum_univ_two, Matrix.kroneckerMap_apply, sepBaseE1Matrix, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im,
    Complex.zero_re, Complex.zero_im]
  norm_num
  ring

/-- Bloch-vector expectation formula for $E_1$:
$\mathrm{tr}(E_1 \omega_{nm}) = \frac{1 + n_1 m_1 - n_3 m_3}{2}$. -/
theorem eq_sepm_E1 (n m : Fin 3 → ℝ) :
    ⟪sepBaseE1, hermKronecker (hermBlochState n) (hermBlochState m)⟫_ℝ =
      (1 + n 0 * m 0 - n 2 * m 2) / 2 := by
  have hn : hermBlochState n =
      Matrix.HermFrobenius.ofIsHermitian (blochMatrix (1 / 2) ((1 / 2 : ℝ) • n))
        (isHermitian_blochMatrix _ _) := by
    apply Matrix.HermFrobenius.toMatrix_injective
    exact blochState_def n
  have hm : hermBlochState m =
      Matrix.HermFrobenius.ofIsHermitian (blochMatrix (1 / 2) ((1 / 2 : ℝ) • m))
        (isHermitian_blochMatrix _ _) := by
    apply Matrix.HermFrobenius.toMatrix_injective
    exact blochState_def m
  rw [real_inner_comm, hn, hm, inner_sepBaseE1_blochMatrix]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- Bloch-vector expectation formula for $E_2$:
$\mathrm{tr}(E_2 \omega_{nm}) = \frac{1 - n_1 m_1 + n_3 m_3}{2}$. -/
theorem eq_sepm_E2 (n m : Fin 3 → ℝ) :
    ⟪sepBaseE2, hermKronecker (hermBlochState n) (hermBlochState m)⟫_ℝ =
      (1 - n 0 * m 0 + n 2 * m 2) / 2 := by
  have h1 : sepBaseE2 = hermUnit (Fin 2 × Fin 2) - sepBaseE1 :=
    eq_sub_of_add_eq' sepBaseE1_add_sepBaseE2
  rw [h1, inner_sub_left, ← hermKronecker_unit, inner_hermKronecker, inner_hermUnit_hermBlochState,
    inner_hermUnit_hermBlochState, mul_one, eq_sepm_E1]
  ring

private lemma bloch_lorentz_cauchy_schwarz {a₀ b₀ : ℝ} {va vb : Fin 3 → ℝ}
    (ha₀ : 0 ≤ a₀) (hva : va ⬝ᵥ va ≤ a₀ ^ 2)
    (hb₀ : 0 ≤ b₀) (hvb : vb ⬝ᵥ vb ≤ b₀ ^ 2) :
    (va 0 * vb 0 - va 2 * vb 2) ^ 2 ≤ (a₀ * b₀) ^ 2 ∧ 0 ≤ a₀ * b₀ := by
  have hva_sq : va 0 ^ 2 + va 1 ^ 2 + va 2 ^ 2 ≤ a₀ ^ 2 := by
    simpa [dotProduct, Fin.sum_univ_three, sq] using hva
  have hvb_sq : vb 0 ^ 2 + vb 1 ^ 2 + vb 2 ^ 2 ≤ b₀ ^ 2 := by
    simpa [dotProduct, Fin.sum_univ_three, sq] using hvb
  refine ⟨?_, mul_nonneg ha₀ hb₀⟩
  have hdiff : 0 ≤ (a₀ * b₀) ^ 2 - (va 0 * vb 0 - va 2 * vb 2) ^ 2 := by
    have hid : (a₀ * b₀) ^ 2 - (va 0 * vb 0 - va 2 * vb 2) ^ 2 =
        (a₀ ^ 2 - va 0 ^ 2 - va 1 ^ 2 - va 2 ^ 2) * b₀ ^ 2 +
        (va 0 ^ 2 + va 1 ^ 2 + va 2 ^ 2) * (b₀ ^ 2 - vb 0 ^ 2 - vb 1 ^ 2 - vb 2 ^ 2) +
        va 1 ^ 2 * (vb 0 ^ 2 + vb 1 ^ 2 + vb 2 ^ 2) +
        (va 0 ^ 2 + va 2 ^ 2) * vb 1 ^ 2 +
        (va 0 * vb 2 + va 2 * vb 0) ^ 2 := by ring
    rw [hid]
    have h1 : 0 ≤ a₀ ^ 2 - va 0 ^ 2 - va 1 ^ 2 - va 2 ^ 2 := by linarith
    have h2 : 0 ≤ b₀ ^ 2 - vb 0 ^ 2 - vb 1 ^ 2 - vb 2 ^ 2 := by linarith
    positivity
  linarith

/-- Positivity of $E_1$ on the separable cone (`sepBaseE1 ∈ maxSepProperCone (Fin 2) (Fin 2)`),
proved via the Bloch-ball bound. -/
theorem sepBaseE1_mem_maxSepProperCone : sepBaseE1 ∈ maxSepProperCone (Fin 2) (Fin 2) := by
  rw [mem_maxSepProperCone_iff]
  intro X hX
  rw [mem_sepProperCone_iff, sepConvexCone_def] at hX
  let K : ConvexCone ℝ (Matrix.HermFrobenius (Fin 2 × Fin 2)) := {
    carrier := {Z | 0 ≤ ⟪Z, sepBaseE1⟫_ℝ}
    smul_mem' := fun c hc Z hZ => by
      dsimp only [Set.mem_ofPred_eq] at hZ ⊢
      rw [inner_smul_left]
      exact mul_nonneg hc.le hZ
    add_mem' := fun Z₁ hZ₁ Z₂ hZ₂ => by
      dsimp only [Set.mem_ofPred_eq] at hZ₁ hZ₂ ⊢
      rw [inner_add_left]
      exact add_nonneg hZ₁ hZ₂
  }
  refine ConvexCone.hull_min (C := K) ?_ hX
  rintro _ ⟨A, hA, B, hB, rfl⟩
  change 0 ≤ ⟪hermKronecker A B, sepBaseE1⟫_ℝ
  obtain ⟨a₀, va, hEqA⟩ := exists_blochMatrix_of_isHermitian A.isHermitian_toMatrix
  obtain ⟨b₀, vb, hEqB⟩ := exists_blochMatrix_of_isHermitian B.isHermitian_toMatrix
  have rflA : A = Matrix.HermFrobenius.ofIsHermitian (blochMatrix a₀ va)
      (isHermitian_blochMatrix a₀ va) := Matrix.HermFrobenius.toMatrix_injective hEqA.symm
  have rflB : B = Matrix.HermFrobenius.ofIsHermitian (blochMatrix b₀ vb)
      (isHermitian_blochMatrix b₀ vb) := Matrix.HermFrobenius.toMatrix_injective hEqB.symm
  subst rflA
  subst rflB
  rw [ProperCone.mem_hermPsdCone_iff, Matrix.HermFrobenius.toMatrix_ofIsHermitian,
    posSemidef_blochMatrix_iff] at hA hB
  rw [inner_sepBaseE1_blochMatrix]
  obtain ⟨hcs, hab⟩ := bloch_lorentz_cauchy_schwarz hA.1 hA.2 hB.1 hB.2
  have hge := (abs_le_of_sq_le_sq' hcs hab).1
  linarith

/-- Positivity of $E_2$ on the separable cone (`sepBaseE2 ∈ maxSepProperCone (Fin 2) (Fin 2)`),
proved via the Bloch-ball bound. -/
theorem sepBaseE2_mem_maxSepProperCone : sepBaseE2 ∈ maxSepProperCone (Fin 2) (Fin 2) := by
  rw [mem_maxSepProperCone_iff]
  intro X hX
  rw [mem_sepProperCone_iff, sepConvexCone_def] at hX
  let K : ConvexCone ℝ (Matrix.HermFrobenius (Fin 2 × Fin 2)) := {
    carrier := {Z | 0 ≤ ⟪Z, sepBaseE2⟫_ℝ}
    smul_mem' := fun c hc Z hZ => by
      dsimp only [Set.mem_ofPred_eq] at hZ ⊢
      rw [inner_smul_left]
      exact mul_nonneg hc.le hZ
    add_mem' := fun Z₁ hZ₁ Z₂ hZ₂ => by
      dsimp only [Set.mem_ofPred_eq] at hZ₁ hZ₂ ⊢
      rw [inner_add_left]
      exact add_nonneg hZ₁ hZ₂
  }
  refine ConvexCone.hull_min (C := K) ?_ hX
  rintro _ ⟨A, hA, B, hB, rfl⟩
  change 0 ≤ ⟪hermKronecker A B, sepBaseE2⟫_ℝ
  obtain ⟨a₀, va, hEqA⟩ := exists_blochMatrix_of_isHermitian A.isHermitian_toMatrix
  obtain ⟨b₀, vb, hEqB⟩ := exists_blochMatrix_of_isHermitian B.isHermitian_toMatrix
  have rflA : A = Matrix.HermFrobenius.ofIsHermitian (blochMatrix a₀ va)
      (isHermitian_blochMatrix a₀ va) := Matrix.HermFrobenius.toMatrix_injective hEqA.symm
  have rflB : B = Matrix.HermFrobenius.ofIsHermitian (blochMatrix b₀ vb)
      (isHermitian_blochMatrix b₀ vb) := Matrix.HermFrobenius.toMatrix_injective hEqB.symm
  subst rflA
  subst rflB
  rw [ProperCone.mem_hermPsdCone_iff, Matrix.HermFrobenius.toMatrix_ofIsHermitian,
    posSemidef_blochMatrix_iff] at hA hB
  have h1 : sepBaseE2 = hermUnit (Fin 2 × Fin 2) - sepBaseE1 :=
    eq_sub_of_add_eq' sepBaseE1_add_sepBaseE2
  have htr : ⟪hermKronecker
      (Matrix.HermFrobenius.ofIsHermitian (blochMatrix a₀ va) (isHermitian_blochMatrix a₀ va))
      (Matrix.HermFrobenius.ofIsHermitian (blochMatrix b₀ vb) (isHermitian_blochMatrix b₀ vb)),
      hermUnit (Fin 2 × Fin 2)⟫_ℝ = 4 * (a₀ * b₀) := by
    rw [← hermKronecker_unit, inner_hermKronecker, inner_hermUnit_right, inner_hermUnit_right]
    simp [trace_blochMatrix]
    ring
  rw [h1, inner_sub_right, htr, inner_sepBaseE1_blochMatrix]
  obtain ⟨hcs, hab⟩ := bloch_lorentz_cauchy_schwarz hA.1 hA.2 hB.1 hB.2
  have hle := (abs_le_of_sq_le_sq' hcs hab).2
  linarith

/-- `sepBaseE1` is a valid effect in `sepTheory (Fin 2) (Fin 2)`. -/
theorem sepBaseE1_isEffect : (sepTheory (Fin 2) (Fin 2)).IsEffect sepBaseE1 := by
  rw [sepTheory_isEffect_iff]
  refine ⟨sepBaseE1_mem_maxSepProperCone, ?_⟩
  have hsub : hermUnit (Fin 2 × Fin 2) - sepBaseE1 = sepBaseE2 :=
    (eq_sub_of_add_eq' sepBaseE1_add_sepBaseE2).symm
  rw [hsub]
  exact sepBaseE2_mem_maxSepProperCone

/-- `sepBaseE2` is a valid effect in `sepTheory (Fin 2) (Fin 2)`. -/
theorem sepBaseE2_isEffect : (sepTheory (Fin 2) (Fin 2)).IsEffect sepBaseE2 := by
  have hsub : sepBaseE2 = (sepTheory (Fin 2) (Fin 2)).unit - sepBaseE1 := by
    rw [sepTheory_unit]
    exact eq_sub_of_add_eq' sepBaseE1_add_sepBaseE2
  rw [hsub, StateEffectSpace.isEffect_unit_sub_iff]
  exact sepBaseE1_isEffect

/-- The base binary measurement $\mathcal{M} = \{E_1, E_2\}$. -/
def sepBaseMeasurement : Fin 2 → Matrix.HermFrobenius (Fin 2 × Fin 2) :=
  ![sepBaseE1, sepBaseE2]

/-- Function-level unfolding of `sepBaseMeasurement`. -/
theorem sepBaseMeasurement_def : sepBaseMeasurement = ![sepBaseE1, sepBaseE2] := by
  rfl

/-- Outcome `0` of `sepBaseMeasurement` is `sepBaseE1`. -/
@[simp]
theorem sepBaseMeasurement_zero : sepBaseMeasurement 0 = sepBaseE1 := by
  rfl

/-- Outcome `1` of `sepBaseMeasurement` is `sepBaseE2`. -/
@[simp]
theorem sepBaseMeasurement_one : sepBaseMeasurement 1 = sepBaseE2 := by
  rfl

/-- $\mathcal{M} = \{E_1, E_2\}$ is a valid measurement in `sepTheory (Fin 2) (Fin 2)`. -/
theorem sepBaseMeasurement_isMeasurement :
    (sepTheory (Fin 2) (Fin 2)).IsMeasurement sepBaseMeasurement := by
  rw [StateEffectSpace.isMeasurement_iff, sepTheory_unit]
  refine ⟨fun i => ?_,
    by simpa [sepBaseMeasurement, Fin.sum_univ_two] using sepBaseE1_add_sepBaseE2⟩
  fin_cases i
  · exact sepBaseE1_isEffect
  · exact sepBaseE2_isEffect

/-- Exact expectations of $\{E_1, E_2\}$ on $\{\omega_{xx}, \omega_{zz}\}$. -/
theorem sepBaseE1_E2_omega_xx_zz :
    ⟪sepBaseE1, omega12State (.x, true, true)⟫_ℝ = 1 ∧
      ⟪sepBaseE1, omega12State (.z, true, true)⟫_ℝ = 0 ∧
      ⟪sepBaseE2, omega12State (.x, true, true)⟫_ℝ = 0 ∧
      ⟪sepBaseE2, omega12State (.z, true, true)⟫_ℝ = 1 := by
  simp [omega12State, pauliSingleState, eq_sepm_E1, eq_sepm_E2, pauliBlochVec]

/-! ### 3. Local-unitary $SEP$ invariance and the eight unitaries $\mathcal{U}$ -/

/-- For any $E \in (V_{AB}^{SEP})_+^\star$ and local unitaries $U_A, U_B$, the conjugate
$(U_A \otimes U_B) E (U_A^\dagger \otimes U_B^\dagger)$ lies in $(V_{AB}^{SEP})_+^\star$. -/
theorem observation_local_unitary_sepEffectCone {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n]
    (UA : Matrix.unitaryGroup m ℂ) (UB : Matrix.unitaryGroup n ℂ)
    {E : Matrix.HermFrobenius (m × n)} (hE : E ∈ (sepTheory m n).effectCone) :
    hermUnitaryConj (kroneckerUnitary UA UB) E ∈ (sepTheory m n).effectCone := by
  rw [mem_sepTheory_effectCone_iff] at hE ⊢
  exact hermUnitaryConj_kronecker_mem_maxSepProperCone UA UB hE

/-- Conjugating a valid $SEP$ measurement $\{E_k\}$ by $U_1^\dagger \otimes U_2^\dagger$ yields a
valid $SEP$ measurement $\{(U_1^\dagger \otimes U_2^\dagger) E_k (U_1 \otimes U_2)\}$. -/
theorem localUnitaryConj_sepMeasurement_isMeasurement {m n κ : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [Fintype κ]
    (U₁ : Matrix.unitaryGroup m ℂ) (U₂ : Matrix.unitaryGroup n ℂ)
    {E : κ → Matrix.HermFrobenius (m × n)} (hE : (sepTheory m n).IsMeasurement E) :
    (sepTheory m n).IsMeasurement
      (fun k => hermUnitaryConj (kroneckerUnitary (star U₁) (star U₂)) (E k)) := by
  rw [StateEffectSpace.isMeasurement_iff] at hE ⊢
  let W : Matrix.unitaryGroup (m × n) ℂ := kroneckerUnitary (star U₁) (star U₂)
  refine ⟨fun k => ?_, ?_⟩
  · have hk := (StateEffectSpace.isEffect_iff _ _).mp (hE.1 k)
    rw [StateEffectSpace.isEffect_iff, sepTheory_unit]
    rw [sepTheory_unit] at hk
    refine ⟨observation_local_unitary_sepEffectCone (star U₁) (star U₂) hk.1, ?_⟩
    have hsub : hermUnit (m × n) - hermUnitaryConj W (E k) =
        hermUnitaryConj W (hermUnit (m × n) - E k) := by
      apply Matrix.HermFrobenius.toMatrix_injective
      have hW1 : (W : Matrix (m × n) (m × n) ℂ) * (hermUnit (m × n)).toMatrix *
          (W : Matrix (m × n) (m × n) ℂ)ᴴ = (hermUnit (m × n)).toMatrix := by
        simpa only [toMatrix_hermUnitaryConj] using
          congrArg Matrix.HermFrobenius.toMatrix (hermUnitaryConj_unit W)
      simp only [map_sub, toMatrix_hermUnitaryConj, Matrix.sub_mul, Matrix.mul_sub, hW1]
    rw [hsub]
    exact observation_local_unitary_sepEffectCone (star U₁) (star U₂) hk.2
  · rw [sepTheory_unit] at hE ⊢
    change ∑ k, hermUnitaryConj W (E k) = hermUnit (m × n)
    rw [← hermUnitaryConj_unit W, ← hE.2]
    apply Matrix.HermFrobenius.toMatrix_injective
    simp only [map_sum, toMatrix_hermUnitaryConj, Matrix.sum_mul, Matrix.mul_sum]

private lemma mk_unitary2 (M : Matrix (Fin 2) (Fin 2) ℂ) (h : M * Mᴴ = 1) :
    M ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
  Matrix.mem_unitaryGroup_iff.mpr h

/-- Single-qubit unitary $A_0^y = \frac{1}{\sqrt{2}} \begin{pmatrix}1 & -i \\ -i & 1\end{pmatrix}$.
-/
def unitaryA0y : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨((Real.sqrt 2)⁻¹ : ℝ) • Matrix.of ![![1, -Complex.I], ![-Complex.I, 1]],
   mk_unitary2 _ (by
     ext i j
     fin_cases i <;> fin_cases j <;>
       apply Complex.ext <;>
       simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
         Complex.real_smul, sqrt2_div2_mul] <;>
       ring)⟩

/-- Underlying matrix of `unitaryA0y`. -/
theorem coe_unitaryA0y :
    (unitaryA0y : Matrix (Fin 2) (Fin 2) ℂ) =
      ((Real.sqrt 2)⁻¹ : ℝ) • Matrix.of ![![1, -Complex.I], ![-Complex.I, 1]] := by
  rfl

/-- Single-qubit unitary $A_0^z = I_2$. -/
def unitaryA0z : Matrix.unitaryGroup (Fin 2) ℂ := 1

/-- `unitaryA0z` is the identity unitary. -/
@[simp]
theorem unitaryA0z_eq_one : unitaryA0z = 1 := by
  rfl

/-- Single-qubit unitary $B_0^x = I_2$. -/
def unitaryB0x : Matrix.unitaryGroup (Fin 2) ℂ := 1

/-- `unitaryB0x` is the identity unitary. -/
@[simp]
theorem unitaryB0x_eq_one : unitaryB0x = 1 := by
  rfl

/-- Single-qubit unitary $B_0^y = \begin{pmatrix}1 & 0 \\ 0 & -i\end{pmatrix}$. -/
def unitaryB0y : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨Matrix.of ![![1, 0], ![0, -Complex.I]],
   mk_unitary2 _ (by
     ext i j; fin_cases i <;> fin_cases j <;>
       simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply])⟩

/-- Underlying matrix of `unitaryB0y`. -/
theorem coe_unitaryB0y :
    (unitaryB0y : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.of ![![1, 0], ![0, -Complex.I]] := by
  rfl

/-- Single-qubit unitary $A_1^y = \frac{1}{\sqrt{2}} \begin{pmatrix}1 & i \\ i & 1\end{pmatrix}$.
-/
def unitaryA1y : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨((Real.sqrt 2)⁻¹ : ℝ) • Matrix.of ![![1, Complex.I], ![Complex.I, 1]],
   mk_unitary2 _ (by
     ext i j
     fin_cases i <;> fin_cases j <;>
       apply Complex.ext <;>
       simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
         Complex.real_smul, sqrt2_div2_mul] <;>
       ring)⟩

/-- Underlying matrix of `unitaryA1y`. -/
theorem coe_unitaryA1y :
    (unitaryA1y : Matrix (Fin 2) (Fin 2) ℂ) =
      ((Real.sqrt 2)⁻¹ : ℝ) • Matrix.of ![![1, Complex.I], ![Complex.I, 1]] := by
  rfl

/-- Single-qubit unitary $A_1^z = \begin{pmatrix}0 & -i \\ i & 0\end{pmatrix}$. -/
def unitaryA1z : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨Matrix.of ![![0, -Complex.I], ![Complex.I, 0]],
   mk_unitary2 _ (by
     ext i j; fin_cases i <;> fin_cases j <;>
       simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply])⟩

/-- Underlying matrix of `unitaryA1z`. -/
theorem coe_unitaryA1z :
    (unitaryA1z : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.of ![![0, -Complex.I], ![Complex.I, 0]] := by
  rfl

/-- Single-qubit unitary $B_1^x = \begin{pmatrix}1 & 0 \\ 0 & -1\end{pmatrix}$. -/
def unitaryB1x : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨Matrix.of ![![1, 0], ![0, -1]],
   mk_unitary2 _ (by
     ext i j; fin_cases i <;> fin_cases j <;>
       simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply])⟩

/-- Underlying matrix of `unitaryB1x`. -/
theorem coe_unitaryB1x :
    (unitaryB1x : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.of ![![1, 0], ![0, -1]] := by
  rfl

/-- Single-qubit unitary $B_1^y = \begin{pmatrix}1 & 0 \\ 0 & i\end{pmatrix}$. -/
def unitaryB1y : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨Matrix.of ![![1, 0], ![0, Complex.I]],
   mk_unitary2 _ (by
     ext i j; fin_cases i <;> fin_cases j <;>
       simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply])⟩

/-- Underlying matrix of `unitaryB1y`. -/
theorem coe_unitaryB1y :
    (unitaryB1y : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.of ![![1, 0], ![0, Complex.I]] := by
  rfl

/-- Conjugating by the identity unitary is the identity map on `Matrix.HermFrobenius`. -/
@[simp]
theorem hermUnitaryConj_one_eq {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix.HermFrobenius m) :
    hermUnitaryConj (1 : Matrix.unitaryGroup m ℂ) A = A := by
  apply Matrix.HermFrobenius.toMatrix_injective
  simp

/-- Unitary conjugation is a group action (`(U * V) A (U * V)ᴴ = U (V A Vᴴ) Uᴴ`). -/
@[simp]
theorem hermUnitaryConj_mul_eq {m : Type*} [Fintype m] [DecidableEq m]
    (U V : Matrix.unitaryGroup m ℂ) (A : Matrix.HermFrobenius m) :
    hermUnitaryConj (U * V) A = hermUnitaryConj U (hermUnitaryConj V A) := by
  apply Matrix.HermFrobenius.toMatrix_injective
  simp [Matrix.mul_assoc]

/-- Action of `unitaryB1x` ($\sigma_z$) on `pauliSingleState`. -/
@[simp]
theorem hermUnitaryConj_unitaryB1x (κ : PauliAxis) (s : Bool) :
    hermUnitaryConj unitaryB1x (pauliSingleState κ s) =
      match κ with
      | .x => pauliSingleState .x (!s)
      | .y => pauliSingleState .y (!s)
      | .z => pauliSingleState .z s := by
  apply Matrix.HermFrobenius.toMatrix_injective
  ext i j
  cases κ <;> cases s <;> fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;>
    simp [unitaryB1x, pauliSingleState, blochState_apply, pauliBlochVec,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply] <;>
    ring

/-- Action of `unitaryA1z` ($\sigma_y$) on `pauliSingleState`. -/
@[simp]
theorem hermUnitaryConj_unitaryA1z (κ : PauliAxis) (s : Bool) :
    hermUnitaryConj unitaryA1z (pauliSingleState κ s) =
      match κ with
      | .x => pauliSingleState .x (!s)
      | .y => pauliSingleState .y s
      | .z => pauliSingleState .z (!s) := by
  apply Matrix.HermFrobenius.toMatrix_injective
  ext i j
  cases κ <;> cases s <;> fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;>
    simp [unitaryA1z, pauliSingleState, blochState_apply, pauliBlochVec,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply] <;>
    ring

/-- Action of `unitaryB0y` on `pauliSingleState`. -/
@[simp]
theorem hermUnitaryConj_unitaryB0y (κ : PauliAxis) (s : Bool) :
    hermUnitaryConj unitaryB0y (pauliSingleState κ s) =
      match κ with
      | .x => pauliSingleState .y (!s)
      | .y => pauliSingleState .x s
      | .z => pauliSingleState .z s := by
  apply Matrix.HermFrobenius.toMatrix_injective
  ext i j
  cases κ <;> cases s <;> fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;>
    simp [unitaryB0y, pauliSingleState, blochState_apply, pauliBlochVec,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply] <;>
    ring

/-- Action of `unitaryB1y` on `pauliSingleState`. -/
@[simp]
theorem hermUnitaryConj_unitaryB1y (κ : PauliAxis) (s : Bool) :
    hermUnitaryConj unitaryB1y (pauliSingleState κ s) =
      match κ with
      | .x => pauliSingleState .y s
      | .y => pauliSingleState .x (!s)
      | .z => pauliSingleState .z s := by
  apply Matrix.HermFrobenius.toMatrix_injective
  ext i j
  cases κ <;> cases s <;> fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;>
    simp [unitaryB1y, pauliSingleState, blochState_apply, pauliBlochVec,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply] <;>
    ring

/-- Action of `unitaryA0y` on `pauliSingleState`. -/
@[simp]
theorem hermUnitaryConj_unitaryA0y (κ : PauliAxis) (s : Bool) :
    hermUnitaryConj unitaryA0y (pauliSingleState κ s) =
      match κ with
      | .x => pauliSingleState .x s
      | .y => pauliSingleState .z s
      | .z => pauliSingleState .y (!s) := by
  apply Matrix.HermFrobenius.toMatrix_injective
  ext i j
  cases κ <;> cases s <;> fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;>
    simp [unitaryA0y, pauliSingleState, blochState_apply, pauliBlochVec,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Complex.real_smul] <;>
    ring_nf <;>
    simp [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] <;>
    ring

/-- Action of `unitaryA1y` on `pauliSingleState`. -/
@[simp]
theorem hermUnitaryConj_unitaryA1y (κ : PauliAxis) (s : Bool) :
    hermUnitaryConj unitaryA1y (pauliSingleState κ s) =
      match κ with
      | .x => pauliSingleState .x s
      | .y => pauliSingleState .z (!s)
      | .z => pauliSingleState .y s := by
  apply Matrix.HermFrobenius.toMatrix_injective
  ext i j
  cases κ <;> cases s <;> fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;>
    simp [unitaryA1y, pauliSingleState, blochState_apply, pauliBlochVec,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Complex.real_smul] <;>
    ring_nf <;>
    simp [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] <;>
    ring

end Papers.arxiv_2107_08675
