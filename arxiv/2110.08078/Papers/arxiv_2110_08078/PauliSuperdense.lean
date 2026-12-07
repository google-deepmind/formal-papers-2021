module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daryus Chandra, Marcello Caleffi, Angela
   Sara Cacciapuoti, "The Entanglement-Assisted Communication Capacity over Quantum
   Trajectories", arXiv:2110.08078 (v2), https://arxiv.org/abs/2110.08078. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_08078.QuantumChannels
public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import TauCeti.LinearAlgebra.Matrix.Pauli

import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup

/-!
# Quantum Pauli Channels and Superdense Coding Over Pauli Channels

This module formalizes single-qubit quantum Pauli channels and the quantum superdense coding
protocol over Pauli channels from Sections III.A–III.B of `arXiv:2110.08078v2` under standard
Lean axioms:

1. **Quantum Pauli channels**: the Pauli basis $\sigma_0 = I_2, \sigma_1 = X, \sigma_2 = Y,
   \sigma_3 = Z$ (`pauliMatrix`, linked to `QuantumInformation.pauli{X,Y,Z}Mat` and
   `TauCeti.pauli`), anticommutation and twirling identities (`sum_pauliMatrix_mul_mul`),
   probability simplex (`IsPauliProb`), single-qubit Pauli channel (`pauliChannel`), and bipartite
   extended Pauli channel (`extendedPauliChannel`).
2. **Quantum superdense coding**: the pre-shared EPR pair (`eprState`) and four Bell states
   (`bellState`, `bellDensity`), two-bit controlled-$Z$/$X$ encoding onto the Bell basis, Bell
   orthonormality and completeness (`trace_bellDensity_mul`, `sum_bellDensity`), Klein four-group
   Pauli action (`bellPauliIndex`, `bellPauliSource`, `bellPauliEquiv`), quaternary transition
   probabilities (`pauliSuperdenseTransition`), and bit-level crossover marginals (`bellBit0`,
   `bellBit1`).

## Main declarations

- `Papers.arxiv_2110_08078.pauliMatrix`,
  `Papers.arxiv_2110_08078.IsPauliProb`,
  `Papers.arxiv_2110_08078.pauliChannel`,
  `Papers.arxiv_2110_08078.extendedPauliChannel`.
- `Papers.arxiv_2110_08078.bellState`,
  `Papers.arxiv_2110_08078.eprState`,
  `Papers.arxiv_2110_08078.bellDensity`,
  `Papers.arxiv_2110_08078.bellPauliIndex`,
  `Papers.arxiv_2110_08078.bellPauliSource`,
  `Papers.arxiv_2110_08078.bellPauliEquiv`,
  `Papers.arxiv_2110_08078.pauliSuperdenseTransition`,
  `Papers.arxiv_2110_08078.bellBit0`,
  `Papers.arxiv_2110_08078.bellBit1`.

## Source correspondence

In `main.tex` (Sections III.A–III.B, lines 157–199):
- Definition 2 (``, Eq. (6), Footnote 2):
  `pauliMatrix`, `IsPauliProb`, `pauliChannel`, `pauliChannel_eq_krausApply`.
- Eq. (7) (``): `extendedPauliChannel`.
- Eqs. (8)–(9), Fig. 3: `eprState`, `bellState`, `bellDensity`,
  `pauliMatrix_zero_kronecker_one_mulVec_eprState`,
  `pauliMatrix_one_kronecker_one_mulVec_eprState`,
  `pauliMatrix_three_kronecker_one_mulVec_eprState`,
  `pauliMatrix_three_mul_one_kronecker_one_mulVec_eprState`,
  `pauliMatrix_one_mul_three_kronecker_one_mulVec_eprState_ne`,
  `pauliMatrix_one_mul_three_kronecker_one_conj_bellDensity_zero`.
- Fig. 4(a)–(b): `pauliSuperdenseTransition`, `bellBit0`, `bellBit1`,
  `sum_pauliSuperdenseTransition_bit0_ne`, `sum_pauliSuperdenseTransition_bit1_ne`.

## Formalization Notes

In `main.tex` (Section III.B, Eq. (9), line 195, and Fig. 3,
`arXiv:2110.08078v2`), the $b_0 b_1 = 11$ branch writes $X_A Z_A |\Phi^+\rangle_{AB} =
\frac{1}{\sqrt{2}}(|01\rangle - |10\rangle)_{AB} = |\Psi^-\rangle_{AB}$ (matching Fig. 3's gate
order $Z$ then $X$), whereas line 190 defines $(Z)^{b_0}(X)^{b_1} = Z_A X_A$. Because $X Z =
-Z X$, `pauliMatrix_one_mul_three_kronecker_one_mulVec_eprState_ne` disproves the literal ket
equality for $X_A Z_A$, while `pauliMatrix_three_mul_one_kronecker_one_mulVec_eprState` verifies
$Z_A X_A$ and `pauliMatrix_one_mul_three_kronecker_one_conj_bellDensity_zero` verifies that the
global phase $-1$ cancels on the density matrix `bellDensity 3`.
-/

public section

noncomputable section

open scoped BigOperators ComplexOrder Kronecker Matrix

namespace Papers.arxiv_2110_08078

section PauliChannels

/-- The four single-qubit Pauli matrices $\sigma_0 = I_2$, $\sigma_1 = X$, $\sigma_2 = Y$, and
$\sigma_3 = Z$ in $\mathrm{Mat}_{2 \times 2}(\mathbb{C})$ indexed by `Fin 4`. -/
def pauliMatrix : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => 1
  | 1 => QuantumInformation.pauliXMat.map Complex.ofReal
  | 2 => QuantumInformation.pauliYMat
  | 3 => QuantumInformation.pauliZMat.map Complex.ofReal

/-- Definitional unfolding of `pauliMatrix`. -/
lemma pauliMatrix_def : pauliMatrix = fun
      | 0 => 1
      | 1 => QuantumInformation.pauliXMat.map Complex.ofReal
      | 2 => QuantumInformation.pauliYMat
      | 3 => QuantumInformation.pauliZMat.map Complex.ofReal := by rfl

/-- $\sigma_0 = I_2$. -/
@[simp, grind =] theorem pauliMatrix_zero : pauliMatrix 0 = 1 := by rfl

/-- $\sigma_1 = X$. -/
@[simp, grind =] theorem pauliMatrix_one :
    pauliMatrix 1 = QuantumInformation.pauliXMat.map Complex.ofReal := by rfl

/-- $\sigma_2 = Y$. -/
@[simp, grind =] theorem pauliMatrix_two : pauliMatrix 2 = QuantumInformation.pauliYMat := by rfl

/-- $\sigma_3 = Z$. -/
@[simp, grind =] theorem pauliMatrix_three :
    pauliMatrix 3 = QuantumInformation.pauliZMat.map Complex.ofReal := by rfl

/-- Identification of $\sigma_1, \sigma_2, \sigma_3$ with the standard basis of `TauCeti.pauli`. -/
theorem pauliMatrix_eq_tauCeti_pauli :
    pauliMatrix 1 = TauCeti.pauli ![1, 0, 0] ∧
      pauliMatrix 2 = TauCeti.pauli ![0, 1, 0] ∧
      pauliMatrix 3 = TauCeti.pauli ![0, 0, 1] := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [TauCeti.pauli_apply]

/-- Every Pauli matrix $\sigma_i$ satisfies $\sigma_i^\dagger = \sigma_i$. -/
@[simp, grind =] theorem conjTranspose_pauliMatrix (i : Fin 4) :
    (pauliMatrix i)ᴴ = pauliMatrix i := by
  fin_cases i
  · exact Matrix.conjTranspose_one
  · ext a b; fin_cases a <;> fin_cases b <;> simp
  · exact QuantumInformation.pauliYMat_conjTranspose
  · ext a b; fin_cases a <;> fin_cases b <;> simp

/-- Every Pauli matrix $\sigma_i$ is Hermitian (`Matrix.IsHermitian`). -/
theorem isHermitian_pauliMatrix (i : Fin 4) : (pauliMatrix i).IsHermitian :=
  conjTranspose_pauliMatrix i

/-- Every Pauli matrix $\sigma_i$ is an involution ($\sigma_i^2 = I_2$). -/
@[simp, grind =] theorem pauliMatrix_mul_self (i : Fin 4) : pauliMatrix i * pauliMatrix i = 1 := by
  fin_cases i
  · exact Matrix.one_mul 1
  · ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · exact QuantumInformation.pauliYMat_mul_self
  · ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Every Pauli matrix $\sigma_i$ is unitary ($\sigma_i^\dagger \sigma_i = I_2$). -/
theorem conjTranspose_pauliMatrix_mul_self (i : Fin 4) :
    (pauliMatrix i)ᴴ * pauliMatrix i = 1 := by rw [conjTranspose_pauliMatrix, pauliMatrix_mul_self]

/-- Trace of the four Pauli matrices: $\mathrm{tr}(\sigma_0) = 2$ and $\mathrm{tr}(\sigma_i) = 0$
for $i \ne 0$. -/
@[simp, grind =] theorem trace_pauliMatrix (i : Fin 4) :
    (pauliMatrix i).trace = if i = 0 then 2 else 0 := by
  fin_cases i <;> simp [Matrix.trace, Fin.sum_univ_two]

/-- Pauli product identity $X Y = i Z$. -/
theorem pauliMatrix_one_mul_two : pauliMatrix 1 * pauliMatrix 2 = Complex.I • pauliMatrix 3 := by
  rw [pauliMatrix_one, pauliMatrix_two, pauliMatrix_three]
  exact QuantumInformation.pauliXMat_map_mul_pauliYMat

/-- Pauli product identity $Y X = -i Z$. -/
theorem pauliMatrix_two_mul_one : pauliMatrix 2 * pauliMatrix 1 = -(Complex.I • pauliMatrix 3) := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Anticommutation of $X$ and $Y$: $Y X = -X Y$. -/
theorem pauliMatrix_two_mul_one_eq_neg :
    pauliMatrix 2 * pauliMatrix 1 = -(pauliMatrix 1 * pauliMatrix 2) := by
  rw [pauliMatrix_one_mul_two, pauliMatrix_two_mul_one]

/-- Pauli product identity $Y Z = i X$. -/
theorem pauliMatrix_two_mul_three : pauliMatrix 2 * pauliMatrix 3 = Complex.I • pauliMatrix 1 := by
  rw [pauliMatrix_two, pauliMatrix_three, pauliMatrix_one]
  exact QuantumInformation.pauliYMat_mul_pauliZMat_map

/-- Pauli product identity $Z Y = -i X$. -/
theorem pauliMatrix_three_mul_two :
    pauliMatrix 3 * pauliMatrix 2 = -(Complex.I • pauliMatrix 1) := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Anticommutation of $Y$ and $Z$: $Z Y = -Y Z$. -/
theorem pauliMatrix_three_mul_two_eq_neg :
    pauliMatrix 3 * pauliMatrix 2 = -(pauliMatrix 2 * pauliMatrix 3) := by
  rw [pauliMatrix_two_mul_three, pauliMatrix_three_mul_two]

/-- Pauli product identity $Z X = i Y$. -/
theorem pauliMatrix_three_mul_one : pauliMatrix 3 * pauliMatrix 1 = Complex.I • pauliMatrix 2 := by
  rw [pauliMatrix_three, pauliMatrix_one, pauliMatrix_two]
  exact QuantumInformation.pauliZMat_map_mul_pauliXMat_map

/-- Pauli product identity $X Z = -i Y$. -/
theorem pauliMatrix_one_mul_three :
    pauliMatrix 1 * pauliMatrix 3 = -(Complex.I • pauliMatrix 2) := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Anticommutation of $X$ and $Z$: $X Z = -Z X$. -/
theorem pauliMatrix_one_mul_three_eq_neg :
    pauliMatrix 1 * pauliMatrix 3 = -(pauliMatrix 3 * pauliMatrix 1) := by
  rw [pauliMatrix_three_mul_one, pauliMatrix_one_mul_three]

/-- Pauli twirling identity: $\sum_{i=0}^3 \sigma_i \rho \sigma_i = 2\,\mathrm{tr}(\rho)\,I_2$. -/
theorem sum_pauliMatrix_mul_mul (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    ∑ i : Fin 4, pauliMatrix i * ρ * pauliMatrix i =
      (2 * ρ.trace) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [Fin.sum_univ_four, Fin.sum_univ_two, Matrix.trace, Matrix.mul_apply] <;>
    ring_nf <;> simp <;> ring

/-- Probability simplex predicate for a four-component Pauli error distribution $p : \mathrm{Fin}\,4
\to \mathbb{R}$: $p_i \ge 0$ for all $i$ and $\sum_{i=0}^3 p_i = 1$. -/
def IsPauliProb (p : Fin 4 → ℝ) : Prop := (∀ i : Fin 4, 0 ≤ p i) ∧ ∑ i : Fin 4, p i = 1

/-- Definitional unfolding of `IsPauliProb`. -/
lemma isPauliProb_def (p : Fin 4 → ℝ) :
    IsPauliProb p = ((∀ i : Fin 4, 0 ≤ p i) ∧ ∑ i : Fin 4, p i = 1) := by rfl

/-- Equivalence characterization of `IsPauliProb`. -/
@[simp, grind =] theorem isPauliProb_iff {p : Fin 4 → ℝ} :
    IsPauliProb p ↔ (∀ i : Fin 4, 0 ≤ p i) ∧ ∑ i : Fin 4, p i = 1 := by exact Iff.rfl

/-- Nonnegativity of each component of a Pauli probability vector. -/
theorem IsPauliProb.nonneg {p : Fin 4 → ℝ} (hp : IsPauliProb p) (i : Fin 4) : 0 ≤ p i := hp.1 i

/-- Total sum of a Pauli probability vector equals $1$. -/
theorem IsPauliProb.sum_eq_one {p : Fin 4 → ℝ} (hp : IsPauliProb p) : ∑ i : Fin 4, p i = 1 := hp.2

/-- Explicit four-term sum $p_0 + p_1 + p_2 + p_3 = 1$ for `IsPauliProb p`. -/
theorem IsPauliProb.sum_four {p : Fin 4 → ℝ} (hp : IsPauliProb p) :
    p 0 + p 1 + p 2 + p 3 = 1 := by have h := hp.2; rwa [Fin.sum_univ_four] at h

/-- Each component of a Pauli probability vector is at most $1$. -/
theorem IsPauliProb.le_one {p : Fin 4 → ℝ} (hp : IsPauliProb p) (i : Fin 4) : p i ≤ 1 :=
  (Finset.single_le_sum (fun j _ ↦ hp.1 j) (Finset.mem_univ i)).trans_eq hp.2

/-- The uniform quaternary distribution $p_i = 1 / 4$ satisfies `IsPauliProb`. -/
theorem isPauliProb_uniform : IsPauliProb (fun _ ↦ (1 / 4 : ℝ)) :=
  ⟨fun _ ↦ by norm_num, by rw [Fin.sum_univ_four]; norm_num⟩

/-- Quantum Pauli channel $\mathcal{N}(\rho) = \sum_{i=0}^3 p_i \sigma_i \rho \sigma_i$. -/
def pauliChannel (p : Fin 4 → ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ∑ i : Fin 4, (p i : ℂ) • (pauliMatrix i * ρ * pauliMatrix i)

/-- Definitional unfolding of `pauliChannel`. -/
lemma pauliChannel_def (p : Fin 4 → ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    pauliChannel p ρ = ∑ i : Fin 4, (p i : ℂ) • (pauliMatrix i * ρ * pauliMatrix i) := by rfl

/-- Explicit four-term expansion of `pauliChannel p ρ`. -/
theorem pauliChannel_eq_four_sum (p : Fin 4 → ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    pauliChannel p ρ =
      (p 0 : ℂ) • ρ + (p 1 : ℂ) • (pauliMatrix 1 * ρ * pauliMatrix 1) +
        (p 2 : ℂ) • (pauliMatrix 2 * ρ * pauliMatrix 2) +
        (p 3 : ℂ) • (pauliMatrix 3 * ρ * pauliMatrix 3) := by
  rw [pauliChannel_def, Fin.sum_univ_four, pauliMatrix_zero, Matrix.one_mul, Matrix.mul_one]

/-- Since $\sigma_i^\dagger = \sigma_i$, `pauliChannel p = randomUnitaryApply p pauliMatrix`. -/
theorem pauliChannel_eq_randomUnitaryApply (p : Fin 4 → ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    pauliChannel p ρ = randomUnitaryApply p pauliMatrix ρ := by
  rw [pauliChannel_def, randomUnitaryApply_def]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [conjTranspose_pauliMatrix]

/-- For $p_i \ge 0$, `pauliChannel p` equals `krausApply (randomUnitaryKraus p pauliMatrix)`. -/
theorem pauliChannel_eq_krausApply {p : Fin 4 → ℝ} (hp : ∀ i, 0 ≤ p i)
    (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    pauliChannel p ρ = krausApply (randomUnitaryKraus p pauliMatrix) ρ := by
  rw [pauliChannel_eq_randomUnitaryApply, krausApply_randomUnitaryKraus hp]

/-- Under `IsPauliProb p`, the Pauli Kraus operators $\sqrt{p_i}\,\sigma_i$ satisfy
`IsKrausComplete`. -/
theorem IsPauliProb.isKrausComplete_pauliMatrix {p : Fin 4 → ℝ} (hp : IsPauliProb p) :
    IsKrausComplete (randomUnitaryKraus p pauliMatrix) :=
  isKrausComplete_randomUnitaryKraus hp.1 hp.2 conjTranspose_pauliMatrix_mul_self

/-- Under `IsPauliProb p`, `pauliChannel p` is trace-preserving. -/
theorem IsPauliProb.trace_pauliChannel {p : Fin 4 → ℝ} (hp : IsPauliProb p)
    (ρ : Matrix (Fin 2) (Fin 2) ℂ) : (pauliChannel p ρ).trace = ρ.trace := by
  rw [pauliChannel_eq_krausApply hp.1, hp.isKrausComplete_pauliMatrix.trace_krausApply]

/-- Under `IsPauliProb p`, `pauliChannel p` maps density matrices to density matrices. -/
theorem IsPauliProb.isDensityMatrix_pauliChannel {p : Fin 4 → ℝ} (hp : IsPauliProb p)
    {ρ : Matrix (Fin 2) (Fin 2) ℂ} (hρ : ρ.IsDensityMatrix) :
    (pauliChannel p ρ).IsDensityMatrix := by
  rw [pauliChannel_eq_krausApply hp.1]
  exact hp.isKrausComplete_pauliMatrix.isDensityMatrix_krausApply hρ

/-- Extended two-qubit Pauli channel $(\mathcal{N}_A \otimes I_B)(\rho_{AB}) = \sum_{i=0}^3 p_i
(\sigma_i \otimes I_2) \rho_{AB} (\sigma_i \otimes I_2)$. -/
def extendedPauliChannel (p : Fin 4 → ℝ) (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  ∑ i : Fin 4, (p i : ℂ) •
    ((pauliMatrix i ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * ρ *
      (pauliMatrix i ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)))

/-- Definitional unfolding of `extendedPauliChannel`. -/
lemma extendedPauliChannel_def (p : Fin 4 → ℝ) (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    extendedPauliChannel p ρ = ∑ i : Fin 4, (p i : ℂ) •
      ((pauliMatrix i ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * ρ *
        (pauliMatrix i ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))) := by rfl

/-- For $p_i \ge 0$, `extendedPauliChannel p` equals `extendedKrausApply (randomUnitaryKraus p
pauliMatrix)`. -/
theorem extendedPauliChannel_eq_extendedKrausApply {p : Fin 4 → ℝ} (hp : ∀ i, 0 ≤ p i)
    (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    extendedPauliChannel p ρ = extendedKrausApply (randomUnitaryKraus p pauliMatrix) ρ := by
  rw [extendedPauliChannel_def, extendedKrausApply_def, krausApply_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [extendedKrausOp_apply, randomUnitaryKraus_apply, Matrix.smul_kronecker,
    Matrix.conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal,
    Matrix.conjTranspose_kronecker, conjTranspose_pauliMatrix, Matrix.conjTranspose_one,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul, Real.mul_self_sqrt (hp i)]

/-- Under `IsPauliProb p`, `extendedPauliChannel p` preserves two-qubit density matrices. -/
theorem IsPauliProb.isDensityMatrix_extendedPauliChannel {p : Fin 4 → ℝ} (hp : IsPauliProb p)
    {ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} (hρ : ρ.IsDensityMatrix) :
    (extendedPauliChannel p ρ).IsDensityMatrix := by
  rw [extendedPauliChannel_eq_extendedKrausApply hp.1, extendedKrausApply_def]
  exact hp.isKrausComplete_pauliMatrix.extendedKrausOp.isDensityMatrix_krausApply hρ

end PauliChannels

section QuantumSuperdenseCoding

private lemma inv_sqrt_two_mul_self :
    ((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) = (1 / 2 : ℂ) := by
  norm_cast; rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num

/-- The four maximally entangled two-qubit Bell state vectors indexed by `Fin 4` (`0`:
$|\Phi^+\rangle$, `1`: $|\Psi^+\rangle$, `2`: $|\Phi^-\rangle$, `3`: $|\Psi^-\rangle$). -/
def bellState : Fin 4 → Fin 2 × Fin 2 → ℂ
  | 0, (0, 0) => ((Real.sqrt 2)⁻¹ : ℂ)
  | 0, (0, 1) => 0
  | 0, (1, 0) => 0
  | 0, (1, 1) => ((Real.sqrt 2)⁻¹ : ℂ)
  | 1, (0, 0) => 0
  | 1, (0, 1) => ((Real.sqrt 2)⁻¹ : ℂ)
  | 1, (1, 0) => ((Real.sqrt 2)⁻¹ : ℂ)
  | 1, (1, 1) => 0
  | 2, (0, 0) => ((Real.sqrt 2)⁻¹ : ℂ)
  | 2, (0, 1) => 0
  | 2, (1, 0) => 0
  | 2, (1, 1) => -((Real.sqrt 2)⁻¹ : ℂ)
  | 3, (0, 0) => 0
  | 3, (0, 1) => ((Real.sqrt 2)⁻¹ : ℂ)
  | 3, (1, 0) => -((Real.sqrt 2)⁻¹ : ℂ)
  | 3, (1, 1) => 0

/-- Pre-shared maximally entangled EPR pair $|\Phi^+\rangle_{AB}$. -/
def eprState : Fin 2 × Fin 2 → ℂ := bellState 0

/-- Definitional unfolding of `eprState` as `bellState 0`. -/
lemma eprState_def : eprState = bellState 0 := by rfl

/-- Rank-one Bell projector density matrices indexed by `Fin 4`. -/
def bellDensity (k : Fin 4) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  pureStateDensity (bellState k)

/-- Definitional unfolding of `bellDensity`. -/
lemma bellDensity_def (k : Fin 4) : bellDensity k = pureStateDensity (bellState k) := by rfl

/-- Action of a local operator $A \otimes I_B$ on a bipartite state vector $\psi : m \times n \to
\mathbb{C}$. -/
theorem kronecker_one_mulVec_apply {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m m ℂ) (ψ : m × n → ℂ) (a : m) (b : n) :
    ((A ⊗ₖ (1 : Matrix n n ℂ)) *ᵥ ψ) (a, b) = ∑ a' : m, A a a' * ψ (a', b) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply]
  refine Finset.sum_congr rfl fun a' _ ↦ ?_
  rw [Finset.sum_eq_single b]
  · simp
  · intro b' _ hb'; simp [hb'.symm]
  · intro hb; exact False.elim (hb (Finset.mem_univ b))

/-- Superdense encoding for $b_0 b_1 = 00$: $(I_A \otimes I_B)|\Phi^+\rangle = |\Phi^+\rangle$. -/
theorem pauliMatrix_zero_kronecker_one_mulVec_eprState :
    (pauliMatrix 0 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ eprState = bellState 0 := by
  ext ⟨a, b⟩; rw [kronecker_one_mulVec_apply, Fin.sum_univ_two]
  fin_cases a <;> fin_cases b <;> simp [eprState_def, bellState]

/-- Superdense encoding for $b_0 b_1 = 01$: $(X_A \otimes I_B)|\Phi^+\rangle = |\Psi^+\rangle$. -/
theorem pauliMatrix_one_kronecker_one_mulVec_eprState :
    (pauliMatrix 1 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ eprState = bellState 1 := by
  ext ⟨a, b⟩; rw [kronecker_one_mulVec_apply, Fin.sum_univ_two]
  fin_cases a <;> fin_cases b <;> simp [eprState_def, bellState]

/-- Superdense encoding for $b_0 b_1 = 10$: $(Z_A \otimes I_B)|\Phi^+\rangle = |\Phi^-\rangle$. -/
theorem pauliMatrix_three_kronecker_one_mulVec_eprState :
    (pauliMatrix 3 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ eprState = bellState 2 := by
  ext ⟨a, b⟩; rw [kronecker_one_mulVec_apply, Fin.sum_univ_two]
  fin_cases a <;> fin_cases b <;> simp [eprState_def, bellState]

/-- Superdense encoding for $b_0 b_1 = 11$ via $(Z_A X_A \otimes I_B)|\Phi^+\rangle =
|\Psi^-\rangle$. -/
theorem pauliMatrix_three_mul_one_kronecker_one_mulVec_eprState :
    ((pauliMatrix 3 * pauliMatrix 1) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ eprState =
      bellState 3 := by
  ext ⟨a, b⟩; rw [kronecker_one_mulVec_apply, Fin.sum_univ_two]
  fin_cases a <;> fin_cases b <;> simp [eprState_def, bellState, Matrix.mul_apply, Fin.sum_univ_two]

/-- Reversed-order Pauli product $(X_A Z_A \otimes I_B)|\Phi^+\rangle = -|\Psi^-\rangle$. -/
theorem pauliMatrix_one_mul_three_kronecker_one_mulVec_eprState :
    ((pauliMatrix 1 * pauliMatrix 3) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ eprState =
      -bellState 3 := by
  ext ⟨a, b⟩; rw [kronecker_one_mulVec_apply, Fin.sum_univ_two]
  fin_cases a <;> fin_cases b <;> simp [eprState_def, bellState, Matrix.mul_apply, Fin.sum_univ_two]

/-- Literal negation of Eq. (9) ($b_0 b_1 = 11$): $(X_A Z_A \otimes I_B)|\Phi^+\rangle_{AB} \ne
|\Psi^-\rangle_{AB}$ (it equals $-|\Psi^-\rangle_{AB}$, matching `bellState 3` only up to a
global phase $-1$). -/
theorem pauliMatrix_one_mul_three_kronecker_one_mulVec_eprState_ne :
    ((pauliMatrix 1 * pauliMatrix 3) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ eprState ≠
      bellState 3 := by
  rw [pauliMatrix_one_mul_three_kronecker_one_mulVec_eprState]
  intro h
  have h01 := congrFun h (0, 1)
  simp only [Pi.neg_apply, bellState] at h01
  have hmul : (2 : ℂ) * ((Real.sqrt 2 : ℂ)⁻¹) = 0 := by linear_combination -h01
  simp at hmul

/-- Both $Z_A X_A \otimes I_B$ and $X_A Z_A \otimes I_B$ map `bellDensity 0` to `bellDensity 3`. -/
theorem pauliMatrix_one_mul_three_kronecker_one_conj_bellDensity_zero :
    ((pauliMatrix 1 * pauliMatrix 3) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * bellDensity 0 *
        ((pauliMatrix 1 * pauliMatrix 3) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))ᴴ = bellDensity 3 := by
  rw [bellDensity_def, mul_pureStateDensity_mul_conjTranspose, ← eprState_def,
    pauliMatrix_one_mul_three_kronecker_one_mulVec_eprState, pureStateDensity_neg,
    ← bellDensity_def]

/-- Every Bell state vector `bellState k` ($k \in \{0, 1, 2, 3\}$) is normalized. -/
theorem isPureStateVector_bellState (k : Fin 4) : IsPureStateVector (bellState k) := by
  rw [isPureStateVector_iff, Fintype.sum_prod_type]
  fin_cases k <;> simp [Fin.sum_univ_two, bellState] <;> norm_num

/-- The EPR state `eprState` is a normalized pure state vector. -/
theorem isPureStateVector_eprState : IsPureStateVector eprState := isPureStateVector_bellState 0

/-- Every Bell projector `bellDensity k` ($k \in \{0, 1, 2, 3\}$) is a two-qubit density matrix. -/
theorem isDensityMatrix_bellDensity (k : Fin 4) : (bellDensity k).IsDensityMatrix :=
  (isPureStateVector_bellState k).isDensityMatrix_pureStateDensity

/-- Every Bell projector `bellDensity k` is Hermitian. -/
theorem isHermitian_bellDensity (k : Fin 4) : (bellDensity k).IsHermitian :=
  (isDensityMatrix_bellDensity k).isHermitian

/-- Every Bell projector `bellDensity k` has unit trace. -/
@[simp, grind =] theorem trace_bellDensity (k : Fin 4) : (bellDensity k).trace = 1 :=
  (isDensityMatrix_bellDensity k).trace

/-- Orthonormality of the four Bell state vectors: $\langle \text{bellState}_j, \text{bellState}_k
\rangle = \delta_{j, k}$. -/
theorem sum_star_bellState_mul_bellState (j k : Fin 4) :
    (∑ ab : Fin 2 × Fin 2, star (bellState j ab) * bellState k ab) = if j = k then 1 else 0 := by
  rw [Fintype.sum_prod_type]
  fin_cases j <;> fin_cases k <;>
    simp [Fin.sum_univ_two, bellState, inv_sqrt_two_mul_self] <;> norm_num

/-- Orthogonality and idempotence of the Bell projectors: $\Pi_j \Pi_k = \delta_{j, k} \Pi_j$. -/
@[simp, grind =] theorem bellDensity_mul_bellDensity (j k : Fin 4) :
    bellDensity j * bellDensity k = if j = k then bellDensity j else 0 := by
  ext a b
  rw [bellDensity_def, bellDensity_def, pureStateDensity_mul_pureStateDensity_apply,
    sum_star_bellState_mul_bellState]
  by_cases hjk : j = k
  · subst hjk; simp [pureStateDensity_apply]
  · simp [hjk]

/-- Trace orthonormality of the Bell projectors: $\mathrm{tr}(\Pi_j \Pi_k) = \delta_{j, k}$. -/
theorem trace_bellDensity_mul (j k : Fin 4) :
    (bellDensity j * bellDensity k).trace = if j = k then 1 else 0 := by
  rw [bellDensity_mul_bellDensity]
  split_ifs
  · exact trace_bellDensity j
  · exact Matrix.trace_zero _ _

/-- Completeness of the Bell basis projectors: $\sum_{k=0}^3 \text{bellDensity}_k = I_4$. -/
@[simp, grind =] theorem sum_bellDensity :
    (∑ k : Fin 4, bellDensity k) = (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := by
  ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩; rw [Matrix.sum_apply, Fin.sum_univ_four]
  fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;>
    simp [bellDensity_def, pureStateDensity_apply, bellState, inv_sqrt_two_mul_self] <;> norm_num

/-- Sum of the odd-parity Bell projectors $|\Psi^+\rangle\langle\Psi^+| + |\Psi^-\rangle\langle
\Psi^-| = |0\rangle\langle 0| \otimes |1\rangle\langle 1| + |1\rangle\langle 1| \otimes
|0\rangle\langle 0|$. -/
theorem bellDensity_one_add_bellDensity_three :
    bellDensity 1 + bellDensity 3 =
      pureStateDensity ![1, 0] ⊗ₖ pureStateDensity ![0, 1] +
        pureStateDensity ![0, 1] ⊗ₖ pureStateDensity ![1, 0] := by
  ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
  fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;>
    simp [bellDensity_def, pureStateDensity_apply, bellState, inv_sqrt_two_mul_self] <;> norm_num

/-- Klein four-group index transition `bellPauliIndex i x` giving the Bell state index resulting
from applying $\sigma_i \otimes I_2$ to `bellDensity x`. -/
def bellPauliIndex : Fin 4 → Fin 4 → Fin 4
  | 0, x => x
  | 1, 0 => 1
  | 1, 1 => 0
  | 1, 2 => 3
  | 1, 3 => 2
  | 2, 0 => 3
  | 2, 1 => 2
  | 2, 2 => 1
  | 2, 3 => 0
  | 3, 0 => 2
  | 3, 1 => 3
  | 3, 2 => 0
  | 3, 3 => 1

/-- Definitional unfolding of `bellPauliIndex`. -/
lemma bellPauliIndex_def : bellPauliIndex = fun
      | 0, x => x
      | 1, 0 => 1
      | 1, 1 => 0
      | 1, 2 => 3
      | 1, 3 => 2
      | 2, 0 => 3
      | 2, 1 => 2
      | 2, 2 => 1
      | 2, 3 => 0
      | 3, 0 => 2
      | 3, 1 => 3
      | 3, 2 => 0
      | 3, 3 => 1 := by rfl

/-- Unique Pauli error index $i \in \mathrm{Fin}\,4$ mapping input Bell state $x$ to output Bell
state $y$ (`bellPauliIndex i x = y`). -/
def bellPauliSource (x y : Fin 4) : Fin 4 :=
  bellPauliIndex (bellPauliIndex (bellPauliIndex x 0) y) 0

/-- Definitional unfolding of `bellPauliSource`. -/
lemma bellPauliSource_def (x y : Fin 4) :
    bellPauliSource x y = bellPauliIndex (bellPauliIndex (bellPauliIndex x 0) y) 0 := by rfl

/-- `bellPauliSource 0 0 = 0`. -/
@[simp, grind =] theorem bellPauliSource_zero_zero : bellPauliSource 0 0 = 0 := by rfl
/-- `bellPauliSource 0 1 = 1`. -/
@[simp, grind =] theorem bellPauliSource_zero_one : bellPauliSource 0 1 = 1 := by rfl
/-- `bellPauliSource 0 2 = 3`. -/
@[simp, grind =] theorem bellPauliSource_zero_two : bellPauliSource 0 2 = 3 := by rfl
/-- `bellPauliSource 0 3 = 2`. -/
@[simp, grind =] theorem bellPauliSource_zero_three : bellPauliSource 0 3 = 2 := by rfl

/-- For every $i \in \mathrm{Fin}\,4$, `bellPauliIndex i` is an involution on $\mathrm{Fin}\,4$. -/
@[simp, grind =] theorem bellPauliIndex_involutive (i x : Fin 4) :
    bellPauliIndex i (bellPauliIndex i x) = x := by revert i x; decide

/-- `bellPauliSource x (bellPauliIndex i x) = i`. -/
@[simp, grind =] theorem bellPauliSource_bellPauliIndex (x i : Fin 4) :
    bellPauliSource x (bellPauliIndex i x) = i := by revert x i; decide

/-- `bellPauliIndex (bellPauliSource x y) x = y`. -/
@[simp, grind =] theorem bellPauliIndex_bellPauliSource (x y : Fin 4) :
    bellPauliIndex (bellPauliSource x y) x = y := by revert x y; decide

/-- `bellPauliSource x y = bellPauliSource y x`. -/
theorem bellPauliSource_comm (x y : Fin 4) :
    bellPauliSource x y = bellPauliSource y x := by revert x y; decide

/-- `bellPauliSource x y = 0` if and only if `y = x`. -/
@[simp, grind =] theorem bellPauliSource_eq_zero_iff (x y : Fin 4) :
    bellPauliSource x y = 0 ↔ y = x := by revert x y; decide

/-- Equivalence on `Fin 4` induced by `i ↦ bellPauliIndex i x` for a fixed input Bell state `x`. -/
def bellPauliEquiv (x : Fin 4) : Fin 4 ≃ Fin 4 where
  toFun i := bellPauliIndex i x
  invFun y := bellPauliSource x y
  left_inv i := bellPauliSource_bellPauliIndex x i
  right_inv y := bellPauliIndex_bellPauliSource x y

/-- Applying `bellPauliEquiv x` at `i` evaluates to `bellPauliIndex i x`. -/
@[simp, grind =] theorem bellPauliEquiv_apply (x i : Fin 4) :
    bellPauliEquiv x i = bellPauliIndex i x := by rfl

/-- Applying `(bellPauliEquiv x).symm` at `y` evaluates to `bellPauliSource x y`. -/
@[simp, grind =] theorem bellPauliEquiv_symm_apply (x y : Fin 4) :
    (bellPauliEquiv x).symm y = bellPauliSource x y := by rfl

/-- Action of $\sigma_i \otimes I_2$ on `bellDensity x`: $(\sigma_i \otimes
I_2)\,\text{bellDensity}_x\,(\sigma_i \otimes I_2) =
\text{bellDensity}_{\text{bellPauliIndex}\,i\,x}$. -/
@[simp, grind =] theorem pauliMatrix_kronecker_one_mul_bellDensity (i x : Fin 4) :
    (pauliMatrix i ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * bellDensity x *
        (pauliMatrix i ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) = bellDensity (bellPauliIndex i x) := by
  have hconj : (pauliMatrix i ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))ᴴ =
      pauliMatrix i ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [Matrix.conjTranspose_kronecker, conjTranspose_pauliMatrix, Matrix.conjTranspose_one]
  have hlhs : (pauliMatrix i ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * bellDensity x *
      (pauliMatrix i ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
      pureStateDensity ((pauliMatrix i ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ bellState x) := by
    rw [bellDensity_def, ← mul_pureStateDensity_mul_conjTranspose, hconj]
  rw [hlhs]; ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
  simp only [bellDensity_def, pureStateDensity_apply, kronecker_one_mulVec_apply,
    Fin.sum_univ_two]
  fin_cases i <;> fin_cases x <;> fin_cases a₁ <;> fin_cases a₂ <;>
    fin_cases b₁ <;> fin_cases b₂ <;> simp [bellPauliIndex, bellState] <;> ring_nf <;> simp

/-- Action of `extendedPauliChannel p` on any Bell projector `bellDensity x`. -/
theorem extendedPauliChannel_bellDensity (p : Fin 4 → ℝ) (x : Fin 4) :
    extendedPauliChannel p (bellDensity x) =
      ∑ i : Fin 4, (p i : ℂ) • bellDensity (bellPauliIndex i x) := by
  rw [extendedPauliChannel_def]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [pauliMatrix_kronecker_one_mul_bellDensity]

/-- Action of `extendedPauliChannel p` on the EPR state `bellDensity 0` ($|\Phi^+\rangle$). -/
theorem extendedPauliChannel_bellDensity_zero (p : Fin 4 → ℝ) :
    extendedPauliChannel p (bellDensity 0) = (p 0 : ℂ) • bellDensity 0 + (p 1 : ℂ) • bellDensity 1 +
        (p 3 : ℂ) • bellDensity 2 + (p 2 : ℂ) • bellDensity 3 := by
  rw [extendedPauliChannel_bellDensity, Fin.sum_univ_four]; dsimp [bellPauliIndex]; abel

/-- Bell-measurement transition probability $P(y \mid x) = \mathrm{Re}\,\mathrm{tr}(\Pi_y
(\mathcal{N}_A \otimes I_B)(\Pi_x))$. -/
def pauliSuperdenseTransition (p : Fin 4 → ℝ) (x y : Fin 4) : ℝ :=
  RCLike.re (bellDensity y * extendedPauliChannel p (bellDensity x)).trace

/-- Definitional unfolding of `pauliSuperdenseTransition`. -/
lemma pauliSuperdenseTransition_def (p : Fin 4 → ℝ) (x y : Fin 4) :
    pauliSuperdenseTransition p x y =
      RCLike.re (bellDensity y * extendedPauliChannel p (bellDensity x)).trace := by rfl

/-- Explicit closed-form evaluation $P(y \mid x) = p_{\text{bellPauliSource}\,x\,y}$. -/
@[simp, grind =] theorem pauliSuperdenseTransition_apply (p : Fin 4 → ℝ) (x y : Fin 4) :
    pauliSuperdenseTransition p x y = p (bellPauliSource x y) := by
  rw [pauliSuperdenseTransition_def, extendedPauliChannel_bellDensity, Finset.mul_sum,
    Matrix.trace_sum]
  have hterm : ∀ i : Fin 4,
      (bellDensity y * (p i : ℂ) • bellDensity (bellPauliIndex i x)).trace =
        if i = bellPauliSource x y then (p i : ℂ) else 0 := fun i ↦ by
    rw [Matrix.mul_smul, Matrix.trace_smul, trace_bellDensity_mul, smul_eq_mul]
    have hiff : (y = bellPauliIndex i x) = (i = bellPauliSource x y) :=
      propext (by revert i x y; decide)
    simp [hiff]
  simp_rw [hterm]; rw [Finset.sum_ite_eq' Finset.univ (bellPauliSource x y)]; simp

/-- Permuted-output evaluation: `pauliSuperdenseTransition p x (bellPauliEquiv x i) = p i`. -/
theorem pauliSuperdenseTransition_bellPauliEquiv (p : Fin 4 → ℝ) (x i : Fin 4) :
    pauliSuperdenseTransition p x (bellPauliEquiv x i) = p i := by
  rw [pauliSuperdenseTransition_apply, bellPauliEquiv_apply, bellPauliSource_bellPauliIndex]

/-- Symmetry of the Pauli superdense transition kernel: $P(y \mid x) = P(x \mid y)$. -/
theorem pauliSuperdenseTransition_comm (p : Fin 4 → ℝ) (x y : Fin 4) :
    pauliSuperdenseTransition p x y = pauliSuperdenseTransition p y x := by
  rw [pauliSuperdenseTransition_apply, pauliSuperdenseTransition_apply, bellPauliSource_comm]

/-- Summing any function `f` across row `x` equals `∑ i : Fin 4, f (p i)`. -/
theorem sum_pauliSuperdenseTransition_comp {α : Type*} [AddCommMonoid α] (f : ℝ → α)
    (p : Fin 4 → ℝ) (x : Fin 4) :
    (∑ y : Fin 4, f (pauliSuperdenseTransition p x y)) = ∑ i : Fin 4, f (p i) := by
  rw [← (bellPauliEquiv x).sum_comp]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [pauliSuperdenseTransition_bellPauliEquiv]

/-- Summing any function `f` down column `y` equals `∑ i : Fin 4, f (p i)`. -/
theorem sum_pauliSuperdenseTransition_left_comp {α : Type*} [AddCommMonoid α] (f : ℝ → α)
    (p : Fin 4 → ℝ) (y : Fin 4) :
    (∑ x : Fin 4, f (pauliSuperdenseTransition p x y)) = ∑ i : Fin 4, f (p i) := by
  simp_rw [pauliSuperdenseTransition_comm p _ y]; exact sum_pauliSuperdenseTransition_comp f p y

/-- Under `IsPauliProb p`, all transition probabilities `pauliSuperdenseTransition p x y` are
nonnegative. -/
theorem pauliSuperdenseTransition_nonneg {p : Fin 4 → ℝ} (hp : IsPauliProb p) (x y : Fin 4) :
    0 ≤ pauliSuperdenseTransition p x y := by
  rw [pauliSuperdenseTransition_apply]; exact hp.nonneg _

/-- Row normalization $\sum_{y=0}^3 P(y \mid x) = \sum_{i=0}^3 p_i$. -/
theorem sum_pauliSuperdenseTransition_right (p : Fin 4 → ℝ) (x : Fin 4) :
    (∑ y : Fin 4, pauliSuperdenseTransition p x y) = ∑ i : Fin 4, p i :=
  sum_pauliSuperdenseTransition_comp id p x

/-- Column sum $\sum_{x=0}^3 P(y \mid x) = \sum_{i=0}^3 p_i$ (double stochasticity). -/
theorem sum_pauliSuperdenseTransition_left (p : Fin 4 → ℝ) (y : Fin 4) :
    (∑ x : Fin 4, pauliSuperdenseTransition p x y) = ∑ i : Fin 4, p i :=
  sum_pauliSuperdenseTransition_left_comp id p y

/-- First encoded classical bit $b_0 \in \mathrm{Bool}$ of a Bell symbol $x \in \mathrm{Fin}\,4$. -/
def bellBit0 (x : Fin 4) : Bool := decide (2 ≤ x.val)

/-- Definitional unfolding of `bellBit0`. -/
lemma bellBit0_def (x : Fin 4) : bellBit0 x = decide (2 ≤ x.val) := by rfl

/-- Second encoded bit $b_1 \in \mathrm{Bool}$ of a Bell symbol $x \in \mathrm{Fin}\,4$. -/
def bellBit1 (x : Fin 4) : Bool := decide (x.val % 2 = 1)

/-- Definitional unfolding of `bellBit1`. -/
lemma bellBit1_def (x : Fin 4) : bellBit1 x = decide (x.val % 2 = 1) := by rfl

/-- Marginal crossover probability of the first bit $b_0$ equals $p_2 + p_3$ ($p_y + p_z$). -/
theorem sum_pauliSuperdenseTransition_bit0_ne (p : Fin 4 → ℝ) (x : Fin 4) :
    (∑ y : Fin 4, if bellBit0 y ≠ bellBit0 x then pauliSuperdenseTransition p x y else 0) =
      p 2 + p 3 := by
  fin_cases x <;> simp [Fin.sum_univ_four, bellPauliSource, bellPauliIndex, bellBit0] <;> ring

/-- Marginal non-flip probability of the first bit $b_0$ equals $p_0 + p_1$ ($1 - p + p_x$). -/
theorem sum_pauliSuperdenseTransition_bit0_eq (p : Fin 4 → ℝ) (x : Fin 4) :
    (∑ y : Fin 4, if bellBit0 y = bellBit0 x then pauliSuperdenseTransition p x y else 0) =
      p 0 + p 1 := by
  fin_cases x <;> simp [Fin.sum_univ_four, bellPauliSource, bellPauliIndex, bellBit0] <;> ring

/-- Marginal crossover probability of the second bit $b_1$ equals $p_1 + p_2$ ($p_x + p_y$). -/
theorem sum_pauliSuperdenseTransition_bit1_ne (p : Fin 4 → ℝ) (x : Fin 4) :
    (∑ y : Fin 4, if bellBit1 y ≠ bellBit1 x then pauliSuperdenseTransition p x y else 0) =
      p 1 + p 2 := by
  fin_cases x <;> simp [Fin.sum_univ_four, bellPauliSource, bellPauliIndex, bellBit1] <;> ring

/-- Marginal non-flip probability of the second bit $b_1$ equals $p_0 + p_3$ ($1 - p + p_z$). -/
theorem sum_pauliSuperdenseTransition_bit1_eq (p : Fin 4 → ℝ) (x : Fin 4) :
    (∑ y : Fin 4, if bellBit1 y = bellBit1 x then pauliSuperdenseTransition p x y else 0) =
      p 0 + p 3 := by
  fin_cases x <;> simp [Fin.sum_univ_four, bellPauliSource, bellPauliIndex, bellBit1] <;> ring

/-- `bellBit0 0 = false`. -/
@[simp, grind =] theorem bellBit0_zero : bellBit0 0 = false := by rfl
/-- `bellBit0 1 = false`. -/
@[simp, grind =] theorem bellBit0_one : bellBit0 1 = false := by rfl
/-- `bellBit0 2 = true`. -/
@[simp, grind =] theorem bellBit0_two : bellBit0 2 = true := by rfl
/-- `bellBit0 3 = true`. -/
@[simp, grind =] theorem bellBit0_three : bellBit0 3 = true := by rfl

/-- `bellBit1 0 = false`. -/
@[simp, grind =] theorem bellBit1_zero : bellBit1 0 = false := by rfl
/-- `bellBit1 1 = true`. -/
@[simp, grind =] theorem bellBit1_one : bellBit1 1 = true := by rfl
/-- `bellBit1 2 = false`. -/
@[simp, grind =] theorem bellBit1_two : bellBit1 2 = false := by rfl
/-- `bellBit1 3 = true`. -/
@[simp, grind =] theorem bellBit1_three : bellBit1 3 = true := by rfl

/-- Two-bit encoding $(b_0, b_1) \mapsto \mathrm{Fin}\,4$ of classical bit pairs as Bell basis
indices. -/
def bellOfBits : Bool → Bool → Fin 4
  | false, false => 0
  | false, true => 1
  | true, false => 2
  | true, true => 3

/-- Definitional unfolding of `bellOfBits`. -/
lemma bellOfBits_def : bellOfBits = fun
    | false, false => 0
    | false, true => 1
    | true, false => 2
    | true, true => 3 := by rfl

/-- `bellOfBits false false = 0`. -/
@[simp, grind =] theorem bellOfBits_false_false : bellOfBits false false = 0 := by rfl
/-- `bellOfBits false true = 1`. -/
@[simp, grind =] theorem bellOfBits_false_true : bellOfBits false true = 1 := by rfl
/-- `bellOfBits true false = 2`. -/
@[simp, grind =] theorem bellOfBits_true_false : bellOfBits true false = 2 := by rfl
/-- `bellOfBits true true = 3`. -/
@[simp, grind =] theorem bellOfBits_true_true : bellOfBits true true = 3 := by rfl

/-- Bijection `Bool × Bool ≃ Fin 4` identifying two classical bits with Bell symbol indices. -/
def bellBitsEquiv : Bool × Bool ≃ Fin 4 where
  toFun b := bellOfBits b.1 b.2
  invFun x := (bellBit0 x, bellBit1 x)
  left_inv b := by rcases b with ⟨_ | _, _ | _⟩ <;> rfl
  right_inv x := by fin_cases x <;> rfl

/-- Applying `bellBitsEquiv` at `(b₀, b₁)` gives `bellOfBits b₀ b₁`. -/
@[simp, grind =] theorem bellBitsEquiv_apply (b₀ b₁ : Bool) :
    bellBitsEquiv (b₀, b₁) = bellOfBits b₀ b₁ := by rfl

/-- Applying `bellBitsEquiv.symm` at `x` gives `(bellBit0 x, bellBit1 x)`. -/
@[simp, grind =] theorem bellBitsEquiv_symm_apply (x : Fin 4) :
    bellBitsEquiv.symm x = (bellBit0 x, bellBit1 x) := by rfl

/-- Bit-0 marginal crossover sum for `(b₀, b₁) ↦ y₀` over `y₁ : Bool`. -/
theorem sum_pauliSuperdenseTransition_bellOfBits_fst (p : Fin 4 → ℝ) (b₀ b₁ y₀ : Bool) :
    (∑ y₁ : Bool, pauliSuperdenseTransition p (bellOfBits b₀ b₁) (bellOfBits y₀ y₁)) =
      if y₀ = b₀ then p 0 + p 1 else p 2 + p 3 := by
  cases b₀ <;> cases b₁ <;> cases y₀ <;>
    simp [pauliSuperdenseTransition_apply, bellPauliSource, bellPauliIndex] <;> ring

/-- Bit-1 marginal crossover sum for `(b₀, b₁) ↦ y₁` over `y₀ : Bool`. -/
theorem sum_pauliSuperdenseTransition_bellOfBits_snd (p : Fin 4 → ℝ) (b₀ b₁ y₁ : Bool) :
    (∑ y₀ : Bool, pauliSuperdenseTransition p (bellOfBits b₀ b₁) (bellOfBits y₀ y₁)) =
      if y₁ = b₁ then p 0 + p 3 else p 1 + p 2 := by
  cases b₀ <;> cases b₁ <;> cases y₁ <;>
    simp [pauliSuperdenseTransition_apply, bellPauliSource, bellPauliIndex] <;> ring

end QuantumSuperdenseCoding

end Papers.arxiv_2110_08078
end
