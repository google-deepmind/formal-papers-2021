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

public import Papers.arxiv_2110_08078.ClassicalTrajectory

/-!
# Quantum Switch Channel, Control-Qubit Algebra, and Pauli Branch Collapse

This module formalizes Section IV.B, Remark 3, and the channel-collapse derivation of Appendix B
of `arXiv:2110.08078v2` under standard Lean axioms:

1. **Control-qubit basis states and projectors**: computational basis states (`ketZero`, `ketOne`,
   `projZero`, `projOne`), Hadamard basis states (`ketPlus`, `ketMinus`, `projPlus`, `projMinus`),
   orthonormality, completeness, and the Pauli-$Z$ conjugation identity
   $Z|+\rangle\langle +|Z = |-\rangle\langle -|$.
2. **Quantum trajectory (quantum switch) supermap**: Kraus operators `switchKrausOp`, channel
   action `switchChannel`, Kraus completeness (`IsKrausComplete.switchKrausOp`), CPTP preservation,
   definite causal order recovery at $|0\rangle\langle 0|$ and $|1\rangle\langle 1|$
   (`switchChannel_projZero`, `switchChannel_projOne`), and Remark 3 commuting vs. anticommuting
   operator collapse (`switchKrausOp_conj_projPlus_of_anticommute`,
   `switchKrausOp_conj_projPlus_of_commute`).
3. **Pauli switch decomposition and collapsed branch channels (Appendix B, Eqs. 57, 59–60)**:
   `pauliSwitchUnnormPlus`, `pauliSwitchUnnormMinus`, `switchChannel_pauliMatrix_projPlus`,
   `switchCollapsedPlusProb`, `switchCollapsedMinusProb`, `pauliSwitchCollapsedPlus`, and
   `pauliSwitchCollapsedMinus`.

## Main declarations

- `Papers.arxiv_2110_08078.ketZero`, `Papers.arxiv_2110_08078.ketOne`,
  `Papers.arxiv_2110_08078.projZero`, `Papers.arxiv_2110_08078.projOne`,
  `Papers.arxiv_2110_08078.ketPlus`, `Papers.arxiv_2110_08078.ketMinus`,
  `Papers.arxiv_2110_08078.projPlus`, `Papers.arxiv_2110_08078.projMinus`.
- `Papers.arxiv_2110_08078.switchKrausOp`,
  `Papers.arxiv_2110_08078.switchChannel`,
  `Papers.arxiv_2110_08078.IsKrausComplete.switchKrausOp`,
  `Papers.arxiv_2110_08078.switchChannel_projZero`,
  `Papers.arxiv_2110_08078.switchChannel_projOne`,
  `Papers.arxiv_2110_08078.switchKrausOp_conj_projPlus_of_anticommute`,
  `Papers.arxiv_2110_08078.switchKrausOp_conj_projPlus_of_commute`.
- `Papers.arxiv_2110_08078.pauliSwitchUnnormPlus`,
  `Papers.arxiv_2110_08078.pauliSwitchUnnormMinus`,
  `Papers.arxiv_2110_08078.switchChannel_pauliMatrix_projPlus`,
  `Papers.arxiv_2110_08078.switchCollapsedPlusProb`,
  `Papers.arxiv_2110_08078.switchCollapsedMinusProb`,
  `Papers.arxiv_2110_08078.pauliSwitchCollapsedPlus`,
  `Papers.arxiv_2110_08078.pauliSwitchCollapsedMinus`.

## Source correspondence

In `main.tex` (lines 325–358 and 790–821):
- Section IV.B (``, Eqs. 24–27, Fig. 2, Remark 3): `switchKrausOp`,
  `switchChannel`, `switchChannel_projZero`, `switchChannel_projOne`,
  `switchKrausOp_of_anticommute`, `switchKrausOp_conj_projPlus_of_anticommute`,
  `switchKrausOp_of_commute`, `switchKrausOp_conj_projPlus_of_commute`.
- Appendix B (``, Eqs. 57, 59–60):
  `switchChannel_pauliMatrix_projPlus`, `switchCollapsedPlusProb`, `switchCollapsedMinusProb`,
  `pauliSwitchCollapsedPlus`, `pauliSwitchCollapsedMinus`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ComplexOrder Kronecker Matrix

namespace Papers.arxiv_2110_08078

section ControlQubitAndSwitch
variable {ι₁ ι₂ m n : Type*}

private lemma inv_sqrt_two_mul_self :
    ((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) = (1 / 2 : ℂ) := by
  norm_cast; rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num

/-- Control-qubit computational basis state vector $|0\rangle = (1, 0)^T$. -/
def ketZero : Fin 2 → ℂ := ![1, 0]

/-- Definitional unfolding of `ketZero`. -/
lemma ketZero_def : ketZero = ![1, 0] := by rfl

/-- Control-qubit computational basis state vector $|1\rangle = (0, 1)^T$. -/
def ketOne : Fin 2 → ℂ := ![0, 1]

/-- Definitional unfolding of `ketOne`. -/
lemma ketOne_def : ketOne = ![0, 1] := by rfl

/-- Rank-one computational basis projector $|0\rangle\langle 0|$. -/
def projZero : Matrix (Fin 2) (Fin 2) ℂ := pureStateDensity ketZero

/-- Definitional unfolding of `projZero`. -/
lemma projZero_def : projZero = pureStateDensity ketZero := by rfl

/-- Rank-one computational basis projector $|1\rangle\langle 1|$. -/
def projOne : Matrix (Fin 2) (Fin 2) ℂ := pureStateDensity ketOne

/-- Definitional unfolding of `projOne`. -/
lemma projOne_def : projOne = pureStateDensity ketOne := by rfl

/-- Control-qubit Hadamard basis state vector $|+\rangle = (|0\rangle + |1\rangle) / \sqrt{2}$. -/
def ketPlus : Fin 2 → ℂ := ![((Real.sqrt 2)⁻¹ : ℂ), ((Real.sqrt 2)⁻¹ : ℂ)]

/-- Definitional unfolding of `ketPlus`. -/
lemma ketPlus_def : ketPlus = ![((Real.sqrt 2)⁻¹ : ℂ), ((Real.sqrt 2)⁻¹ : ℂ)] := by rfl

/-- Control-qubit Hadamard basis state vector $|-\rangle = (|0\rangle - |1\rangle) / \sqrt{2}$. -/
def ketMinus : Fin 2 → ℂ := ![((Real.sqrt 2)⁻¹ : ℂ), -((Real.sqrt 2)⁻¹ : ℂ)]

/-- Definitional unfolding of `ketMinus`. -/
lemma ketMinus_def : ketMinus = ![((Real.sqrt 2)⁻¹ : ℂ), -((Real.sqrt 2)⁻¹ : ℂ)] := by rfl

/-- Rank-one Hadamard basis projector $|+\rangle\langle +|$. -/
def projPlus : Matrix (Fin 2) (Fin 2) ℂ := pureStateDensity ketPlus

/-- Definitional unfolding of `projPlus`. -/
lemma projPlus_def : projPlus = pureStateDensity ketPlus := by rfl

/-- Rank-one Hadamard basis projector $|-\rangle\langle -|$. -/
def projMinus : Matrix (Fin 2) (Fin 2) ℂ := pureStateDensity ketMinus

/-- Definitional unfolding of `projMinus`. -/
lemma projMinus_def : projMinus = pureStateDensity ketMinus := by rfl

/-- `ketZero` is a normalized pure state vector. -/
theorem isPureStateVector_ketZero : IsPureStateVector ketZero := by
  rw [isPureStateVector_iff, Fin.sum_univ_two]; simp [ketZero]

/-- `ketOne` is a normalized pure state vector. -/
theorem isPureStateVector_ketOne : IsPureStateVector ketOne := by
  rw [isPureStateVector_iff, Fin.sum_univ_two]; simp [ketOne]

/-- `ketPlus` is a normalized pure state vector. -/
theorem isPureStateVector_ketPlus : IsPureStateVector ketPlus := by
  rw [isPureStateVector_iff, Fin.sum_univ_two]; simp [ketPlus]; norm_num

/-- `ketMinus` is a normalized pure state vector. -/
theorem isPureStateVector_ketMinus : IsPureStateVector ketMinus := by
  rw [isPureStateVector_iff, Fin.sum_univ_two]; simp [ketMinus]; norm_num

/-- `projZero` ($|0\rangle\langle 0|$) is a density matrix. -/
theorem isDensityMatrix_projZero : projZero.IsDensityMatrix :=
  isPureStateVector_ketZero.isDensityMatrix_pureStateDensity

/-- `projOne` ($|1\rangle\langle 1|$) is a density matrix. -/
theorem isDensityMatrix_projOne : projOne.IsDensityMatrix :=
  isPureStateVector_ketOne.isDensityMatrix_pureStateDensity

/-- `projPlus` ($|+\rangle\langle +|$) is a density matrix. -/
theorem isDensityMatrix_projPlus : projPlus.IsDensityMatrix :=
  isPureStateVector_ketPlus.isDensityMatrix_pureStateDensity

/-- `projMinus` ($|-\rangle\langle -|$) is a density matrix. -/
theorem isDensityMatrix_projMinus : projMinus.IsDensityMatrix :=
  isPureStateVector_ketMinus.isDensityMatrix_pureStateDensity

/-- `projZero` is Hermitian. -/
@[simp, grind =] theorem conjTranspose_projZero : projZeroᴴ = projZero :=
  conjTranspose_pureStateDensity ketZero

/-- `projOne` is Hermitian. -/
@[simp, grind =] theorem conjTranspose_projOne : projOneᴴ = projOne :=
  conjTranspose_pureStateDensity ketOne

/-- `projPlus` is Hermitian. -/
@[simp, grind =] theorem conjTranspose_projPlus : projPlusᴴ = projPlus :=
  conjTranspose_pureStateDensity ketPlus

/-- `projMinus` is Hermitian. -/
@[simp, grind =] theorem conjTranspose_projMinus : projMinusᴴ = projMinus :=
  conjTranspose_pureStateDensity ketMinus

/-- `projZero` has unit trace. -/
@[simp, grind =] theorem trace_projZero : projZero.trace = 1 := isDensityMatrix_projZero.trace

/-- `projOne` has unit trace. -/
@[simp, grind =] theorem trace_projOne : projOne.trace = 1 := isDensityMatrix_projOne.trace

/-- `projPlus` has unit trace. -/
@[simp, grind =] theorem trace_projPlus : projPlus.trace = 1 := isDensityMatrix_projPlus.trace

/-- `projMinus` has unit trace. -/
@[simp, grind =] theorem trace_projMinus : projMinus.trace = 1 := isDensityMatrix_projMinus.trace

/-- Idempotence of $|0\rangle\langle 0|$. -/
@[simp, grind =] theorem projZero_mul_projZero : projZero * projZero = projZero := by
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [projZero, pureStateDensity_apply, ketZero, Matrix.mul_apply, Fin.sum_univ_two]

/-- Idempotence of $|1\rangle\langle 1|$. -/
@[simp, grind =] theorem projOne_mul_projOne : projOne * projOne = projOne := by
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [projOne, pureStateDensity_apply, ketOne, Matrix.mul_apply, Fin.sum_univ_two]

/-- Orthogonality $|0\rangle\langle 0| \cdot |1\rangle\langle 1| = 0$. -/
@[simp, grind =] theorem projZero_mul_projOne : projZero * projOne = 0 := by
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [projZero, projOne, pureStateDensity_apply, ketZero, ketOne, Matrix.mul_apply,
      Fin.sum_univ_two]

/-- Orthogonality $|1\rangle\langle 1| \cdot |0\rangle\langle 0| = 0$. -/
@[simp, grind =] theorem projOne_mul_projZero : projOne * projZero = 0 := by
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [projZero, projOne, pureStateDensity_apply, ketZero, ketOne, Matrix.mul_apply,
      Fin.sum_univ_two]

/-- Idempotence of $|+\rangle\langle +|$. -/
@[simp, grind =] theorem projPlus_mul_projPlus : projPlus * projPlus = projPlus := by
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [projPlus, pureStateDensity_apply, ketPlus, Matrix.mul_apply, Fin.sum_univ_two,
      inv_sqrt_two_mul_self] <;> ring

/-- Idempotence of $|-\rangle\langle -|$. -/
@[simp, grind =] theorem projMinus_mul_projMinus : projMinus * projMinus = projMinus := by
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [projMinus, pureStateDensity_apply, ketMinus, Matrix.mul_apply, Fin.sum_univ_two,
      inv_sqrt_two_mul_self] <;> ring

/-- Orthogonality $|+\rangle\langle +| \cdot |-\rangle\langle -| = 0$. -/
@[simp, grind =] theorem projPlus_mul_projMinus : projPlus * projMinus = 0 := by
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [projPlus, projMinus, pureStateDensity_apply, ketPlus, ketMinus, Matrix.mul_apply,
      Fin.sum_univ_two, inv_sqrt_two_mul_self]

/-- Orthogonality $|-\rangle\langle -| \cdot |+\rangle\langle +| = 0$. -/
@[simp, grind =] theorem projMinus_mul_projPlus : projMinus * projPlus = 0 := by
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [projPlus, projMinus, pureStateDensity_apply, ketPlus, ketMinus, Matrix.mul_apply,
      Fin.sum_univ_two, inv_sqrt_two_mul_self]

/-- Computational basis completeness $|0\rangle\langle 0| + |1\rangle\langle 1| = I_2$. -/
@[simp, grind =] theorem projZero_add_projOne :
    projZero + projOne = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [projZero, projOne, pureStateDensity_apply, ketZero, ketOne]

/-- Hadamard basis completeness $|+\rangle\langle +| + |-\rangle\langle -| = I_2$. -/
@[simp, grind =] theorem projPlus_add_projMinus :
    projPlus + projMinus = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [projPlus, projMinus, pureStateDensity_apply, ketPlus, ketMinus,
      inv_sqrt_two_mul_self] <;> norm_num

/-- Pauli-$Z$ decomposition $|0\rangle\langle 0| - |1\rangle\langle 1| = Z$. -/
@[simp, grind =] theorem projZero_sub_projOne : projZero - projOne = pauliMatrix 3 := by
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [projZero, projOne, pureStateDensity_apply, ketZero, ketOne]

/-- Pauli-$Z$ maps $|+\rangle$ to $|-\rangle$ ($Z|+\rangle = |-\rangle$). -/
theorem pauliMatrix_three_mulVec_ketPlus :
    pauliMatrix 3 *ᵥ ketPlus = ketMinus := by
  ext a; fin_cases a <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, ketPlus, ketMinus]

/-- Pauli-$Z$ maps $|-\rangle$ to $|+\rangle$ ($Z|-\rangle = |+\rangle$). -/
theorem pauliMatrix_three_mulVec_ketMinus :
    pauliMatrix 3 *ᵥ ketMinus = ketPlus := by
  ext a; fin_cases a <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, ketPlus, ketMinus]

/-- Conjugating $|+\rangle\langle +|$ by Pauli-$Z$ yields $|-\rangle\langle -|$
($Z |+\rangle\langle +| Z^\dagger = |-\rangle\langle -$). -/
theorem pauliMatrix_three_mul_projPlus_mul_conjTranspose :
    pauliMatrix 3 * projPlus * (pauliMatrix 3)ᴴ = projMinus := by
  rw [projPlus_def, mul_pureStateDensity_mul_conjTranspose, pauliMatrix_three_mulVec_ketPlus,
    ← projMinus_def]

/-- Self-adjoint form $Z |+\rangle\langle +| Z = |-\rangle\langle -|$. -/
theorem pauliMatrix_three_mul_projPlus_mul_three :
    pauliMatrix 3 * projPlus * pauliMatrix 3 = projMinus := by
  simpa only [conjTranspose_pauliMatrix] using pauliMatrix_three_mul_projPlus_mul_conjTranspose

/-- Self-adjoint form $Z |-\rangle\langle -| Z = |+\rangle\langle +|$. -/
theorem pauliMatrix_three_mul_projMinus_mul_three :
    pauliMatrix 3 * projMinus * pauliMatrix 3 = projPlus := by
  have h := mul_pureStateDensity_mul_conjTranspose (pauliMatrix 3) ketMinus
  rwa [conjTranspose_pauliMatrix, pauliMatrix_three_mulVec_ketMinus, ← projMinus_def,
    ← projPlus_def] at h

/-- The Kronecker product $\rho \otimes \omega$ of two density matrices is a density matrix. -/
theorem isDensityMatrix_kronecker [Fintype m] [Fintype n]
    {ρ : Matrix m m ℂ} {ω : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) (hω : ω.IsDensityMatrix) :
    (ρ ⊗ₖ ω).IsDensityMatrix := by
  rw [Matrix.isDensityMatrix_iff]
  exact ⟨hρ.posSemidef.kronecker hω.posSemidef,
    by rw [Matrix.trace_kronecker, hρ.trace, hω.trace, mul_one]⟩

/-- Quantum-switch Kraus operators $W_{i, j} = E_j D_i \otimes |0\rangle\langle 0| +
D_i E_j \otimes |1\rangle\langle 1|$ governing the superposition of causal orders
$\mathcal{D} \to \mathcal{E}$ and $\mathcal{E} \to \mathcal{D}$. -/
def switchKrausOp [Fintype n] (D : ι₁ → Matrix n n ℂ) (E : ι₂ → Matrix n n ℂ)
    (ij : ι₁ × ι₂) : Matrix (n × Fin 2) (n × Fin 2) ℂ :=
  (E ij.2 * D ij.1) ⊗ₖ projZero + (D ij.1 * E ij.2) ⊗ₖ projOne

/-- Definitional unfolding of `switchKrausOp`. -/
lemma switchKrausOp_def [Fintype n] (D : ι₁ → Matrix n n ℂ) (E : ι₂ → Matrix n n ℂ) :
    switchKrausOp D E = fun ij ↦
      (E ij.2 * D ij.1) ⊗ₖ projZero + (D ij.1 * E ij.2) ⊗ₖ projOne := by rfl

/-- Pointwise evaluation of `switchKrausOp D E (i, j)`. -/
@[simp, grind =] theorem switchKrausOp_apply [Fintype n] (D : ι₁ → Matrix n n ℂ)
    (E : ι₂ → Matrix n n ℂ) (i : ι₁) (j : ι₂) :
    switchKrausOp D E (i, j) = (E j * D i) ⊗ₖ projZero + (D i * E j) ⊗ₖ projOne := by rfl

/-- Resultant quantum-trajectory channel $\mathcal{S}_\omega(\mathcal{D}, \mathcal{E})(\rho) =
\sum_{i, j} W_{i, j} (\rho \otimes \omega) W_{i, j}^\dagger$ with control qubit state $\omega$.
-/
def switchChannel [Fintype ι₁] [Fintype ι₂] [Fintype n] (D : ι₁ → Matrix n n ℂ)
    (E : ι₂ → Matrix n n ℂ) (ω : Matrix (Fin 2) (Fin 2) ℂ) (ρ : Matrix n n ℂ) :
    Matrix (n × Fin 2) (n × Fin 2) ℂ :=
  krausApply (switchKrausOp D E) (ρ ⊗ₖ ω)

/-- Definitional unfolding of `switchChannel`. -/
lemma switchChannel_def [Fintype ι₁] [Fintype ι₂] [Fintype n] (D : ι₁ → Matrix n n ℂ)
    (E : ι₂ → Matrix n n ℂ) (ω : Matrix (Fin 2) (Fin 2) ℂ) (ρ : Matrix n n ℂ) :
    switchChannel D E ω ρ = krausApply (switchKrausOp D E) (ρ ⊗ₖ ω) := by rfl

private lemma sum_kronecker_right_fin_two {ι : Type*} [Fintype ι] (A : ι → Matrix n n ℂ)
    (B : Matrix (Fin 2) (Fin 2) ℂ) :
    (∑ i : ι, A i) ⊗ₖ B = ∑ i : ι, (A i ⊗ₖ B) := by
  ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩; simp [Matrix.sum_apply, Finset.sum_mul]

private lemma kronecker_add_right (A : Matrix n n ℂ) (B₁ B₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    A ⊗ₖ (B₁ + B₂) = A ⊗ₖ B₁ + A ⊗ₖ B₂ := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp [mul_add]

private lemma kronecker_sub_right (A : Matrix n n ℂ) (B₁ B₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    A ⊗ₖ (B₁ - B₂) = A ⊗ₖ B₁ - A ⊗ₖ B₂ := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp [mul_sub]

private lemma kronecker_neg_left (A : Matrix n n ℂ) (B : Matrix (Fin 2) (Fin 2) ℂ) :
    (-A) ⊗ₖ B = -(A ⊗ₖ B) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp

/-- Pairwise product $(W_{i, j})^\dagger W_{i, j} = (E_j D_i)^\dagger (E_j D_i) \otimes
|0\rangle\langle 0| + (D_i E_j)^\dagger (D_i E_j) \otimes |1\rangle\langle 1|$. -/
theorem conjTranspose_switchKrausOp_mul_self [Fintype n] (D : ι₁ → Matrix n n ℂ)
    (E : ι₂ → Matrix n n ℂ) (ij : ι₁ × ι₂) :
    (switchKrausOp D E ij)ᴴ * switchKrausOp D E ij =
      ((E ij.2 * D ij.1)ᴴ * (E ij.2 * D ij.1)) ⊗ₖ projZero +
        ((D ij.1 * E ij.2)ᴴ * (D ij.1 * E ij.2)) ⊗ₖ projOne := by
  rcases ij with ⟨i, j⟩
  simp only [switchKrausOp_apply, Matrix.conjTranspose_add, Matrix.conjTranspose_kronecker,
    conjTranspose_projZero, conjTranspose_projOne, Matrix.add_mul, Matrix.mul_add,
    ← Matrix.mul_kronecker_mul, projZero_mul_projZero, projOne_mul_projOne,
    projZero_mul_projOne, projOne_mul_projZero, Matrix.kronecker_zero, add_zero, zero_add]

/-- If `D` and `E` satisfy `IsKrausComplete`, then the quantum-switch Kraus operators
`switchKrausOp D E` satisfy `IsKrausComplete`. -/
theorem IsKrausComplete.switchKrausOp [Fintype ι₁] [Fintype ι₂] [Fintype n] [DecidableEq n]
    {D : ι₁ → Matrix n n ℂ} {E : ι₂ → Matrix n n ℂ}
    (hD : IsKrausComplete D) (hE : IsKrausComplete E) :
    IsKrausComplete (Papers.arxiv_2110_08078.switchKrausOp D E) := by
  rw [isKrausComplete_iff]
  simp_rw [conjTranspose_switchKrausOp_mul_self, Finset.sum_add_distrib,
    ← sum_kronecker_right_fin_two]
  have h1 : (∑ ij : ι₁ × ι₂, (E ij.2 * D ij.1)ᴴ * (E ij.2 * D ij.1)) = 1 := by
    simpa only [← serialKrausOp_apply] using isKrausComplete_iff.mp (hD.serialKrausOp hE)
  have h2 : (∑ ij : ι₁ × ι₂, (D ij.1 * E ij.2)ᴴ * (D ij.1 * E ij.2)) = 1 := by
    rw [Fintype.sum_prod_type_right]
    have hED := isKrausComplete_iff.mp (hE.serialKrausOp hD)
    simp only [serialKrausOp_def, Fintype.sum_prod_type] at hED
    exact hED
  rw [h1, h2, ← kronecker_add_right, projZero_add_projOne, Matrix.one_kronecker_one]

/-- Under `IsKrausComplete D` and `IsKrausComplete E`, `switchChannel D E ω ρ` has trace
$\mathrm{tr}(\rho)\,\mathrm{tr}(\omega)$. -/
theorem IsKrausComplete.trace_switchChannel [Fintype ι₁] [Fintype ι₂] [Fintype n] [DecidableEq n]
    {D : ι₁ → Matrix n n ℂ} {E : ι₂ → Matrix n n ℂ}
    (hD : IsKrausComplete D) (hE : IsKrausComplete E)
    (ω : Matrix (Fin 2) (Fin 2) ℂ) (ρ : Matrix n n ℂ) :
    (switchChannel D E ω ρ).trace = ρ.trace * ω.trace := by
  rw [switchChannel_def, (hD.switchKrausOp hE).trace_krausApply, Matrix.trace_kronecker]

/-- Under `IsKrausComplete D` and `IsKrausComplete E`, `switchChannel D E ω ρ` is a density
matrix whenever $\rho$ and $\omega$ are density matrices. -/
theorem IsKrausComplete.isDensityMatrix_switchChannel [Fintype ι₁] [Fintype ι₂] [Fintype n]
    [DecidableEq n] {D : ι₁ → Matrix n n ℂ} {E : ι₂ → Matrix n n ℂ}
    (hD : IsKrausComplete D) (hE : IsKrausComplete E)
    {ω : Matrix (Fin 2) (Fin 2) ℂ} (hω : ω.IsDensityMatrix)
    {ρ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) :
    (switchChannel D E ω ρ).IsDensityMatrix := by
  rw [switchChannel_def]
  exact (hD.switchKrausOp hE).isDensityMatrix_krausApply (isDensityMatrix_kronecker hρ hω)

/-- Initializing the control qubit in $\omega = |0\rangle\langle 0|$ collapses the quantum
trajectory to the definite causal order $\mathcal{D} \to \mathcal{E}$:
$\mathcal{S}_{|0\rangle\langle 0|}(\mathcal{D}, \mathcal{E})(\rho) =
\mathcal{S}(\mathcal{D}, \mathcal{E})(\rho) \otimes |0\rangle\langle 0|$. -/
@[simp, grind =] theorem switchChannel_projZero [Fintype ι₁] [Fintype ι₂] [Fintype n]
    (D : ι₁ → Matrix n n ℂ) (E : ι₂ → Matrix n n ℂ) (ρ : Matrix n n ℂ) :
    switchChannel D E projZero ρ = serialChannel D E ρ ⊗ₖ projZero := by
  rw [switchChannel_def, serialChannel_def, krausApply_def, krausApply_def,
    sum_kronecker_right_fin_two]
  refine Finset.sum_congr rfl fun ⟨i, j⟩ _ ↦ ?_
  simp only [switchKrausOp_apply, serialKrausOp_apply, Matrix.conjTranspose_add,
    Matrix.conjTranspose_kronecker, conjTranspose_projZero, conjTranspose_projOne,
    Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_kronecker_mul, projZero_mul_projZero,
    projOne_mul_projZero, projZero_mul_projOne, Matrix.kronecker_zero, add_zero]

/-- Initializing the control qubit in $\omega = |1\rangle\langle 1|$ collapses the quantum
trajectory to the reversed definite causal order $\mathcal{E} \to \mathcal{D}$:
$\mathcal{S}_{|1\rangle\langle 1|}(\mathcal{D}, \mathcal{E})(\rho) =
\mathcal{S}(\mathcal{E}, \mathcal{D})(\rho) \otimes |1\rangle\langle 1|$. -/
@[simp, grind =] theorem switchChannel_projOne [Fintype ι₁] [Fintype ι₂] [Fintype n]
    (D : ι₁ → Matrix n n ℂ) (E : ι₂ → Matrix n n ℂ) (ρ : Matrix n n ℂ) :
    switchChannel D E projOne ρ = serialChannel E D ρ ⊗ₖ projOne := by
  rw [switchChannel_def, serialChannel_def, krausApply_def, krausApply_def,
    sum_kronecker_right_fin_two, Fintype.sum_prod_type, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [switchKrausOp_apply, serialKrausOp_apply, Matrix.conjTranspose_add,
    Matrix.conjTranspose_kronecker, conjTranspose_projZero, conjTranspose_projOne,
    Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_kronecker_mul, projOne_mul_projOne,
    projZero_mul_projOne, projOne_mul_projZero, Matrix.kronecker_zero, zero_add]

/-- For two anticommuting Kraus operators $D_1 E_1 = -E_1 D_1$, the quantum-switch Kraus operator
simplifies to $E_1 D_1 \otimes Z$. -/
theorem switchKrausOp_of_anticommute [Fintype n] {D₁ E₁ : Matrix n n ℂ}
    (h : D₁ * E₁ = -(E₁ * D₁)) :
    (E₁ * D₁) ⊗ₖ projZero + (D₁ * E₁) ⊗ₖ projOne = (E₁ * D₁) ⊗ₖ pauliMatrix 3 := by
  rw [h, kronecker_neg_left, ← sub_eq_add_neg, ← kronecker_sub_right, projZero_sub_projOne]

/-- If $D_1$ and $E_1$ anticommute ($D_1 E_1 = -E_1 D_1$) and the control qubit is initialized in
$\omega = |+\rangle\langle +|$, the quantum-switch Kraus operator $W_{1, 1}$ transforms the
control qubit into $|-\rangle\langle -|$. -/
theorem switchKrausOp_conj_projPlus_of_anticommute [Fintype n] {D₁ E₁ : Matrix n n ℂ}
    (h : D₁ * E₁ = -(E₁ * D₁)) (ρ : Matrix n n ℂ) :
    ((E₁ * D₁) ⊗ₖ projZero + (D₁ * E₁) ⊗ₖ projOne) * (ρ ⊗ₖ projPlus) *
        ((E₁ * D₁) ⊗ₖ projZero + (D₁ * E₁) ⊗ₖ projOne)ᴴ =
      ((E₁ * D₁) * ρ * (E₁ * D₁)ᴴ) ⊗ₖ projMinus := by
  rw [switchKrausOp_of_anticommute h, Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    pauliMatrix_three_mul_projPlus_mul_conjTranspose]

/-- For two commuting Kraus operators $D_1 E_1 = E_1 D_1$, the quantum-switch Kraus operator
simplifies to $E_1 D_1 \otimes I_2$. -/
theorem switchKrausOp_of_commute [Fintype n] {D₁ E₁ : Matrix n n ℂ}
    (h : D₁ * E₁ = E₁ * D₁) :
    (E₁ * D₁) ⊗ₖ projZero + (D₁ * E₁) ⊗ₖ projOne =
      (E₁ * D₁) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [h, ← kronecker_add_right, projZero_add_projOne]

/-- If $D_1$ and $E_1$ commute ($D_1 E_1 = E_1 D_1$) and the control qubit is initialized in
$\omega = |+\rangle\langle +|$, the quantum-switch Kraus operator leaves the control qubit in
$|+\rangle\langle +|$. -/
theorem switchKrausOp_conj_projPlus_of_commute [Fintype n] {D₁ E₁ : Matrix n n ℂ}
    (h : D₁ * E₁ = E₁ * D₁) (ρ : Matrix n n ℂ) :
    ((E₁ * D₁) ⊗ₖ projZero + (D₁ * E₁) ⊗ₖ projOne) * (ρ ⊗ₖ projPlus) *
        ((E₁ * D₁) ⊗ₖ projZero + (D₁ * E₁) ⊗ₖ projOne)ᴴ =
      ((E₁ * D₁) * ρ * (E₁ * D₁)ᴴ) ⊗ₖ projPlus := by
  rw [switchKrausOp_of_commute h, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

end ControlQubitAndSwitch

section PauliSwitchCollapse

/-- Boolean indicator testing whether two single-qubit Pauli matrices $\sigma_i$ and $\sigma_j$
commute ($i = 0 \lor j = 0 \lor i = j$). -/
def pauliCommutes (i j : Fin 4) : Bool :=
  decide (i = 0 ∨ j = 0 ∨ i = j)

/-- Definitional unfolding of `pauliCommutes`. -/
lemma pauliCommutes_def (i j : Fin 4) :
    pauliCommutes i j = decide (i = 0 ∨ j = 0 ∨ i = j) := by rfl

/-- Characterization of `pauliCommutes i j = true`. -/
@[simp, grind =] theorem pauliCommutes_eq_true_iff {i j : Fin 4} :
    pauliCommutes i j = true ↔ i = 0 ∨ j = 0 ∨ i = j := by
  rw [pauliCommutes_def, decide_eq_true_iff]

/-- Whenever `pauliCommutes i j = true`, $\sigma_i$ and $\sigma_j$ commute
($\sigma_i \sigma_j = \sigma_j \sigma_i$). -/
theorem pauliMatrix_mul_comm_of_pauliCommutes {i j : Fin 4} (h : pauliCommutes i j = true) :
    pauliMatrix i * pauliMatrix j = pauliMatrix j * pauliMatrix i := by
  rw [pauliCommutes_eq_true_iff] at h
  rcases h with rfl | rfl | rfl <;> simp

private lemma fin4_cases {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (i : Fin 4) : P i := by
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

/-- Whenever `pauliCommutes i j = false`, $\sigma_i$ and $\sigma_j$ anticommute
($\sigma_i \sigma_j = -\sigma_j \sigma_i$). -/
theorem pauliMatrix_mul_anticomm_of_not_pauliCommutes {i j : Fin 4}
    (h : pauliCommutes i j = false) :
    pauliMatrix i * pauliMatrix j = -(pauliMatrix j * pauliMatrix i) := by
  induction i using fin4_cases <;> induction j using fin4_cases
  all_goals
    try (exfalso; revert h; decide)
  · rw [pauliMatrix_two_mul_one_eq_neg, neg_neg]
  · exact pauliMatrix_one_mul_three_eq_neg
  · exact pauliMatrix_two_mul_one_eq_neg
  · rw [pauliMatrix_three_mul_two_eq_neg, neg_neg]
  · rw [pauliMatrix_one_mul_three_eq_neg, neg_neg]
  · exact pauliMatrix_three_mul_two_eq_neg

/-- Action of a single quantum-switch Pauli Kraus operator $W_{i, j}$ on $\rho \otimes
|+\rangle\langle +|$: commuting pairs project onto $|+\rangle\langle +|$ and anticommuting pairs
flip the control qubit to $|-\rangle\langle -|$. -/
theorem switchKrausOp_pauliMatrix_conj_projPlus {p q : Fin 4 → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j) (i j : Fin 4) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    switchKrausOp (randomUnitaryKraus p pauliMatrix) (randomUnitaryKraus q pauliMatrix) (i, j) *
        (ρ ⊗ₖ projPlus) *
        (switchKrausOp (randomUnitaryKraus p pauliMatrix)
          (randomUnitaryKraus q pauliMatrix) (i, j))ᴴ =
      ((p i * q j : ℝ) : ℂ) •
        ((pauliMatrix (pauliMulIndex i j) * ρ * pauliMatrix (pauliMulIndex i j)) ⊗ₖ
          if pauliCommutes i j then projPlus else projMinus) := by
  rw [switchKrausOp_apply]
  have hscale1 : randomUnitaryKraus p pauliMatrix i * randomUnitaryKraus q pauliMatrix j =
      ((Real.sqrt (p i) * Real.sqrt (q j) : ℝ) : ℂ) • (pauliMatrix i * pauliMatrix j) := by
    simp only [randomUnitaryKraus_apply, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      ← Complex.ofReal_mul, mul_comm (Real.sqrt (q j))]
  have hscale2 : randomUnitaryKraus q pauliMatrix j * randomUnitaryKraus p pauliMatrix i =
      ((Real.sqrt (p i) * Real.sqrt (q j) : ℝ) : ℂ) • (pauliMatrix j * pauliMatrix i) := by
    simp only [randomUnitaryKraus_apply, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      ← Complex.ofReal_mul]
  have hsq : star ((Real.sqrt (p i) * Real.sqrt (q j) : ℝ) : ℂ) *
      ((Real.sqrt (p i) * Real.sqrt (q j) : ℝ) : ℂ) = ((p i * q j : ℝ) : ℂ) := by
    rw [RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
    congr 1
    calc (Real.sqrt (p i) * Real.sqrt (q j)) * (Real.sqrt (p i) * Real.sqrt (q j))
      _ = (Real.sqrt (p i) * Real.sqrt (p i)) * (Real.sqrt (q j) * Real.sqrt (q j)) := by ring
      _ = p i * q j := by rw [Real.mul_self_sqrt (hp i), Real.mul_self_sqrt (hq j)]
  cases hcomm : pauliCommutes i j
  · have hanti : randomUnitaryKraus p pauliMatrix i * randomUnitaryKraus q pauliMatrix j =
        -(randomUnitaryKraus q pauliMatrix j * randomUnitaryKraus p pauliMatrix i) := by
      rw [hscale1, hscale2, pauliMatrix_mul_anticomm_of_not_pauliCommutes hcomm, smul_neg]
    rw [switchKrausOp_conj_projPlus_of_anticommute hanti, hscale2,
      Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, smul_smul,
      hsq, pauliMatrix_mul_pauliMatrix_conj, Matrix.smul_kronecker]
    rfl
  · have hcm : randomUnitaryKraus p pauliMatrix i * randomUnitaryKraus q pauliMatrix j =
        randomUnitaryKraus q pauliMatrix j * randomUnitaryKraus p pauliMatrix i := by
      rw [hscale1, hscale2, pauliMatrix_mul_comm_of_pauliCommutes hcomm]
    rw [switchKrausOp_conj_projPlus_of_commute hcm, hscale2,
      Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, smul_smul,
      hsq, pauliMatrix_mul_pauliMatrix_conj, Matrix.smul_kronecker]
    rfl

/-- Unnormalized $|+\rangle$-branch operator
$\widetilde{\mathcal{S}}_{|+\rangle}(\mathcal{D}, \mathcal{E})(\rho) =
A_0 \rho + A_1^+ X\rho X + A_2^+ Y\rho Y + A_3^+ Z\rho Z$. -/
def pauliSwitchUnnormPlus (p q : Fin 4 → ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  pauliChannel (switchPauliPlusCoeff p q) ρ

/-- Definitional unfolding of `pauliSwitchUnnormPlus`. -/
lemma pauliSwitchUnnormPlus_def (p q : Fin 4 → ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    pauliSwitchUnnormPlus p q ρ = pauliChannel (switchPauliPlusCoeff p q) ρ := by rfl

/-- Unnormalized $|-\rangle$-branch operator
$\widetilde{\mathcal{S}}_{|-\rangle}(\mathcal{D}, \mathcal{E})(\rho) =
A_1^- X\rho X + A_2^- Y\rho Y + A_3^- Z\rho Z$. -/
def pauliSwitchUnnormMinus (p q : Fin 4 → ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  pauliChannel (switchPauliMinusCoeff p q) ρ

/-- Definitional unfolding of `pauliSwitchUnnormMinus`. -/
lemma pauliSwitchUnnormMinus_def (p q : Fin 4 → ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    pauliSwitchUnnormMinus p q ρ = pauliChannel (switchPauliMinusCoeff p q) ρ := by rfl

/-- Explicit three-term expansion of `pauliSwitchUnnormMinus p q ρ` (since $A_0^- = 0$). -/
theorem pauliSwitchUnnormMinus_eq_three_sum (p q : Fin 4 → ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    pauliSwitchUnnormMinus p q ρ =
      (switchPauliMinusCoeff p q 1 : ℂ) • (pauliMatrix 1 * ρ * pauliMatrix 1) +
        (switchPauliMinusCoeff p q 2 : ℂ) • (pauliMatrix 2 * ρ * pauliMatrix 2) +
        (switchPauliMinusCoeff p q 3 : ℂ) • (pauliMatrix 3 * ρ * pauliMatrix 3) := by
  rw [pauliSwitchUnnormMinus_def, pauliChannel_eq_four_sum, switchPauliMinusCoeff_zero,
    Complex.ofReal_zero, zero_smul, zero_add]

/-- Resultant quantum-trajectory channel decomposition for two general quantum Pauli channels with
control qubit $\omega = |+\rangle\langle +|$. -/
theorem switchChannel_pauliMatrix_projPlus {p q : Fin 4 → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    switchChannel (randomUnitaryKraus p pauliMatrix) (randomUnitaryKraus q pauliMatrix)
        projPlus ρ =
      pauliSwitchUnnormPlus p q ρ ⊗ₖ projPlus + pauliSwitchUnnormMinus p q ρ ⊗ₖ projMinus := by
  rw [switchChannel_def, krausApply_def, Fintype.sum_prod_type]
  simp_rw [switchKrausOp_pauliMatrix_conj_projPlus hp hq]
  simp only [Fin.sum_univ_four, pauliSwitchUnnormPlus_def, pauliSwitchUnnormMinus_def,
    pauliChannel_def, Matrix.add_kronecker, Matrix.smul_kronecker,
    pauliMulIndex_zero_left, pauliMulIndex_zero_right, pauliMulIndex_self,
    pauliMulIndex_one_two, pauliMulIndex_one_three, pauliMulIndex_two_one,
    pauliMulIndex_two_three, pauliMulIndex_three_one, pauliMulIndex_three_two,
    switchPauliPlusCoeff_zero, switchPauliPlusCoeff_one, switchPauliPlusCoeff_two,
    switchPauliPlusCoeff_three, switchPauliMinusCoeff_zero, switchPauliMinusCoeff_one,
    switchPauliMinusCoeff_two, switchPauliMinusCoeff_three]
  dsimp [pauliCommutes]
  module

/-- Trace of the unnormalized $|+\rangle$-branch state equals $\alpha\,\mathrm{tr}(\rho)$ where
$\alpha = p_{|+\rangle} = \text{switchAlpha}\,p\,q$. -/
theorem trace_pauliSwitchUnnormPlus (p q : Fin 4 → ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    (pauliSwitchUnnormPlus p q ρ).trace = (switchAlpha p q : ℂ) * ρ.trace := by
  rw [pauliSwitchUnnormPlus_def, pauliChannel_def, Matrix.trace_sum, switchAlpha_eq_sum,
    Complex.ofReal_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.trace_smul, Matrix.trace_mul_cycle (pauliMatrix i) ρ (pauliMatrix i),
    pauliMatrix_mul_self, Matrix.one_mul, smul_eq_mul]

/-- Trace of the unnormalized $|-\rangle$-branch state equals
$(A_1^- + A_2^- + A_3^-)\,\mathrm{tr}(\rho)$. -/
theorem trace_pauliSwitchUnnormMinus (p q : Fin 4 → ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    (pauliSwitchUnnormMinus p q ρ).trace =
      ((switchPauliMinusCoeff p q 1 + switchPauliMinusCoeff p q 2 +
        switchPauliMinusCoeff p q 3 : ℝ) : ℂ) * ρ.trace := by
  rw [pauliSwitchUnnormMinus_def, pauliChannel_def, Matrix.trace_sum]
  have htr : ∀ i : Fin 4,
      ((switchPauliMinusCoeff p q i : ℂ) • (pauliMatrix i * ρ * pauliMatrix i)).trace =
        (switchPauliMinusCoeff p q i : ℂ) * ρ.trace := fun i ↦ by
    rw [Matrix.trace_smul, Matrix.trace_mul_cycle (pauliMatrix i) ρ (pauliMatrix i),
      pauliMatrix_mul_self, Matrix.one_mul, smul_eq_mul]
  simp_rw [htr, ← Finset.sum_mul, Fin.sum_univ_four, switchPauliMinusCoeff_zero,
    Complex.ofReal_zero, zero_add]
  push_cast; ring

/-- Under `IsPauliProb p` and `IsPauliProb q`, the trace of `pauliSwitchUnnormMinus p q ρ` equals
$(1 - \alpha)\,\mathrm{tr}(\rho)$ where $1 - \alpha = p_{|-\rangle}$. -/
theorem IsPauliProb.trace_pauliSwitchUnnormMinus {p q : Fin 4 → ℝ}
    (hp : IsPauliProb p) (hq : IsPauliProb q) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    (pauliSwitchUnnormMinus p q ρ).trace = ((1 - switchAlpha p q : ℝ) : ℂ) * ρ.trace := by
  rw [Papers.arxiv_2110_08078.trace_pauliSwitchUnnormMinus, ← hp.one_sub_switchAlpha hq]

/-- Normalized conditional Pauli probability distribution $A_i^+ / \alpha$ of the collapsed channel
$\mathcal{S}_{|+\rangle}(\mathcal{D}, \mathcal{E})$ upon measuring $|+\rangle\langle +|$ on the
control qubit. -/
def switchCollapsedPlusProb (p q : Fin 4 → ℝ) (i : Fin 4) : ℝ :=
  switchPauliPlusCoeff p q i / switchAlpha p q

/-- Definitional unfolding of `switchCollapsedPlusProb`. -/
lemma switchCollapsedPlusProb_def (p q : Fin 4 → ℝ) :
    switchCollapsedPlusProb p q = fun i ↦ switchPauliPlusCoeff p q i / switchAlpha p q := by rfl

/-- Pointwise evaluation of `switchCollapsedPlusProb p q i`. -/
@[simp, grind =] theorem switchCollapsedPlusProb_apply (p q : Fin 4 → ℝ) (i : Fin 4) :
    switchCollapsedPlusProb p q i = switchPauliPlusCoeff p q i / switchAlpha p q := by rfl

/-- When $0 < \alpha = \text{switchAlpha}\,p\,q$, `switchCollapsedPlusProb p q` satisfies
`IsPauliProb`. -/
theorem IsPauliProb.switchCollapsedPlusProb {p q : Fin 4 → ℝ}
    (hp : IsPauliProb p) (hq : IsPauliProb q) (hα : 0 < switchAlpha p q) :
    IsPauliProb (Papers.arxiv_2110_08078.switchCollapsedPlusProb p q) := by
  rw [isPauliProb_iff]
  refine ⟨fun i ↦ div_nonneg (hp.switchPauliPlusCoeff_nonneg hq i) hα.le, ?_⟩
  simp_rw [switchCollapsedPlusProb_apply, ← Finset.sum_div, ← switchAlpha_eq_sum]
  exact div_self hα.ne'

/-- Normalized conditional Pauli probability distribution $A_i^- / (1 - \alpha)$ of the collapsed
channel $\mathcal{S}_{|-\rangle}(\mathcal{D}, \mathcal{E})$ upon measuring $|-\rangle\langle -|$
on the control qubit. -/
def switchCollapsedMinusProb (p q : Fin 4 → ℝ) (i : Fin 4) : ℝ :=
  switchPauliMinusCoeff p q i / (1 - switchAlpha p q)

/-- Definitional unfolding of `switchCollapsedMinusProb`. -/
lemma switchCollapsedMinusProb_def (p q : Fin 4 → ℝ) :
    switchCollapsedMinusProb p q = fun i ↦
      switchPauliMinusCoeff p q i / (1 - switchAlpha p q) := by rfl

/-- Pointwise evaluation of `switchCollapsedMinusProb p q i`. -/
@[simp, grind =] theorem switchCollapsedMinusProb_apply (p q : Fin 4 → ℝ) (i : Fin 4) :
    switchCollapsedMinusProb p q i = switchPauliMinusCoeff p q i / (1 - switchAlpha p q) := by rfl

/-- When $\alpha = \text{switchAlpha}\,p\,q < 1$, `switchCollapsedMinusProb p q` satisfies
`IsPauliProb`. -/
theorem IsPauliProb.switchCollapsedMinusProb {p q : Fin 4 → ℝ}
    (hp : IsPauliProb p) (hq : IsPauliProb q) (hα : switchAlpha p q < 1) :
    IsPauliProb (Papers.arxiv_2110_08078.switchCollapsedMinusProb p q) := by
  have h1α : 0 < 1 - switchAlpha p q := sub_pos.mpr hα
  rw [isPauliProb_iff]
  refine ⟨fun i ↦ div_nonneg (hp.switchPauliMinusCoeff_nonneg hq i) h1α.le, ?_⟩
  simp_rw [switchCollapsedMinusProb_apply, ← Finset.sum_div, Fin.sum_univ_four,
    switchPauliMinusCoeff_zero, zero_add, ← hp.one_sub_switchAlpha hq]
  exact div_self h1α.ne'

/-- Normalized collapsed quantum channel $\mathcal{S}_{|+\rangle}(\mathcal{D}, \mathcal{E})(\rho)
= \frac{1}{p_{|+\rangle}} \widetilde{\mathcal{S}}_{|+\rangle}(\mathcal{D}, \mathcal{E})(\rho)$
conditioned on measuring the control qubit in $|+\rangle\langle +|$. -/
def pauliSwitchCollapsedPlus (p q : Fin 4 → ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  ((switchAlpha p q)⁻¹ : ℂ) • pauliSwitchUnnormPlus p q ρ

/-- Definitional unfolding of `pauliSwitchCollapsedPlus`. -/
lemma pauliSwitchCollapsedPlus_def (p q : Fin 4 → ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    pauliSwitchCollapsedPlus p q ρ =
      ((switchAlpha p q)⁻¹ : ℂ) • pauliSwitchUnnormPlus p q ρ := by rfl

/-- `pauliSwitchCollapsedPlus p q` equals `pauliChannel (switchCollapsedPlusProb p q)`. -/
theorem pauliSwitchCollapsedPlus_eq_pauliChannel (p q : Fin 4 → ℝ)
    (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    pauliSwitchCollapsedPlus p q ρ = pauliChannel (switchCollapsedPlusProb p q) ρ := by
  rw [pauliSwitchCollapsedPlus_def, pauliSwitchUnnormPlus_def, pauliChannel_def, pauliChannel_def,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_smul, switchCollapsedPlusProb_apply, div_eq_inv_mul, Complex.ofReal_mul,
    Complex.ofReal_inv]

/-- When $0 < \alpha = \text{switchAlpha}\,p\,q$, `pauliSwitchCollapsedPlus p q` preserves density
matrices. -/
theorem IsPauliProb.isDensityMatrix_pauliSwitchCollapsedPlus {p q : Fin 4 → ℝ}
    (hp : IsPauliProb p) (hq : IsPauliProb q) (hα : 0 < switchAlpha p q)
    {ρ : Matrix (Fin 2) (Fin 2) ℂ} (hρ : ρ.IsDensityMatrix) :
    (pauliSwitchCollapsedPlus p q ρ).IsDensityMatrix := by
  rw [pauliSwitchCollapsedPlus_eq_pauliChannel]
  exact (hp.switchCollapsedPlusProb hq hα).isDensityMatrix_pauliChannel hρ

/-- Normalized collapsed quantum channel
$\mathcal{S}_{|-\rangle}(\mathcal{D}, \mathcal{E})(\rho) =
\frac{1}{p_{|-\rangle}} \widetilde{\mathcal{S}}_{|-\rangle}(\mathcal{D}, \mathcal{E})(\rho)$
conditioned on measuring the control qubit in $|-\rangle\langle -|$. -/
def pauliSwitchCollapsedMinus (p q : Fin 4 → ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 - switchAlpha p q)⁻¹ : ℂ) • pauliSwitchUnnormMinus p q ρ

/-- Definitional unfolding of `pauliSwitchCollapsedMinus`. -/
lemma pauliSwitchCollapsedMinus_def (p q : Fin 4 → ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    pauliSwitchCollapsedMinus p q ρ =
      ((1 - switchAlpha p q)⁻¹ : ℂ) • pauliSwitchUnnormMinus p q ρ := by rfl

/-- `pauliSwitchCollapsedMinus p q` equals `pauliChannel (switchCollapsedMinusProb p q)`. -/
theorem pauliSwitchCollapsedMinus_eq_pauliChannel (p q : Fin 4 → ℝ)
    (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    pauliSwitchCollapsedMinus p q ρ = pauliChannel (switchCollapsedMinusProb p q) ρ := by
  rw [pauliSwitchCollapsedMinus_def, pauliSwitchUnnormMinus_def, pauliChannel_def, pauliChannel_def,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_smul, switchCollapsedMinusProb_apply, div_eq_inv_mul, Complex.ofReal_mul,
    Complex.ofReal_inv, Complex.ofReal_sub, Complex.ofReal_one]

/-- When $\alpha = \text{switchAlpha}\,p\,q < 1$, `pauliSwitchCollapsedMinus p q` preserves
density matrices. -/
theorem IsPauliProb.isDensityMatrix_pauliSwitchCollapsedMinus {p q : Fin 4 → ℝ}
    (hp : IsPauliProb p) (hq : IsPauliProb q) (hα : switchAlpha p q < 1)
    {ρ : Matrix (Fin 2) (Fin 2) ℂ} (hρ : ρ.IsDensityMatrix) :
    (pauliSwitchCollapsedMinus p q ρ).IsDensityMatrix := by
  rw [pauliSwitchCollapsedMinus_eq_pauliChannel]
  exact (hp.switchCollapsedMinusProb hq hα).isDensityMatrix_pauliChannel hρ

end PauliSwitchCollapse

end Papers.arxiv_2110_08078
end
