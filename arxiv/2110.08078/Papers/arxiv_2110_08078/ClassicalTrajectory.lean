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

public import Papers.arxiv_2110_08078.TrajectoryDefs

import TauCeti.Analysis.SpecialFunctions.Log.MulLog

/-!
# Classical Trajectory Composition, Proposition 1, and Bottleneck Upper Bound

This module formalizes classical trajectories of two quantum channels (Section IV.A), Appendix A,
Proposition 1, and the bottleneck upper bound $C_{\mathrm{E, C}}(p, q) \le C_{\mathrm{E, B}}(p,
q)$ of `arXiv:2110.08078v2` under standard Lean axioms:

1. **Classical trajectory of Kraus channels**: serial Kraus operators $W_{i, j} = E_j D_i$
   (`serialKrausOp`), resultant channel $\mathcal{S}(\mathcal{D}, \mathcal{E})$ (`serialChannel`),
   equivalence with sequential composition (`serialChannel_eq_krausApply_comp`), Kraus completeness
   (`IsKrausComplete.serialKrausOp`), and CPTP preservation.
2. **Pauli channel composition and Appendix A**: Klein four-group Pauli index algebra
   (`pauliMulIndex`), Pauli conjugation reduction (`pauliMatrix_mul_pauliMatrix_conj`,
   `pauliMatrix_conj_conj`), serial Pauli composition (`pauliChannel_comp`,
   `serialChannel_pauliMatrix`), and superdense coding transition probabilities
   (`pauliSuperdenseTransition_serialPauliCoeff`,
   `pauliSuperdenseTransition_serialPauliCoeff_zero`).
3. **Proposition 1 and bottleneck bound**: Shannon capacity of superdense coding over a classical
   trajectory (`infoCapacity_pauliSerialSuperdenseDiscreteChannel`) and the data-processing
   bottleneck inequality `pauliSerialEAClassicalCapacity_le_pauliBottleneckEACapacity`.

## Main declarations

- `Papers.arxiv_2110_08078.serialKrausOp`,
  `Papers.arxiv_2110_08078.serialChannel`,
  `Papers.arxiv_2110_08078.serialChannel_eq_krausApply_comp`,
  `Papers.arxiv_2110_08078.IsKrausComplete.serialKrausOp`.
- `Papers.arxiv_2110_08078.pauliMulIndex`,
  `Papers.arxiv_2110_08078.pauliMatrix_mul_pauliMatrix_conj`,
  `Papers.arxiv_2110_08078.pauliChannel_comp`,
  `Papers.arxiv_2110_08078.serialChannel_pauliMatrix`.
- `Papers.arxiv_2110_08078.infoCapacity_pauliSerialSuperdenseDiscreteChannel`,
  `Papers.arxiv_2110_08078.pauliSerialEAClassicalCapacity_le_pauliBottleneckEACapacity`.

## Source correspondence

In `main.tex` (lines 295–382 and 765–789):
- Section IV.A (``, Eqs. 20–23, Definition 4, Fig. 1):
  `serialKrausOp`, `serialChannel`, `serialChannel_eq_krausApply_comp`,
  `IsKrausComplete.serialKrausOp`.
- Proposition 1 (``, Eq. 30) and Appendix A (``,
  Eqs. 55–56): `pauliChannel_comp`, `serialChannel_pauliMatrix`,
  `pauliSuperdenseTransition_serialPauliCoeff_zero`,
  `infoCapacity_pauliSerialSuperdenseDiscreteChannel`.
- Bottleneck upper bound (``): `pauliSerialEAClassicalCapacity_le_left`,
  `pauliSerialEAClassicalCapacity_le_right`,
  `pauliSerialEAClassicalCapacity_le_pauliBottleneckEACapacity`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ComplexOrder Matrix

namespace Papers.arxiv_2110_08078

section ClassicalTrajectory
variable {ι₁ ι₂ n : Type*}

/-- Serial Kraus operators $W_{i, j} = E_j D_i$ of two quantum channels $\mathcal{D}$ and
$\mathcal{E}$ traversed in the definite causal order $\mathcal{D} \to \mathcal{E}$. -/
def serialKrausOp [Fintype n] (D : ι₁ → Matrix n n ℂ) (E : ι₂ → Matrix n n ℂ)
    (ij : ι₁ × ι₂) : Matrix n n ℂ :=
  E ij.2 * D ij.1

/-- Definitional unfolding of `serialKrausOp`. -/
lemma serialKrausOp_def [Fintype n] (D : ι₁ → Matrix n n ℂ) (E : ι₂ → Matrix n n ℂ) :
    serialKrausOp D E = fun ij ↦ E ij.2 * D ij.1 := by rfl

/-- Pointwise evaluation of `serialKrausOp D E (i, j)`. -/
@[simp, grind =] theorem serialKrausOp_apply [Fintype n] (D : ι₁ → Matrix n n ℂ)
    (E : ι₂ → Matrix n n ℂ) (i : ι₁) (j : ι₂) :
    serialKrausOp D E (i, j) = E j * D i := by rfl

/-- Resultant quantum channel $\mathcal{S}(\mathcal{D}, \mathcal{E})(\rho) =
\sum_{i, j} W_{i, j} \rho W_{i, j}^\dagger$ over a classical trajectory with definite causal order
$\mathcal{D} \to \mathcal{E}$. -/
def serialChannel [Fintype ι₁] [Fintype ι₂] [Fintype n] (D : ι₁ → Matrix n n ℂ)
    (E : ι₂ → Matrix n n ℂ) (ρ : Matrix n n ℂ) : Matrix n n ℂ :=
  krausApply (serialKrausOp D E) ρ

/-- Definitional unfolding of `serialChannel`. -/
lemma serialChannel_def [Fintype ι₁] [Fintype ι₂] [Fintype n] (D : ι₁ → Matrix n n ℂ)
    (E : ι₂ → Matrix n n ℂ) (ρ : Matrix n n ℂ) :
    serialChannel D E ρ = krausApply (serialKrausOp D E) ρ := by rfl

/-- The classical-trajectory channel `serialChannel D E ρ` coincides with the sequential
composition `krausApply E (krausApply D ρ)`. -/
@[simp, grind =] theorem serialChannel_eq_krausApply_comp [Fintype ι₁] [Fintype ι₂] [Fintype n]
    (D : ι₁ → Matrix n n ℂ) (E : ι₂ → Matrix n n ℂ) (ρ : Matrix n n ℂ) :
    serialChannel D E ρ = krausApply E (krausApply D ρ) := by
  rw [serialChannel_def, krausApply_def, Fintype.sum_prod_type_right, krausApply_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [krausApply_def, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [serialKrausOp_apply, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- If `D` and `E` satisfy `IsKrausComplete`, then `serialKrausOp D E` satisfies
`IsKrausComplete`. -/
theorem IsKrausComplete.serialKrausOp [Fintype ι₁] [Fintype ι₂] [Fintype n] [DecidableEq n]
    {D : ι₁ → Matrix n n ℂ} {E : ι₂ → Matrix n n ℂ}
    (hD : IsKrausComplete D) (hE : IsKrausComplete E) :
    IsKrausComplete (Papers.arxiv_2110_08078.serialKrausOp D E) := by
  rw [isKrausComplete_iff, Fintype.sum_prod_type]
  have hinner : ∀ i : ι₁, ∑ j : ι₂, (E j * D i)ᴴ * (E j * D i) = (D i)ᴴ * D i := fun i ↦ by
    have hassoc : ∀ j : ι₂, (E j * D i)ᴴ * (E j * D i) = (D i)ᴴ * ((E j)ᴴ * E j) * D i :=
      fun j ↦ by rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
    rw [Finset.sum_congr rfl fun j _ ↦ hassoc j, ← Finset.sum_mul, ← Finset.mul_sum,
      isKrausComplete_iff.mp hE, Matrix.mul_one]
  simp_rw [serialKrausOp_apply, hinner, isKrausComplete_iff.mp hD]

/-- Under `IsKrausComplete D` and `IsKrausComplete E`, `serialChannel D E` is trace-preserving. -/
theorem IsKrausComplete.trace_serialChannel [Fintype ι₁] [Fintype ι₂] [Fintype n] [DecidableEq n]
    {D : ι₁ → Matrix n n ℂ} {E : ι₂ → Matrix n n ℂ}
    (hD : IsKrausComplete D) (hE : IsKrausComplete E) (ρ : Matrix n n ℂ) :
    (serialChannel D E ρ).trace = ρ.trace := by
  rw [serialChannel_def]
  exact (hD.serialKrausOp hE).trace_krausApply ρ

/-- Under `IsKrausComplete D` and `IsKrausComplete E`, `serialChannel D E` preserves density
matrices. -/
theorem IsKrausComplete.isDensityMatrix_serialChannel [Fintype ι₁] [Fintype ι₂] [Fintype n]
    [DecidableEq n] {D : ι₁ → Matrix n n ℂ} {E : ι₂ → Matrix n n ℂ}
    (hD : IsKrausComplete D) (hE : IsKrausComplete E) {ρ : Matrix n n ℂ}
    (hρ : ρ.IsDensityMatrix) : (serialChannel D E ρ).IsDensityMatrix := by
  rw [serialChannel_def]
  exact (hD.serialKrausOp hE).isDensityMatrix_krausApply hρ

/-- Klein four-group multiplication table on Pauli matrix indices `Fin 4` (`0`: $I_2$, `1`: $X$,
`2`: $Y$, `3`: $Z$) such that $\sigma_j \sigma_i$ equals $\sigma_{\text{pauliMulIndex}\,i\,j}$ up
to a fourth-root-of-unity phase factor. -/
def pauliMulIndex : Fin 4 → Fin 4 → Fin 4
  | 0, j => j
  | 1, 0 => 1
  | 1, 1 => 0
  | 1, 2 => 3
  | 1, 3 => 2
  | 2, 0 => 2
  | 2, 1 => 3
  | 2, 2 => 0
  | 2, 3 => 1
  | 3, 0 => 3
  | 3, 1 => 2
  | 3, 2 => 1
  | 3, 3 => 0

/-- Definitional unfolding of `pauliMulIndex`. -/
lemma pauliMulIndex_def : pauliMulIndex = fun
      | 0, j => j
      | 1, 0 => 1
      | 1, 1 => 0
      | 1, 2 => 3
      | 1, 3 => 2
      | 2, 0 => 2
      | 2, 1 => 3
      | 2, 2 => 0
      | 2, 3 => 1
      | 3, 0 => 3
      | 3, 1 => 2
      | 3, 2 => 1
      | 3, 3 => 0 := by rfl

/-- Symmetry of `pauliMulIndex`: `pauliMulIndex i j = pauliMulIndex j i`. -/
theorem pauliMulIndex_comm (i j : Fin 4) : pauliMulIndex i j = pauliMulIndex j i := by
  revert i j; decide

/-- Left identity of `pauliMulIndex`: `pauliMulIndex 0 j = j`. -/
@[simp, grind =] theorem pauliMulIndex_zero_left (j : Fin 4) : pauliMulIndex 0 j = j := by
  revert j; decide

/-- Right identity of `pauliMulIndex`: `pauliMulIndex i 0 = i`. -/
@[simp, grind =] theorem pauliMulIndex_zero_right (i : Fin 4) : pauliMulIndex i 0 = i := by
  revert i; decide

/-- Self-inverse property of `pauliMulIndex`: `pauliMulIndex i i = 0`. -/
@[simp, grind =] theorem pauliMulIndex_self (i : Fin 4) : pauliMulIndex i i = 0 := by
  revert i; decide

/-- Involution property `pauliMulIndex (pauliMulIndex i j) j = i`. -/
@[simp, grind =] theorem pauliMulIndex_cancel_right (i j : Fin 4) :
    pauliMulIndex (pauliMulIndex i j) j = i := by
  revert i j; decide

/-- `pauliMulIndex 1 2 = 3`. -/
@[simp, grind =] theorem pauliMulIndex_one_two : pauliMulIndex 1 2 = 3 := by rfl
/-- `pauliMulIndex 1 3 = 2`. -/
@[simp, grind =] theorem pauliMulIndex_one_three : pauliMulIndex 1 3 = 2 := by rfl
/-- `pauliMulIndex 2 1 = 3`. -/
@[simp, grind =] theorem pauliMulIndex_two_one : pauliMulIndex 2 1 = 3 := by rfl
/-- `pauliMulIndex 2 3 = 1`. -/
@[simp, grind =] theorem pauliMulIndex_two_three : pauliMulIndex 2 3 = 1 := by rfl
/-- `pauliMulIndex 3 1 = 2`. -/
@[simp, grind =] theorem pauliMulIndex_three_one : pauliMulIndex 3 1 = 2 := by rfl
/-- `pauliMulIndex 3 2 = 1`. -/
@[simp, grind =] theorem pauliMulIndex_three_two : pauliMulIndex 3 2 = 1 := by rfl

private lemma smul_I_mul_conjTranspose (A ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    (Complex.I • A) * ρ * (Complex.I • A)ᴴ = A * ρ * Aᴴ := by
  rw [Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, smul_smul]
  simp

private lemma neg_smul_I_mul_conjTranspose (A ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    (-(Complex.I • A)) * ρ * (-(Complex.I • A))ᴴ = A * ρ * Aᴴ := by
  simp only [Matrix.conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
    smul_I_mul_conjTranspose]

private lemma fin4_cases {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (i : Fin 4) : P i := by
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

/-- Conjugating a single-qubit matrix $\rho$ by the product $\sigma_j \sigma_i$ agrees with
conjugating $\rho$ by $\sigma_{\text{pauliMulIndex}\,i\,j}$. -/
theorem pauliMatrix_mul_pauliMatrix_conj (i j : Fin 4)
    (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    (pauliMatrix j * pauliMatrix i) * ρ * (pauliMatrix j * pauliMatrix i)ᴴ =
      pauliMatrix (pauliMulIndex i j) * ρ * pauliMatrix (pauliMulIndex i j) := by
  induction i using fin4_cases <;> induction j using fin4_cases
  all_goals
    try simp only [pauliMulIndex_zero_left, pauliMulIndex_zero_right, pauliMulIndex_self,
      pauliMatrix_zero, conjTranspose_pauliMatrix, Matrix.one_mul, Matrix.mul_one,
      pauliMatrix_mul_self, Matrix.conjTranspose_one]
  · rw [pauliMatrix_two_mul_one, pauliMulIndex_one_two, neg_smul_I_mul_conjTranspose,
      conjTranspose_pauliMatrix]
  · rw [pauliMatrix_three_mul_one, pauliMulIndex_one_three, smul_I_mul_conjTranspose,
      conjTranspose_pauliMatrix]
  · rw [pauliMatrix_one_mul_two, pauliMulIndex_two_one, smul_I_mul_conjTranspose,
      conjTranspose_pauliMatrix]
  · rw [pauliMatrix_three_mul_two, pauliMulIndex_two_three, neg_smul_I_mul_conjTranspose,
      conjTranspose_pauliMatrix]
  · rw [pauliMatrix_one_mul_three, pauliMulIndex_three_one, neg_smul_I_mul_conjTranspose,
      conjTranspose_pauliMatrix]
  · rw [pauliMatrix_two_mul_three, pauliMulIndex_three_two, smul_I_mul_conjTranspose,
      conjTranspose_pauliMatrix]

/-- Sequential Pauli conjugation $\sigma_j (\sigma_i \rho \sigma_i) \sigma_j$ simplifies to
$\sigma_{\text{pauliMulIndex}\,i\,j} \rho \sigma_{\text{pauliMulIndex}\,i\,j}$. -/
@[simp, grind =] theorem pauliMatrix_conj_conj (i j : Fin 4) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    pauliMatrix j * (pauliMatrix i * ρ * pauliMatrix i) * pauliMatrix j =
      pauliMatrix (pauliMulIndex i j) * ρ * pauliMatrix (pauliMulIndex i j) := by
  have h : pauliMatrix j * (pauliMatrix i * ρ * pauliMatrix i) * pauliMatrix j =
      (pauliMatrix j * pauliMatrix i) * ρ * (pauliMatrix j * pauliMatrix i)ᴴ := by
    rw [Matrix.conjTranspose_mul, conjTranspose_pauliMatrix, conjTranspose_pauliMatrix]
    simp only [Matrix.mul_assoc]
  rw [h, pauliMatrix_mul_pauliMatrix_conj]

/-- Sequential application of two quantum Pauli channels with parameter vectors $p$ and $q$ yields
the Pauli channel with parameter vector `serialPauliCoeff p q`. -/
@[simp, grind =] theorem pauliChannel_comp (p q : Fin 4 → ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    pauliChannel q (pauliChannel p ρ) = pauliChannel (serialPauliCoeff p q) ρ := by
  simp only [pauliChannel_def, Fin.sum_univ_four, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_smul, pauliMatrix_conj_conj,
    pauliMulIndex_zero_left, pauliMulIndex_zero_right, pauliMulIndex_self,
    pauliMulIndex_one_two, pauliMulIndex_one_three, pauliMulIndex_two_one,
    pauliMulIndex_two_three, pauliMulIndex_three_one, pauliMulIndex_three_two,
    serialPauliCoeff_zero, serialPauliCoeff_one, serialPauliCoeff_two, serialPauliCoeff_three]
  push_cast
  module

/-- Over a classical trajectory with definite causal order $\mathcal{D} \to \mathcal{E}$, the
resultant channel of two quantum Pauli channels with nonnegative distributions $p$ and $q$ equals
`pauliChannel (serialPauliCoeff p q)`. -/
theorem serialChannel_pauliMatrix {p q : Fin 4 → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j)
    (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    serialChannel (randomUnitaryKraus p pauliMatrix) (randomUnitaryKraus q pauliMatrix) ρ =
      pauliChannel (serialPauliCoeff p q) ρ := by
  rw [serialChannel_eq_krausApply_comp, ← pauliChannel_eq_krausApply hp,
    ← pauliChannel_eq_krausApply hq, pauliChannel_comp]

/-- Reversed definite causal order $\mathcal{E} \to \mathcal{D}$ yields the same resultant Pauli
channel for two quantum Pauli channels. -/
theorem serialChannel_pauliMatrix_comm {p q : Fin 4 → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hq : ∀ j, 0 ≤ q j) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    serialChannel (randomUnitaryKraus q pauliMatrix) (randomUnitaryKraus p pauliMatrix) ρ =
      serialChannel (randomUnitaryKraus p pauliMatrix) (randomUnitaryKraus q pauliMatrix) ρ := by
  rw [serialChannel_pauliMatrix hq hp, serialChannel_pauliMatrix hp hq, serialPauliCoeff_comm]

/-- Action of the extended classical-trajectory Pauli channel on the EPR state `bellDensity 0`. -/
theorem extendedPauliChannel_serialPauliCoeff_bellDensity_zero (p q : Fin 4 → ℝ) :
    extendedPauliChannel (serialPauliCoeff p q) (bellDensity 0) =
      (serialPauliCoeff p q 0 : ℂ) • bellDensity 0 +
        (serialPauliCoeff p q 1 : ℂ) • bellDensity 1 +
        (serialPauliCoeff p q 3 : ℂ) • bellDensity 2 +
        (serialPauliCoeff p q 2 : ℂ) • bellDensity 3 :=
  extendedPauliChannel_bellDensity_zero (serialPauliCoeff p q)

/-- Quaternary superdense coding transition probability $P(y \mid x)$ over the classical
trajectory of two Pauli channels with distributions $p$ and $q$. -/
theorem pauliSuperdenseTransition_serialPauliCoeff (p q : Fin 4 → ℝ) (x y : Fin 4) :
    pauliSuperdenseTransition (serialPauliCoeff p q) x y =
      serialPauliCoeff p q (bellPauliSource x y) :=
  pauliSuperdenseTransition_apply (serialPauliCoeff p q) x y

/-- Relative to any input Bell state $x \in \mathrm{Fin}\,4$, the transition probability to the
$i$-th Pauli-shifted Bell state $y_i = \text{bellPauliIndex}\,i\,x$ over a classical trajectory
equals $A_i = \text{serialPauliCoeff}\,p\,q\,i$. -/
theorem pauliSuperdenseTransition_serialPauliCoeff_bellPauliIndex
    (p q : Fin 4 → ℝ) (x i : Fin 4) :
    pauliSuperdenseTransition (serialPauliCoeff p q) x (bellPauliIndex i x) =
      serialPauliCoeff p q i := by
  rw [← bellPauliEquiv_apply x i]
  exact pauliSuperdenseTransition_bellPauliEquiv (serialPauliCoeff p q) x i

/-- Explicit four-case evaluation of the classical-trajectory superdense transition probabilities
from the EPR input state $x = 0$. -/
theorem pauliSuperdenseTransition_serialPauliCoeff_zero (p q : Fin 4 → ℝ) :
    pauliSuperdenseTransition (serialPauliCoeff p q) 0 0 =
        p 0 * q 0 + p 1 * q 1 + p 2 * q 2 + p 3 * q 3 ∧
      pauliSuperdenseTransition (serialPauliCoeff p q) 0 1 =
        p 0 * q 1 + p 1 * q 0 + p 2 * q 3 + p 3 * q 2 ∧
      pauliSuperdenseTransition (serialPauliCoeff p q) 0 3 =
        p 0 * q 2 + p 2 * q 0 + p 3 * q 1 + p 1 * q 3 ∧
      pauliSuperdenseTransition (serialPauliCoeff p q) 0 2 =
        p 0 * q 3 + p 3 * q 0 + p 1 * q 2 + p 2 * q 1 := by
  simp [pauliSuperdenseTransition_apply]

/-- The Shannon channel capacity of quantum superdense coding over a classical trajectory of two
arbitrary quantum Pauli channels with distributions $p$ and $q$ equals
$C_{\mathrm{E, C}}(p, q) = 2 + \sum_{i=0}^3 A_i \log_2 A_i$. -/
theorem infoCapacity_pauliSerialSuperdenseDiscreteChannel
    {p q : Fin 4 → ℝ} (hp : IsPauliProb p) (hq : IsPauliProb q) :
    InformationTheory.infoCapacity
        (pauliSuperdenseDiscreteChannel (serialPauliCoeff p q) (hp.serialPauliCoeff hq)) =
      pauliSerialEAClassicalCapacity p q := by
  rw [infoCapacity_pauliSuperdenseDiscreteChannel,
    pauliSerialEAClassicalCapacity_eq_pauliEAClassicalCapacity]

/-- Under `IsPauliProb p` and `IsPauliProb q`, `pauliSerialEAClassicalCapacity p q` is
nonnegative. -/
theorem IsPauliProb.pauliSerialEAClassicalCapacity_nonneg {p q : Fin 4 → ℝ}
    (hp : IsPauliProb p) (hq : IsPauliProb q) :
    0 ≤ pauliSerialEAClassicalCapacity p q := by
  rw [pauliSerialEAClassicalCapacity_eq_pauliEAClassicalCapacity]
  exact (hp.serialPauliCoeff hq).pauliEAClassicalCapacity_nonneg

/-- Under `IsPauliProb p` and `IsPauliProb q`, `pauliSerialEAClassicalCapacity p q` is at most
$2$ bits. -/
theorem IsPauliProb.pauliSerialEAClassicalCapacity_le_two {p q : Fin 4 → ℝ}
    (hp : IsPauliProb p) (hq : IsPauliProb q) :
    pauliSerialEAClassicalCapacity p q ≤ 2 := by
  rw [pauliSerialEAClassicalCapacity_eq_pauliEAClassicalCapacity]
  exact (hp.serialPauliCoeff hq).pauliEAClassicalCapacity_le_two

private lemma log_two_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)

private lemma mul_sub_le_mul_log_sub_mul_log {q x A : ℝ} (hq : 0 ≤ q) (hx : 0 ≤ x)
    (hA : q * x ≤ A) : q * (x - A) ≤ q * x * Real.log x - q * x * Real.log A := by
  rcases hq.eq_or_lt with rfl | hq_pos
  · simp
  rcases hx.eq_or_lt with rfl | hx_pos
  · have hA0 : 0 ≤ A := by linarith
    have : q * (0 - A) ≤ 0 := by nlinarith
    simpa using this
  have hA_pos : 0 < A := lt_of_lt_of_le (mul_pos hq_pos hx_pos) hA
  have hkl := Real.sub_le_mul_log_sub_mul_log hx hA_pos.le
    (fun h ↦ False.elim (hA_pos.ne' h))
  have hmul := mul_le_mul_of_nonneg_left hkl hq
  linarith

private lemma serial_row_kl_bound {q₀ q₁ q₂ q₃ p₀ p₁ p₂ p₃ A : ℝ}
    (hq0 : 0 ≤ q₀) (hq1 : 0 ≤ q₁) (hq2 : 0 ≤ q₂) (hq3 : 0 ≤ q₃)
    (hp0 : 0 ≤ p₀) (hp1 : 0 ≤ p₁) (hp2 : 0 ≤ p₂) (hp3 : 0 ≤ p₃)
    (hsum : q₀ + q₁ + q₂ + q₃ = 1) (hA : A = q₀ * p₀ + q₁ * p₁ + q₂ * p₂ + q₃ * p₃) :
    A * Real.log A ≤
      q₀ * (p₀ * Real.log p₀) + q₁ * (p₁ * Real.log p₁) +
        q₂ * (p₂ * Real.log p₂) + q₃ * (p₃ * Real.log p₃) := by
  have h0 := mul_sub_le_mul_log_sub_mul_log hq0 hp0 (A := A) (by rw [hA]; nlinarith)
  have h1 := mul_sub_le_mul_log_sub_mul_log hq1 hp1 (A := A) (by rw [hA]; nlinarith)
  have h2 := mul_sub_le_mul_log_sub_mul_log hq2 hp2 (A := A) (by rw [hA]; nlinarith)
  have h3 := mul_sub_le_mul_log_sub_mul_log hq3 hp3 (A := A) (by rw [hA]; nlinarith)
  have hlhs : q₀ * (p₀ - A) + q₁ * (p₁ - A) + q₂ * (p₂ - A) + q₃ * (p₃ - A) = 0 := by
    calc q₀ * (p₀ - A) + q₁ * (p₁ - A) + q₂ * (p₂ - A) + q₃ * (p₃ - A)
      _ = (q₀ * p₀ + q₁ * p₁ + q₂ * p₂ + q₃ * p₃) - (q₀ + q₁ + q₂ + q₃) * A := by ring
      _ = 0 := by rw [← hA, hsum, one_mul, sub_self]
  have hrhs :
      (q₀ * p₀ * Real.log p₀ - q₀ * p₀ * Real.log A) +
          (q₁ * p₁ * Real.log p₁ - q₁ * p₁ * Real.log A) +
          (q₂ * p₂ * Real.log p₂ - q₂ * p₂ * Real.log A) +
          (q₃ * p₃ * Real.log p₃ - q₃ * p₃ * Real.log A) =
        (q₀ * (p₀ * Real.log p₀) + q₁ * (p₁ * Real.log p₁) +
          q₂ * (p₂ * Real.log p₂) + q₃ * (p₃ * Real.log p₃)) - A * Real.log A := by
    rw [hA]; ring
  linarith

/-- Data-processing inequality for the first channel in a classical trajectory: for any Pauli
probability distributions $p$ and $q$, $C_{\mathrm{E, C}}(p, q) \le C_E(p)$. -/
theorem pauliSerialEAClassicalCapacity_le_left {p q : Fin 4 → ℝ}
    (hp : IsPauliProb p) (hq : IsPauliProb q) :
    pauliSerialEAClassicalCapacity p q ≤ pauliEAClassicalCapacity p := by
  have hp0 := hp.nonneg 0; have hp1 := hp.nonneg 1; have hp2 := hp.nonneg 2
  have hp3 := hp.nonneg 3
  have hq0 := hq.nonneg 0; have hq1 := hq.nonneg 1; have hq2 := hq.nonneg 2
  have hq3 := hq.nonneg 3
  have hsum_q := hq.sum_four
  have hsum_q1032 : q 1 + q 0 + q 3 + q 2 = 1 := by linarith
  have hsum_q2301 : q 2 + q 3 + q 0 + q 1 = 1 := by linarith
  have hsum_q3210 : q 3 + q 2 + q 1 + q 0 = 1 := by linarith
  have hk0 := serial_row_kl_bound hq0 hq1 hq2 hq3 hp0 hp1 hp2 hp3 hsum_q
    (A := serialPauliCoeff p q 0) (by rw [serialPauliCoeff_zero]; ring)
  have hk1 := serial_row_kl_bound hq1 hq0 hq3 hq2 hp0 hp1 hp2 hp3 hsum_q1032
    (A := serialPauliCoeff p q 1) (by rw [serialPauliCoeff_one]; ring)
  have hk2 := serial_row_kl_bound hq2 hq3 hq0 hq1 hp0 hp1 hp2 hp3 hsum_q2301
    (A := serialPauliCoeff p q 2) (by rw [serialPauliCoeff_two]; ring)
  have hk3 := serial_row_kl_bound hq3 hq2 hq1 hq0 hp0 hp1 hp2 hp3 hsum_q3210
    (A := serialPauliCoeff p q 3) (by rw [serialPauliCoeff_three]; ring)
  have hlog : serialPauliCoeff p q 0 * Real.log (serialPauliCoeff p q 0) +
      serialPauliCoeff p q 1 * Real.log (serialPauliCoeff p q 1) +
      serialPauliCoeff p q 2 * Real.log (serialPauliCoeff p q 2) +
      serialPauliCoeff p q 3 * Real.log (serialPauliCoeff p q 3) ≤
      p 0 * Real.log (p 0) + p 1 * Real.log (p 1) +
        p 2 * Real.log (p 2) + p 3 * Real.log (p 3) := by
    calc serialPauliCoeff p q 0 * Real.log (serialPauliCoeff p q 0) +
          serialPauliCoeff p q 1 * Real.log (serialPauliCoeff p q 1) +
          serialPauliCoeff p q 2 * Real.log (serialPauliCoeff p q 2) +
          serialPauliCoeff p q 3 * Real.log (serialPauliCoeff p q 3)
      _ ≤ (q 0 + q 1 + q 2 + q 3) * (p 0 * Real.log (p 0) + p 1 * Real.log (p 1) +
            p 2 * Real.log (p 2) + p 3 * Real.log (p 3)) := by linarith
      _ = p 0 * Real.log (p 0) + p 1 * Real.log (p 1) +
            p 2 * Real.log (p 2) + p 3 * Real.log (p 3) := by rw [hsum_q, one_mul]
  have hdiv := div_le_div_of_nonneg_right hlog log_two_pos.le
  rw [pauliSerialEAClassicalCapacity_def, pauliEAClassicalCapacity_def]
  simp only [Real.logb, ← mul_div_assoc, add_div] at hdiv ⊢
  linarith

/-- Data-processing inequality for the second channel in a classical trajectory: for any Pauli
probability distributions $p$ and $q$, $C_{\mathrm{E, C}}(p, q) \le C_E(q)$. -/
theorem pauliSerialEAClassicalCapacity_le_right {p q : Fin 4 → ℝ}
    (hp : IsPauliProb p) (hq : IsPauliProb q) :
    pauliSerialEAClassicalCapacity p q ≤ pauliEAClassicalCapacity q := by
  rw [pauliSerialEAClassicalCapacity_comm]
  exact pauliSerialEAClassicalCapacity_le_left hq hp

/-- Bottleneck upper bound: the entanglement-assisted classical communication capacity over a
classical trajectory cannot exceed $C_{\mathrm{E, B}}(p, q) = \min\{C_E(p), C_E(q)\}$. -/
theorem pauliSerialEAClassicalCapacity_le_pauliBottleneckEACapacity {p q : Fin 4 → ℝ}
    (hp : IsPauliProb p) (hq : IsPauliProb q) :
    pauliSerialEAClassicalCapacity p q ≤ pauliBottleneckEACapacity p q := by
  rw [pauliBottleneckEACapacity_def, bottleneckCapacity_def]
  exact le_min (pauliSerialEAClassicalCapacity_le_left hp hq)
    (pauliSerialEAClassicalCapacity_le_right hp hq)

end ClassicalTrajectory

end Papers.arxiv_2110_08078
end
