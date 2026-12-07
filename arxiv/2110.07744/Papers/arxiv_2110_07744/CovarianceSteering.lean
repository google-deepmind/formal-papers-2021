module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Isin M. Balci, Efstathios Bakolas, Bogdan Vlahov, and Evangelos A. Theodorou,
"Constrained Covariance Steering Based Tube-MPPI",
arXiv:2110.07744 (v2), https://arxiv.org/abs/2110.07744.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Papers.arxiv_2110_07744.ProblemStatement
public import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Linear Covariance Steering and Disturbance Feedback Parametrization (`arXiv:2110.07744v2`)

This module formalizes the finite-horizon concatenated linear system representation, the affine
disturbance-feedback policy parametrization, the closed-loop mean and covariance equations, and
the joint multivariate Gaussian law pushforward from Section IV (`covariance-steering.tex`,
`\eqref{eq:inputCS}`–`\eqref{eq:covV}`) and Section V-C (`main-algorithm.tex`) of
Isin M. Balci, Efstathios Bakolas, Bogdan Vlahov, and Evangelos A. Theodorou,
*"Constrained Covariance Steering Based Tube-MPPI"* (`arXiv:2110.07744v2`).

## Main declarations

- **State transition matrices and concatenated system dynamics
  (`\eqref{eq:concatenated-dynamics}`)**:
  - `stateTransitionMatrix`, `stateTransitionMatrix_self`, `stateTransitionMatrix_succ_of_le`,
    `stateTransitionMatrix_mul_stateTransitionMatrix`, and
    `stochLinearTrajectory_eq_sum_stateTransitionMatrix`.
  - `concatStateVec`, `concatInputVec`, `blockDiagMatrix`, `concatColsMatrix`,
    `stateBlockSelector`, `inputBlockSelector`, `positionBlockSelector`.
  - `concatStateMatrix` ($\mathbf{G}_0 = \bm{\Gamma}$),
    `concatInputMatrix` ($\mathbf{G}_{\bm{u}}$), `concatNoiseMatrix` ($\mathbf{G}_{\bm{w}}$),
    and `concatStateVec_stochLinearTrajectory_eq`.
- **Disturbance feedback policy parametrization
  (`\eqref{eq:inputCS}`, `\eqref{eq:concatenated-input}`)**:
  - `disturbanceFeedbackControl`, `feedbackInitGainMatrix` ($\bm{\mathcal{H}}$),
    `feedbackNoiseGainMatrix` ($\bm{\mathcal{K}}$),
    `concatInputVec_disturbanceFeedbackControl_eq`, and `closedLoopConcatState_eq`.
- **Closed-loop mean, covariance, and Gaussian law (`\eqref{eq:meanX}`–`\eqref{eq:covV}`)**:
  - `closedLoopStateMean` ($\mu_{\bm{x}}$), `closedLoopStateCov` ($\mathrm{var}_{\bm{x}}$),
    `closedLoopInputMean` ($\mu_{\bm{v}}$), `closedLoopInputCov` ($\mathrm{var}_{\bm{v}}$),
    `closedLoopStateCov_posSemidef`, and `closedLoopInputCov_posSemidef`.
  - `integral_closedLoopConcatState_eq`, `covMatrix_closedLoopConcatState_eq`,
    `integral_closedLoopConcatInput_eq`, and `covMatrix_closedLoopConcatInput_eq`.
  - `hasLaw_closedLoopConcatState_multivariateGaussian` and
    `hasLaw_closedLoopStagePosition_multivariateGaussian`.

## Source correspondence

- `covariance-steering.tex` (`arXiv:2110.07744v2`):
  - `\eqref{eq:inputCS}`: `disturbanceFeedbackControl`.
  - `\eqref{eq:concatenated-dynamics}`: `concatStateMatrix`, `concatInputMatrix`,
    `concatNoiseMatrix`, and `concatStateVec_stochLinearTrajectory_eq`.
  - `\eqref{eq:concatenated-input}`: `feedbackInitGainMatrix`, `feedbackNoiseGainMatrix`,
    `concatInputVec_disturbanceFeedbackControl_eq`, and `closedLoopConcatState_eq`.
  - `\eqref{eq:meanX}`–`\eqref{eq:covV}`: `closedLoopStateMean`, `closedLoopStateCov`,
    `closedLoopInputMean`, `closedLoopInputCov`, `integral_closedLoopConcatState_eq`,
    `covMatrix_closedLoopConcatState_eq`, `integral_closedLoopConcatInput_eq`, and
    `covMatrix_closedLoopConcatInput_eq`.
  - Stage recovery (`covariance-steering.tex:59`) and position selector (`main-algorithm.tex:131`):
    `stateBlockSelector`, `inputBlockSelector`, `positionBlockSelector`, and
    `hasLaw_closedLoopStagePosition_multivariateGaussian`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix
open scoped MatrixOrder

namespace Papers.arxiv_2110_07744

/-! ### State Transition Matrices and Trajectory Expansion -/

section StateTransition

/-- Discrete-time state transition matrix $\Phi_{k, j}$ for $x_{k+1} = A_k x_k + \cdots$,
defined by $\Phi_{j, j} = I$ and $\Phi_{k+1, j} = A_k \Phi_{k, j}$ for $j \le k$. -/
def stateTransitionMatrix {nx : Type*} [Fintype nx] [DecidableEq nx]
    (A : ℕ → Matrix nx nx ℝ) : ℕ → ℕ → Matrix nx nx ℝ
  | 0, _ => 1
  | k + 1, j => if j ≤ k then A k * stateTransitionMatrix A k j else 1

/-- Unfolding identity for `stateTransitionMatrix`. -/
lemma stateTransitionMatrix_def {nx : Type*} [Fintype nx] [DecidableEq nx]
    (A : ℕ → Matrix nx nx ℝ) (k j : ℕ) :
    stateTransitionMatrix A k j =
      match k with
      | 0 => 1
      | m + 1 => if j ≤ m then A m * stateTransitionMatrix A m j else 1 := by
  cases k <;> rfl

/-- At equal time indices, $\Phi_{j, j} = I$. -/
@[simp, grind =]
lemma stateTransitionMatrix_self {nx : Type*} [Fintype nx] [DecidableEq nx]
    (A : ℕ → Matrix nx nx ℝ) (j : ℕ) :
    stateTransitionMatrix A j j = 1 := by
  cases j with
  | zero => rfl
  | succ m => simp [stateTransitionMatrix]

/-- One-step forward recursion $\Phi_{k+1, j} = A_k \Phi_{k, j}$ for $j \le k$. -/
@[simp]
lemma stateTransitionMatrix_succ_of_le {nx : Type*} [Fintype nx] [DecidableEq nx]
    (A : ℕ → Matrix nx nx ℝ) {j k : ℕ} (h : j ≤ k) :
    stateTransitionMatrix A (k + 1) j = A k * stateTransitionMatrix A k j := by
  simp [stateTransitionMatrix, h]

/-- Semigroup composition property $\Phi_{k, i} \Phi_{i, j} = \Phi_{k, j}$ for $j \le i \le k$. -/
theorem stateTransitionMatrix_mul_stateTransitionMatrix {nx : Type*} [Fintype nx] [DecidableEq nx]
    (A : ℕ → Matrix nx nx ℝ) {j i k : ℕ} (hji : j ≤ i) (hik : i ≤ k) :
    stateTransitionMatrix A k i * stateTransitionMatrix A i j = stateTransitionMatrix A k j := by
  induction k with
  | zero =>
    obtain rfl : i = 0 := Nat.le_zero.mp hik
    obtain rfl : j = 0 := Nat.le_zero.mp hji
    simp
  | succ m ih =>
    rcases eq_or_lt_of_le hik with rfl | hlt
    · simp
    · have him : i ≤ m := Nat.lt_succ_iff.mp hlt
      have hjm : j ≤ m := le_trans hji him
      rw [stateTransitionMatrix_succ_of_le A him, stateTransitionMatrix_succ_of_le A hjm,
        Matrix.mul_assoc, ih him]

/-- Closed-form variation-of-constants expansion of `stochLinearTrajectory` at step `k` in terms
of `stateTransitionMatrix`. -/
theorem stochLinearTrajectory_eq_sum_stateTransitionMatrix {nx nu : Type*}
    [Fintype nx] [DecidableEq nx] [Fintype nu]
    (A : ℕ → Matrix nx nx ℝ) (B : ℕ → Matrix nx nu ℝ)
    (x₀ : nx → ℝ) (u : ℕ → nu → ℝ) (w : ℕ → nx → ℝ) (k : ℕ) :
    stochLinearTrajectory A B x₀ u w k =
      stateTransitionMatrix A k 0 *ᵥ x₀ +
        (∑ j ∈ Finset.range k, (stateTransitionMatrix A k (j + 1) * B j) *ᵥ u j) +
        ∑ j ∈ Finset.range k, stateTransitionMatrix A k (j + 1) *ᵥ w j := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hsumU :
        (∑ j ∈ Finset.range m, A m *ᵥ ((stateTransitionMatrix A m (j + 1) * B j) *ᵥ u j)) +
          B m *ᵥ u m =
        ∑ j ∈ Finset.range (m + 1), (stateTransitionMatrix A (m + 1) (j + 1) * B j) *ᵥ u j := by
      rw [Finset.sum_range_succ, stateTransitionMatrix_self, Matrix.one_mul]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjm : j + 1 ≤ m := Finset.mem_range.mp hj
      rw [mulVec_mulVec, ← Matrix.mul_assoc, ← stateTransitionMatrix_succ_of_le A hjm]
    have hsumW :
        (∑ j ∈ Finset.range m, A m *ᵥ (stateTransitionMatrix A m (j + 1) *ᵥ w j)) + w m =
        ∑ j ∈ Finset.range (m + 1), stateTransitionMatrix A (m + 1) (j + 1) *ᵥ w j := by
      rw [Finset.sum_range_succ, stateTransitionMatrix_self, Matrix.one_mulVec]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjm : j + 1 ≤ m := Finset.mem_range.mp hj
      rw [mulVec_mulVec, ← stateTransitionMatrix_succ_of_le A hjm]
    rw [stochLinearTrajectory_succ, ih, mulVec_add, mulVec_add, mulVec_mulVec,
      ← stateTransitionMatrix_succ_of_le A (Nat.zero_le m), mulVec_sum, mulVec_sum]
    calc
      stateTransitionMatrix A (m + 1) 0 *ᵥ x₀ +
          (∑ j ∈ Finset.range m, A m *ᵥ ((stateTransitionMatrix A m (j + 1) * B j) *ᵥ u j)) +
          (∑ j ∈ Finset.range m, A m *ᵥ (stateTransitionMatrix A m (j + 1) *ᵥ w j)) +
          B m *ᵥ u m + w m
        = stateTransitionMatrix A (m + 1) 0 *ᵥ x₀ +
            ((∑ j ∈ Finset.range m, A m *ᵥ ((stateTransitionMatrix A m (j + 1) * B j) *ᵥ u j)) +
              B m *ᵥ u m) +
            ((∑ j ∈ Finset.range m, A m *ᵥ (stateTransitionMatrix A m (j + 1) *ᵥ w j)) + w m) := by
            abel
      _ = stateTransitionMatrix A (m + 1) 0 *ᵥ x₀ +
            (∑ j ∈ Finset.range (m + 1), (stateTransitionMatrix A (m + 1) (j + 1) * B j) *ᵥ u j) +
            ∑ j ∈ Finset.range (m + 1), stateTransitionMatrix A (m + 1) (j + 1) *ᵥ w j := by
            rw [hsumU, hsumW]

end StateTransition

/-! ### Concatenated Vectors, Block Matrices, and Stage Selectors -/

section ConcatenatedMatrices

/-- Concatenates stages $0, \dots, N$ of a state trajectory into a single vector indexed by
`Fin (N + 1) × nx`. -/
def concatStateVec {nx : Type*} (N : ℕ) (x : ℕ → nx → ℝ) : Fin (N + 1) × nx → ℝ :=
  fun p ↦ x p.1 p.2

/-- Unfolding identity for `concatStateVec`. -/
lemma concatStateVec_def {nx : Type*} (N : ℕ) (x : ℕ → nx → ℝ) :
    concatStateVec N x = fun p ↦ x p.1 p.2 :=
  rfl

/-- Coordinatewise evaluation of `concatStateVec`. -/
@[simp, grind =]
lemma concatStateVec_apply {nx : Type*} (N : ℕ) (x : ℕ → nx → ℝ) (p : Fin (N + 1) × nx) :
    concatStateVec N x p = x p.1 p.2 :=
  rfl

/-- Concatenates stages $0, \dots, N - 1$ of an input or disturbance sequence into a single
vector indexed by `Fin N × nu`. -/
def concatInputVec {nu : Type*} (N : ℕ) (u : ℕ → nu → ℝ) : Fin N × nu → ℝ :=
  fun p ↦ u p.1 p.2

/-- Unfolding identity for `concatInputVec`. -/
lemma concatInputVec_def {nu : Type*} (N : ℕ) (u : ℕ → nu → ℝ) :
    concatInputVec N u = fun p ↦ u p.1 p.2 :=
  rfl

/-- Coordinatewise evaluation of `concatInputVec`. -/
@[simp, grind =]
lemma concatInputVec_apply {nu : Type*} (N : ℕ) (u : ℕ → nu → ℝ) (p : Fin N × nu) :
    concatInputVec N u p = u p.1 p.2 :=
  rfl

/-- Block-diagonal matrix $\mathrm{bdiag}(M_0, \dots, M_{m-1})$ formed from an indexed family of
matrices `M : Fin m → Matrix α β ℝ`. -/
def blockDiagMatrix {m : ℕ} {α β : Type*} (M : Fin m → Matrix α β ℝ) :
    Matrix (Fin m × α) (Fin m × β) ℝ :=
  Matrix.of fun p q ↦ if p.1 = q.1 then M p.1 p.2 q.2 else 0

/-- Unfolding identity for `blockDiagMatrix`. -/
lemma blockDiagMatrix_def {m : ℕ} {α β : Type*} (M : Fin m → Matrix α β ℝ) :
    blockDiagMatrix M = Matrix.of fun p q ↦ if p.1 = q.1 then M p.1 p.2 q.2 else 0 :=
  rfl

/-- Entrywise evaluation of `blockDiagMatrix`. -/
@[simp, grind =]
lemma blockDiagMatrix_apply {m : ℕ} {α β : Type*} (M : Fin m → Matrix α β ℝ)
    (p : Fin m × α) (q : Fin m × β) :
    blockDiagMatrix M p q = if p.1 = q.1 then M p.1 p.2 q.2 else 0 :=
  rfl

/-- Transpose of `blockDiagMatrix`. -/
@[simp]
lemma blockDiagMatrix_transpose {m : ℕ} {α β : Type*} (M : Fin m → Matrix α β ℝ) :
    (blockDiagMatrix M)ᵀ = blockDiagMatrix fun i ↦ (M i)ᵀ := by
  ext ⟨p1, p2⟩ ⟨q1, q2⟩
  simp only [transpose_apply, blockDiagMatrix_apply]
  by_cases h : q1 = p1
  · subst h; simp
  · have h' : p1 ≠ q1 := Ne.symm h
    simp [h, h']

/-- Block-diagonal matrix multiplication distributes blockwise. -/
@[simp]
lemma blockDiagMatrix_mul_blockDiagMatrix {m : ℕ} {α β γ : Type*} [Fintype β]
    (M : Fin m → Matrix α β ℝ) (N : Fin m → Matrix β γ ℝ) :
    blockDiagMatrix M * blockDiagMatrix N = blockDiagMatrix fun i ↦ M i * N i := by
  ext ⟨p1, p2⟩ ⟨r1, r2⟩
  rw [Matrix.mul_apply]
  simp only [blockDiagMatrix_apply, Fintype.sum_prod_type]
  by_cases hpr : p1 = r1
  · subst hpr
    simp only [↓reduceIte, Matrix.mul_apply]
    rw [Finset.sum_eq_single p1]
    · simp
    · intro k _ hk
      simp [Ne.symm hk]
    · intro hmem
      exact absurd (Finset.mem_univ p1) hmem
  · simp only [hpr, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
    by_cases hpk : p1 = k
    · subst hpk
      simp [hpr]
    · simp [hpk]

/-- Quadratic form of `blockDiagMatrix M` decomposes as the sum of block quadratic forms. -/
theorem dotProduct_blockDiagMatrix_mulVec {m : ℕ} {α : Type*} [Fintype α]
    (M : Fin m → Matrix α α ℝ) (z : Fin m × α → ℝ) :
    z ⬝ᵥ (blockDiagMatrix M *ᵥ z) =
      ∑ i : Fin m, (fun a ↦ z (i, a)) ⬝ᵥ (M i *ᵥ fun a ↦ z (i, a)) := by
  simp only [dotProduct, mulVec, blockDiagMatrix_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · intro hmem
    exact absurd (Finset.mem_univ i) hmem

/-- A block-diagonal matrix whose diagonal blocks are positive semidefinite is itself positive
semidefinite. -/
theorem blockDiagMatrix_posSemidef {m : ℕ} {α : Type*} [Finite α]
    {M : Fin m → Matrix α α ℝ} (hM : ∀ i, (M i).PosSemidef) :
    (blockDiagMatrix M).PosSemidef := by
  let := Fintype.ofFinite α
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun z ↦ ?_⟩
  · ext ⟨p1, p2⟩ ⟨q1, q2⟩
    simp only [conjTranspose_apply, blockDiagMatrix_apply, star_trivial]
    by_cases h : q1 = p1
    · subst h
      simp only [↓reduceIte]
      simpa using ((hM q1).isHermitian.apply q2 p2).symm
    · have h' : p1 ≠ q1 := Ne.symm h
      simp [h, h']
  · simp only [star_trivial]
    rw [dotProduct_blockDiagMatrix_mulVec]
    exact Finset.sum_nonneg fun i _ ↦ by
      simpa using (hM i).dotProduct_mulVec_nonneg (fun a ↦ z (i, a))

/-- Horizontal block concatenation $\begin{bmatrix} A & B \end{bmatrix}$ of two matrices with
matching row index `α`. -/
def concatColsMatrix {α β γ : Type*} (A : Matrix α β ℝ) (B : Matrix α γ ℝ) :
    Matrix α (β ⊕ γ) ℝ :=
  Matrix.of fun i j ↦ match j with | Sum.inl b => A i b | Sum.inr c => B i c

/-- Unfolding identity for `concatColsMatrix`. -/
lemma concatColsMatrix_def {α β γ : Type*} (A : Matrix α β ℝ) (B : Matrix α γ ℝ) :
    concatColsMatrix A B =
      Matrix.of fun i j ↦ match j with | Sum.inl b => A i b | Sum.inr c => B i c :=
  rfl

/-- Matrix-vector multiplication of `concatColsMatrix A B` with `Sum.elim x y` splits as
`A *ᵥ x + B *ᵥ y`. -/
@[simp]
theorem concatColsMatrix_mulVec {α β γ : Type*} [Fintype β] [Fintype γ]
    (A : Matrix α β ℝ) (B : Matrix α γ ℝ) (x : β → ℝ) (y : γ → ℝ) :
    concatColsMatrix A B *ᵥ Sum.elim x y = A *ᵥ x + B *ᵥ y := by
  ext i
  simp [concatColsMatrix, mulVec, dotProduct, Fintype.sum_sum_type]

/-- Congruence product
$\begin{bmatrix} A & B \end{bmatrix}
\begin{bmatrix} S_1 & 0 \\ 0 & S_2 \end{bmatrix}
\begin{bmatrix} A^{\mathrm{T}} \\ B^{\mathrm{T}} \end{bmatrix} =
A S_1 A^{\mathrm{T}} + B S_2 B^{\mathrm{T}}$. -/
@[simp]
theorem concatColsMatrix_mul_fromBlocks_mul_transpose {α β γ : Type*} [Fintype β] [Fintype γ]
    (A : Matrix α β ℝ) (B : Matrix α γ ℝ) (S₁ : Matrix β β ℝ) (S₂ : Matrix γ γ ℝ) :
    concatColsMatrix A B * Matrix.fromBlocks S₁ 0 0 S₂ * (concatColsMatrix A B)ᵀ =
      A * S₁ * Aᵀ + B * S₂ * Bᵀ := by
  ext i j
  rw [Matrix.mul_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
  simp only [Matrix.mul_apply, transpose_apply, concatColsMatrix, Matrix.of_apply,
    Matrix.fromBlocks, Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun b2 _ ↦ ?_
    simp [Finset.sum_mul]
  · refine Finset.sum_congr rfl fun c2 _ ↦ ?_
    simp [Finset.sum_mul]

/-- Block-diagonal matrix `Matrix.fromBlocks S₁ 0 0 S₂` is positive semidefinite whenever `S₁`
and `S₂` are positive semidefinite. -/
theorem fromBlocks_zero_zero_posSemidef {β γ : Type*} [Finite β] [Finite γ]
    {S₁ : Matrix β β ℝ} (h₁ : S₁.PosSemidef) {S₂ : Matrix γ γ ℝ} (h₂ : S₂.PosSemidef) :
    (Matrix.fromBlocks S₁ 0 0 S₂).PosSemidef := by
  let := Fintype.ofFinite β
  let := Fintype.ofFinite γ
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun z ↦ ?_⟩
  · ext p q
    rcases p with b1 | c1 <;> rcases q with b2 | c2 <;> simp [Matrix.fromBlocks]
    · simpa using (h₁.isHermitian.apply b2 b1).symm
    · simpa using (h₂.isHermitian.apply c2 c1).symm
  · have hq1 : 0 ≤ (fun b ↦ z (Sum.inl b)) ⬝ᵥ (S₁ *ᵥ fun b ↦ z (Sum.inl b)) :=
      h₁.dotProduct_mulVec_nonneg (fun b ↦ z (Sum.inl b))
    have hq2 : 0 ≤ (fun c ↦ z (Sum.inr c)) ⬝ᵥ (S₂ *ᵥ fun c ↦ z (Sum.inr c)) :=
      h₂.dotProduct_mulVec_nonneg (fun c ↦ z (Sum.inr c))
    have hsum :
        star z ⬝ᵥ ((Matrix.fromBlocks S₁ 0 0 S₂) *ᵥ z) =
        (fun b ↦ z (Sum.inl b)) ⬝ᵥ (S₁ *ᵥ fun b ↦ z (Sum.inl b)) +
          (fun c ↦ z (Sum.inr c)) ⬝ᵥ (S₂ *ᵥ fun c ↦ z (Sum.inr c)) := by
      simp only [star_trivial, dotProduct, mulVec, Fintype.sum_sum_type,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
    rw [hsum]
    exact add_nonneg hq1 hq2

/-- Stage selection matrix $F_k^x$ extracting $x_k$ from the concatenated state vector $\bm{x}$. -/
def stateBlockSelector {nx : Type*} [DecidableEq nx] (N : ℕ) (k : Fin (N + 1)) :
    Matrix nx (Fin (N + 1) × nx) ℝ :=
  Matrix.of fun i q ↦ if k = q.1 ∧ i = q.2 then 1 else 0

/-- Unfolding identity for `stateBlockSelector`. -/
lemma stateBlockSelector_def {nx : Type*} [DecidableEq nx] (N : ℕ) (k : Fin (N + 1)) :
    stateBlockSelector (nx := nx) N k =
      Matrix.of fun i q ↦ if k = q.1 ∧ i = q.2 then 1 else 0 :=
  rfl

/-- Applying `stateBlockSelector N k` to a concatenated state vector recovers stage `k`. -/
@[simp]
theorem stateBlockSelector_mulVec {nx : Type*} [Fintype nx] [DecidableEq nx]
    (N : ℕ) (k : Fin (N + 1)) (x : Fin (N + 1) × nx → ℝ) :
    stateBlockSelector N k *ᵥ x = fun i ↦ x (k, i) := by
  ext i
  simp only [mulVec, dotProduct, stateBlockSelector, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single k]
  · rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · intro hmem
      exact absurd (Finset.mem_univ i) hmem
  · intro m _ hm
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp [Ne.symm hm]
  · intro hmem
    exact absurd (Finset.mem_univ k) hmem

/-- Stage selection matrix $F_k^v$ extracting $v_k$ from the concatenated input vector $\bm{v}$. -/
def inputBlockSelector {nu : Type*} [DecidableEq nu] (N : ℕ) (k : Fin N) :
    Matrix nu (Fin N × nu) ℝ :=
  Matrix.of fun i q ↦ if k = q.1 ∧ i = q.2 then 1 else 0

/-- Unfolding identity for `inputBlockSelector`. -/
lemma inputBlockSelector_def {nu : Type*} [DecidableEq nu] (N : ℕ) (k : Fin N) :
    inputBlockSelector (nu := nu) N k =
      Matrix.of fun i q ↦ if k = q.1 ∧ i = q.2 then 1 else 0 :=
  rfl

/-- Applying `inputBlockSelector N k` to a concatenated input vector recovers stage `k`. -/
@[simp]
theorem inputBlockSelector_mulVec {nu : Type*} [Fintype nu] [DecidableEq nu]
    (N : ℕ) (k : Fin N) (v : Fin N × nu → ℝ) :
    inputBlockSelector N k *ᵥ v = fun i ↦ v (k, i) := by
  ext i
  simp only [mulVec, dotProduct, inputBlockSelector, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single k]
  · rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · intro hmem
      exact absurd (Finset.mem_univ i) hmem
  · intro m _ hm
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp [Ne.symm hm]
  · intro hmem
    exact absurd (Finset.mem_univ k) hmem

/-- Stage position selector matrix $\mathbf{P}_\ell = C_{\mathrm{pos}} F_\ell^x$ satisfying
$p_\ell = \mathbf{P}_\ell \bm{x}$. -/
def positionBlockSelector {nx np : Type*} [Fintype nx] [DecidableEq nx]
    (N : ℕ) (posMat : Matrix np nx ℝ) (ℓ : Fin (N + 1)) :
    Matrix np (Fin (N + 1) × nx) ℝ :=
  posMat * stateBlockSelector N ℓ

/-- Unfolding identity for `positionBlockSelector`. -/
lemma positionBlockSelector_def {nx np : Type*} [Fintype nx] [DecidableEq nx]
    (N : ℕ) (posMat : Matrix np nx ℝ) (ℓ : Fin (N + 1)) :
    positionBlockSelector N posMat ℓ = posMat * stateBlockSelector N ℓ :=
  rfl

/-- Applying `positionBlockSelector` to a concatenated state vector extracts the stage position. -/
@[simp]
theorem positionBlockSelector_mulVec {nx np : Type*} [Fintype nx] [DecidableEq nx]
    (N : ℕ) (posMat : Matrix np nx ℝ) (ℓ : Fin (N + 1)) (x : Fin (N + 1) × nx → ℝ) :
    positionBlockSelector N posMat ℓ *ᵥ x = posMat *ᵥ fun i ↦ x (ℓ, i) := by
  rw [positionBlockSelector_def, ← mulVec_mulVec, stateBlockSelector_mulVec]

/-- Concatenated initial-state transition matrix $\mathbf{G}_0 = \bm{\Gamma}$ with $k$-th block
row $\Phi_{k, 0}$. -/
def concatStateMatrix {nx : Type*} [Fintype nx] [DecidableEq nx]
    (A : ℕ → Matrix nx nx ℝ) (N : ℕ) :
    Matrix (Fin (N + 1) × nx) nx ℝ :=
  Matrix.of fun p j ↦ stateTransitionMatrix A p.1 0 p.2 j

/-- Unfolding identity for `concatStateMatrix`. -/
lemma concatStateMatrix_def {nx : Type*} [Fintype nx] [DecidableEq nx]
    (A : ℕ → Matrix nx nx ℝ) (N : ℕ) :
    concatStateMatrix A N = Matrix.of fun p j ↦ stateTransitionMatrix A p.1 0 p.2 j :=
  rfl

/-- Concatenated control-to-state Toeplitz-like matrix $\mathbf{G}_{\bm{u}}$ with $(k, j)$-block
$\Phi_{k, j+1} B_j$ for $j < k$ and $0$ otherwise. -/
def concatInputMatrix {nx nu : Type*} [Fintype nx] [DecidableEq nx]
    (A : ℕ → Matrix nx nx ℝ) (B : ℕ → Matrix nx nu ℝ) (N : ℕ) :
    Matrix (Fin (N + 1) × nx) (Fin N × nu) ℝ :=
  Matrix.of fun p q ↦
    if (q.1 : ℕ) < (p.1 : ℕ) then
      (stateTransitionMatrix A p.1 (q.1 + 1) * B q.1) p.2 q.2
    else 0

/-- Unfolding identity for `concatInputMatrix`. -/
lemma concatInputMatrix_def {nx nu : Type*} [Fintype nx] [DecidableEq nx]
    (A : ℕ → Matrix nx nx ℝ) (B : ℕ → Matrix nx nu ℝ) (N : ℕ) :
    concatInputMatrix A B N =
      Matrix.of fun p q ↦
        if (q.1 : ℕ) < (p.1 : ℕ) then
          (stateTransitionMatrix A p.1 (q.1 + 1) * B q.1) p.2 q.2
        else 0 :=
  rfl

/-- Concatenated disturbance-to-state matrix $\mathbf{G}_{\bm{w}}$ with $(k, j)$-block
$\Phi_{k, j+1}$ for $j < k$ and $0$ otherwise. -/
def concatNoiseMatrix {nx : Type*} [Fintype nx] [DecidableEq nx]
    (A : ℕ → Matrix nx nx ℝ) (N : ℕ) :
    Matrix (Fin (N + 1) × nx) (Fin N × nx) ℝ :=
  Matrix.of fun p q ↦
    if (q.1 : ℕ) < (p.1 : ℕ) then stateTransitionMatrix A p.1 (q.1 + 1) p.2 q.2 else 0

/-- Unfolding identity for `concatNoiseMatrix`. -/
lemma concatNoiseMatrix_def {nx : Type*} [Fintype nx] [DecidableEq nx]
    (A : ℕ → Matrix nx nx ℝ) (N : ℕ) :
    concatNoiseMatrix A N =
      Matrix.of fun p q ↦
        if (q.1 : ℕ) < (p.1 : ℕ) then stateTransitionMatrix A p.1 (q.1 + 1) p.2 q.2 else 0 :=
  rfl

/-- Concatenated linear dynamics identity $\bm{x} = \mathbf{G}_0 x_0 + \mathbf{G}_{\bm{u}} \bm{u} +
\mathbf{G}_{\bm{w}} \bm{w}$ (`\eqref{eq:concatenated-dynamics}`). -/
theorem concatStateVec_stochLinearTrajectory_eq {nx nu : Type*}
    [Fintype nx] [DecidableEq nx] [Fintype nu]
    (A : ℕ → Matrix nx nx ℝ) (B : ℕ → Matrix nx nu ℝ)
    (N : ℕ) (x₀ : nx → ℝ) (u : ℕ → nu → ℝ) (w : ℕ → nx → ℝ) :
    concatStateVec N (stochLinearTrajectory A B x₀ u w) =
      concatStateMatrix A N *ᵥ x₀ +
        concatInputMatrix A B N *ᵥ concatInputVec N u +
        concatNoiseMatrix A N *ᵥ concatInputVec N w := by
  ext ⟨k, i⟩
  simp only [concatStateVec_apply, Pi.add_apply, mulVec, dotProduct, concatStateMatrix,
    concatInputMatrix, concatNoiseMatrix, concatInputVec_apply, Matrix.of_apply,
    Fintype.sum_prod_type]
  rw [stochLinearTrajectory_eq_sum_stateTransitionMatrix, Pi.add_apply, Pi.add_apply,
    Finset.sum_apply, Finset.sum_apply]
  congr 1
  · congr 1
    have hfilt : (Finset.range N).filter (fun c ↦ c < (k : ℕ)) = Finset.range (k : ℕ) := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    have hrange :
        (∑ j : Fin N,
          if (j : ℕ) < (k : ℕ) then ((stateTransitionMatrix A k (j + 1) * B j) *ᵥ u j) i else 0) =
          ∑ c ∈ Finset.range (k : ℕ), ((stateTransitionMatrix A k (c + 1) * B c) *ᵥ u c) i := by
      rw [Fin.sum_univ_eq_sum_range
        (fun c ↦ if c < (k : ℕ) then ((stateTransitionMatrix A k (c + 1) * B c) *ᵥ u c) i else 0) N]
      rw [← Finset.sum_filter (s := Finset.range N), hfilt]
    rw [← hrange]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hjk : (j : ℕ) < (k : ℕ) <;> simp [hjk, mulVec, dotProduct]
  · have hfilt : (Finset.range N).filter (fun c ↦ c < (k : ℕ)) = Finset.range (k : ℕ) := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    have hrange :
        (∑ j : Fin N,
          if (j : ℕ) < (k : ℕ) then (stateTransitionMatrix A k (j + 1) *ᵥ w j) i else 0) =
          ∑ c ∈ Finset.range (k : ℕ), (stateTransitionMatrix A k (c + 1) *ᵥ w c) i := by
      rw [Fin.sum_univ_eq_sum_range
        (fun c ↦ if c < (k : ℕ) then (stateTransitionMatrix A k (c + 1) *ᵥ w c) i else 0) N]
      rw [← Finset.sum_filter (s := Finset.range N), hfilt]
    rw [← hrange]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hjk : (j : ℕ) < (k : ℕ) <;> simp [hjk, mulVec, dotProduct]

end ConcatenatedMatrices

/-! ### Affine Disturbance-Feedback Policy Parametrization -/

section DisturbanceFeedback

/-- Causal affine disturbance-feedback control policy (`\eqref{eq:inputCS}`):
$v_0 = \bar{v}_0 + H_0(x_0 - \mu_0)$ and
$v_{k+1} = \bar{v}_{k+1} + H_{k+1}(x_0 - \mu_0) + K_k w_k$. -/
def disturbanceFeedbackControl {nx nu : Type*} [Fintype nx]
    (vBar : ℕ → nu → ℝ) (H : ℕ → Matrix nu nx ℝ)
    (K : ℕ → Matrix nu nx ℝ) (μ₀ x₀ : nx → ℝ) (w : ℕ → nx → ℝ) : ℕ → nu → ℝ
  | 0 => vBar 0 + H 0 *ᵥ (x₀ - μ₀)
  | k + 1 => vBar (k + 1) + H (k + 1) *ᵥ (x₀ - μ₀) + K k *ᵥ w k

/-- Unfolding identity for `disturbanceFeedbackControl`. -/
lemma disturbanceFeedbackControl_def {nx nu : Type*} [Fintype nx]
    (vBar : ℕ → nu → ℝ) (H : ℕ → Matrix nu nx ℝ)
    (K : ℕ → Matrix nu nx ℝ) (μ₀ x₀ : nx → ℝ) (w : ℕ → nx → ℝ) (k : ℕ) :
    disturbanceFeedbackControl vBar H K μ₀ x₀ w k =
      match k with
      | 0 => vBar 0 + H 0 *ᵥ (x₀ - μ₀)
      | j + 1 => vBar (j + 1) + H (j + 1) *ᵥ (x₀ - μ₀) + K j *ᵥ w j := by
  cases k <;> rfl

/-- Initial-state deviation feedback gain matrix $\bm{\mathcal{H}}$ with $k$-th block row $H_k$. -/
def feedbackInitGainMatrix {nx nu : Type*} (N : ℕ) (H : ℕ → Matrix nu nx ℝ) :
    Matrix (Fin N × nu) nx ℝ :=
  Matrix.of fun p j ↦ H p.1 p.2 j

/-- Unfolding identity for `feedbackInitGainMatrix`. -/
lemma feedbackInitGainMatrix_def {nx nu : Type*} (N : ℕ) (H : ℕ → Matrix nu nx ℝ) :
    feedbackInitGainMatrix N H = Matrix.of fun p j ↦ H p.1 p.2 j :=
  rfl

/-- Strictly lower block-shift disturbance feedback gain matrix $\bm{\mathcal{K}}$ with
$(k + 1, k)$-block $K_k$ and $0$ elsewhere. -/
def feedbackNoiseGainMatrix {nx nu : Type*} (N : ℕ) (K : ℕ → Matrix nu nx ℝ) :
    Matrix (Fin N × nu) (Fin N × nx) ℝ :=
  Matrix.of fun p q ↦ if (p.1 : ℕ) = (q.1 : ℕ) + 1 then K q.1 p.2 q.2 else 0

/-- Unfolding identity for `feedbackNoiseGainMatrix`. -/
lemma feedbackNoiseGainMatrix_def {nx nu : Type*} (N : ℕ) (K : ℕ → Matrix nu nx ℝ) :
    feedbackNoiseGainMatrix N K =
      Matrix.of fun p q ↦ if (p.1 : ℕ) = (q.1 : ℕ) + 1 then K q.1 p.2 q.2 else 0 :=
  rfl

/-- Concatenated disturbance-feedback input law
$\bm{v} = \bar{\bm{v}} + \bm{\mathcal{H}}(x_0 - \mu_0) + \bm{\mathcal{K}}\bm{w}$
(`\eqref{eq:concatenated-input}`). -/
theorem concatInputVec_disturbanceFeedbackControl_eq {nx nu : Type*} [Fintype nx]
    (N : ℕ) (vBar : ℕ → nu → ℝ) (H : ℕ → Matrix nu nx ℝ) (K : ℕ → Matrix nu nx ℝ)
    (μ₀ x₀ : nx → ℝ) (w : ℕ → nx → ℝ) :
    concatInputVec N (disturbanceFeedbackControl vBar H K μ₀ x₀ w) =
      concatInputVec N vBar +
        feedbackInitGainMatrix N H *ᵥ (x₀ - μ₀) +
        feedbackNoiseGainMatrix N K *ᵥ concatInputVec N w := by
  ext ⟨k, i⟩
  rcases k with ⟨_ | m, hk⟩
  · simp only [concatInputVec_apply, disturbanceFeedbackControl, Pi.add_apply, mulVec, dotProduct,
      feedbackInitGainMatrix, feedbackNoiseGainMatrix, Matrix.of_apply, Fintype.sum_prod_type]
    have hzero :
        (∑ q1 : Fin N, ∑ q2 : nx,
          (if (0 : ℕ) = (q1 : ℕ) + 1 then K q1 i q2 else 0) * w q1 q2) = 0 := by
      refine Finset.sum_eq_zero fun q1 _ ↦ Finset.sum_eq_zero fun q2 _ ↦ ?_
      simp
    rw [hzero, add_zero]
  · simp only [concatInputVec_apply, disturbanceFeedbackControl, Pi.add_apply, mulVec, dotProduct,
      feedbackInitGainMatrix, feedbackNoiseGainMatrix, Matrix.of_apply, Fintype.sum_prod_type]
    congr 1
    have hmN : m < N := Nat.lt_of_succ_lt hk
    rw [Finset.sum_eq_single (⟨m, hmN⟩ : Fin N)]
    · simp
    · intro q1 _ hq1
      refine Finset.sum_eq_zero fun q2 _ ↦ ?_
      have hne : m + 1 ≠ (q1 : ℕ) + 1 := by
        intro heq
        apply hq1
        ext
        exact (Nat.succ.inj heq).symm
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), zero_mul]
    · intro hmem
      exact absurd (Finset.mem_univ (⟨m, hmN⟩ : Fin N)) hmem

/-- Closed-loop concatenated state vector under the affine disturbance-feedback policy. -/
theorem closedLoopConcatState_eq {nx nu : Type*}
    [Fintype nx] [DecidableEq nx] [Fintype nu]
    (A : ℕ → Matrix nx nx ℝ) (B : ℕ → Matrix nx nu ℝ)
    (N : ℕ) (vBar : ℕ → nu → ℝ) (H : ℕ → Matrix nu nx ℝ) (K : ℕ → Matrix nu nx ℝ)
    (μ₀ x₀ : nx → ℝ) (w : ℕ → nx → ℝ) :
    concatStateVec N
      (stochLinearTrajectory A B x₀ (disturbanceFeedbackControl vBar H K μ₀ x₀ w) w) =
      (concatStateMatrix A N *ᵥ μ₀ + concatInputMatrix A B N *ᵥ concatInputVec N vBar) +
        (concatStateMatrix A N + concatInputMatrix A B N * feedbackInitGainMatrix N H) *ᵥ
          (x₀ - μ₀) +
        (concatNoiseMatrix A N + concatInputMatrix A B N * feedbackNoiseGainMatrix N K) *ᵥ
          concatInputVec N w := by
  rw [concatStateVec_stochLinearTrajectory_eq, concatInputVec_disturbanceFeedbackControl_eq]
  have hx₀ : x₀ = μ₀ + (x₀ - μ₀) := (add_sub_cancel μ₀ x₀).symm
  nth_rw 1 [hx₀]
  simp only [mulVec_add, add_mulVec, mulVec_mulVec]
  abel

end DisturbanceFeedback

/-! ### Closed-Loop Mean, Covariance, and Gaussian Law Pushforward -/

section MeanAndCovariance

/-- Closed-loop concatenated state mean $\mu_{\bm{x}} = \mathbf{G}_0 \mu_0 +
\mathbf{G}_{\bm{u}} \bar{\bm{v}}$ (`\eqref{eq:meanX}`). -/
def closedLoopStateMean {nx nu : Type*} [Fintype nx] [DecidableEq nx] [Fintype nu]
    (A : ℕ → Matrix nx nx ℝ) (B : ℕ → Matrix nx nu ℝ)
    (N : ℕ) (μ₀ : nx → ℝ) (vBar : ℕ → nu → ℝ) : Fin (N + 1) × nx → ℝ :=
  concatStateMatrix A N *ᵥ μ₀ + concatInputMatrix A B N *ᵥ concatInputVec N vBar

/-- Unfolding identity for `closedLoopStateMean`. -/
lemma closedLoopStateMean_def {nx nu : Type*} [Fintype nx] [DecidableEq nx] [Fintype nu]
    (A : ℕ → Matrix nx nx ℝ) (B : ℕ → Matrix nx nu ℝ)
    (N : ℕ) (μ₀ : nx → ℝ) (vBar : ℕ → nu → ℝ) :
    closedLoopStateMean A B N μ₀ vBar =
      concatStateMatrix A N *ᵥ μ₀ + concatInputMatrix A B N *ᵥ concatInputVec N vBar :=
  rfl

/-- Closed-loop initial-state sensitivity matrix $\mathbf{G}_0 + \mathbf{G}_{\bm{u}}
\bm{\mathcal{H}}$. -/
def closedLoopStateInitGain {nx nu : Type*} [Fintype nx] [DecidableEq nx] [Fintype nu]
    (A : ℕ → Matrix nx nx ℝ) (B : ℕ → Matrix nx nu ℝ)
    (N : ℕ) (H : ℕ → Matrix nu nx ℝ) : Matrix (Fin (N + 1) × nx) nx ℝ :=
  concatStateMatrix A N + concatInputMatrix A B N * feedbackInitGainMatrix N H

/-- Unfolding identity for `closedLoopStateInitGain`. -/
lemma closedLoopStateInitGain_def {nx nu : Type*} [Fintype nx] [DecidableEq nx] [Fintype nu]
    (A : ℕ → Matrix nx nx ℝ) (B : ℕ → Matrix nx nu ℝ)
    (N : ℕ) (H : ℕ → Matrix nu nx ℝ) :
    closedLoopStateInitGain A B N H =
      concatStateMatrix A N + concatInputMatrix A B N * feedbackInitGainMatrix N H :=
  rfl

/-- Closed-loop disturbance sensitivity matrix $\mathbf{G}_{\bm{w}} + \mathbf{G}_{\bm{u}}
\bm{\mathcal{K}}$. -/
def closedLoopStateNoiseGain {nx nu : Type*} [Fintype nx] [DecidableEq nx] [Fintype nu]
    (A : ℕ → Matrix nx nx ℝ) (B : ℕ → Matrix nx nu ℝ)
    (N : ℕ) (K : ℕ → Matrix nu nx ℝ) : Matrix (Fin (N + 1) × nx) (Fin N × nx) ℝ :=
  concatNoiseMatrix A N + concatInputMatrix A B N * feedbackNoiseGainMatrix N K

/-- Unfolding identity for `closedLoopStateNoiseGain`. -/
lemma closedLoopStateNoiseGain_def {nx nu : Type*} [Fintype nx] [DecidableEq nx] [Fintype nu]
    (A : ℕ → Matrix nx nx ℝ) (B : ℕ → Matrix nx nu ℝ)
    (N : ℕ) (K : ℕ → Matrix nu nx ℝ) :
    closedLoopStateNoiseGain A B N K =
      concatNoiseMatrix A N + concatInputMatrix A B N * feedbackNoiseGainMatrix N K :=
  rfl

/-- Closed-loop concatenated state covariance matrix (`\eqref{eq:covX}`):
$\mathrm{var}_{\bm{x}} = (\mathbf{G}_0 + \mathbf{G}_{\bm{u}} \bm{\mathcal{H}}) \Sigma_0
(\mathbf{G}_0 + \mathbf{G}_{\bm{u}} \bm{\mathcal{H}})^{\mathrm{T}} +
(\mathbf{G}_{\bm{w}} + \mathbf{G}_{\bm{u}} \bm{\mathcal{K}}) \mathbf{W}
(\mathbf{G}_{\bm{w}} + \mathbf{G}_{\bm{u}} \bm{\mathcal{K}})^{\mathrm{T}}$. -/
def closedLoopStateCov {nx nu : Type*} [Fintype nx] [DecidableEq nx] [Fintype nu]
    (A : ℕ → Matrix nx nx ℝ) (B : ℕ → Matrix nx nu ℝ)
    (N : ℕ) (Sigma₀ : Matrix nx nx ℝ) (W : ℕ → Matrix nx nx ℝ)
    (H : ℕ → Matrix nu nx ℝ) (K : ℕ → Matrix nu nx ℝ) :
    Matrix (Fin (N + 1) × nx) (Fin (N + 1) × nx) ℝ :=
  closedLoopStateInitGain A B N H * Sigma₀ * (closedLoopStateInitGain A B N H)ᵀ +
    closedLoopStateNoiseGain A B N K * blockDiagMatrix (fun k : Fin N ↦ W k) *
      (closedLoopStateNoiseGain A B N K)ᵀ

/-- Unfolding identity for `closedLoopStateCov`. -/
lemma closedLoopStateCov_def {nx nu : Type*} [Fintype nx] [DecidableEq nx] [Fintype nu]
    (A : ℕ → Matrix nx nx ℝ) (B : ℕ → Matrix nx nu ℝ)
    (N : ℕ) (Sigma₀ : Matrix nx nx ℝ) (W : ℕ → Matrix nx nx ℝ)
    (H : ℕ → Matrix nu nx ℝ) (K : ℕ → Matrix nu nx ℝ) :
    closedLoopStateCov A B N Sigma₀ W H K =
      closedLoopStateInitGain A B N H * Sigma₀ * (closedLoopStateInitGain A B N H)ᵀ +
        closedLoopStateNoiseGain A B N K * blockDiagMatrix (fun k : Fin N ↦ W k) *
          (closedLoopStateNoiseGain A B N K)ᵀ :=
  rfl

/-- Closed-loop concatenated input mean $\mu_{\bm{v}} = \bar{\bm{v}}$ (`\eqref{eq:meanV}`). -/
def closedLoopInputMean {nu : Type*} (N : ℕ) (vBar : ℕ → nu → ℝ) : Fin N × nu → ℝ :=
  concatInputVec N vBar

/-- Unfolding identity for `closedLoopInputMean`. -/
lemma closedLoopInputMean_def {nu : Type*} (N : ℕ) (vBar : ℕ → nu → ℝ) :
    closedLoopInputMean N vBar = concatInputVec N vBar :=
  rfl

/-- Closed-loop concatenated input covariance matrix (`\eqref{eq:covV}`):
$\mathrm{var}_{\bm{v}} = \bm{\mathcal{H}} \Sigma_0 \bm{\mathcal{H}}^{\mathrm{T}} +
\bm{\mathcal{K}} \mathbf{W} \bm{\mathcal{K}}^{\mathrm{T}}$. -/
def closedLoopInputCov {nx nu : Type*} [Fintype nx]
    (N : ℕ) (Sigma₀ : Matrix nx nx ℝ) (W : ℕ → Matrix nx nx ℝ)
    (H : ℕ → Matrix nu nx ℝ) (K : ℕ → Matrix nu nx ℝ) :
    Matrix (Fin N × nu) (Fin N × nu) ℝ :=
  feedbackInitGainMatrix N H * Sigma₀ * (feedbackInitGainMatrix N H)ᵀ +
    feedbackNoiseGainMatrix N K * blockDiagMatrix (fun k : Fin N ↦ W k) *
      (feedbackNoiseGainMatrix N K)ᵀ

/-- Unfolding identity for `closedLoopInputCov`. -/
lemma closedLoopInputCov_def {nx nu : Type*} [Fintype nx]
    (N : ℕ) (Sigma₀ : Matrix nx nx ℝ) (W : ℕ → Matrix nx nx ℝ)
    (H : ℕ → Matrix nu nx ℝ) (K : ℕ → Matrix nu nx ℝ) :
    closedLoopInputCov N Sigma₀ W H K =
      feedbackInitGainMatrix N H * Sigma₀ * (feedbackInitGainMatrix N H)ᵀ +
        feedbackNoiseGainMatrix N K * blockDiagMatrix (fun k : Fin N ↦ W k) *
          (feedbackNoiseGainMatrix N K)ᵀ :=
  rfl

private lemma posSemidef_mul_mul_transpose {α β : Type*} [Finite α] [Fintype β]
    {S : Matrix β β ℝ} (hS : S.PosSemidef) (M : Matrix α β ℝ) :
    (M * S * Mᵀ).PosSemidef := by
  let := Fintype.ofFinite α
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun z ↦ ?_⟩
  · ext i j
    rw [conjTranspose_apply, Matrix.mul_apply, Matrix.mul_apply, star_trivial]
    simp only [Matrix.mul_apply, transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b1 _ ↦ Finset.sum_congr rfl fun b2 _ ↦ ?_
    have hsym : S b2 b1 = S b1 b2 := by simpa using (hS.isHermitian.apply b2 b1).symm
    rw [hsym]
    ring
  · have hquad : 0 ≤ (Mᵀ *ᵥ z) ⬝ᵥ (S *ᵥ (Mᵀ *ᵥ z)) :=
      hS.dotProduct_mulVec_nonneg (Mᵀ *ᵥ z)
    have heq : star z ⬝ᵥ ((M * S * Mᵀ) *ᵥ z) = (Mᵀ *ᵥ z) ⬝ᵥ (S *ᵥ (Mᵀ *ᵥ z)) := by
      rw [star_trivial, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    rw [heq]
    exact hquad

/-- Whenever $\Sigma_0 \succeq 0$ and $\mathbf{W}_k \succeq 0$ for all $k < N$,
`closedLoopStateCov` is symmetric positive semidefinite. -/
theorem closedLoopStateCov_posSemidef {nx nu : Type*} [Fintype nx] [DecidableEq nx] [Fintype nu]
    (A : ℕ → Matrix nx nx ℝ) (B : ℕ → Matrix nx nu ℝ)
    (N : ℕ) {Sigma₀ : Matrix nx nx ℝ} (hSigma₀ : Sigma₀.PosSemidef)
    {W : ℕ → Matrix nx nx ℝ} (hW : ∀ k < N, (W k).PosSemidef)
    (H : ℕ → Matrix nu nx ℝ) (K : ℕ → Matrix nu nx ℝ) :
    (closedLoopStateCov A B N Sigma₀ W H K).PosSemidef := by
  rw [closedLoopStateCov_def]
  exact (posSemidef_mul_mul_transpose hSigma₀ _).add
    (posSemidef_mul_mul_transpose (blockDiagMatrix_posSemidef fun k ↦ hW k k.isLt) _)

/-- Whenever $\Sigma_0 \succeq 0$ and $\mathbf{W}_k \succeq 0$ for all $k < N$,
`closedLoopInputCov` is symmetric positive semidefinite. -/
theorem closedLoopInputCov_posSemidef {nx nu : Type*} [Fintype nx] [Finite nu]
    (N : ℕ) {Sigma₀ : Matrix nx nx ℝ} (hSigma₀ : Sigma₀.PosSemidef)
    {W : ℕ → Matrix nx nx ℝ} (hW : ∀ k < N, (W k).PosSemidef)
    (H : ℕ → Matrix nu nx ℝ) (K : ℕ → Matrix nu nx ℝ) :
    (closedLoopInputCov N Sigma₀ W H K).PosSemidef := by
  let := Fintype.ofFinite nu
  rw [closedLoopInputCov_def]
  exact (posSemidef_mul_mul_transpose hSigma₀ _).add
    (posSemidef_mul_mul_transpose (blockDiagMatrix_posSemidef fun k ↦ hW k k.isLt) _)

private lemma integrable_sum {Ω ι : Type*} [MeasurableSpace Ω] {P₀ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P₀) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω
      exact Finset.sum_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum {Ω ι : Type*} [MeasurableSpace Ω] {P₀ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P₀) :
    ∫ ω, ∑ i ∈ s, f i ω ∂P₀ = ∑ i ∈ s, ∫ ω, f i ω ∂P₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω
      exact Finset.sum_insert ha
    rw [h1, integral_add (f := f a) (g := fun ω ↦ ∑ i ∈ s, f i ω)
      (hf a (Finset.mem_insert_self a s))
      (integrable_sum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      Finset.sum_insert ha, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma integral_affine_mulVec_eq {Ω α β γ : Type*} [MeasurableSpace Ω]
    {P₀ : Measure Ω} [IsProbabilityMeasure P₀] [Fintype α] [Fintype β]
    (c : γ → ℝ) (M₁ : Matrix γ α ℝ) (M₂ : Matrix γ β ℝ)
    (Z₁ : Ω → α → ℝ) (Z₂ : Ω → β → ℝ)
    (hInt₁ : ∀ a, Integrable (fun ω ↦ Z₁ ω a) P₀)
    (hInt₂ : ∀ b, Integrable (fun ω ↦ Z₂ ω b) P₀)
    (hMean₁ : ∀ a, ∫ ω, Z₁ ω a ∂P₀ = 0)
    (hMean₂ : ∀ b, ∫ ω, Z₂ ω b ∂P₀ = 0) (i : γ) :
    ∫ ω, (c + M₁ *ᵥ Z₁ ω + M₂ *ᵥ Z₂ ω) i ∂P₀ = c i := by
  have h1 : Integrable (fun ω ↦ (M₁ *ᵥ Z₁ ω) i) P₀ := by
    simp only [mulVec, dotProduct]
    exact integrable_sum _ fun a _ ↦ (hInt₁ a).const_mul (M₁ i a)
  have h2 : Integrable (fun ω ↦ (M₂ *ᵥ Z₂ ω) i) P₀ := by
    simp only [mulVec, dotProduct]
    exact integrable_sum _ fun b _ ↦ (hInt₂ b).const_mul (M₂ i b)
  simp only [Pi.add_apply]
  rw [integral_add
      (f := fun ω ↦ c i + (M₁ *ᵥ Z₁ ω) i) (g := fun ω ↦ (M₂ *ᵥ Z₂ ω) i)
      ((integrable_const (c i)).add h1) h2,
    integral_add (f := fun _ ↦ c i) (g := fun ω ↦ (M₁ *ᵥ Z₁ ω) i)
      (integrable_const (c i)) h1,
    integral_const]
  have hm1 : ∫ ω, (M₁ *ᵥ Z₁ ω) i ∂P₀ = 0 := by
    simp only [mulVec, dotProduct]
    rw [integral_sum _ fun a _ ↦ (hInt₁ a).const_mul (M₁ i a)]
    simp [integral_const_mul, hMean₁]
  have hm2 : ∫ ω, (M₂ *ᵥ Z₂ ω) i ∂P₀ = 0 := by
    simp only [mulVec, dotProduct]
    rw [integral_sum _ fun b _ ↦ (hInt₂ b).const_mul (M₂ i b)]
    simp [integral_const_mul, hMean₂]
  simp [hm1, hm2]

private lemma integral_outer_affine_mulVec_eq {Ω α β γ : Type*} [MeasurableSpace Ω]
    {P₀ : Measure Ω} [Fintype α] [Fintype β]
    (M₁ : Matrix γ α ℝ) (M₂ : Matrix γ β ℝ)
    (Z₁ : Ω → α → ℝ) (Z₂ : Ω → β → ℝ)
    (Sigma₁ : Matrix α α ℝ) (Sigma₂ : Matrix β β ℝ)
    (hInt₁₁ : ∀ a₁ a₂, Integrable (fun ω ↦ Z₁ ω a₁ * Z₁ ω a₂) P₀)
    (hInt₂₂ : ∀ b₁ b₂, Integrable (fun ω ↦ Z₂ ω b₁ * Z₂ ω b₂) P₀)
    (hInt₁₂ : ∀ a b, Integrable (fun ω ↦ Z₁ ω a * Z₂ ω b) P₀)
    (hCov₁ : ∀ a₁ a₂, ∫ ω, Z₁ ω a₁ * Z₁ ω a₂ ∂P₀ = Sigma₁ a₁ a₂)
    (hCov₂ : ∀ b₁ b₂, ∫ ω, Z₂ ω b₁ * Z₂ ω b₂ ∂P₀ = Sigma₂ b₁ b₂)
    (hCross : ∀ a b, ∫ ω, Z₁ ω a * Z₂ ω b ∂P₀ = 0) (i j : γ) :
    ∫ ω, (M₁ *ᵥ Z₁ ω + M₂ *ᵥ Z₂ ω) i * (M₁ *ᵥ Z₁ ω + M₂ *ᵥ Z₂ ω) j ∂P₀ =
      (M₁ * Sigma₁ * M₁ᵀ + M₂ * Sigma₂ * M₂ᵀ) i j := by
  rw [Matrix.add_apply]
  have hintA : Integrable (fun ω ↦ (M₁ *ᵥ Z₁ ω) i * (M₁ *ᵥ Z₁ ω) j) P₀ := by
    simp only [mulVec, dotProduct, Finset.sum_mul]
    simp only [Finset.mul_sum]
    refine integrable_sum _ fun a₁ _ ↦ integrable_sum _ fun a₂ _ ↦ ?_
    exact ((hInt₁₁ a₁ a₂).const_mul (M₁ i a₁ * M₁ j a₂)).congr
      (ae_of_all _ fun ω ↦ by ring)
  have hintB : Integrable (fun ω ↦ (M₁ *ᵥ Z₁ ω) i * (M₂ *ᵥ Z₂ ω) j) P₀ := by
    simp only [mulVec, dotProduct, Finset.sum_mul]
    simp only [Finset.mul_sum]
    refine integrable_sum _ fun a _ ↦ integrable_sum _ fun b _ ↦ ?_
    exact ((hInt₁₂ a b).const_mul (M₁ i a * M₂ j b)).congr
      (ae_of_all _ fun ω ↦ by ring)
  have hintC : Integrable (fun ω ↦ (M₂ *ᵥ Z₂ ω) i * (M₁ *ᵥ Z₁ ω) j) P₀ := by
    simp only [mulVec, dotProduct, Finset.sum_mul]
    simp only [Finset.mul_sum]
    refine integrable_sum _ fun b _ ↦ integrable_sum _ fun a _ ↦ ?_
    exact ((hInt₁₂ a b).const_mul (M₂ i b * M₁ j a)).congr
      (ae_of_all _ fun ω ↦ by ring)
  have hintD : Integrable (fun ω ↦ (M₂ *ᵥ Z₂ ω) i * (M₂ *ᵥ Z₂ ω) j) P₀ := by
    simp only [mulVec, dotProduct, Finset.sum_mul]
    simp only [Finset.mul_sum]
    refine integrable_sum _ fun b₁ _ ↦ integrable_sum _ fun b₂ _ ↦ ?_
    exact ((hInt₂₂ b₁ b₂).const_mul (M₂ i b₁ * M₂ j b₂)).congr
      (ae_of_all _ fun ω ↦ by ring)
  have hintAB : Integrable
      (fun ω ↦ (M₁ *ᵥ Z₁ ω) i * (M₁ *ᵥ Z₁ ω) j + (M₁ *ᵥ Z₁ ω) i * (M₂ *ᵥ Z₂ ω) j) P₀ :=
    hintA.add hintB
  have hintCD : Integrable
      (fun ω ↦ (M₂ *ᵥ Z₂ ω) i * (M₁ *ᵥ Z₁ ω) j + (M₂ *ᵥ Z₂ ω) i * (M₂ *ᵥ Z₂ ω) j) P₀ :=
    hintC.add hintD
  have hexpand :
      (fun ω ↦ (M₁ *ᵥ Z₁ ω + M₂ *ᵥ Z₂ ω) i * (M₁ *ᵥ Z₁ ω + M₂ *ᵥ Z₂ ω) j) =
      fun ω ↦ ((M₁ *ᵥ Z₁ ω) i * (M₁ *ᵥ Z₁ ω) j + (M₁ *ᵥ Z₁ ω) i * (M₂ *ᵥ Z₂ ω) j) +
        ((M₂ *ᵥ Z₂ ω) i * (M₁ *ᵥ Z₁ ω) j + (M₂ *ᵥ Z₂ ω) i * (M₂ *ᵥ Z₂ ω) j) := by
    ext ω; simp only [Pi.add_apply]; ring
  simp_rw [hexpand]
  rw [integral_add hintAB hintCD, integral_add hintA hintB, integral_add hintC hintD]
  have hvalA : ∫ ω, (M₁ *ᵥ Z₁ ω) i * (M₁ *ᵥ Z₁ ω) j ∂P₀ = (M₁ * Sigma₁ * M₁ᵀ) i j := by
    simp only [mulVec, dotProduct, Finset.sum_mul]
    simp only [Finset.mul_sum]
    rw [integral_sum _ fun a₁ _ ↦ integrable_sum _ fun a₂ _ ↦
      ((hInt₁₁ a₁ a₂).const_mul (M₁ i a₁ * M₁ j a₂)).congr (ae_of_all _ fun ω ↦ by ring)]
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
    rw [integral_sum _ fun a₂ _ ↦
      ((hInt₁₁ a₁ a₂).const_mul (M₁ i a₁ * M₁ j a₂)).congr (ae_of_all _ fun ω ↦ by ring)]
    refine Finset.sum_congr rfl fun a₂ _ ↦ ?_
    have hmul : ∫ ω, M₁ i a₁ * Z₁ ω a₁ * (M₁ j a₂ * Z₁ ω a₂) ∂P₀ =
        (M₁ i a₁ * M₁ j a₂) * ∫ ω, Z₁ ω a₁ * Z₁ ω a₂ ∂P₀ := by
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun ω ↦ by ring)
    rw [hmul, hCov₁]
    ring
  have hvalB : ∫ ω, (M₁ *ᵥ Z₁ ω) i * (M₂ *ᵥ Z₂ ω) j ∂P₀ = 0 := by
    simp only [mulVec, dotProduct, Finset.sum_mul]
    simp only [Finset.mul_sum]
    rw [integral_sum _ fun a _ ↦ integrable_sum _ fun b _ ↦
      ((hInt₁₂ a b).const_mul (M₁ i a * M₂ j b)).congr (ae_of_all _ fun ω ↦ by ring)]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    rw [integral_sum _ fun b _ ↦
      ((hInt₁₂ a b).const_mul (M₁ i a * M₂ j b)).congr (ae_of_all _ fun ω ↦ by ring)]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    have hmul : ∫ ω, M₁ i a * Z₁ ω a * (M₂ j b * Z₂ ω b) ∂P₀ =
        (M₁ i a * M₂ j b) * ∫ ω, Z₁ ω a * Z₂ ω b ∂P₀ := by
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun ω ↦ by ring)
    rw [hmul, hCross, mul_zero]
  have hvalC : ∫ ω, (M₂ *ᵥ Z₂ ω) i * (M₁ *ᵥ Z₁ ω) j ∂P₀ = 0 := by
    simp only [mulVec, dotProduct, Finset.sum_mul]
    simp only [Finset.mul_sum]
    rw [integral_sum _ fun b _ ↦ integrable_sum _ fun a _ ↦
      ((hInt₁₂ a b).const_mul (M₂ i b * M₁ j a)).congr (ae_of_all _ fun ω ↦ by ring)]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    rw [integral_sum _ fun a _ ↦
      ((hInt₁₂ a b).const_mul (M₂ i b * M₁ j a)).congr (ae_of_all _ fun ω ↦ by ring)]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    have hmul : ∫ ω, M₂ i b * Z₂ ω b * (M₁ j a * Z₁ ω a) ∂P₀ =
        (M₂ i b * M₁ j a) * ∫ ω, Z₁ ω a * Z₂ ω b ∂P₀ := by
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun ω ↦ by ring)
    rw [hmul, hCross, mul_zero]
  have hvalD : ∫ ω, (M₂ *ᵥ Z₂ ω) i * (M₂ *ᵥ Z₂ ω) j ∂P₀ = (M₂ * Sigma₂ * M₂ᵀ) i j := by
    simp only [mulVec, dotProduct, Finset.sum_mul]
    simp only [Finset.mul_sum]
    rw [integral_sum _ fun b₁ _ ↦ integrable_sum _ fun b₂ _ ↦
      ((hInt₂₂ b₁ b₂).const_mul (M₂ i b₁ * M₂ j b₂)).congr (ae_of_all _ fun ω ↦ by ring)]
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
    rw [integral_sum _ fun b₂ _ ↦
      ((hInt₂₂ b₁ b₂).const_mul (M₂ i b₁ * M₂ j b₂)).congr (ae_of_all _ fun ω ↦ by ring)]
    refine Finset.sum_congr rfl fun b₂ _ ↦ ?_
    have hmul : ∫ ω, M₂ i b₁ * Z₂ ω b₁ * (M₂ j b₂ * Z₂ ω b₂) ∂P₀ =
        (M₂ i b₁ * M₂ j b₂) * ∫ ω, Z₂ ω b₁ * Z₂ ω b₂ ∂P₀ := by
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun ω ↦ by ring)
    rw [hmul, hCov₂]
    ring
  rw [hvalA, hvalB, hvalC, hvalD]
  ring

/-- Expectation identity `\eqref{eq:meanX}` for the closed-loop concatenated state trajectory
under disturbance feedback control. -/
theorem integral_closedLoopConcatState_eq {Ω nx nu : Type*} [MeasurableSpace Ω]
    {P₀ : Measure Ω} [IsProbabilityMeasure P₀] [Fintype nx] [DecidableEq nx] [Fintype nu]
    (A : ℕ → Matrix nx nx ℝ) (B : ℕ → Matrix nx nu ℝ)
    (N : ℕ) (vBar : ℕ → nu → ℝ) (H : ℕ → Matrix nu nx ℝ) (K : ℕ → Matrix nu nx ℝ)
    (μ₀ : nx → ℝ) (X₀ : Ω → nx → ℝ) (Wproc : ℕ → Ω → nx → ℝ)
    (hIntX₀ : ∀ i, Integrable (fun ω ↦ X₀ ω i - μ₀ i) P₀)
    (hIntW : ∀ k : Fin N, ∀ i, Integrable (fun ω ↦ Wproc k ω i) P₀)
    (hMeanX₀ : ∀ i, ∫ ω, (X₀ ω i - μ₀ i) ∂P₀ = 0)
    (hMeanW : ∀ k : Fin N, ∀ i, ∫ ω, Wproc k ω i ∂P₀ = 0)
    (p : Fin (N + 1) × nx) :
    ∫ ω, concatStateVec N
      (stochLinearTrajectory A B (X₀ ω)
        (disturbanceFeedbackControl vBar H K μ₀ (X₀ ω) (fun k ↦ Wproc k ω))
        (fun k ↦ Wproc k ω)) p ∂P₀ =
      closedLoopStateMean A B N μ₀ vBar p := by
  simp_rw [closedLoopConcatState_eq]
  exact integral_affine_mulVec_eq (closedLoopStateMean A B N μ₀ vBar)
    (closedLoopStateInitGain A B N H) (closedLoopStateNoiseGain A B N K)
    (fun ω ↦ X₀ ω - μ₀) (fun ω ↦ concatInputVec N (fun k ↦ Wproc k ω))
    hIntX₀ (fun q ↦ hIntW q.1 q.2) hMeanX₀ (fun q ↦ hMeanW q.1 q.2) p

/-- Covariance identity `\eqref{eq:covX}` for the closed-loop concatenated state trajectory
under disturbance feedback control. -/
theorem covMatrix_closedLoopConcatState_eq {Ω nx nu : Type*} [MeasurableSpace Ω]
    {P₀ : Measure Ω} [Fintype nx] [DecidableEq nx] [Fintype nu]
    (A : ℕ → Matrix nx nx ℝ) (B : ℕ → Matrix nx nu ℝ)
    (N : ℕ) (vBar : ℕ → nu → ℝ) (H : ℕ → Matrix nu nx ℝ) (K : ℕ → Matrix nu nx ℝ)
    (μ₀ : nx → ℝ) (Sigma₀ : Matrix nx nx ℝ) (Wcov : ℕ → Matrix nx nx ℝ)
    (X₀ : Ω → nx → ℝ) (Wproc : ℕ → Ω → nx → ℝ)
    (hIntX₀ : ∀ i j, Integrable (fun ω ↦ (X₀ ω i - μ₀ i) * (X₀ ω j - μ₀ j)) P₀)
    (hIntWW : ∀ (k₁ k₂ : Fin N) i j, Integrable (fun ω ↦ Wproc k₁ ω i * Wproc k₂ ω j) P₀)
    (hIntXW : ∀ (k : Fin N) i j, Integrable (fun ω ↦ (X₀ ω i - μ₀ i) * Wproc k ω j) P₀)
    (hCovX₀ : ∀ i j, ∫ ω, (X₀ ω i - μ₀ i) * (X₀ ω j - μ₀ j) ∂P₀ = Sigma₀ i j)
    (hCovWW : ∀ (k₁ k₂ : Fin N) i j,
      ∫ ω, Wproc k₁ ω i * Wproc k₂ ω j ∂P₀ = if k₁ = k₂ then Wcov k₁ i j else 0)
    (hCross : ∀ (k : Fin N) i j, ∫ ω, (X₀ ω i - μ₀ i) * Wproc k ω j ∂P₀ = 0)
    (p q : Fin (N + 1) × nx) :
    ∫ ω,
      (concatStateVec N
        (stochLinearTrajectory A B (X₀ ω)
          (disturbanceFeedbackControl vBar H K μ₀ (X₀ ω) (fun k ↦ Wproc k ω))
          (fun k ↦ Wproc k ω)) p - closedLoopStateMean A B N μ₀ vBar p) *
      (concatStateVec N
        (stochLinearTrajectory A B (X₀ ω)
          (disturbanceFeedbackControl vBar H K μ₀ (X₀ ω) (fun k ↦ Wproc k ω))
          (fun k ↦ Wproc k ω)) q - closedLoopStateMean A B N μ₀ vBar q) ∂P₀ =
      closedLoopStateCov A B N Sigma₀ Wcov H K p q := by
  have hdev : ∀ ω r,
      concatStateVec N
        (stochLinearTrajectory A B (X₀ ω)
          (disturbanceFeedbackControl vBar H K μ₀ (X₀ ω) (fun k ↦ Wproc k ω))
          (fun k ↦ Wproc k ω)) r - closedLoopStateMean A B N μ₀ vBar r =
        (closedLoopStateInitGain A B N H *ᵥ (X₀ ω - μ₀) +
          closedLoopStateNoiseGain A B N K *ᵥ
            concatInputVec N (fun k ↦ Wproc k ω)) r := by
    intro ω r
    rw [closedLoopConcatState_eq]
    simp [closedLoopStateMean_def, closedLoopStateInitGain_def, closedLoopStateNoiseGain_def,
      sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
  simp_rw [hdev]
  exact integral_outer_affine_mulVec_eq
    (closedLoopStateInitGain A B N H) (closedLoopStateNoiseGain A B N K)
    (fun ω ↦ X₀ ω - μ₀) (fun ω ↦ concatInputVec N (fun k ↦ Wproc k ω))
    Sigma₀ (blockDiagMatrix fun k : Fin N ↦ Wcov k)
    hIntX₀ (fun b₁ b₂ ↦ hIntWW b₁.1 b₂.1 b₁.2 b₂.2)
    (fun a b ↦ hIntXW b.1 a b.2) hCovX₀
    (fun b₁ b₂ ↦ by
      simp only [concatInputVec_apply, blockDiagMatrix_apply]
      rw [hCovWW b₁.1 b₂.1 b₁.2 b₂.2])
    (fun a b ↦ hCross b.1 a b.2) p q

/-- Expectation identity `\eqref{eq:meanV}` for the closed-loop concatenated control input
under disturbance feedback control. -/
theorem integral_closedLoopConcatInput_eq {Ω nx nu : Type*} [MeasurableSpace Ω]
    {P₀ : Measure Ω} [IsProbabilityMeasure P₀] [Fintype nx]
    (N : ℕ) (vBar : ℕ → nu → ℝ) (H : ℕ → Matrix nu nx ℝ) (K : ℕ → Matrix nu nx ℝ)
    (μ₀ : nx → ℝ) (X₀ : Ω → nx → ℝ) (Wproc : ℕ → Ω → nx → ℝ)
    (hIntX₀ : ∀ i, Integrable (fun ω ↦ X₀ ω i - μ₀ i) P₀)
    (hIntW : ∀ k : Fin N, ∀ i, Integrable (fun ω ↦ Wproc k ω i) P₀)
    (hMeanX₀ : ∀ i, ∫ ω, (X₀ ω i - μ₀ i) ∂P₀ = 0)
    (hMeanW : ∀ k : Fin N, ∀ i, ∫ ω, Wproc k ω i ∂P₀ = 0)
    (p : Fin N × nu) :
    ∫ ω, concatInputVec N
      (disturbanceFeedbackControl vBar H K μ₀ (X₀ ω) (fun k ↦ Wproc k ω)) p ∂P₀ =
      closedLoopInputMean N vBar p := by
  simp_rw [concatInputVec_disturbanceFeedbackControl_eq]
  exact integral_affine_mulVec_eq (closedLoopInputMean N vBar)
    (feedbackInitGainMatrix N H) (feedbackNoiseGainMatrix N K)
    (fun ω ↦ X₀ ω - μ₀) (fun ω ↦ concatInputVec N (fun k ↦ Wproc k ω))
    hIntX₀ (fun q ↦ hIntW q.1 q.2) hMeanX₀ (fun q ↦ hMeanW q.1 q.2) p

/-- Covariance identity `\eqref{eq:covV}` for the closed-loop concatenated control input
under disturbance feedback control. -/
theorem covMatrix_closedLoopConcatInput_eq {Ω nx nu : Type*} [MeasurableSpace Ω]
    {P₀ : Measure Ω} [Fintype nx]
    (N : ℕ) (vBar : ℕ → nu → ℝ) (H : ℕ → Matrix nu nx ℝ) (K : ℕ → Matrix nu nx ℝ)
    (μ₀ : nx → ℝ) (Sigma₀ : Matrix nx nx ℝ) (Wcov : ℕ → Matrix nx nx ℝ)
    (X₀ : Ω → nx → ℝ) (Wproc : ℕ → Ω → nx → ℝ)
    (hIntX₀ : ∀ i j, Integrable (fun ω ↦ (X₀ ω i - μ₀ i) * (X₀ ω j - μ₀ j)) P₀)
    (hIntWW : ∀ (k₁ k₂ : Fin N) i j, Integrable (fun ω ↦ Wproc k₁ ω i * Wproc k₂ ω j) P₀)
    (hIntXW : ∀ (k : Fin N) i j, Integrable (fun ω ↦ (X₀ ω i - μ₀ i) * Wproc k ω j) P₀)
    (hCovX₀ : ∀ i j, ∫ ω, (X₀ ω i - μ₀ i) * (X₀ ω j - μ₀ j) ∂P₀ = Sigma₀ i j)
    (hCovWW : ∀ (k₁ k₂ : Fin N) i j,
      ∫ ω, Wproc k₁ ω i * Wproc k₂ ω j ∂P₀ = if k₁ = k₂ then Wcov k₁ i j else 0)
    (hCross : ∀ (k : Fin N) i j, ∫ ω, (X₀ ω i - μ₀ i) * Wproc k ω j ∂P₀ = 0)
    (p q : Fin N × nu) :
    ∫ ω,
      (concatInputVec N
        (disturbanceFeedbackControl vBar H K μ₀ (X₀ ω) (fun k ↦ Wproc k ω)) p -
          closedLoopInputMean N vBar p) *
      (concatInputVec N
        (disturbanceFeedbackControl vBar H K μ₀ (X₀ ω) (fun k ↦ Wproc k ω)) q -
          closedLoopInputMean N vBar q) ∂P₀ =
      closedLoopInputCov N Sigma₀ Wcov H K p q := by
  have hdev : ∀ ω r,
      concatInputVec N
        (disturbanceFeedbackControl vBar H K μ₀ (X₀ ω) (fun k ↦ Wproc k ω)) r -
          closedLoopInputMean N vBar r =
        (feedbackInitGainMatrix N H *ᵥ (X₀ ω - μ₀) +
          feedbackNoiseGainMatrix N K *ᵥ
            concatInputVec N (fun k ↦ Wproc k ω)) r := by
    intro ω r
    rw [concatInputVec_disturbanceFeedbackControl_eq]
    simp [closedLoopInputMean_def, sub_eq_add_neg, add_left_comm, add_comm]
  simp_rw [hdev]
  exact integral_outer_affine_mulVec_eq
    (feedbackInitGainMatrix N H) (feedbackNoiseGainMatrix N K)
    (fun ω ↦ X₀ ω - μ₀) (fun ω ↦ concatInputVec N (fun k ↦ Wproc k ω))
    Sigma₀ (blockDiagMatrix fun k : Fin N ↦ Wcov k)
    hIntX₀ (fun b₁ b₂ ↦ hIntWW b₁.1 b₂.1 b₁.2 b₂.2)
    (fun a b ↦ hIntXW b.1 a b.2) hCovX₀
    (fun b₁ b₂ ↦ by
      simp only [concatInputVec_apply, blockDiagMatrix_apply]
      rw [hCovWW b₁.1 b₂.1 b₁.2 b₂.2])
    (fun a b ↦ hCross b.1 a b.2) p q

private lemma hasLaw_comp_continuous {Ω E F : Type*} [MeasurableSpace Ω]
    [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace F] [MeasurableSpace F] [BorelSpace F]
    {P : Measure Ω} {X : Ω → E} {μ : Measure E} (hX : HasLaw X μ P)
    {f : E → F} (hf : Continuous f) :
    HasLaw (f ∘ X) (μ.map f) P where
  aemeasurable := hf.measurable.aemeasurable.comp_aemeasurable hX.aemeasurable
  map_eq := by
    rw [← AEMeasurable.map_map_of_aemeasurable hf.measurable.aemeasurable hX.aemeasurable,
      hX.map_eq]

/-- Affine pushforward of a multivariate Gaussian law `multivariateGaussian μ S` under
`x ↦ c + M.toEuclideanLin x`. -/
theorem map_affine_multivariateGaussian {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β]
    (μ : EuclideanSpace ℝ α) {S : Matrix α α ℝ} (hS : S.PosSemidef)
    (c : EuclideanSpace ℝ β) (M : Matrix β α ℝ) :
    (multivariateGaussian μ S).map (fun x ↦ c + M.toEuclideanLin x) =
      multivariateGaussian (c + M.toEuclideanLin μ) (M * S * Mᵀ) := by
  have hMSM : (M * S * Mᵀ).PosSemidef := posSemidef_mul_mul_transpose hS M
  let L : EuclideanSpace ℝ α →L[ℝ] EuclideanSpace ℝ β :=
    M.toEuclideanLin.toContinuousLinearMap
  have haff : (fun x : EuclideanSpace ℝ α ↦ c + M.toEuclideanLin x) =
      (fun y : EuclideanSpace ℝ β ↦ c + y) ∘ L := rfl
  have hmeas : Measurable (fun x : EuclideanSpace ℝ α ↦ c + M.toEuclideanLin x) := by fun_prop
  have hG : IsGaussian ((multivariateGaussian μ S).map (fun x ↦ c + M.toEuclideanLin x)) := by
    rw [haff, ← Measure.map_map (measurable_const_add c) L.measurable]
    infer_instance
  apply IsGaussian.ext
  · simp only [id_eq, integral_id_multivariateGaussian]
    rw [integral_map hmeas.aemeasurable (by fun_prop)]
    have hLint : Integrable (fun x ↦ L x) (multivariateGaussian μ S) :=
      L.integrable_comp
        (ProbabilityTheory.IsGaussian.integrable_id (μ := multivariateGaussian μ S))
    change ∫ x, (c + L x) ∂multivariateGaussian μ S = c + L μ
    rw [integral_add (integrable_const c) hLint, integral_const,
      ContinuousLinearMap.integral_comp_id_comm
        (ProbabilityTheory.IsGaussian.integrable_id (μ := multivariateGaussian μ S)) L,
      integral_id_multivariateGaussian]
    simp
  · ext u v
    rw [covarianceBilin_multivariateGaussian hMSM]
    rw [haff, ← Measure.map_map (measurable_const_add c) L.measurable,
      covarianceBilin_map_const_add,
      covarianceBilin_map
        (ProbabilityTheory.IsGaussian.memLp_two_id (μ := multivariateGaussian μ S)) L,
      covarianceBilin_multivariateGaussian hS]
    have hadj : ∀ w : EuclideanSpace ℝ β,
        ((ContinuousLinearMap.adjoint L) w).ofLp = Mᵀ *ᵥ w.ofLp := by
      intro w
      ext i
      have h1 := ContinuousLinearMap.adjoint_inner_right L (WithLp.toLp 2 (Pi.single i 1)) w
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct] at h1
      simp only [L, LinearMap.coe_toContinuousLinearMap', Matrix.ofLp_toLpLin,
        Matrix.toLin'_apply, star_trivial, dotProduct,
        Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte] at h1
      rw [h1]
      simp [mulVec, dotProduct, transpose_apply, Pi.single_apply, Finset.sum_ite_eq', mul_comm]
    rw [hadj u, hadj v]
    calc
      (Mᵀ *ᵥ u.ofLp) ⬝ᵥ (S *ᵥ (Mᵀ *ᵥ v.ofLp))
          = (u.ofLp ᵥ* M) ⬝ᵥ (S *ᵥ (Mᵀ *ᵥ v.ofLp)) := by rw [Matrix.mulVec_transpose]
      _ = u.ofLp ⬝ᵥ (M *ᵥ (S *ᵥ (Mᵀ *ᵥ v.ofLp))) :=
          (Matrix.dotProduct_mulVec u.ofLp M (S *ᵥ (Mᵀ *ᵥ v.ofLp))).symm
      _ = u.ofLp ⬝ᵥ (M * S * Mᵀ) *ᵥ v.ofLp := by
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

/-- When the joint initial-state deviation and disturbance vector has multivariate Gaussian law
$\mathcal{N}(0, \mathrm{bdiag}(\Sigma_0, \mathbf{W}))$, the closed-loop concatenated state vector
has multivariate Gaussian law $\mathcal{N}(\mu_{\bm{x}}, \mathrm{var}_{\bm{x}})$. -/
theorem hasLaw_closedLoopConcatState_multivariateGaussian {Ω nx nu : Type*} [MeasurableSpace Ω]
    {P₀ : Measure Ω} [Fintype nx] [DecidableEq nx] [Fintype nu]
    (A : ℕ → Matrix nx nx ℝ) (B : ℕ → Matrix nx nu ℝ)
    (N : ℕ) (vBar : ℕ → nu → ℝ) (H : ℕ → Matrix nu nx ℝ) (K : ℕ → Matrix nu nx ℝ)
    (μ₀ : nx → ℝ) {Sigma₀ : Matrix nx nx ℝ} (hSigma₀ : Sigma₀.PosSemidef)
    {Wcov : ℕ → Matrix nx nx ℝ} (hW : ∀ k < N, (Wcov k).PosSemidef)
    (X₀ : Ω → nx → ℝ) (Wproc : ℕ → Ω → nx → ℝ)
    (hJoint : HasLaw
      (fun ω ↦ WithLp.toLp 2
        (Sum.elim (X₀ ω - μ₀) (concatInputVec N (fun k ↦ Wproc k ω))))
      (multivariateGaussian 0
        (Matrix.fromBlocks Sigma₀ 0 0 (blockDiagMatrix fun k : Fin N ↦ Wcov k))) P₀) :
    HasLaw
      (fun ω ↦ WithLp.toLp 2
        (concatStateVec N
          (stochLinearTrajectory A B (X₀ ω)
            (disturbanceFeedbackControl vBar H K μ₀ (X₀ ω) (fun k ↦ Wproc k ω))
            (fun k ↦ Wproc k ω))))
      (multivariateGaussian
        (WithLp.toLp 2 (closedLoopStateMean A B N μ₀ vBar))
        (closedLoopStateCov A B N Sigma₀ Wcov H K)) P₀ := by
  let M : Matrix (Fin (N + 1) × nx) (nx ⊕ (Fin N × nx)) ℝ :=
    concatColsMatrix (closedLoopStateInitGain A B N H) (closedLoopStateNoiseGain A B N K)
  let c : EuclideanSpace ℝ (Fin (N + 1) × nx) :=
    WithLp.toLp 2 (closedLoopStateMean A B N μ₀ vBar)
  have hS : (Matrix.fromBlocks Sigma₀ 0 0 (blockDiagMatrix fun k : Fin N ↦ Wcov k)).PosSemidef :=
    fromBlocks_zero_zero_posSemidef hSigma₀ (blockDiagMatrix_posSemidef fun k ↦ hW k k.isLt)
  have hcov :
      M * Matrix.fromBlocks Sigma₀ 0 0 (blockDiagMatrix fun k : Fin N ↦ Wcov k) * Mᵀ =
        closedLoopStateCov A B N Sigma₀ Wcov H K := by
    simp only [M, concatColsMatrix_mul_fromBlocks_mul_transpose, closedLoopStateCov_def]
  have hfun :
      (fun ω ↦ WithLp.toLp 2
        (concatStateVec N
          (stochLinearTrajectory A B (X₀ ω)
            (disturbanceFeedbackControl vBar H K μ₀ (X₀ ω) (fun k ↦ Wproc k ω))
            (fun k ↦ Wproc k ω)))) =
      (fun x ↦ c + M.toEuclideanLin x) ∘
        (fun ω ↦ WithLp.toLp 2
          (Sum.elim (X₀ ω - μ₀) (concatInputVec N (fun k ↦ Wproc k ω)))) := by
    ext ω i
    simp only [Function.comp_apply, c, M, WithLp.ofLp_add,
      Matrix.ofLp_toLpLin, Matrix.toLin'_apply, concatColsMatrix_mulVec, closedLoopConcatState_eq,
      closedLoopStateMean_def, closedLoopStateInitGain_def, closedLoopStateNoiseGain_def,
      Pi.add_apply]
    ring
  rw [hfun]
  have hmap := hasLaw_comp_continuous hJoint
    (by fun_prop : Continuous fun x : EuclideanSpace ℝ (nx ⊕ (Fin N × nx)) ↦ c + M.toEuclideanLin x)
  rwa [map_affine_multivariateGaussian 0 hS c M, map_zero, add_zero, hcov] at hmap

/-- Under the hypotheses of `hasLaw_closedLoopConcatState_multivariateGaussian`, the stage
position $p_\ell = \mathbf{P}_\ell \bm{x}$ has multivariate Gaussian law
$\mathcal{N}(\mathbf{P}_\ell \mu_{\bm{x}}, \mathbf{P}_\ell \mathrm{var}_{\bm{x}}
\mathbf{P}_\ell^{\mathrm{T}})$. -/
theorem hasLaw_closedLoopStagePosition_multivariateGaussian {Ω nx nu np : Type*}
    [MeasurableSpace Ω] {P₀ : Measure Ω} [Fintype nx] [DecidableEq nx] [Fintype nu]
    [Fintype np] [DecidableEq np]
    (A : ℕ → Matrix nx nx ℝ) (B : ℕ → Matrix nx nu ℝ)
    (posMat : Matrix np nx ℝ) (N : ℕ) (ℓ : Fin (N + 1))
    (vBar : ℕ → nu → ℝ) (H : ℕ → Matrix nu nx ℝ) (K : ℕ → Matrix nu nx ℝ)
    (μ₀ : nx → ℝ) {Sigma₀ : Matrix nx nx ℝ} (hSigma₀ : Sigma₀.PosSemidef)
    {Wcov : ℕ → Matrix nx nx ℝ} (hW : ∀ k < N, (Wcov k).PosSemidef)
    (X₀ : Ω → nx → ℝ) (Wproc : ℕ → Ω → nx → ℝ)
    (hJoint : HasLaw
      (fun ω ↦ WithLp.toLp 2
        (Sum.elim (X₀ ω - μ₀) (concatInputVec N (fun k ↦ Wproc k ω))))
      (multivariateGaussian 0
        (Matrix.fromBlocks Sigma₀ 0 0 (blockDiagMatrix fun k : Fin N ↦ Wcov k))) P₀) :
    HasLaw
      (fun ω ↦ WithLp.toLp 2
        (posMat *ᵥ stochLinearTrajectory A B (X₀ ω)
          (disturbanceFeedbackControl vBar H K μ₀ (X₀ ω) (fun k ↦ Wproc k ω))
          (fun k ↦ Wproc k ω) ℓ))
      (multivariateGaussian
        (WithLp.toLp 2 (positionBlockSelector N posMat ℓ *ᵥ closedLoopStateMean A B N μ₀ vBar))
        (positionBlockSelector N posMat ℓ * closedLoopStateCov A B N Sigma₀ Wcov H K *
          (positionBlockSelector N posMat ℓ)ᵀ)) P₀ := by
  have hstate := hasLaw_closedLoopConcatState_multivariateGaussian A B N vBar H K μ₀ hSigma₀ hW
    X₀ Wproc hJoint
  have hcov : (closedLoopStateCov A B N Sigma₀ Wcov H K).PosSemidef :=
    closedLoopStateCov_posSemidef A B N hSigma₀ hW H K
  have hfun :
      (fun ω ↦ WithLp.toLp 2
        (posMat *ᵥ stochLinearTrajectory A B (X₀ ω)
          (disturbanceFeedbackControl vBar H K μ₀ (X₀ ω) (fun k ↦ Wproc k ω))
          (fun k ↦ Wproc k ω) ℓ)) =
      (fun z ↦ (0 : EuclideanSpace ℝ np) + (positionBlockSelector N posMat ℓ).toEuclideanLin z) ∘
        (fun ω ↦ WithLp.toLp 2
          (concatStateVec N
            (stochLinearTrajectory A B (X₀ ω)
              (disturbanceFeedbackControl vBar H K μ₀ (X₀ ω) (fun k ↦ Wproc k ω))
              (fun k ↦ Wproc k ω)))) := by
    ext ω i
    simp [Matrix.toLin'_apply]
  rw [hfun]
  have hmap := hasLaw_comp_continuous hstate
    (by fun_prop : Continuous fun z : EuclideanSpace ℝ (Fin (N + 1) × nx) ↦
      (0 : EuclideanSpace ℝ np) + (positionBlockSelector N posMat ℓ).toEuclideanLin z)
  rw [map_affine_multivariateGaussian _ hcov _ _, zero_add] at hmap
  convert hmap using 2
  ext i
  simp [Matrix.toLin'_apply]

end MeanAndCovariance

end Papers.arxiv_2110_07744
