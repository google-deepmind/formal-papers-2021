module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sidak Pal Singh, Gregor Bachmann, Thomas
   Hofmann, "Analytic Insights into Structure and Rank of Neural Network Hessian Maps",
   arXiv:2106.16225 (v2), https://arxiv.org/abs/2106.16225. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import Papers.arxiv_2106_16225.HessianStructure
public import Papers.arxiv_2106_16225.Tools
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Homogeneous Activations, Unit-Network Jacobians, and Remark R2 Input Preprocessing

This module formalizes $1$-homogeneous activations (`relu`, `leakyRelu`), unit-network
superposition, block-Kronecker dataset Jacobians (Lemma 25), weighted covariance rank equivalence
(Assumptions A2 and A2'), Chuai–Tian unit-Jacobian rank bounds and exactness (Lemma 26), and
Remark R2 input-rank preprocessing for one-hidden-layer nonlinear networks from Section 7.1 and
Appendix S6.1–S6.2 of S. P. Singh, G. Bachmann, and T. Hofmann, *Analytic Insights into Structure
and Rank of Neural Network Hessian Maps* (`arXiv:2106.16225v2`) under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2106.16225».IsHomogeneousActivation`, `Papers.«arxiv-2106.16225».relu`,
  `Papers.«arxiv-2106.16225».reluDeriv`, `Papers.«arxiv-2106.16225».leakyRelu`,
  `Papers.«arxiv-2106.16225».leakyReluDeriv`, `Papers.«arxiv-2106.16225».hasDerivAt_relu`,
  `Papers.«arxiv-2106.16225».hasDerivAt_leakyRelu`,
  `Papers.«arxiv-2106.16225».differentiableAt_reluDeriv`,
  `Papers.«arxiv-2106.16225».differentiableAt_leakyReluDeriv`.
- `Papers.«arxiv-2106.16225».toNonlinearDNN`, `Papers.«arxiv-2106.16225».unitNetEval`,
  `Papers.«arxiv-2106.16225».HiddenUnitParamIdx`, `Papers.«arxiv-2106.16225».hiddenUnitParamEquiv`,
  `Papers.«arxiv-2106.16225».sampleActDerivDiag`,
  `Papers.«arxiv-2106.16225».unitDatasetJacobianTranspose`,
  `Papers.«arxiv-2106.16225».sum_unitDatasetJacobianTranspose_eq`,
  `Papers.«arxiv-2106.16225».hasFDerivAt_toNonlinearDNN_eval`.
- `Papers.«arxiv-2106.16225».rank_weightedEmpiricalCov_eq_iff`,
  `Papers.«arxiv-2106.16225».unitKroneckerFactor`,
  `Papers.«arxiv-2106.16225».rank_unitDatasetJacobianTranspose_eq`,
  `Papers.«arxiv-2106.16225».rank_unitDatasetJacobianTranspose_of_ne_zero`,
  `Papers.«arxiv-2106.16225».rank_unitDatasetJacobianTranspose_le`,
  `Papers.«arxiv-2106.16225».exists_counterexample_lemma_26_zero_unit_weight`.
- `Papers.«arxiv-2106.16225».nonlinPreprocessParamMatrix`,
  `Papers.«arxiv-2106.16225».rank_datasetJacobian_toNonlinearDNN_preprocess_eq`,
  `Papers.«arxiv-2106.16225».rank_unitDatasetJacobianTranspose_preprocess_eq`,
  `Papers.«arxiv-2106.16225».exists_fullColRank_factorization`.

## Source correspondence

- Section 7.1 (`\label{sec:relu-bound}`, `main.tex:488-508`) and Appendix S6.1–S6.2
  (`\label{supp:relu-rank}`, `supplementary.tex:1109-1245`):
  - Homogeneous activations (`main.tex:508, 514`, `supplementary.tex:1135, 1159, 1277`):
    `IsHomogeneousActivation`, `relu`, `reluDeriv`, `leakyRelu`, `leakyReluDeriv`,
    `isHomogeneousActivation_relu`, `isHomogeneousActivation_leakyRelu`, `hasDerivAt_relu`,
    `hasDerivAt_leakyRelu`, `differentiableAt_reluDeriv`, `differentiableAt_leakyReluDeriv`.
  - Unit-network superposition, Remark R2 (`\label{remark:data}`), & Lemma 25
    (`\label{lemma:relu-jacobian-struc}`, `supplementary.tex:1114-1213`): `toNonlinearDNN`,
    `unitNetEval`, `sum_unitNetEval_eq_eval`, `HiddenUnitParamIdx`, `hiddenUnitParamEquiv`,
    `sampleActDerivDiag`, `unitDatasetJacobianTranspose`, `sum_unitDatasetJacobianTranspose_eq`,
    `hasFDerivAt_toNonlinearDNN_eval`, `nonlinPreprocessParamMatrix`,
    `rank_datasetJacobian_toNonlinearDNN_preprocess_eq`,
    `rank_unitDatasetJacobianTranspose_preprocess_eq`, `exists_fullColRank_factorization`.
  - Assumptions A2 / A2' & Lemma 26 (`\label{assump:data}`, `\label{assump:data-equiv}`,
    `\label{lemma:relu-jacobian-1}`, `supplementary.tex:1216-1245`):
    `rank_weightedEmpiricalCov_eq_iff`, `unitKroneckerFactor`, `unitActiveJacobianTranspose_eq_mul`,
    `rank_unitDatasetJacobianTranspose_eq`, `rank_unitDatasetJacobianTranspose_of_ne_zero`,
    `rank_unitDatasetJacobianTranspose_le`, `exists_counterexample_lemma_26_zero_unit_weight`.

## Formalization notes

- In Appendix S6, Lemma 26 (`\label{lemma:relu-jacobian-1}`, `supplementary.tex:1226-1245`),
  applying Lemma 1 to $A_i = \begin{pmatrix} I_r \otimes (W^2_{\bullet i})^\top \\
  (W^1_{i\bullet})^\top \otimes I_K \end{pmatrix}$ gives
  $\mathrm{rank}(A_i) = r\,\mathrm{rank}(W^2_{\bullet i}) + K\,\mathrm{rank}(W^1_{i\bullet}) -
  \mathrm{rank}(W^2_{\bullet i})\,\mathrm{rank}(W^1_{i\bullet})$, which equals $r + K - 1$ when
  $W^1_{i\bullet} \ne 0$ and $W^2_{\bullet i} \ne 0$
  (`rank_unitDatasetJacobianTranspose_of_ne_zero`) and satisfies $\le r + K - 1$ unconditionally for
  $r, K \ge 1$ (`rank_unitDatasetJacobianTranspose_le`, preserving Theorem 9 and Corollary 10).
  Maximal rank of $W^1 \in \mathbb{R}^{M \times r}$ and $W^2 \in \mathbb{R}^{K \times M}$ alone
  permits a strictly active smooth ReLU unit ($M > \max(r, K)$) with $W^1_{i\bullet} \ne 0$ and
  $W^2_{\bullet i} = 0$, giving unit-Jacobian rank $r < r + K - 1$ for $K \ge 2$
  (`exists_counterexample_lemma_26_zero_unit_weight`).
-/

@[expose] public section

namespace Papers.arxiv_2106_16225

open Matrix
open scoped Kronecker

/-! ### 1. Homogeneous activations and ReLU / Leaky-ReLU calculus -/

/-- The $1$-homogeneity relation $\sigma(z) = \sigma'(z) z$ between $\sigma$ and $\sigma'$. -/
def IsHomogeneousActivation (σ σ' : ℝ → ℝ) : Prop := ∀ z : ℝ, σ z = σ' z * z

@[simp, grind =]
theorem isHomogeneousActivation_iff {σ σ' : ℝ → ℝ} :
    IsHomogeneousActivation σ σ' ↔ ∀ z : ℝ, σ z = σ' z * z := Iff.rfl

/-- Coordinatewise $1$-homogeneous activation as diagonal multiplication
$\mathrm{diag}(\sigma'(z)) z$. -/
theorem map_eq_diagonal_mulVec_of_isHomogeneousActivation {n : Type*} [Fintype n] [DecidableEq n]
    {σ σ' : ℝ → ℝ} (hσ : IsHomogeneousActivation σ σ') (z : n → ℝ) :
    (fun i ↦ σ (z i)) = Matrix.diagonal (fun i ↦ σ' (z i)) *ᵥ z := by
  ext i; rw [hσ (z i), Matrix.mulVec_diagonal]

/-- Standard rectified linear unit $\mathrm{ReLU}(z) = \max(z, 0)$ (reusing
`NeuralNetwork.relu` from `PaperLib`). -/
abbrev relu : ℝ → ℝ := NeuralNetwork.relu

/-- Generalized derivative $\mathbf{1}_{\{z > 0\}}$ of `relu`. -/
noncomputable def reluDeriv (z : ℝ) : ℝ := if 0 < z then 1 else 0

/-- Leaky rectified linear unit $\mathrm{LeakyReLU}_\alpha(z)$. -/
noncomputable def leakyRelu (α z : ℝ) : ℝ := if 0 < z then z else α * z

/-- Generalized derivative of `leakyRelu α`. -/
noncomputable def leakyReluDeriv (α z : ℝ) : ℝ := if 0 < z then 1 else α

/-- Definitional expansion of `relu`. -/
theorem relu_def (z : ℝ) : relu z = max z 0 := rfl

/-- Definitional expansion of `reluDeriv`. -/
theorem reluDeriv_def (z : ℝ) : reluDeriv z = if 0 < z then 1 else 0 := rfl

/-- Definitional expansion of `leakyRelu`. -/
theorem leakyRelu_def (α z : ℝ) : leakyRelu α z = if 0 < z then z else α * z := rfl

/-- Definitional expansion of `leakyReluDeriv`. -/
theorem leakyReluDeriv_def (α z : ℝ) : leakyReluDeriv α z = if 0 < z then 1 else α := rfl

/-- `leakyRelu 0` coincides with `relu`. -/
theorem leakyRelu_zero : leakyRelu 0 = relu := by
  ext z; rw [leakyRelu_def, relu_def, zero_mul]
  split_ifs with h
  · exact (max_eq_left h.le).symm
  · exact (max_eq_right (le_of_not_gt h)).symm

/-- `leakyReluDeriv 0` coincides with `reluDeriv`. -/
theorem leakyReluDeriv_zero : leakyReluDeriv 0 = reluDeriv := rfl

/-- `leakyRelu α` satisfies $\sigma(z) = \sigma'(z) z$ for every slope $\alpha \in \mathbb{R}$. -/
theorem isHomogeneousActivation_leakyRelu (α : ℝ) :
    IsHomogeneousActivation (leakyRelu α) (leakyReluDeriv α) := fun z ↦ by
  rw [leakyRelu_def, leakyReluDeriv_def]; split_ifs <;> ring

/-- `relu` satisfies $\sigma(z) = \sigma'(z) z$ everywhere on $\mathbb{R}$. -/
theorem isHomogeneousActivation_relu : IsHomogeneousActivation relu reluDeriv :=
  leakyRelu_zero ▸ leakyReluDeriv_zero ▸ isHomogeneousActivation_leakyRelu 0

/-- `leakyRelu α` has classical derivative `leakyReluDeriv α z` at every $z \ne 0$. -/
theorem hasDerivAt_leakyRelu (α : ℝ) {z : ℝ} (hz : z ≠ 0) :
    HasDerivAt (leakyRelu α) (leakyReluDeriv α z) z := by
  rcases lt_trichotomy 0 z with hpos | rfl | hneg
  · rw [leakyReluDeriv_def, ite_eq_left_iff.mpr fun h ↦ absurd hpos h]
    exact (hasDerivAt_id z).congr_of_eventuallyEq <|
      Filter.eventuallyEq_of_mem (Ioi_mem_nhds hpos) fun w (hw : 0 < w) ↦ by
        rw [leakyRelu_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd hw h
  · exact absurd rfl hz
  · rw [leakyReluDeriv_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt_of_gt hneg)]
    have hlin : HasDerivAt (fun w : ℝ ↦ α * w) α z := by
      simpa [Pi.smul_def] using
        hasFDerivAt_iff_hasDerivAt.mp (α • ContinuousLinearMap.id ℝ ℝ).hasFDerivAt
    exact hlin.congr_of_eventuallyEq <|
      Filter.eventuallyEq_of_mem (Iio_mem_nhds hneg) fun w (hw : w < 0) ↦ by
        rw [leakyRelu_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt_of_gt hw)

/-- `relu` has classical derivative `reluDeriv z` at every $z \ne 0$. -/
theorem hasDerivAt_relu {z : ℝ} (hz : z ≠ 0) : HasDerivAt relu (reluDeriv z) z :=
  leakyRelu_zero ▸ leakyReluDeriv_zero ▸ hasDerivAt_leakyRelu 0 hz

/-- `leakyReluDeriv α` has zero classical derivative at every $z \ne 0$. -/
theorem hasDerivAt_leakyReluDeriv (α : ℝ) {z : ℝ} (hz : z ≠ 0) :
    HasDerivAt (leakyReluDeriv α) 0 z := by
  rcases lt_trichotomy 0 z with hpos | rfl | hneg
  · exact (hasDerivAt_const z (1 : ℝ)).congr_of_eventuallyEq <|
      Filter.eventuallyEq_of_mem (Ioi_mem_nhds hpos) fun w (hw : 0 < w) ↦ by
        rw [leakyReluDeriv_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd hw h
  · exact absurd rfl hz
  · exact (hasDerivAt_const z α).congr_of_eventuallyEq <|
      Filter.eventuallyEq_of_mem (Iio_mem_nhds hneg) fun w (hw : w < 0) ↦ by
        rw [leakyReluDeriv_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt_of_gt hw)

/-- `leakyReluDeriv α` is differentiable at every $z \ne 0$. -/
theorem differentiableAt_leakyReluDeriv (α : ℝ) {z : ℝ} (hz : z ≠ 0) :
    DifferentiableAt ℝ (leakyReluDeriv α) z :=
  (hasDerivAt_leakyReluDeriv α hz).differentiableAt

/-- `deriv (leakyReluDeriv α) z = 0` at every $z \ne 0$. -/
theorem deriv_leakyReluDeriv (α : ℝ) {z : ℝ} (hz : z ≠ 0) :
    deriv (leakyReluDeriv α) z = 0 :=
  (hasDerivAt_leakyReluDeriv α hz).deriv

/-- `reluDeriv` has zero classical derivative at every $z \ne 0$. -/
theorem hasDerivAt_reluDeriv {z : ℝ} (hz : z ≠ 0) : HasDerivAt reluDeriv 0 z :=
  leakyReluDeriv_zero ▸ hasDerivAt_leakyReluDeriv 0 hz

/-- `reluDeriv` is differentiable at every $z \ne 0$. -/
theorem differentiableAt_reluDeriv {z : ℝ} (hz : z ≠ 0) : DifferentiableAt ℝ reluDeriv z :=
  (hasDerivAt_reluDeriv hz).differentiableAt

/-- `deriv reluDeriv z = 0` at every $z \ne 0$. -/
theorem deriv_reluDeriv {z : ℝ} (hz : z ≠ 0) : deriv reluDeriv z = 0 :=
  (hasDerivAt_reluDeriv hz).deriv

/-! ### 2. One-hidden-layer network, unit-network superposition, and Jacobian structure -/

/-- Canonical embedding of a $1$-hidden-layer network `(V, W, σ, σ')` into
`NonlinearDNN 2 ![r, m, K]` with linear second layer. -/
def toNonlinearDNN {r m K : ℕ} (V : Matrix (Fin m) (Fin r) ℝ) (W : Matrix (Fin K) (Fin m) ℝ)
    (σ σ' : ℝ → ℝ) : NonlinearDNN 2 ![r, m, K] where
  weights | ⟨0, _⟩ => V | ⟨1, _⟩ => W
  act | ⟨0, _⟩ => σ | ⟨1, _⟩ => id
  actDeriv | ⟨0, _⟩ => σ' | ⟨1, _⟩ => fun _ ↦ 1

/-- Forward evaluation of `toNonlinearDNN V W σ σ'` equals $x \mapsto W \sigma(V x)$. -/
@[simp, grind =]
theorem eval_toNonlinearDNN {r m K : ℕ} (V : Matrix (Fin m) (Fin r) ℝ)
    (W : Matrix (Fin K) (Fin m) ℝ) (σ σ' : ℝ → ℝ) (x : Fin r → ℝ) :
    (toNonlinearDNN V W σ σ').eval x = W *ᵥ fun i ↦ σ ((V *ᵥ x) i) := rfl

/-- Evaluation $F_{\theta_i}(x) = W_{\bullet i} \sigma(V_{i\bullet}^\top x)$ of hidden unit $i$. -/
def unitNetEval {r m K : ℕ} (V : Matrix (Fin m) (Fin r) ℝ) (W : Matrix (Fin K) (Fin m) ℝ)
    (σ : ℝ → ℝ) (i : Fin m) (x : Fin r → ℝ) : Fin K → ℝ :=
  fun c ↦ W c i * σ (V i ⬝ᵥ x)

@[simp, grind =]
theorem unitNetEval_apply {r m K : ℕ} (V : Matrix (Fin m) (Fin r) ℝ)
    (W : Matrix (Fin K) (Fin m) ℝ) (σ : ℝ → ℝ) (i : Fin m) (x : Fin r → ℝ) (c : Fin K) :
    unitNetEval V W σ i x c = W c i * σ (V i ⬝ᵥ x) := rfl

/-- Superposition of all $m$ unit-networks equals `(toNonlinearDNN V W σ σ').eval x`. -/
theorem sum_unitNetEval_eq_eval {r m K : ℕ} (V : Matrix (Fin m) (Fin r) ℝ)
    (W : Matrix (Fin K) (Fin m) ℝ) (σ σ' : ℝ → ℝ) (x : Fin r → ℝ) :
    ∑ i : Fin m, unitNetEval V W σ i x = (toNonlinearDNN V W σ σ').eval x := by
  ext c; simp [eval_toNonlinearDNN, Finset.sum_apply, Matrix.mulVec, dotProduct]

/-- Unit-grouped parameter index space $(m \times r) \oplus (m \times K)$ indexing row
$V_{i\bullet}$ and column $W_{\bullet i}$ for each hidden neuron $i$. -/
abbrev HiddenUnitParamIdx (r m K : ℕ) : Type := (Fin m × Fin r) ⊕ (Fin m × Fin K)

/-- Equivalence between `HiddenUnitParamIdx r m K` and `ParamIdx 2 ![r, m, K]`. -/
def hiddenUnitParamEquiv (r m K : ℕ) : HiddenUnitParamIdx r m K ≃ ParamIdx 2 ![r, m, K] where
  toFun | Sum.inl ij => ⟨0, ij⟩ | Sum.inr ic => ⟨1, ic.swap⟩
  invFun | ⟨⟨0, _⟩, ij⟩ => Sum.inl ij | ⟨⟨1, _⟩, ci⟩ => Sum.inr ci.swap
  left_inv | Sum.inl _ => rfl | Sum.inr _ => rfl
  right_inv | ⟨⟨0, _⟩, _⟩ => rfl | ⟨⟨1, _⟩, _⟩ => rfl

@[simp, grind =]
theorem hiddenUnitParamEquiv_inl {r m K : ℕ} (ij : Fin m × Fin r) :
    hiddenUnitParamEquiv r m K (Sum.inl ij) = ⟨0, ij⟩ := rfl

@[simp, grind =]
theorem hiddenUnitParamEquiv_inr {r m K : ℕ} (ic : Fin m × Fin K) :
    hiddenUnitParamEquiv r m K (Sum.inr ic) = ⟨1, ic.swap⟩ := rfl

@[simp, grind =]
theorem hiddenUnitParamEquiv_symm_zero {r m K : ℕ} (ij : Fin m × Fin r) :
    (hiddenUnitParamEquiv r m K).symm ⟨0, ij⟩ = Sum.inl ij := rfl

@[simp, grind =]
theorem hiddenUnitParamEquiv_symm_one {r m K : ℕ} (ci : Fin K × Fin m) :
    (hiddenUnitParamEquiv r m K).symm ⟨1, ci⟩ = Sum.inr ci.swap := rfl

/-- Diagonal activation-derivative matrix $\Lambda^i$ of neuron $i$ across the columns of `X`. -/
def sampleActDerivDiag {r m N : ℕ} (V : Matrix (Fin m) (Fin r) ℝ) (σ' : ℝ → ℝ)
    (X : Matrix (Fin r) (Fin N) ℝ) (i : Fin m) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal fun s : Fin N ↦ σ' (V i ⬝ᵥ fun j ↦ X j s)

/-- Definitional expansion of `sampleActDerivDiag`. -/
theorem sampleActDerivDiag_def {r m N : ℕ} (V : Matrix (Fin m) (Fin r) ℝ) (σ' : ℝ → ℝ)
    (X : Matrix (Fin r) (Fin N) ℝ) (i : Fin m) :
    sampleActDerivDiag V σ' X i = Matrix.diagonal fun s : Fin N ↦ σ' (V i ⬝ᵥ fun j ↦ X j s) := rfl

/-- Alternating Kronecker factor
$A_i = \begin{pmatrix} I_r \otimes W_{\bullet i}^\top \\
V_{i\bullet}^\top \otimes I_K \end{pmatrix}$ of hidden unit $i$. -/
def unitKroneckerFactor {r m K : ℕ} (V : Matrix (Fin m) (Fin r) ℝ) (W : Matrix (Fin K) (Fin m) ℝ)
    (i : Fin m) : Matrix ((Fin r × Fin 1) ⊕ (Fin 1 × Fin K)) (Fin r × Fin K) ℝ :=
  Matrix.fromRows
    ((1 : Matrix (Fin r) (Fin r) ℝ) ⊗ₖ Matrix.replicateRow (Fin 1) (fun c ↦ W c i))
    (Matrix.replicateRow (Fin 1) (V i) ⊗ₖ (1 : Matrix (Fin K) (Fin K) ℝ))

/-- Active $(r + K) \times (N K)$ Kronecker Jacobian transpose block of hidden unit $i$. -/
def unitActiveJacobianTranspose {r m K N : ℕ} (V : Matrix (Fin m) (Fin r) ℝ)
    (W : Matrix (Fin K) (Fin m) ℝ) (σ' : ℝ → ℝ) (X : Matrix (Fin r) (Fin N) ℝ) (i : Fin m) :
    Matrix ((Fin r × Fin 1) ⊕ (Fin 1 × Fin K)) (Fin N × Fin K) ℝ :=
  Matrix.fromRows
    ((X * sampleActDerivDiag V σ' X i) ⊗ₖ Matrix.replicateRow (Fin 1) (fun c ↦ W c i))
    ((Matrix.replicateRow (Fin 1) (V i) * (X * sampleActDerivDiag V σ' X i)) ⊗ₖ
      (1 : Matrix (Fin K) (Fin K) ℝ))

/-- Definitional expansion of `unitKroneckerFactor`. -/
theorem unitKroneckerFactor_def {r m K : ℕ} (V : Matrix (Fin m) (Fin r) ℝ)
    (W : Matrix (Fin K) (Fin m) ℝ) (i : Fin m) :
    unitKroneckerFactor V W i = Matrix.fromRows
      ((1 : Matrix (Fin r) (Fin r) ℝ) ⊗ₖ Matrix.replicateRow (Fin 1) (fun c ↦ W c i))
      (Matrix.replicateRow (Fin 1) (V i) ⊗ₖ (1 : Matrix (Fin K) (Fin K) ℝ)) := rfl

/-- Full-parameter dataset Jacobian transpose $\nabla_\theta F_{\theta_i}(X)^\top$ of hidden unit
$i$, supported on `V_{i•}` and `W_{•i}` rows. -/
def unitDatasetJacobianTranspose {r m K N : ℕ} (V : Matrix (Fin m) (Fin r) ℝ)
    (W : Matrix (Fin K) (Fin m) ℝ) (σ' : ℝ → ℝ) (X : Matrix (Fin r) (Fin N) ℝ) (i : Fin m) :
    Matrix (HiddenUnitParamIdx r m K) (Fin N × Fin K) ℝ :=
  Matrix.of fun p sc ↦ match p with
    | Sum.inl (i', j) =>
      if i' = i then unitActiveJacobianTranspose V W σ' X i (Sum.inl (j, 0)) sc else 0
    | Sum.inr (i', c) =>
      if i' = i then unitActiveJacobianTranspose V W σ' X i (Sum.inr (0, c)) sc else 0

/-- Restricting `unitDatasetJacobianTranspose` to neuron $i$'s rows recovers
`unitActiveJacobianTranspose`. -/
@[simp, grind =]
theorem unitDatasetJacobianTranspose_submatrix_embed {r m K N : ℕ}
    (V : Matrix (Fin m) (Fin r) ℝ) (W : Matrix (Fin K) (Fin m) ℝ) (σ' : ℝ → ℝ)
    (X : Matrix (Fin r) (Fin N) ℝ) (i : Fin m) :
    (unitDatasetJacobianTranspose V W σ' X i).submatrix
      (fun q ↦ match q with
        | Sum.inl (j, _) => Sum.inl (i, j)
        | Sum.inr (_, c) => Sum.inr (i, c)) id =
      unitActiveJacobianTranspose V W σ' X i := by
  ext (⟨j, u⟩ | ⟨u, c⟩) sc <;> rw [Subsingleton.elim u 0] <;> simp [unitDatasetJacobianTranspose]

/-- Full-parameter sample Jacobian $\nabla_\theta F_\theta(x)$ of a general `NonlinearDNN`. -/
def NonlinearDNN.nonlinearFullJacobian {L : ℕ} {M : Fin (L + 1) → ℕ} (N : NonlinearDNN L M)
    (x : Fin (M 0) → ℝ) : Matrix (Fin (M (Fin.last L))) (ParamIdx L M) ℝ :=
  Matrix.of fun c p ↦ N.nonlinearLayerJacobian p.1 x c p.2

/-- Definitional expansion of `NonlinearDNN.nonlinearFullJacobian`. -/
theorem NonlinearDNN.nonlinearFullJacobian_def {L : ℕ} {M : Fin (L + 1) → ℕ}
    (N : NonlinearDNN L M) (x : Fin (M 0) → ℝ) :
    N.nonlinearFullJacobian x = Matrix.of fun c p ↦ N.nonlinearLayerJacobian p.1 x c p.2 := rfl

/-- Entrywise expansion of `NonlinearDNN.nonlinearFullJacobian`. -/
@[simp, grind =]
theorem NonlinearDNN.nonlinearFullJacobian_apply {L : ℕ} {M : Fin (L + 1) → ℕ}
    (N : NonlinearDNN L M) (x : Fin (M 0) → ℝ) (c : Fin (M (Fin.last L))) (p : ParamIdx L M) :
    N.nonlinearFullJacobian x c p = N.nonlinearLayerJacobian p.1 x c p.2 := rfl

/-- Dataset Jacobian $\nabla_\theta F_\theta(X)$ of a general `NonlinearDNN` over `X`. -/
def NonlinearDNN.datasetJacobian {L S : ℕ} {M : Fin (L + 1) → ℕ} (N : NonlinearDNN L M)
    (X : Matrix (Fin (M 0)) (Fin S) ℝ) :
    Matrix (Fin S × Fin (M (Fin.last L))) (ParamIdx L M) ℝ :=
  Matrix.of fun sc p ↦ N.nonlinearFullJacobian (fun j ↦ X j sc.1) sc.2 p

/-- Entrywise expansion of `NonlinearDNN.datasetJacobian`. -/
@[simp, grind =]
theorem NonlinearDNN.datasetJacobian_apply {L S : ℕ} {M : Fin (L + 1) → ℕ} (N : NonlinearDNN L M)
    (X : Matrix (Fin (M 0)) (Fin S) ℝ) (sc : Fin S × Fin (M (Fin.last L))) (p : ParamIdx L M) :
    N.datasetJacobian X sc p = N.nonlinearFullJacobian (fun j ↦ X j sc.1) sc.2 p := rfl

/-- First-layer entry of `nonlinearFullJacobian` for `toNonlinearDNN`. -/
theorem toNonlinearDNN_layer0_apply {r m K : ℕ} (V : Matrix (Fin m) (Fin r) ℝ)
    (W : Matrix (Fin K) (Fin m) ℝ) (σ σ' : ℝ → ℝ) (x : Fin r → ℝ) (c : Fin K)
    (ij : Fin m × Fin r) :
    (toNonlinearDNN V W σ σ').nonlinearFullJacobian x c ⟨0, ij⟩ =
      W c ij.1 * σ' (V ij.1 ⬝ᵥ x) * x ij.2 := by
  let net := toNonlinearDNN V W σ σ'
  let x' : Fin (![r, m, K] 0) → ℝ := x
  let c' : Fin (![r, m, K] (Fin.last 2)) := c
  let ij' : Fin (![r, m, K] (0 : Fin 2).succ) × Fin (![r, m, K] (0 : Fin 2).castSucc) := ij
  have hd1 : net.actDerivDiag 1 x' = 1 := Matrix.diagonal_one
  have hw1 : (net.jacobianLinearNet x').weights 1 = net.weights 1 := by
    change net.actDerivDiag 1 x' * net.weights 1 = net.weights 1
    rw [hd1, Matrix.one_mul]
  have hsuf : (net.jacobianLinearNet x').suffixChain 0 = net.weights 1 :=
    ((net.jacobianLinearNet x').weightChainFwd_single 1).trans hw1
  have hmul : ((net.jacobianLinearNet x').suffixChain 0 * net.actDerivDiag 0 x') c' ij'.1 =
      W c ij.1 * σ' (V ij.1 ⬝ᵥ x) := by
    rw [hsuf]
    exact Matrix.mul_diagonal (fun i ↦ σ' ((net.weights 0 *ᵥ x') i)) (net.weights 1) c' ij'.1
  exact congrArg (· * x ij.2) hmul

/-- Second-layer entry of `nonlinearFullJacobian` for `toNonlinearDNN`. -/
theorem toNonlinearDNN_layer1_apply {r m K : ℕ} (V : Matrix (Fin m) (Fin r) ℝ)
    (W : Matrix (Fin K) (Fin m) ℝ) (σ σ' : ℝ → ℝ) (x : Fin r → ℝ) (c : Fin K)
    (ci : Fin K × Fin m) :
    (toNonlinearDNN V W σ σ').nonlinearFullJacobian x c ⟨1, ci⟩ =
      (1 : Matrix (Fin K) (Fin K) ℝ) c ci.1 * σ (V ci.2 ⬝ᵥ x) := by
  let net := toNonlinearDNN V W σ σ'
  let x' : Fin (![r, m, K] 0) → ℝ := x
  let c' : Fin (![r, m, K] (Fin.last 2)) := c
  let ci' : Fin (![r, m, K] (1 : Fin 2).succ) × Fin (![r, m, K] (1 : Fin 2).castSucc) := ci
  have hd1 : net.actDerivDiag 1 x' = 1 := Matrix.diagonal_one
  have hmul : (net.jacobianLinearNet x').suffixChain 1 * net.actDerivDiag 1 x' =
      (net.jacobianLinearNet x').suffixChain 1 := by rw [hd1, Matrix.mul_one]
  have hsuf := (net.jacobianLinearNet x').weightChainFwd_self (Fin.last 2)
  have h1 : ((net.jacobianLinearNet x').suffixChain 1 * net.actDerivDiag 1 x') c' ci'.1 =
      (1 : Matrix (Fin K) (Fin K) ℝ) c ci.1 :=
    congr_fun (congr_fun (hmul.trans hsuf) c) ci.1
  exact congrArg (· * σ (V ci.2 ⬝ᵥ x)) h1

/-- **Superposition of unit-network dataset Jacobians.** For any $1$-homogeneous activation
$\sigma(z) = \sigma'(z) z$, summing `unitDatasetJacobianTranspose V W σ' X i` over all hidden
neurons recovers the reindexed dataset Jacobian transpose of `toNonlinearDNN V W σ σ'`. -/
theorem sum_unitDatasetJacobianTranspose_eq {r m K N : ℕ}
    (V : Matrix (Fin m) (Fin r) ℝ) (W : Matrix (Fin K) (Fin m) ℝ) {σ σ' : ℝ → ℝ}
    (hσ : IsHomogeneousActivation σ σ') (X : Matrix (Fin r) (Fin N) ℝ) :
    ∑ i : Fin m, unitDatasetJacobianTranspose V W σ' X i =
      ((toNonlinearDNN V W σ σ').datasetJacobian X)ᵀ.submatrix (hiddenUnitParamEquiv r m K) id := by
  ext (⟨i, j⟩ | ⟨i, c'⟩) ⟨s, c⟩
  · rw [Matrix.sum_apply, Finset.sum_eq_single i]
    · refine Eq.trans ?_ (toNonlinearDNN_layer0_apply V W σ σ' (fun j' ↦ X j' s) c (i, j)).symm
      simp only [unitDatasetJacobianTranspose, ↓reduceIte, unitActiveJacobianTranspose,
        Matrix.of_apply, Matrix.fromRows_apply_inl, Matrix.kroneckerMap_apply,
        Matrix.replicateRow_apply, sampleActDerivDiag, Matrix.mul_diagonal]
      ring
    · intro i' _ hi'; simp [unitDatasetJacobianTranspose, hi'.symm]
    · simp
  · rw [Matrix.sum_apply, Finset.sum_eq_single i]
    · refine Eq.trans ?_ (toNonlinearDNN_layer1_apply V W σ σ' (fun j' ↦ X j' s) c (c', i)).symm
      have hrow : (Matrix.replicateRow (Fin 1) (V i) * (X * sampleActDerivDiag V σ' X i)) 0 s =
          σ (V i ⬝ᵥ fun j' ↦ X j' s) := by
        rw [hσ, sampleActDerivDiag_def, Matrix.mul_apply]
        simp only [Matrix.replicateRow_apply, Matrix.mul_diagonal, dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      simp only [unitDatasetJacobianTranspose, ↓reduceIte, unitActiveJacobianTranspose,
        Matrix.of_apply, Matrix.fromRows_apply_inr, Matrix.kroneckerMap_apply, hrow]
      have h1 : (1 : Matrix (Fin K) (Fin K) ℝ) c' c = (1 : Matrix (Fin K) (Fin K) ℝ) c c' := by
        simp [Matrix.one_apply, eq_comm]
      rw [h1, mul_comm]
    · intro i' _ hi'; simp [unitDatasetJacobianTranspose, hi'.symm]
    · simp

/-- Parameter vectorization `(V, W) ↦ θ : ParamIdx 2 ![r, m, K] → ℝ`. -/
def weightsToParam {r m K : ℕ} (V : Matrix (Fin m) (Fin r) ℝ) (W : Matrix (Fin K) (Fin m) ℝ) :
    ParamIdx 2 ![r, m, K] → ℝ
  | ⟨⟨0, _⟩, ij⟩ => V ij.1 ij.2
  | ⟨⟨1, _⟩, ci⟩ => W ci.1 ci.2

/-- Extraction of `(V, W)` from `θ : ParamIdx 2 ![r, m, K] → ℝ`. -/
def paramToWeights {r m K : ℕ} (θ : ParamIdx 2 ![r, m, K] → ℝ) :
    Matrix (Fin m) (Fin r) ℝ × Matrix (Fin K) (Fin m) ℝ :=
  (Matrix.of fun i j ↦ θ ⟨0, (i, j)⟩, Matrix.of fun c i ↦ θ ⟨1, (c, i)⟩)

/-- First-layer weight entry extracted by `paramToWeights`. -/
@[simp, grind =]
theorem paramToWeights_fst_apply {r m K : ℕ} (θ : ParamIdx 2 ![r, m, K] → ℝ)
    (i : Fin m) (j : Fin r) : (paramToWeights θ).1 i j = θ ⟨0, (i, j)⟩ := rfl

/-- Second-layer weight entry extracted by `paramToWeights`. -/
@[simp, grind =]
theorem paramToWeights_snd_apply {r m K : ℕ} (θ : ParamIdx 2 ![r, m, K] → ℝ)
    (c : Fin K) (i : Fin m) : (paramToWeights θ).2 c i = θ ⟨1, (c, i)⟩ := rfl

/-- **Joint Fréchet derivative of $1$-hidden-layer evaluation with respect to `(V, W)`.** -/
theorem hasFDerivAt_toNonlinearDNN_eval {r m K : ℕ} (V : Matrix (Fin m) (Fin r) ℝ)
    (W : Matrix (Fin K) (Fin m) ℝ) (σ σ' : ℝ → ℝ) (x : Fin r → ℝ)
    (hact : ∀ i : Fin m, HasDerivAt σ (σ' (V i ⬝ᵥ x)) (V i ⬝ᵥ x)) :
    HasFDerivAt
      (fun θ : ParamIdx 2 ![r, m, K] → ℝ ↦
        (toNonlinearDNN (paramToWeights θ).1 (paramToWeights θ).2 σ σ').eval x)
      (((toNonlinearDNN V W σ σ').nonlinearFullJacobian x).mulVecLin).toContinuousLinearMap
      (weightsToParam V W) := by
  let θ₀ : ParamIdx 2 ![r, m, K] → ℝ := weightsToParam V W
  let pV (i : Fin m) (j : Fin r) : (ParamIdx 2 ![r, m, K] → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (⟨0, (i, j)⟩ : ParamIdx 2 ![r, m, K])
  let pW (c : Fin K) (i : Fin m) : (ParamIdx 2 ![r, m, K] → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (⟨1, (c, i)⟩ : ParamIdx 2 ![r, m, K])
  let linPre (i : Fin m) : (ParamIdx 2 ![r, m, K] → ℝ) →L[ℝ] ℝ := ∑ j : Fin r, x j • pV i j
  have hpi : HasFDerivAt
      (fun θ : ParamIdx 2 ![r, m, K] → ℝ ↦ fun c : Fin K ↦
        (toNonlinearDNN (paramToWeights θ).1 (paramToWeights θ).2 σ σ').eval x c)
      (ContinuousLinearMap.pi fun c : Fin K ↦
        ∑ i : Fin m, (W c i • (σ' (V i ⬝ᵥ x) • linPre i) + σ (V i ⬝ᵥ x) • pW c i)) θ₀ := by
    refine hasFDerivAt_pi.mpr fun c ↦ ?_
    have hsum : HasFDerivAt
        (fun θ : ParamIdx 2 ![r, m, K] → ℝ ↦ ∑ i ∈ Finset.univ, pW c i θ * σ (linPre i θ))
        (∑ i ∈ Finset.univ, (W c i • (σ' (V i ⬝ᵥ x) • linPre i) +
          σ (V i ⬝ᵥ x) • pW c i)) θ₀ := by
      refine HasFDerivAt.fun_sum fun i _ ↦ ?_
      have hpre₀ : linPre i θ₀ = V i ⬝ᵥ x := by
        simp only [linPre, pV, θ₀, dotProduct, sum_apply, smul_apply,
          ContinuousLinearMap.proj_apply, smul_eq_mul]
        exact Finset.sum_congr rfl fun j _ ↦ by change x j * V i j = V i j * x j; ring
      have hact' : HasDerivAt σ (σ' (V i ⬝ᵥ x)) (linPre i θ₀) := by rw [hpre₀]; exact hact i
      have hσi : HasFDerivAt (fun θ ↦ σ (linPre i θ)) (σ' (V i ⬝ᵥ x) • linPre i) θ₀ :=
        (hact'.hasFDerivAt.comp θ₀ (linPre i).hasFDerivAt).congr_fderiv (by ext dθ; simp [mul_comm])
      have hw₀ : pW c i θ₀ = W c i := rfl
      exact ((pW c i).hasFDerivAt.mul hσi).congr_fderiv (by ext dθ; rw [hw₀, hpre₀])
    refine hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun θ ↦ ?_)
    simp only [eval_toNonlinearDNN, paramToWeights, Matrix.mulVec, dotProduct, Matrix.of_apply,
      linPre, pV, pW, sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ ↦ congrArg (fun z ↦ θ ⟨1, (c, i)⟩ * σ z)
      (Finset.sum_congr rfl fun j _ ↦ mul_comm _ _)
  refine hpi.congr_fderiv ?_
  ext dθ c
  have hlhs : (ContinuousLinearMap.pi fun c : Fin K ↦
        ∑ i : Fin m, (W c i • (σ' (V i ⬝ᵥ x) • linPre i) + σ (V i ⬝ᵥ x) • pW c i)) dθ c =
      ∑ i : Fin m, (W c i * (σ' (V i ⬝ᵥ x) * ∑ j : Fin r, x j * dθ ⟨0, (i, j)⟩) +
        σ (V i ⬝ᵥ x) * dθ ⟨1, (c, i)⟩) := by
    simp only [ContinuousLinearMap.pi_apply, sum_apply, add_apply, smul_apply, smul_eq_mul,
      linPre, pV, pW, ContinuousLinearMap.proj_apply]
  have hrhs : (((toNonlinearDNN V W σ σ').nonlinearFullJacobian x).mulVecLin.toContinuousLinearMap)
        dθ c =
      (∑ ij : Fin m × Fin r, (W c ij.1 * σ' (V ij.1 ⬝ᵥ x) * x ij.2) * dθ ⟨0, ij⟩) +
      (∑ ci : Fin K × Fin m,
        ((1 : Matrix (Fin K) (Fin K) ℝ) c ci.1 * σ (V ci.2 ⬝ᵥ x)) * dθ ⟨1, ci⟩) := by
    let x' : Fin (![r, m, K] 0) → ℝ := x
    let c' : Fin (![r, m, K] (Fin.last 2)) := c
    change ∑ p : ParamIdx 2 ![r, m, K],
        (toNonlinearDNN V W σ σ').nonlinearFullJacobian x' c' p * dθ p = _
    rw [Fintype.sum_sigma, Fin.sum_univ_two]
    congr 1
    · exact Finset.sum_congr rfl fun ij _ ↦
        congrArg (· * dθ ⟨0, ij⟩) (toNonlinearDNN_layer0_apply V W σ σ' x c ij)
    · exact Finset.sum_congr rfl fun ci _ ↦
        congrArg (· * dθ ⟨1, ci⟩) (toNonlinearDNN_layer1_apply V W σ σ' x c ci)
  refine hlhs.trans (Eq.trans ?_ hrhs.symm)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by simp only [mul_assoc]; rfl
  · rw [Finset.sum_eq_single c]
    · simp
    · intro c' _ hc'; simp [Matrix.one_apply_ne hc'.symm]
    · simp

/-! ### 3. Weighted covariance equivalence, Chuai–Tian factorization, and unit-Jacobian rank -/

private lemma rank_smul_of_ne_zero {p q : Type*} [Fintype q] {c : ℝ} (hc : c ≠ 0)
    (A : Matrix p q ℝ) : (c • A).rank = A.rank := by
  have hrange : LinearMap.range (c • A).mulVecLin = LinearMap.range A.mulVecLin := by
    ext y; simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, Matrix.smul_mulVec]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨c • x, by simpa [Matrix.mulVec_smul] using hx⟩,
      fun ⟨x, hx⟩ ↦ ⟨c⁻¹ • x, by simp [Matrix.mulVec_smul, smul_smul, mul_inv_cancel₀ hc, hx]⟩⟩
  rw [Matrix.rank, Matrix.rank, hrange]

/-- **Finite-sample equivalence of the weighted input covariance rank condition.** For $N > 0$,
$\mathrm{rank}(\frac{1}{N} X (\Lambda^i)^2 X^\top) = \mathrm{rank}(\frac{1}{N} X X^\top)$ holds iff
$\mathrm{rank}(X \Lambda^i) = \mathrm{rank}(X)$. -/
theorem rank_weightedEmpiricalCov_eq_iff {r m N : ℕ} (hN : 0 < N)
    (V : Matrix (Fin m) (Fin r) ℝ) (σ' : ℝ → ℝ) (X : Matrix (Fin r) (Fin N) ℝ) (i : Fin m) :
    ((1 / (N : ℝ)) • (X * sampleActDerivDiag V σ' X i ^ 2 * Xᵀ)).rank =
        ((1 / (N : ℝ)) • (X * Xᵀ)).rank ↔
      (X * sampleActDerivDiag V σ' X i).rank = X.rank := by
  have hc : (1 / (N : ℝ)) ≠ 0 := one_div_ne_zero (Nat.cast_ne_zero.mpr hN.ne')
  rw [rank_smul_of_ne_zero hc, rank_smul_of_ne_zero hc, rank_mul_transpose_self X]
  have hsq : X * sampleActDerivDiag V σ' X i ^ 2 * Xᵀ =
      (X * sampleActDerivDiag V σ' X i) * (X * sampleActDerivDiag V σ' X i)ᵀ := by
    rw [sq, Matrix.transpose_mul, sampleActDerivDiag_def, Matrix.diagonal_transpose]
    simp only [Matrix.mul_assoc]
  rw [hsq, rank_mul_transpose_self]

/-- **Chuai–Tian factorization of the active unit-network Jacobian block.** -/
theorem unitActiveJacobianTranspose_eq_mul {r m K N : ℕ}
    (V : Matrix (Fin m) (Fin r) ℝ) (W : Matrix (Fin K) (Fin m) ℝ) (σ' : ℝ → ℝ)
    (X : Matrix (Fin r) (Fin N) ℝ) (i : Fin m) :
    unitActiveJacobianTranspose V W σ' X i =
      unitKroneckerFactor V W i *
        ((X * sampleActDerivDiag V σ' X i) ⊗ₖ (1 : Matrix (Fin K) (Fin K) ℝ)) := by
  rw [unitActiveJacobianTranspose, unitKroneckerFactor, Matrix.fromRows_mul,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    Matrix.mul_one]

private lemma rank_replicateRow_eq {n : Type*} [Fintype n] (v : n → ℝ) :
    (Matrix.replicateRow (Fin 1) v).rank = if v = 0 then 0 else 1 := by
  split_ifs with hv
  · subst hv; have h0 : Matrix.replicateRow (Fin 1) (0 : n → ℝ) = 0 := by ext; rfl
    rw [h0, Matrix.rank_zero]
  · have hle : (Matrix.replicateRow (Fin 1) v).rank ≤ 1 := by
      simpa using (Matrix.replicateRow (Fin 1) v).rank_le_card_height
    have hpos : 0 < (Matrix.replicateRow (Fin 1) v).rank := by
      by_contra h0
      have hz := LinearMap.range_eq_bot.mp
        (Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_not_pos h0))
      apply hv; ext j; classical
      simpa [Matrix.mulVec_single] using congr_fun (LinearMap.congr_fun hz (Pi.single j 1)) 0
    omega

/-- Exact Chuai–Tian rank formula for `unitKroneckerFactor V W i`. -/
theorem rank_unitKroneckerFactor {r m K : ℕ} (V : Matrix (Fin m) (Fin r) ℝ)
    (W : Matrix (Fin K) (Fin m) ℝ) (i : Fin m) :
    (unitKroneckerFactor V W i).rank =
      r * (if (fun c ↦ W c i) = 0 then 0 else 1) +
        K * (if V i = 0 then 0 else 1) -
        (if (fun c ↦ W c i) = 0 then 0 else 1) * (if V i = 0 then 0 else 1) := by
  simpa only [unitKroneckerFactor, Fintype.card_fin, rank_replicateRow_eq] using
    rank_fromRows_one_kronecker_kronecker_one
      (q := Fin r) (Matrix.replicateRow (Fin 1) (fun c ↦ W c i)) (Matrix.replicateRow (Fin 1) (V i))

/-- Whenever $V_{i\bullet} \ne 0$ and $W_{\bullet i} \ne 0$, `unitKroneckerFactor` has rank
$r + K - 1$. -/
theorem rank_unitKroneckerFactor_of_ne_zero {r m K : ℕ} {V : Matrix (Fin m) (Fin r) ℝ}
    {W : Matrix (Fin K) (Fin m) ℝ} {i : Fin m} (hV : V i ≠ 0) (hW : (fun c ↦ W c i) ≠ 0) :
    (unitKroneckerFactor V W i).rank = r + K - 1 := by
  rw [rank_unitKroneckerFactor]; simp only [hW, hV, ↓reduceIte]; omega

/-- Unconditional upper bound $\mathrm{rank}(A_i) \le r + K - 1$ for $r \ge 1$ and $K \ge 1$. -/
theorem rank_unitKroneckerFactor_le {r m K : ℕ} (hr : 1 ≤ r) (hK : 1 ≤ K)
    (V : Matrix (Fin m) (Fin r) ℝ) (W : Matrix (Fin K) (Fin m) ℝ) (i : Fin m) :
    (unitKroneckerFactor V W i).rank ≤ r + K - 1 := by
  rw [rank_unitKroneckerFactor]
  by_cases hW : (fun c ↦ W c i) = 0 <;> by_cases hV : V i = 0 <;> simp [hW, hV] <;> omega

/-- Embedding `unitActiveJacobianTranspose` into `HiddenUnitParamIdx` preserves matrix rank. -/
theorem rank_unitDatasetJacobianTranspose_eq_active {r m K N : ℕ}
    (V : Matrix (Fin m) (Fin r) ℝ) (W : Matrix (Fin K) (Fin m) ℝ) (σ' : ℝ → ℝ)
    (X : Matrix (Fin r) (Fin N) ℝ) (i : Fin m) :
    (unitDatasetJacobianTranspose V W σ' X i).rank =
      (unitActiveJacobianTranspose V W σ' X i).rank := by
  refine rank_eq_of_ker_mulVecLin_eq ?_
  ext z; simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, funext_iff, Pi.zero_apply]
  refine ⟨fun hz q ↦ ?_, fun hz p ↦ ?_⟩
  · rcases q with ⟨j, u⟩ | ⟨u, c⟩ <;> rw [Subsingleton.elim u 0]
    · simpa [unitDatasetJacobianTranspose, Matrix.mulVec, dotProduct] using hz (Sum.inl (i, j))
    · simpa [unitDatasetJacobianTranspose, Matrix.mulVec, dotProduct] using hz (Sum.inr (i, c))
  · rcases p with ⟨i', j⟩ | ⟨i', c⟩ <;> by_cases hi : i' = i
    · subst hi
      simpa [unitDatasetJacobianTranspose, Matrix.mulVec, dotProduct] using hz (Sum.inl (j, 0))
    · simp [unitDatasetJacobianTranspose, Matrix.mulVec, dotProduct, hi]
    · subst hi
      simpa [unitDatasetJacobianTranspose, Matrix.mulVec, dotProduct] using hz (Sum.inr (0, c))
    · simp [unitDatasetJacobianTranspose, Matrix.mulVec, dotProduct, hi]

/-- **Exact unit-network dataset Jacobian rank under full weighted data rank.** -/
theorem rank_unitDatasetJacobianTranspose_eq {r m K N : ℕ}
    (V : Matrix (Fin m) (Fin r) ℝ) (W : Matrix (Fin K) (Fin m) ℝ) (σ' : ℝ → ℝ)
    (X : Matrix (Fin r) (Fin N) ℝ) (i : Fin m)
    (hX : (X * sampleActDerivDiag V σ' X i).rank = r) :
    (unitDatasetJacobianTranspose V W σ' X i).rank = (unitKroneckerFactor V W i).rank := by
  rw [rank_unitDatasetJacobianTranspose_eq_active, unitActiveJacobianTranspose_eq_mul]
  refine rank_mul_eq_left_of_rank_eq_card _ ?_
  rw [Matrix.rank_kronecker, hX, Matrix.rank_one, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin]

/-- **Unit-network dataset Jacobian rank formula for nonzero unit weights.** -/
theorem rank_unitDatasetJacobianTranspose_of_ne_zero {r m K N : ℕ}
    {V : Matrix (Fin m) (Fin r) ℝ} {W : Matrix (Fin K) (Fin m) ℝ} {σ' : ℝ → ℝ}
    {X : Matrix (Fin r) (Fin N) ℝ} {i : Fin m}
    (hX : (X * sampleActDerivDiag V σ' X i).rank = r)
    (hV : V i ≠ 0) (hW : (fun c ↦ W c i) ≠ 0) :
    (unitDatasetJacobianTranspose V W σ' X i).rank = r + K - 1 := by
  rw [rank_unitDatasetJacobianTranspose_eq V W σ' X i hX,
    rank_unitKroneckerFactor_of_ne_zero hV hW]

/-- **Unconditional upper bound on unit-network dataset Jacobian rank.** -/
theorem rank_unitDatasetJacobianTranspose_le {r m K N : ℕ} (hr : 1 ≤ r) (hK : 1 ≤ K)
    (V : Matrix (Fin m) (Fin r) ℝ) (W : Matrix (Fin K) (Fin m) ℝ) (σ' : ℝ → ℝ)
    (X : Matrix (Fin r) (Fin N) ℝ) (i : Fin m) :
    (unitDatasetJacobianTranspose V W σ' X i).rank ≤ r + K - 1 := by
  rw [rank_unitDatasetJacobianTranspose_eq_active, unitActiveJacobianTranspose_eq_mul]
  exact (Matrix.rank_mul_le_left _ _).trans (rank_unitKroneckerFactor_le hr hK V W i)

/-- **Sharpness of nonzero unit weights for the exact unit-Jacobian rank equality.** On $r = 2$,
$m = 3$, $K = 2$, $N = 2$ with standard `relu`, maximal-rank weights
$V = \begin{pmatrix} 1 & 0 \\ 0 & 1 \\ 1 & 1 \end{pmatrix}$ and
$W = \begin{pmatrix} 1 & 0 & 0 \\ 0 & 1 & 0 \end{pmatrix}$, and full-rank inputs
$X = \begin{pmatrix} 2 & 1 \\ 1 & 2 \end{pmatrix}$, every pre-activation $V_i \cdot X_{\bullet s}$
is strictly positive (so `relu` is smooth with derivative $1$ and strictly positive output at every
neuron and sample, and $\mathrm{rank}(X \Lambda^i) = 2 = r$ for all $i$), while unit $i = 2$ has
$V_2 \ne 0$ and $W_{\bullet 2} = 0$, giving unit-Jacobian rank $2 < 3 = r + K - 1$. -/
theorem exists_counterexample_lemma_26_zero_unit_weight :
    ∃ (V : Matrix (Fin 3) (Fin 2) ℝ) (W : Matrix (Fin 2) (Fin 3) ℝ) (X : Matrix (Fin 2) (Fin 2) ℝ),
      V.rank = min 3 2 ∧ W.rank = min 2 3 ∧ X.rank = 2 ∧
      (∀ (i : Fin 3) (s : Fin 2),
        0 < V i ⬝ᵥ (fun j ↦ X j s) ∧
        0 < relu (V i ⬝ᵥ (fun j ↦ X j s)) ∧
        HasDerivAt relu (reluDeriv (V i ⬝ᵥ (fun j ↦ X j s))) (V i ⬝ᵥ (fun j ↦ X j s))) ∧
      (∀ i : Fin 3, sampleActDerivDiag V reluDeriv X i = 1 ∧
        (X * sampleActDerivDiag V reluDeriv X i).rank = 2) ∧
      V 2 ≠ 0 ∧ (fun c : Fin 2 ↦ W c 2) = 0 ∧
      (unitDatasetJacobianTranspose V W reluDeriv X 2).rank = 2 ∧
      (unitDatasetJacobianTranspose V W reluDeriv X 2).rank ≠ 2 + 2 - 1 := by
  let V : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦
    match i.1, j.1 with | 0, 0 => 1 | 1, 1 => 1 | 2, _ => 1 | _, _ => 0
  let W : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of fun c i ↦ if c.1 = i.1 then 1 else 0
  let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun j s ↦ if j = s then 2 else 1
  let R : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0
  let Xinv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun j s ↦ if j = s then 2 / 3 else -1 / 3
  have hWR : W * R = 1 := by
    ext c j; fin_cases c <;> fin_cases j <;> simp [W, R, Matrix.mul_apply, Fin.sum_univ_three]
  have hRV : Rᵀ * V = 1 := by
    ext c j; fin_cases c <;> fin_cases j <;> simp [R, V, Matrix.mul_apply, Fin.sum_univ_three]
  have hXX : X * Xinv = 1 := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [X, Xinv, Matrix.mul_apply, Fin.sum_univ_two]
    all_goals norm_num
  have hV_rank : V.rank = min 3 2 := by
    refine le_antisymm (V.rank_le_card_width.trans (by simp)) ?_
    have h := Matrix.rank_mul_le_right Rᵀ V
    rwa [hRV, Matrix.rank_one, Fintype.card_fin] at h
  have hW_rank : W.rank = min 2 3 := by
    refine le_antisymm (W.rank_le_card_height.trans (by simp)) ?_
    have h := Matrix.rank_mul_le_left W R
    rwa [hWR, Matrix.rank_one, Fintype.card_fin] at h
  have hX_rank : X.rank = 2 := by
    refine le_antisymm (X.rank_le_card_height.trans (by simp)) ?_
    have h := Matrix.rank_mul_le_left X Xinv
    rwa [hXX, Matrix.rank_one, Fintype.card_fin] at h
  have hpos : ∀ (i : Fin 3) (s : Fin 2), 0 < V i ⬝ᵥ (fun j ↦ X j s) := fun i s ↦ by
    fin_cases i <;> fin_cases s <;> simp [V, X, dotProduct, Fin.sum_univ_two] <;> norm_num
  have hΛ : ∀ i : Fin 3, sampleActDerivDiag V reluDeriv X i = 1 := fun i ↦ by
    ext s₁ s₂
    by_cases hs : s₁ = s₂
    · subst hs
      rw [sampleActDerivDiag_def, Matrix.diagonal_apply_eq, reluDeriv_def,
        ite_eq_left_iff.mpr fun h ↦ absurd (hpos i s₁) h, Matrix.one_apply_eq]
    · rw [sampleActDerivDiag_def, Matrix.diagonal_apply_ne _ hs, Matrix.one_apply_ne hs]
  have hV2 : V 2 ≠ 0 := fun h ↦ by simpa [V] using congr_fun h 0
  have hW2 : (fun c : Fin 2 ↦ W c 2) = 0 := by ext c; fin_cases c <;> simp [W]
  have hJ2 : (unitDatasetJacobianTranspose V W reluDeriv X 2).rank = 2 := by
    rw [rank_unitDatasetJacobianTranspose_eq V W reluDeriv X 2
      (by rw [hΛ 2, Matrix.mul_one, hX_rank]), rank_unitKroneckerFactor]
    simp [hV2, hW2]
  refine ⟨V, W, X, hV_rank, hW_rank, hX_rank, fun i s ↦ ⟨hpos i s, ?_, hasDerivAt_relu
    (hpos i s).ne'⟩, fun i ↦ ⟨hΛ i, by rw [hΛ i, Matrix.mul_one, hX_rank]⟩,
    hV2, hW2, hJ2, by rw [hJ2]; omega⟩
  rw [relu_def]; exact lt_max_of_lt_left (hpos i s)

/-! ### 4. Remark R2 input-rank preprocessing and data factorization -/

/-- Parameter-space linear transition matrix mapping reduced parameters `(V * C, W)` on input
dimension `r` to ambient parameters `(V, W)` on input dimension `d` via $(I_m \otimes C^\top)
\oplus I_{m K}$ (Remark R2, `supplementary.tex:1125-1128`). -/
def nonlinPreprocessParamMatrix (m K : ℕ) {d r : ℕ} (C : Matrix (Fin d) (Fin r) ℝ) :
    Matrix (ParamIdx 2 ![r, m, K]) (ParamIdx 2 ![d, m, K]) ℝ :=
  (Matrix.fromBlocks ((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ Cᵀ) 0 0
    (1 : Matrix (Fin m × Fin K) (Fin m × Fin K) ℝ)).submatrix
    (hiddenUnitParamEquiv r m K).symm (hiddenUnitParamEquiv d m K).symm

@[simp, grind =]
theorem nonlinPreprocessParamMatrix_one (m K r : ℕ) :
    nonlinPreprocessParamMatrix m K (1 : Matrix (Fin r) (Fin r) ℝ) = 1 := by
  simp [nonlinPreprocessParamMatrix, Matrix.transpose_one, Matrix.fromBlocks_one]

/-- Contravariant functoriality of `nonlinPreprocessParamMatrix`. -/
theorem nonlinPreprocessParamMatrix_mul (m K : ℕ) {d r k : ℕ}
    (A : Matrix (Fin d) (Fin r) ℝ) (B : Matrix (Fin k) (Fin d) ℝ) :
    nonlinPreprocessParamMatrix m K A * nonlinPreprocessParamMatrix m K B =
      nonlinPreprocessParamMatrix m K (B * A) := by
  have hsub :
      (Matrix.fromBlocks ((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ Aᵀ) 0 0
        (1 : Matrix (Fin m × Fin K) (Fin m × Fin K) ℝ)).submatrix
        (hiddenUnitParamEquiv r m K).symm (hiddenUnitParamEquiv d m K).symm *
      (Matrix.fromBlocks ((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ Bᵀ) 0 0
        (1 : Matrix (Fin m × Fin K) (Fin m × Fin K) ℝ)).submatrix
        (hiddenUnitParamEquiv d m K).symm (hiddenUnitParamEquiv k m K).symm =
      (Matrix.fromBlocks ((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ Aᵀ) 0 0
        (1 : Matrix (Fin m × Fin K) (Fin m × Fin K) ℝ) *
       Matrix.fromBlocks ((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ Bᵀ) 0 0
        (1 : Matrix (Fin m × Fin K) (Fin m × Fin K) ℝ)).submatrix
        (hiddenUnitParamEquiv r m K).symm (hiddenUnitParamEquiv k m K).symm := by
    ext p q; simp only [Matrix.mul_apply, Matrix.submatrix_apply]
    exact Equiv.sum_comp (hiddenUnitParamEquiv d m K).symm fun b ↦
      Matrix.fromBlocks ((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ Aᵀ) 0 0
        (1 : Matrix (Fin m × Fin K) (Fin m × Fin K) ℝ)
        ((hiddenUnitParamEquiv r m K).symm p) b *
      Matrix.fromBlocks ((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ Bᵀ) 0 0
        (1 : Matrix (Fin m × Fin K) (Fin m × Fin K) ℝ)
        b ((hiddenUnitParamEquiv k m K).symm q)
  refine hsub.trans ?_
  rw [Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one,
    ← Matrix.mul_kronecker_mul, ← Matrix.transpose_mul]
  rfl

/-- Right-invertibility of `nonlinPreprocessParamMatrix m K C` when `C` has full column rank. -/
theorem nonlinPreprocessParamMatrix_mul_leftInverse (m K : ℕ) {d r : ℕ}
    {C : Matrix (Fin d) (Fin r) ℝ} (hC : C.rank = r) :
    nonlinPreprocessParamMatrix m K C *
      nonlinPreprocessParamMatrix m K (leftInverseOfFullColRank C) = 1 := by
  rw [nonlinPreprocessParamMatrix_mul,
    leftInverseOfFullColRank_mul (by simpa using hC : C.rank = Fintype.card (Fin r)),
    nonlinPreprocessParamMatrix_one]

private lemma rank_mul_nonlinPreprocessParamMatrix_eq {α : Type*} {d r m K : ℕ}
    (J : Matrix α (ParamIdx 2 ![r, m, K]) ℝ) {C : Matrix (Fin d) (Fin r) ℝ} (hC : C.rank = r) :
    (J * nonlinPreprocessParamMatrix m K C).rank = J.rank := by
  let M := nonlinPreprocessParamMatrix m K C
  let R := nonlinPreprocessParamMatrix m K (leftInverseOfFullColRank C)
  have hMR : M * R = 1 := nonlinPreprocessParamMatrix_mul_leftInverse m K hC
  refine le_antisymm (Matrix.rank_mul_le_left J M) ?_
  calc J.rank = (J * (M * R)).rank := by rw [hMR, Matrix.mul_one]
    _ = (J * M * R).rank := by rw [Matrix.mul_assoc]
    _ ≤ (J * M).rank := Matrix.rank_mul_le_left _ _

/-- Rank invariance under congruence by `nonlinPreprocessParamMatrix m K C` when `C.rank = r`. -/
theorem rank_conj_nonlinPreprocessParamMatrix_eq {d r m K : ℕ}
    (H : Matrix (ParamIdx 2 ![r, m, K]) (ParamIdx 2 ![r, m, K]) ℝ)
    {C : Matrix (Fin d) (Fin r) ℝ} (hC : C.rank = r) :
    ((nonlinPreprocessParamMatrix m K C)ᵀ * H * nonlinPreprocessParamMatrix m K C).rank =
      H.rank := by
  let M := nonlinPreprocessParamMatrix m K C
  let R := nonlinPreprocessParamMatrix m K (leftInverseOfFullColRank C)
  have hMR : M * R = 1 := nonlinPreprocessParamMatrix_mul_leftInverse m K hC
  have hRMt : Rᵀ * Mᵀ = 1 := by rw [← Matrix.transpose_mul, hMR, Matrix.transpose_one]
  refine le_antisymm ((Matrix.rank_mul_le_left _ M).trans (Matrix.rank_mul_le_right Mᵀ H)) ?_
  have hid : Rᵀ * (Mᵀ * H * M) * R = H := by
    calc Rᵀ * (Mᵀ * H * M) * R = (Rᵀ * Mᵀ) * H * (M * R) := by simp only [Matrix.mul_assoc]
      _ = H := by rw [hRMt, hMR, Matrix.one_mul, Matrix.mul_one]
  calc H.rank = (Rᵀ * (Mᵀ * H * M) * R).rank := by rw [hid]
    _ ≤ (Mᵀ * H * M).rank :=
        (Matrix.rank_mul_le_left _ R).trans (Matrix.rank_mul_le_right Rᵀ _)

/-- Pre-activations `(V * C) i ⬝ᵥ xr` coincide with `V i ⬝ᵥ (C *ᵥ xr)`. -/
theorem mul_row_dotProduct_mulVec {d r m : ℕ} (V : Matrix (Fin m) (Fin d) ℝ)
    (C : Matrix (Fin d) (Fin r) ℝ) (i : Fin m) (xr : Fin r → ℝ) :
    (V * C) i ⬝ᵥ xr = V i ⬝ᵥ (C *ᵥ xr) := by
  change ((V * C) *ᵥ xr) i = (V *ᵥ (C *ᵥ xr)) i
  rw [Matrix.mulVec_mulVec]

/-- `sampleActDerivDiag` is invariant under factoring `X = C * Xr` into `(V * C, Xr)`. -/
@[simp, grind =]
theorem sampleActDerivDiag_mul_eq {d r m N : ℕ} (V : Matrix (Fin m) (Fin d) ℝ)
    (C : Matrix (Fin d) (Fin r) ℝ) (σ' : ℝ → ℝ) (Xr : Matrix (Fin r) (Fin N) ℝ) (i : Fin m) :
    sampleActDerivDiag V σ' (C * Xr) i = sampleActDerivDiag (V * C) σ' Xr i := by
  simp only [sampleActDerivDiag_def]
  congr 1; funext s; congr 1
  exact (mul_row_dotProduct_mulVec V C i fun l ↦ Xr l s).symm

/-- Sample Jacobian transformation under linear input preprocessing `x = C *ᵥ xr` (Remark R2). -/
theorem nonlinearFullJacobian_toNonlinearDNN_mulVec {d r m K : ℕ}
    (V : Matrix (Fin m) (Fin d) ℝ) (W : Matrix (Fin K) (Fin m) ℝ) (σ σ' : ℝ → ℝ)
    (C : Matrix (Fin d) (Fin r) ℝ) (xr : Fin r → ℝ) :
    (toNonlinearDNN V W σ σ').nonlinearFullJacobian (C *ᵥ xr) =
      (toNonlinearDNN (V * C) W σ σ').nonlinearFullJacobian xr *
        nonlinPreprocessParamMatrix m K C := by
  refine Matrix.ext fun (c : Fin K) p ↦ ?_
  obtain ⟨q, rfl⟩ := (hiddenUnitParamEquiv d m K).surjective p
  have hrhs : ((toNonlinearDNN (V * C) W σ σ').nonlinearFullJacobian xr *
        nonlinPreprocessParamMatrix m K C) c (hiddenUnitParamEquiv d m K q) =
      ∑ q' : HiddenUnitParamIdx r m K,
        (toNonlinearDNN (V * C) W σ σ').nonlinearFullJacobian xr c
          (hiddenUnitParamEquiv r m K q') *
        nonlinPreprocessParamMatrix m K C
          (hiddenUnitParamEquiv r m K q') (hiddenUnitParamEquiv d m K q) :=
    (Matrix.mul_apply (M := (toNonlinearDNN (V * C) W σ σ').nonlinearFullJacobian xr)
      (N := nonlinPreprocessParamMatrix m K C) (i := c)
      (k := hiddenUnitParamEquiv d m K q)).trans
      ((Equiv.sum_comp (hiddenUnitParamEquiv r m K) fun p' ↦
        (toNonlinearDNN (V * C) W σ σ').nonlinearFullJacobian xr c p' *
          nonlinPreprocessParamMatrix m K C p' (hiddenUnitParamEquiv d m K q)).symm)
  refine Eq.trans ?_ hrhs.symm
  rcases q with ⟨i, j⟩ | ⟨i, c'⟩
  · have hlhs := toNonlinearDNN_layer0_apply V W σ σ' (C *ᵥ xr) c (i, j)
    rw [← mul_row_dotProduct_mulVec V C i xr] at hlhs
    refine hlhs.trans ?_
    simp only [nonlinPreprocessParamMatrix, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁,
      Matrix.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
    · simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul, Matrix.transpose_apply]
      have hcx : (C *ᵥ xr) j = ∑ l : Fin r, C j l * xr l := rfl
      rw [hcx, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro l _
      rw [hiddenUnitParamEquiv_inl, toNonlinearDNN_layer0_apply (V * C) W σ σ' xr c (i, l)]
      ring
    · intro i' _ hi'
      simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hi']
    · simp
  · have hlhs := toNonlinearDNN_layer1_apply V W σ σ' (C *ᵥ xr) c (c', i)
    rw [← mul_row_dotProduct_mulVec V C i xr] at hlhs
    refine hlhs.trans ?_
    simp only [nonlinPreprocessParamMatrix, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂,
      Matrix.zero_apply, mul_zero, Finset.sum_const_zero, zero_add, Matrix.one_apply, mul_ite,
      mul_one, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact (toNonlinearDNN_layer1_apply (V * C) W σ σ' xr c (c', i)).symm

/-- Dataset Jacobian transformation under `X = C * Xr` (Remark R2). -/
theorem datasetJacobian_toNonlinearDNN_mul {d r m K N : ℕ}
    (V : Matrix (Fin m) (Fin d) ℝ) (W : Matrix (Fin K) (Fin m) ℝ) (σ σ' : ℝ → ℝ)
    (C : Matrix (Fin d) (Fin r) ℝ) (Xr : Matrix (Fin r) (Fin N) ℝ) :
    (toNonlinearDNN V W σ σ').datasetJacobian (C * Xr) =
      (toNonlinearDNN (V * C) W σ σ').datasetJacobian Xr *
        nonlinPreprocessParamMatrix m K C :=
  Matrix.ext fun ⟨s, (c : Fin K)⟩ p ↦
    congr_fun (congr_fun
      (nonlinearFullJacobian_toNonlinearDNN_mulVec V W σ σ' C fun l ↦ Xr l s) c) p

/-- **Remark R2 (`\label{remark:data}`, dataset Jacobian form)**: factoring `X = C * Xr` with
full-column-rank `C` (`C.rank = r`) preserves the dataset Jacobian rank upon replacing `V` by
`V * C`. -/
theorem rank_datasetJacobian_toNonlinearDNN_preprocess_eq {d r m K N : ℕ}
    (V : Matrix (Fin m) (Fin d) ℝ) (W : Matrix (Fin K) (Fin m) ℝ) (σ σ' : ℝ → ℝ)
    {C : Matrix (Fin d) (Fin r) ℝ} (hC : C.rank = r) (Xr : Matrix (Fin r) (Fin N) ℝ) :
    ((toNonlinearDNN V W σ σ').datasetJacobian (C * Xr)).rank =
      ((toNonlinearDNN (V * C) W σ σ').datasetJacobian Xr).rank :=
  (congrArg Matrix.rank (datasetJacobian_toNonlinearDNN_mul V W σ σ' C Xr)).trans
    (rank_mul_nonlinPreprocessParamMatrix_eq
      ((toNonlinearDNN (V * C) W σ σ').datasetJacobian Xr) hC)

/-- **Remark R2 for unit-network dataset Jacobians**: factoring `X = C * Xr` with `C.rank = r`
preserves every hidden unit's dataset Jacobian rank. -/
theorem rank_unitDatasetJacobianTranspose_preprocess_eq {d r m K N : ℕ}
    (V : Matrix (Fin m) (Fin d) ℝ) (W : Matrix (Fin K) (Fin m) ℝ) (σ' : ℝ → ℝ)
    {C : Matrix (Fin d) (Fin r) ℝ} (hC : C.rank = r) (Xr : Matrix (Fin r) (Fin N) ℝ) (i : Fin m) :
    (unitDatasetJacobianTranspose V W σ' (C * Xr) i).rank =
      (unitDatasetJacobianTranspose (V * C) W σ' Xr i).rank := by
  rw [rank_unitDatasetJacobianTranspose_eq_active, rank_unitDatasetJacobianTranspose_eq_active]
  let M : Matrix ((Fin d × Fin 1) ⊕ (Fin 1 × Fin K)) ((Fin r × Fin 1) ⊕ (Fin 1 × Fin K)) ℝ :=
    Matrix.fromBlocks (C ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 0 1
  let L : Matrix ((Fin r × Fin 1) ⊕ (Fin 1 × Fin K)) ((Fin d × Fin 1) ⊕ (Fin 1 × Fin K)) ℝ :=
    Matrix.fromBlocks (leftInverseOfFullColRank C ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 0 1
  have hLM : L * M = 1 := by
    simp only [L, M, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero,
      zero_add, ← Matrix.mul_kronecker_mul,
      leftInverseOfFullColRank_mul (by simpa using hC : C.rank = Fintype.card (Fin r)),
      Matrix.mul_one, Matrix.one_kronecker_one, Matrix.fromBlocks_one]
  have hfac : unitActiveJacobianTranspose V W σ' (C * Xr) i =
      M * unitActiveJacobianTranspose (V * C) W σ' Xr i := by
    ext (⟨j, u⟩ | ⟨u, c⟩) ⟨s, c'⟩
    · simp only [M, unitActiveJacobianTranspose, sampleActDerivDiag_mul_eq,
        Matrix.fromRows_apply_inl, Matrix.mul_apply,
        Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, Fintype.sum_prod_type]
      rw [Finset.sum_comm, Finset.sum_eq_single u]
      · simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, mul_one, Matrix.mul_assoc,
          Matrix.mul_apply]
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro l _; ring
      · intro u' _ hu'; rw [Subsingleton.elim u' u] at hu'; exact absurd rfl hu'
      · intro hu; exact absurd (Finset.mem_univ u) hu
    · simp only [M, unitActiveJacobianTranspose, sampleActDerivDiag_mul_eq,
        Matrix.fromRows_apply_inr, Matrix.mul_apply, Fintype.sum_sum_type,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul,
        Finset.sum_const_zero, zero_add, Matrix.one_apply, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      have hV : Matrix.replicateRow (Fin 1) (V i) * C =
          Matrix.replicateRow (Fin 1) ((V * C) i) := by
        ext _ l; simp [Matrix.mul_apply]
      rw [← hV, Matrix.mul_assoc, Matrix.mul_assoc]
  rw [hfac]
  refine le_antisymm (Matrix.rank_mul_le_right M _) ?_
  calc (unitActiveJacobianTranspose (V * C) W σ' Xr i).rank
      = ((L * M) * unitActiveJacobianTranspose (V * C) W σ' Xr i).rank := by
          rw [hLM, Matrix.one_mul]
    _ = (L * (M * unitActiveJacobianTranspose (V * C) W σ' Xr i)).rank := by
          rw [Matrix.mul_assoc]
    _ ≤ (M * unitActiveJacobianTranspose (V * C) W σ' Xr i).rank := Matrix.rank_mul_le_right L _

/-- Full-column-rank factorization $X = C \widetilde{X}$ of any data matrix
$X \in \mathbb{R}^{d \times N}$ through $r = \mathrm{rank}(X)$. -/
theorem exists_fullColRank_factorization {d N : ℕ} (X : Matrix (Fin d) (Fin N) ℝ) :
    ∃ (C : Matrix (Fin d) (Fin X.rank) ℝ) (Xr : Matrix (Fin X.rank) (Fin N) ℝ),
      X = C * Xr ∧ C.rank = X.rank ∧ Xr.rank = X.rank := by
  let U : Submodule ℝ (Fin d → ℝ) := LinearMap.range X.mulVecLin
  let b : Module.Basis (Fin X.rank) ℝ U := Module.finBasis ℝ U
  let C : Matrix (Fin d) (Fin X.rank) ℝ := Matrix.of fun j k ↦ (b k : Fin d → ℝ) j
  let col : Fin N → U := fun s ↦
    ⟨fun j ↦ X j s, ⟨Pi.single s 1, by ext j; simp [Matrix.mulVec_single]⟩⟩
  let Xr : Matrix (Fin X.rank) (Fin N) ℝ := Matrix.of fun k s ↦ b.repr (col s) k
  have hCX : X = C * Xr := by
    ext j s
    have hrepr : ∑ k : Fin X.rank, b.repr (col s) k • (b k : Fin d → ℝ) = (col s : Fin d → ℝ) := by
      simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using
        congrArg Subtype.val (b.sum_repr (col s))
    have hj := congr_fun hrepr j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, col] at hj
    simpa only [C, Xr, Matrix.mul_apply, Matrix.of_apply, mul_comm] using hj.symm
  have hinj : Function.Injective C.mulVec := by
    intro w₁ w₂ hw
    have h0 : C *ᵥ (w₁ - w₂) = 0 := by rw [Matrix.mulVec_sub, hw, sub_self]
    have hsum : ∑ k : Fin X.rank, (w₁ - w₂) k • b k = 0 := by
      apply Subtype.ext
      ext j
      have hj := congr_fun h0 j
      simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, Submodule.coe_zero, Pi.zero_apply, C, Matrix.mulVec, dotProduct,
        Matrix.of_apply, mul_comm] using hj
    exact sub_eq_zero.mp (funext (Fintype.linearIndependent_iff.mp b.linearIndependent _ hsum))
  have hC_rk : C.rank = X.rank := by
    simpa using (C.rank_eq_card_iff_mulVec_injective).mpr hinj
  have hXr_rk : Xr.rank = X.rank := by
    refine le_antisymm (Xr.rank_le_card_height.trans (by simp)) ?_
    have h := Matrix.rank_mul_le_right C Xr
    rwa [← hCX] at h
  exact ⟨C, Xr, hCX, hC_rk, hXr_rk⟩

/-- Dead hidden neurons (`sampleActDerivDiag V σ' X i = 0`) have zero unit-network Jacobian. -/
theorem unitDatasetJacobianTranspose_eq_zero_of_sampleActDerivDiag_eq_zero {r m K N : ℕ}
    {V : Matrix (Fin m) (Fin r) ℝ} {W : Matrix (Fin K) (Fin m) ℝ} {σ' : ℝ → ℝ}
    {X : Matrix (Fin r) (Fin N) ℝ} {i : Fin m} (hi : sampleActDerivDiag V σ' X i = 0) :
    unitDatasetJacobianTranspose V W σ' X i = 0 := by
  ext (⟨i', j⟩ | ⟨i', c⟩) sc <;>
    simp [unitDatasetJacobianTranspose, unitActiveJacobianTranspose, hi]

end Papers.arxiv_2106_16225
