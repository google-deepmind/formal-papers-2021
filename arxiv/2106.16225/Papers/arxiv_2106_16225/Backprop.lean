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

public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Matrix.RowCol
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Matrix Derivatives and Backpropagation for Linear and Nonlinear Deep Neural Networks

This module formalizes the setup, row-wise and column-wise vectorization, matrix-derivative
calculus, deep linear and nonlinear feedforward architectures, and backpropagation equations from
Section 2, Appendix S1, and Appendix S2.5 of S. P. Singh, G. Bachmann, and T. Hofmann,
*Analytic Insights into Structure and Rank of Neural Network Hessian Maps* (`arXiv:2106.16225v2`)
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2106_16225.vecCol`, `Papers.arxiv_2106_16225.vecRow`,
  `Papers.arxiv_2106_16225.vecRowLinearEquiv`, `Papers.arxiv_2106_16225.vecCol_mul_mul`,
  `Papers.arxiv_2106_16225.vecRow_mul_mul`,
  `Papers.arxiv_2106_16225.hasFDerivAt_vecRow_mul_mul`,
  `Papers.arxiv_2106_16225.hasFDerivAt_vecCol_mul_mul`: vectorization, Kronecker triple-product
  identities, First Identification Theorem, and numerator-layout Fréchet derivatives.
* `Papers.arxiv_2106_16225.DeepLinearNet`, `Papers.arxiv_2106_16225.totalHiddenNeurons`,
  `Papers.arxiv_2106_16225.totalParams`, `Papers.arxiv_2106_16225.DeepLinearNet.weightChainFwd`,
  `Papers.arxiv_2106_16225.DeepLinearNet.weightChainBwd`,
  `Papers.arxiv_2106_16225.DeepLinearNet.prefixChain`,
  `Papers.arxiv_2106_16225.DeepLinearNet.suffixChain`,
  `Papers.arxiv_2106_16225.DeepLinearNet.endToEndMatrix`,
  `Papers.arxiv_2106_16225.DeepLinearNet.eval`: deep linear network architecture and chains.
* `Papers.arxiv_2106_16225.DeepLinearNet.sampleResidual`,
  `Papers.arxiv_2106_16225.DeepLinearNet.sampleLoss`,
  `Papers.arxiv_2106_16225.DeepLinearNet.layerJacobian`,
  `Papers.arxiv_2106_16225.DeepLinearNet.sampleGradLayer`,
  `Papers.arxiv_2106_16225.DeepLinearNet.residualCovariance`,
  `Papers.arxiv_2106_16225.DeepLinearNet.expectedGradLayer`: linear DNN loss, Jacobians, and
  backpropagation gradients verified via `HasFDerivAt`.
* `Papers.arxiv_2106_16225.NonlinearDNN`,
  `Papers.arxiv_2106_16225.NonlinearDNN.nonlinearLayerJacobian`,
  `Papers.arxiv_2106_16225.NonlinearDNN.nonlinearSampleGradLayer`,
  `Papers.arxiv_2106_16225.NonlinearDNN.hasFDerivAt_eval_updateLayer`,
  `Papers.arxiv_2106_16225.NonlinearDNN.hasFDerivAt_sampleLoss_updateLayer_vecRow`,
  `Papers.arxiv_2106_16225.exists_counterexample_eq_dnn_grad_omitted_actDerivDiag`: general
  nonlinear feedforward backpropagation, Fréchet derivative verification, and the repaired
  $\Lambda^k$ factor in Eq. `eq:dnn-grad`.

## Source correspondence

Corresponds to `main.tex` and
`supplementary.tex` (`arXiv:2106.16225v2`):
* Section 2 (`main.tex:122-155`) & Appendix S2.5 (`\label{supp:matrix-derivative}`,
  `supplementary.tex:317-358`, Eqs. `\label{eq:vects}`, `\label{eq:axb-kro}`,
  `\label{eq:matrix-derivative}`, Theorem 19 `supplementary.tex:346-352`): `vecCol`, `vecRow`,
  `vecRowLinearEquiv`, `vecCol_eq_vecRow_transpose`, `vecRow_eq_vecCol_transpose`,
  `vecCol_vecMulVec`, `vecCol_col_mul_row`, `vecCol_mul_mul`, `vecRow_mul_mul`,
  `kroneckerComm_mulVec_vecRow`, `hasFDerivAt_iff_fderiv_eq_toContinuousLinearMap`,
  `hasFDerivAt_vecRow_mul_mul`, `fderiv_vecRow_mul_mul`, `hasFDerivAt_vecCol_mul_mul`,
  `fderiv_vecCol_mul_mul`.
* Section 2 & Appendix S1 (`\label{supp:backprop}`, `supplementary.tex:34-57`,
  Eqs. `\label{eq:dnn-grad-linear}`, `\label{eq:supp-dnn-grad-linear}`, `\label{eq:dnn-grad}`):
  `DeepLinearNet`, `totalHiddenNeurons`, `totalParams`, `DeepLinearNet.weightChainFwd`,
  `DeepLinearNet.weightChainBwd`, `DeepLinearNet.endToEndMatrix_eq_mul_layer`,
  `DeepLinearNet.layerJacobian`, `DeepLinearNet.hasFDerivAt_eval_updateLayer`,
  `DeepLinearNet.transpose_layerJacobian_mul_one_mul_layerJacobian`,
  `DeepLinearNet.sampleGradLayer`, `DeepLinearNet.sampleGradLayer_eq_mul_sub_mul`,
  `DeepLinearNet.hasFDerivAt_sampleLoss_updateLayer_vecRow`, `DeepLinearNet.residualCovariance`,
  `DeepLinearNet.expectedGradLayer`, `NonlinearDNN`, `NonlinearDNN.hasFDerivAt_eval_updateLayer`,
  `NonlinearDNN.hasFDerivAt_sampleLoss_updateLayer_vecRow`,
  `NonlinearDNN.nonlinearSampleGradLayer_eq_mul_transpose`,
  `exists_counterexample_eq_dnn_grad_omitted_actDerivDiag`.
-/

@[expose] public section

namespace Papers.arxiv_2106_16225

open Matrix
open scoped Kronecker

/-! ### 1. Row-wise and column-wise vectorization and matrix derivatives -/

/-- Column-wise vectorization $\mathrm{vec}_c(A)$ of `A : Matrix m n R`. -/
def vecCol {R m n : Type*} (A : Matrix m n R) : n × m → R := A.vec

/-- Row-wise vectorization $\mathrm{vec}_r(A)$ of `A : Matrix m n R`. -/
def vecRow {R m n : Type*} (A : Matrix m n R) : m × n → R := Aᵀ.vec

section VecBasic
variable {R m n : Type*}

/-- Definitional expansion of `vecCol`. -/
theorem vecCol_def (A : Matrix m n R) : vecCol A = A.vec := by rfl

/-- Definitional expansion of `vecRow`. -/
theorem vecRow_def (A : Matrix m n R) : vecRow A = Aᵀ.vec := by rfl

@[simp, grind =]
theorem vecCol_apply (A : Matrix m n R) (ji : n × m) : vecCol A ji = A ji.2 ji.1 := by rfl

@[simp, grind =]
theorem vecRow_apply (A : Matrix m n R) (ij : m × n) : vecRow A ij = A ij.1 ij.2 := by rfl

/-- Column-wise vectorization of `A` equals row-wise vectorization of `Aᵀ`. -/
theorem vecCol_eq_vecRow_transpose (A : Matrix m n R) : vecCol A = vecRow Aᵀ := by rfl

/-- Row-wise vectorization of `A` equals column-wise vectorization of `Aᵀ`. -/
theorem vecRow_eq_vecCol_transpose (A : Matrix m n R) : vecRow A = vecCol Aᵀ := by rfl

@[simp]
theorem vecRow_inj {A B : Matrix m n R} : vecRow A = vecRow B ↔ A = B := by
  rw [vecRow_def, vecRow_def, Matrix.vec_inj, Matrix.transpose_inj]

@[simp, grind =]
theorem vecRow_zero [Zero R] : vecRow (0 : Matrix m n R) = 0 := by rfl

@[simp, grind =]
theorem vecRow_add [Add R] (A B : Matrix m n R) : vecRow (A + B) = vecRow A + vecRow B := by rfl

@[simp, grind =]
theorem vecRow_sub [Sub R] (A B : Matrix m n R) : vecRow (A - B) = vecRow A - vecRow B := by rfl

@[simp, grind =]
theorem vecRow_smul {S : Type*} [SMul S R] (c : S) (A : Matrix m n R) :
    vecRow (c • A) = c • vecRow A := by rfl

end VecBasic

/-- Row-wise vectorization `vecRow` bundled as `Matrix m n R ≃ₗ[R] (m × n → R)`. -/
def vecRowLinearEquiv (R m n : Type*) [Semiring R] : Matrix m n R ≃ₗ[R] (m × n → R) where
  toFun := vecRow
  invFun v := Matrix.of fun i j ↦ v (i, j)
  map_add' := vecRow_add
  map_smul' := vecRow_smul
  left_inv _ := rfl
  right_inv _ := rfl

section VecRowLinearEquiv
variable {R m n : Type*} [Semiring R]

@[simp, grind =] theorem vecRowLinearEquiv_apply (A : Matrix m n R) (ij : m × n) :
    vecRowLinearEquiv R m n A ij = A ij.1 ij.2 := by rfl

@[simp, grind =] theorem vecRowLinearEquiv_symm_apply (v : m × n → R) (i : m) (j : n) :
    (vecRowLinearEquiv R m n).symm v i j = v (i, j) := by rfl

@[simp] theorem vecRowLinearEquiv_symm_vecRow (A : Matrix m n R) :
    (vecRowLinearEquiv R m n).symm (vecRow A) = A := by rfl

@[simp] theorem vecRow_vecRowLinearEquiv_symm (v : m × n → R) :
    vecRow ((vecRowLinearEquiv R m n).symm v) = v := by rfl

@[simp] theorem vecCol_vecLinearEquiv_symm (v : n × m → R) :
    vecCol ((Matrix.vecLinearEquiv R m n).symm v) = v := by ext ⟨j, i⟩; simp [vecCol]

end VecRowLinearEquiv

section KroneckerVectorization

/-- Acting by `Matrix.kroneckerComm R n m` on `vecRow A` yields `vecRow Aᵀ`. -/
theorem kroneckerComm_mulVec_vecRow {R m n : Type*} [Semiring R]
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] (A : Matrix m n R) :
    Matrix.kroneckerComm R n m *ᵥ vecRow A = vecRow Aᵀ := by
  simpa [vecRow_def] using Matrix.kroneckerComm_mulVec_vec Aᵀ

/-- Column-wise vectorization of an outer product `Matrix.vecMulVec a b`. -/
theorem vecCol_vecMulVec {R m n : Type*} [CommSemiring R] (a : m → R) (b : n → R) :
    vecCol (Matrix.vecMulVec a b) = fun ji : n × m ↦ b ji.1 * a ji.2 := by
  ext ⟨j, i⟩; simp [vecCol_apply, Matrix.vecMulVec_apply, mul_comm]

/-- Column-wise vectorization of `Matrix.replicateCol (Fin 1) a * Matrix.replicateRow (Fin 1) b`. -/
theorem vecCol_col_mul_row {R m n : Type*} [CommSemiring R] (a : m → R) (b : n → R) :
    vecCol (Matrix.replicateCol (Fin 1) a * Matrix.replicateRow (Fin 1) b) =
      fun ji : n × m ↦ b ji.1 * a ji.2 := by
  ext ⟨j, i⟩; simp [vecCol_apply, Matrix.mul_apply, mul_comm]

/-- Column-wise triple-product Kronecker identity:
$\mathrm{vec}_c(A X B) = (B^\top \otimes A)\,\mathrm{vec}_c(X)$. -/
theorem vecCol_mul_mul {R m n p q : Type*} [CommSemiring R] [Fintype n] [Fintype p]
    (A : Matrix m n R) (X : Matrix n p R) (B : Matrix p q R) :
    vecCol (A * X * B) = (Bᵀ ⊗ₖ A) *ᵥ vecCol X := by
  simpa [vecCol_def] using (Matrix.kronecker_mulVec_vec A X Bᵀ).symm

/-- Row-wise triple-product Kronecker identity:
$\mathrm{vec}_r(A X B) = (A \otimes B^\top)\,\mathrm{vec}_r(X)$. -/
theorem vecRow_mul_mul {R m n p q : Type*} [CommSemiring R] [Fintype n] [Fintype p]
    (A : Matrix m n R) (X : Matrix n p R) (B : Matrix p q R) :
    vecRow (A * X * B) = (A ⊗ₖ Bᵀ) *ᵥ vecRow X := by
  calc vecRow (A * X * B) = vecCol (Bᵀ * Xᵀ * Aᵀ) := by
        simp [vecRow_eq_vecCol_transpose, Matrix.mul_assoc]
    _ = (A ⊗ₖ Bᵀ) *ᵥ vecRow X := by
        simpa [vecRow_eq_vecCol_transpose] using vecCol_mul_mul Bᵀ Xᵀ Aᵀ

end KroneckerVectorization

section MatrixDerivatives

/-- Two matrices over a semiring with equal matrix-vector actions on all vectors are equal. -/
theorem matrix_eq_of_mulVec_eq {R m n : Type*} [Semiring R] [Fintype n]
    {A B : Matrix m n R} (h : ∀ x : n → R, A *ᵥ x = B *ᵥ x) : A = B := by
  classical ext i j; simpa [Matrix.mulVec_single] using congr_fun (h (Pi.single j 1)) i

/-- **First Identification Theorem of vector calculus**: for `f : (n → ℝ) → (m → ℝ)`
differentiable at `x`, `HasFDerivAt f A.mulVecLin.toContinuousLinearMap x` holds if and only if
`fderiv ℝ f x = A.mulVecLin.toContinuousLinearMap`. -/
theorem hasFDerivAt_iff_fderiv_eq_toContinuousLinearMap {m n : Type*} [Fintype n]
    {f : (n → ℝ) → (m → ℝ)} {x : n → ℝ} (hf : DifferentiableAt ℝ f x) (A : Matrix m n ℝ) :
    HasFDerivAt f A.mulVecLin.toContinuousLinearMap x ↔
      fderiv ℝ f x = A.mulVecLin.toContinuousLinearMap :=
  ⟨HasFDerivAt.fderiv, fun h ↦ h ▸ hf.hasFDerivAt⟩

/-- Uniqueness of the Jacobian matrix in the First Identification Theorem. -/
theorem eq_of_fderiv_apply_eq_mulVec {m n : Type*} [Fintype n]
    {f : (n → ℝ) → (m → ℝ)} {x : n → ℝ} {A B : Matrix m n ℝ}
    (hA : ∀ dx : n → ℝ, fderiv ℝ f x dx = A *ᵥ dx)
    (hB : ∀ dx : n → ℝ, fderiv ℝ f x dx = B *ᵥ dx) : A = B :=
  matrix_eq_of_mulVec_eq fun dx ↦ (hA dx).symm.trans (hB dx)

/-- **Row-wise matrix derivative rule** $\frac{\partial (A X B)}{\partial X} = A \otimes B^\top$. -/
theorem hasFDerivAt_vecRow_mul_mul {m n p q : Type*} [Fintype n] [Fintype p]
    (A : Matrix m n ℝ) (B : Matrix p q ℝ) (v : n × p → ℝ) :
    HasFDerivAt (fun w : n × p → ℝ ↦ vecRow (A * (vecRowLinearEquiv ℝ n p).symm w * B))
      ((A ⊗ₖ Bᵀ).mulVecLin).toContinuousLinearMap v := by
  have hfun : (fun w : n × p → ℝ ↦ vecRow (A * (vecRowLinearEquiv ℝ n p).symm w * B)) =
      ⇑((A ⊗ₖ Bᵀ).mulVecLin).toContinuousLinearMap := by
    ext w ij; rw [vecRow_mul_mul, vecRow_vecRowLinearEquiv_symm]; rfl
  rw [hfun]; exact (((A ⊗ₖ Bᵀ).mulVecLin).toContinuousLinearMap).hasFDerivAt

/-- **Row-wise matrix derivative formula** via `fderiv`. -/
theorem fderiv_vecRow_mul_mul {m n p q : Type*} [Fintype n] [Fintype p]
    (A : Matrix m n ℝ) (B : Matrix p q ℝ) (v : n × p → ℝ) :
    fderiv ℝ (fun w : n × p → ℝ ↦ vecRow (A * (vecRowLinearEquiv ℝ n p).symm w * B)) v =
      ((A ⊗ₖ Bᵀ).mulVecLin).toContinuousLinearMap :=
  (hasFDerivAt_vecRow_mul_mul A B v).fderiv

/-- **Column-wise matrix derivative rule**
$\frac{\partial \mathrm{vec}_c(A X B)}{\partial \mathrm{vec}_c(X)^\top} = B^\top \otimes A$. -/
theorem hasFDerivAt_vecCol_mul_mul {m n p q : Type*} [Fintype n] [Fintype p]
    (A : Matrix m n ℝ) (B : Matrix p q ℝ) (v : p × n → ℝ) :
    HasFDerivAt (fun w : p × n → ℝ ↦ vecCol (A * (Matrix.vecLinearEquiv ℝ n p).symm w * B))
      ((Bᵀ ⊗ₖ A).mulVecLin).toContinuousLinearMap v := by
  have hfun : (fun w : p × n → ℝ ↦ vecCol (A * (Matrix.vecLinearEquiv ℝ n p).symm w * B)) =
      ⇑((Bᵀ ⊗ₖ A).mulVecLin).toContinuousLinearMap := by
    ext w ji; rw [vecCol_mul_mul, vecCol_vecLinearEquiv_symm]; rfl
  rw [hfun]; exact (((Bᵀ ⊗ₖ A).mulVecLin).toContinuousLinearMap).hasFDerivAt

/-- **Column-wise matrix derivative formula** via `fderiv`. -/
theorem fderiv_vecCol_mul_mul {m n p q : Type*} [Fintype n] [Fintype p]
    (A : Matrix m n ℝ) (B : Matrix p q ℝ) (v : p × n → ℝ) :
    fderiv ℝ (fun w : p × n → ℝ ↦ vecCol (A * (Matrix.vecLinearEquiv ℝ n p).symm w * B)) v =
      ((Bᵀ ⊗ₖ A).mulVecLin).toContinuousLinearMap :=
  (hasFDerivAt_vecCol_mul_mul A B v).fderiv

end MatrixDerivatives

/-! ### 2. Deep linear neural network architecture and weight product chains -/

/-- A deep linear neural network of depth `L` and layer widths `M : Fin (L + 1) → ℕ`. -/
@[ext]
structure DeepLinearNet (L : ℕ) (M : Fin (L + 1) → ℕ) where
  /-- The layer weight matrices `W^l ∈ ℝ^{M_l × M_{l-1}}` indexed by `l : Fin L`. -/
  weights : ∀ l : Fin L, Matrix (Fin (M l.succ)) (Fin (M l.castSucc)) ℝ

/-- Total number of hidden neurons $M = \sum_{l=1}^{L-1} M_l$. -/
def totalHiddenNeurons (L : ℕ) (M : Fin (L + 1) → ℕ) : ℕ :=
  ∑ l : Fin (L - 1), M ⟨l.1 + 1, by omega⟩

/-- Definitional expansion of `totalHiddenNeurons`. -/
theorem totalHiddenNeurons_def (L : ℕ) (M : Fin (L + 1) → ℕ) :
    totalHiddenNeurons L M = ∑ l : Fin (L - 1), M ⟨l.1 + 1, by omega⟩ := by rfl

/-- Total number of scalar weight parameters $p = \sum_{l=1}^L M_l M_{l-1}$. -/
def totalParams (L : ℕ) (M : Fin (L + 1) → ℕ) : ℕ :=
  ∑ l : Fin L, M l.succ * M l.castSucc

/-- Definitional expansion of `totalParams`. -/
theorem totalParams_def (L : ℕ) (M : Fin (L + 1) → ℕ) :
    totalParams L M = ∑ l : Fin L, M l.succ * M l.castSucc := by rfl

namespace DeepLinearNet

variable {L : ℕ} {M : Fin (L + 1) → ℕ}

/-- Forward weight matrix product chain indexed by natural-number target depth `b < L + 1`. -/
def weightChainByDepth (W : DeepLinearNet L M) :
    (b : ℕ) → (hb : b < L + 1) → (i : Fin (L + 1)) → Matrix (Fin (M ⟨b, hb⟩)) (Fin (M i)) ℝ
  | 0, hb, i =>
    if h : i = ⟨0, hb⟩ then h ▸ (1 : Matrix (Fin (M ⟨0, hb⟩)) (Fin (M ⟨0, hb⟩)) ℝ) else 0
  | b + 1, hb, i =>
    if h : i = ⟨b + 1, hb⟩ then h ▸ (1 : Matrix (Fin (M ⟨b + 1, hb⟩)) (Fin (M ⟨b + 1, hb⟩)) ℝ)
    else
      (show Matrix (Fin (M ⟨b + 1, hb⟩)) (Fin (M ⟨b, Nat.lt_of_succ_lt hb⟩)) ℝ from
        W.weights ⟨b, Nat.lt_of_succ_lt_succ hb⟩) *
        weightChainByDepth W b (Nat.lt_of_succ_lt hb) i

/-- The forward weight matrix product chain $W^{j:i+1} = W^j W^{j-1} \cdots W^{i+1}$ for `i ≤ j`. -/
def weightChainFwd (W : DeepLinearNet L M) (j i : Fin (L + 1)) (_ : i ≤ j) :
    Matrix (Fin (M j)) (Fin (M i)) ℝ := weightChainByDepth W j.1 j.2 i

/-- The forward weight chain is proof-irrelevant in the inequality witness `h : i ≤ j`. -/
theorem weightChainFwd_congr (W : DeepLinearNet L M) {j i : Fin (L + 1)} (h₁ h₂ : i ≤ j) :
    W.weightChainFwd j i h₁ = W.weightChainFwd j i h₂ := by rfl

@[simp, grind =] theorem weightChainFwd_self (W : DeepLinearNet L M) (i : Fin (L + 1))
    (h : i ≤ i := le_rfl) : W.weightChainFwd i i h = 1 := by
  rcases i with ⟨_ | b, hb⟩
  · simp [weightChainFwd, weightChainByDepth]; rfl
  · simp [weightChainFwd, weightChainByDepth]

/-- Extending a forward weight chain on the left by layer `l : Fin L` left-multiplies by
`W.weights l`. -/
theorem weightChainFwd_succ_left (W : DeepLinearNet L M) (l : Fin L) {i : Fin (L + 1)}
    (h : i ≤ l.castSucc) :
    W.weightChainFwd l.succ i (h.trans (Fin.castSucc_le_succ l)) =
      W.weights l * W.weightChainFwd l.castSucc i h := by
  have hne : i ≠ ⟨l.1 + 1, l.succ.2⟩ := ne_of_lt (lt_of_le_of_lt h l.castSucc_lt_succ)
  simp [weightChainFwd, weightChainByDepth, hne]

@[simp, grind =] theorem weightChainFwd_single (W : DeepLinearNet L M) (l : Fin L)
    (h : l.castSucc ≤ l.succ := Fin.castSucc_le_succ l) :
    W.weightChainFwd l.succ l.castSucc h = W.weights l := by
  rw [weightChainFwd_congr W h (le_rfl.trans (Fin.castSucc_le_succ l)),
    weightChainFwd_succ_left W l le_rfl, weightChainFwd_self, Matrix.mul_one]

/-- Associative composition of forward weight product chains:
$W^{j:m+1} W^{m:i+1} = W^{j:i+1}$ for `i ≤ m` and `m ≤ j`. -/
theorem weightChainFwd_mul (W : DeepLinearNet L M) {i m j : Fin (L + 1)}
    (h₁ : i ≤ m) (h₂ : m ≤ j) :
    W.weightChainFwd j m h₂ * W.weightChainFwd m i h₁ =
      W.weightChainFwd j i (h₁.trans h₂) := by
  rcases j with ⟨b, hb⟩
  induction b generalizing m with
  | zero =>
    have hm : m = ⟨0, hb⟩ := le_antisymm h₂ (Fin.zero_le m)
    subst hm; rw [weightChainFwd_self, Matrix.one_mul]
  | succ b ih =>
    let l : Fin L := ⟨b, Nat.lt_of_succ_lt_succ hb⟩
    rcases eq_or_lt_of_le h₂ with rfl | hmlt
    · rw [weightChainFwd_self, Matrix.one_mul]
    · have hmle : m ≤ l.castSucc := Nat.le_of_lt_succ hmlt
      have hih : W.weightChainFwd l.castSucc m hmle * W.weightChainFwd m i h₁ =
          W.weightChainFwd l.castSucc i (h₁.trans hmle) := ih h₁ l.castSucc.2 hmle
      change W.weightChainFwd l.succ m (hmle.trans (Fin.castSucc_le_succ l)) *
          W.weightChainFwd m i h₁ =
        W.weightChainFwd l.succ i ((h₁.trans hmle).trans (Fin.castSucc_le_succ l))
      rw [weightChainFwd_succ_left W l hmle, weightChainFwd_succ_left W l (h₁.trans hmle),
        Matrix.mul_assoc, hih]

/-- Extending a forward weight chain on the right by layer `l : Fin L` right-multiplies by
`W.weights l`. -/
theorem weightChainFwd_succ_right (W : DeepLinearNet L M) {j : Fin (L + 1)} (l : Fin L)
    (h : l.succ ≤ j) :
    W.weightChainFwd j l.castSucc ((Fin.castSucc_le_succ l).trans h) =
      W.weightChainFwd j l.succ h * W.weights l := by
  rw [← weightChainFwd_single W l (Fin.castSucc_le_succ l),
    weightChainFwd_mul W (Fin.castSucc_le_succ l) h]

/-- The transposed backward weight product chain
$W^{i+1:j} = (W^{j:i+1})^\top = (W^{i+1})^\top \cdots (W^j)^\top$ for `i ≤ j`. -/
def weightChainBwd (W : DeepLinearNet L M) (i j : Fin (L + 1)) (h : i ≤ j) :
    Matrix (Fin (M i)) (Fin (M j)) ℝ := (W.weightChainFwd j i h)ᵀ

/-- Proof-irrelevance of `weightChainBwd` in the inequality witness `h : i ≤ j`. -/
theorem weightChainBwd_congr (W : DeepLinearNet L M) {i j : Fin (L + 1)} (h₁ h₂ : i ≤ j) :
    W.weightChainBwd i j h₁ = W.weightChainBwd i j h₂ := by rfl

@[simp, grind =] theorem transpose_weightChainFwd (W : DeepLinearNet L M) (j i : Fin (L + 1))
    (h : i ≤ j) : (W.weightChainFwd j i h)ᵀ = W.weightChainBwd i j h := by rfl

@[simp, grind =] theorem transpose_weightChainBwd (W : DeepLinearNet L M) (i j : Fin (L + 1))
    (h : i ≤ j) : (W.weightChainBwd i j h)ᵀ = W.weightChainFwd j i h := Matrix.transpose_transpose _

@[simp, grind =] theorem weightChainBwd_self (W : DeepLinearNet L M) (i : Fin (L + 1))
    (h : i ≤ i := le_rfl) : W.weightChainBwd i i h = 1 := by
  rw [weightChainBwd, weightChainFwd_self, Matrix.transpose_one]

@[simp, grind =] theorem weightChainBwd_single (W : DeepLinearNet L M) (l : Fin L)
    (h : l.castSucc ≤ l.succ := Fin.castSucc_le_succ l) :
    W.weightChainBwd l.castSucc l.succ h = (W.weights l)ᵀ := by
  rw [weightChainBwd, weightChainFwd_single]

/-- Associative composition of backward weight product chains:
$W^{i+1:m} W^{m+1:j} = W^{i+1:j}$ for `i ≤ m` and `m ≤ j`. -/
theorem weightChainBwd_mul (W : DeepLinearNet L M) {i m j : Fin (L + 1)}
    (h₁ : i ≤ m) (h₂ : m ≤ j) :
    W.weightChainBwd i m h₁ * W.weightChainBwd m j h₂ =
      W.weightChainBwd i j (h₁.trans h₂) := by
  rw [weightChainBwd, weightChainBwd, weightChainBwd, ← Matrix.transpose_mul,
    weightChainFwd_mul W h₁ h₂]

/-- Prefix forward weight chain $W^{k-1:1}$ before layer `k : Fin L`. -/
def prefixChain (W : DeepLinearNet L M) (k : Fin L) :
    Matrix (Fin (M k.castSucc)) (Fin (M 0)) ℝ := W.weightChainFwd k.castSucc 0 (Fin.zero_le _)

/-- Prefix transposed weight chain $W^{1:k-1} = (W^{k-1:1})^\top$ before layer `k : Fin L`. -/
def prefixChainBwd (W : DeepLinearNet L M) (k : Fin L) :
    Matrix (Fin (M 0)) (Fin (M k.castSucc)) ℝ := (W.prefixChain k)ᵀ

/-- Suffix forward weight chain $W^{L:k+1}$ after layer `k : Fin L`. -/
def suffixChain (W : DeepLinearNet L M) (k : Fin L) :
    Matrix (Fin (M (Fin.last L))) (Fin (M k.succ)) ℝ :=
  W.weightChainFwd (Fin.last L) k.succ (Fin.le_last _)

/-- Suffix transposed weight chain $W^{k+1:L} = (W^{L:k+1})^\top$ after layer `k : Fin L`. -/
def suffixChainBwd (W : DeepLinearNet L M) (k : Fin L) :
    Matrix (Fin (M k.succ)) (Fin (M (Fin.last L))) ℝ := (W.suffixChain k)ᵀ

/-- End-to-end linear network matrix $W^{L:1} = W^L W^{L-1} \cdots W^1$. -/
def endToEndMatrix (W : DeepLinearNet L M) :
    Matrix (Fin (M (Fin.last L))) (Fin (M 0)) ℝ := W.weightChainFwd (Fin.last L) 0 (Fin.zero_le _)

/-- Forward evaluation $F_\theta(x) = W^{L:1} x$ of a deep linear neural network. -/
def eval (W : DeepLinearNet L M) (x : Fin (M 0) → ℝ) : Fin (M (Fin.last L)) → ℝ :=
  W.endToEndMatrix *ᵥ x

/-- Definitional expansion of `DeepLinearNet.eval`. -/
theorem eval_def (W : DeepLinearNet L M) (x : Fin (M 0) → ℝ) :
    W.eval x = W.endToEndMatrix *ᵥ x := rfl

/-- Definitional expansion of `DeepLinearNet.prefixChain`. -/
theorem prefixChain_def (W : DeepLinearNet L M) (k : Fin L) :
    W.prefixChain k = W.weightChainFwd k.castSucc 0 (Fin.zero_le _) := by rfl

/-- Definitional expansion of `DeepLinearNet.prefixChainBwd`. -/
theorem prefixChainBwd_def (W : DeepLinearNet L M) (k : Fin L) :
    W.prefixChainBwd k = W.weightChainBwd 0 k.castSucc (Fin.zero_le _) := by rfl

/-- Definitional expansion of `DeepLinearNet.suffixChain`. -/
theorem suffixChain_def (W : DeepLinearNet L M) (k : Fin L) :
    W.suffixChain k = W.weightChainFwd (Fin.last L) k.succ (Fin.le_last _) := by rfl

/-- Definitional expansion of `DeepLinearNet.suffixChainBwd`. -/
theorem suffixChainBwd_def (W : DeepLinearNet L M) (k : Fin L) :
    W.suffixChainBwd k = W.weightChainBwd k.succ (Fin.last L) (Fin.le_last _) := by rfl

/-- Definitional expansion of `DeepLinearNet.endToEndMatrix`. -/
theorem endToEndMatrix_def (W : DeepLinearNet L M) :
    W.endToEndMatrix = W.weightChainFwd (Fin.last L) 0 (Fin.zero_le _) := by rfl

@[simp, grind =] theorem transpose_prefixChain (W : DeepLinearNet L M) (k : Fin L) :
    (W.prefixChain k)ᵀ = W.prefixChainBwd k := by rfl

@[simp, grind =] theorem transpose_prefixChainBwd (W : DeepLinearNet L M) (k : Fin L) :
    (W.prefixChainBwd k)ᵀ = W.prefixChain k := Matrix.transpose_transpose _

@[simp, grind =] theorem transpose_suffixChain (W : DeepLinearNet L M) (k : Fin L) :
    (W.suffixChain k)ᵀ = W.suffixChainBwd k := by rfl

@[simp, grind =] theorem transpose_suffixChainBwd (W : DeepLinearNet L M) (k : Fin L) :
    (W.suffixChainBwd k)ᵀ = W.suffixChain k := Matrix.transpose_transpose _

/-- Layer factorization of the end-to-end matrix around any layer `k : Fin L`:
$W^{L:1} = W^{L:k+1} W^k W^{k-1:1}$. -/
theorem endToEndMatrix_eq_mul_layer (W : DeepLinearNet L M) (k : Fin L) :
    W.endToEndMatrix = W.suffixChain k * W.weights k * W.prefixChain k := by
  rw [suffixChain, prefixChain, endToEndMatrix,
    ← weightChainFwd_single W k (Fin.castSucc_le_succ k),
    weightChainFwd_mul W (Fin.castSucc_le_succ k) (Fin.le_last k.succ),
    weightChainFwd_mul W (Fin.zero_le k.castSucc) ((Fin.castSucc_le_succ k).trans (Fin.le_last _))]

/-- Decomposition of `prefixChain k` around an upstream layer `l < k`. -/
theorem prefixChain_eq_mul_of_lt (W : DeepLinearNet L M) {l k : Fin L} (hlk : l < k) :
    W.prefixChain k = W.weightChainFwd k.castSucc l.succ hlk * W.weights l * W.prefixChain l := by
  have h1 : l.succ ≤ k.castSucc := hlk
  rw [prefixChain, prefixChain, ← weightChainFwd_single W l (Fin.castSucc_le_succ l),
    weightChainFwd_mul W (Fin.castSucc_le_succ l) h1,
    weightChainFwd_mul W (Fin.zero_le l.castSucc) ((Fin.castSucc_le_succ l).trans h1)]

/-- Decomposition of `suffixChain k` around a downstream layer `k < l`. -/
theorem suffixChain_eq_mul_of_lt (W : DeepLinearNet L M) {k l : Fin L} (hkl : k < l) :
    W.suffixChain k = W.suffixChain l * W.weights l * W.weightChainFwd l.castSucc k.succ hkl := by
  have h1 : k.succ ≤ l.castSucc := hkl
  rw [suffixChain, suffixChain, ← weightChainFwd_single W l (Fin.castSucc_le_succ l),
    weightChainFwd_mul W (Fin.castSucc_le_succ l) (Fin.le_last l.succ),
    weightChainFwd_mul W h1 ((Fin.castSucc_le_succ l).trans (Fin.le_last _))]

/-- Updating a single layer `k : Fin L` of `W` with `Wk`. -/
def updateLayer (W : DeepLinearNet L M) (k : Fin L)
    (Wk : Matrix (Fin (M k.succ)) (Fin (M k.castSucc)) ℝ) : DeepLinearNet L M where
  weights l := if h : l = k then h ▸ Wk else W.weights l

@[simp, grind =] theorem updateLayer_self (W : DeepLinearNet L M) (k : Fin L) :
    W.updateLayer k (W.weights k) = W := by
  ext l i j; by_cases h : l = k <;> [subst h; skip] <;> simp [updateLayer, *]

@[simp, grind =] theorem weights_updateLayer_same (W : DeepLinearNet L M) (k : Fin L)
    (Wk : Matrix (Fin (M k.succ)) (Fin (M k.castSucc)) ℝ) :
    (W.updateLayer k Wk).weights k = Wk := by simp [updateLayer]

/-- Evaluating `(W.updateLayer k Wk).weights l` for `l ≠ k` returns `W.weights l`. -/
theorem weights_updateLayer_of_ne (W : DeepLinearNet L M) {k l : Fin L} (h : l ≠ k)
    (Wk : Matrix (Fin (M k.succ)) (Fin (M k.castSucc)) ℝ) :
    (W.updateLayer k Wk).weights l = W.weights l := by simp [updateLayer, h]

/-- Forward weight chains strictly below layer `l` are unaffected by updating layer `l`. -/
theorem weightChainFwd_updateLayer_of_le_castSucc (W : DeepLinearNet L M) (l : Fin L)
    (Wl : Matrix (Fin (M l.succ)) (Fin (M l.castSucc)) ℝ) {j i : Fin (L + 1)}
    (hij : i ≤ j) (hjl : j ≤ l.castSucc) :
    (W.updateLayer l Wl).weightChainFwd j i hij = W.weightChainFwd j i hij := by
  rcases j with ⟨b, hb⟩
  induction b with
  | zero =>
    have hi : i = ⟨0, hb⟩ := le_antisymm hij (Fin.zero_le i)
    subst hi; rw [weightChainFwd_self, weightChainFwd_self]
  | succ b ih =>
    let m : Fin L := ⟨b, Nat.lt_of_succ_lt_succ hb⟩
    rcases eq_or_lt_of_le hij with rfl | hilt
    · rw [weightChainFwd_self, weightChainFwd_self]
    · have hile : i ≤ m.castSucc := Nat.le_of_lt_succ hilt
      have hml : m < l := hjl
      have hih : (W.updateLayer l Wl).weightChainFwd m.castSucc i hile =
          W.weightChainFwd m.castSucc i hile := ih m.castSucc.2 hile (le_of_lt hml)
      change (W.updateLayer l Wl).weightChainFwd m.succ i (hile.trans (Fin.castSucc_le_succ m)) =
        W.weightChainFwd m.succ i (hile.trans (Fin.castSucc_le_succ m))
      rw [weightChainFwd_succ_left (W.updateLayer l Wl) m hile,
        weightChainFwd_succ_left W m hile, weights_updateLayer_of_ne W (ne_of_lt hml) Wl, hih]

/-- Forward weight chains strictly above layer `l` are unaffected by updating layer `l`. -/
theorem weightChainFwd_updateLayer_of_succ_le (W : DeepLinearNet L M) (l : Fin L)
    (Wl : Matrix (Fin (M l.succ)) (Fin (M l.castSucc)) ℝ) {j i : Fin (L + 1)}
    (hij : i ≤ j) (hli : l.succ ≤ i) :
    (W.updateLayer l Wl).weightChainFwd j i hij = W.weightChainFwd j i hij := by
  rcases j with ⟨b, hb⟩
  induction b with
  | zero =>
    have hi : i = ⟨0, hb⟩ := le_antisymm hij (Fin.zero_le i)
    subst hi; rw [weightChainFwd_self, weightChainFwd_self]
  | succ b ih =>
    let m : Fin L := ⟨b, Nat.lt_of_succ_lt_succ hb⟩
    rcases eq_or_lt_of_le hij with rfl | hilt
    · rw [weightChainFwd_self, weightChainFwd_self]
    · have hile : i ≤ m.castSucc := Nat.le_of_lt_succ hilt
      have hlm : l < m :=
        Fin.castSucc_lt_castSucc_iff.mp (lt_of_lt_of_le l.castSucc_lt_succ (hli.trans hile))
      have hih : (W.updateLayer l Wl).weightChainFwd m.castSucc i hile =
          W.weightChainFwd m.castSucc i hile := ih m.castSucc.2 hile
      change (W.updateLayer l Wl).weightChainFwd m.succ i (hile.trans (Fin.castSucc_le_succ m)) =
        W.weightChainFwd m.succ i (hile.trans (Fin.castSucc_le_succ m))
      rw [weightChainFwd_succ_left (W.updateLayer l Wl) m hile,
        weightChainFwd_succ_left W m hile, weights_updateLayer_of_ne W (ne_of_gt hlm) Wl, hih]

/-- Updating layer `l` leaves `prefixChain k` unchanged whenever `k ≤ l`. -/
theorem prefixChain_updateLayer_of_le (W : DeepLinearNet L M) {k l : Fin L} (hkl : k ≤ l)
    (Wl : Matrix (Fin (M l.succ)) (Fin (M l.castSucc)) ℝ) :
    (W.updateLayer l Wl).prefixChain k = W.prefixChain k :=
  weightChainFwd_updateLayer_of_le_castSucc W l Wl (Fin.zero_le _)
    (Fin.castSucc_le_castSucc_iff.mpr hkl)

/-- Updating layer `l` leaves `suffixChain k` unchanged whenever `l ≤ k`. -/
theorem suffixChain_updateLayer_of_le (W : DeepLinearNet L M) {l k : Fin L} (hlk : l ≤ k)
    (Wl : Matrix (Fin (M l.succ)) (Fin (M l.castSucc)) ℝ) :
    (W.updateLayer l Wl).suffixChain k = W.suffixChain k :=
  weightChainFwd_updateLayer_of_succ_le W l Wl (Fin.le_last _) (Fin.succ_le_succ_iff.mpr hlk)

@[simp, grind =] theorem prefixChain_updateLayer_same (W : DeepLinearNet L M) (k : Fin L)
    (Wk : Matrix (Fin (M k.succ)) (Fin (M k.castSucc)) ℝ) :
    (W.updateLayer k Wk).prefixChain k = W.prefixChain k :=
  prefixChain_updateLayer_of_le W le_rfl Wk

@[simp, grind =] theorem suffixChain_updateLayer_same (W : DeepLinearNet L M) (k : Fin L)
    (Wk : Matrix (Fin (M k.succ)) (Fin (M k.castSucc)) ℝ) :
    (W.updateLayer k Wk).suffixChain k = W.suffixChain k :=
  suffixChain_updateLayer_of_le W le_rfl Wk

@[simp, grind =] theorem endToEndMatrix_updateLayer (W : DeepLinearNet L M) (k : Fin L)
    (Wk : Matrix (Fin (M k.succ)) (Fin (M k.castSucc)) ℝ) :
    (W.updateLayer k Wk).endToEndMatrix = W.suffixChain k * Wk * W.prefixChain k := by
  rw [endToEndMatrix_eq_mul_layer (W.updateLayer k Wk) k, suffixChain_updateLayer_same,
    weights_updateLayer_same, prefixChain_updateLayer_same]

/-- Formula for `(W.updateLayer l Wl).prefixChain k` when `l < k`. -/
theorem prefixChain_updateLayer_of_lt (W : DeepLinearNet L M) {l k : Fin L} (hlk : l < k)
    (Wl : Matrix (Fin (M l.succ)) (Fin (M l.castSucc)) ℝ) :
    (W.updateLayer l Wl).prefixChain k =
      W.weightChainFwd k.castSucc l.succ hlk * Wl * W.prefixChain l := by
  rw [prefixChain_eq_mul_of_lt (W.updateLayer l Wl) hlk,
    weightChainFwd_updateLayer_of_succ_le W l Wl hlk le_rfl,
    weights_updateLayer_same, prefixChain_updateLayer_same]

/-- Formula for `(W.updateLayer l Wl).suffixChain k` when `k < l`. -/
theorem suffixChain_updateLayer_of_lt (W : DeepLinearNet L M) {k l : Fin L} (hkl : k < l)
    (Wl : Matrix (Fin (M l.succ)) (Fin (M l.castSucc)) ℝ) :
    (W.updateLayer l Wl).suffixChain k =
      W.suffixChain l * Wl * W.weightChainFwd l.castSucc k.succ hkl := by
  rw [suffixChain_eq_mul_of_lt (W.updateLayer l Wl) hkl,
    suffixChain_updateLayer_same, weights_updateLayer_same,
    weightChainFwd_updateLayer_of_le_castSucc W l Wl hkl le_rfl]

/-! ### 3. Squared loss, residual, covariances, and backpropagation gradients -/

/-- Sample prediction residual $\delta_{x,y} = \hat y - y = F_\theta(x) - y$ at `(x, y)`. -/
def sampleResidual (W : DeepLinearNet L M) (x : Fin (M 0) → ℝ)
    (y : Fin (M (Fin.last L)) → ℝ) : Fin (M (Fin.last L)) → ℝ := W.eval x - y

/-- Sample mean-squared-error loss $\ell_{x,y}(\theta) = \frac{1}{2} \|y - F_\theta(x)\|^2$. -/
noncomputable def sampleLoss (W : DeepLinearNet L M) (x : Fin (M 0) → ℝ)
    (y : Fin (M (Fin.last L)) → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ c : Fin (M (Fin.last L)), (y c - W.eval x c) ^ 2

@[simp, grind =] theorem sampleResidual_apply (W : DeepLinearNet L M) (x : Fin (M 0) → ℝ)
    (y : Fin (M (Fin.last L)) → ℝ) (c : Fin (M (Fin.last L))) :
    W.sampleResidual x y c = W.eval x c - y c := by rfl

/-- Layer-`k` Jacobian matrix $\nabla_{W^k} F(x) = W^{L:k+1} \otimes (x^\top W^{1:k-1})$. -/
def layerJacobian (W : DeepLinearNet L M) (k : Fin L) (x : Fin (M 0) → ℝ) :
    Matrix (Fin (M (Fin.last L))) (Fin (M k.succ) × Fin (M k.castSucc)) ℝ :=
  (W.suffixChain k ⊗ₖ Matrix.replicateRow (Fin 1) (W.prefixChain k *ᵥ x)).submatrix
    (fun c ↦ (c, 0)) id

@[simp, grind =] theorem layerJacobian_apply (W : DeepLinearNet L M) (k : Fin L)
    (x : Fin (M 0) → ℝ) (c : Fin (M (Fin.last L))) (ij : Fin (M k.succ) × Fin (M k.castSucc)) :
    W.layerJacobian k x c ij = W.suffixChain k c ij.1 * (W.prefixChain k *ᵥ x) ij.2 := by
  simp [layerJacobian]

/-- Acting by `W.layerJacobian k x` on `vecRow ΔWk` evaluates
`(W.suffixChain k * ΔWk * W.prefixChain k) *ᵥ x`. -/
theorem layerJacobian_mulVec_vecRow (W : DeepLinearNet L M) (k : Fin L) (x : Fin (M 0) → ℝ)
    (ΔWk : Matrix (Fin (M k.succ)) (Fin (M k.castSucc)) ℝ) :
    W.layerJacobian k x *ᵥ vecRow ΔWk = (W.suffixChain k * ΔWk * W.prefixChain k) *ᵥ x := by
  rw [← Matrix.mulVec_mulVec]; ext c
  change ∑ ij : Fin (M k.succ) × Fin (M k.castSucc), W.layerJacobian k x c ij * vecRow ΔWk ij =
    ∑ j : Fin (M k.castSucc), (W.suffixChain k * ΔWk) c j * (W.prefixChain k *ᵥ x) j
  rw [Fintype.sum_prod_type]
  simp only [layerJacobian_apply, vecRow_apply, Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Evaluating `(W.updateLayer k Wk).eval x` equals `W.layerJacobian k x *ᵥ vecRow Wk`. -/
theorem eval_updateLayer (W : DeepLinearNet L M) (k : Fin L)
    (Wk : Matrix (Fin (M k.succ)) (Fin (M k.castSucc)) ℝ) (x : Fin (M 0) → ℝ) :
    (W.updateLayer k Wk).eval x = W.layerJacobian k x *ᵥ vecRow Wk := by
  rw [eval, endToEndMatrix_updateLayer, layerJacobian_mulVec_vecRow]

/-- **Layer-`k` network Jacobian derivative theorem**. -/
theorem hasFDerivAt_eval_updateLayer (W : DeepLinearNet L M) (k : Fin L) (x : Fin (M 0) → ℝ)
    (v : Fin (M k.succ) × Fin (M k.castSucc) → ℝ) :
    HasFDerivAt
      (fun w : Fin (M k.succ) × Fin (M k.castSucc) → ℝ ↦
        (W.updateLayer k ((vecRowLinearEquiv ℝ _ _).symm w)).eval x)
      ((W.layerJacobian k x).mulVecLin).toContinuousLinearMap v := by
  have hfun : (fun w : Fin (M k.succ) × Fin (M k.castSucc) → ℝ ↦
        (W.updateLayer k ((vecRowLinearEquiv ℝ _ _).symm w)).eval x) =
      ⇑((W.layerJacobian k x).mulVecLin).toContinuousLinearMap := by
    ext w c; rw [eval_updateLayer, vecRow_vecRowLinearEquiv_symm]; rfl
  rw [hfun]; exact (((W.layerJacobian k x).mulVecLin).toContinuousLinearMap).hasFDerivAt

/-- `fderiv` formulation of the layer-`k` network Jacobian derivative theorem. -/
theorem fderiv_eval_updateLayer (W : DeepLinearNet L M) (k : Fin L) (x : Fin (M 0) → ℝ)
    (v : Fin (M k.succ) × Fin (M k.castSucc) → ℝ) :
    fderiv ℝ (fun w : Fin (M k.succ) × Fin (M k.castSucc) → ℝ ↦
        (W.updateLayer k ((vecRowLinearEquiv ℝ _ _).symm w)).eval x) v =
      ((W.layerJacobian k x).mulVecLin).toContinuousLinearMap :=
  (W.hasFDerivAt_eval_updateLayer k x v).fderiv

/-- **Sample Gauss–Newton outer-product identity**:
$(\nabla_k F(x))^\top (\nabla_l F(x)) =
(W^{k+1:L} W^{L:l+1}) \otimes (W^{k-1:1} x x^\top W^{1:l-1})$. -/
theorem transpose_layerJacobian_mul_layerJacobian (W : DeepLinearNet L M) (k l : Fin L)
    (x : Fin (M 0) → ℝ) :
    (W.layerJacobian k x)ᵀ * W.layerJacobian l x =
      (W.suffixChainBwd k * W.suffixChain l) ⊗ₖ
        (W.prefixChain k * Matrix.vecMulVec x x * W.prefixChainBwd l) := by
  ext ⟨ik, jk⟩ ⟨il, jl⟩
  have hpref : (W.prefixChain k * Matrix.vecMulVec x x * W.prefixChainBwd l) jk jl =
      (W.prefixChain k *ᵥ x) jk * (W.prefixChain l *ᵥ x) jl := by
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, prefixChainBwd,
      Matrix.transpose_apply, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    refine Finset.sum_congr rfl fun b _ ↦ by ring
  rw [Matrix.kroneckerMap_apply, hpref]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, layerJacobian_apply, suffixChainBwd,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ ↦ by ring

/-- Sample Gauss–Newton outer-product identity with explicit output Hessian $\partial^2\ell=I_K$. -/
theorem transpose_layerJacobian_mul_one_mul_layerJacobian (W : DeepLinearNet L M) (k l : Fin L)
    (x : Fin (M 0) → ℝ) :
    (W.layerJacobian k x)ᵀ * (1 : Matrix (Fin (M (Fin.last L))) (Fin (M (Fin.last L))) ℝ) *
        W.layerJacobian l x =
      (W.suffixChainBwd k * W.suffixChain l) ⊗ₖ
        (W.prefixChain k * Matrix.vecMulVec x x * W.prefixChainBwd l) := by
  rw [Matrix.mul_one, transpose_layerJacobian_mul_layerJacobian]

/-- Sample backpropagation gradient with respect to layer `k` weight matrix $W^k$ at `(x, y)`:
$\frac{\partial \ell_{x,y}}{\partial W^k} = (W^{k+1:L} \delta_{x,y}) (W^{k-1:1} x)^\top$. -/
def sampleGradLayer (W : DeepLinearNet L M) (k : Fin L) (x : Fin (M 0) → ℝ)
    (y : Fin (M (Fin.last L)) → ℝ) : Matrix (Fin (M k.succ)) (Fin (M k.castSucc)) ℝ :=
  Matrix.vecMulVec (W.suffixChainBwd k *ᵥ W.sampleResidual x y) (W.prefixChain k *ᵥ x)

@[simp, grind =] theorem sampleGradLayer_apply (W : DeepLinearNet L M) (k : Fin L)
    (x : Fin (M 0) → ℝ) (y : Fin (M (Fin.last L)) → ℝ) (i : Fin (M k.succ))
    (j : Fin (M k.castSucc)) :
    W.sampleGradLayer k x y i j =
      (W.suffixChainBwd k *ᵥ W.sampleResidual x y) i * (W.prefixChain k *ᵥ x) j := by rfl

private lemma vecMulVec_mulVec_mulVec {m n p q : Type*} [Fintype n] [Fintype q]
    (A : Matrix m n ℝ) (B : Matrix p q ℝ) (u : n → ℝ) (v : q → ℝ) :
    Matrix.vecMulVec (A *ᵥ u) (B *ᵥ v) = A * Matrix.vecMulVec u v * Bᵀ := by
  ext i j
  calc (A *ᵥ u) i * (B *ᵥ v) j
      = ∑ b : q, (∑ a : n, A i a * u a) * (B j b * v b) := by
        simp [Matrix.mulVec, dotProduct, Finset.mul_sum]
    _ = ∑ b : q, (∑ a : n, A i a * (u a * v b)) * B j b := by
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        simp only [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ ↦ by ring
    _ = (A * Matrix.vecMulVec u v * Bᵀ) i j := by
        simp [Matrix.mul_apply, Matrix.vecMulVec_apply]

private lemma vecMulVec_sub_mulVec {m n : Type*} [Fintype n]
    (A : Matrix m n ℝ) (x : n → ℝ) (y : m → ℝ) :
    Matrix.vecMulVec (A *ᵥ x - y) x = A * Matrix.vecMulVec x x - Matrix.vecMulVec y x := by
  ext i j
  simp [Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
    Finset.sum_mul, sub_mul, mul_assoc]

/-- Expanded matrix-product form of the sample layer gradient:
$\frac{\partial \ell_{x,y}}{\partial W^k} =
W^{k+1:L} (W^{L:1} x x^\top - y x^\top) W^{1:k-1}$. -/
theorem sampleGradLayer_eq_mul_sub_mul (W : DeepLinearNet L M) (k : Fin L) (x : Fin (M 0) → ℝ)
    (y : Fin (M (Fin.last L)) → ℝ) :
    W.sampleGradLayer k x y =
      W.suffixChainBwd k * (W.endToEndMatrix * Matrix.vecMulVec x x - Matrix.vecMulVec y x) *
        W.prefixChainBwd k := by
  rw [sampleGradLayer, sampleResidual, eval, vecMulVec_mulVec_mulVec,
    vecMulVec_sub_mulVec, transpose_prefixChain]

/-- Row-wise vectorization of `sampleGradLayer` equals
`(W.layerJacobian k x)ᵀ *ᵥ W.sampleResidual x y`. -/
theorem vecRow_sampleGradLayer_eq_transpose_layerJacobian_mulVec (W : DeepLinearNet L M)
    (k : Fin L) (x : Fin (M 0) → ℝ) (y : Fin (M (Fin.last L)) → ℝ) :
    vecRow (W.sampleGradLayer k x y) = (W.layerJacobian k x)ᵀ *ᵥ W.sampleResidual x y := by
  ext ⟨i, j⟩
  simp only [vecRow_apply, sampleGradLayer_apply, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, layerJacobian_apply, suffixChainBwd, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ ↦ by ring

/-- Inner product of `vecRow (W.sampleGradLayer k x y)` with `vecRow ΔWk` equals
`W.sampleResidual x y ⬝ᵥ (W.layerJacobian k x *ᵥ vecRow ΔWk)`. -/
theorem dotProduct_vecRow_sampleGradLayer (W : DeepLinearNet L M) (k : Fin L) (x : Fin (M 0) → ℝ)
    (y : Fin (M (Fin.last L)) → ℝ) (ΔWk : Matrix (Fin (M k.succ)) (Fin (M k.castSucc)) ℝ) :
    vecRow (W.sampleGradLayer k x y) ⬝ᵥ vecRow ΔWk =
      W.sampleResidual x y ⬝ᵥ (W.layerJacobian k x *ᵥ vecRow ΔWk) := by
  rw [vecRow_sampleGradLayer_eq_transpose_layerJacobian_mulVec,
    ← Matrix.vecMul_transpose, Matrix.transpose_transpose, Matrix.dotProduct_mulVec]

/-- **Fréchet derivative of the squared loss with respect to $\hat y$**. -/
theorem hasFDerivAt_half_sum_sq_sub (y ŷ : Fin (M (Fin.last L)) → ℝ) :
    HasFDerivAt (fun z : Fin (M (Fin.last L)) → ℝ ↦
        (1 / 2 : ℝ) * ∑ c : Fin (M (Fin.last L)), (y c - z c) ^ 2)
      (∑ c : Fin (M (Fin.last L)), (ŷ c - y c) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (M (Fin.last L)) ↦ ℝ) c) ŷ := by
  let proj (c : Fin (M (Fin.last L))) : (Fin (M (Fin.last L)) → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (M (Fin.last L)) ↦ ℝ) c
  have hsum : HasFDerivAt (fun z : Fin (M (Fin.last L)) → ℝ ↦
        ∑ c : Fin (M (Fin.last L)), (y c - z c) ^ 2)
      (∑ c : Fin (M (Fin.last L)), ((2 : ℝ) * (ŷ c - y c)) • proj c) ŷ := by
    convert HasFDerivAt.fun_sum (𝕜 := ℝ) (u := Finset.univ)
      (A := fun c (z : Fin (M (Fin.last L)) → ℝ) ↦ (y c - z c) ^ 2)
      (A' := fun c ↦ ((2 : ℝ) * (ŷ c - y c)) • proj c) (x := ŷ) ?_
    intro c _
    have hsub : HasFDerivAt (fun z : Fin (M (Fin.last L)) → ℝ ↦ y c - z c) (-proj c) ŷ :=
      (proj c).hasFDerivAt.const_sub (y c)
    convert hsub.mul hsub using 1
    · ext z; exact sq (y c - z c)
    · ext dz; simp only [add_apply, neg_apply, smul_apply, smul_eq_mul]; ring
  convert hsum.const_smul (1 / 2 : ℝ) using 1; ext dz
  simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    Finset.mul_sum, proj]
  refine Finset.sum_congr rfl fun c _ ↦ by ring

/-- **Backpropagation gradient Fréchet derivative verification** in vectorized layer coordinates. -/
theorem hasFDerivAt_sampleLoss_updateLayer_vecRow (W : DeepLinearNet L M) (k : Fin L)
    (x : Fin (M 0) → ℝ) (y : Fin (M (Fin.last L)) → ℝ) :
    HasFDerivAt (fun w : Fin (M k.succ) × Fin (M k.castSucc) → ℝ ↦
        (W.updateLayer k ((vecRowLinearEquiv ℝ _ _).symm w)).sampleLoss x y)
      ((∑ c : Fin (M (Fin.last L)), (W.sampleResidual x y c) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (M (Fin.last L)) ↦ ℝ) c).comp
        ((W.layerJacobian k x).mulVecLin).toContinuousLinearMap) (vecRow (W.weights k)) := by
  have heval : W.eval x =
      (W.updateLayer k ((vecRowLinearEquiv ℝ _ _).symm (vecRow (W.weights k)))).eval x := by
    rw [vecRowLinearEquiv_symm_vecRow, updateLayer_self]
  have h1 : HasFDerivAt (fun z : Fin (M (Fin.last L)) → ℝ ↦
        (1 / 2 : ℝ) * ∑ c : Fin (M (Fin.last L)), (y c - z c) ^ 2)
      (∑ c : Fin (M (Fin.last L)), (W.sampleResidual x y c) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (M (Fin.last L)) ↦ ℝ) c)
      ((W.updateLayer k ((vecRowLinearEquiv ℝ _ _).symm (vecRow (W.weights k)))).eval x) :=
    heval ▸ hasFDerivAt_half_sum_sq_sub y (W.eval x)
  exact h1.comp (vecRow (W.weights k)) (W.hasFDerivAt_eval_updateLayer k x (vecRow (W.weights k)))

/-- Evaluating the Fréchet derivative of `sampleLoss` along a layer perturbation `vecRow ΔWk`
yields the Frobenius inner product `∑ i, ∑ j, W.sampleGradLayer k x y i j * ΔWk i j`. -/
theorem fderiv_sampleLoss_updateLayer_vecRow_apply (W : DeepLinearNet L M) (k : Fin L)
    (x : Fin (M 0) → ℝ) (y : Fin (M (Fin.last L)) → ℝ)
    (ΔWk : Matrix (Fin (M k.succ)) (Fin (M k.castSucc)) ℝ) :
    fderiv ℝ (fun w : Fin (M k.succ) × Fin (M k.castSucc) → ℝ ↦
        (W.updateLayer k ((vecRowLinearEquiv ℝ _ _).symm w)).sampleLoss x y)
      (vecRow (W.weights k)) (vecRow ΔWk) =
      ∑ i : Fin (M k.succ), ∑ j : Fin (M k.castSucc), W.sampleGradLayer k x y i j * ΔWk i j := by
  rw [(W.hasFDerivAt_sampleLoss_updateLayer_vecRow k x y).fderiv]
  have hdot : ((∑ c : Fin (M (Fin.last L)), (W.sampleResidual x y c) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (M (Fin.last L)) ↦ ℝ) c).comp
      ((W.layerJacobian k x).mulVecLin).toContinuousLinearMap) (vecRow ΔWk) =
      W.sampleResidual x y ⬝ᵥ (W.layerJacobian k x *ᵥ vecRow ΔWk) := by simp [dotProduct]
  rw [hdot, ← dotProduct_vecRow_sampleGradLayer]; simp [dotProduct, Fintype.sum_prod_type]

/-- Population residual-input cross-covariance matrix
$\Omega = \mathbb{E}[\delta_{x,y} x^\top] = W^{L:1} \Sigma_{xx} - \Sigma_{yx}$. -/
def residualCovariance (W : DeepLinearNet L M) (Sxx : Matrix (Fin (M 0)) (Fin (M 0)) ℝ)
    (Syx : Matrix (Fin (M (Fin.last L))) (Fin (M 0)) ℝ) :
    Matrix (Fin (M (Fin.last L))) (Fin (M 0)) ℝ := W.endToEndMatrix * Sxx - Syx

/-- Expected population gradient with respect to layer `k` weight matrix $W^k$:
$\frac{\partial \mathcal{L}}{\partial W^k} = W^{k+1:L} \Omega W^{1:k-1}$. -/
def expectedGradLayer (W : DeepLinearNet L M) (Sxx : Matrix (Fin (M 0)) (Fin (M 0)) ℝ)
    (Syx : Matrix (Fin (M (Fin.last L))) (Fin (M 0)) ℝ) (k : Fin L) :
    Matrix (Fin (M k.succ)) (Fin (M k.castSucc)) ℝ :=
  W.suffixChainBwd k * W.residualCovariance Sxx Syx * W.prefixChainBwd k

/-- Definitional expansion of `DeepLinearNet.residualCovariance`. -/
theorem residualCovariance_def (W : DeepLinearNet L M) (Sxx : Matrix (Fin (M 0)) (Fin (M 0)) ℝ)
    (Syx : Matrix (Fin (M (Fin.last L))) (Fin (M 0)) ℝ) :
    W.residualCovariance Sxx Syx = W.endToEndMatrix * Sxx - Syx := by rfl

/-- Definitional expansion of `DeepLinearNet.expectedGradLayer`. -/
theorem expectedGradLayer_def (W : DeepLinearNet L M) (Sxx : Matrix (Fin (M 0)) (Fin (M 0)) ℝ)
    (Syx : Matrix (Fin (M (Fin.last L))) (Fin (M 0)) ℝ) (k : Fin L) :
    W.expectedGradLayer Sxx Syx k =
      W.suffixChainBwd k * W.residualCovariance Sxx Syx * W.prefixChainBwd k := by rfl

/-- At a single sample `(x, y)` with `Sxx = x x^\top` and `Syx = y x^\top`, `sampleGradLayer`
coincides with `expectedGradLayer`. -/
theorem sampleGradLayer_eq_expectedGradLayer (W : DeepLinearNet L M) (k : Fin L)
    (x : Fin (M 0) → ℝ) (y : Fin (M (Fin.last L)) → ℝ) :
    W.sampleGradLayer k x y =
      W.expectedGradLayer (Matrix.vecMulVec x x) (Matrix.vecMulVec y x) k :=
  W.sampleGradLayer_eq_mul_sub_mul k x y

end DeepLinearNet

/-! ### 4. General nonlinear feedforward neural network backpropagation -/

/-- A general nonlinear feedforward deep neural network of depth `L` and layer widths `M`. -/
structure NonlinearDNN (L : ℕ) (M : Fin (L + 1) → ℕ) where
  /-- Layer weight matrices `W^l ∈ ℝ^{M_l × M_{l-1}}`. -/
  weights : ∀ l : Fin L, Matrix (Fin (M l.succ)) (Fin (M l.castSucc)) ℝ
  /-- Elementwise activation functions `σ^l : ℝ → ℝ`. -/
  act : ∀ _ : Fin L, ℝ → ℝ
  /-- Elementwise activation derivatives `σ̇^l : ℝ → ℝ`. -/
  actDeriv : ∀ _ : Fin L, ℝ → ℝ

namespace NonlinearDNN

variable {L : ℕ} {M : Fin (L + 1) → ℕ}

/-- Single-layer nonlinear forward map $F^l(z) = \sigma^l(W^l z)$. -/
def layerMap (N : NonlinearDNN L M) (l : Fin L) (z : Fin (M l.castSucc) → ℝ) :
    Fin (M l.succ) → ℝ := fun i ↦ N.act l ((N.weights l *ᵥ z) i)

/-- Definitional expansion of `NonlinearDNN.layerMap`. -/
theorem layerMap_def (N : NonlinearDNN L M) (l : Fin L) (z : Fin (M l.castSucc) → ℝ) :
    N.layerMap l z = fun i ↦ N.act l ((N.weights l *ᵥ z) i) := rfl

/-- Entrywise expansion of `NonlinearDNN.layerMap`. -/
@[simp, grind =]
theorem layerMap_apply (N : NonlinearDNN L M) (l : Fin L) (z : Fin (M l.castSucc) → ℝ)
    (i : Fin (M l.succ)) :
    N.layerMap l z i = N.act l ((N.weights l *ᵥ z) i) := rfl

/-- Partial forward activation $F^{b:1}(x)$ indexed by natural-number depth `b < L + 1`. -/
def forwardActByDepth (N : NonlinearDNN L M) (x : Fin (M 0) → ℝ) :
    (b : ℕ) → (hb : b < L + 1) → Fin (M ⟨b, hb⟩) → ℝ
  | 0, _ => x
  | b + 1, hb =>
    N.layerMap ⟨b, Nat.lt_of_succ_lt_succ hb⟩ (forwardActByDepth N x b (Nat.lt_of_succ_lt hb))

/-- Partial forward activation $F^{j:1}(x) = (F^j \circ \cdots \circ F^1)(x)$ at
`j : Fin (L + 1)`. -/
def forwardAct (N : NonlinearDNN L M) (j : Fin (L + 1)) (x : Fin (M 0) → ℝ) : Fin (M j) → ℝ :=
  forwardActByDepth N x j.1 j.2

@[simp, grind =] theorem forwardAct_zero (N : NonlinearDNN L M) (x : Fin (M 0) → ℝ) :
    N.forwardAct 0 x = x := by rfl

@[simp, grind =] theorem forwardAct_succ (N : NonlinearDNN L M) (l : Fin L) (x : Fin (M 0) → ℝ) :
    N.forwardAct l.succ x = N.layerMap l (N.forwardAct l.castSucc x) := by rfl

/-- End-to-end nonlinear network prediction $F_\theta(x) = F^{L:1}(x)$. -/
def eval (N : NonlinearDNN L M) (x : Fin (M 0) → ℝ) : Fin (M (Fin.last L)) → ℝ :=
  N.forwardAct (Fin.last L) x

/-- Sample prediction residual $\delta_{x,y} = F_\theta(x) - y$ for a nonlinear DNN. -/
def sampleResidual (N : NonlinearDNN L M) (x : Fin (M 0) → ℝ)
    (y : Fin (M (Fin.last L)) → ℝ) : Fin (M (Fin.last L)) → ℝ := N.eval x - y

/-- Sample mean-squared-error loss $\ell_{x,y}(\theta) = \frac{1}{2} \|y - F_\theta(x)\|^2$ for a
nonlinear DNN. -/
noncomputable def sampleLoss (N : NonlinearDNN L M) (x : Fin (M 0) → ℝ)
    (y : Fin (M (Fin.last L)) → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ c : Fin (M (Fin.last L)), (y c - N.eval x c) ^ 2

/-- Updating a single layer weight matrix `W^k` of a nonlinear DNN while preserving activations. -/
def updateLayer (N : NonlinearDNN L M) (k : Fin L)
    (Wk : Matrix (Fin (M k.succ)) (Fin (M k.castSucc)) ℝ) : NonlinearDNN L M where
  weights l := if h : l = k then h ▸ Wk else N.weights l
  act := N.act
  actDeriv := N.actDeriv

@[simp, grind =] theorem updateLayer_self (N : NonlinearDNN L M) (k : Fin L) :
    N.updateLayer k (N.weights k) = N := by
  cases N
  simp only [updateLayer, mk.injEq, and_true]
  funext l; split_ifs with h <;> [subst h; skip] <;> rfl

/-- Diagonal activation-derivative matrix
$\Lambda^k(x) = \mathrm{diag}(\dot\sigma^{(k)}(W^k F^{k-1:1}(x)))$. -/
def actDerivDiag (N : NonlinearDNN L M) (k : Fin L) (x : Fin (M 0) → ℝ) :
    Matrix (Fin (M k.succ)) (Fin (M k.succ)) ℝ :=
  Matrix.diagonal fun i ↦ N.actDeriv k ((N.weights k *ᵥ N.forwardAct k.castSucc x) i)

/-- Definitional expansion of `NonlinearDNN.actDerivDiag`. -/
theorem actDerivDiag_def (N : NonlinearDNN L M) (k : Fin L) (x : Fin (M 0) → ℝ) :
    N.actDerivDiag k x =
      Matrix.diagonal fun i ↦ N.actDeriv k ((N.weights k *ᵥ N.forwardAct k.castSucc x) i) := rfl

/-- Entrywise expansion of `NonlinearDNN.actDerivDiag`. -/
@[simp, grind =]
theorem actDerivDiag_apply (N : NonlinearDNN L M) (k : Fin L) (x : Fin (M 0) → ℝ)
    (i j : Fin (M k.succ)) :
    N.actDerivDiag k x i j =
      if i = j then N.actDeriv k ((N.weights k *ᵥ N.forwardAct k.castSucc x) i) else 0 :=
  Matrix.diagonal_apply _ i j

/-- Elementary layer Jacobian matrix $J^k(x) = \Lambda^k(x) W^k$. -/
def elemJacobian (N : NonlinearDNN L M) (k : Fin L) (x : Fin (M 0) → ℝ) :
    Matrix (Fin (M k.succ)) (Fin (M k.castSucc)) ℝ := N.actDerivDiag k x * N.weights k

/-- Definitional expansion of `NonlinearDNN.elemJacobian`. -/
theorem elemJacobian_def (N : NonlinearDNN L M) (k : Fin L) (x : Fin (M 0) → ℝ) :
    N.elemJacobian k x = N.actDerivDiag k x * N.weights k := rfl

/-- The linearized Jacobian deep linear network at input `x` with layer matrices
$J^l(x) = \Lambda^l(x) W^l$. -/
def jacobianLinearNet (N : NonlinearDNN L M) (x : Fin (M 0) → ℝ) : DeepLinearNet L M where
  weights l := N.elemJacobian l x

/-- Layer-`k` output Jacobian of a general nonlinear DNN:
$\frac{\partial F}{\partial W^k} = J^{L:k+1} \Lambda^k \otimes [F^{k-1:1}(x)]^\top$. -/
def nonlinearLayerJacobian (N : NonlinearDNN L M) (k : Fin L) (x : Fin (M 0) → ℝ) :
    Matrix (Fin (M (Fin.last L))) (Fin (M k.succ) × Fin (M k.castSucc)) ℝ :=
  (((N.jacobianLinearNet x).suffixChain k * N.actDerivDiag k x) ⊗ₖ
    Matrix.replicateRow (Fin 1) (N.forwardAct k.castSucc x)).submatrix (fun c ↦ (c, 0)) id

/-- Definitional expansion of `NonlinearDNN.nonlinearLayerJacobian`. -/
theorem nonlinearLayerJacobian_def (N : NonlinearDNN L M) (k : Fin L) (x : Fin (M 0) → ℝ) :
    N.nonlinearLayerJacobian k x =
      (((N.jacobianLinearNet x).suffixChain k * N.actDerivDiag k x) ⊗ₖ
        Matrix.replicateRow (Fin 1) (N.forwardAct k.castSucc x)).submatrix (fun c ↦ (c, 0)) id :=
  rfl

/-- Entrywise expansion of `NonlinearDNN.nonlinearLayerJacobian`. -/
@[simp, grind =]
theorem nonlinearLayerJacobian_apply (N : NonlinearDNN L M) (k : Fin L) (x : Fin (M 0) → ℝ)
    (c : Fin (M (Fin.last L))) (ij : Fin (M k.succ) × Fin (M k.castSucc)) :
    N.nonlinearLayerJacobian k x c ij =
      ((N.jacobianLinearNet x).suffixChain k * N.actDerivDiag k x) c ij.1 *
        N.forwardAct k.castSucc x ij.2 := by
  simp [nonlinearLayerJacobian_def]

/-- Acting by `N.nonlinearLayerJacobian k x` on `vecRow ΔWk` evaluates
`((N.jacobianLinearNet x).suffixChain k * N.actDerivDiag k x)` on
`ΔWk *ᵥ N.forwardAct k.castSucc x`. -/
theorem nonlinearLayerJacobian_mulVec_vecRow (N : NonlinearDNN L M) (k : Fin L)
    (x : Fin (M 0) → ℝ) (ΔWk : Matrix (Fin (M k.succ)) (Fin (M k.castSucc)) ℝ) :
    N.nonlinearLayerJacobian k x *ᵥ vecRow ΔWk =
      ((N.jacobianLinearNet x).suffixChain k * N.actDerivDiag k x) *ᵥ
        (ΔWk *ᵥ N.forwardAct k.castSucc x) := by
  ext c
  simp only [Matrix.mulVec, dotProduct, nonlinearLayerJacobian, Matrix.submatrix_apply, id_eq,
    Matrix.kroneckerMap_apply, Matrix.replicateRow_apply, vecRow_apply, Fintype.sum_prod_type,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine Finset.sum_congr rfl fun j _ ↦ by ring

private lemma forwardAct_updateLayer_of_le (N : NonlinearDNN L M) (k : Fin L)
    (Wk : Matrix (Fin (M k.succ)) (Fin (M k.castSucc)) ℝ) (x : Fin (M 0) → ℝ) :
    ∀ {j : Fin (L + 1)}, j ≤ k.castSucc → (N.updateLayer k Wk).forwardAct j x = N.forwardAct j x
  | ⟨0, _⟩, _ => rfl
  | ⟨b + 1, hb⟩, hjk => by
    let l : Fin L := ⟨b, Nat.lt_of_succ_lt_succ hb⟩
    have hlk : l < k := hjk
    have hprev := forwardAct_updateLayer_of_le N k Wk x (j := l.castSucc) (le_of_lt hlk)
    change (N.updateLayer k Wk).layerMap l ((N.updateLayer k Wk).forwardAct l.castSucc x) =
      N.layerMap l (N.forwardAct l.castSucc x)
    rw [hprev]
    ext i
    simp [layerMap, updateLayer, ne_of_lt hlk]

private lemma hasFDerivAt_layerMap_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (N : NonlinearDNN L M) (l : Fin L) (x : Fin (M 0) → ℝ)
    {g : E → Fin (M l.castSucc) → ℝ} {g' : E →L[ℝ] Fin (M l.castSucc) → ℝ} {v : E}
    (hg : HasFDerivAt g g' v)
    (hgv : g v = N.forwardAct l.castSucc x)
    (hact : ∀ i : Fin (M l.succ),
      HasDerivAt (N.act l) (N.actDeriv l ((N.weights l *ᵥ N.forwardAct l.castSucc x) i))
        ((N.weights l *ᵥ N.forwardAct l.castSucc x) i)) :
    HasFDerivAt (fun w : E ↦ N.layerMap l (g w))
      (((N.elemJacobian l x).mulVecLin).toContinuousLinearMap.comp g') v := by
  let linRow (i : Fin (M l.succ)) : (Fin (M l.castSucc) → ℝ) →L[ℝ] ℝ :=
    (LinearMap.proj i).toContinuousLinearMap.comp ((N.weights l).mulVecLin).toContinuousLinearMap
  have hpi : HasFDerivAt (fun w : E ↦ fun i : Fin (M l.succ) ↦ N.layerMap l (g w) i)
      (ContinuousLinearMap.pi fun i : Fin (M l.succ) ↦
        N.actDeriv l ((N.weights l *ᵥ N.forwardAct l.castSucc x) i) • ((linRow i).comp g')) v := by
    refine hasFDerivAt_pi.mpr fun i ↦ ?_
    have hrow : HasFDerivAt (fun w : E ↦ (N.weights l *ᵥ g w) i) ((linRow i).comp g') v :=
      (linRow i).hasFDerivAt.comp v hg
    have hdi : HasDerivAt (N.act l)
        (N.actDeriv l ((N.weights l *ᵥ N.forwardAct l.castSucc x) i))
        ((N.weights l *ᵥ g v) i) := by
      rw [hgv]; exact hact i
    exact (hdi.hasFDerivAt.comp v hrow).congr_fderiv (by ext dw; simp [mul_comm])
  refine hpi.congr_fderiv ?_
  ext dw i
  simp [linRow, elemJacobian, actDerivDiag, Matrix.diagonal_apply,
    Matrix.mulVec, dotProduct, Finset.mul_sum]

/-- **Fréchet derivative of nonlinear network evaluation with respect to layer `k` weights**:
if each activation $\sigma^l$ has derivative $\dot\sigma^l$ at the pre-activation along the forward
pass at `x`, then differentiating $F_\theta(x)$ with respect to $\mathrm{vec}_r(W^k)$ yields
`N.nonlinearLayerJacobian k x`. -/
theorem hasFDerivAt_eval_updateLayer (N : NonlinearDNN L M) (k : Fin L) (x : Fin (M 0) → ℝ)
    (hact : ∀ l : Fin L, ∀ i : Fin (M l.succ),
      HasDerivAt (N.act l) (N.actDeriv l ((N.weights l *ᵥ N.forwardAct l.castSucc x) i))
        ((N.weights l *ᵥ N.forwardAct l.castSucc x) i)) :
    HasFDerivAt
      (fun w : Fin (M k.succ) × Fin (M k.castSucc) → ℝ ↦
        (N.updateLayer k ((vecRowLinearEquiv ℝ _ _).symm w)).eval x)
      ((N.nonlinearLayerJacobian k x).mulVecLin).toContinuousLinearMap
      (vecRow (N.weights k)) := by
  let E := Fin (M k.succ) × Fin (M k.castSucc) → ℝ
  let v₀ : E := vecRow (N.weights k)
  let z₀ : Fin (M k.castSucc) → ℝ := N.forwardAct k.castSucc x
  let actInput : E →L[ℝ] Fin (M k.succ) → ℝ :=
    ({ toFun := fun dw ↦ (vecRowLinearEquiv ℝ _ _).symm dw *ᵥ z₀
       map_add' := fun a b ↦ by simp [Matrix.add_mulVec]
       map_smul' := fun c a ↦ by simp [Matrix.smul_mulVec] } :
      E →ₗ[ℝ] Fin (M k.succ) → ℝ).toContinuousLinearMap
  have hbase : HasFDerivAt
      (fun w : E ↦ (N.updateLayer k ((vecRowLinearEquiv ℝ _ _).symm w)).forwardAct k.succ x)
      (((N.actDerivDiag k x).mulVecLin).toContinuousLinearMap.comp actInput) v₀ := by
    have hfun : (fun w : E ↦
          (N.updateLayer k ((vecRowLinearEquiv ℝ _ _).symm w)).forwardAct k.succ x) =
        (fun w : E ↦ fun i ↦ N.act k (actInput w i)) := by
      ext w i
      have hprev := forwardAct_updateLayer_of_le N k ((vecRowLinearEquiv ℝ _ _).symm w) x le_rfl
      rw [forwardAct_succ, hprev]
      simp [layerMap, updateLayer, actInput, z₀]
    rw [hfun]
    have hpi : HasFDerivAt (fun w : E ↦ fun i : Fin (M k.succ) ↦ N.act k (actInput w i))
        (ContinuousLinearMap.pi fun i : Fin (M k.succ) ↦
          N.actDeriv k ((N.weights k *ᵥ z₀) i) • ((ContinuousLinearMap.proj i).comp actInput))
        v₀ := by
      refine hasFDerivAt_pi.mpr fun i ↦ ?_
      have hlin : HasFDerivAt (fun w : E ↦ actInput w i)
          ((ContinuousLinearMap.proj i).comp actInput) v₀ :=
        ((ContinuousLinearMap.proj i).comp actInput).hasFDerivAt
      have hv₀ : actInput v₀ i = (N.weights k *ᵥ z₀) i := by
        simp [actInput, v₀, z₀]
      have hdi : HasDerivAt (N.act k) (N.actDeriv k ((N.weights k *ᵥ z₀) i)) (actInput v₀ i) := by
        rw [hv₀]; exact hact k i
      exact (hdi.hasFDerivAt.comp v₀ hlin).congr_fderiv (by ext dw; simp [mul_comm])
    refine hpi.congr_fderiv ?_
    ext dw i
    simp [actDerivDiag, Matrix.mulVec_diagonal, z₀]
  have hchain : ∀ (b : ℕ) (hb : b < L + 1) (hkb : k.succ ≤ ⟨b, hb⟩),
      HasFDerivAt
        (fun w : E ↦ (N.updateLayer k ((vecRowLinearEquiv ℝ _ _).symm w)).forwardAct ⟨b, hb⟩ x)
        ((((N.jacobianLinearNet x).weightChainFwd ⟨b, hb⟩ k.succ hkb *
          N.actDerivDiag k x).mulVecLin).toContinuousLinearMap.comp actInput) v₀ := by
    intro b
    induction b with
    | zero =>
      intro hb hkb
      exact absurd hkb (not_le_of_gt (Fin.succ_pos k))
    | succ b ih =>
      intro hb hkb
      let l : Fin L := ⟨b, Nat.lt_of_succ_lt_succ hb⟩
      change HasFDerivAt
        (fun w : E ↦ (N.updateLayer k ((vecRowLinearEquiv ℝ _ _).symm w)).forwardAct l.succ x)
        ((((N.jacobianLinearNet x).weightChainFwd l.succ k.succ hkb *
          N.actDerivDiag k x).mulVecLin).toContinuousLinearMap.comp actInput) v₀
      rcases eq_or_lt_of_le hkb with heq | hlt
      · have hlk : l = k := Fin.succ_inj.mp heq.symm
        subst hlk
        rw [DeepLinearNet.weightChainFwd_self, Matrix.one_mul]
        exact hbase
      · have hle : k.succ ≤ l.castSucc := Nat.le_of_lt_succ hlt
        have hih := ih l.castSucc.2 hle
        have hfun : (fun w : E ↦
              (N.updateLayer k ((vecRowLinearEquiv ℝ _ _).symm w)).forwardAct l.succ x) =
            (fun w : E ↦ N.layerMap l
              ((N.updateLayer k ((vecRowLinearEquiv ℝ _ _).symm w)).forwardAct l.castSucc x)) := by
          ext w i
          have hkl : l ≠ k := ne_of_gt (Fin.castSucc_lt_castSucc_iff.mp
            (lt_of_lt_of_le k.castSucc_lt_succ hle))
          simp [forwardAct_succ, layerMap, updateLayer, hkl]
        have hgv : (N.updateLayer k ((vecRowLinearEquiv ℝ _ _).symm v₀)).forwardAct l.castSucc x =
            N.forwardAct l.castSucc x := by
          simp [v₀]
        rw [hfun]
        refine (hasFDerivAt_layerMap_comp N l x hih hgv (hact l)).congr_fderiv ?_
        ext dw c
        have hstep : (N.jacobianLinearNet x).weightChainFwd l.succ k.succ hkb =
            N.elemJacobian l x * (N.jacobianLinearNet x).weightChainFwd l.castSucc k.succ hle :=
          (N.jacobianLinearNet x).weightChainFwd_succ_left l hle
        rw [hstep, Matrix.mul_assoc]
        simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
          Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]
        rfl
  refine (hchain L (Nat.lt_succ_self L) (Fin.le_last k.succ)).congr_fderiv ?_
  ext dw c
  have hmul := N.nonlinearLayerJacobian_mulVec_vecRow k x ((vecRowLinearEquiv ℝ _ _).symm dw)
  rw [vecRow_vecRowLinearEquiv_symm] at hmul
  change (((N.jacobianLinearNet x).suffixChain k * N.actDerivDiag k x) *ᵥ
      ((vecRowLinearEquiv ℝ _ _).symm dw *ᵥ z₀)) c =
    (N.nonlinearLayerJacobian k x *ᵥ dw) c
  exact (congr_fun hmul c).symm

/-- General nonlinear backpropagation layer-`k` sample gradient:
$\frac{\partial \ell}{\partial W^k} = (\Lambda^k J^{k+1:L} \delta_{x,y}) [F^{k-1:1}(x)]^\top$. -/
def nonlinearSampleGradLayer (N : NonlinearDNN L M) (k : Fin L) (x : Fin (M 0) → ℝ)
    (y : Fin (M (Fin.last L)) → ℝ) : Matrix (Fin (M k.succ)) (Fin (M k.castSucc)) ℝ :=
  Matrix.vecMulVec
    ((N.actDerivDiag k x * (N.jacobianLinearNet x).suffixChainBwd k) *ᵥ N.sampleResidual x y)
    (N.forwardAct k.castSucc x)

/-- Chain-rule factorization of the general nonlinear backpropagation gradient. -/
theorem vecRow_nonlinearSampleGradLayer_eq_transpose_nonlinearLayerJacobian_mulVec
    (N : NonlinearDNN L M) (k : Fin L) (x : Fin (M 0) → ℝ) (y : Fin (M (Fin.last L)) → ℝ) :
    vecRow (N.nonlinearSampleGradLayer k x y) =
      (N.nonlinearLayerJacobian k x)ᵀ *ᵥ N.sampleResidual x y := by
  have hdiag : (N.actDerivDiag k x)ᵀ = N.actDerivDiag k x := Matrix.diagonal_transpose _
  have htrans : ((N.jacobianLinearNet x).suffixChain k * N.actDerivDiag k x)ᵀ =
      N.actDerivDiag k x * (N.jacobianLinearNet x).suffixChainBwd k := by
    rw [Matrix.transpose_mul, hdiag, DeepLinearNet.transpose_suffixChain]
  ext ⟨i, j⟩
  simp only [vecRow_apply, nonlinearSampleGradLayer, Matrix.vecMulVec_apply,
    nonlinearLayerJacobian, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    Matrix.submatrix_apply, id_eq, Matrix.kroneckerMap_apply, Matrix.replicateRow_apply,
    Finset.sum_mul]
  rw [← htrans]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  simp only [Matrix.transpose_apply]; ring

/-- Matrix outer-product form of the general nonlinear backpropagation gradient:
$\frac{\partial \ell}{\partial W^k} =
\Lambda^k J^{k+1:L} \delta_{x,y} [F^{k-1:1}(x)]^\top$. -/
theorem nonlinearSampleGradLayer_eq_mul_transpose (N : NonlinearDNN L M) (k : Fin L)
    (x : Fin (M 0) → ℝ) (y : Fin (M (Fin.last L)) → ℝ) :
    N.nonlinearSampleGradLayer k x y =
      N.actDerivDiag k x * (N.jacobianLinearNet x).suffixChainBwd k *
        Matrix.vecMulVec (N.sampleResidual x y) (N.forwardAct k.castSucc x) := by
  ext i j
  simp only [nonlinearSampleGradLayer, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
    Matrix.mul_apply, Finset.sum_mul, mul_assoc]

/-- **Nonlinear backpropagation gradient Fréchet derivative verification**: differentiating the
nonlinear MSE sample loss $\ell_{x,y}$ with respect to $\mathrm{vec}_r(W^k)$ along `vecRow ΔWk`
yields the Frobenius inner product with `N.nonlinearSampleGradLayer k x y` (retaining
$\Lambda^k$). -/
theorem hasFDerivAt_sampleLoss_updateLayer_vecRow (N : NonlinearDNN L M) (k : Fin L)
    (x : Fin (M 0) → ℝ) (y : Fin (M (Fin.last L)) → ℝ)
    (hact : ∀ l : Fin L, ∀ i : Fin (M l.succ),
      HasDerivAt (N.act l) (N.actDeriv l ((N.weights l *ᵥ N.forwardAct l.castSucc x) i))
        ((N.weights l *ᵥ N.forwardAct l.castSucc x) i)) :
    HasFDerivAt (fun w : Fin (M k.succ) × Fin (M k.castSucc) → ℝ ↦
        (N.updateLayer k ((vecRowLinearEquiv ℝ _ _).symm w)).sampleLoss x y)
      ((∑ c : Fin (M (Fin.last L)), (N.sampleResidual x y c) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (M (Fin.last L)) ↦ ℝ) c).comp
        ((N.nonlinearLayerJacobian k x).mulVecLin).toContinuousLinearMap)
      (vecRow (N.weights k)) := by
  have heval : N.eval x =
      (N.updateLayer k ((vecRowLinearEquiv ℝ _ _).symm (vecRow (N.weights k)))).eval x := by
    rw [vecRowLinearEquiv_symm_vecRow, updateLayer_self]
  have h1 : HasFDerivAt (fun z : Fin (M (Fin.last L)) → ℝ ↦
        (1 / 2 : ℝ) * ∑ c : Fin (M (Fin.last L)), (y c - z c) ^ 2)
      (∑ c : Fin (M (Fin.last L)), (N.sampleResidual x y c) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (M (Fin.last L)) ↦ ℝ) c)
      ((N.updateLayer k ((vecRowLinearEquiv ℝ _ _).symm (vecRow (N.weights k)))).eval x) :=
    heval ▸ DeepLinearNet.hasFDerivAt_half_sum_sq_sub y (N.eval x)
  exact h1.comp (vecRow (N.weights k)) (N.hasFDerivAt_eval_updateLayer k x hact)

/-- Evaluating `fderiv` of `NonlinearDNN.sampleLoss` along `vecRow ΔWk` equals the Frobenius inner
product with `N.nonlinearSampleGradLayer k x y`. -/
theorem fderiv_sampleLoss_updateLayer_vecRow_apply (N : NonlinearDNN L M) (k : Fin L)
    (x : Fin (M 0) → ℝ) (y : Fin (M (Fin.last L)) → ℝ)
    (hact : ∀ l : Fin L, ∀ i : Fin (M l.succ),
      HasDerivAt (N.act l) (N.actDeriv l ((N.weights l *ᵥ N.forwardAct l.castSucc x) i))
        ((N.weights l *ᵥ N.forwardAct l.castSucc x) i))
    (ΔWk : Matrix (Fin (M k.succ)) (Fin (M k.castSucc)) ℝ) :
    fderiv ℝ (fun w : Fin (M k.succ) × Fin (M k.castSucc) → ℝ ↦
        (N.updateLayer k ((vecRowLinearEquiv ℝ _ _).symm w)).sampleLoss x y)
      (vecRow (N.weights k)) (vecRow ΔWk) =
      ∑ i : Fin (M k.succ), ∑ j : Fin (M k.castSucc),
        N.nonlinearSampleGradLayer k x y i j * ΔWk i j := by
  rw [(N.hasFDerivAt_sampleLoss_updateLayer_vecRow k x y hact).fderiv]
  have hdot : ((∑ c : Fin (M (Fin.last L)), (N.sampleResidual x y c) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (M (Fin.last L)) ↦ ℝ) c).comp
      ((N.nonlinearLayerJacobian k x).mulVecLin).toContinuousLinearMap) (vecRow ΔWk) =
      N.sampleResidual x y ⬝ᵥ (N.nonlinearLayerJacobian k x *ᵥ vecRow ΔWk) := by simp [dotProduct]
  have hinner : N.sampleResidual x y ⬝ᵥ (N.nonlinearLayerJacobian k x *ᵥ vecRow ΔWk) =
      vecRow (N.nonlinearSampleGradLayer k x y) ⬝ᵥ vecRow ΔWk := by
    rw [N.vecRow_nonlinearSampleGradLayer_eq_transpose_nonlinearLayerJacobian_mulVec k x y,
      Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
  rw [hdot, hinner]
  simp [dotProduct, Fintype.sum_prod_type]

end NonlinearDNN

/-- **Sharpness of retaining the diagonal activation-derivative factor $\Lambda^k$ in general
nonlinear backpropagation.** On a $1$-hidden-layer network (`L = 2`, widths $M = (1, 1, 1)$) with
maximal-rank weights $W^1 = [1], W^2 = [1]$, smooth hidden activation $\sigma^1(z) = z^2$
($\dot\sigma^1(z) = 2 z$), and linear output activation $\sigma^2 = \mathrm{id}$ at $x = (1)$ and
$y = (0)$, the true Fréchet derivative of $\ell_{x,y}$ with respect to hidden layer $W^1$ is
`N.nonlinearSampleGradLayer 0 x y = [2]`, whereas omitting $\Lambda^1$ gives
$[J^{2:2} \delta_{x,y}] [F^{0:1}(x)]^\top = [1] \ne [2]$. -/
theorem exists_counterexample_eq_dnn_grad_omitted_actDerivDiag :
    ∃ (N : NonlinearDNN 2 (fun _ ↦ 1)) (x : Fin 1 → ℝ) (y : Fin 1 → ℝ),
      (∀ l : Fin 2, (N.weights l).rank = 1) ∧
      N.act 1 = id ∧
      (∀ l i, HasDerivAt (N.act l)
        (N.actDeriv l ((N.weights l *ᵥ N.forwardAct l.castSucc x) i))
        ((N.weights l *ᵥ N.forwardAct l.castSucc x) i)) ∧
      N.nonlinearSampleGradLayer 0 x y 0 0 = 2 ∧
      (fderiv ℝ (fun w : Fin 1 × Fin 1 → ℝ ↦
          (N.updateLayer 0 ((vecRowLinearEquiv ℝ _ _).symm w)).sampleLoss x y)
        (vecRow (N.weights 0))) (fun _ ↦ 1) = 2 ∧
      Matrix.vecMulVec ((N.jacobianLinearNet x).suffixChainBwd 0 *ᵥ N.sampleResidual x y)
        (N.forwardAct (0 : Fin 2).castSucc x) 0 0 = 1 ∧
      N.nonlinearSampleGradLayer 0 x y ≠
        Matrix.vecMulVec ((N.jacobianLinearNet x).suffixChainBwd 0 *ᵥ N.sampleResidual x y)
          (N.forwardAct (0 : Fin 2).castSucc x) := by
  let N : NonlinearDNN 2 (fun _ ↦ 1) :=
    { weights := fun _ ↦ 1
      act := fun | ⟨0, _⟩ => fun z ↦ z ^ 2 | ⟨1, _⟩ => id
      actDeriv := fun | ⟨0, _⟩ => fun z ↦ 2 * z | ⟨1, _⟩ => fun _ ↦ 1 }
  have hact : ∀ l i, HasDerivAt (N.act l)
      (N.actDeriv l ((N.weights l *ᵥ N.forwardAct l.castSucc (fun _ ↦ 1)) i))
      ((N.weights l *ᵥ N.forwardAct l.castSucc (fun _ ↦ 1)) i) := fun l i ↦ by
    fin_cases l
    · let z := (N.weights 0 *ᵥ N.forwardAct (0 : Fin 2).castSucc (fun _ ↦ 1)) i
      change HasDerivAt (fun w : ℝ ↦ w ^ 2) (2 * z) z
      simpa [sq, Pi.mul_def, two_mul] using
        hasFDerivAt_iff_hasDerivAt.mp ((hasFDerivAt_id z).mul (hasFDerivAt_id z))
    · simpa [N] using hasDerivAt_id
        ((N.weights 1 *ᵥ N.forwardAct (1 : Fin 2).castSucc (fun _ ↦ 1)) i)
  have hev : N.eval (fun _ ↦ 1) 0 = 1 := by
    change N.forwardAct (1 : Fin 2).succ (fun _ ↦ 1) 0 = 1
    change N.layerMap 1 (N.layerMap 0 (fun _ ↦ 1)) 0 = 1
    simp [N, NonlinearDNN.layerMap]
  have hres : N.sampleResidual (fun _ ↦ 1) (fun _ ↦ 0) = fun _ ↦ 1 := by
    ext i; rw [Subsingleton.elim i 0]
    simp [NonlinearDNN.sampleResidual, hev]
  have hsuf :
      (N.jacobianLinearNet (fun _ ↦ 1)).suffixChainBwd 0 = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    have h1 : (N.jacobianLinearNet (fun _ ↦ 1)).weights 1 = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
      simp [N, NonlinearDNN.jacobianLinearNet, NonlinearDNN.elemJacobian, NonlinearDNN.actDerivDiag]
    exact ((N.jacobianLinearNet (fun _ ↦ 1)).weightChainBwd_single 1).trans
      (by rw [h1, Matrix.transpose_one])
  have hgrad : N.nonlinearSampleGradLayer 0 (fun _ ↦ 1) (fun _ ↦ 0) 0 0 = 2 := by
    rw [N.nonlinearSampleGradLayer_eq_mul_transpose 0 (fun _ ↦ 1) (fun _ ↦ 0), hsuf, hres]
    simp [N, NonlinearDNN.actDerivDiag, Matrix.vecMulVec_apply]
  have homit : Matrix.vecMulVec
      ((N.jacobianLinearNet (fun _ ↦ 1)).suffixChainBwd 0 *ᵥ
        N.sampleResidual (fun _ ↦ 1) (fun _ ↦ 0))
      (N.forwardAct (0 : Fin 2).castSucc (fun _ ↦ 1)) 0 0 = 1 := by
    rw [hsuf, hres]; simp [Matrix.vecMulVec_apply]
  refine ⟨N, fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ by simp [N], rfl, hact, hgrad, ?_, homit, fun h ↦ by
    have h00 := congr_fun (congr_fun h 0) 0; rw [hgrad, homit] at h00; norm_num at h00⟩
  have hf := N.fderiv_sampleLoss_updateLayer_vecRow_apply 0 (fun _ ↦ 1) (fun _ ↦ 0) hact 1
  have hvec : vecRow (1 : Matrix (Fin 1) (Fin 1) ℝ) = fun _ ↦ 1 := by
    ext ⟨i, j⟩; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simp [vecRow]
  rw [← hvec, hf]; simp [hgrad]

end Papers.arxiv_2106_16225
