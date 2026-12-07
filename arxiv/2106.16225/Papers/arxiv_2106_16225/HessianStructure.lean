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

public import Papers.arxiv_2106_16225.Backprop

/-!
# Hessian Structure, Gauss–Newton Decomposition, and Range Compression

This module formalizes the block-wise outer-product and functional Hessian structure,
equivalence with the Gauss–Newton decomposition, column-transposition rank invariance, exact
second-order Fréchet derivative verification, and Hessian range-compression formulas from Section 3
and Appendix S1.1 of S. P. Singh, G. Bachmann, and T. Hofmann, *Analytic Insights into Structure
and Rank of Neural Network Hessian Maps* (`arXiv:2106.16225v2`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2106_16225.ParamIdx`, `Papers.arxiv_2106_16225.TransParamIdx`,
  `Papers.arxiv_2106_16225.paramToTransParamEquiv`,
  `Papers.arxiv_2106_16225.blockKroneckerComm`: row-wise vectorized parameter and transposed
  parameter index spaces and their canonical block-wise commutation permutation.
* `Papers.arxiv_2106_16225.DeepLinearNet.outerHessianBlock`,
  `Papers.arxiv_2106_16225.DeepLinearNet.outerHessian`,
  `Papers.arxiv_2106_16225.DeepLinearNet.transFunctionalHessianBlock`,
  `Papers.arxiv_2106_16225.DeepLinearNet.transFunctionalHessian`,
  `Papers.arxiv_2106_16225.DeepLinearNet.transFunctionalHessianColBlock`,
  `Papers.arxiv_2106_16225.DeepLinearNet.functionalHessianBlock`,
  `Papers.arxiv_2106_16225.DeepLinearNet.functionalHessian`,
  `Papers.arxiv_2106_16225.DeepLinearNet.lossHessian`,
  `Papers.arxiv_2106_16225.DeepLinearNet.rank_functionalHessian_eq_rank_transFunctionalHessian`:
  outer-product, transposed functional, non-transposed functional, and full loss Hessian matrices.
* `Papers.arxiv_2106_16225.DeepLinearNet.hasFDerivAt_vecRow_expectedGradLayer_updateLayer`,
  `DeepLinearNet.hasFDerivAt_vecRow_expectedGradLayer_updateLayer_of_isSymm`:
  Fréchet derivative verification of all diagonal and off-diagonal Hessian blocks.
* `Papers.arxiv_2106_16225.DeepLinearNet.netForwardPerturbation`,
  `Papers.arxiv_2106_16225.DeepLinearNet.outerHessian_mulVec_block`,
  `Papers.arxiv_2106_16225.DeepLinearNet.upstreamPerturbation`,
  `Papers.arxiv_2106_16225.DeepLinearNet.downstreamPerturbation`,
  `Papers.arxiv_2106_16225.DeepLinearNet.transFunctionalHessian_mulVec_block`,
  `Papers.arxiv_2106_16225.DeepLinearNet.functionalHessian_mulVec_block`: compressed range
  representations of $H_o$ and $H_f$.

## Source correspondence

Corresponds to `main.tex` and
`supplementary.tex` (`arXiv:2106.16225v2`):
* Section 3.1 (`\label{sec:hessianstruct}`, `main.tex:158-183`, Eqs. `\label{eq:outer-kl}`,
  `\label{eq:func-hess-eqn1}`, `\label{eq:func-hess-eqn2}`) & Appendix S1.1
  (`supplementary.tex:58-83`): `ParamIdx`, `TransParamIdx`, `DeepLinearNet.outerHessianBlock`,
  `DeepLinearNet.outerHessian`, `DeepLinearNet.fullJacobian`,
  `DeepLinearNet.transpose_fullJacobian_mul_fullJacobian`,
  `DeepLinearNet.transFunctionalHessianBlock`, `DeepLinearNet.transFunctionalHessian`,
  `DeepLinearNet.transFunctionalHessianColBlock`, `DeepLinearNet.functionalHessianBlock`,
  `DeepLinearNet.functionalHessian`, `DeepLinearNet.lossHessian`,
  `DeepLinearNet.rank_functionalHessian_eq_rank_transFunctionalHessian`,
  `DeepLinearNet.hasFDerivAt_vecRow_expectedGradLayer_updateLayer`,
  `DeepLinearNet.hasFDerivAt_vecRow_expectedGradLayer_updateLayer_of_isSymm`.
* Section 3.2 (`main.tex:184-212`): `DeepLinearNet.netForwardPerturbation`,
  `DeepLinearNet.outerHessian_mulVec_block`, `DeepLinearNet.upstreamPerturbation`,
  `DeepLinearNet.downstreamPerturbation`, `DeepLinearNet.transFunctionalHessian_mulVec_block`,
  `DeepLinearNet.functionalHessian_mulVec_block`.
-/

@[expose] public section

namespace Papers.arxiv_2106_16225

open Matrix
open scoped Kronecker

/-! ### 1. Hessian blocks, Gauss–Newton decomposition, and column-permutation equivalence -/

/-- Parameter index type $\Sigma_{k=1}^L (M_k \times M_{k-1})$ for row-wise vectorized network
parameters $\theta = [\mathrm{vec}_r(W^1)^\top \cdots \mathrm{vec}_r(W^L)^\top]^\top$. -/
abbrev ParamIdx (L : ℕ) (M : Fin (L + 1) → ℕ) : Type :=
  Σ k : Fin L, Fin (M k.succ) × Fin (M k.castSucc)

/-- Transposed parameter index type $\Sigma_{l=1}^L (M_{l-1} \times M_l)$ for row-wise vectorized
transposed parameters $\hat\theta = [\mathrm{vec}_r((W^1)^\top)^\top \cdots
\mathrm{vec}_r((W^L)^\top)^\top]^\top$. -/
abbrev TransParamIdx (L : ℕ) (M : Fin (L + 1) → ℕ) : Type :=
  Σ l : Fin L, Fin (M l.castSucc) × Fin (M l.succ)

/-- The cardinality of `ParamIdx L M` equals `totalParams L M`. -/
theorem card_paramIdx (L : ℕ) (M : Fin (L + 1) → ℕ) :
    Fintype.card (ParamIdx L M) = totalParams L M := by simp [ParamIdx, totalParams_def]

/-- The cardinality of `TransParamIdx L M` equals `totalParams L M`. -/
theorem card_transParamIdx (L : ℕ) (M : Fin (L + 1) → ℕ) :
    Fintype.card (TransParamIdx L M) = totalParams L M := by
  simp [TransParamIdx, totalParams_def, Nat.mul_comm]

/-- Canonical equivalence `ParamIdx L M ≃ TransParamIdx L M` swapping `(i, j) ↔ (j, i)` in each
layer block. -/
def paramToTransParamEquiv (L : ℕ) (M : Fin (L + 1) → ℕ) : ParamIdx L M ≃ TransParamIdx L M :=
  Equiv.sigmaCongrRight fun _ ↦ Equiv.prodComm _ _

@[simp, grind =] theorem paramToTransParamEquiv_apply {L : ℕ} {M : Fin (L + 1) → ℕ}
    (x : ParamIdx L M) : paramToTransParamEquiv L M x = ⟨x.1, x.2.swap⟩ := by rfl

@[simp, grind =] theorem paramToTransParamEquiv_symm_apply {L : ℕ} {M : Fin (L + 1) → ℕ}
    (y : TransParamIdx L M) : (paramToTransParamEquiv L M).symm y = ⟨y.1, y.2.swap⟩ := by rfl

/-- Block-diagonal Kronecker commutation permutation matrix reindexing `TransParamIdx L M` to
`ParamIdx L M`. -/
def blockKroneckerComm (L : ℕ) (M : Fin (L + 1) → ℕ) :
    Matrix (TransParamIdx L M) (ParamIdx L M) ℝ :=
  (1 : Matrix (ParamIdx L M) (ParamIdx L M) ℝ).submatrix (paramToTransParamEquiv L M).symm id

/-- Full row-wise vectorized parameter perturbation $\Delta\theta$. -/
def paramVecRow {L : ℕ} {M : Fin (L + 1) → ℕ}
    (ΔW : ∀ l : Fin L, Matrix (Fin (M l.succ)) (Fin (M l.castSucc)) ℝ) :
    ParamIdx L M → ℝ := fun p ↦ vecRow (ΔW p.1) p.2

/-- Full row-wise vectorized transposed parameter perturbation $\widehat{\Delta\theta}$. -/
def transParamVecRow {L : ℕ} {M : Fin (L + 1) → ℕ}
    (ΔW : ∀ l : Fin L, Matrix (Fin (M l.succ)) (Fin (M l.castSucc)) ℝ) :
    TransParamIdx L M → ℝ := fun p ↦ vecRow (ΔW p.1)ᵀ p.2

/-- Extraction of the `k`-th layer block from a parameter vector `v : ParamIdx L M → ℝ`. -/
def paramBlock {L : ℕ} {M : Fin (L + 1) → ℕ} (v : ParamIdx L M → ℝ) (k : Fin L) :
    Fin (M k.succ) × Fin (M k.castSucc) → ℝ := fun ij ↦ v ⟨k, ij⟩

@[simp, grind =] theorem blockKroneckerComm_mulVec_paramVecRow {L : ℕ} {M : Fin (L + 1) → ℕ}
    (ΔW : ∀ l : Fin L, Matrix (Fin (M l.succ)) (Fin (M l.castSucc)) ℝ) :
    blockKroneckerComm L M *ᵥ paramVecRow ΔW = transParamVecRow ΔW := by
  ext ⟨l, j, i⟩
  simp [blockKroneckerComm, Matrix.mulVec, dotProduct, Matrix.one_apply, paramVecRow,
    transParamVecRow]

namespace DeepLinearNet

variable {L : ℕ} {M : Fin (L + 1) → ℕ}

/-- The `(k, l)`-block of the outer-product Hessian $H_o^{kl}$:
$(W^{k+1:L} W^{L:l+1}) \otimes (W^{k-1:1} \Sigma_{xx} W^{1:l-1})$. -/
def outerHessianBlock (W : DeepLinearNet L M) (Sxx : Matrix (Fin (M 0)) (Fin (M 0)) ℝ)
    (k l : Fin L) :
    Matrix (Fin (M k.succ) × Fin (M k.castSucc)) (Fin (M l.succ) × Fin (M l.castSucc)) ℝ :=
  (W.suffixChainBwd k * W.suffixChain l) ⊗ₖ (W.prefixChain k * Sxx * W.prefixChainBwd l)

/-- Full outer-product Hessian matrix $H_o \in \mathbb{R}^{p \times p}$. -/
def outerHessian (W : DeepLinearNet L M) (Sxx : Matrix (Fin (M 0)) (Fin (M 0)) ℝ) :
    Matrix (ParamIdx L M) (ParamIdx L M) ℝ :=
  Matrix.of fun p q ↦ W.outerHessianBlock Sxx p.1 q.1 p.2 q.2

/-- Definitional expansion of `DeepLinearNet.outerHessianBlock`. -/
theorem outerHessianBlock_def (W : DeepLinearNet L M) (Sxx : Matrix (Fin (M 0)) (Fin (M 0)) ℝ)
    (k l : Fin L) : W.outerHessianBlock Sxx k l =
      (W.suffixChainBwd k * W.suffixChain l) ⊗ₖ (W.prefixChain k * Sxx * W.prefixChainBwd l) := by
  rfl

@[simp, grind =] theorem outerHessian_apply (W : DeepLinearNet L M)
    (Sxx : Matrix (Fin (M 0)) (Fin (M 0)) ℝ) (k l : Fin L)
    (ij : Fin (M k.succ) × Fin (M k.castSucc)) (pq : Fin (M l.succ) × Fin (M l.castSucc)) :
    W.outerHessian Sxx ⟨k, ij⟩ ⟨l, pq⟩ = W.outerHessianBlock Sxx k l ij pq := by rfl

/-- Full network Jacobian $\nabla_\theta F(x) \in \mathbb{R}^{M_L \times p}$. -/
def fullJacobian (W : DeepLinearNet L M) (x : Fin (M 0) → ℝ) :
    Matrix (Fin (M (Fin.last L))) (ParamIdx L M) ℝ :=
  Matrix.of fun c p ↦ W.layerJacobian p.1 x c p.2

/-- **Full Gauss–Newton outer-product decomposition at a sample `x`**:
$(\nabla_\theta F(x))^\top (\nabla_\theta F(x)) = H_o(x x^\top)$. -/
theorem transpose_fullJacobian_mul_fullJacobian (W : DeepLinearNet L M) (x : Fin (M 0) → ℝ) :
    (W.fullJacobian x)ᵀ * W.fullJacobian x = W.outerHessian (Matrix.vecMulVec x x) := by
  ext ⟨k, ij⟩ ⟨l, pq⟩
  rw [outerHessian_apply, outerHessianBlock_def, ← transpose_layerJacobian_mul_layerJacobian]; rfl

/-- The `(k, l)`-block of the transposed functional Hessian $\widehat{H}_f^{kl}$:
* for $k < l$: $W^{k+1:l-1} \otimes (W^{k-1:1} \Omega^\top W^{L:l+1})$,
* for $l < k$: $(W^{k+1:L} \Omega W^{1:l-1}) \otimes W^{k-1:l+1}$,
* for $k = l$: $0$. -/
def transFunctionalHessianBlock (W : DeepLinearNet L M)
    (Ω : Matrix (Fin (M (Fin.last L))) (Fin (M 0)) ℝ) (k l : Fin L) :
    Matrix (Fin (M k.succ) × Fin (M k.castSucc)) (Fin (M l.castSucc) × Fin (M l.succ)) ℝ :=
  if hkl : k < l then
    W.weightChainBwd k.succ l.castSucc hkl ⊗ₖ (W.prefixChain k * Ωᵀ * W.suffixChain l)
  else if hlk : l < k then
    (W.suffixChainBwd k * Ω * W.prefixChainBwd l) ⊗ₖ W.weightChainFwd k.castSucc l.succ hlk
  else 0

@[simp, grind =] theorem transFunctionalHessianBlock_of_lt (W : DeepLinearNet L M)
    (Ω : Matrix (Fin (M (Fin.last L))) (Fin (M 0)) ℝ) {k l : Fin L} (hkl : k < l) :
    W.transFunctionalHessianBlock Ω k l =
      W.weightChainBwd k.succ l.castSucc hkl ⊗ₖ (W.prefixChain k * Ωᵀ * W.suffixChain l) := by
  simp [transFunctionalHessianBlock, hkl]

@[simp, grind =] theorem transFunctionalHessianBlock_of_gt (W : DeepLinearNet L M)
    (Ω : Matrix (Fin (M (Fin.last L))) (Fin (M 0)) ℝ) {k l : Fin L} (hlk : l < k) :
    W.transFunctionalHessianBlock Ω k l =
      (W.suffixChainBwd k * Ω * W.prefixChainBwd l) ⊗ₖ
        W.weightChainFwd k.castSucc l.succ hlk := by
  have hnot : ¬ k < l := not_lt_of_gt hlk
  simp [transFunctionalHessianBlock, hnot, hlk]

@[simp, grind =] theorem transFunctionalHessianBlock_self (W : DeepLinearNet L M)
    (Ω : Matrix (Fin (M (Fin.last L))) (Fin (M 0)) ℝ) (k : Fin L) :
    W.transFunctionalHessianBlock Ω k k = 0 := by simp [transFunctionalHessianBlock]

/-- Full transposed functional Hessian $\widehat{H}_f$. -/
def transFunctionalHessian (W : DeepLinearNet L M)
    (Ω : Matrix (Fin (M (Fin.last L))) (Fin (M 0)) ℝ) :
    Matrix (ParamIdx L M) (TransParamIdx L M) ℝ :=
  Matrix.of fun p q ↦ W.transFunctionalHessianBlock Ω p.1 q.1 p.2 q.2

/-- The `l`-th column block $\widehat{H}_f^{\bullet l}$ of the transposed functional Hessian. -/
def transFunctionalHessianColBlock (W : DeepLinearNet L M)
    (Ω : Matrix (Fin (M (Fin.last L))) (Fin (M 0)) ℝ) (l : Fin L) :
    Matrix (ParamIdx L M) (Fin (M l.castSucc) × Fin (M l.succ)) ℝ :=
  Matrix.of fun p ji ↦ W.transFunctionalHessianBlock Ω p.1 l p.2 ji

@[simp, grind =] theorem transFunctionalHessianColBlock_apply (W : DeepLinearNet L M)
    (Ω : Matrix (Fin (M (Fin.last L))) (Fin (M 0)) ℝ) (l : Fin L)
    (k : Fin L) (ij : Fin (M k.succ) × Fin (M k.castSucc))
    (pq : Fin (M l.castSucc) × Fin (M l.succ)) :
    W.transFunctionalHessianColBlock Ω l ⟨k, ij⟩ pq =
      W.transFunctionalHessianBlock Ω k l ij pq := by rfl

/-- The `(k, l)`-block of the non-transposed functional Hessian $H_f^{kl}$. -/
def functionalHessianBlock (W : DeepLinearNet L M)
    (Ω : Matrix (Fin (M (Fin.last L))) (Fin (M 0)) ℝ) (k l : Fin L) :
    Matrix (Fin (M k.succ) × Fin (M k.castSucc)) (Fin (M l.succ) × Fin (M l.castSucc)) ℝ :=
  W.transFunctionalHessianBlock Ω k l *
    Matrix.kroneckerComm ℝ (Fin (M l.castSucc)) (Fin (M l.succ))

/-- Full non-transposed functional Hessian $H_f \in \mathbb{R}^{p \times p}$. -/
def functionalHessian (W : DeepLinearNet L M)
    (Ω : Matrix (Fin (M (Fin.last L))) (Fin (M 0)) ℝ) :
    Matrix (ParamIdx L M) (ParamIdx L M) ℝ :=
  Matrix.of fun p q ↦ W.functionalHessianBlock Ω p.1 q.1 p.2 q.2

/-- The `(k, l)`-block of the full loss Hessian $H_{\mathcal{L}}^{kl} = H_o^{kl} + H_f^{kl}$. -/
def lossHessianBlock (W : DeepLinearNet L M) (Sxx : Matrix (Fin (M 0)) (Fin (M 0)) ℝ)
    (Ω : Matrix (Fin (M (Fin.last L))) (Fin (M 0)) ℝ) (k l : Fin L) :
    Matrix (Fin (M k.succ) × Fin (M k.castSucc)) (Fin (M l.succ) × Fin (M l.castSucc)) ℝ :=
  W.outerHessianBlock Sxx k l + W.functionalHessianBlock Ω k l

/-- Full loss Hessian $H_{\mathcal{L}} = H_o + H_f \in \mathbb{R}^{p \times p}$. -/
def lossHessian (W : DeepLinearNet L M) (Sxx : Matrix (Fin (M 0)) (Fin (M 0)) ℝ)
    (Ω : Matrix (Fin (M (Fin.last L))) (Fin (M 0)) ℝ) :
    Matrix (ParamIdx L M) (ParamIdx L M) ℝ :=
  W.outerHessian Sxx + W.functionalHessian Ω

/-- Definitional expansion of `DeepLinearNet.functionalHessianBlock`. -/
theorem functionalHessianBlock_def (W : DeepLinearNet L M)
    (Ω : Matrix (Fin (M (Fin.last L))) (Fin (M 0)) ℝ) (k l : Fin L) :
    W.functionalHessianBlock Ω k l = W.transFunctionalHessianBlock Ω k l *
      Matrix.kroneckerComm ℝ (Fin (M l.castSucc)) (Fin (M l.succ)) := by rfl

/-- Definitional expansion of `DeepLinearNet.lossHessianBlock`. -/
theorem lossHessianBlock_def (W : DeepLinearNet L M) (Sxx : Matrix (Fin (M 0)) (Fin (M 0)) ℝ)
    (Ω : Matrix (Fin (M (Fin.last L))) (Fin (M 0)) ℝ) (k l : Fin L) :
    W.lossHessianBlock Sxx Ω k l =
      W.outerHessianBlock Sxx k l + W.functionalHessianBlock Ω k l := by
  rfl

/-- Definitional expansion of `DeepLinearNet.lossHessian`. -/
theorem lossHessian_def (W : DeepLinearNet L M) (Sxx : Matrix (Fin (M 0)) (Fin (M 0)) ℝ)
    (Ω : Matrix (Fin (M (Fin.last L))) (Fin (M 0)) ℝ) :
    W.lossHessian Sxx Ω = W.outerHessian Sxx + W.functionalHessian Ω := by rfl

@[simp, grind =] theorem functionalHessianBlock_self (W : DeepLinearNet L M)
    (Ω : Matrix (Fin (M (Fin.last L))) (Fin (M 0)) ℝ) (k : Fin L) :
    W.functionalHessianBlock Ω k k = 0 := by
  rw [functionalHessianBlock_def, transFunctionalHessianBlock_self, Matrix.zero_mul]

/-- Each `functionalHessianBlock` is obtained from `transFunctionalHessianBlock` by swapping column
pair indices. -/
theorem functionalHessianBlock_eq_submatrix (W : DeepLinearNet L M)
    (Ω : Matrix (Fin (M (Fin.last L))) (Fin (M 0)) ℝ) (k l : Fin L) :
    W.functionalHessianBlock Ω k l =
      (W.transFunctionalHessianBlock Ω k l).submatrix id
        (Equiv.prodComm (Fin (M l.succ)) (Fin (M l.castSucc))) :=
  Matrix.mul_kroneckerComm (W.transFunctionalHessianBlock Ω k l)

/-- **Column-permutation relation between $H_f$ and $\widehat{H}_f$**. -/
theorem functionalHessian_eq_submatrix_transFunctionalHessian (W : DeepLinearNet L M)
    (Ω : Matrix (Fin (M (Fin.last L))) (Fin (M 0)) ℝ) :
    W.functionalHessian Ω =
      (W.transFunctionalHessian Ω).submatrix (Equiv.refl _) (paramToTransParamEquiv L M) := by
  ext p q; rw [functionalHessian, Matrix.of_apply, functionalHessianBlock_eq_submatrix]; rfl

/-- Matrix-multiplication form of the column-permutation equivalence:
$H_f = \widehat{H}_f \, K_{\mathrm{block}}$. -/
theorem functionalHessian_eq_transFunctionalHessian_mul_blockKroneckerComm
    (W : DeepLinearNet L M) (Ω : Matrix (Fin (M (Fin.last L))) (Fin (M 0)) ℝ) :
    W.functionalHessian Ω = W.transFunctionalHessian Ω * blockKroneckerComm L M := by
  ext p q; rw [functionalHessian_eq_submatrix_transFunctionalHessian]
  simp only [blockKroneckerComm, Matrix.submatrix_apply, Equiv.refl_apply, id_eq,
    Matrix.mul_apply, Matrix.one_apply, Equiv.symm_apply_eq, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

@[simp, grind =] theorem rank_functionalHessian_eq_rank_transFunctionalHessian
    (W : DeepLinearNet L M) (Ω : Matrix (Fin (M (Fin.last L))) (Fin (M 0)) ℝ) :
    (W.functionalHessian Ω).rank = (W.transFunctionalHessian Ω).rank := by
  rw [functionalHessian_eq_submatrix_transFunctionalHessian,
    Matrix.rank_submatrix (W.transFunctionalHessian Ω) (Equiv.refl _) (paramToTransParamEquiv L M)]

/-! ### 2. Second-derivative verification of the Hessian blocks -/

/-- Action of `outerHessianBlock W Sxxᵀ k l` on `vecRow ΔWl`. -/
theorem outerHessianBlock_transpose_mulVec_vecRow (W : DeepLinearNet L M)
    (Sxx : Matrix (Fin (M 0)) (Fin (M 0)) ℝ) (k l : Fin L)
    (ΔWl : Matrix (Fin (M l.succ)) (Fin (M l.castSucc)) ℝ) :
    W.outerHessianBlock Sxxᵀ k l *ᵥ vecRow ΔWl =
      vecRow (W.suffixChainBwd k * (W.suffixChain l * ΔWl * W.prefixChain l) *
        Sxx * W.prefixChainBwd k) := by
  have hB : (W.prefixChain l * Sxx * W.prefixChainBwd k)ᵀ =
      W.prefixChain k * Sxxᵀ * W.prefixChainBwd l := by simp [Matrix.mul_assoc]
  calc W.outerHessianBlock Sxxᵀ k l *ᵥ vecRow ΔWl
      = ((W.suffixChainBwd k * W.suffixChain l) ⊗ₖ
          (W.prefixChain l * Sxx * W.prefixChainBwd k)ᵀ) *ᵥ vecRow ΔWl := by
        rw [outerHessianBlock_def, hB]
    _ = vecRow ((W.suffixChainBwd k * W.suffixChain l) * ΔWl *
          (W.prefixChain l * Sxx * W.prefixChainBwd k)) := (vecRow_mul_mul _ ΔWl _).symm
    _ = vecRow (W.suffixChainBwd k * (W.suffixChain l * ΔWl * W.prefixChain l) *
          Sxx * W.prefixChainBwd k) := by simp [Matrix.mul_assoc]

/-- Action of `transFunctionalHessianBlock W Ω k l` on `vecRow (ΔWl)ᵀ` equals the action of
`functionalHessianBlock W Ω k l` on `vecRow ΔWl`. -/
theorem functionalHessianBlock_mulVec_vecRow_eq_trans (W : DeepLinearNet L M)
    (Ω : Matrix (Fin (M (Fin.last L))) (Fin (M 0)) ℝ) (k l : Fin L)
    (ΔWl : Matrix (Fin (M l.succ)) (Fin (M l.castSucc)) ℝ) :
    W.functionalHessianBlock Ω k l *ᵥ vecRow ΔWl =
      W.transFunctionalHessianBlock Ω k l *ᵥ vecRow (ΔWl)ᵀ := by
  rw [functionalHessianBlock_def, ← Matrix.mulVec_mulVec, kroneckerComm_mulVec_vecRow]

/-- Action of `transFunctionalHessianBlock W Ω k l` on `vecRow (ΔWl)ᵀ` for $k < l$. -/
theorem transFunctionalHessianBlock_mulVec_vecRow_of_lt (W : DeepLinearNet L M)
    (Ω : Matrix (Fin (M (Fin.last L))) (Fin (M 0)) ℝ) {k l : Fin L} (hkl : k < l)
    (ΔWl : Matrix (Fin (M l.succ)) (Fin (M l.castSucc)) ℝ) :
    W.transFunctionalHessianBlock Ω k l *ᵥ vecRow (ΔWl)ᵀ =
      vecRow ((W.suffixChain l * ΔWl * W.weightChainFwd l.castSucc k.succ hkl)ᵀ *
        Ω * W.prefixChainBwd k) := by
  have hB : (W.suffixChainBwd l * Ω * W.prefixChainBwd k)ᵀ =
      W.prefixChain k * Ωᵀ * W.suffixChain l := by simp [Matrix.mul_assoc]
  rw [transFunctionalHessianBlock_of_lt W Ω hkl, ← hB, ← vecRow_mul_mul]
  congr 1; simp [Matrix.mul_assoc]

/-- Action of `transFunctionalHessianBlock W Ω k l` on `vecRow (ΔWl)ᵀ` for $l < k$. -/
theorem transFunctionalHessianBlock_mulVec_vecRow_of_gt (W : DeepLinearNet L M)
    (Ω : Matrix (Fin (M (Fin.last L))) (Fin (M 0)) ℝ) {k l : Fin L} (hlk : l < k)
    (ΔWl : Matrix (Fin (M l.succ)) (Fin (M l.castSucc)) ℝ) :
    W.transFunctionalHessianBlock Ω k l *ᵥ vecRow (ΔWl)ᵀ =
      vecRow (W.suffixChainBwd k * Ω *
        (W.weightChainFwd k.castSucc l.succ hlk * ΔWl * W.prefixChain l)ᵀ) := by
  have hB : (W.weightChainBwd l.succ k.castSucc hlk)ᵀ =
      W.weightChainFwd k.castSucc l.succ hlk := W.transpose_weightChainBwd l.succ k.castSucc hlk
  rw [transFunctionalHessianBlock_of_gt W Ω hlk, ← hB, ← vecRow_mul_mul]
  congr 1; simp [Matrix.mul_assoc]

private def vecRowMulDerivLinearMap {E m n p : Type*} [AddCommGroup E] [Module ℝ E]
    [Fintype n] (L₁ : E →ₗ[ℝ] Matrix m n ℝ) (C₁ : Matrix m n ℝ)
    (L₂ : E →ₗ[ℝ] Matrix n p ℝ) (C₂ : Matrix n p ℝ) (v : E) : E →ₗ[ℝ] (m × p → ℝ) where
  toFun dw := vecRow ((L₁ v + C₁) * L₂ dw + L₁ dw * (L₂ v + C₂))
  map_add' dw₁ dw₂ := by
    ext ⟨i, j⟩; simp only [map_add, Matrix.mul_add, Matrix.add_mul, vecRow_add, Pi.add_apply]; ring
  map_smul' c dw := by
    ext ⟨i, j⟩
    simp only [map_smul, Matrix.mul_smul, Matrix.smul_mul, vecRow_add, Pi.add_apply,
      vecRow_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

private lemma hasFDerivAt_vecRow_mul_linear_add {E m n p : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Fintype n]
    (L₁ : E →ₗ[ℝ] Matrix m n ℝ) (C₁ : Matrix m n ℝ)
    (L₂ : E →ₗ[ℝ] Matrix n p ℝ) (C₂ : Matrix n p ℝ) (v : E) :
    HasFDerivAt (fun w : E ↦ vecRow ((L₁ w + C₁) * (L₂ w + C₂)))
      (vecRowMulDerivLinearMap L₁ C₁ L₂ C₂ v).toContinuousLinearMap v := by
  let l₁ (i : m) (a : n) : E →L[ℝ] ℝ :=
    ({ toFun := fun w ↦ L₁ w i a, map_add' := fun x y ↦ by simp,
       map_smul' := fun c x ↦ by simp } : E →ₗ[ℝ] ℝ).toContinuousLinearMap
  let l₂ (a : n) (j : p) : E →L[ℝ] ℝ :=
    ({ toFun := fun w ↦ L₂ w a j, map_add' := fun x y ↦ by simp,
       map_smul' := fun c x ↦ by simp } : E →ₗ[ℝ] ℝ).toContinuousLinearMap
  have hpi : HasFDerivAt (fun w : E ↦ fun ij : m × p ↦ vecRow ((L₁ w + C₁) * (L₂ w + C₂)) ij)
      (ContinuousLinearMap.pi fun ij : m × p ↦
        ∑ a : n, ((L₁ v ij.1 a + C₁ ij.1 a) • l₂ a ij.2 +
          (L₂ v a ij.2 + C₂ a ij.2) • l₁ ij.1 a)) v := by
    refine hasFDerivAt_pi.mpr fun ⟨i, j⟩ ↦ ?_
    have hsum : HasFDerivAt (fun w : E ↦ ∑ a : n, (L₁ w i a + C₁ i a) * (L₂ w a j + C₂ a j))
        (∑ a : n, ((L₁ v i a + C₁ i a) • l₂ a j + (L₂ v a j + C₂ a j) • l₁ i a)) v := by
      convert HasFDerivAt.fun_sum (𝕜 := ℝ) (u := Finset.univ)
        (A := fun a (w : E) ↦ (L₁ w i a + C₁ i a) * (L₂ w a j + C₂ a j))
        (A' := fun a ↦ (L₁ v i a + C₁ i a) • l₂ a j + (L₂ v a j + C₂ a j) • l₁ i a) (x := v) ?_
      intro a _
      have h1 : HasFDerivAt (fun w : E ↦ L₁ w i a + C₁ i a) (l₁ i a) v :=
        (l₁ i a).hasFDerivAt.add_const (C₁ i a)
      have h2 : HasFDerivAt (fun w : E ↦ L₂ w a j + C₂ a j) (l₂ a j) v :=
        (l₂ a j).hasFDerivAt.add_const (C₂ a j)
      exact h1.mul h2
    convert hsum using 1; ext w; simp [vecRow_apply, Matrix.mul_apply]
  convert hpi using 1; ext dw ⟨i, j⟩
  change (((L₁ v + C₁) * L₂ dw) i j + (L₁ dw * (L₂ v + C₂)) i j) =
    (ContinuousLinearMap.pi fun ij : m × p ↦
      ∑ a : n, ((L₁ v ij.1 a + C₁ ij.1 a) • l₂ a ij.2 +
        (L₂ v a ij.2 + C₂ a ij.2) • l₁ ij.1 a)) dw (i, j)
  simp only [Matrix.mul_apply, Matrix.add_apply, ContinuousLinearMap.pi_apply, sum_apply,
    add_apply, smul_apply, smul_eq_mul, Finset.sum_add_distrib, l₁, l₂]
  congr 1; refine Finset.sum_congr rfl fun a _ ↦ ?_
  change L₁ dw i a * (L₂ v a j + C₂ a j) = (L₂ v a j + C₂ a j) * L₁ dw i a; ring

/-- **Exact Fréchet derivative of the vectorized layer-`k` expected gradient with respect to
layer `l` weights**. -/
theorem hasFDerivAt_vecRow_expectedGradLayer_updateLayer (W : DeepLinearNet L M)
    (Sxx : Matrix (Fin (M 0)) (Fin (M 0)) ℝ)
    (Syx : Matrix (Fin (M (Fin.last L))) (Fin (M 0)) ℝ) (k l : Fin L) :
    HasFDerivAt
      (fun w : Fin (M l.succ) × Fin (M l.castSucc) → ℝ ↦
        vecRow ((W.updateLayer l ((vecRowLinearEquiv ℝ _ _).symm w)).expectedGradLayer Sxx Syx k))
      (((W.outerHessianBlock Sxxᵀ k l +
          W.functionalHessianBlock
            (W.residualCovariance Sxx Syx) k l).mulVecLin).toContinuousLinearMap)
      (vecRow (W.weights l)) := by
  let E := Fin (M l.succ) × Fin (M l.castSucc) → ℝ
  let unvec : E →ₗ[ℝ] Matrix (Fin (M l.succ)) (Fin (M l.castSucc)) ℝ :=
    (vecRowLinearEquiv ℝ (Fin (M l.succ)) (Fin (M l.castSucc))).symm.toLinearMap
  let trMap : Matrix (Fin (M l.succ)) (Fin (M l.castSucc)) ℝ →ₗ[ℝ]
      Matrix (Fin (M l.castSucc)) (Fin (M l.succ)) ℝ :=
    { toFun := Matrix.transpose, map_add' := Matrix.transpose_add,
      map_smul' := Matrix.transpose_smul }
  let Ω := W.residualCovariance Sxx Syx
  have hunvec : unvec (vecRow (W.weights l)) = W.weights l := by rfl
  rcases lt_trichotomy k l with hkl | rfl | hlk
  · let L₁ : E →ₗ[ℝ] Matrix (Fin (M k.succ)) (Fin (M (Fin.last L))) ℝ :=
      (Matrix.mulRightLinearMap ℝ (Fin (M k.succ)) (W.suffixChainBwd l)).comp
        ((Matrix.mulLeftLinearMap ℝ (Fin (M l.succ))
          (W.weightChainBwd k.succ l.castSucc hkl)).comp (trMap.comp unvec))
    let L₂ : E →ₗ[ℝ] Matrix (Fin (M (Fin.last L))) (Fin (M k.castSucc)) ℝ :=
      (Matrix.mulRightLinearMap ℝ (Fin (M (Fin.last L)))
        (W.prefixChain l * Sxx * W.prefixChainBwd k)).comp
        ((Matrix.mulLeftLinearMap ℝ (Fin (M l.castSucc)) (W.suffixChain l)).comp unvec)
    let C₂ : Matrix (Fin (M (Fin.last L))) (Fin (M k.castSucc)) ℝ := -(Syx * W.prefixChainBwd k)
    have hfun : (fun w : E ↦
        vecRow ((W.updateLayer l ((vecRowLinearEquiv ℝ _ _).symm w)).expectedGradLayer Sxx Syx k)) =
        (fun w : E ↦ vecRow ((L₁ w + 0) * (L₂ w + C₂))) := by
      ext w ij
      rw [expectedGradLayer_def, Matrix.mul_assoc,
        ← transpose_prefixChain, prefixChain_updateLayer_of_le W (le_of_lt hkl),
        transpose_prefixChain, ← transpose_suffixChain, suffixChain_updateLayer_of_lt W hkl,
        residualCovariance_def, endToEndMatrix_updateLayer, Matrix.sub_mul]
      simp [L₁, L₂, C₂, trMap, unvec, sub_eq_add_neg, Matrix.mul_assoc]
    rw [hfun]
    convert hasFDerivAt_vecRow_mul_linear_add L₁ 0 L₂ C₂ (vecRow (W.weights l)) using 1; ext dw ij
    have hv₁ : L₁ (vecRow (W.weights l)) + 0 = W.suffixChainBwd k := by
      have hs := congr_arg Matrix.transpose (W.suffixChain_eq_mul_of_lt hkl)
      dsimp [L₁, trMap]; rw [hunvec, add_zero]; simpa [Matrix.mul_assoc] using hs.symm
    have hv₂ : L₂ (vecRow (W.weights l)) + C₂ = Ω * W.prefixChainBwd k := by
      dsimp [L₂, C₂, Ω]
      rw [hunvec, residualCovariance_def, W.endToEndMatrix_eq_mul_layer l, Matrix.sub_mul]
      simp [sub_eq_add_neg, Matrix.mul_assoc]
    change ((W.outerHessianBlock Sxxᵀ k l + W.functionalHessianBlock Ω k l) *ᵥ
        vecRow (unvec dw)) ij =
      vecRow ((L₁ (vecRow (W.weights l)) + 0) * L₂ dw +
        L₁ dw * (L₂ (vecRow (W.weights l)) + C₂)) ij
    rw [hv₁, hv₂, vecRow_add, Matrix.add_mulVec, Pi.add_apply,
      outerHessianBlock_transpose_mulVec_vecRow, functionalHessianBlock_mulVec_vecRow_eq_trans,
      transFunctionalHessianBlock_mulVec_vecRow_of_lt W Ω hkl]
    simp [L₁, L₂, trMap, Matrix.mul_assoc]
  · let L₁ : E →ₗ[ℝ] Matrix (Fin (M k.succ)) (Fin (M (Fin.last L))) ℝ := 0
    let C₁ : Matrix (Fin (M k.succ)) (Fin (M (Fin.last L))) ℝ := W.suffixChainBwd k
    let L₂ : E →ₗ[ℝ] Matrix (Fin (M (Fin.last L))) (Fin (M k.castSucc)) ℝ :=
      (Matrix.mulRightLinearMap ℝ (Fin (M (Fin.last L)))
        (W.prefixChain k * Sxx * W.prefixChainBwd k)).comp
        ((Matrix.mulLeftLinearMap ℝ (Fin (M k.castSucc)) (W.suffixChain k)).comp unvec)
    let C₂ : Matrix (Fin (M (Fin.last L))) (Fin (M k.castSucc)) ℝ := -(Syx * W.prefixChainBwd k)
    have hfun : (fun w : E ↦
        vecRow ((W.updateLayer k ((vecRowLinearEquiv ℝ _ _).symm w)).expectedGradLayer Sxx Syx k)) =
        (fun w : E ↦ vecRow ((L₁ w + C₁) * (L₂ w + C₂))) := by
      ext w ij
      rw [expectedGradLayer_def, Matrix.mul_assoc, ← transpose_prefixChain, ← transpose_suffixChain,
        prefixChain_updateLayer_same, suffixChain_updateLayer_same,
        transpose_prefixChain, transpose_suffixChain,
        residualCovariance_def, endToEndMatrix_updateLayer, Matrix.sub_mul]
      simp [L₁, C₁, L₂, C₂, unvec, sub_eq_add_neg, Matrix.mul_assoc]
    rw [hfun]
    convert hasFDerivAt_vecRow_mul_linear_add L₁ C₁ L₂ C₂ (vecRow (W.weights k)) using 1; ext dw ij
    change ((W.outerHessianBlock Sxxᵀ k k + W.functionalHessianBlock Ω k k) *ᵥ
        vecRow (unvec dw)) ij =
      vecRow ((L₁ (vecRow (W.weights k)) + C₁) * L₂ dw +
        L₁ dw * (L₂ (vecRow (W.weights k)) + C₂)) ij
    rw [functionalHessianBlock_self, add_zero, outerHessianBlock_transpose_mulVec_vecRow]
    simp [L₁, C₁, L₂, Matrix.mul_assoc]
  · let L₁ : E →ₗ[ℝ] Matrix (Fin (M k.succ)) (Fin (M 0)) ℝ :=
      (Matrix.mulRightLinearMap ℝ (Fin (M k.succ)) (W.prefixChain l * Sxx)).comp
        ((Matrix.mulLeftLinearMap ℝ (Fin (M l.castSucc))
          (W.suffixChainBwd k * W.suffixChain l)).comp unvec)
    let C₁ : Matrix (Fin (M k.succ)) (Fin (M 0)) ℝ := -(W.suffixChainBwd k * Syx)
    let L₂ : E →ₗ[ℝ] Matrix (Fin (M 0)) (Fin (M k.castSucc)) ℝ :=
      (Matrix.mulRightLinearMap ℝ (Fin (M 0)) (W.weightChainBwd l.succ k.castSucc hlk)).comp
        ((Matrix.mulLeftLinearMap ℝ (Fin (M l.succ)) (W.prefixChainBwd l)).comp
          (trMap.comp unvec))
    have hfun : (fun w : E ↦
        vecRow ((W.updateLayer l ((vecRowLinearEquiv ℝ _ _).symm w)).expectedGradLayer Sxx Syx k)) =
        (fun w : E ↦ vecRow ((L₁ w + C₁) * (L₂ w + 0))) := by
      ext w ij
      rw [expectedGradLayer_def, ← transpose_suffixChain,
        suffixChain_updateLayer_of_le W (le_of_lt hlk), transpose_suffixChain,
        ← transpose_prefixChain, prefixChain_updateLayer_of_lt W hlk,
        residualCovariance_def, endToEndMatrix_updateLayer, Matrix.mul_sub]
      simp [L₁, C₁, L₂, trMap, unvec, sub_eq_add_neg, Matrix.mul_assoc]
    rw [hfun]
    convert hasFDerivAt_vecRow_mul_linear_add L₁ C₁ L₂ 0 (vecRow (W.weights l)) using 1; ext dw ij
    have hv₁ : L₁ (vecRow (W.weights l)) + C₁ = W.suffixChainBwd k * Ω := by
      dsimp [L₁, C₁, Ω]
      rw [hunvec, residualCovariance_def, W.endToEndMatrix_eq_mul_layer l, Matrix.mul_sub]
      simp [sub_eq_add_neg, Matrix.mul_assoc]
    have hv₂ : L₂ (vecRow (W.weights l)) + 0 = W.prefixChainBwd k := by
      have hp := congr_arg Matrix.transpose (W.prefixChain_eq_mul_of_lt hlk)
      dsimp [L₂, trMap]; rw [hunvec, add_zero]; simpa [Matrix.mul_assoc] using hp.symm
    change ((W.outerHessianBlock Sxxᵀ k l + W.functionalHessianBlock Ω k l) *ᵥ
        vecRow (unvec dw)) ij =
      vecRow ((L₁ (vecRow (W.weights l)) + C₁) * L₂ dw +
        L₁ dw * (L₂ (vecRow (W.weights l)) + 0)) ij
    rw [hv₁, hv₂, vecRow_add, Matrix.add_mulVec, Pi.add_apply,
      outerHessianBlock_transpose_mulVec_vecRow, functionalHessianBlock_mulVec_vecRow_eq_trans,
      transFunctionalHessianBlock_mulVec_vecRow_of_gt W Ω hlk, add_comm]
    simp [L₁, L₂, trMap, Matrix.mul_assoc]

/-- Under symmetric input covariance `hS : Sxx.IsSymm`, the Fréchet derivative of the vectorized
layer-`k` expected gradient with respect to layer `l` weights is `W.lossHessianBlock Sxx Ω k l`. -/
theorem hasFDerivAt_vecRow_expectedGradLayer_updateLayer_of_isSymm (W : DeepLinearNet L M)
    {Sxx : Matrix (Fin (M 0)) (Fin (M 0)) ℝ} (hS : Sxx.IsSymm)
    (Syx : Matrix (Fin (M (Fin.last L))) (Fin (M 0)) ℝ) (k l : Fin L) :
    HasFDerivAt
      (fun w : Fin (M l.succ) × Fin (M l.castSucc) → ℝ ↦
        vecRow ((W.updateLayer l ((vecRowLinearEquiv ℝ _ _).symm w)).expectedGradLayer Sxx Syx k))
      (((W.lossHessianBlock Sxx
          (W.residualCovariance Sxx Syx) k l).mulVecLin).toContinuousLinearMap)
      (vecRow (W.weights l)) := by
  simpa [lossHessianBlock_def, hS.eq] using
    W.hasFDerivAt_vecRow_expectedGradLayer_updateLayer Sxx Syx k l

/-! ### 3. Range compression of the outer-product and functional Hessian maps -/

/-- Compressed forward perturbation matrix
$\bar\Delta = \sum_{l=1}^L W^{L:l+1} \,\Delta W^l\, W^{l-1:1} \in \mathbb{R}^{M_L \times M_0}$. -/
def netForwardPerturbation (W : DeepLinearNet L M)
    (ΔW : ∀ l : Fin L, Matrix (Fin (M l.succ)) (Fin (M l.castSucc)) ℝ) :
    Matrix (Fin (M (Fin.last L))) (Fin (M 0)) ℝ :=
  ∑ l : Fin L, W.suffixChain l * ΔW l * W.prefixChain l

/-- Definitional expansion of `DeepLinearNet.netForwardPerturbation`. -/
theorem netForwardPerturbation_def (W : DeepLinearNet L M)
    (ΔW : ∀ l : Fin L, Matrix (Fin (M l.succ)) (Fin (M l.castSucc)) ℝ) :
    W.netForwardPerturbation ΔW = ∑ l : Fin L, W.suffixChain l * ΔW l * W.prefixChain l := by rfl

/-- Acting by `W.fullJacobian x` on `paramVecRow ΔW` evaluates
`W.netForwardPerturbation ΔW *ᵥ x`. -/
theorem fullJacobian_mulVec_paramVecRow (W : DeepLinearNet L M)
    (ΔW : ∀ l : Fin L, Matrix (Fin (M l.succ)) (Fin (M l.castSucc)) ℝ)
    (x : Fin (M 0) → ℝ) :
    W.fullJacobian x *ᵥ paramVecRow ΔW = W.netForwardPerturbation ΔW *ᵥ x := by
  have h1 : ∀ l : Fin L, (∑ ij : Fin (M l.succ) × Fin (M l.castSucc),
        fun c ↦ W.layerJacobian l x c ij * vecRow (ΔW l) ij) =
      (W.suffixChain l * ΔW l * W.prefixChain l) *ᵥ x := by
    intro l; ext c; rw [← layerJacobian_mulVec_vecRow]
    simp [Matrix.mulVec, dotProduct, Finset.sum_apply]
  ext c
  simp only [Matrix.mulVec, dotProduct, fullJacobian, Matrix.of_apply, paramVecRow,
    Fintype.sum_sigma, netForwardPerturbation_def, Matrix.sum_apply]
  trans ∑ l : Fin L, ((W.suffixChain l * ΔW l * W.prefixChain l) *ᵥ x) c
  · refine Finset.sum_congr rfl fun l _ ↦ ?_
    simpa [Finset.sum_apply] using congr_fun (h1 l) c
  · simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]; exact Finset.sum_comm

/-- **Outer-product Hessian range compression (general covariance)**. -/
theorem outerHessian_mulVec_block_transpose (W : DeepLinearNet L M)
    (Sxx : Matrix (Fin (M 0)) (Fin (M 0)) ℝ)
    (ΔW : ∀ l : Fin L, Matrix (Fin (M l.succ)) (Fin (M l.castSucc)) ℝ) (k : Fin L) :
    paramBlock (W.outerHessian Sxx *ᵥ paramVecRow ΔW) k =
      vecRow (W.suffixChainBwd k * W.netForwardPerturbation ΔW * Sxxᵀ * W.prefixChainBwd k) := by
  have hblock : paramBlock (W.outerHessian Sxx *ᵥ paramVecRow ΔW) k =
      ∑ l : Fin L, W.outerHessianBlock Sxx k l *ᵥ vecRow (ΔW l) := by
    ext ij; simp [paramBlock, outerHessian, paramVecRow, Matrix.mulVec, dotProduct,
      Fintype.sum_sigma, Finset.sum_apply]
  rw [hblock]
  have hterm : ∀ l : Fin L, W.outerHessianBlock Sxx k l *ᵥ vecRow (ΔW l) =
      vecRow (W.suffixChainBwd k * (W.suffixChain l * ΔW l * W.prefixChain l) *
        Sxxᵀ * W.prefixChainBwd k) :=
    fun l ↦ by simpa using W.outerHessianBlock_transpose_mulVec_vecRow Sxxᵀ k l (ΔW l)
  ext ij
  simp only [Finset.sum_apply, hterm, vecRow_apply, netForwardPerturbation_def, Matrix.sum_mul,
    Matrix.mul_sum, Matrix.sum_apply]

/-- **Outer-product Hessian range compression** for symmetric covariance `hS : Sxx.IsSymm`:
$H_o^{k\bullet} \Delta\theta =
\mathrm{vec}_r(W^{k+1:L} \,\bar\Delta\, \Sigma_{xx} W^{1:k-1})$. -/
theorem outerHessian_mulVec_block (W : DeepLinearNet L M)
    {Sxx : Matrix (Fin (M 0)) (Fin (M 0)) ℝ} (hS : Sxx.IsSymm)
    (ΔW : ∀ l : Fin L, Matrix (Fin (M l.succ)) (Fin (M l.castSucc)) ℝ) (k : Fin L) :
    paramBlock (W.outerHessian Sxx *ᵥ paramVecRow ΔW) k =
      vecRow (W.suffixChainBwd k * W.netForwardPerturbation ΔW * Sxx * W.prefixChainBwd k) := by
  rw [outerHessian_mulVec_block_transpose, hS.eq]

/-- Upstream compressed perturbation matrix before layer `k`:
$\Delta^{<k} = \sum_{l < k} W^{k-1:l+1} \,\Delta W^l\, W^{l-1:1}$. -/
def upstreamPerturbation (W : DeepLinearNet L M)
    (ΔW : ∀ l : Fin L, Matrix (Fin (M l.succ)) (Fin (M l.castSucc)) ℝ) (k : Fin L) :
    Matrix (Fin (M k.castSucc)) (Fin (M 0)) ℝ :=
  ∑ l : Fin L, if hlk : l < k then
    W.weightChainFwd k.castSucc l.succ hlk * ΔW l * W.prefixChain l else 0

/-- Downstream compressed perturbation matrix after layer `k`:
$\Delta^{>k} = \sum_{l > k} W^{L:l+1} \,\Delta W^l\, W^{l-1:k+1}$. -/
def downstreamPerturbation (W : DeepLinearNet L M)
    (ΔW : ∀ l : Fin L, Matrix (Fin (M l.succ)) (Fin (M l.castSucc)) ℝ) (k : Fin L) :
    Matrix (Fin (M (Fin.last L))) (Fin (M k.succ)) ℝ :=
  ∑ l : Fin L, if hkl : k < l then
    W.suffixChain l * ΔW l * W.weightChainFwd l.castSucc k.succ hkl else 0

/-- **Transposed functional Hessian range compression**:
$\widehat{H}_f^{k\bullet} \widehat{\Delta\theta} =
\mathrm{vec}_r(W^{k+1:L} \Omega (\Delta^{<k})^\top + (\Delta^{>k})^\top \Omega W^{1:k-1})$. -/
theorem transFunctionalHessian_mulVec_block (W : DeepLinearNet L M)
    (Ω : Matrix (Fin (M (Fin.last L))) (Fin (M 0)) ℝ)
    (ΔW : ∀ l : Fin L, Matrix (Fin (M l.succ)) (Fin (M l.castSucc)) ℝ) (k : Fin L) :
    paramBlock (W.transFunctionalHessian Ω *ᵥ transParamVecRow ΔW) k =
      vecRow (W.suffixChainBwd k * Ω * (W.upstreamPerturbation ΔW k)ᵀ +
        (W.downstreamPerturbation ΔW k)ᵀ * Ω * W.prefixChainBwd k) := by
  have hblock : paramBlock (W.transFunctionalHessian Ω *ᵥ transParamVecRow ΔW) k =
      ∑ l : Fin L, W.transFunctionalHessianBlock Ω k l *ᵥ vecRow (ΔW l)ᵀ := by
    ext ij; simp [paramBlock, transFunctionalHessian, transParamVecRow, Matrix.mulVec, dotProduct,
      Fintype.sum_sigma, Finset.sum_apply]
  have hterm : ∀ l : Fin L, W.transFunctionalHessianBlock Ω k l *ᵥ vecRow (ΔW l)ᵀ =
      vecRow (W.suffixChainBwd k * Ω *
        (if hlk : l < k then W.weightChainFwd k.castSucc l.succ hlk * ΔW l * W.prefixChain l
        else 0)ᵀ +
        (if hkl : k < l then W.suffixChain l * ΔW l * W.weightChainFwd l.castSucc k.succ hkl
        else 0)ᵀ * Ω * W.prefixChainBwd k) := by
    intro l; rcases lt_trichotomy k l with hkl | rfl | hlk
    · rw [transFunctionalHessianBlock_mulVec_vecRow_of_lt W Ω hkl]; simp [hkl, not_lt_of_gt hkl]
    · simp [transFunctionalHessianBlock_self]
    · rw [transFunctionalHessianBlock_mulVec_vecRow_of_gt W Ω hlk]; simp [hlk, not_lt_of_gt hlk]
  rw [hblock]; ext ⟨i, j⟩
  simp only [Finset.sum_apply, hterm, vecRow_apply, Matrix.add_apply, Finset.sum_add_distrib,
    upstreamPerturbation, downstreamPerturbation, Matrix.transpose_sum, Matrix.mul_sum,
    Matrix.sum_mul, Matrix.sum_apply]

/-- Acting by `functionalHessian W Ω` on `paramVecRow ΔW` equals acting by
`transFunctionalHessian W Ω` on `transParamVecRow ΔW`. -/
theorem functionalHessian_mulVec_paramVecRow (W : DeepLinearNet L M)
    (Ω : Matrix (Fin (M (Fin.last L))) (Fin (M 0)) ℝ)
    (ΔW : ∀ l : Fin L, Matrix (Fin (M l.succ)) (Fin (M l.castSucc)) ℝ) :
    W.functionalHessian Ω *ᵥ paramVecRow ΔW =
      W.transFunctionalHessian Ω *ᵥ transParamVecRow ΔW := by
  rw [functionalHessian_eq_transFunctionalHessian_mul_blockKroneckerComm,
    ← Matrix.mulVec_mulVec, blockKroneckerComm_mulVec_paramVecRow]

/-- **Functional Hessian range compression**:
$H_f^{k\bullet} \Delta\theta =
\mathrm{vec}_r(W^{k+1:L} \Omega (\Delta^{<k})^\top + (\Delta^{>k})^\top \Omega W^{1:k-1})$. -/
theorem functionalHessian_mulVec_block (W : DeepLinearNet L M)
    (Ω : Matrix (Fin (M (Fin.last L))) (Fin (M 0)) ℝ)
    (ΔW : ∀ l : Fin L, Matrix (Fin (M l.succ)) (Fin (M l.castSucc)) ℝ) (k : Fin L) :
    paramBlock (W.functionalHessian Ω *ᵥ paramVecRow ΔW) k =
      vecRow (W.suffixChainBwd k * Ω * (W.upstreamPerturbation ΔW k)ᵀ +
        (W.downstreamPerturbation ΔW k)ᵀ * Ω * W.prefixChainBwd k) := by
  rw [functionalHessian_mulVec_paramVecRow, transFunctionalHessian_mulVec_block]

end DeepLinearNet

end Papers.arxiv_2106_16225
