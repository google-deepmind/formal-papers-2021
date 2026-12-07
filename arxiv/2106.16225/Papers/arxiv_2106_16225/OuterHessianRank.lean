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

public import Papers.arxiv_2106_16225.Tools
public import Papers.arxiv_2106_16225.HessianStructure

/-!
# Outer-Product Hessian Rank and Bias Extensions for Deep Linear Networks

Formalizes the outer-product Hessian factorization, input-covariance rank reduction, unconditional
upper bounds and exact rank formulas for the outer-product Hessian, sharpness of the contiguous
chain-rank hypothesis for depth $L \ge 3$, and the affine-bias outer-product Hessian and rank
deficiency from Sections 4.2, 7.2 and Appendices S3, S7 of S. P. Singh, G. Bachmann, and
T. Hofmann, *Analytic Insights into Structure and Rank of Neural Network Hessian Maps*
(`arXiv:2106.16225v2`) under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2106.16225».minLayerDim`, `Papers.«arxiv-2106.16225».chainMinWidth`,
  `Papers.«arxiv-2106.16225».DeepLinearNet.HasMaximalLayerRank`,
  `Papers.«arxiv-2106.16225».DeepLinearNet.HasMaximalChainRank`: minimum network and contiguous
  chain widths together with single-layer and contiguous chain maximal-rank predicates.
* `Papers.«arxiv-2106.16225».DeepLinearNet.outerFactorBlock`,
  `Papers.«arxiv-2106.16225».DeepLinearNet.outerFactorMatrix`,
  `Papers.«arxiv-2106.16225».DeepLinearNet.outerHessian_eq_outerFactorMatrix_mul`,
  `Papers.«arxiv-2106.16225».DeepLinearNet.rank_outerHessian_eq_rank_outerFactorMatrix`,
  `Papers.«arxiv-2106.16225».preprocessWidths`,
  `Papers.«arxiv-2106.16225».DeepLinearNet.preprocessInput`,
  `Papers.«arxiv-2106.16225».DeepLinearNet.rank_outerHessian_mul_posDef_mul_transpose`:
  outer-product factorization $H_o = A_o (I_K \otimes \Sigma_{xx}) A_o^\top$ and rank-$r$ input
  covariance preprocessing.
* `Papers.«arxiv-2106.16225».DeepLinearNet.rank_outerFactorMatrix_le`,
  `Papers.«arxiv-2106.16225».DeepLinearNet.rank_outerHessian_le`,
  `Papers.«arxiv-2106.16225».DeepLinearNet.rank_outerFactorMatrix_two`,
  `Papers.«arxiv-2106.16225».DeepLinearNet.HasMaximalLayerRank.rank_outerHessian_two`,
  `Papers.«arxiv-2106.16225».DeepLinearNet.HasMaximalChainRank.rank_outerFactorMatrix`,
  `Papers.«arxiv-2106.16225».DeepLinearNet.HasMaximalChainRank.rank_outerHessian`,
  `Papers.«arxiv-2106.16225».DeepLinearNet.rank_outerHessian_preprocess_eq`,
  `Papers.«arxiv-2106.16225».exists_counterexample_outerRank_maximalLayerRank_only`:
  unconditional upper bounds, exact $2$-layer and $L$-layer outer-product Hessian rank formulas,
  and the $L = 3$ single-layer-only sharpness counterexample.
* `Papers.«arxiv-2106.16225».AffineDeepLinearNet`,
  `Papers.«arxiv-2106.16225».AffineDeepLinearNet.fullAffineJacobian`,
  `Papers.«arxiv-2106.16225».AffineDeepLinearNet.hasFDerivAt_eval_ofParamVec`,
  `Papers.«arxiv-2106.16225».AffineDeepLinearNet.biasOuterFactor`,
  `Papers.«arxiv-2106.16225».AffineDeepLinearNet.affineOuterHessian`,
  `Papers.«arxiv-2106.16225».AffineDeepLinearNet.rank_affineOuterHessian_zero_le`,
  `Papers.«arxiv-2106.16225».totalAffineParams_sub_deficiency`,
  `Papers.«arxiv-2106.16225».bias_effective_param_ratio_le_iff`,
  `Papers.«arxiv-2106.16225».bias_effective_param_ratio_le_of_uniform_hidden`,
  `Papers.«arxiv-2106.16225».exists_counterexample_bias_effective_param_ratio`:
  affine deep linear networks, Fréchet derivative of the full affine Jacobian, zero-mean bias
  outer-product Hessian rank bounds, affine rank-deficiency identity, and effective-parameter ratio
  comparisons.

## Source correspondence

Corresponds to `main.tex` and
`supplementary.tex` (`arXiv:2106.16225v2`):
* Section 4.1 Assumption A1 (`\label{assump:2}`, `main.tex:221`) & Appendix S2.6
  (`supplementary.tex:359-426`): `minLayerDim`, `chainMinWidth`,
  `DeepLinearNet.rank_weightChainFwd_le_chainMinWidth`, `DeepLinearNet.HasMaximalLayerRank`,
  `DeepLinearNet.HasMaximalChainRank`,
  `DeepLinearNet.hasMaximalLayerRank_iff_hasMaximalChainRank_of_le_one`.
* Section 4.2 (`main.tex:239-289`, Proposition 2 `\label{eq:outer-decomp}`, Theorem 3
  `\label{theorem:ub-outer}`, Corollary 4 `\label{corollary:outer-rank}`) & Appendix S3
  (`\label{supp:outer-product}`, `supplementary.tex:431-698`, Remark R1 `\label{remark:cov}`):
  - Outer-product decomposition (`main.tex:243-257`, `supplementary.tex:434-456`):
    `DeepLinearNet.outerFactorBlock`, `DeepLinearNet.outerFactorMatrix`,
    `DeepLinearNet.outerHessianBlock_eq_outerFactorBlock_mul`,
    `DeepLinearNet.outerHessian_eq_outerFactorMatrix_mul`,
    `DeepLinearNet.rank_outerHessian_eq_rank_outerFactorMatrix`,
    `DeepLinearNet.transpose_outerFactorMatrix_mulVec_paramVecRow`,
    `DeepLinearNet.rank_outerHessian_le_min`.
  - Input-covariance rank-$r$ preprocessing (`supplementary.tex:458-480`):
    `preprocessWidths`, `DeepLinearNet.preprocessInput`,
    `DeepLinearNet.rank_outerHessian_mul_mul_transpose_le_preprocess`,
    `DeepLinearNet.rank_outerHessian_mul_posDef_mul_transpose`.
  - Two-layer example (`supplementary.tex:482-492`):
    `DeepLinearNet.rank_outerFactorMatrix_two`,
    `DeepLinearNet.HasMaximalLayerRank.rank_outerFactorMatrix_two`,
    `DeepLinearNet.HasMaximalLayerRank.rank_outerHessian_two`.
  - General $L$-layer bounds, exact formulas, and $L = 3$ sharpness (`main.tex:272-286`,
    `supplementary.tex:494-698`): `DeepLinearNet.rank_outerFactorMatrix_le`,
    `DeepLinearNet.rank_outerHessian_le`, `DeepLinearNet.rank_outerHessian_preprocess_le`,
    `DeepLinearNet.HasMaximalChainRank.rank_outerFactorMatrix_eq_chain`,
    `DeepLinearNet.HasMaximalChainRank.rank_outerFactorMatrix`,
    `DeepLinearNet.HasMaximalChainRank.rank_outerHessian`,
    `DeepLinearNet.rank_outerHessian_preprocess_eq`,
    `exists_counterexample_outerRank_maximalLayerRank_only`.
* Section 7.2 (`\label{sec:bias}`, `main.tex:535-571`, Assumption A3 `\label{assump:zero-mean}`,
  Theorem 12 `\label{theorem:bias}`, Fact 13) & Appendix S7 (`\label{supp:bias}`,
  `supplementary.tex:1281-1419`, Appendices S7.1–S7.3 `\label{supp:bias-outer}`,
  `\label{formulas_bias}`):
  - Affine forward map, Jacobian, and bias outer-product Hessian (`supplementary.tex:1282-1381`,
    Eqs. `\label{eq:bias-fn}`, `\label{eq:bias-jacobian}`, `\label{eq:bias-outer-kl-final}`,
    `\label{eq:bias-B}`): `AffineDeepLinearNet`, `AffineParamIdx`, `totalAffineParams`,
    `totalAffineParams_eq_totalParams_add`, `card_affineParamIdx`,
    `AffineDeepLinearNet.forwardAffine`, `AffineDeepLinearNet.eval`,
    `AffineDeepLinearNet.forwardAffine_eq_weightChainFwd_add_zero`,
    `AffineDeepLinearNet.eval_eq_eval_add_eval_zero`, `AffineDeepLinearNet.fullAffineJacobian`,
    `AffineDeepLinearNet.hasFDerivAt_eval_ofParamVec`, `AffineDeepLinearNet.biasOuterFactor`,
    `AffineDeepLinearNet.fullAffineJacobian_eq_fromCols_add_biasOuterFactor`,
    `AffineDeepLinearNet.rank_biasOuterFactor`, `AffineDeepLinearNet.affineOuterHessian`,
    `AffineDeepLinearNet.transpose_fullAffineJacobian_mul_self`,
    `AffineDeepLinearNet.affineOuterHessian_zero_mean`,
    `AffineDeepLinearNet.rank_affineOuterHessian_zero_le_add`,
    `AffineDeepLinearNet.rank_affineOuterHessian_zero_le`,
    `AffineDeepLinearNet.rank_affineOuterHessian_zero_preprocess_le`.
  - Affine rank-deficiency identity and effective-parameter ratio comparison (`main.tex:562-571`,
    `supplementary.tex:1394-1419`): `totalAffineParams_sub_deficiency`,
    `mul_output_le_sum_bias_dims`, `bias_effective_param_ratio_le_iff`,
    `bias_effective_param_ratio_le_of_uniform_hidden`,
    `exists_counterexample_bias_effective_param_ratio`.

## Formalization notes

* Section 4.2 Theorem 3 (`main.tex:272-280`) and Corollary 4 (`main.tex:284-286`) list only
  single-layer maximal rank, while Appendix S3.3 (`supplementary.tex:512, 554`) uses contiguous
  chain maximal rank (`HasMaximalChainRank`). Single-layer maximal rank suffices for $L = 2$
  (`HasMaximalLayerRank.rank_outerHessian_two`) and the upper bound holds unconditionally
  (`rank_outerHessian_le`), whereas for $L = 3, M = (2, 1, 3, 1)$ single-layer maximal rank permits
  $W^3 W^2 = 0$ and $\mathrm{rank}(H_o(I_2)) = 1 < 2$
  (`exists_counterexample_outerRank_maximalLayerRank_only`).
* Appendix S7.3 (`supplementary.tex:1408-1418`): $(R + LK)/(P + B) \le R/P \iff LK \cdot P \le
  R \cdot B$ (`bias_effective_param_ratio_le_iff`), holding for uniform hidden width $m \ge d \ge K$
  (`bias_effective_param_ratio_le_of_uniform_hidden`), whereas $L = 2, M = (100, 10, 1)$ gives
  $121 / 1021 > 119 / 1010$ (`exists_counterexample_bias_effective_param_ratio`).
-/

@[expose] public section

namespace Papers.arxiv_2106_16225

open Matrix
open scoped Kronecker

/-! ### 1. Minimum layer width and maximal weight/chain rank assumptions -/

/-- Minimum network width $q = \min_{0 \le i \le L} M_i$ across input, hidden, and output layers. -/
def minLayerDim (L : ℕ) (M : Fin (L + 1) → ℕ) : ℕ := Finset.univ.inf' Finset.univ_nonempty M

/-- Definitional expansion of `minLayerDim`. -/
theorem minLayerDim_def (L : ℕ) (M : Fin (L + 1) → ℕ) :
    minLayerDim L M = Finset.univ.inf' Finset.univ_nonempty M := rfl

/-- `minLayerDim L M` is bounded above by every layer width `M i`. -/
theorem minLayerDim_le {L : ℕ} {M : Fin (L + 1) → ℕ} (i : Fin (L + 1)) :
    minLayerDim L M ≤ M i := Finset.inf'_le M (Finset.mem_univ i)

/-- `b ≤ minLayerDim L M` holds iff `b ≤ M i` for every layer `i`. -/
theorem le_minLayerDim_iff {L : ℕ} {M : Fin (L + 1) → ℕ} {b : ℕ} :
    b ≤ minLayerDim L M ↔ ∀ i : Fin (L + 1), b ≤ M i := by simp [minLayerDim]

/-- At least one layer `i : Fin (L + 1)` attains `M i = minLayerDim L M`. -/
theorem exists_eq_minLayerDim (L : ℕ) (M : Fin (L + 1) → ℕ) :
    ∃ i : Fin (L + 1), M i = minLayerDim L M :=
  let ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty M; ⟨i, hi.symm⟩

/-- Minimum width $\min_{i \le k \le j} M_k$ along a contiguous layer interval `[i, j]`. -/
def chainMinWidth {L : ℕ} (M : Fin (L + 1) → ℕ) (i j : Fin (L + 1)) (hij : i ≤ j) : ℕ :=
  (Finset.Icc i j).inf' ⟨i, Finset.mem_Icc.mpr ⟨le_rfl, hij⟩⟩ M

/-- Definitional expansion of `chainMinWidth`. -/
theorem chainMinWidth_def {L : ℕ} (M : Fin (L + 1) → ℕ) (i j : Fin (L + 1)) (hij : i ≤ j) :
    chainMinWidth M i j hij = (Finset.Icc i j).inf' ⟨i, Finset.mem_Icc.mpr ⟨le_rfl, hij⟩⟩ M := rfl

@[simp, grind =] theorem chainMinWidth_self {L : ℕ} (M : Fin (L + 1) → ℕ) (i : Fin (L + 1))
    (h : i ≤ i := le_rfl) : chainMinWidth M i i h = M i := by simp [chainMinWidth]

@[simp, grind =] theorem chainMinWidth_single {L : ℕ} (M : Fin (L + 1) → ℕ) (l : Fin L)
    (h : l.castSucc ≤ l.succ := Fin.castSucc_le_succ l) :
    chainMinWidth M l.castSucc l.succ h = min (M l.succ) (M l.castSucc) := by
  refine le_antisymm (le_min (Finset.inf'_le M (Finset.mem_Icc.mpr ⟨h, le_rfl⟩))
    (Finset.inf'_le M (Finset.mem_Icc.mpr ⟨le_rfl, h⟩))) (Finset.le_inf' _ _ fun k hk ↦ ?_)
  obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.mp hk
  rw [Fin.le_def, Fin.val_castSucc] at h₁
  rw [Fin.le_def, Fin.val_succ] at h₂
  rcases Nat.eq_or_lt_of_le h₁ with h_eq | h_lt
  · rw [show k = l.castSucc from Fin.ext (by rw [Fin.val_castSucc]; omega)]
    exact min_le_right _ _
  · rw [show k = l.succ from Fin.ext (by rw [Fin.val_succ]; omega)]
    exact min_le_left _ _

/-- Every layer width `M k` with `i ≤ k ≤ j` bounds `chainMinWidth M i j` from above. -/
theorem chainMinWidth_le_of_mem {L : ℕ} (M : Fin (L + 1) → ℕ) {i k j : Fin (L + 1)}
    (hik : i ≤ k) (hkj : k ≤ j) : chainMinWidth M i j (hik.trans hkj) ≤ M k :=
  Finset.inf'_le M (Finset.mem_Icc.mpr ⟨hik, hkj⟩)

/-- `minLayerDim L M` is bounded above by any `chainMinWidth M i j`. -/
theorem minLayerDim_le_chainMinWidth {L : ℕ} (M : Fin (L + 1) → ℕ) (i j : Fin (L + 1))
    (hij : i ≤ j) : minLayerDim L M ≤ chainMinWidth M i j hij :=
  Finset.le_inf' _ _ fun k _ ↦ minLayerDim_le k

namespace DeepLinearNet

variable {L : ℕ} {M : Fin (L + 1) → ℕ}

/-- Every forward weight chain $W^{j:i+1}$ has rank at most `chainMinWidth M i j`. -/
theorem rank_weightChainFwd_le_chainMinWidth (W : DeepLinearNet L M) (j i : Fin (L + 1))
    (hij : i ≤ j) : (W.weightChainFwd j i hij).rank ≤ chainMinWidth M i j hij := by
  refine Finset.le_inf' _ _ fun k hk ↦ ?_
  obtain ⟨hk₁, hk₂⟩ := Finset.mem_Icc.mp hk
  rw [W.weightChainFwd_congr hij (hk₁.trans hk₂), ← W.weightChainFwd_mul hk₁ hk₂]
  exact (Matrix.rank_mul_le_left _ _).trans ((W.weightChainFwd j k hk₂).rank_le_card_width.trans
    (by simp))

/-- Maximal single-layer rank predicate: $\forall l$, $\mathrm{rank}(W^l) = \min(M_l, M_{l-1})$. -/
def HasMaximalLayerRank (W : DeepLinearNet L M) : Prop :=
  ∀ l : Fin L, (W.weights l).rank = min (M l.succ) (M l.castSucc)

@[simp, grind =] theorem hasMaximalLayerRank_iff (W : DeepLinearNet L M) :
    W.HasMaximalLayerRank ↔ ∀ l : Fin L, (W.weights l).rank = min (M l.succ) (M l.castSucc) := .rfl

/-- Maximal contiguous chain rank: every $W^{j:i+1}$ (`i ≤ j`) has rank `chainMinWidth M i j`. -/
def HasMaximalChainRank (W : DeepLinearNet L M) : Prop :=
  ∀ (j i : Fin (L + 1)) (hij : i ≤ j), (W.weightChainFwd j i hij).rank = chainMinWidth M i j hij

@[simp, grind =] theorem hasMaximalChainRank_iff (W : DeepLinearNet L M) :
    W.HasMaximalChainRank ↔ ∀ (j i : Fin (L + 1)) (hij : i ≤ j),
      (W.weightChainFwd j i hij).rank = chainMinWidth M i j hij := .rfl

/-- Contiguous chain maximal rank implies single-layer maximal rank. -/
theorem HasMaximalChainRank.hasMaximalLayerRank {W : DeepLinearNet L M}
    (hW : W.HasMaximalChainRank) : W.HasMaximalLayerRank :=
  fun l ↦ by simpa using hW l.succ l.castSucc (Fin.castSucc_le_succ l)

/-- For depth $L \le 1$, single-layer and contiguous chain maximal rank are equivalent. -/
theorem hasMaximalLayerRank_iff_hasMaximalChainRank_of_le_one {W : DeepLinearNet L M}
    (hL : L ≤ 1) : W.HasMaximalLayerRank ↔ W.HasMaximalChainRank := by
  refine ⟨fun hW j i hij ↦ ?_, HasMaximalChainRank.hasMaximalLayerRank⟩
  rcases eq_or_lt_of_le hij with rfl | hlt
  · simp [Matrix.rank_one]
  · obtain rfl : L = 1 := by
      have hj := j.isLt; rw [Fin.lt_def] at hlt; omega
    obtain rfl : i = (0 : Fin 1).castSucc :=
      Fin.ext (by have hj := j.isLt; rw [Fin.lt_def] at hlt; simp; omega)
    obtain rfl : j = (0 : Fin 1).succ :=
      Fin.ext (by have hj := j.isLt; rw [Fin.lt_def] at hlt; simp at hlt ⊢; omega)
    rw [W.weightChainFwd_single 0 hij, chainMinWidth_single M 0 hij]
    exact hW 0

/-! ### 2. Outer-product factorization and input covariance preprocessing -/

/-- Layer-`l` row block $W^{l+1:L} \otimes W^{l-1:1}$ of the outer-product factor matrix $A_o$. -/
def outerFactorBlock (W : DeepLinearNet L M) (l : Fin L) :
    Matrix (Fin (M l.succ) × Fin (M l.castSucc)) (Fin (M (Fin.last L)) × Fin (M 0)) ℝ :=
  W.suffixChainBwd l ⊗ₖ W.prefixChain l

/-- Definitional expansion of `DeepLinearNet.outerFactorBlock`. -/
theorem outerFactorBlock_def (W : DeepLinearNet L M) (l : Fin L) :
    W.outerFactorBlock l = W.suffixChainBwd l ⊗ₖ W.prefixChain l := rfl

@[simp, grind =] theorem transpose_outerFactorBlock (W : DeepLinearNet L M) (l : Fin L) :
    (W.outerFactorBlock l)ᵀ = W.suffixChain l ⊗ₖ W.prefixChainBwd l := by ext ⟨c, d⟩ ⟨i, j⟩; rfl

/-- Full outer-product factor matrix $A_o \in \mathbb{R}^{p \times K d}$ stacking all blocks. -/
def outerFactorMatrix (W : DeepLinearNet L M) :
    Matrix (ParamIdx L M) (Fin (M (Fin.last L)) × Fin (M 0)) ℝ := blockRows W.outerFactorBlock

/-- Definitional expansion of `DeepLinearNet.outerFactorMatrix`. -/
theorem outerFactorMatrix_def (W : DeepLinearNet L M) :
    W.outerFactorMatrix = blockRows W.outerFactorBlock := rfl

@[simp, grind =] theorem outerFactorMatrix_apply (W : DeepLinearNet L M) (l : Fin L)
    (ij : Fin (M l.succ) × Fin (M l.castSucc)) (cd : Fin (M (Fin.last L)) × Fin (M 0)) :
    W.outerFactorMatrix ⟨l, ij⟩ cd = W.outerFactorBlock l ij cd := rfl

/-- Blockwise factorization $H_o^{kl} = A_{o,k} (I_K \otimes \Sigma_{xx}) A_{o,l}^\top$. -/
theorem outerHessianBlock_eq_outerFactorBlock_mul (W : DeepLinearNet L M)
    (Sxx : Matrix (Fin (M 0)) (Fin (M 0)) ℝ) (k l : Fin L) :
    W.outerHessianBlock Sxx k l = W.outerFactorBlock k *
      ((1 : Matrix (Fin (M (Fin.last L))) (Fin (M (Fin.last L))) ℝ) ⊗ₖ Sxx) *
      (W.outerFactorBlock l)ᵀ := by
  rw [outerHessianBlock_def, outerFactorBlock_def, transpose_outerFactorBlock,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one]

/-- **Outer-product Hessian factorization**:
$H_o(\Sigma_{xx}) = A_o (I_K \otimes \Sigma_{xx}) A_o^\top$. -/
theorem outerHessian_eq_outerFactorMatrix_mul (W : DeepLinearNet L M)
    (Sxx : Matrix (Fin (M 0)) (Fin (M 0)) ℝ) :
    W.outerHessian Sxx = W.outerFactorMatrix *
      ((1 : Matrix (Fin (M (Fin.last L))) (Fin (M (Fin.last L))) ℝ) ⊗ₖ Sxx) *
      (W.outerFactorMatrix)ᵀ := by
  ext ⟨k, ij⟩ ⟨l, pq⟩; rw [outerHessian_apply, outerHessianBlock_eq_outerFactorBlock_mul]; rfl

/-- For positive-definite $\Sigma_{xx} \succ 0$, $\mathrm{rank}(H_o(\Sigma_{xx})) =
\mathrm{rank}(A_o)$. -/
theorem rank_outerHessian_eq_rank_outerFactorMatrix (W : DeepLinearNet L M)
    {Sxx : Matrix (Fin (M 0)) (Fin (M 0)) ℝ} (hS : Sxx.PosDef) :
    (W.outerHessian Sxx).rank = (W.outerFactorMatrix).rank := by
  rw [W.outerHessian_eq_outerFactorMatrix_mul Sxx,
    rank_mul_one_kronecker_posDef_mul_transpose W.outerFactorMatrix hS]

/-- Acting by $A_o^\top$ on $\Delta\theta$ produces `vecRow (W.netForwardPerturbation ΔW)`. -/
theorem transpose_outerFactorMatrix_mulVec_paramVecRow (W : DeepLinearNet L M)
    (ΔW : ∀ l : Fin L, Matrix (Fin (M l.succ)) (Fin (M l.castSucc)) ℝ) :
    (W.outerFactorMatrix)ᵀ *ᵥ paramVecRow ΔW = vecRow (W.netForwardPerturbation ΔW) := by
  have hblk (l : Fin L) : (W.outerFactorBlock l)ᵀ *ᵥ vecRow (ΔW l) =
      vecRow (W.suffixChain l * ΔW l * W.prefixChain l) := by
    rw [transpose_outerFactorBlock, ← transpose_prefixChain, ← vecRow_mul_mul]
  ext cd; simp only [outerFactorMatrix_def, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    blockRows_apply, Fintype.sum_sigma, netForwardPerturbation_def, vecRow_apply,
    Matrix.sum_apply]
  exact Finset.sum_congr rfl fun l _ ↦ congr_fun (hblk l) cd

end DeepLinearNet

/-- Width profile replacing $M_0$ by effective covariance rank $r$ and preserving $M_1, \dots$. -/
def preprocessWidths (L : ℕ) (M : Fin (L + 1) → ℕ) (r : ℕ) (i : Fin (L + 1)) : ℕ :=
  match i.1 with | 0 => r | _ + 1 => M i

@[simp, grind =] theorem preprocessWidths_zero (L : ℕ) (M : Fin (L + 1) → ℕ) (r : ℕ) :
    preprocessWidths L M r 0 = r := by simp [preprocessWidths]

@[simp, grind =] theorem preprocessWidths_succ (L : ℕ) (M : Fin (L + 1) → ℕ) (r : ℕ)
    (l : Fin L) : preprocessWidths L M r l.succ = M l.succ := rfl

@[simp, grind =] theorem preprocessWidths_last (L' : ℕ) (M : Fin (L' + 2) → ℕ) (r : ℕ) :
    preprocessWidths (L' + 1) M r (Fin.last (L' + 1)) = M (Fin.last (L' + 1)) := rfl

namespace DeepLinearNet

variable {L : ℕ} {M : Fin (L + 1) → ℕ}

/-- Input-preprocessed deep linear network absorbing $C \in \mathbb{R}^{M_0 \times r}$ into
$W^1 C$. -/
def preprocessInput (W : DeepLinearNet L M) {r : ℕ} (C : Matrix (Fin (M 0)) (Fin r) ℝ) :
    DeepLinearNet L (preprocessWidths L M r) where
  weights
    | ⟨0, hl⟩ =>
        W.weights ⟨0, hl⟩ * C.submatrix (finCongr (congrArg M (Fin.ext (Fin.val_zero _).symm))) id
    | ⟨k + 1, hl⟩ => W.weights ⟨k + 1, hl⟩

private lemma mul_submatrix_equiv {l m n p q o : Type*} [Fintype n] [Fintype p]
    (A : Matrix m p ℝ) (B : Matrix p q ℝ) (f : l → m) (e : n ≃ p) (g : o → q) :
    A.submatrix f e * B.submatrix e g = (A * B).submatrix f g := by
  ext i j; simp only [Matrix.mul_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp e fun k ↦ A (f i) k * B k (g j)

private def preprocessSuccEquiv {L' : ℕ} {M : Fin (L' + 2) → ℕ} {r m : ℕ}
    (hm : m + 1 < L' + 2) :
    Fin (M ⟨m + 1, hm⟩) ≃ Fin (preprocessWidths (L' + 1) M r ⟨m + 1, hm⟩) :=
  finCongr rfl

private lemma weightChainFwd_preprocessInput_succ {L' : ℕ} {M : Fin (L' + 2) → ℕ}
    (W : DeepLinearNet (L' + 1) M) {r : ℕ} (C : Matrix (Fin (M 0)) (Fin r) ℝ)
    {b a : ℕ} (hb : b + 1 < L' + 2) (ha : a + 1 < L' + 2)
    (hle : (⟨a + 1, ha⟩ : Fin (L' + 2)) ≤ ⟨b + 1, hb⟩) :
    ((W.preprocessInput C).weightChainFwd ⟨b + 1, hb⟩ ⟨a + 1, ha⟩ hle).submatrix
        (preprocessSuccEquiv hb) (preprocessSuccEquiv ha) =
      W.weightChainFwd ⟨b + 1, hb⟩ ⟨a + 1, ha⟩ hle := by
  induction b with
  | zero =>
    have ha0 : a = 0 := by change a + 1 ≤ 0 + 1 at hle; omega
    subst ha0
    have hba : hb = ha := rfl
    subst hba
    rw [weightChainFwd_self, weightChainFwd_self, Matrix.submatrix_one_equiv]
  | succ b ih =>
    rcases eq_or_lt_of_le hle with h_eq | h_lt
    · have hab : a = b + 1 := Nat.succ.inj (congrArg Fin.val h_eq)
      subst hab
      have hba : hb = ha := rfl
      subst hba
      rw [weightChainFwd_self, weightChainFwd_self, Matrix.submatrix_one_equiv]
    · let l : Fin (L' + 1) := ⟨b + 1, Nat.lt_of_succ_lt_succ hb⟩
      have hle' : (⟨a + 1, ha⟩ : Fin (L' + 2)) ≤ l.castSucc := Nat.le_of_lt_succ h_lt
      have hstep1 : (W.preprocessInput C).weightChainFwd ⟨b + 1 + 1, hb⟩ ⟨a + 1, ha⟩ hle =
          (W.preprocessInput C).weights l *
            (W.preprocessInput C).weightChainFwd l.castSucc ⟨a + 1, ha⟩ hle' :=
        weightChainFwd_succ_left (W.preprocessInput C) l hle'
      have hstep2 : W.weightChainFwd ⟨b + 1 + 1, hb⟩ ⟨a + 1, ha⟩ hle =
          W.weights l * W.weightChainFwd l.castSucc ⟨a + 1, ha⟩ hle' :=
        weightChainFwd_succ_left W l hle'
      have hw : ((W.preprocessInput C).weights l).submatrix
          (preprocessSuccEquiv hb) (preprocessSuccEquiv l.castSucc.2) = W.weights l := by
        ext i j; rfl
      have hih : ((W.preprocessInput C).weightChainFwd l.castSucc ⟨a + 1, ha⟩ hle').submatrix
          (preprocessSuccEquiv l.castSucc.2) (preprocessSuccEquiv ha) =
          W.weightChainFwd l.castSucc ⟨a + 1, ha⟩ hle' := ih l.castSucc.2 hle'
      rw [hstep1, hstep2, ← mul_submatrix_equiv _ _ (preprocessSuccEquiv hb)
        (preprocessSuccEquiv l.castSucc.2) (preprocessSuccEquiv ha), hw, hih]

private lemma weightChainBwd_eq_self {u v : Fin (L + 1)} (W : DeepLinearNet L M) (h : u ≤ v)
    (huv : u = v) (i c : Fin (M v)) :
    W.weightChainBwd u v h (finCongr (congrArg M huv.symm) i) c =
      (1 : Matrix (Fin (M v)) (Fin (M v)) ℝ) i c := by subst huv; simp

private lemma weightChainFwd_eq_self {u v : Fin (L + 1)} (W : DeepLinearNet L M) (h : v ≤ u)
    (huv : u = v) (j d : Fin (M v)) :
    W.weightChainFwd u v h (finCongr (congrArg M huv.symm) j) d =
      (1 : Matrix (Fin (M v)) (Fin (M v)) ℝ) j d := by subst huv; simp

private lemma prefixChain_eq_submatrix_one (W : DeepLinearNet L M) {l0 : Fin L}
    (h0 : l0.castSucc = 0) :
    W.prefixChain l0 = (1 : Matrix (Fin (M 0)) (Fin (M 0)) ℝ).submatrix
      (finCongr (congrArg M h0)) id := by
  ext i j
  have hi : finCongr (congrArg M h0.symm) (finCongr (congrArg M h0) i) = i := Fin.ext rfl
  have h := W.weightChainFwd_eq_self (Fin.zero_le _) h0 (finCongr (congrArg M h0) i) j
  rw [hi] at h
  exact h

private def preprocessColEquiv {L' : ℕ} {M : Fin (L' + 2) → ℕ} {r : ℕ} :
    Fin (M (Fin.last (L' + 1))) × Fin r ≃
      Fin (preprocessWidths (L' + 1) M r (Fin.last (L' + 1))) ×
        Fin (preprocessWidths (L' + 1) M r 0) :=
  Equiv.prodCongr (finCongr (preprocessWidths_last L' M r).symm)
    (finCongr (preprocessWidths_zero (L' + 1) M r).symm)

private def preprocessReindexedBlock {L' : ℕ} {M : Fin (L' + 2) → ℕ}
    (W : DeepLinearNet (L' + 1) M) {r : ℕ} (C : Matrix (Fin (M 0)) (Fin r) ℝ)
    (l : Fin (L' + 1)) :
    Matrix (Fin (preprocessWidths (L' + 1) M r l.succ) ×
        Fin (preprocessWidths (L' + 1) M r l.castSucc))
      (Fin (M (Fin.last (L' + 1))) × Fin r) ℝ :=
  ((W.preprocessInput C).outerFactorBlock l).submatrix id preprocessColEquiv

private def preprocessBlockLeftFactor {L' : ℕ} {M : Fin (L' + 2) → ℕ} {r : ℕ}
    (C : Matrix (Fin (M 0)) (Fin r) ℝ) : (l : Fin (L' + 1)) →
      Matrix (Fin (M l.succ) × Fin (M l.castSucc))
        (Fin (preprocessWidths (L' + 1) M r l.succ) ×
          Fin (preprocessWidths (L' + 1) M r l.castSucc)) ℝ
  | ⟨0, hl⟩ =>
      let l0 : Fin (L' + 1) := ⟨0, hl⟩
      ((1 : Matrix (Fin (M l0.succ)) (Fin (M l0.succ)) ℝ).submatrix (Equiv.refl _)
          (finCongr (preprocessWidths_succ (L' + 1) M r l0))) ⊗ₖ
        C.submatrix (finCongr (congrArg M (Fin.ext (Fin.val_zero _).symm)))
          (finCongr (show preprocessWidths (L' + 1) M r l0.castSucc = r from rfl))
  | ⟨k + 1, hl⟩ =>
      let lk : Fin (L' + 1) := ⟨k + 1, hl⟩
      ((1 : Matrix (Fin (M lk.succ)) (Fin (M lk.succ)) ℝ).submatrix (Equiv.refl _)
          (finCongr (preprocessWidths_succ (L' + 1) M r lk))) ⊗ₖ
        ((1 : Matrix (Fin (M lk.castSucc)) (Fin (M lk.castSucc)) ℝ).submatrix (Equiv.refl _)
          (finCongr (show preprocessWidths (L' + 1) M r lk.castSucc = M lk.castSucc from rfl)))

private lemma outerFactorBlock_mul_one_kronecker {L' : ℕ} {M : Fin (L' + 2) → ℕ}
    (W : DeepLinearNet (L' + 1) M) {r : ℕ} (C : Matrix (Fin (M 0)) (Fin r) ℝ)
    (l : Fin (L' + 1)) :
    W.outerFactorBlock l *
        ((1 : Matrix (Fin (M (Fin.last (L' + 1)))) (Fin (M (Fin.last (L' + 1)))) ℝ) ⊗ₖ C) =
      preprocessBlockLeftFactor C l * preprocessReindexedBlock W C l := by
  let eL : Fin (M (Fin.last (L' + 1))) ≃
      Fin (preprocessWidths (L' + 1) M r (Fin.last (L' + 1))) :=
    finCongr (preprocessWidths_last L' M r).symm
  let eZ : Fin r ≃ Fin (preprocessWidths (L' + 1) M r 0) :=
    finCongr (preprocessWidths_zero (L' + 1) M r).symm
  have hB (m : Fin (L' + 1)) : preprocessReindexedBlock W C m =
      ((W.preprocessInput C).suffixChainBwd m).submatrix id eL ⊗ₖ
        ((W.preprocessInput C).prefixChain m).submatrix id eZ := by
    ext ⟨i, j⟩ ⟨c, d⟩; rfl
  have hs (m : Fin (L' + 1)) :
      (1 : Matrix (Fin (M m.succ)) (Fin (M m.succ)) ℝ).submatrix (Equiv.refl _)
          (finCongr (preprocessWidths_succ (L' + 1) M r m)) *
        ((W.preprocessInput C).suffixChainBwd m).submatrix id eL =
      W.suffixChainBwd m := by
    let eS := finCongr (preprocessWidths_succ (L' + 1) M r m)
    have heL : eL = preprocessSuccEquiv (Nat.lt_succ_self (L' + 1)) := by
      ext x; exact rfl
    have heS : eS.symm = preprocessSuccEquiv (Nat.succ_lt_succ m.2) := by
      ext x; exact rfl
    have hsubS : ((W.preprocessInput C).suffixChainBwd m).submatrix eS.symm eL =
        W.suffixChainBwd m := by
      rw [heL, heS]
      ext i c
      simp only [Matrix.submatrix_apply, suffixChainBwd_def, ← transpose_weightChainFwd,
        Matrix.transpose_apply]
      exact congr_fun (congr_fun (weightChainFwd_preprocessInput_succ W C
        (Nat.lt_succ_self (L' + 1)) (Nat.succ_lt_succ m.2) (Fin.le_last m.succ)) c) i
    have hrw : ((W.preprocessInput C).suffixChainBwd m).submatrix id eL =
        (W.suffixChainBwd m).submatrix eS id := by
      rw [← hsubS]; ext i c
      change (W.preprocessInput C).suffixChainBwd m i (eL c) =
        (W.preprocessInput C).suffixChainBwd m (eS.symm (eS i)) (eL c)
      rw [Equiv.symm_apply_apply]
    rw [hrw, mul_submatrix_equiv 1 (W.suffixChainBwd m) (Equiv.refl _) eS id, Matrix.one_mul]
    rfl
  let l0 : Fin (L' + 1) := ⟨0, Nat.zero_lt_succ L'⟩
  have h0 : l0.castSucc = 0 := Fin.ext (Fin.val_zero _).symm
  let eM0 := finCongr (congrArg M h0)
  let eR0 := finCongr (show preprocessWidths (L' + 1) M r l0.castSucc = r from rfl)
  have hC0 : W.prefixChain l0 * C = C.submatrix eM0 id := by
    have h1eq : W.prefixChain l0 =
        (1 : Matrix (Fin (M 0)) (Fin (M 0)) ℝ).submatrix eM0 (Equiv.refl _) :=
      W.prefixChain_eq_submatrix_one h0
    have hCid : C = C.submatrix (Equiv.refl _) id := rfl
    rw [h1eq, hCid, mul_submatrix_equiv 1 C eM0 (Equiv.refl _) id, Matrix.one_mul]; rfl
  have hP0 : ((W.preprocessInput C).prefixChain l0).submatrix id eZ =
      (1 : Matrix (Fin r) (Fin r) ℝ).submatrix eR0 id := by
    rw [(W.preprocessInput C).prefixChain_eq_submatrix_one h0]
    ext j d; simp only [Matrix.submatrix_apply, id_eq, Matrix.one_apply, Fin.ext_iff]
    rfl
  rcases l with ⟨_ | k, hl⟩
  · have hl0 : (⟨0, hl⟩ : Fin (L' + 1)) = l0 := rfl
    rw [hl0, hB l0, outerFactorBlock_def, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    dsimp only [preprocessBlockLeftFactor]
    rw [← Matrix.mul_kronecker_mul, hs l0, hP0]
    have hCsub : C.submatrix eM0 eR0 = (C.submatrix eM0 id).submatrix id eR0 := by ext i d; rfl
    rw [hCsub, mul_submatrix_equiv _ 1 id eR0 id, Matrix.mul_one, Matrix.submatrix_id_id, hC0]
  · let lk : Fin (L' + 1) := ⟨k + 1, hl⟩
    have hlt : l0 < lk := Fin.lt_def.mpr (Nat.zero_lt_succ k)
    let eC := finCongr (show preprocessWidths (L' + 1) M r lk.castSucc = M lk.castSucc from rfl)
    have hPk : (1 : Matrix (Fin (M lk.castSucc)) (Fin (M lk.castSucc)) ℝ).submatrix
          (Equiv.refl _) eC *
        ((W.preprocessInput C).prefixChain lk).submatrix id eZ = W.prefixChain lk * C := by
      have hsub1 : ((W.preprocessInput C).prefixChain lk).submatrix id eZ =
          (((W.preprocessInput C).prefixChain lk).submatrix eC.symm eZ).submatrix eC id := by
        ext j d; simp [Matrix.submatrix_apply]
      rw [hsub1, mul_submatrix_equiv 1 _ (Equiv.refl _) eC id, Matrix.one_mul,
        show (((W.preprocessInput C).prefixChain lk).submatrix eC.symm eZ).submatrix
          (Equiv.refl _) id = ((W.preprocessInput C).prefixChain lk).submatrix eC.symm eZ from rfl,
        (W.preprocessInput C).prefixChain_eq_mul_of_lt hlt, Matrix.mul_assoc,
        ← mul_submatrix_equiv _ _ eC.symm (preprocessSuccEquiv (Nat.succ_lt_succ l0.2)) eZ,
        ← mul_submatrix_equiv _ _ (preprocessSuccEquiv (Nat.succ_lt_succ l0.2)) eR0.symm eZ]
      have heC : eC.symm = preprocessSuccEquiv (Nat.lt_succ_of_lt hl) := by
        ext x; exact rfl
      have hmid : ((W.preprocessInput C).weightChainFwd lk.castSucc l0.succ hlt).submatrix
          eC.symm (preprocessSuccEquiv (Nat.succ_lt_succ l0.2)) =
          W.weightChainFwd lk.castSucc l0.succ hlt := by
        rw [heC]
        exact weightChainFwd_preprocessInput_succ W C (Nat.lt_succ_of_lt hl)
          (Nat.succ_lt_succ l0.2) hlt
      have hw0 : ((W.preprocessInput C).weights l0).submatrix
          (preprocessSuccEquiv (Nat.succ_lt_succ l0.2)) eR0.symm =
          W.weights l0 * C.submatrix eM0 id := by ext i d; rfl
      have hp0' : ((W.preprocessInput C).prefixChain l0).submatrix eR0.symm eZ = 1 := by
        have h' : ((W.preprocessInput C).prefixChain l0).submatrix eR0.symm eZ =
            (((W.preprocessInput C).prefixChain l0).submatrix id eZ).submatrix eR0.symm id := rfl
        rw [h', hP0]; ext i d; simp [Matrix.submatrix_apply, Matrix.one_apply]
      rw [hmid, hw0, hp0', Matrix.mul_one, ← hC0, W.prefixChain_eq_mul_of_lt hlt,
        Matrix.mul_assoc, Matrix.mul_assoc]
    change W.outerFactorBlock lk * _ =
      preprocessBlockLeftFactor C lk * preprocessReindexedBlock W C lk
    rw [hB lk, outerFactorBlock_def, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    dsimp only [preprocessBlockLeftFactor]
    rw [← Matrix.mul_kronecker_mul, hs lk, hPk]

private lemma outerHessian_mul_mul_transpose_eq (W : DeepLinearNet L M)
    {r : ℕ} (C : Matrix (Fin (M 0)) (Fin r) ℝ) (Sr : Matrix (Fin r) (Fin r) ℝ) :
    W.outerHessian (C * Sr * Cᵀ) =
      (W.outerFactorMatrix *
        ((1 : Matrix (Fin (M (Fin.last L))) (Fin (M (Fin.last L))) ℝ) ⊗ₖ C)) *
      ((1 : Matrix (Fin (M (Fin.last L))) (Fin (M (Fin.last L))) ℝ) ⊗ₖ Sr) *
      (W.outerFactorMatrix *
        ((1 : Matrix (Fin (M (Fin.last L))) (Fin (M (Fin.last L))) ℝ) ⊗ₖ C))ᵀ := by
  let I_K := (1 : Matrix (Fin (M (Fin.last L))) (Fin (M (Fin.last L))) ℝ)
  have h1C : I_K ⊗ₖ (C * Sr * Cᵀ) =
      (I_K ⊗ₖ C) * (I_K ⊗ₖ Sr) * (I_K ⊗ₖ C)ᵀ := by
    rw [Matrix.transpose_kronecker, Matrix.transpose_one, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one]
  rw [outerHessian_eq_outerFactorMatrix_mul, h1C, Matrix.transpose_mul]
  simp only [I_K, Matrix.mul_assoc]

private lemma rank_le_of_ker_mulVecLin_le {K_f m₁ m₂ c : Type*} [Field K_f] [Fintype c]
    {M₁ : Matrix m₁ c K_f} {M₂ : Matrix m₂ c K_f}
    (hker : LinearMap.ker M₂.mulVecLin ≤ LinearMap.ker M₁.mulVecLin) : M₁.rank ≤ M₂.rank := by
  have h1 := M₁.mulVecLin.finrank_range_add_finrank_ker
  have h2 := M₂.mulVecLin.finrank_range_add_finrank_ker
  have hmono := Submodule.finrank_mono hker
  rw [← Matrix.rank] at h1 h2; omega

/-- For $1 \le L$,
$\mathrm{rank}(H_o(C \Sigma_r C^\top)) \le \mathrm{rank}(A_o(W_{\mathrm{pre}}))$. -/
theorem rank_outerHessian_mul_mul_transpose_le_preprocess (W : DeepLinearNet L M) (hL : 1 ≤ L)
    {r : ℕ} (C : Matrix (Fin (M 0)) (Fin r) ℝ) (Sr : Matrix (Fin r) (Fin r) ℝ) :
    (W.outerHessian (C * Sr * Cᵀ)).rank ≤ ((W.preprocessInput C).outerFactorMatrix).rank := by
  rcases L with _ | L'; · omega
  have hrkB : (blockRows (preprocessReindexedBlock W C)).rank =
      ((W.preprocessInput C).outerFactorMatrix).rank := by
    rw [show blockRows (preprocessReindexedBlock W C) =
        ((W.preprocessInput C).outerFactorMatrix).submatrix (Equiv.refl _) preprocessColEquiv
        by ext ⟨l, ij⟩ cd; rfl, Matrix.rank_submatrix]
  rw [outerHessian_mul_mul_transpose_eq W C Sr, ← hrkB]
  refine ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_left _ _)).trans
    (rank_le_of_ker_mulVecLin_le fun x hx ↦ ?_)
  rw [LinearMap.mem_ker, mulVecLin_apply] at hx ⊢
  ext ⟨l, ij⟩
  have hxl : preprocessReindexedBlock W C l *ᵥ x = 0 :=
    funext fun pq ↦ by
      have hpq := congr_fun hx ⟨l, pq⟩
      simpa only [Matrix.mulVec, dotProduct, blockRows_apply, Pi.zero_apply] using hpq
  have hmul : (W.outerFactorMatrix *
      ((1 : Matrix (Fin (M (Fin.last (L' + 1)))) (Fin (M (Fin.last (L' + 1)))) ℝ) ⊗ₖ C)) *ᵥ x =
      blockRows (fun m ↦ W.outerFactorBlock m *
        ((1 : Matrix (Fin (M (Fin.last (L' + 1)))) (Fin (M (Fin.last (L' + 1)))) ℝ) ⊗ₖ C)) *ᵥ x :=
    congrArg (· *ᵥ x) (by ext ⟨m, pq⟩ cd; rfl)
  rw [congr_fun hmul ⟨l, ij⟩, show (blockRows (fun m ↦ W.outerFactorBlock m * _) *ᵥ x) ⟨l, ij⟩ =
      ((W.outerFactorBlock l * _) *ᵥ x) ij from rfl,
    outerFactorBlock_mul_one_kronecker W C l, ← Matrix.mulVec_mulVec, hxl, Matrix.mulVec_zero]
  rfl

/-- **Input-covariance preprocessing rank identity**: for $1 \le L$, `C.rank = r`, and
$\Sigma_r \succ 0$,
$\mathrm{rank}(H_o(C \Sigma_r C^\top)) = \mathrm{rank}(A_o(W_{\mathrm{pre}}))$. -/
theorem rank_outerHessian_mul_posDef_mul_transpose (W : DeepLinearNet L M) (hL : 1 ≤ L)
    {r : ℕ} {C : Matrix (Fin (M 0)) (Fin r) ℝ} (hC : C.rank = r)
    {Sr : Matrix (Fin r) (Fin r) ℝ} (hSr : Sr.PosDef) :
    (W.outerHessian (C * Sr * Cᵀ)).rank = ((W.preprocessInput C).outerFactorMatrix).rank := by
  rcases L with _ | L'; · omega
  have hrkB : (blockRows (preprocessReindexedBlock W C)).rank =
      ((W.preprocessInput C).outerFactorMatrix).rank := by
    rw [show blockRows (preprocessReindexedBlock W C) =
        ((W.preprocessInput C).outerFactorMatrix).submatrix (Equiv.refl _) preprocessColEquiv
        by ext ⟨l, ij⟩ cd; rfl, Matrix.rank_submatrix]
  have hPos : ((1 : Matrix (Fin (M (Fin.last (L' + 1)))) (Fin (M (Fin.last (L' + 1)))) ℝ) ⊗ₖ
      Sr).PosDef := PosDef.one_kronecker _ hSr
  rw [outerHessian_mul_mul_transpose_eq W C Sr, rank_mul_posDef_mul_transpose _ hPos, ← hrkB,
    show W.outerFactorMatrix * ((1 : Matrix _ _ ℝ) ⊗ₖ C) =
      blockRows (fun l ↦ W.outerFactorBlock l * ((1 : Matrix _ _ ℝ) ⊗ₖ C))
      by ext ⟨l, ij⟩ cd; rfl]
  refine rank_blockRows_congr_left_mul (L := preprocessBlockLeftFactor C)
    (outerFactorBlock_mul_one_kronecker W C) fun l ↦ ?_
  rcases l with ⟨_ | k, hl⟩
  · dsimp only [preprocessBlockLeftFactor]
    rw [Matrix.rank_kronecker, Matrix.rank_submatrix, Matrix.rank_one, Matrix.rank_submatrix, hC,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
    rfl
  · dsimp only [preprocessBlockLeftFactor]
    rw [Matrix.rank_kronecker, Matrix.rank_submatrix, Matrix.rank_one, Matrix.rank_submatrix,
      Matrix.rank_one, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_fin]
    rfl

/-! ### 3. Outer-product Hessian rank bounds, exact formulas, and sharpness -/

private lemma nat_kronecker_rank_le_target {d K q c a : ℕ}
    (hc : c ≤ q) (ha : a ≤ q) (hqd : q ≤ d) (hqK : q ≤ K) :
    K * c + d * a - c * a ≤ q * (d + K - q) := by
  have hca : c * a ≤ K * c + d * a := le_add_of_le_right (Nat.mul_le_mul_right a (hc.trans hqd))
  zify [hca, show q ≤ d + K by omega]; nlinarith

private lemma nat_min_kronecker_identity (r m K : ℕ) :
    r * min K m + K * min m r - min K m * min m r =
      min r (min m K) * (r + K - min r (min m K)) := by
  rcases le_total m r with hmr | hrm
  · rcases le_total m K with hmK | hKm
    · rw [min_eq_right hmK, min_eq_left hmr, min_eq_left hmK, min_eq_right hmr]
      zify [show m * m ≤ r * m + K * m from le_add_of_le_left (Nat.mul_le_mul_right m hmr),
        show m ≤ r + K by omega]; ring
    · rw [min_eq_left hKm, min_eq_left hmr, min_eq_right hKm, min_eq_right (hKm.trans hmr)]
      zify [Nat.le_add_left (K * m) (r * K), show K ≤ r + K by omega]; ring
  · rcases le_total r K with hrK | hKr
    · rw [min_eq_right hrm, min_eq_left (le_min hrm hrK), mul_comm (min K m) r,
        Nat.add_sub_cancel_left]
      zify [show r ≤ r + K by omega]; ring
    · have hKm : K ≤ m := hKr.trans hrm
      rw [min_eq_left hKm, min_eq_right hKm, min_eq_right hKr]
      zify [Nat.le_add_left (K * min m r) (r * K), show K ≤ r + K by omega]; ring

private lemma rank_outerFactorMatrix_le_split (W : DeepLinearNet L M) (m : Fin (L + 1)) :
    (W.outerFactorMatrix).rank ≤ M (Fin.last L) * (W.weightChainFwd m 0 (Fin.zero_le m)).rank +
      M 0 * (W.weightChainBwd m (Fin.last L) (Fin.le_last m)).rank -
      (W.weightChainFwd m 0 (Fin.zero_le m)).rank *
        (W.weightChainBwd m (Fin.last L) (Fin.le_last m)).rank := by
  let C := W.weightChainFwd m 0 (Fin.zero_le m)
  let D := W.weightChainBwd m (Fin.last L) (Fin.le_last m)
  let Z := Matrix.fromRows ((1 : Matrix (Fin (M (Fin.last L))) (Fin (M (Fin.last L))) ℝ) ⊗ₖ C)
    (D ⊗ₖ (1 : Matrix (Fin (M 0)) (Fin (M 0)) ℝ))
  refine (rank_le_of_ker_mulVecLin_le (M₂ := Z) fun x hx ↦ ?_).trans_eq
    (by simpa [Z] using rank_fromRows_one_kronecker_kronecker_one C D)
  rw [LinearMap.mem_ker, mulVecLin_apply, Matrix.fromRows_mulVec] at hx
  have hx1 : ((1 : Matrix (Fin (M (Fin.last L))) (Fin (M (Fin.last L))) ℝ) ⊗ₖ C) *ᵥ x = 0 :=
    funext fun ij ↦ congr_fun hx (Sum.inl ij)
  have hx2 : (D ⊗ₖ (1 : Matrix (Fin (M 0)) (Fin (M 0)) ℝ)) *ᵥ x = 0 :=
    funext fun ij ↦ congr_fun hx (Sum.inr ij)
  rw [LinearMap.mem_ker, mulVecLin_apply, outerFactorMatrix_def, ← mulVecLin_apply,
    ← LinearMap.mem_ker, ker_blockRows_mulVecLin, Submodule.mem_iInf]
  intro l; rw [LinearMap.mem_ker, mulVecLin_apply, outerFactorBlock_def]
  rcases le_or_gt l.succ m with hlm | hml
  · rw [show W.suffixChainBwd l ⊗ₖ W.prefixChain l =
        (W.weightChainBwd l.succ m hlm ⊗ₖ W.prefixChain l) *
          (D ⊗ₖ (1 : Matrix (Fin (M 0)) (Fin (M 0)) ℝ)) by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, suffixChainBwd_def,
        ← W.weightChainBwd_mul hlm (Fin.le_last m)],
      ← Matrix.mulVec_mulVec, hx2, Matrix.mulVec_zero]
  · have hml' : m ≤ l.castSucc := Nat.le_of_lt_succ hml
    rw [show W.suffixChainBwd l ⊗ₖ W.prefixChain l =
        (W.suffixChainBwd l ⊗ₖ W.weightChainFwd l.castSucc m hml') *
          ((1 : Matrix (Fin (M (Fin.last L))) (Fin (M (Fin.last L))) ℝ) ⊗ₖ C) by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, prefixChain_def,
        ← W.weightChainFwd_mul (Fin.zero_le m) hml'],
      ← Matrix.mulVec_mulVec, hx1, Matrix.mulVec_zero]

/-- **Unconditional upper bound on $\mathrm{rank}(A_o)$**:
$\mathrm{rank}(A_o) \le q (M_0 + M_L - q)$. -/
theorem rank_outerFactorMatrix_le (W : DeepLinearNet L M) :
    (W.outerFactorMatrix).rank ≤ minLayerDim L M * (M 0 + M (Fin.last L) - minLayerDim L M) := by
  obtain ⟨m, hm⟩ := exists_eq_minLayerDim L M
  exact (W.rank_outerFactorMatrix_le_split m).trans (nat_kronecker_rank_le_target
    (hm ▸ (W.weightChainFwd m 0 _).rank_le_card_height.trans (by simp))
    (hm ▸ (W.weightChainBwd m (Fin.last L) _).rank_le_card_height.trans (by simp))
    (minLayerDim_le 0) (minLayerDim_le (Fin.last L)))

/-- First outer-product Hessian rank upper bound:
$\mathrm{rank}(H_o(\Sigma_{xx})) \le \min(\mathrm{rank}(A_o), M_L \mathrm{rank}(\Sigma_{xx}))$. -/
theorem rank_outerHessian_le_min (W : DeepLinearNet L M)
    (Sxx : Matrix (Fin (M 0)) (Fin (M 0)) ℝ) :
    (W.outerHessian Sxx).rank ≤ min (W.outerFactorMatrix).rank (M (Fin.last L) * Sxx.rank) := by
  rw [W.outerHessian_eq_outerFactorMatrix_mul Sxx]
  refine le_min ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_left _ _))
    (((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)).trans_eq ?_)
  rw [Matrix.rank_kronecker, Matrix.rank_one, Fintype.card_fin]

/-- **Unconditional upper bound on $\mathrm{rank}(H_o)$**:
$\mathrm{rank}(H_o(\Sigma_{xx})) \le q (M_0 + M_L - q)$. -/
theorem rank_outerHessian_le (W : DeepLinearNet L M) (Sxx : Matrix (Fin (M 0)) (Fin (M 0)) ℝ) :
    (W.outerHessian Sxx).rank ≤ minLayerDim L M * (M 0 + M (Fin.last L) - minLayerDim L M) :=
  (W.rank_outerHessian_le_min Sxx).trans ((min_le_left _ _).trans W.rank_outerFactorMatrix_le)

/-- **Unconditional rank-$r$ covariance upper bound on $\mathrm{rank}(H_o)$** ($1 \le L$). -/
theorem rank_outerHessian_preprocess_le (W : DeepLinearNet L M) (hL : 1 ≤ L)
    {r : ℕ} (C : Matrix (Fin (M 0)) (Fin r) ℝ) (Sr : Matrix (Fin r) (Fin r) ℝ) :
    (W.outerHessian (C * Sr * Cᵀ)).rank ≤ minLayerDim L (preprocessWidths L M r) *
      (r + M (Fin.last L) - minLayerDim L (preprocessWidths L M r)) := by
  rcases L with _ | L'; · omega
  exact (W.rank_outerHessian_mul_mul_transpose_le_preprocess hL C Sr).trans
    ((W.preprocessInput C).rank_outerFactorMatrix_le.trans_eq (by simp))

private lemma chain_endpoint_rank_le_outerFactorMatrix (W : DeepLinearNet L M) (hL : 2 ≤ L) :
    M 0 * (W.weightChainBwd (⟨0, by omega⟩ : Fin L).succ (Fin.last L) (Fin.le_last _)).rank +
      M (Fin.last L) * (W.prefixChain ⟨L - 1, by omega⟩).rank -
      (W.weightChainBwd (⟨0, by omega⟩ : Fin L).succ (Fin.last L) (Fin.le_last _)).rank *
        (W.prefixChain ⟨L - 1, by omega⟩).rank ≤ (W.outerFactorMatrix).rank := by
  let firstIdx : Fin L := ⟨0, by omega⟩; let lastIdx : Fin L := ⟨L - 1, by omega⟩
  have hker : LinearMap.ker W.outerFactorMatrix.mulVecLin ≤ LinearMap.ker
      (Matrix.fromRows (W.outerFactorBlock lastIdx) (W.outerFactorBlock firstIdx)).mulVecLin := by
    intro x hx; rw [LinearMap.mem_ker, mulVecLin_apply, outerFactorMatrix_def] at hx
    rw [LinearMap.mem_ker, mulVecLin_apply, Matrix.fromRows_mulVec]
    ext (ij | ij); exacts [congr_fun hx ⟨lastIdx, ij⟩, congr_fun hx ⟨firstIdx, ij⟩]
  have hlast_eq : lastIdx.succ = Fin.last L := Fin.ext (by dsimp [lastIdx]; omega)
  have hfirst_eq : firstIdx.castSucc = 0 := Fin.ext (by simp [firstIdx])
  let eL := Equiv.prodCongr (finCongr (congrArg M hlast_eq)) (Equiv.refl (Fin (M lastIdx.castSucc)))
  let e0 := Equiv.prodCongr (Equiv.refl (Fin (M firstIdx.succ))) (finCongr (congrArg M hfirst_eq))
  have hbL : (W.outerFactorBlock lastIdx).submatrix eL.symm (Equiv.refl _) =
      (1 : Matrix (Fin (M (Fin.last L))) (Fin (M (Fin.last L))) ℝ) ⊗ₖ W.prefixChain lastIdx := by
    ext ⟨i, j⟩ ⟨c, d⟩
    simpa [outerFactorBlock_def, suffixChainBwd_def, eL] using
      congr_arg (· * W.prefixChain lastIdx j d)
        (W.weightChainBwd_eq_self (Fin.le_last _) hlast_eq i c)
  have hb0 : (W.outerFactorBlock firstIdx).submatrix e0.symm (Equiv.refl _) =
      W.weightChainBwd firstIdx.succ (Fin.last L) (Fin.le_last _) ⊗ₖ
        (1 : Matrix (Fin (M 0)) (Fin (M 0)) ℝ) := by
    ext ⟨i, j⟩ ⟨c, d⟩
    simpa [outerFactorBlock_def, suffixChainBwd_def, prefixChain_def, e0] using
      congr_arg (W.weightChainBwd firstIdx.succ (Fin.last L) (Fin.le_last _) i c * ·)
        (W.weightChainFwd_eq_self (Fin.zero_le _) hfirst_eq j d)
  have hrk : (Matrix.fromRows ((W.outerFactorBlock lastIdx).submatrix eL.symm (Equiv.refl _))
        ((W.outerFactorBlock firstIdx).submatrix e0.symm (Equiv.refl _))).rank =
      (Matrix.fromRows (W.outerFactorBlock lastIdx) (W.outerFactorBlock firstIdx)).rank := by
    rw [show Matrix.fromRows ((W.outerFactorBlock lastIdx).submatrix eL.symm (Equiv.refl _))
          ((W.outerFactorBlock firstIdx).submatrix e0.symm (Equiv.refl _)) =
        (Matrix.fromRows (W.outerFactorBlock lastIdx) (W.outerFactorBlock firstIdx)).submatrix
          (Equiv.sumCongr eL.symm e0.symm) (Equiv.refl _) by ext (_ | _) _ <;> rfl,
      Matrix.rank_submatrix]
  have hle := hrk.trans_le (rank_le_of_ker_mulVecLin_le hker)
  rw [hbL, hb0, rank_fromRows_one_kronecker_kronecker_one, Fintype.card_fin, Fintype.card_fin]
    at hle
  simpa only [add_comm (M (Fin.last L) * _), mul_comm (W.prefixChain lastIdx).rank] using hle

/-- **Exact 2-layer outer-factor rank formula** (unconditional):
$\mathrm{rank}(A_o) = M_0 \mathrm{rank}(W^2) + M_2 \mathrm{rank}(W^1) -
\mathrm{rank}(W^2) \mathrm{rank}(W^1)$. -/
theorem rank_outerFactorMatrix_two {M : Fin 3 → ℕ} (W : DeepLinearNet 2 M) :
    (W.outerFactorMatrix).rank = M 0 * (W.weights 1).rank + M 2 * (W.weights 0).rank -
      (W.weights 1).rank * (W.weights 0).rank := by
  have hs : W.weightChainBwd (⟨0, by omega⟩ : Fin 2).succ (Fin.last 2) (Fin.le_last _) =
      (W.weights 1)ᵀ := W.weightChainBwd_single 1
  have hp : W.weightChainFwd (⟨0, by omega⟩ : Fin 2).succ 0 (Fin.zero_le _) = W.weights 0 :=
    W.weightChainFwd_single 0
  refine le_antisymm ?_ ?_
  · have hle := W.rank_outerFactorMatrix_le_split (⟨0, by omega⟩ : Fin 2).succ
    rw [hp, hs, Matrix.rank_transpose, add_comm (M (Fin.last 2) * _),
      mul_comm (W.weights 0).rank] at hle
    exact hle
  · have hge := W.chain_endpoint_rank_le_outerFactorMatrix le_rfl
    rw [hs, show W.prefixChain ⟨2 - 1, by omega⟩ = W.weights 0 from hp, Matrix.rank_transpose]
      at hge
    exact hge

/-- **Exact 2-layer outer-factor rank under single-layer maximal rank alone**. -/
theorem HasMaximalLayerRank.rank_outerFactorMatrix_two {M : Fin 3 → ℕ} {W : DeepLinearNet 2 M}
    (hW : W.HasMaximalLayerRank) :
    (W.outerFactorMatrix).rank = minLayerDim 2 M * (M 0 + M 2 - minLayerDim 2 M) := by
  have hq : minLayerDim 2 M = min (M 0) (min (M 1) (M 2)) := by
    refine le_antisymm (le_min (minLayerDim_le 0) (le_min (minLayerDim_le 1) (minLayerDim_le 2)))
      (le_minLayerDim_iff.mpr fun i ↦ ?_)
    fin_cases i
    exacts [min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)]
  rw [W.rank_outerFactorMatrix_two, hW 0, hW 1, hq]
  exact nat_min_kronecker_identity (M 0) (M 1) (M 2)

/-- **Exact 2-layer outer-product Hessian rank under single-layer maximal rank alone**. -/
theorem HasMaximalLayerRank.rank_outerHessian_two {M : Fin 3 → ℕ} {W : DeepLinearNet 2 M}
    (hW : W.HasMaximalLayerRank) {Sxx : Matrix (Fin (M 0)) (Fin (M 0)) ℝ} (hS : Sxx.PosDef) :
    (W.outerHessian Sxx).rank = minLayerDim 2 M * (M 0 + M 2 - minLayerDim 2 M) := by
  rw [W.rank_outerHessian_eq_rank_outerFactorMatrix hS, hW.rank_outerFactorMatrix_two]

private lemma endpoint_chain_formula_eq_target {W : DeepLinearNet L M} (hL : 2 ≤ L)
    (hW : W.HasMaximalChainRank) :
    M 0 * (W.weightChainBwd (⟨0, by omega⟩ : Fin L).succ (Fin.last L) (Fin.le_last _)).rank +
      M (Fin.last L) * (W.prefixChain ⟨L - 1, by omega⟩).rank -
      (W.weightChainBwd (⟨0, by omega⟩ : Fin L).succ (Fin.last L) (Fin.le_last _)).rank *
        (W.prefixChain ⟨L - 1, by omega⟩).rank =
      minLayerDim L M * (M 0 + M (Fin.last L) - minLayerDim L M) := by
  let firstSucc : Fin (L + 1) := (⟨0, by omega⟩ : Fin L).succ
  let lastCast : Fin (L + 1) := (⟨L - 1, by omega⟩ : Fin L).castSucc
  have hmid_le : firstSucc ≤ lastCast := by rw [Fin.le_def]; dsimp [firstSucc, lastCast]; omega
  let mHid := chainMinWidth M firstSucc lastCast hmid_le
  have htri (k : Fin (L + 1)) : k = 0 ∨ k = Fin.last L ∨ (firstSucc ≤ k ∧ k ≤ lastCast) := by
    by_cases h0 : k = 0; · exact Or.inl h0
    by_cases hL' : k = Fin.last L; · exact Or.inr (Or.inl hL')
    refine Or.inr (Or.inr ⟨?_, ?_⟩) <;> rw [Fin.le_def] <;> dsimp [firstSucc, lastCast]
    · have : k.1 ≠ 0 := fun h ↦ h0 (Fin.ext h); omega
    · have : k.1 ≠ L := fun h ↦ hL' (Fin.ext h); omega
  have ha : chainMinWidth M firstSucc (Fin.last L) (Fin.le_last _) = min (M (Fin.last L)) mHid := by
    refine le_antisymm (le_min (chainMinWidth_le_of_mem M (Fin.le_last _) le_rfl)
      (Finset.le_inf' _ _ fun k hk ↦ chainMinWidth_le_of_mem M (Finset.mem_Icc.mp hk).1
        (Fin.le_last k))) (Finset.le_inf' _ _ fun k hk ↦ ?_)
    have hk₁ := (Finset.mem_Icc.mp hk).1
    rcases htri k with rfl | rfl | ⟨_, hk₂⟩
    · exfalso; rw [Fin.le_def] at hk₁; dsimp [firstSucc] at hk₁; simp at hk₁
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (chainMinWidth_le_of_mem M hk₁ hk₂)
  have hb : chainMinWidth M 0 lastCast (Fin.zero_le _) = min mHid (M 0) := by
    refine le_antisymm (le_min (Finset.le_inf' _ _ fun k hk ↦
      chainMinWidth_le_of_mem M (Fin.zero_le k) (Finset.mem_Icc.mp hk).2)
      (chainMinWidth_le_of_mem M le_rfl (Fin.zero_le _))) (Finset.le_inf' _ _ fun k hk ↦ ?_)
    have hk₂ := (Finset.mem_Icc.mp hk).2
    rcases htri k with rfl | rfl | ⟨hk₁, _⟩
    · exact min_le_right _ _
    · exfalso; rw [Fin.le_def] at hk₂; dsimp [lastCast] at hk₂; omega
    · exact (min_le_left _ _).trans (chainMinWidth_le_of_mem M hk₁ hk₂)
  have hq : minLayerDim L M = min (M 0) (min mHid (M (Fin.last L))) := by
    refine le_antisymm (le_min (minLayerDim_le 0) (le_min
      (minLayerDim_le_chainMinWidth M firstSucc lastCast hmid_le) (minLayerDim_le (Fin.last L))))
      (le_minLayerDim_iff.mpr fun k ↦ ?_)
    rcases htri k with rfl | rfl | ⟨h1, h2⟩
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_right _ _)
    · exact ((min_le_right _ _).trans (min_le_left _ _)).trans (chainMinWidth_le_of_mem M h1 h2)
  rw [← Matrix.rank_transpose, W.transpose_weightChainBwd,
    hW (Fin.last L) firstSucc (Fin.le_last _), prefixChain_def, hW lastCast 0 (Fin.zero_le _),
    ha, hb, hq]
  exact nat_min_kronecker_identity (M 0) mHid (M (Fin.last L))

/-- **Two-chain expansion of $\mathrm{rank}(A_o)$ for $2 \le L$** under `W.HasMaximalChainRank`. -/
theorem HasMaximalChainRank.rank_outerFactorMatrix_eq_chain {W : DeepLinearNet L M}
    (hL : 2 ≤ L) (hW : W.HasMaximalChainRank) :
    (W.outerFactorMatrix).rank =
      M 0 * (W.weightChainBwd (⟨0, by omega⟩ : Fin L).succ (Fin.last L) (Fin.le_last _)).rank +
        M (Fin.last L) * (W.prefixChain ⟨L - 1, by omega⟩).rank -
        (W.weightChainBwd (⟨0, by omega⟩ : Fin L).succ (Fin.last L) (Fin.le_last _)).rank *
          (W.prefixChain ⟨L - 1, by omega⟩).rank :=
  le_antisymm (W.rank_outerFactorMatrix_le.trans_eq (endpoint_chain_formula_eq_target hL hW).symm)
    (W.chain_endpoint_rank_le_outerFactorMatrix hL)

/-- **Exact general $L$-layer outer-factor rank formula** ($1 \le L$):
$\mathrm{rank}(A_o) = q (M_0 + M_L - q)$. -/
theorem HasMaximalChainRank.rank_outerFactorMatrix {W : DeepLinearNet L M} (hL : 1 ≤ L)
    (hW : W.HasMaximalChainRank) :
    (W.outerFactorMatrix).rank = minLayerDim L M * (M 0 + M (Fin.last L) - minLayerDim L M) := by
  rcases eq_or_lt_of_le hL with hL1 | hL2
  · obtain rfl : L = 1 := hL1.symm
    have hrk : (W.outerFactorMatrix).rank = (W.outerFactorBlock 0).rank :=
      rank_eq_of_ker_mulVecLin_eq (by
        ext x; simp only [LinearMap.mem_ker, mulVecLin_apply, outerFactorMatrix_def]
        exact ⟨fun h ↦ funext fun ij ↦ congr_fun h ⟨0, ij⟩,
          fun h ↦ funext fun ⟨l, ij⟩ ↦ by fin_cases l; exact congr_fun h ij⟩)
    have hb0 : W.outerFactorBlock 0 =
        (1 : Matrix (Fin (M (0 : Fin 1).succ)) (Fin (M (0 : Fin 1).succ)) ℝ) ⊗ₖ
          (1 : Matrix (Fin (M 0)) (Fin (M 0)) ℝ) := by
      ext ⟨i, j⟩ ⟨c, d⟩; simp [outerFactorBlock_def, suffixChainBwd_def, prefixChain_def]
    have hq : minLayerDim 1 M = min (M 0) (M 1) := by
      refine le_antisymm (le_min (minLayerDim_le 0) (minLayerDim_le 1))
        (le_minLayerDim_iff.mpr fun i ↦ ?_)
      fin_cases i; exacts [min_le_left _ _, min_le_right _ _]
    rw [hrk, hb0, Matrix.rank_kronecker, Matrix.rank_one, Matrix.rank_one, Fintype.card_fin,
      Fintype.card_fin, show (0 : Fin 1).succ = 1 from rfl, show Fin.last 1 = 1 from rfl, hq]
    rcases le_total (M 0) (M 1) with h01 | h10
    · rw [min_eq_left h01]; zify [show M 0 ≤ M 0 + M 1 by omega]; ring
    · rw [min_eq_right h10]; zify [show M 1 ≤ M 0 + M 1 by omega]; ring
  · exact (hW.rank_outerFactorMatrix_eq_chain hL2).trans (endpoint_chain_formula_eq_target hL2 hW)

/-- **Exact general $L$-layer outer-product Hessian rank formula** ($1 \le L$). -/
theorem HasMaximalChainRank.rank_outerHessian {W : DeepLinearNet L M} (hL : 1 ≤ L)
    (hW : W.HasMaximalChainRank) {Sxx : Matrix (Fin (M 0)) (Fin (M 0)) ℝ} (hS : Sxx.PosDef) :
    (W.outerHessian Sxx).rank = minLayerDim L M * (M 0 + M (Fin.last L) - minLayerDim L M) := by
  rw [W.rank_outerHessian_eq_rank_outerFactorMatrix hS, hW.rank_outerFactorMatrix hL]

/-- **Exact rank-$r$ covariance outer-product Hessian rank formula** ($1 \le L$). -/
theorem rank_outerHessian_preprocess_eq (W : DeepLinearNet L M) (hL : 1 ≤ L)
    {r : ℕ} {C : Matrix (Fin (M 0)) (Fin r) ℝ} (hC : C.rank = r)
    {Sr : Matrix (Fin r) (Fin r) ℝ} (hSr : Sr.PosDef)
    (hW : (W.preprocessInput C).HasMaximalChainRank) :
    (W.outerHessian (C * Sr * Cᵀ)).rank = minLayerDim L (preprocessWidths L M r) *
      (r + M (Fin.last L) - minLayerDim L (preprocessWidths L M r)) := by
  rcases L with _ | L'; · omega
  rw [W.rank_outerHessian_mul_posDef_mul_transpose hL hC hSr, hW.rank_outerFactorMatrix hL]; simp

end DeepLinearNet

private lemma matrix_rank_pos_of_ne_zero {m n : Type*} [Fintype n] {A : Matrix m n ℝ}
    {i : m} {j : n} (hij : A i j ≠ 0) : 0 < A.rank := by
  classical
  exact Module.finrank_pos_iff_exists_ne_zero.mpr
    ⟨⟨A *ᵥ Pi.single j 1, ⟨Pi.single j 1, rfl⟩⟩, fun h ↦
      hij (by simpa [Matrix.mulVec_single] using congr_fun (congrArg Subtype.val h) i)⟩

/-- **Sharpness of contiguous chain maximal rank for $L = 3$**: on $L = 3, M = (2, 1, 3, 1)$ with
$\Sigma_{xx} = I_2 \succ 0$, some `W` satisfies `W.HasMaximalLayerRank`, $W^3 W^2 = 0$, and
$\mathrm{rank}(H_o(I_2)) = 1 \ne 2 = q (r + K - q)$. -/
theorem exists_counterexample_outerRank_maximalLayerRank_only :
    ∃ W : DeepLinearNet 3 ![2, 1, 3, 1],
      W.HasMaximalLayerRank ∧ (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef ∧
      W.weightChainFwd 3 1 (by decide) = 0 ∧
      (W.outerHessian (1 : Matrix (Fin 2) (Fin 2) ℝ)).rank = 1 ∧
      minLayerDim 3 ![2, 1, 3, 1] * (2 + 1 - minLayerDim 3 ![2, 1, 3, 1]) = 2 ∧
      (W.outerHessian (1 : Matrix (Fin 2) (Fin 2) ℝ)).rank ≠
        minLayerDim 3 ![2, 1, 3, 1] * (2 + 1 - minLayerDim 3 ![2, 1, 3, 1]) := by
  let W : DeepLinearNet 3 ![2, 1, 3, 1] :=
    { weights
        | ⟨0, _⟩ => Matrix.of fun _ j ↦ if j.1 = 0 then 1 else 0
        | ⟨1, _⟩ => Matrix.of fun i _ ↦ if i.1 = 0 then 1 else 0
        | ⟨2, _⟩ => Matrix.of fun _ j ↦ if j.1 = 1 then 1 else 0 }
  have hzero : W.weightChainFwd 3 1 (by decide) = 0 := by
    change W.weightChainFwd (2 : Fin 3).succ 1 (by decide) = 0
    have h1 : W.weightChainFwd (2 : Fin 3).castSucc 1 (by decide) =
        Matrix.of (fun i _ ↦ if i.1 = 0 then (1 : ℝ) else 0) := W.weightChainFwd_single 1
    rw [W.weightChainFwd_succ_left 2 (by decide), h1]
    ext i j
    change (∑ k : Fin 3, (if k.1 = 1 then (1 : ℝ) else 0) * (if k.1 = 0 then 1 else 0)) = 0
    simp
  have hLayer : W.HasMaximalLayerRank := fun l ↦ by
    fin_cases l
    · change (W.weights 0 : Matrix (Fin 1) (Fin 2) ℝ).rank = 1
      exact le_antisymm ((W.weights 0 : Matrix (Fin 1) (Fin 2) ℝ).rank_le_card_height.trans le_rfl)
        (matrix_rank_pos_of_ne_zero (i := ⟨0, by decide⟩) (j := ⟨0, by decide⟩)
          (by change (1 : ℝ) ≠ 0; norm_num))
    · change (W.weights 1 : Matrix (Fin 3) (Fin 1) ℝ).rank = 1
      exact le_antisymm ((W.weights 1 : Matrix (Fin 3) (Fin 1) ℝ).rank_le_card_width.trans le_rfl)
        (matrix_rank_pos_of_ne_zero (i := ⟨0, by decide⟩) (j := ⟨0, by decide⟩)
          (by change (1 : ℝ) ≠ 0; norm_num))
    · change (W.weights 2 : Matrix (Fin 1) (Fin 3) ℝ).rank = 1
      exact le_antisymm ((W.weights 2 : Matrix (Fin 1) (Fin 3) ℝ).rank_le_card_height.trans le_rfl)
        (matrix_rank_pos_of_ne_zero (i := ⟨0, by decide⟩) (j := ⟨1, by decide⟩)
          (by change (1 : ℝ) ≠ 0; norm_num))
  have hrkA : (W.outerFactorMatrix).rank = 1 := by
    have hzeroL : W.weightChainFwd (Fin.last 3) 1 (Fin.le_last 1) = 0 := hzero
    have hbwd0 : W.weightChainBwd 1 (Fin.last 3) (Fin.le_last 1) = 0 := by
      rw [← W.transpose_weightChainFwd (Fin.last 3) 1 (Fin.le_last 1), hzeroL,
        Matrix.transpose_zero]
    have hle := W.rank_outerFactorMatrix_le_split 1
    have hfwd : (W.weightChainFwd 1 0 (Fin.zero_le 1)).rank ≤ 1 :=
      (W.weightChainFwd 1 0 _).rank_le_card_height.trans (by decide)
    rw [hbwd0, Matrix.rank_zero] at hle
    change (W.outerFactorMatrix).rank ≤
      1 * (W.weightChainFwd 1 0 (Fin.zero_le 1)).rank + 2 * 0 -
        (W.weightChainFwd 1 0 (Fin.zero_le 1)).rank * 0 at hle
    have hpos : 0 < (W.outerFactorMatrix).rank :=
      matrix_rank_pos_of_ne_zero
        (i := ⟨(1 : Fin 3), (⟨1, by decide⟩, ⟨0, by decide⟩)⟩)
        (j := (⟨0, by decide⟩, ⟨0, by decide⟩)) (by
          rw [DeepLinearNet.outerFactorMatrix_apply, DeepLinearNet.outerFactorBlock_def,
            Matrix.kroneckerMap_apply, ← DeepLinearNet.transpose_suffixChain,
            Matrix.transpose_apply,
            show W.suffixChain 1 = W.weights 2 from W.weightChainFwd_single 2,
            show W.prefixChain 1 = W.weights 0 from W.weightChainFwd_single 0]
          change ((if (1 : ℕ) = 1 then (1 : ℝ) else 0) * (if (0 : ℕ) = 0 then (1 : ℝ) else 0)) ≠ 0
          norm_num)
    omega
  have hrkH : (W.outerHessian (1 : Matrix (Fin 2) (Fin 2) ℝ)).rank = 1 :=
    (W.rank_outerHessian_eq_rank_outerFactorMatrix
      (Matrix.PosDef.one : (1 : Matrix (Fin (![2, 1, 3, 1] 0)) _ ℝ).PosDef)).trans hrkA
  have hq : minLayerDim 3 ![2, 1, 3, 1] = 1 :=
    le_antisymm (minLayerDim_le 1) (le_minLayerDim_iff.mpr fun i ↦ by fin_cases i <;> simp)
  exact ⟨W, hLayer, Matrix.PosDef.one, hzero, hrkH, by simp [hq], by simp [hrkH, hq]⟩

/-! ### 4. Affine deep linear networks and the effect of bias -/

/-- Affine deep linear network with weight matrices `lin` and layer bias vectors `bias`. -/
@[ext]
structure AffineDeepLinearNet (L : ℕ) (M : Fin (L + 1) → ℕ) where
  /-- Underlying linear weight matrices $W^1, \dots, W^L$. -/
  lin : DeepLinearNet L M
  /-- Layer bias vectors $b^1, \dots, b^L$. -/
  bias : ∀ l : Fin L, Fin (M l.succ) → ℝ

/-- Combined parameter index type `ParamIdx L M ⊕ (Σ l : Fin L, Fin (M l.succ))`. -/
abbrev AffineParamIdx (L : ℕ) (M : Fin (L + 1) → ℕ) : Type :=
  ParamIdx L M ⊕ (Σ l : Fin L, Fin (M l.succ))

/-- Total scalar parameter count $\sum_{l=1}^L (M_{l-1} + 1) M_l$ with bias enabled. -/
def totalAffineParams (L : ℕ) (M : Fin (L + 1) → ℕ) : ℕ :=
  ∑ l : Fin L, (M l.castSucc + 1) * M l.succ

/-- Definitional expansion of `totalAffineParams`. -/
theorem totalAffineParams_def (L : ℕ) (M : Fin (L + 1) → ℕ) :
    totalAffineParams L M = ∑ l : Fin L, (M l.castSucc + 1) * M l.succ := rfl

/-- `totalAffineParams L M` equals `totalParams L M` plus $\sum_{l=1}^L M_l$. -/
theorem totalAffineParams_eq_totalParams_add (L : ℕ) (M : Fin (L + 1) → ℕ) :
    totalAffineParams L M = totalParams L M + ∑ l : Fin L, M l.succ := by
  rw [totalAffineParams_def, totalParams_def, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ ↦ by ring

/-- The cardinality of `AffineParamIdx L M` equals `totalAffineParams L M`. -/
theorem card_affineParamIdx (L : ℕ) (M : Fin (L + 1) → ℕ) :
    Fintype.card (AffineParamIdx L M) = totalAffineParams L M := by
  rw [Fintype.card_sum, card_paramIdx, totalAffineParams_eq_totalParams_add]; simp

namespace AffineDeepLinearNet

variable {L : ℕ} {M : Fin (L + 1) → ℕ}

/-- Partial affine forward activation $F^{j:1}(x)$ up to layer `j : Fin (L + 1)`. -/
def forwardAffine (A : AffineDeepLinearNet L M) (j : Fin (L + 1)) (x : Fin (M 0) → ℝ) :
    Fin (M j) → ℝ := Fin.induction x (fun l prev ↦ A.lin.weights l *ᵥ prev + A.bias l) j

@[simp, grind =] theorem forwardAffine_zero (A : AffineDeepLinearNet L M) (x : Fin (M 0) → ℝ) :
    A.forwardAffine 0 x = x := Fin.induction_zero _ _

@[simp, grind =] theorem forwardAffine_succ (A : AffineDeepLinearNet L M) (l : Fin L)
    (x : Fin (M 0) → ℝ) :
    A.forwardAffine l.succ x = A.lin.weights l *ᵥ A.forwardAffine l.castSucc x + A.bias l :=
  Fin.induction_succ _ _ l

/-- End-to-end affine network evaluation $F(x) = F^{L:1}(x)$. -/
def eval (A : AffineDeepLinearNet L M) (x : Fin (M 0) → ℝ) : Fin (M (Fin.last L)) → ℝ :=
  A.forwardAffine (Fin.last L) x

/-- Definitional expansion of `AffineDeepLinearNet.eval`. -/
theorem eval_def (A : AffineDeepLinearNet L M) (x : Fin (M 0) → ℝ) :
    A.eval x = A.forwardAffine (Fin.last L) x := rfl

/-- **Affine decomposition into linear chain plus zero-input offset**:
$F^{j:1}(x) = W^{j:1} x + F^{j:1}(0)$. -/
theorem forwardAffine_eq_weightChainFwd_add_zero (A : AffineDeepLinearNet L M) (j : Fin (L + 1))
    (x : Fin (M 0) → ℝ) :
    A.forwardAffine j x = A.lin.weightChainFwd j 0 (Fin.zero_le j) *ᵥ x + A.forwardAffine j 0 := by
  induction j using Fin.induction with
  | zero => simp [DeepLinearNet.weightChainFwd_self]
  | succ l ih =>
    rw [forwardAffine_succ, forwardAffine_succ, ih, Matrix.mulVec_add, Matrix.mulVec_mulVec,
      ← A.lin.weightChainFwd_succ_left l (Fin.zero_le _), add_assoc]

/-- End-to-end decomposition $F(x) = W^{L:1} x + F(0)$. -/
theorem eval_eq_eval_add_eval_zero (A : AffineDeepLinearNet L M) (x : Fin (M 0) → ℝ) :
    A.eval x = A.lin.eval x + A.eval 0 := A.forwardAffine_eq_weightChainFwd_add_zero (Fin.last L) x

/-- Flattened parameter vector of `A : AffineDeepLinearNet L M`. -/
def toParamVec (A : AffineDeepLinearNet L M) : AffineParamIdx L M → ℝ
  | Sum.inl ⟨l, ij⟩ => vecRow (A.lin.weights l) ij
  | Sum.inr ⟨l, i⟩ => A.bias l i

/-- Reconstruction of an `AffineDeepLinearNet L M` from `θ : AffineParamIdx L M → ℝ`. -/
def ofParamVec (θ : AffineParamIdx L M → ℝ) : AffineDeepLinearNet L M where
  lin := { weights := fun l ↦ Matrix.of fun i j ↦ θ (Sum.inl ⟨l, (i, j)⟩) }
  bias l i := θ (Sum.inr ⟨l, i⟩)

@[simp, grind =] theorem ofParamVec_toParamVec (A : AffineDeepLinearNet L M) :
    ofParamVec A.toParamVec = A := by ext l i j <;> rfl

/-- Sample Jacobian $\nabla F(x) \in \mathbb{R}^{M_L \times p_{\mathrm{aff}}}$ with respect to all
weight and bias parameters. -/
def fullAffineJacobian (A : AffineDeepLinearNet L M) (x : Fin (M 0) → ℝ) :
    Matrix (Fin (M (Fin.last L))) (AffineParamIdx L M) ℝ :=
  Matrix.of fun c p ↦ match p with
    | Sum.inl ⟨l, (i, j)⟩ => A.lin.suffixChain l c i * A.forwardAffine l.castSucc x j
    | Sum.inr ⟨l, i⟩ => A.lin.suffixChain l c i

@[simp, grind =] theorem fullAffineJacobian_inl (A : AffineDeepLinearNet L M) (x : Fin (M 0) → ℝ)
    (c : Fin (M (Fin.last L))) (l : Fin L) (ij : Fin (M l.succ) × Fin (M l.castSucc)) :
    A.fullAffineJacobian x c (Sum.inl ⟨l, ij⟩) =
      A.lin.suffixChain l c ij.1 * A.forwardAffine l.castSucc x ij.2 := rfl

@[simp, grind =] theorem fullAffineJacobian_inr (A : AffineDeepLinearNet L M) (x : Fin (M 0) → ℝ)
    (c : Fin (M (Fin.last L))) (l : Fin L) (i : Fin (M l.succ)) :
    A.fullAffineJacobian x c (Sum.inr ⟨l, i⟩) = A.lin.suffixChain l c i := rfl

private def partialAffineJacobian (A : AffineDeepLinearNet L M) (j : Fin (L + 1))
    (x : Fin (M 0) → ℝ) : Matrix (Fin (M j)) (AffineParamIdx L M) ℝ :=
  Matrix.of fun r p ↦ match p with
    | Sum.inl ⟨k, (ik, jk)⟩ =>
        if h : k.succ ≤ j then
          A.lin.weightChainFwd j k.succ h r ik * A.forwardAffine k.castSucc x jk
        else 0
    | Sum.inr ⟨k, ik⟩ => if h : k.succ ≤ j then A.lin.weightChainFwd j k.succ h r ik else 0

private lemma partialAffineJacobian_succ_mulVec (A : AffineDeepLinearNet L M) (l : Fin L)
    (x : Fin (M 0) → ℝ) (dθ : AffineParamIdx L M → ℝ) :
    A.partialAffineJacobian l.succ x *ᵥ dθ =
      A.lin.weights l *ᵥ (A.partialAffineJacobian l.castSucc x *ᵥ dθ) +
        (ofParamVec dθ).lin.weights l *ᵥ A.forwardAffine l.castSucc x + (ofParamVec dθ).bias l := by
  have hsum (j : Fin (L + 1)) : A.partialAffineJacobian j x *ᵥ dθ =
      ∑ k : Fin L, if h : k.succ ≤ j then A.lin.weightChainFwd j k.succ h *ᵥ
        ((ofParamVec dθ).lin.weights k *ᵥ A.forwardAffine k.castSucc x + (ofParamVec dθ).bias k)
      else 0 := by
    ext r; rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_sigma,
      Fintype.sum_sigma, ← Finset.sum_add_distrib, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : k.succ ≤ j
    · simp only [hk, ↓reduceDIte, partialAffineJacobian, Matrix.of_apply, Fintype.sum_prod_type,
        Pi.add_apply, Matrix.mulVec, dotProduct, ofParamVec]
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun ik _ ↦ Finset.sum_congr rfl fun jk _ ↦ by ring
    · simp [hk, partialAffineJacobian]
  rw [hsum l.succ, hsum l.castSucc, Matrix.mulVec_sum,
    ← Finset.sum_erase_add (s := Finset.univ) (a := l) _ (Finset.mem_univ l),
    ← Finset.sum_erase_add (s := Finset.univ) (a := l) _ (Finset.mem_univ l)]
  have hnot : ¬l.succ ≤ l.castSucc := not_le_of_gt l.castSucc_lt_succ
  simp only [le_rfl, ↓reduceDIte, DeepLinearNet.weightChainFwd_self, Matrix.one_mulVec, hnot,
    Matrix.mulVec_zero, add_zero, add_assoc]
  congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
  rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hk) with hkl | hlk
  · have h1 : k.succ ≤ l.castSucc := hkl
    have h2 : k.succ ≤ l.succ := Fin.succ_le_succ_iff.mpr hkl.le
    simp only [h1, h2, ↓reduceDIte, Matrix.mulVec_mulVec, A.lin.weightChainFwd_succ_left l h1]
  · have h1 : ¬k.succ ≤ l.castSucc :=
      not_le_of_gt (l.castSucc_lt_succ.trans (Fin.succ_lt_succ_iff.mpr hlk))
    have h2 : ¬k.succ ≤ l.succ := not_le_of_gt (Fin.succ_lt_succ_iff.mpr hlk)
    simp only [h1, h2, ↓reduceDIte, Matrix.mulVec_zero]

/-- **Fréchet derivative verification of `fullAffineJacobian`** across weight and bias params. -/
theorem hasFDerivAt_eval_ofParamVec (A : AffineDeepLinearNet L M) (x : Fin (M 0) → ℝ) :
    HasFDerivAt (fun θ : AffineParamIdx L M → ℝ ↦ (ofParamVec θ).eval x)
      ((A.fullAffineJacobian x).mulVecLin).toContinuousLinearMap A.toParamVec := by
  have hstep (j : Fin (L + 1)) :
      HasFDerivAt (fun θ : AffineParamIdx L M → ℝ ↦ (ofParamVec θ).forwardAffine j x)
        ((A.partialAffineJacobian j x).mulVecLin).toContinuousLinearMap A.toParamVec := by
    induction j using Fin.induction with
    | zero =>
      have h0 : A.partialAffineJacobian 0 x = 0 := by
        ext r (⟨k, ik, jk⟩ | ⟨k, ik⟩) <;> simp [partialAffineJacobian]
      simp only [forwardAffine_zero, h0]
      convert hasFDerivAt_const x A.toParamVec using 2; ext dθ r; simp
    | succ l ih =>
      let projP (p : AffineParamIdx L M) : (AffineParamIdx L M → ℝ) →L[ℝ] ℝ :=
        ContinuousLinearMap.proj (R := ℝ) p
      let projPrev (s : Fin (M l.castSucc)) : (Fin (M l.castSucc) → ℝ) →L[ℝ] ℝ :=
        ContinuousLinearMap.proj (R := ℝ) s
      let Dprev := ((A.partialAffineJacobian l.castSucc x).mulVecLin).toContinuousLinearMap
      have hpi : HasFDerivAt
          (fun θ : AffineParamIdx L M → ℝ ↦ fun i : Fin (M l.succ) ↦
            (∑ s : Fin (M l.castSucc),
              θ (Sum.inl ⟨l, (i, s)⟩) * (ofParamVec θ).forwardAffine l.castSucc x s) +
            θ (Sum.inr ⟨l, i⟩))
          (ContinuousLinearMap.pi fun i : Fin (M l.succ) ↦
            (∑ s : Fin (M l.castSucc), (A.lin.weights l i s • (projPrev s).comp Dprev +
              A.forwardAffine l.castSucc x s • projP (Sum.inl ⟨l, (i, s)⟩))) +
            projP (Sum.inr ⟨l, i⟩)) A.toParamVec := by
        refine hasFDerivAt_pi.mpr fun i ↦ (HasFDerivAt.fun_sum fun s _ ↦ ?_).add
          (projP (Sum.inr ⟨l, i⟩)).hasFDerivAt
        refine ((projP (Sum.inl ⟨l, (i, s)⟩)).hasFDerivAt.mul
          ((projPrev s).hasFDerivAt.comp A.toParamVec ih)).congr_fderiv ?_
        ext dθ; simp [projP, projPrev, Dprev, ofParamVec_toParamVec, toParamVec]
      have hfn : (fun θ : AffineParamIdx L M → ℝ ↦ (ofParamVec θ).forwardAffine l.succ x) =
          fun θ i ↦ (∑ s, θ (Sum.inl ⟨l, (i, s)⟩) *
            (ofParamVec θ).forwardAffine l.castSucc x s) + θ (Sum.inr ⟨l, i⟩) := by
        ext θ i; simp [forwardAffine_succ, ofParamVec, Matrix.mulVec, dotProduct]
      rw [hfn]; refine hpi.congr_fderiv ?_
      ext dθ i
      have hrec := congr_fun (A.partialAffineJacobian_succ_mulVec l x dθ) i
      rw [LinearMap.coe_toContinuousLinearMap', mulVecLin_apply, hrec]
      simp only [projP, projPrev, Dprev, ContinuousLinearMap.pi_apply, add_apply, sum_apply,
        smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
        LinearMap.coe_toContinuousLinearMap', mulVecLin_apply, Matrix.mulVec, dotProduct,
        ofParamVec, smul_eq_mul, Finset.sum_add_distrib]
      congr 1; congr 1
      exact Finset.sum_congr rfl fun s _ ↦ mul_comm _ _
  rw [← show A.partialAffineJacobian (Fin.last L) x = A.fullAffineJacobian x by
    ext c (⟨l, i, j⟩ | ⟨l, i⟩) <;>
      simp [partialAffineJacobian, Fin.le_last, DeepLinearNet.suffixChain_def]]
  exact hstep (Fin.last L)

/-- Bias outer-product factor matrix $B_o = (\nabla F(0))^\top \in
\mathbb{R}^{p_{\mathrm{aff}} \times M_L}$. -/
def biasOuterFactor (A : AffineDeepLinearNet L M) :
    Matrix (AffineParamIdx L M) (Fin (M (Fin.last L))) ℝ := (A.fullAffineJacobian 0)ᵀ

@[simp, grind =] theorem biasOuterFactor_inl (A : AffineDeepLinearNet L M) (l : Fin L)
    (ij : Fin (M l.succ) × Fin (M l.castSucc)) (c : Fin (M (Fin.last L))) :
    A.biasOuterFactor (Sum.inl ⟨l, ij⟩) c =
      A.lin.suffixChainBwd l ij.1 c * A.forwardAffine l.castSucc 0 ij.2 := by
  simp [biasOuterFactor, ← DeepLinearNet.transpose_suffixChain]

@[simp, grind =] theorem biasOuterFactor_inr (A : AffineDeepLinearNet L M) (l : Fin L)
    (i : Fin (M l.succ)) (c : Fin (M (Fin.last L))) :
    A.biasOuterFactor (Sum.inr ⟨l, i⟩) c = A.lin.suffixChainBwd l i c := by
  simp [biasOuterFactor, ← DeepLinearNet.transpose_suffixChain]

private lemma fullJacobian_apply_eq (W : DeepLinearNet L M) (x : Fin (M 0) → ℝ)
    (c : Fin (M (Fin.last L))) (l : Fin L) (ij : Fin (M l.succ) × Fin (M l.castSucc)) :
    W.fullJacobian x c ⟨l, ij⟩ = W.layerJacobian l x c ij := rfl

/-- Sample affine Jacobian decomposes as $[\nabla_\theta F_{\mathrm{lin}}(x)\ \ 0] + B_o^\top$. -/
theorem fullAffineJacobian_eq_fromCols_add_biasOuterFactor (A : AffineDeepLinearNet L M)
    (x : Fin (M 0) → ℝ) :
    A.fullAffineJacobian x = Matrix.fromCols (A.lin.fullJacobian x) 0 + (A.biasOuterFactor)ᵀ := by
  ext c (⟨l, i, j⟩ | ⟨l, i⟩)
  · simp [fullJacobian_apply_eq, A.forwardAffine_eq_weightChainFwd_add_zero l.castSucc x,
      DeepLinearNet.prefixChain_def, mul_add, biasOuterFactor]
  · simp [biasOuterFactor]

/-- For $1 \le L$, the bias outer-product factor $B_o$ has full column rank $M_L$. -/
theorem rank_biasOuterFactor (A : AffineDeepLinearNet L M) (hL : 1 ≤ L) :
    (A.biasOuterFactor).rank = M (Fin.last L) := by
  rcases L with _ | L'; · omega
  refine le_antisymm (A.biasOuterFactor.rank_le_card_width.trans (by simp)) ?_
  let K_ty := Fin (M (Fin.last (L' + 1)))
  let rowEmb : K_ty ↪ AffineParamIdx (L' + 1) M :=
    ⟨fun i ↦ Sum.inr ⟨Fin.last L', i⟩, fun i₁ i₂ h ↦ by injection h with h'; injection h'⟩
  have hsub : A.biasOuterFactor.submatrix rowEmb (Function.Embedding.refl K_ty) = 1 := by
    ext i c; change A.lin.suffixChainBwd (Fin.last L') i c = (1 : Matrix K_ty K_ty ℝ) i c
    rw [show A.lin.suffixChainBwd (Fin.last L') = (1 : Matrix K_ty K_ty ℝ) from
      A.lin.weightChainBwd_self (Fin.last (L' + 1))]
  have hle := Matrix.rank_submatrix_le A.biasOuterFactor rowEmb (Function.Embedding.refl K_ty)
  rwa [hsub, Matrix.rank_one, Fintype.card_fin] at hle

/-- Expected outer-product Hessian $H_o \in \mathbb{R}^{p_{\mathrm{aff}} \times p_{\mathrm{aff}}}$
with input mean $\mu_x = \mathbb{E}[x]$ and second moment $\Sigma_{xx} = \mathbb{E}[x x^\top]$. -/
def affineOuterHessian (A : AffineDeepLinearNet L M) (μx : Fin (M 0) → ℝ)
    (Sxx : Matrix (Fin (M 0)) (Fin (M 0)) ℝ) :
    Matrix (AffineParamIdx L M) (AffineParamIdx L M) ℝ :=
  Matrix.fromBlocks (A.lin.outerHessian Sxx) 0 0 0 +
    (Matrix.fromCols (A.lin.fullJacobian μx) 0)ᵀ * (A.biasOuterFactor)ᵀ +
    A.biasOuterFactor * Matrix.fromCols (A.lin.fullJacobian μx) 0 +
    A.biasOuterFactor * (A.biasOuterFactor)ᵀ

/-- Definitional expansion of `AffineDeepLinearNet.affineOuterHessian`. -/
theorem affineOuterHessian_def (A : AffineDeepLinearNet L M) (μx : Fin (M 0) → ℝ)
    (Sxx : Matrix (Fin (M 0)) (Fin (M 0)) ℝ) :
    A.affineOuterHessian μx Sxx =
      Matrix.fromBlocks (A.lin.outerHessian Sxx) 0 0 0 +
        (Matrix.fromCols (A.lin.fullJacobian μx) 0)ᵀ * (A.biasOuterFactor)ᵀ +
        A.biasOuterFactor * Matrix.fromCols (A.lin.fullJacobian μx) 0 +
        A.biasOuterFactor * (A.biasOuterFactor)ᵀ := rfl

/-- **Sample Gauss–Newton outer-product identity with bias**:
$(\nabla F(x))^\top \nabla F(x) = H_o^{\mathrm{aff}}(x, x x^\top)$. -/
theorem transpose_fullAffineJacobian_mul_self (A : AffineDeepLinearNet L M) (x : Fin (M 0) → ℝ) :
    (A.fullAffineJacobian x)ᵀ * A.fullAffineJacobian x =
      A.affineOuterHessian x (Matrix.vecMulVec x x) := by
  let Z : Matrix (Fin (M (Fin.last L))) (Σ l : Fin L, Fin (M l.succ)) ℝ := 0
  have hJ0 : (Matrix.fromCols (A.lin.fullJacobian x) Z)ᵀ *
        Matrix.fromCols (A.lin.fullJacobian x) Z =
      Matrix.fromBlocks (A.lin.outerHessian (Matrix.vecMulVec x x))
        (0 : Matrix (ParamIdx L M) (Σ l : Fin L, Fin (M l.succ)) ℝ)
        (0 : Matrix (Σ l : Fin L, Fin (M l.succ)) (ParamIdx L M) ℝ)
        (0 : Matrix (Σ l : Fin L, Fin (M l.succ)) (Σ l : Fin L, Fin (M l.succ)) ℝ) := by
    ext (p | p) (q | q)
    · simpa [Z, Matrix.mul_apply] using
        congr_fun (congr_fun (A.lin.transpose_fullJacobian_mul_fullJacobian x) p) q
    all_goals simp [Z, Matrix.mul_apply]
  rw [A.fullAffineJacobian_eq_fromCols_add_biasOuterFactor x]
  change (Matrix.fromCols (A.lin.fullJacobian x) Z + (A.biasOuterFactor)ᵀ)ᵀ *
      (Matrix.fromCols (A.lin.fullJacobian x) Z + (A.biasOuterFactor)ᵀ) = _
  rw [Matrix.transpose_add, Matrix.transpose_transpose, Matrix.add_mul, Matrix.mul_add,
    Matrix.mul_add, hJ0, affineOuterHessian]; abel

/-- **Zero-mean affine outer-product Hessian decomposition**:
$H_o^{\mathrm{aff}}(0, \Sigma_{xx}) = \mathrm{diag}(H_o^{\mathrm{lin}}(\Sigma_{xx}), 0) +
B_o B_o^\top$. -/
theorem affineOuterHessian_zero_mean (A : AffineDeepLinearNet L M)
    (Sxx : Matrix (Fin (M 0)) (Fin (M 0)) ℝ) :
    A.affineOuterHessian 0 Sxx =
      Matrix.fromBlocks (A.lin.outerHessian Sxx) 0 0 0 +
        A.biasOuterFactor * (A.biasOuterFactor)ᵀ := by
  have hJ0 : A.lin.fullJacobian 0 = 0 := by ext c ⟨l, ij⟩; simp [fullJacobian_apply_eq]
  have hcols0 : Matrix.fromCols (A.lin.fullJacobian 0)
      (0 : Matrix _ (Σ l : Fin L, Fin (M l.succ)) ℝ) = 0 := by ext c (p | p) <;> simp [hJ0]
  simp [affineOuterHessian, hcols0]

private lemma rank_fromBlocks_zero {m n p q : Type*} [Fintype n] [Fintype q] (B : Matrix m n ℝ) :
    (Matrix.fromBlocks B (0 : Matrix m q ℝ) (0 : Matrix p n ℝ) (0 : Matrix p q ℝ)).rank =
      B.rank := by
  refine LinearEquiv.finrank_eq
    { toFun := fun y ↦ ⟨y.1 ∘ Sum.inl, let ⟨x, hx⟩ := y.2; ⟨x ∘ Sum.inl, funext fun i ↦ by
        simpa [Matrix.fromBlocks_mulVec] using congr_fun hx (Sum.inl i)⟩⟩
      invFun := fun u ↦ ⟨Sum.elim u.1 0, let ⟨x, hx⟩ := u.2; ⟨Sum.elim x 0, by
        ext (i | j) <;> simp [Matrix.fromBlocks_mulVec, ← hx]⟩⟩
      map_add' := fun _ _ ↦ by ext i; rfl
      map_smul' := fun _ _ ↦ by ext i; rfl
      left_inv := fun ⟨_, x, hx⟩ ↦ by
        ext (i | j); · rfl
        simpa [Matrix.fromBlocks_mulVec] using congr_fun hx (Sum.inr j)
      right_inv := fun _ ↦ by ext i; rfl }

/-- Under zero-mean inputs ($\mu_x = 0$) and $1 \le L$,
$\mathrm{rank}(H_o^{\mathrm{aff}}(0, \Sigma_{xx})) \le
\mathrm{rank}(H_o^{\mathrm{lin}}(\Sigma_{xx})) + M_L$. -/
theorem rank_affineOuterHessian_zero_le_add (A : AffineDeepLinearNet L M) (hL : 1 ≤ L)
    (Sxx : Matrix (Fin (M 0)) (Fin (M 0)) ℝ) :
    (A.affineOuterHessian 0 Sxx).rank ≤ (A.lin.outerHessian Sxx).rank + M (Fin.last L) := by
  rw [A.affineOuterHessian_zero_mean Sxx]; refine (Matrix.rank_add_le _ _).trans_eq ?_
  rw [rank_fromBlocks_zero, rank_mul_transpose_self, A.rank_biasOuterFactor hL]

/-- **Outer-product Hessian rank upper bound with bias** ($1 \le L$, $\mu_x = 0$):
$\mathrm{rank}(H_o^{\mathrm{aff}}(0, \Sigma_{xx})) \le q (M_0 + M_L - q) + M_L$. -/
theorem rank_affineOuterHessian_zero_le (A : AffineDeepLinearNet L M) (hL : 1 ≤ L)
    (Sxx : Matrix (Fin (M 0)) (Fin (M 0)) ℝ) :
    (A.affineOuterHessian 0 Sxx).rank ≤
      minLayerDim L M * (M 0 + M (Fin.last L) - minLayerDim L M) + M (Fin.last L) :=
  (A.rank_affineOuterHessian_zero_le_add hL Sxx).trans
    (Nat.add_le_add_right (A.lin.rank_outerHessian_le Sxx) _)

/-- **Rank-$r$ covariance outer-product Hessian bound with bias** ($1 \le L$, $\mu_x = 0$). -/
theorem rank_affineOuterHessian_zero_preprocess_le (A : AffineDeepLinearNet L M) (hL : 1 ≤ L)
    {r : ℕ} (C : Matrix (Fin (M 0)) (Fin r) ℝ) (Sr : Matrix (Fin r) (Fin r) ℝ) :
    (A.affineOuterHessian 0 (C * Sr * Cᵀ)).rank ≤
      minLayerDim L (preprocessWidths L M r) *
        (r + M (Fin.last L) - minLayerDim L (preprocessWidths L M r)) + M (Fin.last L) :=
  (A.rank_affineOuterHessian_zero_le_add hL _).trans
    (Nat.add_le_add_right (A.lin.rank_outerHessian_preprocess_le hL C Sr) _)

end AffineDeepLinearNet

/-- **Affine rank-deficiency identity**: for $1 \le L$, $q' \le M_0 + 1$, and $q' \le M_l$
($1 \le l \le L$), subtracting $\sum_{l=1}^L (M_{l-1} + 1 - q')(M_l - q')$ from
`totalAffineParams L M` yields $2 q' M + q'(M_0 + M_L) - L q'^2 + L q'$. -/
theorem totalAffineParams_sub_deficiency {L : ℕ} {M : Fin (L + 1) → ℕ} {q' : ℕ}
    (hL : 1 ≤ L) (hq0 : q' ≤ M 0 + 1) (hqi : ∀ l : Fin L, q' ≤ M l.succ) :
    totalAffineParams L M - ∑ l : Fin L, (M l.castSucc + 1 - q') * (M l.succ - q') =
      2 * q' * totalHiddenNeurons L M + q' * (M 0 + M (Fin.last L)) - L * q' ^ 2 + L * q' := by
  rcases L with _ | L'; · omega
  have hcast : ∀ l : Fin (L' + 1), q' ≤ M l.castSucc + 1 := fun ⟨k, hk⟩ ↦ by
    rcases k with _ | k
    · simpa [show (⟨0, hk⟩ : Fin (L' + 1)).castSucc = 0 from Fin.ext (Fin.val_zero _).symm]
        using hq0
    · exact (hqi ⟨k, by omega⟩).trans (Nat.le_succ _)
  have hdef_le : ∑ l : Fin (L' + 1), (M l.castSucc + 1 - q') * (M l.succ - q') ≤
      totalAffineParams (L' + 1) M :=
    Finset.sum_le_sum fun l _ ↦ Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
  have hhid_ge : L' * q' ≤ totalHiddenNeurons (L' + 1) M := by
    have hsum : ∑ _k : Fin L', q' ≤ ∑ k : Fin L', M ⟨k.1 + 1, by omega⟩ :=
      Finset.sum_le_sum fun k _ ↦ hqi ⟨k.1, by omega⟩
    simpa [totalHiddenNeurons_def] using hsum
  have hsq_le : (L' + 1) * q' ^ 2 ≤
      2 * q' * totalHiddenNeurons (L' + 1) M + q' * (M 0 + M (Fin.last (L' + 1))) := by
    rcases eq_or_lt_of_le (Nat.zero_le q') with rfl | hq_pos; · simp
    have hML : q' ≤ M (Fin.last (L' + 1)) := hqi (Fin.last L')
    have h1 := Nat.mul_le_mul_left (2 * q') hhid_ge
    have h2 : q' * (2 * q' - 1) ≤ q' * (M 0 + M (Fin.last (L' + 1))) :=
      Nat.mul_le_mul_left q' (by omega)
    have h3 : (L' + 1) * q' ^ 2 ≤ 2 * q' * (L' * q') + q' * (2 * q' - 1) := by
      zify [show 1 ≤ 2 * q' by omega]; nlinarith
    omega
  suffices hZ : ((totalAffineParams (L' + 1) M -
        ∑ l : Fin (L' + 1), (M l.castSucc + 1 - q') * (M l.succ - q') : ℕ) : ℤ) =
      ((2 * q' * totalHiddenNeurons (L' + 1) M + q' * (M 0 + M (Fin.last (L' + 1))) -
        (L' + 1) * q' ^ 2 + (L' + 1) * q' : ℕ) : ℤ) from Int.ofNat.inj hZ
  rw [Nat.cast_sub hdef_le, Nat.cast_add, Nat.cast_sub hsq_le, totalAffineParams_def]; push_cast
  have hterm : (∑ x : Fin (L' + 1), ((M x.castSucc : ℤ) + 1) * (M x.succ : ℤ)) -
      (∑ x : Fin (L' + 1), (((M x.castSucc + 1 - q' : ℕ) : ℤ) * ((M x.succ - q' : ℕ) : ℤ))) =
      ∑ x : Fin (L' + 1), ((q' : ℤ) * (M x.castSucc : ℤ) + (q' : ℤ) * (M x.succ : ℤ) -
        (q' : ℤ) ^ 2 + (q' : ℤ)) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Nat.cast_sub (hcast l), Nat.cast_sub (hqi l)]; push_cast; ring
  have hs1 : (∑ x : Fin (L' + 1), (M x.castSucc : ℤ)) =
      (M 0 : ℤ) + (totalHiddenNeurons (L' + 1) M : ℤ) := by
    rw [Fin.sum_univ_succ, totalHiddenNeurons_def]; push_cast; rfl
  have hs2 : (∑ x : Fin (L' + 1), (M x.succ : ℤ)) =
      (totalHiddenNeurons (L' + 1) M : ℤ) + (M (Fin.last (L' + 1)) : ℤ) := by
    rw [Fin.sum_univ_castSucc, totalHiddenNeurons_def]; push_cast; rfl
  rw [hterm]
  simp only [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hs1, hs2]
  push_cast; ring

/-- When $K = M_L \le M_l$ for all $1 \le l \le L$, $L K \le \sum_{l=1}^L M_l$. -/
theorem mul_output_le_sum_bias_dims {L : ℕ} {M : Fin (L + 1) → ℕ}
    (hK : ∀ l : Fin L, M (Fin.last L) ≤ M l.succ) :
    L * M (Fin.last L) ≤ ∑ l : Fin L, M l.succ := by
  simpa using Finset.sum_le_sum (s := Finset.univ) fun l _ ↦ hK l

/-- Cross-multiplication criterion $(R + \Delta R) / (P + B) \le R / P \iff \Delta R \cdot P \le
R \cdot B$ for `0 < P`. -/
theorem bias_effective_param_ratio_le_iff {R ΔR P B : ℕ} (hP : 0 < P) :
    (((R + ΔR : ℕ) : ℝ) / ((P + B : ℕ) : ℝ) ≤ (R : ℝ) / (P : ℝ)) ↔ ΔR * P ≤ R * B := by
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr hP)]
  norm_cast; constructor <;> intro h <;> linarith

/-- For any uniform-hidden-width architecture ($M_1 = \dots = M_{L-1} = m$) with $2 \le L$,
$0 < d$, and $K \le d \le m$, enabling bias gives $(R + L K) / (P + B) \le R / P$. -/
theorem bias_effective_param_ratio_le_of_uniform_hidden {L d m K : ℕ} (hL : 2 ≤ L) (hd : 0 < d)
    (hKd : K ≤ d) (hdm : d ≤ m) :
    let P := m * d + (L - 2) * m ^ 2 + K * m
    let B := (L - 1) * m + K
    let R := 2 * K * ((L - 1) * m) + K * (d + K) - L * K ^ 2
    0 < P ∧ (((R + L * K : ℕ) : ℝ) / ((P + B : ℕ) : ℝ) ≤ (R : ℝ) / (P : ℝ)) := by
  intro P B R
  have hm : 0 < m := lt_of_lt_of_le hd hdm
  have hmd : 0 < m * d := Nat.mul_pos hm hd
  have hP_pos : 0 < P := by dsimp [P]; omega
  refine ⟨hP_pos, (bias_effective_param_ratio_le_iff hP_pos).mpr ?_⟩
  have hR_ge : L * K * m ≤ R := by
    have hsub : L * K ^ 2 ≤ 2 * K * ((L - 1) * m) + K * (d + K) := by
      have hKsq : L * K ^ 2 = K * ((L - 1) * K + K) := by zify [show 1 ≤ L by omega]; ring
      have h1 : (L - 1) * K ≤ (L - 1) * m := Nat.mul_le_mul_left _ (hKd.trans hdm)
      nlinarith
    dsimp [R]; zify [hsub, show 1 ≤ L by omega]
    have hid : 2 * (K : ℤ) * (((L : ℤ) - 1) * m) + K * (d + K) - L * K ^ 2 - L * K * m =
        (K : ℤ) * (((L : ℤ) - 2) * ((m : ℤ) - K) + ((d : ℤ) - K)) := by ring
    have hnonneg : (0 : ℤ) ≤ (K : ℤ) * (((L : ℤ) - 2) * ((m : ℤ) - K) + ((d : ℤ) - K)) :=
      mul_nonneg (Nat.cast_nonneg _)
        (add_nonneg (mul_nonneg (by omega) (by omega)) (by omega))
    linarith
  have hB_ge : P ≤ m * B := by
    dsimp [P, B]; zify [show 1 ≤ L by omega, hL]
    have hid : (m : ℤ) * (((L : ℤ) - 1) * m + K) -
        ((m : ℤ) * d + ((L : ℤ) - 2) * m ^ 2 + K * m) = (m : ℤ) * ((m : ℤ) - d) := by ring
    have hnonneg : (0 : ℤ) ≤ (m : ℤ) * ((m : ℤ) - d) := mul_nonneg (Nat.cast_nonneg _) (by omega)
    linarith
  have hmul : m * (L * K * P) ≤ m * (R * B) := by have := Nat.mul_le_mul hR_ge hB_ge; linarith
  exact Nat.le_of_mul_le_mul_left hmul hm

/-- On $L = 2, M = (100, 10, 1)$ ($K = 1 \le M_i$), the effective-parameter ratio strictly
increases under bias: $(R + L K) / (P + B) = 121 / 1021 > 119 / 1010 = R / P$. -/
theorem exists_counterexample_bias_effective_param_ratio :
    let M : Fin 3 → ℕ := ![100, 10, 1]
    let K : ℕ := M (Fin.last 2)
    let R : ℕ := 2 * K * totalHiddenNeurons 2 M + K * (M 0 + K) - 2 * K ^ 2
    (∀ i : Fin 3, K ≤ M i) ∧
      ((R : ℝ) / (totalParams 2 M : ℝ) <
        ((R + 2 * K : ℕ) : ℝ) / (totalAffineParams 2 M : ℝ)) := by
  dsimp only
  refine ⟨fun i ↦ by fin_cases i <;> simp, ?_⟩
  have hH : totalHiddenNeurons 2 ![100, 10, 1] = 10 := by simp [totalHiddenNeurons_def]
  have hP : totalParams 2 ![100, 10, 1] = 1010 := by simp [totalParams_def, Fin.sum_univ_two]
  have hPa : totalAffineParams 2 ![100, 10, 1] = 1021 := by
    simp [totalAffineParams_def, Fin.sum_univ_two]
  have hM0 : (![100, 10, 1] : Fin 3 → ℕ) 0 = 100 := rfl
  have hML : (![100, 10, 1] : Fin 3 → ℕ) (Fin.last 2) = 1 := rfl
  rw [hH, hP, hPa, hM0, hML]
  norm_num

end Papers.arxiv_2106_16225
