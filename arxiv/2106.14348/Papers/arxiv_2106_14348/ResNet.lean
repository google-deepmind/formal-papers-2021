module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianguo Huang, Haoqin Wang, Tao Zhou, "An
   augmented Lagrangian deep learning method for variational problems with essential boundary
   conditions", arXiv:2106.14348, https://arxiv.org/abs/2106.14348, DOI:
   https://doi.org/10.4208/cicp.OA-2021-0176. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# Residual Neural Networks, ReLU-Squared Regularity, and ALDL Outer Iteration

Formalizes the residual neural network (ResNet) parameterization, activation regularity,
parameter-space dimension formulas, and outer primal-dual training iteration of Jianguo Huang,
Haoqin Wang, and Tao Zhou, *An Augmented Lagrangian Deep Learning Method for Variational Problems
with Essential Boundary Conditions* (`arXiv:2106.14348`, Sections 3 and 4), in Lean with standard
axioms:

1. **Residual neural network architecture** (`Section 3`): parameter space
   `Papers.arxiv_2106_14348.ResNetParams d N L` (a finite-dimensional real vector space),
   residual skip blocks `Papers.arxiv_2106_14348.resNetBlock`, hidden recursion
   `Papers.arxiv_2106_14348.resNetHidden`, scalar readout `Papers.arxiv_2106_14348.resNetEval`,
   identity-skip collapse at $\sigma = 0$, and $C^m$ smoothness transfer from
   $\sigma : \mathbb{R} \to \mathbb{R}$ to $\phi(\cdot; \boldsymbol{\theta}) : \mathbb{R}^d \to
   \mathbb{R}$.
2. **ReLU-squared activation $\sigma(t) = \max\{t, 0\}^2$** (`Section 4`): convexity, exact
   derivative $\sigma'(t) = 2 \max\{t, 0\}$, $2$-Lipschitzness of $\sigma'$, global $C^1$
   regularity, sharpness ($\sigma'$ non-differentiable and $\sigma$ not $C^2$ at $0$), and global
   $C^1(\mathbb{R}^d)$ regularity (with $C^2$ failure for $d, N, L \ge 1$) of ReLU-squared ResNets.
3. **Parameter counts and Section 4 discrepancy** (`Sections 3–4`): linear equivalence
   `Papers.arxiv_2106_14348.resNetParamsTupleEquiv` proving
   $\dim_{\mathbb{R}} \mathrm{ResNetParams}(d, N, L) = N d + N + L(N^2 + N)$, dimension
   $N + L(N^2 + N)$ of `Papers.arxiv_2106_14348.resNetFixedInputSubmodule` matching `15350`
   ($N = 50, L = 6$) and `5150` ($N = 50, L = 2$), and full-parameter counts `15450`/`15500` and
   `5250`/`5300` for $d = 2, 3$.
4. **Algorithm 2 (ALDL), SGDA comparison, and exponential learning-rate decay** (`Sections 3–4`):
   primal-dual state `Papers.arxiv_2106_14348.ALDLState`, alternating update
   `Papers.arxiv_2106_14348.aldlOuterStep` and rollout `Papers.arxiv_2106_14348.aldlRollout`
   with $\beta_k = \alpha^k \beta_0$, simultaneous SGDA minimax update
   `Papers.arxiv_2106_14348.sgdaStep` (Remark 3.1), and learning-rate schedule
   `Papers.arxiv_2106_14348.expDecayLR` reaching $\eta_0 / 100$ at step $50000$.

## Main declarations

- **ResNet architecture and smoothness transfer**: `Papers.arxiv_2106_14348.ResNetParams`,
  `Papers.arxiv_2106_14348.resNetParamsTupleEquiv`, `Papers.arxiv_2106_14348.ResNetParams.init`,
  `Papers.arxiv_2106_14348.resNetBlock`, `Papers.arxiv_2106_14348.resNetHidden`,
  `Papers.arxiv_2106_14348.resNetEval`, `Papers.arxiv_2106_14348.contDiff_resNetHidden`,
  `Papers.arxiv_2106_14348.contDiff_resNetEval`.
- **ReLU-squared calculus and sharpness**: `Papers.arxiv_2106_14348.reluSq`,
  `Papers.arxiv_2106_14348.convexOn_reluSq`, `Papers.arxiv_2106_14348.hasDerivAt_reluSq`,
  `Papers.arxiv_2106_14348.deriv_reluSq`,
  `Papers.arxiv_2106_14348.lipschitzWith_deriv_reluSq`,
  `Papers.arxiv_2106_14348.contDiff_one_reluSq`,
  `Papers.arxiv_2106_14348.not_differentiableAt_deriv_reluSq_zero`,
  `Papers.arxiv_2106_14348.not_contDiffAt_two_reluSq_zero`,
  `Papers.arxiv_2106_14348.contDiff_one_resNetEval_reluSq`,
  `Papers.arxiv_2106_14348.exists_not_contDiffAt_two_resNetEval_reluSq`.
- **Parameter counts**: `Papers.arxiv_2106_14348.resNetParamCount`,
  `Papers.arxiv_2106_14348.resNetFixedInputParamCount`,
  `Papers.arxiv_2106_14348.finrank_resNetParams`,
  `Papers.arxiv_2106_14348.resNetFixedInputSubmodule`,
  `Papers.arxiv_2106_14348.finrank_resNetFixedInputSubmodule`,
  `Papers.arxiv_2106_14348.resNetFixedInputParamCount_primal_paper`,
  `Papers.arxiv_2106_14348.resNetFixedInputParamCount_dual_paper`,
  `Papers.arxiv_2106_14348.resNetParamCount_eq_fixed_add`,
  `Papers.arxiv_2106_14348.resNetParamCount_primal_2d`,
  `Papers.arxiv_2106_14348.resNetParamCount_primal_3d`,
  `Papers.arxiv_2106_14348.resNetParamCount_dual_2d`,
  `Papers.arxiv_2106_14348.resNetParamCount_dual_3d`,
  `Papers.arxiv_2106_14348.finrank_resNetParams_primal_ne_15350`,
  `Papers.arxiv_2106_14348.finrank_resNetParams_dual_ne_5150`.
- **ALDL outer loop, SGDA comparison, and learning-rate decay**:
  `Papers.arxiv_2106_14348.ALDLState`, `Papers.arxiv_2106_14348.aldlOuterStep`,
  `Papers.arxiv_2106_14348.aldlRollout`, `Papers.arxiv_2106_14348.aldlRollout_beta`,
  `Papers.arxiv_2106_14348.aldlRollout_beta_pos`,
  `Papers.arxiv_2106_14348.monotone_aldlRollout_beta`,
  `Papers.arxiv_2106_14348.strictMono_aldlRollout_beta`,
  `Papers.arxiv_2106_14348.sgdaStep`, `Papers.arxiv_2106_14348.sgdaRollout`,
  `Papers.arxiv_2106_14348.expDecayLR`, `Papers.arxiv_2106_14348.expDecayLR_pos`,
  `Papers.arxiv_2106_14348.strictAnti_expDecayLR`,
  `Papers.arxiv_2106_14348.expDecayLR_paper_horizon`.

## Source correspondence

- `arXiv:2106.14348`, Section 3 (lines 376–385): ResNet architecture and
  parameter tuple $\boldsymbol{\theta} = \{\boldsymbol{V}, \boldsymbol{a}, \boldsymbol{W}_\ell,
  \boldsymbol{b}_\ell : 1 \le \ell \le L\}$.
- `arXiv:2106.14348`, Section 3, Algorithm 2 (lines 406–420) and Remark 3.1
  (lines 422–424): alternating $Epoch_\lambda$-step dual update, $Epoch_u$-step
  primal update at the updated dual network, penalty update $\beta_{k+1} = \alpha \beta_k$, and
  direct minimax SGDA comparison.
- `arXiv:2106.14348`, Section 4 (lines 506–509): activation
  $\sigma(x) = \max\{x, 0\}^2$, primal ($N = 50, L = 6$) and dual ($N = 50, L = 2$) ResNets, and
  exponential learning-rate decay factor $0.01^{1 / 50000}$.

## Formalization Notes

- **Section 4 parameter-count discrepancy (`arXiv:2106.14348`, Section 3 line 384 vs Section 4
  line 506)**: Section 3 includes $\boldsymbol{V} \in \mathbb{R}^{N \times d}$ in
  $\boldsymbol{\theta}$, giving dimension $N d + N + L(N^2 + N)$ (`finrank_resNetParams`), whereas
  Section 4 quotes `15350` ($N = 50, L = 6$) and `5150` ($N = 50, L = 2$), which equal the
  fixed-input count $N + L(N^2 + N)$ omitting $\boldsymbol{V}$. Including $\boldsymbol{V}$ yields
  `15450`/`15500` (primal) and `5250`/`5300` (dual) for $d = 2, 3$, and never equals `15350` or
  `5150` for $d > 0$ (`finrank_resNetParams_primal_ne_15350`,
  `finrank_resNetParams_dual_ne_5150`).
-/

public section

open Filter Matrix Set Topology
open scoped ContDiff NNReal

namespace Papers.arxiv_2106_14348

/-! ### 1. Residual Neural Network (ResNet) Architecture -/

/-- Trainable parameter tuple
$\boldsymbol{\theta} = (\boldsymbol{V}, \boldsymbol{W}, \boldsymbol{b}, \boldsymbol{a})$ of a
residual neural network of input dimension $d$, width $N$, and depth $L$:
$\boldsymbol{V} \in \mathbb{R}^{N \times d}$,
$\boldsymbol{W}_\ell \in \mathbb{R}^{N \times N}$ and $\boldsymbol{b}_\ell \in \mathbb{R}^N$ for
$\ell \in \{0, \dots, L - 1\}$, and $\boldsymbol{a} \in \mathbb{R}^N$. -/
@[ext]
structure ResNetParams (d N L : ℕ) where
  /-- Input linear map matrix $\boldsymbol{V} \in \mathbb{R}^{N \times d}$. -/
  inputWeight : Matrix (Fin N) (Fin d) ℝ
  /-- Residual-block weight matrices $\boldsymbol{W}_\ell \in \mathbb{R}^{N \times N}$. -/
  hiddenWeight : Fin L → Matrix (Fin N) (Fin N) ℝ
  /-- Residual-block bias vectors $\boldsymbol{b}_\ell \in \mathbb{R}^N$. -/
  hiddenBias : Fin L → (Fin N → ℝ)
  /-- Output linear readout vector $\boldsymbol{a} \in \mathbb{R}^N$. -/
  outputWeight : Fin N → ℝ

namespace ResNetParams

section Algebra

variable {d N L : ℕ}

/-- Zero parameter tuple with all weights and biases equal to zero. -/
instance instZero : Zero (ResNetParams d N L) := ⟨⟨0, 0, 0, 0⟩⟩

/-- Default `Inhabited` instance given by the zero parameter tuple. -/
instance instInhabited : Inhabited (ResNetParams d N L) := ⟨0⟩

/-- Componentwise addition of ResNet parameter tuples. -/
instance instAdd : Add (ResNetParams d N L) :=
  ⟨fun θ₁ θ₂ ↦ ⟨θ₁.1 + θ₂.1, θ₁.2 + θ₂.2, θ₁.3 + θ₂.3, θ₁.4 + θ₂.4⟩⟩

/-- Componentwise negation of ResNet parameter tuples. -/
instance instNeg : Neg (ResNetParams d N L) := ⟨fun θ ↦ ⟨-θ.1, -θ.2, -θ.3, -θ.4⟩⟩

/-- Componentwise subtraction of ResNet parameter tuples. -/
instance instSub : Sub (ResNetParams d N L) :=
  ⟨fun θ₁ θ₂ ↦ ⟨θ₁.1 - θ₂.1, θ₁.2 - θ₂.2, θ₁.3 - θ₂.3, θ₁.4 - θ₂.4⟩⟩

/-- Componentwise scalar multiplication on `ResNetParams d N L` over a scalar type `M`. -/
instance instSMul {M : Type*} [SMul M ℝ] : SMul M (ResNetParams d N L) :=
  ⟨fun c θ ↦ ⟨c • θ.1, c • θ.2, c • θ.3, c • θ.4⟩⟩

@[simp, grind =] lemma zero_inputWeight : (0 : ResNetParams d N L).inputWeight = 0 := by rfl
@[simp, grind =] lemma zero_hiddenWeight : (0 : ResNetParams d N L).hiddenWeight = 0 := by rfl
@[simp, grind =] lemma zero_hiddenBias : (0 : ResNetParams d N L).hiddenBias = 0 := by rfl
@[simp, grind =] lemma zero_outputWeight : (0 : ResNetParams d N L).outputWeight = 0 := by rfl
@[simp, grind =] lemma add_inputWeight (θ₁ θ₂ : ResNetParams d N L) :
    (θ₁ + θ₂).inputWeight = θ₁.inputWeight + θ₂.inputWeight := by rfl
@[simp, grind =] lemma add_hiddenWeight (θ₁ θ₂ : ResNetParams d N L) :
    (θ₁ + θ₂).hiddenWeight = θ₁.hiddenWeight + θ₂.hiddenWeight := by rfl
@[simp, grind =] lemma add_hiddenBias (θ₁ θ₂ : ResNetParams d N L) :
    (θ₁ + θ₂).hiddenBias = θ₁.hiddenBias + θ₂.hiddenBias := by rfl
@[simp, grind =] lemma add_outputWeight (θ₁ θ₂ : ResNetParams d N L) :
    (θ₁ + θ₂).outputWeight = θ₁.outputWeight + θ₂.outputWeight := by rfl
@[simp, grind =] lemma neg_inputWeight (θ : ResNetParams d N L) :
    (-θ).inputWeight = -θ.inputWeight := by rfl
@[simp, grind =] lemma neg_hiddenWeight (θ : ResNetParams d N L) :
    (-θ).hiddenWeight = -θ.hiddenWeight := by rfl
@[simp, grind =] lemma neg_hiddenBias (θ : ResNetParams d N L) :
    (-θ).hiddenBias = -θ.hiddenBias := by rfl
@[simp, grind =] lemma neg_outputWeight (θ : ResNetParams d N L) :
    (-θ).outputWeight = -θ.outputWeight := by rfl
@[simp, grind =] lemma sub_inputWeight (θ₁ θ₂ : ResNetParams d N L) :
    (θ₁ - θ₂).inputWeight = θ₁.inputWeight - θ₂.inputWeight := by rfl
@[simp, grind =] lemma sub_hiddenWeight (θ₁ θ₂ : ResNetParams d N L) :
    (θ₁ - θ₂).hiddenWeight = θ₁.hiddenWeight - θ₂.hiddenWeight := by rfl
@[simp, grind =] lemma sub_hiddenBias (θ₁ θ₂ : ResNetParams d N L) :
    (θ₁ - θ₂).hiddenBias = θ₁.hiddenBias - θ₂.hiddenBias := by rfl
@[simp, grind =] lemma sub_outputWeight (θ₁ θ₂ : ResNetParams d N L) :
    (θ₁ - θ₂).outputWeight = θ₁.outputWeight - θ₂.outputWeight := by rfl
@[simp, grind =] lemma smul_inputWeight {M : Type*} [SMul M ℝ] (c : M) (θ : ResNetParams d N L) :
    (c • θ).inputWeight = c • θ.inputWeight := by rfl
@[simp, grind =] lemma smul_hiddenWeight {M : Type*} [SMul M ℝ] (c : M) (θ : ResNetParams d N L) :
    (c • θ).hiddenWeight = c • θ.hiddenWeight := by rfl
@[simp, grind =] lemma smul_hiddenBias {M : Type*} [SMul M ℝ] (c : M) (θ : ResNetParams d N L) :
    (c • θ).hiddenBias = c • θ.hiddenBias := by rfl
@[simp, grind =] lemma smul_outputWeight {M : Type*} [SMul M ℝ] (c : M) (θ : ResNetParams d N L) :
    (c • θ).outputWeight = c • θ.outputWeight := by rfl

/-- Additive commutative group structure on `ResNetParams d N L`. -/
instance instAddCommGroup : AddCommGroup (ResNetParams d N L) where
  add_assoc a b c :=
    ResNetParams.ext (add_assoc a.1 b.1 c.1) (add_assoc a.2 b.2 c.2)
      (add_assoc a.3 b.3 c.3) (add_assoc a.4 b.4 c.4)
  zero_add a := ResNetParams.ext (zero_add a.1) (zero_add a.2) (zero_add a.3) (zero_add a.4)
  add_zero a := ResNetParams.ext (add_zero a.1) (add_zero a.2) (add_zero a.3) (add_zero a.4)
  nsmul n θ := n • θ
  nsmul_zero θ :=
    ResNetParams.ext (zero_smul ℕ θ.1) (zero_smul ℕ θ.2) (zero_smul ℕ θ.3) (zero_smul ℕ θ.4)
  nsmul_succ n θ :=
    ResNetParams.ext (succ_nsmul θ.1 n) (succ_nsmul θ.2 n) (succ_nsmul θ.3 n) (succ_nsmul θ.4 n)
  zsmul z θ := z • θ
  zsmul_zero' θ :=
    ResNetParams.ext (zero_smul ℤ θ.1) (zero_smul ℤ θ.2) (zero_smul ℤ θ.3) (zero_smul ℤ θ.4)
  zsmul_succ' n θ :=
    ResNetParams.ext (SubNegMonoid.zsmul_succ' n θ.1) (SubNegMonoid.zsmul_succ' n θ.2)
      (SubNegMonoid.zsmul_succ' n θ.3) (SubNegMonoid.zsmul_succ' n θ.4)
  zsmul_neg' n θ :=
    ResNetParams.ext (SubNegMonoid.zsmul_neg' n θ.1) (SubNegMonoid.zsmul_neg' n θ.2)
      (SubNegMonoid.zsmul_neg' n θ.3) (SubNegMonoid.zsmul_neg' n θ.4)
  neg_add_cancel a :=
    ResNetParams.ext (neg_add_cancel a.1) (neg_add_cancel a.2)
      (neg_add_cancel a.3) (neg_add_cancel a.4)
  add_comm a b :=
    ResNetParams.ext (add_comm a.1 b.1) (add_comm a.2 b.2) (add_comm a.3 b.3) (add_comm a.4 b.4)
  sub_eq_add_neg a b :=
    ResNetParams.ext (sub_eq_add_neg a.1 b.1) (sub_eq_add_neg a.2 b.2)
      (sub_eq_add_neg a.3 b.3) (sub_eq_add_neg a.4 b.4)

/-- Real vector-space (`Module ℝ`) structure on `ResNetParams d N L`. -/
instance instModule : Module ℝ (ResNetParams d N L) where
  one_smul θ := ResNetParams.ext (one_smul ℝ θ.1) (one_smul ℝ θ.2) (one_smul ℝ θ.3) (one_smul ℝ θ.4)
  mul_smul a b θ :=
    ResNetParams.ext (mul_smul a b θ.1) (mul_smul a b θ.2) (mul_smul a b θ.3) (mul_smul a b θ.4)
  smul_zero a := ResNetParams.ext (smul_zero a) (smul_zero a) (smul_zero a) (smul_zero a)
  smul_add a θ₁ θ₂ :=
    ResNetParams.ext (smul_add a θ₁.1 θ₂.1) (smul_add a θ₁.2 θ₂.2)
      (smul_add a θ₁.3 θ₂.3) (smul_add a θ₁.4 θ₂.4)
  add_smul a b θ :=
    ResNetParams.ext (add_smul a b θ.1) (add_smul a b θ.2) (add_smul a b θ.3) (add_smul a b θ.4)
  zero_smul θ :=
    ResNetParams.ext (zero_smul ℝ θ.1) (zero_smul ℝ θ.2) (zero_smul ℝ θ.3) (zero_smul ℝ θ.4)

/-- Truncation of a depth-$(L + 1)$ ResNet parameter tuple to its first $L$ residual blocks via
`Fin.castSucc`, preserving `inputWeight` and `outputWeight`. -/
def init (θ : ResNetParams d N (L + 1)) : ResNetParams d N L where
  inputWeight := θ.inputWeight
  hiddenWeight := fun ℓ ↦ θ.hiddenWeight ℓ.castSucc
  hiddenBias := fun ℓ ↦ θ.hiddenBias ℓ.castSucc
  outputWeight := θ.outputWeight

/-- Definitional unfolding of `ResNetParams.init`. -/
lemma init_def (θ : ResNetParams d N (L + 1)) :
    θ.init = ⟨θ.inputWeight, fun ℓ ↦ θ.hiddenWeight ℓ.castSucc,
      fun ℓ ↦ θ.hiddenBias ℓ.castSucc, θ.outputWeight⟩ := by rfl

@[simp, grind =] lemma init_inputWeight (θ : ResNetParams d N (L + 1)) :
    θ.init.inputWeight = θ.inputWeight := by rfl
@[simp, grind =] lemma init_hiddenWeight (θ : ResNetParams d N (L + 1)) (ℓ : Fin L) :
    θ.init.hiddenWeight ℓ = θ.hiddenWeight ℓ.castSucc := by rfl
@[simp, grind =] lemma init_hiddenBias (θ : ResNetParams d N (L + 1)) (ℓ : Fin L) :
    θ.init.hiddenBias ℓ = θ.hiddenBias ℓ.castSucc := by rfl
@[simp, grind =] lemma init_outputWeight (θ : ResNetParams d N (L + 1)) :
    θ.init.outputWeight = θ.outputWeight := by rfl
@[simp, grind =] lemma init_zero : (0 : ResNetParams d N (L + 1)).init = 0 := by rfl
@[simp, grind =] lemma init_add (θ₁ θ₂ : ResNetParams d N (L + 1)) :
    (θ₁ + θ₂).init = θ₁.init + θ₂.init := by rfl
@[simp, grind =] lemma init_smul (c : ℝ) (θ : ResNetParams d N (L + 1)) :
    (c • θ).init = c • θ.init := by rfl

end Algebra

end ResNetParams

/-- Explicit $\mathbb{R}$-linear equivalence between `ResNetParams d N L` and the product space
$\mathbb{R}^{N \times d} \times \mathbb{R}^N \times (\mathbb{R}^{N \times N} \times
\mathbb{R}^N)^L$ matching $\boldsymbol{\theta} = \{\boldsymbol{V}, \boldsymbol{a},
(\boldsymbol{W}_\ell, \boldsymbol{b}_\ell)_{1 \le \ell \le L}\}$. -/
def resNetParamsTupleEquiv (d N L : ℕ) :
    ResNetParams d N L ≃ₗ[ℝ]
      Matrix (Fin N) (Fin d) ℝ × (Fin N → ℝ) ×
        (Fin L → Matrix (Fin N) (Fin N) ℝ × (Fin N → ℝ)) where
  toFun θ := (θ.inputWeight, θ.outputWeight, fun ℓ ↦ (θ.hiddenWeight ℓ, θ.hiddenBias ℓ))
  invFun p := ⟨p.1, fun ℓ ↦ (p.2.2 ℓ).1, fun ℓ ↦ (p.2.2 ℓ).2, p.2.1⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =] lemma resNetParamsTupleEquiv_apply {d N L : ℕ} (θ : ResNetParams d N L) :
    resNetParamsTupleEquiv d N L θ =
      (θ.inputWeight, θ.outputWeight, fun ℓ ↦ (θ.hiddenWeight ℓ, θ.hiddenBias ℓ)) := by rfl

@[simp, grind =] lemma resNetParamsTupleEquiv_symm_apply {d N L : ℕ}
    (p : Matrix (Fin N) (Fin d) ℝ × (Fin N → ℝ) ×
      (Fin L → Matrix (Fin N) (Fin N) ℝ × (Fin N → ℝ))) :
    (resNetParamsTupleEquiv d N L).symm p =
      ⟨p.1, fun ℓ ↦ (p.2.2 ℓ).1, fun ℓ ↦ (p.2.2 ℓ).2, p.2.1⟩ := by rfl

/-- Every ResNet parameter space `ResNetParams d N L` is finite-dimensional over $\mathbb{R}$. -/
instance instFiniteDimensionalResNetParams (d N L : ℕ) :
    FiniteDimensional ℝ (ResNetParams d N L) :=
  (resNetParamsTupleEquiv d N L).symm.finiteDimensional

/-- Single residual block map
$\boldsymbol{h} \mapsto \boldsymbol{h} + \sigma(\boldsymbol{W}\boldsymbol{h} + \boldsymbol{b})$ on
$\mathbb{R}^N$ with coordinatewise scalar activation $\sigma : \mathbb{R} \to \mathbb{R}$. -/
def resNetBlock (σ : ℝ → ℝ) {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ) (b h : Fin N → ℝ) :
    Fin N → ℝ :=
  fun i ↦ h i + σ ((W *ᵥ h) i + b i)

/-- Definitional unfolding of `resNetBlock`. -/
lemma resNetBlock_def (σ : ℝ → ℝ) {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ) (b h : Fin N → ℝ) :
    resNetBlock σ W b h = fun i ↦ h i + σ ((W *ᵥ h) i + b i) := by rfl

@[simp, grind =] lemma resNetBlock_apply (σ : ℝ → ℝ) {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ)
    (b h : Fin N → ℝ) (i : Fin N) :
    resNetBlock σ W b h i = h i + σ ((W *ᵥ h) i + b i) := by rfl

/-- When the activation vanishes identically ($\sigma = 0$), every residual block reduces to the
identity skip map. -/
@[simp, grind =] lemma resNetBlock_zero_activation {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ)
    (b h : Fin N → ℝ) : resNetBlock 0 W b h = h := by
  ext i; simp

/-- Forward hidden-layer state $\boldsymbol{h}_L(\boldsymbol{x}) \in \mathbb{R}^N$ of a depth-$L$
ResNet defined recursively by $\boldsymbol{h}_0 = \boldsymbol{V}\boldsymbol{x}$ and
$\boldsymbol{h}_{\ell + 1} = \boldsymbol{h}_\ell +
\sigma(\boldsymbol{W}_\ell \boldsymbol{h}_\ell + \boldsymbol{b}_\ell)$. -/
def resNetHidden (σ : ℝ → ℝ) {d N : ℕ} :
    {L : ℕ} → ResNetParams d N L → EuclideanSpace ℝ (Fin d) → (Fin N → ℝ)
  | 0, θ, x => θ.inputWeight *ᵥ x.ofLp
  | L + 1, θ, x =>
      resNetBlock σ (θ.hiddenWeight (Fin.last L)) (θ.hiddenBias (Fin.last L))
        (resNetHidden σ θ.init x)

@[simp, grind =] lemma resNetHidden_zero (σ : ℝ → ℝ) {d N : ℕ} (θ : ResNetParams d N 0)
    (x : EuclideanSpace ℝ (Fin d)) :
    resNetHidden σ θ x = θ.inputWeight *ᵥ x.ofLp := by rfl

@[simp, grind =] lemma resNetHidden_succ (σ : ℝ → ℝ) {d N L : ℕ} (θ : ResNetParams d N (L + 1))
    (x : EuclideanSpace ℝ (Fin d)) :
    resNetHidden σ θ x =
      resNetBlock σ (θ.hiddenWeight (Fin.last L)) (θ.hiddenBias (Fin.last L))
        (resNetHidden σ θ.init x) := by rfl

/-- If $\sigma(0) = 0$, the hidden trajectory at the zero parameter tuple vanishes identically. -/
lemma resNetHidden_zero_params_of_map_zero {σ : ℝ → ℝ} (hσ : σ 0 = 0) {d N L : ℕ}
    (x : EuclideanSpace ℝ (Fin d)) :
    resNetHidden (d := d) (N := N) (L := L) σ 0 x = 0 := by
  induction L with
  | zero => simp
  | succ L ih => ext i; simp [ih, hσ]

/-- Identity-skip collapse for `resNetHidden`: with $\sigma = 0$, every residual layer acts as the
identity and $\boldsymbol{h}_L(\boldsymbol{x}) = \boldsymbol{V}\boldsymbol{x}$. -/
@[simp, grind =] lemma resNetHidden_zero_activation {d N L : ℕ} (θ : ResNetParams d N L)
    (x : EuclideanSpace ℝ (Fin d)) :
    resNetHidden 0 θ x = θ.inputWeight *ᵥ x.ofLp := by
  induction L with
  | zero => rfl
  | succ L ih => simp [ih θ.init]

/-- Scalar ResNet output $\phi(\boldsymbol{x}; \boldsymbol{\theta}) = \boldsymbol{a}^T
\boldsymbol{h}_L(\boldsymbol{x})$ on `EuclideanSpace ℝ (Fin d)`. -/
def resNetEval (σ : ℝ → ℝ) {d N L : ℕ} (θ : ResNetParams d N L)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  dotProduct θ.outputWeight (resNetHidden σ θ x)

/-- Definitional unfolding of `resNetEval`. -/
lemma resNetEval_def (σ : ℝ → ℝ) {d N L : ℕ} (θ : ResNetParams d N L)
    (x : EuclideanSpace ℝ (Fin d)) :
    resNetEval σ θ x = dotProduct θ.outputWeight (resNetHidden σ θ x) := by rfl

@[simp, grind =] lemma resNetEval_zero (σ : ℝ → ℝ) {d N : ℕ} (θ : ResNetParams d N 0)
    (x : EuclideanSpace ℝ (Fin d)) :
    resNetEval σ θ x = dotProduct θ.outputWeight (θ.inputWeight *ᵥ x.ofLp) := by rfl

/-- Recursive unfolding of `resNetEval` at depth $L + 1$. -/
lemma resNetEval_succ (σ : ℝ → ℝ) {d N L : ℕ} (θ : ResNetParams d N (L + 1))
    (x : EuclideanSpace ℝ (Fin d)) :
    resNetEval σ θ x =
      dotProduct θ.outputWeight
        (resNetBlock σ (θ.hiddenWeight (Fin.last L)) (θ.hiddenBias (Fin.last L))
          (resNetHidden σ θ.init x)) := by rfl

/-- At the zero parameter tuple $\boldsymbol{\theta} = 0$, `resNetEval` vanishes identically for
every activation function $\sigma$. -/
@[simp, grind =] lemma resNetEval_zero_params (σ : ℝ → ℝ) {d N L : ℕ}
    (x : EuclideanSpace ℝ (Fin d)) :
    resNetEval σ (0 : ResNetParams d N L) x = 0 := by
  simp [resNetEval_def]

/-- When the output readout vector $\boldsymbol{a}$ is zero, `resNetEval` vanishes identically. -/
lemma resNetEval_of_outputWeight_eq_zero (σ : ℝ → ℝ) {d N L : ℕ} (θ : ResNetParams d N L)
    (ha : θ.outputWeight = 0) (x : EuclideanSpace ℝ (Fin d)) :
    resNetEval σ θ x = 0 := by
  simp [resNetEval_def, ha]

/-- Identity-skip collapse for `resNetEval`: with $\sigma = 0$, the network collapses to the pure
linear functional $\boldsymbol{x} \mapsto \boldsymbol{a}^T (\boldsymbol{V}\boldsymbol{x})$
regardless of depth $L$ or hidden weights and biases. -/
@[simp, grind =] lemma resNetEval_zero_activation {d N L : ℕ} (θ : ResNetParams d N L)
    (x : EuclideanSpace ℝ (Fin d)) :
    resNetEval 0 θ x = dotProduct θ.outputWeight (θ.inputWeight *ᵥ x.ofLp) := by
  simp [resNetEval_def]

/-- Smoothness transfer for hidden states: if $\sigma : \mathbb{R} \to \mathbb{R}$ is $C^m$
(`ContDiff ℝ m σ`), then for any parameters $\boldsymbol{\theta}$, the hidden map
$\boldsymbol{x} \mapsto \boldsymbol{h}_L(\boldsymbol{x})$ is $C^m$ on
`EuclideanSpace ℝ (Fin d)`. -/
theorem contDiff_resNetHidden {σ : ℝ → ℝ} {m : WithTop ℕ∞} (hσ : ContDiff ℝ m σ)
    {d N L : ℕ} (θ : ResNetParams d N L) :
    ContDiff ℝ m (resNetHidden σ θ) := by
  induction L with
  | zero =>
    rw [contDiff_pi]; intro i
    simp only [resNetHidden_zero, mulVec, dotProduct]
    have hofLp := contDiff_pi.mp
      ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin d ↦ ℝ).contDiff (n := m))
    exact ContDiff.sum fun j _ ↦ contDiff_const.mul (hofLp j)
  | succ L ih =>
    have hinit := contDiff_pi.mp (ih θ.init)
    rw [contDiff_pi]; intro i
    simp only [resNetHidden_succ, resNetBlock_apply, mulVec, dotProduct]
    have hlin : ContDiff ℝ m (fun x ↦
        (∑ j : Fin N, θ.hiddenWeight (Fin.last L) i j * resNetHidden σ θ.init x j) +
          θ.hiddenBias (Fin.last L) i) :=
      (ContDiff.sum fun j _ ↦ contDiff_const.mul (hinit j)).add contDiff_const
    exact (hinit i).add (hσ.comp hlin)

/-- Smoothness transfer for ResNet functions: if $\sigma : \mathbb{R} \to \mathbb{R}$ is $C^m$
(`ContDiff ℝ m σ`), then for every parameter tuple $\boldsymbol{\theta}$, the network realization
$\phi(\cdot; \boldsymbol{\theta}) : \mathbb{R}^d \to \mathbb{R}$ is $C^m$ on
`EuclideanSpace ℝ (Fin d)`. -/
theorem contDiff_resNetEval {σ : ℝ → ℝ} {m : WithTop ℕ∞} (hσ : ContDiff ℝ m σ)
    {d N L : ℕ} (θ : ResNetParams d N L) :
    ContDiff ℝ m (resNetEval σ θ) := by
  have hhid := contDiff_pi.mp (contDiff_resNetHidden hσ θ)
  have heq : resNetEval σ θ = fun x ↦ ∑ i : Fin N, θ.outputWeight i * resNetHidden σ θ x i := by
    ext x; simp [resNetEval_def, dotProduct]
  rw [heq]
  exact ContDiff.sum fun i _ ↦ contDiff_const.mul (hhid i)

/-- Continuity of `resNetEval σ θ` when $\sigma$ is continuous. -/
theorem continuous_resNetEval {σ : ℝ → ℝ} (hσ : Continuous σ) {d N L : ℕ}
    (θ : ResNetParams d N L) : Continuous (resNetEval σ θ) :=
  (contDiff_resNetEval (contDiff_zero.mpr hσ) θ).continuous

/-! ### 2. ReLU-Squared Activation $\sigma(t) = \max\{t, 0\}^2$ -/

/-- The ReLU-squared (rectified quadratic) scalar activation $\sigma(t) = \max\{t, 0\}^2$ used in
all ALDL primal and dual ResNet architectures in Section 4. -/
def reluSq (t : ℝ) : ℝ := max t 0 ^ 2

/-- Definitional unfolding of `reluSq`. -/
lemma reluSq_def (t : ℝ) : reluSq t = max t 0 ^ 2 := by rfl

@[simp, grind =] lemma reluSq_zero : reluSq 0 = 0 := by simp [reluSq_def]

/-- For $t \ge 0$, `reluSq t = t ^ 2`. -/
lemma reluSq_of_nonneg {t : ℝ} (ht : 0 ≤ t) : reluSq t = t ^ 2 := by
  rw [reluSq_def, max_eq_left ht]

/-- For $t \le 0$, `reluSq t = 0`. -/
lemma reluSq_of_nonpos {t : ℝ} (ht : t ≤ 0) : reluSq t = 0 := by
  rw [reluSq_def, max_eq_right ht, zero_pow two_ne_zero]

/-- `reluSq` is everywhere nonnegative. -/
lemma reluSq_nonneg (t : ℝ) : 0 ≤ reluSq t := sq_nonneg (max t 0)

/-- Quadratic upper bound `reluSq t ≤ t ^ 2` valid for all $t \in \mathbb{R}$. -/
lemma reluSq_le_sq (t : ℝ) : reluSq t ≤ t ^ 2 := by
  rcases le_total 0 t with ht | ht
  · rw [reluSq_of_nonneg ht]
  · rw [reluSq_of_nonpos ht]; exact sq_nonneg t

/-- `reluSq t = 0` if and only if $t \le 0$. -/
@[simp, grind =] lemma reluSq_eq_zero_iff {t : ℝ} : reluSq t = 0 ↔ t ≤ 0 := by
  rw [reluSq_def, sq_eq_zero_iff]
  exact ⟨fun h ↦ h ▸ le_max_left t 0, max_eq_right⟩

/-- `0 < reluSq t` if and only if $0 < t$. -/
lemma reluSq_pos_iff {t : ℝ} : 0 < reluSq t ↔ 0 < t :=
  ⟨fun h ↦ by by_contra hle; simp [reluSq_of_nonpos (not_lt.mp hle)] at h,
    fun ht ↦ by rw [reluSq_of_nonneg ht.le]; positivity⟩

/-- `reluSq` is monotone nondecreasing on $\mathbb{R}$. -/
theorem monotone_reluSq : Monotone reluSq := fun x _ hxy ↦
  pow_le_pow_left₀ (le_max_right x 0) (max_le_max_right 0 hxy) 2

/-- `reluSq` is convex on $\mathbb{R}$. -/
theorem convexOn_reluSq : ConvexOn ℝ univ reluSq := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, reluSq_def]
  have hmax : max (a * x + b * y) 0 ≤ a * max x 0 + b * max y 0 :=
    max_le (add_le_add (mul_le_mul_of_nonneg_left (le_max_left x 0) ha)
      (mul_le_mul_of_nonneg_left (le_max_left y 0) hb)) (by positivity)
  have hsq1 : max (a * x + b * y) 0 ^ 2 ≤ (a * max x 0 + b * max y 0) ^ 2 :=
    pow_le_pow_left₀ (le_max_right _ 0) hmax 2
  have hnonneg : 0 ≤ a * b * (max x 0 - max y 0) ^ 2 :=
    mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
  have hid : (a + b) * (a * max x 0 ^ 2 + b * max y 0 ^ 2) -
      (a * max x 0 + b * max y 0) ^ 2 = a * b * (max x 0 - max y 0) ^ 2 := by ring
  have hsq2 : (a * max x 0 + b * max y 0) ^ 2 ≤ a * max x 0 ^ 2 + b * max y 0 ^ 2 :=
    calc (a * max x 0 + b * max y 0) ^ 2
        ≤ (a + b) * (a * max x 0 ^ 2 + b * max y 0 ^ 2) := by linarith
      _ = a * max x 0 ^ 2 + b * max y 0 ^ 2 := by rw [hab, one_mul]
  exact hsq1.trans hsq2

/-- Exact Fréchet/scalar derivative of `reluSq`: at every $t \in \mathbb{R}$, `reluSq` has
derivative $2 \max\{t, 0\}$. -/
theorem hasDerivAt_reluSq (t : ℝ) : HasDerivAt reluSq (2 * max t 0) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have h_eq : reluSq =ᶠ[𝓝 t] fun _ : ℝ ↦ (0 : ℝ) := by
      filter_upwards [isOpen_Iio.mem_nhds ht] with s hs
      exact reluSq_of_nonpos hs.le
    rw [max_eq_right ht.le, mul_zero]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq h_eq
  · rw [max_self, mul_zero, hasDerivAt_iff_tendsto]
    refine squeeze_zero (g := fun x : ℝ ↦ |x|) (fun x ↦ by positivity) (fun x ↦ ?_)
      (continuous_abs.tendsto' 0 0 abs_zero)
    simp only [sub_zero, smul_zero, reluSq_zero, Real.norm_eq_abs,
      abs_of_nonneg (reluSq_nonneg x)]
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · have hpos : 0 < |x| := abs_pos.mpr hx
      calc |x|⁻¹ * reluSq x
          ≤ |x|⁻¹ * x ^ 2 :=
            mul_le_mul_of_nonneg_left (reluSq_le_sq x) (inv_nonneg.mpr hpos.le)
        _ = |x|⁻¹ * (|x| * |x|) := by rw [← sq_abs, sq]
        _ = |x| := inv_mul_cancel_left₀ hpos.ne' |x|
  · have h_eq : reluSq =ᶠ[𝓝 t] fun s : ℝ ↦ s ^ 2 := by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
      exact reluSq_of_nonneg hs.le
    rw [max_eq_left ht.le]
    exact (by simpa using hasDerivAt_pow 2 t : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t)
      |>.congr_of_eventuallyEq h_eq

/-- `reluSq` is differentiable everywhere on $\mathbb{R}$. -/
theorem differentiable_reluSq : Differentiable ℝ reluSq :=
  fun t ↦ (hasDerivAt_reluSq t).differentiableAt

/-- Pointwise formula `deriv reluSq t = 2 * max t 0` for all $t \in \mathbb{R}$. -/
@[simp, grind =] theorem deriv_reluSq (t : ℝ) : deriv reluSq t = 2 * max t 0 :=
  (hasDerivAt_reluSq t).deriv

/-- The derivative `deriv reluSq` is globally $2$-Lipschitz on $\mathbb{R}$. -/
theorem lipschitzWith_deriv_reluSq : LipschitzWith 2 (deriv reluSq) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have hmax := (LipschitzWith.id.max (LipschitzWith.const (0 : ℝ))).dist_le_mul x y
  simp only [id_eq, max_eq_left zero_le_one, NNReal.coe_one, one_mul, Real.dist_eq] at hmax
  simp only [deriv_reluSq, NNReal.coe_ofNat, Real.dist_eq]
  calc |2 * max x 0 - 2 * max y 0|
      = 2 * |max x 0 - max y 0| := by rw [← mul_sub, abs_mul, abs_of_nonneg (by norm_num)]
    _ ≤ 2 * |x - y| := by linarith

/-- `reluSq` is continuously differentiable ($C^1$) on all of $\mathbb{R}$. -/
theorem contDiff_one_reluSq : ContDiff ℝ 1 reluSq :=
  contDiff_one_iff_deriv.mpr ⟨differentiable_reluSq, lipschitzWith_deriv_reluSq.continuous⟩

/-- Sharpness of $C^1$ regularity at the origin: `deriv reluSq` has left derivative $0$ and right
derivative $2$ at $0$, hence is not differentiable at $0$. -/
theorem not_differentiableAt_deriv_reluSq_zero : ¬ DifferentiableAt ℝ (deriv reluSq) 0 := by
  intro h
  have hd := h.hasDerivAt
  have h_right : HasDerivWithinAt (deriv reluSq) 2 (Ici (0 : ℝ)) 0 := by
    have hlin : HasDerivWithinAt (fun t : ℝ ↦ 2 * t) 2 (Ici (0 : ℝ)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)).hasDerivWithinAt
    exact hlin.congr (fun t ht ↦ by simp [max_eq_left (mem_Ici.mp ht)]) (by simp)
  have h_left : HasDerivWithinAt (deriv reluSq) 0 (Iic (0 : ℝ)) 0 :=
    (hasDerivWithinAt_const 0 (Iic (0 : ℝ)) (0 : ℝ)).congr
      (fun t ht ↦ by simp [max_eq_right (mem_Iic.mp ht)]) (by simp)
  have hd2 : deriv (deriv reluSq) 0 = 2 := by
    simpa using congr_arg (fun L : ℝ →L[ℝ] ℝ ↦ L 1)
      ((uniqueDiffOn_Ici (0 : ℝ) 0 le_rfl).eq hd.hasDerivWithinAt h_right)
  have hd0 : deriv (deriv reluSq) 0 = 0 := by
    simpa using congr_arg (fun L : ℝ →L[ℝ] ℝ ↦ L 1)
      ((uniqueDiffOn_Iic (0 : ℝ) 0 le_rfl).eq hd.hasDerivWithinAt h_left)
  linarith

/-- Sharpness of smoothness order: `reluSq` is not $C^2$ at $0$ (`¬ ContDiffAt ℝ 2 reluSq 0`). -/
theorem not_contDiffAt_two_reluSq_zero : ¬ ContDiffAt ℝ 2 reluSq 0 := fun h ↦
  not_differentiableAt_deriv_reluSq_zero ((h.derivWithin le_rfl).differentiableAt one_ne_zero)

/-- `reluSq` is not globally $C^2$ on $\mathbb{R}$. -/
theorem not_contDiff_two_reluSq : ¬ ContDiff ℝ 2 reluSq :=
  fun h ↦ not_contDiffAt_two_reluSq_zero h.contDiffAt

/-- Every ReLU-squared ResNet hidden state map is globally $C^1$ on `EuclideanSpace ℝ (Fin d)`. -/
theorem contDiff_one_resNetHidden_reluSq {d N L : ℕ} (θ : ResNetParams d N L) :
    ContDiff ℝ 1 (resNetHidden reluSq θ) := contDiff_resNetHidden contDiff_one_reluSq θ

/-- Every ReLU-squared ResNet function $\phi(\cdot; \boldsymbol{\theta})$ is globally $C^1$ on
`EuclideanSpace ℝ (Fin d)`, justifying classical first-order weak-form gradients $\nabla \phi$. -/
theorem contDiff_one_resNetEval_reluSq {d N L : ℕ} (θ : ResNetParams d N L) :
    ContDiff ℝ 1 (resNetEval reluSq θ) := contDiff_resNetEval contDiff_one_reluSq θ

/-- Every ReLU-squared ResNet function is everywhere Fréchet differentiable. -/
theorem differentiable_resNetEval_reluSq {d N L : ℕ} (θ : ResNetParams d N L) :
    Differentiable ℝ (resNetEval reluSq θ) :=
  (contDiff_one_resNetEval_reluSq θ).differentiable one_ne_zero

/-- Sharpness on non-degenerate ResNet architectures ($d, N, L \ge 1$): there exists a parameter
tuple $\boldsymbol{\theta} \in \mathrm{ResNetParams}(d, N, L)$ whose ReLU-squared network
realization fails to be $C^2$ at the origin. -/
theorem exists_not_contDiffAt_two_resNetEval_reluSq {d N L : ℕ} (hd : 0 < d) (hN : 0 < N)
    (hL : 0 < L) :
    ∃ θ : ResNetParams d N L, ¬ ContDiffAt ℝ 2 (resNetEval reluSq θ) 0 := by
  obtain ⟨L', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hL.ne'
  let i₀ : Fin N := ⟨0, hN⟩
  let j₀ : Fin d := ⟨0, hd⟩
  let θ : ResNetParams d N (L' + 1) :=
    { inputWeight := Matrix.of fun i j ↦ if i = i₀ ∧ j = j₀ then 1 else 0
      hiddenWeight := fun ℓ ↦
        if ℓ = Fin.last L' then Matrix.of fun i j ↦ if i = i₀ ∧ j = i₀ then 1 else 0 else 0
      hiddenBias := 0
      outputWeight := fun i ↦ if i = i₀ then 1 else 0 }
  refine ⟨θ, fun h2 ↦ not_contDiffAt_two_reluSq_zero ?_⟩
  have hhid_init : ∀ x : EuclideanSpace ℝ (Fin d),
      resNetHidden reluSq θ.init x = θ.inputWeight *ᵥ x.ofLp := by
    intro x
    have haux : ∀ {M : ℕ} (η : ResNetParams d N M),
        (∀ ℓ : Fin M, η.hiddenWeight ℓ = 0) → η.hiddenBias = 0 →
          resNetHidden reluSq η x = η.inputWeight *ᵥ x.ofLp := by
      intro M η hW hb
      induction M with
      | zero => rfl
      | succ M ih =>
        have hrec :=
          ih η.init (fun ℓ ↦ hW ℓ.castSucc) (by ext ℓ i; exact congr_fun (congr_fun hb _) i)
        ext i; simp [hrec, hW (Fin.last M), hb]
    exact haux θ.init (fun ℓ ↦ by simp [θ, Fin.castSucc_ne_last]) rfl
  let emb : ℝ → EuclideanSpace ℝ (Fin d) :=
    fun t ↦ WithLp.toLp 2 fun j ↦ if j = j₀ then t else 0
  have hemb_zero : emb 0 = 0 := by ext j; simp [emb]
  have hemb_smooth : ContDiff ℝ 2 emb := by
    have htoLp : ContDiff ℝ 2 (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) :=
      (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin d ↦ ℝ).symm.contDiff
    refine htoLp.comp (contDiff_pi.mpr fun j ↦ ?_)
    by_cases hj : j = j₀
    · simp only [hj, ↓reduceIte]; change ContDiff ℝ 2 id; exact contDiff_id
    · simpa only [hj, ↓reduceIte] using contDiff_const
  have hcomp : ContDiffAt ℝ 2 (fun t : ℝ ↦ resNetEval reluSq θ (emb t) - t) 0 := by
    have h2' : ContDiffAt ℝ 2 (resNetEval reluSq θ) (emb 0) := by rwa [hemb_zero]
    exact (h2'.comp 0 hemb_smooth.contDiffAt).sub contDiffAt_id
  have heq : (fun t : ℝ ↦ resNetEval reluSq θ (emb t) - t) = reluSq := by
    ext t
    have hinp : (θ.inputWeight *ᵥ (emb t).ofLp) = fun i ↦ if i = i₀ then t else 0 := by
      ext i; simp [θ, emb, mulVec, dotProduct]
    have hblk : ((Matrix.of fun i j : Fin N ↦ if i = i₀ ∧ j = i₀ then (1 : ℝ) else 0) *ᵥ
        fun i : Fin N ↦ if i = i₀ then t else 0) i₀ = t := by
      simp [mulVec, dotProduct]
    simp [resNetEval_succ, hhid_init, hinp, resNetBlock_apply, θ, hblk, dotProduct]
  rwa [heq] at hcomp

/-! ### 3. Parameter Count Formulas and Section 4 Discrepancy Analysis -/

/-- Total scalar parameter count $N d + N + L(N^2 + N)$ of `ResNetParams d N L` as defined in
Section 3 ($\boldsymbol{\theta} = \{\boldsymbol{V}, \boldsymbol{a}, \boldsymbol{W}_\ell,
\boldsymbol{b}_\ell : 1 \le \ell \le L\}$ with $\boldsymbol{V} \in \mathbb{R}^{N \times d}$). -/
def resNetParamCount (d N L : ℕ) : ℕ := N * d + N + L * (N * N + N)

/-- Definitional unfolding of `resNetParamCount`. -/
lemma resNetParamCount_def (d N L : ℕ) :
    resNetParamCount d N L = N * d + N + L * (N * N + N) := by rfl

/-- Fixed-input scalar parameter count $N + L(N^2 + N)$, counting only the output weight
$\boldsymbol{a} \in \mathbb{R}^N$ and the $L$ residual blocks
$(\boldsymbol{W}_\ell, \boldsymbol{b}_\ell) \in \mathbb{R}^{N \times N} \times \mathbb{R}^N$ when
the input matrix $\boldsymbol{V}$ is held fixed outside the trainable parameter set. -/
def resNetFixedInputParamCount (N L : ℕ) : ℕ := N + L * (N * N + N)

/-- Definitional unfolding of `resNetFixedInputParamCount`. -/
lemma resNetFixedInputParamCount_def (N L : ℕ) :
    resNetFixedInputParamCount N L = N + L * (N * N + N) := by rfl

/-- Exact $\mathbb{R}$-vector-space dimension of `ResNetParams d N L`:
$\dim_{\mathbb{R}} \mathrm{ResNetParams}(d, N, L) = N d + N + L(N^2 + N)$. -/
theorem finrank_resNetParams (d N L : ℕ) :
    Module.finrank ℝ (ResNetParams d N L) = resNetParamCount d N L := by
  rw [(resNetParamsTupleEquiv d N L).finrank_eq, Module.finrank_prod, Module.finrank_prod,
    Module.finrank_matrix, Module.finrank_fin_fun, Module.finrank_pi_fintype]
  simp only [Fintype.card_fin, Module.finrank_self, mul_one, Module.finrank_prod,
    Module.finrank_matrix, Module.finrank_fin_fun, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    resNetParamCount_def]
  ring

/-- Submodule of `ResNetParams d N L` with zero input matrix ($\boldsymbol{V} = 0$), isomorphic to
the tangent parameter space when $\boldsymbol{V}$ is frozen at a fixed padding matrix. -/
def resNetFixedInputSubmodule (d N L : ℕ) : Submodule ℝ (ResNetParams d N L) where
  carrier := {θ | θ.inputWeight = 0}
  add_mem' {a b} ha hb := by
    change (a + b).inputWeight = 0; rw [ResNetParams.add_inputWeight, ha, hb, add_zero]
  zero_mem' := rfl
  smul_mem' c {θ} hθ := by
    change (c • θ).inputWeight = 0; rw [ResNetParams.smul_inputWeight, hθ, smul_zero]

@[simp, grind =] lemma mem_resNetFixedInputSubmodule_iff {d N L : ℕ} {θ : ResNetParams d N L} :
    θ ∈ resNetFixedInputSubmodule d N L ↔ θ.inputWeight = 0 := by exact Iff.rfl

/-- Linear equivalence between `resNetFixedInputSubmodule d N L` and
$\mathbb{R}^N \times (\mathbb{R}^{N \times N} \times \mathbb{R}^N)^L$. -/
def resNetFixedInputSubmoduleEquiv (d N L : ℕ) :
    resNetFixedInputSubmodule d N L ≃ₗ[ℝ]
      (Fin N → ℝ) × (Fin L → Matrix (Fin N) (Fin N) ℝ × (Fin N → ℝ)) where
  toFun θ := (θ.1.outputWeight, fun ℓ ↦ (θ.1.hiddenWeight ℓ, θ.1.hiddenBias ℓ))
  invFun p := ⟨⟨0, fun ℓ ↦ (p.2 ℓ).1, fun ℓ ↦ (p.2 ℓ).2, p.1⟩, rfl⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv θ := Subtype.ext (ResNetParams.ext θ.2.symm rfl rfl rfl)
  right_inv _ := rfl

/-- The fixed-input parameter subspace `resNetFixedInputSubmodule d N L` has $\mathbb{R}$-dimension
`resNetFixedInputParamCount N L = N + L * (N * N + N)`, independent of $d$. -/
theorem finrank_resNetFixedInputSubmodule (d N L : ℕ) :
    Module.finrank ℝ (resNetFixedInputSubmodule d N L) = resNetFixedInputParamCount N L := by
  rw [(resNetFixedInputSubmoduleEquiv d N L).finrank_eq, Module.finrank_prod,
    Module.finrank_fin_fun, Module.finrank_pi_fintype]
  simp only [Module.finrank_prod, Module.finrank_matrix, Fintype.card_fin, Module.finrank_self,
    mul_one, Module.finrank_fin_fun, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    resNetFixedInputParamCount_def]

/-- Relation between full and fixed-input parameter counts: including $\boldsymbol{V} \in
\mathbb{R}^{N \times d}$ adds exactly $N d$ scalar parameters. -/
theorem resNetParamCount_eq_fixed_add (d N L : ℕ) :
    resNetParamCount d N L = resNetFixedInputParamCount N L + N * d := by
  rw [resNetParamCount_def, resNetFixedInputParamCount_def]; ring

/-- At input dimension $d = 0$, the full and fixed-input parameter counts coincide. -/
@[simp, grind =] lemma resNetParamCount_zero_dim (N L : ℕ) :
    resNetParamCount 0 N L = resNetFixedInputParamCount N L := by
  simp [resNetParamCount_eq_fixed_add]

/-- Section 4 primal fixed-input parameter count ($N = 50, L = 6$): $50 + 6(50^2 + 50) = 15350$. -/
theorem resNetFixedInputParamCount_primal_paper :
    resNetFixedInputParamCount 50 6 = 15350 := by norm_num [resNetFixedInputParamCount_def]

/-- Section 4 dual fixed-input parameter count ($N = 50, L = 2$): $50 + 2(50^2 + 50) = 5150$. -/
theorem resNetFixedInputParamCount_dual_paper :
    resNetFixedInputParamCount 50 2 = 5150 := by norm_num [resNetFixedInputParamCount_def]

/-- Exact 2D primal ResNet parameter count ($d = 2, N = 50, L = 6$) including $\boldsymbol{V}$. -/
theorem resNetParamCount_primal_2d : resNetParamCount 2 50 6 = 15450 := by
  norm_num [resNetParamCount_def]

/-- Exact 3D primal ResNet parameter count ($d = 3, N = 50, L = 6$) including $\boldsymbol{V}$. -/
theorem resNetParamCount_primal_3d : resNetParamCount 3 50 6 = 15500 := by
  norm_num [resNetParamCount_def]

/-- Exact 2D dual ResNet parameter count ($d = 2, N = 50, L = 2$) including $\boldsymbol{V}$. -/
theorem resNetParamCount_dual_2d : resNetParamCount 2 50 2 = 5250 := by
  norm_num [resNetParamCount_def]

/-- Exact 3D dual ResNet parameter count ($d = 3, N = 50, L = 2$) including $\boldsymbol{V}$. -/
theorem resNetParamCount_dual_3d : resNetParamCount 3 50 2 = 5300 := by
  norm_num [resNetParamCount_def]

/-- For every $d > 0$, `Module.finrank ℝ (ResNetParams d 50 6) = 15350 + 50 * d ≠ 15350`. -/
theorem finrank_resNetParams_primal_ne_15350 {d : ℕ} (hd : 0 < d) :
    Module.finrank ℝ (ResNetParams d 50 6) ≠ 15350 := by
  rw [finrank_resNetParams, resNetParamCount_eq_fixed_add, resNetFixedInputParamCount_primal_paper]
  omega

/-- For every $d > 0$, `Module.finrank ℝ (ResNetParams d 50 2) = 5150 + 50 * d ≠ 5150`. -/
theorem finrank_resNetParams_dual_ne_5150 {d : ℕ} (hd : 0 < d) :
    Module.finrank ℝ (ResNetParams d 50 2) ≠ 5150 := by
  rw [finrank_resNetParams, resNetParamCount_eq_fixed_add, resNetFixedInputParamCount_dual_paper]
  omega

/-! ### 4. Algorithm 2: ALDL Outer Iteration and Exponential Learning-Rate Schedule -/

/-- Joint outer-iteration state $(\boldsymbol{\theta}_k^v, \boldsymbol{\theta}_k^\mu, \beta_k)$ of
Algorithm 2 (ALDL). -/
@[ext]
structure ALDLState (d N_u L_u N_lam L_lam : ℕ) where
  /-- Primal network parameters $\boldsymbol{\theta}_k^v \in \mathrm{ResNetParams}(d, N_u,
  L_u)$. -/
  thetaPrimal : ResNetParams d N_u L_u
  /-- Dual network parameters $\boldsymbol{\theta}_k^\mu \in \mathrm{ResNetParams}(d, N_\lambda,
  L_\lambda)$. -/
  thetaDual : ResNetParams d N_lam L_lam
  /-- Current augmented-Lagrangian penalty parameter $\beta_k \in \mathbb{R}$. -/
  beta : ℝ

namespace ALDLState

variable {d N_u L_u N_lam L_lam : ℕ}

/-- Primal ResNet function $\phi^v_k = \phi^u(\cdot; \boldsymbol{\theta}_k^v)$. -/
def primalNet (σ : ℝ → ℝ) (s : ALDLState d N_u L_u N_lam L_lam) : EuclideanSpace ℝ (Fin d) → ℝ :=
  resNetEval σ s.thetaPrimal

/-- Definitional unfolding of `ALDLState.primalNet`. -/
lemma primalNet_def (σ : ℝ → ℝ) (s : ALDLState d N_u L_u N_lam L_lam) :
    s.primalNet σ = resNetEval σ s.thetaPrimal := by rfl

@[simp, grind =] lemma primalNet_apply (σ : ℝ → ℝ) (s : ALDLState d N_u L_u N_lam L_lam)
    (x : EuclideanSpace ℝ (Fin d)) : s.primalNet σ x = resNetEval σ s.thetaPrimal x := by rfl

/-- Dual ResNet function $\phi^\mu_k = \phi^\lambda(\cdot; \boldsymbol{\theta}_k^\mu)$. -/
def dualNet (σ : ℝ → ℝ) (s : ALDLState d N_u L_u N_lam L_lam) : EuclideanSpace ℝ (Fin d) → ℝ :=
  resNetEval σ s.thetaDual

/-- Definitional unfolding of `ALDLState.dualNet`. -/
lemma dualNet_def (σ : ℝ → ℝ) (s : ALDLState d N_u L_u N_lam L_lam) :
    s.dualNet σ = resNetEval σ s.thetaDual := by rfl

@[simp, grind =] lemma dualNet_apply (σ : ℝ → ℝ) (s : ALDLState d N_u L_u N_lam L_lam)
    (x : EuclideanSpace ℝ (Fin d)) : s.dualNet σ x = resNetEval σ s.thetaDual x := by rfl

end ALDLState

section ALDL

variable {d N_u L_u N_lam L_lam : ℕ}
variable
  (primalObj : ℝ → (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ)
  (dualObj :
    ℝ → (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ) →
      (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ)
  (innerPrimalStep :
    (ResNetParams d N_u L_u → ℝ) → ResNetParams d N_u L_u → ResNetParams d N_u L_u)
  (innerDualStep :
    (ResNetParams d N_lam L_lam → ℝ) → ResNetParams d N_lam L_lam → ResNetParams d N_lam L_lam)

/-- One outer iteration of Algorithm 2 (ALDL): updates `thetaDual` by `epochLam` inner steps on the
dual least-squares objective, then updates `thetaPrimal` by `epochU` inner steps on the primal
augmented Lagrangian objective at the updated dual network, then sets `beta' = α * beta`. -/
def aldlOuterStep (σ : ℝ → ℝ) (α : ℝ) (epochU epochLam : ℕ)
    (s : ALDLState d N_u L_u N_lam L_lam) : ALDLState d N_u L_u N_lam L_lam :=
  let thetaDualNext :=
    (innerDualStep fun θ_nu ↦
      dualObj s.beta (resNetEval σ θ_nu) (s.dualNet σ) (s.primalNet σ))^[epochLam] s.thetaDual
  let thetaPrimalNext :=
    (innerPrimalStep fun θ_u ↦
      primalObj s.beta (resNetEval σ θ_u) (resNetEval σ thetaDualNext))^[epochU] s.thetaPrimal
  { thetaPrimal := thetaPrimalNext, thetaDual := thetaDualNext, beta := α * s.beta }

/-- Definitional unfolding of `aldlOuterStep`. -/
lemma aldlOuterStep_def (σ : ℝ → ℝ) (α : ℝ) (epochU epochLam : ℕ)
    (s : ALDLState d N_u L_u N_lam L_lam) :
    aldlOuterStep primalObj dualObj innerPrimalStep innerDualStep σ α epochU epochLam s =
      let thetaDualNext :=
        (innerDualStep fun θ_nu ↦
          dualObj s.beta (resNetEval σ θ_nu) (s.dualNet σ) (s.primalNet σ))^[epochLam] s.thetaDual
      let thetaPrimalNext :=
        (innerPrimalStep fun θ_u ↦
          primalObj s.beta (resNetEval σ θ_u) (resNetEval σ thetaDualNext))^[epochU] s.thetaPrimal
      { thetaPrimal := thetaPrimalNext, thetaDual := thetaDualNext, beta := α * s.beta } := by rfl

@[simp, grind =] lemma aldlOuterStep_beta (σ : ℝ → ℝ) (α : ℝ) (epochU epochLam : ℕ)
    (s : ALDLState d N_u L_u N_lam L_lam) :
    (aldlOuterStep primalObj dualObj innerPrimalStep innerDualStep σ α epochU epochLam s).beta =
      α * s.beta := by rfl

@[simp, grind =] lemma aldlOuterStep_thetaDual (σ : ℝ → ℝ) (α : ℝ) (epochU epochLam : ℕ)
    (s : ALDLState d N_u L_u N_lam L_lam) :
    (aldlOuterStep primalObj dualObj innerPrimalStep innerDualStep σ α epochU
        epochLam s).thetaDual =
      (innerDualStep fun θ_nu ↦
        dualObj s.beta (resNetEval σ θ_nu) (s.dualNet σ) (s.primalNet σ))^[epochLam] s.thetaDual :=
  by rfl

/-- Multi-epoch outer rollout of Algorithm 2 (ALDL) starting from initial state `s₀` for `k` outer
iterations. -/
def aldlRollout (σ : ℝ → ℝ) (α : ℝ) (epochU epochLam : ℕ)
    (s₀ : ALDLState d N_u L_u N_lam L_lam) : ℕ → ALDLState d N_u L_u N_lam L_lam
  | 0 => s₀
  | k + 1 =>
      aldlOuterStep primalObj dualObj innerPrimalStep innerDualStep σ α epochU epochLam
        (aldlRollout σ α epochU epochLam s₀ k)

@[simp, grind =] lemma aldlRollout_zero (σ : ℝ → ℝ) (α : ℝ) (epochU epochLam : ℕ)
    (s₀ : ALDLState d N_u L_u N_lam L_lam) :
    aldlRollout primalObj dualObj innerPrimalStep innerDualStep σ α epochU epochLam s₀ 0 = s₀ := by
  rfl

@[simp, grind =] lemma aldlRollout_succ (σ : ℝ → ℝ) (α : ℝ) (epochU epochLam : ℕ)
    (s₀ : ALDLState d N_u L_u N_lam L_lam) (k : ℕ) :
    aldlRollout primalObj dualObj innerPrimalStep innerDualStep σ α epochU epochLam s₀ (k + 1) =
      aldlOuterStep primalObj dualObj innerPrimalStep innerDualStep σ α epochU epochLam
        (aldlRollout primalObj dualObj innerPrimalStep innerDualStep σ α epochU epochLam s₀ k) :=
  by rfl

/-- `aldlRollout` coincides with the $k$-fold iterate of `aldlOuterStep`. -/
theorem aldlRollout_eq_iterate (σ : ℝ → ℝ) (α : ℝ) (epochU epochLam : ℕ)
    (s₀ : ALDLState d N_u L_u N_lam L_lam) (k : ℕ) :
    aldlRollout primalObj dualObj innerPrimalStep innerDualStep σ α epochU epochLam s₀ k =
      (aldlOuterStep primalObj dualObj innerPrimalStep innerDualStep σ α epochU
        epochLam)^[k] s₀ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ← ih, aldlRollout_succ]

/-- Closed-form penalty schedule along an ALDL rollout: after $k$ outer iterations from `s₀`, the
penalty parameter equals $\alpha^k \beta_0$ (`s₀.beta = β₀`). -/
@[simp, grind =] theorem aldlRollout_beta (σ : ℝ → ℝ) (α : ℝ) (epochU epochLam : ℕ)
    (s₀ : ALDLState d N_u L_u N_lam L_lam) (k : ℕ) :
    (aldlRollout primalObj dualObj innerPrimalStep innerDualStep σ α epochU epochLam s₀ k).beta =
      α ^ k * s₀.beta := by
  induction k with
  | zero => simp
  | succ k ih => rw [aldlRollout_succ, aldlOuterStep_beta, ih, pow_succ']; ring

/-- Strict positivity $\beta_k = \alpha^k \beta_0 > 0$ whenever $\alpha > 0$ and $\beta_0 > 0$. -/
theorem aldlRollout_beta_pos (σ : ℝ → ℝ) {α : ℝ} (hα : 0 < α) (epochU epochLam : ℕ)
    {s₀ : ALDLState d N_u L_u N_lam L_lam} (hβ : 0 < s₀.beta) (k : ℕ) :
    0 < (aldlRollout primalObj dualObj innerPrimalStep innerDualStep σ α epochU epochLam
      s₀ k).beta := by
  rw [aldlRollout_beta]; positivity

/-- Monotonicity of $k \mapsto \beta_k$ for $\alpha \ge 1$ and $\beta_0 \ge 0$. -/
theorem monotone_aldlRollout_beta (σ : ℝ → ℝ) {α : ℝ} (hα : 1 ≤ α) (epochU epochLam : ℕ)
    {s₀ : ALDLState d N_u L_u N_lam L_lam} (hβ : 0 ≤ s₀.beta) :
    Monotone (fun k ↦ (aldlRollout primalObj dualObj innerPrimalStep innerDualStep σ α epochU
      epochLam s₀ k).beta) := fun _ _ hmn ↦ by
  simp only [aldlRollout_beta]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hα hmn) hβ

/-- Strict monotonicity of $k \mapsto \beta_k$ for $\alpha > 1$ and $\beta_0 > 0$. -/
theorem strictMono_aldlRollout_beta (σ : ℝ → ℝ) {α : ℝ} (hα : 1 < α) (epochU epochLam : ℕ)
    {s₀ : ALDLState d N_u L_u N_lam L_lam} (hβ : 0 < s₀.beta) :
    StrictMono (fun k ↦ (aldlRollout primalObj dualObj innerPrimalStep innerDualStep σ α epochU
      epochLam s₀ k).beta) := fun _ _ hmn ↦ by
  simp only [aldlRollout_beta]
  exact mul_lt_mul_of_pos_right (pow_lt_pow_right₀ hα hmn) hβ

/-- Under ReLU-squared activation, both primal and dual networks at every ALDL epoch are $C^1$. -/
theorem contDiff_one_aldlRollout_nets_reluSq (α : ℝ) (epochU epochLam : ℕ)
    (s₀ : ALDLState d N_u L_u N_lam L_lam) (k : ℕ) :
    ContDiff ℝ 1 ((aldlRollout primalObj dualObj innerPrimalStep innerDualStep reluSq α epochU
        epochLam s₀ k).primalNet reluSq) ∧
      ContDiff ℝ 1 ((aldlRollout primalObj dualObj innerPrimalStep innerDualStep reluSq α epochU
        epochLam s₀ k).dualNet reluSq) :=
  ⟨contDiff_one_resNetEval_reluSq _, contDiff_one_resNetEval_reluSq _⟩

end ALDL

/-- Exponentially decaying learning-rate schedule $\eta_k = \eta_0 \gamma^k$ used in Section 4. -/
def expDecayLR (η₀ γ : ℝ) (k : ℕ) : ℝ := η₀ * γ ^ k

/-- Definitional unfolding of `expDecayLR`. -/
lemma expDecayLR_def (η₀ γ : ℝ) (k : ℕ) : expDecayLR η₀ γ k = η₀ * γ ^ k := by rfl

@[simp, grind =] lemma expDecayLR_zero (η₀ γ : ℝ) : expDecayLR η₀ γ 0 = η₀ := by
  simp [expDecayLR_def]

/-- One-step multiplicative recursion `expDecayLR η₀ γ (k + 1) = expDecayLR η₀ γ k * γ`. -/
lemma expDecayLR_succ (η₀ γ : ℝ) (k : ℕ) :
    expDecayLR η₀ γ (k + 1) = expDecayLR η₀ γ k * γ := by
  rw [expDecayLR_def, expDecayLR_def, pow_succ]; ring

/-- Strict positivity of `expDecayLR η₀ γ k` for $\eta_0 > 0$ and $\gamma > 0$. -/
theorem expDecayLR_pos {η₀ γ : ℝ} (hη : 0 < η₀) (hγ : 0 < γ) (k : ℕ) : 0 < expDecayLR η₀ γ k := by
  rw [expDecayLR_def]; positivity

/-- Weak antitone decay of `expDecayLR η₀ γ` for $\eta_0 \ge 0$ and $0 \le \gamma \le 1$. -/
theorem antitone_expDecayLR {η₀ γ : ℝ} (hη : 0 ≤ η₀) (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) :
    Antitone (expDecayLR η₀ γ) := fun _ _ hmn ↦
  mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hγ₀ hγ₁ hmn) hη

/-- Strict antitone decay (`StrictAnti`) of `expDecayLR η₀ γ` for $\eta_0 > 0$ and
$0 < \gamma < 1$. -/
theorem strictAnti_expDecayLR {η₀ γ : ℝ} (hη : 0 < η₀) (hγ₀ : 0 < γ) (hγ₁ : γ < 1) :
    StrictAnti (expDecayLR η₀ γ) := fun _ _ hmn ↦
  mul_lt_mul_of_pos_left (pow_lt_pow_right_of_lt_one₀ hγ₀ hγ₁ hmn) hη

/-- Asymptotic convergence $\eta_k \to 0$ as $k \to \infty$ whenever $|\gamma| < 1$. -/
theorem tendsto_expDecayLR_atTop_zero (η₀ : ℝ) {γ : ℝ} (hγ : |γ| < 1) :
    Tendsto (expDecayLR η₀ γ) atTop (𝓝 0) := by
  rw [show expDecayLR η₀ γ = fun k ↦ η₀ * γ ^ k from rfl]
  simpa using (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hγ).const_mul η₀

/-- Calibrated horizon identity: for $\gamma = r^{1 / K}$ ($r \ge 0$, $K \ne 0$),
$\eta_K = \eta_0 r$. -/
theorem expDecayLR_rpow_inv (η₀ : ℝ) {r : ℝ} (hr : 0 ≤ r) {K : ℕ} (hK : K ≠ 0) :
    expDecayLR η₀ (r ^ ((1 : ℝ) / K)) K = η₀ * r := by
  rw [expDecayLR_def, ← Real.rpow_natCast, ← Real.rpow_mul hr,
    one_div_mul_cancel (Nat.cast_ne_zero.mpr hK), Real.rpow_one]

/-- Exact Section 4 calibration: at step $50000$ under decay $0.01^{1 / 50000}$,
$\eta_{50000} = \eta_0 / 100$. -/
theorem expDecayLR_paper_horizon (η₀ : ℝ) :
    expDecayLR η₀ ((1 / 100 : ℝ) ^ ((1 : ℝ) / 50000)) 50000 = η₀ / 100 := by
  simpa [div_eq_mul_inv] using
    expDecayLR_rpow_inv η₀ (r := 1 / 100) (by norm_num) (K := 50000) (by norm_num)

/-- For any $\eta_0 > 0$, the Section 4 schedule with factor $0.01^{1 / 50000}$ is strictly
decreasing. -/
theorem strictAnti_expDecayLR_paper {η₀ : ℝ} (hη : 0 < η₀) :
    StrictAnti (expDecayLR η₀ ((1 / 100 : ℝ) ^ ((1 : ℝ) / 50000))) :=
  strictAnti_expDecayLR hη (Real.rpow_pos_of_pos (by norm_num) _)
    (Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num))

/-! ### 5. Simultaneous Stochastic Gradient Descent Ascent (SGDA) Comparison -/

section SGDA

variable {d N_u L_u N_lam L_lam : ℕ}
variable
  (lagObj : ℝ → (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ)
  (descentStep :
    (ResNetParams d N_u L_u → ℝ) → ResNetParams d N_u L_u → ResNetParams d N_u L_u)
  (ascentStep :
    (ResNetParams d N_lam L_lam → ℝ) → ResNetParams d N_lam L_lam → ResNetParams d N_lam L_lam)

/-- Simultaneous SGDA minimax update (Remark 3.1): updates primal parameters by
descent on `θ_u ↦ lagObj s.beta (resNetEval σ θ_u) (s.dualNet σ)` and dual parameters
simultaneously by ascent on `θ_μ ↦ lagObj s.beta (s.primalNet σ) (resNetEval σ θ_μ)` at the
pre-step primal network, keeping `s.beta` fixed. -/
def sgdaStep (σ : ℝ → ℝ) (s : ALDLState d N_u L_u N_lam L_lam) :
    ALDLState d N_u L_u N_lam L_lam where
  thetaPrimal :=
    descentStep (fun θ_u ↦ lagObj s.beta (resNetEval σ θ_u) (s.dualNet σ)) s.thetaPrimal
  thetaDual :=
    ascentStep (fun θ_μ ↦ lagObj s.beta (s.primalNet σ) (resNetEval σ θ_μ)) s.thetaDual
  beta := s.beta

/-- Definitional unfolding of `sgdaStep`. -/
lemma sgdaStep_def (σ : ℝ → ℝ) (s : ALDLState d N_u L_u N_lam L_lam) :
    sgdaStep lagObj descentStep ascentStep σ s =
      { thetaPrimal :=
          descentStep (fun θ_u ↦ lagObj s.beta (resNetEval σ θ_u) (s.dualNet σ)) s.thetaPrimal
        thetaDual :=
          ascentStep (fun θ_μ ↦ lagObj s.beta (s.primalNet σ) (resNetEval σ θ_μ)) s.thetaDual
        beta := s.beta } := by rfl

@[simp, grind =] lemma sgdaStep_beta (σ : ℝ → ℝ) (s : ALDLState d N_u L_u N_lam L_lam) :
    (sgdaStep lagObj descentStep ascentStep σ s).beta = s.beta := by rfl

/-- Multi-step rollout of the direct minimax SGDA scheme from initial state `s₀`. -/
def sgdaRollout (σ : ℝ → ℝ) (s₀ : ALDLState d N_u L_u N_lam L_lam) :
    ℕ → ALDLState d N_u L_u N_lam L_lam
  | 0 => s₀
  | k + 1 => sgdaStep lagObj descentStep ascentStep σ (sgdaRollout σ s₀ k)

@[simp, grind =] lemma sgdaRollout_zero (σ : ℝ → ℝ) (s₀ : ALDLState d N_u L_u N_lam L_lam) :
    sgdaRollout lagObj descentStep ascentStep σ s₀ 0 = s₀ := by rfl

@[simp, grind =] lemma sgdaRollout_succ (σ : ℝ → ℝ) (s₀ : ALDLState d N_u L_u N_lam L_lam)
    (k : ℕ) :
    sgdaRollout lagObj descentStep ascentStep σ s₀ (k + 1) =
      sgdaStep lagObj descentStep ascentStep σ (sgdaRollout lagObj descentStep ascentStep σ s₀ k) :=
  by rfl

/-- Penalty parameter invariance along an SGDA minimax rollout: `(sgdaRollout ... s₀ k).beta =
s₀.beta` for every iteration `k`. -/
@[simp, grind =] theorem sgdaRollout_beta (σ : ℝ → ℝ) (s₀ : ALDLState d N_u L_u N_lam L_lam)
    (k : ℕ) :
    (sgdaRollout lagObj descentStep ascentStep σ s₀ k).beta = s₀.beta := by
  induction k with
  | zero => rfl
  | succ k ih => rw [sgdaRollout_succ, sgdaStep_beta, ih]

end SGDA

end Papers.arxiv_2106_14348
