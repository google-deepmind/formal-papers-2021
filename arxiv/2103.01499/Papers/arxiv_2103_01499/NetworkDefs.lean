module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tolga Ergen, Arda Sahiner, Batu Ozturkler,
   John Pauly, Morteza Mardani, Mert Pilanci, "Demystifying Batch Normalization in ReLU
   Networks: Equivalent Convex Optimization Models and Implicit Regularization",
   arXiv:2103.01499 (v1), https://arxiv.org/abs/2103.01499. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_01499.Defs

/-!
# Network Architectures, Primal-Scaled-Dual Objectives, and One-Hot Labels

Parameter spaces, forward evaluation maps, weight-decay regularized primal objectives, unit-circle
scaled objectives, and dual optimization formulations for two-layer and arbitrary-depth `L`-layer
ReLU neural networks with Batch Normalization (scalar and vector outputs).

## Main declarations

- **Layer and stack carriers**: `HiddenBNLayer`, `HiddenBNLayer.IsUnitBN`, `HiddenBNLayer.forward`,
  `HiddenBNLayer.regSq`, `PrefixBNStack`, `PrefixBNStack.eval`, `PrefixBNStack.regSq`.
- **Scalar-output BN networks**: `DeepScalarParams`, `TwoLayerScalarParams`, `mkTwoLayerScalar`,
  `deepScalarPrimalObj`, `deepScalarEffRegObj`, `deepScalarScaledObj`, `deepScalarPrimalVal`,
  `deepScalarScaledVal`, `scalarDualObj`, `IsDeepScalarDualFeasible`,
  `IsTwoLayerScalarDualFeasible`, `deepScalarDualVal`.
- **Vector-output BN networks and one-hot labels**: `DeepVectorParams`, `TwoLayerVectorParams`,
  `mkTwoLayerVector`, `deepVectorPrimalObj`, `deepVectorScaledObj`, `deepVectorPrimalVal`,
  `deepVectorScaledVal`, `vectorDualObj`, `IsDeepVectorDualFeasible`, `deepVectorDualVal`,
  `IsOneHotMatrix`.

## Source correspondence

Corresponds to `iclr2022_conference.tex` (`arXiv:2103.01499v3`):
- Generic `L`-layer architecture (`iclr2022_conference.tex:373-382`, `\label{eq:generic_primal}`).
- Scalar-output primal, scaled, and dual problems (`iclr2022_conference.tex:405-441`,
  `\label{eq:overview_primal}`, `\label{eq:overview_primal_scaled}`, `\label{eq:dual_overview}`,
  `\label{eq:twolayer_primal_scaled}`, `\label{eq:twolayer_dual}`).
- Vector-output primal, scaled, dual, and one-hot labels (`iclr2022_conference.tex:498-539`,
  `\label{eq:twolayer_vector_primal}`, `\label{eq:twolayer_vector_primal_scaled}`,
  `\label{eq:twolayer_vector_dual}`).

## Formalization notes

None in this module; see `README.md#formalization-notes` for downstream statement repairs.
-/

public section

noncomputable section

namespace Papers.arxiv_2103_01499

open Matrix NeuralNetwork
open scoped InnerProductSpace Matrix.Norms.Frobenius

/-! ### 1. Hidden BN-ReLU Layers and Multi-Layer Prefix Stacks -/

/-- Trainable parameters `(W, γ, α)` of a single hidden BN-ReLU layer mapping `ℝ^{mIn}` to
`ℝ^{mOut}`. -/
@[ext]
structure HiddenBNLayer (mIn mOut : ℕ) where
  /-- Layer weight matrix `W ∈ ℝ^{mIn × mOut}`. -/
  W : Matrix (Fin mIn) (Fin mOut) ℝ
  /-- Per-neuron BN scale vector `γ ∈ ℝ^{mOut}`. -/
  γ : Fin mOut → ℝ
  /-- Per-neuron BN shift vector `α ∈ ℝ^{mOut}`. -/
  α : Fin mOut → ℝ

/-- Unit-circle normalization condition `γ_j² + α_j² = 1` for all `j`. -/
def HiddenBNLayer.IsUnitBN {mIn mOut : ℕ} (L : HiddenBNLayer mIn mOut) : Prop :=
  ∀ j : Fin mOut, L.γ j ^ 2 + L.α j ^ 2 = 1

@[simp]
lemma HiddenBNLayer.isUnitBN_iff {mIn mOut : ℕ} (L : HiddenBNLayer mIn mOut) :
    L.IsUnitBN ↔ ∀ j : Fin mOut, L.γ j ^ 2 + L.α j ^ 2 = 1 := by rfl

/-- Forward activation map `A ↦ (BN_{γ,α}(A W))_+` of a single hidden BN-ReLU layer. -/
def HiddenBNLayer.forward {n mIn mOut : ℕ} (L : HiddenBNLayer mIn mOut)
    (A : Matrix (Fin n) (Fin mIn) ℝ) : Matrix (Fin n) (Fin mOut) ℝ :=
  reluMat (batchNormMat (A * L.W) L.γ L.α)

lemma HiddenBNLayer.forward_def {n mIn mOut : ℕ} (L : HiddenBNLayer mIn mOut)
    (A : Matrix (Fin n) (Fin mIn) ℝ) :
    L.forward A = reluMat (batchNormMat (A * L.W) L.γ L.α) := by rfl

@[simp]
lemma colVec_hiddenBNLayer_forward {n mIn mOut : ℕ} (L : HiddenBNLayer mIn mOut)
    (A : Matrix (Fin n) (Fin mIn) ℝ) (j : Fin mOut) :
    colVec (L.forward A) j =
      reluVec (batchNormVec (A.toEuclideanLin (colVec L.W j)) (L.γ j) (L.α j)) := by
  have hcol : colVec (A * L.W) j = A.toEuclideanLin (colVec L.W j) := by
    ext i
    simp [Matrix.toEuclideanLin, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  simp [HiddenBNLayer.forward, hcol]

/-- Squared Euclidean + Frobenius regularization energy `‖γ‖₂² + ‖α‖₂² + ‖W‖_F²` of a hidden
layer. -/
def HiddenBNLayer.regSq {mIn mOut : ℕ} (L : HiddenBNLayer mIn mOut) : ℝ :=
  (∑ j : Fin mOut, (L.γ j ^ 2 + L.α j ^ 2)) + ‖L.W‖ ^ 2

lemma HiddenBNLayer.regSq_def {mIn mOut : ℕ} (L : HiddenBNLayer mIn mOut) :
    L.regSq = (∑ j : Fin mOut, (L.γ j ^ 2 + L.α j ^ 2)) + ‖L.W‖ ^ 2 := by rfl

lemma HiddenBNLayer.regSq_nonneg {mIn mOut : ℕ} (L : HiddenBNLayer mIn mOut) : 0 ≤ L.regSq :=
  add_nonneg (Finset.sum_nonneg fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)

/-- Prefix stack of the first `L - 2` hidden BN-ReLU layers, mapping input dimension `d` through
intermediate widths `ms` to penultimate input width `mPrev` (`nil` corresponds to `L = 2`). -/
inductive PrefixBNStack : ℕ → List ℕ → ℕ → Type
  /-- Empty prefix (`L = 2`): `A^{(0)} = X` feeds directly into the last hidden BN-ReLU layer. -/
  | nil {d : ℕ} : PrefixBNStack d [] d
  /-- Prepend an initial hidden BN-ReLU layer `ℝ^d → ℝ^{m₁}` before a prefix stack. -/
  | cons {d m₁ mPrev : ℕ} {ms : List ℕ}
      (head : HiddenBNLayer d m₁) (tail : PrefixBNStack m₁ ms mPrev) :
      PrefixBNStack d (m₁ :: ms) mPrev

/-- Penultimate activation matrix `A^{(L-2)} ∈ ℝ^{n × mPrev}` produced by a `PrefixBNStack`. -/
def PrefixBNStack.eval {n d mPrev : ℕ} {ms : List ℕ} (P : PrefixBNStack d ms mPrev)
    (X : Matrix (Fin n) (Fin d) ℝ) : Matrix (Fin n) (Fin mPrev) ℝ :=
  match P with
  | .nil => X
  | .cons head tail => tail.eval (head.forward X)

@[simp]
lemma PrefixBNStack.eval_nil {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) :
    (PrefixBNStack.nil : PrefixBNStack d [] d).eval X = X := by rfl

@[simp]
lemma PrefixBNStack.eval_cons {n d m₁ mPrev : ℕ} {ms : List ℕ}
    (head : HiddenBNLayer d m₁) (tail : PrefixBNStack m₁ ms mPrev)
    (X : Matrix (Fin n) (Fin d) ℝ) :
    (PrefixBNStack.cons head tail).eval X = tail.eval (head.forward X) := by rfl

/-- Total squared regularization energy across all layers `1, …, L - 2` in a `PrefixBNStack`. -/
def PrefixBNStack.regSq {d mPrev : ℕ} {ms : List ℕ} (P : PrefixBNStack d ms mPrev) : ℝ :=
  match P with
  | .nil => 0
  | .cons head tail => head.regSq + tail.regSq

@[simp]
lemma PrefixBNStack.regSq_nil {d : ℕ} :
    (PrefixBNStack.nil : PrefixBNStack d [] d).regSq = 0 := by rfl

@[simp]
lemma PrefixBNStack.regSq_cons {d m₁ mPrev : ℕ} {ms : List ℕ}
    (head : HiddenBNLayer d m₁) (tail : PrefixBNStack m₁ ms mPrev) :
    (PrefixBNStack.cons head tail).regSq = head.regSq + tail.regSq := by rfl

lemma PrefixBNStack.regSq_nonneg {d mPrev : ℕ} {ms : List ℕ} (P : PrefixBNStack d ms mPrev) :
    0 ≤ P.regSq := by
  induction P with
  | nil => simp
  | cons head _ ih => exact add_nonneg head.regSq_nonneg ih

/-! ### 2. Scalar-Output Deep and Two-Layer BN Formulations -/

/-- Parameters of an `L`-layer scalar-output BN ReLU network (`L = ms.length + 2 ≥ 2`). -/
@[ext]
structure DeepScalarParams (d : ℕ) (ms : List ℕ) (mPrev mLast : ℕ) where
  /-- Prefix hidden layers `1, …, L - 2` producing `A^{(L-2)} ∈ ℝ^{n × mPrev}`. -/
  prefixLayers : PrefixBNStack d ms mPrev
  /-- Final hidden BN-ReLU layer `L - 1` mapping `ℝ^{mPrev} → ℝ^{mLast}`. -/
  lastHidden : HiddenBNLayer mPrev mLast
  /-- Scalar output weight vector `w^{(L)} ∈ ℝ^{mLast}`. -/
  wOut : Fin mLast → ℝ

/-- Forward prediction vector `f_{θ,L}(X) ∈ ℝⁿ` of a deep scalar-output BN ReLU network. -/
def DeepScalarParams.forward {n d mPrev mLast : ℕ} {ms : List ℕ}
    (θ : DeepScalarParams d ms mPrev mLast) (X : Matrix (Fin n) (Fin d) ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  let A := θ.lastHidden.forward (θ.prefixLayers.eval X)
  ∑ j : Fin mLast, θ.wOut j • colVec A j

lemma DeepScalarParams.forward_def {n d mPrev mLast : ℕ} {ms : List ℕ}
    (θ : DeepScalarParams d ms mPrev mLast) (X : Matrix (Fin n) (Fin d) ℝ) :
    θ.forward X = ∑ j : Fin mLast,
      θ.wOut j • colVec (θ.lastHidden.forward (θ.prefixLayers.eval X)) j := by rfl

/-- Unscaled weight-decay primal objective (`eq:overview_primal`) for an `L`-layer scalar BN ReLU
network. -/
def deepScalarPrimalObj {n d mPrev mLast : ℕ} {ms : List ℕ}
    (X : Matrix (Fin n) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin n)) (β : ℝ)
    (θ : DeepScalarParams d ms mPrev mLast) : ℝ :=
  (1 / 2 : ℝ) * ‖θ.forward X - y‖ ^ 2 +
    (β / 2) * (θ.prefixLayers.regSq + θ.lastHidden.regSq + ∑ j : Fin mLast, θ.wOut j ^ 2)

lemma deepScalarPrimalObj_def {n d mPrev mLast : ℕ} {ms : List ℕ}
    (X : Matrix (Fin n) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin n)) (β : ℝ)
    (θ : DeepScalarParams d ms mPrev mLast) :
    deepScalarPrimalObj X y β θ = (1 / 2 : ℝ) * ‖θ.forward X - y‖ ^ 2 +
      (β / 2) * (θ.prefixLayers.regSq + θ.lastHidden.regSq + ∑ j : Fin mLast, θ.wOut j ^ 2) := by
  rfl

/-- Effective-regularization intermediate objective (`eq:overview_primal_v2`), retaining only the
final BN scale/shift and output weight penalties. -/
def deepScalarEffRegObj {n d mPrev mLast : ℕ} {ms : List ℕ}
    (X : Matrix (Fin n) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin n)) (β : ℝ)
    (θ : DeepScalarParams d ms mPrev mLast) : ℝ :=
  (1 / 2 : ℝ) * ‖θ.forward X - y‖ ^ 2 +
    (β / 2) * ∑ j : Fin mLast, (θ.lastHidden.γ j ^ 2 + θ.lastHidden.α j ^ 2 + θ.wOut j ^ 2)

lemma deepScalarEffRegObj_def {n d mPrev mLast : ℕ} {ms : List ℕ}
    (X : Matrix (Fin n) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin n)) (β : ℝ)
    (θ : DeepScalarParams d ms mPrev mLast) :
    deepScalarEffRegObj X y β θ = (1 / 2 : ℝ) * ‖θ.forward X - y‖ ^ 2 +
      (β / 2) * ∑ j : Fin mLast,
        (θ.lastHidden.γ j ^ 2 + θ.lastHidden.α j ^ 2 + θ.wOut j ^ 2) := by rfl

/-- Scaled `ℓ₁`-regularized primal objective (`eq:overview_primal_scaled`). -/
def deepScalarScaledObj {n d mPrev mLast : ℕ} {ms : List ℕ}
    (X : Matrix (Fin n) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin n)) (β : ℝ)
    (θ : DeepScalarParams d ms mPrev mLast) : ℝ :=
  (1 / 2 : ℝ) * ‖θ.forward X - y‖ ^ 2 + β * ∑ j : Fin mLast, |θ.wOut j|

lemma deepScalarScaledObj_def {n d mPrev mLast : ℕ} {ms : List ℕ}
    (X : Matrix (Fin n) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin n)) (β : ℝ)
    (θ : DeepScalarParams d ms mPrev mLast) :
    deepScalarScaledObj X y β θ =
      (1 / 2 : ℝ) * ‖θ.forward X - y‖ ^ 2 + β * ∑ j : Fin mLast, |θ.wOut j| := by rfl

/-- Optimal value `p_L^*` of the unscaled deep scalar BN problem (`eq:overview_primal`). -/
def deepScalarPrimalVal {n d mPrev mLast : ℕ} (ms : List ℕ)
    (X : Matrix (Fin n) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin n)) (β : ℝ) : ℝ :=
  ⨅ θ : DeepScalarParams d ms mPrev mLast, deepScalarPrimalObj X y β θ

lemma deepScalarPrimalVal_def {n d mPrev mLast : ℕ} (ms : List ℕ)
    (X : Matrix (Fin n) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin n)) (β : ℝ) :
    deepScalarPrimalVal (mPrev := mPrev) (mLast := mLast) ms X y β =
      ⨅ θ : DeepScalarParams d ms mPrev mLast, deepScalarPrimalObj X y β θ := by rfl

/-- Optimal value of the scaled deep scalar BN problem (`eq:overview_primal_scaled`) over `Θ_s`. -/
def deepScalarScaledVal {n d mPrev mLast : ℕ} (ms : List ℕ)
    (X : Matrix (Fin n) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin n)) (β : ℝ) : ℝ :=
  sInf {val : ℝ | ∃ θ : DeepScalarParams d ms mPrev mLast,
    θ.lastHidden.IsUnitBN ∧ val = deepScalarScaledObj X y β θ}

lemma deepScalarScaledVal_def {n d mPrev mLast : ℕ} (ms : List ℕ)
    (X : Matrix (Fin n) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin n)) (β : ℝ) :
    deepScalarScaledVal (mPrev := mPrev) (mLast := mLast) ms X y β =
      sInf {val : ℝ | ∃ θ : DeepScalarParams d ms mPrev mLast,
        θ.lastHidden.IsUnitBN ∧ val = deepScalarScaledObj X y β θ} := by rfl

/-- Dual quadratic objective `-(1/2) ‖v - y‖₂² + (1/2) ‖y‖₂²`. -/
def scalarDualObj {n : ℕ} (y v : EuclideanSpace ℝ (Fin n)) : ℝ :=
  -(1 / 2 : ℝ) * ‖v - y‖ ^ 2 + (1 / 2 : ℝ) * ‖y‖ ^ 2

lemma scalarDualObj_def {n : ℕ} (y v : EuclideanSpace ℝ (Fin n)) :
    scalarDualObj y v = -(1 / 2 : ℝ) * ‖v - y‖ ^ 2 + (1 / 2 : ℝ) * ‖y‖ ^ 2 := by rfl

/-- Dual feasibility predicate for `eq:dual_overview`. -/
def IsDeepScalarDualFeasible {n d mPrev : ℕ} (ms : List ℕ)
    (X : Matrix (Fin n) (Fin d) ℝ) (β : ℝ) (v : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ (P : PrefixBNStack d ms mPrev) (w : EuclideanSpace ℝ (Fin mPrev)) (γ α : ℝ),
    γ ^ 2 + α ^ 2 = 1 →
      |⟪v, reluVec (batchNormVec ((P.eval X).toEuclideanLin w) γ α)⟫_ℝ| ≤ β

lemma isDeepScalarDualFeasible_def {n d mPrev : ℕ} (ms : List ℕ)
    (X : Matrix (Fin n) (Fin d) ℝ) (β : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    IsDeepScalarDualFeasible (mPrev := mPrev) ms X β v ↔
      ∀ (P : PrefixBNStack d ms mPrev) (w : EuclideanSpace ℝ (Fin mPrev)) (γ α : ℝ),
        γ ^ 2 + α ^ 2 = 1 →
          |⟪v, reluVec (batchNormVec ((P.eval X).toEuclideanLin w) γ α)⟫_ℝ| ≤ β := by rfl

/-- Dual optimal value `d_L^*` of `eq:dual_overview`. -/
def deepScalarDualVal {n d mPrev : ℕ} (ms : List ℕ)
    (X : Matrix (Fin n) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin n)) (β : ℝ) : ℝ :=
  sSup {val : ℝ | ∃ v : EuclideanSpace ℝ (Fin n),
    IsDeepScalarDualFeasible (mPrev := mPrev) ms X β v ∧ val = scalarDualObj y v}

lemma deepScalarDualVal_def {n d mPrev : ℕ} (ms : List ℕ)
    (X : Matrix (Fin n) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin n)) (β : ℝ) :
    deepScalarDualVal (mPrev := mPrev) ms X y β =
      sSup {val : ℝ | ∃ v : EuclideanSpace ℝ (Fin n),
        IsDeepScalarDualFeasible (mPrev := mPrev) ms X β v ∧ val = scalarDualObj y v} := by rfl

/-- Two-layer scalar BN ReLU network parameters (`ms = []`, `L = 2`). -/
abbrev TwoLayerScalarParams (d m₁ : ℕ) := DeepScalarParams d [] d m₁

/-- Constructor for two-layer scalar BN ReLU network parameters. -/
def mkTwoLayerScalar {d m₁ : ℕ} (W₁ : Matrix (Fin d) (Fin m₁) ℝ) (γ α w₂ : Fin m₁ → ℝ) :
    TwoLayerScalarParams d m₁ :=
  ⟨.nil, ⟨W₁, γ, α⟩, w₂⟩

@[simp]
lemma mkTwoLayerScalar_lastHidden {d m₁ : ℕ} (W₁ : Matrix (Fin d) (Fin m₁) ℝ)
    (γ α w₂ : Fin m₁ → ℝ) :
    (mkTwoLayerScalar W₁ γ α w₂).lastHidden = ⟨W₁, γ, α⟩ := by rfl

@[simp]
lemma mkTwoLayerScalar_wOut {d m₁ : ℕ} (W₁ : Matrix (Fin d) (Fin m₁) ℝ) (γ α w₂ : Fin m₁ → ℝ) :
    (mkTwoLayerScalar W₁ γ α w₂).wOut = w₂ := by rfl

/-- Two-layer scalar dual feasibility (`eq:twolayer_dual`). -/
def IsTwoLayerScalarDualFeasible {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (β : ℝ)
    (v : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ (w : EuclideanSpace ℝ (Fin d)) (γ α : ℝ), γ ^ 2 + α ^ 2 = 1 →
    |⟪v, reluVec (batchNormVec (X.toEuclideanLin w) γ α)⟫_ℝ| ≤ β

lemma isTwoLayerScalarDualFeasible_def {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (β : ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    IsTwoLayerScalarDualFeasible X β v ↔
      ∀ (w : EuclideanSpace ℝ (Fin d)) (γ α : ℝ), γ ^ 2 + α ^ 2 = 1 →
        |⟪v, reluVec (batchNormVec (X.toEuclideanLin w) γ α)⟫_ℝ| ≤ β := by rfl

/-- Equivalence between `IsDeepScalarDualFeasible []` and `IsTwoLayerScalarDualFeasible`. -/
@[simp]
lemma isDeepScalarDualFeasible_nil_iff {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (β : ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    IsDeepScalarDualFeasible (mPrev := d) [] X β v ↔ IsTwoLayerScalarDualFeasible X β v := by
  constructor
  · intro h w γ α hunit
    exact h .nil w γ α hunit
  · intro h P w γ α hunit
    cases P
    exact h w γ α hunit

/-! ### 3. Vector-Output Deep and Two-Layer BN Formulations and One-Hot Labels -/

/-- Parameters of an `L`-layer vector-output BN ReLU network (`C` output classes). -/
@[ext]
structure DeepVectorParams (d : ℕ) (ms : List ℕ) (mPrev mLast C : ℕ) where
  /-- Prefix hidden layers `1, …, L - 2` producing `A^{(L-2)} ∈ ℝ^{n × mPrev}`. -/
  prefixLayers : PrefixBNStack d ms mPrev
  /-- Final hidden BN-ReLU layer `L - 1` mapping `ℝ^{mPrev} → ℝ^{mLast}`. -/
  lastHidden : HiddenBNLayer mPrev mLast
  /-- Output weight rows `w_j^{(L)} ∈ ℝ^C` for each neuron `j ∈ [mLast]`. -/
  wOut : Fin mLast → EuclideanSpace ℝ (Fin C)

/-- Forward prediction matrix `f_{θ,L}(X) ∈ ℝ^{n×C}` of a deep vector-output BN ReLU network. -/
def DeepVectorParams.forward {n d mPrev mLast C : ℕ} {ms : List ℕ}
    (θ : DeepVectorParams d ms mPrev mLast C) (X : Matrix (Fin n) (Fin d) ℝ) :
    Matrix (Fin n) (Fin C) ℝ :=
  let A := θ.lastHidden.forward (θ.prefixLayers.eval X)
  ∑ j : Fin mLast, Matrix.vecMulVec (fun i ↦ A i j) (fun c ↦ (θ.wOut j).ofLp c)

lemma DeepVectorParams.forward_def {n d mPrev mLast C : ℕ} {ms : List ℕ}
    (θ : DeepVectorParams d ms mPrev mLast C) (X : Matrix (Fin n) (Fin d) ℝ) :
    θ.forward X = ∑ j : Fin mLast,
      Matrix.vecMulVec (fun i ↦ (θ.lastHidden.forward (θ.prefixLayers.eval X)) i j)
        (fun c ↦ (θ.wOut j).ofLp c) := by rfl

/-- Unscaled weight-decay primal objective for a deep vector-output BN ReLU network
(`eq:twolayer_vector_primal` when `ms = []`). -/
def deepVectorPrimalObj {n d mPrev mLast C : ℕ} {ms : List ℕ}
    (X : Matrix (Fin n) (Fin d) ℝ) (Y : Matrix (Fin n) (Fin C) ℝ) (β : ℝ)
    (θ : DeepVectorParams d ms mPrev mLast C) : ℝ :=
  (1 / 2 : ℝ) * ‖θ.forward X - Y‖ ^ 2 +
    (β / 2) * (θ.prefixLayers.regSq + θ.lastHidden.regSq + ∑ j : Fin mLast, ‖θ.wOut j‖ ^ 2)

lemma deepVectorPrimalObj_def {n d mPrev mLast C : ℕ} {ms : List ℕ}
    (X : Matrix (Fin n) (Fin d) ℝ) (Y : Matrix (Fin n) (Fin C) ℝ) (β : ℝ)
    (θ : DeepVectorParams d ms mPrev mLast C) :
    deepVectorPrimalObj X Y β θ = (1 / 2 : ℝ) * ‖θ.forward X - Y‖ ^ 2 +
      (β / 2) * (θ.prefixLayers.regSq + θ.lastHidden.regSq + ∑ j : Fin mLast, ‖θ.wOut j‖ ^ 2) := by
  rfl

/-- Scaled mixed-`ℓ_{1,2}` primal objective (`eq:twolayer_vector_primal_scaled` when `ms = []`). -/
def deepVectorScaledObj {n d mPrev mLast C : ℕ} {ms : List ℕ}
    (X : Matrix (Fin n) (Fin d) ℝ) (Y : Matrix (Fin n) (Fin C) ℝ) (β : ℝ)
    (θ : DeepVectorParams d ms mPrev mLast C) : ℝ :=
  (1 / 2 : ℝ) * ‖θ.forward X - Y‖ ^ 2 + β * ∑ j : Fin mLast, ‖θ.wOut j‖

lemma deepVectorScaledObj_def {n d mPrev mLast C : ℕ} {ms : List ℕ}
    (X : Matrix (Fin n) (Fin d) ℝ) (Y : Matrix (Fin n) (Fin C) ℝ) (β : ℝ)
    (θ : DeepVectorParams d ms mPrev mLast C) :
    deepVectorScaledObj X Y β θ =
      (1 / 2 : ℝ) * ‖θ.forward X - Y‖ ^ 2 + β * ∑ j : Fin mLast, ‖θ.wOut j‖ := by rfl

/-- Optimal value of the unscaled deep vector-output BN problem. -/
def deepVectorPrimalVal {n d mPrev mLast C : ℕ} (ms : List ℕ)
    (X : Matrix (Fin n) (Fin d) ℝ) (Y : Matrix (Fin n) (Fin C) ℝ) (β : ℝ) : ℝ :=
  ⨅ θ : DeepVectorParams d ms mPrev mLast C, deepVectorPrimalObj X Y β θ

lemma deepVectorPrimalVal_def {n d mPrev mLast C : ℕ} (ms : List ℕ)
    (X : Matrix (Fin n) (Fin d) ℝ) (Y : Matrix (Fin n) (Fin C) ℝ) (β : ℝ) :
    deepVectorPrimalVal (mPrev := mPrev) (mLast := mLast) ms X Y β =
      ⨅ θ : DeepVectorParams d ms mPrev mLast C, deepVectorPrimalObj X Y β θ := by rfl

/-- Optimal value of the scaled deep vector-output BN problem over `Θ_s`. -/
def deepVectorScaledVal {n d mPrev mLast C : ℕ} (ms : List ℕ)
    (X : Matrix (Fin n) (Fin d) ℝ) (Y : Matrix (Fin n) (Fin C) ℝ) (β : ℝ) : ℝ :=
  sInf {val : ℝ | ∃ θ : DeepVectorParams d ms mPrev mLast C,
    θ.lastHidden.IsUnitBN ∧ val = deepVectorScaledObj X Y β θ}

lemma deepVectorScaledVal_def {n d mPrev mLast C : ℕ} (ms : List ℕ)
    (X : Matrix (Fin n) (Fin d) ℝ) (Y : Matrix (Fin n) (Fin C) ℝ) (β : ℝ) :
    deepVectorScaledVal (mPrev := mPrev) (mLast := mLast) ms X Y β =
      sInf {val : ℝ | ∃ θ : DeepVectorParams d ms mPrev mLast C,
        θ.lastHidden.IsUnitBN ∧ val = deepVectorScaledObj X Y β θ} := by rfl

/-- Matrix Frobenius quadratic dual objective `-(1/2) ‖V - Y‖_F² + (1/2) ‖Y‖_F²`. -/
def vectorDualObj {n C : ℕ} (Y V : Matrix (Fin n) (Fin C) ℝ) : ℝ :=
  -(1 / 2 : ℝ) * ‖V - Y‖ ^ 2 + (1 / 2 : ℝ) * ‖Y‖ ^ 2

lemma vectorDualObj_def {n C : ℕ} (Y V : Matrix (Fin n) (Fin C) ℝ) :
    vectorDualObj Y V = -(1 / 2 : ℝ) * ‖V - Y‖ ^ 2 + (1 / 2 : ℝ) * ‖Y‖ ^ 2 := by rfl

/-- Dual feasibility predicate for `eq:twolayer_vector_dual` and its `L`-layer extension. -/
def IsDeepVectorDualFeasible {n d mPrev C : ℕ} (ms : List ℕ)
    (X : Matrix (Fin n) (Fin d) ℝ) (β : ℝ) (V : Matrix (Fin n) (Fin C) ℝ) : Prop :=
  ∀ (P : PrefixBNStack d ms mPrev) (w : EuclideanSpace ℝ (Fin mPrev)) (γ α : ℝ),
    γ ^ 2 + α ^ 2 = 1 →
      ‖Vᵀ.toEuclideanLin (reluVec (batchNormVec ((P.eval X).toEuclideanLin w) γ α))‖ ≤ β

lemma isDeepVectorDualFeasible_def {n d mPrev C : ℕ} (ms : List ℕ)
    (X : Matrix (Fin n) (Fin d) ℝ) (β : ℝ) (V : Matrix (Fin n) (Fin C) ℝ) :
    IsDeepVectorDualFeasible (mPrev := mPrev) ms X β V ↔
      ∀ (P : PrefixBNStack d ms mPrev) (w : EuclideanSpace ℝ (Fin mPrev)) (γ α : ℝ),
        γ ^ 2 + α ^ 2 = 1 →
          ‖Vᵀ.toEuclideanLin (reluVec (batchNormVec ((P.eval X).toEuclideanLin w) γ α))‖ ≤ β := by
  rfl

/-- Dual optimal value `d_{Lv}^*` (`d_{2v}^*` when `ms = []`). -/
def deepVectorDualVal {n d mPrev C : ℕ} (ms : List ℕ)
    (X : Matrix (Fin n) (Fin d) ℝ) (Y : Matrix (Fin n) (Fin C) ℝ) (β : ℝ) : ℝ :=
  sSup {val : ℝ | ∃ V : Matrix (Fin n) (Fin C) ℝ,
    IsDeepVectorDualFeasible (mPrev := mPrev) ms X β V ∧ val = vectorDualObj Y V}

lemma deepVectorDualVal_def {n d mPrev C : ℕ} (ms : List ℕ)
    (X : Matrix (Fin n) (Fin d) ℝ) (Y : Matrix (Fin n) (Fin C) ℝ) (β : ℝ) :
    deepVectorDualVal (mPrev := mPrev) ms X Y β =
      sSup {val : ℝ | ∃ V : Matrix (Fin n) (Fin C) ℝ,
        IsDeepVectorDualFeasible (mPrev := mPrev) ms X β V ∧ val = vectorDualObj Y V} := by rfl

/-- Two-layer vector-output BN ReLU network parameters (`ms = []`, `L = 2`). -/
abbrev TwoLayerVectorParams (d m₁ C : ℕ) := DeepVectorParams d [] d m₁ C

/-- Constructor for two-layer vector-output BN ReLU network parameters. -/
def mkTwoLayerVector {d m₁ C : ℕ} (W₁ : Matrix (Fin d) (Fin m₁) ℝ) (γ α : Fin m₁ → ℝ)
    (W₂ : Fin m₁ → EuclideanSpace ℝ (Fin C)) : TwoLayerVectorParams d m₁ C :=
  ⟨.nil, ⟨W₁, γ, α⟩, W₂⟩

@[simp]
lemma mkTwoLayerVector_lastHidden {d m₁ C : ℕ} (W₁ : Matrix (Fin d) (Fin m₁) ℝ)
    (γ α : Fin m₁ → ℝ) (W₂ : Fin m₁ → EuclideanSpace ℝ (Fin C)) :
    (mkTwoLayerVector W₁ γ α W₂).lastHidden = ⟨W₁, γ, α⟩ := by rfl

@[simp]
lemma mkTwoLayerVector_wOut {d m₁ C : ℕ} (W₁ : Matrix (Fin d) (Fin m₁) ℝ)
    (γ α : Fin m₁ → ℝ) (W₂ : Fin m₁ → EuclideanSpace ℝ (Fin C)) :
    (mkTwoLayerVector W₁ γ α W₂).wOut = W₂ := by rfl

/-- One-hot encoded label matrix: each sample row `i` is a standard basis vector `e_{c(i)}ᵀ`. -/
def IsOneHotMatrix {n C : ℕ} (Y : Matrix (Fin n) (Fin C) ℝ) : Prop :=
  ∀ i : Fin n, ∃ c : Fin C, ∀ j : Fin C, Y i j = if j = c then 1 else 0

lemma isOneHotMatrix_def {n C : ℕ} (Y : Matrix (Fin n) (Fin C) ℝ) :
    IsOneHotMatrix Y ↔
      ∀ i : Fin n, ∃ c : Fin C, ∀ j : Fin C, Y i j = if j = c then 1 else 0 := by rfl

/-- Entries of a one-hot matrix are nonnegative. -/
theorem IsOneHotMatrix.entry_nonneg {n C : ℕ} {Y : Matrix (Fin n) (Fin C) ℝ}
    (hY : IsOneHotMatrix Y) (i : Fin n) (j : Fin C) : 0 ≤ Y i j := by
  obtain ⟨c, hc⟩ := hY i
  rw [hc j]
  split_ifs <;> norm_num

/-- Distinct columns of a one-hot label matrix are orthogonal in `EuclideanSpace ℝ (Fin n)`. -/
theorem IsOneHotMatrix.inner_colVec_eq_zero {n C : ℕ} {Y : Matrix (Fin n) (Fin C) ℝ}
    (hY : IsOneHotMatrix Y) {j₁ j₂ : Fin C} (hne : j₁ ≠ j₂) :
    ⟪colVec Y j₁, colVec Y j₂⟫_ℝ = 0 := by
  rw [PiLp.inner_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  obtain ⟨c, hc⟩ := hY i
  simp only [colVec_ofLp_apply, hc j₁, hc j₂, RCLike.inner_apply, conj_trivial]
  by_cases hj : j₁ = c
  · subst hj; simp [hne.symm]
  · simp [hj]

end Papers.arxiv_2103_01499
