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

public import Papers.arxiv_2103_01499.NetworkDefs

import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Whitened Weight-Normalized Equivalent Formulation (Lemma 5.1)

Equivalent whitened weight-normalized two-layer vector ReLU objective
(`eq:primal_equivalent_vectoroutput`) via the linear reparameterization `q_j = Σ Vᵀ w_j^{(1)}`
from a strictly positive compact SVD `centerMat X = U Σ Vᵀ`, proving equality of global optima
with both the unregularized-hidden-weight and weight-decay regularized BN problems under standard
Lean axioms.

## Main declarations

- `WhitenedVectorParams`, `WhitenedVectorParams.forward`, `whitenedVectorObj`, `whitenedVectorVal`
- `twoLayerVectorNoHiddenRegObj`, `toWhitenedVectorParams`
- `whitenedDir_map_eq_centerVec`, `norm_whitened_map_eq`, `toWhitenedVectorParams_forward`,
  `toWhitenedVectorParams_obj`, `twoLayerVector_whitened_equivalence`

## Source correspondence

Corresponds to `iclr2022_conference.tex` (`arXiv:2103.01499v3`):
Lemma 5.1 (`666-673, 1538-1551`, `\label{lem:equivalent_whitening}`,
`\label{eq:primal_equivalent_vectoroutput}`).
-/

public section

noncomputable section

namespace Papers.arxiv_2103_01499

open Matrix NeuralNetwork
open scoped InnerProductSpace Matrix.Norms.Frobenius

variable {n d r m₁ C : ℕ}

private lemma prefixBNStack_nil_eq (P : PrefixBNStack d [] d) : P = .nil := by
  cases P; rfl

private lemma toEuclideanLin_mul_apply {m p q : ℕ} (A : Matrix (Fin m) (Fin p) ℝ)
    (B : Matrix (Fin p) (Fin q) ℝ) (x : EuclideanSpace ℝ (Fin q)) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i; simp [Matrix.toEuclideanLin, Matrix.mulVec_mulVec]

private lemma toEuclideanLin_one_apply (x : EuclideanSpace ℝ (Fin n)) :
    (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin x = x := by
  ext i; simp [Matrix.toEuclideanLin]

private lemma inner_toEuclideanLin_right {m p : ℕ} (A : Matrix (Fin m) (Fin p) ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin p)) :
    ⟪x, A.toEuclideanLin y⟫_ℝ = ⟪Aᵀ.toEuclideanLin x, y⟫_ℝ := by
  have h1 : ∀ k, (A.toEuclideanLin y).ofLp k = (A *ᵥ y.ofLp) k := fun _ ↦ rfl
  have h2 : ∀ k, (Aᵀ.toEuclideanLin x).ofLp k = (Aᵀ *ᵥ x.ofLp) k := fun _ ↦ rfl
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, h1, h2, Matrix.mulVec,
    dotProduct, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Expand the forward map of a two-layer vector BN network as a column sum over neurons. -/
theorem twoLayerVector_forward_eq (θ : TwoLayerVectorParams d m₁ C)
    (X : Matrix (Fin n) (Fin d) ℝ) :
    θ.forward X = ∑ j : Fin m₁, Matrix.vecMulVec
      (fun i ↦ (reluVec (batchNormVec (X.toEuclideanLin (colVec θ.lastHidden.W j))
        (θ.lastHidden.γ j) (θ.lastHidden.α j))).ofLp i) (fun c ↦ (θ.wOut j).ofLp c) := by
  rw [DeepVectorParams.forward_def, prefixBNStack_nil_eq θ.prefixLayers, PrefixBNStack.eval_nil]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1; ext i
  rw [← colVec_ofLp_apply (θ.lastHidden.forward X) j i, colVec_hiddenBNLayer_forward]

/-- Parameters `(q, γ, α, wOut)` of the whitened weight-normalized vector ReLU network
(`eq:primal_equivalent_vectoroutput`). -/
@[ext]
structure WhitenedVectorParams (r m₁ C : ℕ) where
  /-- Whitened hidden weight vectors `q_j ∈ ℝ^r`. -/
  q : Fin m₁ → EuclideanSpace ℝ (Fin r)
  /-- Per-neuron BN scale parameters `γ_j ∈ ℝ`. -/
  γ : Fin m₁ → ℝ
  /-- Per-neuron BN shift parameters `α_j ∈ ℝ`. -/
  α : Fin m₁ → ℝ
  /-- Output weight vectors `w_j^{(2)} ∈ ℝ^C`. -/
  wOut : Fin m₁ → EuclideanSpace ℝ (Fin C)

/-- Forward pass `f_{v2b}(U) ∈ ℝ^{n×C}` of the whitened weight-normalized ReLU network. -/
def WhitenedVectorParams.forward (U : Matrix (Fin n) (Fin r) ℝ)
    (θb : WhitenedVectorParams r m₁ C) : Matrix (Fin n) (Fin C) ℝ :=
  ∑ j : Fin m₁, Matrix.vecMulVec
    (fun i ↦ (reluVec ((θb.γ j / ‖θb.q j‖) • U.toEuclideanLin (θb.q j) +
      θb.α j • unitOnesVec n)).ofLp i) (fun c ↦ (θb.wOut j).ofLp c)

lemma WhitenedVectorParams.forward_def (U : Matrix (Fin n) (Fin r) ℝ)
    (θb : WhitenedVectorParams r m₁ C) :
    θb.forward U = ∑ j : Fin m₁, Matrix.vecMulVec
      (fun i ↦ (reluVec ((θb.γ j / ‖θb.q j‖) • U.toEuclideanLin (θb.q j) +
        θb.α j • unitOnesVec n)).ofLp i) (fun c ↦ (θb.wOut j).ofLp c) := by rfl

/-- Regularized objective of `eq:primal_equivalent_vectoroutput`. -/
def whitenedVectorObj (U : Matrix (Fin n) (Fin r) ℝ) (Y : Matrix (Fin n) (Fin C) ℝ) (β : ℝ)
    (θb : WhitenedVectorParams r m₁ C) : ℝ :=
  (1 / 2 : ℝ) * ‖θb.forward U - Y‖ ^ 2 +
    (β / 2) * ∑ j : Fin m₁, (θb.γ j ^ 2 + θb.α j ^ 2 + ‖θb.wOut j‖ ^ 2)

lemma whitenedVectorObj_def (U : Matrix (Fin n) (Fin r) ℝ) (Y : Matrix (Fin n) (Fin C) ℝ) (β : ℝ)
    (θb : WhitenedVectorParams r m₁ C) :
    whitenedVectorObj U Y β θb = (1 / 2 : ℝ) * ‖θb.forward U - Y‖ ^ 2 +
      (β / 2) * ∑ j : Fin m₁, (θb.γ j ^ 2 + θb.α j ^ 2 + ‖θb.wOut j‖ ^ 2) := by rfl

/-- Optimal value `p_{v2b}^*` of `eq:primal_equivalent_vectoroutput`. -/
def whitenedVectorVal (m₁ : ℕ) (U : Matrix (Fin n) (Fin r) ℝ) (Y : Matrix (Fin n) (Fin C) ℝ)
    (β : ℝ) : ℝ :=
  ⨅ θb : WhitenedVectorParams r m₁ C, whitenedVectorObj U Y β θb

lemma whitenedVectorVal_def (m₁ : ℕ) (U : Matrix (Fin n) (Fin r) ℝ) (Y : Matrix (Fin n) (Fin C) ℝ)
    (β : ℝ) :
    whitenedVectorVal m₁ U Y β =
      ⨅ θb : WhitenedVectorParams r m₁ C, whitenedVectorObj U Y β θb := by rfl

/-- Unregularized-hidden-weight two-layer vector BN objective after eliminating `‖W^{(1)}‖_F²`. -/
def twoLayerVectorNoHiddenRegObj (X : Matrix (Fin n) (Fin d) ℝ) (Y : Matrix (Fin n) (Fin C) ℝ)
    (β : ℝ) (θ : TwoLayerVectorParams d m₁ C) : ℝ :=
  (1 / 2 : ℝ) * ‖θ.forward X - Y‖ ^ 2 +
    (β / 2) * ∑ j : Fin m₁, (θ.lastHidden.γ j ^ 2 + θ.lastHidden.α j ^ 2 + ‖θ.wOut j‖ ^ 2)

lemma twoLayerVectorNoHiddenRegObj_def (X : Matrix (Fin n) (Fin d) ℝ)
    (Y : Matrix (Fin n) (Fin C) ℝ) (β : ℝ) (θ : TwoLayerVectorParams d m₁ C) :
    twoLayerVectorNoHiddenRegObj X Y β θ = (1 / 2 : ℝ) * ‖θ.forward X - Y‖ ^ 2 +
      (β / 2) * ∑ j : Fin m₁,
        (θ.lastHidden.γ j ^ 2 + θ.lastHidden.α j ^ 2 + ‖θ.wOut j‖ ^ 2) := by rfl

/-- Parameter transformation `q_j = Σ Vᵀ w_j^{(1)}` to whitened weight-normalized parameters. -/
def toWhitenedVectorParams (D : Matrix.CompactSVD n d r) (θ : TwoLayerVectorParams d m₁ C) :
    WhitenedVectorParams r m₁ C :=
  ⟨fun j ↦ (Matrix.diagonal D.s * D.Vᵀ).toEuclideanLin (colVec θ.lastHidden.W j),
    θ.lastHidden.γ, θ.lastHidden.α, θ.wOut⟩

lemma toWhitenedVectorParams_def (D : Matrix.CompactSVD n d r)
    (θ : TwoLayerVectorParams d m₁ C) :
    toWhitenedVectorParams D θ =
      ⟨fun j ↦ (Matrix.diagonal D.s * D.Vᵀ).toEuclideanLin (colVec θ.lastHidden.W j),
        θ.lastHidden.γ, θ.lastHidden.α, θ.wOut⟩ := by rfl

@[simp]
lemma toWhitenedVectorParams_q (D : Matrix.CompactSVD n d r)
    (θ : TwoLayerVectorParams d m₁ C) (j : Fin m₁) :
    (toWhitenedVectorParams D θ).q j =
      (Matrix.diagonal D.s * D.Vᵀ).toEuclideanLin (colVec θ.lastHidden.W j) := by rfl

@[simp]
lemma toWhitenedVectorParams_γ (D : Matrix.CompactSVD n d r)
    (θ : TwoLayerVectorParams d m₁ C) : (toWhitenedVectorParams D θ).γ = θ.lastHidden.γ := by rfl

@[simp]
lemma toWhitenedVectorParams_α (D : Matrix.CompactSVD n d r)
    (θ : TwoLayerVectorParams d m₁ C) : (toWhitenedVectorParams D θ).α = θ.lastHidden.α := by rfl

@[simp]
lemma toWhitenedVectorParams_wOut (D : Matrix.CompactSVD n d r)
    (θ : TwoLayerVectorParams d m₁ C) : (toWhitenedVectorParams D θ).wOut = θ.wOut := by rfl

/-- Under `centerMat X = U Σ Vᵀ`, setting `q = Σ Vᵀ w` yields `U q = centerVec (X w)`. -/
theorem whitenedDir_map_eq_centerVec {X : Matrix (Fin n) (Fin d) ℝ} {D : Matrix.CompactSVD n d r}
    (hD : Matrix.IsPosCompactSVD D.U D.s D.V (centerMat X)) (w : EuclideanSpace ℝ (Fin d)) :
    D.U.toEuclideanLin ((Matrix.diagonal D.s * D.Vᵀ).toEuclideanLin w) =
      centerVec (X.toEuclideanLin w) := by
  rw [← toEuclideanLin_mul_apply, ← Matrix.mul_assoc,
    ← (Matrix.isPosCompactSVD_def _ _ _ _ |>.mp hD).2.2.2,
    toEuclideanLin_centerMat]

/-- Orthonormality `Uᵀ U = I_r` implies isometric action `‖U q‖₂ = ‖q‖₂` on `ℝ^r`. -/
theorem norm_whitened_map_eq {U : Matrix (Fin n) (Fin r) ℝ} (hU : Uᵀ * U = 1)
    (q : EuclideanSpace ℝ (Fin r)) : ‖U.toEuclideanLin q‖ = ‖q‖ := by
  have hsq : ‖U.toEuclideanLin q‖ ^ 2 = ‖q‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_toEuclideanLin_right, ← toEuclideanLin_mul_apply,
      hU, toEuclideanLin_one_apply, real_inner_self_eq_norm_sq]
  nlinarith [norm_nonneg (U.toEuclideanLin q), norm_nonneg q]

/-- Exact forward-pass equivalence `θb.forward U = θ.forward X` under `q_j = Σ Vᵀ w_j^{(1)}`. -/
theorem toWhitenedVectorParams_forward {X : Matrix (Fin n) (Fin d) ℝ}
    {D : Matrix.CompactSVD n d r} (hD : Matrix.IsPosCompactSVD D.U D.s D.V (centerMat X))
    (θ : TwoLayerVectorParams d m₁ C) :
    (toWhitenedVectorParams D θ).forward D.U = θ.forward X := by
  have hU := hD.1
  rw [WhitenedVectorParams.forward_def, twoLayerVector_forward_eq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hvec := whitenedDir_map_eq_centerVec hD (colVec θ.lastHidden.W j)
  have hnorm : ‖(toWhitenedVectorParams D θ).q j‖ =
      ‖centerVec (X.toEuclideanLin (colVec θ.lastHidden.W j))‖ := by
    rw [← norm_whitened_map_eq hU, toWhitenedVectorParams_q, hvec]
  rw [batchNormVec_def, toWhitenedVectorParams_γ, toWhitenedVectorParams_α,
    toWhitenedVectorParams_wOut, ← hnorm, toWhitenedVectorParams_q, hvec]

/-- Exact objective equality under `toWhitenedVectorParams`. -/
theorem toWhitenedVectorParams_obj {X : Matrix (Fin n) (Fin d) ℝ} {D : Matrix.CompactSVD n d r}
    (hD : Matrix.IsPosCompactSVD D.U D.s D.V (centerMat X)) (Y : Matrix (Fin n) (Fin C) ℝ)
    (β : ℝ) (θ : TwoLayerVectorParams d m₁ C) :
    whitenedVectorObj D.U Y β (toWhitenedVectorParams D θ) =
      twoLayerVectorNoHiddenRegObj X Y β θ := by
  rw [whitenedVectorObj_def, twoLayerVectorNoHiddenRegObj_def, toWhitenedVectorParams_forward hD]
  simp only [toWhitenedVectorParams_γ, toWhitenedVectorParams_α, toWhitenedVectorParams_wOut]

private def fromWhitenedVectorParams (D : Matrix.CompactSVD n d r)
    (θb : WhitenedVectorParams r m₁ C) : TwoLayerVectorParams d m₁ C :=
  mkTwoLayerVector
    (matOfCols fun j ↦ (D.V * Matrix.diagonal (fun k ↦ (D.s k)⁻¹)).toEuclideanLin (θb.q j))
    θb.γ θb.α θb.wOut

private lemma toWhitened_fromWhitened {A : Matrix (Fin n) (Fin d) ℝ}
    {D : Matrix.CompactSVD n d r} (hD : Matrix.IsPosCompactSVD D.U D.s D.V A)
    (θb : WhitenedVectorParams r m₁ C) :
    toWhitenedVectorParams D (fromWhitenedVectorParams D θb) = θb := by
  rcases hD with ⟨_, hV, hs, _⟩
  have hmat : (Matrix.diagonal D.s * D.Vᵀ) * (D.V * Matrix.diagonal (fun k ↦ (D.s k)⁻¹)) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc D.Vᵀ, hV, Matrix.one_mul]
    ext i j
    by_cases hij : i = j
    · subst hij; simp [(hs i).ne']
    · simp [hij]
  refine WhitenedVectorParams.ext ?_ ?_ ?_ ?_
  · funext j
    rw [toWhitenedVectorParams_q, fromWhitenedVectorParams, mkTwoLayerVector_lastHidden,
      colVec_matOfCols, ← toEuclideanLin_mul_apply, hmat, toEuclideanLin_one_apply]
  · rw [toWhitenedVectorParams_γ, fromWhitenedVectorParams, mkTwoLayerVector_lastHidden]
  · rw [toWhitenedVectorParams_α, fromWhitenedVectorParams, mkTwoLayerVector_lastHidden]
  · rw [toWhitenedVectorParams_wOut, fromWhitenedVectorParams, mkTwoLayerVector_wOut]

/-- Decomposition of the two-layer vector primal objective into the unregularized-hidden-weight
objective plus hidden-layer weight decay `(β / 2) ‖W^{(1)}‖_F²`. -/
theorem deepVectorPrimalObj_twoLayer_eq (X : Matrix (Fin n) (Fin d) ℝ)
    (Y : Matrix (Fin n) (Fin C) ℝ) (β : ℝ) (θ : TwoLayerVectorParams d m₁ C) :
    deepVectorPrimalObj X Y β θ =
      twoLayerVectorNoHiddenRegObj X Y β θ + (β / 2) * ‖θ.lastHidden.W‖ ^ 2 := by
  rw [deepVectorPrimalObj_def, twoLayerVectorNoHiddenRegObj_def,
    prefixBNStack_nil_eq θ.prefixLayers, PrefixBNStack.regSq_nil, zero_add, HiddenBNLayer.regSq_def]
  have hsum : (∑ j : Fin m₁, (θ.lastHidden.γ j ^ 2 + θ.lastHidden.α j ^ 2)) +
      ∑ j : Fin m₁, ‖θ.wOut j‖ ^ 2 =
      ∑ j : Fin m₁, (θ.lastHidden.γ j ^ 2 + θ.lastHidden.α j ^ 2 + ‖θ.wOut j‖ ^ 2) := by
    rw [← Finset.sum_add_distrib]
  linear_combination (β / 2) * hsum

/-- Equivalent whitened weight-normalized two-layer vector BN formulation
(`eq:primal_equivalent_vectoroutput`): for any strictly positive compact SVD `D` of `centerMat X`
and `0 ≤ β`, both the unregularized-hidden-weight BN problem and the weight-decay primal BN
problem `eq:twolayer_vector_primal` have optimal value equal to `whitenedVectorVal`. -/
theorem twoLayerVector_whitened_equivalence (X : Matrix (Fin n) (Fin d) ℝ)
    (Y : Matrix (Fin n) (Fin C) ℝ) {β : ℝ} (hβ : 0 ≤ β)
    {D : Matrix.CompactSVD n d r} (hD : Matrix.IsPosCompactSVD D.U D.s D.V (centerMat X)) :
    (⨅ θ : TwoLayerVectorParams d m₁ C, twoLayerVectorNoHiddenRegObj X Y β θ) =
        whitenedVectorVal m₁ D.U Y β ∧
      deepVectorPrimalVal (mPrev := d) (mLast := m₁) (C := C) [] X Y β =
        whitenedVectorVal m₁ D.U Y β := by
  have : Nonempty (TwoLayerVectorParams d m₁ C) := ⟨mkTwoLayerVector 0 0 0 0⟩
  have : Nonempty (WhitenedVectorParams r m₁ C) := ⟨⟨0, 0, 0, 0⟩⟩
  have hno0 : ∀ θ : TwoLayerVectorParams d m₁ C, 0 ≤ twoLayerVectorNoHiddenRegObj X Y β θ :=
    fun θ ↦ by
      rw [twoLayerVectorNoHiddenRegObj_def]
      refine add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
        (mul_nonneg (div_nonneg hβ (by norm_num)) (Finset.sum_nonneg fun j _ ↦ ?_))
      positivity
  have hbdd_no : BddBelow (Set.range (twoLayerVectorNoHiddenRegObj X Y β (m₁ := m₁))) :=
    ⟨0, Set.forall_mem_range.mpr hno0⟩
  have hbdd_wh : BddBelow (Set.range (whitenedVectorObj D.U Y β (m₁ := m₁))) :=
    ⟨0, Set.forall_mem_range.mpr fun θb ↦ by
      rw [whitenedVectorObj_def]
      refine add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
        (mul_nonneg (div_nonneg hβ (by norm_num)) (Finset.sum_nonneg fun j _ ↦ ?_))
      positivity⟩
  have hbdd_pr : BddBelow (Set.range (deepVectorPrimalObj X Y β
      (ms := []) (mPrev := d) (mLast := m₁))) := ⟨0, Set.forall_mem_range.mpr fun θ ↦ by
    rw [deepVectorPrimalObj_twoLayer_eq]
    exact add_nonneg (hno0 θ) (mul_nonneg (div_nonneg hβ (by norm_num)) (sq_nonneg _))⟩
  have heq1 : (⨅ θ : TwoLayerVectorParams d m₁ C, twoLayerVectorNoHiddenRegObj X Y β θ) =
      whitenedVectorVal m₁ D.U Y β := by
    rw [whitenedVectorVal_def]
    refine le_antisymm
      (le_ciInf fun θb ↦ (ciInf_le hbdd_no (fromWhitenedVectorParams D θb)).trans_eq
        (by rw [← toWhitenedVectorParams_obj hD, toWhitened_fromWhitened hD]))
      (le_ciInf fun θ ↦ (ciInf_le hbdd_wh (toWhitenedVectorParams D θ)).trans_eq
        (toWhitenedVectorParams_obj hD Y β θ))
  refine ⟨heq1, ?_⟩
  rw [← heq1, deepVectorPrimalVal_def]
  refine le_antisymm (le_ciInf fun θ ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_) (le_ciInf fun θ ↦ ?_)
  · set M := (β / 2) * ‖θ.lastHidden.W‖ ^ 2
    have hM : 0 ≤ M := mul_nonneg (div_nonneg hβ (by norm_num)) (sq_nonneg _)
    let τ : ℝ := if M = 0 then 1 else Real.sqrt (ε / M)
    have hτ : 0 < τ := by
      dsimp only [τ]; split_ifs with h0
      · exact one_pos
      · exact Real.sqrt_pos.mpr (div_pos hε (lt_of_le_of_ne hM (Ne.symm h0)))
    let θτ := mkTwoLayerVector (τ • θ.lastHidden.W) θ.lastHidden.γ θ.lastHidden.α θ.wOut
    have hfwd : θτ.forward X = θ.forward X := by
      rw [twoLayerVector_forward_eq, twoLayerVector_forward_eq]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hcol : colVec (τ • θ.lastHidden.W) j = τ • colVec θ.lastHidden.W j := by ext k; simp
      simp only [θτ, mkTwoLayerVector_lastHidden, mkTwoLayerVector_wOut, hcol, map_smul,
        batchNormVec_smul_input hτ]
    refine (ciInf_le hbdd_pr θτ).trans ?_
    rw [deepVectorPrimalObj_twoLayer_eq,
      show twoLayerVectorNoHiddenRegObj X Y β θτ = twoLayerVectorNoHiddenRegObj X Y β θ by
        rw [twoLayerVectorNoHiddenRegObj_def, twoLayerVectorNoHiddenRegObj_def, hfwd]
        simp only [θτ, mkTwoLayerVector_lastHidden, mkTwoLayerVector_wOut],
      show (β / 2) * ‖θτ.lastHidden.W‖ ^ 2 = τ ^ 2 * M by
        simp [θτ, M, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring]
    dsimp only [τ]; split_ifs with h0
    · rw [h0, mul_zero]; linarith
    · rw [Real.sq_sqrt (div_nonneg hε.le hM),
        div_mul_cancel₀ _ (lt_of_le_of_ne hM (Ne.symm h0)).ne']
  · refine (ciInf_le hbdd_no θ).trans ?_
    rw [deepVectorPrimalObj_twoLayer_eq]
    have hnn : 0 ≤ (β / 2) * ‖θ.lastHidden.W‖ ^ 2 :=
      mul_nonneg (div_nonneg hβ (by norm_num)) (sq_nonneg _)
    linarith

end Papers.arxiv_2103_01499
