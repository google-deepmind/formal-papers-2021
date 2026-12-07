module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tristan Deleu, Yoshua Bengio, "Structured
   Sparsity Inducing Adaptive Optimizers for Deep Learning", arXiv:2102.03869 (v2),
   https://arxiv.org/abs/2102.03869. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import Papers.arxiv_2102_03869.Penalties
public import Papers.arxiv_2102_03869.WeightedProxL2
public import Papers.arxiv_2102_03869.WeightedProxMCP

/-!
# Channel-Wise / Row-Wise Structured Sparsity and Indirect Network Pruning

This module formalizes the neural network group structures, exact group-zeroing behavior of
weighted proximal operators, right-to-left indirect sparsity pruning, and dense subnetwork
compression from Section 6 and Appendix C.3 of Deleu & Bengio (2021), formulated on canonical
`NeuralNetwork.AffineLayer` and `NeuralNetwork.ANNChain` carriers alongside 2D convolutional
networks `Conv2dLayer` and `ConvNet`.

## Main declarations

- **Linear and convolutional layer group structures**: `NeuralNetwork.AffineLayer`,
  `linearFlatten`, `linearUnflatten`, `linearOutgoingGroup`, `linearOutgoingGroups`, `Conv2dLayer`,
  `convChannelGroup`, `convChannelGroups`, disjointness and cover theorems, and weighted proximal
  group-zeroing theorems (`weightedProx_mixedL1L2_linear_zero`, `weightedProx_groupMCP_linear_zero`,
  `weightedProx_mixedL1L2_conv_zero`, `weightedProx_groupMCP_conv_zero`).
- **Multi-layer indirect pruning and dense compression**: `NeuralNetwork.ANNChain`, `ConvNet`,
  `affinePruneIndirect`, `ConvNet.pruneIndirect`, `affineCompress`, `ConvNet.compress`,
  exact prediction-invariance theorems (`realize_affinePruneIndirect`,
  `ConvNet.eval_pruneIndirect`, `realize_affineCompress`, `ConvNet.eval_compress`), and
  parameter-reduction bounds (`paramCount_affineCompress_le`, `affineNetWeightCount_compress_le`,
  `ConvNet.weightCount_compress_le`).
- **Concrete architecture witnesses**: `fig1ConvLayer` (Figure 1 channel-wise sparsity),
  `fig4ConvNet` (Figure 4, `\label{fig:indirect-sparsity}`, `figures/indirect-sparsity-pruning.tex`,
  Appendix C.3 convolutional network showing `75%` direct vs `50%` indirect non-zero weights in
  Layer 1 and dense subnetwork compression), and `figIndirectANNChain` (`4 → 3 → 2` `ANNChain`
  witness showing strict `paramCount` compression, `75%` direct vs `50%` indirect non-zero weights,
  and identical `.realize`).

## Source correspondence

Anchored to `main.tex` (`arXiv:2102.03869v2`) and figure sources:
- Section 3 & Section 6.1–6.2 (`figures/convnet-sparsity.tex`, Figure 1): channel-wise groups
  `convChannelGroups` and outgoing neuron groups `linearOutgoingGroups`.
- Section 6.1 (line 392): exact group zeroing via weighted proximal operators without thresholding.
- Section 6.3 & Appendix C.3 (Figure 4, `\label{fig:indirect-sparsity}`,
  `figures/indirect-sparsity-pruning.tex`): right-to-left indirect pruning (`affinePruneIndirect`,
  `ConvNet.pruneIndirect`) and dense subnetwork compression (`affineCompress`, `ConvNet.compress`).

## Formalization notes

None.
-/

@[expose] public section

open Finset
open scoped InnerProductSpace

namespace Papers.arxiv_2102_03869

open NeuralNetwork

/-! ### Cardinality Helpers for Support Counting -/

section SupportCounting

/-- Number of elements in a finite type satisfying a predicate `p`. -/
noncomputable def countPred {α : Type*} [Fintype α] (p : α → Prop) : ℕ := by
  classical
  exact (Finset.univ.filter p).card

lemma countPred_le_card {α : Type*} [Fintype α] (p : α → Prop) :
    countPred p ≤ Fintype.card α := by
  classical
  unfold countPred
  exact (Finset.card_le_univ _).trans_eq (Finset.card_univ)

lemma countPred_mono {α : Type*} [Fintype α] {p q : α → Prop}
    (hpq : ∀ a, p a → q a) : countPred p ≤ countPred q := by
  classical
  unfold countPred
  exact Finset.card_le_card fun a ha ↦ by
    rw [Finset.mem_filter] at ha ⊢
    exact ⟨ha.1, hpq a ha.2⟩

lemma countPred_eq_zero_iff {α : Type*} [Fintype α] (p : α → Prop) :
    countPred p = 0 ↔ ∀ a, ¬ p a := by
  classical
  unfold countPred
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp

lemma countPred_prod_left {α β : Type*} [Fintype α] [Fintype β] (p : α → Prop) :
    countPred (fun q : α × β ↦ p q.1) = Fintype.card β * countPred p := by
  classical
  unfold countPred
  have hfilter : (Finset.univ : Finset (α × β)).filter (fun q ↦ p q.1) =
      (Finset.univ.filter p) ×ˢ (Finset.univ : Finset β) := by
    ext ⟨a, b⟩
    simp
  rw [hfilter, Finset.card_product, Finset.card_univ, mul_comm]

lemma countPred_congr {α : Type*} [Fintype α] {p q : α → Prop}
    (h : ∀ a, p a ↔ q a) : countPred p = countPred q := by
  classical
  unfold countPred
  congr 1
  ext a
  simp [h a]

end SupportCounting

/-! ### Weighted Proximal Group-Zeroing Lemma -/

section ProxGroupZero

private lemma weightedProx_diagonal_mixedL1L2_group_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ι → ℝ} (hd : ∀ i, 0 < d i) {α : ℝ} (hα : 0 < α) {G : Finset (Finset ι)}
    (hG : (G : Set (Finset ι)).PairwiseDisjoint id) (hcover : G.biUnion id = Finset.univ)
    {lam : Finset ι → ℝ} (hlam : ∀ g ∈ G, 0 ≤ lam g) (x : EuclideanSpace ℝ ι)
    {g₀ : Finset ι} (hg₀ : g₀ ∈ G) (hle : ‖diagMulVec d (groupRestrict g₀ x)‖ ≤ α * lam g₀)
    {i : ι} (hi : i ∈ g₀) :
    weightedProx (Matrix.diagonal d) α (mixedL1L2 G lam) x i = 0 := by
  rw [weightedProx_diagonal_mixedL1L2_eq_sum hd hα hG hcover hlam x]
  change (WithLp.ofLp (∑ g ∈ G, l2WeightedFormula d α (lam g) (groupRestrict g x))) i = 0
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun g hg ↦ ?_
  by_cases hgg₀ : g = g₀
  · subst hgg₀
    rw [l2WeightedFormula_of_le hle, PiLp.zero_apply]
  · have hdisj : Disjoint g g₀ := hG hg hg₀ hgg₀
    have hnot : i ∉ g := Finset.disjoint_right.mp hdisj hi
    have hzero : (groupRestrict g x).ofLp i = 0 := by simp [groupRestrict_apply, hnot]
    rw [l2WeightedFormula_apply]
    split_ifs
    · simp only [hzero, mul_zero, zero_div]
    · rfl

private lemma weightedProx_diagonal_groupMCP_group_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ι → ℝ} (hd : ∀ i, 0 < d i) {α beta : ℝ} (hα : 0 < α) (hbeta : 0 < beta)
    (hdb : ∀ i, α < beta * d i) {G : Finset (Finset ι)}
    (hG : (G : Set (Finset ι)).PairwiseDisjoint id) (hcover : G.biUnion id = Finset.univ)
    {lam : Finset ι → ℝ} (hlam : ∀ g ∈ G, 0 ≤ lam g) (x : EuclideanSpace ℝ ι)
    {g₀ : Finset ι} (hg₀ : g₀ ∈ G)
    (hle_unw : ‖groupRestrict g₀ x‖ ≤ beta * lam g₀)
    (hle_w : ‖diagMulVec d (groupRestrict g₀ x)‖ ≤ α * lam g₀)
    {i : ι} (hi : i ∈ g₀) :
    weightedProx (Matrix.diagonal d) α (groupMCP G beta lam) x i = 0 := by
  rw [weightedProx_diagonal_groupMCP_eq_sum hd hα hbeta hdb hG hcover hlam x]
  change (WithLp.ofLp (∑ g ∈ G, mcpWeightedFormula d α beta (lam g) (groupRestrict g x))) i = 0
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun g hg ↦ ?_
  by_cases hgg₀ : g = g₀
  · subst hgg₀
    rw [mcpWeightedFormula_of_le_of_le d hle_unw hle_w, PiLp.zero_apply]
  · have hdisj : Disjoint g g₀ := hG hg hg₀ hgg₀
    have hnot : i ∉ g := Finset.disjoint_right.mp hdisj hi
    have hzero : (groupRestrict g x).ofLp i = 0 := by simp [groupRestrict_apply, hnot]
    rw [mcpWeightedFormula_apply]
    split_ifs
    · exact hzero
    · simp only [hzero, mul_zero, zero_div]
    · rfl

end ProxGroupZero

/-! ### Affine Layers and Outgoing Structured Sparsity -/

section LinearLayers

/-- Input neuron `j` is dead (pruned) in `L` if all its outgoing weights `L.weight k j` are `0`. -/
def affineIsZeroInput {dIn dOut : ℕ} (L : AffineLayer dIn dOut) (j : Fin dIn) : Prop :=
  ∀ k : Fin dOut, L.weight k j = 0

/-- Total number of weight entries `dOut * dIn` in `L`. -/
def affineWeightCount {dIn dOut : ℕ} (_L : AffineLayer dIn dOut) : ℕ :=
  dOut * dIn

/-- Number of non-zero weight entries in `L`. -/
noncomputable def affineNonzeroWeightCount {dIn dOut : ℕ} (L : AffineLayer dIn dOut) : ℕ :=
  countPred (fun p : Fin dOut × Fin dIn ↦ L.weight p.1 p.2 ≠ 0)

/-- Number of active (non-zero) outgoing neuron groups in `L`. -/
noncomputable def affineActiveInputGroupCount {dIn dOut : ℕ}
    (L : AffineLayer dIn dOut) : ℕ :=
  countPred (fun j : Fin dIn ↦ ¬ affineIsZeroInput L j)

/-- Flatten a `dOut × dIn` linear weight matrix into `EuclideanSpace ℝ (Fin (dOut * dIn))`. -/
noncomputable def linearFlatten {dOut dIn : ℕ} (W : Matrix (Fin dOut) (Fin dIn) ℝ) :
    EuclideanSpace ℝ (Fin (dOut * dIn)) :=
  WithLp.toLp 2 fun idx ↦ W (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2

/-- Unflatten a vector in `EuclideanSpace ℝ (Fin (dOut * dIn))` into a `dOut × dIn` matrix. -/
def linearUnflatten {dOut dIn : ℕ} (v : EuclideanSpace ℝ (Fin (dOut * dIn))) :
    Matrix (Fin dOut) (Fin dIn) ℝ :=
  Matrix.of fun k j ↦ v (finProdFinEquiv (k, j))

lemma linearUnflatten_linearFlatten {dOut dIn : ℕ} (W : Matrix (Fin dOut) (Fin dIn) ℝ) :
    linearUnflatten (linearFlatten W) = W := by
  ext k j; dsimp [linearUnflatten, linearFlatten]; rw [finProdFinEquiv.symm_apply_apply]

lemma linearFlatten_linearUnflatten {dOut dIn : ℕ}
    (v : EuclideanSpace ℝ (Fin (dOut * dIn))) :
    linearFlatten (linearUnflatten v) = v := by
  ext idx; dsimp [linearFlatten, linearUnflatten]
  exact congrArg v (finProdFinEquiv.apply_symm_apply idx)

/-- Group of all `dOut` outgoing weights associated with input coordinate `j : Fin dIn`. -/
def linearOutgoingGroup (dOut dIn : ℕ) (j : Fin dIn) : Finset (Fin (dOut * dIn)) :=
  Finset.univ.image fun k : Fin dOut ↦ finProdFinEquiv (k, j)

/-- Collection of all `dIn` outgoing-weight groups partitioning `Fin (dOut * dIn)`. -/
def linearOutgoingGroups (dOut dIn : ℕ) : Finset (Finset (Fin (dOut * dIn))) :=
  Finset.univ.image (linearOutgoingGroup dOut dIn)

lemma mem_linearOutgoingGroup {dOut dIn : ℕ} {j : Fin dIn} {idx : Fin (dOut * dIn)} :
    idx ∈ linearOutgoingGroup dOut dIn j ↔ ∃ k : Fin dOut, finProdFinEquiv (k, j) = idx := by
  simp [linearOutgoingGroup]

lemma card_linearOutgoingGroup (dOut dIn : ℕ) (j : Fin dIn) :
    (linearOutgoingGroup dOut dIn j).card = dOut := by
  rw [linearOutgoingGroup, Finset.card_image_of_injective]
  · exact Finset.card_fin dOut
  · intro k₁ k₂ h; exact (Prod.mk.inj (finProdFinEquiv.injective h)).1

lemma linearOutgoingGroups_pairwiseDisjoint (dOut dIn : ℕ) :
    (linearOutgoingGroups dOut dIn : Set (Finset (Fin (dOut * dIn)))).PairwiseDisjoint id := by
  intro g₁ hg₁ g₂ hg₂ hne
  simp only [Finset.mem_coe, linearOutgoingGroups, Finset.mem_image, Finset.mem_univ,
    true_and] at hg₁ hg₂
  rcases hg₁ with ⟨j₁, rfl⟩; rcases hg₂ with ⟨j₂, rfl⟩
  rw [Function.onFun, id_eq, id_eq, Finset.disjoint_left]
  intro idx h₁ h₂
  rcases mem_linearOutgoingGroup.mp h₁ with ⟨k₁, rfl⟩
  rcases mem_linearOutgoingGroup.mp h₂ with ⟨k₂, h₂⟩
  have hj : j₂ = j₁ := (Prod.mk.inj (finProdFinEquiv.injective h₂)).2
  exact hne (by subst hj; rfl)

lemma linearOutgoingGroups_biUnion (dOut dIn : ℕ) :
    (linearOutgoingGroups dOut dIn).biUnion id = Finset.univ := by
  ext idx
  simp only [Finset.mem_biUnion, linearOutgoingGroups, Finset.mem_image, Finset.mem_univ,
    true_and, id_eq, iff_true]
  refine ⟨linearOutgoingGroup dOut dIn (finProdFinEquiv.symm idx).2, ⟨_, rfl⟩, ?_⟩
  exact mem_linearOutgoingGroup.mpr ⟨(finProdFinEquiv.symm idx).1,
    finProdFinEquiv.apply_symm_apply idx⟩

lemma groupRestrict_linearFlatten_eq_zero_iff {dOut dIn : ℕ}
    (W : Matrix (Fin dOut) (Fin dIn) ℝ) (j : Fin dIn) :
    groupRestrict (linearOutgoingGroup dOut dIn j) (linearFlatten W) = 0 ↔
      ∀ k : Fin dOut, W k j = 0 := by
  refine ⟨fun h k ↦ ?_, fun h ↦ ?_⟩
  · have hk := congrArg (fun v : EuclideanSpace ℝ (Fin (dOut * dIn)) ↦
        v (finProdFinEquiv (k, j))) h
    have hmem : finProdFinEquiv (k, j) ∈ linearOutgoingGroup dOut dIn j :=
      mem_linearOutgoingGroup.mpr ⟨k, rfl⟩
    rw [groupRestrict_apply, ite_eq_left hmem, PiLp.zero_apply] at hk
    dsimp [linearFlatten] at hk; rwa [finProdFinEquiv.symm_apply_apply] at hk
  · ext idx; rw [groupRestrict_apply, PiLp.zero_apply]
    split_ifs with hmem
    · rcases mem_linearOutgoingGroup.mp hmem with ⟨k, rfl⟩
      dsimp [linearFlatten]; rw [finProdFinEquiv.symm_apply_apply]; exact h k
    · rfl

/-- Exact group zeroing of `AffineLayer` outgoing weights under the weighted proximal operator of
the mixed $\ell_1/\ell_2$ penalty. -/
theorem weightedProx_mixedL1L2_linear_zero {dOut dIn : ℕ}
    {d : Fin (dOut * dIn) → ℝ} (hd : ∀ idx, 0 < d idx) {α : ℝ} (hα : 0 < α)
    {lam : Finset (Fin (dOut * dIn)) → ℝ}
    (hlam : ∀ g ∈ linearOutgoingGroups dOut dIn, 0 ≤ lam g)
    (u : EuclideanSpace ℝ (Fin (dOut * dIn))) (j : Fin dIn)
    (hle : ‖diagMulVec d (groupRestrict (linearOutgoingGroup dOut dIn j) u)‖ ≤
      α * lam (linearOutgoingGroup dOut dIn j)) :
    ∀ k : Fin dOut,
      linearUnflatten (weightedProx (Matrix.diagonal d) α
        (mixedL1L2 (linearOutgoingGroups dOut dIn) lam) u) k j = 0 := by
  intro k
  have hg₀ : linearOutgoingGroup dOut dIn j ∈ linearOutgoingGroups dOut dIn := by
    simp [linearOutgoingGroups]
  have hi : finProdFinEquiv (k, j) ∈ linearOutgoingGroup dOut dIn j :=
    mem_linearOutgoingGroup.mpr ⟨k, rfl⟩
  exact weightedProx_diagonal_mixedL1L2_group_zero hd hα
    (linearOutgoingGroups_pairwiseDisjoint dOut dIn)
    (linearOutgoingGroups_biUnion dOut dIn) hlam u hg₀ hle hi

/-- Exact group zeroing of `AffineLayer` outgoing weights under the weighted proximal operator of
group MCP. -/
theorem weightedProx_groupMCP_linear_zero {dOut dIn : ℕ}
    {d : Fin (dOut * dIn) → ℝ} (hd : ∀ idx, 0 < d idx) {α beta : ℝ}
    (hα : 0 < α) (hbeta : 0 < beta) (hdb : ∀ idx, α < beta * d idx)
    {lam : Finset (Fin (dOut * dIn)) → ℝ}
    (hlam : ∀ g ∈ linearOutgoingGroups dOut dIn, 0 ≤ lam g)
    (u : EuclideanSpace ℝ (Fin (dOut * dIn))) (j : Fin dIn)
    (hle_unw : ‖groupRestrict (linearOutgoingGroup dOut dIn j) u‖ ≤
      beta * lam (linearOutgoingGroup dOut dIn j))
    (hle_w : ‖diagMulVec d (groupRestrict (linearOutgoingGroup dOut dIn j) u)‖ ≤
      α * lam (linearOutgoingGroup dOut dIn j)) :
    ∀ k : Fin dOut,
      linearUnflatten (weightedProx (Matrix.diagonal d) α
        (groupMCP (linearOutgoingGroups dOut dIn) beta lam) u) k j = 0 := by
  intro k
  have hg₀ : linearOutgoingGroup dOut dIn j ∈ linearOutgoingGroups dOut dIn := by
    simp [linearOutgoingGroups]
  have hi : finProdFinEquiv (k, j) ∈ linearOutgoingGroup dOut dIn j :=
    mem_linearOutgoingGroup.mpr ⟨k, rfl⟩
  exact weightedProx_diagonal_groupMCP_group_zero hd hα hbeta hdb
    (linearOutgoingGroups_pairwiseDisjoint dOut dIn)
    (linearOutgoingGroups_biUnion dOut dIn) hlam u hg₀ hle_unw hle_w hi

/-- An `AffineLayer` output depends only on input coordinates whose outgoing weights are not all
zero. -/
theorem affineEval_congr_active {dIn dOut : ℕ} (L : AffineLayer dIn dOut)
    {x x' : Fin dIn → ℝ} (h : ∀ j : Fin dIn, ¬ affineIsZeroInput L j → x j = x' j) :
    L.eval x = L.eval x' := by
  ext k; simp only [AffineLayer.eval_apply, Matrix.mulVec, dotProduct]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : affineIsZeroInput L j
  · simp [hj k]
  · rw [h j hj]

/-- Activated `AffineLayer` output `multidimAct act (L.eval x)` depends only on active input
coordinates. -/
theorem multidimAct_affineEval_congr_active {dIn dOut : ℕ} (L : AffineLayer dIn dOut)
    (act : ℝ → ℝ) {x x' : Fin dIn → ℝ}
    (h : ∀ j : Fin dIn, ¬ affineIsZeroInput L j → x j = x' j) :
    multidimAct act (L.eval x) = multidimAct act (L.eval x') := by
  rw [affineEval_congr_active L h]

/-- Zero out all incoming weights and biases for output neurons `k` where `¬ keep k`. -/
noncomputable def affineZeroOutputRows {dIn dOut : ℕ} (L : AffineLayer dIn dOut)
    (keep : Fin dOut → Prop) : AffineLayer dIn dOut := by
  classical
  exact { weight := Matrix.of fun k j ↦ if keep k then L.weight k j else 0
          bias := fun k ↦ if keep k then L.bias k else 0 }

lemma affineEval_zeroOutputRows_of_keep {dIn dOut : ℕ} (L : AffineLayer dIn dOut)
    (keep : Fin dOut → Prop) (x : Fin dIn → ℝ) {k : Fin dOut} (hk : keep k) :
    (affineZeroOutputRows L keep).eval x k = L.eval x k := by
  classical simp [affineZeroOutputRows, AffineLayer.eval_apply, Matrix.mulVec, dotProduct, hk]

lemma affineNonzeroWeightCount_zeroOutputRows_le {dIn dOut : ℕ}
    (L : AffineLayer dIn dOut) (keep : Fin dOut → Prop) :
    affineNonzeroWeightCount (affineZeroOutputRows L keep) ≤ affineNonzeroWeightCount L := by
  classical
  refine countPred_mono fun ⟨k, j⟩ hne ↦ ?_
  simp only [affineZeroOutputRows, Matrix.of_apply] at hne
  split_ifs at hne with hk
  · exact hne
  · exact absurd rfl hne

/-- Active (non-zero outgoing) input neuron indices of `L`. -/
noncomputable def affineActiveInputs {dIn dOut : ℕ} (L : AffineLayer dIn dOut) :
    Finset (Fin dIn) := by
  classical exact Finset.univ.filter fun j ↦ ¬ affineIsZeroInput L j

lemma not_mem_affineActiveInputs_iff {dIn dOut : ℕ} (L : AffineLayer dIn dOut)
    (j : Fin dIn) : j ∉ affineActiveInputs L ↔ affineIsZeroInput L j := by
  classical unfold affineActiveInputs; simp [Finset.mem_filter]

/-- Restrict an `AffineLayer` to a subset `S` of input coordinates. -/
noncomputable def affineRestrictInput {dIn dOut : ℕ} (L : AffineLayer dIn dOut)
    (S : Finset (Fin dIn)) : AffineLayer S.card dOut where
  weight := Matrix.of fun k i ↦ L.weight k (S.equivFin.symm i).1
  bias := L.bias

/-- Restrict an `AffineLayer` to a subset `S` of output coordinates. -/
noncomputable def affineRestrictOutput {dIn dOut : ℕ} (L : AffineLayer dIn dOut)
    (S : Finset (Fin dOut)) : AffineLayer dIn S.card where
  weight := Matrix.of fun m j ↦ L.weight (S.equivFin.symm m).1 j
  bias := fun m ↦ L.bias (S.equivFin.symm m).1

lemma affineEval_restrictInput_active {dIn dOut : ℕ} (L : AffineLayer dIn dOut)
    (x : Fin dIn → ℝ) :
    (affineRestrictInput L (affineActiveInputs L)).eval
        (fun i ↦ x ((affineActiveInputs L).equivFin.symm i).1) =
      L.eval x := by
  ext k; simp only [affineRestrictInput, AffineLayer.eval_apply, Matrix.mulVec, dotProduct,
    Matrix.of_apply]
  congr 1; let S := affineActiveInputs L
  calc (∑ i : Fin S.card, L.weight k (S.equivFin.symm i).1 * x (S.equivFin.symm i).1)
      = ∑ a : S, L.weight k a.1 * x a.1 :=
        Equiv.sum_comp S.equivFin.symm (fun a : S ↦ L.weight k a.1 * x a.1)
    _ = ∑ j ∈ S, L.weight k j * x j :=
        Finset.sum_coe_sort S (fun j ↦ L.weight k j * x j)
    _ = ∑ j : Fin dIn, L.weight k j * x j := by
        refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj_not ↦ ?_
        simp [(not_mem_affineActiveInputs_iff L j).mp hj_not k]

lemma affineEval_restrictOutput {dIn dOut : ℕ} (L : AffineLayer dIn dOut)
    (S : Finset (Fin dOut)) (x : Fin dIn → ℝ) :
    (affineRestrictOutput L S).eval x = fun m ↦ L.eval x (S.equivFin.symm m).1 := by
  ext m; simp [affineRestrictOutput, AffineLayer.eval_apply, Matrix.mulVec, dotProduct]

lemma multidimAct_affineEval_restrictOutput {dIn dOut : ℕ} (L : AffineLayer dIn dOut)
    (S : Finset (Fin dOut)) (act : ℝ → ℝ) (x : Fin dIn → ℝ) :
    multidimAct act ((affineRestrictOutput L S).eval x) =
      fun m ↦ multidimAct act (L.eval x) (S.equivFin.symm m).1 := by
  ext m; simp [affineEval_restrictOutput]

end LinearLayers

/-! ### Convolutional Layers and Channel-Wise Structured Sparsity -/

section ConvLayers

/-- A 2D convolutional layer with `cIn` input channels, `cOut` output channels, and `kH × kW`
spatial filters. -/
structure Conv2dLayer (cIn cOut kH kW : ℕ) where
  /-- Filter tensor indexed by `(output channel, input channel, kernel row, kernel column)`. -/
  weight : Fin cOut → Fin cIn → Fin kH → Fin kW → ℝ
  /-- Per-output-channel additive bias vector. -/
  bias : Fin cOut → ℝ

/-- Zero-padded spatial sample lookup for 2D convolution on `(H, W)` feature maps. -/
def padSample {cIn H W : ℕ} (x : Fin cIn → Fin H → Fin W → ℝ)
    (padH padW : ℕ) (c : Fin cIn) (r : Fin H) (s : Fin W) (u : ℕ) (v : ℕ) : ℝ :=
  if hr : padH ≤ r.1 + u ∧ r.1 + u - padH < H then
    if hs : padW ≤ s.1 + v ∧ s.1 + v - padW < W then
      x c ⟨r.1 + u - padH, hr.2⟩ ⟨s.1 + v - padW, hs.2⟩
    else 0
  else 0

/-- Forward evaluation of a `Conv2dLayer` with zero-padding `(padH, padW)` and activation `act`. -/
def Conv2dLayer.eval {cIn cOut kH kW H W : ℕ} (L : Conv2dLayer cIn cOut kH kW)
    (padH padW : ℕ) (act : ℝ → ℝ) (x : Fin cIn → Fin H → Fin W → ℝ) :
    Fin cOut → Fin H → Fin W → ℝ :=
  fun k r s ↦ act
    ((∑ c : Fin cIn, ∑ u : Fin kH, ∑ v : Fin kW,
      L.weight k c u v * padSample x padH padW c r s u.1 v.1) + L.bias k)

/-- Input channel `c` is dead in `L` if all `cOut` outgoing `kH × kW` filters from channel `c`
are identically zero. -/
def Conv2dLayer.isZeroInputChannel {cIn cOut kH kW : ℕ}
    (L : Conv2dLayer cIn cOut kH kW) (c : Fin cIn) : Prop :=
  ∀ (k : Fin cOut) (u : Fin kH) (v : Fin kW), L.weight k c u v = 0

/-- Total number of filter weights `cOut * (cIn * (kH * kW))` in `L`. -/
def Conv2dLayer.weightCount {cIn cOut kH kW : ℕ} (_L : Conv2dLayer cIn cOut kH kW) : ℕ :=
  cOut * (cIn * (kH * kW))

/-- Number of non-zero filter weight entries in `L`. -/
noncomputable def Conv2dLayer.nonzeroWeightCount {cIn cOut kH kW : ℕ}
    (L : Conv2dLayer cIn cOut kH kW) : ℕ :=
  countPred (fun p : Fin cOut × Fin cIn × Fin kH × Fin kW ↦ L.weight p.1 p.2.1 p.2.2.1 p.2.2.2 ≠ 0)

/-- Number of active (non-zero) channel-wise groups in `L`. -/
noncomputable def Conv2dLayer.activeChannelGroupCount {cIn cOut kH kW : ℕ}
    (L : Conv2dLayer cIn cOut kH kW) : ℕ :=
  countPred (fun c : Fin cIn ↦ ¬ L.isZeroInputChannel c)

/-- Equivalence indexing 4D convolutional filter tensors `(k, c, u, v)` into `Fin N`. -/
def convIndexEquiv (cOut cIn kH kW : ℕ) :
    (Fin cOut × Fin cIn × Fin kH × Fin kW) ≃ Fin (cOut * (cIn * (kH * kW))) :=
  (Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv)).trans
    ((Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv)

/-- Flatten a 4D convolutional weight tensor into
`EuclideanSpace ℝ (Fin (cOut * (cIn * (kH * kW))))`. -/
noncomputable def convFlatten {cOut cIn kH kW : ℕ}
    (W : Fin cOut → Fin cIn → Fin kH → Fin kW → ℝ) :
    EuclideanSpace ℝ (Fin (cOut * (cIn * (kH * kW)))) :=
  WithLp.toLp 2 fun idx ↦
    let p := (convIndexEquiv cOut cIn kH kW).symm idx
    W p.1 p.2.1 p.2.2.1 p.2.2.2

/-- Unflatten a vector in `EuclideanSpace ℝ (Fin (cOut * (cIn * (kH * kW))))` into a 4D filter
tensor. -/
def convUnflatten {cOut cIn kH kW : ℕ}
    (v : EuclideanSpace ℝ (Fin (cOut * (cIn * (kH * kW))))) :
    Fin cOut → Fin cIn → Fin kH → Fin kW → ℝ :=
  fun k c u v_idx ↦ v (convIndexEquiv cOut cIn kH kW (k, c, u, v_idx))

lemma convUnflatten_convFlatten {cOut cIn kH kW : ℕ}
    (W : Fin cOut → Fin cIn → Fin kH → Fin kW → ℝ) :
    convUnflatten (convFlatten W) = W := by
  ext k c u v
  simp [convUnflatten, convFlatten]

lemma convFlatten_convUnflatten {cOut cIn kH kW : ℕ}
    (v : EuclideanSpace ℝ (Fin (cOut * (cIn * (kH * kW))))) :
    convFlatten (convUnflatten v) = v := by
  ext idx
  simp [convFlatten, convUnflatten]

/-- Channel-wise group of all `cOut * (kH * kW)` outgoing filter entries from input channel `c`. -/
def convChannelGroup (cOut cIn kH kW : ℕ) (c : Fin cIn) :
    Finset (Fin (cOut * (cIn * (kH * kW)))) :=
  Finset.univ.image fun p : Fin cOut × Fin kH × Fin kW ↦
    convIndexEquiv cOut cIn kH kW (p.1, c, p.2.1, p.2.2)

/-- Collection of all `cIn` channel-wise filter groups partitioning
`Fin (cOut * (cIn * (kH * kW)))`. -/
def convChannelGroups (cOut cIn kH kW : ℕ) :
    Finset (Finset (Fin (cOut * (cIn * (kH * kW))))) :=
  Finset.univ.image (convChannelGroup cOut cIn kH kW)

lemma mem_convChannelGroup {cOut cIn kH kW : ℕ} {c : Fin cIn}
    {idx : Fin (cOut * (cIn * (kH * kW)))} :
    idx ∈ convChannelGroup cOut cIn kH kW c ↔
      ∃ (k : Fin cOut) (u : Fin kH) (v : Fin kW),
        convIndexEquiv cOut cIn kH kW (k, c, u, v) = idx := by
  simp only [convChannelGroup, Finset.mem_image, Finset.mem_univ, true_and, Prod.exists]

lemma card_convChannelGroup (cOut cIn kH kW : ℕ) (c : Fin cIn) :
    (convChannelGroup cOut cIn kH kW c).card = cOut * (kH * kW) := by
  rw [convChannelGroup, Finset.card_image_of_injective]
  · simp [Fintype.card_prod]
  · intro p₁ p₂ h
    have hinj := (convIndexEquiv cOut cIn kH kW).injective h
    rcases p₁ with ⟨k₁, u₁, v₁⟩
    rcases p₂ with ⟨k₂, u₂, v₂⟩
    injection hinj with hk hrest
    injection hrest with _ hrest₂
    injection hrest₂ with hu hv
    exact Prod.ext hk (Prod.ext hu hv)

lemma convChannelGroups_pairwiseDisjoint (cOut cIn kH kW : ℕ) :
    (convChannelGroups cOut cIn kH kW :
      Set (Finset (Fin (cOut * (cIn * (kH * kW)))))).PairwiseDisjoint id := by
  intro g₁ hg₁ g₂ hg₂ hne
  simp only [Finset.mem_coe, convChannelGroups, Finset.mem_image, Finset.mem_univ,
    true_and] at hg₁ hg₂
  rcases hg₁ with ⟨c₁, rfl⟩
  rcases hg₂ with ⟨c₂, rfl⟩
  rw [Function.onFun, id_eq, id_eq, Finset.disjoint_left]
  intro idx h₁ h₂
  rcases mem_convChannelGroup.mp h₁ with ⟨k₁, u₁, v₁, rfl⟩
  rcases mem_convChannelGroup.mp h₂ with ⟨k₂, u₂, v₂, h₂⟩
  have hinj := (convIndexEquiv cOut cIn kH kW).injective h₂
  injection hinj with _ hrest
  injection hrest with hc _
  exact hne (by subst hc; rfl)

lemma convChannelGroups_biUnion (cOut cIn kH kW : ℕ) :
    (convChannelGroups cOut cIn kH kW).biUnion id = Finset.univ := by
  ext idx
  simp only [Finset.mem_biUnion, convChannelGroups, Finset.mem_image, Finset.mem_univ,
    true_and, id_eq, iff_true]
  let p := (convIndexEquiv cOut cIn kH kW).symm idx
  refine ⟨convChannelGroup cOut cIn kH kW p.2.1, ⟨p.2.1, rfl⟩, ?_⟩
  rw [mem_convChannelGroup]
  exact ⟨p.1, p.2.2.1, p.2.2.2, (convIndexEquiv cOut cIn kH kW).apply_symm_apply idx⟩

lemma groupRestrict_convFlatten_eq_zero_iff {cOut cIn kH kW : ℕ}
    (W : Fin cOut → Fin cIn → Fin kH → Fin kW → ℝ) (c : Fin cIn) :
    groupRestrict (convChannelGroup cOut cIn kH kW c) (convFlatten W) = 0 ↔
      ∀ (k : Fin cOut) (u : Fin kH) (v : Fin kW), W k c u v = 0 := by
  refine ⟨fun h k u v ↦ ?_, fun h ↦ ?_⟩
  · have hk := congrArg (fun z : EuclideanSpace ℝ (Fin (cOut * (cIn * (kH * kW)))) ↦
        z (convIndexEquiv cOut cIn kH kW (k, c, u, v))) h
    have hmem : convIndexEquiv cOut cIn kH kW (k, c, u, v) ∈ convChannelGroup cOut cIn kH kW c :=
      mem_convChannelGroup.mpr ⟨k, u, v, rfl⟩
    simpa [groupRestrict_apply, hmem, convFlatten] using hk
  · ext idx
    rw [groupRestrict_apply, PiLp.zero_apply]
    split_ifs with hmem
    · rcases mem_convChannelGroup.mp hmem with ⟨k, u, v, rfl⟩
      simpa [convFlatten] using h k u v
    · rfl

/-- Exact group zeroing of `Conv2dLayer` channel-wise outgoing filters under the weighted proximal
operator of the mixed $\ell_1/\ell_2$ penalty. -/
theorem weightedProx_mixedL1L2_conv_zero {cOut cIn kH kW : ℕ}
    {d : Fin (cOut * (cIn * (kH * kW))) → ℝ} (hd : ∀ idx, 0 < d idx) {α : ℝ} (hα : 0 < α)
    {lam : Finset (Fin (cOut * (cIn * (kH * kW)))) → ℝ}
    (hlam : ∀ g ∈ convChannelGroups cOut cIn kH kW, 0 ≤ lam g)
    (u : EuclideanSpace ℝ (Fin (cOut * (cIn * (kH * kW))))) (c : Fin cIn)
    (hle : ‖diagMulVec d (groupRestrict (convChannelGroup cOut cIn kH kW c) u)‖ ≤
      α * lam (convChannelGroup cOut cIn kH kW c)) :
    ∀ (k : Fin cOut) (u_idx : Fin kH) (v_idx : Fin kW),
      convUnflatten (weightedProx (Matrix.diagonal d) α
        (mixedL1L2 (convChannelGroups cOut cIn kH kW) lam) u) k c u_idx v_idx = 0 := by
  intro k u_idx v_idx
  have hg₀ : convChannelGroup cOut cIn kH kW c ∈ convChannelGroups cOut cIn kH kW := by
    simp [convChannelGroups]
  have hi : convIndexEquiv cOut cIn kH kW (k, c, u_idx, v_idx) ∈
      convChannelGroup cOut cIn kH kW c :=
    mem_convChannelGroup.mpr ⟨k, u_idx, v_idx, rfl⟩
  exact weightedProx_diagonal_mixedL1L2_group_zero hd hα
    (convChannelGroups_pairwiseDisjoint cOut cIn kH kW)
    (convChannelGroups_biUnion cOut cIn kH kW) hlam u hg₀ hle hi

/-- Exact group zeroing of `Conv2dLayer` channel-wise outgoing filters under the weighted proximal
operator of group MCP. -/
theorem weightedProx_groupMCP_conv_zero {cOut cIn kH kW : ℕ}
    {d : Fin (cOut * (cIn * (kH * kW))) → ℝ} (hd : ∀ idx, 0 < d idx) {α beta : ℝ}
    (hα : 0 < α) (hbeta : 0 < beta) (hdb : ∀ idx, α < beta * d idx)
    {lam : Finset (Fin (cOut * (cIn * (kH * kW)))) → ℝ}
    (hlam : ∀ g ∈ convChannelGroups cOut cIn kH kW, 0 ≤ lam g)
    (u : EuclideanSpace ℝ (Fin (cOut * (cIn * (kH * kW))))) (c : Fin cIn)
    (hle_unw : ‖groupRestrict (convChannelGroup cOut cIn kH kW c) u‖ ≤
      beta * lam (convChannelGroup cOut cIn kH kW c))
    (hle_w : ‖diagMulVec d (groupRestrict (convChannelGroup cOut cIn kH kW c) u)‖ ≤
      α * lam (convChannelGroup cOut cIn kH kW c)) :
    ∀ (k : Fin cOut) (u_idx : Fin kH) (v_idx : Fin kW),
      convUnflatten (weightedProx (Matrix.diagonal d) α
        (groupMCP (convChannelGroups cOut cIn kH kW) beta lam) u) k c u_idx v_idx = 0 := by
  intro k u_idx v_idx
  have hg₀ : convChannelGroup cOut cIn kH kW c ∈ convChannelGroups cOut cIn kH kW := by
    simp [convChannelGroups]
  have hi : convIndexEquiv cOut cIn kH kW (k, c, u_idx, v_idx) ∈
      convChannelGroup cOut cIn kH kW c :=
    mem_convChannelGroup.mpr ⟨k, u_idx, v_idx, rfl⟩
  exact weightedProx_diagonal_groupMCP_group_zero hd hα hbeta hdb
    (convChannelGroups_pairwiseDisjoint cOut cIn kH kW)
    (convChannelGroups_biUnion cOut cIn kH kW) hlam u hg₀ hle_unw hle_w hi

/-- A `Conv2dLayer` output depends only on input channels whose outgoing filter groups are not
all zero. -/
theorem Conv2dLayer.eval_congr_active {cIn cOut kH kW H W : ℕ}
    (L : Conv2dLayer cIn cOut kH kW) (padH padW : ℕ) (act : ℝ → ℝ)
    {x x' : Fin cIn → Fin H → Fin W → ℝ}
    (h : ∀ c : Fin cIn, ¬ L.isZeroInputChannel c → x c = x' c) :
    L.eval padH padW act x = L.eval padH padW act x' := by
  ext k r s
  unfold Conv2dLayer.eval
  congr 2
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  by_cases hc : L.isZeroInputChannel c
  · simp [hc k]
  · refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    simp [padSample, h c hc]

/-- Zero out all incoming filters and biases for output channels `k` where `¬ keep k`. -/
noncomputable def Conv2dLayer.zeroOutputChannels {cIn cOut kH kW : ℕ}
    (L : Conv2dLayer cIn cOut kH kW) (keep : Fin cOut → Prop) :
    Conv2dLayer cIn cOut kH kW := by
  classical
  exact
    { weight := fun k c u v ↦ if keep k then L.weight k c u v else 0
      bias := fun k ↦ if keep k then L.bias k else 0 }

lemma Conv2dLayer.eval_zeroOutputChannels_of_keep {cIn cOut kH kW H W : ℕ}
    (L : Conv2dLayer cIn cOut kH kW) (keep : Fin cOut → Prop)
    (padH padW : ℕ) (act : ℝ → ℝ) (x : Fin cIn → Fin H → Fin W → ℝ)
    {k : Fin cOut} (hk : keep k) :
    (L.zeroOutputChannels keep).eval padH padW act x k = L.eval padH padW act x k := by
  classical
  ext r s
  simp [Conv2dLayer.zeroOutputChannels, Conv2dLayer.eval, hk]

lemma Conv2dLayer.nonzeroWeightCount_zeroOutputChannels_le {cIn cOut kH kW : ℕ}
    (L : Conv2dLayer cIn cOut kH kW) (keep : Fin cOut → Prop) :
    (L.zeroOutputChannels keep).nonzeroWeightCount ≤ L.nonzeroWeightCount := by
  classical
  refine countPred_mono fun ⟨k, c, u, v⟩ hne ↦ ?_
  simp only [Conv2dLayer.zeroOutputChannels] at hne
  split_ifs at hne with hk
  · exact hne
  · exact absurd rfl hne

end ConvLayers

/-! ### Multi-Layer Networks, Right-to-Left Indirect Pruning, and Dense Compression -/

section MultiLayerNetworks

/-- First (leftmost) affine layer of an `ANNChain`. -/
def affineFirstLayer :
    ∀ {dIn dOut : ℕ}, ANNChain dIn dOut → Σ dNext, AffineLayer dIn dNext
  | _, _, .single L => ⟨_, L⟩
  | _, _, .cons L _ => ⟨_, L⟩

/-- Total number of weight entries (excluding biases) across all layers of an `ANNChain`. -/
def affineNetWeightCount : ∀ {dIn dOut : ℕ}, ANNChain dIn dOut → ℕ
  | _, _, .single L => affineWeightCount L
  | _, _, .cons L rest => affineWeightCount L + affineNetWeightCount rest

/-- Total number of non-zero weight entries across all layers of an `ANNChain`. -/
noncomputable def affineNetNonzeroWeightCount : ∀ {dIn dOut : ℕ}, ANNChain dIn dOut → ℕ
  | _, _, .single L => affineNonzeroWeightCount L
  | _, _, .cons L rest => affineNonzeroWeightCount L + affineNetNonzeroWeightCount rest

/-- Right-to-left indirect pruning for `ANNChain`: recursively prune downstream layers first, then
zero out incoming weights and biases of intermediate neurons whose downstream outgoing weights are
all zero. -/
noncomputable def affinePruneIndirect :
    ∀ {dIn dOut : ℕ}, ANNChain dIn dOut → ANNChain dIn dOut
  | _, _, .single L => .single L
  | _, _, .cons L rest =>
      let rest' := affinePruneIndirect rest
      let keep : Fin _ → Prop := fun m ↦ ¬ affineIsZeroInput (affineFirstLayer rest').2 m
      .cons (affineZeroOutputRows L keep) rest'

lemma affineFirstLayer_pruneIndirect_fst {dIn dOut : ℕ} (net : ANNChain dIn dOut) :
    (affineFirstLayer (affinePruneIndirect net)).1 = (affineFirstLayer net).1 := by
  cases net <;> rfl

lemma realize_congr_affineFirstLayer {dIn dOut : ℕ} (net : ANNChain dIn dOut)
    (act : ℝ → ℝ) {x x' : Fin dIn → ℝ}
    (h : ∀ j : Fin dIn, ¬ affineIsZeroInput (affineFirstLayer net).2 j → x j = x' j) :
    net.realize act x = net.realize act x' := by
  cases net with
  | single L => exact affineEval_congr_active L h
  | cons L rest =>
      simp only [ANNChain.realize_cons]
      rw [multidimAct_affineEval_congr_active L act h]

/-- Right-to-left indirect pruning preserves `ANNChain` realizations identically for every input
and activation function. -/
theorem realize_affinePruneIndirect {dIn dOut : ℕ} (net : ANNChain dIn dOut)
    (act : ℝ → ℝ) (x : Fin dIn → ℝ) :
    (affinePruneIndirect net).realize act x = net.realize act x := by
  induction net with
  | single L => rfl
  | cons L rest ih =>
      simp only [affinePruneIndirect, ANNChain.realize_cons]
      let keep : Fin _ → Prop :=
        fun m ↦ ¬ affineIsZeroInput (affineFirstLayer (affinePruneIndirect rest)).2 m
      have hcongr : (affinePruneIndirect rest).realize act
          (multidimAct act ((affineZeroOutputRows L keep).eval x)) =
          (affinePruneIndirect rest).realize act (multidimAct act (L.eval x)) := by
        refine realize_congr_affineFirstLayer (affinePruneIndirect rest) act fun m hm ↦ ?_
        simp only [multidimAct_apply]
        rw [affineEval_zeroOutputRows_of_keep L keep x hm]
      rw [hcongr, ih]

/-- Right-to-left indirect pruning never increases the number of non-zero weights in `ANNChain`. -/
theorem affineNetNonzeroWeightCount_pruneIndirect_le {dIn dOut : ℕ}
    (net : ANNChain dIn dOut) :
    affineNetNonzeroWeightCount (affinePruneIndirect net) ≤ affineNetNonzeroWeightCount net := by
  induction net with
  | single L => exact le_rfl
  | cons L rest ih =>
      simp only [affinePruneIndirect, affineNetNonzeroWeightCount]
      exact Nat.add_le_add (affineNonzeroWeightCount_zeroOutputRows_le L _) ih

/-- Auxiliary dense subnetwork compression removing all dead input and hidden neurons. -/
noncomputable def affineCompressAux :
    ∀ {dIn dOut : ℕ}, ANNChain dIn dOut →
      Σ (activeIn : Finset (Fin dIn)), ANNChain activeIn.card dOut
  | _, _, .single L =>
      let S := affineActiveInputs L
      ⟨S, .single (affineRestrictInput L S)⟩
  | _, _, .cons L rest =>
      let res := affineCompressAux rest
      let L_mid := affineRestrictOutput L res.1
      let S := affineActiveInputs L_mid
      ⟨S, .cons (affineRestrictInput L_mid S) res.2⟩

/-- Dense subnetwork compression of an `ANNChain` preserving input/output dimensions while
removing all dead hidden neurons. -/
noncomputable def affineCompress :
    ∀ {dIn dOut : ℕ}, ANNChain dIn dOut → ANNChain dIn dOut
  | _, _, .single L => .single L
  | _, _, .cons L rest =>
      let res := affineCompressAux rest
      .cons (affineRestrictOutput L res.1) res.2

lemma realize_affineCompressAux {dIn dOut : ℕ} (net : ANNChain dIn dOut)
    (act : ℝ → ℝ) (x : Fin dIn → ℝ) :
    (affineCompressAux net).2.realize act
        (fun i ↦ x ((affineCompressAux net).1.equivFin.symm i).1) =
      net.realize act x := by
  induction net with
  | single L => exact affineEval_restrictInput_active L x
  | cons L rest ih =>
      let L_mid := affineRestrictOutput L (affineCompressAux rest).1
      let S := affineActiveInputs L_mid
      change (affineCompressAux rest).2.realize act
          (multidimAct act ((affineRestrictInput L_mid S).eval
            fun i ↦ x (S.equivFin.symm i).1)) =
        rest.realize act (multidimAct act (L.eval x))
      rw [affineEval_restrictInput_active L_mid x,
        multidimAct_affineEval_restrictOutput L (affineCompressAux rest).1 act x]
      exact ih (multidimAct act (L.eval x))

/-- Dense subnetwork compression preserves `ANNChain` realizations identically for all inputs
and activation functions. -/
theorem realize_affineCompress {dIn dOut : ℕ} (net : ANNChain dIn dOut)
    (act : ℝ → ℝ) (x : Fin dIn → ℝ) :
    (affineCompress net).realize act x = net.realize act x := by
  cases net with
  | single L => rfl
  | cons L rest =>
      simp only [affineCompress, ANNChain.realize_cons, multidimAct_affineEval_restrictOutput]
      exact realize_affineCompressAux rest act (multidimAct act (L.eval x))

lemma paramCount_affineCompressAux_le {dIn dOut : ℕ} (net : ANNChain dIn dOut) :
    (affineCompressAux net).2.paramCount ≤ net.paramCount := by
  induction net with
  | single L =>
      simp only [affineCompressAux, ANNChain.paramCount_single]
      exact Nat.mul_le_mul_left _
        (Nat.succ_le_succ ((Finset.card_le_univ _).trans_eq (Finset.card_fin _)))
  | @cons dIn₁ dMid₁ dOut₁ L rest ih =>
      simp only [affineCompressAux, ANNChain.paramCount_cons]
      have hmid := (Finset.card_le_univ (affineCompressAux rest).1).trans_eq
        (Finset.card_fin dMid₁)
      have hin := (Finset.card_le_univ
        (affineActiveInputs (affineRestrictOutput L (affineCompressAux rest).1))).trans_eq
        (Finset.card_fin dIn₁)
      exact Nat.add_le_add (Nat.mul_le_mul hmid (Nat.succ_le_succ hin)) ih

/-- Dense subnetwork compression never increases the total parameter count `ANNChain.paramCount`,
and strictly reduces it whenever any hidden layer has fewer active neurons than its original
width. -/
theorem paramCount_affineCompress_le {dIn dOut : ℕ} (net : ANNChain dIn dOut) :
    (affineCompress net).paramCount ≤ net.paramCount := by
  cases net with
  | single L => exact le_rfl
  | cons L rest =>
      rename_i dMid₁; simp only [affineCompress, ANNChain.paramCount_cons]
      have hmid := (Finset.card_le_univ (affineCompressAux rest).1).trans_eq (Finset.card_fin dMid₁)
      exact Nat.add_le_add (Nat.mul_le_mul_right _ hmid) (paramCount_affineCompressAux_le rest)

lemma affineNetWeightCount_compressAux_le {dIn dOut : ℕ} (net : ANNChain dIn dOut) :
    affineNetWeightCount (affineCompressAux net).2 ≤ affineNetWeightCount net := by
  induction net with
  | single L =>
      dsimp only [affineCompressAux, affineNetWeightCount, affineWeightCount]
      exact Nat.mul_le_mul_left _ ((Finset.card_le_univ _).trans_eq (Finset.card_fin _))
  | @cons dIn₁ dMid₁ dOut₁ L rest ih =>
      dsimp only [affineCompressAux, affineNetWeightCount, affineWeightCount]
      exact Nat.add_le_add (Nat.mul_le_mul
        ((Finset.card_le_univ _).trans_eq (Finset.card_fin dMid₁))
        ((Finset.card_le_univ _).trans_eq (Finset.card_fin dIn₁))) ih

/-- Dense subnetwork compression reduces total weight count whenever any hidden layer has fewer
active neurons than its original width. -/
theorem affineNetWeightCount_compress_le {dIn dOut : ℕ} (net : ANNChain dIn dOut) :
    affineNetWeightCount (affineCompress net) ≤ affineNetWeightCount net := by
  cases net with
  | single L => exact le_rfl
  | cons L rest =>
      rename_i dMid₁; dsimp only [affineCompress, affineNetWeightCount, affineWeightCount]
      exact Nat.add_le_add (Nat.mul_le_mul_right _
        ((Finset.card_le_univ _).trans_eq (Finset.card_fin dMid₁)))
        (affineNetWeightCount_compressAux_le rest)

/-- Multi-layer convolutional network (`depth ≥ 1`) with shared kernel size `(kH, kW)`. -/
inductive ConvNet (kH kW : ℕ) : ℕ → ℕ → Type where
  | single {cIn cOut : ℕ} (layer : Conv2dLayer cIn cOut kH kW) : ConvNet kH kW cIn cOut
  | cons {cIn cMid cOut : ℕ} (layer : Conv2dLayer cIn cMid kH kW)
      (rest : ConvNet kH kW cMid cOut) : ConvNet kH kW cIn cOut

/-- Forward evaluation of a `ConvNet` with padding `(padH, padW)` and activation `act`. -/
def ConvNet.eval {kH kW H W : ℕ} (padH padW : ℕ) (act : ℝ → ℝ) :
    ∀ {cIn cOut : ℕ}, ConvNet kH kW cIn cOut →
      (Fin cIn → Fin H → Fin W → ℝ) → (Fin cOut → Fin H → Fin W → ℝ)
  | _, _, .single L => L.eval padH padW act
  | _, _, .cons L rest => fun x ↦ rest.eval padH padW act (L.eval padH padW act x)

/-- First (leftmost) convolutional layer of a `ConvNet`. -/
def ConvNet.firstLayer {kH kW : ℕ} :
    ∀ {cIn cOut : ℕ}, ConvNet kH kW cIn cOut → Σ cNext, Conv2dLayer cIn cNext kH kW
  | _, _, .single L => ⟨_, L⟩
  | _, _, .cons L _ => ⟨_, L⟩

/-- Total number of filter weights in a `ConvNet`. -/
def ConvNet.weightCount {kH kW : ℕ} : ∀ {cIn cOut : ℕ}, ConvNet kH kW cIn cOut → ℕ
  | _, _, .single L => L.weightCount
  | _, _, .cons L rest => L.weightCount + rest.weightCount

/-- Total number of non-zero filter weights in a `ConvNet`. -/
noncomputable def ConvNet.nonzeroWeightCount {kH kW : ℕ} :
    ∀ {cIn cOut : ℕ}, ConvNet kH kW cIn cOut → ℕ
  | _, _, .single L => L.nonzeroWeightCount
  | _, _, .cons L rest => L.nonzeroWeightCount + rest.nonzeroWeightCount

/-- Right-to-left indirect pruning for `ConvNet`: recursively prune downstream layers from right
to left, then zero out incoming filters and biases of channels whose downstream outgoing filters
are all zero. -/
noncomputable def ConvNet.pruneIndirect {kH kW : ℕ} :
    ∀ {cIn cOut : ℕ}, ConvNet kH kW cIn cOut → ConvNet kH kW cIn cOut
  | _, _, .single L => .single L
  | _, _, .cons L rest =>
      let rest' := rest.pruneIndirect
      let keep : Fin _ → Prop := fun c ↦ ¬ rest'.firstLayer.2.isZeroInputChannel c
      .cons (L.zeroOutputChannels keep) rest'

lemma ConvNet.eval_congr_firstLayer {kH kW H W cIn cOut : ℕ} (net : ConvNet kH kW cIn cOut)
    (padH padW : ℕ) (act : ℝ → ℝ) {x x' : Fin cIn → Fin H → Fin W → ℝ}
    (h : ∀ c : Fin cIn, ¬ net.firstLayer.2.isZeroInputChannel c → x c = x' c) :
    net.eval padH padW act x = net.eval padH padW act x' := by
  cases net with
  | single L => exact L.eval_congr_active padH padW act h
  | cons L rest =>
      simp only [ConvNet.eval]
      rw [L.eval_congr_active padH padW act h]

/-- Right-to-left indirect pruning preserves `ConvNet` predictions identically for every input
feature map and activation function. -/
theorem ConvNet.eval_pruneIndirect {kH kW H W cIn cOut : ℕ} (net : ConvNet kH kW cIn cOut)
    (padH padW : ℕ) (act : ℝ → ℝ) (x : Fin cIn → Fin H → Fin W → ℝ) :
    net.pruneIndirect.eval padH padW act x = net.eval padH padW act x := by
  induction net with
  | single L => rfl
  | cons L rest ih =>
      simp only [ConvNet.pruneIndirect, ConvNet.eval]
      have hcongr : rest.pruneIndirect.eval padH padW act
          ((L.zeroOutputChannels
            fun c ↦ ¬ rest.pruneIndirect.firstLayer.2.isZeroInputChannel c).eval
            padH padW act x) =
          rest.pruneIndirect.eval padH padW act (L.eval padH padW act x) := by
        refine rest.pruneIndirect.eval_congr_firstLayer padH padW act fun c hc ↦ ?_
        exact L.eval_zeroOutputChannels_of_keep _ padH padW act x hc
      rw [hcongr, ih]

/-- Right-to-left indirect pruning never increases the number of non-zero filter weights in
`ConvNet`. -/
theorem ConvNet.nonzeroWeightCount_pruneIndirect_le {kH kW cIn cOut : ℕ}
    (net : ConvNet kH kW cIn cOut) :
    net.pruneIndirect.nonzeroWeightCount ≤ net.nonzeroWeightCount := by
  induction net with
  | single L => exact le_rfl
  | cons L rest ih =>
      simp only [ConvNet.pruneIndirect, ConvNet.nonzeroWeightCount]
      exact Nat.add_le_add (L.nonzeroWeightCount_zeroOutputChannels_le _) ih

/-- Active (non-zero outgoing) input channel indices of `L`. -/
noncomputable def Conv2dLayer.activeChannels {cIn cOut kH kW : ℕ}
    (L : Conv2dLayer cIn cOut kH kW) : Finset (Fin cIn) := by
  classical
  exact Finset.univ.filter fun c ↦ ¬ L.isZeroInputChannel c

lemma Conv2dLayer.not_mem_activeChannels_iff {cIn cOut kH kW : ℕ}
    (L : Conv2dLayer cIn cOut kH kW) (c : Fin cIn) :
    c ∉ L.activeChannels ↔ L.isZeroInputChannel c := by
  classical
  unfold Conv2dLayer.activeChannels
  simp [Finset.mem_filter]

/-- Restrict a `Conv2dLayer` to a subset `S` of input channels. -/
noncomputable def Conv2dLayer.restrictInput {cIn cOut kH kW : ℕ} (L : Conv2dLayer cIn cOut kH kW)
    (S : Finset (Fin cIn)) : Conv2dLayer S.card cOut kH kW where
  weight := fun k i u v ↦ L.weight k (S.equivFin.symm i).1 u v
  bias := L.bias

/-- Restrict a `Conv2dLayer` to a subset `S` of output channels. -/
noncomputable def Conv2dLayer.restrictOutput {cIn cOut kH kW : ℕ} (L : Conv2dLayer cIn cOut kH kW)
    (S : Finset (Fin cOut)) : Conv2dLayer cIn S.card kH kW where
  weight := fun m c u v ↦ L.weight (S.equivFin.symm m).1 c u v
  bias := fun m ↦ L.bias (S.equivFin.symm m).1

lemma Conv2dLayer.eval_restrictInput_active {cIn cOut kH kW H W : ℕ}
    (L : Conv2dLayer cIn cOut kH kW) (padH padW : ℕ) (act : ℝ → ℝ)
    (x : Fin cIn → Fin H → Fin W → ℝ) :
    (L.restrictInput L.activeChannels).eval padH padW act
        (fun i ↦ x (L.activeChannels.equivFin.symm i).1) =
      L.eval padH padW act x := by
  ext k r s
  dsimp only [Conv2dLayer.restrictInput, Conv2dLayer.eval]
  congr 2
  have hpad : ∀ i : Fin L.activeChannels.card, ∀ u v,
      padSample (fun i ↦ x (L.activeChannels.equivFin.symm i).1) padH padW i r s u v =
        padSample x padH padW (L.activeChannels.equivFin.symm i).1 r s u v := fun _ _ _ ↦ rfl
  simp_rw [hpad]
  calc (∑ i : Fin L.activeChannels.card, ∑ u : Fin kH, ∑ v : Fin kW,
        L.weight k (L.activeChannels.equivFin.symm i).1 u v *
          padSample x padH padW (L.activeChannels.equivFin.symm i).1 r s u.1 v.1)
      = ∑ a : L.activeChannels, ∑ u : Fin kH, ∑ v : Fin kW,
          L.weight k a.1 u v * padSample x padH padW a.1 r s u.1 v.1 :=
        Equiv.sum_comp L.activeChannels.equivFin.symm (fun a : L.activeChannels ↦
          ∑ u : Fin kH, ∑ v : Fin kW,
            L.weight k a.1 u v * padSample x padH padW a.1 r s u.1 v.1)
    _ = ∑ c ∈ L.activeChannels, ∑ u : Fin kH, ∑ v : Fin kW,
          L.weight k c u v * padSample x padH padW c r s u.1 v.1 :=
        Finset.sum_coe_sort L.activeChannels (fun c ↦
          ∑ u : Fin kH, ∑ v : Fin kW,
            L.weight k c u v * padSample x padH padW c r s u.1 v.1)
    _ = ∑ c : Fin cIn, ∑ u : Fin kH, ∑ v : Fin kW,
          L.weight k c u v * padSample x padH padW c r s u.1 v.1 := by
        refine Finset.sum_subset (Finset.subset_univ _) fun c _ hc_not ↦ ?_
        have hc0 : L.isZeroInputChannel c := (L.not_mem_activeChannels_iff c).mp hc_not
        simp [hc0 k]

lemma Conv2dLayer.eval_restrictOutput {cIn cOut kH kW H W : ℕ}
    (L : Conv2dLayer cIn cOut kH kW) (S : Finset (Fin cOut))
    (padH padW : ℕ) (act : ℝ → ℝ) (x : Fin cIn → Fin H → Fin W → ℝ) :
    (L.restrictOutput S).eval padH padW act x =
      fun m ↦ L.eval padH padW act x (S.equivFin.symm m).1 := rfl

/-- Auxiliary dense subnetwork compression for `ConvNet` removing all dead input and hidden
channels. -/
noncomputable def ConvNet.compressAux {kH kW : ℕ} :
    ∀ {cIn cOut : ℕ}, ConvNet kH kW cIn cOut →
      Σ (activeIn : Finset (Fin cIn)), ConvNet kH kW activeIn.card cOut
  | _, _, .single L =>
      ⟨L.activeChannels, .single (L.restrictInput L.activeChannels)⟩
  | _, _, .cons L rest =>
      let res := rest.compressAux
      let L_mid := L.restrictOutput res.1
      ⟨L_mid.activeChannels, .cons (L_mid.restrictInput L_mid.activeChannels) res.2⟩

/-- Dense subnetwork compression of a `ConvNet` preserving external input/output channels while
removing all dead hidden channels to form a smaller dense network. -/
noncomputable def ConvNet.compress {kH kW : ℕ} :
    ∀ {cIn cOut : ℕ}, ConvNet kH kW cIn cOut → ConvNet kH kW cIn cOut
  | _, _, .single L => .single L
  | _, _, .cons L rest =>
      let res := rest.compressAux
      .cons (L.restrictOutput res.1) res.2

lemma ConvNet.eval_compressAux {kH kW H W cIn cOut : ℕ} (net : ConvNet kH kW cIn cOut)
    (padH padW : ℕ) (act : ℝ → ℝ) (x : Fin cIn → Fin H → Fin W → ℝ) :
    net.compressAux.2.eval padH padW act (fun i ↦ x (net.compressAux.1.equivFin.symm i).1) =
      net.eval padH padW act x := by
  induction net with
  | single L => exact L.eval_restrictInput_active padH padW act x
  | cons L rest ih =>
      let L_mid := L.restrictOutput rest.compressAux.1
      change rest.compressAux.2.eval padH padW act
          ((L_mid.restrictInput L_mid.activeChannels).eval padH padW act
            fun i ↦ x (L_mid.activeChannels.equivFin.symm i).1) =
        rest.eval padH padW act (L.eval padH padW act x)
      rw [Conv2dLayer.eval_restrictInput_active, Conv2dLayer.eval_restrictOutput]
      exact ih (L.eval padH padW act x)

/-- Dense subnetwork compression preserves `ConvNet` predictions identically for all inputs
and activation functions. -/
theorem ConvNet.eval_compress {kH kW H W cIn cOut : ℕ} (net : ConvNet kH kW cIn cOut)
    (padH padW : ℕ) (act : ℝ → ℝ) (x : Fin cIn → Fin H → Fin W → ℝ) :
    net.compress.eval padH padW act x = net.eval padH padW act x := by
  cases net with
  | single L => rfl
  | cons L rest =>
      dsimp only [ConvNet.compress, ConvNet.eval]
      exact rest.eval_compressAux padH padW act (L.eval padH padW act x)

lemma ConvNet.weightCount_compressAux_le {kH kW cIn cOut : ℕ}
    (net : ConvNet kH kW cIn cOut) :
    net.compressAux.2.weightCount ≤ net.weightCount := by
  induction net with
  | single L =>
      dsimp only [ConvNet.compressAux, ConvNet.weightCount, Conv2dLayer.weightCount]
      exact Nat.mul_le_mul_left _
        (Nat.mul_le_mul_right _ ((Finset.card_le_univ _).trans_eq (Finset.card_fin _)))
  | @cons cIn₁ cMid₁ cOut₁ L rest ih =>
      dsimp only [ConvNet.compressAux, ConvNet.weightCount, Conv2dLayer.weightCount]
      have h1 : rest.compressAux.1.card *
          ((L.restrictOutput rest.compressAux.1).activeChannels.card * (kH * kW)) ≤
          cMid₁ * (cIn₁ * (kH * kW)) :=
        Nat.mul_le_mul
          ((Finset.card_le_univ _).trans_eq (Finset.card_fin cMid₁))
          (Nat.mul_le_mul_right _ ((Finset.card_le_univ _).trans_eq (Finset.card_fin cIn₁)))
      exact Nat.add_le_add h1 ih

/-- Dense subnetwork compression reduces total filter weight count whenever any hidden layer has
fewer active channels than its original width. -/
theorem ConvNet.weightCount_compress_le {kH kW cIn cOut : ℕ}
    (net : ConvNet kH kW cIn cOut) :
    net.compress.weightCount ≤ net.weightCount := by
  cases net with
  | single L => exact le_rfl
  | cons L rest =>
      rename_i cMid₁
      dsimp only [ConvNet.compress, ConvNet.weightCount, Conv2dLayer.weightCount]
      have h1 : rest.compressAux.1.card * (cIn * (kH * kW)) ≤
          cMid₁ * (cIn * (kH * kW)) :=
        Nat.mul_le_mul_right _ ((Finset.card_le_univ _).trans_eq (Finset.card_fin cMid₁))
      exact Nat.add_le_add h1 rest.weightCount_compressAux_le

end MultiLayerNetworks

/-! ### Concrete Formalization of Figure 1 and Figure 4 (Appendix C.3) -/

section ConcreteArchitectures

/-- 2D convolutional layer with `3` input channels, `2` output channels, and `3 × 3` filters
whose second input channel (`c = 1`) is identically zero and whose remaining channels have unit
filters. -/
def fig1ConvLayer : Conv2dLayer 3 2 3 3 where
  weight := fun _ c _ _ ↦ if c = 1 then 0 else 1
  bias := fun _ ↦ 0

/-- The second input channel (`c = 1`) of `fig1ConvLayer` is dead. -/
theorem fig1ConvLayer_zero_channel_one : fig1ConvLayer.isZeroInputChannel 1 := by
  intro k u v
  simp [fig1ConvLayer]

/-- `fig1ConvLayer` evaluation is independent of the dead channel `x 1`. -/
theorem fig1ConvLayer_eval_indep_channel_one {H W : ℕ} (padH padW : ℕ) (act : ℝ → ℝ)
    {x x' : Fin 3 → Fin H → Fin W → ℝ} (h0 : x 0 = x' 0) (h2 : x 2 = x' 2) :
    fig1ConvLayer.eval padH padW act x = fig1ConvLayer.eval padH padW act x' := by
  refine fig1ConvLayer.eval_congr_active padH padW act fun c _ ↦ ?_
  fin_cases c
  · exact h0
  · exact absurd fig1ConvLayer_zero_channel_one ‹_›
  · exact h2

/-- `fig1ConvLayer` has `36` non-zero filter weights out of `54` (`4` active `3 × 3` filters). -/
theorem fig1ConvLayer_nonzeroWeightCount :
    fig1ConvLayer.nonzeroWeightCount = 36 := by
  classical
  have h1 : fig1ConvLayer.nonzeroWeightCount =
      countPred (fun q : (Fin 3 × Fin 2) × (Fin 3 × Fin 3) ↦
        fig1ConvLayer.weight q.1.2 q.1.1 q.2.1 q.2.2 ≠ 0) := by
    unfold Conv2dLayer.nonzeroWeightCount countPred
    refine Finset.card_bij (fun p _ ↦ ((p.2.1, p.1), p.2.2)) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
    · intro p₁ _ p₂ _ h
      rcases p₁ with ⟨k₁, c₁, u₁, v₁⟩
      rcases p₂ with ⟨k₂, c₂, u₂, v₂⟩
      injection h with h1 h2
      injection h1 with hc hk
      injection h2 with hu hv
      subst hk; subst hc; subst hu; subst hv; rfl
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      exact ⟨(q.1.2, q.1.1, q.2), by simpa using hq, rfl⟩
  rw [h1]
  have hprod :
      countPred (fun q : (Fin 3 × Fin 2) × (Fin 3 × Fin 3) ↦
        fig1ConvLayer.weight q.1.2 q.1.1 q.2.1 q.2.2 ≠ 0) =
      countPred (fun q : (Fin 3 × Fin 2) × (Fin 3 × Fin 3) ↦ q.1.1 ≠ 1) := by
    refine countPred_congr fun q ↦ ?_
    simp [fig1ConvLayer]
  rw [hprod, countPred_prod_left (p := fun p : Fin 3 × Fin 2 ↦ p.1 ≠ 1)]
  have hcard : countPred (fun p : Fin 3 × Fin 2 ↦ p.1 ≠ 1) = 4 := by
    unfold countPred
    rw [Finset.card_filter, Fintype.sum_prod_type]
    simp [Fin.sum_univ_three, Fin.sum_univ_two]
  rw [hcard]
  simp [Fintype.card_prod]

/-- Layer 1 of the two-layer indirect-pruning convolutional witness: `4` input channels, `3` output
channels, `3 × 3` filters, with Group 3 (`c = 2`) zeroed directly (`25%` group sparsity, leaving
`9/12 = 75%` non-zero filters = `81/108` weights). -/
def fig4Layer1 : Conv2dLayer 4 3 3 3 where
  weight := fun _ c _ _ ↦ if c = 2 then 0 else 1
  bias := fun _ ↦ 0

/-- Layer 2 of the two-layer indirect-pruning convolutional witness: `3` input channels, `2` output
channels, `3 × 3` filters, with Group 2 (`c = 1`) zeroed directly. -/
def fig4Layer2 : Conv2dLayer 3 2 3 3 where
  weight := fun _ c _ _ ↦ if c = 1 then 0 else 1
  bias := fun _ ↦ 0

/-- The 2-layer convolutional network `4 → 3 → 2` channels exhibiting indirect channel pruning. -/
def fig4ConvNet : ConvNet 3 3 4 2 :=
  .cons fig4Layer1 (.single fig4Layer2)

/-- Direct outgoing-group pruning of `fig4Layer1` leaves `81` non-zero weights out of `108`
(`75%`). -/
theorem fig4Layer1_direct_nonzeroWeightCount :
    fig4Layer1.nonzeroWeightCount = 81 ∧ fig4Layer1.weightCount = 108 := by
  classical
  refine ⟨?_, by decide⟩
  have h1 : fig4Layer1.nonzeroWeightCount =
      countPred (fun q : (Fin 3 × Fin 4) × (Fin 3 × Fin 3) ↦
        fig4Layer1.weight q.1.1 q.1.2 q.2.1 q.2.2 ≠ 0) := by
    unfold Conv2dLayer.nonzeroWeightCount countPred
    refine Finset.card_bij (fun p _ ↦ ((p.1, p.2.1), p.2.2)) ?_ ?_ ?_
    · intro p hp; simpa using hp
    · intro p₁ _ p₂ _ h
      rcases p₁ with ⟨k₁, c₁, u₁, v₁⟩
      rcases p₂ with ⟨k₂, c₂, u₂, v₂⟩
      injection h with h1 h2
      injection h1 with hk hc
      injection h2 with hu hv
      subst hk; subst hc; subst hu; subst hv; rfl
    · intro q hq
      exact ⟨(q.1.1, q.1.2, q.2), by simpa using hq, rfl⟩
  rw [h1]
  have hprod :
      countPred (fun q : (Fin 3 × Fin 4) × (Fin 3 × Fin 3) ↦
        fig4Layer1.weight q.1.1 q.1.2 q.2.1 q.2.2 ≠ 0) =
      countPred (fun q : (Fin 3 × Fin 4) × (Fin 3 × Fin 3) ↦ q.1.2 ≠ 2) := by
    refine countPred_congr fun q ↦ ?_
    simp [fig4Layer1]
  rw [hprod, countPred_prod_left (p := fun p : Fin 3 × Fin 4 ↦ p.2 ≠ 2)]
  have hcard : countPred (fun p : Fin 3 × Fin 4 ↦ p.2 ≠ 2) = 9 := by
    unfold countPred
    rw [Finset.card_filter, Fintype.sum_prod_type]
    simp [Fin.sum_univ_four]
  rw [hcard]
  simp [Fintype.card_prod]

/-- After right-to-left indirect pruning (`fig4ConvNet.pruneIndirect`), Layer 1 retains only `54`
non-zero filter weights out of `108` (`50%`, i.e., `6` of `12` filters), compared to `81/108`
(`75%`) under direct pruning alone. -/
theorem fig4_indirect_layer1_nonzeroWeightCount :
    ∃ (L1_pruned : Conv2dLayer 4 3 3 3) (L2_pruned : Conv2dLayer 3 2 3 3),
      fig4ConvNet.pruneIndirect = .cons L1_pruned (.single L2_pruned) ∧
        L1_pruned.nonzeroWeightCount = 54 ∧
        2 * L1_pruned.nonzeroWeightCount = fig4Layer1.weightCount := by
  classical
  let keep : Fin 3 → Prop := fun c ↦ ¬ fig4Layer2.isZeroInputChannel c
  have hkeep_iff : ∀ k : Fin 3, keep k ↔ k ≠ 1 := by
    intro k
    refine ⟨fun hk h1 ↦ hk (h1 ▸ fun _ _ _ ↦ rfl), fun hne hzero ↦ ?_⟩
    have h0 := hzero 0 0 0
    simp only [fig4Layer2, hne, ↓reduceIte] at h0
    exact one_ne_zero h0
  have hcnt : (fig4Layer1.zeroOutputChannels keep).nonzeroWeightCount = 54 := by
    have h1 : (fig4Layer1.zeroOutputChannels keep).nonzeroWeightCount =
        countPred (fun q : (Fin 3 × Fin 4) × (Fin 3 × Fin 3) ↦
          (fig4Layer1.zeroOutputChannels keep).weight q.1.1 q.1.2 q.2.1 q.2.2 ≠ 0) := by
      unfold Conv2dLayer.nonzeroWeightCount countPred
      refine Finset.card_bij (fun p _ ↦ ((p.1, p.2.1), p.2.2)) ?_ ?_ ?_
      · intro p hp; simpa using hp
      · intro p₁ _ p₂ _ h
        rcases p₁ with ⟨k₁, c₁, u₁, v₁⟩
        rcases p₂ with ⟨k₂, c₂, u₂, v₂⟩
        injection h with h1 h2
        injection h1 with hk hc
        injection h2 with hu hv
        subst hk; subst hc; subst hu; subst hv; rfl
      · intro q hq
        exact ⟨(q.1.1, q.1.2, q.2), by simpa using hq, rfl⟩
    rw [h1]
    have hprod :
        countPred (fun q : (Fin 3 × Fin 4) × (Fin 3 × Fin 3) ↦
          (fig4Layer1.zeroOutputChannels keep).weight q.1.1 q.1.2 q.2.1 q.2.2 ≠ 0) =
        countPred (fun q : (Fin 3 × Fin 4) × (Fin 3 × Fin 3) ↦ q.1.1 ≠ 1 ∧ q.1.2 ≠ 2) := by
      refine countPred_congr fun q ↦ ?_
      simp only [Conv2dLayer.zeroOutputChannels, fig4Layer1, ne_eq]
      split_ifs with hk hc
      · simp [hc]
      · exact ⟨fun _ ↦ ⟨(hkeep_iff q.1.1).mp hk, hc⟩, fun _ ↦ one_ne_zero⟩
      · simp [mt (hkeep_iff q.1.1).mpr hk]
    rw [hprod, countPred_prod_left (p := fun p : Fin 3 × Fin 4 ↦ p.1 ≠ 1 ∧ p.2 ≠ 2)]
    have hcard : countPred (fun p : Fin 3 × Fin 4 ↦ p.1 ≠ 1 ∧ p.2 ≠ 2) = 6 := by
      unfold countPred
      rw [Finset.card_filter, Fintype.sum_prod_type]
      simp [Fin.sum_univ_three, Fin.sum_univ_four]
    rw [hcard]
    simp [Fintype.card_prod]
  have hwc : fig4Layer1.weightCount = 108 := by decide
  refine ⟨fig4Layer1.zeroOutputChannels keep, fig4Layer2, rfl, hcnt, ?_⟩
  rw [hcnt, hwc]

/-- Functional equivalence and strict parameter reduction of `fig4ConvNet` under indirect
pruning and dense subnetwork compression. -/
theorem fig4_prune_and_compress_sound {H W : ℕ} (padH padW : ℕ) (act : ℝ → ℝ)
    (x : Fin 4 → Fin H → Fin W → ℝ) :
    fig4ConvNet.pruneIndirect.eval padH padW act x = fig4ConvNet.eval padH padW act x ∧
      fig4ConvNet.compress.eval padH padW act x = fig4ConvNet.eval padH padW act x ∧
      fig4ConvNet.compress.weightCount = 108 ∧
      fig4ConvNet.compress.weightCount < fig4ConvNet.weightCount := by
  have hcard : fig4Layer2.activeChannels.card = 2 := by
    classical
    unfold Conv2dLayer.activeChannels
    rw [Finset.card_filter, Fin.sum_univ_three]
    have h0 : ¬ fig4Layer2.isZeroInputChannel 0 := by
      intro h; have := h 0 0 0; simp [fig4Layer2] at this
    have h1 : fig4Layer2.isZeroInputChannel 1 := by
      intro k u v; simp [fig4Layer2]
    have h2 : ¬ fig4Layer2.isZeroInputChannel 2 := by
      intro h; have := h 0 0 0; simp [fig4Layer2] at this
    simp [h0, h1, h2]
  have hcomp : fig4ConvNet.compress.weightCount = 108 := by
    dsimp only [fig4ConvNet, ConvNet.compress, ConvNet.compressAux, ConvNet.weightCount,
      Conv2dLayer.weightCount]
    rw [hcard]
  have horig : fig4ConvNet.weightCount = 162 := by decide
  exact ⟨fig4ConvNet.eval_pruneIndirect padH padW act x,
    fig4ConvNet.eval_compress padH padW act x, hcomp, by omega⟩

/-- Layer 1 of the `4 → 3 → 2` `ANNChain` indirect-pruning witness: input `j = 2` has all
outgoing weights zero (`9 / 12 = 75%` direct non-zero weights). -/
def figIndirectLayer1 : AffineLayer 4 3 where
  weight := Matrix.of fun _ j ↦ if j = 2 then 0 else 1
  bias := fun _ ↦ 0

/-- Layer 2 of the `4 → 3 → 2` `ANNChain` indirect-pruning witness: hidden neuron `m = 1` has
all outgoing weights zero. -/
def figIndirectLayer2 : AffineLayer 3 2 where
  weight := Matrix.of fun _ m ↦ if m = 1 then 0 else 1
  bias := fun _ ↦ 0

/-- Concrete 2-layer `ANNChain 4 2` (`4 → 3 → 2`) witness for indirect pruning and dense
compression. -/
def figIndirectANNChain : ANNChain 4 2 :=
  .cons figIndirectLayer1 (.single figIndirectLayer2)

/-- Direct outgoing-group pruning of `figIndirectLayer1` leaves `9 / 12` (`75%`) non-zero weights,
whereas right-to-left indirect pruning (`affinePruneIndirect figIndirectANNChain`) reduces Layer 1
to `6 / 12` (`50%`) non-zero weights. -/
theorem figIndirect_layer1_nonzeroWeightCount :
    affineNonzeroWeightCount figIndirectLayer1 = 9 ∧
      affineWeightCount figIndirectLayer1 = 12 ∧
      ∃ (L1_pruned : AffineLayer 4 3) (L2_pruned : AffineLayer 3 2),
        affinePruneIndirect figIndirectANNChain = .cons L1_pruned (.single L2_pruned) ∧
          affineNonzeroWeightCount L1_pruned = 6 ∧
          2 * affineNonzeroWeightCount L1_pruned = affineWeightCount figIndirectLayer1 ∧
          affineNonzeroWeightCount L1_pruned < affineNonzeroWeightCount figIndirectLayer1 := by
  classical
  have hdir : affineNonzeroWeightCount figIndirectLayer1 = 9 := by
    unfold affineNonzeroWeightCount countPred
    rw [Finset.card_filter, Fintype.sum_prod_type]; simp [figIndirectLayer1, Fin.sum_univ_four]
  let keep : Fin 3 → Prop := fun m ↦ ¬ affineIsZeroInput figIndirectLayer2 m
  have hkeep : ∀ k : Fin 3, keep k ↔ k ≠ 1 := fun k ↦
    ⟨fun hk h1 ↦ hk (h1 ▸ fun _ ↦ rfl), fun hne hzero ↦ by
      have h0 := hzero 0; simp [figIndirectLayer2, hne] at h0⟩
  have hind : affineNonzeroWeightCount (affineZeroOutputRows figIndirectLayer1 keep) = 6 := by
    have hcongr : affineNonzeroWeightCount (affineZeroOutputRows figIndirectLayer1 keep) =
        countPred (fun p : Fin 3 × Fin 4 ↦ p.1 ≠ 1 ∧ p.2 ≠ 2) := by
      refine countPred_congr fun p ↦ ?_
      simp only [affineZeroOutputRows, figIndirectLayer1, Matrix.of_apply, ne_eq]
      split_ifs with hk hj
      · simp [hj]
      · exact ⟨fun _ ↦ ⟨(hkeep p.1).mp hk, hj⟩, fun _ ↦ one_ne_zero⟩
      · simp [mt (hkeep p.1).mpr hk]
    rw [hcongr]; unfold countPred; rw [Finset.card_filter, Fintype.sum_prod_type]
    simp [Fin.sum_univ_three, Fin.sum_univ_four]
  have hwc : affineWeightCount figIndirectLayer1 = 12 := rfl
  exact ⟨hdir, hwc, affineZeroOutputRows figIndirectLayer1 keep, figIndirectLayer2, rfl, hind,
    by omega, by omega⟩

/-- Functional equivalence and strict parameter reduction of `figIndirectANNChain` (`16 < 23`
parameters) under indirect pruning and dense subnetwork compression. -/
theorem figIndirect_prune_and_compress_sound (act : ℝ → ℝ) (x : Fin 4 → ℝ) :
    (affinePruneIndirect figIndirectANNChain).realize act x =
        figIndirectANNChain.realize act x ∧
      (affineCompress figIndirectANNChain).realize act x = figIndirectANNChain.realize act x ∧
      (affineCompress figIndirectANNChain).paramCount = 16 ∧
      (affineCompress figIndirectANNChain).paramCount < figIndirectANNChain.paramCount := by
  have hcard : (affineActiveInputs figIndirectLayer2).card = 2 := by
    classical
    unfold affineActiveInputs; rw [Finset.card_filter, Fin.sum_univ_three]
    have h0 : ¬ affineIsZeroInput figIndirectLayer2 0 := fun h ↦ by
      have := h 0; simp [figIndirectLayer2] at this
    have h1 : affineIsZeroInput figIndirectLayer2 1 := fun _ ↦ rfl
    have h2 : ¬ affineIsZeroInput figIndirectLayer2 2 := fun h ↦ by
      have := h 0; simp [figIndirectLayer2] at this
    simp [h0, h1, h2]
  have hcomp : (affineCompress figIndirectANNChain).paramCount = 16 := by
    simp only [figIndirectANNChain, affineCompress, affineCompressAux, ANNChain.paramCount_cons,
      ANNChain.paramCount_single, hcard]
  have horig : figIndirectANNChain.paramCount = 23 := rfl
  exact ⟨realize_affinePruneIndirect figIndirectANNChain act x,
    realize_affineCompress figIndirectANNChain act x, hcomp, by omega⟩

end ConcreteArchitectures

end Papers.arxiv_2102_03869
