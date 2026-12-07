module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Legat, Julien M. Hendrickx,
   "Path-Based Conditions for Local Network Identifiability -- Full Version", arXiv:2110.00126,
   https://arxiv.org/abs/2110.00126. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_00126.Identifiability
public import Papers.arxiv_2110_00126.Network
public import Papers.arxiv_2110_00126.RankCharacterization

import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Decoupled Identifiability and the Duplicated Network

Formalization of Section III (Definitions 3 and 4, Equation `(7)`, Propositions III.1–III.3, and
Example III.1 / Figure 2) of Antoine Legat and Julien M. Hendrickx, *Path-Based Conditions for
Local Network Identifiability -- Full Version* (`arXiv:2110.00126v1`, 2021-09-30).

## Main declarations

- **Decoupled network (`Definition 3`)**:
  `Papers.arxiv_2110_00126.decoupledNetwork`,
  `Papers.arxiv_2110_00126.decoupledNetworkMatrix`,
  `Papers.arxiv_2110_00126.decoupledKnownWeights`,
  `Papers.arxiv_2110_00126.decoupledUnknownEquiv`,
  `Papers.arxiv_2110_00126.isWellPosed_decoupledNetworkMatrix`,
  `Papers.arxiv_2110_00126.transferMatrix_decoupledNetworkMatrix`,
  `Papers.arxiv_2110_00126.closedLoopMatrix_decoupledNetworkMatrix`.
- **Decoupled identifiability & `\hat K(G, G')` (`Definition 4`, `Proposition III.1`)**:
  `Papers.arxiv_2110_00126.IsDecoupledIdentifiableAt`,
  `Papers.arxiv_2110_00126.IsGenericallyDecoupledIdentifiable`,
  `Papers.arxiv_2110_00126.decoupledIdentifiabilityMatrix`,
  `Papers.arxiv_2110_00126.decoupledIdentifiabilityMatrix_apply`,
  `Papers.arxiv_2110_00126.isDecoupledIdentifiableAt_iff_rank_eq_card`,
  `Papers.arxiv_2110_00126.exists_poly_ne_zero_decoupled_fullRank_of_exists`,
  `Papers.arxiv_2110_00126.decoupled_identif_rank_dichotomy`,
  `Papers.arxiv_2110_00126.decoupled_identif_rank_poly_dichotomy`,
  `Papers.arxiv_2110_00126.isGenericallyDecoupledIdentifiable_iff_almostAllOn_fullRank`,
  `Papers.arxiv_2110_00126.isGenericallyDecoupledIdentifiable_iff_exists_poly_ne_zero_fullRank`.
- **Necessity & decoupled-network equivalence (`Propositions III.2 and III.3`)**:
  `Papers.arxiv_2110_00126.IsGenericallyLocallyIdentifiable.isGenericallyDecoupledIdentifiable`,
  `isGenericallyDecoupledIdentifiable_iff_decoupledNetwork_genericallyIdentifiable`.
- **Example III.1 (`Figure 2`)**:
  `Papers.arxiv_2110_00126.fig2ExampleNetwork`,
  `Papers.arxiv_2110_00126.fig2ExampleNetwork_isGenericallyDecoupledIdentifiable`,
  `Papers.arxiv_2110_00126.fig2ExampleNetwork_not_isGenericallyDecoupledIdentifiable_of_zero`.

## Source correspondence

- `3-decoup-identif.tex`: Definition 3, Definition 4 (Eq. `(7)`), Proposition III.1,
  Proposition III.2, Proposition III.3, and Example III.1 (Figure 2).

## Implementation notes

None.
-/

public section

namespace Papers.arxiv_2110_00126

open Complex Matrix MeasureTheory MvPolynomial
open scoped Kronecker

/-! ### 1. Decoupled network `Ĝ(G, G')` (Definition 3) -/

section DecoupledNetwork

variable {V B C : Type*}

/-- Decoupled network topology (`Definition 3`) on `V ⊕ V` where `Sum.inl v` represents node `v`
in the right (measured) copy and `Sum.inr v` represents node `v'` in the left (excited) copy.
All edges inside each copy are known (`N.totalDigraph`), while cross-edges `Sum.inr u → Sum.inl v`
for `(u, v) ∈ E^Δ` carry the unknown transfer functions `G^Δ`. -/
@[expose] def decoupledNetwork (N : NetworkTopology V B C) : NetworkTopology (V ⊕ V) B C where
  excNode := ⟨fun b ↦ Sum.inr (N.excNode b), fun _ _ h ↦ N.excNode.injective (Sum.inr.inj h)⟩
  measNode := ⟨fun c ↦ Sum.inl (N.measNode c), fun _ _ h ↦ N.measNode.injective (Sum.inl.inj h)⟩
  knownEdges := ⟨fun u v ↦ match u, v with
    | Sum.inl a, Sum.inl b => N.totalDigraph.Adj a b
    | Sum.inr a, Sum.inr b => N.totalDigraph.Adj a b
    | _, _ => False⟩
  unknownEdges := ⟨fun u v ↦ match u, v with
    | Sum.inr a, Sum.inl b => N.unknownEdges.Adj a b
    | _, _ => False⟩
  disjoint_edges := by
    rw [disjoint_iff]
    ext u v
    cases u <;> cases v <;> simp

@[simp] theorem decoupledNetwork_excNode (N : NetworkTopology V B C) (b : B) :
    (decoupledNetwork N).excNode b = Sum.inr (N.excNode b) := rfl

@[simp] theorem decoupledNetwork_measNode (N : NetworkTopology V B C) (c : C) :
    (decoupledNetwork N).measNode c = Sum.inl (N.measNode c) := rfl

/-- Canonical equivalence between unknown edges of `decoupledNetwork N` and `UnknownEdge N`. -/
def decoupledUnknownEquiv (N : NetworkTopology V B C) :
    UnknownEdge (decoupledNetwork N) ≃ UnknownEdge N where
  toFun
    | ⟨(Sum.inr a, Sum.inl b), h⟩ => ⟨(a, b), h⟩
  invFun e := ⟨(Sum.inr e.1.1, Sum.inl e.1.2), e.2⟩
  left_inv
    | ⟨(Sum.inr _, Sum.inl _), _⟩ => rfl
  right_inv _ := rfl

/-- Block network matrix `Ĝ(G, G') = [[G, G^Δ], [0, G']]` (`Definition 3`). -/
def decoupledNetworkMatrix (G G' GDelta : Matrix V V ℂ) : Matrix (V ⊕ V) (V ⊕ V) ℂ :=
  Matrix.fromBlocks G GDelta 0 G'

lemma decoupledNetworkMatrix_def (G G' GDelta : Matrix V V ℂ) :
    decoupledNetworkMatrix G G' GDelta = Matrix.fromBlocks G GDelta 0 G' := by
  unfold decoupledNetworkMatrix
  rfl

/-- Known edge weights on `decoupledNetwork N` induced by `(g0, x)` on the right copy `G` and
`(g0, x')` on the left copy `G'`. -/
noncomputable def decoupledKnownWeights (N : NetworkTopology V B C) (g0 : KnownEdge N → ℂ)
    (x x' : UnknownEdge N → ℂ) : KnownEdge (decoupledNetwork N) → ℂ
  | ⟨(Sum.inl a, Sum.inl b), _⟩ => N.networkMatrix g0 x b a
  | ⟨(Sum.inr a, Sum.inr b), _⟩ => N.networkMatrix g0 x' b a

/-- Assembling the network matrix of `decoupledNetwork N` from `(decoupledKnownWeights N g0 x x')`
and `δ ∘ decoupledUnknownEquiv N` yields `decoupledNetworkMatrix (G(x)) (G(x')) (G^Δ(δ))`. -/
theorem decoupledNetwork_networkMatrix_eq (N : NetworkTopology V B C) (g0 : KnownEdge N → ℂ)
    (x x' δ : UnknownEdge N → ℂ) :
    (decoupledNetwork N).networkMatrix (decoupledKnownWeights N g0 x x')
        (δ ∘ decoupledUnknownEquiv N) =
      decoupledNetworkMatrix (N.networkMatrix g0 x) (N.networkMatrix g0 x')
        (unknownMatrix N δ) := by
  ext u v
  cases u with
  | inl i =>
    cases v with
    | inl j =>
      by_cases hadj : N.totalDigraph.Adj j i
      · have hk : (decoupledNetwork N).knownEdges.Adj (Sum.inl j) (Sum.inl i) := hadj
        simp [networkMatrix_apply_of_knownAdj _ _ hk, decoupledKnownWeights,
          decoupledNetworkMatrix]
      · have hnt : ¬ (decoupledNetwork N).totalDigraph.Adj (Sum.inl j) (Sum.inl i) := by
          intro h; rcases ((decoupledNetwork N).totalDigraph_adj _ _).mp h with h1 | h2
          · exact hadj h1
          · exact h2
        simp [networkMatrix_apply_of_not_totalAdj _ _ hnt, decoupledNetworkMatrix,
          networkMatrix_apply_of_not_totalAdj g0 x hadj]
    | inr j =>
      by_cases hadj : N.unknownEdges.Adj j i
      · have hu : (decoupledNetwork N).unknownEdges.Adj (Sum.inr j) (Sum.inl i) := hadj
        simp [networkMatrix_apply_of_unknownAdj _ _ hu, decoupledUnknownEquiv,
          decoupledNetworkMatrix, unknownMatrix_apply_of_adj δ hadj]
      · have hnt : ¬ (decoupledNetwork N).totalDigraph.Adj (Sum.inr j) (Sum.inl i) := by
          intro h; rcases ((decoupledNetwork N).totalDigraph_adj _ _).mp h with h1 | h2
          · exact h1
          · exact hadj h2
        simp [networkMatrix_apply_of_not_totalAdj _ _ hnt, decoupledNetworkMatrix,
          unknownMatrix_apply_of_not_adj δ hadj]
  | inr i =>
    cases v with
    | inl j =>
      have hnt : ¬ (decoupledNetwork N).totalDigraph.Adj (Sum.inl j) (Sum.inr i) := by
        intro h; rcases ((decoupledNetwork N).totalDigraph_adj _ _).mp h with h1 | h2
        · exact h1
        · exact h2
      simp [networkMatrix_apply_of_not_totalAdj _ _ hnt, decoupledNetworkMatrix]
    | inr j =>
      by_cases hadj : N.totalDigraph.Adj j i
      · have hk : (decoupledNetwork N).knownEdges.Adj (Sum.inr j) (Sum.inr i) := hadj
        simp [networkMatrix_apply_of_knownAdj _ _ hk, decoupledKnownWeights,
          decoupledNetworkMatrix]
      · have hnt : ¬ (decoupledNetwork N).totalDigraph.Adj (Sum.inr j) (Sum.inr i) := by
          intro h; rcases ((decoupledNetwork N).totalDigraph_adj _ _).mp h with h1 | h2
          · exact hadj h1
          · exact False.elim h2
        simp [networkMatrix_apply_of_not_totalAdj _ _ hnt, decoupledNetworkMatrix,
          networkMatrix_apply_of_not_totalAdj g0 x' hadj]

section BlockResolvent

variable [DecidableEq V]

private lemma one_sub_decoupledNetworkMatrix (G G' GDelta : Matrix V V ℂ) :
    (1 : Matrix (V ⊕ V) (V ⊕ V) ℂ) - decoupledNetworkMatrix G G' GDelta =
      Matrix.fromBlocks (1 - G) (-GDelta) 0 (1 - G') := by
  ext u v
  cases u <;> cases v <;> simp [decoupledNetworkMatrix, Matrix.one_apply]

variable [Fintype V]

/-- `Ĝ(G, G')` is well-posed if and only if both `G` and `G'` are well-posed. -/
theorem isWellPosed_decoupledNetworkMatrix (G G' GDelta : Matrix V V ℂ) :
    IsWellPosed (decoupledNetworkMatrix G G' GDelta) ↔ IsWellPosed G ∧ IsWellPosed G' := by
  rw [isWellPosed_iff, isWellPosed_iff, isWellPosed_iff, one_sub_decoupledNetworkMatrix,
    Matrix.det_fromBlocks_zero₂₁, mul_ne_zero_iff]

/-- Block transfer resolvent `(I - Ĝ(G, G'))⁻¹ = [[T(G), T(G) G^Δ T(G')], [0, T(G')]]`. -/
theorem transferMatrix_decoupledNetworkMatrix {G G' : Matrix V V ℂ} (hG : IsWellPosed G)
    (hG' : IsWellPosed G') (GDelta : Matrix V V ℂ) :
    transferMatrix (decoupledNetworkMatrix G G' GDelta) =
      Matrix.fromBlocks (transferMatrix G) (transferMatrix G * GDelta * transferMatrix G')
        0 (transferMatrix G') := by
  rw [transferMatrix_def, one_sub_decoupledNetworkMatrix]
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.fromBlocks_multiply, Matrix.mul_zero, add_zero, Matrix.zero_mul, zero_add,
    Matrix.mul_zero, Matrix.zero_mul, zero_add,
    hG.one_sub_mul_transferMatrix, hG'.one_sub_mul_transferMatrix]
  have h12 : (1 - G) * (transferMatrix G * GDelta * transferMatrix G') +
      -GDelta * transferMatrix G' = 0 := by
    calc (1 - G) * (transferMatrix G * GDelta * transferMatrix G') + -GDelta * transferMatrix G'
        = ((1 - G) * transferMatrix G) * GDelta * transferMatrix G' -
            GDelta * transferMatrix G' := by
          simp only [Matrix.mul_assoc, neg_mul, sub_eq_add_neg]
      _ = GDelta * transferMatrix G' - GDelta * transferMatrix G' := by
          rw [hG.one_sub_mul_transferMatrix, Matrix.one_mul]
      _ = 0 := sub_self _
  rw [h12, Matrix.fromBlocks_one]

/-- Closed-loop transfer matrix of `decoupledNetwork N` equals `C T(G) G^Δ T(G') B`. -/
theorem closedLoopMatrix_decoupledNetworkMatrix (N : NetworkTopology V B C)
    {G G' : Matrix V V ℂ} (hG : IsWellPosed G) (hG' : IsWellPosed G')
    (GDelta : Matrix V V ℂ) :
    closedLoopMatrix (decoupledNetwork N) (decoupledNetworkMatrix G G' GDelta) =
      measurementMatrix N * transferMatrix G * GDelta * transferMatrix G' *
        excitationMatrix N := by
  rw [closedLoopMatrix_def, transferMatrix_decoupledNetworkMatrix hG hG' GDelta]
  set M := transferMatrix G * GDelta * transferMatrix G'
  have hR : measurementMatrix N * transferMatrix G * GDelta * transferMatrix G' =
      measurementMatrix N * M := by simp only [M, Matrix.mul_assoc]
  rw [hR]
  ext c b
  simp only [Matrix.mul_apply, measurementMatrix_apply, excitationMatrix_apply,
    decoupledNetwork_measNode, decoupledNetwork_excNode, Fintype.sum_sum_type,
    Matrix.fromBlocks_apply₁₂, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ↓reduceIte,
    zero_mul, Finset.sum_const_zero, add_zero, mul_zero, zero_add]

end BlockResolvent

end DecoupledNetwork

/-! ### 2. Decoupled identifiability and `K̂(G, G')` (Definition 4 & Proposition 3.1) -/

section DecoupledIdentifiability

variable {V B C : Type*} [Fintype V] [DecidableEq V]

/-- Decoupled identifiability at `(G, G')` (`Definition 4`, `Eq. (7)`): `G` and `G'` are
well-posed, supported on `N.totalDigraph`, and `C T(G) Δ T(G') B = 0 → Δ = 0` for all `Δ`
supported on `E^Δ`. -/
def IsDecoupledIdentifiableAt (N : NetworkTopology V B C) (G G' : Matrix V V ℂ) : Prop :=
  IsWellPosed G ∧ IsWellPosed G' ∧
    IsSupportedOn N.totalDigraph G ∧ IsSupportedOn N.totalDigraph G' ∧
    ∀ Δ : Matrix V V ℂ, IsSupportedOn N.unknownEdges Δ →
      measurementMatrix N * transferMatrix G * Δ * transferMatrix G' * excitationMatrix N = 0 →
        Δ = 0

lemma isDecoupledIdentifiableAt_def (N : NetworkTopology V B C) (G G' : Matrix V V ℂ) :
    IsDecoupledIdentifiableAt N G G' ↔
      IsWellPosed G ∧ IsWellPosed G' ∧
        IsSupportedOn N.totalDigraph G ∧ IsSupportedOn N.totalDigraph G' ∧
        ∀ Δ : Matrix V V ℂ, IsSupportedOn N.unknownEdges Δ →
          measurementMatrix N * transferMatrix G * Δ * transferMatrix G' *
            excitationMatrix N = 0 → Δ = 0 := by rfl

/-- Generic decoupled identifiability of topology `N` at known edge weights `g0`:
`IsDecoupledIdentifiableAt N (G(x)) (G(x'))` holds for almost all `(x, x')`. -/
def IsGenericallyDecoupledIdentifiable (N : NetworkTopology V B C)
    (g0 : KnownEdge N → ℂ) : Prop := by
  classical
  exact AlmostAllOn fun p : (UnknownEdge N ⊕ UnknownEdge N) → ℂ ↦
    IsDecoupledIdentifiableAt N (N.networkMatrix g0 (p ∘ Sum.inl))
      (N.networkMatrix g0 (p ∘ Sum.inr))

/-- Decoupled identifiability Jacobian `K̂(G, G') = (Bᵀ T(G')ᵀ ⊗ C T(G)) I_{G^Δ}`. -/
@[expose] noncomputable def decoupledIdentifiabilityMatrix (N : NetworkTopology V B C)
    (G G' : Matrix V V ℂ) : Matrix (B × C) (UnknownEdge N) ℂ :=
  (((excitationMatrix N)ᵀ * (transferMatrix G')ᵀ) ⊗ₖ
    (measurementMatrix N * transferMatrix G)) * unknownEdgeSelector N

lemma decoupledIdentifiabilityMatrix_def (N : NetworkTopology V B C)
    (G G' : Matrix V V ℂ) :
    decoupledIdentifiabilityMatrix N G G' =
      (((excitationMatrix N)ᵀ * (transferMatrix G')ᵀ) ⊗ₖ
        (measurementMatrix N * transferMatrix G)) * unknownEdgeSelector N := rfl

@[simp] theorem decoupledIdentifiabilityMatrix_self (N : NetworkTopology V B C)
    (G : Matrix V V ℂ) :
    decoupledIdentifiabilityMatrix N G G = identifiabilityMatrix N G := by
  rw [decoupledIdentifiabilityMatrix_def N, identifiabilityMatrix_def N]

/-- Action of `K̂(G, G')` on an unknown-edge vector `δ : UnknownEdge N → ℂ`. -/
theorem decoupledIdentifiabilityMatrix_mulVec (N : NetworkTopology V B C)
    [Fintype (UnknownEdge N)] (G G' : Matrix V V ℂ) (δ : UnknownEdge N → ℂ) :
    decoupledIdentifiabilityMatrix N G G' *ᵥ δ =
      Matrix.vec (measurementMatrix N * transferMatrix G *
        unknownMatrix N δ * transferMatrix G' * excitationMatrix N) := by
  rw [decoupledIdentifiabilityMatrix_def N, ← Matrix.mulVec_mulVec, unknownEdgeSelector_mulVec,
    Matrix.kronecker_mulVec_vec, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_transpose]
  simp only [Matrix.mul_assoc]

/-- Entrywise formula for `K̂(G, G')` at row `(b, c)` and unknown edge `α = (j, i)`:
`K̂(G, G')_{(b, c), α} = T(G')_{j, excNode b} * T(G)_{measNode c, i}` (`Eq. (8)` / footnote 2). -/
@[simp] theorem decoupledIdentifiabilityMatrix_apply (N : NetworkTopology V B C)
    (G G' : Matrix V V ℂ) (b : B) (c : C) (α : UnknownEdge N) :
    decoupledIdentifiabilityMatrix N G G' (b, c) α =
      transferMatrix G' α.1.1 (N.excNode b) * transferMatrix G (N.measNode c) α.1.2 := by
  classical
  have hcol : decoupledIdentifiabilityMatrix N G G' (b, c) α =
      (decoupledIdentifiabilityMatrix N G G' *ᵥ Pi.single α 1) (b, c) := by
    simp [Matrix.mulVec_single]
  rw [hcol, decoupledIdentifiabilityMatrix_mulVec]
  change (measurementMatrix N * transferMatrix G * unknownMatrix N (Pi.single α 1) *
    transferMatrix G' * excitationMatrix N) c b = _
  simp only [Matrix.mul_apply, measurementMatrix_apply, excitationMatrix_apply]
  have hL : ∀ u : V, (∑ x : V, (if x = N.measNode c then (1 : ℂ) else 0) * transferMatrix G x u) =
      transferMatrix G (N.measNode c) u := fun u ↦ by
    refine (Finset.sum_eq_single (N.measNode c) ?_ ?_).trans (by simp)
    · intro x _ hx; simp [hx]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  simp only [hL]
  have hR : (∑ x : V, (∑ u : V, (∑ w : V, transferMatrix G (N.measNode c) w *
      unknownMatrix N (Pi.single α 1) w u) * transferMatrix G' u x) *
      if x = N.excNode b then (1 : ℂ) else 0) =
      ∑ u : V, (∑ w : V, transferMatrix G (N.measNode c) w *
        unknownMatrix N (Pi.single α 1) w u) * transferMatrix G' u (N.excNode b) := by
    refine (Finset.sum_eq_single (N.excNode b) ?_ ?_).trans (by simp)
    · intro x _ hx; simp [hx]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hmid : (∑ u : V, (∑ w : V, transferMatrix G (N.measNode c) w *
      unknownMatrix N (Pi.single α 1) w u) * transferMatrix G' u (N.excNode b)) =
      transferMatrix G (N.measNode c) α.1.2 * transferMatrix G' α.1.1 (N.excNode b) := by
    refine (Finset.sum_eq_single α.1.1 ?_ ?_).trans ?_
    · intro u _ hu
      have hzero : (∑ w : V, transferMatrix G (N.measNode c) w *
          unknownMatrix N (Pi.single α 1) w u) = 0 := by
        refine Finset.sum_eq_zero fun w _ ↦ ?_
        by_cases hadj : N.unknownEdges.Adj u w
        · have hne : (⟨(u, w), hadj⟩ : UnknownEdge N) ≠ α := by
            intro heq; exact hu (congrArg (fun e : UnknownEdge N ↦ e.1.1) heq)
          simp [unknownMatrix_apply_of_adj, hadj, hne]
        · simp [unknownMatrix_apply_of_not_adj, hadj]
      rw [hzero, zero_mul]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · have hinner : (∑ w : V, transferMatrix G (N.measNode c) w *
          unknownMatrix N (Pi.single α 1) w α.1.1) =
          transferMatrix G (N.measNode c) α.1.2 := by
        refine (Finset.sum_eq_single α.1.2 ?_ ?_).trans ?_
        · intro w _ hw
          by_cases hadj : N.unknownEdges.Adj α.1.1 w
          · have hne : (⟨(α.1.1, w), hadj⟩ : UnknownEdge N) ≠ α := by
              intro heq; exact hw (congrArg (fun e : UnknownEdge N ↦ e.1.2) heq)
            simp [unknownMatrix_apply_of_adj, hadj, hne]
          · simp [unknownMatrix_apply_of_not_adj, hadj]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · simp [unknownMatrix_apply_of_adj, α.2]
      rw [hinner]
  rw [hR, hmid, mul_comm]

private lemma decoupledIdentifiabilityMatrix_rank_le_card
    (N : NetworkTopology V B C) [Fintype (UnknownEdge N)] (G G' : Matrix V V ℂ) :
    (decoupledIdentifiabilityMatrix N G G').rank ≤ Fintype.card (UnknownEdge N) := by
  calc (decoupledIdentifiabilityMatrix N G G').rank
      = Module.finrank ℂ (LinearMap.range (decoupledIdentifiabilityMatrix N G G').mulVecLin) := rfl
    _ ≤ Module.finrank ℂ (UnknownEdge N → ℂ) :=
        LinearMap.finrank_range_le (decoupledIdentifiabilityMatrix N G G').mulVecLin
    _ = Fintype.card (UnknownEdge N) := Module.finrank_fintype_fun_eq_card ℂ

/-- `K̂(G, G')` has full column rank `|E^Δ|` iff `C T(G) Δ T(G') B = 0 → Δ = 0` for all `Δ`
supported on `E^Δ`. -/
theorem decoupledIdentifiabilityMatrix_rank_eq_card_iff (N : NetworkTopology V B C)
    [Fintype (UnknownEdge N)] (G G' : Matrix V V ℂ) :
    (decoupledIdentifiabilityMatrix N G G').rank = Fintype.card (UnknownEdge N) ↔
      ∀ Δ : Matrix V V ℂ, IsSupportedOn N.unknownEdges Δ →
        measurementMatrix N * transferMatrix G * Δ * transferMatrix G' *
          excitationMatrix N = 0 → Δ = 0 := by
  rw [Matrix.rank_eq_card_iff_mulVec_injective]
  constructor
  · intro hinj Δ hsupp hcl
    obtain ⟨δ, rfl⟩ := exists_edgeMatrix_eq_of_isSupportedOn hsupp
    rw [← unknownMatrix_def] at hcl ⊢
    have hδ0 : δ = 0 := hinj (by
      rw [decoupledIdentifiabilityMatrix_mulVec, hcl, Matrix.vec_zero, Matrix.mulVec_zero])
    rw [hδ0, unknownMatrix_zero]
  · intro hmat δ₁ δ₂ heq
    rw [← sub_eq_zero]
    have hvec : Matrix.vec (measurementMatrix N * transferMatrix G *
        unknownMatrix N (δ₁ - δ₂) * transferMatrix G' * excitationMatrix N) = 0 := by
      rw [← decoupledIdentifiabilityMatrix_mulVec, Matrix.mulVec_sub, sub_eq_zero]
      exact heq
    have hΔ0 : unknownMatrix N (δ₁ - δ₂) = 0 := by
      apply hmat (unknownMatrix N (δ₁ - δ₂)) (unknownMatrix_isSupportedOn N (δ₁ - δ₂))
      ext c b
      have hcb := congrFun hvec (b, c)
      simpa [Matrix.vec] using hcb
    exact (unknownMatrix_injective N) (hΔ0.trans (unknownMatrix_zero N).symm)

/-- Pointwise characterization of `IsDecoupledIdentifiableAt N G G'` via full column rank of
`K̂(G, G')`. -/
theorem isDecoupledIdentifiableAt_iff_rank_eq_card (N : NetworkTopology V B C)
    [Fintype (UnknownEdge N)] (G G' : Matrix V V ℂ) :
    IsDecoupledIdentifiableAt N G G' ↔
      IsWellPosed G ∧ IsWellPosed G' ∧
        IsSupportedOn N.totalDigraph G ∧ IsSupportedOn N.totalDigraph G' ∧
        (decoupledIdentifiabilityMatrix N G G').rank = Fintype.card (UnknownEdge N) := by
  simp only [isDecoupledIdentifiableAt_def N, decoupledIdentifiabilityMatrix_rank_eq_card_iff N]

omit [Fintype V] in
private noncomputable def resolventPairPoly (N : NetworkTopology V B C)
    (g0 : KnownEdge N → ℂ) (inj : UnknownEdge N → UnknownEdge N ⊕ UnknownEdge N) :
    Matrix V V (MvPolynomial (UnknownEdge N ⊕ UnknownEdge N) ℂ) := by
  classical
  exact 1 - Matrix.of fun i j ↦
    if hk : N.knownEdges.Adj j i then MvPolynomial.C (g0 ⟨(j, i), hk⟩)
    else if hu : N.unknownEdges.Adj j i then MvPolynomial.X (inj ⟨(j, i), hu⟩)
    else 0

omit [Fintype V] in
private lemma map_eval_resolventPairPoly (N : NetworkTopology V B C) (g0 : KnownEdge N → ℂ)
    (inj : UnknownEdge N → UnknownEdge N ⊕ UnknownEdge N)
    (p : (UnknownEdge N ⊕ UnknownEdge N) → ℂ) :
    (resolventPairPoly N g0 inj).map (MvPolynomial.eval p) =
      1 - N.networkMatrix g0 (p ∘ inj) := by
  classical
  ext i j
  simp only [Matrix.map_apply, resolventPairPoly, Matrix.sub_apply, Matrix.one_apply,
    Matrix.of_apply]
  by_cases h1 : i = j <;> by_cases hk : N.knownEdges.Adj j i <;>
    by_cases hu : N.unknownEdges.Adj j i
  · subst h1; simp [hk]
  · subst h1; simp [hk]
  · subst h1; simp [hk, hu]
  · subst h1
    have hnt : ¬ N.totalDigraph.Adj i i := fun h ↦
      (N.totalDigraph_adj i i).mp h |>.elim hk hu
    simp [hk, hu, networkMatrix_apply_of_not_totalAdj g0 _ hnt]
  · simp [h1, hk]
  · simp [h1, hk]
  · simp [h1, hk, hu]
  · have hnt : ¬ N.totalDigraph.Adj j i := fun h ↦
      (N.totalDigraph_adj j i).mp h |>.elim hk hu
    simp [h1, hk, hu, networkMatrix_apply_of_not_totalAdj g0 _ hnt]

private noncomputable def detPairPoly (N : NetworkTopology V B C) (g0 : KnownEdge N → ℂ)
    (inj : UnknownEdge N → UnknownEdge N ⊕ UnknownEdge N) :
    MvPolynomial (UnknownEdge N ⊕ UnknownEdge N) ℂ :=
  (resolventPairPoly N g0 inj).det

private lemma eval_detPairPoly (N : NetworkTopology V B C) (g0 : KnownEdge N → ℂ)
    (inj : UnknownEdge N → UnknownEdge N ⊕ UnknownEdge N)
    (p : (UnknownEdge N ⊕ UnknownEdge N) → ℂ) :
    MvPolynomial.eval p (detPairPoly N g0 inj) = (1 - N.networkMatrix g0 (p ∘ inj)).det := by
  rw [detPairPoly, RingHom.map_det, RingHom.mapMatrix_apply, map_eval_resolventPairPoly]

private noncomputable def adjPairPoly (N : NetworkTopology V B C) (g0 : KnownEdge N → ℂ)
    (inj : UnknownEdge N → UnknownEdge N ⊕ UnknownEdge N) :
    Matrix V V (MvPolynomial (UnknownEdge N ⊕ UnknownEdge N) ℂ) :=
  (resolventPairPoly N g0 inj).adjugate

private lemma eval_adjPairPoly_entry (N : NetworkTopology V B C) (g0 : KnownEdge N → ℂ)
    (inj : UnknownEdge N → UnknownEdge N ⊕ UnknownEdge N)
    (p : (UnknownEdge N ⊕ UnknownEdge N) → ℂ) (i j : V) :
    MvPolynomial.eval p (adjPairPoly N g0 inj i j) =
      (1 - N.networkMatrix g0 (p ∘ inj)).adjugate i j := by
  have h := congrFun (congrFun (RingHom.map_adjugate (MvPolynomial.eval p)
    (resolventPairPoly N g0 inj)) i) j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, map_eval_resolventPairPoly] at h
  exact h

private noncomputable def decoupledNumPolyMatrix (N : NetworkTopology V B C)
    (g0 : KnownEdge N → ℂ) :
    Matrix (B × C) (UnknownEdge N) (MvPolynomial (UnknownEdge N ⊕ UnknownEdge N) ℂ) :=
  Matrix.of fun p α ↦
    adjPairPoly N g0 Sum.inl (N.measNode p.2) α.1.2 *
      adjPairPoly N g0 Sum.inr α.1.1 (N.excNode p.1)

private lemma eval_decoupledNumPolyMatrix (N : NetworkTopology V B C) (g0 : KnownEdge N → ℂ)
    (p : (UnknownEdge N ⊕ UnknownEdge N) → ℂ)
    (hd1 : MvPolynomial.eval p (detPairPoly N g0 Sum.inl) ≠ 0)
    (hd2 : MvPolynomial.eval p (detPairPoly N g0 Sum.inr) ≠ 0) :
    (decoupledNumPolyMatrix N g0).map (MvPolynomial.eval p) =
      (MvPolynomial.eval p (detPairPoly N g0 Sum.inl) *
          MvPolynomial.eval p (detPairPoly N g0 Sum.inr)) •
        decoupledIdentifiabilityMatrix N (N.networkMatrix g0 (p ∘ Sum.inl))
          (N.networkMatrix g0 (p ∘ Sum.inr)) := by
  rw [eval_detPairPoly] at hd1 hd2
  ext ⟨b, c⟩ α
  simp only [Matrix.map_apply, decoupledNumPolyMatrix, Matrix.of_apply, map_mul,
    Matrix.smul_apply, decoupledIdentifiabilityMatrix_apply, transferMatrix_def,
    Matrix.inv_def, Ring.inverse_eq_inv', eval_detPairPoly, eval_adjPairPoly_entry, smul_eq_mul]
  field_simp [hd1, hd2]

/-- Polynomial (Zariski-open) refinement of **Proposition 3.1 (Case (i))**: if `K̂(G(x₀), G(x₀'))`
has full column rank `|E^Δ|` at some well-posed pair `(x₀, x₀')`, then there exists a nonzero
complex multivariate polynomial `Q` whose nonvanishing locus guarantees well-posedness, full column
rank of `K̂(G(x), G(x'))`, and decoupled identifiability. -/
theorem exists_poly_ne_zero_decoupled_fullRank_of_exists [Finite B] [Finite C]
    (N : NetworkTopology V B C) [Fintype (UnknownEdge N)] (g0 : KnownEdge N → ℂ)
    (hex : ∃ p₀ : (UnknownEdge N ⊕ UnknownEdge N) → ℂ,
      IsWellPosed (N.networkMatrix g0 (p₀ ∘ Sum.inl)) ∧
      IsWellPosed (N.networkMatrix g0 (p₀ ∘ Sum.inr)) ∧
      (decoupledIdentifiabilityMatrix N (N.networkMatrix g0 (p₀ ∘ Sum.inl))
        (N.networkMatrix g0 (p₀ ∘ Sum.inr))).rank = Fintype.card (UnknownEdge N)) :
    ∃ Q : MvPolynomial (UnknownEdge N ⊕ UnknownEdge N) ℂ, Q ≠ 0 ∧
      ∀ p : (UnknownEdge N ⊕ UnknownEdge N) → ℂ, MvPolynomial.eval p Q ≠ 0 →
        IsWellPosed (N.networkMatrix g0 (p ∘ Sum.inl)) ∧
        IsWellPosed (N.networkMatrix g0 (p ∘ Sum.inr)) ∧
        (decoupledIdentifiabilityMatrix N (N.networkMatrix g0 (p ∘ Sum.inl))
          (N.networkMatrix g0 (p ∘ Sum.inr))).rank = Fintype.card (UnknownEdge N) ∧
        IsDecoupledIdentifiableAt N (N.networkMatrix g0 (p ∘ Sum.inl))
          (N.networkMatrix g0 (p ∘ Sum.inr)) := by
  classical
  obtain ⟨p₀, hwp1, hwp2, hrk₀⟩ := hex
  have hd1 : MvPolynomial.eval p₀ (detPairPoly N g0 Sum.inl) ≠ 0 := by
    rw [eval_detPairPoly]; exact (isWellPosed_iff _).1 hwp1
  have hd2 : MvPolynomial.eval p₀ (detPairPoly N g0 Sum.inr) ≠ 0 := by
    rw [eval_detPairPoly]; exact (isWellPosed_iff _).1 hwp2
  have hd1_ne : detPairPoly N g0 Sum.inl ≠ 0 := fun h0 ↦ hd1 (by simp [h0])
  have hd2_ne : detPairPoly N g0 Sum.inr ≠ 0 := fun h0 ↦ hd2 (by simp [h0])
  have hrk_num₀ : ((decoupledNumPolyMatrix N g0).map (MvPolynomial.eval p₀)).rank =
      Fintype.card (UnknownEdge N) := by
    rw [eval_decoupledNumPolyMatrix N g0 p₀ hd1 hd2,
      Matrix.rank_smul_of_mem_nonZeroDivisors _
        ((IsUnit.mk0 _ (mul_ne_zero hd1 hd2)).mem_nonZeroDivisors)]
    exact hrk₀
  obtain ⟨r, c, hminor₀⟩ := Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mp hrk_num₀.ge
  let m : MvPolynomial (UnknownEdge N ⊕ UnknownEdge N) ℂ :=
    ((decoupledNumPolyMatrix N g0).submatrix r c).det
  have hm₀ : MvPolynomial.eval p₀ m ≠ 0 := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, ← Matrix.submatrix_map]
    exact hminor₀
  have hm_ne : m ≠ 0 := fun h0 ↦ hm₀ (by simp [h0])
  refine ⟨detPairPoly N g0 Sum.inl * detPairPoly N g0 Sum.inr * m,
    mul_ne_zero (mul_ne_zero hd1_ne hd2_ne) hm_ne, fun p hQp ↦ ?_⟩
  rw [map_mul, map_mul] at hQp
  have h12 := left_ne_zero_of_mul hQp
  have h1 : MvPolynomial.eval p (detPairPoly N g0 Sum.inl) ≠ 0 := left_ne_zero_of_mul h12
  have h2 : MvPolynomial.eval p (detPairPoly N g0 Sum.inr) ≠ 0 := right_ne_zero_of_mul h12
  have hm : MvPolynomial.eval p m ≠ 0 := right_ne_zero_of_mul hQp
  have hwp1p : IsWellPosed (N.networkMatrix g0 (p ∘ Sum.inl)) := by
    rw [isWellPosed_iff, ← eval_detPairPoly]; exact h1
  have hwp2p : IsWellPosed (N.networkMatrix g0 (p ∘ Sum.inr)) := by
    rw [isWellPosed_iff, ← eval_detPairPoly]; exact h2
  have hminorp :
      (((decoupledNumPolyMatrix N g0).map (MvPolynomial.eval p)).submatrix r c).det ≠ 0 := by
    rw [Matrix.submatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact hm
  have hrk_nump : Fintype.card (UnknownEdge N) ≤
      ((decoupledNumPolyMatrix N g0).map (MvPolynomial.eval p)).rank :=
    Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mpr ⟨r, c, hminorp⟩
  rw [eval_decoupledNumPolyMatrix N g0 p h1 h2,
    Matrix.rank_smul_of_mem_nonZeroDivisors _
      ((IsUnit.mk0 _ (mul_ne_zero h1 h2)).mem_nonZeroDivisors)] at hrk_nump
  have hrkp : (decoupledIdentifiabilityMatrix N (N.networkMatrix g0 (p ∘ Sum.inl))
      (N.networkMatrix g0 (p ∘ Sum.inr))).rank = Fintype.card (UnknownEdge N) :=
    le_antisymm (decoupledIdentifiabilityMatrix_rank_le_card N _ _) hrk_nump
  exact ⟨hwp1p, hwp2p, hrkp, (isDecoupledIdentifiableAt_iff_rank_eq_card N _ _).2
    ⟨hwp1p, hwp2p, networkMatrix_isSupportedOn N g0 _, networkMatrix_isSupportedOn N g0 _, hrkp⟩⟩

/-- **Proposition 3.1**:
For any network topology `N` and known weights `g0`, either:
- `(i)` `K̂(G(x), G(x'))` has full column rank `|E^Δ|` for almost all `(x, x')` and `N` is
  generically decoupled-identifiable, or
- `(ii)` `K̂(G(x), G(x'))` has rank `< |E^Δ|` at all well-posed `(G(x), G(x'))` and `N` is
  decoupled-identifiable at no `(G(x), G(x'))`. -/
theorem decoupled_identif_rank_dichotomy [Finite B] [Finite C]
    (N : NetworkTopology V B C) [Fintype (UnknownEdge N)] (g0 : KnownEdge N → ℂ) :
    Xor
      ((AlmostAllOn fun p : (UnknownEdge N ⊕ UnknownEdge N) → ℂ ↦
          IsWellPosed (N.networkMatrix g0 (p ∘ Sum.inl)) ∧
          IsWellPosed (N.networkMatrix g0 (p ∘ Sum.inr)) ∧
          (decoupledIdentifiabilityMatrix N (N.networkMatrix g0 (p ∘ Sum.inl))
            (N.networkMatrix g0 (p ∘ Sum.inr))).rank = Fintype.card (UnknownEdge N)) ∧
        IsGenericallyDecoupledIdentifiable N g0)
      ((∀ p : (UnknownEdge N ⊕ UnknownEdge N) → ℂ,
          IsWellPosed (N.networkMatrix g0 (p ∘ Sum.inl)) →
          IsWellPosed (N.networkMatrix g0 (p ∘ Sum.inr)) →
          (decoupledIdentifiabilityMatrix N (N.networkMatrix g0 (p ∘ Sum.inl))
            (N.networkMatrix g0 (p ∘ Sum.inr))).rank < Fintype.card (UnknownEdge N)) ∧
        ∀ p : (UnknownEdge N ⊕ UnknownEdge N) → ℂ,
          ¬ IsDecoupledIdentifiableAt N (N.networkMatrix g0 (p ∘ Sum.inl))
            (N.networkMatrix g0 (p ∘ Sum.inr))) := by
  by_cases hex : ∃ p₀ : (UnknownEdge N ⊕ UnknownEdge N) → ℂ,
      IsWellPosed (N.networkMatrix g0 (p₀ ∘ Sum.inl)) ∧
      IsWellPosed (N.networkMatrix g0 (p₀ ∘ Sum.inr)) ∧
      (decoupledIdentifiabilityMatrix N (N.networkMatrix g0 (p₀ ∘ Sum.inl))
        (N.networkMatrix g0 (p₀ ∘ Sum.inr))).rank = Fintype.card (UnknownEdge N)
  · obtain ⟨Q, hQ_ne, hQ⟩ := exists_poly_ne_zero_decoupled_fullRank_of_exists N g0 hex
    have haa_full : AlmostAllOn fun p : (UnknownEdge N ⊕ UnknownEdge N) → ℂ ↦
        IsWellPosed (N.networkMatrix g0 (p ∘ Sum.inl)) ∧
        IsWellPosed (N.networkMatrix g0 (p ∘ Sum.inr)) ∧
        (decoupledIdentifiabilityMatrix N (N.networkMatrix g0 (p ∘ Sum.inl))
          (N.networkMatrix g0 (p ∘ Sum.inr))).rank = Fintype.card (UnknownEdge N) :=
      almostAllOn_of_mvPolynomial_ne_zero Q hQ_ne fun p hp ↦
        ⟨(hQ p hp).1, (hQ p hp).2.1, (hQ p hp).2.2.1⟩
    have hgen_dec : IsGenericallyDecoupledIdentifiable N g0 := by
      rw [IsGenericallyDecoupledIdentifiable]
      convert almostAllOn_of_mvPolynomial_ne_zero Q hQ_ne fun p hp ↦ (hQ p hp).2.2.2
    refine Or.inl ⟨⟨haa_full, hgen_dec⟩, fun ⟨hlt, _⟩ ↦ ?_⟩
    obtain ⟨p₀, hwp1, hwp2, hrk₀⟩ := hex
    exact (hlt p₀ hwp1 hwp2).ne hrk₀
  · push Not at hex
    have hlt : ∀ p : (UnknownEdge N ⊕ UnknownEdge N) → ℂ,
        IsWellPosed (N.networkMatrix g0 (p ∘ Sum.inl)) →
        IsWellPosed (N.networkMatrix g0 (p ∘ Sum.inr)) →
        (decoupledIdentifiabilityMatrix N (N.networkMatrix g0 (p ∘ Sum.inl))
          (N.networkMatrix g0 (p ∘ Sum.inr))).rank < Fintype.card (UnknownEdge N) :=
      fun p h1 h2 ↦ lt_of_le_of_ne (decoupledIdentifiabilityMatrix_rank_le_card N _ _) (hex p h1 h2)
    have hnot : ∀ p : (UnknownEdge N ⊕ UnknownEdge N) → ℂ,
        ¬ IsDecoupledIdentifiableAt N (N.networkMatrix g0 (p ∘ Sum.inl))
          (N.networkMatrix g0 (p ∘ Sum.inr)) := by
      intro p hdec
      rw [isDecoupledIdentifiableAt_iff_rank_eq_card] at hdec
      exact (hlt p hdec.1 hdec.2.1).ne hdec.2.2.2.2
    refine Or.inr ⟨⟨hlt, hnot⟩, fun ⟨haa, _⟩ ↦ ?_⟩
    obtain ⟨p₀, h1, h2, hrk₀⟩ := haa.exists
    exact hex p₀ h1 h2 hrk₀

/-- Polynomial (Zariski-open) dichotomy form of **Proposition 3.1**:
For any network topology `N` and known weights `g0`, either:
- `(i)` there exists a nonzero polynomial `Q` whose nonvanishing guarantees well-posedness, full
  column rank `|E^Δ|` of `K̂(G(x), G(x'))`, and decoupled identifiability, or
- `(ii)` `K̂(G(x), G(x'))` has rank `< |E^Δ|` at all well-posed `(G(x), G(x'))` and `N` is
  decoupled-identifiable at no `(G(x), G(x'))`. -/
theorem decoupled_identif_rank_poly_dichotomy [Finite B] [Finite C]
    (N : NetworkTopology V B C) [Fintype (UnknownEdge N)] (g0 : KnownEdge N → ℂ) :
    Xor
      (∃ Q : MvPolynomial (UnknownEdge N ⊕ UnknownEdge N) ℂ, Q ≠ 0 ∧
        ∀ p : (UnknownEdge N ⊕ UnknownEdge N) → ℂ, MvPolynomial.eval p Q ≠ 0 →
          IsWellPosed (N.networkMatrix g0 (p ∘ Sum.inl)) ∧
          IsWellPosed (N.networkMatrix g0 (p ∘ Sum.inr)) ∧
          (decoupledIdentifiabilityMatrix N (N.networkMatrix g0 (p ∘ Sum.inl))
            (N.networkMatrix g0 (p ∘ Sum.inr))).rank = Fintype.card (UnknownEdge N) ∧
          IsDecoupledIdentifiableAt N (N.networkMatrix g0 (p ∘ Sum.inl))
            (N.networkMatrix g0 (p ∘ Sum.inr)))
      ((∀ p : (UnknownEdge N ⊕ UnknownEdge N) → ℂ,
          IsWellPosed (N.networkMatrix g0 (p ∘ Sum.inl)) →
          IsWellPosed (N.networkMatrix g0 (p ∘ Sum.inr)) →
          (decoupledIdentifiabilityMatrix N (N.networkMatrix g0 (p ∘ Sum.inl))
            (N.networkMatrix g0 (p ∘ Sum.inr))).rank < Fintype.card (UnknownEdge N)) ∧
        ∀ p : (UnknownEdge N ⊕ UnknownEdge N) → ℂ,
          ¬ IsDecoupledIdentifiableAt N (N.networkMatrix g0 (p ∘ Sum.inl))
            (N.networkMatrix g0 (p ∘ Sum.inr))) := by
  by_cases hex : ∃ p₀ : (UnknownEdge N ⊕ UnknownEdge N) → ℂ,
      IsWellPosed (N.networkMatrix g0 (p₀ ∘ Sum.inl)) ∧
      IsWellPosed (N.networkMatrix g0 (p₀ ∘ Sum.inr)) ∧
      (decoupledIdentifiabilityMatrix N (N.networkMatrix g0 (p₀ ∘ Sum.inl))
        (N.networkMatrix g0 (p₀ ∘ Sum.inr))).rank = Fintype.card (UnknownEdge N)
  · refine Or.inl ⟨exists_poly_ne_zero_decoupled_fullRank_of_exists N g0 hex,
      fun ⟨hlt, _⟩ ↦ ?_⟩
    obtain ⟨p₀, hwp1, hwp2, hrk₀⟩ := hex
    exact (hlt p₀ hwp1 hwp2).ne hrk₀
  · push Not at hex
    have hlt : ∀ p : (UnknownEdge N ⊕ UnknownEdge N) → ℂ,
        IsWellPosed (N.networkMatrix g0 (p ∘ Sum.inl)) →
        IsWellPosed (N.networkMatrix g0 (p ∘ Sum.inr)) →
        (decoupledIdentifiabilityMatrix N (N.networkMatrix g0 (p ∘ Sum.inl))
          (N.networkMatrix g0 (p ∘ Sum.inr))).rank < Fintype.card (UnknownEdge N) :=
      fun p h1 h2 ↦ lt_of_le_of_ne (decoupledIdentifiabilityMatrix_rank_le_card N _ _) (hex p h1 h2)
    have hnot : ∀ p : (UnknownEdge N ⊕ UnknownEdge N) → ℂ,
        ¬ IsDecoupledIdentifiableAt N (N.networkMatrix g0 (p ∘ Sum.inl))
          (N.networkMatrix g0 (p ∘ Sum.inr)) := by
      intro p hdec
      rw [isDecoupledIdentifiableAt_iff_rank_eq_card] at hdec
      exact (hlt p hdec.1 hdec.2.1).ne hdec.2.2.2.2
    refine Or.inr ⟨⟨hlt, hnot⟩, fun ⟨Q, hQ, himp⟩ ↦ ?_⟩
    classical
    obtain ⟨p₀, hp₀⟩ := (almostAllOn_of_mvPolynomial_ne_zero Q hQ fun _ h ↦ h).exists
    exact hex p₀ (himp p₀ hp₀).1 (himp p₀ hp₀).2.1 (himp p₀ hp₀).2.2.1

/-- Footnote equivalence to Proposition 3.1: `N` is generically decoupled-identifiable at `g0` iff
`K̂(G(x), G(x'))` has full column rank `|E^Δ|` for almost all `(x, x')`. -/
theorem isGenericallyDecoupledIdentifiable_iff_almostAllOn_fullRank [Finite B] [Finite C]
    (N : NetworkTopology V B C) [Fintype (UnknownEdge N)]
    (g0 : KnownEdge N → ℂ) :
    IsGenericallyDecoupledIdentifiable N g0 ↔
      AlmostAllOn fun p : (UnknownEdge N ⊕ UnknownEdge N) → ℂ ↦
        IsWellPosed (N.networkMatrix g0 (p ∘ Sum.inl)) ∧
        IsWellPosed (N.networkMatrix g0 (p ∘ Sum.inr)) ∧
        (decoupledIdentifiabilityMatrix N (N.networkMatrix g0 (p ∘ Sum.inl))
          (N.networkMatrix g0 (p ∘ Sum.inr))).rank = Fintype.card (UnknownEdge N) := by
  refine Or.elim (decoupled_identif_rank_dichotomy N g0)
    (fun ⟨⟨haa, hdec⟩, _⟩ ↦ ⟨fun _ ↦ by convert haa, fun _ ↦ hdec⟩)
    (fun ⟨⟨_, hnot⟩, _⟩ ↦ ⟨fun hdec ↦ ?_, fun haa ↦ ?_⟩)
  · rw [IsGenericallyDecoupledIdentifiable] at hdec
    have huniv : {p : (UnknownEdge N ⊕ UnknownEdge N) → ℂ |
        ¬ IsDecoupledIdentifiableAt N (N.networkMatrix g0 (p ∘ Sum.inl))
          (N.networkMatrix g0 (p ∘ Sum.inr))} = Set.univ := Set.eq_univ_of_forall hnot
    have hemp := hdec.2
    rw [huniv, interior_univ] at hemp
    exact False.elim (Set.univ_nonempty.ne_empty hemp)
  · obtain ⟨p, hp⟩ := haa.exists
    exact absurd ((isDecoupledIdentifiableAt_iff_rank_eq_card N _ _).2
      ⟨hp.1, hp.2.1, networkMatrix_isSupportedOn N g0 _,
        networkMatrix_isSupportedOn N g0 _, hp.2.2⟩) (by convert hnot p)

/-- Polynomial witness equivalence for **Proposition 3.1**: `N` is generically
decoupled-identifiable at `g0` iff there exists a nonzero polynomial `Q` whose nonvanishing
guarantees well-posedness and full column rank `|E^Δ|` of `K̂(G(x), G(x'))`. -/
theorem isGenericallyDecoupledIdentifiable_iff_exists_poly_ne_zero_fullRank [Finite B] [Finite C]
    (N : NetworkTopology V B C) [Fintype (UnknownEdge N)]
    (g0 : KnownEdge N → ℂ) :
    IsGenericallyDecoupledIdentifiable N g0 ↔
      ∃ Q : MvPolynomial (UnknownEdge N ⊕ UnknownEdge N) ℂ, Q ≠ 0 ∧
        ∀ p : (UnknownEdge N ⊕ UnknownEdge N) → ℂ, MvPolynomial.eval p Q ≠ 0 →
          IsWellPosed (N.networkMatrix g0 (p ∘ Sum.inl)) ∧
          IsWellPosed (N.networkMatrix g0 (p ∘ Sum.inr)) ∧
          (decoupledIdentifiabilityMatrix N (N.networkMatrix g0 (p ∘ Sum.inl))
            (N.networkMatrix g0 (p ∘ Sum.inr))).rank = Fintype.card (UnknownEdge N) := by
  classical
  refine Or.elim (decoupled_identif_rank_poly_dichotomy N g0)
    (fun ⟨⟨Q, hQ, himp⟩, _⟩ ↦ ⟨fun _ ↦ ⟨Q, hQ, fun p hp ↦
      ⟨(himp p hp).1, (himp p hp).2.1, (himp p hp).2.2.1⟩⟩, fun _ ↦ ?_⟩)
    (fun ⟨⟨_, hnot⟩, _⟩ ↦ ⟨fun hdec ↦ ?_, fun ⟨Q, hQ, himp⟩ ↦ ?_⟩)
  · rw [IsGenericallyDecoupledIdentifiable]
    convert almostAllOn_of_mvPolynomial_ne_zero Q hQ fun p hp ↦ (himp p hp).2.2.2
  · rw [IsGenericallyDecoupledIdentifiable] at hdec
    have huniv : {p : (UnknownEdge N ⊕ UnknownEdge N) → ℂ |
        ¬ IsDecoupledIdentifiableAt N (N.networkMatrix g0 (p ∘ Sum.inl))
          (N.networkMatrix g0 (p ∘ Sum.inr))} = Set.univ := Set.eq_univ_of_forall hnot
    have hemp := hdec.2
    rw [huniv, interior_univ] at hemp
    exact False.elim (Set.univ_nonempty.ne_empty hemp)
  · obtain ⟨p, hp⟩ := (almostAllOn_of_mvPolynomial_ne_zero Q hQ fun _ h ↦ h).exists
    exact absurd ((isDecoupledIdentifiableAt_iff_rank_eq_card N _ _).2
      ⟨(himp p hp).1, (himp p hp).2.1, networkMatrix_isSupportedOn N g0 _,
        networkMatrix_isSupportedOn N g0 _, (himp p hp).2.2⟩) (hnot p)

end DecoupledIdentifiability

/-! ### 3. Propositions 3.2 and 3.3 -/

section Propositions32And33

variable {V B C : Type*} [Fintype V] [DecidableEq V]

/-- **Proposition 3.2**:
If a network is generically locally identifiable, then it is generically decoupled-identifiable. -/
theorem IsGenericallyLocallyIdentifiable.isGenericallyDecoupledIdentifiable
    [Finite B] [Finite C] {N : NetworkTopology V B C} {g0 : KnownEdge N → ℂ}
    (hloc : IsGenericallyLocallyIdentifiable N g0) :
    IsGenericallyDecoupledIdentifiable N g0 := by
  classical
  rw [isGenericallyLocallyIdentifiable_iff_almostAllOn_fullRank] at hloc
  obtain ⟨x₀, hwp₀, hrk₀⟩ := hloc.exists
  rw [isGenericallyDecoupledIdentifiable_iff_almostAllOn_fullRank]
  rcases decoupled_identif_rank_dichotomy N g0 with ⟨⟨haa, _⟩, _⟩ | ⟨⟨hlt, _⟩, _⟩
  · exact haa
  · exfalso
    have hdiag := hlt (Sum.elim x₀ x₀) hwp₀ hwp₀
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, decoupledIdentifiabilityMatrix_self] at hdiag
    exact hdiag.ne hrk₀

/-- At fixed `(x, x')`, `(N, G(x), G(x'))` is decoupled-identifiable if and only if the
decoupled network `decoupledNetwork N` with known weights `decoupledKnownWeights N g0 x x'` is
generically globally identifiable. -/
theorem isDecoupledIdentifiableAt_iff_decoupledNetwork_identifiable
    (N : NetworkTopology V B C) (g0 : KnownEdge N → ℂ)
    (x x' : UnknownEdge N → ℂ) :
    IsDecoupledIdentifiableAt N (N.networkMatrix g0 x) (N.networkMatrix g0 x') ↔
      IsGenericallyIdentifiable (decoupledNetwork N) (decoupledKnownWeights N g0 x x') := by
  classical
  have hpoint : ∀ δ : UnknownEdge (decoupledNetwork N) → ℂ,
      IsIdentifiableAt (decoupledNetwork N)
          ((decoupledNetwork N).networkMatrix (decoupledKnownWeights N g0 x x') δ) ↔
        IsDecoupledIdentifiableAt N (N.networkMatrix g0 x) (N.networkMatrix g0 x') := by
    intro δ
    let δ₀ : UnknownEdge N → ℂ := δ ∘ (decoupledUnknownEquiv N).symm
    have hδ_eq : δ = δ₀ ∘ decoupledUnknownEquiv N := by
      ext e; simp [δ₀]
    rw [hδ_eq, decoupledNetwork_networkMatrix_eq, isIdentifiableAt_def,
      isDecoupledIdentifiableAt_def, isWellPosed_decoupledNetworkMatrix]
    constructor
    · rintro ⟨⟨hwp1, hwp2⟩, _, huniq⟩
      refine ⟨hwp1, hwp2, networkMatrix_isSupportedOn N g0 x,
        networkMatrix_isSupportedOn N g0 x', fun Δ hsupp hcl ↦ ?_⟩
      let Gtilde := decoupledNetworkMatrix (N.networkMatrix g0 x)
        (N.networkMatrix g0 x') (unknownMatrix N δ₀ + Δ)
      have hwp_gt : IsWellPosed Gtilde :=
        (isWellPosed_decoupledNetworkMatrix _ _ _).2 ⟨hwp1, hwp2⟩
      have hsame : HasSameKnownAndZero (decoupledNetwork N)
          (decoupledNetworkMatrix (N.networkMatrix g0 x)
            (N.networkMatrix g0 x') (unknownMatrix N δ₀)) Gtilde := by
        refine ⟨?_, ?_⟩
        · intro u v hnt
          cases u <;> cases v
          · have hnt' : ¬ N.totalDigraph.Adj _ _ := fun h ↦
              hnt (Or.inl (show (decoupledNetwork N).knownEdges.Adj
                (Sum.inl _) (Sum.inl _) from h))
            simp [Gtilde, decoupledNetworkMatrix, networkMatrix_apply_of_not_totalAdj g0 x hnt']
          · have hnt' : ¬ N.unknownEdges.Adj _ _ := fun h ↦
              hnt (Or.inr (show (decoupledNetwork N).unknownEdges.Adj
                (Sum.inr _) (Sum.inl _) from h))
            simp [Gtilde, decoupledNetworkMatrix, unknownMatrix_apply_of_not_adj δ₀ hnt',
              hsupp.eq_zero_of_not_adj hnt']
          · simp [Gtilde, decoupledNetworkMatrix]
          · have hnt' : ¬ N.totalDigraph.Adj _ _ := fun h ↦
              hnt (Or.inl (show (decoupledNetwork N).knownEdges.Adj
                (Sum.inr _) (Sum.inr _) from h))
            simp [Gtilde, decoupledNetworkMatrix, networkMatrix_apply_of_not_totalAdj g0 x' hnt']
        · intro u v hnu
          cases u <;> cases v <;>
            simp only [Gtilde, decoupledNetworkMatrix, Matrix.fromBlocks_apply₁₁,
              Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
              Matrix.zero_apply]
          rw [Matrix.add_apply, hsupp.eq_zero_of_not_adj hnu, add_zero]
      have hcl_eq : closedLoopMatrix (decoupledNetwork N) Gtilde =
          closedLoopMatrix (decoupledNetwork N)
            (decoupledNetworkMatrix (N.networkMatrix g0 x)
              (N.networkMatrix g0 x') (unknownMatrix N δ₀)) := by
        rw [closedLoopMatrix_decoupledNetworkMatrix N hwp1 hwp2]
        rw [closedLoopMatrix_decoupledNetworkMatrix N hwp1 hwp2]
        simp only [Matrix.mul_add, Matrix.add_mul, hcl, add_zero]
      have hmat_eq := huniq Gtilde hwp_gt hsame hcl_eq
      have h12 := congrArg Matrix.toBlocks₁₂ hmat_eq
      simp only [Gtilde, decoupledNetworkMatrix, Matrix.toBlocks_fromBlocks₁₂] at h12
      exact add_eq_left.mp h12
    · rintro ⟨hwp1, hwp2, _, _, hdec⟩
      have hsupp_base : IsSupportedOn (decoupledNetwork N).totalDigraph
          (decoupledNetworkMatrix (N.networkMatrix g0 x)
            (N.networkMatrix g0 x') (unknownMatrix N δ₀)) := by
        rw [← decoupledNetwork_networkMatrix_eq]
        exact networkMatrix_isSupportedOn _ _ _
      refine ⟨⟨hwp1, hwp2⟩, hsupp_base, fun Gtilde hwp_gt hsame hcl ↦ ?_⟩
      obtain ⟨η, hη⟩ := exists_edgeMatrix_eq_of_isSupportedOn hsame.isSupportedOn_sub
      rw [← unknownMatrix_def] at hη
      let η₀ : UnknownEdge N → ℂ := η ∘ (decoupledUnknownEquiv N).symm
      have hη_eq : η = η₀ ∘ decoupledUnknownEquiv N := by ext e; simp [η₀]
      have hgt_eq : Gtilde = decoupledNetworkMatrix (N.networkMatrix g0 x)
          (N.networkMatrix g0 x') (unknownMatrix N (δ₀ + η₀)) := by
        have h1 : Gtilde = decoupledNetworkMatrix (N.networkMatrix g0 x)
            (N.networkMatrix g0 x') (unknownMatrix N δ₀) +
            unknownMatrix (decoupledNetwork N) (η₀ ∘ decoupledUnknownEquiv N) := by
          rw [← hη_eq]
          exact eq_add_of_sub_eq' hη.symm
        rw [h1]
        ext u v
        cases u with
        | inl i =>
          cases v with
          | inl j =>
            have hu : ¬ (decoupledNetwork N).unknownEdges.Adj (Sum.inl j) (Sum.inl i) := id
            simp [decoupledNetworkMatrix, unknownMatrix_apply_of_not_adj _ hu]
          | inr j =>
            simp only [Matrix.add_apply, decoupledNetworkMatrix, Matrix.fromBlocks_apply₁₂]
            by_cases hadj : N.unknownEdges.Adj j i
            · have hu : (decoupledNetwork N).unknownEdges.Adj (Sum.inr j) (Sum.inl i) := hadj
              simp [unknownMatrix_apply_of_adj _ hu, unknownMatrix_apply_of_adj _ hadj,
                decoupledUnknownEquiv]
            · have hu : ¬ (decoupledNetwork N).unknownEdges.Adj (Sum.inr j) (Sum.inl i) := hadj
              simp [unknownMatrix_apply_of_not_adj _ hu, unknownMatrix_apply_of_not_adj _ hadj]
        | inr i =>
          cases v with
          | inl j =>
            have hu : ¬ (decoupledNetwork N).unknownEdges.Adj (Sum.inl j) (Sum.inr i) := id
            simp [decoupledNetworkMatrix, unknownMatrix_apply_of_not_adj _ hu]
          | inr j =>
            have hu : ¬ (decoupledNetwork N).unknownEdges.Adj (Sum.inr j) (Sum.inr i) := id
            simp [decoupledNetworkMatrix, unknownMatrix_apply_of_not_adj _ hu]
      rw [hgt_eq] at hcl
      rw [closedLoopMatrix_decoupledNetworkMatrix N hwp1 hwp2] at hcl
      rw [closedLoopMatrix_decoupledNetworkMatrix N hwp1 hwp2] at hcl
      have hsub0 : measurementMatrix N * transferMatrix (N.networkMatrix g0 x) *
          unknownMatrix N η₀ * transferMatrix (N.networkMatrix g0 x') *
          excitationMatrix N = 0 := by
        have hdiff := sub_eq_zero.mpr hcl
        simpa only [unknownMatrix_add, Matrix.mul_add, Matrix.add_mul,
          add_sub_cancel_left] using hdiff
      have hη₀0 := hdec (unknownMatrix N η₀) (unknownMatrix_isSupportedOn N η₀) hsub0
      rw [hgt_eq, (unknownMatrix_eq_zero_iff N η₀).1 hη₀0, add_zero]
  rw [isGenericallyIdentifiable_iff]
  simp_rw [hpoint]
  constructor
  · intro h; simp [h, almostAllOn_true]
  · intro haa; obtain ⟨_, h⟩ := haa.exists; exact h

/-- **Proposition 3.3**:
A network `N` at known edge weights `g0` is generically decoupled-identifiable if and only if
its decoupled network `decoupledNetwork N` is generically identifiable for almost all `(x, x')`. -/
theorem isGenericallyDecoupledIdentifiable_iff_decoupledNetwork_genericallyIdentifiable
    (N : NetworkTopology V B C) (g0 : KnownEdge N → ℂ) :
    IsGenericallyDecoupledIdentifiable N g0 ↔
      by
        classical
        exact AlmostAllOn fun p : (UnknownEdge N ⊕ UnknownEdge N) → ℂ ↦
          IsGenericallyIdentifiable (decoupledNetwork N)
            (decoupledKnownWeights N g0 (p ∘ Sum.inl) (p ∘ Sum.inr)) := by
  classical
  rw [IsGenericallyDecoupledIdentifiable]
  refine ⟨fun h ↦ h.mono fun p hp ↦
    (isDecoupledIdentifiableAt_iff_decoupledNetwork_identifiable N g0 _ _).1 hp,
    fun h ↦ h.mono fun p hp ↦
    (isDecoupledIdentifiableAt_iff_decoupledNetwork_identifiable N g0 _ _).2 hp⟩

end Propositions32And33

/-! ### 4. Example 3.1 (`Figure 2`) -/

section Example31

/-- 3-node network of Example 3.1 (`Figure 2(a)`): nodes `0, 1, 2`, excitations `{0, 1}`,
measurement `{1}`, known edge `1 → 2`, and unknown edges `0 → 1` and `2 → 1`. -/
def fig2ExampleNetwork : NetworkTopology (Fin 3) (Fin 2) (Fin 1) where
  excNode := ⟨![0, 1], fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp_all⟩
  measNode := ⟨fun _ ↦ 1, fun _ _ _ ↦ Subsingleton.elim _ _⟩
  knownEdges := ⟨fun u v ↦ u = 1 ∧ v = 2⟩
  unknownEdges := ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 1)⟩
  disjoint_edges := by
    rw [disjoint_iff]
    ext u v
    simp only [Digraph.inf_adj, Digraph.bot_adj, iff_false]
    rintro ⟨⟨rfl, rfl⟩, ⟨h, _⟩ | ⟨h, _⟩⟩ <;> cases h

private lemma fig2_known_iff (a b : Fin 3) :
    fig2ExampleNetwork.knownEdges.Adj a b ↔ a = 1 ∧ b = 2 := by
  unfold fig2ExampleNetwork
  rfl

private lemma fig2_unknown_iff (a b : Fin 3) :
    fig2ExampleNetwork.unknownEdges.Adj a b ↔ (a = 0 ∧ b = 1) ∨ (a = 2 ∧ b = 1) := by
  unfold fig2ExampleNetwork
  rfl

private def fig2Edge01 : UnknownEdge fig2ExampleNetwork :=
  ⟨(0, 1), (fig2_unknown_iff 0 1).2 (Or.inl ⟨rfl, rfl⟩)⟩

private def fig2Edge21 : UnknownEdge fig2ExampleNetwork :=
  ⟨(2, 1), (fig2_unknown_iff 2 1).2 (Or.inr ⟨rfl, rfl⟩)⟩

private def fig2UnknownEquiv : UnknownEdge fig2ExampleNetwork ≃ Fin 2 where
  toFun e := if e.1.1 = 0 then 0 else 1
  invFun i := if i = 0 then fig2Edge01 else fig2Edge21
  left_inv e := by
    rcases e with ⟨⟨u, v⟩, hu⟩
    rcases (fig2_unknown_iff u v).1 hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · ext <;> simp [fig2Edge21]
  right_inv i := by fin_cases i <;> rfl

private lemma fig2_zero_transferMatrix (g0 : KnownEdge fig2ExampleNetwork → ℂ) :
    let G0 := fig2ExampleNetwork.networkMatrix g0 0
    IsWellPosed G0 ∧ transferMatrix G0 = 1 + G0 := by
  intro G0
  have hnot : ∀ a b : Fin 3, ¬ (a = 1 ∧ b = 2) → G0 b a = 0 := fun a b hn ↦ by
    by_cases hnt : fig2ExampleNetwork.totalDigraph.Adj a b
    · rcases (fig2ExampleNetwork.totalDigraph_adj a b).mp hnt with hk | hu
      · exact absurd ((fig2_known_iff a b).1 hk) hn
      · rcases (fig2_unknown_iff a b).1 hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have hu' : fig2ExampleNetwork.unknownEdges.Adj 0 1 :=
            (fig2_unknown_iff 0 1).2 (Or.inl ⟨rfl, rfl⟩)
          dsimp only [G0]
          rw [networkMatrix_apply_of_unknownAdj g0 0 hu', Pi.zero_apply]
        · have hu' : fig2ExampleNetwork.unknownEdges.Adj 2 1 :=
            (fig2_unknown_iff 2 1).2 (Or.inr ⟨rfl, rfl⟩)
          dsimp only [G0]
          rw [networkMatrix_apply_of_unknownAdj g0 0 hu', Pi.zero_apply]
    · exact networkMatrix_apply_of_not_totalAdj g0 0 hnt
  have hG_row0 : ∀ j : Fin 3, G0 0 j = 0 := fun j ↦ hnot j 0 (by fin_cases j <;> decide)
  have hG_row1 : ∀ j : Fin 3, G0 1 j = 0 := fun j ↦ hnot j 1 (by fin_cases j <;> decide)
  have hG_col2 : ∀ i : Fin 3, G0 i 2 = 0 := fun i ↦ hnot 2 i (by fin_cases i <;> decide)
  have hsq : G0 * G0 = 0 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.zero_apply, Fin.sum_univ_three,
      hG_row0, hG_row1, hG_col2, mul_zero, zero_mul, add_zero]
  have h1 : (1 - G0) * (1 + G0) = 1 := by
    calc (1 - G0) * (1 + G0) = 1 - G0 * G0 := by noncomm_ring
      _ = 1 := by rw [hsq, sub_zero]
  have h2 : (1 + G0) * (1 - G0) = 1 := by
    calc (1 + G0) * (1 - G0) = 1 - G0 * G0 := by noncomm_ring
      _ = 1 := by rw [hsq, sub_zero]
  have hwp : IsWellPosed G0 := by
    rw [isWellPosed_iff_isUnit]
    exact ⟨⟨1 - G0, 1 + G0, h1, h2⟩, rfl⟩
  refine ⟨hwp, ?_⟩
  rw [transferMatrix_def]
  exact Matrix.inv_eq_right_inv h1

/-- **Example 3.1 (`3-decoup-identif.tex`, Figure 2)**: Whenever the known transfer function
`g0 (1 → 2)` is nonzero, `K̂` has generic rank `2 = |E^Δ|` and `fig2ExampleNetwork` is
generically decoupled-identifiable. -/
theorem fig2ExampleNetwork_isGenericallyDecoupledIdentifiable
    (g0 : KnownEdge fig2ExampleNetwork → ℂ)
    (hg0 : ∀ h : fig2ExampleNetwork.knownEdges.Adj 1 2, g0 ⟨(1, 2), h⟩ ≠ 0) :
    IsGenericallyDecoupledIdentifiable fig2ExampleNetwork g0 := by
  let _ : Fintype (UnknownEdge fig2ExampleNetwork) :=
    Fintype.ofEquiv (Fin 2) fig2UnknownEquiv.symm
  rw [isGenericallyDecoupledIdentifiable_iff_almostAllOn_fullRank]
  rcases decoupled_identif_rank_dichotomy fig2ExampleNetwork g0 with
    ⟨⟨haa, _⟩, _⟩ | ⟨⟨hlt, _⟩, _⟩
  · exact haa
  · exfalso
    obtain ⟨hwp0, hT0⟩ := fig2_zero_transferMatrix g0
    set G0 := fig2ExampleNetwork.networkMatrix g0 0
    have hdiag := hlt 0 hwp0 hwp0
    simp only [Function.comp_def, Pi.zero_apply] at hdiag
    change (decoupledIdentifiabilityMatrix fig2ExampleNetwork G0 G0).rank < _ at hdiag
    have hk12 : fig2ExampleNetwork.knownEdges.Adj 1 2 := (fig2_known_iff 1 2).2 ⟨rfl, rfl⟩
    have hg0' : g0 ⟨(1, 2), hk12⟩ ≠ 0 := hg0 hk12
    have hG0_21 : G0 2 1 = g0 ⟨(1, 2), hk12⟩ :=
      networkMatrix_apply_of_knownAdj g0 0 hk12
    have hG0_not : ∀ a b : Fin 3, ¬ (a = 1 ∧ b = 2) → G0 b a = 0 := fun a b hn ↦ by
      by_cases hnt : fig2ExampleNetwork.totalDigraph.Adj a b
      · rcases (fig2ExampleNetwork.totalDigraph_adj a b).mp hnt with hk | hu
        · exact absurd ((fig2_known_iff a b).1 hk) hn
        · rcases (fig2_unknown_iff a b).1 hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · have hu' : fig2ExampleNetwork.unknownEdges.Adj 0 1 :=
              (fig2_unknown_iff 0 1).2 (Or.inl ⟨rfl, rfl⟩)
            dsimp only [G0]
            rw [networkMatrix_apply_of_unknownAdj g0 0 hu', Pi.zero_apply]
          · have hu' : fig2ExampleNetwork.unknownEdges.Adj 2 1 :=
              (fig2_unknown_iff 2 1).2 (Or.inr ⟨rfl, rfl⟩)
            dsimp only [G0]
            rw [networkMatrix_apply_of_unknownAdj g0 0 hu', Pi.zero_apply]
      · exact networkMatrix_apply_of_not_totalAdj g0 0 hnt
    have hT0_00 : transferMatrix G0 0 0 = 1 := by
      rw [hT0]; simp only [Matrix.add_apply, Matrix.one_apply, ↓reduceIte]
      rw [hG0_not 0 0 (by decide), add_zero]
    have hT0_01 : transferMatrix G0 0 1 = 0 := by
      rw [hT0]; simp only [Matrix.add_apply, Matrix.one_apply, Fin.reduceEq, ↓reduceIte, zero_add]
      exact hG0_not 1 0 (by decide)
    have hT0_10 : transferMatrix G0 1 0 = 0 := by
      rw [hT0]; simp only [Matrix.add_apply, Matrix.one_apply, Fin.reduceEq, ↓reduceIte, zero_add]
      exact hG0_not 0 1 (by decide)
    have hT0_20 : transferMatrix G0 2 0 = 0 := by
      rw [hT0]; simp only [Matrix.add_apply, Matrix.one_apply, Fin.reduceEq, ↓reduceIte, zero_add]
      exact hG0_not 0 2 (by decide)
    have hT0_21 : transferMatrix G0 2 1 = g0 ⟨(1, 2), hk12⟩ := by
      rw [hT0]; simp only [Matrix.add_apply, Matrix.one_apply, Fin.reduceEq, ↓reduceIte, zero_add]
      exact hG0_21
    have hT0_11 : transferMatrix G0 1 1 = 1 := by
      rw [hT0]; simp only [Matrix.add_apply, Matrix.one_apply, ↓reduceIte]
      rw [hG0_not 1 1 (by decide), add_zero]
    have hexc0 : fig2ExampleNetwork.excNode 0 = 0 := by unfold fig2ExampleNetwork; rfl
    have hexc1 : fig2ExampleNetwork.excNode 1 = 1 := by unfold fig2ExampleNetwork; rfl
    have hmeas0 : fig2ExampleNetwork.measNode 0 = 1 := by unfold fig2ExampleNetwork; rfl
    have hedge0 : (fig2UnknownEquiv.symm 0).1 = (0, 1) := rfl
    have hedge1 : (fig2UnknownEquiv.symm 1).1 = (2, 1) := rfl
    have hrk2 : (decoupledIdentifiabilityMatrix fig2ExampleNetwork G0 G0).rank = 2 := by
      let rowEmb : Fin 2 ↪ Fin 2 × Fin 1 :=
        ⟨fun i : Fin 2 ↦ (i, 0), fun a b h ↦ (Prod.mk.inj h).1⟩
      let M : Matrix (Fin 2) (Fin 2) ℂ :=
        (decoupledIdentifiabilityMatrix fig2ExampleNetwork G0 G0).submatrix
          rowEmb fig2UnknownEquiv.symm
      have hM00 : M 0 0 = 1 := by
        change decoupledIdentifiabilityMatrix fig2ExampleNetwork G0 G0 (0, 0)
          (fig2UnknownEquiv.symm 0) = 1
        rw [decoupledIdentifiabilityMatrix_apply, hexc0, hmeas0, hedge0]
        dsimp only
        rw [hT0_00, hT0_11, mul_one]
      have hM01 : M 0 1 = 0 := by
        change decoupledIdentifiabilityMatrix fig2ExampleNetwork G0 G0 (0, 0)
          (fig2UnknownEquiv.symm 1) = 0
        rw [decoupledIdentifiabilityMatrix_apply, hexc0, hmeas0, hedge1]
        dsimp only
        rw [hT0_20, hT0_11, zero_mul]
      have hM10 : M 1 0 = 0 := by
        change decoupledIdentifiabilityMatrix fig2ExampleNetwork G0 G0 (1, 0)
          (fig2UnknownEquiv.symm 0) = 0
        rw [decoupledIdentifiabilityMatrix_apply, hexc1, hmeas0, hedge0]
        dsimp only
        rw [hT0_01, hT0_11, zero_mul]
      have hM11 : M 1 1 = g0 ⟨(1, 2), hk12⟩ := by
        change decoupledIdentifiabilityMatrix fig2ExampleNetwork G0 G0 (1, 0)
          (fig2UnknownEquiv.symm 1) = g0 ⟨(1, 2), hk12⟩
        rw [decoupledIdentifiabilityMatrix_apply, hexc1, hmeas0, hedge1]
        dsimp only
        rw [hT0_21, hT0_11, mul_one]
      have hM : M = !![1, 0; 0, g0 ⟨(1, 2), hk12⟩] := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [hM00, hM01, hM10, hM11]
      have hdetM : M.det ≠ 0 := by
        rw [hM, Matrix.det_fin_two]
        simp [hg0']
      have hge : 2 ≤ (decoupledIdentifiabilityMatrix fig2ExampleNetwork G0 G0).rank :=
        Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mpr
          ⟨rowEmb, fig2UnknownEquiv.symm, hdetM⟩
      have hle : (decoupledIdentifiabilityMatrix fig2ExampleNetwork G0 G0).rank ≤ 2 := by
        calc (decoupledIdentifiabilityMatrix fig2ExampleNetwork G0 G0).rank
            ≤ Fintype.card (UnknownEdge fig2ExampleNetwork) :=
              decoupledIdentifiabilityMatrix_rank_le_card fig2ExampleNetwork G0 G0
          _ = 2 := by rw [Fintype.card_congr fig2UnknownEquiv, Fintype.card_fin]
      omega
    have hcard : Fintype.card (UnknownEdge fig2ExampleNetwork) = 2 := by
      rw [Fintype.card_congr fig2UnknownEquiv, Fintype.card_fin]
    omega

/-- **Sharpness of `g0 (1 → 2) ≠ 0` in Example 3.1**: When the known transfer function
`g0 (1 → 2)` vanishes (violating the nonzero-entry topology convention `1-intro.tex:14`),
`fig2ExampleNetwork` is not generically decoupled-identifiable. -/
theorem fig2ExampleNetwork_not_isGenericallyDecoupledIdentifiable_of_zero
    (g0 : KnownEdge fig2ExampleNetwork → ℂ)
    (hg0 : ∀ h : fig2ExampleNetwork.knownEdges.Adj 1 2, g0 ⟨(1, 2), h⟩ = 0) :
    ¬ IsGenericallyDecoupledIdentifiable fig2ExampleNetwork g0 := by
  classical
  intro hgen
  obtain ⟨p, hp⟩ := hgen.exists
  have hGsq : ∀ x : UnknownEdge fig2ExampleNetwork → ℂ,
      fig2ExampleNetwork.networkMatrix g0 x * fig2ExampleNetwork.networkMatrix g0 x = 0 := by
    intro x
    set G := fig2ExampleNetwork.networkMatrix g0 x
    have hcol1 : ∀ i : Fin 3, G i 1 = 0 := fun i ↦ by
      fin_cases i
      · exact networkMatrix_apply_of_not_totalAdj g0 x (by
          intro h; rcases (fig2ExampleNetwork.totalDigraph_adj 1 0).mp h with hk | hu <;>
            [rcases (fig2_known_iff 1 0).1 hk with ⟨_, h1⟩;
             rcases (fig2_unknown_iff 1 0).1 hu with ⟨h1, _⟩ | ⟨h1, _⟩] <;> cases h1)
      · exact networkMatrix_apply_of_not_totalAdj g0 x (by
          intro h; rcases (fig2ExampleNetwork.totalDigraph_adj 1 1).mp h with hk | hu <;>
            [rcases (fig2_known_iff 1 1).1 hk with ⟨_, h1⟩;
             rcases (fig2_unknown_iff 1 1).1 hu with ⟨h1, _⟩ | ⟨h1, _⟩] <;> cases h1)
      · have hk : fig2ExampleNetwork.knownEdges.Adj 1 2 := (fig2_known_iff 1 2).2 ⟨rfl, rfl⟩
        dsimp only [G]
        erw [networkMatrix_apply_of_knownAdj g0 x hk]
        exact hg0 hk
    have hrow02 : ∀ (i : Fin 3) (j : Fin 3), i = 0 ∨ i = 2 → G i j = 0 := fun i j hi ↦ by
      rcases hi with rfl | rfl
      · exact networkMatrix_apply_of_not_totalAdj g0 x (by
          intro h; rcases (fig2ExampleNetwork.totalDigraph_adj j 0).mp h with hk | hu <;>
            [rcases (fig2_known_iff j 0).1 hk with ⟨_, h1⟩;
             rcases (fig2_unknown_iff j 0).1 hu with ⟨_, h1⟩ | ⟨_, h1⟩] <;> cases h1)
      · fin_cases j
        · exact networkMatrix_apply_of_not_totalAdj g0 x (by
            intro h; rcases (fig2ExampleNetwork.totalDigraph_adj 0 2).mp h with hk | hu <;>
              [rcases (fig2_known_iff 0 2).1 hk with ⟨h1, _⟩;
               rcases (fig2_unknown_iff 0 2).1 hu with ⟨_, h1⟩ | ⟨_, h1⟩] <;> cases h1)
        · exact hcol1 2
        · exact networkMatrix_apply_of_not_totalAdj g0 x (by
            intro h; rcases (fig2ExampleNetwork.totalDigraph_adj 2 2).mp h with hk | hu <;>
              [rcases (fig2_known_iff 2 2).1 hk with ⟨h1, _⟩;
               rcases (fig2_unknown_iff 2 2).1 hu with ⟨_, h1⟩ | ⟨_, h1⟩] <;> cases h1)
    ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.zero_apply]
    rw [hrow02 0 j (Or.inl rfl), hcol1 i, hrow02 2 j (Or.inr rfl)]
    simp
  have hT : ∀ x : UnknownEdge fig2ExampleNetwork → ℂ,
      transferMatrix (fig2ExampleNetwork.networkMatrix g0 x) =
        1 + fig2ExampleNetwork.networkMatrix g0 x := by
    intro x
    set G := fig2ExampleNetwork.networkMatrix g0 x
    have hmul : (1 - G) * (1 + G) = 1 := by
      rw [mul_add, mul_one, sub_mul, one_mul, hGsq x, sub_zero, sub_add_cancel]
    rw [transferMatrix_def]
    exact Matrix.inv_eq_right_inv hmul
  let Δ : Matrix (Fin 3) (Fin 3) ℂ := unknownMatrix fig2ExampleNetwork (Pi.single fig2Edge21 1)
  have hΔ_supp : IsSupportedOn fig2ExampleNetwork.unknownEdges Δ :=
    unknownMatrix_isSupportedOn fig2ExampleNetwork _
  have hprod0 : measurementMatrix fig2ExampleNetwork *
      transferMatrix (fig2ExampleNetwork.networkMatrix g0 (p ∘ Sum.inl)) * Δ *
      transferMatrix (fig2ExampleNetwork.networkMatrix g0 (p ∘ Sum.inr)) *
      excitationMatrix fig2ExampleNetwork = 0 := by
    ext c b
    have hvec := decoupledIdentifiabilityMatrix_mulVec fig2ExampleNetwork
      (fig2ExampleNetwork.networkMatrix g0 (p ∘ Sum.inl))
      (fig2ExampleNetwork.networkMatrix g0 (p ∘ Sum.inr))
      (Pi.single fig2Edge21 1)
    have hcol : ∀ b' : Fin 2, ∀ c' : Fin 1,
        decoupledIdentifiabilityMatrix fig2ExampleNetwork
          (fig2ExampleNetwork.networkMatrix g0 (p ∘ Sum.inl))
          (fig2ExampleNetwork.networkMatrix g0 (p ∘ Sum.inr)) (b', c') fig2Edge21 = 0 := by
      intro b' c'
      rw [decoupledIdentifiabilityMatrix_apply, hT (p ∘ Sum.inr)]
      have hexc_le : fig2ExampleNetwork.excNode b' = 0 ∨ fig2ExampleNetwork.excNode b' = 1 := by
        fin_cases b' <;> [left; right] <;> unfold fig2ExampleNetwork <;> rfl
      have hG20 : fig2ExampleNetwork.networkMatrix g0 (p ∘ Sum.inr) 2 0 = 0 :=
        networkMatrix_apply_of_not_totalAdj g0 (p ∘ Sum.inr) (by
          intro h; rcases (fig2ExampleNetwork.totalDigraph_adj 0 2).mp h with hk | hu <;>
            [rcases (fig2_known_iff 0 2).1 hk with ⟨h1, _⟩;
             rcases (fig2_unknown_iff 0 2).1 hu with ⟨_, h1⟩ | ⟨_, h1⟩] <;> cases h1)
      have hG21 : fig2ExampleNetwork.networkMatrix g0 (p ∘ Sum.inr) 2 1 = 0 := by
        have hk : fig2ExampleNetwork.knownEdges.Adj 1 2 := (fig2_known_iff 1 2).2 ⟨rfl, rfl⟩
        rw [networkMatrix_apply_of_knownAdj g0 (p ∘ Sum.inr) hk]
        exact hg0 hk
      rcases hexc_le with h0 | h1
      · simp [fig2Edge21, h0, hG20]
      · simp [fig2Edge21, h1, hG21]
    have hmulVec0 : decoupledIdentifiabilityMatrix fig2ExampleNetwork
        (fig2ExampleNetwork.networkMatrix g0 (p ∘ Sum.inl))
        (fig2ExampleNetwork.networkMatrix g0 (p ∘ Sum.inr)) *ᵥ
        (Pi.single fig2Edge21 1) = 0 := by
      ext ⟨b', c'⟩
      simp [Matrix.mulVec_single, hcol b' c']
    rw [hmulVec0] at hvec
    exact (congrFun hvec.symm (b, c)).trans (by simp)
  have hΔ0 := hp.2.2.2.2 Δ hΔ_supp hprod0
  have h10 : (1 : ℂ) = 0 := by
    have := (unknownMatrix_eq_zero_iff fig2ExampleNetwork (Pi.single fig2Edge21 1)).mp hΔ0
    simpa using congrFun this fig2Edge21
  exact one_ne_zero h10

end Example31

end Papers.arxiv_2110_00126
