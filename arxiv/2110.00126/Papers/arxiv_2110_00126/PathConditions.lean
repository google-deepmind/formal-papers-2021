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

public import PaperLib.Combinatorics.Digraph.TransferMatrixRank
public import Papers.arxiv_2110_00126.DecoupledIdentifiability
public import Papers.arxiv_2110_00126.Identifiability
public import Papers.arxiv_2110_00126.Network
public import Papers.arxiv_2110_00126.SignatureFactorization

import PaperLib.Combinatorics.Digraph.TransferGenericRank
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Algebra.MvPolynomial.Sum
import TauCeti.Combinatorics.Network.Walk
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Path-Based Necessary and Sufficient Conditions for Decoupled Identifiability

Formalization of Section IV (`Corollary IV.1`, `Equations (8)–(9)`, `Lemma IV.1`, `Proposition
IV.1`,
`Lemma IV.2`, and `Theorem IV.1`) and Appendix Section B (`Equations (12)–(15)`) of Antoine Legat
and Julien M. Hendrickx, *Path-Based Conditions for Local Network Identifiability -- Full Version*
(`arXiv:2110.00126v1`, 2021-09-30).

## Main declarations

- **Square decoupled Jacobian & determinant dichotomy (`Corollary IV.1`, `Eq. (9)`)**:
  `Papers.arxiv_2110_00126.decoupledSquareMatrix`,
  `Papers.arxiv_2110_00126.decoupled_identif_det_dichotomy`,
  `Papers.arxiv_2110_00126.decoupled_identif_det_poly_dichotomy`,
  `Papers.arxiv_2110_00126.isGenericallyDecoupledIdentifiable_iff_almostAllOn_det_ne_zero`,
  `Papers.arxiv_2110_00126.isGenericallyDecoupledIdentifiable_iff_exists_poly_ne_zero_det_ne_zero`,
  `Papers.arxiv_2110_00126.det_decoupledSquareMatrix_eq_leibniz`.
- **Generic transfer submatrix rank (`Lemma IV.1`, `Eq. (10)`)**:
  `Papers.arxiv_2110_00126.jointNetworkMatrix`,
  `Papers.arxiv_2110_00126.transferSubmatrix_rank_le_maxVertexDisjointPaths`,
  `Papers.arxiv_2110_00126.exists_poly_ne_zero_transferSubmatrix_rank_eq`,
  `Papers.arxiv_2110_00126.lemma_grank_vdp`,
  `Papers.arxiv_2110_00126.transferMatrix_entry_eq_zero_of_not_reachable`,
  `Papers.arxiv_2110_00126.exists_poly_ne_zero_transferMatrix_entry_ne_zero_of_reachable`.
- **Weak path condition (`Proposition IV.1`)**:
  `Papers.arxiv_2110_00126.IsConnectedBijectiveAssignation`,
  `Papers.arxiv_2110_00126.weak_condition_necessary`,
  `Papers.arxiv_2110_00126.weak_condition_sufficient_poly`,
  `Papers.arxiv_2110_00126.weak_condition_sufficient_generic_known`.
- **Excitation / measurement vertex-disjoint path conditions (`Lemma IV.2`)**:
  `Papers.arxiv_2110_00126.IsValidExcitationAssignation`,
  `Papers.arxiv_2110_00126.IsValidMeasurementAssignation`,
  `Papers.arxiv_2110_00126.excitation_assignation_necessary`,
  `Papers.arxiv_2110_00126.excitation_assignation_sufficient_poly`,
  `Papers.arxiv_2110_00126.excitation_assignation_sufficient_generic_known`,
  `Papers.arxiv_2110_00126.measurement_assignation_necessary`,
  `Papers.arxiv_2110_00126.measurement_assignation_sufficient_poly`,
  `Papers.arxiv_2110_00126.measurement_assignation_sufficient_generic_known`.
- **Strong path-based condition (`Theorem IV.1`)**:
  `Papers.arxiv_2110_00126.IsStrongAssignation`,
  `Papers.arxiv_2110_00126.strong_condition_necessary`,
  `Papers.arxiv_2110_00126.strong_condition_sufficient_poly`,
  `Papers.arxiv_2110_00126.strong_condition_sufficient_generic_known`.

## Source correspondence

- `4-conditions.tex`: Corollary IV.1, Equation `(9)`, Lemma IV.1 (Eq. `(10)`),
  Proposition IV.1, Lemma IV.2, Theorem IV.1.
- `7-appendix.tex`: Appendix Section B (`7-appendix.tex:60-234`).

## Implementation notes

- In `4-conditions.tex`, the sufficiency statements of Proposition
  IV.1, Lemma IV.2, and Theorem IV.1 omit the explicit qualifier that the known edge weights `G⁰`
  are generic (whereas Lemma IV.1 at `4-conditions.tex:103-105` explicitly notes that generic rank
  requires almost all `G⁰` as well as almost all `G^Δ`). Fixed-`G⁰` sufficiency can fail both at
  `G⁰ = 0` (`fixed_known_zero_unique_assignation_not_decoupledIdentifiable`) and even when every
  known edge weight is nonzero via parallel cancellation
  (`fixed_known_nonzero_unique_assignation_not_decoupledIdentifiable` in
  `Papers/arxiv_2110_00126/ErrataWitnesses.lean`). Each sufficiency theorem below states the exact
  generic-`G⁰` conclusion (`AlmostAllOn fun g0 ↦ IsGenericallyDecoupledIdentifiable N g0`).
-/

public section

namespace Papers.arxiv_2110_00126

open Complex Matrix MeasureTheory MvPolynomial TauCeti

/-! ### 1. Square decoupled Jacobian, Corollary IV.1, and Leibniz expansion (`Eq. (9)`) -/

section SquareDecoupledJacobian

variable {V B C : Type*} [Fintype V] [DecidableEq V]

/-- Square reindexing of `decoupledIdentifiabilityMatrix N G G'` along a bijection
`σ₀ : UnknownEdge N ≃ B × C` when `|E^Δ| = n_B * n_C`. -/
@[expose] noncomputable def decoupledSquareMatrix (N : NetworkTopology V B C)
    (σ₀ : UnknownEdge N ≃ B × C) (G G' : Matrix V V ℂ) :
    Matrix (UnknownEdge N) (UnknownEdge N) ℂ :=
  Matrix.of fun e α ↦ decoupledIdentifiabilityMatrix N G G' (σ₀ e) α

lemma decoupledSquareMatrix_def (N : NetworkTopology V B C)
    (σ₀ : UnknownEdge N ≃ B × C) (G G' : Matrix V V ℂ) :
    decoupledSquareMatrix N σ₀ G G' =
      Matrix.of fun e α ↦ decoupledIdentifiabilityMatrix N G G' (σ₀ e) α := rfl

@[simp] theorem decoupledSquareMatrix_apply (N : NetworkTopology V B C)
    (σ₀ : UnknownEdge N ≃ B × C) (G G' : Matrix V V ℂ) (e α : UnknownEdge N) :
    decoupledSquareMatrix N σ₀ G G' e α =
      transferMatrix G' α.1.1 (N.excNode (σ₀ e).1) *
        transferMatrix G (N.measNode (σ₀ e).2) α.1.2 := by
  change decoupledIdentifiabilityMatrix N G G' ((σ₀ e).1, (σ₀ e).2) α = _
  rw [decoupledIdentifiabilityMatrix_apply]

/-- `decoupledSquareMatrix N σ₀ G G'` has the same rank as `decoupledIdentifiabilityMatrix N G G'`.
-/
theorem decoupledSquareMatrix_rank_eq (N : NetworkTopology V B C) [Fintype (UnknownEdge N)]
    (σ₀ : UnknownEdge N ≃ B × C) (G G' : Matrix V V ℂ) :
    (decoupledSquareMatrix N σ₀ G G').rank = (decoupledIdentifiabilityMatrix N G G').rank := by
  have hsub : decoupledSquareMatrix N σ₀ G G' =
      (decoupledIdentifiabilityMatrix N G G').submatrix σ₀ (Equiv.refl _) := by
    ext e α; rfl
  rw [hsub, Matrix.rank_submatrix]

/-- Over a field, a square matrix indexed by `UnknownEdge N` has rank `Fintype.card (UnknownEdge N)`
if and only if its determinant is nonzero. -/
theorem rank_eq_card_iff_det_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) : M.rank = Fintype.card ι ↔ M.det ≠ 0 := by
  rw [Matrix.rank_eq_card_iff_mulVec_injective, Matrix.mulVec_injective_iff_isUnit,
    Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

/-- `K̂(G, G')` has full column rank `|E^Δ|` iff `det (decoupledSquareMatrix N σ₀ G G') ≠ 0`. -/
theorem decoupledIdentifiabilityMatrix_rank_eq_card_iff_det_ne_zero (N : NetworkTopology V B C)
    [Fintype (UnknownEdge N)] (σ₀ : UnknownEdge N ≃ B × C) (G G' : Matrix V V ℂ) :
    (decoupledIdentifiabilityMatrix N G G').rank = Fintype.card (UnknownEdge N) ↔
      (decoupledSquareMatrix N σ₀ G G').det ≠ 0 := by
  rw [← decoupledSquareMatrix_rank_eq N σ₀ G G', rank_eq_card_iff_det_ne_zero]

/-- **Corollary 4.1**:
When `|E^Δ| = n_B n_C` (witnessed by `σ₀ : UnknownEdge N ≃ B × C`), for any known edge weights `g0`,
exactly one of the following holds:
- `(i)` `det K̂(G(x), G(x')) ≠ 0` for almost all `(x, x')` and `N` is generically
  decoupled-identifiable;
- `(ii)` `det K̂(G(x), G(x')) = 0` at every well-posed `(G(x), G(x'))` and `N` is
  decoupled-identifiable at no `(G(x), G(x'))`. -/
theorem decoupled_identif_det_dichotomy (N : NetworkTopology V B C) [Finite B] [Finite C]
    [Fintype (UnknownEdge N)] (σ₀ : UnknownEdge N ≃ B × C) (g0 : KnownEdge N → ℂ) :
    Xor
      ((AlmostAllOn fun p : (UnknownEdge N ⊕ UnknownEdge N) → ℂ ↦
          IsWellPosed (N.networkMatrix g0 (p ∘ Sum.inl)) ∧
          IsWellPosed (N.networkMatrix g0 (p ∘ Sum.inr)) ∧
          (decoupledSquareMatrix N σ₀ (N.networkMatrix g0 (p ∘ Sum.inl))
            (N.networkMatrix g0 (p ∘ Sum.inr))).det ≠ 0) ∧
        IsGenericallyDecoupledIdentifiable N g0)
      ((∀ p : (UnknownEdge N ⊕ UnknownEdge N) → ℂ,
          IsWellPosed (N.networkMatrix g0 (p ∘ Sum.inl)) →
          IsWellPosed (N.networkMatrix g0 (p ∘ Sum.inr)) →
          (decoupledSquareMatrix N σ₀ (N.networkMatrix g0 (p ∘ Sum.inl))
            (N.networkMatrix g0 (p ∘ Sum.inr))).det = 0) ∧
        ∀ p : (UnknownEdge N ⊕ UnknownEdge N) → ℂ,
          ¬ IsDecoupledIdentifiableAt N (N.networkMatrix g0 (p ∘ Sum.inl))
            (N.networkMatrix g0 (p ∘ Sum.inr))) := by
  have := Fintype.ofFinite B
  have := Fintype.ofFinite C
  have hd := decoupled_identif_rank_dichotomy N g0
  have hrk_le : ∀ G G' : Matrix V V ℂ,
      (decoupledIdentifiabilityMatrix N G G').rank ≤ Fintype.card (UnknownEdge N) :=
    fun G G' ↦ (LinearMap.finrank_range_le _).trans_eq (Module.finrank_fintype_fun_eq_card ℂ)
  simp only [decoupledIdentifiabilityMatrix_rank_eq_card_iff_det_ne_zero N σ₀,
    Nat.lt_iff_le_and_ne, hrk_le, true_and, ne_eq, not_not] at hd
  exact hd

/-- Equivalence form of Corollary 4.1: `N` is generically decoupled-identifiable at `g0` iff
`det K̂(G(x), G(x')) ≠ 0` for almost all `(x, x')`. -/
theorem isGenericallyDecoupledIdentifiable_iff_almostAllOn_det_ne_zero (N : NetworkTopology V B C)
    [Finite B] [Finite C] [Fintype (UnknownEdge N)] (σ₀ : UnknownEdge N ≃ B × C)
    (g0 : KnownEdge N → ℂ) :
    IsGenericallyDecoupledIdentifiable N g0 ↔
      AlmostAllOn fun p : (UnknownEdge N ⊕ UnknownEdge N) → ℂ ↦
        IsWellPosed (N.networkMatrix g0 (p ∘ Sum.inl)) ∧
        IsWellPosed (N.networkMatrix g0 (p ∘ Sum.inr)) ∧
        (decoupledSquareMatrix N σ₀ (N.networkMatrix g0 (p ∘ Sum.inl))
          (N.networkMatrix g0 (p ∘ Sum.inr))).det ≠ 0 := by
  have := Fintype.ofFinite B
  have := Fintype.ofFinite C
  rw [isGenericallyDecoupledIdentifiable_iff_almostAllOn_fullRank]
  simp only [decoupledIdentifiabilityMatrix_rank_eq_card_iff_det_ne_zero N σ₀]

/-- Polynomial (Zariski-open) dichotomy form of **Corollary 4.1**:
When `|E^Δ| = n_B n_C` (witnessed by `σ₀ : UnknownEdge N ≃ B × C`), for any known edge weights `g0`,
either:
- `(i)` there exists a nonzero polynomial `Q` whose nonvanishing guarantees well-posedness,
  `det K̂(G(x), G(x')) ≠ 0`, and decoupled identifiability, or
- `(ii)` `det K̂(G(x), G(x')) = 0` at every well-posed `(G(x), G(x'))` and `N` is
  decoupled-identifiable at no `(G(x), G(x'))`. -/
theorem decoupled_identif_det_poly_dichotomy (N : NetworkTopology V B C) [Finite B] [Finite C]
    [Fintype (UnknownEdge N)] (σ₀ : UnknownEdge N ≃ B × C) (g0 : KnownEdge N → ℂ) :
    Xor
      (∃ Q : MvPolynomial (UnknownEdge N ⊕ UnknownEdge N) ℂ, Q ≠ 0 ∧
        ∀ p : (UnknownEdge N ⊕ UnknownEdge N) → ℂ, MvPolynomial.eval p Q ≠ 0 →
          IsWellPosed (N.networkMatrix g0 (p ∘ Sum.inl)) ∧
          IsWellPosed (N.networkMatrix g0 (p ∘ Sum.inr)) ∧
          (decoupledSquareMatrix N σ₀ (N.networkMatrix g0 (p ∘ Sum.inl))
            (N.networkMatrix g0 (p ∘ Sum.inr))).det ≠ 0 ∧
          IsDecoupledIdentifiableAt N (N.networkMatrix g0 (p ∘ Sum.inl))
            (N.networkMatrix g0 (p ∘ Sum.inr)))
      ((∀ p : (UnknownEdge N ⊕ UnknownEdge N) → ℂ,
          IsWellPosed (N.networkMatrix g0 (p ∘ Sum.inl)) →
          IsWellPosed (N.networkMatrix g0 (p ∘ Sum.inr)) →
          (decoupledSquareMatrix N σ₀ (N.networkMatrix g0 (p ∘ Sum.inl))
            (N.networkMatrix g0 (p ∘ Sum.inr))).det = 0) ∧
        ∀ p : (UnknownEdge N ⊕ UnknownEdge N) → ℂ,
          ¬ IsDecoupledIdentifiableAt N (N.networkMatrix g0 (p ∘ Sum.inl))
            (N.networkMatrix g0 (p ∘ Sum.inr))) := by
  have := Fintype.ofFinite B
  have := Fintype.ofFinite C
  have hd := decoupled_identif_rank_poly_dichotomy N g0
  have hrk_le : ∀ G G' : Matrix V V ℂ,
      (decoupledIdentifiabilityMatrix N G G').rank ≤ Fintype.card (UnknownEdge N) :=
    fun G G' ↦ (LinearMap.finrank_range_le _).trans_eq (Module.finrank_fintype_fun_eq_card ℂ)
  simp only [decoupledIdentifiabilityMatrix_rank_eq_card_iff_det_ne_zero N σ₀,
    Nat.lt_iff_le_and_ne, hrk_le, true_and, ne_eq, not_not] at hd
  exact hd

/-- Polynomial witness equivalence for **Corollary 4.1**: `N` is generically decoupled-identifiable
at `g0` iff there exists a nonzero polynomial `Q` whose nonvanishing guarantees well-posedness and
`det K̂(G(x), G(x')) ≠ 0`. -/
theorem isGenericallyDecoupledIdentifiable_iff_exists_poly_ne_zero_det_ne_zero
    (N : NetworkTopology V B C) [Finite B] [Finite C] [Fintype (UnknownEdge N)]
    (σ₀ : UnknownEdge N ≃ B × C) (g0 : KnownEdge N → ℂ) :
    IsGenericallyDecoupledIdentifiable N g0 ↔
      ∃ Q : MvPolynomial (UnknownEdge N ⊕ UnknownEdge N) ℂ, Q ≠ 0 ∧
        ∀ p : (UnknownEdge N ⊕ UnknownEdge N) → ℂ, MvPolynomial.eval p Q ≠ 0 →
          IsWellPosed (N.networkMatrix g0 (p ∘ Sum.inl)) ∧
          IsWellPosed (N.networkMatrix g0 (p ∘ Sum.inr)) ∧
          (decoupledSquareMatrix N σ₀ (N.networkMatrix g0 (p ∘ Sum.inl))
            (N.networkMatrix g0 (p ∘ Sum.inr))).det ≠ 0 := by
  have := Fintype.ofFinite B
  have := Fintype.ofFinite C
  rw [isGenericallyDecoupledIdentifiable_iff_exists_poly_ne_zero_fullRank]
  simp only [decoupledIdentifiabilityMatrix_rank_eq_card_iff_det_ne_zero N σ₀]

/-- **Leibniz formula for `det K̂(G, G')` (`Eq. (9)`)**:
`det K̂ = ∑_{σ : E^Δ ≃ B × C} sgn(σ) ∏_{α ∈ E^Δ}`
`  T'_{α.1, excNode (σ α).1} T_{measNode (σ α).2, α.2}`. -/
theorem det_decoupledSquareMatrix_eq_leibniz (N : NetworkTopology V B C)
    [DecidableEq B] [DecidableEq C] [Fintype (UnknownEdge N)]
    (σ₀ : UnknownEdge N ≃ B × C) (G G' : Matrix V V ℂ) :
    let _ : Fintype (B × C) := Fintype.ofEquiv (UnknownEdge N) σ₀
    (decoupledSquareMatrix N σ₀ G G').det =
      ∑ σ : UnknownEdge N ≃ B × C,
        (Equiv.Perm.sign (σ₀.trans σ.symm) : ℂ) *
          ∏ α : UnknownEdge N,
            transferMatrix G' α.1.1 (N.excNode (σ α).1) *
              transferMatrix G (N.measNode (σ α).2) α.1.2 := by
  classical
  let _ : Fintype (B × C) := Fintype.ofEquiv (UnknownEdge N) σ₀
  rw [Matrix.det_apply']
  let ePerm : (UnknownEdge N ≃ B × C) ≃ Equiv.Perm (UnknownEdge N) :=
    { toFun σ := σ.trans σ₀.symm
      invFun τ := τ.trans σ₀
      left_inv σ := by ext e : 1; simp
      right_inv τ := by ext e : 1; simp }
  rw [← Equiv.sum_comp ePerm]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hsign : Equiv.Perm.sign (ePerm σ) = Equiv.Perm.sign (σ₀.trans σ.symm) := by
    have hsymm : (ePerm σ).symm = σ₀.trans σ.symm := by
      ext e : 1; simp [ePerm]
    rw [← hsymm, Equiv.Perm.sign_symm]
  rw [hsign]
  congr 1
  refine Finset.prod_congr rfl fun α _ ↦ ?_
  simp [ePerm, decoupledSquareMatrix_apply]

end SquareDecoupledJacobian

/-! ### 2. Generic rank of transfer submatrices (`Lemma IV.1`, `Eq. (10)`) -/

section GenericTransferRank

variable {V B C : Type*} [Fintype V] [DecidableEq V]

/-- Network matrix `N.networkMatrix (w ∘ Sum.inl) (w ∘ Sum.inr)` parametrized jointly by all
known and unknown edge weights `w : (KnownEdge N ⊕ UnknownEdge N) → ℂ`. -/
@[expose] noncomputable def jointNetworkMatrix (N : NetworkTopology V B C)
    (w : (KnownEdge N ⊕ UnknownEdge N) → ℂ) : Matrix V V ℂ :=
  N.networkMatrix (w ∘ Sum.inl) (w ∘ Sum.inr)

omit [Fintype V] [DecidableEq V] in
lemma jointNetworkMatrix_def (N : NetworkTopology V B C)
    (w : (KnownEdge N ⊕ UnknownEdge N) → ℂ) :
    jointNetworkMatrix N w = N.networkMatrix (w ∘ Sum.inl) (w ∘ Sum.inr) := rfl

omit [Fintype V] [DecidableEq V] in
/-- `jointNetworkMatrix N w` agrees with `N.totalDigraph.arcWeightMatrix (w ∘ totalEdgeEquivSum N)`.
-/
theorem jointNetworkMatrix_eq_arcWeightMatrix (N : NetworkTopology V B C)
    (w : (KnownEdge N ⊕ UnknownEdge N) → ℂ) :
    jointNetworkMatrix N w = N.totalDigraph.arcWeightMatrix (w ∘ totalEdgeEquivSum N) := by
  ext i j
  by_cases hk : N.knownEdges.Adj j i
  · have htot : N.totalDigraph.Adj j i := Or.inl hk
    rw [jointNetworkMatrix_def, networkMatrix_apply_of_knownAdj _ _ hk,
      N.totalDigraph.arcWeightMatrix_apply_of_adj _ htot]
    dsimp only [Function.comp_apply]
    rw [totalEdgeEquivSum_of_known N ⟨(j, i), htot⟩ hk]
  · by_cases hu : N.unknownEdges.Adj j i
    · have htot : N.totalDigraph.Adj j i := Or.inr hu
      rw [jointNetworkMatrix_def, networkMatrix_apply_of_unknownAdj _ _ hu,
        N.totalDigraph.arcWeightMatrix_apply_of_adj _ htot]
      dsimp only [Function.comp_apply]
      rw [totalEdgeEquivSum_of_unknown N ⟨(j, i), htot⟩ hu]
    · have hnt : ¬ N.totalDigraph.Adj j i := fun h ↦
        (N.totalDigraph_adj j i).mp h |>.elim hk hu
      rw [jointNetworkMatrix_def, networkMatrix_apply_of_not_totalAdj _ _ hnt,
        N.totalDigraph.arcWeightMatrix_apply_of_not_adj _ hnt]

/-- Unconditional upper bound in `Lemma 4.1`: for any well-posed `G` supported on `N.totalDigraph`,
`rank (T(G)_{ιI, ιJ}) ≤ β_{J → I}`. -/
theorem transferSubmatrix_rank_le_maxVertexDisjointPaths {α β : Type*} [Fintype α] [Fintype β]
    {N : NetworkTopology V B C} {G : Matrix V V ℂ} (hwp : IsWellPosed G)
    (hsupp : IsSupportedOn N.totalDigraph G) (ιI : α ↪ V) (ιJ : β ↪ V) :
    ((transferMatrix G).submatrix ιI ιJ).rank ≤
      N.totalDigraph.maxVertexDisjointPaths (Finset.univ.image ιJ) (Finset.univ.image ιI) := by
  have hsupp' : N.totalDigraph.IsMatrixSupported G := hsupp
  have hunit : IsUnit (1 - G).det := ((isWellPosed_iff G).1 hwp).isUnit
  rw [transferMatrix_def]
  exact N.totalDigraph.rank_inv_one_sub_submatrix_embedding_le hsupp' hunit ιI ιJ

/-- Polynomial realization of `Lemma 4.1`: there exists a nonzero
multivariate polynomial `P` in `(KnownEdge N ⊕ UnknownEdge N)` such that whenever
`MvPolynomial.eval w P ≠ 0`, `jointNetworkMatrix N w` is well-posed and
`rank (T(G)_{ιI, ιJ}) = β_{J → I}`. -/
theorem exists_poly_ne_zero_transferSubmatrix_rank_eq {α β : Type*} [Fintype α] [Fintype β]
    (N : NetworkTopology V B C) (ιI : α ↪ V) (ιJ : β ↪ V) :
    ∃ P : MvPolynomial (KnownEdge N ⊕ UnknownEdge N) ℂ, P ≠ 0 ∧
      ∀ w : (KnownEdge N ⊕ UnknownEdge N) → ℂ, MvPolynomial.eval w P ≠ 0 →
        IsWellPosed (jointNetworkMatrix N w) ∧
          ((transferMatrix (jointNetworkMatrix N w)).submatrix ιI ιJ).rank =
            N.totalDigraph.maxVertexDisjointPaths
              (Finset.univ.image ιJ) (Finset.univ.image ιI) := by
  obtain ⟨g, hg_ne, hg⟩ :=
    N.totalDigraph.exists_poly_ne_zero_rank_inv_one_sub_embedding_eq (K := ℂ) ιI ιJ
  let e := totalEdgeEquivSum N
  let P : MvPolynomial (KnownEdge N ⊕ UnknownEdge N) ℂ := MvPolynomial.rename e g
  have hP_ne : P ≠ 0 := by
    intro h0
    apply hg_ne
    exact MvPolynomial.rename_injective e e.injective (h0.trans (map_zero _).symm)
  refine ⟨P, hP_ne, fun w hw ↦ ?_⟩
  have hw_eval : MvPolynomial.eval (w ∘ e) g ≠ 0 := by
    rwa [← MvPolynomial.eval_rename]
  obtain ⟨hunit, hrk⟩ := hg (w ∘ e) hw_eval
  rw [← jointNetworkMatrix_eq_arcWeightMatrix] at hunit hrk
  refine ⟨(isWellPosed_iff _).2 hunit.ne_zero, ?_⟩
  rw [transferMatrix_def]
  exact hrk

/-- **Lemma IV.1 (`Eq. (10)`)**:
For almost all joint edge weights `w = (G⁰, G^Δ)`, `G(w)` is well-posed and the generic rank of
the transfer submatrix `T(G(w))_{ιI, ιJ}` equals `β_{J → I}`, the maximum number of
vertex-disjoint paths in `N.totalDigraph` from `J` to `I`. -/
theorem lemma_grank_vdp {α β : Type*} [Fintype α] [Fintype β]
    (N : NetworkTopology V B C) [Fintype (KnownEdge N)] [Fintype (UnknownEdge N)]
    (ιI : α ↪ V) (ιJ : β ↪ V) :
    AlmostAllOn fun w : (KnownEdge N ⊕ UnknownEdge N) → ℂ ↦
      IsWellPosed (jointNetworkMatrix N w) ∧
        ((transferMatrix (jointNetworkMatrix N w)).submatrix ιI ιJ).rank =
          N.totalDigraph.maxVertexDisjointPaths (Finset.univ.image ιJ) (Finset.univ.image ιI) := by
  obtain ⟨P, hP_ne, hP⟩ := exists_poly_ne_zero_transferSubmatrix_rank_eq N ιI ιJ
  exact almostAllOn_of_mvPolynomial_ne_zero P hP_ne hP

omit [Fintype V] [DecidableEq V] in
private lemma maxVertexDisjointPaths_singleton_eq_one_iff (D : Digraph V) (j i : V) :
    D.maxVertexDisjointPaths {j} {i} = 1 ↔ Nonempty (TauCeti.ArrowWalk D.AdjHom j i) := by
  constructor
  · intro h1
    have hle : 1 ≤ D.maxVertexDisjointPaths {j} {i} := h1.ge
    rw [D.le_maxVertexDisjointPaths_iff] at hle
    obtain ⟨a, b, P, ha, hb, _, _⟩ := hle
    have ha0 : a 0 = j := Finset.mem_singleton.mp (ha 0)
    have hb0 : b 0 = i := Finset.mem_singleton.mp (hb 0)
    exact ⟨ha0 ▸ hb0 ▸ P 0⟩
  · rintro ⟨w⟩
    obtain ⟨p, hp, _⟩ := w.exists_isPath_arrows_subset
    have hle : D.maxVertexDisjointPaths {j} {i} ≤ 1 := by
      simpa using D.maxVertexDisjointPaths_le_card_left {j} {i}
    have hge : 1 ≤ D.maxVertexDisjointPaths {j} {i} := by
      rw [D.le_maxVertexDisjointPaths_iff]
      refine ⟨fun _ ↦ j, fun _ ↦ i, fun _ ↦ p, fun _ ↦ Finset.mem_singleton_self j,
        fun _ ↦ Finset.mem_singleton_self i, fun _ ↦ hp,
        fun u v huv ↦ (huv (Subsingleton.elim u v)).elim⟩
    omega

omit [Fintype V] [DecidableEq V] in
private lemma submatrix_unit_rank_eq_one_iff (M : Matrix V V ℂ) (i j : V) :
    (M.submatrix (fun _ : Unit ↦ i) (fun _ : Unit ↦ j)).rank = 1 ↔ M i j ≠ 0 := by
  let e : Unit ≃ Fin 1 := (Equiv.equivPUnit (Fin 1)).symm
  have heq : M.submatrix (fun _ : Unit ↦ i) (fun _ : Unit ↦ j) =
      (Matrix.of fun _ _ : Fin 1 ↦ M i j).submatrix e e := by
    ext _ _; rfl
  rw [heq, Matrix.rank_submatrix]
  have h1 : (Matrix.of fun _ _ : Fin 1 ↦ M i j) = M i j • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    ext a b; fin_cases a; fin_cases b; simp
  rw [h1]
  by_cases hij : M i j = 0
  · simp [hij]
  · simp only [hij, ne_eq, not_false_eq_true, iff_true]
    rw [Matrix.rank_smul_of_mem_nonZeroDivisors _ ((IsUnit.mk0 _ hij).mem_nonZeroDivisors),
      Matrix.rank_one, Fintype.card_fin]

/-- Singleton specialization of `Lemma 4.1` (necessity direction): if there is no directed walk
from `j` to `i` in `N.totalDigraph`, then `T(G)_{i, j} = 0` for every well-posed `G` supported
on `N.totalDigraph`. -/
theorem transferMatrix_entry_eq_zero_of_not_reachable {N : NetworkTopology V B C}
    {G : Matrix V V ℂ} (hwp : IsWellPosed G) (hsupp : IsSupportedOn N.totalDigraph G)
    {j i : V} (hn : ¬ Nonempty (TauCeti.ArrowWalk N.totalDigraph.AdjHom j i)) :
    transferMatrix G i j = 0 := by
  by_contra hne
  have hrk1 : ((transferMatrix G).submatrix (fun _ : Unit ↦ i) (fun _ : Unit ↦ j)).rank = 1 :=
    (submatrix_unit_rank_eq_one_iff (transferMatrix G) i j).2 hne
  have hle := transferSubmatrix_rank_le_maxVertexDisjointPaths hwp hsupp
    ⟨fun _ : Unit ↦ i, fun _ _ _ ↦ rfl⟩ ⟨fun _ : Unit ↦ j, fun _ _ _ ↦ rfl⟩
  simp only [Finset.univ_unique, Finset.image_singleton] at hle
  change ((transferMatrix G).submatrix (fun _ : Unit ↦ i) (fun _ : Unit ↦ j)).rank ≤
    N.totalDigraph.maxVertexDisjointPaths {j} {i} at hle
  rw [hrk1] at hle
  have hmax_le : N.totalDigraph.maxVertexDisjointPaths {j} {i} ≤ 1 := by
    simpa using N.totalDigraph.maxVertexDisjointPaths_le_card_left {j} {i}
  have hmax1 : N.totalDigraph.maxVertexDisjointPaths {j} {i} = 1 := by omega
  exact hn ((maxVertexDisjointPaths_singleton_eq_one_iff N.totalDigraph j i).1 hmax1)

/-- Singleton specialization of `Lemma 4.1` (achievability direction): if there is a directed walk
from `j` to `i` in `N.totalDigraph`, then there exists a nonzero polynomial `P` in
`(KnownEdge N ⊕ UnknownEdge N)` whose nonvanishing implies `IsWellPosed (jointNetworkMatrix N w)`
and `transferMatrix (jointNetworkMatrix N w) i j ≠ 0`. -/
theorem exists_poly_ne_zero_transferMatrix_entry_ne_zero_of_reachable
    (N : NetworkTopology V B C) {j i : V}
    (hr : Nonempty (TauCeti.ArrowWalk N.totalDigraph.AdjHom j i)) :
    ∃ P : MvPolynomial (KnownEdge N ⊕ UnknownEdge N) ℂ, P ≠ 0 ∧
      ∀ w : (KnownEdge N ⊕ UnknownEdge N) → ℂ, MvPolynomial.eval w P ≠ 0 →
        IsWellPosed (jointNetworkMatrix N w) ∧ transferMatrix (jointNetworkMatrix N w) i j ≠ 0 := by
  obtain ⟨P, hP_ne, hP⟩ := exists_poly_ne_zero_transferSubmatrix_rank_eq N
    ⟨fun _ : Unit ↦ i, fun _ _ _ ↦ rfl⟩ ⟨fun _ : Unit ↦ j, fun _ _ _ ↦ rfl⟩
  refine ⟨P, hP_ne, fun w hw ↦ ?_⟩
  obtain ⟨hwp, hrk⟩ := hP w hw
  simp only [Finset.univ_unique, Finset.image_singleton] at hrk
  change ((transferMatrix (jointNetworkMatrix N w)).submatrix (fun _ : Unit ↦ i)
    (fun _ : Unit ↦ j)).rank = N.totalDigraph.maxVertexDisjointPaths {j} {i} at hrk
  rw [(maxVertexDisjointPaths_singleton_eq_one_iff N.totalDigraph j i).2 hr] at hrk
  exact ⟨hwp, (submatrix_unit_rank_eq_one_iff _ i j).1 hrk⟩

end GenericTransferRank

/-! ### 3. Algebraic helper: from a joint nonzero polynomial to generic `g0` -/

section JointPolyToGenericKnown

variable {V B C : Type*}

private noncomputable def liftPolyLeft (N : NetworkTopology V B C)
    (P : MvPolynomial (KnownEdge N ⊕ UnknownEdge N) ℂ) :
    MvPolynomial (KnownEdge N ⊕ UnknownEdge N ⊕ UnknownEdge N) ℂ :=
  MvPolynomial.rename (Sum.map id Sum.inl) P

private lemma liftPolyLeft_ne_zero (N : NetworkTopology V B C)
    {P : MvPolynomial (KnownEdge N ⊕ UnknownEdge N) ℂ} (hP : P ≠ 0) :
    liftPolyLeft N P ≠ 0 := by
  intro h0
  apply hP
  have hinj : Function.Injective (Sum.map id Sum.inl :
      KnownEdge N ⊕ UnknownEdge N → KnownEdge N ⊕ UnknownEdge N ⊕ UnknownEdge N) :=
    Function.Injective.sumMap Function.injective_id Sum.inl_injective
  exact MvPolynomial.rename_injective _ hinj (h0.trans (map_zero _).symm)

private lemma eval_liftPolyLeft (N : NetworkTopology V B C)
    (P : MvPolynomial (KnownEdge N ⊕ UnknownEdge N) ℂ)
    (g0 : KnownEdge N → ℂ) (p : (UnknownEdge N ⊕ UnknownEdge N) → ℂ) :
    MvPolynomial.eval (Sum.elim g0 p) (liftPolyLeft N P) =
      MvPolynomial.eval (Sum.elim g0 (p ∘ Sum.inl)) P := by
  rw [liftPolyLeft, MvPolynomial.eval_rename]
  exact congrArg (fun f ↦ MvPolynomial.eval f P) (funext fun s ↦ by rcases s with k | u <;> rfl)

private noncomputable def liftPolyRight (N : NetworkTopology V B C)
    (P : MvPolynomial (KnownEdge N ⊕ UnknownEdge N) ℂ) :
    MvPolynomial (KnownEdge N ⊕ UnknownEdge N ⊕ UnknownEdge N) ℂ :=
  MvPolynomial.rename (Sum.map id Sum.inr) P

private lemma liftPolyRight_ne_zero (N : NetworkTopology V B C)
    {P : MvPolynomial (KnownEdge N ⊕ UnknownEdge N) ℂ} (hP : P ≠ 0) :
    liftPolyRight N P ≠ 0 := by
  intro h0
  apply hP
  have hinj : Function.Injective (Sum.map id Sum.inr :
      KnownEdge N ⊕ UnknownEdge N → KnownEdge N ⊕ UnknownEdge N ⊕ UnknownEdge N) :=
    Function.Injective.sumMap Function.injective_id Sum.inr_injective
  exact MvPolynomial.rename_injective _ hinj (h0.trans (map_zero _).symm)

private lemma eval_liftPolyRight (N : NetworkTopology V B C)
    (P : MvPolynomial (KnownEdge N ⊕ UnknownEdge N) ℂ)
    (g0 : KnownEdge N → ℂ) (p : (UnknownEdge N ⊕ UnknownEdge N) → ℂ) :
    MvPolynomial.eval (Sum.elim g0 p) (liftPolyRight N P) =
      MvPolynomial.eval (Sum.elim g0 (p ∘ Sum.inr)) P := by
  rw [liftPolyRight, MvPolynomial.eval_rename]
  exact congrArg (fun f ↦ MvPolynomial.eval f P) (funext fun s ↦ by rcases s with k | u <;> rfl)

private noncomputable def swapSumAlgEquiv (N : NetworkTopology V B C) :
    MvPolynomial (KnownEdge N ⊕ UnknownEdge N ⊕ UnknownEdge N) ℂ ≃ₐ[ℂ]
      MvPolynomial (UnknownEdge N ⊕ UnknownEdge N) (MvPolynomial (KnownEdge N) ℂ) :=
  (MvPolynomial.renameEquiv ℂ (Equiv.sumComm _ _)).trans (MvPolynomial.sumAlgEquiv ℂ _ _)

private lemma exists_known_poly_of_joint_poly_ne_zero
    {N : NetworkTopology V B C}
    (Q : MvPolynomial (KnownEdge N ⊕ UnknownEdge N ⊕ UnknownEdge N) ℂ) (hQ : Q ≠ 0) :
    ∃ P : MvPolynomial (KnownEdge N) ℂ, P ≠ 0 ∧
      ∀ g0 : KnownEdge N → ℂ, MvPolynomial.eval g0 P ≠ 0 →
        ∃ Qg0 : MvPolynomial (UnknownEdge N ⊕ UnknownEdge N) ℂ, Qg0 ≠ 0 ∧
          ∀ p : (UnknownEdge N ⊕ UnknownEdge N) → ℂ, MvPolynomial.eval p Qg0 ≠ 0 →
            MvPolynomial.eval (Sum.elim g0 p) Q ≠ 0 := by
  let _ : DecidableEq (KnownEdge N) := Classical.decEq _
  let _ : DecidableEq (UnknownEdge N) := Classical.decEq _
  have hφQ : swapSumAlgEquiv N Q ≠ 0 :=
    fun h0 ↦ hQ ((swapSumAlgEquiv N).injective (h0.trans (map_zero _).symm))
  obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hφQ
  have hc_ne : (swapSumAlgEquiv N Q).coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
  refine ⟨(swapSumAlgEquiv N Q).coeff m, hc_ne, fun g0 hg0 ↦ ?_⟩
  have hQg0_ne : (swapSumAlgEquiv N Q).map (MvPolynomial.eval g0) ≠ 0 := by
    intro h0
    apply hg0
    have hcoeff := congrArg (fun f ↦ f.coeff m) h0
    rw [MvPolynomial.coeff_map] at hcoeff
    exact hcoeff
  refine ⟨(swapSumAlgEquiv N Q).map (MvPolynomial.eval g0), hQg0_ne, fun p hp ↦ ?_⟩
  have heval_eq :
      MvPolynomial.eval p ((swapSumAlgEquiv N Q).map (MvPolynomial.eval g0)) =
        MvPolynomial.eval (Sum.elim g0 p) Q := by
    rw [MvPolynomial.eval_map]
    change MvPolynomial.eval₂ (MvPolynomial.eval₂Hom (RingHom.id ℂ) g0) p
      (MvPolynomial.sumAlgEquiv ℂ _ _ (MvPolynomial.renameEquiv ℂ (Equiv.sumComm _ _) Q)) =
      MvPolynomial.eval₂ (RingHom.id ℂ) (Sum.elim g0 p) Q
    rw [MvPolynomial.eval₂_sumAlgEquiv, MvPolynomial.renameEquiv_apply, MvPolynomial.eval₂_rename]
    exact congrArg (fun f ↦ MvPolynomial.eval₂ (RingHom.id ℂ) f Q)
      (funext fun s ↦ by rcases s with k | u <;> rfl)
  rwa [← heval_eq]

private lemma poly_known_genericallyDecoupledIdentifiable_of_poly_ne_zero
    {N : NetworkTopology V B C} [Fintype V] [DecidableEq V] [Finite B] [Finite C]
    [Fintype (UnknownEdge N)]
    (σ₀ : UnknownEdge N ≃ B × C)
    (Q : MvPolynomial (KnownEdge N ⊕ UnknownEdge N ⊕ UnknownEdge N) ℂ) (hQ : Q ≠ 0)
    (himp : ∀ g0 p, MvPolynomial.eval (Sum.elim g0 p) Q ≠ 0 →
      IsWellPosed (N.networkMatrix g0 (p ∘ Sum.inl)) ∧
      IsWellPosed (N.networkMatrix g0 (p ∘ Sum.inr)) ∧
      (decoupledSquareMatrix N σ₀ (N.networkMatrix g0 (p ∘ Sum.inl))
        (N.networkMatrix g0 (p ∘ Sum.inr))).det ≠ 0) :
    ∃ P : MvPolynomial (KnownEdge N) ℂ, P ≠ 0 ∧
      ∀ g0 : KnownEdge N → ℂ, MvPolynomial.eval g0 P ≠ 0 →
        IsGenericallyDecoupledIdentifiable N g0 ∧
          ∃ Qg0 : MvPolynomial (UnknownEdge N ⊕ UnknownEdge N) ℂ, Qg0 ≠ 0 ∧
            ∀ p : (UnknownEdge N ⊕ UnknownEdge N) → ℂ, MvPolynomial.eval p Qg0 ≠ 0 →
              IsWellPosed (N.networkMatrix g0 (p ∘ Sum.inl)) ∧
              IsWellPosed (N.networkMatrix g0 (p ∘ Sum.inr)) ∧
              IsDecoupledIdentifiableAt N (N.networkMatrix g0 (p ∘ Sum.inl))
                (N.networkMatrix g0 (p ∘ Sum.inr)) := by
  have := Fintype.ofFinite B
  have := Fintype.ofFinite C
  obtain ⟨P, hP_ne, hP⟩ := exists_known_poly_of_joint_poly_ne_zero Q hQ
  refine ⟨P, hP_ne, fun g0 hg0 ↦ ?_⟩
  obtain ⟨Qg0, hQg0_ne, hQg0⟩ := hP g0 hg0
  have hdet_poly : ∃ Qg0' : MvPolynomial (UnknownEdge N ⊕ UnknownEdge N) ℂ, Qg0' ≠ 0 ∧
      ∀ p : (UnknownEdge N ⊕ UnknownEdge N) → ℂ, MvPolynomial.eval p Qg0' ≠ 0 →
        IsWellPosed (N.networkMatrix g0 (p ∘ Sum.inl)) ∧
        IsWellPosed (N.networkMatrix g0 (p ∘ Sum.inr)) ∧
        (decoupledSquareMatrix N σ₀ (N.networkMatrix g0 (p ∘ Sum.inl))
          (N.networkMatrix g0 (p ∘ Sum.inr))).det ≠ 0 :=
    ⟨Qg0, hQg0_ne, fun p hp ↦ himp g0 p (hQg0 p hp)⟩
  refine ⟨(isGenericallyDecoupledIdentifiable_iff_exists_poly_ne_zero_det_ne_zero N σ₀ g0).2
    hdet_poly, Qg0, hQg0_ne, fun p hp ↦ ?_⟩
  obtain ⟨hwp1, hwp2, hdet⟩ := himp g0 p (hQg0 p hp)
  have hrk := (decoupledIdentifiabilityMatrix_rank_eq_card_iff_det_ne_zero N σ₀ _ _).2 hdet
  exact ⟨hwp1, hwp2, (isDecoupledIdentifiableAt_iff_rank_eq_card N _ _).2
    ⟨hwp1, hwp2, networkMatrix_isSupportedOn N g0 _, networkMatrix_isSupportedOn N g0 _, hrk⟩⟩

end JointPolyToGenericKnown

/-! ### 4. Proposition 4.1: Weak path condition -/

section Proposition41

variable {V B C : Type*} [Fintype V] [DecidableEq V]

/-- A bijective assignation `σ : UnknownEdge N ≃ B × C` is *connected* (`4-conditions.tex:108`)
if for every unknown edge `α = (j, i)` there is a directed walk in `N.totalDigraph` from
`N.excNode (σ α).1` to `j` and a directed walk from `i` to `N.measNode (σ α).2` (concatenating
with edge `α` to form a walk from `N.excNode (σ α).1` to `N.measNode (σ α).2` through `α`). -/
@[expose] def IsConnectedBijectiveAssignation (N : NetworkTopology V B C)
    (σ : UnknownEdge N ≃ B × C) : Prop :=
  ∀ α : UnknownEdge N,
    Nonempty (TauCeti.ArrowWalk N.totalDigraph.AdjHom (N.excNode (σ α).1) α.1.1) ∧
      Nonempty (TauCeti.ArrowWalk N.totalDigraph.AdjHom α.1.2 (N.measNode (σ α).2))

omit [Fintype V] [DecidableEq V] in
lemma isConnectedBijectiveAssignation_def (N : NetworkTopology V B C)
    (σ : UnknownEdge N ≃ B × C) :
    IsConnectedBijectiveAssignation N σ ↔
      ∀ α : UnknownEdge N,
        Nonempty (TauCeti.ArrowWalk N.totalDigraph.AdjHom (N.excNode (σ α).1) α.1.1) ∧
          Nonempty (TauCeti.ArrowWalk N.totalDigraph.AdjHom α.1.2 (N.measNode (σ α).2)) := by rfl

/-- **Proposition 4.1 (Necessity)**:
If `N` is generically decoupled-identifiable at `g0` (with `|E^Δ| = n_B n_C`), then there exists
at least one connected bijective assignation `σ : UnknownEdge N ≃ B × C`. -/
theorem weak_condition_necessary {N : NetworkTopology V B C} [Fintype B] [Fintype C]
    [Fintype (UnknownEdge N)] (hcard : Fintype.card (UnknownEdge N) = Fintype.card (B × C))
    {g0 : KnownEdge N → ℂ} (hdec : IsGenericallyDecoupledIdentifiable N g0) :
    ∃ σ : UnknownEdge N ≃ B × C, IsConnectedBijectiveAssignation N σ := by
  classical
  let σ₀ : UnknownEdge N ≃ B × C := Fintype.equivOfCardEq hcard
  rw [isGenericallyDecoupledIdentifiable_iff_almostAllOn_det_ne_zero N σ₀] at hdec
  obtain ⟨p, hwp1, hwp2, hdet⟩ := hdec.exists
  rw [det_decoupledSquareMatrix_eq_leibniz] at hdet
  obtain ⟨σ, _, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hdet
  refine ⟨σ, fun α ↦ ?_⟩
  have hprod_ne : (∏ β : UnknownEdge N,
      transferMatrix (N.networkMatrix g0 (p ∘ Sum.inr)) β.1.1 (N.excNode (σ β).1) *
        transferMatrix (N.networkMatrix g0 (p ∘ Sum.inl)) (N.measNode (σ β).2) β.1.2) ≠ 0 :=
    right_ne_zero_of_mul hterm
  have hfac := Finset.prod_ne_zero_iff.mp hprod_ne α (Finset.mem_univ α)
  refine ⟨?_, ?_⟩
  · by_contra hn
    exact left_ne_zero_of_mul hfac
      (transferMatrix_entry_eq_zero_of_not_reachable hwp2 (networkMatrix_isSupportedOn N g0 _) hn)
  · by_contra hn
    exact right_ne_zero_of_mul hfac
      (transferMatrix_entry_eq_zero_of_not_reachable hwp1 (networkMatrix_isSupportedOn N g0 _) hn)

/-- Polynomial (Zariski-open) refinement of **Proposition 4.1 (Sufficiency)**:
if there is a *unique* connected bijective assignation `σ : UnknownEdge N ≃ B × C`, then there
exists a nonzero polynomial `P` in the known weights `g0` outside whose zero locus `N` is
generically decoupled-identifiable (witnessed by an explicit nonzero polynomial `Q` in
`(x, x')`). -/
theorem weak_condition_sufficient_poly {N : NetworkTopology V B C}
    (huniq : ∃! σ : UnknownEdge N ≃ B × C, IsConnectedBijectiveAssignation N σ) :
    ∃ P : MvPolynomial (KnownEdge N) ℂ, P ≠ 0 ∧
      ∀ g0 : KnownEdge N → ℂ, MvPolynomial.eval g0 P ≠ 0 →
        IsGenericallyDecoupledIdentifiable N g0 ∧
          ∃ Q : MvPolynomial (UnknownEdge N ⊕ UnknownEdge N) ℂ, Q ≠ 0 ∧
            ∀ p : (UnknownEdge N ⊕ UnknownEdge N) → ℂ, MvPolynomial.eval p Q ≠ 0 →
              IsWellPosed (N.networkMatrix g0 (p ∘ Sum.inl)) ∧
              IsWellPosed (N.networkMatrix g0 (p ∘ Sum.inr)) ∧
              IsDecoupledIdentifiableAt N (N.networkMatrix g0 (p ∘ Sum.inl))
                (N.networkMatrix g0 (p ∘ Sum.inr)) := by
  classical
  let _ : Fintype B := Fintype.ofInjective N.excNode N.excNode.injective
  let _ : Fintype C := Fintype.ofInjective N.measNode N.measNode.injective
  let _ : Fintype (UnknownEdge N) := Fintype.ofInjective Subtype.val Subtype.val_injective
  obtain ⟨σ₀, hσ₀, hσ₀_uniq⟩ := huniq
  let _ : Fintype (B × C) := Fintype.ofEquiv (UnknownEdge N) σ₀
  have hpoly_each : ∀ α : UnknownEdge N,
      ∃ Qα : MvPolynomial (KnownEdge N ⊕ UnknownEdge N ⊕ UnknownEdge N) ℂ, Qα ≠ 0 ∧
        ∀ g0 p, MvPolynomial.eval (Sum.elim g0 p) Qα ≠ 0 →
          IsWellPosed (N.networkMatrix g0 (p ∘ Sum.inl)) ∧
          IsWellPosed (N.networkMatrix g0 (p ∘ Sum.inr)) ∧
          transferMatrix (N.networkMatrix g0 (p ∘ Sum.inr)) α.1.1 (N.excNode (σ₀ α).1) ≠ 0 ∧
          transferMatrix (N.networkMatrix g0 (p ∘ Sum.inl)) (N.measNode (σ₀ α).2) α.1.2 ≠ 0 := by
    intro α
    obtain ⟨P1, hP1_ne, hP1⟩ :=
      exists_poly_ne_zero_transferMatrix_entry_ne_zero_of_reachable N (hσ₀ α).1
    obtain ⟨P2, hP2_ne, hP2⟩ :=
      exists_poly_ne_zero_transferMatrix_entry_ne_zero_of_reachable N (hσ₀ α).2
    refine ⟨liftPolyRight N P1 * liftPolyLeft N P2,
      mul_ne_zero (liftPolyRight_ne_zero N hP1_ne) (liftPolyLeft_ne_zero N hP2_ne),
      fun g0 p hne ↦ ?_⟩
    rw [map_mul, eval_liftPolyRight, eval_liftPolyLeft] at hne
    obtain ⟨hwp2, ht1⟩ := hP1 (Sum.elim g0 (p ∘ Sum.inr)) (left_ne_zero_of_mul hne)
    obtain ⟨hwp1, ht2⟩ := hP2 (Sum.elim g0 (p ∘ Sum.inl)) (right_ne_zero_of_mul hne)
    exact ⟨hwp1, hwp2, ht1, ht2⟩
  choose Qα hQα_ne hQα using hpoly_each
  obtain ⟨Pwp, hPwp_ne, hPwp⟩ := exists_poly_ne_zero_transferSubmatrix_rank_eq N
    (ιI := ⟨Empty.elim, fun a ↦ a.elim⟩) (ιJ := ⟨Empty.elim, fun a ↦ a.elim⟩)
  let Qwp : MvPolynomial (KnownEdge N ⊕ UnknownEdge N ⊕ UnknownEdge N) ℂ :=
    liftPolyLeft N Pwp * liftPolyRight N Pwp
  have hQwp_ne : Qwp ≠ 0 :=
    mul_ne_zero (liftPolyLeft_ne_zero N hPwp_ne) (liftPolyRight_ne_zero N hPwp_ne)
  let Q : MvPolynomial (KnownEdge N ⊕ UnknownEdge N ⊕ UnknownEdge N) ℂ :=
    Qwp * ∏ α : UnknownEdge N, Qα α
  have hQ_ne : Q ≠ 0 :=
    mul_ne_zero hQwp_ne (Finset.prod_ne_zero_iff.mpr fun α _ ↦ hQα_ne α)
  refine poly_known_genericallyDecoupledIdentifiable_of_poly_ne_zero σ₀ Q hQ_ne
    fun g0 p hQp ↦ ?_
  rw [map_mul, map_prod] at hQp
  have hwp_eval := left_ne_zero_of_mul hQp
  have hα_eval := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hQp)
  rw [map_mul, eval_liftPolyLeft, eval_liftPolyRight] at hwp_eval
  have hwp1 : IsWellPosed (N.networkMatrix g0 (p ∘ Sum.inl)) :=
    (hPwp (Sum.elim g0 (p ∘ Sum.inl)) (left_ne_zero_of_mul hwp_eval)).1
  have hwp2 : IsWellPosed (N.networkMatrix g0 (p ∘ Sum.inr)) :=
    (hPwp (Sum.elim g0 (p ∘ Sum.inr)) (right_ne_zero_of_mul hwp_eval)).1
  refine ⟨hwp1, hwp2, ?_⟩
  rw [det_decoupledSquareMatrix_eq_leibniz]
  have hsum_single :
      (∑ σ : UnknownEdge N ≃ B × C,
        (Equiv.Perm.sign (σ₀.trans σ.symm) : ℂ) *
          ∏ α : UnknownEdge N,
            transferMatrix (N.networkMatrix g0 (p ∘ Sum.inr)) α.1.1 (N.excNode (σ α).1) *
              transferMatrix (N.networkMatrix g0 (p ∘ Sum.inl)) (N.measNode (σ α).2) α.1.2) =
        (Equiv.Perm.sign (σ₀.trans σ₀.symm) : ℂ) *
          ∏ α : UnknownEdge N,
            transferMatrix (N.networkMatrix g0 (p ∘ Sum.inr)) α.1.1 (N.excNode (σ₀ α).1) *
              transferMatrix (N.networkMatrix g0 (p ∘ Sum.inl)) (N.measNode (σ₀ α).2) α.1.2 := by
    refine Finset.sum_eq_single σ₀ (fun σ _ hne ↦ ?_) (fun h ↦ (h (Finset.mem_univ σ₀)).elim)
    have hnot_conn : ¬ IsConnectedBijectiveAssignation N σ := fun hc ↦ hne (hσ₀_uniq σ hc)
    dsimp only [IsConnectedBijectiveAssignation] at hnot_conn
    rw [not_forall] at hnot_conn
    obtain ⟨α, hα⟩ := hnot_conn
    have hzero_fac :
        transferMatrix (N.networkMatrix g0 (p ∘ Sum.inr)) α.1.1 (N.excNode (σ α).1) *
          transferMatrix (N.networkMatrix g0 (p ∘ Sum.inl)) (N.measNode (σ α).2) α.1.2 = 0 := by
      by_cases h1 : Nonempty (TauCeti.ArrowWalk N.totalDigraph.AdjHom (N.excNode (σ α).1) α.1.1)
      · rw [transferMatrix_entry_eq_zero_of_not_reachable hwp1
          (networkMatrix_isSupportedOn N g0 _) (fun h2 ↦ hα ⟨h1, h2⟩), mul_zero]
      · rw [transferMatrix_entry_eq_zero_of_not_reachable hwp2
          (networkMatrix_isSupportedOn N g0 _) h1, zero_mul]
    have hprod0 : (∏ β : UnknownEdge N,
        transferMatrix (N.networkMatrix g0 (p ∘ Sum.inr)) β.1.1 (N.excNode (σ β).1) *
          transferMatrix (N.networkMatrix g0 (p ∘ Sum.inl)) (N.measNode (σ β).2) β.1.2) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ α) hzero_fac
    rw [hprod0, mul_zero]
  rw [hsum_single, Equiv.self_trans_symm, Equiv.Perm.sign_refl, Units.val_one, Int.cast_one,
    one_mul]
  exact Finset.prod_ne_zero_iff.mpr fun α _ ↦ by
    obtain ⟨_, _, ht1, ht2⟩ := hQα α g0 p (hα_eval α (Finset.mem_univ α))
    exact mul_ne_zero ht1 ht2

/-- **Proposition 4.1 (Sufficiency)**:
If there is a *unique* connected bijective assignation `σ : UnknownEdge N ≃ B × C`, then for
almost all known edge weights `g0`, `N` is generically decoupled-identifiable. -/
theorem weak_condition_sufficient_generic_known {N : NetworkTopology V B C}
    [Fintype (KnownEdge N)]
    (huniq : ∃! σ : UnknownEdge N ≃ B × C, IsConnectedBijectiveAssignation N σ) :
    AlmostAllOn fun g0 : KnownEdge N → ℂ ↦ IsGenericallyDecoupledIdentifiable N g0 := by
  obtain ⟨P, hP_ne, hP⟩ := weak_condition_sufficient_poly huniq
  exact almostAllOn_of_mvPolynomial_ne_zero P hP_ne fun g0 hg0 ↦ (hP g0 hg0).1

end Proposition41

/-! ### 5. Lemma 4.2: Excitation and measurement assignations -/

section Lemma42

variable {V B C : Type*} [Fintype V] [DecidableEq V] [DecidableEq B] [DecidableEq C]

/-- Validity of an excitation assignation `σB : UnknownEdge N → B` (`Lemma 4.2`):
`(a)` `n_C` unknown edges assigned to each `b : B`;
`(b)` `σB` is connected (`N.excNode (σB α)` reaches `α.1.1` in `N.totalDigraph` for every `α`);
`(c)` for each `b : B`, the end nodes of `σB⁻¹(b)` are distinct and admit `n_C` vertex-disjoint
paths in `N.totalDigraph` to the measured nodes `C`. -/
@[expose] def IsValidExcitationAssignation (N : NetworkTopology V B C) [Fintype C]
    [Fintype (UnknownEdge N)] (σB : UnknownEdge N → B) : Prop :=
  IsBalancedFirst (C := C) σB ∧
    (∀ α : UnknownEdge N,
      Nonempty (TauCeti.ArrowWalk N.totalDigraph.AdjHom (N.excNode (σB α)) α.1.1)) ∧
    ∀ b : B, Function.Injective (fun x : FiberFirst σB b ↦ x.1.1.2) ∧
      N.totalDigraph.maxVertexDisjointPaths
        (Finset.univ.image fun x : FiberFirst σB b ↦ x.1.1.2)
        (Finset.univ.image N.measNode) = Fintype.card C

/-- Validity of a measurement assignation `σC : UnknownEdge N → C` (dual `Lemma 4.2`):
`(a)` `n_B` unknown edges assigned to each `c : C`;
`(b)` `σC` is connected (`α.1.2` reaches `N.measNode (σC α)` in `N.totalDigraph` for every `α`);
`(c)` for each `c : C`, the start nodes of `σC⁻¹(c)` are distinct and admit `n_B` vertex-disjoint
paths in `N.totalDigraph` from the excited nodes `B`. -/
@[expose] def IsValidMeasurementAssignation (N : NetworkTopology V B C) [Fintype B]
    [Fintype (UnknownEdge N)] (σC : UnknownEdge N → C) : Prop :=
  IsBalancedSecond (B := B) σC ∧
    (∀ α : UnknownEdge N,
      Nonempty (TauCeti.ArrowWalk N.totalDigraph.AdjHom α.1.2 (N.measNode (σC α)))) ∧
    ∀ c : C, Function.Injective (fun x : FiberSecond σC c ↦ x.1.1.1) ∧
      N.totalDigraph.maxVertexDisjointPaths
        (Finset.univ.image N.excNode)
        (Finset.univ.image fun x : FiberSecond σC c ↦ x.1.1.1) = Fintype.card B

private noncomputable def fiberMeasTransferSubmatrix (N : NetworkTopology V B C)
    [Fintype C] [Fintype (UnknownEdge N)] (G : Matrix V V ℂ)
    {σB : UnknownEdge N → B} (hB : IsBalancedFirst (C := C) σB) (b : B) :
    Matrix C C ℂ :=
  (Matrix.of fun c (x : FiberFirst σB b) ↦
    transferMatrix G (N.measNode c) x.1.1.2).submatrix id
      (fiberMeasEquiv (σB := σB) (refEquivOfBalancedFirst hB)
        (refEquivOfBalancedFirst_fst hB) b).symm

private noncomputable def fiberExcTransferSubmatrix (N : NetworkTopology V B C)
    [Fintype B] [Fintype (UnknownEdge N)] (G' : Matrix V V ℂ)
    {σC : UnknownEdge N → C} (hC : IsBalancedSecond (B := B) σC) (c : C) :
    Matrix B B ℂ :=
  (Matrix.of fun (x : FiberSecond σC c) b ↦
    transferMatrix G' x.1.1.1 (N.excNode b)).submatrix
      (fiberExcEquiv (σC := σC) (refEquivOfBalancedSecond hC)
        (refEquivOfBalancedSecond_snd hC) c).symm id

private lemma det_decoupledSquareMatrix_eq_sum_excitation (N : NetworkTopology V B C)
    [Fintype B] [Fintype C] [Fintype (UnknownEdge N)]
    (σ₀ : UnknownEdge N ≃ B × C) (G G' : Matrix V V ℂ) :
    (decoupledSquareMatrix N σ₀ G G').det =
      ∑ s : {σB : UnknownEdge N → B // IsBalancedFirst (C := C) σB},
        (Equiv.Perm.sign (σ₀.trans (refEquivOfBalancedFirst s.2).symm) : ℂ) *
          (∏ α : UnknownEdge N, transferMatrix G' α.1.1 (N.excNode (s.1 α))) *
          ∏ b : B, (fiberMeasTransferSubmatrix N G s.2 b).det := by
  classical
  let A' : Matrix (UnknownEdge N) B ℂ :=
    Matrix.of fun α b ↦ transferMatrix G' α.1.1 (N.excNode b)
  let A : Matrix C (UnknownEdge N) ℂ :=
    Matrix.of fun c α ↦ transferMatrix G (N.measNode c) α.1.2
  have hmat : decoupledSquareMatrix N σ₀ G G' =
      Matrix.of fun e α : UnknownEdge N ↦ A' α (σ₀ e).1 * A (σ₀ e).2 α := by
    ext e α; simp [A', A, decoupledSquareMatrix_apply]
  rw [hmat, det_entryMul_eq_sum_balancedFirst σ₀ A' A]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  congr 1

private lemma det_decoupledSquareMatrix_eq_sum_measurement (N : NetworkTopology V B C)
    [Fintype B] [Fintype C] [Fintype (UnknownEdge N)]
    (σ₀ : UnknownEdge N ≃ B × C) (G G' : Matrix V V ℂ) :
    (decoupledSquareMatrix N σ₀ G G').det =
      ∑ s : {σC : UnknownEdge N → C // IsBalancedSecond (B := B) σC},
        (Equiv.Perm.sign (σ₀.trans (refEquivOfBalancedSecond s.2).symm) : ℂ) *
          (∏ α : UnknownEdge N, transferMatrix G (N.measNode (s.1 α)) α.1.2) *
          ∏ c : C, (fiberExcTransferSubmatrix N G' s.2 c).det := by
  classical
  let A' : Matrix (UnknownEdge N) B ℂ :=
    Matrix.of fun α b ↦ transferMatrix G' α.1.1 (N.excNode b)
  let A : Matrix C (UnknownEdge N) ℂ :=
    Matrix.of fun c α ↦ transferMatrix G (N.measNode c) α.1.2
  have hmat : decoupledSquareMatrix N σ₀ G G' =
      Matrix.of fun e α : UnknownEdge N ↦ A' α (σ₀ e).1 * A (σ₀ e).2 α := by
    ext e α; simp [A', A, decoupledSquareMatrix_apply]
  rw [hmat, det_entryMul_eq_sum_balancedSecond σ₀ A' A]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  congr 1

private lemma det_fiberMeasTransferSubmatrix_eq_zero_of_not_valid
    {N : NetworkTopology V B C} [Fintype C] [Fintype (UnknownEdge N)]
    {G : Matrix V V ℂ} (hwp : IsWellPosed G) (hsupp : IsSupportedOn N.totalDigraph G)
    {σB : UnknownEdge N → B} (hB : IsBalancedFirst (C := C) σB) (b : B)
    (hnot : ¬ (Function.Injective (fun x : FiberFirst σB b ↦ x.1.1.2) ∧
        N.totalDigraph.maxVertexDisjointPaths
          (Finset.univ.image fun x : FiberFirst σB b ↦ x.1.1.2)
          (Finset.univ.image N.measNode) = Fintype.card C)) :
    (fiberMeasTransferSubmatrix N G hB b).det = 0 := by
  classical
  let _ : Fintype B := Fintype.ofInjective N.excNode N.excNode.injective
  by_cases hinj : Function.Injective (fun x : FiberFirst σB b ↦ x.1.1.2)
  · have hmax_ne : N.totalDigraph.maxVertexDisjointPaths
        (Finset.univ.image fun x : FiberFirst σB b ↦ x.1.1.2)
        (Finset.univ.image N.measNode) ≠ Fintype.card C := fun hm ↦ hnot ⟨hinj, hm⟩
    let σ_ref : UnknownEdge N ≃ B × C := refEquivOfBalancedFirst hB
    let ρ : FiberFirst σB b ≃ C :=
      fiberMeasEquiv (σB := σB) σ_ref (refEquivOfBalancedFirst_fst hB) b
    let ιJ : C ↪ V := ⟨fun c ↦ (ρ.symm c).1.1.2, fun c₁ c₂ h ↦
      ρ.symm.injective (hinj h)⟩
    have himg : Finset.univ.image ιJ =
        Finset.univ.image (fun x : FiberFirst σB b ↦ x.1.1.2) := by
      ext v
      simp only [Finset.mem_image, Finset.mem_univ, true_and, ιJ]
      exact ⟨fun ⟨c, hc⟩ ↦ ⟨ρ.symm c, hc⟩,
        fun ⟨x, hx⟩ ↦ ⟨ρ x, by change (ρ.symm (ρ x)).1.1.2 = v; simp [hx]⟩⟩
    have hsub_eq : fiberMeasTransferSubmatrix N G hB b =
        (transferMatrix G).submatrix N.measNode ιJ := by
      ext c₁ c₂; rfl
    have hle := transferSubmatrix_rank_le_maxVertexDisjointPaths hwp hsupp N.measNode ιJ
    rw [← hsub_eq, himg] at hle
    have hmax_le : N.totalDigraph.maxVertexDisjointPaths
        (Finset.univ.image fun x : FiberFirst σB b ↦ x.1.1.2)
        (Finset.univ.image N.measNode) ≤ Fintype.card C :=
      (N.totalDigraph.maxVertexDisjointPaths_le_card_right _ _).trans
        (Finset.card_image_le.trans (by simp))
    have hrk_ne : (fiberMeasTransferSubmatrix N G hB b).rank ≠ Fintype.card C := by omega
    by_contra hdet
    exact hrk_ne ((rank_eq_card_iff_det_ne_zero _).2 hdet)
  · rw [Function.not_injective_iff] at hinj
    obtain ⟨x₁, x₂, heq, hne⟩ := hinj
    let σ_ref : UnknownEdge N ≃ B × C := refEquivOfBalancedFirst hB
    let ρ : FiberFirst σB b ≃ C :=
      fiberMeasEquiv (σB := σB) σ_ref (refEquivOfBalancedFirst_fst hB) b
    have hcol_eq : ∀ c : C, fiberMeasTransferSubmatrix N G hB b c (ρ x₁) =
        fiberMeasTransferSubmatrix N G hB b c (ρ x₂) := by
      intro c
      change transferMatrix G (N.measNode c) (ρ.symm (ρ x₁)).1.1.2 =
        transferMatrix G (N.measNode c) (ρ.symm (ρ x₂)).1.1.2
      simp [heq]
    exact Matrix.det_zero_of_column_eq (ρ.injective.ne hne) hcol_eq

private lemma det_fiberExcTransferSubmatrix_eq_zero_of_not_valid
    {N : NetworkTopology V B C} [Fintype B] [Fintype (UnknownEdge N)]
    {G' : Matrix V V ℂ} (hwp : IsWellPosed G') (hsupp : IsSupportedOn N.totalDigraph G')
    {σC : UnknownEdge N → C} (hC : IsBalancedSecond (B := B) σC) (c : C)
    (hnot : ¬ (Function.Injective (fun x : FiberSecond σC c ↦ x.1.1.1) ∧
        N.totalDigraph.maxVertexDisjointPaths
          (Finset.univ.image N.excNode)
          (Finset.univ.image fun x : FiberSecond σC c ↦ x.1.1.1) = Fintype.card B)) :
    (fiberExcTransferSubmatrix N G' hC c).det = 0 := by
  classical
  let _ : Fintype C := Fintype.ofInjective N.measNode N.measNode.injective
  by_cases hinj : Function.Injective (fun x : FiberSecond σC c ↦ x.1.1.1)
  · have hmax_ne : N.totalDigraph.maxVertexDisjointPaths
        (Finset.univ.image N.excNode)
        (Finset.univ.image fun x : FiberSecond σC c ↦ x.1.1.1) ≠ Fintype.card B :=
      fun hm ↦ hnot ⟨hinj, hm⟩
    let σ_ref : UnknownEdge N ≃ B × C := refEquivOfBalancedSecond hC
    let ρ : FiberSecond σC c ≃ B :=
      fiberExcEquiv (σC := σC) σ_ref (refEquivOfBalancedSecond_snd hC) c
    let ιI : B ↪ V := ⟨fun b ↦ (ρ.symm b).1.1.1, fun b₁ b₂ h ↦
      ρ.symm.injective (hinj h)⟩
    have himg : Finset.univ.image ιI =
        Finset.univ.image (fun x : FiberSecond σC c ↦ x.1.1.1) := by
      ext v
      simp only [Finset.mem_image, Finset.mem_univ, true_and, ιI]
      exact ⟨fun ⟨b, hb⟩ ↦ ⟨ρ.symm b, hb⟩,
        fun ⟨x, hx⟩ ↦ ⟨ρ x, by change (ρ.symm (ρ x)).1.1.1 = v; simp [hx]⟩⟩
    have hsub_eq : fiberExcTransferSubmatrix N G' hC c =
        (transferMatrix G').submatrix ιI N.excNode := by
      ext b₁ b₂; rfl
    have hle := transferSubmatrix_rank_le_maxVertexDisjointPaths hwp hsupp ιI N.excNode
    rw [← hsub_eq, himg] at hle
    have hmax_le : N.totalDigraph.maxVertexDisjointPaths
        (Finset.univ.image N.excNode)
        (Finset.univ.image fun x : FiberSecond σC c ↦ x.1.1.1) ≤ Fintype.card B :=
      (N.totalDigraph.maxVertexDisjointPaths_le_card_left _ _).trans
        (Finset.card_image_le.trans (by simp))
    have hrk_ne : (fiberExcTransferSubmatrix N G' hC c).rank ≠ Fintype.card B := by omega
    by_contra hdet
    exact hrk_ne ((rank_eq_card_iff_det_ne_zero _).2 hdet)
  · rw [Function.not_injective_iff] at hinj
    obtain ⟨x₁, x₂, heq, hne⟩ := hinj
    let σ_ref : UnknownEdge N ≃ B × C := refEquivOfBalancedSecond hC
    let ρ : FiberSecond σC c ≃ B :=
      fiberExcEquiv (σC := σC) σ_ref (refEquivOfBalancedSecond_snd hC) c
    have hrow_eq : (fiberExcTransferSubmatrix N G' hC c).row (ρ x₁) =
        (fiberExcTransferSubmatrix N G' hC c).row (ρ x₂) := by
      ext b
      change transferMatrix G' (ρ.symm (ρ x₁)).1.1.1 (N.excNode b) =
        transferMatrix G' (ρ.symm (ρ x₂)).1.1.1 (N.excNode b)
      simp [heq]
    exact Matrix.det_zero_of_row_eq (ρ.injective.ne hne) hrow_eq

private lemma exists_poly_ne_zero_excitation_term
    {N : NetworkTopology V B C} [Fintype B] [Fintype C] [Fintype (UnknownEdge N)]
    {σB : UnknownEdge N → B} (hval : IsValidExcitationAssignation N σB) :
    ∃ Q : MvPolynomial (KnownEdge N ⊕ UnknownEdge N ⊕ UnknownEdge N) ℂ, Q ≠ 0 ∧
      ∀ g0 p, MvPolynomial.eval (Sum.elim g0 p) Q ≠ 0 →
        IsWellPosed (N.networkMatrix g0 (p ∘ Sum.inl)) ∧
        IsWellPosed (N.networkMatrix g0 (p ∘ Sum.inr)) ∧
        (∏ α : UnknownEdge N,
          transferMatrix (N.networkMatrix g0 (p ∘ Sum.inr)) α.1.1 (N.excNode (σB α))) ≠ 0 ∧
        (∏ b : B, (fiberMeasTransferSubmatrix N (N.networkMatrix g0 (p ∘ Sum.inl))
          hval.1 b).det) ≠ 0 := by
  classical
  have hpoly_conn : ∀ α : UnknownEdge N,
      ∃ Pα : MvPolynomial (KnownEdge N ⊕ UnknownEdge N) ℂ, Pα ≠ 0 ∧
        ∀ w, MvPolynomial.eval w Pα ≠ 0 →
          IsWellPosed (jointNetworkMatrix N w) ∧
          transferMatrix (jointNetworkMatrix N w) α.1.1 (N.excNode (σB α)) ≠ 0 :=
    fun α ↦ exists_poly_ne_zero_transferMatrix_entry_ne_zero_of_reachable N (hval.2.1 α)
  choose Pα hPα_ne hPα using hpoly_conn
  have hpoly_fib : ∀ b : B,
      ∃ Pb : MvPolynomial (KnownEdge N ⊕ UnknownEdge N) ℂ, Pb ≠ 0 ∧
        ∀ w, MvPolynomial.eval w Pb ≠ 0 →
          IsWellPosed (jointNetworkMatrix N w) ∧
          (fiberMeasTransferSubmatrix N (jointNetworkMatrix N w) hval.1 b).det ≠ 0 := by
    intro b
    obtain ⟨hinj, hmax⟩ := hval.2.2 b
    let σ_ref : UnknownEdge N ≃ B × C := refEquivOfBalancedFirst hval.1
    let ρ : FiberFirst σB b ≃ C :=
      fiberMeasEquiv (σB := σB) σ_ref (refEquivOfBalancedFirst_fst hval.1) b
    let ιJ : C ↪ V := ⟨fun c ↦ (ρ.symm c).1.1.2, fun c₁ c₂ h ↦
      ρ.symm.injective (hinj h)⟩
    have himg : Finset.univ.image ιJ =
        Finset.univ.image (fun x : FiberFirst σB b ↦ x.1.1.2) := by
      ext v
      simp only [Finset.mem_image, Finset.mem_univ, true_and, ιJ]
      exact ⟨fun ⟨c, hc⟩ ↦ ⟨ρ.symm c, hc⟩,
        fun ⟨x, hx⟩ ↦ ⟨ρ x, by change (ρ.symm (ρ x)).1.1.2 = v; simp [hx]⟩⟩
    obtain ⟨Pb, hPb_ne, hPb⟩ := exists_poly_ne_zero_transferSubmatrix_rank_eq N N.measNode ιJ
    refine ⟨Pb, hPb_ne, fun w hw ↦ ?_⟩
    obtain ⟨hwp, hrk⟩ := hPb w hw
    rw [himg, hmax] at hrk
    have hsub_eq : fiberMeasTransferSubmatrix N (jointNetworkMatrix N w) hval.1 b =
        (transferMatrix (jointNetworkMatrix N w)).submatrix N.measNode ιJ := by
      ext c₁ c₂; rfl
    rw [← hsub_eq, rank_eq_card_iff_det_ne_zero] at hrk
    exact ⟨hwp, hrk⟩
  choose Pb hPb_ne hPb using hpoly_fib
  obtain ⟨Pwp, hPwp_ne, hPwp⟩ := exists_poly_ne_zero_transferSubmatrix_rank_eq N
    (ιI := ⟨Empty.elim, fun a ↦ a.elim⟩) (ιJ := ⟨Empty.elim, fun a ↦ a.elim⟩)
  let Qwp := liftPolyLeft N Pwp * liftPolyRight N Pwp
  have hQwp_ne : Qwp ≠ 0 :=
    mul_ne_zero (liftPolyLeft_ne_zero N hPwp_ne) (liftPolyRight_ne_zero N hPwp_ne)
  let Q : MvPolynomial (KnownEdge N ⊕ UnknownEdge N ⊕ UnknownEdge N) ℂ :=
    Qwp * (∏ α : UnknownEdge N, liftPolyRight N (Pα α)) *
      ∏ b : B, liftPolyLeft N (Pb b)
  have hQ_ne : Q ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero hQwp_ne ?_) ?_
    · exact Finset.prod_ne_zero_iff.mpr fun α _ ↦ liftPolyRight_ne_zero N (hPα_ne α)
    · exact Finset.prod_ne_zero_iff.mpr fun b _ ↦ liftPolyLeft_ne_zero N (hPb_ne b)
  refine ⟨Q, hQ_ne, fun g0 p hQp ↦ ?_⟩
  rw [map_mul, map_mul, map_prod, map_prod] at hQp
  have hwp_ev := left_ne_zero_of_mul (left_ne_zero_of_mul hQp)
  have hα_ev := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul (left_ne_zero_of_mul hQp))
  have hb_ev := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hQp)
  rw [map_mul, eval_liftPolyLeft, eval_liftPolyRight] at hwp_ev
  refine ⟨(hPwp _ (left_ne_zero_of_mul hwp_ev)).1,
    (hPwp _ (right_ne_zero_of_mul hwp_ev)).1, ?_, ?_⟩
  · refine Finset.prod_ne_zero_iff.mpr fun α _ ↦ ?_
    have h1 := hα_ev α (Finset.mem_univ α)
    rw [eval_liftPolyRight] at h1
    exact (hPα α _ h1).2
  · refine Finset.prod_ne_zero_iff.mpr fun b _ ↦ ?_
    have h1 := hb_ev b (Finset.mem_univ b)
    rw [eval_liftPolyLeft] at h1
    exact (hPb b _ h1).2

private lemma exists_poly_ne_zero_measurement_term
    {N : NetworkTopology V B C} [Fintype B] [Fintype C] [Fintype (UnknownEdge N)]
    {σC : UnknownEdge N → C} (hval : IsValidMeasurementAssignation N σC) :
    ∃ Q : MvPolynomial (KnownEdge N ⊕ UnknownEdge N ⊕ UnknownEdge N) ℂ, Q ≠ 0 ∧
      ∀ g0 p, MvPolynomial.eval (Sum.elim g0 p) Q ≠ 0 →
        IsWellPosed (N.networkMatrix g0 (p ∘ Sum.inl)) ∧
        IsWellPosed (N.networkMatrix g0 (p ∘ Sum.inr)) ∧
        (∏ α : UnknownEdge N,
          transferMatrix (N.networkMatrix g0 (p ∘ Sum.inl)) (N.measNode (σC α)) α.1.2) ≠ 0 ∧
        (∏ c : C, (fiberExcTransferSubmatrix N (N.networkMatrix g0 (p ∘ Sum.inr))
          hval.1 c).det) ≠ 0 := by
  classical
  have hpoly_conn : ∀ α : UnknownEdge N,
      ∃ Pα : MvPolynomial (KnownEdge N ⊕ UnknownEdge N) ℂ, Pα ≠ 0 ∧
        ∀ w, MvPolynomial.eval w Pα ≠ 0 →
          IsWellPosed (jointNetworkMatrix N w) ∧
          transferMatrix (jointNetworkMatrix N w) (N.measNode (σC α)) α.1.2 ≠ 0 :=
    fun α ↦ exists_poly_ne_zero_transferMatrix_entry_ne_zero_of_reachable N (hval.2.1 α)
  choose Pα hPα_ne hPα using hpoly_conn
  have hpoly_fib : ∀ c : C,
      ∃ Pc : MvPolynomial (KnownEdge N ⊕ UnknownEdge N) ℂ, Pc ≠ 0 ∧
        ∀ w, MvPolynomial.eval w Pc ≠ 0 →
          IsWellPosed (jointNetworkMatrix N w) ∧
          (fiberExcTransferSubmatrix N (jointNetworkMatrix N w) hval.1 c).det ≠ 0 := by
    intro c
    obtain ⟨hinj, hmax⟩ := hval.2.2 c
    let σ_ref : UnknownEdge N ≃ B × C := refEquivOfBalancedSecond hval.1
    let ρ : FiberSecond σC c ≃ B :=
      fiberExcEquiv (σC := σC) σ_ref (refEquivOfBalancedSecond_snd hval.1) c
    let ιI : B ↪ V := ⟨fun b ↦ (ρ.symm b).1.1.1, fun b₁ b₂ h ↦
      ρ.symm.injective (hinj h)⟩
    have himg : Finset.univ.image ιI =
        Finset.univ.image (fun x : FiberSecond σC c ↦ x.1.1.1) := by
      ext v
      simp only [Finset.mem_image, Finset.mem_univ, true_and, ιI]
      exact ⟨fun ⟨b, hb⟩ ↦ ⟨ρ.symm b, hb⟩,
        fun ⟨x, hx⟩ ↦ ⟨ρ x, by change (ρ.symm (ρ x)).1.1.1 = v; simp [hx]⟩⟩
    obtain ⟨Pc, hPc_ne, hPc⟩ := exists_poly_ne_zero_transferSubmatrix_rank_eq N ιI N.excNode
    refine ⟨Pc, hPc_ne, fun w hw ↦ ?_⟩
    obtain ⟨hwp, hrk⟩ := hPc w hw
    rw [himg, hmax] at hrk
    have hsub_eq : fiberExcTransferSubmatrix N (jointNetworkMatrix N w) hval.1 c =
        (transferMatrix (jointNetworkMatrix N w)).submatrix ιI N.excNode := by
      ext b₁ b₂; rfl
    rw [← hsub_eq, rank_eq_card_iff_det_ne_zero] at hrk
    exact ⟨hwp, hrk⟩
  choose Pc hPc_ne hPc using hpoly_fib
  obtain ⟨Pwp, hPwp_ne, hPwp⟩ := exists_poly_ne_zero_transferSubmatrix_rank_eq N
    (ιI := ⟨Empty.elim, fun a ↦ a.elim⟩) (ιJ := ⟨Empty.elim, fun a ↦ a.elim⟩)
  let Qwp := liftPolyLeft N Pwp * liftPolyRight N Pwp
  have hQwp_ne : Qwp ≠ 0 :=
    mul_ne_zero (liftPolyLeft_ne_zero N hPwp_ne) (liftPolyRight_ne_zero N hPwp_ne)
  let Q : MvPolynomial (KnownEdge N ⊕ UnknownEdge N ⊕ UnknownEdge N) ℂ :=
    Qwp * (∏ α : UnknownEdge N, liftPolyLeft N (Pα α)) *
      ∏ c : C, liftPolyRight N (Pc c)
  have hQ_ne : Q ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero hQwp_ne ?_) ?_
    · exact Finset.prod_ne_zero_iff.mpr fun α _ ↦ liftPolyLeft_ne_zero N (hPα_ne α)
    · exact Finset.prod_ne_zero_iff.mpr fun c _ ↦ liftPolyRight_ne_zero N (hPc_ne c)
  refine ⟨Q, hQ_ne, fun g0 p hQp ↦ ?_⟩
  rw [map_mul, map_mul, map_prod, map_prod] at hQp
  have hwp_ev := left_ne_zero_of_mul (left_ne_zero_of_mul hQp)
  have hα_ev := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul (left_ne_zero_of_mul hQp))
  have hc_ev := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hQp)
  rw [map_mul, eval_liftPolyLeft, eval_liftPolyRight] at hwp_ev
  refine ⟨(hPwp _ (left_ne_zero_of_mul hwp_ev)).1,
    (hPwp _ (right_ne_zero_of_mul hwp_ev)).1, ?_, ?_⟩
  · refine Finset.prod_ne_zero_iff.mpr fun α _ ↦ ?_
    have h1 := hα_ev α (Finset.mem_univ α)
    rw [eval_liftPolyLeft] at h1
    exact (hPα α _ h1).2
  · refine Finset.prod_ne_zero_iff.mpr fun c _ ↦ ?_
    have h1 := hc_ev c (Finset.mem_univ c)
    rw [eval_liftPolyRight] at h1
    exact (hPc c _ h1).2

omit [DecidableEq C] in
/-- **Lemma 4.2 (Excitation Necessity)**:
If `N` is generically decoupled-identifiable at `g0` (with `|E^Δ| = n_B n_C`), then there exists
at least one valid excitation assignation `σB : UnknownEdge N → B`. -/
theorem excitation_assignation_necessary {N : NetworkTopology V B C} [Fintype B] [Fintype C]
    [Fintype (UnknownEdge N)] (hcard : Fintype.card (UnknownEdge N) = Fintype.card (B × C))
    {g0 : KnownEdge N → ℂ} (hdec : IsGenericallyDecoupledIdentifiable N g0) :
    ∃ σB : UnknownEdge N → B, IsValidExcitationAssignation N σB := by
  classical
  let σ₀ : UnknownEdge N ≃ B × C := Fintype.equivOfCardEq hcard
  rw [isGenericallyDecoupledIdentifiable_iff_almostAllOn_det_ne_zero N σ₀] at hdec
  obtain ⟨p, hwp1, hwp2, hdet⟩ := hdec.exists
  rw [det_decoupledSquareMatrix_eq_sum_excitation] at hdet
  obtain ⟨⟨σB, hB⟩, _, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hdet
  have hprod1 : (∏ α : UnknownEdge N,
      transferMatrix (N.networkMatrix g0 (p ∘ Sum.inr)) α.1.1 (N.excNode (σB α))) ≠ 0 :=
    right_ne_zero_of_mul (left_ne_zero_of_mul hterm)
  have hprod2 : (∏ b : B, (fiberMeasTransferSubmatrix N
      (N.networkMatrix g0 (p ∘ Sum.inl)) hB b).det) ≠ 0 :=
    right_ne_zero_of_mul hterm
  refine ⟨σB, hB, fun α ↦ ?_, fun b ↦ ?_⟩
  · by_contra hn
    exact Finset.prod_ne_zero_iff.mp hprod1 α (Finset.mem_univ α)
      (transferMatrix_entry_eq_zero_of_not_reachable hwp2 (networkMatrix_isSupportedOn N g0 _) hn)
  · by_contra hnot
    exact Finset.prod_ne_zero_iff.mp hprod2 b (Finset.mem_univ b)
      (det_fiberMeasTransferSubmatrix_eq_zero_of_not_valid hwp1
        (networkMatrix_isSupportedOn N g0 _) hB b hnot)

private lemma excitation_term_eq_zero_of_not_valid {N : NetworkTopology V B C}
    [Fintype B] [Fintype C] [Fintype (UnknownEdge N)]
    {G G' : Matrix V V ℂ} (hwp1 : IsWellPosed G) (hwp2 : IsWellPosed G')
    (hsupp1 : IsSupportedOn N.totalDigraph G) (hsupp2 : IsSupportedOn N.totalDigraph G')
    {σB : UnknownEdge N → B} (hB : IsBalancedFirst (C := C) σB)
    (hnot_val : ¬ IsValidExcitationAssignation N σB) :
    (∏ α : UnknownEdge N, transferMatrix G' α.1.1 (N.excNode (σB α))) *
      ∏ b : B, (fiberMeasTransferSubmatrix N G hB b).det = 0 := by
  dsimp only [IsValidExcitationAssignation] at hnot_val
  by_cases hconn : ∀ α : UnknownEdge N,
      Nonempty (TauCeti.ArrowWalk N.totalDigraph.AdjHom (N.excNode (σB α)) α.1.1)
  · have hnot_fib : ¬ ∀ b : B, Function.Injective (fun x : FiberFirst σB b ↦ x.1.1.2) ∧
        N.totalDigraph.maxVertexDisjointPaths
          (Finset.univ.image fun x : FiberFirst σB b ↦ x.1.1.2)
          (Finset.univ.image N.measNode) = Fintype.card C := fun hf ↦
      hnot_val ⟨hB, hconn, hf⟩
    rw [not_forall] at hnot_fib
    obtain ⟨b, hb⟩ := hnot_fib
    rw [Finset.prod_eq_zero (Finset.mem_univ b)
      (det_fiberMeasTransferSubmatrix_eq_zero_of_not_valid hwp1 hsupp1 hB b hb), mul_zero]
  · rw [not_forall] at hconn
    obtain ⟨α, hα⟩ := hconn
    rw [Finset.prod_eq_zero (Finset.mem_univ α)
      (transferMatrix_entry_eq_zero_of_not_reachable hwp2 hsupp2 hα), zero_mul]

private lemma measurement_term_eq_zero_of_not_valid {N : NetworkTopology V B C}
    [Fintype B] [Fintype C] [Fintype (UnknownEdge N)]
    {G G' : Matrix V V ℂ} (hwp1 : IsWellPosed G) (hwp2 : IsWellPosed G')
    (hsupp1 : IsSupportedOn N.totalDigraph G) (hsupp2 : IsSupportedOn N.totalDigraph G')
    {σC : UnknownEdge N → C} (hC : IsBalancedSecond (B := B) σC)
    (hnot_val : ¬ IsValidMeasurementAssignation N σC) :
    (∏ α : UnknownEdge N, transferMatrix G (N.measNode (σC α)) α.1.2) *
      ∏ c : C, (fiberExcTransferSubmatrix N G' hC c).det = 0 := by
  dsimp only [IsValidMeasurementAssignation] at hnot_val
  by_cases hconn : ∀ α : UnknownEdge N,
      Nonempty (TauCeti.ArrowWalk N.totalDigraph.AdjHom α.1.2 (N.measNode (σC α)))
  · have hnot_fib : ¬ ∀ c : C, Function.Injective (fun x : FiberSecond σC c ↦ x.1.1.1) ∧
        N.totalDigraph.maxVertexDisjointPaths
          (Finset.univ.image N.excNode)
          (Finset.univ.image fun x : FiberSecond σC c ↦ x.1.1.1) = Fintype.card B := fun hf ↦
      hnot_val ⟨hC, hconn, hf⟩
    rw [not_forall] at hnot_fib
    obtain ⟨c, hc⟩ := hnot_fib
    rw [Finset.prod_eq_zero (Finset.mem_univ c)
      (det_fiberExcTransferSubmatrix_eq_zero_of_not_valid hwp2 hsupp2 hC c hc), mul_zero]
  · rw [not_forall] at hconn
    obtain ⟨α, hα⟩ := hconn
    rw [Finset.prod_eq_zero (Finset.mem_univ α)
      (transferMatrix_entry_eq_zero_of_not_reachable hwp1 hsupp1 hα), zero_mul]

omit [DecidableEq C] in
/-- Polynomial (Zariski-open) refinement of **Lemma 4.2 (Excitation Sufficiency)**:
if there is a *unique* valid excitation assignation `σB : UnknownEdge N → B`, then there exists
a nonzero polynomial `P` in `g0` outside whose zero locus `N` is generically decoupled-identifiable
(witnessed by an explicit nonzero polynomial `Q` in `(x, x')`). -/
theorem excitation_assignation_sufficient_poly {N : NetworkTopology V B C}
    [Fintype C] [Fintype (UnknownEdge N)]
    (huniq : ∃! σB : UnknownEdge N → B, IsValidExcitationAssignation N σB) :
    ∃ P : MvPolynomial (KnownEdge N) ℂ, P ≠ 0 ∧
      ∀ g0 : KnownEdge N → ℂ, MvPolynomial.eval g0 P ≠ 0 →
        IsGenericallyDecoupledIdentifiable N g0 ∧
          ∃ Q : MvPolynomial (UnknownEdge N ⊕ UnknownEdge N) ℂ, Q ≠ 0 ∧
            ∀ p : (UnknownEdge N ⊕ UnknownEdge N) → ℂ, MvPolynomial.eval p Q ≠ 0 →
              IsWellPosed (N.networkMatrix g0 (p ∘ Sum.inl)) ∧
              IsWellPosed (N.networkMatrix g0 (p ∘ Sum.inr)) ∧
              IsDecoupledIdentifiableAt N (N.networkMatrix g0 (p ∘ Sum.inl))
                (N.networkMatrix g0 (p ∘ Sum.inr)) := by
  classical
  let _ : Fintype B := Fintype.ofInjective N.excNode N.excNode.injective
  obtain ⟨σB₀, hval, hσB₀_uniq⟩ := huniq
  let σ₀ : UnknownEdge N ≃ B × C := refEquivOfBalancedFirst hval.1
  obtain ⟨Q, hQ_ne, hQ⟩ := exists_poly_ne_zero_excitation_term hval
  refine poly_known_genericallyDecoupledIdentifiable_of_poly_ne_zero σ₀ Q hQ_ne
    fun g0 p hQp ↦ ?_
  obtain ⟨hwp1, hwp2, hprod1, hprod2⟩ := hQ g0 p hQp
  refine ⟨hwp1, hwp2, ?_⟩
  rw [det_decoupledSquareMatrix_eq_sum_excitation]
  let s₀ : {σB : UnknownEdge N → B // IsBalancedFirst (C := C) σB} := ⟨σB₀, hval.1⟩
  have hsum_single :
      (∑ s : {σB : UnknownEdge N → B // IsBalancedFirst (C := C) σB},
        (Equiv.Perm.sign (σ₀.trans (refEquivOfBalancedFirst s.2).symm) : ℂ) *
          (∏ α : UnknownEdge N,
            transferMatrix (N.networkMatrix g0 (p ∘ Sum.inr)) α.1.1 (N.excNode (s.1 α))) *
          ∏ b : B, (fiberMeasTransferSubmatrix N
            (N.networkMatrix g0 (p ∘ Sum.inl)) s.2 b).det) =
        (Equiv.Perm.sign (σ₀.trans (refEquivOfBalancedFirst s₀.2).symm) : ℂ) *
          (∏ α : UnknownEdge N,
            transferMatrix (N.networkMatrix g0 (p ∘ Sum.inr)) α.1.1 (N.excNode (s₀.1 α))) *
          ∏ b : B, (fiberMeasTransferSubmatrix N
            (N.networkMatrix g0 (p ∘ Sum.inl)) s₀.2 b).det := by
    refine Finset.sum_eq_single s₀ (fun s _ hne ↦ ?_) (fun h ↦ (h (Finset.mem_univ s₀)).elim)
    have hnot_val : ¬ IsValidExcitationAssignation N s.1 := fun hv ↦
      hne (Subtype.ext (hσB₀_uniq s.1 hv))
    rw [mul_assoc, excitation_term_eq_zero_of_not_valid hwp1 hwp2
      (networkMatrix_isSupportedOn N g0 _) (networkMatrix_isSupportedOn N g0 _) s.2 hnot_val,
      mul_zero]
  rw [hsum_single]
  refine mul_ne_zero (mul_ne_zero ?_ hprod1) hprod2
  simp

omit [DecidableEq C] in
/-- **Lemma 4.2 (Excitation Sufficiency)**:
If there is a *unique* valid excitation assignation `σB : UnknownEdge N → B`, then for almost
all known edge weights `g0`, `N` is generically decoupled-identifiable. -/
theorem excitation_assignation_sufficient_generic_known {N : NetworkTopology V B C}
    [Fintype C] [Fintype (KnownEdge N)] [Fintype (UnknownEdge N)]
    (huniq : ∃! σB : UnknownEdge N → B, IsValidExcitationAssignation N σB) :
    AlmostAllOn fun g0 : KnownEdge N → ℂ ↦ IsGenericallyDecoupledIdentifiable N g0 := by
  obtain ⟨P, hP_ne, hP⟩ := excitation_assignation_sufficient_poly huniq
  exact almostAllOn_of_mvPolynomial_ne_zero P hP_ne fun g0 hg0 ↦ (hP g0 hg0).1

omit [DecidableEq B] in
/-- **Lemma 4.2 (Measurement Necessity, dual)**:
If `N` is generically decoupled-identifiable at `g0` (with `|E^Δ| = n_B n_C`), then there exists
at least one valid measurement assignation `σC : UnknownEdge N → C`. -/
theorem measurement_assignation_necessary {N : NetworkTopology V B C} [Fintype B] [Fintype C]
    [Fintype (UnknownEdge N)] (hcard : Fintype.card (UnknownEdge N) = Fintype.card (B × C))
    {g0 : KnownEdge N → ℂ} (hdec : IsGenericallyDecoupledIdentifiable N g0) :
    ∃ σC : UnknownEdge N → C, IsValidMeasurementAssignation N σC := by
  classical
  let σ₀ : UnknownEdge N ≃ B × C := Fintype.equivOfCardEq hcard
  rw [isGenericallyDecoupledIdentifiable_iff_almostAllOn_det_ne_zero N σ₀] at hdec
  obtain ⟨p, hwp1, hwp2, hdet⟩ := hdec.exists
  rw [det_decoupledSquareMatrix_eq_sum_measurement] at hdet
  obtain ⟨⟨σC, hC⟩, _, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hdet
  have hprod1 : (∏ α : UnknownEdge N,
      transferMatrix (N.networkMatrix g0 (p ∘ Sum.inl)) (N.measNode (σC α)) α.1.2) ≠ 0 :=
    right_ne_zero_of_mul (left_ne_zero_of_mul hterm)
  have hprod2 : (∏ c : C, (fiberExcTransferSubmatrix N
      (N.networkMatrix g0 (p ∘ Sum.inr)) hC c).det) ≠ 0 :=
    right_ne_zero_of_mul hterm
  refine ⟨σC, hC, fun α ↦ ?_, fun c ↦ ?_⟩
  · by_contra hn
    exact Finset.prod_ne_zero_iff.mp hprod1 α (Finset.mem_univ α)
      (transferMatrix_entry_eq_zero_of_not_reachable hwp1 (networkMatrix_isSupportedOn N g0 _) hn)
  · by_contra hnot
    exact Finset.prod_ne_zero_iff.mp hprod2 c (Finset.mem_univ c)
      (det_fiberExcTransferSubmatrix_eq_zero_of_not_valid hwp2
        (networkMatrix_isSupportedOn N g0 _) hC c hnot)

omit [DecidableEq B] in
/-- Polynomial (Zariski-open) refinement of **Lemma 4.2 (Measurement Sufficiency, dual)**:
if there is a *unique* valid measurement assignation `σC : UnknownEdge N → C`, then there exists
a nonzero polynomial `P` in `g0` outside whose zero locus `N` is generically decoupled-identifiable
(witnessed by an explicit nonzero polynomial `Q` in `(x, x')`). -/
theorem measurement_assignation_sufficient_poly {N : NetworkTopology V B C}
    [Fintype B] [Fintype (UnknownEdge N)]
    (huniq : ∃! σC : UnknownEdge N → C, IsValidMeasurementAssignation N σC) :
    ∃ P : MvPolynomial (KnownEdge N) ℂ, P ≠ 0 ∧
      ∀ g0 : KnownEdge N → ℂ, MvPolynomial.eval g0 P ≠ 0 →
        IsGenericallyDecoupledIdentifiable N g0 ∧
          ∃ Q : MvPolynomial (UnknownEdge N ⊕ UnknownEdge N) ℂ, Q ≠ 0 ∧
            ∀ p : (UnknownEdge N ⊕ UnknownEdge N) → ℂ, MvPolynomial.eval p Q ≠ 0 →
              IsWellPosed (N.networkMatrix g0 (p ∘ Sum.inl)) ∧
              IsWellPosed (N.networkMatrix g0 (p ∘ Sum.inr)) ∧
              IsDecoupledIdentifiableAt N (N.networkMatrix g0 (p ∘ Sum.inl))
                (N.networkMatrix g0 (p ∘ Sum.inr)) := by
  classical
  let _ : Fintype C := Fintype.ofInjective N.measNode N.measNode.injective
  obtain ⟨σC₀, hval, hσC₀_uniq⟩ := huniq
  let σ₀ : UnknownEdge N ≃ B × C := refEquivOfBalancedSecond hval.1
  obtain ⟨Q, hQ_ne, hQ⟩ := exists_poly_ne_zero_measurement_term hval
  refine poly_known_genericallyDecoupledIdentifiable_of_poly_ne_zero σ₀ Q hQ_ne
    fun g0 p hQp ↦ ?_
  obtain ⟨hwp1, hwp2, hprod1, hprod2⟩ := hQ g0 p hQp
  refine ⟨hwp1, hwp2, ?_⟩
  rw [det_decoupledSquareMatrix_eq_sum_measurement]
  let s₀ : {σC : UnknownEdge N → C // IsBalancedSecond (B := B) σC} := ⟨σC₀, hval.1⟩
  have hsum_single :
      (∑ s : {σC : UnknownEdge N → C // IsBalancedSecond (B := B) σC},
        (Equiv.Perm.sign (σ₀.trans (refEquivOfBalancedSecond s.2).symm) : ℂ) *
          (∏ α : UnknownEdge N,
            transferMatrix (N.networkMatrix g0 (p ∘ Sum.inl)) (N.measNode (s.1 α)) α.1.2) *
          ∏ c : C, (fiberExcTransferSubmatrix N
            (N.networkMatrix g0 (p ∘ Sum.inr)) s.2 c).det) =
        (Equiv.Perm.sign (σ₀.trans (refEquivOfBalancedSecond s₀.2).symm) : ℂ) *
          (∏ α : UnknownEdge N,
            transferMatrix (N.networkMatrix g0 (p ∘ Sum.inl)) (N.measNode (s₀.1 α)) α.1.2) *
          ∏ c : C, (fiberExcTransferSubmatrix N
            (N.networkMatrix g0 (p ∘ Sum.inr)) s₀.2 c).det := by
    refine Finset.sum_eq_single s₀ (fun s _ hne ↦ ?_) (fun h ↦ (h (Finset.mem_univ s₀)).elim)
    have hnot_val : ¬ IsValidMeasurementAssignation N s.1 := fun hv ↦
      hne (Subtype.ext (hσC₀_uniq s.1 hv))
    rw [mul_assoc, measurement_term_eq_zero_of_not_valid hwp1 hwp2
      (networkMatrix_isSupportedOn N g0 _) (networkMatrix_isSupportedOn N g0 _) s.2 hnot_val,
      mul_zero]
  rw [hsum_single]
  refine mul_ne_zero (mul_ne_zero ?_ hprod1) hprod2
  simp

omit [DecidableEq B] in
/-- **Lemma 4.2 (Measurement Sufficiency, dual)**:
If there is a *unique* valid measurement assignation `σC : UnknownEdge N → C`, then for almost
all known edge weights `g0`, `N` is generically decoupled-identifiable. -/
theorem measurement_assignation_sufficient_generic_known {N : NetworkTopology V B C}
    [Fintype B] [Fintype (KnownEdge N)] [Fintype (UnknownEdge N)]
    (huniq : ∃! σC : UnknownEdge N → C, IsValidMeasurementAssignation N σC) :
    AlmostAllOn fun g0 : KnownEdge N → ℂ ↦ IsGenericallyDecoupledIdentifiable N g0 := by
  obtain ⟨P, hP_ne, hP⟩ := measurement_assignation_sufficient_poly huniq
  exact almostAllOn_of_mvPolynomial_ne_zero P hP_ne fun g0 hg0 ↦ (hP g0 hg0).1

end Lemma42

/-! ### 6. Theorem 4.1: Strong path-based condition -/

section Theorem41

variable {V B C : Type*} [Fintype V] [DecidableEq V] [DecidableEq B] [DecidableEq C]

/-- Combined (not necessarily bijective) assignation `σ : UnknownEdge N → B × C` satisfying all
five conditions `(a)`–`(e)` of `Theorem 4.1`:
`(a)` `n_C` unknown edges assigned to each `b : B`;
`(b)` `n_B` unknown edges assigned to each `c : C`;
`(c)` `σ` is connected (`excNode (σ α).1` reaches `α.1.1` and `α.1.2` reaches `measNode (σ α).2`);
`(d)` for each `b : B`, `n_C` vertex-disjoint paths from the edges assigned to `b` to `C`;
`(e)` for each `c : C`, `n_B` vertex-disjoint paths from `B` to the edges assigned to `c`. -/
@[expose] def IsStrongAssignation (N : NetworkTopology V B C) [Fintype B] [Fintype C]
    [Fintype (UnknownEdge N)] (σ : UnknownEdge N → B × C) : Prop :=
  IsValidExcitationAssignation N (fun α ↦ (σ α).1) ∧
    IsValidMeasurementAssignation N (fun α ↦ (σ α).2)

omit [Fintype V] in
lemma isStrongAssignation_def (N : NetworkTopology V B C) [Fintype B] [Fintype C]
    [Fintype (UnknownEdge N)] (σ : UnknownEdge N → B × C) :
    IsStrongAssignation N σ ↔
      IsValidExcitationAssignation N (fun α ↦ (σ α).1) ∧
        IsValidMeasurementAssignation N (fun α ↦ (σ α).2) := by rfl

/-- **Theorem 4.1 (Necessity)**:
If `N` is generically decoupled-identifiable at `g0` (with `|E^Δ| = n_B n_C`), then there exists
at least one assignation `σ : UnknownEdge N → B × C` satisfying `(a)`–`(e)`. -/
theorem strong_condition_necessary {N : NetworkTopology V B C} [Fintype B] [Fintype C]
    [Fintype (UnknownEdge N)] (hcard : Fintype.card (UnknownEdge N) = Fintype.card (B × C))
    {g0 : KnownEdge N → ℂ} (hdec : IsGenericallyDecoupledIdentifiable N g0) :
    ∃ σ : UnknownEdge N → B × C, IsStrongAssignation N σ := by
  obtain ⟨σB, hB⟩ := excitation_assignation_necessary hcard hdec
  obtain ⟨σC, hC⟩ := measurement_assignation_necessary hcard hdec
  exact ⟨fun α ↦ (σB α, σC α), hB, hC⟩

/-- Polynomial (Zariski-open) refinement of **Theorem 4.1 (Sufficiency)**:
if there is a *unique* assignation `σ : UnknownEdge N → B × C` satisfying `(a)`–`(e)`, then there
exists a nonzero polynomial `P` in `g0` outside whose zero locus `N` is generically
decoupled-identifiable (witnessed by an explicit nonzero polynomial `Q` in `(x, x')`). -/
theorem strong_condition_sufficient_poly {N : NetworkTopology V B C}
    [Fintype B] [Fintype C] [Fintype (UnknownEdge N)]
    (huniq : ∃! σ : UnknownEdge N → B × C, IsStrongAssignation N σ) :
    ∃ P : MvPolynomial (KnownEdge N) ℂ, P ≠ 0 ∧
      ∀ g0 : KnownEdge N → ℂ, MvPolynomial.eval g0 P ≠ 0 →
        IsGenericallyDecoupledIdentifiable N g0 ∧
          ∃ Q : MvPolynomial (UnknownEdge N ⊕ UnknownEdge N) ℂ, Q ≠ 0 ∧
            ∀ p : (UnknownEdge N ⊕ UnknownEdge N) → ℂ, MvPolynomial.eval p Q ≠ 0 →
              IsWellPosed (N.networkMatrix g0 (p ∘ Sum.inl)) ∧
              IsWellPosed (N.networkMatrix g0 (p ∘ Sum.inr)) ∧
              IsDecoupledIdentifiableAt N (N.networkMatrix g0 (p ∘ Sum.inl))
                (N.networkMatrix g0 (p ∘ Sum.inr)) := by
  classical
  obtain ⟨σ_star, hstrong, hσ_uniq⟩ := huniq
  let σB_star : UnknownEdge N → B := fun α ↦ (σ_star α).1
  let σC_star : UnknownEdge N → C := fun α ↦ (σ_star α).2
  let σ₀ : UnknownEdge N ≃ B × C := refEquivOfBalancedFirst hstrong.1.1
  obtain ⟨QB, hQB_ne, hQB⟩ := exists_poly_ne_zero_excitation_term hstrong.1
  obtain ⟨QC, hQC_ne, hQC⟩ := exists_poly_ne_zero_measurement_term hstrong.2
  refine poly_known_genericallyDecoupledIdentifiable_of_poly_ne_zero σ₀ (QB * QC)
    (mul_ne_zero hQB_ne hQC_ne) fun g0 p hQp ↦ ?_
  rw [map_mul] at hQp
  obtain ⟨hwp1, hwp2, hB1, hB2⟩ := hQB g0 p (left_ne_zero_of_mul hQp)
  obtain ⟨_, _, hC1, hC2⟩ := hQC g0 p (right_ne_zero_of_mul hQp)
  refine ⟨hwp1, hwp2, ?_⟩
  let sB_star : {σB : UnknownEdge N → B // IsBalancedFirst (C := C) σB} := ⟨σB_star, hstrong.1.1⟩
  let sC_star : {σC : UnknownEdge N → C // IsBalancedSecond (B := B) σC} := ⟨σC_star, hstrong.2.1⟩
  let τB : {σB : UnknownEdge N → B // IsBalancedFirst (C := C) σB} → ℂ := fun s ↦
    (Equiv.Perm.sign (σ₀.trans (refEquivOfBalancedFirst s.2).symm) : ℂ) *
      (∏ α : UnknownEdge N,
        transferMatrix (N.networkMatrix g0 (p ∘ Sum.inr)) α.1.1 (N.excNode (s.1 α))) *
      ∏ b : B, (fiberMeasTransferSubmatrix N
        (N.networkMatrix g0 (p ∘ Sum.inl)) s.2 b).det
  let τC : {σC : UnknownEdge N → C // IsBalancedSecond (B := B) σC} → ℂ := fun s ↦
    (Equiv.Perm.sign (σ₀.trans (refEquivOfBalancedSecond s.2).symm) : ℂ) *
      (∏ α : UnknownEdge N,
        transferMatrix (N.networkMatrix g0 (p ∘ Sum.inl)) (N.measNode (s.1 α)) α.1.2) *
      ∏ c : C, (fiberExcTransferSubmatrix N
        (N.networkMatrix g0 (p ∘ Sum.inr)) s.2 c).det
  have hτB_zero : ∀ s, s ≠ sB_star → τB s = 0 := by
    intro s hne
    have hnot_val : ¬ IsValidExcitationAssignation N s.1 := fun hv ↦
      hne (Subtype.ext (congrArg (fun f : UnknownEdge N → B × C ↦ fun α ↦ (f α).1)
        (hσ_uniq (fun α ↦ (s.1 α, σC_star α)) ⟨hv, hstrong.2⟩)))
    dsimp only [τB]
    rw [mul_assoc, excitation_term_eq_zero_of_not_valid hwp1 hwp2
      (networkMatrix_isSupportedOn N g0 _) (networkMatrix_isSupportedOn N g0 _) s.2 hnot_val,
      mul_zero]
  have hτC_zero : ∀ s, s ≠ sC_star → τC s = 0 := by
    intro s hne
    have hnot_val : ¬ IsValidMeasurementAssignation N s.1 := fun hv ↦
      hne (Subtype.ext (congrArg (fun f : UnknownEdge N → B × C ↦ fun α ↦ (f α).2)
        (hσ_uniq (fun α ↦ (σB_star α, s.1 α)) ⟨hstrong.1, hv⟩)))
    dsimp only [τC]
    rw [mul_assoc, measurement_term_eq_zero_of_not_valid hwp1 hwp2
      (networkMatrix_isSupportedOn N g0 _) (networkMatrix_isSupportedOn N g0 _) s.2 hnot_val,
      mul_zero]
  have hdetB : (decoupledSquareMatrix N σ₀ (N.networkMatrix g0 (p ∘ Sum.inl))
      (N.networkMatrix g0 (p ∘ Sum.inr))).det = τB sB_star := by
    rw [det_decoupledSquareMatrix_eq_sum_excitation]
    exact Finset.sum_eq_single sB_star (fun s _ hne ↦ hτB_zero s hne)
      (fun h ↦ (h (Finset.mem_univ sB_star)).elim)
  have hdetC : (decoupledSquareMatrix N σ₀ (N.networkMatrix g0 (p ∘ Sum.inl))
      (N.networkMatrix g0 (p ∘ Sum.inr))).det = τC sC_star := by
    rw [det_decoupledSquareMatrix_eq_sum_measurement]
    exact Finset.sum_eq_single sC_star (fun s _ hne ↦ hτC_zero s hne)
      (fun h ↦ (h (Finset.mem_univ sC_star)).elim)
  have hsq : (decoupledSquareMatrix N σ₀ (N.networkMatrix g0 (p ∘ Sum.inl))
      (N.networkMatrix g0 (p ∘ Sum.inr))).det ^ 2 = τB sB_star * τC sC_star := by
    rw [sq]
    exact congrArg₂ (· * ·) hdetB hdetC
  have hsq_ne : (decoupledSquareMatrix N σ₀ (N.networkMatrix g0 (p ∘ Sum.inl))
      (N.networkMatrix g0 (p ∘ Sum.inr))).det ^ 2 ≠ 0 := by
    rw [hsq]
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (by simp) hB1) hB2)
      (mul_ne_zero (mul_ne_zero (by simp) hC1) hC2)
  exact pow_ne_zero_iff (by decide) |>.mp hsq_ne

/-- **Theorem 4.1 (Sufficiency)**:
If there is a *unique* assignation `σ : UnknownEdge N → B × C` satisfying `(a)`–`(e)`, then for
almost all known edge weights `g0`, `N` is generically decoupled-identifiable. -/
theorem strong_condition_sufficient_generic_known {N : NetworkTopology V B C}
    [Fintype B] [Fintype C] [Fintype (KnownEdge N)] [Fintype (UnknownEdge N)]
    (huniq : ∃! σ : UnknownEdge N → B × C, IsStrongAssignation N σ) :
    AlmostAllOn fun g0 : KnownEdge N → ℂ ↦ IsGenericallyDecoupledIdentifiable N g0 := by
  obtain ⟨P, hP_ne, hP⟩ := strong_condition_sufficient_poly huniq
  exact almostAllOn_of_mvPolynomial_ne_zero P hP_ne fun g0 hg0 ↦ (hP g0 hg0).1

end Theorem41

end Papers.arxiv_2110_00126
