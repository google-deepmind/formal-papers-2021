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

public import Mathlib.LinearAlgebra.Matrix.Vec
public import Papers.arxiv_2110_00126.Identifiability
public import Papers.arxiv_2110_00126.Network

import PaperLib.AlgebraicGeometry.Variety.ComplexRationalFiber
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Topology.Algebra.Monoid
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Algebraic Rank Characterization of Local Network Identifiability

Formalization of Section 2.1 (Equations `(4)`–`(6)` and Proposition 2.1) of Antoine Legat and
Julien M. Hendrickx, *Path-Based Conditions for Local Network Identifiability -- Full Version*
(`arXiv:2110.00126v1`, 2021-09-30).

## Main declarations

- **Unknown-edge selector & identifiability matrix (`Eqs. (4)–(5)`)**:
  `Papers.arxiv_2110_00126.unknownEdgeSelector`,
  `Papers.arxiv_2110_00126.unknownEdgeSelector_mulVec`,
  `Papers.arxiv_2110_00126.identifiabilityMatrix`,
  `Papers.arxiv_2110_00126.identifiabilityMatrix_mulVec`,
  `Papers.arxiv_2110_00126.identifiabilityMatrix_apply`.
- **Algebraic rank condition (`Eq. (6)`)**:
  `Papers.arxiv_2110_00126.identifiabilityMatrix_rank_eq_card_iff`,
  `Papers.arxiv_2110_00126.identifiabilityMatrix_rank_eq_card_iff_unknown_vec`.
- **Generic rank dichotomy (`Proposition II.1`)**:
  `Papers.arxiv_2110_00126.exists_poly_ne_zero_fullRank_and_isLocallyIdentifiableAt`,
  `Papers.arxiv_2110_00126.isGenericallyLocallyIdentifiable_of_exists_fullRank`,
  `Papers.arxiv_2110_00126.not_isLocallyIdentifiableAt_of_forall_rank_lt`,
  `Papers.arxiv_2110_00126.network_identif_rank_dichotomy`,
  `Papers.arxiv_2110_00126.network_identif_rank_poly_dichotomy`,
  `Papers.arxiv_2110_00126.isGenericallyLocallyIdentifiable_iff_almostAllOn_fullRank`,
  `Papers.arxiv_2110_00126.isGenericallyLocallyIdentifiable_iff_exists_poly_ne_zero_fullRank`,
  `Papers.arxiv_2110_00126.isGenericProperty_isLocallyIdentifiableAt`.

## Source correspondence

- `2-local-identif.tex`: Equations `(4)`–`(5)`: `identifiabilityMatrix`, `unknownEdgeSelector`.
  Proposition II.1 (Eq. `(6)`): `identifiabilityMatrix_rank_eq_card_iff`,
  `network_identif_rank_dichotomy`, `isGenericallyLocallyIdentifiable_iff_almostAllOn_fullRank`.

## Implementation notes

None.
-/

public section

namespace Papers.arxiv_2110_00126

open Complex Matrix MeasureTheory MvPolynomial
open scoped Kronecker

/-! ### 1. Unknown-edge selector `I_{G^Δ}` and identifiability matrix `K(G)` -/

section IdentifiabilityMatrix

variable {V B C : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
/-- Selection matrix `I_{G^Δ} ∈ ℂ^{(V × V) × E^Δ}` (`Eq. (5)`) whose column `α` is
`Matrix.vec (unknownMatrix N (Pi.single α 1))`. -/
@[expose] noncomputable def unknownEdgeSelector (N : NetworkTopology V B C) :
    Matrix (V × V) (UnknownEdge N) ℂ := by
  classical
  exact Matrix.of fun p α ↦ Matrix.vec (unknownMatrix N (Pi.single α 1)) p

omit [Fintype V] in
lemma unknownEdgeSelector_def (N : NetworkTopology V B C) :
    unknownEdgeSelector N = by
      classical exact Matrix.of fun p α ↦ Matrix.vec (unknownMatrix N (Pi.single α 1)) p := rfl

omit [Fintype V] in
@[simp] theorem unknownEdgeSelector_apply (N : NetworkTopology V B C) (p : V × V)
    (α : UnknownEdge N) :
    unknownEdgeSelector N p α =
      by classical exact Matrix.vec (unknownMatrix N (Pi.single α 1)) p := by
  classical
  rw [unknownEdgeSelector_def N]
  rfl

omit [Fintype V] in
/-- Multiplying `unknownEdgeSelector N` by a vector `δ : UnknownEdge N → ℂ` yields
`Matrix.vec (unknownMatrix N δ)`. -/
@[simp] theorem unknownEdgeSelector_mulVec (N : NetworkTopology V B C)
    [Fintype (UnknownEdge N)] (δ : UnknownEdge N → ℂ) :
    unknownEdgeSelector N *ᵥ δ = Matrix.vec (unknownMatrix N δ) := by
  classical
  ext ⟨j, i⟩
  rw [Matrix.mulVec, dotProduct]
  change ∑ α : UnknownEdge N, unknownEdgeSelector N (j, i) α * δ α = unknownMatrix N δ i j
  by_cases hadj : N.unknownEdges.Adj j i
  · rw [unknownMatrix_apply_of_adj δ hadj]
    refine (Finset.sum_eq_single ⟨(j, i), hadj⟩ ?_ ?_).trans ?_
    · intro α _ hα
      have h0 : unknownMatrix N (Pi.single α 1) i j = 0 := by
        rw [unknownMatrix_apply_of_adj _ hadj]
        exact Pi.single_eq_of_ne hα.symm _
      simp [unknownEdgeSelector_apply, Matrix.vec, h0]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · have h1 : unknownMatrix N (Pi.single (⟨(j, i), hadj⟩ : UnknownEdge N) 1) i j = 1 := by
        rw [unknownMatrix_apply_of_adj _ hadj, Pi.single_eq_same]
      simp [unknownEdgeSelector_apply, Matrix.vec, h1]
  · rw [unknownMatrix_apply_of_not_adj δ hadj]
    refine Finset.sum_eq_zero fun α _ ↦ ?_
    have h0 : unknownMatrix N (Pi.single α 1) i j = 0 :=
      unknownMatrix_apply_of_not_adj _ hadj
    simp [unknownEdgeSelector_apply, Matrix.vec, h0]

/-- Identifiability Jacobian matrix `K(G) = (Bᵀ T(G)ᵀ ⊗ C T(G)) I_{G^Δ}` (`Eq. (4)`). -/
@[expose] noncomputable def identifiabilityMatrix (N : NetworkTopology V B C)
    (G : Matrix V V ℂ) : Matrix (B × C) (UnknownEdge N) ℂ :=
  (((excitationMatrix N)ᵀ * (transferMatrix G)ᵀ) ⊗ₖ
    (measurementMatrix N * transferMatrix G)) * unknownEdgeSelector N

lemma identifiabilityMatrix_def (N : NetworkTopology V B C) (G : Matrix V V ℂ) :
    identifiabilityMatrix N G =
      (((excitationMatrix N)ᵀ * (transferMatrix G)ᵀ) ⊗ₖ
        (measurementMatrix N * transferMatrix G)) * unknownEdgeSelector N := rfl

/-- Action of `K(G)` on an unknown-edge perturbation vector `δ : UnknownEdge N → ℂ`. -/
theorem identifiabilityMatrix_mulVec (N : NetworkTopology V B C) [Fintype (UnknownEdge N)]
    (G : Matrix V V ℂ) (δ : UnknownEdge N → ℂ) :
    identifiabilityMatrix N G *ᵥ δ =
      Matrix.vec (measurementMatrix N * transferMatrix G *
        unknownMatrix N δ * transferMatrix G * excitationMatrix N) := by
  rw [identifiabilityMatrix_def N G, ← Matrix.mulVec_mulVec, unknownEdgeSelector_mulVec,
    Matrix.kronecker_mulVec_vec, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_transpose]
  simp only [Matrix.mul_assoc]

/-- Entrywise formula for `K(G)` at row `(b, c)` and unknown edge `α = (j, i)`:
`K(G)_{(b, c), α} = T(G)_{j, excNode b} * T(G)_{measNode c, i}`. -/
@[simp] theorem identifiabilityMatrix_apply (N : NetworkTopology V B C)
    (G : Matrix V V ℂ) (b : B) (c : C) (α : UnknownEdge N) :
    identifiabilityMatrix N G (b, c) α =
      transferMatrix G α.1.1 (N.excNode b) * transferMatrix G (N.measNode c) α.1.2 := by
  classical
  have hcol : identifiabilityMatrix N G (b, c) α =
      (identifiabilityMatrix N G *ᵥ Pi.single α 1) (b, c) := by
    simp [Matrix.mulVec_single]
  rw [hcol, identifiabilityMatrix_mulVec]
  change (measurementMatrix N * transferMatrix G * unknownMatrix N (Pi.single α 1) *
    transferMatrix G * excitationMatrix N) c b = _
  simp only [Matrix.mul_apply, measurementMatrix_apply, excitationMatrix_apply]
  have hL : ∀ u : V, (∑ x : V, (if x = N.measNode c then (1 : ℂ) else 0) * transferMatrix G x u) =
      transferMatrix G (N.measNode c) u := fun u ↦ by
    refine (Finset.sum_eq_single (N.measNode c) ?_ ?_).trans (by simp)
    · intro x _ hx; simp [hx]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  simp only [hL]
  have hR : (∑ x : V, (∑ x_1 : V, (∑ x_2 : V, transferMatrix G (N.measNode c) x_2 *
      unknownMatrix N (Pi.single α 1) x_2 x_1) * transferMatrix G x_1 x) *
      if x = N.excNode b then (1 : ℂ) else 0) =
      ∑ u : V, (∑ w : V, transferMatrix G (N.measNode c) w *
        unknownMatrix N (Pi.single α 1) w u) * transferMatrix G u (N.excNode b) := by
    refine (Finset.sum_eq_single (N.excNode b) ?_ ?_).trans (by simp)
    · intro x _ hx; simp [hx]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hmid : (∑ u : V, (∑ w : V, transferMatrix G (N.measNode c) w *
      unknownMatrix N (Pi.single α 1) w u) * transferMatrix G u (N.excNode b)) =
      transferMatrix G (N.measNode c) α.1.2 * transferMatrix G α.1.1 (N.excNode b) := by
    refine (Finset.sum_eq_single α.1.1 ?_ ?_).trans ?_
    · intro u _ hu
      have hzero : (∑ w : V, transferMatrix G (N.measNode c) w *
          unknownMatrix N (Pi.single α 1) w u) = 0 := by
        refine Finset.sum_eq_zero fun w _ ↦ ?_
        by_cases hadj : N.unknownEdges.Adj u w
        · have hne : (⟨(u, w), hadj⟩ : UnknownEdge N) ≠ α := by
            intro heq; exact hu (congrArg (fun e : UnknownEdge N ↦ e.1.1) heq)
          rw [unknownMatrix_apply_of_adj _ hadj, Pi.single_eq_of_ne hne, mul_zero]
        · rw [unknownMatrix_apply_of_not_adj _ hadj, mul_zero]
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
            rw [unknownMatrix_apply_of_adj _ hadj, Pi.single_eq_of_ne hne, mul_zero]
          · rw [unknownMatrix_apply_of_not_adj _ hadj, mul_zero]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · rw [unknownMatrix_apply_of_adj _ α.2, Pi.single_eq_same, mul_one]
      rw [hinner]
  rw [hR, hmid, mul_comm]

/-- `K(G)` has full column rank `Fintype.card (UnknownEdge N)` iff `C T(G) G^Δ(δ) T(G) B = 0`
implies `δ = 0`. -/
theorem identifiabilityMatrix_rank_eq_card_iff_unknown_vec
    (N : NetworkTopology V B C) [Fintype (UnknownEdge N)] (G : Matrix V V ℂ) :
    (identifiabilityMatrix N G).rank = Fintype.card (UnknownEdge N) ↔
      ∀ δ : UnknownEdge N → ℂ,
        measurementMatrix N * transferMatrix G * unknownMatrix N δ *
          transferMatrix G * excitationMatrix N = 0 → δ = 0 := by
  rw [Matrix.rank_eq_card_iff_mulVec_injective]
  constructor
  · intro hinj δ hzero
    apply hinj
    rw [identifiabilityMatrix_mulVec, hzero, Matrix.vec_zero, Matrix.mulVec_zero]
  · intro hzero δ₁ δ₂ heq
    rw [← sub_eq_zero]
    apply hzero
    have hvec : Matrix.vec (measurementMatrix N * transferMatrix G *
        unknownMatrix N (δ₁ - δ₂) * transferMatrix G * excitationMatrix N) = 0 := by
      rw [← identifiabilityMatrix_mulVec, Matrix.mulVec_sub, sub_eq_zero]
      exact heq
    ext j i
    have hij := congrFun hvec (i, j)
    simpa [Matrix.vec, unknownMatrix_sub] using hij

/-- **Algebraic rank condition (`Eq. (6)` in Proposition 2.1)**:
`K(G)` has full column rank `|E^Δ|` if and only if for every `Δ` supported on `E^Δ`,
`C T(G) Δ T(G) B = 0 → Δ = 0`. -/
theorem identifiabilityMatrix_rank_eq_card_iff
    (N : NetworkTopology V B C) [Fintype (UnknownEdge N)] (G : Matrix V V ℂ) :
    (identifiabilityMatrix N G).rank = Fintype.card (UnknownEdge N) ↔
      ∀ Δ : Matrix V V ℂ, IsSupportedOn N.unknownEdges Δ →
        measurementMatrix N * transferMatrix G * Δ * transferMatrix G *
          excitationMatrix N = 0 → Δ = 0 := by
  rw [identifiabilityMatrix_rank_eq_card_iff_unknown_vec]
  constructor
  · intro hvec Δ hsupp hcl
    obtain ⟨δ, rfl⟩ := exists_edgeMatrix_eq_of_isSupportedOn hsupp
    rw [← unknownMatrix_def] at hcl ⊢
    rw [hvec δ hcl, unknownMatrix_zero]
  · intro hmat δ hcl
    exact (unknownMatrix_injective N)
      ((hmat (unknownMatrix N δ) (unknownMatrix_isSupportedOn N δ) hcl).trans
        (unknownMatrix_zero N).symm)

end IdentifiabilityMatrix

/-! ### 2. Polynomial adjugate identities and Proposition 2.1 dichotomy -/

section Proposition21

variable {V B C : Type*} [Fintype V] [DecidableEq V]

private noncomputable def resolventPolyMatrix (N : NetworkTopology V B C)
    (g0 : KnownEdge N → ℂ) : Matrix V V (MvPolynomial (UnknownEdge N) ℂ) := by
  classical
  exact 1 - Matrix.of fun i j ↦
    if hk : N.knownEdges.Adj j i then MvPolynomial.C (g0 ⟨(j, i), hk⟩)
    else if hu : N.unknownEdges.Adj j i then MvPolynomial.X ⟨(j, i), hu⟩
    else 0

omit [Fintype V] in
private lemma map_eval_resolventPolyMatrix (N : NetworkTopology V B C) (g0 : KnownEdge N → ℂ)
    (x : UnknownEdge N → ℂ) :
    (resolventPolyMatrix N g0).map (MvPolynomial.eval x) = 1 - N.networkMatrix g0 x := by
  classical
  ext i j
  simp only [Matrix.map_apply, resolventPolyMatrix, Matrix.sub_apply, Matrix.one_apply,
    Matrix.of_apply]
  by_cases hk : N.knownEdges.Adj j i
  · simp [hk]
  · by_cases hu : N.unknownEdges.Adj j i
    · simp [hk, hu]
    · have hnt : ¬ N.totalDigraph.Adj j i := fun h ↦
        (N.totalDigraph_adj j i).mp h |>.elim hk hu
      simp [hk, hu, networkMatrix_apply_of_not_totalAdj g0 x hnt]

private noncomputable def detPoly (N : NetworkTopology V B C) (g0 : KnownEdge N → ℂ) :
    MvPolynomial (UnknownEdge N) ℂ :=
  (resolventPolyMatrix N g0).det

private lemma eval_detPoly (N : NetworkTopology V B C) (g0 : KnownEdge N → ℂ)
    (x : UnknownEdge N → ℂ) :
    MvPolynomial.eval x (detPoly N g0) = (1 - N.networkMatrix g0 x).det := by
  rw [detPoly, RingHom.map_det, RingHom.mapMatrix_apply, map_eval_resolventPolyMatrix]

private noncomputable def adjPolyMatrix (N : NetworkTopology V B C) (g0 : KnownEdge N → ℂ) :
    Matrix V V (MvPolynomial (UnknownEdge N) ℂ) :=
  (resolventPolyMatrix N g0).adjugate

private lemma eval_adjPolyMatrix_entry (N : NetworkTopology V B C) (g0 : KnownEdge N → ℂ)
    (x : UnknownEdge N → ℂ) (i j : V) :
    MvPolynomial.eval x (adjPolyMatrix N g0 i j) = (1 - N.networkMatrix g0 x).adjugate i j := by
  have h := congrFun (congrFun (RingHom.map_adjugate (MvPolynomial.eval x)
    (resolventPolyMatrix N g0)) i) j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, map_eval_resolventPolyMatrix] at h
  exact h

private lemma transferMatrix_eq_inv_det_smul_adj (N : NetworkTopology V B C)
    (g0 : KnownEdge N → ℂ) (x : UnknownEdge N → ℂ) :
    transferMatrix (N.networkMatrix g0 x) =
      (MvPolynomial.eval x (detPoly N g0))⁻¹ •
        ((adjPolyMatrix N g0).map (MvPolynomial.eval x)) := by
  rw [transferMatrix_def, Matrix.inv_def, eval_detPoly, Ring.inverse_eq_inv']
  ext i j
  simp [Matrix.smul_apply, eval_adjPolyMatrix_entry, smul_eq_mul]

private noncomputable def closedLoopNumPoly (N : NetworkTopology V B C)
    (g0 : KnownEdge N → ℂ) (p : B × C) : MvPolynomial (UnknownEdge N) ℂ :=
  adjPolyMatrix N g0 (N.measNode p.2) (N.excNode p.1)

private lemma closedLoopMatrix_eq_eval_div (N : NetworkTopology V B C) (g0 : KnownEdge N → ℂ)
    (x : UnknownEdge N → ℂ) (b : B) (c : C) :
    closedLoopMatrix N (N.networkMatrix g0 x) c b =
      MvPolynomial.eval x (closedLoopNumPoly N g0 (b, c)) /
        MvPolynomial.eval x (detPoly N g0) := by
  have hcl : closedLoopMatrix N (N.networkMatrix g0 x) c b =
      transferMatrix (N.networkMatrix g0 x) (N.measNode c) (N.excNode b) := by
    simp only [closedLoopMatrix_def, Matrix.mul_apply, measurementMatrix_apply,
      excitationMatrix_apply]
    have hL : ∀ u : V, (∑ w : V, (if w = N.measNode c then (1 : ℂ) else 0) *
        transferMatrix (N.networkMatrix g0 x) w u) =
        transferMatrix (N.networkMatrix g0 x) (N.measNode c) u := fun u ↦ by
      refine (Finset.sum_eq_single (N.measNode c) ?_ ?_).trans (by simp)
      · intro w _ hw; simp [hw]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    simp_rw [hL]
    refine (Finset.sum_eq_single (N.excNode b) ?_ ?_).trans (by simp)
    · intro u _ hu; simp [hu]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [hcl, transferMatrix_eq_inv_det_smul_adj]
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, closedLoopNumPoly, div_eq_mul_inv,
    mul_comm]

omit [Fintype V] in
private lemma pderiv_resolventPolyMatrix_apply (N : NetworkTopology V B C) (g0 : KnownEdge N → ℂ)
    (α : UnknownEdge N) (i j : V) :
    MvPolynomial.pderiv α (resolventPolyMatrix N g0 i j) =
      if i = α.1.2 ∧ j = α.1.1 then -1 else 0 := by
  classical
  simp only [resolventPolyMatrix, Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply, map_sub]
  have hone : MvPolynomial.pderiv α (if i = j then (1 : MvPolynomial (UnknownEdge N) ℂ) else 0) =
      0 := by
    split_ifs <;> simp
  rw [hone, zero_sub]
  by_cases hk : N.knownEdges.Adj j i
  · simp only [hk, ↓reduceDIte, MvPolynomial.pderiv_C, neg_zero]
    split_ifs with hp
    · exfalso
      apply not_unknownEdges_adj_of_knownEdges_adj hk
      rw [hp.1, hp.2]
      exact α.2
    · rfl
  · by_cases hu : N.unknownEdges.Adj j i
    · simp only [hk, hu, ↓reduceDIte]
      split_ifs with hp
      · have heq : (⟨(j, i), hu⟩ : UnknownEdge N) = α := by
          ext <;> simp [hp.1, hp.2]
        subst heq
        simp
      · have hne : (⟨(j, i), hu⟩ : UnknownEdge N) ≠ α := by
          intro heq
          apply hp
          exact ⟨congrArg (fun e : UnknownEdge N ↦ e.1.2) heq,
            congrArg (fun e : UnknownEdge N ↦ e.1.1) heq⟩
        simp [MvPolynomial.pderiv_X_of_ne hne]
    · simp only [hk, hu, ↓reduceDIte, map_zero, neg_zero]
      split_ifs with hp
      · exfalso
        apply hu
        rw [hp.1, hp.2]
        exact α.2
      · rfl

private lemma adjPolyMatrix_pderiv_identity (N : NetworkTopology V B C) (g0 : KnownEdge N → ℂ)
    (α : UnknownEdge N) (u v : V) :
    detPoly N g0 * MvPolynomial.pderiv α (adjPolyMatrix N g0 u v) -
        adjPolyMatrix N g0 u v * MvPolynomial.pderiv α (detPoly N g0) =
      adjPolyMatrix N g0 u α.1.2 * adjPolyMatrix N g0 α.1.1 v := by
  let A := resolventPolyMatrix N g0
  let B := adjPolyMatrix N g0
  let d := detPoly N g0
  have hAB : A * B = d • (1 : Matrix V V (MvPolynomial (UnknownEdge N) ℂ)) :=
    Matrix.mul_adjugate A
  have hBA : B * A = d • (1 : Matrix V V (MvPolynomial (UnknownEdge N) ℂ)) :=
    Matrix.adjugate_mul A
  have hpderiv_prod : ∀ i j : V,
      ∑ k : V, (MvPolynomial.pderiv α (A i k) * B k j + A i k * MvPolynomial.pderiv α (B k j)) =
        if i = j then MvPolynomial.pderiv α d else 0 := by
    intro i j
    have hij := congrFun (congrFun hAB i) j
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero] at hij
    have hp := congrArg (MvPolynomial.pderiv α) hij
    rw [map_sum] at hp
    have hsplit : (if i = j then MvPolynomial.pderiv α d else 0) =
        MvPolynomial.pderiv α (if i = j then d else 0) := by
      split_ifs <;> simp
    rw [hsplit, ← hp]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [MvPolynomial.pderiv_mul]
  have hsum1 : ∑ i : V, B u i *
      (∑ k : V, (MvPolynomial.pderiv α (A i k) * B k v + A i k * MvPolynomial.pderiv α (B k v))) =
      B u v * MvPolynomial.pderiv α d := by
    simp_rw [hpderiv_prod, mul_ite, mul_zero]
    refine (Finset.sum_eq_single v ?_ ?_).trans (by simp)
    · intro i _ hi; simp [hi]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hsum2 : ∑ i : V, B u i *
      (∑ k : V, (MvPolynomial.pderiv α (A i k) * B k v + A i k * MvPolynomial.pderiv α (B k v))) =
      -(B u α.1.2 * B α.1.1 v) + d * MvPolynomial.pderiv α (B u v) := by
    simp_rw [Finset.mul_sum, mul_add, Finset.sum_add_distrib]
    congr 1
    · dsimp only [A]
      simp only [pderiv_resolventPolyMatrix_apply]
      have hinner : ∀ i : V, (∑ k : V, B u i * ((if i = α.1.2 ∧ k = α.1.1 then -1 else 0) *
          B k v)) = if i = α.1.2 then -(B u α.1.2 * B α.1.1 v) else 0 := by
        intro i
        by_cases hi : i = α.1.2
        · subst hi
          refine (Finset.sum_eq_single α.1.1 ?_ ?_).trans (by simp)
          · intro k _ hk; simp [hk]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · simp only [hi, false_and, ↓reduceIte, zero_mul, mul_zero, Finset.sum_const_zero]
      simp_rw [hinner]
      refine (Finset.sum_eq_single α.1.2 ?_ ?_).trans (by simp)
      · intro i _ hi; simp [hi]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · rw [Finset.sum_comm]
      have hinner : ∀ k : V, (∑ i : V, B u i * (A i k * MvPolynomial.pderiv α (B k v))) =
          if u = k then d * MvPolynomial.pderiv α (B k v) else 0 := by
        intro k
        have hBAuk := congrFun (congrFun hBA u) k
        simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite,
          mul_one, mul_zero] at hBAuk
        calc (∑ i : V, B u i * (A i k * MvPolynomial.pderiv α (B k v)))
            = (∑ i : V, B u i * A i k) * MvPolynomial.pderiv α (B k v) := by
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ by ring
          _ = (if u = k then d else 0) * MvPolynomial.pderiv α (B k v) := by rw [hBAuk]
          _ = if u = k then d * MvPolynomial.pderiv α (B k v) else 0 := by split_ifs <;> simp
      simp_rw [hinner]
      refine (Finset.sum_eq_single u ?_ ?_).trans (by simp)
      · intro k _ hk; simp [Ne.symm hk]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have heq := hsum1.symm.trans hsum2
  linear_combination -heq

private lemma rationalNumJacobiAt_closedLoop_apply (N : NetworkTopology V B C)
    (g0 : KnownEdge N → ℂ) (x : UnknownEdge N → ℂ)
    (hdet : MvPolynomial.eval x (detPoly N g0) ≠ 0) (b : B) (c : C) (α : UnknownEdge N) :
    rationalNumJacobiAt (closedLoopNumPoly N g0) (detPoly N g0) x (b, c) α =
      (MvPolynomial.eval x (detPoly N g0)) ^ 2 *
        identifiabilityMatrix N (N.networkMatrix g0 x) (b, c) α := by
  have hid : MvPolynomial.eval x (detPoly N g0) *
      MvPolynomial.eval x
        (MvPolynomial.pderiv α (adjPolyMatrix N g0 (N.measNode c) (N.excNode b))) -
      MvPolynomial.eval x (adjPolyMatrix N g0 (N.measNode c) (N.excNode b)) *
        MvPolynomial.eval x (MvPolynomial.pderiv α (detPoly N g0)) =
      MvPolynomial.eval x (adjPolyMatrix N g0 (N.measNode c) α.1.2) *
        MvPolynomial.eval x (adjPolyMatrix N g0 α.1.1 (N.excNode b)) := by
    simpa only [map_sub, map_mul] using
      congrArg (MvPolynomial.eval x)
        (adjPolyMatrix_pderiv_identity N g0 α (N.measNode c) (N.excNode b))
  rw [rationalNumJacobiAt_apply, closedLoopNumPoly, hid, identifiabilityMatrix_apply,
    transferMatrix_eq_inv_det_smul_adj]
  simp only [Matrix.smul_apply, Matrix.map_apply, adjPolyMatrix, smul_eq_mul]
  field_simp [hdet]

private noncomputable def identifiabilityNumPolyMatrix (N : NetworkTopology V B C)
    (g0 : KnownEdge N → ℂ) : Matrix (B × C) (UnknownEdge N) (MvPolynomial (UnknownEdge N) ℂ) :=
  Matrix.of fun p α ↦
    adjPolyMatrix N g0 (N.measNode p.2) α.1.2 * adjPolyMatrix N g0 α.1.1 (N.excNode p.1)

private lemma eval_identifiabilityNumPolyMatrix (N : NetworkTopology V B C)
    (g0 : KnownEdge N → ℂ) (x : UnknownEdge N → ℂ)
    (hdet : MvPolynomial.eval x (detPoly N g0) ≠ 0) :
    (identifiabilityNumPolyMatrix N g0).map (MvPolynomial.eval x) =
      (MvPolynomial.eval x (detPoly N g0)) ^ 2 •
        identifiabilityMatrix N (N.networkMatrix g0 x) := by
  ext ⟨b, c⟩ α
  simp only [Matrix.map_apply, identifiabilityNumPolyMatrix, Matrix.of_apply, map_mul,
    Matrix.smul_apply, identifiabilityMatrix_apply, transferMatrix_eq_inv_det_smul_adj,
    adjPolyMatrix, smul_eq_mul]
  field_simp [hdet]

private lemma isLocallyIdentifiableAt_of_fullRank [Finite B] [Finite C]
    {N : NetworkTopology V B C} [Fintype (UnknownEdge N)] {g0 : KnownEdge N → ℂ}
    {x : UnknownEdge N → ℂ} (hwp : IsWellPosed (N.networkMatrix g0 x))
    (hrk : (identifiabilityMatrix N (N.networkMatrix g0 x)).rank =
      Fintype.card (UnknownEdge N)) :
    IsLocallyIdentifiableAt N (N.networkMatrix g0 x) := by
  classical
  open scoped Matrix.Norms.Frobenius in
  cases nonempty_fintype B
  cases nonempty_fintype C
  set G := N.networkMatrix g0 x
  have hinj : Function.Injective (identifiabilityMatrix N G).mulVec :=
    (Matrix.rank_eq_card_iff_mulVec_injective (identifiabilityMatrix N G)).1 hrk
  have hker : ∀ δ : UnknownEdge N → ℂ, identifiabilityMatrix N G *ᵥ δ = 0 → δ = 0 := fun δ h0 ↦
    hinj (h0.trans (Matrix.mulVec_zero _).symm)
  let L : (UnknownEdge N → ℂ) →ₗ[ℂ] (B × C → ℂ) := (identifiabilityMatrix N G).mulVecLin
  have hL_inj : Function.Injective L := hinj
  have hbound : ∃ c > 0, ∀ δ : UnknownEdge N → ℂ,
      c * (∑ α : UnknownEdge N, ‖δ α‖) ≤ ∑ p : B × C, ‖(identifiabilityMatrix N G *ᵥ δ) p‖ := by
    by_cases hE : IsEmpty (UnknownEdge N)
    · refine ⟨1, zero_lt_one, fun δ ↦ ?_⟩
      simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero]
      exact Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    · rw [not_isEmpty_iff] at hE
      let S : Set (UnknownEdge N → ℂ) := {δ | ∑ α : UnknownEdge N, ‖δ α‖ = 1}
      have hS_compact : IsCompact S := by
        have hcont_l1 : Continuous fun δ : UnknownEdge N → ℂ ↦
            ∑ α : UnknownEdge N, ‖δ α‖ := by
          suffices ∀ s : Finset (UnknownEdge N),
              Continuous fun δ : UnknownEdge N → ℂ ↦ ∑ α ∈ s, ‖δ α‖ from this Finset.univ
          intro s
          induction s using Finset.induction with
          | empty => simpa using continuous_const
          | @insert a s ha ih =>
            simp_rw [Finset.sum_insert ha]
            exact (continuous_norm.comp (continuous_apply a)).add ih
        have hclosed : IsClosed S := isClosed_eq hcont_l1 continuous_const
        have hbdd : Bornology.IsBounded S := by
          rw [isBounded_iff_forall_norm_le]
          refine ⟨1, fun δ hδ ↦ ?_⟩
          rw [pi_norm_le_iff_of_nonneg zero_le_one]
          intro α
          have hle : ‖δ α‖ ≤ ∑ β : UnknownEdge N, ‖δ β‖ :=
            Finset.single_le_sum (fun β _ ↦ norm_nonneg (δ β)) (Finset.mem_univ α)
          exact hle.trans_eq hδ
        exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd
      have hS_ne : S.Nonempty := by
        obtain ⟨α₀⟩ := hE
        refine ⟨Pi.single α₀ 1, ?_⟩
        simp [S, Pi.single_apply, apply_ite]
      have hcont : Continuous fun δ : UnknownEdge N → ℂ ↦
          ∑ p : B × C, ‖(identifiabilityMatrix N G *ᵥ δ) p‖ := by
        suffices ∀ s : Finset (B × C),
            Continuous fun δ : UnknownEdge N → ℂ ↦
              ∑ p ∈ s, ‖(identifiabilityMatrix N G *ᵥ δ) p‖ from this Finset.univ
        intro s
        induction s using Finset.induction with
        | empty => simpa using continuous_const
        | @insert p s hp ih =>
          simp_rw [Finset.sum_insert hp]
          exact (continuous_norm.comp ((continuous_apply p).comp
            (identifiabilityMatrix N G).mulVecLin.toContinuousLinearMap.continuous)).add ih
      obtain ⟨δ₀, hδ₀S, hmin⟩ := hS_compact.exists_isMinOn hS_ne hcont.continuousOn
      have hc_pos : 0 < ∑ p : B × C, ‖(identifiabilityMatrix N G *ᵥ δ₀) p‖ := by
        rw [lt_iff_le_and_ne]
        refine ⟨Finset.sum_nonneg fun _ _ ↦ norm_nonneg _, fun hzero ↦ ?_⟩
        rw [eq_comm, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ norm_nonneg _)] at hzero
        have hvec0 : identifiabilityMatrix N G *ᵥ δ₀ = 0 := by
          ext p; exact norm_eq_zero.mp (hzero p (Finset.mem_univ p))
        have hδ₀0 : δ₀ = 0 := hker δ₀ hvec0
        have h1 : (0 : ℝ) = 1 := by simp [S, hδ₀0] at hδ₀S
        exact zero_ne_one h1
      refine ⟨∑ p : B × C, ‖(identifiabilityMatrix N G *ᵥ δ₀) p‖, hc_pos, fun δ ↦ ?_⟩
      by_cases hδ0 : δ = 0
      · simp [hδ0]
      · set s := ∑ α : UnknownEdge N, ‖δ α‖
        have hs_pos : 0 < s := by
          rw [lt_iff_le_and_ne]
          refine ⟨Finset.sum_nonneg fun _ _ ↦ norm_nonneg _, fun h0 ↦ hδ0 ?_⟩
          rw [eq_comm, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ norm_nonneg _)] at h0
          ext α; exact norm_eq_zero.mp (h0 α (Finset.mem_univ α))
        let u : UnknownEdge N → ℂ := ((s : ℂ)⁻¹) • δ
        have huS : u ∈ S := by
          simp only [S, Set.mem_ofPred_eq, u, Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv,
            Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs_pos, ← Finset.mul_sum]
          exact inv_mul_cancel₀ hs_pos.ne'
        have hmul_u : identifiabilityMatrix N G *ᵥ u =
            ((s : ℂ)⁻¹) • (identifiabilityMatrix N G *ᵥ δ) := by
          ext p
          simp [u, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
            mul_left_comm]
        have hle := hmin huS
        dsimp only [Set.mem_ofPred_eq] at hle
        rw [hmul_u] at hle
        simp only [Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos hs_pos, ← Finset.mul_sum] at hle
        rw [mul_comm]
        exact (le_inv_mul_iff₀ hs_pos).mp hle
  obtain ⟨c, hc_pos, hc_bound⟩ := hbound
  let M : ℝ := ∑ p : B × C, ∑ u : V, ∑ w : V,
    ‖transferMatrix G u (N.excNode p.1)‖ + 1
  have hM_pos : 0 < M := by positivity
  have hcont_entry : ∀ i j : V,
      ContinuousAt (fun Gtilde : Matrix V V ℂ ↦ transferMatrix Gtilde i j) G := by
    intro i j
    have hdet_ne : (1 - G).det ≠ 0 := (isWellPosed_iff G).1 hwp
    have hdet_cont : ContinuousAt (fun Gtilde : Matrix V V ℂ ↦ (1 - Gtilde).det) G :=
      ((continuous_const.sub continuous_id).matrix_det).continuousAt
    have hadj_cont : ContinuousAt (fun Gtilde : Matrix V V ℂ ↦ (1 - Gtilde).adjugate i j) G := by
      have hadj_mat : Continuous fun Gtilde : Matrix V V ℂ ↦ (1 - Gtilde).adjugate :=
        (continuous_const.sub continuous_id).matrix_adjugate
      exact ((continuous_apply j).comp ((continuous_apply i).comp hadj_mat)).continuousAt
    have heq : (fun Gtilde : Matrix V V ℂ ↦ transferMatrix Gtilde i j) =
        fun Gtilde : Matrix V V ℂ ↦ (1 - Gtilde).det⁻¹ * (1 - Gtilde).adjugate i j := by
      ext Gtilde
      rw [transferMatrix_def, Matrix.inv_def, Ring.inverse_eq_inv']
      simp [Matrix.smul_apply, smul_eq_mul]
    rw [heq]
    exact (hdet_cont.inv₀ hdet_ne).mul hadj_cont
  have hball : ∃ r > 0, ∀ Gtilde : Matrix V V ℂ, (∀ i j, ‖Gtilde i j - G i j‖ < r) →
      IsWellPosed Gtilde ∧
        ∀ p : B × C, ∀ w : V,
          ‖(measurementMatrix N * (transferMatrix Gtilde - transferMatrix G)) p.2 w‖ *
            (∑ u : V, ‖transferMatrix G u (N.excNode p.1)‖) ≤
              c / (2 * (Fintype.card (B × C) + 1) * (Fintype.card V + 1)) := by
    have hopen_wp : ∀ᶠ Gtilde in nhds G, IsWellPosed Gtilde := hwp.eventually_isWellPosed
    have hsmall : ∀ᶠ Gtilde in nhds G,
        ∀ p : B × C, ∀ w : V,
          ‖(measurementMatrix N * (transferMatrix Gtilde - transferMatrix G)) p.2 w‖ *
            (∑ u : V, ‖transferMatrix G u (N.excNode p.1)‖) ≤
              c / (2 * (Fintype.card (B × C) + 1) * (Fintype.card V + 1)) := by
      have hpos : 0 < c / (2 * (Fintype.card (B × C) + 1) * (Fintype.card V + 1)) := by positivity
      have hev_each : ∀ p : B × C, ∀ w : V, ∀ᶠ Gtilde in nhds G,
          ‖(measurementMatrix N * (transferMatrix Gtilde - transferMatrix G)) p.2 w‖ *
            (∑ u : V, ‖transferMatrix G u (N.excNode p.1)‖) <
              c / (2 * (Fintype.card (B × C) + 1) * (Fintype.card V + 1)) := by
        intro p w
        have hcont_entry_pw : ContinuousAt (fun Gtilde : Matrix V V ℂ ↦
            (measurementMatrix N * (transferMatrix Gtilde - transferMatrix G)) p.2 w) G := by
          simp only [Matrix.mul_apply, Matrix.sub_apply]
          suffices ∀ s : Finset V, ContinuousAt (fun Gtilde : Matrix V V ℂ ↦
              ∑ u ∈ s, measurementMatrix N p.2 u *
                (transferMatrix Gtilde u w - transferMatrix G u w)) G from this Finset.univ
          intro s
          induction s using Finset.induction with
          | empty => simpa using continuousAt_const
          | @insert u s hu ih =>
            simp_rw [Finset.sum_insert hu]
            exact (continuousAt_const.mul ((hcont_entry u w).sub continuousAt_const)).add ih
        have hcont_pw : ContinuousAt (fun Gtilde : Matrix V V ℂ ↦
            ‖(measurementMatrix N * (transferMatrix Gtilde - transferMatrix G)) p.2 w‖ *
              (∑ u : V, ‖transferMatrix G u (N.excNode p.1)‖)) G :=
          (continuous_norm.continuousAt.comp hcont_entry_pw).mul continuousAt_const
        have hlt0 : ‖(measurementMatrix N * (transferMatrix G - transferMatrix G)) p.2 w‖ *
            (∑ u : V, ‖transferMatrix G u (N.excNode p.1)‖) <
              c / (2 * (Fintype.card (B × C) + 1) * (Fintype.card V + 1)) := by
          simp only [sub_self, Matrix.mul_zero, Matrix.zero_apply, norm_zero, zero_mul]
          exact hpos
        exact hcont_pw.eventually (gt_mem_nhds hlt0)
      have hfin_p : ∀ᶠ Gtilde in nhds G, ∀ p : B × C, ∀ w : V,
          ‖(measurementMatrix N * (transferMatrix Gtilde - transferMatrix G)) p.2 w‖ *
            (∑ u : V, ‖transferMatrix G u (N.excNode p.1)‖) <
              c / (2 * (Fintype.card (B × C) + 1) * (Fintype.card V + 1)) :=
        Filter.eventually_all.mpr fun p ↦ Filter.eventually_all.mpr fun w ↦ hev_each p w
      exact hfin_p.mono fun Gtilde h p w ↦ (h p w).le
    obtain ⟨ε, hε, hball_ε⟩ := Metric.mem_nhds_iff.mp (hopen_wp.and hsmall)
    refine ⟨ε / (Fintype.card V + 1), by positivity, fun Gtilde hlt ↦ ?_⟩
    apply hball_ε
    rw [Metric.mem_ball, dist_eq_norm, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
    refine (Real.sqrt_lt' hε).2 ?_
    have hsq : ∑ i : V, ∑ j : V, ‖(Gtilde - G) i j‖ ^ (2 : ℝ) ≤
        ((Fintype.card V : ℝ) ^ 2) * (ε / (Fintype.card V + 1)) ^ 2 := by
      calc ∑ i : V, ∑ j : V, ‖(Gtilde - G) i j‖ ^ (2 : ℝ)
          ≤ ∑ _i : V, ∑ _j : V, (ε / (Fintype.card V + 1)) ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
            rw [Real.rpow_two]
            have h0 : 0 ≤ ‖(Gtilde - G) i j‖ := norm_nonneg _
            have hle : ‖(Gtilde - G) i j‖ ≤ ε / (Fintype.card V + 1) := (hlt i j).le
            exact sq_le_sq' (by linarith) hle
        _ = ((Fintype.card V : ℝ) ^ 2) * (ε / (Fintype.card V + 1)) ^ 2 := by
            simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    refine hsq.trans_lt ?_
    have hn : (Fintype.card V : ℝ) ^ 2 < (Fintype.card V + 1 : ℝ) ^ 2 := by gcongr; linarith
    calc ((Fintype.card V : ℝ) ^ 2) * (ε / (Fintype.card V + 1)) ^ 2
        = ((Fintype.card V : ℝ) ^ 2 / (Fintype.card V + 1 : ℝ) ^ 2) * ε ^ 2 := by rw [div_pow]; ring
      _ < 1 * ε ^ 2 :=
          mul_lt_mul_of_pos_right ((div_lt_one (by positivity)).2 hn) (sq_pos_of_pos hε)
      _ = ε ^ 2 := one_mul _
  obtain ⟨r, hr_pos, hr_ball⟩ := hball
  rw [isLocallyIdentifiableAt_iff_unknown_eq]
  refine ⟨hwp, networkMatrix_isSupportedOn N g0 x, r, hr_pos,
    fun Gtilde hGt hsame hnorm hcl α ↦ ?_⟩
  obtain ⟨δ, hδ_eq⟩ := exists_edgeMatrix_eq_of_isSupportedOn hsame.isSupportedOn_sub
  rw [← unknownMatrix_def] at hδ_eq
  have hGt_eq : Gtilde = G + unknownMatrix N δ := by rw [hδ_eq, add_sub_cancel]
  have hent_lt : ∀ i j, ‖Gtilde i j - G i j‖ < r := fun i j ↦
    (Matrix.norm_apply_le_frobenius_norm (Gtilde - G) i j).trans_lt hnorm
  obtain ⟨_, hsmall⟩ := hr_ball Gtilde hent_lt
  have hdiff0 : measurementMatrix N * transferMatrix Gtilde *
      unknownMatrix N δ * transferMatrix G * excitationMatrix N = 0 := by
    have hsub := closedLoopMatrix_sub_closedLoopMatrix N hwp hGt
    rw [hcl, sub_self, ← hδ_eq] at hsub
    exact hsub.symm
  have hsplit : identifiabilityMatrix N G *ᵥ δ =
      -Matrix.vec (measurementMatrix N * (transferMatrix Gtilde - transferMatrix G) *
        unknownMatrix N δ * transferMatrix G * excitationMatrix N) := by
    ext ⟨b, c⟩
    rw [identifiabilityMatrix_mulVec, Pi.neg_apply, eq_neg_iff_add_eq_zero, add_comm]
    change (measurementMatrix N * (transferMatrix Gtilde - transferMatrix G) *
      unknownMatrix N δ * transferMatrix G * excitationMatrix N) c b +
      (measurementMatrix N * transferMatrix G * unknownMatrix N δ *
        transferMatrix G * excitationMatrix N) c b = 0
    have h0 := congrFun (congrFun hdiff0 c) b
    simp only [Matrix.zero_apply] at h0
    have hmat_id : measurementMatrix N * transferMatrix Gtilde *
        unknownMatrix N δ * transferMatrix G * excitationMatrix N =
        measurementMatrix N * (transferMatrix Gtilde - transferMatrix G) *
          unknownMatrix N δ * transferMatrix G * excitationMatrix N +
        measurementMatrix N * transferMatrix G *
          unknownMatrix N δ * transferMatrix G * excitationMatrix N := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, sub_add_cancel]
    rw [hmat_id, Matrix.add_apply] at h0
    exact h0
  have hrem_le : ∑ p : B × C, ‖(identifiabilityMatrix N G *ᵥ δ) p‖ ≤
      (c / 2) * (∑ β : UnknownEdge N, ‖δ β‖) := by
    calc ∑ p : B × C, ‖(identifiabilityMatrix N G *ᵥ δ) p‖
        = ∑ p : B × C, ‖(measurementMatrix N * (transferMatrix Gtilde - transferMatrix G) *
            unknownMatrix N δ * transferMatrix G * excitationMatrix N) p.2 p.1‖ := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [hsplit, Pi.neg_apply, norm_neg]
          rfl
      _ ≤ ∑ p : B × C, (c / (2 * (Fintype.card (B × C) + 1))) *
            (∑ β : UnknownEdge N, ‖δ β‖) := by
          refine Finset.sum_le_sum fun p _ ↦ ?_
          have hexp : (measurementMatrix N * (transferMatrix Gtilde - transferMatrix G) *
              unknownMatrix N δ * transferMatrix G * excitationMatrix N) p.2 p.1 =
              ∑ w : V, (measurementMatrix N * (transferMatrix Gtilde - transferMatrix G)) p.2 w *
                ∑ u : V, unknownMatrix N δ w u * transferMatrix G u (N.excNode p.1) := by
            rw [Matrix.mul_apply]
            have hR : (∑ u : V, (measurementMatrix N * (transferMatrix Gtilde - transferMatrix G) *
                unknownMatrix N δ * transferMatrix G) p.2 u * excitationMatrix N u p.1) =
                (measurementMatrix N * (transferMatrix Gtilde - transferMatrix G) *
                  unknownMatrix N δ * transferMatrix G) p.2 (N.excNode p.1) := by
              refine (Finset.sum_eq_single (N.excNode p.1) ?_ ?_).trans
                (by simp [excitationMatrix_apply])
              · intro u _ hu; simp [excitationMatrix_apply, hu]
              · intro hmem; exact absurd (Finset.mem_univ _) hmem
            rw [hR, Matrix.mul_apply]
            simp_rw [Matrix.mul_apply, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun w _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ ↦ by ring
          rw [hexp]
          calc ‖∑ w : V, (measurementMatrix N * (transferMatrix Gtilde - transferMatrix G)) p.2 w *
                  ∑ u : V, unknownMatrix N δ w u * transferMatrix G u (N.excNode p.1)‖
              ≤ ∑ w : V,
                  ‖(measurementMatrix N * (transferMatrix Gtilde - transferMatrix G)) p.2 w‖ *
                    ∑ u : V, ‖unknownMatrix N δ w u‖ * ‖transferMatrix G u (N.excNode p.1)‖ := by
                refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ ↦ ?_)
                rw [norm_mul]
                exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
                  (Finset.sum_le_sum fun u _ ↦ (norm_mul _ _).le)) (norm_nonneg _)
            _ ≤ ∑ w : V,
                  ‖(measurementMatrix N * (transferMatrix Gtilde - transferMatrix G)) p.2 w‖ *
                    ((∑ β : UnknownEdge N, ‖δ β‖) *
                      ∑ u : V, ‖transferMatrix G u (N.excNode p.1)‖) := by
                refine Finset.sum_le_sum fun w _ ↦
                  mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
                rw [Finset.mul_sum]
                refine Finset.sum_le_sum fun u _ ↦ ?_
                refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
                by_cases hadj : N.unknownEdges.Adj u w
                · rw [unknownMatrix_apply_of_adj δ hadj]
                  exact Finset.single_le_sum (fun β _ ↦ norm_nonneg (δ β))
                    (Finset.mem_univ (⟨(u, w), hadj⟩ : UnknownEdge N))
                · rw [unknownMatrix_apply_of_not_adj δ hadj, norm_zero]
                  exact Finset.sum_nonneg fun β _ ↦ norm_nonneg (δ β)
            _ ≤ ∑ w : V, (c / (2 * (Fintype.card (B × C) + 1) * (Fintype.card V + 1))) *
                  (∑ β : UnknownEdge N, ‖δ β‖) := by
                refine Finset.sum_le_sum fun w _ ↦ ?_
                have hsm := hsmall p w
                calc ‖(measurementMatrix N * (transferMatrix Gtilde - transferMatrix G)) p.2 w‖ *
                        ((∑ β : UnknownEdge N, ‖δ β‖) *
                          ∑ u : V, ‖transferMatrix G u (N.excNode p.1)‖)
                    = (‖(measurementMatrix N * (transferMatrix Gtilde - transferMatrix G)) p.2 w‖ *
                        ∑ u : V, ‖transferMatrix G u (N.excNode p.1)‖) *
                        ∑ β : UnknownEdge N, ‖δ β‖ := by ring
                  _ ≤ (c / (2 * (Fintype.card (B × C) + 1) * (Fintype.card V + 1))) *
                        ∑ β : UnknownEdge N, ‖δ β‖ :=
                      mul_le_mul_of_nonneg_right hsm
                        (Finset.sum_nonneg fun β _ ↦ norm_nonneg (δ β))
            _ ≤ (c / (2 * (Fintype.card (B × C) + 1))) * ∑ β : UnknownEdge N, ‖δ β‖ := by
                simp only [Finset.sum_const, nsmul_eq_mul]
                have hV_le : (Fintype.card V : ℝ) ≤ Fintype.card V + 1 := by linarith
                calc (Fintype.card V : ℝ) *
                        ((c / (2 * (Fintype.card (B × C) + 1) * (Fintype.card V + 1))) *
                          ∑ β : UnknownEdge N, ‖δ β‖)
                    = ((Fintype.card V : ℝ) / (Fintype.card V + 1)) *
                        ((c / (2 * (Fintype.card (B × C) + 1))) * ∑ β : UnknownEdge N, ‖δ β‖) := by
                      simp only [div_eq_mul_inv, mul_inv]
                      ring
                  _ ≤ 1 * ((c / (2 * (Fintype.card (B × C) + 1))) *
                        ∑ β : UnknownEdge N, ‖δ β‖) := by
                      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                      exact (div_le_one (by positivity)).2 hV_le
                  _ = (c / (2 * (Fintype.card (B × C) + 1))) * ∑ β : UnknownEdge N, ‖δ β‖ :=
                      one_mul _
      _ ≤ (c / 2) * (∑ β : UnknownEdge N, ‖δ β‖) := by
          simp only [Finset.sum_const, nsmul_eq_mul]
          have hcard_le : (Fintype.card (B × C) : ℝ) ≤ Fintype.card (B × C) + 1 := by linarith
          calc (Fintype.card (B × C) : ℝ) *
                  ((c / (2 * (Fintype.card (B × C) + 1))) * ∑ β : UnknownEdge N, ‖δ β‖)
              = ((Fintype.card (B × C) : ℝ) / (Fintype.card (B × C) + 1)) *
                  ((c / 2) * ∑ β : UnknownEdge N, ‖δ β‖) := by
                simp only [div_eq_mul_inv, mul_inv]
                ring
            _ ≤ 1 * ((c / 2) * ∑ β : UnknownEdge N, ‖δ β‖) := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                exact (div_le_one (by positivity)).2 hcard_le
            _ = (c / 2) * ∑ β : UnknownEdge N, ‖δ β‖ := one_mul _
  have hsumδ0 : ∑ β : UnknownEdge N, ‖δ β‖ = 0 := by
    have hle := (hc_bound δ).trans hrem_le
    nlinarith [Finset.sum_nonneg (s := (Finset.univ : Finset (UnknownEdge N)))
      fun β _ ↦ norm_nonneg (δ β)]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun β _ ↦ norm_nonneg (δ β))] at hsumδ0
  have hδ0 : δ = 0 := by ext β; exact norm_eq_zero.mp (hsumδ0 β (Finset.mem_univ β))
  rw [hGt_eq, hδ0, unknownMatrix_zero, add_zero]

private lemma identifiabilityMatrix_rank_le_card
    {N : NetworkTopology V B C} [Fintype (UnknownEdge N)] (G : Matrix V V ℂ) :
    (identifiabilityMatrix N G).rank ≤ Fintype.card (UnknownEdge N) := by
  calc (identifiabilityMatrix N G).rank
      = Module.finrank ℂ (LinearMap.range (identifiabilityMatrix N G).mulVecLin) := rfl
    _ ≤ Module.finrank ℂ (UnknownEdge N → ℂ) :=
        LinearMap.finrank_range_le (identifiabilityMatrix N G).mulVecLin
    _ = Fintype.card (UnknownEdge N) := Module.finrank_fintype_fun_eq_card ℂ

/-- Polynomial (Zariski-open) refinement of **Proposition 2.1 (Case (i))**: if `K(G(x₀))` has full
column rank at some well-posed `G(x₀) = G⁰ + G^Δ(x₀)`, then there exists a nonzero complex
multivariate polynomial `Q` whose nonvanishing locus guarantees well-posedness, full column rank
of `K(G(x))`, and local identifiability at `G(x)`. -/
theorem exists_poly_ne_zero_fullRank_and_isLocallyIdentifiableAt [Finite B] [Finite C]
    {N : NetworkTopology V B C} [Fintype (UnknownEdge N)] (g0 : KnownEdge N → ℂ)
    (hex : ∃ x₀ : UnknownEdge N → ℂ, IsWellPosed (N.networkMatrix g0 x₀) ∧
      (identifiabilityMatrix N (N.networkMatrix g0 x₀)).rank = Fintype.card (UnknownEdge N)) :
    ∃ Q : MvPolynomial (UnknownEdge N) ℂ, Q ≠ 0 ∧
      ∀ x : UnknownEdge N → ℂ, MvPolynomial.eval x Q ≠ 0 →
        IsWellPosed (N.networkMatrix g0 x) ∧
          (identifiabilityMatrix N (N.networkMatrix g0 x)).rank = Fintype.card (UnknownEdge N) ∧
          IsLocallyIdentifiableAt N (N.networkMatrix g0 x) := by
  classical
  obtain ⟨x₀, hwp₀, hrk₀⟩ := hex
  have hdet₀ : MvPolynomial.eval x₀ (detPoly N g0) ≠ 0 := by
    rw [eval_detPoly]; exact (isWellPosed_iff _).1 hwp₀
  have hdet_ne : detPoly N g0 ≠ 0 := fun h0 ↦ hdet₀ (by simp [h0])
  have hrk_num₀ : ((identifiabilityNumPolyMatrix N g0).map (MvPolynomial.eval x₀)).rank =
      Fintype.card (UnknownEdge N) := by
    rw [eval_identifiabilityNumPolyMatrix N g0 x₀ hdet₀,
      Matrix.rank_smul_of_mem_nonZeroDivisors _
        ((IsUnit.mk0 _ (pow_ne_zero 2 hdet₀)).mem_nonZeroDivisors)]
    exact hrk₀
  obtain ⟨r, c, hminor₀⟩ := Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mp hrk_num₀.ge
  let m : MvPolynomial (UnknownEdge N) ℂ :=
    ((identifiabilityNumPolyMatrix N g0).submatrix r c).det
  have hm₀ : MvPolynomial.eval x₀ m ≠ 0 := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, ← Matrix.submatrix_map]
    exact hminor₀
  have hm_ne : m ≠ 0 := fun h0 ↦ hm₀ (by simp [h0])
  refine ⟨detPoly N g0 * m, mul_ne_zero hdet_ne hm_ne, fun x hQx ↦ ?_⟩
  rw [map_mul] at hQx
  have hdx : MvPolynomial.eval x (detPoly N g0) ≠ 0 := left_ne_zero_of_mul hQx
  have hmx : MvPolynomial.eval x m ≠ 0 := right_ne_zero_of_mul hQx
  have hwpx : IsWellPosed (N.networkMatrix g0 x) := by
    rw [isWellPosed_iff, ← eval_detPoly]; exact hdx
  have hminor_x : (((identifiabilityNumPolyMatrix N g0).map
      (MvPolynomial.eval x)).submatrix r c).det ≠ 0 := by
    rw [Matrix.submatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact hmx
  have hrk_num_x : Fintype.card (UnknownEdge N) ≤
      ((identifiabilityNumPolyMatrix N g0).map (MvPolynomial.eval x)).rank :=
    Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mpr ⟨r, c, hminor_x⟩
  rw [eval_identifiabilityNumPolyMatrix N g0 x hdx,
    Matrix.rank_smul_of_mem_nonZeroDivisors _
      ((IsUnit.mk0 _ (pow_ne_zero 2 hdx)).mem_nonZeroDivisors)] at hrk_num_x
  have hrkx :
      (identifiabilityMatrix N (N.networkMatrix g0 x)).rank = Fintype.card (UnknownEdge N) :=
    le_antisymm (identifiabilityMatrix_rank_le_card _) hrk_num_x
  exact ⟨hwpx, hrkx, isLocallyIdentifiableAt_of_fullRank hwpx hrkx⟩

/-- **Proposition 2.1 (Case (i))**: If `K(G(x₀))` has full column rank at some well-posed
`G(x₀) = G⁰ + G^Δ(x₀)`, then `K(G(x))` has full column rank for almost all `x` and the network is
generically locally identifiable. -/
theorem isGenericallyLocallyIdentifiable_of_exists_fullRank [Finite B] [Finite C]
    {N : NetworkTopology V B C} [Fintype (UnknownEdge N)] (g0 : KnownEdge N → ℂ)
    (hex : ∃ x₀ : UnknownEdge N → ℂ, IsWellPosed (N.networkMatrix g0 x₀) ∧
      (identifiabilityMatrix N (N.networkMatrix g0 x₀)).rank = Fintype.card (UnknownEdge N)) :
    (AlmostAllOn fun x : UnknownEdge N → ℂ ↦
      IsWellPosed (N.networkMatrix g0 x) ∧
        (identifiabilityMatrix N (N.networkMatrix g0 x)).rank = Fintype.card (UnknownEdge N)) ∧
      IsGenericallyLocallyIdentifiable N g0 := by
  obtain ⟨Q, hQ_ne, hQ⟩ := exists_poly_ne_zero_fullRank_and_isLocallyIdentifiableAt g0 hex
  refine ⟨almostAllOn_of_mvPolynomial_ne_zero Q hQ_ne fun x hx ↦
    ⟨(hQ x hx).1, (hQ x hx).2.1⟩, ?_⟩
  rw [isGenericallyLocallyIdentifiable_iff]
  exact almostAllOn_of_mvPolynomial_ne_zero Q hQ_ne fun x hx ↦ (hQ x hx).2.2

section NonIsolation

open scoped Matrix.Norms.Frobenius

/-- **Proposition 2.1 (Case (ii))**: If `K(G(x))` has rank strictly less than `|E^Δ|` at every
well-posed `G(x) = G⁰ + G^Δ(x)`, then no `G(x)` is locally identifiable. -/
theorem not_isLocallyIdentifiableAt_of_forall_rank_lt [Finite B] [Finite C]
    {N : NetworkTopology V B C} [Fintype (UnknownEdge N)] (g0 : KnownEdge N → ℂ)
    (hlt : ∀ x : UnknownEdge N → ℂ, IsWellPosed (N.networkMatrix g0 x) →
      (identifiabilityMatrix N (N.networkMatrix g0 x)).rank < Fintype.card (UnknownEdge N)) :
    ∀ x : UnknownEdge N → ℂ, ¬ IsLocallyIdentifiableAt N (N.networkMatrix g0 x) := by
  classical
  cases nonempty_fintype B
  cases nonempty_fintype C
  intro x₀ hloc
  have hwp₀ : IsWellPosed (N.networkMatrix g0 x₀) := hloc.isWellPosed
  have hden₀ : MvPolynomial.eval x₀ (detPoly N g0) ≠ 0 := by
    rw [eval_detPoly]; exact (isWellPosed_iff _).1 hwp₀
  have hrk_jac : ∀ x : UnknownEdge N → ℂ, MvPolynomial.eval x (detPoly N g0) ≠ 0 →
      (rationalNumJacobiAt (closedLoopNumPoly N g0) (detPoly N g0) x).rank <
        Fintype.card (UnknownEdge N) := by
    intro x hdx
    have hwpx : IsWellPosed (N.networkMatrix g0 x) := by
      rw [isWellPosed_iff, ← eval_detPoly]; exact hdx
    have hmat_eq : rationalNumJacobiAt (closedLoopNumPoly N g0) (detPoly N g0) x =
        (MvPolynomial.eval x (detPoly N g0)) ^ 2 •
          identifiabilityMatrix N (N.networkMatrix g0 x) := by
      ext ⟨b, c⟩ α
      exact rationalNumJacobiAt_closedLoop_apply N g0 x hdx b c α
    rw [hmat_eq,
      Matrix.rank_smul_of_mem_nonZeroDivisors _
        ((IsUnit.mk0 _ (pow_ne_zero 2 hdx)).mem_nonZeroDivisors)]
    exact hlt x hwpx
  rw [isLocallyIdentifiableAt_iff_unknown_eq] at hloc
  obtain ⟨_, _, ε, hε, huniq⟩ := hloc
  have hε' : 0 < ε / (Fintype.card V + 1) := by positivity
  obtain ⟨x₁, hx₁_ne, hx₁_norm, hx₁_den, hx₁_cl⟩ :=
    MvPolynomial.exists_ne_norm_sub_lt_eval_div_eq_of_rank_rationalNumJacobiAt_lt
      (closedLoopNumPoly N g0) (detPoly N g0) hrk_jac x₀ hden₀ hε'
  have hwp₁ : IsWellPosed (N.networkMatrix g0 x₁) := by
    rw [isWellPosed_iff, ← eval_detPoly]; exact hx₁_den
  have hcl_eq : closedLoopMatrix N (N.networkMatrix g0 x₁) =
      closedLoopMatrix N (N.networkMatrix g0 x₀) := by
    ext c b
    rw [closedLoopMatrix_eq_eval_div, closedLoopMatrix_eq_eval_div]
    exact hx₁_cl (b, c)
  have hnorm_lt : ‖N.networkMatrix g0 x₁ - N.networkMatrix g0 x₀‖ < ε := by
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
    refine (Real.sqrt_lt' hε).2 ?_
    have hc : (0 : ℝ) < Fintype.card V + 1 := by positivity
    have hbound : ∑ i : V, ∑ j : V,
        ‖(N.networkMatrix g0 x₁ - N.networkMatrix g0 x₀) i j‖ ^ (2 : ℝ) ≤
        ((Fintype.card V : ℝ) ^ 2) * (ε / (Fintype.card V + 1)) ^ 2 := by
      calc ∑ i : V, ∑ j : V, ‖(N.networkMatrix g0 x₁ - N.networkMatrix g0 x₀) i j‖ ^ (2 : ℝ)
          ≤ ∑ _i : V, ∑ _j : V, (ε / (Fintype.card V + 1)) ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
            rw [Real.rpow_two]
            have hent_le : ‖(N.networkMatrix g0 x₁ - N.networkMatrix g0 x₀) i j‖ ≤
                ε / (Fintype.card V + 1) := by
              by_cases hadj : N.unknownEdges.Adj j i
              · simp only [Matrix.sub_apply, networkMatrix_apply_of_unknownAdj g0 _ hadj]
                exact ((norm_le_pi_norm (x₁ - x₀) ⟨(j, i), hadj⟩).trans_lt hx₁_norm).le
              · rw [Matrix.sub_apply, networkMatrix_def, networkMatrix_def]
                simp only [Matrix.add_apply, unknownMatrix_apply_of_not_adj _ hadj,
                  add_zero, sub_self, norm_zero]
                exact hε'.le
            have hnonneg : 0 ≤ ‖(N.networkMatrix g0 x₁ - N.networkMatrix g0 x₀) i j‖ :=
              norm_nonneg _
            exact sq_le_sq' (by linarith) hent_le
        _ = ((Fintype.card V : ℝ) ^ 2) * (ε / (Fintype.card V + 1)) ^ 2 := by
            simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    refine hbound.trans_lt ?_
    have hn : (Fintype.card V : ℝ) ^ 2 < (Fintype.card V + 1 : ℝ) ^ 2 := by gcongr; linarith
    calc ((Fintype.card V : ℝ) ^ 2) * (ε / (Fintype.card V + 1)) ^ 2
        = ((Fintype.card V : ℝ) ^ 2 / (Fintype.card V + 1 : ℝ) ^ 2) * ε ^ 2 := by rw [div_pow]; ring
      _ < 1 * ε ^ 2 := by gcongr; exact (div_lt_one (by positivity)).2 hn
      _ = ε ^ 2 := one_mul _
  have hx_eq : x₁ = x₀ := by
    ext α
    have hα := huniq (N.networkMatrix g0 x₁) hwp₁
      (networkMatrix_hasSameKnownAndZero N g0 x₀ x₁) hnorm_lt hcl_eq α
    simpa [networkMatrix_apply_of_unknownAdj g0 _ α.2] using hα
  exact hx₁_ne hx_eq

end NonIsolation

/-- **Proposition 2.1**:
For any network topology `N` and known edge weights `g0`, either:
- `(i)` `K(G(x))` has full column rank `|E^Δ|` for almost all `x` and `N` is generically locally
  identifiable, or
- `(ii)` `K(G(x))` has rank `< |E^Δ|` at every well-posed `G(x)` and `N` is locally identifiable
  at no `G(x)`. -/
theorem network_identif_rank_dichotomy [Finite B] [Finite C]
    {N : NetworkTopology V B C} [Fintype (UnknownEdge N)] (g0 : KnownEdge N → ℂ) :
    Xor
      ((AlmostAllOn fun x : UnknownEdge N → ℂ ↦
          IsWellPosed (N.networkMatrix g0 x) ∧
            (identifiabilityMatrix N (N.networkMatrix g0 x)).rank = Fintype.card (UnknownEdge N)) ∧
        IsGenericallyLocallyIdentifiable N g0)
      ((∀ x : UnknownEdge N → ℂ, IsWellPosed (N.networkMatrix g0 x) →
          (identifiabilityMatrix N (N.networkMatrix g0 x)).rank < Fintype.card (UnknownEdge N)) ∧
        ∀ x : UnknownEdge N → ℂ, ¬ IsLocallyIdentifiableAt N (N.networkMatrix g0 x)) := by
  by_cases hex : ∃ x₀ : UnknownEdge N → ℂ, IsWellPosed (N.networkMatrix g0 x₀) ∧
      (identifiabilityMatrix N (N.networkMatrix g0 x₀)).rank = Fintype.card (UnknownEdge N)
  · have hcase1 := isGenericallyLocallyIdentifiable_of_exists_fullRank g0 hex
    refine Or.inl ⟨?_, fun ⟨hlt, _⟩ ↦ ?_⟩
    · convert hcase1
    · obtain ⟨x₀, hwp₀, hrk₀⟩ := hex
      exact (hlt x₀ hwp₀).ne hrk₀
  · push Not at hex
    have hlt : ∀ x : UnknownEdge N → ℂ, IsWellPosed (N.networkMatrix g0 x) →
        (identifiabilityMatrix N (N.networkMatrix g0 x)).rank < Fintype.card (UnknownEdge N) :=
      fun x hwp ↦ lt_of_le_of_ne (identifiabilityMatrix_rank_le_card _) (hex x hwp)
    refine Or.inr ⟨⟨hlt, not_isLocallyIdentifiableAt_of_forall_rank_lt g0 hlt⟩, fun ⟨haa, _⟩ ↦ ?_⟩
    obtain ⟨x₀, hwp₀, hrk₀⟩ := haa.exists
    exact hex x₀ hwp₀ hrk₀

/-- Footnote equivalence to Proposition 2.1: `N` is generically locally identifiable at `g0` iff
`K(G(x))` has full column rank `|E^Δ|` for almost all `x`. -/
theorem isGenericallyLocallyIdentifiable_iff_almostAllOn_fullRank [Finite B] [Finite C]
    {N : NetworkTopology V B C} [Fintype (UnknownEdge N)] (g0 : KnownEdge N → ℂ) :
    IsGenericallyLocallyIdentifiable N g0 ↔
      AlmostAllOn fun x : UnknownEdge N → ℂ ↦
        IsWellPosed (N.networkMatrix g0 x) ∧
          (identifiabilityMatrix N (N.networkMatrix g0 x)).rank = Fintype.card (UnknownEdge N) := by
  rcases network_identif_rank_dichotomy g0 with ⟨⟨haa, hloc⟩, _⟩ | ⟨⟨_, hnot⟩, _⟩
  · exact ⟨fun _ ↦ haa, fun _ ↦ hloc⟩
  · refine ⟨fun hloc ↦ ?_, fun haa ↦ ?_⟩
    · rw [isGenericallyLocallyIdentifiable_iff] at hloc
      obtain ⟨x, hx⟩ := hloc.exists
      exact absurd hx (hnot x)
    · obtain ⟨x, hx⟩ := haa.exists
      exact absurd (isLocallyIdentifiableAt_of_fullRank hx.1 hx.2) (hnot x)

/-- Local identifiability at `N.networkMatrix g0 x` is a generic property of `x`. -/
theorem isGenericProperty_isLocallyIdentifiableAt [Finite B] [Finite C]
    {N : NetworkTopology V B C} [Fintype (UnknownEdge N)] (g0 : KnownEdge N → ℂ) :
    IsGenericProperty fun x : UnknownEdge N → ℂ ↦
      IsLocallyIdentifiableAt N (N.networkMatrix g0 x) := by
  rcases network_identif_rank_dichotomy g0 with ⟨⟨_, hloc⟩, _⟩ | ⟨⟨_, hnot⟩, _⟩
  · rw [isGenericallyLocallyIdentifiable_iff] at hloc
    exact Or.inl hloc
  · exact Or.inr hnot

/-- Polynomial (Zariski-open) dichotomy form of **Proposition 2.1**:
For any network topology `N` and known edge weights `g0`, either:
- `(i)` there exists a nonzero polynomial `Q` whose nonvanishing guarantees well-posedness, full
  column rank `|E^Δ|` of `K(G(x))`, and local identifiability at `G(x)`, or
- `(ii)` `K(G(x))` has rank `< |E^Δ|` at every well-posed `G(x)` and `N` is locally identifiable
  at no `G(x)`. -/
theorem network_identif_rank_poly_dichotomy [Finite B] [Finite C]
    {N : NetworkTopology V B C} [Fintype (UnknownEdge N)] (g0 : KnownEdge N → ℂ) :
    Xor
      (∃ Q : MvPolynomial (UnknownEdge N) ℂ, Q ≠ 0 ∧
        ∀ x : UnknownEdge N → ℂ, MvPolynomial.eval x Q ≠ 0 →
          IsWellPosed (N.networkMatrix g0 x) ∧
            (identifiabilityMatrix N (N.networkMatrix g0 x)).rank = Fintype.card (UnknownEdge N) ∧
            IsLocallyIdentifiableAt N (N.networkMatrix g0 x))
      ((∀ x : UnknownEdge N → ℂ, IsWellPosed (N.networkMatrix g0 x) →
          (identifiabilityMatrix N (N.networkMatrix g0 x)).rank < Fintype.card (UnknownEdge N)) ∧
        ∀ x : UnknownEdge N → ℂ, ¬ IsLocallyIdentifiableAt N (N.networkMatrix g0 x)) := by
  by_cases hex : ∃ x₀ : UnknownEdge N → ℂ, IsWellPosed (N.networkMatrix g0 x₀) ∧
      (identifiabilityMatrix N (N.networkMatrix g0 x₀)).rank = Fintype.card (UnknownEdge N)
  · refine Or.inl ⟨exists_poly_ne_zero_fullRank_and_isLocallyIdentifiableAt g0 hex,
      fun ⟨hlt, _⟩ ↦ ?_⟩
    obtain ⟨x₀, hwp₀, hrk₀⟩ := hex
    exact (hlt x₀ hwp₀).ne hrk₀
  · push Not at hex
    have hlt : ∀ x : UnknownEdge N → ℂ, IsWellPosed (N.networkMatrix g0 x) →
        (identifiabilityMatrix N (N.networkMatrix g0 x)).rank < Fintype.card (UnknownEdge N) :=
      fun x hwp ↦ lt_of_le_of_ne (identifiabilityMatrix_rank_le_card _) (hex x hwp)
    refine Or.inr ⟨⟨hlt, not_isLocallyIdentifiableAt_of_forall_rank_lt g0 hlt⟩,
      fun ⟨Q, hQ, himp⟩ ↦ ?_⟩
    obtain ⟨x₀, hx₀⟩ := (almostAllOn_of_mvPolynomial_ne_zero Q hQ fun _ h ↦ h).exists
    exact hex x₀ (himp x₀ hx₀).1 (himp x₀ hx₀).2.1

/-- Polynomial witness equivalence for **Proposition 2.1**: `N` is generically locally identifiable
at `g0` iff there exists a nonzero polynomial `Q` whose nonvanishing guarantees well-posedness and
full column rank `|E^Δ|` of `K(G(x))`. -/
theorem isGenericallyLocallyIdentifiable_iff_exists_poly_ne_zero_fullRank [Finite B] [Finite C]
    {N : NetworkTopology V B C} [Fintype (UnknownEdge N)] (g0 : KnownEdge N → ℂ) :
    IsGenericallyLocallyIdentifiable N g0 ↔
      ∃ Q : MvPolynomial (UnknownEdge N) ℂ, Q ≠ 0 ∧
        ∀ x : UnknownEdge N → ℂ, MvPolynomial.eval x Q ≠ 0 →
          IsWellPosed (N.networkMatrix g0 x) ∧
            (identifiabilityMatrix N (N.networkMatrix g0 x)).rank =
              Fintype.card (UnknownEdge N) := by
  rcases network_identif_rank_poly_dichotomy g0 with ⟨⟨Q, hQ, himp⟩, _⟩ | ⟨⟨_, hnot⟩, _⟩
  · constructor
    · intro _
      exact ⟨Q, hQ, fun x hx ↦ ⟨(himp x hx).1, (himp x hx).2.1⟩⟩
    · intro _
      rw [isGenericallyLocallyIdentifiable_iff]
      exact almostAllOn_of_mvPolynomial_ne_zero Q hQ fun x hx ↦ (himp x hx).2.2
  · constructor
    · intro hloc
      rw [isGenericallyLocallyIdentifiable_iff] at hloc
      obtain ⟨x, hx⟩ := hloc.exists
      exact absurd hx (hnot x)
    · rintro ⟨Q, hQ, himp⟩
      obtain ⟨x, hx⟩ := (almostAllOn_of_mvPolynomial_ne_zero Q hQ fun _ h ↦ h).exists
      exact absurd (isLocallyIdentifiableAt_of_fullRank (himp x hx).1 (himp x hx).2) (hnot x)

end Proposition21

end Papers.arxiv_2110_00126
