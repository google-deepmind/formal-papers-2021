module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amélie Lambert, "A tight compact
   quadratically constrained convex relaxation of the Optimal Power Flow problem",
   arXiv:2105.00453v1, https://arxiv.org/abs/2105.00453. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_00453.AlgorithmCOPF

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Expanded Inequalities, Non-Degenerate Joint Witnesses, and Source Discrepancy Counterexamples

Collects the expanded convexified inequalities of Section 2, non-degenerate concrete AC-OPF
instances witnessing joint theorem hypotheses, and standard-Lean-axiom counterexamples for the
three source discrepancies in Amélie Lambert, *A tight compact quadratically constrained convex
relaxation of the Optimal Power Flow problem* (`arXiv:2105.00453v1`), inside
`namespace Papers.arxiv_2105_00453`:

1. **Expanded convexified constraints (20)–(27)** (`CompactRelaxationsOfOPF.tex:268-275`):
   `OPFProblem.compactIneq_expanded_eq` verifies exact agreement between
   `compactIneqOne`/`compactIneqTwo` and Eqs. (20)–(27) (`CompactRelaxationsOfOPF.tex:268-275`).
2. **Non-degenerate 2-bus joint witness (`twoBusOPF`)**: a connected 2-bus network (`Ng = Fin 1`,
   `Nd = Fin 1`) with nonzero line conductance/susceptance, shunts, quadratic/linear costs, and
   strict Primal Slater point satisfying `IsOPFFeasible`, `HasSDPPrimalSlater`,
   `corollary1_of_hasSDPPrimalSlater`, and `copf_root_sound_of_hasSDPPrimalSlater`.
3. **Source discrepancy counterexamples** (all under standard Lean axioms only):
   - `erratum_dual_unbounded_without_nonneg` & `erratum_dual_c_dim_mismatch` (`L470-471`):
     without multiplier nonnegativity, `(D)` is unbounded above on `twoBusOPF` (`5 * t → +∞`),
     exceeding `v(SDP)` and `v(OPF)`; and `|N_g| + 2n ≠ 2|N_g|` on every nonempty network.
   - `erratum_thm1_trace_slips` (`L427-436`): valid 1-bus Primal-Slater instance `oneBusOPF`
     exhibiting `λ_r > 0`, `λ_r ∑ X_{i,i} > 0`, `-λ_r ∑ X_{i,i} < 0`, `⟨-A_r, X⟩ < 0`,
     `⟨A_r, X⟩ < 0`, and `-λ'_r ∑ X_{i,i} < 0`, while the repaired inequalities hold.
   - `erratum_sdp_expansion_sign_flips` (`L400-403`): on `twoBusOPF` at its `(OPF)`-feasible
     solution, all four literal expanded equations from `L400-403` fail (`-5 ≠ -1`, `-2 ≠ 2`,
     `2 ≠ -4`, `1 ≠ -1`), while `⟨A_r, X⟩ + a_rᵀ y = b_r` (`L383`) holds.

## Source correspondence

- Eqs. (20)–(27) (`CompactRelaxationsOfOPF.tex:268-275`): `OPFProblem.compactIneq_expanded_eq`.
- Joint Corollary 1 & Algorithm 1 witness: `twoBusOPF`, `twoBusOPF_joint_witness`.
- `L400-403`, `L427-436`, `L470-471`: `erratum_dual_unbounded_without_nonneg`,
  `erratum_dual_c_dim_mismatch`, `erratum_thm1_trace_slips`, `erratum_sdp_expansion_sign_flips`.

## Formalization Notes

See `README.md#formalization-notes` for full details on all four counterexample theorems
covering the three source discrepancies.
-/

public section

open Matrix

namespace Papers.arxiv_2105_00453

section ExpandedInequalities

variable {Ng Nd : Type*} [Fintype Ng] [Fintype Nd] [Nonempty (Bus Ng Nd)]

/-- Exact correspondence between the compact inequalities `compactIneqOne`/`compactIneqTwo`
(`L326-327`) and the eight explicit inequalities (20)–(27) (`CompactRelaxationsOfOPF.tex:268-275`).
-/
theorem OPFProblem.compactIneq_expanded_eq (P : OPFProblem Ng Nd)
    [DecidableRel P.graph.Adj] (e f ze zf : Bus Ng Nd → ℝ) (p q : Ng → ℝ) :
    let x : XVar Ng Nd → ℝ := Sum.elim e f
    let y : YVar Ng → ℝ := Sum.elim p q
    let z : XVar Ng Nd → ℝ := Sum.elim ze zf
    let S : ℝ := ∑ k : Bus Ng Nd, (e k ^ 2 + f k ^ 2 - ze k - zf k)
    quadPairDiff x z = S ∧
    (∀ i : Ng, P.compactIneqOne (Sum.inl (Sum.inl i)) x y z =
      p i - P.pLoad (Sum.inl i) - P.diagR (Sum.inl i) * (e (Sum.inl i) ^ 2 + f (Sum.inl i) ^ 2) -
        ∑ k ∈ P.graph.neighborFinset (Sum.inl i),
          (P.lineG (Sum.inl i) k * (e (Sum.inl i) * e k + f (Sum.inl i) * f k) -
            P.lineB (Sum.inl i) k * (e (Sum.inl i) * f k - e k * f (Sum.inl i))) -
        P.lambdaMinPos (Sum.inl (Sum.inl i)) * S) ∧
    (∀ i : Ng, P.compactIneqTwo (Sum.inl (Sum.inl i)) x y z =
      -p i + P.pLoad (Sum.inl i) + P.diagR (Sum.inl i) * (e (Sum.inl i) ^ 2 + f (Sum.inl i) ^ 2) +
        ∑ k ∈ P.graph.neighborFinset (Sum.inl i),
          (P.lineG (Sum.inl i) k * (e (Sum.inl i) * e k + f (Sum.inl i) * f k) -
            P.lineB (Sum.inl i) k * (e (Sum.inl i) * f k - e k * f (Sum.inl i))) -
        P.lambdaMinNeg (Sum.inl (Sum.inl i)) * S) ∧
    (∀ j : Nd, P.compactIneqOne (Sum.inl (Sum.inr j)) x y z =
      -P.pLoad (Sum.inr j) - P.diagR (Sum.inr j) * (e (Sum.inr j) ^ 2 + f (Sum.inr j) ^ 2) -
        ∑ k ∈ P.graph.neighborFinset (Sum.inr j),
          (P.lineG (Sum.inr j) k * (e (Sum.inr j) * e k + f (Sum.inr j) * f k) -
            P.lineB (Sum.inr j) k * (e (Sum.inr j) * f k - e k * f (Sum.inr j))) -
        P.lambdaMinPos (Sum.inl (Sum.inr j)) * S) ∧
    (∀ j : Nd, P.compactIneqTwo (Sum.inl (Sum.inr j)) x y z =
      P.pLoad (Sum.inr j) + P.diagR (Sum.inr j) * (e (Sum.inr j) ^ 2 + f (Sum.inr j) ^ 2) +
        ∑ k ∈ P.graph.neighborFinset (Sum.inr j),
          (P.lineG (Sum.inr j) k * (e (Sum.inr j) * e k + f (Sum.inr j) * f k) -
            P.lineB (Sum.inr j) k * (e (Sum.inr j) * f k - e k * f (Sum.inr j))) -
        P.lambdaMinNeg (Sum.inl (Sum.inr j)) * S) ∧
    (∀ i : Ng, P.compactIneqOne (Sum.inr (Sum.inl i)) x y z =
      q i - P.qLoad (Sum.inl i) + P.diagI (Sum.inl i) * (e (Sum.inl i) ^ 2 + f (Sum.inl i) ^ 2) +
        ∑ k ∈ P.graph.neighborFinset (Sum.inl i),
          (P.lineB (Sum.inl i) k * (e (Sum.inl i) * e k + f (Sum.inl i) * f k) +
            P.lineG (Sum.inl i) k * (e (Sum.inl i) * f k - e k * f (Sum.inl i))) -
        P.lambdaMinPos (Sum.inr (Sum.inl i)) * S) ∧
    (∀ i : Ng, P.compactIneqTwo (Sum.inr (Sum.inl i)) x y z =
      -q i + P.qLoad (Sum.inl i) - P.diagI (Sum.inl i) * (e (Sum.inl i) ^ 2 + f (Sum.inl i) ^ 2) -
        ∑ k ∈ P.graph.neighborFinset (Sum.inl i),
          (P.lineB (Sum.inl i) k * (e (Sum.inl i) * e k + f (Sum.inl i) * f k) +
            P.lineG (Sum.inl i) k * (e (Sum.inl i) * f k - e k * f (Sum.inl i))) -
        P.lambdaMinNeg (Sum.inr (Sum.inl i)) * S) ∧
    (∀ j : Nd, P.compactIneqOne (Sum.inr (Sum.inr j)) x y z =
      -P.qLoad (Sum.inr j) + P.diagI (Sum.inr j) * (e (Sum.inr j) ^ 2 + f (Sum.inr j) ^ 2) +
        ∑ k ∈ P.graph.neighborFinset (Sum.inr j),
          (P.lineB (Sum.inr j) k * (e (Sum.inr j) * e k + f (Sum.inr j) * f k) +
            P.lineG (Sum.inr j) k * (e (Sum.inr j) * f k - e k * f (Sum.inr j))) -
        P.lambdaMinPos (Sum.inr (Sum.inr j)) * S) ∧
    (∀ j : Nd, P.compactIneqTwo (Sum.inr (Sum.inr j)) x y z =
      P.qLoad (Sum.inr j) - P.diagI (Sum.inr j) * (e (Sum.inr j) ^ 2 + f (Sum.inr j) ^ 2) -
        ∑ k ∈ P.graph.neighborFinset (Sum.inr j),
          (P.lineB (Sum.inr j) k * (e (Sum.inr j) * e k + f (Sum.inr j) * f k) +
            P.lineG (Sum.inr j) k * (e (Sum.inr j) * f k - e k * f (Sum.inr j))) -
        P.lambdaMinNeg (Sum.inr (Sum.inr j)) * S) := by
  intro x y z S
  have hS : quadPairDiff x z = S := by
    rw [quadPairDiff_def, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by
      simp only [x, z, Sum.elim_inl, Sum.elim_inr]
      ring
  obtain ⟨hp, hpd, hq, hqd⟩ := P.linVec_dotProduct p q
  refine ⟨hS, fun i ↦ ?_, fun i ↦ ?_, fun j ↦ ?_, fun j ↦ ?_,
      fun i ↦ ?_, fun i ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩
  · rw [OPFProblem.compactIneqOne_def, P.symmTraceInner_quadMat_vecMulVec]
    dsimp only
    rw [P.activeFlow_eq, hp i, P.rhsVal_inl, hS]
    ring
  · rw [OPFProblem.compactIneqTwo_def, Matrix.symmTraceInner_neg_left,
      P.symmTraceInner_quadMat_vecMulVec]
    dsimp only
    rw [P.activeFlow_eq, hp i, P.rhsVal_inl, hS]
    ring
  · rw [OPFProblem.compactIneqOne_def, P.symmTraceInner_quadMat_vecMulVec]
    dsimp only
    rw [P.activeFlow_eq, hpd j, P.rhsVal_inl, hS]
    ring
  · rw [OPFProblem.compactIneqTwo_def, Matrix.symmTraceInner_neg_left,
      P.symmTraceInner_quadMat_vecMulVec]
    dsimp only
    rw [P.activeFlow_eq, hpd j, P.rhsVal_inl, hS]
    ring
  · rw [OPFProblem.compactIneqOne_def, P.symmTraceInner_quadMat_vecMulVec]
    dsimp only
    rw [P.reactiveFlow_eq, hq i, P.rhsVal_inr, hS]
    have hsum : -∑ k ∈ P.graph.neighborFinset (Sum.inl i),
          (-P.lineB (Sum.inl i) k * (e (Sum.inl i) * e k + f (Sum.inl i) * f k) -
            P.lineG (Sum.inl i) k * (e (Sum.inl i) * f k - e k * f (Sum.inl i))) =
        ∑ k ∈ P.graph.neighborFinset (Sum.inl i),
          (P.lineB (Sum.inl i) k * (e (Sum.inl i) * e k + f (Sum.inl i) * f k) +
            P.lineG (Sum.inl i) k * (e (Sum.inl i) * f k - e k * f (Sum.inl i))) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    linarith
  · rw [OPFProblem.compactIneqTwo_def, Matrix.symmTraceInner_neg_left,
      P.symmTraceInner_quadMat_vecMulVec]
    dsimp only
    rw [P.reactiveFlow_eq, hq i, P.rhsVal_inr, hS]
    have hsum : ∑ k ∈ P.graph.neighborFinset (Sum.inl i),
          (-P.lineB (Sum.inl i) k * (e (Sum.inl i) * e k + f (Sum.inl i) * f k) -
            P.lineG (Sum.inl i) k * (e (Sum.inl i) * f k - e k * f (Sum.inl i))) =
        -∑ k ∈ P.graph.neighborFinset (Sum.inl i),
          (P.lineB (Sum.inl i) k * (e (Sum.inl i) * e k + f (Sum.inl i) * f k) +
            P.lineG (Sum.inl i) k * (e (Sum.inl i) * f k - e k * f (Sum.inl i))) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    linarith
  · rw [OPFProblem.compactIneqOne_def, P.symmTraceInner_quadMat_vecMulVec]
    dsimp only
    rw [P.reactiveFlow_eq, hqd j, P.rhsVal_inr, hS]
    have hsum : -∑ k ∈ P.graph.neighborFinset (Sum.inr j),
          (-P.lineB (Sum.inr j) k * (e (Sum.inr j) * e k + f (Sum.inr j) * f k) -
            P.lineG (Sum.inr j) k * (e (Sum.inr j) * f k - e k * f (Sum.inr j))) =
        ∑ k ∈ P.graph.neighborFinset (Sum.inr j),
          (P.lineB (Sum.inr j) k * (e (Sum.inr j) * e k + f (Sum.inr j) * f k) +
            P.lineG (Sum.inr j) k * (e (Sum.inr j) * f k - e k * f (Sum.inr j))) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    linarith
  · rw [OPFProblem.compactIneqTwo_def, Matrix.symmTraceInner_neg_left,
      P.symmTraceInner_quadMat_vecMulVec]
    dsimp only
    rw [P.reactiveFlow_eq, hqd j, P.rhsVal_inr, hS]
    have hsum : ∑ k ∈ P.graph.neighborFinset (Sum.inr j),
          (-P.lineB (Sum.inr j) k * (e (Sum.inr j) * e k + f (Sum.inr j) * f k) -
            P.lineG (Sum.inr j) k * (e (Sum.inr j) * f k - e k * f (Sum.inr j))) =
        -∑ k ∈ P.graph.neighborFinset (Sum.inr j),
          (P.lineB (Sum.inr j) k * (e (Sum.inr j) * e k + f (Sum.inr j) * f k) +
            P.lineG (Sum.inr j) k * (e (Sum.inr j) * f k - e k * f (Sum.inr j))) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    linarith

end ExpandedInequalities

section SharedWitnessHelpers

private lemma posDef_vecMulVec_add_half_one {ι : Type*} [Finite ι] (x₀ : ι → ℝ) :
    (Matrix.vecMulVec x₀ x₀ + diagMatrix (fun _ ↦ (1 / 2 : ℝ))).PosDef := by
  let _ := Fintype.ofFinite ι
  classical
  have hsymm : (Matrix.vecMulVec x₀ x₀ + diagMatrix (fun _ ↦ (1 / 2 : ℝ))).IsSymm := by
    rw [diagMatrix_eq_diagonal]
    ext a b
    simp [Matrix.vecMulVec_apply, Matrix.diagonal_apply, eq_comm, mul_comm]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr hsymm)
    fun v hv ↦ ?_
  rw [star_trivial, Matrix.add_mulVec, dotProduct_add, diagMatrix_eq_diagonal]
  have h1 : 0 ≤ v ⬝ᵥ (Matrix.vecMulVec x₀ x₀ *ᵥ v) := by
    rw [← star_trivial v]
    exact (Matrix.posSemidef_vecMulVec_self_star x₀).dotProduct_mulVec_nonneg v
  obtain ⟨k, hk⟩ : ∃ k : ι, v k ≠ 0 := by
    by_contra h0; push Not at h0; exact hv (funext h0)
  have h2 : 0 < v ⬝ᵥ (Matrix.diagonal (fun _ : ι ↦ (1 / 2 : ℝ)) *ᵥ v) := by
    simp only [dotProduct, Matrix.mulVec_diagonal]
    have hsum : 0 < ∑ i : ι, (1 / 2 : ℝ) * v i ^ 2 :=
      Finset.sum_pos' (fun i _ ↦ by positivity)
        ⟨k, Finset.mem_univ k, by positivity⟩
    exact hsum.trans_eq (Finset.sum_congr rfl fun i _ ↦ by ring)
  linarith

private lemma symmTraceInner_quadMat_diag_const {Ng Nd : Type*} [Fintype Ng] [Fintype Nd]
    (P : OPFProblem Ng Nd) (r : Constr Ng Nd) (c : ℝ) :
    Matrix.symmTraceInner (P.quadMat r) (diagMatrix (fun _ ↦ c)) =
      match r with
      | Sum.inl b => -P.diagR b * (2 * c)
      | Sum.inr b => P.diagI b * (2 * c) := by
  classical
  have hsym : (diagMatrix (fun _ : XVar Ng Nd ↦ c)).IsSymm := by
    rw [diagMatrix_eq_diagonal]; exact Matrix.isSymm_diagonal _
  rw [P.symmTraceInner_quadMat_of_isSymm r hsym]
  cases r with
  | inl b =>
    dsimp only
    have hsum0 : ∑ k ∈ P.graph.neighborFinset b,
        (P.lineG b k *
          (diagMatrix (fun _ : XVar Ng Nd ↦ c) (Sum.inl b) (Sum.inl k) +
            diagMatrix (fun _ : XVar Ng Nd ↦ c) (Sum.inr b) (Sum.inr k)) -
          P.lineB b k *
          (diagMatrix (fun _ : XVar Ng Nd ↦ c) (Sum.inl b) (Sum.inr k) -
            diagMatrix (fun _ : XVar Ng Nd ↦ c) (Sum.inl k) (Sum.inr b))) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hne : b ≠ k := P.graph.ne_of_adj (by simpa [SimpleGraph.mem_neighborFinset] using hk)
      rw [diagMatrix_apply_ne _ (by simpa using hne),
        diagMatrix_apply_ne _ (by simpa using hne),
        diagMatrix_apply_ne _ (by simp), diagMatrix_apply_ne _ (by simp)]
      ring
    rw [diagMatrix_apply_same, diagMatrix_apply_same, hsum0]
    ring
  | inr b =>
    dsimp only
    have hsum0 : ∑ k ∈ P.graph.neighborFinset b,
        (P.lineB b k *
          (diagMatrix (fun _ : XVar Ng Nd ↦ c) (Sum.inl b) (Sum.inl k) +
            diagMatrix (fun _ : XVar Ng Nd ↦ c) (Sum.inr b) (Sum.inr k)) +
          P.lineG b k *
          (diagMatrix (fun _ : XVar Ng Nd ↦ c) (Sum.inl b) (Sum.inr k) -
            diagMatrix (fun _ : XVar Ng Nd ↦ c) (Sum.inl k) (Sum.inr b))) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hne : b ≠ k := P.graph.ne_of_adj (by simpa [SimpleGraph.mem_neighborFinset] using hk)
      rw [diagMatrix_apply_ne _ (by simpa using hne),
        diagMatrix_apply_ne _ (by simpa using hne),
        diagMatrix_apply_ne _ (by simp), diagMatrix_apply_ne _ (by simp)]
      ring
    rw [diagMatrix_apply_same, diagMatrix_apply_same, hsum0]
    ring

end SharedWitnessHelpers

section TwoBusJointWitness

/-- Non-degenerate 2-bus AC-OPF instance (`Ng = Fin 1`, `Nd = Fin 1`) with a connected graph,
nonzero line conductance/susceptance, shunts, quadratic/linear costs, and strict Primal Slater
interior point. -/
noncomputable def twoBusOPF : OPFProblem (Fin 1) (Fin 1) where
  graph := ⊤
  shuntG := Sum.elim (fun _ ↦ (3 : ℝ)) (fun _ ↦ (2 : ℝ))
  shuntB := Sum.elim (fun _ ↦ (3 : ℝ)) (fun _ ↦ (1 : ℝ))
  lineG := fun _ _ ↦ (2 : ℝ)
  lineB := fun _ _ ↦ (1 : ℝ)
  pLoad := Sum.elim (fun _ ↦ (1 : ℝ)) (fun _ ↦ (-2 : ℝ))
  qLoad := Sum.elim (fun _ ↦ (4 : ℝ)) (fun _ ↦ (1 : ℝ))
  costQuad := fun _ ↦ (2 : ℝ)
  costLin := fun _ ↦ (1 : ℝ)
  vMin := fun _ ↦ (1 / 2 : ℝ)
  vMax := fun _ ↦ (3 : ℝ)
  pMin := fun _ ↦ (0 : ℝ)
  pMax := fun _ ↦ (6 : ℝ)
  qMin := fun _ ↦ (-2 : ℝ)
  qMax := fun _ ↦ (3 : ℝ)

private lemma twoBus_neighbor_inl [DecidableRel twoBusOPF.graph.Adj] :
    twoBusOPF.graph.neighborFinset (Sum.inl 0) = {Sum.inr 0} := by
  ext (i | j)
  · rw [SimpleGraph.mem_neighborFinset]; simp [twoBusOPF, Fin.eq_zero i]
  · rw [SimpleGraph.mem_neighborFinset]; simp [twoBusOPF, Fin.eq_zero j]

private lemma twoBus_neighbor_inr [DecidableRel twoBusOPF.graph.Adj] :
    twoBusOPF.graph.neighborFinset (Sum.inr 0) = {Sum.inl 0} := by
  ext (i | j)
  · rw [SimpleGraph.mem_neighborFinset]; simp [twoBusOPF, Fin.eq_zero i]
  · rw [SimpleGraph.mem_neighborFinset]; simp [twoBusOPF, Fin.eq_zero j]

private lemma twoBus_diagR_inl : twoBusOPF.diagR (Sum.inl 0) = 1 := by
  classical
  rw [twoBusOPF.diagR_eq, twoBus_neighbor_inl]
  simp [twoBusOPF]
  norm_num

private lemma twoBus_diagR_inr : twoBusOPF.diagR (Sum.inr 0) = 0 := by
  classical
  rw [twoBusOPF.diagR_eq, twoBus_neighbor_inr]
  simp [twoBusOPF]

private lemma twoBus_diagI_inl : twoBusOPF.diagI (Sum.inl 0) = 2 := by
  classical
  rw [twoBusOPF.diagI_eq, twoBus_neighbor_inl]
  simp [twoBusOPF]
  norm_num

private lemma twoBus_diagI_inr : twoBusOPF.diagI (Sum.inr 0) = 0 := by
  classical
  rw [twoBusOPF.diagI_eq, twoBus_neighbor_inr]
  simp [twoBusOPF]

private lemma twoBus_activeFlow_inl :
    twoBusOPF.activeFlow (Sum.inl 0) (fun _ ↦ 1) (fun _ ↦ 0) = 3 := by
  classical
  rw [twoBusOPF.activeFlow_eq, twoBus_diagR_inl, twoBus_neighbor_inl]
  simp [twoBusOPF]
  norm_num

private lemma twoBus_activeFlow_inr :
    twoBusOPF.activeFlow (Sum.inr 0) (fun _ ↦ 1) (fun _ ↦ 0) = 2 := by
  classical
  rw [twoBusOPF.activeFlow_eq, twoBus_diagR_inr, twoBus_neighbor_inr]
  simp [twoBusOPF]

private lemma twoBus_reactiveFlow_inl :
    twoBusOPF.reactiveFlow (Sum.inl 0) (fun _ ↦ 1) (fun _ ↦ 0) = -3 := by
  classical
  rw [twoBusOPF.reactiveFlow_eq, twoBus_diagI_inl, twoBus_neighbor_inl]
  simp [twoBusOPF]
  norm_num

private lemma twoBus_reactiveFlow_inr :
    twoBusOPF.reactiveFlow (Sum.inr 0) (fun _ ↦ 1) (fun _ ↦ 0) = -1 := by
  classical
  rw [twoBusOPF.reactiveFlow_eq, twoBus_diagI_inr, twoBus_neighbor_inr]
  simp [twoBusOPF]

/-- Explicit `(OPF)`-feasible point `(e, f, p, q) = (1, 0, 4, 1)` on `twoBusOPF`. -/
theorem twoBusOPF_isOPFFeasible :
    twoBusOPF.IsOPFFeasible (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 4) (fun _ ↦ 1) := by
  rw [OPFProblem.isOPFFeasible_iff]
  refine ⟨fun i ↦ ?_, fun j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_, fun b ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [Fin.eq_zero i, twoBus_activeFlow_inl]
    simp [twoBusOPF]
    norm_num
  · rw [Fin.eq_zero j, twoBus_activeFlow_inr]
    simp [twoBusOPF]
  · rw [Fin.eq_zero i, twoBus_reactiveFlow_inl]
    simp [twoBusOPF]
    norm_num
  · rw [Fin.eq_zero j, twoBus_reactiveFlow_inr]
    simp [twoBusOPF]
  · simp [twoBusOPF]
    norm_num
  · simp [twoBusOPF]
    norm_num
  · simp [twoBusOPF]
    norm_num

/-- Primal Slater matrix `X₀ = x₀ x₀ᵀ + (1/2) I` for `twoBusOPF`. -/
noncomputable def twoBusSlaterX : Matrix (XVar (Fin 1) (Fin 1)) (XVar (Fin 1) (Fin 1)) ℝ :=
  Matrix.vecMulVec (Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)) (Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)) +
    diagMatrix (fun _ ↦ (1 / 2 : ℝ))

/-- Primal Slater generation vector `y₀ = (5, -1)` for `twoBusOPF`. -/
noncomputable def twoBusSlaterY : YVar (Fin 1) → ℝ :=
  Sum.elim (fun _ ↦ (5 : ℝ)) (fun _ ↦ (-1 : ℝ))

/-- `twoBusOPF` satisfies the strict Primal Slater condition `HasSDPPrimalSlater`. -/
theorem twoBusOPF_hasSDPPrimalSlater : twoBusOPF.HasSDPPrimalSlater := by
  classical
  rw [OPFProblem.hasSDPPrimalSlater_iff]
  refine ⟨twoBusSlaterY, twoBusSlaterX, fun r ↦ ?_, fun b ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, ?_⟩
  · obtain ⟨hp, hpd, hq, hqd⟩ :=
      twoBusOPF.linVec_dotProduct (fun _ : Fin 1 ↦ (5 : ℝ)) (fun _ : Fin 1 ↦ (-1 : ℝ))
    have hX : Matrix.symmTraceInner (twoBusOPF.quadMat r) twoBusSlaterX =
        Matrix.symmTraceInner (twoBusOPF.quadMat r)
          (Matrix.vecMulVec (Sum.elim (fun _ ↦ 1) (fun _ ↦ 0))
            (Sum.elim (fun _ ↦ 1) (fun _ ↦ 0))) +
        Matrix.symmTraceInner (twoBusOPF.quadMat r) (diagMatrix (fun _ ↦ (1 / 2 : ℝ))) := by
      simp only [twoBusSlaterX, Matrix.symmTraceInner_add_right]
    rw [hX, twoBusOPF.symmTraceInner_quadMat_vecMulVec, symmTraceInner_quadMat_diag_const]
    rcases r with (i | j) | (i | j)
    · rw [Fin.eq_zero i]
      dsimp only
      rw [twoBus_activeFlow_inl, twoBus_diagR_inl]
      have hli : twoBusOPF.linVec (Sum.inl (Sum.inl 0)) ⬝ᵥ twoBusSlaterY = 5 := hp 0
      rw [hli, twoBusOPF.rhsVal_inl]
      simp [twoBusOPF]
      norm_num
    · rw [Fin.eq_zero j]
      dsimp only
      rw [twoBus_activeFlow_inr, twoBus_diagR_inr]
      have hlj : twoBusOPF.linVec (Sum.inl (Sum.inr 0)) ⬝ᵥ twoBusSlaterY = 0 := hpd 0
      rw [hlj, twoBusOPF.rhsVal_inl]
      simp [twoBusOPF]
    · rw [Fin.eq_zero i]
      dsimp only
      rw [twoBus_reactiveFlow_inl, twoBus_diagI_inl]
      have hli : twoBusOPF.linVec (Sum.inr (Sum.inl 0)) ⬝ᵥ twoBusSlaterY = -1 := hq 0
      rw [hli, twoBusOPF.rhsVal_inr]
      simp [twoBusOPF]
      norm_num
    · rw [Fin.eq_zero j]
      dsimp only
      rw [twoBus_reactiveFlow_inr, twoBus_diagI_inr]
      have hlj : twoBusOPF.linVec (Sum.inr (Sum.inr 0)) ⬝ᵥ twoBusSlaterY = 0 := hqd 0
      rw [hlj, twoBusOPF.rhsVal_inr]
      simp [twoBusOPF]
  · simp [twoBusSlaterX, Matrix.vecMulVec_apply, twoBusOPF]
    norm_num
  · simp [twoBusSlaterY, twoBusOPF]
    norm_num
  · simp [twoBusSlaterY, twoBusOPF]
    norm_num
  · exact posDef_vecMulVec_add_half_one _

/-- Non-vacuous joint satisfaction of `(OPF)` feasibility, Primal Slater, Corollary 1, and
Algorithm 1 root soundness on `twoBusOPF`. -/
theorem twoBusOPF_joint_witness :
    twoBusOPF.IsOPFFeasible (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 4) (fun _ ↦ 1) ∧
    twoBusOPF.HasSDPPrimalSlater ∧
    (∃ d : OPFDualVars (Fin 1) (Fin 1),
      twoBusOPF.IsSDPDualOptimal d ∧
      twoBusOPF.IsBestRelaxParamFeasible d.phi d.gammaPrime ∧
      twoBusOPF.relaxedOPFOptVal d.phi d.gammaPrime = twoBusOPF.bestRelaxOptVal ∧
      twoBusOPF.relaxedOPFOptVal d.phi d.gammaPrime = twoBusOPF.bestRelaxSymmOptVal ∧
      twoBusOPF.relaxedOPFOptVal d.phi d.gammaPrime = twoBusOPF.sdpOptVal ∧
      twoBusOPF.boxRelaxedOPFOptVal d.phi d.gammaPrime twoBusOPF.mcLower twoBusOPF.mcUpper =
        twoBusOPF.sdpOptVal ∧
      twoBusOPF.boxRelaxedOPFOptVal d.phi d.gammaPrime twoBusOPF.mcLower twoBusOPF.mcUpper ≤
        twoBusOPF.opfOptVal) := by
  have hC : ∀ i : Fin 1, 0 ≤ twoBusOPF.costQuad i := fun _ ↦ by simp [twoBusOPF]
  obtain ⟨d, hd, hfeas, _, hrel_best, hrel_symm, hrel_sdp, _⟩ :=
    twoBusOPF.corollary1_of_hasSDPPrimalSlater hC twoBusOPF_hasSDPPrimalSlater
  have hroot := twoBusOPF.copf_root_sound_of_isSDPDualOptimal hC hd
  exact ⟨twoBusOPF_isOPFFeasible, twoBusOPF_hasSDPPrimalSlater,
    ⟨d, hd, hfeas, hrel_best, hrel_symm, hrel_sdp, hroot.2.1, hroot.2.2⟩⟩

end TwoBusJointWitness

section ErrataCounterexamples

/-- Parametric dual family `d(t)` with `γ̄ = γ̲ = -t` illustrating the omission of nonnegativity
constraints in `(D)` (`CompactRelaxationsOfOPF.tex:471`). -/
noncomputable def twoBusErratumDual (t : ℝ) : OPFDualVars (Fin 1) (Fin 1) where
  phi := 0
  gammaBar := fun _ ↦ -t
  gammaUnderline := fun _ ↦ -t
  thetaBarP := 0
  thetaUnderlineP := fun _ ↦ 1
  thetaBarQ := 0
  thetaUnderlineQ := 0
  rho := 0

/-- **Discrepancy 1a (`CompactRelaxationsOfOPF.tex:471`)**: without the nonnegativity constraints
`γ̄, γ̲, θ̄^p, θ̲^p, θ̄^q, θ̲^q ≥ 0` omitted in `(D)`, the LMI `W ⪰ 0` alone
allows `v_D(d(t)) = 5 t → +∞` on the feasible Primal-Slater instance `twoBusOPF`, strictly
exceeding both `v(SDP)` and `v(OPF)`. -/
theorem erratum_dual_unbounded_without_nonneg :
    (∀ t : ℝ, (twoBusOPF.dualBlockMatrix (twoBusErratumDual t)).PosSemidef ∧
      twoBusOPF.sdpDualObjective (twoBusErratumDual t) = 5 * t) ∧
    (∀ M : ℝ, ∃ d : OPFDualVars (Fin 1) (Fin 1),
      (twoBusOPF.dualBlockMatrix d).PosSemidef ∧ M < twoBusOPF.sdpDualObjective d) ∧
    ((twoBusOPF.dualBlockMatrix (twoBusErratumDual 10)).PosSemidef ∧
      twoBusOPF.sdpOptVal < (twoBusOPF.sdpDualObjective (twoBusErratumDual 10) : EReal) ∧
      twoBusOPF.opfOptVal < (twoBusOPF.sdpDualObjective (twoBusErratumDual 10) : EReal)) := by
  have hpsd_obj : ∀ t : ℝ, (twoBusOPF.dualBlockMatrix (twoBusErratumDual t)).PosSemidef ∧
      twoBusOPF.sdpDualObjective (twoBusErratumDual t) = 5 * t := by
    intro t
    have hslack : twoBusOPF.dualLinSlack (twoBusErratumDual t) = 0 := by
      ext (i | i)
      · rw [twoBusOPF.dualLinSlack_inl]
        simp [twoBusErratumDual, twoBusOPF]
      · rw [twoBusOPF.dualLinSlack_inr]
        simp [twoBusErratumDual]
    have hC : ∀ i : Fin 1, 0 ≤ twoBusOPF.costQuad i := fun _ ↦ by simp [twoBusOPF]
    have htop : (twoBusOPF.dualTopBlock (twoBusErratumDual t)).PosSemidef := by
      rw [twoBusOPF.dualTopBlock_posSemidef_iff (twoBusErratumDual t) hC]
      intro y
      rw [hslack, zero_dotProduct, add_zero]
      change 0 ≤ ∑ i : Fin 1, twoBusOPF.costQuad i * y (Sum.inl i) ^ 2 + 0
      rw [add_zero]
      exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hC i) (sq_nonneg _)
    have hbot : (twoBusOPF.dualBotBlock (twoBusErratumDual t)).PosSemidef := by
      classical
      have hgp : (twoBusErratumDual t).gammaPrime = 0 := by
        ext (b | b) <;> simp [twoBusErratumDual]
      have hz : twoBusOPF.dualBotBlock (twoBusErratumDual t) = 0 := by
        rw [OPFProblem.dualBotBlock_def, hgp]
        ext a b
        simp [twoBusErratumDual, diagMatrix_eq_diagonal]
      rw [hz]
      exact Matrix.PosSemidef.zero
    have hW : (twoBusOPF.dualBlockMatrix (twoBusErratumDual t)).PosSemidef := by
      rw [OPFProblem.dualBlockMatrix_def, Matrix.posSemidef_fromBlocks_zero_iff]
      exact ⟨htop, hbot⟩
    have hobj : twoBusOPF.sdpDualObjective (twoBusErratumDual t) = 5 * t := by
      rw [OPFProblem.sdpDualObjective_def, Fintype.sum_sum_type, Fin.sum_univ_one,
        Fin.sum_univ_one, Fin.sum_univ_one]
      simp [twoBusErratumDual, twoBusOPF]
      ring
    exact ⟨hW, hobj⟩
  have hopf_le : twoBusOPF.opfOptVal ≤ ((36 : ℝ) : EReal) := by
    have hle := twoBusOPF.opfOptVal_le_of_feasible twoBusOPF_isOPFFeasible
    have h36 : twoBusOPF.opfObjective (fun _ ↦ 4) = 36 := by
      simp [twoBusOPF]
      norm_num
    simpa only [h36] using hle
  have hsdp_le : twoBusOPF.sdpOptVal ≤ ((36 : ℝ) : EReal) :=
    twoBusOPF.sdpOptVal_le_opfOptVal.trans hopf_le
  have h10 := hpsd_obj 10
  have h50 : twoBusOPF.sdpDualObjective (twoBusErratumDual 10) = 50 := by
    rw [h10.2]; norm_num
  refine ⟨hpsd_obj, fun M ↦ ⟨twoBusErratumDual (|M| / 5 + 1), (hpsd_obj _).1, ?_⟩,
      h10.1, ?_, ?_⟩
  · rw [(hpsd_obj _).2]
    nlinarith [le_abs_self M]
  · exact lt_of_le_of_lt hsdp_le (EReal.coe_lt_coe_iff.mpr (by rw [h50]; norm_num))
  · exact lt_of_le_of_lt hopf_le (EReal.coe_lt_coe_iff.mpr (by rw [h50]; norm_num))

/-- **Discrepancy 1b (`CompactRelaxationsOfOPF.tex:470`)**: in `(D)`, the vector `c` in
`c + θ̄ - θ̲ + ∑ φ_r a_r` (`L462-463`) has dimension `2 |N_g|`, whereas `L470` prints
`c = (\mathbf{c}, \mathbf{0}_{|N_g| + 2n})`, giving length `|N_g| + (|N_g| + 2n) = 2|N_g| + 2n`
(or `|N_g| + 2n`), neither matching `2|N_g|` on any nonempty network. -/
theorem erratum_dual_c_dim_mismatch {Ng Nd : Type*} [Fintype Ng] [Fintype Nd]
    [Nonempty (Bus Ng Nd)] :
    Fintype.card (YVar Ng) ≠ Fintype.card Ng + 2 * Fintype.card (Bus Ng Nd) ∧
    Fintype.card (YVar Ng) ≠
      Fintype.card Ng + (Fintype.card Ng + 2 * Fintype.card (Bus Ng Nd)) := by
  have hbus : 0 < Fintype.card (Bus Ng Nd) := Fintype.card_pos
  have hy : Fintype.card (YVar Ng) = 2 * Fintype.card Ng := by
    rw [Fintype.card_sum, two_mul]
  have hbn : Fintype.card (Bus Ng Nd) = Fintype.card Ng + Fintype.card Nd := Fintype.card_sum
  omega

/-- Valid 1-bus Primal-Slater AC-OPF instance (`Ng = Fin 1`, `Nd = Empty`) with `shuntG = -1` and
`shuntB = -1`, making `A_{inl (inl 0)} = I` and `A_{inr (inl 0)} = -I`. -/
noncomputable def oneBusOPF : OPFProblem (Fin 1) Empty where
  graph := ⊥
  shuntG := fun _ ↦ (-1 : ℝ)
  shuntB := fun _ ↦ (-1 : ℝ)
  lineG := fun _ _ ↦ 0
  lineB := fun _ _ ↦ 0
  pLoad := fun _ ↦ 1
  qLoad := fun _ ↦ 0
  costQuad := fun _ ↦ 1
  costLin := fun _ ↦ 0
  vMin := fun _ ↦ (1 / 2 : ℝ)
  vMax := fun _ ↦ 3
  pMin := fun _ ↦ -2
  pMax := fun _ ↦ 2
  qMin := fun _ ↦ -1
  qMax := fun _ ↦ 3

private lemma oneBus_neighbor_empty [DecidableRel oneBusOPF.graph.Adj]
    (b : Bus (Fin 1) Empty) :
    oneBusOPF.graph.neighborFinset b = ∅ := by
  ext k
  rw [SimpleGraph.mem_neighborFinset]
  simp [oneBusOPF]

private lemma oneBus_diagR : oneBusOPF.diagR (Sum.inl 0) = -1 := by
  classical
  rw [oneBusOPF.diagR_eq, oneBus_neighbor_empty]
  simp [oneBusOPF]

private lemma oneBus_diagI : oneBusOPF.diagI (Sum.inl 0) = -1 := by
  classical
  rw [oneBusOPF.diagI_eq, oneBus_neighbor_empty]
  simp [oneBusOPF]

private lemma oneBus_activeFlow (e f : Bus (Fin 1) Empty → ℝ) :
    oneBusOPF.activeFlow (Sum.inl 0) e f = -(e (Sum.inl 0) ^ 2 + f (Sum.inl 0) ^ 2) := by
  classical
  rw [oneBusOPF.activeFlow_eq, oneBus_diagR, oneBus_neighbor_empty]
  simp

private lemma oneBus_reactiveFlow (e f : Bus (Fin 1) Empty → ℝ) :
    oneBusOPF.reactiveFlow (Sum.inl 0) e f = e (Sum.inl 0) ^ 2 + f (Sum.inl 0) ^ 2 := by
  classical
  rw [oneBusOPF.reactiveFlow_eq, oneBus_diagI, oneBus_neighbor_empty]
  simp

/-- Primal Slater matrix `X₁ = x₁ x₁ᵀ + (1/2) I` for `oneBusOPF`. -/
noncomputable def oneBusSlaterX : Matrix (XVar (Fin 1) Empty) (XVar (Fin 1) Empty) ℝ :=
  Matrix.vecMulVec (Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)) (Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)) +
    diagMatrix (fun _ ↦ (1 / 2 : ℝ))

/-- Primal Slater generation vector `y₁ = (-1, 2)` for `oneBusOPF`. -/
noncomputable def oneBusSlaterY : YVar (Fin 1) → ℝ :=
  Sum.elim (fun _ ↦ (-1 : ℝ)) (fun _ ↦ (2 : ℝ))

/-- **Discrepancy 2 (`CompactRelaxationsOfOPF.tex:427-436`)**: on the valid `(OPF)` and
Primal-Slater `(SDP)`-feasible instance `oneBusOPF`:
1. `λ_r > 0` (`A_{inl (inl 0)} ≻ 0`), refuting `λ_r ≤ 0` (`L427`);
2. `λ_r ∑ X_{i,i} > 0` and `-λ_r ∑ X_{i,i} < 0`, refuting `L427` and `L430`;
3. `⟨-A_{inl (inl 0)}, X₁⟩ < 0`, refuting `⟨-A_r, X⟩ ≥ 0` (`L435`);
4. `⟨A_{inr (inl 0)}, X₁⟩ < 0`, refuting `⟨A_r, X⟩ ≥ 0` (`L430`);
5. `λ'_r > 0` and `-λ'_r ∑ X_{i,i} < 0` at `r = inr (inl 0)`, refuting `-λ'_r ∑ X_{i,i} ≥ 0`
   (`L435`);
while the repaired Hammer–Rubin inequalities `compactIneqOne/Two ≤ 0` at `(0, y₁, diag X₁)`
hold for every `r`. -/
theorem erratum_thm1_trace_slips :
    oneBusOPF.IsOPFFeasible (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 1) ∧
    oneBusOPF.HasSDPPrimalSlater ∧
    oneBusOPF.IsSDPFeasible oneBusSlaterY (Matrix.vecMulVec oneBusSlaterY oneBusSlaterY)
      oneBusSlaterX ∧
    0 < oneBusOPF.lambdaMinPos (Sum.inl (Sum.inl 0)) ∧
    0 < oneBusOPF.lambdaMinPos (Sum.inl (Sum.inl 0)) * oneBusSlaterX.trace ∧
    -oneBusOPF.lambdaMinPos (Sum.inl (Sum.inl 0)) * oneBusSlaterX.trace < 0 ∧
    Matrix.symmTraceInner (-oneBusOPF.quadMat (Sum.inl (Sum.inl 0))) oneBusSlaterX < 0 ∧
    Matrix.symmTraceInner (oneBusOPF.quadMat (Sum.inr (Sum.inl 0))) oneBusSlaterX < 0 ∧
    0 < oneBusOPF.lambdaMinNeg (Sum.inr (Sum.inl 0)) ∧
    -oneBusOPF.lambdaMinNeg (Sum.inr (Sum.inl 0)) * oneBusSlaterX.trace < 0 ∧
    (∀ r : Constr (Fin 1) Empty,
      oneBusOPF.compactIneqOne r 0 oneBusSlaterY (fun k ↦ oneBusSlaterX k k) ≤ 0 ∧
      oneBusOPF.compactIneqTwo r 0 oneBusSlaterY (fun k ↦ oneBusSlaterX k k) ≤ 0) := by
  classical
  have hopf : oneBusOPF.IsOPFFeasible (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 1) := by
    rw [OPFProblem.isOPFFeasible_iff]
    refine ⟨fun i ↦ ?_, fun j ↦ Empty.elim j, fun i ↦ ?_, fun j ↦ Empty.elim j,
        fun b ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
    · rw [Fin.eq_zero i, oneBus_activeFlow]; simp [oneBusOPF]
    · rw [Fin.eq_zero i, oneBus_reactiveFlow]; simp [oneBusOPF]
    · rcases b with b | b
      · simp [oneBusOPF]; norm_num
      · exact Empty.elim b
    · simp [oneBusOPF]
    · simp [oneBusOPF]
  have heq : ∀ r : Constr (Fin 1) Empty,
      Matrix.symmTraceInner (oneBusOPF.quadMat r) oneBusSlaterX +
        oneBusOPF.linVec r ⬝ᵥ oneBusSlaterY = oneBusOPF.rhsVal r := by
    intro r
    obtain ⟨hp, hpd, hq, hqd⟩ :=
      oneBusOPF.linVec_dotProduct (fun _ : Fin 1 ↦ (-1 : ℝ)) (fun _ : Fin 1 ↦ (2 : ℝ))
    have hX : Matrix.symmTraceInner (oneBusOPF.quadMat r) oneBusSlaterX =
        Matrix.symmTraceInner (oneBusOPF.quadMat r)
          (Matrix.vecMulVec (Sum.elim (fun _ ↦ 1) (fun _ ↦ 0))
            (Sum.elim (fun _ ↦ 1) (fun _ ↦ 0))) +
        Matrix.symmTraceInner (oneBusOPF.quadMat r) (diagMatrix (fun _ ↦ (1 / 2 : ℝ))) := by
      simp only [oneBusSlaterX, Matrix.symmTraceInner_add_right]
    rw [hX, oneBusOPF.symmTraceInner_quadMat_vecMulVec, symmTraceInner_quadMat_diag_const]
    rcases r with (i | j) | (i | j)
    · rw [Fin.eq_zero i]
      dsimp only
      rw [oneBus_activeFlow, oneBus_diagR]
      have hli : oneBusOPF.linVec (Sum.inl (Sum.inl 0)) ⬝ᵥ oneBusSlaterY = -1 := hp 0
      rw [hli, oneBusOPF.rhsVal_inl]; simp [oneBusOPF]
    · exact Empty.elim j
    · rw [Fin.eq_zero i]
      dsimp only
      rw [oneBus_reactiveFlow, oneBus_diagI]
      have hli : oneBusOPF.linVec (Sum.inr (Sum.inl 0)) ⬝ᵥ oneBusSlaterY = 2 := hq 0
      rw [hli, oneBusOPF.rhsVal_inr]; simp [oneBusOPF]; norm_num
    · exact Empty.elim j
  have hXpd : oneBusSlaterX.PosDef := posDef_vecMulVec_add_half_one _
  have hslater : oneBusOPF.HasSDPPrimalSlater := by
    rw [OPFProblem.hasSDPPrimalSlater_iff]
    refine ⟨oneBusSlaterY, oneBusSlaterX, heq, fun b ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, hXpd⟩
    · rcases b with b | b
      · simp [oneBusSlaterX, Matrix.vecMulVec_apply, oneBusOPF]
        norm_num
      · exact Empty.elim b
    · simp [oneBusSlaterY, oneBusOPF]; norm_num
    · simp [oneBusSlaterY, oneBusOPF]; norm_num
  have hsdp : oneBusOPF.IsSDPFeasible oneBusSlaterY (Matrix.vecMulVec oneBusSlaterY oneBusSlaterY)
      oneBusSlaterX := by
    rw [OPFProblem.isSDPFeasible_iff]
    refine ⟨heq, fun b ↦ ?_, fun i ↦ ?_, fun i ↦ ?_,
        posSemidef_liftYBlock_vecMulVec oneBusSlaterY, hXpd.posSemidef⟩
    · rcases b with b | b
      · simp [oneBusSlaterX, Matrix.vecMulVec_apply, oneBusOPF]
        norm_num
      · exact Empty.elim b
    · simp [oneBusSlaterY, oneBusOPF]; norm_num
    · simp [oneBusSlaterY, oneBusOPF]; norm_num
  have hlamPos : 0 < oneBusOPF.lambdaMinPos (Sum.inl (Sum.inl 0)) := by
    rw [oneBusOPF.lambdaMinPos_eq]
    refine Matrix.PosDef.minEigenvalue_pos ?_
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (oneBusOPF.isHermitian_quadMat (Sum.inl (Sum.inl 0))) fun v hv ↦ ?_
    rw [star_trivial, ← symmTraceInner_vecMulVec (oneBusOPF.isSymm_quadMat _)]
    have hv_elim : v = Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) := by
      ext (_ | _) <;> rfl
    conv_rhs => rw [hv_elim]
    rw [oneBusOPF.symmTraceInner_quadMat_vecMulVec]
    dsimp only
    rw [oneBus_activeFlow, neg_neg]
    obtain ⟨k, hk⟩ : ∃ k : XVar (Fin 1) Empty, v k ≠ 0 := by
      by_contra h0; push Not at h0; exact hv (funext h0)
    rcases k with (k | k) | (k | k)
    · rw [Fin.eq_zero k] at hk
      dsimp; positivity
    · exact Empty.elim k
    · rw [Fin.eq_zero k] at hk
      dsimp; positivity
    · exact Empty.elim k
  have hlamNeg : 0 < oneBusOPF.lambdaMinNeg (Sum.inr (Sum.inl 0)) := by
    rw [oneBusOPF.lambdaMinNeg_eq]
    refine Matrix.PosDef.minEigenvalue_pos ?_
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (oneBusOPF.isHermitian_quadMat (Sum.inr (Sum.inl 0))).neg fun v hv ↦ ?_
    rw [star_trivial, Matrix.neg_mulVec, dotProduct_neg,
      ← symmTraceInner_vecMulVec (oneBusOPF.isSymm_quadMat _)]
    have hv_elim : v = Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) := by
      ext (_ | _) <;> rfl
    conv_rhs => rw [hv_elim]
    rw [oneBusOPF.symmTraceInner_quadMat_vecMulVec]
    dsimp only
    rw [oneBus_reactiveFlow, neg_neg]
    obtain ⟨k, hk⟩ : ∃ k : XVar (Fin 1) Empty, v k ≠ 0 := by
      by_contra h0; push Not at h0; exact hv (funext h0)
    rcases k with (k | k) | (k | k)
    · rw [Fin.eq_zero k] at hk
      dsimp; positivity
    · exact Empty.elim k
    · rw [Fin.eq_zero k] at hk
      dsimp; positivity
    · exact Empty.elim k
  have htr : oneBusSlaterX.trace = 2 := by
    simp only [oneBusSlaterX, Matrix.trace, Matrix.diag_apply, Matrix.add_apply,
      Matrix.vecMulVec_apply, diagMatrix_apply_same]
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fin.sum_univ_one]
    simp only [Fintype.sum_empty, add_zero, Sum.elim_inl, Sum.elim_inr]
    norm_num
  have htrA1 : Matrix.symmTraceInner (oneBusOPF.quadMat (Sum.inl (Sum.inl 0))) oneBusSlaterX =
      2 := by
    simp only [oneBusSlaterX, Matrix.symmTraceInner_add_right]
    rw [oneBusOPF.symmTraceInner_quadMat_vecMulVec, symmTraceInner_quadMat_diag_const]
    dsimp only
    rw [oneBus_activeFlow, oneBus_diagR]
    norm_num
  have htrA2 : Matrix.symmTraceInner (oneBusOPF.quadMat (Sum.inr (Sum.inl 0))) oneBusSlaterX =
      -2 := by
    simp only [oneBusSlaterX, Matrix.symmTraceInner_add_right]
    rw [oneBusOPF.symmTraceInner_quadMat_vecMulVec, symmTraceInner_quadMat_diag_const]
    dsimp only
    rw [oneBus_reactiveFlow, oneBus_diagI]
    norm_num
  have hrep : ∀ r : Constr (Fin 1) Empty,
      oneBusOPF.compactIneqOne r 0 oneBusSlaterY (fun k ↦ oneBusSlaterX k k) ≤ 0 ∧
      oneBusOPF.compactIneqTwo r 0 oneBusSlaterY (fun k ↦ oneBusSlaterX k k) ≤ 0 := by
    have hrel := oneBusOPF.isRelaxedOPFFeasible_zero_diag_of_isSDPFeasible hsdp
    rw [OPFProblem.isRelaxedOPFFeasible_iff] at hrel
    exact hrel.2.2.2.1
  refine ⟨hopf, hslater, hsdp, hlamPos, ?_, ?_, ?_, ?_, hlamNeg, ?_, hrep⟩
  · rw [htr]; linarith
  · rw [htr]; linarith
  · rw [Matrix.symmTraceInner_neg_left, htrA1]; norm_num
  · rw [htrA2]; norm_num
  · rw [htr]; linarith

/-- **Discrepancy 3 (`CompactRelaxationsOfOPF.tex:400-403`)**: on the valid `(OPF)`-feasible and
`(SDP)`-feasible solution `(e, f, p, q) = (1, 0, 4, 1)` of `twoBusOPF`, all four literal
expanded SDP equality equations printed at `L400-403` fail (`-5 ≠ -1`, `-2 ≠ 2`, `2 ≠ -4`,
`1 ≠ -1`), while the true compact equations `⟨A_r, X⟩ + a_rᵀ y = b_r` (`L383`) hold. -/
theorem erratum_sdp_expansion_sign_flips :
    let e : Bus (Fin 1) (Fin 1) → ℝ := fun _ ↦ 1
    let f : Bus (Fin 1) (Fin 1) → ℝ := fun _ ↦ 0
    let p : Fin 1 → ℝ := fun _ ↦ 4
    let q : Fin 1 → ℝ := fun _ ↦ 1
    let X : Matrix (XVar (Fin 1) (Fin 1)) (XVar (Fin 1) (Fin 1)) ℝ :=
      Matrix.vecMulVec (Sum.elim e f) (Sum.elim e f)
    let y : YVar (Fin 1) → ℝ := Sum.elim p q
    let _ := Classical.decRel twoBusOPF.graph.Adj
    twoBusOPF.IsSDPFeasible y (Matrix.vecMulVec y y) X ∧
    (∀ r : Constr (Fin 1) (Fin 1),
      Matrix.symmTraceInner (twoBusOPF.quadMat r) X + twoBusOPF.linVec r ⬝ᵥ y =
        twoBusOPF.rhsVal r) ∧
    (-(p 0) + twoBusOPF.diagR (Sum.inl 0) *
        (X (Sum.inl (Sum.inl 0)) (Sum.inl (Sum.inl 0)) +
          X (Sum.inr (Sum.inl 0)) (Sum.inr (Sum.inl 0))) -
        ∑ k ∈ twoBusOPF.graph.neighborFinset (Sum.inl 0),
          (twoBusOPF.lineG (Sum.inl 0) k *
            (X (Sum.inl (Sum.inl 0)) (Sum.inl k) + X (Sum.inr (Sum.inl 0)) (Sum.inr k)) -
            twoBusOPF.lineB (Sum.inl 0) k *
            (X (Sum.inl (Sum.inl 0)) (Sum.inr k) - X (Sum.inl k) (Sum.inr (Sum.inl 0)))) ≠
      -twoBusOPF.pLoad (Sum.inl 0)) ∧
    (twoBusOPF.diagR (Sum.inr 0) *
        (X (Sum.inl (Sum.inr 0)) (Sum.inl (Sum.inr 0)) +
          X (Sum.inr (Sum.inr 0)) (Sum.inr (Sum.inr 0))) -
        ∑ k ∈ twoBusOPF.graph.neighborFinset (Sum.inr 0),
          (twoBusOPF.lineG (Sum.inr 0) k *
            (X (Sum.inl (Sum.inr 0)) (Sum.inl k) + X (Sum.inr (Sum.inr 0)) (Sum.inr k)) -
            twoBusOPF.lineB (Sum.inr 0) k *
            (X (Sum.inl (Sum.inr 0)) (Sum.inr k) - X (Sum.inl k) (Sum.inr (Sum.inr 0)))) ≠
      -twoBusOPF.pLoad (Sum.inr 0)) ∧
    (-(q 0) + twoBusOPF.diagI (Sum.inl 0) *
        (X (Sum.inl (Sum.inl 0)) (Sum.inl (Sum.inl 0)) +
          X (Sum.inr (Sum.inl 0)) (Sum.inr (Sum.inl 0))) -
        ∑ k ∈ twoBusOPF.graph.neighborFinset (Sum.inl 0),
          (-twoBusOPF.lineB (Sum.inl 0) k *
            (X (Sum.inl (Sum.inl 0)) (Sum.inl k) + X (Sum.inr (Sum.inl 0)) (Sum.inr k)) -
            twoBusOPF.lineG (Sum.inl 0) k *
            (X (Sum.inl (Sum.inl 0)) (Sum.inr k) - X (Sum.inl k) (Sum.inr (Sum.inl 0)))) ≠
      -twoBusOPF.qLoad (Sum.inl 0)) ∧
    (twoBusOPF.diagI (Sum.inr 0) *
        (X (Sum.inl (Sum.inr 0)) (Sum.inl (Sum.inr 0)) +
          X (Sum.inr (Sum.inr 0)) (Sum.inr (Sum.inr 0))) -
        ∑ k ∈ twoBusOPF.graph.neighborFinset (Sum.inr 0),
          (-twoBusOPF.lineB (Sum.inr 0) k *
            (X (Sum.inl (Sum.inr 0)) (Sum.inl k) + X (Sum.inr (Sum.inr 0)) (Sum.inr k)) -
            twoBusOPF.lineG (Sum.inr 0) k *
            (X (Sum.inl (Sum.inr 0)) (Sum.inr k) - X (Sum.inl k) (Sum.inr (Sum.inr 0)))) ≠
      -twoBusOPF.qLoad (Sum.inr 0)) := by
  classical
  intro e f p q X y
  have hsdp := twoBusOPF.isSDPFeasible_of_isOPFFeasible twoBusOPF_isOPFFeasible
  have heq := ((OPFProblem.isSDPFeasible_iff _ _ _ _).mp hsdp).1
  refine ⟨hsdp, heq, ?_, ?_, ?_, ?_⟩
  · rw [twoBus_diagR_inl, twoBus_neighbor_inl]
    simp [e, f, p, X, twoBusOPF, Matrix.vecMulVec_apply]
    norm_num
  · rw [twoBus_diagR_inr, twoBus_neighbor_inr]
    simp [e, f, X, twoBusOPF, Matrix.vecMulVec_apply]
    norm_num
  · rw [twoBus_diagI_inl, twoBus_neighbor_inl]
    simp [e, f, q, X, twoBusOPF, Matrix.vecMulVec_apply]
    norm_num
  · rw [twoBus_diagI_inr, twoBus_neighbor_inr]
    simp [e, f, X, twoBusOPF, Matrix.vecMulVec_apply]
    norm_num

end ErrataCounterexamples

end Papers.arxiv_2105_00453
