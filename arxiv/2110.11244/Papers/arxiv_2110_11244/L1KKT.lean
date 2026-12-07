module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elizabeth Foster, Amritanshu Pandey, Larry
   Pileggi, "Three-Phase Infeasibility Analysis for Distribution Grid Studies",
   arXiv:2110.11244, https://arxiv.org/abs/2110.11244, DOI:
   https://doi.org/10.1016/j.epsr.2022.108486. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.MFCQ
public import Papers.arxiv_2110_11244.SplitL1Calculus

import Papers.arxiv_2110_11244.ZeroSlackEquivalence

/-!
# Three-Phase Infeasibility Analysis: Split-Source $L_1$ KKT Characterization and MFCQ

Karush–Kuhn–Tucker (KKT) characterization, unconditional Mangasarian–Fromovitz constraint
qualification (MFCQ), KKT multiplier necessity at local minimizers, and strict MFCQ-without-LICQ
separation on an unbalanced three-phase saddle-node AC network for `splitL1NLP` and `splitL1PQNLP`.

## Main declarations

- `Papers.arxiv_2110_11244.isKKTPoint_splitL1NLP_iff`,
  `Papers.arxiv_2110_11244.isKKTPoint_splitL1PQNLP_iff`
- `Papers.arxiv_2110_11244.splitL1NLP_hasMFCQ`,
  `Papers.arxiv_2110_11244.splitL1PQNLP_hasMFCQ`
- `Papers.arxiv_2110_11244.exists_isKKTPoint_splitL1NLP_of_isLocalMinOn`,
  `Papers.arxiv_2110_11244.exists_isKKTPoint_splitL1PQNLP_of_isLocalMinOn`
- `Papers.arxiv_2110_11244.not_hasLICQ_splitL1PQNLP_of_isPQNetworkStationary`,
  `Papers.arxiv_2110_11244.exists_splitL1PQNLP_hasMFCQ_not_hasLICQ_threePhase`

## Source correspondence

Anchored to `arXiv:2110.11244` (`arXiv:2110.11244`, `v1`):

- `Methodology.tex` (lines 116–154): KKT optimality conditions and constraint qualification for the
  split-source $L_1$ TPIA formulation.

## Formalization Notes

None.
-/

public section

open Filter Set Optimization
open scoped Topology BigOperators Matrix

namespace Papers.arxiv_2110_11244

/-! ### 3. KKT Point Characterization, Unconditional MFCQ, and Necessity -/

section KKTAndMFCQ
variable {ι : Type*}

private lemma splitBranch_forall_nonneg (a1 a2 a3 a4 : ι → ℝ) :
    (∀ j : SplitBranch × ι, 0 ≤ splitBranchVec a1 a2 a3 a4 j) ↔
      ∀ i, 0 ≤ a1 i ∧ 0 ≤ a2 i ∧ 0 ≤ a3 i ∧ 0 ≤ a4 i := by
  rw [Prod.forall, forall_comm]
  exact forall_congr' fun _ ↦ SplitBranch.forall_iff _

private lemma splitBranch_forall_mul_eq_zero (a1 a2 a3 a4 b1 b2 b3 b4 : ι → ℝ) :
    (∀ j : SplitBranch × ι,
      splitBranchVec a1 a2 a3 a4 j * splitBranchVec b1 b2 b3 b4 j = 0) ↔
      ∀ i, a1 i * b1 i = 0 ∧ a2 i * b2 i = 0 ∧ a3 i * b3 i = 0 ∧ a4 i * b4 i = 0 := by
  rw [Prod.forall, forall_comm]
  refine forall_congr' fun i ↦ ?_
  rw [SplitBranch.forall_iff]
  rfl

private lemma splitBranchVec_unpack (lam : SplitBranch × ι → ℝ) :
    lam = splitBranchVec (fun i ↦ lam (.realPos, i)) (fun i ↦ lam (.realNeg, i))
      (fun i ↦ lam (.imagPos, i)) (fun i ↦ lam (.imagNeg, i)) := by
  ext ⟨b, i⟩; cases b <;> rfl

private lemma eq_zero_of_split_slack_eval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [DecidableEq ι] (eqCon : ι ⊕ ι → E → ℝ) (x : E) (eL eR : ι → E)
    (hL : ∀ i k, fderiv ℝ (eqCon (.inl i)) x (eL k) = -Pi.single (M := fun _ ↦ ℝ) k 1 i)
    (hR : ∀ i k, fderiv ℝ (eqCon (.inr i)) x (eL k) = 0)
    (hL' : ∀ i k, fderiv ℝ (eqCon (.inl i)) x (eR k) = 0)
    (hR' : ∀ i k, fderiv ℝ (eqCon (.inr i)) x (eR k) = -Pi.single (M := fun _ ↦ ℝ) k 1 i) :
    LinearIndependent ℝ (fun c : ι ⊕ ι ↦ fderiv ℝ (eqCon c) x) := by
  refine linearIndependent_iff'.2 fun s μ hsum c hc ↦ ?_
  have h0 (v : E) : (∑ d ∈ s, μ d * fderiv ℝ (eqCon d) x v) = 0 := by
    simpa [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul] using
      congr_arg (fun L : StrongDual ℝ E ↦ L v) hsum
  cases c with
  | inl k =>
    have hk := h0 (eL k)
    have hterm : ∀ d ∈ s, μ d * fderiv ℝ (eqCon d) x (eL k) =
        if d = .inl k then -μ (.inl k) else 0 := fun d _ ↦ by
      cases d with
      | inl i =>
        rw [hL i k]
        by_cases hik : i = k
        · subst hik; simp
        · simp [hik]
      | inr i => simp [hR i k]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq'] at hk
    simp only [hc, ↓reduceIte] at hk
    linarith
  | inr k =>
    have hk := h0 (eR k)
    have hterm : ∀ d ∈ s, μ d * fderiv ℝ (eqCon d) x (eR k) =
        if d = .inr k then -μ (.inr k) else 0 := fun d _ ↦ by
      cases d with
      | inl i => simp [hL' i k]
      | inr i =>
        rw [hR' i k]
        by_cases hik : i = k
        · subst hik; simp
        · simp [hik]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq'] at hk
    simp only [hc, ↓reduceIte] at hk
    linarith

variable [Fintype ι]

/-- Exact equivalence between `IsKKTPoint` for `splitL1NLP` and primal feasibility, dual
nonnegativity, branch complementarity, branch stationarity, and `IsNetworkStationary`. -/
theorem isKKTPoint_splitL1NLP_iff (net : ACNetwork ι)
    {ifRPos ifRNeg ifIPos ifINeg vR vI q : ι → ℝ} (hV : IsNonvanishingVoltage vR vI)
    (lamR lamI muRPos muRNeg muIPos muINeg : ι → ℝ) :
    (splitL1NLP net).IsKKTPoint (ifRPos, ifRNeg, ifIPos, ifINeg, vR, vI, q)
        (Sum.elim (-lamR) (-lamI)) (splitBranchVec muRPos muRNeg muIPos muINeg) ↔
      IsSplitL1Feasible net ifRPos ifRNeg ifIPos ifINeg vR vI q ∧
      (∀ i, 0 ≤ muRPos i ∧ 0 ≤ muRNeg i ∧ 0 ≤ muIPos i ∧ 0 ≤ muINeg i) ∧
      (∀ i, muRPos i * ifRPos i = 0 ∧ muRNeg i * ifRNeg i = 0 ∧
        muIPos i * ifIPos i = 0 ∧ muINeg i * ifINeg i = 0) ∧
      IsRepairedSplitL1BranchStationary lamR lamI muRPos muRNeg muIPos muINeg ∧
      IsNetworkStationary net vR vI q lamR lamI := by
  rw [(splitL1NLP net).isKKTPoint_iff_fderiv_lagrangian (Sum.elim (-lamR) (-lamI))
      (splitBranchVec muRPos muRNeg muIPos muINeg)
      ((contDiffAt_splitL1NLP_obj net _).differentiableAt one_ne_zero)
      (fun c ↦ (contDiffAt_splitL1NLP_eqCon net hV c).differentiableAt one_ne_zero)
      (fun j ↦ (contDiffAt_splitL1NLP_ineqCon net j _).differentiableAt one_ne_zero),
    show (fun y : SplitL1Primal ι ↦ (splitL1NLP net).lagrangian y
        (Sum.elim (-lamR) (-lamI)) (splitBranchVec muRPos muRNeg muIPos muINeg)) =
      fun y ↦ repairedSplitL1Lagrangian net y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2.1
        y.2.2.2.2.2.1 y.2.2.2.2.2.2 lamR lamI muRPos muRNeg muIPos muINeg from
      funext fun ⟨a1, a2, a3, a4, b1, b2, b3⟩ ↦
        splitL1NLP_lagrangian_eq net a1 a2 a3 a4 b1 b2 b3 lamR lamI muRPos muRNeg muIPos muINeg,
    fderiv_repairedSplitL1Lagrangian_eq_zero_iff net hV,
    ← isSplitL1Feasible_iff_splitL1NLP_isFeasible net hV,
    splitBranch_forall_nonneg]
  simp only [splitL1NLP_ineqCon]
  rw [splitBranch_forall_mul_eq_zero]

/-- Exact equivalence between `IsKKTPoint` for `splitL1PQNLP` and PQ-bus primal feasibility,
dual nonnegativity, branch complementarity, branch stationarity, and `IsPQNetworkStationary`. -/
theorem isKKTPoint_splitL1PQNLP_iff (net : ACNetwork ι)
    {ifRPos ifRNeg ifIPos ifINeg vR vI : ι → ℝ} (hV : IsNonvanishingVoltage vR vI)
    (lamR lamI muRPos muRNeg muIPos muINeg : ι → ℝ) :
    (splitL1PQNLP net).IsKKTPoint (ifRPos, ifRNeg, ifIPos, ifINeg, vR, vI)
        (Sum.elim (-lamR) (-lamI)) (splitBranchVec muRPos muRNeg muIPos muINeg) ↔
      IsSplitL1PQFeasible net ifRPos ifRNeg ifIPos ifINeg vR vI ∧
      (∀ i, 0 ≤ muRPos i ∧ 0 ≤ muRNeg i ∧ 0 ≤ muIPos i ∧ 0 ≤ muINeg i) ∧
      (∀ i, muRPos i * ifRPos i = 0 ∧ muRNeg i * ifRNeg i = 0 ∧
        muIPos i * ifIPos i = 0 ∧ muINeg i * ifINeg i = 0) ∧
      IsRepairedSplitL1BranchStationary lamR lamI muRPos muRNeg muIPos muINeg ∧
      IsPQNetworkStationary net vR vI lamR lamI := by
  rw [(splitL1PQNLP net).isKKTPoint_iff_fderiv_lagrangian (Sum.elim (-lamR) (-lamI))
      (splitBranchVec muRPos muRNeg muIPos muINeg)
      ((contDiffAt_splitL1PQNLP_obj net _).differentiableAt one_ne_zero)
      (fun c ↦ (contDiffAt_splitL1PQNLP_eqCon net hV c).differentiableAt one_ne_zero)
      (fun j ↦ (contDiffAt_splitL1PQNLP_ineqCon net j _).differentiableAt one_ne_zero),
    show (fun y : SplitL1PQPrimal ι ↦ (splitL1PQNLP net).lagrangian y
        (Sum.elim (-lamR) (-lamI)) (splitBranchVec muRPos muRNeg muIPos muINeg)) =
      fun y ↦ repairedSplitL1Lagrangian net y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2.1
        y.2.2.2.2.2 net.reactivePower lamR lamI muRPos muRNeg muIPos muINeg from
      funext fun ⟨a1, a2, a3, a4, b1, b2⟩ ↦
        splitL1PQNLP_lagrangian_eq net a1 a2 a3 a4 b1 b2 lamR lamI muRPos muRNeg muIPos muINeg,
    fderiv_repairedSplitL1Lagrangian_pq_eq_zero_iff net hV,
    ← isSplitL1PQFeasible_iff_splitL1PQNLP_isFeasible net hV,
    splitBranch_forall_nonneg]
  simp only [splitL1PQNLP_ineqCon]
  rw [splitBranch_forall_mul_eq_zero]

/-- **Unconditional MFCQ for `splitL1NLP`**: at every nonvanishing-voltage point, equality
constraint Fréchet derivatives are linearly independent via the `(ifRPos, ifIPos)` columns, and
the simultaneous positive-and-negative slack perturbation `(1, 1, 1, 1, 0, 0, 0)` annihilates all
equality constraints while being strictly positive on all nonnegativity constraints. -/
theorem splitL1NLP_hasMFCQ (net : ACNetwork ι)
    (ifRPos ifRNeg ifIPos ifINeg vR vI q : ι → ℝ) (hV : IsNonvanishingVoltage vR vI) :
    (splitL1NLP net).HasMFCQ (ifRPos, ifRNeg, ifIPos, ifINeg, vR, vI, q) := by
  classical
  rw [NonlinearProgram.hasMFCQ_iff]
  have hz : ((0 : ι → ℝ), (0 : ι → ℝ), (0 : ι → ℝ)) = 0 := rfl
  refine ⟨eq_zero_of_split_slack_eval (splitL1NLP net).eqCon _
      (fun k ↦ (Pi.single k 1, 0, 0, 0, 0, 0, 0)) (fun k ↦ (0, 0, Pi.single k 1, 0, 0, 0, 0))
      (fun i k ↦ by simp [fderiv_splitL1NLP_eqCon_inl_apply net hV, hz])
      (fun i k ↦ by simp [fderiv_splitL1NLP_eqCon_inr_apply net hV, hz])
      (fun i k ↦ by simp [fderiv_splitL1NLP_eqCon_inl_apply net hV, hz])
      (fun i k ↦ by simp [fderiv_splitL1NLP_eqCon_inr_apply net hV, hz]),
    (1, 1, 1, 1, 0, 0, 0), fun c ↦ ?_, fun j _ ↦ ?_⟩
  · cases c with
    | inl i => simp [fderiv_splitL1NLP_eqCon_inl_apply net hV, hz]
    | inr i => simp [fderiv_splitL1NLP_eqCon_inr_apply net hV, hz]
  · rw [fderiv_splitL1NLP_ineqCon_apply]
    rcases j with ⟨b, i⟩; cases b <;> simp

/-- **Unconditional MFCQ for `splitL1PQNLP`** at every nonvanishing-voltage point. -/
theorem splitL1PQNLP_hasMFCQ (net : ACNetwork ι)
    (ifRPos ifRNeg ifIPos ifINeg vR vI : ι → ℝ) (hV : IsNonvanishingVoltage vR vI) :
    (splitL1PQNLP net).HasMFCQ (ifRPos, ifRNeg, ifIPos, ifINeg, vR, vI) := by
  classical
  rw [NonlinearProgram.hasMFCQ_iff]
  have hz : ((0 : ι → ℝ), (0 : ι → ℝ)) = 0 := rfl
  refine ⟨eq_zero_of_split_slack_eval (splitL1PQNLP net).eqCon _
      (fun k ↦ (Pi.single k 1, 0, 0, 0, 0, 0)) (fun k ↦ (0, 0, Pi.single k 1, 0, 0, 0))
      (fun i k ↦ by simp [fderiv_splitL1PQNLP_eqCon_inl_apply net hV, hz])
      (fun i k ↦ by simp [fderiv_splitL1PQNLP_eqCon_inr_apply net hV, hz])
      (fun i k ↦ by simp [fderiv_splitL1PQNLP_eqCon_inl_apply net hV, hz])
      (fun i k ↦ by simp [fderiv_splitL1PQNLP_eqCon_inr_apply net hV, hz]),
    (1, 1, 1, 1, 0, 0), fun c ↦ ?_, fun j _ ↦ ?_⟩
  · cases c with
    | inl i => simp [fderiv_splitL1PQNLP_eqCon_inl_apply net hV, hz]
    | inr i => simp [fderiv_splitL1PQNLP_eqCon_inr_apply net hV, hz]
  · rw [fderiv_splitL1PQNLP_ineqCon_apply]
    rcases j with ⟨b, i⟩; cases b <;> simp

/-- **KKT necessity under MFCQ for `splitL1NLP`**: every local minimizer on `(splitL1NLP net)
.feasibleSet` with nonvanishing voltages admits KKT multipliers `(lamR, lamI, muRPos, muRNeg,
muIPos, muINeg)` satisfying dual nonnegativity, complementary slackness,
`IsRepairedSplitL1BranchStationary`, and `IsNetworkStationary`. -/
theorem exists_isKKTPoint_splitL1NLP_of_isLocalMinOn (net : ACNetwork ι)
    {ifRPos ifRNeg ifIPos ifINeg vR vI q : ι → ℝ}
    (hfeas : IsSplitL1Feasible net ifRPos ifRNeg ifIPos ifINeg vR vI q)
    (hmin : IsLocalMinOn (splitL1NLP net).obj (splitL1NLP net).feasibleSet
      (ifRPos, ifRNeg, ifIPos, ifINeg, vR, vI, q)) :
    ∃ lamR lamI muRPos muRNeg muIPos muINeg : ι → ℝ,
      (splitL1NLP net).IsKKTPoint (ifRPos, ifRNeg, ifIPos, ifINeg, vR, vI, q)
        (Sum.elim (-lamR) (-lamI)) (splitBranchVec muRPos muRNeg muIPos muINeg) ∧
      (∀ i, 0 ≤ muRPos i ∧ 0 ≤ muRNeg i ∧ 0 ≤ muIPos i ∧ 0 ≤ muINeg i) ∧
      (∀ i, muRPos i * ifRPos i = 0 ∧ muRNeg i * ifRNeg i = 0 ∧
        muIPos i * ifIPos i = 0 ∧ muINeg i * ifINeg i = 0) ∧
      IsRepairedSplitL1BranchStationary lamR lamI muRPos muRNeg muIPos muINeg ∧
      IsNetworkStationary net vR vI q lamR lamI := by
  have hV := (isSplitL1Feasible_iff _ _ _ _ _ _ _ _).1 hfeas |>.1
  obtain ⟨μ, lam, hkkt⟩ :=
    (splitL1NLP net).exists_isKKTPoint_of_isLocalMinOn_contDiffAt_hasMFCQ
      ((isSplitL1Feasible_iff_splitL1NLP_isFeasible net hV).1 hfeas) hmin
      ((contDiffAt_splitL1NLP_obj net _).differentiableAt one_ne_zero)
      (fun c ↦ contDiffAt_splitL1NLP_eqCon net hV c)
      (fun j ↦ contDiffAt_splitL1NLP_ineqCon net j _)
      (splitL1NLP_hasMFCQ net ifRPos ifRNeg ifIPos ifINeg vR vI q hV)
  let lamR : ι → ℝ := fun i ↦ -μ (.inl i)
  let lamI : ι → ℝ := fun i ↦ -μ (.inr i)
  let muRPos : ι → ℝ := fun i ↦ lam (.realPos, i)
  let muRNeg : ι → ℝ := fun i ↦ lam (.realNeg, i)
  let muIPos : ι → ℝ := fun i ↦ lam (.imagPos, i)
  let muINeg : ι → ℝ := fun i ↦ lam (.imagNeg, i)
  rw [show μ = Sum.elim (-lamR) (-lamI) from funext fun c ↦ by cases c <;> simp [lamR, lamI],
    splitBranchVec_unpack lam] at hkkt
  obtain ⟨_, hnn, hcomp, hbr, hstat⟩ := (isKKTPoint_splitL1NLP_iff net hV
    lamR lamI muRPos muRNeg muIPos muINeg).1 hkkt
  exact ⟨lamR, lamI, muRPos, muRNeg, muIPos, muINeg, hkkt, hnn, hcomp, hbr, hstat⟩

/-- **KKT necessity under MFCQ for `splitL1PQNLP`**. -/
theorem exists_isKKTPoint_splitL1PQNLP_of_isLocalMinOn (net : ACNetwork ι)
    {ifRPos ifRNeg ifIPos ifINeg vR vI : ι → ℝ}
    (hfeas : IsSplitL1PQFeasible net ifRPos ifRNeg ifIPos ifINeg vR vI)
    (hmin : IsLocalMinOn (splitL1PQNLP net).obj (splitL1PQNLP net).feasibleSet
      (ifRPos, ifRNeg, ifIPos, ifINeg, vR, vI)) :
    ∃ lamR lamI muRPos muRNeg muIPos muINeg : ι → ℝ,
      (splitL1PQNLP net).IsKKTPoint (ifRPos, ifRNeg, ifIPos, ifINeg, vR, vI)
        (Sum.elim (-lamR) (-lamI)) (splitBranchVec muRPos muRNeg muIPos muINeg) ∧
      (∀ i, 0 ≤ muRPos i ∧ 0 ≤ muRNeg i ∧ 0 ≤ muIPos i ∧ 0 ≤ muINeg i) ∧
      (∀ i, muRPos i * ifRPos i = 0 ∧ muRNeg i * ifRNeg i = 0 ∧
        muIPos i * ifIPos i = 0 ∧ muINeg i * ifINeg i = 0) ∧
      IsRepairedSplitL1BranchStationary lamR lamI muRPos muRNeg muIPos muINeg ∧
      IsPQNetworkStationary net vR vI lamR lamI := by
  have hV := (isSplitL1Feasible_iff _ _ _ _ _ _ _ _).1
    ((isSplitL1PQFeasible_iff _ _ _ _ _ _ _).1 hfeas) |>.1
  obtain ⟨μ, lam, hkkt⟩ :=
    (splitL1PQNLP net).exists_isKKTPoint_of_isLocalMinOn_contDiffAt_hasMFCQ
      ((isSplitL1PQFeasible_iff_splitL1PQNLP_isFeasible net hV).1 hfeas) hmin
      ((contDiffAt_splitL1PQNLP_obj net _).differentiableAt one_ne_zero)
      (fun c ↦ contDiffAt_splitL1PQNLP_eqCon net hV c)
      (fun j ↦ contDiffAt_splitL1PQNLP_ineqCon net j _)
      (splitL1PQNLP_hasMFCQ net ifRPos ifRNeg ifIPos ifINeg vR vI hV)
  let lamR : ι → ℝ := fun i ↦ -μ (.inl i)
  let lamI : ι → ℝ := fun i ↦ -μ (.inr i)
  let muRPos : ι → ℝ := fun i ↦ lam (.realPos, i)
  let muRNeg : ι → ℝ := fun i ↦ lam (.realNeg, i)
  let muIPos : ι → ℝ := fun i ↦ lam (.imagPos, i)
  let muINeg : ι → ℝ := fun i ↦ lam (.imagNeg, i)
  rw [show μ = Sum.elim (-lamR) (-lamI) from funext fun c ↦ by cases c <;> simp [lamR, lamI],
    splitBranchVec_unpack lam] at hkkt
  obtain ⟨_, hnn, hcomp, hbr, hstat⟩ := (isKKTPoint_splitL1PQNLP_iff net hV
    lamR lamI muRPos muRNeg muIPos muINeg).1 hkkt
  exact ⟨lamR, lamI, muRPos, muRNeg, muIPos, muINeg, hkkt, hnn, hcomp, hbr, hstat⟩

end KKTAndMFCQ

/-! ### 4. MFCQ without LICQ on an Unbalanced Three-Phase Saddle-Node AC Network -/

section MFCQWithoutLICQ

private lemma splitL1PQNLP_constraint_comb_eval {ι : Type*} [Fintype ι] (net : ACNetwork ι)
    {ifRPos ifRNeg ifIPos ifINeg vR vI : ι → ℝ} (hV : IsNonvanishingVoltage vR vI)
    (a b nuRP nuRN nuIP nuIN difRP difRN difIP difIN dvR dvI : ι → ℝ) :
    ((∑ c : ι ⊕ ι, Sum.elim a b c •
        fderiv ℝ ((splitL1PQNLP net).eqCon c) (ifRPos, ifRNeg, ifIPos, ifINeg, vR, vI)) +
      (∑ j : SplitBranch × ι, splitBranchVec nuRP nuRN nuIP nuIN j •
        fderiv ℝ ((splitL1PQNLP net).ineqCon j) (ifRPos, ifRNeg, ifIPos, ifINeg, vR, vI)))
        (difRP, difRN, difIP, difIN, dvR, dvI) =
      (nuRP - a) ⬝ᵥ difRP + (nuRN + a) ⬝ᵥ difRN +
      (nuIP - b) ⬝ᵥ difIP + (nuIN + b) ⬝ᵥ difIN +
      (net.conductance.transpose *ᵥ a +
        nonlinearCurrentRealDerivVR net.activePower vR vI net.reactivePower * a +
        net.susceptance.transpose *ᵥ b +
        nonlinearCurrentImagDerivVR net.activePower vR vI net.reactivePower * b) ⬝ᵥ dvR +
      (-(net.susceptance.transpose *ᵥ a) +
        nonlinearCurrentRealDerivVI net.activePower vR vI net.reactivePower * a +
        net.conductance.transpose *ᵥ b +
        nonlinearCurrentImagDerivVI net.activePower vR vI net.reactivePower * b) ⬝ᵥ dvI := by
  simp only [add_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr, smul_eq_mul,
    fderiv_splitL1PQNLP_eqCon_inl_apply net hV, fderiv_splitL1PQNLP_eqCon_inr_apply net hV,
    fderiv_splitL1PQNLP_ineqCon_apply,
    fderiv_kclResidualReal_fixedQ_apply net net.reactivePower hV,
    fderiv_kclResidualImag_fixedQ_apply net net.reactivePower hV]
  rw [sum_splitBranch_fderiv_eval]
  have hT := dotProduct_transpose_rearrange_sl net.conductance net.susceptance a b dvR dvI
  simp only [dotProduct, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.mul_apply, mul_sub, mul_add,
    sub_mul, add_mul, neg_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_neg_distrib]
  have hswap (x y z : ι → ℝ) : (∑ i, x i * (y i * z i)) = ∑ i, y i * x i * z i :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hswap]; linarith [hT]

/-- **Saddle-node criterion for failure of LICQ in `splitL1PQNLP`**: if a nonzero multiplier
pair `(a, b) ≠ (0, 0)` solves the transposed power-flow Jacobian equations `IsPQNetworkStationary
net vR vI a b` and vanishes off active slack branches (`a i ≠ 0 → ifRPos i = 0 ∧ ifRNeg i = 0`,
`b i ≠ 0 → ifIPos i = 0 ∧ ifINeg i = 0`), then LICQ fails at
`(ifRPos, ifRNeg, ifIPos, ifINeg, vR, vI)`. -/
theorem not_hasLICQ_splitL1PQNLP_of_isPQNetworkStationary {ι : Type*} [Fintype ι]
    (net : ACNetwork ι) {ifRPos ifRNeg ifIPos ifINeg vR vI : ι → ℝ}
    (hV : IsNonvanishingVoltage vR vI) {a b : ι → ℝ} (hne : (a, b) ≠ (0, 0))
    (hstat : IsPQNetworkStationary net vR vI a b)
    (hactR : ∀ i, a i ≠ 0 → ifRPos i = 0 ∧ ifRNeg i = 0)
    (hactI : ∀ i, b i ≠ 0 → ifIPos i = 0 ∧ ifINeg i = 0) :
    ¬ (splitL1PQNLP net).HasLICQ (ifRPos, ifRNeg, ifIPos, ifINeg, vR, vI) := by
  rw [(splitL1PQNLP net).hasLICQ_iff_forall_sum_eq_zero]
  intro hall
  have hsum :
      (∑ c : ι ⊕ ι, Sum.elim a b c •
        fderiv ℝ ((splitL1PQNLP net).eqCon c) (ifRPos, ifRNeg, ifIPos, ifINeg, vR, vI)) +
      (∑ j : SplitBranch × ι, splitBranchVec a (-a) b (-b) j •
        fderiv ℝ ((splitL1PQNLP net).ineqCon j) (ifRPos, ifRNeg, ifIPos, ifINeg, vR, vI)) = 0 := by
    refine ContinuousLinearMap.ext fun ⟨d1, d2, d3, d4, dvR, dvI⟩ ↦ ?_
    rw [splitL1PQNLP_constraint_comb_eval net hV,
      (isPQNetworkStationary_iff net vR vI a b).1 hstat |>.1,
      (isPQNetworkStationary_iff net vR vI a b).1 hstat |>.2]
    simp only [sub_self, zero_dotProduct, neg_add_cancel, add_zero, zero_apply]
  have hzero : ∀ j : SplitBranch × ι,
      j ∉ (splitL1PQNLP net).activeSet (ifRPos, ifRNeg, ifIPos, ifINeg, vR, vI) →
      splitBranchVec a (-a) b (-b) j = 0 := by
    rintro ⟨br, i⟩ hj
    rw [NonlinearProgram.mem_activeSet_iff, splitL1PQNLP_ineqCon] at hj
    cases br
    · by_contra ha; exact hj (by simp [(hactR i ha).1])
    · by_contra ha; exact hj (by simp [(hactR i (neg_ne_zero.1 ha)).2])
    · by_contra hb; exact hj (by simp [(hactI i hb).1])
    · by_contra hb; exact hj (by simp [(hactI i (neg_ne_zero.1 hb)).2])
  obtain ⟨hμ, _⟩ := hall (Sum.elim a b) (splitBranchVec a (-a) b (-b)) hzero hsum
  exact hne (Prod.ext (funext fun i ↦ congr_fun hμ (.inl i))
    (funext fun i ↦ congr_fun hμ (.inr i)))

private noncomputable def saddleG : Matrix (Fin 2 × ThreePhase) (Fin 2 × ThreePhase) ℝ :=
  Matrix.of fun p q ↦
    match p.2, q.2 with
    | .A, .A => if p.1 = q.1 then 5 / 4 else -1
    | .B, .B => if p.1 = q.1 then 2 else -1
    | .C, .C => if p.1 = q.1 then 2 else -1
    | .B, .C => if p.1 = q.1 then 1 / 2 else 0
    | .C, .B => if p.1 = q.1 then 1 / 2 else 0
    | _, _ => 0

private noncomputable def saddleB : Matrix (Fin 2 × ThreePhase) (Fin 2 × ThreePhase) ℝ :=
  Matrix.of fun p q ↦
    match p.2, q.2 with
    | .A, .A => if p.1 = 0 ∧ q.1 = 0 then -1 / 2 else if p.1 = 1 ∧ q.1 = 1 then 1 / 4 else 1
    | .B, .B => if p.1 = q.1 then -2 else 1
    | .C, .C => if p.1 = q.1 then -2 else 1
    | .B, .C => if p.1 = q.1 then -1 / 4 else 0
    | .C, .B => if p.1 = q.1 then -1 / 4 else 0
    | _, _ => 0

private noncomputable def saddleVR : Fin 2 × ThreePhase → ℝ := fun p ↦
  match p.2 with | .A => if p.1 = 0 then 1 else 2 | .B => 1 | .C => 1

private noncomputable def saddleNet : ACNetwork (Fin 2 × ThreePhase) where
  conductance := saddleG
  susceptance := saddleB
  activePower := fun p ↦ match p.1, p.2 with
    | 0, .A => 3 / 4 | _, .A => -3
    | _, .B => -3 / 2 | _, .C => -3 / 2
  reactivePower := fun p ↦ match p.1, p.2 with
    | 0, .A => 3 / 2 | _, .A => 3
    | _, .B => -5 / 4 | _, .C => -5 / 4

private lemma saddleG_mulVec_eval (u : Fin 2 × ThreePhase → ℝ) (k : Fin 2) (φ : ThreePhase) :
    (saddleG *ᵥ u) (k, φ) =
      match k, φ with
      | 0, .A => (5 / 4 : ℝ) * u (0, .A) - u (1, .A)
      | 1, .A => -u (0, .A) + (5 / 4 : ℝ) * u (1, .A)
      | 0, .B => 2 * u (0, .B) - u (1, .B) + (1 / 2 : ℝ) * u (0, .C)
      | 1, .B => -u (0, .B) + 2 * u (1, .B) + (1 / 2 : ℝ) * u (1, .C)
      | 0, .C => 2 * u (0, .C) - u (1, .C) + (1 / 2 : ℝ) * u (0, .B)
      | 1, .C => -u (0, .C) + 2 * u (1, .C) + (1 / 2 : ℝ) * u (1, .B) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
  simp_rw [ThreePhase.sum_eq]
  fin_cases k <;> cases φ <;> simp [saddleG] <;> ring

private lemma saddleB_mulVec_eval (u : Fin 2 × ThreePhase → ℝ) (k : Fin 2) (φ : ThreePhase) :
    (saddleB *ᵥ u) (k, φ) =
      match k, φ with
      | 0, .A => (-1 / 2 : ℝ) * u (0, .A) + u (1, .A)
      | 1, .A => u (0, .A) + (1 / 4 : ℝ) * u (1, .A)
      | 0, .B => -2 * u (0, .B) + u (1, .B) + (-1 / 4 : ℝ) * u (0, .C)
      | 1, .B => u (0, .B) - 2 * u (1, .B) + (-1 / 4 : ℝ) * u (1, .C)
      | 0, .C => -2 * u (0, .C) + u (1, .C) + (-1 / 4 : ℝ) * u (0, .B)
      | 1, .C => u (0, .C) - 2 * u (1, .C) + (-1 / 4 : ℝ) * u (1, .B) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
  simp_rw [ThreePhase.sum_eq]
  fin_cases k <;> cases φ <;> simp [saddleB] <;> ring

private lemma saddleG_passive (u : Fin 2 × ThreePhase → ℝ) : 0 ≤ u ⬝ᵥ (saddleG *ᵥ u) := by
  have hid : u ⬝ᵥ (saddleG *ᵥ u) =
      (1 / 4 : ℝ) * (u (0, .A) ^ 2 + u (1, .A) ^ 2) + (u (0, .A) - u (1, .A)) ^ 2 +
      (u (0, .B) - u (1, .B)) ^ 2 + (u (0, .C) - u (1, .C)) ^ 2 +
      (1 / 2 : ℝ) * (u (0, .B) + u (0, .C)) ^ 2 +
      (1 / 2 : ℝ) * (u (1, .B) + u (1, .C)) ^ 2 +
      (1 / 2 : ℝ) * (u (0, .B) ^ 2 + u (1, .B) ^ 2 + u (0, .C) ^ 2 + u (1, .C) ^ 2) := by
    rw [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
    simp_rw [ThreePhase.sum_eq, saddleG_mulVec_eval]
    ring
  rw [hid]; positivity

/-- **Strict MFCQ-without-LICQ witness on a three-phase AC distribution network**:
on the unbalanced, mutually coupled two-bus three-phase saddle-node network `saddleNet`, the
zero-slack global minimizer `(0, 0, 0, 0, saddleVR, 0)` of `splitL1PQNLP saddleNet` satisfies
`HasMFCQ` while failing `HasLICQ`. -/
theorem exists_splitL1PQNLP_hasMFCQ_not_hasLICQ_threePhase :
    ∃ (net : ACNetwork (Fin 2 × ThreePhase))
      (ifRPos ifRNeg ifIPos ifINeg vR vI : Fin 2 × ThreePhase → ℝ),
      net.conductance ≠ 0 ∧ net.susceptance ≠ 0 ∧
      net.activePower ≠ 0 ∧ net.reactivePower ≠ 0 ∧
      net.conductance.transpose = net.conductance ∧
      net.susceptance.transpose = net.susceptance ∧
      (∀ u : Fin 2 × ThreePhase → ℝ, 0 ≤ u ⬝ᵥ (net.conductance *ᵥ u)) ∧
      net.conductance (0, .A) (1, .A) ≠ 0 ∧ net.conductance (0, .B) (0, .C) ≠ 0 ∧
      net.susceptance (0, .A) (1, .A) ≠ 0 ∧ net.susceptance (0, .B) (0, .C) ≠ 0 ∧
      IsSplitL1PQFeasible net ifRPos ifRNeg ifIPos ifINeg vR vI ∧
      IsMinOn (splitL1PQNLP net).obj (splitL1PQNLP net).feasibleSet
        (ifRPos, ifRNeg, ifIPos, ifINeg, vR, vI) ∧
      (splitL1PQNLP net).HasMFCQ (ifRPos, ifRNeg, ifIPos, ifINeg, vR, vI) ∧
      ¬ (splitL1PQNLP net).HasLICQ (ifRPos, ifRNeg, ifIPos, ifINeg, vR, vI) := by
  have hGt : saddleG.transpose = saddleG := by
    ext ⟨k₁, φ₁⟩ ⟨k₂, φ₂⟩
    rw [Matrix.transpose_apply]
    fin_cases k₁ <;> fin_cases k₂ <;> cases φ₁ <;> cases φ₂ <;> simp [saddleG]
  have hBt : saddleB.transpose = saddleB := by
    ext ⟨k₁, φ₁⟩ ⟨k₂, φ₂⟩
    rw [Matrix.transpose_apply]
    fin_cases k₁ <;> fin_cases k₂ <;> cases φ₁ <;> cases φ₂ <;> simp [saddleB]
  have hV : IsNonvanishingVoltage saddleVR 0 := fun ⟨k, φ⟩ ↦ by
    rw [voltageMagSq_apply]
    fin_cases k <;> cases φ <;> norm_num [saddleVR]
  have hsol : IsPQTPFSolution saddleNet saddleVR 0 := by
    refine ⟨hV, ?_, ?_⟩
    · ext ⟨k, φ⟩
      rw [Pi.zero_apply, kclResidualReal_apply, saddleNet, saddleG_mulVec_eval,
        saddleB_mulVec_eval, nonlinearCurrentReal_apply, voltageMagSq_apply]
      fin_cases k <;> cases φ <;> norm_num [saddleVR]
    · ext ⟨k, φ⟩
      rw [Pi.zero_apply, kclResidualImag_apply, saddleNet, saddleG_mulVec_eval,
        saddleB_mulVec_eval, nonlinearCurrentImag_apply, voltageMagSq_apply]
      fin_cases k <;> cases φ <;> norm_num [saddleVR]
  obtain ⟨_, hmem, hmin, _⟩ := (isPQTPFSolution_iff_splitL1PQNLP_zero saddleNet saddleVR 0).1 hsol
  have hfeas := (isPQTPFSolution_iff_isSplitL1PQFeasible_zero saddleNet saddleVR 0).1 hsol
  let a : Fin 2 × ThreePhase → ℝ := fun p ↦
    match p.1, p.2 with | 0, .A => 2 | 1, .A => 1 | _, _ => 0
  let b : Fin 2 × ThreePhase → ℝ := fun p ↦
    match p.1, p.2 with | 0, .A => -1 | 1, .A => 1 | _, _ => 0
  have hstat : IsPQNetworkStationary saddleNet saddleVR 0 a b := by
    rw [isPQNetworkStationary_iff]
    refine ⟨funext fun ⟨k, φ⟩ ↦ ?_, funext fun ⟨k, φ⟩ ↦ ?_⟩
    · rw [saddleNet, hGt, hBt]
      simp only [Pi.zero_apply, Pi.add_apply, Pi.mul_apply, saddleG_mulVec_eval,
        saddleB_mulVec_eval, nonlinearCurrentRealDerivVR_apply, nonlinearCurrentImagDerivVR_apply,
        voltageMagSq_apply]
      fin_cases k <;> cases φ <;> norm_num [saddleVR, a, b]
    · rw [saddleNet, hGt, hBt]
      simp only [Pi.zero_apply, Pi.add_apply, Pi.neg_apply, Pi.mul_apply, saddleG_mulVec_eval,
        saddleB_mulVec_eval, nonlinearCurrentRealDerivVI_apply, nonlinearCurrentImagDerivVI_apply,
        voltageMagSq_apply]
      fin_cases k <;> cases φ <;> norm_num [saddleVR, a, b]
  have hnotlicq := not_hasLICQ_splitL1PQNLP_of_isPQNetworkStationary saddleNet hV
    (show (a, b) ≠ (0, 0) from fun h ↦ by
      have ha0 := congr_fun (congr_arg Prod.fst h) (0, .A)
      norm_num [a] at ha0)
    hstat (fun _ _ ↦ ⟨rfl, rfl⟩) (fun _ _ ↦ ⟨rfl, rfl⟩)
  refine ⟨saddleNet, 0, 0, 0, 0, saddleVR, 0,
    fun h ↦ by
      have := congr_fun (congr_fun h (0, .A)) (0, .A)
      norm_num [saddleNet, saddleG] at this,
    fun h ↦ by
      have := congr_fun (congr_fun h (0, .A)) (0, .A)
      norm_num [saddleNet, saddleB] at this,
    fun h ↦ by have := congr_fun h (0, .A); norm_num [saddleNet] at this,
    fun h ↦ by have := congr_fun h (0, .A); norm_num [saddleNet] at this,
    hGt, hBt, saddleG_passive, by norm_num [saddleNet, saddleG], by norm_num [saddleNet, saddleG],
    by norm_num [saddleNet, saddleB], by norm_num [saddleNet, saddleB],
    hfeas, hmin, splitL1PQNLP_hasMFCQ saddleNet 0 0 0 0 saddleVR 0 hV, hnotlicq⟩

end MFCQWithoutLICQ

end Papers.arxiv_2110_11244
