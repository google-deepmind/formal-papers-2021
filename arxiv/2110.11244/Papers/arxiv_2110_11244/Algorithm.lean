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

public import PaperLib.Optimization.InteriorPoint.StandardFormQP
public import PaperLib.Optimization.NonlinearProgramming.FritzJohn
public import Papers.arxiv_2110_11244.MissingPower
public import Papers.arxiv_2110_11244.SplitL1Calculus

/-!
# Three-Phase Infeasibility Analysis: Algorithm 1, Newton Linearization, and Diode Limiting

Formalization of the numerical solution framework in Section IV (Algorithm 1) and post-processing
validation in Section V of Three-Phase Infeasibility Analysis (TPIA):

1. **KKT residual verification (Algorithm 1, Step 30)**: `leastSquaresPQKKTResidual`,
   `leastSquaresKKTResidual`, `splitL1PQKKTResidual`, and `splitL1KKTResidual` built on
   `NonlinearProgram.kktResidual`, together with exact zero-residual KKT characterizations.
2. **Taylor Newton linearization of KKT conditions (Algorithm 1, Step 21)**:
   - PQ-bus & variable-$Q$ least-squares Newton steps (`IsL2PQNewtonStep`, `IsL2NewtonStep`),
     fixed-point characterizations (`isL2PQNewtonStep_zero_iff`, `isL2NewtonStep_zero_iff`), and
     first-order KCL Taylor remainders (`kclResidualReal_newton_remainder_littleO`,
     `kclResidualImag_newton_remainder_littleO`, `kclResidualReal_varQ_newton_remainder_littleO`,
     `kclResidualImag_varQ_newton_remainder_littleO`).
   - PQ-bus & variable-$Q$ split-source $L_1$ Newton steps (`IsSplitL1PQNewtonStep`,
     `IsSplitL1NewtonStep`), fixed-point & perturbed-KKT characterizations
     (`isSplitL1PQNewtonStep_zero_iff`, `isSplitL1PQNewtonStep_zero_perturbed_iff`,
     `isSplitL1NewtonStep_zero_iff`, `isSplitL1NewtonStep_zero_perturbed_iff`), and bilinear
     complementarity Taylor remainder (`complSlackness_newton_remainder_littleO`).
3. **Diode limiting dual-variable step safeguard (Algorithm 1, Step 22)**:
   `IsDualFeasibleStep`, `diodeLimitStepSize`, `diodeLimitStepSize_pos`,
   `diodeLimitUpdate_strict_pos`, `diodeLimitUpdate_nonneg`, and
   `diodeLimitUpdate_isDualFeasibleStep` built on `Optimization.InteriorPoint.stepToBoundary`.
4. **Warm-start initialization & thresholded post-processing (Algorithm 1, Step 14 & Section V)**:
   `warmStart_initial_kclResidual`, `warmStart_kktResidual_eq_zero_of_isPQTPFSolution`,
   `warmStart_splitL1PQ_kktResidual_eq_zero_of_isPQTPFSolution`, `thresholdCurrents`, and
   `thresholdedInfeasibleNodeCount_thresholdCurrents_eq`.

## Main declarations

- `Papers.arxiv_2110_11244.leastSquaresPQKKTResidual`,
  `Papers.arxiv_2110_11244.leastSquaresKKTResidual`,
  `Papers.arxiv_2110_11244.splitL1PQKKTResidual`,
  `Papers.arxiv_2110_11244.splitL1KKTResidual`
- `Papers.arxiv_2110_11244.leastSquaresPQKKTResidual_eq_zero_iff`,
  `Papers.arxiv_2110_11244.leastSquaresKKTResidual_eq_zero_iff`,
  `Papers.arxiv_2110_11244.splitL1PQKKTResidual_eq_zero_iff`,
  `Papers.arxiv_2110_11244.splitL1KKTResidual_eq_zero_iff`
- `Papers.arxiv_2110_11244.IsL2PQNewtonStep`, `Papers.arxiv_2110_11244.isL2PQNewtonStep_zero_iff`,
  `Papers.arxiv_2110_11244.IsL2NewtonStep`, `Papers.arxiv_2110_11244.isL2NewtonStep_zero_iff`,
  `Papers.arxiv_2110_11244.IsSplitL1PQNewtonStep`,
  `Papers.arxiv_2110_11244.isSplitL1PQNewtonStep_zero_iff`,
  `Papers.arxiv_2110_11244.IsSplitL1NewtonStep`,
  `Papers.arxiv_2110_11244.isSplitL1NewtonStep_zero_iff`
- `Papers.arxiv_2110_11244.kclResidualReal_newton_remainder_littleO`,
  `Papers.arxiv_2110_11244.kclResidualImag_newton_remainder_littleO`,
  `Papers.arxiv_2110_11244.complSlackness_newton_remainder_littleO`
- `Papers.arxiv_2110_11244.IsDualFeasibleStep`, `Papers.arxiv_2110_11244.diodeLimitStepSize`,
  `Papers.arxiv_2110_11244.diodeLimitStepSize_pos`,
  `Papers.arxiv_2110_11244.diodeLimitUpdate_strict_pos`,
  `Papers.arxiv_2110_11244.diodeLimitUpdate_nonneg`,
  `Papers.arxiv_2110_11244.diodeLimitUpdate_isDualFeasibleStep`
- `Papers.arxiv_2110_11244.warmStart_initial_kclResidual`,
  `Papers.arxiv_2110_11244.warmStart_kktResidual_eq_zero_of_isPQTPFSolution`,
  `Papers.arxiv_2110_11244.warmStart_splitL1PQ_kktResidual_eq_zero_of_isPQTPFSolution`
- `Papers.arxiv_2110_11244.thresholdCurrents`,
  `Papers.arxiv_2110_11244.thresholdedInfeasibleNodeCount_thresholdCurrents_eq`

## Source correspondence

Anchored to `arXiv:2110.11244` (`arXiv:2110.11244`, `v1`):

- `Implementation.tex` (Algorithm 1, lines 6, 14–31): warm-start initialization, Newton's Method
  KKT linearization, diode limiting dual-variable step safeguard, and final KKT residual
  verification.
- `Methodology.tex` (lines 58, 130–154, `(8a)`–`(8e)`, `(12a)`–`(12d)`, `(15)`): Taylor series
  approximation of the nonlinear KKT equations and perturbed complementary slackness.
- `Results.tex` (lines 22, 65, 83): warm start from a lightly loaded TPF solution and
  thresholding of small infeasibility currents below `\epsilon_{If} = 1\text{e-}3`.

## Formalization Notes

- `Implementation.tex` (line 6, Algorithm 1 line 22) invokes diode limiting (`[diode]`) to
  mitigate large Newton steps on inequality dual variables so that they remain within the dual
  feasible space (`\mu >= 0`), without stating a closed-form formula in the manuscript. Here
  `IsDualFeasibleStep` formalizes the feasible-orthant step-limiting invariant directly, and
  `diodeLimitStepSize` models the safeguard via standard interior-point fraction-to-the-boundary
  damping (`Optimization.InteriorPoint.stepToBoundary`).
- As documented in `L1Defs.lean`, `SplitL1Calculus.lean`, and `README.md`, the split-$L_1$
  KKT residuals and Newton linearizations use the sign-repaired inequality pairing `-\mu^T i_f`
  (`IsRepairedSplitL1BranchStationary`).
-/

public section

open Asymptotics Filter Optimization Optimization.InteriorPoint Set
open scoped Topology BigOperators Matrix

namespace Papers.arxiv_2110_11244

/-! ### 1. KKT Residual Verification (Algorithm 1, Final Step) -/

section KKTResidualCheck

/-- Total KKT violation residual for PQ-bus least-squares TPIA (`leastSquaresPQNLP`). -/
@[expose] noncomputable def leastSquaresPQKKTResidual {ι : Type*} [Fintype ι] (net : ACNetwork ι)
    (ifR ifI vR vI lamR lamI : ι → ℝ) : ℝ :=
  (leastSquaresPQNLP net).kktResidual (ifR, ifI, vR, vI) (Sum.elim (-lamR) (-lamI)) Empty.elim

/-- Definitional unfolding of `leastSquaresPQKKTResidual`. -/
theorem leastSquaresPQKKTResidual_def {ι : Type*} [Fintype ι] (net : ACNetwork ι)
    (ifR ifI vR vI lamR lamI : ι → ℝ) :
    leastSquaresPQKKTResidual net ifR ifI vR vI lamR lamI =
      (leastSquaresPQNLP net).kktResidual (ifR, ifI, vR, vI)
        (Sum.elim (-lamR) (-lamI)) Empty.elim := rfl

/-- `leastSquaresPQKKTResidual` is everywhere nonnegative. -/
theorem leastSquaresPQKKTResidual_nonneg {ι : Type*} [Fintype ι] (net : ACNetwork ι)
    (ifR ifI vR vI lamR lamI : ι → ℝ) :
    0 ≤ leastSquaresPQKKTResidual net ifR ifI vR vI lamR lamI :=
  NonlinearProgram.kktResidual_nonneg (leastSquaresPQNLP net) _ _ _

/-- Under `IsNonvanishingVoltage`, `leastSquaresPQKKTResidual = 0` iff `(ifR, ifI, vR, vI)` is
PQ-bus TPIA feasible, `ifR = lamR`, `ifI = lamI`, and `IsPQNetworkStationary` holds. -/
theorem leastSquaresPQKKTResidual_eq_zero_iff {ι : Type*} [Fintype ι] (net : ACNetwork ι)
    {ifR ifI vR vI lamR lamI : ι → ℝ} (hV : IsNonvanishingVoltage vR vI) :
    leastSquaresPQKKTResidual net ifR ifI vR vI lamR lamI = 0 ↔
      IsL2PQTPIAFeasible net ifR ifI vR vI ∧
      ifR = lamR ∧ ifI = lamI ∧
      IsPQNetworkStationary net vR vI lamR lamI := by
  rw [leastSquaresPQKKTResidual_def, NonlinearProgram.kktResidual_eq_zero_iff_isKKTPoint,
    NonlinearProgram.isKKTPoint_iff_fderiv_lagrangian (leastSquaresPQNLP net) _ _
      ((contDiffAt_leastSquaresPQNLP_obj (n := 1) net (ifR, ifI, vR, vI)).differentiableAt
        one_ne_zero)
      (fun c ↦ (contDiffAt_leastSquaresPQNLP_eqCon (n := 1) net hV c).differentiableAt
        one_ne_zero)
      (fun j ↦ Empty.elim j)]
  rw [← isL2PQTPIAFeasible_iff_leastSquaresPQNLP_isFeasible net hV]
  have hlag :
      fderiv ℝ (fun y : TPIAPQPrimal ι ↦
        (leastSquaresPQNLP net).lagrangian y (Sum.elim (-lamR) (-lamI)) Empty.elim)
        (ifR, ifI, vR, vI) =
      fderiv ℝ (fun y : TPIAPQPrimal ι ↦
        leastSquaresLagrangian net y.1 y.2.1 y.2.2.1 y.2.2.2 net.reactivePower lamR lamI)
        (ifR, ifI, vR, vI) := by
    congr 1
    ext ⟨a, b, c, d⟩
    exact leastSquaresPQNLP_lagrangian_eq net a b c d lamR lamI
  rw [hlag, fderiv_leastSquaresLagrangian_pq_eq_zero_iff net hV]
  simp only [IsEmpty.forall_iff, true_and, sub_eq_zero]

/-- Total KKT violation residual for PQ-bus split-source $L_1$ TPIA (`splitL1PQNLP`). -/
@[expose] noncomputable def splitL1PQKKTResidual {ι : Type*} [Fintype ι] (net : ACNetwork ι)
    (ifRPos ifRNeg ifIPos ifINeg vR vI lamR lamI muRPos muRNeg muIPos muINeg : ι → ℝ) : ℝ :=
  (splitL1PQNLP net).kktResidual (ifRPos, ifRNeg, ifIPos, ifINeg, vR, vI)
    (Sum.elim (-lamR) (-lamI)) (splitBranchVec muRPos muRNeg muIPos muINeg)

/-- Definitional unfolding of `splitL1PQKKTResidual`. -/
theorem splitL1PQKKTResidual_def {ι : Type*} [Fintype ι] (net : ACNetwork ι)
    (ifRPos ifRNeg ifIPos ifINeg vR vI lamR lamI muRPos muRNeg muIPos muINeg : ι → ℝ) :
    splitL1PQKKTResidual net ifRPos ifRNeg ifIPos ifINeg vR vI
        lamR lamI muRPos muRNeg muIPos muINeg =
      (splitL1PQNLP net).kktResidual (ifRPos, ifRNeg, ifIPos, ifINeg, vR, vI)
        (Sum.elim (-lamR) (-lamI)) (splitBranchVec muRPos muRNeg muIPos muINeg) := rfl

/-- `splitL1PQKKTResidual` is everywhere nonnegative. -/
theorem splitL1PQKKTResidual_nonneg {ι : Type*} [Fintype ι] (net : ACNetwork ι)
    (ifRPos ifRNeg ifIPos ifINeg vR vI lamR lamI muRPos muRNeg muIPos muINeg : ι → ℝ) :
    0 ≤ splitL1PQKKTResidual net ifRPos ifRNeg ifIPos ifINeg vR vI
      lamR lamI muRPos muRNeg muIPos muINeg :=
  NonlinearProgram.kktResidual_nonneg (splitL1PQNLP net) _ _ _

/-- Under `IsNonvanishingVoltage`, `splitL1PQKKTResidual = 0` iff primal feasibility, dual
nonnegativity, exact complementary slackness, branch stationarity, and `IsPQNetworkStationary`
all hold. -/
theorem splitL1PQKKTResidual_eq_zero_iff {ι : Type*} [Fintype ι] (net : ACNetwork ι)
    {ifRPos ifRNeg ifIPos ifINeg vR vI lamR lamI muRPos muRNeg muIPos muINeg : ι → ℝ}
    (hV : IsNonvanishingVoltage vR vI) :
    splitL1PQKKTResidual net ifRPos ifRNeg ifIPos ifINeg vR vI
        lamR lamI muRPos muRNeg muIPos muINeg = 0 ↔
      IsSplitL1PQFeasible net ifRPos ifRNeg ifIPos ifINeg vR vI ∧
      (∀ i, 0 ≤ muRPos i ∧ 0 ≤ muRNeg i ∧ 0 ≤ muIPos i ∧ 0 ≤ muINeg i) ∧
      perturbedComplSlackness muRPos muRNeg muIPos muINeg ifRPos ifRNeg ifIPos ifINeg = 0 ∧
      IsRepairedSplitL1BranchStationary lamR lamI muRPos muRNeg muIPos muINeg ∧
      IsPQNetworkStationary net vR vI lamR lamI := by
  rw [splitL1PQKKTResidual_def, NonlinearProgram.kktResidual_eq_zero_iff_isKKTPoint,
    NonlinearProgram.isKKTPoint_iff_fderiv_lagrangian (splitL1PQNLP net) _ _
      ((contDiffAt_splitL1PQNLP_obj (n := 1) net
        (ifRPos, ifRNeg, ifIPos, ifINeg, vR, vI)).differentiableAt one_ne_zero)
      (fun c ↦ (contDiffAt_splitL1PQNLP_eqCon (n := 1) net hV c).differentiableAt one_ne_zero)
      (fun j ↦ (contDiffAt_splitL1PQNLP_ineqCon (n := 1) net j
        (ifRPos, ifRNeg, ifIPos, ifINeg, vR, vI)).differentiableAt one_ne_zero)]
  rw [← isSplitL1PQFeasible_iff_splitL1PQNLP_isFeasible net hV]
  have hlag :
      fderiv ℝ (fun y : SplitL1PQPrimal ι ↦
        (splitL1PQNLP net).lagrangian y (Sum.elim (-lamR) (-lamI))
          (splitBranchVec muRPos muRNeg muIPos muINeg))
        (ifRPos, ifRNeg, ifIPos, ifINeg, vR, vI) =
      fderiv ℝ (fun y : SplitL1PQPrimal ι ↦
        repairedSplitL1Lagrangian net y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2.1 y.2.2.2.2.2
          net.reactivePower lamR lamI muRPos muRNeg muIPos muINeg)
        (ifRPos, ifRNeg, ifIPos, ifINeg, vR, vI) := by
    congr 1
    ext ⟨a, b, c, d, e, f⟩
    exact splitL1PQNLP_lagrangian_eq net a b c d e f lamR lamI muRPos muRNeg muIPos muINeg
  rw [hlag, fderiv_repairedSplitL1Lagrangian_pq_eq_zero_iff net hV]
  simp only [splitL1PQNLP_ineqCon, Prod.forall, SplitBranch.forall_iff,
    splitBranchVec_realPos, splitBranchVec_realNeg, splitBranchVec_imagPos, splitBranchVec_imagNeg]
  constructor
  · rintro ⟨hfeas, hmu, hcomp, hbr, hnet⟩
    have hm' : ∀ i, 0 ≤ muRPos i ∧ 0 ≤ muRNeg i ∧ 0 ≤ muIPos i ∧ 0 ≤ muINeg i :=
      fun i ↦ ⟨hmu.1 i, hmu.2.1 i, hmu.2.2.1 i, hmu.2.2.2 i⟩
    have hf' := (isSplitL1PQFeasible_iff _ _ _ _ _ _ _).1 hfeas |>.2.2.2
    have hcomp0 : perturbedComplSlackness muRPos muRNeg muIPos muINeg
        ifRPos ifRNeg ifIPos ifINeg = 0 :=
      (perturbedComplSlackness_eq_zero_iff_of_nonneg
        (fun i ↦ (hm' i).1) (fun i ↦ (hm' i).2.1) (fun i ↦ (hm' i).2.2.1) (fun i ↦ (hm' i).2.2.2)
        hf'.1 hf'.2.1 hf'.2.2.1 hf'.2.2.2).2 fun i ↦
        ⟨hcomp.1 i, hcomp.2.1 i, hcomp.2.2.1 i, hcomp.2.2.2 i⟩
    exact ⟨hfeas, hm', hcomp0, hbr, hnet⟩
  · rintro ⟨hfeas, hm', hcomp0, hbr, hnet⟩
    have hf' := (isSplitL1PQFeasible_iff _ _ _ _ _ _ _).1 hfeas |>.2.2.2
    have hcomp := (perturbedComplSlackness_eq_zero_iff_of_nonneg
      (fun i ↦ (hm' i).1) (fun i ↦ (hm' i).2.1) (fun i ↦ (hm' i).2.2.1) (fun i ↦ (hm' i).2.2.2)
      hf'.1 hf'.2.1 hf'.2.2.1 hf'.2.2.2).1 hcomp0
    exact ⟨hfeas, ⟨fun i ↦ (hm' i).1, fun i ↦ (hm' i).2.1,
      fun i ↦ (hm' i).2.2.1, fun i ↦ (hm' i).2.2.2⟩,
      ⟨fun i ↦ (hcomp i).1, fun i ↦ (hcomp i).2.1,
        fun i ↦ (hcomp i).2.2.1, fun i ↦ (hcomp i).2.2.2⟩, hbr, hnet⟩

/-- Total KKT violation residual for variable-`Q` least-squares TPIA (`leastSquaresNLP`). -/
@[expose] noncomputable def leastSquaresKKTResidual {ι : Type*} [Fintype ι] (net : ACNetwork ι)
    (ifR ifI vR vI q lamR lamI : ι → ℝ) : ℝ :=
  (leastSquaresNLP net).kktResidual (ifR, ifI, vR, vI, q) (Sum.elim (-lamR) (-lamI)) Empty.elim

/-- Definitional unfolding of `leastSquaresKKTResidual`. -/
theorem leastSquaresKKTResidual_def {ι : Type*} [Fintype ι] (net : ACNetwork ι)
    (ifR ifI vR vI q lamR lamI : ι → ℝ) :
    leastSquaresKKTResidual net ifR ifI vR vI q lamR lamI =
      (leastSquaresNLP net).kktResidual (ifR, ifI, vR, vI, q)
        (Sum.elim (-lamR) (-lamI)) Empty.elim := rfl

/-- `leastSquaresKKTResidual` is everywhere nonnegative. -/
theorem leastSquaresKKTResidual_nonneg {ι : Type*} [Fintype ι] (net : ACNetwork ι)
    (ifR ifI vR vI q lamR lamI : ι → ℝ) :
    0 ≤ leastSquaresKKTResidual net ifR ifI vR vI q lamR lamI :=
  NonlinearProgram.kktResidual_nonneg (leastSquaresNLP net) _ _ _

/-- Under `IsNonvanishingVoltage`, `leastSquaresKKTResidual = 0` iff `(ifR, ifI, vR, vI, q)` is
variable-`Q` TPIA feasible, `ifR = lamR`, `ifI = lamI`, and `IsNetworkStationary` holds. -/
theorem leastSquaresKKTResidual_eq_zero_iff {ι : Type*} [Fintype ι] (net : ACNetwork ι)
    {ifR ifI vR vI q lamR lamI : ι → ℝ} (hV : IsNonvanishingVoltage vR vI) :
    leastSquaresKKTResidual net ifR ifI vR vI q lamR lamI = 0 ↔
      IsL2TPIAFeasible net ifR ifI vR vI q ∧
      ifR = lamR ∧ ifI = lamI ∧
      IsNetworkStationary net vR vI q lamR lamI := by
  rw [leastSquaresKKTResidual_def, NonlinearProgram.kktResidual_eq_zero_iff_isKKTPoint,
    NonlinearProgram.isKKTPoint_iff_fderiv_lagrangian (leastSquaresNLP net) _ _
      ((contDiffAt_leastSquaresNLP_obj (n := 1) net (ifR, ifI, vR, vI, q)).differentiableAt
        one_ne_zero)
      (fun c ↦ (contDiffAt_leastSquaresNLP_eqCon (n := 1) net hV c).differentiableAt
        one_ne_zero)
      (fun j ↦ Empty.elim j)]
  rw [← isL2TPIAFeasible_iff_leastSquaresNLP_isFeasible net hV]
  have hlag :
      fderiv ℝ (fun y : TPIAPrimal ι ↦
        (leastSquaresNLP net).lagrangian y (Sum.elim (-lamR) (-lamI)) Empty.elim)
        (ifR, ifI, vR, vI, q) =
      fderiv ℝ (fun y : TPIAPrimal ι ↦
        leastSquaresLagrangian net y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2 lamR lamI)
        (ifR, ifI, vR, vI, q) := by
    congr 1
    ext ⟨a, b, c, d, e⟩
    exact leastSquaresNLP_lagrangian_eq net a b c d e lamR lamI
  rw [hlag, fderiv_leastSquaresLagrangian_eq_zero_iff net hV]
  simp only [IsEmpty.forall_iff, true_and, sub_eq_zero]

/-- Total KKT violation residual for variable-`Q` split-source $L_1$ TPIA (`splitL1NLP`). -/
@[expose] noncomputable def splitL1KKTResidual {ι : Type*} [Fintype ι] (net : ACNetwork ι)
    (ifRPos ifRNeg ifIPos ifINeg vR vI q lamR lamI muRPos muRNeg muIPos muINeg : ι → ℝ) : ℝ :=
  (splitL1NLP net).kktResidual (ifRPos, ifRNeg, ifIPos, ifINeg, vR, vI, q)
    (Sum.elim (-lamR) (-lamI)) (splitBranchVec muRPos muRNeg muIPos muINeg)

/-- Definitional unfolding of `splitL1KKTResidual`. -/
theorem splitL1KKTResidual_def {ι : Type*} [Fintype ι] (net : ACNetwork ι)
    (ifRPos ifRNeg ifIPos ifINeg vR vI q lamR lamI muRPos muRNeg muIPos muINeg : ι → ℝ) :
    splitL1KKTResidual net ifRPos ifRNeg ifIPos ifINeg vR vI q
        lamR lamI muRPos muRNeg muIPos muINeg =
      (splitL1NLP net).kktResidual (ifRPos, ifRNeg, ifIPos, ifINeg, vR, vI, q)
        (Sum.elim (-lamR) (-lamI)) (splitBranchVec muRPos muRNeg muIPos muINeg) := rfl

/-- `splitL1KKTResidual` is everywhere nonnegative. -/
theorem splitL1KKTResidual_nonneg {ι : Type*} [Fintype ι] (net : ACNetwork ι)
    (ifRPos ifRNeg ifIPos ifINeg vR vI q lamR lamI muRPos muRNeg muIPos muINeg : ι → ℝ) :
    0 ≤ splitL1KKTResidual net ifRPos ifRNeg ifIPos ifINeg vR vI q
      lamR lamI muRPos muRNeg muIPos muINeg :=
  NonlinearProgram.kktResidual_nonneg (splitL1NLP net) _ _ _

/-- Under `IsNonvanishingVoltage`, `splitL1KKTResidual = 0` iff variable-`Q` primal feasibility,
dual nonnegativity, exact complementary slackness, branch stationarity, and `IsNetworkStationary`
all hold. -/
theorem splitL1KKTResidual_eq_zero_iff {ι : Type*} [Fintype ι] (net : ACNetwork ι)
    {ifRPos ifRNeg ifIPos ifINeg vR vI q lamR lamI muRPos muRNeg muIPos muINeg : ι → ℝ}
    (hV : IsNonvanishingVoltage vR vI) :
    splitL1KKTResidual net ifRPos ifRNeg ifIPos ifINeg vR vI q
        lamR lamI muRPos muRNeg muIPos muINeg = 0 ↔
      IsSplitL1Feasible net ifRPos ifRNeg ifIPos ifINeg vR vI q ∧
      (∀ i, 0 ≤ muRPos i ∧ 0 ≤ muRNeg i ∧ 0 ≤ muIPos i ∧ 0 ≤ muINeg i) ∧
      perturbedComplSlackness muRPos muRNeg muIPos muINeg ifRPos ifRNeg ifIPos ifINeg = 0 ∧
      IsRepairedSplitL1BranchStationary lamR lamI muRPos muRNeg muIPos muINeg ∧
      IsNetworkStationary net vR vI q lamR lamI := by
  rw [splitL1KKTResidual_def, NonlinearProgram.kktResidual_eq_zero_iff_isKKTPoint,
    NonlinearProgram.isKKTPoint_iff_fderiv_lagrangian (splitL1NLP net) _ _
      ((contDiffAt_splitL1NLP_obj (n := 1) net
        (ifRPos, ifRNeg, ifIPos, ifINeg, vR, vI, q)).differentiableAt one_ne_zero)
      (fun c ↦ (contDiffAt_splitL1NLP_eqCon (n := 1) net hV c).differentiableAt one_ne_zero)
      (fun j ↦ (contDiffAt_splitL1NLP_ineqCon (n := 1) net j
        (ifRPos, ifRNeg, ifIPos, ifINeg, vR, vI, q)).differentiableAt one_ne_zero)]
  rw [← isSplitL1Feasible_iff_splitL1NLP_isFeasible net hV]
  have hlag :
      fderiv ℝ (fun y : SplitL1Primal ι ↦
        (splitL1NLP net).lagrangian y (Sum.elim (-lamR) (-lamI))
          (splitBranchVec muRPos muRNeg muIPos muINeg))
        (ifRPos, ifRNeg, ifIPos, ifINeg, vR, vI, q) =
      fderiv ℝ (fun y : SplitL1Primal ι ↦
        repairedSplitL1Lagrangian net y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2.1
          y.2.2.2.2.2.1 y.2.2.2.2.2.2 lamR lamI muRPos muRNeg muIPos muINeg)
        (ifRPos, ifRNeg, ifIPos, ifINeg, vR, vI, q) := by
    congr 1
    ext ⟨a, b, c, d, e, f, g⟩
    exact splitL1NLP_lagrangian_eq net a b c d e f g lamR lamI muRPos muRNeg muIPos muINeg
  rw [hlag, fderiv_repairedSplitL1Lagrangian_eq_zero_iff net hV]
  simp only [splitL1NLP_ineqCon, Prod.forall, SplitBranch.forall_iff,
    splitBranchVec_realPos, splitBranchVec_realNeg, splitBranchVec_imagPos, splitBranchVec_imagNeg]
  constructor
  · rintro ⟨hfeas, hmu, hcomp, hbr, hnet⟩
    have hm' : ∀ i, 0 ≤ muRPos i ∧ 0 ≤ muRNeg i ∧ 0 ≤ muIPos i ∧ 0 ≤ muINeg i :=
      fun i ↦ ⟨hmu.1 i, hmu.2.1 i, hmu.2.2.1 i, hmu.2.2.2 i⟩
    have hf' := (isSplitL1Feasible_iff _ _ _ _ _ _ _ _).1 hfeas |>.2.2.2
    have hcomp0 : perturbedComplSlackness muRPos muRNeg muIPos muINeg
        ifRPos ifRNeg ifIPos ifINeg = 0 :=
      (perturbedComplSlackness_eq_zero_iff_of_nonneg
        (fun i ↦ (hm' i).1) (fun i ↦ (hm' i).2.1) (fun i ↦ (hm' i).2.2.1) (fun i ↦ (hm' i).2.2.2)
        hf'.1 hf'.2.1 hf'.2.2.1 hf'.2.2.2).2 fun i ↦
        ⟨hcomp.1 i, hcomp.2.1 i, hcomp.2.2.1 i, hcomp.2.2.2 i⟩
    exact ⟨hfeas, hm', hcomp0, hbr, hnet⟩
  · rintro ⟨hfeas, hm', hcomp0, hbr, hnet⟩
    have hf' := (isSplitL1Feasible_iff _ _ _ _ _ _ _ _).1 hfeas |>.2.2.2
    have hcomp := (perturbedComplSlackness_eq_zero_iff_of_nonneg
      (fun i ↦ (hm' i).1) (fun i ↦ (hm' i).2.1) (fun i ↦ (hm' i).2.2.1) (fun i ↦ (hm' i).2.2.2)
      hf'.1 hf'.2.1 hf'.2.2.1 hf'.2.2.2).1 hcomp0
    exact ⟨hfeas, ⟨fun i ↦ (hm' i).1, fun i ↦ (hm' i).2.1,
      fun i ↦ (hm' i).2.2.1, fun i ↦ (hm' i).2.2.2⟩,
      ⟨fun i ↦ (hcomp i).1, fun i ↦ (hcomp i).2.1,
        fun i ↦ (hcomp i).2.2.1, fun i ↦ (hcomp i).2.2.2⟩, hbr, hnet⟩

end KKTResidualCheck

/-! ### 2. Taylor Newton Linearization of KKT Conditions (Algorithm 1, Step 21) -/

section NewtonLinearization

/-- First-order Taylor Newton step equations for the PQ-bus least-squares TPIA KKT system at
iterate `(ifR, ifI, vR, vI, lamR, lamI)`. -/
@[expose] def IsL2PQNewtonStep {ι : Type*} [Fintype ι] (net : ACNetwork ι)
    (ifR ifI vR vI lamR lamI difR difI dvR dvI dlamR dlamI : ι → ℝ) : Prop :=
  (∀ i, fderiv ℝ (fun z : (ι → ℝ) × (ι → ℝ) ↦ kclResidualReal net z.1 z.2 net.reactivePower i)
      (vR, vI) (dvR, dvI) - difR i =
    -(kclResidualReal net vR vI net.reactivePower i - ifR i)) ∧
  (∀ i, fderiv ℝ (fun z : (ι → ℝ) × (ι → ℝ) ↦ kclResidualImag net z.1 z.2 net.reactivePower i)
      (vR, vI) (dvR, dvI) - difI i =
    -(kclResidualImag net vR vI net.reactivePower i - ifI i)) ∧
  difR - dlamR = -(ifR - lamR) ∧
  difI - dlamI = -(ifI - lamI) ∧
  fderiv ℝ (fun w : (ι → ℝ) × (ι → ℝ) × (ι → ℝ) × (ι → ℝ) ↦
      (net.conductance.transpose *ᵥ w.2.2.1 +
        nonlinearCurrentRealDerivVR net.activePower w.1 w.2.1 net.reactivePower * w.2.2.1 +
        net.susceptance.transpose *ᵥ w.2.2.2 +
        nonlinearCurrentImagDerivVR net.activePower w.1 w.2.1 net.reactivePower * w.2.2.2,
       -(net.susceptance.transpose *ᵥ w.2.2.1) +
        nonlinearCurrentRealDerivVI net.activePower w.1 w.2.1 net.reactivePower * w.2.2.1 +
        net.conductance.transpose *ᵥ w.2.2.2 +
        nonlinearCurrentImagDerivVI net.activePower w.1 w.2.1 net.reactivePower * w.2.2.2))
      (vR, vI, lamR, lamI) (dvR, dvI, dlamR, dlamI) =
    -(net.conductance.transpose *ᵥ lamR +
        nonlinearCurrentRealDerivVR net.activePower vR vI net.reactivePower * lamR +
        net.susceptance.transpose *ᵥ lamI +
        nonlinearCurrentImagDerivVR net.activePower vR vI net.reactivePower * lamI,
      -(net.susceptance.transpose *ᵥ lamR) +
        nonlinearCurrentRealDerivVI net.activePower vR vI net.reactivePower * lamR +
        net.conductance.transpose *ᵥ lamI +
        nonlinearCurrentImagDerivVI net.activePower vR vI net.reactivePower * lamI)

/-- **Newton Fixed-Point Characterization**: under `IsNonvanishingVoltage`, the zero Newton step
`(0, 0, 0, 0, 0, 0)` solves `IsL2PQNewtonStep` iff `(ifR, ifI, vR, vI, lamR, lamI)` satisfies the
exact KKT equations of `leastSquaresPQNLP`. -/
theorem isL2PQNewtonStep_zero_iff {ι : Type*} [Fintype ι] (net : ACNetwork ι)
    {ifR ifI vR vI lamR lamI : ι → ℝ} (hV : IsNonvanishingVoltage vR vI) :
    IsL2PQNewtonStep net ifR ifI vR vI lamR lamI 0 0 0 0 0 0 ↔
      IsL2PQTPIAFeasible net ifR ifI vR vI ∧
      ifR = lamR ∧ ifI = lamI ∧
      IsPQNetworkStationary net vR vI lamR lamI := by
  have hz2 : ((0 : ι → ℝ), (0 : ι → ℝ)) = 0 := rfl
  have hz4 : ((0 : ι → ℝ), (0 : ι → ℝ), (0 : (ι → ℝ) × (ι → ℝ))) = 0 := rfl
  rw [IsL2PQNewtonStep, hz2, hz4, isL2PQTPIAFeasible_iff, isL2TPIAFeasible_iff,
    isPQNetworkStationary_iff]
  simp only [ContinuousLinearMap.map_zero, Pi.zero_apply, sub_zero, eq_comm (a := (0 : ℝ)),
    eq_comm (a := (0 : ι → ℝ)), eq_comm (a := (0 : (ι → ℝ) × (ι → ℝ))),
    neg_eq_zero, Prod.mk_eq_zero, hV, true_and]
  constructor
  · rintro ⟨hR, hI, hlamR, hlamI, hadj⟩
    exact ⟨⟨funext hR, funext hI⟩, sub_eq_zero.1 hlamR, sub_eq_zero.1 hlamI, hadj⟩
  · rintro ⟨⟨hR, hI⟩, rfl, rfl, hadj⟩
    exact ⟨fun i ↦ congr_fun hR i, fun i ↦ congr_fun hI i, sub_self _, sub_self _, hadj⟩

/-- **First-Order Taylor Newton KCL Remainder**: along any Newton step solving
`IsL2PQNewtonStep`, the updated nonlinear KCL real residual at `(vR + dvR, vI + dvI, ifR + difR)`
is `o(‖(dvR, dvI)‖)` as `(dvR, dvI) → 0`. -/
theorem kclResidualReal_newton_remainder_littleO {ι : Type*} [Fintype ι] (net : ACNetwork ι)
    {ifR vR vI : ι → ℝ} (hV : IsNonvanishingVoltage vR vI) (i : ι) :
    (fun dv : (ι → ℝ) × (ι → ℝ) ↦
      kclResidualReal net (vR + dv.1) (vI + dv.2) net.reactivePower i -
        (ifR i + (fderiv ℝ (fun z : (ι → ℝ) × (ι → ℝ) ↦
          kclResidualReal net z.1 z.2 net.reactivePower i) (vR, vI) dv +
          (kclResidualReal net vR vI net.reactivePower i - ifR i)))) =o[𝓝 (0 : (ι → ℝ) × (ι → ℝ))]
      fun dv ↦ dv := by
  have hd : DifferentiableAt ℝ (fun z : (ι → ℝ) × (ι → ℝ) ↦
      kclResidualReal net z.1 z.2 net.reactivePower i) (vR, vI) :=
    (hasFDerivAt_kclResidualReal_fixedQ net net.reactivePower hV i).differentiableAt
  have hf := hd.hasFDerivAt.isLittleO
  have hconv : Tendsto (fun dv : (ι → ℝ) × (ι → ℝ) ↦ (vR, vI) + dv)
      (𝓝 (0 : (ι → ℝ) × (ι → ℝ))) (𝓝 (vR, vI)) := by
    have ht : Tendsto (fun dv : (ι → ℝ) × (ι → ℝ) ↦ (vR, vI) + dv)
        (𝓝 (0 : (ι → ℝ) × (ι → ℝ))) (𝓝 ((vR, vI) + 0)) :=
      tendsto_const_nhds.add tendsto_id
    rwa [add_zero] at ht
  have hcomp := hf.comp_tendsto hconv
  refine hcomp.congr' (Eventually.of_forall fun dv ↦ ?_) (Eventually.of_forall fun dv ↦ ?_)
  · simp only [Function.comp_apply, Prod.fst_add, Prod.snd_add, add_sub_cancel_left]
    ring
  · simp only [Function.comp_apply, add_sub_cancel_left]

/-- **First-Order Taylor Newton Imaginary KCL Remainder**: at any nonvanishing-voltage iterate
`(vR, vI)`, the updated PQ-bus imaginary KCL residual at `(vR + dvR, vI + dvI)` agrees with its
first-order Newton linearization up to `o(‖(dvR, dvI)‖)` as `(dvR, dvI) → 0`. -/
theorem kclResidualImag_newton_remainder_littleO {ι : Type*} [Fintype ι] (net : ACNetwork ι)
    {ifI vR vI : ι → ℝ} (hV : IsNonvanishingVoltage vR vI) (i : ι) :
    (fun dv : (ι → ℝ) × (ι → ℝ) ↦
      kclResidualImag net (vR + dv.1) (vI + dv.2) net.reactivePower i -
        (ifI i + (fderiv ℝ (fun z : (ι → ℝ) × (ι → ℝ) ↦
          kclResidualImag net z.1 z.2 net.reactivePower i) (vR, vI) dv +
          (kclResidualImag net vR vI net.reactivePower i - ifI i)))) =o[𝓝 (0 : (ι → ℝ) × (ι → ℝ))]
      fun dv ↦ dv := by
  have hd : DifferentiableAt ℝ (fun z : (ι → ℝ) × (ι → ℝ) ↦
      kclResidualImag net z.1 z.2 net.reactivePower i) (vR, vI) :=
    (hasFDerivAt_kclResidualImag_fixedQ net net.reactivePower hV i).differentiableAt
  have hf := hd.hasFDerivAt.isLittleO
  have hconv : Tendsto (fun dv : (ι → ℝ) × (ι → ℝ) ↦ (vR, vI) + dv)
      (𝓝 (0 : (ι → ℝ) × (ι → ℝ))) (𝓝 (vR, vI)) := by
    have ht : Tendsto (fun dv : (ι → ℝ) × (ι → ℝ) ↦ (vR, vI) + dv)
        (𝓝 (0 : (ι → ℝ) × (ι → ℝ))) (𝓝 ((vR, vI) + 0)) :=
      tendsto_const_nhds.add tendsto_id
    rwa [add_zero] at ht
  have hcomp := hf.comp_tendsto hconv
  refine hcomp.congr' (Eventually.of_forall fun dv ↦ ?_) (Eventually.of_forall fun dv ↦ ?_)
  · simp only [Function.comp_apply, Prod.fst_add, Prod.snd_add, add_sub_cancel_left]
    ring
  · simp only [Function.comp_apply, add_sub_cancel_left]

/-- First-order Taylor Newton step equations for the variable-`Q` least-squares TPIA KKT system
at iterate `(ifR, ifI, vR, vI, q, lamR, lamI)`. -/
@[expose] def IsL2NewtonStep {ι : Type*} [Fintype ι] (net : ACNetwork ι)
    (ifR ifI vR vI q lamR lamI difR difI dvR dvI dq dlamR dlamI : ι → ℝ) : Prop :=
  (∀ i, fderiv ℝ (fun z : (ι → ℝ) × (ι → ℝ) × (ι → ℝ) ↦ kclResidualReal net z.1 z.2.1 z.2.2 i)
      (vR, vI, q) (dvR, dvI, dq) - difR i =
    -(kclResidualReal net vR vI q i - ifR i)) ∧
  (∀ i, fderiv ℝ (fun z : (ι → ℝ) × (ι → ℝ) × (ι → ℝ) ↦ kclResidualImag net z.1 z.2.1 z.2.2 i)
      (vR, vI, q) (dvR, dvI, dq) - difI i =
    -(kclResidualImag net vR vI q i - ifI i)) ∧
  difR - dlamR = -(ifR - lamR) ∧
  difI - dlamI = -(ifI - lamI) ∧
  fderiv ℝ (fun w : (ι → ℝ) × (ι → ℝ) × (ι → ℝ) × (ι → ℝ) × (ι → ℝ) ↦
      (nonlinearCurrentRealDerivQ w.1 w.2.1 * w.2.2.2.1 +
        nonlinearCurrentImagDerivQ w.1 w.2.1 * w.2.2.2.2,
       net.conductance.transpose *ᵥ w.2.2.2.1 +
        nonlinearCurrentRealDerivVR net.activePower w.1 w.2.1 w.2.2.1 * w.2.2.2.1 +
        net.susceptance.transpose *ᵥ w.2.2.2.2 +
        nonlinearCurrentImagDerivVR net.activePower w.1 w.2.1 w.2.2.1 * w.2.2.2.2,
       -(net.susceptance.transpose *ᵥ w.2.2.2.1) +
        nonlinearCurrentRealDerivVI net.activePower w.1 w.2.1 w.2.2.1 * w.2.2.2.1 +
        net.conductance.transpose *ᵥ w.2.2.2.2 +
        nonlinearCurrentImagDerivVI net.activePower w.1 w.2.1 w.2.2.1 * w.2.2.2.2))
      (vR, vI, q, lamR, lamI) (dvR, dvI, dq, dlamR, dlamI) =
    -(nonlinearCurrentRealDerivQ vR vI * lamR + nonlinearCurrentImagDerivQ vR vI * lamI,
      net.conductance.transpose *ᵥ lamR +
        nonlinearCurrentRealDerivVR net.activePower vR vI q * lamR +
        net.susceptance.transpose *ᵥ lamI +
        nonlinearCurrentImagDerivVR net.activePower vR vI q * lamI,
      -(net.susceptance.transpose *ᵥ lamR) +
        nonlinearCurrentRealDerivVI net.activePower vR vI q * lamR +
        net.conductance.transpose *ᵥ lamI +
        nonlinearCurrentImagDerivVI net.activePower vR vI q * lamI)

/-- **Variable-`Q` Newton Fixed-Point Characterization**: under `IsNonvanishingVoltage`, the zero
Newton step `(0, 0, 0, 0, 0, 0, 0)` solves `IsL2NewtonStep` iff `(ifR, ifI, vR, vI, q, lamR,
lamI)` satisfies the exact KKT equations of `leastSquaresNLP`. -/
theorem isL2NewtonStep_zero_iff {ι : Type*} [Fintype ι] (net : ACNetwork ι)
    {ifR ifI vR vI q lamR lamI : ι → ℝ} (hV : IsNonvanishingVoltage vR vI) :
    IsL2NewtonStep net ifR ifI vR vI q lamR lamI 0 0 0 0 0 0 0 ↔
      IsL2TPIAFeasible net ifR ifI vR vI q ∧
      ifR = lamR ∧ ifI = lamI ∧
      IsNetworkStationary net vR vI q lamR lamI := by
  have hz3 : ((0 : ι → ℝ), (0 : ι → ℝ), (0 : ι → ℝ)) = 0 := rfl
  have hz5 : ((0 : ι → ℝ), (0 : ι → ℝ), (0 : ι → ℝ), (0 : ι → ℝ), (0 : ι → ℝ)) = 0 := rfl
  rw [IsL2NewtonStep, hz5, hz3, isL2TPIAFeasible_iff, isNetworkStationary_iff]
  simp only [ContinuousLinearMap.map_zero, Pi.zero_apply, sub_zero, eq_comm (a := (0 : ℝ)),
    eq_comm (a := (0 : ι → ℝ)), eq_comm (a := (0 : (ι → ℝ) × (ι → ℝ) × (ι → ℝ))),
    neg_eq_zero, Prod.mk_eq_zero, hV, true_and]
  constructor
  · rintro ⟨hR, hI, hlamR, hlamI, hadj⟩
    exact ⟨⟨funext hR, funext hI⟩, sub_eq_zero.1 hlamR, sub_eq_zero.1 hlamI, hadj⟩
  · rintro ⟨⟨hR, hI⟩, rfl, rfl, hadj⟩
    exact ⟨fun i ↦ congr_fun hR i, fun i ↦ congr_fun hI i, sub_self _, sub_self _, hadj⟩

/-- **Variable-`Q` First-Order Taylor Newton Real KCL Remainder**: at any nonvanishing-voltage
iterate `(vR, vI, q)`, the updated real KCL residual at `(vR + dvR, vI + dvI, q + dq)` agrees
with its first-order Newton linearization up to `o(‖(dvR, dvI, dq)‖)`. -/
theorem kclResidualReal_varQ_newton_remainder_littleO {ι : Type*} [Fintype ι] (net : ACNetwork ι)
    {ifR vR vI q : ι → ℝ} (hV : IsNonvanishingVoltage vR vI) (i : ι) :
    (fun d : (ι → ℝ) × (ι → ℝ) × (ι → ℝ) ↦
      kclResidualReal net (vR + d.1) (vI + d.2.1) (q + d.2.2) i -
        (ifR i + (fderiv ℝ (fun z : (ι → ℝ) × (ι → ℝ) × (ι → ℝ) ↦
          kclResidualReal net z.1 z.2.1 z.2.2 i) (vR, vI, q) d +
          (kclResidualReal net vR vI q i - ifR i)))) =o[𝓝 (0 : (ι → ℝ) × (ι → ℝ) × (ι → ℝ))]
      fun d ↦ d := by
  have hd : DifferentiableAt ℝ (fun z : (ι → ℝ) × (ι → ℝ) × (ι → ℝ) ↦
      kclResidualReal net z.1 z.2.1 z.2.2 i) (vR, vI, q) :=
    (hasFDerivAt_kclResidualReal net hV i).differentiableAt
  have hf := hd.hasFDerivAt.isLittleO
  have hconv : Tendsto (fun d : (ι → ℝ) × (ι → ℝ) × (ι → ℝ) ↦ (vR, vI, q) + d)
      (𝓝 (0 : (ι → ℝ) × (ι → ℝ) × (ι → ℝ))) (𝓝 (vR, vI, q)) := by
    have ht : Tendsto (fun d : (ι → ℝ) × (ι → ℝ) × (ι → ℝ) ↦ (vR, vI, q) + d)
        (𝓝 (0 : (ι → ℝ) × (ι → ℝ) × (ι → ℝ))) (𝓝 ((vR, vI, q) + 0)) :=
      tendsto_const_nhds.add tendsto_id
    rwa [add_zero] at ht
  have hcomp := hf.comp_tendsto hconv
  refine hcomp.congr' (Eventually.of_forall fun d ↦ ?_) (Eventually.of_forall fun d ↦ ?_)
  · simp only [Function.comp_apply, Prod.fst_add, Prod.snd_add, add_sub_cancel_left]
    ring
  · simp only [Function.comp_apply, add_sub_cancel_left]

/-- **Variable-`Q` First-Order Taylor Newton Imaginary KCL Remainder**: at any nonvanishing-voltage
iterate `(vR, vI, q)`, the updated imaginary KCL residual at `(vR + dvR, vI + dvI, q + dq)`
agrees with its first-order Newton linearization up to `o(‖(dvR, dvI, dq)‖)`. -/
theorem kclResidualImag_varQ_newton_remainder_littleO {ι : Type*} [Fintype ι] (net : ACNetwork ι)
    {ifI vR vI q : ι → ℝ} (hV : IsNonvanishingVoltage vR vI) (i : ι) :
    (fun d : (ι → ℝ) × (ι → ℝ) × (ι → ℝ) ↦
      kclResidualImag net (vR + d.1) (vI + d.2.1) (q + d.2.2) i -
        (ifI i + (fderiv ℝ (fun z : (ι → ℝ) × (ι → ℝ) × (ι → ℝ) ↦
          kclResidualImag net z.1 z.2.1 z.2.2 i) (vR, vI, q) d +
          (kclResidualImag net vR vI q i - ifI i)))) =o[𝓝 (0 : (ι → ℝ) × (ι → ℝ) × (ι → ℝ))]
      fun d ↦ d := by
  have hd : DifferentiableAt ℝ (fun z : (ι → ℝ) × (ι → ℝ) × (ι → ℝ) ↦
      kclResidualImag net z.1 z.2.1 z.2.2 i) (vR, vI, q) :=
    (hasFDerivAt_kclResidualImag net hV i).differentiableAt
  have hf := hd.hasFDerivAt.isLittleO
  have hconv : Tendsto (fun d : (ι → ℝ) × (ι → ℝ) × (ι → ℝ) ↦ (vR, vI, q) + d)
      (𝓝 (0 : (ι → ℝ) × (ι → ℝ) × (ι → ℝ))) (𝓝 (vR, vI, q)) := by
    have ht : Tendsto (fun d : (ι → ℝ) × (ι → ℝ) × (ι → ℝ) ↦ (vR, vI, q) + d)
        (𝓝 (0 : (ι → ℝ) × (ι → ℝ) × (ι → ℝ))) (𝓝 ((vR, vI, q) + 0)) :=
      tendsto_const_nhds.add tendsto_id
    rwa [add_zero] at ht
  have hcomp := hf.comp_tendsto hconv
  refine hcomp.congr' (Eventually.of_forall fun d ↦ ?_) (Eventually.of_forall fun d ↦ ?_)
  · simp only [Function.comp_apply, Prod.fst_add, Prod.snd_add, add_sub_cancel_left]
    ring
  · simp only [Function.comp_apply, add_sub_cancel_left]

/-- First-order Taylor Newton step equations for the PQ-bus split-source $L_1$ TPIA perturbed
KKT system (`splitL1PQNLP`) with branchwise complementarity perturbation target `μBar : ℝ`. -/
@[expose] def IsSplitL1PQNewtonStep {ι : Type*} [Fintype ι] (net : ACNetwork ι) (μBar : ℝ)
    (ifRPos ifRNeg ifIPos ifINeg vR vI lamR lamI muRPos muRNeg muIPos muINeg
      difRP difRN difIP difIN dvR dvI dlamR dlamI dmuRP dmuRN dmuIP dmuIN : ι → ℝ) : Prop :=
  (∀ i, fderiv ℝ (fun z : (ι → ℝ) × (ι → ℝ) ↦ kclResidualReal net z.1 z.2 net.reactivePower i)
      (vR, vI) (dvR, dvI) - (difRP i - difRN i) =
    -(kclResidualReal net vR vI net.reactivePower i - (ifRPos i - ifRNeg i))) ∧
  (∀ i, fderiv ℝ (fun z : (ι → ℝ) × (ι → ℝ) ↦ kclResidualImag net z.1 z.2 net.reactivePower i)
      (vR, vI) (dvR, dvI) - (difIP i - difIN i) =
    -(kclResidualImag net vR vI net.reactivePower i - (ifIPos i - ifINeg i))) ∧
  (∀ i, -dlamR i - dmuRP i = -(1 - lamR i - muRPos i)) ∧
  (∀ i, dlamR i - dmuRN i = -(1 + lamR i - muRNeg i)) ∧
  (∀ i, -dlamI i - dmuIP i = -(1 - lamI i - muIPos i)) ∧
  (∀ i, dlamI i - dmuIN i = -(1 + lamI i - muINeg i)) ∧
  (∀ i, muRPos i * difRP i + ifRPos i * dmuRP i = -(muRPos i * ifRPos i - μBar)) ∧
  (∀ i, muRNeg i * difRN i + ifRNeg i * dmuRN i = -(muRNeg i * ifRNeg i - μBar)) ∧
  (∀ i, muIPos i * difIP i + ifIPos i * dmuIP i = -(muIPos i * ifIPos i - μBar)) ∧
  (∀ i, muINeg i * difIN i + ifINeg i * dmuIN i = -(muINeg i * ifINeg i - μBar)) ∧
  fderiv ℝ (fun w : (ι → ℝ) × (ι → ℝ) × (ι → ℝ) × (ι → ℝ) ↦
      (net.conductance.transpose *ᵥ w.2.2.1 +
        nonlinearCurrentRealDerivVR net.activePower w.1 w.2.1 net.reactivePower * w.2.2.1 +
        net.susceptance.transpose *ᵥ w.2.2.2 +
        nonlinearCurrentImagDerivVR net.activePower w.1 w.2.1 net.reactivePower * w.2.2.2,
       -(net.susceptance.transpose *ᵥ w.2.2.1) +
        nonlinearCurrentRealDerivVI net.activePower w.1 w.2.1 net.reactivePower * w.2.2.1 +
        net.conductance.transpose *ᵥ w.2.2.2 +
        nonlinearCurrentImagDerivVI net.activePower w.1 w.2.1 net.reactivePower * w.2.2.2))
      (vR, vI, lamR, lamI) (dvR, dvI, dlamR, dlamI) =
    -(net.conductance.transpose *ᵥ lamR +
        nonlinearCurrentRealDerivVR net.activePower vR vI net.reactivePower * lamR +
        net.susceptance.transpose *ᵥ lamI +
        nonlinearCurrentImagDerivVR net.activePower vR vI net.reactivePower * lamI,
      -(net.susceptance.transpose *ᵥ lamR) +
        nonlinearCurrentRealDerivVI net.activePower vR vI net.reactivePower * lamR +
        net.conductance.transpose *ᵥ lamI +
        nonlinearCurrentImagDerivVI net.activePower vR vI net.reactivePower * lamI)

/-- **Split-$L_1$ PQ Perturbed Newton Fixed-Point Characterization**: under `IsNonvanishingVoltage`
and primal/dual nonnegativity, the zero Newton step solves `IsSplitL1PQNewtonStep net μBar` iff
primal feasibility, dual nonnegativity, uniform perturbed complementarity `μ_b * i_{f,b} = μBar`
(hence `perturbedComplSlackness = 4 * Fintype.card ι * μBar`), branch stationarity, and
`IsPQNetworkStationary` hold. -/
theorem isSplitL1PQNewtonStep_zero_perturbed_iff {ι : Type*} [Fintype ι] (net : ACNetwork ι)
    (μBar : ℝ) {ifRPos ifRNeg ifIPos ifINeg vR vI lamR lamI muRPos muRNeg muIPos muINeg : ι → ℝ}
    (hV : IsNonvanishingVoltage vR vI)
    (hf_nn : ∀ i, 0 ≤ ifRPos i ∧ 0 ≤ ifRNeg i ∧ 0 ≤ ifIPos i ∧ 0 ≤ ifINeg i)
    (hm_nn : ∀ i, 0 ≤ muRPos i ∧ 0 ≤ muRNeg i ∧ 0 ≤ muIPos i ∧ 0 ≤ muINeg i) :
    IsSplitL1PQNewtonStep net μBar ifRPos ifRNeg ifIPos ifINeg vR vI
        lamR lamI muRPos muRNeg muIPos muINeg 0 0 0 0 0 0 0 0 0 0 0 0 ↔
      IsSplitL1PQFeasible net ifRPos ifRNeg ifIPos ifINeg vR vI ∧
      (∀ i, muRPos i * ifRPos i = μBar ∧ muRNeg i * ifRNeg i = μBar ∧
        muIPos i * ifIPos i = μBar ∧ muINeg i * ifINeg i = μBar) ∧
      perturbedComplSlackness muRPos muRNeg muIPos muINeg ifRPos ifRNeg ifIPos ifINeg =
        4 * (Fintype.card ι : ℝ) * μBar ∧
      IsRepairedSplitL1BranchStationary lamR lamI muRPos muRNeg muIPos muINeg ∧
      IsPQNetworkStationary net vR vI lamR lamI := by
  have hz2 : ((0 : ι → ℝ), (0 : ι → ℝ)) = 0 := rfl
  have hz4 : ((0 : ι → ℝ), (0 : ι → ℝ), (0 : (ι → ℝ) × (ι → ℝ))) = 0 := rfl
  rw [IsSplitL1PQNewtonStep, hz2, hz4, isSplitL1PQFeasible_iff, isSplitL1Feasible_iff,
    isRepairedSplitL1BranchStationary_iff, isPQNetworkStationary_iff]
  simp only [ContinuousLinearMap.map_zero, Pi.zero_apply, sub_zero, mul_zero, add_zero, neg_zero,
    zero_eq_neg, sub_eq_zero, eq_comm (a := (0 : (ι → ℝ) × (ι → ℝ))), neg_eq_zero,
    Prod.mk_eq_zero, hV, true_and]
  constructor
  · rintro ⟨hR, hI, hRP, hRN, hIP, hIN, hcRP, hcRN, hcIP, hcIN, hadj⟩
    have hcomp : ∀ i, muRPos i * ifRPos i = μBar ∧ muRNeg i * ifRNeg i = μBar ∧
        muIPos i * ifIPos i = μBar ∧ muINeg i * ifINeg i = μBar :=
      fun i ↦ ⟨hcRP i, hcRN i, hcIP i, hcIN i⟩
    refine ⟨⟨funext hR, funext hI, fun i ↦ (hf_nn i).1, fun i ↦ (hf_nn i).2.1,
      fun i ↦ (hf_nn i).2.2.1, fun i ↦ (hf_nn i).2.2.2⟩, hcomp, ?_,
      ⟨hRP, hRN, hIP, hIN⟩, hadj⟩
    simp only [perturbedComplSlackness_apply, dotProduct]
    have h1 : (∑ i, muRPos i * ifRPos i) = ∑ _i : ι, μBar :=
      Finset.sum_congr rfl fun i _ ↦ (hcomp i).1
    have h2 : (∑ i, muRNeg i * ifRNeg i) = ∑ _i : ι, μBar :=
      Finset.sum_congr rfl fun i _ ↦ (hcomp i).2.1
    have h3 : (∑ i, muIPos i * ifIPos i) = ∑ _i : ι, μBar :=
      Finset.sum_congr rfl fun i _ ↦ (hcomp i).2.2.1
    have h4 : (∑ i, muINeg i * ifINeg i) = ∑ _i : ι, μBar :=
      Finset.sum_congr rfl fun i _ ↦ (hcomp i).2.2.2
    rw [h1, h2, h3, h4, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  · rintro ⟨⟨hR, hI, _⟩, hcomp, _, ⟨hRP, hRN, hIP, hIN⟩, hadj⟩
    let _ := hm_nn
    exact ⟨fun i ↦ congr_fun hR i, fun i ↦ congr_fun hI i, hRP, hRN, hIP, hIN,
      fun i ↦ (hcomp i).1, fun i ↦ (hcomp i).2.1,
      fun i ↦ (hcomp i).2.2.1, fun i ↦ (hcomp i).2.2.2, hadj⟩

/-- **Split-$L_1$ PQ Exact KKT Fixed-Point Characterization** (`μBar = 0`): under
`IsNonvanishingVoltage` and primal/dual nonnegativity, the zero Newton step solves
`IsSplitL1PQNewtonStep net 0` iff `splitL1PQKKTResidual = 0`. -/
theorem isSplitL1PQNewtonStep_zero_iff {ι : Type*} [Fintype ι] (net : ACNetwork ι)
    {ifRPos ifRNeg ifIPos ifINeg vR vI lamR lamI muRPos muRNeg muIPos muINeg : ι → ℝ}
    (hV : IsNonvanishingVoltage vR vI)
    (hf_nn : ∀ i, 0 ≤ ifRPos i ∧ 0 ≤ ifRNeg i ∧ 0 ≤ ifIPos i ∧ 0 ≤ ifINeg i)
    (hm_nn : ∀ i, 0 ≤ muRPos i ∧ 0 ≤ muRNeg i ∧ 0 ≤ muIPos i ∧ 0 ≤ muINeg i) :
    IsSplitL1PQNewtonStep net 0 ifRPos ifRNeg ifIPos ifINeg vR vI
        lamR lamI muRPos muRNeg muIPos muINeg 0 0 0 0 0 0 0 0 0 0 0 0 ↔
      splitL1PQKKTResidual net ifRPos ifRNeg ifIPos ifINeg vR vI
        lamR lamI muRPos muRNeg muIPos muINeg = 0 := by
  rw [isSplitL1PQNewtonStep_zero_perturbed_iff net 0 hV hf_nn hm_nn,
    splitL1PQKKTResidual_eq_zero_iff net hV]
  simp only [mul_zero]
  constructor
  · rintro ⟨hfeas, _, hpert, hbr, hnet⟩
    exact ⟨hfeas, hm_nn, hpert, hbr, hnet⟩
  · rintro ⟨hfeas, _, hpert, hbr, hnet⟩
    have hcomp := (perturbedComplSlackness_eq_zero_iff_of_nonneg
      (fun i ↦ (hm_nn i).1) (fun i ↦ (hm_nn i).2.1)
      (fun i ↦ (hm_nn i).2.2.1) (fun i ↦ (hm_nn i).2.2.2)
      (fun i ↦ (hf_nn i).1) (fun i ↦ (hf_nn i).2.1)
      (fun i ↦ (hf_nn i).2.2.1) (fun i ↦ (hf_nn i).2.2.2)).1 hpert
    exact ⟨hfeas, hcomp, hpert, hbr, hnet⟩

/-- First-order Taylor Newton step equations for the variable-`Q` split-source $L_1$ TPIA perturbed
KKT system (`splitL1NLP`) with branchwise complementarity perturbation target `μBar : ℝ`. -/
@[expose] def IsSplitL1NewtonStep {ι : Type*} [Fintype ι] (net : ACNetwork ι) (μBar : ℝ)
    (ifRPos ifRNeg ifIPos ifINeg vR vI q lamR lamI muRPos muRNeg muIPos muINeg
      difRP difRN difIP difIN dvR dvI dq dlamR dlamI dmuRP dmuRN dmuIP dmuIN : ι → ℝ) : Prop :=
  (∀ i, fderiv ℝ (fun z : (ι → ℝ) × (ι → ℝ) × (ι → ℝ) ↦ kclResidualReal net z.1 z.2.1 z.2.2 i)
      (vR, vI, q) (dvR, dvI, dq) - (difRP i - difRN i) =
    -(kclResidualReal net vR vI q i - (ifRPos i - ifRNeg i))) ∧
  (∀ i, fderiv ℝ (fun z : (ι → ℝ) × (ι → ℝ) × (ι → ℝ) ↦ kclResidualImag net z.1 z.2.1 z.2.2 i)
      (vR, vI, q) (dvR, dvI, dq) - (difIP i - difIN i) =
    -(kclResidualImag net vR vI q i - (ifIPos i - ifINeg i))) ∧
  (∀ i, -dlamR i - dmuRP i = -(1 - lamR i - muRPos i)) ∧
  (∀ i, dlamR i - dmuRN i = -(1 + lamR i - muRNeg i)) ∧
  (∀ i, -dlamI i - dmuIP i = -(1 - lamI i - muIPos i)) ∧
  (∀ i, dlamI i - dmuIN i = -(1 + lamI i - muINeg i)) ∧
  (∀ i, muRPos i * difRP i + ifRPos i * dmuRP i = -(muRPos i * ifRPos i - μBar)) ∧
  (∀ i, muRNeg i * difRN i + ifRNeg i * dmuRN i = -(muRNeg i * ifRNeg i - μBar)) ∧
  (∀ i, muIPos i * difIP i + ifIPos i * dmuIP i = -(muIPos i * ifIPos i - μBar)) ∧
  (∀ i, muINeg i * difIN i + ifINeg i * dmuIN i = -(muINeg i * ifINeg i - μBar)) ∧
  fderiv ℝ (fun w : (ι → ℝ) × (ι → ℝ) × (ι → ℝ) × (ι → ℝ) × (ι → ℝ) ↦
      (nonlinearCurrentRealDerivQ w.1 w.2.1 * w.2.2.2.1 +
        nonlinearCurrentImagDerivQ w.1 w.2.1 * w.2.2.2.2,
       net.conductance.transpose *ᵥ w.2.2.2.1 +
        nonlinearCurrentRealDerivVR net.activePower w.1 w.2.1 w.2.2.1 * w.2.2.2.1 +
        net.susceptance.transpose *ᵥ w.2.2.2.2 +
        nonlinearCurrentImagDerivVR net.activePower w.1 w.2.1 w.2.2.1 * w.2.2.2.2,
       -(net.susceptance.transpose *ᵥ w.2.2.2.1) +
        nonlinearCurrentRealDerivVI net.activePower w.1 w.2.1 w.2.2.1 * w.2.2.2.1 +
        net.conductance.transpose *ᵥ w.2.2.2.2 +
        nonlinearCurrentImagDerivVI net.activePower w.1 w.2.1 w.2.2.1 * w.2.2.2.2))
      (vR, vI, q, lamR, lamI) (dvR, dvI, dq, dlamR, dlamI) =
    -(nonlinearCurrentRealDerivQ vR vI * lamR + nonlinearCurrentImagDerivQ vR vI * lamI,
      net.conductance.transpose *ᵥ lamR +
        nonlinearCurrentRealDerivVR net.activePower vR vI q * lamR +
        net.susceptance.transpose *ᵥ lamI +
        nonlinearCurrentImagDerivVR net.activePower vR vI q * lamI,
      -(net.susceptance.transpose *ᵥ lamR) +
        nonlinearCurrentRealDerivVI net.activePower vR vI q * lamR +
        net.conductance.transpose *ᵥ lamI +
        nonlinearCurrentImagDerivVI net.activePower vR vI q * lamI)

/-- **Split-$L_1$ Variable-`Q` Perturbed Newton Fixed-Point Characterization**: under
`IsNonvanishingVoltage` and primal/dual nonnegativity, the zero Newton step solves
`IsSplitL1NewtonStep net μBar` iff primal feasibility, dual nonnegativity, uniform perturbed
complementarity (`perturbedComplSlackness = 4 * Fintype.card ι * μBar`), branch stationarity, and
`IsNetworkStationary` hold. -/
theorem isSplitL1NewtonStep_zero_perturbed_iff {ι : Type*} [Fintype ι] (net : ACNetwork ι)
    (μBar : ℝ)
    {ifRPos ifRNeg ifIPos ifINeg vR vI q lamR lamI muRPos muRNeg muIPos muINeg : ι → ℝ}
    (hV : IsNonvanishingVoltage vR vI)
    (hf_nn : ∀ i, 0 ≤ ifRPos i ∧ 0 ≤ ifRNeg i ∧ 0 ≤ ifIPos i ∧ 0 ≤ ifINeg i)
    (hm_nn : ∀ i, 0 ≤ muRPos i ∧ 0 ≤ muRNeg i ∧ 0 ≤ muIPos i ∧ 0 ≤ muINeg i) :
    IsSplitL1NewtonStep net μBar ifRPos ifRNeg ifIPos ifINeg vR vI q
        lamR lamI muRPos muRNeg muIPos muINeg 0 0 0 0 0 0 0 0 0 0 0 0 0 ↔
      IsSplitL1Feasible net ifRPos ifRNeg ifIPos ifINeg vR vI q ∧
      (∀ i, muRPos i * ifRPos i = μBar ∧ muRNeg i * ifRNeg i = μBar ∧
        muIPos i * ifIPos i = μBar ∧ muINeg i * ifINeg i = μBar) ∧
      perturbedComplSlackness muRPos muRNeg muIPos muINeg ifRPos ifRNeg ifIPos ifINeg =
        4 * (Fintype.card ι : ℝ) * μBar ∧
      IsRepairedSplitL1BranchStationary lamR lamI muRPos muRNeg muIPos muINeg ∧
      IsNetworkStationary net vR vI q lamR lamI := by
  have hz3 : ((0 : ι → ℝ), (0 : ι → ℝ), (0 : ι → ℝ)) = 0 := rfl
  have hz5 : ((0 : ι → ℝ), (0 : ι → ℝ), (0 : ι → ℝ), (0 : ι → ℝ), (0 : ι → ℝ)) = 0 := rfl
  rw [IsSplitL1NewtonStep, hz5, hz3, isSplitL1Feasible_iff,
    isRepairedSplitL1BranchStationary_iff, isNetworkStationary_iff]
  simp only [ContinuousLinearMap.map_zero, Pi.zero_apply, sub_zero, mul_zero, add_zero, neg_zero,
    zero_eq_neg, sub_eq_zero, eq_comm (a := (0 : (ι → ℝ) × (ι → ℝ) × (ι → ℝ))), neg_eq_zero,
    Prod.mk_eq_zero, hV, true_and]
  constructor
  · rintro ⟨hR, hI, hRP, hRN, hIP, hIN, hcRP, hcRN, hcIP, hcIN, hadj⟩
    have hcomp : ∀ i, muRPos i * ifRPos i = μBar ∧ muRNeg i * ifRNeg i = μBar ∧
        muIPos i * ifIPos i = μBar ∧ muINeg i * ifINeg i = μBar :=
      fun i ↦ ⟨hcRP i, hcRN i, hcIP i, hcIN i⟩
    refine ⟨⟨funext hR, funext hI, fun i ↦ (hf_nn i).1, fun i ↦ (hf_nn i).2.1,
      fun i ↦ (hf_nn i).2.2.1, fun i ↦ (hf_nn i).2.2.2⟩, hcomp, ?_,
      ⟨hRP, hRN, hIP, hIN⟩, hadj⟩
    simp only [perturbedComplSlackness_apply, dotProduct]
    have h1 : (∑ i, muRPos i * ifRPos i) = ∑ _i : ι, μBar :=
      Finset.sum_congr rfl fun i _ ↦ (hcomp i).1
    have h2 : (∑ i, muRNeg i * ifRNeg i) = ∑ _i : ι, μBar :=
      Finset.sum_congr rfl fun i _ ↦ (hcomp i).2.1
    have h3 : (∑ i, muIPos i * ifIPos i) = ∑ _i : ι, μBar :=
      Finset.sum_congr rfl fun i _ ↦ (hcomp i).2.2.1
    have h4 : (∑ i, muINeg i * ifINeg i) = ∑ _i : ι, μBar :=
      Finset.sum_congr rfl fun i _ ↦ (hcomp i).2.2.2
    rw [h1, h2, h3, h4, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  · rintro ⟨⟨hR, hI, _⟩, hcomp, _, ⟨hRP, hRN, hIP, hIN⟩, hadj⟩
    let _ := hm_nn
    exact ⟨fun i ↦ congr_fun hR i, fun i ↦ congr_fun hI i, hRP, hRN, hIP, hIN,
      fun i ↦ (hcomp i).1, fun i ↦ (hcomp i).2.1,
      fun i ↦ (hcomp i).2.2.1, fun i ↦ (hcomp i).2.2.2, hadj⟩

/-- **Split-$L_1$ Variable-`Q` Exact KKT Fixed-Point Characterization** (`μBar = 0`): under
`IsNonvanishingVoltage` and primal/dual nonnegativity, the zero Newton step solves
`IsSplitL1NewtonStep net 0` iff `splitL1KKTResidual = 0`. -/
theorem isSplitL1NewtonStep_zero_iff {ι : Type*} [Fintype ι] (net : ACNetwork ι)
    {ifRPos ifRNeg ifIPos ifINeg vR vI q lamR lamI muRPos muRNeg muIPos muINeg : ι → ℝ}
    (hV : IsNonvanishingVoltage vR vI)
    (hf_nn : ∀ i, 0 ≤ ifRPos i ∧ 0 ≤ ifRNeg i ∧ 0 ≤ ifIPos i ∧ 0 ≤ ifINeg i)
    (hm_nn : ∀ i, 0 ≤ muRPos i ∧ 0 ≤ muRNeg i ∧ 0 ≤ muIPos i ∧ 0 ≤ muINeg i) :
    IsSplitL1NewtonStep net 0 ifRPos ifRNeg ifIPos ifINeg vR vI q
        lamR lamI muRPos muRNeg muIPos muINeg 0 0 0 0 0 0 0 0 0 0 0 0 0 ↔
      splitL1KKTResidual net ifRPos ifRNeg ifIPos ifINeg vR vI q
        lamR lamI muRPos muRNeg muIPos muINeg = 0 := by
  rw [isSplitL1NewtonStep_zero_perturbed_iff net 0 hV hf_nn hm_nn,
    splitL1KKTResidual_eq_zero_iff net hV]
  simp only [mul_zero]
  constructor
  · rintro ⟨hfeas, _, hpert, hbr, hnet⟩
    exact ⟨hfeas, hm_nn, hpert, hbr, hnet⟩
  · rintro ⟨hfeas, _, hpert, hbr, hnet⟩
    have hcomp := (perturbedComplSlackness_eq_zero_iff_of_nonneg
      (fun i ↦ (hm_nn i).1) (fun i ↦ (hm_nn i).2.1)
      (fun i ↦ (hm_nn i).2.2.1) (fun i ↦ (hm_nn i).2.2.2)
      (fun i ↦ (hf_nn i).1) (fun i ↦ (hf_nn i).2.1)
      (fun i ↦ (hf_nn i).2.2.1) (fun i ↦ (hf_nn i).2.2.2)).1 hpert
    exact ⟨hfeas, hcomp, hpert, hbr, hnet⟩

/-- **First-Order Taylor Complementarity Remainder**: the bilinear complementary slackness product
`(μ + dμ) * (x + dx)` agrees with its Newton linearization `μ * x + (μ * dx + x * dμ)` up to
`o(‖(dμ, dx)‖)` as `(dμ, dx) → 0`. -/
theorem complSlackness_newton_remainder_littleO (μ x : ℝ) :
    (fun d : ℝ × ℝ ↦ (μ + d.1) * (x + d.2) - (μ * x + (μ * d.2 + x * d.1))) =o[𝓝 (0 : ℝ × ℝ)]
      fun d ↦ d := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  refine Metric.eventually_nhds_iff.2 ⟨c, hc, fun d hd ↦ ?_⟩
  have hid : (μ + d.1) * (x + d.2) - (μ * x + (μ * d.2 + x * d.1)) = d.1 * d.2 := by ring
  rw [hid, Real.norm_eq_abs, abs_mul]
  have hd_lt : ‖d‖ ≤ c := by simpa [dist_zero_right] using hd.le
  have h1 : |d.1| ≤ ‖d‖ := by
    simpa [Real.norm_eq_abs] using norm_fst_le d
  have h2 : |d.2| ≤ ‖d‖ := by
    simpa [Real.norm_eq_abs] using norm_snd_le d
  calc
    |d.1| * |d.2| ≤ ‖d‖ * ‖d‖ := mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _)
    _ ≤ c * ‖d‖ := mul_le_mul_of_nonneg_right hd_lt (norm_nonneg _)

end NewtonLinearization

/-! ### 3. Diode Limiting Dual-Variable Step Safeguard (Algorithm 1, Step 22)

`Implementation.tex` (line 6, Algorithm 1 line 22) invokes diode limiting (`[diode]`) to mitigate
large Newton steps among inequality dual variables so that they remain within their feasible space
(`μ ≥ 0`), without stating a closed-form formula in the manuscript. We formalize the abstract
feasible-orthant step-limiting invariant (`IsDualFeasibleStep`) and model the safeguard via
standard interior-point fraction-to-the-boundary damping (`diodeLimitStepSize`). -/

section DiodeLimiting

/-- Abstract dual-variable feasibility step-limiting invariant from `Implementation.tex` (line 6,
Algorithm 1 line 22): starting from strictly positive inequality duals `mu` and Newton step `dmu`,
the updated duals `mu'` remain strictly positive in the dual feasible orthant (`0 < mu'`, hence
`0 ≤ mu'`) and each coordinatewise update is bounded in magnitude by `|dmu|`. -/
@[expose] def IsDualFeasibleStep {ι : Type*}
    (muRPos muRNeg muIPos muINeg dmuRPos dmuRNeg dmuIPos dmuINeg
      muRPos' muRNeg' muIPos' muINeg' : ι → ℝ) : Prop :=
  ∀ i,
    (0 < muRPos' i ∧ 0 < muRNeg' i ∧ 0 < muIPos' i ∧ 0 < muINeg' i) ∧
    (|muRPos' i - muRPos i| ≤ |dmuRPos i| ∧ |muRNeg' i - muRNeg i| ≤ |dmuRNeg i| ∧
     |muIPos' i - muIPos i| ≤ |dmuIPos i| ∧ |muINeg' i - muINeg i| ≤ |dmuINeg i|)

/-- Definitional unfolding of `IsDualFeasibleStep`. -/
theorem isDualFeasibleStep_def {ι : Type*}
    (muRPos muRNeg muIPos muINeg dmuRPos dmuRNeg dmuIPos dmuINeg
      muRPos' muRNeg' muIPos' muINeg' : ι → ℝ) :
    IsDualFeasibleStep muRPos muRNeg muIPos muINeg dmuRPos dmuRNeg dmuIPos dmuINeg
        muRPos' muRNeg' muIPos' muINeg' =
      (∀ i,
        (0 < muRPos' i ∧ 0 < muRNeg' i ∧ 0 < muIPos' i ∧ 0 < muINeg' i) ∧
        (|muRPos' i - muRPos i| ≤ |dmuRPos i| ∧ |muRNeg' i - muRNeg i| ≤ |dmuRNeg i| ∧
         |muIPos' i - muIPos i| ≤ |dmuIPos i| ∧ |muINeg' i - muINeg i| ≤ |dmuINeg i|)) := rfl

/-- Fraction-to-the-boundary dual-limiting step size `τ * stepToBoundary mu dmu` keeping
inequality dual variables `(muRPos, muRNeg, muIPos, muINeg)` inside the positive orthant as a
concrete interior-point model of the `[diode]` step-limiting safeguard. -/
@[expose] noncomputable def diodeLimitStepSize {ι : Type*} [Fintype ι] (τ : ℝ)
    (muRPos muRNeg muIPos muINeg dmuRPos dmuRNeg dmuIPos dmuINeg : ι → ℝ) : ℝ :=
  τ * stepToBoundary (splitBranchVec muRPos muRNeg muIPos muINeg)
    (splitBranchVec dmuRPos dmuRNeg dmuIPos dmuINeg)

/-- Definitional unfolding of `diodeLimitStepSize`. -/
theorem diodeLimitStepSize_def {ι : Type*} [Fintype ι] (τ : ℝ)
    (muRPos muRNeg muIPos muINeg dmuRPos dmuRNeg dmuIPos dmuINeg : ι → ℝ) :
    diodeLimitStepSize τ muRPos muRNeg muIPos muINeg dmuRPos dmuRNeg dmuIPos dmuINeg =
      τ * stepToBoundary (splitBranchVec muRPos muRNeg muIPos muINeg)
        (splitBranchVec dmuRPos dmuRNeg dmuIPos dmuINeg) := rfl

/-- Whenever `0 < τ` and all four inequality dual multiplier vectors are strictly positive,
`diodeLimitStepSize` is strictly positive. -/
theorem diodeLimitStepSize_pos {ι : Type*} [Fintype ι] {τ : ℝ} (hτ : 0 < τ)
    {muRPos muRNeg muIPos muINeg : ι → ℝ}
    (hmu : ∀ i, 0 < muRPos i ∧ 0 < muRNeg i ∧ 0 < muIPos i ∧ 0 < muINeg i)
    (dmuRPos dmuRNeg dmuIPos dmuINeg : ι → ℝ) :
    0 < diodeLimitStepSize τ muRPos muRNeg muIPos muINeg dmuRPos dmuRNeg dmuIPos dmuINeg := by
  rw [diodeLimitStepSize_def]
  refine mul_pos hτ (stepToBoundary_pos fun ⟨b, i⟩ ↦ ?_)
  cases b <;> simp [hmu i]

/-- **Dual-Limiting Strict Positivity Invariant**: if all inequality duals are strictly positive
and `0 ≤ α ≤ diodeLimitStepSize τ ...` with `0 < τ < 1`, then the damped Newton dual update
`mu + α • dmu` remains strictly positive across all four split branches. -/
theorem diodeLimitUpdate_strict_pos {ι : Type*} [Fintype ι] {τ α : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ < 1) (hα0 : 0 ≤ α)
    {muRPos muRNeg muIPos muINeg dmuRPos dmuRNeg dmuIPos dmuINeg : ι → ℝ}
    (hmu : ∀ i, 0 < muRPos i ∧ 0 < muRNeg i ∧ 0 < muIPos i ∧ 0 < muINeg i)
    (hα : α ≤ diodeLimitStepSize τ muRPos muRNeg muIPos muINeg dmuRPos dmuRNeg dmuIPos dmuINeg)
    (i : ι) :
    0 < (muRPos + α • dmuRPos) i ∧ 0 < (muRNeg + α • dmuRNeg) i ∧
    0 < (muIPos + α • dmuIPos) i ∧ 0 < (muINeg + α • dmuINeg) i := by
  have hpos : ∀ j : SplitBranch × ι, 0 < splitBranchVec muRPos muRNeg muIPos muINeg j := by
    rintro ⟨b, k⟩; cases b <;> simp [hmu k]
  have hsb : 0 < stepToBoundary (splitBranchVec muRPos muRNeg muIPos muINeg)
      (splitBranchVec dmuRPos dmuRNeg dmuIPos dmuINeg) := stepToBoundary_pos hpos
  have hα_lt : α < stepToBoundary (splitBranchVec muRPos muRNeg muIPos muINeg)
      (splitBranchVec dmuRPos dmuRNeg dmuIPos dmuINeg) := by
    refine lt_of_le_of_lt hα ?_
    rw [diodeLimitStepSize_def]
    simpa only [one_mul] using mul_lt_mul_of_pos_right hτ1 hsb
  let _ := hτ0
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using add_smul_pos_of_lt_stepToBoundary hpos hα0 hα_lt (.realPos, i)
  · simpa using add_smul_pos_of_lt_stepToBoundary hpos hα0 hα_lt (.realNeg, i)
  · simpa using add_smul_pos_of_lt_stepToBoundary hpos hα0 hα_lt (.imagPos, i)
  · simpa using add_smul_pos_of_lt_stepToBoundary hpos hα0 hα_lt (.imagNeg, i)

/-- **Dual-Limiting Feasibility Invariant** `(14)`: under the hypotheses of
`diodeLimitUpdate_strict_pos`, the damped update remains nonnegative (`0 ≤ mu + α • dmu`) across
all four split branches. -/
theorem diodeLimitUpdate_nonneg {ι : Type*} [Fintype ι] {τ α : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ < 1) (hα0 : 0 ≤ α)
    {muRPos muRNeg muIPos muINeg dmuRPos dmuRNeg dmuIPos dmuINeg : ι → ℝ}
    (hmu : ∀ i, 0 < muRPos i ∧ 0 < muRNeg i ∧ 0 < muIPos i ∧ 0 < muINeg i)
    (hα : α ≤ diodeLimitStepSize τ muRPos muRNeg muIPos muINeg dmuRPos dmuRNeg dmuIPos dmuINeg)
    (i : ι) :
    0 ≤ (muRPos + α • dmuRPos) i ∧ 0 ≤ (muRNeg + α • dmuRNeg) i ∧
    0 ≤ (muIPos + α • dmuIPos) i ∧ 0 ≤ (muINeg + α • dmuINeg) i := by
  have hs := diodeLimitUpdate_strict_pos hτ0 hτ1 hα0 hmu hα i
  exact ⟨hs.1.le, hs.2.1.le, hs.2.2.1.le, hs.2.2.2.le⟩

/-- Any step size `0 ≤ α ≤ min 1 (diodeLimitStepSize τ ...)` with `0 < τ < 1` realizes the
abstract dual-feasibility step-limiting invariant `IsDualFeasibleStep`. -/
theorem diodeLimitUpdate_isDualFeasibleStep {ι : Type*} [Fintype ι] {τ α : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ < 1) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {muRPos muRNeg muIPos muINeg dmuRPos dmuRNeg dmuIPos dmuINeg : ι → ℝ}
    (hmu : ∀ i, 0 < muRPos i ∧ 0 < muRNeg i ∧ 0 < muIPos i ∧ 0 < muINeg i)
    (hα : α ≤ diodeLimitStepSize τ muRPos muRNeg muIPos muINeg dmuRPos dmuRNeg dmuIPos dmuINeg) :
    IsDualFeasibleStep muRPos muRNeg muIPos muINeg dmuRPos dmuRNeg dmuIPos dmuINeg
      (muRPos + α • dmuRPos) (muRNeg + α • dmuRNeg)
      (muIPos + α • dmuIPos) (muINeg + α • dmuINeg) := by
  intro i
  refine ⟨diodeLimitUpdate_strict_pos hτ0 hτ1 hα0 hmu hα i, ?_⟩
  have hbd : ∀ x dx : ℝ, |x + α * dx - x| ≤ |dx| := fun x dx ↦ by
    have heq : x + α * dx - x = α * dx := by ring
    rw [heq, abs_mul, abs_of_nonneg hα0]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hα1 (abs_nonneg dx)
  exact ⟨hbd _ _, hbd _ _, hbd _ _, hbd _ _⟩

end DiodeLimiting

/-! ### 4. Warm-Start Initialization and Thresholded Current Truncation -/

section WarmStartAndThresholding

/-- **Warm-Start Initial Residual Identity**: if `(vR₀, vI₀)` solves a lightly loaded base
network `net₀` (`IsPQTPFSolution net₀ vR₀ vI₀`) with identical admittance matrices
(`net.conductance = net₀.conductance`, `net.susceptance = net₀.susceptance`), then warm-starting
`net` at `(0, 0, vR₀, vI₀)` yields initial KCL mismatch equal to the load-increment nonlinear
current difference. -/
theorem warmStart_initial_kclResidual {ι : Type*} [Fintype ι] (net net₀ : ACNetwork ι)
    {vR₀ vI₀ : ι → ℝ} (hG : net.conductance = net₀.conductance)
    (hB : net.susceptance = net₀.susceptance)
    (hsol₀ : IsPQTPFSolution net₀ vR₀ vI₀) :
    kclResidualReal net vR₀ vI₀ net.reactivePower =
      nonlinearCurrentReal net.activePower vR₀ vI₀ net.reactivePower -
        nonlinearCurrentReal net₀.activePower vR₀ vI₀ net₀.reactivePower ∧
    kclResidualImag net vR₀ vI₀ net.reactivePower =
      nonlinearCurrentImag net.activePower vR₀ vI₀ net.reactivePower -
        nonlinearCurrentImag net₀.activePower vR₀ vI₀ net₀.reactivePower := by
  obtain ⟨_, hR₀, hI₀⟩ := (isPQTPFSolution_iff net₀ vR₀ vI₀).1 hsol₀
  constructor
  · ext i
    have h0 := congr_fun hR₀ i
    rw [Pi.zero_apply, kclResidualReal_apply] at h0
    rw [Pi.sub_apply, kclResidualReal_apply, hG, hB]
    linarith
  · ext i
    have h0 := congr_fun hI₀ i
    rw [Pi.zero_apply, kclResidualImag_apply] at h0
    rw [Pi.sub_apply, kclResidualImag_apply, hG, hB]
    linarith

/-- When the target network `net` itself admits a PQ-bus TPF solution `(vR₀, vI₀)`, warm-starting
at `(0, 0, vR₀, vI₀)` with zero duals yields `leastSquaresPQKKTResidual = 0` immediately. -/
theorem warmStart_kktResidual_eq_zero_of_isPQTPFSolution {ι : Type*} [Fintype ι]
    (net : ACNetwork ι) {vR₀ vI₀ : ι → ℝ} (hsol : IsPQTPFSolution net vR₀ vI₀) :
    leastSquaresPQKKTResidual net 0 0 vR₀ vI₀ 0 0 = 0 := by
  have hV : IsNonvanishingVoltage vR₀ vI₀ := hsol.1
  rw [leastSquaresPQKKTResidual_eq_zero_iff net hV]
  refine ⟨(isPQTPFSolution_iff_isL2PQTPIAFeasible_zero net vR₀ vI₀).1 hsol, rfl, rfl, ?_⟩
  rw [isPQNetworkStationary_iff]
  simp

/-- When the target network `net` itself admits a PQ-bus TPF solution `(vR₀, vI₀)`, warm-starting
split-source $L_1$ TPIA at `(0, 0, 0, 0, vR₀, vI₀)` with `(lamR, lamI) = (0, 0)` and strictly
feasible inequality duals `(1, 1, 1, 1)` yields `splitL1PQKKTResidual = 0` immediately. -/
theorem warmStart_splitL1PQ_kktResidual_eq_zero_of_isPQTPFSolution {ι : Type*} [Fintype ι]
    (net : ACNetwork ι) {vR₀ vI₀ : ι → ℝ} (hsol : IsPQTPFSolution net vR₀ vI₀) :
    splitL1PQKKTResidual net 0 0 0 0 vR₀ vI₀ 0 0 1 1 1 1 = 0 := by
  have hV : IsNonvanishingVoltage vR₀ vI₀ := hsol.1
  rw [splitL1PQKKTResidual_eq_zero_iff net hV]
  refine ⟨(isPQTPFSolution_iff_isSplitL1PQFeasible_zero net vR₀ vI₀).1 hsol,
    fun _ ↦ ⟨zero_le_one, zero_le_one, zero_le_one, zero_le_one⟩, ?_, ?_, ?_⟩
  · simp [perturbedComplSlackness_apply]
  · simp [isRepairedSplitL1BranchStationary_iff]
  · simp [isPQNetworkStationary_iff]

/-- Thresholded infeasibility current truncation operator setting `(ifR (b, φ), ifI (b, φ))` to
`(0, 0)` at every node `b` with `maxPhaseCurrentMag ifR ifI b ≤ εIf`. -/
@[expose] noncomputable def thresholdCurrents {β : Type*} (εIf : ℝ) (ifR ifI : β × ThreePhase → ℝ) :
    (β × ThreePhase → ℝ) × (β × ThreePhase → ℝ) :=
  (fun p ↦ by
    classical
    exact if maxPhaseCurrentMag ifR ifI p.1 ≤ εIf then 0 else ifR p,
   fun p ↦ by
    classical
    exact if maxPhaseCurrentMag ifR ifI p.1 ≤ εIf then 0 else ifI p)

/-- Definitional unfolding of `thresholdCurrents`. -/
theorem thresholdCurrents_def {β : Type*} (εIf : ℝ) (ifR ifI : β × ThreePhase → ℝ) :
    thresholdCurrents εIf ifR ifI =
      (fun p ↦ by
        classical
        exact if maxPhaseCurrentMag ifR ifI p.1 ≤ εIf then 0 else ifR p,
       fun p ↦ by
        classical
        exact if maxPhaseCurrentMag ifR ifI p.1 ≤ εIf then 0 else ifI p) := rfl

/-- Nodes with `maxPhaseCurrentMag ≤ εIf` have zero truncated currents. -/
theorem thresholdCurrents_eq_zero_of_le {β : Type*} (εIf : ℝ) (ifR ifI : β × ThreePhase → ℝ)
    {b : β} (hb : maxPhaseCurrentMag ifR ifI b ≤ εIf) (φ : ThreePhase) :
    (thresholdCurrents εIf ifR ifI).1 (b, φ) = 0 ∧
      (thresholdCurrents εIf ifR ifI).2 (b, φ) = 0 := by
  rw [thresholdCurrents_def]
  simp [hb]

/-- Nodes with `εIf < maxPhaseCurrentMag` retain their exact infeasibility currents. -/
theorem thresholdCurrents_eq_self_of_gt {β : Type*} (εIf : ℝ) (ifR ifI : β × ThreePhase → ℝ)
    {b : β} (hb : εIf < maxPhaseCurrentMag ifR ifI b) (φ : ThreePhase) :
    (thresholdCurrents εIf ifR ifI).1 (b, φ) = ifR (b, φ) ∧
      (thresholdCurrents εIf ifR ifI).2 (b, φ) = ifI (b, φ) := by
  rw [thresholdCurrents_def]
  simp [not_le.2 hb]

/-- For `0 ≤ εIf`, the strict nonzero node count (`thresholdedInfeasibleNodeCount 0`) of
`thresholdCurrents εIf ifR ifI` equals `thresholdedInfeasibleNodeCount εIf ifR ifI`. -/
theorem thresholdedInfeasibleNodeCount_thresholdCurrents_eq {β : Type*} [Fintype β]
    {εIf : ℝ} (hε : 0 ≤ εIf) (ifR ifI : β × ThreePhase → ℝ) :
    thresholdedInfeasibleNodeCount 0 (thresholdCurrents εIf ifR ifI).1
        (thresholdCurrents εIf ifR ifI).2 =
      thresholdedInfeasibleNodeCount εIf ifR ifI := by
  rw [thresholdedInfeasibleNodeCount_def, thresholdedInfeasibleNodeCount_def]
  congr 1
  ext b
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hb : maxPhaseCurrentMag ifR ifI b ≤ εIf
  · have hnot : ¬ εIf < maxPhaseCurrentMag ifR ifI b := not_lt.2 hb
    have h0 : maxPhaseCurrentMag (thresholdCurrents εIf ifR ifI).1
        (thresholdCurrents εIf ifR ifI).2 b = 0 :=
      (maxPhaseCurrentMag_eq_zero_iff _ _ b).2 (thresholdCurrents_eq_zero_of_le εIf ifR ifI hb)
    simp [h0, hnot]
  · have hgt : εIf < maxPhaseCurrentMag ifR ifI b := lt_of_not_ge hb
    have heq : maxPhaseCurrentMag (thresholdCurrents εIf ifR ifI).1
        (thresholdCurrents εIf ifR ifI).2 b = maxPhaseCurrentMag ifR ifI b := by
      simp only [maxPhaseCurrentMag_def,
        fun φ ↦ (thresholdCurrents_eq_self_of_gt εIf ifR ifI hgt φ).1,
        fun φ ↦ (thresholdCurrents_eq_self_of_gt εIf ifR ifI hgt φ).2]
    rw [heq]
    exact ⟨fun _ ↦ hgt, fun _ ↦ lt_of_le_of_lt hε hgt⟩

end WarmStartAndThresholding

end Papers.arxiv_2110_11244
