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
public import Papers.arxiv_2110_11244.FourBusOptimality
public import Papers.arxiv_2110_11244.L1KKT

import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Three-Phase Infeasibility Analysis: 4-Bus Restoration and Joint Satisfiability

Single-node missing-power battery restoration and joint intended-domain non-vacuity certificates
(`HasLICQ`, `IsLocalMinOn`, `∃! p, IsKKTPoint`, `IsPQNetworkStationary`, and `HasMFCQ`) on the
coupled unbalanced 4-bus three-phase distribution network `overloadedFourBusNet`.

## Main declarations

- `Papers.arxiv_2110_11244.restoredFourBusNet`
- `Papers.arxiv_2110_11244.restoredFourBusNet_battery_and_tpia_zero`
- `Papers.arxiv_2110_11244.overloadedFourBusNet_l2_joint_satisfiability`
- `Papers.arxiv_2110_11244.overloadedFourBusNet_l1_hasMFCQ`

## Source correspondence

Anchored to `arXiv:2110.11244` (`arXiv:2110.11244`, `v1`):

- `Results.tex` (lines 83): single-node missing-power battery restoration driving both TPIA
  formulations to zero infeasibility currents and restoring exact PQ-bus TPF dispatchability.

## Formalization Notes

None.
-/

public section

open Filter Set Optimization
open scoped Topology BigOperators Matrix

namespace Papers.arxiv_2110_11244

/-! ### 6. Single-Node Missing-Power Battery Restoration -/

/-- Network obtained by installing a missing-power battery at node `(0, .A)` of
`overloadedFourBusNet` using the canonical $L_1$-TPIA solution. -/
@[expose] noncomputable def restoredFourBusNet : ACNetwork (Fin 4 × ThreePhase) :=
  restoredNetwork overloadedFourBusNet fourBusL1VR fourBusL1VI fourBusL1IfR fourBusL1IfI

/-- Definitional unfolding of `restoredFourBusNet`. -/
theorem restoredFourBusNet_def :
    restoredFourBusNet =
      restoredNetwork overloadedFourBusNet fourBusL1VR fourBusL1VI fourBusL1IfR fourBusL1IfI :=
  rfl

/-- **Single-node battery restoration on `overloadedFourBusNet`**: `restoredFourBusNet` modifies
only active power at bus `(0, .A)` (by subtracting `missingActivePower = 5 / 2`), restores exact
PQ-bus TPF feasibility at `(fourBusL1VR, fourBusL1VI)`, and drives both `leastSquaresPQNLP` and
`splitL1PQNLP` global minimizers to zero infeasibility currents. -/
theorem restoredFourBusNet_battery_and_tpia_zero :
    (∀ b : Fin 4, ∀ φ : ThreePhase, (b, φ) ≠ (0, .A) →
      restoredFourBusNet.activePower (b, φ) = overloadedFourBusNet.activePower (b, φ) ∧
      restoredFourBusNet.reactivePower (b, φ) = overloadedFourBusNet.reactivePower (b, φ)) ∧
    missingActivePower fourBusL1VR fourBusL1VI fourBusL1IfR fourBusL1IfI (0, .A) = 5 / 2 ∧
    restoredFourBusNet.activePower (0, .A) = overloadedFourBusNet.activePower (0, .A) - 5 / 2 ∧
    restoredFourBusNet.reactivePower (0, .A) = overloadedFourBusNet.reactivePower (0, .A) ∧
    IsPQTPFSolution restoredFourBusNet fourBusL1VR fourBusL1VI ∧
    ((0, 0, fourBusL1VR, fourBusL1VI) ∈ (leastSquaresPQNLP restoredFourBusNet).feasibleSet ∧
      IsMinOn (leastSquaresPQNLP restoredFourBusNet).obj
        (leastSquaresPQNLP restoredFourBusNet).feasibleSet (0, 0, fourBusL1VR, fourBusL1VI) ∧
      (leastSquaresPQNLP restoredFourBusNet).obj (0, 0, fourBusL1VR, fourBusL1VI) = 0) ∧
    ((0, 0, 0, 0, fourBusL1VR, fourBusL1VI) ∈ (splitL1PQNLP restoredFourBusNet).feasibleSet ∧
      IsMinOn (splitL1PQNLP restoredFourBusNet).obj
        (splitL1PQNLP restoredFourBusNet).feasibleSet (0, 0, 0, 0, fourBusL1VR, fourBusL1VI) ∧
      (splitL1PQNLP restoredFourBusNet).obj (0, 0, 0, 0, fourBusL1VR, fourBusL1VI) = 0) ∧
    (∀ x, x ∈ (leastSquaresPQNLP restoredFourBusNet).feasibleSet →
      IsMinOn (leastSquaresPQNLP restoredFourBusNet).obj
        (leastSquaresPQNLP restoredFourBusNet).feasibleSet x →
      x.1 = 0 ∧ x.2.1 = 0) ∧
    (∀ x, x ∈ (splitL1PQNLP restoredFourBusNet).feasibleSet →
      IsMinOn (splitL1PQNLP restoredFourBusNet).obj
        (splitL1PQNLP restoredFourBusNet).feasibleSet x →
      x.1 = 0 ∧ x.2.1 = 0 ∧ x.2.2.1 = 0 ∧ x.2.2.2.1 = 0) := by
  have hfeas := fourBusL1_feasible_aux.2
  have hmissA :
      missingActivePower fourBusL1VR fourBusL1VI fourBusL1IfR fourBusL1IfI (0, .A) = 5 / 2 := by
    rw [missingActivePower_apply]
    norm_num [fourBusL1VR_def, fourBusL1VI_def, fourBusL1IfR_def, fourBusL1IfI_def]
  have hmissQ :
      missingReactivePower fourBusL1VR fourBusL1VI fourBusL1IfR fourBusL1IfI (0, .A) = 0 := by
    rw [missingReactivePower_apply]
    norm_num [fourBusL1VR_def, fourBusL1VI_def, fourBusL1IfR_def, fourBusL1IfI_def]
  have hrest_other : ∀ b : Fin 4, ∀ φ : ThreePhase, (b, φ) ≠ (0, .A) →
      restoredFourBusNet.activePower (b, φ) = overloadedFourBusNet.activePower (b, φ) ∧
      restoredFourBusNet.reactivePower (b, φ) = overloadedFourBusNet.reactivePower (b, φ) := by
    intro b φ hne
    rw [restoredFourBusNet_def, restoredNetwork_activePower, restoredNetwork_reactivePower,
      Pi.sub_apply, Pi.sub_apply,
      missingActivePower_eq_zero_of_zero (by simp [fourBusL1IfR_def, hne])
        (by simp [fourBusL1IfI_def]),
      missingReactivePower_eq_zero_of_zero (by simp [fourBusL1IfR_def, hne])
        (by simp [fourBusL1IfI_def]), sub_zero, sub_zero]
    exact ⟨rfl, rfl⟩
  have hrestP0 : restoredFourBusNet.activePower (0, .A) =
      overloadedFourBusNet.activePower (0, .A) - 5 / 2 := by
    rw [restoredFourBusNet_def, restoredNetwork_activePower, Pi.sub_apply, hmissA]
  have hrestQ0 :
      restoredFourBusNet.reactivePower (0, .A) = overloadedFourBusNet.reactivePower (0, .A) := by
    rw [restoredFourBusNet_def, restoredNetwork_reactivePower, Pi.sub_apply, hmissQ, sub_zero]
  have hTPF : IsPQTPFSolution restoredFourBusNet fourBusL1VR fourBusL1VI := by
    rw [restoredFourBusNet_def]; exact isPQTPFSolution_restoredNetwork overloadedFourBusNet hfeas
  have hL2 := leastSquaresPQNLP_restoredNetwork_zero_min overloadedFourBusNet hfeas
  have hL1 := splitL1PQNLP_restoredNetwork_zero_min overloadedFourBusNet hfeas
  rw [← restoredFourBusNet_def] at hL2 hL1
  refine ⟨hrest_other, hmissA, hrestP0, hrestQ0, hTPF, hL2, hL1, ?_, ?_⟩
  · intro x _ hmin
    have hle : (leastSquaresPQNLP restoredFourBusNet).obj x ≤
        (leastSquaresPQNLP restoredFourBusNet).obj (0, 0, fourBusL1VR, fourBusL1VI) := hmin hL2.1
    rw [hL2.2.2, leastSquaresPQNLP_obj] at hle
    exact (leastSquaresObj_eq_zero_iff x.1 x.2.1).1
      (le_antisymm hle (leastSquaresObj_nonneg x.1 x.2.1))
  · intro x hx hmin
    have hle : (splitL1PQNLP restoredFourBusNet).obj x ≤
        (splitL1PQNLP restoredFourBusNet).obj (0, 0, 0, 0, fourBusL1VR, fourBusL1VI) := hmin hL1.1
    rw [hL1.2.2, splitL1PQNLP_obj] at hle
    rw [NonlinearProgram.mem_feasibleSet_iff, NonlinearProgram.isFeasible_iff] at hx
    have hnn := (splitBranchVec_nonneg_iff x.1 x.2.1 x.2.2.1 x.2.2.2.1).1 fun j ↦ by
      simpa only [splitL1PQNLP_ineqCon] using hx.2 j
    exact (splitL1Obj_eq_zero_iff_of_nonneg hnn.1 hnn.2.1 hnn.2.2.1 hnn.2.2.2).1
      (le_antisymm hle (splitL1Obj_nonneg_of_nonneg hnn.1 hnn.2.1 hnn.2.2.1 hnn.2.2.2))

/-! ### 7. Joint Intended-Domain Non-Vacuity Witnesses (`HasLICQ`, `IsKKTPoint`, `HasMFCQ`) -/

private def splitPQToNet (ι : Type*) : SplitL1PQPrimal ι →L[ℝ] (ι → ℝ) × (ι → ℝ) :=
  (ContinuousLinearMap.snd ℝ (ι → ℝ) _).comp ((ContinuousLinearMap.snd ℝ (ι → ℝ) _).comp
    ((ContinuousLinearMap.snd ℝ (ι → ℝ) _).comp (ContinuousLinearMap.snd ℝ (ι → ℝ) _)))

private def splitPQRPos {ι : Type*} (i : ι) : SplitL1PQPrimal ι →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ (ι → ℝ) _)

private def splitPQRNeg {ι : Type*} (i : ι) : SplitL1PQPrimal ι →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp
    ((ContinuousLinearMap.fst ℝ (ι → ℝ) _).comp (ContinuousLinearMap.snd ℝ (ι → ℝ) _))

private def splitPQIPos {ι : Type*} (i : ι) : SplitL1PQPrimal ι →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp ((ContinuousLinearMap.fst ℝ (ι → ℝ) _).comp
    ((ContinuousLinearMap.snd ℝ (ι → ℝ) _).comp (ContinuousLinearMap.snd ℝ (ι → ℝ) _)))

private def splitPQINeg {ι : Type*} (i : ι) : SplitL1PQPrimal ι →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp ((ContinuousLinearMap.fst ℝ (ι → ℝ) _).comp
    ((ContinuousLinearMap.snd ℝ (ι → ℝ) _).comp
      ((ContinuousLinearMap.snd ℝ (ι → ℝ) _).comp (ContinuousLinearMap.snd ℝ (ι → ℝ) _))))

private def splitPQIneqCLM {ι : Type*} (j : SplitBranch × ι) : SplitL1PQPrimal ι →L[ℝ] ℝ :=
  match j.1 with
  | .realPos => splitPQRPos j.2 | .realNeg => splitPQRNeg j.2
  | .imagPos => splitPQIPos j.2 | .imagNeg => splitPQINeg j.2

private lemma splitL1PQNLP_eqCon_inl_calculus {ι : Type*} [Fintype ι] (net : ACNetwork ι)
    (x : SplitL1PQPrimal ι) (hV : IsNonvanishingVoltage x.2.2.2.2.1 x.2.2.2.2.2) (i : ι) :
    ContDiffAt ℝ 1 ((splitL1PQNLP net).eqCon (.inl i)) x ∧
    ∀ d : SplitL1PQPrimal ι,
      fderiv ℝ ((splitL1PQNLP net).eqCon (.inl i)) x d =
        fderiv ℝ (fun z : (ι → ℝ) × (ι → ℝ) ↦ kclResidualReal net z.1 z.2 net.reactivePower i)
          (x.2.2.2.2.1, x.2.2.2.2.2) (d.2.2.2.2.1, d.2.2.2.2.2) - (d.1 i - d.2.1 i) := by
  have heq : (splitL1PQNLP net).eqCon (.inl i) = fun y : SplitL1PQPrimal ι ↦
      kclResidualReal net (splitPQToNet ι y).1 (splitPQToNet ι y).2 net.reactivePower i -
        (splitPQRPos i y - splitPQRNeg i y) := funext fun y ↦ splitL1PQNLP_eqCon_inl net y i
  rw [heq]
  have hkcl_cd := (contDiffAt_kclResidualReal_fixedQ (n := 1) net net.reactivePower hV i).comp x
    (splitPQToNet ι).contDiff.contDiffAt
  have hlin_cd : ContDiffAt ℝ 1 (fun y ↦ splitPQRPos i y - splitPQRNeg i y) x :=
    (splitPQRPos i).contDiff.contDiffAt.sub (splitPQRNeg i).contDiff.contDiffAt
  refine ⟨hkcl_cd.sub hlin_cd, fun d ↦ ?_⟩
  have hfkcl := hasFDerivAt_kclResidualReal_fixedQ net net.reactivePower hV i
  have hderiv := (hfkcl.comp x (splitPQToNet ι).hasFDerivAt).sub
    ((splitPQRPos i).hasFDerivAt.sub (splitPQRNeg i).hasFDerivAt)
  have hfun : (fun y : SplitL1PQPrimal ι ↦
      kclResidualReal net (splitPQToNet ι y).1 (splitPQToNet ι y).2 net.reactivePower i -
        (splitPQRPos i y - splitPQRNeg i y)) =
      ((fun z : (ι → ℝ) × (ι → ℝ) ↦ kclResidualReal net z.1 z.2 net.reactivePower i) ∘
        splitPQToNet ι - (splitPQRPos i - splitPQRNeg i)) := rfl
  rw [hfun, hderiv.fderiv, sub_apply, ContinuousLinearMap.comp_apply,
    ← hfkcl.fderiv]; rfl

private lemma splitL1PQNLP_eqCon_inr_calculus {ι : Type*} [Fintype ι] (net : ACNetwork ι)
    (x : SplitL1PQPrimal ι) (hV : IsNonvanishingVoltage x.2.2.2.2.1 x.2.2.2.2.2) (i : ι) :
    ContDiffAt ℝ 1 ((splitL1PQNLP net).eqCon (.inr i)) x ∧
    ∀ d : SplitL1PQPrimal ι,
      fderiv ℝ ((splitL1PQNLP net).eqCon (.inr i)) x d =
        fderiv ℝ (fun z : (ι → ℝ) × (ι → ℝ) ↦ kclResidualImag net z.1 z.2 net.reactivePower i)
          (x.2.2.2.2.1, x.2.2.2.2.2) (d.2.2.2.2.1, d.2.2.2.2.2) -
          (d.2.2.1 i - d.2.2.2.1 i) := by
  have heq : (splitL1PQNLP net).eqCon (.inr i) = fun y : SplitL1PQPrimal ι ↦
      kclResidualImag net (splitPQToNet ι y).1 (splitPQToNet ι y).2 net.reactivePower i -
        (splitPQIPos i y - splitPQINeg i y) := funext fun y ↦ splitL1PQNLP_eqCon_inr net y i
  rw [heq]
  have hkcl_cd := (contDiffAt_kclResidualImag_fixedQ (n := 1) net net.reactivePower hV i).comp x
    (splitPQToNet ι).contDiff.contDiffAt
  have hlin_cd : ContDiffAt ℝ 1 (fun y ↦ splitPQIPos i y - splitPQINeg i y) x :=
    (splitPQIPos i).contDiff.contDiffAt.sub (splitPQINeg i).contDiff.contDiffAt
  refine ⟨hkcl_cd.sub hlin_cd, fun d ↦ ?_⟩
  have hfkcl := hasFDerivAt_kclResidualImag_fixedQ net net.reactivePower hV i
  have hderiv := (hfkcl.comp x (splitPQToNet ι).hasFDerivAt).sub
    ((splitPQIPos i).hasFDerivAt.sub (splitPQINeg i).hasFDerivAt)
  have hfun : (fun y : SplitL1PQPrimal ι ↦
      kclResidualImag net (splitPQToNet ι y).1 (splitPQToNet ι y).2 net.reactivePower i -
        (splitPQIPos i y - splitPQINeg i y)) =
      ((fun z : (ι → ℝ) × (ι → ℝ) ↦ kclResidualImag net z.1 z.2 net.reactivePower i) ∘
        splitPQToNet ι - (splitPQIPos i - splitPQINeg i)) := rfl
  rw [hfun, hderiv.fderiv, sub_apply, ContinuousLinearMap.comp_apply,
    ← hfkcl.fderiv]; rfl

private lemma splitL1PQNLP_ineqCon_calculus {ι : Type*} [Fintype ι] (net : ACNetwork ι)
    (x : SplitL1PQPrimal ι) (j : SplitBranch × ι) :
    ContDiffAt ℝ 1 ((splitL1PQNLP net).ineqCon j) x ∧ ∀ d : SplitL1PQPrimal ι,
      fderiv ℝ ((splitL1PQNLP net).ineqCon j) x d =
        splitBranchVec d.1 d.2.1 d.2.2.1 d.2.2.2.1 j := by
  have heq : (splitL1PQNLP net).ineqCon j = (splitPQIneqCLM j : SplitL1PQPrimal ι → ℝ) := by
    funext y; rw [splitL1PQNLP_ineqCon]; rcases j with ⟨b, i⟩; cases b <;> rfl
  rw [heq]; refine ⟨(splitPQIneqCLM j).contDiff.contDiffAt, fun d ↦ ?_⟩
  rw [(splitPQIneqCLM j).hasFDerivAt.fderiv]; rcases j with ⟨b, i⟩; cases b <;> rfl

/-- **Joint intended-domain non-vacuity for least-squares TPIA**: on the unbalanced, infeasible
4-bus three-phase grid `overloadedFourBusNet`, `(fourBusL2IfR, fourBusL2IfI, fourBusL2VR,
fourBusL2VI)` simultaneously satisfies `IsL2PQTPIAFeasible`, `HasLICQ`, `IsLocalMinOn`, unique KKT
multiplier existence (`∃! p, IsKKTPoint`), `IsPQNetworkStationary`, and unconditional TPF
infeasibility. -/
theorem overloadedFourBusNet_l2_joint_satisfiability :
    let xStar : TPIAPQPrimal (Fin 4 × ThreePhase) :=
      (fourBusL2IfR, fourBusL2IfI, fourBusL2VR, fourBusL2VI)
    IsL2PQTPIAFeasible overloadedFourBusNet fourBusL2IfR fourBusL2IfI fourBusL2VR fourBusL2VI ∧
    (leastSquaresPQNLP overloadedFourBusNet).HasLICQ xStar ∧
    IsLocalMinOn (leastSquaresPQNLP overloadedFourBusNet).obj
      (leastSquaresPQNLP overloadedFourBusNet).feasibleSet xStar ∧
    (∃! p : ((Fin 4 × ThreePhase) ⊕ (Fin 4 × ThreePhase) → ℝ) × (Empty → ℝ),
      (leastSquaresPQNLP overloadedFourBusNet).IsKKTPoint xStar p.1 p.2) ∧
    IsPQNetworkStationary overloadedFourBusNet
      fourBusL2VR fourBusL2VI fourBusL2IfR fourBusL2IfI ∧
    ¬ ∃ vR' vI', IsPQTPFSolution overloadedFourBusNet vR' vI' := by
  obtain ⟨_, hfeas, _, _, hmin, _, hstat⟩ := fourBusL2_leastSquaresPQNLP_min
  have hlicq := leastSquaresPQNLP_hasLICQ overloadedFourBusNet
    fourBusL2IfR fourBusL2IfI fourBusL2VR fourBusL2VI fourBusL2_feasible_aux.1
  have hloc : IsLocalMinOn (leastSquaresPQNLP overloadedFourBusNet).obj
      (leastSquaresPQNLP overloadedFourBusNet).feasibleSet
      (fourBusL2IfR, fourBusL2IfI, fourBusL2VR, fourBusL2VI) := by
    rw [NonlinearProgram.feasibleSet_def]
    exact isLocalMinOn_of_pos_vR (leastSquaresPQNLP overloadedFourBusNet).obj
      (leastSquaresPQNLP overloadedFourBusNet).IsFeasible (fun x ↦ x.2.2.1) (fun x ↦ x.2.2.2)
      (fun i ↦ (continuous_apply i).comp (continuous_fst.comp (continuous_snd.comp continuous_snd)))
      fourBusL2VR_pos hmin
  exact ⟨hfeas, hlicq, hloc,
    existsUnique_isKKTPoint_leastSquaresPQNLP_of_isLocalMinOn overloadedFourBusNet hfeas hloc,
    hstat, overloadedFourBusNet_not_exists_isPQTPFSolution⟩

/-- **Joint intended-domain non-vacuity and MFCQ for split-source $L_1$-TPIA**: at the global
minimizer `(fourBusL1IfR, 0, fourBusL1IfI, 0, fourBusL1VR, fourBusL1VI)` on `overloadedFourBusNet`,
`splitL1PQNLP overloadedFourBusNet` satisfies `IsSplitL1PQFeasible`, `IsFeasible`, `IsLocalMinOn`,
`HasMFCQ` (witnessed by `(1, 1, 1, 1, 0, 0)`), and KKT multiplier existence (`∃ μ lam, IsKKTPoint`).
-/
theorem overloadedFourBusNet_l1_hasMFCQ :
    let xL1 : SplitL1PQPrimal (Fin 4 × ThreePhase) :=
      (fourBusL1IfR, 0, fourBusL1IfI, 0, fourBusL1VR, fourBusL1VI)
    IsSplitL1PQFeasible overloadedFourBusNet fourBusL1IfR 0 fourBusL1IfI 0
      fourBusL1VR fourBusL1VI ∧
    (splitL1PQNLP overloadedFourBusNet).IsFeasible xL1 ∧
    IsLocalMinOn (splitL1PQNLP overloadedFourBusNet).obj
      (splitL1PQNLP overloadedFourBusNet).feasibleSet xL1 ∧
    (splitL1PQNLP overloadedFourBusNet).HasMFCQ xL1 ∧
    (∃ (μ : (Fin 4 × ThreePhase) ⊕ (Fin 4 × ThreePhase) → ℝ)
      (lam : SplitBranch × (Fin 4 × ThreePhase) → ℝ),
      (splitL1PQNLP overloadedFourBusNet).IsKKTPoint xL1 μ lam) ∧
    ¬ ∃ vR' vI', IsPQTPFSolution overloadedFourBusNet vR' vI' := by
  classical
  let xL1 : SplitL1PQPrimal (Fin 4 × ThreePhase) :=
    (fourBusL1IfR, 0, fourBusL1IfI, 0, fourBusL1VR, fourBusL1VI)
  obtain ⟨hsplit, hmem, _, hmin⟩ := fourBusL1_splitL1PQNLP_min
  have hfeas : (splitL1PQNLP overloadedFourBusNet).IsFeasible xL1 :=
    (NonlinearProgram.mem_feasibleSet_iff _).1 hmem
  have hV := fourBusL1_feasible_aux.1
  have hloc : IsLocalMinOn (splitL1PQNLP overloadedFourBusNet).obj
      (splitL1PQNLP overloadedFourBusNet).feasibleSet xL1 := by
    rw [NonlinearProgram.feasibleSet_def]
    exact isLocalMinOn_of_pos_vR (splitL1PQNLP overloadedFourBusNet).obj
      (splitL1PQNLP overloadedFourBusNet).IsFeasible (fun x ↦ x.2.2.2.2.1) (fun x ↦ x.2.2.2.2.2)
      (fun i ↦ (continuous_apply i).comp (continuous_fst.comp (continuous_snd.comp
        (continuous_snd.comp (continuous_snd.comp continuous_snd)))))
      fourBusL1VR_pos hmin
  have hmfcq : (splitL1PQNLP overloadedFourBusNet).HasMFCQ xL1 := by
    rw [NonlinearProgram.hasMFCQ_iff]
    refine ⟨Fintype.linearIndependent_iff.2 fun μ hμ c ↦ ?_, (1, 1, 1, 1, 0, 0), fun c ↦ ?_, ?_⟩
    · have hp0 : ((0 : Fin 4 × ThreePhase → ℝ), (0 : Fin 4 × ThreePhase → ℝ)) = 0 := rfl
      have h0 (v : SplitL1PQPrimal (Fin 4 × ThreePhase)) :
          (∑ i, μ (.inl i) *
            fderiv ℝ ((splitL1PQNLP overloadedFourBusNet).eqCon (.inl i)) xL1 v) +
          (∑ i, μ (.inr i) *
            fderiv ℝ ((splitL1PQNLP overloadedFourBusNet).eqCon (.inr i)) xL1 v) = 0 := by
        simpa [Fintype.sum_sum_type] using
          congr_arg (fun L : StrongDual ℝ (SplitL1PQPrimal (Fin 4 × ThreePhase)) ↦ L v) hμ
      cases c with
      | inl k =>
        have hs := h0 (Pi.single k 1, 0, 0, 0, 0, 0)
        simp_rw [(splitL1PQNLP_eqCon_inl_calculus overloadedFourBusNet xL1 hV _).2,
          (splitL1PQNLP_eqCon_inr_calculus overloadedFourBusNet xL1 hV _).2, hp0, map_zero] at hs
        simp only [Pi.zero_apply, sub_zero, zero_sub, mul_neg, mul_zero,
          Finset.sum_const_zero, add_zero, Finset.sum_neg_distrib] at hs
        have hd : (fun i ↦ μ (.inl i)) ⬝ᵥ Pi.single k (1 : ℝ) = 0 := by
          change -(∑ i, μ (.inl i) * Pi.single (M := fun _ ↦ ℝ) k 1 i) = 0 at hs
          change ∑ i, μ (.inl i) * Pi.single (M := fun _ ↦ ℝ) k 1 i = 0; linarith
        rwa [dotProduct_single_one] at hd
      | inr k =>
        have hs := h0 (0, 0, Pi.single k 1, 0, 0, 0)
        simp_rw [(splitL1PQNLP_eqCon_inl_calculus overloadedFourBusNet xL1 hV _).2,
          (splitL1PQNLP_eqCon_inr_calculus overloadedFourBusNet xL1 hV _).2, hp0, map_zero] at hs
        simp only [Pi.zero_apply, sub_zero, zero_sub, mul_neg, mul_zero,
          Finset.sum_const_zero, zero_add, Finset.sum_neg_distrib] at hs
        have hd : (fun i ↦ μ (.inr i)) ⬝ᵥ Pi.single k (1 : ℝ) = 0 := by
          change -(∑ i, μ (.inr i) * Pi.single (M := fun _ ↦ ℝ) k 1 i) = 0 at hs
          change ∑ i, μ (.inr i) * Pi.single (M := fun _ ↦ ℝ) k 1 i = 0; linarith
        rwa [dotProduct_single_one] at hd
    · have hp0 : ((0 : Fin 4 × ThreePhase → ℝ), (0 : Fin 4 × ThreePhase → ℝ)) = 0 := rfl
      cases c with
      | inl i =>
        rw [(splitL1PQNLP_eqCon_inl_calculus overloadedFourBusNet xL1 hV i).2, hp0, map_zero]; simp
      | inr i =>
        rw [(splitL1PQNLP_eqCon_inr_calculus overloadedFourBusNet xL1 hV i).2, hp0, map_zero]; simp
    · intro j _; rw [(splitL1PQNLP_ineqCon_calculus overloadedFourBusNet xL1 j).2]
      rcases j with ⟨b, i⟩; cases b <;> simp
  have hobj_diff : DifferentiableAt ℝ (splitL1PQNLP overloadedFourBusNet).obj xL1 := by
    have heq : (splitL1PQNLP overloadedFourBusNet).obj =
        fun y : SplitL1PQPrimal (Fin 4 × ThreePhase) ↦
          ∑ i, (splitPQRPos i y + splitPQRNeg i y + splitPQIPos i y + splitPQINeg i y) := by
      funext y; rw [splitL1PQNLP_obj, splitL1Obj_def]; rfl
    rw [heq]
    exact DifferentiableAt.fun_sum fun i _ ↦
      (((splitPQRPos i).differentiableAt.add (splitPQRNeg i).differentiableAt).add
        (splitPQIPos i).differentiableAt).add (splitPQINeg i).differentiableAt
  have hkkt :=
    (splitL1PQNLP overloadedFourBusNet).exists_isKKTPoint_of_isLocalMinOn_contDiffAt_hasMFCQ
      hfeas hloc hobj_diff (fun c ↦ by cases c with
        | inl i => exact (splitL1PQNLP_eqCon_inl_calculus overloadedFourBusNet xL1 hV i).1
        | inr i => exact (splitL1PQNLP_eqCon_inr_calculus overloadedFourBusNet xL1 hV i).1)
      (fun j ↦ (splitL1PQNLP_ineqCon_calculus overloadedFourBusNet xL1 j).1) hmfcq
  exact ⟨hsplit, hfeas, hloc, hmfcq, hkkt, overloadedFourBusNet_not_exists_isPQTPFSolution⟩

end Papers.arxiv_2110_11244
