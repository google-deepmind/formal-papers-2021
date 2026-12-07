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

public import Papers.arxiv_2110_11244.L1Defs
public import Papers.arxiv_2110_11244.LeastSquaresStationarity

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Papers.arxiv_2110_11244.ZeroSlackEquivalence

/-!
# Three-Phase Infeasibility Analysis: Split-Source $L_1$ Calculus and Lagrangian Stationarity

Branch stationarity, $C^n$ smoothness, directional Fréchet derivatives, and repaired vs. literal
Lagrangian stationarity for the split-source $L_1$-norm Three-Phase Infeasibility Analysis (TPIA)
programs (`splitL1NLP`, `splitL1PQNLP`).

## Main declarations

- `Papers.arxiv_2110_11244.IsRepairedSplitL1BranchStationary`
- `Papers.arxiv_2110_11244.contDiffAt_splitL1NLP_obj`,
  `Papers.arxiv_2110_11244.contDiffAt_splitL1NLP_eqCon`,
  `Papers.arxiv_2110_11244.contDiffAt_splitL1NLP_ineqCon`
- `Papers.arxiv_2110_11244.contDiffAt_splitL1PQNLP_obj`,
  `Papers.arxiv_2110_11244.contDiffAt_splitL1PQNLP_eqCon`,
  `Papers.arxiv_2110_11244.contDiffAt_splitL1PQNLP_ineqCon`
- `Papers.arxiv_2110_11244.fderiv_repairedSplitL1Lagrangian_eq_zero_iff`,
  `Papers.arxiv_2110_11244.fderiv_repairedSplitL1Lagrangian_pq_eq_zero_iff`
- `Papers.arxiv_2110_11244.fderiv_literalSplitL1Lagrangian_eq_zero_iff`,
  `Papers.arxiv_2110_11244.not_fderiv_literalSplitL1Lagrangian_eq_zero_and_dual_nonneg`,
  `Papers.arxiv_2110_11244.exists_repaired_vs_literal_lagrangian_threePhase`

## Source correspondence

Anchored to `arXiv:2110.11244` (`arXiv:2110.11244`, `v1`):

- `Methodology.tex` (lines 116–145): smooth calculus and first-order stationarity of the
  split-source $L_1$ Lagrangian.

## Formalization Notes

In `Methodology.tex` (Subsection III-D, lines 118–145), the split-source Lagrangian adds
`+\mu^T i_f` for the lower-bound constraints `i_f >= 0`, giving stationarity equations
(`1 \mp \lambda + \mu_{\pm} = 0`) which are unsatisfiable together with dual nonnegativity
(`\mu >= 0`) on any nonempty index set
(`not_fderiv_literalSplitL1Lagrangian_eq_zero_and_dual_nonneg`). Subtracting `-\mu^T i_f` gives
`repairedSplitL1Lagrangian`, which agrees with `NonlinearProgram.lagrangian`.
-/

public section

open Filter Set Optimization
open scoped Topology BigOperators Matrix

namespace Papers.arxiv_2110_11244

/-! ### 1. Branch Stationarity and Fréchet Calculus of `splitL1NLP` / `splitL1PQNLP` -/

section BranchStationarity

/-- First-order branch-current stationarity equations for `repairedSplitL1Lagrangian`:
`1 - lamR i - muRPos i = 0`, `1 + lamR i - muRNeg i = 0`,
`1 - lamI i - muIPos i = 0`, `1 + lamI i - muINeg i = 0`. -/
@[expose] def IsRepairedSplitL1BranchStationary {ι : Type*}
    (lamR lamI muRPos muRNeg muIPos muINeg : ι → ℝ) : Prop :=
  (∀ i, 1 - lamR i - muRPos i = 0) ∧
  (∀ i, 1 + lamR i - muRNeg i = 0) ∧
  (∀ i, 1 - lamI i - muIPos i = 0) ∧
  (∀ i, 1 + lamI i - muINeg i = 0)

/-- Definitional unfolding of `IsRepairedSplitL1BranchStationary`. -/
theorem isRepairedSplitL1BranchStationary_def {ι : Type*}
    (lamR lamI muRPos muRNeg muIPos muINeg : ι → ℝ) :
    IsRepairedSplitL1BranchStationary lamR lamI muRPos muRNeg muIPos muINeg =
      ((∀ i, 1 - lamR i - muRPos i = 0) ∧
       (∀ i, 1 + lamR i - muRNeg i = 0) ∧
       (∀ i, 1 - lamI i - muIPos i = 0) ∧
       (∀ i, 1 + lamI i - muINeg i = 0)) := rfl

@[grind =] theorem isRepairedSplitL1BranchStationary_iff {ι : Type*}
    (lamR lamI muRPos muRNeg muIPos muINeg : ι → ℝ) :
    IsRepairedSplitL1BranchStationary lamR lamI muRPos muRNeg muIPos muINeg ↔
      (∀ i, 1 - lamR i - muRPos i = 0) ∧
      (∀ i, 1 + lamR i - muRNeg i = 0) ∧
      (∀ i, 1 - lamI i - muIPos i = 0) ∧
      (∀ i, 1 + lamI i - muINeg i = 0) := Iff.rfl

end BranchStationarity

section SplitL1Calculus
variable {ι : Type*}

private def slRPos (i : ι) : SplitL1Primal ι →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ (ι → ℝ) _)

private def slRNeg (i : ι) : SplitL1Primal ι →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp
    ((ContinuousLinearMap.fst ℝ (ι → ℝ) _).comp (ContinuousLinearMap.snd ℝ (ι → ℝ) _))

private def slIPos (i : ι) : SplitL1Primal ι →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp ((ContinuousLinearMap.fst ℝ (ι → ℝ) _).comp
    ((ContinuousLinearMap.snd ℝ (ι → ℝ) _).comp (ContinuousLinearMap.snd ℝ (ι → ℝ) _)))

private def slINeg (i : ι) : SplitL1Primal ι →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp ((ContinuousLinearMap.fst ℝ (ι → ℝ) _).comp
    ((ContinuousLinearMap.snd ℝ (ι → ℝ) _).comp
      ((ContinuousLinearMap.snd ℝ (ι → ℝ) _).comp (ContinuousLinearMap.snd ℝ (ι → ℝ) _))))

private def slToNet : SplitL1Primal ι →L[ℝ] (ι → ℝ) × (ι → ℝ) × (ι → ℝ) :=
  (ContinuousLinearMap.snd ℝ (ι → ℝ) _).comp ((ContinuousLinearMap.snd ℝ (ι → ℝ) _).comp
    ((ContinuousLinearMap.snd ℝ (ι → ℝ) _).comp (ContinuousLinearMap.snd ℝ (ι → ℝ) _)))

private def slIneqCLM (j : SplitBranch × ι) : SplitL1Primal ι →L[ℝ] ℝ :=
  match j.1 with
  | .realPos => slRPos j.2
  | .realNeg => slRNeg j.2
  | .imagPos => slIPos j.2
  | .imagNeg => slINeg j.2

private def slPQRPos (i : ι) : SplitL1PQPrimal ι →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ (ι → ℝ) _)

private def slPQRNeg (i : ι) : SplitL1PQPrimal ι →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp
    ((ContinuousLinearMap.fst ℝ (ι → ℝ) _).comp (ContinuousLinearMap.snd ℝ (ι → ℝ) _))

private def slPQIPos (i : ι) : SplitL1PQPrimal ι →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp ((ContinuousLinearMap.fst ℝ (ι → ℝ) _).comp
    ((ContinuousLinearMap.snd ℝ (ι → ℝ) _).comp (ContinuousLinearMap.snd ℝ (ι → ℝ) _)))

private def slPQINeg (i : ι) : SplitL1PQPrimal ι →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp ((ContinuousLinearMap.fst ℝ (ι → ℝ) _).comp
    ((ContinuousLinearMap.snd ℝ (ι → ℝ) _).comp
      ((ContinuousLinearMap.snd ℝ (ι → ℝ) _).comp (ContinuousLinearMap.snd ℝ (ι → ℝ) _))))

private def slPQToNet : SplitL1PQPrimal ι →L[ℝ] (ι → ℝ) × (ι → ℝ) :=
  (ContinuousLinearMap.snd ℝ (ι → ℝ) _).comp ((ContinuousLinearMap.snd ℝ (ι → ℝ) _).comp
    ((ContinuousLinearMap.snd ℝ (ι → ℝ) _).comp (ContinuousLinearMap.snd ℝ (ι → ℝ) _)))

private def slPQIneqCLM (j : SplitBranch × ι) : SplitL1PQPrimal ι →L[ℝ] ℝ :=
  match j.1 with
  | .realPos => slPQRPos j.2
  | .realNeg => slPQRNeg j.2
  | .imagPos => slPQIPos j.2
  | .imagNeg => slPQINeg j.2

@[simp] private lemma slIneqCLM_apply (j : SplitBranch × ι) (x : SplitL1Primal ι) :
    slIneqCLM j x = splitBranchVec x.1 x.2.1 x.2.2.1 x.2.2.2.1 j := by
  rcases j with ⟨b, i⟩; cases b <;> rfl

@[simp] private lemma slPQIneqCLM_apply (j : SplitBranch × ι) (x : SplitL1PQPrimal ι) :
    slPQIneqCLM j x = splitBranchVec x.1 x.2.1 x.2.2.1 x.2.2.2.1 j := by
  rcases j with ⟨b, i⟩; cases b <;> rfl

variable [Fintype ι]

private def slObjCLM : SplitL1Primal ι →L[ℝ] ℝ :=
  ∑ i : ι, (slRPos i + slRNeg i + slIPos i + slINeg i)

private def slPQObjCLM : SplitL1PQPrimal ι →L[ℝ] ℝ :=
  ∑ i : ι, (slPQRPos i + slPQRNeg i + slPQIPos i + slPQINeg i)

@[simp] private lemma slObjCLM_apply (x : SplitL1Primal ι) :
    slObjCLM x = splitL1Obj x.1 x.2.1 x.2.2.1 x.2.2.2.1 := by
  simp [slObjCLM, splitL1Obj_def, slRPos, slRNeg, slIPos, slINeg]

@[simp] private lemma slPQObjCLM_apply (x : SplitL1PQPrimal ι) :
    slPQObjCLM x = splitL1Obj x.1 x.2.1 x.2.2.1 x.2.2.2.1 := by
  simp [slPQObjCLM, splitL1Obj_def, slPQRPos, slPQRNeg, slPQIPos, slPQINeg]

/-- `C^n` regularity of `(splitL1NLP net).obj`. -/
theorem contDiffAt_splitL1NLP_obj {n : WithTop ℕ∞} (net : ACNetwork ι) (x : SplitL1Primal ι) :
    ContDiffAt ℝ n (splitL1NLP net).obj x := by
  rw [show (splitL1NLP net).obj = (slObjCLM : SplitL1Primal ι →L[ℝ] ℝ) from
    funext fun y ↦ by rw [splitL1NLP_obj, slObjCLM_apply]]
  exact (slObjCLM : SplitL1Primal ι →L[ℝ] ℝ).contDiff.contDiffAt

/-- `C^n` regularity of `(splitL1NLP net).eqCon c` under `IsNonvanishingVoltage`. -/
theorem contDiffAt_splitL1NLP_eqCon {n : WithTop ℕ∞} (net : ACNetwork ι)
    {ifRPos ifRNeg ifIPos ifINeg vR vI q : ι → ℝ} (hV : IsNonvanishingVoltage vR vI)
    (c : ι ⊕ ι) :
    ContDiffAt ℝ n ((splitL1NLP net).eqCon c) (ifRPos, ifRNeg, ifIPos, ifINeg, vR, vI, q) := by
  cases c with
  | inl i =>
    rw [show (splitL1NLP net).eqCon (.inl i) = fun y : SplitL1Primal ι ↦
        kclResidualReal net (slToNet y).1 (slToNet y).2.1 (slToNet y).2.2 i -
          (slRPos i y - slRNeg i y) from funext fun y ↦ splitL1NLP_eqCon_inl net y i]
    exact ((contDiffAt_kclResidualReal net hV i).comp (ifRPos, ifRNeg, ifIPos, ifINeg, vR, vI, q)
      (slToNet : SplitL1Primal ι →L[ℝ] _).contDiff.contDiffAt).sub
      ((slRPos i).contDiff.contDiffAt.sub (slRNeg i).contDiff.contDiffAt)
  | inr i =>
    rw [show (splitL1NLP net).eqCon (.inr i) = fun y : SplitL1Primal ι ↦
        kclResidualImag net (slToNet y).1 (slToNet y).2.1 (slToNet y).2.2 i -
          (slIPos i y - slINeg i y) from funext fun y ↦ splitL1NLP_eqCon_inr net y i]
    exact ((contDiffAt_kclResidualImag net hV i).comp (ifRPos, ifRNeg, ifIPos, ifINeg, vR, vI, q)
      (slToNet : SplitL1Primal ι →L[ℝ] _).contDiff.contDiffAt).sub
      ((slIPos i).contDiff.contDiffAt.sub (slINeg i).contDiff.contDiffAt)

/-- `C^n` regularity of `(splitL1NLP net).ineqCon j`. -/
theorem contDiffAt_splitL1NLP_ineqCon {n : WithTop ℕ∞} (net : ACNetwork ι)
    (j : SplitBranch × ι) (x : SplitL1Primal ι) :
    ContDiffAt ℝ n ((splitL1NLP net).ineqCon j) x := by
  rw [show (splitL1NLP net).ineqCon j = slIneqCLM j from
    funext fun y ↦ by rw [splitL1NLP_ineqCon, slIneqCLM_apply]]
  exact (slIneqCLM j).contDiff.contDiffAt

/-- `C^n` regularity of `(splitL1PQNLP net).obj`. -/
theorem contDiffAt_splitL1PQNLP_obj {n : WithTop ℕ∞} (net : ACNetwork ι)
    (x : SplitL1PQPrimal ι) :
    ContDiffAt ℝ n (splitL1PQNLP net).obj x := by
  rw [show (splitL1PQNLP net).obj = (slPQObjCLM : SplitL1PQPrimal ι →L[ℝ] ℝ) from
    funext fun y ↦ by rw [splitL1PQNLP_obj, slPQObjCLM_apply]]
  exact (slPQObjCLM : SplitL1PQPrimal ι →L[ℝ] ℝ).contDiff.contDiffAt

/-- `C^n` regularity of `(splitL1PQNLP net).eqCon c` under `IsNonvanishingVoltage`. -/
theorem contDiffAt_splitL1PQNLP_eqCon {n : WithTop ℕ∞} (net : ACNetwork ι)
    {ifRPos ifRNeg ifIPos ifINeg vR vI : ι → ℝ} (hV : IsNonvanishingVoltage vR vI)
    (c : ι ⊕ ι) :
    ContDiffAt ℝ n ((splitL1PQNLP net).eqCon c) (ifRPos, ifRNeg, ifIPos, ifINeg, vR, vI) := by
  cases c with
  | inl i =>
    rw [show (splitL1PQNLP net).eqCon (.inl i) = fun y : SplitL1PQPrimal ι ↦
        kclResidualReal net (slPQToNet y).1 (slPQToNet y).2 net.reactivePower i -
          (slPQRPos i y - slPQRNeg i y) from funext fun y ↦ splitL1PQNLP_eqCon_inl net y i]
    exact ((contDiffAt_kclResidualReal_fixedQ net net.reactivePower hV i).comp
      (ifRPos, ifRNeg, ifIPos, ifINeg, vR, vI)
      (slPQToNet : SplitL1PQPrimal ι →L[ℝ] _).contDiff.contDiffAt).sub
      ((slPQRPos i).contDiff.contDiffAt.sub (slPQRNeg i).contDiff.contDiffAt)
  | inr i =>
    rw [show (splitL1PQNLP net).eqCon (.inr i) = fun y : SplitL1PQPrimal ι ↦
        kclResidualImag net (slPQToNet y).1 (slPQToNet y).2 net.reactivePower i -
          (slPQIPos i y - slPQINeg i y) from funext fun y ↦ splitL1PQNLP_eqCon_inr net y i]
    exact ((contDiffAt_kclResidualImag_fixedQ net net.reactivePower hV i).comp
      (ifRPos, ifRNeg, ifIPos, ifINeg, vR, vI)
      (slPQToNet : SplitL1PQPrimal ι →L[ℝ] _).contDiff.contDiffAt).sub
      ((slPQIPos i).contDiff.contDiffAt.sub (slPQINeg i).contDiff.contDiffAt)

/-- `C^n` regularity of `(splitL1PQNLP net).ineqCon j`. -/
theorem contDiffAt_splitL1PQNLP_ineqCon {n : WithTop ℕ∞} (net : ACNetwork ι)
    (j : SplitBranch × ι) (x : SplitL1PQPrimal ι) :
    ContDiffAt ℝ n ((splitL1PQNLP net).ineqCon j) x := by
  rw [show (splitL1PQNLP net).ineqCon j = slPQIneqCLM j from
    funext fun y ↦ by rw [splitL1PQNLP_ineqCon, slPQIneqCLM_apply]]
  exact (slPQIneqCLM j).contDiff.contDiffAt

private lemma fderiv_slKCLSub_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : F → ℝ} {g' : StrongDual ℝ F}
    (π : E →L[ℝ] F) (ℓ₁ ℓ₂ : StrongDual ℝ E) (x : E) (hg : HasFDerivAt g g' (π x)) (d : E) :
    fderiv ℝ (fun y ↦ g (π y) - (ℓ₁ y - ℓ₂ y)) x d =
      fderiv ℝ g (π x) (π d) - (ℓ₁ d - ℓ₂ d) := by
  have h1 : HasFDerivAt (fun y ↦ g (π y)) ((fderiv ℝ g (π x)).comp π) x :=
    (hg.comp x π.hasFDerivAt).congr_fderiv (by rw [hg.fderiv])
  rw [(h1.fun_sub (ℓ₁.hasFDerivAt.fun_sub ℓ₂.hasFDerivAt)).fderiv]
  rfl

private lemma fderiv_splitL1NLP_obj_apply (net : ACNetwork ι) (x d : SplitL1Primal ι) :
    fderiv ℝ (splitL1NLP net).obj x d = splitL1Obj d.1 d.2.1 d.2.2.1 d.2.2.2.1 := by
  rw [show (splitL1NLP net).obj = (slObjCLM : SplitL1Primal ι →L[ℝ] ℝ) from
      funext fun y ↦ by rw [splitL1NLP_obj, slObjCLM_apply],
    (slObjCLM : SplitL1Primal ι →L[ℝ] ℝ).hasFDerivAt.fderiv, slObjCLM_apply]

/-- Directional Fréchet derivative of `(splitL1NLP net).eqCon (.inl i)`. -/
theorem fderiv_splitL1NLP_eqCon_inl_apply (net : ACNetwork ι)
    {ifRPos ifRNeg ifIPos ifINeg vR vI q : ι → ℝ} (hV : IsNonvanishingVoltage vR vI)
    (i : ι) (d : SplitL1Primal ι) :
    fderiv ℝ ((splitL1NLP net).eqCon (.inl i)) (ifRPos, ifRNeg, ifIPos, ifINeg, vR, vI, q) d =
      fderiv ℝ (fun z : (ι → ℝ) × (ι → ℝ) × (ι → ℝ) ↦ kclResidualReal net z.1 z.2.1 z.2.2 i)
        (vR, vI, q) (d.2.2.2.2.1, d.2.2.2.2.2.1, d.2.2.2.2.2.2) - (d.1 i - d.2.1 i) := by
  rw [show (splitL1NLP net).eqCon (.inl i) = fun y : SplitL1Primal ι ↦
      kclResidualReal net (slToNet y).1 (slToNet y).2.1 (slToNet y).2.2 i -
        (slRPos i y - slRNeg i y) from funext fun y ↦ splitL1NLP_eqCon_inl net y i]
  exact fderiv_slKCLSub_apply slToNet (slRPos i) (slRNeg i)
    (ifRPos, ifRNeg, ifIPos, ifINeg, vR, vI, q) (hasFDerivAt_kclResidualReal net hV i) d

/-- Directional Fréchet derivative of `(splitL1NLP net).eqCon (.inr i)`. -/
theorem fderiv_splitL1NLP_eqCon_inr_apply (net : ACNetwork ι)
    {ifRPos ifRNeg ifIPos ifINeg vR vI q : ι → ℝ} (hV : IsNonvanishingVoltage vR vI)
    (i : ι) (d : SplitL1Primal ι) :
    fderiv ℝ ((splitL1NLP net).eqCon (.inr i)) (ifRPos, ifRNeg, ifIPos, ifINeg, vR, vI, q) d =
      fderiv ℝ (fun z : (ι → ℝ) × (ι → ℝ) × (ι → ℝ) ↦ kclResidualImag net z.1 z.2.1 z.2.2 i)
        (vR, vI, q) (d.2.2.2.2.1, d.2.2.2.2.2.1, d.2.2.2.2.2.2) - (d.2.2.1 i - d.2.2.2.1 i) := by
  rw [show (splitL1NLP net).eqCon (.inr i) = fun y : SplitL1Primal ι ↦
      kclResidualImag net (slToNet y).1 (slToNet y).2.1 (slToNet y).2.2 i -
        (slIPos i y - slINeg i y) from funext fun y ↦ splitL1NLP_eqCon_inr net y i]
  exact fderiv_slKCLSub_apply slToNet (slIPos i) (slINeg i)
    (ifRPos, ifRNeg, ifIPos, ifINeg, vR, vI, q) (hasFDerivAt_kclResidualImag net hV i) d

/-- Directional Fréchet derivative of `(splitL1NLP net).ineqCon j`. -/
theorem fderiv_splitL1NLP_ineqCon_apply (net : ACNetwork ι)
    (j : SplitBranch × ι) (x d : SplitL1Primal ι) :
    fderiv ℝ ((splitL1NLP net).ineqCon j) x d = splitBranchVec d.1 d.2.1 d.2.2.1 d.2.2.2.1 j := by
  rw [show (splitL1NLP net).ineqCon j = slIneqCLM j from
      funext fun y ↦ by rw [splitL1NLP_ineqCon, slIneqCLM_apply],
    (slIneqCLM j).hasFDerivAt.fderiv, slIneqCLM_apply]

private lemma fderiv_splitL1PQNLP_obj_apply (net : ACNetwork ι) (x d : SplitL1PQPrimal ι) :
    fderiv ℝ (splitL1PQNLP net).obj x d = splitL1Obj d.1 d.2.1 d.2.2.1 d.2.2.2.1 := by
  rw [show (splitL1PQNLP net).obj = (slPQObjCLM : SplitL1PQPrimal ι →L[ℝ] ℝ) from
      funext fun y ↦ by rw [splitL1PQNLP_obj, slPQObjCLM_apply],
    (slPQObjCLM : SplitL1PQPrimal ι →L[ℝ] ℝ).hasFDerivAt.fderiv, slPQObjCLM_apply]

/-- Directional Fréchet derivative of `(splitL1PQNLP net).eqCon (.inl i)`. -/
theorem fderiv_splitL1PQNLP_eqCon_inl_apply (net : ACNetwork ι)
    {ifRPos ifRNeg ifIPos ifINeg vR vI : ι → ℝ} (hV : IsNonvanishingVoltage vR vI)
    (i : ι) (d : SplitL1PQPrimal ι) :
    fderiv ℝ ((splitL1PQNLP net).eqCon (.inl i)) (ifRPos, ifRNeg, ifIPos, ifINeg, vR, vI) d =
      fderiv ℝ (fun z : (ι → ℝ) × (ι → ℝ) ↦ kclResidualReal net z.1 z.2 net.reactivePower i)
        (vR, vI) (d.2.2.2.2.1, d.2.2.2.2.2) - (d.1 i - d.2.1 i) := by
  rw [show (splitL1PQNLP net).eqCon (.inl i) = fun y : SplitL1PQPrimal ι ↦
      kclResidualReal net (slPQToNet y).1 (slPQToNet y).2 net.reactivePower i -
        (slPQRPos i y - slPQRNeg i y) from funext fun y ↦ splitL1PQNLP_eqCon_inl net y i]
  exact fderiv_slKCLSub_apply slPQToNet (slPQRPos i) (slPQRNeg i)
    (ifRPos, ifRNeg, ifIPos, ifINeg, vR, vI)
    (hasFDerivAt_kclResidualReal_fixedQ net net.reactivePower hV i) d

/-- Directional Fréchet derivative of `(splitL1PQNLP net).eqCon (.inr i)`. -/
theorem fderiv_splitL1PQNLP_eqCon_inr_apply (net : ACNetwork ι)
    {ifRPos ifRNeg ifIPos ifINeg vR vI : ι → ℝ} (hV : IsNonvanishingVoltage vR vI)
    (i : ι) (d : SplitL1PQPrimal ι) :
    fderiv ℝ ((splitL1PQNLP net).eqCon (.inr i)) (ifRPos, ifRNeg, ifIPos, ifINeg, vR, vI) d =
      fderiv ℝ (fun z : (ι → ℝ) × (ι → ℝ) ↦ kclResidualImag net z.1 z.2 net.reactivePower i)
        (vR, vI) (d.2.2.2.2.1, d.2.2.2.2.2) - (d.2.2.1 i - d.2.2.2.1 i) := by
  rw [show (splitL1PQNLP net).eqCon (.inr i) = fun y : SplitL1PQPrimal ι ↦
      kclResidualImag net (slPQToNet y).1 (slPQToNet y).2 net.reactivePower i -
        (slPQIPos i y - slPQINeg i y) from funext fun y ↦ splitL1PQNLP_eqCon_inr net y i]
  exact fderiv_slKCLSub_apply slPQToNet (slPQIPos i) (slPQINeg i)
    (ifRPos, ifRNeg, ifIPos, ifINeg, vR, vI)
    (hasFDerivAt_kclResidualImag_fixedQ net net.reactivePower hV i) d

/-- Directional Fréchet derivative of `(splitL1PQNLP net).ineqCon j`. -/
theorem fderiv_splitL1PQNLP_ineqCon_apply (net : ACNetwork ι)
    (j : SplitBranch × ι) (x d : SplitL1PQPrimal ι) :
    fderiv ℝ ((splitL1PQNLP net).ineqCon j) x d = splitBranchVec d.1 d.2.1 d.2.2.1 d.2.2.2.1 j := by
  rw [show (splitL1PQNLP net).ineqCon j = slPQIneqCLM j from
      funext fun y ↦ by rw [splitL1PQNLP_ineqCon, slPQIneqCLM_apply],
    (slPQIneqCLM j).hasFDerivAt.fderiv, slPQIneqCLM_apply]

end SplitL1Calculus

/-! ### 2. Repaired vs. Literal Split-$L_1$ Lagrangian Stationarity -/

section SplitL1Stationarity
variable {ι : Type*} [Fintype ι]

/-- Matrix-transpose dot-product rearrangement for split-$L_1$ KKT stationarity. -/
theorem dotProduct_transpose_rearrange_sl (G B : Matrix ι ι ℝ) (lamR lamI dvR dvI : ι → ℝ) :
    (∑ i, lamR i * (G *ᵥ dvR) i) - (∑ i, lamR i * (B *ᵥ dvI) i) +
        ((∑ i, lamI i * (B *ᵥ dvR) i) + (∑ i, lamI i * (G *ᵥ dvI) i)) =
      (∑ k, (G.transpose *ᵥ lamR) k * dvR k) + (∑ k, (B.transpose *ᵥ lamI) k * dvR k) +
        (-(∑ k, (B.transpose *ᵥ lamR) k * dvI k) + (∑ k, (G.transpose *ᵥ lamI) k * dvI k)) := by
  have hmul (M : Matrix ι ι ℝ) (lam v : ι → ℝ) :
      (∑ i, lam i * (M *ᵥ v) i) = ∑ k, (M.transpose *ᵥ lam) k * v k := by
    change lam ⬝ᵥ (M *ᵥ v) = (M.transpose *ᵥ lam) ⬝ᵥ v
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  rw [hmul G lamR dvR, hmul B lamR dvI, hmul B lamI dvR, hmul G lamI dvI]; ring

private lemma sum_mul_assoc_swap_sl (a b c : ι → ℝ) :
    (∑ i, a i * (b i * c i)) = ∑ i, b i * a i * c i :=
  Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Dot-product decomposition over `SplitBranch × ι`. -/
theorem sum_splitBranch_fderiv_eval (a1 a2 a3 a4 b1 b2 b3 b4 : ι → ℝ) :
    (∑ j : SplitBranch × ι,
      splitBranchVec a1 a2 a3 a4 j * splitBranchVec b1 b2 b3 b4 j) =
      a1 ⬝ᵥ b1 + a2 ⬝ᵥ b2 + a3 ⬝ᵥ b3 + a4 ⬝ᵥ b4 := by
  rw [Fintype.sum_prod_type, SplitBranch.sum_eq]
  simp only [splitBranchVec_realPos, splitBranchVec_realNeg,
    splitBranchVec_imagPos, splitBranchVec_imagNeg, dotProduct]

private lemma fderiv_repairedSplitL1Lagrangian_eval (net : ACNetwork ι)
    {ifRPos ifRNeg ifIPos ifINeg vR vI q : ι → ℝ} (hV : IsNonvanishingVoltage vR vI)
    (lamR lamI muRPos muRNeg muIPos muINeg : ι → ℝ)
    (difRP difRN difIP difIN dvR dvI dq : ι → ℝ) :
    fderiv ℝ (fun y : SplitL1Primal ι ↦
      repairedSplitL1Lagrangian net y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2.1
        y.2.2.2.2.2.1 y.2.2.2.2.2.2 lamR lamI muRPos muRNeg muIPos muINeg)
      (ifRPos, ifRNeg, ifIPos, ifINeg, vR, vI, q)
      (difRP, difRN, difIP, difIN, dvR, dvI, dq) =
      (fun i ↦ 1 - lamR i - muRPos i) ⬝ᵥ difRP +
      (fun i ↦ 1 + lamR i - muRNeg i) ⬝ᵥ difRN +
      (fun i ↦ 1 - lamI i - muIPos i) ⬝ᵥ difIP +
      (fun i ↦ 1 + lamI i - muINeg i) ⬝ᵥ difIN +
      (net.conductance.transpose *ᵥ lamR +
        nonlinearCurrentRealDerivVR net.activePower vR vI q * lamR +
        net.susceptance.transpose *ᵥ lamI +
        nonlinearCurrentImagDerivVR net.activePower vR vI q * lamI) ⬝ᵥ dvR +
      (-(net.susceptance.transpose *ᵥ lamR) +
        nonlinearCurrentRealDerivVI net.activePower vR vI q * lamR +
        net.conductance.transpose *ᵥ lamI +
        nonlinearCurrentImagDerivVI net.activePower vR vI q * lamI) ⬝ᵥ dvI +
      (nonlinearCurrentRealDerivQ vR vI * lamR +
        nonlinearCurrentImagDerivQ vR vI * lamI) ⬝ᵥ dq := by
  have heq : (fun y : SplitL1Primal ι ↦
      repairedSplitL1Lagrangian net y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2.1
        y.2.2.2.2.2.1 y.2.2.2.2.2.2 lamR lamI muRPos muRNeg muIPos muINeg) =
      fun y ↦ (splitL1NLP net).lagrangian y (Sum.elim (-lamR) (-lamI))
        (splitBranchVec muRPos muRNeg muIPos muINeg) :=
    funext fun ⟨a1, a2, a3, a4, b1, b2, b3⟩ ↦
      (splitL1NLP_lagrangian_eq net a1 a2 a3 a4 b1 b2 b3 lamR lamI muRPos muRNeg muIPos muINeg).symm
  rw [heq, (splitL1NLP net).fderiv_lagrangian (Sum.elim (-lamR) (-lamI))
    (splitBranchVec muRPos muRNeg muIPos muINeg)
    ((contDiffAt_splitL1NLP_obj net _).differentiableAt one_ne_zero)
    (fun c ↦ (contDiffAt_splitL1NLP_eqCon net hV c).differentiableAt one_ne_zero)
    (fun j ↦ (contDiffAt_splitL1NLP_ineqCon net j _).differentiableAt one_ne_zero)]
  simp only [sub_apply, add_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply,
    Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, smul_eq_mul,
    fderiv_splitL1NLP_obj_apply, fderiv_splitL1NLP_eqCon_inl_apply net hV,
    fderiv_splitL1NLP_eqCon_inr_apply net hV, fderiv_splitL1NLP_ineqCon_apply,
    fderiv_kclResidualReal_apply net hV, fderiv_kclResidualImag_apply net hV]
  rw [splitL1Obj_def, sum_splitBranch_fderiv_eval]
  have hT := dotProduct_transpose_rearrange_sl net.conductance net.susceptance lamR lamI dvR dvI
  simp only [dotProduct, Pi.add_apply, Pi.neg_apply, Pi.mul_apply, one_mul, mul_sub, mul_add,
    add_mul, sub_mul, neg_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_neg_distrib]
  simp_rw [sum_mul_assoc_swap_sl]; linarith [hT]

/-- Exact characterization of variable-`Q` `repairedSplitL1Lagrangian` stationarity. -/
theorem fderiv_repairedSplitL1Lagrangian_eq_zero_iff (net : ACNetwork ι)
    {ifRPos ifRNeg ifIPos ifINeg vR vI q : ι → ℝ} (hV : IsNonvanishingVoltage vR vI)
    (lamR lamI muRPos muRNeg muIPos muINeg : ι → ℝ) :
    fderiv ℝ (fun y : SplitL1Primal ι ↦
      repairedSplitL1Lagrangian net y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2.1
        y.2.2.2.2.2.1 y.2.2.2.2.2.2 lamR lamI muRPos muRNeg muIPos muINeg)
      (ifRPos, ifRNeg, ifIPos, ifINeg, vR, vI, q) = 0 ↔
      IsRepairedSplitL1BranchStationary lamR lamI muRPos muRNeg muIPos muINeg ∧
      IsNetworkStationary net vR vI q lamR lamI := by
  classical
  constructor
  · intro h
    have heval : ∀ a1 a2 a3 a4 dvR dvI dq : ι → ℝ,
        fderiv ℝ (fun y : SplitL1Primal ι ↦
          repairedSplitL1Lagrangian net y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2.1
            y.2.2.2.2.2.1 y.2.2.2.2.2.2 lamR lamI muRPos muRNeg muIPos muINeg)
          (ifRPos, ifRNeg, ifIPos, ifINeg, vR, vI, q) (a1, a2, a3, a4, dvR, dvI, dq) = 0 :=
      fun _ _ _ _ _ _ _ ↦ by rw [h]; rfl
    refine ⟨⟨fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩,
      ⟨funext fun k ↦ ?_, funext fun k ↦ ?_, funext fun k ↦ ?_⟩⟩
    · have hk := heval (Pi.single k 1) 0 0 0 0 0 0
      rw [fderiv_repairedSplitL1Lagrangian_eval net hV] at hk
      simpa [dotProduct_single_one] using hk
    · have hk := heval 0 (Pi.single k 1) 0 0 0 0 0
      rw [fderiv_repairedSplitL1Lagrangian_eval net hV] at hk
      simpa [dotProduct_single_one] using hk
    · have hk := heval 0 0 (Pi.single k 1) 0 0 0 0
      rw [fderiv_repairedSplitL1Lagrangian_eval net hV] at hk
      simpa [dotProduct_single_one] using hk
    · have hk := heval 0 0 0 (Pi.single k 1) 0 0 0
      rw [fderiv_repairedSplitL1Lagrangian_eval net hV] at hk
      simpa [dotProduct_single_one] using hk
    · have hk := heval 0 0 0 0 0 0 (Pi.single k 1)
      rw [fderiv_repairedSplitL1Lagrangian_eval net hV] at hk
      simpa [dotProduct_single_one] using hk
    · have hk := heval 0 0 0 0 (Pi.single k 1) 0 0
      rw [fderiv_repairedSplitL1Lagrangian_eval net hV] at hk
      simpa [dotProduct_single_one] using hk
    · have hk := heval 0 0 0 0 0 (Pi.single k 1) 0
      rw [fderiv_repairedSplitL1Lagrangian_eval net hV] at hk
      simpa [dotProduct_single_one] using hk
  · rintro ⟨⟨hRP, hRN, hIP, hIN⟩, ⟨hQ, hVR, hVI⟩⟩
    refine ContinuousLinearMap.ext fun ⟨a1, a2, a3, a4, dvR, dvI, dq⟩ ↦ ?_
    rw [fderiv_repairedSplitL1Lagrangian_eval net hV,
      show (fun i ↦ 1 - lamR i - muRPos i) = 0 from funext hRP,
      show (fun i ↦ 1 + lamR i - muRNeg i) = 0 from funext hRN,
      show (fun i ↦ 1 - lamI i - muIPos i) = 0 from funext hIP,
      show (fun i ↦ 1 + lamI i - muINeg i) = 0 from funext hIN,
      hVR, hVI, hQ]
    simp

private lemma fderiv_repairedSplitL1Lagrangian_pq_eval (net : ACNetwork ι)
    {ifRPos ifRNeg ifIPos ifINeg vR vI : ι → ℝ} (hV : IsNonvanishingVoltage vR vI)
    (lamR lamI muRPos muRNeg muIPos muINeg : ι → ℝ)
    (difRP difRN difIP difIN dvR dvI : ι → ℝ) :
    fderiv ℝ (fun y : SplitL1PQPrimal ι ↦
      repairedSplitL1Lagrangian net y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2.1
        y.2.2.2.2.2 net.reactivePower lamR lamI muRPos muRNeg muIPos muINeg)
      (ifRPos, ifRNeg, ifIPos, ifINeg, vR, vI) (difRP, difRN, difIP, difIN, dvR, dvI) =
      (fun i ↦ 1 - lamR i - muRPos i) ⬝ᵥ difRP +
      (fun i ↦ 1 + lamR i - muRNeg i) ⬝ᵥ difRN +
      (fun i ↦ 1 - lamI i - muIPos i) ⬝ᵥ difIP +
      (fun i ↦ 1 + lamI i - muINeg i) ⬝ᵥ difIN +
      (net.conductance.transpose *ᵥ lamR +
        nonlinearCurrentRealDerivVR net.activePower vR vI net.reactivePower * lamR +
        net.susceptance.transpose *ᵥ lamI +
        nonlinearCurrentImagDerivVR net.activePower vR vI net.reactivePower * lamI) ⬝ᵥ dvR +
      (-(net.susceptance.transpose *ᵥ lamR) +
        nonlinearCurrentRealDerivVI net.activePower vR vI net.reactivePower * lamR +
        net.conductance.transpose *ᵥ lamI +
        nonlinearCurrentImagDerivVI net.activePower vR vI net.reactivePower * lamI) ⬝ᵥ dvI := by
  have heq : (fun y : SplitL1PQPrimal ι ↦
      repairedSplitL1Lagrangian net y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2.1
        y.2.2.2.2.2 net.reactivePower lamR lamI muRPos muRNeg muIPos muINeg) =
      fun y ↦ (splitL1PQNLP net).lagrangian y (Sum.elim (-lamR) (-lamI))
        (splitBranchVec muRPos muRNeg muIPos muINeg) :=
    funext fun ⟨a1, a2, a3, a4, b1, b2⟩ ↦
      (splitL1PQNLP_lagrangian_eq net a1 a2 a3 a4 b1 b2 lamR lamI muRPos muRNeg muIPos muINeg).symm
  rw [heq, (splitL1PQNLP net).fderiv_lagrangian (Sum.elim (-lamR) (-lamI))
    (splitBranchVec muRPos muRNeg muIPos muINeg)
    ((contDiffAt_splitL1PQNLP_obj net _).differentiableAt one_ne_zero)
    (fun c ↦ (contDiffAt_splitL1PQNLP_eqCon net hV c).differentiableAt one_ne_zero)
    (fun j ↦ (contDiffAt_splitL1PQNLP_ineqCon net j _).differentiableAt one_ne_zero)]
  simp only [sub_apply, add_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply,
    Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, smul_eq_mul,
    fderiv_splitL1PQNLP_obj_apply, fderiv_splitL1PQNLP_eqCon_inl_apply net hV,
    fderiv_splitL1PQNLP_eqCon_inr_apply net hV, fderiv_splitL1PQNLP_ineqCon_apply,
    fderiv_kclResidualReal_fixedQ_apply net net.reactivePower hV,
    fderiv_kclResidualImag_fixedQ_apply net net.reactivePower hV]
  rw [splitL1Obj_def, sum_splitBranch_fderiv_eval]
  have hT := dotProduct_transpose_rearrange_sl net.conductance net.susceptance lamR lamI dvR dvI
  simp only [dotProduct, Pi.add_apply, Pi.neg_apply, Pi.mul_apply, one_mul, mul_sub, mul_add,
    add_mul, sub_mul, neg_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_neg_distrib]
  simp_rw [sum_mul_assoc_swap_sl]; linarith [hT]

/-- Exact characterization of PQ-bus `repairedSplitL1Lagrangian` stationarity. -/
theorem fderiv_repairedSplitL1Lagrangian_pq_eq_zero_iff (net : ACNetwork ι)
    {ifRPos ifRNeg ifIPos ifINeg vR vI : ι → ℝ} (hV : IsNonvanishingVoltage vR vI)
    (lamR lamI muRPos muRNeg muIPos muINeg : ι → ℝ) :
    fderiv ℝ (fun y : SplitL1PQPrimal ι ↦
      repairedSplitL1Lagrangian net y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2.1
        y.2.2.2.2.2 net.reactivePower lamR lamI muRPos muRNeg muIPos muINeg)
      (ifRPos, ifRNeg, ifIPos, ifINeg, vR, vI) = 0 ↔
      IsRepairedSplitL1BranchStationary lamR lamI muRPos muRNeg muIPos muINeg ∧
      IsPQNetworkStationary net vR vI lamR lamI := by
  classical
  constructor
  · intro h
    have heval : ∀ a1 a2 a3 a4 dvR dvI : ι → ℝ,
        fderiv ℝ (fun y : SplitL1PQPrimal ι ↦
          repairedSplitL1Lagrangian net y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2.1
            y.2.2.2.2.2 net.reactivePower lamR lamI muRPos muRNeg muIPos muINeg)
          (ifRPos, ifRNeg, ifIPos, ifINeg, vR, vI) (a1, a2, a3, a4, dvR, dvI) = 0 :=
      fun _ _ _ _ _ _ ↦ by rw [h]; rfl
    refine ⟨⟨fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩,
      ⟨funext fun k ↦ ?_, funext fun k ↦ ?_⟩⟩
    · have hk := heval (Pi.single k 1) 0 0 0 0 0
      rw [fderiv_repairedSplitL1Lagrangian_pq_eval net hV] at hk
      simpa [dotProduct_single_one] using hk
    · have hk := heval 0 (Pi.single k 1) 0 0 0 0
      rw [fderiv_repairedSplitL1Lagrangian_pq_eval net hV] at hk
      simpa [dotProduct_single_one] using hk
    · have hk := heval 0 0 (Pi.single k 1) 0 0 0
      rw [fderiv_repairedSplitL1Lagrangian_pq_eval net hV] at hk
      simpa [dotProduct_single_one] using hk
    · have hk := heval 0 0 0 (Pi.single k 1) 0 0
      rw [fderiv_repairedSplitL1Lagrangian_pq_eval net hV] at hk
      simpa [dotProduct_single_one] using hk
    · have hk := heval 0 0 0 0 (Pi.single k 1) 0
      rw [fderiv_repairedSplitL1Lagrangian_pq_eval net hV] at hk
      simpa [dotProduct_single_one] using hk
    · have hk := heval 0 0 0 0 0 (Pi.single k 1)
      rw [fderiv_repairedSplitL1Lagrangian_pq_eval net hV] at hk
      simpa [dotProduct_single_one] using hk
  · rintro ⟨⟨hRP, hRN, hIP, hIN⟩, ⟨hVR, hVI⟩⟩
    refine ContinuousLinearMap.ext fun ⟨a1, a2, a3, a4, dvR, dvI⟩ ↦ ?_
    rw [fderiv_repairedSplitL1Lagrangian_pq_eval net hV,
      show (fun i ↦ 1 - lamR i - muRPos i) = 0 from funext hRP,
      show (fun i ↦ 1 + lamR i - muRNeg i) = 0 from funext hRN,
      show (fun i ↦ 1 - lamI i - muIPos i) = 0 from funext hIP,
      show (fun i ↦ 1 + lamI i - muINeg i) = 0 from funext hIN,
      hVR, hVI]
    simp

private lemma literalSplitL1Lagrangian_eq_repaired_neg (net : ACNetwork ι)
    (ifRPos ifRNeg ifIPos ifINeg vR vI q lamR lamI muRPos muRNeg muIPos muINeg : ι → ℝ) :
    literalSplitL1Lagrangian net ifRPos ifRNeg ifIPos ifINeg vR vI q
        lamR lamI muRPos muRNeg muIPos muINeg =
      repairedSplitL1Lagrangian net ifRPos ifRNeg ifIPos ifINeg vR vI q
        lamR lamI (-muRPos) (-muRNeg) (-muIPos) (-muINeg) := by
  simp only [literalSplitL1Lagrangian_apply, repairedSplitL1Lagrangian_apply, dotProduct,
    Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
  ring

/-- Exact characterization of `fderiv ℝ (literalSplitL1Lagrangian ...) = 0 ∧ dual_nonneg`,
recovering `IsLiteralSplitL1StationaryDualFeasible` together with `IsNetworkStationary`. -/
theorem fderiv_literalSplitL1Lagrangian_eq_zero_iff (net : ACNetwork ι)
    {ifRPos ifRNeg ifIPos ifINeg vR vI q : ι → ℝ} (hV : IsNonvanishingVoltage vR vI)
    (lamR lamI muRPos muRNeg muIPos muINeg : ι → ℝ) :
    (fderiv ℝ (fun y : SplitL1Primal ι ↦
        literalSplitL1Lagrangian net y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2.1
          y.2.2.2.2.2.1 y.2.2.2.2.2.2 lamR lamI muRPos muRNeg muIPos muINeg)
        (ifRPos, ifRNeg, ifIPos, ifINeg, vR, vI, q) = 0 ∧
      (∀ i, 0 ≤ muRPos i ∧ 0 ≤ muRNeg i ∧ 0 ≤ muIPos i ∧ 0 ≤ muINeg i)) ↔
      IsLiteralSplitL1StationaryDualFeasible lamR lamI muRPos muRNeg muIPos muINeg ∧
      IsNetworkStationary net vR vI q lamR lamI := by
  have heq : (fun y : SplitL1Primal ι ↦
      literalSplitL1Lagrangian net y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2.1
        y.2.2.2.2.2.1 y.2.2.2.2.2.2 lamR lamI muRPos muRNeg muIPos muINeg) =
      fun y ↦ repairedSplitL1Lagrangian net y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2.1
        y.2.2.2.2.2.1 y.2.2.2.2.2.2 lamR lamI (-muRPos) (-muRNeg) (-muIPos) (-muINeg) :=
    funext fun y ↦ literalSplitL1Lagrangian_eq_repaired_neg net _ _ _ _ _ _ _ _ _ _ _ _ _
  rw [heq, fderiv_repairedSplitL1Lagrangian_eq_zero_iff net hV,
    isRepairedSplitL1BranchStationary_iff, isLiteralSplitL1StationaryDualFeasible_iff]
  simp only [Pi.neg_apply, sub_neg_eq_add]
  tauto

/-- Analytic refutation on any nonempty index set: `fderiv (literalSplitL1Lagrangian ...) = 0` is
incompatible with nonnegativity of the inequality multipliers `muRPos, muRNeg, muIPos, muINeg`. -/
theorem not_fderiv_literalSplitL1Lagrangian_eq_zero_and_dual_nonneg [Nonempty ι]
    (net : ACNetwork ι) {ifRPos ifRNeg ifIPos ifINeg vR vI q : ι → ℝ}
    (hV : IsNonvanishingVoltage vR vI) (lamR lamI muRPos muRNeg muIPos muINeg : ι → ℝ) :
    ¬ (fderiv ℝ (fun y : SplitL1Primal ι ↦
          literalSplitL1Lagrangian net y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2.1
            y.2.2.2.2.2.1 y.2.2.2.2.2.2 lamR lamI muRPos muRNeg muIPos muINeg)
          (ifRPos, ifRNeg, ifIPos, ifINeg, vR, vI, q) = 0 ∧
        (∀ i, 0 ≤ muRPos i ∧ 0 ≤ muRNeg i ∧ 0 ≤ muIPos i ∧ 0 ≤ muINeg i)) := by
  rw [fderiv_literalSplitL1Lagrangian_eq_zero_iff net hV]
  rintro ⟨hlit, _⟩
  exact not_isLiteralSplitL1StationaryDualFeasible lamR lamI muRPos muRNeg muIPos muINeg hlit

/-- Concrete three-phase witness comparing `repairedSplitL1Lagrangian` and
`literalSplitL1Lagrangian` on an unbalanced, mutually coupled `ACNetwork ThreePhase` at a genuine
feasible global minimizer `(0, 0, 0, 0, fun _ ↦ 1, 0, net.reactivePower)`: the repaired
Lagrangian admits exact KKT multipliers `(lamR, lamI, muRPos, muRNeg, muIPos, muINeg) =
(0, 0, 1, 1, 1, 1)` with zero Fréchet derivative, dual nonnegativity, and zero complementary
slackness, whereas `fderiv literalSplitL1Lagrangian = 0 ∧ mu ≥ 0` is unsatisfiable for every
choice of multipliers. -/
theorem exists_repaired_vs_literal_lagrangian_threePhase :
    ∃ (net : ACNetwork ThreePhase) (ifRPos ifRNeg ifIPos ifINeg vR vI q : ThreePhase → ℝ),
      net.conductance ≠ 0 ∧ net.susceptance ≠ 0 ∧
      net.activePower ≠ 0 ∧ net.reactivePower ≠ 0 ∧
      IsSplitL1Feasible net ifRPos ifRNeg ifIPos ifINeg vR vI q ∧
      IsMinOn (splitL1NLP net).obj (splitL1NLP net).feasibleSet
        (ifRPos, ifRNeg, ifIPos, ifINeg, vR, vI, q) ∧
      (∃ lamR lamI muRPos muRNeg muIPos muINeg : ThreePhase → ℝ,
        (∀ i, 0 ≤ muRPos i ∧ 0 ≤ muRNeg i ∧ 0 ≤ muIPos i ∧ 0 ≤ muINeg i) ∧
        (∀ i, muRPos i * ifRPos i = 0 ∧ muRNeg i * ifRNeg i = 0 ∧
          muIPos i * ifIPos i = 0 ∧ muINeg i * ifINeg i = 0) ∧
        fderiv ℝ (fun y : SplitL1Primal ThreePhase ↦
          repairedSplitL1Lagrangian net y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2.1
            y.2.2.2.2.2.1 y.2.2.2.2.2.2 lamR lamI muRPos muRNeg muIPos muINeg)
          (ifRPos, ifRNeg, ifIPos, ifINeg, vR, vI, q) = 0) ∧
      (∀ lamR lamI muRPos muRNeg muIPos muINeg : ThreePhase → ℝ,
        ¬ (fderiv ℝ (fun y : SplitL1Primal ThreePhase ↦
            literalSplitL1Lagrangian net y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2.1
              y.2.2.2.2.2.1 y.2.2.2.2.2.2 lamR lamI muRPos muRNeg muIPos muINeg)
            (ifRPos, ifRNeg, ifIPos, ifINeg, vR, vI, q) = 0 ∧
          (∀ i, 0 ≤ muRPos i ∧ 0 ≤ muRNeg i ∧ 0 ≤ muIPos i ∧ 0 ≤ muINeg i))) := by
  let gM : Matrix ThreePhase ThreePhase ℝ := Matrix.of fun φ₁ φ₂ ↦
    match φ₁, φ₂ with
    | .A, .A => 2 | .B, .B => 3 | .C, .C => 4
    | .B, .C => 1 / 2 | .C, .B => 1 / 2 | _, _ => 0
  let bM : Matrix ThreePhase ThreePhase ℝ := Matrix.of fun φ₁ φ₂ ↦
    match φ₁, φ₂ with
    | .A, .A => -1 | .B, .B => -2 | .C, .C => -3
    | .B, .C => -1 / 4 | .C, .B => -1 / 4 | _, _ => 0
  let net : ACNetwork ThreePhase :=
    { conductance := gM
      susceptance := bM
      activePower := fun φ ↦ match φ with | .A => -2 | .B => -7 / 2 | .C => -9 / 2
      reactivePower := fun φ ↦ match φ with | .A => -1 | .B => -9 / 4 | .C => -13 / 4 }
  let vR : ThreePhase → ℝ := fun _ ↦ 1
  have hV : IsNonvanishingVoltage vR 0 := fun _ ↦ by rw [voltageMagSq_apply]; norm_num [vR]
  have hsol : IsTPFSolution net vR 0 net.reactivePower := by
    refine ⟨hV, ?_, ?_⟩
    · ext φ
      rw [Pi.zero_apply, kclResidualReal_apply, nonlinearCurrentReal_apply, voltageMagSq_apply,
        Matrix.mulVec, dotProduct, ThreePhase.sum_eq]
      cases φ <;> norm_num [net, gM, bM, vR]
    · ext φ
      rw [Pi.zero_apply, kclResidualImag_apply, nonlinearCurrentImag_apply, voltageMagSq_apply,
        Matrix.mulVec, dotProduct, ThreePhase.sum_eq]
      cases φ <;> norm_num [net, gM, bM, vR]
  obtain ⟨_, hmem, hmin, _⟩ := (isTPFSolution_iff_splitL1NLP_zero net vR 0 net.reactivePower).1 hsol
  have hfeas := (isTPFSolution_iff_isSplitL1Feasible_zero net vR 0 net.reactivePower).1 hsol
  refine ⟨net, 0, 0, 0, 0, vR, 0, net.reactivePower, ?_, ?_, ?_, ?_, hfeas, hmin, ?_, ?_⟩
  · intro h; have := congr_fun (congr_fun h .A) .A; norm_num [net, gM] at this
  · intro h; have := congr_fun (congr_fun h .A) .A; norm_num [net, bM] at this
  · intro h; have := congr_fun h .A; norm_num [net] at this
  · intro h; have := congr_fun h .A; norm_num [net] at this
  · refine ⟨0, 0, 1, 1, 1, 1, fun _ ↦ ⟨zero_le_one, zero_le_one, zero_le_one, zero_le_one⟩,
      fun _ ↦ by simp, ?_⟩
    rw [fderiv_repairedSplitL1Lagrangian_eq_zero_iff net hV]
    exact ⟨⟨fun _ ↦ by simp, fun _ ↦ by simp, fun _ ↦ by simp, fun _ ↦ by simp⟩,
      by simp [isNetworkStationary_iff]⟩
  · intro lamR lamI muRP muRN muIP muIN
    exact not_fderiv_literalSplitL1Lagrangian_eq_zero_and_dual_nonneg net hV
      lamR lamI muRP muRN muIP muIN

end SplitL1Stationarity

end Papers.arxiv_2110_11244
