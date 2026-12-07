module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Navneet Garg, Tharmalingam Ratnarajah,
   "Low-complexity Rank-Efficient Tensor Completion For Prediction And Online Wireless Edge
   Caching", arXiv:2101.12146 (v3), https://arxiv.org/abs/2101.12146. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2101_12146.LinearDemandPrediction
public import Papers.arxiv_2101_12146.RankEfficientTCA

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Online Prediction and Edge Caching Algorithm

Algorithm 2 (`tcaCompleteRequestTensor`, `onlinePredictedDemand`, `onlineMeanPredictedDemand`,
`onlineCachingStep`, `onlineCachingSchedule`) and a fourth-order multi-cell joint non-vacuity
witness from Sections III.B and IV of Navneet Garg and Tharmalingam Ratnarajah, *"Low-complexity
Rank-Efficient Tensor Completion For Prediction And Online Wireless Edge Caching"*
(`arXiv:2101.12146v3`), proved under standard Lean axioms.

## Main declarations

* `tcaCompleteRequestTensor`, `onlinePredictedDemand`, `onlineMeanPredictedDemand`,
  `onlineCachingStep`, `onlineCachingSchedule`: online caching pipeline composing tensor
  completion (`TCA`), linear/mean demand prediction (`LP`/`MP`), and multi-BS MPC placement.
* `tcaCompleteRequestTensor_indep_beta`, `onlinePredictedDemand_indep_beta`,
  `onlineCachingStep_indep_beta`, `onlineCachingStep_optimal_fractional`,
  `onlineCachingStep_optimal_binary`, `onlinePredictedDemand_mem_stdSimplex_and_le_mean`,
  `onlineCachingStep_optimal_expectedTotalCacheHitRate`: pipeline β-invariance and optimality.
* `exists_fourthOrder_onlineCaching_jointWitness`: concrete fourth-order multi-cell witness
  satisfying every pipeline hypothesis, exact recovery (`RSE = 0`), strict `LP` superiority over
  `MP`, and optimal binary cache placement attaining hit rate `1`.

## Source correspondence

* Section III.B & IV (`newfile4TNSEreject.tex`, lines 818–872, Algorithm 2 / ``):
  `tcaCompleteRequestTensor`–`exists_fourthOrder_onlineCaching_jointWitness`.
-/

public section

namespace Papers.arxiv_2101_12146

open Convexity
open scoped BigOperators Matrix

/-! ### Section III.B: Algorithm 2 Online Prediction and Caching Pipeline -/

section OnlineCachingPipeline

/-- Fourth-order tensor completion via `TCA` on `D : RequestTensor F nBS τ`. -/
noncomputable def tcaCompleteRequestTensor {F nBS τ : ℕ} (D : RequestTensor F nBS τ) (β : ℝ)
    (R : ℕ) {d : ℕ} (hd : d ≤ 4) (nMax : ℕ) : RequestTensor F nBS τ :=
  let T := requestOrderTensorEquiv F nBS τ D
  (requestOrderTensorEquiv F nBS τ).symm
    (tcaTensor hd (tcaRun hd (observedIndicatorTensor T) T β R nMax))

theorem tcaCompleteRequestTensor_def {F nBS τ : ℕ} (D : RequestTensor F nBS τ) (β : ℝ) (R : ℕ)
    {d : ℕ} (hd : d ≤ 4) (nMax : ℕ) :
    tcaCompleteRequestTensor D β R hd nMax =
      let T := requestOrderTensorEquiv F nBS τ D
      (requestOrderTensorEquiv F nBS τ).symm
        (tcaTensor hd (tcaRun hd (observedIndicatorTensor T) T β R nMax)) := by rfl

/-- Predicted normalized file demands $\hat{\bar{D}}_{fb,t+1}$ from `TCA` followed by `LP`. -/
noncomputable def onlinePredictedDemand {F nBS τ M : ℕ} (hM : M < τ) (D : RequestTensor F nBS τ)
    (β : ℝ) (R : ℕ) {d : ℕ} (hd : d ≤ 4) (nMax : ℕ) : Fin nBS → Fin F → ℝ :=
  linearPredictionOperator hM (tcaCompleteRequestTensor D β R hd nMax)

theorem onlinePredictedDemand_def {F nBS τ M : ℕ} (hM : M < τ) (D : RequestTensor F nBS τ)
    (β : ℝ) (R : ℕ) {d : ℕ} (hd : d ≤ 4) (nMax : ℕ) :
    onlinePredictedDemand hM D β R hd nMax =
      linearPredictionOperator hM (tcaCompleteRequestTensor D β R hd nMax) := by rfl

@[simp, grind =] theorem onlinePredictedDemand_apply {F nBS τ M : ℕ} (hM : M < τ)
    (D : RequestTensor F nBS τ) (β : ℝ) (R : ℕ) {d : ℕ} (hd : d ≤ 4) (nMax : ℕ)
    (b : Fin nBS) (f : Fin F) :
    onlinePredictedDemand hM D β R hd nMax b f =
      linearPredictionOperator hM (tcaCompleteRequestTensor D β R hd nMax) b f := by rfl

/-- Mean-prediction variant (`TCA` followed by `MP`) for baseline comparison. -/
noncomputable def onlineMeanPredictedDemand {F nBS τ M : ℕ} (hM : M ≤ τ)
    (D : RequestTensor F nBS τ) (β : ℝ) (R : ℕ) {d : ℕ} (hd : d ≤ 4) (nMax : ℕ) :
    Fin nBS → Fin F → ℝ :=
  meanPredictionOperator hM (tcaCompleteRequestTensor D β R hd nMax)

theorem onlineMeanPredictedDemand_def {F nBS τ M : ℕ} (hM : M ≤ τ) (D : RequestTensor F nBS τ)
    (β : ℝ) (R : ℕ) {d : ℕ} (hd : d ≤ 4) (nMax : ℕ) :
    onlineMeanPredictedDemand hM D β R hd nMax =
      meanPredictionOperator hM (tcaCompleteRequestTensor D β R hd nMax) := by rfl

/-- Single-slot online cache placement $\mathbf{c}_{bt}$ via `TCA`, `LP`, and `MPC`. -/
noncomputable def onlineCachingStep {F nBS τ M : ℕ} (hM : M < τ) (D : RequestTensor F nBS τ)
    (β : ℝ) (R : ℕ) {d : ℕ} (hd : d ≤ 4) (nMax LBS : ℕ) : Fin nBS → Fin F → ℝ :=
  multiBSMpcPlacement LBS (onlinePredictedDemand hM D β R hd nMax)

theorem onlineCachingStep_def {F nBS τ M : ℕ} (hM : M < τ) (D : RequestTensor F nBS τ) (β : ℝ)
    (R : ℕ) {d : ℕ} (hd : d ≤ 4) (nMax LBS : ℕ) :
    onlineCachingStep hM D β R hd nMax LBS =
      multiBSMpcPlacement LBS (onlinePredictedDemand hM D β R hd nMax) := by rfl

@[simp, grind =] theorem onlineCachingStep_apply {F nBS τ M : ℕ} (hM : M < τ)
    (D : RequestTensor F nBS τ) (β : ℝ) (R : ℕ) {d : ℕ} (hd : d ≤ 4) (nMax LBS : ℕ)
    (b : Fin nBS) (f : Fin F) :
    onlineCachingStep hM D β R hd nMax LBS b f =
      multiBSMpcPlacement LBS (onlinePredictedDemand hM D β R hd nMax) b f := by rfl

/-- Sequential time-indexed online cache placement schedule $\{\mathbf{c}_{bt}\}$. -/
noncomputable def onlineCachingSchedule {F nBS τ M : ℕ} (hM : M < τ)
    (DStream : ℕ → RequestTensor F nBS τ) (β : ℝ) (R : ℕ) {d : ℕ} (hd : d ≤ 4) (nMax LBS : ℕ)
    (t : ℕ) : Fin nBS → Fin F → ℝ :=
  onlineCachingStep hM (DStream t) β R hd nMax LBS

theorem onlineCachingSchedule_def {F nBS τ M : ℕ} (hM : M < τ)
    (DStream : ℕ → RequestTensor F nBS τ) (β : ℝ) (R : ℕ) {d : ℕ} (hd : d ≤ 4) (nMax LBS : ℕ) :
    onlineCachingSchedule hM DStream β R hd nMax LBS =
      fun t ↦ onlineCachingStep hM (DStream t) β R hd nMax LBS := by rfl

theorem tcaCompleteRequestTensor_indep_beta {F nBS τ : ℕ} (D : RequestTensor F nBS τ)
    {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (R : ℕ) {d : ℕ} (hd : d ≤ 4) (nMax : ℕ) :
    tcaCompleteRequestTensor D β₁ R hd nMax = tcaCompleteRequestTensor D β₂ R hd nMax := by
  rw [tcaCompleteRequestTensor_def, tcaCompleteRequestTensor_def]
  dsimp only
  rw [tcaTensor_tcaRun_indep_beta hd _ _ hβ₁ hβ₂ R nMax]

theorem onlinePredictedDemand_indep_beta {F nBS τ M : ℕ} (hM : M < τ)
    (D : RequestTensor F nBS τ) {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (R : ℕ) {d : ℕ}
    (hd : d ≤ 4) (nMax : ℕ) :
    onlinePredictedDemand hM D β₁ R hd nMax = onlinePredictedDemand hM D β₂ R hd nMax := by
  rw [onlinePredictedDemand_def, onlinePredictedDemand_def,
    tcaCompleteRequestTensor_indep_beta D hβ₁ hβ₂ R hd nMax]

theorem onlineCachingStep_indep_beta {F nBS τ M : ℕ} (hM : M < τ) (D : RequestTensor F nBS τ)
    {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (R : ℕ) {d : ℕ} (hd : d ≤ 4)
    (nMax LBS : ℕ) :
    onlineCachingStep hM D β₁ R hd nMax LBS = onlineCachingStep hM D β₂ R hd nMax LBS := by
  rw [onlineCachingStep_def, onlineCachingStep_def,
    onlinePredictedDemand_indep_beta hM D hβ₁ hβ₂ R hd nMax]

theorem isBinaryCachePlacement_onlineCachingStep {F nBS τ M : ℕ} (hM : M < τ)
    (D : RequestTensor F nBS τ) (β : ℝ) (R : ℕ) {d : ℕ} (hd : d ≤ 4) (nMax LBS : ℕ)
    (hL : LBS ≤ F) (b : Fin nBS) :
    IsBinaryCachePlacement LBS (onlineCachingStep hM D β R hd nMax LBS b) :=
  isBinaryCachePlacement_multiBSMpcPlacement _ hL b

theorem isFractionalCachePlacement_onlineCachingStep {F nBS τ M : ℕ} (hM : M < τ)
    (D : RequestTensor F nBS τ) (β : ℝ) (R : ℕ) {d : ℕ} (hd : d ≤ 4) (nMax LBS : ℕ)
    (hL : LBS ≤ F) (b : Fin nBS) :
    IsFractionalCachePlacement (LBS : ℝ) (onlineCachingStep hM D β R hd nMax LBS b) :=
  isFractionalCachePlacement_multiBSMpcPlacement _ hL b

theorem onlineCachingStep_optimal_fractional {F nBS τ M : ℕ} (hM : M < τ)
    (D : RequestTensor F nBS τ) (β : ℝ) (R : ℕ) {d : ℕ} (hd : d ≤ 4) (nMax LBS : ℕ)
    (hL : LBS ≤ F) {c : Fin nBS → Fin F → ℝ}
    (hc : ∀ b : Fin nBS, IsFractionalCachePlacement (LBS : ℝ) (c b)) :
    (∑ b : Fin nBS, ∑ f : Fin F, c b f * onlinePredictedDemand hM D β R hd nMax b f) ≤
      ∑ b : Fin nBS, ∑ f : Fin F,
        onlineCachingStep hM D β R hd nMax LBS b f * onlinePredictedDemand hM D β R hd nMax b f :=
  multiBSMpcPlacement_optimal_fractional _ hL hc

theorem onlineCachingStep_optimal_binary {F nBS τ M : ℕ} (hM : M < τ)
    (D : RequestTensor F nBS τ) (β : ℝ) (R : ℕ) {d : ℕ} (hd : d ≤ 4) (nMax LBS : ℕ)
    (hL : LBS ≤ F) {c : Fin nBS → Fin F → ℝ}
    (hc : ∀ b : Fin nBS, IsBinaryCachePlacement LBS (c b)) :
    (∑ b : Fin nBS, ∑ f : Fin F, c b f * onlinePredictedDemand hM D β R hd nMax b f) ≤
      ∑ b : Fin nBS, ∑ f : Fin F,
        onlineCachingStep hM D β R hd nMax LBS b f * onlinePredictedDemand hM D β R hd nMax b f :=
  multiBSMpcPlacement_optimal_binary _ hL hc

theorem onlinePredictedDemand_mem_stdSimplex_and_le_mean {F nBS τ M : ℕ} [NeZero M]
    (hM : M < τ) (D : RequestTensor F nBS τ) (β : ℝ) (R : ℕ) {d : ℕ} (hd : d ≤ 4) (nMax : ℕ)
    (hNonneg : IsNonnegRequestTensor (tcaCompleteRequestTensor D β R hd nMax)) (b : Fin nBS)
    (hpos : ∀ m : Fin M, 0 < totalBSDemand (requestTensorSlice
      (tcaCompleteRequestTensor D β R hd nMax) (predictionLagIndex hM.le m)) b) :
    onlinePredictedDemand hM D β R hd nMax b ∈
        Set.range (fun t : Convexity.StdSimplex ℝ (Fin F) ↦ ⇑t.weights) ∧
      linearPredictionLSObjective hM
          (fun f j ↦ normalizedRequest (tcaCompleteRequestTensor D β R hd nMax) f b j)
          (linearPredictionCoeffs hM (tcaCompleteRequestTensor D β R hd nMax) b) ≤
        linearPredictionLSObjective hM
          (fun f j ↦ normalizedRequest (tcaCompleteRequestTensor D β R hd nMax) f b j)
          (meanPredictionCoeffs M) :=
  linearPredictionOperator_mem_stdSimplex_and_le_mean hM hNonneg b hpos

/-- When predicted normalized demands coincide with conditional expected primary file shares
$\mathbb{E}_D[(\sum_i D_{fib,t+1})/(\sum_{f,i} D_{fib,t+1}) \mid \mathcal{D}_t]$,
`onlineCachingStep` maximizes `expectedTotalCacheHitRate` over fractional cache placements. -/
theorem onlineCachingStep_optimal_expectedTotalCacheHitRate {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsFiniteMeasure μ] {F nBS τ M : ℕ}
    (hM : M < τ) (Dobs : RequestTensor F nBS τ) (β : ℝ) (R : ℕ) {d : ℕ} (hd : d ≤ 4)
    (nMax LBS : ℕ) (Dnext : Ω → SlotRequestSlice F nBS) (hL : LBS ≤ F)
    (hMeas : ∀ f i b, Measurable fun ω ↦ Dnext ω f i b)
    (hNonneg : ∀ ω, IsNonnegSlotRequest (Dnext ω))
    (hCal : onlinePredictedDemand hM Dobs β R hd nMax = expectedPrimaryRequestShare μ Dnext)
    {c : Fin nBS → Fin F → ℝ} (hc : ∀ b : Fin nBS, IsFractionalCachePlacement (LBS : ℝ) (c b)) :
    expectedTotalCacheHitRate μ Dnext c ≤
      expectedTotalCacheHitRate μ Dnext (onlineCachingStep hM Dobs β R hd nMax LBS) := by
  simpa [onlineCachingStep_def, hCal] using
    multiBSMpcPlacement_optimal_expectedTotalCacheHitRate μ Dnext hL hMeas hNonneg hc

/-- Binary cache placement optimality of `onlineCachingStep` under calibrated conditional primary
shares. -/
theorem onlineCachingStep_optimal_expectedTotalCacheHitRate_binary {Ω : Type*}
    [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsFiniteMeasure μ]
    {F nBS τ M : ℕ} (hM : M < τ) (Dobs : RequestTensor F nBS τ) (β : ℝ) (R : ℕ) {d : ℕ}
    (hd : d ≤ 4) (nMax LBS : ℕ) (Dnext : Ω → SlotRequestSlice F nBS) (hL : LBS ≤ F)
    (hMeas : ∀ f i b, Measurable fun ω ↦ Dnext ω f i b)
    (hNonneg : ∀ ω, IsNonnegSlotRequest (Dnext ω))
    (hCal : onlinePredictedDemand hM Dobs β R hd nMax = expectedPrimaryRequestShare μ Dnext)
    {c : Fin nBS → Fin F → ℝ} (hc : ∀ b : Fin nBS, IsBinaryCachePlacement LBS (c b)) :
    expectedTotalCacheHitRate μ Dnext c ≤
      expectedTotalCacheHitRate μ Dnext (onlineCachingStep hM Dobs β R hd nMax LBS) :=
  onlineCachingStep_optimal_expectedTotalCacheHitRate μ hM Dobs β R hd nMax LBS Dnext hL hMeas
    hNonneg hCal fun b ↦ (hc b).toIsFractionalCachePlacement

end OnlineCachingPipeline

/-! ### Joint Fourth-Order Intended-Domain Non-Vacuity Witness -/

section JointWitness

/-- Concrete fourth-order multi-cell joint witness (`F = 2`, `nBS = 2`, `τ = 4`, `M = 2`,
`LBS = 1`, `d = 1`, `R = 1`, `β = 1`) satisfying every system-model, completion, prediction, and
caching optimality hypothesis simultaneously: `tcaCompleteRequestTensor` achieves exact recovery
(`RSE = 0 < 1`), `LP` strictly outperforms `MP` (`0 < 1`), and `onlineCachingStep` outputs a valid
binary placement attaining cache hit rate `1` on the periodic continuation slot. -/
theorem exists_fourthOrder_onlineCaching_jointWitness :
    let hM : 2 < 4 := by decide
    let hd : 1 ≤ 4 := by decide
    ∃ D : RequestTensor 2 2 4,
      IsNonnegRequestTensor D ∧
      (∀ b : Fin 2, ∀ j : Fin 4, 0 < totalBSDemand (requestTensorSlice D j) b) ∧
      tcaCompleteRequestTensor D 1 1 hd 1 = D ∧
      relativeSquareError (observedIndicatorTensor (requestOrderTensorEquiv 2 2 4 D))
        (requestOrderTensorEquiv 2 2 4 D)
        (tcaTensor hd (tcaRun hd (observedIndicatorTensor (requestOrderTensorEquiv 2 2 4 D))
          (requestOrderTensorEquiv 2 2 4 D) 1 1 1)) = 0 ∧
      (∀ b : Fin 2,
        linearPredictionLSObjective hM
          (fun f j ↦ normalizedRequest (tcaCompleteRequestTensor D 1 1 hd 1) f b j)
          (linearPredictionCoeffs hM (tcaCompleteRequestTensor D 1 1 hd 1) b) = 0 ∧
        linearPredictionLSObjective hM
          (fun f j ↦ normalizedRequest (tcaCompleteRequestTensor D 1 1 hd 1) f b j)
          (meanPredictionCoeffs 2) = 1) ∧
      (∀ b : Fin 2,
        IsBinaryCachePlacement 1 (onlineCachingStep hM D 1 1 hd 1 1 b) ∧
        cacheHitRate (requestTensorSlice D ⟨0, by decide⟩) b
          (onlineCachingStep hM D 1 1 hd 1 1 b) = 1) := by
  dsimp only
  let hM : 2 < 4 := by decide
  let hd : 1 ≤ 4 := by decide
  let D : RequestTensor 2 2 4 :=
    fun i f _ j ↦ if i = 0 ∧ ((j.1 % 2 = 0 ∧ f = 0) ∨ (j.1 % 2 = 1 ∧ f = 1)) then 1 else 0
  let I : Fin 4 → ℕ := ![2, 2, 2, 4]
  let T : OrderTensor I := requestOrderTensorEquiv 2 2 4 D
  let mask : OrderTensor I := observedIndicatorTensor T
  have hNonneg : IsNonnegRequestTensor D := isNonnegRequestTensor_iff.mpr fun i f b j ↦ by
    dsimp [D]; split_ifs <;> norm_num
  have hTot : ∀ b : Fin 2, ∀ j : Fin 4, totalBSDemand (requestTensorSlice D j) b = 1 :=
    fun b j ↦ by
      rw [totalBSDemand_apply]; simp only [requestTensorSlice_apply, Fin.sum_univ_two]
      fin_cases j <;> norm_num [D]
  have hNorm : ∀ b f : Fin 2, ∀ j : Fin 4, normalizedRequest D f b j =
      if (j.1 % 2 = 0 ∧ f = 0) ∨ (j.1 % 2 = 1 ∧ f = 1) then 1 else 0 := fun b f j ↦ by
    rw [normalizedRequest_apply, hTot b j, div_one, recommendedFileDemand_apply]
    simp only [requestTensorSlice_apply, Fin.sum_univ_two]; fin_cases f <;> fin_cases j <;>
      norm_num [D]
  have hTnormSq : Matrix.frobeniusInner T T = 8 := by
    let e4 : TensorIndex I ≃ Fin 2 × Fin 2 × Fin 2 × Fin 4 :=
      { toFun := fun idx ↦ (idx 0, idx 1, idx 2, idx 3)
        invFun := fun p ↦
          Fin.cons p.1 (Fin.cons p.2.1 (Fin.cons p.2.2.1 (Fin.cons p.2.2.2 finZeroElim)))
        left_inv := fun idx ↦ funext fun k ↦ by fin_cases k <;> rfl
        right_inv := fun ⟨_, _, _, _⟩ ↦ rfl }
    rw [Matrix.frobeniusInner_def]
    have hEq := Fintype.sum_equiv e4 (fun idx ↦ T idx * T idx)
      (fun p ↦ D p.1 p.2.1 p.2.2.1 p.2.2.2 ^ 2)
      (fun idx ↦ by
        dsimp [e4, T]
        simp only [requestOrderTensorEquiv_apply, requestToOrderTensor_apply, sq])
    rw [hEq]
    simp_rw [Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, Fin.sum_univ_four]
    norm_num [D]
  have hG0 : unfoldMaxSingularValue hd (-T) 0 = Real.sqrt 8 := by
    let A0 := circularUnfold hd (0 : Fin 4) (-T)
    have hIpos : ∀ m : Fin 4, 0 < I m := fun m ↦ by fin_cases m <;> decide
    let idx0 : TensorIndex I := fun m ↦ ⟨0, hIpos m⟩
    let r0 : Fin (circularRowDim I (0 : Fin 4) hd) := (circularFlatIndexEquiv I 0 hd idx0).1
    have hrow0 : ∀ r c, r ≠ r0 → A0 r c = 0 := by
      intro r c hr
      dsimp only [A0]
      rw [circularUnfold_apply]
      set idx := (circularFlatIndexEquiv I 0 hd).symm (r, c)
      by_cases h0 : idx 0 = idx0 0
      · exfalso; apply hr; dsimp only [r0]
        rw [show r = (circularFlatIndexEquiv I 0 hd idx).1 by simp [idx]]
        simp only [circularFlatIndexEquiv_apply]; congr 1; funext m
        rw [Subsingleton.elim m (Fin.last 0), circularTupleEquiv_fst_apply,
          circularTupleEquiv_fst_apply, circularRowMode_last (d' := 0) (0 : Fin 4) hd]
        exact h0
      · have h0' : idx 0 ≠ (0 : Fin 2) := h0
        dsimp only [T]
        rw [Pi.neg_apply, requestOrderTensorEquiv_apply, requestToOrderTensor_apply]
        dsimp only [D]
        split_ifs with hD
        · exact absurd hD.1 h0'
        · norm_num
    have hA0sum : (∑ r, ∑ c, A0 r c ^ 2) = 8 := by
      simp_rw [sq]
      dsimp only [A0]
      rw [← Matrix.frobeniusBilin_apply, frobeniusBilin_self_circularUnfold,
        Matrix.frobeniusNorm_neg, Matrix.sq_frobeniusNorm, hTnormSq]
    have hrowSum : (∑ c, A0 r0 c ^ 2) = 8 := by
      rw [← hA0sum]; symm
      exact Finset.sum_eq_single r0 (fun r _ hr ↦ Finset.sum_eq_zero fun c _ ↦ by
        simp [hrow0 r c hr]) (fun h ↦ (h (Finset.mem_univ r0)).elim)
    apply le_antisymm
    · rw [unfoldMaxSingularValue_def, maxSingularValue_def, ← hA0sum]
      exact Matrix.l2_opNorm_le_sqrt_sum_sq_entries A0
    · rw [unfoldMaxSingularValue_def]
      let v : EuclideanSpace ℝ (Fin (circularColDim I (0 : Fin 4) hd)) :=
        WithLp.toLp 2 (fun c ↦ A0 r0 c)
      have hv : ‖v‖ = Real.sqrt 8 := by
        rw [← Real.sqrt_sq (norm_nonneg v), PiLp.norm_sq_eq_of_L2]
        simpa [v] using congrArg Real.sqrt hrowSum
      have hAv : (A0.toEuclideanLin v).ofLp r0 = 8 := by
        simp only [v, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
          WithLp.ofLp_toLp]
        simpa [sq] using hrowSum
      have hop : (8 : ℝ) ≤ maxSingularValue A0 * Real.sqrt 8 := by
        have h1 : (8 : ℝ) ≤ ‖A0.toEuclideanLin v‖ := by
          simpa [hAv] using PiLp.norm_apply_le (A0.toEuclideanLin v) r0
        rw [maxSingularValue_def, ← hv]
        exact h1.trans (A0.toEuclideanLin.toContinuousLinearMap.le_opNorm v)
      have hsq8 : (0 : ℝ) < Real.sqrt 8 := Real.sqrt_pos.mpr (by norm_num)
      change Real.sqrt 8 ≤ maxSingularValue A0
      nlinarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 8)]
  have htca : tcaTensor hd (tcaRun hd mask T 1 1 1) = T := by
    rw [tcaRun_succ, tcaRun_zero]
    have hAct : (tcaInit I hd).active.Nonempty := by rw [tcaInit_active]; exact Finset.univ_nonempty
    set G := completionGradient mask T (tcaTensor hd (tcaInit I hd))
    set kStar := tcaSelectMode hd (tcaInit I hd).active hAct G
    have hG : G = -T := by
      rw [show G = completionGradient mask T (tcaTensor hd (tcaInit I hd)) from rfl,
        completionGradient_def, tcaTensor_tcaInit, maskedTensor_zero, zero_sub]
      dsimp only [mask]
      rw [maskedTensor_observedIndicatorTensor_self]
    have hge2 : ∀ m : Fin 4, 2 ≤ I m := fun m ↦ by fin_cases m <;> decide
    have hRowGe2 : 2 ≤ circularRowDim I kStar hd := by
      rw [circularRowDim_def, Fin.prod_univ_one]
      exact hge2 (circularRowMode kStar hd 0)
    have hColGe2 : 2 ≤ circularColDim I kStar hd := by
      rw [circularColDim_def]
      let c0 : Fin (4 - 1) := ⟨0, by decide⟩
      calc 2 ≤ I (circularColMode kStar hd c0) := hge2 _
        _ ≤ ∏ c : Fin (4 - 1), I (circularColMode kStar hd c) :=
          Finset.single_le_prod (f := fun c ↦ I (circularColMode kStar hd c))
            (fun c _ ↦ by have := hge2 (circularColMode kStar hd c); omega) (Finset.mem_univ c0)
    have h0 : 0 < circularMinDim I kStar hd :=
      lt_of_lt_of_le (by decide) (le_min hRowGe2 hColGe2)
    have hr : availableModeRank I hd 1 (tcaInit I hd).factors.modeRank kStar = 1 := by
      rw [availableModeRank_apply, tcaInit_factors]
      simp only [zeroModeFactorFamily_modeRank, Nat.sub_zero, Finset.sum_const_zero]
      omega
    have hr0 : 0 < availableModeRank I hd 1 (tcaInit I hd).factors.modeRank kStar := by
      rw [hr]; exact zero_lt_one
    rw [tcaStep_of_pos hd mask T 1 1 hAct hr0]
    set Dtilde := Matrix.canonicalThinSVD (circularUnfold hd kStar G)
    set hrle := availableModeRank_le_min_dim I hd 1 (tcaInit I hd).factors.modeRank kStar
    have hD := Matrix.isOrderedThinSVD_canonicalThinSVD (circularUnfold hd kStar G)
    have hC := (Matrix.CompactSVD.isOrderedThinSVD_iff _ _).mp hD
    have hFrobG : (∑ r, ∑ c, (circularUnfold hd kStar G) r c ^ 2) = 8 := by
      simp_rw [sq]; rw [← Matrix.frobeniusBilin_apply, frobeniusBilin_self_circularUnfold,
        hG, Matrix.frobeniusNorm_neg, Matrix.sq_frobeniusNorm, hTnormSq]
    have hmax : maxSingularValue (circularUnfold hd kStar G) = Real.sqrt 8 := by
      apply le_antisymm
      · rw [maxSingularValue_def, ← hFrobG]; exact Matrix.l2_opNorm_le_sqrt_sum_sq_entries _
      · have hkmax := ((isMaxSingularValueMode_iff hd (tcaInit I hd).active G kStar).mp
          (isMaxSingularValueMode_tcaSelectMode hd (tcaInit I hd).active hAct G)).2
          0 (by rw [tcaInit_active]; exact Finset.mem_univ 0)
        rw [unfoldMaxSingularValue_def hd G kStar, unfoldMaxSingularValue_def hd G 0] at hkmax
        have hG0' : maxSingularValue (circularUnfold hd 0 G) = Real.sqrt 8 := by
          rw [hG, ← unfoldMaxSingularValue_def, hG0]
        rw [hG0'] at hkmax
        exact hkmax
    have hs0 : Dtilde.s ⟨0, h0⟩ = Real.sqrt 8 :=
      (maxSingularValue_eq_of_isOrderedThinSVD hD h0).symm.trans hmax
    have hsumSq : (∑ l : Fin (circularMinDim I kStar hd), Dtilde.s l ^ 2) = 8 := by
      rw [hC.1.sum_sq_eq_sum_sq_entries, hFrobG]
    have hrest0 : ∀ l : Fin (circularMinDim I kStar hd), l ≠ ⟨0, h0⟩ → Dtilde.s l = 0 := by
      intro l hl
      have hpair : Dtilde.s ⟨0, h0⟩ ^ 2 + Dtilde.s l ^ 2 ≤
          ∑ j : Fin (circularMinDim I kStar hd), Dtilde.s j ^ 2 := by
        rw [← Finset.sum_pair (f := fun j : Fin (circularMinDim I kStar hd) ↦ Dtilde.s j ^ 2)
          hl.symm]
        exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
      rw [hs0, Real.sq_sqrt (by norm_num), hsumSq] at hpair
      nlinarith [sq_nonneg (Dtilde.s l)]
    have hsing : truncatedSingularSum Dtilde hrle = Real.sqrt 8 := by
      rw [truncatedSingularSum_def]
      have h1 : ∀ l : Fin (availableModeRank I hd 1 (tcaInit I hd).factors.modeRank kStar),
          l = ⟨0, hr0⟩ := fun l ↦ Fin.ext (by rw [hr] at l; omega)
      rw [Finset.sum_eq_single ⟨0, hr0⟩ (fun l _ hl ↦ (hl (h1 l)).elim)
        (fun h ↦ (h (Finset.mem_univ _)).elim)]
      exact hs0
    have heval : (truncatedSVD Dtilde hrle).eval = circularUnfold hd kStar G := by
      ext r c
      rw [Matrix.CompactSVD.eval_apply]
      have h1 : ∀ l : Fin (availableModeRank I hd 1 (tcaInit I hd).factors.modeRank kStar),
          l = ⟨0, hr0⟩ := fun l ↦ Fin.ext (by rw [hr] at l; omega)
      rw [Finset.sum_eq_single ⟨0, hr0⟩ (fun l _ hl ↦ (hl (h1 l)).elim)
        (fun h ↦ (h (Finset.mem_univ _)).elim)]
      have hDeval :
          Dtilde.eval r c = Dtilde.U r ⟨0, h0⟩ * Dtilde.s ⟨0, h0⟩ * Dtilde.V c ⟨0, h0⟩ := by
        rw [Matrix.CompactSVD.eval_apply]
        exact Finset.sum_eq_single (⟨0, h0⟩ : Fin (circularMinDim I kStar hd))
          (fun l _ hl ↦ by simp only [hrest0 l hl, mul_zero, zero_mul])
          (fun h ↦ (h (Finset.mem_univ _)).elim)
      have hidx0 : Fin.castLE hrle ⟨0, hr0⟩ = ⟨0, h0⟩ := rfl
      rw [← hC.1.2.2.2] at hDeval
      simp only [truncatedSVD_U, truncatedSVD_s, truncatedSVD_V, Matrix.submatrix_apply, id_eq,
        hidx0]
      exact hDeval.symm
    have hdir : multiRankFWDirection hd kStar 1 Dtilde hrle = (1 / Real.sqrt 8) • (-T) := by
      rw [multiRankFWDirection_def, multiRankFWMatrix_def, hsing, heval, ← hG,
        circularFold_smul, circularFold_circularUnfold]
    have hquadA : lineSearchQuadA mask (multiRankFWDirection hd kStar 1 Dtilde hrle) = 1 := by
      rw [hdir, lineSearchQuadA_smul, lineSearchQuadA_def, maskedTensor_neg,
        Matrix.frobeniusNorm_neg]
      dsimp only [mask]
      rw [maskedTensor_observedIndicatorTensor_self, Matrix.sq_frobeniusNorm, hTnormSq,
        one_div, inv_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    have hquadB : lineSearchQuadB mask T (tcaTensor hd (tcaInit I hd))
        (multiRankFWDirection hd kStar 1 Dtilde hrle) = Real.sqrt 8 := by
      rw [hdir, lineSearchQuadB_smul, lineSearchQuadB_def, completionGradient_def,
        tcaTensor_tcaInit, maskedTensor_zero, zero_sub, maskedTensor_neg]
      dsimp only [mask]
      rw [maskedTensor_observedIndicatorTensor_self, Matrix.frobeniusInner_neg_left,
        Matrix.frobeniusInner_neg_right, neg_neg, hTnormSq]
      have hsq : Real.sqrt 8 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp [hsq]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8)]
    have hstep : exactLineSearchStep mask T (tcaTensor hd (tcaInit I hd))
        (multiRankFWDirection hd kStar 1 Dtilde hrle) = Real.sqrt 8 := by
      rw [exactLineSearchStep_def, hquadB, hquadA, div_one, max_eq_left (Real.sqrt_nonneg _)]
    rw [tcaTensor_def, evalModeFactorFamily_updateModeFactorFamily, ← tcaTensor_def]
    change tcaTensor hd (tcaInit I hd) -
        exactLineSearchStep mask T (tcaTensor hd (tcaInit I hd))
          (multiRankFWDirection hd kStar 1 Dtilde hrle) •
          multiRankFWDirection hd kStar 1 Dtilde hrle = T
    rw [hstep, hdir, tcaTensor_tcaInit, zero_sub, smul_neg, smul_neg, neg_neg, smul_smul,
      mul_one_div_cancel (Real.sqrt_pos.mpr (by norm_num)).ne', one_smul]
  have hcomp : tcaCompleteRequestTensor D 1 1 hd 1 = D := by
    rw [tcaCompleteRequestTensor_def]; dsimp only
    change (requestOrderTensorEquiv 2 2 4).symm (tcaTensor hd (tcaRun hd mask T 1 1 1)) = D
    rw [htca]; exact (requestOrderTensorEquiv 2 2 4).left_inv D
  have hOptB : ∀ b : Fin 2,
      IsLinearPredictionMinimizer hM (fun f j ↦ normalizedRequest D f b j)
          (extractPredictionLags hM.le D b) (linearPredictionCoeffs hM D b) ∧
        linearPredictionLSObjective hM (fun f j ↦ normalizedRequest D f b j)
          (linearPredictionCoeffs hM D b) = 0 := by
    intro b
    let cStar : Fin 2 → ℝ := ![0, 1]
    have hcSimp : cStar ∈ Set.range (fun t : Convexity.StdSimplex ℝ (Fin 2) ↦ ⇑t.weights) :=
      Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mpr
        ⟨fun m ↦ by fin_cases m <;> norm_num [cStar], by simp [Fin.sum_univ_two, cStar]⟩
    have hcFeas := isLinearPredictionFeasible_of_mem_stdSimplex
      (extractPredictionLags_mem_stdSimplex hM.le hNonneg b
        fun m ↦ by rw [hTot]; exact zero_lt_one) hcSimp
    have hc0 : linearPredictionLSObjective hM (fun f j ↦ normalizedRequest D f b j) cStar = 0 := by
      rw [linearPredictionLSObjective_apply]
      change (∑ f : Fin 2, ∑ j : Fin 2, (normalizedRequest D f b (lagTargetIndex hM j) -
        ∑ m : Fin 2, normalizedRequest D f b (lagRegressorIndex hM j m) * cStar m) ^ 2) = 0
      simp only [hNorm b, Fin.sum_univ_two, lagTargetIndex_val, lagRegressorIndex_val, cStar]
      norm_num
    have hcMin : IsLinearPredictionMinimizer hM (fun f j ↦ normalizedRequest D f b j)
        (extractPredictionLags hM.le D b) cStar :=
      isLinearPredictionMinimizer_iff.mpr
        ⟨hcFeas, fun c' _ ↦ hc0.symm ▸ linearPredictionLSObjective_nonneg hM _ c'⟩
    have hOpt := (linearPredictionOperator_optimal_of_exists_minimizer hM D b ⟨cStar, hcMin⟩).1
    have hle := (isLinearPredictionMinimizer_iff.mp hOpt).2 cStar hcFeas
    exact ⟨hOpt, le_antisymm (hc0 ▸ hle) (linearPredictionLSObjective_nonneg hM _ _)⟩
  refine ⟨D, hNonneg, fun b j ↦ by rw [hTot b j]; exact zero_lt_one, hcomp, ?_, ?_, ?_⟩
  · change relativeSquareError mask T (tcaTensor hd (tcaRun hd mask T 1 1 1)) = 0
    rw [htca, relativeSquareError_self]
  · intro b
    have hMean : linearPredictionLSObjective hM (fun f j ↦ normalizedRequest D f b j)
        (meanPredictionCoeffs 2) = 1 := by
      rw [linearPredictionLSObjective_apply]
      change (∑ f : Fin 2, ∑ j : Fin 2, (normalizedRequest D f b (lagTargetIndex hM j) -
        ∑ m : Fin 2, normalizedRequest D f b (lagRegressorIndex hM j m) *
          meanPredictionCoeffs 2 m) ^ 2) = 1
      simp only [hNorm b, Fin.sum_univ_two, lagTargetIndex_val, lagRegressorIndex_val,
        meanPredictionCoeffs_apply]; norm_num
    rw [hcomp]
    exact ⟨(hOptB b).2, hMean⟩
  · intro b
    refine ⟨isBinaryCachePlacement_onlineCachingStep hM D 1 1 hd 1 1 (by decide) b, ?_⟩
    have hpred : ∀ f : Fin 2, onlinePredictedDemand hM D 1 1 hd 1 b f =
        if f = 0 then 1 else 0 := by
      have hObj0 := (hOptB b).2
      have hcoeff0 : linearPredictionCoeffs hM D b 0 = 0 := by
        rw [linearPredictionLSObjective_apply] at hObj0
        have hterm : (normalizedRequest D 0 b (lagTargetIndex hM 0) -
            ∑ m : Fin 2, normalizedRequest D 0 b (lagRegressorIndex hM 0 m) *
              linearPredictionCoeffs hM D b m) ^ 2 = 0 := by
          have hle : (normalizedRequest D 0 b (lagTargetIndex hM 0) -
              ∑ m : Fin 2, normalizedRequest D 0 b (lagRegressorIndex hM 0 m) *
                linearPredictionCoeffs hM D b m) ^ 2 ≤
              ∑ f : Fin 2, ∑ j : Fin 2, (normalizedRequest D f b (lagTargetIndex hM j) -
                ∑ m : Fin 2, normalizedRequest D f b (lagRegressorIndex hM j m) *
                  linearPredictionCoeffs hM D b m) ^ 2 := by
            have hin : (normalizedRequest D 0 b (lagTargetIndex hM 0) -
                ∑ m : Fin 2, normalizedRequest D 0 b (lagRegressorIndex hM 0 m) *
                  linearPredictionCoeffs hM D b m) ^ 2 ≤
                ∑ j : Fin 2, (normalizedRequest D 0 b (lagTargetIndex hM j) -
                  ∑ m : Fin 2, normalizedRequest D 0 b (lagRegressorIndex hM j m) *
                    linearPredictionCoeffs hM D b m) ^ 2 :=
              Finset.single_le_sum (f := fun j : Fin 2 ↦
                (normalizedRequest D 0 b (lagTargetIndex hM j) -
                  ∑ m : Fin 2, normalizedRequest D 0 b (lagRegressorIndex hM j m) *
                    linearPredictionCoeffs hM D b m) ^ 2)
                (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (0 : Fin 2))
            exact hin.trans (Finset.single_le_sum (f := fun f : Fin 2 ↦
              ∑ j : Fin 2, (normalizedRequest D f b (lagTargetIndex hM j) -
                ∑ m : Fin 2, normalizedRequest D f b (lagRegressorIndex hM j m) *
                  linearPredictionCoeffs hM D b m) ^ 2)
              (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (0 : Fin 2)))
          linarith [sq_nonneg (normalizedRequest D 0 b (lagTargetIndex hM 0) -
            ∑ m : Fin 2, normalizedRequest D 0 b (lagRegressorIndex hM 0 m) *
              linearPredictionCoeffs hM D b m)]
        simp only [hNorm b, Fin.sum_univ_two, lagTargetIndex_val, lagRegressorIndex_val] at hterm
        norm_num at hterm
        exact hterm
      have hcoeff1 : linearPredictionCoeffs hM D b 1 = 1 := by
        have hsum1 :=
          (isLinearPredictionFeasible_iff.mp (isLinearPredictionMinimizer_iff.mp (hOptB b).1).1).2
        simp only [linearPredictionEstimate_apply, extractPredictionLags_apply, hNorm b,
          Fin.sum_univ_two, predictionLagIndex_val] at hsum1
        norm_num [hcoeff0] at hsum1
        exact hsum1
      intro f
      rw [onlinePredictedDemand_apply, hcomp, linearPredictionOperator_apply,
        linearPredictionEstimate_apply, Fin.sum_univ_two]
      simp only [extractPredictionLags_apply, predictionLagIndex_val, hNorm b, hcoeff0, hcoeff1]
      fin_cases f <;> norm_num
    have htop := isTopKSubset_iff.mp
      (isTopKSubset_mpcTopKSubset (onlinePredictedDemand hM D 1 1 hd 1 b) (by decide : 1 ≤ 2))
    have hc0 : onlineCachingStep hM D 1 1 hd 1 1 b 0 = 1 := by
      have hmem0 : (0 : Fin 2) ∈ mpcTopKSubset 1 (onlinePredictedDemand hM D 1 1 hd 1 b) := by
        by_contra hnot
        obtain ⟨g, hg⟩ := Finset.card_pos.mp (by rw [htop.1]; exact zero_lt_one)
        have hg1 : g = 1 := by fin_cases g <;> [exact absurd hg hnot; rfl]
        subst hg1
        have hle := htop.2 1 hg 0 hnot
        rw [hpred 0, hpred 1] at hle
        norm_num at hle
      rw [onlineCachingStep_apply, multiBSMpcPlacement_apply, mpcCachePlacement_apply]
      change (if (0 : Fin 2) ∈ mpcTopKSubset 1 (onlinePredictedDemand hM D 1 1 hd 1 b) then
        (1 : ℝ) else 0) = 1
      simp only [hmem0, ↓reduceIte]
    rw [cacheHitRate_apply, ← totalBSDemand_apply, hTot b ⟨0, by decide⟩, div_one]
    simp only [requestTensorSlice_apply, Fin.sum_univ_two, hc0]
    norm_num [D]

end JointWitness

end Papers.arxiv_2101_12146
