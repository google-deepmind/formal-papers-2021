module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Paulo da Costa, Peter Verleijsdonk, Simon Voorberg, Alp Akcay, Stella Kapodistria,
Willem van Jaarsveld, and Yingqian Zhang, "Policies for the Dynamic Traveling Maintainer Problem
with Alerts", arXiv:2105.15119 (v1, dated 2021-05-31),
https://arxiv.org/abs/2105.15119. Original paper copyright (c) 2021 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import PaperLib.Optimization.FirstOrder.Adam
public import PaperLib.Statistics.Robust.QuantileHuber
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2105_15119.Model
public import Papers.arxiv_2105_15119.Trajectory

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Data.Matrix.Mul
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Distributional Reinforcement Learning ($n$QR-DDQN), Quantile Losses, and Neural Architecture

Formalization of the deep reinforcement learning formulation for the Dynamic Traveling Maintainer
Problem with Alerts under standard Lean axioms:
1. **Return random variable, truncated $n$-step costs, and state-action value**:
   `truncatedDiscountedCost`, `discountedReturnFrom`, `discountedReturnFrom_eq_truncated_add`,
   `stateActionValue`, `discountedPolicyCost_eq_integral_stateActionValue`, and
   `stateActionValue_eq_stepCost_add`.
2. **Double DQN loss and admissible greedy selection**: `ddqnLoss`, `ddqnGreedyAction`, and the
   reachable two-asset transition witness `ddqn_literal_inadmissible_witness`.
3. **Quantile distributions, $n$QR-DDQN objective, and optimality**: `quantileReturnPMF`,
   `quantileMeanValue`, `argmin_sum_iff_argmin_quantileMeanValue`, `qrStepLoss`, `qrPinballLoss`,
   `nqrddqnLoss`, `hasDerivAt_qrStepLoss_coord`, `nqrddqnCoordGrad`,
   `hasDerivAt_nqrddqnLoss_coord`, `convexOn_qrStepLoss`, `tendsto_qrStepLoss_div_kappa`,
   `isMinOn_qrStepLoss_pinball_at_quantiles`, `quantileW1Dist`, and
   `quantileW1Dist_bellmanTarget_le`.
4. **Feedforward neural architecture, Adam optimization, and $n$QR-DDQN algorithm**: injective
   feature map `encodeObsState` into $\mathbb{R}^{3M+2}$, `HiddenLayers`, `FeedforwardNet`, and
   `fourLayerQuantileNet` built on `NeuralNetwork.AffineLayer` and `NeuralNetwork.relu`,
   `epsGreedyActionPMF`, `epsGreedyPolicy`, `epsGreedyPolicy_isAllowedAt_L0`, `nStepTarget`,
   `dqnAdamConfig`, `nqrddqnAdamUpdate`, `abs_nqrddqnAdamUpdate_params_sub_lt`,
   `nqrddqnQuantileAdamUpdate`, `shouldSyncTargetNet`, and `syncTargetParams`.

## Source correspondence & errata

- `solutions.tex` (`arXiv:2105.15119v2`): ``,
  ``, ``, ``
  (`nqrddqnLoss`, `nqrddqnCoordGrad`, `hasDerivAt_nqrddqnLoss_coord`), ``,
  `` (`NeuralNetwork.AffineLayer`, `NeuralNetwork.relu`, `fourLayerQuantileNet`,
  `dqnAdamConfig`, `nqrddqnAdamUpdate`). On line 76, the displayed DDQN loss writes
  $\arg\min_{u'} q_w(o_t, u')$ inside $q_{\bar{w}}(o_{t+1}, \cdot)$ at $o_t$ rather than $o_{t+1}$
  (contrast line 110 and Algorithm 3 line 113); see `ddqn_literal_inadmissible_witness`.
- `appendix.tex`: ``, ``
  (`nStepTarget`, `nqrddqnAdamUpdate`, `shouldSyncTargetNet`, `syncTargetParams`),
  ``, `` (`dqnAdamConfig_hyper_isAdmissible`).
-/

public section
noncomputable section

open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2105_15119

open PaperLib ProbabilityTheory MeasureTheory Filter Topology

private lemma integrable_of_meas_bound {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] (f : α → ℝ) (hf : Measurable f) (B : ℝ) (hB : ∀ a, |f a| ≤ B) :
    Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable B
    (Filter.Eventually.of_forall fun a ↦ by rw [Real.norm_eq_abs]; exact hB a)

/-! ### Subsection 1: Truncated $n$-step costs, return random variable, and state-action value -/

/-- Truncated $n$-step future discounted cost $\sum_{k=0}^{n-1} \gamma^k c_{t+k}$. -/
def truncatedDiscountedCost (γ : ℝ) (c : ℕ → ℝ) (t n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, γ ^ k * c (t + k)
lemma truncatedDiscountedCost_def (γ : ℝ) (c : ℕ → ℝ) (t n : ℕ) :
    truncatedDiscountedCost γ c t n = ∑ k ∈ Finset.range n, γ ^ k * c (t + k) := by rfl
@[simp, grind =] lemma truncatedDiscountedCost_zero (γ : ℝ) (c : ℕ → ℝ) (t : ℕ) :
    truncatedDiscountedCost γ c t 0 = 0 := by simp [truncatedDiscountedCost_def]
@[simp, grind =] lemma truncatedDiscountedCost_one (γ : ℝ) (c : ℕ → ℝ) (t : ℕ) :
    truncatedDiscountedCost γ c t 1 = c t := by simp [truncatedDiscountedCost_def]
lemma truncatedDiscountedCost_succ (γ : ℝ) (c : ℕ → ℝ) (t n : ℕ) :
    truncatedDiscountedCost γ c t (n + 1) =
      truncatedDiscountedCost γ c t n + γ ^ n * c (t + n) := by
  simp [truncatedDiscountedCost_def, Finset.sum_range_succ]

/-- Infinite-horizon discounted return $\sum_{k=0}^\infty \gamma^k c_{t+k}$ from time $t$. -/
def discountedReturnFrom (γ : ℝ) (c : ℕ → ℝ) (t : ℕ) : ℝ := ∑' k : ℕ, γ ^ k * c (t + k)
lemma discountedReturnFrom_def (γ : ℝ) (c : ℕ → ℝ) (t : ℕ) :
    discountedReturnFrom γ c t = ∑' k : ℕ, γ ^ k * c (t + k) := by rfl

theorem discountedReturnFrom_eq_truncated_add (γ : ℝ) (c : ℕ → ℝ) (t : ℕ)
    (hc : Summable fun k : ℕ ↦ γ ^ k * c (t + k)) (n : ℕ) :
    discountedReturnFrom γ c t =
      truncatedDiscountedCost γ c t n + γ ^ n * discountedReturnFrom γ c (t + n) := by
  rw [discountedReturnFrom_def, truncatedDiscountedCost_def, discountedReturnFrom_def,
    ← hc.sum_add_tsum_nat_add n]
  congr 1; rw [← tsum_mul_left]; refine tsum_congr fun k ↦ ?_
  rw [pow_add, show t + (k + n) = t + n + k by omega]; ring

section TrajectoryReturns
variable {M : ℕ} (net : MaintenanceNetwork M) {γ : ℝ}

@[simp] theorem obsStepCost_toObsState_eq_stepCost (s : NetworkState net) (u : MaintAction M) :
    obsStepCost net s.toObsState u = stepCost net s.hidden u := by
  exact obsStepCost_eq_stepCost net u (fun _ ↦ rfl) rfl
theorem summable_trajDiscountedReturnFrom (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (ω : ℕ → NetworkState net × MaintAction M) (t : ℕ) :
    Summable fun k : ℕ ↦ γ ^ k * stepCost net (ω (t + k)).1.hidden (ω (t + k)).2 := by
  exact summable_discountedPathCost net hγ0 hγ1 fun k ↦ ω (t + k)
theorem discountedReturnFrom_traj_nonneg (hγ0 : 0 ≤ γ)
    (ω : ℕ → NetworkState net × MaintAction M) (t : ℕ) :
    0 ≤ discountedReturnFrom γ (fun r ↦ stepCost net (ω r).1.hidden (ω r).2) t := by
  exact tsum_nonneg fun k ↦ mul_nonneg (pow_nonneg hγ0 k) (stepCost_nonneg net _ _)
theorem discountedReturnFrom_traj_le_bound (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (ω : ℕ → NetworkState net × MaintAction M) (t : ℕ) :
    discountedReturnFrom γ (fun r ↦ stepCost net (ω r).1.hidden (ω r).2) t ≤
      networkCostBound net / (1 - γ) := by
  exact discountedPathCost_le_bound net hγ0 hγ1 fun k ↦ ω (t + k)
@[simp] theorem discountedReturnFrom_traj_zero_eq_discountedPathCost (γ : ℝ)
    (ω : ℕ → NetworkState net × MaintAction M) :
    discountedReturnFrom γ (fun r ↦ stepCost net (ω r).1.hidden (ω r).2) 0 =
      discountedPathCost net γ ω := by simp [discountedReturnFrom_def, discountedPathCost_def]
theorem truncatedDiscountedCost_traj_zero_eq_finiteHorizonPathCost (γ : ℝ)
    (ω : ℕ → NetworkState net × MaintAction M) (T : ℕ) :
    truncatedDiscountedCost γ (fun r ↦ stepCost net (ω r).1.hidden (ω r).2) 0 (T + 1) =
      finiteHorizonPathCost net γ T ω := by
  simp [truncatedDiscountedCost_def, finiteHorizonPathCost_def]
theorem discountedReturnFrom_traj_eq_truncated_add (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (ω : ℕ → NetworkState net × MaintAction M) (t n : ℕ) :
    discountedReturnFrom γ (fun r ↦ stepCost net (ω r).1.hidden (ω r).2) t =
      truncatedDiscountedCost γ (fun r ↦ stepCost net (ω r).1.hidden (ω r).2) t n +
        γ ^ n * discountedReturnFrom γ (fun r ↦ stepCost net (ω r).1.hidden (ω r).2) (t + n) := by
  exact discountedReturnFrom_eq_truncated_add γ (fun r ↦ stepCost net (ω r).1.hidden (ω r).2) t
    (summable_trajDiscountedReturnFrom net hγ0 hγ1 ω t) n
end TrajectoryReturns

/-- Modified history policy forcing `u₀` at $t = 0$ and following `π` from $t = 1$ onward. -/
def HistoryPolicy.forceFirstAction {M : ℕ} {net : MaintenanceNetwork M} (π : HistoryPolicy net)
    (u₀ : MaintAction M) : HistoryPolicy net where
  choose | 0, _, _ => PMF.pure u₀ | t + 1, hs, as => π.choose (t + 1) hs as
@[simp] lemma HistoryPolicy.forceFirstAction_choose_zero {M : ℕ} {net : MaintenanceNetwork M}
    (π : HistoryPolicy net) (u₀ : MaintAction M) (hs : Fin 1 → NetworkState net)
    (as : Fin 0 → MaintAction M) : (π.forceFirstAction u₀).choose 0 hs as = PMF.pure u₀ := by rfl
@[simp] lemma HistoryPolicy.forceFirstAction_choose_succ {M : ℕ} {net : MaintenanceNetwork M}
    (π : HistoryPolicy net) (u₀ : MaintAction M) (t : ℕ) (hs : Fin (t + 2) → NetworkState net)
    (as : Fin (t + 1) → MaintAction M) :
    (π.forceFirstAction u₀).choose (t + 1) hs as = π.choose (t + 1) hs as := by rfl

/-- One-step shifted history policy conditioned on initial state-action pair `(s₀, u₀)`. -/
def HistoryPolicy.shift {M : ℕ} {net : MaintenanceNetwork M} (π : HistoryPolicy net)
    (s₀ : NetworkState net) (u₀ : MaintAction M) : HistoryPolicy net where
  choose t hs as := π.choose (t + 1) (Fin.cons s₀ hs) (Fin.cons u₀ as)
@[simp] lemma HistoryPolicy.shift_choose {M : ℕ} {net : MaintenanceNetwork M}
    (π : HistoryPolicy net) (s₀ : NetworkState net) (u₀ : MaintAction M) (t : ℕ)
    (hs : Fin (t + 1) → NetworkState net) (as : Fin t → MaintAction M) :
    (π.shift s₀ u₀).choose t hs as = π.choose (t + 1) (Fin.cons s₀ hs) (Fin.cons u₀ as) := by rfl
@[simp] theorem HistoryPolicy.shift_stationaryObs {M : ℕ} {net : MaintenanceNetwork M}
    (d : ObsState M → PMF (MaintAction M)) (s₀ : NetworkState net) (u₀ : MaintAction M) :
    (HistoryPolicy.stationaryObs (net := net) d).shift s₀ u₀ = HistoryPolicy.stationaryObs d := by
  ext t hs as u; simp only [HistoryPolicy.shift_choose, HistoryPolicy.stationaryObs_choose]
  have hidx : (⟨t + 1, Nat.lt_succ_self (t + 1)⟩ : Fin (t + 2)) =
      (⟨t, Nat.lt_succ_self t⟩ : Fin (t + 1)).succ := rfl
  rw [hidx, Fin.cons_succ]

section StateActionValue
variable {M : ℕ} (net : MaintenanceNetwork M) (π : HistoryPolicy net)

/-- State-action value function $q^\pi(s_0, u_0)$ starting from `(s₀, u₀)` and following `π` from
step $1$ onward. -/
def stateActionValue (γ : ℝ) (s₀ : NetworkState net) (u₀ : MaintAction M) : ℝ :=
  discountedPolicyCost net (π.forceFirstAction u₀) γ s₀
lemma stateActionValue_def (γ : ℝ) (s₀ : NetworkState net) (u₀ : MaintAction M) :
    stateActionValue net π γ s₀ u₀ = discountedPolicyCost net (π.forceFirstAction u₀) γ s₀ := by
  rfl
theorem stateActionValue_nonneg {γ : ℝ} (hγ0 : 0 ≤ γ) (s₀ : NetworkState net)
    (u₀ : MaintAction M) : 0 ≤ stateActionValue net π γ s₀ u₀ := by
  exact discountedPolicyCost_nonneg net (π.forceFirstAction u₀) hγ0 s₀
theorem stateActionValue_le_bound {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (s₀ : NetworkState net)
    (u₀ : MaintAction M) : stateActionValue net π γ s₀ u₀ ≤ networkCostBound net / (1 - γ) := by
  exact discountedPolicyCost_le_bound net (π.forceFirstAction u₀) hγ0 hγ1 s₀

private lemma policyTrajKernel_forceFirstAction (u₀ : MaintAction M) :
    policyTrajKernel net (π.forceFirstAction u₀) = policyTrajKernel net π := by
  funext n; ext xs S hS; simp [policyTrajKernel_def]
private lemma policyTrajInitMeasure_forceFirstAction (s₀ : NetworkState net)
    (u₀ : MaintAction M) :
    policyTrajInitMeasure net (π.forceFirstAction u₀) s₀ = Measure.dirac (s₀, u₀) := by
  rw [policyTrajInitMeasure_def, HistoryPolicy.forceFirstAction_choose_zero, PMF.pure_map,
    PMF.toMeasure_pure]
private lemma ae_zero_forceFirstAction (s₀ : NetworkState net) (u₀ : MaintAction M) :
    ∀ᵐ ω ∂(policyTrajMeasure net (π.forceFirstAction u₀) s₀), ω 0 = (s₀, u₀) :=
  policyTrajMeasure_ae_zero net (π.forceFirstAction u₀) s₀ (fun x ↦ x = (s₀, u₀)) fun u hu ↦ by
    rw [HistoryPolicy.forceFirstAction_choose_zero, PMF.support_pure,
      Set.mem_singleton_iff] at hu; rw [hu]

private lemma trajMeasure_congr_kernel {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    (μ₀ : Measure (X 0)) {κ₁ κ₂ : (n : ℕ) → Kernel (Π i : Finset.Iic n, X i) (X (n + 1))}
    [∀ n, IsMarkovKernel (κ₁ n)] [∀ n, IsMarkovKernel (κ₂ n)] (hκ : κ₁ = κ₂) :
    Kernel.trajMeasure μ₀ κ₁ = Kernel.trajMeasure μ₀ κ₂ := by subst hκ; congr
private lemma integral_comp_kernel {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [IsProbabilityMeasure μ] (κ : Kernel α β) [IsMarkovKernel κ]
    {f : β → ℝ} (hf : Integrable f (κ ∘ₘ μ)) :
    ∫ b, f b ∂(κ ∘ₘ μ) = ∫ a, (∫ b, f b ∂(κ a)) ∂μ := by
  have h1 : κ ∘ₘ μ = (μ ⊗ₘ κ).map Prod.snd := by rw [← Measure.snd_compProd]; rfl
  have hf' : Integrable f ((μ ⊗ₘ κ).map Prod.snd) := h1 ▸ hf
  have hf'' : Integrable (fun p : α × β ↦ f p.2) (μ ⊗ₘ κ) := hf'.comp_measurable measurable_snd
  rw [h1, integral_map measurable_snd.aemeasurable hf'.aestronglyMeasurable,
    Measure.integral_compProd hf'']

theorem discountedPolicyCost_eq_integral_stateActionValue {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (s₀ : NetworkState net) :
    discountedPolicyCost net π γ s₀ =
      ∫ u₀, stateActionValue net π γ s₀ u₀ ∂(π.choose 0 (fun _ ↦ s₀) Fin.elim0).toMeasure ∧
    discountedPolicyCost net π γ s₀ = ∑ u₀ : MaintAction M,
      (π.choose 0 (fun _ ↦ s₀) Fin.elim0 u₀).toReal * stateActionValue net π γ s₀ u₀ := by
  let X0 := Π _ : Finset.Iic 0, NetworkState net × MaintAction M
  let e : NetworkState net × MaintAction M ≃ᵐ X0 :=
    (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 ↦ NetworkState net × MaintAction M)).symm
  let κtraj : Kernel X0 (ℕ → NetworkState net × MaintAction M) :=
    Kernel.traj (X := fun _ ↦ NetworkState net × MaintAction M) (policyTrajKernel net π) 0
  let p₀ := π.choose 0 (fun _ ↦ s₀) Fin.elim0
  have hsav : ∀ u₀, stateActionValue net π γ s₀ u₀ =
      ∫ ω, discountedPathCost net γ ω ∂(κtraj (e (s₀, u₀))) := fun u₀ ↦ by
    have hmeas_u : policyTrajMeasure net (π.forceFirstAction u₀) s₀ =
        κtraj ∘ₘ Measure.dirac (e (s₀, u₀)) := by
      rw [policyTrajMeasure_def,
        trajMeasure_congr_kernel _ (policyTrajKernel_forceFirstAction net π u₀),
        policyTrajInitMeasure_forceFirstAction, Kernel.trajMeasure, Measure.map_dirac' e.measurable]
    have hint_u : Integrable (discountedPathCost net γ) (κtraj ∘ₘ Measure.dirac (e (s₀, u₀))) := by
      rw [← hmeas_u]; exact integrable_discountedPathCost net (π.forceFirstAction u₀) hγ0 hγ1 s₀
    rw [stateActionValue_def, discountedPolicyCost_def, hmeas_u,
      integral_comp_kernel _ κtraj hint_u, integral_dirac]
  have hmap_init : (policyTrajInitMeasure net π s₀).map e =
      p₀.toMeasure.map (fun u₀ ↦ e (s₀, u₀)) := by
    rw [policyTrajInitMeasure_def,
      ← PMF.toMeasure_map (fun u₀ ↦ (s₀, u₀)) p₀ (measurable_of_countable _),
      Measure.map_map e.measurable (measurable_of_countable _)]; rfl
  have hmeas_pi : policyTrajMeasure net π s₀ =
      κtraj ∘ₘ (p₀.toMeasure.map (fun u₀ ↦ e (s₀, u₀))) := by
    rw [policyTrajMeasure_def, Kernel.trajMeasure, hmap_init]
  have hint_pi : Integrable (discountedPathCost net γ)
      (κtraj ∘ₘ (p₀.toMeasure.map (fun u₀ ↦ e (s₀, u₀)))) := by
    rw [← hmeas_pi]; exact integrable_discountedPathCost net π hγ0 hγ1 s₀
  have heq_int : discountedPolicyCost net π γ s₀ =
      ∫ u₀, stateActionValue net π γ s₀ u₀ ∂p₀.toMeasure := by
    rw [discountedPolicyCost_def, hmeas_pi, integral_comp_kernel _ κtraj hint_pi,
      integral_map (measurable_of_countable _).aemeasurable
        (measurable_of_countable _).aestronglyMeasurable]
    exact integral_congr_ae (Filter.Eventually.of_forall fun u₀ ↦ (hsav u₀).symm)
  exact ⟨heq_int, by rw [heq_int, PMF.integral_eq_sum]; simp [smul_eq_mul, p₀]⟩

private def prependIic {X : Type*} (x₀ : X) {T : ℕ} (z : Π _ : Finset.Iic T, X) :
    Π _ : Finset.Iic (T + 1), X := fun i ↦ if _ : i.1 = 0 then x₀
  else z ⟨i.1 - 1, Finset.mem_Iic.mpr (by have := Finset.mem_Iic.mp i.2; omega)⟩
private def snocIic {X : Type*} {T : ℕ} (z : Π _ : Finset.Iic T, X) (x : X) :
    Π _ : Finset.Iic (T + 1), X :=
  fun i ↦ if hi : i.1 ≤ T then z ⟨i.1, Finset.mem_Iic.mpr hi⟩ else x

private lemma policyTrajKernel_prependIic (s₀ : NetworkState net) (u₀ : MaintAction M) (T : ℕ)
    (z : Π _ : Finset.Iic T, NetworkState net × MaintAction M) :
    policyTrajKernel net π (T + 1) (prependIic (s₀, u₀) z) =
      policyTrajKernel net (π.shift s₀ u₀) T z := by
  rw [policyTrajKernel_def, policyTrajKernel_def]
  simp only [Kernel.ofFunOfCountable, Kernel.coe_mk]
  have hlast : prependIic (s₀, u₀) z ⟨T + 1, Finset.mem_Iic.mpr le_rfl⟩ =
      z ⟨T, Finset.mem_Iic.mpr le_rfl⟩ := by simp [prependIic]
  have hact : (fun i : Fin (T + 2) ↦
      (prependIic (s₀, u₀) z ⟨i.1, Finset.mem_Iic.mpr (Nat.lt_succ_iff.mp i.2)⟩).2) =
      Fin.cons u₀ (fun j : Fin (T + 1) ↦
        (z ⟨j.1, Finset.mem_Iic.mpr (Nat.lt_succ_iff.mp j.2)⟩).2) :=
    funext fun i ↦ Fin.cases (by simp [prependIic]) (fun _ ↦ by simp [prependIic]) i
  have hst : ∀ s' : NetworkState net,
      Fin.snoc (α := fun _ ↦ NetworkState net) (fun i : Fin (T + 2) ↦
        (prependIic (s₀, u₀) z ⟨i.1, Finset.mem_Iic.mpr (Nat.lt_succ_iff.mp i.2)⟩).1) s' =
      Fin.cons (α := fun _ ↦ NetworkState net) s₀
        (Fin.snoc (α := fun _ ↦ NetworkState net) (fun j : Fin (T + 1) ↦
          (z ⟨j.1, Finset.mem_Iic.mpr (Nat.lt_succ_iff.mp j.2)⟩).1) s') := fun s' ↦
    funext fun k ↦ Fin.cases
      (by change Fin.snoc (α := fun _ ↦ NetworkState net) _ s' (0 : Fin (T + 2)).castSucc = s₀
          rw [Fin.snoc_castSucc]; simp [prependIic])
      (fun m ↦ by
        rw [Fin.cons_succ]; refine Fin.lastCases ?_ ?_ m
        · change Fin.snoc (α := fun _ ↦ NetworkState net) _ s' (Fin.last (T + 2)) =
            Fin.snoc (α := fun _ ↦ NetworkState net) _ s' (Fin.last (T + 1))
          rw [Fin.snoc_last, Fin.snoc_last]
        · intro j; change Fin.snoc (α := fun _ ↦ NetworkState net) _ s' j.succ.castSucc =
            Fin.snoc (α := fun _ ↦ NetworkState net) _ s' j.castSucc
          rw [Fin.snoc_castSucc, Fin.snoc_castSucc]; simp [prependIic]) k
  rw [hlast]; congr 2 with s'; rw [hst s', hact, HistoryPolicy.shift_choose]

private lemma toMeasure_bind_eq_comp_countable {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [Countable α] [MeasurableSingletonClass α] (p : PMF α) (f : α → PMF β) :
    (p.bind f).toMeasure = (Kernel.ofFunOfCountable fun a ↦ (f a).toMeasure) ∘ₘ p.toMeasure := by
  ext S hS; rw [PMF.toMeasure_bind_apply p f S hS, Measure.bind_apply hS (Kernel.aemeasurable _),
    lintegral_countable']
  exact tsum_congr fun a ↦ by
    rw [Kernel.ofFunOfCountable, Kernel.coe_mk,
      PMF.toMeasure_apply_singleton p a (MeasurableSet.singleton a), mul_comm]

private lemma integral_trajMeasure_step (s : NetworkState net) (a : ℕ)
    (H : (Π _ : Finset.Iic a, NetworkState net × MaintAction M) ×
      (NetworkState net × MaintAction M) → ℝ) (B : ℝ) (hB : ∀ p, |H p| ≤ B) :
    ∫ ω, H (Preorder.frestrictLe a ω, ω (a + 1)) ∂(policyTrajMeasure net π s) =
      ∫ ω, (∫ x, H (Preorder.frestrictLe a ω, x)
        ∂(policyTrajKernel net π a (Preorder.frestrictLe a ω))) ∂(policyTrajMeasure net π s) := by
  let μ := policyTrajMeasure net π s
  let φ := fun ω : ℕ → NetworkState net × MaintAction M ↦ (Preorder.frestrictLe a ω, ω (a + 1))
  have hφ : Measurable φ := (Preorder.measurable_frestrictLe a).prodMk (measurable_pi_apply (a + 1))
  have hmap : μ.map φ = μ.map (Preorder.frestrictLe a) ⊗ₘ policyTrajKernel net π a := by
    dsimp only [μ]; rw [policyTrajMeasure_def]
    exact Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure.symm
  let inner := fun z : (Π _ : Finset.Iic a, NetworkState net × MaintAction M) ↦
    ∫ x, H (z, x) ∂(policyTrajKernel net π a z)
  rw [(integral_map hφ.aemeasurable (measurable_of_countable H).aestronglyMeasurable).symm, hmap,
    Measure.integral_compProd (integrable_of_meas_bound H (measurable_of_countable H) B hB),
    integral_map (Preorder.measurable_frestrictLe a).aemeasurable
      (measurable_of_countable inner).aestronglyMeasurable]

private lemma integral_shifted_prefix_eq (s₀ : NetworkState net) (u₀ : MaintAction M) :
    ∀ (T : ℕ) (g : (Π _ : Finset.Iic T, NetworkState net × MaintAction M) → ℝ) (B : ℝ),
      0 ≤ B → (∀ z, |g z| ≤ B) →
      ∫ ω, g (fun i : Finset.Iic T ↦ ω (i.1 + 1))
          ∂(policyTrajMeasure net (π.forceFirstAction u₀) s₀) =
        ∫ s₁, (∫ ω', g (Preorder.frestrictLe T ω')
          ∂(policyTrajMeasure net (π.shift s₀ u₀) s₁)) ∂(networkStepPMF s₀ u₀).toMeasure := by
  let X := NetworkState net × MaintAction M
  let μ₁ := policyTrajMeasure net (π.forceFirstAction u₀) s₀
  intro T; induction T with
  | zero =>
    intro g B _ hB; let h1 : X → ℝ := fun x ↦ g (fun _ ↦ x)
    let H0 : (Π _ : Finset.Iic 0, X) × X → ℝ := fun p ↦ h1 p.2
    have hg_eq : ∀ ω : ℕ → X, g (fun i : Finset.Iic 0 ↦ ω (i.1 + 1)) =
        H0 (Preorder.frestrictLe 0 ω, ω 1) := fun _ ↦
      congr_arg g (funext fun ⟨k, hk⟩ ↦ by
        obtain rfl := Nat.eq_zero_of_le_zero (Finset.mem_Iic.mp hk); rfl)
    have hg_eq' : ∀ ω' : ℕ → X, g (Preorder.frestrictLe 0 ω') = h1 (ω' 0) := fun _ ↦
      congr_arg g (funext fun ⟨k, hk⟩ ↦ by
        obtain rfl := Nat.eq_zero_of_le_zero (Finset.mem_Iic.mp hk); rfl)
    simp_rw [hg_eq, hg_eq']
    rw [integral_trajMeasure_step net (π.forceFirstAction u₀) s₀ 0 H0 B (fun _ ↦ hB _)]
    have hdirac : μ₁.map (Preorder.frestrictLe 0) = Measure.dirac (fun _ ↦ (s₀, u₀)) := by
      dsimp only [μ₁]; rw [policyTrajMeasure_def, Kernel.trajMeasure,
        Measure.map_comp _ _ (Preorder.measurable_frestrictLe 0), Kernel.traj_map_frestrictLe,
        Kernel.partialTraj_self, Measure.id_comp, policyTrajInitMeasure_forceFirstAction,
        Measure.map_dirac' (MeasurableEquiv.piUnique _).symm.measurable]; rfl
    let k0 := fun z : (Π _ : Finset.Iic 0, X) ↦
      ∫ x, h1 x ∂(policyTrajKernel net (π.forceFirstAction u₀) 0 z)
    have hlhs : ∫ ω, k0 (Preorder.frestrictLe 0 ω) ∂μ₁ =
        ∫ x, h1 x ∂(policyTrajKernel net π 0 (fun _ ↦ (s₀, u₀))) := by
      rw [(integral_map (Preorder.measurable_frestrictLe 0).aemeasurable
        (measurable_of_countable k0).aestronglyMeasurable).symm, hdirac, integral_dirac]
      dsimp only [k0]; rw [policyTrajKernel_forceFirstAction]
    change ∫ ω, k0 (Preorder.frestrictLe 0 ω) ∂μ₁ = _
    rw [hlhs, policyTrajKernel_def, Kernel.ofFunOfCountable, Kernel.coe_mk]
    let fStep : NetworkState net → PMF X := fun s₁ ↦
      ((π.shift s₀ u₀).choose 0 (fun _ ↦ s₁) Fin.elim0).map (fun u₁ ↦ (s₁, u₁))
    have hbind_eq : ((networkStepPMF s₀ u₀).bind fun s₁ ↦
        (π.choose 1 (Fin.snoc (fun _ : Fin 1 ↦ s₀) s₁) (fun _ : Fin 1 ↦ u₀)).map
          (fun u₁ ↦ (s₁, u₁))) = (networkStepPMF s₀ u₀).bind fStep := by
      congr 1; funext s₁
      have hs : Fin.snoc (α := fun _ ↦ NetworkState net) (fun _ : Fin 1 ↦ s₀) s₁ =
          Fin.cons (α := fun _ ↦ NetworkState net) s₀ (fun _ : Fin 1 ↦ s₁) := by
        refine funext fun i ↦ ?_; fin_cases i <;> rfl
      have ha : (fun _ : Fin 1 ↦ u₀) = Fin.cons u₀ Fin.elim0 := by
        refine funext fun i ↦ ?_; fin_cases i; rfl
      simp [fStep, hs, ha, ← HistoryPolicy.shift_choose]
    let κ₀ : Kernel (NetworkState net) X := Kernel.ofFunOfCountable fun s₁ ↦ (fStep s₁).toMeasure
    have _ : IsMarkovKernel κ₀ :=
      ⟨fun s₁ ↦ by rw [show κ₀ s₁ = (fStep s₁).toMeasure from rfl]; infer_instance⟩
    change ∫ x, h1 x ∂(((networkStepPMF s₀ u₀).bind fun s₁ ↦
        (π.choose 1 (Fin.snoc (fun _ : Fin 1 ↦ s₀) s₁) (fun _ : Fin 1 ↦ u₀)).map
          (fun u₁ ↦ (s₁, u₁))).toMeasure) = _
    rw [hbind_eq, toMeasure_bind_eq_comp_countable]
    change ∫ x, h1 x ∂(κ₀ ∘ₘ (networkStepPMF s₀ u₀).toMeasure) = _
    rw [integral_comp_kernel _ _ (integrable_of_meas_bound h1 (measurable_of_countable h1) B
      fun _ ↦ hB _)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun s₁ ↦ ?_); dsimp only
    rw [show κ₀ s₁ = (fStep s₁).toMeasure from rfl, ← policyTrajInitMeasure_def,
      ← policyTrajMeasure_map_zero, integral_map (measurable_pi_apply 0).aemeasurable
        (measurable_of_countable h1).aestronglyMeasurable]
  | succ T ih =>
    intro g B hB0 hB
    let G : (Π _ : Finset.Iic T, X) → ℝ := fun z ↦
      ∫ x, g (snocIic z x) ∂(policyTrajKernel net (π.shift s₀ u₀) T z)
    have hGB : ∀ z, |G z| ≤ B := fun z ↦ by
      have hf := integrable_of_meas_bound (μ := policyTrajKernel net (π.shift s₀ u₀) T z)
        (fun x ↦ g (snocIic z x)) (measurable_of_countable _) B fun _ ↦ hB _
      rw [← Real.norm_eq_abs]
      exact (norm_integral_le_integral_norm _).trans ((integral_mono hf.norm (integrable_const B)
        fun _ ↦ by rw [Real.norm_eq_abs]; exact hB _).trans_eq (by simp))
    let Fpair : (Π _ : Finset.Iic (T + 1), X) × X → ℝ := fun p ↦
      g (snocIic (fun i : Finset.Iic T ↦
        p.1 ⟨i.1 + 1, Finset.mem_Iic.mpr (Nat.add_le_add_right (Finset.mem_Iic.mp i.2) 1)⟩) p.2)
    have hrew : ∀ ω : ℕ → X, g (fun i : Finset.Iic (T + 1) ↦ ω (i.1 + 1)) =
        Fpair (Preorder.frestrictLe (T + 1) ω, ω (T + 2)) := fun _ ↦
      congr_arg g (funext fun ⟨k, hk⟩ ↦ by
        by_cases hkT : k ≤ T; · simp [snocIic, hkT]
        · obtain rfl : k = T + 1 := by have := Finset.mem_Iic.mp hk; omega
          simp [snocIic])
    have hlhs : ∫ ω, g (fun i : Finset.Iic (T + 1) ↦ ω (i.1 + 1)) ∂μ₁ =
        ∫ ω, G (fun i : Finset.Iic T ↦ ω (i.1 + 1)) ∂μ₁ := by
      simp_rw [hrew]
      rw [integral_trajMeasure_step net (π.forceFirstAction u₀) s₀ (T + 1) Fpair B (fun _ ↦ hB _)]
      refine integral_congr_ae ?_; filter_upwards [ae_zero_forceFirstAction net π s₀ u₀] with ω hω0
      have hprep : Preorder.frestrictLe (T + 1) ω =
          prependIic (s₀, u₀) (fun i : Finset.Iic T ↦ ω (i.1 + 1)) := funext fun ⟨k, _⟩ ↦ by
        cases k with
        | zero => simpa [prependIic, Preorder.frestrictLe] using hω0
        | succ _ => simp [prependIic, Preorder.frestrictLe]
      rw [policyTrajKernel_forceFirstAction, hprep, policyTrajKernel_prependIic]; rfl
    rw [hlhs, ih G B hB0 hGB]; refine integral_congr_ae (Filter.Eventually.of_forall fun s₁ ↦ ?_)
    let Gpair : (Π _ : Finset.Iic T, X) × X → ℝ := fun p ↦ g (snocIic p.1 p.2)
    have hrew' : ∀ ω' : ℕ → X, g (Preorder.frestrictLe (T + 1) ω') =
        Gpair (Preorder.frestrictLe T ω', ω' (T + 1)) := fun _ ↦
      congr_arg g (funext fun ⟨k, hk⟩ ↦ by
        by_cases hkT : k ≤ T; · simp [snocIic, hkT, Preorder.frestrictLe]
        · obtain rfl : k = T + 1 := by have := Finset.mem_Iic.mp hk; omega
          simp [snocIic, Preorder.frestrictLe])
    simp_rw [hrew']
    exact (integral_trajMeasure_step net (π.shift s₀ u₀) s₁ T Gpair B (fun _ ↦ hB _)).symm

theorem stateActionValue_eq_stepCost_add {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (s₀ : NetworkState net) (u₀ : MaintAction M) :
    stateActionValue net π γ s₀ u₀ = stepCost net s₀.hidden u₀ +
      γ * ∫ s₁, discountedPolicyCost net (π.shift s₀ u₀) γ s₁
        ∂(networkStepPMF s₀ u₀).toMeasure := by
  let X := NetworkState net × MaintAction M
  let F : HistoryPolicy net → ℕ → NetworkState net → ℝ := fun pol T s ↦
    ∫ ω, finiteHorizonPathCost net γ T ω ∂(policyTrajMeasure net pol s)
  have hlim_lhs : Tendsto (fun T ↦ F (π.forceFirstAction u₀) (T + 1) s₀) atTop
      (𝓝 (stateActionValue net π γ s₀ u₀)) := by
    rw [stateActionValue_def]
    exact (tendsto_finiteHorizonExpectedCost net (π.forceFirstAction u₀) hγ0 hγ1 s₀).comp
      (tendsto_add_atTop_nat 1)
  have hstep_T : ∀ T : ℕ, F (π.forceFirstAction u₀) (T + 1) s₀ = stepCost net s₀.hidden u₀ +
      γ * ∫ s₁, F (π.shift s₀ u₀) T s₁ ∂(networkStepPMF s₀ u₀).toMeasure := fun T ↦ by
    let gFin : (Π _ : Finset.Iic T, X) → ℝ := fun z ↦ ∑ i : Fin (T + 1),
      γ ^ i.1 * stepCost net (z ⟨i.1, Finset.mem_Iic.mpr (Nat.lt_succ_iff.mp i.2)⟩).1.hidden
        (z ⟨i.1, Finset.mem_Iic.mpr (Nat.lt_succ_iff.mp i.2)⟩).2
    have hgFin_eq : ∀ ω : ℕ → X, gFin (Preorder.frestrictLe T ω) =
        finiteHorizonPathCost net γ T ω := fun _ ↦ by
      rw [finiteHorizonPathCost_def, ← Fin.sum_univ_eq_sum_range]; rfl
    have hgFin_shift : ∀ ω : ℕ → X, gFin (fun i : Finset.Iic T ↦ ω (i.1 + 1)) =
        finiteHorizonPathCost net γ T (fun t ↦ ω (t + 1)) := fun _ ↦ by
      rw [finiteHorizonPathCost_def, ← Fin.sum_univ_eq_sum_range]
    have hsplit : ∀ ω : ℕ → X, finiteHorizonPathCost net γ (T + 1) ω =
        stepCost net (ω 0).1.hidden (ω 0).2 + γ * gFin (fun i : Finset.Iic T ↦ ω (i.1 + 1)) :=
      fun ω ↦ by
        rw [hgFin_shift, finiteHorizonPathCost_def, Finset.sum_range_succ', pow_zero, one_mul,
          add_comm _ (stepCost net (ω 0).1.hidden (ω 0).2), finiteHorizonPathCost_def,
          Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun t _ ↦ ?_; rw [pow_succ']; ring
    have hae0 : ∀ᵐ ω ∂(policyTrajMeasure net (π.forceFirstAction u₀) s₀),
        stepCost net (ω 0).1.hidden (ω 0).2 = stepCost net s₀.hidden u₀ := by
      filter_upwards [ae_zero_forceFirstAction net π s₀ u₀] with ω hω; rw [hω]
    let BT : ℝ := ((T + 1 : ℕ) : ℝ) * networkCostBound net
    have hBT0 : 0 ≤ BT := mul_nonneg (Nat.cast_nonneg _)
      ((stepCost_nonneg net s₀.hidden u₀).trans (stepCost_le_bound net s₀.hidden u₀))
    have hgFin_bound : ∀ z, |gFin z| ≤ BT := fun z ↦ by
      rw [abs_of_nonneg (Finset.sum_nonneg fun i _ ↦
        mul_nonneg (pow_nonneg hγ0 i.1) (stepCost_nonneg net _ _))]
      exact (Finset.sum_le_sum fun i _ ↦
        (mul_le_of_le_one_left (stepCost_nonneg net _ _) (pow_le_one₀ hγ0 hγ1.le)).trans
          (stepCost_le_bound net _ _)).trans_eq (by simp [BT, Finset.sum_const, nsmul_eq_mul])
    have hint0 : Integrable (fun ω : ℕ → X ↦ stepCost net (ω 0).1.hidden (ω 0).2)
        (policyTrajMeasure net (π.forceFirstAction u₀) s₀) :=
      Integrable.of_bound ((measurable_of_countable fun x : X ↦ stepCost net x.1.hidden x.2).comp
        (measurable_pi_apply 0)).aestronglyMeasurable (networkCostBound net)
        (Filter.Eventually.of_forall fun _ ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (stepCost_nonneg net _ _)]
          exact stepCost_le_bound net _ _)
    have hproj : Measurable (fun (ω : ℕ → X) (i : Finset.Iic T) ↦ ω (i.1 + 1)) :=
      measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (i.1 + 1)
    have hint1 : Integrable (fun ω : ℕ → X ↦ γ * gFin (fun i : Finset.Iic T ↦ ω (i.1 + 1)))
        (policyTrajMeasure net (π.forceFirstAction u₀) s₀) :=
      (Integrable.of_bound ((measurable_of_countable gFin).comp hproj).aestronglyMeasurable BT
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs]; exact hgFin_bound (fun i ↦ ω (i.1 + 1)))).const_mul γ
    dsimp [F]
    rw [funext hsplit, integral_add hint0 hint1, integral_congr_ae hae0, integral_const,
      probReal_univ, smul_eq_mul, one_mul, integral_const_mul,
      integral_shifted_prefix_eq net π s₀ u₀ T gFin BT hBT0 hgFin_bound]
    simp_rw [hgFin_eq]
  have hlim_int : Tendsto
      (fun T ↦ ∫ s₁, F (π.shift s₀ u₀) T s₁ ∂(networkStepPMF s₀ u₀).toMeasure) atTop
      (𝓝 (∫ s₁, discountedPolicyCost net (π.shift s₀ u₀) γ s₁
        ∂(networkStepPMF s₀ u₀).toMeasure)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ networkCostBound net / (1 - γ))
      (fun _ ↦ (measurable_of_countable _).aestronglyMeasurable) (integrable_const _)
      (fun T ↦ Filter.Eventually.of_forall fun s₁ ↦ ?_)
      (Filter.Eventually.of_forall fun s₁ ↦
        tendsto_finiteHorizonExpectedCost net (π.shift s₀ u₀) hγ0 hγ1 s₁)
    have hnonneg : 0 ≤ F (π.shift s₀ u₀) T s₁ := integral_nonneg fun ω ↦ by
      rw [finiteHorizonPathCost_def]
      exact Finset.sum_nonneg fun t _ ↦ mul_nonneg (pow_nonneg hγ0 t) (stepCost_nonneg net _ _)
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
    exact (integral_mono (integrable_finiteHorizonPathCost net (π.shift s₀ u₀) hγ0 hγ1 T s₁)
      (integrable_discountedPathCost net (π.shift s₀ u₀) hγ0 hγ1 s₁) fun ω ↦ by
        rw [finiteHorizonPathCost_def, discountedPathCost_def]
        exact (summable_discountedPathCost net hγ0 hγ1 ω).sum_le_tsum _ fun t _ ↦
          mul_nonneg (pow_nonneg hγ0 t) (stepCost_nonneg net _ _)).trans
      (discountedPolicyCost_le_bound net (π.shift s₀ u₀) hγ0 hγ1 s₁)
  rw [funext hstep_T] at hlim_lhs
  exact tendsto_nhds_unique hlim_lhs (tendsto_const_nhds.add (hlim_int.const_mul γ))
end StateActionValue

theorem stateActionValue_stationaryObs_eq {M : ℕ} (net : MaintenanceNetwork M)
    (d : ObsState M → PMF (MaintAction M)) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (s₀ : NetworkState net) (u₀ : MaintAction M) :
    stateActionValue net (HistoryPolicy.stationaryObs d) γ s₀ u₀ =
      obsStepCost net s₀.toObsState u₀ +
        γ * ∫ s₁, discountedPolicyCost net (HistoryPolicy.stationaryObs d) γ s₁
          ∂(networkStepPMF s₀ u₀).toMeasure := by
  rw [stateActionValue_eq_stepCost_add net _ hγ0 hγ1 s₀ u₀, HistoryPolicy.shift_stationaryObs,
    obsStepCost_toObsState_eq_stepCost]

/-! ### Subsection 2: Double DQN one-step loss and admissible greedy selection -/

/-- One-step Double DQN squared TD loss $(c + \gamma q_{\bar{w}}(o', u'^*) - q_w(o, u))^2$. -/
def ddqnLoss {M : ℕ} (γ c : ℝ) (qOnline qTarget : ObsState M → MaintAction M → ℝ)
    (o oNext : ObsState M) (u uNextStar : MaintAction M) : ℝ :=
  (c + γ * qTarget oNext uNextStar - qOnline o u) ^ 2
lemma ddqnLoss_def {M : ℕ} (γ c : ℝ) (qOnline qTarget : ObsState M → MaintAction M → ℝ)
    (o oNext : ObsState M) (u uNextStar : MaintAction M) :
    ddqnLoss γ c qOnline qTarget o oNext u uNextStar =
      (c + γ * qTarget oNext uNextStar - qOnline o u) ^ 2 := by rfl
theorem ddqnLoss_nonneg {M : ℕ} (γ c : ℝ) (qOnline qTarget : ObsState M → MaintAction M → ℝ)
    (o oNext : ObsState M) (u uNextStar : MaintAction M) :
    0 ≤ ddqnLoss γ c qOnline qTarget o oNext u uNextStar := by exact sq_nonneg _

/-- Greedy admissible action selector choosing a minimizer of `qOnline o` on
`obsAdmissibleActions o`. -/
def ddqnGreedyAction {M : ℕ} (qOnline : ObsState M → MaintAction M → ℝ) (o : ObsState M) :
    MaintAction M :=
  ((obsAdmissibleActions o).exists_min_image (qOnline o) (obsAdmissibleActions_nonempty o)).choose
lemma ddqnGreedyAction_def {M : ℕ} (qOnline : ObsState M → MaintAction M → ℝ) (o : ObsState M) :
    ddqnGreedyAction qOnline o = ((obsAdmissibleActions o).exists_min_image (qOnline o)
      (obsAdmissibleActions_nonempty o)).choose := by rfl
theorem ddqnGreedyAction_mem_obsAdmissibleActions {M : ℕ}
    (qOnline : ObsState M → MaintAction M → ℝ) (o : ObsState M) :
    ddqnGreedyAction qOnline o ∈ obsAdmissibleActions o := by
  exact ((obsAdmissibleActions o).exists_min_image (qOnline o)
    (obsAdmissibleActions_nonempty o)).choose_spec.1
theorem ddqnGreedyAction_le {M : ℕ} (qOnline : ObsState M → MaintAction M → ℝ) (o : ObsState M)
    {u' : MaintAction M} (hu' : u' ∈ obsAdmissibleActions o) :
    qOnline o (ddqnGreedyAction qOnline o) ≤ qOnline o u' := by
  exact ((obsAdmissibleActions o).exists_min_image (qOnline o)
    (obsAdmissibleActions_nonempty o)).choose_spec.2 u' hu'

theorem ddqn_literal_inadmissible_witness :
    ∃ (s_t s_next : NetworkState twoAssetWitness) (qOnline : ObsState 2 → MaintAction 2 → ℝ),
      MaintAction.maintain ∈ admissibleActions s_t.hidden ∧
      s_next ∈ (networkStepPMF s_t .maintain).support ∧
      s_t.toObsState.remTime = 0 ∧ s_next.toObsState.remTime = 1 ∧
      ddqnGreedyAction qOnline s_t.toObsState = .maintain ∧
      MaintAction.maintain ∈ obsAdmissibleActions s_t.toObsState ∧
      MaintAction.maintain ∉ obsAdmissibleActions s_next.toObsState := by
  let h_t : HiddenState twoAssetWitness :=
    { state := fun m ↦ if m = 0 then (twoAssetWitness.assets m).failedIdx else 0
      loc := 0, maintaining := false, remTime := 0, elapsed := fun _ ↦ 0 }
  let s_t : NetworkState twoAssetWitness := ⟨h_t, fun _ ↦ 0⟩
  let h_next : HiddenState twoAssetWitness :=
    { state := fun m ↦ if m = 0 then (twoAssetWitness.assets m).failedIdx else 0
      loc := 0, maintaining := true, remTime := 1, elapsed := fun _ ↦ 1 }
  let s_next : NetworkState twoAssetWitness :=
    ⟨h_next, nextObsElapsed h_t (actionStep h_t .maintain) h_next s_t.obsElapsed⟩
  let qOnline : ObsState 2 → MaintAction 2 → ℝ := fun _ u ↦ if u = .maintain then 0 else 1
  refine ⟨s_t, s_next, qOnline, mem_admissibleActions_iff.mpr (Or.inl rfl), ?_, rfl, rfl, ?_,
    mem_obsAdmissibleActions_iff.mpr (Or.inl rfl), by rw [mem_obsAdmissibleActions_iff]; decide⟩
  · rw [mem_support_networkStepPMF_iff]; refine ⟨?_, rfl⟩; rw [PMF.mem_support_iff, stepPMF_apply]
    have hhu_loc : (actionStep h_t .maintain).loc = 0 := actionStep_maintain_loc h_t
    have hhu_rem : (actionStep h_t .maintain).remTime = 2 := by
      rw [actionStep_maintain_of_eq_failed h_t (by simp [h_t])]; rfl
    have heng : h_next.loc = (actionStep h_t .maintain).loc ∧
        h_next.maintaining = (actionStep h_t .maintain).maintaining ∧
        h_next.remTime = (actionStep h_t .maintain).remTime - 1 :=
      ⟨hhu_loc.symm, (actionStep_maintain_maintaining h_t).symm, by rw [hhu_rem]⟩
    rw [ite_eq_left_iff.mpr fun h ↦ (h heng).elim, Fin.prod_univ_two]
    have hm0 : machineStepPMF (actionStep h_t .maintain) 0 (h_next.state 0, h_next.elapsed 0) ≠
        0 := by
      have hnc0 : ¬ ((actionStep h_t .maintain).loc = 0 ∧
          (actionStep h_t .maintain).maintaining = true ∧
          (actionStep h_t .maintain).remTime = 1) := by rw [hhu_rem]; decide
      have hel0 : (actionStep h_t .maintain).elapsed 0 = 0 := by
        rw [actionStep_maintain_of_eq_failed h_t (by simp [h_t])]
      rw [machineStepPMF_of_failed hnc0 (actionStep_maintain_state_loc h_t), hel0]; simp [h_next]
    have hm1 : machineStepPMF (actionStep h_t .maintain) 1 (h_next.state 1, h_next.elapsed 1) ≠
        0 := by
      have hnc1 : ¬ ((actionStep h_t .maintain).loc = 1 ∧
          (actionStep h_t .maintain).maintaining = true ∧
          (actionStep h_t .maintain).remTime = 1) := by rw [hhu_loc]; decide
      have hst1 : (actionStep h_t .maintain).state 1 = 0 :=
        actionStep_maintain_state_of_ne h_t (by decide : (1 : Fin 2) ≠ 0)
      have hnf1 : (actionStep h_t .maintain).state 1 ≠ (twoAssetWitness.assets 1).failedIdx := by
        rw [hst1]; exact (twoAssetWitness.assets 1).healthyIdx_lt_failedIdx.ne
      have hel1 : (actionStep h_t .maintain).elapsed 1 = 0 := by
        rw [actionStep_maintain_of_eq_failed h_t (by simp [h_t])]
      rw [show (h_next.state 1, h_next.elapsed 1) =
          ((actionStep h_t .maintain).state 1, (actionStep h_t .maintain).elapsed 1 + 1) from
          Prod.ext (by simp [h_next, hst1]) (by simp [h_next, hel1]),
        machineStepPMF_of_nonFailed hnc1 hnf1, bernoulliChoicePMF_apply_right
          (fun heq ↦ Nat.succ_ne_zero _ (congrArg Prod.snd heq).symm)]
      have hp15 : (1 / 5 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
      have hp710 : (7 / 10 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
      have hx0 : ((twoAssetWitness.assets 1).toNonFailed hnf1).1 = 0 := by
        simp [AssetDegradation.val_toNonFailed, hst1]
      have hstep1 : (twoAssetWitness.assets 1).stepLaw
          ((twoAssetWitness.assets 1).toNonFailed hnf1) = geometricPNatPMF hp15 := by
        change (if ((twoAssetWitness.assets 1).toNonFailed hnf1).1 = 0
          then geometricPNatPMF hp15 else geometricPNatPMF hp710) = geometricPNatPMF hp15
        rw [ite_eq_left_iff.mpr fun h ↦ (h hx0).elim]
      rw [(twoAssetWitness.assets 1).hazardProb_eq_of_stepLaw_geometric _ hp15 hstep1 _]; norm_num
    exact mul_ne_zero hm0 hm1
  · have hmin := ddqnGreedyAction_le qOnline s_t.toObsState
      (mem_obsAdmissibleActions_iff.mpr (Or.inl rfl) :
        MaintAction.maintain ∈ obsAdmissibleActions s_t.toObsState)
    by_contra hne; simp only [qOnline, hne, ↓reduceIte] at hmin; linarith

/-! ### Subsection 3: Quantile distribution, $n$QR-DDQN loss, and optimality properties -/

/-- Empirical quantile return `PMF` $\frac{1}{N} \sum_{i=1}^N \delta_{\psi_i}$. -/
def quantileReturnPMF {N : ℕ} [NeZero N] (ψ : Fin N → ℝ) : PMF ℝ := uniformQuantilePMF ψ
lemma quantileReturnPMF_def {N : ℕ} [NeZero N] (ψ : Fin N → ℝ) :
    quantileReturnPMF ψ = uniformQuantilePMF ψ := by rfl

/-- Sample-mean Q-value estimate $\frac{1}{N} \sum_{i=1}^N \psi_i$ induced by `ψ`. -/
def quantileMeanValue {N : ℕ} (ψ : Fin N → ℝ) : ℝ := (1 / (N : ℝ)) * ∑ i : Fin N, ψ i
lemma quantileMeanValue_def {N : ℕ} (ψ : Fin N → ℝ) :
    quantileMeanValue ψ = (1 / (N : ℝ)) * ∑ i : Fin N, ψ i := by rfl

theorem integral_quantileReturnPMF_id {N : ℕ} [NeZero N] (ψ : Fin N → ℝ) :
    ∫ x, x ∂(quantileReturnPMF ψ).toMeasure = quantileMeanValue ψ := by
  rw [quantileReturnPMF_def, integral_uniformQuantilePMF_id, quantileMeanValue_def, one_div]

theorem argmin_sum_iff_argmin_quantileMeanValue {U : Type*} {N : ℕ} [NeZero N]
    (ψ : U → Fin N → ℝ) (S : Set U) (uStar : U) :
    IsMinOn (fun u ↦ ∑ i : Fin N, ψ u i) S uStar ↔
      IsMinOn (fun u ↦ quantileMeanValue (ψ u)) S uStar := by
  have hpos : (0 : ℝ) < 1 / (N : ℝ) :=
    one_div_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N)))
  simp only [IsMinOn, IsMinFilter, eventually_principal, quantileMeanValue_def]
  exact ⟨fun h u hu ↦ (mul_le_mul_iff_right₀ hpos).mpr (h u hu),
    fun h u hu ↦ (mul_le_mul_iff_right₀ hpos).mp (h u hu)⟩

/-- Pairwise $n$-step quantile Huber regression loss. -/
def qrStepLoss {N : ℕ} (κ : ℝ) (y ψ : Fin N → ℝ) : ℝ :=
  (1 / (N : ℝ)) * ∑ i : Fin N, ∑ j : Fin N, quantileHuberLoss (midQuantileLevel N i) κ (y j - ψ i)
lemma qrStepLoss_def {N : ℕ} (κ : ℝ) (y ψ : Fin N → ℝ) : qrStepLoss κ y ψ = (1 / (N : ℝ)) *
    ∑ i : Fin N, ∑ j : Fin N, quantileHuberLoss (midQuantileLevel N i) κ (y j - ψ i) := by rfl

/-- Pairwise pinball loss obtained as $\kappa \to 0^+$. -/
def qrPinballLoss {N : ℕ} (y ψ : Fin N → ℝ) : ℝ :=
  (1 / (N : ℝ)) * ∑ i : Fin N, ∑ j : Fin N,
    Statistics.quantileLoss (midQuantileLevel N i) (y j - ψ i)
lemma qrPinballLoss_def {N : ℕ} (y ψ : Fin N → ℝ) :
    qrPinballLoss y ψ = (1 / (N : ℝ)) * ∑ i : Fin N, ∑ j : Fin N,
      Statistics.quantileLoss (midQuantileLevel N i) (y j - ψ i) := by rfl

/-- Combined $n$QR-DDQN objective combining $1$-step and $\alpha$-weighted $n$-step losses. -/
def nqrddqnLoss {N : ℕ} (α κ : ℝ) (y₁ yₙ ψ : Fin N → ℝ) : ℝ :=
  qrStepLoss κ y₁ ψ + α * qrStepLoss κ yₙ ψ
lemma nqrddqnLoss_def {N : ℕ} (α κ : ℝ) (y₁ yₙ ψ : Fin N → ℝ) :
    nqrddqnLoss α κ y₁ yₙ ψ = qrStepLoss κ y₁ ψ + α * qrStepLoss κ yₙ ψ := by rfl

theorem qrStepLoss_nonneg {N : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) (y ψ : Fin N → ℝ) :
    0 ≤ qrStepLoss κ y ψ := by
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ quantileHuberLoss_nonneg hκ _ _)
theorem nqrddqnLoss_nonneg {N : ℕ} {α κ : ℝ} (hα : 0 ≤ α) (hκ : 0 ≤ κ)
    (y₁ yₙ ψ : Fin N → ℝ) : 0 ≤ nqrddqnLoss α κ y₁ yₙ ψ := by
  exact add_nonneg (qrStepLoss_nonneg hκ y₁ ψ) (mul_nonneg hα (qrStepLoss_nonneg hκ yₙ ψ))

theorem hasDerivAt_qrStepLoss_coord {N : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) (y ψ : Fin N → ℝ)
    (i : Fin N) (t : ℝ) :
    HasDerivAt (fun s ↦ qrStepLoss κ y (Function.update ψ i s))
      (-(1 / (N : ℝ)) * ∑ j : Fin N,
        quantileWeight (midQuantileLevel N i) (y j - t) * huberDeriv κ (y j - t)) t := by
  have hτ := midQuantileLevel_mem_Ioo N i
  have hsplit : ∀ s : ℝ, qrStepLoss κ y (Function.update ψ i s) = (1 / (N : ℝ)) *
      ((∑ j : Fin N, quantileHuberLoss (midQuantileLevel N i) κ (y j - s)) +
        ∑ k ∈ Finset.univ.erase i, ∑ j : Fin N,
          quantileHuberLoss (midQuantileLevel N k) κ (y j - ψ k)) := fun s ↦ by
    rw [qrStepLoss_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]; congr 2; · simp
    · exact Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun _ _ ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [funext hsplit]
  have hterm : ∀ j ∈ (Finset.univ : Finset (Fin N)),
      HasDerivAt (fun s ↦ quantileHuberLoss (midQuantileLevel N i) κ (y j - s))
        (-(quantileWeight (midQuantileLevel N i) (y j - t) * huberDeriv κ (y j - t))) t :=
    fun j _ ↦ ((hasDerivAt_quantileHuberLoss hκ hτ.1.le hτ.2.le (y j - t)).comp t
      ((hasDerivAt_const t (y j)).sub (hasDerivAt_id t))).congr_deriv (by ring)
  exact (((HasDerivAt.fun_sum hterm).add_const _).const_mul (1 / (N : ℝ))).congr_deriv
    (by rw [Finset.sum_neg_distrib]; ring)

/-- Analytical partial derivative $\partial_{\psi_i} \hat{\mathcal{L}}_{n\text{QR-DDQN}}$ of the
combined $n$QR-DDQN objective `nqrddqnLoss α κ y₁ yₙ` at `ψ` with respect to `ψ i`. -/
def nqrddqnCoordGrad {N : ℕ} (α κ : ℝ) (y₁ yₙ ψ : Fin N → ℝ) (i : Fin N) : ℝ :=
  (-(1 / (N : ℝ)) * ∑ j : Fin N,
      quantileWeight (midQuantileLevel N i) (y₁ j - ψ i) * huberDeriv κ (y₁ j - ψ i)) +
    α * (-(1 / (N : ℝ)) * ∑ j : Fin N,
      quantileWeight (midQuantileLevel N i) (yₙ j - ψ i) * huberDeriv κ (yₙ j - ψ i))
lemma nqrddqnCoordGrad_def {N : ℕ} (α κ : ℝ) (y₁ yₙ ψ : Fin N → ℝ) (i : Fin N) :
    nqrddqnCoordGrad α κ y₁ yₙ ψ i =
      (-(1 / (N : ℝ)) * ∑ j : Fin N,
          quantileWeight (midQuantileLevel N i) (y₁ j - ψ i) * huberDeriv κ (y₁ j - ψ i)) +
        α * (-(1 / (N : ℝ)) * ∑ j : Fin N,
          quantileWeight (midQuantileLevel N i) (yₙ j - ψ i) * huberDeriv κ (yₙ j - ψ i)) := by
  rfl

/-- Coordinatewise differentiability of `nqrddqnLoss α κ y₁ yₙ` with derivative
`nqrddqnCoordGrad α κ y₁ yₙ ψ i` whenever $0 \le \kappa$. -/
theorem hasDerivAt_nqrddqnLoss_coord {N : ℕ} (α : ℝ) {κ : ℝ} (hκ : 0 ≤ κ)
    (y₁ yₙ ψ : Fin N → ℝ) (i : Fin N) :
    HasDerivAt (fun x ↦ nqrddqnLoss α κ y₁ yₙ (Function.update ψ i x))
      (nqrddqnCoordGrad α κ y₁ yₙ ψ i) (ψ i) := by
  simp only [nqrddqnLoss_def, nqrddqnCoordGrad_def]
  exact (hasDerivAt_qrStepLoss_coord hκ y₁ ψ i (ψ i)).add
    ((hasDerivAt_qrStepLoss_coord hκ yₙ ψ i (ψ i)).const_mul α)

theorem convexOn_qrStepLoss {N : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) (y : Fin N → ℝ) :
    ConvexOn ℝ Set.univ (qrStepLoss κ y) := by
  refine ⟨convex_univ, fun ψ₁ _ ψ₂ _ a b ha hb hab ↦ ?_⟩; simp only [qrStepLoss_def, smul_eq_mul]
  rw [show a * (1 / (N : ℝ) * ∑ i : Fin N, ∑ j : Fin N,
        quantileHuberLoss (midQuantileLevel N i) κ (y j - ψ₁ i)) +
      b * (1 / (N : ℝ) * ∑ i : Fin N, ∑ j : Fin N,
        quantileHuberLoss (midQuantileLevel N i) κ (y j - ψ₂ i)) =
      (1 / (N : ℝ)) * (a * ∑ i : Fin N, ∑ j : Fin N,
        quantileHuberLoss (midQuantileLevel N i) κ (y j - ψ₁ i) +
      b * ∑ i : Fin N, ∑ j : Fin N,
        quantileHuberLoss (midQuantileLevel N i) κ (y j - ψ₂ i)) by ring]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_; have hτ := midQuantileLevel_mem_Ioo N i
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [show y j - (a • ψ₁ + b • ψ₂) i = a * (y j - ψ₁ i) + b * (y j - ψ₂ i) by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc y j - (a * ψ₁ i + b * ψ₂ i) = (a + b) * y j - (a * ψ₁ i + b * ψ₂ i) := by
          rw [hab, one_mul]
      _ = a * (y j - ψ₁ i) + b * (y j - ψ₂ i) := by ring]
  exact (convexOn_quantileHuberLoss hκ hτ.1.le hτ.2.le).2 trivial trivial ha hb hab

theorem convexOn_qrStepLoss_coord {N : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) (y ψ : Fin N → ℝ) (i : Fin N) :
    ConvexOn ℝ Set.univ (fun t ↦ qrStepLoss κ y (Function.update ψ i t)) := by
  refine ⟨convex_univ, fun t₁ _ t₂ _ a b ha hb hab ↦ ?_⟩; dsimp only
  rw [show Function.update ψ i (a • t₁ + b • t₂) =
      a • Function.update ψ i t₁ + b • Function.update ψ i t₂ by
    ext k; by_cases hki : k = i
    · subst hki; simp [smul_eq_mul]
    · simp only [Function.update_of_ne hki, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc ψ k = (a + b) * ψ k := by rw [hab, one_mul]
        _ = a * ψ k + b * ψ k := by ring]
  exact (convexOn_qrStepLoss hκ y).2 trivial trivial ha hb hab

private lemma tendsto_sum_finset {ι α : Type*} (s : Finset ι) (l : Filter α)
    (F : ι → α → ℝ) (G : ι → ℝ) (h : ∀ i ∈ s, Tendsto (F i) l (𝓝 (G i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, F i x) l (𝓝 (∑ i ∈ s, G i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert i s his ih =>
    simp_rw [Finset.sum_insert his]
    exact (h i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

theorem tendsto_qrStepLoss_div_kappa {N : ℕ} (y ψ : Fin N → ℝ) :
    Tendsto (fun κ ↦ κ⁻¹ * qrStepLoss κ y ψ) (𝓝[>] 0) (𝓝 (qrPinballLoss y ψ)) := by
  have hrew : ∀ κ : ℝ, κ⁻¹ * qrStepLoss κ y ψ = (1 / (N : ℝ)) * ∑ i : Fin N, ∑ j : Fin N,
      quantileHuberLoss (midQuantileLevel N i) κ (y j - ψ i) / κ := fun κ ↦ by
    rw [qrStepLoss_def, ← mul_assoc, mul_comm κ⁻¹, mul_assoc, ← div_eq_inv_mul, Finset.sum_div]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_div _ _ _
  rw [funext hrew, qrPinballLoss_def]
  refine (tendsto_sum_finset Finset.univ _ _ _ fun i _ ↦
    tendsto_sum_finset Finset.univ _ _ _ fun j _ ↦ ?_).const_mul (1 / (N : ℝ))
  have hτ := midQuantileLevel_mem_Ioo N i
  exact tendsto_quantileHuberLoss_div hτ.1.le hτ.2.le (y j - ψ i)

private lemma integrable_id_uniformQuantilePMF {N : ℕ} [NeZero N] (y : Fin N → ℝ) :
    Integrable id (uniformQuantilePMF y).toMeasure := by
  have hne : (N : ℝ≥0∞)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (NeZero.ne N))
  rw [toMeasure_uniformQuantilePMF]
  exact Finset.sum_induction _ (fun ν ↦ Integrable id ν)
    (fun _ _ h₁ h₂ ↦ Integrable.add_measure h₁ h₂) integrable_zero_measure
    fun _ _ ↦ (integrable_dirac eNorm_lt_top).smul_measure hne

theorem qrPinballLoss_eq_sum_integral {N : ℕ} [NeZero N] (y ψ : Fin N → ℝ) :
    qrPinballLoss y ψ = ∑ i : Fin N,
      ∫ z, Statistics.quantileLoss (midQuantileLevel N i) (z - ψ i)
        ∂(uniformQuantilePMF y).toMeasure := by
  rw [qrPinballLoss_def, one_div, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦
    (integral_uniformQuantilePMF y
      (fun z ↦ Statistics.quantileLoss (midQuantileLevel N i) (z - ψ i))).symm

theorem isMinOn_qrStepLoss_pinball_at_quantiles {N : ℕ} [NeZero N] (y : Fin N → ℝ) :
    let μ := (uniformQuantilePMF y).toMeasure
    let ψStar : Fin N → ℝ := fun i ↦ μ.quantile (midQuantileLevel N i)
    let w1StepErr (ψ : Fin N → ℝ) : ℝ := ∫ u in Set.Ioo (0 : ℝ) 1,
      |μ.quantile u - ∑ i : Fin N,
        if (i : ℝ) / (N : ℝ) < u ∧ u ≤ ((i : ℝ) + 1) / (N : ℝ) then ψ i else 0|
    IsMinOn (qrPinballLoss y) Set.univ ψStar ∧ IsMinOn w1StepErr Set.univ ψStar := by
  dsimp only; have hint := integrable_id_uniformQuantilePMF y
  refine ⟨fun ψ _ ↦ ?_, fun ψ _ ↦ integral_Ioo_abs_quantile_sub_piecewise_ge hint ψ⟩
  change qrPinballLoss y
      (fun i ↦ (uniformQuantilePMF y).toMeasure.quantile (midQuantileLevel N i)) ≤
    qrPinballLoss y ψ
  rw [qrPinballLoss_eq_sum_integral, qrPinballLoss_eq_sum_integral]
  exact Finset.sum_le_sum fun i _ ↦
    isMinOn_integral_quantileLoss_quantile hint (midQuantileLevel_mem_Ioo N i) (Set.mem_univ _)

/-- Empirical $1$-Wasserstein ($L^1$-averaged) distance between $N$-quantile vectors. -/
def quantileW1Dist {N : ℕ} (ψ₁ ψ₂ : Fin N → ℝ) : ℝ := (1 / (N : ℝ)) * ∑ i : Fin N, |ψ₁ i - ψ₂ i|
lemma quantileW1Dist_def {N : ℕ} (ψ₁ ψ₂ : Fin N → ℝ) :
    quantileW1Dist ψ₁ ψ₂ = (1 / (N : ℝ)) * ∑ i : Fin N, |ψ₁ i - ψ₂ i| := by rfl
theorem quantileW1Dist_nonneg {N : ℕ} (ψ₁ ψ₂ : Fin N → ℝ) : 0 ≤ quantileW1Dist ψ₁ ψ₂ := by
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
@[simp] theorem quantileW1Dist_self {N : ℕ} (ψ : Fin N → ℝ) : quantileW1Dist ψ ψ = 0 := by
  simp [quantileW1Dist_def]
theorem quantileW1Dist_comm {N : ℕ} (ψ₁ ψ₂ : Fin N → ℝ) :
    quantileW1Dist ψ₁ ψ₂ = quantileW1Dist ψ₂ ψ₁ := by simp only [quantileW1Dist_def, abs_sub_comm]
theorem quantileW1Dist_triangle {N : ℕ} (ψ₁ ψ₂ ψ₃ : Fin N → ℝ) :
    quantileW1Dist ψ₁ ψ₃ ≤ quantileW1Dist ψ₁ ψ₂ + quantileW1Dist ψ₂ ψ₃ := by
  rw [quantileW1Dist_def, quantileW1Dist_def, quantileW1Dist_def, ← mul_add,
    ← Finset.sum_add_distrib]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ abs_sub_le (ψ₁ i) (ψ₂ i) (ψ₃ i))
    (by positivity)
theorem quantileW1Dist_bellmanStep_eq {N : ℕ} {γ : ℝ} (hγ0 : 0 ≤ γ) (c : ℝ) (n : ℕ)
    (ψ₁ ψ₂ : Fin N → ℝ) :
    quantileW1Dist (fun j ↦ c + γ ^ n * ψ₁ j) (fun j ↦ c + γ ^ n * ψ₂ j) =
      γ ^ n * quantileW1Dist ψ₁ ψ₂ := by
  rw [quantileW1Dist_def, quantileW1Dist_def]
  have hsub : ∀ i : Fin N, |(c + γ ^ n * ψ₁ i) - (c + γ ^ n * ψ₂ i)| =
      γ ^ n * |ψ₁ i - ψ₂ i| := fun i ↦ by
    rw [show (c + γ ^ n * ψ₁ i) - (c + γ ^ n * ψ₂ i) = γ ^ n * (ψ₁ i - ψ₂ i) by ring,
      abs_mul, abs_of_nonneg (pow_nonneg hγ0 n)]
  simp_rw [hsub, ← Finset.mul_sum]; ring

private lemma integral_sum_finset {ι α : Type*} [MeasurableSpace α] (μ : Measure α) (s : Finset ι)
    (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ a, (∑ i ∈ s, f i a) ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s his ih =>
    have hs : Integrable (fun a ↦ ∑ j ∈ s, f j a) μ := by
      rw [show (fun a ↦ ∑ j ∈ s, f j a) = ∑ j ∈ s, f j from funext fun a ↦
        (Finset.sum_apply a s f).symm]
      exact Finset.sum_induction f (fun g ↦ Integrable g μ) (fun _ _ ↦ Integrable.add)
        (integrable_zero _ _ _) fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simp_rw [Finset.sum_insert his]
    rw [integral_add (hf i (Finset.mem_insert_self i s)) hs,
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

theorem quantileW1Dist_bellmanTarget_le {S U : Type*} [MeasurableSpace S] [Countable S]
    [MeasurableSingletonClass S] {N : ℕ} (P : S → U → Measure S)
    [∀ s u, IsProbabilityMeasure (P s u)] (cost : S → U → ℝ) (nextAct : S → U)
    {γ D : ℝ} (hγ0 : 0 ≤ γ) (Ψ₁ Ψ₂ : S → U → Fin N → ℝ)
    (hInt₁ : ∀ s u j, Integrable (fun s' ↦ Ψ₁ s' (nextAct s') j) (P s u))
    (hInt₂ : ∀ s u j, Integrable (fun s' ↦ Ψ₂ s' (nextAct s') j) (P s u))
    (hBound : ∀ s' u', quantileW1Dist (Ψ₁ s' u') (Ψ₂ s' u') ≤ D) (s : S) (u : U) :
    (∫ s', quantileW1Dist (fun j ↦ cost s u + γ * Ψ₁ s' (nextAct s') j)
        (fun j ↦ cost s u + γ * Ψ₂ s' (nextAct s') j) ∂(P s u)) ≤ γ * D ∧
    quantileW1Dist (fun j ↦ cost s u + γ * ∫ s', Ψ₁ s' (nextAct s') j ∂(P s u))
        (fun j ↦ cost s u + γ * ∫ s', Ψ₂ s' (nextAct s') j ∂(P s u)) ≤ γ * D := by
  have hexp_dist : (∫ s', quantileW1Dist (Ψ₁ s' (nextAct s')) (Ψ₂ s' (nextAct s')) ∂(P s u)) ≤
      D := by
    refine (integral_mono (integrable_of_meas_bound _ (measurable_of_countable _) D fun s' ↦ ?_)
      (integrable_const D) fun s' ↦ hBound s' (nextAct s')).trans_eq (by simp)
    rw [abs_of_nonneg (quantileW1Dist_nonneg _ _)]; exact hBound s' (nextAct s')
  refine ⟨?_, ?_⟩
  · have h1 : ∀ s', quantileW1Dist (fun j ↦ cost s u + γ * Ψ₁ s' (nextAct s') j)
        (fun j ↦ cost s u + γ * Ψ₂ s' (nextAct s') j) =
        γ * quantileW1Dist (Ψ₁ s' (nextAct s')) (Ψ₂ s' (nextAct s')) := fun s' ↦ by
      simpa using quantileW1Dist_bellmanStep_eq hγ0 (cost s u) 1 _ _
    simp_rw [h1]; rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hexp_dist hγ0
  · have hstep := quantileW1Dist_bellmanStep_eq hγ0 (cost s u) 1
      (fun j ↦ ∫ s', Ψ₁ s' (nextAct s') j ∂(P s u)) (fun j ↦ ∫ s', Ψ₂ s' (nextAct s') j ∂(P s u))
    simp only [pow_one] at hstep; rw [hstep]; refine mul_le_mul_of_nonneg_left ?_ hγ0
    rw [quantileW1Dist_def]
    calc (1 / (N : ℝ)) * ∑ j : Fin N,
          |(∫ s', Ψ₁ s' (nextAct s') j ∂(P s u)) - ∫ s', Ψ₂ s' (nextAct s') j ∂(P s u)|
        ≤ (1 / (N : ℝ)) * ∑ j : Fin N,
            ∫ s', |Ψ₁ s' (nextAct s') j - Ψ₂ s' (nextAct s') j| ∂(P s u) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (by positivity)
          rw [← integral_sub (hInt₁ s u j) (hInt₂ s u j), ← Real.norm_eq_abs]
          simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
            (fun s' ↦ Ψ₁ s' (nextAct s') j - Ψ₂ s' (nextAct s') j)
      _ = ∫ s', quantileW1Dist (Ψ₁ s' (nextAct s')) (Ψ₂ s' (nextAct s')) ∂(P s u) := by
          rw [← integral_sum_finset (P s u) Finset.univ
            (fun j s' ↦ |Ψ₁ s' (nextAct s') j - Ψ₂ s' (nextAct s') j|) (fun j _ ↦ by
              simpa only [Real.norm_eq_abs, Pi.sub_apply] using
                ((hInt₁ s u j).sub (hInt₂ s u j)).norm), ← integral_const_mul,
            ← funext fun s' ↦ quantileW1Dist_def (Ψ₁ s' (nextAct s')) (Ψ₂ s' (nextAct s'))]
      _ ≤ D := hexp_dist

/-! ### Subsection 4: Feedforward neural architecture and $n$QR-DDQN algorithm components -/

/-- Dimension $d = 3M + 2$ of the flattened observable state vector in $\mathbb{R}^d$. -/
def obsStateFeatureDim (M : ℕ) : ℕ := 3 * M + 2
lemma obsStateFeatureDim_def (M : ℕ) : obsStateFeatureDim M = 3 * M + 2 := by rfl

/-- Real scalar encoding of `DegradationPhase` (`0` healthy, `1` alert, `2` failed). -/
def encodePhase : DegradationPhase → ℝ | .healthy => 0 | .alert => 1 | .failed => 2
@[simp] lemma encodePhase_healthy : encodePhase .healthy = 0 := by rfl
@[simp] lemma encodePhase_alert : encodePhase .alert = 1 := by rfl
@[simp] lemma encodePhase_failed : encodePhase .failed = 2 := by rfl
private lemma encodePhase_injective : Function.Injective encodePhase := by
  intro a b h; cases a <;> cases b <;> simp at h <;> rfl

/-- Flattened feature vector $\bm{\zeta} \in \mathbb{R}^{3M+2}$ of `o : ObsState M`. -/
def encodeObsState {M : ℕ} (o : ObsState M) (i : Fin (3 * M + 2)) : ℝ :=
  if h1 : i.1 < M then encodePhase (o.phase ⟨i.1, h1⟩)
  else if _ : i.1 < 2 * M then (o.obsElapsed ⟨i.1 - M, by omega⟩ : ℝ)
  else if _ : i.1 < 3 * M then if (⟨i.1 - 2 * M, by omega⟩ : Fin M) = o.loc then 1 else 0
  else if i.1 = 3 * M then if o.maintaining then 1 else 0 else (o.remTime : ℝ)
lemma encodeObsState_apply {M : ℕ} (o : ObsState M) (i : Fin (3 * M + 2)) :
    encodeObsState o i =
      if h1 : i.1 < M then encodePhase (o.phase ⟨i.1, h1⟩)
      else if _ : i.1 < 2 * M then (o.obsElapsed ⟨i.1 - M, by omega⟩ : ℝ)
      else if _ : i.1 < 3 * M then if (⟨i.1 - 2 * M, by omega⟩ : Fin M) = o.loc then 1 else 0
      else if i.1 = 3 * M then if o.maintaining then 1 else 0 else (o.remTime : ℝ) := by rfl

theorem encodeObsState_injective {M : ℕ} : Function.Injective (encodeObsState (M := M)) := by
  intro o₁ o₂ h
  have hph : o₁.phase = o₂.phase := funext fun m ↦ by
    have hm := congr_fun h ⟨m.1, by omega⟩
    simp only [encodeObsState_apply, m.2, ↓reduceDIte] at hm; exact encodePhase_injective hm
  have hel : o₁.obsElapsed = o₂.obsElapsed := funext fun m ↦ by
    have hm := congr_fun h ⟨M + m.1, by omega⟩
    simp only [encodeObsState_apply, show ¬ M + m.1 < M by omega, show M + m.1 < 2 * M by omega,
      ↓reduceDIte, show M + m.1 - M = m.1 by omega] at hm; exact Nat.cast_injective hm
  have hloc : o₁.loc = o₂.loc := by
    have hm := congr_fun h ⟨2 * M + o₁.loc.1, by omega⟩
    have hidx : (⟨2 * M + o₁.loc.1 - 2 * M, by omega⟩ : Fin M) = o₁.loc := by ext; dsimp; omega
    simp only [encodeObsState_apply, show ¬ 2 * M + o₁.loc.1 < M by omega,
      show ¬ 2 * M + o₁.loc.1 < 2 * M by omega, show 2 * M + o₁.loc.1 < 3 * M by omega,
      ↓reduceDIte, hidx, ↓reduceIte] at hm; by_contra hne; simp [hne] at hm
  have hmaint : o₁.maintaining = o₂.maintaining := by
    have hm := congr_fun h ⟨3 * M, by omega⟩
    simp only [encodeObsState_apply, show ¬ 3 * M < M by omega, show ¬ 3 * M < 2 * M by omega,
      show ¬ 3 * M < 3 * M by omega, ↓reduceDIte, ↓reduceIte] at hm
    cases hm1 : o₁.maintaining <;> cases hm2 : o₂.maintaining <;> simp [hm1, hm2] at hm <;> rfl
  have hrem : o₁.remTime = o₂.remTime := by
    have hm := congr_fun h ⟨3 * M + 1, by omega⟩
    simp only [encodeObsState_apply, show ¬ 3 * M + 1 < M by omega,
      show ¬ 3 * M + 1 < 2 * M by omega, show ¬ 3 * M + 1 < 3 * M by omega, ↓reduceDIte,
      show 3 * M + 1 ≠ 3 * M by omega, ↓reduceIte] at hm; exact Nat.cast_injective hm
  exact ObsState.ext hph hloc hmaint hrem hel

/-- Composable stack of hidden neural layers over `NeuralNetwork.AffineLayer`. -/
inductive HiddenLayers : ℕ → ℕ → Type
  /-- Empty hidden stack ($0$ hidden layers). -/
  | nil (d : ℕ) : HiddenLayers d d
  /-- Prepend a hidden affine layer followed by coordinatewise activation `act`. -/
  | cons {d₀ d₁ d₂ : ℕ} (layer : NeuralNetwork.AffineLayer d₀ d₁) (act : ℝ → ℝ)
      (rest : HiddenLayers d₁ d₂) : HiddenLayers d₀ d₂

/-- Forward evaluation of a `HiddenLayers` stack. -/
def HiddenLayers.eval : {dIn dOut : ℕ} → HiddenLayers dIn dOut → (Fin dIn → ℝ) → (Fin dOut → ℝ)
  | _, _, .nil _, x => x
  | _, _, .cons layer act rest, x => rest.eval (fun i ↦ act (layer.eval x i))
@[simp] lemma HiddenLayers.eval_nil (d : ℕ) (x : Fin d → ℝ) :
    (HiddenLayers.nil d).eval x = x := by rfl
@[simp] lemma HiddenLayers.eval_cons {d₀ d₁ d₂ : ℕ} (layer : NeuralNetwork.AffineLayer d₀ d₁)
    (act : ℝ → ℝ) (rest : HiddenLayers d₁ d₂) (x : Fin d₀ → ℝ) :
    (HiddenLayers.cons layer act rest).eval x = rest.eval (fun i ↦ act (layer.eval x i)) := by rfl

/-- Continuity hypothesis on all hidden-layer scalar activations in `HiddenLayers`. -/
def HiddenLayers.HasContinuousActivations : {dIn dOut : ℕ} → HiddenLayers dIn dOut → Prop
  | _, _, .nil _ => True
  | _, _, .cons _ act rest => Continuous act ∧ rest.HasContinuousActivations
@[simp] lemma HiddenLayers.hasContinuousActivations_nil (d : ℕ) :
    (HiddenLayers.nil d).HasContinuousActivations := by trivial
@[simp] lemma HiddenLayers.hasContinuousActivations_cons {d₀ d₁ d₂ : ℕ}
    (layer : NeuralNetwork.AffineLayer d₀ d₁) (act : ℝ → ℝ) (rest : HiddenLayers d₁ d₂) :
    (HiddenLayers.cons layer act rest).HasContinuousActivations ↔
      Continuous act ∧ rest.HasContinuousActivations := by rfl

/-- Multi-layer feedforward neural network with identity-activated output layer. -/
structure FeedforwardNet (dIn dOut : ℕ) where
  /-- Dimension $d^{L-1}$ entering the output affine layer. -/
  hiddenOutDim : ℕ
  /-- Hidden layers $1, \dots, L-1$ with coordinatewise activations $\sigma^l$. -/
  hidden : HiddenLayers dIn hiddenOutDim
  /-- Output affine layer $L$ with identity activation $\sigma^L = \mathrm{id}$. -/
  outputLayer : NeuralNetwork.AffineLayer hiddenOutDim dOut

/-- Forward map of a `FeedforwardNet`. -/
def FeedforwardNet.eval {dIn dOut : ℕ} (nn : FeedforwardNet dIn dOut) (x : Fin dIn → ℝ) :
    Fin dOut → ℝ := nn.outputLayer.eval (nn.hidden.eval x)
lemma FeedforwardNet.eval_def {dIn dOut : ℕ} (nn : FeedforwardNet dIn dOut) (x : Fin dIn → ℝ) :
    nn.eval x = nn.outputLayer.eval (nn.hidden.eval x) := by rfl
/-- Predicate stating that every hidden activation in `nn` is continuous on $\mathbb{R}$. -/
def FeedforwardNet.HasContinuousActivations {dIn dOut : ℕ} (nn : FeedforwardNet dIn dOut) : Prop :=
  nn.hidden.HasContinuousActivations
@[simp] lemma FeedforwardNet.hasContinuousActivations_iff {dIn dOut : ℕ}
    (nn : FeedforwardNet dIn dOut) :
    nn.HasContinuousActivations ↔ nn.hidden.HasContinuousActivations := by rfl

private lemma HiddenLayers.continuous_eval {dIn dOut : ℕ} (hl : HiddenLayers dIn dOut)
    (hcont : hl.HasContinuousActivations) : Continuous hl.eval := by
  induction hl with
  | nil _ => exact continuous_id
  | cons layer act rest ih =>
    exact (ih hcont.2).comp (continuous_pi fun i ↦
      hcont.1.comp ((continuous_apply i).comp layer.continuous_eval))
theorem FeedforwardNet.continuous_eval {dIn dOut : ℕ} (nn : FeedforwardNet dIn dOut)
    (hcont : nn.HasContinuousActivations) : Continuous nn.eval := by
  exact nn.outputLayer.continuous_eval.comp (nn.hidden.continuous_eval hcont)

/-- Concrete four-layer ($L = 4$) quantile network with linear embedding layer $l = 1$, two
`NeuralNetwork.relu` hidden layers $l = 2, 3$ of width `dHidden`, and identity output layer
$l = 4$. -/
def fourLayerQuantileNet {M N dHidden : ℕ} (l₁ : NeuralNetwork.AffineLayer (3 * M + 2) dHidden)
    (l₂ l₃ : NeuralNetwork.AffineLayer dHidden dHidden)
    (l₄ : NeuralNetwork.AffineLayer dHidden (N * Fintype.card (MaintAction M))) :
    FeedforwardNet (3 * M + 2) (N * Fintype.card (MaintAction M)) :=
  ⟨dHidden,
    .cons l₁ id (.cons l₂ NeuralNetwork.relu (.cons l₃ NeuralNetwork.relu (.nil dHidden))), l₄⟩
theorem fourLayerQuantileNet_continuous_eval {M N dHidden : ℕ}
    (l₁ : NeuralNetwork.AffineLayer (3 * M + 2) dHidden)
    (l₂ l₃ : NeuralNetwork.AffineLayer dHidden dHidden)
    (l₄ : NeuralNetwork.AffineLayer dHidden (N * Fintype.card (MaintAction M))) :
    (fourLayerQuantileNet l₁ l₂ l₃ l₄).HasContinuousActivations ∧
      Continuous (fourLayerQuantileNet l₁ l₂ l₃ l₄).eval := by
  have hc : (fourLayerQuantileNet l₁ l₂ l₃ l₄).HasContinuousActivations :=
    ⟨continuous_id, NeuralNetwork.continuous_relu, NeuralNetwork.continuous_relu, trivial⟩
  exact ⟨hc, (fourLayerQuantileNet l₁ l₂ l₃ l₄).continuous_eval hc⟩

/-- Equivalence reshaping flat output vectors into `MaintAction M → Fin N → ℝ`. -/
def reshapeQuantileOutput (M N : ℕ) :
    (Fin (N * Fintype.card (MaintAction M)) → ℝ) ≃ (MaintAction M → Fin N → ℝ) where
  toFun v u i := v (finProdFinEquiv (i, Fintype.equivFin (MaintAction M) u))
  invFun ψ k := ψ ((Fintype.equivFin (MaintAction M)).symm (finProdFinEquiv.symm k).2)
    (finProdFinEquiv.symm k).1
  left_inv v := by ext k; simp only [Prod.mk.eta, Equiv.apply_symm_apply]
  right_inv ψ := by ext u i; simp only [Equiv.symm_apply_apply]
@[simp] lemma reshapeQuantileOutput_apply (M N : ℕ)
    (v : Fin (N * Fintype.card (MaintAction M)) → ℝ) (u : MaintAction M) (i : Fin N) :
    reshapeQuantileOutput M N v u i =
      v (finProdFinEquiv (i, Fintype.equivFin (MaintAction M) u)) := by rfl

/-- Evaluation of a quantile network on `o : ObsState M`. -/
def evalQuantileNet {M N : ℕ}
    (nn : FeedforwardNet (3 * M + 2) (N * Fintype.card (MaintAction M)))
    (o : ObsState M) : MaintAction M → Fin N → ℝ :=
  reshapeQuantileOutput M N (nn.eval (encodeObsState o))
lemma evalQuantileNet_def {M N : ℕ}
    (nn : FeedforwardNet (3 * M + 2) (N * Fintype.card (MaintAction M))) (o : ObsState M) :
    evalQuantileNet nn o = reshapeQuantileOutput M N (nn.eval (encodeObsState o)) := by rfl

/-- Uniform random action `PMF` over `obsAdmissibleActions o`. -/
def uniformAdmissibleActionPMF {M : ℕ} (o : ObsState M) : PMF (MaintAction M) :=
  let A := obsAdmissibleActions o
  PMF.ofFinset (fun u ↦ if u ∈ A then (A.card : ℝ≥0∞)⁻¹ else 0) A
    (by
      have hcard_ne : (A.card : ℝ≥0∞) ≠ 0 :=
        Nat.cast_ne_zero.mpr (obsAdmissibleActions_nonempty o).card_pos.ne'
      rw [Finset.sum_ite_mem, Finset.inter_self, Finset.sum_const, nsmul_eq_mul]
      exact ENNReal.mul_inv_cancel hcard_ne (ENNReal.natCast_ne_top A.card))
    (fun _ hu ↦ ite_eq_right_iff.mpr fun h ↦ (hu h).elim)
lemma mem_support_uniformAdmissibleActionPMF_iff {M : ℕ} (o : ObsState M) (u : MaintAction M) :
    u ∈ (uniformAdmissibleActionPMF o).support ↔ u ∈ obsAdmissibleActions o := by
  rw [uniformAdmissibleActionPMF, PMF.mem_support_ofFinset_iff]
  refine ⟨fun h ↦ h.1, fun hu ↦ ⟨hu, ?_⟩⟩; rw [ite_eq_left_iff.mpr fun h ↦ (h hu).elim]
  exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)

/-- $\epsilon$-greedy admissible action `PMF` on `obsAdmissibleActions o`. -/
def epsGreedyActionPMF {M : ℕ} (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (o : ObsState M)
    (qVal : MaintAction M → ℝ) : PMF (MaintAction M) :=
  (bernoulliChoicePMF true false ε hε0 hε1).bind fun explore ↦
    if explore then uniformAdmissibleActionPMF o else PMF.pure (ddqnGreedyAction (fun _ ↦ qVal) o)
lemma epsGreedyActionPMF_def {M : ℕ} (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (o : ObsState M)
    (qVal : MaintAction M → ℝ) : epsGreedyActionPMF ε hε0 hε1 o qVal =
      (bernoulliChoicePMF true false ε hε0 hε1).bind fun explore ↦
        if explore then uniformAdmissibleActionPMF o
        else PMF.pure (ddqnGreedyAction (fun _ ↦ qVal) o) := by rfl
theorem support_epsGreedyActionPMF_subset {M : ℕ} (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (o : ObsState M) (qVal : MaintAction M → ℝ) :
    (epsGreedyActionPMF ε hε0 hε1 o qVal).support ⊆
      (obsAdmissibleActions o : Set (MaintAction M)) := by
  intro u hu; rw [epsGreedyActionPMF_def, PMF.mem_support_bind_iff] at hu
  rcases hu with ⟨b, _, hub⟩; cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, PMF.support_pure, Set.mem_singleton_iff] at hub
    subst hub; exact ddqnGreedyAction_mem_obsAdmissibleActions (fun _ ↦ qVal) o
  · simp only [↓reduceIte, mem_support_uniformAdmissibleActionPMF_iff] at hub; exact hub

/-- Stationary $\epsilon$-greedy observable policy induced by `qOnline`. -/
def epsGreedyPolicy {M : ℕ} (net : MaintenanceNetwork M) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (qOnline : ObsState M → MaintAction M → ℝ) : HistoryPolicy net :=
  HistoryPolicy.stationaryObs fun o ↦ epsGreedyActionPMF ε hε0 hε1 o (qOnline o)
lemma epsGreedyPolicy_def {M : ℕ} (net : MaintenanceNetwork M) (ε : ℝ) (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) (qOnline : ObsState M → MaintAction M → ℝ) :
    epsGreedyPolicy net ε hε0 hε1 qOnline =
      HistoryPolicy.stationaryObs fun o ↦ epsGreedyActionPMF ε hε0 hε1 o (qOnline o) := by rfl
theorem epsGreedyPolicy_isAllowedAt_L0 {M : ℕ} (net : MaintenanceNetwork M) (ε : ℝ)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (qOnline : ObsState M → MaintAction M → ℝ) :
    (epsGreedyPolicy net ε hε0 hε1 qOnline).IsAllowedAt .L0 := by
  exact ⟨HistoryPolicy.isAdmissible_stationaryObs _ fun o _ hu ↦
    support_epsGreedyActionPMF_subset ε hε0 hε1 o (qOnline o) hu,
    fun _ ↦ HistoryPolicy.isObsMeasurable_stationaryObs _⟩

/-- $n$-step quantile regression bootstrap target $y_j^{i'}$. -/
def nStepTarget {N : ℕ} (γ : ℝ) (n : ℕ) (cTrunc : ℝ) (isTerminal : Bool)
    (targetQuantiles : Fin N → ℝ) (j : Fin N) : ℝ :=
  if isTerminal then cTrunc else cTrunc + γ ^ n * targetQuantiles j
lemma nStepTarget_def {N : ℕ} (γ : ℝ) (n : ℕ) (cTrunc : ℝ) (isTerminal : Bool)
    (targetQuantiles : Fin N → ℝ) (j : Fin N) :
    nStepTarget γ n cTrunc isTerminal targetQuantiles j =
      if isTerminal then cTrunc else cTrunc + γ ^ n * targetQuantiles j := by rfl
@[simp] lemma nStepTarget_terminal {N : ℕ} (γ : ℝ) (n : ℕ) (cTrunc : ℝ)
    (targetQuantiles : Fin N → ℝ) (j : Fin N) :
    nStepTarget γ n cTrunc true targetQuantiles j = cTrunc := by rfl
@[simp] lemma nStepTarget_nonterminal {N : ℕ} (γ : ℝ) (n : ℕ) (cTrunc : ℝ)
    (targetQuantiles : Fin N → ℝ) (j : Fin N) :
    nStepTarget γ n cTrunc false targetQuantiles j = cTrunc + γ ^ n * targetQuantiles j := by rfl

/-- Adam hyperparameter configuration with learning rate $\lambda = \text{lr}$ and standard
exponential moment decay and denominator constants ($\beta_1 = 9/10$, $\beta_2 = 999/1000$,
$\varepsilon = 10^{-8}$). -/
def dqnAdamConfig (lr : ℝ) : Optimization.AdamParams where
  lr := lr
  beta1 := 9 / 10
  beta2 := 999 / 1000
  eps := (10 : ℝ)⁻¹ ^ 8
lemma dqnAdamConfig_def (lr : ℝ) :
    dqnAdamConfig lr =
      { lr := lr, beta1 := 9 / 10, beta2 := 999 / 1000, eps := (10 : ℝ)⁻¹ ^ 8 } := by rfl
@[simp, grind =] lemma dqnAdamConfig_lr (lr : ℝ) : (dqnAdamConfig lr).lr = lr := by rfl
@[simp, grind =] lemma dqnAdamConfig_beta1 (lr : ℝ) : (dqnAdamConfig lr).beta1 = 9 / 10 := by rfl
@[simp, grind =] lemma dqnAdamConfig_beta2 (lr : ℝ) :
    (dqnAdamConfig lr).beta2 = 999 / 1000 := by rfl
@[simp, grind =] lemma dqnAdamConfig_eps (lr : ℝ) :
    (dqnAdamConfig lr).eps = (10 : ℝ)⁻¹ ^ 8 := by rfl

/-- `dqnAdamConfig lr` satisfies `Optimization.AdamParams.IsAdmissible` if and only if $0 <
\text{lr}$. -/
theorem dqnAdamConfig_isAdmissible_iff (lr : ℝ) :
    (dqnAdamConfig lr).IsAdmissible ↔ 0 < lr := by
  rw [Optimization.AdamParams.isAdmissible_iff, dqnAdamConfig_def]
  constructor
  · exact fun h ↦ h.1
  · intro hlr; refine ⟨hlr, ?_⟩; norm_num

/-- Every strictly positive learning rate yields an admissible `dqnAdamConfig`. -/
theorem dqnAdamConfig_isAdmissible {lr : ℝ} (hlr : 0 < lr) :
    (dqnAdamConfig lr).IsAdmissible :=
  (dqnAdamConfig_isAdmissible_iff lr).mpr hlr

/-- Admissibility of `dqnAdamConfig` at the experimental learning rate $\lambda = 5 \times 10^{-4}$.
-/
theorem dqnAdamConfig_hyper_isAdmissible :
    (dqnAdamConfig (5 * (10 : ℝ)⁻¹ ^ 4)).IsAdmissible :=
  dqnAdamConfig_isAdmissible (by norm_num)

/-- Single Adam parameter update step on trainable parameter vector `w : ι → ℝ` driven by loss
gradient map `gradLoss`. -/
def nqrddqnAdamUpdate {ι : Type*} (cfg : Optimization.AdamParams)
    (st : Optimization.AdamState ι) (gradLoss : (ι → ℝ) → (ι → ℝ)) :
    Optimization.AdamState ι :=
  Optimization.adamStep cfg st (gradLoss st.params)
lemma nqrddqnAdamUpdate_def {ι : Type*} (cfg : Optimization.AdamParams)
    (st : Optimization.AdamState ι) (gradLoss : (ι → ℝ) → (ι → ℝ)) :
    nqrddqnAdamUpdate cfg st gradLoss = Optimization.adamStep cfg st (gradLoss st.params) := by
  rfl
@[simp, grind =] lemma nqrddqnAdamUpdate_step {ι : Type*} (cfg : Optimization.AdamParams)
    (st : Optimization.AdamState ι) (gradLoss : (ι → ℝ) → (ι → ℝ)) :
    (nqrddqnAdamUpdate cfg st gradLoss).step = st.step + 1 := by rfl
@[simp, grind =] lemma nqrddqnAdamUpdate_firstMoment {ι : Type*}
    (cfg : Optimization.AdamParams) (st : Optimization.AdamState ι)
    (gradLoss : (ι → ℝ) → (ι → ℝ)) (i : ι) :
    (nqrddqnAdamUpdate cfg st gradLoss).firstMoment i =
      cfg.beta1 * st.firstMoment i + (1 - cfg.beta1) * gradLoss st.params i := by rfl
@[simp, grind =] lemma nqrddqnAdamUpdate_secondMoment {ι : Type*}
    (cfg : Optimization.AdamParams) (st : Optimization.AdamState ι)
    (gradLoss : (ι → ℝ) → (ι → ℝ)) (i : ι) :
    (nqrddqnAdamUpdate cfg st gradLoss).secondMoment i =
      cfg.beta2 * st.secondMoment i + (1 - cfg.beta2) * (gradLoss st.params i) ^ 2 := by rfl

/-- Bias-corrected moment form of the parameter update in `nqrddqnAdamUpdate`. -/
theorem nqrddqnAdamUpdate_params_eq_hat {ι : Type*} (cfg : Optimization.AdamParams)
    (st : Optimization.AdamState ι) (gradLoss : (ι → ℝ) → (ι → ℝ)) (i : ι) :
    (nqrddqnAdamUpdate cfg st gradLoss).params i = st.params i - cfg.lr *
      (Optimization.adamFirstMomentHat cfg (nqrddqnAdamUpdate cfg st gradLoss) i /
        (Real.sqrt (Optimization.adamSecondMomentHat cfg
          (nqrddqnAdamUpdate cfg st gradLoss) i) + cfg.eps)) := by rfl

/-- General per-coordinate parameter-step bound for `nqrddqnAdamUpdate` under admissible Adam
hyperparameters. -/
theorem abs_nqrddqnAdamUpdate_params_sub_le {ι : Type*} {cfg : Optimization.AdamParams}
    (hcfg : cfg.IsAdmissible) (st : Optimization.AdamState ι)
    (gradLoss : (ι → ℝ) → (ι → ℝ)) (i : ι) :
    |(nqrddqnAdamUpdate cfg st gradLoss).params i - st.params i| ≤
      cfg.lr * |Optimization.adamFirstMomentHat cfg (nqrddqnAdamUpdate cfg st gradLoss) i| /
        cfg.eps :=
  Optimization.abs_adamStep_params_sub_le cfg st (gradLoss st.params) i hcfg

/-- Strict per-coordinate displacement bound $|w_1(i) - w_0(i)| < \lambda$ from `AdamState.init w₀`,
showing that learning rate `cfg.lr` bounds the magnitude of Adam gradient updates. -/
theorem abs_nqrddqnAdamUpdate_params_sub_lt {ι : Type*} {cfg : Optimization.AdamParams}
    (hcfg : cfg.IsAdmissible) (w₀ : ι → ℝ) (gradLoss : (ι → ℝ) → (ι → ℝ)) (i : ι) :
    |(nqrddqnAdamUpdate cfg (Optimization.AdamState.init w₀) gradLoss).params i - w₀ i| <
      cfg.lr :=
  Optimization.abs_adamStep_init_params_sub_lt cfg w₀ (gradLoss w₀) i hcfg

/-- Concrete Adam update on an $N$-quantile location vector $\psi \in \mathbb{R}^N$ driven by the
analytical coordinate gradient `nqrddqnCoordGrad α κ y₁ yₙ`. -/
def nqrddqnQuantileAdamUpdate {N : ℕ} (cfg : Optimization.AdamParams) (α κ : ℝ)
    (y₁ yₙ : Fin N → ℝ) (st : Optimization.AdamState (Fin N)) :
    Optimization.AdamState (Fin N) :=
  nqrddqnAdamUpdate cfg st (nqrddqnCoordGrad α κ y₁ yₙ)
lemma nqrddqnQuantileAdamUpdate_def {N : ℕ} (cfg : Optimization.AdamParams) (α κ : ℝ)
    (y₁ yₙ : Fin N → ℝ) (st : Optimization.AdamState (Fin N)) :
    nqrddqnQuantileAdamUpdate cfg α κ y₁ yₙ st =
      nqrddqnAdamUpdate cfg st (nqrddqnCoordGrad α κ y₁ yₙ) := by rfl

/-- Exact derivative, closed-form first-step update, and strict $\lambda$-displacement bound for
`nqrddqnQuantileAdamUpdate (dqnAdamConfig lr)`. -/
theorem nqrddqnQuantileAdamUpdate_init_step {N : ℕ} {lr : ℝ} (hlr : 0 < lr) (α : ℝ)
    {κ : ℝ} (hκ : 0 ≤ κ) (y₁ yₙ ψ₀ : Fin N → ℝ) (i : Fin N) :
    let st₁ := nqrddqnQuantileAdamUpdate (dqnAdamConfig lr) α κ y₁ yₙ
      (Optimization.AdamState.init ψ₀)
    HasDerivAt (fun x ↦ nqrddqnLoss α κ y₁ yₙ (Function.update ψ₀ i x))
      (nqrddqnCoordGrad α κ y₁ yₙ ψ₀ i) (ψ₀ i) ∧
    st₁.params i = ψ₀ i - lr * (nqrddqnCoordGrad α κ y₁ yₙ ψ₀ i /
      (|nqrddqnCoordGrad α κ y₁ yₙ ψ₀ i| + (10 : ℝ)⁻¹ ^ 8)) ∧
    |st₁.params i - ψ₀ i| < lr := by
  dsimp only
  have hcfg := dqnAdamConfig_isAdmissible hlr
  refine ⟨hasDerivAt_nqrddqnLoss_coord α hκ y₁ yₙ ψ₀ i, ?_, ?_⟩
  · simpa [nqrddqnQuantileAdamUpdate_def, nqrddqnAdamUpdate_def] using
      Optimization.adamStep_init_params (dqnAdamConfig lr) ψ₀
        (nqrddqnCoordGrad α κ y₁ yₙ ψ₀) i hcfg.beta1_lt_one.ne hcfg.beta2_lt_one.ne
  · exact abs_nqrddqnAdamUpdate_params_sub_lt hcfg ψ₀ (nqrddqnCoordGrad α κ y₁ yₙ) i

/-- Under the experimental hyperparameters ($\lambda = 5 \times 10^{-4}$, $\alpha = 1$,
$\kappa = 1$), `nqrddqnQuantileAdamUpdate` from $\psi_0 = 0$ toward unit targets $y_1 = y_n = 1$
strictly increases every quantile coordinate within $(0, 5 \times 10^{-4})$. -/
theorem nqrddqnQuantileAdamUpdate_hyper_pos_lt {N : ℕ} (i : Fin N) :
    let st₁ := nqrddqnQuantileAdamUpdate (dqnAdamConfig (5 * (10 : ℝ)⁻¹ ^ 4)) 1 1
      (fun _ : Fin N ↦ 1) (fun _ : Fin N ↦ 1) (Optimization.AdamState.init 0)
    0 < st₁.params i ∧ st₁.params i < 5 * (10 : ℝ)⁻¹ ^ 4 := by
  dsimp only
  have hlr : (0 : ℝ) < 5 * (10 : ℝ)⁻¹ ^ 4 := by norm_num
  obtain ⟨_, hparam, hbound⟩ := nqrddqnQuantileAdamUpdate_init_step hlr 1
    (by norm_num : (0 : ℝ) ≤ 1) (fun _ : Fin N ↦ 1) (fun _ : Fin N ↦ 1) 0 i
  have hτ : 0 < midQuantileLevel N i := (midQuantileLevel_mem_Ioo N i).1
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.2)
  have hgrad : nqrddqnCoordGrad 1 1 (fun _ : Fin N ↦ 1) (fun _ : Fin N ↦ 1) 0 i =
      -2 * midQuantileLevel N i := by
    rw [nqrddqnCoordGrad_def]
    simp only [Pi.zero_apply, sub_zero, huberDeriv_of_abs_le (by norm_num : |(1 : ℝ)| ≤ 1),
      quantileWeight_of_nonneg (by norm_num : (0 : ℝ) ≤ 1), abs_of_pos hτ, mul_one,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hN.ne']; ring
  have hg_neg : nqrddqnCoordGrad 1 1 (fun _ : Fin N ↦ 1) (fun _ : Fin N ↦ 1) 0 i < 0 := by
    linarith
  have hpos : 0 < (nqrddqnQuantileAdamUpdate (dqnAdamConfig (5 * (10 : ℝ)⁻¹ ^ 4)) 1 1
      (fun _ : Fin N ↦ 1) (fun _ : Fin N ↦ 1) (Optimization.AdamState.init 0)).params i := by
    rw [hparam, Pi.zero_apply, zero_sub, neg_pos]
    exact mul_neg_of_pos_of_neg hlr
      (div_neg_of_neg_of_pos hg_neg (add_pos_of_pos_of_nonneg (abs_pos.mpr hg_neg.ne)
        (by positivity)))
  exact ⟨hpos, (le_abs_self _).trans_lt (by simpa [Pi.zero_apply, sub_zero] using hbound)⟩

/-- Periodic target-network synchronization predicate (`episode % P = 0`). -/
def shouldSyncTargetNet (P episode : ℕ) : Bool := decide (episode % P = 0)
lemma shouldSyncTargetNet_def (P episode : ℕ) :
    shouldSyncTargetNet P episode = decide (episode % P = 0) := by rfl
@[simp] lemma shouldSyncTargetNet_iff (P episode : ℕ) :
    shouldSyncTargetNet P episode = true ↔ episode % P = 0 := by simp [shouldSyncTargetNet_def]

/-- Target-network weight update copying `wOnline` into `wTarget` whenever `episode % P = 0`. -/
def syncTargetParams {W : Type*} (P episode : ℕ) (wOnline wTarget : W) : W :=
  if shouldSyncTargetNet P episode then wOnline else wTarget
lemma syncTargetParams_def {W : Type*} (P episode : ℕ) (wOnline wTarget : W) :
    syncTargetParams P episode wOnline wTarget =
      if shouldSyncTargetNet P episode then wOnline else wTarget := by rfl
@[simp] theorem syncTargetParams_mul_period {W : Type*} (P k : ℕ) (wOnline wTarget : W) :
    syncTargetParams P (k * P) wOnline wTarget = wOnline := by
  simp [syncTargetParams_def, shouldSyncTargetNet_def, Nat.mul_mod_left]

end Papers.arxiv_2105_15119
end
