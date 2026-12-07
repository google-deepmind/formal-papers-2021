module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saskia Dietze, Martin A. Grepl, "Reduced
   Order Model Predictive Control for Parametrized Parabolic Partial Differential Equations",
   arXiv:2111.00597, https://arxiv.org/abs/2111.00597. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_00597.CostErrorBounds
public import PaperLib.Analysis.ODE.ControlBarrier
public import PaperLib.Dynamics.HybridSystem.Stability

/-!
# MPC Infinite-Horizon Suboptimality and Relaxed Dynamic Programming Stability

Formalizes Sections 1.5 and 5.1.3 of Saskia Dietze and Martin A. Grepl, *"Reduced Order Model
Predictive Control for Parametrized Parabolic Partial Differential Equations"*
(`arXiv:2111.00597v2`, updated `2022-10-25`, compiled source `rb_mpc_arxiv.tex`), under standard
Lean axioms:

- Discrete infinite-horizon cost `infiniteCost` (`eq:FE_Cost_func`), infinite-horizon optimal value
  `infiniteOptimalValue`, and closed-loop infinite cost `closedLoopInfiniteCost`.
- Proposition 1.8 (`prop:RelaxedDPP`): relaxed dynamic programming infinite-horizon suboptimality
  and global asymptotic stability (`Dynamics.invClassKInf` overshoot + `Filter.Tendsto`), in
  trajectory-wise, global tracking, and autonomous forms.
- Multi-step MPC (`rem:Multistep_Definition`, `eq:Multistep_Lyapunov`), exponential controllability
  and Bellman shift bounds (Remark lines 518–524), and `feSuboptimalityDegree` (Section 5.1.3).
-/

public section

noncomputable section

open scoped InnerProductSpace BigOperators ENNReal Topology

namespace Papers.arxiv_2111_00597

namespace ParabolicOcp

variable {Y H H_D : Type*} {m K : ℕ}
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable [NormedAddCommGroup H_D] [InnerProductSpace ℝ H_D]
variable (S : ParabolicOcp Y H H_D m)

/-! ### 1. Discrete Infinite-Horizon Cost and Optimal Value Function -/

/-- Discrete infinite-horizon cost `J_∞(y, u; μ)` (`eq:FE_Cost_func`), valued in `ℝ≥0∞`. -/
def infiniteCost (y_d : ℕ → Y) (u_d : ℕ → EuclideanSpace ℝ (Fin m))
    (y : ℕ → Y) (u : ℕ → EuclideanSpace ℝ (Fin m)) : ℝ≥0∞ :=
  ∑' k : ℕ, ENNReal.ofReal (S.runningCost (y_d k) (u_d k) (y k) (u k))

theorem infiniteCost_def (y_d : ℕ → Y) (u_d : ℕ → EuclideanSpace ℝ (Fin m))
    (y : ℕ → Y) (u : ℕ → EuclideanSpace ℝ (Fin m)) : S.infiniteCost y_d u_d y u =
      ∑' k : ℕ, ENNReal.ofReal (S.runningCost (y_d k) (u_d k) (y k) (u k)) := by rfl

/-- Infinite-horizon optimal value function `J_∞*(y₀; μ)` (`dfntn` line 456). -/
def infiniteOptimalValue (U_step : Set (EuclideanSpace ℝ (Fin m)))
    (y_d : ℕ → Y) (u_d : ℕ → EuclideanSpace ℝ (Fin m)) (y₀ : Y) : ℝ≥0∞ :=
  ⨅ u ∈ {u : ℕ → EuclideanSpace ℝ (Fin m) | ∀ k, u k ∈ U_step},
    S.infiniteCost y_d u_d (S.infiniteStateTrajectory y₀ u) u

theorem infiniteOptimalValue_def (U_step : Set (EuclideanSpace ℝ (Fin m)))
    (y_d : ℕ → Y) (u_d : ℕ → EuclideanSpace ℝ (Fin m)) (y₀ : Y) :
    S.infiniteOptimalValue U_step y_d u_d y₀ =
      ⨅ u ∈ {u : ℕ → EuclideanSpace ℝ (Fin m) | ∀ k, u k ∈ U_step},
        S.infiniteCost y_d u_d (S.infiniteStateTrajectory y₀ u) u := by rfl

theorem infiniteOptimalValue_le_infiniteCost {U_step : Set (EuclideanSpace ℝ (Fin m))}
    (y_d : ℕ → Y) (u_d : ℕ → EuclideanSpace ℝ (Fin m)) (y₀ : Y)
    {u : ℕ → EuclideanSpace ℝ (Fin m)} (hu : ∀ k, u k ∈ U_step) :
    S.infiniteOptimalValue U_step y_d u_d y₀ ≤
      S.infiniteCost y_d u_d (S.infiniteStateTrajectory y₀ u) u := by
  rw [infiniteOptimalValue_def]; exact biInf_le _ hu

/-- Closed-loop infinite-horizon cost `J_∞^κ(y₀; μ) = J_∞(y_κ, κ(y_κ); μ)` (line 471). -/
def closedLoopInfiniteCost (κ : Y → EuclideanSpace ℝ (Fin m))
    (y_d : ℕ → Y) (u_d : ℕ → EuclideanSpace ℝ (Fin m)) (y₀ : Y) : ℝ≥0∞ :=
  S.infiniteCost y_d u_d (S.closedLoopTrajectory κ y₀) (fun k ↦ κ (S.closedLoopTrajectory κ y₀ k))

theorem closedLoopInfiniteCost_def (κ : Y → EuclideanSpace ℝ (Fin m))
    (y_d : ℕ → Y) (u_d : ℕ → EuclideanSpace ℝ (Fin m)) (y₀ : Y) :
    S.closedLoopInfiniteCost κ y_d u_d y₀ = S.infiniteCost y_d u_d (S.closedLoopTrajectory κ y₀)
      (fun k ↦ κ (S.closedLoopTrajectory κ y₀ k)) := by rfl

theorem infiniteOptimalValue_le_closedLoopInfiniteCost_along
    {U_step : Set (EuclideanSpace ℝ (Fin m))} {κ : Y → EuclideanSpace ℝ (Fin m)}
    (y_d : ℕ → Y) (u_d : ℕ → EuclideanSpace ℝ (Fin m)) (y₀ : Y)
    (hκ : ∀ k, κ (S.closedLoopTrajectory κ y₀ k) ∈ U_step) :
    S.infiniteOptimalValue U_step y_d u_d y₀ ≤ S.closedLoopInfiniteCost κ y_d u_d y₀ := by
  let u_κ : ℕ → EuclideanSpace ℝ (Fin m) := fun k ↦ κ (S.closedLoopTrajectory κ y₀ k)
  rw [closedLoopInfiniteCost_def]
  change S.infiniteOptimalValue U_step y_d u_d y₀ ≤ S.infiniteCost y_d u_d _ u_κ
  rw [S.closedLoopTrajectory_eq_infiniteStateTrajectory κ y₀]
  exact S.infiniteOptimalValue_le_infiniteCost y_d u_d y₀ hκ

theorem infiniteOptimalValue_le_closedLoopInfiniteCost
    {U_step : Set (EuclideanSpace ℝ (Fin m))} {κ : Y → EuclideanSpace ℝ (Fin m)}
    (hκ : ∀ y, κ y ∈ U_step) (y_d : ℕ → Y) (u_d : ℕ → EuclideanSpace ℝ (Fin m)) (y₀ : Y) :
    S.infiniteOptimalValue U_step y_d u_d y₀ ≤ S.closedLoopInfiniteCost κ y_d u_d y₀ :=
  S.infiniteOptimalValue_le_closedLoopInfiniteCost_along y_d u_d y₀ fun _ ↦ hκ _

/-! ### 2. Proposition 1.8: Relaxed Dynamic Programming Suboptimality and GAS -/

section RelaxedDpp

variable {U_step : Set (EuclideanSpace ℝ (Fin m))} {κ : Y → EuclideanSpace ℝ (Fin m)}
variable {y_d : ℕ → Y} {u_d u : ℕ → EuclideanSpace ℝ (Fin m)} {y₀ : Y} {ω : ℝ} {ρ₁ ρ₂ ρ₃ : ℝ → ℝ}

/-- Telescoping finite-sum Lyapunov bound along `S.infiniteStateTrajectory y₀ u`. -/
theorem infiniteTrajectory_lyapunov_add_sum_le {V : ℕ → ℝ}
    (hlyap : ∀ k, V (k + 1) +
      ω * S.runningCost (y_d k) (u_d k) (S.infiniteStateTrajectory y₀ u k) (u k) ≤ V k) (M : ℕ) :
    V M + ω * ∑ k ∈ Finset.range M,
      S.runningCost (y_d k) (u_d k) (S.infiniteStateTrajectory y₀ u k) (u k) ≤ V 0 := by
  induction M with
  | zero => simp
  | succ M ih => rw [Finset.sum_range_succ, mul_add]; linarith [hlyap M]

theorem infiniteTrajectory_mul_sum_runningCost_le {V : ℕ → ℝ} (hV_nonneg : ∀ k, 0 ≤ V k)
    (hlyap : ∀ k, V (k + 1) +
      ω * S.runningCost (y_d k) (u_d k) (S.infiniteStateTrajectory y₀ u k) (u k) ≤ V k) (M : ℕ) :
    ω * ∑ k ∈ Finset.range M,
      S.runningCost (y_d k) (u_d k) (S.infiniteStateTrajectory y₀ u k) (u k) ≤ V 0 := by
  linarith [S.infiniteTrajectory_lyapunov_add_sum_le hlyap M, hV_nonneg M]

/-- Infinite-horizon `ℝ≥0∞` suboptimality along any admissible rollout satisfying a telescoping
Lyapunov inequality. -/
theorem infiniteTrajectory_suboptimality {V : ℕ → ℝ} (hω : ω ∈ Set.Ioc (0 : ℝ) 1)
    (hu : ∀ k, u k ∈ U_step) (hV_nonneg : ∀ k, 0 ≤ V k)
    (hlyap : ∀ k, V (k + 1) +
      ω * S.runningCost (y_d k) (u_d k) (S.infiniteStateTrajectory y₀ u k) (u k) ≤ V k) :
    ENNReal.ofReal ω * S.infiniteOptimalValue U_step y_d u_d y₀ ≤
        ENNReal.ofReal ω * S.infiniteCost y_d u_d (S.infiniteStateTrajectory y₀ u) u ∧
      ENNReal.ofReal ω * S.infiniteCost y_d u_d (S.infiniteStateTrajectory y₀ u) u ≤
        ENNReal.ofReal (V 0) := by
  refine ⟨mul_le_mul_right (S.infiniteOptimalValue_le_infiniteCost y_d u_d y₀ hu) _, ?_⟩
  rw [infiniteCost_def, ← ENNReal.tsum_mul_left, ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun M ↦ ?_
  simp_rw [← ENNReal.ofReal_mul hω.1.le]
  rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦
    mul_nonneg hω.1.le (S.runningCost_nonneg _ _ _ _), ← Finset.mul_sum]
  exact ENNReal.ofReal_le_ofReal (S.infiniteTrajectory_mul_sum_runningCost_le hV_nonneg hlyap M)

/-- The composite overshoot gain `r ↦ invClassKInf ρ₂ hρ₂ (ρ₁ r)` belongs to class `𝒦_∞`. -/
theorem isClassKInf_overshootGain (hρ₁ : ODE.IsClassKInf ρ₁) (hρ₂ : ODE.IsClassKInf ρ₂) :
    ODE.IsClassKInf (fun r ↦ Dynamics.invClassKInf ρ₂ hρ₂ (ρ₁ r)) :=
  (Dynamics.isClassKInf_invClassKInf hρ₂).comp hρ₁

/-- Global asymptotic stability (`𝒦_∞` overshoot bound + convergence to `0`) along any discrete
rollout satisfying a relaxed dynamic programming Lyapunov inequality. -/
theorem infiniteTrajectory_globalAsymptoticStability {V : ℕ → ℝ} (hω : ω ∈ Set.Ioc (0 : ℝ) 1)
    (hρ₁ : ODE.IsClassKInf ρ₁) (hρ₂ : ODE.IsClassKInf ρ₂) (hρ₃ : ODE.IsClassKInf ρ₃)
    (hlyap : ∀ k, V (k + 1) +
      ω * S.runningCost (y_d k) (u_d k) (S.infiniteStateTrajectory y₀ u k) (u k) ≤ V k)
    (hV_upper : V 0 ≤ ρ₁ ‖y₀ - y_d 0‖)
    (hV_lower : ∀ k, ρ₂ ‖S.infiniteStateTrajectory y₀ u k - y_d k‖ ≤ V k)
    (hl_lower : ∀ k, ρ₃ ‖S.infiniteStateTrajectory y₀ u k - y_d k‖ ≤
      S.runningCost (y_d k) (u_d k) (S.infiniteStateTrajectory y₀ u k) (u k)) :
    (∀ k : ℕ, ‖S.infiniteStateTrajectory y₀ u k - y_d k‖ ≤
        Dynamics.invClassKInf ρ₂ hρ₂ (ρ₁ ‖y₀ - y_d 0‖)) ∧
      Filter.Tendsto (fun k ↦ ‖S.infiniteStateTrajectory y₀ u k - y_d k‖)
        Filter.atTop (nhds 0) := by
  have hV_nn : ∀ k, 0 ≤ V k := fun k ↦ (hρ₂.isClassK.nonneg (norm_nonneg _)).trans (hV_lower k)
  refine ⟨fun k ↦ ?_, ?_⟩
  · have hsum_nn : 0 ≤ ω * ∑ j ∈ Finset.range k,
        S.runningCost (y_d j) (u_d j) (S.infiniteStateTrajectory y₀ u j) (u j) :=
      mul_nonneg hω.1.le (Finset.sum_nonneg fun j _ ↦ S.runningCost_nonneg _ _ _ _)
    have hVk_le : V k ≤ V 0 := by linarith [S.infiniteTrajectory_lyapunov_add_sum_le hlyap k]
    exact Dynamics.le_invClassKInf_of_le hρ₂ (norm_nonneg _)
      (hρ₁.isClassK.nonneg (norm_nonneg _)) ((hV_lower k).trans (hVk_le.trans hV_upper))
  · have hsum_ρ₃ : Summable (fun k ↦ ρ₃ ‖S.infiniteStateTrajectory y₀ u k - y_d k‖) := by
      refine summable_of_sum_range_le (c := V 0 / ω)
        (fun k ↦ hρ₃.isClassK.nonneg (norm_nonneg _)) fun M ↦ ?_
      rw [le_div_iff₀' hω.1]
      calc ω * ∑ k ∈ Finset.range M, ρ₃ ‖S.infiniteStateTrajectory y₀ u k - y_d k‖
          ≤ ω * ∑ k ∈ Finset.range M,
              S.runningCost (y_d k) (u_d k) (S.infiniteStateTrajectory y₀ u k) (u k) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hl_lower k) hω.1.le
        _ ≤ V 0 := S.infiniteTrajectory_mul_sum_runningCost_le hV_nn hlyap M
    have htend_ρ₃ := hsum_ρ₃.tendsto_atTop_zero
    rw [Metric.tendsto_atTop] at htend_ρ₃ ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := htend_ρ₃ (ρ₃ ε) (hρ₃.isClassK.pos hε)
    refine ⟨N, fun k hk ↦ ?_⟩
    have hk_lt : ρ₃ ‖S.infiniteStateTrajectory y₀ u k - y_d k‖ < ρ₃ ε := by
      have hd := hN k hk
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hρ₃.isClassK.nonneg (norm_nonneg _))] at hd
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    exact hρ₃.isClassK.lt_of_apply_lt (norm_nonneg _) hε.le hk_lt

/-- Finite-sum closed-loop running-cost bound from the relaxed dynamic programming inequality. -/
theorem mul_sum_runningCost_le_of_lyapunov {V : ℕ → Y → ℝ}
    (hV_nonneg : ∀ k, 0 ≤ V k (S.closedLoopTrajectory κ y₀ k))
    (hlyap : ∀ k, V (k + 1) (S.closedLoopTrajectory κ y₀ (k + 1)) +
      ω * S.runningCost (y_d k) (u_d k) (S.closedLoopTrajectory κ y₀ k)
        (κ (S.closedLoopTrajectory κ y₀ k)) ≤ V k (S.closedLoopTrajectory κ y₀ k)) (M : ℕ) :
    ω * ∑ k ∈ Finset.range M, S.runningCost (y_d k) (u_d k) (S.closedLoopTrajectory κ y₀ k)
      (κ (S.closedLoopTrajectory κ y₀ k)) ≤ V 0 y₀ := by
  let u_κ : ℕ → EuclideanSpace ℝ (Fin m) := fun k ↦ κ (S.closedLoopTrajectory κ y₀ k)
  have heq : S.closedLoopTrajectory κ y₀ = S.infiniteStateTrajectory y₀ u_κ :=
    S.closedLoopTrajectory_eq_infiniteStateTrajectory κ y₀
  have h := S.infiniteTrajectory_mul_sum_runningCost_le (u := u_κ)
    (V := fun k ↦ V k (S.closedLoopTrajectory κ y₀ k)) hV_nonneg
    (fun k ↦ by dsimp only [u_κ]; rw [← heq]; exact hlyap k) M
  simpa only [u_κ, ← heq, closedLoopTrajectory_zero] using h

/-- **Proposition 1.8 (Trajectory-wise Suboptimality, `prop:RelaxedDPP` & Section 3.3 L956)**. -/
theorem relaxedDpp_suboptimality_along {V : ℕ → Y → ℝ} (hω : ω ∈ Set.Ioc (0 : ℝ) 1)
    (hκ : ∀ k, κ (S.closedLoopTrajectory κ y₀ k) ∈ U_step)
    (hV_nonneg : ∀ k, 0 ≤ V k (S.closedLoopTrajectory κ y₀ k))
    (hlyap : ∀ k, V (k + 1) (S.closedLoopTrajectory κ y₀ (k + 1)) +
      ω * S.runningCost (y_d k) (u_d k) (S.closedLoopTrajectory κ y₀ k)
        (κ (S.closedLoopTrajectory κ y₀ k)) ≤ V k (S.closedLoopTrajectory κ y₀ k)) :
    ENNReal.ofReal ω * S.infiniteOptimalValue U_step y_d u_d y₀ ≤
        ENNReal.ofReal ω * S.closedLoopInfiniteCost κ y_d u_d y₀ ∧
      ENNReal.ofReal ω * S.closedLoopInfiniteCost κ y_d u_d y₀ ≤ ENNReal.ofReal (V 0 y₀) := by
  let u_κ : ℕ → EuclideanSpace ℝ (Fin m) := fun k ↦ κ (S.closedLoopTrajectory κ y₀ k)
  have heq : S.closedLoopTrajectory κ y₀ = S.infiniteStateTrajectory y₀ u_κ :=
    S.closedLoopTrajectory_eq_infiniteStateTrajectory κ y₀
  have h := S.infiniteTrajectory_suboptimality (U_step := U_step) (u := u_κ)
    (V := fun k ↦ V k (S.closedLoopTrajectory κ y₀ k)) hω hκ hV_nonneg
    fun k ↦ by dsimp only [u_κ]; rw [← heq]; exact hlyap k
  have hcost : S.closedLoopInfiniteCost κ y_d u_d y₀ =
      S.infiniteCost y_d u_d (S.infiniteStateTrajectory y₀ u_κ) u_κ := by
    rw [closedLoopInfiniteCost_def]; change S.infiniteCost y_d u_d _ u_κ = _; rw [heq]
  simpa only [← hcost, closedLoopTrajectory_zero] using h

/-- **Proposition 1.8 (Global Suboptimality, `prop:RelaxedDPP` L475–491)**. -/
theorem relaxedDpp_suboptimality {V : ℕ → Y → ℝ} (hω : ω ∈ Set.Ioc (0 : ℝ) 1)
    (hκ : ∀ y, κ y ∈ U_step) (hV_nonneg : ∀ k y, 0 ≤ V k y)
    (hlyap : ∀ k y,
      V (k + 1) (S.stateStep y (κ y)) + ω * S.runningCost (y_d k) (u_d k) y (κ y) ≤ V k y)
    (y₀ : Y) :
    ENNReal.ofReal ω * S.infiniteOptimalValue U_step y_d u_d y₀ ≤
        ENNReal.ofReal ω * S.closedLoopInfiniteCost κ y_d u_d y₀ ∧
      ENNReal.ofReal ω * S.closedLoopInfiniteCost κ y_d u_d y₀ ≤ ENNReal.ofReal (V 0 y₀) := by
  exact S.relaxedDpp_suboptimality_along hω (fun _ ↦ hκ _) (fun k ↦ hV_nonneg k _) fun k ↦ by
    rw [S.closedLoopTrajectory_succ]; exact hlyap k _

/-- **Proposition 1.8 (Trajectory-wise Global Asymptotic Stability, `prop:RelaxedDPP` & L956)**. -/
theorem relaxedDpp_globalAsymptoticStability_along {V : ℕ → Y → ℝ} (hω : ω ∈ Set.Ioc (0 : ℝ) 1)
    (hρ₁ : ODE.IsClassKInf ρ₁) (hρ₂ : ODE.IsClassKInf ρ₂) (hρ₃ : ODE.IsClassKInf ρ₃)
    (hlyap : ∀ k, V (k + 1) (S.closedLoopTrajectory κ y₀ (k + 1)) +
      ω * S.runningCost (y_d k) (u_d k) (S.closedLoopTrajectory κ y₀ k)
        (κ (S.closedLoopTrajectory κ y₀ k)) ≤ V k (S.closedLoopTrajectory κ y₀ k))
    (hV_upper : V 0 y₀ ≤ ρ₁ ‖y₀ - y_d 0‖)
    (hV_lower : ∀ k, ρ₂ ‖S.closedLoopTrajectory κ y₀ k - y_d k‖ ≤
      V k (S.closedLoopTrajectory κ y₀ k))
    (hl_lower : ∀ k, ρ₃ ‖S.closedLoopTrajectory κ y₀ k - y_d k‖ ≤
      S.runningCost (y_d k) (u_d k) (S.closedLoopTrajectory κ y₀ k)
        (κ (S.closedLoopTrajectory κ y₀ k))) :
    (∀ k : ℕ, ‖S.closedLoopTrajectory κ y₀ k - y_d k‖ ≤
        Dynamics.invClassKInf ρ₂ hρ₂ (ρ₁ ‖y₀ - y_d 0‖)) ∧
      Filter.Tendsto (fun k ↦ ‖S.closedLoopTrajectory κ y₀ k - y_d k‖)
        Filter.atTop (nhds 0) := by
  let u_κ : ℕ → EuclideanSpace ℝ (Fin m) := fun k ↦ κ (S.closedLoopTrajectory κ y₀ k)
  have heq : S.closedLoopTrajectory κ y₀ = S.infiniteStateTrajectory y₀ u_κ :=
    S.closedLoopTrajectory_eq_infiniteStateTrajectory κ y₀
  have h := S.infiniteTrajectory_globalAsymptoticStability (u := u_κ)
    (V := fun k ↦ V k (S.closedLoopTrajectory κ y₀ k)) hω hρ₁ hρ₂ hρ₃
    (fun k ↦ by dsimp only [u_κ]; rw [← heq]; exact hlyap k)
    (by simpa only [closedLoopTrajectory_zero] using hV_upper)
    (fun k ↦ by rw [← heq]; exact hV_lower k)
    (fun k ↦ by dsimp only [u_κ]; rw [← heq]; exact hl_lower k)
  simpa only [← heq] using h

/-- **Proposition 1.8 (Global Asymptotic Stability, `prop:RelaxedDPP`, `eq:AsympStabCond`)**. -/
theorem relaxedDpp_globalAsymptoticStability {V : ℕ → Y → ℝ} (hω : ω ∈ Set.Ioc (0 : ℝ) 1)
    (hκ : ∀ y, κ y ∈ U_step)
    (hρ₁ : ODE.IsClassKInf ρ₁) (hρ₂ : ODE.IsClassKInf ρ₂) (hρ₃ : ODE.IsClassKInf ρ₃)
    (hlyap : ∀ k y,
      V (k + 1) (S.stateStep y (κ y)) + ω * S.runningCost (y_d k) (u_d k) y (κ y) ≤ V k y)
    (hV_upper : ∀ k y, V k y ≤ ρ₁ ‖y - y_d k‖) (hV_lower : ∀ k y, ρ₂ ‖y - y_d k‖ ≤ V k y)
    (hl_lower : ∀ k y, ∀ u ∈ U_step, ρ₃ ‖y - y_d k‖ ≤ S.runningCost (y_d k) (u_d k) y u)
    (y₀ : Y) :
    (ENNReal.ofReal ω * S.infiniteOptimalValue U_step y_d u_d y₀ ≤
        ENNReal.ofReal ω * S.closedLoopInfiniteCost κ y_d u_d y₀ ∧
      ENNReal.ofReal ω * S.closedLoopInfiniteCost κ y_d u_d y₀ ≤ ENNReal.ofReal (V 0 y₀)) ∧
    (∀ k : ℕ, ‖S.closedLoopTrajectory κ y₀ k - y_d k‖ ≤
        Dynamics.invClassKInf ρ₂ hρ₂ (ρ₁ ‖y₀ - y_d 0‖)) ∧
      Filter.Tendsto (fun k ↦ ‖S.closedLoopTrajectory κ y₀ k - y_d k‖)
        Filter.atTop (nhds 0) := by
  have hV_nn : ∀ k y, 0 ≤ V k y := fun k y ↦
    (hρ₂.isClassK.nonneg (norm_nonneg _)).trans (hV_lower k y)
  exact ⟨S.relaxedDpp_suboptimality hω hκ hV_nn hlyap y₀,
    S.relaxedDpp_globalAsymptoticStability_along hω hρ₁ hρ₂ hρ₃
      (fun k ↦ by rw [S.closedLoopTrajectory_succ]; exact hlyap k _)
      (hV_upper 0 y₀) (fun k ↦ hV_lower k _) (fun k ↦ hl_lower k _ _ (hκ _))⟩

/-- Autonomous specialization of `relaxedDpp_suboptimality` (`eq:LyapunovIneq` verbatim). -/
theorem relaxedDpp_suboptimality_autonomous {V : Y → ℝ} (hω : ω ∈ Set.Ioc (0 : ℝ) 1)
    (hκ : ∀ y, κ y ∈ U_step) (hV_nonneg : ∀ y, 0 ≤ V y)
    (hlyap : ∀ k y, V (S.stateStep y (κ y)) + ω * S.runningCost (y_d k) (u_d k) y (κ y) ≤ V y)
    (y₀ : Y) :
    ENNReal.ofReal ω * S.infiniteOptimalValue U_step y_d u_d y₀ ≤
        ENNReal.ofReal ω * S.closedLoopInfiniteCost κ y_d u_d y₀ ∧
      ENNReal.ofReal ω * S.closedLoopInfiniteCost κ y_d u_d y₀ ≤ ENNReal.ofReal (V y₀) := by
  exact S.relaxedDpp_suboptimality (V := fun _ y ↦ V y) hω hκ (fun _ ↦ hV_nonneg) hlyap y₀

/-- Autonomous specialization of `relaxedDpp_globalAsymptoticStability` with `V : Y → ℝ`. -/
theorem relaxedDpp_globalAsymptoticStability_autonomous {V : Y → ℝ} (hω : ω ∈ Set.Ioc (0 : ℝ) 1)
    (hκ : ∀ y, κ y ∈ U_step)
    (hρ₁ : ODE.IsClassKInf ρ₁) (hρ₂ : ODE.IsClassKInf ρ₂) (hρ₃ : ODE.IsClassKInf ρ₃)
    (hlyap : ∀ k y, V (S.stateStep y (κ y)) + ω * S.runningCost (y_d k) (u_d k) y (κ y) ≤ V y)
    (hV_upper : ∀ k y, V y ≤ ρ₁ ‖y - y_d k‖) (hV_lower : ∀ k y, ρ₂ ‖y - y_d k‖ ≤ V y)
    (hl_lower : ∀ k y, ∀ u ∈ U_step, ρ₃ ‖y - y_d k‖ ≤ S.runningCost (y_d k) (u_d k) y u)
    (y₀ : Y) :
    (ENNReal.ofReal ω * S.infiniteOptimalValue U_step y_d u_d y₀ ≤
        ENNReal.ofReal ω * S.closedLoopInfiniteCost κ y_d u_d y₀ ∧
      ENNReal.ofReal ω * S.closedLoopInfiniteCost κ y_d u_d y₀ ≤ ENNReal.ofReal (V y₀)) ∧
    (∀ k : ℕ, ‖S.closedLoopTrajectory κ y₀ k - y_d k‖ ≤
        Dynamics.invClassKInf ρ₂ hρ₂ (ρ₁ ‖y₀ - y_d 0‖)) ∧
      Filter.Tendsto (fun k ↦ ‖S.closedLoopTrajectory κ y₀ k - y_d k‖)
        Filter.atTop (nhds 0) := by
  exact S.relaxedDpp_globalAsymptoticStability (V := fun _ y ↦ V y)
    hω hκ hρ₁ hρ₂ hρ₃ hlyap hV_upper hV_lower hl_lower y₀

end RelaxedDpp

/-! ### 3. Multi-Step MPC, Exponential Controllability, and FE Suboptimality Degree -/

/-- Multi-step FE-MPC feedback law `κ(y₀, i) = u^{*, i+1}` (`rem:Multistep_Definition` L443). -/
def nStepFeedback {n : ℕ} (hnK : n ≤ K) (hK : 0 < K)
    {U_ad : Set (Fin K → EuclideanSpace ℝ (Fin m))}
    (hne : U_ad.Nonempty) (hclosed : IsClosed U_ad) (hconv : Convex ℝ U_ad)
    (y_d : Fin K → Y) (u_d : Fin K → EuclideanSpace ℝ (Fin m)) (y₀ : Y) (i : Fin n) :
    EuclideanSpace ℝ (Fin m) :=
  (S.optimalTriple hK hne hclosed hconv y₀ y_d u_d).2.2 (Fin.castLE hnK i)

theorem nStepFeedback_def {n : ℕ} (hnK : n ≤ K) (hK : 0 < K)
    {U_ad : Set (Fin K → EuclideanSpace ℝ (Fin m))}
    (hne : U_ad.Nonempty) (hclosed : IsClosed U_ad) (hconv : Convex ℝ U_ad)
    (y_d : Fin K → Y) (u_d : Fin K → EuclideanSpace ℝ (Fin m)) (y₀ : Y) (i : Fin n) :
    S.nStepFeedback hnK hK hne hclosed hconv y_d u_d y₀ i =
      (S.optimalTriple hK hne hclosed hconv y₀ y_d u_d).2.2 (Fin.castLE hnK i) := by rfl

@[simp, grind =]
theorem nStepFeedback_one_zero (h1K : 1 ≤ K) (hK : 0 < K)
    {U_ad : Set (Fin K → EuclideanSpace ℝ (Fin m))}
    (hne : U_ad.Nonempty) (hclosed : IsClosed U_ad) (hconv : Convex ℝ U_ad)
    (y_d : Fin K → Y) (u_d : Fin K → EuclideanSpace ℝ (Fin m)) (y₀ : Y) :
    S.nStepFeedback h1K hK hne hclosed hconv y_d u_d y₀ 0 =
      S.optimalFeedback hK hne hclosed hconv y_d u_d y₀ := by
  rw [nStepFeedback_def, optimalFeedback_def]; rfl

/-- Macro-step closed-loop trajectory `q ↦ y_κ(q n τ)` of an `n`-step feedback law. -/
def nStepMacroTrajectory {n : ℕ} (κ_n : ℕ → Y → Fin n → EuclideanSpace ℝ (Fin m)) (y₀ : Y) :
    ℕ → Y := Nat.rec y₀ fun q y_q ↦ S.stateTrajectory y_q (κ_n q y_q) (Fin.last n)

theorem nStepMacroTrajectory_def {n : ℕ} (κ_n : ℕ → Y → Fin n → EuclideanSpace ℝ (Fin m))
    (y₀ : Y) : S.nStepMacroTrajectory κ_n y₀ =
      Nat.rec y₀ fun q y_q ↦ S.stateTrajectory y_q (κ_n q y_q) (Fin.last n) := by rfl

@[simp, grind =]
theorem nStepMacroTrajectory_zero {n : ℕ} (κ_n : ℕ → Y → Fin n → EuclideanSpace ℝ (Fin m))
    (y₀ : Y) : S.nStepMacroTrajectory κ_n y₀ 0 = y₀ := by rfl

@[simp, grind =]
theorem nStepMacroTrajectory_succ {n : ℕ} (κ_n : ℕ → Y → Fin n → EuclideanSpace ℝ (Fin m))
    (y₀ : Y) (q : ℕ) : S.nStepMacroTrajectory κ_n y₀ (q + 1) =
      S.stateTrajectory (S.nStepMacroTrajectory κ_n y₀ q)
        (κ_n q (S.nStepMacroTrajectory κ_n y₀ q)) (Fin.last n) := by rfl

/-- Fine-step control sequence generated by an `n`-step feedback law (`0 < n`). -/
def nStepControlSeq {n : ℕ} (hn : 0 < n) (κ_n : ℕ → Y → Fin n → EuclideanSpace ℝ (Fin m))
    (y₀ : Y) (k : ℕ) : EuclideanSpace ℝ (Fin m) :=
  κ_n (k / n) (S.nStepMacroTrajectory κ_n y₀ (k / n)) ⟨k % n, Nat.mod_lt k hn⟩

theorem nStepControlSeq_def {n : ℕ} (hn : 0 < n)
    (κ_n : ℕ → Y → Fin n → EuclideanSpace ℝ (Fin m)) (y₀ : Y) (k : ℕ) :
    S.nStepControlSeq hn κ_n y₀ k =
      κ_n (k / n) (S.nStepMacroTrajectory κ_n y₀ (k / n)) ⟨k % n, Nat.mod_lt k hn⟩ := by rfl

/-- Fine-step closed-loop state rollout of an `n`-step feedback law (`0 < n`). -/
def nStepClosedLoopTrajectory {n : ℕ} (hn : 0 < n)
    (κ_n : ℕ → Y → Fin n → EuclideanSpace ℝ (Fin m)) (y₀ : Y) : ℕ → Y :=
  S.infiniteStateTrajectory y₀ (S.nStepControlSeq hn κ_n y₀)

theorem nStepClosedLoopTrajectory_def {n : ℕ} (hn : 0 < n)
    (κ_n : ℕ → Y → Fin n → EuclideanSpace ℝ (Fin m)) (y₀ : Y) :
    S.nStepClosedLoopTrajectory hn κ_n y₀ =
      S.infiniteStateTrajectory y₀ (S.nStepControlSeq hn κ_n y₀) := by rfl

/-- Within macro-step `q`, `nStepClosedLoopTrajectory` at `q * n + r` (`r ≤ n`) agrees with the
local `n`-step `stateTrajectory` starting from `nStepMacroTrajectory κ_n y₀ q`. -/
theorem nStepClosedLoopTrajectory_mul_add {n : ℕ} (hn : 0 < n)
    (κ_n : ℕ → Y → Fin n → EuclideanSpace ℝ (Fin m)) (y₀ : Y) (q : ℕ) :
    ∀ {r : ℕ} (hr : r ≤ n), S.nStepClosedLoopTrajectory hn κ_n y₀ (q * n + r) =
      S.stateTrajectory (S.nStepMacroTrajectory κ_n y₀ q)
        (κ_n q (S.nStepMacroTrajectory κ_n y₀ q)) ⟨r, Nat.lt_succ_of_le hr⟩ := by
  induction q with
  | zero =>
    intro r hr; induction r with
    | zero => simp [nStepClosedLoopTrajectory_def]
    | succ r ihr =>
      have hr_lt : r < n := Nat.lt_of_succ_le hr; have ih := ihr hr_lt.le
      simp only [zero_mul, zero_add] at ih ⊢
      rw [nStepClosedLoopTrajectory_def, S.infiniteStateTrajectory_succ,
        ← nStepClosedLoopTrajectory_def, ih, nStepControlSeq_def]
      simp only [Nat.div_eq_of_lt hr_lt, Nat.mod_eq_of_lt hr_lt, nStepMacroTrajectory_zero]
      exact (S.stateTrajectory_succ y₀ (κ_n 0 y₀) ⟨r, hr_lt⟩).symm
  | succ q ihq =>
    intro r hr; induction r with
    | zero =>
      rw [Nat.add_zero, Nat.succ_mul, ihq (le_refl n)]; simp [nStepMacroTrajectory_succ, Fin.last]
    | succ r ihr =>
      have hr_lt : r < n := Nat.lt_of_succ_le hr; have ih := ihr hr_lt.le
      have hdiv : ((q + 1) * n + r) / n = q + 1 := by
        rw [Nat.mul_comm (q + 1) n, Nat.mul_add_div hn, Nat.div_eq_of_lt hr_lt, add_zero]
      have hmod : ((q + 1) * n + r) % n = r := by
        rw [Nat.mul_comm (q + 1) n, Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt]
      rw [show (q + 1) * n + (r + 1) = ((q + 1) * n + r) + 1 by omega,
        nStepClosedLoopTrajectory_def, S.infiniteStateTrajectory_succ,
        ← nStepClosedLoopTrajectory_def, ih, nStepControlSeq_def]
      simp only [hdiv, hmod]; exact (S.stateTrajectory_succ _ _ ⟨r, hr_lt⟩).symm

theorem nStepClosedLoopTrajectory_mul {n : ℕ} (hn : 0 < n)
    (κ_n : ℕ → Y → Fin n → EuclideanSpace ℝ (Fin m)) (y₀ : Y) (q : ℕ) :
    S.nStepClosedLoopTrajectory hn κ_n y₀ (q * n) = S.nStepMacroTrajectory κ_n y₀ q := by
  simpa using S.nStepClosedLoopTrajectory_mul_add hn κ_n y₀ q (Nat.zero_le n)

/-- For `n = 1`, `nStepClosedLoopTrajectory` reduces to `closedLoopTrajectory` (`L444`). -/
theorem nStepClosedLoopTrajectory_one_eq (κ : Y → EuclideanSpace ℝ (Fin m)) (y₀ : Y) :
    S.nStepClosedLoopTrajectory zero_lt_one (fun _ y _ ↦ κ y) y₀ = S.closedLoopTrajectory κ y₀ := by
  let κ₁ : ℕ → Y → Fin 1 → EuclideanSpace ℝ (Fin m) := fun _ y _ ↦ κ y
  funext k; induction k with
  | zero =>
    rw [nStepClosedLoopTrajectory_def, infiniteStateTrajectory_zero, closedLoopTrajectory_zero]
  | succ k ih =>
    have hmacro : S.nStepMacroTrajectory κ₁ y₀ k = S.closedLoopTrajectory κ y₀ k := by
      rw [← S.nStepClosedLoopTrajectory_mul zero_lt_one κ₁ y₀ k, Nat.mul_one]; exact ih
    change S.nStepClosedLoopTrajectory zero_lt_one κ₁ y₀ (k + 1) = _
    rw [nStepClosedLoopTrajectory_def, S.infiniteStateTrajectory_succ,
      ← nStepClosedLoopTrajectory_def, ih, S.closedLoopTrajectory_succ, nStepControlSeq_def,
      Nat.div_one, hmacro]

/-- **Multi-step Relaxed Dynamic Programming Suboptimality** (`eq:Multistep_Lyapunov`, L540). -/
theorem nStepRelaxedDpp_suboptimality {n : ℕ} (hn : 0 < n)
    {U_step : Set (EuclideanSpace ℝ (Fin m))} {κ_n : ℕ → Y → Fin n → EuclideanSpace ℝ (Fin m)}
    {y_d : ℕ → Y} {u_d : ℕ → EuclideanSpace ℝ (Fin m)} {V : ℕ → ℝ} {y₀ : Y} {ω : ℝ}
    (hω : ω ∈ Set.Ioc (0 : ℝ) 1)
    (hκ : ∀ q i, κ_n q (S.nStepMacroTrajectory κ_n y₀ q) i ∈ U_step) (hV_nonneg : ∀ q, 0 ≤ V q)
    (hlyap : ∀ q, let y_q := S.nStepMacroTrajectory κ_n y₀ q; let v_q := κ_n q y_q
      V (q + 1) + ω * ∑ i : Fin n, S.runningCost (y_d (q * n + i.val)) (u_d (q * n + i.val))
        (S.stateTrajectory y_q v_q i.castSucc) (v_q i) ≤ V q) :
    ENNReal.ofReal ω * S.infiniteOptimalValue U_step y_d u_d y₀ ≤
        ENNReal.ofReal ω * S.infiniteCost y_d u_d
          (S.nStepClosedLoopTrajectory hn κ_n y₀) (S.nStepControlSeq hn κ_n y₀) ∧
      ENNReal.ofReal ω * S.infiniteCost y_d u_d
          (S.nStepClosedLoopTrajectory hn κ_n y₀) (S.nStepControlSeq hn κ_n y₀) ≤
        ENNReal.ofReal (V 0) := by
  have hu : ∀ k, S.nStepControlSeq hn κ_n y₀ k ∈ U_step := fun k ↦ hκ (k / n) _
  refine ⟨mul_le_mul_right (S.infiniteOptimalValue_le_infiniteCost y_d u_d y₀ hu) _, ?_⟩
  have hblock : ∀ q : ℕ, ∑ r ∈ Finset.range n, S.runningCost (y_d (q * n + r)) (u_d (q * n + r))
        (S.nStepClosedLoopTrajectory hn κ_n y₀ (q * n + r))
        (S.nStepControlSeq hn κ_n y₀ (q * n + r)) =
      ∑ i : Fin n, S.runningCost (y_d (q * n + i.val)) (u_d (q * n + i.val))
        (S.stateTrajectory (S.nStepMacroTrajectory κ_n y₀ q)
          (κ_n q (S.nStepMacroTrajectory κ_n y₀ q)) i.castSucc)
        (κ_n q (S.nStepMacroTrajectory κ_n y₀ q) i) := fun q ↦ by
    rw [← Fin.sum_univ_eq_sum_range]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hy := S.nStepClosedLoopTrajectory_mul_add hn κ_n y₀ q i.isLt.le
    have hdiv : (q * n + i.val) / n = q := by
      rw [Nat.mul_comm q n, Nat.mul_add_div hn, Nat.div_eq_of_lt i.isLt, add_zero]
    have hmod : (q * n + i.val) % n = i.val := by
      rw [Nat.mul_comm q n, Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
    rw [hy, nStepControlSeq_def]; simp only [hdiv, hmod, Fin.eta]; rfl
  have hmacro_sum : ∀ Q : ℕ, V Q + ω * ∑ k ∈ Finset.range (Q * n), S.runningCost (y_d k) (u_d k)
      (S.nStepClosedLoopTrajectory hn κ_n y₀ k) (S.nStepControlSeq hn κ_n y₀ k) ≤ V 0 := fun Q ↦ by
    induction Q with
    | zero => simp
    | succ Q ih => rw [Nat.succ_mul, Finset.sum_range_add, mul_add, hblock Q]; linarith [hlyap Q]
  rw [infiniteCost_def, ← ENNReal.tsum_mul_left, ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun M ↦ ?_; simp_rw [← ENNReal.ofReal_mul hω.1.le]
  rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦
    mul_nonneg hω.1.le (S.runningCost_nonneg _ _ _ _), ← Finset.mul_sum]
  refine ENNReal.ofReal_le_ofReal ?_
  have hle_sum := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.le_mul_of_pos_right M hn)) fun k _ _ ↦ S.runningCost_nonneg (y_d k)
      (u_d k) (S.nStepClosedLoopTrajectory hn κ_n y₀ k) (S.nStepControlSeq hn κ_n y₀ k)
  linarith [mul_le_mul_of_nonneg_left hle_sum hω.1.le, hmacro_sum M, hV_nonneg M]

/-- **Exponential Controllability Geometric Value Bound** (Remark at lines 518–524). -/
theorem infiniteOptimalValue_le_of_expControllability
    {U_step : Set (EuclideanSpace ℝ (Fin m))} {y_d : ℕ → Y}
    {u_d u : ℕ → EuclideanSpace ℝ (Fin m)} {y₀ : Y} {C o l_min : ℝ}
    (hC : 1 ≤ C) (ho : o ∈ Set.Ioo (0 : ℝ) 1) (hu : ∀ k, u k ∈ U_step)
    (hexp : ∀ k : ℕ, S.runningCost (y_d k) (u_d k) (S.infiniteStateTrajectory y₀ u k) (u k) ≤
      C * o ^ k * l_min) :
    S.infiniteOptimalValue U_step y_d u_d y₀ ≤ ENNReal.ofReal (C / (1 - o) * l_min) := by
  have hl_nn : 0 ≤ l_min := by
    have h0 := (S.runningCost_nonneg (y_d 0) (u_d 0) _ (u 0)).trans (hexp 0)
    simp only [pow_zero, mul_one] at h0; exact nonneg_of_mul_nonneg_right h0 (by linarith)
  have h1o : 0 < 1 - o := sub_pos.mpr ho.2
  refine (S.infiniteOptimalValue_le_infiniteCost y_d u_d y₀ hu).trans ?_
  rw [infiniteCost_def, ENNReal.tsum_eq_iSup_nat]; refine iSup_le fun M ↦ ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ S.runningCost_nonneg _ _ _ _]
  refine ENNReal.ofReal_le_ofReal ?_
  have hgeom : ∑ k ∈ Finset.range M, o ^ k ≤ 1 / (1 - o) := by
    rw [geom_sum_eq ho.2.ne, ← neg_sub 1 (o ^ M), ← neg_sub 1 o, neg_div_neg_eq,
      div_le_div_iff_of_pos_right h1o]; linarith [pow_nonneg ho.1.le M]
  calc ∑ k ∈ Finset.range M,
        S.runningCost (y_d k) (u_d k) (S.infiniteStateTrajectory y₀ u k) (u k)
      ≤ ∑ k ∈ Finset.range M, C * o ^ k * l_min := Finset.sum_le_sum fun k _ ↦ hexp k
    _ = C * l_min * ∑ k ∈ Finset.range M, o ^ k := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ C * l_min * (1 / (1 - o)) :=
        mul_le_mul_of_nonneg_left hgeom (mul_nonneg (by linarith) hl_nn)
    _ = C / (1 - o) * l_min := by ring

/-- Under exponential controllability (`o ∈ (0, 1)`), any geometric horizon suboptimality estimate
`1 - A * o ^ K` converges to `1` as `K → ∞` (Remark line 523: `ω_K(μ) → 1` as `K → ∞`). -/
theorem tendsto_expControllability_horizon_discount (A : ℝ) {o : ℝ} (ho : o ∈ Set.Ioo (0 : ℝ) 1) :
    Filter.Tendsto (fun K : ℕ ↦ 1 - A * o ^ K) Filter.atTop (nhds 1) := by
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one ho.1.le ho.2
  simpa only [mul_zero, sub_zero] using tendsto_const_nhds.sub (hp.const_mul A)

/-- **Bellman One-Step Shift Inequality for `optimalValue` when `σ₂ = 0`** (Remark L447 & L518). -/
theorem optimalValue_shift_le_of_sigma2_zero (hσ₂ : S.σ₂ = 0) (hK : 0 < K)
    {U_step : Set (EuclideanSpace ℝ (Fin m))} {U_ad : Set (Fin K → EuclideanSpace ℝ (Fin m))}
    (hU : U_ad = {u | ∀ k, u k ∈ U_step})
    (hne : U_ad.Nonempty) (hclosed : IsClosed U_ad) (hconv : Convex ℝ U_ad)
    (y₀ y_d0 : Y) (u_d0 : EuclideanSpace ℝ (Fin m))
    {v_last : EuclideanSpace ℝ (Fin m)} (hv_last : v_last ∈ U_step) :
    let y_d := fun _ : Fin K ↦ y_d0; let u_d := fun _ : Fin K ↦ u_d0
    let t := S.optimalTriple hK hne hclosed hconv y₀ y_d u_d
    let u₁ := S.optimalFeedback hK hne hclosed hconv y_d u_d y₀
    let y₁ := S.stateStep y₀ u₁; let y_end := S.stateStep (t.1 (Fin.last K)) v_last
    (S.optimalValue hK hne hclosed hconv y₁ y_d u_d +
        (S.σ₁ / 2) * S.τ * S.obsInner (y₁ - y_d0) (y₁ - y_d0)) +
      S.runningCost y_d0 u_d0 y₀ u₁ ≤
    (S.optimalValue hK hne hclosed hconv y₀ y_d u_d +
        (S.σ₁ / 2) * S.τ * S.obsInner (y₀ - y_d0) (y₀ - y_d0)) +
      ((S.σ₁ / 2) * S.τ * S.obsInner (y_end - y_d0) (y_end - y_d0) +
        (S.lam / 2) * S.τ * ‖v_last - u_d0‖ ^ 2) := by
  intro y_d u_d t u₁ y₁ y_end
  have hspec := S.optimalTriple_spec hK hne hclosed hconv y₀ y_d u_d
  have hy_t : t.1 = S.stateTrajectory y₀ t.2.2 :=
    (S.isStateSolution_iff_eq_stateTrajectory y₀ t.2.2 t.1).mp hspec.1
  have hu_mem : ∀ k : Fin K, t.2.2 k ∈ U_step := Eq.mp (congrArg (t.2.2 ∈ ·) hU) hspec.2.2.1
  let u_shift : Fin K → EuclideanSpace ℝ (Fin m) := fun j ↦
    if hj : j.val + 1 < K then t.2.2 ⟨j.val + 1, hj⟩ else v_last
  have hu_shift_mem : u_shift ∈ U_ad := by
    refine Eq.mpr (congrArg (u_shift ∈ ·) hU) fun j ↦ ?_
    dsimp only [u_shift]; split_ifs; · exact hu_mem _
    · exact hv_last
  have hy_shift : ∀ (r : ℕ) (hr : r < K),
      S.stateTrajectory y₁ u_shift ⟨r, Nat.lt_succ_of_lt hr⟩ =
        t.1 ⟨r + 1, Nat.succ_lt_succ hr⟩ := fun r hr ↦ by
    induction r with
    | zero =>
      change S.stateTrajectory y₁ u_shift 0 = t.1 (⟨0, hK⟩ : Fin K).succ
      rw [S.stateTrajectory_zero, hy_t, S.stateTrajectory_succ,
        show (⟨0, hK⟩ : Fin K).castSucc = 0 from rfl, S.stateTrajectory_zero]
      simp only [y₁, u₁, optimalFeedback_def, t]
    | succ r ihr =>
      have hr_lt : r < K := Nat.lt_of_succ_lt hr
      change S.stateTrajectory y₁ u_shift (⟨r, hr_lt⟩ : Fin K).succ =
        t.1 (⟨r + 1, hr⟩ : Fin K).succ
      rw [S.stateTrajectory_succ, show (⟨r, hr_lt⟩ : Fin K).castSucc =
          ⟨r, Nat.lt_succ_of_lt hr_lt⟩ from rfl, ihr hr_lt,
        show u_shift ⟨r, hr_lt⟩ = t.2.2 ⟨r + 1, hr⟩ by simp [u_shift, hr], hy_t,
        S.stateTrajectory_succ]; rfl
  have hy_shift_last : S.stateTrajectory y₁ u_shift (Fin.last K) = y_end := by
    have hstep := S.stateTrajectory_succ y₁ u_shift (lastStep hK)
    rw [lastStep_succ hK] at hstep; rw [hstep]
    have hcast : (lastStep hK).castSucc = ⟨K - 1, Nat.lt_succ_of_lt (Nat.sub_lt hK one_pos)⟩ := by
      ext; simp [lastStep_val]
    have hidx : (⟨K - 1 + 1, Nat.succ_lt_succ (Nat.sub_lt hK one_pos)⟩ : Fin (K + 1)) =
        Fin.last K := by ext; simp [Fin.last]; omega
    rw [hcast, hy_shift (K - 1) (Nat.sub_lt hK one_pos), hidx]
    simp only [u_shift, not_lastStep_add_lt hK, ↓reduceDIte]; rfl
  have hval_le := S.optimalValue_le_costFunctional hK hne hclosed hconv y₁ y_d u_d hu_shift_mem
  have hJ0 : S.optimalValue hK hne hclosed hconv y₀ y_d u_d =
      S.costFunctional hK y_d u_d t.1 t.2.2 :=
    S.optimalValue_def hK hne hclosed hconv y₀ y_d u_d
  rw [hJ0, costFunctional_def]; rw [costFunctional_def] at hval_le
  rw [hσ₂, zero_div, zero_mul, add_zero, controlNormSq_def] at hval_le ⊢
  have hy1_eq : t.1 (⟨0, hK⟩ : Fin K).succ = y₁ := by
    have h0 := (hy_shift 0 hK).symm
    rwa [show (⟨0, Nat.lt_succ_of_lt hK⟩ : Fin (K + 1)) = 0 from rfl, S.stateTrajectory_zero] at h0
  rcases Nat.eq_or_lt_of_le hK with hK1 | hK_gt1
  · subst hK1; simp only [Fin.sum_univ_one, Pi.sub_apply] at hval_le ⊢
    have hu0 : t.2.2 ⟨0, zero_lt_one⟩ = u₁ :=
      (S.optimalFeedback_def zero_lt_one hne hclosed hconv y_d u_d y₀).symm
    rw [show (0 : Fin 1) = ⟨0, zero_lt_one⟩ from rfl, hy1_eq, hu0]
    rw [show (0 : Fin 1).succ = Fin.last 1 from rfl, hy_shift_last,
      show u_shift 0 = v_last by simp [u_shift]] at hval_le
    simp only [y_d, u_d] at hval_le ⊢; rw [runningCost_def]; linarith
  · obtain ⟨K', rfl⟩ : ∃ K', K = K' + 2 := ⟨K - 2, by omega⟩
    have hobs_shift : ∑ k : Fin (K' + 2), S.obsInner (S.stateTrajectory y₁ u_shift k.succ - y_d0)
          (S.stateTrajectory y₁ u_shift k.succ - y_d0) =
        (∑ i : Fin (K' + 1), S.obsInner (t.1 i.succ.succ - y_d0) (t.1 i.succ.succ - y_d0)) +
          S.obsInner (y_end - y_d0) (y_end - y_d0) := by
      rw [Fin.sum_univ_castSucc]; congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [show i.castSucc.succ = ⟨i.val + 1, Nat.lt_succ_of_lt (Nat.succ_lt_succ i.isLt)⟩
          from rfl, hy_shift (i.val + 1) (Nat.succ_lt_succ i.isLt)]; rfl
      · rw [show (Fin.last (K' + 1)).succ = Fin.last (K' + 2) from rfl, hy_shift_last]
    have hobs_orig : ∑ k : Fin (K' + 2), S.obsInner (t.1 k.succ - y_d0) (t.1 k.succ - y_d0) =
        S.obsInner (y₁ - y_d0) (y₁ - y_d0) +
          ∑ i : Fin (K' + 1), S.obsInner (t.1 i.succ.succ - y_d0) (t.1 i.succ.succ - y_d0) := by
      rw [Fin.sum_univ_succ, ← hy1_eq]; rfl
    have hctrl_shift : ∑ k : Fin (K' + 2), ‖(u_shift - u_d) k‖ ^ 2 =
        (∑ i : Fin (K' + 1), ‖t.2.2 i.succ - u_d0‖ ^ 2) + ‖v_last - u_d0‖ ^ 2 := by
      rw [Fin.sum_univ_castSucc]; congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hi : i.castSucc.val + 1 < K' + 2 := Nat.succ_lt_succ i.isLt
        simp only [Pi.sub_apply, u_d, u_shift, hi, ↓reduceDIte]; rfl
      · have hnot : ¬ (Fin.last (K' + 1)).val + 1 < K' + 2 := by simp
        simp only [Pi.sub_apply, u_d, u_shift, hnot, ↓reduceDIte]
    have hctrl_orig : ∑ k : Fin (K' + 2), ‖(t.2.2 - u_d) k‖ ^ 2 =
        ‖u₁ - u_d0‖ ^ 2 + ∑ i : Fin (K' + 1), ‖t.2.2 i.succ - u_d0‖ ^ 2 := by
      have hu0 : t.2.2 0 = u₁ := (S.optimalFeedback_def hK hne hclosed hconv y_d u_d y₀).symm
      rw [Fin.sum_univ_succ]; simp only [Pi.sub_apply, u_d, hu0]
    simp only [y_d] at hval_le ⊢; rw [hobs_shift, hctrl_shift] at hval_le
    rw [hobs_orig, hctrl_orig, runningCost_def]; linarith

section FeSuboptimality

variable (hK : 0 < K) {U_ad U_ad_next : Set (Fin K → EuclideanSpace ℝ (Fin m))}
variable (hne : U_ad.Nonempty) (hclosed : IsClosed U_ad) (hconv : Convex ℝ U_ad)
variable (hne_next : U_ad_next.Nonempty) (hclosed_next : IsClosed U_ad_next)
  (hconv_next : Convex ℝ U_ad_next)

/-- First-step state of `optimalTriple` coincides with `stateStep y₀ (optimalFeedback ... y₀)`. -/
theorem optimalTriple_one_eq_stateStep_optimalFeedback (y₀ : Y) (y_d : Fin K → Y)
    (u_d : Fin K → EuclideanSpace ℝ (Fin m)) :
    (S.optimalTriple hK hne hclosed hconv y₀ y_d u_d).1 ⟨1, Nat.succ_lt_succ hK⟩ =
      S.stateStep y₀ (S.optimalFeedback hK hne hclosed hconv y_d u_d y₀) := by
  have hspec := S.optimalTriple_spec hK hne hclosed hconv y₀ y_d u_d
  rw [(S.isStateSolution_iff_eq_stateTrajectory y₀ _ _).mp hspec.1]
  change S.stateTrajectory y₀ _ (⟨0, hK⟩ : Fin K).succ = _
  rw [S.stateTrajectory_succ, show (⟨0, hK⟩ : Fin K).castSucc = 0 from rfl,
    S.stateTrajectory_zero, optimalFeedback_def]

/-- Numerator `J*(y₀; μ) - J*(y^{*,1}; μ)` of the full-order FE-MPC suboptimality degree. -/
def feSuboptimalityNum (y₀ : Y) (y_d : Fin K → Y) (u_d : Fin K → EuclideanSpace ℝ (Fin m))
    (y_d_next : Fin K → Y) (u_d_next : Fin K → EuclideanSpace ℝ (Fin m)) : ℝ :=
  S.optimalValue hK hne hclosed hconv y₀ y_d u_d -
    S.optimalValue hK hne_next hclosed_next hconv_next
      (S.stateStep y₀ (S.optimalFeedback hK hne hclosed hconv y_d u_d y₀)) y_d_next u_d_next

theorem feSuboptimalityNum_def (y₀ : Y) (y_d : Fin K → Y) (u_d : Fin K → EuclideanSpace ℝ (Fin m))
    (y_d_next : Fin K → Y) (u_d_next : Fin K → EuclideanSpace ℝ (Fin m)) :
    S.feSuboptimalityNum hK hne hclosed hconv hne_next hclosed_next hconv_next
        y₀ y_d u_d y_d_next u_d_next =
      S.optimalValue hK hne hclosed hconv y₀ y_d u_d -
        S.optimalValue hK hne_next hclosed_next hconv_next
          (S.stateStep y₀ (S.optimalFeedback hK hne hclosed hconv y_d u_d y₀))
          y_d_next u_d_next := by rfl

/-- Full-order FE-MPC suboptimality degree `\tilde{\omega}_K(\mu)` (Section 5.1.3, line 1477). -/
def feSuboptimalityDegree (y_d0 y₀ : Y) (y_d : Fin K → Y) (u_d : Fin K → EuclideanSpace ℝ (Fin m))
    (y_d_next : Fin K → Y) (u_d_next : Fin K → EuclideanSpace ℝ (Fin m)) : ℝ :=
  S.feSuboptimalityNum hK hne hclosed hconv hne_next hclosed_next hconv_next
      y₀ y_d u_d y_d_next u_d_next /
    S.runningCost y_d0 (u_d ⟨0, hK⟩) y₀ (S.optimalFeedback hK hne hclosed hconv y_d u_d y₀)

theorem feSuboptimalityDegree_def (y_d0 y₀ : Y) (y_d : Fin K → Y)
    (u_d : Fin K → EuclideanSpace ℝ (Fin m)) (y_d_next : Fin K → Y)
    (u_d_next : Fin K → EuclideanSpace ℝ (Fin m)) :
    S.feSuboptimalityDegree hK hne hclosed hconv hne_next hclosed_next hconv_next
        y_d0 y₀ y_d u_d y_d_next u_d_next =
      S.feSuboptimalityNum hK hne hclosed hconv hne_next hclosed_next hconv_next
          y₀ y_d u_d y_d_next u_d_next /
        S.runningCost y_d0 (u_d ⟨0, hK⟩) y₀
          (S.optimalFeedback hK hne hclosed hconv y_d u_d y₀) := by rfl

theorem runningCost_pos_of_feSuboptimalityDegree_pos {y_d0 y₀ : Y} {y_d : Fin K → Y}
    {u_d : Fin K → EuclideanSpace ℝ (Fin m)} {y_d_next : Fin K → Y}
    {u_d_next : Fin K → EuclideanSpace ℝ (Fin m)}
    (hpos : 0 < S.feSuboptimalityDegree hK hne hclosed hconv hne_next hclosed_next hconv_next
      y_d0 y₀ y_d u_d y_d_next u_d_next) :
    0 < S.runningCost y_d0 (u_d ⟨0, hK⟩) y₀
      (S.optimalFeedback hK hne hclosed hconv y_d u_d y₀) := by
  rcases eq_or_lt_of_le (S.runningCost_nonneg y_d0 (u_d ⟨0, hK⟩) y₀
      (S.optimalFeedback hK hne hclosed hconv y_d u_d y₀)) with h0 | hlt
  · rw [feSuboptimalityDegree_def, ← h0, div_zero] at hpos; exact absurd hpos (lt_irrefl 0)
  · exact hlt

/-- Positivity of `feSuboptimalityDegree` yields `eq:FE_RelaxedDPP_Lyapunov` (L509). -/
theorem feSuboptimalityDegree_lyapunov {y_d0 y₀ : Y} {y_d : Fin K → Y}
    {u_d : Fin K → EuclideanSpace ℝ (Fin m)} {y_d_next : Fin K → Y}
    {u_d_next : Fin K → EuclideanSpace ℝ (Fin m)}
    (hpos : 0 < S.feSuboptimalityDegree hK hne hclosed hconv hne_next hclosed_next hconv_next
      y_d0 y₀ y_d u_d y_d_next u_d_next) :
    let ω_tilde := S.feSuboptimalityDegree hK hne hclosed hconv hne_next hclosed_next hconv_next
      y_d0 y₀ y_d u_d y_d_next u_d_next
    let ω := min ω_tilde 1; let u₁ := S.optimalFeedback hK hne hclosed hconv y_d u_d y₀
    let y₁ := S.stateStep y₀ u₁
    ω ∈ Set.Ioc (0 : ℝ) 1 ∧
      S.optimalValue hK hne_next hclosed_next hconv_next y₁ y_d_next u_d_next +
          ω * S.runningCost y_d0 (u_d ⟨0, hK⟩) y₀ u₁ ≤
        S.optimalValue hK hne hclosed hconv y₀ y_d u_d := by
  intro ω_tilde ω u₁ y₁
  have hl_pos := S.runningCost_pos_of_feSuboptimalityDegree_pos hK hne hclosed hconv
    hne_next hclosed_next hconv_next hpos
  have heq : ω_tilde * S.runningCost y_d0 (u_d ⟨0, hK⟩) y₀ u₁ =
      S.feSuboptimalityNum hK hne hclosed hconv hne_next hclosed_next hconv_next
        y₀ y_d u_d y_d_next u_d_next := by
    dsimp only [ω_tilde, u₁]; rw [feSuboptimalityDegree_def, div_mul_cancel₀ _ hl_pos.ne']
  have hle : ω * S.runningCost y_d0 (u_d ⟨0, hK⟩) y₀ u₁ ≤
      ω_tilde * S.runningCost y_d0 (u_d ⟨0, hK⟩) y₀ u₁ :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) hl_pos.le
  rw [heq, feSuboptimalityNum_def] at hle
  exact ⟨⟨lt_min hpos zero_lt_one, min_le_right _ _⟩, by linarith⟩

end FeSuboptimality

end ParabolicOcp

end Papers.arxiv_2111_00597
