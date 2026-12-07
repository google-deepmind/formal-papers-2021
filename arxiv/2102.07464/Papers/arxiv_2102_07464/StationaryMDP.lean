module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Paul Dommel and Alois Pichler, "Foundations of Multistage Stochastic Programming",
arXiv:2102.07464 (v2), https://arxiv.org/abs/2102.07464. Original paper copyright (c) 2021
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.MeasureTheory.Function.FamilyEssInf
public import PaperLib.Probability.Kernel.Mixture
public import PaperLib.Probability.Kernel.WeakFeller
public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.MetricSpace.Contracting

import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Topology.Compactness.Compact

/-!
# Infinite-Horizon Stationary Bellman Contraction and SDDP Collapse

This module formalizes Sections 5.3–5.4 of Paul Dommel and Alois Pichler,
*Foundations of Multistage Stochastic Programming* (`arXiv:2102.07464v2`), covering infinite-horizon
discounted costs (Eq. (5.6)), the stationary Bellman contraction on
$C(K, \mathbb{R})$ for all $|\gamma| < 1$ (Eq. (5.7), Theorem 5.2) with sharpness
counterexamples and a weak-Feller witness on $[0, 1]$, and the Stochastic Dual Dynamic Programming
(SDDP) conditional expectation collapse (Eq. (5.8)).

## Main declarations

- **Infinite-horizon discounted cost**: `infiniteHorizonCost`, `summable_infiniteHorizonCost`,
  `abs_infiniteHorizonCost_le`.
- **Stationary Bellman contraction (Theorem 5.2)**: `stationaryBellmanOp`,
  `contractingWith_stationaryBellmanOp`, `bellmanFixedPoint`,
  `existsUnique_continuous_bellmanFixedPoint`, `existsUnique_continuous_bellmanFixedPoint_subset`,
  `existsUnique_continuous_bellmanFixedPoint_indep`, `tendsto_iterate_stationaryBellmanOp`.
- **Sharpness counterexamples & $[0, 1]$ witness**:
  `not_continuous_inf_unbounded_action`, `not_continuous_nonFeller_kernel`,
  `unitIntervalBellmanKernel`, `unitIntervalBellmanCost`,
  `existsUnique_unitInterval_bellmanFixedPoint`.
- **SDDP conditional expectation collapse (Eq. (5.8))**: `sddp_condExp_eq_integral`,
  `sddp_condExp_eq_integral_of_iIndepFun`, `sddp_familyEssInf_condExp_eq_iInf_integral`,
  `sddp_iInf_condExp_eq_iInf_integral`.

## Source correspondence

Source file: `dynamicEquations2021Feb.tex` (`arXiv:2102.07464v2`,
Sections 5.3–5.4):

- Section 5.3 (Eq. (5.6), Eq. (5.7), Theorem 5.2): `infiniteHorizonCost`,
  `summable_infiniteHorizonCost`, `abs_infiniteHorizonCost_le`, `stationaryBellmanOp`,
  `contractingWith_stationaryBellmanOp`, `existsUnique_continuous_bellmanFixedPoint`,
  `existsUnique_continuous_bellmanFixedPoint_subset`,
  `existsUnique_continuous_bellmanFixedPoint_indep`, `tendsto_iterate_stationaryBellmanOp`,
  `not_continuous_inf_unbounded_action`, `not_continuous_nonFeller_kernel`.
- Section 5.4 (Eq. (5.8)): `sddp_condExp_eq_integral`,
  `sddp_condExp_eq_integral_of_iIndepFun`, `sddp_familyEssInf_condExp_eq_iInf_integral`,
  `sddp_iInf_condExp_eq_iInf_integral`.
-/

public section

namespace Papers.arxiv_2102_07464

open Filter MeasureTheory ProbabilityTheory Topology
open scoped BoundedContinuousFunction ENNReal NNReal

section InfiniteHorizonBellman

/-! ### Section 5.3: Infinite-horizon discounted cost and Theorem 5.2 -/

/-- Infinite-horizon discounted objective $v(x, u) = \sum_{t=0}^\infty \gamma^t
c_t(x_t, x_{t+1}, u_t)$ (Eq. (5.6) / `eq:51-2-1`). -/
noncomputable def infiniteHorizonCost {S A : Type*} (γ : ℝ)
    (c : ℕ → S → S → A → ℝ) (x : ℕ → S) (u : ℕ → A) : ℝ :=
  ∑' t : ℕ, γ ^ t * c t (x t) (x (t + 1)) (u t)

/-- Summability of the infinite-horizon discounted cost series when $|\gamma| < 1$ and the stage
costs are uniformly bounded ($|c_t(x_t, x_{t+1}, u_t)| \le K$). -/
theorem summable_infiniteHorizonCost {S A : Type*} {γ K : ℝ} (hγ : |γ| < 1)
    (c : ℕ → S → S → A → ℝ) (x : ℕ → S) (u : ℕ → A)
    (hc : ∀ t : ℕ, |c t (x t) (x (t + 1)) (u t)| ≤ K) :
    Summable (fun t : ℕ ↦ γ ^ t * c t (x t) (x (t + 1)) (u t)) := by
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one (abs_nonneg γ) hγ).mul_right K)
    fun t ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  exact mul_le_mul_of_nonneg_left (hc t) (pow_nonneg (abs_nonneg γ) t)

/-- Uniform geometric bound $|v(x, u)| \le K / (1 - |\gamma|)$ on the infinite-horizon
discounted cost when $|\gamma| < 1$ and $|c_t(x_t, x_{t+1}, u_t)| \le K$ for all $t$. -/
theorem abs_infiniteHorizonCost_le {S A : Type*} {γ K : ℝ} (hγ : |γ| < 1)
    (c : ℕ → S → S → A → ℝ) (x : ℕ → S) (u : ℕ → A)
    (hc : ∀ t : ℕ, |c t (x t) (x (t + 1)) (u t)| ≤ K) :
    |infiniteHorizonCost γ c x u| ≤ K / (1 - |γ|) := by
  have hsum := summable_infiniteHorizonCost hγ c x u hc
  have hgeom := (summable_geometric_of_lt_one (abs_nonneg γ) hγ).mul_right K
  calc
    |infiniteHorizonCost γ c x u| = ‖∑' t : ℕ, γ ^ t * c t (x t) (x (t + 1)) (u t)‖ :=
      (Real.norm_eq_abs _).symm
    _ ≤ ∑' t : ℕ, ‖γ ^ t * c t (x t) (x (t + 1)) (u t)‖ := norm_tsum_le_tsum_norm hsum.norm
    _ ≤ ∑' t : ℕ, |γ| ^ t * K := hsum.norm.tsum_le_tsum (fun t ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_pow]
        exact mul_le_mul_of_nonneg_left (hc t) (pow_nonneg (abs_nonneg γ) t)) hgeom
    _ = K / (1 - |γ|) := by
      rw [tsum_mul_right, tsum_geometric_of_lt_one (abs_nonneg γ) hγ, div_eq_mul_inv, mul_comm]

section StationaryContraction

variable {X A : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] [TopologicalSpace A] [CompactSpace A]

omit [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] in
/-- Continuity of the action-infimum map $x \mapsto \inf_{a \in A} Q(x, a)$ for any continuous
function $Q \in C(X \times A, \mathbb{R})$ on a compact nonempty action space $A$. -/
theorem continuous_ciInf_action [Nonempty A] (Q : C(X × A, ℝ)) :
    Continuous (fun x : X ↦ ⨅ a : A, Q (x, a)) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [ContinuousAt, tendsto_order]
  have hbdd : ∀ x : X, BddBelow (Set.range fun a : A ↦ Q (x, a)) := fun x ↦
    (isCompact_range (by fun_prop : Continuous fun a : A ↦ Q (x, a))).bddBelow
  refine ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · let c := (b + ⨅ a : A, Q (x₀, a)) / 2
    have hbc : b < c := by dsimp [c]; linarith
    have hc_lt : c < ⨅ a : A, Q (x₀, a) := by dsimp [c]; linarith
    have hopen : IsOpen {x : X | ∀ a : A, c < Q (x, a)} :=
      TauCeti.isOpen_forall_prodMk_mem continuous_id (isOpen_lt continuous_const Q.continuous)
    have hx₀ : x₀ ∈ {x : X | ∀ a : A, c < Q (x, a)} := fun a ↦
      hc_lt.trans_le (ciInf_le (hbdd x₀) a)
    filter_upwards [hopen.mem_nhds hx₀] with x hx
    exact hbc.trans_le (le_ciInf fun a ↦ (hx a).le)
  · obtain ⟨a₀, ha₀⟩ := (ciInf_lt_iff (hbdd x₀)).mp hb
    have hopen : IsOpen {x : X | Q (x, a₀) < b} :=
      isOpen_lt (by fun_prop : Continuous fun x : X ↦ Q (x, a₀)) continuous_const
    filter_upwards [hopen.mem_nhds ha₀] with x hx
    exact (ciInf_le (hbdd x) a₀).trans_lt hx

omit [CompactSpace A] in
/-- Joint continuity on $X \times A$ of the expected one-step cost-to-go
$(x, a) \mapsto \int_X (c(x, y, a) + \gamma V(y)) \, \kappa(x, \mathrm{d}y)$ for a compact
state space $X$, weak-Feller Markov kernel $\kappa$, continuous cost $c \in C(X \times X \times A,
\mathbb{R})$, and continuous continuation value $V \in C(X, \mathbb{R})$. -/
theorem continuous_stationaryBellmanQ (κ : Kernel X X) [IsMarkovKernel κ]
    (hκ : IsWeakFellerKernel κ) (c : C(X × X × A, ℝ)) (γ : ℝ) (V : C(X, ℝ)) :
    Continuous (fun p : X × A ↦ ∫ y : X, (c (p.1, y, p.2) + γ * V y) ∂(κ p.1)) := by
  have hc_int : ∀ (x x' : X) (a : A),
      Integrable (fun y : X ↦ c (x', y, a)) (κ x) := fun x x' a ↦
    (BoundedContinuousFunction.mkOfCompact
      ⟨fun y : X ↦ c (x', y, a), by fun_prop⟩).integrable (κ x)
  have hV_int : ∀ x : X, Integrable (fun y : X ↦ γ * V y) (κ x) := fun x ↦
    ((BoundedContinuousFunction.mkOfCompact V).integrable (κ x)).const_mul γ
  have hsplit : (fun p : X × A ↦ ∫ y : X, (c (p.1, y, p.2) + γ * V y) ∂(κ p.1)) =
      fun p : X × A ↦ (∫ y : X, c (p.1, y, p.2) ∂(κ p.1)) + γ * ∫ y : X, V y ∂(κ p.1) := by
    ext p
    rw [integral_add (hc_int p.1 p.1 p.2) (hV_int p.1), integral_const_mul]
  rw [hsplit]
  refine Continuous.add ?_ (continuous_const.mul
    ((hκ.continuous_integral (BoundedContinuousFunction.mkOfCompact V)).comp continuous_fst))
  rw [continuous_iff_continuousAt]
  intro p₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  let W : Set ((X × A) × X) := {q | |c (q.1.1, q.2, q.1.2) - c (p₀.1, q.2, p₀.2)| < ε / 2}
  have hW_open : IsOpen W := isOpen_lt
    (continuous_abs.comp ((c.continuous.comp (by fun_prop)).sub (c.continuous.comp (by fun_prop))))
    continuous_const
  have hU_open : IsOpen {p : X × A | ∀ y : X, (p, y) ∈ W} :=
    TauCeti.isOpen_forall_prodMk_mem continuous_id hW_open
  have hp₀_U : p₀ ∈ {p : X × A | ∀ y : X, (p, y) ∈ W} := fun y ↦ by
    change |c (p₀.1, y, p₀.2) - c (p₀.1, y, p₀.2)| < ε / 2
    simpa [sub_self] using half_pos hε
  let f₀ : X →ᵇ ℝ :=
    BoundedContinuousFunction.mkOfCompact ⟨fun y : X ↦ c (p₀.1, y, p₀.2), by fun_prop⟩
  have hf₀_cont : ContinuousAt (fun x : X ↦ ∫ y : X, f₀ y ∂(κ x)) p₀.1 :=
    (hκ.continuous_integral f₀).continuousAt
  have hV_nhds : {x : X | |∫ y : X, f₀ y ∂(κ x) - ∫ y : X, f₀ y ∂(κ p₀.1)| < ε / 2} ∈ 𝓝 p₀.1 :=
    hf₀_cont.preimage_mem_nhds (Metric.ball_mem_nhds _ (half_pos hε))
  filter_upwards [hU_open.mem_nhds hp₀_U,
    continuous_fst.continuousAt.preimage_mem_nhds hV_nhds] with p hpW hpV
  have hc_p : Integrable (fun y : X ↦ c (p.1, y, p.2)) (κ p.1) := hc_int p.1 p.1 p.2
  have hc_p₀ : Integrable (fun y : X ↦ c (p₀.1, y, p₀.2)) (κ p.1) := hc_int p.1 p₀.1 p₀.2
  have hdiff_le :
      |∫ y : X, c (p.1, y, p.2) ∂(κ p.1) - ∫ y : X, c (p₀.1, y, p₀.2) ∂(κ p.1)| ≤ ε / 2 := by
    rw [← integral_sub hc_p hc_p₀]
    calc
      |∫ y : X, (c (p.1, y, p.2) - c (p₀.1, y, p₀.2)) ∂(κ p.1)|
        = ‖∫ y : X, (c (p.1, y, p.2) - c (p₀.1, y, p₀.2)) ∂(κ p.1)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ y : X, ‖c (p.1, y, p.2) - c (p₀.1, y, p₀.2)‖ ∂(κ p.1) :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ _, ε / 2 ∂(κ p.1) := by
        refine integral_mono (hc_p.sub hc_p₀).norm (integrable_const (ε / 2)) fun y ↦ ?_
        exact (hpW y).le
      _ = ε / 2 := by simp
  have htri :
      |(∫ y : X, c (p.1, y, p.2) ∂(κ p.1)) - ∫ y : X, c (p₀.1, y, p₀.2) ∂(κ p₀.1)| ≤
        |(∫ y : X, c (p.1, y, p.2) ∂(κ p.1)) - ∫ y : X, c (p₀.1, y, p₀.2) ∂(κ p.1)| +
          |(∫ y : X, f₀ y ∂(κ p.1)) - ∫ y : X, f₀ y ∂(κ p₀.1)| :=
    abs_sub_le _ _ _
  have hpV' : |(∫ y : X, f₀ y ∂(κ p.1)) - ∫ y : X, f₀ y ∂(κ p₀.1)| < ε / 2 := hpV
  rw [Real.dist_eq]
  linarith

variable [Nonempty A]

/-- Stationary Bellman operator $(\mathcal{T}_\gamma V)(x) =
\inf_{a \in A} \int_X (c(x, y, a) + \gamma V(y)) \, \kappa(x, \mathrm{d}y)$ on the Banach space
$C(X, \mathbb{R})$ for a compact state space $X$, compact nonempty action space $A$, weak-Feller
Markov transition kernel $\kappa$, continuous cost $c \in C(X \times X \times A, \mathbb{R})$,
and discount factor $\gamma \in \mathbb{R}$. -/
noncomputable def stationaryBellmanOp (κ : Kernel X X) [IsMarkovKernel κ]
    (hκ : IsWeakFellerKernel κ) (c : C(X × X × A, ℝ)) (γ : ℝ) (V : C(X, ℝ)) : C(X, ℝ) where
  toFun x := ⨅ a : A, ∫ y : X, (c (x, y, a) + γ * V y) ∂(κ x)
  continuous_toFun := continuous_ciInf_action
    ⟨fun p : X × A ↦ ∫ y : X, (c (p.1, y, p.2) + γ * V y) ∂(κ p.1),
      continuous_stationaryBellmanQ κ hκ c γ V⟩

/-- Pointwise evaluation of `stationaryBellmanOp κ hκ c γ V` at state `x`. -/
@[grind =]
lemma stationaryBellmanOp_apply (κ : Kernel X X) [IsMarkovKernel κ]
    (hκ : IsWeakFellerKernel κ) (c : C(X × X × A, ℝ)) (γ : ℝ) (V : C(X, ℝ)) (x : X) :
    stationaryBellmanOp κ hκ c γ V x =
      ⨅ a : A, ∫ y : X, (c (x, y, a) + γ * V y) ∂(κ x) :=
  by rfl

/-- Supremum-metric Lipschitz estimate
$\mathrm{dist}(\mathcal{T}_\gamma V_1, \mathcal{T}_\gamma V_2) \le |\gamma|\,
\mathrm{dist}(V_1, V_2)$ valid for all real $\gamma$ (both positive and negative). -/
theorem dist_stationaryBellmanOp_le (κ : Kernel X X) [IsMarkovKernel κ]
    (hκ : IsWeakFellerKernel κ) (c : C(X × X × A, ℝ)) (γ : ℝ) (V₁ V₂ : C(X, ℝ)) :
    dist (stationaryBellmanOp κ hκ c γ V₁) (stationaryBellmanOp κ hκ c γ V₂) ≤
      |γ| * dist V₁ V₂ := by
  rw [ContinuousMap.dist_le (mul_nonneg (abs_nonneg γ) dist_nonneg)]
  intro x
  rw [Real.dist_eq, abs_sub_le_iff]
  let Q : C(X, ℝ) → A → ℝ := fun V a ↦ ∫ y : X, (c (x, y, a) + γ * V y) ∂(κ x)
  have hQ_cont : ∀ V : C(X, ℝ), Continuous (Q V) := fun V ↦
    (continuous_stationaryBellmanQ κ hκ c γ V).comp (continuous_const.prodMk continuous_id)
  have hQ_att : ∀ V : C(X, ℝ), ∃ a : A, Q V a = ⨅ b : A, Q V b := fun V ↦ by
    obtain ⟨a, -, ha⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty (hQ_cont V).continuousOn
    exact ⟨a, le_antisymm (le_ciInf fun b ↦ ha (Set.mem_univ b))
      (ciInf_le (isCompact_range (hQ_cont V)).bddBelow a)⟩
  have hQ_diff : ∀ U₁ U₂ : C(X, ℝ), ∀ a : A, |Q U₁ a - Q U₂ a| ≤ |γ| * dist U₁ U₂ :=
    fun U₁ U₂ a ↦ by
      have hc_int : Integrable (fun y : X ↦ c (x, y, a)) (κ x) :=
        (BoundedContinuousFunction.mkOfCompact
          ⟨fun y : X ↦ c (x, y, a), by fun_prop⟩).integrable (κ x)
      have hU₁_int : Integrable (fun y : X ↦ γ * U₁ y) (κ x) :=
        ((BoundedContinuousFunction.mkOfCompact U₁).integrable (κ x)).const_mul γ
      have hU₂_int : Integrable (fun y : X ↦ γ * U₂ y) (κ x) :=
        ((BoundedContinuousFunction.mkOfCompact U₂).integrable (κ x)).const_mul γ
      have h1 : Integrable (fun y : X ↦ c (x, y, a) + γ * U₁ y) (κ x) := hc_int.add hU₁_int
      have h2 : Integrable (fun y : X ↦ c (x, y, a) + γ * U₂ y) (κ x) := hc_int.add hU₂_int
      have hsub : Q U₁ a - Q U₂ a = γ * ∫ y : X, (U₁ y - U₂ y) ∂(κ x) := by
        dsimp [Q]
        rw [← integral_sub h1 h2, ← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun y ↦ by ring)
      rw [hsub, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg γ)
      calc
        |∫ y : X, (U₁ y - U₂ y) ∂(κ x)|
          = ‖∫ y : X, (U₁ y - U₂ y) ∂(κ x)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ y : X, ‖U₁ y - U₂ y‖ ∂(κ x) := norm_integral_le_integral_norm _
        _ ≤ ∫ _, dist U₁ U₂ ∂(κ x) := integral_mono
            (((BoundedContinuousFunction.mkOfCompact U₁).integrable (κ x)).sub
              ((BoundedContinuousFunction.mkOfCompact U₂).integrable (κ x))).norm
            (integrable_const _) fun y ↦ by
              simpa only [Real.norm_eq_abs, ← Real.dist_eq] using ContinuousMap.dist_apply_le_dist y
        _ = dist U₁ U₂ := by simp
  have hstep : ∀ U₁ U₂ : C(X, ℝ),
      stationaryBellmanOp κ hκ c γ U₁ x - stationaryBellmanOp κ hκ c γ U₂ x ≤
        |γ| * dist U₁ U₂ := fun U₁ U₂ ↦ by
    obtain ⟨a, ha⟩ := hQ_att U₂
    have hU₁ : stationaryBellmanOp κ hκ c γ U₁ x ≤ Q U₁ a :=
      ciInf_le (isCompact_range (hQ_cont U₁)).bddBelow a
    have hU₂ : stationaryBellmanOp κ hκ c γ U₂ x = Q U₂ a := ha.symm
    linarith [hU₂, hU₁, (abs_le.mp (hQ_diff U₁ U₂ a)).2]
  exact ⟨hstep V₁ V₂, by simpa only [dist_comm] using hstep V₂ V₁⟩

/-- Lipschitz continuity of `stationaryBellmanOp κ hκ c γ` with Lipschitz constant `|γ|` on
$C(X, \mathbb{R})$ for arbitrary $\gamma \in \mathbb{R}$. -/
theorem lipschitzWith_stationaryBellmanOp (κ : Kernel X X) [IsMarkovKernel κ]
    (hκ : IsWeakFellerKernel κ) (c : C(X × X × A, ℝ)) (γ : ℝ) :
    LipschitzWith ⟨|γ|, abs_nonneg γ⟩ (stationaryBellmanOp κ hκ c γ) :=
  LipschitzWith.of_dist_le_mul fun V₁ V₂ ↦ dist_stationaryBellmanOp_le κ hκ c γ V₁ V₂

/-- Banach contraction property of `stationaryBellmanOp κ hκ c γ` on the Banach space
$C(X, \mathbb{R})$ with contraction constant $|\gamma| < 1$ (for all $\gamma \in (-1, 1)$). -/
theorem contractingWith_stationaryBellmanOp (κ : Kernel X X) [IsMarkovKernel κ]
    (hκ : IsWeakFellerKernel κ) (c : C(X × X × A, ℝ)) {γ : ℝ} (hγ : |γ| < 1) :
    ContractingWith ⟨|γ|, abs_nonneg γ⟩ (stationaryBellmanOp κ hκ c γ) :=
  ⟨hγ, lipschitzWith_stationaryBellmanOp κ hκ c γ⟩

/-- Unique continuous solution $\tilde{V} \in C(X, \mathbb{R})$ of the stationary Bellman
Eq. (5.7) when $|\gamma| < 1$ (and $0$ outside the contractive regime). -/
noncomputable def bellmanFixedPoint (κ : Kernel X X) [IsMarkovKernel κ]
    (hκ : IsWeakFellerKernel κ) (c : C(X × X × A, ℝ)) (γ : ℝ) : C(X, ℝ) := by
  classical
  exact if hγ : |γ| < 1 then
    (contractingWith_stationaryBellmanOp κ hκ c hγ).fixedPoint (stationaryBellmanOp κ hκ c γ)
  else 0

/-- Within the contractive regime $|\gamma| < 1$, `bellmanFixedPoint` equals the Banach fixed
point of `stationaryBellmanOp`. -/
lemma bellmanFixedPoint_eq_fixedPoint (κ : Kernel X X) [IsMarkovKernel κ]
    (hκ : IsWeakFellerKernel κ) (c : C(X × X × A, ℝ)) {γ : ℝ} (hγ : |γ| < 1) :
    bellmanFixedPoint κ hκ c γ =
      (contractingWith_stationaryBellmanOp κ hκ c hγ).fixedPoint
        (stationaryBellmanOp κ hκ c γ) := dite_eq_left hγ

/-- `bellmanFixedPoint` satisfies the stationary Bellman fixed-point Eq. (5.7) pointwise at
every state $x \in X$ when $|\gamma| < 1$. -/
theorem bellmanFixedPoint_eq (κ : Kernel X X) [IsMarkovKernel κ]
    (hκ : IsWeakFellerKernel κ) (c : C(X × X × A, ℝ)) {γ : ℝ} (hγ : |γ| < 1) (x : X) :
    bellmanFixedPoint κ hκ c γ x =
      ⨅ a : A, ∫ y : X, (c (x, y, a) + γ * bellmanFixedPoint κ hκ c γ y) ∂(κ x) := by
  rw [bellmanFixedPoint_eq_fixedPoint κ hκ c hγ]
  exact (DFunLike.congr_fun
    (contractingWith_stationaryBellmanOp κ hκ c hγ).fixedPoint_isFixedPt x).symm

/-- Uniqueness of the continuous Bellman fixed point in $C(X, \mathbb{R})$ when $|\gamma| < 1$. -/
theorem bellmanFixedPoint_unique (κ : Kernel X X) [IsMarkovKernel κ]
    (hκ : IsWeakFellerKernel κ) (c : C(X × X × A, ℝ)) {γ : ℝ} (hγ : |γ| < 1)
    {V : C(X, ℝ)} (hV : ∀ x : X, V x = ⨅ a : A, ∫ y : X, (c (x, y, a) + γ * V y) ∂(κ x)) :
    V = bellmanFixedPoint κ hκ c γ := by
  rw [bellmanFixedPoint_eq_fixedPoint κ hκ c hγ]
  exact (contractingWith_stationaryBellmanOp κ hκ c hγ).fixedPoint_unique
    (ContinuousMap.ext fun x ↦ (hV x).symm)

/-- Uniform convergence of value iteration $(\mathcal{T}_\gamma)^{[k]} V_0 \to \tilde{V}$ in
the supremum norm on $C(X, \mathbb{R})$ from any initial continuous iterate $V_0 \in C(X,
\mathbb{R})$ when $|\gamma| < 1$. -/
theorem tendsto_iterate_stationaryBellmanOp (κ : Kernel X X) [IsMarkovKernel κ]
    (hκ : IsWeakFellerKernel κ) (c : C(X × X × A, ℝ)) {γ : ℝ} (hγ : |γ| < 1) (V₀ : C(X, ℝ)) :
    Tendsto (fun k : ℕ ↦ (stationaryBellmanOp κ hκ c γ)^[k] V₀) atTop
      (𝓝 (bellmanFixedPoint κ hκ c γ)) := by
  rw [bellmanFixedPoint_eq_fixedPoint κ hκ c hγ]
  exact (contractingWith_stationaryBellmanOp κ hκ c hγ).tendsto_iterate_fixedPoint V₀

/-- **Theorem 5.2** (Dommel–Pichler): on a compact state space $X$ and compact nonempty action
space $A$, for any weak-Feller Markov kernel $\kappa$, continuous one-step cost
$c \in C(X \times X \times A, \mathbb{R})$, and discount factor $|\gamma| < 1$, there exists a
unique continuous value function $\tilde{V} \in C(X, \mathbb{R})$ solving the stationary Bellman
Eq. (5.7). -/
theorem existsUnique_continuous_bellmanFixedPoint (κ : Kernel X X) [IsMarkovKernel κ]
    (hκ : IsWeakFellerKernel κ) (c : C(X × X × A, ℝ)) {γ : ℝ} (hγ : |γ| < 1) :
    ∃! V : C(X, ℝ), ∀ x : X, V x = ⨅ a : A, ∫ y : X, (c (x, y, a) + γ * V y) ∂(κ x) :=
  ⟨bellmanFixedPoint κ hκ c γ, bellmanFixedPoint_eq κ hκ c hγ,
    fun _ hV ↦ bellmanFixedPoint_unique κ hκ c hγ hV⟩

/-- **Theorem 5.2** (Euclidean compact-subset form): specialization of
`existsUnique_continuous_bellmanFixedPoint` to any compact subset $K \subseteq \mathbb{R}^n$. -/
theorem existsUnique_continuous_bellmanFixedPoint_subset {n : ℕ} {K : Set (Fin n → ℝ)}
    (hKc : IsCompact K) (κ : Kernel K K) [IsMarkovKernel κ]
    (hκ : IsWeakFellerKernel κ) (c : C(K × K × A, ℝ)) {γ : ℝ} (hγ : |γ| < 1) :
    ∃! V : C(K, ℝ), ∀ x : K, V x = ⨅ a : A, ∫ y : K, (c (x, y, a) + γ * V y) ∂(κ x) := by
  have hcomp : CompactSpace K := isCompact_iff_compactSpace.mp hKc
  exact existsUnique_continuous_bellmanFixedPoint κ hκ c hγ

/-- SDDP / independent-transition specialization of Theorem 5.2: for a constant Markov kernel
$\kappa(x) = \mu$ on a compact state space $X$, weak-Feller continuity holds automatically, so the
independent stationary Bellman equation has a unique continuous solution $\tilde{V} \in
C(X, \mathbb{R})$ whenever $|\gamma| < 1$. -/
theorem existsUnique_continuous_bellmanFixedPoint_indep (μ : Measure X) [IsProbabilityMeasure μ]
    (c : C(X × X × A, ℝ)) {γ : ℝ} (hγ : |γ| < 1) :
    ∃! V : C(X, ℝ), ∀ x : X, V x = ⨅ a : A, ∫ y : X, (c (x, y, a) + γ * V y) ∂μ := by
  have hκ : IsWeakFellerKernel (Kernel.const X μ) := isWeakFellerKernel_const μ
  simpa only [Kernel.const_apply] using
    existsUnique_continuous_bellmanFixedPoint (Kernel.const X μ) hκ c hγ

end StationaryContraction

section SharpnessCounterexamples

private lemma tendsto_inv_succ_Icc :
    Tendsto
      (fun k : ℕ ↦ (⟨1 / ((k : ℝ) + 1),
        ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩⟩ : Set.Icc (0 : ℝ) 1))
      atTop (𝓝 ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩) := by
  rw [tendsto_subtype_rng]
  simpa only [Subtype.coe_mk] using tendsto_one_div_add_atTop_nhds_zero_nat

private lemma not_continuousAt_Icc_zero_of_eq_ite {f : Set.Icc (0 : ℝ) 1 → ℝ}
    {a b : ℝ} (hab : a ≠ b)
    (hf : ∀ x : Set.Icc (0 : ℝ) 1, f x = if x.1 = 0 then a else b) :
    ¬ ContinuousAt f ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ := by
  intro hcont
  let x₀ : Set.Icc (0 : ℝ) 1 := ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
  have hlim : Tendsto (fun k : ℕ ↦ f ⟨1 / ((k : ℝ) + 1),
      ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩⟩) atTop (𝓝 (f x₀)) :=
    hcont.tendsto.comp tendsto_inv_succ_Icc
  have hseq : (fun k : ℕ ↦ f ⟨1 / ((k : ℝ) + 1),
      ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩⟩) = fun _ ↦ b := by
    ext k
    rw [hf]
    have hne : (1 / ((k : ℝ) + 1)) ≠ 0 := one_div_ne_zero (Nat.cast_add_one_pos k).ne'
    exact ite_eq_right hne
  have hval0 : f x₀ = a := by rw [hf x₀]; exact ite_eq_left rfl
  rw [hseq, hval0] at hlim
  exact hab (tendsto_nhds_unique hlim (tendsto_const_nhds (x := b)))

/-- Sharpness counterexample for omitting action-space compactness in Theorem 5.2: on the compact
state interval $K = [0, 1]$ with noncompact action space $A = \mathbb{R}$, smooth cost
$c(x, y, u) = (x u - 1)^2$, discount $\gamma = 0$, and deterministic identity kernel
$\kappa(x) = \delta_x$, the one-step Bellman infimum
$x \mapsto \inf_{u \in \mathbb{R}} \int c(x, y, u)\,\kappa(x, \mathrm{d}y)$ is discontinuous at
$x = 0$. -/
theorem not_continuous_inf_unbounded_action :
    let K := Set.Icc (0 : ℝ) 1
    let c : K → K → ℝ → ℝ := fun x _ u ↦ (x.1 * u - 1) ^ 2
    let κ : Kernel K K := Kernel.id
    ¬ ContinuousAt (fun x : K ↦ ⨅ u : ℝ, ∫ y : K, c x y u ∂(κ x))
      ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ := by
  intro K c κ
  refine not_continuousAt_Icc_zero_of_eq_ite (a := 1) (b := 0) (by norm_num) fun x ↦ ?_
  have hint : ∀ u : ℝ, (∫ y : K, c x y u ∂(κ x)) = (x.1 * u - 1) ^ 2 := fun u ↦ by
    change ∫ _ : K, (x.1 * u - 1) ^ 2 ∂(Kernel.id x) = (x.1 * u - 1) ^ 2
    rw [Kernel.id_apply, integral_dirac' _ x stronglyMeasurable_const]
  simp_rw [hint]
  by_cases hx : x.1 = 0
  · simp [hx]
  · rw [ite_eq_right hx]
    refine le_antisymm ?_ (le_ciInf fun u ↦ sq_nonneg _)
    have hbdd : BddBelow (Set.range fun u : ℝ ↦ (x.1 * u - 1) ^ 2) :=
      ⟨0, by rintro _ ⟨u, rfl⟩; exact sq_nonneg _⟩
    refine (ciInf_le hbdd x.1⁻¹).trans_eq ?_
    rw [mul_inv_cancel₀ hx, sub_self, sq, mul_zero]

/-- Sharpness counterexample for omitting weak-Feller continuity in Theorem 5.2: on the compact
state interval $K = [0, 1]$ with compact action space $A = \mathrm{Unit}$, continuous cost
$c(x, y, ()) = y$, and discount $\gamma = 0$, the discontinuous Markov kernel
$\kappa(x) = \text{if } x = 0 \text{ then } \delta_0 \text{ else } \delta_1$ fails
weak-Feller continuity and yields a Bellman operator whose value at $x = 0$ is discontinuous. -/
theorem not_continuous_nonFeller_kernel :
    let K := Set.Icc (0 : ℝ) 1
    let x₀ : K := ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
    let x₁ : K := ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩
    let g : K → K := fun x ↦ if x.1 = 0 then x₀ else x₁
    ∃ hg : Measurable g,
      let κ : Kernel K K := Kernel.deterministic g hg
      IsMarkovKernel κ ∧ ¬ IsWeakFellerKernel κ ∧
        ¬ ContinuousAt (fun x : K ↦ ⨅ _ : Unit, ∫ y : K, (y.1 : ℝ) ∂(κ x)) x₀ := by
  intro K x₀ x₁ g
  have hset : MeasurableSet {x : K | x.1 = 0} :=
    continuous_subtype_val.measurable (measurableSet_singleton 0)
  have hg : Measurable g := Measurable.ite hset measurable_const measurable_const
  refine ⟨hg, inferInstance, ?_, ?_⟩
  · intro hwf
    have hcont := (hwf.continuous_integral (BoundedContinuousFunction.mkOfCompact
      ⟨fun y : K ↦ y.1, continuous_subtype_val⟩)).continuousAt (x := x₀)
    refine not_continuousAt_Icc_zero_of_eq_ite (a := 0) (b := 1) (by norm_num) (fun x ↦ ?_) hcont
    dsimp only [BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk]
    rw [Kernel.deterministic_apply,
      integral_dirac' _ (g x) continuous_subtype_val.measurable.stronglyMeasurable]
    dsimp only [g, x₀, x₁]
    by_cases hx : x.1 = 0 <;> simp [hx]
  · refine not_continuousAt_Icc_zero_of_eq_ite (a := 0) (b := 1) (by norm_num) fun x ↦ ?_
    rw [ciInf_const, Kernel.deterministic_apply,
      integral_dirac' _ (g x) continuous_subtype_val.measurable.stronglyMeasurable]
    dsimp only [g, x₀, x₁]
    by_cases hx : x.1 = 0 <;> simp [hx]

end SharpnessCounterexamples

end InfiniteHorizonBellman

section SDDP

/-! ### Section 5.4: Stochastic Dual Dynamic Programming (SDDP, Eq. (5.8)) -/

/-- SDDP conditional expectation collapse (Eq. (5.8) / `eq:SDDP`): when the next state
$X_{t+1}$ is independent of the past history $X_{:t} = (X_0, \dots, X_t)$, the conditional
expectation $\mathbb{E}[c(x, X_{t+1}, u) + \gamma V(X_{t+1}) \mid \sigma(X_{:t})]$ collapses
almost surely to the unconditional expectation $\mathbb{E}[c(x, X_{t+1}, u) + \gamma V(X_{t+1})]$.
-/
theorem sddp_condExp_eq_integral {Ω S A : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace S]
    (X : ℕ → Ω → S) (hX : ∀ k : ℕ, Measurable (X k)) (t : ℕ)
    (hIndep : IndepFun (X (t + 1)) (fun ω (i : Fin (t + 1)) ↦ X i.1 ω) P)
    (c : S → S → A → ℝ) (V : S → ℝ) (γ : ℝ) (x : S) (u : A)
    (hc : Measurable (fun y : S ↦ c x y u)) (hV : Measurable V) :
    P[fun ω ↦ c x (X (t + 1) ω) u + γ * V (X (t + 1) ω) |
        MeasurableSpace.comap (fun ω (i : Fin (t + 1)) ↦ X i.1 ω) inferInstance] =ᵐ[P]
      fun _ ↦ ∫ ω, (c x (X (t + 1) ω) u + γ * V (X (t + 1) ω)) ∂P := by
  have hle₁ : MeasurableSpace.comap (X (t + 1)) inferInstance ≤ mΩ := (hX (t + 1)).comap_le
  have hle₂ : MeasurableSpace.comap (fun ω (i : Fin (t + 1)) ↦ X i.1 ω) inferInstance ≤ mΩ :=
    (measurable_pi_iff.mpr fun i : Fin (t + 1) ↦ hX i.1).comap_le
  have hg : Measurable (fun y : S ↦ c x y u + γ * V y) := hc.add (measurable_const.mul hV)
  have hf_meas : @Measurable Ω ℝ (MeasurableSpace.comap (X (t + 1)) inferInstance) _
      (fun ω ↦ c x (X (t + 1) ω) u + γ * V (X (t + 1) ω)) :=
    @Measurable.comp Ω S ℝ (MeasurableSpace.comap (X (t + 1)) inferInstance) _ _ _ _ hg
      (comap_measurable (X (t + 1)))
  have hindp : Indep (MeasurableSpace.comap (X (t + 1)) inferInstance)
      (MeasurableSpace.comap (fun ω (i : Fin (t + 1)) ↦ X i.1 ω) inferInstance) P :=
    (IndepFun_iff_Indep (X (t + 1)) (fun ω (i : Fin (t + 1)) ↦ X i.1 ω) P).mp hIndep
  exact condExp_indep_eq hle₁ hle₂ hf_meas.stronglyMeasurable hindp

/-- SDDP conditional expectation collapse deduced directly from mutual stagewise independence
`iIndepFun X P` of the entire process $(X_k)_{k \in \mathbb{N}}$. -/
theorem sddp_condExp_eq_integral_of_iIndepFun {Ω S A : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace S]
    (X : ℕ → Ω → S) (hX : ∀ k : ℕ, Measurable (X k)) (hIndep : iIndepFun X P) (t : ℕ)
    (c : S → S → A → ℝ) (V : S → ℝ) (γ : ℝ) (x : S) (u : A)
    (hc : Measurable (fun y : S ↦ c x y u)) (hV : Measurable V) :
    P[fun ω ↦ c x (X (t + 1) ω) u + γ * V (X (t + 1) ω) |
        MeasurableSpace.comap (fun ω (i : Fin (t + 1)) ↦ X i.1 ω) inferInstance] =ᵐ[P]
      fun _ ↦ ∫ ω, (c x (X (t + 1) ω) u + γ * V (X (t + 1) ω)) ∂P := by
  have hdisj : Disjoint ({t + 1} : Finset ℕ) (Finset.range (t + 1)) := by
    rw [Finset.disjoint_singleton_left, Finset.mem_range]; exact lt_irrefl (t + 1)
  have hfin := hIndep.indepFun_finset {t + 1} (Finset.range (t + 1)) hdisj hX
  have hHead : Measurable (fun p : ∀ _ : ({t + 1} : Finset ℕ), S ↦
      p ⟨t + 1, Finset.mem_singleton_self (t + 1)⟩) := measurable_pi_apply _
  have hHist : Measurable (fun p : ∀ _ : Finset.range (t + 1), S ↦
      fun i : Fin (t + 1) ↦ p ⟨i.1, Finset.mem_range.mpr i.2⟩) :=
    measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
  exact sddp_condExp_eq_integral X hX t (hfin.comp hHead hHist) c V γ x u hc hV

/-- SDDP Bellman essential-infimum collapse (Eq. (5.8)) over an arbitrary
(possibly uncountable) nonempty action space $A$: under stagewise independence of
$(X_k)_{k \in \mathbb{N}}$, the essential infimum over $u \in A$ of conditional expectations given
$X_{:t}$ coincides almost surely with the unconditional SDDP infimum
$\inf_{u \in A} \mathbb{E}[c(x, X_{t+1}, u) + \gamma V(X_{t+1})]$. -/
theorem sddp_familyEssInf_condExp_eq_iInf_integral {Ω S A : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace S] [Nonempty A]
    (X : ℕ → Ω → S) (hX : ∀ k : ℕ, Measurable (X k)) (hIndep : iIndepFun X P) (t : ℕ)
    (c : S → S → A → ℝ) (V : S → ℝ) (γ : ℝ) (x : S)
    (hc : ∀ u : A, Measurable (fun y : S ↦ c x y u)) (hV : Measurable V)
    (hbdd : BddBelow (Set.range fun u : A ↦
      ∫ ω', (c x (X (t + 1) ω') u + γ * V (X (t + 1) ω')) ∂P)) :
    familyEssInf P {Z : Ω → ℝ | ∃ u : A,
      Z = P[fun ω' ↦ c x (X (t + 1) ω') u + γ * V (X (t + 1) ω') |
        MeasurableSpace.comap (fun ω' (i : Fin (t + 1)) ↦ X i.1 ω') inferInstance]} =ᵐ[P]
      fun _ ↦ ⨅ u : A, ∫ ω', (c x (X (t + 1) ω') u + γ * V (X (t + 1) ω')) ∂P := by
  have hm : MeasurableSpace.comap (fun ω' (i : Fin (t + 1)) ↦ X i.1 ω') inferInstance ≤ mΩ :=
    (measurable_pi_iff.mpr fun i : Fin (t + 1) ↦ hX i.1).comap_le
  let m : MeasurableSpace Ω :=
    MeasurableSpace.comap (fun ω' (i : Fin (t + 1)) ↦ X i.1 ω') inferInstance
  let I : A → ℝ := fun u ↦ ∫ ω', (c x (X (t + 1) ω') u + γ * V (X (t + 1) ω')) ∂P
  let I₀ : ℝ := ⨅ u : A, I u
  let ℱ : Set (Ω → ℝ) := {Z | ∃ u : A,
    Z = P[fun ω' ↦ c x (X (t + 1) ω') u + γ * V (X (t + 1) ω') | m]}
  obtain ⟨u₀⟩ := ‹Nonempty A›
  have hℱ_ne : ℱ.Nonempty := ⟨_, u₀, rfl⟩
  have hℱ_meas : ∀ Z ∈ ℱ, AEMeasurable Z P := by
    rintro _ ⟨_, rfl⟩
    exact (stronglyMeasurable_condExp.measurable.mono hm le_rfl).aemeasurable
  have hce : ∀ u : A,
      P[fun ω' ↦ c x (X (t + 1) ω') u + γ * V (X (t + 1) ω') | m] =ᵐ[P] fun _ ↦ I u :=
    fun u ↦ sddp_condExp_eq_integral_of_iIndepFun X hX hIndep t c V γ x u (hc u) hV
  have hℱ_bdd : ∃ L : Ω → ℝ, AEMeasurable L P ∧ ∀ Z ∈ ℱ, L ≤ᵐ[P] Z := by
    refine ⟨fun _ ↦ I₀, aemeasurable_const, ?_⟩
    rintro _ ⟨u, rfl⟩
    exact EventuallyLE.trans (ae_of_all _ fun _ ↦ ciInf_le hbdd u) (hce u).symm.le
  refine EventuallyLE.antisymm ?_ ?_
  · have hmin : ∀ n : ℕ, ∃ u : A, I u < I₀ + 1 / ((n : ℝ) + 1) := fun n ↦
      exists_lt_of_ciInf_lt (lt_add_of_pos_right I₀ (by positivity))
    choose seq hseq using hmin
    have hae_seq : ∀ᵐ ω ∂P, ∀ n : ℕ, familyEssInf P ℱ ω ≤ I (seq n) := by
      refine ae_all_iff.mpr fun n ↦ ?_
      exact (familyEssInf_ae_le hℱ_meas hℱ_bdd ⟨seq n, rfl⟩).trans (hce (seq n)).le
    filter_upwards [hae_seq] with ω hω
    have htend : Tendsto (fun n : ℕ ↦ I₀ + 1 / ((n : ℝ) + 1)) atTop (𝓝 I₀) := by
      simpa only [add_zero] using
        tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact ge_of_tendsto htend (Eventually.of_forall fun n ↦ (hω n).trans (hseq n).le)
  · refine ae_le_familyEssInf hℱ_ne hℱ_meas hℱ_bdd aemeasurable_const ?_
    rintro _ ⟨u, rfl⟩
    exact EventuallyLE.trans (ae_of_all _ fun _ ↦ ciInf_le hbdd u) (hce u).symm.le

/-- SDDP Bellman infimum collapse (Eq. (5.8)) over a countable action space:
under stagewise independence of $(X_k)_{k \in \mathbb{N}}$, the pointwise infimum over actions of
conditional expectations given $X_{:t}$ coincides almost surely with the unconditional SDDP infimum.
-/
theorem sddp_iInf_condExp_eq_iInf_integral {Ω S A : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace S] [Countable A]
    (X : ℕ → Ω → S) (hX : ∀ k : ℕ, Measurable (X k)) (hIndep : iIndepFun X P) (t : ℕ)
    (c : S → S → A → ℝ) (V : S → ℝ) (γ : ℝ) (x : S)
    (hc : ∀ u : A, Measurable (fun y : S ↦ c x y u)) (hV : Measurable V) :
    ∀ᵐ ω ∂P,
      (⨅ u : A, P[fun ω' ↦ c x (X (t + 1) ω') u + γ * V (X (t + 1) ω') |
        MeasurableSpace.comap (fun ω' (i : Fin (t + 1)) ↦ X i.1 ω') inferInstance] ω) =
        ⨅ u : A, ∫ ω', (c x (X (t + 1) ω') u + γ * V (X (t + 1) ω')) ∂P := by
  have hae : ∀ᵐ ω ∂P, ∀ u : A,
      P[fun ω' ↦ c x (X (t + 1) ω') u + γ * V (X (t + 1) ω') |
        MeasurableSpace.comap (fun ω' (i : Fin (t + 1)) ↦ X i.1 ω') inferInstance] ω =
        ∫ ω', (c x (X (t + 1) ω') u + γ * V (X (t + 1) ω')) ∂P :=
    ae_all_iff.mpr fun u ↦ sddp_condExp_eq_integral_of_iIndepFun X hX hIndep t c V γ x u
      (hc u) hV
  filter_upwards [hae] with ω hω
  congr 1; ext u; exact hω u

end SDDP

section IntendedDomainWitness

open scoped Papers.arxiv_2102_07464

/-! ### Nontrivial intended-domain witness on $[0, 1]$ -/

/-- Binary convex mixtures of weak-Feller transition kernels are weak-Feller. -/
theorem isWeakFellerKernel_binaryMixtureKernel {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [MeasurableSpace X] [MeasurableSpace Y]
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {κ₁ κ₂ : Kernel X Y}
    (hκ₁ : IsWeakFellerKernel κ₁) (hκ₂ : IsWeakFellerKernel κ₂) :
    IsWeakFellerKernel (binaryMixtureKernel α κ₁ κ₂) := by
  have hfin₁ : IsFiniteKernel κ₁ := hκ₁.isFiniteKernel
  have hfin₂ : IsFiniteKernel κ₂ := hκ₂.isFiniteKernel
  have hfin_mix : IsFiniteKernel (binaryMixtureKernel α κ₁ κ₂) := by
    refine ⟨ENNReal.ofReal α * κ₁.bound + ENNReal.ofReal (1 - α) * κ₂.bound,
      ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Kernel.bound_lt_top κ₁),
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Kernel.bound_lt_top κ₂)⟩, fun x ↦ ?_⟩
    rw [binaryMixtureKernel_apply, binaryMixtureMeasure_apply]
    exact add_le_add (mul_le_mul_of_nonneg_left (Kernel.measure_le_bound κ₁ x Set.univ) zero_le)
      (mul_le_mul_of_nonneg_left (Kernel.measure_le_bound κ₂ x Set.univ) zero_le)
  refine ⟨hfin_mix, fun f ↦ ⟨fun x ↦ ?_, ?_⟩⟩
  · rw [binaryMixtureKernel_apply, binaryMixtureMeasure_def]
    exact ((hκ₁.integrable f x).smul_measure ENNReal.ofReal_ne_top).add_measure
      ((hκ₂.integrable f x).smul_measure ENNReal.ofReal_ne_top)
  · have h_eq : (fun x : X ↦ ∫ y : Y, f y ∂(binaryMixtureKernel α κ₁ κ₂ x)) =
        fun x : X ↦ α * (∫ y : Y, f y ∂(κ₁ x)) + (1 - α) * ∫ y : Y, f y ∂(κ₂ x) := by
      ext x
      rw [binaryMixtureKernel_apply, binaryMixtureMeasure_def,
        integral_add_measure ((hκ₁.integrable f x).smul_measure ENNReal.ofReal_ne_top)
          ((hκ₂.integrable f x).smul_measure ENNReal.ofReal_ne_top),
        integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul,
        ENNReal.toReal_ofReal hα0, ENNReal.toReal_ofReal (sub_nonneg.mpr hα1)]
    rw [h_eq]
    exact (continuous_const.mul (hκ₁.continuous_integral f)).add
      (continuous_const.mul (hκ₂.continuous_integral f))

/-- Concrete nontrivial weak-Feller Markov kernel $\kappa(x) = \frac{1}{2}\delta_x +
\frac{1}{2}\delta_0$ on the compact unit interval $K = [0, 1]$. -/
noncomputable def unitIntervalBellmanKernel :
    Kernel (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1) :=
  binaryMixtureKernel (1 / 2 : ℝ) Kernel.id
    (Kernel.const (Set.Icc (0 : ℝ) 1) (Measure.dirac ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩))

/-- `unitIntervalBellmanKernel` is a Markov transition kernel. -/
scoped instance instIsMarkovKernelUnitIntervalBellmanKernel :
    IsMarkovKernel unitIntervalBellmanKernel :=
  ⟨fun x ↦ ⟨by
    rw [unitIntervalBellmanKernel, binaryMixtureKernel_apply, binaryMixtureMeasure_apply,
      measure_univ, measure_univ, mul_one, mul_one,
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num⟩⟩

/-- `unitIntervalBellmanKernel` satisfies the weak-Feller continuity property. -/
theorem isWeakFellerKernel_unitIntervalBellmanKernel :
    IsWeakFellerKernel unitIntervalBellmanKernel := by
  rw [isWeakFellerKernel_iff_forall_continuous]
  intro f
  have h_eq : (fun x : Set.Icc (0 : ℝ) 1 ↦
      ∫ y : Set.Icc (0 : ℝ) 1, f y ∂(unitIntervalBellmanKernel x)) =
      fun x ↦ (1 / 2 : ℝ) * f x + (1 / 2 : ℝ) * f ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ := by
    ext x
    rw [unitIntervalBellmanKernel, binaryMixtureKernel_apply, binaryMixtureMeasure_def,
      integral_add_measure ((f.integrable _).smul_measure ENNReal.ofReal_ne_top)
        ((f.integrable _).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul,
      Kernel.id_apply, Kernel.const_apply,
      integral_dirac' _ x f.continuous.measurable.stronglyMeasurable,
      integral_dirac' _ _ f.continuous.measurable.stronglyMeasurable]
    norm_num
  rw [h_eq]
  exact (continuous_const.mul f.continuous).add continuous_const

/-- Non-degeneracy of `unitIntervalBellmanKernel`: it is neither the deterministic identity kernel
nor a constant kernel. -/
theorem unitIntervalBellmanKernel_nontrivial :
    unitIntervalBellmanKernel ≠ Kernel.id ∧
      ∃ x₀ x₁ : Set.Icc (0 : ℝ) 1,
        unitIntervalBellmanKernel x₀ ≠ unitIntervalBellmanKernel x₁ := by
  let p₀ : Set.Icc (0 : ℝ) 1 := ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
  let p₁ : Set.Icc (0 : ℝ) 1 := ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩
  have hne : p₀ ≠ p₁ := fun h ↦ by
    have : (0 : ℝ) = 1 := congrArg Subtype.val h; norm_num at this
  refine ⟨fun hEq ↦ ?_, p₀, p₁, fun hEq ↦ ?_⟩
  · have h1 := congrArg (fun μ : Measure (Set.Icc (0 : ℝ) 1) ↦ μ {p₀})
      (DFunLike.congr_fun hEq p₁)
    change (binaryMixtureMeasure (1 / 2) (Measure.dirac p₁) (Measure.dirac p₀)) {p₀} =
      (Measure.dirac p₁ : Measure (Set.Icc (0 : ℝ) 1)) {p₀} at h1
    rw [binaryMixtureMeasure_apply] at h1
    simp only [Measure.dirac_apply' _ (measurableSet_singleton p₀),
      Set.indicator_of_mem (Set.mem_singleton p₀),
      Set.indicator_of_notMem (show p₁ ∉ ({p₀} : Set (Set.Icc (0 : ℝ) 1)) from hne.symm)] at h1
    norm_num at h1
  · have h1 := congrArg (fun μ : Measure (Set.Icc (0 : ℝ) 1) ↦ μ {p₁}) hEq
    change (binaryMixtureMeasure (1 / 2) (Measure.dirac p₀) (Measure.dirac p₀)) {p₁} =
      (binaryMixtureMeasure (1 / 2) (Measure.dirac p₁) (Measure.dirac p₀)) {p₁} at h1
    simp only [binaryMixtureMeasure_apply, Measure.dirac_apply' _ (measurableSet_singleton p₁),
      Set.indicator_of_mem (Set.mem_singleton p₁),
      Set.indicator_of_notMem (show p₀ ∉ ({p₁} : Set (Set.Icc (0 : ℝ) 1)) from hne)] at h1
    norm_num at h1

/-- Concrete continuous one-step cost function $c(x, y, u) = (x - u)^2 + y$ on
$[0, 1] \times [0, 1] \times [0, 1]$. -/
def unitIntervalBellmanCost :
    C(Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1, ℝ) where
  toFun p := (p.1.1 - p.2.2.1) ^ 2 + p.2.1.1
  continuous_toFun := by fun_prop

/-- Intended-domain witness instantiating Theorem 5.2 (`existsUnique_continuous_bellmanFixedPoint`)
and uniform value-iteration convergence on $K = [0, 1]$, $A = [0, 1]$, $c(x, y, u) = (x - u)^2 +
y$, $\gamma = 1 / 2$, and the nontrivial weak-Feller mixture kernel $\kappa(x) = \frac{1}{2}\delta_x
+ \frac{1}{2}\delta_0$. -/
theorem existsUnique_unitInterval_bellmanFixedPoint :
    (∃! V : C(Set.Icc (0 : ℝ) 1, ℝ), ∀ x : Set.Icc (0 : ℝ) 1,
      V x = ⨅ u : Set.Icc (0 : ℝ) 1,
        ∫ y : Set.Icc (0 : ℝ) 1, (unitIntervalBellmanCost (x, y, u) + (1 / 2 : ℝ) * V y)
          ∂(unitIntervalBellmanKernel x)) ∧
      Tendsto (fun k : ℕ ↦ (stationaryBellmanOp unitIntervalBellmanKernel
          isWeakFellerKernel_unitIntervalBellmanKernel unitIntervalBellmanCost (1 / 2 : ℝ))^[k] 0)
        atTop (𝓝 (bellmanFixedPoint unitIntervalBellmanKernel
          isWeakFellerKernel_unitIntervalBellmanKernel unitIntervalBellmanCost (1 / 2 : ℝ))) :=
  ⟨existsUnique_continuous_bellmanFixedPoint unitIntervalBellmanKernel
      isWeakFellerKernel_unitIntervalBellmanKernel unitIntervalBellmanCost (by norm_num),
    tendsto_iterate_stationaryBellmanOp unitIntervalBellmanKernel
      isWeakFellerKernel_unitIntervalBellmanKernel unitIntervalBellmanCost (by norm_num) 0⟩

end IntendedDomainWitness

end Papers.arxiv_2102_07464
