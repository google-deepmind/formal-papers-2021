module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keqin Liu, "Relaxed Indexability and Index
   Policy for Partially Observable Restless Bandits", arXiv:2107.11939 (v4),
   https://arxiv.org/abs/2107.11939, DOI: https://doi.org/10.1287/mnsc.2022.02831. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import «Papers».arxiv_2107_11939.ValueFunction

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Topology.Bases
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Sequences

/-!
# Equivalent Condition for Indexability and Universal Indexability for $\beta \le 1/2$

Proves Theorem 1 (`prop:indexability`) and Theorem 2 (`thm:indexableBeta`) of Liu (2025):
1. Bellman optimality of single-arm policies, attainment of the maximum optimal passive time
   $D_{\beta, m}(\omega)$ via Tychonoff compactness on the countable reachable belief set, the
   difference-quotient sandwich inequality (`eq:compare8`), monotonicity, and right-continuity
   of $m \mapsto D_{\beta, m}(\omega)$.
2. Theorem 1 (`prop:indexability`): exact right differentiability of $V_{\beta, m}(\omega)$
   with right derivative $D_{\beta, m}(\omega)$ (`eq:rightDiff`), right derivatives of
   $V_{\beta, m}(\omega; u = 1)$ and $V_{\beta, m}(\omega; u = 0)$, and the necessary and
   sufficient characterization of classical indexability on the decision boundary $C(m)$
   (`eq:diffIdx` and `eq:diffIdx1`).
3. Theorem 2 (`thm:indexableBeta`): every single-armed and multi-armed partially observable
   restless bandit with discount factor $\beta \le 1/2$ is indexable.

## Main declarations
- `policyReward_le_valueFn`, `greedyPolicy`, `policyReward_greedyPolicy`: Bellman optimality of
  single-arm policies and attainment by the stationary Bellman-greedy policy.
- `optimalPolicies`, `optimalPolicies_nonempty`, `passiveTime`: set of optimal single-arm
  policies $\Pi^*_{sa}(m)$ and maximum discounted passive time $D_{\beta, m}(\omega)$.
- `reachState`, `ReachSet`, `ReachPolicy`, `exists_optimalPolicy_eq_passiveTime`: countable
  reachable-state Tychonoff compactness and attainment of `passiveTime`.
- `passiveTime_nonneg`, `passiveTime_le`, `passiveTime_sandwich_valueFn`, `passiveTime_mono`,
  `passiveTime_continuousWithinAt_Ici`: bounds, sandwich inequality (`eq:compare8`), monotonicity,
  and right-continuity of `passiveTime`.
- `hasDerivWithinAt_valueFn_Ici`, `hasDerivWithinAt_activeValue_Ici`,
  `hasDerivWithinAt_passiveValue_Ici`, `isIndexable_iff_rightDeriv`: Theorem 1
  (`prop:indexability`).
- `isIndexable_of_beta_le_half`, `isMultiArmIndexable_of_beta_le_half`: Theorem 2
  (`thm:indexableBeta`).

## Source correspondence
- `Liu22ArXiv_v2.tex` (`arXiv:2107.11939v4`), Section 2.4
  (Theorems `prop:indexability` and `thm:indexableBeta`, eqs. `def:passiveTime`–`eq:diffIdx1`)
  and e-companion proofs (`proof:thmIdx`, `proof:thmIdxBeta`, eqs. `eq:compare6`–`eq:compare14`).

## Formalization Notes
None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2107_11939

open Convexity
open scoped Matrix NNReal Topology

section PolicyOptimality

variable {K : ℕ}

lemma abs_policyActiveReward_le (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (B : Fin K → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β)
    (hβ₁ : β < 1) (π : Policy K) (ω : StdSimplex ℝ (Fin K)) :
    |policyActiveReward P hP B β π ω| ≤ (1 - β)⁻¹ * ‖B‖ := by
  have hsum := summable_stepActiveReward P hP B hβ₀ hβ₁ π ω
  have hgeom := (summable_geometric_of_lt_one hβ₀ hβ₁).mul_right ‖B‖
  calc
    |policyActiveReward P hP B β π ω|
      = ‖∑' t : ℕ, β ^ t * stepActiveReward P hP B π t ω‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' t : ℕ, ‖β ^ t * stepActiveReward P hP B π t ω‖ := norm_tsum_le_tsum_norm hsum.norm
    _ ≤ ∑' t : ℕ, β ^ t * ‖B‖ :=
        hsum.norm.tsum_le_tsum (fun t ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hβ₀ t)]
          exact mul_le_mul_of_nonneg_left (abs_stepActiveReward_le P hP B π t ω)
            (pow_nonneg hβ₀ t)) hgeom
    _ = (1 - β)⁻¹ * ‖B‖ := by rw [tsum_mul_right, tsum_geometric_of_lt_one hβ₀ hβ₁]

lemma abs_policyReward_le (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (B : Fin K → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β)
    (hβ₁ : β < 1) (m : ℝ) (π : Policy K) (ω : StdSimplex ℝ (Fin K)) :
    |policyReward P hP B β m π ω| ≤ (1 - β)⁻¹ * (‖B‖ + |m|) := by
  calc
    |policyReward P hP B β m π ω|
      ≤ |policyActiveReward P hP B β π ω| + |m| * policyPassiveTime P hP β π ω := by
        exact (abs_add_le (policyActiveReward P hP B β π ω)
          (m * policyPassiveTime P hP β π ω)).trans_eq
          (by rw [abs_mul, abs_of_nonneg (policyPassiveTime_nonneg P hP hβ₀ π ω)])
    _ ≤ (1 - β)⁻¹ * ‖B‖ + |m| * (1 - β)⁻¹ :=
        add_le_add (abs_policyActiveReward_le P hP B hβ₀ hβ₁ π ω)
          (mul_le_mul_of_nonneg_left (policyPassiveTime_le P hP hβ₀ hβ₁ π ω) (abs_nonneg m))
    _ = (1 - β)⁻¹ * (‖B‖ + |m|) := by ring

private lemma abs_valueFn_le_dist_zero (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (B : Fin K → ℝ) {β : ℝ} (hβ₀ : 0 < β)
    (hβ₁ : β < 1) (m : ℝ) (ω : StdSimplex ℝ (Fin K)) :
    |valueFn P hP B hβ₀ hβ₁ m ω| ≤
      dist (valueFnBCF P hP B hβ₀ hβ₁ m) (0 : BoundedContinuousFunction (StdSimplex ℝ (Fin K)) ℝ) :=
  by simpa [valueFn, Real.dist_eq] using
    BoundedContinuousFunction.dist_coe_le_dist (f := valueFnBCF P hP B hβ₀ hβ₁ m) (g := 0) ω

/-- Every single-arm belief-state policy achieves discounted reward at most $V_{\beta, m}(\omega)$.
-/
theorem policyReward_le_valueFn (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (B : Fin K → ℝ) {β : ℝ} (hβ₀ : 0 < β)
    (hβ₁ : β < 1) (m : ℝ) (π : Policy K) (ω : StdSimplex ℝ (Fin K)) :
    policyReward P hP B β m π ω ≤ valueFn P hP B hβ₀ hβ₁ m ω := by
  let C : ℝ := (1 - β)⁻¹ * (‖B‖ + |m|) +
    dist (valueFnBCF P hP B hβ₀ hβ₁ m) (0 : BoundedContinuousFunction (StdSimplex ℝ (Fin K)) ℝ)
  have hstep : ∀ n : ℕ, ∀ (π' : Policy K) (x : StdSimplex ℝ (Fin K)),
      policyReward P hP B β m π' x - valueFn P hP B hβ₀ hβ₁ m x ≤ β ^ n * C := by
    intro n
    induction n with
    | zero =>
        intro π' x
        rw [pow_zero, one_mul]
        exact ((le_abs_self _).trans (abs_sub _ _)).trans <|
          add_le_add (abs_policyReward_le P hP B hβ₀.le hβ₁ m π' x)
            (abs_valueFn_le_dist_zero P hP B hβ₀ hβ₁ m x)
    | succ n ih =>
        intro π' x
        rw [policyReward_eq P hP B hβ₀.le hβ₁ m π' x, valueFn_eq_max P hP B hβ₀ hβ₁ m x,
          pow_succ', mul_assoc]
        cases π' 0 x
        · simp only [Bool.false_eq_true, ↓reduceIte]
          refine (sub_le_sub_left (le_max_right _ _) _).trans ?_
          rw [passiveValue_def]
          linarith [mul_le_mul_of_nonneg_left (ih (fun s ↦ π' (s + 1)) (beliefUpdate P hP x))
            hβ₀.le]
        · simp only [↓reduceIte]
          refine (sub_le_sub_left (le_max_left _ _) _).trans ?_
          rw [activeValue_def, add_sub_add_left_eq_sub, ← mul_sub, ← Finset.sum_sub_distrib]
          refine mul_le_mul_of_nonneg_left ?_ hβ₀.le
          have hsum : ∑ i : Fin K, x.weights i *
              (policyReward P hP B β m (fun s ↦ π' (s + 1)) (rowBelief P hP i) -
                valueFn P hP B hβ₀ hβ₁ m (rowBelief P hP i)) ≤ β ^ n * C :=
            (Finset.sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_left (ih _ _) (x.weights_nonneg i)).trans
              (by rw [← Finset.sum_mul, x.total_of_fintype, one_mul])
          simpa [mul_sub] using hsum
  have htend : Filter.Tendsto (fun n : ℕ ↦ β ^ n * C) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hβ₀.le hβ₁).mul_const C
  linarith [le_of_tendsto_of_tendsto' tendsto_const_nhds htend fun n ↦ hstep n π ω]

/-- Stationary Bellman-greedy single-arm policy: activate iff
$V_{\beta, m}(\omega; u = 0) < V_{\beta, m}(\omega; u = 1)$. -/
noncomputable def greedyPolicy (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (B : Fin K → ℝ) {β : ℝ} (hβ₀ : 0 < β)
    (hβ₁ : β < 1) (m : ℝ) : Policy K := by
  classical
  exact fun _ ω ↦ decide (passiveValue P hP B hβ₀ hβ₁ m ω < activeValue P hP B hβ₀ hβ₁ m ω)

/-- The stationary Bellman-greedy policy achieves the infinite-horizon value function
$V_{\beta, m}(\omega)$ from every initial belief state $\omega$. -/
theorem policyReward_greedyPolicy (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (B : Fin K → ℝ) {β : ℝ} (hβ₀ : 0 < β)
    (hβ₁ : β < 1) (m : ℝ) (ω : StdSimplex ℝ (Fin K)) :
    policyReward P hP B β m (greedyPolicy P hP B hβ₀ hβ₁ m) ω =
      valueFn P hP B hβ₀ hβ₁ m ω := by
  let g := greedyPolicy P hP B hβ₀ hβ₁ m
  have hg_shift : (fun s ↦ g (s + 1)) = g := rfl
  let C : ℝ := (1 - β)⁻¹ * (‖B‖ + |m|) +
    dist (valueFnBCF P hP B hβ₀ hβ₁ m) (0 : BoundedContinuousFunction (StdSimplex ℝ (Fin K)) ℝ)
  have hstep : ∀ n : ℕ, ∀ x : StdSimplex ℝ (Fin K),
      |policyReward P hP B β m g x - valueFn P hP B hβ₀ hβ₁ m x| ≤ β ^ n * C := by
    intro n
    induction n with
    | zero =>
        intro x
        rw [pow_zero, one_mul]
        exact (abs_sub _ _).trans <| add_le_add (abs_policyReward_le P hP B hβ₀.le hβ₁ m g x)
          (abs_valueFn_le_dist_zero P hP B hβ₀ hβ₁ m x)
    | succ n ih =>
        intro x
        rw [policyReward_eq P hP B hβ₀.le hβ₁ m g x, hg_shift, valueFn_eq_max P hP B hβ₀ hβ₁ m x,
          pow_succ', mul_assoc]
        by_cases hlt : passiveValue P hP B hβ₀ hβ₁ m x < activeValue P hP B hβ₀ hβ₁ m x
        · have hg0 : g 0 x = true := by dsimp only [g, greedyPolicy]; exact decide_eq_true hlt
          rw [hg0, ite_eq_left rfl, max_eq_left hlt.le, activeValue_def, add_sub_add_left_eq_sub,
            ← mul_sub, abs_mul, abs_of_nonneg hβ₀.le, ← Finset.sum_sub_distrib]
          refine mul_le_mul_of_nonneg_left ?_ hβ₀.le
          have hsum : |∑ i : Fin K, x.weights i *
              (policyReward P hP B β m g (rowBelief P hP i) -
                valueFn P hP B hβ₀ hβ₁ m (rowBelief P hP i))| ≤ β ^ n * C := by
            calc
              |∑ i : Fin K, x.weights i * (policyReward P hP B β m g (rowBelief P hP i) -
                  valueFn P hP B hβ₀ hβ₁ m (rowBelief P hP i))|
                ≤ ∑ i : Fin K, x.weights i * (β ^ n * C) :=
                  (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun i _ ↦ by
                    rw [abs_mul, abs_of_nonneg (x.weights_nonneg i)]
                    exact mul_le_mul_of_nonneg_left (ih _) (x.weights_nonneg i)
              _ = β ^ n * C := by rw [← Finset.sum_mul, x.total_of_fintype, one_mul]
          simpa only [mul_sub] using hsum
        · have hg0 : g 0 x = false := by dsimp only [g, greedyPolicy]; exact decide_eq_false hlt
          rw [hg0, ite_eq_right Bool.false_ne_true, max_eq_right (not_lt.mp hlt), passiveValue_def,
            add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg hβ₀.le]
          exact mul_le_mul_of_nonneg_left (ih _) hβ₀.le
  have htend : Filter.Tendsto (fun n : ℕ ↦ β ^ n * C) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hβ₀.le hβ₁).mul_const C
  exact sub_eq_zero.mp <| abs_nonpos_iff.mp <|
    le_of_tendsto_of_tendsto' tendsto_const_nhds htend fun n ↦ hstep n ω

/-- The set $\Pi^*_{sa}(m)$ of all optimal single-arm policies achieving $V_{\beta, m}(\omega)$
from initial belief state $\omega$. -/
def optimalPolicies (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (B : Fin K → ℝ) {β : ℝ} (hβ₀ : 0 < β)
    (hβ₁ : β < 1) (m : ℝ) (ω : StdSimplex ℝ (Fin K)) : Set (Policy K) :=
  {π | policyReward P hP B β m π ω = valueFn P hP B hβ₀ hβ₁ m ω}

@[simp]
lemma mem_optimalPolicies_iff {P : Matrix (Fin K) (Fin K) ℝ}
    {hP : P ∈ Matrix.rowStochastic ℝ (Fin K)} {B : Fin K → ℝ} {β : ℝ} {hβ₀ : 0 < β}
    {hβ₁ : β < 1} {m : ℝ} {ω : StdSimplex ℝ (Fin K)} {π : Policy K} :
    π ∈ optimalPolicies P hP B hβ₀ hβ₁ m ω ↔
      policyReward P hP B β m π ω = valueFn P hP B hβ₀ hβ₁ m ω := Iff.rfl

lemma optimalPolicies_nonempty (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (B : Fin K → ℝ) {β : ℝ} (hβ₀ : 0 < β)
    (hβ₁ : β < 1) (m : ℝ) (ω : StdSimplex ℝ (Fin K)) :
    (optimalPolicies P hP B hβ₀ hβ₁ m ω).Nonempty :=
  ⟨greedyPolicy P hP B hβ₀ hβ₁ m, policyReward_greedyPolicy P hP B hβ₀ hβ₁ m ω⟩

/-- Maximum expected discounted passive time $D_{\beta, m}(\omega)$ over all optimal single-arm
policies $\pi^* \in \Pi^*_{sa}(m)$ starting at belief state $\omega$ (eq. `def:passiveTime`). -/
noncomputable def passiveTime (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (B : Fin K → ℝ) {β : ℝ} (hβ₀ : 0 < β)
    (hβ₁ : β < 1) (m : ℝ) (ω : StdSimplex ℝ (Fin K)) : ℝ :=
  sSup ((fun π ↦ policyPassiveTime P hP β π ω) '' optimalPolicies P hP B hβ₀ hβ₁ m ω)

lemma policyPassiveTime_le_passiveTime (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (B : Fin K → ℝ) {β : ℝ} (hβ₀ : 0 < β)
    (hβ₁ : β < 1) (m : ℝ) {ω : StdSimplex ℝ (Fin K)} {π : Policy K}
    (hπ : π ∈ optimalPolicies P hP B hβ₀ hβ₁ m ω) :
    policyPassiveTime P hP β π ω ≤ passiveTime P hP B hβ₀ hβ₁ m ω := by
  refine le_csSup ⟨(1 - β)⁻¹, ?_⟩ ⟨π, hπ, rfl⟩
  rintro _ ⟨π', _, rfl⟩
  exact policyPassiveTime_le P hP hβ₀.le hβ₁ π' ω

end PolicyOptimality

section ReachableCompactness

variable {K : ℕ}

/-- Enumeration of every belief state reachable in finitely many active or passive steps from
an initial belief state $\omega_0$: either $\mathcal{T}^k(\omega_0)$ or $\mathcal{T}^k(p_i)$. -/
noncomputable def reachState (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (ω₀ : StdSimplex ℝ (Fin K)) :
    ℕ × Option (Fin K) → StdSimplex ℝ (Fin K)
  | (k, none) => beliefUpdatePow P hP k ω₀
  | (k, some i) => beliefUpdatePow P hP k (rowBelief P hP i)

/-- Countable set of belief states reachable from $\omega_0$ under any sequence of active and
passive actions. -/
noncomputable def ReachSet (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (ω₀ : StdSimplex ℝ (Fin K)) :
    Set (StdSimplex ℝ (Fin K)) :=
  Set.range (reachState P hP ω₀)

lemma mem_reachSet_self (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (ω₀ : StdSimplex ℝ (Fin K)) :
    ω₀ ∈ ReachSet P hP ω₀ :=
  ⟨(0, none), beliefUpdatePow_zero P hP ω₀⟩

lemma rowBelief_mem_reachSet (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (ω₀ : StdSimplex ℝ (Fin K)) (i : Fin K) :
    rowBelief P hP i ∈ ReachSet P hP ω₀ :=
  ⟨(0, some i), beliefUpdatePow_zero P hP (rowBelief P hP i)⟩

lemma beliefUpdate_mem_reachSet (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (ω₀ : StdSimplex ℝ (Fin K))
    {ω : StdSimplex ℝ (Fin K)} (hω : ω ∈ ReachSet P hP ω₀) :
    beliefUpdate P hP ω ∈ ReachSet P hP ω₀ := by
  rcases hω with ⟨⟨k, opt⟩, rfl⟩
  cases opt with
  | none => exact ⟨(k + 1, none), beliefUpdatePow_succ P hP k ω₀⟩
  | some i => exact ⟨(k + 1, some i), beliefUpdatePow_succ P hP k (rowBelief P hP i)⟩

/-- Policy space restricted to the countable reachable belief set `ReachSet P hP ω₀`, equipped
with the product topology of discrete `Bool` factors. -/
abbrev ReachPolicy (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (ω₀ : StdSimplex ℝ (Fin K)) :=
  ℕ → ReachSet P hP ω₀ → Bool

/-- Restrict a single-arm policy to the reachable belief set `ReachSet P hP ω₀`. -/
def restrictPolicy (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (ω₀ : StdSimplex ℝ (Fin K))
    (π : Policy K) : ReachPolicy P hP ω₀ :=
  fun t x ↦ π t x.1

/-- Extend a reachable-set policy to a full single-arm policy by defaulting to passive (`false`)
outside `ReachSet P hP ω₀`. -/
noncomputable def extendPolicy (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (ω₀ : StdSimplex ℝ (Fin K))
    (ρ : ReachPolicy P hP ω₀) : Policy K := by
  classical
  exact fun t ω ↦ if h : ω ∈ ReachSet P hP ω₀ then ρ t ⟨ω, h⟩ else false

lemma extendPolicy_apply_mem (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (ω₀ : StdSimplex ℝ (Fin K))
    (ρ : ReachPolicy P hP ω₀) (t : ℕ) (x : ReachSet P hP ω₀) :
    extendPolicy P hP ω₀ ρ t x.1 = ρ t x := by
  classical
  change (if h : x.1 ∈ ReachSet P hP ω₀ then ρ t ⟨x.1, h⟩ else false) = ρ t x
  rw [dite_eq_left x.2]

private lemma reachStep_eq_of_eqOn (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (ω₀ : StdSimplex ℝ (Fin K))
    (f : Policy K → ℕ → StdSimplex ℝ (Fin K) → ℝ) (a₀ b₀ : StdSimplex ℝ (Fin K) → ℝ)
    (h0 : ∀ π ω, f π 0 ω = if π 0 ω then a₀ ω else b₀ ω)
    (hsucc : ∀ π t ω, f π (t + 1) ω = if π 0 ω then
      ∑ i : Fin K, ω.weights i * f (fun s ↦ π (s + 1)) t (rowBelief P hP i)
      else f (fun s ↦ π (s + 1)) t (beliefUpdate P hP ω))
    {π₁ π₂ : Policy K} {t : ℕ}
    (hπ : ∀ s ≤ t, ∀ x ∈ ReachSet P hP ω₀, π₁ s x = π₂ s x)
    {ω : StdSimplex ℝ (Fin K)} (hω : ω ∈ ReachSet P hP ω₀) :
    f π₁ t ω = f π₂ t ω := by
  induction t generalizing π₁ π₂ ω with
  | zero => rw [h0, h0, hπ 0 le_rfl ω hω]
  | succ t ih =>
      rw [hsucc, hsucc, hπ 0 (Nat.zero_le _) ω hω]
      have hshift : ∀ s ≤ t, ∀ x ∈ ReachSet P hP ω₀, π₁ (s + 1) x = π₂ (s + 1) x :=
        fun s hs x hx ↦ hπ (s + 1) (Nat.succ_le_succ hs) x hx
      split_ifs
      · exact Finset.sum_congr rfl fun i _ ↦
          congrArg (ω.weights i * ·) (ih hshift (rowBelief_mem_reachSet P hP ω₀ i))
      · exact ih hshift (beliefUpdate_mem_reachSet P hP ω₀ hω)

lemma policyPassiveTime_extend_restrict (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (β : ℝ) (ω₀ : StdSimplex ℝ (Fin K))
    (π : Policy K) :
    policyPassiveTime P hP β (extendPolicy P hP ω₀ (restrictPolicy P hP ω₀ π)) ω₀ =
      policyPassiveTime P hP β π ω₀ := by
  unfold policyPassiveTime
  congr 1; funext t; congr 1
  exact reachStep_eq_of_eqOn P hP ω₀ (stepPassiveProb P hP) (fun _ ↦ 0) (fun _ ↦ 1)
    (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
    (fun s _ x hx ↦ extendPolicy_apply_mem P hP ω₀ (restrictPolicy P hP ω₀ π) s ⟨x, hx⟩)
    (mem_reachSet_self P hP ω₀)

lemma policyActiveReward_extend_restrict (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (B : Fin K → ℝ) (β : ℝ)
    (ω₀ : StdSimplex ℝ (Fin K)) (π : Policy K) :
    policyActiveReward P hP B β (extendPolicy P hP ω₀ (restrictPolicy P hP ω₀ π)) ω₀ =
      policyActiveReward P hP B β π ω₀ := by
  unfold policyActiveReward
  congr 1; funext t; congr 1
  exact reachStep_eq_of_eqOn P hP ω₀ (stepActiveReward P hP B) (immediateReward B) (fun _ ↦ 0)
    (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
    (fun s _ x hx ↦ extendPolicy_apply_mem P hP ω₀ (restrictPolicy P hP ω₀ π) s ⟨x, hx⟩)
    (mem_reachSet_self P hP ω₀)

lemma policyReward_extend_restrict (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (B : Fin K → ℝ) (β m : ℝ)
    (ω₀ : StdSimplex ℝ (Fin K)) (π : Policy K) :
    policyReward P hP B β m (extendPolicy P hP ω₀ (restrictPolicy P hP ω₀ π)) ω₀ =
      policyReward P hP B β m π ω₀ := by
  unfold policyReward
  rw [policyActiveReward_extend_restrict, policyPassiveTime_extend_restrict]

private lemma continuous_if_bool {X : Type*} [TopologicalSpace X] {f : X → Bool}
    {g h : X → ℝ} (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    Continuous fun x ↦ if f x then g x else h x := by
  rw [continuous_iff_continuousAt]
  intro x₀
  have hmem : f ⁻¹' {f x₀} ∈ nhds x₀ := ((isOpen_discrete _).preimage hf).mem_nhds rfl
  cases hfx : f x₀
  · refine hh.continuousAt.congr ?_
    filter_upwards [hmem] with x hx
    have hxf : f x = false := by simpa [hfx] using hx
    simp [hxf]
  · refine hg.continuousAt.congr ?_
    filter_upwards [hmem] with x hx
    have hxt : f x = true := by simpa [hfx] using hx
    simp [hxt]

private lemma continuous_reachStep (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (ω₀ : StdSimplex ℝ (Fin K))
    (f : Policy K → ℕ → StdSimplex ℝ (Fin K) → ℝ) (a₀ b₀ : StdSimplex ℝ (Fin K) → ℝ)
    (h0 : ∀ π ω, f π 0 ω = if π 0 ω then a₀ ω else b₀ ω)
    (hsucc : ∀ π t ω, f π (t + 1) ω = if π 0 ω then
      ∑ i : Fin K, ω.weights i * f (fun s ↦ π (s + 1)) t (rowBelief P hP i)
      else f (fun s ↦ π (s + 1)) t (beliefUpdate P hP ω))
    (t : ℕ) (x : ReachSet P hP ω₀) :
    Continuous fun ρ : ReachPolicy P hP ω₀ ↦ f (extendPolicy P hP ω₀ ρ) t x.1 := by
  induction t generalizing x with
  | zero =>
      have heq : (fun ρ : ReachPolicy P hP ω₀ ↦ f (extendPolicy P hP ω₀ ρ) 0 x.1) =
        fun ρ ↦ if ρ 0 x then a₀ x.1 else b₀ x.1 := funext fun ρ ↦ by
        rw [h0, extendPolicy_apply_mem]
      rw [heq]
      exact continuous_if_bool ((continuous_apply x).comp (continuous_apply 0))
        continuous_const continuous_const
  | succ t ih =>
      have hshift : Continuous fun ρ : ReachPolicy P hP ω₀ ↦ (fun s ↦ ρ (s + 1)) :=
        continuous_pi fun s ↦ continuous_apply (s + 1)
      have heq : (fun ρ : ReachPolicy P hP ω₀ ↦ f (extendPolicy P hP ω₀ ρ) (t + 1) x.1) =
        fun ρ ↦ if ρ 0 x then
            ∑ i : Fin K, x.1.weights i *
              f (extendPolicy P hP ω₀ (fun s ↦ ρ (s + 1))) t (rowBelief P hP i)
          else
            f (extendPolicy P hP ω₀ (fun s ↦ ρ (s + 1))) t (beliefUpdate P hP x.1) :=
        funext fun ρ ↦ by rw [hsucc, extendPolicy_apply_mem]; rfl
      rw [heq]
      have hrow : ∀ i : Fin K, Continuous fun ρ : ReachPolicy P hP ω₀ ↦
          f (extendPolicy P hP ω₀ (fun s ↦ ρ (s + 1))) t (rowBelief P hP i) :=
        fun i ↦ (ih ⟨rowBelief P hP i, rowBelief_mem_reachSet P hP ω₀ i⟩).comp hshift
      refine continuous_if_bool ((continuous_apply x).comp (continuous_apply 0))
        (continuous_finsetSum _ fun i _ ↦ continuous_const.mul (hrow i)) ?_
      exact (ih ⟨beliefUpdate P hP x.1, beliefUpdate_mem_reachSet P hP ω₀ x.2⟩).comp hshift

lemma continuous_reachPassiveTime (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (ω₀ : StdSimplex ℝ (Fin K)) :
    Continuous fun ρ : ReachPolicy P hP ω₀ ↦
      policyPassiveTime P hP β (extendPolicy P hP ω₀ ρ) ω₀ := by
  refine continuous_tsum
    (f := fun t (ρ : ReachPolicy P hP ω₀) ↦
      β ^ t * stepPassiveProb P hP (extendPolicy P hP ω₀ ρ) t ω₀)
    (u := fun t : ℕ ↦ β ^ t)
    (fun t ↦ continuous_const.mul
      (continuous_reachStep P hP ω₀ (stepPassiveProb P hP) (fun _ ↦ 0) (fun _ ↦ 1)
        (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl) t ⟨ω₀, mem_reachSet_self P hP ω₀⟩))
    (summable_geometric_of_lt_one hβ₀ hβ₁)
    (fun t ρ ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hβ₀ t),
    abs_of_nonneg (stepPassiveProb_nonneg P hP _ t ω₀)]
  simpa using mul_le_mul_of_nonneg_left (stepPassiveProb_le_one P hP _ t ω₀) (pow_nonneg hβ₀ t)

lemma continuous_reachActiveReward (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (B : Fin K → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β)
    (hβ₁ : β < 1) (ω₀ : StdSimplex ℝ (Fin K)) :
    Continuous fun ρ : ReachPolicy P hP ω₀ ↦
      policyActiveReward P hP B β (extendPolicy P hP ω₀ ρ) ω₀ := by
  refine continuous_tsum
    (f := fun t (ρ : ReachPolicy P hP ω₀) ↦
      β ^ t * stepActiveReward P hP B (extendPolicy P hP ω₀ ρ) t ω₀)
    (u := fun t : ℕ ↦ β ^ t * ‖B‖)
    (fun t ↦ continuous_const.mul
      (continuous_reachStep P hP ω₀ (stepActiveReward P hP B) (immediateReward B) (fun _ ↦ 0)
        (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl) t ⟨ω₀, mem_reachSet_self P hP ω₀⟩))
    ((summable_geometric_of_lt_one hβ₀ hβ₁).mul_right ‖B‖)
    (fun t ρ ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hβ₀ t)]
  exact mul_le_mul_of_nonneg_left (abs_stepActiveReward_le P hP B _ t ω₀) (pow_nonneg hβ₀ t)

lemma continuous_reachReward (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (B : Fin K → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β)
    (hβ₁ : β < 1) (m : ℝ) (ω₀ : StdSimplex ℝ (Fin K)) :
    Continuous fun ρ : ReachPolicy P hP ω₀ ↦
      policyReward P hP B β m (extendPolicy P hP ω₀ ρ) ω₀ :=
  (continuous_reachActiveReward P hP B hβ₀ hβ₁ ω₀).add
    (continuous_const.mul (continuous_reachPassiveTime P hP hβ₀ hβ₁ ω₀))

/-- Attainment of the maximum passive time $D_{\beta, m}(\omega)$ (eq. `def:passiveTime`):
there exists an optimal policy $\pi^* \in \Pi^*_{sa}(m)$ whose expected discounted passive time
equals `passiveTime P hP B hβ₀ hβ₁ m ω`. -/
theorem exists_optimalPolicy_eq_passiveTime (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (B : Fin K → ℝ) {β : ℝ} (hβ₀ : 0 < β)
    (hβ₁ : β < 1) (m : ℝ) (ω : StdSimplex ℝ (Fin K)) :
    ∃ π ∈ optimalPolicies P hP B hβ₀ hβ₁ m ω,
      policyPassiveTime P hP β π ω = passiveTime P hP B hβ₀ hβ₁ m ω := by
  let S : Set (ReachPolicy P hP ω) :=
    {ρ | policyReward P hP B β m (extendPolicy P hP ω ρ) ω = valueFn P hP B hβ₀ hβ₁ m ω}
  have hS_compact : IsCompact S :=
    (isClosed_eq (continuous_reachReward P hP B hβ₀.le hβ₁ m ω) continuous_const).isCompact
  have hS_nonempty : S.Nonempty := by
    refine ⟨restrictPolicy P hP ω (greedyPolicy P hP B hβ₀ hβ₁ m), ?_⟩
    rw [Set.mem_ofPred_eq, policyReward_extend_restrict]
    exact policyReward_greedyPolicy P hP B hβ₀ hβ₁ m ω
  obtain ⟨ρ₀, hρ₀_mem, hρ₀_max⟩ :=
    hS_compact.exists_isMaxOn hS_nonempty
      (continuous_reachPassiveTime P hP hβ₀.le hβ₁ ω).continuousOn
  refine ⟨extendPolicy P hP ω ρ₀, hρ₀_mem,
    le_antisymm (policyPassiveTime_le_passiveTime P hP B hβ₀ hβ₁ m hρ₀_mem) ?_⟩
  refine csSup_le ((optimalPolicies_nonempty P hP B hβ₀ hβ₁ m ω).image _) ?_
  rintro _ ⟨π, hπ, rfl⟩
  have hle : policyPassiveTime P hP β (extendPolicy P hP ω (restrictPolicy P hP ω π)) ω ≤
      policyPassiveTime P hP β (extendPolicy P hP ω ρ₀) ω :=
    hρ₀_max (by rw [Set.mem_ofPred_eq, policyReward_extend_restrict]; exact hπ)
  rwa [policyPassiveTime_extend_restrict] at hle

lemma passiveTime_nonneg (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (B : Fin K → ℝ) {β : ℝ} (hβ₀ : 0 < β)
    (hβ₁ : β < 1) (m : ℝ) (ω : StdSimplex ℝ (Fin K)) :
    0 ≤ passiveTime P hP B hβ₀ hβ₁ m ω := by
  obtain ⟨π, _, hπ⟩ := exists_optimalPolicy_eq_passiveTime P hP B hβ₀ hβ₁ m ω
  exact hπ ▸ policyPassiveTime_nonneg P hP hβ₀.le π ω

lemma passiveTime_le (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (B : Fin K → ℝ) {β : ℝ} (hβ₀ : 0 < β)
    (hβ₁ : β < 1) (m : ℝ) (ω : StdSimplex ℝ (Fin K)) :
    passiveTime P hP B hβ₀ hβ₁ m ω ≤ (1 - β)⁻¹ := by
  obtain ⟨π, _, hπ⟩ := exists_optimalPolicy_eq_passiveTime P hP B hβ₀ hβ₁ m ω
  exact hπ ▸ policyPassiveTime_le P hP hβ₀.le hβ₁ π ω

/-- Subgradient lower bound for $m \mapsto V_{\beta, m}(\omega)$ (eqs. `eq:compare6` and
`eq:compare7`): $V_{\beta, m_2}(\omega) \ge V_{\beta, m_1}(\omega) + D_{\beta, m_1}(\omega)
(m_2 - m_1)$ for all $m_1, m_2 \in \mathbb{R}$. -/
lemma valueFn_sub_ge_passiveTime_mul (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (B : Fin K → ℝ) {β : ℝ} (hβ₀ : 0 < β)
    (hβ₁ : β < 1) (m₁ m₂ : ℝ) (ω : StdSimplex ℝ (Fin K)) :
    passiveTime P hP B hβ₀ hβ₁ m₁ ω * (m₂ - m₁) ≤
      valueFn P hP B hβ₀ hβ₁ m₂ ω - valueFn P hP B hβ₀ hβ₁ m₁ ω := by
  obtain ⟨π, hπ_opt, hπ_D⟩ := exists_optimalPolicy_eq_passiveTime P hP B hβ₀ hβ₁ m₁ ω
  have hle := policyReward_le_valueFn P hP B hβ₀ hβ₁ m₂ π ω
  have hrew : policyReward P hP B β m₂ π ω =
      policyReward P hP B β m₁ π ω + policyPassiveTime P hP β π ω * (m₂ - m₁) := by
    unfold policyReward; ring
  rw [hrew, mem_optimalPolicies_iff.mp hπ_opt, hπ_D] at hle
  linarith

/-- Sandwich inequality for the value-function difference quotient (eq. `eq:compare8`):
$D_{\beta, m_1}(\omega) \le \frac{V_{\beta, m_2}(\omega) - V_{\beta, m_1}(\omega)}{m_2 - m_1}
\le D_{\beta, m_2}(\omega)$ for all $m_1 < m_2$. -/
theorem passiveTime_sandwich_valueFn (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (B : Fin K → ℝ) {β : ℝ} (hβ₀ : 0 < β)
    (hβ₁ : β < 1) {m₁ m₂ : ℝ} (hm : m₁ < m₂) (ω : StdSimplex ℝ (Fin K)) :
    passiveTime P hP B hβ₀ hβ₁ m₁ ω ≤
      (valueFn P hP B hβ₀ hβ₁ m₂ ω - valueFn P hP B hβ₀ hβ₁ m₁ ω) / (m₂ - m₁) ∧
    (valueFn P hP B hβ₀ hβ₁ m₂ ω - valueFn P hP B hβ₀ hβ₁ m₁ ω) / (m₂ - m₁) ≤
      passiveTime P hP B hβ₀ hβ₁ m₂ ω := by
  have hpos : 0 < m₂ - m₁ := sub_pos.mpr hm
  have h1 := valueFn_sub_ge_passiveTime_mul P hP B hβ₀ hβ₁ m₁ m₂ ω
  have h2 := valueFn_sub_ge_passiveTime_mul P hP B hβ₀ hβ₁ m₂ m₁ ω
  exact ⟨(le_div_iff₀ hpos).mpr h1, (div_le_iff₀ hpos).mpr (by linarith)⟩

/-- Monotonicity of the maximum optimal passive time $m \mapsto D_{\beta, m}(\omega)$. -/
theorem passiveTime_mono (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (B : Fin K → ℝ) {β : ℝ} (hβ₀ : 0 < β)
    (hβ₁ : β < 1) (ω : StdSimplex ℝ (Fin K)) :
    Monotone (fun m : ℝ ↦ passiveTime P hP B hβ₀ hβ₁ m ω) := by
  intro m₁ m₂ hm
  rcases hm.eq_or_lt with rfl | hlt
  · exact le_rfl
  · obtain ⟨h1, h2⟩ := passiveTime_sandwich_valueFn P hP B hβ₀ hβ₁ hlt ω
    exact h1.trans h2

/-- Right-continuity of the maximum optimal passive time $m \mapsto D_{\beta, m}(\omega)$, proved
via sequential compactness of the countable-domain reachable policy space `ReachPolicy P hP ω`. -/
theorem passiveTime_continuousWithinAt_Ici (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (B : Fin K → ℝ) {β : ℝ} (hβ₀ : 0 < β)
    (hβ₁ : β < 1) (m₀ : ℝ) (ω : StdSimplex ℝ (Fin K)) :
    ContinuousWithinAt (fun m : ℝ ↦ passiveTime P hP B hβ₀ hβ₁ m ω) (Set.Ici m₀) m₀ := by
  by_contra hnot
  rw [Metric.continuousWithinAt_iff] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hseq⟩ := hnot
  choose m hm_ge hm_dist hm_gap using fun n : ℕ ↦ hseq (1 / ((n : ℝ) + 1)) (by positivity)
  have hm_tendsto : Filter.Tendsto m Filter.atTop (nhds m₀) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
    refine ⟨N, fun n hn ↦ lt_trans (hm_dist n) (lt_of_le_of_lt ?_ hN)⟩
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)
  have hopt_reach : ∀ n : ℕ, ∃ ρ : ReachPolicy P hP ω,
      policyReward P hP B β (m n) (extendPolicy P hP ω ρ) ω =
        valueFn P hP B hβ₀ hβ₁ (m n) ω ∧
      policyPassiveTime P hP β (extendPolicy P hP ω ρ) ω =
        passiveTime P hP B hβ₀ hβ₁ (m n) ω := fun n ↦ by
    obtain ⟨π, hπ_opt, hπ_D⟩ := exists_optimalPolicy_eq_passiveTime P hP B hβ₀ hβ₁ (m n) ω
    exact ⟨restrictPolicy P hP ω π,
      (policyReward_extend_restrict ..).trans hπ_opt,
      (policyPassiveTime_extend_restrict ..).trans hπ_D⟩
  choose ρ hρ_opt hρ_D using hopt_reach
  have : Countable (ReachSet P hP ω) := (Set.countable_range (reachState P hP ω)).to_subtype
  obtain ⟨ρ₀, φ, hφ_mono, hφ_tendsto⟩ := CompactSpace.tendsto_subseq ρ
  have hmφ_tendsto : Filter.Tendsto (fun k ↦ m (φ k)) Filter.atTop (nhds m₀) :=
    hm_tendsto.comp hφ_mono.tendsto_atTop
  have hact_tendsto :
      Filter.Tendsto (fun k ↦ policyActiveReward P hP B β (extendPolicy P hP ω (ρ (φ k))) ω)
        Filter.atTop (nhds (policyActiveReward P hP B β (extendPolicy P hP ω ρ₀) ω)) :=
    ((continuous_reachActiveReward P hP B hβ₀.le hβ₁ ω).tendsto ρ₀).comp hφ_tendsto
  have hpass_tendsto :
      Filter.Tendsto (fun k ↦ policyPassiveTime P hP β (extendPolicy P hP ω (ρ (φ k))) ω)
        Filter.atTop (nhds (policyPassiveTime P hP β (extendPolicy P hP ω ρ₀) ω)) :=
    ((continuous_reachPassiveTime P hP hβ₀.le hβ₁ ω).tendsto ρ₀).comp hφ_tendsto
  have hrew_tendsto :
      Filter.Tendsto (fun k ↦ valueFn P hP B hβ₀ hβ₁ (m (φ k)) ω) Filter.atTop
        (nhds (policyReward P hP B β m₀ (extendPolicy P hP ω ρ₀) ω)) :=
    (hact_tendsto.add (hmφ_tendsto.mul hpass_tendsto)).congr fun k ↦ hρ_opt (φ k)
  have hval_tendsto :
      Filter.Tendsto (fun k ↦ valueFn P hP B hβ₀ hβ₁ (m (φ k)) ω) Filter.atTop
        (nhds (valueFn P hP B hβ₀ hβ₁ m₀ ω)) :=
    ((valueFn_lipschitzWith_subsidy P hP B hβ₀ hβ₁ ω).continuous.tendsto m₀).comp hmφ_tendsto
  have hρ₀_opt : extendPolicy P hP ω ρ₀ ∈ optimalPolicies P hP B hβ₀ hβ₁ m₀ ω :=
    tendsto_nhds_unique hrew_tendsto hval_tendsto
  have hρ₀_le : policyPassiveTime P hP β (extendPolicy P hP ω ρ₀) ω ≤
      passiveTime P hP B hβ₀ hβ₁ m₀ ω :=
    policyPassiveTime_le_passiveTime P hP B hβ₀ hβ₁ m₀ hρ₀_opt
  have hlim_ge : passiveTime P hP B hβ₀ hβ₁ m₀ ω + ε ≤
      policyPassiveTime P hP β (extendPolicy P hP ω ρ₀) ω := by
    refine ge_of_tendsto hpass_tendsto (Filter.Eventually.of_forall fun k ↦ ?_)
    rw [hρ_D (φ k)]
    have hmono := passiveTime_mono P hP B hβ₀ hβ₁ ω (hm_ge (φ k))
    have hgap := hm_gap (φ k)
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hmono)] at hgap
    linarith
  linarith

end ReachableCompactness

section Theorem1

variable {K : ℕ}

private lemma ici_sdiff_self (a : ℝ) : Set.Ici a \ {a} = Set.Ioi a := by
  ext x
  simp [lt_iff_le_and_ne]

/-- **Theorem 1, Part 1 (`prop:indexability`, eq. `eq:rightDiff`):** For every belief state
$\omega$ and subsidy $m_0$, the right derivative of $m \mapsto V_{\beta, m}(\omega)$ at $m_0$
exists and equals the maximum optimal passive time $D_{\beta, m_0}(\omega)$. -/
theorem hasDerivWithinAt_valueFn_Ici (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (B : Fin K → ℝ) {β : ℝ} (hβ₀ : 0 < β)
    (hβ₁ : β < 1) (m₀ : ℝ) (ω : StdSimplex ℝ (Fin K)) :
    HasDerivWithinAt (fun m : ℝ ↦ valueFn P hP B hβ₀ hβ₁ m ω)
      (passiveTime P hP B hβ₀ hβ₁ m₀ ω) (Set.Ici m₀) m₀ := by
  rw [hasDerivWithinAt_iff_tendsto_slope, ici_sdiff_self]
  have hupper : Filter.Tendsto (fun m : ℝ ↦ passiveTime P hP B hβ₀ hβ₁ m ω)
      (nhdsWithin m₀ (Set.Ioi m₀)) (nhds (passiveTime P hP B hβ₀ hβ₁ m₀ ω)) :=
    (passiveTime_continuousWithinAt_Ici P hP B hβ₀ hβ₁ m₀ ω).mono_left
      (nhdsWithin_mono m₀ Set.Ioi_subset_Ici_self)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with m hm
    simpa [slope_def_field] using (passiveTime_sandwich_valueFn P hP B hβ₀ hβ₁ hm ω).1
  · filter_upwards [self_mem_nhdsWithin] with m hm
    simpa [slope_def_field] using (passiveTime_sandwich_valueFn P hP B hβ₀ hβ₁ hm ω).2

/-- Right derivative of the active-action value function $m \mapsto V_{\beta, m}(\omega; u = 1)$
at $m_0$: $\left.\frac{dV_{\beta, m}(\omega; u = 1)}{(dm)^+}\right|_{m = m_0} =
\beta \sum_i \omega_i D_{\beta, m_0}(p_i)$. -/
theorem hasDerivWithinAt_activeValue_Ici (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (B : Fin K → ℝ) {β : ℝ} (hβ₀ : 0 < β)
    (hβ₁ : β < 1) (m₀ : ℝ) (ω : StdSimplex ℝ (Fin K)) :
    HasDerivWithinAt (fun m : ℝ ↦ activeValue P hP B hβ₀ hβ₁ m ω)
      (β * ∑ i : Fin K, ω.weights i * passiveTime P hP B hβ₀ hβ₁ m₀ (rowBelief P hP i))
      (Set.Ici m₀) m₀ :=
  ((HasDerivWithinAt.fun_sum fun i _ ↦
    (hasDerivWithinAt_valueFn_Ici P hP B hβ₀ hβ₁ m₀ (rowBelief P hP i)).const_mul
      (ω.weights i)).const_mul β).const_add (immediateReward B ω)

/-- Right derivative of the passive-action value function $m \mapsto V_{\beta, m}(\omega; u = 0)$
at $m_0$: $\left.\frac{dV_{\beta, m}(\omega; u = 0)}{(dm)^+}\right|_{m = m_0} =
1 + \beta D_{\beta, m_0}(\mathcal{T}^1(\omega))$. -/
theorem hasDerivWithinAt_passiveValue_Ici (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (B : Fin K → ℝ) {β : ℝ} (hβ₀ : 0 < β)
    (hβ₁ : β < 1) (m₀ : ℝ) (ω : StdSimplex ℝ (Fin K)) :
    HasDerivWithinAt (fun m : ℝ ↦ passiveValue P hP B hβ₀ hβ₁ m ω)
      (1 + β * passiveTime P hP B hβ₀ hβ₁ m₀ (beliefUpdate P hP ω))
      (Set.Ici m₀) m₀ :=
  (hasDerivWithinAt_id m₀ (Set.Ici m₀)).add
    ((hasDerivWithinAt_valueFn_Ici P hP B hβ₀ hβ₁ m₀ (beliefUpdate P hP ω)).const_mul β)

/-- **Theorem 1, Part 2 (`prop:indexability`, eqs. `eq:diffIdx` and `eq:diffIdx1`):**
A single-armed partially observable restless bandit is indexable if and only if at every
decision-boundary pair $\omega \in C(m_0)$:
1. the right derivative of $V_{\beta, m}(\omega; u = 0)$ is at least that of
   $V_{\beta, m}(\omega; u = 1)$ (`eq:diffIdx`), and
2. whenever the two right derivatives are equal, $V_{\beta, m}(\omega; u = 0) \ge
   V_{\beta, m}(\omega; u = 1)$ on some right neighborhood $(m_0, m_0 + \delta)$ (`eq:diffIdx1`).
-/
theorem isIndexable_iff_rightDeriv (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (B : Fin K → ℝ) {β : ℝ} (hβ₀ : 0 < β)
    (hβ₁ : β < 1) :
    IsIndexable P hP B hβ₀ hβ₁ ↔
      ∀ (ω : StdSimplex ℝ (Fin K)) (m₀ : ℝ),
        ω ∈ decisionBoundary P hP B hβ₀ hβ₁ m₀ →
          (β * ∑ i : Fin K, ω.weights i * passiveTime P hP B hβ₀ hβ₁ m₀ (rowBelief P hP i) ≤
            1 + β * passiveTime P hP B hβ₀ hβ₁ m₀ (beliefUpdate P hP ω)) ∧
          (β * ∑ i : Fin K, ω.weights i * passiveTime P hP B hβ₀ hβ₁ m₀ (rowBelief P hP i) =
            1 + β * passiveTime P hP B hβ₀ hβ₁ m₀ (beliefUpdate P hP ω) →
            ∃ δ > 0, ∀ m ∈ Set.Ioo m₀ (m₀ + δ),
              activeValue P hP B hβ₀ hβ₁ m ω ≤ passiveValue P hP B hβ₀ hβ₁ m ω) := by
  have hslope_of : ∀ (ω : StdSimplex ℝ (Fin K)) (m₀ : ℝ),
      Filter.Tendsto
        (slope (fun m ↦ passiveValue P hP B hβ₀ hβ₁ m ω - activeValue P hP B hβ₀ hβ₁ m ω) m₀)
        (nhdsWithin m₀ (Set.Ioi m₀))
        (nhds ((1 + β * passiveTime P hP B hβ₀ hβ₁ m₀ (beliefUpdate P hP ω)) -
          β * ∑ i : Fin K, ω.weights i * passiveTime P hP B hβ₀ hβ₁ m₀ (rowBelief P hP i))) :=
    fun ω m₀ ↦ by
      simpa [ici_sdiff_self] using hasDerivWithinAt_iff_tendsto_slope.mp
        ((hasDerivWithinAt_passiveValue_Ici P hP B hβ₀ hβ₁ m₀ ω).fun_sub
          (hasDerivWithinAt_activeValue_Ici P hP B hβ₀ hβ₁ m₀ ω))
  constructor
  · intro hIdx ω m₀ hbd
    have hg0 : passiveValue P hP B hβ₀ hβ₁ m₀ ω - activeValue P hP B hβ₀ hβ₁ m₀ ω = 0 :=
      sub_eq_zero.mpr (mem_decisionBoundary_iff.mp hbd).symm
    have hg'_nn : 0 ≤ (1 + β * passiveTime P hP B hβ₀ hβ₁ m₀ (beliefUpdate P hP ω)) -
        β * ∑ i : Fin K, ω.weights i * passiveTime P hP B hβ₀ hβ₁ m₀ (rowBelief P hP i) := by
      refine ge_of_tendsto (hslope_of ω m₀)
        (Filter.eventually_of_mem self_mem_nhdsWithin fun m hm ↦ ?_)
      have hgm : 0 ≤ passiveValue P hP B hβ₀ hβ₁ m ω - activeValue P hP B hβ₀ hβ₁ m ω :=
        sub_nonneg.mpr <| mem_passiveSet_iff.mp <|
          hIdx hm.le (decisionBoundary_subset_passiveSet P hP B hβ₀ hβ₁ m₀ hbd)
      rw [slope_def_field, hg0, sub_zero]
      exact div_nonneg hgm (sub_pos.mpr hm).le
    refine ⟨sub_nonneg.mp hg'_nn, fun _ ↦ ⟨1, zero_lt_one, fun m hm ↦ ?_⟩⟩
    exact mem_passiveSet_iff.mp
      (hIdx hm.1.le (decisionBoundary_subset_passiveSet P hP B hβ₀ hβ₁ m₀ hbd))
  · intro hcond
    by_contra hnotIdx
    rw [isIndexable_iff] at hnotIdx
    push Not at hnotIdx
    obtain ⟨m₁, m₂, hm₁₂, ω, hω₁, hω₂⟩ := hnotIdx
    let g : ℝ → ℝ := fun m ↦ passiveValue P hP B hβ₀ hβ₁ m ω - activeValue P hP B hβ₀ hβ₁ m ω
    have hg_cont : Continuous g :=
      (passiveValue_continuous_subsidy P hP B hβ₀ hβ₁ ω).sub
        (activeValue_continuous_subsidy P hP B hβ₀ hβ₁ ω)
    have hgm₂ : g m₂ < 0 := sub_neg.mpr (not_le.mp hω₂)
    let S : Set ℝ := {m : ℝ | m ≤ m₂ ∧ 0 ≤ g m}
    have hS_bdd : BddAbove S := ⟨m₂, fun _ hm ↦ hm.1⟩
    let m₀ : ℝ := sSup S
    have hm₀_mem : m₀ ∈ S :=
      (isClosed_Iic.inter (isClosed_le continuous_const hg_cont)).csSup_mem
        ⟨m₁, hm₁₂, sub_nonneg.mpr (mem_passiveSet_iff.mp hω₁)⟩ hS_bdd
    have hm₀_lt : m₀ < m₂ :=
      lt_of_le_of_ne hm₀_mem.1 fun heq ↦ by linarith [heq ▸ hm₀_mem.2]
    have hg_neg : ∀ m ∈ Set.Ioc m₀ m₂, g m < 0 := fun m hm ↦ by
      by_contra hge
      push Not at hge
      linarith [le_csSup hS_bdd ⟨hm.2, hge⟩, hm.1]
    have hIoo_mem : Set.Ioo m₀ m₂ ∈ nhdsWithin m₀ (Set.Ioi m₀) :=
      inter_mem_nhdsWithin (Set.Ioi m₀) (Iio_mem_nhds hm₀_lt)
    have hgm₀ : g m₀ = 0 :=
      le_antisymm
        (le_of_tendsto (hg_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
          (Filter.eventually_of_mem hIoo_mem fun m hm ↦ (hg_neg m ⟨hm.1, hm.2.le⟩).le))
        hm₀_mem.2
    have hbd : ω ∈ decisionBoundary P hP B hβ₀ hβ₁ m₀ := (sub_eq_zero.mp hgm₀).symm
    have hg'_le : (1 + β * passiveTime P hP B hβ₀ hβ₁ m₀ (beliefUpdate P hP ω)) -
        β * ∑ i : Fin K, ω.weights i * passiveTime P hP B hβ₀ hβ₁ m₀ (rowBelief P hP i) ≤ 0 := by
      refine le_of_tendsto (hslope_of ω m₀) (Filter.eventually_of_mem hIoo_mem fun m hm ↦ ?_)
      rw [slope_def_field]
      change (g m - g m₀) / (m - m₀) ≤ 0
      rw [hgm₀, sub_zero]
      exact (div_neg_of_neg_of_pos (hg_neg m ⟨hm.1, hm.2.le⟩) (sub_pos.mpr hm.1)).le
    obtain ⟨hge_deriv, heq_nbhd⟩ := hcond ω m₀ hbd
    obtain ⟨δ, hδ, hδ_pass⟩ := heq_nbhd (sub_eq_zero.mp (le_antisymm hg'_le
      (sub_nonneg.mpr hge_deriv))).symm
    let m' : ℝ := m₀ + min δ (m₂ - m₀) / 2
    have hmin_pos : 0 < min δ (m₂ - m₀) := lt_min hδ (sub_pos.mpr hm₀_lt)
    have hm'_Ioo : m' ∈ Set.Ioo m₀ (m₀ + δ) :=
      ⟨by dsimp only [m']; linarith [half_pos hmin_pos],
       by dsimp only [m']; linarith [min_le_left δ (m₂ - m₀)]⟩
    have hm'_Ioc : m' ∈ Set.Ioc m₀ m₂ :=
      ⟨by dsimp only [m']; linarith [half_pos hmin_pos],
       by dsimp only [m']; linarith [min_le_right δ (m₂ - m₀)]⟩
    linarith [sub_nonneg.mpr (hδ_pass m' hm'_Ioo), hg_neg m' hm'_Ioc]

end Theorem1

section Theorem2

variable {K : ℕ}

/-- **Theorem 2 (`thm:indexableBeta`, single-arm):** Every partially observable restless bandit
with discount factor $0 < \beta \le 1/2$ is indexable. -/
theorem isIndexable_of_beta_le_half (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (B : Fin K → ℝ) {β : ℝ} (hβ₀ : 0 < β)
    (hβ₁ : β < 1) (hβ : β ≤ 1 / 2) :
    IsIndexable P hP B hβ₀ hβ₁ := by
  rw [isIndexable_iff_rightDeriv]
  intro ω m₀ hbd
  have h1β : 0 < 1 - β := sub_pos.mpr hβ₁
  have hβ_inv_le : β * (1 - β)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one h1β]; linarith
  have hsum_le :
      ∑ i : Fin K, ω.weights i * passiveTime P hP B hβ₀ hβ₁ m₀ (rowBelief P hP i) ≤ (1 - β)⁻¹ :=
    (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
      (passiveTime_le P hP B hβ₀ hβ₁ m₀ (rowBelief P hP i)) (ω.weights_nonneg i)).trans
      (by rw [← Finset.sum_mul, ω.total_of_fintype, one_mul])
  have hstep1 :
      β * ∑ i : Fin K, ω.weights i * passiveTime P hP B hβ₀ hβ₁ m₀ (rowBelief P hP i) ≤
        β * (1 - β)⁻¹ := mul_le_mul_of_nonneg_left hsum_le hβ₀.le
  have hstep3 :
      (1 : ℝ) ≤ 1 + β * passiveTime P hP B hβ₀ hβ₁ m₀ (beliefUpdate P hP ω) :=
    le_add_of_nonneg_right
      (mul_nonneg hβ₀.le (passiveTime_nonneg P hP B hβ₀ hβ₁ m₀ (beliefUpdate P hP ω)))
  refine ⟨hstep1.trans (hβ_inv_le.trans hstep3), fun heq ↦ ?_⟩
  have hβ_inv_eq : β * (1 - β)⁻¹ = 1 := le_antisymm hβ_inv_le (by linarith)
  have hsum_eq :
      ∑ i : Fin K, ω.weights i * passiveTime P hP B hβ₀ hβ₁ m₀ (rowBelief P hP i) =
        ∑ i : Fin K, ω.weights i * (1 - β)⁻¹ := by
    rw [← Finset.sum_mul, ω.total_of_fintype, one_mul]
    exact mul_left_cancel₀ hβ₀.ne' (le_antisymm hstep1 (by linarith))
  have hterm_eq : ∀ i ∈ (Finset.univ : Finset (Fin K)),
      ω.weights i * passiveTime P hP B hβ₀ hβ₁ m₀ (rowBelief P hP i) =
        ω.weights i * (1 - β)⁻¹ :=
    (Finset.sum_eq_sum_iff_of_le fun i _ ↦
      mul_le_mul_of_nonneg_left (passiveTime_le P hP B hβ₀ hβ₁ m₀ (rowBelief P hP i))
        (ω.weights_nonneg i)).mp hsum_eq
  refine ⟨1, zero_lt_one, fun m hm ↦ ?_⟩
  have hΔ : 0 < m - m₀ := sub_pos.mpr hm.1
  have hrow_eq : ∀ i : Fin K,
      ω.weights i * valueFn P hP B hβ₀ hβ₁ m (rowBelief P hP i) =
        ω.weights i * (valueFn P hP B hβ₀ hβ₁ m₀ (rowBelief P hP i) +
          (1 - β)⁻¹ * (m - m₀)) := fun i ↦ by
    by_cases hwi : ω.weights i = 0
    · simp [hwi]
    · have hD0 : passiveTime P hP B hβ₀ hβ₁ m₀ (rowBelief P hP i) = (1 - β)⁻¹ :=
        mul_left_cancel₀ hwi (hterm_eq i (Finset.mem_univ i))
      have hDm : passiveTime P hP B hβ₀ hβ₁ m (rowBelief P hP i) = (1 - β)⁻¹ :=
        le_antisymm (passiveTime_le P hP B hβ₀ hβ₁ m (rowBelief P hP i))
          (hD0 ▸ passiveTime_mono P hP B hβ₀ hβ₁ (rowBelief P hP i) hm.1.le)
      obtain ⟨hs1, hs2⟩ := passiveTime_sandwich_valueFn P hP B hβ₀ hβ₁ hm.1 (rowBelief P hP i)
      have hquot :
          (valueFn P hP B hβ₀ hβ₁ m (rowBelief P hP i) -
            valueFn P hP B hβ₀ hβ₁ m₀ (rowBelief P hP i)) / (m - m₀) = (1 - β)⁻¹ :=
        le_antisymm (hDm ▸ hs2) (hD0 ▸ hs1)
      have hval :
          valueFn P hP B hβ₀ hβ₁ m (rowBelief P hP i) =
            valueFn P hP B hβ₀ hβ₁ m₀ (rowBelief P hP i) + (1 - β)⁻¹ * (m - m₀) := by
        linarith [(div_eq_iff hΔ.ne').mp hquot]
      rw [hval]
  have hact_eq : activeValue P hP B hβ₀ hβ₁ m ω = activeValue P hP B hβ₀ hβ₁ m₀ ω + (m - m₀) := by
    rw [activeValue_def, activeValue_def]
    calc
      immediateReward B ω +
          β * ∑ i : Fin K, ω.weights i * valueFn P hP B hβ₀ hβ₁ m (rowBelief P hP i)
        = immediateReward B ω + β * ∑ i : Fin K, ω.weights i *
            (valueFn P hP B hβ₀ hβ₁ m₀ (rowBelief P hP i) + (1 - β)⁻¹ * (m - m₀)) := by
            congr 2; exact Finset.sum_congr rfl fun i _ ↦ hrow_eq i
      _ = immediateReward B ω +
            β * ∑ i : Fin K, ω.weights i * valueFn P hP B hβ₀ hβ₁ m₀ (rowBelief P hP i) +
            (β * (1 - β)⁻¹) * (m - m₀) := by
            simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ω.total_of_fintype,
              one_mul]; ring
      _ = immediateReward B ω +
            β * ∑ i : Fin K, ω.weights i * valueFn P hP B hβ₀ hβ₁ m₀ (rowBelief P hP i) +
            (m - m₀) := by rw [hβ_inv_eq, one_mul]
  have hpass_ge :
      passiveValue P hP B hβ₀ hβ₁ m₀ ω + (m - m₀) ≤ passiveValue P hP B hβ₀ hβ₁ m ω := by
    rw [passiveValue_def, passiveValue_def]
    linarith [mul_le_mul_of_nonneg_left
      (valueFn_monotone_subsidy P hP B hβ₀ hβ₁ (beliefUpdate P hP ω) hm.1.le) hβ₀.le]
  linarith [mem_decisionBoundary_iff.mp hbd]

/-- **Theorem 2 (`thm:indexableBeta`, multi-arm):** Any $N$-arm partially observable restless
bandit with discount factor $0 < \beta \le 1/2$ is indexable. -/
theorem isMultiArmIndexable_of_beta_le_half {N : ℕ} (K : Fin N → ℕ)
    (P : ∀ n : Fin N, Matrix (Fin (K n)) (Fin (K n)) ℝ)
    (hP : ∀ n : Fin N, P n ∈ Matrix.rowStochastic ℝ (Fin (K n)))
    (B : ∀ n : Fin N, Fin (K n) → ℝ) {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) (hβ : β ≤ 1 / 2) :
    IsMultiArmIndexable K P hP B hβ₀ hβ₁ :=
  fun n ↦ isIndexable_of_beta_le_half (P n) (hP n) (B n) hβ₀ hβ₁ hβ

end Theorem2

end Papers.arxiv_2107_11939
