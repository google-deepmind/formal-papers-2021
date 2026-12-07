module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Paul Dommel and Alois Pichler, "Foundations of Multistage Stochastic Programming",
arXiv:2102.07464 (v2), https://arxiv.org/abs/2102.07464. Original paper copyright (c) 2021
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.MeasureTheory.Function.FamilyEssInf
public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.Probability.Kernel.Composition.MapComap

import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# Lag-$\ell$ Additive Objectives and Finite-Horizon MDP Backward Induction

This module formalizes Sections 5.1–5.2 of Paul Dommel and Alois Pichler,
*Foundations of Multistage Stochastic Programming* (`arXiv:2102.07464v2`), covering lag-$\ell$
additive multistage objectives (Eq. (5.1)), discounted residual value functions
(Eq. (5.2)), the additive Bellman recursion (Eq. (5.3)), and
finite-horizon Markov decision process (MDP) backward induction (Eqs. (5.4)–(5.5) /
Eq. (5.4), Eq. (5.5), Remark 5.1).

## Main declarations

- **Lag-$\ell$ additive objectives and residual values**: `additiveObjective`,
  `HasLagDependence`, `residualValue`, `residualValue_zero`, `residualValue_mul_pow`,
  `residualValue_additiveObjective_eq_tail`, `condExp_value_eq_pastCost_add_residualValue`,
  `additiveBellman_le_of_le_condExp_familyEssInf`,
  `additiveBellman_eq_of_eq_condExp_familyEssInf`,
  `additiveBellman_le_of_le_condExp`, `additiveBellman_eq_of_eq_condExp`,
  `additiveBellman_le_of_le_measure`, `additiveBellman_eq_of_eq_measure`,
  `not_additiveBellman_le_of_neg_gamma`, `not_additiveBellman_eq_of_neg_gamma`.
- **Finite-horizon MDP backward induction**: `mdpAdditiveObjective`,
  `hasLagDependence_mdpCost`, `mdpBackwardValue`, `mdpBackwardValue_recurrence`,
  `mdpActionBackwardValue`, `mdpActionBackwardValue_recurrence`.

## Source correspondence

Source file: `dynamicEquations2021Feb.tex` (`arXiv:2102.07464v2`,
Sections 5.1–5.2):

- Section 5.1 (Section 5, Eq. (5.1), Eq. (5.2),
  Eq. (5.3)): `additiveObjective`, `HasLagDependence`, `residualValue`,
  `residualValue_zero`, `residualValue_mul_pow`, `residualValue_additiveObjective_eq_tail`,
  `condExp_value_eq_pastCost_add_residualValue`,
  `additiveBellman_le_of_le_condExp_familyEssInf`,
  `additiveBellman_eq_of_eq_condExp_familyEssInf`,
  `additiveBellman_le_of_le_condExp`, `additiveBellman_eq_of_eq_condExp`,
  `additiveBellman_le_of_le_measure`, `additiveBellman_eq_of_eq_measure`.
- Section 5.2 (Eq. (5.4), Eq. (5.5), Remark 5.1): `mdpAdditiveObjective`,
  `hasLagDependence_mdpCost`, `mdpBackwardValue`, `mdpBackwardValue_recurrence`,
  `mdpActionBackwardValue`, `mdpActionBackwardValue_recurrence`.
-/

public section

namespace Papers.arxiv_2102_07464

open Filter MeasureTheory ProbabilityTheory Topology
open scoped BoundedContinuousFunction ENNReal NNReal

private lemma real_const_add_ciInf {ι : Type*} [Nonempty ι] {f : ι → ℝ}
    (hf : BddBelow (Set.range f)) (c : ℝ) :
    c + ⨅ i, f i = ⨅ i, (c + f i) := by
  refine le_antisymm (le_ciInf fun i ↦ by gcongr; exact ciInf_le hf i) ?_
  have hbdd : BddBelow (Set.range fun i ↦ c + f i) := by
    obtain ⟨m, hm⟩ := hf
    exact ⟨c + m, by rintro _ ⟨i, rfl⟩; dsimp only; gcongr; exact hm ⟨i, rfl⟩⟩
  linarith [le_ciInf fun i ↦ show (⨅ j, (c + f j)) - c ≤ f i from
    sub_le_iff_le_add'.mpr (ciInf_le hbdd i)]

section LagAdditive

/-! ### Section 5.1: Lag-$\ell$ stochastic processes and additive objective functions -/

/-- Additive multistage objective $v(x, u) = \sum_{t=0}^{T-1} \gamma^t c_t(x, u)$ over a
finite horizon $T$ with discount factor $\gamma$ (zero-indexed form of equation (5.1)). -/
def additiveObjective {T : ℕ} {S A : Type*} (γ : ℝ)
    (c : Fin T → (Fin (T + 1) → S) → (Fin T → A) → ℝ)
    (x : Fin (T + 1) → S) (u : Fin T → A) : ℝ :=
  ∑ t : Fin T, γ ^ t.1 * c t x u

/-- Definitional formula for `additiveObjective`. -/
private lemma additiveObjective_def {T : ℕ} {S A : Type*} (γ : ℝ)
    (c : Fin T → (Fin (T + 1) → S) → (Fin T → A) → ℝ)
    (x : Fin (T + 1) → S) (u : Fin T → A) :
    additiveObjective γ c x u = ∑ t : Fin T, γ ^ t.1 * c t x u := rfl

/-- Over horizon $T = 0$, the additive objective evaluates to $0$. -/
@[simp]
lemma additiveObjective_zero {S A : Type*} (γ : ℝ)
    (c : Fin 0 → (Fin 1 → S) → (Fin 0 → A) → ℝ) (x : Fin 1 → S) (u : Fin 0 → A) :
    additiveObjective γ c x u = 0 := by simp [additiveObjective_def]

/-- Lag-$\ell$ dependence of stage costs: each stage-$t$ cost $c_t(x, u)$ depends only on state
coordinates $x_j$ for $\max(0, t + 1 - \ell) \le j \le t + 1$ and control coordinates $u_j$ for
$\max(0, t + 1 - \ell) \le j \le t$ (where `t.1 + 1 - ℓ` in `ℕ` truncates negative indices at
zero). -/
def HasLagDependence {T : ℕ} {S A : Type*} (ℓ : ℕ)
    (c : Fin T → (Fin (T + 1) → S) → (Fin T → A) → ℝ) : Prop :=
  ∀ (t : Fin T) (x₁ x₂ : Fin (T + 1) → S) (u₁ u₂ : Fin T → A),
    (∀ j : Fin (T + 1), t.1 + 1 - ℓ ≤ j.1 → j.1 ≤ t.1 + 1 → x₁ j = x₂ j) →
    (∀ j : Fin T, t.1 + 1 - ℓ ≤ j.1 → j.1 ≤ t.1 → u₁ j = u₂ j) →
    c t x₁ u₁ = c t x₂ u₂

/-- Characterization of `HasLagDependence`. -/
@[grind =]
lemma hasLagDependence_iff {T : ℕ} {S A : Type*} (ℓ : ℕ)
    (c : Fin T → (Fin (T + 1) → S) → (Fin T → A) → ℝ) :
    HasLagDependence ℓ c ↔
      ∀ (t : Fin T) (x₁ x₂ : Fin (T + 1) → S) (u₁ u₂ : Fin T → A),
        (∀ j : Fin (T + 1), t.1 + 1 - ℓ ≤ j.1 → j.1 ≤ t.1 + 1 → x₁ j = x₂ j) →
        (∀ j : Fin T, t.1 + 1 - ℓ ≤ j.1 → j.1 ≤ t.1 → u₁ j = u₂ j) →
        c t x₁ u₁ = c t x₂ u₂ := Iff.rfl

/-- Lag dependence is monotone in the lag length: $\ell_1 \le \ell_2$ implies lag-$\ell_2$
dependence whenever stage costs have lag $\ell_1$. -/
theorem HasLagDependence.mono {T : ℕ} {S A : Type*} {ℓ₁ ℓ₂ : ℕ} (hℓ : ℓ₁ ≤ ℓ₂)
    {c : Fin T → (Fin (T + 1) → S) → (Fin T → A) → ℝ} (hc : HasLagDependence ℓ₁ c) :
    HasLagDependence ℓ₂ c := fun t x₁ x₂ u₁ u₂ hx hu ↦
  hc t x₁ x₂ u₁ u₂
    (fun j hj₁ hj₂ ↦ hx j (le_trans (Nat.sub_le_sub_left hℓ _) hj₁) hj₂)
    (fun j hj₁ hj₂ ↦ hu j (le_trans (Nat.sub_le_sub_left hℓ _) hj₁) hj₂)

/-- Under lag-$\ell$ dependence, any stage cost $c_i$ with $i < t$ agrees on trajectories sharing
states $x_0, \dots, x_t$ and controls $u_0, \dots, u_{t-1}$. -/
lemma HasLagDependence.eq_of_prefix_eq {T ℓ t : ℕ} {S A : Type*}
    {c : Fin T → (Fin (T + 1) → S) → (Fin T → A) → ℝ} (hc : HasLagDependence ℓ c)
    {i : Fin T} (hi : i.1 < t) {x₁ x₂ : Fin (T + 1) → S} {u₁ u₂ : Fin T → A}
    (hx : ∀ j : Fin (T + 1), j.1 ≤ t → x₁ j = x₂ j)
    (hu : ∀ j : Fin T, j.1 < t → u₁ j = u₂ j) : c i x₁ u₁ = c i x₂ u₂ :=
  hc i x₁ x₂ u₁ u₂ (fun j _ hj ↦ hx j (hj.trans hi)) (fun j _ hj ↦ hu j (lt_of_le_of_lt hj hi))

/-- Discounted residual value function $\tilde{V}_t(x, u) =
\bigl(V_t(x, u) - \sum_{i < t} \gamma^i c_i(x, u)\bigr) / \gamma^t$ at stage $t$. -/
noncomputable def residualValue {T : ℕ} {S A : Type*} (γ : ℝ)
    (c : Fin T → (Fin (T + 1) → S) → (Fin T → A) → ℝ)
    (V : ℕ → (Fin (T + 1) → S) → (Fin T → A) → ℝ)
    (t : ℕ) (x : Fin (T + 1) → S) (u : Fin T → A) : ℝ :=
  (V t x u - ∑ i : Fin T with i.1 < t, γ ^ i.1 * c i x u) / γ ^ t

/-- Definitional formula for `residualValue`. -/
private lemma residualValue_def {T : ℕ} {S A : Type*} (γ : ℝ)
    (c : Fin T → (Fin (T + 1) → S) → (Fin T → A) → ℝ)
    (V : ℕ → (Fin (T + 1) → S) → (Fin T → A) → ℝ)
    (t : ℕ) (x : Fin (T + 1) → S) (u : Fin T → A) :
    residualValue γ c V t x u =
      (V t x u - ∑ i : Fin T with i.1 < t, γ ^ i.1 * c i x u) / γ ^ t := rfl

/-- At stage $t = 0$, the residual value coincides with the original value function:
$\tilde{V}_0 = V_0$. -/
@[simp, grind =]
theorem residualValue_zero {T : ℕ} {S A : Type*} (γ : ℝ)
    (c : Fin T → (Fin (T + 1) → S) → (Fin T → A) → ℝ)
    (V : ℕ → (Fin (T + 1) → S) → (Fin T → A) → ℝ)
    (x : Fin (T + 1) → S) (u : Fin T → A) :
    residualValue γ c V 0 x u = V 0 x u := by simp [residualValue_def]

/-- Scaling identity $\tilde{V}_t(x, u) \cdot \gamma^t =
V_t(x, u) - \sum_{i < t} \gamma^i c_i(x, u)$ when $\gamma \ne 0$. -/
theorem residualValue_mul_pow {T : ℕ} {S A : Type*} {γ : ℝ} (hγ : γ ≠ 0)
    (c : Fin T → (Fin (T + 1) → S) → (Fin T → A) → ℝ)
    (V : ℕ → (Fin (T + 1) → S) → (Fin T → A) → ℝ)
    (t : ℕ) (x : Fin (T + 1) → S) (u : Fin T → A) :
    residualValue γ c V t x u * γ ^ t =
      V t x u - ∑ i : Fin T with i.1 < t, γ ^ i.1 * c i x u := by
  rw [residualValue_def, div_mul_cancel₀ _ (pow_ne_zero t hγ)]

private lemma sum_pastCost_succ {T : ℕ} {S A : Type*} (γ : ℝ)
    (c : Fin T → (Fin (T + 1) → S) → (Fin T → A) → ℝ)
    {t : ℕ} (ht : t < T) (x : Fin (T + 1) → S) (u : Fin T → A) :
    (∑ i : Fin T with i.1 < t + 1, γ ^ i.1 * c i x u) =
      (∑ i : Fin T with i.1 < t, γ ^ i.1 * c i x u) + γ ^ t * c ⟨t, ht⟩ x u := by
  have hfilter : Finset.filter (fun i : Fin T ↦ i.1 < t + 1) Finset.univ =
      insert ⟨t, ht⟩ (Finset.filter (fun i : Fin T ↦ i.1 < t) Finset.univ) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.ext_iff, Nat.lt_succ_iff]
    omega
  have hnot : (⟨t, ht⟩ : Fin T) ∉ Finset.filter (fun i : Fin T ↦ i.1 < t) Finset.univ := by
    simp
  rw [hfilter, Finset.sum_insert hnot, add_comm]

/-- Stage-$(t+1)$ decomposition expressing $V_{t+1}$ in terms of accumulated past costs, the
stage-$(t+1)$ cost $c_t$, and the next residual value $\tilde{V}_{t+1}$ when $\gamma \ne 0$. -/
theorem value_eq_pastCost_add_pow_mul_residualValue {T : ℕ} {S A : Type*} {γ : ℝ} (hγ : γ ≠ 0)
    (c : Fin T → (Fin (T + 1) → S) → (Fin T → A) → ℝ)
    (V : ℕ → (Fin (T + 1) → S) → (Fin T → A) → ℝ)
    {t : ℕ} (ht : t < T) (x : Fin (T + 1) → S) (u : Fin T → A) :
    V (t + 1) x u =
      (∑ i : Fin T with i.1 < t, γ ^ i.1 * c i x u) +
        γ ^ t * (c ⟨t, ht⟩ x u + γ * residualValue γ c V (t + 1) x u) := by
  have hmul := residualValue_mul_pow hγ c V (t + 1) x u
  rw [sum_pastCost_succ γ c ht x u] at hmul
  have hpow : γ ^ t * (γ * residualValue γ c V (t + 1) x u) =
      residualValue γ c V (t + 1) x u * γ ^ (t + 1) := by
    rw [pow_succ']
    ring
  linarith

/-- For the constant-in-stage full additive objective $V_t = v$, the residual value $\tilde{V}_t$
equals the future discounted tail sum $\sum_{i \ge t} \gamma^{i - t} c_i(x, u)$ (Eq. (5.2)
integrand identity). -/
theorem residualValue_additiveObjective_eq_tail {T : ℕ} {S A : Type*} {γ : ℝ} (hγ : γ ≠ 0)
    (c : Fin T → (Fin (T + 1) → S) → (Fin T → A) → ℝ)
    (t : ℕ) (x : Fin (T + 1) → S) (u : Fin T → A) :
    residualValue γ c (fun _ ↦ additiveObjective γ c) t x u =
      ∑ i : Fin T with t ≤ i.1, γ ^ (i.1 - t) * c i x u := by
  rw [residualValue_def, additiveObjective_def]
  have hsplit : (∑ i : Fin T, γ ^ i.1 * c i x u) =
      (∑ i : Fin T with i.1 < t, γ ^ i.1 * c i x u) +
        ∑ i : Fin T with t ≤ i.1, γ ^ i.1 * c i x u := by
    have hcomp := (Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin T)))
      (p := fun i : Fin T ↦ i.1 < t) (f := fun i : Fin T ↦ γ ^ i.1 * c i x u)).symm
    refine hcomp.trans ?_
    congr 1
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext i
    simp [not_lt]
  rw [hsplit, add_sub_cancel_left, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hit : t ≤ i.1 := (Finset.mem_filter.mp hi).2
  have hpow : γ ^ i.1 = γ ^ (i.1 - t) * γ ^ t := by
    rw [← pow_add, Nat.sub_add_cancel hit]
  rw [hpow, mul_assoc, mul_comm (γ ^ t), ← mul_assoc, mul_div_cancel_right₀ _ (pow_ne_zero t hγ)]

private lemma stronglyMeasurable_pastCost {Ω S A : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] {m : MeasurableSpace Ω} [MeasurableSpace S]
    {T ℓ t : ℕ} (γ : ℝ) {X : Ω → Fin (T + 1) → S} {u : Fin T → A}
    {c : Fin T → (Fin (T + 1) → S) → (Fin T → A) → ℝ} (hc_lag : HasLagDependence ℓ c)
    (hX : ∀ j : Fin (T + 1), j.1 ≤ t → Measurable[m] (fun ω ↦ X ω j))
    (hc_meas : ∀ i : Fin T, i.1 < t → Measurable (fun x ↦ c i x u)) :
    StronglyMeasurable[m] (fun ω ↦ ∑ i : Fin T with i.1 < t, γ ^ i.1 * c i (X ω) u) := by
  classical
  have hne : (Set.univ : Set Ω).Nonempty :=
    @nonempty_of_measure_ne_zero Ω mΩ P Set.univ (by simp)
  let ω₀ : Ω := hne.some
  let xTrunc : Ω → Fin (T + 1) → S := fun ω j ↦ if j.1 ≤ t then X ω j else X ω₀ j
  have hxTrunc_meas : Measurable[m] xTrunc := by
    refine measurable_pi_iff.mpr fun j ↦ ?_
    by_cases hj : j.1 ≤ t
    · simpa only [xTrunc, ite_eq_left hj] using hX j hj
    · simpa only [xTrunc, ite_eq_right hj] using measurable_const
  have hsum_eq : (fun ω ↦ ∑ i : Fin T with i.1 < t, γ ^ i.1 * c i (X ω) u) =
      fun ω ↦ ∑ i : Fin T with i.1 < t, γ ^ i.1 * c i (xTrunc ω) u := by
    ext ω
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_lt : i.1 < t := (Finset.mem_filter.mp hi).2
    have hci : c i (X ω) u = c i (xTrunc ω) u :=
      hc_lag.eq_of_prefix_eq hi_lt (fun j hj ↦ by simp [xTrunc, hj]) fun _ _ ↦ rfl
    rw [hci]
  rw [hsum_eq]
  refine Finset.stronglyMeasurable_fun_sum _ fun i hi ↦ ?_
  have hi_lt : i.1 < t := (Finset.mem_filter.mp hi).2
  exact (measurable_const.mul ((hc_meas i hi_lt).comp hxTrunc_meas)).stronglyMeasurable

private lemma integrable_pastCost {Ω S A : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {T t : ℕ} (γ : ℝ) {X : Ω → Fin (T + 1) → S} {u : Fin T → A}
    {c : Fin T → (Fin (T + 1) → S) → (Fin T → A) → ℝ}
    (hc_int : ∀ i : Fin T, i.1 < t → Integrable (fun ω ↦ c i (X ω) u) P) :
    Integrable (fun ω ↦ ∑ i : Fin T with i.1 < t, γ ^ i.1 * c i (X ω) u) P := by
  refine (integrable_finsetSum' (Finset.filter (fun i : Fin T ↦ i.1 < t) Finset.univ)
    (f := fun i ω ↦ γ ^ i.1 * c i (X ω) u) fun i hi ↦
      (hc_int i (Finset.mem_filter.mp hi).2).const_mul (γ ^ i.1)).congr ?_
  exact Eventually.of_forall fun ω ↦ Finset.sum_apply ω _ _

/-- Conditional expectation decomposition of the stage-$(t+1)$ value at a fixed control $a \in A$
into the $\mathcal{F}_t$-measurable accumulated past costs and the discounted conditional
expectation of $c_{t+1} + \gamma \tilde{V}_{t+1}$. -/
theorem condExp_value_eq_pastCost_add_residualValue {Ω S A : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    [MeasurableSpace S] {T ℓ t : ℕ} (ht : t < T) {γ : ℝ} (hγ : γ ≠ 0)
    (X : Ω → Fin (T + 1) → S) (u : Fin T → A)
    (c : Fin T → (Fin (T + 1) → S) → (Fin T → A) → ℝ)
    (V : ℕ → (Fin (T + 1) → S) → (Fin T → A) → ℝ)
    (hc_lag : HasLagDependence ℓ c)
    (hX : ∀ j : Fin (T + 1), j.1 ≤ t → Measurable[m] (fun ω ↦ X ω j))
    (hc_meas : ∀ i : Fin T, i.1 < t → Measurable (fun x ↦ c i x u))
    (hc_int : ∀ i : Fin T, i.1 < t → Integrable (fun ω ↦ c i (X ω) u) P)
    (a : A)
    (hV_int : Integrable (fun ω ↦ V (t + 1) (X ω) (Function.update u ⟨t, ht⟩ a)) P) :
    P[fun ω ↦ V (t + 1) (X ω) (Function.update u ⟨t, ht⟩ a) | m] =ᵐ[P]
      fun ω ↦ (∑ i : Fin T with i.1 < t, γ ^ i.1 * c i (X ω) u) +
        γ ^ t * P[fun ω' ↦ c ⟨t, ht⟩ (X ω') (Function.update u ⟨t, ht⟩ a) +
          γ * residualValue γ c V (t + 1) (X ω') (Function.update u ⟨t, ht⟩ a) | m] ω := by
  let S_past : Ω → ℝ := fun ω ↦ ∑ i : Fin T with i.1 < t, γ ^ i.1 * c i (X ω) u
  let R_next : Ω → ℝ := fun ω ↦
    c ⟨t, ht⟩ (X ω) (Function.update u ⟨t, ht⟩ a) +
      γ * residualValue γ c V (t + 1) (X ω) (Function.update u ⟨t, ht⟩ a)
  have hS_sm : StronglyMeasurable[m] S_past :=
    stronglyMeasurable_pastCost P γ hc_lag hX hc_meas
  have hS_int : Integrable S_past P := integrable_pastCost γ hc_int
  have hV_eq : (fun ω ↦ V (t + 1) (X ω) (Function.update u ⟨t, ht⟩ a)) =
      fun ω ↦ S_past ω + γ ^ t * R_next ω := by
    ext ω
    have hV_split := value_eq_pastCost_add_pow_mul_residualValue hγ c V ht (X ω)
      (Function.update u ⟨t, ht⟩ a)
    have hpast_eq : (∑ i : Fin T with i.1 < t,
        γ ^ i.1 * c i (X ω) (Function.update u ⟨t, ht⟩ a)) = S_past ω := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_lt : i.1 < t := (Finset.mem_filter.mp hi).2
      have hci : c i (X ω) (Function.update u ⟨t, ht⟩ a) = c i (X ω) u :=
        hc_lag.eq_of_prefix_eq hi_lt (fun _ _ ↦ rfl) fun j hj ↦ by
          have hj_ne : j ≠ ⟨t, ht⟩ := fun h ↦ by
            have : j.1 = t := congrArg Fin.val h
            omega
          exact Function.update_of_ne hj_ne a u
      rw [hci]
    rw [hpast_eq] at hV_split
    exact hV_split
  have hR_eq : R_next = fun ω ↦ (γ ^ t)⁻¹ * (V (t + 1) (X ω) (Function.update u ⟨t, ht⟩ a) -
      S_past ω) := by
    ext ω
    have hpow_ne : γ ^ t ≠ 0 := pow_ne_zero t hγ
    have hω := congrFun hV_eq ω
    field_simp [hpow_ne]
    linarith
  have hR_int : Integrable R_next P := by
    rw [hR_eq]
    exact (hV_int.sub hS_int).const_mul (γ ^ t)⁻¹
  have hcond_S : P[S_past | m] = S_past := condExp_of_stronglyMeasurable hm hS_sm hS_int
  have hlin : P[fun ω ↦ S_past ω + γ ^ t * R_next ω | m] =ᵐ[P]
      P[S_past | m] + γ ^ t • P[R_next | m] := by
    have hadd := condExp_add hS_int (hR_int.const_mul (γ ^ t)) m
    have hsmul : P[fun ω ↦ γ ^ t * R_next ω | m] =ᵐ[P] γ ^ t • P[R_next | m] :=
      condExp_smul (γ ^ t) R_next m
    exact hadd.trans (EventuallyEq.rfl.add hsmul)
  rw [hV_eq]
  filter_upwards [hlin] with ω hω
  simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hcond_S] using hω

private lemma condExp_familyEssInf_value_eq_pastCost_add_residualValue {Ω S A : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {m : MeasurableSpace Ω}
    (hm : m ≤ mΩ) [MeasurableSpace S] [Nonempty A] {T ℓ t : ℕ} (ht : t < T)
    {γ : ℝ} (hγ : γ ≠ 0) (hγt : 0 < γ ^ t) (X : Ω → Fin (T + 1) → S) (u : Fin T → A)
    (c : Fin T → (Fin (T + 1) → S) → (Fin T → A) → ℝ)
    (V : ℕ → (Fin (T + 1) → S) → (Fin T → A) → ℝ)
    (hc_lag : HasLagDependence ℓ c)
    (hX : ∀ j : Fin (T + 1), j.1 ≤ t → Measurable[m] (fun ω ↦ X ω j))
    (hc_meas : ∀ i : Fin T, i.1 < t → Measurable (fun x ↦ c i x u))
    (hc_int : ∀ i : Fin T, i.1 < t → Integrable (fun ω ↦ c i (X ω) u) P)
    (hV_int : ∀ a : A, Integrable (fun ω ↦ V (t + 1) (X ω) (Function.update u ⟨t, ht⟩ a)) P)
    (hbdd : ∃ L : Ω → ℝ, AEMeasurable L P ∧ ∀ a : A,
      L ≤ᵐ[P] P[fun ω' ↦ c ⟨t, ht⟩ (X ω') (Function.update u ⟨t, ht⟩ a) +
        γ * residualValue γ c V (t + 1) (X ω') (Function.update u ⟨t, ht⟩ a) | m]) :
    familyEssInf P {Z : Ω → ℝ | ∃ a : A,
      Z = P[fun ω' ↦ V (t + 1) (X ω') (Function.update u ⟨t, ht⟩ a) | m]} =ᵐ[P]
      fun ω ↦ (∑ i : Fin T with i.1 < t, γ ^ i.1 * c i (X ω) u) +
        γ ^ t * familyEssInf P {Z : Ω → ℝ | ∃ a : A,
          Z = P[fun ω' ↦ c ⟨t, ht⟩ (X ω') (Function.update u ⟨t, ht⟩ a) +
            γ * residualValue γ c V (t + 1) (X ω') (Function.update u ⟨t, ht⟩ a) | m]} ω := by
  let S_past : Ω → ℝ := fun ω ↦ ∑ i : Fin T with i.1 < t, γ ^ i.1 * c i (X ω) u
  let ℱ_V : Set (Ω → ℝ) := {Z | ∃ a : A,
    Z = P[fun ω' ↦ V (t + 1) (X ω') (Function.update u ⟨t, ht⟩ a) | m]}
  let ℱ_R : Set (Ω → ℝ) := {Z | ∃ a : A,
    Z = P[fun ω' ↦ c ⟨t, ht⟩ (X ω') (Function.update u ⟨t, ht⟩ a) +
      γ * residualValue γ c V (t + 1) (X ω') (Function.update u ⟨t, ht⟩ a) | m]}
  have hS_meas_m : Measurable[m] S_past :=
    (stronglyMeasurable_pastCost (m := m) P γ hc_lag hX hc_meas).measurable
  have hS_meas : Measurable[mΩ] S_past := Measurable.mono hS_meas_m hm le_rfl
  obtain ⟨a₀⟩ := ‹Nonempty A›
  have hℱ_V_ne : ℱ_V.Nonempty := ⟨_, a₀, rfl⟩
  have hℱ_R_ne : ℱ_R.Nonempty := ⟨_, a₀, rfl⟩
  have hℱ_V_meas : ∀ Z ∈ ℱ_V, AEMeasurable Z P := by
    rintro _ ⟨_, rfl⟩
    exact (stronglyMeasurable_condExp.measurable.mono hm le_rfl).aemeasurable
  have hℱ_R_meas : ∀ Z ∈ ℱ_R, AEMeasurable Z P := by
    rintro _ ⟨_, rfl⟩
    exact (stronglyMeasurable_condExp.measurable.mono hm le_rfl).aemeasurable
  obtain ⟨L, hL_meas, hL_le⟩ := hbdd
  have hℱ_R_bdd : ∃ L' : Ω → ℝ, AEMeasurable L' P ∧ ∀ Z ∈ ℱ_R, L' ≤ᵐ[P] Z :=
    ⟨L, hL_meas, by rintro _ ⟨a, rfl⟩; exact hL_le a⟩
  have hℱ_V_bdd : ∃ L' : Ω → ℝ, AEMeasurable L' P ∧ ∀ Z ∈ ℱ_V, L' ≤ᵐ[P] Z := by
    refine ⟨S_past + fun ω ↦ γ ^ t * L ω,
      (@Measurable.aemeasurable _ _ mΩ _ _ _ hS_meas).add (hL_meas.const_mul (γ ^ t)), ?_⟩
    rintro _ ⟨a, rfl⟩
    have hce := condExp_value_eq_pastCost_add_residualValue hm ht hγ X u c V
      hc_lag hX hc_meas hc_int a (hV_int a)
    filter_upwards [hL_le a, hce] with ω hLω hceω
    rw [Pi.add_apply, hceω]
    gcongr
  refine EventuallyLE.antisymm ?_ ?_
  · have hsub_le : (fun ω ↦ (familyEssInf P ℱ_V ω - S_past ω) / γ ^ t) ≤ᵐ[P]
        familyEssInf P ℱ_R := by
      refine ae_le_familyEssInf hℱ_R_ne hℱ_R_meas hℱ_R_bdd
        (((measurable_familyEssInf P ℱ_V).sub hS_meas).div_const (γ ^ t)).aemeasurable ?_
      rintro _ ⟨a, rfl⟩
      have hce := condExp_value_eq_pastCost_add_residualValue hm ht hγ X u c V
        hc_lag hX hc_meas hc_int a (hV_int a)
      have hle := familyEssInf_ae_le hℱ_V_meas hℱ_V_bdd ⟨a, rfl⟩
      filter_upwards [hle, hce] with ω hleω hceω
      rw [div_le_iff₀ hγt, mul_comm]
      linarith
    filter_upwards [hsub_le] with ω hω
    dsimp only [S_past] at hω ⊢
    rw [div_le_iff₀ hγt, mul_comm] at hω
    linarith
  · have hsum_aem : AEMeasurable
        (fun ω ↦ S_past ω + γ ^ t * familyEssInf P ℱ_R ω) P :=
      (@Measurable.aemeasurable _ _ mΩ _ _ _ hS_meas).add
        ((measurable_familyEssInf P ℱ_R).aemeasurable.const_mul (γ ^ t))
    refine ae_le_familyEssInf hℱ_V_ne hℱ_V_meas hℱ_V_bdd hsum_aem ?_
    rintro _ ⟨a, rfl⟩
    have hce := condExp_value_eq_pastCost_add_residualValue hm ht hγ X u c V
      hc_lag hX hc_meas hc_int a (hV_int a)
    have hle := familyEssInf_ae_le hℱ_R_meas hℱ_R_bdd ⟨a, rfl⟩
    filter_upwards [hle, hce] with ω hleω hceω
    rw [hceω]
    gcongr

/-- Additive Bellman inequality (Eq. (5.3)) via conditional expectations
`P[· | m]` and `familyEssInf` over an arbitrary (possibly uncountable) nonempty action space $A$,
for any $\gamma \ne 0$ with $\gamma^t > 0$ (in particular all $\gamma > 0$, or $\gamma < 0$ at
even stages $t$). -/
theorem additiveBellman_le_of_le_condExp_familyEssInf {Ω S A : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    [MeasurableSpace S] [Nonempty A] {T ℓ t : ℕ} (ht : t < T)
    {γ : ℝ} (hγ : γ ≠ 0) (hγt : 0 < γ ^ t) (X : Ω → Fin (T + 1) → S) (u : Fin T → A)
    (c : Fin T → (Fin (T + 1) → S) → (Fin T → A) → ℝ)
    (V : ℕ → (Fin (T + 1) → S) → (Fin T → A) → ℝ)
    (hc_lag : HasLagDependence ℓ c)
    (hX : ∀ j : Fin (T + 1), j.1 ≤ t → Measurable[m] (fun ω ↦ X ω j))
    (hc_meas : ∀ i : Fin T, i.1 < t → Measurable (fun x ↦ c i x u))
    (hc_int : ∀ i : Fin T, i.1 < t → Integrable (fun ω ↦ c i (X ω) u) P)
    (hV_int : ∀ a : A, Integrable (fun ω ↦ V (t + 1) (X ω) (Function.update u ⟨t, ht⟩ a)) P)
    (hbdd : ∃ L : Ω → ℝ, AEMeasurable L P ∧ ∀ a : A,
      L ≤ᵐ[P] P[fun ω' ↦ c ⟨t, ht⟩ (X ω') (Function.update u ⟨t, ht⟩ a) +
        γ * residualValue γ c V (t + 1) (X ω') (Function.update u ⟨t, ht⟩ a) | m])
    (hBellman :
      familyEssInf P {Z : Ω → ℝ | ∃ a : A,
        Z = P[fun ω' ↦ V (t + 1) (X ω') (Function.update u ⟨t, ht⟩ a) | m]} ≤ᵐ[P]
        fun ω ↦ V t (X ω) u) :
    familyEssInf P {Z : Ω → ℝ | ∃ a : A,
      Z = P[fun ω' ↦ c ⟨t, ht⟩ (X ω') (Function.update u ⟨t, ht⟩ a) +
        γ * residualValue γ c V (t + 1) (X ω') (Function.update u ⟨t, ht⟩ a) | m]} ≤ᵐ[P]
      fun ω ↦ residualValue γ c V t (X ω) u := by
  have hcongr := condExp_familyEssInf_value_eq_pastCost_add_residualValue hm ht hγ hγt X u c V
    hc_lag hX hc_meas hc_int hV_int hbdd
  filter_upwards [hcongr, hBellman] with ω hω_eq hω_le
  rw [hω_eq] at hω_le
  rw [residualValue_def, le_div_iff₀ hγt, mul_comm]
  linarith

/-- Additive Bellman equality (Eq. (5.3) with equality) via conditional
expectations `P[· | m]` and `familyEssInf` over an arbitrary (possibly uncountable) nonempty
action space $A$, for any $\gamma \ne 0$ with $\gamma^t > 0$. -/
theorem additiveBellman_eq_of_eq_condExp_familyEssInf {Ω S A : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    [MeasurableSpace S] [Nonempty A] {T ℓ t : ℕ} (ht : t < T)
    {γ : ℝ} (hγ : γ ≠ 0) (hγt : 0 < γ ^ t) (X : Ω → Fin (T + 1) → S) (u : Fin T → A)
    (c : Fin T → (Fin (T + 1) → S) → (Fin T → A) → ℝ)
    (V : ℕ → (Fin (T + 1) → S) → (Fin T → A) → ℝ)
    (hc_lag : HasLagDependence ℓ c)
    (hX : ∀ j : Fin (T + 1), j.1 ≤ t → Measurable[m] (fun ω ↦ X ω j))
    (hc_meas : ∀ i : Fin T, i.1 < t → Measurable (fun x ↦ c i x u))
    (hc_int : ∀ i : Fin T, i.1 < t → Integrable (fun ω ↦ c i (X ω) u) P)
    (hV_int : ∀ a : A, Integrable (fun ω ↦ V (t + 1) (X ω) (Function.update u ⟨t, ht⟩ a)) P)
    (hbdd : ∃ L : Ω → ℝ, AEMeasurable L P ∧ ∀ a : A,
      L ≤ᵐ[P] P[fun ω' ↦ c ⟨t, ht⟩ (X ω') (Function.update u ⟨t, ht⟩ a) +
        γ * residualValue γ c V (t + 1) (X ω') (Function.update u ⟨t, ht⟩ a) | m])
    (hBellman : (fun ω ↦ V t (X ω) u) =ᵐ[P]
      familyEssInf P {Z : Ω → ℝ | ∃ a : A,
        Z = P[fun ω' ↦ V (t + 1) (X ω') (Function.update u ⟨t, ht⟩ a) | m]}) :
    (fun ω ↦ residualValue γ c V t (X ω) u) =ᵐ[P]
      familyEssInf P {Z : Ω → ℝ | ∃ a : A,
        Z = P[fun ω' ↦ c ⟨t, ht⟩ (X ω') (Function.update u ⟨t, ht⟩ a) +
          γ * residualValue γ c V (t + 1) (X ω') (Function.update u ⟨t, ht⟩ a) | m]} := by
  have hcongr := condExp_familyEssInf_value_eq_pastCost_add_residualValue hm ht hγ hγt X u c V
    hc_lag hX hc_meas hc_int hV_int hbdd
  filter_upwards [hcongr, hBellman] with ω hω_eq hω_eqV
  rw [residualValue_def, hω_eqV, hω_eq, add_sub_cancel_left, mul_comm,
    mul_div_cancel_right₀ _ hγt.ne']

private lemma condExp_iInf_value_eq_pastCost_add_residualValue {Ω S A : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {m : MeasurableSpace Ω}
    (hm : m ≤ mΩ) [MeasurableSpace S] [Countable A] [Nonempty A] {T ℓ t : ℕ} (ht : t < T)
    {γ : ℝ} (hγ : γ ≠ 0) (hγt : 0 < γ ^ t) (X : Ω → Fin (T + 1) → S) (u : Fin T → A)
    (c : Fin T → (Fin (T + 1) → S) → (Fin T → A) → ℝ)
    (V : ℕ → (Fin (T + 1) → S) → (Fin T → A) → ℝ)
    (hc_lag : HasLagDependence ℓ c)
    (hX : ∀ j : Fin (T + 1), j.1 ≤ t → Measurable[m] (fun ω ↦ X ω j))
    (hc_meas : ∀ i : Fin T, i.1 < t → Measurable (fun x ↦ c i x u))
    (hc_int : ∀ i : Fin T, i.1 < t → Integrable (fun ω ↦ c i (X ω) u) P)
    (hV_int : ∀ a : A, Integrable (fun ω ↦ V (t + 1) (X ω) (Function.update u ⟨t, ht⟩ a)) P)
    (hbdd : ∀ᵐ ω ∂P, BddBelow (Set.range fun a : A ↦
      P[fun ω' ↦ c ⟨t, ht⟩ (X ω') (Function.update u ⟨t, ht⟩ a) +
        γ * residualValue γ c V (t + 1) (X ω') (Function.update u ⟨t, ht⟩ a) | m] ω)) :
    ∀ᵐ ω ∂P,
      (⨅ a : A, P[fun ω' ↦ V (t + 1) (X ω') (Function.update u ⟨t, ht⟩ a) | m] ω) =
        (∑ i : Fin T with i.1 < t, γ ^ i.1 * c i (X ω) u) +
          γ ^ t * ⨅ a : A, P[fun ω' ↦ c ⟨t, ht⟩ (X ω') (Function.update u ⟨t, ht⟩ a) +
            γ * residualValue γ c V (t + 1) (X ω') (Function.update u ⟨t, ht⟩ a) | m] ω := by
  have hae_all : ∀ᵐ ω ∂P, ∀ a : A,
      P[fun ω' ↦ V (t + 1) (X ω') (Function.update u ⟨t, ht⟩ a) | m] ω =
        (∑ i : Fin T with i.1 < t, γ ^ i.1 * c i (X ω) u) +
          γ ^ t * P[fun ω' ↦ c ⟨t, ht⟩ (X ω') (Function.update u ⟨t, ht⟩ a) +
            γ * residualValue γ c V (t + 1) (X ω') (Function.update u ⟨t, ht⟩ a) | m] ω :=
    ae_all_iff.mpr fun a ↦ condExp_value_eq_pastCost_add_residualValue hm ht hγ X u c V
      hc_lag hX hc_meas hc_int a (hV_int a)
  filter_upwards [hae_all, hbdd] with ω hω_eq hω_bdd
  have hcongr :
      (⨅ a : A, P[fun ω' ↦ V (t + 1) (X ω') (Function.update u ⟨t, ht⟩ a) | m] ω) =
        ⨅ a : A, ((∑ i : Fin T with i.1 < t, γ ^ i.1 * c i (X ω) u) +
          γ ^ t * P[fun ω' ↦ c ⟨t, ht⟩ (X ω') (Function.update u ⟨t, ht⟩ a) +
            γ * residualValue γ c V (t + 1) (X ω') (Function.update u ⟨t, ht⟩ a) | m] ω) := by
    congr 1; ext a; exact hω_eq a
  rw [hcongr]
  have hbdd_mul : BddBelow (Set.range fun a : A ↦
      γ ^ t * P[fun ω' ↦ c ⟨t, ht⟩ (X ω') (Function.update u ⟨t, ht⟩ a) +
        γ * residualValue γ c V (t + 1) (X ω') (Function.update u ⟨t, ht⟩ a) | m] ω) := by
    obtain ⟨M, hM⟩ := hω_bdd
    refine ⟨γ ^ t * M, ?_⟩
    rintro _ ⟨a, rfl⟩
    exact mul_le_mul_of_nonneg_left (hM ⟨a, rfl⟩) hγt.le
  rw [← real_const_add_ciInf hbdd_mul, Real.mul_iInf_of_nonneg hγt.le]

/-- Additive Bellman inequality (Eq. (5.3)) with pointwise infimum over
Mathlib conditional expectations `P[· | m]` for a countable nonempty action space $A$,
$\gamma \ne 0$, and $\gamma^t > 0$ (covering all $\gamma > 0$ and $\gamma < 0$ at even $t$). -/
theorem additiveBellman_le_of_le_condExp {Ω S A : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    [MeasurableSpace S] [Countable A] [Nonempty A] {T ℓ t : ℕ} (ht : t < T)
    {γ : ℝ} (hγ : γ ≠ 0) (hγt : 0 < γ ^ t) (X : Ω → Fin (T + 1) → S) (u : Fin T → A)
    (c : Fin T → (Fin (T + 1) → S) → (Fin T → A) → ℝ)
    (V : ℕ → (Fin (T + 1) → S) → (Fin T → A) → ℝ)
    (hc_lag : HasLagDependence ℓ c)
    (hX : ∀ j : Fin (T + 1), j.1 ≤ t → Measurable[m] (fun ω ↦ X ω j))
    (hc_meas : ∀ i : Fin T, i.1 < t → Measurable (fun x ↦ c i x u))
    (hc_int : ∀ i : Fin T, i.1 < t → Integrable (fun ω ↦ c i (X ω) u) P)
    (hV_int : ∀ a : A, Integrable (fun ω ↦ V (t + 1) (X ω) (Function.update u ⟨t, ht⟩ a)) P)
    (hbdd : ∀ᵐ ω ∂P, BddBelow (Set.range fun a : A ↦
      P[fun ω' ↦ c ⟨t, ht⟩ (X ω') (Function.update u ⟨t, ht⟩ a) +
        γ * residualValue γ c V (t + 1) (X ω') (Function.update u ⟨t, ht⟩ a) | m] ω))
    (hBellman : ∀ᵐ ω ∂P,
      (⨅ a : A, P[fun ω' ↦ V (t + 1) (X ω') (Function.update u ⟨t, ht⟩ a) | m] ω) ≤
        V t (X ω) u) :
    ∀ᵐ ω ∂P,
      (⨅ a : A, P[fun ω' ↦ c ⟨t, ht⟩ (X ω') (Function.update u ⟨t, ht⟩ a) +
        γ * residualValue γ c V (t + 1) (X ω') (Function.update u ⟨t, ht⟩ a) | m] ω) ≤
          residualValue γ c V t (X ω) u := by
  have hcongr := condExp_iInf_value_eq_pastCost_add_residualValue hm ht hγ hγt X u c V
    hc_lag hX hc_meas hc_int hV_int hbdd
  filter_upwards [hcongr, hBellman] with ω hω_eq hω_le
  rw [hω_eq] at hω_le
  rw [residualValue_def, le_div_iff₀ hγt, mul_comm]
  linarith

/-- Additive Bellman equality (Eq. (5.3) with equality) via pointwise infimum
over Mathlib conditional expectations `P[· | m]` for a countable nonempty action space $A$ when
$\gamma \ne 0$ and $\gamma^t > 0$. -/
theorem additiveBellman_eq_of_eq_condExp {Ω S A : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    [MeasurableSpace S] [Countable A] [Nonempty A] {T ℓ t : ℕ} (ht : t < T)
    {γ : ℝ} (hγ : γ ≠ 0) (hγt : 0 < γ ^ t) (X : Ω → Fin (T + 1) → S) (u : Fin T → A)
    (c : Fin T → (Fin (T + 1) → S) → (Fin T → A) → ℝ)
    (V : ℕ → (Fin (T + 1) → S) → (Fin T → A) → ℝ)
    (hc_lag : HasLagDependence ℓ c)
    (hX : ∀ j : Fin (T + 1), j.1 ≤ t → Measurable[m] (fun ω ↦ X ω j))
    (hc_meas : ∀ i : Fin T, i.1 < t → Measurable (fun x ↦ c i x u))
    (hc_int : ∀ i : Fin T, i.1 < t → Integrable (fun ω ↦ c i (X ω) u) P)
    (hV_int : ∀ a : A, Integrable (fun ω ↦ V (t + 1) (X ω) (Function.update u ⟨t, ht⟩ a)) P)
    (hbdd : ∀ᵐ ω ∂P, BddBelow (Set.range fun a : A ↦
      P[fun ω' ↦ c ⟨t, ht⟩ (X ω') (Function.update u ⟨t, ht⟩ a) +
        γ * residualValue γ c V (t + 1) (X ω') (Function.update u ⟨t, ht⟩ a) | m] ω))
    (hBellman : ∀ᵐ ω ∂P,
      V t (X ω) u =
        ⨅ a : A, P[fun ω' ↦ V (t + 1) (X ω') (Function.update u ⟨t, ht⟩ a) | m] ω) :
    ∀ᵐ ω ∂P,
      residualValue γ c V t (X ω) u =
        ⨅ a : A, P[fun ω' ↦ c ⟨t, ht⟩ (X ω') (Function.update u ⟨t, ht⟩ a) +
          γ * residualValue γ c V (t + 1) (X ω') (Function.update u ⟨t, ht⟩ a) | m] ω := by
  have hcongr := condExp_iInf_value_eq_pastCost_add_residualValue hm ht hγ hγt X u c V
    hc_lag hX hc_meas hc_int hV_int hbdd
  filter_upwards [hcongr, hBellman] with ω hω_eq hω_eqV
  rw [residualValue_def, hω_eqV, hω_eq, add_sub_cancel_left, mul_comm,
    mul_div_cancel_right₀ _ hγt.ne']

private lemma measure_inf_value_eq_pastCost_add_residualValue {S A : Type*} [MeasurableSpace S]
    [Nonempty A] {T ℓ t : ℕ} (ht : t < T) {γ : ℝ} (hγ : γ ≠ 0) (hγt : 0 < γ ^ t)
    (μ : Measure S) [IsProbabilityMeasure μ]
    (x : Fin (T + 1) → S) (u : Fin T → A)
    (c : Fin T → (Fin (T + 1) → S) → (Fin T → A) → ℝ)
    (V : ℕ → (Fin (T + 1) → S) → (Fin T → A) → ℝ)
    (hc_lag : HasLagDependence ℓ c)
    (hV_int : ∀ a : A, Integrable (fun y : S ↦
      V (t + 1) (Function.update x ⟨t + 1, Nat.succ_lt_succ ht⟩ y)
        (Function.update u ⟨t, ht⟩ a)) μ)
    (hbdd : BddBelow (Set.range fun a : A ↦
      ∫ y : S, (c ⟨t, ht⟩ (Function.update x ⟨t + 1, Nat.succ_lt_succ ht⟩ y)
          (Function.update u ⟨t, ht⟩ a) +
        γ * residualValue γ c V (t + 1)
          (Function.update x ⟨t + 1, Nat.succ_lt_succ ht⟩ y)
          (Function.update u ⟨t, ht⟩ a)) ∂μ)) :
    (⨅ a : A, ∫ y : S, V (t + 1)
      (Function.update x ⟨t + 1, Nat.succ_lt_succ ht⟩ y)
      (Function.update u ⟨t, ht⟩ a) ∂μ) =
      (∑ i : Fin T with i.1 < t, γ ^ i.1 * c i x u) +
        γ ^ t * ⨅ a : A, ∫ y : S, (c ⟨t, ht⟩
            (Function.update x ⟨t + 1, Nat.succ_lt_succ ht⟩ y)
            (Function.update u ⟨t, ht⟩ a) +
          γ * residualValue γ c V (t + 1)
            (Function.update x ⟨t + 1, Nat.succ_lt_succ ht⟩ y)
            (Function.update u ⟨t, ht⟩ a)) ∂μ := by
  let S_past : ℝ := ∑ i : Fin T with i.1 < t, γ ^ i.1 * c i x u
  let x' : S → Fin (T + 1) → S := Function.update x ⟨t + 1, Nat.succ_lt_succ ht⟩
  let u' : A → Fin T → A := Function.update u ⟨t, ht⟩
  have hint_eq : ∀ a : A, (∫ y : S, V (t + 1) (x' y) (u' a) ∂μ) = S_past +
      γ ^ t * ∫ y : S, (c ⟨t, ht⟩ (x' y) (u' a) + γ * residualValue γ c V (t + 1) (x' y) (u' a))
        ∂μ := fun a ↦ by
    have hpt : (fun y : S ↦ V (t + 1) (x' y) (u' a)) = fun y : S ↦ S_past + γ ^ t *
        (c ⟨t, ht⟩ (x' y) (u' a) + γ * residualValue γ c V (t + 1) (x' y) (u' a)) := by
      ext y
      have hsplit := value_eq_pastCost_add_pow_mul_residualValue hγ c V ht (x' y) (u' a)
      have hpast : (∑ i : Fin T with i.1 < t, γ ^ i.1 * c i (x' y) (u' a)) = S_past := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hci := hc_lag.eq_of_prefix_eq (Finset.mem_filter.mp hi).2
          (x₁ := x' y) (x₂ := x) (u₁ := u' a) (u₂ := u)
          (fun j _ ↦ Function.update_of_ne
            (fun h ↦ by have : j.1 = t + 1 := congrArg Fin.val h; omega) y x)
          (fun j hj ↦ Function.update_of_ne
            (fun h ↦ by have : j.1 = t := congrArg Fin.val h; omega) a u)
        rw [hci]
      rw [hpast] at hsplit; exact hsplit
    have hR_eq : (fun y : S ↦ c ⟨t, ht⟩ (x' y) (u' a) +
        γ * residualValue γ c V (t + 1) (x' y) (u' a)) =
        fun y : S ↦ (γ ^ t)⁻¹ * (V (t + 1) (x' y) (u' a) - S_past) := by
      ext y; have hω := congrFun hpt y; field_simp [hγt.ne']; linarith
    have hR_int : Integrable (fun y : S ↦ c ⟨t, ht⟩ (x' y) (u' a) +
        γ * residualValue γ c V (t + 1) (x' y) (u' a)) μ := by
      rw [hR_eq]; exact ((hV_int a).sub (integrable_const S_past)).const_mul (γ ^ t)⁻¹
    rw [hpt, integral_add (integrable_const S_past) (hR_int.const_mul (γ ^ t)),
      integral_const, probReal_univ, one_smul, integral_const_mul]
  have h1 : (⨅ a : A, ∫ y : S, V (t + 1) (x' y) (u' a) ∂μ) = ⨅ a : A, (S_past + γ ^ t *
      ∫ y : S, (c ⟨t, ht⟩ (x' y) (u' a) + γ * residualValue γ c V (t + 1) (x' y) (u' a)) ∂μ) := by
    congr 1; ext a; exact hint_eq a
  rw [h1]
  have hbdd_mul : BddBelow (Set.range fun a : A ↦ γ ^ t * ∫ y : S,
      (c ⟨t, ht⟩ (x' y) (u' a) + γ * residualValue γ c V (t + 1) (x' y) (u' a)) ∂μ) := by
    obtain ⟨M, hM⟩ := hbdd
    exact ⟨γ ^ t * M, by
      rintro _ ⟨a, rfl⟩
      exact mul_le_mul_of_nonneg_left (hM ⟨a, rfl⟩) hγt.le⟩
  rw [← real_const_add_ciInf hbdd_mul, Real.mul_iInf_of_nonneg hγt.le]

/-- Pathwise / regular conditional probability form of the additive Bellman inequality (Eq. (5.3))
for an arbitrary (possibly uncountable) nonempty action space $A$ and any $\gamma \ne 0$ with
$\gamma^t > 0$: integrating over $X_{t+1}$ against a conditional probability measure $\mu$ given the
realized history $x_{:t}$ and past decisions $u_{:t-1}$. -/
theorem additiveBellman_le_of_le_measure {S A : Type*} [MeasurableSpace S]
    [Nonempty A] {T ℓ t : ℕ} (ht : t < T) {γ : ℝ} (hγ : γ ≠ 0) (hγt : 0 < γ ^ t)
    (μ : Measure S) [IsProbabilityMeasure μ] (x : Fin (T + 1) → S) (u : Fin T → A)
    (c : Fin T → (Fin (T + 1) → S) → (Fin T → A) → ℝ)
    (V : ℕ → (Fin (T + 1) → S) → (Fin T → A) → ℝ) (hc_lag : HasLagDependence ℓ c)
    (hV_int : ∀ a : A, Integrable (fun y : S ↦
      V (t + 1) (Function.update x ⟨t + 1, Nat.succ_lt_succ ht⟩ y)
        (Function.update u ⟨t, ht⟩ a)) μ)
    (hbdd : BddBelow (Set.range fun a : A ↦ ∫ y : S,
      (c ⟨t, ht⟩ (Function.update x ⟨t + 1, Nat.succ_lt_succ ht⟩ y) (Function.update u ⟨t, ht⟩ a) +
        γ * residualValue γ c V (t + 1) (Function.update x ⟨t + 1, Nat.succ_lt_succ ht⟩ y)
          (Function.update u ⟨t, ht⟩ a)) ∂μ))
    (hBellman : (⨅ a : A, ∫ y : S, V (t + 1)
      (Function.update x ⟨t + 1, Nat.succ_lt_succ ht⟩ y) (Function.update u ⟨t, ht⟩ a) ∂μ) ≤
        V t x u) :
    (⨅ a : A, ∫ y : S, (c ⟨t, ht⟩ (Function.update x ⟨t + 1, Nat.succ_lt_succ ht⟩ y)
        (Function.update u ⟨t, ht⟩ a) +
      γ * residualValue γ c V (t + 1) (Function.update x ⟨t + 1, Nat.succ_lt_succ ht⟩ y)
        (Function.update u ⟨t, ht⟩ a)) ∂μ) ≤ residualValue γ c V t x u := by
  have hcongr := measure_inf_value_eq_pastCost_add_residualValue ht hγ hγt μ x u c V hc_lag
    hV_int hbdd
  rw [hcongr] at hBellman
  rw [residualValue_def, le_div_iff₀ hγt, mul_comm]
  linarith

/-- Pathwise / regular conditional probability equality form of Eq. (5.3) (Eq. (5.3)) for an
arbitrary nonempty action space $A$ and any $\gamma \ne 0$ with $\gamma^t > 0$. -/
theorem additiveBellman_eq_of_eq_measure {S A : Type*} [MeasurableSpace S]
    [Nonempty A] {T ℓ t : ℕ} (ht : t < T) {γ : ℝ} (hγ : γ ≠ 0) (hγt : 0 < γ ^ t)
    (μ : Measure S) [IsProbabilityMeasure μ] (x : Fin (T + 1) → S) (u : Fin T → A)
    (c : Fin T → (Fin (T + 1) → S) → (Fin T → A) → ℝ)
    (V : ℕ → (Fin (T + 1) → S) → (Fin T → A) → ℝ) (hc_lag : HasLagDependence ℓ c)
    (hV_int : ∀ a : A, Integrable (fun y : S ↦
      V (t + 1) (Function.update x ⟨t + 1, Nat.succ_lt_succ ht⟩ y)
        (Function.update u ⟨t, ht⟩ a)) μ)
    (hbdd : BddBelow (Set.range fun a : A ↦ ∫ y : S,
      (c ⟨t, ht⟩ (Function.update x ⟨t + 1, Nat.succ_lt_succ ht⟩ y) (Function.update u ⟨t, ht⟩ a) +
        γ * residualValue γ c V (t + 1) (Function.update x ⟨t + 1, Nat.succ_lt_succ ht⟩ y)
          (Function.update u ⟨t, ht⟩ a)) ∂μ))
    (hBellman : V t x u = ⨅ a : A, ∫ y : S, V (t + 1)
      (Function.update x ⟨t + 1, Nat.succ_lt_succ ht⟩ y) (Function.update u ⟨t, ht⟩ a) ∂μ) :
    residualValue γ c V t x u = ⨅ a : A, ∫ y : S,
      (c ⟨t, ht⟩ (Function.update x ⟨t + 1, Nat.succ_lt_succ ht⟩ y) (Function.update u ⟨t, ht⟩ a) +
        γ * residualValue γ c V (t + 1) (Function.update x ⟨t + 1, Nat.succ_lt_succ ht⟩ y)
          (Function.update u ⟨t, ht⟩ a)) ∂μ := by
  have hcongr := measure_inf_value_eq_pastCost_add_residualValue ht hγ hγt μ x u c V hc_lag
    hV_int hbdd
  rw [residualValue_def, hBellman, hcongr, add_sub_cancel_left, mul_comm,
    mul_div_cancel_right₀ _ hγt.ne']

/-- Sharpness counterexample for negative discount factor $\gamma \in (-1, 0)$ at odd stage
$t = 1$ in Eq. (5.3) (Eq. (5.3), inequality): with $T = 2$, $t = 1$, $\gamma = -1/2$,
$c \equiv 0$, $V_1 \equiv 2$, and $V_2 \equiv 1$, we have $\inf_a \mathbb{E}[V_2] = 1 \le 2 = V_1$,
yet $\inf_a \mathbb{E}[c_1 + \gamma \tilde{V}_2] = -2 > -4 = \tilde{V}_1$. -/
theorem not_additiveBellman_le_of_neg_gamma :
    let T : ℕ := 2
    let t : ℕ := 1
    let ht : t < T := by omega
    let γ : ℝ := -1 / 2
    let μ : Measure Unit := Measure.dirac ()
    let x : Fin (T + 1) → Unit := fun _ ↦ ()
    let u : Fin T → Bool := fun _ ↦ false
    let c : Fin T → (Fin (T + 1) → Unit) → (Fin T → Bool) → ℝ := fun _ _ _ ↦ 0
    let V : ℕ → (Fin (T + 1) → Unit) → (Fin T → Bool) → ℝ := fun s _ _ ↦ if s = 1 then 2 else 1
    γ ∈ Set.Ioo (-1 : ℝ) 1 ∧ HasLagDependence 0 c ∧
      (⨅ a : Bool, ∫ y : Unit, V (t + 1) (Function.update x ⟨t + 1, Nat.succ_lt_succ ht⟩ y)
        (Function.update u ⟨t, ht⟩ a) ∂μ) ≤ V t x u ∧
      ¬ (⨅ a : Bool, ∫ y : Unit, (c ⟨t, ht⟩ (Function.update x ⟨t + 1, Nat.succ_lt_succ ht⟩ y)
          (Function.update u ⟨t, ht⟩ a) +
        γ * residualValue γ c V (t + 1) (Function.update x ⟨t + 1, Nat.succ_lt_succ ht⟩ y)
          (Function.update u ⟨t, ht⟩ a)) ∂μ) ≤ residualValue γ c V t x u := by
  intro T t ht γ μ x u c V
  refine ⟨⟨by norm_num, by norm_num⟩, fun _ _ _ _ _ _ _ ↦ rfl, ?_, ?_⟩
  · have h1 : (⨅ a : Bool, ∫ y : Unit, V (t + 1)
        (Function.update x ⟨t + 1, Nat.succ_lt_succ ht⟩ y)
        (Function.update u ⟨t, ht⟩ a) ∂μ) = 1 := by
      simp [V, μ, t]
    have h2 : V t x u = 2 := by simp [V, t]
    linarith
  · have hres1 : residualValue γ c V t x u = -4 := by
      simp only [residualValue_def, V, c, t, γ]
      norm_num
    have hres2 : ∀ x' u', residualValue γ c V (t + 1) x' u' = 4 := by
      intro x' u'
      simp only [residualValue_def, V, c, t, γ]
      norm_num
    have hinf : (⨅ a : Bool, ∫ y : Unit,
        (c ⟨t, ht⟩ (Function.update x ⟨t + 1, Nat.succ_lt_succ ht⟩ y)
          (Function.update u ⟨t, ht⟩ a) +
        γ * residualValue γ c V (t + 1) (Function.update x ⟨t + 1, Nat.succ_lt_succ ht⟩ y)
          (Function.update u ⟨t, ht⟩ a)) ∂μ) = -2 := by
      simp_rw [hres2]
      simp [c, γ, μ]
      norm_num
    rw [hinf, hres1]
    norm_num

/-- Sharpness counterexample for negative discount factor $\gamma \in (-1, 0)$ at odd stage
$t = 1$ in Eq. (5.3) (Eq. (5.3), equality): with $T = 2$, $t = 1$, $\gamma = -1/2$, $c \equiv
0$, $V_1 \equiv -1$, and $V_2(x, u) = \text{if } u_1 \text{ then } 1 \text{ else } -1$, we have
$V_1 = \inf_a \mathbb{E}[V_2] = -1$, yet
$\tilde{V}_1 = 2 \ne -2 = \inf_a \mathbb{E}[c_1 + \gamma \tilde{V}_2]$. -/
theorem not_additiveBellman_eq_of_neg_gamma :
    let T : ℕ := 2
    let t : ℕ := 1
    let ht : t < T := by omega
    let γ : ℝ := -1 / 2
    let μ : Measure Unit := Measure.dirac ()
    let x : Fin (T + 1) → Unit := fun _ ↦ ()
    let u : Fin T → Bool := fun _ ↦ false
    let c : Fin T → (Fin (T + 1) → Unit) → (Fin T → Bool) → ℝ := fun _ _ _ ↦ 0
    let V : ℕ → (Fin (T + 1) → Unit) → (Fin T → Bool) → ℝ := fun s _ u' ↦
      if s = 1 then -1 else if u' ⟨1, by omega⟩ then 1 else -1
    γ ∈ Set.Ioo (-1 : ℝ) 1 ∧ HasLagDependence 0 c ∧
      V t x u = (⨅ a : Bool, ∫ y : Unit, V (t + 1)
        (Function.update x ⟨t + 1, Nat.succ_lt_succ ht⟩ y)
        (Function.update u ⟨t, ht⟩ a) ∂μ) ∧
      residualValue γ c V t x u ≠ (⨅ a : Bool, ∫ y : Unit,
        (c ⟨t, ht⟩ (Function.update x ⟨t + 1, Nat.succ_lt_succ ht⟩ y)
          (Function.update u ⟨t, ht⟩ a) +
        γ * residualValue γ c V (t + 1) (Function.update x ⟨t + 1, Nat.succ_lt_succ ht⟩ y)
          (Function.update u ⟨t, ht⟩ a)) ∂μ) := by
  intro T t ht γ μ x u c V
  refine ⟨⟨by norm_num, by norm_num⟩, fun _ _ _ _ _ _ _ ↦ rfl, ?_, ?_⟩
  · have hV1 : V t x u = -1 := by simp [V, t]
    have hint : ∀ a : Bool, (∫ y : Unit, V (t + 1)
        (Function.update x ⟨t + 1, Nat.succ_lt_succ ht⟩ y)
        (Function.update u ⟨t, ht⟩ a) ∂μ) = if a then 1 else -1 := fun a ↦ by
      simp [V, μ, t]
    have hinf : (⨅ a : Bool, ∫ y : Unit, V (t + 1)
        (Function.update x ⟨t + 1, Nat.succ_lt_succ ht⟩ y)
        (Function.update u ⟨t, ht⟩ a) ∂μ) = -1 := by
      simp_rw [hint]
      refine le_antisymm ?_ (le_ciInf fun a ↦ by cases a <;> norm_num)
      exact (ciInf_le (Set.Finite.bddBelow (Set.finite_range _)) false).trans_eq (by norm_num)
    rw [hV1, hinf]
  · have hres1 : residualValue γ c V t x u = 2 := by
      simp only [residualValue_def, V, c, t, γ]
      norm_num
    have hres2 : ∀ x' a, residualValue γ c V (t + 1) x' (Function.update u ⟨t, ht⟩ a) =
        if a then 4 else -4 := by
      intro x' a
      simp only [residualValue_def, V, c, t, γ]
      cases a <;> simp <;> norm_num
    have hint : ∀ a : Bool, (∫ y : Unit,
        (c ⟨t, ht⟩ (Function.update x ⟨t + 1, Nat.succ_lt_succ ht⟩ y)
          (Function.update u ⟨t, ht⟩ a) +
        γ * residualValue γ c V (t + 1) (Function.update x ⟨t + 1, Nat.succ_lt_succ ht⟩ y)
          (Function.update u ⟨t, ht⟩ a)) ∂μ) = if a then -2 else 2 := fun a ↦ by
      simp_rw [hres2 _ a]
      cases a <;> simp [c, γ, μ] <;> norm_num
    have hinf : (⨅ a : Bool, ∫ y : Unit,
        (c ⟨t, ht⟩ (Function.update x ⟨t + 1, Nat.succ_lt_succ ht⟩ y)
          (Function.update u ⟨t, ht⟩ a) +
        γ * residualValue γ c V (t + 1) (Function.update x ⟨t + 1, Nat.succ_lt_succ ht⟩ y)
          (Function.update u ⟨t, ht⟩ a)) ∂μ) = -2 := by
      simp_rw [hint]
      refine le_antisymm ?_ (le_ciInf fun a ↦ by cases a <;> norm_num)
      exact (ciInf_le (Set.Finite.bddBelow (Set.finite_range _)) true).trans_eq (by norm_num)
    rw [hres1, hinf]
    norm_num

end LagAdditive

section FiniteHorizonMDP

/-! ### Section 5.2: Markov Decision Processes (lag $\ell = 1$, Eqs. (5.4)–(5.5), Remark 5.1)
-/

/-- Finite-horizon MDP additive objective $v(x, u) = \sum_{t=0}^{T-1} \gamma^t
c_t(x_t, x_{t+1}, u_t)$ (Eq. (5.4) / `eq:51-2`). -/
def mdpAdditiveObjective {T : ℕ} {S A : Type*} (γ : ℝ)
    (c : Fin T → S → S → A → ℝ) (x : Fin (T + 1) → S) (u : Fin T → A) : ℝ :=
  ∑ t : Fin T, γ ^ t.1 * c t (x t.castSucc) (x t.succ) (u t)

/-- `mdpAdditiveObjective` is an instance of `additiveObjective` with stage costs depending only
on $(x_t, x_{t+1}, u_t)$. -/
theorem mdpAdditiveObjective_eq_additiveObjective {T : ℕ} {S A : Type*} (γ : ℝ)
    (c : Fin T → S → S → A → ℝ) (x : Fin (T + 1) → S) (u : Fin T → A) :
    mdpAdditiveObjective γ c x u =
      additiveObjective γ (fun t x' u' ↦ c t (x' t.castSucc) (x' t.succ) (u' t)) x u :=
  by rfl

/-- The MDP stage cost $(t, x, u) \mapsto c_t(x_t, x_{t+1}, u_t)$ has lag $\ell = 1$. -/
theorem hasLagDependence_mdpCost {T : ℕ} {S A : Type*} (c : Fin T → S → S → A → ℝ) :
    HasLagDependence 1 (fun t (x : Fin (T + 1) → S) (u : Fin T → A) ↦
      c t (x t.castSucc) (x t.succ) (u t)) := by
  intro t x₁ x₂ u₁ u₂ hx hu
  have hx₀ : x₁ t.castSucc = x₂ t.castSucc :=
    hx t.castSucc (by simp) (by simp)
  have hx₁ : x₁ t.succ = x₂ t.succ :=
    hx t.succ (by simp) (by simp)
  have hu₀ : u₁ t = u₂ t :=
    hu t (by simp) (by simp)
  dsimp only
  rw [hx₀, hx₁, hu₀]

/-- Backward-induction MDP Bellman value function $\tilde{V}_t(x)$ over state-only Markov
transition kernels $\kappa : \mathrm{Fin}\,T \to \mathrm{Kernel}\,\mathbb{R}\,\mathbb{R}$ with
terminal cost $g$ at stage $T$. -/
noncomputable def mdpBackwardValue {T : ℕ} {A : Type*} (γ : ℝ)
    (c : Fin T → ℝ → ℝ → A → ℝ) (κ : Fin T → Kernel ℝ ℝ) (g : ℝ → ℝ)
    (t : ℕ) (x : ℝ) : ℝ :=
  if ht : t < T then
    ⨅ a : A, ∫ y, (c ⟨t, ht⟩ x y a + γ * mdpBackwardValue γ c κ g (t + 1) y)
      ∂(κ ⟨t, ht⟩ x)
  else g x
termination_by T - t

/-- At stages $t \ge T$, `mdpBackwardValue` evaluates to the terminal cost $g(x)$. -/
lemma mdpBackwardValue_of_ge {T : ℕ} {A : Type*} (γ : ℝ)
    (c : Fin T → ℝ → ℝ → A → ℝ) (κ : Fin T → Kernel ℝ ℝ) (g : ℝ → ℝ)
    {t : ℕ} (ht : T ≤ t) (x : ℝ) :
    mdpBackwardValue γ c κ g t x = g x := by
  rw [mdpBackwardValue, dite_eq_right (not_lt_of_ge ht)]

/-- Terminal-stage evaluation $\tilde{V}_T(x) = g(x)$ of `mdpBackwardValue`. -/
@[simp, grind =]
lemma mdpBackwardValue_terminal {T : ℕ} {A : Type*} (γ : ℝ)
    (c : Fin T → ℝ → ℝ → A → ℝ) (κ : Fin T → Kernel ℝ ℝ) (g : ℝ → ℝ) (x : ℝ) :
    mdpBackwardValue γ c κ g T x = g x :=
  mdpBackwardValue_of_ge γ c κ g le_rfl x

/-- Backward-induction Bellman recurrence (`eq:51-1`) for `mdpBackwardValue`: at any stage
$t < T$, $\tilde{V}_t(x) = \inf_a \int (c_t(x, y, a) + \gamma \tilde{V}_{t+1}(y))\,
\kappa_t(x, \mathrm{d}y)$. -/
theorem mdpBackwardValue_recurrence {T : ℕ} {A : Type*} (γ : ℝ)
    (c : Fin T → ℝ → ℝ → A → ℝ) (κ : Fin T → Kernel ℝ ℝ) (g : ℝ → ℝ)
    {t : ℕ} (ht : t < T) (x : ℝ) :
    mdpBackwardValue γ c κ g t x =
      ⨅ a : A, ∫ y, (c ⟨t, ht⟩ x y a + γ * mdpBackwardValue γ c κ g (t + 1) y)
        ∂(κ ⟨t, ht⟩ x) := by
  rw [mdpBackwardValue, dite_eq_left ht]

/-- Strong measurability and uniform boundedness of `mdpBackwardValue` across all stages $t$
when $A$ is countable nonempty, every $\kappa_t$ is a Markov kernel, and $c_t, g$ are bounded
and measurable. -/
theorem stronglyMeasurable_and_abs_mdpBackwardValue_le {T : ℕ} {A : Type*}
    [Countable A] [Nonempty A] (γ : ℝ) (c : Fin T → ℝ → ℝ → A → ℝ)
    (κ : Fin T → Kernel ℝ ℝ) [∀ i, IsMarkovKernel (κ i)] (g : ℝ → ℝ)
    (hg_meas : StronglyMeasurable g)
    (hc_meas : ∀ i : Fin T, ∀ a : A, StronglyMeasurable (Function.uncurry fun x y ↦ c i x y a))
    {M M₀ : ℝ} (hM : 0 ≤ M) (hM₀ : 0 ≤ M₀)
    (hc_bdd : ∀ i x y a, |c i x y a| ≤ M) (hg_bdd : ∀ x, |g x| ≤ M₀) :
    ∀ k : ℕ, ∀ t : ℕ, T - t ≤ k →
      StronglyMeasurable (mdpBackwardValue γ c κ g t) ∧
        ∃ B : ℝ, 0 ≤ B ∧ ∀ x : ℝ, |mdpBackwardValue γ c κ g t x| ≤ B := by
  intro k
  induction k with
  | zero =>
    intro t ht
    have htge : T ≤ t := Nat.sub_eq_zero_iff_le.mp (Nat.le_zero.mp ht)
    have hfun : mdpBackwardValue γ c κ g t = g := funext fun x ↦
      mdpBackwardValue_of_ge γ c κ g htge x
    rw [hfun]
    exact ⟨hg_meas, M₀, hM₀, hg_bdd⟩
  | succ k ih =>
    intro t ht
    by_cases hlt : t < T
    · have hsub : T - (t + 1) ≤ k := by omega
      obtain ⟨ih_meas, B, hB₀, ih_bdd⟩ := ih (t + 1) hsub
      let step : A → ℝ → ℝ := fun a x ↦
        ∫ y, (c ⟨t, hlt⟩ x y a + γ * mdpBackwardValue γ c κ g (t + 1) y) ∂(κ ⟨t, hlt⟩ x)
      have hstep_meas : ∀ a : A, StronglyMeasurable (step a) := fun a ↦
        StronglyMeasurable.integral_kernel_prod_right
          ((hc_meas ⟨t, hlt⟩ a).add ((ih_meas.comp_measurable measurable_snd).const_mul γ))
      have hstep_int : ∀ a : A, ∀ x : ℝ, Integrable (fun y : ℝ ↦
          c ⟨t, hlt⟩ x y a + γ * mdpBackwardValue γ c κ g (t + 1) y) (κ ⟨t, hlt⟩ x) := fun a x ↦ by
        have hsm : StronglyMeasurable (fun y : ℝ ↦
            c ⟨t, hlt⟩ x y a + γ * mdpBackwardValue γ c κ g (t + 1) y) :=
          ((hc_meas ⟨t, hlt⟩ a).comp_measurable measurable_prodMk_left).add
            (ih_meas.const_mul γ)
        refine Integrable.mono' (integrable_const (M + |γ| * B)) hsm.aestronglyMeasurable
          (Eventually.of_forall fun y ↦ ?_)
        rw [Real.norm_eq_abs]
        exact (abs_add_le _ _).trans (add_le_add (hc_bdd ⟨t, hlt⟩ x y a)
          (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (ih_bdd y) (abs_nonneg γ)))
      have hstep_bdd : ∀ a : A, ∀ x : ℝ, |step a x| ≤ M + |γ| * B := fun a x ↦ by
        calc
          |step a x| = ‖∫ y, (c ⟨t, hlt⟩ x y a + γ * mdpBackwardValue γ c κ g (t + 1) y)
              ∂(κ ⟨t, hlt⟩ x)‖ := (Real.norm_eq_abs _).symm
          _ ≤ ∫ y, ‖c ⟨t, hlt⟩ x y a + γ * mdpBackwardValue γ c κ g (t + 1) y‖
              ∂(κ ⟨t, hlt⟩ x) := norm_integral_le_integral_norm _
          _ ≤ ∫ _, (M + |γ| * B) ∂(κ ⟨t, hlt⟩ x) :=
            integral_mono (hstep_int a x).norm (integrable_const _) fun y ↦ by
              rw [Real.norm_eq_abs]
              exact (abs_add_le _ _).trans (add_le_add (hc_bdd ⟨t, hlt⟩ x y a)
                (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (ih_bdd y) (abs_nonneg γ)))
          _ = M + |γ| * B := by simp
      have hfun : mdpBackwardValue γ c κ g t = fun x ↦ ⨅ a : A, step a x :=
        funext fun x ↦ mdpBackwardValue_recurrence γ c κ g hlt x
      rw [hfun]
      refine ⟨(Measurable.iInf fun a ↦ (hstep_meas a).measurable).stronglyMeasurable,
        M + |γ| * B, add_nonneg hM (mul_nonneg (abs_nonneg γ) hB₀), fun x ↦ ?_⟩
      rw [abs_le]
      have hbdd_below : BddBelow (Set.range fun a : A ↦ step a x) :=
        ⟨-(M + |γ| * B), by rintro _ ⟨a, rfl⟩; exact (abs_le.mp (hstep_bdd a x)).1⟩
      obtain ⟨a₀⟩ := ‹Nonempty A›
      exact ⟨le_ciInf fun a ↦ (abs_le.mp (hstep_bdd a x)).1,
        (ciInf_le hbdd_below a₀).trans (abs_le.mp (hstep_bdd a₀ x)).2⟩
    · have htge : T ≤ t := le_of_not_gt hlt
      have hfun : mdpBackwardValue γ c κ g t = g :=
        funext fun x ↦ mdpBackwardValue_of_ge γ c κ g htge x
      rw [hfun]
      exact ⟨hg_meas, M₀, hM₀, hg_bdd⟩

/-- Integrability of the one-step Bellman integrand inside `mdpBackwardValue` against $\kappa_t(x)$
for countable nonempty action space and bounded measurable costs. -/
theorem integrable_mdpBackwardValue_step {T : ℕ} {A : Type*}
    [Countable A] [Nonempty A] (γ : ℝ) (c : Fin T → ℝ → ℝ → A → ℝ)
    (κ : Fin T → Kernel ℝ ℝ) [∀ i, IsMarkovKernel (κ i)] (g : ℝ → ℝ)
    (hg_meas : StronglyMeasurable g)
    (hc_meas : ∀ i : Fin T, ∀ a : A, StronglyMeasurable (Function.uncurry fun x y ↦ c i x y a))
    {M M₀ : ℝ} (hM : 0 ≤ M) (hM₀ : 0 ≤ M₀)
    (hc_bdd : ∀ i x y a, |c i x y a| ≤ M) (hg_bdd : ∀ x, |g x| ≤ M₀)
    {t : ℕ} (ht : t < T) (x : ℝ) (a : A) :
    Integrable (fun y : ℝ ↦
      c ⟨t, ht⟩ x y a + γ * mdpBackwardValue γ c κ g (t + 1) y) (κ ⟨t, ht⟩ x) := by
  obtain ⟨hmeas, B, _, hbdd⟩ :=
    stronglyMeasurable_and_abs_mdpBackwardValue_le γ c κ g hg_meas hc_meas hM hM₀ hc_bdd hg_bdd
      (T - (t + 1)) (t + 1) le_rfl
  have hsm : StronglyMeasurable (fun y : ℝ ↦
      c ⟨t, ht⟩ x y a + γ * mdpBackwardValue γ c κ g (t + 1) y) :=
    ((hc_meas ⟨t, ht⟩ a).comp_measurable measurable_prodMk_left).add (hmeas.const_mul γ)
  refine Integrable.mono' (integrable_const (M + |γ| * B)) hsm.aestronglyMeasurable
    (Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs]
  exact (abs_add_le _ _).trans (add_le_add (hc_bdd ⟨t, ht⟩ x y a)
    (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hbdd y) (abs_nonneg γ)))

/-- Action-dependent MDP backward-induction Bellman value $\tilde{V}_t(x)$ (Remark 5.1) over
transition kernels $\kappa : \mathrm{Fin}\,T \to \mathrm{Kernel}\,(\mathbb{R} \times A)\,\mathbb{R}$
depending explicitly on the control $a \in A$. -/
noncomputable def mdpActionBackwardValue {T : ℕ} {A : Type*} [MeasurableSpace A] (γ : ℝ)
    (c : Fin T → ℝ → ℝ → A → ℝ) (κ : Fin T → Kernel (ℝ × A) ℝ) (g : ℝ → ℝ)
    (t : ℕ) (x : ℝ) : ℝ :=
  if ht : t < T then
    ⨅ a : A, ∫ y, (c ⟨t, ht⟩ x y a + γ * mdpActionBackwardValue γ c κ g (t + 1) y)
      ∂(κ ⟨t, ht⟩ (x, a))
  else g x
termination_by T - t

/-- At stages $t \ge T$, `mdpActionBackwardValue` evaluates to the terminal cost $g(x)$. -/
lemma mdpActionBackwardValue_of_ge {T : ℕ} {A : Type*} [MeasurableSpace A] (γ : ℝ)
    (c : Fin T → ℝ → ℝ → A → ℝ) (κ : Fin T → Kernel (ℝ × A) ℝ) (g : ℝ → ℝ)
    {t : ℕ} (ht : T ≤ t) (x : ℝ) :
    mdpActionBackwardValue γ c κ g t x = g x := by
  rw [mdpActionBackwardValue, dite_eq_right (not_lt_of_ge ht)]

/-- Terminal-stage evaluation $\tilde{V}_T(x) = g(x)$ of `mdpActionBackwardValue`. -/
@[simp, grind =]
lemma mdpActionBackwardValue_terminal {T : ℕ} {A : Type*} [MeasurableSpace A] (γ : ℝ)
    (c : Fin T → ℝ → ℝ → A → ℝ) (κ : Fin T → Kernel (ℝ × A) ℝ) (g : ℝ → ℝ) (x : ℝ) :
    mdpActionBackwardValue γ c κ g T x = g x :=
  mdpActionBackwardValue_of_ge γ c κ g le_rfl x

/-- Backward-induction recurrence for action-dependent Markov kernels (Remark 5.1):
$\tilde{V}_t(x) = \inf_{u_t} \mathbb{E}_{u_t}[c_{t+1}(x, X_{t+1}, u_t) +
\gamma \tilde{V}_{t+1}(X_{t+1}) \mid X_t = x]$. -/
theorem mdpActionBackwardValue_recurrence {T : ℕ} {A : Type*} [MeasurableSpace A] (γ : ℝ)
    (c : Fin T → ℝ → ℝ → A → ℝ) (κ : Fin T → Kernel (ℝ × A) ℝ) (g : ℝ → ℝ)
    {t : ℕ} (ht : t < T) (x : ℝ) :
    mdpActionBackwardValue γ c κ g t x =
      ⨅ a : A, ∫ y, (c ⟨t, ht⟩ x y a + γ * mdpActionBackwardValue γ c κ g (t + 1) y)
        ∂(κ ⟨t, ht⟩ (x, a)) := by
  rw [mdpActionBackwardValue, dite_eq_left ht]

/-- When an action-dependent kernel factors through state projection `Prod.fst`, the
action-dependent MDP value coincides with the state-only MDP value `mdpBackwardValue`. -/
theorem mdpActionBackwardValue_eq_mdpBackwardValue_comap {T : ℕ} {A : Type*} [MeasurableSpace A]
    (γ : ℝ) (c : Fin T → ℝ → ℝ → A → ℝ) (κ : Fin T → Kernel ℝ ℝ) (g : ℝ → ℝ)
    (t : ℕ) (x : ℝ) :
    mdpActionBackwardValue γ c (fun i ↦ (κ i).comap Prod.fst measurable_fst) g t x =
      mdpBackwardValue γ c κ g t x := by
  suffices h : ∀ k : ℕ, ∀ s : ℕ, T - s ≤ k → ∀ z : ℝ,
      mdpActionBackwardValue γ c (fun i ↦ (κ i).comap Prod.fst measurable_fst) g s z =
        mdpBackwardValue γ c κ g s z from h (T - t) t le_rfl x
  intro k
  induction k with
  | zero =>
    intro s hs z
    have hsge : T ≤ s := Nat.sub_eq_zero_iff_le.mp (Nat.le_zero.mp hs)
    rw [mdpActionBackwardValue_of_ge _ _ _ _ hsge, mdpBackwardValue_of_ge _ _ _ _ hsge]
  | succ k ih =>
    intro s hs z
    by_cases hlt : s < T
    · rw [mdpActionBackwardValue_recurrence _ _ _ _ hlt, mdpBackwardValue_recurrence _ _ _ _ hlt]
      congr 1; ext a
      rw [Kernel.comap_apply]
      have ih_fun : (fun y ↦ mdpActionBackwardValue γ c
          (fun i ↦ (κ i).comap Prod.fst measurable_fst) g (s + 1) y) =
          fun y ↦ mdpBackwardValue γ c κ g (s + 1) y :=
        funext fun y ↦ ih (s + 1) (by omega) y
      simp_rw [ih_fun]
    · have hsge : T ≤ s := le_of_not_gt hlt
      rw [mdpActionBackwardValue_of_ge _ _ _ _ hsge, mdpBackwardValue_of_ge _ _ _ _ hsge]

end FiniteHorizonMDP


end Papers.arxiv_2102_07464
