module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiao Li, Andre Milzarek, Junwen Qiu,
   "Convergence of Random Reshuffling Under The Kurdyka-{\L}ojasiewicz Inequality",
   arXiv:2110.04926 (v1), https://arxiv.org/abs/2110.04926. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticApproximation.StepSize
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Polynomial Step Sizes, Tail Bounds, and KL Convergence-Rate Recurrences

This module formalizes the polynomial diminishing step-size analysis and nonlinear sequence
convergence-rate machinery from Li, Milzarek, and Qiu, *Convergence of Random Reshuffling Under
The Kurdyka-{\L}ojasiewicz Inequality* (`arXiv:2110.04926v4`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2110_04926.polyStepSchedule`,
  `Papers.arxiv_2110_04926.polyStepSchedule_def`,
  `Papers.arxiv_2110_04926.polyStepSchedule_apply`: polynomial diminishing step-size schedule
  `α / (t + β) ^ γ`.
* `Papers.arxiv_2110_04926.polyStepSchedule_pos`,
  `Papers.arxiv_2110_04926.polyStepSchedule_antitone_of_one_le`,
  `Papers.arxiv_2110_04926.tendsto_polyStepSchedule_zero`,
  `Papers.arxiv_2110_04926.polyStepSchedule_le_of_ge`,
  `Papers.arxiv_2110_04926.exists_polyStepSchedule_mem_Ioc`,
  `Papers.arxiv_2110_04926.not_summable_polyStepSchedule_shift`,
  `Papers.arxiv_2110_04926.summable_cube_polyStepSchedule_shift`: positivity, monotonicity,
  vanishing, threshold entry into `(0, B]`, non-summability, and cubic summability of shifted
  polynomial step-size schedules.
* `Papers.arxiv_2110_04926.summable_one_div_add_rpow`,
  `Papers.arxiv_2110_04926.one_div_tail_rpow_ge`,
  `Papers.arxiv_2110_04926.one_div_tail_rpow_le`,
  `Papers.arxiv_2110_04926.polyStepSchedule_tail_rpow_summable_and_bounds`: discrete
  mean-value-based integral-comparison tail bounds and two-sided polynomial tail estimates for
  `∑' m, α_{k + m} * (∑' j, α_{k + m + j} ^ 3) ^ θ`.
* `Papers.arxiv_2110_04926.rate_lemma_part_a_eventually`,
  `Papers.arxiv_2110_04926.rate_lemma_part_a`,
  `Papers.arxiv_2110_04926.rate_lemma_part_b_eventually`,
  `Papers.arxiv_2110_04926.rate_lemma_part_b`: Polyak-type linear contraction rate lemmas
  with harmonic and subharmonic step sizes, both from an eventual threshold `k₀ ≥ 1` and from
  index `1`.
* `Papers.arxiv_2110_04926.ratePsi`, `Papers.arxiv_2110_04926.ratePsi_def`,
  `Papers.arxiv_2110_04926.ratePsi_apply`, `Papers.arxiv_2110_04926.ratePsi_critical`,
  `Papers.arxiv_2110_04926.ratePsi_continuousOn`,
  `Papers.arxiv_2110_04926.ratePsi_monotoneOn`,
  `Papers.arxiv_2110_04926.ratePsi_antitoneOn`: rate exponent function `ψ_γ(τ)`, its peak
  value `2 * γ - 1`, continuity on `[1 / 2, 1)`, and unimodality across `γ / (3 * γ - 1)`.
* `Papers.arxiv_2110_04926.gamma_bigO_of_kl_recursion`,
  `Papers.arxiv_2110_04926.norm_sub_bigO_of_gamma_bigO`: master nonlinear KL recurrence rate
  theorem covering all exponent regimes and index-shift big-O transfer for iterate distance.

## Source correspondence

Anchored to `shuffling_kl_v10.tex`:

* `\label{eq:step size}`, `\label{eq:something}`: `polyStepSchedule`,
  `polyStepSchedule_le_of_ge`, `exists_polyStepSchedule_mem_Ioc`,
  `not_summable_polyStepSchedule_shift`, `summable_cube_polyStepSchedule_shift`.
* `\label{lemma:step size}`, `\label{app:sec-pf-step}`:
  `one_div_tail_rpow_ge`, `one_div_tail_rpow_le`,
  `polyStepSchedule_tail_rpow_summable_and_bounds`.
* `\label{lemma:rate}`: `rate_lemma_part_a_eventually`, `rate_lemma_part_a`,
  `rate_lemma_part_b_eventually`, `rate_lemma_part_b`.
* `\label{eq:kl-to-gam}`, `\label{fig:rate}`: `ratePsi`,
  `ratePsi_continuousOn`, `ratePsi_monotoneOn`, `ratePsi_antitoneOn`, `ratePsi_critical`,
  `gamma_bigO_of_kl_recursion`, `norm_sub_bigO_of_gamma_bigO`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter
open scoped Topology

namespace Papers.arxiv_2110_04926

/-! ### Polynomial Diminishing Step Sizes -/

/-- Polynomial diminishing step-size schedule `α / (t + β) ^ γ` for parameters `α, β, γ : ℝ`
and iteration index `t : ℕ`. -/
noncomputable def polyStepSchedule (α β γ : ℝ) (t : ℕ) : ℝ :=
  α / ((t : ℝ) + β) ^ γ

/-- Definitional expansion of `polyStepSchedule`. -/
theorem polyStepSchedule_def (α β γ : ℝ) (t : ℕ) :
    polyStepSchedule α β γ t = α / ((t : ℝ) + β) ^ γ := rfl

/-- Evaluation formula for `polyStepSchedule`. -/
@[simp, grind =]
theorem polyStepSchedule_apply (α β γ : ℝ) (t : ℕ) :
    polyStepSchedule α β γ t = α / ((t : ℝ) + β) ^ γ := rfl

/-- For `0 < α`, `0 ≤ β`, and `1 ≤ t`, `polyStepSchedule α β γ t` is strictly positive. -/
theorem polyStepSchedule_pos {α β γ : ℝ} {t : ℕ}
    (hα : 0 < α) (hβ : 0 ≤ β) (ht : 1 ≤ t) :
    0 < polyStepSchedule α β γ t := by
  rw [polyStepSchedule_apply]; exact div_pos hα (Real.rpow_pos_of_pos (by positivity) γ)

/-- For `0 < α`, `0 ≤ β`, and `0 ≤ γ`, `polyStepSchedule α β γ` is antitone on `1 ≤ t`. -/
theorem polyStepSchedule_antitone_of_one_le {α β γ : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) {t₁ t₂ : ℕ}
    (ht₁ : 1 ≤ t₁) (hle : t₁ ≤ t₂) :
    polyStepSchedule α β γ t₂ ≤ polyStepSchedule α β γ t₁ := by
  rw [polyStepSchedule_apply, polyStepSchedule_apply]
  have hbase₁ : 0 < (t₁ : ℝ) + β := by positivity
  exact div_le_div_of_nonneg_left hα.le (Real.rpow_pos_of_pos hbase₁ γ)
    (Real.rpow_le_rpow hbase₁.le (by gcongr) hγ)

/-- For `0 < γ`, the polynomial schedule `polyStepSchedule α β γ` converges to `0`. -/
theorem tendsto_polyStepSchedule_zero {α β γ : ℝ} (hγ : 0 < γ) :
    Tendsto (polyStepSchedule α β γ) atTop (𝓝 0) := by
  have htop : Tendsto (fun t : ℕ ↦ (t : ℝ) + β) atTop atTop :=
    tendsto_atTop_add_const_right atTop β tendsto_natCast_atTop_atTop
  have hmul : Tendsto (fun t : ℕ ↦ α * ((t : ℝ) + β) ^ (-γ)) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop hγ).comp htop).const_mul α
  refine hmul.congr' ?_
  filter_upwards [htop.eventually (eventually_ge_atTop (0 : ℝ))] with t ht
  rw [polyStepSchedule_apply, Real.rpow_neg ht, div_eq_mul_inv]

/-- Explicit threshold ensuring `polyStepSchedule α β γ t ≤ B` whenever `0 < α`, `0 ≤ β`,
`0 < γ`, `0 < B`, `1 ≤ t`, and `(α / B) ^ (1 / γ) - β ≤ t`. -/
theorem polyStepSchedule_le_of_ge {α β γ B : ℝ} {t : ℕ}
    (hα : 0 < α) (hβ : 0 ≤ β) (hγ : 0 < γ) (hB : 0 < B)
    (ht1 : 1 ≤ t) (ht : (α / B) ^ (1 / γ) - β ≤ (t : ℝ)) :
    polyStepSchedule α β γ t ≤ B := by
  have hq : 0 < α / B := div_pos hα hB
  have hle : (α / B) ^ (1 / γ) ≤ (t : ℝ) + β := by linarith
  have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg hq.le _) hle hγ.le
  rw [← Real.rpow_mul hq.le, one_div_mul_cancel hγ.ne', Real.rpow_one] at hrpow
  rw [polyStepSchedule_apply,
    div_le_iff₀ (Real.rpow_pos_of_pos (by positivity : 0 < (t : ℝ) + β) γ)]
  linarith [(div_le_iff₀ hB).mp hrpow]

/-- For any positive bound `B`, every polynomial schedule with `0 < α`, `0 ≤ β`, and `0 < γ`
eventually lies in `Set.Ioc 0 B`. -/
theorem exists_polyStepSchedule_mem_Ioc {α β γ B : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (hγ : 0 < γ) (hB : 0 < B) :
    ∃ t₁ ≥ 1, ∀ t ≥ t₁, polyStepSchedule α β γ t ∈ Set.Ioc 0 B := by
  refine ⟨max 1 (Nat.ceil ((α / B) ^ (1 / γ) - β)), le_max_left _ _, fun t ht ↦ ?_⟩
  have ht1 : 1 ≤ t := (le_max_left _ _).trans ht
  have hge : (α / B) ^ (1 / γ) - β ≤ (t : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans ht))
  exact ⟨polyStepSchedule_pos hα hβ ht1, polyStepSchedule_le_of_ge hα hβ hγ hB ht1 hge⟩

/-- For `0 < α`, `0 ≤ β`, `γ ≤ 1`, and any shift `k ≥ 1`, the shifted polynomial step-size
sequence `m ↦ polyStepSchedule α β γ (k + m)` is not summable. -/
theorem not_summable_polyStepSchedule_shift {α β γ : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (hγ : γ ≤ 1) {k : ℕ} (hk : 1 ≤ k) :
    ¬ Summable (fun m : ℕ ↦ polyStepSchedule α β γ (k + m)) := by
  have heq : (fun m : ℕ ↦ polyStepSchedule α β γ (k + m)) =
      ProbabilityTheory.polyStepSize α ((k : ℝ) + β) γ := by
    ext m; rw [polyStepSchedule_apply, ProbabilityTheory.polyStepSize_apply]; push_cast; ring_nf
  rw [heq, ProbabilityTheory.summable_polyStepSize_iff hα (by positivity : 0 < (k : ℝ) + β)]
  linarith

/-- For `0 < α`, `0 ≤ β`, `1 / 3 < γ`, and any shift `k ≥ 1`, the shifted cubed polynomial
step-size sequence `m ↦ polyStepSchedule α β γ (k + m) ^ 3` is summable. -/
theorem summable_cube_polyStepSchedule_shift {α β γ : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (hγ : 1 / 3 < γ) {k : ℕ} (hk : 1 ≤ k) :
    Summable (fun m : ℕ ↦ polyStepSchedule α β γ (k + m) ^ 3) := by
  have heq : (fun m : ℕ ↦ polyStepSchedule α β γ (k + m) ^ 3) =
      ProbabilityTheory.polyStepSize (α ^ 3) ((k : ℝ) + β) (3 * γ) := by
    ext m
    have hm : 0 ≤ (m : ℝ) + ((k : ℝ) + β) := by positivity
    have hcast : ((k + m : ℕ) : ℝ) + β = (m : ℝ) + ((k : ℝ) + β) := by push_cast; ring
    rw [polyStepSchedule_apply, ProbabilityTheory.polyStepSize_apply, div_pow, hcast,
      ← Real.rpow_natCast (((m : ℝ) + ((k : ℝ) + β)) ^ γ) 3, ← Real.rpow_mul hm,
      show γ * (3 : ℕ) = 3 * γ by push_cast; ring]
  rw [heq, ProbabilityTheory.summable_polyStepSize_iff (pow_pos hα 3)
    (by positivity : 0 < (k : ℝ) + β)]
  linarith

/-! ### Discrete Tail Comparison Bounds -/

/-- Summability of `j ↦ 1 / (a + j) ^ p` for `0 < a` and `1 < p`. -/
private lemma summable_one_div_add_rpow_of_pos {a p : ℝ} (ha : 0 < a) (hp : 1 < p) :
    Summable (fun j : ℕ ↦ 1 / (a + (j : ℝ)) ^ p) := by
  have heq : (fun j : ℕ ↦ 1 / (a + (j : ℝ)) ^ p) = ProbabilityTheory.polyStepSize 1 a p := by
    ext j; rw [ProbabilityTheory.polyStepSize_apply, add_comm a (j : ℝ)]
  rw [heq, ProbabilityTheory.summable_polyStepSize_iff one_pos ha]; exact hp

/-- Mean-value step estimate for `x ↦ (1 / (p - 1)) * x ^ (1 - p)` on `[x, x + 1]`. -/
private lemma tail_rpow_step_mvt {x p : ℝ} (hx : 0 < x) (hp : 1 < p) :
    1 / (x + 1) ^ p ≤
      (1 / (p - 1)) * x ^ (1 - p) - (1 / (p - 1)) * (x + 1) ^ (1 - p) ∧
    (1 / (p - 1)) * x ^ (1 - p) - (1 / (p - 1)) * (x + 1) ^ (1 - p) ≤ 1 / x ^ p := by
  let f : ℝ → ℝ := fun t ↦ (1 / (p - 1)) * t ^ (1 - p)
  have hp1 : p - 1 ≠ 0 := (sub_pos.mpr hp).ne'
  have hp0 : 0 ≤ p := zero_le_one.trans hp.le
  have hcont : ContinuousOn f (Set.Icc x (x + 1)) :=
    continuousOn_const.mul (continuousOn_id.rpow_const fun _ ht ↦ Or.inl (hx.trans_le ht.1).ne')
  have hderiv : ∀ c ∈ Set.Ioo x (x + 1), HasDerivAt f (-(1 / c ^ p)) c := by
    intro c hc
    have hcpos : 0 < c := hx.trans hc.1
    have hr := (Real.hasDerivAt_rpow_const (p := 1 - p) (Or.inl hcpos.ne')).const_mul
      (1 / (p - 1))
    convert hr using 1
    rw [show (1 - p) - 1 = -p by ring, Real.rpow_neg hcpos.le, one_div]
    field_simp [hp1]
    ring
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f (fun t ↦ -(1 / t ^ p))
    (by linarith) hcont hderiv
  have hcpos : 0 < c := hx.trans hc.1
  have hdiff : f x - f (x + 1) = 1 / c ^ p := by
    rw [show (x + 1) - x = 1 by ring, div_one] at hslope
    linarith
  rw [hdiff]
  exact ⟨one_div_le_one_div_of_le (Real.rpow_pos_of_pos hcpos p)
      (Real.rpow_le_rpow hcpos.le hc.2.le hp0),
    one_div_le_one_div_of_le (Real.rpow_pos_of_pos hx p)
      (Real.rpow_le_rpow hx.le hc.1.le hp0)⟩

/-- Lower tail bound `1 / ((p - 1) * a ^ (p - 1)) ≤ ∑' j, 1 / (a + j) ^ p` for `0 < a`, `1 < p`. -/
private lemma one_div_tail_rpow_ge_of_pos {a p : ℝ} (ha : 0 < a) (hp : 1 < p) :
    1 / ((p - 1) * a ^ (p - 1)) ≤ ∑' j : ℕ, 1 / (a + (j : ℝ)) ^ p := by
  let f : ℝ → ℝ := fun t ↦ (1 / (p - 1)) * t ^ (1 - p)
  have hp_sub : 0 < p - 1 := sub_pos.mpr hp
  have hsum := summable_one_div_add_rpow_of_pos ha hp
  have hle : ∀ n : ℕ, f a - f (a + (n : ℝ)) ≤ ∑' j : ℕ, 1 / (a + (j : ℝ)) ^ p := by
    intro n
    have htele : f a - f (a + (n : ℝ)) =
        ∑ j ∈ Finset.range n, (f (a + (j : ℝ)) - f (a + ((j + 1 : ℕ) : ℝ))) := by
      simpa using (Finset.sum_range_sub' (fun j : ℕ ↦ f (a + (j : ℝ))) n).symm
    have hstep : ∑ j ∈ Finset.range n, (f (a + (j : ℝ)) - f (a + ((j + 1 : ℕ) : ℝ))) ≤
        ∑ j ∈ Finset.range n, 1 / (a + (j : ℝ)) ^ p := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [show a + ((j + 1 : ℕ) : ℝ) = (a + (j : ℝ)) + 1 by push_cast; ring]
      exact (tail_rpow_step_mvt (by positivity) hp).2
    have hpart := hsum.sum_le_tsum (Finset.range n) fun j _ ↦ by positivity
    linarith
  have htop : Tendsto (fun n : ℕ ↦ a + (n : ℝ)) atTop atTop := by
    simpa [add_comm] using tendsto_atTop_add_const_right atTop a tendsto_natCast_atTop_atTop
  have hf_zero : Tendsto (fun n : ℕ ↦ f (a + (n : ℝ))) atTop (𝓝 0) := by
    have hm := ((tendsto_rpow_neg_atTop hp_sub).comp htop).const_mul (1 / (p - 1))
    rw [mul_zero] at hm
    exact hm.congr fun n ↦ by dsimp [f]; rw [show 1 - p = -(p - 1) by ring]
  have hfa_le := le_of_tendsto_of_tendsto (by simpa using tendsto_const_nhds.sub hf_zero)
    tendsto_const_nhds (Eventually.of_forall hle)
  have hfa_eq : f a = 1 / ((p - 1) * a ^ (p - 1)) := by
    dsimp [f]
    rw [show 1 - p = -(p - 1) by ring, Real.rpow_neg ha.le, ← one_div, one_div_mul_one_div]
  rwa [← hfa_eq]

/-- Upper tail bound `∑' j, 1 / (a + j) ^ p ≤ 1 / a ^ p + 1 / ((p - 1) * a ^ (p - 1))`
for `0 < a` and `1 < p`. -/
private lemma one_div_tail_rpow_le_of_pos {a p : ℝ} (ha : 0 < a) (hp : 1 < p) :
    ∑' j : ℕ, 1 / (a + (j : ℝ)) ^ p ≤ 1 / a ^ p + 1 / ((p - 1) * a ^ (p - 1)) := by
  let f : ℝ → ℝ := fun t ↦ (1 / (p - 1)) * t ^ (1 - p)
  have hp_sub : 0 < p - 1 := sub_pos.mpr hp
  have hsum := summable_one_div_add_rpow_of_pos ha hp
  have hpart : ∀ n : ℕ, ∑ j ∈ Finset.range (n + 1), 1 / (a + (j : ℝ)) ^ p ≤
      1 / a ^ p + 1 / ((p - 1) * a ^ (p - 1)) := by
    intro n
    rw [Finset.sum_range_succ']
    have hstep : ∑ j ∈ Finset.range n, 1 / (a + ((j + 1 : ℕ) : ℝ)) ^ p ≤
        ∑ j ∈ Finset.range n, (f (a + (j : ℝ)) - f (a + ((j + 1 : ℕ) : ℝ))) := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [show a + ((j + 1 : ℕ) : ℝ) = (a + (j : ℝ)) + 1 by push_cast; ring]
      exact (tail_rpow_step_mvt (by positivity) hp).1
    have htele : ∑ j ∈ Finset.range n, (f (a + (j : ℝ)) - f (a + ((j + 1 : ℕ) : ℝ))) =
        f a - f (a + (n : ℝ)) := by
      simpa using Finset.sum_range_sub' (fun j : ℕ ↦ f (a + (j : ℝ))) n
    have hfn : 0 ≤ f (a + (n : ℝ)) :=
      mul_nonneg (one_div_nonneg.mpr hp_sub.le) (Real.rpow_nonneg (by positivity) _)
    have hfa_eq : f a = 1 / ((p - 1) * a ^ (p - 1)) := by
      dsimp [f]
      rw [show 1 - p = -(p - 1) by ring, Real.rpow_neg ha.le, ← one_div, one_div_mul_one_div]
    simp only [Nat.cast_zero, add_zero]
    linarith
  exact le_of_tendsto (hsum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))
    (Eventually.of_forall hpart)

/-- For `0 ≤ β`, `1 < p`, and `1 ≤ t`, `j ↦ 1 / ((t + j : ℕ) + β) ^ p` is summable. -/
theorem summable_one_div_add_rpow {β p : ℝ} {t : ℕ}
    (hβ : 0 ≤ β) (hp : 1 < p) (ht : 1 ≤ t) :
    Summable (fun j : ℕ ↦ 1 / (((t + j : ℕ) : ℝ) + β) ^ p) := by
  refine (summable_one_div_add_rpow_of_pos (by positivity : 0 < (t : ℝ) + β) hp).congr fun j ↦ ?_
  push_cast; ring_nf

/-- Lower integral-comparison tail bound for `∑' j, 1 / ((t + j : ℕ) + β) ^ p`. -/
theorem one_div_tail_rpow_ge {β p : ℝ} {t : ℕ}
    (hβ : 0 ≤ β) (hp : 1 < p) (ht : 1 ≤ t) :
    1 / ((p - 1) * ((t : ℝ) + β) ^ (p - 1)) ≤
      ∑' j : ℕ, 1 / (((t + j : ℕ) : ℝ) + β) ^ p := by
  refine (one_div_tail_rpow_ge_of_pos (by positivity : 0 < (t : ℝ) + β) hp).trans_eq
    (tsum_congr fun j ↦ ?_)
  push_cast; ring_nf

/-- Upper integral-comparison tail bound for `∑' j, 1 / ((t + j : ℕ) + β) ^ p`. -/
theorem one_div_tail_rpow_le {β p : ℝ} {t : ℕ}
    (hβ : 0 ≤ β) (hp : 1 < p) (ht : 1 ≤ t) :
    ∑' j : ℕ, 1 / (((t + j : ℕ) : ℝ) + β) ^ p ≤
      1 / ((t : ℝ) + β) ^ p + 1 / ((p - 1) * ((t : ℝ) + β) ^ (p - 1)) := by
  refine le_trans (le_of_eq (tsum_congr fun j ↦ ?_))
    (one_div_tail_rpow_le_of_pos (by positivity : 0 < (t : ℝ) + β) hp)
  push_cast; ring_nf

/-- Pointwise two-sided bounds for the inner cubic tail `α_t * (∑' j, α_{t + j} ^ 3) ^ θ`. -/
private lemma polyStepSchedule_tail_rpow_pointwise {θ α β γ : ℝ}
    (hθ : θ ∈ Set.Ioc (0 : ℝ) 1) (hα : 0 < α) (hβ : 0 ≤ β)
    (hγ : γ ∈ Set.Ioc ((1 + θ) / (1 + 3 * θ)) 1) {t : ℕ} (ht : 1 ≤ t) :
    let aθ := (α ^ 3 / (3 * γ - 1)) ^ θ
    let term := polyStepSchedule α β γ t *
      (∑' j : ℕ, polyStepSchedule α β γ (t + j) ^ 3) ^ θ
    (aθ * α) / ((t : ℝ) + β) ^ ((3 * γ - 1) * θ + γ) ≤ term ∧
      term ≤ α ^ (1 + 3 * θ) / ((t : ℝ) + β) ^ ((1 + 3 * θ) * γ) +
        (aθ * α) / ((t : ℝ) + β) ^ ((3 * γ - 1) * θ + γ) := by
  intro aθ term
  have hθ0 : 0 < θ := hθ.1
  have hθ1 : θ ≤ 1 := hθ.2
  have h3θ : 0 < 1 + 3 * θ := by linarith
  have h1γ : 1 + θ < (1 + 3 * θ) * γ := by linarith [(div_lt_iff₀ h3θ).mp hγ.1]
  have h3γ : 1 < 3 * γ := by nlinarith
  have htβ : 0 < (t : ℝ) + β := by positivity
  have hS_eq : ∑' j : ℕ, polyStepSchedule α β γ (t + j) ^ 3 =
      α ^ 3 * ∑' j : ℕ, 1 / (((t + j : ℕ) : ℝ) + β) ^ (3 * γ) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun j ↦ ?_
    have htj : 0 ≤ ((t + j : ℕ) : ℝ) + β := by positivity
    rw [polyStepSchedule_apply, div_pow,
      ← Real.rpow_natCast ((((t + j : ℕ) : ℝ) + β) ^ γ) 3, ← Real.rpow_mul htj,
      show γ * (3 : ℕ) = 3 * γ by push_cast; ring, mul_one_div]
  have hS_low := mul_le_mul_of_nonneg_left (one_div_tail_rpow_ge hβ h3γ ht) (pow_pos hα 3).le
  have hS_high := mul_le_mul_of_nonneg_left (one_div_tail_rpow_le hβ h3γ ht) (pow_pos hα 3).le
  rw [← hS_eq] at hS_low hS_high
  have hlow_pos : 0 < α ^ 3 * (1 / ((3 * γ - 1) * ((t : ℝ) + β) ^ (3 * γ - 1))) := by
    positivity
  have hS_nonneg : 0 ≤ ∑' j : ℕ, polyStepSchedule α β γ (t + j) ^ 3 :=
    hlow_pos.le.trans hS_low
  have hr_low : (α ^ 3 * (1 / ((3 * γ - 1) * ((t : ℝ) + β) ^ (3 * γ - 1)))) ^ θ ≤
      (∑' j : ℕ, polyStepSchedule α β γ (t + j) ^ 3) ^ θ :=
    Real.rpow_le_rpow hlow_pos.le hS_low hθ0.le
  have hr_high : (∑' j : ℕ, polyStepSchedule α β γ (t + j) ^ 3) ^ θ ≤
      (α ^ 3 * (1 / ((t : ℝ) + β) ^ (3 * γ))) ^ θ +
        (α ^ 3 * (1 / ((3 * γ - 1) * ((t : ℝ) + β) ^ (3 * γ - 1)))) ^ θ := by
    have h1 := Real.rpow_le_rpow hS_nonneg hS_high hθ0.le
    rw [mul_add] at h1
    exact h1.trans (Real.rpow_add_le_add_rpow (by positivity) hlow_pos.le hθ0.le hθ1)
  have hpow_low : (α ^ 3 * (1 / ((3 * γ - 1) * ((t : ℝ) + β) ^ (3 * γ - 1)))) ^ θ =
      aθ / ((t : ℝ) + β) ^ ((3 * γ - 1) * θ) := by
    have hr1 : α ^ 3 * (1 / ((3 * γ - 1) * ((t : ℝ) + β) ^ (3 * γ - 1))) =
        (α ^ 3 / (3 * γ - 1)) / ((t : ℝ) + β) ^ (3 * γ - 1) := by
      rw [← one_div_mul_one_div (3 * γ - 1), ← mul_assoc, mul_one_div, mul_one_div]
    rw [hr1, Real.div_rpow (by positivity) (Real.rpow_nonneg htβ.le _), ← Real.rpow_mul htβ.le]
  have hpow_head : (α ^ 3 * (1 / ((t : ℝ) + β) ^ (3 * γ))) ^ θ =
      α ^ (3 * θ) / ((t : ℝ) + β) ^ (3 * γ * θ) := by
    rw [mul_one_div, Real.div_rpow (pow_pos hα 3).le (Real.rpow_nonneg htβ.le _),
      ← Real.rpow_natCast α 3, ← Real.rpow_mul hα.le, ← Real.rpow_mul htβ.le]
    simp only [Nat.cast_ofNat]
  rw [hpow_low] at hr_low
  rw [hpow_low, hpow_head] at hr_high
  have hαt : 0 < polyStepSchedule α β γ t := polyStepSchedule_pos hα hβ ht
  have hprod_low : polyStepSchedule α β γ t * (aθ / ((t : ℝ) + β) ^ ((3 * γ - 1) * θ)) =
      (aθ * α) / ((t : ℝ) + β) ^ ((3 * γ - 1) * θ + γ) := by
    rw [polyStepSchedule_apply, div_mul_div_comm, mul_comm α aθ, mul_comm (((t : ℝ) + β) ^ γ),
      ← Real.rpow_add htβ]
  have hprod_head : polyStepSchedule α β γ t * (α ^ (3 * θ) / ((t : ℝ) + β) ^ (3 * γ * θ)) =
      α ^ (1 + 3 * θ) / ((t : ℝ) + β) ^ ((1 + 3 * θ) * γ) := by
    rw [polyStepSchedule_apply, div_mul_div_comm, Real.rpow_add hα, Real.rpow_one,
      ← Real.rpow_add htβ, show γ + 3 * γ * θ = (1 + 3 * θ) * γ by ring]
  refine ⟨?_, ?_⟩
  · have hm := mul_le_mul_of_nonneg_left hr_low hαt.le
    rwa [hprod_low] at hm
  · have hm := mul_le_mul_of_nonneg_left hr_high hαt.le
    rwa [mul_add, hprod_head, hprod_low] at hm

/-- Summability and tight two-sided asymptotic tail bounds for the weighted cumulative cubic
step-size sum `∑' m, α_{k + m} * (∑' j, α_{k + m + j} ^ 3) ^ θ`. -/
theorem polyStepSchedule_tail_rpow_summable_and_bounds {θ α β γ : ℝ}
    (hθ : θ ∈ Set.Ioc (0 : ℝ) 1) (hα : 0 < α) (hβ : 0 ≤ β)
    (hγ : γ ∈ Set.Ioc ((1 + θ) / (1 + 3 * θ)) 1) :
    (∀ k : ℕ, 1 ≤ k → Summable (fun m : ℕ ↦ polyStepSchedule α β γ (k + m) *
      (∑' j : ℕ, polyStepSchedule α β γ (k + m + j) ^ 3) ^ θ)) ∧
    ∃ aLow > 0, ∃ aHigh > 0, ∀ k : ℕ, 1 ≤ k →
      aLow / ((k : ℝ) + β) ^ ((1 + 3 * θ) * γ - (1 + θ)) ≤
        ∑' m : ℕ, polyStepSchedule α β γ (k + m) *
          (∑' j : ℕ, polyStepSchedule α β γ (k + m + j) ^ 3) ^ θ ∧
      ∑' m : ℕ, polyStepSchedule α β γ (k + m) *
          (∑' j : ℕ, polyStepSchedule α β γ (k + m + j) ^ 3) ^ θ ≤
        aHigh / ((k : ℝ) + β) ^ ((1 + 3 * θ) * γ - (1 + θ)) := by
  have hθ0 : 0 < θ := hθ.1
  have h3θ : 0 < 1 + 3 * θ := by linarith
  have h1γ : 1 + θ < (1 + 3 * θ) * γ := by linarith [(div_lt_iff₀ h3θ).mp hγ.1]
  have h3γ : 1 < 3 * γ := by nlinarith
  let p₁ : ℝ := (1 + 3 * θ) * γ
  let p₂ : ℝ := (3 * γ - 1) * θ + γ
  let ν : ℝ := (1 + 3 * θ) * γ - (1 + θ)
  have hp₁ : 1 < p₁ := by dsimp [p₁]; linarith
  have hν : 0 < ν := by dsimp [ν]; linarith
  have hp₂_sub : p₂ - 1 = ν := by dsimp [p₂, ν]; ring
  have hp₂ : 1 < p₂ := by linarith
  let aθ : ℝ := (α ^ 3 / (3 * γ - 1)) ^ θ
  have haθ : 0 < aθ := Real.rpow_pos_of_pos (div_pos (pow_pos hα 3) (sub_pos.mpr h3γ)) θ
  have hα_pow : 0 < α ^ (1 + 3 * θ) := Real.rpow_pos_of_pos hα _
  have hs1_fn : ∀ k : ℕ, 1 ≤ k →
      Summable (fun m : ℕ ↦ α ^ (1 + 3 * θ) * (1 / (((k + m : ℕ) : ℝ) + β) ^ p₁)) :=
    fun k hk ↦ (summable_one_div_add_rpow hβ hp₁ hk).mul_left _
  have hs2_fn : ∀ k : ℕ, 1 ≤ k →
      Summable (fun m : ℕ ↦ (aθ * α) * (1 / (((k + m : ℕ) : ℝ) + β) ^ p₂)) :=
    fun k hk ↦ (summable_one_div_add_rpow hβ hp₂ hk).mul_left _
  have hsumm_all : ∀ k : ℕ, 1 ≤ k → Summable (fun m : ℕ ↦ polyStepSchedule α β γ (k + m) *
      (∑' j : ℕ, polyStepSchedule α β γ (k + m + j) ^ 3) ^ θ) := by
    intro k hk
    refine Summable.of_nonneg_of_le (fun m ↦ ?_) (fun m ↦ ?_)
      ((hs1_fn k hk).add (hs2_fn k hk))
    · exact mul_nonneg (polyStepSchedule_pos hα hβ (hk.trans (Nat.le_add_right k m))).le
        (Real.rpow_nonneg
          (tsum_nonneg fun j ↦ pow_nonneg (polyStepSchedule_pos hα hβ (by omega)).le 3) θ)
    · have hpw :=
        (polyStepSchedule_tail_rpow_pointwise hθ hα hβ hγ (hk.trans (Nat.le_add_right k m))).2
      simp only [Nat.add_assoc, mul_one_div] at hpw ⊢
      exact hpw
  refine ⟨hsumm_all, (aθ * α) / ν, by positivity,
      α ^ (1 + 3 * θ) * (1 + 1 / (p₁ - 1)) + (aθ * α) * (1 + 1 / ν),
      by have : 0 < p₁ - 1 := sub_pos.mpr hp₁; positivity, ?_⟩
  intro k hk
  have hs1 := hs1_fn k hk
  have hs2 := hs2_fn k hk
  have hsum_k := hsumm_all k hk
  have hlow_sum : ∑' m : ℕ, (aθ * α) * (1 / (((k + m : ℕ) : ℝ) + β) ^ p₂) ≤
      ∑' m : ℕ, polyStepSchedule α β γ (k + m) *
        (∑' j : ℕ, polyStepSchedule α β γ (k + m + j) ^ 3) ^ θ := by
    refine hs2.tsum_le_tsum (fun m ↦ ?_) hsum_k
    have hpw :=
      (polyStepSchedule_tail_rpow_pointwise hθ hα hβ hγ (hk.trans (Nat.le_add_right k m))).1
    simp only [Nat.add_assoc, mul_one_div] at hpw ⊢
    exact hpw
  have hhigh_sum : ∑' m : ℕ, polyStepSchedule α β γ (k + m) *
        (∑' j : ℕ, polyStepSchedule α β γ (k + m + j) ^ 3) ^ θ ≤
      ∑' m : ℕ, (α ^ (1 + 3 * θ) * (1 / (((k + m : ℕ) : ℝ) + β) ^ p₁) +
        (aθ * α) * (1 / (((k + m : ℕ) : ℝ) + β) ^ p₂)) := by
    refine hsum_k.tsum_le_tsum (fun m ↦ ?_) (hs1.add hs2)
    have hpw :=
      (polyStepSchedule_tail_rpow_pointwise hθ hα hβ hγ (hk.trans (Nat.le_add_right k m))).2
    simp only [Nat.add_assoc, mul_one_div] at hpw ⊢
    exact hpw
  rw [tsum_mul_left] at hlow_sum
  rw [hs1.tsum_add hs2, tsum_mul_left, tsum_mul_left] at hhigh_sum
  have hkβ_ge : (1 : ℝ) ≤ (k : ℝ) + β := by linarith [(Nat.one_le_cast (α := ℝ)).mpr hk]
  have hmono_rpow : ∀ {e : ℝ}, ν ≤ e → 1 / ((k : ℝ) + β) ^ e ≤ 1 / ((k : ℝ) + β) ^ ν :=
    fun {e} he ↦ one_div_le_one_div_of_le (Real.rpow_pos_of_pos (by linarith) ν)
      (Real.rpow_le_rpow_of_exponent_le hkβ_ge he)
  refine ⟨?_, ?_⟩
  · have hg := mul_le_mul_of_nonneg_left (one_div_tail_rpow_ge hβ hp₂ hk) (mul_pos haθ hα).le
    rw [hp₂_sub] at hg
    rw [← one_div_mul_one_div ν (((k : ℝ) + β) ^ ν), ← mul_assoc, mul_one_div, mul_one_div] at hg
    exact hg.trans hlow_sum
  · have hb1 : ∑' m : ℕ, 1 / (((k + m : ℕ) : ℝ) + β) ^ p₁ ≤
        (1 + 1 / (p₁ - 1)) / ((k : ℝ) + β) ^ ν := by
      have h1 := one_div_tail_rpow_le hβ hp₁ hk
      have hr1 := hmono_rpow (show ν ≤ p₁ by dsimp [p₁, ν]; linarith)
      have hr2 : 1 / ((p₁ - 1) * ((k : ℝ) + β) ^ (p₁ - 1)) ≤
          (1 / (p₁ - 1)) * (1 / ((k : ℝ) + β) ^ ν) := by
        rw [← one_div_mul_one_div]
        exact mul_le_mul_of_nonneg_left (hmono_rpow (by dsimp [p₁, ν]; linarith))
          (one_div_nonneg.mpr (sub_pos.mpr hp₁).le)
      linarith [show (1 + 1 / (p₁ - 1)) / ((k : ℝ) + β) ^ ν =
        1 / ((k : ℝ) + β) ^ ν + (1 / (p₁ - 1)) * (1 / ((k : ℝ) + β) ^ ν) by ring]
    have hb2 : ∑' m : ℕ, 1 / (((k + m : ℕ) : ℝ) + β) ^ p₂ ≤
        (1 + 1 / ν) / ((k : ℝ) + β) ^ ν := by
      have h2 := one_div_tail_rpow_le hβ hp₂ hk
      rw [hp₂_sub, ← one_div_mul_one_div ν (((k : ℝ) + β) ^ ν)] at h2
      have hr1 := hmono_rpow (show ν ≤ p₂ by dsimp [p₂, ν]; linarith)
      linarith [show (1 + 1 / ν) / ((k : ℝ) + β) ^ ν =
        1 / ((k : ℝ) + β) ^ ν + (1 / ν) * (1 / ((k : ℝ) + β) ^ ν) by ring]
    have hm1 := mul_le_mul_of_nonneg_left hb1 hα_pow.le
    have hm2 := mul_le_mul_of_nonneg_left hb2 (mul_pos haθ hα).le
    rw [show (α ^ (1 + 3 * θ) * (1 + 1 / (p₁ - 1)) + (aθ * α) * (1 + 1 / ν)) /
          ((k : ℝ) + β) ^ ν =
        α ^ (1 + 3 * θ) * ((1 + 1 / (p₁ - 1)) / ((k : ℝ) + β) ^ ν) +
          (aθ * α) * ((1 + 1 / ν) / ((k : ℝ) + β) ^ ν) by ring]
    linarith

/-! ### Linear Contraction Rate Lemmas -/

/-- Mean-value step estimate `x ^ (-p) - (x + 1) ^ (-p) ≤ p * x ^ (-p - 1)` for `0 < x`, `0 < p`. -/
private lemma rpow_neg_sub_add_one_le {x p : ℝ} (hx : 0 < x) (hp : 0 < p) :
    x ^ (-p) - (x + 1) ^ (-p) ≤ p * x ^ (-p - 1) := by
  let g : ℝ → ℝ := fun t ↦ t ^ (-p)
  have hcont : ContinuousOn g (Set.Icc x (x + 1)) :=
    continuousOn_id.rpow_const fun _ ht ↦ Or.inl (hx.trans_le ht.1).ne'
  have hderiv : ∀ c ∈ Set.Ioo x (x + 1), HasDerivAt g (-p * c ^ (-p - 1)) c :=
    fun c hc ↦ Real.hasDerivAt_rpow_const (Or.inl (hx.trans hc.1).ne')
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g (fun t ↦ -p * t ^ (-p - 1))
    (by linarith) hcont hderiv
  have hdiff : x ^ (-p) - (x + 1) ^ (-p) = p * c ^ (-p - 1) := by
    rw [show (x + 1) - x = 1 by ring, div_one] at hslope
    dsimp [g] at hslope
    linarith
  rw [hdiff]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos hx hc.1.le (by linarith)) hp.le

/-- Transfer of `o((k + b) ^ (-s))` and `z k ≤ M * (k + b) ^ (-s) + r k` to
`z =O[atTop] (fun k : ℕ ↦ (k : ℝ) ^ (-s))` when `0 ≤ b` and `0 < s`. -/
private lemma bigO_of_le_rpow_add_littleO {z r : ℕ → ℝ} {b M s : ℝ} {k₀ : ℕ}
    (hk₀ : 1 ≤ k₀) (hz : ∀ k ≥ k₀, 0 ≤ z k) (hb : 0 ≤ b) (hs : 0 < s) (hM : 0 ≤ M)
    (hr : r =o[atTop] (fun k : ℕ ↦ ((k : ℝ) + b) ^ (-s)))
    (hle : ∀ k ≥ k₀, z k ≤ M * ((k : ℝ) + b) ^ (-s) + r k) :
    z =O[atTop] (fun k : ℕ ↦ (k : ℝ) ^ (-s)) := by
  have hro : ∀ᶠ k : ℕ in atTop, ‖r k‖ ≤ 1 * ‖((k : ℝ) + b) ^ (-s)‖ :=
    (Asymptotics.isLittleO_iff.mp hr) zero_lt_one
  rw [Asymptotics.isBigO_iff]
  refine ⟨M + 1, ?_⟩
  filter_upwards [hro, eventually_ge_atTop k₀] with k hrk hk
  have hkpos : 0 < (k : ℝ) := Nat.cast_pos.mpr (hk₀.trans hk)
  have hkb_pos : 0 < (k : ℝ) + b := by positivity
  have hr_le : r k ≤ ((k : ℝ) + b) ^ (-s) := by
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos hkb_pos (-s))] at hrk
    exact (le_abs_self (r k)).trans hrk
  have hpow_le : ((k : ℝ) + b) ^ (-s) ≤ (k : ℝ) ^ (-s) :=
    Real.rpow_le_rpow_of_nonpos hkpos (by linarith) (by linarith)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hz k hk),
    abs_of_pos (Real.rpow_pos_of_pos hkpos (-s))]
  have h1 := hle k hk
  have h2 := mul_le_mul_of_nonneg_left hpow_le (show 0 ≤ M + 1 by linarith)
  linarith

/-- Polyak harmonic contraction rate lemma from an eventual threshold `k₀ ≥ 1`:
if `z (k + 1) ≤ (1 - q / (k + b)) * z k + d / (k + b) ^ (p + 1)` for `k ≥ k₀` with `p < q`,
then `z k ≤ (d / (q - p)) * (k + b) ^ (-p) + o((k + b) ^ (-p))` and `z =O(k ^ (-p))`. -/
theorem rate_lemma_part_a_eventually {z : ℕ → ℝ} {b d p q : ℝ} {k₀ : ℕ}
    (hk₀ : 1 ≤ k₀) (hz_nonneg : ∀ k ≥ k₀, 0 ≤ z k)
    (hb : 0 ≤ b) (hd : 0 < d) (hp : 0 < p) (hpq : p < q)
    (hrec : ∀ k ≥ k₀,
      z (k + 1) ≤ (1 - q / ((k : ℝ) + b)) * z k + d / ((k : ℝ) + b) ^ (p + 1)) :
    (∃ r : ℕ → ℝ, r =o[atTop] (fun k : ℕ ↦ ((k : ℝ) + b) ^ (-p)) ∧
      ∀ k ≥ k₀, z k ≤ (d / (q - p)) * ((k : ℝ) + b) ^ (-p) + r k) ∧
      z =O[atTop] (fun k : ℕ ↦ (k : ℝ) ^ (-p)) := by
  let c : ℝ := d / (q - p)
  have hc_pos : 0 < c := div_pos hd (sub_pos.mpr hpq)
  let φ : ℕ → ℝ := fun k ↦ c * ((k : ℝ) + b) ^ (-p)
  let u : ℕ → ℝ := fun n ↦ max 0 (z (n + 1) - φ (n + 1))
  have hu_nonneg : ∀ n, 0 ≤ u n := fun n ↦ le_max_left _ _
  have htop : Tendsto (fun n : ℕ ↦ (n : ℝ) + (b + 1)) atTop atTop :=
    tendsto_atTop_add_const_right atTop (b + 1) tendsto_natCast_atTop_atTop
  have hrec_u : ∀ᶠ n : ℕ in atTop,
      u (n + 1) ≤ (1 - q / ((n : ℝ) + (b + 1))) * u n + 0 / ((n : ℝ) + (b + 1)) ^ (1 + p) := by
    filter_upwards [eventually_ge_atTop k₀, htop.eventually (eventually_ge_atTop q)]
      with n hn hqn
    have hnb_pos : 0 < (n : ℝ) + (b + 1) := by positivity
    have hcoeff_nn : 0 ≤ 1 - q / ((n : ℝ) + (b + 1)) :=
      sub_nonneg.mpr ((div_le_one hnb_pos).mpr hqn)
    have hcast1 : ((n + 1 : ℕ) : ℝ) + b = (n : ℝ) + (b + 1) := by push_cast; ring
    have hcast2 : ((n + 2 : ℕ) : ℝ) + b = ((n : ℝ) + (b + 1)) + 1 := by push_cast; ring
    have herr_le : (1 - q / ((n : ℝ) + (b + 1))) * φ (n + 1) +
        d / ((n : ℝ) + (b + 1)) ^ (p + 1) - φ (n + 2) ≤ 0 := by
      dsimp [φ]; rw [hcast1, hcast2]
      have hsub := rpow_neg_sub_add_one_le hnb_pos hp
      have hterm1 : (q / ((n : ℝ) + (b + 1))) * (c * ((n : ℝ) + (b + 1)) ^ (-p)) =
          c * q * ((n : ℝ) + (b + 1)) ^ (-p - 1) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one ((n : ℝ) + (b + 1))]
        calc
          q * ((n : ℝ) + (b + 1)) ^ (-1 : ℝ) * (c * ((n : ℝ) + (b + 1)) ^ (-p))
            = c * q * (((n : ℝ) + (b + 1)) ^ (-p) * ((n : ℝ) + (b + 1)) ^ (-1 : ℝ)) := by ring
          _ = c * q * ((n : ℝ) + (b + 1)) ^ (-p - 1) := by
              rw [← Real.rpow_add hnb_pos, ← sub_eq_add_neg]
      have hterm2 : d / ((n : ℝ) + (b + 1)) ^ (p + 1) =
          c * (q - p) * ((n : ℝ) + (b + 1)) ^ (-p - 1) := by
        rw [(div_mul_cancel₀ d (sub_pos.mpr hpq).ne').symm, div_eq_mul_inv,
          ← Real.rpow_neg hnb_pos.le, show -(p + 1) = -p - 1 by ring]
      rw [show (1 - q / ((n : ℝ) + (b + 1))) * (c * ((n : ℝ) + (b + 1)) ^ (-p)) +
            d / ((n : ℝ) + (b + 1)) ^ (p + 1) - c * (((n : ℝ) + (b + 1)) + 1) ^ (-p) =
          c * (((n : ℝ) + (b + 1)) ^ (-p) - (((n : ℝ) + (b + 1)) + 1) ^ (-p) -
            p * ((n : ℝ) + (b + 1)) ^ (-p - 1)) by
        rw [sub_mul, one_mul, hterm1, hterm2]; ring]
      exact mul_nonpos_of_nonneg_of_nonpos hc_pos.le (by linarith)
    have hrec_n := hrec (n + 1) (hn.trans (Nat.le_succ n))
    rw [show (n + 1) + 1 = n + 2 by ring, hcast1] at hrec_n
    have hu_bound := mul_le_mul_of_nonneg_left (le_max_right 0 (z (n + 1) - φ (n + 1))) hcoeff_nn
    rw [zero_div, add_zero]
    exact max_le (mul_nonneg hcoeff_nn (hu_nonneg n)) (by dsimp [u]; linarith)
  have hlim_u : Tendsto (fun n : ℕ ↦ ((n : ℝ) + (b + 1)) ^ p * u n) atTop (𝓝 0) :=
    ProbabilityTheory.chung_rate_harmonic_littleO hu_nonneg (by linarith : 0 < b + 1)
      hp hpq tendsto_const_nhds hrec_u
  let r : ℕ → ℝ := fun k ↦ if k = 0 then 0 else max 0 (z k - φ k)
  have hr_o : r =o[atTop] (fun k : ℕ ↦ ((k : ℝ) + b) ^ (-p)) := by
    rw [Asymptotics.isLittleO_iff]
    intro δ hδ
    have hev : ∀ᶠ n : ℕ in atTop, |((n : ℝ) + (b + 1)) ^ p * u n| ≤ δ := by
      simpa only [Real.dist_eq, sub_zero] using hlim_u.eventually (Metric.closedBall_mem_nhds 0 hδ)
    obtain ⟨N, hN⟩ := hev.exists_forall_of_atTop
    refine eventually_atTop.mpr ⟨(N + 1 : ℕ), fun k hk ↦ ?_⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have hkn : ((n + 1 : ℕ) : ℝ) + b = (n : ℝ) + (b + 1) := by push_cast; ring
    have hnb_pos : 0 < (n : ℝ) + (b + 1) := by positivity
    have hbound : ((n : ℝ) + (b + 1)) ^ p * u n ≤ δ := by
      have hNn := hN n (Nat.succ_le_succ_iff.mp hk)
      rwa [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hnb_pos.le p) (hu_nonneg n))] at hNn
    have hr_eq : r (n + 1) = u n := by simp [r, u]
    have hur : u n = (((n : ℝ) + (b + 1)) ^ p * u n) * ((n : ℝ) + (b + 1)) ^ (-p) := by
      rw [mul_assoc, mul_comm (u n), ← mul_assoc, ← Real.rpow_add hnb_pos,
        add_neg_cancel, Real.rpow_zero, one_mul]
    rw [hr_eq, hkn, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hu_nonneg n),
      abs_of_pos (Real.rpow_pos_of_pos hnb_pos (-p)), hur]
    exact mul_le_mul_of_nonneg_right hbound (Real.rpow_nonneg hnb_pos.le _)
  have hle_r : ∀ k ≥ k₀, z k ≤ c * ((k : ℝ) + b) ^ (-p) + r k := by
    intro k hk
    have hne : k ≠ 0 := by omega
    have hr_eq : r k = max 0 (z k - φ k) := by simp [r, hne]
    have hmax : z k - φ k ≤ r k := hr_eq ▸ le_max_right _ _
    dsimp [φ] at hmax
    linarith
  exact ⟨⟨r, hr_o, hle_r⟩, bigO_of_le_rpow_add_littleO hk₀ hz_nonneg hb hp hc_pos.le hr_o hle_r⟩

/-- Polyak harmonic contraction rate lemma from index `1`. -/
theorem rate_lemma_part_a {z : ℕ → ℝ} {b d p q : ℝ}
    (hz_nonneg : ∀ k ≥ 1, 0 ≤ z k) (hb : 0 ≤ b) (hd : 0 < d)
    (hp : 0 < p) (hpq : p < q)
    (hrec : ∀ k ≥ 1,
      z (k + 1) ≤ (1 - q / ((k : ℝ) + b)) * z k + d / ((k : ℝ) + b) ^ (p + 1)) :
    (∃ r : ℕ → ℝ, r =o[atTop] (fun k : ℕ ↦ ((k : ℝ) + b) ^ (-p)) ∧
      ∀ k ≥ 1, z k ≤ (d / (q - p)) * ((k : ℝ) + b) ^ (-p) + r k) ∧
      z =O[atTop] (fun k : ℕ ↦ (k : ℝ) ^ (-p)) :=
  rate_lemma_part_a_eventually le_rfl hz_nonneg hb hd hp hpq hrec

/-- Perturbed subharmonic limit helper for `rate_lemma_part_b_eventually`: for each `δ > 0`,
the nonnegative excess `max 0 ((k + b) ^ (τ - s) * z k - (d + δ) / q)` tends to `0`. -/
private lemma rate_lemma_part_b_excess_tendsto_zero {z : ℕ → ℝ} {b d q s τ δ : ℝ}
    {k₀ : ℕ} (hb : 0 ≤ b) (hq : 0 < q)
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) (hsτ : s < τ) (hδ : 0 < δ)
    (hrec : ∀ k ≥ k₀,
      z (k + 1) ≤ (1 - q / ((k : ℝ) + b) ^ s) * z k + d / ((k : ℝ) + b) ^ τ) :
    Tendsto (fun n : ℕ ↦
      max 0 ((((n + 1 : ℕ) : ℝ) + b) ^ (τ - s) * z (n + 1) - (d + δ) / q)) atTop (𝓝 0) := by
  let γ : ℝ := τ - s
  have hγ : 0 < γ := sub_pos.mpr hsτ
  let M : ℝ := (d + δ) / q
  let a : ℕ → ℝ := fun n ↦ (n : ℝ) + (b + 1)
  have ha_pos : ∀ n, 0 < a n := fun n ↦ by dsimp [a]; positivity
  have ha_top : Tendsto a atTop atTop :=
    tendsto_atTop_add_const_right atTop (b + 1) tendsto_natCast_atTop_atTop
  let t : ℕ → ℝ := fun n ↦ (a n)⁻¹
  have ht_pos : ∀ n, 0 < t n := fun n ↦ inv_pos.mpr (ha_pos n)
  have ht_tend : Tendsto t atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero.comp ha_top, Eventually.of_forall ht_pos⟩
  have hderiv : HasDerivAt (fun x : ℝ ↦ (1 + x) ^ γ) γ 0 := by
    have hadd : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add 1
    convert hadd.rpow_const (p := γ) (Or.inl (by norm_num)) using 1
    simp
  have hslope : Tendsto (fun n ↦ ((1 + t n) ^ γ - 1) / t n) atTop (𝓝 γ) :=
    (hderiv.tendsto_slope_zero_right.comp ht_tend).congr fun n ↦ by
      simp [smul_eq_mul, div_eq_inv_mul]
  have hrpow1 : Tendsto (fun n ↦ (1 + t n) ^ γ) atTop (𝓝 1) := by
    have hc : ContinuousAt (fun x : ℝ ↦ (1 + x) ^ γ) 0 :=
      (continuousAt_const.add continuousAt_id).rpow continuousAt_const (Or.inl (by norm_num))
    have ht' := (hc.tendsto.mono_left nhdsWithin_le_nhds).comp ht_tend
    simp only [add_zero, Real.one_rpow] at ht'
    exact ht'
  have h1ms : Tendsto (fun n ↦ (a n) ^ (-(1 - s))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (sub_pos.mpr hs.2)).comp ha_top
  have has_diff : Tendsto (fun n ↦ (a n) ^ s * ((1 + t n) ^ γ - 1)) atTop (𝓝 0) := by
    have hm := hslope.mul h1ms
    rw [mul_zero] at hm
    refine hm.congr fun n ↦ ?_
    have han : 0 < a n := ha_pos n
    have hpow : (a n) ^ s = a n * (a n) ^ (-(1 - s)) := by
      calc
        (a n) ^ s = (a n) ^ ((1 : ℝ) + -(1 - s)) := by congr 1; ring
        _ = (a n) ^ (1 : ℝ) * (a n) ^ (-(1 - s)) := Real.rpow_add han 1 _
        _ = a n * (a n) ^ (-(1 - s)) := by rw [Real.rpow_one]
    rw [hpow]
    dsimp [t]
    field_simp [han.ne']
  let κ : ℕ → ℝ := fun n ↦ (1 + t n) ^ γ * (1 - q / (a n) ^ s)
  have hκ_lim : Tendsto (fun n ↦ (a n) ^ s * (κ n - 1)) atTop (𝓝 (-q)) := by
    have hsub := has_diff.sub (hrpow1.const_mul q)
    rw [zero_sub, mul_one] at hsub
    refine hsub.congr fun n ↦ ?_
    have han_pow : (a n) ^ s ≠ 0 := (Real.rpow_pos_of_pos (ha_pos n) s).ne'
    dsimp [κ]
    field_simp [han_pow]
    ring
  have hE_lim : Tendsto (fun n ↦
      (a n) ^ s * ((κ n - 1) * M + d * (1 + t n) ^ γ / (a n) ^ s)) atTop (𝓝 (-δ)) := by
    have hcomb := (hκ_lim.mul_const M).add (hrpow1.const_mul d)
    have hlim_eq : (-q) * M + d * 1 = -δ := by dsimp [M]; field_simp [hq.ne']; ring
    rw [hlim_eq] at hcomb
    refine hcomb.congr fun n ↦ ?_
    have han_pow : (a n) ^ s ≠ 0 := (Real.rpow_pos_of_pos (ha_pos n) s).ne'
    field_simp [han_pow]
  have hq_ev : ∀ᶠ n in atTop, q / (a n) ^ s ≤ 1 := by
    have h0 : Tendsto (fun n ↦ q / (a n) ^ s) atTop (𝓝 0) := by
      have hm := ((tendsto_rpow_neg_atTop hs.1).comp ha_top).const_mul q
      rw [mul_zero] at hm
      exact hm.congr fun n ↦ by dsimp; rw [Real.rpow_neg (ha_pos n).le, div_eq_mul_inv]
    exact h0.eventually (ge_mem_nhds zero_lt_one)
  let w : ℕ → ℝ := fun n ↦ max 0 ((((n + 1 : ℕ) : ℝ) + b) ^ γ * z (n + 1) - M)
  have hw_nn : ∀ n, 0 ≤ w n := fun n ↦ le_max_left _ _
  let αseq : ℕ → ℝ := fun n ↦ (q / 2) / (a n) ^ s
  have hα_nn : ∀ n, 0 ≤ αseq n := fun n ↦ by dsimp [αseq]; positivity
  have hα_eq : αseq = ProbabilityTheory.polyStepSize (q / 2) (b + 1) s := by
    ext n; rw [ProbabilityTheory.polyStepSize_apply]
  have hα_ns : ¬ Summable αseq := by
    rw [hα_eq, ProbabilityTheory.summable_polyStepSize_iff (half_pos hq) (by positivity)]
    exact not_lt.mpr hs.2.le
  have hα_le : ∀ᶠ n in atTop, αseq n ≤ 1 := by
    filter_upwards [hq_ev] with n hn
    dsimp [αseq]; rw [div_right_comm]
    linarith [div_nonneg hq.le (Real.rpow_nonneg (ha_pos n).le s)]
  have hκ_le_ev : ∀ᶠ n in atTop, (a n) ^ s * (κ n - 1) ≤ -(q / 2) :=
    hκ_lim.eventually (ge_mem_nhds (by linarith : -q < -(q / 2)))
  have hE_le_ev : ∀ᶠ n in atTop,
      (a n) ^ s * ((κ n - 1) * M + d * (1 + t n) ^ γ / (a n) ^ s) ≤ 0 :=
    hE_lim.eventually (ge_mem_nhds (neg_lt_zero.mpr hδ))
  refine ProbabilityTheory.tendsto_zero_of_contraction_perturbation hw_nn hα_nn
    (fun _ ↦ le_rfl) hα_ns hα_le tendsto_const_nhds summable_zero ?_
  filter_upwards [eventually_ge_atTop k₀, hq_ev, hκ_le_ev, hE_le_ev, hα_le]
    with n hn hq1 hκ_le hE_le hα1
  have han : 0 < a n := ha_pos n
  have han_pow : 0 < (a n) ^ s := Real.rpow_pos_of_pos han s
  have hκ_nn : 0 ≤ κ n :=
    mul_nonneg (Real.rpow_nonneg (by positivity) γ) (sub_nonneg.mpr hq1)
  have hκ_upper : κ n ≤ 1 - αseq n := by
    have hdiv := div_le_div_of_nonneg_right hκ_le han_pow.le
    rw [mul_div_cancel_left₀ _ han_pow.ne'] at hdiv
    dsimp [αseq]
    linarith [show -(q / 2) / (a n) ^ s = -(q / 2 / (a n) ^ s) by ring]
  have hE_nonpos : (κ n - 1) * M + d * (1 + t n) ^ γ / (a n) ^ s ≤ 0 := by
    have hdiv := div_le_div_of_nonneg_right hE_le han_pow.le
    rwa [mul_div_cancel_left₀ _ han_pow.ne', zero_div] at hdiv
  have hcast1 : ((n + 1 : ℕ) : ℝ) + b = a n := by dsimp [a]; push_cast; ring
  have hcast2 : ((n + 2 : ℕ) : ℝ) + b = a n * (1 + t n) := by
    dsimp [a, t]; push_cast; field_simp [han.ne']; ring
  have hratio : (((n + 2 : ℕ) : ℝ) + b) ^ γ = (a n) ^ γ * (1 + t n) ^ γ := by
    rw [hcast2, Real.mul_rpow han.le (by positivity)]
  have hrec_n := hrec (n + 1) (hn.trans (Nat.le_succ n))
  rw [show (n + 1) + 1 = n + 2 by ring, hcast1] at hrec_n
  have hmul := mul_le_mul_of_nonneg_left hrec_n
    (Real.rpow_nonneg (by positivity : 0 ≤ ((n + 2 : ℕ) : ℝ) + b) γ)
  have hterm1 : (((n + 2 : ℕ) : ℝ) + b) ^ γ * ((1 - q / (a n) ^ s) * z (n + 1)) =
      κ n * ((a n) ^ γ * z (n + 1)) := by rw [hratio]; dsimp [κ]; ring
  have hterm2 : (((n + 2 : ℕ) : ℝ) + b) ^ γ * (d / (a n) ^ τ) =
      d * (1 + t n) ^ γ / (a n) ^ s := by
    rw [hratio, div_eq_mul_inv, ← Real.rpow_neg han.le, mul_assoc,
      mul_comm ((1 + t n) ^ γ), ← mul_assoc, mul_left_comm ((a n) ^ γ),
      ← Real.rpow_add han, show γ + -τ = -s by dsimp [γ]; ring,
      Real.rpow_neg han.le, div_eq_mul_inv]
    ring
  have hstep : (((n + 2 : ℕ) : ℝ) + b) ^ γ * z (n + 2) - M ≤ (1 - αseq n) * w n := by
    have hw_le : (a n) ^ γ * z (n + 1) - M ≤ w n := by
      dsimp [w]; rw [hcast1]; exact le_max_right _ _
    have hk_mul := mul_le_mul_of_nonneg_right hκ_upper (hw_nn n)
    have hw_mul := mul_le_mul_of_nonneg_left hw_le hκ_nn
    rw [mul_add, hterm1, hterm2] at hmul
    linarith
  have hmax : max 0 ((((n + 2 : ℕ) : ℝ) + b) ^ γ * z (n + 2) - M) ≤
      (1 - αseq n) * w n :=
    max_le (mul_nonneg (sub_nonneg.mpr hα1) (hw_nn n)) hstep
  rw [mul_zero, add_zero, add_zero]
  exact hmax

/-- Polyak subharmonic contraction rate lemma from an eventual threshold `k₀ ≥ 1`:
if `z (k + 1) ≤ (1 - q / (k + b) ^ s) * z k + d / (k + b) ^ τ` for `k ≥ k₀` with
`s ∈ (0, 1)` and `s < τ`, then `z k ≤ (d / q) * (k + b) ^ (s - τ) + o((k + b) ^ (s - τ))`
and `z =O(k ^ (s - τ))`. -/
theorem rate_lemma_part_b_eventually {z : ℕ → ℝ} {b d q s τ : ℝ} {k₀ : ℕ}
    (hk₀ : 1 ≤ k₀) (hz_nonneg : ∀ k ≥ k₀, 0 ≤ z k)
    (hb : 0 ≤ b) (hd : 0 < d) (hq : 0 < q)
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) (hsτ : s < τ)
    (hrec : ∀ k ≥ k₀,
      z (k + 1) ≤ (1 - q / ((k : ℝ) + b) ^ s) * z k + d / ((k : ℝ) + b) ^ τ) :
    (∃ r : ℕ → ℝ, r =o[atTop] (fun k : ℕ ↦ ((k : ℝ) + b) ^ (s - τ)) ∧
      ∀ k ≥ k₀, z k ≤ (d / q) * ((k : ℝ) + b) ^ (s - τ) + r k) ∧
      z =O[atTop] (fun k : ℕ ↦ (k : ℝ) ^ (s - τ)) := by
  let u : ℕ → ℝ := fun k ↦ max 0 (((k : ℝ) + b) ^ (τ - s) * z k - d / q)
  have hu_nn : ∀ k, 0 ≤ u k := fun k ↦ le_max_left _ _
  have hu_lim : Tendsto u atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let δ : ℝ := q * ε / 3
    have hw := rate_lemma_part_b_excess_tendsto_zero hb hq hs hsτ (by positivity : 0 < δ) hrec
    have hev : ∀ᶠ n : ℕ in atTop,
        max 0 ((((n + 1 : ℕ) : ℝ) + b) ^ (τ - s) * z (n + 1) - (d + δ) / q) < ε / 3 :=
      hw.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < ε / 3))
    obtain ⟨N, hN⟩ := hev.exists_forall_of_atTop
    refine ⟨N + 1, fun k hk ↦ ?_⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have hwn := hN n (Nat.succ_le_succ_iff.mp hk)
    have hδq : δ / q = ε / 3 := by dsimp [δ]; field_simp [hq.ne']
    have hm : (((n + 1 : ℕ) : ℝ) + b) ^ (τ - s) * z (n + 1) - (d + δ) / q ≤
        max 0 ((((n + 1 : ℕ) : ℝ) + b) ^ (τ - s) * z (n + 1) - (d + δ) / q) := le_max_right _ _
    have hsplit : (d + δ) / q = d / q + δ / q := add_div d δ q
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hu_nn (n + 1))]
    exact max_lt hε (by linarith)
  let r : ℕ → ℝ := fun k ↦ if k = 0 then 0 else ((k : ℝ) + b) ^ (s - τ) * u k
  have hr_o : r =o[atTop] (fun k : ℕ ↦ ((k : ℝ) + b) ^ (s - τ)) := by
    rw [Asymptotics.isLittleO_iff]
    intro δ hδ
    filter_upwards [hu_lim.eventually (ge_mem_nhds hδ), eventually_ge_atTop (1 : ℕ)]
      with k huk hk1
    have hkb_pos : 0 < (k : ℝ) + b := by positivity
    have hr_eq : r k = ((k : ℝ) + b) ^ (s - τ) * u k := by dsimp [r]; split_ifs <;> [omega; rfl]
    rw [hr_eq, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hkb_pos.le _) (hu_nn k)),
      abs_of_pos (Real.rpow_pos_of_pos hkb_pos _), mul_comm]
    exact mul_le_mul_of_nonneg_right huk (Real.rpow_nonneg hkb_pos.le _)
  have hle_r : ∀ k ≥ k₀, z k ≤ (d / q) * ((k : ℝ) + b) ^ (s - τ) + r k := by
    intro k hk
    have hk1 : 1 ≤ k := hk₀.trans hk
    have hkb_pos : 0 < (k : ℝ) + b := by positivity
    have hr_eq : r k = ((k : ℝ) + b) ^ (s - τ) * u k := by dsimp [r]; split_ifs <;> [omega; rfl]
    have hmul := mul_le_mul_of_nonneg_left (le_max_right 0 (((k : ℝ) + b) ^ (τ - s) * z k - d / q))
      (Real.rpow_nonneg hkb_pos.le (s - τ))
    have hpow_mul : ((k : ℝ) + b) ^ (s - τ) * (((k : ℝ) + b) ^ (τ - s) * z k) = z k := by
      rw [← mul_assoc, ← Real.rpow_add hkb_pos, show (s - τ) + (τ - s) = 0 by ring,
        Real.rpow_zero, one_mul]
    rw [mul_sub, hpow_mul, ← hr_eq] at hmul
    linarith
  have hbig : z =O[atTop] (fun k : ℕ ↦ (k : ℝ) ^ (-(τ - s))) :=
    bigO_of_le_rpow_add_littleO hk₀ hz_nonneg hb (sub_pos.mpr hsτ) (div_pos hd hq).le
      (by simpa [neg_sub] using hr_o) (by simpa [neg_sub] using hle_r)
  exact ⟨⟨r, hr_o, hle_r⟩, by simpa [neg_sub] using hbig⟩

/-- Polyak subharmonic contraction rate lemma from index `1`. -/
theorem rate_lemma_part_b {z : ℕ → ℝ} {b d q s τ : ℝ}
    (hz_nonneg : ∀ k ≥ 1, 0 ≤ z k) (hb : 0 ≤ b) (hd : 0 < d) (hq : 0 < q)
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) (hsτ : s < τ)
    (hrec : ∀ k ≥ 1,
      z (k + 1) ≤ (1 - q / ((k : ℝ) + b) ^ s) * z k + d / ((k : ℝ) + b) ^ τ) :
    (∃ r : ℕ → ℝ, r =o[atTop] (fun k : ℕ ↦ ((k : ℝ) + b) ^ (s - τ)) ∧
      ∀ k ≥ 1, z k ≤ (d / q) * ((k : ℝ) + b) ^ (s - τ) + r k) ∧
      z =O[atTop] (fun k : ℕ ↦ (k : ℝ) ^ (s - τ)) :=
  rate_lemma_part_b_eventually le_rfl hz_nonneg hb hd hq hs hsτ hrec

/-! ### Rate Exponent Function and Nonlinear KL Rate Recurrence Engine -/

/-- Piecewise polynomial convergence-rate exponent function `ψ_γ(τ)` balancing the step-size
exponent `γ ∈ (1 / 2, 1)` against the adjusted Łojasiewicz exponent `τ ∈ [1 / 2, 1)`. -/
noncomputable def ratePsi (γ τ : ℝ) : ℝ :=
  if τ < γ / (3 * γ - 1) then (3 * γ - 1) * τ + γ - 1
  else if τ = γ / (3 * γ - 1) then (1 - τ) / (3 * τ - 1)
  else (1 - τ) * (1 - γ) / (2 * τ - 1)

/-- Definitional expansion of `ratePsi`. -/
theorem ratePsi_def (γ τ : ℝ) :
    ratePsi γ τ =
      if τ < γ / (3 * γ - 1) then (3 * γ - 1) * τ + γ - 1
      else if τ = γ / (3 * γ - 1) then (1 - τ) / (3 * τ - 1)
      else (1 - τ) * (1 - γ) / (2 * τ - 1) := rfl

/-- Evaluation formula for `ratePsi`. -/
@[simp, grind =]
theorem ratePsi_apply (γ τ : ℝ) :
    ratePsi γ τ =
      if τ < γ / (3 * γ - 1) then (3 * γ - 1) * τ + γ - 1
      else if τ = γ / (3 * γ - 1) then (1 - τ) / (3 * τ - 1)
      else (1 - τ) * (1 - γ) / (2 * τ - 1) := rfl

/-- Peak value of `ratePsi γ` at the critical transition `τ = γ / (3 * γ - 1)`. -/
theorem ratePsi_critical {γ : ℝ} (hγ : γ ∈ Set.Ioo (1 / 2 : ℝ) 1) :
    ratePsi γ (γ / (3 * γ - 1)) = 2 * γ - 1 := by
  have h3γ : 3 * γ - 1 ≠ 0 := by linarith [hγ.1]
  have hnum : 1 - γ / (3 * γ - 1) = (2 * γ - 1) / (3 * γ - 1) :=
    (eq_div_iff h3γ).mpr (by rw [sub_mul, div_mul_cancel₀ _ h3γ]; ring)
  have hden : 3 * (γ / (3 * γ - 1)) - 1 = 1 / (3 * γ - 1) :=
    (eq_div_iff h3γ).mpr (by rw [sub_mul, mul_assoc, div_mul_cancel₀ _ h3γ]; ring)
  rw [ratePsi_apply]
  split_ifs with hlt heq
  · exact absurd hlt (lt_irrefl _)
  · rw [hnum, hden, div_div_div_cancel_right₀ h3γ, div_one]
  · exact absurd rfl heq

/-- Left-branch formula for `ratePsi γ` on `τ ≤ γ / (3 * γ - 1)`. -/
private lemma ratePsi_eq_left {γ τ : ℝ} (hγ : γ ∈ Set.Ioo (1 / 2 : ℝ) 1)
    (hτ : τ ≤ γ / (3 * γ - 1)) :
    ratePsi γ τ = (3 * γ - 1) * τ + γ - 1 := by
  have h3γ : 3 * γ - 1 ≠ 0 := by linarith [hγ.1]
  rcases lt_or_eq_of_le hτ with hlt | rfl
  · rw [ratePsi_apply]; split_ifs with h1
    · rfl
    · exact absurd hlt h1
  · rw [ratePsi_critical hγ, mul_div_cancel₀ _ h3γ]; ring

/-- Right-branch formula for `ratePsi γ` on `γ / (3 * γ - 1) ≤ τ`. -/
private lemma ratePsi_eq_right {γ τ : ℝ} (hγ : γ ∈ Set.Ioo (1 / 2 : ℝ) 1)
    (hτ : γ / (3 * γ - 1) ≤ τ) :
    ratePsi γ τ = (1 - τ) * (1 - γ) / (2 * τ - 1) := by
  have h3γ : 3 * γ - 1 ≠ 0 := by linarith [hγ.1]
  have h1γ : 1 - γ ≠ 0 := (sub_pos.mpr hγ.2).ne'
  rcases lt_or_eq_of_le hτ with hlt | rfl
  · rw [ratePsi_apply]; split_ifs with h1 h2
    · exact absurd h1 (not_lt_of_gt hlt)
    · exact absurd h2 hlt.ne'
    · rfl
  · have hnum : 1 - γ / (3 * γ - 1) = (2 * γ - 1) / (3 * γ - 1) :=
      (eq_div_iff h3γ).mpr (by rw [sub_mul, div_mul_cancel₀ _ h3γ]; ring)
    have hden : 2 * (γ / (3 * γ - 1)) - 1 = (1 - γ) / (3 * γ - 1) :=
      (eq_div_iff h3γ).mpr (by rw [sub_mul, mul_assoc, div_mul_cancel₀ _ h3γ]; ring)
    rw [ratePsi_critical hγ, hnum, hden, div_mul_eq_mul_div,
      div_div_div_cancel_right₀ h3γ, mul_div_cancel_right₀ _ h1γ]

/-- For `γ ∈ Set.Ioo (1 / 2 : ℝ) 1`, the critical point `γ / (3 * γ - 1)` lies in `(1 / 2, 1)`. -/
private lemma critical_mem_Ioo {γ : ℝ} (hγ : γ ∈ Set.Ioo (1 / 2 : ℝ) 1) :
    γ / (3 * γ - 1) ∈ Set.Ioo (1 / 2 : ℝ) 1 := by
  have h3γ : 0 < 3 * γ - 1 := by linarith [hγ.1]
  refine ⟨(lt_div_iff₀ h3γ).mpr (by linarith [hγ.2]), (div_lt_one h3γ).mpr (by linarith [hγ.1])⟩

/-- For `γ ∈ Set.Ioo (1 / 2 : ℝ) 1`, `ratePsi γ` is continuous on `[1 / 2, 1)`. -/
theorem ratePsi_continuousOn {γ : ℝ} (hγ : γ ∈ Set.Ioo (1 / 2 : ℝ) 1) :
    ContinuousOn (ratePsi γ) (Set.Ico (1 / 2) 1) := by
  let τ₀ : ℝ := γ / (3 * γ - 1)
  let f₁ : ℝ → ℝ := fun τ ↦ (3 * γ - 1) * τ + γ - 1
  let f₂ : ℝ → ℝ := fun τ ↦ (1 - τ) * (1 - γ) / (2 * τ - 1)
  have hτ₀ := critical_mem_Ioo hγ
  intro τ _
  rcases lt_trichotomy τ τ₀ with hlt | rfl | hgt
  · have hca : ContinuousAt f₁ τ := by fun_prop
    exact (hca.congr_of_eventuallyEq (Eventually.mono (isOpen_Iio.mem_nhds hlt)
      fun _ hx ↦ ratePsi_eq_left hγ hx.le)).continuousWithinAt
  · have hc1 : ContinuousWithinAt (ratePsi γ) (Set.Icc (1 / 2) τ₀) τ₀ :=
      (by fun_prop : ContinuousWithinAt f₁ (Set.Icc (1 / 2) τ₀) τ₀).congr
        (fun _ hx ↦ ratePsi_eq_left hγ hx.2) (ratePsi_eq_left hγ le_rfl)
    have hden : 2 * τ₀ - 1 ≠ 0 := by linarith [hτ₀.1]
    have hc2 : ContinuousWithinAt (ratePsi γ) (Set.Ico τ₀ 1) τ₀ := by
      have hca : ContinuousAt f₂ τ₀ := by
        dsimp [f₂]
        exact ContinuousAt.div (by fun_prop) (by fun_prop) hden
      exact hca.continuousWithinAt.congr (fun _ hx ↦ ratePsi_eq_right hγ hx.1)
        (ratePsi_eq_right hγ le_rfl)
    rw [← Set.Icc_union_Ico_eq_Ico hτ₀.1.le hτ₀.2]
    exact hc1.union hc2
  · have hden : 2 * τ - 1 ≠ 0 := by linarith [hτ₀.1]
    have hca : ContinuousAt f₂ τ := by
      dsimp [f₂]
      exact ContinuousAt.div (by fun_prop) (by fun_prop) hden
    exact (hca.congr_of_eventuallyEq (Eventually.mono (isOpen_Ioi.mem_nhds hgt)
      fun _ hx ↦ ratePsi_eq_right hγ hx.le)).continuousWithinAt

/-- For `γ ∈ Set.Ioo (1 / 2 : ℝ) 1`, `ratePsi γ` is monotone nondecreasing on
`[1 / 2, γ / (3 * γ - 1)]`. -/
theorem ratePsi_monotoneOn {γ : ℝ} (hγ : γ ∈ Set.Ioo (1 / 2 : ℝ) 1) :
    MonotoneOn (ratePsi γ) (Set.Icc (1 / 2) (γ / (3 * γ - 1))) := by
  intro x hx y hy hxy
  rw [ratePsi_eq_left hγ hx.2, ratePsi_eq_left hγ hy.2]
  linarith [mul_le_mul_of_nonneg_left hxy (show 0 ≤ 3 * γ - 1 by linarith [hγ.1])]

/-- For `γ ∈ Set.Ioo (1 / 2 : ℝ) 1`, `ratePsi γ` is antitone nonincreasing on
`[γ / (3 * γ - 1), 1)`. -/
theorem ratePsi_antitoneOn {γ : ℝ} (hγ : γ ∈ Set.Ioo (1 / 2 : ℝ) 1) :
    AntitoneOn (ratePsi γ) (Set.Ico (γ / (3 * γ - 1)) 1) := by
  intro x hx y hy hxy
  rw [ratePsi_eq_right hγ hx.1, ratePsi_eq_right hγ hy.1]
  have hτ₀ := critical_mem_Ioo hγ
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ.2
  have hx2 : 0 < 2 * x - 1 := by linarith [hτ₀.1, hx.1]
  have hy2 : 0 < 2 * y - 1 := by linarith [hx2, hxy]
  have hid : ∀ {t : ℝ}, 2 * t - 1 ≠ 0 →
      (1 - t) * (1 - γ) / (2 * t - 1) = ((1 - γ) / 2) * ((2 * t - 1)⁻¹ - 1) := by
    intro t ht
    rw [div_eq_iff ht, eq_comm]
    calc
      ((1 - γ) / 2) * ((2 * t - 1)⁻¹ - 1) * (2 * t - 1)
        = ((1 - γ) / 2) * ((2 * t - 1)⁻¹ * (2 * t - 1) - (2 * t - 1)) := by ring
      _ = ((1 - γ) / 2) * (1 - (2 * t - 1)) := by rw [inv_mul_cancel₀ ht]
      _ = (1 - t) * (1 - γ) := by ring
  rw [hid hx2.ne', hid hy2.ne']
  exact mul_le_mul_of_nonneg_left (sub_le_sub_right (inv_anti₀ hx2 (by linarith)) 1)
    (by positivity)

/-- Minkowski power inequality `(a + b) ^ p ≤ 2 ^ (p - 1) * (a ^ p + b ^ p)` for `0 ≤ a, b`
and `1 ≤ p`. -/
private lemma add_rpow_le_two_mul {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 1 ≤ p) :
    (a + b) ^ p ≤ (2 : ℝ) ^ (p - 1) * (a ^ p + b ^ p) := by
  have hconv := (convexOn_rpow hp).2 ha hb (by positivity : (0 : ℝ) ≤ 1 / 2)
    (by positivity : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hconv
  have hmul := mul_le_mul_of_nonneg_left hconv (Real.rpow_pos_of_pos zero_lt_two p).le
  have hlhs : (2 : ℝ) ^ p * (1 / 2 * a + 1 / 2 * b) ^ p = (a + b) ^ p := by
    rw [← Real.mul_rpow zero_le_two (by positivity)]; congr 1; ring
  have hrhs : (2 : ℝ) ^ p * (1 / 2 * a ^ p + 1 / 2 * b ^ p) =
      (2 : ℝ) ^ (p - 1) * (a ^ p + b ^ p) := by
    rw [Real.rpow_sub zero_lt_two, Real.rpow_one]; ring
  linarith

/-- Convexity lower bound `p * x ^ (p - 1) * (y - x) ≤ y ^ p - x ^ p` for `0 ≤ x, y`,
`1 ≤ p`. -/
private lemma rpow_sub_rpow_ge_mul {x y p : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hp : 1 ≤ p) :
    p * x ^ (p - 1) * (y - x) ≤ y ^ p - x ^ p := by
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  have hmvt : ∀ {a b : ℝ}, 0 ≤ a → a < b →
      ∃ c ∈ Set.Ioo a b, p * c ^ (p - 1) * (b - a) = b ^ p - a ^ p := by
    intro a b ha hab
    have hcont : ContinuousOn (fun t : ℝ ↦ t ^ p) (Set.Icc a b) :=
      continuousOn_id.rpow_const fun _ _ ↦ Or.inr hp0
    have hderiv : ∀ c ∈ Set.Ioo a b, HasDerivAt (fun t : ℝ ↦ t ^ p) (p * c ^ (p - 1)) c :=
      fun c hc ↦ Real.hasDerivAt_rpow_const (Or.inl (ha.trans_lt hc.1).ne')
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ p)
      (fun t ↦ p * t ^ (p - 1)) hab hcont hderiv
    exact ⟨c, hc, by rw [hslope, div_mul_cancel₀ _ (sub_pos.mpr hab).ne']⟩
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · obtain ⟨c, hc, heq⟩ := hmvt hx hlt
    have hmono := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hx hc.1.le (sub_nonneg.mpr hp)) hp0
    nlinarith
  · simp
  · obtain ⟨c, hc, heq⟩ := hmvt hy hgt
    have hmono := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (hy.trans hc.1.le) hc.2.le (sub_nonneg.mpr hp)) hp0
    nlinarith

/-- Shared linearization step for `τ ∈ (1 / 2, 1)` around any nonnegative reference sequence
`x : ℕ → ℝ`, deriving a linear recurrence from the nonlinear KL inequality. -/
private lemma kl_subcase2_step {Γ ε x : ℕ → ℝ} {α β γ τ C₀ A ν : ℝ} {k₀ : ℕ}
    (hk₀ : 1 ≤ k₀) (hα : 0 < α) (hβ : 0 ≤ β)
    (hτ1 : 1 / 2 < τ) (hτ2 : τ < 1) (hC₀ : 0 < C₀) (hA : 0 < A)
    (hΓ0 : ∀ k ≥ k₀, 0 ≤ Γ k) (hΓdec : ∀ k ≥ k₀, Γ (k + 1) ≤ Γ k)
    (hε0 : ∀ k ≥ k₀, 0 ≤ ε k)
    (hεle : ∀ k ≥ k₀, ε k ≤ A / ((k : ℝ) + β) ^ ν)
    (hkl : ∀ k ≥ k₀,
      Γ k ≤ C₀ * ((Γ k - Γ (k + 1)) / polyStepSchedule α β γ k) ^ ((1 - τ) / τ) + ε k)
    (hx0 : ∀ k ≥ k₀, 0 ≤ x k) :
    let p : ℝ := τ / (1 - τ)
    let Cτ : ℝ := (2 : ℝ) ^ (p - 1) * C₀ ^ p
    ∀ k ≥ k₀,
      Γ (k + 1) ≤
        (1 - (p * α / Cτ) * (x k) ^ (p - 1) / ((k : ℝ) + β) ^ γ) * Γ k +
          ((p - 1) * (x k) ^ p + (2 : ℝ) ^ (p - 1) * A ^ p / ((k : ℝ) + β) ^ (p * ν)) *
            (α / Cτ) / ((k : ℝ) + β) ^ γ := by
  intro p Cτ k hk
  have h1τ : 0 < 1 - τ := sub_pos.mpr hτ2
  have hτ0 : 0 < τ := by linarith
  have hp1 : 1 < p := (one_lt_div h1τ).mpr (by linarith)
  have hCτ : 0 < Cτ := mul_pos (Real.rpow_pos_of_pos zero_lt_two _) (Real.rpow_pos_of_pos hC₀ p)
  have hk1 : 1 ≤ k := hk₀.trans hk
  have hαk : 0 < polyStepSchedule α β γ k := polyStepSchedule_pos hα hβ hk1
  have hkβ : 0 < (k : ℝ) + β := by positivity
  have hdiff : 0 ≤ (Γ k - Γ (k + 1)) / polyStepSchedule α β γ k :=
    div_nonneg (sub_nonneg.mpr (hΓdec k hk)) hαk.le
  have hpow := Real.rpow_le_rpow (hΓ0 k hk) (hkl k hk) (zero_le_one.trans hp1.le)
  have hmink := add_rpow_le_two_mul
    (mul_nonneg hC₀.le (Real.rpow_nonneg hdiff ((1 - τ) / τ))) (hε0 k hk) hp1.le
  have hterm1 : (C₀ * ((Γ k - Γ (k + 1)) / polyStepSchedule α β γ k) ^ ((1 - τ) / τ)) ^ p =
      C₀ ^ p * ((Γ k - Γ (k + 1)) / polyStepSchedule α β γ k) := by
    rw [Real.mul_rpow hC₀.le (Real.rpow_nonneg hdiff _), ← Real.rpow_mul hdiff]
    have hexp : ((1 - τ) / τ) * p = 1 := by dsimp [p]; field_simp [h1τ.ne', hτ0.ne']
    rw [hexp, Real.rpow_one]
  have hΓp : Γ k ^ p ≤ Cτ * ((Γ k - Γ (k + 1)) / polyStepSchedule α β γ k) +
      (2 : ℝ) ^ (p - 1) * ε k ^ p := by
    have hcomb := hpow.trans hmink
    rw [hterm1, mul_add] at hcomb
    simpa [Cτ, mul_assoc] using hcomb
  have hrearr : Γ (k + 1) ≤ Γ k - (polyStepSchedule α β γ k / Cτ) * Γ k ^ p +
      (polyStepSchedule α β γ k / Cτ) * ((2 : ℝ) ^ (p - 1) * ε k ^ p) := by
    have hmul := mul_le_mul_of_nonneg_left hΓp (div_pos hαk hCτ).le
    have hlhs : (polyStepSchedule α β γ k / Cτ) *
        (Cτ * ((Γ k - Γ (k + 1)) / polyStepSchedule α β γ k)) = Γ k - Γ (k + 1) := by
      field_simp [hαk.ne', hCτ.ne']
    rw [mul_add, hlhs] at hmul
    linarith
  have hconv := rpow_sub_rpow_ge_mul (hx0 k hk) (hΓ0 k hk) hp1.le
  have hεp : ε k ^ p ≤ A ^ p / ((k : ℝ) + β) ^ (p * ν) := by
    have h1 := Real.rpow_le_rpow (hε0 k hk) (hεle k hk) (zero_le_one.trans hp1.le)
    rw [Real.div_rpow hA.le (Real.rpow_nonneg hkβ.le ν), ← Real.rpow_mul hkβ.le,
      mul_comm ν p] at h1
    exact h1
  have hαk_eq : polyStepSchedule α β γ k = α / ((k : ℝ) + β) ^ γ := polyStepSchedule_apply _ _ _ _
  have hxp : x k ^ (p - 1) * x k = x k ^ p := by
    rcases eq_or_lt_of_le (hx0 k hk) with h0 | hpos
    · rw [← h0, mul_zero, Real.zero_rpow (zero_lt_one.trans hp1).ne']
    · rw [← Real.rpow_add_one hpos.ne', sub_add_cancel]
  have hconv' : p * x k ^ (p - 1) * Γ k - p * x k ^ p ≤ Γ k ^ p - x k ^ p := by
    have heq : p * x k ^ (p - 1) * (Γ k - x k) =
        p * x k ^ (p - 1) * Γ k - p * (x k ^ (p - 1) * x k) := by ring
    rw [hxp] at heq
    linarith
  have hΓ_lin : -(polyStepSchedule α β γ k / Cτ) * Γ k ^ p ≤
      -(polyStepSchedule α β γ k / Cτ) * (p * x k ^ (p - 1) * Γ k - (p - 1) * x k ^ p) :=
    mul_le_mul_of_nonpos_left (by linarith) (neg_nonpos.mpr (div_pos hαk hCτ).le)
  have hε_mul : (polyStepSchedule α β γ k / Cτ) * ((2 : ℝ) ^ (p - 1) * ε k ^ p) ≤
      (polyStepSchedule α β γ k / Cτ) *
        ((2 : ℝ) ^ (p - 1) * (A ^ p / ((k : ℝ) + β) ^ (p * ν))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hεp (Real.rpow_nonneg zero_le_two _))
      (div_pos hαk hCτ).le
  have hrhs_eq : Γ k - (polyStepSchedule α β γ k / Cτ) *
        (p * x k ^ (p - 1) * Γ k - (p - 1) * x k ^ p) +
        (polyStepSchedule α β γ k / Cτ) *
          ((2 : ℝ) ^ (p - 1) * (A ^ p / ((k : ℝ) + β) ^ (p * ν))) =
      (1 - (p * α / Cτ) * (x k) ^ (p - 1) / ((k : ℝ) + β) ^ γ) * Γ k +
        ((p - 1) * (x k) ^ p + (2 : ℝ) ^ (p - 1) * A ^ p / ((k : ℝ) + β) ^ (p * ν)) *
          (α / Cτ) / ((k : ℝ) + β) ^ γ := by
    rw [hαk_eq]; ring
  linarith

/-- Linear recurrence reduction for `τ = 1 / 2` in `gamma_bigO_of_kl_recursion`. -/
private lemma kl_case1_rec {Γ ε : ℕ → ℝ} {α β γ C₀ A : ℝ} {k₀ : ℕ}
    (hk₀ : 1 ≤ k₀) (hα : 0 < α) (hβ : 0 ≤ β) (hC₀ : 0 < C₀)
    (hεle : ∀ k ≥ k₀, ε k ≤ A / ((k : ℝ) + β) ^ ((1 + 3 * (1 / 2 : ℝ)) * γ - (1 + 1 / 2)))
    (hkl : ∀ k ≥ k₀,
      Γ k ≤ C₀ * ((Γ k - Γ (k + 1)) / polyStepSchedule α β γ k) ^
        ((1 - (1 / 2 : ℝ)) / (1 / 2)) + ε k) :
    ∀ k ≥ k₀, Γ (k + 1) ≤ (1 - (α / C₀) / ((k : ℝ) + β) ^ γ) * Γ k +
      (α * A / C₀) / ((k : ℝ) + β) ^ ((5 * γ - 3) / 2 + γ) := by
  intro k hk
  have hk1 : 1 ≤ k := hk₀.trans hk
  have hαk : 0 < polyStepSchedule α β γ k := polyStepSchedule_pos hα hβ hk1
  have hkβ : 0 < (k : ℝ) + β := by positivity
  have hkl_k := hkl k hk
  rw [show (1 - (1 / 2 : ℝ)) / (1 / 2) = 1 by norm_num, Real.rpow_one] at hkl_k
  have hmul := mul_le_mul_of_nonneg_left hkl_k (div_pos hαk hC₀).le
  have hlhs : (polyStepSchedule α β γ k / C₀) *
      (C₀ * ((Γ k - Γ (k + 1)) / polyStepSchedule α β γ k)) = Γ k - Γ (k + 1) := by
    field_simp [hαk.ne', hC₀.ne']
  rw [mul_add, hlhs] at hmul
  have hεk := hεle k hk
  rw [show (1 + 3 * (1 / 2 : ℝ)) * γ - (1 + 1 / 2) = (5 * γ - 3) / 2 by ring] at hεk
  have hαk_eq : polyStepSchedule α β γ k = α / ((k : ℝ) + β) ^ γ := polyStepSchedule_apply _ _ _ _
  have hε_bound : (polyStepSchedule α β γ k / C₀) * ε k ≤
      (α * A / C₀) / ((k : ℝ) + β) ^ ((5 * γ - 3) / 2 + γ) := by
    have hpow : ((k : ℝ) + β) ^ γ * ((k : ℝ) + β) ^ ((5 * γ - 3) / 2) =
        ((k : ℝ) + β) ^ ((5 * γ - 3) / 2 + γ) := by rw [← Real.rpow_add hkβ, add_comm γ]
    calc
      (polyStepSchedule α β γ k / C₀) * ε k
        ≤ (polyStepSchedule α β γ k / C₀) * (A / ((k : ℝ) + β) ^ ((5 * γ - 3) / 2)) :=
          mul_le_mul_of_nonneg_left hεk (div_pos hαk hC₀).le
      _ = (α * A / C₀) / (((k : ℝ) + β) ^ γ * C₀ * ((k : ℝ) + β) ^ ((5 * γ - 3) / 2) / C₀) := by
          rw [hαk_eq]; field_simp [hC₀.ne']
      _ = (α * A / C₀) / ((k : ℝ) + β) ^ ((5 * γ - 3) / 2 + γ) := by
          rw [mul_right_comm _ C₀, mul_div_cancel_right₀ _ hC₀.ne', hpow]
  have hcoeff : (polyStepSchedule α β γ k / C₀) * Γ k =
      ((α / C₀) / ((k : ℝ) + β) ^ γ) * Γ k := by rw [hαk_eq]; ring
  linarith

/-- Critical KL exponent rate branch (`τ = γ / (3 * γ - 1)` with `γ ∈ (1 / 2, 1)`). -/
private lemma kl_subcase2_2 {Γ ε : ℕ → ℝ} {α β γ τ C₀ A : ℝ} {k₀ : ℕ}
    (hk₀ : 1 ≤ k₀) (hα : 0 < α) (hβ : 0 ≤ β)
    (hγ : γ ∈ Set.Ioc (1 / 2 : ℝ) 1) (hγlt : γ < 1) (hτ : τ ∈ Set.Ico (1 / 2 : ℝ) 1)
    (hτeq : τ = γ / (3 * γ - 1)) (hC₀ : 0 < C₀) (hA : 0 < A)
    (hΓ0 : ∀ k ≥ k₀, 0 ≤ Γ k) (hΓdec : ∀ k ≥ k₀, Γ (k + 1) ≤ Γ k)
    (hε0 : ∀ k ≥ k₀, 0 ≤ ε k)
    (hεle : ∀ k ≥ k₀, ε k ≤ A / ((k : ℝ) + β) ^ ((1 + 3 * τ) * γ - (1 + τ)))
    (hkl : ∀ k ≥ k₀,
      Γ k ≤ C₀ * ((Γ k - Γ (k + 1)) / polyStepSchedule α β γ k) ^ ((1 - τ) / τ) + ε k) :
    Γ =O[atTop] (fun k : ℕ ↦ (k : ℝ) ^ (-(2 * γ - 1))) := by
  have h3γ : 3 * γ - 1 ≠ 0 := by linarith [hγ.1]
  have hτ1 : 1 / 2 < τ := by
    rw [hτeq]; exact (lt_div_iff₀ (by linarith [hγ.1])).mpr (by linarith [hγlt])
  have h1τ : 0 < 1 - τ := sub_pos.mpr hτ.2
  let p : ℝ := τ / (1 - τ)
  have hp_eq : p = γ / (2 * γ - 1) := by
    dsimp [p]
    rw [hτeq, show 1 - γ / (3 * γ - 1) = (2 * γ - 1) / (3 * γ - 1) from
      (eq_div_iff h3γ).mpr (by rw [sub_mul, div_mul_cancel₀ _ h3γ]; ring),
      div_div_div_cancel_right₀ h3γ]
  have hp1 : 1 < p := (one_lt_div h1τ).mpr (by linarith)
  have hp_sub_pos : 0 < p - 1 := sub_pos.mpr hp1
  let Cτ : ℝ := (2 : ℝ) ^ (p - 1) * C₀ ^ p
  have hCτ : 0 < Cτ := mul_pos (Real.rpow_pos_of_pos zero_lt_two _) (Real.rpow_pos_of_pos hC₀ p)
  let q_t : ℝ := 2 * γ - 1
  have hqt : 0 < q_t := by dsimp [q_t]; linarith [hγ.1]
  have hν_eq : (1 + 3 * τ) * γ - (1 + τ) = q_t := by
    rw [hτeq]
    calc
      (1 + 3 * (γ / (3 * γ - 1))) * γ - (1 + γ / (3 * γ - 1))
        = (3 * γ - 1) * (γ / (3 * γ - 1)) + γ - 1 := by ring
      _ = γ + γ - 1 := by rw [mul_div_cancel₀ _ h3γ]
      _ = q_t := by dsimp [q_t]; ring
  let σ : ℝ := (Cτ * (q_t + 1) / (p * α)) ^ (1 / (p - 1))
  have hσ : 0 < σ := Real.rpow_pos_of_pos (by positivity) _
  let x : ℕ → ℝ := fun k ↦ σ / ((k : ℝ) + β) ^ q_t
  have hstep := kl_subcase2_step (x := x) hk₀ hα hβ hτ1 hτ.2 hC₀ hA hΓ0 hΓdec hε0
    (fun k hk ↦ by simpa [hν_eq] using hεle k hk) hkl
    (fun k hk ↦ by
      have : 0 ≤ (k : ℝ) + β := by linarith [(Nat.one_le_cast (α := ℝ)).mpr (hk₀.trans hk)]
      exact div_nonneg hσ.le (Real.rpow_nonneg this _))
  have hq_val : (p * α / Cτ) * σ ^ (p - 1) = q_t + 1 := by
    dsimp [σ]
    rw [← Real.rpow_mul (by positivity : 0 ≤ Cτ * (q_t + 1) / (p * α)),
      one_div_mul_cancel hp_sub_pos.ne', Real.rpow_one]
    field_simp [hCτ.ne', hα.ne', (zero_lt_one.trans hp1).ne']
  have hp_exp1 : (p - 1) * q_t + γ = 1 := by
    rw [hp_eq]; dsimp [q_t]; rw [sub_one_mul, div_mul_cancel₀ _ hqt.ne']; ring
  have hp_exp2 : p * q_t + γ = q_t + 1 := by
    rw [hp_eq]; dsimp [q_t]; rw [div_mul_cancel₀ _ hqt.ne']; ring
  let d : ℝ := ((p - 1) * σ ^ p + (2 : ℝ) ^ (p - 1) * A ^ p) * (α / Cτ)
  have hd : 0 < d := by dsimp [d]; positivity
  have hrec_a : ∀ k ≥ k₀, Γ (k + 1) ≤ (1 - (q_t + 1) / ((k : ℝ) + β)) * Γ k +
      d / ((k : ℝ) + β) ^ (q_t + 1) := by
    intro k hk
    have hk1 : 1 ≤ k := hk₀.trans hk
    have hkβ : 0 < (k : ℝ) + β := by positivity
    have hsk := hstep k hk
    have hx1 : (x k) ^ (p - 1) / ((k : ℝ) + β) ^ γ = σ ^ (p - 1) / ((k : ℝ) + β) := by
      dsimp [x]
      rw [Real.div_rpow hσ.le (Real.rpow_nonneg hkβ.le q_t), ← Real.rpow_mul hkβ.le,
        div_div, ← Real.rpow_add hkβ, mul_comm q_t (p - 1), hp_exp1, Real.rpow_one]
    have hx2 : ((p - 1) * (x k) ^ p + (2 : ℝ) ^ (p - 1) * A ^ p / ((k : ℝ) + β) ^ (p * q_t)) *
          (α / Cτ) / ((k : ℝ) + β) ^ γ = d / ((k : ℝ) + β) ^ (q_t + 1) := by
      dsimp [x, d]
      rw [Real.div_rpow hσ.le (Real.rpow_nonneg hkβ.le q_t), ← Real.rpow_mul hkβ.le,
        mul_comm q_t p, ← hp_exp2, Real.rpow_add hkβ]
      field_simp [(Real.rpow_pos_of_pos hkβ (p * q_t)).ne', (Real.rpow_pos_of_pos hkβ γ).ne']
    have hlhs_eq : (1 - (p * α / Cτ) * (x k) ^ (p - 1) / ((k : ℝ) + β) ^ γ) =
        1 - (q_t + 1) / ((k : ℝ) + β) := by
      rw [mul_div_assoc (p * α / Cτ), hx1, ← mul_div_assoc, hq_val]
    rw [hlhs_eq, hx2] at hsk
    exact hsk
  exact (rate_lemma_part_a_eventually hk₀ hΓ0 hβ hd hqt (by linarith) hrec_a).2

/-- Upper KL exponent rate branch (`γ / (3 * γ - 1) < τ` with `γ ∈ (1 / 2, 1)`). -/
private lemma kl_subcase2_3 {Γ ε : ℕ → ℝ} {α β γ τ C₀ A : ℝ} {k₀ : ℕ}
    (hk₀ : 1 ≤ k₀) (hα : 0 < α) (hβ : 0 ≤ β)
    (hγ : γ ∈ Set.Ioc (1 / 2 : ℝ) 1) (hγlt : γ < 1) (hτ : τ ∈ Set.Ico (1 / 2 : ℝ) 1)
    (hτgt : γ / (3 * γ - 1) < τ) (hC₀ : 0 < C₀) (hA : 0 < A)
    (hΓ0 : ∀ k ≥ k₀, 0 ≤ Γ k) (hΓdec : ∀ k ≥ k₀, Γ (k + 1) ≤ Γ k)
    (hε0 : ∀ k ≥ k₀, 0 ≤ ε k)
    (hεle : ∀ k ≥ k₀, ε k ≤ A / ((k : ℝ) + β) ^ ((1 + 3 * τ) * γ - (1 + τ)))
    (hkl : ∀ k ≥ k₀,
      Γ k ≤ C₀ * ((Γ k - Γ (k + 1)) / polyStepSchedule α β γ k) ^ ((1 - τ) / τ) + ε k) :
    Γ =O[atTop] (fun k : ℕ ↦ (k : ℝ) ^ (-((1 - τ) * (1 - γ) / (2 * τ - 1)))) := by
  have h3γ : 0 < 3 * γ - 1 := by linarith [hγ.1]
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγlt
  have hτ₀ := critical_mem_Ioo ⟨hγ.1, hγlt⟩
  have hτ1 : 1 / 2 < τ := hτ₀.1.trans hτgt
  have h1τ : 0 < 1 - τ := sub_pos.mpr hτ.2
  have h2τ : 0 < 2 * τ - 1 := by linarith
  have hτ0 : 0 < τ := by linarith
  let p : ℝ := τ / (1 - τ)
  have hp1 : 1 < p := (one_lt_div h1τ).mpr (by linarith)
  have hp_sub : 0 < p - 1 := sub_pos.mpr hp1
  have hp_sub_eq : p - 1 = (2 * τ - 1) / (1 - τ) := by dsimp [p]; rw [div_sub_one h1τ.ne']; ring
  let Cτ : ℝ := (2 : ℝ) ^ (p - 1) * C₀ ^ p
  have hCτ : 0 < Cτ := mul_pos (Real.rpow_pos_of_pos zero_lt_two _) (Real.rpow_pos_of_pos hC₀ p)
  let ν : ℝ := (1 + 3 * τ) * γ - (1 + τ)
  let q_t : ℝ := (1 - τ) * (1 - γ) / (2 * τ - 1)
  have hqt : 0 < q_t := div_pos (mul_pos h1τ h1γ) h2τ
  let σ : ℝ := Cτ * (q_t + 1) / (p * α)
  have hσ : 0 < σ := by dsimp [σ]; positivity
  let x : ℕ → ℝ := fun k ↦ (σ / ((k : ℝ) + β) ^ (1 - γ)) ^ (1 / (p - 1))
  have hstep := kl_subcase2_step (x := x) hk₀ hα hβ hτ1 hτ.2 hC₀ hA hΓ0 hΓdec hε0 hεle hkl
    (fun k hk ↦ by
      have : 0 ≤ (k : ℝ) + β := by linarith [(Nat.one_le_cast (α := ℝ)).mpr (hk₀.trans hk)]
      exact Real.rpow_nonneg (div_nonneg hσ.le (Real.rpow_nonneg this _)) _)
  have hexp_p : p / (p - 1) = τ / (2 * τ - 1) := by
    dsimp [p]; rw [hp_sub_eq, div_div_div_cancel_right₀ h1τ.ne']
  have hexp_q : (1 - γ) * (p / (p - 1)) + γ = q_t + 1 := by
    rw [hexp_p]; dsimp [q_t]
    have hmul := congrArg (· / (2 * τ - 1))
      (show (1 - γ) * τ + γ * (2 * τ - 1) = (1 - τ) * (1 - γ) + (2 * τ - 1) by ring)
    rwa [add_div, ← mul_div_assoc', mul_div_cancel_right₀ _ h2τ.ne',
      add_div, div_self h2τ.ne'] at hmul
  have hgap : q_t + 1 ≤ p * ν + γ := by
    have hdiff_id : (p * ν + γ) - (q_t + 1) =
        (2 * τ ^ 2 * ((3 * γ - 1) * τ - γ)) / ((1 - τ) * (2 * τ - 1)) := by
      rw [eq_div_iff (mul_pos h1τ h2τ).ne']
      dsimp [p, ν, q_t]
      calc
        (τ / (1 - τ) * ((1 + 3 * τ) * γ - (1 + τ)) + γ -
            ((1 - τ) * (1 - γ) / (2 * τ - 1) + 1)) * ((1 - τ) * (2 * τ - 1))
          = (τ / (1 - τ) * (1 - τ)) * ((1 + 3 * τ) * γ - (1 + τ)) * (2 * τ - 1) +
              (γ - 1) * (1 - τ) * (2 * τ - 1) -
              ((1 - τ) * (1 - γ) / (2 * τ - 1) * (2 * τ - 1)) * (1 - τ) := by ring
        _ = τ * ((1 + 3 * τ) * γ - (1 + τ)) * (2 * τ - 1) + (γ - 1) * (1 - τ) * (2 * τ - 1) -
              (1 - τ) * (1 - γ) * (1 - τ) := by
            rw [div_mul_cancel₀ _ h1τ.ne', div_mul_cancel₀ _ h2τ.ne']
        _ = 2 * τ ^ 2 * ((3 * γ - 1) * τ - γ) := by ring
    have hpos_num : 0 < (3 * γ - 1) * τ - γ := by linarith [(div_lt_iff₀ h3γ).mp hτgt]
    rw [← sub_nonneg, hdiff_id]
    exact div_nonneg (mul_nonneg (mul_nonneg zero_le_two (sq_nonneg τ)) hpos_num.le)
      (mul_pos h1τ h2τ).le
  let d : ℝ := ((p - 1) * σ ^ (p / (p - 1)) + (2 : ℝ) ^ (p - 1) * A ^ p) * (α / Cτ)
  have hd : 0 < d := by dsimp [d]; positivity
  have hrec_a : ∀ k ≥ k₀, Γ (k + 1) ≤ (1 - (q_t + 1) / ((k : ℝ) + β)) * Γ k +
      d / ((k : ℝ) + β) ^ (q_t + 1) := by
    intro k hk
    have hkβ_ge : (1 : ℝ) ≤ (k : ℝ) + β := by
      linarith [(Nat.one_le_cast (α := ℝ)).mpr (hk₀.trans hk)]
    have hkβ : 0 < (k : ℝ) + β := by linarith
    have hsk := hstep k hk
    have hx1 : (x k) ^ (p - 1) / ((k : ℝ) + β) ^ γ = σ / ((k : ℝ) + β) := by
      dsimp [x]
      rw [← Real.rpow_mul (by positivity : 0 ≤ σ / ((k : ℝ) + β) ^ (1 - γ)),
        one_div_mul_cancel hp_sub.ne', Real.rpow_one, div_div, ← Real.rpow_add hkβ,
        show 1 - γ + γ = 1 by ring, Real.rpow_one]
    have hx2 : (x k) ^ p / ((k : ℝ) + β) ^ γ =
        σ ^ (p / (p - 1)) / ((k : ℝ) + β) ^ (q_t + 1) := by
      dsimp [x]
      rw [← Real.rpow_mul (by positivity : 0 ≤ σ / ((k : ℝ) + β) ^ (1 - γ)),
        one_div_mul_eq_div, Real.div_rpow hσ.le (Real.rpow_nonneg hkβ.le _),
        ← Real.rpow_mul hkβ.le, div_div, ← Real.rpow_add hkβ, hexp_q]
    have hpow2 : 1 / ((k : ℝ) + β) ^ (p * ν + γ) ≤ 1 / ((k : ℝ) + β) ^ (q_t + 1) :=
      one_div_le_one_div_of_le (Real.rpow_pos_of_pos hkβ _)
        (Real.rpow_le_rpow_of_exponent_le hkβ_ge hgap)
    have hq_val : (p * α / Cτ) * σ = q_t + 1 := by
      dsimp [σ]; field_simp [hCτ.ne', hα.ne', (zero_lt_one.trans hp1).ne']
    have hlhs_eq : (1 - (p * α / Cτ) * (x k) ^ (p - 1) / ((k : ℝ) + β) ^ γ) =
        1 - (q_t + 1) / ((k : ℝ) + β) := by
      rw [mul_div_assoc (p * α / Cτ), hx1, ← mul_div_assoc, hq_val]
    have hsplit : ((p - 1) * (x k) ^ p + (2 : ℝ) ^ (p - 1) * A ^ p / ((k : ℝ) + β) ^ (p * ν)) *
          (α / Cτ) / ((k : ℝ) + β) ^ γ =
        (p - 1) * (α / Cτ) * ((x k) ^ p / ((k : ℝ) + β) ^ γ) +
          (2 : ℝ) ^ (p - 1) * A ^ p * (α / Cτ) * (1 / ((k : ℝ) + β) ^ (p * ν + γ)) := by
      rw [Real.rpow_add hkβ]; ring
    have h2 := mul_le_mul_of_nonneg_left hpow2
      (by positivity : 0 ≤ (2 : ℝ) ^ (p - 1) * A ^ p * (α / Cτ))
    have hd_eq : d / ((k : ℝ) + β) ^ (q_t + 1) =
        (p - 1) * (α / Cτ) * (σ ^ (p / (p - 1)) / ((k : ℝ) + β) ^ (q_t + 1)) +
          (2 : ℝ) ^ (p - 1) * A ^ p * (α / Cτ) * (1 / ((k : ℝ) + β) ^ (q_t + 1)) := by
      dsimp [d]; ring
    rw [hlhs_eq, hsplit, hx2] at hsk
    linarith
  exact (rate_lemma_part_a_eventually hk₀ hΓ0 hβ hd hqt (by linarith) hrec_a).2

/-- Lower KL exponent rate branch (`(1 - γ) / (3 * γ - 1) < τ < γ / (3 * γ - 1)`). -/
private lemma kl_subcase2_1 {Γ ε : ℕ → ℝ} {α β γ τ C₀ A : ℝ} {k₀ : ℕ}
    (hk₀ : 1 ≤ k₀) (hα : 0 < α) (hβ : 0 ≤ β)
    (hγ : γ ∈ Set.Ioc (1 / 2 : ℝ) 1) (hτ : τ ∈ Set.Ico (1 / 2 : ℝ) 1)
    (hτ1 : 1 / 2 < τ) (hν_gt : (1 - γ) / (3 * γ - 1) < τ) (hτlt : τ < γ / (3 * γ - 1))
    (hC₀ : 0 < C₀) (hA : 0 < A)
    (hΓ0 : ∀ k ≥ k₀, 0 ≤ Γ k) (hΓdec : ∀ k ≥ k₀, Γ (k + 1) ≤ Γ k)
    (hε0 : ∀ k ≥ k₀, 0 ≤ ε k)
    (hεle : ∀ k ≥ k₀, ε k ≤ A / ((k : ℝ) + β) ^ ((1 + 3 * τ) * γ - (1 + τ)))
    (hkl : ∀ k ≥ k₀,
      Γ k ≤ C₀ * ((Γ k - Γ (k + 1)) / polyStepSchedule α β γ k) ^ ((1 - τ) / τ) + ε k) :
    Γ =O[atTop] (fun k : ℕ ↦ (k : ℝ) ^ (-((1 + 3 * τ) * γ - (1 + τ)))) := by
  have h3γ : 0 < 3 * γ - 1 := by linarith [hγ.1]
  have hγ_pos : 0 < γ := by linarith [hγ.1]
  have h1τ : 0 < 1 - τ := sub_pos.mpr hτ.2
  have hτ0 : 0 < τ := by linarith
  let p : ℝ := τ / (1 - τ)
  have hp1 : 1 < p := (one_lt_div h1τ).mpr (by linarith)
  have hp_sub : 0 < p - 1 := sub_pos.mpr hp1
  let Cτ : ℝ := (2 : ℝ) ^ (p - 1) * C₀ ^ p
  have hCτ : 0 < Cτ := mul_pos (Real.rpow_pos_of_pos zero_lt_two _) (Real.rpow_pos_of_pos hC₀ p)
  let ν : ℝ := (1 + 3 * τ) * γ - (1 + τ)
  have hν : 0 < ν := by have hmul := (div_lt_iff₀ h3γ).mp hν_gt; dsimp [ν]; linarith
  let s : ℝ := (p - 1) * ν + γ
  let τ' : ℝ := p * ν + γ
  have hs_pos : 0 < s := by dsimp [s]; positivity
  have hs_lt1 : s < 1 := by
    have hdiff : 1 - s = (2 * τ * (γ - (3 * γ - 1) * τ)) / (1 - τ) := by
      rw [eq_div_iff h1τ.ne']
      dsimp [s, p, ν]
      calc
        (1 - ((τ / (1 - τ) - 1) * ((1 + 3 * τ) * γ - (1 + τ)) + γ)) * (1 - τ)
          = (1 - γ) * (1 - τ) - (τ / (1 - τ) * (1 - τ) - (1 - τ)) *
              ((1 + 3 * τ) * γ - (1 + τ)) := by ring
        _ = (1 - γ) * (1 - τ) - (2 * τ - 1) * ((1 + 3 * τ) * γ - (1 + τ)) := by
            rw [div_mul_cancel₀ _ h1τ.ne']; ring
        _ = 2 * τ * (γ - (3 * γ - 1) * τ) := by ring
    have hpos : 0 < γ - (3 * γ - 1) * τ := by linarith [(lt_div_iff₀ h3γ).mp hτlt]
    rw [← sub_pos, hdiff]
    exact div_pos (mul_pos (mul_pos zero_lt_two hτ0) hpos) h1τ
  have hsτ : s < τ' := by dsimp [s, τ']; linarith
  let x : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + β) ^ ν
  have hstep := kl_subcase2_step (x := x) hk₀ hα hβ hτ1 hτ.2 hC₀ hA hΓ0 hΓdec hε0 hεle hkl
    (fun k hk ↦ by
      have : 0 ≤ (k : ℝ) + β := by linarith [(Nat.one_le_cast (α := ℝ)).mpr (hk₀.trans hk)]
      exact div_nonneg zero_le_one (Real.rpow_nonneg this _))
  let q' : ℝ := p * α / Cτ
  let d' : ℝ := ((p - 1) + (2 : ℝ) ^ (p - 1) * A ^ p) * (α / Cτ)
  have hrec_b : ∀ k ≥ k₀, Γ (k + 1) ≤ (1 - q' / ((k : ℝ) + β) ^ s) * Γ k +
      d' / ((k : ℝ) + β) ^ τ' := by
    intro k hk
    have hk1 : 1 ≤ k := hk₀.trans hk
    have hkβ : 0 < (k : ℝ) + β := by positivity
    have hsk := hstep k hk
    have hx1 : (x k) ^ (p - 1) / ((k : ℝ) + β) ^ γ = 1 / ((k : ℝ) + β) ^ s := by
      dsimp [x, s]
      rw [one_div, ← Real.rpow_neg hkβ.le, ← Real.rpow_mul hkβ.le, div_eq_mul_inv,
        ← Real.rpow_neg hkβ.le, ← Real.rpow_add hkβ,
        show -ν * (p - 1) + -γ = -((p - 1) * ν + γ) by ring, Real.rpow_neg hkβ.le, one_div]
    have hx2 : ((p - 1) * (x k) ^ p + (2 : ℝ) ^ (p - 1) * A ^ p / ((k : ℝ) + β) ^ (p * ν)) *
          (α / Cτ) / ((k : ℝ) + β) ^ γ = d' / ((k : ℝ) + β) ^ τ' := by
      dsimp [x, d', τ']
      rw [one_div, ← Real.rpow_neg hkβ.le, ← Real.rpow_mul hkβ.le,
        show -ν * p = -(p * ν) by ring, Real.rpow_neg hkβ.le, ← one_div, Real.rpow_add hkβ]
      field_simp [(Real.rpow_pos_of_pos hkβ (p * ν)).ne', (Real.rpow_pos_of_pos hkβ γ).ne']
    rw [mul_div_assoc q' _ _, hx1, mul_one_div, hx2] at hsk
    exact hsk
  have hrate := (rate_lemma_part_b_eventually hk₀ hΓ0 hβ (by dsimp [d']; positivity)
    (by dsimp [q']; positivity) ⟨hs_pos, hs_lt1⟩ hsτ hrec_b).2
  simpa only [show s - τ' = -((1 + 3 * τ) * γ - (1 + τ)) by dsimp [s, τ', ν]; ring] using hrate

/-- Master nonlinear KL recurrence rate lemma covering all exponent regimes. -/
theorem gamma_bigO_of_kl_recursion {Γ ε : ℕ → ℝ} {α β γ τ C₀ A : ℝ} {k₀ : ℕ}
    (hk₀ : 1 ≤ k₀) (hα : 0 < α) (hβ : 0 ≤ β)
    (hγ : γ ∈ Set.Ioc (1 / 2 : ℝ) 1) (hτ : τ ∈ Set.Ico (1 / 2 : ℝ) 1)
    (hC₀ : 0 < C₀) (hA : 0 < A)
    (hΓ0 : ∀ k ≥ k₀, 0 ≤ Γ k) (hΓdec : ∀ k ≥ k₀, Γ (k + 1) ≤ Γ k)
    (hε0 : ∀ k ≥ k₀, 0 ≤ ε k)
    (hεle : ∀ k ≥ k₀, ε k ≤ A / ((k : ℝ) + β) ^ ((1 + 3 * τ) * γ - (1 + τ)))
    (hkl : ∀ k ≥ k₀,
      Γ k ≤ C₀ * ((Γ k - Γ (k + 1)) / polyStepSchedule α β γ k) ^ ((1 - τ) / τ) + ε k) :
    (τ = 1 / 2 → γ = 1 → C₀ < α → Γ =O[atTop] (fun k : ℕ ↦ (k : ℝ) ^ (-1 : ℝ))) ∧
    (τ = 1 / 2 → γ < 1 → Γ =O[atTop] (fun k : ℕ ↦ (k : ℝ) ^ (-((5 * γ - 3) / 2)))) ∧
    (γ < 1 → τ = γ / (3 * γ - 1) →
      Γ =O[atTop] (fun k : ℕ ↦ (k : ℝ) ^ (-(2 * γ - 1)))) ∧
    (γ < 1 → γ / (3 * γ - 1) < τ →
      Γ =O[atTop] (fun k : ℕ ↦ (k : ℝ) ^ (-((1 - τ) * (1 - γ) / (2 * τ - 1))))) ∧
    (γ < 1 → 1 / 2 < τ → (1 - γ) / (3 * γ - 1) < τ → τ < γ / (3 * γ - 1) →
      Γ =O[atTop] (fun k : ℕ ↦ (k : ℝ) ^ (-((1 + 3 * τ) * γ - (1 + τ))))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hτeq hγeq hCα
    have hrec1 : ∀ k ≥ k₀, Γ (k + 1) ≤ (1 - (α / C₀) / ((k : ℝ) + β)) * Γ k +
        (α * A / C₀) / ((k : ℝ) + β) ^ (1 + 1 : ℝ) := by
      intro k hk
      have hr := kl_case1_rec hk₀ hα hβ hC₀ (fun m hm ↦ hτeq ▸ hεle m hm)
        (fun m hm ↦ hτeq ▸ hkl m hm) k hk
      rwa [hγeq, Real.rpow_one, show (5 * (1 : ℝ) - 3) / 2 + 1 = 1 + 1 by norm_num] at hr
    exact (rate_lemma_part_a_eventually hk₀ hΓ0 hβ (by positivity : 0 < α * A / C₀)
      one_pos ((one_lt_div hC₀).mpr hCα) hrec1).2
  · intro hτeq hγlt
    by_cases hγ35 : 3 / 5 < γ
    · have hrec2 : ∀ k ≥ k₀, Γ (k + 1) ≤ (1 - (α / C₀) / ((k : ℝ) + β) ^ γ) * Γ k +
          (α * A / C₀) / ((k : ℝ) + β) ^ ((7 * γ - 3) / 2) := by
        intro k hk
        have hr := kl_case1_rec hk₀ hα hβ hC₀ (fun m hm ↦ hτeq ▸ hεle m hm)
          (fun m hm ↦ hτeq ▸ hkl m hm) k hk
        rwa [show (5 * γ - 3) / 2 + γ = (7 * γ - 3) / 2 by ring] at hr
      have hrate := (rate_lemma_part_b_eventually hk₀ hΓ0 hβ
        (by positivity : 0 < α * A / C₀) (div_pos hα hC₀) ⟨by linarith [hγ.1], hγlt⟩
        (by linarith : γ < (7 * γ - 3) / 2) hrec2).2
      simpa [show γ - (7 * γ - 3) / 2 = -((5 * γ - 3) / 2) by ring] using hrate
    · have hΓ_bd : ∀ k ≥ k₀, Γ k ≤ Γ k₀ := fun k hk ↦ by
        induction k, hk using Nat.le_induction with
        | base => exact le_rfl
        | succ m hm ih => exact (hΓdec m hm).trans ih
      rw [Asymptotics.isBigO_iff]; refine ⟨Γ k₀, ?_⟩
      filter_upwards [eventually_ge_atTop k₀] with k hk
      have hrpow1 := Real.one_le_rpow (Nat.one_le_cast.mpr (hk₀.trans hk))
        (show 0 ≤ -((5 * γ - 3) / 2) by linarith)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hΓ0 k hk),
        abs_of_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (hk₀.trans hk)) _)]
      exact (hΓ_bd k hk).trans (by nlinarith [hΓ0 k₀ le_rfl, hrpow1])
  · exact fun hγlt hτeq ↦ kl_subcase2_2 hk₀ hα hβ hγ hγlt hτ hτeq hC₀ hA hΓ0 hΓdec hε0 hεle hkl
  · exact fun hγlt hτgt ↦ kl_subcase2_3 hk₀ hα hβ hγ hγlt hτ hτgt hC₀ hA hΓ0 hΓdec hε0 hεle hkl
  · exact fun _ hτ1 hν_gt hτlt ↦
      kl_subcase2_1 hk₀ hα hβ hγ hτ hτ1 hν_gt hτlt hC₀ hA hΓ0 hΓdec hε0 hεle hkl

/-- Index-shift transfer for `O(k ^ (-q))`: if `‖x (k - 1) - xStar‖ ≤ K * Γ k` for `k ≥ k₀`
and `Γ =O[atTop] (fun k ↦ (k : ℝ) ^ (-q))` with `0 ≤ q`, then
`(fun t ↦ ‖x t - xStar‖) =O[atTop] (fun t ↦ (t : ℝ) ^ (-q))`. -/
theorem norm_sub_bigO_of_gamma_bigO {E : Type*} [SeminormedAddCommGroup E]
    {x : ℕ → E} {xStar : E} {Γ : ℕ → ℝ} {K q : ℝ} {k₀ : ℕ}
    (hq : 0 ≤ q) (hbound : ∀ k ≥ k₀, ‖x (k - 1) - xStar‖ ≤ K * Γ k)
    (hΓ : Γ =O[atTop] (fun k : ℕ ↦ (k : ℝ) ^ (-q))) :
    (fun t : ℕ ↦ ‖x t - xStar‖) =O[atTop] (fun t : ℕ ↦ (t : ℝ) ^ (-q)) := by
  obtain ⟨C, hC0, hC⟩ := Asymptotics.isBigO_iff'.mp hΓ
  obtain ⟨N, hN⟩ := hC.exists_forall_of_atTop
  rw [Asymptotics.isBigO_iff]; refine ⟨|K| * C, ?_⟩
  filter_upwards [eventually_ge_atTop (max k₀ (max N 1))] with t ht
  have hk0 : k₀ ≤ t + 1 := (le_max_left _ _).trans (ht.trans (Nat.le_succ t))
  have hkN : N ≤ t + 1 :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (ht.trans (Nat.le_succ t))
  have ht_pos : 0 < (t : ℝ) :=
    Nat.cast_pos.mpr (((le_max_right _ _).trans (le_max_right _ _)).trans ht)
  have h1 := hbound (t + 1) hk0; simp only [Nat.add_sub_cancel] at h1
  have hpos1 : 0 < ((t + 1 : ℕ) : ℝ) ^ (-q) :=
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.succ_pos t)) (-q)
  have h2' : |Γ (t + 1)| ≤ C * ((t + 1 : ℕ) : ℝ) ^ (-q) := by
    simpa only [Real.norm_eq_abs, abs_of_pos hpos1] using hN (t + 1) hkN
  have hpow : ((t + 1 : ℕ) : ℝ) ^ (-q) ≤ (t : ℝ) ^ (-q) :=
    Real.rpow_le_rpow_of_nonpos ht_pos (by push_cast; linarith) (neg_nonpos.mpr hq)
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos ht_pos (-q))]
  calc
    ‖x t - xStar‖ ≤ K * Γ (t + 1) := h1
    _ ≤ |K| * |Γ (t + 1)| := (le_abs_self (K * Γ (t + 1))).trans_eq (abs_mul K (Γ (t + 1)))
    _ ≤ |K| * (C * ((t + 1 : ℕ) : ℝ) ^ (-q)) := mul_le_mul_of_nonneg_left h2' (abs_nonneg K)
    _ ≤ |K| * (C * (t : ℝ) ^ (-q)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hC0.le) (abs_nonneg K)
    _ = |K| * C * (t : ℝ) ^ (-q) := by ring

end Papers.arxiv_2110_04926
