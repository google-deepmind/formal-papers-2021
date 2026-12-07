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

public import Papers.arxiv_2110_04926.LimitPointKL
public import Papers.arxiv_2110_04926.StepSizeRate
public import Papers.arxiv_2110_04926.WeakConvergence
public import Papers.arxiv_2110_04926.ProximalPoint

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Strong Limit-Point Convergence and Convergence Rates Under the KL Inequality

Section 4.1 (`(C)`) non-descent KL finite-length and rate engine, strong convergence and
convergence rates for Random Reshuffling (`RR`) and Incremental Gradient (`IG`), and deterministic
strong convergence and rates for the Shuffled Proximal Point Method from Xiao Li, Andre Milzarek,
and Junwen Qiu, *Convergence of Random Reshuffling Under The Kurdyka-{\L}ojasiewicz Inequality*
(`arXiv:2110.04926v4`).

## Main declarations

* `Papers.arxiv_2110_04926.approx_descent_strong_convergence_of_uniform_kl`,
  `Papers.arxiv_2110_04926.approx_descent_convergence_polyStepSchedule`,
  `Papers.arxiv_2110_04926.approx_descent_rate_of_hasKLExponentAt`,
  `Papers.arxiv_2110_04926.approx_descent_convergence_and_rate_polyStepSchedule`: general
  non-descent KL finite-length, strong convergence, and convergence-rate engine.
* `Papers.arxiv_2110_04926.rr_strong_convergence_of_uniform_kl`,
  `Papers.arxiv_2110_04926.rr_strong_convergence_kl`,
  `Papers.arxiv_2110_04926.rr_strong_convergence_kl_eventually`,
  `Papers.arxiv_2110_04926.ig_strong_convergence_kl`,
  `Papers.arxiv_2110_04926.rr_convergence_polyStepSchedule`,
  `Papers.arxiv_2110_04926.ig_convergence_polyStepSchedule`,
  `Papers.arxiv_2110_04926.rr_convergence_rate_polyStepSchedule`,
  `Papers.arxiv_2110_04926.ig_convergence_rate_polyStepSchedule`: strong convergence and
  polynomial-step convergence rates for Random Reshuffling and Incremental Gradient.
* `Papers.arxiv_2110_04926.ppm_convergence_and_rate_polyStepSchedule`: deterministic strong
  convergence and convergence rate for the Shuffled Proximal Point Method.

## Source correspondence

From `shuffling_kl_v10.tex`:

* `\label{sec:framework}` (`(C)`): `approx_descent_strong_convergence_of_uniform_kl`,
  `approx_descent_convergence_polyStepSchedule`, `approx_descent_rate_of_hasKLExponentAt`,
  `approx_descent_convergence_and_rate_polyStepSchedule`.
* `\label{thm:finite sum}`, `\label{eq:kl-step}`: `rr_strong_convergence_of_uniform_kl`,
  `rr_strong_convergence_kl`, `rr_strong_convergence_kl_eventually`, `ig_strong_convergence_kl`.
* `\label{cor:conv}`: `rr_convergence_polyStepSchedule`, `ig_convergence_polyStepSchedule`.
* `\label{thm:convergence rate}`: `rr_convergence_rate_polyStepSchedule`,
  `ig_convergence_rate_polyStepSchedule`.
* `\label{sec:prox point}`, `\label{coro:PPM}`: `ppm_convergence_and_rate_polyStepSchedule`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal RealInnerProductSpace

namespace Papers.arxiv_2110_04926

/-! ### General Non-Descent KL Strong Convergence and Rate Engine -/

section GeneralKLEngine

private lemma sqrt2_sub_pos : 0 < 1 - 1 / Real.sqrt 2 :=
  sub_pos.2 (div_lt_one (zero_lt_one.trans (by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num))) |>.2 (by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)))

private lemma LNa_le_inv_sqrt2 {N : ℕ} {L a : ℝ} (hN : 0 < N) (hL : 0 < L)
    (ha : a ≤ 1 / (Real.sqrt 2 * L * (N : ℝ))) : L * (N : ℝ) * a ≤ 1 / Real.sqrt 2 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN
  have h1 : a * (Real.sqrt 2 * L * (N : ℝ)) ≤ 1 :=
    (le_div_iff₀ (by positivity : 0 < Real.sqrt 2 * L * (N : ℝ))).1 ha
  exact (le_div_iff₀ (by positivity : 0 < Real.sqrt 2)).2 (by linarith)

private lemma exists_ofReal_lt_threshold {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ r : ℝ, r < η₀ → ENNReal.ofReal r < η := by
  rcases eq_or_ne η ⊤ with rfl | htop
  · exact ⟨1, zero_lt_one, fun _ _ ↦ ENNReal.ofReal_lt_top⟩
  · have hpos : 0 < η.toReal := ENNReal.toReal_pos hη.ne' htop
    exact ⟨η.toReal / 2, half_pos hpos, fun r hr ↦ by
      rw [← ENNReal.ofReal_toReal htop]
      exact (ENNReal.ofReal_lt_ofReal_iff hpos).2 (hr.trans (half_lt_self hpos))⟩

private lemma approx_descent_weaken {n N : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : ℕ → EuclideanSpace ℝ (Fin n)} {α : ℕ → ℝ}
    {L K_err : ℝ} {t₁ : ℕ} (hN : 0 < N) (hL : 0 < L)
    (hα_mem : ∀ t ≥ t₁, α t ∈ Set.Ioc 0 (1 / (Real.sqrt 2 * L * (N : ℝ))))
    (hdesc : ∀ t ≥ t₁,
      f (x t) ≤ f (x (t - 1)) - ((N : ℝ) * α t / 2) * ‖gradient f (x (t - 1))‖ ^ 2 -
        ((1 - L * (N : ℝ) * α t) / (2 * (N : ℝ) * α t)) * ‖x t - x (t - 1)‖ ^ 2 +
        K_err * α t ^ 3) :
    ∀ t ≥ t₁, f (x t) ≤ f (x (t - 1)) - ((N : ℝ) / 2) * α t * ‖gradient f (x (t - 1))‖ ^ 2 -
      ((0 : ℝ) / α t) * ‖x t - x (t - 1)‖ ^ 2 + K_err * α t ^ 3 := fun t ht ↦ by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN
  have hαt : 0 < α t := (hα_mem t ht).1
  have hLNα := LNa_le_inv_sqrt2 hN hL (hα_mem t ht).2
  have hnonneg : 0 ≤ ((1 - L * (N : ℝ) * α t) / (2 * (N : ℝ) * α t)) * ‖x t - x (t - 1)‖ ^ 2 :=
    mul_nonneg (div_nonneg (lt_of_lt_of_le sqrt2_sub_pos (sub_le_sub_left hLNα 1)).le
      (by positivity)) (sq_nonneg _)
  rw [zero_div, zero_mul, sub_zero]; linarith [hdesc t ht]

private lemma kl_tsum_bound_of_range {a b C₁ C₂ : ℝ} {g d e : ℕ → ℝ}
    (ha : 0 < a) (hb : 0 < b) (hC₂ : 0 ≤ C₂)
    (hg_nn : ∀ m, 0 ≤ g m) (hd_nn : ∀ m, 0 ≤ d m) (he_nn : ∀ m, 0 ≤ e m) (he_sum : Summable e)
    (hM : ∀ M : ℕ,
      a * ∑ m ∈ Finset.range M, g m + b * ∑ m ∈ Finset.range M, d m ≤
        C₁ + C₂ * ∑ m ∈ Finset.range M, e m) :
    Summable g ∧ Summable d ∧
      a * ∑' m : ℕ, g m + b * ∑' m : ℕ, d m ≤ C₁ + C₂ * ∑' m : ℕ, e m := by
  let Ctot : ℝ := C₁ + C₂ * ∑' m : ℕ, e m
  have hM_tot : ∀ M : ℕ,
      a * ∑ m ∈ Finset.range M, g m + b * ∑ m ∈ Finset.range M, d m ≤ Ctot := fun M ↦
    (hM M).trans (add_le_add_right (mul_le_mul_of_nonneg_left
      (he_sum.sum_le_tsum _ fun m _ ↦ he_nn m) hC₂) C₁)
  have hg_sum : Summable g := summable_of_sum_range_le (c := Ctot / a) hg_nn fun M ↦
    (le_div_iff₀' ha).2 (by linarith [hM_tot M, mul_nonneg hb.le (Finset.sum_nonneg
      fun m (_ : m ∈ Finset.range M) ↦ hd_nn m)])
  have hd_sum : Summable d := summable_of_sum_range_le (c := Ctot / b) hd_nn fun M ↦
    (le_div_iff₀' hb).2 (by linarith [hM_tot M, mul_nonneg ha.le (Finset.sum_nonneg
      fun m (_ : m ∈ Finset.range M) ↦ hg_nn m)])
  exact ⟨hg_sum, hd_sum, le_of_tendsto ((hg_sum.hasSum.tendsto_sum_nat.const_mul a).add
    (hd_sum.hasSum.tendsto_sum_nat.const_mul b)) (Eventually.of_forall hM_tot)⟩

private lemma auxTail_pos_of_pos {t₁ t : ℕ} {α : ℕ → ℝ} {K_err : ℝ}
    (hK : 0 < K_err) (ht₁ : 1 ≤ t₁) (hα_pos : ∀ s ≥ t₁, 0 < α s)
    (hα_cube : Summable (fun m : ℕ ↦ α (t₁ + m) ^ 3)) (ht : t₁ - 1 ≤ t) :
    0 < auxTail K_err 3 α t := by
  have hs := summable_pow_add_of_le hα_cube (by omega : t₁ ≤ t + 1)
  have h0 : α (t + 1) ^ 3 ≤ ∑' j : ℕ, α (t + 1 + j) ^ 3 := by
    simpa only [add_zero] using
      hs.le_tsum 0 (fun j _ ↦ pow_nonneg (hα_pos (t + 1 + j) (by omega)).le 3)
  rw [auxTail_apply]
  exact mul_pos hK (lt_of_lt_of_le (pow_pos (hα_pos (t + 1) (by omega)) 3) h0)

private lemma kl_step_bound_real {N_r L α cRho' ϑ δDiff du normGrad normDiff : ℝ}
    (hN : 0 < N_r) (hα : 0 < α) (hLNα : L * N_r * α ≤ 1 / Real.sqrt 2)
    (hϑ1 : ϑ < 1) (hδ_nn : 0 ≤ δDiff) (hcRho : 0 ≤ cRho') (hdu_pos : 0 < du)
    (hgrad_nn : 0 ≤ normGrad) (hdiff_nn : 0 ≤ normDiff)
    (hD : (N_r * α / 2) * normGrad ^ 2 +
      ((1 - L * N_r * α) / (2 * N_r * α)) * normDiff ^ 2 ≤
      cRho' * δDiff * (normGrad + du⁻¹)) :
    N_r * α * ϑ * normGrad + Real.sqrt (1 - 1 / Real.sqrt 2) * normDiff ≤
      (cRho' / (1 - ϑ)) * δDiff + N_r * α * (1 - ϑ) * du⁻¹ := by
  have h1LNα : 0 < 1 - L * N_r * α := lt_of_lt_of_le sqrt2_sub_pos (sub_le_sub_left hLNα 1)
  have hNa : 0 < N_r * α := mul_pos hN hα
  have h1ϑ : 0 < 1 - ϑ := sub_pos.2 hϑ1
  let a : ℝ := (Real.sqrt (N_r * α) / 2) * normGrad
  let b : ℝ := (Real.sqrt (1 - L * N_r * α) / (2 * Real.sqrt (N_r * α))) * normDiff
  have ha2 : 2 * a ^ 2 = (N_r * α / 2) * normGrad ^ 2 := by
    dsimp only [a]; rw [mul_pow, div_pow, Real.sq_sqrt hNa.le]; ring
  have hb2 : 2 * b ^ 2 = ((1 - L * N_r * α) / (2 * N_r * α)) * normDiff ^ 2 := by
    dsimp only [b]; rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt h1LNα.le, Real.sq_sqrt hNa.le]; ring
  have hS_sq : (a + b) ^ 2 ≤ cRho' * δDiff * (normGrad + du⁻¹) := by
    linarith [show (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) by nlinarith [sq_nonneg (a - b)], ha2, hb2, hD]
  let P : ℝ := (cRho' / (1 - ϑ)) * δDiff
  let Q : ℝ := N_r * α * (1 - ϑ) * (normGrad + du⁻¹)
  have hmul_eq : P * Q = N_r * α * (cRho' * δDiff * (normGrad + du⁻¹)) := by
    dsimp only [P, Q]; field_simp [h1ϑ.ne']
  have h4PQ : 4 * (N_r * α) * (a + b) ^ 2 ≤ 4 * (P * Q) :=
    (mul_le_mul_of_nonneg_left hS_sq (by positivity)).trans_eq (by rw [hmul_eq]; ring)
  have hlhs_sq : (2 * Real.sqrt (N_r * α) * (a + b)) ^ 2 = 4 * (N_r * α) * (a + b) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hNa.le]; ring
  have hPQ_sq : (2 * Real.sqrt (N_r * α) * (a + b)) ^ 2 ≤ (P + Q) ^ 2 := by
    nlinarith [sq_nonneg (P - Q), h4PQ, hlhs_sq]
  have hlin : 2 * Real.sqrt (N_r * α) * (a + b) ≤ P + Q :=
    (sq_le_sq₀ (mul_nonneg (by positivity) (add_nonneg (mul_nonneg (div_nonneg
      (Real.sqrt_nonneg _) zero_le_two) hgrad_nn) (mul_nonneg (div_nonneg (Real.sqrt_nonneg _)
      (by positivity)) hdiff_nn))) (by dsimp only [P, Q]; positivity)).1 hPQ_sq
  have hlhs_id : 2 * Real.sqrt (N_r * α) * (a + b) =
      N_r * α * normGrad + Real.sqrt (1 - L * N_r * α) * normDiff := by
    dsimp only [a, b]
    have hsq : Real.sqrt (N_r * α) * Real.sqrt (N_r * α) = N_r * α := Real.mul_self_sqrt hNa.le
    calc 2 * Real.sqrt (N_r * α) * ((Real.sqrt (N_r * α) / 2) * normGrad +
          (Real.sqrt (1 - L * N_r * α) / (2 * Real.sqrt (N_r * α))) * normDiff)
        = (Real.sqrt (N_r * α) * Real.sqrt (N_r * α)) * normGrad +
            (2 * Real.sqrt (N_r * α) / (2 * Real.sqrt (N_r * α))) *
              Real.sqrt (1 - L * N_r * α) * normDiff := by ring
      _ = N_r * α * normGrad + Real.sqrt (1 - L * N_r * α) * normDiff := by
          rw [hsq, div_self (by positivity : 2 * Real.sqrt (N_r * α) ≠ 0), one_mul]
  have hbar_mul : Real.sqrt (1 - 1 / Real.sqrt 2) * normDiff ≤
      Real.sqrt (1 - L * N_r * α) * normDiff :=
    mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (sub_le_sub_left hLNα 1)) hdiff_nn
  dsimp only [P, Q] at hlin; linarith [hlhs_id ▸ hlin, hbar_mul]

private lemma kl_finite_sum_bound_of_approx_descent {n N : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : ℕ → EuclideanSpace ℝ (Fin n)}
    {α : ℕ → ℝ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {L K_err fStar δ cRho : ℝ} {η_kl : ℝ≥0∞} {ϱ : ℝ → ℝ} {t₁ : ℕ}
    (hN : 0 < N) (hL : 0 < L) (hf_bdd : BddBelow (Set.range f))
    (hK_pos : 0 < K_err) (ht₁ : 1 ≤ t₁)
    (hα_mem : ∀ t ≥ t₁, α t ∈ Set.Ioc 0 (1 / (Real.sqrt 2 * L * (N : ℝ))))
    (hα_cube : Summable (fun m : ℕ ↦ α (t₁ + m) ^ 3))
    (hdesc : ∀ t ≥ t₁,
      f (x t) ≤ f (x (t - 1)) - ((N : ℝ) * α t / 2) * ‖gradient f (x (t - 1))‖ ^ 2 -
        ((1 - L * (N : ℝ) * α t) / (2 * (N : ℝ) * α t)) * ‖x t - x (t - 1)‖ ^ 2 +
        K_err * α t ^ 3)
    (hf_lim : Tendsto (fun t ↦ f (x t)) atTop (𝓝 fStar))
    (hC_inf : Tendsto (fun t ↦ Metric.infDist (x t) C) atTop (𝓝 0))
    (hδ : 0 < δ) (hDes : ϱ ∈ DesingularizingClass η_kl)
    (hqa : ∀ a ∈ klIoo η_kl, ∀ b ∈ klIoo η_kl, ENNReal.ofReal (a + b) < η_kl →
      (deriv ϱ (a + b))⁻¹ ≤ cRho * ((deriv ϱ a)⁻¹ + (deriv ϱ b)⁻¹))
    (hUniKL : ∀ y : EuclideanSpace ℝ (Fin n), Metric.infDist y C < δ →
      0 < |f y - fStar| → ENNReal.ofReal |f y - fStar| < η_kl →
      1 ≤ deriv ϱ |f y - fStar| * ‖gradient f y‖) :
    ∃ t₀ ≥ t₁ + 1,
      (∀ t ≥ t₀ - 1, 0 ≤ f (x t) - fStar + auxTail K_err 3 α t ∧
        auxTail K_err 3 α t ∈ klIoo η_kl) ∧
      (∀ ϑ ∈ Set.Ico (0 : ℝ) 1, ∀ k ≥ t₀, ∀ M : ℕ,
        (N : ℝ) * ϑ * ∑ m ∈ Finset.range M, α (k + m) * ‖gradient f (x (k + m - 1))‖ +
          Real.sqrt (1 - 1 / Real.sqrt 2) *
            ∑ m ∈ Finset.range M, ‖x (k + m) - x (k + m - 1)‖ ≤
          (max cRho 1 / (1 - ϑ)) * ϱ (f (x (k - 1)) - fStar + auxTail K_err 3 α (k - 1)) +
          (N : ℝ) * (1 - ϑ) *
            ∑ m ∈ Finset.range M, α (k + m) * (deriv ϱ (auxTail K_err 3 α (k + m - 1)))⁻¹) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN
  have hα_pos : ∀ t ≥ t₁, 0 < α t := fun t ht ↦ (hα_mem t ht).1
  have hLNa : ∀ t ≥ t₁, L * (N : ℝ) * α t ≤ 1 / Real.sqrt 2 :=
    fun t ht ↦ LNa_le_inv_sqrt2 hN hL (hα_mem t ht).2
  have h1LNα_pos : ∀ t ≥ t₁, 0 < 1 - L * (N : ℝ) * α t :=
    fun t ht ↦ lt_of_lt_of_le sqrt2_sub_pos (sub_le_sub_left (hLNa t ht) 1)
  obtain ⟨_, _, ⟨fStar', hf_lim', _, hfStar'_le⟩, _⟩ :=
    tendsto_obj_of_approx_descent (q := 3) ht₁ hf_bdd (by positivity) le_rfl hK_pos.le
      hα_pos hα_cube (approx_descent_weaken hN hL hα_mem hdesc)
  rw [tendsto_nhds_unique hf_lim' hf_lim] at hfStar'_le
  let u : ℕ → ℝ := auxTail K_err 3 α; let Δ : ℕ → ℝ := fun t ↦ f (x t) - fStar + u t
  let δSeq : ℕ → ℝ := fun t ↦ ϱ (Δ t)
  have hΔ_nonneg : ∀ t ≥ t₁ - 1, 0 ≤ Δ t :=
    fun t ht ↦ by dsimp only [Δ, u]; linarith [hfStar'_le t ht]
  have hΔ_step : ∀ t ≥ t₁, ((N : ℝ) * α t / 2) * ‖gradient f (x (t - 1))‖ ^ 2 +
      ((1 - L * (N : ℝ) * α t) / (2 * (N : ℝ) * α t)) * ‖x t - x (t - 1)‖ ^ 2 ≤
      Δ (t - 1) - Δ t := fun t ht ↦ by
    have htail := auxTail_sub_one_eq K_err ht₁ hα_cube ht; dsimp only [Δ, u]; linarith [hdesc t ht]
  obtain ⟨η₀, hη₀_pos, hofReal_lt⟩ := exists_ofReal_lt_threshold hDes.1
  have habs_lim : Tendsto (fun t ↦ |f (x t) - fStar| + u t) atTop (𝓝 0) := by
    have hs := hf_lim.sub (tendsto_const_nhds (x := fStar))
    rw [sub_self] at hs; simpa only [abs_zero, add_zero] using hs.abs.add
      (tendsto_auxTail_zero K_err hα_cube)
  obtain ⟨N₁, hN₁⟩ := (hC_inf.eventually (gt_mem_nhds hδ)).exists_forall_of_atTop
  obtain ⟨N₂, hN₂⟩ := (habs_lim.eventually (gt_mem_nhds hη₀_pos)).exists_forall_of_atTop
  let t₀ : ℕ := max (t₁ + 1) (max N₁ N₂ + 1)
  have hu_kl : ∀ t ≥ t₀ - 1, u t ∈ klIoo η_kl := fun t ht ↦
    ⟨auxTail_pos_of_pos hK_pos ht₁ hα_pos hα_cube (by omega),
      hofReal_lt _ ((le_add_of_nonneg_left (abs_nonneg _)).trans_lt (hN₂ t (by omega)))⟩
  refine ⟨t₀, le_max_left _ _, fun t ht ↦ ⟨hΔ_nonneg t (by omega), hu_kl t ht⟩,
    fun ϑ hϑ k hk M ↦ ?_⟩
  let cRho' : ℝ := max cRho 1; have hcRho_ge1 : 1 ≤ cRho' := le_max_right _ _
  have hstep_m : ∀ m : ℕ, (N : ℝ) * ϑ * (α (k + m) * ‖gradient f (x (k + m - 1))‖) +
      Real.sqrt (1 - 1 / Real.sqrt 2) * ‖x (k + m) - x (k + m - 1)‖ ≤
      (cRho' / (1 - ϑ)) * (δSeq (k + m - 1) - δSeq (k + m)) +
      (N : ℝ) * (1 - ϑ) * (α (k + m) * (deriv ϱ (u (k + m - 1)))⁻¹) := fun m ↦ by
    let t : ℕ := k + m; have hαt : 0 < α t := hα_pos t (by omega)
    have h1LNα : 0 < 1 - L * (N : ℝ) * α t := h1LNα_pos t (by omega)
    have hu_mem : u (t - 1) ∈ klIoo η_kl := hu_kl (t - 1) (by omega)
    have hd_u_pos : 0 < deriv ϱ (u (t - 1)) := hDes.2.2.2.2.2.2 _ hu_mem
    have hΔm_nn : 0 ≤ Δ (t - 1) := hΔ_nonneg (t - 1) (by omega)
    have hΔt_nn : 0 ≤ Δ t := hΔ_nonneg t (by omega)
    have hsum_mem : |f (x (t - 1)) - fStar| + u (t - 1) ∈ klIoo η_kl :=
      ⟨lt_of_lt_of_le hu_mem.1 (le_add_of_nonneg_left (abs_nonneg _)),
        hofReal_lt _ (hN₂ (t - 1) (by omega))⟩
    have hΔm_le_sum : Δ (t - 1) ≤ |f (x (t - 1)) - fStar| + u (t - 1) := by
      dsimp only [Δ]; linarith [le_abs_self (f (x (t - 1)) - fStar)]
    have hΔt_kl : Δ t ∈ klIco η_kl := ⟨hΔt_nn, (ENNReal.ofReal_le_ofReal (show Δ t ≤
      |f (x t) - fStar| + u t by dsimp only [Δ]; linarith [le_abs_self (f (x t) - fStar)])).trans_lt
      (hofReal_lt _ (hN₂ t (by omega)))⟩
    have hΔm_kl : Δ (t - 1) ∈ klIco η_kl :=
      ⟨hΔm_nn, (ENNReal.ofReal_le_ofReal hΔm_le_sum).trans_lt hsum_mem.2⟩
    let D : ℝ := ((N : ℝ) * α t / 2) * ‖gradient f (x (t - 1))‖ ^ 2 +
      ((1 - L * (N : ℝ) * α t) / (2 * (N : ℝ) * α t)) * ‖x t - x (t - 1)‖ ^ 2
    have hD_le : D ≤ Δ (t - 1) - Δ t := hΔ_step t (by omega)
    have hΔ_mono : Δ t ≤ Δ (t - 1) := by
      have : 0 ≤ D := by positivity
      linarith
    have hδ_diff_nn : 0 ≤ δSeq (t - 1) - δSeq t := sub_nonneg.2
      ((strictMonoOn_of_mem_desingularizingClass hDes).monotoneOn hΔt_kl hΔm_kl hΔ_mono)
    by_cases hD0 : D ≤ 0
    · have hD_eq0 : D = 0 := le_antisymm hD0 (by positivity)
      have ha1 : 0 ≤ ((N : ℝ) * α t / 2) * ‖gradient f (x (t - 1))‖ ^ 2 := by positivity
      have ha2 : 0 ≤ ((1 - L * (N : ℝ) * α t) / (2 * (N : ℝ) * α t)) * ‖x t - x (t - 1)‖ ^ 2 := by
        positivity
      have hg0 : ‖gradient f (x (t - 1))‖ = 0 := sq_eq_zero_iff.1 ((mul_eq_zero.1
        (show ((N : ℝ) * α t / 2) * ‖gradient f (x (t - 1))‖ ^ 2 = 0 by
          dsimp only [D] at hD_eq0; linarith)).resolve_left (by positivity))
      have hx0 : ‖x t - x (t - 1)‖ = 0 := sq_eq_zero_iff.1 ((mul_eq_zero.1
        (show ((1 - L * (N : ℝ) * α t) / (2 * (N : ℝ) * α t)) * ‖x t - x (t - 1)‖ ^ 2 = 0 by
          dsimp only [D] at hD_eq0; linarith)).resolve_left (by positivity))
      rw [hg0, hx0, mul_zero, mul_zero, mul_zero, add_zero]
      exact add_nonneg (mul_nonneg (div_nonneg (zero_le_one.trans hcRho_ge1) (sub_pos.2 hϑ.2).le)
        hδ_diff_nn) (mul_nonneg (mul_nonneg (by positivity) (sub_pos.2 hϑ.2).le)
        (mul_nonneg hαt.le (inv_pos.2 hd_u_pos).le))
    · have hD_pos : 0 < D := lt_of_not_ge hD0
      have hΔm_oo : Δ (t - 1) ∈ klIoo η_kl := ⟨by linarith, hΔm_kl.2⟩
      have hconc_D : D * deriv ϱ (|f (x (t - 1)) - fStar| + u (t - 1)) ≤ δSeq (t - 1) - δSeq t := by
        rw [mul_comm]
        exact (mul_le_mul (antitoneOn_deriv_of_mem_desingularizingClass hDes hΔm_oo hsum_mem
          hΔm_le_sum) hD_le hD_pos.le (hDes.2.2.2.2.2.2 _ hΔm_oo).le).trans
          (mul_sub_le_sub_of_mem_desingularizingClass hDes hΔt_nn hΔ_mono hΔm_oo)
      have hinv_le : (deriv ϱ (|f (x (t - 1)) - fStar| + u (t - 1)))⁻¹ ≤
          cRho' * (‖gradient f (x (t - 1))‖ + (deriv ϱ (u (t - 1)))⁻¹) := by
        by_cases hfz : |f (x (t - 1)) - fStar| = 0
        · rw [hfz, zero_add]
          exact (show (deriv ϱ (u (t - 1)))⁻¹ ≤
              1 * (‖gradient f (x (t - 1))‖ + (deriv ϱ (u (t - 1)))⁻¹) by
            linarith [norm_nonneg (gradient f (x (t - 1)))]).trans (mul_le_mul_of_nonneg_right
              hcRho_ge1 (add_nonneg (norm_nonneg _) (inv_pos.2 hd_u_pos).le))
        · have hf_pos : 0 < |f (x (t - 1)) - fStar| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hfz)
          have hf_oo : |f (x (t - 1)) - fStar| ∈ klIoo η_kl := ⟨hf_pos, (ENNReal.ofReal_le_ofReal
            (le_add_of_nonneg_right hu_mem.1.le)).trans_lt hsum_mem.2⟩
          have hd_f_pos : 0 < deriv ϱ |f (x (t - 1)) - fStar| := hDes.2.2.2.2.2.2 _ hf_oo
          have hinv_f : (deriv ϱ |f (x (t - 1)) - fStar|)⁻¹ ≤ ‖gradient f (x (t - 1))‖ := by
            rw [inv_le_iff_one_le_mul₀ hd_f_pos, mul_comm]
            exact hUniKL (x (t - 1)) (hN₁ (t - 1) (by omega)) hf_pos hf_oo.2
          exact (hqa _ hf_oo _ hu_mem hsum_mem.2).trans (mul_le_mul (le_max_left _ _)
            (add_le_add hinv_f le_rfl) (add_nonneg (inv_pos.2 hd_f_pos).le
            (inv_pos.2 hd_u_pos).le) (zero_le_one.trans hcRho_ge1))
      simpa only [mul_assoc, mul_left_comm] using kl_step_bound_real hNpos hαt (hLNa t (by omega))
        hϑ.2 hδ_diff_nn (zero_le_one.trans hcRho_ge1) hd_u_pos (norm_nonneg _) (norm_nonneg _)
        ((((le_mul_inv_iff₀ (hDes.2.2.2.2.2.2 _ hsum_mem)).2 hconc_D).trans
          (mul_le_mul_of_nonneg_left hinv_le hδ_diff_nn)).trans_eq (by ring))
  have hsum := Finset.sum_le_sum fun m (_ : m ∈ Finset.range M) ↦ hstep_m m
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have hδM_nn : 0 ≤ δSeq (k - 1 + M) := hDes.2.1 _ ⟨hΔ_nonneg (k - 1 + M) (by omega),
    (ENNReal.ofReal_le_ofReal (by dsimp only [Δ]; linarith [le_abs_self (f (x (k - 1 + M)) -
      fStar)])).trans_lt (hofReal_lt _ (hN₂ _ (by omega)))⟩
  have htele_le : (cRho' / (1 - ϑ)) * ∑ m ∈ Finset.range M, (δSeq (k + m - 1) - δSeq (k + m)) ≤
      (cRho' / (1 - ϑ)) * δSeq (k - 1) := by
    rw [Finset.sum_congr rfl fun m _ ↦ by
        rw [show k + m - 1 = (k - 1) + m by omega, show k + m = (k - 1) + (m + 1) by omega],
      show ∑ m ∈ Finset.range M, (δSeq ((k - 1) + m) - δSeq ((k - 1) + (m + 1))) =
        δSeq (k - 1) - δSeq (k - 1 + M) by
        simpa using Finset.sum_range_sub' (fun j : ℕ ↦ δSeq ((k - 1) + j)) M]
    exact mul_le_mul_of_nonneg_left (by linarith)
      (div_nonneg (zero_le_one.trans hcRho_ge1) (sub_pos.2 hϑ.2).le)
  have hgrad_mul : (N : ℝ) * ϑ * ∑ m ∈ Finset.range M, α (k + m) * ‖gradient f (x (k + m - 1))‖ =
      ∑ m ∈ Finset.range M, (N : ℝ) * ϑ * (α (k + m) * ‖gradient f (x (k + m - 1))‖) :=
    Finset.mul_sum _ _ _
  linarith

/-- General finite-length and strong limit-point convergence theorem from approximate descent
and a uniformized quasi-additive KL inequality. -/
theorem approx_descent_strong_convergence_of_uniform_kl {n N : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : ℕ → EuclideanSpace ℝ (Fin n)}
    {α : ℕ → ℝ} {L K_err δ : ℝ} {η_kl : ℝ≥0∞} {ϱ : ℝ → ℝ} {t₁ t₂ : ℕ}
    (hN : 0 < N) (hL : 0 < L) (hf_diff : Differentiable ℝ f) (hf_bdd : BddBelow (Set.range f))
    (hLip : ∀ y z : EuclideanSpace ℝ (Fin n), ‖gradient f y - gradient f z‖ ≤ L * ‖y - z‖)
    (hB1 : SatisfiesAssumptionB1 x) (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂) (hK_nonneg : 0 ≤ K_err)
    (hα_mem : ∀ t ≥ t₁, α t ∈ Set.Ioc 0 (1 / (Real.sqrt 2 * L * (N : ℝ))))
    (hα_div : ¬ Summable (fun m : ℕ ↦ α (t₁ + m)))
    (hα_cube : Summable (fun m : ℕ ↦ α (t₁ + m) ^ 3))
    (hdesc : ∀ t ≥ t₁,
      f (x t) ≤ f (x (t - 1)) - ((N : ℝ) * α t / 2) * ‖gradient f (x (t - 1))‖ ^ 2 -
        ((1 - L * (N : ℝ) * α t) / (2 * (N : ℝ) * α t)) * ‖x t - x (t - 1)‖ ^ 2 +
        K_err * α t ^ 3)
    (hstep : ∃ cStep ≥ 0, ∀ t ≥ t₁, ‖x t - x (t - 1)‖ ≤ cStep * α t)
    (hδ : 0 < δ) (hϱ : ϱ ∈ QuasiAdditiveClass η_kl)
    (hUniKL : ∀ xBar ∈ accumPointSet x, ∀ y : EuclideanSpace ℝ (Fin n),
      Metric.infDist y (accumPointSet x) < δ →
      0 < |f y - f xBar| → ENNReal.ofReal |f y - f xBar| < η_kl →
      1 ≤ deriv ϱ |f y - f xBar| * ‖gradient f y‖)
    (hkl_step : Summable (fun m : ℕ ↦ α (t₂ + m) * (deriv ϱ (∑' j : ℕ, α (t₂ + m + j) ^ 3))⁻¹)) :
    Summable (fun t : ℕ ↦ α (t + 1) * ‖gradient f (x t)‖) ∧
      Summable (fun t : ℕ ↦ ‖x (t + 1) - x t‖) ∧
      ∃ xStar ∈ critSet f, Tendsto x atTop (𝓝 xStar) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN
  have hα_pos : ∀ t ≥ t₁, 0 < α t := fun t ht ↦ (hα_mem t ht).1
  let K_pos : ℝ := max K_err 1
  have hK_pos : 0 < K_pos := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hdesc_pos : ∀ t ≥ t₁,
      f (x t) ≤ f (x (t - 1)) - ((N : ℝ) * α t / 2) * ‖gradient f (x (t - 1))‖ ^ 2 -
        ((1 - L * (N : ℝ) * α t) / (2 * (N : ℝ) * α t)) * ‖x t - x (t - 1)‖ ^ 2 +
        K_pos * α t ^ 3 := fun t ht ↦ by
    linarith [hdesc t ht, mul_le_mul_of_nonneg_right (le_max_left K_err 1)
      (pow_nonneg (hα_pos t ht).le 3)]
  have hdesc_weak := approx_descent_weaken hN hL hα_mem hdesc
  obtain ⟨_, _, ⟨fStar, hf_lim, _, _⟩, _⟩ := tendsto_obj_of_approx_descent (q := 3) ht₁ hf_bdd
    (by positivity) le_rfl hK_nonneg hα_pos hα_cube hdesc_weak
  obtain ⟨_, hcrit⟩ := tendsto_norm_gradient_zero_of_approx_descent (q := 3) ht₁ hf_bdd
    (half_pos hNpos) le_rfl hK_nonneg hL.le hLip hα_pos hα_div hα_cube hdesc_weak hstep
  obtain ⟨⟨xBar₀, hxBar₀⟩, _, hcrit', hconst, hC_inf⟩ :=
    accumPointSet_properties hf_diff.continuous hB1 hf_lim hcrit
  have hUniKL_fStar : ∀ y : EuclideanSpace ℝ (Fin n), Metric.infDist y (accumPointSet x) < δ →
      0 < |f y - fStar| → ENNReal.ofReal |f y - fStar| < η_kl →
      1 ≤ deriv ϱ |f y - fStar| * ‖gradient f y‖ := fun y hy hpos hlt ↦ by
    rw [← hconst xBar₀ hxBar₀] at hpos hlt ⊢; exact hUniKL xBar₀ hxBar₀ y hy hpos hlt
  rcases hϱ with ⟨hDes, cRho, hcRho, hqa⟩
  obtain ⟨t₀, _, _, hbound⟩ := kl_finite_sum_bound_of_approx_descent hN hL hf_bdd hK_pos ht₁
    hα_mem hα_cube hdesc_pos hf_lim hC_inf hδ hDes hqa hUniKL_fStar
  obtain ⟨M_sc, _, s₀, hs₀, hscale⟩ :=
    exists_inv_deriv_mul_le_of_mem_quasiAdditiveClass ⟨hDes, cRho, hcRho, hqa⟩ hK_pos
  have hs_lim : Tendsto (fun t ↦ ∑' j : ℕ, α (t + j) ^ 3) atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    exact (tendsto_auxTail_zero 1 hα_cube).congr fun t ↦ by rw [auxTail_apply, one_mul]
  obtain ⟨N₃, hN₃⟩ := (Filter.Eventually.and (eventually_ge_atTop t₁)
    (hs_lim.eventually (gt_mem_nhds hs₀)) |>.mono fun t ⟨ht, hlt⟩ ↦ (⟨by
      have hpos := auxTail_pos_of_pos one_pos ht₁ hα_pos hα_cube (by omega : t₁ - 1 ≤ t - 1)
      rwa [auxTail_apply, one_mul, Nat.sub_add_cancel (by omega : 1 ≤ t)] at hpos, hlt⟩ :
        ∑' j : ℕ, α (t + j) ^ 3 ∈ Set.Ioo 0 s₀)).exists_forall_of_atTop
  let k : ℕ := max t₀ (max t₂ N₃)
  have he_nn : ∀ m : ℕ, 0 ≤ α (k + m) * (deriv ϱ (auxTail K_pos 3 α (k + m - 1)))⁻¹ := fun m ↦ by
    have hKm := (hscale _ (hN₃ (k + m) (by omega))).2.1
    rw [auxTail_apply, show k + m - 1 + 1 = k + m by omega]
    exact mul_nonneg (hα_pos (k + m) (by omega)).le (inv_pos.2 (hDes.2.2.2.2.2.2 _ hKm)).le
  have hk_sum_err : Summable (fun m : ℕ ↦
      α (k + m) * (deriv ϱ (auxTail K_pos 3 α (k + m - 1)))⁻¹) := by
    refine Summable.of_nonneg_of_le he_nn (fun m ↦ ?_)
      (((summable_nat_add_iff (k - t₂)).2 hkl_step).mul_left M_sc)
    have hsc := (hscale _ (hN₃ (k + m) (by omega))).2.2
    rw [auxTail_apply, show k + m - 1 + 1 = k + m by omega,
      show t₂ + (m + (k - t₂)) = k + m by omega, mul_left_comm]
    exact mul_le_mul_of_nonneg_left hsc (hα_pos (k + m) (by omega)).le
  obtain ⟨hgrad_shift, hstep_shift, _⟩ := kl_tsum_bound_of_range
    (a := (N : ℝ) * (1 / 2 : ℝ)) (b := Real.sqrt (1 - 1 / Real.sqrt 2))
    (C₁ := (max cRho 1 / (1 - (1 / 2 : ℝ))) *
      ϱ (f (x (k - 1)) - fStar + auxTail K_pos 3 α (k - 1)))
    (C₂ := (N : ℝ) * (1 - (1 / 2 : ℝ))) (by positivity) (Real.sqrt_pos.2 sqrt2_sub_pos)
    (by positivity) (fun m ↦ mul_nonneg (hα_pos (k + m) (by omega)).le (norm_nonneg _))
    (fun _ ↦ norm_nonneg _) he_nn hk_sum_err
    (hbound (1 / 2) ⟨by norm_num, by norm_num⟩ k (le_max_left _ _))
  have hstep_all : Summable (fun t : ℕ ↦ ‖x (t + 1) - x t‖) := (summable_nat_add_iff (k - 1)).1
    (hstep_shift.congr fun m ↦ by
      rw [show k + m - 1 = m + (k - 1) by omega, show k + m = m + (k - 1) + 1 by omega])
  obtain ⟨xStar, hxStar_lim⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist
    (hstep_all.congr fun t ↦ by rw [Nat.succ_eq_add_one, dist_eq_norm' (x t) (x (t + 1))]))
  exact ⟨(summable_nat_add_iff (k - 1)).1 (hgrad_shift.congr fun m ↦ by
      rw [show k + m - 1 = m + (k - 1) by omega, show k + m = m + (k - 1) + 1 by omega]),
    hstep_all, xStar, hcrit' (mem_accumPointSet_iff.2 ⟨id, strictMono_id, hxStar_lim⟩), hxStar_lim⟩

/-- Finite-length and strong limit-point convergence theorem for polynomial step sizes
`polyStepSchedule α β γ` under approximate descent and assumption `(B.3)`. -/
theorem approx_descent_convergence_polyStepSchedule {n N : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : ℕ → EuclideanSpace ℝ (Fin n)}
    {L K_err α β γ : ℝ} {t₁_in : ℕ}
    (hN : 0 < N) (hL : 0 < L) (hf_diff : Differentiable ℝ f) (hf_bdd : BddBelow (Set.range f))
    (hLip : ∀ y z : EuclideanSpace ℝ (Fin n), ‖gradient f y - gradient f z‖ ≤ L * ‖y - z‖)
    (hB1 : SatisfiesAssumptionB1 x) (hB3 : SatisfiesAssumptionB3 f x)
    (hα : 0 < α) (hβ : 0 ≤ β) (hγ : γ ∈ Set.Ioc (1 / 2 : ℝ) 1)
    (ht₁_in : 1 ≤ t₁_in) (hK_nonneg : 0 ≤ K_err)
    (hdesc : ∀ t ≥ t₁_in,
      f (x t) ≤ f (x (t - 1)) -
        ((N : ℝ) * polyStepSchedule α β γ t / 2) * ‖gradient f (x (t - 1))‖ ^ 2 -
        ((1 - L * (N : ℝ) * polyStepSchedule α β γ t) /
          (2 * (N : ℝ) * polyStepSchedule α β γ t)) * ‖x t - x (t - 1)‖ ^ 2 +
        K_err * polyStepSchedule α β γ t ^ 3)
    (hstep : ∃ cStep ≥ 0, ∀ t ≥ t₁_in, ‖x t - x (t - 1)‖ ≤ cStep * polyStepSchedule α β γ t) :
    Summable (fun t : ℕ ↦ polyStepSchedule α β γ (t + 1) * ‖gradient f (x t)‖) ∧
      Summable (fun t : ℕ ↦ ‖x (t + 1) - x t‖) ∧
      ∃ xStar ∈ critSet f, Tendsto x atTop (𝓝 xStar) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN; let αk : ℕ → ℝ := polyStepSchedule α β γ
  obtain ⟨t_ioc, _, hα_ioc⟩ := exists_polyStepSchedule_mem_Ioc (γ := γ) hα hβ (by linarith [hγ.1])
    (by positivity : 0 < 1 / (Real.sqrt 2 * L * (N : ℝ)))
  let t₁ : ℕ := max t₁_in t_ioc; have ht₁ : 1 ≤ t₁ := le_trans ht₁_in (le_max_left _ _)
  have hα_mem : ∀ t ≥ t₁, αk t ∈ Set.Ioc 0 (1 / (Real.sqrt 2 * L * (N : ℝ))) :=
    fun t ht ↦ hα_ioc t ((le_max_right t₁_in t_ioc).trans ht)
  have hα_div : ¬ Summable (fun m : ℕ ↦ αk (t₁ + m)) :=
    not_summable_polyStepSchedule_shift hα hβ hγ.2 ht₁
  have hα_cube : Summable (fun m : ℕ ↦ αk (t₁ + m) ^ 3) :=
    summable_cube_polyStepSchedule_shift hα hβ (by linarith [hγ.1]) ht₁
  have hdesc₁ : ∀ t ≥ t₁, f (x t) ≤ f (x (t - 1)) - ((N : ℝ) * αk t / 2) *
      ‖gradient f (x (t - 1))‖ ^ 2 - ((1 - L * (N : ℝ) * αk t) / (2 * (N : ℝ) * αk t)) *
      ‖x t - x (t - 1)‖ ^ 2 + K_err * αk t ^ 3 :=
    fun t ht ↦ hdesc t ((le_max_left t₁_in t_ioc).trans ht)
  obtain ⟨cStep, hcStep, hstep₁⟩ := hstep
  have hstep' : ∃ cStep ≥ 0, ∀ t ≥ t₁, ‖x t - x (t - 1)‖ ≤ cStep * αk t :=
    ⟨cStep, hcStep, fun t ht ↦ hstep₁ t ((le_max_left t₁_in t_ioc).trans ht)⟩
  have hα_pos : ∀ t ≥ t₁, 0 < αk t := fun t ht ↦ (hα_mem t ht).1
  have hdesc_weak := approx_descent_weaken hN hL hα_mem hdesc₁
  obtain ⟨_, _, ⟨fStar, hf_lim, _, _⟩, _⟩ := tendsto_obj_of_approx_descent (q := 3) ht₁ hf_bdd
    (by positivity) le_rfl hK_nonneg hα_pos hα_cube hdesc_weak
  obtain ⟨_, hcrit⟩ := tendsto_norm_gradient_zero_of_approx_descent (q := 3) ht₁ hf_bdd
    (half_pos hNpos) le_rfl hK_nonneg hL.le hLip hα_pos hα_div hα_cube hdesc_weak hstep'
  obtain ⟨hne, hcomp, _, hconst, _⟩ := accumPointSet_properties hf_diff.continuous hB1 hf_lim hcrit
  obtain ⟨δ, hδ, η₀, hη₀, c₀, hc₀, θ₀, hθ₀, _, hUniKL₀⟩ :=
    exists_uniform_kl_lojasiewicz hcomp hne hconst (satisfiesAssumptionB3_iff.1 hB3)
  let θBar : ℝ := max θ₀ (1 - (2 * γ - 1) / 4)
  have hθBar_pos : 0 < θBar :=
    lt_of_lt_of_le (by linarith [hγ.1, hγ.2] : (0 : ℝ) < 1 - (2 * γ - 1) / 4) (le_max_right _ _)
  have hθBar_lt1 : θBar < 1 := max_lt hθ₀.2 (by linarith [hγ.1])
  let cBar : ℝ := c₀ * (1 - θ₀) / (1 - θBar)
  have hcBar_pos : 0 < cBar := div_pos (mul_pos hc₀ (sub_pos.2 hθ₀.2)) (sub_pos.2 hθBar_lt1)
  let η₁ : ℝ := min η₀ 1; have hη₁_pos : 0 < η₁ := lt_min hη₀ zero_lt_one
  let ϱ := lojasiewiczFun cBar θBar
  have hUniKL_bar : ∀ xBar ∈ accumPointSet x, ∀ y : EuclideanSpace ℝ (Fin n),
      Metric.infDist y (accumPointSet x) < δ →
      0 < |f y - f xBar| → ENNReal.ofReal |f y - f xBar| < ENNReal.ofReal η₁ →
      1 ≤ deriv ϱ |f y - f xBar| * ‖gradient f y‖ := fun xBar hxBar y hy_dist hpos hlt ↦ by
    have hlt_real : |f y - f xBar| < η₁ := (ENNReal.ofReal_lt_ofReal_iff hη₁_pos).1 hlt
    have hce : c₀ * (1 - θ₀) = cBar * (1 - θBar) := by
      dsimp only [cBar]; field_simp [(sub_pos.2 hθBar_lt1).ne']
    have hderiv_le : deriv (lojasiewiczFun c₀ θ₀) |f y - f xBar| ≤ deriv ϱ |f y - f xBar| := by
      rw [deriv_lojasiewiczFun hθ₀.2 hpos, deriv_lojasiewiczFun hθBar_lt1 hpos, hce]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hpos
        (hlt_real.trans_le (min_le_right _ _)).le (neg_le_neg (le_max_left _ _)))
        (mul_pos hcBar_pos (sub_pos.2 hθBar_lt1)).le
    exact (hUniKL₀ xBar hxBar y hy_dist hpos (hlt_real.trans_le (min_le_left _ _))).trans
      (mul_le_mul_of_nonneg_right hderiv_le (norm_nonneg _))
  obtain ⟨htail_sum_all, _, _, _, _⟩ := polyStepSchedule_tail_rpow_summable_and_bounds
    ⟨hθBar_pos, hθBar_lt1.le⟩ hα hβ ⟨(div_lt_iff₀ (by linarith)).2
      (by nlinarith [hγ.1, le_max_right θ₀ (1 - (2 * γ - 1) / 4)]), hγ.2⟩
  have hs_sum : ∀ m : ℕ, Summable (fun j : ℕ ↦ αk (1 + m + j) ^ 3) := fun m ↦
    ((summable_nat_add_iff m).2 (summable_cube_polyStepSchedule_shift (γ := γ) hα hβ
      (by linarith [hγ.1]) (le_refl 1))).congr fun j ↦ by
        dsimp only [αk]; rw [show 1 + (j + m) = 1 + m + j by omega]
  have hkl_step : Summable (fun m : ℕ ↦
      αk (1 + m) * (deriv ϱ (∑' j : ℕ, αk (1 + m + j) ^ 3))⁻¹) := by
    rw [show (fun m : ℕ ↦ αk (1 + m) * (deriv ϱ (∑' j : ℕ, αk (1 + m + j) ^ 3))⁻¹) =
        fun m : ℕ ↦ (cBar * (1 - θBar))⁻¹ *
          (αk (1 + m) * (∑' j : ℕ, αk (1 + m + j) ^ 3) ^ θBar) from funext fun m ↦ by
      have hs_pos : 0 < ∑' j : ℕ, αk (1 + m + j) ^ 3 :=
        lt_of_lt_of_le (pow_pos (polyStepSchedule_pos hα hβ (by omega)) 3)
          ((hs_sum m).le_tsum 0 fun j _ ↦ pow_nonneg (polyStepSchedule_pos hα hβ (by omega)).le 3)
      rw [deriv_lojasiewiczFun hθBar_lt1 hs_pos, mul_inv, Real.rpow_neg hs_pos.le, inv_inv]; ring]
    exact (htail_sum_all 1 (le_refl 1)).mul_left _
  exact approx_descent_strong_convergence_of_uniform_kl hN hL hf_diff hf_bdd hLip hB1 ht₁
    (le_refl 1) hK_nonneg hα_mem hα_div hα_cube hdesc₁ hstep' hδ
    (lojasiewiczClass_subset_quasiAdditiveClass (ENNReal.ofReal_pos.2 hη₁_pos)
      (lojasiewiczFun_mem_lojasiewiczClass hcBar_pos ⟨hθBar_pos.le, hθBar_lt1⟩))
    hUniKL_bar hkl_step

private lemma rate_of_hasKLExponentWithConstAt {n N : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : ℕ → EuclideanSpace ℝ (Fin n)}
    {xStar : EuclideanSpace ℝ (Fin n)} {L K_err α β γ τ c' : ℝ} {t₁_in : ℕ}
    (hN : 0 < N) (hL : 0 < L) (hf_diff : Differentiable ℝ f) (hf_bdd : BddBelow (Set.range f))
    (hα : 0 < α) (hβ : 0 ≤ β) (hγ : γ ∈ Set.Ioc (1 / 2 : ℝ) 1)
    (ht₁_in : 1 ≤ t₁_in) (hK_nonneg : 0 ≤ K_err)
    (hdesc : ∀ t ≥ t₁_in,
      f (x t) ≤ f (x (t - 1)) -
        ((N : ℝ) * polyStepSchedule α β γ t / 2) * ‖gradient f (x (t - 1))‖ ^ 2 -
        ((1 - L * (N : ℝ) * polyStepSchedule α β γ t) /
          (2 * (N : ℝ) * polyStepSchedule α β γ t)) * ‖x t - x (t - 1)‖ ^ 2 +
        K_err * polyStepSchedule α β γ t ^ 3)
    (hx_lim : Tendsto x atTop (𝓝 xStar))
    (hτ : τ ∈ Set.Ico (1 / 2 : ℝ) 1) (hc' : 0 < c')
    (hτ_gt : (1 - γ) / (3 * γ - 1) < τ)
    (hKL_tau : HasKLExponentWithConstAt f xStar τ c') :
    (τ = 1 / 2 → γ = 1 → 2 * c' ^ 2 / (N : ℝ) < α →
      (fun t : ℕ ↦ ‖x t - xStar‖) =O[atTop] (fun t : ℕ ↦ (t : ℝ) ^ (-1 : ℝ))) ∧
    (γ < 1 → τ = γ / (3 * γ - 1) →
      (fun t : ℕ ↦ ‖x t - xStar‖) =O[atTop] (fun t : ℕ ↦ (t : ℝ) ^ (-(2 * γ - 1)))) ∧
    (γ < 1 → γ / (3 * γ - 1) < τ →
      (fun t : ℕ ↦ ‖x t - xStar‖) =O[atTop]
        (fun t : ℕ ↦ (t : ℝ) ^ (-((1 - τ) * (1 - γ) / (2 * τ - 1))))) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN; let αk : ℕ → ℝ := polyStepSchedule α β γ
  obtain ⟨t_ioc, _, hα_ioc⟩ := exists_polyStepSchedule_mem_Ioc (γ := γ) hα hβ
    (by linarith [hγ.1]) (by positivity : 0 < 1 / (Real.sqrt 2 * L * (N : ℝ)))
  let t₁ : ℕ := max t₁_in t_ioc; have ht₁ : 1 ≤ t₁ := le_trans ht₁_in (le_max_left _ _)
  have hα_mem : ∀ t ≥ t₁, αk t ∈ Set.Ioc 0 (1 / (Real.sqrt 2 * L * (N : ℝ))) :=
    fun t ht ↦ hα_ioc t ((le_max_right t₁_in t_ioc).trans ht)
  have hα_pos : ∀ t ≥ t₁, 0 < αk t := fun t ht ↦ (hα_mem t ht).1
  have hα_cube : Summable (fun m : ℕ ↦ αk (t₁ + m) ^ 3) :=
    summable_cube_polyStepSchedule_shift hα hβ (by linarith [hγ.1]) ht₁
  let K_pos : ℝ := K_err + 1
  have hK_pos : 0 < K_pos := by linarith
  have hdesc_pos : ∀ t ≥ t₁, f (x t) ≤ f (x (t - 1)) - ((N : ℝ) * αk t / 2) *
      ‖gradient f (x (t - 1))‖ ^ 2 - ((1 - L * (N : ℝ) * αk t) / (2 * (N : ℝ) * αk t)) *
      ‖x t - x (t - 1)‖ ^ 2 + K_pos * αk t ^ 3 := fun t ht ↦ by
    have hK_le : K_err * αk t ^ 3 ≤ K_pos * αk t ^ 3 :=
      mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (hα_pos t ht).le 3)
    linarith [hdesc t ((le_max_left t₁_in t_ioc).trans ht)]
  obtain ⟨_, _, η_kl, hη_kl, U, hU, hSat⟩ := hKL_tau
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hU
  let ϱ := lojasiewiczFun c' τ
  obtain ⟨hDes, hqa_one⟩ := mem_quasiAdditiveClass_one_of_mem_lojasiewiczClass hη_kl
    (lojasiewiczFun_mem_lojasiewiczClass hc' ⟨by linarith [hτ.1], hτ.2⟩)
  have hUniKL : ∀ y : EuclideanSpace ℝ (Fin n), Metric.infDist y {xStar} < δ →
      0 < |f y - f xStar| → ENNReal.ofReal |f y - f xStar| < η_kl →
      1 ≤ deriv ϱ |f y - f xStar| * ‖gradient f y‖ := fun y hy hpos hlt ↦ by
    rw [Metric.infDist_singleton] at hy; exact hSat.2 y (hball hy) hpos hlt
  have hf_lim : Tendsto (fun t ↦ f (x t)) atTop (𝓝 (f xStar)) :=
    (hf_diff.continuous.tendsto xStar).comp hx_lim
  have hC_inf : Tendsto (fun t ↦ Metric.infDist (x t) {xStar}) atTop (𝓝 0) :=
    (tendsto_iff_dist_tendsto_zero.1 hx_lim).congr fun t ↦ Metric.infDist_singleton.symm
  obtain ⟨t₀, _, hdom, hbound⟩ := kl_finite_sum_bound_of_approx_descent hN hL hf_bdd hK_pos ht₁
    hα_mem hα_cube hdesc_pos hf_lim hC_inf hδ hDes hqa_one hUniKL
  obtain ⟨N_ball, hN_ball⟩ := (hC_inf.eventually (gt_mem_nhds hδ)).exists_forall_of_atTop
  obtain ⟨η₀, hη₀_pos, hofReal_lt⟩ := exists_ofReal_lt_threshold hη_kl
  have habs_lim : Tendsto (fun t ↦ |f (x t) - f xStar|) atTop (𝓝 0) := by
    have hs := hf_lim.sub (tendsto_const_nhds (x := f xStar))
    rw [sub_self] at hs; simpa only [abs_zero] using hs.abs
  obtain ⟨N_f, hN_f⟩ := (habs_lim.eventually (gt_mem_nhds hη₀_pos)).exists_forall_of_atTop
  let k₀ : ℕ := max t₀ (max N_ball N_f + 1); have hk₀_1 : 1 ≤ k₀ := by omega
  have hτ_pos : 0 < τ := by linarith [hτ.1]
  have h1τ_pos : 0 < 1 - τ := sub_pos.2 hτ.2
  have hγ_tail : γ ∈ Set.Ioc ((1 + τ) / (1 + 3 * τ)) 1 :=
    ⟨(div_lt_iff₀ (by linarith)).2
      (by linarith [(div_lt_iff₀ (by linarith [hγ.1] : 0 < 3 * γ - 1)).1 hτ_gt]), hγ.2⟩
  obtain ⟨htail_sum_all, _, _, aHigh, haHigh, htail_le⟩ :=
    polyStepSchedule_tail_rpow_summable_and_bounds ⟨hτ_pos, hτ.2.le⟩ hα hβ hγ_tail
  let u : ℕ → ℝ := auxTail K_pos 3 αk; let Δ : ℕ → ℝ := fun t ↦ f (x t) - f xStar + u t
  let c_tail : ℝ := (c' * (1 - τ))⁻¹ * K_pos ^ τ
  have herr_eq : ∀ k ≥ k₀, ∀ m : ℕ, αk (k + m) * (deriv ϱ (u (k + m - 1)))⁻¹ =
      c_tail * (αk (k + m) * (∑' j : ℕ, αk (k + m + j) ^ 3) ^ τ) := fun k hk m ↦ by
    have hu_mem : u (k + m - 1) ∈ klIoo η_kl := (hdom (k + m - 1) (by omega)).2
    have htail_eq : u (k + m - 1) = K_pos * ∑' j : ℕ, αk (k + m + j) ^ 3 := by
      dsimp only [u]; rw [auxTail_apply, show k + m - 1 + 1 = k + m by omega]
    have hs_pos : 0 < ∑' j : ℕ, αk (k + m + j) ^ 3 :=
      pos_of_mul_pos_right (htail_eq ▸ hu_mem.1) hK_pos.le
    rw [deriv_lojasiewiczFun hτ.2 hu_mem.1, htail_eq, mul_inv,
      Real.rpow_neg (mul_nonneg hK_pos.le hs_pos.le), inv_inv, Real.mul_rpow hK_pos.le hs_pos.le]
    dsimp only [c_tail]; ring
  have herr_sum : ∀ k ≥ k₀,
      Summable (fun m : ℕ ↦ αk (k + m) * (deriv ϱ (u (k + m - 1)))⁻¹) := fun k hk ↦ by
    rw [show (fun m : ℕ ↦ αk (k + m) * (deriv ϱ (u (k + m - 1)))⁻¹) =
      fun m : ℕ ↦ c_tail * (αk (k + m) * (∑' j : ℕ, αk (k + m + j) ^ 3) ^ τ) from
      funext (herr_eq k hk)]
    exact (((summable_nat_add_iff (k - k₀)).2 (htail_sum_all k₀ hk₀_1)).congr fun m ↦ by
      rw [show k₀ + (m + (k - k₀)) = k + m by omega]).mul_left _
  let barTheta : ℝ := Real.sqrt (1 - 1 / Real.sqrt 2)
  have hbar_pos : 0 < barTheta := Real.sqrt_pos.2 sqrt2_sub_pos
  have hseries_all : ∀ k ≥ k₀,
      Summable (fun m : ℕ ↦ αk (k + m) * ‖gradient f (x (k + m - 1))‖) ∧
      Summable (fun m : ℕ ↦ ‖x (k + m) - x (k + m - 1)‖) ∧
      ((N : ℝ) / 2) * ∑' m : ℕ, αk (k + m) * ‖gradient f (x (k + m - 1))‖ +
          barTheta * ∑' m : ℕ, ‖x (k + m) - x (k + m - 1)‖ ≤
        2 * ϱ (Δ (k - 1)) +
          ((N : ℝ) / 2) * ∑' m : ℕ, αk (k + m) * (deriv ϱ (u (k + m - 1)))⁻¹ := fun k hk ↦
    kl_tsum_bound_of_range (half_pos hNpos) hbar_pos (half_pos hNpos).le
      (fun m ↦ mul_nonneg (hα_pos (k + m) (by omega)).le (norm_nonneg _))
      (fun _ ↦ norm_nonneg _)
      (fun m ↦ mul_nonneg (hα_pos (k + m) (by omega)).le
        (inv_pos.2 (hDes.2.2.2.2.2.2 _ (hdom (k + m - 1) (by omega)).2)).le)
      (herr_sum k hk) fun M ↦ by
        have h1 := hbound (1 / 2) ⟨by norm_num, by norm_num⟩ k (by omega) M
        rwa [show max (1 : ℝ) 1 / (1 - (1 / 2 : ℝ)) = 2 by norm_num,
          show (N : ℝ) * (1 / 2 : ℝ) = (N : ℝ) / 2 by ring,
          show (N : ℝ) * (1 - (1 / 2 : ℝ)) = (N : ℝ) / 2 by ring] at h1
  let Γ : ℕ → ℝ := fun k ↦
    ∑' m : ℕ, αk (k + m) * (‖gradient f (x (k + m - 1))‖ + (deriv ϱ (u (k + m - 1)))⁻¹) +
      (2 * barTheta / (N : ℝ)) * ∑' m : ℕ, ‖x (k + m) - x (k + m - 1)‖
  let ε : ℕ → ℝ := fun k ↦ 2 * ∑' m : ℕ, αk (k + m) * (deriv ϱ (u (k + m - 1)))⁻¹
  have hΓ_nn : ∀ k ≥ k₀, 0 ≤ Γ k := fun k hk ↦ add_nonneg (tsum_nonneg fun m ↦
    mul_nonneg (hα_pos (k + m) (by omega)).le (add_nonneg (norm_nonneg _)
      (inv_pos.2 (hDes.2.2.2.2.2.2 _ (hdom (k + m - 1) (by omega)).2)).le))
    (mul_nonneg (by positivity) (tsum_nonneg fun _ ↦ norm_nonneg _))
  have hΓ_dec_and_diff : ∀ k ≥ k₀, Γ (k + 1) ≤ Γ k ∧
      ‖gradient f (x (k - 1))‖ + (deriv ϱ (u (k - 1)))⁻¹ ≤ (Γ k - Γ (k + 1)) / αk k := fun k hk ↦ by
    obtain ⟨hg_k, hx_k, _⟩ := hseries_all k hk
    have hsplit1 :
        ∑' m : ℕ, αk (k + m) * (‖gradient f (x (k + m - 1))‖ + (deriv ϱ (u (k + m - 1)))⁻¹) =
          αk k * (‖gradient f (x (k - 1))‖ + (deriv ϱ (u (k - 1)))⁻¹) +
          ∑' m : ℕ, αk (k + 1 + m) *
            (‖gradient f (x (k + 1 + m - 1))‖ + (deriv ϱ (u (k + 1 + m - 1)))⁻¹) := by
      rw [((hg_k.add (herr_sum k hk)).congr fun m ↦ by ring).tsum_eq_zero_add, add_zero]
      congr 1; exact tsum_congr fun m ↦ by rw [show k + (m + 1) = k + 1 + m by omega]
    have hsplit2 : ∑' m : ℕ, ‖x (k + m) - x (k + m - 1)‖ =
        ‖x k - x (k - 1)‖ + ∑' m : ℕ, ‖x (k + 1 + m) - x (k + 1 + m - 1)‖ := by
      rw [hx_k.tsum_eq_zero_add, add_zero]
      congr 1; exact tsum_congr fun m ↦ by rw [show k + (m + 1) = k + 1 + m by omega]
    have hdiff_ge : αk k * (‖gradient f (x (k - 1))‖ + (deriv ϱ (u (k - 1)))⁻¹) ≤
        Γ k - Γ (k + 1) := by
      dsimp only [Γ]; rw [hsplit1, hsplit2]
      linarith [show (0 : ℝ) ≤ (2 * barTheta / (N : ℝ)) * ‖x k - x (k - 1)‖ by positivity]
    have hαk_pos : 0 < αk k := hα_pos k (by omega)
    have hrhs_nn : 0 ≤ αk k * (‖gradient f (x (k - 1))‖ + (deriv ϱ (u (k - 1)))⁻¹) :=
      mul_nonneg hαk_pos.le (add_nonneg (norm_nonneg _)
        (inv_pos.2 (hDes.2.2.2.2.2.2 _ (hdom (k - 1) (by omega)).2)).le)
    exact ⟨by linarith, (le_div_iff₀ hαk_pos).2 (by linarith)⟩
  let C₀ : ℝ := (4 / (N : ℝ)) * (c' * (c' * (1 - τ)) ^ ((1 - τ) / τ))
  let A : ℝ := 2 * c_tail * aHigh
  have hε_nn : ∀ k ≥ k₀, 0 ≤ ε k := fun k hk ↦ mul_nonneg zero_le_two (tsum_nonneg fun m ↦
    mul_nonneg (hα_pos (k + m) (by omega)).le
      (inv_pos.2 (hDes.2.2.2.2.2.2 _ (hdom (k + m - 1) (by omega)).2)).le)
  have hε_le : ∀ k ≥ k₀, ε k ≤ A / ((k : ℝ) + β) ^ ((1 + 3 * τ) * γ - (1 + τ)) := fun k hk ↦ by
    dsimp only [ε, A]; rw [tsum_congr (herr_eq k hk), tsum_mul_left]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (htail_le k (hk₀_1.trans hk)).2
      (by positivity)) zero_le_two).trans_eq (by ring)
  have hkl_rec : ∀ k ≥ k₀,
      Γ k ≤ C₀ * ((Γ k - Γ (k + 1)) / αk k) ^ ((1 - τ) / τ) + ε k := fun k hk ↦ by
    obtain ⟨hg_k, _, hsum_k⟩ := hseries_all k hk
    have hΓ_eq : Γ k =
        (∑' m : ℕ, αk (k + m) * ‖gradient f (x (k + m - 1))‖ +
          ∑' m : ℕ, αk (k + m) * (deriv ϱ (u (k + m - 1)))⁻¹) +
          (2 * barTheta / (N : ℝ)) * ∑' m : ℕ, ‖x (k + m) - x (k + m - 1)‖ := by
      dsimp only [Γ]; rw [← hg_k.tsum_add (herr_sum k hk)]
      congr 1; exact tsum_congr fun m ↦ by ring
    have hΓ_ub : Γ k ≤ (4 / (N : ℝ)) * ϱ (Δ (k - 1)) + ε k := by
      have hmul := mul_le_mul_of_nonneg_left hsum_k (by positivity : 0 ≤ 2 / (N : ℝ))
      have hlhs : (2 / (N : ℝ)) * (((N : ℝ) / 2) *
            ∑' m : ℕ, αk (k + m) * ‖gradient f (x (k + m - 1))‖ +
            barTheta * ∑' m : ℕ, ‖x (k + m) - x (k + m - 1)‖) =
          ∑' m : ℕ, αk (k + m) * ‖gradient f (x (k + m - 1))‖ +
            (2 * barTheta / (N : ℝ)) * ∑' m : ℕ, ‖x (k + m) - x (k + m - 1)‖ := by
        field_simp [hNpos.ne']
      have hrhs : (2 / (N : ℝ)) * (2 * ϱ (Δ (k - 1)) +
            ((N : ℝ) / 2) * ∑' m : ℕ, αk (k + m) * (deriv ϱ (u (k + m - 1)))⁻¹) =
          (4 / (N : ℝ)) * ϱ (Δ (k - 1)) +
            ∑' m : ℕ, αk (k + m) * (deriv ϱ (u (k + m - 1)))⁻¹ := by
        field_simp [hNpos.ne']; ring
      rw [hlhs, hrhs] at hmul; dsimp only [ε]; linarith
    have hΔ_nn : 0 ≤ Δ (k - 1) := (hdom (k - 1) (by omega)).1
    have hu_mem : u (k - 1) ∈ klIoo η_kl := (hdom (k - 1) (by omega)).2
    let z : ℝ := |f (x (k - 1)) - f xStar| + u (k - 1)
    have hz_pos : 0 < z := lt_of_lt_of_le hu_mem.1 (le_add_of_nonneg_left (abs_nonneg _))
    have hϱ_le_z : ϱ (Δ (k - 1)) ≤ c' * z ^ (1 - τ) := by
      rw [show ϱ (Δ (k - 1)) = c' * (Δ (k - 1)) ^ (1 - τ) from lojasiewiczFun_of_nonneg hΔ_nn]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hΔ_nn
        (by dsimp only [Δ, z]; linarith [le_abs_self (f (x (k - 1)) - f xStar)]) h1τ_pos.le) hc'.le
    have hinv_z : (deriv ϱ z)⁻¹ ≤ ‖gradient f (x (k - 1))‖ + (deriv ϱ (u (k - 1)))⁻¹ := by
      by_cases hfz : |f (x (k - 1)) - f xStar| = 0
      · rw [show z = u (k - 1) by dsimp only [z]; rw [hfz, zero_add]]
        linarith [norm_nonneg (gradient f (x (k - 1)))]
      · have hf_pos : 0 < |f (x (k - 1)) - f xStar| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hfz)
        have hd_f_pos : 0 < deriv ϱ |f (x (k - 1)) - f xStar| := by
          rw [deriv_lojasiewiczFun hτ.2 hf_pos]; positivity
        have hinv_f : (deriv ϱ |f (x (k - 1)) - f xStar|)⁻¹ ≤ ‖gradient f (x (k - 1))‖ := by
          rw [inv_le_iff_one_le_mul₀ hd_f_pos, mul_comm]
          exact hUniKL (x (k - 1)) (hN_ball (k - 1) (by omega)) hf_pos
            (hofReal_lt _ (hN_f (k - 1) (by omega)))
        have hsub := (mem_quasiAdditiveClass_one_of_mem_lojasiewiczClass ENNReal.zero_lt_top
          (lojasiewiczFun_mem_lojasiewiczClass hc' ⟨by linarith [hτ.1], hτ.2⟩)).2
          _ ⟨hf_pos, ENNReal.ofReal_lt_top⟩ _ ⟨hu_mem.1, ENNReal.ofReal_lt_top⟩
          ENNReal.ofReal_lt_top
        rw [one_mul] at hsub; dsimp only [z]; linarith
    have hd_z : (deriv ϱ z)⁻¹ = (c' * (1 - τ))⁻¹ * z ^ τ := by
      rw [deriv_lojasiewiczFun hτ.2 hz_pos, mul_inv, Real.rpow_neg hz_pos.le, inv_inv]
    have hz_d_pos : 0 < (deriv ϱ z)⁻¹ := by rw [hd_z]; positivity
    have hpow_z : c' * z ^ (1 - τ) =
        c' * (c' * (1 - τ)) ^ ((1 - τ) / τ) * ((deriv ϱ z)⁻¹) ^ ((1 - τ) / τ) := by
      have hz_eq : z ^ τ = (c' * (1 - τ)) * (deriv ϱ z)⁻¹ := by
        rw [hd_z, ← mul_assoc, mul_inv_cancel₀ (mul_pos hc' h1τ_pos).ne', one_mul]
      rw [show z ^ (1 - τ) = (z ^ τ) ^ ((1 - τ) / τ) by
          rw [← Real.rpow_mul hz_pos.le, mul_div_cancel₀ _ hτ_pos.ne'],
        hz_eq, Real.mul_rpow (mul_pos hc' h1τ_pos).le hz_d_pos.le, mul_assoc]
    have hϱ_diff : (4 / (N : ℝ)) * ϱ (Δ (k - 1)) ≤
        C₀ * ((Γ k - Γ (k + 1)) / αk k) ^ ((1 - τ) / τ) :=
      (mul_le_mul_of_nonneg_left hϱ_le_z (by positivity)).trans
        ((by rw [hpow_z]; dsimp only [C₀]; ring :
          (4 / (N : ℝ)) * (c' * z ^ (1 - τ)) = C₀ * ((deriv ϱ z)⁻¹) ^ ((1 - τ) / τ)).symm ▸
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hz_d_pos.le
            (hinv_z.trans (hΓ_dec_and_diff k hk).2) (div_nonneg h1τ_pos.le hτ_pos.le))
            (by positivity))
    linarith
  obtain ⟨hbigO_1, _, hbigO_3, hbigO_4⟩ :=
    gamma_bigO_of_kl_recursion hk₀_1 hα hβ hγ hτ (by positivity) (by positivity) hΓ_nn
      (fun k hk ↦ (hΓ_dec_and_diff k hk).1) hε_nn hε_le hkl_rec
  have hdist_bound : ∀ k ≥ k₀, ‖x (k - 1) - xStar‖ ≤ ((N : ℝ) / (2 * barTheta)) * Γ k :=
    fun k hk ↦ by
      obtain ⟨_, hx_k, _⟩ := hseries_all k hk
      have hdist0 := dist_le_tsum_dist_of_tendsto₀ (hx_k.congr fun m ↦ by
        rw [Nat.succ_eq_add_one, dist_eq_norm', Function.comp_apply, Function.comp_apply,
          show m + 1 + (k - 1) = k + m by omega, show m + (k - 1) = k + m - 1 by omega])
        (hx_lim.comp (tendsto_add_atTop_nat (k - 1)))
      dsimp only [Function.comp_def] at hdist0
      rw [zero_add, dist_eq_norm, tsum_congr fun m ↦ by
        rw [Nat.succ_eq_add_one, dist_eq_norm', show m + 1 + (k - 1) = k + m by omega,
          show m + (k - 1) = k + m - 1 by omega]] at hdist0
      have hle_gamma : (2 * barTheta / (N : ℝ)) * ∑' m : ℕ, ‖x (k + m) - x (k + m - 1)‖ ≤ Γ k :=
        le_add_of_nonneg_left (tsum_nonneg fun m ↦ mul_nonneg (hα_pos (k + m) (by omega)).le
          (add_nonneg (norm_nonneg _)
            (inv_pos.2 (hDes.2.2.2.2.2.2 _ (hdom (k + m - 1) (by omega)).2)).le))
      have h1 := mul_le_mul_of_nonneg_left hle_gamma (by positivity : 0 ≤ (N : ℝ) / (2 * barTheta))
      have hlhs : ((N : ℝ) / (2 * barTheta)) *
            ((2 * barTheta / (N : ℝ)) * ∑' m : ℕ, ‖x (k + m) - x (k + m - 1)‖) =
          ∑' m : ℕ, ‖x (k + m) - x (k + m - 1)‖ := by field_simp [hNpos.ne', hbar_pos.ne']
      linarith
  refine ⟨fun hτ12 hγ1 hC ↦ ?_, fun hγlt hτeq ↦ ?_, fun hγlt hτgt ↦ ?_⟩
  · have hC₀_eq : C₀ = 2 * c' ^ 2 / (N : ℝ) := by
      dsimp only [C₀]; rw [hτ12]; norm_num [Real.rpow_one]; ring
    exact norm_sub_bigO_of_gamma_bigO zero_le_one hdist_bound (hbigO_1 hτ12 hγ1 (hC₀_eq ▸ hC))
  · exact norm_sub_bigO_of_gamma_bigO (by linarith [hγ.1]) hdist_bound (hbigO_3 hγlt hτeq)
  · have h2τ1 : 0 < 2 * τ - 1 := by
      have h1 : (1 : ℝ) / 2 < γ / (3 * γ - 1) := by
        rw [lt_div_iff₀ (by linarith [hγ.1])]; linarith [hγ.1]
      linarith [h1.trans hτgt]
    exact norm_sub_bigO_of_gamma_bigO (div_nonneg (mul_nonneg h1τ_pos.le (sub_nonneg.2 hγ.2))
      h2τ1.le) hdist_bound (hbigO_4.1 hγlt hτgt)

/-- General convergence rate theorem under a Łojasiewicz exponent `θ` at the limit point `xStar`
for polynomial step sizes `polyStepSchedule α β γ`. -/
theorem approx_descent_rate_of_hasKLExponentAt {n N : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : ℕ → EuclideanSpace ℝ (Fin n)}
    {xStar : EuclideanSpace ℝ (Fin n)} {L K_err α β γ θ : ℝ} {t₁_in : ℕ}
    (hN : 0 < N) (hL : 0 < L) (hf_diff : Differentiable ℝ f) (hf_bdd : BddBelow (Set.range f))
    (hα : 0 < α) (hβ : 0 ≤ β) (hγ : γ ∈ Set.Ioc (1 / 2 : ℝ) 1)
    (ht₁_in : 1 ≤ t₁_in) (hK_nonneg : 0 ≤ K_err)
    (hdesc : ∀ t ≥ t₁_in,
      f (x t) ≤ f (x (t - 1)) -
        ((N : ℝ) * polyStepSchedule α β γ t / 2) * ‖gradient f (x (t - 1))‖ ^ 2 -
        ((1 - L * (N : ℝ) * polyStepSchedule α β γ t) /
          (2 * (N : ℝ) * polyStepSchedule α β γ t)) * ‖x t - x (t - 1)‖ ^ 2 +
        K_err * polyStepSchedule α β γ t ^ 3)
    (hx_lim : Tendsto x atTop (𝓝 xStar))
    (hKL : HasKLExponentAt f xStar θ) :
    (θ < γ / (3 * γ - 1) →
      (fun t : ℕ ↦ ‖x t - xStar‖) =O[atTop] (fun t : ℕ ↦ (t : ℝ) ^ (-(2 * γ - 1)))) ∧
    (γ / (3 * γ - 1) ≤ θ → γ < 1 →
      (fun t : ℕ ↦ ‖x t - xStar‖) =O[atTop]
        (fun t : ℕ ↦ (t : ℝ) ^ (-((1 - θ) * (1 - γ) / (2 * θ - 1))))) ∧
    (∀ c : ℝ, θ = 1 / 2 → γ = 1 →
      HasKLExponentWithConstAt f xStar (1 / 2) c → 2 * c ^ 2 / (N : ℝ) < α →
      (fun t : ℕ ↦ ‖x t - xStar‖) =O[atTop] (fun t : ℕ ↦ (t : ℝ) ^ (-1 : ℝ))) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN
  have ⟨_, _, hKL₀⟩ := hKL
  refine ⟨fun hθlt ↦ ?_, fun hθge hγlt ↦ ?_, fun c _ hγ1 hKLc hC ↦ ?_⟩
  · rcases lt_or_eq_of_le hγ.2 with hγlt | rfl
    · let τ : ℝ := γ / (3 * γ - 1); have h3γ : 0 < 3 * γ - 1 := by linarith [hγ.1]
      have hτ_ge : 1 / 2 < τ := by dsimp only [τ]; rw [lt_div_iff₀ h3γ]; linarith [hγlt]
      have hτ_lt1 : τ < 1 := by dsimp only [τ]; rw [div_lt_one h3γ]; linarith [hγ.1]
      obtain ⟨c', hc', hKL'⟩ := hKL.mono hθlt.le hτ_lt1
      exact (rate_of_hasKLExponentWithConstAt hN hL hf_diff hf_bdd hα hβ hγ ht₁_in hK_nonneg
        hdesc hx_lim ⟨hτ_ge.le, hτ_lt1⟩ hc'
        (div_lt_div_of_pos_right (by linarith [hγ.1]) h3γ) hKL').2.1 hγlt rfl
    · rw [show (1 : ℝ) / (3 * 1 - 1) = 1 / 2 by norm_num] at hθlt
      let c' : ℝ := Real.sqrt ((N : ℝ) * α / 4)
      have hc' : 0 < c' := Real.sqrt_pos.2 (by positivity)
      have hC' : 2 * c' ^ 2 / (N : ℝ) < α := by
        rw [Real.sq_sqrt (by positivity)]
        have : 2 * ((N : ℝ) * α / 4) / (N : ℝ) = α / 2 := by field_simp [hNpos.ne']; norm_num
        linarith [half_lt_self hα]
      have h1 := (rate_of_hasKLExponentWithConstAt hN hL hf_diff hf_bdd hα hβ hγ ht₁_in hK_nonneg
        hdesc hx_lim ⟨le_rfl, by norm_num⟩ hc' (by norm_num)
        (hKL.hasKLExponentWithConstAt_of_lt hθlt (by norm_num) hc')).1 rfl rfl hC'
      rwa [show -(2 * (1 : ℝ) - 1) = (-1 : ℝ) by norm_num]
  · have h3γ : 0 < 3 * γ - 1 := by linarith [hγ.1]
    have hθ_ge12 : 1 / 2 ≤ θ :=
      ((by rw [lt_div_iff₀ h3γ]; linarith [hγlt] : 1 / 2 < γ / (3 * γ - 1)).trans_le hθge).le
    have hτgt : (1 - γ) / (3 * γ - 1) < θ :=
      lt_of_lt_of_le (div_lt_div_of_pos_right (by linarith [hγ.1]) h3γ) hθge
    obtain ⟨c', hc', hKL'⟩ := hKL
    rcases eq_or_lt_of_le hθge with hEq | hLt
    · have h1 : 1 - γ / (3 * γ - 1) = (2 * γ - 1) / (3 * γ - 1) := by rw [one_sub_div h3γ.ne']; ring
      have h2 : 2 * (γ / (3 * γ - 1)) - 1 = (1 - γ) / (3 * γ - 1) := by
        rw [mul_div_assoc', div_sub_one h3γ.ne']; ring
      rw [show (1 - θ) * (1 - γ) / (2 * θ - 1) = 2 * γ - 1 by
        rw [← hEq, h1, h2, div_mul_eq_mul_div, div_div_div_cancel_right₀ h3γ.ne',
          mul_div_cancel_right₀ _ (sub_pos.2 hγlt).ne']]
      exact (rate_of_hasKLExponentWithConstAt hN hL hf_diff hf_bdd hα hβ hγ ht₁_in hK_nonneg
        hdesc hx_lim ⟨hθ_ge12, hKL₀.1.2⟩ hc' hτgt hKL').2.1 hγlt hEq.symm
    · exact (rate_of_hasKLExponentWithConstAt hN hL hf_diff hf_bdd hα hβ hγ ht₁_in hK_nonneg
        hdesc hx_lim ⟨hθ_ge12, hKL₀.1.2⟩ hc' hτgt hKL').2.2 hγlt hLt
  · exact (rate_of_hasKLExponentWithConstAt hN hL hf_diff hf_bdd hα hβ hγ ht₁_in hK_nonneg
      hdesc hx_lim ⟨le_rfl, by norm_num⟩ hKLc.2.1 (by rw [hγ1]; norm_num) hKLc).1 rfl hγ1 hC

/-- Combined strong limit-point convergence, finite length, and polynomial-step convergence rate
theorem from approximate descent and a local KL exponent assumption. -/
theorem approx_descent_convergence_and_rate_polyStepSchedule {n N : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : ℕ → EuclideanSpace ℝ (Fin n)}
    {L K_err α β γ : ℝ} {t₁_in : ℕ}
    (hN : 0 < N) (hL : 0 < L) (hf_diff : Differentiable ℝ f) (hf_bdd : BddBelow (Set.range f))
    (hLip : ∀ y z : EuclideanSpace ℝ (Fin n), ‖gradient f y - gradient f z‖ ≤ L * ‖y - z‖)
    (hB1 : SatisfiesAssumptionB1 x) (hB3 : SatisfiesAssumptionB3 f x)
    (hα : 0 < α) (hβ : 0 ≤ β) (hγ : γ ∈ Set.Ioc (1 / 2 : ℝ) 1)
    (ht₁_in : 1 ≤ t₁_in) (hK_nonneg : 0 ≤ K_err)
    (hdesc : ∀ t ≥ t₁_in,
      f (x t) ≤ f (x (t - 1)) -
        ((N : ℝ) * polyStepSchedule α β γ t / 2) * ‖gradient f (x (t - 1))‖ ^ 2 -
        ((1 - L * (N : ℝ) * polyStepSchedule α β γ t) /
          (2 * (N : ℝ) * polyStepSchedule α β γ t)) * ‖x t - x (t - 1)‖ ^ 2 +
        K_err * polyStepSchedule α β γ t ^ 3)
    (hstep : ∃ cStep ≥ 0, ∀ t ≥ t₁_in, ‖x t - x (t - 1)‖ ≤ cStep * polyStepSchedule α β γ t) :
    Summable (fun t : ℕ ↦ polyStepSchedule α β γ (t + 1) * ‖gradient f (x t)‖) ∧
      Summable (fun t : ℕ ↦ ‖x (t + 1) - x t‖) ∧
      ∃ xStar ∈ critSet f, Tendsto x atTop (𝓝 xStar) ∧
        ∀ θ : ℝ, HasKLExponentAt f xStar θ →
          (θ < γ / (3 * γ - 1) →
            (fun t : ℕ ↦ ‖x t - xStar‖) =O[atTop] (fun t : ℕ ↦ (t : ℝ) ^ (-(2 * γ - 1)))) ∧
          (γ / (3 * γ - 1) ≤ θ → γ < 1 →
            (fun t : ℕ ↦ ‖x t - xStar‖) =O[atTop]
              (fun t : ℕ ↦ (t : ℝ) ^ (-((1 - θ) * (1 - γ) / (2 * θ - 1))))) ∧
          (∀ c : ℝ, θ = 1 / 2 → γ = 1 →
            HasKLExponentWithConstAt f xStar (1 / 2) c → 2 * c ^ 2 / (N : ℝ) < α →
            (fun t : ℕ ↦ ‖x t - xStar‖) =O[atTop] (fun t : ℕ ↦ (t : ℝ) ^ (-1 : ℝ))) :=
  let ⟨hgrad, hlen, xStar, hcrit, hx_lim⟩ := approx_descent_convergence_polyStepSchedule hN hL
    hf_diff hf_bdd hLip hB1 hB3 hα hβ hγ ht₁_in hK_nonneg hdesc hstep
  ⟨hgrad, hlen, xStar, hcrit, hx_lim, fun _ hKL ↦ approx_descent_rate_of_hasKLExponentAt hN
    hL hf_diff hf_bdd hα hβ hγ ht₁_in hK_nonneg hdesc hx_lim hKL⟩

end GeneralKLEngine

/-! ### Random Reshuffling and Incremental Gradient Strong Convergence and Rates -/

section RandomReshufflingStrong

private lemma rr_shifted_approx_descent {n N : ℕ}
    {fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ} {L : ℝ}
    (hN : 0 < N) (hA1 : SatisfiesAssumptionA1 fComp L)
    (x₀ : EuclideanSpace ℝ (Fin n)) (α : ℕ → ℝ) (σ : ℕ → Equiv.Perm (Fin N))
    {t₁ : ℕ} (ht₁ : 1 ≤ t₁)
    (hα_mem : ∀ t ≥ t₁, α t ∈ Set.Ioc 0 (1 / (Real.sqrt 2 * L * (N : ℝ))))
    (hα_cube : Summable (fun m : ℕ ↦ α (t₁ + m) ^ 3)) :
    ∃ K_err ≥ 0,
      (∀ t ≥ t₁, finiteSumObj fComp (rrIter fComp x₀ α σ t) ≤
        finiteSumObj fComp (rrIter fComp x₀ α σ (t - 1)) -
          ((N : ℝ) * α t / 2) *
            ‖gradient (finiteSumObj fComp) (rrIter fComp x₀ α σ (t - 1))‖ ^ 2 -
          ((1 - L * (N : ℝ) * α t) / (2 * (N : ℝ) * α t)) *
            ‖rrIter fComp x₀ α σ t - rrIter fComp x₀ α σ (t - 1)‖ ^ 2 +
          K_err * α t ^ 3) ∧
      ∃ cStep ≥ 0, ∀ t ≥ t₁,
        ‖rrIter fComp x₀ α σ t - rrIter fComp x₀ α σ (t - 1)‖ ≤ cStep * α t := by
  obtain ⟨fMin, hfMin, _⟩ := hA1.exists_common_lower_bound hN x₀
  let k : ℕ := t₁ - 1; let x₀' := rrIter fComp x₀ α σ k
  let α' : ℕ → ℝ := fun m ↦ α (k + m); let σ' : ℕ → Equiv.Perm (Fin N) := fun m ↦ σ (k + m)
  have hmem' : ∀ s ≥ 1, α' s ∈ Set.Ioc 0 (1 / (Real.sqrt 2 * L * (N : ℝ))) :=
    fun s hs ↦ hα_mem (k + s) (by omega)
  have hcube' : Summable (fun s : ℕ ↦ α' (s + 1) ^ 3) := hα_cube.congr fun s ↦ by
    dsimp only [α']; rw [show t₁ + s = k + (s + 1) by omega]
  have heq : ∀ t ≥ k, rrIter fComp x₀ α σ t = rrIter fComp x₀' α' σ' (t - k) := fun t ht ↦ by
    rw [← rrIter_add fComp x₀ α σ k (t - k), Nat.add_sub_cancel' ht]
  refine ⟨2 * rrConstG fComp x₀' fMin L α' * L ^ 3 * (N : ℝ) ^ 3,
    by have := rrConstG_nonneg (L := L) hN hfMin x₀' α'; have := hA1.L_pos; positivity,
    fun t ht ↦ ?_, 2 * (Real.sqrt 2 + 1) * (N : ℝ) *
      Real.sqrt (L * rrConstG fComp x₀' fMin L α'), by positivity, fun t ht ↦ ?_⟩
  · have h1 := (rr_approx_descent hN hA1 hfMin x₀' α' σ' hmem' hcube').2 (t - k) (by omega)
    rw [show t - k - 1 = (t - 1) - k by omega, ← heq t (by omega), ← heq (t - 1) (by omega)] at h1
    simpa only [α', Nat.add_sub_cancel' (by omega : k ≤ t)] using h1
  · have h1 := rr_norm_iter_sub_le hN hA1 hfMin x₀' α' σ' hmem' hcube' (t - k) (by omega)
    rw [show t - k - 1 = (t - 1) - k by omega, ← heq t (by omega), ← heq (t - 1) (by omega)] at h1
    exact (by simpa only [α', Nat.add_sub_cancel' (by omega : k ≤ t)] using h1 :
      ‖rrIter fComp x₀ α σ t - rrIter fComp x₀ α σ (t - 1)‖ ≤ 2 * (Real.sqrt 2 + 1) * α t *
        (N : ℝ) * Real.sqrt (L * rrConstG fComp x₀' fMin L α')).trans_eq (by ring)

/-- Finite-length and strong limit-point convergence of Random Reshuffling given a uniformized
quasi-additive KL inequality on the accumulation point set. -/
theorem rr_strong_convergence_of_uniform_kl {n N : ℕ}
    {fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ} {L : ℝ}
    (hN : 0 < N) (hA1 : SatisfiesAssumptionA1 fComp L)
    (x₀ : EuclideanSpace ℝ (Fin n)) (α : ℕ → ℝ) (σ : ℕ → Equiv.Perm (Fin N))
    (hB1 : SatisfiesAssumptionB1 (rrIter fComp x₀ α σ))
    {δ : ℝ} {η_kl : ℝ≥0∞} {ϱ : ℝ → ℝ} {t₁ t₂ : ℕ}
    (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂)
    (hα_mem : ∀ t ≥ t₁, α t ∈ Set.Ioc 0 (1 / (Real.sqrt 2 * L * (N : ℝ))))
    (hα_div : ¬ Summable (fun m : ℕ ↦ α (t₁ + m)))
    (hα_cube : Summable (fun m : ℕ ↦ α (t₁ + m) ^ 3))
    (hδ : 0 < δ) (hϱ : ϱ ∈ QuasiAdditiveClass η_kl)
    (hUniKL : ∀ xBar ∈ accumPointSet (rrIter fComp x₀ α σ), ∀ y : EuclideanSpace ℝ (Fin n),
      Metric.infDist y (accumPointSet (rrIter fComp x₀ α σ)) < δ →
      0 < |finiteSumObj fComp y - finiteSumObj fComp xBar| →
      ENNReal.ofReal |finiteSumObj fComp y - finiteSumObj fComp xBar| < η_kl →
      1 ≤ deriv ϱ |finiteSumObj fComp y - finiteSumObj fComp xBar| *
        ‖gradient (finiteSumObj fComp) y‖)
    (hkl_step : Summable (fun m : ℕ ↦
      α (t₂ + m) * (deriv ϱ (∑' j : ℕ, α (t₂ + m + j) ^ 3))⁻¹)) :
    Summable (fun t : ℕ ↦
        α (t + 1) * ‖gradient (finiteSumObj fComp) (rrIter fComp x₀ α σ t)‖) ∧
      Summable (fun t : ℕ ↦ ‖rrIter fComp x₀ α σ (t + 1) - rrIter fComp x₀ α σ t‖) ∧
      ∃ xStar ∈ critSet (finiteSumObj fComp),
        Tendsto (rrIter fComp x₀ α σ) atTop (𝓝 xStar) := by
  obtain ⟨K_err, hK_nn, hdesc, hstep⟩ := rr_shifted_approx_descent hN hA1 x₀ α σ ht₁ hα_mem hα_cube
  exact approx_descent_strong_convergence_of_uniform_kl hN hA1.L_pos hA1.differentiable_finiteSumObj
    (hA1.bddBelow_finiteSumObj hN) (hA1.lipschitz_finiteSumObj hN) hB1 ht₁ ht₂ hK_nn hα_mem
    hα_div hα_cube hdesc hstep hδ hϱ hUniKL hkl_step

/-- Eventual-step-size finite-length and strong limit-point convergence of Random Reshuffling
under componentwise `L`-smoothness and a uniformized quasi-additive KL inequality. -/
theorem rr_strong_convergence_kl_eventually {n N : ℕ}
    {fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ} {L : ℝ}
    (hN : 0 < N) (hA1 : SatisfiesAssumptionA1 fComp L)
    (x₀ : EuclideanSpace ℝ (Fin n)) (α : ℕ → ℝ) (σ : ℕ → Equiv.Perm (Fin N))
    (hα_mem : ∃ t₁ ≥ 1, ∀ t ≥ t₁, α t ∈ Set.Ioc 0 (1 / (Real.sqrt 2 * L * (N : ℝ))))
    (hα_div : ¬ Summable (fun t : ℕ ↦ α (t + 1)))
    (hα_cube : Summable (fun t : ℕ ↦ α (t + 1) ^ 3))
    (hB1 : SatisfiesAssumptionB1 (rrIter fComp x₀ α σ))
    {δ : ℝ} {η_kl : ℝ≥0∞} {ϱ : ℝ → ℝ}
    (hδ : 0 < δ) (hϱ : ϱ ∈ QuasiAdditiveClass η_kl)
    (hUniKL : ∀ xBar ∈ accumPointSet (rrIter fComp x₀ α σ), ∀ y : EuclideanSpace ℝ (Fin n),
      Metric.infDist y (accumPointSet (rrIter fComp x₀ α σ)) < δ →
      0 < |finiteSumObj fComp y - finiteSumObj fComp xBar| →
      ENNReal.ofReal |finiteSumObj fComp y - finiteSumObj fComp xBar| < η_kl →
      1 ≤ deriv ϱ |finiteSumObj fComp y - finiteSumObj fComp xBar| *
        ‖gradient (finiteSumObj fComp) y‖)
    (hkl_step : Summable (fun t : ℕ ↦
      α (t + 1) * (deriv ϱ (∑' j : ℕ, α (t + 1 + j) ^ 3))⁻¹)) :
    Summable (fun t : ℕ ↦
        α (t + 1) * ‖gradient (finiteSumObj fComp) (rrIter fComp x₀ α σ t)‖) ∧
      Summable (fun t : ℕ ↦ ‖rrIter fComp x₀ α σ (t + 1) - rrIter fComp x₀ α σ t‖) ∧
      ∃ xStar ∈ critSet (finiteSumObj fComp),
        Tendsto (rrIter fComp x₀ α σ) atTop (𝓝 xStar) := by
  obtain ⟨t₁, ht₁, hmem⟩ := hα_mem
  refine rr_strong_convergence_of_uniform_kl hN hA1 x₀ α σ hB1 ht₁ (le_refl 1) hmem
    (fun hs ↦ hα_div ((summable_nat_add_iff (t₁ - 1)).1 (hs.congr fun m ↦ by
      rw [show t₁ + m = m + (t₁ - 1) + 1 by omega])))
    (((summable_nat_add_iff (t₁ - 1)).2 hα_cube).congr fun m ↦ by
      rw [show m + (t₁ - 1) + 1 = t₁ + m by omega])
    hδ hϱ hUniKL (hkl_step.congr fun m ↦ by rw [add_comm 1 m])

/-- Finite-length and strong limit-point convergence of Random Reshuffling under a uniformized
quasi-additive KL inequality `(B.2)`. -/
theorem rr_strong_convergence_kl {n N : ℕ}
    {fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ} {L : ℝ}
    (hN : 0 < N) (hA1 : SatisfiesAssumptionA1 fComp L)
    (x₀ : EuclideanSpace ℝ (Fin n)) (α : ℕ → ℝ) (σ : ℕ → Equiv.Perm (Fin N))
    (hα_mem : ∀ t ≥ 1, α t ∈ Set.Ioc 0 (1 / (Real.sqrt 2 * L * (N : ℝ))))
    (hα_div : ¬ Summable (fun t : ℕ ↦ α (t + 1)))
    (hα_cube : Summable (fun t : ℕ ↦ α (t + 1) ^ 3))
    (hB1 : SatisfiesAssumptionB1 (rrIter fComp x₀ α σ))
    {δ : ℝ} {η_kl : ℝ≥0∞} {ϱ : ℝ → ℝ}
    (hδ : 0 < δ) (hϱ : ϱ ∈ QuasiAdditiveClass η_kl)
    (hUniKL : ∀ xBar ∈ accumPointSet (rrIter fComp x₀ α σ), ∀ y : EuclideanSpace ℝ (Fin n),
      Metric.infDist y (accumPointSet (rrIter fComp x₀ α σ)) < δ →
      0 < |finiteSumObj fComp y - finiteSumObj fComp xBar| →
      ENNReal.ofReal |finiteSumObj fComp y - finiteSumObj fComp xBar| < η_kl →
      1 ≤ deriv ϱ |finiteSumObj fComp y - finiteSumObj fComp xBar| *
        ‖gradient (finiteSumObj fComp) y‖)
    (hkl_step : Summable (fun t : ℕ ↦
      α (t + 1) * (deriv ϱ (∑' j : ℕ, α (t + 1 + j) ^ 3))⁻¹)) :
    Summable (fun t : ℕ ↦
        α (t + 1) * ‖gradient (finiteSumObj fComp) (rrIter fComp x₀ α σ t)‖) ∧
      Summable (fun t : ℕ ↦ ‖rrIter fComp x₀ α σ (t + 1) - rrIter fComp x₀ α σ t‖) ∧
      ∃ xStar ∈ critSet (finiteSumObj fComp),
        Tendsto (rrIter fComp x₀ α σ) atTop (𝓝 xStar) :=
  rr_strong_convergence_kl_eventually hN hA1 x₀ α σ ⟨1, le_refl 1, hα_mem⟩ hα_div hα_cube
    hB1 hδ hϱ hUniKL hkl_step

/-- Finite-length and strong limit-point convergence of Incremental Gradient (`IG`) under
componentwise `L`-smoothness and a uniformized quasi-additive KL inequality `(B.2)`. -/
theorem ig_strong_convergence_kl {n N : ℕ}
    {fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ} {L : ℝ}
    (hN : 0 < N) (hA1 : SatisfiesAssumptionA1 fComp L)
    (x₀ : EuclideanSpace ℝ (Fin n)) (α : ℕ → ℝ)
    (hα_mem : ∀ t ≥ 1, α t ∈ Set.Ioc 0 (1 / (Real.sqrt 2 * L * (N : ℝ))))
    (hα_div : ¬ Summable (fun t : ℕ ↦ α (t + 1)))
    (hα_cube : Summable (fun t : ℕ ↦ α (t + 1) ^ 3))
    (hB1 : SatisfiesAssumptionB1 (igIter fComp x₀ α))
    {δ : ℝ} {η_kl : ℝ≥0∞} {ϱ : ℝ → ℝ}
    (hδ : 0 < δ) (hϱ : ϱ ∈ QuasiAdditiveClass η_kl)
    (hUniKL : ∀ xBar ∈ accumPointSet (igIter fComp x₀ α), ∀ y : EuclideanSpace ℝ (Fin n),
      Metric.infDist y (accumPointSet (igIter fComp x₀ α)) < δ →
      0 < |finiteSumObj fComp y - finiteSumObj fComp xBar| →
      ENNReal.ofReal |finiteSumObj fComp y - finiteSumObj fComp xBar| < η_kl →
      1 ≤ deriv ϱ |finiteSumObj fComp y - finiteSumObj fComp xBar| *
        ‖gradient (finiteSumObj fComp) y‖)
    (hkl_step : Summable (fun t : ℕ ↦
      α (t + 1) * (deriv ϱ (∑' j : ℕ, α (t + 1 + j) ^ 3))⁻¹)) :
    Summable (fun t : ℕ ↦
        α (t + 1) * ‖gradient (finiteSumObj fComp) (igIter fComp x₀ α t)‖) ∧
      Summable (fun t : ℕ ↦ ‖igIter fComp x₀ α (t + 1) - igIter fComp x₀ α t‖) ∧
      ∃ xStar ∈ critSet (finiteSumObj fComp), Tendsto (igIter fComp x₀ α) atTop (𝓝 xStar) := by
  simpa only [igIter_def] using rr_strong_convergence_kl hN hA1 x₀ α
    (fun _ ↦ Equiv.refl (Fin N)) hα_mem hα_div hα_cube hB1 hδ hϱ hUniKL hkl_step

/-- Strong convergence and polynomial-rate theorem for Random Reshuffling under `(B.3)` and a
local Łojasiewicz exponent `θ ∈ [0, 1)` at the limit point `xStar`. -/
theorem rr_convergence_rate_polyStepSchedule {n N : ℕ}
    {fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ} {L α β γ : ℝ}
    (hN : 0 < N) (hA1 : SatisfiesAssumptionA1 fComp L)
    (x₀ : EuclideanSpace ℝ (Fin n)) (σ : ℕ → Equiv.Perm (Fin N))
    (hB1 : SatisfiesAssumptionB1 (rrIter fComp x₀ (polyStepSchedule α β γ) σ))
    (hB3 : SatisfiesAssumptionB3 (finiteSumObj fComp)
      (rrIter fComp x₀ (polyStepSchedule α β γ) σ))
    (hα : 0 < α) (hβ : 0 ≤ β) (hγ : γ ∈ Set.Ioc (1 / 2 : ℝ) 1) :
    Summable (fun t : ℕ ↦ polyStepSchedule α β γ (t + 1) *
        ‖gradient (finiteSumObj fComp) (rrIter fComp x₀ (polyStepSchedule α β γ) σ t)‖) ∧
      Summable (fun t : ℕ ↦
        ‖rrIter fComp x₀ (polyStepSchedule α β γ) σ (t + 1) -
          rrIter fComp x₀ (polyStepSchedule α β γ) σ t‖) ∧
      ∃ xStar ∈ critSet (finiteSumObj fComp),
        Tendsto (rrIter fComp x₀ (polyStepSchedule α β γ) σ) atTop (𝓝 xStar) ∧
        ∀ θ : ℝ, HasKLExponentAt (finiteSumObj fComp) xStar θ →
          (θ < γ / (3 * γ - 1) →
            (fun t : ℕ ↦ ‖rrIter fComp x₀ (polyStepSchedule α β γ) σ t - xStar‖) =O[atTop]
              (fun t : ℕ ↦ (t : ℝ) ^ (-(2 * γ - 1)))) ∧
          (γ / (3 * γ - 1) ≤ θ → γ < 1 →
            (fun t : ℕ ↦ ‖rrIter fComp x₀ (polyStepSchedule α β γ) σ t - xStar‖) =O[atTop]
              (fun t : ℕ ↦ (t : ℝ) ^ (-((1 - θ) * (1 - γ) / (2 * θ - 1))))) ∧
          (∀ c : ℝ, θ = 1 / 2 → γ = 1 →
            HasKLExponentWithConstAt (finiteSumObj fComp) xStar (1 / 2) c →
            2 * c ^ 2 / (N : ℝ) < α →
            (fun t : ℕ ↦ ‖rrIter fComp x₀ (polyStepSchedule α β γ) σ t - xStar‖) =O[atTop]
              (fun t : ℕ ↦ (t : ℝ) ^ (-1 : ℝ))) := by
  have hL := hA1.L_pos
  obtain ⟨t₁, ht₁, hmem⟩ := exists_polyStepSchedule_mem_Ioc (γ := γ) hα hβ (by linarith [hγ.1])
    (by positivity : 0 < 1 / (Real.sqrt 2 * L * (N : ℝ)))
  obtain ⟨K_err, hK_nn, hdesc, hstep⟩ := rr_shifted_approx_descent hN hA1 x₀
    (polyStepSchedule α β γ) σ ht₁ hmem
    (summable_cube_polyStepSchedule_shift (γ := γ) hα hβ (by linarith [hγ.1]) ht₁)
  exact approx_descent_convergence_and_rate_polyStepSchedule hN hL hA1.differentiable_finiteSumObj
    (hA1.bddBelow_finiteSumObj hN) (hA1.lipschitz_finiteSumObj hN) hB1 hB3 hα hβ hγ ht₁
    hK_nn hdesc hstep

/-- Finite-length and strong limit-point convergence of Random Reshuffling for polynomial step
sizes `polyStepSchedule α β γ` (`γ ∈ (1/2, 1]`) under assumption `(B.3)`. -/
theorem rr_convergence_polyStepSchedule {n N : ℕ}
    {fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ} {L α β γ : ℝ}
    (hN : 0 < N) (hA1 : SatisfiesAssumptionA1 fComp L)
    (x₀ : EuclideanSpace ℝ (Fin n)) (σ : ℕ → Equiv.Perm (Fin N))
    (hB1 : SatisfiesAssumptionB1 (rrIter fComp x₀ (polyStepSchedule α β γ) σ))
    (hB3 : SatisfiesAssumptionB3 (finiteSumObj fComp)
      (rrIter fComp x₀ (polyStepSchedule α β γ) σ))
    (hα : 0 < α) (hβ : 0 ≤ β) (hγ : γ ∈ Set.Ioc (1 / 2 : ℝ) 1) :
    Summable (fun t : ℕ ↦ polyStepSchedule α β γ (t + 1) *
        ‖gradient (finiteSumObj fComp) (rrIter fComp x₀ (polyStepSchedule α β γ) σ t)‖) ∧
      Summable (fun t : ℕ ↦
        ‖rrIter fComp x₀ (polyStepSchedule α β γ) σ (t + 1) -
          rrIter fComp x₀ (polyStepSchedule α β γ) σ t‖) ∧
      ∃ xStar ∈ critSet (finiteSumObj fComp),
        Tendsto (rrIter fComp x₀ (polyStepSchedule α β γ) σ) atTop (𝓝 xStar) :=
  let ⟨h1, h2, xStar, h3, h4, _⟩ :=
    rr_convergence_rate_polyStepSchedule hN hA1 x₀ σ hB1 hB3 hα hβ hγ
  ⟨h1, h2, xStar, h3, h4⟩

/-- Strong convergence and polynomial-rate theorem for Incremental Gradient (`IG`) under `(B.3)`. -/
theorem ig_convergence_rate_polyStepSchedule {n N : ℕ}
    {fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ} {L α β γ : ℝ}
    (hN : 0 < N) (hA1 : SatisfiesAssumptionA1 fComp L)
    (x₀ : EuclideanSpace ℝ (Fin n))
    (hB1 : SatisfiesAssumptionB1 (igIter fComp x₀ (polyStepSchedule α β γ)))
    (hB3 : SatisfiesAssumptionB3 (finiteSumObj fComp)
      (igIter fComp x₀ (polyStepSchedule α β γ)))
    (hα : 0 < α) (hβ : 0 ≤ β) (hγ : γ ∈ Set.Ioc (1 / 2 : ℝ) 1) :
    Summable (fun t : ℕ ↦ polyStepSchedule α β γ (t + 1) *
        ‖gradient (finiteSumObj fComp) (igIter fComp x₀ (polyStepSchedule α β γ) t)‖) ∧
      Summable (fun t : ℕ ↦
        ‖igIter fComp x₀ (polyStepSchedule α β γ) (t + 1) -
          igIter fComp x₀ (polyStepSchedule α β γ) t‖) ∧
      ∃ xStar ∈ critSet (finiteSumObj fComp),
        Tendsto (igIter fComp x₀ (polyStepSchedule α β γ)) atTop (𝓝 xStar) ∧
        ∀ θ : ℝ, HasKLExponentAt (finiteSumObj fComp) xStar θ →
          (θ < γ / (3 * γ - 1) →
            (fun t : ℕ ↦ ‖igIter fComp x₀ (polyStepSchedule α β γ) t - xStar‖) =O[atTop]
              (fun t : ℕ ↦ (t : ℝ) ^ (-(2 * γ - 1)))) ∧
          (γ / (3 * γ - 1) ≤ θ → γ < 1 →
            (fun t : ℕ ↦ ‖igIter fComp x₀ (polyStepSchedule α β γ) t - xStar‖) =O[atTop]
              (fun t : ℕ ↦ (t : ℝ) ^ (-((1 - θ) * (1 - γ) / (2 * θ - 1))))) ∧
          (∀ c : ℝ, θ = 1 / 2 → γ = 1 →
            HasKLExponentWithConstAt (finiteSumObj fComp) xStar (1 / 2) c →
            2 * c ^ 2 / (N : ℝ) < α →
            (fun t : ℕ ↦ ‖igIter fComp x₀ (polyStepSchedule α β γ) t - xStar‖) =O[atTop]
              (fun t : ℕ ↦ (t : ℝ) ^ (-1 : ℝ))) := by
  simpa only [igIter_def] using
    rr_convergence_rate_polyStepSchedule hN hA1 x₀ (fun _ ↦ Equiv.refl (Fin N)) hB1 hB3 hα hβ hγ

/-- Finite-length and strong limit-point convergence of Incremental Gradient (`IG`) for polynomial
step sizes `polyStepSchedule α β γ` (`γ ∈ (1/2, 1]`) under assumption `(B.3)`. -/
theorem ig_convergence_polyStepSchedule {n N : ℕ}
    {fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ} {L α β γ : ℝ}
    (hN : 0 < N) (hA1 : SatisfiesAssumptionA1 fComp L)
    (x₀ : EuclideanSpace ℝ (Fin n))
    (hB1 : SatisfiesAssumptionB1 (igIter fComp x₀ (polyStepSchedule α β γ)))
    (hB3 : SatisfiesAssumptionB3 (finiteSumObj fComp)
      (igIter fComp x₀ (polyStepSchedule α β γ)))
    (hα : 0 < α) (hβ : 0 ≤ β) (hγ : γ ∈ Set.Ioc (1 / 2 : ℝ) 1) :
    Summable (fun t : ℕ ↦ polyStepSchedule α β γ (t + 1) *
        ‖gradient (finiteSumObj fComp) (igIter fComp x₀ (polyStepSchedule α β γ) t)‖) ∧
      Summable (fun t : ℕ ↦
        ‖igIter fComp x₀ (polyStepSchedule α β γ) (t + 1) -
          igIter fComp x₀ (polyStepSchedule α β γ) t‖) ∧
      ∃ xStar ∈ critSet (finiteSumObj fComp),
        Tendsto (igIter fComp x₀ (polyStepSchedule α β γ)) atTop (𝓝 xStar) := by
  simpa only [igIter_def] using
    rr_convergence_polyStepSchedule hN hA1 x₀ (fun _ ↦ Equiv.refl (Fin N)) hB1 hB3 hα hβ hγ

end RandomReshufflingStrong

/-! ### Shuffled Proximal Point Method Strong Convergence and Rates -/

section ProximalPointStrong

/-- Strong convergence, finite length, and polynomial-step convergence rates for the Shuffled
Proximal Point Method under `(A.1)`, `(B.1)`, and `(B.3)`. -/
theorem ppm_convergence_and_rate_polyStepSchedule {n N : ℕ}
    {fComp : EuclideanSpace ℝ (Fin n) → Fin N → ℝ} {L α β γ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {σ : ℕ → Equiv.Perm (Fin N)}
    {x : ℕ → EuclideanSpace ℝ (Fin n)}
    (hN : 0 < N) (hA1 : SatisfiesAssumptionA1 fComp L)
    (hTraj : IsShuffledPPMTrajectory fComp x₀ (polyStepSchedule α β γ) σ x)
    (hB1 : SatisfiesAssumptionB1 x) (hB3 : SatisfiesAssumptionB3 (finiteSumObj fComp) x)
    (hα : 0 < α) (hβ : 0 ≤ β) (hγ : γ ∈ Set.Ioc (1 / 2 : ℝ) 1) :
    Summable (fun t : ℕ ↦
        polyStepSchedule α β γ (t + 1) * ‖gradient (finiteSumObj fComp) (x t)‖) ∧
      Summable (fun t : ℕ ↦ ‖x (t + 1) - x t‖) ∧
      ∃ xStar ∈ critSet (finiteSumObj fComp), Tendsto x atTop (𝓝 xStar) ∧
        ∀ θ : ℝ, HasKLExponentAt (finiteSumObj fComp) xStar θ →
          (θ < γ / (3 * γ - 1) →
            (fun t : ℕ ↦ ‖x t - xStar‖) =O[atTop] (fun t : ℕ ↦ (t : ℝ) ^ (-(2 * γ - 1)))) ∧
          (γ / (3 * γ - 1) ≤ θ → γ < 1 →
            (fun t : ℕ ↦ ‖x t - xStar‖) =O[atTop]
              (fun t : ℕ ↦ (t : ℝ) ^ (-((1 - θ) * (1 - γ) / (2 * θ - 1))))) ∧
          (∀ c : ℝ, θ = 1 / 2 → γ = 1 →
            HasKLExponentWithConstAt (finiteSumObj fComp) xStar (1 / 2) c →
            2 * c ^ 2 / (N : ℝ) < α →
            (fun t : ℕ ↦ ‖x t - xStar‖) =O[atTop] (fun t : ℕ ↦ (t : ℝ) ^ (-1 : ℝ))) := by
  have hL := hA1.L_pos; obtain ⟨fMin, hfMin, _⟩ := hA1.exists_common_lower_bound hN x₀
  obtain ⟨t₁, ht₁, hmem⟩ := exists_polyStepSchedule_mem_Ioc (γ := γ) hα hβ (by linarith [hγ.1])
    (by positivity : 0 < 1 / (Real.sqrt 2 * L * (N : ℝ)))
  let k : ℕ := t₁ - 1; let α' : ℕ → ℝ := fun m ↦ polyStepSchedule α β γ (k + m)
  have hmem' : ∀ s ≥ 1, α' s ∈ Set.Ioc 0 (1 / (Real.sqrt 2 * L * (N : ℝ))) :=
    fun s hs ↦ hmem (k + s) (by omega)
  have hcube' : Summable (fun s : ℕ ↦ α' (s + 1) ^ 3) :=
    (summable_cube_polyStepSchedule_shift (γ := γ) hα hβ (by linarith [hγ.1]) ht₁).congr fun s ↦ by
      dsimp only [α']; rw [show t₁ + s = k + (s + 1) by omega]
  have hdesc' := (ppm_approx_descent hN hA1 hfMin (hTraj.shift k) hmem' hcube').2
  refine approx_descent_convergence_and_rate_polyStepSchedule
    (K_err := 2 * ppmConstG fComp (x k) fMin L α' * L ^ 3 * (N : ℝ) ^ 3)
    hN hL hA1.differentiable_finiteSumObj (hA1.bddBelow_finiteSumObj hN)
    (hA1.lipschitz_finiteSumObj hN) hB1 hB3 hα hβ hγ ht₁
    (by have := ppmConstG_nonneg (L := L) hN hfMin (x₀ := x k) α'; positivity)
    (fun t ht ↦ by
      have h1 := hdesc' (t - k) (by omega)
      rwa [show k + (t - k) = t by omega, show t - k - 1 = (t - 1) - k by omega,
        show k + ((t - 1) - k) = t - 1 by omega] at h1)
    ⟨2 * Real.sqrt 2 * (N : ℝ) * Real.sqrt (L * ppmConstG fComp (x k) fMin L α'), by positivity,
      fun t ht ↦ by
        have h1 := ppm_norm_iter_sub_le hN hA1 hfMin (hTraj.shift k) hmem' hcube'
          (t := t - k) (by omega)
        rwa [show k + (t - k) = t by omega, show t - k - 1 = (t - 1) - k by omega,
          show k + ((t - 1) - k) = t - 1 by omega] at h1⟩
end ProximalPointStrong
end Papers.arxiv_2110_04926
end
