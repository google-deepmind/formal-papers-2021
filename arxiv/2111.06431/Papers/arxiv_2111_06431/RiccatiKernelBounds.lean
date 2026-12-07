module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fathi Hassine, "Stabilization for
   Euler-Bernoulli beam equation with a local degenerated Kelvin-Voigt damping",
   arXiv:2111.06431 (v1), https://arxiv.org/abs/2111.06431. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_06431.BeamOperator

import Papers.arxiv_2111_06431.BeamSemigroup
import Papers.arxiv_2111_06431.HardyInterpolation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Weighted Resolvent Kernel Integrals (Section 4)

This module formalizes the lower bound and weighted resolvent kernel integral estimates
(`(4.41)`–`(4.47)`) from Section 4 of Fathi Hassine,
*Stabilization for Euler-Bernoulli beam equation with a local degenerated Kelvin-Voigt damping*
(`arXiv:2111.06431v1`, `Beam_KV.tex`).

## Main results

* `DampingAssumption.exists_lower_bound_rpow`: global lower bound `c_a * x ^ α ≤ a x` on `(0, 1)`.
* `rpow_one_add_lam_sq_mul_sq_neg_le_one`: pointwise bound `(1 + lam ^ 2 * y ^ 2) ^ (-p) ≤ 1`
  (`(4.41)`).
* `integral_rpow_quarter_le`: quarter-power resolvent integral bound (`(4.45)`).
* `integral_rpow_mul_half_le`: singular-weighted half-power resolvent integral bound (`(4.46)`).
* `integral_rpow_half_le`: unweighted half-power resolvent integral bound.
* `integral_rpow_inv_le`: full-power resolvent integral bound (`(4.47)`).

## Formalization notes

* In `(4.46)` (`Beam_KV.tex:617-621`), the simplified display at line 619 omits the first
  exponent `-(1 + δ)(1 - β) / (1 + α)` when `0 < β < 1`; `integral_rpow_mul_half_le` formalizes
  the exact `max` of both exponents from line 617.
-/

public section

noncomputable section

namespace Papers.arxiv_2111_06431

open Filter MeasureTheory Set intervalIntegral
open scoped ENNReal Interval

/-! ### Section 1: Lower bound & weighted resolvent integrals (`(4.41)`–`(4.47)`) -/

section KernelIntegrals

/-- `DampingAssumption a α κ` yields a global lower bound `c_a * x ^ α ≤ a x` on `(0, 1)` with
`0 < c_a`. -/
theorem DampingAssumption.exists_lower_bound_rpow {a : ℝ → ℝ} {α κ : ℝ}
    (ha : DampingAssumption a α κ) :
    ∃ c_a > (0 : ℝ), ∀ x ∈ Ioo (0 : ℝ) 1, c_a * x ^ α ≤ a x := by
  have hα : 0 < α := ha.1
  have hκ : 0 < κ := ha.2.2.1
  have hmon : MonotoneOn a (Ico (0 : ℝ) 1) := ha.2.2.2.2.1
  have hev := ha.eventually_ge_half_mul_rpow
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := hev
  set x₀ : ℝ := min (δ₀ / 2) (1 / 2)
  have hx₀_pos : 0 < x₀ := lt_min (half_pos hδ₀_pos) (by norm_num)
  have hx₀_lt_one : x₀ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hx₀_lt_δ₀ : x₀ < δ₀ := (min_le_left _ _).trans_lt (half_lt_self hδ₀_pos)
  have hax₀_pos : 0 < a x₀ := ha.pos_on_Ioo ⟨hx₀_pos, hx₀_lt_one⟩
  refine ⟨min (κ / 2) (a x₀), lt_min (half_pos hκ) hax₀_pos, fun x hx ↦ ?_⟩
  by_cases hxx₀ : x < x₀
  · have hdist : dist x 0 < δ₀ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hx.1]
      exact hxx₀.trans hx₀_lt_δ₀
    calc min (κ / 2) (a x₀) * x ^ α
        ≤ (κ / 2) * x ^ α :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg hx.1.le _)
      _ ≤ a x := hδ₀ hdist hx.1
  · push Not at hxx₀
    have hxpow_le : x ^ α ≤ 1 := Real.rpow_le_one hx.1.le hx.2.le hα.le
    calc min (κ / 2) (a x₀) * x ^ α
        ≤ a x₀ * x ^ α :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg hx.1.le _)
      _ ≤ a x₀ * 1 := mul_le_mul_of_nonneg_left hxpow_le hax₀_pos.le
      _ = a x₀ := mul_one _
      _ ≤ a x := hmon ⟨hx₀_pos.le, hx₀_lt_one⟩ ⟨hx.1.le, hx.2⟩ hxx₀

/-- Pointwise resolvent weight bound `(1 + lam ^ 2 * y ^ 2) ^ (-p) ≤ 1` for `0 ≤ p`. -/
theorem rpow_one_add_lam_sq_mul_sq_neg_le_one {p : ℝ} (hp : 0 ≤ p) (lam y : ℝ) :
    (1 + lam ^ 2 * y ^ 2) ^ (-p) ≤ 1 := by
  have hge : 1 ≤ 1 + lam ^ 2 * y ^ 2 := by nlinarith [sq_nonneg (lam * y)]
  calc (1 + lam ^ 2 * y ^ 2) ^ (-p)
      ≤ (1 : ℝ) ^ (-p) := Real.rpow_le_rpow_of_nonpos zero_lt_one hge (neg_nonpos.mpr hp)
    _ = 1 := Real.one_rpow _

/-- Pointwise asymptotic bound on `(1 + lam ^ 2 * y ^ 2) ^ (-p)` using `c_a * s ^ α ≤ y`. -/
private lemma rpow_one_add_lam_sq_mul_sq_neg_le_rpow {p α c_a lam s y : ℝ}
    (hp : 0 < p) (hc : 0 < c_a) (hlam : 0 < lam) (hs : 0 < s) (ha : c_a * s ^ α ≤ y) :
    (1 + lam ^ 2 * y ^ 2) ^ (-p) ≤
      c_a ^ (-2 * p) * lam ^ (-2 * p) * s ^ (-2 * α * p) := by
  have hspow : 0 < s ^ α := Real.rpow_pos_of_pos hs α
  have hbase_pos : 0 < c_a ^ 2 * lam ^ 2 * s ^ (2 * α) := by positivity
  have hprod_le : lam * (c_a * s ^ α) ≤ lam * y := mul_le_mul_of_nonneg_left ha hlam.le
  have hsq_le : c_a ^ 2 * lam ^ 2 * s ^ (2 * α) ≤ 1 + lam ^ 2 * y ^ 2 := by
    have h1 : (lam * (c_a * s ^ α)) ^ 2 ≤ (lam * y) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hprod_le 2
    have h2 : (s ^ α) ^ 2 = s ^ (2 * α) := by
      rw [← Real.rpow_natCast (s ^ α) 2, ← Real.rpow_mul hs.le]; ring_nf
    have h3 : (lam * (c_a * s ^ α)) ^ 2 = c_a ^ 2 * lam ^ 2 * s ^ (2 * α) := by
      calc (lam * (c_a * s ^ α)) ^ 2 = c_a ^ 2 * lam ^ 2 * (s ^ α) ^ 2 := by ring
        _ = c_a ^ 2 * lam ^ 2 * s ^ (2 * α) := by rw [h2]
    nlinarith
  calc (1 + lam ^ 2 * y ^ 2) ^ (-p)
      ≤ (c_a ^ 2 * lam ^ 2 * s ^ (2 * α)) ^ (-p) :=
        Real.rpow_le_rpow_of_nonpos hbase_pos hsq_le (neg_nonpos.mpr hp.le)
    _ = (c_a ^ 2 * lam ^ 2) ^ (-p) * (s ^ (2 * α)) ^ (-p) :=
        Real.mul_rpow (by positivity) (by positivity)
    _ = (c_a ^ 2) ^ (-p) * (lam ^ 2) ^ (-p) * (s ^ (2 * α)) ^ (-p) := by
        rw [Real.mul_rpow (by positivity) (by positivity)]
    _ = c_a ^ (-2 * p) * lam ^ (-2 * p) * s ^ (-2 * α * p) := by
        rw [← Real.rpow_natCast c_a 2, ← Real.rpow_mul hc.le,
          ← Real.rpow_natCast lam 2, ← Real.rpow_mul hlam.le,
          ← Real.rpow_mul hs.le]
        ring_nf

/-- For `1 ≤ lam` and `0 ≤ r`, `lam ^ (-r) ≤ 1`. -/
theorem rpow_neg_le_one_of_one_le {lam r : ℝ} (hlam : 1 ≤ lam) (hr : 0 ≤ r) :
    lam ^ (-r) ≤ 1 := by
  have hlam_pos : 0 < lam := by linarith
  rw [Real.rpow_neg hlam_pos.le]
  exact inv_le_one_of_one_le₀ (Real.one_le_rpow hlam hr)

private lemma threshold_chain_of_mul_lt_one {α δ : ℝ} (hα : 0 < α) (hαδ : α * δ < 1) :
    δ < (1 + 2 * δ) / (2 + α) ∧
      (1 + 2 * δ) / (2 + α) < (1 + δ) / (1 + α) ∧
      (1 + δ) / (1 + α) < (2 + δ) / (1 + 2 * α) ∧
      (2 + δ) / (1 + 2 * α) < 1 / α := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ (by linarith)]; nlinarith
  · rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
  · rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
  · rw [div_lt_div_iff₀ (by linarith) hα]; nlinarith

/-- Interval integrability of `(1 + lam ^ 2 * a s ^ 2) ^ (-p)` on `[u, v] ⊆ [0, 1]`. -/
theorem intervalIntegrable_rpow_one_add_lam_sq_of_le_one {a : ℝ → ℝ}
    (ha_cont : ContinuousOn a (Ico (0 : ℝ) 1)) {p : ℝ} (hp : 0 ≤ p) (lam : ℝ) {u v : ℝ}
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    IntervalIntegrable (fun s : ℝ ↦ (1 + lam ^ 2 * a s ^ 2) ^ (-p)) volume u v := by
  by_cases huv_eq : u = v
  · subst huv_eq; exact IntervalIntegrable.refl
  · have hcont_ioo : ContinuousOn (fun s : ℝ ↦ (1 + lam ^ 2 * a s ^ 2) ^ (-p)) (Ioo u v) := by
      refine ContinuousOn.rpow_const ?_ fun s _ ↦ Or.inl (by positivity)
      exact continuousOn_const.add (continuousOn_const.mul
        ((ha_cont.mono (Ioo_subset_Ico_self.trans (Ico_subset_Ico hu hv))).pow 2))
    have hbdd : ∀ s ∈ Ioo u v, ‖(1 + lam ^ 2 * a s ^ 2) ^ (-p)‖ ≤ 1 := fun s _ ↦ by
      have hpos : 0 < (1 + lam ^ 2 * a s ^ 2) ^ (-p) := Real.rpow_pos_of_pos (by positivity) _
      rw [Real.norm_of_nonneg hpos.le]
      exact rpow_one_add_lam_sq_mul_sq_neg_le_one hp lam (a s)
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le huv]
    have hmeas : AEStronglyMeasurable (fun s : ℝ ↦ (1 + lam ^ 2 * a s ^ 2) ^ (-p))
        (volume.restrict (Ioo u v)) :=
      hcont_ioo.aestronglyMeasurable measurableSet_Ioo
    refine ⟨hmeas, HasFiniteIntegral.of_bounded (C := 1) ?_⟩
    rw [ae_restrict_iff' measurableSet_Ioo]
    exact Eventually.of_forall hbdd

/-- **Quarter-power resolvent integral bound**: for `0 < α`, `0 < δ`,
`α * δ < 1`, `1 ≤ lam`, and `0 < ξ ≤ lam ^ (-δ)`,
`∫ s in 0..ξ, (1 + lam ^ 2 * a s ^ 2) ^ (-(1 / 4 : ℝ)) ≤ C * lam ^ (-(1 + 2 * δ) / (2 + α))`. -/
theorem integral_rpow_quarter_le {a : ℝ → ℝ} {α c_a δ : ℝ}
    (hα : 0 < α) (hc : 0 < c_a) (ha_low : ∀ x ∈ Ioo (0 : ℝ) 1, c_a * x ^ α ≤ a x)
    (ha_cont : ContinuousOn a (Ico (0 : ℝ) 1)) (hδ : 0 < δ) (hαδ : α * δ < 1) :
    ∃ C > (0 : ℝ), ∀ {lam ξ : ℝ}, 1 ≤ lam → 0 < ξ → ξ ≤ lam ^ (-δ) →
      ∫ s in (0 : ℝ)..ξ, (1 + lam ^ 2 * a s ^ 2) ^ (-(1 / 4 : ℝ)) ≤
        C * lam ^ (-(1 + 2 * δ) / (2 + α)) := by
  refine ⟨1 + c_a ^ (-(1 / 2 : ℝ)), by positivity, fun {lam ξ} hlam hξ0 hξ_le ↦ ?_⟩
  have hlam_pos : 0 < lam := by linarith
  set θ₁ : ℝ := (1 + 2 * δ) / (2 + α)
  have hθ₁_gt : δ < θ₁ := (threshold_chain_of_mul_lt_one hα hαδ).1
  set x₁ : ℝ := lam ^ (-θ₁)
  set x₂ : ℝ := lam ^ (-δ)
  have hx₁_pos : 0 < x₁ := Real.rpow_pos_of_pos hlam_pos _
  have hx₁_le_x₂ : x₁ ≤ x₂ := Real.rpow_le_rpow_of_exponent_le hlam (by linarith)
  have hx₂_le_one : x₂ ≤ 1 := rpow_neg_le_one_of_one_le hlam hδ.le
  let f : ℝ → ℝ := fun s ↦ (1 + lam ^ 2 * a s ^ 2) ^ (-(1 / 4 : ℝ))
  have hf_int : IntervalIntegrable f volume 0 x₂ :=
    intervalIntegrable_rpow_one_add_lam_sq_of_le_one ha_cont (by norm_num) lam le_rfl
      (hx₁_pos.le.trans hx₁_le_x₂) hx₂_le_one
  have hstep1 : ∫ s in (0 : ℝ)..ξ, f s ≤ ∫ s in (0 : ℝ)..x₂, f s :=
    intervalIntegral.integral_mono_interval le_rfl hξ0.le hξ_le
      (Eventually.of_forall fun _ ↦ (Real.rpow_pos_of_pos (by positivity) _).le) hf_int
  have hsplit : ∫ s in (0 : ℝ)..x₂, f s = (∫ s in (0 : ℝ)..x₁, f s) + ∫ s in x₁..x₂, f s :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hf_int.mono_set (by
        rw [uIcc_of_le hx₁_pos.le, uIcc_of_le (hx₁_pos.le.trans hx₁_le_x₂)]
        exact Icc_subset_Icc_right hx₁_le_x₂))
      (hf_int.mono_set (by
        rw [uIcc_of_le hx₁_le_x₂, uIcc_of_le (hx₁_pos.le.trans hx₁_le_x₂)]
        exact Icc_subset_Icc_left hx₁_pos.le))).symm
  have hint1 : ∫ s in (0 : ℝ)..x₁, f s ≤ lam ^ (-θ₁) := by
    calc ∫ s in (0 : ℝ)..x₁, f s
        ≤ ∫ _ in (0 : ℝ)..x₁, (1 : ℝ) :=
          intervalIntegral.integral_mono_on hx₁_pos.le
            (hf_int.mono_set (by
              rw [uIcc_of_le hx₁_pos.le, uIcc_of_le (hx₁_pos.le.trans hx₁_le_x₂)]
              exact Icc_subset_Icc_right hx₁_le_x₂))
            intervalIntegrable_const fun s _ ↦
              rpow_one_add_lam_sq_mul_sq_neg_le_one (by norm_num) lam (a s)
      _ = x₁ := by simp
  have hint2 : ∫ s in x₁..x₂, f s ≤ c_a ^ (-(1 / 2 : ℝ)) * lam ^ (-θ₁) := by
    set M : ℝ := c_a ^ (-(1 / 2 : ℝ)) * lam ^ (-(1 / 2 : ℝ) + θ₁ * α / 2)
    have hpt : ∀ s ∈ Ioo x₁ x₂, f s ≤ M := fun s hs ↦ by
      have hs01 : s ∈ Ioo (0 : ℝ) 1 := ⟨hx₁_pos.trans hs.1, hs.2.trans_le hx₂_le_one⟩
      have h1 := rpow_one_add_lam_sq_mul_sq_neg_le_rpow (by norm_num : (0 : ℝ) < 1 / 4)
        hc hlam_pos hs01.1 (ha_low s hs01)
      have hspow : s ^ (-2 * α * (1 / 4)) ≤ lam ^ (θ₁ * α / 2) := by
        calc s ^ (-2 * α * (1 / 4))
            ≤ x₁ ^ (-2 * α * (1 / 4)) :=
              Real.rpow_le_rpow_of_nonpos hx₁_pos hs.1.le (by nlinarith)
          _ = lam ^ (-θ₁ * (-2 * α * (1 / 4))) := by
              dsimp only [x₁]; rw [← Real.rpow_mul hlam_pos.le]
          _ = lam ^ (θ₁ * α / 2) := by ring_nf
      calc f s ≤ c_a ^ (-2 * (1 / 4 : ℝ)) * lam ^ (-2 * (1 / 4 : ℝ)) * s ^ (-2 * α * (1 / 4)) := h1
        _ ≤ c_a ^ (-(1 / 2 : ℝ)) * lam ^ (-(1 / 2 : ℝ)) * lam ^ (θ₁ * α / 2) := by
            have hc1 : -2 * (1 / 4 : ℝ) = -(1 / 2 : ℝ) := by norm_num
            rw [hc1]
            exact mul_le_mul_of_nonneg_left hspow (by positivity)
        _ = M := by
            dsimp only [M]
            rw [mul_assoc, ← Real.rpow_add hlam_pos]
    calc ∫ s in x₁..x₂, f s
        ≤ ∫ _ in x₁..x₂, M :=
          intervalIntegral.integral_mono_on_of_le_Ioo hx₁_le_x₂
            (hf_int.mono_set (by
              rw [uIcc_of_le hx₁_le_x₂, uIcc_of_le (hx₁_pos.le.trans hx₁_le_x₂)]
              exact Icc_subset_Icc_left hx₁_pos.le))
            intervalIntegrable_const hpt
      _ = M * (x₂ - x₁) := by simp [mul_comm]
      _ ≤ M * x₂ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = c_a ^ (-(1 / 2 : ℝ)) * lam ^ (-θ₁) := by
          dsimp only [M, x₂]
          rw [mul_assoc, ← Real.rpow_add hlam_pos]
          have hexp : -(1 / 2 : ℝ) + θ₁ * α / 2 + -δ = -θ₁ := by
            dsimp only [θ₁]; field_simp; ring
          rw [hexp]
  dsimp only [f] at hstep1
  dsimp only [θ₁] at hint1 hint2
  rw [neg_div]
  linarith [hstep1, hsplit, hint1, hint2,
    show (1 + c_a ^ (-(1 / 2 : ℝ))) * lam ^ (-(1 + 2 * δ) / (2 + α)) =
      lam ^ (-(1 + 2 * δ) / (2 + α)) +
        c_a ^ (-(1 / 2 : ℝ)) * lam ^ (-(1 + 2 * δ) / (2 + α)) by ring]

/-- Interval integrability of `s ^ (-β) * (1 + lam ^ 2 * a s ^ 2) ^ (-(1 / 2))` on `[0, u]`. -/
theorem intervalIntegrable_rpow_mul_half {a : ℝ → ℝ}
    (ha_cont : ContinuousOn a (Ico (0 : ℝ) 1)) {β lam u : ℝ}
    (hβ_lt : β < 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    IntervalIntegrable (fun s : ℝ ↦ s ^ (-β) * (1 + lam ^ 2 * a s ^ 2) ^ (-(1 / 2 : ℝ)))
      volume 0 u := by
  have hrpow_β_int : IntervalIntegrable (fun s : ℝ ↦ s ^ (-β)) volume 0 u :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < -β)
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hu0]
  have h1_int : IntegrableOn (fun s : ℝ ↦ s ^ (-β)) (Ioo 0 u) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hu0).mp hrpow_β_int
  have hcont2 : ContinuousOn (fun s : ℝ ↦ (1 + lam ^ 2 * a s ^ 2) ^ (-(1 / 2 : ℝ)))
      (Ioo 0 u) := by
    refine ContinuousOn.rpow_const ?_ fun s _ ↦ Or.inl (by positivity)
    exact continuousOn_const.add (continuousOn_const.mul
      ((ha_cont.mono (Ioo_subset_Ico_self.trans (Ico_subset_Ico le_rfl hu1))).pow 2))
  have hbdd : ∀ᵐ s ∂(volume.restrict (Ioo 0 u)),
      ‖(1 + lam ^ 2 * a s ^ 2) ^ (-(1 / 2 : ℝ))‖ ≤ 1 := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    exact Eventually.of_forall fun s _ ↦ by
      rw [Real.norm_of_nonneg (Real.rpow_pos_of_pos (by positivity) _).le]
      exact rpow_one_add_lam_sq_mul_sq_neg_le_one (by norm_num) lam (a s)
  exact (Integrable.bdd_mul h1_int (hcont2.aestronglyMeasurable measurableSet_Ioo) hbdd).congr
    (Eventually.of_forall fun s ↦ mul_comm _ _)

/-- **Singular-weighted half-power resolvent integral bound**: for `0 < α`,
`0 < δ`, `α * δ < 1`, `β < 1`, `1 ≤ lam`, and `0 < ξ ≤ lam ^ (-δ)`,
`∫ s in 0..ξ, s ^ (-β) * (1 + lam ^ 2 * a s ^ 2) ^ (-(1 / 2 : ℝ)) ≤`
`C * lam ^ max (-(1 + δ) / (1 + α) * (1 - β)) (-(1 - α * δ) / (1 + α) - δ * (1 - β))`. -/
theorem integral_rpow_mul_half_le {a : ℝ → ℝ} {α c_a δ β : ℝ}
    (hα : 0 < α) (hc : 0 < c_a) (ha_low : ∀ x ∈ Ioo (0 : ℝ) 1, c_a * x ^ α ≤ a x)
    (ha_cont : ContinuousOn a (Ico (0 : ℝ) 1)) (hδ : 0 < δ) (hαδ : α * δ < 1)
    (hβ_lt : β < 1) :
    ∃ C > (0 : ℝ), ∀ {lam ξ : ℝ}, 1 ≤ lam → 0 < ξ → ξ ≤ lam ^ (-δ) →
      ∫ s in (0 : ℝ)..ξ, s ^ (-β) * (1 + lam ^ 2 * a s ^ 2) ^ (-(1 / 2 : ℝ)) ≤
        C * lam ^ max (-(1 + δ) / (1 + α) * (1 - β))
          (-(1 - α * δ) / (1 + α) - δ * (1 - β)) := by
  have h1β : 0 < 1 - β := by linarith
  refine ⟨(1 - β)⁻¹ * (1 + c_a ^ (-1 : ℝ)), by positivity, fun {lam ξ} hlam hξ0 hξ_le ↦ ?_⟩
  have hlam_pos : 0 < lam := by linarith
  set θ₂ : ℝ := (1 + δ) / (1 + α)
  have hθ₂_gt : δ < θ₂ := by
    have hc1 := threshold_chain_of_mul_lt_one hα hαδ
    exact hc1.1.trans hc1.2.1
  set x₁ : ℝ := lam ^ (-θ₂)
  set x₂ : ℝ := lam ^ (-δ)
  have hx₁_pos : 0 < x₁ := Real.rpow_pos_of_pos hlam_pos _
  have hx₁_le_x₂ : x₁ ≤ x₂ := Real.rpow_le_rpow_of_exponent_le hlam (by linarith)
  have hx₂_le_one : x₂ ≤ 1 := rpow_neg_le_one_of_one_le hlam hδ.le
  let g : ℝ → ℝ := fun s ↦ s ^ (-β) * (1 + lam ^ 2 * a s ^ 2) ^ (-(1 / 2 : ℝ))
  have hg_int_0x₂ : IntervalIntegrable g volume 0 x₂ :=
    intervalIntegrable_rpow_mul_half ha_cont hβ_lt (hx₁_pos.le.trans hx₁_le_x₂) hx₂_le_one
  have hstep1 : ∫ s in (0 : ℝ)..ξ, g s ≤ ∫ s in (0 : ℝ)..x₂, g s :=
    intervalIntegral.integral_mono_interval le_rfl hξ0.le hξ_le
      (by
        rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
        exact Eventually.of_forall fun s hs ↦ mul_nonneg (Real.rpow_nonneg hs.1.le _)
          (Real.rpow_pos_of_pos (by positivity) _).le)
      hg_int_0x₂
  have hsplit : ∫ s in (0 : ℝ)..x₂, g s = (∫ s in (0 : ℝ)..x₁, g s) + ∫ s in x₁..x₂, g s :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hg_int_0x₂.mono_set (by
        rw [uIcc_of_le hx₁_pos.le, uIcc_of_le (hx₁_pos.le.trans hx₁_le_x₂)]
        exact Icc_subset_Icc_right hx₁_le_x₂))
      (hg_int_0x₂.mono_set (by
        rw [uIcc_of_le hx₁_le_x₂, uIcc_of_le (hx₁_pos.le.trans hx₁_le_x₂)]
        exact Icc_subset_Icc_left hx₁_pos.le))).symm
  have hrpow_β_int : ∀ u : ℝ, 0 ≤ u → IntervalIntegrable (fun s : ℝ ↦ s ^ (-β)) volume 0 u :=
    fun u _ ↦ intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < -β)
  have hint_rpow_0 : ∀ u : ℝ, 0 ≤ u → ∫ s in (0 : ℝ)..u, s ^ (-β) = (1 - β)⁻¹ * u ^ (1 - β) := by
    intro u _
    rw [integral_rpow (Or.inl (by linarith : -1 < -β)), Real.zero_rpow (by linarith : -β + 1 ≠ 0),
      sub_zero, show -β + 1 = 1 - β by ring, div_eq_mul_inv, mul_comm]
  have hint1 : ∫ s in (0 : ℝ)..x₁, g s ≤ (1 - β)⁻¹ * lam ^ (-θ₂ * (1 - β)) := by
    calc ∫ s in (0 : ℝ)..x₁, g s
        ≤ ∫ s in (0 : ℝ)..x₁, s ^ (-β) :=
          intervalIntegral.integral_mono_on hx₁_pos.le
            (hg_int_0x₂.mono_set (by
              rw [uIcc_of_le hx₁_pos.le, uIcc_of_le (hx₁_pos.le.trans hx₁_le_x₂)]
              exact Icc_subset_Icc_right hx₁_le_x₂))
            (hrpow_β_int x₁ hx₁_pos.le) fun s hs ↦ by
              dsimp only [g]
              exact mul_le_of_le_one_right (Real.rpow_nonneg hs.1 _)
                (rpow_one_add_lam_sq_mul_sq_neg_le_one (by norm_num) lam (a s))
      _ = (1 - β)⁻¹ * x₁ ^ (1 - β) := hint_rpow_0 x₁ hx₁_pos.le
      _ = (1 - β)⁻¹ * lam ^ (-θ₂ * (1 - β)) := by
          dsimp only [x₁]; rw [← Real.rpow_mul hlam_pos.le]
  have hint2 : ∫ s in x₁..x₂, g s ≤
      (1 - β)⁻¹ * c_a ^ (-1 : ℝ) * lam ^ (-(1 - α * δ) / (1 + α) - δ * (1 - β)) := by
    set K : ℝ := c_a ^ (-1 : ℝ) * lam ^ (-(1 - α * δ) / (1 + α))
    have hpt : ∀ s ∈ Ioo x₁ x₂, g s ≤ K * s ^ (-β) := fun s hs ↦ by
      have hs01 : s ∈ Ioo (0 : ℝ) 1 := ⟨hx₁_pos.trans hs.1, hs.2.trans_le hx₂_le_one⟩
      have h1 := rpow_one_add_lam_sq_mul_sq_neg_le_rpow (by norm_num : (0 : ℝ) < 1 / 2)
        hc hlam_pos hs01.1 (ha_low s hs01)
      have hspow : s ^ (-2 * α * (1 / 2)) ≤ lam ^ (θ₂ * α) := by
        calc s ^ (-2 * α * (1 / 2))
            ≤ x₁ ^ (-2 * α * (1 / 2)) :=
              Real.rpow_le_rpow_of_nonpos hx₁_pos hs.1.le (by nlinarith)
          _ = lam ^ (-θ₂ * (-2 * α * (1 / 2))) := by
              dsimp only [x₁]; rw [← Real.rpow_mul hlam_pos.le]
          _ = lam ^ (θ₂ * α) := by ring_nf
      have hbound : (1 + lam ^ 2 * a s ^ 2) ^ (-(1 / 2 : ℝ)) ≤ K := by
        calc (1 + lam ^ 2 * a s ^ 2) ^ (-(1 / 2 : ℝ))
            ≤ c_a ^ (-2 * (1 / 2 : ℝ)) * lam ^ (-2 * (1 / 2 : ℝ)) * s ^ (-2 * α * (1 / 2)) := h1
          _ ≤ c_a ^ (-1 : ℝ) * lam ^ (-1 : ℝ) * lam ^ (θ₂ * α) := by
              have hc1 : -2 * (1 / 2 : ℝ) = -1 := by norm_num
              rw [hc1]
              exact mul_le_mul_of_nonneg_left hspow (by positivity)
          _ = K := by
              dsimp only [K]
              rw [mul_assoc, ← Real.rpow_add hlam_pos]
              have hexp : (-1 : ℝ) + θ₂ * α = -(1 - α * δ) / (1 + α) := by
                dsimp only [θ₂]; field_simp; ring
              rw [hexp]
      dsimp only [g]
      rw [mul_comm (s ^ (-β))]
      exact mul_le_mul_of_nonneg_right hbound (Real.rpow_nonneg hs01.1.le _)
    have hrpow_x₁x₂ : IntervalIntegrable (fun s : ℝ ↦ s ^ (-β)) volume x₁ x₂ :=
      (hrpow_β_int x₂ (hx₁_pos.le.trans hx₁_le_x₂)).mono_set
        (by
          rw [uIcc_of_le hx₁_le_x₂, uIcc_of_le (hx₁_pos.le.trans hx₁_le_x₂)]
          exact Icc_subset_Icc_left hx₁_pos.le)
    calc ∫ s in x₁..x₂, g s
        ≤ ∫ s in x₁..x₂, K * s ^ (-β) :=
          intervalIntegral.integral_mono_on_of_le_Ioo hx₁_le_x₂
            (hg_int_0x₂.mono_set (by
              rw [uIcc_of_le hx₁_le_x₂, uIcc_of_le (hx₁_pos.le.trans hx₁_le_x₂)]
              exact Icc_subset_Icc_left hx₁_pos.le))
            (hrpow_x₁x₂.const_mul K) hpt
      _ = K * ∫ s in x₁..x₂, s ^ (-β) := intervalIntegral.integral_const_mul K _
      _ ≤ K * ∫ s in (0 : ℝ)..x₂, s ^ (-β) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [intervalIntegral.integral_of_le hx₁_le_x₂,
            intervalIntegral.integral_of_le (hx₁_pos.le.trans hx₁_le_x₂),
            MeasureTheory.integral_Ioc_eq_integral_Ioo,
            MeasureTheory.integral_Ioc_eq_integral_Ioo]
          exact setIntegral_mono_set
            ((intervalIntegrable_iff_integrableOn_Ioo_of_le (hx₁_pos.le.trans hx₁_le_x₂)).mp
              (hrpow_β_int x₂ (hx₁_pos.le.trans hx₁_le_x₂)))
            ((ae_restrict_iff' measurableSet_Ioo).mpr
              (Eventually.of_forall fun s hs ↦ Real.rpow_nonneg hs.1.le _))
            (Ioo_subset_Ioo_left hx₁_pos.le).eventuallySubset
      _ = K * ((1 - β)⁻¹ * lam ^ (-δ * (1 - β))) := by
          rw [hint_rpow_0 x₂ (hx₁_pos.le.trans hx₁_le_x₂)]
          dsimp only [x₂]; rw [← Real.rpow_mul hlam_pos.le]
      _ = (1 - β)⁻¹ * c_a ^ (-1 : ℝ) * lam ^ (-(1 - α * δ) / (1 + α) - δ * (1 - β)) := by
          dsimp only [K]
          rw [show -(1 - α * δ) / (1 + α) - δ * (1 - β) =
            -(1 - α * δ) / (1 + α) + -δ * (1 - β) by ring, Real.rpow_add hlam_pos]
          ring
  set Emax : ℝ := max (-(1 + δ) / (1 + α) * (1 - β)) (-(1 - α * δ) / (1 + α) - δ * (1 - β))
  have hle1 : lam ^ (-θ₂ * (1 - β)) ≤ lam ^ Emax := by
    dsimp only [θ₂, Emax]
    rw [neg_div]
    exact Real.rpow_le_rpow_of_exponent_le hlam (le_max_left _ _)
  have hle2 : lam ^ (-(1 - α * δ) / (1 + α) - δ * (1 - β)) ≤ lam ^ Emax :=
    Real.rpow_le_rpow_of_exponent_le hlam (le_max_right _ _)
  calc ∫ s in (0 : ℝ)..ξ, g s
      ≤ (1 - β)⁻¹ * lam ^ (-θ₂ * (1 - β)) +
          (1 - β)⁻¹ * c_a ^ (-1 : ℝ) * lam ^ (-(1 - α * δ) / (1 + α) - δ * (1 - β)) := by
        linarith [hstep1, hsplit, hint1, hint2]
    _ ≤ (1 - β)⁻¹ * lam ^ Emax + (1 - β)⁻¹ * c_a ^ (-1 : ℝ) * lam ^ Emax := by
        gcongr
    _ = (1 - β)⁻¹ * (1 + c_a ^ (-1 : ℝ)) * lam ^ Emax := by ring

/-- Unweighted (`β = 0`) half-power resolvent integral bound. -/
theorem integral_rpow_half_le {a : ℝ → ℝ} {α c_a δ : ℝ}
    (hα : 0 < α) (hc : 0 < c_a) (ha_low : ∀ x ∈ Ioo (0 : ℝ) 1, c_a * x ^ α ≤ a x)
    (ha_cont : ContinuousOn a (Ico (0 : ℝ) 1)) (hδ : 0 < δ) (hαδ : α * δ < 1) :
    ∃ C > (0 : ℝ), ∀ {lam ξ : ℝ}, 1 ≤ lam → 0 < ξ → ξ ≤ lam ^ (-δ) →
      ∫ s in (0 : ℝ)..ξ, (1 + lam ^ 2 * a s ^ 2) ^ (-(1 / 2 : ℝ)) ≤
        C * lam ^ (-(1 + δ) / (1 + α)) := by
  obtain ⟨C, hCpos, hC⟩ := integral_rpow_mul_half_le hα hc ha_low ha_cont hδ hαδ
    (by norm_num : (0 : ℝ) < 1)
  refine ⟨C, hCpos, fun {lam ξ} hlam hξ0 hξ_le ↦ ?_⟩
  have h1 := hC hlam hξ0 hξ_le
  simp only [neg_zero, Real.rpow_zero, one_mul, sub_zero, mul_one] at h1
  have hexp : max (-(1 + δ) / (1 + α)) (-(1 - α * δ) / (1 + α) - δ) = -(1 + δ) / (1 + α) := by
    have heq : -(1 - α * δ) / (1 + α) - δ = -(1 + δ) / (1 + α) := by
      field_simp; ring
    rw [heq, max_self]
  rwa [hexp] at h1

/-- **Inverse resolvent weight integral bound**: for `0 < α`, `0 < δ`,
`α * δ < 1`, `1 ≤ lam`, and `0 < ξ ≤ lam ^ (-δ)`,
`∫ s in 0..ξ, (1 + lam ^ 2 * a s ^ 2)⁻¹ ≤ C * lam ^ (-(2 + δ) / (1 + 2 * α))`. -/
theorem integral_rpow_inv_le {a : ℝ → ℝ} {α c_a δ : ℝ}
    (hα : 0 < α) (hc : 0 < c_a) (ha_low : ∀ x ∈ Ioo (0 : ℝ) 1, c_a * x ^ α ≤ a x)
    (ha_cont : ContinuousOn a (Ico (0 : ℝ) 1)) (hδ : 0 < δ) (hαδ : α * δ < 1) :
    ∃ C > (0 : ℝ), ∀ {lam ξ : ℝ}, 1 ≤ lam → 0 < ξ → ξ ≤ lam ^ (-δ) →
      ∫ s in (0 : ℝ)..ξ, (1 + lam ^ 2 * a s ^ 2)⁻¹ ≤
        C * lam ^ (-(2 + δ) / (1 + 2 * α)) := by
  refine ⟨1 + c_a ^ (-2 : ℝ), by positivity, fun {lam ξ} hlam hξ0 hξ_le ↦ ?_⟩
  have hlam_pos : 0 < lam := by linarith
  set θ₃ : ℝ := (2 + δ) / (1 + 2 * α)
  have hθ₃_gt : δ < θ₃ := by
    have hc1 := threshold_chain_of_mul_lt_one hα hαδ
    exact hc1.1.trans (hc1.2.1.trans hc1.2.2.1)
  set x₁ : ℝ := lam ^ (-θ₃)
  set x₂ : ℝ := lam ^ (-δ)
  have hx₁_pos : 0 < x₁ := Real.rpow_pos_of_pos hlam_pos _
  have hx₁_le_x₂ : x₁ ≤ x₂ := Real.rpow_le_rpow_of_exponent_le hlam (by linarith)
  have hx₂_le_one : x₂ ≤ 1 := rpow_neg_le_one_of_one_le hlam hδ.le
  let f : ℝ → ℝ := fun s ↦ (1 + lam ^ 2 * a s ^ 2) ^ (-(1 : ℝ))
  have hf_eq : ∀ s : ℝ, (1 + lam ^ 2 * a s ^ 2)⁻¹ = f s := fun s ↦
    (Real.rpow_neg_one (1 + lam ^ 2 * a s ^ 2)).symm
  simp_rw [hf_eq]
  have hf_int : IntervalIntegrable f volume 0 x₂ :=
    intervalIntegrable_rpow_one_add_lam_sq_of_le_one ha_cont zero_le_one lam le_rfl
      (hx₁_pos.le.trans hx₁_le_x₂) hx₂_le_one
  have hstep1 : ∫ s in (0 : ℝ)..ξ, f s ≤ ∫ s in (0 : ℝ)..x₂, f s :=
    intervalIntegral.integral_mono_interval le_rfl hξ0.le hξ_le
      (Eventually.of_forall fun _ ↦ (Real.rpow_pos_of_pos (by positivity) _).le) hf_int
  have hsplit : ∫ s in (0 : ℝ)..x₂, f s = (∫ s in (0 : ℝ)..x₁, f s) + ∫ s in x₁..x₂, f s :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hf_int.mono_set (by
        rw [uIcc_of_le hx₁_pos.le, uIcc_of_le (hx₁_pos.le.trans hx₁_le_x₂)]
        exact Icc_subset_Icc_right hx₁_le_x₂))
      (hf_int.mono_set (by
        rw [uIcc_of_le hx₁_le_x₂, uIcc_of_le (hx₁_pos.le.trans hx₁_le_x₂)]
        exact Icc_subset_Icc_left hx₁_pos.le))).symm
  have hint1 : ∫ s in (0 : ℝ)..x₁, f s ≤ lam ^ (-θ₃) := by
    calc ∫ s in (0 : ℝ)..x₁, f s
        ≤ ∫ _ in (0 : ℝ)..x₁, (1 : ℝ) :=
          intervalIntegral.integral_mono_on hx₁_pos.le
            (hf_int.mono_set (by
              rw [uIcc_of_le hx₁_pos.le, uIcc_of_le (hx₁_pos.le.trans hx₁_le_x₂)]
              exact Icc_subset_Icc_right hx₁_le_x₂))
            intervalIntegrable_const fun s _ ↦
              rpow_one_add_lam_sq_mul_sq_neg_le_one zero_le_one lam (a s)
      _ = x₁ := by simp
  have hint2 : ∫ s in x₁..x₂, f s ≤ c_a ^ (-2 : ℝ) * lam ^ (-θ₃) := by
    set M : ℝ := c_a ^ (-2 : ℝ) * lam ^ (-2 + θ₃ * (2 * α))
    have hpt : ∀ s ∈ Ioo x₁ x₂, f s ≤ M := fun s hs ↦ by
      have hs01 : s ∈ Ioo (0 : ℝ) 1 := ⟨hx₁_pos.trans hs.1, hs.2.trans_le hx₂_le_one⟩
      have h1 := rpow_one_add_lam_sq_mul_sq_neg_le_rpow zero_lt_one
        hc hlam_pos hs01.1 (ha_low s hs01)
      have hspow : s ^ (-2 * α * 1) ≤ lam ^ (θ₃ * (2 * α)) := by
        calc s ^ (-2 * α * 1)
            ≤ x₁ ^ (-2 * α * 1) :=
              Real.rpow_le_rpow_of_nonpos hx₁_pos hs.1.le (by nlinarith)
          _ = lam ^ (-θ₃ * (-2 * α * 1)) := by
              dsimp only [x₁]; rw [← Real.rpow_mul hlam_pos.le]
          _ = lam ^ (θ₃ * (2 * α)) := by ring_nf
      calc f s ≤ c_a ^ (-2 * (1 : ℝ)) * lam ^ (-2 * (1 : ℝ)) * s ^ (-2 * α * 1) := h1
        _ ≤ c_a ^ (-2 : ℝ) * lam ^ (-2 : ℝ) * lam ^ (θ₃ * (2 * α)) := by
            have hc1 : -2 * (1 : ℝ) = -2 := by norm_num
            rw [hc1]
            exact mul_le_mul_of_nonneg_left hspow (by positivity)
        _ = M := by
            dsimp only [M]
            rw [mul_assoc, ← Real.rpow_add hlam_pos]
    calc ∫ s in x₁..x₂, f s
        ≤ ∫ _ in x₁..x₂, M :=
          intervalIntegral.integral_mono_on_of_le_Ioo hx₁_le_x₂
            (hf_int.mono_set (by
              rw [uIcc_of_le hx₁_le_x₂, uIcc_of_le (hx₁_pos.le.trans hx₁_le_x₂)]
              exact Icc_subset_Icc_left hx₁_pos.le))
            intervalIntegrable_const hpt
      _ = M * (x₂ - x₁) := by simp [mul_comm]
      _ ≤ M * x₂ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = c_a ^ (-2 : ℝ) * lam ^ (-θ₃) := by
          dsimp only [M, x₂]
          rw [mul_assoc, ← Real.rpow_add hlam_pos]
          have hexp : (-2 : ℝ) + θ₃ * (2 * α) + -δ = -θ₃ := by
            dsimp only [θ₃]; field_simp; ring
          rw [hexp]
  dsimp only [f] at hstep1
  dsimp only [θ₃] at hint1 hint2
  rw [← neg_div] at hint1 hint2
  linarith [hstep1, hsplit, hint1, hint2,
    show (1 + c_a ^ (-2 : ℝ)) * lam ^ (-(2 + δ) / (1 + 2 * α)) =
      lam ^ (-(2 + δ) / (1 + 2 * α)) +
        c_a ^ (-2 : ℝ) * lam ^ (-(2 + δ) / (1 + 2 * α)) by ring]

end KernelIntegrals

end Papers.arxiv_2111_06431
