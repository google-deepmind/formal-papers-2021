module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R B Paris, "The asymptotic expansion of a
   Mathieu-exponential series", arXiv:2111.09623 (v2), https://arxiv.org/abs/2111.09623. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_09623.BesselKSlitDeriv
public import Papers.arxiv_2111_09623.BesselSums
public import Papers.arxiv_2111_09623.LaplaceMathieuBase

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Bounds
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Parameter-Shift Differentiation Recurrences

This module develops in Lean with standard axioms the parameter-shift differentiation recurrences
with respect to $a \in \Sigma_{\pi / 2}$ for the components of `` and ``
(`main.tex` Section 4, lines 469–475):

1. `besselSumMinusHol_add_one_eq_neg_deriv` and `besselSumPlusHol_add_one_eq_neg_deriv`:
   $-(2\mu a)^{-1} \partial_a T_{\mu,\mathrm{hol}}(a; \lambda) = T_{\mu+1,\mathrm{hol}}(a; \lambda)$
   (and analogously for $\hat{T}_{\mu,\mathrm{hol}}$) for all $\mu \ne 0$.
2. `half_div_cpow_add_one_eq_neg_deriv` and `laplaceMathieuIntegral_add_one_eq_neg_deriv`:
   $-(2\mu a)^{-1} \partial_a (\frac{1}{2} a^{-2\mu}) = \frac{1}{2} a^{-2(\mu+1)}$ and
   $-(2\mu a)^{-1} \partial_a J_\mu(a; \lambda) = J_{\mu+1}(a; \lambda)$.

## Source correspondence

* `main.tex` (`arXiv:2111.09623v2`), Section 4 (lines 469–475).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set MeasureTheory
open scoped Nat Topology Real

namespace Papers.arxiv_2111_09623

private lemma const_mul_openSector_mem_openSector {d : ℕ} (hd : 1 ≤ d) (s : ℝ)
    (lam : ℝ) :
    ((d : ℂ) * (Real.pi : ℂ) + (s : ℂ) * Complex.I * (lam : ℂ)) ∈
      Complex.openSector (Real.pi / 2) := by
  rw [Complex.mem_openSector_pi_div_two_iff]
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hre : ((d : ℂ) * (Real.pi : ℂ) + (s : ℂ) * Complex.I * (lam : ℂ)).re =
      (d : ℝ) * Real.pi := by simp
  rw [hre]
  positivity

private lemma hasDerivAt_besselSumHol_raw_branch (μ lam : ℝ) (d : ℕ) (hd1 : 1 ≤ d) (hd2 : d ≤ 2)
    (s : ℝ) (hs : s = 1 ∨ s = -1) {a : ℂ} (ha : a ∈ Complex.openSector (Real.pi / 2)) :
    let c : ℕ → ℂ := fun k ↦ ((2 * k + d : ℕ) : ℂ) * (Real.pi : ℂ) +
      (s : ℂ) * Complex.I * (lam : ℂ)
    let raw : ℝ → ℕ → ℂ → ℂ := fun μ₀ k z ↦ z ^ ((1 - 2 * μ₀ : ℝ) : ℂ) *
      (besselKSlit (1 / 2 - μ₀) (c k * z) / (c k * z) ^ ((1 / 2 - μ₀ : ℝ) : ℂ))
    Summable (fun k : ℕ ↦ raw μ k a) ∧
      Summable (fun k : ℕ ↦ raw (μ + 1) k a) ∧
      HasDerivAt (fun z : ℂ ↦ ∑' k : ℕ, raw μ k z)
        (-a * ∑' k : ℕ, raw (μ + 1) k a) a := by
  intro c raw
  have ha_re : 0 < a.re := Complex.mem_openSector_pi_div_two_iff.mp ha
  have ha0 : a ≠ 0 := (Complex.mem_openSector_iff.mp ha).1
  let r : ℝ := a.re / 4
  have hr : 0 < r := by dsimp [r]; linarith
  let R : ℝ := ‖a‖ + r
  have hR : 0 < R := by positivity
  have hball_sec : ∀ w ∈ Metric.ball a r, w ∈ Complex.openSector (Real.pi / 2) := fun w hw ↦ by
    rw [Complex.mem_openSector_pi_div_two_iff]
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have hdre : |w.re - a.re| < r := (Complex.abs_re_le_norm (w - a)).trans_lt hw
    dsimp [r] at hdre ⊢; linarith [(abs_lt.mp hdre).1]
  have hball_bounds : ∀ w ∈ Metric.ball a r, r ≤ w.re ∧ ‖w‖ ≤ R := fun w hw ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have hdre : |w.re - a.re| < r := (Complex.abs_re_le_norm (w - a)).trans_lt hw
    have h1 := (abs_lt.mp hdre).1
    have hw_norm : ‖w‖ ≤ R := by
      have ht := norm_add_le (w - a) a
      rw [sub_add_cancel] at ht
      dsimp [R]; linarith
    exact ⟨by dsimp [r] at h1 ⊢; linarith, hw_norm⟩
  have hc_mem : ∀ k : ℕ, c k ∈ Complex.openSector (Real.pi / 2) := fun k ↦
    const_mul_openSector_mem_openSector (by omega) s lam
  have hraw_diff : ∀ (k : ℕ), ∀ w ∈ Metric.ball a r,
      HasDerivAt (raw μ k) (-w * raw (μ + 1) k w) w := fun k w hw ↦
    hasDerivAt_cpow_mul_besselKSlit_div μ (hc_mem k) (hball_sec w hw)
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt ((|lam| * R + 1) / (Real.pi * r))
  let C₁ : ℝ := (2 * Real.pi + |lam|) * R
  have hC₁ : 0 < C₁ := by positivity
  let p : ℝ := max 0 (μ - 1 / 2)
  have hp0 : 0 ≤ p := le_max_left _ _
  let B₁ : ℝ := max 1 (C₁ ^ p)
  let K_const : ℝ := Real.sqrt (2 * Real.pi) * Real.exp ((1 / 2 - μ) ^ 2 / 2)
  let P_pow : ℝ := max (r ^ (1 - 2 * μ)) (R ^ (1 - 2 * μ))
  have hP_pow : 0 ≤ P_pow := by positivity
  have hpow_bd : ∀ w ∈ Metric.ball a r, ‖w ^ ((1 - 2 * μ : ℝ) : ℂ)‖ ≤ P_pow := fun w hw ↦ by
    obtain ⟨hw_re, hw_norm⟩ := hball_bounds w hw
    have hw_ge_r : r ≤ ‖w‖ := hw_re.trans (Complex.re_le_norm w)
    rw [Complex.norm_cpow_real]
    rcases le_or_gt 0 (1 - 2 * μ) with h12 | h12
    · exact (Real.rpow_le_rpow (norm_nonneg w) hw_norm h12).trans (le_max_right _ _)
    · exact (Real.rpow_le_rpow_of_nonpos hr hw_ge_r h12.le).trans (le_max_left _ _)
  have hM_fin : ∀ k : ℕ, ∃ M : ℝ, ∀ w ∈ Metric.closedBall a r,
      ‖besselKSlit (1 / 2 - μ) (c k * w) / (c k * w) ^ ((1 / 2 - μ : ℝ) : ℂ)‖ ≤ M := fun k ↦ by
    have hcball_sec : ∀ w ∈ Metric.closedBall a r, w ∈ Complex.openSector (Real.pi / 2) :=
      fun w hw ↦ by
        rw [Complex.mem_openSector_pi_div_two_iff]
        rw [Metric.mem_closedBall, dist_eq_norm] at hw
        have hdre : |w.re - a.re| ≤ r := (Complex.abs_re_le_norm (w - a)).trans hw
        dsimp [r] at hdre ⊢; linarith [(abs_le.mp hdre).1]
    have hcont : ContinuousOn (fun w : ℂ ↦
        ‖besselKSlit (1 / 2 - μ) (c k * w) / (c k * w) ^ ((1 / 2 - μ : ℝ) : ℂ)‖)
        (Metric.closedBall a r) := by
      refine ContinuousOn.norm (ContinuousOn.div ?_ ?_ ?_)
      · refine (analyticOnNhd_besselKSlit (1 / 2 - μ)).continuousOn.comp
          (continuous_const.mul continuous_id).continuousOn fun w hw ↦ ?_
        have hm := Complex.mul_mem_openSector_add (hc_mem k) (hcball_sec w hw)
          (by linarith [Real.pi_pos])
        rw [add_halves] at hm
        exact Complex.openSector_subset_slitPlane le_rfl hm
      · refine ContinuousOn.cpow (continuous_const.mul continuous_id).continuousOn
          continuousOn_const fun w hw ↦ ?_
        have hm := Complex.mul_mem_openSector_add (hc_mem k) (hcball_sec w hw)
          (by linarith [Real.pi_pos])
        rw [add_halves] at hm
        exact Complex.openSector_subset_slitPlane le_rfl hm
      · intro w hw
        have hm := Complex.mul_mem_openSector_add (hc_mem k) (hcball_sec w hw)
          (by linarith [Real.pi_pos])
        rw [add_halves] at hm
        have h0 := (Complex.mem_openSector_iff.mp hm).1
        rw [Complex.cpow_def_of_ne_zero h0]; exact Complex.exp_ne_zero _
    obtain ⟨w₀, _, hw₀⟩ := (isCompact_closedBall a r).exists_isMaxOn
      ⟨a, Metric.mem_closedBall_self hr.le⟩ hcont
    exact ⟨‖besselKSlit (1 / 2 - μ) (c k * w₀) / (c k * w₀) ^ ((1 / 2 - μ : ℝ) : ℂ)‖,
      fun w hw ↦ hw₀ hw⟩
  choose Mf hMf using hM_fin
  have ht_decay :
      Summable (fun k : ℕ ↦ ((k : ℝ) + 1) ^ p * Real.exp (-(Real.pi * r) * (k : ℝ))) := by
    have ht := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero p ((Real.pi * r) / 2) (by positivity)
    have ht_nat : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) ^ p *
        Real.exp (-((Real.pi * r) / 2) * ((k : ℝ) + 1))) atTop (𝓝 0) :=
      ht.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (ht_nat.eventually (eventually_le_nhds zero_lt_one))
    rw [← summable_nat_add_iff N]
    have hgeom : Summable (fun k : ℕ ↦ Real.exp (Real.pi * r) *
        (Real.exp (-((Real.pi * r) / 2))) ^ (k + N)) :=
      ((summable_geometric_of_lt_one (Real.exp_nonneg _)
        (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity)))).comp_injective
        (add_left_injective N)).mul_left _
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hgeom
    have hexp : Real.exp (-(Real.pi * r) * ((k + N : ℕ) : ℝ)) =
        Real.exp (Real.pi * r) * Real.exp (-((Real.pi * r) / 2) * (((k + N : ℕ) : ℝ) + 1)) *
          Real.exp (-((Real.pi * r) / 2) * (((k + N : ℕ) : ℝ) + 1)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have h1 := hN (k + N) (Nat.le_add_left N k)
    have h2 : Real.exp (-((Real.pi * r) / 2) * (((k + N : ℕ) : ℝ) + 1)) ≤
        Real.exp (-((Real.pi * r) / 2) * ((k + N : ℕ) : ℝ)) :=
      Real.exp_le_exp.mpr (by
        have hpos : 0 < Real.pi * r := by positivity
        nlinarith [Nat.cast_nonneg (α := ℝ) (k + N)])
    calc (((k + N : ℕ) : ℝ) + 1) ^ p * Real.exp (-(Real.pi * r) * ((k + N : ℕ) : ℝ))
        = (Real.exp (Real.pi * r) * ((((k + N : ℕ) : ℝ) + 1) ^ p *
            Real.exp (-((Real.pi * r) / 2) * (((k + N : ℕ) : ℝ) + 1)))) *
            Real.exp (-((Real.pi * r) / 2) * (((k + N : ℕ) : ℝ) + 1)) := by rw [hexp]; ring
      _ ≤ (Real.exp (Real.pi * r) * 1) *
            Real.exp (-((Real.pi * r) / 2) * ((k + N : ℕ) : ℝ)) := by gcongr
      _ = Real.exp (Real.pi * r) * (Real.exp (-((Real.pi * r) / 2))) ^ (k + N) := by
          rw [mul_one, ← Real.exp_nat_mul]; congr 2; ring
  let tail : ℕ → ℝ := fun k ↦
    K_const * B₁ * (((k : ℝ) + 1) ^ p * Real.exp (-(Real.pi * r) * (k : ℝ)))
  let u : ℕ → ℝ := fun k ↦ P_pow * (if k < K₀ then Mf k else tail k)
  have hu_sum : Summable u := by
    refine Summable.mul_left P_pow ?_
    rw [← summable_nat_add_iff K₀]
    refine ((ht_decay.mul_left (K_const * B₁)).comp_injective
      (add_left_injective K₀)).congr fun k ↦ ?_
    dsimp [tail]; simp [Nat.not_lt.mpr (Nat.le_add_left K₀ k)]
  have hu_bd : ∀ (k : ℕ), ∀ w ∈ Metric.ball a r, ‖raw μ k w‖ ≤ u k := by
    intro k w hw
    dsimp only [raw]
    rw [norm_mul]
    refine mul_le_mul (hpow_bd w hw) ?_ (norm_nonneg _) hP_pow
    by_cases hk : k < K₀
    · simp only [hk, ↓reduceIte]; exact hMf k w (Metric.ball_subset_closedBall hw)
    · simp only [hk, ↓reduceIte]
      have hkK : K₀ ≤ k := Nat.not_lt.mp hk
      obtain ⟨hw_re, hw_norm⟩ := hball_bounds w hw
      have hre_cw : (c k * w).re = ((2 * k + d : ℕ) : ℝ) * Real.pi * w.re - s * lam * w.im := by
        dsimp [c]; simp [Complex.mul_re]
      have hre_lb : Real.pi * r * (k : ℝ) + 1 ≤
          ((2 * k + d : ℕ) : ℝ) * Real.pi * w.re - |lam| * ‖w‖ := by
        have hk_gt : (|lam| * R + 1) / (Real.pi * r) < (k : ℝ) + 1 :=
          hK₀.trans_le (by exact_mod_cast (by omega : K₀ ≤ k + 1))
        have hk_mul : |lam| * R + 1 < ((k : ℝ) + 1) * (Real.pi * r) :=
          (div_lt_iff₀ (by positivity)).mp hk_gt
        have h2k : ((2 * k + d : ℕ) : ℝ) ≥ 2 * (k : ℝ) + 1 := by
          have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
          push_cast; linarith
        have h1 : Real.pi * r * (k : ℝ) + ((k : ℝ) + 1) * (Real.pi * r) ≤
            ((2 * k + d : ℕ) : ℝ) * Real.pi * w.re := by
          have hleft : Real.pi * r * (k : ℝ) + ((k : ℝ) + 1) * (Real.pi * r) =
              (2 * (k : ℝ) + 1) * Real.pi * r := by ring
          rw [hleft]
          exact mul_le_mul (mul_le_mul_of_nonneg_right h2k Real.pi_pos.le) hw_re hr.le
            (by positivity)
        have h2 : |lam| * ‖w‖ ≤ |lam| * R := mul_le_mul_of_nonneg_left hw_norm (abs_nonneg lam)
        linarith
      have habs : s * lam * w.im ≤ |lam| * ‖w‖ := by
        have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> simp
        calc s * lam * w.im ≤ |s * lam * w.im| := le_abs_self _
          _ = |s| * |lam| * |w.im| := by rw [abs_mul, abs_mul]
          _ = |lam| * |w.im| := by rw [hs_abs, one_mul]
          _ ≤ |lam| * ‖w‖ := mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm w) (abs_nonneg lam)
      have hk0 : 0 ≤ Real.pi * r * (k : ℝ) := by positivity
      have hX1 : 1 ≤ (c k * w).re := by linarith
      have hXre : Real.pi * r * (k : ℝ) ≤ (c k * w).re := by linarith
      have hXn : ‖c k * w‖ ≤ C₁ * ((k : ℝ) + 1) := by
        have h1 : ‖((2 * k + d : ℕ) : ℂ) * (Real.pi : ℂ)‖ = ((2 * k + d : ℕ) : ℝ) * Real.pi := by
          have hc : ((2 * k + d : ℕ) : ℂ) * (Real.pi : ℂ) =
              ((((2 * k + d : ℕ) : ℝ) * Real.pi : ℝ) : ℂ) := by push_cast; ring
          rw [hc, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        have h2 : ‖(s : ℂ) * Complex.I * (lam : ℂ)‖ = |lam| := by
          rcases hs with rfl | rfl <;> simp
        have htri : ‖c k‖ ≤ ((2 * k + d : ℕ) : ℝ) * Real.pi + |lam| := by
          dsimp [c]; exact (norm_add_le _ _).trans_eq (by rw [h1, h2])
        have h3 : ((2 * k + d : ℕ) : ℝ) * Real.pi + |lam| ≤
            (2 * Real.pi + |lam|) * ((k : ℝ) + 1) := by
          have hd_r : (d : ℝ) ≤ 2 := by exact_mod_cast hd2
          push_cast; nlinarith [Real.pi_pos, abs_nonneg lam, Nat.cast_nonneg (α := ℝ) k]
        rw [norm_mul]
        calc ‖c k‖ * ‖w‖ ≤ ((2 * Real.pi + |lam|) * ((k : ℝ) + 1)) * R :=
              mul_le_mul (htri.trans h3) hw_norm (norm_nonneg w) (by positivity)
          _ = C₁ * ((k : ℝ) + 1) := by dsimp [C₁]; ring
      have hX_pos : 0 < (c k * w).re := by linarith
      have hXn1 : 1 ≤ ‖c k * w‖ := hX1.trans (Complex.re_le_norm _)
      have hpow1 := Real.rpow_le_rpow_of_exponent_le hXn1 (le_max_right _ _ : μ - 1 / 2 ≤ p)
      have hpow2 : ‖c k * w‖ ^ p ≤ (C₁ * ((k : ℝ) + 1)) ^ p :=
        Real.rpow_le_rpow (norm_nonneg _) hXn hp0
      rw [Real.mul_rpow hC₁.le (by positivity)] at hpow2
      have hpow2' := mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) (C₁ ^ p))
        (by positivity : 0 ≤ ((k : ℝ) + 1) ^ p)
      have hpow_le : max 1 (‖c k * w‖ ^ (μ - 1 / 2)) ≤ B₁ * ((k : ℝ) + 1) ^ p :=
        max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _)
          (Real.one_le_rpow (by linarith) hp0)) (hpow1.trans (hpow2.trans hpow2'))
      have hK_bd : ‖besselKSlit (1 / 2 - μ) (c k * w) /
          (c k * w) ^ ((1 / 2 - μ : ℝ) : ℂ)‖ ≤
          K_const * max 1 (‖c k * w‖ ^ (μ - 1 / 2)) * Real.exp (-(c k * w).re) := by
        rw [norm_div, besselKSlit_eq_besselK (1 / 2 - μ) hX_pos, Complex.norm_cpow_real,
          div_eq_mul_inv, ← Real.rpow_neg (norm_nonneg _), show -(1 / 2 - μ) = μ - 1 / 2 by ring]
        have hK := (Complex.norm_besselK_le (1 / 2 - μ) (c k * w)).trans
          (Real.besselK_le_sqrt_two_mul_pi_div_mul_exp (1 / 2 - μ) hX_pos)
        have hsqrt := Real.sqrt_le_sqrt (div_le_self (by positivity : (0 : ℝ) ≤ 2 * Real.pi) hX1)
        have hexp : Real.exp (-(c k * w).re + (1 / 2 - μ) ^ 2 / (2 * (c k * w).re)) ≤
            Real.exp ((1 / 2 - μ) ^ 2 / 2) * Real.exp (-(c k * w).re) := by
          have hdiv := div_le_div_of_nonneg_left (sq_nonneg (1 / 2 - μ)) two_pos
            (by linarith : 2 ≤ 2 * (c k * w).re)
          exact (Real.exp_le_exp.mpr (by linarith)).trans_eq (Real.exp_add _ _)
        have hpow_m : ‖c k * w‖ ^ (μ - 1 / 2) ≤ max 1 (‖c k * w‖ ^ (μ - 1 / 2)) := le_max_right _ _
        calc ‖Complex.besselK (1 / 2 - μ) (c k * w)‖ * ‖c k * w‖ ^ (μ - 1 / 2)
            ≤ (Real.sqrt (2 * Real.pi / (c k * w).re) *
                Real.exp (-(c k * w).re + (1 / 2 - μ) ^ 2 / (2 * (c k * w).re))) *
                max 1 (‖c k * w‖ ^ (μ - 1 / 2)) := by gcongr
          _ ≤ (Real.sqrt (2 * Real.pi) *
                (Real.exp ((1 / 2 - μ) ^ 2 / 2) * Real.exp (-(c k * w).re))) *
                max 1 (‖c k * w‖ ^ (μ - 1 / 2)) := by gcongr
          _ = K_const * max 1 (‖c k * w‖ ^ (μ - 1 / 2)) * Real.exp (-(c k * w).re) := by
                dsimp [K_const]; ring
      have hexp_re : Real.exp (-(c k * w).re) ≤ Real.exp (-(Real.pi * r) * (k : ℝ)) :=
        Real.exp_le_exp.mpr (by linarith)
      dsimp only [tail]
      calc ‖besselKSlit (1 / 2 - μ) (c k * w) / (c k * w) ^ ((1 / 2 - μ : ℝ) : ℂ)‖
          ≤ K_const * max 1 (‖c k * w‖ ^ (μ - 1 / 2)) * Real.exp (-(c k * w).re) := hK_bd
        _ ≤ K_const * (B₁ * ((k : ℝ) + 1) ^ p) * Real.exp (-(Real.pi * r) * (k : ℝ)) := by gcongr
        _ = K_const * B₁ * (((k : ℝ) + 1) ^ p * Real.exp (-(Real.pi * r) * (k : ℝ))) := by ring
  have hsum_raw0 : Summable (fun k : ℕ ↦ raw μ k a) :=
    Summable.of_norm (hu_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun k ↦ hu_bd k a (Metric.mem_ball_self hr)))
  have hdiff_ball : DifferentiableOn ℂ (fun w : ℂ ↦ ∑' k : ℕ, raw μ k w) (Metric.ball a r) :=
    Complex.differentiableOn_tsum_of_summable_norm hu_sum
      (fun k w hw ↦ (hraw_diff k w hw).differentiableAt.differentiableWithinAt)
      Metric.isOpen_ball hu_bd
  have hsum_deriv : HasSum (fun k : ℕ ↦ deriv (raw μ k) a)
      (deriv (fun z : ℂ ↦ ∑' k : ℕ, raw μ k z) a) :=
    Complex.hasSum_deriv_of_summable_norm hu_sum
      (fun k w hw ↦ (hraw_diff k w hw).differentiableAt.differentiableWithinAt)
      Metric.isOpen_ball hu_bd (Metric.mem_ball_self hr)
  have hderiv_eq : ∀ k : ℕ, deriv (raw μ k) a = -a * raw (μ + 1) k a := fun k ↦
    (hraw_diff k a (Metric.mem_ball_self hr)).deriv
  have hsum_raw1 : Summable (fun k : ℕ ↦ raw (μ + 1) k a) := by
    have hs' : Summable (fun k : ℕ ↦ (-a)⁻¹ * deriv (raw μ k) a) :=
      hsum_deriv.summable.mul_left (-a)⁻¹
    refine hs'.congr fun k ↦ ?_
    rw [hderiv_eq k, ← mul_assoc, inv_mul_cancel₀ (neg_ne_zero.mpr ha0), one_mul]
  have hrhs_sum : HasSum (fun k : ℕ ↦ deriv (raw μ k) a)
      (-a * ∑' k : ℕ, raw (μ + 1) k a) :=
    (hsum_raw1.hasSum.mul_left (-a)).congr_fun fun k ↦ hderiv_eq k
  rw [← hsum_deriv.unique hrhs_sum]
  exact ⟨hsum_raw0, hsum_raw1, (hdiff_ball.differentiableAt
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))).hasDerivAt⟩

private lemma besselSumHol_add_one_eq_neg_deriv_aux {μ lam : ℝ} (hμ : μ ≠ 0) (d : ℕ)
    (hd1 : 1 ≤ d) (hd2 : d ≤ 2) {a : ℂ} (ha : a ∈ Complex.openSector (Real.pi / 2)) :
    let sumFn : ℝ → ℂ → ℂ := fun μ₀ z ↦
      (Real.Gamma (1 - μ₀) : ℂ) /
          ((Real.sqrt Real.pi : ℂ) * (2 : ℂ) ^ ((μ₀ - 1 / 2 : ℝ) : ℂ)) *
        z ^ ((1 - 2 * μ₀ : ℝ) : ℂ) *
        ∑' k : ℕ,
          (Complex.I * Complex.exp (-Complex.I * (Real.pi : ℂ) * (μ₀ : ℂ)) *
            (besselKSlit (1 / 2 - μ₀)
                (((2 * k + d : ℕ) : ℂ) * (Real.pi : ℂ) * z + Complex.I * (lam : ℂ) * z) /
              (((2 * k + d : ℕ) : ℂ) * (Real.pi : ℂ) * z + Complex.I * (lam : ℂ) * z) ^
                ((1 / 2 - μ₀ : ℝ) : ℂ)) -
          Complex.I * Complex.exp (Complex.I * (Real.pi : ℂ) * (μ₀ : ℂ)) *
            (besselKSlit (1 / 2 - μ₀)
                (((2 * k + d : ℕ) : ℂ) * (Real.pi : ℂ) * z - Complex.I * (lam : ℂ) * z) /
              (((2 * k + d : ℕ) : ℂ) * (Real.pi : ℂ) * z - Complex.I * (lam : ℂ) * z) ^
                ((1 / 2 - μ₀ : ℝ) : ℂ)))
    sumFn (μ + 1) a = -(1 / (2 * (μ : ℂ) * a)) * deriv (sumFn μ) a := by
  intro sumFn
  have ha0 : a ≠ 0 := (Complex.mem_openSector_iff.mp ha).1
  have hμ0 : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ
  let cp : ℕ → ℂ := fun k ↦ ((2 * k + d : ℕ) : ℂ) * (Real.pi : ℂ) +
    ((1 : ℝ) : ℂ) * Complex.I * (lam : ℂ)
  let cm : ℕ → ℂ := fun k ↦ ((2 * k + d : ℕ) : ℂ) * (Real.pi : ℂ) +
    ((-1 : ℝ) : ℂ) * Complex.I * (lam : ℂ)
  let raw_p : ℝ → ℕ → ℂ → ℂ := fun μ₀ k z ↦ z ^ ((1 - 2 * μ₀ : ℝ) : ℂ) *
    (besselKSlit (1 / 2 - μ₀) (cp k * z) / (cp k * z) ^ ((1 / 2 - μ₀ : ℝ) : ℂ))
  let raw_m : ℝ → ℕ → ℂ → ℂ := fun μ₀ k z ↦ z ^ ((1 - 2 * μ₀ : ℝ) : ℂ) *
    (besselKSlit (1 / 2 - μ₀) (cm k * z) / (cm k * z) ^ ((1 / 2 - μ₀ : ℝ) : ℂ))
  have h_p := fun (z : ℂ) (hz : z ∈ Complex.openSector (Real.pi / 2)) ↦
    hasDerivAt_besselSumHol_raw_branch μ lam d hd1 hd2 1 (Or.inl rfl) hz
  have h_m := fun (z : ℂ) (hz : z ∈ Complex.openSector (Real.pi / 2)) ↦
    hasDerivAt_besselSumHol_raw_branch μ lam d hd1 hd2 (-1) (Or.inr rfl) hz
  let P : ℝ → ℂ := fun μ₀ ↦ (Real.Gamma (1 - μ₀) : ℂ) /
    ((Real.sqrt Real.pi : ℂ) * (2 : ℂ) ^ ((μ₀ - 1 / 2 : ℝ) : ℂ))
  let ep : ℝ → ℂ := fun μ₀ ↦ Complex.I * Complex.exp (-Complex.I * (Real.pi : ℂ) * (μ₀ : ℂ))
  let em : ℝ → ℂ := fun μ₀ ↦ Complex.I * Complex.exp (Complex.I * (Real.pi : ℂ) * (μ₀ : ℂ))
  have hsum_eq : ∀ (μ₀ : ℝ), ∀ z ∈ Complex.openSector (Real.pi / 2),
      Summable (fun k : ℕ ↦ raw_p μ₀ k z) → Summable (fun k : ℕ ↦ raw_m μ₀ k z) →
      sumFn μ₀ z = P μ₀ * (ep μ₀ * ∑' k : ℕ, raw_p μ₀ k z - em μ₀ * ∑' k : ℕ, raw_m μ₀ k z) := by
    intro μ₀ z hz hsp hsm
    have hz0 : z ≠ 0 := (Complex.mem_openSector_iff.mp hz).1
    have hpow_ne : z ^ ((1 - 2 * μ₀ : ℝ) : ℂ) ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero hz0]; exact Complex.exp_ne_zero _
    let tp : ℕ → ℂ := fun k ↦ besselKSlit (1 / 2 - μ₀) (cp k * z) /
      (cp k * z) ^ ((1 / 2 - μ₀ : ℝ) : ℂ)
    let tm : ℕ → ℂ := fun k ↦ besselKSlit (1 / 2 - μ₀) (cm k * z) /
      (cm k * z) ^ ((1 / 2 - μ₀ : ℝ) : ℂ)
    have hstp : Summable tp := by
      refine (hsp.mul_left (z ^ ((1 - 2 * μ₀ : ℝ) : ℂ))⁻¹).congr fun k ↦ ?_
      dsimp only [raw_p, tp]
      rw [← mul_assoc, inv_mul_cancel₀ hpow_ne, one_mul]
    have hstm : Summable tm := by
      refine (hsm.mul_left (z ^ ((1 - 2 * μ₀ : ℝ) : ℂ))⁻¹).congr fun k ↦ ?_
      dsimp only [raw_m, tm]
      rw [← mul_assoc, inv_mul_cancel₀ hpow_ne, one_mul]
    have htsum_sub : ∑' k : ℕ, (ep μ₀ * tp k - em μ₀ * tm k) =
        ep μ₀ * ∑' k : ℕ, tp k - em μ₀ * ∑' k : ℕ, tm k := by
      rw [(hstp.mul_left _).tsum_sub (hstm.mul_left _), tsum_mul_left, tsum_mul_left]
    have hcongr_p : ∀ k : ℕ, cp k * z =
        ((2 * k + d : ℕ) : ℂ) * (Real.pi : ℂ) * z + Complex.I * (lam : ℂ) * z := fun k ↦ by
      dsimp [cp]; push_cast; ring
    have hcongr_m : ∀ k : ℕ, cm k * z =
        ((2 * k + d : ℕ) : ℂ) * (Real.pi : ℂ) * z - Complex.I * (lam : ℂ) * z := fun k ↦ by
      dsimp [cm]; push_cast; ring
    have htsum_raw_p : ∑' k : ℕ, raw_p μ₀ k z = z ^ ((1 - 2 * μ₀ : ℝ) : ℂ) * ∑' k : ℕ, tp k := by
      rw [← tsum_mul_left]
    have htsum_raw_m : ∑' k : ℕ, raw_m μ₀ k z = z ^ ((1 - 2 * μ₀ : ℝ) : ℂ) * ∑' k : ℕ, tm k := by
      rw [← tsum_mul_left]
    dsimp only [sumFn]
    have hinner : ∑' k : ℕ,
        (Complex.I * Complex.exp (-Complex.I * (Real.pi : ℂ) * (μ₀ : ℂ)) *
          (besselKSlit (1 / 2 - μ₀)
              (((2 * k + d : ℕ) : ℂ) * (Real.pi : ℂ) * z + Complex.I * (lam : ℂ) * z) /
            (((2 * k + d : ℕ) : ℂ) * (Real.pi : ℂ) * z + Complex.I * (lam : ℂ) * z) ^
              ((1 / 2 - μ₀ : ℝ) : ℂ)) -
        Complex.I * Complex.exp (Complex.I * (Real.pi : ℂ) * (μ₀ : ℂ)) *
          (besselKSlit (1 / 2 - μ₀)
              (((2 * k + d : ℕ) : ℂ) * (Real.pi : ℂ) * z - Complex.I * (lam : ℂ) * z) /
            (((2 * k + d : ℕ) : ℂ) * (Real.pi : ℂ) * z - Complex.I * (lam : ℂ) * z) ^
              ((1 / 2 - μ₀ : ℝ) : ℂ))) =
        ep μ₀ * ∑' k : ℕ, tp k - em μ₀ * ∑' k : ℕ, tm k := by
      rw [← htsum_sub]
      refine tsum_congr fun k ↦ ?_
      dsimp only [ep, em, tp, tm]
      rw [hcongr_p k, hcongr_m k]
    rw [hinner, htsum_raw_p, htsum_raw_m]
    dsimp [P]; ring
  have hev : sumFn μ =ᶠ[𝓝 a] fun z : ℂ ↦
      P μ * (ep μ * ∑' k : ℕ, raw_p μ k z - em μ * ∑' k : ℕ, raw_m μ k z) := by
    filter_upwards [(Complex.isOpen_openSector (Real.pi / 2)).mem_nhds ha] with z hz
    exact hsum_eq μ z hz (h_p z hz).1 (h_m z hz).1
  have hd_sum := (((((h_p a ha).2.2.const_mul (ep μ)).sub
    ((h_m a ha).2.2.const_mul (em μ))).const_mul (P μ))).congr_of_eventuallyEq hev
  rw [hd_sum.deriv, hsum_eq (μ + 1) a ha (h_p a ha).2.1 (h_m a ha).2.1]
  have hG : (Real.Gamma (1 - μ) : ℂ) = -(μ : ℂ) * (Real.Gamma (1 - (μ + 1)) : ℂ) := by
    have hgr := Real.Gamma_add_one (neg_ne_zero.mpr hμ)
    rw [show -μ + 1 = 1 - μ by ring, show -μ = 1 - (μ + 1) by ring] at hgr
    have hc := congrArg Complex.ofReal hgr
    push_cast at hc
    rw [hc]; ring
  have h2pow : (2 : ℂ) ^ ((μ + 1 - 1 / 2 : ℝ) : ℂ) =
      2 * (2 : ℂ) ^ ((μ - 1 / 2 : ℝ) : ℂ) := by
    rw [show ((μ + 1 - 1 / 2 : ℝ) : ℂ) = 1 + ((μ - 1 / 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.cpow_add _ _ two_ne_zero, Complex.cpow_one]
  have hP_rel : P (μ + 1) = -(1 / (2 * (μ : ℂ))) * P μ := by
    dsimp [P]
    rw [hG, h2pow]
    have hsqrt_ne : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have h2_ne : (2 : ℂ) ^ ((μ - 1 / 2 : ℝ) : ℂ) ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero two_ne_zero]; exact Complex.exp_ne_zero _
    field_simp [hμ0, hsqrt_ne, h2_ne]
  have hep : ep (μ + 1) = -ep μ := by
    dsimp [ep]
    rw [show -Complex.I * (Real.pi : ℂ) * ((μ + 1 : ℝ) : ℂ) =
        (-Complex.I * (Real.pi : ℂ) * (μ : ℂ)) + (-(Real.pi : ℂ) * Complex.I) by
      push_cast; ring]
    have hexp_neg_pi : Complex.exp (-(Real.pi : ℂ) * Complex.I) = -1 := by
      rw [neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
    rw [Complex.exp_add, hexp_neg_pi]; ring
  have hem : em (μ + 1) = -em μ := by
    dsimp [em]
    rw [show Complex.I * (Real.pi : ℂ) * ((μ + 1 : ℝ) : ℂ) =
        (Complex.I * (Real.pi : ℂ) * (μ : ℂ)) + ((Real.pi : ℂ) * Complex.I) by
      push_cast; ring]
    rw [Complex.exp_add, Complex.exp_pi_mul_I]; ring
  rw [hP_rel, hep, hem]
  set Sp : ℂ := ∑' k : ℕ, raw_p (μ + 1) k a
  set Sm : ℂ := ∑' k : ℕ, raw_m (μ + 1) k a
  set Pμ : ℂ := P μ
  set epμ : ℂ := ep μ
  set emμ : ℂ := em μ
  field_simp [ha0, hμ0]

/-- Parameter-shift differentiation recurrence for the holomorphic two-branch Bessel sum
`besselSumMinusHol`:
$-(2\mu a)^{-1} \frac{\partial}{\partial a} T_{\mu,\mathrm{hol}}(a; \lambda)
= T_{\mu + 1, \mathrm{hol}}(a; \lambda)$ for all $\mu \ne 0$, $\lambda \in \mathbb{R}$, and
$a \in \Sigma_{\pi / 2}$. -/
theorem besselSumMinusHol_add_one_eq_neg_deriv {μ : ℝ} (hμ : μ ≠ 0) {a : ℂ}
    (ha : a ∈ Complex.openSector (Real.pi / 2)) (lam : ℝ) :
    besselSumMinusHol (μ + 1) a lam =
      -(1 / (2 * (μ : ℂ) * a)) * deriv (fun z : ℂ ↦ besselSumMinusHol μ z lam) a := by
  simpa only [besselSumMinusHol_def, besselSumMinusHolTerm_def, besselArgMinusPlus_def,
    besselArgMinusMinus_def] using
    besselSumHol_add_one_eq_neg_deriv_aux hμ 1 le_rfl (by omega) ha

/-- Parameter-shift differentiation recurrence for the holomorphic two-branch Bessel sum
`besselSumPlusHol`:
$-(2\mu a)^{-1} \frac{\partial}{\partial a} \hat{T}_{\mu,\mathrm{hol}}(a; \lambda)
= \hat{T}_{\mu + 1, \mathrm{hol}}(a; \lambda)$ for all $\mu \ne 0$, $\lambda \in \mathbb{R}$,
and $a \in \Sigma_{\pi / 2}$. -/
theorem besselSumPlusHol_add_one_eq_neg_deriv {μ : ℝ} (hμ : μ ≠ 0) {a : ℂ}
    (ha : a ∈ Complex.openSector (Real.pi / 2)) (lam : ℝ) :
    besselSumPlusHol (μ + 1) a lam =
      -(1 / (2 * (μ : ℂ) * a)) * deriv (fun z : ℂ ↦ besselSumPlusHol μ z lam) a := by
  simpa only [besselSumPlusHol_def, besselSumPlusHolTerm_def, besselArgPlusPlus_def,
    besselArgPlusMinus_def] using
    besselSumHol_add_one_eq_neg_deriv_aux hμ 2 (by omega) le_rfl ha

/-- Parameter-shift differentiation recurrence for the $n = 0$ residue contribution:
$-(2\mu a)^{-1} \frac{\partial}{\partial a}\bigl(\frac{1}{2 a^{2\mu}}\bigr)
= \frac{1}{2 a^{2(\mu + 1)}}$ for all $\mu \ne 0$ and $a \in \Sigma_{\pi / 2}$. -/
theorem half_div_cpow_add_one_eq_neg_deriv {μ : ℝ} (hμ : μ ≠ 0) {a : ℂ}
    (ha : a ∈ Complex.openSector (Real.pi / 2)) :
    1 / (2 * a ^ ((2 * (μ + 1) : ℝ) : ℂ)) =
      -(1 / (2 * (μ : ℂ) * a)) * deriv (fun z : ℂ ↦ 1 / (2 * z ^ ((2 * μ : ℝ) : ℂ))) a := by
  have ha0 : a ≠ 0 := (Complex.mem_openSector_iff.mp ha).1
  have hμ0 : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ
  have ha_sp : a ∈ Complex.slitPlane :=
    Complex.openSector_subset_slitPlane (by linarith [Real.pi_pos]) ha
  have hd : HasDerivAt (fun z : ℂ ↦ (1 / 2 : ℂ) * z ^ (-(2 * μ : ℝ) : ℂ))
      ((1 / 2 : ℂ) * (((-(2 * μ : ℝ) : ℂ) * a ^ ((-(2 * μ : ℝ) : ℂ) - 1)) * 1)) a :=
    ((hasDerivAt_id a).cpow_const (c := (-(2 * μ : ℝ) : ℂ)) ha_sp).const_mul (1 / 2 : ℂ)
  have hcongr : (fun z : ℂ ↦ (1 / 2 : ℂ) * z ^ (-(2 * μ : ℝ) : ℂ)) =
      fun z : ℂ ↦ 1 / (2 * z ^ ((2 * μ : ℝ) : ℂ)) := by
    ext z
    rw [Complex.cpow_neg, one_div, one_div, mul_inv]
  rw [hcongr] at hd
  rw [hd.deriv]
  have hpow : a ^ ((-(2 * μ : ℝ) : ℂ) - 1) = a * (a ^ ((2 * (μ + 1) : ℝ) : ℂ))⁻¹ := by
    nth_rw 2 [← Complex.cpow_one a]
    rw [← Complex.cpow_neg, ← Complex.cpow_add _ _ ha0]
    congr 1; push_cast; ring
  rw [hpow]
  have hpow_ne : a ^ ((2 * (μ + 1) : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero ha0]; exact Complex.exp_ne_zero _
  push_cast
  field_simp [ha0, hμ0, hpow_ne]

private lemma norm_inv_sq_add_sq_cpow_le_rec {w : ℂ} (hw : 0 < w.re) (μ : ℝ) (t : ℝ) :
    ‖(((t : ℂ) ^ 2 + w ^ 2) ^ (μ : ℂ))⁻¹‖ ≤
      max ((w.re * ‖w‖) ^ (-μ)) ((t ^ 2 + ‖w‖ ^ 2) ^ (-μ)) := by
  have hwn : 0 < ‖w‖ := norm_pos_iff.mpr fun h0 ↦ by simp [h0] at hw
  have hlow : 0 < w.re * ‖w‖ := mul_pos hw hwn
  have hne : (t : ℂ) ^ 2 + w ^ 2 ≠ 0 :=
    Complex.slitPlane_ne_zero (norm_sq_add_sq_mem_slitPlane hw t)
  have hnorm_pos : 0 < ‖(t : ℂ) ^ 2 + w ^ 2‖ := norm_pos_iff.mpr hne
  have hcpow : ‖(((t : ℂ) ^ 2 + w ^ 2) ^ (μ : ℂ))⁻¹‖ = ‖(t : ℂ) ^ 2 + w ^ 2‖ ^ (-μ) := by
    rw [norm_inv, Complex.norm_cpow_real, Real.rpow_neg hnorm_pos.le]
  rw [hcpow]
  rcases le_or_gt 0 μ with hμ | hμ
  · refine (Real.rpow_le_rpow_of_nonpos hlow (re_mul_norm_le_norm_sq_add_sq w t)
      (by linarith)).trans (le_max_left _ _)
  · have hupp : ‖(t : ℂ) ^ 2 + w ^ 2‖ ≤ t ^ 2 + ‖w‖ ^ 2 :=
      (norm_add_le _ _).trans (by simp [norm_pow, Complex.norm_real, sq_abs])
    exact (Real.rpow_le_rpow hnorm_pos.le hupp (by linarith)).trans (le_max_right _ _)

/-- Parameter-shift differentiation recurrence for the Laplace–Mathieu integral:
$-(2\mu a)^{-1} \frac{\partial}{\partial a} J_\mu(a; \lambda) = J_{\mu + 1}(a; \lambda)$
for all $\mu \ne 0$, $\lambda > 0$, and $a \in \Sigma_{\pi / 2}$. -/
theorem laplaceMathieuIntegral_add_one_eq_neg_deriv {μ : ℝ} (hμ : μ ≠ 0) {lam : ℝ}
    (hlam : 0 < lam) {a : ℂ} (ha : a ∈ Complex.openSector (Real.pi / 2)) :
    laplaceMathieuIntegral (μ + 1) a lam =
      -(1 / (2 * (μ : ℂ) * a)) * deriv (fun z : ℂ ↦ laplaceMathieuIntegral μ z lam) a := by
  have ha0 : a ≠ 0 := (Complex.mem_openSector_iff.mp ha).1
  have hμ0 : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ
  have ha_re : 0 < a.re := Complex.mem_openSector_pi_div_two_iff.mp ha
  let r : ℝ := a.re / 2
  have hr_def : r = a.re / 2 := rfl
  have hr : 0 < r := half_pos ha_re
  let R : ℝ := ‖a‖ + r
  have hR : 0 < R := by positivity
  let s : Set ℂ := Metric.ball a r
  have hs_sub : ∀ w ∈ s, r ≤ w.re ∧ ‖w‖ ≤ R := fun w hw ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have hre_diff : a.re - w.re ≤ ‖w - a‖ := by
      rw [norm_sub_rev, ← Complex.sub_re]
      exact (abs_le.mp (Complex.abs_re_le_norm (a - w))).2
    have hnorm : ‖w‖ ≤ ‖a‖ + r := by
      calc ‖w‖ = ‖(w - a) + a‖ := by ring_nf
        _ ≤ ‖w - a‖ + ‖a‖ := norm_add_le _ _
        _ ≤ ‖a‖ + r := by linarith
    exact ⟨by linarith [hr_def], hnorm⟩
  let M : ℕ := ⌈max 0 (-μ)⌉₊
  have hM : max 0 (-μ) ≤ (M : ℝ) := Nat.le_ceil _
  let C₀ : ℝ := max ((r * r) ^ (-μ)) (max 1 (R ^ 2) ^ (-μ))
  let C : ℝ := 2 * |μ| * R / (r * r) * C₀
  let bound : ℝ → ℝ := fun t ↦ C * (Real.exp (-lam * t) * (t ^ 2 + 1) ^ M)
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ))) (s := s)
    (F := fun w t ↦ Complex.exp (-(lam : ℂ) * (t : ℂ)) / ((t : ℂ) ^ 2 + w ^ 2) ^ (μ : ℂ))
    (F' := fun w t ↦
      -2 * (μ : ℂ) * w * Complex.exp (-(lam : ℂ) * (t : ℂ)) /
        ((t : ℂ) ^ 2 + w ^ 2) ^ ((μ + 1 : ℝ) : ℂ))
    (bound := bound)
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
    (by
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)] with w hw
      have hw0 : 0 < w.re := hr.trans_le (hs_sub w hw).1
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      refine (by fun_prop : Continuous fun t : ℝ ↦
          Complex.exp (-(lam : ℂ) * (t : ℂ))).continuousOn.div ?_ fun t _ ↦ ?_
      · intro t _
        exact (((by fun_prop : Continuous fun x : ℝ ↦ (x : ℂ) ^ 2 + w ^ 2).continuousAt).cpow
          continuousAt_const (Complex.mem_slitPlane_iff.mp
            (norm_sq_add_sq_mem_slitPlane hw0 t))).continuousWithinAt
      · have hne := Complex.slitPlane_ne_zero (norm_sq_add_sq_mem_slitPlane hw0 t)
        rw [Complex.cpow_def_of_ne_zero hne]; exact Complex.exp_ne_zero _)
    (integrableOn_laplaceMathieuIntegral μ hlam ha)
    (by
      have hF'_int := (integrableOn_laplaceMathieuIntegral (μ + 1) hlam ha).const_mul
        (-2 * (μ : ℂ) * a)
      exact (hF'_int.congr (Eventually.of_forall fun t ↦ by
        dsimp; rw [Complex.ofReal_add, Complex.ofReal_one]; ring)).1)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _ w hw
      obtain ⟨hw_re, hw_norm⟩ := hs_sub w hw
      have hw0 : 0 < w.re := hr.trans_le hw_re
      have hne : (t : ℂ) ^ 2 + w ^ 2 ≠ 0 :=
        Complex.slitPlane_ne_zero (norm_sq_add_sq_mem_slitPlane hw0 t)
      have hlow : r * r ≤ ‖(t : ℂ) ^ 2 + w ^ 2‖ := by
        have hrn : r ≤ ‖w‖ := hw_re.trans (Complex.re_le_norm w)
        calc r * r ≤ w.re * ‖w‖ := mul_le_mul hw_re hrn hr.le (hr.le.trans hw_re)
          _ ≤ ‖(t : ℂ) ^ 2 + w ^ 2‖ := re_mul_norm_le_norm_sq_add_sq w t
      have hcpow_split : ((t : ℂ) ^ 2 + w ^ 2) ^ ((μ + 1 : ℝ) : ℂ) =
          ((t : ℂ) ^ 2 + w ^ 2) ^ (μ : ℂ) * ((t : ℂ) ^ 2 + w ^ 2) := by
        rw [Complex.ofReal_add, Complex.ofReal_one, Complex.cpow_add _ _ hne, Complex.cpow_one]
      have hrew : -2 * (μ : ℂ) * w * Complex.exp (-(lam : ℂ) * (t : ℂ)) /
            (((t : ℂ) ^ 2 + w ^ 2) ^ (μ : ℂ) * ((t : ℂ) ^ 2 + w ^ 2)) =
          (-2 * (μ : ℂ) * w / ((t : ℂ) ^ 2 + w ^ 2)) *
            (Complex.exp (-(lam : ℂ) * (t : ℂ)) * (((t : ℂ) ^ 2 + w ^ 2) ^ (μ : ℂ))⁻¹) := by
        have hpow_ne : ((t : ℂ) ^ 2 + w ^ 2) ^ (μ : ℂ) ≠ 0 := by
          rw [Complex.cpow_def_of_ne_zero hne]; exact Complex.exp_ne_zero _
        field_simp [hne, hpow_ne]
      rw [hcpow_split, hrew,
        norm_mul, norm_div, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_eq_abs, norm_mul, Complex.norm_exp,
        show (-(lam : ℂ) * (t : ℂ)).re = -lam * t by simp]
      have hpref : 2 * |μ| * ‖w‖ / ‖(t : ℂ) ^ 2 + w ^ 2‖ ≤ 2 * |μ| * R / (r * r) :=
        div_le_div₀ (by positivity) (by gcongr) (by positivity) hlow
      have hinv_le : ‖(((t : ℂ) ^ 2 + w ^ 2) ^ (μ : ℂ))⁻¹‖ ≤ C₀ * (t ^ 2 + 1) ^ M := by
        have hbd := norm_inv_sq_add_sq_cpow_le_rec hw0 μ t
        have h1 : (w.re * ‖w‖) ^ (-μ) ≤ C₀ * (t ^ 2 + 1) ^ M := by
          have h1M : 1 ≤ (t ^ 2 + 1) ^ M := one_le_pow₀ (by linarith [sq_nonneg t])
          rcases le_or_gt 0 μ with hμ' | hμ'
          · have hle : (w.re * ‖w‖) ^ (-μ) ≤ (r * r) ^ (-μ) :=
              Real.rpow_le_rpow_of_nonpos (by positivity)
                (mul_le_mul hw_re (hw_re.trans (Complex.re_le_norm w)) hr.le
                  (hr.le.trans hw_re)) (by linarith)
            exact hle.trans ((le_max_left _ _).trans (le_mul_of_one_le_right (by positivity) h1M))
          · have hle : (w.re * ‖w‖) ^ (-μ) ≤ (R * R) ^ (-μ) :=
              Real.rpow_le_rpow (by positivity)
                (mul_le_mul ((Complex.abs_re_le_norm w).trans hw_norm |>.trans' (le_abs_self _))
                  hw_norm (norm_nonneg w) hR.le) (by linarith)
            have hR1 : (R * R) ^ (-μ) ≤ max 1 (R ^ 2) ^ (-μ) := by
              rw [← sq]
              exact Real.rpow_le_rpow (sq_nonneg R) (le_max_right 1 (R ^ 2)) (by linarith)
            exact (hle.trans hR1).trans
              ((le_max_right _ _).trans (le_mul_of_one_le_right (by positivity) h1M))
        have h2 : (t ^ 2 + ‖w‖ ^ 2) ^ (-μ) ≤ C₀ * (t ^ 2 + 1) ^ M := by
          rcases le_or_gt 0 μ with hμ' | hμ'
          · have hle : (t ^ 2 + ‖w‖ ^ 2) ^ (-μ) ≤ (r * r) ^ (-μ) :=
              Real.rpow_le_rpow_of_nonpos (by positivity)
                (by nlinarith [sq_nonneg t, hw_re.trans (Complex.re_le_norm w)]) (by linarith)
            have h1M : 1 ≤ (t ^ 2 + 1) ^ M := one_le_pow₀ (by linarith [sq_nonneg t])
            exact hle.trans ((le_max_left _ _).trans (le_mul_of_one_le_right (by positivity) h1M))
          · have hbase : t ^ 2 + ‖w‖ ^ 2 ≤ max 1 (R ^ 2) * (t ^ 2 + 1) := by
              have h1m : 1 ≤ max 1 (R ^ 2) := le_max_left _ _
              have hRm : ‖w‖ ^ 2 ≤ max 1 (R ^ 2) :=
                (pow_le_pow_left₀ (norm_nonneg w) hw_norm 2).trans (le_max_right _ _)
              nlinarith [sq_nonneg t]
            have hr1 : (t ^ 2 + ‖w‖ ^ 2) ^ (-μ) ≤ max 1 (R ^ 2) ^ (-μ) * (t ^ 2 + 1) ^ (-μ) := by
              rw [← Real.mul_rpow (by positivity) (by positivity)]
              exact Real.rpow_le_rpow (by positivity) hbase (by linarith)
            have hr2 : (t ^ 2 + 1) ^ (-μ) ≤ (t ^ 2 + 1) ^ M := by
              rw [← Real.rpow_natCast (t ^ 2 + 1) M]
              exact Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg t])
                (hM.trans' (le_max_right 0 _))
            exact hr1.trans (mul_le_mul (le_max_right _ _) hr2 (by positivity) (by positivity))
        exact hbd.trans (max_le h1 h2)
      dsimp only [bound, C]
      calc 2 * |μ| * ‖w‖ / ‖(t : ℂ) ^ 2 + w ^ 2‖ *
            (Real.exp (-lam * t) * ‖(((t : ℂ) ^ 2 + w ^ 2) ^ (μ : ℂ))⁻¹‖)
          ≤ (2 * |μ| * R / (r * r)) * (Real.exp (-lam * t) * (C₀ * (t ^ 2 + 1) ^ M)) :=
            mul_le_mul hpref (mul_le_mul_of_nonneg_left hinv_le (Real.exp_pos _).le)
              (by positivity) (by positivity)
        _ = 2 * |μ| * R / (r * r) * C₀ * (Real.exp (-lam * t) * (t ^ 2 + 1) ^ M) := by ring)
    ((integrableOn_exp_neg_mul_one_add_sq_pow hlam M).const_mul C)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _ w hw
      have hw0 : 0 < w.re := hr.trans_le (hs_sub w hw).1
      have hsp := norm_sq_add_sq_mem_slitPlane hw0 t
      have hd_base : HasDerivAt (fun z : ℂ ↦ (t : ℂ) ^ 2 + z ^ 2) (2 * w) w :=
        ((hasDerivAt_pow 2 w).const_add _).congr_deriv (by ring)
      have hd_cpow : HasDerivAt (fun z : ℂ ↦ ((t : ℂ) ^ 2 + z ^ 2) ^ (-(μ : ℂ)))
          ((-(μ : ℂ)) * ((t : ℂ) ^ 2 + w ^ 2) ^ (-(μ : ℂ) - 1) * (2 * w)) w := by
        have hc := ((hasDerivAt_id ((t : ℂ) ^ 2 + w ^ 2)).cpow_const (c := -(μ : ℂ)) hsp).comp w
          hd_base
        exact hc.congr_deriv (by rw [id_eq]; ring)
      have hfun : (fun z : ℂ ↦ Complex.exp (-(lam : ℂ) * (t : ℂ)) /
            ((t : ℂ) ^ 2 + z ^ 2) ^ (μ : ℂ)) =
          fun z ↦ Complex.exp (-(lam : ℂ) * (t : ℂ)) * ((t : ℂ) ^ 2 + z ^ 2) ^ (-(μ : ℂ)) := by
        ext z; rw [div_eq_mul_inv, Complex.cpow_neg]
      rw [hfun]
      refine (hd_cpow.const_mul _).congr_deriv ?_
      have heq : (-(μ : ℂ) - 1) = -((μ + 1 : ℝ) : ℂ) := by push_cast; ring
      rw [heq, Complex.cpow_neg, ← div_eq_mul_inv]; ring)).2
  have hfun_eq : (fun z : ℂ ↦ laplaceMathieuIntegral μ z lam) =
      fun z : ℂ ↦ ∫ t in Ioi (0 : ℝ),
        Complex.exp (-(lam : ℂ) * (t : ℂ)) / ((t : ℂ) ^ 2 + z ^ 2) ^ (μ : ℂ) :=
    funext fun z ↦ laplaceMathieuIntegral_def μ z lam
  have hd' : HasDerivAt (fun z : ℂ ↦ laplaceMathieuIntegral μ z lam)
      ((-2 * (μ : ℂ) * a) * laplaceMathieuIntegral (μ + 1) a lam) a := by
    rw [hfun_eq]
    refine hd.congr_deriv ?_
    have hmul : (fun t : ℝ ↦ -2 * (μ : ℂ) * a * Complex.exp (-(lam : ℂ) * (t : ℂ)) /
          ((t : ℂ) ^ 2 + a ^ 2) ^ ((μ + 1 : ℝ) : ℂ)) =
        fun t : ℝ ↦ (-2 * (μ : ℂ) * a) * (Complex.exp (-(lam : ℂ) * (t : ℂ)) /
          ((t : ℂ) ^ 2 + a ^ 2) ^ ((μ + 1 : ℝ) : ℂ)) := by
      ext t; ring
    rw [hmul, integral_const_mul, ← laplaceMathieuIntegral_def]
  rw [hd'.deriv]
  field_simp [ha0, hμ0]

end Papers.arxiv_2111_09623

end
