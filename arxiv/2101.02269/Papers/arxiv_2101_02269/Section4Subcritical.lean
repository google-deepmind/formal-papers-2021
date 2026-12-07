module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uyen Le, Dmitry E. Pelinovsky, "Green's
   function for the fractional KdV equation on the periodic domain via Mittag-Leffler's
   function", arXiv:2101.02269 (v2), https://arxiv.org/abs/2101.02269, DOI:
   https://doi.org/10.1515/fca-2021-0063. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_02269.AppendixA
public import Papers.arxiv_2101_02269.IntegralRep

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Section 4 (Part I) & Section 5: $G_{\mathbb{T}}(\pi)$, Subcritical $G_{\mathbb{T}}'$, Blowup

Formalizes the analytic integral representations and subcritical monotonicity theorems of Section 4
(`GreenFunction.tex` L462–553) and the exact boundary-value formulas of Section 5
(`GreenFunction.tex` Eqs. 5.1–5.2, L627–639) under standard Lean axioms:

- **Equations (4.3) and (5.2) (`greenPeriodic_pi_eq_mittagLefflerOne_integral`)**:
  $$G_{\mathbb{T}}(c, \alpha, \pi)
    = \frac{1}{\pi c} \int_0^\infty \frac{\mathrm{e}^t}{(1 + \mathrm{e}^t)^2}\,
      E_\alpha(-c t^\alpha)\,\mathrm{d}t$$
  for all $c > 0, \alpha \in (0, 2]$ and for all $\alpha > 2, c \in (0, c_\alpha)$, together with
  the alternating Fourier series Eq. (5.1) (`greenPeriodic_pi_eq_alternating_series` for
  $\alpha > 1$).
- **Proposition 4.1 (`prop_4_1`, `\label{prop-3}`, Eq. 4.1 `\label{G-pi}`)**:
  for every $c > 0$ and $\alpha \in (0, 2)$,
  $$G_{\mathbb{T}}(c, \alpha, \pi)
    = \frac{\sin(\alpha\pi / 2)}{\pi c^{1 - 1/\alpha}} \int_0^\infty
      \frac{s^\alpha \mathrm{csch}(\pi c^{1/\alpha} s)}{
        1 + 2 s^\alpha \cos(\alpha\pi / 2) + s^{2\alpha}}\,\mathrm{d}s > 0.$$
- **Remark 4.1 (`rem_4_1_positivity_via_pollard`, `GreenFunction.tex` L522–529)**: direct positivity
  of $G_{\mathbb{T}}(c, \alpha, \pi)$ for $\alpha \in (0, 1]$ from Eq. (4.3) and Pollard's
  positivity $E_\alpha(-c t^\alpha) > 0$, contrasted with sign change of $E_\alpha(-t^\alpha)$ for
  $\alpha > 1$ (witnessed at $\alpha = 2, t = \pi$).
- **Parametric derivative on $(0, 2\pi)$ (`hasDerivAt_greenPeriodic_Ioo`) and Proposition 4.2
  (`prop_4_2`, `\label{prop-4}`, `GreenFunction.tex` L536–552)**:
  for every $c > 0$ and $\alpha \in (0, 2]$, `greenPeriodic c α` is differentiable at every
  $x \in (0, 2\pi)$ with repaired integral derivative formula (correcting the extraneous
  $\frac{1}{c}$ in Eq. 4.7), and for $\alpha \in (0, 1]$ satisfies
  $G_{\mathbb{T}}'(c, \alpha, x) < 0$ for all $x \in (0, \pi)$ as well as
  $\lim_{x \to 0, x \neq 0} G_{\mathbb{T}}(c, \alpha, x) = +\infty$
  (`tendsto_greenPeriodic_nhdsWithin_zero_atTop`, `GreenFunction.tex` L467).
-/

public section

noncomputable section

namespace Papers.arxiv_2101_02269

open Filter MeasureTheory Set
open scoped BigOperators Real Topology

/-! ### Equations (4.3), (5.1), and (5.2): Exact Representations of $G_{\mathbb{T}}(\pi)$ -/

/-- **Equation (5.1) (`\label{G-1}`, `GreenFunction.tex` L629–631)**: for every $c > 0$ and
$\alpha > 1$, the alternating Fourier series for $G_{\mathbb{T}}(c, \alpha, \pi)$ converges
absolutely and satisfies
$$G_{\mathbb{T}}(c, \alpha, \pi)
  = \frac{1}{2\pi}\left(\frac{1}{c}
    + 2 \sum_{n=0}^{\infty} \frac{(-1)^{n+1}}{c + (n + 1)^\alpha}\right).$$ -/
theorem greenPeriodic_pi_eq_alternating_series {c α : ℝ} (hc : 0 < c) (hα : 1 < α) :
    Summable (fun n : ℕ ↦ (-1 : ℝ) ^ (n + 1) / (c + ((n + 1 : ℕ) : ℝ) ^ α)) ∧
    greenPeriodic c α Real.pi =
      (1 / (2 * Real.pi)) *
        (1 / c + 2 * ∑' n : ℕ, (-1 : ℝ) ^ (n + 1) / (c + ((n + 1 : ℕ) : ℝ) ^ α)) := by
  have hcos : ∀ n : ℕ, Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi) = (-1 : ℝ) ^ (n + 1) :=
    fun n ↦ Real.cos_nat_mul_pi (n + 1)
  have hsum : Summable (fun n : ℕ ↦ (-1 : ℝ) ^ (n + 1) / (c + ((n + 1 : ℕ) : ℝ) ^ α)) := by
    refine Summable.of_norm_bounded (summable_inv_add_rpow_succ hc hα) fun n ↦ ?_
    have hden : 0 < c + ((n + 1 : ℕ) : ℝ) ^ α := by positivity
    rw [Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos hden]
  refine ⟨hsum, ?_⟩
  rw [(hasSum_and_tendsto_greenPeriodic_of_one_lt hc hα Real.pi).2.2]
  congr 3
  exact tsum_congr fun n ↦ by rw [hcos n]

private lemma poissonCosKernel_pi {t : ℝ} (_ht : 0 < t) :
    poissonCosKernel Real.pi t = -(1 / (1 + Real.exp t)) := by
  rw [poissonCosKernel_def, Real.cos_pi,
    show Real.exp (2 * t) = Real.exp t ^ 2 by rw [mul_comm, Real.exp_mul, Real.rpow_two]]
  have h1 : 1 + Real.exp t ≠ 0 := by positivity
  have h2 : 1 - 2 * Real.exp t * (-1) + Real.exp t ^ 2 = (1 + Real.exp t) ^ 2 := by ring
  rw [h2]
  field_simp [h1]
  ring

private lemma sub_mittagLefflerOne_eq_integral {c α t : ℝ} (hα0 : 0 < α) (ht : 0 ≤ t) :
    1 - Real.mittagLefflerOne α (-c * t ^ α) =
      c * ∫ u in (0 : ℝ)..t, u ^ (α - 1) * Real.mittagLeffler α α (-c * u ^ α) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [Real.zero_rpow hα0.ne', Real.mittagLefflerOne_def, Real.mittagLeffler_zero]
  · let F : ℝ → ℝ := fun u ↦ Real.mittagLefflerOne α (-c * u ^ α)
    have hF_cont : ContinuousOn F (Set.Icc 0 t) := by
      refine (Real.contDiff_mittagLefflerOne hα0).continuous.comp_continuousOn ?_
      exact continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id
        fun u hu ↦ Or.inr hα0.le)
    have hF_deriv : ∀ u ∈ Set.Ioo 0 t,
        HasDerivAt F (-c * u ^ (α - 1) * Real.mittagLeffler α α (-c * u ^ α)) u :=
      fun u hu ↦ Real.hasDerivAt_mittagLefflerOne_mul_rpow hα0 (-c) hu.1
    have hint : IntervalIntegrable
        (fun u : ℝ ↦ -c * (u ^ (α - 1) * Real.mittagLeffler α α (-c * u ^ α))) volume 0 t := by
      have hcont_ml : Continuous fun v : ℝ ↦ |Real.mittagLeffler α α (-c * v)| :=
        continuous_abs.comp ((Real.contDiff_mittagLeffler hα0 α).continuous.comp
          (continuous_const.mul continuous_id))
      obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := t ^ α) |>.image hcont_ml).bddAbove
      set B := max 1 M
      have hrpow_ii : IntervalIntegrable (fun u : ℝ ↦ |c| * B * u ^ (α - 1)) volume 0 t :=
        (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < α - 1)).const_mul (|c| * B)
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht_pos.le] at hrpow_ii ⊢
      refine hrpow_ii.mono' ?_ ?_
      · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
        refine continuousOn_const.mul ((ContinuousOn.rpow_const continuousOn_id
          fun u (hu : u ∈ Set.Ioc 0 t) ↦ Or.inl hu.1.ne').mul ?_)
        exact (Real.contDiff_mittagLeffler hα0 α).continuous.comp_continuousOn
          (continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id
            fun u (hu : u ∈ Set.Ioc 0 t) ↦ Or.inl hu.1.ne'))
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
        have huα_mem : u ^ α ∈ Set.Icc 0 (t ^ α) :=
          ⟨(Real.rpow_pos_of_pos hu.1 α).le, Real.rpow_le_rpow hu.1.le hu.2 hα0.le⟩
        have hml_le : |Real.mittagLeffler α α (-c * u ^ α)| ≤ B :=
          (hM ⟨u ^ α, huα_mem, rfl⟩).trans (le_max_right _ _)
        rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_mul,
          abs_of_pos (Real.rpow_pos_of_pos hu.1 _)]
        calc |c| * (u ^ (α - 1) * |Real.mittagLeffler α α (-c * u ^ α)|)
            ≤ |c| * (u ^ (α - 1) * B) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hml_le (Real.rpow_pos_of_pos hu.1 _).le)
                (abs_nonneg c)
          _ = |c| * B * u ^ (α - 1) := by ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht_pos.le hF_cont
      hF_deriv (hint.congr fun u _ ↦ by ring)
    have hF0 : F 0 = 1 := by
      dsimp only [F]
      rw [Real.zero_rpow hα0.ne', mul_zero, Real.mittagLefflerOne_def, Real.mittagLeffler_zero,
        Real.Gamma_one, inv_one]
    have hpull : (∫ u in (0 : ℝ)..t,
        -c * u ^ (α - 1) * Real.mittagLeffler α α (-c * u ^ α)) =
        -c * ∫ u in (0 : ℝ)..t, u ^ (α - 1) * Real.mittagLeffler α α (-c * u ^ α) := by
      simp_rw [mul_assoc (-c)]
      exact intervalIntegral.integral_const_mul (-c) _
    rw [hpull, hF0] at hftc
    dsimp only [F] at hftc
    linarith

private lemma greenPeriodic_pi_ibp_core {c α σ₁ : ℝ} (hc : 0 < c) (hα0 : 0 < α)
    (hσ₁_pos : 0 < σ₁) (hσ₁_lt1 : σ₁ < 1)
    (hlap_σ₁ : IntegrableOn
      (fun t : ℝ ↦ Real.exp (-σ₁ * t) * (t ^ (α - 1) * Real.mittagLeffler α α (-c * t ^ α)))
      (Set.Ioi 0))
    (hprop_pi : IntegrableOn
        (fun t : ℝ ↦ poissonCosKernel Real.pi t *
          (t ^ (α - 1) * Real.mittagLeffler α α (-c * t ^ α))) (Set.Ioi 0) ∧
      greenPeriodic c α Real.pi =
        1 / (2 * Real.pi * c) +
          (1 / Real.pi) * ∫ t in Set.Ioi (0 : ℝ),
            poissonCosKernel Real.pi t * (t ^ (α - 1) * Real.mittagLeffler α α (-c * t ^ α))) :
    IntegrableOn
      (fun t : ℝ ↦ Real.exp t / (1 + Real.exp t) ^ 2 * Real.mittagLefflerOne α (-c * t ^ α))
      (Set.Ioi 0) ∧
    greenPeriodic c α Real.pi =
      (1 / (Real.pi * c)) *
        ∫ t in Set.Ioi (0 : ℝ),
          Real.exp t / (1 + Real.exp t) ^ 2 * Real.mittagLefflerOne α (-c * t ^ α) := by
  -- Exponential growth bound |E_α(-c t^α)| ≤ (1 + c M) e^{σ₁ t} for all t ≥ 0
  set M := ∫ u in Set.Ioi (0 : ℝ),
    ‖Real.exp (-σ₁ * u) * (u ^ (α - 1) * Real.mittagLeffler α α (-c * u ^ α))‖
  have hM_nn : 0 ≤ M := integral_nonneg fun _ ↦ norm_nonneg _
  set K := 1 + c * M
  have hK_pos : 0 < K := by positivity
  have hml_bound : ∀ t : ℝ, 0 ≤ t →
      |Real.mittagLefflerOne α (-c * t ^ α)| ≤ K * Real.exp (σ₁ * t) := by
    intro t ht
    have hftc := sub_mittagLefflerOne_eq_integral (c := c) hα0 ht
    have hsub_le : |1 - Real.mittagLefflerOne α (-c * t ^ α)| ≤ c * M * Real.exp (σ₁ * t) := by
      rw [hftc, intervalIntegral.integral_of_le ht, abs_mul, abs_of_pos hc]
      have hint_Ioc : IntegrableOn
          (fun u : ℝ ↦ u ^ (α - 1) * Real.mittagLeffler α α (-c * u ^ α)) (Set.Ioc 0 t) := by
        have h1 := (hlap_σ₁.mono_set
          (Set.Ioc_subset_Ioi_self : Set.Ioc 0 t ⊆ Set.Ioi 0)).integrable.norm.const_mul
          (Real.exp (σ₁ * t))
        refine h1.mono' ?_ ?_
        · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
          refine (ContinuousOn.rpow_const continuousOn_id
            fun u (hu : u ∈ Set.Ioc 0 t) ↦ Or.inl hu.1.ne').mul ?_
          exact (Real.contDiff_mittagLeffler hα0 α).continuous.comp_continuousOn
            (continuousOn_const.mul
              (ContinuousOn.rpow_const continuousOn_id
                fun u (hu : u ∈ Set.Ioc 0 t) ↦ Or.inl hu.1.ne'))
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
          simp only [Real.norm_eq_abs]
          rw [abs_mul (Real.exp (-σ₁ * u)), abs_of_pos (Real.exp_pos _)]
          have hexp_ge : 1 ≤ Real.exp (σ₁ * t) * Real.exp (-σ₁ * u) := by
            rw [← Real.exp_add, Real.one_le_exp_iff]
            nlinarith [hu.2, hσ₁_pos]
          calc |u ^ (α - 1) * Real.mittagLeffler α α (-c * u ^ α)|
              ≤ (Real.exp (σ₁ * t) * Real.exp (-σ₁ * u)) *
                  |u ^ (α - 1) * Real.mittagLeffler α α (-c * u ^ α)| :=
                le_mul_of_one_le_left (abs_nonneg _) hexp_ge
            _ = Real.exp (σ₁ * t) *
                  (Real.exp (-σ₁ * u) * |u ^ (α - 1) * Real.mittagLeffler α α (-c * u ^ α)|) := by
                ring
      have hint_le : |∫ u in Set.Ioc 0 t, u ^ (α - 1) * Real.mittagLeffler α α (-c * u ^ α)| ≤
          Real.exp (σ₁ * t) * M := by
        calc |∫ u in Set.Ioc 0 t, u ^ (α - 1) * Real.mittagLeffler α α (-c * u ^ α)|
            = ‖∫ u in Set.Ioc 0 t, u ^ (α - 1) * Real.mittagLeffler α α (-c * u ^ α)‖ :=
              (Real.norm_eq_abs _).symm
          _ ≤ ∫ u in Set.Ioc 0 t, ‖u ^ (α - 1) * Real.mittagLeffler α α (-c * u ^ α)‖ :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ u in Set.Ioc 0 t,
                Real.exp (σ₁ * t) *
                  ‖Real.exp (-σ₁ * u) * (u ^ (α - 1) * Real.mittagLeffler α α (-c * u ^ α))‖ := by
              refine setIntegral_mono_on hint_Ioc.norm
                ((hlap_σ₁.mono_set
                  (Set.Ioc_subset_Ioi_self : Set.Ioc 0 t ⊆ Set.Ioi 0)).norm.const_mul
                  (Real.exp (σ₁ * t)))
                measurableSet_Ioc fun u hu ↦ ?_
              simp only [Real.norm_eq_abs]
              rw [abs_mul (Real.exp (-σ₁ * u)), abs_of_pos (Real.exp_pos _)]
              have hexp_ge : 1 ≤ Real.exp (σ₁ * t) * Real.exp (-σ₁ * u) := by
                rw [← Real.exp_add, Real.one_le_exp_iff]; nlinarith [hu.2, hσ₁_pos]
              calc |u ^ (α - 1) * Real.mittagLeffler α α (-c * u ^ α)|
                  ≤ (Real.exp (σ₁ * t) * Real.exp (-σ₁ * u)) *
                      |u ^ (α - 1) * Real.mittagLeffler α α (-c * u ^ α)| :=
                    le_mul_of_one_le_left (abs_nonneg _) hexp_ge
                _ = Real.exp (σ₁ * t) * (Real.exp (-σ₁ * u) *
                      |u ^ (α - 1) * Real.mittagLeffler α α (-c * u ^ α)|) := by ring
          _ = Real.exp (σ₁ * t) * ∫ u in Set.Ioc 0 t,
                ‖Real.exp (-σ₁ * u) * (u ^ (α - 1) * Real.mittagLeffler α α (-c * u ^ α))‖ :=
              integral_const_mul _ _
          _ ≤ Real.exp (σ₁ * t) * M := by
              refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
              exact setIntegral_mono_set hlap_σ₁.norm
                (ae_of_all _ fun _ ↦ norm_nonneg _)
                (Eventually.of_forall Set.Ioc_subset_Ioi_self)
      nlinarith
    have h1_le_exp : (1 : ℝ) ≤ Real.exp (σ₁ * t) :=
      Real.one_le_exp (mul_nonneg hσ₁_pos.le ht)
    have htri : |Real.mittagLefflerOne α (-c * t ^ α)| ≤
        1 + |1 - Real.mittagLefflerOne α (-c * t ^ α)| := by
      have : Real.mittagLefflerOne α (-c * t ^ α) =
          1 - (1 - Real.mittagLefflerOne α (-c * t ^ α)) := by ring
      conv_lhs => rw [this]
      exact (abs_sub _ _).trans (by simp)
    dsimp only [K]
    nlinarith
  have hδ_neg : σ₁ - 1 < 0 := sub_neg.mpr hσ₁_lt1
  have hint_ml1 : IntegrableOn
      (fun t : ℝ ↦ Real.exp t / (1 + Real.exp t) ^ 2 * Real.mittagLefflerOne α (-c * t ^ α))
      (Set.Ioi 0) := by
    refine ((integrableOn_exp_mul_Ioi hδ_neg 0).const_mul K).mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      refine (ContinuousOn.div Real.continuous_exp.continuousOn (by fun_prop)
        fun t _ ↦ by positivity).mul ?_
      exact (Real.contDiff_mittagLefflerOne hα0).continuous.comp_continuousOn
        (continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id
          fun t ht ↦ Or.inl (mem_Ioi.mp ht).ne'))
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := mem_Ioi.mp ht
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (Real.exp_pos t),
        abs_of_pos (by positivity : 0 < (1 + Real.exp t) ^ 2)]
      have hden_ge : Real.exp t ^ 2 ≤ (1 + Real.exp t) ^ 2 := by nlinarith [Real.exp_pos t]
      have hker_le : Real.exp t / (1 + Real.exp t) ^ 2 ≤ Real.exp (-t) := by
        calc Real.exp t / (1 + Real.exp t) ^ 2
            ≤ Real.exp t / Real.exp t ^ 2 :=
              div_le_div_of_nonneg_left (Real.exp_pos t).le (by positivity) hden_ge
          _ = Real.exp (-t) := by rw [Real.exp_neg]; field_simp [(Real.exp_pos t).ne']
      calc Real.exp t / (1 + Real.exp t) ^ 2 * |Real.mittagLefflerOne α (-c * t ^ α)|
          ≤ Real.exp (-t) * (K * Real.exp (σ₁ * t)) :=
            mul_le_mul hker_le (hml_bound t ht0.le) (abs_nonneg _) (Real.exp_pos _).le
        _ = K * (Real.exp (-t) * Real.exp (σ₁ * t)) := by ring
        _ = K * Real.exp ((σ₁ - 1) * t) := by rw [← Real.exp_add]; congr 2; ring
  refine ⟨hint_ml1, ?_⟩
  -- Integration by parts on B(t) = E_α(-c t^α) / (1 + e^t)
  let B : ℝ → ℝ := fun t ↦ Real.mittagLefflerOne α (-c * t ^ α) / (1 + Real.exp t)
  have hB_cont : ContinuousWithinAt B (Set.Ici 0) 0 := by
    refine ContinuousOn.continuousWithinAt ?_ (Set.mem_Ici.mpr le_rfl)
    refine ContinuousOn.div ?_ (by fun_prop) (fun t _ ↦ by positivity)
    exact (Real.contDiff_mittagLefflerOne hα0).continuous.comp_continuousOn
      (continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr hα0.le))
  have hB_deriv : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivAt B
        (c * (poissonCosKernel Real.pi t * (t ^ (α - 1) * Real.mittagLeffler α α (-c * t ^ α))) -
          Real.exp t / (1 + Real.exp t) ^ 2 * Real.mittagLefflerOne α (-c * t ^ α)) t := by
    intro t ht
    have ht0 : 0 < t := mem_Ioi.mp ht
    have hden_ne : 1 + Real.exp t ≠ 0 := by positivity
    have hd_num := Real.hasDerivAt_mittagLefflerOne_mul_rpow hα0 (-c) ht0
    have hd_den : HasDerivAt (fun u : ℝ ↦ 1 + Real.exp u) (Real.exp t) t :=
      ((hasDerivAt_const t (1 : ℝ)).add (Real.hasDerivAt_exp t)).congr_deriv (zero_add _)
    refine (hd_num.div hd_den hden_ne).congr_deriv ?_
    rw [poissonCosKernel_pi ht0]
    field_simp [hden_ne]
  have hB_lim : Tendsto B atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun t : ℝ ↦ K * Real.exp ((σ₁ - 1) * t)) ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
      dsimp only [B]
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < 1 + Real.exp t)]
      calc |Real.mittagLefflerOne α (-c * t ^ α)| / (1 + Real.exp t)
          ≤ (K * Real.exp (σ₁ * t)) / Real.exp t :=
            div_le_div₀ (by positivity) (hml_bound t ht) (Real.exp_pos t) (by linarith)
        _ = K * (Real.exp (σ₁ * t) * Real.exp (-t)) := by
            rw [Real.exp_neg, div_eq_mul_inv, mul_assoc]
        _ = K * Real.exp ((σ₁ - 1) * t) := by rw [← Real.exp_add]; congr 2; ring
    · have h0 := (Real.tendsto_exp_atBot.comp
        (Filter.Tendsto.const_mul_atTop_of_neg hδ_neg Filter.tendsto_id)).const_mul K
      rw [mul_zero] at h0
      exact h0.congr fun _ ↦ rfl
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hB_cont hB_deriv
    ((hprop_pi.1.const_mul c).sub hint_ml1) hB_lim
  rw [integral_sub (hprop_pi.1.const_mul c) hint_ml1, integral_const_mul] at hftc
  have hB0 : B 0 = 1 / 2 := by
    dsimp only [B]
    rw [Real.zero_rpow hα0.ne', mul_zero, Real.mittagLefflerOne_def, Real.mittagLeffler_zero,
      Real.Gamma_one, inv_one, Real.exp_zero]
    norm_num
  rw [hB0, zero_sub] at hftc
  rw [hprop_pi.2]
  have hrel : ∫ t in Set.Ioi (0 : ℝ),
      poissonCosKernel Real.pi t * (t ^ (α - 1) * Real.mittagLeffler α α (-c * t ^ α)) =
      (-1 / 2 + ∫ t in Set.Ioi (0 : ℝ),
        Real.exp t / (1 + Real.exp t) ^ 2 * Real.mittagLefflerOne α (-c * t ^ α)) / c := by
    set I₁ := ∫ t in Set.Ioi (0 : ℝ),
      poissonCosKernel Real.pi t * (t ^ (α - 1) * Real.mittagLeffler α α (-c * t ^ α))
    set I₂ := ∫ t in Set.Ioi (0 : ℝ),
      Real.exp t / (1 + Real.exp t) ^ 2 * Real.mittagLefflerOne α (-c * t ^ α)
    field_simp [hc.ne']
    linarith
  rw [hrel]
  field_simp [Real.pi_ne_zero, hc.ne']
  ring

/-- **Equations (4.3) and (5.2) (`\label{G-pi2}`, `\label{G-2}`, `GreenFunction.tex` L496–498,
L635–638)**: the one-parameter Mittag-Leffler boundary integral representation
$$G_{\mathbb{T}}(c, \alpha, \pi)
  = \frac{1}{\pi c} \int_0^\infty \frac{\mathrm{e}^t}{(1 + \mathrm{e}^t)^2}\,
    E_\alpha(-c t^\alpha)\,\mathrm{d}t$$
holds with absolute integrability both for all $c > 0, \alpha \in (0, 2]$ and for all
$\alpha > 2, c \in (0, c_\alpha)$. -/
theorem greenPeriodic_pi_eq_mittagLefflerOne_integral :
    (∀ c > 0, ∀ α ∈ Set.Ioc (0 : ℝ) 2,
      IntegrableOn
        (fun t : ℝ ↦ Real.exp t / (1 + Real.exp t) ^ 2 * Real.mittagLefflerOne α (-c * t ^ α))
        (Set.Ioi 0) ∧
      greenPeriodic c α Real.pi =
        (1 / (Real.pi * c)) *
          ∫ t in Set.Ioi (0 : ℝ),
            Real.exp t / (1 + Real.exp t) ^ 2 * Real.mittagLefflerOne α (-c * t ^ α)) ∧
    (∀ α > 2, ∀ c ∈ Set.Ioo 0 (criticalSpeed α),
      IntegrableOn
        (fun t : ℝ ↦ Real.exp t / (1 + Real.exp t) ^ 2 * Real.mittagLefflerOne α (-c * t ^ α))
        (Set.Ioi 0) ∧
      greenPeriodic c α Real.pi =
        (1 / (Real.pi * c)) *
          ∫ t in Set.Ioi (0 : ℝ),
            Real.exp t / (1 + Real.exp t) ^ 2 * Real.mittagLefflerOne α (-c * t ^ α)) := by
  have hsin_pi_half : Real.sin (Real.pi / 2) ≠ 0 := by rw [Real.sin_pi_div_two]; norm_num
  refine ⟨fun c hc α ⟨hα0, hα2⟩ ↦ ?_, fun α hα2 c ⟨hc0, hc_lt⟩ ↦ ?_⟩
  · exact greenPeriodic_pi_ibp_core hc hα0 (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 : ℝ) / 2 < 1)
      (Real.integrableOn_exp_neg_mul_rpow_mul_mittagLeffler_self_of_le_two hα0 hα2 hc
        (by norm_num))
      ((prop_3_1_repaired hc hα0 hα2).1 Real.pi hsin_pi_half)
  · have hα0 : 0 < α := by linarith
    have hcos_pos : 0 < Real.cos (Real.pi / α) := by
      refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
      · linarith [div_pos Real.pi_pos hα0, Real.pi_pos]
      · rw [div_lt_div_iff₀ hα0 two_pos]; nlinarith [Real.pi_pos]
    have hσ_lt1 : c ^ (1 / α) * Real.cos (Real.pi / α) < 1 := by
      have h1 : c ^ (1 / α) < (criticalSpeed α) ^ (1 / α) :=
        Real.rpow_lt_rpow hc0.le hc_lt (one_div_pos.mpr hα0)
      have h2 : (criticalSpeed α) ^ (1 / α) = (Real.cos (Real.pi / α))⁻¹ := by
        rw [criticalSpeed_def, ← Real.rpow_mul hcos_pos.le,
          show -α * (1 / α) = -1 by field_simp [hα0.ne'], Real.rpow_neg_one]
      rw [h2] at h1
      calc c ^ (1 / α) * Real.cos (Real.pi / α)
          < (Real.cos (Real.pi / α))⁻¹ * Real.cos (Real.pi / α) :=
            mul_lt_mul_of_pos_right h1 hcos_pos
        _ = 1 := inv_mul_cancel₀ hcos_pos.ne'
    have hσ_pos : 0 < c ^ (1 / α) * Real.cos (Real.pi / α) :=
      mul_pos (Real.rpow_pos_of_pos hc0 _) hcos_pos
    set σ₁ := (c ^ (1 / α) * Real.cos (Real.pi / α) + 1) / 2 with hσ₁_def
    exact greenPeriodic_pi_ibp_core (σ₁ := σ₁) hc0 hα0 (by linarith [hσ₁_def])
      (by linarith [hσ₁_def])
      (Real.integrableOn_exp_neg_mul_rpow_mul_mittagLeffler_self_of_two_lt hα2 hc0
        (by linarith [hσ₁_def]))
      ((prop_3_2_repaired hα2).2 c ⟨hc0, hc_lt⟩ Real.pi)

/-- **Statement discrepancy (Eq. 4.2) disproof (`GreenFunction.tex` L492)**: the printed
prefactor $\frac{1}{\pi c}$ before the integral in Eq. (4.2) fails at $(c = 2, \alpha = 1)$,
where `poissonCosKernel Real.pi t = -(1 / (1 + Real.exp t))`. -/
theorem not_eq_4_2_as_printed :
    ¬ (∀ c > 0, ∀ α ∈ Set.Ioc (0 : ℝ) 2,
      greenPeriodic c α Real.pi =
        1 / (2 * Real.pi * c) -
          (1 / (Real.pi * c)) *
            ∫ t in Set.Ioi (0 : ℝ),
              (1 / (1 + Real.exp t)) * (t ^ (α - 1) * Real.mittagLeffler α α (-c * t ^ α))) := by
  intro hall
  have hprinted := hall 2 two_pos 1 ⟨zero_lt_one, one_le_two⟩
  have hsin_pi : Real.sin (Real.pi / 2) ≠ 0 := by rw [Real.sin_pi_div_two]; norm_num
  obtain ⟨hint, htrue⟩ := (prop_3_1_repaired (c := 2) (α := 1) two_pos zero_lt_one one_le_two).1
    Real.pi hsin_pi
  set I := ∫ t in Set.Ioi (0 : ℝ),
    (1 / (1 + Real.exp t)) * (t ^ ((1 : ℝ) - 1) * Real.mittagLeffler 1 1 (-2 * t ^ (1 : ℝ)))
  have hker_eq : (∫ t in Set.Ioi (0 : ℝ),
      poissonCosKernel Real.pi t *
        (t ^ ((1 : ℝ) - 1) * Real.mittagLeffler 1 1 (-2 * t ^ (1 : ℝ)))) = -I := by
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    rw [poissonCosKernel_pi (mem_Ioi.mp ht)]
    ring
  rw [hker_eq] at htrue
  have hI_zero : I = 0 := by
    have hdiff : (1 / Real.pi - 1 / (Real.pi * 2)) * I = 0 := by linarith [hprinted, htrue]
    have hcoef : 1 / Real.pi - 1 / (Real.pi * 2) ≠ 0 := by
      have : 1 / Real.pi - 1 / (Real.pi * 2) = 1 / (2 * Real.pi) := by
        field_simp [Real.pi_ne_zero]; ring
      rw [this]; positivity
    exact (mul_eq_zero.mp hdiff).resolve_left hcoef
  have hint_pos_fn : IntegrableOn
      (fun t : ℝ ↦ (1 / (1 + Real.exp t)) *
        (t ^ ((1 : ℝ) - 1) * Real.mittagLeffler 1 1 (-2 * t ^ (1 : ℝ))))
      (Set.Ioi 0) := by
    refine hint.neg.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
    simp only [Pi.neg_apply]
    rw [poissonCosKernel_pi (mem_Ioi.mp ht)]
    ring
  have hval : ∀ t : ℝ, 0 < t →
      (1 / (1 + Real.exp t)) * (t ^ ((1 : ℝ) - 1) * Real.mittagLeffler 1 1 (-2 * t ^ (1 : ℝ))) =
        Real.exp (-2 * t) / (1 + Real.exp t) := by
    intro t _
    rw [sub_self, Real.rpow_zero, Real.rpow_one, one_mul, ← Real.mittagLefflerOne_def,
      Real.mittagLefflerOne_one]
    ring
  have hpos_head : 0 < ∫ t in Set.Ioc (0 : ℝ) 1,
      (1 / (1 + Real.exp t)) *
        (t ^ ((1 : ℝ) - 1) * Real.mittagLeffler 1 1 (-2 * t ^ (1 : ℝ))) := by
    have hcongr : (∫ t in Set.Ioc (0 : ℝ) 1,
        (1 / (1 + Real.exp t)) *
          (t ^ ((1 : ℝ) - 1) * Real.mittagLeffler 1 1 (-2 * t ^ (1 : ℝ)))) =
        ∫ t in (0 : ℝ)..1, Real.exp (-2 * t) / (1 + Real.exp t) := by
      rw [intervalIntegral.integral_of_le zero_le_one]
      exact setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ hval t ht.1
    rw [hcongr]
    exact intervalIntegral.integral_pos zero_lt_one
      (Continuous.div (by fun_prop) (by fun_prop) fun _ ↦ by positivity).continuousOn
      (fun t _ ↦ by positivity) ⟨1 / 2, by norm_num, by positivity⟩
  have hle_I : (∫ t in Set.Ioc (0 : ℝ) 1,
      (1 / (1 + Real.exp t)) *
        (t ^ ((1 : ℝ) - 1) * Real.mittagLeffler 1 1 (-2 * t ^ (1 : ℝ)))) ≤ I :=
    setIntegral_mono_set hint_pos_fn
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          rw [hval t (mem_Ioi.mp ht)]; positivity)
      (Eventually.of_forall Set.Ioc_subset_Ioi_self)
  linarith

/-! ### Proposition 4.1 (`\label{prop-3}`) and Remark 4.1 -/

/-- **Proposition 4.1 (`\label{prop-3}`, Eq. 4.1 `\label{G-pi}`, `GreenFunction.tex` L479–487)**:
for every $c > 0$ and every $\alpha \in (0, 2)$,
$$G_{\mathbb{T}}(c, \alpha, \pi)
  = \frac{\sin(\alpha\pi / 2)}{\pi c^{1 - 1/\alpha}} \int_0^\infty
    \frac{s^\alpha \mathrm{csch}(\pi c^{1/\alpha} s)}{
      1 + 2 s^\alpha \cos(\alpha\pi / 2) + s^{2\alpha}}\,\mathrm{d}s,$$
the integrand is absolutely integrable on $(0, \infty)$, and $G_{\mathbb{T}}(c, \alpha, \pi) > 0$.
-/
theorem prop_4_1 {c α : ℝ} (hc : 0 < c) (hα0 : 0 < α) (hα2 : α < 2) :
    IntegrableOn
      (fun s : ℝ ↦
        s ^ α * Real.csch (Real.pi * c ^ (1 / α) * s) /
          (1 + 2 * s ^ α * Real.cos (α * Real.pi / 2) + s ^ (2 * α)))
      (Set.Ioi 0) ∧
    greenPeriodic c α Real.pi =
      (Real.sin (α * Real.pi / 2) / (Real.pi * c ^ (1 - 1 / α))) *
        (∫ s in Set.Ioi (0 : ℝ),
          s ^ α * Real.csch (Real.pi * c ^ (1 / α) * s) /
            (1 + 2 * s ^ α * Real.cos (α * Real.pi / 2) + s ^ (2 * α))) ∧
    0 < greenPeriodic c α Real.pi := by
  set γ := c ^ (1 / α)
  have hγ_pos : 0 < γ := Real.rpow_pos_of_pos hc _
  have hγ_pow : ∀ t : ℝ, 0 ≤ t → -((γ * t) ^ α) = -c * t ^ α := by
    intro t ht
    rw [Real.mul_rpow hγ_pos.le ht]
    dsimp only [γ]
    rw [← Real.rpow_mul hc.le, show (1 / α) * α = 1 by field_simp [hα0.ne'], Real.rpow_one]
    ring
  have hcos_eq : Real.cos (α * Real.pi / 2) = Real.cos (Real.pi * α / 2) := by
    congr 1; ring
  have hsin_eq : Real.sin (α * Real.pi / 2) = Real.sin (Real.pi * α / 2) := by
    congr 1; ring
  have hsin_pos : 0 < Real.sin (α * Real.pi / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  have hden_pos : ∀ s : ℝ, 0 < s →
      0 < 1 + 2 * s ^ α * Real.cos (α * Real.pi / 2) + s ^ (2 * α) := by
    intro s hs
    have hcos_gt : -1 < Real.cos (α * Real.pi / 2) := by
      have h0 : -(Real.pi / 2) < α * Real.pi / 2 - Real.pi / 2 := by nlinarith [Real.pi_pos]
      have h1 : α * Real.pi / 2 - Real.pi / 2 < Real.pi / 2 := by nlinarith [Real.pi_pos]
      -- Direct: cos(u) > -1 for u ∈ (0, π) since 1 + cos u = 2 cos²(u/2) > 0
      have hu2 : α * Real.pi / 4 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
        ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
      have hcs := Real.cos_pos_of_mem_Ioo hu2
      have hdouble : Real.cos (α * Real.pi / 2) = 2 * Real.cos (α * Real.pi / 4) ^ 2 - 1 := by
        rw [show α * Real.pi / 2 = 2 * (α * Real.pi / 4) by ring, Real.cos_two_mul]
      nlinarith [sq_pos_of_pos hcs]
    have hs2α : s ^ (2 * α) = (s ^ α) ^ 2 := by
      rw [mul_comm 2 α, Real.rpow_mul hs.le, Real.rpow_two]
    rw [hs2α]
    have hsq : 0 ≤ (1 - s ^ α) ^ 2 := sq_nonneg _
    have hsp : 0 < s ^ α := Real.rpow_pos_of_pos hs α
    nlinarith
  -- Step 1: Fubini swap on (0, ∞) × (0, ∞)
  let g₁ : ℝ → ℝ := fun t ↦ Real.exp t / (1 + Real.exp t) ^ 2
  let g₂ : ℝ → ℝ := fun s ↦
    s ^ (α - 1) / (1 + 2 * s ^ α * Real.cos (Real.pi * α / 2) + s ^ (2 * α))
  have hg₁_int : IntegrableOn g₁ (Set.Ioi 0) := by
    refine (integrableOn_exp_neg_Ioi 0).mono'
      (ContinuousOn.aestronglyMeasurable
        (ContinuousOn.div Real.continuous_exp.continuousOn (by fun_prop) fun _ _ ↦ by positivity)
        measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    dsimp only [g₁]
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.exp_pos t),
      abs_of_pos (by positivity : 0 < (1 + Real.exp t) ^ 2)]
    have hden_ge : Real.exp t ^ 2 ≤ (1 + Real.exp t) ^ 2 := by nlinarith [Real.exp_pos t]
    calc Real.exp t / (1 + Real.exp t) ^ 2
        ≤ Real.exp t / Real.exp t ^ 2 :=
          div_le_div_of_nonneg_left (Real.exp_pos t).le (by positivity) hden_ge
      _ = Real.exp (-t) := by rw [Real.exp_neg]; field_simp [(Real.exp_pos t).ne']
  have hg₂_int : IntegrableOn g₂ (Set.Ioi 0) := by
    have h0 := Real.integrableOn_mittagLeffler_cosineKernel hα0 hα2 0
    refine h0.congr_fun (fun s _ ↦ ?_) measurableSet_Ioi
    dsimp only [g₂]
    rw [zero_mul, Real.cos_zero, mul_one]
  let μIoi := volume.restrict (Set.Ioi (0 : ℝ))
  let F : ℝ × ℝ → ℝ := fun p ↦
    g₁ p.1 * (p.2 ^ (α - 1) * Real.cos (γ * p.1 * p.2) /
      (1 + 2 * p.2 ^ α * Real.cos (Real.pi * α / 2) + p.2 ^ (2 * α)))
  have hF_prod_int : Integrable F (μIoi.prod μIoi) := by
    have hdom : Integrable (fun p : ℝ × ℝ ↦ g₁ p.1 * g₂ p.2) (μIoi.prod μIoi) :=
      Integrable.mul_prod hg₁_int.integrable hg₂_int.integrable
    have hmeas_eq : μIoi.prod μIoi = volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) := by
      dsimp only [μIoi]
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    refine hdom.mono' ?_ ?_
    · rw [hmeas_eq]
      refine ContinuousOn.aestronglyMeasurable ?_ (measurableSet_Ioi.prod measurableSet_Ioi)
      dsimp only [F, g₁]
      refine (ContinuousOn.div (Real.continuous_exp.comp continuous_fst).continuousOn
        (by fun_prop) fun p _ ↦ by positivity).mul ?_
      refine ContinuousOn.div ?_ ?_ ?_
      · refine (ContinuousOn.rpow_const continuous_snd.continuousOn
          fun p (hp : p ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) ↦ Or.inl (mem_Ioi.mp hp.2).ne').mul ?_
        exact (Real.continuous_cos.comp
          ((continuous_const.mul continuous_fst).mul continuous_snd)).continuousOn
      · refine (continuousOn_const.add ((continuousOn_const.mul
          (ContinuousOn.rpow_const continuous_snd.continuousOn
            fun p (hp : p ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) ↦
              Or.inl (mem_Ioi.mp hp.2).ne')).mul continuousOn_const)).add ?_
        exact ContinuousOn.rpow_const continuous_snd.continuousOn
          fun p (hp : p ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) ↦ Or.inl (mem_Ioi.mp hp.2).ne'
      · intro p hp
        rw [← hcos_eq]
        exact (hden_pos p.2 (mem_Ioi.mp hp.2)).ne'
    · have hprod_mem : ∀ᵐ p ∂(μIoi.prod μIoi), p ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) := by
        rw [hmeas_eq]
        exact ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)
      filter_upwards [hprod_mem] with p hp
      have hs0 : 0 < p.2 := hp.2
      have hden_s : 0 < 1 + 2 * p.2 ^ α * Real.cos (Real.pi * α / 2) + p.2 ^ (2 * α) := by
        rw [← hcos_eq]; exact hden_pos p.2 hs0
      have hg₁_pos : 0 < g₁ p.1 := by dsimp only [g₁]; positivity
      dsimp only [F, g₂]
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hg₁_pos, abs_div, abs_mul,
        abs_of_pos (Real.rpow_pos_of_pos hs0 _), abs_of_pos hden_s]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right
          (mul_le_of_le_one_right (Real.rpow_pos_of_pos hs0 _).le (Real.abs_cos_le_one _))
          hden_s.le)
        hg₁_pos.le
  -- Step 2: Evaluate G_T(π) via Eq. (4.3), Lemma 2.4, Fubini, and PBM 2.5.46(7)
  have hpi_ml := (greenPeriodic_pi_eq_mittagLefflerOne_integral.1 c hc α ⟨hα0, hα2.le⟩).2
  have hml_sub : (∫ t in Set.Ioi (0 : ℝ),
      Real.exp t / (1 + Real.exp t) ^ 2 * Real.mittagLefflerOne α (-c * t ^ α)) =
      (2 / Real.pi) * Real.sin (Real.pi * α / 2) *
        ∫ t : ℝ, (∫ s : ℝ, F (t, s) ∂μIoi) ∂μIoi := by
    have hpt : ∀ t ∈ Set.Ioi (0 : ℝ),
        Real.exp t / (1 + Real.exp t) ^ 2 * Real.mittagLefflerOne α (-c * t ^ α) =
          (2 / Real.pi) * Real.sin (Real.pi * α / 2) * ∫ s : ℝ, F (t, s) ∂μIoi := by
      intro t ht
      have ht0 : 0 < t := mem_Ioi.mp ht
      rw [← hγ_pow t ht0.le,
        ((lem_2_4_repaired_nonneg hα0 hα2).1 (γ * t) (mul_nonneg hγ_pos.le ht0.le)).2]
      dsimp only [F, g₁, μIoi]
      rw [integral_const_mul]
      ring
    change (∫ t : ℝ, _ ∂μIoi) = _
    rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul]
  have hswap : (∫ t : ℝ, (∫ s : ℝ, F (t, s) ∂μIoi) ∂μIoi) =
      ∫ s : ℝ, (∫ t : ℝ, F (t, s) ∂μIoi) ∂μIoi :=
    MeasureTheory.integral_integral_swap hF_prod_int
  have hinner : ∀ s ∈ Set.Ioi (0 : ℝ),
      (∫ t : ℝ, F (t, s) ∂μIoi) =
        (Real.pi / 2) * γ *
          (s ^ α * Real.csch (Real.pi * γ * s) /
            (1 + 2 * s ^ α * Real.cos (α * Real.pi / 2) + s ^ (2 * α))) := by
    intro s hs
    have hs0 : 0 < s := mem_Ioi.mp hs
    have hω_pos : 0 < γ * s := mul_pos hγ_pos hs0
    have hrew : (fun t : ℝ ↦ F (t, s)) = fun t : ℝ ↦
        (s ^ (α - 1) / (1 + 2 * s ^ α * Real.cos (Real.pi * α / 2) + s ^ (2 * α))) *
          (Real.exp t * Real.cos ((γ * s) * t) / (1 + Real.exp t) ^ 2) := by
      ext t
      dsimp only [F, g₁]
      rw [show γ * t * s = (γ * s) * t by ring]
      ring
    dsimp only [μIoi]
    rw [hrew, integral_const_mul, (integral_exp_mul_cos_div_one_add_exp_sq hω_pos).2, ← hcos_eq]
    have hs_pow : s ^ (α - 1) * s = s ^ α := by
      calc s ^ (α - 1) * s = s ^ (α - 1) * s ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = s ^ α := by rw [← Real.rpow_add hs0]; congr 1; ring
    rw [show Real.pi * (γ * s) = Real.pi * γ * s by ring]
    calc (s ^ (α - 1) / (1 + 2 * s ^ α * Real.cos (α * Real.pi / 2) + s ^ (2 * α))) *
          (Real.pi / 2 * (γ * s) * Real.csch (Real.pi * γ * s))
        = (Real.pi / 2) * γ *
            ((s ^ (α - 1) * s) * Real.csch (Real.pi * γ * s) /
              (1 + 2 * s ^ α * Real.cos (α * Real.pi / 2) + s ^ (2 * α))) := by ring
      _ = _ := by rw [hs_pow]
  -- Integrability of the target s-integrand from Fubini slice integrability
  have hint_slice : Integrable (fun s : ℝ ↦ ∫ t : ℝ, F (t, s) ∂μIoi) μIoi :=
    hF_prod_int.integral_prod_right
  have hc_coef_ne : (Real.pi / 2) * γ ≠ 0 := mul_ne_zero (by positivity) hγ_pos.ne'
  have hint_target : IntegrableOn
      (fun s : ℝ ↦
        s ^ α * Real.csch (Real.pi * γ * s) /
          (1 + 2 * s ^ α * Real.cos (α * Real.pi / 2) + s ^ (2 * α)))
      (Set.Ioi 0) := by
    have hscaled := hint_slice.const_mul ((Real.pi / 2 * γ)⁻¹)
    change Integrable _ μIoi
    refine hscaled.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    rw [hinner s hs, inv_mul_cancel_left₀ hc_coef_ne]
  have hval_eq : greenPeriodic c α Real.pi =
      (Real.sin (α * Real.pi / 2) / (Real.pi * c ^ (1 - 1 / α))) *
        ∫ s in Set.Ioi (0 : ℝ),
          s ^ α * Real.csch (Real.pi * γ * s) /
            (1 + 2 * s ^ α * Real.cos (α * Real.pi / 2) + s ^ (2 * α)) := by
    rw [hpi_ml, hml_sub, hswap]
    have houter : (∫ s : ℝ, (∫ t : ℝ, F (t, s) ∂μIoi) ∂μIoi) =
        (Real.pi / 2) * γ * ∫ s in Set.Ioi (0 : ℝ),
          s ^ α * Real.csch (Real.pi * γ * s) /
            (1 + 2 * s ^ α * Real.cos (α * Real.pi / 2) + s ^ (2 * α)) := by
      dsimp only [μIoi]
      rw [setIntegral_congr_fun measurableSet_Ioi hinner, integral_const_mul]
    rw [houter, ← hsin_eq]
    set I := ∫ s in Set.Ioi (0 : ℝ),
      s ^ α * Real.csch (Real.pi * γ * s) /
        (1 + 2 * s ^ α * Real.cos (α * Real.pi / 2) + s ^ (2 * α))
    have hc_rpow : c ^ (1 - 1 / α) = c / γ := by
      dsimp only [γ]
      rw [Real.rpow_sub hc, Real.rpow_one]
    rw [hc_rpow]
    field_simp [Real.pi_ne_zero, hc.ne', hγ_pos.ne']
  -- Step 3: Strict positivity of the integral via lower bound on [1, 2] ⊆ (0, ∞)
  have hint_pos : 0 < ∫ s in Set.Ioi (0 : ℝ),
      s ^ α * Real.csch (Real.pi * γ * s) /
        (1 + 2 * s ^ α * Real.cos (α * Real.pi / 2) + s ^ (2 * α)) := by
    let κ : ℝ → ℝ := fun s ↦
      s ^ α * Real.csch (Real.pi * γ * s) /
        (1 + 2 * s ^ α * Real.cos (α * Real.pi / 2) + s ^ (2 * α))
    have hκ_pos : ∀ s > 0, 0 < κ s := by
      intro s hs
      dsimp only [κ]
      have hcsch : 0 < Real.csch (Real.pi * γ * s) := by
        rw [Real.csch_def]
        exact inv_pos.mpr (Real.sinh_pos_iff.mpr (by positivity))
      exact div_pos (mul_pos (Real.rpow_pos_of_pos hs α) hcsch) (hden_pos s hs)
    have hκ_cont : ContinuousOn κ (Set.Icc 1 2) := by
      dsimp only [κ]
      refine ContinuousOn.div ?_ ?_ (fun s hs ↦ (hden_pos s (zero_lt_one.trans_le hs.1)).ne')
      · refine (ContinuousOn.rpow_const continuousOn_id
          fun s (hs : s ∈ Set.Icc (1 : ℝ) 2) ↦ Or.inl (zero_lt_one.trans_le hs.1).ne').mul ?_
        simp_rw [Real.csch_def]
        exact ContinuousOn.inv₀
          (Real.continuous_sinh.comp (continuous_const.mul continuous_id)).continuousOn
          fun s (hs : s ∈ Set.Icc (1 : ℝ) 2) ↦ (Real.sinh_pos_iff.mpr
            (mul_pos (mul_pos Real.pi_pos hγ_pos) (zero_lt_one.trans_le hs.1))).ne'
      · refine (continuousOn_const.add ((continuousOn_const.mul
          (ContinuousOn.rpow_const continuousOn_id
            fun s (hs : s ∈ Set.Icc (1 : ℝ) 2) ↦
              Or.inl (zero_lt_one.trans_le hs.1).ne')).mul continuousOn_const)).add ?_
        exact ContinuousOn.rpow_const continuousOn_id
          fun s (hs : s ∈ Set.Icc (1 : ℝ) 2) ↦ Or.inl (zero_lt_one.trans_le hs.1).ne'
    obtain ⟨s₀, hs₀_mem, hs₀_min⟩ := isCompact_Icc.exists_isMinOn
      (Set.nonempty_Icc.mpr (by norm_num : (1 : ℝ) ≤ 2)) hκ_cont
    have hs₀_pos : 0 < κ s₀ := hκ_pos s₀ (zero_lt_one.trans_le hs₀_mem.1)
    have hle1 : κ s₀ ≤ ∫ s in Set.Icc (1 : ℝ) 2, κ s := by
      have hconst : (∫ _ in Set.Icc (1 : ℝ) 2, κ s₀) = κ s₀ := by
        rw [setIntegral_const, Measure.real_def, Real.volume_Icc,
          show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.ofReal_one, ENNReal.toReal_one, one_smul]
      rw [← hconst]
      exact setIntegral_mono_on (continuousOn_const.integrableOn_Icc) hκ_cont.integrableOn_Icc
        measurableSet_Icc fun s hs ↦ hs₀_min hs
    have hle2 : (∫ s in Set.Icc (1 : ℝ) 2, κ s) ≤ ∫ s in Set.Ioi (0 : ℝ), κ s :=
      setIntegral_mono_set hint_target
        (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
            exact (hκ_pos s (mem_Ioi.mp hs)).le)
        (Eventually.of_forall fun s hs ↦ zero_lt_one.trans_le hs.1)
    linarith
  have hpre_pos : 0 < Real.sin (α * Real.pi / 2) / (Real.pi * c ^ (1 - 1 / α)) :=
    div_pos hsin_pos (mul_pos Real.pi_pos (Real.rpow_pos_of_pos hc _))
  exact ⟨hint_target, hval_eq, by rw [hval_eq]; exact mul_pos hpre_pos hint_pos⟩

/-- **Remark 4.1 (`GreenFunction.tex` L522–529)**: for $\alpha \in (0, 1]$, positivity of
$G_{\mathbb{T}}(c, \alpha, \pi)$ already follows directly from Eq. (4.3) because
$E_\alpha(-c t^\alpha) > 0$ for all $t \ge 0$, whereas for $\alpha > 1$ the function
$t \mapsto E_\alpha(-t^\alpha)$ is not everywhere positive on $(0, \infty)$ (witnessed at
$\alpha = 2, t = \pi$, where $E_2(-\pi^2) = \cos\pi = -1 < 0$). -/
theorem rem_4_1_positivity_via_pollard :
    (∀ c > 0, ∀ α ∈ Set.Ioc (0 : ℝ) 1, ∀ t ≥ 0,
      0 < Real.exp t / (1 + Real.exp t) ^ 2 * Real.mittagLefflerOne α (-c * t ^ α)) ∧
    Real.mittagLefflerOne 2 (-(Real.pi ^ 2)) = -1 := by
  refine ⟨fun c hc α ⟨hα0, hα1⟩ t ht ↦ ?_, ?_⟩
  · have harg_nn : 0 ≤ c * t ^ α := mul_nonneg hc.le (Real.rpow_nonneg ht α)
    have hml_pos := (lem_2_2_pollard_complete_monotone hα0 hα1).2.2 (c * t ^ α) harg_nn
    rw [show -c * t ^ α = -(c * t ^ α) by ring]
    exact mul_pos (by positivity) hml_pos
  · rw [(rem_2_1_exp_and_cos Real.pi).2, Real.cos_pi]

/-! ### Parametric Derivative on $(0, 2\pi)$, Proposition 4.2, and Origin Blowup -/

private lemma hasDerivAt_poissonCosKernel_x (x : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun y : ℝ ↦ poissonCosKernel y t)
      (-Real.sin x * (Real.exp t * (Real.exp (2 * t) - 1) /
        (1 - 2 * Real.exp t * Real.cos x + Real.exp (2 * t)) ^ 2)) x := by
  have hden_ne : 1 - 2 * Real.exp t * Real.cos x + Real.exp (2 * t) ≠ 0 :=
    (poissonDenom_pos x ht).ne'
  have hd_num : HasDerivAt (fun y : ℝ ↦ Real.exp t * Real.cos y - 1)
      (Real.exp t * (-Real.sin x)) x :=
    (((Real.hasDerivAt_cos x).const_mul (Real.exp t)).sub
      (hasDerivAt_const x (1 : ℝ))).congr_deriv (sub_zero _)
  have hd_den : HasDerivAt (fun y : ℝ ↦ 1 - 2 * Real.exp t * Real.cos y + Real.exp (2 * t))
      (2 * Real.exp t * Real.sin x) x := by
    have h1 := ((hasDerivAt_const x (1 : ℝ)).sub
      ((Real.hasDerivAt_cos x).const_mul (2 * Real.exp t))).add
      (hasDerivAt_const x (Real.exp (2 * t)))
    refine h1.congr_deriv (by ring)
  simp_rw [poissonCosKernel_def]
  refine (hd_num.div hd_den hden_ne).congr_deriv ?_
  have he2 : Real.exp (2 * t) = Real.exp t ^ 2 := by
    rw [mul_comm, Real.exp_mul, Real.rpow_two]
  field_simp [hden_ne]
  rw [he2]
  ring

/-- **Differentiability and repaired integral derivative formula of `greenPeriodic` on $(0, 2\pi)$**
(`GreenFunction.tex` Eq. 4.7 `\label{G-der-pos}`, correcting the extraneous $\frac{1}{c}$ in the
printed prefactor): for every $c > 0$, $\alpha \in (0, 2]$, and $x \in (0, 2\pi)$,
`greenPeriodic c α` is differentiable at $x$ with
$$G_{\mathbb{T}}'(c, \alpha, x)
  = -\frac{\sin x}{\pi} \int_0^\infty t^{\alpha - 1} E_{\alpha,\alpha}(-c t^\alpha)
    \frac{\mathrm{e}^t(\mathrm{e}^{2t} - 1)}{(1 - 2\mathrm{e}^t\cos x + \mathrm{e}^{2t})^2}\,
    \mathrm{d}t.$$ -/
theorem hasDerivAt_greenPeriodic_Ioo {c α x : ℝ} (hc : 0 < c) (hα0 : 0 < α) (hα2 : α ≤ 2)
    (hx : x ∈ Set.Ioo 0 (2 * Real.pi)) :
    IntegrableOn
      (fun t : ℝ ↦
        t ^ (α - 1) * Real.mittagLeffler α α (-c * t ^ α) *
          (Real.exp t * (Real.exp (2 * t) - 1) /
            (1 - 2 * Real.exp t * Real.cos x + Real.exp (2 * t)) ^ 2))
      (Set.Ioi 0) ∧
    HasDerivAt (greenPeriodic c α)
      (-(Real.sin x / Real.pi) *
        ∫ t in Set.Ioi (0 : ℝ),
          t ^ (α - 1) * Real.mittagLeffler α α (-c * t ^ α) *
            (Real.exp t * (Real.exp (2 * t) - 1) /
              (1 - 2 * Real.exp t * Real.cos x + Real.exp (2 * t)) ^ 2)) x := by
  set r := min x (2 * Real.pi - x) / 2
  have hr_pos : 0 < r := by
    dsimp only [r]
    exact half_pos (lt_min hx.1 (by linarith [hx.2]))
  have hsub_Ioo : Metric.closedBall x r ⊆ Set.Ioo 0 (2 * Real.pi) := by
    intro y hy
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hy
    have hr_le1 : r ≤ x / 2 := div_le_div_of_nonneg_right (min_le_left _ _) two_pos.le
    have hr_le2 : r ≤ (2 * Real.pi - x) / 2 :=
      div_le_div_of_nonneg_right (min_le_right _ _) two_pos.le
    exact ⟨by linarith, by linarith⟩
  have hsin_half_ne : ∀ y ∈ Metric.closedBall x r, Real.sin (y / 2) ≠ 0 := by
    intro y hy
    have hy_ioo := hsub_Ioo hy
    exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [hy_ioo.1]) (by linarith [hy_ioo.2])).ne'
  -- Positive lower bound δ on 1 - cos y over closedBall x r
  obtain ⟨y₀, hy₀_mem, hy₀_min⟩ := (ProperSpace.isCompact_closedBall x r).exists_isMinOn
    (Metric.nonempty_closedBall.mpr hr_pos.le)
    ((continuous_const (y := (1 : ℝ))).sub Real.continuous_cos).continuousOn
  set δ := 1 - Real.cos y₀
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    have h1 : 1 - Real.cos y₀ = 2 * Real.sin (y₀ / 2) ^ 2 := by
      conv_lhs => rw [show y₀ = 2 * (y₀ / 2) by ring, Real.cos_two_mul']
      linear_combination -(Real.sin_sq_add_cos_sq (y₀ / 2))
    rw [h1]
    exact mul_pos two_pos (sq_pos_of_ne_zero (hsin_half_ne y₀ hy₀_mem))
  -- Pointwise kernel-derivative domination by (4 / δ^2) * e^{-t} on all of (0, ∞)
  have hker_dom : ∀ y ∈ Metric.closedBall x r, ∀ t > 0,
      Real.exp t * (Real.exp (2 * t) - 1) /
        (1 - 2 * Real.exp t * Real.cos y + Real.exp (2 * t)) ^ 2 ≤
        (4 / δ ^ 2) * Real.exp (-t) := by
    intro y hy t ht
    have h1c_ge : δ ≤ 1 - Real.cos y := hy₀_min hy
    have hden_ge : (δ / 2) * (1 + Real.exp (2 * t)) ≤
        1 - 2 * Real.exp t * Real.cos y + Real.exp (2 * t) := by
      calc (δ / 2) * (1 + Real.exp (2 * t))
          ≤ ((1 - Real.cos y) / 2) * (1 + Real.exp (2 * t)) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ ≤ _ := poissonDenom_ge_one_sub_cos_mul y ht.le
    have hden_sq : ((δ / 2) * (1 + Real.exp (2 * t))) ^ 2 ≤
        (1 - 2 * Real.exp t * Real.cos y + Real.exp (2 * t)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hden_ge 2
    have hnum_le : Real.exp t * (Real.exp (2 * t) - 1) ≤ Real.exp t * (1 + Real.exp (2 * t)) :=
      mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos t).le
    have hexp_ratio : Real.exp t / (1 + Real.exp (2 * t)) ≤ Real.exp (-t) := by
      rw [div_le_iff₀ (by positivity), Real.exp_neg]
      have h1 : Real.exp (2 * t) = Real.exp t ^ 2 := by
        rw [mul_comm, Real.exp_mul, Real.rpow_two]
      rw [h1]
      field_simp [(Real.exp_pos t).ne']
      linarith
    calc Real.exp t * (Real.exp (2 * t) - 1) /
          (1 - 2 * Real.exp t * Real.cos y + Real.exp (2 * t)) ^ 2
        ≤ (Real.exp t * (1 + Real.exp (2 * t))) /
            ((δ / 2) * (1 + Real.exp (2 * t))) ^ 2 :=
          div_le_div₀ (by positivity) hnum_le (by positivity) hden_sq
      _ = (4 / δ ^ 2) * (Real.exp t / (1 + Real.exp (2 * t))) := by
          field_simp [hδ_pos.ne', (by positivity : 1 + Real.exp (2 * t) ≠ 0)]
          ring
      _ ≤ (4 / δ ^ 2) * Real.exp (-t) :=
          mul_le_mul_of_nonneg_left hexp_ratio (by positivity)
  have hlap1 := Real.integrableOn_exp_neg_mul_rpow_mul_mittagLeffler_self_of_le_two
    hα0 hα2 hc zero_lt_one
  let bound : ℝ → ℝ := fun t ↦
    (4 / δ ^ 2) * ‖Real.exp (-1 * t) * (t ^ (α - 1) * Real.mittagLeffler α α (-c * t ^ α))‖
  have hbound_int : IntegrableOn bound (Set.Ioi 0) := hlap1.norm.const_mul (4 / δ ^ 2)
  let F : ℝ → ℝ → ℝ := fun y t ↦
    poissonCosKernel y t * (t ^ (α - 1) * Real.mittagLeffler α α (-c * t ^ α))
  let F' : ℝ → ℝ → ℝ := fun y t ↦
    (-Real.sin y * (Real.exp t * (Real.exp (2 * t) - 1) /
      (1 - 2 * Real.exp t * Real.cos y + Real.exp (2 * t)) ^ 2)) *
      (t ^ (α - 1) * Real.mittagLeffler α α (-c * t ^ α))
  have hparam := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (μ := volume.restrict (Set.Ioi (0 : ℝ)))
    (Metric.ball_mem_nhds x hr_pos) ?_
    ((prop_3_1_repaired hc hα0 hα2).1 x
      (hsin_half_ne x (Metric.mem_closedBall_self hr_pos.le))).1.integrable
    ?_ ?_ hbound_int.integrable ?_
  · -- Extract target integrability and HasDerivAt for greenPeriodic
    have hint_pos_ker : IntegrableOn
        (fun t : ℝ ↦
          t ^ (α - 1) * Real.mittagLeffler α α (-c * t ^ α) *
            (Real.exp t * (Real.exp (2 * t) - 1) /
              (1 - 2 * Real.exp t * Real.cos x + Real.exp (2 * t)) ^ 2))
        (Set.Ioi 0) := by
      refine hbound_int.mono' ?_ ?_
      · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
        refine ((ContinuousOn.rpow_const continuousOn_id
          fun t (ht : t ∈ Set.Ioi (0 : ℝ)) ↦ Or.inl (mem_Ioi.mp ht).ne').mul
          ((Real.contDiff_mittagLeffler hα0 α).continuous.comp_continuousOn
            (continuousOn_const.mul
              (ContinuousOn.rpow_const continuousOn_id
                fun t (ht : t ∈ Set.Ioi (0 : ℝ)) ↦ Or.inl (mem_Ioi.mp ht).ne')))).mul ?_
        exact ContinuousOn.div (by fun_prop) (by fun_prop)
          fun t ht ↦ pow_ne_zero 2 (poissonDenom_pos x (mem_Ioi.mp ht)).ne'
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht0 : 0 < t := mem_Ioi.mp ht
        have hker_nn : 0 ≤ Real.exp t * (Real.exp (2 * t) - 1) /
            (1 - 2 * Real.exp t * Real.cos x + Real.exp (2 * t)) ^ 2 :=
          div_nonneg (mul_nonneg (Real.exp_pos t).le
            (sub_nonneg.mpr (Real.one_le_exp (by linarith)))) (sq_nonneg _)
        dsimp only [bound]
        simp only [Real.norm_eq_abs]
        rw [abs_mul (_ * _), abs_of_nonneg hker_nn, abs_mul (Real.exp (-1 * t)),
          abs_of_pos (Real.exp_pos _), neg_one_mul]
        calc |t ^ (α - 1) * Real.mittagLeffler α α (-c * t ^ α)| *
              (Real.exp t * (Real.exp (2 * t) - 1) /
                (1 - 2 * Real.exp t * Real.cos x + Real.exp (2 * t)) ^ 2)
            ≤ |t ^ (α - 1) * Real.mittagLeffler α α (-c * t ^ α)| *
                ((4 / δ ^ 2) * Real.exp (-t)) :=
              mul_le_mul_of_nonneg_left
                (hker_dom x (Metric.mem_closedBall_self hr_pos.le) t ht0) (abs_nonneg _)
          _ = (4 / δ ^ 2) *
                (Real.exp (-t) * |t ^ (α - 1) * Real.mittagLeffler α α (-c * t ^ α)|) := by ring
    refine ⟨hint_pos_ker, ?_⟩
    have hloc_eq : greenPeriodic c α =ᶠ[𝓝 x] fun y : ℝ ↦
        1 / (2 * Real.pi * c) + (1 / Real.pi) * ∫ t in Set.Ioi (0 : ℝ), F y t := by
      filter_upwards [Metric.ball_mem_nhds x hr_pos] with y hy
      exact ((prop_3_1_repaired hc hα0 hα2).1 y
        (hsin_half_ne y (Metric.ball_subset_closedBall hy))).2
    have hd_rhs := ((hasDerivAt_const x (1 / (2 * Real.pi * c))).add
      (hparam.2.const_mul (1 / Real.pi))).congr_of_eventuallyEq hloc_eq
    refine hd_rhs.congr_deriv ?_
    have hpull : (∫ t in Set.Ioi (0 : ℝ), F' x t) =
        -Real.sin x * ∫ t in Set.Ioi (0 : ℝ),
          t ^ (α - 1) * Real.mittagLeffler α α (-c * t ^ α) *
            (Real.exp t * (Real.exp (2 * t) - 1) /
              (1 - 2 * Real.exp t * Real.cos x + Real.exp (2 * t)) ^ 2) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      dsimp only [F']; ring
    rw [hpull, zero_add]
    ring
  · -- Measurability of F y for y near x
    filter_upwards [Metric.ball_mem_nhds x hr_pos] with y hy
    exact ((prop_3_1_repaired hc hα0 hα2).1 y
      (hsin_half_ne y (Metric.ball_subset_closedBall hy))).1.aestronglyMeasurable
  · -- Measurability of F' x
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    dsimp only [F']
    refine (continuousOn_const.mul (ContinuousOn.div (by fun_prop) (by fun_prop)
      fun t ht ↦ pow_ne_zero 2 (poissonDenom_pos x (mem_Ioi.mp ht)).ne')).mul ?_
    exact (ContinuousOn.rpow_const continuousOn_id
        fun t (ht : t ∈ Set.Ioi (0 : ℝ)) ↦ Or.inl (mem_Ioi.mp ht).ne').mul
      ((Real.contDiff_mittagLeffler hα0 α).continuous.comp_continuousOn
        (continuousOn_const.mul
          (ContinuousOn.rpow_const continuousOn_id
            fun t (ht : t ∈ Set.Ioi (0 : ℝ)) ↦ Or.inl (mem_Ioi.mp ht).ne')))
  · -- Uniform domination of ‖F' y t‖ on ball x r
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht y hy
    have ht0 : 0 < t := mem_Ioi.mp ht
    have hker_nn : 0 ≤ Real.exp t * (Real.exp (2 * t) - 1) /
        (1 - 2 * Real.exp t * Real.cos y + Real.exp (2 * t)) ^ 2 :=
      div_nonneg (mul_nonneg (Real.exp_pos t).le
        (sub_nonneg.mpr (Real.one_le_exp (by linarith)))) (sq_nonneg _)
    dsimp only [F', bound]
    simp only [Real.norm_eq_abs]
    rw [abs_mul (-Real.sin y * _), abs_mul (-Real.sin y), abs_neg,
      abs_of_nonneg hker_nn, abs_mul (Real.exp (-1 * t)), abs_of_pos (Real.exp_pos _),
      neg_one_mul]
    have h1 : |Real.sin y| * (Real.exp t * (Real.exp (2 * t) - 1) /
        (1 - 2 * Real.exp t * Real.cos y + Real.exp (2 * t)) ^ 2) ≤
        (4 / δ ^ 2) * Real.exp (-t) := by
      calc |Real.sin y| * (Real.exp t * (Real.exp (2 * t) - 1) /
            (1 - 2 * Real.exp t * Real.cos y + Real.exp (2 * t)) ^ 2)
          ≤ 1 * ((4 / δ ^ 2) * Real.exp (-t)) :=
            mul_le_mul (Real.abs_sin_le_one y)
              (hker_dom y (Metric.ball_subset_closedBall hy) t ht0) hker_nn zero_le_one
        _ = (4 / δ ^ 2) * Real.exp (-t) := one_mul _
    calc (|Real.sin y| * (Real.exp t * (Real.exp (2 * t) - 1) /
          (1 - 2 * Real.exp t * Real.cos y + Real.exp (2 * t)) ^ 2)) *
          |t ^ (α - 1) * Real.mittagLeffler α α (-c * t ^ α)|
        ≤ ((4 / δ ^ 2) * Real.exp (-t)) *
            |t ^ (α - 1) * Real.mittagLeffler α α (-c * t ^ α)| :=
          mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      _ = (4 / δ ^ 2) *
            (Real.exp (-t) * |t ^ (α - 1) * Real.mittagLeffler α α (-c * t ^ α)|) := by ring
  · -- Pointwise HasDerivAt of y ↦ F y t
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht y _
    exact (hasDerivAt_poissonCosKernel_x y (mem_Ioi.mp ht)).mul_const _

/-- **Proposition 4.2 (`\label{prop-4}`, `GreenFunction.tex` L536–552)**:
for every $c > 0$ and every $\alpha \in (0, 1]$, `greenPeriodic c α` is differentiable on
$(0, 2\pi)$, satisfies $G_{\mathbb{T}}'(c, \alpha, x) < 0$ for every $x \in (0, \pi)$, and is
strictly monotonically decreasing on $(0, \pi]$. -/
theorem prop_4_2 {c α : ℝ} (hc : 0 < c) (hα0 : 0 < α) (hα1 : α ≤ 1) :
    (∀ x ∈ Set.Ioo 0 Real.pi,
      DifferentiableAt ℝ (greenPeriodic c α) x ∧ deriv (greenPeriodic c α) x < 0) ∧
    StrictAntiOn (greenPeriodic c α) (Set.Ioc 0 Real.pi) := by
  have hα2 : α ≤ 2 := hα1.trans one_le_two
  have hderiv_neg : ∀ x ∈ Set.Ioo 0 Real.pi,
      DifferentiableAt ℝ (greenPeriodic c α) x ∧ deriv (greenPeriodic c α) x < 0 := by
    intro x hx
    have hx2 : x ∈ Set.Ioo 0 (2 * Real.pi) := ⟨hx.1, by linarith [hx.2, Real.pi_pos]⟩
    obtain ⟨hint, hd⟩ := hasDerivAt_greenPeriodic_Ioo hc hα0 hα2 hx2
    refine ⟨hd.differentiableAt, ?_⟩
    rw [hd.deriv]
    let κ : ℝ → ℝ := fun t ↦
      t ^ (α - 1) * Real.mittagLeffler α α (-c * t ^ α) *
        (Real.exp t * (Real.exp (2 * t) - 1) /
          (1 - 2 * Real.exp t * Real.cos x + Real.exp (2 * t)) ^ 2)
    have hκ_pos : ∀ t > 0, 0 < κ t := by
      intro t ht
      dsimp only [κ]
      have hml_pos : 0 < Real.mittagLeffler α α (-c * t ^ α) := by
        rw [show -c * t ^ α = -(c * t ^ α) by ring]
        exact (rem_2_2_nonneg_self hα0 hα1 (mul_nonneg hc.le (Real.rpow_nonneg ht.le α))).1
      have he2_pos : 0 < Real.exp (2 * t) - 1 :=
        sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith))
      exact mul_pos (mul_pos (Real.rpow_pos_of_pos ht _) hml_pos)
        (div_pos (mul_pos (Real.exp_pos t) he2_pos) (sq_pos_of_pos (poissonDenom_pos x ht)))
    have hκ_cont : ContinuousOn κ (Set.Icc 1 2) := by
      dsimp only [κ]
      refine ((ContinuousOn.rpow_const continuousOn_id
        fun t (ht : t ∈ Set.Icc (1 : ℝ) 2) ↦ Or.inl (zero_lt_one.trans_le ht.1).ne').mul
        ((Real.contDiff_mittagLeffler hα0 α).continuous.comp_continuousOn
          (continuousOn_const.mul
            (ContinuousOn.rpow_const continuousOn_id
              fun t (ht : t ∈ Set.Icc (1 : ℝ) 2) ↦ Or.inl (zero_lt_one.trans_le ht.1).ne')))).mul ?_
      exact ContinuousOn.div (by fun_prop) (by fun_prop)
        fun t (ht : t ∈ Set.Icc (1 : ℝ) 2) ↦
          pow_ne_zero 2 (poissonDenom_pos x (zero_lt_one.trans_le ht.1)).ne'
    obtain ⟨t₀, ht₀_mem, ht₀_min⟩ := isCompact_Icc.exists_isMinOn
      (Set.nonempty_Icc.mpr (by norm_num : (1 : ℝ) ≤ 2)) hκ_cont
    have ht₀_pos : 0 < κ t₀ := hκ_pos t₀ (zero_lt_one.trans_le ht₀_mem.1)
    have hle1 : κ t₀ ≤ ∫ t in Set.Icc (1 : ℝ) 2, κ t := by
      have hconst : (∫ _ in Set.Icc (1 : ℝ) 2, κ t₀) = κ t₀ := by
        rw [setIntegral_const, Measure.real_def, Real.volume_Icc,
          show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.ofReal_one, ENNReal.toReal_one, one_smul]
      rw [← hconst]
      exact setIntegral_mono_on (continuousOn_const.integrableOn_Icc) hκ_cont.integrableOn_Icc
        measurableSet_Icc fun t ht ↦ ht₀_min ht
    have hle2 : (∫ t in Set.Icc (1 : ℝ) 2, κ t) ≤ ∫ t in Set.Ioi (0 : ℝ), κ t :=
      setIntegral_mono_set hint
        (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
            exact (hκ_pos t (mem_Ioi.mp ht)).le)
        (Eventually.of_forall fun t ht ↦ zero_lt_one.trans_le ht.1)
    have hint_pos : 0 < ∫ t in Set.Ioi (0 : ℝ), κ t := by linarith
    have hsin_pos : 0 < Real.sin x / Real.pi :=
      div_pos (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2) Real.pi_pos
    rw [neg_mul]
    exact neg_lt_zero.mpr (mul_pos hsin_pos hint_pos)
  refine ⟨hderiv_neg, ?_⟩
  intro u hu v hv huv
  have hcont_uv : ContinuousOn (greenPeriodic c α) (Set.Icc u v) := by
    intro y hy
    have hy_ioo : y ∈ Set.Ioo 0 (2 * Real.pi) :=
      ⟨lt_of_lt_of_le hu.1 hy.1, lt_of_le_of_lt (hy.2.trans hv.2) (by linarith [Real.pi_pos])⟩
    exact (hasDerivAt_greenPeriodic_Ioo hc hα0 hα2 hy_ioo).2.continuousAt.continuousWithinAt
  have hanti_uv : StrictAntiOn (greenPeriodic c α) (Set.Icc u v) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc u v) hcont_uv fun y hy ↦ ?_
    rw [interior_Icc] at hy
    exact (hderiv_neg y ⟨hu.1.trans hy.1, hy.2.trans_le hv.2⟩).2
  exact hanti_uv ⟨le_rfl, huv.le⟩ ⟨huv.le, le_rfl⟩ huv

/-- **Statement discrepancy (Eq. 4.7) disproof (`GreenFunction.tex` L548)**: the printed
prefactor $-\frac{\sin x}{\pi c}$ in Eq. (4.7) (`\label{G-der-pos}`) fails at
$(c = 2, \alpha = 1, x = \pi / 2)$. -/
theorem not_eq_4_7_as_printed :
    ¬ (∀ c > 0, ∀ α ∈ Set.Ioc (0 : ℝ) 1, ∀ x ∈ Set.Ioo (0 : ℝ) Real.pi,
      deriv (greenPeriodic c α) x =
        -(Real.sin x / (Real.pi * c)) *
          ∫ t in Set.Ioi (0 : ℝ),
            t ^ (α - 1) * Real.mittagLeffler α α (-c * t ^ α) *
              (Real.exp t * (Real.exp (2 * t) - 1) /
                (1 - 2 * Real.exp t * Real.cos x + Real.exp (2 * t)) ^ 2)) := by
  intro hall
  have hx_pi : Real.pi / 2 ∈ Set.Ioo (0 : ℝ) Real.pi :=
    ⟨half_pos Real.pi_pos, half_lt_self Real.pi_pos⟩
  have hx_2pi : Real.pi / 2 ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) :=
    ⟨half_pos Real.pi_pos, by linarith [Real.pi_pos]⟩
  have hprinted := hall 2 two_pos 1 ⟨zero_lt_one, le_rfl⟩ (Real.pi / 2) hx_pi
  have htrue := (hasDerivAt_greenPeriodic_Ioo two_pos zero_lt_one one_le_two hx_2pi).2.deriv
  have hneg := ((prop_4_2 two_pos zero_lt_one le_rfl).1 (Real.pi / 2) hx_pi).2
  rw [Real.sin_pi_div_two] at hprinted htrue
  set I := ∫ t in Set.Ioi (0 : ℝ),
    t ^ ((1 : ℝ) - 1) * Real.mittagLeffler 1 1 (-2 * t ^ (1 : ℝ)) *
      (Real.exp t * (Real.exp (2 * t) - 1) /
        (1 - 2 * Real.exp t * Real.cos (Real.pi / 2) + Real.exp (2 * t)) ^ 2)
  have hI_zero : I = 0 := by
    have hdiff : (1 / Real.pi - 1 / (Real.pi * 2)) * I = 0 := by linarith [hprinted, htrue]
    have hcoef : 1 / Real.pi - 1 / (Real.pi * 2) ≠ 0 := by
      have : 1 / Real.pi - 1 / (Real.pi * 2) = 1 / (2 * Real.pi) := by
        field_simp [Real.pi_ne_zero]; ring
      rw [this]; positivity
    exact (mul_eq_zero.mp hdiff).resolve_left hcoef
  rw [hI_zero, mul_zero] at htrue
  linarith

/-- **Origin blowup $\lim_{x \to 0, x \neq 0} G_{\mathbb{T}}(c, \alpha, x) = +\infty$ for
$\alpha \in (0, 1]$** (`GreenFunction.tex` p. 1515 L467): for every $c > 0$ and $\alpha \in (0, 1]$,
`greenPeriodic c α x → +∞` as `x → 0` through `x ≠ 0`. -/
theorem tendsto_greenPeriodic_nhdsWithin_zero_atTop {c α : ℝ} (hc : 0 < c) (hα0 : 0 < α)
    (hα1 : α ≤ 1) :
    Tendsto (greenPeriodic c α) (𝓝[≠] 0) atTop := by
  have hα2 : α < 2 := hα1.trans_lt one_lt_two
  -- First establish ∫_{0}^{∞} t^{α - 1} E_{α,α}(-c t^α) dt = 1 / c via FTC + Pollard positivity
  have hml_nn : ∀ t ≥ 0, 0 ≤ t ^ (α - 1) * Real.mittagLeffler α α (-c * t ^ α) := by
    intro t ht
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · have : 0 ≤ (0 : ℝ) ^ (α - 1) := by
        by_cases h1 : α - 1 = 0
        · rw [h1, Real.rpow_zero]; exact zero_le_one
        · rw [Real.zero_rpow h1]
      have hpos0 := (rem_2_2_nonneg_self hα0 hα1 le_rfl).2
      rw [neg_zero] at hpos0
      rw [Real.zero_rpow hα0.ne', mul_zero]
      exact mul_nonneg this hpos0
    · have hp := (rem_2_2_nonneg_self hα0 hα1 (mul_nonneg hc.le (Real.rpow_nonneg ht α))).2
      rw [show -c * t ^ α = -(c * t ^ α) by ring]
      exact mul_nonneg (Real.rpow_pos_of_pos ht_pos _).le hp
  have hF_lim : Tendsto (fun t : ℝ ↦ -Real.mittagLefflerOne α (-c * t ^ α) / c)
      atTop (𝓝 (-0 / c)) := by
    have h1 := (lem_2_4_repaired_nonneg hα0 hα2).2
    have hscale : Tendsto (fun t : ℝ ↦ c ^ (1 / α) * t) atTop atTop :=
      Filter.Tendsto.const_mul_atTop (Real.rpow_pos_of_pos hc _) Filter.tendsto_id
    have hcomp := (h1.comp hscale).neg.div_const c
    refine hcomp.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
    dsimp only [Function.comp_apply]
    rw [Real.mul_rpow (Real.rpow_pos_of_pos hc _).le ht, ← Real.rpow_mul hc.le,
      show (1 / α) * α = 1 by field_simp [hα0.ne'], Real.rpow_one, neg_mul]
  have hml_int : IntegrableOn
      (fun t : ℝ ↦ t ^ (α - 1) * Real.mittagLeffler α α (-c * t ^ α)) (Set.Ioi 0) := by
    refine integrableOn_Ioi_deriv_of_nonneg
      (g := fun t ↦ -Real.mittagLefflerOne α (-c * t ^ α) / c) ?_ ?_
      (fun t ht ↦ hml_nn t (mem_Ioi.mp ht).le) hF_lim
    · refine ContinuousOn.continuousWithinAt ?_ (Set.mem_Ici.mpr le_rfl)
      exact ((Real.contDiff_mittagLefflerOne hα0).continuous.comp_continuousOn
        (continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id
          fun _ _ ↦ Or.inr hα0.le))).neg.div_const c
    · intro t ht
      have hd := Real.hasDerivAt_mittagLefflerOne_mul_rpow hα0 (-c) (mem_Ioi.mp ht)
      exact (hd.neg.div_const c).congr_deriv (by field_simp [hc.ne'])
  have hml_val : (∫ t in Set.Ioi (0 : ℝ),
      t ^ (α - 1) * Real.mittagLeffler α α (-c * t ^ α)) = 1 / c := by
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto
      (f := fun t ↦ -Real.mittagLefflerOne α (-c * t ^ α) / c)
      (by refine ContinuousOn.continuousWithinAt ?_ (Set.mem_Ici.mpr le_rfl)
          exact ((Real.contDiff_mittagLefflerOne hα0).continuous.comp_continuousOn
            (continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id
              fun _ _ ↦ Or.inr hα0.le))).neg.div_const c)
      (fun t ht ↦ ((Real.hasDerivAt_mittagLefflerOne_mul_rpow hα0 (-c)
        (mem_Ioi.mp ht)).neg.div_const c).congr_deriv (by field_simp [hc.ne']))
      hml_int hF_lim
    rw [Real.zero_rpow hα0.ne', mul_zero, Real.mittagLefflerOne_def, Real.mittagLeffler_zero,
      Real.Gamma_one, inv_one, neg_zero, zero_div, zero_sub, neg_div, neg_neg] at hftc
    exact hftc
  -- Minimum m_c > 0 of E_{α,α}(-c t^α) on [0, 1]
  have hcont_unit : ContinuousOn (fun t : ℝ ↦ Real.mittagLeffler α α (-c * t ^ α)) (Set.Icc 0 1) :=
    (Real.contDiff_mittagLeffler hα0 α).continuous.comp_continuousOn
      (continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr hα0.le))
  obtain ⟨t_m, ht_m_mem, ht_m_min⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr zero_le_one) hcont_unit
  set m_c := Real.mittagLeffler α α (-c * t_m ^ α)
  have hm_c_pos : 0 < m_c := by
    dsimp only [m_c]
    rw [show -c * t_m ^ α = -(c * t_m ^ α) by ring]
    exact (rem_2_2_nonneg_self hα0 hα1 (mul_nonneg hc.le (Real.rpow_nonneg ht_m_mem.1 α))).1
  -- Lower bound G_T(c, α, x) ≥ (m_c / (40 * π)) * (-log |x|) for 0 < |x| ≤ 1
  rw [Filter.tendsto_atTop]
  intro B
  have hlog_top : Tendsto (fun x : ℝ ↦ (m_c / (40 * Real.pi)) * (-Real.log |x|))
      (𝓝[≠] 0) atTop := by
    have hnorm : Tendsto (fun x : ℝ ↦ |x|) (𝓝[≠] (0 : ℝ)) (𝓝[>] 0) :=
      tendsto_abs_nhdsNE_zero
    have hneg_log : Tendsto (fun u : ℝ ↦ -Real.log u) (𝓝[>] 0) atTop :=
      Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
    exact Filter.Tendsto.const_mul_atTop (by positivity) (hneg_log.comp hnorm)
  filter_upwards [hlog_top.eventually_ge_atTop B,
    nhdsWithin_le_nhds (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)),
    self_mem_nhdsWithin] with x hxB hx1 hx_ne
  have habs_pos : 0 < |x| := abs_pos.mpr hx_ne
  have habs_lt1 : |x| < 1 := abs_lt.mpr hx1
  have hsin_ne : Real.sin (x / 2) ≠ 0 := by
    rcases lt_or_gt_of_ne hx_ne with hlt | hgt
    · have hp : 0 < Real.sin ((-x) / 2) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hx1.1, Real.pi_gt_three])
      rw [neg_div, Real.sin_neg] at hp; linarith
    · exact (Real.sin_pos_of_pos_of_lt_pi (by linarith)
        (by linarith [hx1.2, Real.pi_gt_three])).ne'
  obtain ⟨hint_P, hg_eq⟩ := (prop_3_1_repaired hc hα0 hα2.le).1 x hsin_ne
  -- Rewrite G_T(c, α, x) as (1 / (2π)) ∫_0^∞ ((e^{2t} - 1) / denom) t^{α-1} E_{α,α}(-c t^α) dt
  have hpos_rep : greenPeriodic c α x =
      (1 / (2 * Real.pi)) * ∫ t in Set.Ioi (0 : ℝ),
        ((Real.exp (2 * t) - 1) / (1 - 2 * Real.exp t * Real.cos x + Real.exp (2 * t))) *
          (t ^ (α - 1) * Real.mittagLeffler α α (-c * t ^ α)) := by
    rw [hg_eq, show 1 / (2 * Real.pi * c) = (1 / (2 * Real.pi)) * (1 / c) by ring, ← hml_val]
    have hcomb : (1 / (2 * Real.pi)) *
        (∫ t in Set.Ioi (0 : ℝ), t ^ (α - 1) * Real.mittagLeffler α α (-c * t ^ α)) +
        (1 / Real.pi) *
          (∫ t in Set.Ioi (0 : ℝ),
            poissonCosKernel x t * (t ^ (α - 1) * Real.mittagLeffler α α (-c * t ^ α))) =
        (1 / (2 * Real.pi)) *
          ∫ t in Set.Ioi (0 : ℝ),
            (1 + 2 * poissonCosKernel x t) *
              (t ^ (α - 1) * Real.mittagLeffler α α (-c * t ^ α)) := by
      have h2 := hint_P.const_mul 2
      have hsum := hml_int.add h2
      have hcongr : (∫ t in Set.Ioi (0 : ℝ),
          (1 + 2 * poissonCosKernel x t) *
            (t ^ (α - 1) * Real.mittagLeffler α α (-c * t ^ α))) =
          (∫ t in Set.Ioi (0 : ℝ), t ^ (α - 1) * Real.mittagLeffler α α (-c * t ^ α)) +
            2 * ∫ t in Set.Ioi (0 : ℝ),
              poissonCosKernel x t * (t ^ (α - 1) * Real.mittagLeffler α α (-c * t ^ α)) := by
        rw [← integral_const_mul, ← integral_add hml_int h2]
        exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by ring
      rw [hcongr]
      ring
    rw [hcomb]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    congr 1
    have hden_ne : 1 - 2 * Real.exp t * Real.cos x + Real.exp (2 * t) ≠ 0 :=
      (poissonDenom_pos x (mem_Ioi.mp ht)).ne'
    rw [poissonCosKernel_def]
    field_simp [hden_ne]
    ring
  -- Restrict to Set.Icc |x| 1 ⊆ Set.Ioi 0 and compare against (m_c / 20) * t⁻¹
  have hint_pos_full : IntegrableOn
      (fun t : ℝ ↦
        ((Real.exp (2 * t) - 1) / (1 - 2 * Real.exp t * Real.cos x + Real.exp (2 * t))) *
          (t ^ (α - 1) * Real.mittagLeffler α α (-c * t ^ α)))
      (Set.Ioi 0) := by
    refine (hml_int.add (hint_P.const_mul 2)).congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
    simp only [Pi.add_apply]
    have hden_ne : 1 - 2 * Real.exp t * Real.cos x + Real.exp (2 * t) ≠ 0 :=
      (poissonDenom_pos x (mem_Ioi.mp ht)).ne'
    rw [poissonCosKernel_def]
    field_simp [hden_ne]
    ring
  have hle_icc : (∫ t in Set.Icc |x| 1, (m_c / 20) * t⁻¹) ≤
      ∫ t in Set.Ioi (0 : ℝ),
        ((Real.exp (2 * t) - 1) / (1 - 2 * Real.exp t * Real.cos x + Real.exp (2 * t))) *
          (t ^ (α - 1) * Real.mittagLeffler α α (-c * t ^ α)) := by
    have hsub : Set.Icc |x| 1 ≤ᶠ[ae volume] Set.Ioi (0 : ℝ) :=
      Eventually.of_forall fun t ht ↦ lt_of_lt_of_le habs_pos ht.1
    have h1 : (∫ t in Set.Icc |x| 1,
        ((Real.exp (2 * t) - 1) / (1 - 2 * Real.exp t * Real.cos x + Real.exp (2 * t))) *
          (t ^ (α - 1) * Real.mittagLeffler α α (-c * t ^ α))) ≤
        ∫ t in Set.Ioi (0 : ℝ),
          ((Real.exp (2 * t) - 1) / (1 - 2 * Real.exp t * Real.cos x + Real.exp (2 * t))) *
            (t ^ (α - 1) * Real.mittagLeffler α α (-c * t ^ α)) :=
      setIntegral_mono_set hint_pos_full
        (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
            have ht0 : 0 < t := mem_Ioi.mp ht
            exact mul_nonneg
              (div_nonneg (sub_nonneg.mpr (Real.one_le_exp (by linarith)))
                (poissonDenom_pos x ht0).le)
              (hml_nn t ht0.le))
        hsub
    refine le_trans ?_ h1
    have hinv_cont : ContinuousOn (fun t : ℝ ↦ (m_c / 20) * t⁻¹) (Set.Icc |x| 1) :=
      continuousOn_const.mul (ContinuousOn.inv₀ continuousOn_id
        fun t ht ↦ (lt_of_lt_of_le habs_pos ht.1).ne')
    refine setIntegral_mono_on hinv_cont.integrableOn_Icc
      (hint_pos_full.mono_set fun t ht ↦ lt_of_lt_of_le habs_pos ht.1)
      measurableSet_Icc fun t ht ↦ ?_
    have ht_pos : 0 < t := lt_of_lt_of_le habs_pos ht.1
    -- Upper bound 1 - 2 e^t cos x + e^{2t} = (e^t - 1)^2 + 2 e^t (1 - cos x) ≤ 40 t^2 on [|x|, 1]
    have hexp_t_le4 : Real.exp t ≤ 4 := by
      -- e^t ≤ e^1, and 1 - t/2 ≥ 1/2 ⇒ e^t = 1 / e^{-t} ≤ ... simpler: for u ≤ 1, e^{-u} ≥ 1 - u?
      -- At u = 1/2: e^{-1/2} ≥ 1/2 ⇒ e^{1/2} ≤ 2 ⇒ e^1 = (e^{1/2})^2 ≤ 4!
      have he_half : (1 : ℝ) / 2 ≤ Real.exp (-(1 / 2)) := by
        linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
      have he_half_inv : Real.exp (1 / 2) ≤ 2 := by
        have hp : Real.exp (1 / 2) * Real.exp (-(1 / 2)) = 1 := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      have he1 : Real.exp 1 ≤ 4 := by
        have hsq : Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by
          rw [← Real.exp_add]; norm_num
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      exact (Real.exp_le_exp.mpr ht.2).trans he1
    have hexp_sub_le : Real.exp t - 1 ≤ 4 * t := by
      -- 1 - t ≤ e^{-t}, multiply by e^t ≤ 4: e^t - t e^t ≤ 1 ⇒ e^t - 1 ≤ t e^t ≤ 4 t!
      have h1 : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
      have hprod : Real.exp t * Real.exp (-t) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have h2 : Real.exp t * (1 - t) ≤ 1 := by nlinarith [Real.exp_pos t]
      nlinarith
    have h1_sub_cos_le : 1 - Real.cos x ≤ x ^ 2 := by
      have h1 : 1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 := by
        conv_lhs => rw [show x = 2 * (x / 2) by ring, Real.cos_two_mul']
        linear_combination -(Real.sin_sq_add_cos_sq (x / 2))
      have hsin_le : |Real.sin (x / 2)| ≤ |x / 2| := Real.abs_sin_le_abs
      have hsq : Real.sin (x / 2) ^ 2 ≤ (x / 2) ^ 2 := by
        rw [← sq_abs, ← sq_abs (x / 2)]
        exact pow_le_pow_left₀ (abs_nonneg _) hsin_le 2
      have hhalf_sq : (x / 2) ^ 2 = x ^ 2 / 4 := by ring
      linarith [sq_nonneg x]
    have hden_le : 1 - 2 * Real.exp t * Real.cos x + Real.exp (2 * t) ≤ 40 * t ^ 2 := by
      have he2 : Real.exp (2 * t) = Real.exp t ^ 2 := by
        rw [mul_comm, Real.exp_mul, Real.rpow_two]
      have hid : 1 - 2 * Real.exp t * Real.cos x + Real.exp (2 * t) =
          (Real.exp t - 1) ^ 2 + 2 * Real.exp t * (1 - Real.cos x) := by
        rw [he2]; ring
      have hx2_le_t2 : x ^ 2 ≤ t ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ habs_pos.le ht.1 2
      have hsq16 : (Real.exp t - 1) ^ 2 ≤ 16 * t ^ 2 := by
        have hnn : 0 ≤ Real.exp t - 1 := sub_nonneg.mpr (Real.one_le_exp ht_pos.le)
        nlinarith
      rw [hid]
      nlinarith [Real.exp_pos t, sub_nonneg.mpr (Real.cos_le_one x)]
    have he2t_ge : 2 * t ≤ Real.exp (2 * t) - 1 := by linarith [Real.add_one_le_exp (2 * t)]
    have hker_nn : 0 ≤
        (Real.exp (2 * t) - 1) / (1 - 2 * Real.exp t * Real.cos x + Real.exp (2 * t)) :=
      div_nonneg (by linarith) (poissonDenom_pos x ht_pos).le
    have hker_ge : (1 / (20 * t)) ≤
        (Real.exp (2 * t) - 1) / (1 - 2 * Real.exp t * Real.cos x + Real.exp (2 * t)) := by
      calc 1 / (20 * t)
          = (2 * t) / (40 * t ^ 2) := by field_simp [ht_pos.ne']; ring
        _ ≤ (Real.exp (2 * t) - 1) / (1 - 2 * Real.exp t * Real.cos x + Real.exp (2 * t)) :=
            div_le_div₀ (by linarith) he2t_ge (poissonDenom_pos x ht_pos) hden_le
    have hml_ge : m_c ≤ Real.mittagLeffler α α (-c * t ^ α) :=
      ht_m_min ⟨ht_pos.le, ht.2⟩
    have hrpow_ge1 : 1 ≤ t ^ (α - 1) := by
      have hexp_le0 : α - 1 ≤ 0 := by linarith
      simpa [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge ht_pos ht.2 hexp_le0
    calc (m_c / 20) * t⁻¹
        = (1 / (20 * t)) * (1 * m_c) := by field_simp [ht_pos.ne']
      _ ≤ ((Real.exp (2 * t) - 1) / (1 - 2 * Real.exp t * Real.cos x + Real.exp (2 * t))) *
            (t ^ (α - 1) * Real.mittagLeffler α α (-c * t ^ α)) :=
          mul_le_mul hker_ge
            (mul_le_mul hrpow_ge1 hml_ge hm_c_pos.le (Real.rpow_pos_of_pos ht_pos _).le)
            (by linarith) hker_nn
  -- Evaluate ∫_{|x|}^1 (m_c / 20) * t⁻¹ = (m_c / 20) * (-log |x|)
  have hint_log : (∫ t in Set.Icc |x| 1, (m_c / 20) * t⁻¹) = (m_c / 20) * (-Real.log |x|) := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le habs_lt1.le,
      intervalIntegral.integral_const_mul, integral_inv_of_pos habs_pos zero_lt_one,
      one_div, Real.log_inv]
  rw [hint_log] at hle_icc
  have hg_ge : (m_c / (40 * Real.pi)) * (-Real.log |x|) ≤ greenPeriodic c α x := by
    rw [hpos_rep]
    calc (m_c / (40 * Real.pi)) * (-Real.log |x|)
        = (1 / (2 * Real.pi)) * ((m_c / 20) * (-Real.log |x|)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hle_icc (by positivity)
  exact hxB.trans hg_ge

end Papers.arxiv_2101_02269
