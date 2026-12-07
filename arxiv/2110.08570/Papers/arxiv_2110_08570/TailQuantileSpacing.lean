module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Ocran, R. Minkah, K. Doku-Amponsah, "A
   Reduced-Bias Weighted least square estimation of the Extreme Value Index", arXiv:2110.08570
   (v1), https://arxiv.org/abs/2110.08570. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_08570.Estimator
public import Papers.arxiv_2110_08570.AsymptoticWeights
public import Papers.arxiv_2110_08570.PluginConsistency
public import PaperLib.Analysis.Asymptotics.SecondOrderVariation
public import PaperLib.Probability.Distributions.OrderStatistic.Density
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Probability.Cdf
import TauCeti.Probability.Quantile
import TauCeti.Probability.Distributions.Uniform.Basic
import TauCeti.Probability.Distributions.Exponential.Quantile
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Beta.Reflection
import TauCeti.Probability.Distributions.OrderStatistic.Basic

/-! # Tail Quantile Second-Order Variation, Rényi Spacings, and Approximation

This module bridges the Pareto-type tail model `(E2)`, tail quantile model `(E4)`, and second-order
slow variation condition `(E10)` of Ocran, Minkah, and Doku-Amponsah (`arXiv:2110.08570v2`) to
the weighted log-spacing representation of Beirlant et al. (2002) via Rényi's exponential spacing
representation, Abel summation, and uniform second-order remainder bounds under standard Lean
axioms.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2110_08570`:

- `hasSecondOrderRegularVariation_of_isParetoTypeTailQuantile_of_hasSecondOrderSlowVariation`:
  bridge from `(E4) + (E10)` to `Asymptotics.HasSecondOrderRegularVariation` with a Borel
  measurable auxiliary function $b_0 \sim b$.
- `exists_uniform_log_slowlyVarying_bound`:
  uniform bound $|\log(\ell_u(\lambda t) / \ell_u(t))| \le C |b(t)|$ over $\lambda \ge 1$ and
  $t \ge T$.
- `hasSecondOrderRegularVariation_reciprocalRightTailQuantile_of_isParetoTypeTail`:
  transfer from `(E2) + (E10)` on `cdf μ` to `(E4)` and second-order regular variation on
  `fun t ↦ μ.quantile (1 - 1 / t)` via `SecondOrderVariation.inv_of_sandwich`.
- `stdExpSpacing`, `hasLaw_stdExpSpacing`, `iIndepFun_stdExpSpacing`,
  `hasLaw_stdExpSpacing_coord`: exact i.i.d. $\mathrm{Exp}(1)$ Rényi spacings of the top
  $k + 1$ probability-integral-transformed order statistics.
- `ae_orderStatistic_eq_reciprocalRightTailQuantile_exp`:
  almost-sure quantile representation $X_{(m:n)} = U(\exp(Y_{(m:n)}))$ for i.i.d.
  continuous-CDF samples.
- `abs_abel_sum_wlsInterceptWeight_le`:
  uniform Abel summation bound for WLS intercept weights over $r \in [3\rho/2, \rho/2]$
  ($k \ge 8$).
- `tendsto_measureReal_abs_sqrt_mul_wlsEviEst_weightedLogSpacing_sub_exp`,
  `tendsto_measureReal_abs_sqrt_mul_wlsEviEst_weightedLogSpacing_sub_exp_of_slowVar`,
  `tendsto_sqrt_mul_div_iff_add_one`:
  in-probability convergence of the second-order remainder
  $\sqrt{k}(\hat{\gamma}_{wls}^+(\hat{\rho}_k)(Z) - \hat{\gamma}_{wls}^+(\hat{\rho}_k)(\gamma E))
  \to_p 0$ under `(E4) + (E10)`.

## Source correspondence

- `WLS-April9-2022.tex`, Section 1 (``--``, ``, ``) and
  Section 2.1 (``, ``).
-/

public section

open scoped BigOperators ENNReal NNReal Asymptotics
open MeasureTheory ProbabilityTheory TauCeti.Probability Real Set Filter Topology

namespace Papers.arxiv_2110_08570

/-! ### Analytic Second-Order Regular Variation Bridge and Uniform Bounds -/

private theorem hasSecondOrderRegularVariation_of_rpow_mul_of_hasSecondOrderSlowVariation
    {f ℓ b : ℝ → ℝ} {α ρ : ℝ} (hℓ : Asymptotics.IsSlowlyVarying ℓ)
    (hf_eq : ∀ x : ℝ, 1 < x → f x = x ^ α * ℓ x)
    (h2nd : HasSecondOrderSlowVariation ℓ b ρ) (hf_meas : Measurable f) :
    ∃ b₀ : ℝ → ℝ, Measurable b₀ ∧ b₀ ~[atTop] b ∧
      Asymptotics.HasSecondOrderRegularVariation f α ρ b₀ := by
  rw [hasSecondOrderSlowVariation_def] at h2nd
  rcases h2nd with ⟨hρ, hb_rv, hb_pos, hb_zero, h2nd_lim⟩
  let ℓ₀ : ℝ → ℝ := fun x ↦ if 1 < x then f x * x ^ (-α) else 1
  have hℓ₀_meas : Measurable ℓ₀ :=
    Measurable.ite measurableSet_Ioi (hf_meas.mul (measurable_id.pow_const (-α))) measurable_const
  have hℓ₀_eq : ∀ x : ℝ, 1 < x → ℓ₀ x = ℓ x := fun x hx ↦ by
    dsimp only [ℓ₀]; simp only [hx, ↓reduceIte]
    rw [hf_eq x hx, mul_assoc, mul_comm (ℓ x), ← mul_assoc,
      ← Real.rpow_add (zero_lt_one.trans hx), add_neg_cancel, Real.rpow_zero, one_mul]
  let b₀ : ℝ → ℝ := fun x ↦ Real.log (ℓ₀ (2 * x) / ℓ₀ x) / boxCoxKernel ρ 2
  have hb₀_meas : Measurable b₀ :=
    (Real.measurable_log.comp
      ((hℓ₀_meas.comp (measurable_const.mul measurable_id)).div hℓ₀_meas)).div_const _
  have hbox2_ne : boxCoxKernel ρ 2 ≠ 0 := by
    rw [boxCoxKernel_def]
    exact div_ne_zero (sub_ne_zero.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hρ).ne) hρ.ne
  have hb_ne : ∀ᶠ x in atTop, b x ≠ 0 :=
    (eventually_gt_atTop (1 : ℝ)).mono fun x hx ↦ (hb_pos x hx).ne'
  have hlog_div : ∀ lam : ℝ, 1 ≤ lam →
      Tendsto (fun t ↦ Real.log (ℓ (lam * t) / ℓ t) / b t) atTop
        (𝓝 (boxCoxKernel ρ lam)) := fun lam hlam ↦ by
    have hadd := (h2nd_lim lam hlam).add_const (boxCoxKernel ρ lam)
    rw [zero_add] at hadd
    refine hadd.congr' (hb_ne.mono fun t hbt ↦ ?_)
    field_simp [hbt]; ring
  have hb₀_eq : b₀ ~[atTop] b := by
    rw [Asymptotics.isEquivalent_iff_tendsto_one hb_ne]
    have hlim : Tendsto (fun x ↦ Real.log (ℓ (2 * x) / ℓ x) / b x / boxCoxKernel ρ 2)
        atTop (𝓝 1) := by
      have h := (hlog_div 2 (by norm_num)).div_const (boxCoxKernel ρ 2)
      rwa [div_self hbox2_ne] at h
    refine hlim.congr' ((eventually_gt_atTop (1 : ℝ)).mono fun x hx ↦ ?_)
    dsimp only [Pi.div_def, b₀]; rw [hℓ₀_eq (2 * x) (by linarith), hℓ₀_eq x hx]; ring
  have hf_pos : ∀ᶠ t in atTop, 0 < f t := by
    filter_upwards [eventually_gt_atTop (1 : ℝ), hℓ.eventually_pos] with t ht hℓt
    rw [hf_eq t ht]
    exact mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans ht) α) hℓt
  have hb_abs_rv : Asymptotics.IsRegularlyVarying (fun t ↦ |b t|) ρ :=
    hb_rv.congr ((eventually_gt_atTop (1 : ℝ)).mono fun t ht ↦ (abs_of_pos (hb_pos t ht)).symm)
  have hge1 : ∀ lam : ℝ, 1 ≤ lam →
      Tendsto (fun t ↦ (f (lam * t) / f t - lam ^ α) / b t) atTop
        (𝓝 (lam ^ α * ((lam ^ ρ - 1) / ρ))) := fun lam hlam ↦ by
    have hlam0 : 0 < lam := zero_lt_one.trans_le hlam
    have h_lam_t : Tendsto (fun t ↦ lam * t) atTop atTop := tendsto_id.const_mul_atTop hlam0
    have hlog_zero : Tendsto (fun t ↦ Real.log (ℓ (lam * t) / ℓ t)) atTop (𝓝 0) := by
      have hmul := (hlog_div lam hlam).mul hb_zero
      rw [mul_zero] at hmul
      exact hmul.congr' (hb_ne.mono fun _ hbt ↦ div_mul_cancel₀ _ hbt)
    have hds_lim : Tendsto (fun t ↦ dslope Real.exp 0 (Real.log (ℓ (lam * t) / ℓ t))) atTop
        (𝓝 1) := by
      rw [← show dslope Real.exp 0 0 = 1 by rw [dslope_same, Real.deriv_exp, Real.exp_zero]]
      exact (continuousAt_dslope_same.mpr Real.differentiableAt_exp).tendsto.comp hlog_zero
    have h_ell : Tendsto (fun t ↦ (ℓ (lam * t) / ℓ t - 1) / b t) atTop
        (𝓝 (boxCoxKernel ρ lam)) := by
      have hmul := hds_lim.mul (hlog_div lam hlam)
      rw [one_mul] at hmul
      refine hmul.congr' ?_
      filter_upwards [hℓ.eventually_pos, h_lam_t.eventually hℓ.eventually_pos] with t hℓt hℓlt
      set u : ℝ := Real.log (ℓ (lam * t) / ℓ t)
      have hratio : ℓ (lam * t) / ℓ t = Real.exp u := (Real.exp_log (div_pos hℓlt hℓt)).symm
      have hexp_sub : Real.exp u - 1 = u * dslope Real.exp 0 u := by
        simpa only [sub_zero, smul_eq_mul, Real.exp_zero] using (sub_smul_dslope Real.exp 0 u).symm
      rw [hratio, hexp_sub]; ring
    have h_scaled := h_ell.const_mul (lam ^ α)
    rw [boxCoxKernel_def] at h_scaled
    refine h_scaled.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ), hℓ.eventually_pos] with t ht hℓt
    have ht0 : 0 < t := zero_lt_one.trans ht
    rw [hf_eq (lam * t) (by nlinarith), hf_eq t ht, Real.mul_rpow hlam0.le ht0.le]
    field_simp [(Real.rpow_pos_of_pos ht0 α).ne', hℓt.ne']
  have h_all : ∀ x > 0,
      Tendsto (fun t ↦ (f (x * t) / f t - x ^ α) / b t) atTop
        (𝓝 (x ^ α * ((x ^ ρ - 1) / ρ))) := fun x hx ↦ by
    rcases le_or_gt 1 x with hx1 | hx1
    · exact hge1 x hx1
    · have hlam : 1 ≤ x⁻¹ := ((one_lt_inv₀ hx).mpr hx1).le
      have h_xt : Tendsto (fun t ↦ x * t) atTop atTop := tendsto_id.const_mul_atTop hx
      have h_f_lim : Tendsto (fun t ↦ f (x * t) / f t) atTop (𝓝 (x ^ α)) := by
        have h_ell := (hℓ.tendsto_div hx).const_mul (x ^ α)
        rw [mul_one] at h_ell
        refine h_ell.congr' ?_
        filter_upwards [eventually_gt_atTop (1 : ℝ), h_xt.eventually (eventually_gt_atTop (1 : ℝ)),
          hℓ.eventually_pos] with t ht hxt hℓt
        have ht0 : 0 < t := zero_lt_one.trans ht
        rw [hf_eq (x * t) hxt, hf_eq t ht, Real.mul_rpow hx.le ht0.le]
        field_simp [(Real.rpow_pos_of_pos ht0 α).ne', hℓt.ne']
      have h_prod :=
        ((h_f_lim.const_mul (-(x ^ α))).mul ((hge1 x⁻¹ hlam).comp h_xt)).mul (hb_rv.tendsto_div hx)
      have hlim_eq :
          -(x ^ α) * x ^ α * ((x⁻¹) ^ α * (((x⁻¹) ^ ρ - 1) / ρ)) * x ^ ρ =
            x ^ α * ((x ^ ρ - 1) / ρ) := by
        rw [Real.inv_rpow hx.le, Real.inv_rpow hx.le]
        field_simp [(Real.rpow_pos_of_pos hx α).ne', (Real.rpow_pos_of_pos hx ρ).ne', hρ.ne]
        ring
      rw [hlim_eq] at h_prod
      refine h_prod.congr' ?_
      filter_upwards [hf_pos, h_xt.eventually hf_pos, hb_ne, h_xt.eventually hb_ne]
        with t hft hfxt hbt hbxt
      dsimp only [Function.comp_apply]
      rw [show x⁻¹ * (x * t) = t by field_simp [hx.ne'], Real.inv_rpow hx.le]
      field_simp [hft.ne', hfxt.ne', hbt, hbxt, (Real.rpow_pos_of_pos hx α).ne']
      ring
  have h2nd_b : Asymptotics.HasSecondOrderRegularVariation f α ρ b :=
    Asymptotics.hasSecondOrderRegularVariation_iff.mpr ⟨hρ.ne, hf_pos, hb_ne, hb_abs_rv, h_all⟩
  exact ⟨b₀, hb₀_meas, hb₀_eq, h2nd_b.of_isEquivalent_aux hb₀_eq⟩

/-- **Second-order bridge `(E4) + (E10)`**: if $U(x) = x^\gamma \ell_u(x)$ for $x > 1$ with
$\gamma > 0$, $\ell_u$ satisfies second-order slow variation `(E10)` with auxiliary function $b$ and
index $\rho < 0$, and $U$ is Borel measurable, then there exists a Borel measurable auxiliary
function $b_0 \sim b$ such that $U$ satisfies `Asymptotics.HasSecondOrderRegularVariation U γ ρ b₀`.
-/
theorem hasSecondOrderRegularVariation_of_isParetoTypeTailQuantile_of_hasSecondOrderSlowVariation
    {U ℓ_u b : ℝ → ℝ} {γ ρ : ℝ} (hU : IsParetoTypeTailQuantile U γ ℓ_u)
    (h2nd : HasSecondOrderSlowVariation ℓ_u b ρ) (hU_meas : Measurable U) :
    ∃ b₀ : ℝ → ℝ, Measurable b₀ ∧ b₀ ~[atTop] b ∧
      Asymptotics.HasSecondOrderRegularVariation U γ ρ b₀ := by
  rw [isParetoTypeTailQuantile_def] at hU
  exact hasSecondOrderRegularVariation_of_rpow_mul_of_hasSecondOrderSlowVariation hU.2.1 hU.2.2
    h2nd hU_meas

/-- Uniform logarithmic second-order bound: under `(E4)` and second-order regular variation of $U$
with $\rho < 0$, there exist $C > 0$ and $T > 1$ such that $0 < U(t)$, $0 < \ell_u(t)$, and
$|\log(\ell_u(\lambda t) / \ell_u(t))| \le C |b(t)|$ uniformly over all $t \ge T$ and
$\lambda \ge 1$. -/
theorem exists_uniform_log_slowlyVarying_bound {U ℓ_u b : ℝ → ℝ} {γ ρ : ℝ}
    (hU : IsParetoTypeTailQuantile U γ ℓ_u)
    (h2nd : Asymptotics.HasSecondOrderRegularVariation U γ ρ b)
    (hρ : ρ < 0) (hU_meas : Measurable U) (hb_meas : Measurable b) :
    ∃ C > 0, ∃ T > 1, (∀ t ≥ T, 0 < U t ∧ 0 < ℓ_u t) ∧
      ∀ t ≥ T, ∀ lam ≥ 1, |Real.log (ℓ_u (lam * t) / ℓ_u t)| ≤ C * |b t| := by
  rw [isParetoTypeTailQuantile_def] at hU
  rcases hU with ⟨_, _, hU_eq⟩
  obtain ⟨b₀, hb₀_eq, _, hb₀_unif⟩ := h2nd.eventually_uniform_bound hρ hU_meas hb_meas
  obtain ⟨T₁, hT₁_pos, hT₁_prop, hT₁_bd⟩ := hb₀_unif 1 one_pos (-ρ / 2) (by linarith)
  have hb_ne := h2nd.eventually_ne_zero
  have hb₀_ratio : Tendsto (fun t ↦ b₀ t / b t) atTop (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one hb_ne).mp hb₀_eq
  have hb₀_le : ∀ᶠ t in atTop, |b₀ t| ≤ 2 * |b t| := by
    filter_upwards [hb_ne, hb₀_ratio.abs.eventually (gt_mem_nhds (by norm_num : |(1 : ℝ)| < 2))]
      with t hbt hlt
    rw [abs_div, div_lt_iff₀ (abs_pos.mpr hbt)] at hlt; exact hlt.le
  set K : ℝ := 1 + 1 / (-ρ)
  have hK : 0 < K := add_pos zero_lt_one (div_pos zero_lt_one (neg_pos.mpr hρ))
  have h2K_small : ∀ᶠ t in atTop, 2 * K * |b t| ≤ 1 / 2 := by
    have hlim : Tendsto (fun t ↦ 2 * K * |b t|) atTop (𝓝 0) := by
      simpa [Real.norm_eq_abs] using
        (tendsto_zero_iff_norm_tendsto_zero.mp (h2nd.tendsto_aux_nhds_zero hρ hb_meas)).const_mul
          (2 * K)
    exact hlim.eventually (Iic_mem_nhds (by norm_num))
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (hb₀_le.and h2K_small)
  refine ⟨4 * K, by positivity, max (max T₁ 2) T₀,
    lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) ((le_max_right T₁ 2).trans (le_max_left _ _)),
    fun t ht ↦ ?_, fun t ht lam hlam ↦ ?_⟩
  · have ht₁ : T₁ ≤ t := ((le_max_left T₁ 2).trans (le_max_left _ _)).trans ht
    have ht_gt1 : 1 < t :=
      lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2)
        (((le_max_right T₁ 2).trans (le_max_left _ _)).trans ht)
    have hUt : 0 < U t := (hT₁_prop t ht₁).1
    refine ⟨hUt, ?_⟩
    rw [hU_eq t ht_gt1] at hUt
    exact pos_of_mul_pos_right hUt (Real.rpow_pos_of_pos (zero_lt_one.trans ht_gt1) γ).le
  · have ht₁ : T₁ ≤ t := ((le_max_left T₁ 2).trans (le_max_left _ _)).trans ht
    have ht₀ : T₀ ≤ t := (le_max_right _ _).trans ht
    have ht_gt1 : 1 < t :=
      lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2)
        (((le_max_right T₁ 2).trans (le_max_left _ _)).trans ht)
    have ht0 : 0 < t := zero_lt_one.trans ht_gt1
    have hlam0 : 0 < lam := zero_lt_one.trans_le hlam
    have hlamγ : 0 < lam ^ γ := Real.rpow_pos_of_pos hlam0 γ
    have hbd := hT₁_bd t ht₁ lam (by nlinarith [hT₁_pos])
    have hU_rat : U (lam * t) / U t = lam ^ γ * (ℓ_u (lam * t) / ℓ_u t) := by
      rw [hU_eq (lam * t) (by nlinarith), hU_eq t ht_gt1, Real.mul_rpow hlam0.le ht0.le]
      field_simp [(Real.rpow_pos_of_pos ht0 γ).ne']
    rw [show (U (lam * t) / U t - lam ^ γ) / b₀ t - lam ^ γ * ((lam ^ ρ - 1) / ρ) =
        lam ^ γ * ((ℓ_u (lam * t) / ℓ_u t - 1) / b₀ t - (lam ^ ρ - 1) / ρ) by rw [hU_rat]; ring,
      abs_mul, abs_of_pos hlamγ] at hbd
    have hbd_div : |(ℓ_u (lam * t) / ℓ_u t - 1) / b₀ t - (lam ^ ρ - 1) / ρ| ≤ 1 := by
      have h1 := div_le_div_of_nonneg_right hbd hlamγ.le
      rw [mul_div_cancel_left₀ _ hlamγ.ne'] at h1
      refine h1.trans ?_
      have hmax_eq : max (lam ^ (-ρ / 2)) (lam ^ (-(-ρ / 2))) = lam ^ (-ρ / 2) :=
        max_eq_left (Real.rpow_le_rpow_of_exponent_le hlam (by linarith))
      rw [one_mul, hmax_eq, Real.rpow_add hlam0, mul_assoc, mul_div_cancel_left₀ _ hlamγ.ne',
        ← Real.rpow_add hlam0]
      exact Real.rpow_le_one_of_one_le_of_nonpos hlam (by linarith)
    have hbox_le : |(lam ^ ρ - 1) / ρ| ≤ 1 / (-ρ) := by
      have hlamρ_le : lam ^ ρ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hlam hρ.le
      rw [show (lam ^ ρ - 1) / ρ = (1 - lam ^ ρ) / (-ρ) by field_simp [hρ.ne]; ring,
        abs_of_nonneg (div_nonneg (sub_nonneg.mpr hlamρ_le) (neg_pos.mpr hρ).le)]
      exact div_le_div_of_nonneg_right (sub_le_self 1 (Real.rpow_nonneg hlam0.le ρ))
        (neg_pos.mpr hρ).le
    have htri : |(ℓ_u (lam * t) / ℓ_u t - 1) / b₀ t| ≤ K := by
      have hsub := abs_sub_abs_le_abs_sub ((ℓ_u (lam * t) / ℓ_u t - 1) / b₀ t) ((lam ^ ρ - 1) / ρ)
      dsimp [K]; linarith
    have hb_mul : |ℓ_u (lam * t) / ℓ_u t - 1| ≤ 2 * K * |b t| := by
      rw [abs_div, div_le_iff₀ (abs_pos.mpr (hT₁_prop t ht₁).2)] at htri
      exact htri.trans ((mul_le_mul_of_nonneg_left (hT₀ t ht₀).1 hK.le).trans_eq (by ring))
    set u : ℝ := ℓ_u (lam * t) / ℓ_u t
    have hu_ge : (1 : ℝ) / 2 ≤ u := by linarith [(abs_le.mp (hb_mul.trans (hT₀ t ht₀).2)).1]
    have hu_pos : 0 < u := lt_of_lt_of_le (by norm_num) hu_ge
    have hlog_u : |Real.log u| ≤ 2 * |u - 1| := by
      rcases le_or_gt 1 u with hge1 | hlt1
      · rw [abs_of_nonneg (Real.log_nonneg hge1), abs_of_nonneg (sub_nonneg.mpr hge1)]
        linarith [Real.log_le_sub_one_of_pos hu_pos]
      · rw [abs_of_nonpos (Real.log_nonpos hu_pos.le hlt1.le),
          abs_of_nonpos (sub_nonpos.mpr hlt1.le)]
        have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hu_pos)
        rw [Real.log_inv] at hinv
        have hinv_le : u⁻¹ - 1 ≤ 2 * (1 - u) := by
          rw [inv_eq_one_div, sub_le_iff_le_add, div_le_iff₀ hu_pos]; nlinarith
        linarith
    exact hlog_u.trans ((mul_le_mul_of_nonneg_left hb_mul zero_le_two).trans_eq (by ring))

private theorem hasSecondOrderRegularVariation_inv {f A : ℝ → ℝ} {α τ : ℝ}
    (h : Asymptotics.HasSecondOrderRegularVariation f α τ A) (hτ : τ < 0)
    (hA_meas : Measurable A) :
    Asymptotics.HasSecondOrderRegularVariation (fun x ↦ (f x)⁻¹) (-α) τ (fun x ↦ -A x) := by
  obtain ⟨hτ_ne, hf_pos, hA_ne, hA_rv, _⟩ := Asymptotics.hasSecondOrderRegularVariation_iff.mp h
  have hrv := h.isRegularlyVarying hτ hA_meas
  refine Asymptotics.hasSecondOrderRegularVariation_iff.mpr
    ⟨hτ_ne, hf_pos.mono fun _ ht ↦ inv_pos.mpr ht, hA_ne.mono fun _ ht ↦ neg_ne_zero.mpr ht,
      by simpa only [abs_neg] using hA_rv, fun x hx ↦ ?_⟩
  have h_xt : Tendsto (fun t ↦ x * t) atTop atTop := tendsto_id.const_mul_atTop hx
  have hxα_pos : 0 < x ^ α := Real.rpow_pos_of_pos hx α
  have hcomb := ((tendsto_const_nhds (x := x ^ (-α))).div (hrv.tendsto_div hx) hxα_pos.ne').mul
    (h.tendsto_sub_div hx)
  rw [show x ^ (-α) / x ^ α * (x ^ α * ((x ^ τ - 1) / τ)) =
      x ^ (-α) * ((x ^ τ - 1) / τ) by field_simp [hxα_pos.ne']] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [hf_pos, h_xt.eventually hf_pos, hA_ne] with t hft hfxt hAt
  have hmul_pow : x ^ (-α) * x ^ α = 1 := by
    rw [← Real.rpow_add hx, neg_add_cancel, Real.rpow_zero]
  dsimp only [Pi.div_def]; field_simp [hft.ne', hfxt.ne', hAt]
  rw [mul_sub, mul_left_comm (x ^ (-α)) (f t), hmul_pow, mul_one]
  ring

/-- **Transfer from `(E2) + (E10)` on the CDF to `(E4)` and second-order regular variation on the
tail quantile function**: if $\mu$ has continuous CDF $F = \mathrm{cdf}\,\mu$ satisfying `(E2)`
with index $\gamma > 0$ and slowly varying factor $\ell_F$ satisfying `(E10)` with auxiliary
function $b_F$ and index $\rho_F < 0$, then $U(t) = F^{\leftarrow}(1 - 1/t)$ satisfies `(E4)` and
`Asymptotics.HasSecondOrderRegularVariation U γ (γ * ρ_F) b_u` for a Borel measurable auxiliary
function $b_u \sim \gamma^2 b_F \circ U$. -/
theorem hasSecondOrderRegularVariation_reciprocalRightTailQuantile_of_isParetoTypeTail
    {μ : Measure ℝ} (hcont : Continuous (cdf μ))
    {γ ρ_F : ℝ} {ℓ_F b_F : ℝ → ℝ} (hF : IsParetoTypeTail (cdf μ) γ ℓ_F)
    (h2nd : HasSecondOrderSlowVariation ℓ_F b_F ρ_F) :
    ∃ b_u : ℝ → ℝ, Measurable b_u ∧
      b_u ~[atTop] (fun t ↦ γ ^ 2 * b_F (μ.quantile (1 - 1 / t))) ∧
      IsParetoTypeTailQuantile (fun t ↦ μ.quantile (1 - 1 / t)) γ
        (fun t ↦ μ.quantile (1 - 1 / t) * t ^ (-γ)) ∧
      Asymptotics.HasSecondOrderRegularVariation
        (fun t ↦ μ.quantile (1 - 1 / t)) γ (γ * ρ_F) b_u := by
  have h2nd' := h2nd
  rw [isParetoTypeTail_def] at hF; rcases hF with ⟨hγ, hℓ_sv, hF_eq⟩
  rw [hasSecondOrderSlowVariation_def] at h2nd; rcases h2nd with ⟨hρF, _, hbF_pos, _, _⟩
  have hc_lt_one : ∀ x : ℝ, cdf μ x < 1 := by
    obtain ⟨T, hT⟩ := eventually_atTop.mp hℓ_sv.eventually_pos
    intro x; set y : ℝ := max (max T x) 2
    have hy1 : 1 < y := lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (le_max_right _ _)
    have hsurv : 0 < 1 - cdf μ y := by
      rw [hF_eq y hy1]
      exact mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans hy1) _)
        (hT y ((le_max_left T x).trans (le_max_left _ _)))
    have hmono : cdf μ x ≤ cdf μ y := monotone_cdf μ ((le_max_right T x).trans (le_max_left _ _))
    linarith
  let W : ℝ → ℝ := fun x ↦ 1 - cdf μ x
  have hW_meas : Measurable W := measurable_const.sub (monotone_cdf μ).measurable
  obtain ⟨b_F0, hbF0_meas, hbF0_eq, hW_rv⟩ :=
    hasSecondOrderRegularVariation_of_rpow_mul_of_hasSecondOrderSlowVariation hℓ_sv hF_eq h2nd'
      hW_meas
  let V : ℝ → ℝ := fun x ↦ if cdf μ x < 1 then (1 - cdf μ x)⁻¹ else 0
  have hV_eq : V = fun x ↦ (W x)⁻¹ := funext fun x ↦ by
    dsimp [V, W]; simp only [hc_lt_one x, ↓reduceIte]
  have hV_meas : Measurable V := by rw [hV_eq]; exact hW_meas.inv
  have hV_rv : Asymptotics.HasSecondOrderRegularVariation V (γ⁻¹) ρ_F (fun x ↦ -b_F0 x) := by
    rw [hV_eq]; simpa only [neg_neg] using hasSecondOrderRegularVariation_inv hW_rv hρF hbF0_meas
  let U : ℝ → ℝ := fun t ↦ μ.quantile (1 - 1 / t)
  have hU_meas : Measurable U :=
    (Measure.measurable_quantile μ).comp (measurable_const.sub (measurable_const.div measurable_id))
  have hU_top : Tendsto U atTop atTop := by
    rw [tendsto_atTop_atTop]; intro M
    refine ⟨max 2 ((1 - cdf μ M)⁻¹ + 1), fun t ht ↦ ?_⟩
    have ht1 : 1 < t := lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) ((le_max_left _ _).trans ht)
    have hu0 : 0 < 1 - 1 / t := sub_pos.mpr ((div_lt_one (zero_lt_one.trans ht1)).mpr ht1)
    have hu1 : 1 - 1 / t < 1 := sub_lt_self 1 (one_div_pos.mpr (zero_lt_one.trans ht1))
    have ht_inv : (1 - cdf μ M)⁻¹ < t := by
      linarith [(le_max_right (2 : ℝ) ((1 - cdf μ M)⁻¹ + 1)).trans ht]
    have h1t : 1 / t < 1 - cdf μ M := (div_lt_iff₀ (zero_lt_one.trans ht1)).mpr (by
      have hm := mul_lt_mul_of_pos_left ht_inv (sub_pos.mpr (hc_lt_one M))
      rwa [mul_inv_cancel₀ (sub_pos.mpr (hc_lt_one M)).ne'] at hm)
    exact le_of_lt (not_le.mp fun hle ↦ by linarith [(Measure.quantile_le_iff μ hu0 hu1).mp hle])
  let S : ℝ → ℝ := fun t ↦ (U t)⁻¹
  have hS_pos : ∀ᶠ t in atTop, 0 < S t := (hU_top.eventually_gt_atTop 0).mono fun _ ↦ inv_pos.mpr
  have hsand : ∀ᶠ t in atTop,
      V (1 / S t) ≤ t ∧ t ≤ V ((1 / S t) * (1 + (-b_F0 (1 / S t)) ^ 2)) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ), hU_top.eventually_gt_atTop 0] with t ht1 _
    have h1S : 1 / S t = U t := by dsimp only [S]; rw [one_div, inv_inv]
    have hu0 : 0 < 1 - 1 / t := sub_pos.mpr ((div_lt_one (zero_lt_one.trans ht1)).mpr ht1)
    have hu1 : 1 - 1 / t < 1 := sub_lt_self 1 (one_div_pos.mpr (zero_lt_one.trans ht1))
    have hV_U : V (U t) = t := by
      dsimp only [V]; simp only [hc_lt_one (U t), ↓reduceIte]
      rw [Measure.cdf_quantile μ hcont hu0 hu1]; field_simp [(zero_lt_one.trans ht1).ne']; ring
    have hV_mono : V (U t) ≤ V (U t * (1 + (-b_F0 (U t)) ^ 2)) := by
      dsimp only [V]
      simp only [hc_lt_one (U t), hc_lt_one (U t * (1 + (-b_F0 (U t)) ^ 2)), ↓reduceIte]
      exact inv_anti₀ (sub_pos.mpr (hc_lt_one _))
        (by linarith [monotone_cdf μ (by nlinarith [sq_nonneg (-b_F0 (U t))] :
          U t ≤ U t * (1 + (-b_F0 (U t)) ^ 2))])
    rw [hV_U] at hV_mono; rw [h1S, hV_U]; exact ⟨le_rfl, hV_mono⟩
  have hS_rv := hV_rv.inv_of_sandwich (inv_pos.mpr hγ) hρF hV_meas hbF0_meas.neg hS_pos
    (tendsto_inv_atTop_zero.comp hU_top) hsand
  have hS_rv' : Asymptotics.HasSecondOrderRegularVariation S (-γ) (γ * ρ_F)
      (fun x ↦ -b_F0 (1 / S x) / (γ⁻¹) ^ 2) := by
    rwa [show -1 / γ⁻¹ = -γ by field_simp [hγ.ne'],
      show ρ_F / γ⁻¹ = γ * ρ_F by field_simp [hγ.ne']] at hS_rv
  have hAS_meas : Measurable (fun x ↦ -b_F0 (1 / S x) / (γ⁻¹) ^ 2) :=
    ((hbF0_meas.comp (measurable_const.div hU_meas.inv)).neg).div_const _
  have hU_rv0 := hasSecondOrderRegularVariation_inv hS_rv' (mul_neg_of_pos_of_neg hγ hρF) hAS_meas
  rw [show (fun x ↦ (S x)⁻¹) = U from funext fun x ↦ inv_inv (U x), neg_neg] at hU_rv0
  let b_u : ℝ → ℝ := fun t ↦ γ ^ 2 * b_F0 (U t)
  have hb_u_meas : Measurable b_u := measurable_const.mul (hbF0_meas.comp hU_meas)
  have hb_u_eq_aux : b_u ~[atTop] (fun x ↦ -(-b_F0 (1 / S x) / (γ⁻¹) ^ 2)) := by
    refine Filter.EventuallyEq.isEquivalent (Eventually.of_forall fun t ↦ ?_)
    dsimp only [b_u, S]; rw [one_div, inv_inv, neg_div, neg_neg]; field_simp [hγ.ne']
  have hU_rv : Asymptotics.HasSecondOrderRegularVariation U γ (γ * ρ_F) b_u :=
    hU_rv0.of_isEquivalent_aux hb_u_eq_aux
  have hbF_ne : ∀ᶠ x in atTop, b_F x ≠ 0 :=
    (eventually_gt_atTop (1 : ℝ)).mono fun x hx ↦ (hbF_pos x hx).ne'
  have hb_u_eq_bF : b_u ~[atTop] (fun t ↦ γ ^ 2 * b_F (U t)) := by
    have hbF0_ratio : Tendsto (fun x ↦ b_F0 x / b_F x) atTop (𝓝 1) :=
      (Asymptotics.isEquivalent_iff_tendsto_one hbF_ne).mp hbF0_eq
    have hcomp_ne : ∀ᶠ t in atTop, γ ^ 2 * b_F (U t) ≠ 0 :=
      (hU_top.eventually hbF_ne).mono fun _ ht ↦ mul_ne_zero (pow_ne_zero 2 hγ.ne') ht
    rw [Asymptotics.isEquivalent_iff_tendsto_one hcomp_ne]
    refine (hbF0_ratio.comp hU_top).congr' ((hU_top.eventually hbF_ne).mono fun t ht ↦ ?_)
    dsimp only [Pi.div_def, b_u, Function.comp_apply]; field_simp [hγ.ne', ht]
  have hU_1st : IsParetoTypeTailQuantile U γ (fun t ↦ U t * t ^ (-γ)) := by
    rw [isParetoTypeTailQuantile_def]
    refine ⟨hγ, ?_, fun t ht ↦ ?_⟩
    · simpa only [mul_comm] using Asymptotics.isRegularlyVarying_iff_isSlowlyVarying_rpow_neg_mul.mp
        (hU_rv.isRegularlyVarying (mul_neg_of_pos_of_neg hγ hρF) hb_u_meas)
    · rw [mul_comm (U t), ← mul_assoc, ← Real.rpow_add (zero_lt_one.trans ht), add_neg_cancel,
        Real.rpow_zero, one_mul]
  exact ⟨b_u, hb_u_meas, hb_u_eq_bF, hU_1st, hU_rv⟩

private theorem eventually_k_lt_n {k : ℕ → ℕ} (hk_top : Tendsto k atTop atTop)
    (hkn_zero : Tendsto (fun n ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop, 0 < k n ∧ k n < n := by
  filter_upwards [hk_top.eventually_ge_atTop 1, eventually_ge_atTop (1 : ℕ),
    hkn_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hk1 hn1 hdiv
  have hkn_lt : (k n : ℝ) / (n : ℝ) < 1 := by linarith
  rw [div_lt_one (Nat.cast_pos.mpr hn1)] at hkn_lt
  exact ⟨hk1, Nat.cast_lt.mp hkn_lt⟩

private theorem tendsto_div_atTop_of_kn_zero {k : ℕ → ℕ} (hk_top : Tendsto k atTop atTop)
    (hkn_zero : Tendsto (fun n ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) / (k n : ℝ)) atTop atTop := by
  have hinv : Tendsto (fun n : ℕ ↦ ((k n : ℝ) / (n : ℝ))⁻¹) atTop atTop := by
    refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      hkn_zero ((eventually_k_lt_n hk_top hkn_zero).mono fun n hn ↦
        div_pos (Nat.cast_pos.mpr hn.1) (Nat.cast_pos.mpr (hn.1.trans hn.2))))
  exact hinv.congr' (Eventually.of_forall fun n ↦ inv_div _ _)

private theorem tendsto_sqrt_mul_iff_of_le_two_abs {k : ℕ → ℕ} {u v : ℕ → ℝ}
    (hbd : ∀ᶠ n in atTop, |u n| ≤ 2 * |v n| ∧ |v n| ≤ 2 * |u n|) :
    Tendsto (fun n ↦ √(k n : ℝ) * u n) atTop (𝓝 0) ↔
      Tendsto (fun n ↦ √(k n : ℝ) * v n) atTop (𝓝 0) := by
  constructor <;> intro h <;> rw [tendsto_zero_iff_norm_tendsto_zero] at h ⊢ <;>
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa only [mul_zero] using h.const_mul 2) <;>
    filter_upwards [hbd] with n hn <;> simp only [Real.norm_eq_abs, abs_mul]
  · calc
      |√(k n : ℝ)| * |v n| ≤ |√(k n : ℝ)| * (2 * |u n|) :=
        mul_le_mul_of_nonneg_left hn.2 (abs_nonneg _)
      _ = 2 * (|√(k n : ℝ)| * |u n|) := by ring
  · calc
      |√(k n : ℝ)| * |u n| ≤ |√(k n : ℝ)| * (2 * |v n|) :=
        mul_le_mul_of_nonneg_left hn.1 (abs_nonneg _)
      _ = 2 * (|√(k n : ℝ)| * |v n|) := by ring

private theorem tendsto_sqrt_mul_congr_of_isEquivalent {b₀ b : ℝ → ℝ}
    (hb_ne : ∀ᶠ x in atTop, b x ≠ 0) (hb₀_eq : b₀ ~[atTop] b)
    {k : ℕ → ℕ} {r : ℕ → ℝ} (hr_top : Tendsto r atTop atTop) :
    Tendsto (fun n ↦ √(k n : ℝ) * b₀ (r n)) atTop (𝓝 0) ↔
      Tendsto (fun n ↦ √(k n : ℝ) * b (r n)) atTop (𝓝 0) := by
  have hb₀_ratio : Tendsto (fun x ↦ b₀ x / b x) atTop (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one hb_ne).mp hb₀_eq
  have hb₀_abs : Tendsto (fun x ↦ |b₀ x / b x|) atTop (𝓝 1) := by
    simpa only [abs_one] using hb₀_ratio.abs
  have hbd : ∀ᶠ x in atTop, |b₀ x| ≤ 2 * |b x| ∧ |b x| ≤ 2 * |b₀ x| := by
    filter_upwards [hb_ne, hb₀_abs.eventually (Ioo_mem_nhds (by norm_num : (1 : ℝ) / 2 < 1)
      (by norm_num : (1 : ℝ) < 2))] with x hbx hrat
    rw [abs_div, lt_div_iff₀ (abs_pos.mpr hbx), div_lt_iff₀ (abs_pos.mpr hbx)] at hrat
    exact ⟨hrat.2.le, by linarith [hrat.1]⟩
  exact tendsto_sqrt_mul_iff_of_le_two_abs (hr_top.eventually hbd)

/-- Equivalence of the two second-order bias rate conditions $\sqrt{k_n} b((n+1)/(k_n+1)) \to 0$
and $\sqrt{k_n} b(n/k_n) \to 0$ when $k_n \to \infty$, $k_n / n \to 0$, and $|b|$ is Borel
measurable and regularly varying. -/
theorem tendsto_sqrt_mul_div_iff_add_one {b : ℝ → ℝ} {ρ : ℝ}
    (hb_rv : Asymptotics.IsRegularlyVarying (fun x ↦ |b x|) ρ) (hb_meas : Measurable b)
    {k : ℕ → ℕ} (hk_top : Tendsto k atTop atTop)
    (hkn_zero : Tendsto (fun n ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ √(k n : ℝ) * b (((n : ℝ) + 1) / ((k n : ℝ) + 1))) atTop (𝓝 0) ↔
      Tendsto (fun n ↦ √(k n : ℝ) * b ((n : ℝ) / (k n : ℝ))) atTop (𝓝 0) := by
  have hk_pos : ∀ᶠ n : ℕ in atTop, 0 < k n :=
    (hk_top.eventually_ge_atTop 1).mono fun _ ↦ Nat.succ_le_iff.mp
  have hn_pos : ∀ᶠ n : ℕ in atTop, 0 < n :=
    (eventually_ge_atTop (1 : ℕ)).mono fun _ ↦ Nat.succ_le_iff.mp
  have hr_top := tendsto_div_atTop_of_kn_zero hk_top hkn_zero
  let c : ℕ → ℝ := fun n ↦ (((n : ℝ) + 1) / ((k n : ℝ) + 1)) / ((n : ℝ) / (k n : ℝ))
  have hc_lim : Tendsto c atTop (𝓝 1) := by
    have hn_rat : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 1) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_atTop_nhds_zero_nat
      rw [add_zero] at h
      exact h.congr' (hn_pos.mono fun n hn ↦ by field_simp [(Nat.cast_pos.mpr hn).ne'])
    have hk_rat : Tendsto (fun n : ℕ ↦ ((k n : ℝ) + 1) / (k n : ℝ)) atTop (𝓝 1) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ))).add
        (tendsto_one_div_atTop_nhds_zero_nat.comp hk_top)
      rw [add_zero] at h
      exact h.congr' (hk_pos.mono fun n hk ↦ by
        dsimp only [Function.comp_apply]; field_simp [(Nat.cast_pos.mpr hk).ne'])
    have hdiv := hn_rat.div hk_rat one_ne_zero
    rw [div_one] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [hk_pos, hn_pos] with n hk hn
    dsimp only [c, Pi.div_def]; field_simp [(Nat.cast_pos.mpr hk).ne', (Nat.cast_pos.mpr hn).ne']
  have hunif := hb_rv.tendstoUniformlyOn_div (continuous_abs.measurable.comp hb_meas)
    (by norm_num : (0 : ℝ) < 1 / 2) (b := 2)
  have h_ratio_lim : Tendsto (fun n : ℕ ↦ |b (c n * ((n : ℝ) / (k n : ℝ)))| /
      |b ((n : ℝ) / (k n : ℝ))|) atTop (𝓝 1) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨η, hη, hη_ball⟩ := Metric.continuousAt_iff.mp
      (Real.continuousAt_rpow_const 1 ρ (Or.inl one_ne_zero)) (δ / 2) (half_pos hδ)
    obtain ⟨T, hT⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hunif (δ / 2)
      (half_pos hδ))
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((hr_top.eventually_ge_atTop T).and
      ((hc_lim.eventually (Icc_mem_nhds (by norm_num : (1 : ℝ) / 2 < 1)
        (by norm_num : (1 : ℝ) < 2))).and (hc_lim.eventually (Metric.ball_mem_nhds 1 hη))))
    refine ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨hrT, hcm, hcb⟩ := hN n hn
    have hd1 := hT ((n : ℝ) / (k n : ℝ)) hrT (c n) hcm
    have hd2 := hη_ball (Metric.mem_ball.mp hcb)
    rw [Real.one_rpow] at hd2; rw [dist_comm] at hd1
    exact (dist_triangle _ ((c n) ^ ρ) _).trans_lt (by linarith)
  refine tendsto_sqrt_mul_iff_of_le_two_abs ?_
  filter_upwards [hk_pos, hn_pos, hr_top.eventually hb_rv.eventually_pos,
    h_ratio_lim.eventually (Ioo_mem_nhds (by norm_num : (1 : ℝ) / 2 < 1)
      (by norm_num : (1 : ℝ) < 2))] with n hk hn hbr hrat
  have hmul_c : c n * ((n : ℝ) / (k n : ℝ)) = ((n : ℝ) + 1) / ((k n : ℝ) + 1) := by
    dsimp only [c]; field_simp [(Nat.cast_pos.mpr hk).ne', (Nat.cast_pos.mpr hn).ne']
  rw [hmul_c, lt_div_iff₀ hbr, div_lt_iff₀ hbr] at hrat
  exact ⟨hrat.2.le, by linarith [hrat.1]⟩

/-- Equivalence of $\sqrt{k_n} b((n+1)/(k_n+1)) \to 0$ and $\sqrt{k_n} b(n/k_n) \to 0$ under
`(E4) + (E10)` (without needing a separate `Measurable b` assumption). -/
theorem tendsto_sqrt_mul_div_iff_add_one_of_slowVar {U ℓ_u b : ℝ → ℝ} {γ ρ : ℝ}
    (hU : IsParetoTypeTailQuantile U γ ℓ_u) (h2nd : HasSecondOrderSlowVariation ℓ_u b ρ)
    (hU_meas : Measurable U) {k : ℕ → ℕ} (hk_top : Tendsto k atTop atTop)
    (hkn_zero : Tendsto (fun n ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ √(k n : ℝ) * b (((n : ℝ) + 1) / ((k n : ℝ) + 1))) atTop (𝓝 0) ↔
      Tendsto (fun n ↦ √(k n : ℝ) * b ((n : ℝ) / (k n : ℝ))) atTop (𝓝 0) := by
  obtain ⟨b₀, hb₀_meas, hb₀_eq, h2nd₀⟩ :=
    hasSecondOrderRegularVariation_of_isParetoTypeTailQuantile_of_hasSecondOrderSlowVariation
      hU h2nd hU_meas
  rcases (hasSecondOrderSlowVariation_def _ _ _).mp h2nd with ⟨_, _, hb_pos, _, _⟩
  have hb_ne : ∀ᶠ x in atTop, b x ≠ 0 :=
    (eventually_gt_atTop (1 : ℝ)).mono fun x hx ↦ (hb_pos x hx).ne'
  have hr_top := tendsto_div_atTop_of_kn_zero hk_top hkn_zero
  have hr1_top : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / ((k n : ℝ) + 1)) atTop atTop := by
    have hhalf : ∀ᶠ n : ℕ in atTop,
        ((n : ℝ) / (k n : ℝ)) / 2 ≤ ((n : ℝ) + 1) / ((k n : ℝ) + 1) := by
      filter_upwards [eventually_k_lt_n hk_top hkn_zero] with n hn
      have hk_ge1 : (1 : ℝ) ≤ (k n : ℝ) := Nat.one_le_cast.mpr hn.1
      rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    exact tendsto_atTop_mono' atTop hhalf (hr_top.atTop_div_const zero_lt_two)
  have hb₀_rv := (Asymptotics.hasSecondOrderRegularVariation_iff.mp h2nd₀).2.2.2.1
  exact (tendsto_sqrt_mul_congr_of_isEquivalent hb_ne hb₀_eq hr1_top).symm.trans
    ((tendsto_sqrt_mul_div_iff_add_one hb₀_rv hb₀_meas hk_top hkn_zero).trans
      (tendsto_sqrt_mul_congr_of_isEquivalent hb_ne hb₀_eq hr_top))

/-! ### Rényi Exponential Spacings and Quantile Representation on $(\Omega, \mathbb{P})$ -/

/-- Normalized exponential spacing
$E_{j+1} = (j + 1)\bigl(-\log(1 - F(X_{n-j,n})) - (-\log(1 - F(X_{n-j-1,n})))\bigr)$
associated with the top $k + 1$ order statistics of a sample $X : \mathbb{N} \to \Omega \to
\mathbb{R}$, guarded by `0` when `¬ k < n`. -/
@[expose] noncomputable def stdExpSpacing {Ω : Type*} (X : ℕ → Ω → ℝ) (F : ℝ → ℝ) (n k : ℕ)
    (j : Fin k) (ω : Ω) : ℝ :=
  if hk : k < n then
    ((j : ℝ) + 1) *
      (-Real.log (1 - F (TauCeti.orderStatistic ⟨n - (j : ℕ) - 1, by have := j.isLt; omega⟩
          (fun i : Fin n ↦ X (i : ℕ) ω))) -
       (-Real.log (1 - F (TauCeti.orderStatistic ⟨n - (j : ℕ) - 2, by have := j.isLt; omega⟩
          (fun i : Fin n ↦ X (i : ℕ) ω)))))
  else 0

theorem stdExpSpacing_def {Ω : Type*} (X : ℕ → Ω → ℝ) (F : ℝ → ℝ) (n k : ℕ) :
    stdExpSpacing X F n k = fun (j : Fin k) (ω : Ω) ↦
      if hk : k < n then
        ((j : ℝ) + 1) *
          (-Real.log (1 - F (TauCeti.orderStatistic ⟨n - (j : ℕ) - 1, by have := j.isLt; omega⟩
              (fun i : Fin n ↦ X (i : ℕ) ω))) -
           (-Real.log (1 - F (TauCeti.orderStatistic ⟨n - (j : ℕ) - 2, by have := j.isLt; omega⟩
              (fun i : Fin n ↦ X (i : ℕ) ω)))))
      else 0 :=
  rfl

@[simp, grind =]
theorem stdExpSpacing_apply {Ω : Type*} (X : ℕ → Ω → ℝ) (F : ℝ → ℝ) (n k : ℕ) (j : Fin k)
    (ω : Ω) :
    stdExpSpacing X F n k j ω =
      if hk : k < n then
        ((j : ℝ) + 1) *
          (-Real.log (1 - F (TauCeti.orderStatistic ⟨n - (j : ℕ) - 1, by have := j.isLt; omega⟩
              (fun i : Fin n ↦ X (i : ℕ) ω))) -
           (-Real.log (1 - F (TauCeti.orderStatistic ⟨n - (j : ℕ) - 2, by have := j.isLt; omega⟩
              (fun i : Fin n ↦ X (i : ℕ) ω)))))
      else 0 :=
  rfl

/-- Measurability of `stdExpSpacing X F n k j` when `X` and `F` are measurable. -/
@[fun_prop]
theorem measurable_stdExpSpacing {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    (hX : ∀ j, Measurable (X j)) {F : ℝ → ℝ} (hF : Measurable F) (n k : ℕ) (j : Fin k) :
    Measurable (stdExpSpacing X F n k j) := by
  rw [stdExpSpacing_def]
  by_cases hk : k < n <;> simp only [hk, ↓reduceDIte]
  · refine measurable_const.mul ((Real.measurable_log.comp (measurable_const.sub
      (hF.comp ((TauCeti.measurable_orderStatistic _).comp
        (measurable_pi_iff.mpr fun i ↦ hX (i : ℕ)))))).neg.sub
      (Real.measurable_log.comp (measurable_const.sub
        (hF.comp ((TauCeti.measurable_orderStatistic _).comp
          (measurable_pi_iff.mpr fun i ↦ hX (i : ℕ)))))).neg)
  · exact measurable_const

private theorem map_neg_log_one_sub_uniformMeasure :
    (uniformMeasure 0 1).map (fun u ↦ -Real.log (1 - u)) = expMeasure 1 := by
  have hU_eq : uniformMeasure 0 1 = volume.restrict (Ioo (0 : ℝ) 1) := by
    rw [uniformMeasure_eq_smul, sub_zero, ENNReal.ofReal_one, inv_one, one_smul]
    exact Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm
  have h_ae : (fun u : ℝ ↦ -Real.log (1 - u)) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      (expMeasure 1).quantile :=
    (ae_restrict_mem measurableSet_Ioo).mono fun u hu ↦ by rw [quantile_expMeasure one_pos hu,
      div_one]
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  rw [hU_eq, Measure.map_congr h_ae, Measure.map_quantile_volume_Ioo]

private theorem hasLaw_cdf_uniformMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hident : ∀ j, IdentDistrib (X j) (X 0) P P)
    (hmeas : ∀ j, Measurable (X j)) (hcont : Continuous (cdf (P.map (X 0)))) (j : ℕ) :
    HasLaw (fun ω ↦ cdf (P.map (X 0)) (X j ω)) (uniformMeasure 0 1) P := by
  let μ : Measure ℝ := P.map (X 0)
  let _ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (hmeas 0).aemeasurable).mpr inferInstance
  let _ : NullSingletonClass μ :=
    ⟨fun x ↦ (Measure.continuousAt_cdf_iff μ x).mp hcont.continuousAt⟩
  have hmap_cdf : μ.map (cdf μ) = uniformMeasure 0 1 := by
    rw [Measure.cdf_map_eq_volume_restrict μ, uniformMeasure_eq_smul, sub_zero,
      ENNReal.ofReal_one, inv_one, one_smul]
    exact Measure.restrict_congr_set Ioc_ae_eq_Icc.symm
  have hX_law := hasLaw_map (hmeas j).aemeasurable (P := P)
  rw [(hident j).map_eq] at hX_law
  have hcdf_law := hasLaw_map (monotone_cdf μ).measurable.aemeasurable (P := μ)
  rw [hmap_cdf] at hcdf_law
  exact hcdf_law.comp hX_law

private theorem ae_cdf_mem_Ioo {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hcont : Continuous (cdf μ)) : ∀ᵐ x ∂μ, 0 < cdf μ x ∧ cdf μ x < 1 := by
  let _ : NullSingletonClass μ :=
    ⟨fun x ↦ (Measure.continuousAt_cdf_iff μ x).mp hcont.continuousAt⟩
  have hnull : ∀ c : ℝ, μ (cdf μ ⁻¹' {c}) = 0 := fun c ↦ by
    rw [← Measure.map_apply (monotone_cdf μ).measurable (measurableSet_singleton c),
      Measure.cdf_map_eq_volume_restrict μ, Measure.restrict_apply (measurableSet_singleton c)]
    exact measure_mono_null Set.inter_subset_left (measure_singleton c)
  have hae_pos : ∀ᵐ x ∂μ, 0 < cdf μ x := ae_iff.mpr (measure_mono_null (fun x hx ↦
    Set.mem_preimage.mpr (Set.mem_singleton_iff.mpr
      (le_antisymm (not_lt.mp hx) (cdf_nonneg μ x)))) (hnull 0))
  have hae_lt1 : ∀ᵐ x ∂μ, cdf μ x < 1 := ae_iff.mpr (measure_mono_null (fun x hx ↦
    Set.mem_preimage.mpr (Set.mem_singleton_iff.mpr
      (le_antisymm (cdf_le_one μ x) (not_lt.mp hx)))) (hnull 1))
  exact hae_pos.and hae_lt1

/-- **Joint Rényi spacing law**: for i.i.d. real random variables `X` with continuous common CDF
`F₀ = cdf (P.map (X 0))` and `k < n`, the `k` normalized spacings `stdExpSpacing X F₀ n k` have
the joint law of `k` i.i.d. `expMeasure 1` random variables. -/
theorem hasLaw_stdExpSpacing {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) (hmeas : ∀ j, Measurable (X j))
    (hcont : Continuous (cdf (P.map (X 0)))) {n k : ℕ} (hkn : k < n) :
    HasLaw (fun ω j ↦ stdExpSpacing X (cdf (P.map (X 0))) n k j ω)
      (Measure.pi fun _ : Fin k ↦ expMeasure 1) P := by
  let μ : Measure ℝ := P.map (X 0)
  let _ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (hmeas 0).aemeasurable).mpr inferInstance
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  let Y : ℕ → Ω → ℝ := fun i ω ↦ -Real.log (1 - cdf μ (X i ω))
  have hY_law : ∀ i : ℕ, HasLaw (Y i) (expMeasure 1) P := fun i ↦ by
    have hlog_law : HasLaw (fun u : ℝ ↦ -Real.log (1 - u)) (expMeasure 1)
        (uniformMeasure 0 1) := by
      rw [← map_neg_log_one_sub_uniformMeasure]
      exact hasLaw_map
        (Real.measurable_log.comp (measurable_const.sub measurable_id)).neg.aemeasurable
    exact hlog_law.comp (hasLaw_cdf_uniformMeasure hident hmeas hcont i)
  have hY_indep : iIndepFun (fun (i : Fin n) ω ↦ Y (i : ℕ) ω) P :=
    (hindep.comp (fun _ x ↦ -Real.log (1 - cdf μ x))
      fun _ ↦ (Real.measurable_log.comp (measurable_const.sub
        (monotone_cdf μ).measurable)).neg).precomp Fin.val_injective
  have hY_pi : HasLaw (fun ω (i : Fin n) ↦ Y (i : ℕ) ω)
      (Measure.pi fun _ : Fin n ↦ expMeasure 1) P :=
    hY_indep.hasLaw_pi fun i ↦ hY_law (i : ℕ)
  have h_ord_law :
      HasLaw (fun ω (m : Fin n) ↦ TauCeti.orderStatistic m (fun i : Fin n ↦ Y (i : ℕ) ω))
        ((Measure.pi fun _ : Fin n ↦ expMeasure 1).map (renyiSpacingMap n)) P := by
    have h_law := (hasLaw_map (measurable_pi_iff.mpr fun m ↦
      TauCeti.measurable_orderStatistic m).aemeasurable
        (P := Measure.pi fun _ : Fin n ↦ expMeasure 1)).comp hY_pi
    rwa [map_orderStatistics_pi_expMeasure_eq_renyiSpacingMap one_pos] at h_law
  let G : (Fin n → ℝ) → (Fin k → ℝ) := fun v j ↦
    ((j : ℝ) + 1) * (v ⟨n - (j : ℕ) - 1, by have := j.isLt; omega⟩ -
      v ⟨n - (j : ℕ) - 2, by have := j.isLt; omega⟩)
  have hG_meas : Measurable G := measurable_pi_iff.mpr fun j ↦ by dsimp only [G]; fun_prop
  let ι : Fin k → Fin n := fun j ↦ ⟨n - (j : ℕ) - 1, by have := j.isLt; omega⟩
  have hι_inj : Function.Injective ι := fun j₁ j₂ heq ↦ by
    ext; have := congrArg Fin.val heq; dsimp [ι] at this
    have := j₁.isLt; have := j₂.isLt; omega
  have hG_renyi : G ∘ renyiSpacingMap n = fun z (j : Fin k) ↦ z (ι j) := by
    ext z j; dsimp only [Function.comp_apply, G]
    rw [renyiSpacingMap_def, renyiSpacingMap_def, ← Finset.sum_sub_distrib]
    have hsingle :
        (∑ m : Fin n,
          ((if (m : ℕ) ≤ n - (j : ℕ) - 1 then z m / ((n : ℝ) - (m : ℕ)) else 0) -
            (if (m : ℕ) ≤ n - (j : ℕ) - 2 then z m / ((n : ℝ) - (m : ℕ)) else 0))) =
          z (ι j) / ((n : ℝ) - ((ι j : ℕ) : ℝ)) := by
      rw [Finset.sum_eq_single (ι j)]
      · have hj := j.isLt; simp [ι, show ¬ n - (j : ℕ) - 1 ≤ n - (j : ℕ) - 2 by omega]
      · intro m _ hm; have hj := j.isLt
        have hm_ne : (m : ℕ) ≠ n - (j : ℕ) - 1 := fun heq ↦ hm (Fin.ext heq)
        by_cases hm1 : (m : ℕ) ≤ n - (j : ℕ) - 1
        · simp [hm1, show (m : ℕ) ≤ n - (j : ℕ) - 2 by omega]
        · simp [hm1, show ¬ (m : ℕ) ≤ n - (j : ℕ) - 2 by omega]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [hsingle]
    have hj := j.isLt
    have hsub_cast : (n : ℝ) - ((ι j : ℕ) : ℝ) = (j : ℝ) + 1 := by
      dsimp only [ι]; rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    rw [hsub_cast]; exact mul_div_cancel₀ _ (by positivity)
  have hpi_law :
      HasLaw (fun (z : Fin n → ℝ) (j : Fin k) ↦ z (ι j))
        (Measure.pi fun _ : Fin k ↦ expMeasure 1)
        (Measure.pi fun _ : Fin n ↦ expMeasure 1) :=
    ((iIndepFun_pi (fun (_ : Fin n) ↦ measurable_id.aemeasurable)).precomp hι_inj).hasLaw_pi
      fun j ↦ (MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ expMeasure (1 : ℝ))
        (ι j)).hasLaw
  have hG_law :
      HasLaw G (Measure.pi fun _ : Fin k ↦ expMeasure 1)
        ((Measure.pi fun _ : Fin n ↦ expMeasure 1).map (renyiSpacingMap n)) :=
    ⟨hG_meas.aemeasurable, by
      rw [Measure.map_map hG_meas (measurable_renyiSpacingMap n), hG_renyi, hpi_law.map_eq]⟩
  have hae_lt1 : ∀ᵐ ω ∂P, ∀ i : Fin n, cdf μ (X (i : ℕ) ω) < 1 := by
    refine ae_all_iff.mpr fun i ↦ (ae_map_iff (hmeas (i : ℕ)).aemeasurable
      (measurableSet_lt (monotone_cdf μ).measurable measurable_const)).mp ?_
    rw [(hident (i : ℕ)).map_eq]; exact (ae_cdf_mem_Ioo hcont).mono fun _ h ↦ h.2
  have hae_eq : (fun ω j ↦ stdExpSpacing X (cdf μ) n k j ω) =ᵐ[P]
      G ∘ (fun ω (m : Fin n) ↦ TauCeti.orderStatistic m (fun i : Fin n ↦ Y (i : ℕ) ω)) := by
    filter_upwards [hae_lt1] with ω hlt1; ext j
    let g : ℝ → ℝ := fun x ↦ -Real.log (1 - cdf μ x)
    have hg_mono : MonotoneOn g {x | cdf μ x < 1} := fun x _ y hy hxy ↦ by
      have h1y : 0 < 1 - cdf μ y := sub_pos.mpr hy
      have h1x : 1 - cdf μ y ≤ 1 - cdf μ x := by linarith [monotone_cdf μ hxy]
      dsimp only [g]; linarith [Real.log_le_log h1y h1x]
    have hord := fun m : Fin n ↦ TauCeti.orderStatistic_comp_of_monotoneOn g hg_mono hlt1 m
    dsimp only [g] at hord; dsimp only [Function.comp_apply, G]
    rw [stdExpSpacing_apply]; simp only [hkn, ↓reduceDIte]
    rw [← hord ⟨n - (j : ℕ) - 1, by have := j.isLt; omega⟩,
      ← hord ⟨n - (j : ℕ) - 2, by have := j.isLt; omega⟩]
    rfl
  exact (hG_law.comp h_ord_law).congr hae_eq

/-- Marginal `expMeasure 1` law for each coordinate `stdExpSpacing X (cdf (P.map (X 0))) n k j`
when `k < n`. -/
theorem hasLaw_stdExpSpacing_coord {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) (hmeas : ∀ j, Measurable (X j))
    (hcont : Continuous (cdf (P.map (X 0)))) {n k : ℕ} (hkn : k < n) (j : Fin k) :
    HasLaw (stdExpSpacing X (cdf (P.map (X 0))) n k j) (expMeasure 1) P := by
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  exact (MeasureTheory.measurePreserving_eval (fun _ : Fin k ↦ expMeasure (1 : ℝ)) j).hasLaw.comp
    (hasLaw_stdExpSpacing hindep hident hmeas hcont hkn)

/-- Mutual independence of the normalized Rényi spacings `j ↦ stdExpSpacing X (cdf (P.map (X 0)))
n k j` when `k < n`. -/
theorem iIndepFun_stdExpSpacing {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) (hmeas : ∀ j, Measurable (X j))
    (hcont : Continuous (cdf (P.map (X 0)))) {n k : ℕ} (hkn : k < n) :
    iIndepFun (fun j ω ↦ stdExpSpacing X (cdf (P.map (X 0))) n k j ω) P :=
  (ProbabilityTheory.iIndepFun_iff_hasLaw_pi_pi
    (fun j ↦ hasLaw_stdExpSpacing_coord hindep hident hmeas hcont hkn j)).mpr
    (hasLaw_stdExpSpacing hindep hident hmeas hcont hkn)

/-- Almost-sure representation of sample order statistics via the tail quantile function applied to
exponentially transformed order statistics: for $Y_i = -\log(1 - F(X_i))$, almost surely
$0 < Y_i$, $1 < \mathrm{e}^{Y_i}$, and $X_{(m:n)} = \mu.\mathrm{quantile}(1 -
\mathrm{e}^{-Y_{(m:n)}})$
for all $m \in \mathrm{Fin}\,n$. -/
theorem ae_orderStatistic_eq_reciprocalRightTailQuantile_exp {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) (hmeas : ∀ j, Measurable (X j))
    (hcont : Continuous (cdf (P.map (X 0)))) (n : ℕ) :
    ∀ᵐ ω ∂P,
      (∀ i : Fin n, 0 < -Real.log (1 - cdf (P.map (X 0)) (X (i : ℕ) ω)) ∧
        1 < Real.exp (-Real.log (1 - cdf (P.map (X 0)) (X (i : ℕ) ω)))) ∧
      ∀ m : Fin n,
        TauCeti.orderStatistic m (fun i : Fin n ↦ X (i : ℕ) ω) =
          (P.map (X 0)).quantile
            (1 - 1 / Real.exp (TauCeti.orderStatistic m
              (fun i : Fin n ↦ -Real.log (1 - cdf (P.map (X 0)) (X (i : ℕ) ω))))) := by
  let μ : Measure ℝ := P.map (X 0)
  let _ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (hmeas 0).aemeasurable).mpr inferInstance
  let Good : Set ℝ := {x : ℝ | 0 < cdf μ x ∧ cdf μ x < 1 ∧ μ.quantile (cdf μ x) = x}
  have hGood_meas : MeasurableSet Good := by
    have hc : Measurable (cdf μ) := (monotone_cdf μ).measurable
    exact (measurableSet_lt measurable_const hc).inter ((measurableSet_lt hc measurable_const).inter
      (measurableSet_eq_fun ((Measure.measurable_quantile μ).comp hc) measurable_id))
  have hae_good_P : ∀ᵐ ω ∂P, ∀ i : Fin n, X (i : ℕ) ω ∈ Good := by
    refine ae_all_iff.mpr fun i ↦ (ae_map_iff (hmeas (i : ℕ)).aemeasurable hGood_meas).mp ?_
    rw [(hident (i : ℕ)).map_eq]
    exact ((ae_cdf_mem_Ioo hcont).and (Measure.quantile_cdf_ae μ)).mono
      fun x ⟨⟨h0, h1⟩, hq⟩ ↦ ⟨h0, h1, hq⟩
  filter_upwards [hae_good_P] with ω hω
  let Y : ℕ → ℝ := fun j ↦ -Real.log (1 - cdf μ (X j ω))
  let U : ℝ → ℝ := fun t ↦ μ.quantile (1 - 1 / t)
  have hY_pos : ∀ i : Fin n, 0 < Y (i : ℕ) ∧ 1 < Real.exp (Y (i : ℕ)) := fun i ↦ by
    obtain ⟨hpos, hlt1, _⟩ := hω i
    have hYi : 0 < Y (i : ℕ) := neg_pos.mpr (Real.log_neg (sub_pos.mpr hlt1) (sub_lt_self 1 hpos))
    exact ⟨hYi, Real.one_lt_exp_iff.mpr hYi⟩
  have hX_eq : ∀ i : Fin n, X (i : ℕ) ω = U (Real.exp (Y (i : ℕ))) := fun i ↦ by
    obtain ⟨_, hlt1, hq⟩ := hω i
    have hexp : Real.exp (Y (i : ℕ)) = (1 - cdf μ (X (i : ℕ) ω))⁻¹ := by
      dsimp only [Y]; rw [Real.exp_neg, Real.exp_log (sub_pos.mpr hlt1)]
    dsimp only [U]; rw [hexp, one_div, inv_inv, sub_sub_cancel, hq]
  have hf_mono : MonotoneOn (fun y : ℝ ↦ U (Real.exp y)) (Ioi (0 : ℝ)) := by
    intro y₁ hy₁ y₂ hy₂ hle
    have hexp1 : 1 < Real.exp y₁ := Real.one_lt_exp_iff.mpr hy₁
    have hexp2 : 1 < Real.exp y₂ := Real.one_lt_exp_iff.mpr hy₂
    refine Measure.monotoneOn_quantile μ
      ⟨sub_pos.mpr ((div_lt_one (zero_lt_one.trans hexp1)).mpr hexp1),
        sub_lt_self 1 (one_div_pos.mpr (zero_lt_one.trans hexp1))⟩
      ⟨sub_pos.mpr ((div_lt_one (zero_lt_one.trans hexp2)).mpr hexp2),
        sub_lt_self 1 (one_div_pos.mpr (zero_lt_one.trans hexp2))⟩
      (sub_le_sub_left (one_div_le_one_div_of_le (zero_lt_one.trans hexp1)
        (Real.exp_le_exp.mpr hle)) 1)
  refine ⟨hY_pos, fun m ↦ ?_⟩
  rw [show (fun i : Fin n ↦ X (i : ℕ) ω) = (fun y ↦ U (Real.exp y)) ∘ (fun i : Fin n ↦ Y (i : ℕ))
    from funext hX_eq]
  exact TauCeti.orderStatistic_comp_of_monotoneOn (fun y ↦ U (Real.exp y)) hf_mono
    (fun i ↦ (hY_pos i).1) m

/-! ### Abel Summation and Uniform Remainder Convergence -/

private theorem abs_abel_diff_wlsInterceptWeight_le {ρ c : ℝ} (hρ : ρ < 0) (hc : 0 < c)
    {m : ℕ} {r : ℝ} (hr : r ∈ Icc (3 * ρ / 2) (ρ / 2))
    (hc_le : c ≤ wlsS2 (m + 1) r) (j : Fin m) :
    |((j : ℝ) + 2) * wlsInterceptWeight (m + 1) r j.succ -
        ((j : ℝ) + 1) * wlsInterceptWeight (m + 1) r j.castSucc| ≤
      ((1 + 1 / c) * 2 + (1 / c) * (2 + (-3 * ρ / 2) * 2)) / ((m + 1 : ℕ) : ℝ) := by
  set k : ℕ := m + 1
  have hk0 : 0 < k := Nat.succ_pos m
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk0
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hr_neg : r ≤ 0 := le_trans hr.2 (by linarith)
  have hr_neg_lt : r < 0 := lt_of_le_of_lt hr.2 (by linarith)
  have hS2_pos : 0 < wlsS2 k r := lt_of_lt_of_le hc hc_le
  set A_r : ℝ := 1 + wlsS1 k r ^ 2 / wlsS2 k r
  set B_r : ℝ := -(wlsS1 k r / wlsS2 k r)
  have hs1_nonneg : 0 ≤ wlsS1 k r := wlsS1_nonneg hk0 r
  have hs1_le : wlsS1 k r ≤ 1 := wlsS1_le_one hk0 hr_neg
  have hA_bd : |A_r| ≤ 1 + 1 / c := by
    rw [abs_of_nonneg (add_nonneg zero_le_one (div_nonneg (sq_nonneg _) hS2_pos.le))]
    have hs1_sq : wlsS1 k r ^ 2 ≤ 1 := by nlinarith
    linarith [div_le_div₀ zero_le_one hs1_sq hc hc_le]
  have hB_bd : |B_r| ≤ 1 / c := by
    dsimp [B_r]; rw [abs_neg, abs_of_nonneg (div_nonneg hs1_nonneg hS2_pos.le)]
    exact div_le_div₀ zero_le_one hs1_le hc hc_le
  have hw_eq : ∀ i : Fin k,
      wlsInterceptWeight k r i = normWlsWeight k i * (A_r + B_r * wlsCovariate k r i) :=
    fun i ↦ by rw [wlsInterceptWeight_def]; dsimp only [A_r, B_r]; ring
  have hnorm_diff :
      |((j : ℝ) + 2) * normWlsWeight k j.succ - ((j : ℝ) + 1) * normWlsWeight k j.castSucc| ≤
        2 / (k : ℝ) := by
    rw [normWlsWeight_eq hk0 j.succ, normWlsWeight_eq hk0 j.castSucc]
    simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
    rw [show ((j : ℝ) + 2) * (2 * ((k : ℝ) - ((j : ℝ) + 1)) / ((k : ℝ) * ((k : ℝ) + 1))) -
          ((j : ℝ) + 1) * (2 * ((k : ℝ) - (j : ℝ)) / ((k : ℝ) * ((k : ℝ) + 1))) =
        2 * ((k : ℝ) - 2 * (j : ℝ) - 2) / ((k : ℝ) * ((k : ℝ) + 1)) by ring,
      abs_div, abs_mul, abs_of_pos two_pos, abs_of_pos (mul_pos hk_pos hk1)]
    have hj_real : (j : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast j.isLt
    have hk_eq : (k : ℝ) = (m : ℝ) + 1 := by push_cast [k]; rfl
    have hlin : |(k : ℝ) - 2 * (j : ℝ) - 2| ≤ (k : ℝ) + 1 :=
      abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) (j : ℕ)],
        by linarith [Nat.cast_nonneg (α := ℝ) (j : ℕ)]⟩
    calc
      2 * |(k : ℝ) - 2 * (j : ℝ) - 2| / ((k : ℝ) * ((k : ℝ) + 1))
          ≤ 2 * ((k : ℝ) + 1) / ((k : ℝ) * ((k : ℝ) + 1)) := by gcongr
      _ = 2 / (k : ℝ) := by field_simp [hk_pos.ne', hk1.ne']
  have hcov_diff :
      ((j : ℝ) + 1) * |wlsCovariate k r j.succ - wlsCovariate k r j.castSucc| ≤ -3 * ρ / 2 := by
    set a₀ : ℝ := ((j : ℝ) + 1) / ((k : ℝ) + 1)
    set b₀ : ℝ := ((j : ℝ) + 2) / ((k : ℝ) + 1)
    have ha₀_pos : 0 < a₀ := by dsimp [a₀]; positivity
    have hab₀ : a₀ < b₀ := div_lt_div_of_pos_right (by linarith) hk1
    have hb₀_le1 : b₀ ≤ 1 := by
      dsimp [b₀]; rw [div_le_one hk1]
      have hj_real : (j : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast j.isLt
      have hk_eq : (k : ℝ) = (m : ℝ) + 1 := by push_cast [k]; rfl
      linarith
    set p : ℝ := -r
    have hp_pos : 0 < p := neg_pos.mpr hr_neg_lt
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ ↦ x ^ p)
      (fun x : ℝ ↦ p * x ^ (p - 1)) hab₀
      (fun x hx ↦ (Real.continuousAt_rpow_const x p
        (Or.inl (ha₀_pos.trans_le hx.1).ne')).continuousWithinAt)
      (fun x hx ↦ Real.hasDerivAt_rpow_const (Or.inl (ha₀_pos.trans hx.1).ne'))
    have hdiff_eq : b₀ ^ p - a₀ ^ p = p * ξ ^ (p - 1) / ((k : ℝ) + 1) := by
      rw [eq_div_iff (sub_ne_zero.mpr hab₀.ne'), show b₀ - a₀ = 1 / ((k : ℝ) + 1) by
        dsimp [a₀, b₀]; ring] at hξ_eq
      linarith [show p * ξ ^ (p - 1) * (1 / ((k : ℝ) + 1)) =
        p * ξ ^ (p - 1) / ((k : ℝ) + 1) by ring]
    have hξ_pos : 0 < ξ := ha₀_pos.trans hξ_mem.1
    rw [show wlsCovariate k r j.succ = b₀ ^ p by
        rw [wlsCovariate_def]; congr 1; simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one, b₀]
        ring,
      show wlsCovariate k r j.castSucc = a₀ ^ p by rw [wlsCovariate_def]; rfl, hdiff_eq,
      abs_of_nonneg (div_nonneg (mul_nonneg hp_pos.le (Real.rpow_nonneg hξ_pos.le _)) hk1.le)]
    have haξ : a₀ * ξ ^ (p - 1) ≤ 1 := by
      rw [Real.rpow_sub hξ_pos p 1, Real.rpow_one, show a₀ * (ξ ^ p / ξ) = (a₀ / ξ) * ξ ^ p by ring]
      exact (mul_le_mul ((div_le_one hξ_pos).mpr hξ_mem.1.le)
        (Real.rpow_le_one hξ_pos.le (hξ_mem.2.le.trans hb₀_le1) hp_pos.le)
        (Real.rpow_nonneg hξ_pos.le p) zero_le_one).trans_eq (one_mul 1)
    calc
      ((j : ℝ) + 1) * (p * ξ ^ (p - 1) / ((k : ℝ) + 1)) = p * (a₀ * ξ ^ (p - 1)) := by
        dsimp only [a₀]; ring
      _ ≤ p * 1 := mul_le_mul_of_nonneg_left haξ hp_pos.le
      _ ≤ -3 * ρ / 2 := by dsimp [p]; linarith [hr.1]
  rw [show ((j : ℝ) + 2) * wlsInterceptWeight k r j.succ -
        ((j : ℝ) + 1) * wlsInterceptWeight k r j.castSucc =
      A_r * (((j : ℝ) + 2) * normWlsWeight k j.succ -
        ((j : ℝ) + 1) * normWlsWeight k j.castSucc) +
      B_r * ((((j : ℝ) + 2) * normWlsWeight k j.succ -
        ((j : ℝ) + 1) * normWlsWeight k j.castSucc) * wlsCovariate k r j.succ +
        normWlsWeight k j.castSucc *
          (((j : ℝ) + 1) * (wlsCovariate k r j.succ - wlsCovariate k r j.castSucc))) by
    rw [hw_eq j.succ, hw_eq j.castSucc]; ring]
  have h1 : |A_r * (((j : ℝ) + 2) * normWlsWeight k j.succ -
      ((j : ℝ) + 1) * normWlsWeight k j.castSucc)| ≤ (1 + 1 / c) * (2 / (k : ℝ)) := by
    rw [abs_mul]; exact mul_le_mul hA_bd hnorm_diff (abs_nonneg _) (by positivity)
  have h2a : |(((j : ℝ) + 2) * normWlsWeight k j.succ -
      ((j : ℝ) + 1) * normWlsWeight k j.castSucc) * wlsCovariate k r j.succ| ≤ 2 / (k : ℝ) := by
    rw [abs_mul, abs_of_pos (wlsCovariate_pos k r j.succ)]
    exact (mul_le_mul_of_nonneg_right hnorm_diff (wlsCovariate_pos k r j.succ).le).trans
      (mul_le_of_le_one_right (by positivity) (wlsCovariate_le_one hr_neg j.succ))
  have h2b : |normWlsWeight k j.castSucc *
      (((j : ℝ) + 1) * (wlsCovariate k r j.succ - wlsCovariate k r j.castSucc))| ≤
      (2 / (k : ℝ)) * (-3 * ρ / 2) := by
    rw [abs_mul, abs_of_pos (normWlsWeight_pos hk0 j.castSucc), abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < (j : ℝ) + 1)]
    exact mul_le_mul (normWlsWeight_le_two_div hk0 j.castSucc) hcov_diff (by positivity)
      (by positivity)
  have h2 : |B_r * ((((j : ℝ) + 2) * normWlsWeight k j.succ -
      ((j : ℝ) + 1) * normWlsWeight k j.castSucc) * wlsCovariate k r j.succ +
      normWlsWeight k j.castSucc *
        (((j : ℝ) + 1) * (wlsCovariate k r j.succ - wlsCovariate k r j.castSucc)))| ≤
      (1 / c) * (2 / (k : ℝ) + (2 / (k : ℝ)) * (-3 * ρ / 2)) := by
    rw [abs_mul]
    exact mul_le_mul hB_bd ((abs_add_le _ _).trans (add_le_add h2a h2b)) (abs_nonneg _)
      (by positivity)
  exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

/-- **Uniform Abel summation bound for WLS intercept weights**: for any $\rho < 0$, there exists a
constant $M_{\mathrm{abel}} > 0$ depending only on $\rho$ such that for all $k \ge 8$,
$r \in [3\rho/2, \rho/2]$, and sequences $a : \mathbb{N} \to \mathbb{R}$ with $a(k) = 0$ and
$|a(m)| \le B$ for all $m \le k$,
$$\left|\sum_{j=0}^{k-1} w_{k,j}(r)\,(j+1)(a(j) - a(j+1))\right| \le M_{\mathrm{abel}} B.$$ -/
theorem abs_abel_sum_wlsInterceptWeight_le {ρ : ℝ} (hρ : ρ < 0) :
    ∃ M_abel > 0, ∀ k : ℕ, 8 ≤ k → ∀ r ∈ Icc (3 * ρ / 2) (ρ / 2),
      ∀ (a : ℕ → ℝ) (B : ℝ), a k = 0 → (∀ m ≤ k, |a m| ≤ B) →
        |∑ j : Fin k, wlsInterceptWeight k r j *
          (((j : ℝ) + 1) * (a (j : ℕ) - a ((j : ℕ) + 1)))| ≤ M_abel * B := by
  obtain ⟨c, hc, hS2_ge⟩ := exists_pos_le_wlsS2_on_Icc hρ
  set M' : ℝ := (1 + 1 / c) * 2 + (1 / c) * (2 + (-3 * ρ / 2) * 2)
  have hM' : 0 < M' := by
    have h1 : 0 < 1 / c := one_div_pos.mpr hc
    have h2 : 0 < -3 * ρ / 2 := by linarith
    positivity
  refine ⟨M', hM', fun k hk r hr a B ha_k ha_bd ↦ ?_⟩
  have hk0 : 0 < k := by omega
  have hr_neg : r ≤ 0 := le_trans hr.2 (by linarith)
  have hc_le : c ≤ wlsS2 k r := hS2_ge k hk r hr
  have hS2_pos : 0 < wlsS2 k r := lt_of_lt_of_le hc hc_le
  have hs1_nonneg : 0 ≤ wlsS1 k r := wlsS1_nonneg hk0 r
  have hs1_le : wlsS1 k r ≤ 1 := wlsS1_le_one hk0 hr_neg
  have h0_bd : |1 * wlsInterceptWeight k r ⟨0, hk0⟩| ≤ M' / (k : ℝ) := by
    rw [one_mul, wlsInterceptWeight_def, abs_mul, abs_of_pos (normWlsWeight_pos hk0 _)]
    have hnum : |wlsS1 k r ^ 2 - wlsS1 k r * wlsCovariate k r ⟨0, hk0⟩| ≤ 1 := by
      have hc0 := (wlsCovariate_pos k r ⟨0, hk0⟩).le
      have hc1 := wlsCovariate_le_one hr_neg ⟨0, hk0⟩
      exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    have hfac : |1 + (wlsS1 k r ^ 2 - wlsS1 k r * wlsCovariate k r ⟨0, hk0⟩) / wlsS2 k r| ≤
        1 + 1 / c := by
      have hdiv : |(wlsS1 k r ^ 2 - wlsS1 k r * wlsCovariate k r ⟨0, hk0⟩) / wlsS2 k r| ≤
        1 / c := by
        rw [abs_div, abs_of_pos hS2_pos]; exact div_le_div₀ zero_le_one hnum hc hc_le
      exact (abs_add_le _ _).trans (by rw [abs_one]; linarith)
    have hle_M' : 2 * (1 + 1 / c) ≤ M' := by
      have hnonneg : 0 ≤ (1 / c) * (2 + (-3 * ρ / 2) * 2) := by
        have h2 : 0 ≤ -3 * ρ / 2 := by linarith
        positivity
      dsimp [M']; linarith
    refine (mul_le_mul (normWlsWeight_le_two_div hk0 _) hfac (abs_nonneg _)
      (by positivity)).trans ?_
    rw [show (2 / (k : ℝ)) * (1 + 1 / c) = (2 * (1 + 1 / c)) / (k : ℝ) by ring]
    exact div_le_div_of_nonneg_right hle_M' (Nat.cast_nonneg k)
  obtain ⟨m, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero hk0.ne'
  subst hm_eq
  have habel :
      (∑ j : Fin (m + 1), wlsInterceptWeight (m + 1) r j *
          (((j : ℝ) + 1) * (a (j : ℕ) - a ((j : ℕ) + 1)))) =
        (1 * wlsInterceptWeight (m + 1) r ⟨0, hk0⟩) * a 0 +
          ∑ j : Fin m,
            (((j : ℝ) + 2) * wlsInterceptWeight (m + 1) r j.succ -
              ((j : ℝ) + 1) * wlsInterceptWeight (m + 1) r j.castSucc) * a ((j : ℕ) + 1) := by
    have hsplit :
        (∑ j : Fin (m + 1), wlsInterceptWeight (m + 1) r j *
            (((j : ℝ) + 1) * (a (j : ℕ) - a ((j : ℕ) + 1)))) =
          (∑ j : Fin (m + 1), (((j : ℝ) + 1) * wlsInterceptWeight (m + 1) r j) * a (j : ℕ)) -
            (∑ j : Fin (m + 1),
              (((j : ℝ) + 1) * wlsInterceptWeight (m + 1) r j) * a ((j : ℕ) + 1)) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsplit, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    simp only [Fin.val_zero, CharP.cast_eq_zero, zero_add, Fin.val_succ, Nat.cast_add,
      Nat.cast_one, Fin.val_castSucc, Fin.val_last, ha_k, mul_zero, add_zero]
    rw [show (0 : Fin (m + 1)) = ⟨0, hk0⟩ from Fin.ext rfl, add_sub_assoc]
    congr 1; rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [habel]
  have h1 : |(1 * wlsInterceptWeight (m + 1) r ⟨0, hk0⟩) * a 0| ≤
      (M' / ((m + 1 : ℕ) : ℝ)) * B := by
    rw [abs_mul]; exact mul_le_mul h0_bd (ha_bd 0 (Nat.zero_le _)) (abs_nonneg _) (by positivity)
  have h2 :
      |∑ j : Fin m,
          (((j : ℝ) + 2) * wlsInterceptWeight (m + 1) r j.succ -
            ((j : ℝ) + 1) * wlsInterceptWeight (m + 1) r j.castSucc) * a ((j : ℕ) + 1)| ≤
        ∑ _j : Fin m, (M' / ((m + 1 : ℕ) : ℝ)) * B := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [abs_mul]
    exact mul_le_mul (abs_abel_diff_wlsInterceptWeight_le hρ hc hr hc_le j)
      (ha_bd ((j : ℕ) + 1) (by omega)) (abs_nonneg _) (by positivity)
  have hsum_const :
      (M' / ((m + 1 : ℕ) : ℝ)) * B + ∑ _j : Fin m, (M' / ((m + 1 : ℕ) : ℝ)) * B = M' * B := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; field_simp [(Nat.cast_pos.mpr hk0).ne']; ring
  exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq hsum_const)

private theorem pointwise_wlsEviEst_weightedLogSpacing_sub_exp_le
    {Ω : Type*} {X : ℕ → Ω → ℝ} {F U ℓ_u b : ℝ → ℝ} {γ ρ C T M_abel : ℝ}
    (hT : 1 < T) (hF_mono : Monotone F) (hF_le1 : ∀ z, F z ≤ 1)
    (hU_eq : ∀ x : ℝ, 1 < x → U x = x ^ γ * ℓ_u x)
    (hT_pos : ∀ t ≥ T, 0 < U t ∧ 0 < ℓ_u t)
    (hlog_bd : ∀ t ≥ T, ∀ lam ≥ 1, |Real.log (ℓ_u (lam * t) / ℓ_u t)| ≤ C * |b t|)
    (habel_bd : ∀ k : ℕ, 8 ≤ k → ∀ r ∈ Icc (3 * ρ / 2) (ρ / 2),
      ∀ (a : ℕ → ℝ) (B : ℝ), a k = 0 → (∀ m ≤ k, |a m| ≤ B) →
        |∑ j : Fin k, wlsInterceptWeight k r j *
          (((j : ℝ) + 1) * (a (j : ℕ) - a ((j : ℕ) + 1)))| ≤ M_abel * B)
    {n k : ℕ} (hk8 : 8 ≤ k) (hkn : k < n) {r : ℝ} (hr_mem : r ∈ Icc (3 * ρ / 2) (ρ / 2))
    {ω : Ω} (hY_pos : ∀ i : Fin n, 0 < -Real.log (1 - F (X (i : ℕ) ω)))
    (hX_ord : ∀ m : Fin n, TauCeti.orderStatistic m (fun i : Fin n ↦ X (i : ℕ) ω) =
      U (Real.exp (TauCeti.orderStatistic m
        (fun i : Fin n ↦ -Real.log (1 - F (X (i : ℕ) ω))))))
    (hS_pos : 0 < 1 - F (TauCeti.orderStatistic ⟨n - k -
      1, by omega⟩ (fun i : Fin n ↦ X (i : ℕ) ω)))
    (hTk_ge_T :
      T ≤ (1 - F (TauCeti.orderStatistic ⟨n - k - 1, by omega⟩ (fun i : Fin n ↦ X (i : ℕ) ω)))⁻¹) :
    |wlsEviEst k r (fun j ↦ weightedLogSpacing (fun i : Fin n ↦ X (i : ℕ) ω) k j hkn) -
      wlsEviEst k r (fun j ↦ γ * stdExpSpacing X F n k j ω)| ≤
      M_abel * (C * |b (1 - F (TauCeti.orderStatistic ⟨n - k - 1, by omega⟩
        (fun i : Fin n ↦ X (i : ℕ) ω)))⁻¹|) := by
  let T_k : ℝ :=
    (1 - F (TauCeti.orderStatistic ⟨n - k - 1, by omega⟩ (fun i : Fin n ↦ X (i : ℕ) ω)))⁻¹
  let Y : ℕ → ℝ := fun j ↦ -Real.log (1 - F (X j ω))
  have hF_lt1 : ∀ i : Fin n, F (X (i : ℕ) ω) < 1 := fun i ↦ by
    have hYi := hY_pos i
    by_contra hge
    rw [le_antisymm (hF_le1 _) (not_lt.mp hge), sub_self, Real.log_zero, neg_zero] at hYi
    exact lt_irrefl 0 hYi
  have hY_ord : ∀ m : Fin n,
      TauCeti.orderStatistic m (fun i : Fin n ↦ Y (i : ℕ)) =
        -Real.log (1 - F (TauCeti.orderStatistic m (fun i : Fin n ↦ X (i : ℕ) ω))) := by
    intro m
    let g : ℝ → ℝ := fun x ↦ -Real.log (1 - F x)
    have hg_mono : MonotoneOn g {x | F x < 1} := fun x _ y hy hxy ↦ by
      have h1y : 0 < 1 - F y := sub_pos.mpr hy
      have h1x : 1 - F y ≤ 1 - F x := by linarith [hF_mono hxy]
      dsimp only [g]; linarith [Real.log_le_log h1y h1x]
    have hord := TauCeti.orderStatistic_comp_of_monotoneOn g hg_mono hF_lt1 m
    dsimp only [g, Function.comp_def, Y] at hord ⊢; exact hord
  have hTk_eq : T_k = Real.exp (TauCeti.orderStatistic ⟨n - k - 1, by omega⟩
      (fun i : Fin n ↦ Y (i : ℕ))) := by
    rw [hY_ord ⟨n - k - 1, by omega⟩, Real.exp_neg, Real.exp_log hS_pos]
  let t_ord : ℕ → ℝ := fun m ↦ if hm : m ≤ k then
    Real.exp (TauCeti.orderStatistic ⟨n - m - 1, by omega⟩ (fun i : Fin n ↦ Y (i : ℕ))) else 1
  have ht_ge_Tk : ∀ m : ℕ, m ≤ k → T_k ≤ t_ord m := fun m hm ↦ by
    dsimp only [t_ord]; simp only [hm, ↓reduceDIte]
    rw [hTk_eq, Real.exp_le_exp, TauCeti.orderStatistic_def, TauCeti.orderStatistic_def]
    exact Tuple.monotone_sort (fun i : Fin n ↦ Y (i : ℕ)) (Fin.mk_le_mk.mpr (by omega))
  have ht_ge_T : ∀ m : ℕ, m ≤ k → T ≤ t_ord m := fun m hm ↦ hTk_ge_T.trans (ht_ge_Tk m hm)
  have ht_gt1 : ∀ m : ℕ, m ≤ k → 1 < t_ord m := fun m hm ↦ hT.trans_le (ht_ge_T m hm)
  let a : ℕ → ℝ := fun m ↦ if hm : m ≤ k then Real.log (ℓ_u (t_ord m) / ℓ_u T_k) else 0
  have ha_k : a k = 0 := by
    dsimp only [a, t_ord]; simp only [le_rfl, ↓reduceDIte]
    rw [← hTk_eq, div_self (hT_pos T_k hTk_ge_T).2.ne', Real.log_one]
  have ha_bd : ∀ m ≤ k, |a m| ≤ C * |b T_k| := fun m hm ↦ by
    dsimp only [a]; simp only [hm, ↓reduceDIte]
    have hTk_pos : 0 < T_k := zero_lt_one.trans (hT.trans_le hTk_ge_T)
    have hbd := hlog_bd T_k hTk_ge_T (t_ord m / T_k) ((one_le_div hTk_pos).mpr (ht_ge_Tk m hm))
    rwa [div_mul_cancel₀ _ hTk_pos.ne'] at hbd
  have hZ_diff : ∀ j : Fin k,
      weightedLogSpacing (fun i : Fin n ↦ X (i : ℕ) ω) k j hkn -
        γ * stdExpSpacing X F n k j ω =
          ((j : ℝ) + 1) * (a (j : ℕ) - a ((j : ℕ) + 1)) := fun j ↦ by
    have hj0 : (j : ℕ) ≤ k := j.isLt.le
    have hj1 : (j : ℕ) + 1 ≤ k := j.isLt
    have ht0_gt1 := ht_gt1 (j : ℕ) hj0
    have ht1_gt1 := ht_gt1 ((j : ℕ) + 1) hj1
    have hℓ0_pos := (hT_pos _ (ht_ge_T _ hj0)).2
    have hℓ1_pos := (hT_pos _ (ht_ge_T _ hj1)).2
    have hℓTk_pos := (hT_pos T_k hTk_ge_T).2
    have hU0_pos := (hT_pos _ (ht_ge_T _ hj0)).1
    have hU1_pos := (hT_pos _ (ht_ge_T _ hj1)).1
    have hi_eq : (⟨n - ((j : ℕ) + 1) - 1, by omega⟩ : Fin n) = ⟨n - (j : ℕ) - 2, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    have hX0_eq : TauCeti.orderStatistic ⟨n - (j : ℕ) - 1, by omega⟩ (fun i : Fin n ↦ X (i : ℕ) ω) =
        U (t_ord (j : ℕ)) := by
      dsimp only [t_ord, Y]; simp only [hj0, ↓reduceDIte]
      exact hX_ord ⟨n - (j : ℕ) - 1, by omega⟩
    have hX1_eq : TauCeti.orderStatistic ⟨n - (j : ℕ) - 2, by omega⟩ (fun i : Fin n ↦ X (i : ℕ) ω) =
        U (t_ord ((j : ℕ) + 1)) := by
      dsimp only [t_ord, Y]; simp only [hj1, ↓reduceDIte, hi_eq]
      exact hX_ord ⟨n - (j : ℕ) - 2, by omega⟩
    have hstd_eq : stdExpSpacing X F n k j ω = ((j : ℝ) + 1) *
        (TauCeti.orderStatistic ⟨n - (j : ℕ) - 1, by omega⟩ (fun i : Fin n ↦ Y (i : ℕ)) -
         TauCeti.orderStatistic ⟨n - (j : ℕ) - 2, by omega⟩ (fun i : Fin n ↦ Y (i : ℕ))) := by
      rw [stdExpSpacing_apply]; simp only [hkn, ↓reduceDIte]
      rw [← hY_ord ⟨n - (j : ℕ) - 1, by omega⟩, ← hY_ord ⟨n - (j : ℕ) - 2, by omega⟩]
    have hlog_Y0 : Real.log (t_ord (j : ℕ)) =
        TauCeti.orderStatistic ⟨n - (j : ℕ) - 1, by omega⟩ (fun i : Fin n ↦ Y (i : ℕ)) := by
      dsimp only [t_ord]; simp only [hj0, ↓reduceDIte, Real.log_exp]
    have hlog_Y1 : Real.log (t_ord ((j : ℕ) + 1)) =
        TauCeti.orderStatistic ⟨n - (j : ℕ) - 2, by omega⟩ (fun i : Fin n ↦ Y (i : ℕ)) := by
      dsimp only [t_ord]; simp only [hj1, ↓reduceDIte, hi_eq, Real.log_exp]
    rw [weightedLogSpacing_def, hX0_eq, hX1_eq, hstd_eq, Real.log_div hU0_pos.ne' hU1_pos.ne',
      hU_eq _ ht0_gt1, hU_eq _ ht1_gt1,
      Real.log_mul (Real.rpow_pos_of_pos (zero_lt_one.trans ht0_gt1) γ).ne' hℓ0_pos.ne',
      Real.log_mul (Real.rpow_pos_of_pos (zero_lt_one.trans ht1_gt1) γ).ne' hℓ1_pos.ne',
      Real.log_rpow (zero_lt_one.trans ht0_gt1), Real.log_rpow (zero_lt_one.trans ht1_gt1),
      hlog_Y0, hlog_Y1]
    dsimp only [a]; simp only [hj0, hj1, ↓reduceDIte]
    rw [Real.log_div hℓ0_pos.ne' hℓTk_pos.ne', Real.log_div hℓ1_pos.ne' hℓTk_pos.ne']
    ring
  rw [show wlsEviEst k r (fun j ↦ weightedLogSpacing (fun i : Fin n ↦ X (i : ℕ) ω) k j hkn) -
        wlsEviEst k r (fun j ↦ γ * stdExpSpacing X F n k j ω) =
      ∑ j : Fin k, wlsInterceptWeight k r j * (((j : ℝ) + 1) * (a (j : ℕ) - a ((j : ℕ) + 1))) by
    rw [wlsEviEst_eq_sum, wlsEviEst_eq_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← mul_sub, hZ_diff j]]
  exact habel_bd k hk8 r hr_mem a (C * |b T_k|) ha_k ha_bd

private theorem tendsto_prob_abs_survival_orderStat_sub_beta_mean
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) (hmeas : ∀ j, Measurable (X j))
    (hcont : Continuous (cdf (P.map (X 0))))
    {k : ℕ → ℕ} (hk_top : Tendsto k atTop atTop)
    (hkn_zero : Tendsto (fun n ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ P.real {ω | (k n : ℝ) / (2 * (n : ℝ)) ≤
      |if hk : k n < n then
        1 - cdf (P.map (X 0))
          (TauCeti.orderStatistic ⟨n - k n - 1, by omega⟩ (fun i : Fin n ↦ X (i : ℕ) ω)) -
        ((k n : ℝ) + 1) / ((n : ℝ) + 1)
      else 0|}) atTop (𝓝 0) := by
  let μ : Measure ℝ := P.map (X 0)
  have h_eight : Tendsto (fun n : ℕ ↦ 8 / (k n : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_one_div_atTop_nhds_zero_nat.comp hk_top).const_mul (8 : ℝ)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ h_eight
  filter_upwards [hk_top.eventually_ge_atTop 1, eventually_k_lt_n hk_top hkn_zero] with n hk1 hkn
  have hkn_lt : k n < n := hkn.2
  have hk_pos : (0 : ℝ) < (k n : ℝ) := Nat.cast_pos.mpr hkn.1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (hkn.1.trans hkn_lt)
  let m : Fin n := ⟨n - k n - 1, by omega⟩
  have hU_law : ∀ i : Fin n, HasLaw (fun ω ↦ cdf μ (X (i : ℕ) ω)) (uniformMeasure 0 1) P :=
    fun i ↦ hasLaw_cdf_uniformMeasure hident hmeas hcont (i : ℕ)
  have hU_indep : iIndepFun (fun (i : Fin n) ω ↦ cdf μ (X (i : ℕ) ω)) P :=
    (hindep.comp (fun _ x ↦ cdf μ x) fun _ ↦ (monotone_cdf μ).measurable).precomp
      Fin.val_injective
  have hord_law := hasLaw_orderStatistic_iid_uniformMeasure hU_indep hU_law m
  have hord_eq :
      (fun ω ↦ cdf μ (TauCeti.orderStatistic m (fun i : Fin n ↦ X (i : ℕ) ω))) =
        fun ω ↦ TauCeti.orderStatistic m (fun i : Fin n ↦ cdf μ (X (i : ℕ) ω)) := funext fun ω ↦
    (TauCeti.orderStatistic_comp_of_monotoneOn (cdf μ) ((monotone_cdf μ).monotoneOn univ)
      (fun _ ↦ trivial) m).symm
  let S : Ω → ℝ := fun ω ↦
    1 - cdf μ (TauCeti.orderStatistic ⟨n - k n - 1, by omega⟩ (fun i : Fin n ↦ X (i : ℕ) ω))
  have hm_cast : (m : ℝ) = (n : ℝ) - (k n : ℝ) - 1 := by
    dsimp [m]; rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  have hS_law : HasLaw S (betaMeasure ((k n : ℝ) + 1) ((n : ℝ) - (k n : ℝ))) P := by
    have hbeta := (hord_law.congr (EventuallyEq.of_eq hord_eq)).one_sub_betaMeasure
    rwa [show (n : ℝ) - (m : ℝ) = (k n : ℝ) + 1 by rw [hm_cast]; ring,
      show (m : ℝ) + 1 = (n : ℝ) - (k n : ℝ) by rw [hm_cast]; ring] at hbeta
  set α : ℝ := (k n : ℝ) + 1
  set β : ℝ := (n : ℝ) - (k n : ℝ)
  have hα : 0 < α := by positivity
  have hβ : 0 < β := sub_pos.mpr (Nat.cast_lt.mpr hkn_lt)
  let _ : IsProbabilityMeasure (betaMeasure α β) := isProbabilityMeasureBeta hα hβ
  have hmem_S : MemLp S 2 P :=
    hS_law.memLp (memLp_of_bounded (ae_mem_Icc_betaMeasure α β)
      measurable_id.aestronglyMeasurable 2)
  have hE_S : ∫ ω, S ω ∂P = ((k n : ℝ) + 1) / ((n : ℝ) + 1) := by
    rw [hS_law.integral_eq, integral_id_betaMeasure hα hβ,
      show α + β = (n : ℝ) + 1 by dsimp [α, β]; ring]
  have hVar_S : Var[S; P] = α * β / ((α + β) ^ 2 * (α + β + 1)) := by
    rw [hS_law.variance_eq, variance_id_betaMeasure hα hβ]
  set c : ℝ := (k n : ℝ) / (2 * (n : ℝ))
  have hc : 0 < c := by positivity
  have hcheb := ProbabilityTheory.meas_ge_le_variance_div_sq hmem_S hc
  have hset_eq :
      {ω | c ≤ |if hk : k n < n then
          1 - cdf μ (TauCeti.orderStatistic ⟨n - k n - 1, by omega⟩ (fun i : Fin n ↦ X (i : ℕ) ω)) -
            ((k n : ℝ) + 1) / ((n : ℝ) + 1)
        else 0|} = {ω | c ≤ |S ω - ∫ ω', S ω' ∂P|} := by
    ext ω; simp only [Set.mem_ofPred_eq, hkn_lt, ↓reduceDIte, hE_S, S, μ]
  have hvar_bd : Var[S; P] / c ^ 2 ≤ 8 / (k n : ℝ) := by
    have hα_le : α ≤ 2 * (k n : ℝ) := by
      have : (1 : ℝ) ≤ (k n : ℝ) := Nat.one_le_cast.mpr hk1
      dsimp [α]; linarith
    have hsum_eq : α + β = (n : ℝ) + 1 := by dsimp [α, β]; ring
    have hβ_le : β ≤ α + β + 1 := by dsimp [α, β]; linarith
    have hvar_le1 : Var[S; P] ≤ α / (α + β) ^ 2 := by
      rw [hVar_S, show α * β / ((α + β) ^ 2 * (α + β + 1)) =
          (α / (α + β) ^ 2) * (β / (α + β + 1)) by rw [div_mul_div_comm]]
      exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr hβ_le)
    have hvar_le2 : Var[S; P] ≤ (2 * (k n : ℝ)) / (n : ℝ) ^ 2 := by
      refine hvar_le1.trans (div_le_div₀ (by positivity) hα_le (by positivity) ?_)
      rw [hsum_eq]; exact pow_le_pow_left₀ hn_pos.le (by linarith) 2
    exact (div_le_div_of_nonneg_right hvar_le2 (sq_nonneg c)).trans_eq
      (by dsimp [c]; field_simp [hk_pos.ne', hn_pos.ne']; ring)
  rw [hset_eq, measureReal_def]
  exact (ENNReal.toReal_le_of_le_ofReal (div_nonneg (variance_nonneg S P) (sq_nonneg c))
    hcheb).trans hvar_bd

/-- **Uniform Beirlant et al. (2002) weighted log-spacing approximation under `(E4)` and
second-order regular variation**: for any random consistent plug-in estimator
$\hat{\rho}_n \to_p \rho < 0$,
$$\sqrt{k_n}\bigl(\hat{\gamma}_{wls}^+(\hat{\rho}_n; Z^{(n)}) -
\hat{\gamma}_{wls}^+(\hat{\rho}_n; \gamma E^{(n)})\bigr) \to_p 0.$$ -/
theorem tendsto_measureReal_abs_sqrt_mul_wlsEviEst_weightedLogSpacing_sub_exp
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) (hmeas : ∀ j, Measurable (X j))
    (hcont : Continuous (cdf (P.map (X 0))))
    {ℓ_u b : ℝ → ℝ} {γ ρ : ℝ} (hρ : ρ < 0)
    (hU : IsParetoTypeTailQuantile (fun t ↦ (P.map (X 0)).quantile (1 - 1 / t)) γ ℓ_u)
    (h2nd : Asymptotics.HasSecondOrderRegularVariation
      (fun t ↦ (P.map (X 0)).quantile (1 - 1 / t)) γ ρ b)
    (hb_meas : Measurable b)
    {k : ℕ → ℕ} (hk_top : Tendsto k atTop atTop)
    (hkn_zero : Tendsto (fun n ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hb_rate : Tendsto (fun n ↦ √(k n : ℝ) * b ((n : ℝ) / (k n : ℝ))) atTop (𝓝 0))
    {ρhat : ℕ → Ω → ℝ}
    (hρhat : ∀ η : ℝ, 0 < η → Tendsto (fun n ↦ P.real {ω | η ≤ |ρhat n ω - ρ|}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦
      P.real {ω | ε ≤
        if hk : k n < n then
          |√(k n : ℝ) *
            (wlsEviEst (k n) (ρhat n ω)
              (fun j ↦ weightedLogSpacing (fun i : Fin n ↦ X (i : ℕ) ω) (k n) j hk) -
             wlsEviEst (k n) (ρhat n ω)
              (fun j ↦ γ * stdExpSpacing X (cdf (P.map (X 0))) n (k n) j ω))|
        else 0}) atTop (𝓝 0) := by
  let μ : Measure ℝ := P.map (X 0)
  let U : ℝ → ℝ := fun t ↦ μ.quantile (1 - 1 / t)
  have hU_meas : Measurable U :=
    (Measure.measurable_quantile μ).comp (measurable_const.sub (measurable_const.div measurable_id))
  rcases (isParetoTypeTailQuantile_def _ _ _).mp hU with ⟨_, _, hU_eq⟩
  obtain ⟨C, hC, T, hT, hT_pos, hlog_bd⟩ :=
    exists_uniform_log_slowlyVarying_bound hU h2nd hρ hU_meas hb_meas
  obtain ⟨M_abel, hM_abel, habel_bd⟩ := abs_abel_sum_wlsInterceptWeight_le hρ
  have hk8 : ∀ᶠ n : ℕ in atTop, 8 ≤ k n := hk_top.eventually_ge_atTop 8
  have hkn := eventually_k_lt_n hk_top hkn_zero
  have hr_top := tendsto_div_atTop_of_kn_zero hk_top hkn_zero
  have hb_abs_rv := (Asymptotics.hasSecondOrderRegularVariation_iff.mp h2nd).2.2.2.1
  have hb_abs_unif := hb_abs_rv.tendstoUniformlyOn_div (continuous_abs.measurable.comp hb_meas)
    (by norm_num : (0 : ℝ) < 1 / 2) (b := 2)
  have hb_c_le : ∀ᶠ n : ℕ in atTop,
      ∀ c ∈ Icc ((1 : ℝ) / 2) 2, |b (c * ((n : ℝ) / (k n : ℝ)))| ≤
        (2 * (2 : ℝ) ^ (-ρ)) * |b ((n : ℝ) / (k n : ℝ))| := by
    have h2ρ_pos : 0 < (2 : ℝ) ^ (-ρ) := Real.rpow_pos_of_pos two_pos (-ρ)
    obtain ⟨N_u, hN_u⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hb_abs_unif
      ((2 : ℝ) ^ (-ρ)) h2ρ_pos)
    filter_upwards [hr_top.eventually_ge_atTop N_u, hr_top.eventually h2nd.eventually_ne_zero]
      with n hNu hbn c hc
    have hdist := hN_u ((n : ℝ) / (k n : ℝ)) hNu c hc
    have hc_pow_le : c ^ ρ ≤ (2 : ℝ) ^ (-ρ) :=
      (Real.rpow_le_rpow_of_nonpos (by norm_num) hc.1 hρ.le).trans_eq
        (by rw [one_div, Real.inv_rpow two_pos.le, Real.rpow_neg two_pos.le])
    rw [Real.dist_eq, abs_sub_lt_iff] at hdist
    rw [← div_le_iff₀ (abs_pos.mpr hbn)]; linarith
  set K_tot : ℝ := M_abel * C * (2 * (2 : ℝ) ^ (-ρ))
  have hrate_small : ∀ᶠ n : ℕ in atTop,
      K_tot * |√(k n : ℝ) * b ((n : ℝ) / (k n : ℝ))| < ε := by
    have hlim : Tendsto (fun n ↦ K_tot * |√(k n : ℝ) * b ((n : ℝ) / (k n : ℝ))|) atTop (𝓝 0) := by
      simpa [Real.norm_eq_abs] using
        (tendsto_zero_iff_norm_tendsto_zero.mp hb_rate).const_mul K_tot
    exact hlim.eventually (gt_mem_nhds hε)
  have hsum_zero :
      Tendsto (fun n ↦
        P.real {ω | (-ρ / 2) ≤ |ρhat n ω - ρ|} +
          P.real {ω | (k n : ℝ) / (2 * (n : ℝ)) ≤
            |if hk : k n < n then
              1 - cdf μ
                (TauCeti.orderStatistic ⟨n - k n - 1, by omega⟩ (fun i : Fin n ↦ X (i : ℕ) ω)) -
              ((k n : ℝ) + 1) / ((n : ℝ) + 1)
            else 0|}) atTop (𝓝 0) := by
    simpa only [add_zero] using (hρhat (-ρ / 2) (by linarith)).add
      (tendsto_prob_abs_survival_orderStat_sub_beta_mean hindep hident hmeas hcont hk_top hkn_zero)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hsum_zero
  filter_upwards [hk8, hkn, hr_top.eventually_ge_atTop (2 * T), hb_c_le, hrate_small]
    with n hk8_n hkn_n hr2T hbc_n hrate_n
  have hkn_lt : k n < n := hkn_n.2
  have hk_pos : (0 : ℝ) < (k n : ℝ) := Nat.cast_pos.mpr hkn_n.1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (hkn_n.1.trans hkn_lt)
  let E₀ : Set Ω := {ω | ¬ ((∀ i : Fin n,
      0 < -Real.log (1 - cdf μ (X (i : ℕ) ω)) ∧
      1 < Real.exp (-Real.log (1 - cdf μ (X (i : ℕ) ω)))) ∧
      ∀ m : Fin n, TauCeti.orderStatistic m (fun i : Fin n ↦ X (i : ℕ) ω) =
        U (Real.exp (TauCeti.orderStatistic m
          (fun i : Fin n ↦ -Real.log (1 - cdf μ (X (i : ℕ) ω))))))}
  have hE₀_zero : P.real E₀ = 0 := by
    have hE₀_null : P E₀ = 0 := by
      simpa only [E₀, U, μ] using
        ae_iff.mp (ae_orderStatistic_eq_reciprocalRightTailQuantile_exp hident hmeas hcont n)
    rw [measureReal_def, hE₀_null, ENNReal.toReal_zero]
  let E₁ : Set Ω := {ω | (-ρ / 2) ≤ |ρhat n ω - ρ|}
  let E₂ : Set Ω := {ω | (k n : ℝ) / (2 * (n : ℝ)) ≤
    |if hk : k n < n then
      1 - cdf μ
        (TauCeti.orderStatistic ⟨n - k n - 1, by omega⟩ (fun i : Fin n ↦ X (i : ℕ) ω)) -
      ((k n : ℝ) + 1) / ((n : ℝ) + 1)
    else 0|}
  have hsub :
      {ω | ε ≤ if hk : k n < n then |√(k n : ℝ) *
          (wlsEviEst (k n) (ρhat n ω)
            (fun j ↦ weightedLogSpacing (fun i : Fin n ↦ X (i : ℕ) ω) (k n) j hk) -
           wlsEviEst (k n) (ρhat n ω)
            (fun j ↦ γ * stdExpSpacing X (cdf μ) n (k n) j ω))| else 0} ⊆
        E₁ ∪ (E₂ ∪ E₀) := by
    intro ω hω
    rw [Set.mem_ofPred_eq] at hω; simp only [hkn_lt, ↓reduceDIte] at hω
    by_cases h1 : ω ∈ E₁; · exact Or.inl h1
    refine Or.inr ?_; by_cases h2 : ω ∈ E₂; · exact Or.inl h2
    refine Or.inr ?_; by_contra h0
    have h0' : (∀ i : Fin n, 0 < -Real.log (1 - cdf μ (X (i : ℕ) ω)) ∧
          1 < Real.exp (-Real.log (1 - cdf μ (X (i : ℕ) ω)))) ∧
        ∀ m : Fin n, TauCeti.orderStatistic m (fun i : Fin n ↦ X (i : ℕ) ω) =
          U (Real.exp (TauCeti.orderStatistic m
            (fun i : Fin n ↦ -Real.log (1 - cdf μ (X (i : ℕ) ω))))) := by
      simpa only [E₀, Set.mem_ofPred_eq, not_not] using h0
    have hr_mem : ρhat n ω ∈ Icc (3 * ρ / 2) (ρ / 2) := by
      simp only [E₁, Set.mem_ofPred_eq, not_le] at h1
      have habs := abs_lt.mp h1; exact ⟨by linarith, by linarith⟩
    set S_thr : ℝ :=
      1 - cdf μ (TauCeti.orderStatistic ⟨n - k n - 1, by omega⟩ (fun i : Fin n ↦ X (i : ℕ) ω))
    have hE₂_lt : |S_thr - ((k n : ℝ) + 1) / ((n : ℝ) + 1)| < (k n : ℝ) / (2 * (n : ℝ)) := by
      simp only [E₂, Set.mem_ofPred_eq, hkn_lt, ↓reduceDIte, not_le] at h2
      exact h2
    have hmean_lo : (k n : ℝ) / (n : ℝ) ≤ ((k n : ℝ) + 1) / ((n : ℝ) + 1) := by
      rw [div_le_div_iff₀ hn_pos (by positivity)]
      have : (k n : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hkn_lt.le
      nlinarith
    have hmean_hi : ((k n : ℝ) + 1) / ((n : ℝ) + 1) ≤ (3 / 2) * ((k n : ℝ) / (n : ℝ)) := by
      have hk2 : (2 : ℝ) ≤ (k n : ℝ) := by exact_mod_cast (show 2 ≤ k n by omega)
      have hkn_le : (k n : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hkn_lt.le
      rw [show (3 / 2) * ((k n : ℝ) / (n : ℝ)) = (3 * (k n : ℝ)) / (2 * (n : ℝ)) by ring,
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hS_lo : (k n : ℝ) / (2 * (n : ℝ)) ≤ S_thr := by
      have h1 := (abs_lt.mp hE₂_lt).1
      linarith [show (k n : ℝ) / (n : ℝ) - (k n : ℝ) / (2 * (n : ℝ)) =
        (k n : ℝ) / (2 * (n : ℝ)) by ring]
    have hS_hi : S_thr ≤ 2 * ((k n : ℝ) / (n : ℝ)) := by
      have h2 := (abs_lt.mp hE₂_lt).2
      linarith [show (3 / 2) * ((k n : ℝ) / (n : ℝ)) + (k n : ℝ) / (2 * (n : ℝ)) =
        2 * ((k n : ℝ) / (n : ℝ)) by ring]
    have hS_pos : 0 < S_thr := lt_of_lt_of_le (by positivity) hS_lo
    set T_k : ℝ := S_thr⁻¹
    set r_n : ℝ := (n : ℝ) / (k n : ℝ)
    have hTk_lo : r_n / 2 ≤ T_k := by
      dsimp only [T_k, r_n]
      rw [div_div, show (n : ℝ) / ((k n : ℝ) * 2) = (2 * ((k n : ℝ) / (n : ℝ)))⁻¹ by
        field_simp [hk_pos.ne', hn_pos.ne']]
      exact inv_anti₀ hS_pos hS_hi
    have hTk_hi : T_k ≤ 2 * r_n := by
      dsimp only [T_k, r_n]
      rw [show 2 * ((n : ℝ) / (k n : ℝ)) = ((k n : ℝ) / (2 * (n : ℝ)))⁻¹ by
        field_simp [hk_pos.ne', hn_pos.ne']]
      exact inv_anti₀ (by positivity) hS_lo
    have hb_Tk_le : |b T_k| ≤ (2 * (2 : ℝ) ^ (-ρ)) * |b r_n| := by
      have hr_pos : 0 < r_n := div_pos hn_pos hk_pos
      have hbc := hbc_n (T_k / r_n)
        ⟨(le_div_iff₀ hr_pos).mpr (by linarith), (div_le_iff₀ hr_pos).mpr (by linarith)⟩
      rwa [div_mul_cancel₀ _ hr_pos.ne'] at hbc
    have hpt := pointwise_wlsEviEst_weightedLogSpacing_sub_exp_le
      hT (monotone_cdf μ) (cdf_le_one μ) hU_eq hT_pos hlog_bd habel_bd
      hk8_n hkn_lt hr_mem (fun i ↦ (h0'.1 i).1) h0'.2 hS_pos (by linarith)
    have hbound :
        |√(k n : ℝ) *
          (wlsEviEst (k n) (ρhat n ω)
              (fun j ↦ weightedLogSpacing (fun i : Fin n ↦ X (i : ℕ) ω) (k n) j hkn_lt) -
            wlsEviEst (k n) (ρhat n ω)
              (fun j ↦ γ * stdExpSpacing X (cdf μ) n (k n) j ω))| < ε := by
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      have h1 := mul_le_mul_of_nonneg_left hpt (Real.sqrt_nonneg (k n : ℝ))
      have h2 : √(k n : ℝ) * (M_abel * (C * |b T_k|)) ≤
          √(k n : ℝ) * (M_abel * (C * ((2 * (2 : ℝ) ^ (-ρ)) * |b r_n|))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hb_Tk_le hC.le) hM_abel.le) (Real.sqrt_nonneg _)
      have heq : √(k n : ℝ) * (M_abel * (C * ((2 * (2 : ℝ) ^ (-ρ)) * |b r_n|))) =
          K_tot * |√(k n : ℝ) * b r_n| := by
        rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]; dsimp [K_tot]; ring
      linarith
    linarith
  have hmeas_bd :=
    (measureReal_mono hsub (measure_ne_top P _)).trans ((measureReal_union_le _ _).trans
      (add_le_add le_rfl (measureReal_union_le _ _)))
  linarith [hE₀_zero]

/-- Companion `(E4) + (E10)` remainder convergence theorem taking
`HasSecondOrderSlowVariation ℓ_u b ρ` directly (without requiring `Measurable b`). -/
theorem tendsto_measureReal_abs_sqrt_mul_wlsEviEst_weightedLogSpacing_sub_exp_of_slowVar
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) (hmeas : ∀ j, Measurable (X j))
    (hcont : Continuous (cdf (P.map (X 0))))
    {ℓ_u b : ℝ → ℝ} {γ ρ : ℝ}
    (hU : IsParetoTypeTailQuantile (fun t ↦ (P.map (X 0)).quantile (1 - 1 / t)) γ ℓ_u)
    (h2nd : HasSecondOrderSlowVariation ℓ_u b ρ)
    {k : ℕ → ℕ} (hk_top : Tendsto k atTop atTop)
    (hkn_zero : Tendsto (fun n ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hb_rate : Tendsto (fun n ↦ √(k n : ℝ) * b ((n : ℝ) / (k n : ℝ))) atTop (𝓝 0))
    {ρhat : ℕ → Ω → ℝ}
    (hρhat : ∀ η : ℝ, 0 < η → Tendsto (fun n ↦ P.real {ω | η ≤ |ρhat n ω - ρ|}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦
      P.real {ω | ε ≤
        if hk : k n < n then
          |√(k n : ℝ) *
            (wlsEviEst (k n) (ρhat n ω)
              (fun j ↦ weightedLogSpacing (fun i : Fin n ↦ X (i : ℕ) ω) (k n) j hk) -
             wlsEviEst (k n) (ρhat n ω)
              (fun j ↦ γ * stdExpSpacing X (cdf (P.map (X 0))) n (k n) j ω))|
        else 0}) atTop (𝓝 0) := by
  have hU_meas : Measurable (fun t : ℝ ↦ (P.map (X 0)).quantile (1 - 1 / t)) :=
    (Measure.measurable_quantile (P.map (X 0))).comp
      (measurable_const.sub (measurable_const.div measurable_id))
  obtain ⟨b₀, hb₀_meas, hb₀_eq, h2nd₀⟩ :=
    hasSecondOrderRegularVariation_of_isParetoTypeTailQuantile_of_hasSecondOrderSlowVariation
      hU h2nd hU_meas
  rcases (hasSecondOrderSlowVariation_def _ _ _).mp h2nd with ⟨hρ, _, hb_pos, _, _⟩
  have hb_ne : ∀ᶠ x in atTop, b x ≠ 0 :=
    (eventually_gt_atTop (1 : ℝ)).mono fun x hx ↦ (hb_pos x hx).ne'
  have hb₀_rate :=
    (tendsto_sqrt_mul_congr_of_isEquivalent hb_ne hb₀_eq
      (tendsto_div_atTop_of_kn_zero hk_top hkn_zero)).mpr hb_rate
  exact tendsto_measureReal_abs_sqrt_mul_wlsEviEst_weightedLogSpacing_sub_exp hindep hident hmeas
    hcont hρ hU h2nd₀ hb₀_meas hk_top hkn_zero hb₀_rate hρhat hε

end Papers.arxiv_2110_08570
