module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanchit Chaturvedi, Jonathan Luk, "Phase
   mixing for solutions to 1D transport equation in a confining potential", arXiv:2109.12402,
   https://arxiv.org/abs/2109.12402, DOI: https://doi.org/10.3934/krm.2022002. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_12402.BulkDecay
public import Papers.arxiv_2109_12402.OriginDecay

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Quantitative Phase Mixing for 1D Linear Transport in a Confining Potential

Main quantitative phase-mixing decay theorem (Theorem 1.1) for the time derivative
$\partial_t \varphi$ of the normalized Poisson potential (Eq. (1.2)) along smooth
compactly supported solutions of the 1D linear transport equation (Eq. (1.1)) in the
quartic-perturbed confining potential $\Phi_\varepsilon(x) = \frac{x^2}{2} + \frac{\varepsilon
x^4}{2}$, from Sanchit Chaturvedi and Jonathan Luk, *Phase mixing for solutions to 1D transport
equation in a confining potential* (`arXiv:2109.12402v2`,
`Glassey.VP.210924.tex`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2109_12402.thm_main_pointwise`: pointwise $O((1 + |x|)(1 + t^2)^{-1})$ decay
  estimate for $|\partial_t \varphi(t, x)|$ for all $(t, x) \in \mathbb{R} \times \mathbb{R}$.
- `Papers.arxiv_2109_12402.thm_main_on_Icc`: uniform supremum decay estimate
  $\sup_{x \in [-R, R]} |\partial_t \varphi(t, x)| \le C (1 + t^2)^{-1} \|f_0\|_{C^2}$ on any
  compact spatial interval $[-R, R]$.
- `Papers.arxiv_2109_12402.thm_main`: uniform supremum decay estimate
  $\sup_{x \in [-\sqrt{2 c_s^{-1}}, \sqrt{2 c_s^{-1}}]} |\partial_t \varphi(t, x)| \le
  C (1 + t^2)^{-1} \|f_0\|_{C^2}$ across the spatial support of $f$.
- `Papers.arxiv_2109_12402.thm_main_unique`: combined existence and uniqueness of the linear
  transport solution $f$, uniqueness of the normalized Poisson potential $\varphi$, nonnegativity
  preservation, and uniform $O((1 + t^2)^{-1})$ decay estimate (Theorem 1.1).
- `Papers.arxiv_2109_12402.thm_main_inhabited`: non-vacuity witness showing all hypotheses of
  `thm_main_unique` are jointly satisfied on a positive smooth compactly supported transport
  solution (`annularEnergyBump`).
- `Papers.arxiv_2109_12402.thm_main_unbounded_in_x`: counterexample showing that under the
  origin normalization $\varphi(t, 0) = \partial_x \varphi(t, 0) = 0$ (Eq. (1.2)),
  $|\partial_t \varphi(t_0, x)|$ grows linearly as $x \to +\infty$ whenever
  $\int_{\mathbb{R}} v f(t_0, 0, v)\,dv \ne 0$, so $\sup_{x \in \mathbb{R}} |\partial_t \varphi|$
  is unbounded over non-compact $x \in \mathbb{R}$.
- `Papers.arxiv_2109_12402.cutoff_angle_sq_discrepancy`: verification at $\varepsilon = 0$,
  $H = 4$, $x' = 2$ that $\Phi_0(x_0(\arccos(\sqrt{\Phi_0(x')/H}), H)) = \Phi_0(x')$ while
  $\Phi_0(x_0(\arccos(\Phi_0(x')/H), H)) = 1 \ne \Phi_0(x')$.

## Source correspondence

- `Glassey.VP.210924.tex`:
  - Section 1, Theorem 1.1 (Eq. (1.2), lines 230–243) and Section 5 proof (lines 694–696):
    `Papers.arxiv_2109_12402.thm_main_pointwise`,
    `Papers.arxiv_2109_12402.thm_main_on_Icc`, `Papers.arxiv_2109_12402.thm_main`,
    `Papers.arxiv_2109_12402.thm_main_unique`, `Papers.arxiv_2109_12402.thm_main_inhabited`.

## Formalization Notes

- **Non-compact spatial supremum in Theorem 1.1 (`Glassey.VP.210924.tex`, lines 238, 241,
  and 532)**: Under the origin normalization $\varphi(t, 0) = \partial_x \varphi(t, 0) = 0$
  (Eq. (1.2)), Lemma 5.1 gives
  $\partial_t \varphi(t, x') = -\int_0^{x'}\!\int_{\mathbb{R}} v f(t, y, v)\,dv\,dy +
  x' \int_{\mathbb{R}} v f(t, 0, v)\,dv$. Integrating Proposition 5.3 over $y \in [0, x']$
  introduces the spatial factor $x'$ (overlooked at line 532). Whenever
  $\int_{\mathbb{R}} v f(t_0, 0, v)\,dv \ne 0$, $|\partial_t \varphi(t_0, x')|$ grows linearly as
  $|x'| \to \infty$ (`Papers.arxiv_2109_12402.thm_main_unbounded_in_x`); restricting $x$ to any
  compact spatial interval $[-R, R]$, including the spatial support
  $[-\sqrt{2 c_s^{-1}}, \sqrt{2 c_s^{-1}}]$ of $f$, yields the stated uniform $O((1 + t^2)^{-1})$
  decay (`Papers.arxiv_2109_12402.thm_main_on_Icc`, `Papers.arxiv_2109_12402.thm_main`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Function
open scoped ContDiff Interval Topology Real

namespace Papers.arxiv_2109_12402

/-! ### 1. Main Quantitative Phase-Mixing Decay Theorem (Theorem 1.1) -/

section MainTheorem

private lemma integrable_vel_mul_slice {g : ℝ × ℝ → ℝ} (hg_cont : Continuous g)
    {R : ℝ} (hR : ∀ x v : ℝ, R < |x| ∨ R < |v| → g (x, v) = 0) (y : ℝ) :
    Integrable (fun v : ℝ ↦ v * g (y, v)) := by
  refine Continuous.integrable_of_hasCompactSupport
    (continuous_id.mul (hg_cont.comp (continuous_const.prodMk continuous_id))) ?_
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R))
    fun v hv ↦ ?_
  by_contra hnot
  apply hv
  have hRv : R < |v| := by
    by_contra hle
    push Not at hle
    exact hnot ⟨by linarith [neg_le_abs v], by linarith [le_abs_self v]⟩
  dsimp only
  rw [hR y v (Or.inr hRv), mul_zero]

private lemma continuous_integral_vel_mul {g : ℝ × ℝ → ℝ} (hg_cont : Continuous g)
    {R : ℝ} (hR : ∀ x v : ℝ, R < |x| ∨ R < |v| → g (x, v) = 0) :
    Continuous (fun y : ℝ ↦ ∫ v : ℝ, v * g (y, v)) := by
  let M : ℝ := max R 0 + 1
  have hM_pos : 0 < M := by dsimp [M]; positivity
  have hR_lt : R < M := lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
  have heq : (fun y : ℝ ↦ ∫ v : ℝ, v * g (y, v)) =
      fun y ↦ ∫ v in (-M)..M, v * g (y, v) := funext fun y ↦ by
    rw [intervalIntegral.integral_of_le (by linarith : -M ≤ M), ← integral_Icc_eq_integral_Ioc]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun v hv ↦ ?_).symm
    have hMv : M < |v| := by
      by_contra hle
      push Not at hle
      exact hv (abs_le.mp hle)
    rw [hR y v (Or.inr (lt_trans hR_lt hMv)), mul_zero]
  rw [heq]
  have hjoint : Continuous (fun q : ℝ × ℝ ↦ q.2 * g q) := continuous_snd.mul hg_cont
  obtain ⟨B, hB⟩ := ((isCompact_Icc (a := -M) (b := M)).prod
    (isCompact_Icc (a := -M) (b := M))).exists_bound_of_continuousOn hjoint.continuousOn
  have hB_nonneg : 0 ≤ B := by
    have h0 := hB (0, 0) ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    simpa [Real.norm_eq_abs] using h0
  refine intervalIntegral.continuous_of_dominated_interval (bound := fun _ ↦ B)
    (fun y ↦ (hjoint.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (fun y ↦ ae_of_all _ fun v hv ↦ ?_)
    intervalIntegrable_const
    (ae_of_all _ fun v _ ↦ hjoint.comp (continuous_id.prodMk continuous_const))
  rw [uIoc_of_le (by linarith : -M ≤ M)] at hv
  by_cases hy : y ∈ Set.Icc (-M) M
  · exact hB (y, v) ⟨hy, ⟨hv.1.le, hv.2⟩⟩
  · have hMy : M < |y| := by
      by_contra hle
      push Not at hle
      exact hy ⟨by linarith [neg_le_abs y], by linarith [le_abs_self y]⟩
    have hg0 : g (y, v) = 0 := hR y v (Or.inl (lt_trans hR_lt hMy))
    simpa [Real.norm_eq_abs, hg0] using hB_nonneg

private lemma split_poissonPotential_time_deriv {ε : ℝ} {f : ℝ → ℝ × ℝ → ℝ}
    (hf_sol : IsLinearTransportSolution ε f)
    (hf_supp : ∀ T : ℝ, 0 ≤ T → ∃ R : ℝ,
      ∀ t ∈ Set.Icc (-T) T, ∀ x v : ℝ, R < |x| ∨ R < |v| → f t (x, v) = 0)
    (t x : ℝ) :
    deriv (fun s ↦ poissonPotential f s x) t =
      -((∫ y in (0 : ℝ)..x, ∫ v : ℝ, v * f t (y, v)) -
        x * ∫ v : ℝ, v * f t (0, v)) := by
  rw [deriv_time_poissonPotential hf_sol hf_supp t x]
  congr 1
  obtain ⟨R, hR⟩ := hf_supp |t| (abs_nonneg t)
  have hR_t : ∀ y v : ℝ, R < |y| ∨ R < |v| → f t (y, v) = 0 :=
    hR t ⟨neg_abs_le t, le_abs_self t⟩
  have hft_cont : Continuous (f t) :=
    hf_sol.contDiff.continuous.comp (continuous_const.prodMk continuous_id)
  have hpt : ∀ y : ℝ, (∫ v : ℝ, v * (f t (y, v) - f t (0, v))) =
      (∫ v : ℝ, v * f t (y, v)) - ∫ v : ℝ, v * f t (0, v) := fun y ↦ by
    have hsub : (fun v : ℝ ↦ v * (f t (y, v) - f t (0, v))) =
        fun v ↦ v * f t (y, v) - v * f t (0, v) := funext fun v ↦ mul_sub v _ _
    rw [hsub, integral_sub (integrable_vel_mul_slice hft_cont hR_t y)
      (integrable_vel_mul_slice hft_cont hR_t 0)]
  have hi1 : IntervalIntegrable (fun y : ℝ ↦ ∫ v : ℝ, v * f t (y, v)) volume 0 x :=
    (continuous_integral_vel_mul hft_cont hR_t).intervalIntegrable 0 x
  have hi2 : IntervalIntegrable (fun _ : ℝ ↦ ∫ v : ℝ, v * f t (0, v)) volume 0 x :=
    intervalIntegrable_const
  simp_rw [hpt]
  rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const, sub_zero,
    smul_eq_mul]

/-- Pointwise quantitative decay estimate for $\partial_t \varphi(t, x)$: for every $c_s > 0$,
there exists $\varepsilon_0 > 0$ such that for all $\varepsilon \in (0, \varepsilon_0]$, there
exists $C > 0$ depending only on $\varepsilon$ and $c_s$ such that for every smooth initial datum
$f_0 : \mathbb{R}^2 \to \mathbb{R}_{\ge 0}$ with $\mathrm{supp}(f_0) \subseteq
\mathcal{E}_\varepsilon(c_s)$, and for every classical linear transport solution $f$ with
$f(0) = f_0$, the normalized Poisson potential $\varphi = \mathrm{poissonPotential}\ f$ satisfies
$$|\partial_t \varphi(t, x)| \le C (1 + |x|) (1 + t^2)^{-1} \|f_0\|_{C^2}$$
for all $t, x \in \mathbb{R}$. -/
theorem thm_main_pointwise {cₛ : ℝ} (hc : 0 < cₛ) :
    ∃ ε₀ > 0, ∀ ε ∈ Set.Ioc (0 : ℝ) ε₀, ∃ C > 0,
      ∀ {f₀ : ℝ × ℝ → ℝ}, ContDiff ℝ ∞ f₀ → (∀ p, 0 ≤ f₀ p) →
        tsupport f₀ ⊆ energyShell ε cₛ →
        ∀ {f : ℝ → ℝ × ℝ → ℝ}, IsLinearTransportSolution ε f → f 0 = f₀ →
          ∀ t x : ℝ,
            |deriv (fun s ↦ poissonPotential f s x) t| ≤
              C * (1 + |x|) * (1 + t ^ 2)⁻¹ * c2SupNorm f₀ := by
  obtain ⟨ε₀, hε₀_pos, hbulk⟩ := prop_bulk_term hc
  refine ⟨ε₀, hε₀_pos, fun ε hε ↦ ?_⟩
  obtain ⟨C_bulk, hC_bulk_pos, hbulk_est⟩ := hbulk ε hε
  obtain ⟨C_zero, hC_zero_pos, hzero_est⟩ := prop_term_x_zero hε.1 hc
  refine ⟨max C_bulk C_zero, lt_max_of_lt_left hC_bulk_pos,
    fun {f₀} hf₀_cd _ hf₀_supp {f} hf_sol hf_init t x ↦ ?_⟩
  have hsupp_unif := energyShell_uniform_support_bound hε.1.le hf_sol (hf_init ▸ hf₀_supp)
  rw [split_poissonPotential_time_deriv hf_sol hsupp_unif t x, abs_neg]
  have hb1 := hbulk_est hf₀_cd hf₀_supp hf_sol hf_init t x
  have hb2 := hzero_est hf₀_cd hf₀_supp hf_sol hf_init t
  have hC1 : C_bulk ≤ max C_bulk C_zero := le_max_left _ _
  have hC2 : C_zero ≤ max C_bulk C_zero := le_max_right _ _
  have hinv_nonneg : 0 ≤ (1 + t ^ 2)⁻¹ := by positivity
  have hsup_nonneg : 0 ≤ c2SupNorm f₀ := c2SupNorm_nonneg f₀
  have hC_pos : 0 < max C_bulk C_zero := lt_max_of_lt_left hC_bulk_pos
  calc |(∫ y in (0 : ℝ)..x, ∫ v : ℝ, v * f t (y, v)) - x * ∫ v : ℝ, v * f t (0, v)|
      ≤ |∫ y in (0 : ℝ)..x, ∫ v : ℝ, v * f t (y, v)| + |x * ∫ v : ℝ, v * f t (0, v)| :=
        abs_sub _ _
    _ = |∫ y in (0 : ℝ)..x, ∫ v : ℝ, v * f t (y, v)| + |x| * |∫ v : ℝ, v * f t (0, v)| := by
        rw [abs_mul]
    _ ≤ C_bulk * (1 + t ^ 2)⁻¹ * c2SupNorm f₀ +
          |x| * (C_zero * (1 + t ^ 2)⁻¹ * c2SupNorm f₀) := by
        gcongr
    _ ≤ max C_bulk C_zero * (1 + t ^ 2)⁻¹ * c2SupNorm f₀ +
          |x| * (max C_bulk C_zero * (1 + t ^ 2)⁻¹ * c2SupNorm f₀) := by
        gcongr
    _ = max C_bulk C_zero * (1 + |x|) * (1 + t ^ 2)⁻¹ * c2SupNorm f₀ := by
        ring

/-- Uniform supremum decay estimate on any compact spatial interval $[-R, R]$: for every $c_s > 0$
and $R \ge 0$, there exists $\varepsilon_0 > 0$ such that for all
$\varepsilon \in (0, \varepsilon_0]$, there exists $C > 0$ depending only on $\varepsilon$, $c_s$,
and $R$ such that for every smooth initial datum $f_0 : \mathbb{R}^2 \to \mathbb{R}_{\ge 0}$ with
$\mathrm{supp}(f_0) \subseteq \mathcal{E}_\varepsilon(c_s)$, and for every classical linear
transport solution $f$ with $f(0) = f_0$,
$$\sup_{x \in [-R, R]} |\partial_t (\mathrm{poissonPotential}\ f)(t, x)| \le
  C (1 + t^2)^{-1} \|f_0\|_{C^2}$$
for all $t \in \mathbb{R}$. -/
theorem thm_main_on_Icc {cₛ R : ℝ} (hc : 0 < cₛ) (hR : 0 ≤ R) :
    ∃ ε₀ > 0, ∀ ε ∈ Set.Ioc (0 : ℝ) ε₀, ∃ C > 0,
      ∀ {f₀ : ℝ × ℝ → ℝ}, ContDiff ℝ ∞ f₀ → (∀ p, 0 ≤ f₀ p) →
        tsupport f₀ ⊆ energyShell ε cₛ →
        ∀ {f : ℝ → ℝ × ℝ → ℝ}, IsLinearTransportSolution ε f → f 0 = f₀ →
          ∀ t : ℝ,
            sSup ((fun x : ℝ ↦ |deriv (fun s ↦ poissonPotential f s x) t|) ''
              Set.Icc (-R) R) ≤
              C * (1 + t ^ 2)⁻¹ * c2SupNorm f₀ := by
  obtain ⟨ε₀, hε₀_pos, hpt⟩ := thm_main_pointwise hc
  refine ⟨ε₀, hε₀_pos, fun ε hε ↦ ?_⟩
  obtain ⟨C₀, hC₀_pos, hpt_est⟩ := hpt ε hε
  refine ⟨C₀ * (1 + R), by positivity,
    fun {f₀} hf₀_cd hf₀_nonneg hf₀_supp {f} hf_sol hf_init t ↦ ?_⟩
  have hne : ((fun x : ℝ ↦ |deriv (fun s ↦ poissonPotential f s x) t|) ''
      Set.Icc (-R) R).Nonempty :=
    ⟨|deriv (fun s ↦ poissonPotential f s 0) t|, 0, ⟨by linarith, hR⟩, rfl⟩
  refine csSup_le hne ?_
  rintro _ ⟨x, hx, rfl⟩
  have hx_abs : |x| ≤ R := abs_le.mpr hx
  have hinv_nonneg : 0 ≤ (1 + t ^ 2)⁻¹ := by positivity
  have hsup_nonneg : 0 ≤ c2SupNorm f₀ := c2SupNorm_nonneg f₀
  calc |deriv (fun s ↦ poissonPotential f s x) t|
      ≤ C₀ * (1 + |x|) * (1 + t ^ 2)⁻¹ * c2SupNorm f₀ :=
        hpt_est hf₀_cd hf₀_nonneg hf₀_supp hf_sol hf_init t x
    _ ≤ C₀ * (1 + R) * (1 + t ^ 2)⁻¹ * c2SupNorm f₀ := by
        gcongr

/-- Main quantitative phase-mixing theorem (Theorem 1.1): for every $c_s > 0$, there exists
$\varepsilon_0 > 0$ such that for all $\varepsilon \in (0, \varepsilon_0]$, there exists $C > 0$
depending only on $\varepsilon$ and $c_s$ such that for every smooth initial datum
$f_0 : \mathbb{R}^2 \to \mathbb{R}_{\ge 0}$ with $\mathrm{supp}(f_0) \subseteq
\mathcal{E}_\varepsilon(c_s)$, and for every classical linear transport solution $f$ with
$f(0) = f_0$, the normalized Poisson potential $\varphi = \mathrm{poissonPotential}\ f$ satisfies
$$\sup_{x \in [-\sqrt{2 c_s^{-1}}, \sqrt{2 c_s^{-1}}]} |\partial_t \varphi(t, x)| \le
  C (1 + t^2)^{-1} \|f_0\|_{C^2}$$
for all $t \in \mathbb{R}$. -/
theorem thm_main {cₛ : ℝ} (hc : 0 < cₛ) :
    ∃ ε₀ > 0, ∀ ε ∈ Set.Ioc (0 : ℝ) ε₀, ∃ C > 0,
      ∀ {f₀ : ℝ × ℝ → ℝ}, ContDiff ℝ ∞ f₀ → (∀ p, 0 ≤ f₀ p) →
        tsupport f₀ ⊆ energyShell ε cₛ →
        ∀ {f : ℝ → ℝ × ℝ → ℝ}, IsLinearTransportSolution ε f → f 0 = f₀ →
          ∀ t : ℝ,
            sSup ((fun x : ℝ ↦ |deriv (fun s ↦ poissonPotential f s x) t|) ''
              Set.Icc (-Real.sqrt (2 * cₛ⁻¹)) (Real.sqrt (2 * cₛ⁻¹))) ≤
              C * (1 + t ^ 2)⁻¹ * c2SupNorm f₀ :=
  thm_main_on_Icc hc (Real.sqrt_nonneg _)

/-- Full well-posedness and quantitative phase-mixing decay statement (Theorem 1.1,
Eq. (1.2)): for every $c_s > 0$ and $R \ge 0$, there exists $\varepsilon_0 > 0$ such that
for all $\varepsilon \in (0, \varepsilon_0]$, there exists $C > 0$ depending only on
$\varepsilon$, $c_s$, and $R$ such that for every smooth $f_0 : \mathbb{R}^2 \to \mathbb{R}_{\ge 0}$
with $\mathrm{supp}(f_0) \subseteq \mathcal{E}_\varepsilon(c_s)$:
1. there exists a unique classical linear transport solution $f$ with $f(0) = f_0$;
2. $f(t, x, v) \ge 0$ for all $(t, x, v)$;
3. any solution $\varphi$ to $\partial_{xx}^2 \varphi(t, x) = \int_{\mathbb{R}} f(t, x, v)\,dv$,
   $\varphi(t, 0) = \partial_x \varphi(t, 0) = 0$ equals $\mathrm{poissonPotential}\ f$ and
   satisfies $\sup_{x \in [-R, R]} |\partial_t \varphi(t, x)| \le C (1 + t^2)^{-1} \|f_0\|_{C^2}$
   for all $t \in \mathbb{R}$. -/
theorem thm_main_unique {cₛ R : ℝ} (hc : 0 < cₛ) (hR : 0 ≤ R) :
    ∃ ε₀ > 0, ∀ ε ∈ Set.Ioc (0 : ℝ) ε₀, ∃ C > 0,
      ∀ {f₀ : ℝ × ℝ → ℝ}, ContDiff ℝ ∞ f₀ → (∀ p, 0 ≤ f₀ p) →
        tsupport f₀ ⊆ energyShell ε cₛ →
        (∃! f : ℝ → ℝ × ℝ → ℝ, IsLinearTransportSolution ε f ∧ f 0 = f₀) ∧
        ∀ {f : ℝ → ℝ × ℝ → ℝ}, IsLinearTransportSolution ε f → f 0 = f₀ →
          (∀ t p, 0 ≤ f t p) ∧
          (∀ {φ : ℝ → ℝ → ℝ},
            (∀ t, Differentiable ℝ (φ t)) →
            (∀ t, Differentiable ℝ (deriv (φ t))) →
            (∀ t, φ t 0 = 0) →
            (∀ t, deriv (φ t) 0 = 0) →
            (∀ t x, deriv (deriv (φ t)) x = ∫ v : ℝ, f t (x, v)) →
            φ = poissonPotential f) ∧
          ∀ t : ℝ,
            sSup ((fun x : ℝ ↦ |deriv (fun s ↦ poissonPotential f s x) t|) ''
              Set.Icc (-R) R) ≤
              C * (1 + t ^ 2)⁻¹ * c2SupNorm f₀ := by
  obtain ⟨ε₀, hε₀_pos, hdec⟩ := thm_main_on_Icc hc hR
  refine ⟨ε₀, hε₀_pos, fun ε hε ↦ ?_⟩
  obtain ⟨C, hC_pos, hdec_est⟩ := hdec ε hε
  refine ⟨C, hC_pos, fun {f₀} hf₀_cd hf₀_nonneg hf₀_supp ↦ ?_⟩
  refine ⟨exists_unique_isLinearTransportSolution_of_energyShell hε.1.le hc hf₀_cd hf₀_supp,
    fun {f} hf_sol hf_init ↦ ?_⟩
  refine ⟨fun t p ↦ isLinearTransportSolution_nonneg hε.1.le hf_sol (hf_init ▸ hf₀_nonneg) t p,
    fun {φ} hφ_d hφ'_d hφ₀ hφ'₀ hφ_eq ↦ ?_,
    hdec_est hf₀_cd hf₀_nonneg hf₀_supp hf_sol hf_init⟩
  ext t x
  have hft_cont : Continuous (f t) :=
    hf_sol.contDiff.continuous.comp (continuous_const.prodMk continuous_id)
  have hft_cs : HasCompactSupport (f t) :=
    (isCompact_energyShell hε.1.le hc).of_isClosed_subset (isClosed_tsupport (f t))
      (tsupport_isLinearTransportSolution_subset hε.1.le hf_sol (hf_init ▸ hf₀_supp) t)
  exact poissonPotential_unique hft_cont hft_cs (hφ_d t) (hφ'_d t) (hφ₀ t) (hφ'₀ t) (hφ_eq t) x

end MainTheorem

/-! ### 2. Intended-Domain Non-Vacuity Witness and Errata Counterexamples -/

section NonVacuityAndCounterexamples

/-- Intended-domain non-vacuity witness for `thm_main`: at $c_s = 1 / 4$, for any
$\varepsilon \in (0, \min(\varepsilon_0, 1)]$, the smooth compactly supported positive bump
$f_0 = \mathrm{annularEnergyBump}$ and its exact transport evolution
$f = \mathrm{transportSolution}\ \varepsilon\ f_0$ satisfy all hypotheses of `thm_main`
nontrivially (`f 0 (0, 1) = 1 > 0` and `1 ≤ c2SupNorm f₀`), and the decay conclusion holds. -/
theorem thm_main_inhabited :
    ∃ ε₀ > 0, ∀ ε ∈ Set.Ioc (0 : ℝ) (min ε₀ 1),
      let f₀ : ℝ × ℝ → ℝ := annularEnergyBump
      let f : ℝ → ℝ × ℝ → ℝ := transportSolution ε f₀
      ContDiff ℝ ∞ f₀ ∧
      (∀ p, 0 ≤ f₀ p) ∧
      tsupport f₀ ⊆ energyShell ε (1 / 4) ∧
      IsLinearTransportSolution ε f ∧
      f 0 = f₀ ∧
      f 0 (0, 1) = 1 ∧
      1 ≤ c2SupNorm f₀ ∧
      ∃ C > 0, ∀ t : ℝ,
        sSup ((fun x : ℝ ↦ |deriv (fun s ↦ poissonPotential f s x) t|) ''
          Set.Icc (-Real.sqrt (2 * (1 / 4 : ℝ)⁻¹)) (Real.sqrt (2 * (1 / 4 : ℝ)⁻¹))) ≤
          C * (1 + t ^ 2)⁻¹ * c2SupNorm f₀ := by
  obtain ⟨ε₀, hε₀_pos, hmain⟩ := thm_main (cₛ := 1 / 4) (by norm_num)
  refine ⟨ε₀, hε₀_pos, fun ε hε ↦ ?_⟩
  have hε_in : ε ∈ Set.Ioc (0 : ℝ) ε₀ := ⟨hε.1, le_trans hε.2 (min_le_left _ _)⟩
  have hε_unit : ε ∈ Set.Icc (0 : ℝ) 1 := ⟨hε.1.le, le_trans hε.2 (min_le_right _ _)⟩
  obtain ⟨C, hC_pos, hbound⟩ := hmain ε hε_in
  have hsupp_tsupp : tsupport annularEnergyBump ⊆ energyShell ε (1 / 4) :=
    closure_minimal (support_annularEnergyBump_subset_energyShell hε_unit)
      (isCompact_energyShell hε.1.le (by norm_num)).isClosed
  refine ⟨contDiff_annularEnergyBump, annularEnergyBump_nonneg, hsupp_tsupp,
    isLinearTransportSolution_transportSolution hε.1.le (by norm_num)
      contDiff_annularEnergyBump hsupp_tsupp,
    transportSolution_zero hε.1.le annularEnergyBump,
    by rw [transportSolution_zero hε.1.le, annularEnergyBump_eval_pos], ?_,
    C, hC_pos, hbound contDiff_annularEnergyBump annularEnergyBump_nonneg hsupp_tsupp
      (isLinearTransportSolution_transportSolution hε.1.le (by norm_num)
        contDiff_annularEnergyBump hsupp_tsupp)
      (transportSolution_zero hε.1.le annularEnergyBump)⟩
  have hle := abs_le_c2SupNorm hasCompactSupport_annularEnergyBump contDiff_annularEnergyBump
    (a := 0) (b := 0) (by norm_num) (0, 1)
  rw [partialDerivXY_zero_zero, annularEnergyBump_eval_pos, abs_one] at hle
  exact hle

/-- Counterexample demonstrating that under the origin normalization
$\varphi(t, 0) = \partial_x \varphi(t, 0) = 0$ (Eq. (1.2)), $\sup_{x \in \mathbb{R}}
|\partial_t \varphi(t_0, x)|$ is unbounded over non-compact $x \in \mathbb{R}$: at $c_s = 1 / 4$
and $\varepsilon = 1 / 10$, there exist a smooth nonnegative initial datum $f_0$ supported in
$\mathcal{E}_{1/10}(1/4)$, the unique classical linear transport solution
$f = \mathrm{transportSolution}\ (1/10)\ f_0$, and a time $t_0 > 0$ such that for every
$M > 0$ there exists $x' > 0$ with $M < |\partial_t (\mathrm{poissonPotential}\ f)(t_0, x')|$. -/
theorem thm_main_unbounded_in_x :
    ∃ (f₀ : ℝ × ℝ → ℝ) (f : ℝ → ℝ × ℝ → ℝ) (t₀ : ℝ),
      ContDiff ℝ ∞ f₀ ∧
      (∀ p, 0 ≤ f₀ p) ∧
      tsupport f₀ ⊆ energyShell (1 / 10) (1 / 4) ∧
      IsLinearTransportSolution (1 / 10) f ∧
      f 0 = f₀ ∧
      0 < t₀ ∧
      ∀ M : ℝ, ∃ x' : ℝ, 0 < x' ∧ M < |deriv (fun s ↦ poissonPotential f s x') t₀| := by
  let ε : ℝ := 1 / 10
  have hε : 0 ≤ ε := by norm_num
  have hc : (0 : ℝ) < 1 / 4 := by norm_num
  let Q₀ : ℝ := -Real.pi / 2 + Real.pi / 68
  let p₀ : ℝ × ℝ := phaseFromActionAngle ε (Q₀, 1)
  have hQ₀_half : Q₀ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    dsimp [Q₀]
    constructor <;> linarith [Real.pi_pos]
  have hQ₀_neg_pi : -Real.pi < Q₀ ∧ Q₀ < 0 := by
    dsimp [Q₀]
    constructor <;> linarith [Real.pi_pos]
  have hp₀_x : 0 < p₀.1 := by
    dsimp [p₀]
    exact xFromQK_pos_of_mem_Ioo hε zero_lt_one hQ₀_half
  have hp₀_v : p₀.2 < 0 := by
    change vFromQK ε Q₀ 1 < 0
    have hpos_v : 0 < vFromQK ε (-Q₀) 1 :=
      vFromQK_pos_of_mem_Ioo hε zero_lt_one
        ⟨by linarith [hQ₀_neg_pi.2], by linarith [hQ₀_neg_pi.1]⟩
    have hv_eq : vFromQK ε Q₀ 1 = -vFromQK ε (-Q₀) 1 := by
      have h1 := vFromQK_neg hε Q₀ zero_lt_one
      linarith
    linarith
  have hp₀_H : hamiltonian ε p₀.1 p₀.2 = 1 := by
    dsimp [p₀]
    exact hamiltonian_phaseFromActionAngle hε Q₀ zero_le_one
  let U : Set (ℝ × ℝ) :=
    ((fun p : ℝ × ℝ ↦ hamiltonian ε p.1 p.2) ⁻¹' Set.Ioi (1 / 4 : ℝ) ∩
      (fun p : ℝ × ℝ ↦ hamiltonian ε p.1 p.2) ⁻¹' Set.Iio 4) ∩
      (Prod.fst ⁻¹' Set.Ioi (0 : ℝ))
  have hU_open : IsOpen U := by
    have hH_cont : Continuous (fun p : ℝ × ℝ ↦ hamiltonian ε p.1 p.2) :=
      (contDiff_hamiltonian ε (n := ∞)).continuous
    exact ((isOpen_Ioi.preimage hH_cont).inter (isOpen_Iio.preimage hH_cont)).inter
      (isOpen_Ioi.preimage continuous_fst)
  have hp₀_U : p₀ ∈ U := by
    refine ⟨⟨?_, ?_⟩, hp₀_x⟩
    · change (1 / 4 : ℝ) < hamiltonian ε p₀.1 p₀.2
      linarith
    · change hamiltonian ε p₀.1 p₀.2 < 4
      linarith
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU_open p₀ hp₀_U
  let b : ContDiffBump p₀ := ⟨r / 2, r, half_pos hr_pos, half_lt_self hr_pos⟩
  let f₀ : ℝ × ℝ → ℝ := b
  let f : ℝ → ℝ × ℝ → ℝ := transportSolution ε f₀
  let t₀ : ℝ := (Real.pi / 68) / frequency ε 1
  have hfreq1_pos : 0 < frequency ε 1 := lt_of_lt_of_le zero_lt_one (one_le_frequency hε 1)
  have ht₀_pos : 0 < t₀ := div_pos (by positivity) hfreq1_pos
  have hf₀_cd : ContDiff ℝ ∞ f₀ := by
    change ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) (b : ℝ × ℝ → ℝ)
    exact b.contDiff
  have hf₀_nonneg : ∀ p, 0 ≤ f₀ p := fun p ↦ b.nonneg
  have hsupp_U : Function.support f₀ ⊆ U := by
    intro p hp
    have hb_mem : p ∈ Metric.ball p₀ r := by
      rw [← b.support_eq]
      exact hp
    exact hr_sub hb_mem
  have hsupp_shell : tsupport f₀ ⊆ energyShell ε (1 / 4) := by
    refine closure_minimal (fun p hp ↦ ?_) (isCompact_energyShell hε hc).isClosed
    have hpU := hsupp_U hp
    rw [mem_energyShell_iff]
    refine ⟨hpU.1.1.le, ?_⟩
    have h4 : (1 / 4 : ℝ)⁻¹ = 4 := by norm_num
    rw [h4]
    exact hpU.1.2.le
  have hf_sol : IsLinearTransportSolution ε f :=
    isLinearTransportSolution_transportSolution hε hc hf₀_cd hsupp_shell
  have hf_init : f 0 = f₀ := transportSolution_zero hε f₀
  have hf_pos_x : ∀ t p, 0 < f t p → 0 < (characteristicFlow ε t p).1 := by
    intro t p hp_pos
    change 0 < transportSolution ε f₀ t p at hp_pos
    rw [transportSolution_apply] at hp_pos
    have hmem_supp : characteristicFlow ε t p ∈ Function.support f₀ :=
      Function.mem_support.mpr hp_pos.ne'
    exact (hsupp_U hmem_supp).2
  have hv_nonneg_zero : ∀ v : ℝ, 0 ≤ v → f t₀ (0, v) = 0 := by
    intro v hv
    by_cases hv0 : v = 0
    · subst hv0
      change transportSolution ε f₀ t₀ (0, 0) = 0
      rw [transportSolution_apply, characteristicFlow_zero_pt]
      by_contra hne
      have hmem := hsupp_U (Function.mem_support.mpr hne)
      exact lt_irrefl (0 : ℝ) hmem.2
    · have hv_pos : 0 < v := lt_of_le_of_ne hv (Ne.symm hv0)
      by_cases hshell : (0, v) ∈ energyShell ε (1 / 4)
      · have hK_bounds : (1 / 4 : ℝ) ≤ hamiltonian ε 0 v ∧ hamiltonian ε 0 v ≤ 4 := by
          rw [mem_energyShell_iff] at hshell
          have h4 : (1 / 4 : ℝ)⁻¹ = 4 := by norm_num
          exact ⟨hshell.1, h4 ▸ hshell.2⟩
        let K : ℝ := hamiltonian ε 0 v
        have hK_pos : 0 < K := by linarith [hK_bounds.1]
        have hK_eq : K = v ^ 2 / 2 := by
          simp [K, hamiltonian_apply]
        have hsqrt_K : Real.sqrt (2 * K) = v := by
          rw [hK_eq, show 2 * (v ^ 2 / 2) = v ^ 2 by ring, Real.sqrt_sq hv_pos.le]
        have hpt_eq : phaseFromActionAngle ε (Real.pi / 2, K) = (0, v) := by
          rw [phaseFromActionAngle_apply, xFromQK_pi_div_two hε hK_pos,
            vFromQK_pi_div_two hε hK_pos, hsqrt_K]
        have hflow_eq : characteristicFlow ε t₀ (0, v) =
            phaseFromActionAngle ε (Real.pi / 2 + frequency ε K * t₀, K) := by
          rw [← hpt_eq, characteristicFlow_phaseFromActionAngle hε t₀ (Real.pi / 2) hK_pos]
        have hfreqK_le : frequency ε K ≤ 17 := by
          have hle := frequency_le_of_le hε hK_pos.le hK_bounds.2
          dsimp [ε] at hle
          linarith
        have hfreqK_pos : 0 < frequency ε K := lt_of_lt_of_le zero_lt_one (one_le_frequency hε K)
        have hshift_pos : 0 < frequency ε K * t₀ := mul_pos hfreqK_pos ht₀_pos
        have hshift_le : frequency ε K * t₀ ≤ Real.pi / 4 := by
          dsimp [t₀]
          have h1 : frequency ε K * (Real.pi / 68) ≤ 17 * (Real.pi / 68) := by
            nlinarith [Real.pi_pos]
          have h2 : 17 * (Real.pi / 68) / frequency ε 1 ≤ 17 * (Real.pi / 68) / 1 :=
            div_le_div_of_nonneg_left (by positivity) zero_lt_one (one_le_frequency hε 1)
          calc frequency ε K * (Real.pi / 68 / frequency ε 1)
              = frequency ε K * (Real.pi / 68) / frequency ε 1 := by ring
            _ ≤ 17 * (Real.pi / 68) / frequency ε 1 :=
                div_le_div_of_nonneg_right h1 hfreq1_pos.le
            _ ≤ 17 * (Real.pi / 68) / 1 := h2
            _ = Real.pi / 4 := by ring
        have hQ'_half : Real.pi / 2 + frequency ε K * t₀ - Real.pi ∈
            Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
          constructor <;> linarith [Real.pi_pos]
        have hx_neg : (characteristicFlow ε t₀ (0, v)).1 < 0 := by
          rw [hflow_eq, phaseFromActionAngle_apply]
          have hadd : Real.pi / 2 + frequency ε K * t₀ =
              (Real.pi / 2 + frequency ε K * t₀ - Real.pi) + Real.pi := by ring
          rw [hadd, xFromQK_add_pi hε (Real.pi / 2 + frequency ε K * t₀ - Real.pi) hK_pos]
          linarith [xFromQK_pos_of_mem_Ioo hε hK_pos hQ'_half]
        by_contra hne
        have hpos_val : 0 < f t₀ (0, v) :=
          lt_of_le_of_ne (transportSolution_nonneg ε hf₀_nonneg t₀ (0, v)) (Ne.symm hne)
        linarith [hf_pos_x t₀ (0, v) hpos_val]
      · exact transportSolution_eq_zero_of_notMem_energyShell hε hsupp_shell t₀ hshell
  let vStar : ℝ := -Real.sqrt 2
  have hvStar_eval : f t₀ (0, vStar) = 1 := by
    have hpt_neg : phaseFromActionAngle ε (-(Real.pi / 2), 1) = (0, vStar) := by
      rw [phaseFromActionAngle_apply, xFromQK_neg_pi_div_two hε zero_lt_one,
        vFromQK_neg_pi_div_two hε zero_lt_one]
      simp [vStar]
    have hflow_p₀ : characteristicFlow ε t₀ (0, vStar) = p₀ := by
      rw [← hpt_neg, characteristicFlow_phaseFromActionAngle hε t₀ (-(Real.pi / 2)) zero_lt_one]
      congr 1
      ext
      · dsimp [Q₀, t₀]
        field_simp [hfreq1_pos.ne']
      · rfl
    change transportSolution ε f₀ t₀ (0, vStar) = 1
    rw [transportSolution_apply, hflow_p₀]
    exact b.one_of_mem_closedBall (Metric.mem_closedBall_self (half_pos hr_pos).le)
  have hI₀_neg : ∫ v : ℝ, v * f t₀ (0, v) < 0 := by
    have hft₀_cont : Continuous (f t₀) :=
      hf_sol.contDiff.continuous.comp (continuous_const.prodMk continuous_id)
    have hsupp_unif := energyShell_uniform_support_bound hε hf_sol (hf_init ▸ hsupp_shell)
    obtain ⟨R, hR⟩ := hsupp_unif |t₀| (abs_nonneg t₀)
    have hR_t₀ := hR t₀ ⟨neg_abs_le t₀, le_abs_self t₀⟩
    have hint_neg : Integrable (fun v : ℝ ↦ -(v * f t₀ (0, v))) :=
      (integrable_vel_mul_slice hft₀_cont hR_t₀ 0).neg
    have hnonneg_neg : ∀ v : ℝ, 0 ≤ -(v * f t₀ (0, v)) := fun v ↦ by
      by_cases hv : 0 ≤ v
      · simp [hv_nonneg_zero v hv]
      · push Not at hv
        have hf_nn : 0 ≤ f t₀ (0, v) := transportSolution_nonneg ε hf₀_nonneg t₀ (0, v)
        have hmul : v * f t₀ (0, v) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hv.le hf_nn
        linarith
    have hcont_neg : Continuous (fun v : ℝ ↦ -(v * f t₀ (0, v))) :=
      (continuous_id.mul (hft₀_cont.comp (continuous_const.prodMk continuous_id))).neg
    have hpos_vStar : 0 < -(vStar * f t₀ (0, vStar)) := by
      rw [hvStar_eval, mul_one]
      dsimp [vStar]
      linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
    have hpos_int : 0 < ∫ v : ℝ, -(v * f t₀ (0, v)) :=
      (integral_pos_iff_support_of_nonneg hnonneg_neg hint_neg).mpr
        (IsOpen.measure_pos volume hcont_neg.isOpen_support
          ⟨vStar, Function.mem_support.mpr hpos_vStar.ne'⟩)
    rw [integral_neg] at hpos_int
    linarith
  refine ⟨f₀, f, t₀, hf₀_cd, hf₀_nonneg, hsupp_shell, hf_sol, hf_init, ht₀_pos, fun M ↦ ?_⟩
  have hsupp_unif := energyShell_uniform_support_bound hε hf_sol (hf_init ▸ hsupp_shell)
  have hft₀_supp : tsupport (f t₀) ⊆ energyShell ε (1 / 4) :=
    tsupport_isLinearTransportSolution_subset hε hf_sol (hf_init ▸ hsupp_shell) t₀
  let C_box : ℝ := 4 * (2 * (1 / 4 : ℝ)⁻¹) * Real.sqrt (2 * (1 / 4 : ℝ)⁻¹) * c2SupNorm f₀
  have hC_box_nonneg : 0 ≤ C_box := by
    dsimp [C_box]
    have hsup := c2SupNorm_nonneg f₀
    positivity
  let α : ℝ := -∫ v : ℝ, v * f t₀ (0, v)
  have hα_pos : 0 < α := neg_pos.mpr hI₀_neg
  let x' : ℝ := (max M 0 + C_box + 1) / α
  have hx'_pos : 0 < x' := div_pos (by linarith [le_max_right M 0, hC_box_nonneg]) hα_pos
  refine ⟨x', hx'_pos, ?_⟩
  have hbox : |∫ y in (0 : ℝ)..x', ∫ v : ℝ, v * f t₀ (y, v)| ≤ C_box := by
    have hf₀_cs : HasCompactSupport f₀ :=
      (isCompact_energyShell hε hc).of_isClosed_subset (isClosed_tsupport f₀) hsupp_shell
    refine abs_integral_vel_mul_le_of_energyShell hε hc hft₀_supp
      (c2SupNorm_nonneg f₀) (fun p ↦ ?_) x'
    change |transportSolution ε f₀ t₀ p| ≤ c2SupNorm f₀
    rw [transportSolution_apply, ← partialDerivXY_zero_zero f₀]
    exact abs_le_c2SupNorm hf₀_cs hf₀_cd (a := 0) (b := 0) (by norm_num)
      (characteristicFlow ε t₀ p)
  rw [split_poissonPotential_time_deriv hf_sol hsupp_unif t₀ x', abs_neg]
  have htri : x' * α ≤
      |(∫ y in (0 : ℝ)..x', ∫ v : ℝ, v * f t₀ (y, v)) - x' * ∫ v : ℝ, v * f t₀ (0, v)| +
        |∫ y in (0 : ℝ)..x', ∫ v : ℝ, v * f t₀ (y, v)| := by
    have heq : x' * α =
        ((∫ y in (0 : ℝ)..x', ∫ v : ℝ, v * f t₀ (y, v)) - x' * ∫ v : ℝ, v * f t₀ (0, v)) -
          (∫ y in (0 : ℝ)..x', ∫ v : ℝ, v * f t₀ (y, v)) := by
      dsimp [α]
      ring
    calc x' * α
        = |((∫ y in (0 : ℝ)..x', ∫ v : ℝ, v * f t₀ (y, v)) - x' * ∫ v : ℝ, v * f t₀ (0, v)) -
            (∫ y in (0 : ℝ)..x', ∫ v : ℝ, v * f t₀ (y, v))| := by
          rw [← heq, abs_of_pos (mul_pos hx'_pos hα_pos)]
      _ ≤ |(∫ y in (0 : ℝ)..x', ∫ v : ℝ, v * f t₀ (y, v)) -
            x' * ∫ v : ℝ, v * f t₀ (0, v)| +
            |∫ y in (0 : ℝ)..x', ∫ v : ℝ, v * f t₀ (y, v)| := abs_sub _ _
  have hx'α : x' * α = max M 0 + C_box + 1 := by
    dsimp [x']
    exact div_mul_cancel₀ _ hα_pos.ne'
  linarith [le_max_left M 0]

/-- Verification of the cutoff-angle square-root discrepancy in Section 5.2
(Proposition 5.7, lines 652 and 663): at $\varepsilon = 0$, $H = 4$, and $x' = 2$,
$\Phi_0(x') = 2$, so $\arccos(\sqrt{\Phi_0(x') / H}) = \pi / 4$ maps to
$\Phi_0(x_0(\pi / 4, 4)) = 2 = \Phi_0(x')$, whereas $\arccos(\Phi_0(x') / H) = \pi / 3$ maps to
$\Phi_0(x_0(\pi / 3, 4)) = 1 \ne \Phi_0(x')$. -/
theorem cutoff_angle_sq_discrepancy :
    confiningPotential 0
        (xFromChiH 0 (Real.arccos (Real.sqrt (confiningPotential 0 2 / 4))) 4) =
      confiningPotential 0 2 ∧
    confiningPotential 0
        (xFromChiH 0 (Real.arccos (confiningPotential 0 2 / 4)) 4) = 1 ∧
    confiningPotential 0
        (xFromChiH 0 (Real.arccos (confiningPotential 0 2 / 4)) 4) ≠
      confiningPotential 0 2 := by
  have hphi2 : confiningPotential 0 2 = 2 := by
    simp [confiningPotential_apply]
    norm_num
  have hcos1 : Real.cos (Real.arccos (Real.sqrt (confiningPotential 0 2 / 4))) =
      Real.sqrt (1 / 2) := by
    rw [hphi2, show (2 : ℝ) / 4 = 1 / 2 by norm_num, Real.cos_arccos]
    · linarith [Real.sqrt_nonneg (1 / 2 : ℝ)]
    · have h1 : Real.sqrt (1 / 2) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by norm_num)
      simpa using h1
  have hcos2 : Real.cos (Real.arccos (confiningPotential 0 2 / 4)) = 1 / 2 := by
    rw [hphi2, show (2 : ℝ) / 4 = 1 / 2 by norm_num, Real.cos_arccos (by norm_num) (by norm_num)]
  have h1 : confiningPotential 0
      (xFromChiH 0 (Real.arccos (Real.sqrt (confiningPotential 0 2 / 4))) 4) = 2 := by
    rw [confiningPotential_xFromChiH le_rfl _ (by norm_num), hcos1, Real.sq_sqrt (by norm_num)]
    norm_num
  have h2 : confiningPotential 0
      (xFromChiH 0 (Real.arccos (confiningPotential 0 2 / 4)) 4) = 1 := by
    rw [confiningPotential_xFromChiH le_rfl _ (by norm_num), hcos2]
    norm_num
  exact ⟨h1.trans hphi2.symm, h2, by rw [h2, hphi2]; norm_num⟩

end NonVacuityAndCounterexamples

end Papers.arxiv_2109_12402
