module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amine Allouah, Achraf Bahamou, and Omar Besbes, "Optimal Pricing with a Single Point",
arXiv:2103.05611 (v2), https://arxiv.org/abs/2103.05611. Original paper copyright (c) 2021 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2103_05611.NatureReduction

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Deterministic Inner Infimum Reduction and Regular Case ($\alpha = 0$)

This module formalizes the general inner infimum reduction (`thm:deterministic_perf_pb`) and the
regular ($\alpha = 0$) deterministic pricing solution (`ratio_alpha_properties`, `r3_properties`,
and `thm:deterministic_perf_close` for $\alpha = 0$) from Section 4 and Appendix D of Amine
Allouah, Achraf Bahamou, and Omar Besbes, *Optimal Pricing with a Single Point*
(`arXiv:2103.05611v2`).

## Main definitions

* `Papers.arxiv_2103_05611.muAlpha`, `Papers.arxiv_2103_05611.detPbRightConst`,
  `Papers.arxiv_2103_05611.detRatioPb`: closed-form inner worst-case deterministic ratio
  (`thm:deterministic_perf_pb`).
* `Papers.arxiv_2103_05611.regRatio1`, `Papers.arxiv_2103_05611.regRatio2`,
  `Papers.arxiv_2103_05611.regRatio3`: regime ratios $R_1, R_2, R_3$ for regular ($\alpha = 0$)
  distributions.
* `Papers.arxiv_2103_05611.optDetPriceRegular`,
  `Papers.arxiv_2103_05611.optDetRatioRegular`: optimal deterministic posted price and maximin
  competitive ratio for regular distributions ($\alpha = 0$).

## Main results

* `Papers.arxiv_2103_05611.maximinRatio_detMechSet_eq_sSup_detRatioPb`,
  `Papers.arxiv_2103_05611.maximinRatio_detMechSet_regular_eq_sSup`: inner infimum reduction
  (`thm:deterministic_perf_pb`, general and $\alpha = 0$).
* `Papers.arxiv_2103_05611.ratio_regular_properties`: inequalities and monotonicity of
  $R_1, R_2, R_3$ corresponding to `ratio_alpha_properties`/`r3_properties` at $\alpha = 0$ (and
  repairing the `v1` `ratio_regular_properties` crossing conditions).
* `Papers.arxiv_2103_05611.maximinRatio_detMechSet_regular`,
  `Papers.arxiv_2103_05611.worstCaseRatio_optDetPriceRegular`: closed-form maximin ratio and
  attainment for regular distributions (`thm:deterministic_perf_close`, $\alpha = 0$).

## Formalization notes

* In `thm:deterministic_perf_pb` (`Main_MS_paper_R1.tex:2907--2920`) and `eq:main_deterministic_red`
  (`l. 1665`), $\alpha^{\alpha/(\alpha - 1)}$ at $\alpha = 1$ is understood by its continuous
  $\alpha \to 1^-$ limit $e$, and at $p = 1$ the continuous left-hand limit $q$ replaces
  $\overline{H}_\alpha(1 \mid (1, 1), (1, q)) = 1$; both boundary conventions are encoded in
  `detPbRightConst` and `detRatioPb`.
* `v2` (`l. 2950--2967`) replaced the `v1` lemma `ratio_regular_properties` with
  `ratio_alpha_properties` and `r3_properties` (giving the sharp crossing $\hat{q}_0 = 1/4$);
  `ratio_regular_properties` retains the explicit $\alpha = 0$ formulation with sharp conditions
  ($q \ge (3 - \sqrt{5})/2$ for $\forall p \in [q, 1], R_3 \le R_2$, and
  $R_1 \le R_2 \iff p \ge 2\sqrt{q}/(1 + \sqrt{q})$).
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology

namespace Papers.arxiv_2103_05611

/-! ### Deterministic inner infimum (`thm:deterministic_perf_pb`) -/

/-- Critical lower-regime oracle reserve $\mu_{\alpha, q}(p)$ solving the first-order condition
for $\inf_{r \in [\underline{r}_\alpha(1, q), p]} (p / r) \overline{H}_\alpha(p \mid (r, 1),
(1, q))$. -/
def muAlpha (α q p : ℝ) : ℝ :=
  let η := gammaAlphaInv α q
  let qpow := q ^ (α - 1)
  1 - (Real.sqrt ((α * η * (1 - p)) ^ 2 + 4 * η * (1 - p) * qpow) - α * η * (1 - p)) /
    (2 * qpow)

theorem muAlpha_def (α q p : ℝ) :
    muAlpha α q p =
      let η := gammaAlphaInv α q
      let qpow := q ^ (α - 1)
      1 - (Real.sqrt ((α * η * (1 - p)) ^ 2 + 4 * η * (1 - p) * qpow) - α * η * (1 - p)) /
        (2 * qpow) := by
  rfl

/-- Right-regime constant $\lim_{\alpha' \to \alpha} (\alpha')^{\alpha'/(\alpha'-1)}
\Gamma_{\alpha'}^{-1}(q)$, equal to $\alpha^{\alpha/(\alpha-1)} \Gamma_\alpha^{-1}(q)$ for
$\alpha < 1$ and $e (-\log q)$ for $\alpha = 1$. -/
def detPbRightConst (α q : ℝ) : ℝ :=
  if α < 1 then α ^ (α / (α - 1)) * gammaAlphaInv α q else Real.exp 1 * (-Real.log q)

theorem detPbRightConst_def (α q : ℝ) :
    detPbRightConst α q =
      if α < 1 then α ^ (α / (α - 1)) * gammaAlphaInv α q else Real.exp 1 * (-Real.log q) := by
  rfl

/-- Repaired deterministic worst-case objective from `thm:deterministic_perf_pb` for $p \in [0, 1]$,
using the continuous limit $q$ at $p = 1$ for the left-regime term and `detPbRightConst` for the
right-regime term. -/
def detRatioPb (α q p : ℝ) : ℝ :=
  p * min (if p < 1 then condSurvivalH α p (muAlpha α q p) 1 1 q / muAlpha α q p else q)
    (min (detPbRightConst α q * condSurvivalH α p 0 1 1 q) 1)

theorem detRatioPb_def (α q p : ℝ) :
    detRatioPb α q p =
      p * min (if p < 1 then condSurvivalH α p (muAlpha α q p) 1 1 q / muAlpha α q p else q)
        (min (detPbRightConst α q * condSurvivalH α p 0 1 1 q) 1) := by
  rfl

theorem one_add_one_sub_mul_gammaAlphaInv {α q : ℝ} (hα1 : α ≤ 1) (_hq0 : 0 < q) :
    1 + (1 - α) * gammaAlphaInv α q = q ^ (α - 1) := by
  by_cases hα : α < 1
  · rw [gammaAlphaInv_of_lt_one hα]
    have h1α : 1 - α ≠ 0 := (sub_pos.2 hα).ne'
    field_simp
    have hexp : -(1 - α) = α - 1 := by ring
    rw [hexp]; ring
  · have hα_eq : α = 1 := le_antisymm hα1 (not_lt.1 hα)
    subst hα_eq
    simp

private lemma one_add_one_sub_mul_gammaAlpha_eq {α v : ℝ} (hα1 : α ≤ 1) (hv : 0 ≤ v) :
    gammaAlpha α v = (gammaAlpha α v) ^ (2 - α) * (1 + (1 - α) * v) := by
  by_cases hα : α < 1
  · rw [gammaAlpha_of_lt_one hα]
    have h1α : 0 < 1 - α := sub_pos.2 hα
    have hbase : 0 < 1 + (1 - α) * v := by positivity
    calc
      (1 + (1 - α) * v) ^ (-(1 / (1 - α)))
        = (1 + (1 - α) * v) ^ (-(1 / (1 - α)) * (2 - α) + 1) := by
            congr 1; field_simp [h1α.ne']; ring
      _ = (1 + (1 - α) * v) ^ (-(1 / (1 - α)) * (2 - α)) * (1 + (1 - α) * v) := by
            rw [Real.rpow_add hbase, Real.rpow_one]
      _ = ((1 + (1 - α) * v) ^ (-(1 / (1 - α)))) ^ (2 - α) * (1 + (1 - α) * v) := by
            rw [← Real.rpow_mul hbase.le]
  · have hα_eq : α = 1 := le_antisymm hα1 (not_lt.1 hα)
    subst hα_eq
    simp [show (2 : ℝ) - 1 = 1 by norm_num]

private lemma gammaAlpha_one_div_eq {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    gammaAlpha α (1 / α) = if α < 1 then α ^ (1 / (1 - α)) else Real.exp (-1) := by
  by_cases h1 : α < 1
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h, gammaAlpha_of_lt_one h1]
    have hbase : 1 + (1 - α) * (1 / α) = 1 / α := by field_simp [hα0.ne']; ring
    rw [hbase, one_div, Real.inv_rpow hα0.le, ← Real.rpow_neg hα0.le, neg_neg]
  · have hα_eq : α = 1 := le_antisymm hα1 (not_lt.1 h1)
    subst hα_eq; simp

private lemma rUpper_mul_condSurvivalH_eq {α q : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hq0 : 0 < q) (hq1 : q < 1) :
    let r := 1 / (α * gammaAlphaInv α q)
    r * condSurvivalH α r 0 1 1 q = (detPbRightConst α q)⁻¹ := by
  intro r
  have hη : 0 < gammaAlphaInv α q := gammaAlphaInv_pos hq0 hq1
  have hr0 : 0 ≤ r := by positivity
  rw [condSurvivalH_zero_one_eq hq0 hr0, div_one,
    show gammaAlphaInv α q * r = 1 / α by dsimp [r]; field_simp [hα0.ne', hη.ne'],
    gammaAlpha_one_div_eq hα0 hα1, detPbRightConst_def]
  by_cases h1 : α < 1
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h, ite_eq_left_iff.mpr fun h ↦ absurd h1 h]
    have h1α : 1 - α ≠ 0 := (sub_pos.2 h1).ne'
    have ha1 : α - 1 ≠ 0 := sub_ne_zero.2 h1.ne
    have hexp : 1 / (1 - α) - 1 = -(α / (α - 1)) := by field_simp [h1α, ha1]; ring
    calc
      (1 / (α * gammaAlphaInv α q)) * α ^ (1 / (1 - α))
        = (α ^ (1 / (1 - α)) * α ^ (-1 : ℝ)) / gammaAlphaInv α q := by
            rw [Real.rpow_neg_one]; ring
      _ = α ^ (1 / (1 - α) + (-1 : ℝ)) / gammaAlphaInv α q := by
            rw [← Real.rpow_add hα0]
      _ = α ^ (-(α / (α - 1))) / gammaAlphaInv α q := by
            rw [show 1 / (1 - α) + (-1 : ℝ) = -(α / (α - 1)) by rw [← hexp]; ring]
      _ = (α ^ (α / (α - 1)) * gammaAlphaInv α q)⁻¹ := by
            rw [Real.rpow_neg hα0.le, div_eq_mul_inv, mul_inv]
  · have hα_eq : α = 1 := le_antisymm hα1 (not_lt.1 h1)
    subst hα_eq
    simp only [lt_irrefl, ↓reduceIte, Real.exp_neg]
    dsimp [r]
    rw [gammaAlphaInv_one_eq]
    ring

private lemma detPbRightConst_nonneg {α q : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hq0 : 0 < q) (hq1 : q < 1) :
    0 ≤ detPbRightConst α q := by
  rw [detPbRightConst_def]
  split_ifs with h1
  · exact mul_nonneg (Real.rpow_nonneg hα0 _) (gammaAlphaInv_nonneg hα1 hq0 hq1.le)
  · exact mul_nonneg (Real.exp_pos 1).le (neg_nonneg.2 (Real.log_nonpos hq0.le hq1.le))

theorem detPbRightConst_pos {α q : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hq0 : 0 < q) (hq1 : q < 1) :
    0 < detPbRightConst α q := by
  rw [detPbRightConst_def]
  split_ifs with h1
  · by_cases h0 : α = 0
    · subst h0
      simp only [zero_div, Real.rpow_zero, one_mul]
      exact gammaAlphaInv_pos hq0 hq1
    · exact mul_pos (Real.rpow_pos_of_pos (lt_of_le_of_ne hα0 (Ne.symm h0)) _)
        (gammaAlphaInv_pos hq0 hq1)
  · exact mul_pos (Real.exp_pos 1) (neg_pos.2 (Real.log_neg hq0 hq1))

private lemma hasDerivAt_inv_mul_gammaAlpha {α q p x : ℝ} (hα1 : α ≤ 1)
    (hq0 : 0 < q) (hq1 : q < 1) (hx0 : 0 < x) (hxp : x ≤ p) (hp1 : p < 1) :
    let η := gammaAlphaInv α q
    let u := η * (p - x) / (1 - x)
    HasDerivAt (fun t ↦ (p / t) * gammaAlpha α (η * (p - t) / (1 - t)))
      (-(p * (gammaAlpha α u) ^ (2 - α) / (x * (1 - x)) ^ 2) *
        (q ^ (α - 1) * (1 - x) ^ 2 + α * η * (1 - p) * (1 - x) - η * (1 - p))) x := by
  intro η u
  have hx1 : x < 1 := hxp.trans_lt hp1
  have h1x : 0 < 1 - x := sub_pos.2 hx1
  have h1p : 0 < 1 - p := sub_pos.2 hp1
  have hu0 : 0 ≤ u :=
    mul_nonneg (mul_nonneg (gammaAlphaInv_pos hq0 hq1).le (sub_nonneg.2 hxp))
      (inv_nonneg.2 h1x.le)
  have hu_deriv : HasDerivAt (fun t ↦ η * (p - t) / (1 - t)) (-η * (1 - p) / (1 - x) ^ 2) x := by
    have hnum : HasDerivAt (fun t ↦ η * (p - t)) (-η) x := by
      simpa using ((hasDerivAt_id x).const_sub p).const_mul η
    have hden : HasDerivAt (fun t ↦ 1 - t) (-1) x := (hasDerivAt_id x).const_sub 1
    refine (hnum.div hden h1x.ne').congr_deriv ?_
    ring
  have hgam : HasDerivAt (fun t ↦ gammaAlpha α (η * (p - t) / (1 - t)))
      (-(gammaAlpha α u) ^ (2 - α) * (-η * (1 - p) / (1 - x) ^ 2)) x := by
    simpa [Function.comp_def] using (hasDerivAt_gammaAlpha hα1 hu0).comp x hu_deriv
  have hp_div : HasDerivAt (fun t ↦ p / t) (-p / x ^ 2) x := by
    refine ((hasDerivAt_const x p).div (hasDerivAt_id x) hx0.ne').congr_deriv ?_
    simp
  refine (hp_div.mul hgam).congr_deriv ?_
  have hgam_eq := one_add_one_sub_mul_gammaAlpha_eq hα1 hu0
  have hqpow := one_add_one_sub_mul_gammaAlphaInv hα1 hq0
  have h1u : 1 + (1 - α) * u =
      ((1 - x) + (1 - α) * η * (p - x)) / (1 - x) := by
    dsimp [u]; field_simp [h1x.ne']
  calc
    -p / x ^ 2 * gammaAlpha α u +
        p / x * (-(gammaAlpha α u) ^ (2 - α) * (-η * (1 - p) / (1 - x) ^ 2))
      = -p / x ^ 2 * ((gammaAlpha α u) ^ (2 - α) *
            ((1 - x + (1 - α) * η * (p - x)) / (1 - x))) +
          p / x * (-(gammaAlpha α u) ^ (2 - α) * (-η * (1 - p) / (1 - x) ^ 2)) := by
            conv_lhs => arg 1; arg 2; rw [hgam_eq, h1u]
    _ = -(p * (gammaAlpha α u) ^ (2 - α) / (x * (1 - x)) ^ 2) *
          ((1 + (1 - α) * η) * (1 - x) ^ 2 + α * η * (1 - p) * (1 - x) - η * (1 - p)) := by
            field_simp [hx0.ne', h1x.ne']; ring
    _ = -(p * (gammaAlpha α u) ^ (2 - α) / (x * (1 - x)) ^ 2) *
          (q ^ (α - 1) * (1 - x) ^ 2 + α * η * (1 - p) * (1 - x) - η * (1 - p)) := by
            rw [hqpow]

theorem muAlpha_bounds {α q p : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hq0 : 0 < q) (hq1 : q < 1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    let η := gammaAlphaInv α q
    let qpow := q ^ (α - 1)
    let X2 := 1 - muAlpha α q p
    0 ≤ X2 ∧ X2 < 1 ∧
      qpow * X2 ^ 2 + α * η * (1 - p) * X2 - η * (1 - p) = 0 ∧
      (rLower α 1 q ≤ p → 1 - p ≤ X2 ∧ X2 ≤ η / (1 + η)) ∧
      (p < rLower α 1 q → X2 < 1 - p) ∧
      0 < muAlpha α q p := by
  intro η qpow X2
  have hη : 0 < η := gammaAlphaInv_pos hq0 hq1
  have hqpow : 0 < qpow := Real.rpow_pos_of_pos hq0 _
  have hqpow_eq : qpow = 1 + (1 - α) * η := (one_add_one_sub_mul_gammaAlphaInv hα1 hq0).symm
  have hP0 : 0 ≤ 1 - p := sub_nonneg.2 hp1
  let B : ℝ := α * η * (1 - p)
  let D : ℝ := B ^ 2 + 4 * η * (1 - p) * qpow
  have hB0 : 0 ≤ B := mul_nonneg (mul_nonneg hα0 hη.le) hP0
  have hD0 : 0 ≤ D := by positivity
  have hX2_eq : X2 = (Real.sqrt D - B) / (2 * qpow) := by
    dsimp [X2, muAlpha, B, D, η, qpow]; ring
  have hX2_nn : 0 ≤ X2 := by
    rw [hX2_eq]
    refine div_nonneg (sub_nonneg.2 ?_) (by positivity)
    rw [← Real.sqrt_sq hB0]
    exact Real.sqrt_le_sqrt (by dsimp [D]; linarith [mul_nonneg (mul_nonneg hη.le hP0) hqpow.le])
  have hroot : qpow * X2 ^ 2 + α * η * (1 - p) * X2 - η * (1 - p) = 0 := by
    rw [hX2_eq]
    have hsq : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD0
    field_simp [hqpow.ne']
    dsimp [B, D] at hsq ⊢
    linear_combination hsq
  have hX2_lt_one : X2 < 1 := by
    by_contra! hge
    have h1 : 0 < qpow * 1 ^ 2 + α * η * (1 - p) * 1 - η * (1 - p) := by
      rw [hqpow_eq, show (1 + (1 - α) * η) * 1 ^ 2 + α * η * (1 - p) * 1 - η * (1 - p) =
        1 + (1 - α) * η * p by ring]
      nlinarith [mul_nonneg (sub_nonneg.2 hα1) hη.le]
    have hsq : qpow * (1 : ℝ) ^ 2 ≤ qpow * X2 ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith) hqpow.le
    nlinarith
  have hP_lt_iff : 1 - p ≤ X2 ↔ qpow * (1 - p) ^ 2 + α * η * (1 - p) ^ 2 - η * (1 - p) ≤ 0 := by
    rw [hX2_eq, le_div_iff₀ (by positivity), le_sub_iff_add_le, Real.le_sqrt (by positivity) hD0]
    have h' : ((1 - p) * (2 * qpow) + B) ^ 2 - D =
        4 * qpow * (qpow * (1 - p) ^ 2 + α * η * (1 - p) ^ 2 - η * (1 - p)) := by
      dsimp [B, D]; ring
    exact ⟨fun h ↦ nonpos_of_mul_nonpos_right (h'.symm ▸ sub_nonpos.2 h) (by positivity),
      fun h ↦ by linarith [mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 4 * qpow) h]⟩
  have hquadP : qpow * (1 - p) ^ 2 + α * η * (1 - p) ^ 2 - η * (1 - p) =
      (1 - p) * ((1 + η) * (1 - p) - η) := by rw [hqpow_eq]; ring
  have hX2_ub_iff : X2 ≤ η / (1 + η) ↔
      0 ≤ qpow * (η / (1 + η)) ^ 2 + α * η * (1 - p) * (η / (1 + η)) - η * (1 - p) := by
    rw [hX2_eq, div_le_iff₀ (by positivity), sub_le_iff_le_add, Real.sqrt_le_iff]
    have hmul0 : 0 ≤ (η / (1 + η)) * (2 * qpow) + B := by positivity
    have h' : ((η / (1 + η)) * (2 * qpow) + B) ^ 2 - D = 4 * qpow *
        (qpow * (η / (1 + η)) ^ 2 + α * η * (1 - p) * (η / (1 + η)) - η * (1 - p)) := by
      dsimp [B, D]; ring
    exact ⟨fun h ↦ by nlinarith [h.2], fun h ↦ ⟨hmul0, by nlinarith⟩⟩
  have hquadU : qpow * (η / (1 + η)) ^ 2 + α * η * (1 - p) * (η / (1 + η)) - η * (1 - p) =
      η * qpow / (1 + η) ^ 2 * (η - (1 + η) * (1 - p)) := by
    rw [hqpow_eq]; field_simp [(by positivity : 1 + η ≠ 0)]; ring
  have hrl_iff : rLower α 1 q ≤ p ↔ (1 + η) * (1 - p) ≤ η := by
    rw [rLower_def, div_le_iff₀ (by positivity)]
    change 1 ≤ p * (η + 1) ↔ _; constructor <;> intro h <;> linarith
  refine ⟨hX2_nn, hX2_lt_one, hroot, fun hrl ↦ ⟨?_, ?_⟩, fun hlt ↦ ?_, by linarith⟩
  · rw [hP_lt_iff, hquadP]
    exact mul_nonpos_of_nonneg_of_nonpos hP0 (sub_nonpos.2 (hrl_iff.1 hrl))
  · rw [hX2_ub_iff, hquadU]
    exact mul_nonneg (by positivity) (sub_nonneg.2 (hrl_iff.1 hrl))
  · have hP_pos : 0 < 1 - p := lt_of_le_of_ne hP0 fun h ↦ by
      have h1 : rLower α 1 q ≤ 1 := (rLower_lt_w zero_lt_one hq0 hq1).le; linarith
    rw [← not_le, hP_lt_iff, not_le, hquadP]
    exact mul_pos hP_pos (sub_pos.2 (by rwa [← not_le, hrl_iff, not_le] at hlt))

private lemma left_regime_eval_lt {α q p r : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (1 / r) * (∫ u in Set.Ico 0 r, u ∂(Measure.dirac p) +
      ∫ u in Set.Icc r 1, u * condSurvivalH α u r 1 1 q ∂(Measure.dirac p)) =
      if p < r then p / r else (p / r) * condSurvivalH α p r 1 1 q := by
  rw [← integral_indicator measurableSet_Ico, integral_dirac,
    ← integral_indicator measurableSet_Icc, integral_dirac]
  by_cases hpr : p < r
  · rw [Set.indicator_of_mem (⟨hp0, hpr⟩ : p ∈ Set.Ico 0 r),
      Set.indicator_of_notMem (fun h : p ∈ Set.Icc r 1 ↦ hpr.not_ge h.1),
      ite_eq_left_iff.mpr fun h ↦ absurd hpr h, add_zero, one_div, div_eq_mul_inv, mul_comm]
  · rw [Set.indicator_of_notMem (fun h : p ∈ Set.Ico 0 r ↦ hpr h.2),
      Set.indicator_of_mem (⟨le_of_not_gt hpr, hp1⟩ : p ∈ Set.Icc r 1),
      ite_eq_right_iff.mpr fun h ↦ absurd h hpr, zero_add]; ring

private lemma tendsto_div_nhdsWithin_Ioo_one {a p : ℝ} (_ha : a < 1) :
    Tendsto (fun r : ℝ ↦ p / r) (nhdsWithin 1 (Set.Ioo a 1)) (nhds p) := by
  have h : Tendsto (fun r : ℝ ↦ p / r) (nhds 1) (nhds (p / 1)) :=
    (tendsto_const_nhds (x := p)).div tendsto_id one_ne_zero
  rw [div_one] at h
  exact h.mono_left nhdsWithin_le_nhds

private lemma left_regime_iff {α q p c : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hq0 : 0 < q)
    (hq1 : q < 1) (hp0 : 0 ≤ p) (hp1 : p < 1) :
    (∀ r, rLower α 1 q ≤ r → r < 1 →
      c ≤ (1 / r) * (∫ u in Set.Ico 0 r, u ∂(Measure.dirac p) +
        ∫ u in Set.Icc r 1, u * condSurvivalH α u r 1 1 q ∂(Measure.dirac p))) ↔
      c ≤ min (p * condSurvivalH α p (muAlpha α q p) 1 1 q / muAlpha α q p) p := by
  have hrlow : 0 < rLower α 1 q := rLower_pos hα1 zero_lt_one hq0 hq1.le
  have hrlow_lt1 : rLower α 1 q < 1 := rLower_lt_w zero_lt_one hq0 hq1
  obtain ⟨hX2_nn, _, hroot, hbounds, hlt_bound, hμ_pos⟩ :=
    muAlpha_bounds hα0 hα1 hq0 hq1 hp0 hp1.le
  let μ := muAlpha α q p
  rcases lt_or_ge p (rLower α 1 q) with hp_lt_rl | hrl_le_p
  · have hX2_lt : 1 - μ < 1 - p := hlt_bound hp_lt_rl
    have hp_le_div : p ≤ p * 1 / μ := by
      rw [mul_one, le_div_iff₀ hμ_pos]
      exact mul_le_of_le_one_right hp0 (by linarith)
    rw [condSurvivalH_le (by linarith : p ≤ μ), min_eq_right hp_le_div]
    constructor
    · intro hc
      have hne : (nhdsWithin (1 : ℝ) (Set.Ioo (rLower α 1 q) 1)).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.1
          (by rw [closure_Ioo hrlow_lt1.ne]; exact ⟨hrlow_lt1.le, le_rfl⟩)
      refine ge_of_tendsto (tendsto_div_nhdsWithin_Ioo_one hrlow_lt1)
        (eventually_nhdsWithin_of_forall fun r hr ↦ ?_)
      have hcr := hc r hr.1.le hr.2
      rwa [left_regime_eval_lt hp0 hp1.le,
        ite_eq_left_iff.mpr fun h ↦ absurd (hp_lt_rl.trans hr.1) h] at hcr
    · intro hcp r hrl_r hr1
      rw [left_regime_eval_lt hp0 hp1.le,
        ite_eq_left_iff.mpr fun h ↦ absurd (hp_lt_rl.trans_le hrl_r) h]
      exact hcp.trans ((le_div_iff₀ (hrlow.trans_le hrl_r)).2 (mul_le_of_le_one_right hp0 hr1.le))
  · have hη : 0 < gammaAlphaInv α q := gammaAlphaInv_pos hq0 hq1
    have hp_pos : 0 < p := hrlow.trans_le hrl_le_p
    obtain ⟨hPX2, hX2U⟩ := hbounds hrl_le_p
    have hμp : μ ≤ p := by linarith
    have hrlμ : rLower α 1 q ≤ μ := by
      rw [rLower_def, div_le_iff₀ (by positivity)]
      have h1 : (1 + gammaAlphaInv α q) * (1 - μ) ≤ gammaAlphaInv α q := by
        rwa [← le_div_iff₀' (by positivity)]
      linarith
    have hμ1 : μ < 1 := hμp.trans_lt hp1
    let g : ℝ → ℝ := fun x ↦ (p / x) * gammaAlpha α (gammaAlphaInv α q * (p - x) / (1 - x))
    have hg_eq : ∀ x ∈ Set.Icc (rLower α 1 q) p, (p / x) * condSurvivalH α p x 1 1 q = g x := by
      intro x hx
      rcases eq_or_lt_of_le hx.2 with rfl | hxp
      · simp [g]
      · rw [condSurvivalH_of_gt hxp hq0, one_mul, div_one]; congr 2; ring
    have hderiv : ∀ x ∈ Set.Icc (rLower α 1 q) p,
        HasDerivAt g
          (-(p * (gammaAlpha α (gammaAlphaInv α q * (p - x) / (1 - x))) ^ (2 - α) /
            (x * (1 - x)) ^ 2) *
            (q ^ (α - 1) * (1 - x) ^ 2 + α * gammaAlphaInv α q * (1 - p) * (1 - x) -
              gammaAlphaInv α q * (1 - p))) x :=
      fun x hx ↦ hasDerivAt_inv_mul_gammaAlpha hα1 hq0 hq1 (hrlow.trans_le hx.1) hx.2 hp1
    have hfac : ∀ x ∈ Set.Icc (rLower α 1 q) p, x < 1 →
        0 ≤ p * (gammaAlpha α (gammaAlphaInv α q * (p - x) / (1 - x))) ^ (2 - α) /
          (x * (1 - x)) ^ 2 := fun x hx hx1 ↦
      div_nonneg (mul_nonneg hp_pos.le (Real.rpow_nonneg (gammaAlpha_pos hα1
        (div_nonneg (mul_nonneg hη.le (sub_nonneg.2 hx.2)) (sub_pos.2 hx1).le)).le _))
        (sq_nonneg _)
    have hqpow : 0 < q ^ (α - 1) := Real.rpow_pos_of_pos hq0 _
    have hanti : AntitoneOn g (Set.Icc (rLower α 1 q) μ) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        (fun x hx ↦ (hderiv x ⟨hx.1, hx.2.trans hμp⟩).continuousAt.continuousWithinAt)
        (fun x hx ↦ (hderiv x ⟨(interior_subset hx).1,
          (interior_subset hx).2.trans hμp⟩).differentiableAt.differentiableWithinAt)
        fun x hx ↦ ?_
      rw [interior_Icc] at hx
      rw [(hderiv x ⟨hx.1.le, hx.2.le.trans hμp⟩).deriv]
      have hX_gt : 1 - μ < 1 - x := by linarith [hx.2]
      have h1 : q ^ (α - 1) * (1 - μ) ^ 2 < q ^ (α - 1) * (1 - x) ^ 2 :=
        mul_lt_mul_of_pos_left (by nlinarith) hqpow
      have h2 : α * gammaAlphaInv α q * (1 - p) * (1 - μ) ≤
          α * gammaAlphaInv α q * (1 - p) * (1 - x) :=
        mul_le_mul_of_nonneg_left hX_gt.le (mul_nonneg (mul_nonneg hα0 hη.le) (sub_nonneg.2 hp1.le))
      exact mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.2 (hfac x ⟨hx.1.le, hx.2.le.trans hμp⟩ (hx.2.trans hμ1))) (by linarith)
    have hmono : MonotoneOn g (Set.Icc μ p) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (fun x hx ↦ (hderiv x ⟨hrlμ.trans hx.1, hx.2⟩).continuousAt.continuousWithinAt)
        (fun x hx ↦ (hderiv x ⟨hrlμ.trans (interior_subset hx).1,
          (interior_subset hx).2⟩).differentiableAt.differentiableWithinAt)
        fun x hx ↦ ?_
      rw [interior_Icc] at hx
      rw [(hderiv x ⟨hrlμ.trans hx.1.le, hx.2.le⟩).deriv]
      have hx1 : x < 1 := hx.2.trans hp1
      have hX_lt : 1 - x < 1 - μ := by linarith [hx.1]
      have h1 : q ^ (α - 1) * (1 - x) ^ 2 ≤ q ^ (α - 1) * (1 - μ) ^ 2 :=
        mul_le_mul_of_nonneg_left (by nlinarith [(sub_pos.2 hx1).le]) hqpow.le
      have h2 : α * gammaAlphaInv α q * (1 - p) * (1 - x) ≤
          α * gammaAlphaInv α q * (1 - p) * (1 - μ) :=
        mul_le_mul_of_nonneg_left hX_lt.le (mul_nonneg (mul_nonneg hα0 hη.le) (sub_nonneg.2 hp1.le))
      have hfac_nn := hfac x ⟨hrlμ.trans hx.1.le, hx.2.le⟩ hx1
      linarith [mul_nonneg hfac_nn (by linarith : -(q ^ (α - 1) * (1 - x) ^ 2 +
        α * gammaAlphaInv α q * (1 - p) * (1 - x) - gammaAlphaInv α q * (1 - p)) ≥ 0)]
    have hμ_min : ∀ r ∈ Set.Icc (rLower α 1 q) p, g μ ≤ g r := fun r hr ↦
      (le_total r μ).elim (fun hrμ ↦ hanti ⟨hr.1, hrμ⟩ ⟨hrlμ, le_rfl⟩ hrμ)
        fun hμr ↦ hmono ⟨le_rfl, hμp⟩ ⟨hμr, hr.2⟩ hμr
    rw [show p * condSurvivalH α p μ 1 1 q / μ = g μ by rw [← hg_eq μ ⟨hrlμ, hμp⟩]; ring]
    constructor
    · intro hc
      refine le_min ?_ ?_
      · have h1 := hc μ hrlμ hμ1
        rwa [left_regime_eval_lt hp0 hp1.le,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hμp.not_gt), hg_eq μ ⟨hrlμ, hμp⟩] at h1
      · have hne : (nhdsWithin (1 : ℝ) (Set.Ioo p 1)).NeBot :=
          mem_closure_iff_nhdsWithin_neBot.1 (by rw [closure_Ioo hp1.ne]; exact ⟨hp1.le, le_rfl⟩)
        refine ge_of_tendsto (tendsto_div_nhdsWithin_Ioo_one hp1)
          (eventually_nhdsWithin_of_forall fun r hr ↦ ?_)
        have hcr := hc r (hrl_le_p.trans hr.1.le) hr.2
        rwa [left_regime_eval_lt hp0 hp1.le, ite_eq_left_iff.mpr fun h ↦ absurd hr.1 h] at hcr
    · intro hc r hrl_r hr1
      rw [left_regime_eval_lt hp0 hp1.le]
      split_ifs with hpr
      · exact (hc.trans (min_le_right _ _)).trans
          ((le_div_iff₀ (hrlow.trans_le hrl_r)).2 (mul_le_of_le_one_right hp0 hr1.le))
      · rw [hg_eq r ⟨hrl_r, le_of_not_gt hpr⟩]
        exact (hc.trans (min_le_left _ _)).trans (hμ_min r ⟨hrl_r, le_of_not_gt hpr⟩)

private lemma left_regime_at_one_iff {α q c : ℝ} (hα1 : α ≤ 1) (hq0 : 0 < q) (hq1 : q < 1) :
    (∀ r, rLower α 1 q ≤ r → r < 1 →
      c ≤ (1 / r) * (∫ u in Set.Ico 0 r, u ∂(Measure.dirac (1 : ℝ)) +
        ∫ u in Set.Icc r 1, u * condSurvivalH α u r 1 1 q ∂(Measure.dirac (1 : ℝ)))) ↔
      c ≤ q := by
  have hrlow : 0 < rLower α 1 q := rLower_pos hα1 zero_lt_one hq0 hq1.le
  have hrlow_lt1 : rLower α 1 q < 1 := rLower_lt_w zero_lt_one hq0 hq1
  have heval : ∀ r, rLower α 1 q ≤ r → r < 1 →
      (1 / r) * (∫ u in Set.Ico 0 r, u ∂(Measure.dirac (1 : ℝ)) +
        ∫ u in Set.Icc r 1, u * condSurvivalH α u r 1 1 q ∂(Measure.dirac (1 : ℝ))) = q / r := by
    intro r _ hr1
    rw [left_regime_eval_lt zero_le_one le_rfl,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hr1.not_gt), condSurvivalH_right hr1 zero_lt_one hq0]
    ring
  constructor
  · intro hc
    have hne : (nhdsWithin (1 : ℝ) (Set.Ioo (rLower α 1 q) 1)).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.1
        (by rw [closure_Ioo hrlow_lt1.ne]; exact ⟨hrlow_lt1.le, le_rfl⟩)
    refine ge_of_tendsto (tendsto_div_nhdsWithin_Ioo_one hrlow_lt1) ?_
    refine eventually_nhdsWithin_of_forall fun r hr ↦ ?_
    have hcr := hc r hr.1.le hr.2
    rwa [heval r hr.1.le hr.2] at hcr
  · intro hcq r hrl_r hr1
    rw [heval r hrl_r hr1]
    exact hcq.trans ((le_div_iff₀ (hrlow.trans_le hrl_r)).2 (mul_le_of_le_one_right hq0.le hr1.le))

private lemma right_regime_eval {α q p r : ℝ} (hp0 : 0 ≤ p) (hpr : p ≤ r) :
    (1 / (r * condSurvivalH α r 0 1 1 q)) *
      ∫ u in Set.Icc 0 r, u * condSurvivalH α u 0 1 1 q ∂(Measure.dirac p) =
      p * condSurvivalH α p 0 1 1 q / (r * condSurvivalH α r 0 1 1 q) := by
  have h : ∫ u in Set.Icc 0 r, u * condSurvivalH α u 0 1 1 q ∂(Measure.dirac p) =
      Set.indicator (Set.Icc 0 r) (fun u ↦ u * condSurvivalH α u 0 1 1 q) p := by
    rw [← integral_indicator measurableSet_Icc, integral_dirac]
  rw [h, Set.indicator_of_mem (⟨hp0, hpr⟩ : p ∈ Set.Icc 0 r)]
  ring

private lemma right_regime_of_one_le_rUpper_iff {α q p c : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hq0 : 0 < q) (hq1 : q < 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hru : (1 : WithTop ℝ) ≤ rUpper α 1 q) :
    (∀ r : ℝ, 1 ≤ r → (r : WithTop ℝ) ≤ rUpper α 1 q →
      c ≤ (1 / (r * condSurvivalH α r 0 1 1 q)) *
        ∫ u in Set.Icc 0 r, u * condSurvivalH α u 0 1 1 q ∂(Measure.dirac p)) ↔
      c ≤ p * detPbRightConst α q * condSurvivalH α p 0 1 1 q := by
  have hη : 0 < gammaAlphaInv α q := gammaAlphaInv_pos hq0 hq1
  have hC : 0 < detPbRightConst α q := detPbRightConst_pos hα0 hα1 hq0 hq1
  have hHp_nn : 0 ≤ condSurvivalH α p 0 1 1 q :=
    condSurvivalH_nonneg hα1 zero_lt_one zero_lt_one hq1.le
  have hnum_nn : 0 ≤ p * condSurvivalH α p 0 1 1 q := mul_nonneg hp0 hHp_nn
  rcases eq_or_lt_of_le hα0 with rfl | hα_pos
  · simp only [detPbRightConst_def, zero_lt_one, ↓reduceIte, zero_div, Real.rpow_zero, one_mul,
      gammaAlphaInv_zero_alpha]
    rw [gammaAlphaInv_zero_alpha] at hη
    have hzero_val : ∀ r : ℝ, 1 ≤ r →
        r * condSurvivalH 0 r 0 1 1 q = r / (1 + (q⁻¹ - 1) * r) := fun r hr1 ↦ by
      rw [condSurvivalH_zero_one_eq hq0 (zero_le_one.trans hr1), div_one, gammaAlphaInv_zero_alpha,
        gammaAlpha_zero_alpha (by nlinarith)]
      ring
    have hsup_bound : ∀ r : ℝ, 1 ≤ r → r * condSurvivalH 0 r 0 1 1 q ≤ (q⁻¹ - 1)⁻¹ := fun r hr1 ↦ by
      rw [hzero_val r hr1, div_le_iff₀ (by positivity), le_inv_mul_iff₀ hη]; linarith
    constructor
    · intro hc
      by_cases hc0 : c ≤ 0
      · exact hc0.trans (mul_nonneg (mul_nonneg hp0 hη.le) hHp_nn)
      · have hlim : Tendsto (fun r : ℝ ↦ r / (1 + (q⁻¹ - 1) * r)) atTop (nhds (1 / (q⁻¹ - 1))) := by
          have h1 : ∀ᶠ r : ℝ in atTop, r / (1 + (q⁻¹ - 1) * r) = 1 / (r⁻¹ + (q⁻¹ - 1)) :=
            eventually_atTop.2 ⟨1, fun r hr1 ↦ by field_simp [(zero_lt_one.trans_le hr1).ne']⟩
          refine Tendsto.congr' (h1.mono fun _ h ↦ h.symm)
            (tendsto_const_nhds.div ?_ hη.ne')
          simpa using tendsto_inv_atTop_zero.add_const (q⁻¹ - 1)
        have hev : ∀ᶠ r : ℝ in atTop,
            c * (r / (1 + (q⁻¹ - 1) * r)) ≤ p * condSurvivalH 0 p 0 1 1 q :=
          eventually_atTop.2 ⟨1, fun r hr1 ↦ by
            have hcr := hc r hr1 (by simp)
            rw [right_regime_eval hp0 (hp1.trans hr1)] at hcr
            have hden_pos : 0 < r * condSurvivalH 0 r 0 1 1 q := mul_pos (zero_lt_one.trans_le hr1)
              (condSurvivalH_pos hα1 zero_lt_one zero_lt_one hq0 hq1.le)
            simpa [hzero_val r hr1] using (le_div_iff₀ hden_pos).1 hcr⟩
        have hlim_le := le_of_tendsto (tendsto_const_nhds.mul hlim) hev
        rw [one_div] at hlim_le
        calc
          c = (q⁻¹ - 1) * (c * (q⁻¹ - 1)⁻¹) := by field_simp [hη.ne']
          _ ≤ (q⁻¹ - 1) * (p * condSurvivalH 0 p 0 1 1 q) :=
              mul_le_mul_of_nonneg_left hlim_le hη.le
          _ = p * (q⁻¹ - 1) * condSurvivalH 0 p 0 1 1 q := by ring
    · intro hle r hr1 _
      rw [right_regime_eval hp0 (hp1.trans hr1)]
      have hden_pos : 0 < r * condSurvivalH 0 r 0 1 1 q := mul_pos (zero_lt_one.trans_le hr1)
        (condSurvivalH_pos hα1 zero_lt_one zero_lt_one hq0 hq1.le)
      rw [le_div_iff₀ hden_pos]
      rcases le_or_gt c 0 with hc0 | hc_pos
      · exact (mul_nonpos_of_nonpos_of_nonneg hc0 hden_pos.le).trans hnum_nn
      · calc
          c * (r * condSurvivalH 0 r 0 1 1 q) ≤ c * (q⁻¹ - 1)⁻¹ :=
            mul_le_mul_of_nonneg_left (hsup_bound r hr1) hc_pos.le
          _ ≤ (p * (q⁻¹ - 1) * condSurvivalH 0 p 0 1 1 q) * (q⁻¹ - 1)⁻¹ :=
              mul_le_mul_of_nonneg_right hle (inv_nonneg.2 hη.le)
          _ = p * condSurvivalH 0 p 0 1 1 q := by field_simp [hη.ne']
  · let r₀ : ℝ := 1 / (α * gammaAlphaInv α q)
    have hru_eq : rUpper α 1 q = (r₀ : WithTop ℝ) := rUpper_of_pos hα_pos 1 q
    have hr₀_ge1 : 1 ≤ r₀ := by rwa [hru_eq, ← WithTop.coe_one, WithTop.coe_le_coe] at hru
    have hr₀_val : r₀ * condSurvivalH α r₀ 0 1 1 q = (detPbRightConst α q)⁻¹ :=
      rUpper_mul_condSurvivalH_eq hα_pos hα1 hq0 hq1
    have hmono : MonotoneOn (fun r : ℝ ↦ r * condSurvivalH α r 0 1 1 q) (Set.Icc 1 r₀) := by
      have hcond : α * gammaAlphaInv α q * r₀ ≤ 1 - (1 - α) * gammaAlphaInv α q * 0 := by
        dsimp [r₀]; field_simp [hα_pos.ne', hη.ne']; norm_num
      have hm := monotoneOn_mul_gammaAlpha_sub (v₀ := (1 : ℝ)) (r := r₀) hα0 hα1 hη
        (fun h ↦ by linarith [one_div_pos.2 (mul_pos (sub_pos.2 h) hη)]) hcond
      intro x hx y hy hxy; dsimp only
      rw [condSurvivalH_zero_one_eq hq0 (zero_le_one.trans hx.1),
        condSurvivalH_zero_one_eq hq0 (zero_le_one.trans hy.1), div_one, div_one]
      simpa [sub_zero] using hm hx hy hxy
    constructor
    · intro hc
      have hcr := hc r₀ hr₀_ge1 (by rw [hru_eq])
      rw [right_regime_eval hp0 (hp1.trans hr₀_ge1), hr₀_val, div_inv_eq_mul] at hcr
      simpa [mul_assoc, mul_left_comm, mul_comm] using hcr
    · intro hle r hr1 hrr
      rw [hru_eq, WithTop.coe_le_coe] at hrr
      rw [right_regime_eval hp0 (hp1.trans hr1)]
      have hden_pos : 0 < r * condSurvivalH α r 0 1 1 q := mul_pos (zero_lt_one.trans_le hr1)
        (condSurvivalH_pos hα1 zero_lt_one zero_lt_one hq0 hq1.le)
      rw [le_div_iff₀ hden_pos]
      rcases le_or_gt c 0 with hc0 | hc_pos
      · exact (mul_nonpos_of_nonpos_of_nonneg hc0 hden_pos.le).trans hnum_nn
      · calc
          c * (r * condSurvivalH α r 0 1 1 q) ≤ c * (r₀ * condSurvivalH α r₀ 0 1 1 q) :=
            mul_le_mul_of_nonneg_left (hmono ⟨hr1, hrr⟩ ⟨hr₀_ge1, le_rfl⟩ hrr) hc_pos.le
          _ = c * (detPbRightConst α q)⁻¹ := by rw [hr₀_val]
          _ ≤ (p * detPbRightConst α q * condSurvivalH α p 0 1 1 q) * (detPbRightConst α q)⁻¹ :=
              mul_le_mul_of_nonneg_right hle (inv_nonneg.2 hC.le)
          _ = p * condSurvivalH α p 0 1 1 q := by field_simp [hC.ne']

private lemma left_le_right_of_rUpper_lt_one {α q p : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hq0 : 0 < q) (hq1 : q < 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hru : rUpper α 1 q < (1 : WithTop ℝ)) :
    (if p < 1 then min (p * condSurvivalH α p (muAlpha α q p) 1 1 q / muAlpha α q p) p else q) ≤
      p * detPbRightConst α q * condSurvivalH α p 0 1 1 q := by
  have hη : 0 < gammaAlphaInv α q := gammaAlphaInv_pos hq0 hq1
  let r₀ : ℝ := 1 / (α * gammaAlphaInv α q)
  have hr₀_pos : 0 < r₀ := by positivity
  have hr₀_lt1 : r₀ < 1 := by
    have hru_eq : rUpper α 1 q = (r₀ : WithTop ℝ) := rUpper_of_pos hα0 1 q
    rwa [hru_eq, ← WithTop.coe_one, WithTop.coe_lt_coe] at hru
  have hr₀_val : r₀ * condSurvivalH α r₀ 0 1 1 q = (detPbRightConst α q)⁻¹ :=
    rUpper_mul_condSurvivalH_eq hα0 hα1 hq0 hq1
  rw [show p * detPbRightConst α q * condSurvivalH α p 0 1 1 q =
    (p * condSurvivalH α p 0 1 1 q) / (r₀ * condSurvivalH α r₀ 0 1 1 q) by
    rw [hr₀_val, div_inv_eq_mul]; ring]
  rcases le_or_gt p r₀ with hpr₀ | hr₀p
  · have hH_ge := condSurvivalH_antitoneOn hα1 zero_lt_one zero_lt_one hq1.le hp0 hr₀_pos.le hpr₀
    have hH_pos : 0 < condSurvivalH α r₀ 0 1 1 q :=
      condSurvivalH_pos hα1 zero_lt_one zero_lt_one hq0 hq1.le
    have hp_le_rhs : p ≤ (p * condSurvivalH α p 0 1 1 q) / (r₀ * condSurvivalH α r₀ 0 1 1 q) := by
      rw [le_div_iff₀ (mul_pos hr₀_pos hH_pos)]
      calc
        p * (r₀ * condSurvivalH α r₀ 0 1 1 q) ≤ p * (1 * condSurvivalH α r₀ 0 1 1 q) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr₀_lt1.le hH_pos.le) hp0
        _ ≤ p * condSurvivalH α p 0 1 1 q := by simpa using mul_le_mul_of_nonneg_left hH_ge hp0
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (hpr₀.trans_lt hr₀_lt1) h]
    exact (min_le_right _ _).trans hp_le_rhs
  · have hrl_lt_r₀ : rLower α 1 q < r₀ := by
      have h := rLower_lt_rUpper hα0.le hα1 zero_lt_one hq0 hq1
      rwa [rUpper_of_pos hα0 1 q, WithTop.coe_lt_coe] at h
    have hH_cmp : condSurvivalH α p r₀ 1 1 q ≤
        condSurvivalH α p 0 1 1 q / condSurvivalH α r₀ 0 1 1 q := by
      rw [condSurvivalH_of_gt hr₀p hq0, one_mul, div_one,
        condSurvivalH_zero_one_eq hq0 hp0, condSurvivalH_zero_one_eq hq0 hr₀_pos.le,
        div_one, div_one,
        gammaAlpha_div_gammaAlpha hα1 (mul_le_mul_of_nonneg_left hr₀p.le hη.le)
          (mul_nonneg hη.le hr₀_pos.le)]
      have hnum_nn : 0 ≤ gammaAlphaInv α q * p - gammaAlphaInv α q * r₀ :=
        sub_nonneg.2 (mul_le_mul_of_nonneg_left hr₀p.le hη.le)
      have hden1 : 0 < 1 + (1 - α) * (gammaAlphaInv α q * r₀) := by
        linarith [mul_nonneg (sub_nonneg.2 hα1) (mul_nonneg hη.le hr₀_pos.le)]
      have hden2 : 0 < 1 - r₀ := sub_pos.2 hr₀_lt1
      refine gammaAlpha_antitoneOn hα1 (div_nonneg hnum_nn hden1.le)
        (mul_nonneg hη.le (div_nonneg (sub_pos.2 hr₀p).le hden2.le)) ?_
      rw [show gammaAlphaInv α q * ((p - r₀) / (1 - r₀)) =
        (gammaAlphaInv α q * p - gammaAlphaInv α q * r₀) / (1 - r₀) by ring]
      exact div_le_div_of_nonneg_left hnum_nn hden2
        (by linarith [hr₀_pos, mul_nonneg (sub_nonneg.2 hα1) (mul_nonneg hη.le hr₀_pos.le)])
    have hfrac_le : (p / r₀) * condSurvivalH α p r₀ 1 1 q ≤
        (p * condSurvivalH α p 0 1 1 q) / (r₀ * condSurvivalH α r₀ 0 1 1 q) := by
      calc
        (p / r₀) * condSurvivalH α p r₀ 1 1 q
          ≤ (p / r₀) * (condSurvivalH α p 0 1 1 q / condSurvivalH α r₀ 0 1 1 q) :=
            mul_le_mul_of_nonneg_left hH_cmp (div_nonneg hp0 hr₀_pos.le)
        _ = (p * condSurvivalH α p 0 1 1 q) / (r₀ * condSurvivalH α r₀ 0 1 1 q) := by ring
    rcases eq_or_lt_of_le hp1 with rfl | hp_lt1
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl 1)]
      have h1 : q ≤ (1 / r₀) * condSurvivalH α 1 r₀ 1 1 q := by
        rw [condSurvivalH_right hr₀_lt1 zero_lt_one hq0, one_div, inv_mul_eq_div,
          le_div_iff₀ hr₀_pos]
        exact mul_le_of_le_one_right hq0.le hr₀_lt1.le
      exact h1.trans hfrac_le
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hp_lt1 h]
      have hleft_le_r₀ : min (p * condSurvivalH α p (muAlpha α q p) 1 1 q / muAlpha α q p) p ≤
          (p / r₀) * condSurvivalH α p r₀ 1 1 q := by
        have hc := (left_regime_iff hα0.le hα1 hq0 hq1 hp0 hp_lt1).2 le_rfl r₀ hrl_lt_r₀.le hr₀_lt1
        rwa [left_regime_eval_lt hp0 hp1, ite_eq_right_iff.mpr fun h ↦ absurd h hr₀p.not_gt] at hc
      exact hleft_le_r₀.trans hfrac_le

/-- For any $p > w$, any deterministic price $\delta_p$ achieves worst-case ratio $0$ against
both $\mathcal{S}_{\alpha, w, q}$ and $\mathcal{F}_\alpha(w, \{q\})$. -/
theorem worstCaseRatio_dirac_reducedDistSet_of_gt {α w q p : ℝ} (hα1 : α ≤ 1) (hw : 0 < w)
    (hq0 : 0 < q) (hq1 : q < 1) (hwp : w < p) :
    worstCaseRatio (Measure.dirac p) (reducedDistSet α w q) = 0 := by
  have hp0 : 0 ≤ p := (hw.trans hwp).le
  have hΨ : Measure.dirac p ∈ mechSet := dirac_mem_mechSet hp0
  have hmem_red : rLower α w q ∈ reducedParamSet α w q := by
    rw [mem_reducedParamSet_iff]
    exact ⟨le_rfl, Or.inl (rLower_lt_w hw hq0 hq1)⟩
  have hrl0 : 0 ≤ rLower α w q := (rLower_pos hα1 hw hq0 hq1.le).le
  have hrl_lt_w : rLower α w q < w := rLower_lt_w hw hq0 hq1
  have hle : worstCaseRatio (Measure.dirac p) (reducedDistSet α w q) ≤
      competitiveRatio (Measure.dirac p) (worstCaseDistF α (rLower α w q) w q) :=
    worstCaseRatio_le hΨ (by rw [reducedDistSet_def]; exact ⟨rLower α w q, hmem_red, rfl⟩)
  have hsurv0 : survival (worstCaseDistF α (rLower α w q) w q) p = 0 :=
    survival_worstCaseDistF_of_lt_gt hα1 hrl0 hrl_lt_w hq0 hq1.le hwp
  rw [competitiveRatio_dirac hp0, hsurv0, mul_zero, zero_div] at hle
  exact le_antisymm hle (worstCaseRatio_nonneg hΨ (reducedDistSet_nonempty hw hq0 hq1))

/-- For any $p > w$, $\delta_p$ achieves worst-case ratio $0$ against
$\mathcal{F}_\alpha(w, \{q\})$. -/
theorem worstCaseRatio_dirac_alphaRegular_of_gt {α w q p : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hw : 0 < w) (hq0 : 0 < q) (hq1 : q < 1) (hwp : w < p) :
    worstCaseRatio (Measure.dirac p) (alphaRegularDistSet α w {q}) = 0 := by
  have hΨ : Measure.dirac p ∈ mechSet := dirac_mem_mechSet (hw.trans hwp).le
  rw [worstCaseRatio_alphaRegularDistSet_eq_reduced hΨ hα0 hα1 hw hq0 hq1]
  exact worstCaseRatio_dirac_reducedDistSet_of_gt hα1 hw hq0 hq1 hwp

/-- Rescaling deterministic posted prices from historical price $w > 0$ to $1$. -/
theorem worstCaseRatio_dirac_alphaRegular_rescale {α w q u : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hw : 0 < w) (hq0 : 0 < q) (hq1 : q < 1) (hu : 0 ≤ u) :
    worstCaseRatio (Measure.dirac (w * u)) (alphaRegularDistSet α w {q}) =
      worstCaseRatio (Measure.dirac u) (reducedDistSet α 1 q) := by
  rw [← worstCaseRatio_alphaRegularDistSet_eq_reduced (dirac_mem_mechSet hu) hα0 hα1 zero_lt_one
    hq0 hq1, worstCaseRatio_def, worstCaseRatio_def]
  congr 1; ext z; simp only [Set.mem_image]
  constructor
  · rintro ⟨μ, hμ, rfl⟩
    refine ⟨scaleMeasure w⁻¹ μ, by simpa [inv_mul_cancel₀ hw.ne'] using
      scaleMeasure_mem_alphaRegularDistSet (inv_pos.2 hw) hμ, ?_⟩
    have hsc := competitiveRatio_scaleMeasure (inv_pos.2 hw) (Measure.dirac (w * u)) hμ.1.1 hμ.1.2.1
    have hdir : scaleMeasure w⁻¹ (Measure.dirac (w * u)) = Measure.dirac u := by
      rw [scaleMeasure_def, Measure.map_dirac' (continuous_const_mul w⁻¹).measurable]
      congr 1; field_simp [hw.ne']
    rwa [hdir] at hsc
  · rintro ⟨ν, hν, rfl⟩
    refine ⟨scaleMeasure w ν, by simpa using scaleMeasure_mem_alphaRegularDistSet hw hν, ?_⟩
    have hsc := competitiveRatio_scaleMeasure hw (Measure.dirac u) hν.1.1 hν.1.2.1
    have hdir : scaleMeasure w (Measure.dirac u) = Measure.map (w * ·) (Measure.dirac u) := rfl
    rwa [scaleMeasure_def, Measure.map_dirac' (continuous_const_mul w).measurable] at hsc

private lemma detRatioPb_eq_min_pieces {α q p : ℝ} (hp0 : 0 ≤ p) :
    detRatioPb α q p =
      min (if p < 1 then p * condSurvivalH α p (muAlpha α q p) 1 1 q / muAlpha α q p else p * q)
        (min (p * detPbRightConst α q * condSurvivalH α p 0 1 1 q) p) := by
  rw [detRatioPb_def, mul_min_of_nonneg _ _ hp0, mul_min_of_nonneg _ _ hp0, mul_one]
  congr 1
  · split_ifs <;> ring
  · rw [mul_assoc]

/-- Closed-form worst-case ratio of a deterministic price $p \in [0, 1]$ against the reduced
family $\mathcal{S}_{\alpha, 1, q}$ (`thm:deterministic_perf_pb`, pointwise identity). -/
theorem worstCaseRatio_dirac_reducedDistSet_eq_detRatioPb {α q p : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) (hq0 : 0 < q) (hq1 : q < 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    worstCaseRatio (Measure.dirac p) (reducedDistSet α 1 q) = detRatioPb α q p := by
  have hΨ : Measure.dirac p ∈ mechSet := dirac_mem_mechSet hp0
  rw [detRatioPb_eq_min_pieces hp0]
  have hiff : ∀ c : ℝ, c ≤ worstCaseRatio (Measure.dirac p) (reducedDistSet α 1 q) ↔
      c ≤ min
        (if p < 1 then p * condSurvivalH α p (muAlpha α q p) 1 1 q / muAlpha α q p else p * q)
        (min (p * detPbRightConst α q * condSurvivalH α p 0 1 1 q) p) := by
    intro c
    rw [le_worstCaseRatio_reducedDistSet_iff hΨ hα0 hα1 zero_lt_one hq0 hq1]
    have hL : (∀ r, rLower α 1 q ≤ r → r < 1 →
          c ≤ (1 / r) * (∫ u in Set.Ico 0 r, u ∂(Measure.dirac p) +
            ∫ u in Set.Icc r 1, u * condSurvivalH α u r 1 1 q ∂(Measure.dirac p))) ↔
        c ≤ (if p < 1 then min (p * condSurvivalH α p (muAlpha α q p) 1 1 q / muAlpha α q p) p
          else q) := by
      rcases eq_or_lt_of_le hp1 with rfl | hp_lt1
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl 1)]
        exact left_regime_at_one_iff hα1 hq0 hq1
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hp_lt1 h]
        exact left_regime_iff hα0 hα1 hq0 hq1 hp0 hp_lt1
    rw [hL]
    by_cases hru : (1 : WithTop ℝ) ≤ rUpper α 1 q
    · rw [right_regime_of_one_le_rUpper_iff hα0 hα1 hq0 hq1 hp0 hp1 hru]
      rcases eq_or_lt_of_le hp1 with rfl | hp_lt1
      · simp only [lt_irrefl, ↓reduceIte, one_mul, le_min_iff]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2, h1.trans hq1.le⟩, fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩⟩
      · simp only [hp_lt1, ↓reduceIte, le_min_iff]
        tauto
    · have hru_lt : rUpper α 1 q < (1 : WithTop ℝ) := lt_of_not_ge hru
      have hα_pos : 0 < α := by
        refine lt_of_le_of_ne hα0 ?_
        rintro rfl
        exact absurd (by simp : (1 : WithTop ℝ) ≤ rUpper 0 1 q) hru
      have hvac : ∀ r : ℝ, 1 ≤ r → (r : WithTop ℝ) ≤ rUpper α 1 q →
          c ≤ (1 / (r * condSurvivalH α r 0 1 1 q)) *
            ∫ u in Set.Icc 0 r, u * condSurvivalH α u 0 1 1 q ∂(Measure.dirac p) :=
        fun r hr1 hrr ↦ absurd ((WithTop.coe_le_coe.2 hr1).trans hrr) hru
      have hle_right := left_le_right_of_rUpper_lt_one hα_pos hα1 hq0 hq1 hp0 hp1 hru_lt
      rcases eq_or_lt_of_le hp1 with rfl | hp_lt1
      · simp only [lt_irrefl, ↓reduceIte, one_mul, le_min_iff] at hle_right ⊢
        exact ⟨fun ⟨hq_c, _⟩ ↦ ⟨hq_c, hq_c.trans hle_right, hq_c.trans hq1.le⟩,
          fun ⟨hq_c, _⟩ ↦ ⟨hq_c, hvac⟩⟩
      · simp only [hp_lt1, ↓reduceIte, le_min_iff] at hle_right ⊢
        exact ⟨fun ⟨⟨h1, h2⟩, _⟩ ↦ ⟨h1, le_trans (le_min h1 h2) hle_right, h2⟩,
          fun ⟨h1, _, h2⟩ ↦ ⟨⟨h1, h2⟩, hvac⟩⟩
  exact le_antisymm ((hiff _).1 le_rfl) ((hiff _).2 le_rfl)

private lemma detRatioPb_le_at_rLower {α q p : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hq0 : 0 < q) (hq1 : q < 1) (hp0 : 0 ≤ p) (hpr : p ≤ rLower α 1 q) :
    detRatioPb α q p ≤ detRatioPb α q (rLower α 1 q) := by
  have hrlow : 0 < rLower α 1 q := rLower_pos hα1 zero_lt_one hq0 hq1.le
  have hrlow_lt1 : rLower α 1 q < 1 := rLower_lt_w zero_lt_one hq0 hq1
  have hp1 : p < 1 := hpr.trans_lt hrlow_lt1
  have hη : 0 < gammaAlphaInv α q := gammaAlphaInv_pos hq0 hq1
  have hC : 0 < detPbRightConst α q := detPbRightConst_pos hα0 hα1 hq0 hq1
  have hleft_eq : ∀ u : ℝ, 0 ≤ u → u ≤ rLower α 1 q →
      min (u * condSurvivalH α u (muAlpha α q u) 1 1 q / muAlpha α q u) u = u := by
    intro u hu0 hur
    obtain ⟨_, _, _, hbounds, hlt_bound, hμ_pos⟩ :=
      muAlpha_bounds hα0 hα1 hq0 hq1 hu0 (hur.trans hrlow_lt1.le)
    rcases eq_or_lt_of_le hur with hu_eq | hult
    · obtain ⟨hPX2, hX2U⟩ := hbounds hu_eq.ge
      have hμ_le : muAlpha α q u ≤ u := by linarith
      have hμ_ge : rLower α 1 q ≤ muAlpha α q u := by
        rw [rLower_def, div_le_iff₀ (by positivity)]
        have h1 : (1 + gammaAlphaInv α q) * (1 - muAlpha α q u) ≤ gammaAlphaInv α q := by
          rwa [← le_div_iff₀' (by positivity)]
        linarith
      have hμ_eq : muAlpha α q u = u := le_antisymm hμ_le (hu_eq ▸ hμ_ge)
      rw [hμ_eq, condSurvivalH_self, mul_one, div_self (hu_eq ▸ hrlow).ne']
      exact min_eq_right (hur.trans hrlow_lt1.le)
    · have hX2_lt : 1 - muAlpha α q u < 1 - u := hlt_bound hult
      have hu_le : u ≤ muAlpha α q u := by linarith
      have hμ1 : muAlpha α q u ≤ 1 := by linarith
      rw [condSurvivalH_le hu_le, mul_one]
      exact min_eq_right ((le_div_iff₀ hμ_pos).2 (mul_le_of_le_one_right hu0 hμ1))
  have hmono_right : p * condSurvivalH α p 0 1 1 q ≤
      rLower α 1 q * condSurvivalH α (rLower α 1 q) 0 1 1 q := by
    rw [condSurvivalH_zero_one_eq hq0 hp0, condSurvivalH_zero_one_eq hq0 hrlow.le, div_one, div_one]
    have hcond : α * gammaAlphaInv α q * rLower α 1 q ≤
        1 - (1 - α) * gammaAlphaInv α q * 0 := by
      rw [mul_zero, sub_zero]
      rcases eq_or_lt_of_le hα0 with rfl | hα_pos
      · simp
      · have hru := rLower_lt_rUpper hα0 hα1 zero_lt_one hq0 hq1
        rw [rUpper_of_pos hα_pos 1 q, WithTop.coe_lt_coe] at hru
        exact (lt_div_iff₀' (mul_pos hα_pos hη)).1 hru |>.le
    have hm := monotoneOn_mul_gammaAlpha_sub (v₀ := (0 : ℝ)) (r := rLower α 1 q) hα0 hα1 hη
      (fun h ↦ by linarith [one_div_pos.2 (mul_pos (sub_pos.2 h) hη)]) hcond
    simpa [sub_zero] using hm ⟨hp0, hpr⟩ ⟨hrlow.le, le_rfl⟩ hpr
  rw [detRatioPb_eq_min_pieces hp0, detRatioPb_eq_min_pieces hrlow.le,
    ite_eq_left_iff.mpr fun h ↦ absurd hp1 h, ite_eq_left_iff.mpr fun h ↦ absurd hrlow_lt1 h,
    min_comm (p * detPbRightConst α q * condSurvivalH α p 0 1 1 q) p, ← min_assoc,
    min_comm (rLower α 1 q * detPbRightConst α q *
      condSurvivalH α (rLower α 1 q) 0 1 1 q) (rLower α 1 q), ← min_assoc,
    hleft_eq p hp0 hpr, hleft_eq (rLower α 1 q) hrlow.le le_rfl]
  refine min_le_min hpr ?_
  calc
    p * detPbRightConst α q * condSurvivalH α p 0 1 1 q
      = detPbRightConst α q * (p * condSurvivalH α p 0 1 1 q) := by ring
    _ ≤ detPbRightConst α q * (rLower α 1 q * condSurvivalH α (rLower α 1 q) 0 1 1 q) :=
        mul_le_mul_of_nonneg_left hmono_right hC.le
    _ = rLower α 1 q * detPbRightConst α q * condSurvivalH α (rLower α 1 q) 0 1 1 q := by ring

/-- Reduction of the deterministic maximin ratio to the one-dimensional supremum over
posted prices $p \in [0, 1]$ (`thm:deterministic_perf_pb`, general $\alpha \in [0, 1]$). -/
theorem maximinRatio_detMechSet_eq_sSup_detRatioPb {α w q : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hw : 0 < w) (hq0 : 0 < q) (hq1 : q < 1) :
    maximinRatio detMechSet (alphaRegularDistSet α w {q}) =
      sSup ((detRatioPb α q) '' Set.Icc 0 1) := by
  rw [maximinRatio_scale_detMechSet hw {q},
    maximinRatio_alphaRegularDistSet_eq_reduced hα0 hα1 zero_lt_one hq0 hq1
      detMechSet_subset_mechSet,
    maximinRatio_def]
  congr 1
  ext z
  simp only [Set.mem_image, mem_detMechSet_iff]
  constructor
  · rintro ⟨Ψ, ⟨p, hp0, rfl⟩, rfl⟩
    rcases le_or_gt p 1 with hp1 | h1p
    · exact ⟨p, ⟨hp0, hp1⟩,
        (worstCaseRatio_dirac_reducedDistSet_eq_detRatioPb hα0 hα1 hq0 hq1 hp0 hp1).symm⟩
    · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      rw [worstCaseRatio_dirac_reducedDistSet_of_gt hα1 zero_lt_one hq0 hq1 h1p,
        detRatioPb_def, zero_mul]
  · rintro ⟨p, ⟨hp0, hp1⟩, rfl⟩
    exact ⟨Measure.dirac p, ⟨p, hp0, rfl⟩,
      worstCaseRatio_dirac_reducedDistSet_eq_detRatioPb hα0 hα1 hq0 hq1 hp0 hp1⟩

/-- Reduction of the deterministic maximin ratio to the supremum over $p \in
[\underline{r}_\alpha(1, q), 1]$ (`thm:deterministic_perf_pb`, restricted domain). -/
theorem maximinRatio_detMechSet_eq_sSup_detRatioPb_Icc {α w q : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hw : 0 < w) (hq0 : 0 < q) (hq1 : q < 1) :
    maximinRatio detMechSet (alphaRegularDistSet α w {q}) =
      sSup ((detRatioPb α q) '' Set.Icc (rLower α 1 q) 1) := by
  rw [maximinRatio_detMechSet_eq_sSup_detRatioPb hα0 hα1 hw hq0 hq1]
  have hrlow : 0 ≤ rLower α 1 q := (rLower_pos hα1 zero_lt_one hq0 hq1.le).le
  have hrlow_lt1 : rLower α 1 q < 1 := rLower_lt_w zero_lt_one hq0 hq1
  have hne1 : ((detRatioPb α q) '' Set.Icc (rLower α 1 q) 1).Nonempty :=
    ⟨detRatioPb α q 1, 1, ⟨hrlow_lt1.le, le_rfl⟩, rfl⟩
  have hbdd0 : BddAbove ((detRatioPb α q) '' Set.Icc 0 1) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨p, ⟨hp0, hp1⟩, rfl⟩
    rw [detRatioPb_eq_min_pieces hp0]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans hp1)
  refine le_antisymm ?_ (csSup_le_csSup hbdd0 hne1 (Set.image_mono (Set.Icc_subset_Icc_left hrlow)))
  refine csSup_le ⟨detRatioPb α q 0, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩ ?_
  rintro _ ⟨p, ⟨hp0, hp1⟩, rfl⟩
  rcases le_or_gt (rLower α 1 q) p with hrl | hlt
  · exact le_csSup (hbdd0.mono (Set.image_mono (Set.Icc_subset_Icc_left hrlow)))
      ⟨p, ⟨hrl, hp1⟩, rfl⟩
  · exact (detRatioPb_le_at_rLower hα0 hα1 hq0 hq1 hp0 hlt.le).trans
      (le_csSup (hbdd0.mono (Set.image_mono (Set.Icc_subset_Icc_left hrlow)))
        ⟨rLower α 1 q, ⟨le_rfl, hrlow_lt1.le⟩, rfl⟩)

/-! ### Regular case ($\alpha = 0$): reduction, properties, and closed form -/

/-- Left-regime worst-case ratio $R_1(p, q)$ for regular distributions ($\alpha = 0$). -/
def regRatio1 (p q : ℝ) : ℝ :=
  p * q / (1 - Real.sqrt ((1 - p) * (1 - q))) ^ 2

theorem regRatio1_def (p q : ℝ) :
    regRatio1 p q = p * q / (1 - Real.sqrt ((1 - p) * (1 - q))) ^ 2 := by
  rfl

/-- Incumbent-mass worst-case ratio $R_2(p, q) = p$ for regular distributions ($\alpha = 0$). -/
def regRatio2 (p _q : ℝ) : ℝ :=
  p

theorem regRatio2_def (p q : ℝ) :
    regRatio2 p q = p := by
  rfl

/-- Right-regime worst-case ratio $R_3(p, q)$ for regular distributions ($\alpha = 0$). -/
def regRatio3 (p q : ℝ) : ℝ :=
  p * (1 - q) / (1 - (1 - q) * (1 - p))

theorem regRatio3_def (p q : ℝ) :
    regRatio3 p q = p * (1 - q) / (1 - (1 - q) * (1 - p)) := by
  rfl

private lemma rLower_zero_one {q : ℝ} (hq0 : 0 < q) : rLower 0 1 q = q := by
  rw [rLower_def, gammaAlphaInv_zero_alpha]
  field_simp [hq0.ne']; ring

private lemma regRatio1_eq_sq {p q : ℝ} (hp1 : p ≤ 1) (hq1 : q ≤ 1) :
    regRatio1 p q =
      (1 - Real.sqrt (1 - p) ^ 2) * (1 - Real.sqrt (1 - q) ^ 2) /
        (1 - Real.sqrt (1 - p) * Real.sqrt (1 - q)) ^ 2 := by
  rw [regRatio1_def, Real.sq_sqrt (sub_nonneg.2 hp1), Real.sq_sqrt (sub_nonneg.2 hq1),
    ← Real.sqrt_mul (sub_nonneg.2 hp1)]
  congr 1; ring

private lemma regRatio3_eq_sq {p q : ℝ} (hp1 : p ≤ 1) (hq1 : q ≤ 1) :
    regRatio3 p q =
      (1 - Real.sqrt (1 - p) ^ 2) * Real.sqrt (1 - q) ^ 2 /
        (1 - Real.sqrt (1 - p) ^ 2 * Real.sqrt (1 - q) ^ 2) := by
  rw [regRatio3_def, Real.sq_sqrt (sub_nonneg.2 hp1), Real.sq_sqrt (sub_nonneg.2 hq1)]
  ring

private lemma muAlpha_zero_eq {q p : ℝ} (hq0 : 0 < q) :
    muAlpha 0 q p = 1 - Real.sqrt ((1 - p) * (1 - q)) := by
  rw [muAlpha_def, gammaAlphaInv_zero_alpha]
  simp only [zero_mul, sq, mul_zero, zero_add]
  have hqinv : q ^ ((0 : ℝ) - 1) = q⁻¹ := by rw [zero_sub, Real.rpow_neg_one]
  rw [hqinv, show 4 * (q⁻¹ - 1) * (1 - p) * q⁻¹ = (2 * q⁻¹) ^ 2 * ((1 - p) * (1 - q)) by
    field_simp [hq0.ne']; ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  field_simp [hq0.ne']; ring

/-- Exact specialization of `detRatioPb` for regular distributions ($\alpha = 0$) on $[q, 1]$
(`thm:deterministic_perf_pb`, regular branch). -/
theorem detRatioPb_zero_eq {q p : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hpq : q ≤ p) (hp1 : p ≤ 1) :
    detRatioPb 0 q p = min (regRatio1 p q) (min (regRatio2 p q) (regRatio3 p q)) := by
  have hp0 : 0 ≤ p := hq0.le.trans hpq
  have h1q_pos : 0 < 1 - q := sub_pos.2 hq1
  have hη : 0 < q⁻¹ - 1 := sub_pos.2 ((one_lt_inv₀ hq0).2 hq1)
  rw [detRatioPb_eq_min_pieces hp0,
    min_comm (p * detPbRightConst 0 q * condSurvivalH 0 p 0 1 1 q) p]
  have hR3 : p * detPbRightConst 0 q * condSurvivalH 0 p 0 1 1 q = regRatio3 p q := by
    rw [detPbRightConst_def, ite_eq_left_iff.mpr fun h ↦ absurd zero_lt_one h, zero_div,
      Real.rpow_zero, one_mul, condSurvivalH_zero_one_eq hq0 hp0, div_one, gammaAlphaInv_zero_alpha,
      gammaAlpha_zero_alpha (by linarith [mul_nonneg hη.le hp0] : (-1 : ℝ) < (q⁻¹ - 1) * p),
      regRatio3_def]
    have hden1 : 0 < 1 - (1 - q) * (1 - p) := by nlinarith
    have hden2 : 0 < 1 + (q⁻¹ - 1) * p := by positivity
    field_simp [hq0.ne', hden1.ne', hden2.ne']; ring
  have hR1 : (if p < 1 then p * condSurvivalH 0 p (muAlpha 0 q p) 1 1 q / muAlpha 0 q p
      else p * q) = regRatio1 p q := by
    rcases eq_or_lt_of_le hp1 with rfl | hp_lt1
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl 1), regRatio1_def]; simp
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hp_lt1 h, muAlpha_zero_eq hq0]
      set x : ℝ := Real.sqrt (1 - p); set y : ℝ := Real.sqrt (1 - q)
      have hx0 : 0 < x := Real.sqrt_pos.2 (sub_pos.2 hp_lt1)
      have hy0 : 0 < y := Real.sqrt_pos.2 h1q_pos
      have hx_sq : x ^ 2 = 1 - p := Real.sq_sqrt (sub_pos.2 hp_lt1).le
      have hy_sq : y ^ 2 = 1 - q := Real.sq_sqrt h1q_pos.le
      have hxy : x ≤ y := Real.sqrt_le_sqrt (sub_le_sub_left hpq 1)
      have hy1 : y < 1 := by nlinarith
      have hxy_lt1 : x * y < 1 := by nlinarith
      have hμ_pos : 0 < 1 - x * y := sub_pos.2 hxy_lt1
      rw [Real.sqrt_mul (sub_pos.2 hp_lt1).le (1 - q)]
      change p * condSurvivalH 0 p (1 - x * y) 1 1 q / (1 - x * y) = regRatio1 p q
      rcases eq_or_lt_of_le hpq with hp_eq | hqp
      · have hxy_eq : x * y = 1 - p := by have : x = y := (by subst hp_eq; rfl); nlinarith
        rw [show 1 - x * y = p by linarith, condSurvivalH_self, mul_one, regRatio1_def,
          Real.sqrt_mul (sub_pos.2 hp_lt1).le, show x * y = 1 - p from hxy_eq]
        field_simp [(hq0.trans_le hpq).ne']; rw [hp_eq]; ring
      · have hxy_lt : x < y := Real.sqrt_lt_sqrt (sub_pos.2 hp_lt1).le (sub_lt_sub_left hqp 1)
        have hμp : 1 - x * y < p := by nlinarith
        have harg : (-1 : ℝ) < (q⁻¹ - 1) * ((p - (1 - x * y)) / (1 - (1 - x * y))) := by
          have : 0 ≤ (q⁻¹ - 1) * ((p - (1 - x * y)) / (1 - (1 - x * y))) :=
            mul_nonneg hη.le (div_nonneg (sub_pos.2 hμp).le (by linarith [mul_pos hx0 hy0]))
          linarith
        rw [condSurvivalH_of_gt hμp hq0, one_mul, div_one, gammaAlphaInv_zero_alpha,
          gammaAlpha_zero_alpha harg, regRatio1_eq_sq hp1 hq1.le]
        have hp' : p = 1 - x ^ 2 := by linarith
        have hq' : q = 1 - y ^ 2 := by linarith
        have hden : 0 < 1 + (q⁻¹ - 1) * ((p - (1 - x * y)) / (1 - (1 - x * y))) := by linarith
        change p * (1 + (q⁻¹ - 1) * ((p - (1 - x * y)) / (1 - (1 - x * y))))⁻¹ /
            (1 - x * y) = (1 - x ^ 2) * (1 - y ^ 2) / (1 - x * y) ^ 2
        have hden' : 0 < 1 + ((1 - y ^ 2)⁻¹ - 1) *
            ((1 - x ^ 2 - (1 - x * y)) / (1 - (1 - x * y))) := by rw [← hp', ← hq']; exact hden
        rw [hp', hq']
        have hxy_ne : x * y - x ^ 2 * y ^ 2 ≠ 0 := by nlinarith [hx0, hy0, hμ_pos]
        field_simp [hden'.ne', (show (1 - y ^ 2 : ℝ) ≠ 0 by linarith), hx0.ne', hy0.ne',
          hμ_pos.ne']
        rw [show (1 - y ^ 2) * (1 - (1 - x * y)) +
              (1 - (1 - y ^ 2)) * (1 - x ^ 2 - (1 - x * y)) = x * y - x ^ 2 * y ^ 2 by ring,
          div_eq_iff hxy_ne]
        ring
  rw [hR1, hR3, regRatio2_def]

/-- Closed-form worst-case ratio of a deterministic price $p \in [q, 1]$ against regular
distributions (`thm:deterministic_perf_pb`, $\alpha = 0$). -/
theorem worstCaseRatio_dirac_reducedDistSet_regular_eq_min {q p : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hpq : q ≤ p) (hp1 : p ≤ 1) :
    worstCaseRatio (Measure.dirac p) (reducedDistSet 0 1 q) =
      min (regRatio1 p q) (min (regRatio2 p q) (regRatio3 p q)) := by
  rw [worstCaseRatio_dirac_reducedDistSet_eq_detRatioPb le_rfl zero_le_one hq0 hq1
    (hq0.le.trans hpq) hp1, detRatioPb_zero_eq hq0 hq1 hpq hp1]

/-- Deterministic maximin ratio reduction for regular distributions (`thm:deterministic_perf_pb`,
$\alpha = 0$). -/
theorem maximinRatio_detMechSet_regular_eq_sSup {w q : ℝ} (hw : 0 < w) (hq0 : 0 < q)
    (hq1 : q < 1) :
    maximinRatio detMechSet (alphaRegularDistSet 0 w {q}) =
      sSup ((fun p ↦ min (regRatio1 p q) (min (regRatio2 p q) (regRatio3 p q))) ''
        Set.Icc q 1) := by
  rw [maximinRatio_detMechSet_eq_sSup_detRatioPb_Icc le_rfl zero_le_one hw hq0 hq1,
    rLower_zero_one hq0]
  congr 1; exact Set.image_congr fun p hp ↦ detRatioPb_zero_eq hq0 hq1 hp.1 hp.2

/-- Antitonicity of $p \mapsto R_1(p, q)$ on $[q, 1]$ (`ratio_regular_properties` extension). -/
theorem regRatio1_antitoneOn {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    AntitoneOn (fun p ↦ regRatio1 p q) (Set.Icc q 1) := by
  intro p₁ hp₁ p₂ hp₂ hp₁₂; dsimp only
  rw [regRatio1_eq_sq hp₁.2 hq1.le, regRatio1_eq_sq hp₂.2 hq1.le]
  set x₁ : ℝ := Real.sqrt (1 - p₁)
  set x₂ : ℝ := Real.sqrt (1 - p₂)
  set y : ℝ := Real.sqrt (1 - q)
  have hx₂₁ : x₂ ≤ x₁ := Real.sqrt_le_sqrt (sub_le_sub_left hp₁₂ 1)
  have hx₁y : x₁ ≤ y := Real.sqrt_le_sqrt (sub_le_sub_left hp₁.1 1)
  have hx₂0 : 0 ≤ x₂ := Real.sqrt_nonneg _
  have hy_sq : y ^ 2 = 1 - q := Real.sq_sqrt (sub_pos.2 hq1).le
  have hy1 : y < 1 := by nlinarith
  have h1q : 0 ≤ 1 - y ^ 2 := by linarith
  have hden1 : 0 < (1 - x₁ * y) ^ 2 := sq_pos_of_pos (by nlinarith)
  have hden2 : 0 < (1 - x₂ * y) ^ 2 := sq_pos_of_pos (by nlinarith)
  rw [div_le_div_iff₀ hden2 hden1, ← sub_nonpos,
    show (1 - x₂ ^ 2) * (1 - y ^ 2) * (1 - x₁ * y) ^ 2 -
      (1 - x₁ ^ 2) * (1 - y ^ 2) * (1 - x₂ * y) ^ 2 =
      (1 - y ^ 2) * (x₁ - x₂) * (-((y - x₂) * (1 - x₁ * y) + (y - x₁) * (1 - x₂ * y))) by ring]
  exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg h1q (sub_nonneg.2 hx₂₁))
    (by nlinarith [mul_nonneg (show 0 ≤ y - x₂ by linarith) (show 0 ≤ 1 - x₁ * y by nlinarith),
      mul_nonneg (show 0 ≤ y - x₁ by linarith) (show 0 ≤ 1 - x₂ * y by nlinarith)])

/-- Monotonicity of $p \mapsto R_2(p, q)$ on $[0, 1]$ (`ratio_regular_properties` item 4). -/
theorem regRatio2_monotoneOn (q : ℝ) :
    MonotoneOn (fun p ↦ regRatio2 p q) (Set.Icc 0 1) := by
  intro p₁ _ p₂ _ hp₁₂; simpa [regRatio2_def] using hp₁₂

/-- Monotonicity of $p \mapsto R_3(p, q)$ on $[0, 1]$ (`ratio_regular_properties` item 4). -/
theorem regRatio3_monotoneOn {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    MonotoneOn (fun p ↦ regRatio3 p q) (Set.Icc 0 1) := by
  intro p₁ hp₁ p₂ hp₂ hp₁₂; dsimp only
  rw [regRatio3_def, regRatio3_def]
  have hden1 : 0 < 1 - (1 - q) * (1 - p₁) := by nlinarith [hp₁.1, hp₁.2]
  have hden2 : 0 < 1 - (1 - q) * (1 - p₂) := by nlinarith [hp₂.1, hp₂.2]
  rw [div_le_div_iff₀ hden1 hden2, ← sub_nonneg,
    show p₂ * (1 - q) * (1 - (1 - q) * (1 - p₁)) -
      p₁ * (1 - q) * (1 - (1 - q) * (1 - p₂)) = q * (1 - q) * (p₂ - p₁) by ring]
  exact mul_nonneg (mul_nonneg hq0.le (sub_pos.2 hq1).le) (sub_nonneg.2 hp₁₂)

/-- Pointwise comparison $R_3(p, q) \le R_1(p, q)$ on $[q, 1]$ (`ratio_regular_properties`
items 1 and 3 helper). -/
theorem regRatio3_le_regRatio1_iff {p q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hpq : q ≤ p)
    (hp1 : p ≤ 1) :
    regRatio3 p q ≤ regRatio1 p q ↔ 1 - 2 * q ≤ Real.sqrt ((1 - p) * (1 - q)) := by
  rw [regRatio3_eq_sq hp1 hq1.le, regRatio1_eq_sq hp1 hq1.le]
  set x : ℝ := Real.sqrt (1 - p)
  set y : ℝ := Real.sqrt (1 - q)
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hxy : x ≤ y := Real.sqrt_le_sqrt (sub_le_sub_left hpq 1)
  have hx_sq : x ^ 2 = 1 - p := Real.sq_sqrt (sub_nonneg.2 hp1)
  have hy_sq : y ^ 2 = 1 - q := Real.sq_sqrt (sub_pos.2 hq1).le
  have hy1 : y < 1 := by nlinarith
  have h1x : 0 < 1 - x ^ 2 := by linarith
  have h1xy : 0 < 1 - x * y := by nlinarith
  rw [div_le_div_iff₀ (by nlinarith) (sq_pos_of_pos h1xy), ← sub_nonneg,
    show (1 - x ^ 2) * (1 - y ^ 2) * (1 - x ^ 2 * y ^ 2) -
      (1 - x ^ 2) * y ^ 2 * (1 - x * y) ^ 2 =
      (1 - x ^ 2) * (1 - x * y) * (x * y - (1 - 2 * (1 - y ^ 2))) by ring,
    mul_nonneg_iff_of_pos_left (mul_pos h1x h1xy), sub_nonneg,
    ← Real.sqrt_mul (sub_nonneg.2 hp1)]
  change 1 - 2 * (1 - y ^ 2) ≤ Real.sqrt ((1 - p) * (1 - q)) ↔ _
  rw [hy_sq]; ring_nf

/-- Item 1 of `ratio_regular_properties`: $R_3(p, q) \le R_1(p, q)$ holds for all
$p \in [q, 1]$ iff $q \ge 1/2$. -/
theorem forall_regRatio3_le_regRatio1_iff {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    (∀ p ∈ Set.Icc q 1, regRatio3 p q ≤ regRatio1 p q) ↔ 1 / 2 ≤ q := by
  constructor
  · intro h
    have h1 := (regRatio3_le_regRatio1_iff hq0 hq1 hq1.le le_rfl).1 (h 1 ⟨hq1.le, le_rfl⟩)
    simp only [sub_self, zero_mul, Real.sqrt_zero] at h1; linarith
  · intro hq p hp
    exact (regRatio3_le_regRatio1_iff hq0 hq1 hp.1 hp.2).2
      ((by linarith : 1 - 2 * q ≤ 0).trans (Real.sqrt_nonneg _))

/-- Pointwise comparison $R_3(p, q) \le R_2(p, q)$ for $p \in (0, 1]$ (`ratio_regular_properties`
item 2). -/
theorem regRatio3_le_regRatio2_iff {p q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hp0 : 0 < p)
    (hp1 : p ≤ 1) :
    regRatio3 p q ≤ regRatio2 p q ↔ (1 - 2 * q) / (1 - q) ≤ p := by
  rw [regRatio3_def, regRatio2_def]
  have h1q : 0 < 1 - q := sub_pos.2 hq1
  rw [div_le_iff₀ (by nlinarith : 0 < 1 - (1 - q) * (1 - p)), div_le_iff₀ h1q]
  constructor <;> intro h <;> nlinarith

/-- Repaired item 2 of `ratio_regular_properties`: $R_3(p, q) \le R_2(p, q)$ holds for all
$p \in [q, 1]$ iff $q \ge (3 - \sqrt{5})/2$ (strictly sharper than $q \ge 1/2$ in `v1`). -/
theorem forall_regRatio3_le_regRatio2_iff {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    (∀ p ∈ Set.Icc q 1, regRatio3 p q ≤ regRatio2 p q) ↔ (3 - Real.sqrt 5) / 2 ≤ q := by
  have h1q : 0 < 1 - q := sub_pos.2 hq1
  have hiff : (∀ p ∈ Set.Icc q 1, regRatio3 p q ≤ regRatio2 p q) ↔ q ^ 2 - 3 * q + 1 ≤ 0 := by
    constructor
    · intro h
      have hq := (regRatio3_le_regRatio2_iff hq0 hq1 hq0 hq1.le).1 (h q ⟨le_rfl, hq1.le⟩)
      rw [div_le_iff₀ h1q] at hq; linarith
    · intro hquad p hp
      refine (regRatio3_le_regRatio2_iff hq0 hq1 (hq0.trans_le hp.1) hp.2).2 ?_
      rw [div_le_iff₀ h1q]; nlinarith [hp.1]
  rw [hiff]
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hfac : q ^ 2 - 3 * q + 1 =
      (q - (3 - Real.sqrt 5) / 2) * (q - (3 + Real.sqrt 5) / 2) := by linear_combination hsq / 4
  have hs5 : 2 < Real.sqrt 5 := by rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hneg : q - (3 + Real.sqrt 5) / 2 < 0 := by linarith
  rw [hfac]
  refine ⟨fun h ↦ ?_, fun h ↦ mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 h) hneg.le⟩
  by_contra! hlt
  exact absurd (mul_pos_of_neg_of_neg (sub_neg.2 hlt) hneg) h.not_gt

/-- Item 3 of `ratio_regular_properties`: for $q \le 1/2$ and $p \in [q, 1]$,
$R_3(p, q) \le R_1(p, q) \iff p \le 1 - (1 - 2q)^2 / (1 - q)$. -/
theorem regRatio3_le_regRatio1_of_le_half_iff {p q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1 / 2)
    (hpq : q ≤ p) (hp1 : p ≤ 1) :
    regRatio3 p q ≤ regRatio1 p q ↔ p ≤ 1 - (1 - 2 * q) ^ 2 / (1 - q) := by
  have hlt1 : q < 1 := hq1.trans_lt (by norm_num)
  have h1q : 0 < 1 - q := sub_pos.2 hlt1
  rw [regRatio3_le_regRatio1_iff hq0 hlt1 hpq hp1,
    Real.le_sqrt (by linarith) (mul_nonneg (sub_nonneg.2 hp1) h1q.le), le_sub_iff_add_le,
    ← div_le_iff₀ h1q]
  constructor <;> intro h <;> linarith

/-- Sharp comparison $R_1(p, q) \le R_2(p, q)$ on $[q, 1]$ (`ratio_regular_properties` item 5
sharp boundary). -/
theorem regRatio1_le_regRatio2_iff {p q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hpq : q ≤ p)
    (hp1 : p ≤ 1) :
    regRatio1 p q ≤ regRatio2 p q ↔ 2 * Real.sqrt q / (1 + Real.sqrt q) ≤ p := by
  have hp0 : 0 < p := hq0.trans_le hpq
  have h1q : 0 < 1 - q := sub_pos.2 hq1
  have hsqq : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq0.le
  have hsqq_lt : Real.sqrt q < 1 := by rw [Real.sqrt_lt' zero_lt_one]; linarith
  have h1sq : 0 < 1 - Real.sqrt ((1 - p) * (1 - q)) := by
    rw [sub_pos, Real.sqrt_lt' zero_lt_one]; nlinarith
  rw [regRatio1_def, regRatio2_def, div_le_iff₀ (sq_pos_of_pos h1sq),
    mul_le_mul_iff_right₀ hp0]
  conv_lhs => arg 1; rw [← hsqq]
  rw [sq_le_sq₀ (Real.sqrt_nonneg q) h1sq.le, le_sub_iff_add_le, add_comm,
    ← le_sub_iff_add_le, Real.sqrt_le_left (sub_nonneg.2 hsqq_lt.le), ← le_div_iff₀ h1q,
    sub_le_comm]
  have hcut : 1 - (1 - Real.sqrt q) ^ 2 / (1 - q) = 2 * Real.sqrt q / (1 + Real.sqrt q) := by
    have hq_fac : 1 - q = (1 - Real.sqrt q) * (1 + Real.sqrt q) := by linear_combination hsqq
    rw [hq_fac]
    field_simp [(sub_pos.2 hsqq_lt).ne', (by positivity : 0 < 1 + Real.sqrt q)]; ring
  rw [hcut]

/-- Repaired item 5 of `ratio_regular_properties`: at the cutoff $p_{\mathrm{cut}} = 1 -
(1 - 2q)^2 / (1 - q)$, $R_1(p_{\mathrm{cut}}, q) \le R_2(p_{\mathrm{cut}}, q) \iff q \ge 1/4$. -/
theorem regRatio1_le_regRatio2_at_cut_iff {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1 / 2) :
    let pCut := 1 - (1 - 2 * q) ^ 2 / (1 - q)
    regRatio1 pCut q ≤ regRatio2 pCut q ↔ 1 / 4 ≤ q := by
  intro pCut
  have h1q : 0 < 1 - q := sub_pos.2 (hq1.trans_lt (by norm_num))
  have hpCut_pos : 0 < pCut := by dsimp [pCut]; rw [sub_pos, div_lt_one h1q]; nlinarith
  have hprod : (1 - pCut) * (1 - q) = (1 - 2 * q) ^ 2 := by
    dsimp [pCut]; field_simp [h1q.ne']; ring
  rw [regRatio1_def, regRatio2_def, hprod, Real.sqrt_sq (by linarith),
    show (1 - (1 - 2 * q) : ℝ) = 2 * q by ring, div_le_iff₀ (sq_pos_of_pos (by linarith)),
    mul_le_mul_iff_right₀ hpCut_pos]
  constructor <;> intro h <;> nlinarith

/-- Bundled regular-case regime properties (`ratio_regular_properties`, sharp repaired form). -/
theorem ratio_regular_properties {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ((∀ p ∈ Set.Icc q 1, regRatio3 p q ≤ regRatio1 p q) ↔ 1 / 2 ≤ q) ∧
      ((∀ p ∈ Set.Icc q 1, regRatio3 p q ≤ regRatio2 p q) ↔ (3 - Real.sqrt 5) / 2 ≤ q) ∧
      (q ≤ 1 / 2 → ∀ p ∈ Set.Icc q 1,
        regRatio3 p q ≤ regRatio1 p q ↔ p ≤ 1 - (1 - 2 * q) ^ 2 / (1 - q)) ∧
      AntitoneOn (fun p ↦ regRatio1 p q) (Set.Icc q 1) ∧
      MonotoneOn (fun p ↦ regRatio2 p q) (Set.Icc 0 1) ∧
      MonotoneOn (fun p ↦ regRatio3 p q) (Set.Icc 0 1) ∧
      (∀ p ∈ Set.Icc q 1,
        regRatio1 p q ≤ regRatio2 p q ↔ 2 * Real.sqrt q / (1 + Real.sqrt q) ≤ p) :=
  ⟨forall_regRatio3_le_regRatio1_iff hq0 hq1,
    forall_regRatio3_le_regRatio2_iff hq0 hq1,
    fun hq _p hp ↦ regRatio3_le_regRatio1_of_le_half_iff hq0 hq hp.1 hp.2,
    regRatio1_antitoneOn hq0 hq1, regRatio2_monotoneOn q, regRatio3_monotoneOn hq0 hq1,
    fun _p hp ↦ regRatio1_le_regRatio2_iff hq0 hq1 hp.1 hp.2⟩

/-- Optimal deterministic posted price $p^*_d(w, q)$ for regular distributions ($\alpha = 0$) from
`thm:deterministic_perf_close`. -/
def optDetPriceRegular (w q : ℝ) : ℝ :=
  w * if q ≤ 1 / 4 then 2 * Real.sqrt q / (1 + Real.sqrt q)
    else if q ≤ 1 / 2 then q * (3 - 4 * q) / (1 - q)
    else 1

theorem optDetPriceRegular_def (w q : ℝ) :
    optDetPriceRegular w q =
      w * if q ≤ 1 / 4 then 2 * Real.sqrt q / (1 + Real.sqrt q)
        else if q ≤ 1 / 2 then q * (3 - 4 * q) / (1 - q)
        else 1 := by
  rfl

/-- Optimal deterministic maximin competitive ratio for regular distributions ($\alpha = 0$) from
`thm:deterministic_perf_close`. -/
def optDetRatioRegular (q : ℝ) : ℝ :=
  if q ≤ 1 / 4 then 2 * Real.sqrt q / (1 + Real.sqrt q)
  else if q ≤ 1 / 2 then (3 - 4 * q) / (4 * (1 - q))
  else 1 - q

theorem optDetRatioRegular_def (q : ℝ) :
    optDetRatioRegular q =
      if q ≤ 1 / 4 then 2 * Real.sqrt q / (1 + Real.sqrt q)
      else if q ≤ 1 / 2 then (3 - 4 * q) / (4 * (1 - q))
      else 1 - q := by
  rfl

private lemma regular_opt_eval {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    let pStar := optDetPriceRegular 1 q
    pStar ∈ Set.Icc q 1 ∧
      min (regRatio1 pStar q) (min (regRatio2 pStar q) (regRatio3 pStar q)) =
        optDetRatioRegular q ∧
      ∀ p ∈ Set.Icc q 1,
        min (regRatio1 p q) (min (regRatio2 p q) (regRatio3 p q)) ≤ optDetRatioRegular q := by
  intro pStar
  have hR1_anti := regRatio1_antitoneOn hq0 hq1
  have hR3_mono := regRatio3_monotoneOn hq0 hq1
  by_cases h14 : q ≤ 1 / 4
  · have hp_eq : pStar = 2 * Real.sqrt q / (1 + Real.sqrt q) := by
      rw [show pStar = optDetPriceRegular 1 q from rfl, optDetPriceRegular_def, one_mul,
        ite_eq_left_iff.mpr fun h ↦ absurd h14 h]
    have hopt_eq : optDetRatioRegular q = pStar := by
      rw [optDetRatioRegular_def, ite_eq_left_iff.mpr fun h ↦ absurd h14 h, hp_eq]
    have hsq : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq0.le
    have hsq_nn : 0 ≤ Real.sqrt q := Real.sqrt_nonneg q
    have hsq_le : Real.sqrt q ≤ 1 / 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]; exact Real.sqrt_le_sqrt (by linarith)
    have hp_mem : pStar ∈ Set.Icc q 1 := by
      rw [hp_eq]
      exact ⟨(le_div_iff₀ (by positivity)).2 (by nlinarith),
        (div_le_one (by positivity)).2 (by linarith)⟩
    have hq_fac : 1 - q = (1 - Real.sqrt q) * (1 + Real.sqrt q) := by linear_combination hsq
    have hprod : (1 - pStar) * (1 - q) = (1 - Real.sqrt q) ^ 2 := by
      rw [hp_eq, hq_fac]; field_simp [(by positivity : 0 < 1 + Real.sqrt q)]; ring
    have hR1_eq : regRatio1 pStar q = pStar := by
      rw [regRatio1_def, hprod, Real.sqrt_sq (by linarith),
        show (1 - (1 - Real.sqrt q) : ℝ) = Real.sqrt q by ring, hsq,
        mul_div_cancel_right₀ _ hq0.ne']
    have hR1_le_R3 : pStar ≤ regRatio3 pStar q := by
      rw [regRatio3_def]
      have hden : 0 < 1 - (1 - q) * (1 - pStar) := by nlinarith [hp_mem.1, hp_mem.2]
      rw [le_div_iff₀ hden]
      exact mul_le_mul_of_nonneg_left
        (by linarith [hprod, show q ≤ (1 - Real.sqrt q) ^ 2 by nlinarith]) (hq0.le.trans hp_mem.1)
    have hmin_eq : min (regRatio1 pStar q) (min (regRatio2 pStar q) (regRatio3 pStar q)) =
        optDetRatioRegular q := by
      rw [hopt_eq, hR1_eq, regRatio2_def, min_eq_left hR1_le_R3, min_self]
    refine ⟨hp_mem, hmin_eq, fun p hp ↦ ?_⟩
    rw [hopt_eq]
    rcases le_total p pStar with hle | hge
    · exact (min_le_right _ _).trans ((min_le_left _ _).trans (by simpa [regRatio2_def] using hle))
    · exact (min_le_left _ _).trans ((hR1_anti hp_mem hp hge).trans_eq hR1_eq)
  · by_cases h12 : q ≤ 1 / 2
    · have h1q : 0 < 1 - q := sub_pos.2 hq1
      have hp_eq : pStar = q * (3 - 4 * q) / (1 - q) := by
        rw [show pStar = optDetPriceRegular 1 q from rfl, optDetPriceRegular_def, one_mul,
          ite_eq_right_iff.mpr fun h ↦ absurd h h14, ite_eq_left_iff.mpr fun h ↦ absurd h12 h]
      have hp_cut : pStar = 1 - (1 - 2 * q) ^ 2 / (1 - q) := by
        rw [hp_eq]; field_simp [h1q.ne']; ring
      have hopt_eq : optDetRatioRegular q = (3 - 4 * q) / (4 * (1 - q)) := by
        rw [optDetRatioRegular_def, ite_eq_right_iff.mpr fun h ↦ absurd h h14,
          ite_eq_left_iff.mpr fun h ↦ absurd h12 h]
      have hp_mem : pStar ∈ Set.Icc q 1 := by
        rw [hp_eq]; exact ⟨(le_div_iff₀ h1q).2 (by nlinarith), (div_le_one h1q).2 (by nlinarith)⟩
      have hR3_val : regRatio3 pStar q = (3 - 4 * q) / (4 * (1 - q)) := by
        rw [regRatio3_def, hp_eq,
          show 1 - (1 - q) * (1 - q * (3 - 4 * q) / (1 - q)) = 4 * q * (1 - q) by
            field_simp [h1q.ne']; ring]
        field_simp [hq0.ne', h1q.ne']
      have hR1_val : regRatio1 pStar q = (3 - 4 * q) / (4 * (1 - q)) := by
        have hprod : (1 - pStar) * (1 - q) = (1 - 2 * q) ^ 2 := by
          rw [hp_cut]; field_simp [h1q.ne']; ring
        rw [regRatio1_def, hprod, Real.sqrt_sq (by linarith),
          show (1 - (1 - 2 * q) : ℝ) = 2 * q by ring, hp_eq]
        field_simp [hq0.ne', h1q.ne']; ring
      have hR3_le_R2 : regRatio3 pStar q ≤ regRatio2 pStar q := by
        rw [hR3_val, regRatio2_def, hp_eq, div_le_div_iff₀ (by positivity) h1q]; nlinarith
      refine ⟨hp_mem, ?_, fun p hp ↦ ?_⟩
      · rw [hopt_eq, min_comm (regRatio2 pStar q) (regRatio3 pStar q), min_eq_left hR3_le_R2,
          hR1_val, hR3_val, min_self]
      · rw [hopt_eq]
        rcases le_total p pStar with hle | hge
        · exact (min_le_right _ _).trans ((min_le_right _ _).trans
            ((hR3_mono ⟨hq0.le.trans hp.1, hp.2⟩ ⟨hq0.le.trans hp_mem.1, hp_mem.2⟩ hle).trans_eq
              hR3_val))
        · exact (min_le_left _ _).trans ((hR1_anti hp_mem hp hge).trans_eq hR1_val)
    · have hp_eq : pStar = 1 := by
        rw [show pStar = optDetPriceRegular 1 q from rfl, optDetPriceRegular_def, one_mul,
          ite_eq_right_iff.mpr fun h ↦ absurd h h14, ite_eq_right_iff.mpr fun h ↦ absurd h h12]
      have hopt_eq : optDetRatioRegular q = 1 - q := by
        rw [optDetRatioRegular_def, ite_eq_right_iff.mpr fun h ↦ absurd h h14,
          ite_eq_right_iff.mpr fun h ↦ absurd h h12]
      have hp_mem : pStar ∈ Set.Icc q 1 := by rw [hp_eq]; exact ⟨hq1.le, le_rfl⟩
      have hR3_val : regRatio3 1 q = 1 - q := by simp [regRatio3_def]
      have hmin_eq : min (regRatio1 pStar q) (min (regRatio2 pStar q) (regRatio3 pStar q)) =
          optDetRatioRegular q := by
        rw [hp_eq, hopt_eq, hR3_val, show regRatio1 1 q = q by simp [regRatio1_def], regRatio2_def,
          min_eq_right (by linarith : 1 - q ≤ 1), min_eq_right (by linarith : 1 - q ≤ q)]
      refine ⟨hp_mem, hmin_eq, fun p hp ↦ ?_⟩
      rw [hopt_eq]
      exact (min_le_right _ _).trans ((min_le_right _ _).trans
        ((hR3_mono ⟨hq0.le.trans hp.1, hp.2⟩ ⟨zero_le_one, le_rfl⟩ hp.2).trans_eq hR3_val))

/-- Closed-form deterministic maximin competitive ratio for regular distributions ($\alpha = 0$)
(`thm:deterministic_perf_close`). -/
theorem maximinRatio_detMechSet_regular {w q : ℝ} (hw : 0 < w) (hq0 : 0 < q) (hq1 : q < 1) :
    maximinRatio detMechSet (alphaRegularDistSet 0 w {q}) = optDetRatioRegular q := by
  obtain ⟨hp_mem, hmin_eq, hle⟩ := regular_opt_eval hq0 hq1
  rw [maximinRatio_detMechSet_regular_eq_sSup hw hq0 hq1]
  refine le_antisymm (csSup_le ⟨_, optDetPriceRegular 1 q, hp_mem, rfl⟩ ?_) ?_
  · rintro _ ⟨p, hp, rfl⟩; exact hle p hp
  · rw [← hmin_eq]
    exact le_csSup ⟨optDetRatioRegular q, by rintro _ ⟨p, hp, rfl⟩; exact hle p hp⟩
      ⟨optDetPriceRegular 1 q, hp_mem, rfl⟩

/-- Attainment of `maximinRatio_detMechSet_regular` by `Measure.dirac (optDetPriceRegular w q)`
(`thm:deterministic_perf_close`, $\alpha = 0$). -/
theorem worstCaseRatio_optDetPriceRegular {w q : ℝ} (hw : 0 < w) (hq0 : 0 < q) (hq1 : q < 1) :
    worstCaseRatio (Measure.dirac (optDetPriceRegular w q)) (alphaRegularDistSet 0 w {q}) =
      maximinRatio detMechSet (alphaRegularDistSet 0 w {q}) := by
  obtain ⟨hp_mem, hmin_eq, _⟩ := regular_opt_eval hq0 hq1
  have hu0 : 0 ≤ optDetPriceRegular 1 q := hq0.le.trans hp_mem.1
  have hres : optDetPriceRegular w q = w * optDetPriceRegular 1 q := by
    simp [optDetPriceRegular_def]
  rw [hres, worstCaseRatio_dirac_alphaRegular_rescale le_rfl zero_le_one hw hq0 hq1 hu0,
    worstCaseRatio_dirac_reducedDistSet_regular_eq_min hq0 hq1 hp_mem.1 hp_mem.2, hmin_eq,
    maximinRatio_detMechSet_regular hw hq0 hq1]

end Papers.arxiv_2103_05611
