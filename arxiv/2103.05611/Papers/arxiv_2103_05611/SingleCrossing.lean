module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amine Allouah, Achraf Bahamou, and Omar Besbes, "Optimal Pricing with a Single Point",
arXiv:2103.05611 (v2), https://arxiv.org/abs/2103.05611. Original paper copyright (c) 2021 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2103_05611.Model
public import Papers.arxiv_2103_05611.ParetoKernel

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.LeftRightLim

/-!
# Constant $\alpha$-Virtual Value and Single Crossing Property

This module formalizes the constant $\alpha$-virtual value lemma and the single-crossing bounds
for $\alpha$-strongly regular distributions from Appendix A.1 (`lem:const` and
`lemma:singlecross`) of Amine Allouah, Achraf Bahamou, and Omar Besbes, *Optimal Pricing with a
Single Point* (`arXiv:2103.05611v2`).

## Main results

* `Papers.arxiv_2103_05611.condSurvivalH_alphaVirtualValue`,
  `Papers.arxiv_2103_05611.condSurvivalH_deriv_alphaVirtualValue`: constancy of the
  $\alpha$-virtual value of $\overline{H}_\alpha(\cdot \mid (w, q_w), (w', q_{w'}))$ (`lem:const`).
* `Papers.arxiv_2103_05611.singleCrossing_alphaRegular_le`,
  `Papers.arxiv_2103_05611.singleCrossing_alphaRegular_ge`: single-crossing bounds comparing any
  $\alpha$-strongly regular survival curve $\overline{F}_\mu$ to $\overline{H}_\alpha$
  (`lemma:singlecross`).

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2103_05611

private lemma nhdsWithin_Ioo_neBot_left {a b : ℝ} (hab : a < b) :
    (nhdsWithin a (Set.Ioo a b)).NeBot :=
  mem_closure_iff_nhdsWithin_neBot.1 (by rw [closure_Ioo hab.ne]; exact ⟨le_rfl, hab.le⟩)

private lemma nhdsWithin_Ioo_neBot_right {a b : ℝ} (hab : a < b) :
    (nhdsWithin b (Set.Ioo a b)).NeBot :=
  mem_closure_iff_nhdsWithin_neBot.1 (by rw [closure_Ioo hab.ne]; exact ⟨hab.le, le_rfl⟩)

/-! ### Constant $\alpha$-virtual value of $\overline{H}_\alpha$ (`lem:const`) -/

/-- Power identity $(\Gamma_\alpha(v))^{\alpha - 1} = 1 + (1 - \alpha) v$ for $\alpha \le 1$ and
$v \ge 0$. -/
theorem gammaAlpha_rpow_sub_one {α v : ℝ} (hα1 : α ≤ 1) (hv : 0 ≤ v) :
    (gammaAlpha α v) ^ (α - 1) = 1 + (1 - α) * v := by
  by_cases h : α < 1
  · rw [gammaAlpha_of_lt_one h]
    have h1α : 0 < 1 - α := sub_pos.2 h
    have hbase : 0 ≤ 1 + (1 - α) * v := by linarith [mul_nonneg h1α.le hv]
    rw [← Real.rpow_mul hbase,
      show -(1 / (1 - α)) * (α - 1) = 1 by field_simp [h1α.ne']; ring, Real.rpow_one]
  · obtain rfl : α = 1 := le_antisymm hα1 (not_lt.1 h)
    simp

/-- Constancy of the $\alpha$-virtual value of $\overline{H}_\alpha(\cdot \mid (w, q_w),
(w', q_{w'}))$ on $(w, \infty)$ (`lem:const`). -/
theorem condSurvivalH_alphaVirtualValue {α v w qw w' qw' : ℝ} (hα1 : α ≤ 1) (hww' : w < w')
    (hqw : 0 < qw) (hqw' : 0 < qw') (hqlt : qw' < qw) (hv : w < v) :
    let h := qw * (gammaAlphaInv α (qw' / qw) / (w' - w)) *
      (gammaAlpha α (gammaAlphaInv α (qw' / qw) * ((v - w) / (w' - w)))) ^ (2 - α)
    (1 - α) * v - condSurvivalH α v w qw w' qw' / h =
      (1 - α) * w - (w' - w) / gammaAlphaInv α (qw' / qw) := by
  intro h
  rw [condSurvivalH_of_gt hv hqw']
  set u : ℝ := gammaAlphaInv α (qw' / qw) * ((v - w) / (w' - w))
  have hinv : 0 < gammaAlphaInv α (qw' / qw) :=
    gammaAlphaInv_pos (div_pos hqw' hqw) ((div_lt_one hqw).2 hqlt)
  have hu : 0 ≤ u := mul_nonneg hinv.le (div_nonneg (sub_pos.2 hv).le (sub_pos.2 hww').le)
  have hgpos : 0 < gammaAlpha α u := gammaAlpha_pos hα1 hu
  have hdiv : gammaAlpha α u / (gammaAlpha α u) ^ (2 - α) = (gammaAlpha α u) ^ (α - 1) := by
    conv_lhs => arg 1; rw [← Real.rpow_one (gammaAlpha α u)]
    rw [← Real.rpow_sub hgpos, show (1 : ℝ) - (2 - α) = α - 1 by ring]
  have hrat : (qw * gammaAlpha α u) / h =
      ((w' - w) / gammaAlphaInv α (qw' / qw)) *
        (gammaAlpha α u / (gammaAlpha α u) ^ (2 - α)) := by
    dsimp [h, u]; field_simp [hqw.ne', hinv.ne', (sub_pos.2 hww').ne']
  rw [hrat, hdiv, gammaAlpha_rpow_sub_one hα1 hu]
  dsimp [u]; field_simp [hinv.ne', (sub_pos.2 hww').ne']; ring

/-- Derivative formulation of `condSurvivalH_alphaVirtualValue` using `-deriv` of
$t \mapsto \overline{H}_\alpha(t \mid (w, q_w), (w', q_{w'}))$. -/
theorem condSurvivalH_deriv_alphaVirtualValue {α v w qw w' qw' : ℝ} (hα1 : α ≤ 1) (hww' : w < w')
    (hqw : 0 < qw) (hqw' : 0 < qw') (hqlt : qw' < qw) (hv : w < v) :
    (1 - α) * v -
        condSurvivalH α v w qw w' qw' /
          (-deriv (fun t ↦ condSurvivalH α t w qw w' qw') v) =
      (1 - α) * w - (w' - w) / gammaAlphaInv α (qw' / qw) := by
  rw [(hasDerivAt_condSurvivalH hα1 hww' hqw hqw' hqlt.le hv).deriv, neg_neg]
  exact condSurvivalH_alphaVirtualValue hα1 hww' hqw hqw' hqlt hv

/-! ### Single crossing property (`lemma:singlecross`) -/

private lemma continuousOn_gammaAlpha_Ici {α : ℝ} (hα1 : α ≤ 1) :
    ContinuousOn (gammaAlpha α) (Set.Ici 0) := by
  by_cases h : α < 1
  · have hfun : gammaAlpha α = fun t ↦ (1 + (1 - α) * t) ^ (-(1 / (1 - α))) := by
      ext t; exact gammaAlpha_of_lt_one h t
    rw [hfun]
    refine ContinuousOn.rpow_const (by fun_prop) fun t ht ↦ Or.inl ?_
    linarith [mul_nonneg (sub_nonneg.2 hα1) ht]
  · obtain rfl : α = 1 := le_antisymm hα1 (not_lt.1 h)
    have hfun : gammaAlpha 1 = fun t ↦ Real.exp (-t) := by ext t; exact gammaAlpha_one t
    rw [hfun]; fun_prop

/-- Continuity of the negative derivative (density) of
$\overline{H}_\alpha(\cdot \mid (w, q_w), (w', q_{w'}))$ on $[w, \infty)$. -/
theorem continuousOn_condSurvivalH_deriv {α w qw w' qw' : ℝ} (hα1 : α ≤ 1)
    (hww' : w < w') (hqw : 0 < qw) (hqw' : 0 < qw') (hle : qw' ≤ qw) :
    ContinuousOn (fun t ↦
      qw * (gammaAlphaInv α (qw' / qw) / (w' - w)) *
        (gammaAlpha α (gammaAlphaInv α (qw' / qw) * ((t - w) / (w' - w)))) ^ (2 - α))
      (Set.Ici w) := by
  have hinv : 0 ≤ gammaAlphaInv α (qw' / qw) :=
    gammaAlphaInv_nonneg hα1 (div_pos hqw' hqw) ((div_le_one hqw).2 hle)
  have hmaps : Set.MapsTo
      (fun t ↦ gammaAlphaInv α (qw' / qw) * ((t - w) / (w' - w))) (Set.Ici w) (Set.Ici 0) :=
    fun t ht ↦ mul_nonneg hinv (div_nonneg (sub_nonneg.2 ht) (sub_pos.2 hww').le)
  refine ContinuousOn.const_mul (ContinuousOn.rpow_const
    ((continuousOn_gammaAlpha_Ici hα1).comp (by fun_prop) hmaps)
    fun t ht ↦ Or.inl (gammaAlpha_pos hα1 (hmaps ht)).ne') _

/-- Strict positivity of the density of $\overline{H}_\alpha(\cdot \mid (w, q_w), (w', q_{w'}))$
on $[w, \infty)$ when $q_{w'} < q_w$. -/
theorem condSurvivalH_density_pos {α w qw w' qw' t : ℝ} (hα1 : α ≤ 1) (hww' : w < w')
    (hqw : 0 < qw) (hqw' : 0 < qw') (hqlt : qw' < qw) (hwt : w ≤ t) :
    0 < qw * (gammaAlphaInv α (qw' / qw) / (w' - w)) *
      (gammaAlpha α (gammaAlphaInv α (qw' / qw) * ((t - w) / (w' - w)))) ^ (2 - α) := by
  have hinv : 0 < gammaAlphaInv α (qw' / qw) :=
    gammaAlphaInv_pos (div_pos hqw' hqw) ((div_lt_one hqw).2 hqlt)
  have harg : 0 ≤ gammaAlphaInv α (qw' / qw) * ((t - w) / (w' - w)) :=
    mul_nonneg hinv.le (div_nonneg (sub_nonneg.2 hwt) (sub_pos.2 hww').le)
  positivity [gammaAlpha_pos hα1 harg]

private lemma intervalIntegral_pos_of_pos {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : IntervalIntegrable f volume a b) (hpos : ∀ t ∈ Set.Ioc a b, 0 < f t) :
    0 < ∫ t in a..b, f t := by
  rw [intervalIntegral.integral_of_le hab.le,
    MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ (hpos t ht).le)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).1 hf)]
  refine lt_of_lt_of_le (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_pos.2 (sub_pos.2 hab))
    (measure_mono fun (t : ℝ) (ht : t ∈ Set.Ioc a b) ↦ ⟨(hpos t ht).ne', ht⟩)

/-- Integration-by-parts identity for any locally absolutely continuous survival curve `survival μ`
with integrable density `f` on `[a, b)` against a `C^1` weight `g`. -/
theorem survival_mul_sub_eq_integral {μ : Measure ℝ} {a : ℝ} {b : WithTop ℝ} {f : ℝ → ℝ}
    (hcont : ContinuousOn (survival μ) {v : ℝ | (v : WithTop ℝ) < b})
    (hint : ∀ x y : ℝ, a ≤ x → x ≤ y → (y : WithTop ℝ) < b →
      IntervalIntegrable f volume x y ∧ survival μ x - survival μ y = ∫ t in x..y, f t)
    {x y : ℝ} (hax : a ≤ x) (hxy : x ≤ y) (hyb : (y : WithTop ℝ) < b)
    {g g' : ℝ → ℝ} (hg_deriv : ∀ t ∈ Set.Icc x y, HasDerivAt g (g' t) t)
    (hg'_cont : ContinuousOn g' (Set.Icc x y)) :
    IntervalIntegrable (fun t ↦ g' t * survival μ t - f t * g t) volume x y ∧
      survival μ y * g y - survival μ x * g x =
        ∫ t in x..y, (g' t * survival μ t - f t * g t) := by
  have hF_cont : ContinuousOn (survival μ) (Set.Icc x y) :=
    hcont.mono fun t ht ↦ (WithTop.coe_le_coe.2 ht.2).trans_lt hyb
  have hg_cont : ContinuousOn g (Set.uIcc x y) := by
    rw [Set.uIcc_of_le hxy]; exact fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt
  have hfg_ii := (hint x y hax hxy hyb).1.mul_continuousOn hg_cont
  refine ⟨((hg'_cont.mul hF_cont).intervalIntegrable_of_Icc hxy).sub hfg_ii, ?_⟩
  rcases eq_or_lt_of_le hxy with rfl | hlt; · simp
  let μ₀ : Measure ℝ := volume.restrict (Set.Ioc x y)
  have hf_int : Integrable f μ₀ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hlt.le).1 (hint x y hax hlt.le hyb).1
  have hg'_int : Integrable g' μ₀ := hg'_cont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hfg_int : Integrable (fun s ↦ f s * g s) μ₀ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hlt.le).1 hfg_ii
  have hg'F_int : Integrable (fun t ↦ g' t * survival μ t) μ₀ :=
    (hg'_cont.mul hF_cont).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  let K : ℝ × ℝ → ℝ :=
    Set.indicator {p : ℝ × ℝ | p.1 ≤ p.2} (fun p ↦ f p.1 * g' p.2)
  have hswap := MeasureTheory.integral_integral_swap (f := fun s t ↦ K (s, t))
    (μ := μ₀) (ν := μ₀)
    ((hf_int.mul_prod hg'_int).indicator (measurableSet_le measurable_fst measurable_snd))
  have hLHS : (∫ s, ∫ t, K (s, t) ∂μ₀ ∂μ₀) =
      (survival μ x - survival μ y) * g y - ∫ s in Set.Ioc x y, f s * g s := by
    have hinner : ∀ s ∈ Set.Ioc x y, (∫ t, K (s, t) ∂μ₀) = f s * (g y - g s) := fun s hs ↦ by
      have hset : Set.Ici s ∩ Set.Ioc x y = Set.Icc s y := by
        ext t; simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ioc, Set.mem_Icc]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2.2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, hs.1.trans_le h1, h2⟩⟩
      have heq_fn : (fun t ↦ K (s, t)) = Set.indicator (Set.Ici s) (fun t ↦ f s * g' t) := by
        ext t; simp [K, Set.indicator]
      have hg'_sub : ContinuousOn g' (Set.Icc s y) :=
        hg'_cont.mono fun t ht ↦ ⟨hs.1.le.trans ht.1, ht.2⟩
      have hftc_sy : (∫ t in s..y, g' t) = g y - g s :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t ht ↦ hg_deriv t (by
            rw [Set.uIcc_of_le hs.2] at ht; exact ⟨hs.1.le.trans ht.1, ht.2⟩))
          (hg'_sub.intervalIntegrable_of_Icc hs.2)
      rw [heq_fn, MeasureTheory.integral_indicator measurableSet_Ici,
        Measure.restrict_restrict measurableSet_Ici, hset,
        MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hs.2,
        intervalIntegral.integral_const_mul, hftc_sy]
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc
        fun s hs ↦ by rw [hinner s hs, mul_sub],
      MeasureTheory.integral_sub (hf_int.mul_const (g y)) hfg_int,
      MeasureTheory.integral_mul_const (g y) f,
      ← intervalIntegral.integral_of_le hlt.le, ← (hint x y hax hlt.le hyb).2]
  have hRHS : (∫ t, ∫ s, K (s, t) ∂μ₀ ∂μ₀) =
      survival μ x * (g y - g x) - ∫ t in Set.Ioc x y, g' t * survival μ t := by
    have hinner : ∀ t ∈ Set.Ioc x y, (∫ s, K (s, t) ∂μ₀) = (survival μ x - survival μ t) * g' t :=
      fun t ht ↦ by
        have hset : Set.Iic t ∩ Set.Ioc x y = Set.Ioc x t := by
          ext s; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2.1, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans ht.2⟩⟩
        have heq_fn : (fun s ↦ K (s, t)) = Set.indicator (Set.Iic t) (fun s ↦ f s * g' t) := by
          ext s; simp [K, Set.indicator]
        rw [heq_fn, MeasureTheory.integral_indicator measurableSet_Iic,
          Measure.restrict_restrict measurableSet_Iic, hset,
          ← intervalIntegral.integral_of_le ht.1.le, intervalIntegral.integral_mul_const,
          ← (hint x t hax ht.1.le ((WithTop.coe_le_coe.2 ht.2).trans_lt hyb)).2]
    have hftc : (∫ t in Set.Ioc x y, g' t) = g y - g x := by
      rw [← intervalIntegral.integral_of_le hlt.le]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht ↦ hg_deriv t (Set.uIcc_of_le hlt.le ▸ ht))
        (hg'_cont.intervalIntegrable_of_Icc hlt.le)
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc
        (g := fun t ↦ survival μ x * g' t - g' t * survival μ t)
        fun t ht ↦ by rw [hinner t ht]; ring,
      MeasureTheory.integral_sub (hg'_int.const_mul (survival μ x)) hg'F_int,
      MeasureTheory.integral_const_mul (survival μ x) g', hftc]
  rw [intervalIntegral.integral_of_le hlt.le, MeasureTheory.integral_sub hg'F_int hfg_int]
  linarith [hswap, hLHS, hRHS]

private lemma condSurvivalH_quot_eq_integral {α w qw w' qw' : ℝ} {μ : Measure ℝ}
    {a : ℝ} {b : WithTop ℝ} {f : ℝ → ℝ}
    (hα1 : α ≤ 1) (hww' : w < w') (hqw : 0 < qw) (hqw' : 0 < qw') (hqlt : qw' < qw)
    (hcont : ContinuousOn (survival μ) {v : ℝ | (v : WithTop ℝ) < b})
    (hfpos : ∀ v : ℝ, (a : WithTop ℝ) < (v : WithTop ℝ) → (v : WithTop ℝ) < b → 0 < f v)
    (hint : ∀ x y : ℝ, a ≤ x → x ≤ y → (y : WithTop ℝ) < b →
      IntervalIntegrable f volume x y ∧ survival μ x - survival μ y = ∫ t in x..y, f t)
    {x y : ℝ} (hax : a < x) (hwx : w < x) (hxy : x ≤ y) (hyb : (y : WithTop ℝ) < b) :
    let H := fun t ↦ condSurvivalH α t w qw w' qw'
    let h := fun t ↦ qw * (gammaAlphaInv α (qw' / qw) / (w' - w)) *
      (gammaAlpha α (gammaAlphaInv α (qw' / qw) * ((t - w) / (w' - w)))) ^ (2 - α)
    let c₀ := (1 - α) * w - (w' - w) / gammaAlphaInv α (qw' / qw)
    let φ := fun t ↦ (1 - α) * t - survival μ t / f t
    IntervalIntegrable (fun t ↦ (f t * h t / (H t) ^ 2) * (c₀ - φ t)) volume x y ∧
      survival μ y / H y - survival μ x / H x =
        ∫ t in x..y, (f t * h t / (H t) ^ 2) * (c₀ - φ t) := by
  intro H h c₀ φ
  have hg_deriv : ∀ t ∈ Set.Icc x y, HasDerivAt (fun s ↦ (H s)⁻¹) (h t / (H t) ^ 2) t :=
    fun t ht ↦ ((hasDerivAt_condSurvivalH hα1 hww' hqw hqw' hqlt.le (hwx.trans_le ht.1)).inv
      (condSurvivalH_pos hα1 hww' hqw hqw' hqlt.le).ne').congr_deriv (by ring)
  have hg'_cont : ContinuousOn (fun t ↦ h t / (H t) ^ 2) (Set.Icc x y) := by
    have hsub : Set.Icc x y ⊆ Set.Ici w := fun t ht ↦ (hwx.trans_le ht.1).le
    exact ((continuousOn_condSurvivalH_deriv hα1 hww' hqw hqw' hqlt.le).mono hsub).div
      (((continuousOn_condSurvivalH hα1 hww' hqw hqw' hqlt.le).mono hsub).pow 2)
      fun t _ ↦ pow_ne_zero 2 (condSurvivalH_pos hα1 hww' hqw hqw' hqlt.le).ne'
  obtain ⟨hInt, hEq⟩ := survival_mul_sub_eq_integral hcont hint hax.le hxy hyb hg_deriv hg'_cont
  have hcongr : Set.EqOn (fun t ↦ (h t / (H t) ^ 2) * survival μ t - f t * (H t)⁻¹)
      (fun t ↦ (f t * h t / (H t) ^ 2) * (c₀ - φ t)) (Set.uIcc x y) := fun t ht ↦ by
    rw [Set.uIcc_of_le hxy] at ht
    have hft := hfpos t (WithTop.coe_lt_coe.2 (hax.trans_le ht.1))
      ((WithTop.coe_le_coe.2 ht.2).trans_lt hyb)
    have hHt : 0 < H t := condSurvivalH_pos hα1 hww' hqw hqw' hqlt.le
    have hht : 0 < h t := condSurvivalH_density_pos hα1 hww' hqw hqw' hqlt (hwx.trans_le ht.1).le
    have hvirt := condSurvivalH_alphaVirtualValue hα1 hww' hqw hqw' hqlt (hwx.trans_le ht.1)
    have hH_eq : H t = h t * ((1 - α) * t - c₀) := by
      have h1 : H t / h t = (1 - α) * t - c₀ := by linarith
      rw [← h1]; field_simp [hht.ne']
    dsimp [φ]; rw [hH_eq]; field_simp [hHt.ne', hft.ne']; ring
  have hInt2 : IntervalIntegrable (fun t ↦ (f t * h t / (H t) ^ 2) * (c₀ - φ t)) volume x y := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hxy] at hInt ⊢
    exact hInt.congr_fun (fun t ht ↦ hcongr (Set.Icc_subset_uIcc (Set.Ioc_subset_Icc_self ht)))
      measurableSet_Ioc
  rw [← div_eq_mul_inv, ← div_eq_mul_inv] at hEq
  exact ⟨hInt2, by rw [hEq, intervalIntegral.integral_congr hcongr]⟩

private lemma condSurvivalH_quot_le_of_phi_le {α w qw w' qw' : ℝ} {μ : Measure ℝ}
    {a : ℝ} {b : WithTop ℝ} {f : ℝ → ℝ}
    (hα1 : α ≤ 1) (hww' : w < w') (hqw : 0 < qw) (hqw' : 0 < qw') (hqlt : qw' < qw)
    (hcont : ContinuousOn (survival μ) {v : ℝ | (v : WithTop ℝ) < b})
    (hfpos : ∀ v : ℝ, (a : WithTop ℝ) < (v : WithTop ℝ) → (v : WithTop ℝ) < b → 0 < f v)
    (hint : ∀ x y : ℝ, a ≤ x → x ≤ y → (y : WithTop ℝ) < b →
      IntervalIntegrable f volume x y ∧ survival μ x - survival μ y = ∫ t in x..y, f t)
    (hmono : MonotoneOn (fun v ↦ (1 - α) * v - survival μ v / f v)
      {v : ℝ | (a : WithTop ℝ) < (v : WithTop ℝ) ∧ (v : WithTop ℝ) < b})
    {x y : ℝ} (hax : a < x) (hwx : w < x) (hxy : x ≤ y) (hyb : (y : WithTop ℝ) < b)
    (hφ : (1 - α) * y - survival μ y / f y ≤
      (1 - α) * w - (w' - w) / gammaAlphaInv α (qw' / qw)) :
    survival μ x / condSurvivalH α x w qw w' qw' ≤
      survival μ y / condSurvivalH α y w qw w' qw' := by
  obtain ⟨_, hEq⟩ :=
    condSurvivalH_quot_eq_integral hα1 hww' hqw hqw' hqlt hcont hfpos hint hax hwx hxy hyb
  rw [← sub_nonneg, hEq, intervalIntegral.integral_of_le hxy]
  refine MeasureTheory.setIntegral_nonneg measurableSet_Ioc fun t ht ↦ ?_
  have hat := WithTop.coe_lt_coe.2 (hax.trans ht.1)
  have htb := (WithTop.coe_le_coe.2 ht.2).trans_lt hyb
  have hft : 0 < f t := hfpos t hat htb
  have hht := condSurvivalH_density_pos hα1 hww' hqw hqw' hqlt (hwx.trans ht.1).le
  have hHt : 0 < condSurvivalH α t w qw w' qw' := condSurvivalH_pos hα1 hww' hqw hqw' hqlt.le
  have hφt := hmono ⟨hat, htb⟩ ⟨WithTop.coe_lt_coe.2 (hax.trans_le hxy), hyb⟩ ht.2
  exact mul_nonneg (by positivity) (by linarith)

private lemma condSurvivalH_quot_le_of_phi_ge {α w qw w' qw' : ℝ} {μ : Measure ℝ}
    {a : ℝ} {b : WithTop ℝ} {f : ℝ → ℝ}
    (hα1 : α ≤ 1) (hww' : w < w') (hqw : 0 < qw) (hqw' : 0 < qw') (hqlt : qw' < qw)
    (hcont : ContinuousOn (survival μ) {v : ℝ | (v : WithTop ℝ) < b})
    (hfpos : ∀ v : ℝ, (a : WithTop ℝ) < (v : WithTop ℝ) → (v : WithTop ℝ) < b → 0 < f v)
    (hint : ∀ x y : ℝ, a ≤ x → x ≤ y → (y : WithTop ℝ) < b →
      IntervalIntegrable f volume x y ∧ survival μ x - survival μ y = ∫ t in x..y, f t)
    (hmono : MonotoneOn (fun v ↦ (1 - α) * v - survival μ v / f v)
      {v : ℝ | (a : WithTop ℝ) < (v : WithTop ℝ) ∧ (v : WithTop ℝ) < b})
    {x y : ℝ} (hax : a < x) (hwx : w < x) (hxy : x ≤ y) (hyb : (y : WithTop ℝ) < b)
    (hφ : (1 - α) * w - (w' - w) / gammaAlphaInv α (qw' / qw) ≤
      (1 - α) * x - survival μ x / f x) :
    survival μ y / condSurvivalH α y w qw w' qw' ≤
      survival μ x / condSurvivalH α x w qw w' qw' := by
  obtain ⟨_, hEq⟩ :=
    condSurvivalH_quot_eq_integral hα1 hww' hqw hqw' hqlt hcont hfpos hint hax hwx hxy hyb
  rw [← sub_nonpos, hEq, intervalIntegral.integral_of_le hxy]
  refine MeasureTheory.setIntegral_nonpos measurableSet_Ioc fun t ht ↦ ?_
  have hat := WithTop.coe_lt_coe.2 (hax.trans ht.1)
  have htb := (WithTop.coe_le_coe.2 ht.2).trans_lt hyb
  have hft : 0 < f t := hfpos t hat htb
  have hht := condSurvivalH_density_pos hα1 hww' hqw hqw' hqlt (hwx.trans ht.1).le
  have hHt : 0 < condSurvivalH α t w qw w' qw' := condSurvivalH_pos hα1 hww' hqw hqw' hqlt.le
  have hφt := hmono ⟨WithTop.coe_lt_coe.2 hax, (WithTop.coe_le_coe.2 hxy).trans_lt hyb⟩
    ⟨hat, htb⟩ ht.1.le
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)

/-- Strictly decreasing property of $\overline{F}_\mu$ on $\{v : 0 < \overline{F}_\mu(v) < 1\}$
for any $\alpha$-strongly regular law $\mu$. -/
theorem survival_lt_of_lt {α v w : ℝ} {μ : Measure ℝ} (hμ : IsAlphaStronglyRegular α μ)
    (hvw : v < w) (hv0 : 0 < survival μ v) (hv1 : survival μ v < 1) :
    survival μ w < survival μ v := by
  rcases hμ with ⟨hm, a, b, f, _, _, hle, hgt, _, _, hfpos, hint, _⟩
  have : IsProbabilityMeasure μ := hm.1
  have hav : a < v := by by_contra! hva; exact hv1.ne (hle v hva)
  have hvb : (v : WithTop ℝ) ≤ b := by by_contra! hbv; exact hv0.ne' (hgt v hbv)
  by_cases hbw : b < (w : WithTop ℝ); · rwa [hgt w hbw]
  have hwb : (w : WithTop ℝ) ≤ b := not_lt.1 hbw
  rcases eq_or_lt_of_le hvb with hveq | hvlt
  · exact absurd (WithTop.coe_le_coe.1 (hwb.trans_eq hveq.symm)) hvw.not_ge
  obtain ⟨z, hvz, hzw, hzb⟩ : ∃ z : ℝ, v < z ∧ z ≤ w ∧ (z : WithTop ℝ) < b := by
    rcases eq_or_lt_of_le hwb with _ | hwlt
    · exact ⟨(v + w) / 2, by linarith, by linarith,
        (WithTop.coe_lt_coe.2 (by linarith)).trans_le hwb⟩
    · exact ⟨w, hvw, le_rfl, hwlt⟩
  obtain ⟨hfi, heq⟩ := hint v z hav.le hvz.le hzb
  have hpos := intervalIntegral_pos_of_pos hvz hfi fun t ht ↦ hfpos t
    (WithTop.coe_lt_coe.2 (hav.trans ht.1)) ((WithTop.coe_le_coe.2 ht.2).trans_lt hzb)
  exact (survival_antitone μ hzw).trans_lt (by linarith)

/-- Single crossing property on $[w, w']$: $\overline{H}_\alpha(v \mid (w, q_w), (w', q_{w'}))
\le \overline{F}_\mu(v)$ for all $v \in [w, w']$ (`lemma:singlecross`, generalized to
$\alpha \le 1$ and $w < w'$). -/
theorem singleCrossing_alphaRegular_le {α w w' v : ℝ} {μ : Measure ℝ} (hα1 : α ≤ 1)
    (hμ : IsAlphaStronglyRegular α μ) (hww' : w < w') (hqw : 0 < survival μ w)
    (hv : v ∈ Set.Icc w w') :
    condSurvivalH α v w (survival μ w) w' (survival μ w') ≤ survival μ v := by
  rcases hμ with ⟨hm, a, b, f, _, _, hle, hgt, hcont, _, hfpos, hint, hmono⟩
  have : IsProbabilityMeasure μ := hm.1
  set qw : ℝ := survival μ w; set qw' : ℝ := survival μ w'
  by_cases hqw'0 : qw' ≤ 0
  · rw [le_antisymm hqw'0 (survival_nonneg μ w'), condSurvivalH_def]
    split_ifs with h1 h2
    · rw [le_antisymm h1 hv.1]
    · exact survival_nonneg μ v
    · exact absurd le_rfl h2
  have hqw' : 0 < qw' := lt_of_not_ge hqw'0
  rcases eq_or_lt_of_le (survival_antitone μ hww'.le) with hqeq | hqlt
  · have hconst : condSurvivalH α v w qw w' qw' = qw := by
      rcases eq_or_lt_of_le hv.1 with rfl | hwv
      · exact condSurvivalH_self α w qw w' qw'
      · rw [condSurvivalH_of_gt hwv hqw', show qw' = qw from hqeq, div_self hqw.ne',
          gammaAlphaInv_one, zero_mul, gammaAlpha_zero, mul_one]
    rw [hconst, ← show qw' = qw from hqeq]; exact survival_antitone μ hv.2
  have haw' : a < w' := by
    by_contra! hw'a; have h1 := hle w' hw'a; have h2 := hle w (hww'.le.trans hw'a); linarith
  have hw'b : (w' : WithTop ℝ) ≤ b := by by_contra! hbw'; exact hqw'.ne' (hgt w' hbw')
  by_cases hva : v ≤ a
  · rw [hle v hva, ← hle w (hv.1.trans hva)]; exact condSurvivalH_le_left hα1 hww' hqw hqlt.le
  have hav : a < v := lt_of_not_ge hva
  rcases eq_or_lt_of_le hv.2 with rfl | hvw'; · rw [condSurvivalH_right hww' hqw hqw']
  have hvb : (v : WithTop ℝ) < b := (WithTop.coe_lt_coe.2 hvw').trans_le hw'b
  rcases eq_or_lt_of_le hv.1 with rfl | hwv; · rw [condSurvivalH_self]
  let w₀ : ℝ := max a w; have hw₀v : w₀ < v := max_lt hav hwv
  let H := fun t ↦ condSurvivalH α t w qw w' qw'
  let c₀ := (1 - α) * w - (w' - w) / gammaAlphaInv α (qw' / qw)
  let φ := fun t ↦ (1 - α) * t - survival μ t / f t
  have hH_pos : 0 < H v := condSurvivalH_pos hα1 hww' hqw hqw' hqlt.le
  suffices hquot : 1 ≤ survival μ v / H v by rwa [one_le_div hH_pos] at hquot
  rcases le_or_gt (φ v) c₀ with hφ_le | hφ_gt
  · have hle_quot : ∀ x ∈ Set.Ioo w₀ v, survival μ x / H x ≤ survival μ v / H v := fun x hx ↦
      condSurvivalH_quot_le_of_phi_le hα1 hww' hqw hqw' hqlt hcont hfpos hint hmono
        ((le_max_left a w).trans_lt hx.1) ((le_max_right a w).trans_lt hx.1) hx.2.le hvb hφ_le
    have hF_lim : Tendsto (survival μ) (nhdsWithin w₀ (Set.Ioo w₀ v)) (nhds (survival μ w₀)) :=
      (hcont w₀ ((WithTop.coe_lt_coe.2 hw₀v).trans hvb)).tendsto.mono_left (nhdsWithin_mono w₀
        fun _ (hx : _ ∈ Set.Ioo w₀ v) ↦ (WithTop.coe_lt_coe.2 (hx.2.trans hvw')).trans_le hw'b)
    have hH_lim : Tendsto H (nhdsWithin w₀ (Set.Ioo w₀ v)) (nhds (H w₀)) :=
      (continuousOn_condSurvivalH hα1 hww' hqw hqw' hqlt.le w₀ (le_max_right a w)).tendsto.mono_left
        (nhdsWithin_mono w₀ fun _ (hx : _ ∈ Set.Ioo w₀ v) ↦ (le_max_right a w).trans hx.1.le)
    have hH_w₀_pos : 0 < H w₀ := condSurvivalH_pos hα1 hww' hqw hqw' hqlt.le
    have : (nhdsWithin w₀ (Set.Ioo w₀ v)).NeBot := nhdsWithin_Ioo_neBot_left hw₀v
    have h1_le_w₀ : 1 ≤ survival μ w₀ / H w₀ := by
      rw [one_le_div hH_w₀_pos]; dsimp only [w₀]
      by_cases hwa : w ≤ a
      · rw [max_eq_left hwa, hle a le_rfl, ← hle w hwa]
        exact condSurvivalH_le_left hα1 hww' hqw hqlt.le
      · rw [max_eq_right (le_of_not_ge hwa)]; dsimp [H]; rw [condSurvivalH_self]
    exact h1_le_w₀.trans (le_of_tendsto (hF_lim.div hH_lim hH_w₀_pos.ne')
      (eventually_nhdsWithin_of_forall hle_quot))
  · have hge_quot : ∀ y ∈ Set.Ioo v w', survival μ y / H y ≤ survival μ v / H v := fun y hy ↦
      condSurvivalH_quot_le_of_phi_ge hα1 hww' hqw hqw' hqlt hcont hfpos hint hmono
        hav hwv hy.1.le ((WithTop.coe_lt_coe.2 hy.2).trans_le hw'b) hφ_gt.le
    have hF_lim : Tendsto (survival μ) (nhdsWithin w' (Set.Ioo v w')) (nhds qw') :=
      (tendsto_survival_nhdsWithin_Iio μ w').mono_left
        (nhdsWithin_mono w' fun _ (hy : _ ∈ Set.Ioo v w') ↦ hy.2)
    have hH_lim : Tendsto H (nhdsWithin w' (Set.Ioo v w')) (nhds qw') := by
      rw [← condSurvivalH_right hww' hqw hqw']
      exact (continuousOn_condSurvivalH hα1 hww' hqw hqw' hqlt.le w' hww'.le).tendsto.mono_left
        (nhdsWithin_mono w' fun _ (hy : _ ∈ Set.Ioo v w') ↦ (hwv.trans hy.1).le)
    have hlim := hF_lim.div hH_lim hqw'.ne'; rw [div_self hqw'.ne'] at hlim
    have : (nhdsWithin w' (Set.Ioo v w')).NeBot := nhdsWithin_Ioo_neBot_right hvw'
    exact le_of_tendsto hlim (eventually_nhdsWithin_of_forall hge_quot)

/-- Single crossing property on $[w', \infty)$: $\overline{F}_\mu(v) \le
\overline{H}_\alpha(v \mid (w, q_w), (w', q_{w'}))$ for all $v \ge w'$ (`lemma:singlecross`,
generalized to $\alpha \le 1$ and $w < w'$). -/
theorem singleCrossing_alphaRegular_ge {α w w' v : ℝ} {μ : Measure ℝ} (hα1 : α ≤ 1)
    (hμ : IsAlphaStronglyRegular α μ) (hww' : w < w') (hqw : 0 < survival μ w)
    (hv : w' ≤ v) :
    survival μ v ≤ condSurvivalH α v w (survival μ w) w' (survival μ w') := by
  have hμ_copy := hμ
  rcases hμ with ⟨hm, a, b, f, _, _, hle, hgt, hcont, _, hfpos, hint, hmono⟩
  have : IsProbabilityMeasure μ := hm.1
  set qw : ℝ := survival μ w; set qw' : ℝ := survival μ w'
  by_cases hqw'0 : qw' ≤ 0
  · have hq0 : survival μ w' = 0 := le_antisymm hqw'0 (survival_nonneg μ w')
    have hnn := condSurvivalH_nonneg (v := v) hα1 hww' hqw (survival_antitone μ hww'.le)
    exact (survival_antitone μ hv).trans (by linarith)
  have hqw' : 0 < qw' := lt_of_not_ge hqw'0
  rcases eq_or_lt_of_le (survival_antitone μ hww'.le) with hqeq | hqlt
  · have hconst : condSurvivalH α v w qw w' qw' = qw := by
      rw [condSurvivalH_of_gt (hww'.trans_le hv) hqw', show qw' = qw from hqeq,
        div_self hqw.ne', gammaAlphaInv_one, zero_mul, gammaAlpha_zero, mul_one]
    rw [hconst]; exact survival_antitone μ (hww'.le.trans hv)
  rcases eq_or_lt_of_le hv with rfl | hw'v; · rw [condSurvivalH_right hww' hqw hqw']
  by_cases hbv : b < (v : WithTop ℝ)
  · rw [hgt v hbv]; exact condSurvivalH_nonneg hα1 hww' hqw hqlt.le
  have hvb : (v : WithTop ℝ) ≤ b := not_lt.1 hbv
  have hw'b : (w' : WithTop ℝ) < b := (WithTop.coe_lt_coe.2 hw'v).trans_le hvb
  have haw' : a < w' := by
    by_contra! hw'a; have h1 := hle w' hw'a; have h2 := hle w (hww'.le.trans hw'a); linarith
  let w₀ : ℝ := max a w; have hw₀w' : w₀ < w' := max_lt haw' hww'
  let H := fun t ↦ condSurvivalH α t w qw w' qw'
  let c₀ := (1 - α) * w - (w' - w) / gammaAlphaInv α (qw' / qw)
  let φ := fun t ↦ (1 - α) * t - survival μ t / f t
  have hc₀_le : c₀ ≤ φ w' := by
    by_contra! hφ_lt
    set x : ℝ := (w₀ + w') / 2
    have hw₀x : w₀ < x := by dsimp [x]; linarith
    have hxw' : x < w' := by dsimp [x]; linarith
    have hax : a < x := (le_max_left a w).trans_lt hw₀x
    have hwx : w < x := (le_max_right a w).trans_lt hw₀x
    obtain ⟨hInt, hEq⟩ := condSurvivalH_quot_eq_integral hα1 hww' hqw hqw' hqlt hcont
      hfpos hint hax hwx hxw'.le hw'b
    have hpos_int : 0 < survival μ w' / H w' - survival μ x / H x := by
      rw [hEq]
      refine intervalIntegral_pos_of_pos hxw' hInt fun t ht ↦ ?_
      have hat := WithTop.coe_lt_coe.2 (hax.trans ht.1)
      have htb := (WithTop.coe_le_coe.2 ht.2).trans_lt hw'b
      have hft := hfpos t hat htb
      have hht := condSurvivalH_density_pos hα1 hww' hqw hqw' hqlt (hwx.trans ht.1).le
      have hHt : 0 < H t := condSurvivalH_pos hα1 hww' hqw hqw' hqlt.le
      have hφt := hmono ⟨hat, htb⟩ ⟨WithTop.coe_lt_coe.2 haw', hw'b⟩ ht.2
      exact mul_pos (by positivity) (by linarith)
    have h1 : survival μ w' / H w' = 1 := by
      dsimp only [H]; change qw' / condSurvivalH α w' w qw w' qw' = 1
      rw [condSurvivalH_right hww' hqw hqw', div_self hqw'.ne']
    have h1_le := (one_le_div (condSurvivalH_pos hα1 hww' hqw hqw' hqlt.le)).2
      (singleCrossing_alphaRegular_le hα1 hμ_copy hww' hqw ⟨hwx.le, hxw'.le⟩)
    linarith
  have hle_lt_b : ∀ y : ℝ, w' < y → (y : WithTop ℝ) < b → survival μ y ≤ H y := fun y hy hyb ↦ by
    have hq := condSurvivalH_quot_le_of_phi_ge hα1 hww' hqw hqw' hqlt hcont hfpos hint hmono
      haw' hww' hy.le hyb hc₀_le
    have h1 : survival μ w' / H w' = 1 := by
      dsimp only [H]; change qw' / condSurvivalH α w' w qw w' qw' = 1
      rw [condSurvivalH_right hww' hqw hqw', div_self hqw'.ne']
    exact (div_le_one (condSurvivalH_pos hα1 hww' hqw hqw' hqlt.le)).1 (by linarith)
  rcases eq_or_lt_of_le hvb with _ | hvlt
  · have hF_lim : Tendsto (survival μ) (nhdsWithin v (Set.Ioo w' v)) (nhds (survival μ v)) :=
      (tendsto_survival_nhdsWithin_Iio μ v).mono_left
        (nhdsWithin_mono v fun _ (hy : _ ∈ Set.Ioo w' v) ↦ hy.2)
    have hH_lim : Tendsto H (nhdsWithin v (Set.Ioo w' v)) (nhds (H v)) :=
      (continuousOn_condSurvivalH hα1 hww' hqw hqw' hqlt.le v
        (hww'.le.trans hw'v.le)).tendsto.mono_left
        (nhdsWithin_mono v fun _ (hy : _ ∈ Set.Ioo w' v) ↦ (hww'.trans hy.1).le)
    have : (nhdsWithin v (Set.Ioo w' v)).NeBot := nhdsWithin_Ioo_neBot_right hw'v
    exact le_of_tendsto_of_tendsto hF_lim hH_lim (eventually_nhdsWithin_of_forall
      fun y hy ↦ hle_lt_b y hy.1 ((WithTop.coe_lt_coe.2 hy.2).trans_le hvb))
  · exact hle_lt_b v hw'v hvlt

end Papers.arxiv_2103_05611
