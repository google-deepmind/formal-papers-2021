module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amine Allouah, Achraf Bahamou, and Omar Besbes, "Optimal Pricing with a Single Point",
arXiv:2103.05611 (v2), https://arxiv.org/abs/2103.05611. Original paper copyright (c) 2021 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2103_05611.SingleCrossing

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Reserve Price Unimodality and Revenue Concavity for $\alpha$-Strongly Regular Laws

This module formalizes reserve-price unimodality for shifted generalized Pareto kernels
(`lemma:reserve_price_gamma_lambda`) and revenue unimodality and quantity-space secant concavity for
$\alpha$-strongly regular distributions with $\alpha \ge 0$ (`arXiv:2103.05611v2`).

## Main results

* `Papers.arxiv_2103_05611.reserve_price_gamma_lambda`,
  `Papers.arxiv_2103_05611.mul_condSurvivalH_le_max`: unimodality and revenue maximization for
  $v \mapsto v \Gamma_\alpha(\beta(v - w))$ and $v \mapsto v \overline{H}_\alpha(v \mid \cdot)$
  (`lemma:reserve_price_gamma_lambda`).
* `Papers.arxiv_2103_05611.monotoneOn_mul_condSurvivalH`,
  `Papers.arxiv_2103_05611.antitoneOn_mul_condSurvivalH`: monotonicity regimes of
  $t \mapsto t \overline{H}_\alpha(t \mid (w, q_w), (w', q_{w'}))$.
* `Papers.arxiv_2103_05611.isOptimalReserve_support_bounds`: containment of any positive-optimum
  optimal reserve within the active support interval `[a, b]`.
* `Papers.arxiv_2103_05611.monotoneOn_mul_survival_of_isOptimalReserve`,
  `Papers.arxiv_2103_05611.antitoneOn_mul_survival_of_isOptimalReserve`,
  `Papers.arxiv_2103_05611.rev_secant_ge_of_alphaRegular`: unimodality of expected revenue around
  an optimal oracle reserve and quantity-space concavity of revenue for $\alpha$-strongly regular
  laws with $\alpha \ge 0$.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology

namespace Papers.arxiv_2103_05611

private lemma nhdsWithin_Ioo_neBot_right {a b : ℝ} (hab : a < b) :
    (nhdsWithin b (Set.Ioo a b)).NeBot :=
  mem_closure_iff_nhdsWithin_neBot.1 (by rw [closure_Ioo hab.ne]; exact ⟨hab.le, le_rfl⟩)

/-! ### Reserve price unimodality (`lemma:reserve_price_gamma_lambda`) -/

/-- Unimodality and maximum attainment for $t \mapsto t \Gamma_\alpha(\beta(t - w))$ on
$[v_0, \infty)$ for $\alpha \in (0, 1]$ (`lemma:reserve_price_gamma_lambda`). -/
theorem reserve_price_gamma_lambda {α β w v₀ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ : 0 < β)
    (hv₀ : α < 1 → w - 1 / ((1 - α) * β) < v₀) :
    let r := max ((1 - (1 - α) * β * w) / (β * α)) v₀
    MonotoneOn (fun t : ℝ ↦ t * gammaAlpha α (β * (t - w))) (Set.Icc v₀ r) ∧
      AntitoneOn (fun t : ℝ ↦ t * gammaAlpha α (β * (t - w))) (Set.Ici r) ∧
      ∀ v ≥ v₀, v * gammaAlpha α (β * (v - w)) ≤ r * gammaAlpha α (β * (r - w)) := by
  intro r
  set r₀ : ℝ := (1 - (1 - α) * β * w) / (β * α)
  have hr₀_eq : α * β * r₀ = 1 - (1 - α) * β * w := by dsimp [r₀]; field_simp [hα0.ne', hβ.ne']
  refine ⟨?_, ?_, fun v hv ↦ mul_gammaAlpha_sub_le_max hα0 hα1 hβ hv₀ hv⟩
  · rcases le_or_gt r₀ v₀ with hle | hlt
    · rw [show r = v₀ from max_eq_right hle]
      intro x hx y hy _; rw [le_antisymm hx.2 hx.1, le_antisymm hy.2 hy.1]
    · rw [show r = r₀ from max_eq_left hlt.le]
      exact monotoneOn_mul_gammaAlpha_sub hα0.le hα1 hβ hv₀ hr₀_eq.le
  · have hr_dom : α < 1 → w - 1 / ((1 - α) * β) < r := fun h ↦ (hv₀ h).trans_le (le_max_right _ _)
    have hr_cond : 1 - (1 - α) * β * w ≤ α * β * r := by
      have := mul_le_mul_of_nonneg_left (le_max_left r₀ v₀) (mul_pos hα0 hβ).le; linarith
    exact antitoneOn_mul_gammaAlpha_sub hα0.le hα1 hβ hr_dom hr_cond

private lemma mul_condSurvivalH_eq_mul_gammaAlpha {α w qw w' qw' t : ℝ} (hqw' : 0 < qw')
    (ht : w ≤ t) :
    t * condSurvivalH α t w qw w' qw' =
      qw * (t * gammaAlpha α ((gammaAlphaInv α (qw' / qw) / (w' - w)) * (t - w))) := by
  rcases eq_or_lt_of_le ht with rfl | hwt
  · rw [condSurvivalH_self, sub_self, mul_zero, gammaAlpha_zero, mul_one, mul_comm]
  · rw [condSurvivalH_of_gt hwt hqw']; ring_nf

private lemma condSurvivalH_beta_spec {α w qw w' qw' : ℝ} (hww' : w < w') (hqw : 0 < qw)
    (hqw' : 0 < qw') (hqlt : qw' < qw) :
    let β := gammaAlphaInv α (qw' / qw) / (w' - w)
    0 < β ∧ (∀ v₀, w ≤ v₀ → α < 1 → w - 1 / ((1 - α) * β) < v₀) ∧
      β * ((w' - w) / gammaAlphaInv α (qw' / qw) - (1 - α) * w) =
        1 - (1 - α) * β * w := by
  have hinv : 0 < gammaAlphaInv α (qw' / qw) :=
    gammaAlphaInv_pos (div_pos hqw' hqw) ((div_lt_one hqw).2 hqlt)
  have hβ : 0 < gammaAlphaInv α (qw' / qw) / (w' - w) := div_pos hinv (sub_pos.2 hww')
  refine ⟨hβ, fun v₀ hv₀ h ↦ by linarith [one_div_pos.2 (mul_pos (sub_pos.2 h) hβ)], ?_⟩
  field_simp [hinv.ne', (sub_pos.2 hww').ne']

/-- Monotonicity of $t \mapsto t \overline{H}_\alpha(t \mid (w, q_w), (w', q_{w'}))$ on $[w, r]$
when $r$ precedes the unconstrained optimal reserve. -/
theorem monotoneOn_mul_condSurvivalH {α w qw w' qw' r : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hww' : w < w') (hqw : 0 < qw) (hqw' : 0 < qw') (hqlt : qw' < qw)
    (hr : α * r ≤ (w' - w) / gammaAlphaInv α (qw' / qw) - (1 - α) * w) :
    MonotoneOn (fun t : ℝ ↦ t * condSurvivalH α t w qw w' qw') (Set.Icc w r) := by
  obtain ⟨hβ, hdom, hlin⟩ := condSurvivalH_beta_spec (α := α) hww' hqw hqw' hqlt
  have h1 : α * (gammaAlphaInv α (qw' / qw) / (w' - w)) * r ≤
      1 - (1 - α) * (gammaAlphaInv α (qw' / qw) / (w' - w)) * w := by
    rw [show α * (gammaAlphaInv α (qw' / qw) / (w' - w)) * r =
      (gammaAlphaInv α (qw' / qw) / (w' - w)) * (α * r) by ring]
    exact (mul_le_mul_of_nonneg_left hr hβ.le).trans_eq hlin
  have hmono := monotoneOn_mul_gammaAlpha_sub (r := r) hα0 hα1 hβ (hdom w le_rfl) h1
  intro x hx y hy hxy; dsimp only
  rw [mul_condSurvivalH_eq_mul_gammaAlpha hqw' hx.1, mul_condSurvivalH_eq_mul_gammaAlpha hqw' hy.1]
  exact mul_le_mul_of_nonneg_left (hmono hx hy hxy) hqw.le

/-- Antitonicity of $t \mapsto t \overline{H}_\alpha(t \mid (w, q_w), (w', q_{w'}))$ on
$[v_0, \infty)$ for $v_0 \ge w$ exceeding the unconstrained optimal reserve. -/
theorem antitoneOn_mul_condSurvivalH {α w qw w' qw' v₀ : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hww' : w < w') (hqw : 0 < qw) (hqw' : 0 < qw') (hqlt : qw' < qw) (hv₀ : w ≤ v₀)
    (hr : (w' - w) / gammaAlphaInv α (qw' / qw) - (1 - α) * w ≤ α * v₀) :
    AntitoneOn (fun t : ℝ ↦ t * condSurvivalH α t w qw w' qw') (Set.Ici v₀) := by
  obtain ⟨hβ, hdom, hlin⟩ := condSurvivalH_beta_spec (α := α) hww' hqw hqw' hqlt
  have h1 : 1 - (1 - α) * (gammaAlphaInv α (qw' / qw) / (w' - w)) * w ≤
      α * (gammaAlphaInv α (qw' / qw) / (w' - w)) * v₀ := by
    rw [show α * (gammaAlphaInv α (qw' / qw) / (w' - w)) * v₀ =
      (gammaAlphaInv α (qw' / qw) / (w' - w)) * (α * v₀) by ring]
    exact hlin.symm.trans_le (mul_le_mul_of_nonneg_left hr hβ.le)
  have hanti := antitoneOn_mul_gammaAlpha_sub hα0 hα1 hβ (hdom v₀ hv₀) h1
  intro x hx y hy hxy; dsimp only
  rw [mul_condSurvivalH_eq_mul_gammaAlpha hqw' (hv₀.trans hx),
    mul_condSurvivalH_eq_mul_gammaAlpha hqw' (hv₀.trans hy)]
  exact mul_le_mul_of_nonneg_left (hanti hx hy hxy) hqw.le

/-- Global revenue maximum of $t \mapsto t \overline{H}_\alpha(t \mid (w, q_w), (w', q_{w'}))$
on $[w, \infty)$ for $\alpha \in (0, 1]$. -/
theorem mul_condSurvivalH_le_max {α w qw w' qw' v : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hww' : w < w') (hqw : 0 < qw) (hqw' : 0 < qw') (hqlt : qw' < qw) (hv : w ≤ v) :
    let r := max (((w' - w) / gammaAlphaInv α (qw' / qw) - (1 - α) * w) / α) w
    v * condSurvivalH α v w qw w' qw' ≤ r * condSurvivalH α r w qw w' qw' := by
  intro r
  obtain ⟨hβ, hdom, _⟩ := condSurvivalH_beta_spec (α := α) hww' hqw hqw' hqlt
  have hinv : 0 < gammaAlphaInv α (qw' / qw) :=
    gammaAlphaInv_pos (div_pos hqw' hqw) ((div_lt_one hqw).2 hqlt)
  have hr₀_eq : (1 - (1 - α) * (gammaAlphaInv α (qw' / qw) / (w' - w)) * w) /
      ((gammaAlphaInv α (qw' / qw) / (w' - w)) * α) =
      ((w' - w) / gammaAlphaInv α (qw' / qw) - (1 - α) * w) / α := by
    field_simp [hα0.ne', hinv.ne', (sub_pos.2 hww').ne']
  have hmax := mul_gammaAlpha_sub_le_max hα0 hα1 hβ (hdom w le_rfl) hv
  rw [hr₀_eq] at hmax; change v * gammaAlpha α _ ≤ r * gammaAlpha α _ at hmax
  rw [mul_condSurvivalH_eq_mul_gammaAlpha hqw' hv,
    mul_condSurvivalH_eq_mul_gammaAlpha hqw' (le_max_right _ _)]
  exact mul_le_mul_of_nonneg_left hmax hqw.le

/-! ### Unimodality and quantity-space concavity for $\alpha$-strongly regular laws -/

private lemma mul_survival_le_oracleOpt_of_pos {μ : Measure ℝ} (hopt : 0 < oracleOpt μ)
    {p : ℝ} (hp : 0 ≤ p) : p * survival μ p ≤ oracleOpt μ := by
  have hbdd : BddAbove ((fun q : ℝ ↦ q * survival μ q) '' Set.Ici 0) := by
    by_contra hnot
    have h0 : oracleOpt μ = 0 := by rw [oracleOpt_def, Real.sSup_of_not_bddAbove hnot]
    linarith
  exact le_csSup hbdd ⟨p, hp, rfl⟩

private lemma mul_survival_sub_eq_integral {μ : Measure ℝ} {a : ℝ} {b : WithTop ℝ} {f : ℝ → ℝ}
    (hcont : ContinuousOn (survival μ) {v : ℝ | (v : WithTop ℝ) < b})
    (hint : ∀ x y : ℝ, a ≤ x → x ≤ y → (y : WithTop ℝ) < b →
      IntervalIntegrable f volume x y ∧ survival μ x - survival μ y = ∫ t in x..y, f t)
    {x y : ℝ} (hax : a ≤ x) (hxy : x ≤ y) (hyb : (y : WithTop ℝ) < b) :
    IntervalIntegrable (fun t ↦ f t * t - survival μ t) volume x y ∧
      x * survival μ x - y * survival μ y = ∫ t in x..y, (f t * t - survival μ t) := by
  obtain ⟨hInt, hEq⟩ := survival_mul_sub_eq_integral hcont hint hax hxy hyb
    (g := fun t : ℝ ↦ t) (fun t _ ↦ hasDerivAt_id t) continuousOn_const
  have hInt_neg : IntervalIntegrable (fun t ↦ f t * t - survival μ t) volume x y := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hxy] at hInt ⊢
    exact hInt.neg.congr_fun (fun t _ ↦ by simp only [Pi.neg_apply]; ring) measurableSet_Ioc
  have hneg : -(∫ t in x..y, (1 * survival μ t - f t * t)) =
      ∫ t in x..y, (f t * t - survival μ t) := by
    rw [← intervalIntegral.integral_neg]; exact intervalIntegral.integral_congr fun t _ ↦ by ring
  exact ⟨hInt_neg, by linarith⟩

private lemma alphaRegular_virt_mono {α : ℝ} {μ : Measure ℝ} {a : ℝ} {b : WithTop ℝ}
    {f : ℝ → ℝ} (hα0 : 0 ≤ α)
    (hmono : MonotoneOn (fun v ↦ (1 - α) * v - survival μ v / f v)
      {v : ℝ | (a : WithTop ℝ) < (v : WithTop ℝ) ∧ (v : WithTop ℝ) < b})
    {s t : ℝ} (has : a < s) (hsb : (s : WithTop ℝ) < b) (hat : a < t) (htb : (t : WithTop ℝ) < b)
    (hst : s ≤ t) :
    s - survival μ s / f s ≤ t - survival μ t / f t := by
  have h1 := hmono ⟨WithTop.coe_lt_coe.2 has, hsb⟩ ⟨WithTop.coe_lt_coe.2 hat, htb⟩ hst
  have h2 := mul_le_mul_of_nonneg_left hst hα0; linarith

private lemma rev_integrand_eq {f v s : ℝ} (hf : f ≠ 0) : f * v - s = f * (v - s / f) := by
  field_simp

private lemma mul_survival_sub_phi_bounds {α : ℝ} {μ : Measure ℝ} {a : ℝ} {b : WithTop ℝ}
    {f : ℝ → ℝ} (hα0 : 0 ≤ α)
    (hfpos : ∀ v : ℝ, (a : WithTop ℝ) < (v : WithTop ℝ) → (v : WithTop ℝ) < b → 0 < f v)
    (hmono : MonotoneOn (fun v ↦ (1 - α) * v - survival μ v / f v)
      {v : ℝ | (a : WithTop ℝ) < (v : WithTop ℝ) ∧ (v : WithTop ℝ) < b})
    {u x : ℝ} (hau : a ≤ u) (hux : u < x) (hax : a < x) (hxb : (x : WithTop ℝ) < b) :
    (∀ t ∈ Set.Ioc u x, (f t * t - survival μ t) ≤ f t * (x - survival μ x / f x)) ∧
      (a < u → ∀ t ∈ Set.Ioc u x, f t * (u - survival μ u / f u) ≤ (f t * t - survival μ t)) := by
  refine ⟨fun t ht ↦ ?_, fun hau' t ht ↦ ?_⟩
  · have hat := hau.trans_lt ht.1; have htb := (WithTop.coe_le_coe.2 ht.2).trans_lt hxb
    have hft := hfpos t (WithTop.coe_lt_coe.2 hat) htb; rw [rev_integrand_eq hft.ne']
    exact mul_le_mul_of_nonneg_left (alphaRegular_virt_mono hα0 hmono hat htb hax hxb ht.2) hft.le
  · have hat := hau.trans_lt ht.1; have htb := (WithTop.coe_le_coe.2 ht.2).trans_lt hxb
    have hft := hfpos t (WithTop.coe_lt_coe.2 hat) htb; rw [rev_integrand_eq hft.ne']
    exact mul_le_mul_of_nonneg_left (alphaRegular_virt_mono hα0 hmono hau'
      ((WithTop.coe_lt_coe.2 hux).trans hxb) hat htb ht.1.le) hft.le

private lemma tendsto_mul_survival_Ioo {μ : Measure ℝ} [IsFiniteMeasure μ] {a b : ℝ} :
    Tendsto (fun y ↦ y * survival μ y) (nhdsWithin b (Set.Ioo a b)) (nhds (b * survival μ b)) :=
  continuous_id.continuousWithinAt.tendsto.mul ((tendsto_survival_nhdsWithin_Iio μ b).mono_left
    (nhdsWithin_mono b fun _ (hy : _ ∈ Set.Ioo a b) ↦ hy.2))

/-- Whenever `0 < oracleOpt μ` and `IsOptimalReserve μ r`, any support witness `(a, b, f)` for
`IsAlphaStronglyRegular α μ` satisfies `a ≤ r` and `(r : WithTop ℝ) ≤ b`, with `0 < r` and
`0 < survival μ r`. -/
theorem isOptimalReserve_support_bounds {r : ℝ} {μ : Measure ℝ} {a : ℝ} {b : WithTop ℝ}
    (ha0 : 0 ≤ a) (hle : ∀ v ≤ a, survival μ v = 1)
    (hgt : ∀ v : ℝ, b < (v : WithTop ℝ) → survival μ v = 0)
    (hr : IsOptimalReserve μ r) (hopt : 0 < oracleOpt μ) :
    0 < r ∧ a ≤ r ∧ (r : WithTop ℝ) ≤ b ∧ 0 < survival μ r := by
  have hrpos : 0 < r := lt_of_le_of_ne hr.1 fun h ↦ by
    linarith [show oracleOpt μ = 0 by simpa [← h] using hr.2.symm]
  have hsr : 0 < survival μ r := lt_of_le_of_ne (survival_nonneg μ r) fun h ↦ by
    linarith [show oracleOpt μ = 0 by simpa [← h] using hr.2.symm]
  have har : a ≤ r := by
    by_contra! hra
    have ha_le := mul_survival_le_oracleOpt_of_pos hopt ha0; rw [hle a le_rfl, mul_one] at ha_le
    have hr2 := hr.2; rw [hle r hra.le, mul_one] at hr2; linarith
  exact ⟨hrpos, har, by by_contra! hbr; exact hsr.ne' (hgt r hbr), hsr⟩

/-- Unimodality below the optimal reserve: for $\alpha \ge 0$ and any $\alpha$-strongly regular law
$\mu$ attaining $\mathrm{opt}(\mu) > 0$ at $r$, $v \mapsto v \overline{F}_\mu(v)$ is
monotone non-decreasing on $[0, r]$. -/
theorem monotoneOn_mul_survival_of_isOptimalReserve {α r : ℝ} {μ : Measure ℝ} (hα0 : 0 ≤ α)
    (hμ : IsAlphaStronglyRegular α μ) (hr : IsOptimalReserve μ r) (hopt : 0 < oracleOpt μ) :
    MonotoneOn (fun v ↦ v * survival μ v) (Set.Icc 0 r) := by
  rcases hμ with ⟨hm, a, b, f, ha0, _, hle, hgt, hcont, _, hfpos, hint, hmono⟩
  have : IsProbabilityMeasure μ := hm.1
  obtain ⟨_, har, hrb, _⟩ := isOptimalReserve_support_bounds ha0 hle hgt hr hopt
  intro u hu v hv huv; dsimp only
  rcases eq_or_lt_of_le huv with rfl | huv_lt; · exact le_rfl
  by_contra! hgt_uv
  have hvr : v < r := lt_of_le_of_ne hv.2 fun h ↦ by
    subst h; linarith [mul_survival_le_oracleOpt_of_pos hopt hu.1, hr.2]
  have hvb : (v : WithTop ℝ) < b := (WithTop.coe_lt_coe.2 hvr).trans_le hrb
  have hav : a < v := by
    by_contra! hva
    rw [hle v hva, hle u (huv_lt.le.trans hva), mul_one, mul_one] at hgt_uv; linarith
  let u' : ℝ := max a u
  have hu'a : a ≤ u' := le_max_left a u
  have hu'v : u' < v := max_lt hav huv_lt
  have hu_le_u' : u * survival μ u ≤ u' * survival μ u' := by
    by_cases hua : u ≤ a
    · rw [show u' = a from max_eq_left hua, hle u hua, hle a le_rfl, mul_one, mul_one]; exact hua
    · rw [show u' = u from max_eq_right (le_of_not_ge hua)]
  have hdiff_pos : 0 < u' * survival μ u' - v * survival μ v := by linarith
  rw [(mul_survival_sub_eq_integral hcont hint hu'a hu'v.le hvb).2,
    intervalIntegral.integral_of_le hu'v.le] at hdiff_pos
  have hex : ∃ t₀ ∈ Set.Ioc u' v, 0 < f t₀ * t₀ - survival μ t₀ := by
    by_contra! hnp; linarith [MeasureTheory.setIntegral_nonpos (μ := volume) measurableSet_Ioc hnp]
  obtain ⟨t₀, ht₀, ht₀_pos⟩ := hex
  have hat₀ : a < t₀ := hu'a.trans_lt ht₀.1
  have ht₀b : (t₀ : WithTop ℝ) < b := (WithTop.coe_le_coe.2 ht₀.2).trans_lt hvb
  have hft₀ : 0 < f t₀ := hfpos t₀ (WithTop.coe_lt_coe.2 hat₀) ht₀b
  have hφ₀_pos : 0 < t₀ - survival μ t₀ / f t₀ := pos_of_mul_pos_right
    ((rev_integrand_eq (v := t₀) (s := survival μ t₀) hft₀.ne') ▸ ht₀_pos) hft₀.le
  have hanti_vr : ∀ y ∈ Set.Ioo v r, y * survival μ y ≤ v * survival μ v := fun y hy ↦ by
    have hyb : (y : WithTop ℝ) < b := (WithTop.coe_lt_coe.2 hy.2).trans_le hrb
    have hdiff_nn : 0 ≤ v * survival μ v - y * survival μ y := by
      rw [(mul_survival_sub_eq_integral hcont hint (hu'a.trans hu'v.le) hy.1.le hyb).2,
        intervalIntegral.integral_of_le hy.1.le]
      refine MeasureTheory.setIntegral_nonneg measurableSet_Ioc fun t ht ↦ ?_
      have hft := hfpos t (WithTop.coe_lt_coe.2 (hav.trans ht.1))
        ((WithTop.coe_le_coe.2 ht.2).trans_lt hyb)
      exact (mul_nonneg hft.le hφ₀_pos.le).trans
        ((mul_survival_sub_phi_bounds hα0 hfpos hmono hat₀.le (ht₀.2.trans_lt hy.1)
          (lt_trans hat₀ (ht₀.2.trans_lt hy.1)) hyb).2 hat₀ t ⟨ht₀.2.trans_lt ht.1, ht.2⟩)
    linarith
  have : (nhdsWithin r (Set.Ioo v r)).NeBot := nhdsWithin_Ioo_neBot_right hvr
  have hr_le_v := le_of_tendsto (tendsto_mul_survival_Ioo (a := v))
    (eventually_nhdsWithin_of_forall hanti_vr)
  have hu'_le_opt : u' * survival μ u' ≤ oracleOpt μ :=
    mul_survival_le_oracleOpt_of_pos hopt (le_max_of_le_right hu.1)
  linarith [hr.2]

/-- Unimodality above the optimal reserve: for $\alpha \ge 0$ and any $\alpha$-strongly regular law
$\mu$ attaining $\mathrm{opt}(\mu) > 0$ at $r$, $v \mapsto v \overline{F}_\mu(v)$ is
antitone non-increasing on $[r, \infty)$. -/
theorem antitoneOn_mul_survival_of_isOptimalReserve {α r : ℝ} {μ : Measure ℝ} (hα0 : 0 ≤ α)
    (hμ : IsAlphaStronglyRegular α μ) (hr : IsOptimalReserve μ r) (hopt : 0 < oracleOpt μ) :
    AntitoneOn (fun v ↦ v * survival μ v) (Set.Ici r) := by
  rcases hμ with ⟨hm, a, b, f, ha0, _, hle, hgt, hcont, _, hfpos, hint, hmono⟩
  have : IsProbabilityMeasure μ := hm.1
  obtain ⟨hrpos, har, _, _⟩ := isOptimalReserve_support_bounds ha0 hle hgt hr hopt
  intro u hu v hv huv; dsimp only
  rcases eq_or_lt_of_le huv with rfl | huv_lt; · exact le_rfl
  by_contra! hlt_uv
  have hru : r < u := lt_of_le_of_ne hu fun h ↦ by
    subst h; linarith [mul_survival_le_oracleOpt_of_pos hopt (hr.1.trans huv), hr.2]
  have hvb : (v : WithTop ℝ) ≤ b := by
    by_contra! hbv
    have hu_nn : 0 ≤ u * survival μ u := mul_nonneg (hr.1.trans hu) (survival_nonneg μ u)
    rw [hgt v hbv, mul_zero] at hlt_uv; linarith
  have hub : (u : WithTop ℝ) < b := (WithTop.coe_lt_coe.2 huv_lt).trans_le hvb
  have hy_ex : ∃ y : ℝ, u < y ∧ (y : WithTop ℝ) < b ∧ u * survival μ u < y * survival μ y := by
    rcases eq_or_lt_of_le hvb with _ | hvlt
    · have : (nhdsWithin v (Set.Ioo u v)).NeBot := nhdsWithin_Ioo_neBot_right huv_lt
      obtain ⟨y, hy_gt, hy_mem⟩ :=
        (((tendsto_mul_survival_Ioo (a := u)).eventually (eventually_gt_nhds hlt_uv)).and
          (eventually_nhdsWithin_of_forall fun _ hy ↦ hy)).exists
      exact ⟨y, hy_mem.1, (WithTop.coe_lt_coe.2 hy_mem.2).trans_le hvb, hy_gt⟩
    · exact ⟨v, huv_lt, hvlt, hlt_uv⟩
  obtain ⟨y, huy, hyb, hlt_uy⟩ := hy_ex
  have hdiff_neg : u * survival μ u - y * survival μ y < 0 := sub_neg.2 hlt_uy
  rw [(mul_survival_sub_eq_integral hcont hint (har.trans hru.le) huy.le hyb).2,
    intervalIntegral.integral_of_le huy.le] at hdiff_neg
  have hex : ∃ t₀ ∈ Set.Ioc u y, f t₀ * t₀ - survival μ t₀ < 0 := by
    by_contra! hnn; linarith [MeasureTheory.setIntegral_nonneg (μ := volume) measurableSet_Ioc hnn]
  obtain ⟨t₀, ht₀, ht₀_neg⟩ := hex
  have hat₀ : a < t₀ := har.trans_lt (hru.trans ht₀.1)
  have ht₀b : (t₀ : WithTop ℝ) < b := (WithTop.coe_le_coe.2 ht₀.2).trans_lt hyb
  have hft₀ : 0 < f t₀ := hfpos t₀ (WithTop.coe_lt_coe.2 hat₀) ht₀b
  have hφ₀_neg : t₀ - survival μ t₀ / f t₀ < 0 := neg_of_mul_neg_right
    ((rev_integrand_eq (v := t₀) (s := survival μ t₀) hft₀.ne').symm ▸ ht₀_neg) hft₀.le
  have hr_le_u : r * survival μ r - u * survival μ u ≤ 0 := by
    rw [(mul_survival_sub_eq_integral hcont hint har hru.le hub).2,
      intervalIntegral.integral_of_le hru.le]
    refine MeasureTheory.setIntegral_nonpos measurableSet_Ioc fun t ht ↦ ?_
    have hft := hfpos t (WithTop.coe_lt_coe.2 (har.trans_lt ht.1))
      ((WithTop.coe_le_coe.2 ht.2).trans_lt hub)
    exact ((mul_survival_sub_phi_bounds hα0 hfpos hmono har (hru.trans ht₀.1) hat₀ ht₀b).1 t
      ⟨ht.1, (ht.2.trans_lt ht₀.1).le⟩).trans (mul_nonpos_of_nonneg_of_nonpos hft.le hφ₀_neg.le)
  have hv_le_opt := mul_survival_le_oracleOpt_of_pos hopt (hrpos.le.trans (hu.trans huv))
  linarith [hr.2]

/-- Quantity-space revenue concavity (three-point secant inequality) for $\alpha$-strongly regular
distributions with $\alpha \ge 0$: for any $x_1 \le x_2 \le x_3$,
$$(\overline{F}_\mu(x_1) - \overline{F}_\mu(x_3)) x_2 \overline{F}_\mu(x_2) \ge
(\overline{F}_\mu(x_1) - \overline{F}_\mu(x_2)) x_3 \overline{F}_\mu(x_3) +
(\overline{F}_\mu(x_2) - \overline{F}_\mu(x_3)) x_1 \overline{F}_\mu(x_1).$$ -/
theorem rev_secant_ge_of_alphaRegular {α x₁ x₂ x₃ : ℝ} {μ : Measure ℝ} (hα0 : 0 ≤ α)
    (hμ : IsAlphaStronglyRegular α μ) (hx₁₂ : x₁ ≤ x₂) (hx₂₃ : x₂ ≤ x₃) :
    (survival μ x₁ - survival μ x₂) * (x₃ * survival μ x₃) +
        (survival μ x₂ - survival μ x₃) * (x₁ * survival μ x₁) ≤
      (survival μ x₁ - survival μ x₃) * (x₂ * survival μ x₂) := by
  rcases hμ with ⟨hm, a, b, f, _, _, hle, hgt, hcont, _, hfpos, hint, hmono⟩
  have : IsProbabilityMeasure μ := hm.1
  by_cases hbx₃ : b < (x₃ : WithTop ℝ)
  · simp only [hgt x₃ hbx₃, mul_zero, zero_add, sub_zero]
    linarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hx₁₂) (survival_nonneg μ x₁))
      (survival_nonneg μ x₂)]
  have hx₃b : (x₃ : WithTop ℝ) ≤ b := not_lt.1 hbx₃
  by_cases hx₂a : x₂ ≤ a
  · rw [hle x₂ hx₂a, hle x₁ (hx₁₂.trans hx₂a)]
    linarith [mul_nonneg (sub_nonneg.2 ((hle x₂ hx₂a) ▸ survival_antitone μ hx₂₃))
      (sub_nonneg.2 hx₁₂)]
  have hax₂ : a < x₂ := lt_of_not_ge hx₂a
  rcases eq_or_lt_of_le hx₁₂ with rfl | hx₁₂_lt; · linarith
  rcases eq_or_lt_of_le hx₂₃ with rfl | hx₂₃_lt; · linarith
  have hx₂b : (x₂ : WithTop ℝ) < b := (WithTop.coe_lt_coe.2 hx₂₃_lt).trans_le hx₃b
  let φ₀ := fun t ↦ t - survival μ t / f t; let u : ℝ := max a x₁
  have hau : a ≤ u := le_max_left a x₁; have hux₂ : u < x₂ := max_lt hax₂ hx₁₂_lt
  have hFu : survival μ u = survival μ x₁ := by
    by_cases hx₁a : x₁ ≤ a
    · dsimp only [u]; rw [max_eq_left hx₁a, hle a le_rfl, hle x₁ hx₁a]
    · dsimp only [u]; rw [max_eq_right (le_of_not_ge hx₁a)]
  have hleft : u * survival μ u - x₂ * survival μ x₂ ≤
      (survival μ u - survival μ x₂) * φ₀ x₂ := by
    obtain ⟨hInt, hEq⟩ := mul_survival_sub_eq_integral hcont hint hau hux₂.le hx₂b
    rw [hEq, (hint u x₂ hau hux₂.le hx₂b).2, intervalIntegral.integral_of_le hux₂.le,
      intervalIntegral.integral_of_le hux₂.le, ← MeasureTheory.integral_mul_const]
    exact MeasureTheory.setIntegral_mono_on
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hux₂.le).1 hInt)
      (((intervalIntegrable_iff_integrableOn_Ioc_of_le hux₂.le).1
        (hint u x₂ hau hux₂.le hx₂b).1).mul_const (φ₀ x₂)) measurableSet_Ioc
      (mul_survival_sub_phi_bounds hα0 hfpos hmono hau hux₂ hax₂ hx₂b).1
  have hright_lt : ∀ y : ℝ, x₂ < y → (y : WithTop ℝ) < b →
      (survival μ x₂ - survival μ y) * φ₀ x₂ ≤ x₂ * survival μ x₂ - y * survival μ y := by
    intro y hy hyb
    obtain ⟨hInt, hEq⟩ := mul_survival_sub_eq_integral hcont hint hax₂.le hy.le hyb
    rw [hEq, (hint x₂ y hax₂.le hy.le hyb).2, intervalIntegral.integral_of_le hy.le,
      intervalIntegral.integral_of_le hy.le, ← MeasureTheory.integral_mul_const]
    exact MeasureTheory.setIntegral_mono_on
      (((intervalIntegrable_iff_integrableOn_Ioc_of_le hy.le).1
        (hint x₂ y hax₂.le hy.le hyb).1).mul_const (φ₀ x₂))
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hy.le).1 hInt) measurableSet_Ioc
      ((mul_survival_sub_phi_bounds hα0 hfpos hmono hax₂.le hy (hax₂.trans hy) hyb).2 hax₂)
  have hright : (survival μ x₂ - survival μ x₃) * φ₀ x₂ ≤
      x₂ * survival μ x₂ - x₃ * survival μ x₃ := by
    rcases eq_or_lt_of_le hx₃b with _ | hltb
    · have hlim1 : Tendsto (fun y ↦ (survival μ x₂ - survival μ y) * φ₀ x₂)
          (nhdsWithin x₃ (Set.Ioo x₂ x₃)) (nhds ((survival μ x₂ - survival μ x₃) * φ₀ x₂)) :=
        (tendsto_const_nhds.sub ((tendsto_survival_nhdsWithin_Iio μ x₃).mono_left
          (nhdsWithin_mono x₃ fun _ (hy : _ ∈ Set.Ioo x₂ x₃) ↦ hy.2))).mul_const _
      have hlim2 : Tendsto (fun y ↦ x₂ * survival μ x₂ - y * survival μ y)
          (nhdsWithin x₃ (Set.Ioo x₂ x₃)) (nhds (x₂ * survival μ x₂ - x₃ * survival μ x₃)) :=
        tendsto_const_nhds.sub (tendsto_mul_survival_Ioo (a := x₂))
      have : (nhdsWithin x₃ (Set.Ioo x₂ x₃)).NeBot := nhdsWithin_Ioo_neBot_right hx₂₃_lt
      exact le_of_tendsto_of_tendsto hlim1 hlim2 (eventually_nhdsWithin_of_forall fun y hy ↦
        hright_lt y hy.1 ((WithTop.coe_lt_coe.2 hy.2).trans_le hx₃b))
    · exact hright_lt x₃ hx₂₃_lt hltb
  have hq₁₂ : 0 ≤ survival μ x₁ - survival μ x₂ := sub_nonneg.2 (survival_antitone μ hx₁₂)
  have hq₂₃ : 0 ≤ survival μ x₂ - survival μ x₃ := sub_nonneg.2 (survival_antitone μ hx₂₃)
  have hmul1 := mul_le_mul_of_nonneg_left (show u * survival μ u - x₂ * survival μ x₂ ≤
    (survival μ x₁ - survival μ x₂) * φ₀ x₂ by rwa [← hFu]) hq₂₃
  have hmul2 := mul_le_mul_of_nonneg_left hright hq₁₂
  have hx₁_le_u : x₁ * survival μ x₁ ≤ u * survival μ u := by
    rw [hFu]; exact mul_le_mul_of_nonneg_right (le_max_right a x₁) (survival_nonneg μ x₁)
  have hmul3 := mul_le_mul_of_nonneg_left (show x₁ * survival μ x₁ - x₂ * survival μ x₂ ≤
    u * survival μ u - x₂ * survival μ x₂ by linarith) hq₂₃
  linarith

end Papers.arxiv_2103_05611
