module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hussein A. Ammar, Raviraj Adve, Shahram
   Shahbazpanahi, Gary Boudreau, "Optimizing RRH Placement Under a Noise-Limited Point-to-Point
   Wireless Backhaul", arXiv:2102.02970 (v2), https://arxiv.org/abs/2102.02970. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.MarcumQ
public import Papers.arxiv_2102_02970.SystemModel

/-!
# Backhaul Outage Probability Under Rician Fading

Formalizes the backhaul link model (`Section II.C`, eq. 4), the outage probability Proposition
(`Section III.C`, eqs. 13–14), and its derivation via the Rician fading power density and
first-order Marcum $Q$-function (`Appendix A`, ``, eqs. 28–29) of
Ammar et al. (`arXiv:2102.02970v2`).

## Main declarations

* `ricianPowerPDF`, `ricianPowerPDF_nonneg`, `ricianPowerPDF_eq_noncentralChiSquaredPDFReal`,
  `ricianPowerMeasure`, `ricianPowerMeasure_Iic_zero`, `isProbabilityMeasure_ricianPowerMeasure`:
  Rician fading power probability density function
  $f(\delta) = \frac{1}{\eta_2^2}\exp(-\frac{\eta_1^2 + \delta}{\eta_2^2})
  I_0(\frac{2\eta_1}{\eta_2^2}\sqrt{\delta})$ for $\delta > 0$, its relation to the noncentral
  $\chi^2_2$ density, and the induced Rician fading power probability measure.
* `backhaulInstRate`, `backhaulAvgRate`, `backhaulThreshold`, `backhaulThreshold_nonneg`,
  `backhaulThreshold_pos`, `backhaulInstRate_le_iff`: instantaneous and ergodic backhaul spectral
  efficiency, outage fading threshold $\zeta_{qn}(\mathbf{x}, \mathbf{y})$ (`eq. 14`), and
  equivalence of the rate-outage event with $\delta \le \zeta_{qn}$ (`eq. 28`).
* `backhaulOutageProb`, `backhaulOutageProb_eq_integral`, `backhaulOutageProb_eq_measure`,
  `backhaulOutageProb_rayleigh`: closed-form backhaul outage probability
  $P_{qn}(\mathbf{x}, \mathbf{y}) = 1 - Q_1(\frac{\sqrt{2}\eta_1}{\eta_2},
  \frac{\sqrt{2\zeta_{qn}}}{\eta_2})$ (`Proposition`, line 275, `eq. 13`), its integral
  derivation (`eq. 29`), its measure-theoretic probability realization (`eq. 11b`), and its
  Rayleigh fading specialization ($\eta_1 = 0$).

## Source correspondence

* `main.tex` (`arXiv:2102.02970v2`):
  - Section II.C (line 119, line 123, eq. 4): `backhaulInstRate`, `backhaulAvgRate`,
    `ricianPowerPDF`, `backhaulOutageProb_rayleigh`.
  - Section III.C (`Proposition`, line 275, eqs. 13–14): `backhaulThreshold`,
    `backhaulOutageProb`, `backhaulOutageProb_eq_measure`.
  - Appendix A (``, lines 674–712, eqs. 28–29):
    `backhaulInstRate_le_iff`, `ricianPowerPDF_eq_noncentralChiSquaredPDFReal`,
    `backhaulOutageProb_eq_integral`.

## Formalization notes

* In `main.tex` line 119 (`eq. 4`), $R_{qn}^{(b)}(x_{qn}, y_{qn})$ is defined as the expected
  rate $\mathbb{E}\{\log(1 + \rho_c |\bar{g}_{qn}|^2 \bar{\ell}_q(x_{qn}, y_{qn}))\}$, whereas in
  line 242 (`eq. 11b`) and line 683 (`eq. 28`) the event $\omega_c R_{qn}^{(b)} \le K\omega
  \mathbb{E}\{R_{qk}^{(a)}\}$ evaluates the instantaneous fading realization
  $\log(1 + \rho_c |\bar{g}_{qn}|^2 \bar{\ell}_q(x_{qn}, y_{qn}))$ as a function of the random
  fading power $\delta_{qn} = |\bar{g}_{qn}|^2$. Here `backhaulInstRate` models this instantaneous
  rate explicitly while `backhaulAvgRate` models the ergodic expectation (`eq. 4`).
-/

public section

noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace Papers.arxiv_2102_02970

/-- Probability density function $f(\delta)$ of the Rician fading power $\delta = |\bar{g}_{qn}|^2$
with line-of-sight amplitude $\eta_1$ and diffuse scale $\eta_2 > 0$ (`Appendix A`, line 701). -/
def ricianPowerPDF (η₁ η₂ δ : ℝ) : ℝ :=
  if 0 < δ then
    (1 / η₂ ^ 2) * Real.exp (-(η₁ ^ 2 + δ) / η₂ ^ 2) *
      Real.besselI 0 (2 * η₁ / η₂ ^ 2 * Real.sqrt δ)
  else 0

theorem ricianPowerPDF_of_pos (η₁ η₂ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ricianPowerPDF η₁ η₂ δ =
      (1 / η₂ ^ 2) * Real.exp (-(η₁ ^ 2 + δ) / η₂ ^ 2) *
        Real.besselI 0 (2 * η₁ / η₂ ^ 2 * Real.sqrt δ) := by
  simp [ricianPowerPDF, hδ]

theorem ricianPowerPDF_of_nonpos (η₁ η₂ : ℝ) {δ : ℝ} (hδ : δ ≤ 0) :
    ricianPowerPDF η₁ η₂ δ = 0 := by
  simp [ricianPowerPDF, not_lt.mpr hδ]

theorem ricianPowerPDF_nonneg {η₁ : ℝ} (hη₁ : 0 ≤ η₁) (η₂ δ : ℝ) :
    0 ≤ ricianPowerPDF η₁ η₂ δ := by
  unfold ricianPowerPDF
  split_ifs with hδ
  · have h1 : 0 ≤ 1 / η₂ ^ 2 := by positivity
    have h2 : 0 ≤ Real.exp (-(η₁ ^ 2 + δ) / η₂ ^ 2) := Real.exp_nonneg _
    have harg : 0 ≤ 2 * η₁ / η₂ ^ 2 * Real.sqrt δ := by positivity [hη₁, Real.sqrt_nonneg δ]
    have h3 : 0 ≤ Real.besselI 0 (2 * η₁ / η₂ ^ 2 * Real.sqrt δ) := by
      rcases eq_or_lt_of_le harg with h0 | hpos
      · rw [← h0, Real.besselI_zero]
        norm_num
      · exact (Real.besselI_pos (by norm_num) hpos).le
    exact mul_nonneg (mul_nonneg h1 h2) h3
  · exact le_rfl

/-- Exact scaling relation between the Rician fading power density and the noncentral $\chi^2_2$
density: for $\eta_1 \ge 0$, $\eta_2 > 0$, and $\delta > 0$, with $a = \sqrt{2}\eta_1 / \eta_2$,
$$f_{\mathrm{Rice}}(\eta_1, \eta_2, \delta) =
  \frac{2}{\eta_2^2}\, f_{\chi^2_2(a^2)}\!\left(\frac{2\delta}{\eta_2^2}\right).$$ -/
theorem ricianPowerPDF_eq_noncentralChiSquaredPDFReal {η₁ η₂ δ : ℝ}
    (hη₁ : 0 ≤ η₁) (hη₂ : 0 < η₂) (hδ : 0 < δ) :
    ricianPowerPDF η₁ η₂ δ =
      (2 / η₂ ^ 2) *
        TauCeti.Probability.noncentralChiSquaredPDFReal 2
          ((Real.sqrt 2 * η₁ / η₂) ^ 2).toNNReal (2 * δ / η₂ ^ 2) := by
  rw [ricianPowerPDF_of_pos η₁ η₂ hδ]
  have hu : 0 < 2 * δ / η₂ ^ 2 := by positivity
  let a : ℝ := Real.sqrt 2 * η₁ / η₂
  rcases eq_or_lt_of_le hη₁ with rfl | hη₁_pos
  · have ha0 : a = 0 := by simp [a]
    have hparam : (a ^ 2).toNNReal = 0 := by simp [ha0]
    change _ = (2 / η₂ ^ 2) *
      TauCeti.Probability.noncentralChiSquaredPDFReal 2 (a ^ 2).toNNReal (2 * δ / η₂ ^ 2)
    rw [hparam, TauCeti.Probability.noncentralChiSquaredPDFReal_zero_noncentrality]
    simp only [Nat.ofNat_nonneg, hu, and_self, ↓reduceIte]
    rw [TauCeti.Probability.chiSquaredPDFReal_of_nonneg hu.le]
    have h1 : (2 : ℝ) / 2 = 1 := by norm_num
    simp only [sq, mul_zero, zero_add, zero_div]
    rw [zero_mul, Real.besselI_zero, h1, sub_self, Real.rpow_zero, Real.rpow_one, Real.Gamma_one]
    have hexp : -(2 * δ / (η₂ * η₂)) / 2 = -δ / (η₂ * η₂) := by ring
    simp only [↓reduceIte, mul_one, one_mul, hexp]
    ring
  · have ha_pos : 0 < a := by dsimp [a]; positivity
    have hl : (0 : ℝ≥0) < (a ^ 2).toNNReal :=
      Real.toNNReal_pos.mpr (sq_pos_of_ne_zero ha_pos.ne')
    change _ = (2 / η₂ ^ 2) *
      TauCeti.Probability.noncentralChiSquaredPDFReal 2 (a ^ 2).toNNReal (2 * δ / η₂ ^ 2)
    rw [TauCeti.Probability.noncentralChiSquaredPDFReal_eq_besselI (by norm_num) hl hu,
      Real.coe_toNNReal (a ^ 2) (sq_nonneg a)]
    have hexp1 : (2 : ℝ) / 4 - 1 / 2 = 0 := by norm_num
    have hexp2 : (2 : ℝ) / 2 - 1 = 0 := by norm_num
    rw [hexp1, Real.rpow_zero, mul_one, hexp2]
    have harg : Real.sqrt (a ^ 2 * (2 * δ / η₂ ^ 2)) = 2 * η₁ / η₂ ^ 2 * Real.sqrt δ := by
      have hsq_eq : a ^ 2 * (2 * δ / η₂ ^ 2) = (2 * η₁ / η₂ ^ 2 * Real.sqrt δ) ^ 2 := by
        dsimp [a]
        rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
          Real.sq_sqrt hδ.le]
        ring
      rw [hsq_eq, Real.sqrt_sq (by positivity)]
    have hexp_arg : -(2 * δ / η₂ ^ 2 + a ^ 2) / 2 = -(η₁ ^ 2 + δ) / η₂ ^ 2 := by
      dsimp [a]
      rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      field_simp [hη₂.ne']
      ring
    rw [harg, hexp_arg]
    ring

/-- Interval integral of `ricianPowerPDF η₁ η₂` over `0..ζ` in terms of `Real.marcumQOne`. -/
theorem integral_zero_to_ricianPowerPDF_eq {η₁ η₂ ζ : ℝ}
    (hη₁ : 0 ≤ η₁) (hη₂ : 0 < η₂) (hζ : 0 ≤ ζ) :
    (∫ δ in (0 : ℝ)..ζ, ricianPowerPDF η₁ η₂ δ) =
      1 - Real.marcumQOne (Real.sqrt 2 * η₁ / η₂) (Real.sqrt (2 * ζ) / η₂) := by
  let c : ℝ := 2 / η₂ ^ 2
  have hc : 0 < c := by dsimp [c]; positivity
  have hcongr :
      (∫ δ in (0 : ℝ)..ζ, ricianPowerPDF η₁ η₂ δ) =
      ∫ δ in (0 : ℝ)..ζ, c *
        TauCeti.Probability.noncentralChiSquaredPDFReal 2
          ((Real.sqrt 2 * η₁ / η₂) ^ 2).toNNReal (c * δ) := by
    refine intervalIntegral.integral_congr_ae ?_
    rw [uIoc_of_le hζ]
    refine Filter.Eventually.of_forall fun δ hδ ↦ ?_
    have hmul_eq : c * δ = 2 * δ / η₂ ^ 2 := by dsimp [c]; ring
    rw [hmul_eq]
    exact ricianPowerPDF_eq_noncentralChiSquaredPDFReal hη₁ hη₂ hδ.1
  rw [hcongr, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left
      (fun u ↦ TauCeti.Probability.noncentralChiSquaredPDFReal 2
        ((Real.sqrt 2 * η₁ / η₂) ^ 2).toNNReal u) hc.ne']
  simp only [mul_zero, smul_eq_mul]
  have hmul : c * (c⁻¹ *
      ∫ u in (0 : ℝ)..(c * ζ),
        TauCeti.Probability.noncentralChiSquaredPDFReal 2
          ((Real.sqrt 2 * η₁ / η₂) ^ 2).toNNReal u) =
      ∫ u in (0 : ℝ)..(c * ζ),
        TauCeti.Probability.noncentralChiSquaredPDFReal 2
          ((Real.sqrt 2 * η₁ / η₂) ^ 2).toNNReal u := by
    field_simp [hc.ne']
  rw [hmul, Real.integral_zero_to_noncentralChiSquaredPDFReal_two_eq _
    (mul_nonneg hc.le hζ)]
  congr 2
  have hsqrt : Real.sqrt (c * ζ) = Real.sqrt (2 * ζ) / η₂ := by
    have heq : c * ζ = (2 * ζ) / η₂ ^ 2 := by dsimp [c]; ring
    rw [heq, Real.sqrt_div (by positivity), Real.sqrt_sq hη₂.le]
  rw [hsqrt]

/-- Rician fading power probability measure on `ℝ` with density `ricianPowerPDF η₁ η₂`. -/
def ricianPowerMeasure (η₁ η₂ : ℝ) : Measure ℝ :=
  volume.withDensity (fun δ ↦ ENNReal.ofReal (ricianPowerPDF η₁ η₂ δ))

private def ricianRawDensity (η₁ η₂ δ : ℝ) : ℝ :=
  (1 / η₂ ^ 2) * Real.exp (-(η₁ ^ 2 + δ) / η₂ ^ 2) *
    Real.besselI 0 (2 * η₁ / η₂ ^ 2 * Real.sqrt δ)

private lemma continuous_ricianRawDensity (η₁ η₂ : ℝ) : Continuous (ricianRawDensity η₁ η₂) := by
  have hb : Continuous (Real.besselI 0) := by simpa using Real.continuous_besselI_natCast 0
  unfold ricianRawDensity; fun_prop

private lemma measurable_ricianPowerPDF (η₁ η₂ : ℝ) : Measurable (ricianPowerPDF η₁ η₂) :=
  (continuous_ricianRawDensity η₁ η₂).measurable.ite measurableSet_Ioi measurable_const

/-- Upper-tail vanishing of the first-order Marcum $Q$-function as $b \to \infty$. -/
theorem tendsto_marcumQOne_atTop (a : ℝ) :
    Filter.Tendsto (fun b : ℝ ↦ Real.marcumQOne a b) Filter.atTop (nhds 0) := by
  let l : ℝ≥0 := (a ^ 2).toNNReal
  let s : ℕ → Set ℝ := fun n ↦ Ioi ((n : ℝ) ^ 2)
  have h_anti : Antitone s := fun m n hmn ↦ Ioi_subset_Ioi <| sq_le_sq.mpr <| by
    rw [abs_of_nonneg (Nat.cast_nonneg m), abs_of_nonneg (Nat.cast_nonneg n)]
    exact Nat.cast_le.mpr hmn
  have hinter : (⋂ n : ℕ, s n) = ∅ := by
    ext u
    simp only [s, mem_iInter, mem_Ioi, mem_empty_iff_false, iff_false, not_forall, not_lt]
    obtain ⟨n, hn⟩ := exists_nat_gt u
    refine ⟨n + 1, ?_⟩
    have hn' : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    nlinarith
  have htend_nat :
      Filter.Tendsto (fun n : ℕ ↦ Real.marcumQOne a (n : ℝ)) Filter.atTop (nhds 0) := by
    have hlim := MeasureTheory.tendsto_setIntegral_of_antitone
      (f := TauCeti.Probability.noncentralChiSquaredPDFReal 2 l) (μ := volume)
      (fun _ ↦ measurableSet_Ioi) h_anti
      ⟨0, (TauCeti.Probability.integrable_noncentralChiSquaredPDFReal 2 l).integrableOn⟩
    rw [hinter, setIntegral_empty] at hlim
    exact hlim.congr fun n ↦ (Real.marcumQOne_of_nonneg a (Nat.cast_nonneg n)).symm
  refine tendsto_order.mpr ⟨fun c hc ↦ Filter.Eventually.of_forall fun b ↦
    lt_of_lt_of_le hc (Real.marcumQOne_nonneg a b), fun c hc ↦ ?_⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (htend_nat (Iio_mem_nhds hc))
  filter_upwards [Filter.eventually_ge_atTop (N : ℝ)] with b hb
  exact lt_of_le_of_lt ((Real.strictAntiOn_marcumQOne a).antitoneOn
    (Nat.cast_nonneg N) (le_trans (Nat.cast_nonneg N) hb) hb) (hN N le_rfl)

/-- Probability measure property for `ricianPowerMeasure η₁ η₂` when $\eta_1 \ge 0$ and
$\eta_2 > 0$. -/
theorem isProbabilityMeasure_ricianPowerMeasure {η₁ η₂ : ℝ} (hη₁ : 0 ≤ η₁) (hη₂ : 0 < η₂) :
    IsProbabilityMeasure (ricianPowerMeasure η₁ η₂) := by
  refine ⟨?_⟩
  rw [ricianPowerMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  let f : ℕ → ℝ → ℝ≥0∞ := fun n ↦
    (Ioc 0 (n : ℝ)).indicator (fun δ ↦ ENNReal.ofReal (ricianPowerPDF η₁ η₂ δ))
  have hf_sup : ∀ δ, ENNReal.ofReal (ricianPowerPDF η₁ η₂ δ) = ⨆ n, f n δ := by
    intro δ
    refine le_antisymm ?_ (iSup_le fun n ↦ Set.indicator_le_self _ _ δ)
    rcases le_or_gt δ 0 with hδ | hδ
    · simp [ricianPowerPDF_of_nonpos η₁ η₂ hδ]
    · obtain ⟨n, hn⟩ := exists_nat_gt δ
      calc ENNReal.ofReal (ricianPowerPDF η₁ η₂ δ) = f n δ := by simp [f, hδ, hn.le]
        _ ≤ ⨆ m, f m δ := le_iSup (fun m ↦ f m δ) n
  simp_rw [hf_sup]
  rw [MeasureTheory.lintegral_iSup
    (fun n ↦ (measurable_ricianPowerPDF η₁ η₂).ennreal_ofReal.indicator measurableSet_Ioc)
    (fun m n hmn δ ↦ Set.indicator_le_indicator_of_subset
      (Ioc_subset_Ioc_right (Nat.cast_le.mpr hmn)) (fun _ ↦ bot_le) δ)]
  let g : ℕ → ℝ := fun n ↦
    1 - Real.marcumQOne (Real.sqrt 2 * η₁ / η₂) (Real.sqrt (2 * (n : ℝ)) / η₂)
  have hterm : ∀ n : ℕ, ∫⁻ δ, f n δ = ENNReal.ofReal (g n) := fun n ↦ by
    rw [lintegral_indicator measurableSet_Ioc]
    have hint : IntegrableOn (ricianPowerPDF η₁ η₂) (Ioc 0 (n : ℝ)) :=
      ((continuous_ricianRawDensity η₁ η₂).integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr_fun
        (fun δ hδ ↦ (ricianPowerPDF_of_pos η₁ η₂ hδ.1).symm) measurableSet_Ioc
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun δ ↦ ricianPowerPDF_nonneg hη₁ η₂ δ),
      ← intervalIntegral.integral_of_le (Nat.cast_nonneg n),
      integral_zero_to_ricianPowerPDF_eq hη₁ hη₂ (Nat.cast_nonneg n)]
  change ⨆ n, ∫⁻ δ, f n δ = 1
  simp_rw [hterm]
  have hb_tend :
      Filter.Tendsto (fun n : ℕ ↦ Real.sqrt (2 * (n : ℝ)) / η₂) Filter.atTop Filter.atTop :=
    Filter.Tendsto.atTop_div_const hη₂ (Real.tendsto_sqrt_atTop.comp
      (Filter.Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop))
  have hg_tend : Filter.Tendsto (fun n ↦ ENNReal.ofReal (g n)) Filter.atTop (nhds 1) := by
    have h1 : Filter.Tendsto g Filter.atTop (nhds 1) := by
      simpa [g] using
        ((tendsto_marcumQOne_atTop (Real.sqrt 2 * η₁ / η₂)).comp hb_tend).const_sub 1
    simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 1).comp h1
  refine le_antisymm (iSup_le fun n ↦ ENNReal.ofReal_le_one.mpr ?_)
    (le_of_tendsto' hg_tend fun n ↦ le_iSup (fun m ↦ ENNReal.ofReal (g m)) n)
  dsimp [g]
  linarith [Real.marcumQOne_nonneg (Real.sqrt 2 * η₁ / η₂) (Real.sqrt (2 * (n : ℝ)) / η₂)]

/-- The Rician fading power measure assigns zero mass to `(-∞, 0]`. -/
theorem ricianPowerMeasure_Iic_zero (η₁ η₂ : ℝ) :
    ricianPowerMeasure η₁ η₂ (Iic 0) = 0 := by
  rw [ricianPowerMeasure, withDensity_apply _ measurableSet_Iic]
  refine setLIntegral_eq_zero measurableSet_Iic ?_
  intro δ hδ
  simp [ricianPowerPDF_of_nonpos η₁ η₂ hδ]

/-- Instantaneous backhaul spectral efficiency
$\log(1 + \rho_c \delta \bar{\ell}_q(x_{qn}, y_{qn}))$
for fading power realization $\delta = |\bar{g}_{qn}|^2$ (`eq. 4`, `eq. 28`). -/
def backhaulInstRate (P : NetworkParams) (dep : NetworkDeployment P.Q P.N)
    (q : Fin P.Q) (n : Fin P.N) (δ : ℝ) : ℝ :=
  Real.log (1 + P.backhaulSNR * δ * backhaulPathLoss P dep q n)

/-- Average achievable backhaul spectral efficiency
$R_{qn}^{(b)}(x_{qn}, y_{qn}) = \mathbb{E}\{\log(1 + \rho_c |\bar{g}_{qn}|^2
\bar{\ell}_q(x_{qn}, y_{qn}))\}$ (`Section II.C`, `eq. 4`). -/
def backhaulAvgRate (P : NetworkParams) (dep : NetworkDeployment P.Q P.N)
    (q : Fin P.Q) (n : Fin P.N) : ℝ :=
  ∫ δ, backhaulInstRate P dep q n δ ∂ricianPowerMeasure P.η₁ P.η₂

/-- Nonnegativity of the average achievable backhaul spectral efficiency. -/
theorem backhaulAvgRate_nonneg (P : NetworkParams) (dep : NetworkDeployment P.Q P.N)
    (q : Fin P.Q) (n : Fin P.N) :
    0 ≤ backhaulAvgRate P dep q n := by
  unfold backhaulAvgRate
  refine integral_nonneg_of_ae ?_
  change ∀ᵐ δ ∂ricianPowerMeasure P.η₁ P.η₂, 0 ≤ backhaulInstRate P dep q n δ
  rw [ricianPowerMeasure, ae_withDensity_iff (measurable_ricianPowerPDF P.η₁ P.η₂).ennreal_ofReal]
  refine Filter.Eventually.of_forall fun δ hδ ↦ ?_
  have hpos_δ : 0 < δ := by
    by_contra! hle
    simp [ricianPowerPDF_of_nonpos P.η₁ P.η₂ hle] at hδ
  unfold backhaulInstRate
  exact Real.log_nonneg (by
    linarith [mul_nonneg (mul_nonneg P.backhaulSNR_pos.le hpos_δ.le)
      (backhaulPathLoss_pos P dep q n).le])

/-- Backhaul outage fading power threshold $\zeta_{qn}(\mathbf{x}, \mathbf{y})$ (`eq. 14`). -/
def backhaulThreshold (P : NetworkParams) (dep : NetworkDeployment P.Q P.N)
    (q : Fin P.Q) (n : Fin P.N) (R_bar : ℝ) : ℝ :=
  (1 / (P.backhaulSNR * backhaulPathLoss P dep q n)) *
    (Real.exp ((P.K : ℝ) * (P.ω / P.ωc) * R_bar) - 1)

theorem backhaulThreshold_def (P : NetworkParams) (dep : NetworkDeployment P.Q P.N)
    (q : Fin P.Q) (n : Fin P.N) (R_bar : ℝ) :
    backhaulThreshold P dep q n R_bar =
      (1 / (P.backhaulSNR * backhaulPathLoss P dep q n)) *
        (Real.exp ((P.K : ℝ) * (P.ω / P.ωc) * R_bar) - 1) := by
  unfold backhaulThreshold
  rfl

theorem backhaulThreshold_nonneg (P : NetworkParams) (dep : NetworkDeployment P.Q P.N)
    (q : Fin P.Q) (n : Fin P.N) {R_bar : ℝ} (hR : 0 ≤ R_bar) :
    0 ≤ backhaulThreshold P dep q n R_bar := by
  unfold backhaulThreshold
  have hden : 0 < P.backhaulSNR * backhaulPathLoss P dep q n :=
    mul_pos P.backhaulSNR_pos (backhaulPathLoss_pos P dep q n)
  have hexp : 1 ≤ Real.exp ((P.K : ℝ) * (P.ω / P.ωc) * R_bar) :=
    Real.one_le_exp (by positivity [P.hω, P.hωc, hR])
  exact mul_nonneg (by positivity) (sub_nonneg.mpr hexp)

theorem backhaulThreshold_pos (P : NetworkParams) (dep : NetworkDeployment P.Q P.N)
    (q : Fin P.Q) (n : Fin P.N) {R_bar : ℝ} (hR : 0 < R_bar) :
    0 < backhaulThreshold P dep q n R_bar := by
  unfold backhaulThreshold
  have hden : 0 < P.backhaulSNR * backhaulPathLoss P dep q n :=
    mul_pos P.backhaulSNR_pos (backhaulPathLoss_pos P dep q n)
  have hK : (0 : ℝ) < P.K := Nat.cast_pos.mpr P.hK
  have hexp : 1 < Real.exp ((P.K : ℝ) * (P.ω / P.ωc) * R_bar) :=
    Real.one_lt_exp_iff.mpr (by positivity [P.hω, P.hωc, hR])
  exact mul_pos (by positivity) (sub_pos.mpr hexp)

/-- Equivalence of the backhaul outage event with the fading power threshold condition
$\delta \le \zeta_{qn}(\mathbf{x}, \mathbf{y})$ (`Appendix A`, `eq. 28`, lines 683–696). -/
theorem backhaulInstRate_le_iff (P : NetworkParams) (dep : NetworkDeployment P.Q P.N)
    (q : Fin P.Q) (n : Fin P.N) (R_bar : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    P.ωc * backhaulInstRate P dep q n δ ≤ (P.K : ℝ) * P.ω * R_bar ↔
      δ ≤ backhaulThreshold P dep q n R_bar := by
  unfold backhaulInstRate backhaulThreshold
  have hsnr : 0 < P.backhaulSNR * backhaulPathLoss P dep q n :=
    mul_pos P.backhaulSNR_pos (backhaulPathLoss_pos P dep q n)
  have harg : 0 < 1 + P.backhaulSNR * δ * backhaulPathLoss P dep q n := by
    linarith [mul_nonneg (mul_nonneg P.backhaulSNR_pos.le hδ)
      (backhaulPathLoss_pos P dep q n).le]
  rw [← le_div_iff₀' P.hωc, Real.log_le_iff_le_exp harg]
  have hdiv : ((P.K : ℝ) * P.ω * R_bar) / P.ωc = (P.K : ℝ) * (P.ω / P.ωc) * R_bar := by ring
  rw [hdiv]
  constructor
  · intro h
    have h1 : δ * (P.backhaulSNR * backhaulPathLoss P dep q n) ≤
        Real.exp ((P.K : ℝ) * (P.ω / P.ωc) * R_bar) - 1 := by linarith
    rw [← le_div_iff₀ hsnr] at h1
    calc δ ≤ (Real.exp ((P.K : ℝ) * (P.ω / P.ωc) * R_bar) - 1) /
            (P.backhaulSNR * backhaulPathLoss P dep q n) := h1
      _ = (1 / (P.backhaulSNR * backhaulPathLoss P dep q n)) *
            (Real.exp ((P.K : ℝ) * (P.ω / P.ωc) * R_bar) - 1) := by ring
  · intro h
    have h1 : δ ≤ (Real.exp ((P.K : ℝ) * (P.ω / P.ωc) * R_bar) - 1) /
        (P.backhaulSNR * backhaulPathLoss P dep q n) := by
      calc δ ≤ (1 / (P.backhaulSNR * backhaulPathLoss P dep q n)) *
              (Real.exp ((P.K : ℝ) * (P.ω / P.ωc) * R_bar) - 1) := h
        _ = (Real.exp ((P.K : ℝ) * (P.ω / P.ωc) * R_bar) - 1) /
              (P.backhaulSNR * backhaulPathLoss P dep q n) := by ring
    rw [le_div_iff₀ hsnr] at h1
    linarith

/-- Closed-form backhaul outage probability $P_{qn}(\mathbf{x}, \mathbf{y})$ (`Proposition`,
line 275, `eq. 13`):
$$P_{qn}(\mathbf{x}, \mathbf{y}) =
  1 - Q_1\!\left(\frac{\sqrt{2}\eta_1}{\eta_2},
    \frac{\sqrt{2\zeta_{qn}(\mathbf{x}, \mathbf{y})}}{\eta_2}\right).$$ -/
def backhaulOutageProb (P : NetworkParams) (dep : NetworkDeployment P.Q P.N)
    (q : Fin P.Q) (n : Fin P.N) (R_bar : ℝ) : ℝ :=
  1 - Real.marcumQOne (Real.sqrt 2 * P.η₁ / P.η₂)
    (Real.sqrt (2 * backhaulThreshold P dep q n R_bar) / P.η₂)

theorem backhaulOutageProb_def (P : NetworkParams) (dep : NetworkDeployment P.Q P.N)
    (q : Fin P.Q) (n : Fin P.N) (R_bar : ℝ) :
    backhaulOutageProb P dep q n R_bar =
      1 - Real.marcumQOne (Real.sqrt 2 * P.η₁ / P.η₂)
        (Real.sqrt (2 * backhaulThreshold P dep q n R_bar) / P.η₂) := by
  unfold backhaulOutageProb
  rfl

theorem backhaulOutageProb_nonneg (P : NetworkParams) (dep : NetworkDeployment P.Q P.N)
    (q : Fin P.Q) (n : Fin P.N) (R_bar : ℝ) :
    0 ≤ backhaulOutageProb P dep q n R_bar := by
  unfold backhaulOutageProb
  linarith [Real.marcumQOne_le_one (Real.sqrt 2 * P.η₁ / P.η₂)
    (Real.sqrt (2 * backhaulThreshold P dep q n R_bar) / P.η₂)]

theorem backhaulOutageProb_le_one (P : NetworkParams) (dep : NetworkDeployment P.Q P.N)
    (q : Fin P.Q) (n : Fin P.N) (R_bar : ℝ) :
    backhaulOutageProb P dep q n R_bar ≤ 1 := by
  unfold backhaulOutageProb
  linarith [Real.marcumQOne_nonneg (Real.sqrt 2 * P.η₁ / P.η₂)
    (Real.sqrt (2 * backhaulThreshold P dep q n R_bar) / P.η₂)]

/-- `Proposition` (line 275) & `Appendix A` (`eq. 29`, line 709): the integral of the Rician
fading power density from $0$ to $\zeta_{qn}(\mathbf{x}, \mathbf{y})$ equals
`backhaulOutageProb P dep q n R_bar`. -/
theorem backhaulOutageProb_eq_integral (P : NetworkParams) (dep : NetworkDeployment P.Q P.N)
    (q : Fin P.Q) (n : Fin P.N) {R_bar : ℝ} (hR : 0 ≤ R_bar) :
    (∫ δ in (0 : ℝ)..(backhaulThreshold P dep q n R_bar),
      ricianPowerPDF P.η₁ P.η₂ δ) =
      backhaulOutageProb P dep q n R_bar :=
  integral_zero_to_ricianPowerPDF_eq P.hη₁ P.hη₂ (backhaulThreshold_nonneg P dep q n hR)

/-- Measure-theoretic realization of the backhaul outage `Proposition` (`eq. 11b` and `eq. 13`):
under the Rician fading power law `ricianPowerMeasure P.η₁ P.η₂`, the probability of the
outage event $\{\delta \ge 0 \mid \omega_c R_{qn}^{(b)}(\delta) \le K\omega \bar{R}_q\}$ equals
`backhaulOutageProb P dep q n R_bar`. -/
theorem backhaulOutageProb_eq_measure (P : NetworkParams) (dep : NetworkDeployment P.Q P.N)
    (q : Fin P.Q) (n : Fin P.N) {R_bar : ℝ} (hR : 0 ≤ R_bar) :
    (ricianPowerMeasure P.η₁ P.η₂).real
      {δ : ℝ | 0 ≤ δ ∧
        P.ωc * backhaulInstRate P dep q n δ ≤ (P.K : ℝ) * P.ω * R_bar} =
      backhaulOutageProb P dep q n R_bar := by
  let ζ := backhaulThreshold P dep q n R_bar
  have hζ : 0 ≤ ζ := backhaulThreshold_nonneg P dep q n hR
  have hset :
      {δ : ℝ | 0 ≤ δ ∧
        P.ωc * backhaulInstRate P dep q n δ ≤ (P.K : ℝ) * P.ω * R_bar} = Icc 0 ζ := by
    ext δ
    simp only [Set.mem_ofPred_eq, mem_Icc, and_congr_right_iff]
    intro hδ
    exact backhaulInstRate_le_iff P dep q n R_bar hδ
  rw [hset, ricianPowerMeasure, Measure.real,
    withDensity_apply _ measurableSet_Icc,
    ← integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun δ ↦ ricianPowerPDF_nonneg P.hη₁ P.η₂ δ)
      (measurable_ricianPowerPDF P.η₁ P.η₂).aestronglyMeasurable,
    ← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le hζ]
  exact backhaulOutageProb_eq_integral P dep q n hR

/-- Rayleigh fading specialization ($\mathcal{K} = 0$, i.e. $\eta_1 = 0$, `Section II.C`, line 123):
$P_{qn}(\mathbf{x}, \mathbf{y}) = 1 - \exp(-\zeta_{qn}(\mathbf{x}, \mathbf{y}) / \eta_2^2)$. -/
theorem backhaulOutageProb_rayleigh (P : NetworkParams) (dep : NetworkDeployment P.Q P.N)
    (q : Fin P.Q) (n : Fin P.N) {R_bar : ℝ} (hR : 0 ≤ R_bar) (hη₁ : P.η₁ = 0) :
    backhaulOutageProb P dep q n R_bar =
      1 - Real.exp (-backhaulThreshold P dep q n R_bar / P.η₂ ^ 2) := by
  unfold backhaulOutageProb
  rw [hη₁]
  simp only [mul_zero, zero_div]
  have hb : 0 ≤ Real.sqrt (2 * backhaulThreshold P dep q n R_bar) / P.η₂ :=
    div_nonneg (Real.sqrt_nonneg _) P.hη₂.le
  rw [Real.marcumQOne_zero_left hb]
  congr 2
  rw [div_pow, Real.sq_sqrt (mul_nonneg (by norm_num) (backhaulThreshold_nonneg P dep q n hR))]
  ring

end Papers.arxiv_2102_02970
