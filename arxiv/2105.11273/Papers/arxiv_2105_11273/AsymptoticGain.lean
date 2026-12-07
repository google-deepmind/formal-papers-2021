module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bingli Jiao, Mingxi Yin, Yuli Yang,
   "Application of Opportunistic Bit to Multilevel Codes", arXiv:2105.11273 (v2),
   https://arxiv.org/abs/2105.11273. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Papers.arxiv_2105_11273.TwoDimOBMLC
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Zero-SNR Properties, Capacity Upper Bounds, and High-SNR Saturation Theorems

This module proves the analytical and asymptotic mutual-information results stated in
Section II-A (line 173, Figures 2-3), Section II-B (line 280, Figures 4-6), and Section III of
Bingli Jiao, Mingxi Yin, and Yuli Yang, *"Application of Opportunistic Bit to Multilevel Codes"*
(`arXiv:2105.11273v2`):

* Zero-SNR identities: $I_o(0) = 0$, $I_B(0) = 0$, $I_{\mathrm{OB-MLC,1D}}(0) = 0$,
  $\Delta I_{\mathrm{1D}}(0) = 0$, $I_{LQ}(0) = 0$, $I_{\mathrm{OB-MLC,2D}}(0) = 0$, and
  $D_T(0) = 0$.
* Upper bounds across all SNRs $\gamma \in \mathbb{R}$: $I_o(\gamma) \le 1$, $I_B(\gamma) \le 1$,
  $I_{\mathrm{OB-MLC,1D}}(\gamma) \le 3/2$, $I_{LQ}(\gamma) \le 1$, and
  $I_{\mathrm{OB-MLC,2D}}(\gamma) \le 3$.
* High-SNR asymptotic saturation limit theorems as $\gamma \to \infty$ (`Filter.atTop`) proved via
  Lebesgue's dominated convergence theorem:
  - $\lim_{\gamma \to \infty} I_o(\gamma) = 1$,
  - $\lim_{\gamma \to \infty} I_B(\gamma) = 1$,
  - $\lim_{\gamma \to \infty} I_{\mathrm{OB-MLC,1D}}(\gamma) = 3/2 = 1.5$ bits/symbol
    (matching Equation `(1-8)` and Section II-A line 87),
  - $\lim_{\gamma \to \infty} (I_{\mathrm{OB-MLC,1D}}(\gamma) - I_B(\gamma)) = 1/2 = 0.5$ bit/s/Hz
    (the 1D saturation gain in Section II-A line 173, Figure 3),
  - $\lim_{\gamma \to \infty} I_{LQ}(\gamma) = 1$,
  - $\lim_{\gamma \to \infty} I_{\mathrm{OB-MLC,2D}}(\gamma) = 3$ bits/symbol, and
  - $\lim_{\gamma \to \infty} D_T(\gamma) = 1$ bit/s/Hz
    (the 2D saturation gain in Section II-B line 280, Figure 6).

## Main declarations

* `Papers.arxiv_2105_11273.obMutualInfo_zero`, `Papers.arxiv_2105_11273.bpskMutualInfo_zero`,
  `Papers.arxiv_2105_11273.qpskLowMutualInfo_zero`,
  `Papers.arxiv_2105_11273.mutualInfoDiff1D_zero`,
  `Papers.arxiv_2105_11273.mutualInfoDiff2D_zero`: Zero-SNR evaluations.
* `Papers.arxiv_2105_11273.obMutualInfo_le_one`,
  `Papers.arxiv_2105_11273.bpskMutualInfo_le_one`,
  `Papers.arxiv_2105_11273.totalMutualInfo1D_le_three_halves`,
  `Papers.arxiv_2105_11273.qpskLowMutualInfo_le_one`: Uniform upper bounds.
* `Papers.arxiv_2105_11273.tendsto_obMutualInfo_atTop`,
  `Papers.arxiv_2105_11273.tendsto_bpskMutualInfo_atTop`,
  `Papers.arxiv_2105_11273.tendsto_totalMutualInfo1D_atTop`,
  `Papers.arxiv_2105_11273.tendsto_mutualInfoDiff1D_atTop`,
  `Papers.arxiv_2105_11273.tendsto_qpskLowMutualInfo_atTop`,
  `Papers.arxiv_2105_11273.tendsto_mutualInfoDiff2D_atTop`: High-SNR saturation limit theorems.
-/

@[expose] public section

namespace Papers.arxiv_2105_11273

open Filter MeasureTheory ProbabilityTheory Real Topology
open scoped NNReal

/-! ### Helper Lemma: $\log_2 2 = 1$ and Expectations of Constants -/

private theorem logb_two_two : logb 2 2 = 1 := by
  rw [logb, div_self (log_pos one_lt_two).ne']

@[simp]
theorem expectHalfGaussian_const (c : ℝ) : expectHalfGaussian (fun _ ↦ c) = c := by
  rw [expectHalfGaussian_def]
  simp [Measure.real]

@[simp]
theorem expectComplexGaussian_const (c : ℝ) : expectComplexGaussian (fun _ ↦ c) = c := by
  rw [expectComplexGaussian_def]
  simp [Measure.real]

/-! ### Zero-SNR Evaluations ($\gamma = 0$) -/

@[simp]
theorem obRatioPos_zero (u : ℝ) : obRatioPos 0 u = 1 := by
  rw [obRatioPos_def]
  have hk := (gaussianKernel_pos u 0).ne'
  simp only [Real.sqrt_zero, neg_zero, mul_zero]
  rw [← two_mul, div_self (mul_ne_zero two_ne_zero hk)]

@[simp]
theorem obRatioNeg_zero (u : ℝ) : obRatioNeg 0 u = 1 := by
  rw [obRatioNeg_def]
  have hk := (gaussianKernel_pos u 0).ne'
  simp only [Real.sqrt_zero, mul_zero]
  rw [← two_mul, div_self (mul_ne_zero two_ne_zero hk)]

@[simp]
theorem obRatioZero_zero (v : ℝ) : obRatioZero 0 v = 1 := by
  rw [obRatioZero_def]
  have hk := (gaussianKernel_pos v 0).ne'
  simp only [Real.sqrt_zero, neg_zero]
  rw [← two_mul, div_self (mul_ne_zero two_ne_zero hk)]

@[simp]
theorem obIntegrandZero_zero (w : ℝ) : obIntegrandZero 0 w = 1 := by
  change logb 2 (1 + obRatioZero 0 w) = 1
  rw [obRatioZero_zero, one_add_one_eq_two, logb_two_two]

@[simp]
theorem obIntegrandPos_zero (w : ℝ) : obIntegrandPos 0 w = 1 := by
  change logb 2 (1 + obRatioPos 0 w) = 1
  rw [obRatioPos_zero, one_add_one_eq_two, logb_two_two]

@[simp]
theorem obIntegrandNeg_zero (w : ℝ) : obIntegrandNeg 0 w = 1 := by
  change logb 2 (1 + obRatioNeg 0 w) = 1
  rw [obRatioNeg_zero, one_add_one_eq_two, logb_two_two]

@[simp]
theorem bpskIntegrand_zero (w : ℝ) : bpskIntegrand 0 w = 1 := by
  rw [bpskIntegrand_def]
  have hk := (gaussianKernel_pos w 0).ne'
  simp only [mul_zero, Real.sqrt_zero, neg_zero, div_self hk]
  rw [one_add_one_eq_two, logb_two_two]

@[simp]
theorem qpskLowIntegrand1_zero (w : ℂ) : qpskLowIntegrand1 0 w = 1 := by
  rw [qpskLowIntegrand1_eq_obRatio, obRatioPos_zero, obRatioZero_zero, mul_one,
    one_add_one_eq_two, logb_two_two]

@[simp]
theorem qpskLowIntegrand2_zero (w : ℂ) : qpskLowIntegrand2 0 w = 1 := by
  rw [qpskLowIntegrand2_eq_obRatio, obRatioNeg_zero, obRatioZero_zero, mul_one,
    one_add_one_eq_two, logb_two_two]

@[simp]
theorem qpskLowIntegrand3_zero (w : ℂ) : qpskLowIntegrand3 0 w = 1 := by
  rw [qpskLowIntegrand3_eq_obRatio, obRatioZero_zero, obRatioPos_zero, mul_one,
    one_add_one_eq_two, logb_two_two]

@[simp]
theorem qpskLowIntegrand4_zero (w : ℂ) : qpskLowIntegrand4 0 w = 1 := by
  rw [qpskLowIntegrand4_eq_obRatio, obRatioZero_zero, obRatioNeg_zero, mul_one,
    one_add_one_eq_two, logb_two_two]

/-- At zero SNR ($\gamma = 0$), the OB mutual information vanishes: $I_o(0) = 0$. -/
@[simp]
theorem obMutualInfo_zero : obMutualInfo 0 = 0 := by
  rw [obMutualInfo_def]
  have h0 : obIntegrandZero 0 = fun _ ↦ (1 : ℝ) := funext obIntegrandZero_zero
  have hp : obIntegrandPos 0 = fun _ ↦ (1 : ℝ) := funext obIntegrandPos_zero
  have hn : obIntegrandNeg 0 = fun _ ↦ (1 : ℝ) := funext obIntegrandNeg_zero
  rw [h0, hp, hn, logb_two_two, expectHalfGaussian_const]
  ring

/-- At zero SNR ($\gamma = 0$), the conventional BPSK mutual information vanishes: $I_B(0) = 0$. -/
@[simp]
theorem bpskMutualInfo_zero : bpskMutualInfo 0 = 0 := by
  rw [bpskMutualInfo_def]
  have hb : bpskIntegrand 0 = fun _ ↦ (1 : ℝ) := funext bpskIntegrand_zero
  rw [hb, logb_two_two, expectHalfGaussian_const, sub_self]

@[simp]
theorem totalMutualInfo1D_zero : totalMutualInfo1D 0 = 0 := by
  rw [totalMutualInfo1D_def]
  simp

@[simp]
theorem mutualInfoDiff1D_zero : mutualInfoDiff1D 0 = 0 := by
  rw [mutualInfoDiff1D_def]
  simp

/-- At zero SNR ($\gamma = 0$), the QPSK MLC low-level mutual information vanishes:
$I_{LQ}(0) = 0$. -/
@[simp]
theorem qpskLowMutualInfo_zero : qpskLowMutualInfo 0 = 0 := by
  rw [qpskLowMutualInfo_def]
  have h1 : qpskLowIntegrand1 0 = fun _ ↦ (1 : ℝ) := funext qpskLowIntegrand1_zero
  have h2 : qpskLowIntegrand2 0 = fun _ ↦ (1 : ℝ) := funext qpskLowIntegrand2_zero
  have h3 : qpskLowIntegrand3 0 = fun _ ↦ (1 : ℝ) := funext qpskLowIntegrand3_zero
  have h4 : qpskLowIntegrand4 0 = fun _ ↦ (1 : ℝ) := funext qpskLowIntegrand4_zero
  rw [h1, h2, h3, h4, expectComplexGaussian_const]
  ring

@[simp]
theorem totalMutualInfo2D_zero : totalMutualInfo2D 0 = 0 := by
  rw [totalMutualInfo2D_def]
  simp

@[simp]
theorem mutualInfoDiff2D_zero : mutualInfoDiff2D 0 = 0 := by
  rw [mutualInfoDiff2D_def]
  simp

/-! ### Uniform Capacity Upper Bounds across All SNRs -/

/-- The OB mutual information $I_o(\gamma)$ is bounded above by $1$ bit/symbol for all $\gamma$. -/
theorem obMutualInfo_le_one (γ : ℝ) : obMutualInfo γ ≤ 1 := by
  rw [obMutualInfo_def, logb_two_two]
  have h0 : 0 ≤ expectHalfGaussian (obIntegrandZero γ) := by
    rw [expectHalfGaussian_def]
    exact integral_nonneg (obIntegrandZero_nonneg γ)
  have hp : 0 ≤ expectHalfGaussian (obIntegrandPos γ) := by
    rw [expectHalfGaussian_def]
    exact integral_nonneg (obIntegrandPos_nonneg γ)
  have hn : 0 ≤ expectHalfGaussian (obIntegrandNeg γ) := by
    rw [expectHalfGaussian_def]
    exact integral_nonneg (obIntegrandNeg_nonneg γ)
  linarith

/-- The BPSK mutual information $I_B(\gamma)$ is bounded above by $1$ bit/symbol for all
$\gamma$. -/
theorem bpskMutualInfo_le_one (γ : ℝ) : bpskMutualInfo γ ≤ 1 := by
  rw [bpskMutualInfo_def, logb_two_two]
  have hb : 0 ≤ expectHalfGaussian (bpskIntegrand γ) := by
    rw [expectHalfGaussian_def]
    exact integral_nonneg (bpskIntegrand_nonneg γ)
  linarith

/-- The 1D OB-MLC total mutual information is bounded above by $3/2 = 1.5$ bits/symbol. -/
theorem totalMutualInfo1D_le_three_halves (γ : ℝ) : totalMutualInfo1D γ ≤ (3 : ℝ) / 2 := by
  rw [totalMutualInfo1D_def]
  have h1 := obMutualInfo_le_one γ
  have h2 := bpskMutualInfo_le_one (2 * γ)
  linarith

theorem qpskLowIntegrand1_nonneg (γ : ℝ) (w : ℂ) : 0 ≤ qpskLowIntegrand1 γ w := by
  rw [qpskLowIntegrand1_eq_obRatio]
  refine logb_nonneg one_lt_two ?_
  have := mul_nonneg (obRatioPos_nonneg γ w.re) (obRatioZero_nonneg γ w.im)
  linarith

theorem qpskLowIntegrand2_nonneg (γ : ℝ) (w : ℂ) : 0 ≤ qpskLowIntegrand2 γ w := by
  rw [qpskLowIntegrand2_eq_obRatio]
  refine logb_nonneg one_lt_two ?_
  have := mul_nonneg (obRatioNeg_nonneg γ w.re) (obRatioZero_nonneg γ w.im)
  linarith

theorem qpskLowIntegrand3_nonneg (γ : ℝ) (w : ℂ) : 0 ≤ qpskLowIntegrand3 γ w := by
  rw [qpskLowIntegrand3_eq_obRatio]
  refine logb_nonneg one_lt_two ?_
  have := mul_nonneg (obRatioZero_nonneg γ w.re) (obRatioPos_nonneg γ w.im)
  linarith

theorem qpskLowIntegrand4_nonneg (γ : ℝ) (w : ℂ) : 0 ≤ qpskLowIntegrand4 γ w := by
  rw [qpskLowIntegrand4_eq_obRatio]
  refine logb_nonneg one_lt_two ?_
  have := mul_nonneg (obRatioZero_nonneg γ w.re) (obRatioNeg_nonneg γ w.im)
  linarith

/-- The QPSK MLC low-level mutual information $I_{LQ}(\gamma)$ is bounded above by $1$
bit/symbol. -/
theorem qpskLowMutualInfo_le_one (γ : ℝ) : qpskLowMutualInfo γ ≤ 1 := by
  rw [qpskLowMutualInfo_def]
  simp_rw [expectComplexGaussian_def]
  have h1 : 0 ≤ ∫ w : ℂ, qpskLowIntegrand1 γ w ∂stdComplexGaussian :=
    integral_nonneg fun w ↦ qpskLowIntegrand1_nonneg γ w
  have h2 : 0 ≤ ∫ w : ℂ, qpskLowIntegrand2 γ w ∂stdComplexGaussian :=
    integral_nonneg fun w ↦ qpskLowIntegrand2_nonneg γ w
  have h3 : 0 ≤ ∫ w : ℂ, qpskLowIntegrand3 γ w ∂stdComplexGaussian :=
    integral_nonneg fun w ↦ qpskLowIntegrand3_nonneg γ w
  have h4 : 0 ≤ ∫ w : ℂ, qpskLowIntegrand4 γ w ∂stdComplexGaussian :=
    integral_nonneg fun w ↦ qpskLowIntegrand4_nonneg γ w
  linarith

/-- The 2D OB-MLC total mutual information is bounded above by $3$ bits/symbol. -/
theorem totalMutualInfo2D_le_three (γ : ℝ) : totalMutualInfo2D γ ≤ 3 := by
  rw [totalMutualInfo2D_eq_two_mul_totalMutualInfo1D]
  have := totalMutualInfo1D_le_three_halves γ
  linarith

/-! ### High-SNR Saturation Limit Theorems ($\gamma \to \infty$) -/

/-- For any fixed $w \in \mathbb{R}$ and $c > 0$, the shifted Gaussian kernel
$f(w, c\sqrt{\gamma}) = e^{-(w - c\sqrt{\gamma})^2}$ tends to $0$ as $\gamma \to \infty$. -/
theorem tendsto_gaussianKernel_pos_mul_sqrt_atTop (w : ℝ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun γ : ℝ ↦ gaussianKernel w (c * √γ)) atTop (𝓝 0) := by
  have hlin : Tendsto (fun γ : ℝ ↦ c * √γ + -w) atTop atTop :=
    (Tendsto.const_mul_atTop hc tendsto_sqrt_atTop).atTop_add tendsto_const_nhds
  have hsq : Tendsto (fun γ : ℝ ↦ (c * √γ + -w) ^ 2) atTop atTop :=
    (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hlin
  have hneg : Tendsto (fun γ : ℝ ↦ -((w - c * √γ) ^ 2)) atTop atBot := by
    have hrew : (fun γ : ℝ ↦ -((w - c * √γ) ^ 2)) = fun γ : ℝ ↦ -((c * √γ + -w) ^ 2) := by
      ext γ
      ring
    rw [hrew]
    exact tendsto_neg_atTop_atBot.comp hsq
  exact Real.tendsto_exp_atBot.comp hneg

/-- For any fixed $w \in \mathbb{R}$ and $c < 0$, the shifted Gaussian kernel
$f(w, c\sqrt{\gamma}) = e^{-(w - c\sqrt{\gamma})^2}$ tends to $0$ as $\gamma \to \infty$. -/
theorem tendsto_gaussianKernel_neg_mul_sqrt_atTop (w : ℝ) {c : ℝ} (hc : c < 0) :
    Tendsto (fun γ : ℝ ↦ gaussianKernel w (c * √γ)) atTop (𝓝 0) := by
  have hrew : (fun γ : ℝ ↦ gaussianKernel w (c * √γ)) =
      fun γ : ℝ ↦ gaussianKernel (-w) ((-c) * √γ) := by
    ext γ
    have := gaussianKernel_neg_both w (c * √γ)
    simpa [neg_mul] using this.symm
  rw [hrew]
  exact tendsto_gaussianKernel_pos_mul_sqrt_atTop (-w) (neg_pos.mpr hc)

theorem tendsto_gaussianKernel_sqrt_atTop (w : ℝ) :
    Tendsto (fun γ : ℝ ↦ gaussianKernel w (√γ)) atTop (𝓝 0) := by
  simpa using tendsto_gaussianKernel_pos_mul_sqrt_atTop w zero_lt_one

theorem tendsto_gaussianKernel_neg_sqrt_atTop (w : ℝ) :
    Tendsto (fun γ : ℝ ↦ gaussianKernel w (-√γ)) atTop (𝓝 0) := by
  have : (fun γ : ℝ ↦ gaussianKernel w (-√γ)) = fun γ : ℝ ↦ gaussianKernel w ((-1) * √γ) := by
    ext γ
    simp
  rw [this]
  exact tendsto_gaussianKernel_neg_mul_sqrt_atTop w (by norm_num)

theorem tendsto_obRatioZero_atTop (w : ℝ) :
    Tendsto (fun γ : ℝ ↦ obRatioZero γ w) atTop (𝓝 0) := by
  simp_rw [obRatioZero_def]
  have hnum : Tendsto (fun γ : ℝ ↦ gaussianKernel w (√γ) + gaussianKernel w (-√γ)) atTop (𝓝 0) := by
    simpa using (tendsto_gaussianKernel_sqrt_atTop w).add (tendsto_gaussianKernel_neg_sqrt_atTop w)
  have hden : 2 * gaussianKernel w 0 ≠ 0 := by
    have := gaussianKernel_pos w 0
    positivity
  simpa using hnum.div_const (2 * gaussianKernel w 0)

theorem tendsto_obRatioPos_atTop (w : ℝ) :
    Tendsto (fun γ : ℝ ↦ obRatioPos γ w) atTop (𝓝 0) := by
  simp_rw [obRatioPos_def]
  have hnum : Tendsto (fun γ : ℝ ↦ 2 * gaussianKernel w (-√γ)) atTop (𝓝 0) := by
    simpa using (tendsto_gaussianKernel_neg_sqrt_atTop w).const_mul 2
  have hden :
      Tendsto (fun γ : ℝ ↦ gaussianKernel w 0 + gaussianKernel w (-2 * √γ)) atTop
        (𝓝 (gaussianKernel w 0)) := by
    simpa using
      (tendsto_gaussianKernel_neg_mul_sqrt_atTop w (by norm_num : (-2 : ℝ) < 0)).const_add
        (gaussianKernel w 0)
  have hdiv := hnum.div hden (gaussianKernel_pos w 0).ne'
  rw [zero_div] at hdiv
  exact hdiv

theorem tendsto_obRatioNeg_atTop (w : ℝ) :
    Tendsto (fun γ : ℝ ↦ obRatioNeg γ w) atTop (𝓝 0) := by
  simp_rw [obRatioNeg_def]
  have hnum : Tendsto (fun γ : ℝ ↦ 2 * gaussianKernel w (√γ)) atTop (𝓝 0) := by
    simpa using (tendsto_gaussianKernel_sqrt_atTop w).const_mul 2
  have hden :
      Tendsto (fun γ : ℝ ↦ gaussianKernel w 0 + gaussianKernel w (2 * √γ)) atTop
        (𝓝 (gaussianKernel w 0)) := by
    simpa using
      (tendsto_gaussianKernel_pos_mul_sqrt_atTop w zero_lt_two).const_add
        (gaussianKernel w 0)
  have hdiv := hnum.div hden (gaussianKernel_pos w 0).ne'
  rw [zero_div] at hdiv
  exact hdiv

private theorem tendsto_logb_two_one_add_zero {f : ℝ → ℝ} (hf : Tendsto f atTop (𝓝 0)) :
    Tendsto (fun γ : ℝ ↦ logb 2 (1 + f γ)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun γ : ℝ ↦ 1 + f γ) atTop (𝓝 1) := by
    simpa using hf.const_add 1
  have hcont : ContinuousAt (logb 2) 1 :=
    ContinuousAt.logb continuousAt_id one_ne_zero
  have h2 := hcont.tendsto.comp h1
  rw [logb_one] at h2
  exact h2

theorem tendsto_obIntegrandZero_atTop (w : ℝ) :
    Tendsto (fun γ : ℝ ↦ obIntegrandZero γ w) atTop (𝓝 0) :=
  tendsto_logb_two_one_add_zero (tendsto_obRatioZero_atTop w)

theorem tendsto_obIntegrandPos_atTop (w : ℝ) :
    Tendsto (fun γ : ℝ ↦ obIntegrandPos γ w) atTop (𝓝 0) :=
  tendsto_logb_two_one_add_zero (tendsto_obRatioPos_atTop w)

theorem tendsto_obIntegrandNeg_atTop (w : ℝ) :
    Tendsto (fun γ : ℝ ↦ obIntegrandNeg γ w) atTop (𝓝 0) :=
  tendsto_logb_two_one_add_zero (tendsto_obRatioNeg_atTop w)

theorem tendsto_bpskIntegrand_atTop (w : ℝ) :
    Tendsto (fun γ : ℝ ↦ bpskIntegrand γ w) atTop (𝓝 0) := by
  refine tendsto_logb_two_one_add_zero ?_
  have hkern : Tendsto (fun γ : ℝ ↦ gaussianKernel w (-√(2 * γ))) atTop (𝓝 0) := by
    have hmul : Tendsto (fun γ : ℝ ↦ 2 * γ) atTop atTop :=
      Tendsto.const_mul_atTop zero_lt_two tendsto_id
    exact (tendsto_gaussianKernel_neg_sqrt_atTop w).comp hmul
  simpa using hkern.div_const (gaussianKernel w 0)

theorem tendsto_expectHalfGaussian_obIntegrandZero_atTop :
    Tendsto (fun γ : ℝ ↦ expectHalfGaussian (obIntegrandZero γ)) atTop (𝓝 0) := by
  have hdct :=
    tendsto_integral_filter_of_dominated_convergence (μ := stdHalfGaussian)
      (F := obIntegrandZero) (f := fun _ ↦ (0 : ℝ))
      (fun w ↦ 2 + w ^ 2 / log 2)
      (Eventually.of_forall fun γ ↦ (integrable_stdHalfGaussian_obIntegrandZero γ).1)
      (Eventually.of_forall fun γ ↦ ae_of_all _ fun w ↦ by
        rw [Real.norm_of_nonneg (obIntegrandZero_nonneg γ w)]
        exact obIntegrandZero_le_bound γ w)
      integrable_stdHalfGaussian_quad_bound
      (ae_of_all _ tendsto_obIntegrandZero_atTop)
  simpa [expectHalfGaussian_def] using hdct

theorem tendsto_expectHalfGaussian_obIntegrandPos_atTop :
    Tendsto (fun γ : ℝ ↦ expectHalfGaussian (obIntegrandPos γ)) atTop (𝓝 0) := by
  have hdct :=
    tendsto_integral_filter_of_dominated_convergence (μ := stdHalfGaussian)
      (F := obIntegrandPos) (f := fun _ ↦ (0 : ℝ))
      (fun w ↦ 2 + w ^ 2 / log 2)
      (Eventually.of_forall fun γ ↦ (integrable_stdHalfGaussian_obIntegrandPos γ).1)
      (Eventually.of_forall fun γ ↦ ae_of_all _ fun w ↦ by
        rw [Real.norm_of_nonneg (obIntegrandPos_nonneg γ w)]
        exact obIntegrandPos_le_bound γ w)
      integrable_stdHalfGaussian_quad_bound
      (ae_of_all _ tendsto_obIntegrandPos_atTop)
  simpa [expectHalfGaussian_def] using hdct

theorem tendsto_expectHalfGaussian_obIntegrandNeg_atTop :
    Tendsto (fun γ : ℝ ↦ expectHalfGaussian (obIntegrandNeg γ)) atTop (𝓝 0) := by
  have hdct :=
    tendsto_integral_filter_of_dominated_convergence (μ := stdHalfGaussian)
      (F := obIntegrandNeg) (f := fun _ ↦ (0 : ℝ))
      (fun w ↦ 2 + w ^ 2 / log 2)
      (Eventually.of_forall fun γ ↦ (integrable_stdHalfGaussian_obIntegrandNeg γ).1)
      (Eventually.of_forall fun γ ↦ ae_of_all _ fun w ↦ by
        rw [Real.norm_of_nonneg (obIntegrandNeg_nonneg γ w)]
        exact obIntegrandNeg_le_bound γ w)
      integrable_stdHalfGaussian_quad_bound
      (ae_of_all _ tendsto_obIntegrandNeg_atTop)
  simpa [expectHalfGaussian_def] using hdct

theorem tendsto_expectHalfGaussian_bpskIntegrand_atTop :
    Tendsto (fun γ : ℝ ↦ expectHalfGaussian (bpskIntegrand γ)) atTop (𝓝 0) := by
  have hdct :=
    tendsto_integral_filter_of_dominated_convergence (μ := stdHalfGaussian)
      (F := bpskIntegrand) (f := fun _ ↦ (0 : ℝ))
      (fun w ↦ 2 + w ^ 2 / log 2)
      (Eventually.of_forall fun γ ↦ (integrable_stdHalfGaussian_bpskIntegrand γ).1)
      (Eventually.of_forall fun γ ↦ ae_of_all _ fun w ↦ by
        rw [Real.norm_of_nonneg (bpskIntegrand_nonneg γ w)]
        exact bpskIntegrand_le_bound γ w)
      integrable_stdHalfGaussian_quad_bound
      (ae_of_all _ tendsto_bpskIntegrand_atTop)
  simpa [expectHalfGaussian_def] using hdct

/-- **High-SNR Saturation of OB Mutual Information**:
As SNR $\gamma \to \infty$, the opportunistic-bit mutual information $I_o(\gamma)$ converges to $1$
bit/symbol. -/
theorem tendsto_obMutualInfo_atTop :
    Tendsto obMutualInfo atTop (𝓝 1) := by
  have hrew : obMutualInfo = fun γ ↦
      (1 : ℝ) - (1 / 2 : ℝ) * expectHalfGaussian (obIntegrandZero γ) -
        (1 / 4 : ℝ) * expectHalfGaussian (obIntegrandPos γ) -
        (1 / 4 : ℝ) * expectHalfGaussian (obIntegrandNeg γ) := by
    ext γ
    rw [obMutualInfo_def, logb_two_two]
  rw [hrew]
  have h :=
    (((tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_expectHalfGaussian_obIntegrandZero_atTop.const_mul (1 / 2 : ℝ))).sub
      (tendsto_expectHalfGaussian_obIntegrandPos_atTop.const_mul (1 / 4 : ℝ))).sub
    (tendsto_expectHalfGaussian_obIntegrandNeg_atTop.const_mul (1 / 4 : ℝ))
  simpa using h

/-- **High-SNR Saturation of BPSK Mutual Information**:
As SNR $\gamma \to \infty$, the conventional BPSK mutual information $I_B(\gamma)$ converges to $1$
bit/symbol. -/
theorem tendsto_bpskMutualInfo_atTop :
    Tendsto bpskMutualInfo atTop (𝓝 1) := by
  have hrew : bpskMutualInfo = fun γ ↦ (1 : ℝ) - expectHalfGaussian (bpskIntegrand γ) := by
    ext γ
    rw [bpskMutualInfo_def, logb_two_two]
  rw [hrew]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_expectHalfGaussian_bpskIntegrand_atTop

/-- **High-SNR Saturation of 1D OB-MLC Total Mutual Information**:
As SNR $\gamma \to \infty$, the 1D OB-MLC total mutual information
$I_{\mathrm{OB-MLC,1D}}(\gamma) = I_o(\gamma) + \frac{1}{2} I_B(2\gamma)$ converges to
$3/2 = 1.5$ bits/symbol (matching Equation `(1-8)` and Section II-A line 87). -/
theorem tendsto_totalMutualInfo1D_atTop :
    Tendsto totalMutualInfo1D atTop (𝓝 ((3 : ℝ) / 2)) := by
  have hrew : totalMutualInfo1D = fun γ ↦
      obMutualInfo γ + (1 / 2 : ℝ) * bpskMutualInfo (2 * γ) :=
    funext totalMutualInfo1D_def
  rw [hrew]
  have h2 : Tendsto (fun γ : ℝ ↦ bpskMutualInfo (2 * γ)) atTop (𝓝 1) :=
    tendsto_bpskMutualInfo_atTop.comp (Tendsto.const_mul_atTop zero_lt_two tendsto_id)
  have h := tendsto_obMutualInfo_atTop.add (h2.const_mul (1 / 2 : ℝ))
  have hval : (1 : ℝ) + (1 / 2 : ℝ) * 1 = (3 : ℝ) / 2 := by ring
  rwa [hval] at h

/-- **High-SNR Saturation of 1D Mutual Information Gain (Section II-A line 173, Figure 3)**:
As SNR $\gamma \to \infty$, the mutual information difference between 1D OB-MLC and conventional
BPSK converges to its saturation value $1/2 = 0.5$ bit/s/Hz. -/
theorem tendsto_mutualInfoDiff1D_atTop :
    Tendsto mutualInfoDiff1D atTop (𝓝 ((1 : ℝ) / 2)) := by
  have hrew : mutualInfoDiff1D = fun γ ↦ totalMutualInfo1D γ - bpskMutualInfo γ := by
    ext γ
    rw [mutualInfoDiff1D_def, totalMutualInfo1D_def]
  rw [hrew]
  have h := tendsto_totalMutualInfo1D_atTop.sub tendsto_bpskMutualInfo_atTop
  have hval : (3 : ℝ) / 2 - 1 = (1 : ℝ) / 2 := by ring
  rwa [hval] at h

/-! ### High-SNR Saturation in the 2D Complex AWGN Case (Section II-B line 280, Figure 6) -/

/-- Dominated envelope for the 2D QPSK low-level integrands:
$(w_1, w_2) \mapsto (2 + w_1^2 / \ln 2) + (2 + w_2^2 / \ln 2)$. -/
noncomputable def quadBound2D (p : ℝ × ℝ) : ℝ :=
  (2 + p.1 ^ 2 / log 2) + (2 + p.2 ^ 2 / log 2)

theorem integrable_prodHalfGaussian_quadBound2D :
    Integrable quadBound2D (stdHalfGaussian.prod stdHalfGaussian) := by
  unfold quadBound2D
  exact (integrable_stdHalfGaussian_quad_bound.comp_fst stdHalfGaussian).add
    (integrable_stdHalfGaussian_quad_bound.comp_snd stdHalfGaussian)

theorem integrable_stdComplexGaussian_quadBound2D :
    Integrable (fun w : ℂ ↦ quadBound2D (w.re, w.im)) stdComplexGaussian := by
  have hfn : (Complex.measurableEquivRealProd : ℂ → ℝ × ℝ) = fun w : ℂ ↦ (w.re, w.im) := by
    funext w
    exact Complex.measurableEquivRealProd_apply w
  have hmp :
      MeasurePreserving Complex.measurableEquivRealProd stdComplexGaussian
        (stdHalfGaussian.prod stdHalfGaussian) :=
    ⟨Complex.measurableEquivRealProd.measurable, by
      rw [hfn]
      exact stdComplexGaussian_map_re_im⟩
  have hcomp : Integrable (quadBound2D ∘ Complex.measurableEquivRealProd) stdComplexGaussian :=
    (hmp.integrable_comp_emb Complex.measurableEquivRealProd.measurableEmbedding).mpr
      integrable_prodHalfGaussian_quadBound2D
  have heq : (quadBound2D ∘ Complex.measurableEquivRealProd) =
      fun w : ℂ ↦ quadBound2D (w.re, w.im) := by
    funext w
    simp [Complex.measurableEquivRealProd_apply]
  rwa [heq] at hcomp

private theorem logb_two_one_add_le_quad {x : ℝ} (hx : 0 ≤ x) (w : ℝ)
    (hxw : x ≤ 2 * exp (w ^ 2)) :
    logb 2 (1 + x) ≤ 2 + w ^ 2 / log 2 := by
  have h1 : 1 + x ≤ 2 * (2 * exp (w ^ 2)) := by
    have : (1 : ℝ) ≤ 2 * exp (w ^ 2) := by
      have := one_le_exp (sq_nonneg w)
      linarith
    linarith
  have h2 : logb 2 (1 + x) ≤ logb 2 (2 * (2 * exp (w ^ 2))) :=
    (logb_le_logb one_lt_two (by linarith) (by positivity)).mpr h1
  refine h2.trans (le_of_eq ?_)
  rw [logb_mul two_ne_zero (by positivity), logb_mul two_ne_zero (exp_pos _).ne',
    logb_two_two, logb, log_exp]
  ring

private theorem logb_two_one_add_mul_le_quadBound2D {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (p : ℝ × ℝ) (hxp : x ≤ 2 * exp (p.1 ^ 2)) (hyp : y ≤ 2 * exp (p.2 ^ 2)) :
    logb 2 (1 + x * y) ≤ quadBound2D p := by
  have hprod : 1 + x * y ≤ (1 + x) * (1 + y) := by nlinarith
  have hlog : logb 2 (1 + x * y) ≤ logb 2 ((1 + x) * (1 + y)) :=
    (logb_le_logb one_lt_two (by positivity) (by positivity)).mpr hprod
  rw [logb_mul (by positivity) (by positivity)] at hlog
  exact hlog.trans (add_le_add (logb_two_one_add_le_quad hx p.1 hxp)
    (logb_two_one_add_le_quad hy p.2 hyp))

theorem qpskLowIntegrand1_le_quadBound2D (γ : ℝ) (p : ℝ × ℝ) :
    qpskLowIntegrand1 γ ⟨p.1, p.2⟩ ≤ quadBound2D p := by
  rw [qpskLowIntegrand1_eq_obRatio]
  refine logb_two_one_add_mul_le_quadBound2D (obRatioPos_nonneg γ p.1)
    (obRatioZero_nonneg γ p.2) p (obRatioPos_le γ p.1) ?_
  have := obRatioZero_le γ p.2
  have hexp := exp_pos (p.2 ^ 2)
  linarith

theorem qpskLowIntegrand2_le_quadBound2D (γ : ℝ) (p : ℝ × ℝ) :
    qpskLowIntegrand2 γ ⟨p.1, p.2⟩ ≤ quadBound2D p := by
  rw [qpskLowIntegrand2_eq_obRatio]
  refine logb_two_one_add_mul_le_quadBound2D (obRatioNeg_nonneg γ p.1)
    (obRatioZero_nonneg γ p.2) p (obRatioNeg_le γ p.1) ?_
  have := obRatioZero_le γ p.2
  have hexp := exp_pos (p.2 ^ 2)
  linarith

theorem qpskLowIntegrand3_le_quadBound2D (γ : ℝ) (p : ℝ × ℝ) :
    qpskLowIntegrand3 γ ⟨p.1, p.2⟩ ≤ quadBound2D p := by
  rw [qpskLowIntegrand3_eq_obRatio]
  refine logb_two_one_add_mul_le_quadBound2D (obRatioZero_nonneg γ p.1)
    (obRatioPos_nonneg γ p.2) p ?_ (obRatioPos_le γ p.2)
  have := obRatioZero_le γ p.1
  have hexp := exp_pos (p.1 ^ 2)
  linarith

theorem qpskLowIntegrand4_le_quadBound2D (γ : ℝ) (p : ℝ × ℝ) :
    qpskLowIntegrand4 γ ⟨p.1, p.2⟩ ≤ quadBound2D p := by
  rw [qpskLowIntegrand4_eq_obRatio]
  refine logb_two_one_add_mul_le_quadBound2D (obRatioZero_nonneg γ p.1)
    (obRatioNeg_nonneg γ p.2) p ?_ (obRatioNeg_le γ p.2)
  have := obRatioZero_le γ p.1
  have hexp := exp_pos (p.1 ^ 2)
  linarith

private theorem continuous_obRatioPos (γ : ℝ) : Continuous (obRatioPos γ) := by
  change Continuous (fun u ↦ obRatioPos γ u)
  simp_rw [obRatioPos_def, gaussianKernel_def]
  exact Continuous.div (by fun_prop) (by fun_prop) (fun u ↦ by positivity)

private theorem continuous_obRatioNeg (γ : ℝ) : Continuous (obRatioNeg γ) := by
  change Continuous (fun u ↦ obRatioNeg γ u)
  simp_rw [obRatioNeg_def, gaussianKernel_def]
  exact Continuous.div (by fun_prop) (by fun_prop) (fun u ↦ by positivity)

private theorem continuous_obRatioZero (γ : ℝ) : Continuous (obRatioZero γ) := by
  change Continuous (fun v ↦ obRatioZero γ v)
  simp_rw [obRatioZero_def, gaussianKernel_def]
  exact Continuous.div (by fun_prop) (by fun_prop) (fun v ↦ by positivity)

private theorem continuous_qpskLowIntegrand1_pair (γ : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ qpskLowIntegrand1 γ ⟨p.1, p.2⟩) := by
  simp_rw [qpskLowIntegrand1_eq_obRatio]
  refine Continuous.logb (continuous_const.add ?_) (fun p ↦ ?_)
  · exact ((continuous_obRatioPos γ).comp continuous_fst).mul
      ((continuous_obRatioZero γ).comp continuous_snd)
  · have := mul_nonneg (obRatioPos_nonneg γ p.1) (obRatioZero_nonneg γ p.2)
    linarith

private theorem continuous_qpskLowIntegrand2_pair (γ : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ qpskLowIntegrand2 γ ⟨p.1, p.2⟩) := by
  simp_rw [qpskLowIntegrand2_eq_obRatio]
  refine Continuous.logb (continuous_const.add ?_) (fun p ↦ ?_)
  · exact ((continuous_obRatioNeg γ).comp continuous_fst).mul
      ((continuous_obRatioZero γ).comp continuous_snd)
  · have := mul_nonneg (obRatioNeg_nonneg γ p.1) (obRatioZero_nonneg γ p.2)
    linarith

private theorem continuous_qpskLowIntegrand3_pair (γ : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ qpskLowIntegrand3 γ ⟨p.1, p.2⟩) := by
  simp_rw [qpskLowIntegrand3_eq_obRatio]
  refine Continuous.logb (continuous_const.add ?_) (fun p ↦ ?_)
  · exact ((continuous_obRatioZero γ).comp continuous_fst).mul
      ((continuous_obRatioPos γ).comp continuous_snd)
  · have := mul_nonneg (obRatioZero_nonneg γ p.1) (obRatioPos_nonneg γ p.2)
    linarith

private theorem continuous_qpskLowIntegrand4_pair (γ : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ qpskLowIntegrand4 γ ⟨p.1, p.2⟩) := by
  simp_rw [qpskLowIntegrand4_eq_obRatio]
  refine Continuous.logb (continuous_const.add ?_) (fun p ↦ ?_)
  · exact ((continuous_obRatioZero γ).comp continuous_fst).mul
      ((continuous_obRatioNeg γ).comp continuous_snd)
  · have := mul_nonneg (obRatioZero_nonneg γ p.1) (obRatioNeg_nonneg γ p.2)
    linarith

theorem tendsto_expectComplexGaussian_qpskLowIntegrand1_atTop :
    Tendsto (fun γ : ℝ ↦ expectComplexGaussian (qpskLowIntegrand1 γ)) atTop (𝓝 0) := by
  have hdct :=
    tendsto_integral_filter_of_dominated_convergence
      (μ := stdHalfGaussian.prod stdHalfGaussian)
      (F := fun γ (p : ℝ × ℝ) ↦ qpskLowIntegrand1 γ ⟨p.1, p.2⟩)
      (f := fun _ ↦ (0 : ℝ))
      quadBound2D
      (Eventually.of_forall fun γ ↦ (continuous_qpskLowIntegrand1_pair γ).aestronglyMeasurable)
      (Eventually.of_forall fun γ ↦ ae_of_all _ fun p ↦ by
        rw [Real.norm_of_nonneg (qpskLowIntegrand1_nonneg γ ⟨p.1, p.2⟩)]
        exact qpskLowIntegrand1_le_quadBound2D γ p)
      integrable_prodHalfGaussian_quadBound2D
      (ae_of_all _ fun p ↦ by
        simp_rw [qpskLowIntegrand1_eq_obRatio]
        refine tendsto_logb_two_one_add_zero ?_
        simpa using (tendsto_obRatioPos_atTop p.1).mul (tendsto_obRatioZero_atTop p.2))
  simpa [expectComplexGaussian_eq_integral_prod] using hdct

theorem tendsto_expectComplexGaussian_qpskLowIntegrand2_atTop :
    Tendsto (fun γ : ℝ ↦ expectComplexGaussian (qpskLowIntegrand2 γ)) atTop (𝓝 0) := by
  have hdct :=
    tendsto_integral_filter_of_dominated_convergence
      (μ := stdHalfGaussian.prod stdHalfGaussian)
      (F := fun γ (p : ℝ × ℝ) ↦ qpskLowIntegrand2 γ ⟨p.1, p.2⟩)
      (f := fun _ ↦ (0 : ℝ))
      quadBound2D
      (Eventually.of_forall fun γ ↦ (continuous_qpskLowIntegrand2_pair γ).aestronglyMeasurable)
      (Eventually.of_forall fun γ ↦ ae_of_all _ fun p ↦ by
        rw [Real.norm_of_nonneg (qpskLowIntegrand2_nonneg γ ⟨p.1, p.2⟩)]
        exact qpskLowIntegrand2_le_quadBound2D γ p)
      integrable_prodHalfGaussian_quadBound2D
      (ae_of_all _ fun p ↦ by
        simp_rw [qpskLowIntegrand2_eq_obRatio]
        refine tendsto_logb_two_one_add_zero ?_
        simpa using (tendsto_obRatioNeg_atTop p.1).mul (tendsto_obRatioZero_atTop p.2))
  simpa [expectComplexGaussian_eq_integral_prod] using hdct

theorem tendsto_expectComplexGaussian_qpskLowIntegrand3_atTop :
    Tendsto (fun γ : ℝ ↦ expectComplexGaussian (qpskLowIntegrand3 γ)) atTop (𝓝 0) := by
  have hdct :=
    tendsto_integral_filter_of_dominated_convergence
      (μ := stdHalfGaussian.prod stdHalfGaussian)
      (F := fun γ (p : ℝ × ℝ) ↦ qpskLowIntegrand3 γ ⟨p.1, p.2⟩)
      (f := fun _ ↦ (0 : ℝ))
      quadBound2D
      (Eventually.of_forall fun γ ↦ (continuous_qpskLowIntegrand3_pair γ).aestronglyMeasurable)
      (Eventually.of_forall fun γ ↦ ae_of_all _ fun p ↦ by
        rw [Real.norm_of_nonneg (qpskLowIntegrand3_nonneg γ ⟨p.1, p.2⟩)]
        exact qpskLowIntegrand3_le_quadBound2D γ p)
      integrable_prodHalfGaussian_quadBound2D
      (ae_of_all _ fun p ↦ by
        simp_rw [qpskLowIntegrand3_eq_obRatio]
        refine tendsto_logb_two_one_add_zero ?_
        simpa using (tendsto_obRatioZero_atTop p.1).mul (tendsto_obRatioPos_atTop p.2))
  simpa [expectComplexGaussian_eq_integral_prod] using hdct

theorem tendsto_expectComplexGaussian_qpskLowIntegrand4_atTop :
    Tendsto (fun γ : ℝ ↦ expectComplexGaussian (qpskLowIntegrand4 γ)) atTop (𝓝 0) := by
  have hdct :=
    tendsto_integral_filter_of_dominated_convergence
      (μ := stdHalfGaussian.prod stdHalfGaussian)
      (F := fun γ (p : ℝ × ℝ) ↦ qpskLowIntegrand4 γ ⟨p.1, p.2⟩)
      (f := fun _ ↦ (0 : ℝ))
      quadBound2D
      (Eventually.of_forall fun γ ↦ (continuous_qpskLowIntegrand4_pair γ).aestronglyMeasurable)
      (Eventually.of_forall fun γ ↦ ae_of_all _ fun p ↦ by
        rw [Real.norm_of_nonneg (qpskLowIntegrand4_nonneg γ ⟨p.1, p.2⟩)]
        exact qpskLowIntegrand4_le_quadBound2D γ p)
      integrable_prodHalfGaussian_quadBound2D
      (ae_of_all _ fun p ↦ by
        simp_rw [qpskLowIntegrand4_eq_obRatio]
        refine tendsto_logb_two_one_add_zero ?_
        simpa using (tendsto_obRatioZero_atTop p.1).mul (tendsto_obRatioNeg_atTop p.2))
  simpa [expectComplexGaussian_eq_integral_prod] using hdct

/-- **High-SNR Saturation of QPSK MLC Low-Level Mutual Information**:
As SNR $\gamma \to \infty$, the low-level mutual information $I_{LQ}(\gamma)$ of conventional QPSK
multilevel coding converges to $1$ bit/symbol. -/
theorem tendsto_qpskLowMutualInfo_atTop :
    Tendsto qpskLowMutualInfo atTop (𝓝 1) := by
  have hrew : qpskLowMutualInfo = fun γ ↦
      1 -
        (1 / 4 : ℝ) * expectComplexGaussian (qpskLowIntegrand1 γ) -
        (1 / 4 : ℝ) * expectComplexGaussian (qpskLowIntegrand2 γ) -
        (1 / 4 : ℝ) * expectComplexGaussian (qpskLowIntegrand3 γ) -
        (1 / 4 : ℝ) * expectComplexGaussian (qpskLowIntegrand4 γ) :=
    funext qpskLowMutualInfo_def
  rw [hrew]
  have h :=
    ((((tendsto_const_nhds (x := (1 : ℝ))).sub
          (tendsto_expectComplexGaussian_qpskLowIntegrand1_atTop.const_mul (1 / 4 : ℝ))).sub
        (tendsto_expectComplexGaussian_qpskLowIntegrand2_atTop.const_mul (1 / 4 : ℝ))).sub
      (tendsto_expectComplexGaussian_qpskLowIntegrand3_atTop.const_mul (1 / 4 : ℝ))).sub
    (tendsto_expectComplexGaussian_qpskLowIntegrand4_atTop.const_mul (1 / 4 : ℝ))
  simpa using h

/-- **High-SNR Saturation of 2D OB-MLC Total Mutual Information**:
As SNR $\gamma \to \infty$, the total 2D mutual information $I(\mathbf{X}; \mathbf{Z}) =
2 I_o(\gamma) + I_B(2\gamma)$ converges to $3$ bits/symbol ($1.5 \times 2$). -/
theorem tendsto_totalMutualInfo2D_atTop :
    Tendsto totalMutualInfo2D atTop (𝓝 3) := by
  have hrew : totalMutualInfo2D = fun γ ↦ 2 * totalMutualInfo1D γ :=
    funext totalMutualInfo2D_eq_two_mul_totalMutualInfo1D
  rw [hrew]
  have h := tendsto_totalMutualInfo1D_atTop.const_mul 2
  have hval : (2 : ℝ) * ((3 : ℝ) / 2) = 3 := by ring
  rwa [hval] at h

/-- **High-SNR Saturation of 2D Mutual Information Gain (Section II-B line 280, Figure 6)**:
As SNR $\gamma \to \infty$, the mutual information difference $D_T(\gamma) = 2 I_o(\gamma) -
I_{LQ}(\gamma)$ (Equation `(2-7)`) converges to $1$ bit/s/Hz, matching the bandwidth efficiency
gain of 2D OB-MLC over QPSK. -/
theorem tendsto_mutualInfoDiff2D_atTop :
    Tendsto mutualInfoDiff2D atTop (𝓝 1) := by
  have hrew : mutualInfoDiff2D = fun γ ↦ 2 * obMutualInfo γ - qpskLowMutualInfo γ :=
    funext mutualInfoDiff2D_def
  rw [hrew]
  have h := (tendsto_obMutualInfo_atTop.const_mul 2).sub
    tendsto_qpskLowMutualInfo_atTop
  have hval : (2 : ℝ) * 1 - 1 = 1 := by ring
  rwa [hval] at h

end Papers.arxiv_2105_11273
