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

public import Papers.arxiv_2105_11273.SignalScheme1D

/-!
# One-Dimensional OB-MLC Mutual Information Derivation and Chain Rule

This module formalizes the one-dimensional mutual information derivations in Section II-A
(Equations `(1-9)` through `(1-12)`) of Bingli Jiao, Mingxi Yin, and Yuli Yang,
*"Application of Opportunistic Bit to Multilevel Codes"* (`arXiv:2105.11273v2`):

* Measure-theoretic derivation of the opportunistic-bit (OB) mutual information integral
  $I(v^o; Z^i)$ and its Gaussian expectation representation $I_o(\gamma^i)$ with respect to
  $W \sim \mathcal{N}(0, 1/2)$ and kernel $f(W, a) = e^{-(W - a)^2}$ (Equations `(1-10)` and
  `(1-11)`).
* Conditional conventional-bit (CB) mutual information identity
  $I(v^c; Z^i \mid v^o) = \frac{1}{2} I(v^c; Z^i \mid v^o = 1) =
  \frac{1}{2} I_B(E^c/(\sigma^i)^2) = \frac{1}{2} I_B(2\bar{E}^i/(\sigma^i)^2)$, repairing the
  extra $\frac{1}{2}$ factor printed on the left-hand side of Equation `(1-12)`
  (`OB-MLC-new-09.tex:165`), because canonical conditional mutual information already averages
  over $v^o \in \{0, 1\}$ with weight $\frac{1}{2}$.
* Chain-rule decomposition of overall one-dimensional mutual information
  $I(X^i; Z^i) = I(v^o; Z^i) + I(v^c; Z^i \mid v^o) = I(v^o; Z^i) +
  \frac{1}{2} I(v^c; Z^i \mid v^o = 1) = I_o(\gamma^i) + \frac{1}{2} I_B(2\gamma^i)$, repairing
  the extra $\frac{1}{2}$ factor printed before $I(v^c; Z^i \mid v^o)$ in Equation `(1-9)`
  (`OB-MLC-new-09.tex:141`), together with an explicit counterexample refuting the literal
  printed Equations `(1-9)` and `(1-12)` for all $A > 0, \sigma > 0$, and the 1D mutual
  information gain over conventional BPSK (Figure 3).

## Main declarations

* `Papers.arxiv_2105_11273.obMutualInfoIntegral`, `Papers.arxiv_2105_11273.obMutualInfo`,
  `Papers.arxiv_2105_11273.obMutualInfoIntegral_eq_obMutualInfo`: Measure-theoretic proof of
  Equation `(1-10)` equating the Shannon mutual information integral $I(v^o; Z^i)$ to the
  $\mathcal{N}(0, 1/2)$ expectation formula $I_o(\gamma^i)$.
* `Papers.arxiv_2105_11273.bpskMutualInfo`: Conventional BPSK mutual information $I_B(\gamma)$.
* `Papers.arxiv_2105_11273.cbCondMutualInfoIntegral`,
  `Papers.arxiv_2105_11273.cbCondMutualInfoIntegral_eq_half_bpskMutualInfo`,
  `Papers.arxiv_2105_11273.cbCondMutualInfoIntegral_pos`: Canonical conditional CB mutual
  information $I(v^c; Z^i \mid v^o) = \frac{1}{2} I(v^c; Z^i \mid v^o = 1)$, its repaired
  Equation `(1-12)` identity $\frac{1}{2} I_B(2\gamma^i)$, and its strict positivity for
  $A > 0, \sigma > 0$.
* `Papers.arxiv_2105_11273.marginalPDF1D`,
  `Papers.arxiv_2105_11273.totalMutualInfo1DIntegral`,
  `Papers.arxiv_2105_11273.totalMutualInfo1DIntegral_eq_ob_add_cb`,
  `Papers.arxiv_2105_11273.totalMutualInfo1D_chain_rule`: Marginal density, genuine 1D Shannon
  mutual information integral, and repaired chain-rule decomposition of $I(X^i; Z^i)$
  (Equation `(1-9)`).
* `Papers.arxiv_2105_11273.literal_eq_1_9_and_1_12_integral_false`: Refutation of the literal
  printed Equations `(1-9)` and `(1-12)` with an extra $\frac{1}{2}$ factor for all
  $A > 0, \sigma > 0$.
* `Papers.arxiv_2105_11273.mutualInfoDiff1D`: 1D mutual information gain over conventional BPSK.
-/

@[expose] public section

namespace Papers.arxiv_2105_11273

open MeasureTheory ProbabilityTheory Real
open scoped NNReal

/-! ### Section II-A: OB Mutual Information and Gaussian Expectation (Equation 1-10) -/

/-- Definition of the OB mutual information integral $I(v^o; Z^i)$ from the first two lines of
Equation `(1-10)`:
$$I(v^o; Z^i) = \log_2 2 - \frac{1}{2} \sum_{v^o \in \{0, 1\}} \int_{\mathbb{R}}
  p(z^i \mid v^o) \log_2 \frac{\sum_{v_l^o \in \{0, 1\}} p(z^i \mid v_l^o)}{p(z^i \mid v^o)}
  \, dz^i.$$ -/
noncomputable def obMutualInfoIntegral (A σ : ℝ) : ℝ :=
  logb 2 2 -
    (1 / 2 : ℝ) *
      ∑ vo : Fin 2,
        ∫ z, obCondPDF1D A σ vo z *
          logb 2 ((∑ vl : Fin 2, obCondPDF1D A σ vl z) / obCondPDF1D A σ vo z)

theorem obMutualInfoIntegral_def (A σ : ℝ) :
    obMutualInfoIntegral A σ =
      logb 2 2 -
        (1 / 2 : ℝ) *
          ∑ vo : Fin 2,
            ∫ z, obCondPDF1D A σ vo z *
              logb 2 ((∑ vl : Fin 2, obCondPDF1D A σ vl z) / obCondPDF1D A σ vo z) := rfl

/-- First expectation integrand of $I_o(\gamma^i)$ (for $v^o = 0$, line 152 of
Equation `(1-10)`). -/
noncomputable def obIntegrandZero (γ w : ℝ) : ℝ :=
  logb 2 (1 + (gaussianKernel w (√γ) + gaussianKernel w (-√γ)) / (2 * gaussianKernel w 0))

theorem obIntegrandZero_def (γ w : ℝ) :
    obIntegrandZero γ w =
      logb 2 (1 + (gaussianKernel w (√γ) + gaussianKernel w (-√γ)) / (2 * gaussianKernel w 0)) :=
  rfl

/-- Second expectation integrand of $I_o(\gamma^i)$ (for $v^o = 1, x^i = +A$, line 153 of
Equation `(1-10)`). -/
noncomputable def obIntegrandPos (γ w : ℝ) : ℝ :=
  logb 2 (1 + 2 * gaussianKernel w (-√γ) / (gaussianKernel w 0 + gaussianKernel w (-2 * √γ)))

theorem obIntegrandPos_def (γ w : ℝ) :
    obIntegrandPos γ w =
      logb 2 (1 + 2 * gaussianKernel w (-√γ) / (gaussianKernel w 0 + gaussianKernel w (-2 * √γ))) :=
  rfl

/-- Third expectation integrand of $I_o(\gamma^i)$ (for $v^o = 1, x^i = -A$, line 154 of
Equation `(1-10)`). -/
noncomputable def obIntegrandNeg (γ w : ℝ) : ℝ :=
  logb 2 (1 + 2 * gaussianKernel w (√γ) / (gaussianKernel w 0 + gaussianKernel w (2 * √γ)))

theorem obIntegrandNeg_def (γ w : ℝ) :
    obIntegrandNeg γ w =
      logb 2 (1 + 2 * gaussianKernel w (√γ) / (gaussianKernel w 0 + gaussianKernel w (2 * √γ))) :=
  rfl

/-- The Gaussian expectation representation $I_o(\gamma^i)$ of the OB mutual information from
lines 151-155 of Equation `(1-10)`. -/
noncomputable def obMutualInfo (γ : ℝ) : ℝ :=
  logb 2 2 -
    (1 / 2 : ℝ) * expectHalfGaussian (obIntegrandZero γ) -
    (1 / 4 : ℝ) * expectHalfGaussian (obIntegrandPos γ) -
    (1 / 4 : ℝ) * expectHalfGaussian (obIntegrandNeg γ)

theorem obMutualInfo_def (γ : ℝ) :
    obMutualInfo γ =
      logb 2 2 -
        (1 / 2 : ℝ) * expectHalfGaussian (obIntegrandZero γ) -
        (1 / 4 : ℝ) * expectHalfGaussian (obIntegrandPos γ) -
        (1 / 4 : ℝ) * expectHalfGaussian (obIntegrandNeg γ) := rfl

/-- By symmetry $W \stackrel{d}{=} -W$ of $W \sim \mathcal{N}(0, 1/2)$, the two
$\frac{1}{4}$-weighted expectations in Equation `(1-10)` are equal. -/
theorem expectHalfGaussian_obIntegrandNeg_eq_pos (γ : ℝ) :
    expectHalfGaussian (obIntegrandNeg γ) = expectHalfGaussian (obIntegrandPos γ) := by
  rw [← expectHalfGaussian_neg (obIntegrandNeg γ)]
  congr 1 with w
  simp only [obIntegrandNeg, obIntegrandPos]
  have h1 : gaussianKernel (-w) (√γ) = gaussianKernel w (-√γ) := by
    simpa using gaussianKernel_neg_both w (-√γ)
  have h2 : gaussianKernel (-w) 0 = gaussianKernel w 0 := by
    simp
  have h3 : gaussianKernel (-w) (2 * √γ) = gaussianKernel w (-2 * √γ) := by
    have := gaussianKernel_neg_both w (-2 * √γ)
    simpa [neg_mul] using this
  rw [h1, h2, h3]

/-- Uniform domination bound for the OB and BPSK log-integrands: for every $w \in \mathbb{R}$,
$\log_2(1 + 2 e^{w^2}) \le 2 + w^2 / \ln 2$. -/
private theorem logb_two_one_add_le_quad {x : ℝ} (hx : 0 ≤ x) (w : ℝ) (hxw : x ≤ 2 * exp (w ^ 2)) :
    logb 2 (1 + x) ≤ 2 + w ^ 2 / log 2 := by
  have h1 : 1 + x ≤ 2 * (2 * exp (w ^ 2)) := by
    have : (1 : ℝ) ≤ 2 * exp (w ^ 2) := by
      have := one_le_exp (sq_nonneg w)
      linarith
    linarith
  have h2 : logb 2 (1 + x) ≤ logb 2 (2 * (2 * exp (w ^ 2))) :=
    (logb_le_logb one_lt_two (by linarith) (by positivity)).mpr h1
  refine h2.trans (le_of_eq ?_)
  have hlog2 : logb 2 2 = 1 := by
    rw [logb, div_self (log_pos one_lt_two).ne']
  rw [logb_mul two_ne_zero (by positivity), logb_mul two_ne_zero (exp_pos _).ne',
    hlog2, logb, log_exp]
  ring

theorem obIntegrandZero_nonneg (γ w : ℝ) : 0 ≤ obIntegrandZero γ w := by
  unfold obIntegrandZero
  refine logb_nonneg one_lt_two ?_
  have h1 := gaussianKernel_nonneg w (√γ)
  have h2 := gaussianKernel_nonneg w (-√γ)
  have h3 := gaussianKernel_pos w 0
  have : 0 ≤ (gaussianKernel w (√γ) + gaussianKernel w (-√γ)) / (2 * gaussianKernel w 0) :=
    div_nonneg (by linarith) (by linarith)
  linarith

theorem obIntegrandZero_le_bound (γ w : ℝ) :
    obIntegrandZero γ w ≤ 2 + w ^ 2 / log 2 := by
  refine logb_two_one_add_le_quad ?_ w ?_
  · exact div_nonneg (add_nonneg (gaussianKernel_nonneg _ _) (gaussianKernel_nonneg _ _))
      (mul_nonneg zero_le_two (gaussianKernel_nonneg _ _))
  · have h1 := gaussianKernel_le_one w (√γ)
    have h2 := gaussianKernel_le_one w (-√γ)
    have h3 : gaussianKernel w 0 = exp (-w ^ 2) := gaussianKernel_zero_right w
    rw [h3]
    calc
      (gaussianKernel w (√γ) + gaussianKernel w (-√γ)) / (2 * exp (-w ^ 2)) ≤
        (1 + 1) / (2 * exp (-w ^ 2)) :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ = exp (w ^ 2) := by
        rw [exp_neg]
        field_simp
        ring
      _ ≤ 2 * exp (w ^ 2) := by
        have := exp_pos (w ^ 2)
        linarith

theorem obIntegrandPos_nonneg (γ w : ℝ) : 0 ≤ obIntegrandPos γ w := by
  unfold obIntegrandPos
  refine logb_nonneg one_lt_two ?_
  have h1 := gaussianKernel_nonneg w (-√γ)
  have h2 := gaussianKernel_pos w 0
  have h3 := gaussianKernel_nonneg w (-2 * √γ)
  have : 0 ≤ 2 * gaussianKernel w (-√γ) / (gaussianKernel w 0 + gaussianKernel w (-2 * √γ)) :=
    div_nonneg (by linarith) (by linarith)
  linarith

theorem obIntegrandPos_le_bound (γ w : ℝ) :
    obIntegrandPos γ w ≤ 2 + w ^ 2 / log 2 := by
  refine logb_two_one_add_le_quad ?_ w ?_
  · exact div_nonneg (mul_nonneg zero_le_two (gaussianKernel_nonneg _ _))
      (add_nonneg (gaussianKernel_nonneg _ _) (gaussianKernel_nonneg _ _))
  · have h1 := gaussianKernel_le_one w (-√γ)
    have h2 := gaussianKernel_pos w 0
    have h3 := gaussianKernel_nonneg w (-2 * √γ)
    calc
      2 * gaussianKernel w (-√γ) / (gaussianKernel w 0 + gaussianKernel w (-2 * √γ)) ≤
        (2 * 1) / gaussianKernel w 0 := by
        refine div_le_div₀ (by positivity) (by linarith) h2 (by linarith)
      _ = 2 * exp (w ^ 2) := by
        rw [gaussianKernel_zero_right, exp_neg]
        field_simp

theorem obIntegrandNeg_nonneg (γ w : ℝ) : 0 ≤ obIntegrandNeg γ w := by
  unfold obIntegrandNeg
  refine logb_nonneg one_lt_two ?_
  have h1 := gaussianKernel_nonneg w (√γ)
  have h2 := gaussianKernel_pos w 0
  have h3 := gaussianKernel_nonneg w (2 * √γ)
  have : 0 ≤ 2 * gaussianKernel w (√γ) / (gaussianKernel w 0 + gaussianKernel w (2 * √γ)) :=
    div_nonneg (by linarith) (by linarith)
  linarith

theorem obIntegrandNeg_le_bound (γ w : ℝ) :
    obIntegrandNeg γ w ≤ 2 + w ^ 2 / log 2 := by
  refine logb_two_one_add_le_quad ?_ w ?_
  · exact div_nonneg (mul_nonneg zero_le_two (gaussianKernel_nonneg _ _))
      (add_nonneg (gaussianKernel_nonneg _ _) (gaussianKernel_nonneg _ _))
  · have h1 := gaussianKernel_le_one w (√γ)
    have h2 := gaussianKernel_pos w 0
    have h3 := gaussianKernel_nonneg w (2 * √γ)
    calc
      2 * gaussianKernel w (√γ) / (gaussianKernel w 0 + gaussianKernel w (2 * √γ)) ≤
        (2 * 1) / gaussianKernel w 0 := by
        refine div_le_div₀ (by positivity) (by linarith) h2 (by linarith)
      _ = 2 * exp (w ^ 2) := by
        rw [gaussianKernel_zero_right, exp_neg]
        field_simp

/-- The quadratic envelope $w \mapsto 2 + w^2 / \ln 2$ is integrable against
$\mathrm{gaussianPDFReal}(0, 1/2)$. -/
theorem integrable_pdf_mul_quad_bound :
    Integrable (fun w : ℝ ↦ gaussianPDFReal 0 (1 / 2 : ℝ≥0) w * (2 + w ^ 2 / log 2)) := by
  have h1 : Integrable (fun w : ℝ ↦ gaussianPDFReal 0 (1 / 2 : ℝ≥0) w * 2) :=
    (integrable_gaussianPDFReal 0 (1 / 2 : ℝ≥0)).mul_const 2
  have h2 : Integrable (fun w : ℝ ↦ gaussianPDFReal 0 (1 / 2 : ℝ≥0) w * (w ^ 2 / log 2)) := by
    have hpow : Integrable (fun w : ℝ ↦ w ^ (2 : ℝ) * exp (-(1 : ℝ) * w ^ 2)) :=
      integrable_rpow_mul_exp_neg_mul_sq zero_lt_one (by norm_num)
    have hrew :
        (fun w : ℝ ↦ gaussianPDFReal 0 (1 / 2 : ℝ≥0) w * (w ^ 2 / log 2)) =
          fun w : ℝ ↦ ((√π)⁻¹ / log 2) * (w ^ (2 : ℝ) * exp (-(1 : ℝ) * w ^ 2)) := by
      ext w
      rw [gaussianPDFReal_zero_half, Real.rpow_two, neg_one_mul]
      ring
    rw [hrew]
    exact hpow.const_mul _
  refine (h1.add h2).congr (ae_of_all _ fun w ↦ ?_)
  simp [Pi.add_apply, mul_add]

theorem integrable_stdHalfGaussian_quad_bound :
    Integrable (fun w : ℝ ↦ 2 + w ^ 2 / log 2) stdHalfGaussian := by
  rw [stdHalfGaussian_def, gaussianReal_of_var_ne_zero 0 half_nnreal_ne_zero,
    integrable_withDensity_iff (measurable_gaussianPDF _ _)
      (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)]
  refine integrable_pdf_mul_quad_bound.congr (ae_of_all _ fun w ↦ ?_)
  simp [toReal_gaussianPDF, mul_comm]

private theorem continuous_obIntegrandPos (γ : ℝ) : Continuous (obIntegrandPos γ) := by
  unfold obIntegrandPos
  simp_rw [gaussianKernel_def]
  refine Continuous.logb (continuous_const.add ?_) (fun w ↦ ?_)
  · exact Continuous.div (by fun_prop) (by fun_prop) (fun w ↦ by positivity)
  · have h1 : 0 ≤ 2 * exp (-(w - -√γ) ^ 2) / (exp (-(w - 0) ^ 2) + exp (-(w - -2 * √γ) ^ 2)) := by
      positivity
    linarith

private theorem continuous_obIntegrandNeg (γ : ℝ) : Continuous (obIntegrandNeg γ) := by
  unfold obIntegrandNeg
  simp_rw [gaussianKernel_def]
  refine Continuous.logb (continuous_const.add ?_) (fun w ↦ ?_)
  · exact Continuous.div (by fun_prop) (by fun_prop) (fun w ↦ by positivity)
  · have h1 : 0 ≤ 2 * exp (-(w - √γ) ^ 2) / (exp (-(w - 0) ^ 2) + exp (-(w - 2 * √γ) ^ 2)) := by
      positivity
    linarith

private theorem continuous_obIntegrandZero (γ : ℝ) : Continuous (obIntegrandZero γ) := by
  unfold obIntegrandZero
  simp_rw [gaussianKernel_def]
  refine Continuous.logb (continuous_const.add ?_) (fun w ↦ ?_)
  · exact Continuous.div (by fun_prop) (by fun_prop) (fun w ↦ by positivity)
  · have h1 : 0 ≤ (exp (-(w - √γ) ^ 2) + exp (-(w - -√γ) ^ 2)) / (2 * exp (-(w - 0) ^ 2)) := by
      positivity
    linarith

theorem integrable_stdHalfGaussian_obIntegrandZero (γ : ℝ) :
    Integrable (obIntegrandZero γ) stdHalfGaussian := by
  refine integrable_stdHalfGaussian_quad_bound.mono'
    (continuous_obIntegrandZero γ).aestronglyMeasurable ?_
  filter_upwards with w
  rw [Real.norm_of_nonneg (obIntegrandZero_nonneg γ w)]
  exact obIntegrandZero_le_bound γ w

theorem integrable_stdHalfGaussian_obIntegrandPos (γ : ℝ) :
    Integrable (obIntegrandPos γ) stdHalfGaussian := by
  refine integrable_stdHalfGaussian_quad_bound.mono'
    (continuous_obIntegrandPos γ).aestronglyMeasurable ?_
  filter_upwards with w
  rw [Real.norm_of_nonneg (obIntegrandPos_nonneg γ w)]
  exact obIntegrandPos_le_bound γ w

theorem integrable_stdHalfGaussian_obIntegrandNeg (γ : ℝ) :
    Integrable (obIntegrandNeg γ) stdHalfGaussian := by
  refine integrable_stdHalfGaussian_quad_bound.mono'
    (continuous_obIntegrandNeg γ).aestronglyMeasurable ?_
  filter_upwards with w
  rw [Real.norm_of_nonneg (obIntegrandNeg_nonneg γ w)]
  exact obIntegrandNeg_le_bound γ w

/-- Pointwise evaluation of the log-ratio $\log_2((p(z \mid 0) + p(z \mid 1))/p(z \mid 0))$
at $z = \sqrt{2}\sigma w$ in terms of `obIntegrandZero (snr1D A σ) w`. -/
private theorem log_ratio_zero_shift_scale {A σ : ℝ} (hA : 0 ≤ A) (hσ : 0 < σ) (w : ℝ) :
    logb 2 ((obCondPDF1D A σ 0 (0 + √2 * σ * w) + obCondPDF1D A σ 1 (0 + √2 * σ * w)) /
        obCondPDF1D A σ 0 (0 + √2 * σ * w)) =
      obIntegrandZero (snr1D A σ) w := by
  rw [zero_add, obCondPDF1D_zero, obCondPDF1D_one, obIntegrandZero]
  have h0pos : 0 < gaussianPDFReal 0 (noiseVarNNReal σ) (√2 * σ * w) :=
    gaussianPDFReal_pos 0 (noiseVarNNReal σ) _ (noiseVarNNReal_ne_zero hσ.ne')
  rw [add_div, div_self h0pos.ne']
  congr 2
  rw [gaussianPDFReal_scale_eq_gaussianKernel hσ 0 w,
    gaussianPDFReal_scale_eq_gaussianKernel hσ A w,
    gaussianPDFReal_scale_eq_gaussianKernel hσ (-A) w,
    zero_div, neg_div, ← sqrt_snr1D hA hσ]
  have hc : (√(2 * π * σ ^ 2))⁻¹ ≠ 0 := by
    have : 0 < 2 * π * σ ^ 2 := by positivity
    positivity
  calc
    ((√(2 * π * σ ^ 2))⁻¹ * gaussianKernel w (√(snr1D A σ)) +
        (√(2 * π * σ ^ 2))⁻¹ * gaussianKernel w (-√(snr1D A σ))) / 2 /
      ((√(2 * π * σ ^ 2))⁻¹ * gaussianKernel w 0) =
      ((√(2 * π * σ ^ 2))⁻¹ *
        (gaussianKernel w (√(snr1D A σ)) + gaussianKernel w (-√(snr1D A σ)))) /
      ((√(2 * π * σ ^ 2))⁻¹ * (2 * gaussianKernel w 0)) := by ring
    _ = (gaussianKernel w (√(snr1D A σ)) + gaussianKernel w (-√(snr1D A σ))) /
        (2 * gaussianKernel w 0) :=
      mul_div_mul_left _ _ hc

/-- Pointwise evaluation of the log-ratio $\log_2((p(z \mid 0) + p(z \mid 1))/p(z \mid 1))$
at $z = A + \sqrt{2}\sigma w$ in terms of `obIntegrandPos (snr1D A σ) w`. -/
private theorem log_ratio_one_pos_shift_scale {A σ : ℝ} (hA : 0 ≤ A) (hσ : 0 < σ) (w : ℝ) :
    logb 2 ((obCondPDF1D A σ 0 (A + √2 * σ * w) + obCondPDF1D A σ 1 (A + √2 * σ * w)) /
        obCondPDF1D A σ 1 (A + √2 * σ * w)) =
      obIntegrandPos (snr1D A σ) w := by
  have h1pos : 0 < obCondPDF1D A σ 1 (A + √2 * σ * w) := obCondPDF1D_pos A hσ.ne' 1 _
  rw [add_div, div_self h1pos.ne', add_comm _ 1, obIntegrandPos]
  congr 2
  rw [obCondPDF1D_zero, obCondPDF1D_one]
  have hA_eq : A = √2 * σ * √(snr1D A σ) := by
    rw [sqrt_snr1D hA hσ]
    have : √2 * σ ≠ 0 := (mul_pos (Real.sqrt_pos.mpr zero_lt_two) hσ).ne'
    field_simp
  have hz : A + √2 * σ * w = √2 * σ * (w + √(snr1D A σ)) := by
    conv_lhs => rw [hA_eq]
    ring
  rw [hz,
    gaussianPDFReal_scale_eq_gaussianKernel hσ 0 (w + √(snr1D A σ)),
    gaussianPDFReal_scale_eq_gaussianKernel hσ A (w + √(snr1D A σ)),
    gaussianPDFReal_scale_eq_gaussianKernel hσ (-A) (w + √(snr1D A σ)),
    zero_div, neg_div, ← sqrt_snr1D hA hσ]
  have hk0 : gaussianKernel (w + √(snr1D A σ)) 0 = gaussianKernel w (-√(snr1D A σ)) := by
    simp only [gaussianKernel_def]
    congr 2
    ring
  have hkA : gaussianKernel (w + √(snr1D A σ)) (√(snr1D A σ)) = gaussianKernel w 0 := by
    simp only [gaussianKernel_def]
    congr 2
    ring
  have hkNegA :
      gaussianKernel (w + √(snr1D A σ)) (-√(snr1D A σ)) =
        gaussianKernel w (-2 * √(snr1D A σ)) := by
    simp only [gaussianKernel_def]
    congr 2
    ring
  rw [hk0, hkA, hkNegA, div_div_eq_mul_div]
  have hc : (√(2 * π * σ ^ 2))⁻¹ ≠ 0 := by
    have : 0 < 2 * π * σ ^ 2 := by positivity
    positivity
  calc
    (√(2 * π * σ ^ 2))⁻¹ * gaussianKernel w (-√(snr1D A σ)) * 2 /
      ((√(2 * π * σ ^ 2))⁻¹ * gaussianKernel w 0 +
        (√(2 * π * σ ^ 2))⁻¹ * gaussianKernel w (-2 * √(snr1D A σ))) =
      ((√(2 * π * σ ^ 2))⁻¹ * (2 * gaussianKernel w (-√(snr1D A σ)))) /
      ((√(2 * π * σ ^ 2))⁻¹ *
        (gaussianKernel w 0 + gaussianKernel w (-2 * √(snr1D A σ)))) := by ring
    _ = 2 * gaussianKernel w (-√(snr1D A σ)) /
        (gaussianKernel w 0 + gaussianKernel w (-2 * √(snr1D A σ))) :=
      mul_div_mul_left _ _ hc

/-- Pointwise evaluation of the log-ratio $\log_2((p(z \mid 0) + p(z \mid 1))/p(z \mid 1))$
at $z = -A + \sqrt{2}\sigma w$ in terms of `obIntegrandNeg (snr1D A σ) w`. -/
private theorem log_ratio_one_neg_shift_scale {A σ : ℝ} (hA : 0 ≤ A) (hσ : 0 < σ) (w : ℝ) :
    logb 2 ((obCondPDF1D A σ 0 (-A + √2 * σ * w) + obCondPDF1D A σ 1 (-A + √2 * σ * w)) /
        obCondPDF1D A σ 1 (-A + √2 * σ * w)) =
      obIntegrandNeg (snr1D A σ) w := by
  have h1pos : 0 < obCondPDF1D A σ 1 (-A + √2 * σ * w) := obCondPDF1D_pos A hσ.ne' 1 _
  rw [add_div, div_self h1pos.ne', add_comm _ 1, obIntegrandNeg]
  congr 2
  rw [obCondPDF1D_zero, obCondPDF1D_one]
  have hA_eq : A = √2 * σ * √(snr1D A σ) := by
    rw [sqrt_snr1D hA hσ]
    have : √2 * σ ≠ 0 := (mul_pos (Real.sqrt_pos.mpr zero_lt_two) hσ).ne'
    field_simp
  have hz : -A + √2 * σ * w = √2 * σ * (w - √(snr1D A σ)) := by
    conv_lhs => rw [hA_eq]
    ring
  rw [hz,
    gaussianPDFReal_scale_eq_gaussianKernel hσ 0 (w - √(snr1D A σ)),
    gaussianPDFReal_scale_eq_gaussianKernel hσ A (w - √(snr1D A σ)),
    gaussianPDFReal_scale_eq_gaussianKernel hσ (-A) (w - √(snr1D A σ)),
    zero_div, neg_div, ← sqrt_snr1D hA hσ]
  have hk0 : gaussianKernel (w - √(snr1D A σ)) 0 = gaussianKernel w (√(snr1D A σ)) := by
    simp only [gaussianKernel_def]
    congr 2
    ring
  have hkA :
      gaussianKernel (w - √(snr1D A σ)) (√(snr1D A σ)) =
        gaussianKernel w (2 * √(snr1D A σ)) := by
    simp only [gaussianKernel_def]
    congr 2
    ring
  have hkNegA : gaussianKernel (w - √(snr1D A σ)) (-√(snr1D A σ)) = gaussianKernel w 0 := by
    simp only [gaussianKernel_def]
    congr 2
    ring
  rw [hk0, hkA, hkNegA, div_div_eq_mul_div]
  have hc : (√(2 * π * σ ^ 2))⁻¹ ≠ 0 := by
    have : 0 < 2 * π * σ ^ 2 := by positivity
    positivity
  calc
    (√(2 * π * σ ^ 2))⁻¹ * gaussianKernel w (√(snr1D A σ)) * 2 /
      ((√(2 * π * σ ^ 2))⁻¹ * gaussianKernel w (2 * √(snr1D A σ)) +
        (√(2 * π * σ ^ 2))⁻¹ * gaussianKernel w 0) =
      ((√(2 * π * σ ^ 2))⁻¹ * (2 * gaussianKernel w (√(snr1D A σ)))) /
      ((√(2 * π * σ ^ 2))⁻¹ *
        (gaussianKernel w 0 + gaussianKernel w (2 * √(snr1D A σ)))) := by ring
    _ = 2 * gaussianKernel w (√(snr1D A σ)) /
        (gaussianKernel w 0 + gaussianKernel w (2 * √(snr1D A σ))) :=
      mul_div_mul_left _ _ hc

/-- Helper lemma: if `f ∘ (fun w ↦ μ + √2 * σ * w)` is integrable against `stdHalfGaussian`,
then `fun z ↦ gaussianPDFReal μ (noiseVarNNReal σ) z * f z` is Lebesgue integrable on `ℝ`. -/
private theorem integrable_gaussianPDFReal_mul_of_expectHalfGaussian (μ : ℝ) {σ : ℝ} (hσ : 0 < σ)
    {f : ℝ → ℝ} (hf : Integrable (fun w ↦ f (μ + √2 * σ * w)) stdHalfGaussian) :
    Integrable (fun z ↦ gaussianPDFReal μ (noiseVarNNReal σ) z * f z) := by
  rw [stdHalfGaussian_def, gaussianReal_of_var_ne_zero 0 half_nnreal_ne_zero,
    integrable_withDensity_iff (measurable_gaussianPDF _ _)
      (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)] at hf
  simp only [toReal_gaussianPDF] at hf
  have hpos : √2 * σ ≠ 0 := (mul_pos (Real.sqrt_pos.mpr zero_lt_two) hσ).ne'
  have h1 :
      Integrable (fun w ↦ gaussianPDFReal μ (noiseVarNNReal σ) (μ + √2 * σ * w) *
        f (μ + √2 * σ * w)) := by
    have := hf.const_mul (√2 * σ)⁻¹
    refine this.congr (ae_of_all _ fun w ↦ ?_)
    have hscale := mul_gaussianPDFReal_shift_scale μ hσ w
    have hscale' :
        gaussianPDFReal μ (noiseVarNNReal σ) (μ + √2 * σ * w) =
          (√2 * σ)⁻¹ * gaussianPDFReal 0 (1 / 2 : ℝ≥0) w := by
      rw [← hscale, inv_mul_cancel_left₀ hpos]
    simp only [hscale']
    ring
  have h2 :
      Integrable (fun u ↦ gaussianPDFReal μ (noiseVarNNReal σ) (μ + u) * f (μ + u)) :=
    (integrable_comp_mul_left_iff
      (fun u ↦ gaussianPDFReal μ (noiseVarNNReal σ) (μ + u) * f (μ + u)) hpos).mp h1
  refine (h2.comp_sub_right μ).congr (ae_of_all _ fun z ↦ ?_)
  simp

/-- **Equation `(1-10)` (Derivation of the OB Mutual Information Expectation Formula)**:
For any BPSK amplitude $A \ge 0$ and in-phase noise standard deviation $\sigma > 0$, the Shannon
mutual information integral $I(v^o; Z^i)$ equals the Gaussian expectation representation
$I_o(\gamma^i)$ with $\gamma^i = \bar{E}^i / \sigma^2 = A^2 / (2\sigma^2)$. -/
theorem obMutualInfoIntegral_eq_obMutualInfo {A σ : ℝ} (hA : 0 ≤ A) (hσ : 0 < σ) :
    obMutualInfoIntegral A σ = obMutualInfo (snr1D A σ) := by
  rw [obMutualInfoIntegral, obMutualInfo]
  simp only [Fin.sum_univ_two, Fin.isValue]
  let hLog0 : ℝ → ℝ := fun z ↦
    logb 2 ((obCondPDF1D A σ 0 z + obCondPDF1D A σ 1 z) / obCondPDF1D A σ 0 z)
  let hLog1 : ℝ → ℝ := fun z ↦
    logb 2 ((obCondPDF1D A σ 0 z + obCondPDF1D A σ 1 z) / obCondPDF1D A σ 1 z)
  have hTerm0 :
      (∫ z, obCondPDF1D A σ 0 z * hLog0 z) =
        expectHalfGaussian (obIntegrandZero (snr1D A σ)) := by
    simp only [obCondPDF1D_zero]
    rw [integral_gaussianPDFReal_eq_expectHalfGaussian 0 hσ hLog0]
    congr 1 with w
    exact log_ratio_zero_shift_scale hA hσ w
  have hIntA : Integrable (fun z ↦ gaussianPDFReal A (noiseVarNNReal σ) z * hLog1 z) := by
    refine integrable_gaussianPDFReal_mul_of_expectHalfGaussian A hσ ?_
    have hEq : (fun w ↦ hLog1 (A + √2 * σ * w)) = obIntegrandPos (snr1D A σ) := by
      ext w
      exact log_ratio_one_pos_shift_scale hA hσ w
    rw [hEq]
    exact integrable_stdHalfGaussian_obIntegrandPos (snr1D A σ)
  have hIntNegA : Integrable (fun z ↦ gaussianPDFReal (-A) (noiseVarNNReal σ) z * hLog1 z) := by
    refine integrable_gaussianPDFReal_mul_of_expectHalfGaussian (-A) hσ ?_
    have hEq : (fun w ↦ hLog1 (-A + √2 * σ * w)) = obIntegrandNeg (snr1D A σ) := by
      ext w
      exact log_ratio_one_neg_shift_scale hA hσ w
    rw [hEq]
    exact integrable_stdHalfGaussian_obIntegrandNeg (snr1D A σ)
  have hTerm1 :
      (∫ z, obCondPDF1D A σ 1 z * hLog1 z) =
        (1 / 2 : ℝ) * expectHalfGaussian (obIntegrandPos (snr1D A σ)) +
        (1 / 2 : ℝ) * expectHalfGaussian (obIntegrandNeg (snr1D A σ)) := by
    have hSplit :
        (fun z ↦ obCondPDF1D A σ 1 z * hLog1 z) =
          fun z ↦ (1 / 2 : ℝ) * (gaussianPDFReal A (noiseVarNNReal σ) z * hLog1 z) +
            (1 / 2 : ℝ) * (gaussianPDFReal (-A) (noiseVarNNReal σ) z * hLog1 z) := by
      ext z
      rw [obCondPDF1D_one]
      ring
    rw [hSplit, integral_add (hIntA.const_mul _) (hIntNegA.const_mul _),
      integral_const_mul, integral_const_mul,
      integral_gaussianPDFReal_eq_expectHalfGaussian A hσ hLog1,
      integral_gaussianPDFReal_eq_expectHalfGaussian (-A) hσ hLog1]
    congr 2
    · congr 1 with w
      exact log_ratio_one_pos_shift_scale hA hσ w
    · congr 1 with w
      exact log_ratio_one_neg_shift_scale hA hσ w
  change logb 2 2 - (1 / 2 : ℝ) * ((∫ z, obCondPDF1D A σ 0 z * hLog0 z) +
    (∫ z, obCondPDF1D A σ 1 z * hLog1 z)) = _
  rw [hTerm0, hTerm1]
  ring

/-! ### Conditional CB Mutual Information $I_B$ and 1D Chain Rule (Equations 1-9 and 1-12) -/

/-- The integrand $\log_2(1 + f(w, -\sqrt{2\gamma}) / f(w, 0))$ of the conventional BPSK mutual
information at SNR $\gamma = E_b / \sigma^2$. -/
noncomputable def bpskIntegrand (γ w : ℝ) : ℝ :=
  logb 2 (1 + gaussianKernel w (-√(2 * γ)) / gaussianKernel w 0)

theorem bpskIntegrand_def (γ w : ℝ) :
    bpskIntegrand γ w = logb 2 (1 + gaussianKernel w (-√(2 * γ)) / gaussianKernel w 0) := rfl

/-- Conventional BPSK mutual information $I_B(\gamma)$ at symbol-energy-to-noise-variance ratio
$\gamma = E / \sigma^2$, expressed as a Gaussian expectation with respect to
$W \sim \mathcal{N}(0, 1/2)$ (Equation `(1-12)`):
$$I_B(\gamma) = \log_2 2
  - \mathbb{E}_W\left[\log_2\left(1 + \frac{f(W, -\sqrt{2\gamma})}{f(W, 0)}\right)\right].$$ -/
noncomputable def bpskMutualInfo (γ : ℝ) : ℝ :=
  logb 2 2 - expectHalfGaussian (bpskIntegrand γ)

theorem bpskMutualInfo_def (γ : ℝ) :
    bpskMutualInfo γ = logb 2 2 - expectHalfGaussian (bpskIntegrand γ) := rfl

theorem bpskIntegrand_nonneg (γ w : ℝ) : 0 ≤ bpskIntegrand γ w := by
  unfold bpskIntegrand
  refine logb_nonneg one_lt_two ?_
  have := div_nonneg (gaussianKernel_nonneg w (-√(2 * γ))) (gaussianKernel_nonneg w 0)
  linarith

theorem bpskIntegrand_le_bound (γ w : ℝ) :
    bpskIntegrand γ w ≤ 2 + w ^ 2 / log 2 := by
  refine logb_two_one_add_le_quad ?_ w ?_
  · exact div_nonneg (gaussianKernel_nonneg _ _) (gaussianKernel_nonneg _ _)
  · have h1 := gaussianKernel_le_one w (-√(2 * γ))
    have h2 := gaussianKernel_pos w 0
    calc
      gaussianKernel w (-√(2 * γ)) / gaussianKernel w 0 ≤ 1 / gaussianKernel w 0 :=
        div_le_div_of_nonneg_right h1 h2.le
      _ = exp (w ^ 2) := by
        rw [gaussianKernel_zero_right, exp_neg]
        field_simp
      _ ≤ 2 * exp (w ^ 2) := by
        have := exp_pos (w ^ 2)
        linarith

private theorem continuous_bpskIntegrand (γ : ℝ) : Continuous (bpskIntegrand γ) := by
  unfold bpskIntegrand
  simp_rw [gaussianKernel_def]
  refine Continuous.logb (continuous_const.add ?_) (fun w ↦ ?_)
  · exact Continuous.div (by fun_prop) (by fun_prop) (fun w ↦ by positivity)
  · have : 0 ≤ exp (-(w - -√(2 * γ)) ^ 2) / exp (-(w - 0) ^ 2) := by positivity
    linarith

theorem integrable_stdHalfGaussian_bpskIntegrand (γ : ℝ) :
    Integrable (bpskIntegrand γ) stdHalfGaussian := by
  refine integrable_stdHalfGaussian_quad_bound.mono'
    (continuous_bpskIntegrand γ).aestronglyMeasurable ?_
  filter_upwards with w
  rw [Real.norm_of_nonneg (bpskIntegrand_nonneg γ w)]
  exact bpskIntegrand_le_bound γ w

/-- Conditional mutual information integral $I(v^c; Z^i \mid v^o = b)$ of the conventional bit
given a specific opportunistic bit value $b \in \{0, 1\}$. -/
noncomputable def cbCondMutualInfoGiven (A σ : ℝ) (vo : Fin 2) : ℝ :=
  (1 / 2 : ℝ) *
    ∑ vc : Fin 2,
      ∫ z, condPDF1D A σ vo vc z *
        logb 2 (condPDF1D A σ vo vc z / obCondPDF1D A σ vo z)

/-- When $v^o = 0$, the vacant symbol $0$ is transmitted regardless of $v^c$, so the conditional
mutual information $I(v^c; Z^i \mid v^o = 0)$ vanishes identically. -/
@[simp]
theorem cbCondMutualInfoGiven_zero (A : ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    cbCondMutualInfoGiven A σ 0 = 0 := by
  unfold cbCondMutualInfoGiven
  have hpos : ∀ z, 0 < gaussianPDFReal 0 (noiseVarNNReal σ) z :=
    fun z ↦ gaussianPDFReal_pos 0 (noiseVarNNReal σ) z (noiseVarNNReal_ne_zero hσ)
  simp only [Fin.sum_univ_two, Fin.isValue, condPDF1D_def, txSignal1D_zero, obCondPDF1D_zero]
  have hzero : ∀ z,
      gaussianPDFReal 0 (noiseVarNNReal σ) z *
        logb 2 (gaussianPDFReal 0 (noiseVarNNReal σ) z /
          gaussianPDFReal 0 (noiseVarNNReal σ) z) = 0 := by
    intro z
    rw [div_self (hpos z).ne', logb_one, mul_zero]
  simp [hzero]

private theorem cbLogRatio_pos_shift_scale {A σ : ℝ} (hA : 0 ≤ A) (hσ : 0 < σ) (w : ℝ) :
    logb 2 (condPDF1D A σ 1 0 (A + √2 * σ * w) / obCondPDF1D A σ 1 (A + √2 * σ * w)) =
      logb 2 2 - bpskIntegrand (cbSymbolEnergy A / σ ^ 2) w := by
  simp only [condPDF1D_def, txSignal1D_one_zero, obCondPDF1D_one]
  have h1 :
      gaussianPDFReal A (noiseVarNNReal σ) (A + √2 * σ * w) =
        (√(2 * π * σ ^ 2))⁻¹ * gaussianKernel w 0 := by
    rw [gaussianPDFReal, gaussianKernel_zero_right, coe_noiseVarNNReal]
    congr 2
    have : (A + √2 * σ * w - A) ^ 2 = 2 * σ ^ 2 * w ^ 2 := by
      calc
        (A + √2 * σ * w - A) ^ 2 = (√2) ^ 2 * σ ^ 2 * w ^ 2 := by ring
        _ = 2 * σ ^ 2 * w ^ 2 := by rw [Real.sq_sqrt zero_le_two]
    rw [this]
    have : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ.ne'
    field_simp
  have h2 :
      gaussianPDFReal (-A) (noiseVarNNReal σ) (A + √2 * σ * w) =
        (√(2 * π * σ ^ 2))⁻¹ * gaussianKernel w (-√(2 * (cbSymbolEnergy A / σ ^ 2))) := by
    rw [gaussianPDFReal, gaussianKernel_def, coe_noiseVarNNReal]
    congr 2
    have hsqrt : √(2 * (cbSymbolEnergy A / σ ^ 2)) = √2 * A / σ := by
      rw [cbSymbolEnergy_def, ← mul_div_assoc, Real.sqrt_div (by positivity),
        Real.sqrt_mul zero_le_two, Real.sqrt_sq hA, Real.sqrt_sq hσ.le]
    rw [hsqrt]
    have hlin : √2 * σ * (w - -(√2 * A / σ)) = A + √2 * σ * w - -A := by
      have hσ_ne : σ ≠ 0 := hσ.ne'
      calc
        √2 * σ * (w - -(√2 * A / σ)) = √2 * σ * w + (√2 * √2) * A * (σ / σ) := by ring
        _ = √2 * σ * w + 2 * A * 1 := by
          rw [Real.mul_self_sqrt zero_le_two, div_self hσ_ne]
        _ = A + √2 * σ * w - -A := by ring
    have : (A + √2 * σ * w - -A) ^ 2 = 2 * σ ^ 2 * (w - -(√2 * A / σ)) ^ 2 := by
      calc
        (A + √2 * σ * w - -A) ^ 2 = (√2 * σ * (w - -(√2 * A / σ))) ^ 2 := by rw [hlin]
        _ = (√2) ^ 2 * σ ^ 2 * (w - -(√2 * A / σ)) ^ 2 := by ring
        _ = 2 * σ ^ 2 * (w - -(√2 * A / σ)) ^ 2 := by rw [Real.sq_sqrt zero_le_two]
    rw [this]
    have : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ.ne'
    field_simp
  rw [h1, h2]
  have hc : (√(2 * π * σ ^ 2))⁻¹ ≠ 0 := by
    have : 0 < 2 * π * σ ^ 2 := by positivity
    positivity
  have hk0 : 0 < gaussianKernel w 0 := gaussianKernel_pos w 0
  have hkn : 0 ≤ gaussianKernel w (-√(2 * (cbSymbolEnergy A / σ ^ 2))) :=
    gaussianKernel_nonneg _ _
  have hratio :
      (√(2 * π * σ ^ 2))⁻¹ * gaussianKernel w 0 /
        (((√(2 * π * σ ^ 2))⁻¹ * gaussianKernel w 0 +
          (√(2 * π * σ ^ 2))⁻¹ *
            gaussianKernel w (-√(2 * (cbSymbolEnergy A / σ ^ 2)))) / 2) =
        2 / (1 + gaussianKernel w (-√(2 * (cbSymbolEnergy A / σ ^ 2))) / gaussianKernel w 0) := by
    rw [div_div_eq_mul_div]
    calc
      (√(2 * π * σ ^ 2))⁻¹ * gaussianKernel w 0 * 2 /
        ((√(2 * π * σ ^ 2))⁻¹ * gaussianKernel w 0 +
          (√(2 * π * σ ^ 2))⁻¹ *
            gaussianKernel w (-√(2 * (cbSymbolEnergy A / σ ^ 2)))) =
        ((√(2 * π * σ ^ 2))⁻¹ * (2 * gaussianKernel w 0)) /
        ((√(2 * π * σ ^ 2))⁻¹ *
          (gaussianKernel w 0 + gaussianKernel w (-√(2 * (cbSymbolEnergy A / σ ^ 2))))) := by
        ring
      _ = (2 * gaussianKernel w 0) /
          (gaussianKernel w 0 + gaussianKernel w (-√(2 * (cbSymbolEnergy A / σ ^ 2)))) :=
        mul_div_mul_left _ _ hc
      _ = 2 /
          (1 + gaussianKernel w (-√(2 * (cbSymbolEnergy A / σ ^ 2))) / gaussianKernel w 0) := by
        rw [one_add_div hk0.ne', div_div_eq_mul_div, mul_comm 2]
  have hden : 1 + gaussianKernel w (-√(2 * (cbSymbolEnergy A / σ ^ 2))) /
      gaussianKernel w 0 ≠ 0 := by
    have := div_nonneg hkn hk0.le
    linarith
  rw [hratio, logb_div two_ne_zero hden, bpskIntegrand]

private theorem cbLogRatio_neg_shift_scale {A σ : ℝ} (hA : 0 ≤ A) (hσ : 0 < σ) (w : ℝ) :
    logb 2 (condPDF1D A σ 1 1 (-A + √2 * σ * w) / obCondPDF1D A σ 1 (-A + √2 * σ * w)) =
      logb 2 2 - bpskIntegrand (cbSymbolEnergy A / σ ^ 2) (-w) := by
  have hsymm : ∀ x μ : ℝ,
      gaussianPDFReal μ (noiseVarNNReal σ) (-x) =
        gaussianPDFReal (-μ) (noiseVarNNReal σ) x := by
    intro x μ
    simp only [gaussianPDFReal]
    congr 2
    ring
  have hx : -A + √2 * σ * w = -(A + √2 * σ * (-w)) := by ring
  have hpos := cbLogRatio_pos_shift_scale hA hσ (-w)
  simp only [condPDF1D_def, txSignal1D_one_zero, txSignal1D_one_one, obCondPDF1D_one] at hpos ⊢
  rw [hx, hsymm _ A, hsymm _ (-A), neg_neg,
    add_comm (gaussianPDFReal (-A) (noiseVarNNReal σ) (A + √2 * σ * -w))]
  exact hpos

/-- When $v^o = 1$, a BPSK symbol $\zeta \in \{\pm A\}$ with energy $E^c = A^2 = 2\bar{E}^i$ is
transmitted, so $I(v^c; Z^i \mid v^o = 1) = I_B(E^c / \sigma^2) = I_B(2\bar{E}^i / \sigma^2)$. -/
theorem cbCondMutualInfoGiven_one_eq_bpskMutualInfo {A σ : ℝ} (hA : 0 ≤ A) (hσ : 0 < σ) :
    cbCondMutualInfoGiven A σ 1 = bpskMutualInfo (cbSymbolEnergy A / σ ^ 2) := by
  unfold cbCondMutualInfoGiven bpskMutualInfo
  simp only [Fin.sum_univ_two, Fin.isValue]
  have hI0 :
      (∫ z, condPDF1D A σ 1 0 z * logb 2 (condPDF1D A σ 1 0 z / obCondPDF1D A σ 1 z)) =
        expectHalfGaussian (fun w ↦ logb 2 2 - bpskIntegrand (cbSymbolEnergy A / σ ^ 2) w) := by
    simp only [condPDF1D_def, txSignal1D_one_zero]
    rw [integral_gaussianPDFReal_eq_expectHalfGaussian A hσ]
    congr 1 with w
    simpa [condPDF1D_def, txSignal1D_one_zero] using cbLogRatio_pos_shift_scale hA hσ w
  have hI1 :
      (∫ z, condPDF1D A σ 1 1 z * logb 2 (condPDF1D A σ 1 1 z / obCondPDF1D A σ 1 z)) =
        expectHalfGaussian
          (fun w ↦ logb 2 2 - bpskIntegrand (cbSymbolEnergy A / σ ^ 2) (-w)) := by
    simp only [condPDF1D_def, txSignal1D_one_one]
    rw [integral_gaussianPDFReal_eq_expectHalfGaussian (-A) hσ]
    congr 1 with w
    simpa [condPDF1D_def, txSignal1D_one_one] using cbLogRatio_neg_shift_scale hA hσ w
  have hExp1 :
      expectHalfGaussian (fun w ↦ logb 2 2 - bpskIntegrand (cbSymbolEnergy A / σ ^ 2) w) =
        logb 2 2 - expectHalfGaussian (bpskIntegrand (cbSymbolEnergy A / σ ^ 2)) := by
    rw [expectHalfGaussian_def,
      integral_sub (integrable_const _) (integrable_stdHalfGaussian_bpskIntegrand _)]
    simp [expectHalfGaussian_def, Measure.real]
  have hExp2 :
      expectHalfGaussian (fun w ↦ logb 2 2 - bpskIntegrand (cbSymbolEnergy A / σ ^ 2) (-w)) =
        logb 2 2 - expectHalfGaussian (bpskIntegrand (cbSymbolEnergy A / σ ^ 2)) := by
    rw [expectHalfGaussian_neg
      (fun w ↦ logb 2 2 - bpskIntegrand (cbSymbolEnergy A / σ ^ 2) w), hExp1]
  rw [hI0, hI1, hExp1, hExp2]
  ring

/-- Canonical conditional mutual information
$I(v^c; Z^i \mid v^o) = \frac{1}{2} \sum_{v^o \in \{0, 1\}} I(v^c; Z^i \mid v^o = v^o)$ averaged
over the equiprobable opportunistic bit $v^o \in \{0, 1\}$. Since $I(v^c; Z^i \mid v^o = 0) = 0$,
this evaluates to $\frac{1}{2} I(v^c; Z^i \mid v^o = 1)$, already including the $\frac{1}{2}$
weight for the opportunistic bit and repairing the extra $\frac{1}{2}$ factor printed in
Equations `(1-9)` and `(1-12)` (`OB-MLC-new-09.tex:141, 165`). -/
noncomputable def cbCondMutualInfoIntegral (A σ : ℝ) : ℝ :=
  ∑ vo : Fin 2, (1 / 2 : ℝ) * cbCondMutualInfoGiven A σ vo

/-- **Repaired Equation `(1-12)` (Conditional Mutual Information Owing to CB Transmission)**:
For $A \ge 0$ and $\sigma > 0$, the canonical conditional mutual information
$I(v^c; Z^i \mid v^o)$ already includes the $\frac{1}{2}$ weight over $v^o \in \{0, 1\}$, so
$$I(v^c; Z^i \mid v^o) = \frac{1}{2} I(v^c; Z^i \mid v^o = 1)
  = \frac{1}{2} I_B(E^c / \sigma^2) = \frac{1}{2} I_B(2\bar{E}^i / \sigma^2),$$
repairing the extra $\frac{1}{2}$ factor printed on the left-hand side of Equation `(1-12)`
(`OB-MLC-new-09.tex:165`). -/
theorem cbCondMutualInfoIntegral_eq_half_bpskMutualInfo {A σ : ℝ} (hA : 0 ≤ A) (hσ : 0 < σ) :
    cbCondMutualInfoIntegral A σ = (1 / 2 : ℝ) * bpskMutualInfo (cbSymbolEnergy A / σ ^ 2) ∧
      (1 / 2 : ℝ) * bpskMutualInfo (cbSymbolEnergy A / σ ^ 2) =
        (1 / 2 : ℝ) * bpskMutualInfo (2 * avgSymbolEnergy1D A / σ ^ 2) := by
  refine ⟨?_, ?_⟩
  · unfold cbCondMutualInfoIntegral
    rw [Fin.sum_univ_two, cbCondMutualInfoGiven_zero A hσ.ne',
      cbCondMutualInfoGiven_one_eq_bpskMutualInfo hA hσ, mul_zero, zero_add]
  · rw [cbSymbolEnergy_eq_two_mul_avgSymbolEnergy1D]

/-! ### Marginal 1D Output Density and Genuine 1D Shannon Mutual Information (Equation 1-9) -/

theorem condPDF1D_pos (A : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (vo vc : Fin 2) (z : ℝ) :
    0 < condPDF1D A σ vo vc z := by
  rw [condPDF1D_def]
  exact gaussianPDFReal_pos _ _ _ (noiseVarNNReal_ne_zero hσ)

theorem integrable_condPDF1D (A σ : ℝ) (vo vc : Fin 2) :
    Integrable (condPDF1D A σ vo vc) :=
  integrable_gaussianPDFReal (txSignal1D A vo vc) (noiseVarNNReal σ)

theorem integral_condPDF1D (A : ℝ) {σ : ℝ} (hσ : 0 < σ) (vo vc : Fin 2) :
    (∫ z, condPDF1D A σ vo vc z) = 1 := by
  have h1 := integral_gaussianPDFReal_eq_expectHalfGaussian (txSignal1D A vo vc) hσ (fun _ ↦ 1)
  simp only [mul_one, expectHalfGaussian_def, integral_const, Measure.real, measure_univ,
    ENNReal.toReal_one, one_smul] at h1
  exact h1

/-- Marginal channel output density $p(z^i) = \frac{1}{4}\sum_{v^o, v^c} p(z^i \mid v^o, v^c)$
of the 1D OB-MLC channel under equiprobable bit transmission $(v^o, v^c) \in \{0, 1\}^2$
(Equation `(1-9)`). -/
noncomputable def marginalPDF1D (A σ z : ℝ) : ℝ :=
  (1 / 4 : ℝ) * ∑ vo : Fin 2, ∑ vc : Fin 2, condPDF1D A σ vo vc z

theorem marginalPDF1D_def (A σ z : ℝ) :
    marginalPDF1D A σ z =
      (1 / 4 : ℝ) * ∑ vo : Fin 2, ∑ vc : Fin 2, condPDF1D A σ vo vc z := rfl

/-- The marginal output density $p(z^i)$ equals the average of the two OB-conditioned densities
$p(z^i \mid v^o)$ over $v^o \in \{0, 1\}$. -/
theorem marginalPDF1D_eq_obCondPDF1D (A σ z : ℝ) :
    marginalPDF1D A σ z = (1 / 2 : ℝ) * ∑ vo : Fin 2, obCondPDF1D A σ vo z := by
  simp only [marginalPDF1D, obCondPDF1D_def, Fin.sum_univ_two, Fin.isValue]
  ring

theorem marginalPDF1D_eq_avg (A σ z : ℝ) :
    marginalPDF1D A σ z = (obCondPDF1D A σ 0 z + obCondPDF1D A σ 1 z) / 2 := by
  rw [marginalPDF1D_eq_obCondPDF1D, Fin.sum_univ_two]
  ring

theorem marginalPDF1D_pos (A : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (z : ℝ) :
    0 < marginalPDF1D A σ z := by
  rw [marginalPDF1D_eq_avg]
  have h0 := obCondPDF1D_pos A hσ 0 z
  have h1 := obCondPDF1D_pos A hσ 1 z
  linarith

/-- Total 1D Shannon mutual information integral $I(X^i; Z^i)$ of the in-phase OB-MLC signal
(Equation `(1-9)`):
$$I(X^i; Z^i) = \frac{1}{4} \sum_{v^o \in \{0, 1\}} \sum_{v^c \in \{0, 1\}}
  \int_{\mathbb{R}} p(z^i \mid v^o, v^c)
    \log_2 \frac{p(z^i \mid v^o, v^c)}{p(z^i)} \, dz^i.$$ -/
noncomputable def totalMutualInfo1DIntegral (A σ : ℝ) : ℝ :=
  (1 / 4 : ℝ) * ∑ vo : Fin 2, ∑ vc : Fin 2,
    ∫ z, condPDF1D A σ vo vc z * logb 2 (condPDF1D A σ vo vc z / marginalPDF1D A σ z)

theorem totalMutualInfo1DIntegral_def (A σ : ℝ) :
    totalMutualInfo1DIntegral A σ =
      (1 / 4 : ℝ) * ∑ vo : Fin 2, ∑ vc : Fin 2,
        ∫ z, condPDF1D A σ vo vc z * logb 2 (condPDF1D A σ vo vc z / marginalPDF1D A σ z) := rfl

private theorem log_obCondPDF1D_div_marginalPDF1D (A : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (vo : Fin 2)
    (z : ℝ) :
    logb 2 (obCondPDF1D A σ vo z / marginalPDF1D A σ z) =
      logb 2 2 - logb 2 ((∑ vl : Fin 2, obCondPDF1D A σ vl z) / obCondPDF1D A σ vo z) := by
  have hvo : 0 < obCondPDF1D A σ vo z := obCondPDF1D_pos A hσ vo z
  have hsum : 0 < ∑ vl : Fin 2, obCondPDF1D A σ vl z := by
    rw [Fin.sum_univ_two]
    exact add_pos (obCondPDF1D_pos A hσ 0 z) (obCondPDF1D_pos A hσ 1 z)
  have hratio :
      obCondPDF1D A σ vo z / marginalPDF1D A σ z =
        2 / ((∑ vl : Fin 2, obCondPDF1D A σ vl z) / obCondPDF1D A σ vo z) := by
    rw [marginalPDF1D_eq_obCondPDF1D]
    have hvo' : obCondPDF1D A σ vo z ≠ 0 := hvo.ne'
    have hsum' : ∑ vl : Fin 2, obCondPDF1D A σ vl z ≠ 0 := hsum.ne'
    field_simp
  rw [hratio, logb_div two_ne_zero (div_pos hsum hvo).ne']

private theorem integrable_condPDF1D_mul_obLogRatio {A σ : ℝ} (hA : 0 ≤ A) (hσ : 0 < σ)
    (vo vc : Fin 2) :
    Integrable (fun z ↦ condPDF1D A σ vo vc z *
      logb 2 ((∑ vl : Fin 2, obCondPDF1D A σ vl z) / obCondPDF1D A σ vo z)) := by
  fin_cases vo
  · dsimp only [Fin.zero_eta, Fin.isValue]
    simp only [condPDF1D_def, txSignal1D_zero]
    refine integrable_gaussianPDFReal_mul_of_expectHalfGaussian 0 hσ ?_
    have hEq :
        (fun w ↦ logb 2 ((∑ vl : Fin 2, obCondPDF1D A σ vl (0 + √2 * σ * w)) /
            obCondPDF1D A σ 0 (0 + √2 * σ * w))) =
          obIntegrandZero (snr1D A σ) := by
      ext w
      simpa [Fin.sum_univ_two] using log_ratio_zero_shift_scale hA hσ w
    rw [hEq]
    exact integrable_stdHalfGaussian_obIntegrandZero (snr1D A σ)
  · fin_cases vc
    · dsimp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
      simp only [condPDF1D_def, txSignal1D_one_zero]
      refine integrable_gaussianPDFReal_mul_of_expectHalfGaussian A hσ ?_
      have hEq :
          (fun w ↦ logb 2 ((∑ vl : Fin 2, obCondPDF1D A σ vl (A + √2 * σ * w)) /
              obCondPDF1D A σ 1 (A + √2 * σ * w))) =
            obIntegrandPos (snr1D A σ) := by
        ext w
        simpa [Fin.sum_univ_two] using log_ratio_one_pos_shift_scale hA hσ w
      rw [hEq]
      exact integrable_stdHalfGaussian_obIntegrandPos (snr1D A σ)
    · dsimp only [Fin.mk_one, Fin.isValue]
      simp only [condPDF1D_def, txSignal1D_one_one]
      refine integrable_gaussianPDFReal_mul_of_expectHalfGaussian (-A) hσ ?_
      have hEq :
          (fun w ↦ logb 2 ((∑ vl : Fin 2, obCondPDF1D A σ vl (-A + √2 * σ * w)) /
              obCondPDF1D A σ 1 (-A + √2 * σ * w))) =
            obIntegrandNeg (snr1D A σ) := by
        ext w
        simpa [Fin.sum_univ_two] using log_ratio_one_neg_shift_scale hA hσ w
      rw [hEq]
      exact integrable_stdHalfGaussian_obIntegrandNeg (snr1D A σ)

private theorem integrable_condPDF1D_mul_log_ob_div_marginal {A σ : ℝ} (hA : 0 ≤ A) (hσ : 0 < σ)
    (vo vc : Fin 2) :
    Integrable (fun z ↦ condPDF1D A σ vo vc z *
      logb 2 (obCondPDF1D A σ vo z / marginalPDF1D A σ z)) := by
  have h1 : Integrable (fun z ↦ condPDF1D A σ vo vc z * logb 2 2) :=
    (integrable_condPDF1D A σ vo vc).mul_const _
  have h2 := integrable_condPDF1D_mul_obLogRatio hA hσ vo vc
  refine (h1.sub h2).congr (ae_of_all _ fun z ↦ ?_)
  simp only [Pi.sub_apply, log_obCondPDF1D_div_marginalPDF1D A hσ.ne' vo z, mul_sub]

private theorem integrable_stdHalfGaussian_bpskIntegrand_neg (γ : ℝ) :
    Integrable (fun w ↦ bpskIntegrand γ (-w)) stdHalfGaussian := by
  refine integrable_stdHalfGaussian_quad_bound.mono'
    ((continuous_bpskIntegrand γ).comp continuous_neg).aestronglyMeasurable ?_
  filter_upwards with w
  rw [Real.norm_of_nonneg (bpskIntegrand_nonneg γ (-w))]
  simpa [neg_sq] using bpskIntegrand_le_bound γ (-w)

private theorem integrable_condPDF1D_mul_log_cond_div_ob {A σ : ℝ} (hA : 0 ≤ A) (hσ : 0 < σ)
    (vo vc : Fin 2) :
    Integrable (fun z ↦ condPDF1D A σ vo vc z *
      logb 2 (condPDF1D A σ vo vc z / obCondPDF1D A σ vo z)) := by
  fin_cases vo
  · dsimp only [Fin.zero_eta, Fin.isValue]
    have hzero :
        (fun z ↦ condPDF1D A σ 0 vc z * logb 2 (condPDF1D A σ 0 vc z / obCondPDF1D A σ 0 z)) =
          0 := by
      ext z
      have hpos := condPDF1D_pos A hσ.ne' 0 vc z
      simp only [Pi.zero_apply, condPDF1D_def, txSignal1D_zero, obCondPDF1D_zero] at hpos ⊢
      rw [div_self hpos.ne', logb_one, mul_zero]
    rw [hzero]
    exact integrable_zero _ _ _
  · fin_cases vc
    · dsimp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
      have hgoal :
          (fun z ↦ condPDF1D A σ 1 0 z * logb 2 (condPDF1D A σ 1 0 z / obCondPDF1D A σ 1 z)) =
            fun z ↦ gaussianPDFReal A (noiseVarNNReal σ) z *
              logb 2 (condPDF1D A σ 1 0 z / obCondPDF1D A σ 1 z) := by
        ext z
        simp only [condPDF1D_def, txSignal1D_one_zero]
      rw [hgoal]
      refine integrable_gaussianPDFReal_mul_of_expectHalfGaussian A hσ ?_
      have hEq :
          (fun w ↦ logb 2 (condPDF1D A σ 1 0 (A + √2 * σ * w) /
              obCondPDF1D A σ 1 (A + √2 * σ * w))) =
            fun w ↦ logb 2 2 - bpskIntegrand (cbSymbolEnergy A / σ ^ 2) w := by
        ext w
        exact cbLogRatio_pos_shift_scale hA hσ w
      rw [hEq]
      exact (integrable_const _).sub (integrable_stdHalfGaussian_bpskIntegrand _)
    · dsimp only [Fin.mk_one, Fin.isValue]
      have hgoal :
          (fun z ↦ condPDF1D A σ 1 1 z * logb 2 (condPDF1D A σ 1 1 z / obCondPDF1D A σ 1 z)) =
            fun z ↦ gaussianPDFReal (-A) (noiseVarNNReal σ) z *
              logb 2 (condPDF1D A σ 1 1 z / obCondPDF1D A σ 1 z) := by
        ext z
        simp only [condPDF1D_def, txSignal1D_one_one]
      rw [hgoal]
      refine integrable_gaussianPDFReal_mul_of_expectHalfGaussian (-A) hσ ?_
      have hEq :
          (fun w ↦ logb 2 (condPDF1D A σ 1 1 (-A + √2 * σ * w) /
              obCondPDF1D A σ 1 (-A + √2 * σ * w))) =
            fun w ↦ logb 2 2 - bpskIntegrand (cbSymbolEnergy A / σ ^ 2) (-w) := by
        ext w
        exact cbLogRatio_neg_shift_scale hA hσ w
      rw [hEq]
      exact (integrable_const _).sub (integrable_stdHalfGaussian_bpskIntegrand_neg _)

private theorem condPDF1D_mul_log_marginal_eq_add (A : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (vo vc : Fin 2)
    (z : ℝ) :
    condPDF1D A σ vo vc z * logb 2 (condPDF1D A σ vo vc z / marginalPDF1D A σ z) =
      condPDF1D A σ vo vc z * logb 2 (obCondPDF1D A σ vo z / marginalPDF1D A σ z) +
        condPDF1D A σ vo vc z * logb 2 (condPDF1D A σ vo vc z / obCondPDF1D A σ vo z) := by
  have h1 : 0 < obCondPDF1D A σ vo z / marginalPDF1D A σ z :=
    div_pos (obCondPDF1D_pos A hσ vo z) (marginalPDF1D_pos A hσ z)
  have h2 : 0 < condPDF1D A σ vo vc z / obCondPDF1D A σ vo z :=
    div_pos (condPDF1D_pos A hσ vo vc z) (obCondPDF1D_pos A hσ vo z)
  have hprod :
      condPDF1D A σ vo vc z / marginalPDF1D A σ z =
        (obCondPDF1D A σ vo z / marginalPDF1D A σ z) *
          (condPDF1D A σ vo vc z / obCondPDF1D A σ vo z) := by
    have hvo : obCondPDF1D A σ vo z ≠ 0 := (obCondPDF1D_pos A hσ vo z).ne'
    have hm : marginalPDF1D A σ z ≠ 0 := (marginalPDF1D_pos A hσ z).ne'
    field_simp
  rw [hprod, logb_mul h1.ne' h2.ne', mul_add]

/-- Integrability of the 1D Shannon mutual information integrand
$z \mapsto p(z \mid v^o, v^c) \log_2(p(z \mid v^o, v^c) / p(z))$ on $\mathbb{R}$. -/
theorem integrable_condPDF1D_mul_log_marginal {A σ : ℝ} (hA : 0 ≤ A) (hσ : 0 < σ)
    (vo vc : Fin 2) :
    Integrable (fun z ↦ condPDF1D A σ vo vc z *
      logb 2 (condPDF1D A σ vo vc z / marginalPDF1D A σ z)) := by
  have h1 := integrable_condPDF1D_mul_log_ob_div_marginal hA hσ vo vc
  have h2 := integrable_condPDF1D_mul_log_cond_div_ob hA hσ vo vc
  refine (h1.add h2).congr (ae_of_all _ fun z ↦ ?_)
  exact (condPDF1D_mul_log_marginal_eq_add A hσ.ne' vo vc z).symm

/-- **Repaired Equation `(1-9)` (Genuine Chain Rule for 1D Shannon Mutual Information)**:
For any BPSK amplitude $A \ge 0$ and noise standard deviation $\sigma > 0$, the 1D Shannon mutual
information integral $I(X^i; Z^i)$ splits into the low-level OB mutual information $I(v^o; Z^i)$
plus the canonical conditional CB mutual information
$I(v^c; Z^i \mid v^o) = \frac{1}{2} I(v^c; Z^i \mid v^o = 1)$:
$$I(X^i; Z^i) = I(v^o; Z^i) + I(v^c; Z^i \mid v^o)
  = I(v^o; Z^i) + \frac{1}{2} I(v^c; Z^i \mid v^o = 1),$$
repairing the extra $\frac{1}{2}$ factor printed before $I(v^c; Z^i \mid v^o)$ in Equation
`(1-9)` (`OB-MLC-new-09.tex:141`). -/
theorem totalMutualInfo1DIntegral_eq_ob_add_cb {A σ : ℝ} (hA : 0 ≤ A) (hσ : 0 < σ) :
    totalMutualInfo1DIntegral A σ = obMutualInfoIntegral A σ + cbCondMutualInfoIntegral A σ := by
  rw [totalMutualInfo1DIntegral_def]
  have hsplit : ∀ vo vc : Fin 2,
      (∫ z, condPDF1D A σ vo vc z * logb 2 (condPDF1D A σ vo vc z / marginalPDF1D A σ z)) =
        (∫ z, condPDF1D A σ vo vc z * logb 2 (obCondPDF1D A σ vo z / marginalPDF1D A σ z)) +
          ∫ z, condPDF1D A σ vo vc z * logb 2 (condPDF1D A σ vo vc z / obCondPDF1D A σ vo z) := by
    intro vo vc
    have hfun :
        (fun z ↦ condPDF1D A σ vo vc z * logb 2 (condPDF1D A σ vo vc z / marginalPDF1D A σ z)) =
          fun z ↦ condPDF1D A σ vo vc z * logb 2 (obCondPDF1D A σ vo z / marginalPDF1D A σ z) +
            condPDF1D A σ vo vc z * logb 2 (condPDF1D A σ vo vc z / obCondPDF1D A σ vo z) := by
      ext z
      exact condPDF1D_mul_log_marginal_eq_add A hσ.ne' vo vc z
    rw [hfun, integral_add (integrable_condPDF1D_mul_log_ob_div_marginal hA hσ vo vc)
      (integrable_condPDF1D_mul_log_cond_div_ob hA hσ vo vc)]
  have hOB_term : ∀ vo vc : Fin 2,
      (∫ z, condPDF1D A σ vo vc z * logb 2 (obCondPDF1D A σ vo z / marginalPDF1D A σ z)) =
        logb 2 2 -
          ∫ z, condPDF1D A σ vo vc z *
            logb 2 ((∑ vl : Fin 2, obCondPDF1D A σ vl z) / obCondPDF1D A σ vo z) := by
    intro vo vc
    have hfun :
        (fun z ↦ condPDF1D A σ vo vc z * logb 2 (obCondPDF1D A σ vo z / marginalPDF1D A σ z)) =
          fun z ↦ condPDF1D A σ vo vc z * logb 2 2 -
            condPDF1D A σ vo vc z *
              logb 2 ((∑ vl : Fin 2, obCondPDF1D A σ vl z) / obCondPDF1D A σ vo z) := by
      ext z
      rw [log_obCondPDF1D_div_marginalPDF1D A hσ.ne' vo z, mul_sub]
    rw [hfun, integral_sub ((integrable_condPDF1D A σ vo vc).mul_const _)
      (integrable_condPDF1D_mul_obLogRatio hA hσ vo vc), integral_mul_const,
      integral_condPDF1D A hσ vo vc, one_mul]
  have hOB_avg : ∀ vo : Fin 2,
      (1 / 2 : ℝ) *
          ((∫ z, condPDF1D A σ vo 0 z *
              logb 2 ((∑ vl : Fin 2, obCondPDF1D A σ vl z) / obCondPDF1D A σ vo z)) +
            ∫ z, condPDF1D A σ vo 1 z *
              logb 2 ((∑ vl : Fin 2, obCondPDF1D A σ vl z) / obCondPDF1D A σ vo z)) =
        ∫ z, obCondPDF1D A σ vo z *
          logb 2 ((∑ vl : Fin 2, obCondPDF1D A σ vl z) / obCondPDF1D A σ vo z) := by
    intro vo
    rw [← integral_add (integrable_condPDF1D_mul_obLogRatio hA hσ vo 0)
      (integrable_condPDF1D_mul_obLogRatio hA hσ vo 1), ← integral_const_mul]
    congr 1 with z
    simp only [obCondPDF1D_def, Fin.sum_univ_two, Fin.isValue]
    ring
  simp_rw [hsplit, hOB_term]
  rw [obMutualInfoIntegral_def, cbCondMutualInfoIntegral]
  conv_lhs =>
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  conv_rhs =>
    simp only [cbCondMutualInfoGiven]
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  rw [← hOB_avg 0, ← hOB_avg 1]
  ring

/-- Total 1D mutual information $I(X^i; Z^i)$ as a function of the average in-phase SNR
$\gamma^i = \bar{E}^i / \sigma_i^2$ (Equations `(1-9)`, `(1-10)`, and `(1-12)`):
$$I_{\mathrm{OB-MLC,1D}}(\gamma^i) = I_o(\gamma^i) + \frac{1}{2} I_B(2\gamma^i).$$ -/
noncomputable def totalMutualInfo1D (γ : ℝ) : ℝ :=
  obMutualInfo γ + (1 / 2 : ℝ) * bpskMutualInfo (2 * γ)

theorem totalMutualInfo1D_def (γ : ℝ) :
    totalMutualInfo1D γ = obMutualInfo γ + (1 / 2 : ℝ) * bpskMutualInfo (2 * γ) := rfl

/-- **Repaired Equation `(1-9)` (Overall 1D OB-MLC Mutual Information via Chain Rule)**:
For any BPSK amplitude $A \ge 0$ and in-phase noise standard deviation $\sigma > 0$, using the
canonical conditional mutual information
$I(v^c; Z^i \mid v^o) = \frac{1}{2} I(v^c; Z^i \mid v^o = 1)$ (repairing the extra $\frac{1}{2}$
factor printed in Equations `(1-9)` and `(1-12)`, `OB-MLC-new-09.tex:141, 165`),
$$I(X^i; Z^i) = I(v^o; Z^i) + I(v^c; Z^i \mid v^o)
  = I_o(\bar{E}^i / \sigma^2) + \frac{1}{2} I_B(2\bar{E}^i / \sigma^2).$$ -/
theorem totalMutualInfo1D_chain_rule {A σ : ℝ} (hA : 0 ≤ A) (hσ : 0 < σ) :
    totalMutualInfo1DIntegral A σ = totalMutualInfo1D (snr1D A σ) := by
  rw [totalMutualInfo1DIntegral_eq_ob_add_cb hA hσ, totalMutualInfo1D,
    obMutualInfoIntegral_eq_obMutualInfo hA hσ,
    (cbCondMutualInfoIntegral_eq_half_bpskMutualInfo hA hσ).1,
    cbSymbolEnergy_div_noise_eq_two_mul_snr1D]

/-- For every BPSK amplitude $A > 0$ and noise standard deviation $\sigma > 0$, the conditional CB
mutual information $I(v^c; Z^i \mid v^o = 1)$ is strictly positive. -/
private theorem cbCondMutualInfoGiven_one_pos {A σ : ℝ} (hA : 0 < A) (hσ : 0 < σ) :
    0 < cbCondMutualInfoGiven A σ 1 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let g : Fin 2 → ℝ → ℝ := fun vc z ↦
    condPDF1D A σ 1 vc z * logb 2 (condPDF1D A σ 1 vc z / obCondPDF1D A σ 1 z) -
      (condPDF1D A σ 1 vc z - obCondPDF1D A σ 1 z) / Real.log 2
  have hg_rewrite : ∀ (vc : Fin 2) (z : ℝ),
      g vc z =
        condPDF1D A σ 1 vc z *
          ((obCondPDF1D A σ 1 z / condPDF1D A σ 1 vc z - 1) -
            Real.log (obCondPDF1D A σ 1 z / condPDF1D A σ 1 vc z)) / Real.log 2 := by
    intro vc z
    have hp : 0 < condPDF1D A σ 1 vc z := condPDF1D_pos A hσ.ne' 1 vc z
    have hlog_eq :
        logb 2 (condPDF1D A σ 1 vc z / obCondPDF1D A σ 1 z) =
          -Real.log (obCondPDF1D A σ 1 z / condPDF1D A σ 1 vc z) / Real.log 2 := by
      rw [logb, ← inv_div (obCondPDF1D A σ 1 z) (condPDF1D A σ 1 vc z), Real.log_inv]
    dsimp only [g]
    rw [hlog_eq]
    calc
      condPDF1D A σ 1 vc z *
          (-Real.log (obCondPDF1D A σ 1 z / condPDF1D A σ 1 vc z) / Real.log 2) -
          (condPDF1D A σ 1 vc z - obCondPDF1D A σ 1 z) / Real.log 2 =
        (condPDF1D A σ 1 vc z * (obCondPDF1D A σ 1 z / condPDF1D A σ 1 vc z - 1) -
            condPDF1D A σ 1 vc z * Real.log (obCondPDF1D A σ 1 z / condPDF1D A σ 1 vc z)) /
          Real.log 2 := by
          rw [mul_sub, mul_div_cancel₀ _ hp.ne', mul_one]
          ring
      _ = condPDF1D A σ 1 vc z *
            ((obCondPDF1D A σ 1 z / condPDF1D A σ 1 vc z - 1) -
              Real.log (obCondPDF1D A σ 1 z / condPDF1D A σ 1 vc z)) / Real.log 2 := by
          ring
  have hg_nonneg : ∀ (vc : Fin 2) (z : ℝ), 0 ≤ g vc z := by
    intro vc z
    rw [hg_rewrite vc z]
    have hp : 0 < condPDF1D A σ 1 vc z := condPDF1D_pos A hσ.ne' 1 vc z
    have hm : 0 < obCondPDF1D A σ 1 z := obCondPDF1D_pos A hσ.ne' 1 z
    have hlog_le : Real.log (obCondPDF1D A σ 1 z / condPDF1D A σ 1 vc z) ≤
        obCondPDF1D A σ 1 z / condPDF1D A σ 1 vc z - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hm hp)
    exact div_nonneg (mul_nonneg hp.le (sub_nonneg.mpr hlog_le)) hlog2.le
  have hg0_pos_A : 0 < g 0 A := by
    rw [hg_rewrite 0 A]
    have hp : 0 < condPDF1D A σ 1 0 A := condPDF1D_pos A hσ.ne' 1 0 A
    have hm : 0 < obCondPDF1D A σ 1 A := obCondPDF1D_pos A hσ.ne' 1 A
    have hlt : condPDF1D A σ 1 1 A < condPDF1D A σ 1 0 A := by
      simp only [condPDF1D_def, txSignal1D_one_zero, txSignal1D_one_one, gaussianPDFReal,
        coe_noiseVarNNReal, sub_self, zero_pow two_ne_zero, neg_zero, zero_div, exp_zero,
        mul_one, sub_neg_eq_add]
      have hc : 0 < (√(2 * π * σ ^ 2))⁻¹ := by positivity
      have hexp : exp (-((A + A) ^ 2) / (2 * σ ^ 2)) < 1 := by
        rw [exp_lt_one_iff]
        exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity)) (by positivity)
      nlinarith
    have hm_lt : obCondPDF1D A σ 1 A < condPDF1D A σ 1 0 A := by
      rw [obCondPDF1D_one]
      simp only [condPDF1D_def, txSignal1D_one_zero, txSignal1D_one_one] at hlt ⊢
      linarith
    have hdiv_ne : obCondPDF1D A σ 1 A / condPDF1D A σ 1 0 A ≠ 1 := by
      rw [ne_eq, div_eq_one_iff_eq hp.ne']
      exact hm_lt.ne
    have hlog_lt : Real.log (obCondPDF1D A σ 1 A / condPDF1D A σ 1 0 A) <
        obCondPDF1D A σ 1 A / condPDF1D A σ 1 0 A - 1 :=
      Real.log_lt_sub_one_of_pos (div_pos hm hp) hdiv_ne
    exact div_pos (mul_pos hp (sub_pos.mpr hlog_lt)) hlog2
  have hob_eq : obCondPDF1D A σ 1 =
      fun z ↦ (1 / 2 : ℝ) * (condPDF1D A σ 1 0 z + condPDF1D A σ 1 1 z) := by
    ext z
    simp only [obCondPDF1D_def, Fin.sum_univ_two, Fin.isValue]
  have hInt0 : Integrable (condPDF1D A σ 1 0) := integrable_condPDF1D A σ 1 0
  have hInt1 : Integrable (condPDF1D A σ 1 1) := integrable_condPDF1D A σ 1 1
  have hInt_ob : Integrable (obCondPDF1D A σ 1) := by
    rw [hob_eq]
    exact (hInt0.add hInt1).const_mul (1 / 2)
  have hint_ob : ∫ z, obCondPDF1D A σ 1 z = 1 := by
    rw [hob_eq, integral_const_mul, integral_add hInt0 hInt1,
      integral_condPDF1D A hσ 1 0, integral_condPDF1D A hσ 1 1]
    norm_num
  have hInt_log (vc : Fin 2) : Integrable (fun z ↦ condPDF1D A σ 1 vc z *
      logb 2 (condPDF1D A σ 1 vc z / obCondPDF1D A σ 1 z)) :=
    integrable_condPDF1D_mul_log_cond_div_ob hA.le hσ 1 vc
  have hInt_diff (vc : Fin 2) : Integrable (fun z ↦
      (condPDF1D A σ 1 vc z - obCondPDF1D A σ 1 z) / Real.log 2) :=
    ((integrable_condPDF1D A σ 1 vc).sub hInt_ob).div_const _
  have hint_diff (vc : Fin 2) :
      ∫ z, (condPDF1D A σ 1 vc z - obCondPDF1D A σ 1 z) / Real.log 2 = 0 := by
    rw [integral_div, integral_sub (integrable_condPDF1D A σ 1 vc) hInt_ob,
      integral_condPDF1D A hσ 1 vc, hint_ob, sub_self, zero_div]
  have hint_g (vc : Fin 2) :
      ∫ z, g vc z = ∫ z, condPDF1D A σ 1 vc z *
        logb 2 (condPDF1D A σ 1 vc z / obCondPDF1D A σ 1 z) := by
    dsimp only [g]
    rw [integral_sub (hInt_log vc) (hInt_diff vc), hint_diff vc, sub_zero]
  have hcont_cond (vc : Fin 2) : Continuous (condPDF1D A σ 1 vc) := by
    have hEq : condPDF1D A σ 1 vc =
        fun z ↦ (√(2 * π * (noiseVarNNReal σ : ℝ)))⁻¹ *
          exp (-(z - txSignal1D A 1 vc) ^ 2 / (2 * (noiseVarNNReal σ : ℝ))) := by
      ext z
      rw [condPDF1D_def, gaussianPDFReal_def]
    rw [hEq]
    fun_prop
  have hcont_ob : Continuous (obCondPDF1D A σ 1) := by
    rw [hob_eq]
    exact ((hcont_cond 0).add (hcont_cond 1)).const_mul _
  have hcont_g0 : Continuous (g 0) := by
    have hdiv : Continuous (fun z ↦ condPDF1D A σ 1 0 z / obCondPDF1D A σ 1 z) :=
      (hcont_cond 0).div hcont_ob (fun z ↦ (obCondPDF1D_pos A hσ.ne' 1 z).ne')
    have hlogb : Continuous (fun z ↦ logb 2 (condPDF1D A σ 1 0 z / obCondPDF1D A σ 1 z)) :=
      hdiv.logb (fun z ↦ (div_pos (condPDF1D_pos A hσ.ne' 1 0 z)
        (obCondPDF1D_pos A hσ.ne' 1 z)).ne')
    exact ((hcont_cond 0).mul hlogb).sub (((hcont_cond 0).sub hcont_ob).div_const _)
  have hpos_g0 : 0 < ∫ z, g 0 z := by
    rw [integral_pos_iff_support_of_nonneg (hg_nonneg 0) ((hInt_log 0).sub (hInt_diff 0))]
    have hopen : IsOpen {z : ℝ | 0 < g 0 z} := isOpen_lt continuous_const hcont_g0
    have hne : {z : ℝ | 0 < g 0 z}.Nonempty := ⟨A, hg0_pos_A⟩
    have hsub : {z : ℝ | 0 < g 0 z} ⊆ Function.support (g 0) := fun z hz ↦ ne_of_gt hz
    exact (hopen.measure_pos volume hne).trans_le (measure_mono hsub)
  have hpos0 :
      0 < ∫ z, condPDF1D A σ 1 0 z * logb 2 (condPDF1D A σ 1 0 z / obCondPDF1D A σ 1 z) := by
    rw [← hint_g 0]
    exact hpos_g0
  have hnonneg1 :
      0 ≤ ∫ z, condPDF1D A σ 1 1 z * logb 2 (condPDF1D A σ 1 1 z / obCondPDF1D A σ 1 z) := by
    rw [← hint_g 1]
    exact integral_nonneg (hg_nonneg 1)
  simp only [cbCondMutualInfoGiven, Fin.sum_univ_two, Fin.isValue]
  exact mul_pos (by norm_num) (add_pos_of_pos_of_nonneg hpos0 hnonneg1)

/-- Strict positivity of the canonical conditional CB mutual information
$I(v^c; Z^i \mid v^o) > 0$ for all $A > 0$ and $\sigma > 0$. -/
theorem cbCondMutualInfoIntegral_pos {A σ : ℝ} (hA : 0 < A) (hσ : 0 < σ) :
    0 < cbCondMutualInfoIntegral A σ := by
  rw [cbCondMutualInfoIntegral, Fin.sum_univ_two, cbCondMutualInfoGiven_zero A hσ.ne',
    mul_zero, zero_add]
  exact mul_pos (by norm_num) (cbCondMutualInfoGiven_one_pos hA hσ)

/-- **Counterexample to Literal Equations `(1-9)` and `(1-12)`**:
For every BPSK amplitude $A > 0$ and noise standard deviation $\sigma > 0$, multiplying the
canonical conditional mutual information
$I(v^c; Z^i \mid v^o) = \frac{1}{2} I(v^c; Z^i \mid v^o = 1) > 0$ by an extra factor $\frac{1}{2}$
violates both the literal printed Equation `(1-12)` (`OB-MLC-new-09.tex:165`) and the literal
printed Equation `(1-9)` (`OB-MLC-new-09.tex:141`). -/
theorem literal_eq_1_9_and_1_12_integral_false {A σ : ℝ} (hA : 0 < A) (hσ : 0 < σ) :
    (1 / 2 : ℝ) * cbCondMutualInfoIntegral A σ ≠
        (1 / 2 : ℝ) * bpskMutualInfo (cbSymbolEnergy A / σ ^ 2) ∧
      totalMutualInfo1DIntegral A σ ≠
        obMutualInfoIntegral A σ + (1 / 2 : ℝ) * cbCondMutualInfoIntegral A σ := by
  have hpos : 0 < cbCondMutualInfoIntegral A σ := cbCondMutualInfoIntegral_pos hA hσ
  have h12 : cbCondMutualInfoIntegral A σ =
      (1 / 2 : ℝ) * bpskMutualInfo (cbSymbolEnergy A / σ ^ 2) :=
    (cbCondMutualInfoIntegral_eq_half_bpskMutualInfo hA.le hσ).1
  have h9 : totalMutualInfo1DIntegral A σ =
      obMutualInfoIntegral A σ + cbCondMutualInfoIntegral A σ :=
    totalMutualInfo1DIntegral_eq_ob_add_cb hA.le hσ
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · linarith
  · linarith

/-- The 1D mutual information gain of OB-MLC over conventional BPSK at SNR
$\gamma^i = \bar{E}^i/\sigma_i^2$ (plotted in Figure 3, `fig_rate_1D_diff`, Section II-A line 173):
$\Delta I_{\mathrm{1D}}(\gamma^i) = I_{\mathrm{OB-MLC,1D}}(\gamma^i) - I_B(\gamma^i)$. -/
noncomputable def mutualInfoDiff1D (γ : ℝ) : ℝ :=
  totalMutualInfo1D γ - bpskMutualInfo γ

theorem mutualInfoDiff1D_def (γ : ℝ) :
    mutualInfoDiff1D γ =
      obMutualInfo γ + (1 / 2 : ℝ) * bpskMutualInfo (2 * γ) - bpskMutualInfo γ :=
  rfl

end Papers.arxiv_2105_11273
