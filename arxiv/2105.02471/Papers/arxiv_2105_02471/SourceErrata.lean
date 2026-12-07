module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subhroshekhar Ghosh, Meixia Lin, Dongfang
   Sun, "Signal Analysis via the Stochastic Geometry of Spectrogram Level Sets",
   arXiv:2105.02471 (v2), https://arxiv.org/abs/2105.02471, DOI:
   https://doi.org/10.1109/TSP.2022.3153596. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties under
   Section 4(b) of CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2105_02471.SignalEstimation

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Kernel-Checked Source Discrepancy Witnesses (`README.md#formalization-notes`)

This module provides compiling Lean 4 counterexample and disambiguation theorems on the paper's
canonical mathematical carriers for all six source discrepancies documented in
`README.md#formalization-notes` (`arXiv:2105.02471v2`,
`levelset.tex`):

1. **`erratum_hermitePoly_k0_integral` (`levelset.tex:239, 243`, `README.md#formalization-notes`
   §1)**:
   the literal unedited $k = 0$ formula $H_0^{\mathrm{raw}}(x) = 2^{1/4} e^{-\pi x^2 / 2}$
   (`rawHermitePolyZero`) satisfies
   $\int_{\mathbb{R}} (H_0^{\mathrm{raw}}(x))^2 g(x)\,dx = 2^{1/4} \neq 1$, violating the
   orthonormality condition $\int H_k(x) H_l(x) g(x)\,dx = \delta_{kl}$ at `levelset.tex:243`.
2. **`erratum_hermiteFunction_k0_norm_sq` (`levelset.tex:247, 250`, `\eqref{eq: def_hk}`,
   `README.md#formalization-notes` §2)**:
   omitting the square root on the normalization constant $2^{2k - 1/2} \pi^k k!$ in
   `\eqref{eq: def_hk}` gives $h_0^{\mathrm{raw}}(x) = \sqrt{2}\, e^{-\pi x^2}$, whose squared
   $L^2(\mathbb{R})$ norm is $\int_{\mathbb{R}} |h_0^{\mathrm{raw}}(x)|^2\,dx = \sqrt{2} \neq 1$.
3. **`erratum_distStft_vs_whiteNoiseGabor_variance` (`levelset.tex:293–298, 323`,
   Proposition 3 `` and `\eqref{eq: def_Fxi}`, `README.md#formalization-notes`
   §3)**:
   at $z = 0$ ($u = 0, v = 0$), the unscaled distributional Gabor transform $V_g \xi(0, 0)$ of
   white noise $\xi \sim \mu_1$ has second moment $\mathbb{E}[|V_g \xi(0, 0)|^2] = 1$, whereas
   $\mathcal{F}[\xi](0)$ defined by `\eqref{eq: def_Fxi}` has variance
   `whiteNoiseVariance 0 = π ≠ 1` (`\mathcal{F}[\xi](u + iv) = \sqrt{\pi}\,V_g \xi(u, v)`).
4. **`erratum_whiteNoise_ae_not_in_range_L2` (`levelset.tex:395`, Theorem 2
   ``, `README.md#formalization-notes` §4)**:
   under $\mu_1$ (`whiteNoiseMeasure`), almost every sample $\xi \in \mathcal{S}'(\mathbb{R})$
   has non-square-summable Hermite coordinates, hence almost surely does not lie in the image of
   $L^2(\mathbb{R})$ (nor of the Schwartz space $\mathcal{S}(\mathbb{R}) \subseteq L^2(\mathbb{R})$)
   inside $\mathcal{S}'(\mathbb{R})$.
5. **`erratum_betaBound_zero_eq_one` (`levelset.tex:436, 481–485`, `README.md#formalization-notes`
   §5)**:
   at mode index $k = 0$, `radialProfileRatio 0 r = 1` for all $r \in \mathbb{R}$, so
   `betaBound 0 = 1` (`¬ betaBound 0 < 1`), explaining why $1 \le k \le k_0$ (`levelset.tex:424,
   438, 448`) is required rather than $k \in [0, k_0]$ (`levelset.tex:436`).
6. **`erratum_exp_sq_parenthesization` (`levelset.tex:499, 1023`, Theorem 5
   ``, `README.md#formalization-notes` §6)**:
   on the in-domain Theorem 5 witness $k_0 = 1$, $\delta = 1$ ($0 < \delta \le 1$), and
   $L = \exp(28 K + 1)$, the standing hypotheses $1 \le k_0$, $0 < \delta \le 1$,
   $\max(\sqrt{k_0/\pi}, \pi) < L$, and $(\exp(14 K / \delta))^2 < L$ all hold, whereas both
   $\delta\sqrt{\log L} - 14 K > 0$ (`levelset.tex:1023`) and $\exp((14 K / \delta)^2) < L$ fail.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology InnerProductSpace
open scoped Real ENNReal NNReal ComplexConjugate SchwartzMap

namespace Papers.arxiv_2105_02471

/-- Literal unedited $k = 0$ Rodrigues expression
`((-1)^0 / (2^(2*0 - 1/4) * π^0 * 0!)) * exp((3/2) π x²) * exp(-2 π x²) = 2^{1/4} exp(-π x² / 2)`.
-/
def rawHermitePolyZero (x : ℝ) : ℝ :=
  ((1 : ℝ) / ((2 : ℝ) ^ ((2 * (0 : ℝ)) - 1 / 4) * Real.pi ^ (0 : ℕ) * (Nat.factorial 0 : ℝ))) *
    Real.exp ((3 / 2 : ℝ) * Real.pi * x ^ 2) *
    Real.exp (-2 * Real.pi * x ^ 2)

/-- Unfolding lemma for `rawHermitePolyZero`. -/
theorem rawHermitePolyZero_def (x : ℝ) :
    rawHermitePolyZero x =
      ((1 : ℝ) /
          ((2 : ℝ) ^ ((2 * (0 : ℝ)) - 1 / 4) * Real.pi ^ (0 : ℕ) * (Nat.factorial 0 : ℝ))) *
        Real.exp ((3 / 2 : ℝ) * Real.pi * x ^ 2) *
        Real.exp (-2 * Real.pi * x ^ 2) :=
  rfl

/-- The literal $k = 0$ expression `rawHermitePolyZero` has weighted integral
`∫ x, (rawHermitePolyZero x)^2 * (gaussianWindow x).re = 2^{1/4} ≠ 1`. -/
theorem erratum_hermitePoly_k0_integral :
    (∫ x : ℝ, (rawHermitePolyZero x) ^ 2 * (gaussianWindow x).re) = (2 : ℝ) ^ (1 / 4 : ℝ) ∧
      (∫ x : ℝ, (rawHermitePolyZero x) ^ 2 * (gaussianWindow x).re) ≠ 1 := by
  have hfun : (fun x : ℝ ↦ (rawHermitePolyZero x) ^ 2 * (gaussianWindow x).re) =
      fun x : ℝ ↦ (2 : ℝ) ^ (3 / 4 : ℝ) * Real.exp (-(2 * Real.pi) * x ^ 2) := by
    ext x
    have hgw : (gaussianWindow x).re = (2 : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-Real.pi * x ^ 2) := by
      rw [gaussianWindow_apply, Complex.re_ofReal_mul]
      congr 1
      rw [← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.exp_ofReal_re]
    have hraw : rawHermitePolyZero x =
        (2 : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-(1 / 2 : ℝ) * Real.pi * x ^ 2) := by
      dsimp only [rawHermitePolyZero]
      simp only [mul_zero, zero_sub, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one,
        one_div, Real.rpow_neg zero_le_two, inv_inv]
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    rw [hraw, hgw, mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (1 / 4 : ℝ)) 2,
      ← Real.rpow_mul zero_le_two, Nat.cast_ofNat,
      ← Real.exp_nat_mul, Nat.cast_ofNat]
    have hexp :
        Real.exp (2 * (-(1 / 2 : ℝ) * Real.pi * x ^ 2)) * Real.exp (-Real.pi * x ^ 2) =
          Real.exp (-(2 * Real.pi) * x ^ 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc (2 : ℝ) ^ (1 / 4 * 2 : ℝ) * Real.exp (2 * (-(1 / 2 : ℝ) * Real.pi * x ^ 2)) *
            ((2 : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-Real.pi * x ^ 2))
        = ((2 : ℝ) ^ (1 / 4 * 2 : ℝ) * (2 : ℝ) ^ (1 / 4 : ℝ)) *
            (Real.exp (2 * (-(1 / 2 : ℝ) * Real.pi * x ^ 2)) * Real.exp (-Real.pi * x ^ 2)) := by
          ring
      _ = (2 : ℝ) ^ (3 / 4 : ℝ) * Real.exp (-(2 * Real.pi) * x ^ 2) := by
          rw [← Real.rpow_add zero_lt_two, hexp]
          norm_num
  have hint : ∫ x : ℝ, (rawHermitePolyZero x) ^ 2 * (gaussianWindow x).re =
      (2 : ℝ) ^ (1 / 4 : ℝ) := by
    rw [hfun, integral_const_mul, integral_gaussian (2 * Real.pi)]
    have hpi : Real.sqrt (Real.pi / (2 * Real.pi)) = (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
      have hdiv : Real.pi / (2 * Real.pi) = (2 : ℝ)⁻¹ := by
        field_simp [Real.pi_ne_zero]
      rw [hdiv, Real.sqrt_eq_rpow, ← Real.rpow_neg_one, ← Real.rpow_mul zero_le_two]
      norm_num
    rw [hpi, ← Real.rpow_add zero_lt_two]
    norm_num
  refine ⟨hint, ?_⟩
  rw [hint]
  exact (Real.one_lt_rpow one_lt_two (by positivity)).ne'

/-- Literal unedited $k = 0$ Hermite function without the square root on the normalization
constant:
`(((-1)^0) / (2^(2*0 - 1/2) * π^0 * 0!)) * exp(π x²) * exp(-2π x²) = √2 * exp(-π x²)`. -/
def rawHermiteFunZero (x : ℝ) : ℝ :=
  ((1 : ℝ) / ((2 : ℝ) ^ ((2 * (0 : ℝ)) - 1 / 2) * Real.pi ^ (0 : ℕ) * (Nat.factorial 0 : ℝ))) *
    Real.exp (Real.pi * x ^ 2) *
    Real.exp (-2 * Real.pi * x ^ 2)

/-- Unfolding lemma for `rawHermiteFunZero`. -/
theorem rawHermiteFunZero_def (x : ℝ) :
    rawHermiteFunZero x =
      ((1 : ℝ) /
          ((2 : ℝ) ^ ((2 * (0 : ℝ)) - 1 / 2) * Real.pi ^ (0 : ℕ) * (Nat.factorial 0 : ℝ))) *
        Real.exp (Real.pi * x ^ 2) *
        Real.exp (-2 * Real.pi * x ^ 2) :=
  rfl

/-- The unedited $k = 0$ Hermite expression `rawHermiteFunZero` has squared $L^2(\mathbb{R})$ norm
`∫ x, (rawHermiteFunZero x)^2 = √2 ≠ 1`. -/
theorem erratum_hermiteFunction_k0_norm_sq :
    (∫ x : ℝ, (rawHermiteFunZero x) ^ 2) = Real.sqrt 2 ∧
      (∫ x : ℝ, (rawHermiteFunZero x) ^ 2) ≠ 1 := by
  have hfun : (fun x : ℝ ↦ (rawHermiteFunZero x) ^ 2) =
      fun x : ℝ ↦ 2 * Real.exp (-(2 * Real.pi) * x ^ 2) := by
    ext x
    have hraw : rawHermiteFunZero x =
        (2 : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-Real.pi * x ^ 2) := by
      dsimp only [rawHermiteFunZero]
      simp only [mul_zero, zero_sub, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one,
        one_div, Real.rpow_neg zero_le_two, inv_inv]
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    rw [hraw, mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (1 / 2 : ℝ)) 2,
      ← Real.rpow_mul zero_le_two, Nat.cast_ofNat, ← Real.exp_nat_mul, Nat.cast_ofNat]
    congr 1
    · norm_num
    · congr 1; ring
  have hint : ∫ x : ℝ, (rawHermiteFunZero x) ^ 2 = Real.sqrt 2 := by
    rw [hfun, integral_const_mul, integral_gaussian (2 * Real.pi)]
    have hdiv : Real.pi / (2 * Real.pi) = 1 / 2 := by field_simp [Real.pi_ne_zero]
    rw [hdiv, Real.sqrt_div zero_le_one, Real.sqrt_one]
    field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne']
    exact (Real.sq_sqrt zero_le_two).symm
  refine ⟨hint, ?_⟩
  rw [hint]
  exact Real.one_lt_sqrt_two.ne'

/-- Under `whiteNoiseMeasure`, the unscaled distributional Gabor transform at the origin has
second moment `∫ ξ, ‖distStft gaussianWindowSchwartz ξ 0 0‖^2 dμ₁ = 1`, whereas
`whiteNoiseVariance 0 = π ≠ 1`. -/
theorem erratum_distStft_vs_whiteNoiseGabor_variance :
    (∫ ξ : 𝓢'(ℝ, ℂ), ‖distStft gaussianWindowSchwartz ξ 0 0‖ ^ 2 ∂whiteNoiseMeasure) = 1 ∧
      whiteNoiseVariance 0 = Real.pi ∧
      (∫ ξ : 𝓢'(ℝ, ℂ), ‖distStft gaussianWindowSchwartz ξ 0 0‖ ^ 2 ∂whiteNoiseMeasure) ≠
        whiteNoiseVariance 0 := by
  have hvar0 : whiteNoiseVariance 0 = Real.pi := whiteNoiseVariance_eq 0
  have hmean0 : ∫ η : 𝓢'(ℝ, ℂ), whiteNoiseGabor η 0 ∂whiteNoiseMeasure = 0 :=
    integral_whiteNoiseGabor 0
  have hint_fg :
      ∫ ξ : 𝓢'(ℝ, ℂ), ‖whiteNoiseGabor ξ 0‖ ^ 2 ∂whiteNoiseMeasure = Real.pi := by
    have h := hvar0
    rw [whiteNoiseVariance_def, hmean0] at h
    simpa only [sub_zero] using h
  have hrel : (fun ξ : 𝓢'(ℝ, ℂ) ↦ ‖whiteNoiseGabor ξ 0‖ ^ 2) =
      fun ξ : 𝓢'(ℝ, ℂ) ↦ Real.pi * ‖distStft gaussianWindowSchwartz ξ 0 0‖ ^ 2 := by
    ext ξ
    have h := whiteNoiseGabor_eq_sqrt_pi_mul_distStft ξ 0 0
    simp only [Complex.ofReal_zero, zero_mul, add_zero] at h
    rw [h, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      mul_pow, Real.sq_sqrt Real.pi_pos.le]
  rw [hrel, integral_const_mul] at hint_fg
  have hdist1 :
      ∫ ξ : 𝓢'(ℝ, ℂ), ‖distStft gaussianWindowSchwartz ξ 0 0‖ ^ 2 ∂whiteNoiseMeasure = 1 := by
    have hne : Real.pi ≠ 0 := Real.pi_ne_zero
    exact mul_left_cancel₀ hne (hint_fg.trans (mul_one Real.pi).symm)
  refine ⟨hdist1, hvar0, ?_⟩
  rw [hdist1, hvar0]
  linarith [Real.pi_gt_three]

/-- Under `whiteNoiseMeasure`, almost every tempered distribution `ξ` has non-square-summable
Hermite coordinates, so for every `lam : ℝ` and `k : ℕ`, `noisyModeSignal lam k ξ` almost surely
does not belong to the image of `L²(ℝ, ℂ)` (nor of `𝓢(ℝ, ℂ)`) in `𝓢'(ℝ, ℂ)`. -/
theorem erratum_whiteNoise_ae_not_in_range_L2 (lam : ℝ) (k : ℕ) :
    ∀ᵐ ξ ∂whiteNoiseMeasure,
      ¬ ∃ f : Lp ℂ 2 (volume : Measure ℝ), (f : 𝓢'(ℝ, ℂ)) = noisyModeSignal lam k ξ := by
  let P₀ : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)
  let evalRe : 𝓢'(ℝ, ℂ) → (ℕ → ℝ) := fun ξ n ↦ (ξ (paperHermiteSchwartz n)).re
  have hevalRe_meas : Measurable evalRe := by
    refine Measurable.of_eval fun n ↦ ?_
    have h := (PointwiseConvergenceCLM.evalCLM (RingHom.id ℂ) ℂ
      (paperHermiteSchwartz n)).continuous.borel_measurable
    rw [← BorelSpace.measurable_eq (α := ℂ)] at h
    exact Complex.measurable_re.comp h
  have hnot_summable_P₀ : ∀ᵐ ω ∂P₀, ¬ Summable (fun n : ℕ ↦ (ω n) ^ 2) := by
    have hexp_1d : ∫ x : ℝ, Real.exp (-(x ^ 2)) ∂(gaussianReal 0 1) = (Real.sqrt 3)⁻¹ := by
      rw [integral_gaussianReal_eq_integral_smul (hv := one_ne_zero)]
      have hfun : (fun x : ℝ ↦ gaussianPDFReal 0 1 x • Real.exp (-(x ^ 2))) =
          fun x : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(3 / 2 : ℝ) * x ^ 2) := by
        ext x
        rw [smul_eq_mul, gaussianPDFReal]
        simp only [NNReal.coe_one, mul_one, sub_zero]
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring
      rw [hfun, integral_const_mul, integral_gaussian (3 / 2 : ℝ)]
      have hdiv : Real.pi / (3 / 2 : ℝ) = 2 * Real.pi / 3 := by ring
      rw [hdiv, Real.sqrt_div (by positivity), inv_mul_eq_div,
        div_div_cancel_left₀ (Real.sqrt_pos.mpr (by positivity)).ne']
    have hexp_N : ∀ N : ℕ,
        ∫ ω : ℕ → ℝ, (∏ n ∈ Finset.range N, Real.exp (-((ω n) ^ 2))) ∂P₀ =
          ((Real.sqrt 3)⁻¹) ^ N := by
      intro N
      let s : Finset ℕ := Finset.range N
      let g : (Π i : s, ℝ) → ℝ := fun y ↦ ∏ i : s, Real.exp (-((y i) ^ 2))
      have hg_meas : AEStronglyMeasurable g (Measure.pi (fun _ : s ↦ gaussianReal 0 1)) := by
        refine Finset.aestronglyMeasurable_fun_prod Finset.univ fun i _ ↦ ?_
        exact ((Real.continuous_exp.comp (continuous_id.pow 2).neg).measurable
          |>.aestronglyMeasurable).comp_quasiMeasurePreserving
          (measurePreserving_eval _ i).quasiMeasurePreserving
      have hfun : (fun ω : ℕ → ℝ ↦ ∏ n ∈ s, Real.exp (-((ω n) ^ 2))) =
          fun ω : ℕ → ℝ ↦ g (s.restrict ω) := by
        ext ω
        exact (Finset.prod_coe_sort s (fun n ↦ Real.exp (-((ω n) ^ 2)))).symm
      rw [hfun, integral_restrict_infinitePi (μ := fun _ : ℕ ↦ gaussianReal 0 1) hg_meas,
        integral_fintype_prod_eq_prod (μ := fun _ : s ↦ gaussianReal 0 1)
          (fun _ : s ↦ fun x : ℝ ↦ Real.exp (-(x ^ 2))),
        Finset.prod_coe_sort s (fun _ ↦ ∫ x : ℝ, Real.exp (-(x ^ 2)) ∂(gaussianReal 0 1)),
        Finset.prod_const, Finset.card_range]
      rw [hexp_1d]
    let SB : ℕ → Set (ℕ → ℝ) := fun B ↦
      ⋂ N : ℕ, {ω : ℕ → ℝ | ∑ n ∈ Finset.range N, (ω n) ^ 2 ≤ (B : ℝ)}
    have hSB_meas : ∀ B : ℕ, MeasurableSet (SB B) := fun B ↦
      MeasurableSet.iInter fun N ↦ measurableSet_le
        (Finset.measurable_sum (Finset.range N) fun n _ ↦ (measurable_pi_apply n).pow_const 2)
        measurable_const
    have hSB_zero : ∀ B : ℕ, P₀ (SB B) = 0 := fun B ↦ by
      have hreal_zero : P₀.real (SB B) = 0 := by
        refine le_antisymm ?_ measureReal_nonneg
        have hbd : ∀ N : ℕ,
            Real.exp (-(B : ℝ)) * P₀.real (SB B) ≤ ((Real.sqrt 3)⁻¹) ^ N := fun N ↦ by
          have hint_prod : Integrable
              (fun ω : ℕ → ℝ ↦ ∏ n ∈ Finset.range N, Real.exp (-((ω n) ^ 2))) P₀ := by
            refine Integrable.of_bound ?_ 1 (.of_forall fun ω ↦ ?_)
            · refine Finset.aestronglyMeasurable_fun_prod (Finset.range N) fun n _ ↦ ?_
              exact ((Real.continuous_exp.comp (continuous_id.pow 2).neg).measurable.comp
                (measurable_pi_apply n)).aestronglyMeasurable
            · rw [Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ ↦ Real.exp_nonneg _),
                ← Real.exp_sum]
              exact Real.exp_le_one_iff.mpr
                (Finset.sum_nonpos fun n _ ↦ neg_nonpos.mpr (sq_nonneg _))
          have h1 : ∫ ω in SB B, Real.exp (-(B : ℝ)) ∂P₀ ≤
              ∫ ω in SB B, (∏ n ∈ Finset.range N, Real.exp (-((ω n) ^ 2))) ∂P₀ := by
            refine setIntegral_mono_on (integrableOn_const (hs := measure_lt_top P₀ _ |>.ne))
              hint_prod.integrableOn (hSB_meas B) fun ω hω ↦ ?_
            rw [← Real.exp_sum]
            refine Real.exp_le_exp.mpr ?_
            have hleB : ∑ n ∈ Finset.range N, (ω n) ^ 2 ≤ (B : ℝ) := mem_iInter.mp hω N
            have hneg_sum : ∑ n ∈ Finset.range N, -((ω n) ^ 2) =
                -(∑ n ∈ Finset.range N, (ω n) ^ 2) := Finset.sum_neg_distrib _
            linarith
          have h2 : ∫ ω in SB B, (∏ n ∈ Finset.range N, Real.exp (-((ω n) ^ 2))) ∂P₀ ≤
              ∫ ω : ℕ → ℝ, (∏ n ∈ Finset.range N, Real.exp (-((ω n) ^ 2))) ∂P₀ :=
            setIntegral_le_integral hint_prod
              (.of_forall fun ω ↦ Finset.prod_nonneg fun _ _ ↦ Real.exp_nonneg _)
          rw [setIntegral_const, smul_eq_mul, mul_comm] at h1
          exact (h1.trans h2).trans_eq (hexp_N N)
        have htend0 : Tendsto (fun N : ℕ ↦ ((Real.sqrt 3)⁻¹) ^ N) atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
            (inv_lt_one_of_one_lt₀ (by rw [Real.lt_sqrt zero_le_one]; norm_num))
        have hprod_le0 : Real.exp (-(B : ℝ)) * P₀.real (SB B) ≤ 0 :=
          ge_of_tendsto htend0 (Eventually.of_forall hbd)
        exact nonpos_of_mul_nonpos_right hprod_le0 (Real.exp_pos _)
      exact (measureReal_eq_zero_iff (h := measure_ne_top P₀ _)).mp hreal_zero
    have hsub : {ω : ℕ → ℝ | ¬ ¬ Summable (fun n : ℕ ↦ (ω n) ^ 2)} ⊆ ⋃ B : ℕ, SB B := by
      intro ω hω
      rw [mem_ofPred_eq, not_not] at hω
      obtain ⟨B, hB⟩ := exists_nat_ge (∑' n : ℕ, (ω n) ^ 2)
      exact mem_iUnion.mpr ⟨B, mem_iInter.mpr fun N ↦
        (hω.sum_le_tsum (Finset.range N) (fun n _ ↦ sq_nonneg _)).trans hB⟩
    rw [ae_iff]
    exact measure_mono_null hsub (measure_iUnion_null hSB_zero)
  have hae_pull : ∀ᵐ ξ ∂whiteNoiseMeasure, ¬ Summable (fun n : ℕ ↦ (evalRe ξ n) ^ 2) := by
    have hmeas_set : MeasurableSet {ω : ℕ → ℝ | ¬ ¬ Summable (fun n : ℕ ↦ (ω n) ^ 2)} := by
      have heq : {ω : ℕ → ℝ | ¬ ¬ Summable (fun n : ℕ ↦ (ω n) ^ 2)} =
          ⋃ B : ℕ, ⋂ N : ℕ, {ω : ℕ → ℝ | ∑ n ∈ Finset.range N, (ω n) ^ 2 ≤ (B : ℝ)} := by
        ext ω
        simp only [mem_ofPred_eq, not_not, mem_iUnion, mem_iInter]
        refine ⟨fun h ↦ ?_, fun ⟨B, hB⟩ ↦
          summable_of_sum_range_le (fun n ↦ sq_nonneg (ω n)) hB⟩
        obtain ⟨B, hB⟩ := exists_nat_ge (∑' n : ℕ, (ω n) ^ 2)
        exact ⟨B, fun N ↦ (h.sum_le_tsum (Finset.range N) (fun n _ ↦ sq_nonneg _)).trans hB⟩
      rw [heq]
      refine MeasurableSet.iUnion fun B ↦ MeasurableSet.iInter fun N ↦ ?_
      exact measurableSet_le
        (Finset.measurable_sum (Finset.range N) fun n _ ↦ (measurable_pi_apply n).pow_const 2)
        measurable_const
    rw [ae_iff]
    have hpre : {ξ : 𝓢'(ℝ, ℂ) | ¬ ¬ Summable (fun n : ℕ ↦ (evalRe ξ n) ^ 2)} =
        evalRe ⁻¹' {ω : ℕ → ℝ | ¬ ¬ Summable (fun n : ℕ ↦ (ω n) ^ 2)} := rfl
    rw [hpre, ← Measure.map_apply hevalRe_meas hmeas_set,
      hasLaw_eval_paperHermite_whiteNoiseMeasure.map_eq]
    exact ae_iff.mp hnot_summable_P₀
  filter_upwards [hae_pull] with ξ hξ ⟨f, hf⟩
  apply hξ
  let g : Lp ℂ 2 (volume : Measure ℝ) := f - (lam : ℂ) • paperHermiteLp k
  have hg_eq : (g : 𝓢'(ℝ, ℂ)) = ξ := by
    let T := MeasureTheory.Lp.toTemperedDistributionCLM (E := ℝ) ℂ (volume : Measure ℝ) 2
    have hlin : (g : 𝓢'(ℝ, ℂ)) = (f : 𝓢'(ℝ, ℂ)) - (lam : ℂ) • (paperHermiteLp k : 𝓢'(ℝ, ℂ)) := by
      change T (f - (lam : ℂ) • paperHermiteLp k) = T f - (lam : ℂ) • T (paperHermiteLp k)
      rw [map_sub, map_smul]
    rw [hlin, hf, noisyModeSignal_def]
    abel
  have hcoeff : ∀ n : ℕ, ξ (paperHermiteSchwartz n) = ⟪paperHermiteLp n, g⟫_ℂ := by
    intro n
    rw [← hg_eq, MeasureTheory.Lp.toTemperedDistribution_apply, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_paperHermiteLp n] with t ht
    rw [ht, paperHermiteSchwartz_apply, paperHermite_def, RCLike.inner_apply,
      starRingEnd_apply, Complex.star_def, Complex.conj_ofReal, smul_eq_mul, mul_comm]
  have hsumm_g : Summable (fun n : ℕ ↦ ‖⟪paperHermiteBasis n, g⟫_ℂ‖ ^ 2) := by
    have hparseval := paperHermiteBasis.hasSum_inner_mul_inner g g
    have hre := hparseval.map Complex.reCLM Complex.reCLM.continuous
    have hfun : (⇑Complex.reCLM ∘ fun n : ℕ ↦
        ⟪g, paperHermiteBasis n⟫_ℂ * ⟪paperHermiteBasis n, g⟫_ℂ) =
        fun n : ℕ ↦ ‖⟪paperHermiteBasis n, g⟫_ℂ‖ ^ 2 := by
      ext n
      change (⟪g, paperHermiteBasis n⟫_ℂ * ⟪paperHermiteBasis n, g⟫_ℂ).re = _
      rw [mul_comm, ← inner_conj_symm g (paperHermiteBasis n), Complex.mul_conj,
        Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    rw [hfun] at hre
    exact hre.summable
  refine Summable.of_nonneg_of_le (fun n ↦ sq_nonneg _) (fun n ↦ ?_) hsumm_g
  dsimp only [evalRe]
  rw [hcoeff n]
  change (⟪paperHermiteBasis n, g⟫_ℂ).re ^ 2 ≤ ‖⟪paperHermiteBasis n, g⟫_ℂ‖ ^ 2
  exact sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _)]; exact Complex.abs_re_le_norm _)

/-- At mode index `k = 0`, `radialProfileRatio 0 r = 1` for every `r` and `betaBound 0 = 1`, so
`¬ betaBound 0 < 1`. -/
theorem erratum_betaBound_zero_eq_one :
    (∀ r : ℝ, radialProfileRatio 0 r = 1) ∧ betaBound 0 = 1 ∧ ¬ betaBound 0 < 1 := by
  have hrat : ∀ r : ℝ, radialProfileRatio 0 r = 1 := fun r ↦ by
    simp [radialProfileRatio_def]
  have hbeta : betaBound 0 = 1 := by
    simp [betaBound_def, hrat]
  exact ⟨hrat, hbeta, by rw [hbeta]; exact lt_irrefl 1⟩

/-- On the parameters `k₀ = 1`, `delta = 1`, and `L = exp(28 K + 1)`, the bounds `1 ≤ k₀`,
`0 < delta ≤ 1`, `max (√(k₀ / π)) π < L`, and `(exp(14 K / delta))^2 < L` all hold, whereas
both `0 < delta * √(log L) - 14 K` and `exp((14 K / delta)^2) < L` fail. -/
theorem erratum_exp_sq_parenthesization :
    let k₀ : ℕ := 1
    let delta : ℝ := 1
    let L : ℝ := Real.exp (28 * whiteNoiseBoundConst + 1)
    1 ≤ k₀ ∧ 0 < delta ∧ delta ≤ 1 ∧
      max (Real.sqrt ((k₀ : ℝ) / Real.pi)) Real.pi < L ∧
      (Real.exp (14 * whiteNoiseBoundConst / delta)) ^ 2 < L ∧
      ¬ (0 < delta * Real.sqrt (Real.log L) - 14 * whiteNoiseBoundConst) ∧
      ¬ (Real.exp ((14 * whiteNoiseBoundConst / delta) ^ 2) < L) := by
  intro k₀ delta L
  have hK_gt4 : 4 < whiteNoiseBoundConst := by
    rw [whiteNoiseBoundConst_def, gaborGamma2Const_def]
    have hsqrt_pi : 1 < Real.sqrt Real.pi := by
      rw [Real.lt_sqrt zero_le_one]
      linarith [Real.pi_gt_three]
    have hterm_pos :
        0 < 28 * Real.sqrt 2 / ((Real.sqrt 2 - 1) * Real.sqrt (Real.log 2)) := by
      have hs2 : 1 < Real.sqrt 2 := Real.one_lt_sqrt_two
      have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
      positivity
    linarith
  have h14K_sq : 28 * whiteNoiseBoundConst + 1 < (14 * whiteNoiseBoundConst) ^ 2 := by
    nlinarith
  refine ⟨le_rfl, zero_lt_one, le_rfl, ?_, ?_, ?_, ?_⟩
  · have hsqrt_le_pi : Real.sqrt (((1 : ℕ) : ℝ) / Real.pi) ≤ Real.pi := by
      have hdiv_le1 : (1 : ℝ) / Real.pi ≤ 1 :=
        div_le_one_of_le₀ (by linarith [Real.pi_gt_three]) Real.pi_pos.le
      have hs1 : Real.sqrt ((1 : ℝ) / Real.pi) ≤ 1 := by
        simpa using Real.sqrt_le_sqrt hdiv_le1
      simpa using hs1.trans (by linarith [Real.pi_gt_three])
    rw [max_eq_right hsqrt_le_pi]
    have hpi4 : Real.pi < 4 := Real.pi_lt_four
    have hexp_ge : 28 * whiteNoiseBoundConst + 2 ≤ L := by
      have h := Real.add_one_le_exp (28 * whiteNoiseBoundConst + 1)
      dsimp only [L]
      linarith
    linarith
  · dsimp only [delta, L]
    rw [div_one, ← Real.exp_nat_mul]
    refine Real.exp_lt_exp.mpr ?_
    push_cast
    linarith
  · dsimp only [delta, L]
    rw [one_mul, Real.log_exp]
    have hsqrt_lt :
        Real.sqrt (28 * whiteNoiseBoundConst + 1) < 14 * whiteNoiseBoundConst :=
      (Real.sqrt_lt' (by linarith)).mpr h14K_sq
    linarith
  · dsimp only [delta, L]
    rw [div_one, not_lt]
    exact Real.exp_le_exp.mpr h14K_sq.le

end Papers.arxiv_2105_02471
