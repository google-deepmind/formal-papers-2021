module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yue You, Mark van der Laan, Philip Collender, Qu Cheng, Alan Hubbard, Nicholas P Jewell,
Zhiyue Tom Hu, Robin Mejia, Justin Remais, "Estimation of population size based on capture
recapture designs and evaluation of the estimation reliability", arXiv:2105.05373 (v1),
https://arxiv.org/abs/2105.05373. Original paper copyright (c) 2021 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2105_05373.LinearModel
public import Papers.arxiv_2105_05373.TMLEAsymptotics

/-!
# Plug-In NPMLE Asymptotic Linearity for Linear-Constraint and Log-Linear Models

This module proves asymptotic linearity for the linear-constraint and log-linear empirical plug-in
NPMLEs from Section 3 (lines 404–428) and Appendix A.6 (line 1501) of
`main.tex` (`arXiv:2105.05373v1`), along with shared quadratic
ratio Taylor-remainder lemmas reused by the independence and conditional-independence plug-in
NPMLEs in `PlugInIndependenceNPMLE.lean`:

- Shared quadratic rate helpers (`isLittleOPInvSqrt_of_quad_bound`, `abs_ratio_taylor_rem_le`,
  `max_three_sq_le`).
- Asymptotic linearity of the linear-constraint plug-in NPMLE $\Psi_f(P_n)$
  (`npmleLinear_asymptotically_linear`).
- Asymptotic linearity of the log-linear plug-in NPMLE $\Psi_I(P_n)$
  (`npmleLogLinear_asymptotically_linear`, Appendix A.6 line 1501).

## Main declarations

- `Papers.arxiv_2105_05373.isLittleOPInvSqrt_of_quad_bound`,
  `Papers.arxiv_2105_05373.abs_ratio_taylor_rem_le`,
  `Papers.arxiv_2105_05373.max_three_sq_le`:
  shared second-order ratio remainder and $o_P(n^{-1/2})$ transfer bounds.
- `Papers.arxiv_2105_05373.npmleLinear_asymptotically_linear`:
  asymptotic linearity of $\Psi_f(P_n)$ (Section 3 line 413).
- `Papers.arxiv_2105_05373.npmleLogLinear_asymptotically_linear`:
  asymptotic linearity of $\Psi_I(P_n)$ (Appendix A.6 line 1501).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2105.05373v1`):
- Section 3 (lines 404–428): `npmleLinear_asymptotically_linear`.
- Appendix A.6 (line 1501): `npmleLogLinear_asymptotically_linear`.

## Formalization Notes

In Section 3 (line 413), the prose mentions $D^*_\Phi(P_0)$ for $\Psi_f(P_n)$ where $D^*_f(P_0)$
is intended (matching eq. `` and line 419); see
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2105_05373

open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology
open Filter Finset MeasureTheory ProbabilityTheory

section QuadraticRatioHelpers

/-- Second-order remainder rate transfer: if three perturbation coordinates satisfy
$r_1, r_2, r_3 = o_P(n^{-1/4})$ and eventually $|rem| \le C (r_1^2 + r_2^2 + r_3^2)$ whenever
$|r_1|, |r_2|, |r_3| < s$ ($s > 0$), then $rem = o_P(n^{-1/2})$. -/
theorem isLittleOPInvSqrt_of_quad_bound {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {r₁ r₂ r₃ rem : ℕ → Ω → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hr₁ : IsLittleOPInvFourthRoot μ r₁)
    (hr₂ : IsLittleOPInvFourthRoot μ r₂)
    (hr₃ : IsLittleOPInvFourthRoot μ r₃)
    (hs : ℝ) (hs_pos : 0 < hs)
    (hgood : ∀ᶠ n : ℕ in atTop, ∀ ω,
      |r₁ n ω| < hs → |r₂ n ω| < hs → |r₃ n ω| < hs →
        |rem n ω| ≤ C * (r₁ n ω ^ 2 + r₂ n ω ^ 2 + r₃ n ω ^ 2)) :
    IsLittleOPInvSqrt μ rem := by
  have hsq : IsLittleOPInvSqrt μ (fun n ω ↦ C * (r₁ n ω ^ 2 + r₂ n ω ^ 2 + r₃ n ω ^ 2)) := by
    have hs₁ := isLittleOPInvSqrt_sq_of_invFourthRoot hr₁
    have hs₂ := isLittleOPInvSqrt_sq_of_invFourthRoot hr₂
    have hs₃ := isLittleOPInvSqrt_sq_of_invFourthRoot hr₃
    have hsum := tendstoInMeasure_zero_const_mul C
      (tendstoInMeasure_zero_add (tendstoInMeasure_zero_add hs₁ hs₂) hs₃)
    refine tendstoInMeasure_zero_of_abs_le hsum (Eventually.of_forall fun n ω ↦ ?_)
    dsimp only
    have heq :
        Real.sqrt (n : ℝ) * (C * (r₁ n ω ^ 2 + r₂ n ω ^ 2 + r₃ n ω ^ 2)) =
        C * ((Real.sqrt (n : ℝ) * r₁ n ω ^ 2 + Real.sqrt (n : ℝ) * r₂ n ω ^ 2) +
          Real.sqrt (n : ℝ) * r₃ n ω ^ 2) := by ring
    rw [heq]
  have hc₁ := hr₁.tendstoInMeasure_zero
  have hc₂ := hr₂.tendstoInMeasure_zero
  have hc₃ := hr₃.tendstoInMeasure_zero
  rw [isLittleOPInvSqrt_def, tendstoInMeasure_iff_norm]
  rw [isLittleOPInvSqrt_def, tendstoInMeasure_iff_norm] at hsq
  rw [tendstoInMeasure_iff_norm] at hc₁ hc₂ hc₃
  intro ε hε
  have hsqε := hsq ε hε
  have hc₁s := hc₁ hs hs_pos
  have hc₂s := hc₂ hs hs_pos
  have hc₃s := hc₃ hs hs_pos
  simp only [Pi.zero_apply, sub_zero, Real.norm_eq_abs] at hsqε hc₁s hc₂s hc₃s ⊢
  have htot :
      Tendsto (fun n : ℕ ↦
          μ {ω | ε ≤ |Real.sqrt (n : ℝ) * (C * (r₁ n ω ^ 2 + r₂ n ω ^ 2 + r₃ n ω ^ 2))|} +
          (μ {ω | hs ≤ |r₁ n ω|} + μ {ω | hs ≤ |r₂ n ω|} + μ {ω | hs ≤ |r₃ n ω|}))
        atTop (𝓝 0) := by
    have ht := hsqε.add ((hc₁s.add hc₂s).add hc₃s)
    simpa only [add_zero] using ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htot
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [hgood] with n hn
  let E := {ω | hs ≤ |r₁ n ω|} ∪ {ω | hs ≤ |r₂ n ω|} ∪ {ω | hs ≤ |r₃ n ω|}
  let S := {ω | ε ≤ |Real.sqrt (n : ℝ) * (C * (r₁ n ω ^ 2 + r₂ n ω ^ 2 + r₃ n ω ^ 2))|}
  have hsub : {ω | ε ≤ |Real.sqrt (n : ℝ) * rem n ω|} ⊆ S ∪ E := fun ω hω ↦ by
    by_cases h1 : hs ≤ |r₁ n ω|
    · right; left; left; exact h1
    · by_cases h2 : hs ≤ |r₂ n ω|
      · right; left; right; exact h2
      · by_cases h3 : hs ≤ |r₃ n ω|
        · right; right; exact h3
        · left
          have hb := hn ω (not_le.mp h1) (not_le.mp h2) (not_le.mp h3)
          have hmem : ε ≤ |Real.sqrt (n : ℝ) * rem n ω| := hω
          rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] at hmem
          have hub :
              Real.sqrt (n : ℝ) * |rem n ω| ≤
                |Real.sqrt (n : ℝ) * (C * (r₁ n ω ^ 2 + r₂ n ω ^ 2 + r₃ n ω ^ 2))| := by
            rw [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _)
              (mul_nonneg hC (by positivity)))]
            exact mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg _)
          exact hmem.trans hub
  calc
    μ {ω | ε ≤ |Real.sqrt (n : ℝ) * rem n ω|}
      ≤ μ (S ∪ E) := measure_mono hsub
    _ ≤ μ S + μ E := measure_union_le _ _
    _ ≤ μ S + (μ {ω | hs ≤ |r₁ n ω|} + μ {ω | hs ≤ |r₂ n ω|} + μ {ω | hs ≤ |r₃ n ω|}) := by
        refine add_le_add le_rfl ?_
        calc
          μ E ≤ μ ({ω | hs ≤ |r₁ n ω|} ∪ {ω | hs ≤ |r₂ n ω|}) + μ {ω | hs ≤ |r₃ n ω|} :=
              measure_union_le _ _
          _ ≤ μ {ω | hs ≤ |r₁ n ω|} + μ {ω | hs ≤ |r₂ n ω|} + μ {ω | hs ≤ |r₃ n ω|} :=
              add_le_add (measure_union_le _ _) le_rfl

/-- Second-order Taylor remainder bound for a smooth ratio $(N_0 + \Delta N) / (d_0 + \Delta D)$
when the denominator perturbation decomposes into linear and quadratic parts
$\Delta D = D_1 + D_2$. -/
theorem abs_ratio_taylor_rem_le
    {N₀ d₀ ΔN ΔD dN dD D₁ D₂ δ : ℝ}
    (hδ : 0 < δ) (hd₀ : d₀ ≠ 0) (hD_pos : δ ≤ |d₀ + ΔD|)
    (hdN_nn : 0 ≤ dN) (hdD_nn : 0 ≤ dD)
    (hΔN_bound : |ΔN| ≤ dN) (hΔD_bound : |ΔD| ≤ dD)
    (hD₁_bound : |D₁| ≤ dD) (hD₂_bound : |D₂| ≤ dD ^ 2)
    (hquad : ΔD = D₁ + D₂) :
    |(N₀ + ΔN) / (d₀ + ΔD) - N₀ / d₀ - (d₀ * ΔN - N₀ * D₁) / d₀ ^ 2| ≤
      (|d₀| * (dN * dD) + |N₀| * (|d₀| * dD ^ 2 + dD ^ 2)) / (δ * d₀ ^ 2) := by
  have hd_ne : d₀ + ΔD ≠ 0 := abs_pos.mp (lt_of_lt_of_le hδ hD_pos)
  have hden_pos : 0 < δ * d₀ ^ 2 := mul_pos hδ (sq_pos_of_ne_zero hd₀)
  have hid :
      (N₀ + ΔN) / (d₀ + ΔD) - N₀ / d₀ - (d₀ * ΔN - N₀ * D₁) / d₀ ^ 2 =
        (-d₀ * (ΔN * ΔD) + N₀ * (-d₀ * D₂ + ΔD * D₁)) / ((d₀ + ΔD) * d₀ ^ 2) := by
    field_simp [hd_ne, hd₀]
    rw [hquad]
    ring
  rw [hid, abs_div, abs_mul, abs_of_nonneg (sq_nonneg d₀)]
  have hnum_le :
      |-d₀ * (ΔN * ΔD) + N₀ * (-d₀ * D₂ + ΔD * D₁)| ≤
        |d₀| * (dN * dD) + |N₀| * (|d₀| * dD ^ 2 + dD ^ 2) := by
    have ht1 := abs_add_le (-d₀ * (ΔN * ΔD)) (N₀ * (-d₀ * D₂ + ΔD * D₁))
    have ht2 := abs_add_le (-d₀ * D₂) (ΔD * D₁)
    rw [abs_mul, abs_neg, abs_mul] at ht1
    rw [abs_mul, abs_neg, abs_mul] at ht2
    have h1 : |ΔN| * |ΔD| ≤ dN * dD :=
      mul_le_mul hΔN_bound hΔD_bound (abs_nonneg _) hdN_nn
    have h2 : |ΔD| * |D₁| ≤ dD ^ 2 := by
      rw [sq]
      exact mul_le_mul hΔD_bound hD₁_bound (abs_nonneg _) hdD_nn
    have h3 : |d₀| * |D₂| ≤ |d₀| * dD ^ 2 :=
      mul_le_mul_of_nonneg_left hD₂_bound (abs_nonneg _)
    have h4 : |d₀| * (|ΔN| * |ΔD|) ≤ |d₀| * (dN * dD) :=
      mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    have h5 : |N₀| * |(-d₀) * D₂ + ΔD * D₁| ≤ |N₀| * (|d₀| * dD ^ 2 + dD ^ 2) :=
      mul_le_mul_of_nonneg_left (ht2.trans (add_le_add h3 h2)) (abs_nonneg _)
    calc
      |-d₀ * (ΔN * ΔD) + N₀ * (-d₀ * D₂ + ΔD * D₁)|
        ≤ |d₀| * (|ΔN| * |ΔD|) + |N₀| * |(-d₀) * D₂ + ΔD * D₁| := by
          simpa only [abs_mul, abs_neg] using ht1
      _ ≤ |d₀| * (dN * dD) + |N₀| * (|d₀| * dD ^ 2 + dD ^ 2) := add_le_add h4 h5
  have hden_ge : δ * d₀ ^ 2 ≤ |d₀ + ΔD| * d₀ ^ 2 :=
    mul_le_mul_of_nonneg_right hD_pos (sq_nonneg d₀)
  calc
    |-d₀ * (ΔN * ΔD) + N₀ * (-d₀ * D₂ + ΔD * D₁)| / (|d₀ + ΔD| * d₀ ^ 2)
      ≤ (|d₀| * (dN * dD) + |N₀| * (|d₀| * dD ^ 2 + dD ^ 2)) / (|d₀ + ΔD| * d₀ ^ 2) :=
        div_le_div_of_nonneg_right hnum_le (mul_nonneg (abs_nonneg _) (sq_nonneg _))
    _ ≤ (|d₀| * (dN * dD) + |N₀| * (|d₀| * dD ^ 2 + dD ^ 2)) / (δ * d₀ ^ 2) :=
        div_le_div_of_nonneg_left (by positivity) hden_pos hden_ge

/-- The square of the maximum of three absolute values is bounded by the sum of squares. -/
theorem max_three_sq_le (u₁ u₂ u₃ : ℝ) :
    max |u₁| (max |u₂| |u₃|) ^ 2 ≤ u₁ ^ 2 + u₂ ^ 2 + u₃ ^ 2 := by
  have ha₁ : 0 ≤ u₁ ^ 2 := sq_nonneg u₁
  have ha₂ : 0 ≤ u₂ ^ 2 := sq_nonneg u₂
  have ha₃ : 0 ≤ u₃ ^ 2 := sq_nonneg u₃
  rcases le_total |u₁| (max |u₂| |u₃|) with h | h
  · rw [max_eq_right h]
    rcases le_total |u₂| |u₃| with h23 | h23
    · rw [max_eq_right h23, sq_abs]; linarith
    · rw [max_eq_left h23, sq_abs]; linarith
  · rw [max_eq_left h, sq_abs]; linarith

end QuadraticRatioHelpers

section LinearAndLogLinearNPMLE

/-- **Asymptotic linearity of the linear-constraint NPMLE $\Psi_f(P_n)$**: for any linear
constraint function $f$ with $f(0) - P_0 f \neq 0$,
$\Psi_f(P_n) - \Psi_f(P_0) = (P_n - P_0) D^*_f(P_0) + o_P(n^{-1/2})$. -/
theorem npmleLinear_asymptotically_linear {K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : ℕ → Ω → ObservedHistory K} {P₀ : ObservedHistory K → ℝ}
    (hP₀ : IsObservedDist P₀)
    (hB_meas : ∀ i, Measurable (B i))
    (hB_indep : iIndepFun B μ)
    (hB_law : ∀ i (b : ObservedHistory K), (μ {ω | B i ω = b}).toReal = P₀ b)
    (f : CaptureHistory K → ℝ)
    (hden : f (zeroHistory K) - linearObservedMean f P₀ ≠ 0) :
    IsLittleOPInvSqrt μ (fun n ω ↦
      (psiLinear f (empiricalCellDist B n ω) - psiLinear f P₀) -
      (observedExpectation (empiricalCellDist B n ω) (eifLinear f P₀) -
        observedExpectation P₀ (eifLinear f P₀))) := by
  set c := f (zeroHistory K)
  set m₀ := linearObservedMean f P₀
  set d₀ := c - m₀
  have hd₀_ne : d₀ ≠ 0 := hden
  have hmean_rate : IsLittleOPInvFourthRoot μ
      (fun n ω ↦ linearObservedMean f (empiricalCellDist B n ω) - m₀) := by
    have hsum := tendstoInMeasure_zero_sum (Finset.univ : Finset (ObservedHistory K)) fun b _ ↦
      tendstoInMeasure_zero_const_mul (f b.1)
        (isLittleOPInvFourthRoot_empiricalCellDist_sub hB_meas hB_indep hB_law b)
    refine tendstoInMeasure_zero_of_abs_le hsum (Eventually.of_forall fun n ω ↦ ?_)
    dsimp only
    have heq :
        Real.sqrt (Real.sqrt (n : ℝ)) * (linearObservedMean f (empiricalCellDist B n ω) - m₀) =
        ∑ b : ObservedHistory K,
          f b.1 * (Real.sqrt (Real.sqrt (n : ℝ)) * (empiricalCellDist B n ω b - P₀ b)) := by
      simp only [m₀, linearObservedMean_def, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ by ring
    rw [heq]
  have hmean_sq : IsLittleOPInvSqrt μ
      (fun n ω ↦ (linearObservedMean f (empiricalCellDist B n ω) - m₀) ^ 2) :=
    isLittleOPInvSqrt_sq_of_invFourthRoot hmean_rate
  have hmean_cons : TendstoInMeasure μ
      (fun n ω ↦ linearObservedMean f (empiricalCellDist B n ω) - m₀) atTop 0 :=
    hmean_rate.tendstoInMeasure_zero
  let δ : ℝ := |d₀| / 2
  have hδ_pos : 0 < δ := half_pos (abs_pos.mpr hd₀_ne)
  let C : ℝ := |c| / (δ * d₀ ^ 2)
  have hC_nn : 0 ≤ C := by positivity
  rw [isLittleOPInvSqrt_def, tendstoInMeasure_iff_norm]
  have hsq_norm := tendstoInMeasure_iff_norm.mp (tendstoInMeasure_zero_const_mul C hmean_sq)
  have hcons_norm := tendstoInMeasure_iff_norm.mp hmean_cons
  intro ε hε
  have hsqε := hsq_norm ε hε
  have hconsδ := hcons_norm δ hδ_pos
  simp only [Pi.zero_apply, sub_zero, Real.norm_eq_abs] at hsqε hconsδ ⊢
  have htot := hsqε.add hconsδ
  rw [add_zero] at htot
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htot
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
  have hn_pos : 0 < n := hn
  calc
    μ {ω | ε ≤ |Real.sqrt (n : ℝ) *
        ((psiLinear f (empiricalCellDist B n ω) - psiLinear f P₀) -
          (observedExpectation (empiricalCellDist B n ω) (eifLinear f P₀) -
            observedExpectation P₀ (eifLinear f P₀)))|}
      ≤ μ ({ω | ε ≤ |C * (Real.sqrt (n : ℝ) *
            (linearObservedMean f (empiricalCellDist B n ω) - m₀) ^ 2)|} ∪
          {ω | δ ≤ |linearObservedMean f (empiricalCellDist B n ω) - m₀|}) := by
        refine measure_mono fun ω hω ↦ ?_
        by_cases hgood : |linearObservedMean f (empiricalCellDist B n ω) - m₀| < δ
        · left
          set mn := linearObservedMean f (empiricalCellDist B n ω)
          have hdn_lb : δ ≤ |c - mn| := by
            have htri : |d₀| ≤ |c - mn| + |mn - m₀| := by
              have hsplit : d₀ = (c - mn) + (mn - m₀) := by simp only [d₀]; ring
              rw [hsplit]; exact abs_add_le _ _
            have h2δ : 2 * δ = |d₀| := by simp only [δ]; ring
            linarith
          have hdn_ne : c - mn ≠ 0 := abs_pos.mp (lt_of_lt_of_le hδ_pos hdn_lb)
          have heif_diff :
              observedExpectation (empiricalCellDist B n ω) (eifLinear f P₀) -
                observedExpectation P₀ (eifLinear f P₀) =
              c / d₀ ^ 2 * (mn - m₀) := by
            rw [observedExpectation_eifLinear f hP₀, sub_zero]
            have hPn := isObservedDist_empiricalCellDist B hn_pos ω
            rw [observedExpectation_def]
            simp_rw [eifLinear_def, mul_assoc, ← Finset.mul_sum, sub_mul, Finset.sum_sub_distrib,
              ← Finset.mul_sum, hPn.2, mul_one]
            simp only [c, d₀, m₀, mn, linearObservedMean_def]
          have hrem_eq :
              (psiLinear f (empiricalCellDist B n ω) - psiLinear f P₀) -
                (observedExpectation (empiricalCellDist B n ω) (eifLinear f P₀) -
                  observedExpectation P₀ (eifLinear f P₀)) =
              c / ((c - mn) * d₀ ^ 2) * (mn - m₀) ^ 2 := by
            rw [heif_diff, psiLinear_def, psiLinear_def]
            change c / (c - mn) - c / d₀ - c / d₀ ^ 2 * (mn - m₀) = _
            have hcm : c - mn = d₀ - (mn - m₀) := by simp only [d₀]; ring
            field_simp [hdn_ne, hd₀_ne]
            rw [hcm]; ring
          have hmem : ε ≤ |Real.sqrt (n : ℝ) *
              ((psiLinear f (empiricalCellDist B n ω) - psiLinear f P₀) -
                (observedExpectation (empiricalCellDist B n ω) (eifLinear f P₀) -
                  observedExpectation P₀ (eifLinear f P₀)))| := hω
          rw [hrem_eq] at hmem
          change ε ≤ |C * (Real.sqrt (n : ℝ) * (mn - m₀) ^ 2)|
          have hle :
              |Real.sqrt (n : ℝ) * (c / ((c - mn) * d₀ ^ 2) * (mn - m₀) ^ 2)| ≤
                |C * (Real.sqrt (n : ℝ) * (mn - m₀) ^ 2)| := by
            rw [abs_mul, abs_mul, abs_div, abs_mul, abs_of_nonneg (sq_nonneg d₀),
              abs_of_nonneg (sq_nonneg (mn - m₀)), abs_of_nonneg (Real.sqrt_nonneg _),
              abs_of_nonneg (mul_nonneg hC_nn (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)))]
            have hfrac : |c| / (|c - mn| * d₀ ^ 2) ≤ C := by
              simp only [C]
              exact div_le_div_of_nonneg_left (abs_nonneg c)
                (mul_pos hδ_pos (sq_pos_of_ne_zero hd₀_ne))
                (mul_le_mul_of_nonneg_right hdn_lb (sq_nonneg d₀))
            calc
              Real.sqrt (n : ℝ) * (|c| / (|c - mn| * d₀ ^ 2) * (mn - m₀) ^ 2)
                = |c| / (|c - mn| * d₀ ^ 2) * (Real.sqrt (n : ℝ) * (mn - m₀) ^ 2) := by ring
              _ ≤ C * (Real.sqrt (n : ℝ) * (mn - m₀) ^ 2) :=
                  mul_le_mul_of_nonneg_right hfrac
                    (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))
          exact hmem.trans hle
        · right; push Not at hgood; exact hgood
    _ ≤ μ {ω | ε ≤ |C * (Real.sqrt (n : ℝ) *
            (linearObservedMean f (empiricalCellDist B n ω) - m₀) ^ 2)|} +
          μ {ω | δ ≤ |linearObservedMean f (empiricalCellDist B n ω) - m₀|} :=
        measure_union_le _ _

/-- **Asymptotic linearity of the empirical plug-in NPMLE $\Psi_I(P_n)$** (Appendix A.6 opening
remark, line 1501): because every cell has $P_0(b) > 0$, the empirical distribution $P_n$
automatically solves $P_n D^*_{\Phi_I}(P_n) = 0$ on the event where all cells are nonempty (whose
probability tends to $1$) and satisfies $\|P_n - P_0\|_\infty = o_P(n^{-1/4})$, so the NPMLE
$\Psi_I(P_n)$ is asymptotically linear with influence curve $D^*_{\Phi_I}(P_0)$. -/
theorem npmleLogLinear_asymptotically_linear {K : ℕ} (hK : 0 < K) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : ℕ → Ω → ObservedHistory K} {P₀ : ObservedHistory K → ℝ}
    (hP₀ : IsObservedDist P₀) (hP₀_pos : ∀ b : ObservedHistory K, 0 < P₀ b)
    (hB_meas : ∀ i, Measurable (B i))
    (hB_indep : iIndepFun B μ)
    (hB_law : ∀ i (b : ObservedHistory K), (μ {ω | B i ω = b}).toReal = P₀ b) :
    IsLittleOPInvSqrt μ (fun n ω ↦
      (psiLogLinear (empiricalCellDist B n ω) - psiLogLinear P₀) -
      (observedExpectation (empiricalCellDist B n ω) (eifLogLinear P₀) -
        observedExpectation P₀ (eifLogLinear P₀))) := by
  have hrate : ∀ b : ObservedHistory K,
      IsLittleOPInvFourthRoot μ (fun n ω ↦ empiricalCellDist B n ω b - P₀ b) :=
    fun b ↦ isLittleOPInvFourthRoot_empiricalCellDist_sub hB_meas hB_indep hB_law b
  have hobs_ne : (Finset.univ : Finset (ObservedHistory K)).Nonempty :=
    ⟨⟨allOnesHistory K, fun h ↦ by have h0 := congrFun h ⟨0, hK⟩; simp at h0⟩, Finset.mem_univ _⟩
  obtain ⟨bmin, _, hbmin⟩ := Finset.exists_min_image Finset.univ P₀ hobs_ne
  let δ : ℝ := P₀ bmin / 2
  have hδ_pos : 0 < δ := half_pos (hP₀_pos bmin)
  have hscore : IsLittleOPInvSqrt μ (fun n ω ↦
      observedExpectation (empiricalCellDist B n ω) (eifLogLinear (empiricalCellDist B n ω))) := by
    rw [isLittleOPInvSqrt_def, tendstoInMeasure_iff_norm]
    intro ε hε
    simp only [Pi.zero_apply, sub_zero, Real.norm_eq_abs]
    have hbad_cell : ∀ b ∈ (Finset.univ : Finset (ObservedHistory K)),
        Tendsto (fun n : ℕ ↦ μ {ω | δ ≤ |empiricalCellDist B n ω b - P₀ b|}) atTop (𝓝 0) :=
      fun b _ ↦ by
        have hb := tendstoInMeasure_iff_norm.mp (hrate b).tendstoInMeasure_zero δ hδ_pos
        simpa only [Pi.zero_apply, sub_zero, Real.norm_eq_abs] using hb
    have hbad_lim :
        Tendsto (fun n : ℕ ↦ ∑ b : ObservedHistory K,
          μ {ω | δ ≤ |empiricalCellDist B n ω b - P₀ b|}) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ hbad_cell
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbad_lim
      (Eventually.of_forall fun _ ↦ bot_le) ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
    calc
      μ {ω | ε ≤ |Real.sqrt (n : ℝ) *
          observedExpectation (empiricalCellDist B n ω) (eifLogLinear (empiricalCellDist B n ω))|}
        ≤ μ (⋃ b : ObservedHistory K, {ω | δ ≤ |empiricalCellDist B n ω b - P₀ b|}) := by
          refine measure_mono fun ω hω ↦ ?_
          by_contra h
          rw [Set.mem_iUnion] at h
          push Not at h
          have hpos : ∀ b : ObservedHistory K, 0 < empiricalCellDist B n ω b := fun b ↦ by
            have h1 := hbmin b (Finset.mem_univ b)
            have hnb : ¬ δ ≤ |empiricalCellDist B n ω b - P₀ b| := h b
            have h2 := (abs_lt.mp (lt_of_not_ge hnb)).1
            have h2δ : 2 * δ = P₀ bmin := by simp only [δ]; ring
            linarith
          have hzero := observedExpectation_eifLogLinear hK
            (isObservedDist_empiricalCellDist B hn ω) hpos
          have hmem : ε ≤ |Real.sqrt (n : ℝ) *
              observedExpectation (empiricalCellDist B n ω)
                (eifLogLinear (empiricalCellDist B n ω))| := hω
          rw [hzero, mul_zero, abs_zero] at hmem
          linarith
      _ ≤ ∑ b : ObservedHistory K, μ {ω | δ ≤ |empiricalCellDist B n ω b - P₀ b|} :=
          measure_iUnion_fintype_le _ _
  exact tmle_asymptotically_linear hK hP₀ hP₀_pos hB_meas hB_indep hB_law
    (empiricalCellDist B) hscore hrate

end LinearAndLogLinearNPMLE

end Papers.arxiv_2105_05373
