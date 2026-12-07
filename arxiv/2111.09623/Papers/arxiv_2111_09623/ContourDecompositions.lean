module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R B Paris, "The asymptotic expansion of a
   Mathieu-exponential series", arXiv:2111.09623 (v2), https://arxiv.org/abs/2111.09623. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_09623.BesselSumsPolar
public import Papers.arxiv_2111_09623.ContourRepresentations
public import Papers.arxiv_2111_09623.VerticalContourLimit

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Papers.arxiv_2111_09623.BesselSumHolomorphy
import Papers.arxiv_2111_09623.SectorHolomorphy

/-!
# Contour Decomposition for $S_\mu^-(a; \lambda)$ ($0 < \mu < 1$)

This module completes the contour decomposition (``, Section 2) of the alternating
Mathieu-exponential series $S_\mu^-(a; \lambda)$ for $0 < \mu < 1$ and $\lambda > 0$:

1. For positive real $a = x > 0$, `mathieuExpSeriesMinus_eq_real` and
   `mathieuExpSeriesMinus_eq_polar_real` combine `vertical_line_minus_eq` with the
   $\varepsilon \to 0^+$ limit `tendsto_neg_verticalPhaseKernel_re_integral`.
2. For complex $a \in \Sigma_{\pi / 2} = \{a \in \mathbb{C} : |\arg a| < \pi / 2\}$,
   `mathieuExpSeriesMinus_eq` extends the decomposition by analytic continuation using the
   holomorphic two-branch Bessel sum `besselSumMinusHol`.
3. `mathieuExpSeriesMinus_polar_one_half_one_add_I_ne` and
   `exists_mathieuExpSeriesMinus_polar_ne` record the failure of the naive polar formula
   `` for non-real $a \in \Sigma_{\pi / 2}$.
4. `sec4_numeric_check_three_one` verifies the Section 4 identity at $a = 3, \lambda = 1,
   \mu = 1 / 2$ together with its realness, negativity, and bound $< 1 / 2$ refuting the $10^5$
   exponent misprint.

## Main declarations

* `Papers.arxiv_2111_09623.mathieuExpSeriesMinus_eq_real`,
  `Papers.arxiv_2111_09623.mathieuExpSeriesMinus_eq_polar_real`,
  `Papers.arxiv_2111_09623.mathieuExpSeriesMinus_eq`: exact decomposition of $S_\mu^-(a; \lambda)$
  for $0 < \mu < 1$ and $\lambda > 0$.
* `Papers.arxiv_2111_09623.mathieuExpSeriesMinus_polar_one_half_one_add_I_ne`,
  `Papers.arxiv_2111_09623.exists_mathieuExpSeriesMinus_polar_ne`: non-real sectorial failure of
  `` using the polar sum $T_\mu$.
* `Papers.arxiv_2111_09623.sec4_numeric_check_three_one`: Section 4 verification at
  $a = 3, \lambda = 1, \mu = 1 / 2$.

## Source correspondence

* `main.tex` (`arXiv:2111.09623v2`), Section 2 (``,
  lines 272–280) and Section 4 (lines 365–368).

## Formalization Notes

* Section 2.2 (``, lines 267–280): the polar expression $T_\mu(a; \lambda)$ fails for
  non-real $a \in \Sigma_{\pi / 2}$ (`mathieuExpSeriesMinus_polar_one_half_one_add_I_ne`), and is
  repaired across all of $\Sigma_{\pi / 2}$ by `besselSumMinusHol` (`mathieuExpSeriesMinus_eq`).
* Section 4 (line 368): prints $-6.357838246954 \times 10^5$ in place of $10^{-5}$ at
  $a = 3, \lambda = 1, \mu = 1 / 2$; `sec4_numeric_check_three_one` proves the exact difference
  is purely real, strictly negative, and has norm strictly less than $1 / 2$.
-/

public section

noncomputable section

open Filter Set MeasureTheory
open scoped Nat Topology Real

namespace Papers.arxiv_2111_09623

private lemma contourKernelMinus_conj {μ x lam u y : ℝ} (hu : 0 < u) :
    contourKernelMinus μ x lam ((u : ℂ) + (-y : ℂ) * Complex.I) =
      star (contourKernelMinus μ x lam ((u : ℂ) + (y : ℂ) * Complex.I)) := by
  set t : ℂ := (u : ℂ) + (y : ℂ) * Complex.I
  have ht_re : 0 < t.re := by simp [t, hu]
  have hstar_t : (u : ℂ) + (-y : ℂ) * Complex.I = starRingEnd ℂ t := by
    simp only [t, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
  have hsp : t ^ 2 + (x : ℂ) ^ 2 ∈ Complex.slitPlane := sq_add_ofReal_sq_mem_slitPlane ht_re
  have harg : (t ^ 2 + (x : ℂ) ^ 2).arg ≠ Real.pi := Complex.slitPlane_arg_ne_pi hsp
  have hpow_conj : ((starRingEnd ℂ t) ^ 2 + (x : ℂ) ^ 2) ^ (μ : ℂ) =
      starRingEnd ℂ ((t ^ 2 + (x : ℂ) ^ 2) ^ (μ : ℂ)) := by
    have hbase : (starRingEnd ℂ t) ^ 2 + (x : ℂ) ^ 2 = starRingEnd ℂ (t ^ 2 + (x : ℂ) ^ 2) := by
      simp only [map_add, map_pow, Complex.conj_ofReal]
    rw [hbase, Complex.conj_cpow _ _ harg, Complex.conj_ofReal]
  have hexp_conj : Complex.exp (-(lam : ℂ) * starRingEnd ℂ t) =
      starRingEnd ℂ (Complex.exp (-(lam : ℂ) * t)) := by
    rw [← Complex.exp_conj]; congr 1; simp [map_mul, Complex.conj_ofReal]
  have hsin_conj : Complex.sin ((Real.pi : ℂ) * starRingEnd ℂ t) =
      starRingEnd ℂ (Complex.sin ((Real.pi : ℂ) * t)) := by
    rw [← Complex.sin_conj]; congr 1; simp [map_mul, Complex.conj_ofReal]
  rw [hstar_t, contourKernelMinus_def, contourKernelMinus_def, hexp_conj, hsin_conj, hpow_conj]
  change _ = starRingEnd ℂ _
  rw [map_div₀, map_mul]

private lemma integral_contourKernelMinus_vertical_eq_two_mul_re {μ x lam ε : ℝ} (hμ0 : 0 < μ)
    (hlam : 0 ≤ lam) (hε0 : 0 < ε) (hε_not_int : ∀ n : ℤ, ε ≠ (n : ℝ)) :
    ∫ y : ℝ, contourKernelMinus μ x lam ((ε : ℂ) + (y : ℂ) * Complex.I) =
      ((2 * ∫ y in Ioi (0 : ℝ),
        (verticalPhaseKernel 0 μ x lam ((ε : ℂ) + (y : ℂ) * Complex.I)).re : ℝ) : ℂ) := by
  let f : ℝ → ℂ := fun y ↦ contourKernelMinus μ x lam ((ε : ℂ) + (y : ℂ) * Complex.I)
  have hf_int : Integrable f := integrable_vertical_contourKernelMinus hμ0 hlam hε0 hε_not_int
  have hsplit : ∫ y : ℝ, f y = (∫ y in Ioi (0 : ℝ), f y) + ∫ y in (Ioi (0 : ℝ))ᶜ, f y :=
    (integral_add_compl measurableSet_Ioi hf_int).symm
  have hcomp_eq : (Ioi (0 : ℝ))ᶜ = Iic (0 : ℝ) := compl_Ioi
  have hneg_int : ∫ y in Iic (0 : ℝ), f y = starRingEnd ℂ (∫ y in Ioi (0 : ℝ), f y) := by
    rw [← setIntegral_congr_set (Iio_ae_eq_Iic (μ := volume) (a := (0 : ℝ)))]
    have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding f (Iio (0 : ℝ))
    have hpre : Neg.neg ⁻¹' Iio (0 : ℝ) = Ioi (0 : ℝ) := by
      ext y; simp [mem_Ioi]
    rw [hpre] at hmp
    rw [← hmp, ← integral_conj]
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
    simpa [f] using contourKernelMinus_conj (μ := μ) (x := x) (lam := lam) hε0 (y := y)
  have hre_comm : (∫ y in Ioi (0 : ℝ), f y).re =
      ∫ y in Ioi (0 : ℝ), (verticalPhaseKernel 0 μ x lam ((ε : ℂ) + (y : ℂ) * Complex.I)).re := by
    have h1 := Complex.reCLM.integral_comp_comm (hf_int.integrableOn (s := Ioi 0))
    change (∫ y in Ioi (0 : ℝ), (f y).re) = (∫ y in Ioi (0 : ℝ), f y).re at h1
    rw [← h1]
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
    simp [f, verticalPhaseKernel_def]
  rw [hsplit, hcomp_eq, hneg_int, Complex.add_conj, hre_comm]

/-- Contour decomposition `` for $S_\mu^-(x; \lambda)$ on positive reals $x > 0$
when $0 < \mu < 1$ and $\lambda > 0$ (using the holomorphic two-branch sum `besselSumMinusHol`). -/
theorem mathieuExpSeriesMinus_eq_real {μ x lam : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hlam : 0 < lam) (hx : 0 < x) :
    mathieuExpSeriesMinus μ (x : ℂ) lam =
      1 / (2 * (x : ℂ) ^ ((2 * μ : ℝ) : ℂ)) + branchIntegralMinus μ (x : ℂ) lam +
        besselSumMinusHol μ (x : ℂ) lam := by
  have ha_sec : (x : ℂ) ∈ Complex.openSector (Real.pi / 2) :=
    Complex.ofReal_mem_openSector hx (by positivity)
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      (∑' k : ℕ, mathieuExpTermMinus μ (x : ℂ) lam (k + 1)) =
        ((-(∫ y in Ioi (0 : ℝ),
          (verticalPhaseKernel 0 μ x lam ((ε : ℂ) + (y : ℂ) * Complex.I)).re) : ℝ) : ℂ) := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
    have hε_not_int : ∀ n : ℤ, ε ≠ (n : ℝ) := fun n h ↦ by
      have hn1 : n < 1 := by exact_mod_cast (by linarith [hε.2] : (n : ℝ) < 1)
      have : (n : ℝ) ≤ 0 := by exact_mod_cast (by omega : n ≤ 0)
      linarith [hε.1]
    rw [vertical_line_minus_eq hμ0 hlam hx hε.1 hε.2,
      integral_contourKernelMinus_vertical_eq_two_mul_re hμ0 hlam.le hε.1 hε_not_int]
    push_cast; ring
  have hlim : Tendsto (fun _ : ℝ ↦ ∑' k : ℕ, mathieuExpTermMinus μ (x : ℂ) lam (k + 1))
      (𝓝[>] 0) (𝓝 (-(1 / (2 * (x : ℂ) ^ ((2 * μ : ℝ) : ℂ))) +
        branchIntegralMinus μ (x : ℂ) lam + besselSumMinusHol μ (x : ℂ) lam)) := by
    refine (tendsto_neg_verticalPhaseKernel_re_integral (Or.inl rfl) hμ0 hμ1 hx hlam).congr' ?_
    exact hev.mono fun _ h ↦ by simpa using h.symm
  have htail : (∑' k : ℕ, mathieuExpTermMinus μ (x : ℂ) lam (k + 1)) =
      -(1 / (2 * (x : ℂ) ^ ((2 * μ : ℝ) : ℂ))) +
        branchIntegralMinus μ (x : ℂ) lam + besselSumMinusHol μ (x : ℂ) lam :=
    tendsto_nhds_unique tendsto_const_nhds hlim
  rw [mathieuExpSeriesMinus_def, (summable_mathieuExpTermMinus hlam ha_sec).tsum_eq_zero_add,
    mathieuExpTermMinus_zero_right, sq_cpow_eq_cpow_two_mul ha_sec μ, htail]
  have hx_pow_ne : (x : ℂ) ^ ((2 * μ : ℝ) : ℂ) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; exact fun h ↦ absurd h.1 (Complex.ofReal_ne_zero.mpr hx.ne')
  field_simp [hx_pow_ne]; ring

/-- Polar contour decomposition `` for $S_\mu^-(x; \lambda)$ on positive reals $x > 0$
when $0 < \mu < 1$ and $\lambda > 0$. -/
theorem mathieuExpSeriesMinus_eq_polar_real {μ x lam : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hlam : 0 < lam) (hx : 0 < x) :
    mathieuExpSeriesMinus μ (x : ℂ) lam =
      1 / (2 * (x : ℂ) ^ ((2 * μ : ℝ) : ℂ)) + branchIntegralMinus μ (x : ℂ) lam +
        besselSumMinusPolar μ (x : ℂ) lam := by
  rw [mathieuExpSeriesMinus_eq_real hμ0 hμ1 hlam hx,
    besselSumMinusHol_ofReal_eq_polar hμ0 hμ1 hx lam]

/-- Sectorial contour decomposition (`` repaired) for $S_\mu^-(a; \lambda)$ across the
entire open right half-plane $\Sigma_{\pi / 2} = \{a \in \mathbb{C} : |\arg a| < \pi / 2\}$ for
$0 < \mu < 1$ and $\lambda > 0$. -/
theorem mathieuExpSeriesMinus_eq {μ lam : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) (hlam : 0 < lam)
    {a : ℂ} (ha : a ∈ Complex.openSector (Real.pi / 2)) :
    mathieuExpSeriesMinus μ a lam =
      1 / (2 * a ^ ((2 * μ : ℝ) : ℂ)) + branchIntegralMinus μ a lam +
        besselSumMinusHol μ a lam := by
  let S : Set ℂ := Complex.openSector (Real.pi / 2)
  have hS_open : IsOpen S := Complex.isOpen_openSector (Real.pi / 2)
  have hS_pre : IsPreconnected S := Complex.isPreconnected_openSector (Real.pi / 2)
  have hL_ana : AnalyticOnNhd ℂ (fun w : ℂ ↦ mathieuExpSeriesMinus μ w lam) S :=
    (differentiableOn_mathieuExpSeriesMinus (μ := μ) hlam).analyticOnNhd hS_open
  have hpow_ana : AnalyticOnNhd ℂ (fun w : ℂ ↦ 1 / (2 * w ^ ((2 * μ : ℝ) : ℂ))) S := by
    intro w hw
    have hw_sp : w ∈ Complex.slitPlane :=
      Complex.openSector_subset_slitPlane (by linarith [Real.pi_pos]) hw
    have hw_ne : w ≠ 0 := Complex.slitPlane_ne_zero hw_sp
    have hpow_ne : w ^ ((2 * μ : ℝ) : ℂ) ≠ 0 := by
      rw [Ne, Complex.cpow_eq_zero_iff]; exact fun h ↦ hw_ne h.1
    exact analyticAt_const.div (analyticAt_const.mul (analyticAt_id.cpow analyticAt_const hw_sp))
      (mul_ne_zero two_ne_zero hpow_ne)
  have hR_ana : AnalyticOnNhd ℂ
      (fun w : ℂ ↦ 1 / (2 * w ^ ((2 * μ : ℝ) : ℂ)) + branchIntegralMinus μ w lam +
        besselSumMinusHol μ w lam) S :=
    (hpow_ana.add (analyticOnNhd_branchIntegralMinus hμ1 lam)).add
      (analyticOnNhd_besselSumMinusHol μ lam)
  let seq : ℕ → ℂ := fun n ↦ ((1 + ((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ)
  have hfreq : ∃ᶠ w in 𝓝[≠] (1 : ℂ), mathieuExpSeriesMinus μ w lam =
      1 / (2 * w ^ ((2 * μ : ℝ) : ℂ)) + branchIntegralMinus μ w lam +
        besselSumMinusHol μ w lam := by
    have htend : Tendsto seq atTop (𝓝[≠] (1 : ℂ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hinv : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat.congr fun n ↦ by simp [one_div]
        exact (Complex.continuous_ofReal.tendsto 1).comp
          (by simpa using tendsto_const_nhds.add hinv)
      · filter_upwards with n h1
        have hr : 1 + ((n + 1 : ℕ) : ℝ)⁻¹ = 1 := Complex.ofReal_inj.mp (by simpa [seq] using h1)
        have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)⁻¹ := by positivity
        linarith
    exact htend.frequently (Frequently.of_forall fun n ↦
      mathieuExpSeriesMinus_eq_real hμ0 hμ1 hlam (by positivity))
  exact hL_ana.eqOn_of_preconnected_of_frequently_eq hR_ana hS_pre
    (Complex.ofReal_mem_openSector zero_lt_one (by positivity)) hfreq ha

/-- Concrete refutation of `` using the polar sum `besselSumMinusPolar` for non-real
$a \in \Sigma_{\pi / 2}$: equality fails at $\mu = 1 / 2$, $a = 1 + i$, $\lambda = 1$. -/
theorem mathieuExpSeriesMinus_polar_one_half_one_add_I_ne :
    mathieuExpSeriesMinus (1 / 2) (1 + Complex.I) 1 ≠
      1 / (2 * (1 + Complex.I) ^ ((2 * (1 / 2 : ℝ) : ℝ) : ℂ)) +
        branchIntegralMinus (1 / 2) (1 + Complex.I) 1 +
        besselSumMinusPolar (1 / 2) (1 + Complex.I) 1 := by
  have ha : (1 + Complex.I) ∈ Complex.openSector (Real.pi / 2) :=
    Complex.mem_openSector_pi_div_two_iff.mpr (by simp)
  rw [mathieuExpSeriesMinus_eq (by norm_num) (by norm_num) zero_lt_one ha]
  intro heq
  exact besselSumMinusPolar_one_half_one_add_I_ne_hol (by linear_combination -heq)

/-- Existence of parameters $0 < \mu < 1$, $\lambda > 0$, and $a \in \Sigma_{\pi / 2}$ where
`` written with the polar expression $T_\mu$ fails. -/
theorem exists_mathieuExpSeriesMinus_polar_ne :
    ∃ (μ : ℝ) (a : ℂ) (lam : ℝ),
      0 < μ ∧ μ < 1 ∧ 0 < lam ∧ a ∈ Complex.openSector (Real.pi / 2) ∧
        mathieuExpSeriesMinus μ a lam ≠
          1 / (2 * a ^ ((2 * μ : ℝ) : ℂ)) + branchIntegralMinus μ a lam +
            besselSumMinusPolar μ a lam :=
  ⟨1 / 2, 1 + Complex.I, 1, by norm_num, by norm_num, zero_lt_one,
    Complex.mem_openSector_pi_div_two_iff.mpr (by simp),
    mathieuExpSeriesMinus_polar_one_half_one_add_I_ne⟩

/-- Section 4 numerical verification at $a = 3$, $\lambda = 1$, $\mu = 1 / 2$ (lines 365–368):
$\mathcal{S} = S_{1/2}^-(3; 1) - H_{1/2}^-(3; 1) - \frac{1}{6}$ equals $T_{1/2}(3; 1)$, is purely
real and strictly negative, and satisfies $\|T_{1/2}(3; 1)\| < 1 / 2$ (refuting the $10^5$
exponent misprint in $-6.357838246954 \times 10^{-5}$). -/
theorem sec4_numeric_check_three_one :
    mathieuExpSeriesMinus (1 / 2) 3 1 - branchIntegralMinus (1 / 2) 3 1 -
        1 / (2 * (3 : ℂ) ^ ((2 * (1 / 2 : ℝ) : ℝ) : ℂ)) =
      besselSumMinusPolar (1 / 2) 3 1 ∧
    (besselSumMinusPolar (1 / 2) 3 1).im = 0 ∧
    (besselSumMinusPolar (1 / 2) 3 1).re < 0 ∧
    ‖besselSumMinusPolar (1 / 2) 3 1‖ < 1 / 2 := by
  have h3 : (3 : ℂ) = ((3 : ℝ) : ℂ) := by norm_num
  have hdec := mathieuExpSeriesMinus_eq_polar_real (μ := 1 / 2) (x := 3) (lam := 1)
    (by norm_num) (by norm_num) zero_lt_one (by norm_num)
  rw [← h3] at hdec
  have heq : mathieuExpSeriesMinus (1 / 2) 3 1 - branchIntegralMinus (1 / 2) 3 1 -
      1 / (2 * (3 : ℂ) ^ ((2 * (1 / 2 : ℝ) : ℝ) : ℂ)) = besselSumMinusPolar (1 / 2) 3 1 := by
    linear_combination hdec
  exact ⟨heq, besselSumMinusPolar_one_half_three_one_bounds⟩

end Papers.arxiv_2111_09623

end
