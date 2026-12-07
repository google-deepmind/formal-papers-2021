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

public import Papers.arxiv_2111_09623.BranchContZeroLimit
public import Papers.arxiv_2111_09623.BesselSums
public import Papers.arxiv_2111_09623.Defs
public import Papers.arxiv_2111_09623.LaplaceMathieuBase

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Bounds
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup

/-!
# Zero-$\lambda$ Limits and Sharpness of the Non-Alternating Mathieu-Exponential Series

This module formalizes in Lean with standard axioms the $\lambda \to 0^+$ limit of the
non-alternating Mathieu-exponential decomposition (`main.tex` Section 4, lines 477–481) and proves
sharpness of the $\mu > 1 / 2$ convergence condition (`tendsto_laplaceMathieuIntegral_zero_right`,
`summable_mathieuExpTermPlus_zero_of_half_lt`, `tendsto_mathieuExpSeriesPlus_zero_right`,
`besselSumPlusHol_zero_right_of_nonint`, `tendsto_besselSumPlusHol_zero_right`,
`hasSum_mathieuExpTermPlus_zero`, and the $\mu \le 1 / 2$ divergence/refutation witnesses).

## Source correspondence

* `main.tex` (`arXiv:2111.09623v2`), Section 4 (lines 477–481).

## Formalization Notes

* Section 4 (lines 480–481): the $\lambda = 0$ identity holds for $\mu > 1 / 2$ rather than all
  $\mu > 0$, failing for every $\mu \le 1 / 2$ and $a \in \Sigma_{\pi / 2}$.
-/

public section

noncomputable section

open Filter Set MeasureTheory
open scoped Nat Topology Real

namespace Papers.arxiv_2111_09623

/-! ### 1. Right-Hand Limit of $J_\mu(a; \lambda)$ as $\lambda \to 0^+$ -/

/-- For $\mu > 1 / 2$ and $a \in \Sigma_{\pi / 2}$,
$\lim_{\lambda \to 0^+} J_\mu(a; \lambda) = J_\mu(a; 0)$. -/
theorem tendsto_laplaceMathieuIntegral_zero_right {μ : ℝ} (hμ : 1 / 2 < μ) {a : ℂ}
    (ha : a ∈ Complex.openSector (Real.pi / 2)) :
    Tendsto (fun lam : ℝ ↦ laplaceMathieuIntegral μ a lam) (𝓝[>] 0)
      (𝓝 (laplaceMathieuIntegral μ a 0)) := by
  let F : ℝ → ℝ → ℂ := fun lam t ↦
    Complex.exp (-(lam : ℂ) * (t : ℂ)) / ((t : ℂ) ^ 2 + a ^ 2) ^ (μ : ℂ)
  have hlim : Tendsto (fun lam : ℝ ↦ ∫ t in Ioi (0 : ℝ), F lam t) (𝓝[>] 0)
      (𝓝 (∫ t in Ioi (0 : ℝ), F 0 t)) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun t ↦ ‖(1 : ℂ) / ((t : ℂ) ^ 2 + a ^ 2) ^ (μ : ℂ)‖) ?_ ?_
      ((laplaceMathieuIntegral_zero hμ ha).1.norm) ?_
    · filter_upwards [self_mem_nhdsWithin] with lam (hlam : 0 < lam)
      exact (integrableOn_laplaceMathieuIntegral μ hlam ha).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with lam (hlam : 0 < lam)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      have hexp : ‖Complex.exp (-(lam : ℂ) * (t : ℂ))‖ ≤ 1 := by
        rw [Complex.norm_exp, Real.exp_le_one_iff,
          show (-(lam : ℂ) * (t : ℂ)).re = -lam * t by simp]
        nlinarith
      dsimp only [F]; rw [norm_div, norm_div, norm_one]
      exact div_le_div_of_nonneg_right hexp (norm_nonneg _)
    · filter_upwards with t
      exact ((by fun_prop : Continuous fun lam : ℝ ↦ F lam t).tendsto 0).mono_left
        nhdsWithin_le_nhds
  simpa only [laplaceMathieuIntegral_def, F] using hlim

/-! ### 2. $\lambda = 0$ Summability and Right-Hand Limit of $S_\mu^+(a; \lambda)$ -/

/-- For $\mu > 1 / 2$ and $a \in \Sigma_{\pi / 2}$, $\sum_{n=0}^\infty (n^2 + a^2)^{-\mu}$ is
summable. -/
theorem summable_mathieuExpTermPlus_zero_of_half_lt {μ : ℝ} (hμ : 1 / 2 < μ) {a : ℂ}
    (ha : a ∈ Complex.openSector (Real.pi / 2)) :
    Summable (fun n : ℕ ↦ (1 : ℂ) / ((n : ℂ) ^ 2 + a ^ 2) ^ (μ : ℂ)) := by
  have ha_re : 0 < a.re := Complex.mem_openSector_pi_div_two_iff.mp ha
  have ha_n : 0 < ‖a‖ := norm_pos_iff.mpr fun h0 ↦ by simp [h0] at ha_re
  let c : ℝ := min (1 / 2) (a.re / (4 * ‖a‖))
  have hc : 0 < c := lt_min (by norm_num) (div_pos ha_re (by positivity))
  have htail : Summable (fun k : ℕ ↦ c ^ (-μ) * (((k + 1 : ℕ) : ℝ) ^ (2 * μ))⁻¹) :=
    ((Real.summable_nat_rpow_inv.mpr (by linarith : 1 < 2 * μ)).mul_left _).comp_injective
      Nat.succ_injective
  rw [← summable_nat_add_iff 1]
  refine Summable.of_norm_bounded htail fun k ↦ ?_
  set n : ℕ := k + 1
  have hn : 0 < (n : ℝ) := by positivity
  have hlow : c * (n : ℝ) ^ 2 ≤ ‖(n : ℂ) ^ 2 + a ^ 2‖ := by
    rcases le_or_gt (2 * ‖a‖) n with hna | hna
    · have htri := norm_sub_norm_le ((n : ℂ) ^ 2) (-a ^ 2)
      rw [sub_neg_eq_add, norm_neg, norm_pow, norm_pow, Complex.norm_natCast] at htri
      have h4 : 4 * ‖a‖ ^ 2 ≤ (n : ℝ) ^ 2 := by nlinarith [norm_nonneg a]
      exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans
        (by linarith [sq_nonneg ‖a‖])
    · have hle : a.re / (4 * ‖a‖) * (n : ℝ) ^ 2 ≤ a.re * ‖a‖ :=
        (mul_le_mul_of_nonneg_left (by nlinarith : (n : ℝ) ^ 2 ≤ 4 * ‖a‖ ^ 2)
          (by positivity)).trans_eq (by field_simp [ha_n.ne'])
      exact ((mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans hle).trans
        (re_mul_norm_le_norm_sq_add_sq a n)
  rw [one_div, norm_inv, Complex.norm_cpow_real, ← Real.rpow_neg (norm_nonneg _)]
  refine (Real.rpow_le_rpow_of_nonpos (by positivity) hlow (by linarith)).trans_eq ?_
  rw [Real.mul_rpow hc.le (sq_nonneg _), ← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_mul hn.le,
    Nat.cast_ofNat, show (2 : ℝ) * -μ = -(2 * μ) by ring, Real.rpow_neg hn.le]

/-- For $\mu > 1 / 2$ and $a \in \Sigma_{\pi / 2}$,
$\lim_{\lambda \to 0^+} S_\mu^+(a; \lambda) = \sum_{n=0}^\infty (n^2 + a^2)^{-\mu}$. -/
theorem tendsto_mathieuExpSeriesPlus_zero_right {μ : ℝ} (hμ : 1 / 2 < μ) {a : ℂ}
    (ha : a ∈ Complex.openSector (Real.pi / 2)) :
    Tendsto (fun lam : ℝ ↦ mathieuExpSeriesPlus μ a lam) (𝓝[>] 0)
      (𝓝 (∑' n : ℕ, (1 : ℂ) / ((n : ℂ) ^ 2 + a ^ 2) ^ (μ : ℂ))) := by
  simp_rw [mathieuExpSeriesPlus_def]
  refine tendsto_tsum_of_dominated_convergence
    (summable_mathieuExpTermPlus_zero_of_half_lt hμ ha).norm (fun n ↦ ?_) ?_
  · rw [show (1 : ℂ) / ((n : ℂ) ^ 2 + a ^ 2) ^ (μ : ℂ) = mathieuExpTermPlus μ a 0 n by
      simp [mathieuExpTermPlus_def]]
    exact ((by simp only [mathieuExpTermPlus_def]; fun_prop :
      Continuous fun lam : ℝ ↦ mathieuExpTermPlus μ a lam n).tendsto 0).mono_left
      nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with lam (hlam : 0 < lam) n
    rw [mathieuExpTermPlus_def, norm_div, norm_div, norm_one]
    refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
    rw [Complex.norm_exp, Real.exp_le_one_iff,
      show (-(lam : ℂ) * (n : ℂ)).re = -lam * (n : ℝ) by simp]
    nlinarith [n.cast_nonneg (α := ℝ)]

/-! ### 3. $\lambda = 0$ Reduction and Right-Continuity of `besselSumPlusHol` -/

private lemma sin_pi_mul_ne_zero_of_nonint {μ : ℝ} (hμ0 : 0 < μ)
    (hμ_ni : ∀ k : ℕ, μ ≠ (k : ℝ) + 1) : Real.sin (Real.pi * μ) ≠ 0 := by
  intro hsin
  obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp hsin
  have hμm : μ = (m : ℝ) := mul_left_cancel₀ Real.pi_ne_zero (by linarith)
  have hm_pos : 0 < m := by exact_mod_cast (hμm ▸ hμ0 : (0 : ℝ) < (m : ℝ))
  lift m to ℕ using hm_pos.le
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  exact hμ_ni k (by rw [hμm]; push_cast; ring)

private lemma olvers_prefactor_eq_of_sin_ne_zero {μ : ℝ} (hμ0 : 0 < μ)
    (hsin : Real.sin (Real.pi * μ) ≠ 0) {a : ℂ} :
    (Real.Gamma (1 - μ) : ℂ) /
        ((Real.sqrt Real.pi : ℂ) * (2 : ℂ) ^ ((μ - 1 / 2 : ℝ) : ℂ)) *
        a ^ ((1 - 2 * μ : ℝ) : ℂ) * (2 * (Real.sin (Real.pi * μ) : ℂ)) =
      (2 : ℂ) ^ ((3 / 2 - μ : ℝ) : ℂ) * (Real.sqrt Real.pi : ℂ) /
        (a ^ ((2 * μ - 1 : ℝ) : ℂ) * (Real.Gamma μ : ℂ)) := by
  have hGμ : Real.Gamma μ ≠ 0 := (Real.Gamma_pos_of_pos hμ0).ne'
  have hG1 : Real.Gamma (1 - μ) * Real.sin (Real.pi * μ) = Real.pi / Real.Gamma μ := by
    rw [eq_div_iff hGμ, mul_right_comm, mul_comm (Real.Gamma (1 - μ)),
      Real.Gamma_mul_Gamma_one_sub μ, div_mul_cancel₀ _ hsin]
  have h2pow : (2 : ℝ) ^ (3 / 2 - μ) = 2 * ((2 : ℝ) ^ (μ - 1 / 2))⁻¹ := by
    rw [show (3 / 2 - μ : ℝ) = 1 - (μ - 1 / 2) by ring, Real.rpow_sub two_pos, Real.rpow_one,
      div_eq_mul_inv]
  have hreal : Real.Gamma (1 - μ) / (Real.sqrt Real.pi * (2 : ℝ) ^ (μ - 1 / 2)) *
      (2 * Real.sin (Real.pi * μ)) = (2 : ℝ) ^ (3 / 2 - μ) * Real.sqrt Real.pi / Real.Gamma μ := by
    rw [show Real.Gamma (1 - μ) / (Real.sqrt Real.pi * (2 : ℝ) ^ (μ - 1 / 2)) *
        (2 * Real.sin (Real.pi * μ)) = (Real.Gamma (1 - μ) * Real.sin (Real.pi * μ)) * 2 /
        (Real.sqrt Real.pi * (2 : ℝ) ^ (μ - 1 / 2)) by ring, hG1, h2pow]
    field_simp [hGμ, (Real.sqrt_pos.mpr Real.pi_pos).ne', (Real.rpow_pos_of_pos two_pos _).ne']
    rw [Real.sq_sqrt Real.pi_pos.le]
  have hc : (Real.Gamma (1 - μ) : ℂ) /
      ((Real.sqrt Real.pi : ℂ) * (2 : ℂ) ^ ((μ - 1 / 2 : ℝ) : ℂ)) *
      (2 * (Real.sin (Real.pi * μ) : ℂ)) =
      (2 : ℂ) ^ ((3 / 2 - μ : ℝ) : ℂ) * (Real.sqrt Real.pi : ℂ) / (Real.Gamma μ : ℂ) := by
    simpa [Complex.ofReal_cpow zero_le_two] using congrArg Complex.ofReal hreal
  rw [show ((1 - 2 * μ : ℝ) : ℂ) = -((2 * μ - 1 : ℝ) : ℂ) by push_cast; ring, Complex.cpow_neg,
    mul_right_comm _ (a ^ ((2 * μ - 1 : ℝ) : ℂ))⁻¹, hc]; ring

/-- $\lambda = 0$ reduction of `besselSumPlusHol` to the even-multiple modified Bessel series for
every non-integer $\mu > 0$ and $a \in \Sigma_{\pi / 2}$. -/
theorem besselSumPlusHol_zero_right_of_nonint {μ : ℝ} (hμ0 : 0 < μ)
    (hμ_ni : ∀ k : ℕ, μ ≠ (k : ℝ) + 1) {a : ℂ} (ha : a ∈ Complex.openSector (Real.pi / 2)) :
    besselSumPlusHol μ a 0 =
      ((2 : ℂ) ^ ((3 / 2 - μ : ℝ) : ℂ) * (Real.sqrt Real.pi : ℂ) /
          (a ^ ((2 * μ - 1 : ℝ) : ℂ) * (Real.Gamma μ : ℂ))) *
        ∑' k : ℕ,
          Complex.besselK (1 / 2 - μ) (((2 * k + 2 : ℕ) : ℂ) * (Real.pi : ℂ) * a) /
            (((2 * k + 2 : ℕ) : ℂ) * (Real.pi : ℂ) * a) ^ ((1 / 2 - μ : ℝ) : ℂ) := by
  have hsin_eq : Complex.I * Complex.exp (-Complex.I * (Real.pi : ℂ) * (μ : ℂ)) -
      Complex.I * Complex.exp (Complex.I * (Real.pi : ℂ) * (μ : ℂ)) =
      2 * (Real.sin (Real.pi * μ) : ℂ) := by
    have hs : Complex.sin ((Real.pi : ℂ) * (μ : ℂ)) =
        (Complex.exp (-((Real.pi : ℂ) * (μ : ℂ)) * Complex.I) -
          Complex.exp ((Real.pi : ℂ) * (μ : ℂ) * Complex.I)) * Complex.I / 2 := rfl
    rw [Complex.ofReal_sin, Complex.ofReal_mul, hs]; ring_nf
  have hterm : (fun k : ℕ ↦ besselSumPlusHolTerm μ a 0 k) = fun k : ℕ ↦
      (2 * (Real.sin (Real.pi * μ) : ℂ)) *
        (Complex.besselK (1 / 2 - μ) (((2 * k + 2 : ℕ) : ℂ) * (Real.pi : ℂ) * a) /
          (((2 * k + 2 : ℕ) : ℂ) * (Real.pi : ℂ) * a) ^ ((1 / 2 - μ : ℝ) : ℂ)) := by
    ext k
    have hpos : 0 < (((2 * k + 2 : ℕ) : ℂ) * (Real.pi : ℂ) * a).re := by
      simpa [besselArgPlusPlus_def] using re_besselArgPlusPlus_zero_pos ha k
    rw [besselSumPlusHolTerm_def, besselArgPlusPlus_def, besselArgPlusMinus_def]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, add_zero, sub_zero]
    rw [besselKSlit_eq_besselK (1 / 2 - μ) hpos, ← sub_mul, hsin_eq]
  rw [besselSumPlusHol_def, hterm, tsum_mul_left, ← mul_assoc,
    olvers_prefactor_eq_of_sin_ne_zero hμ0 (sin_pi_mul_ne_zero_of_nonint hμ0 hμ_ni)]

private lemma summable_add_one_rpow_mul_exp_neg (p c : ℝ) (hc : 0 < c) :
    Summable (fun k : ℕ ↦ ((k : ℝ) + 1) ^ p * Real.exp (-c * (k : ℝ))) := by
  set N : ℕ := ⌈p⌉₊
  have hr_norm : ‖Real.exp (-c)‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact Real.exp_lt_one_iff.mpr (by linarith)
  have hshift := ((summable_pow_mul_geometric_of_norm_lt_one N hr_norm).comp_injective
    Nat.succ_injective).mul_left (Real.exp c)
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hshift
  have hpow : ((k : ℝ) + 1) ^ p ≤ ((k : ℝ) + 1) ^ N := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [k.cast_nonneg (α := ℝ)]) (Nat.le_ceil p)
  have hexp : Real.exp c * (Real.exp (-c)) ^ (k + 1) = Real.exp (-c * (k : ℝ)) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
  exact (mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le).trans_eq
    (by simp only [Function.comp_apply, Nat.succ_eq_add_one]; rw [← hexp]; push_cast; ring)

private lemma norm_besselK_div_cpow_le_of_bounds {ν : ℝ} {X : ℂ} {c₀ C₁ M : ℝ}
    (hc₀ : 0 < c₀) (hC₁ : 0 < C₁) (hM : |ν| ≤ M) {k : ℕ}
    (hre : c₀ * ((k : ℝ) + 1) ≤ X.re) (hnorm : ‖X‖ ≤ C₁ * ((k : ℝ) + 1)) :
    ‖Complex.besselK ν X / X ^ (ν : ℂ)‖ ≤
      (Real.sqrt (2 * Real.pi / c₀) * Real.exp (M ^ 2 / (2 * c₀)) *
          max (max 1 (c₀ ^ (-M))) (C₁ ^ M)) *
        (((k : ℝ) + 1) ^ M * Real.exp (-c₀ * (k : ℝ))) := by
  have hM0 : 0 ≤ M := (abs_nonneg ν).trans hM
  have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [k.cast_nonneg (α := ℝ)]
  have hXc : c₀ ≤ X.re := by nlinarith
  have hXnc : c₀ ≤ ‖X‖ := hXc.trans (Complex.re_le_norm X)
  have hK : ‖Complex.besselK ν X‖ ≤
      Real.sqrt (2 * Real.pi / c₀) * Real.exp (M ^ 2 / (2 * c₀)) * Real.exp (-c₀ * (k : ℝ)) := by
    have h1 := (Complex.norm_besselK_le ν X).trans
      (Real.besselK_le_sqrt_two_mul_pi_div_mul_exp ν (hc₀.trans_le hXc))
    have hsq := Real.sqrt_le_sqrt
      (div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ 2 * Real.pi) hc₀ hXc)
    have hdiv : ν ^ 2 / (2 * X.re) ≤ M ^ 2 / (2 * c₀) :=
      div_le_div₀ (by positivity) (by nlinarith [abs_le.mp hM]) (by positivity) (by linarith)
    have hexp := (Real.exp_le_exp.mpr (by nlinarith : -X.re + ν ^ 2 / (2 * X.re) ≤
      M ^ 2 / (2 * c₀) + -c₀ * (k : ℝ))).trans_eq (Real.exp_add _ _)
    exact (h1.trans (mul_le_mul hsq hexp (by positivity) (by positivity))).trans_eq (by ring)
  have hpow : ‖X ^ (ν : ℂ)‖⁻¹ ≤ max (max 1 (c₀ ^ (-M))) (C₁ ^ M) * ((k : ℝ) + 1) ^ M := by
    rw [Complex.norm_cpow_real, ← Real.rpow_neg (norm_nonneg X)]
    have hν_abs := abs_le.mp hM
    rcases le_or_gt ‖X‖ 1 with hX1 | hX1
    · have hle1 : ‖X‖ ^ (-ν) ≤ max 1 (c₀ ^ (-M)) := by
        rcases le_or_gt 0 (-ν) with hn | hn
        · exact (Real.rpow_le_one (norm_nonneg X) hX1 hn).trans (le_max_left _ _)
        · exact ((Real.rpow_le_rpow_of_nonpos hc₀ hXnc hn.le).trans
            (Real.rpow_le_rpow_of_exponent_ge hc₀ (hXnc.trans hX1)
              (by linarith))).trans (le_max_right _ _)
      exact (hle1.trans (le_max_left _ _)).trans
        (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hk1 hM0))
    · have h1 := Real.rpow_le_rpow_of_exponent_le hX1.le (by linarith : -ν ≤ M)
      have h2 := (Real.rpow_le_rpow (norm_nonneg X) hnorm hM0).trans_eq
        (Real.mul_rpow hC₁.le (by positivity))
      exact (h1.trans h2).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  rw [norm_div, div_eq_mul_inv]
  exact (mul_le_mul hK hpow (by positivity) (by positivity)).trans_eq (by ring)

private lemma continuousOn_besselKSlit_branch {μ lam₀ : ℝ} {X : ℝ → ℂ}
    (hXc : Continuous X) (hre : ∀ lam ∈ Icc (-lam₀) lam₀, 0 < (X lam).re) :
    ContinuousOn (fun lam ↦ besselKSlit (1 / 2 - μ) (X lam) / (X lam) ^ ((1 / 2 - μ : ℝ) : ℂ))
      (Icc (-lam₀) lam₀) := by
  have hK := (Complex.analyticOnNhd_besselK (1 / 2 - μ)).continuousOn.comp hXc.continuousOn hre
  have hKs := hK.congr fun lam hlam ↦ besselKSlit_eq_besselK (1 / 2 - μ) (hre lam hlam)
  have hpow : ContinuousOn (fun lam ↦ (X lam) ^ ((1 / 2 - μ : ℝ) : ℂ)) (Icc (-lam₀) lam₀) :=
    ContinuousOn.cpow hXc.continuousOn continuousOn_const fun lam hlam ↦
      Complex.mem_slitPlane_iff.mpr (Or.inl (hre lam hlam))
  exact hKs.div hpow fun lam hlam ↦
    Complex.cpow_ne_zero_iff.mpr (Or.inl fun h0 ↦ by simpa [h0] using hre lam hlam)

/-- Right-hand continuity $\lim_{\lambda \to 0^+} \hat{T}_{\mu,\mathrm{hol}}(a; \lambda) =
\hat{T}_{\mu,\mathrm{hol}}(a; 0)$ for all $\mu \in \mathbb{R}$ and $a \in \Sigma_{\pi / 2}$. -/
theorem tendsto_besselSumPlusHol_zero_right (μ : ℝ) {a : ℂ}
    (ha : a ∈ Complex.openSector (Real.pi / 2)) :
    Tendsto (fun lam : ℝ ↦ besselSumPlusHol μ a lam) (𝓝[>] 0)
      (𝓝 (besselSumPlusHol μ a 0)) := by
  have ha_re : 0 < a.re := Complex.mem_openSector_pi_div_two_iff.mp ha
  have ha_norm : 0 < ‖a‖ := norm_pos_iff.mpr fun h0 ↦ by simp [h0] at ha_re
  let lam₀ : ℝ := Real.pi * a.re / (2 * (|a.im| + 1))
  let c₀ : ℝ := (1 / 2) * Real.pi * a.re
  let C₁ : ℝ := (2 * Real.pi + lam₀) * ‖a‖
  have hlam₀ : 0 < lam₀ := by positivity
  have hc₀ : 0 < c₀ := by positivity
  have hC₁ : 0 < C₁ := by positivity
  let Z : ℝ → ℝ → ℕ → ℂ := fun s lam k ↦
    ((2 * k + 2 : ℕ) : ℂ) * (Real.pi : ℂ) * a + (s : ℂ) * (Complex.I * (lam : ℂ) * a)
  have hZ_bd : ∀ s : ℝ, |s| = 1 → ∀ k : ℕ, ∀ lam ∈ Icc (-lam₀) lam₀,
      c₀ * ((k : ℝ) + 1) ≤ (Z s lam k).re ∧ ‖Z s lam k‖ ≤ C₁ * ((k : ℝ) + 1) := by
    intro s hs_abs k lam hlam
    have hs_im : s * (lam * a.im) ≤ c₀ := by
      have hfrac : |a.im| / (|a.im| + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      have hlam_im : |lam * a.im| ≤ c₀ :=
        calc |lam * a.im| = |lam| * |a.im| := abs_mul _ _
          _ ≤ lam₀ * |a.im| := mul_le_mul_of_nonneg_right (abs_le.mpr hlam) (abs_nonneg _)
          _ = c₀ * (|a.im| / (|a.im| + 1)) := by dsimp [c₀, lam₀]; field_simp
          _ ≤ c₀ := mul_le_of_le_one_right hc₀.le hfrac
      exact (abs_le.mp (by rwa [abs_mul, hs_abs, one_mul] : |s * (lam * a.im)| ≤ c₀)).2
    constructor
    · rw [show (Z s lam k).re = ((2 * k + 2 : ℕ) : ℝ) * Real.pi * a.re - s * (lam * a.im) by
        dsimp [Z]; simp; ring]
      dsimp [c₀] at *; push_cast; nlinarith [Real.pi_pos, k.cast_nonneg (α := ℝ)]
    · have habs : |lam| ≤ lam₀ := abs_le.mpr hlam
      have hc : ((2 * k + 2 : ℕ) : ℝ) * Real.pi + |lam| ≤ (2 * Real.pi + lam₀) * ((k : ℝ) + 1) := by
        push_cast; nlinarith [Real.pi_pos, k.cast_nonneg (α := ℝ)]
      calc ‖Z s lam k‖
          ≤ ‖((2 * k + 2 : ℕ) : ℂ) * (Real.pi : ℂ) * a‖ +
              ‖(s : ℂ) * (Complex.I * (lam : ℂ) * a)‖ := norm_add_le _ _
        _ = (((2 * k + 2 : ℕ) : ℝ) * Real.pi + |lam|) * ‖a‖ := by
            simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_natCast, Complex.norm_real,
              Real.norm_of_nonneg Real.pi_pos.le, Real.norm_eq_abs, hs_abs]; ring
        _ ≤ C₁ * ((k : ℝ) + 1) := by dsimp [C₁]; nlinarith [norm_nonneg a]
  have hpp (k : ℕ) (lam : ℝ) (hm : lam ∈ Icc (-lam₀) lam₀) :
      c₀ * ((k : ℝ) + 1) ≤ (besselArgPlusPlus a lam k).re ∧
        ‖besselArgPlusPlus a lam k‖ ≤ C₁ * ((k : ℝ) + 1) := by
    simpa [besselArgPlusPlus_def, Z] using hZ_bd 1 (by simp) k lam hm
  have hpm (k : ℕ) (lam : ℝ) (hm : lam ∈ Icc (-lam₀) lam₀) :
      c₀ * ((k : ℝ) + 1) ≤ (besselArgPlusMinus a lam k).re ∧
        ‖besselArgPlusMinus a lam k‖ ≤ C₁ * ((k : ℝ) + 1) := by
    simpa [show ∀ s, Z (-1) s k = besselArgPlusMinus a s k from fun s ↦ by
      dsimp [Z]; rw [besselArgPlusMinus_def]; push_cast; ring] using hZ_bd (-1) (by simp) k lam hm
  let M : ℝ := |1 / 2 - μ|
  let K : ℝ := Real.sqrt (2 * Real.pi / c₀) * Real.exp (M ^ 2 / (2 * c₀)) *
    max (max 1 (c₀ ^ (-M))) (C₁ ^ M)
  have hcont_tsum : ContinuousOn (fun lam : ℝ ↦ ∑' k : ℕ, besselSumPlusHolTerm μ a lam k)
      (Icc (-lam₀) lam₀) := by
    refine continuousOn_tsum (fun k ↦ ?_)
      ((summable_add_one_rpow_mul_exp_neg M c₀ hc₀).mul_left (2 * K)) (fun k lam hm ↦ ?_)
    · have h1 := continuousOn_besselKSlit_branch (μ := μ)
        (by simp only [besselArgPlusPlus_def]; fun_prop :
          Continuous fun lam : ℝ ↦ besselArgPlusPlus a lam k)
        (fun lam hm ↦ lt_of_lt_of_le (by positivity) (hpp k lam hm).1)
      have h2 := continuousOn_besselKSlit_branch (μ := μ)
        (by simp only [besselArgPlusMinus_def]; fun_prop :
          Continuous fun lam : ℝ ↦ besselArgPlusMinus a lam k)
        (fun lam hm ↦ lt_of_lt_of_le (by positivity) (hpm k lam hm).1)
      simp_rw [besselSumPlusHolTerm_def]
      exact (continuousOn_const.mul h1).sub (continuousOn_const.mul h2)
    · have hp_re := lt_of_lt_of_le (by positivity) (hpp k lam hm).1
      have hm_re := lt_of_lt_of_le (by positivity) (hpm k lam hm).1
      have hn_pp := norm_besselK_div_cpow_le_of_bounds (ν := 1 / 2 - μ) hc₀ hC₁ le_rfl
        (hpp k lam hm).1 (hpp k lam hm).2
      have hn_pm := norm_besselK_div_cpow_le_of_bounds (ν := 1 / 2 - μ) hc₀ hC₁ le_rfl
        (hpm k lam hm).1 (hpm k lam hm).2
      rw [besselSumPlusHolTerm_def]
      refine (norm_sub_le _ _).trans ?_
      simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_exp, show
        (-Complex.I * (Real.pi : ℂ) * (μ : ℂ)).re = 0 by simp, Real.exp_zero,
        show (Complex.I * (Real.pi : ℂ) * (μ : ℂ)).re = 0 by simp,
        besselKSlit_eq_besselK _ hp_re, besselKSlit_eq_besselK _ hm_re]
      dsimp [K, M]; linarith
  have hcont_at : ContinuousAt (fun lam : ℝ ↦ besselSumPlusHol μ a lam) 0 :=
    (continuousAt_const.mul (hcont_tsum.continuousAt (Icc_mem_nhds (by linarith) hlam₀))).congr
      (Eventually.of_forall fun lam ↦ (besselSumPlusHol_def μ a lam).symm)
  exact hcont_at.tendsto.mono_left nhdsWithin_le_nhds

/-! ### 4. Section 4 `HasSum` Identity for All $\mu > 1 / 2$ -/

private lemma continuous_besselK_order {z : ℂ} (hz : 0 < z.re) :
    Continuous (fun ν : ℝ ↦ Complex.besselK ν z) := by
  simp_rw [Complex.besselK_def]; rw [continuous_iff_continuousAt]; intro ν₀
  refine continuousAt_of_dominated
    (bound := fun t ↦ Real.exp (-z.re * Real.cosh t) * Real.cosh ((|ν₀| + 1) * t))
    (Eventually.of_forall fun ν ↦ (by fun_prop : Continuous fun t : ℝ ↦
      Complex.exp (-z * (Real.cosh t : ℂ)) * (Real.cosh (ν * t) : ℂ)).aestronglyMeasurable) ?_
    (Real.integrableOn_exp_neg_mul_cosh_mul_cosh (|ν₀| + 1) hz)
    (Eventually.of_forall fun t ↦ (by fun_prop : Continuous fun ν : ℝ ↦
      Complex.exp (-z * (Real.cosh t : ℂ)) * (Real.cosh (ν * t) : ℂ)).continuousAt)
  filter_upwards [Metric.ball_mem_nhds ν₀ zero_lt_one] with ν hν
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  have hν_le : |ν| ≤ |ν₀| + 1 := by
    have hd : |ν - ν₀| < 1 := by simpa [Real.dist_eq] using hν
    linarith [abs_sub_abs_le_abs_sub ν ν₀]
  rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.cosh_pos _), show (-z * (Real.cosh t : ℂ)).re = -z.re * Real.cosh t by simp]
  refine mul_le_mul_of_nonneg_left (Real.cosh_le_cosh.mpr ?_) (Real.exp_pos _).le
  rw [abs_mul, abs_mul, abs_of_pos ht, abs_of_nonneg (by positivity : 0 ≤ |ν₀| + 1)]
  exact mul_le_mul_of_nonneg_right hν_le ht.le

private lemma tsum_mathieuExpTermPlus_zero_of_nonint {μ : ℝ} (hμ : 1 / 2 < μ)
    (hμ_ni : ∀ k : ℕ, μ ≠ (k : ℝ) + 1) {a : ℂ} (ha : a ∈ Complex.openSector (Real.pi / 2)) :
    ∑' n : ℕ, (1 : ℂ) / ((n : ℂ) ^ 2 + a ^ 2) ^ (μ : ℂ) =
      1 / (2 * a ^ ((2 * μ : ℝ) : ℂ)) +
        (Real.sqrt Real.pi : ℂ) * (Real.Gamma (μ - 1 / 2) : ℂ) /
          (2 * a ^ ((2 * μ - 1 : ℝ) : ℂ) * (Real.Gamma μ : ℂ)) +
        ((2 : ℂ) ^ ((3 / 2 - μ : ℝ) : ℂ) * (Real.sqrt Real.pi : ℂ) /
            (a ^ ((2 * μ - 1 : ℝ) : ℂ) * (Real.Gamma μ : ℂ))) *
          ∑' k : ℕ,
            Complex.besselK (1 / 2 - μ) (((2 * k + 2 : ℕ) : ℂ) * (Real.pi : ℂ) * a) /
              (((2 * k + 2 : ℕ) : ℂ) * (Real.pi : ℂ) * a) ^ ((1 / 2 - μ : ℝ) : ℂ) := by
  have hμ0 : 0 < μ := by linarith
  have hrhs : Tendsto (fun lam : ℝ ↦ mathieuExpSeriesPlus μ a lam) (𝓝[>] 0)
      (𝓝 (1 / (2 * a ^ ((2 * μ : ℝ) : ℂ)) + laplaceMathieuIntegral μ a 0 + 0 +
        besselSumPlusHol μ a 0)) :=
    (((tendsto_const_nhds.add (tendsto_laplaceMathieuIntegral_zero_right hμ ha)).add
      (tendsto_branchContPlus_zero_right (Or.inr hμ_ni) ha)).add
      (tendsto_besselSumPlusHol_zero_right μ ha)).congr' (by
        filter_upwards [self_mem_nhdsWithin] with lam (hlam : 0 < lam)
        exact (mathieuExpSeriesPlus_eq_cont hμ0 hμ_ni hlam ha).symm)
  have heq := tendsto_nhds_unique (tendsto_mathieuExpSeriesPlus_zero_right hμ ha) hrhs
  rwa [add_zero, (laplaceMathieuIntegral_zero hμ ha).2,
    besselSumPlusHol_zero_right_of_nonint hμ0 hμ_ni ha] at heq

private lemma continuous_const_cpow_ofReal {z : ℂ} (hz : z ≠ 0) {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (fun ν : ℝ ↦ z ^ ((f ν : ℝ) : ℂ)) :=
  continuous_iff_continuousAt.mpr fun _ ↦
    (Complex.continuous_ofReal.comp hf).continuousAt.const_cpow (Or.inl hz)

/-- Section 4 (`main.tex` lines 478–481) `HasSum` identity for **all $\mu > 1 / 2$** and
$a \in \Sigma_{\pi / 2}$. -/
theorem hasSum_mathieuExpTermPlus_zero {μ : ℝ} (hμ : 1 / 2 < μ) {a : ℂ}
    (ha : a ∈ Complex.openSector (Real.pi / 2)) :
    HasSum (fun n : ℕ ↦ (1 : ℂ) / ((n : ℂ) ^ 2 + a ^ 2) ^ (μ : ℂ))
      (1 / (2 * a ^ ((2 * μ : ℝ) : ℂ)) +
        (Real.sqrt Real.pi : ℂ) * (Real.Gamma (μ - 1 / 2) : ℂ) /
          (2 * a ^ ((2 * μ - 1 : ℝ) : ℂ) * (Real.Gamma μ : ℂ)) +
        ((2 : ℂ) ^ ((3 / 2 - μ : ℝ) : ℂ) * (Real.sqrt Real.pi : ℂ) /
            (a ^ ((2 * μ - 1 : ℝ) : ℂ) * (Real.Gamma μ : ℂ))) *
          ∑' k : ℕ,
            Complex.besselK (1 / 2 - μ) (((2 * k + 2 : ℕ) : ℂ) * (Real.pi : ℂ) * a) /
              (((2 * k + 2 : ℕ) : ℂ) * (Real.pi : ℂ) * a) ^ ((1 / 2 - μ : ℝ) : ℂ)) := by
  let X : ℕ → ℂ := fun k ↦ ((2 * k + 2 : ℕ) : ℂ) * (Real.pi : ℂ) * a
  let Rhs : ℝ → ℂ := fun ν ↦
    1 / (2 * a ^ ((2 * ν : ℝ) : ℂ)) +
      (Real.sqrt Real.pi : ℂ) * (Real.Gamma (ν - 1 / 2) : ℂ) /
        (2 * a ^ ((2 * ν - 1 : ℝ) : ℂ) * (Real.Gamma ν : ℂ)) +
      ((2 : ℂ) ^ ((3 / 2 - ν : ℝ) : ℂ) * (Real.sqrt Real.pi : ℂ) /
          (a ^ ((2 * ν - 1 : ℝ) : ℂ) * (Real.Gamma ν : ℂ))) *
        ∑' k : ℕ, Complex.besselK (1 / 2 - ν) (X k) / (X k) ^ ((1 / 2 - ν : ℝ) : ℂ)
  suffices htsum : ∑' n : ℕ, (1 : ℂ) / ((n : ℂ) ^ 2 + a ^ 2) ^ (μ : ℂ) = Rhs μ by
    dsimp only [Rhs, X] at htsum; rw [← htsum]
    exact (summable_mathieuExpTermPlus_zero_of_half_lt hμ ha).hasSum
  by_cases hμ_ni : ∀ k : ℕ, μ ≠ (k : ℝ) + 1
  · exact tsum_mathieuExpTermPlus_zero_of_nonint hμ hμ_ni ha
  push Not at hμ_ni; obtain ⟨m, rfl⟩ := hμ_ni
  let μs : ℕ → ℝ := fun j ↦ ((m : ℝ) + 1) + 1 / ((j : ℝ) + 2)
  have hμs_lim : Tendsto μs atTop (𝓝 ((m : ℝ) + 1)) := by
    have h0 : Tendsto (fun j : ℕ ↦ (1 : ℝ) / ((j : ℝ) + 2)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun j ↦ by
        dsimp only [Function.comp_apply]; congr 1; push_cast; ring
    simpa [μs] using tendsto_const_nhds.add h0
  have hμs_ni : ∀ j k : ℕ, μs j ≠ (k : ℝ) + 1 := fun j k hk ↦ by
    have h1 : (1 : ℝ) / ((j : ℝ) + 2) = (((k : ℤ) - (m : ℤ) : ℤ) : ℝ) := by
      dsimp [μs] at hk; push_cast; linarith
    have hi1 : (0 : ℤ) < (k : ℤ) - (m : ℤ) := by
      exact_mod_cast (show (0 : ℝ) < (((k : ℤ) - (m : ℤ) : ℤ) : ℝ) from h1 ▸ by positivity)
    have hi2 : (k : ℤ) - (m : ℤ) < 1 := by
      exact_mod_cast (by rw [← h1, div_lt_one (by positivity)]; linarith [j.cast_nonneg (α := ℝ)] :
        (((k : ℤ) - (m : ℤ) : ℤ) : ℝ) < 1)
    omega
  have hμs_mem : ∀ j : ℕ, ((m : ℝ) + 1) ≤ μs j ∧ μs j ≤ ((m : ℝ) + 1) + 1 / 2 := fun j ↦
    ⟨le_add_of_nonneg_right (by positivity), by
      have := one_div_le_one_div_of_le (by norm_num) (by linarith [j.cast_nonneg (α := ℝ)] :
        (2 : ℝ) ≤ (j : ℝ) + 2)
      dsimp [μs]; linarith⟩
  have hlhs_lim : Tendsto (fun j : ℕ ↦ ∑' n : ℕ, (1 : ℂ) / ((n : ℂ) ^ 2 + a ^ 2) ^ (μs j : ℂ))
      atTop (𝓝 (∑' n : ℕ, (1 : ℂ) / ((n : ℂ) ^ 2 + a ^ 2) ^ (((m : ℝ) + 1 : ℝ) : ℂ))) := by
    refine tendsto_tsum_of_dominated_convergence
      ((summable_mathieuExpTermPlus_zero_of_half_lt hμ ha).norm.add
        (summable_mathieuExpTermPlus_zero_of_half_lt
          (by linarith : 1 / 2 < ((m : ℝ) + 1) + 1 / 2) ha).norm) (fun n ↦ ?_) ?_
    · exact ((continuous_const.div (continuous_const_cpow_ofReal (natCast_sq_add_sq_ne_zero ha n)
        continuous_id) fun _ ↦ Complex.cpow_ne_zero_iff.mpr
        (Or.inl (natCast_sq_add_sq_ne_zero ha n))).tendsto ((m : ℝ) + 1)).comp hμs_lim
    · refine Eventually.of_forall fun j n ↦ ?_
      have hnp : ∀ ν : ℝ, ‖(1 : ℂ) / ((n : ℂ) ^ 2 + a ^ 2) ^ (ν : ℂ)‖ =
          ‖(n : ℂ) ^ 2 + a ^ 2‖ ^ (-ν) := fun ν ↦ by
        rw [one_div, norm_inv, Complex.norm_cpow_real, Real.rpow_neg (norm_nonneg _)]
      rw [hnp, hnp, hnp]
      rcases le_or_gt 1 ‖(n : ℂ) ^ 2 + a ^ 2‖ with h1 | h1
      · exact (Real.rpow_le_rpow_of_exponent_le h1 (by linarith [(hμs_mem j).1])).trans
          (le_add_of_nonneg_right (by positivity))
      · exact (Real.rpow_le_rpow_of_exponent_ge (norm_pos_iff.mpr (natCast_sq_add_sq_ne_zero ha n))
          h1.le (by linarith [(hμs_mem j).2])).trans (le_add_of_nonneg_left (by positivity))
  have ha0 : a ≠ 0 := (Complex.mem_openSector_iff.mp ha).1
  let c₀ : ℝ := Real.pi * a.re
  let C₁ : ℝ := 2 * Real.pi * ‖a‖
  let M : ℝ := (m : ℝ) + 1 + 1 / 2
  have hc₀ : 0 < c₀ := mul_pos Real.pi_pos (Complex.mem_openSector_pi_div_two_iff.mp ha)
  have hbes_lim : Tendsto (fun j : ℕ ↦ ∑' k : ℕ,
        Complex.besselK (1 / 2 - μs j) (X k) / (X k) ^ ((1 / 2 - μs j : ℝ) : ℂ))
      atTop (𝓝 (∑' k : ℕ, Complex.besselK (1 / 2 - ((m : ℝ) + 1)) (X k) /
        (X k) ^ ((1 / 2 - ((m : ℝ) + 1) : ℝ) : ℂ))) := by
    refine tendsto_tsum_of_dominated_convergence
      ((summable_add_one_rpow_mul_exp_neg M c₀ hc₀).mul_left
        (Real.sqrt (2 * Real.pi / c₀) * Real.exp (M ^ 2 / (2 * c₀)) *
          max (max 1 (c₀ ^ (-M))) (C₁ ^ M))) (fun k ↦ ?_) ?_
    · have hXk_re : 0 < (X k).re := by
        simpa [X, besselArgPlusPlus_def] using re_besselArgPlusPlus_zero_pos ha k
      have hXk0 : X k ≠ 0 := fun h0 ↦ by simp [h0] at hXk_re
      exact (((continuous_besselK_order hXk_re).comp (continuous_const.sub continuous_id)).div
        (continuous_const_cpow_ofReal hXk0 (by fun_prop : Continuous fun ν : ℝ ↦ 1 / 2 - ν))
        fun _ ↦ Complex.cpow_ne_zero_iff.mpr (Or.inl hXk0)).tendsto ((m : ℝ) + 1) |>.comp hμs_lim
    · refine Eventually.of_forall fun j k ↦ ?_
      have hre_k : c₀ * ((k : ℝ) + 1) ≤ (X k).re := by
        rw [show (X k).re = ((2 * k + 2 : ℕ) : ℝ) * c₀ by simp [X, c₀, Complex.mul_re]; ring]
        push_cast; nlinarith [hc₀, k.cast_nonneg (α := ℝ)]
      have hnorm_k : ‖X k‖ ≤ C₁ * ((k : ℝ) + 1) := by
        simp only [X, C₁, norm_mul, Complex.norm_natCast, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le]
        push_cast; nlinarith [Real.pi_pos, norm_nonneg a, k.cast_nonneg (α := ℝ)]
      exact norm_besselK_div_cpow_le_of_bounds hc₀ (by positivity)
        (abs_le.mpr ⟨by dsimp [M]; linarith [(hμs_mem j).2],
          by dsimp [M]; linarith [(hμs_mem j).1]⟩) hre_k hnorm_k
  have hrhs_lim : Tendsto (fun j : ℕ ↦ Rhs (μs j)) atTop (𝓝 (Rhs ((m : ℝ) + 1))) := by
    have hGm_ne : (Real.Gamma ((m : ℝ) + 1) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hG_half : ContinuousAt (fun ν : ℝ ↦ (Real.Gamma (ν - 1 / 2) : ℂ)) ((m : ℝ) + 1) :=
      Complex.continuous_ofReal.continuousAt.comp
        ((Real.differentiableAt_Gamma fun k hk ↦ by
          linarith [m.cast_nonneg (α := ℝ), k.cast_nonneg (α := ℝ)]).continuousAt.comp
          (continuous_id.sub continuous_const).continuousAt)
    have hG_m : ContinuousAt (fun ν : ℝ ↦ (Real.Gamma ν : ℂ)) ((m : ℝ) + 1) :=
      Complex.continuous_ofReal.continuousAt.comp
        (Real.differentiableAt_Gamma fun k hk ↦ by
          linarith [m.cast_nonneg (α := ℝ), k.cast_nonneg (α := ℝ)]).continuousAt
    have hca2 := continuous_const_cpow_ofReal ha0 (by fun_prop : Continuous fun ν : ℝ ↦ 2 * ν)
    have hca21 := continuous_const_cpow_ofReal ha0 (by fun_prop : Continuous fun ν : ℝ ↦ 2 * ν - 1)
    have hc2 := continuous_const_cpow_ofReal two_ne_zero
      (by fun_prop : Continuous fun ν : ℝ ↦ 3 / 2 - ν)
    have h1 := (((continuousAt_const (y := (1 : ℂ))).div (continuousAt_const.mul hca2.continuousAt)
      (mul_ne_zero two_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl ha0)))).tendsto).comp hμs_lim
    have h2 := ((((continuousAt_const (y := (Real.sqrt Real.pi : ℂ))).mul hG_half).div
      ((continuousAt_const.mul hca21.continuousAt).mul hG_m)
      (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl ha0)))
        hGm_ne)).tendsto).comp hμs_lim
    have h3 := (((hc2.continuousAt.mul (continuousAt_const (y := (Real.sqrt Real.pi : ℂ)))).div
      (hca21.continuousAt.mul hG_m)
      (mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl ha0)) hGm_ne)).tendsto).comp hμs_lim
    exact (h1.add h2).add (h3.mul hbes_lim)
  exact tendsto_nhds_unique (hlhs_lim.congr fun j ↦ tsum_mathieuExpTermPlus_zero_of_nonint
    (by linarith [(hμs_mem j).1]) (hμs_ni j) ha) hrhs_lim

/-! ### 5. Sharpness Refutation for $\mu \le 1 / 2$ (`main.tex` Lines 480–481) -/

private lemma ofReal_mul_cpow_of_pos {r : ℝ} (hr : 0 < r) {w : ℂ} (hw : w ≠ 0) (s : ℂ) :
    ((r : ℂ) * w) ^ s = (r : ℂ) ^ s * w ^ s := by
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') hw),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne'),
    Complex.cpow_def_of_ne_zero hw, Complex.log_ofReal_mul hr hw, Complex.ofReal_log hr.le,
    add_mul, Complex.exp_add]

/-- For every $\mu \le 1 / 2$ and $a \in \Sigma_{\pi / 2}$, the partial-sum norms of
$\sum_{n=0}^\infty (n^2 + a^2)^{-\mu}$ diverge to $+\infty$. -/
theorem tendsto_norm_sum_mathieuExpTermPlus_zero_atTop {μ : ℝ} (hμ : μ ≤ 1 / 2) {a : ℂ}
    (ha : a ∈ Complex.openSector (Real.pi / 2)) :
    Tendsto (fun N : ℕ ↦
        ‖∑ n ∈ Finset.range N, (1 : ℂ) / ((n : ℂ) ^ 2 + a ^ 2) ^ (μ : ℂ)‖)
      atTop atTop := by
  let f : ℕ → ℂ := fun n ↦ (1 : ℂ) / ((n : ℂ) ^ 2 + a ^ 2) ^ (μ : ℂ)
  have h_inv_sq : Tendsto (fun n : ℕ ↦ a ^ 2 / (n : ℂ) ^ 2) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ ((n : ℂ) ^ 2)⁻¹) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]; simp only [norm_inv, norm_pow, Complex.norm_natCast]
      exact tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop two_ne_zero).comp
        tendsto_natCast_atTop_atTop)
    simpa [div_eq_mul_inv] using tendsto_const_nhds.mul h0
  have h_fac_lim : Tendsto (fun n : ℕ ↦ (1 + a ^ 2 / (n : ℂ) ^ 2) ^ (-(μ : ℂ))) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (ContinuousAt.cpow continuousAt_id continuousAt_const
      (by simp : (1 : ℂ) ∈ Complex.slitPlane)).tendsto.comp
      (by simpa using tendsto_const_nhds.add h_inv_sq)
  have hre_ev : ∀ᶠ n : ℕ in atTop, 1 / 2 ≤ ((1 + a ^ 2 / (n : ℂ) ^ 2) ^ (-(μ : ℂ))).re :=
    ((Complex.continuous_re.tendsto 1).comp h_fac_lim).eventually
      (le_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hre_ev.and (eventually_ge_atTop 1))
  have hre_lb : ∀ n : ℕ, N ≤ n → (1 / 2 : ℝ) * ((n : ℝ) ^ (2 * μ))⁻¹ ≤ (f n).re := fun n hn ↦ by
    obtain ⟨hre_fac, hn1⟩ := hN n hn
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hsplit : (n : ℂ) ^ 2 + a ^ 2 = ((((n : ℝ) ^ 2 : ℝ)) : ℂ) * (1 + a ^ 2 / (n : ℂ) ^ 2) := by
      push_cast; field_simp [Nat.cast_ne_zero.mpr (by omega : n ≠ 0)]
    have hfn : f n = ((((n : ℝ) ^ (-2 * μ) : ℝ)) : ℂ) * (1 + a ^ 2 / (n : ℂ) ^ 2) ^ (-(μ : ℂ)) := by
      dsimp only [f]
      rw [one_div, ← Complex.cpow_neg, hsplit,
        ofReal_mul_cpow_of_pos (sq_pos_of_pos hn0)
          (right_ne_zero_of_mul (hsplit ▸ natCast_sq_add_sq_ne_zero ha n)),
        ← Complex.ofReal_neg, ← Complex.ofReal_cpow (sq_nonneg (n : ℝ)),
        ← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_mul hn0.le]
      congr 2; ring_nf
    rw [hfn, Complex.re_ofReal_mul, show (-2 * μ : ℝ) = -(2 * μ) by ring, Real.rpow_neg hn0.le]
    nlinarith [inv_nonneg.mpr (Real.rpow_nonneg hn0.le (2 * μ))]
  let g : ℕ → ℝ := fun n ↦ if n < N then 0 else (1 / 2 : ℝ) * ((n : ℝ) ^ (2 * μ))⁻¹
  have hg_nn : ∀ n : ℕ, 0 ≤ g n := fun n ↦ by dsimp [g]; split_ifs <;> positivity
  have hg_not_sum : ¬ Summable g := fun hsum ↦ by
    have h1 : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) * (((k + N : ℕ) : ℝ) ^ (2 * μ))⁻¹) :=
      ((summable_nat_add_iff N).2 hsum).congr fun k ↦ by
        dsimp [g]; simp [Nat.not_lt.mpr (Nat.le_add_left N k)]
    exact (Real.summable_nat_rpow_inv.not.mpr (by linarith : ¬ 1 < 2 * μ))
      ((summable_nat_add_iff N).1 ((h1.mul_left 2).congr fun k ↦ by ring))
  have hg_atTop : Tendsto (fun M : ℕ ↦ ∑ n ∈ Finset.range M, g n) atTop atTop :=
    tendsto_atTop_atTop.mpr fun C ↦ by
      by_contra h; push Not at h
      exact hg_not_sum (summable_of_sum_range_le (c := C) hg_nn fun M₀ ↦ by
        obtain ⟨M, hMM₀, hMC⟩ := h M₀
        exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hMM₀)
          fun _ _ _ ↦ hg_nn _).trans hMC.le)
  refine tendsto_atTop_mono' atTop ?_
    (tendsto_atTop_add_const_left atTop (∑ n ∈ Finset.range N, (f n).re) hg_atTop)
  filter_upwards [eventually_ge_atTop N] with M hMN
  have hIco : ∑ n ∈ Finset.Ico N M, g n ≤ ∑ n ∈ Finset.Ico N M, (f n).re :=
    Finset.sum_le_sum fun n hn ↦ by
      simpa [g, Nat.not_lt.mpr (Finset.mem_Ico.mp hn).1] using hre_lb n (Finset.mem_Ico.mp hn).1
  calc (∑ n ∈ Finset.range N, (f n).re) + ∑ n ∈ Finset.range M, g n
      = (∑ n ∈ Finset.range N, (f n).re) + ∑ n ∈ Finset.Ico N M, g n := by
          rw [← Finset.sum_range_add_sum_Ico g hMN, Finset.sum_eq_zero (s := Finset.range N)
            (f := g) fun n hn ↦ by simp [g, Finset.mem_range.mp hn], zero_add]
    _ ≤ (∑ n ∈ Finset.range M, f n).re := by
          rw [Complex.re_sum, ← Finset.sum_range_add_sum_Ico (fun n ↦ (f n).re) hMN]; linarith
    _ ≤ ‖∑ n ∈ Finset.range M, f n‖ := Complex.re_le_norm _

/-- For every $\mu \le 1 / 2$ and $a \in \Sigma_{\pi / 2}$,
$\sum_{n=0}^\infty (n^2 + a^2)^{-\mu}$ fails to be summable. -/
theorem not_summable_mathieuExpTermPlus_zero_of_le_half {μ : ℝ} (hμ : μ ≤ 1 / 2) {a : ℂ}
    (ha : a ∈ Complex.openSector (Real.pi / 2)) :
    ¬ Summable (fun n : ℕ ↦ (1 : ℂ) / ((n : ℂ) ^ 2 + a ^ 2) ^ (μ : ℂ)) := fun hsum ↦
  not_tendsto_atTop_of_tendsto_nhds (hsum.hasSum.tendsto_sum_nat).norm
    (tendsto_norm_sum_mathieuExpTermPlus_zero_atTop hμ ha)

/-- For every $\mu \le 1 / 2$, $a \in \Sigma_{\pi / 2}$, and $S \in \mathbb{C}$,
$\sum_{n=0}^\infty (n^2 + a^2)^{-\mu}$ does not have sum $S$. -/
theorem not_hasSum_mathieuExpTermPlus_zero_of_le_half {μ : ℝ} (hμ : μ ≤ 1 / 2) {a : ℂ}
    (ha : a ∈ Complex.openSector (Real.pi / 2)) (S : ℂ) :
    ¬ HasSum (fun n : ℕ ↦ (1 : ℂ) / ((n : ℂ) ^ 2 + a ^ 2) ^ (μ : ℂ)) S :=
  fun hs ↦ not_summable_mathieuExpTermPlus_zero_of_le_half hμ ha hs.summable

/-- Concrete non-summability witness at $\mu = 1 / 2$ and $a = 1$. -/
theorem not_summable_mathieuExpTermPlus_zero_one_half_one :
    ¬ Summable (fun n : ℕ ↦ (1 : ℂ) / ((n : ℂ) ^ 2 + (1 : ℂ) ^ 2) ^ ((1 / 2 : ℝ) : ℂ)) :=
  not_summable_mathieuExpTermPlus_zero_of_le_half le_rfl (by simp [Real.pi_pos])

/-- Concrete `HasSum` refutation witness at $\mu = 1 / 2$ and $a = 1$. -/
theorem not_hasSum_mathieuExpTermPlus_zero_one_half_one (S : ℂ) :
    ¬ HasSum (fun n : ℕ ↦ (1 : ℂ) / ((n : ℂ) ^ 2 + (1 : ℂ) ^ 2) ^ ((1 / 2 : ℝ) : ℂ)) S :=
  not_hasSum_mathieuExpTermPlus_zero_of_le_half le_rfl (by simp [Real.pi_pos]) S

/-- Concrete `HasSum` refutation witness at $\mu = 1 / 4$ and $a = 1$. -/
theorem not_hasSum_mathieuExpTermPlus_zero_quarter_one (S : ℂ) :
    ¬ HasSum (fun n : ℕ ↦ (1 : ℂ) / ((n : ℂ) ^ 2 + (1 : ℂ) ^ 2) ^ ((1 / 4 : ℝ) : ℂ)) S :=
  not_hasSum_mathieuExpTermPlus_zero_of_le_half (by norm_num) (by simp [Real.pi_pos]) S

end Papers.arxiv_2111_09623

end
