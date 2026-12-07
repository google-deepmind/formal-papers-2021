module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanna Okrasińska-Płociniczak, Łukasz
   Płociniczak, "Second order scheme for self-similar solutions of a time-fractional porous
   medium equation on the half-line", arXiv:2106.05138v2, https://arxiv.org/abs/2106.05138, DOI:
   https://doi.org/10.1016/j.amc.2022.127033. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_05138.QuadratureScheme

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Initial Starting Steps $v_0, v_1$ for the Second-Order Quadrature Scheme

Formalizes the starting-value limit formula $v_0$, the implicit
nonlinear equation for the second starting step $v_1$, existence,
uniqueness, positive lower bound, and $O(h^2)$ accuracy of $v_1$, as well as exact reproduction on
constant-benchmark kernels $K(z, s) = K_+ (z - s)^\gamma$, from Section 3.1 of
Okrasińska-Płociniczak and Płociniczak (`arXiv:2106.05138v2`).

## Main declarations

* `Papers.arxiv_2106_05138.tendsto_initialStepZero_of_continuousOn`: convergence of the
  first starting-value formula to $v(0)$ as $h \to 0^+$.
* `Papers.arxiv_2106_05138.IsInitialStepOne`,
  `Papers.arxiv_2106_05138.isInitialStepOne_def`,
  `Papers.arxiv_2106_05138.isInitialStepOne_iff`: predicate for the second starting
  value $v_1 > 0$.
* `Papers.arxiv_2106_05138.existsUnique_isInitialStepOne`,
  `Papers.arxiv_2106_05138.isInitialStepOne_ge_min`: existence, uniqueness, and lower
  bound for $v_1$.
* `Papers.arxiv_2106_05138.rpow_sub_rpow_ge_mul_abs`,
  `Papers.arxiv_2106_05138.isInitialStepOne_error_le`,
  `Papers.arxiv_2106_05138.isInitialStepOne_error_div_le`: power-law Lipschitz lower
  bound and $O(h^2)$ error estimate for $v_1$.
* `Papers.arxiv_2106_05138.initialStepZero_const_kernel`,
  `Papers.arxiv_2106_05138.isInitialStepOne_const_kernel`,
  `Papers.arxiv_2106_05138.explicitVolterraSeq_const_kernel`: exact starting values and
  exact constant reproduction across the full grid for $K(z, s) = K_+ (z - s)^\gamma$.

## Source correspondence

`arXiv:2106.05138v2` (`main3.tex`, Section 3.1):
`\label{eqn:InitialStep0}`–`\label{eqn:InitialStep1}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2106_05138

open Filter MeasureTheory ProbabilityTheory Set intervalIntegral
open scoped Topology

private lemma mul_peeledExp_eq' {m γ : ℝ} (hm : 0 < m) :
    γ + (γ + 1) / m + 1 = (m + 1) * ((γ + 1) / m) := by field_simp [hm.ne']; ring

private lemma intervalIntegrable_sub_rpow_mul_rpow_local' {γ p z : ℝ} (hγ : 0 ≤ γ) (hp : 0 ≤ p)
    (a b : ℝ) : IntervalIntegrable (fun s : ℝ ↦ (z - s) ^ γ * s ^ p) volume a b :=
  (((Real.continuous_rpow_const hγ).comp (continuous_const.sub continuous_id)).mul
    (Real.continuous_rpow_const hp)).intervalIntegrable a b

private lemma beta_add_one_right_le' {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ProbabilityTheory.beta a (b + 1) ≤ ProbabilityTheory.beta a b := by
  rw [ProbabilityTheory.beta_comm a (b + 1), ProbabilityTheory.beta_comm a b,
    ProbabilityTheory.beta_add_one_left hb.ne' (by linarith)]
  exact mul_le_of_le_one_left (ProbabilityTheory.beta_pos hb ha).le
    ((div_le_one (by linarith)).mpr (by linarith))

private lemma K_plus_nonneg_of_bounds' {K : ℝ → ℝ → ℝ} {γ K_plus : ℝ}
    (hK_nonneg : ∀ z ∈ Icc 0 1, ∀ s ∈ Icc 0 z, 0 ≤ K z s)
    (hK_hi : ∀ z ∈ Icc 0 1, ∀ s ∈ Icc 0 z, K z s ≤ K_plus * (z - s) ^ γ) : 0 ≤ K_plus := by
  have h0 := hK_nonneg 1 ⟨zero_le_one, le_rfl⟩ 0 ⟨le_rfl, zero_le_one⟩
  have h1 := hK_hi 1 ⟨zero_le_one, le_rfl⟩ 0 ⟨le_rfl, zero_le_one⟩
  simp only [sub_zero, Real.one_rpow, mul_one] at h1; exact h0.trans h1

private lemma integral_sub_rpow_mul_rpow_gen {γ q z : ℝ} (hγ : 0 ≤ γ) (hq : 0 ≤ q) (hz : 0 ≤ z) :
    ∫ s in (0 : ℝ)..z, (z - s) ^ γ * s ^ q =
      ProbabilityTheory.beta (γ + 1) (q + 1) * z ^ (γ + q + 1) := by
  rcases eq_or_lt_of_le hz with rfl | hz0
  · simp [Real.zero_rpow (by linarith : γ + q + 1 ≠ 0)]
  · have hscale := intervalIntegral.integral_comp_mul_left
      (f := fun s : ℝ ↦ (z - s) ^ γ * s ^ q) (a := (0 : ℝ)) (b := 1) hz0.ne'
    simp only [mul_zero, mul_one, smul_eq_mul] at hscale
    have hcongr : ∫ t in (0 : ℝ)..1, (z - z * t) ^ γ * (z * t) ^ q = (z ^ γ * z ^ q) *
        ∫ t in (0 : ℝ)..1, t ^ ((q + 1) - 1) * (1 - t) ^ ((γ + 1) - 1) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le zero_le_one] at ht
      rw [show z - z * t = z * (1 - t) by ring, Real.mul_rpow hz0.le (sub_nonneg.mpr ht.2),
        Real.mul_rpow hz0.le ht.1, add_sub_cancel_right, add_sub_cancel_right]; ring
    have hmul : z * (z ^ γ * z ^ q) = z ^ (γ + q + 1) := by
      calc z * (z ^ γ * z ^ q)
          = z ^ (1 : ℝ) * z ^ γ * z ^ q := by rw [Real.rpow_one]; ring
        _ = z ^ (1 + γ) * z ^ q := by rw [← Real.rpow_add hz0]
        _ = z ^ (1 + γ + q) := by rw [← Real.rpow_add hz0]
        _ = z ^ (γ + q + 1) := by ring_nf
    rw [← mul_inv_cancel_left₀ hz0.ne' (∫ s in (0 : ℝ)..z, (z - s) ^ γ * s ^ q), ← hscale,
      hcongr, ← mul_assoc, TauCeti.integral_rpow_mul_one_sub_rpow (by linarith) (by linarith),
      ProbabilityTheory.beta_comm, hmul, mul_comm]

private lemma beta_add_two_right_le_half {γ p : ℝ} (hγ : 0 ≤ γ) (hp : 0 < p) :
    ProbabilityTheory.beta (γ + 1) (p + 2) ≤ 1 / 2 := by
  rw [ProbabilityTheory.beta_comm,
    ← TauCeti.integral_rpow_mul_one_sub_rpow (by linarith : 0 < p + 2) (by linarith : 0 < γ + 1)]
  have hmono : ∫ t in (0 : ℝ)..1, t ^ (p + 2 - 1) * (1 - t) ^ (γ + 1 - 1) ≤
      ∫ t in (0 : ℝ)..1, t := by
    refine intervalIntegral.integral_mono_on zero_le_one
      (TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow (by linarith) (by linarith)
        ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩) (continuous_id.intervalIntegrable 0 1)
      fun t ht ↦ ?_
    have hpow1 : t ^ (p + 2 - 1) ≤ t := by
      rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · simp [Real.zero_rpow (by linarith : p + 2 - 1 ≠ 0)]
      · simpa [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_ge ht0 ht.2 (by linarith : 1 ≤ p + 2 - 1)
    have hpow2 : (1 - t) ^ (γ + 1 - 1) ≤ 1 := by
      rw [show γ + 1 - 1 = γ by ring]
      exact Real.rpow_le_one (sub_nonneg.mpr ht.2) (sub_le_self 1 ht.1) hγ
    exact (mul_le_mul hpow1 hpow2 (Real.rpow_nonneg (sub_nonneg.mpr ht.2) _) ht.1).trans_eq
      (mul_one t)
  simpa using hmono.trans_eq (by norm_num : ∫ t in (0 : ℝ)..1, t = 1 / 2)

private lemma initialStepZero_diff_bound {K : ℝ → ℝ → ℝ} {v : ℝ → ℝ}
    {m γ K_plus h δ_osc : ℝ} (hm : 0 < m) (hγ : 0 ≤ γ) (hKp : 0 ≤ K_plus)
    (hh0 : 0 < h) (hh1 : h ≤ 1)
    (hK_cont : ContinuousOn (Function.uncurry K) (Icc 0 1 ×ˢ Icc 0 1))
    (hK_nonneg : ∀ z ∈ Icc 0 1, ∀ s ∈ Icc 0 z, 0 ≤ K z s)
    (hK_hi : ∀ z ∈ Icc 0 1, ∀ s ∈ Icc 0 z, K z s ≤ K_plus * (z - s) ^ γ)
    (hv : IsPeeledVolterraSolOn K m γ 1 v)
    (hosc : ∀ σ ∈ Icc (0 : ℝ) 1, |v (h * σ) - v h| ≤ δ_osc) :
    |v h ^ (m + 1) - v h * (h ^ (-γ) * ∫ σ in (0 : ℝ)..1, K h (h * σ) * σ ^ ((γ + 1) / m))| ≤
      K_plus * ProbabilityTheory.beta (γ + 1) ((γ + 1) / m + 1) * δ_osc := by
  have hp : 0 < (γ + 1) / m := by positivity
  have hh_icc : h ∈ Icc (0 : ℝ) 1 := ⟨hh0.le, hh1⟩
  have hscale_v : ∫ s in (0 : ℝ)..h, K h s * s ^ ((γ + 1) / m) * v s = h ^ (1 + (γ + 1) / m) *
      ∫ σ in (0 : ℝ)..1, K h (h * σ) * σ ^ ((γ + 1) / m) * v (h * σ) := by
    have hs := intervalIntegral.integral_comp_mul_left
      (f := fun s : ℝ ↦ K h s * s ^ ((γ + 1) / m) * v s) (a := (0 : ℝ)) (b := 1) hh0.ne'
    simp only [mul_zero, mul_one, smul_eq_mul] at hs
    have hcongr : ∫ σ in (0 : ℝ)..1, K h (h * σ) * (h * σ) ^ ((γ + 1) / m) * v (h * σ) =
        h ^ ((γ + 1) / m) * ∫ σ in (0 : ℝ)..1, K h (h * σ) * σ ^ ((γ + 1) / m) * v (h * σ) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun σ hσ ↦ ?_
      rw [uIcc_of_le zero_le_one] at hσ; rw [Real.mul_rpow hh0.le hσ.1]; ring
    have hmul_h : h * h ^ ((γ + 1) / m) = h ^ (1 + (γ + 1) / m) := by
      calc h * h ^ ((γ + 1) / m) = h ^ (1 : ℝ) * h ^ ((γ + 1) / m) := by rw [Real.rpow_one]
        _ = h ^ (1 + (γ + 1) / m) := (Real.rpow_add hh0 _ _).symm
    rw [← mul_inv_cancel_left₀ hh0.ne' (∫ s in (0 : ℝ)..h, K h s * s ^ ((γ + 1) / m) * v s),
      ← hs, hcongr, ← mul_assoc, hmul_h]
  have hexp : -((m + 1) * ((γ + 1) / m)) + (1 + (γ + 1) / m) = -γ := by field_simp [hm.ne']; ring
  have hK_cont_σ : ContinuousOn (fun σ : ℝ ↦ K h (h * σ)) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact hK_cont.comp (continuousOn_const.prodMk (continuousOn_const.mul continuousOn_id))
      fun σ hσ ↦ ⟨hh_icc, mul_nonneg hh0.le hσ.1, (mul_le_of_le_one_right hh0.le hσ.2).trans hh1⟩
  have hv_cont_σ : ContinuousOn (fun σ : ℝ ↦ v (h * σ)) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact hv.continuousOn.comp (continuousOn_const.mul continuousOn_id)
      fun σ hσ ↦ ⟨mul_nonneg hh0.le hσ.1, (mul_le_of_le_one_right hh0.le hσ.2).trans hh1⟩
  have hpow_σ : ContinuousOn (fun σ : ℝ ↦ σ ^ ((γ + 1) / m)) (uIcc 0 1) :=
    (Real.continuous_rpow_const hp.le).continuousOn
  have hi1 : IntervalIntegrable (fun σ ↦ K h (h * σ) * σ ^ ((γ + 1) / m) * v (h * σ)) volume 0 1 :=
    ((hK_cont_σ.mul hpow_σ).mul hv_cont_σ).intervalIntegrable
  have hi2 : IntervalIntegrable (fun σ ↦ K h (h * σ) * σ ^ ((γ + 1) / m) * v h) volume 0 1 :=
    ((hK_cont_σ.mul hpow_σ).mul (continuousOn_const (c := v h))).intervalIntegrable
  have hdiff_eq : v h ^ (m + 1) -
        v h * (h ^ (-γ) * ∫ σ in (0 : ℝ)..1, K h (h * σ) * σ ^ ((γ + 1) / m)) =
      h ^ (-γ) * ∫ σ in (0 : ℝ)..1, K h (h * σ) * σ ^ ((γ + 1) / m) * (v (h * σ) - v h) := by
    rw [hv.integral_eq ⟨hh0, hh1⟩, hscale_v, ← mul_assoc, ← Real.rpow_add hh0, hexp,
      show v h * (h ^ (-γ) * ∫ σ in (0 : ℝ)..1, K h (h * σ) * σ ^ ((γ + 1) / m)) =
        h ^ (-γ) * ∫ σ in (0 : ℝ)..1, K h (h * σ) * σ ^ ((γ + 1) / m) * v h by
          rw [mul_comm (v h) _, mul_assoc, ← intervalIntegral.integral_mul_const],
      ← mul_sub, ← intervalIntegral.integral_sub hi1 hi2]
    congr 1; exact intervalIntegral.integral_congr fun σ _ ↦ by ring
  have hmono : ∫ σ in (0 : ℝ)..1, |K h (h * σ) * σ ^ ((γ + 1) / m) * (v (h * σ) - v h)| ≤
      ∫ σ in (0 : ℝ)..1, (K_plus * h ^ γ * δ_osc) * ((1 - σ) ^ γ * σ ^ ((γ + 1) / m)) := by
    refine intervalIntegral.integral_mono_on zero_le_one
      ((hK_cont_σ.mul hpow_σ).mul (hv_cont_σ.sub continuousOn_const)).intervalIntegrable.abs
      ((intervalIntegrable_sub_rpow_mul_rpow_local' hγ hp.le (z := 1) 0 1).const_mul _)
      fun σ hσ ↦ ?_
    have hσ_h : h * σ ∈ Icc 0 h := ⟨mul_nonneg hh0.le hσ.1, mul_le_of_le_one_right hh0.le hσ.2⟩
    have hK_le : K h (h * σ) ≤ K_plus * h ^ γ * (1 - σ) ^ γ :=
      (hK_hi h hh_icc (h * σ) hσ_h).trans_eq (by
        rw [show h - h * σ = h * (1 - σ) by ring, Real.mul_rpow hh0.le (sub_nonneg.mpr hσ.2)]; ring)
    rw [abs_mul, abs_mul, abs_of_nonneg (hK_nonneg h hh_icc (h * σ) hσ_h),
      abs_of_nonneg (Real.rpow_nonneg hσ.1 _)]
    exact (mul_le_mul (mul_le_mul_of_nonneg_right hK_le (Real.rpow_nonneg hσ.1 _)) (hosc σ hσ)
      (abs_nonneg _) (mul_nonneg (mul_nonneg (mul_nonneg hKp (Real.rpow_nonneg hh0.le _))
        (Real.rpow_nonneg (sub_nonneg.mpr hσ.2) _)) (Real.rpow_nonneg hσ.1 _))).trans_eq (by ring)
  have hbd := (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans (hmono.trans_eq (by
    rw [intervalIntegral.integral_const_mul, integral_sub_rpow_mul_rpow_gen hγ hp.le zero_le_one,
      Real.one_rpow, mul_one]))
  rw [hdiff_eq, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hh0 _)]
  calc h ^ (-γ) * |∫ σ in (0 : ℝ)..1, K h (h * σ) * σ ^ ((γ + 1) / m) * (v (h * σ) - v h)|
      ≤ h ^ (-γ) * (K_plus * h ^ γ * δ_osc * ProbabilityTheory.beta (γ + 1) ((γ + 1) / m + 1)) :=
        mul_le_mul_of_nonneg_left hbd (Real.rpow_nonneg hh0.le _)
    _ = (h ^ (-γ) * h ^ γ) *
          (K_plus * ProbabilityTheory.beta (γ + 1) ((γ + 1) / m + 1) * δ_osc) := by ring
    _ = K_plus * ProbabilityTheory.beta (γ + 1) ((γ + 1) / m + 1) * δ_osc := by
        rw [← Real.rpow_add hh0, neg_add_cancel, Real.rpow_zero, one_mul]

/-- Limit formula $v(0) = \lim_{h \to 0^+} \left(h^{-\gamma} \int_0^1 K(h, h\sigma)\,
\sigma^{(\gamma+1)/m}\,\mathrm{d}\sigma\right)^{1/m}$ for every
continuous nonnegative solution $v$ of the peeled Volterra equation on $[0, 1]$ with $v(0) > 0$. -/
theorem tendsto_initialStepZero_of_continuousOn {K : ℝ → ℝ → ℝ} {v : ℝ → ℝ}
    {m γ K_plus : ℝ} (hm : 0 < m) (hγ : 0 ≤ γ) (hKp : 0 ≤ K_plus)
    (hK_cont : ContinuousOn (Function.uncurry K) (Icc 0 1 ×ˢ Icc 0 1))
    (hK_nonneg : ∀ z ∈ Icc 0 1, ∀ s ∈ Icc 0 z, 0 ≤ K z s)
    (hK_hi : ∀ z ∈ Icc 0 1, ∀ s ∈ Icc 0 z, K z s ≤ K_plus * (z - s) ^ γ)
    (hv : IsPeeledVolterraSolOn K m γ 1 v) (hv0 : 0 < v 0) :
    Tendsto (fun h : ℝ ↦
      (h ^ (-γ) * ∫ σ in (0 : ℝ)..1, K h (h * σ) * σ ^ ((γ + 1) / m)) ^ (1 / m))
      (𝓝[>] 0) (𝓝 (v 0)) := by
  let I : ℝ → ℝ := fun h ↦ h ^ (-γ) * ∫ σ in (0 : ℝ)..1, K h (h * σ) * σ ^ ((γ + 1) / m)
  have hv_cont0 : ContinuousWithinAt v (Icc 0 1) 0 := hv.continuousOn 0 ⟨le_rfl, zero_le_one⟩
  have hv_lim : Tendsto v (𝓝[>] 0) (𝓝 (v 0)) := hv_cont0.tendsto.mono_left
    (nhdsWithin_le_iff.mpr <| by
      filter_upwards [inter_mem_nhdsWithin (Ioi 0) (Iio_mem_nhds one_pos)] with h hh
      exact ⟨hh.1.le, hh.2.le⟩)
  have hI_diff : Tendsto (fun h : ℝ ↦ v h ^ (m + 1) - v h * I h) (𝓝[>] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    let C := K_plus * ProbabilityTheory.beta (γ + 1) ((γ + 1) / m + 1) + 1
    have hC_pos : 0 < C := by
      dsimp [C]; linarith [mul_nonneg hKp (ProbabilityTheory.beta_pos (by linarith : 0 < γ + 1)
        (by positivity : 0 < (γ + 1) / m + 1)).le]
    obtain ⟨δ, hδ, hv_δ⟩ := Metric.continuousWithinAt_iff.mp hv_cont0 (ε / (2 * C)) (by positivity)
    have hfilt : ∀ᶠ h : ℝ in 𝓝[>] 0, h ∈ Ioo (0 : ℝ) (min δ 1) :=
      eventually_nhdsWithin_iff.mpr (by
        filter_upwards [Iio_mem_nhds (lt_min hδ one_pos)] with h hh1 hh0
        exact ⟨hh0, hh1⟩)
    filter_upwards [hfilt] with h hh_ioo
    have hh0 : 0 < h := hh_ioo.1
    have hh1 : h ≤ 1 := (hh_ioo.2.trans_le (min_le_right _ _)).le
    have hosc : ∀ σ ∈ Icc (0 : ℝ) 1, |v (h * σ) - v h| ≤ ε / C := fun σ hσ ↦ by
      have hmem : h * σ ∈ Icc (0 : ℝ) 1 :=
        ⟨mul_nonneg hh0.le hσ.1, (mul_le_of_le_one_right hh0.le hσ.2).trans hh1⟩
      have h1 : |v (h * σ) - v 0| < ε / (2 * C) := by
        simpa only [Real.dist_eq] using hv_δ hmem (by
          rw [Real.dist_eq, sub_zero, abs_of_nonneg hmem.1]
          exact (mul_le_of_le_one_right hh0.le hσ.2).trans_lt (hh_ioo.2.trans_le (min_le_left _ _)))
      have h2 : |v h - v 0| < ε / (2 * C) := by
        simpa only [Real.dist_eq] using hv_δ ⟨hh0.le, hh1⟩ (by
          rw [Real.dist_eq, sub_zero, abs_of_pos hh0]; exact hh_ioo.2.trans_le (min_le_left _ _))
      have h3 : |v (h * σ) - v h| ≤ |v (h * σ) - v 0| + |v h - v 0| := by
        simpa [abs_sub_comm] using abs_sub_le (v (h * σ)) (v 0) (v h)
      have h4 : ε / (2 * C) + ε / (2 * C) = ε / C := by field_simp; ring
      linarith
    rw [Real.dist_eq, sub_zero]
    exact (initialStepZero_diff_bound hm hγ hKp hh0 hh1 hK_cont hK_nonneg hK_hi hv hosc).trans_lt
      ((mul_lt_mul_of_pos_right (by dsimp [C]; linarith) (by positivity)).trans_eq
        (mul_div_cancel₀ _ hC_pos.ne'))
  have hvm_I : Tendsto (fun h : ℝ ↦ v h ^ m - I h) (𝓝[>] 0) (𝓝 0) := by
    have hdiv : Tendsto (fun h ↦ (v h ^ (m + 1) - v h * I h) / v h) (𝓝[>] 0) (𝓝 (0 / v 0)) :=
      hI_diff.div hv_lim hv0.ne'
    rw [zero_div] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [hv_lim (Ioi_mem_nhds (half_lt_self hv0))] with h hh_pos
    have hh_pos' : 0 < v h := (half_pos hv0).trans hh_pos
    rw [Real.rpow_add hh_pos', Real.rpow_one]; field_simp [hh_pos'.ne']
  have hI_lim : Tendsto I (𝓝[>] 0) (𝓝 (v 0 ^ m)) := by
    simpa only [sub_zero] using (((Real.continuous_rpow_const hm.le).continuousAt.tendsto).comp
      hv_lim |>.sub hvm_I).congr (fun h ↦ sub_sub_cancel (v h ^ m) (I h))
  have hpow_lim :=
    ((Real.continuous_rpow_const (by positivity : 0 ≤ 1 / m)).continuousAt.tendsto).comp hI_lim
  rwa [← Real.rpow_mul hv0.le, mul_one_div_cancel hm.ne', Real.rpow_one] at hpow_lim

/-- Predicate characterizing the implicit second starting value $v_1 > 0$ solving the nonlinear
trapezoidal step-1 equation $h^{(m+1)(\gamma+1)/m} v_1^{m+1} - b_1 v_1 - b_0 v_0 = 0$. -/
def IsInitialStepOne (K : ℝ → ℝ → ℝ) (m γ h v₀ v₁ : ℝ) : Prop :=
  0 < v₁ ∧ h ^ ((m + 1) * ((γ + 1) / m)) * v₁ ^ (m + 1) -
    (∫ s in (0 : ℝ)..h, K h s * s ^ ((γ + 1) / m) * (s / h)) * v₁ -
    (∫ s in (0 : ℝ)..h, K h s * s ^ ((γ + 1) / m) * (1 - s / h)) * v₀ = 0

/-- Definitional unfolding of `IsInitialStepOne`. -/
lemma isInitialStepOne_def (K : ℝ → ℝ → ℝ) (m γ h v₀ v₁ : ℝ) :
    IsInitialStepOne K m γ h v₀ v₁ = (0 < v₁ ∧ h ^ ((m + 1) * ((γ + 1) / m)) * v₁ ^ (m + 1) -
      (∫ s in (0 : ℝ)..h, K h s * s ^ ((γ + 1) / m) * (s / h)) * v₁ -
      (∫ s in (0 : ℝ)..h, K h s * s ^ ((γ + 1) / m) * (1 - s / h)) * v₀ = 0) := rfl

@[simp, grind =] theorem isInitialStepOne_iff {K : ℝ → ℝ → ℝ} {m γ h v₀ v₁ : ℝ} :
    IsInitialStepOne K m γ h v₀ v₁ ↔ 0 < v₁ ∧ h ^ ((m + 1) * ((γ + 1) / m)) * v₁ ^ (m + 1) -
      (∫ s in (0 : ℝ)..h, K h s * s ^ ((γ + 1) / m) * (s / h)) * v₁ -
      (∫ s in (0 : ℝ)..h, K h s * s ^ ((γ + 1) / m) * (1 - s / h)) * v₀ = 0 := Iff.rfl

private lemma initialStepOne_coeff_pos {K : ℝ → ℝ → ℝ} {m γ K_minus h : ℝ}
    (hm : 0 < m) (hγ : 0 ≤ γ) (hKm : 0 < K_minus) (hh0 : 0 < h) (hh1 : h ≤ 1)
    (hK_cont : ContinuousOn (Function.uncurry K) (Icc 0 1 ×ˢ Icc 0 1))
    (hK_lo : ∀ z ∈ Icc 0 1, ∀ s ∈ Icc 0 z, K_minus * (z - s) ^ γ ≤ K z s) :
    0 < (∫ s in (0 : ℝ)..h, K h s * s ^ ((γ + 1) / m) * (s / h)) ∧
      0 < (∫ s in (0 : ℝ)..h, K h s * s ^ ((γ + 1) / m) * (1 - s / h)) := by
  have hp : 0 ≤ (γ + 1) / m := by positivity
  have hh_mem : h ∈ Icc (0 : ℝ) 1 := ⟨hh0.le, hh1⟩
  have hKh_cont : ContinuousOn (K h) (Icc 0 h) :=
    (hK_cont.comp (continuousOn_const.prodMk continuousOn_id)
      fun s hs ↦ ⟨hh_mem, hs⟩).mono (Icc_subset_Icc_right hh1)
  have hpow_cont : ContinuousOn (fun s : ℝ ↦ s ^ ((γ + 1) / m)) (Icc 0 h) :=
    (Real.continuous_rpow_const hp).continuousOn
  have hK_mid : 0 < K h (h / 2) :=
    lt_of_lt_of_le (mul_pos hKm (Real.rpow_pos_of_pos (by linarith) _))
      (hK_lo h hh_mem (h / 2) ⟨by linarith, by linarith⟩)
  have hK_nn : ∀ s ∈ Icc 0 h, 0 ≤ K h s := fun s hs ↦
    (mul_nonneg hKm.le (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _)).trans (hK_lo h hh_mem s hs)
  have hpow_mid : 0 < (h / 2) ^ ((γ + 1) / m) := Real.rpow_pos_of_pos (by linarith) _
  have hhalf : 0 < 1 - (h / 2) / h := by
    have hdiv : (h / 2) / h = 1 / 2 := by field_simp [hh0.ne']
    linarith
  exact ⟨intervalIntegral.integral_pos hh0
      ((hKh_cont.mul hpow_cont).mul (continuousOn_id.div_const h))
      (fun s hs ↦ mul_nonneg (mul_nonneg (hK_nn s ⟨hs.1.le, hs.2⟩) (Real.rpow_nonneg hs.1.le _))
        (div_nonneg hs.1.le hh0.le)) ⟨h / 2, ⟨by linarith, by linarith⟩, by positivity⟩,
    intervalIntegral.integral_pos hh0
      ((hKh_cont.mul hpow_cont).mul (continuousOn_const.sub (continuousOn_id.div_const h)))
      (fun s hs ↦ mul_nonneg (mul_nonneg (hK_nn s ⟨hs.1.le, hs.2⟩) (Real.rpow_nonneg hs.1.le _))
        (sub_nonneg.mpr ((div_le_one hh0).mpr hs.2)))
      ⟨h / 2, ⟨by linarith, by linarith⟩, by positivity⟩⟩

private lemma initialStepOne_root_unique {a b c m x y : ℝ}
    (hm : 0 < m) (ha : 0 < a) (hc : 0 < c) (hx : 0 < x) (hxy : x < y)
    (hfx : a * x ^ (m + 1) - b * x - c = 0) (hfy : a * y ^ (m + 1) - b * y - c = 0) : False := by
  let f : ℝ → ℝ := fun t ↦ a * t ^ (m + 1) - b * t - c
  have hf_cont : ContinuousOn f (Icc x y) :=
    ((continuous_const.mul (Real.continuous_rpow_const (by linarith : 0 ≤ m + 1))).sub
      (continuous_const.mul continuous_id)).sub continuous_const |>.continuousOn
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f _ hxy hf_cont fun t ht ↦
    (((Real.hasDerivAt_rpow_const (p := m + 1) (Or.inl (hx.trans ht.1).ne')).const_mul a).sub
      ((hasDerivAt_id t).const_mul b) |>.sub_const c).congr_deriv
      (by rw [show m + 1 - 1 = m by ring])
  rw [show (f y - f x) / (y - x) = 0 by rw [show f y = 0 from hfy, show f x = 0 from hfx]; simp]
    at hslope
  have hxm : b < a * x ^ m := by
    have h1 : b * x < x * (a * x ^ m) :=
      (by linarith : b * x < a * x ^ (m + 1)).trans_eq
        (by rw [Real.rpow_add hx, Real.rpow_one]; ring)
    nlinarith
  have hξm : a * x ^ m < a * ξ ^ m := mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hx.le hξ.1 hm) ha
  have hpos : 0 < a * m * ξ ^ m := mul_pos (mul_pos ha hm) (Real.rpow_pos_of_pos (hx.trans hξ.1) _)
  linarith [show a * (m + 1) * ξ ^ m - b = a * m * ξ ^ m + (a * ξ ^ m - b) by ring]

/-- Existence and uniqueness of the positive second initial step $v_1 > 0$ solving
`IsInitialStepOne`. -/
theorem existsUnique_isInitialStepOne {K : ℝ → ℝ → ℝ} {m γ K_minus h v₀ : ℝ}
    (hm : 0 < m) (hγ : 0 ≤ γ) (hKm : 0 < K_minus) (hh0 : 0 < h) (hh1 : h ≤ 1) (hv0 : 0 < v₀)
    (hK_cont : ContinuousOn (Function.uncurry K) (Icc 0 1 ×ˢ Icc 0 1))
    (hK_lo : ∀ z ∈ Icc 0 1, ∀ s ∈ Icc 0 z, K_minus * (z - s) ^ γ ≤ K z s) :
    ∃! v₁ : ℝ, IsInitialStepOne K m γ h v₀ v₁ := by
  let a := h ^ ((m + 1) * ((γ + 1) / m))
  let b := ∫ s in (0 : ℝ)..h, K h s * s ^ ((γ + 1) / m) * (s / h)
  let c := (∫ s in (0 : ℝ)..h, K h s * s ^ ((γ + 1) / m) * (1 - s / h)) * v₀
  have ha : 0 < a := Real.rpow_pos_of_pos hh0 _
  have hc : 0 < c := mul_pos (initialStepOne_coeff_pos hm hγ hKm hh0 hh1 hK_cont hK_lo).2 hv0
  let f : ℝ → ℝ := fun x ↦ a * x ^ (m + 1) - b * x - c
  have hf_cont : ContinuousOn f (Ici 0) :=
    ((continuous_const.mul (Real.continuous_rpow_const (by linarith : 0 ≤ m + 1))).sub
      (continuous_const.mul continuous_id)).sub continuous_const |>.continuousOn
  have hf0 : f 0 = -c := by simp [f, Real.zero_rpow (by linarith : m + 1 ≠ 0)]
  have hf_tend : Tendsto f atTop atTop := by
    have h1 : Tendsto (fun x : ℝ ↦ x * (a * x ^ m + (-b)) + (-c)) atTop atTop :=
      (tendsto_id.atTop_mul_atTop₀
        (((tendsto_rpow_atTop hm).const_mul_atTop ha).atTop_add tendsto_const_nhds)).atTop_add
        tendsto_const_nhds
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    dsimp only [f]; rw [Real.rpow_add hx, Real.rpow_one]; ring
  obtain ⟨R, _, hRf⟩ := ((tendsto_atTop.mp hf_tend (1 : ℝ)).and
    (eventually_ge_atTop (1 : ℝ))).exists
  obtain ⟨v₁, hv₁_mem, hv₁_eq⟩ := intermediate_value_Icc (by linarith : (0 : ℝ) ≤ R)
    (hf_cont.mono Icc_subset_Ici_self) (⟨by linarith, by linarith⟩ : (0 : ℝ) ∈ Icc (f 0) (f R))
  have hv₁_pos : 0 < v₁ := lt_of_le_of_ne hv₁_mem.1 fun h0 ↦ by rw [← h0, hf0] at hv₁_eq; linarith
  refine ⟨v₁, ⟨hv₁_pos, hv₁_eq⟩, fun w hw ↦ ?_⟩
  rcases lt_trichotomy w v₁ with hlt | rfl | hgt
  · exact absurd (initialStepOne_root_unique hm ha hc hw.1 hlt hw.2 hv₁_eq) id
  · rfl
  · exact absurd (initialStepOne_root_unique hm ha hc hv₁_pos hgt hv₁_eq hw.2) id

/-- Lower bound `V_minus ^ (1 / m) ≤ v₁` for the solution `v₁` of `IsInitialStepOne` whenever
`V_minus ≤ v₀ ^ m` and `V_minus ≤ powerVolterraBetaConst K_minus γ m`. -/
theorem isInitialStepOne_ge_min {K : ℝ → ℝ → ℝ} {m γ K_minus h v₀ v₁ V_minus : ℝ}
    (hm : 0 < m) (hγ : 0 ≤ γ) (hKm : 0 < K_minus) (hh0 : 0 < h) (hh1 : h ≤ 1) (hv0 : 0 < v₀)
    (hK_cont : ContinuousOn (Function.uncurry K) (Icc 0 1 ×ˢ Icc 0 1))
    (hK_lo : ∀ z ∈ Icc 0 1, ∀ s ∈ Icc 0 z, K_minus * (z - s) ^ γ ≤ K z s)
    (hstep : IsInitialStepOne K m γ h v₀ v₁) (hVm_pos : 0 < V_minus)
    (hVm_v0 : V_minus ≤ v₀ ^ m) (hVm_beta : V_minus ≤ powerVolterraBetaConst K_minus γ m) :
    V_minus ^ (1 / m) ≤ v₁ := by
  have hp : 0 ≤ (γ + 1) / m := by positivity
  have hh_mem : h ∈ Icc (0 : ℝ) 1 := ⟨hh0.le, hh1⟩
  let c := V_minus ^ (1 / m)
  have hc_pow : c ^ m = V_minus := by
    dsimp [c]; rw [← Real.rpow_mul hVm_pos.le, one_div_mul_cancel hm.ne', Real.rpow_one]
  have hcv0 : c ≤ v₀ := by
    have hle := Real.rpow_le_rpow hVm_pos.le hVm_v0 (by positivity : 0 ≤ 1 / m)
    rwa [← Real.rpow_mul hv0.le, mul_one_div_cancel hm.ne', Real.rpow_one] at hle
  have hKh_cont : ContinuousOn (K h) (uIcc 0 h) := by
    rw [uIcc_of_le hh0.le]
    exact (hK_cont.comp (continuousOn_const.prodMk continuousOn_id)
      fun s hs ↦ ⟨hh_mem, hs⟩).mono (Icc_subset_Icc_right hh1)
  have hpow_cont : ContinuousOn (fun s : ℝ ↦ s ^ ((γ + 1) / m)) (uIcc 0 h) :=
    (Real.continuous_rpow_const hp).continuousOn
  have hi1 : IntervalIntegrable (fun s ↦ K h s * s ^ ((γ + 1) / m) * (s / h)) volume 0 h :=
    ((hKh_cont.mul hpow_cont).mul (continuousOn_id.div_const h)).intervalIntegrable
  have hi0 : IntervalIntegrable (fun s ↦ K h s * s ^ ((γ + 1) / m) * (1 - s / h)) volume 0 h :=
    ((hKh_cont.mul hpow_cont).mul
      (continuousOn_const.sub (continuousOn_id.div_const h))).intervalIntegrable
  have hsum_int : (∫ s in (0 : ℝ)..h, K h s * s ^ ((γ + 1) / m) * (s / h)) +
        (∫ s in (0 : ℝ)..h, K h s * s ^ ((γ + 1) / m) * (1 - s / h)) =
      ∫ s in (0 : ℝ)..h, K h s * s ^ ((γ + 1) / m) := by
    rw [← intervalIntegral.integral_add hi1 hi0]
    exact intervalIntegral.integral_congr fun s _ ↦ by ring
  have hsum_ge : powerVolterraBetaConst K_minus γ m * h ^ ((m + 1) * ((γ + 1) / m)) ≤
      ∫ s in (0 : ℝ)..h, K h s * s ^ ((γ + 1) / m) := by
    have hmono := intervalIntegral.integral_mono_on hh0.le
      ((intervalIntegrable_sub_rpow_mul_rpow_local' hγ hp (z := h) 0 h).const_mul K_minus)
      (hKh_cont.mul hpow_cont).intervalIntegrable fun s hs ↦ by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hK_lo h hh_mem s hs) (Real.rpow_nonneg hs.1 _)
    rw [intervalIntegral.integral_const_mul,
      integral_sub_rpow_mul_rpow_eq_beta hm hγ hh0.le] at hmono
    refine hmono.trans_eq' ?_; rw [powerVolterraBetaConst_def]; ring
  by_contra hlt; have hv1_lt : v₁ < c := lt_of_not_ge hlt
  have hv1_m : v₁ ^ m < V_minus := by rw [← hc_pow]; exact Real.rpow_lt_rpow hstep.1.le hv1_lt hm
  have hlhs_lt : h ^ ((m + 1) * ((γ + 1) / m)) * v₁ ^ (m + 1) <
      h ^ ((m + 1) * ((γ + 1) / m)) * V_minus * v₁ := by
    rw [Real.rpow_add hstep.1, Real.rpow_one]
    nlinarith [mul_pos (Real.rpow_pos_of_pos hh0 ((m + 1) * ((γ + 1) / m))) hstep.1]
  have hb0_nn : 0 ≤ ∫ s in (0 : ℝ)..h, K h s * s ^ ((γ + 1) / m) * (1 - s / h) :=
    intervalIntegral.integral_nonneg hh0.le fun s hs ↦ mul_nonneg (mul_nonneg
      ((mul_nonneg hKm.le (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _)).trans
        (hK_lo h hh_mem s hs)) (Real.rpow_nonneg hs.1 _))
      (sub_nonneg.mpr ((div_le_one hh0).mpr hs.2))
  have hrhs_ge : h ^ ((m + 1) * ((γ + 1) / m)) * V_minus * v₁ ≤
      (∫ s in (0 : ℝ)..h, K h s * s ^ ((γ + 1) / m) * (s / h)) * v₁ +
        (∫ s in (0 : ℝ)..h, K h s * s ^ ((γ + 1) / m) * (1 - s / h)) * v₀ :=
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hVm_beta (Real.rpow_nonneg hh0.le _))
      hstep.1.le).trans_eq' (by ring)).trans ((mul_le_mul_of_nonneg_right hsum_ge
        hstep.1.le).trans (by rw [← hsum_int, add_mul]; gcongr; exact hv1_lt.le.trans hcv0))
  linarith [hstep.2]

/-- Power-law Lipschitz lower bound: if $m > 0$, $V_- > 0$, and $V_-^{1/m} \le x, y$, then
$(m + 1) V_- |x - y| \le |x^{m + 1} - y^{m + 1}|$. -/
theorem rpow_sub_rpow_ge_mul_abs {m V_minus x y : ℝ}
    (hm : 0 < m) (hVm : 0 < V_minus) (hx : V_minus ^ (1 / m) ≤ x) (hy : V_minus ^ (1 / m) ≤ y) :
    (m + 1) * V_minus * |x - y| ≤ |x ^ (m + 1) - y ^ (m + 1)| := by
  let c := V_minus ^ (1 / m); have hc_pos : 0 < c := Real.rpow_pos_of_pos hVm _
  have hc_pow : c ^ m = V_minus := by
    dsimp [c]; rw [← Real.rpow_mul hVm.le, one_div_mul_cancel hm.ne', Real.rpow_one]
  have hmono_diff : ∀ {u w : ℝ}, c ≤ u → u < w →
      (m + 1) * V_minus * (w - u) ≤ w ^ (m + 1) - u ^ (m + 1) := fun {u w} hcu huw ↦ by
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ ↦ s ^ (m + 1)) _ huw
      (Real.continuous_rpow_const (by linarith : 0 ≤ m + 1)).continuousOn fun t ht ↦ by
        simpa [add_sub_cancel_right] using Real.hasDerivAt_rpow_const (p := m + 1)
          (Or.inl (hc_pos.trans_le (hcu.trans ht.1.le)).ne')
    have hξ_ge : V_minus ≤ ξ ^ m := by
      rw [← hc_pow]; exact Real.rpow_le_rpow hc_pos.le (hcu.trans hξ.1.le) hm.le
    rw [show w ^ (m + 1) - u ^ (m + 1) = (m + 1) * ξ ^ m * (w - u) by
      rw [hslope, div_mul_cancel₀ _ (sub_pos.mpr huw).ne']]
    gcongr
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · rw [abs_of_neg (sub_neg.mpr hlt), abs_of_neg (sub_neg.mpr (Real.rpow_lt_rpow
      (hc_pos.le.trans hx) hlt (by linarith : 0 < m + 1)))]
    simpa only [neg_sub] using hmono_diff hx hlt
  · simp
  · rw [abs_of_pos (sub_pos.mpr hgt), abs_of_pos (sub_pos.mpr (Real.rpow_lt_rpow
      (hc_pos.le.trans hy) hgt (by linarith : 0 < m + 1)))]
    exact hmono_diff hy hgt

private lemma initialStepOne_coeff_le {K : ℝ → ℝ → ℝ} {m γ K_plus h a b : ℝ} {φ : ℝ → ℝ}
    (hm : 0 < m) (hγ : 0 ≤ γ) (hKp : 0 ≤ K_plus) (hh0 : 0 < h) (hh1 : h ≤ 1)
    (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) (hab : a + b = γ + (γ + 1) / m + 3)
    (hK_cont : ContinuousOn (Function.uncurry K) (Icc 0 1 ×ˢ Icc 0 1))
    (hK_hi : ∀ z ∈ Icc 0 1, ∀ s ∈ Icc 0 z, K z s ≤ K_plus * (z - s) ^ γ)
    (hφ_cont : ContinuousOn φ (uIcc 0 h))
    (hφ_bound : ∀ s ∈ Icc 0 h, 0 ≤ φ s ∧
      (h - s) ^ γ * s ^ ((γ + 1) / m) * φ s ≤ h⁻¹ * ((h - s) ^ (a - 1) * s ^ (b - 1))) :
    h ^ (-((m + 1) * ((γ + 1) / m))) * (∫ s in (0 : ℝ)..h, K h s * s ^ ((γ + 1) / m) * φ s) ≤
      K_plus * ProbabilityTheory.beta a b := by
  have hp : 0 ≤ (γ + 1) / m := by positivity
  have hh_mem : h ∈ Icc (0 : ℝ) 1 := ⟨hh0.le, hh1⟩
  have hKh_cont : ContinuousOn (K h) (uIcc 0 h) := by
    rw [uIcc_of_le hh0.le]
    exact (hK_cont.comp (continuousOn_const.prodMk continuousOn_id)
      fun s hs ↦ ⟨hh_mem, hs⟩).mono (Icc_subset_Icc_right hh1)
  have hmono := intervalIntegral.integral_mono_on hh0.le
    ((hKh_cont.mul (Real.continuous_rpow_const hp).continuousOn).mul hφ_cont).intervalIntegrable
    ((intervalIntegrable_sub_rpow_mul_rpow_local'
      (γ := a - 1) (p := b - 1) (z := h) (by linarith) (by linarith) 0 h).const_mul (K_plus * h⁻¹))
    fun s hs ↦ by
      have h1 : K h s * s ^ ((γ + 1) / m) * φ s ≤
          K_plus * ((h - s) ^ γ * s ^ ((γ + 1) / m) * φ s) :=
        ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hK_hi h hh_mem s hs)
          (Real.rpow_nonneg hs.1 ((γ + 1) / m))) (hφ_bound s hs).1).trans_eq (by ring))
      have h2 : K_plus * ((h - s) ^ γ * s ^ ((γ + 1) / m) * φ s) ≤
          K_plus * (h⁻¹ * ((h - s) ^ (a - 1) * s ^ (b - 1))) :=
        mul_le_mul_of_nonneg_left (hφ_bound s hs).2 hKp
      exact (h1.trans h2).trans_eq (by ring)
  rw [intervalIntegral.integral_const_mul,
    integral_sub_rpow_mul_rpow_gen (γ := a - 1) (q := b - 1) (by linarith) (by linarith) hh0.le,
    show a - 1 + 1 = a by ring, show b - 1 + 1 = b by ring,
    show a - 1 + (b - 1) + 1 = γ + (γ + 1) / m + 2 by linarith] at hmono
  have hexp : h ^ (-((m + 1) * ((γ + 1) / m))) * (h⁻¹ * h ^ (γ + (γ + 1) / m + 2)) = 1 := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hh0, show -1 + (γ + (γ + 1) / m + 2) =
      (m + 1) * ((γ + 1) / m) by rw [← mul_peeledExp_eq' hm]; ring,
      ← Real.rpow_add hh0, neg_add_cancel, Real.rpow_zero]
  calc h ^ (-((m + 1) * ((γ + 1) / m))) * ∫ s in (0 : ℝ)..h, K h s * s ^ ((γ + 1) / m) * φ s
      ≤ h ^ (-((m + 1) * ((γ + 1) / m))) *
          (K_plus * h⁻¹ * (ProbabilityTheory.beta a b * h ^ (γ + (γ + 1) / m + 2))) :=
        mul_le_mul_of_nonneg_left hmono (Real.rpow_nonneg hh0.le _)
    _ = (h ^ (-((m + 1) * ((γ + 1) / m))) * (h⁻¹ * h ^ (γ + (γ + 1) / m + 2))) *
          (K_plus * ProbabilityTheory.beta a b) := by ring
    _ = K_plus * ProbabilityTheory.beta a b := by rw [hexp, one_mul]

/-- Error bound on `v h - v₁` for `IsInitialStepOne`:
$((m + 1) V_- - K_+ / 2) |v(h) - v_1| \le K_+ M_2 \beta(\gamma + 1, (\gamma + 1)/m) h^2 +
K_+ \beta(\gamma + 2, (\gamma + 1)/m + 1) |v(0) - v_0|$. -/
theorem isInitialStepOne_error_le {K : ℝ → ℝ → ℝ} {v v' v'' : ℝ → ℝ}
    {m γ K_plus M₂ h v₀ v₁ V_minus : ℝ}
    (hm : 0 < m) (hγ : 0 ≤ γ) (hh0 : 0 < h) (hh1 : h ≤ 1)
    (hK_cont : ContinuousOn (Function.uncurry K) (Icc 0 1 ×ˢ Icc 0 1))
    (hK_nonneg : ∀ z ∈ Icc 0 1, ∀ s ∈ Icc 0 z, 0 ≤ K z s)
    (hK_hi : ∀ z ∈ Icc 0 1, ∀ s ∈ Icc 0 z, K z s ≤ K_plus * (z - s) ^ γ)
    (hv : IsPeeledVolterraSolOn K m γ 1 v) (hv_deriv : ∀ s ∈ Ioo 0 h, HasDerivAt v (v' s) s)
    (hv'_deriv : ∀ s ∈ Ioo 0 h, HasDerivAt v' (v'' s) s) (hv''_le : ∀ s ∈ Ioo 0 h, |v'' s| ≤ M₂)
    (hstep : IsInitialStepOne K m γ h v₀ v₁) (hVm_pos : 0 < V_minus)
    (hvh : V_minus ^ (1 / m) ≤ v h) (hv1 : V_minus ^ (1 / m) ≤ v₁) :
    ((m + 1) * V_minus - K_plus / 2) * |v h - v₁| ≤
      K_plus * M₂ * ProbabilityTheory.beta (γ + 1) ((γ + 1) / m) * h ^ 2 +
        K_plus * ProbabilityTheory.beta (γ + 2) ((γ + 1) / m + 1) * |v 0 - v₀| := by
  have hp : 0 < (γ + 1) / m := by positivity
  have hKp := K_plus_nonneg_of_bounds' hK_nonneg hK_hi
  have hM₂ : 0 ≤ M₂ := (abs_nonneg _).trans (hv''_le (h / 2) ⟨by linarith, by linarith⟩)
  have hh_mem : h ∈ Icc (0 : ℝ) 1 := ⟨hh0.le, hh1⟩
  have hsub0h : Icc 0 h ⊆ Icc 0 1 := Icc_subset_Icc_right hh1
  let L₀ : ℝ → ℝ := fun s ↦ (1 - s / h) * v 0 + (s / h) * v h
  have hL₀_cont : Continuous L₀ := ((continuous_const.sub (continuous_id.div_const h)).mul
    continuous_const).add ((continuous_id.div_const h).mul continuous_const)
  have hKh_cont : ContinuousOn (K h) (uIcc 0 h) := by
    rw [uIcc_of_le hh0.le]
    exact (hK_cont.comp (continuousOn_const.prodMk continuousOn_id)
      fun s hs ↦ ⟨hh_mem, hs⟩).mono hsub0h
  have hpow_cont : ContinuousOn (fun s : ℝ ↦ s ^ ((γ + 1) / m)) (uIcc 0 h) :=
    (Real.continuous_rpow_const hp.le).continuousOn
  have hv_uicc : ContinuousOn v (uIcc 0 h) := by
    rw [uIcc_of_le hh0.le]; exact hv.continuousOn.mono hsub0h
  let b₁ := ∫ s in (0 : ℝ)..h, K h s * s ^ ((γ + 1) / m) * (s / h)
  let b₀ := ∫ s in (0 : ℝ)..h, K h s * s ^ ((γ + 1) / m) * (1 - s / h)
  let R := h ^ (-((m + 1) * ((γ + 1) / m))) *
    ∫ s in (0 : ℝ)..h, K h s * s ^ ((γ + 1) / m) * (v s - L₀ s)
  have hi_b0v : IntervalIntegrable (fun s ↦ K h s * s ^ ((γ + 1) / m) * (1 - s / h) * v 0)
      volume 0 h :=
    (((hKh_cont.mul hpow_cont).mul
      (continuousOn_const.sub (continuousOn_id.div_const h))).intervalIntegrable.mul_const _)
  have hi_b1v : IntervalIntegrable (fun s ↦ K h s * s ^ ((γ + 1) / m) * (s / h) * v h)
      volume 0 h :=
    (((hKh_cont.mul hpow_cont).mul (continuousOn_id.div_const h)).intervalIntegrable.mul_const _)
  have hL₀_int : ∫ s in (0 : ℝ)..h, K h s * s ^ ((γ + 1) / m) * L₀ s = b₁ * v h + b₀ * v 0 := by
    rw [show b₁ * v h + b₀ * v 0 = b₀ * v 0 + b₁ * v h by ring]; dsimp only [b₀, b₁]
    rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_mul_const,
      ← intervalIntegral.integral_add hi_b0v hi_b1v]
    exact intervalIntegral.integral_congr fun s _ ↦ by dsimp [L₀]; ring
  have hi_L : IntervalIntegrable (fun s ↦ K h s * s ^ ((γ + 1) / m) * L₀ s) volume 0 h :=
    ((hKh_cont.mul hpow_cont).mul hL₀_cont.continuousOn).intervalIntegrable
  have hi_err : IntervalIntegrable (fun s ↦ K h s * s ^ ((γ + 1) / m) * (v s - L₀ s))
      volume 0 h :=
    ((hKh_cont.mul hpow_cont).mul (hv_uicc.sub hL₀_cont.continuousOn)).intervalIntegrable
  have hvh_eq : v h ^ (m + 1) =
      h ^ (-((m + 1) * ((γ + 1) / m))) * (b₁ * v h + b₀ * v 0) + R := by
    rw [hv.integral_eq ⟨hh0, hh1⟩, show ∫ s in (0 : ℝ)..h, K h s * s ^ ((γ + 1) / m) * v s =
      (∫ s in (0 : ℝ)..h, K h s * s ^ ((γ + 1) / m) * L₀ s) +
        ∫ s in (0 : ℝ)..h, K h s * s ^ ((γ + 1) / m) * (v s - L₀ s) by
      rw [← intervalIntegral.integral_add hi_L hi_err]
      exact intervalIntegral.integral_congr fun s _ ↦ by ring, mul_add, hL₀_int]
  have hv1_eq : v₁ ^ (m + 1) = h ^ (-((m + 1) * ((γ + 1) / m))) * (b₁ * v₁ + b₀ * v₀) := by
    have h0 : h ^ ((m + 1) * ((γ + 1) / m)) * v₁ ^ (m + 1) = b₁ * v₁ + b₀ * v₀ := by
      linarith [hstep.2]
    calc v₁ ^ (m + 1) = 1 * v₁ ^ (m + 1) := (one_mul _).symm
      _ = (h ^ (-((m + 1) * ((γ + 1) / m))) * h ^ ((m + 1) * ((γ + 1) / m))) * v₁ ^ (m + 1) := by
          rw [← Real.rpow_add hh0, neg_add_cancel, Real.rpow_zero]
      _ = h ^ (-((m + 1) * ((γ + 1) / m))) * (b₁ * v₁ + b₀ * v₀) := by rw [mul_assoc, h0]
  have hR_le : |R| ≤ K_plus * M₂ * ProbabilityTheory.beta (γ + 1) ((γ + 1) / m) * h ^ 2 :=
    (peeledTruncation_scale_beta hm hγ hh0 (abs_integral_peeledKernel_mul_le hm hγ hh_mem le_rfl
      hh0.le le_rfl hK_cont hK_nonneg hK_hi
      (hv.continuousOn.mono hsub0h |>.sub hL₀_cont.continuousOn)
      (B := M₂ * h ^ 2) fun s hs ↦ by
        simpa [L₀, sub_zero] using abs_sub_linearInterp_le_sq (a := 0) (b := h) hh0
          (by linarith) (by linarith) hs (hv.continuousOn.mono hsub0h) hv_deriv hv'_deriv
          hv''_le)).trans ((mul_le_mul_of_nonneg_left (beta_add_one_right_le' (a := γ + 1)
      (b := (γ + 1) / m) (by linarith) hp) (mul_nonneg hKp (mul_nonneg hM₂ (sq_nonneg h)))).trans_eq
      (by ring))
  have hb1_nn : 0 ≤ b₁ := intervalIntegral.integral_nonneg hh0.le fun s hs ↦
    mul_nonneg (mul_nonneg (hK_nonneg h hh_mem s hs) (Real.rpow_nonneg hs.1 _))
      (div_nonneg hs.1 hh0.le)
  have hb0_nn : 0 ≤ b₀ := intervalIntegral.integral_nonneg hh0.le fun s hs ↦
    mul_nonneg (mul_nonneg (hK_nonneg h hh_mem s hs) (Real.rpow_nonneg hs.1 _))
      (sub_nonneg.mpr ((div_le_one hh0).mpr hs.2))
  have hb1_le : h ^ (-((m + 1) * ((γ + 1) / m))) * b₁ ≤ K_plus / 2 :=
    (initialStepOne_coeff_le hm hγ hKp hh0 hh1 (a := γ + 1) (b := (γ + 1) / m + 2)
      (by linarith) (by linarith) (by ring) hK_cont hK_hi (continuousOn_id.div_const h)
      fun s hs ↦ ⟨div_nonneg hs.1 hh0.le, by
        have hpow_eq : s ^ ((γ + 1) / m + 2 - 1) = s ^ ((γ + 1) / m) * s := by
          rcases eq_or_lt_of_le hs.1 with rfl | hs0
          · simp [Real.zero_rpow (by linarith [hp] : (γ + 1) / m + 2 - 1 ≠ 0)]
          · rw [show (γ + 1) / m + 2 - 1 = (γ + 1) / m + 1 by ring, Real.rpow_add hs0,
              Real.rpow_one]
        change (h - s) ^ γ * s ^ ((γ + 1) / m) * (s / h) ≤ _
        rw [show γ + 1 - 1 = γ by ring, hpow_eq]; apply le_of_eq; ring⟩).trans
      ((mul_le_mul_of_nonneg_left (beta_add_two_right_le_half hγ hp) hKp).trans_eq (by ring))
  have hb0_le : h ^ (-((m + 1) * ((γ + 1) / m))) * b₀ ≤
      K_plus * ProbabilityTheory.beta (γ + 2) ((γ + 1) / m + 1) :=
    initialStepOne_coeff_le hm hγ hKp hh0 hh1 (a := γ + 2) (b := (γ + 1) / m + 1)
      (by linarith) (by linarith) (by ring) hK_cont hK_hi
      (continuousOn_const.sub (continuousOn_id.div_const h)) fun s hs ↦
      ⟨sub_nonneg.mpr ((div_le_one hh0).mpr hs.2), by
        have hpow_eq : (h - s) ^ (γ + 2 - 1) = (h - s) ^ γ * (h - s) := by
          rcases eq_or_lt_of_le hs.2 with rfl | hsh
          · simp [Real.zero_rpow (by linarith : γ + 2 - 1 ≠ 0)]
          · rw [show γ + 2 - 1 = γ + 1 by ring, Real.rpow_add (sub_pos.mpr hsh), Real.rpow_one]
        change (h - s) ^ γ * s ^ ((γ + 1) / m) * (1 - s / h) ≤ _
        rw [show (γ + 1) / m + 1 - 1 = (γ + 1) / m by ring, hpow_eq]
        apply le_of_eq; field_simp [hh0.ne']⟩
  have h_lin : |h ^ (-((m + 1) * ((γ + 1) / m))) * (b₁ * (v h - v₁) + b₀ * (v 0 - v₀))| ≤
      (K_plus / 2) * |v h - v₁| +
        K_plus * ProbabilityTheory.beta (γ + 2) ((γ + 1) / m + 1) * |v 0 - v₀| := by
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hh0.le _)]
    exact ((mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (by
      rw [abs_mul, abs_mul, abs_of_nonneg hb1_nn, abs_of_nonneg hb0_nn]))
      (Real.rpow_nonneg hh0.le _)).trans_eq (by ring)).trans (add_le_add
        (mul_le_mul_of_nonneg_right hb1_le (abs_nonneg _))
        (mul_le_mul_of_nonneg_right hb0_le (abs_nonneg _)))
  have hdiff_pow : v h ^ (m + 1) - v₁ ^ (m + 1) =
      h ^ (-((m + 1) * ((γ + 1) / m))) * (b₁ * (v h - v₁) + b₀ * (v 0 - v₀)) + R := by
    rw [hvh_eq, hv1_eq]; ring
  have h_upper :=
    (congrArg abs hdiff_pow).trans_le ((abs_add_le _ _).trans (add_le_add h_lin hR_le))
  linarith [rpow_sub_rpow_ge_mul_abs hm hVm_pos hvh hv1, h_upper]

/-- Divided form of `isInitialStepOne_error_le` under the positivity condition
$K_+ / 2 < (m + 1) V_-$. -/
theorem isInitialStepOne_error_div_le {K : ℝ → ℝ → ℝ} {v v' v'' : ℝ → ℝ}
    {m γ K_plus M₂ h v₀ v₁ V_minus : ℝ}
    (hm : 0 < m) (hγ : 0 ≤ γ) (hh0 : 0 < h) (hh1 : h ≤ 1)
    (hK_cont : ContinuousOn (Function.uncurry K) (Icc 0 1 ×ˢ Icc 0 1))
    (hK_nonneg : ∀ z ∈ Icc 0 1, ∀ s ∈ Icc 0 z, 0 ≤ K z s)
    (hK_hi : ∀ z ∈ Icc 0 1, ∀ s ∈ Icc 0 z, K z s ≤ K_plus * (z - s) ^ γ)
    (hv : IsPeeledVolterraSolOn K m γ 1 v)
    (hv_deriv : ∀ s ∈ Ioo 0 h, HasDerivAt v (v' s) s)
    (hv'_deriv : ∀ s ∈ Ioo 0 h, HasDerivAt v' (v'' s) s) (hv''_le : ∀ s ∈ Ioo 0 h, |v'' s| ≤ M₂)
    (hstep : IsInitialStepOne K m γ h v₀ v₁) (hVm_pos : 0 < V_minus)
    (hvh : V_minus ^ (1 / m) ≤ v h) (hv1 : V_minus ^ (1 / m) ≤ v₁)
    (h_stab : K_plus / 2 < (m + 1) * V_minus) :
    |v h - v₁| ≤ (K_plus * M₂ * ProbabilityTheory.beta (γ + 1) ((γ + 1) / m) * h ^ 2 +
        K_plus * ProbabilityTheory.beta (γ + 2) ((γ + 1) / m + 1) * |v 0 - v₀|) /
        ((m + 1) * V_minus - K_plus / 2) := by
  have hmul := isInitialStepOne_error_le hm hγ hh0 hh1 hK_cont hK_nonneg hK_hi hv hv_deriv
    hv'_deriv hv''_le hstep hVm_pos hvh hv1
  rw [mul_comm] at hmul; exact (le_div_iff₀ (sub_pos.mpr h_stab)).mpr hmul

/-! ### Exact Starting Steps and Full-Grid Reproduction on Constant-Benchmark Kernels -/

/-- For the benchmark kernel $K(z, s) = K_+ (z - s)^\gamma$ ($\gamma \ge 0$, $m > 0$),
the starting-value integral equals the exact constant solution
$c = (K_+ \beta(\gamma + 1, (\gamma + 1)/m + 1))^{1/m}$ identically for every $h > 0$. -/
theorem initialStepZero_const_kernel {K_plus γ m h : ℝ}
    (hγ : 0 ≤ γ) (hm : 0 < m) (hh0 : 0 < h) :
    (h ^ (-γ) * ∫ σ in (0 : ℝ)..1, (K_plus * (h - h * σ) ^ γ) * σ ^ ((γ + 1) / m)) ^ (1 / m) =
      (powerVolterraBetaConst K_plus γ m) ^ (1 / m) := by
  have hcongr : ∫ σ in (0 : ℝ)..1, (K_plus * (h - h * σ) ^ γ) * σ ^ ((γ + 1) / m) =
      (K_plus * h ^ γ) * ∫ σ in (0 : ℝ)..1, (1 - σ) ^ γ * σ ^ ((γ + 1) / m) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun σ hσ ↦ ?_
    rw [uIcc_of_le zero_le_one] at hσ
    rw [show h - h * σ = h * (1 - σ) by ring, Real.mul_rpow hh0.le (sub_nonneg.mpr hσ.2)]
    ring
  rw [hcongr, integral_sub_rpow_mul_rpow_gen hγ (by positivity) zero_le_one, Real.one_rpow, mul_one,
    show h ^ (-γ) * ((K_plus * h ^ γ) * ProbabilityTheory.beta (γ + 1) ((γ + 1) / m + 1)) =
      (h ^ (-γ) * h ^ γ) * powerVolterraBetaConst K_plus γ m by
      rw [powerVolterraBetaConst_def]; ring,
    ← Real.rpow_add hh0, neg_add_cancel, Real.rpow_zero, one_mul]

/-- For $K(z, s) = K_+ (z - s)^\gamma$ ($K_+ > 0$, $\gamma \ge 0$, $m > 0$) and $v_0 = c :=
(K_+ \beta(\gamma + 1, (\gamma + 1)/m + 1))^{1/m}$, the unique solution of `IsInitialStepOne`
is $v_1 = c$. -/
theorem isInitialStepOne_const_kernel {K_plus γ m h : ℝ}
    (hKp : 0 < K_plus) (hγ : 0 ≤ γ) (hm : 0 < m) (hh0 : 0 < h) :
    let c := (powerVolterraBetaConst K_plus γ m) ^ (1 / m)
    IsInitialStepOne (fun z s ↦ K_plus * (z - s) ^ γ) m γ h c c := by
  intro c
  have hC : 0 < powerVolterraBetaConst K_plus γ m := powerVolterraBetaConst_pos hKp hγ hm
  have hc : 0 < c := Real.rpow_pos_of_pos hC _
  have hc_pow : c ^ (m + 1) = powerVolterraBetaConst K_plus γ m * c := by
    dsimp only [c]
    rw [Real.rpow_add hc, Real.rpow_one, ← Real.rpow_mul hC.le, one_div_mul_cancel hm.ne',
      Real.rpow_one]
  have hp : 0 ≤ (γ + 1) / m := by positivity
  have hK_cont : ContinuousOn (fun s ↦ K_plus * (h - s) ^ γ) (uIcc 0 h) :=
    (continuous_const.mul ((Real.continuous_rpow_const hγ).comp
      (continuous_const.sub continuous_id))).continuousOn
  have hpow_cont : ContinuousOn (fun s : ℝ ↦ s ^ ((γ + 1) / m)) (uIcc 0 h) :=
    (Real.continuous_rpow_const hp).continuousOn
  have hi1 : IntervalIntegrable (fun s ↦ K_plus * (h - s) ^ γ * s ^ ((γ + 1) / m) * (s / h))
      volume 0 h := ((hK_cont.mul hpow_cont).mul (continuousOn_id.div_const h)).intervalIntegrable
  have hi0 : IntervalIntegrable (fun s ↦ K_plus * (h - s) ^ γ * s ^ ((γ + 1) / m) * (1 - s / h))
      volume 0 h := ((hK_cont.mul hpow_cont).mul
        (continuousOn_const.sub (continuousOn_id.div_const h))).intervalIntegrable
  have hsum : (∫ s in (0 : ℝ)..h, K_plus * (h - s) ^ γ * s ^ ((γ + 1) / m) * (s / h)) * c +
        (∫ s in (0 : ℝ)..h, K_plus * (h - s) ^ γ * s ^ ((γ + 1) / m) * (1 - s / h)) * c =
      powerVolterraBetaConst K_plus γ m * h ^ ((m + 1) * ((γ + 1) / m)) * c := by
    rw [← add_mul, ← intervalIntegral.integral_add hi1 hi0,
      show ∫ s in (0 : ℝ)..h, (K_plus * (h - s) ^ γ * s ^ ((γ + 1) / m) * (s / h) +
        K_plus * (h - s) ^ γ * s ^ ((γ + 1) / m) * (1 - s / h)) =
        K_plus * ∫ s in (0 : ℝ)..h, (h - s) ^ γ * s ^ ((γ + 1) / m) by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun s _ ↦ by ring,
      integral_sub_rpow_mul_rpow_eq_beta hm hγ hh0.le, powerVolterraBetaConst_def]
    ring
  refine ⟨hc, ?_⟩
  rw [show h ^ ((m + 1) * ((γ + 1) / m)) * c ^ (m + 1) -
      (∫ s in (0 : ℝ)..h, K_plus * (h - s) ^ γ * s ^ ((γ + 1) / m) * (s / h)) * c -
      (∫ s in (0 : ℝ)..h, K_plus * (h - s) ^ γ * s ^ ((γ + 1) / m) * (1 - s / h)) * c =
    h ^ ((m + 1) * ((γ + 1) / m)) * c ^ (m + 1) -
      ((∫ s in (0 : ℝ)..h, K_plus * (h - s) ^ γ * s ^ ((γ + 1) / m) * (s / h)) * c +
        (∫ s in (0 : ℝ)..h, K_plus * (h - s) ^ γ * s ^ ((γ + 1) / m) * (1 - s / h)) * c) by ring,
    hc_pow, hsum]
  ring

/-- For $K(z, s) = K_+ (z - s)^\gamma$ ($K_+ > 0$, $\gamma \ge 0$, $m > 0$) and $N \ge 1$, the
second-order explicit sequence `explicitVolterraSeq` initialized at $v_0 = v_1 = c :=
(K_+ \beta(\gamma + 1, (\gamma + 1)/m + 1))^{1/m}$ reproduces $c$ identically at every grid node
$n \le N$. -/
theorem explicitVolterraSeq_const_kernel {K_plus γ m : ℝ} {N : ℕ}
    (hKp : 0 < K_plus) (hγ : 0 ≤ γ) (hm : 0 < m) (hN : 1 ≤ N) :
    let c := (powerVolterraBetaConst K_plus γ m) ^ (1 / m)
    ∀ n ≤ N, explicitVolterraSeq m γ
      (secondOrderWeight (fun z s ↦ K_plus * (z - s) ^ γ) m γ N) N c c n = c := by
  intro c n hnN
  have hc_pos : 0 < c := Real.rpow_pos_of_pos (powerVolterraBetaConst_pos hKp hγ hm) _
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | k
    · exact explicitVolterraSeq_zero _ _ _ _ _ _
    · exact explicitVolterraSeq_one _ _ _ _ _ _
    · have hk_eq : ∑ i ∈ Finset.range (k + 2),
          secondOrderWeight (fun z s ↦ K_plus * (z - s) ^ γ) m γ N (k + 2) i (gridStep N) *
            explicitVolterraSeq m γ
              (secondOrderWeight (fun z s ↦ K_plus * (z - s) ^ γ) m γ N) N c c i =
          ∑ i ∈ Finset.range (k + 2),
            secondOrderWeight (fun z s ↦ K_plus * (z - s) ^ γ) m γ N (k + 2) i (gridStep N) * c :=
        Finset.sum_congr rfl fun i hi ↦ by
          rw [ih i (Finset.mem_range.mp hi) ((Finset.mem_range.mp hi).le.trans hnN)]
      have hex := secondOrderWeight_exact_const hKp.le hγ hm hN (n := k + 2) (by omega) hnN
      have hprod_nn : 0 ≤ (gridNode N (k + 2)) ^ (-((m + 1) * ((γ + 1) / m))) *
          ∑ i ∈ Finset.range (k + 2),
            secondOrderWeight (fun z s ↦ K_plus * (z - s) ^ γ) m γ N (k + 2) i
              (gridStep N) * c := by
        rw [← hex]; exact Real.rpow_nonneg hc_pos.le _
      rw [explicitVolterraSeq_succ_succ, explicitSchemeNext_def, hk_eq, max_eq_right hprod_nn,
        ← hex, ← Real.rpow_mul hc_pos.le, mul_one_div_cancel (by linarith : m + 1 ≠ 0),
        Real.rpow_one]

end Papers.arxiv_2106_05138
