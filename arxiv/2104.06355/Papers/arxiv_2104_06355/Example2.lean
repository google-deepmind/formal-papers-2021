module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. V. Burnashev, "On Minimax Detection of
   Gaussian Stochastic Sequences and Gaussian Stationary Signals", arXiv:2104.06355 (v1),
   https://arxiv.org/abs/2104.06355. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_06355.StationarySignals

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Example 2: Stationary AR(1) Signals, Poisson Kernel, and Non-Vacuity for `arXiv:2104.06355v1`

Formalizes Section 5, Example 2 (Eqs. (100)–(103), `main.tex:1527-1567`) of M. V. Burnashev,
*"On Minimax Detection of Gaussian Stochastic Sequences and Gaussian Stationary Signals"*
(`arXiv:2104.06355v1`), plus an unconditional non-degenerate joint non-vacuity witness
(`headline_nonvacuity`) for all positive headline theorems.
-/

public section
noncomputable section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators ENNReal Matrix MatrixOrder RealInnerProductSpace Topology

namespace Papers.arxiv_2104_06355

/-! ### 1. Poisson kernel (Eq. (102)) and AR(1) Toeplitz covariance matrix -/

/-- Poisson spectral density `f_{S_n}(ω) = (1 - a²) / (1 - 2 a cos ω + a²)` of the stationary
AR(1) process with innovation parameter `0 ≤ a < 1` (Eq. (102)). -/
def poissonKernel (a ω : ℝ) : ℝ := (1 - a ^ 2) / (1 - 2 * a * Real.cos ω + a ^ 2)

theorem poissonKernel_def (a ω : ℝ) :
    poissonKernel a ω = (1 - a ^ 2) / (1 - 2 * a * Real.cos ω + a ^ 2) := by rfl

theorem poissonKernel_neg (a ω : ℝ) : poissonKernel a (-ω) = poissonKernel a ω := by
  simp [poissonKernel_def, Real.cos_neg]

private lemma poissonKernel_denom_bounds {a : ℝ} (ha0 : 0 ≤ a) (ω : ℝ) :
    (1 - a) ^ 2 ≤ 1 - 2 * a * Real.cos ω + a ^ 2 ∧
      1 - 2 * a * Real.cos ω + a ^ 2 ≤ (1 + a) ^ 2 := by
  have h1 := Real.cos_le_one ω; have h2 := Real.neg_one_le_cos ω; constructor <;> nlinarith

@[fun_prop]
theorem continuous_poissonKernel {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) :
    Continuous (poissonKernel a) := by
  rw [show poissonKernel a = fun ω ↦ (1 - a ^ 2) / (1 - 2 * a * Real.cos ω + a ^ 2) from
    funext (poissonKernel_def a)]
  exact continuous_const.div (by fun_prop) fun ω ↦ by
    linarith [(poissonKernel_denom_bounds ha0 ω).1, sq_pos_of_pos (sub_pos.mpr ha1)]

theorem integrableOn_poissonKernel {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) :
    IntegrableOn (poissonKernel a) (Set.Icc (-Real.pi) Real.pi) volume :=
  (continuous_poissonKernel ha0 ha1).continuousOn.integrableOn_compact isCompact_Icc

theorem poissonKernel_mem_Icc {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (ω : ℝ) :
    poissonKernel a ω ∈ Set.Icc ((1 - a) / (1 + a)) ((1 + a) / (1 - a)) ∧
      0 < (1 - a) / (1 + a) := by
  have h1a : 0 < 1 - a := sub_pos.mpr ha1; have h1pa : 0 < 1 + a := by linarith
  have hden := poissonKernel_denom_bounds ha0 ω
  have hden_pos : 0 < 1 - 2 * a * Real.cos ω + a ^ 2 :=
    lt_of_lt_of_le (sq_pos_of_pos h1a) hden.1
  rw [poissonKernel_def, show 1 - a ^ 2 = (1 - a) * (1 + a) by ring]
  refine ⟨⟨?_, ?_⟩, div_pos h1a h1pa⟩
  · exact (show (1 - a) / (1 + a) = ((1 - a) * (1 + a)) / (1 + a) ^ 2 by
      field_simp [h1pa.ne']).trans_le
      (div_le_div_of_nonneg_left (mul_nonneg h1a.le h1pa.le) hden_pos hden.2)
  · exact (div_le_div_of_nonneg_left (mul_nonneg h1a.le h1pa.le) (sq_pos_of_pos h1a)
      hden.1).trans_eq (by field_simp [h1a.ne'])

/-- Covariance matrix `S_n` of the stationary AR(1) signal with entries `a^{|i - j|}`. -/
def ar1CovMatrix (n : ℕ) (a : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun (i j : Fin n) ↦ a ^ Int.natAbs ((i : ℤ) - (j : ℤ))

theorem ar1CovMatrix_def (n : ℕ) (a : ℝ) :
    ar1CovMatrix n a = Matrix.of fun (i j : Fin n) ↦ a ^ Int.natAbs ((i : ℤ) - (j : ℤ)) := by
  rfl

private def partialPoisson (a : ℝ) (N : ℕ) (ω : ℝ) : ℝ :=
  1 + 2 * ∑ m ∈ Finset.Icc 1 N, a ^ m * Real.cos ((m : ℝ) * ω)

private lemma partialPoisson_eq_re (a : ℝ) (N : ℕ) (ω : ℝ) :
    partialPoisson a N ω =
      (-1 + 2 * ∑ m ∈ Finset.range (N + 1), (a * Complex.exp (Complex.I * ω)) ^ m).re := by
  have hterm (m : ℕ) :
      ((a * Complex.exp (Complex.I * ω)) ^ m).re = a ^ m * Real.cos ((m : ℝ) * ω) := by
    rw [mul_pow, ← Complex.exp_nat_mul, show (m : ℂ) * (Complex.I * (ω : ℂ)) =
      (((m : ℝ) * ω : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_pow]
    simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]; ring
  rw [Complex.add_re, Complex.neg_re, Complex.one_re,
    show ((2 : ℂ) * ∑ m ∈ Finset.range (N + 1), (a * Complex.exp (Complex.I * ω)) ^ m).re =
      2 * (∑ m ∈ Finset.range (N + 1), (a * Complex.exp (Complex.I * ω)) ^ m).re by
      simp [Complex.mul_re],
    Complex.re_sum]
  simp_rw [hterm]; rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos N),
    show Finset.Ico 1 (N + 1) = Finset.Icc 1 N by ext m; simp [Finset.mem_Ico, Finset.mem_Icc],
    partialPoisson]; simp; ring

private lemma abs_poissonKernel_sub_partialPoisson_le {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1)
    (N : ℕ) (ω : ℝ) :
    |poissonKernel a ω - partialPoisson a N ω| ≤ 2 * a ^ (N + 1) / (1 - a) := by
  let z : ℂ := (a : ℂ) * Complex.exp (Complex.I * (ω : ℂ))
  have hz_norm : ‖z‖ = a := by simp [z, Real.norm_of_nonneg ha0, Complex.norm_exp_I_mul_ofReal]
  have h1z_ne : 1 - z ≠ 0 := fun h0 ↦ by
    have hz1 : z = 1 := (sub_eq_zero.mp h0).symm
    linarith [hz_norm, show ‖z‖ = 1 by rw [hz1, norm_one]]
  have hz_ri : z.re = a * Real.cos ω ∧ z.im = a * Real.sin ω := by
    rw [show z = (a : ℂ) * ((Real.cos ω : ℂ) + (Real.sin ω : ℂ) * Complex.I) by
      dsimp only [z]; rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin]]
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; exact ⟨by ring, by ring⟩
  have hdenom_eq : Complex.normSq (1 - z) = 1 - 2 * a * Real.cos ω + a ^ 2 := by
    rw [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
      hz_ri.1, hz_ri.2]
    nlinarith [Real.cos_sq_add_sin_sq ω, sq_nonneg (Real.cos ω), sq_nonneg (Real.sin ω)]
  have hpoisson_re : (-1 + 2 * (1 - z)⁻¹).re = poissonKernel a ω := by
    have hinv_re : ((1 - z)⁻¹).re = (1 - a * Real.cos ω) / (1 - 2 * a * Real.cos ω + a ^ 2) := by
      rw [inv_eq_one_div, Complex.div_re, Complex.one_re, Complex.one_im, Complex.sub_re,
        Complex.one_re, hdenom_eq, hz_ri.1]; ring
    rw [Complex.add_re, Complex.neg_re, Complex.one_re,
      show ((2 : ℂ) * (1 - z)⁻¹).re = 2 * ((1 - z)⁻¹).re by simp [Complex.mul_re],
      hinv_re, poissonKernel_def]
    have hden_pos := lt_of_lt_of_le (sq_pos_of_pos (sub_pos.mpr ha1))
      (poissonKernel_denom_bounds ha0 ω).1
    field_simp [hden_pos.ne']; ring
  have hdiff_c : (-1 + 2 * (1 - z)⁻¹) - (-1 + 2 * ∑ m ∈ Finset.range (N + 1), z ^ m) =
      2 * z ^ (N + 1) / (1 - z) := by
    rw [geom_sum_eq (fun h0 ↦ h1z_ne (sub_eq_zero.mpr h0.symm)) (N + 1),
      ← neg_div_neg_eq, neg_sub, neg_sub]; field_simp [h1z_ne]; ring
  rw [show poissonKernel a ω - partialPoisson a N ω = (2 * z ^ (N + 1) / (1 - z)).re by
    rw [← hpoisson_re, partialPoisson_eq_re a N ω, ← Complex.sub_re, hdiff_c]]
  calc |(2 * z ^ (N + 1) / (1 - z)).re| ≤ ‖2 * z ^ (N + 1) / (1 - z)‖ :=
        Complex.abs_re_le_norm _
    _ = 2 * a ^ (N + 1) / ‖1 - z‖ := by
        rw [norm_div, Complex.norm_mul, Complex.norm_ofNat, norm_pow, hz_norm]
    _ ≤ 2 * a ^ (N + 1) / (1 - a) := div_le_div_of_nonneg_left (by positivity) (sub_pos.mpr ha1)
        (by have h := norm_sub_norm_le (1 : ℂ) z; rwa [norm_one, hz_norm] at h)

private lemma integral_cos_nat_mul_cos_nat {m k : ℕ} :
    ∫ ω in -Real.pi..Real.pi, Real.cos ((m : ℝ) * ω) * Real.cos ((k : ℝ) * ω) =
      if m = k then (if k = 0 then 2 * Real.pi else Real.pi) else 0 := by
  have hint_cos (j : ℤ) : ∫ ω in -Real.pi..Real.pi, Real.cos ((j : ℝ) * ω) =
      if j = 0 then 2 * Real.pi else 0 := by
    split_ifs with hj
    · subst hj; simp [two_mul]
    · rw [intervalIntegral.integral_comp_mul_left Real.cos (Int.cast_ne_zero.mpr hj),
        integral_cos, mul_neg, Real.sin_neg, Real.sin_int_mul_pi j]; simp
  have htrig : (fun ω ↦ Real.cos ((m : ℝ) * ω) * Real.cos ((k : ℝ) * ω)) =
      fun ω ↦ 2⁻¹ * (Real.cos (((m : ℤ) - (k : ℤ) : ℤ) * ω) +
        Real.cos (((m : ℤ) + (k : ℤ) : ℤ) * ω)) := by
    ext ω; have h2 := Real.two_mul_cos_mul_cos ((m : ℝ) * ω) ((k : ℝ) * ω)
    rw [show (m : ℝ) * ω - (k : ℝ) * ω = (((m : ℤ) - (k : ℤ) : ℤ) : ℝ) * ω by push_cast; ring,
      show (m : ℝ) * ω + (k : ℝ) * ω = (((m : ℤ) + (k : ℤ) : ℤ) : ℝ) * ω by push_cast; ring]
      at h2; linarith
  rw [htrig, intervalIntegral.integral_const_mul, intervalIntegral.integral_add
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    hint_cos ((m : ℤ) - (k : ℤ)), hint_cos ((m : ℤ) + (k : ℤ))]
  by_cases hmk : m = k
  · subst hmk; by_cases hk0 : m = 0
    · subst hk0; simp; ring
    · simp [show (m : ℤ) + (m : ℤ) ≠ 0 by omega, hk0]
  · simp [hmk, show (m : ℤ) - (k : ℤ) ≠ 0 by omega, show (m : ℤ) + (k : ℤ) ≠ 0 by omega]

private lemma integral_partialPoisson_mul_cos (a : ℝ) {k N : ℕ} (hkN : k ≤ N) :
    (2 * Real.pi)⁻¹ * ∫ ω in -Real.pi..Real.pi,
        partialPoisson a N ω * Real.cos ((k : ℝ) * ω) = a ^ k := by
  have hexp : (fun ω ↦ partialPoisson a N ω * Real.cos ((k : ℝ) * ω)) =
      fun ω ↦ Real.cos ((k : ℝ) * ω) +
        2 * ∑ m ∈ Finset.Icc 1 N, a ^ m * (Real.cos ((m : ℝ) * ω) * Real.cos ((k : ℝ) * ω)) := by
    ext ω; dsimp only [partialPoisson]; rw [add_mul, one_mul, mul_assoc, Finset.sum_mul]
    congr 2; exact Finset.sum_congr rfl fun m _ ↦ by ring
  have hprod_sum :
      ∫ ω in -Real.pi..Real.pi, ∑ m ∈ Finset.Icc 1 N,
          a ^ m * (Real.cos ((m : ℝ) * ω) * Real.cos ((k : ℝ) * ω)) =
        ∑ m ∈ Finset.Icc 1 N, a ^ m * ∫ ω in -Real.pi..Real.pi,
          Real.cos ((m : ℝ) * ω) * Real.cos ((k : ℝ) * ω) := by
    rw [intervalIntegral.integral_finsetSum fun m _ ↦
      Continuous.intervalIntegrable (by fun_prop) _ _]
    exact Finset.sum_congr rfl fun m _ ↦ intervalIntegral.integral_const_mul _ _
  have h0_cos : ∫ ω in -Real.pi..Real.pi, Real.cos ((k : ℝ) * ω) =
      if k = 0 then 2 * Real.pi else 0 := by
    have h := integral_cos_nat_mul_cos_nat (m := 0) (k := k); by_cases hk : k = 0 <;> simp_all
  rw [hexp, intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
    hprod_sum, h0_cos]
  simp_rw [integral_cos_nat_mul_cos_nat]
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · have hzero : ∑ m ∈ Finset.Icc 1 N,
        a ^ m * (if m = 0 then (if (0 : ℕ) = 0 then 2 * Real.pi else Real.pi) else 0) = 0 :=
      Finset.sum_eq_zero fun m hm ↦ by
        simp [show m ≠ 0 by have := (Finset.mem_Icc.mp hm).1; omega]
    rw [hzero]; field_simp [Real.pi_pos.ne']; simp
  · have hsum_k : ∑ m ∈ Finset.Icc 1 N,
        a ^ m * (if m = k then (if k = 0 then 2 * Real.pi else Real.pi) else 0) =
        a ^ k * Real.pi := by
      rw [Finset.sum_eq_single k (fun _ _ hmk ↦ by simp [hmk])
        (fun hnot ↦ (hnot (Finset.mem_Icc.mpr ⟨hk_pos, hkN⟩)).elim)]; simp [hk_pos.ne']
    rw [hsum_k, ite_eq_right_iff.mpr (fun h ↦ (hk_pos.ne' h).elim)]
    field_simp [Real.pi_pos.ne']; ring

private lemma real_integral_poissonKernel_mul_cos {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (k : ℕ) :
    (2 * Real.pi)⁻¹ * ∫ ω in -Real.pi..Real.pi, poissonKernel a ω * Real.cos ((k : ℝ) * ω) =
      a ^ k := by
  have hbound : Tendsto (fun N : ℕ ↦ 2 * a ^ (N + 1) / (1 - a)) atTop (𝓝 0) := by
    have hp1 := (tendsto_pow_atTop_nhds_zero_of_lt_one ha0 ha1).comp (tendsto_add_atTop_nat 1)
    simpa [mul_zero, zero_div] using (hp1.const_mul 2).div_const (1 - a)
  have hlim : Tendsto (fun N : ℕ ↦ (2 * Real.pi)⁻¹ *
      ∫ ω in -Real.pi..Real.pi, partialPoisson a N ω * Real.cos ((k : ℝ) * ω))
      atTop (𝓝 ((2 * Real.pi)⁻¹ *
        ∫ ω in -Real.pi..Real.pi, poissonKernel a ω * Real.cos ((k : ℝ) * ω))) := by
    refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    obtain ⟨N0, hN0⟩ := eventually_atTop.mp (hbound.eventually (gt_mem_nhds hε))
    refine ⟨N0, fun N hN ↦ ?_⟩
    rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr Real.two_pi_pos)]
    have hcontP : IntervalIntegrable (fun ω ↦ partialPoisson a N ω * Real.cos ((k : ℝ) * ω))
        volume (-Real.pi) Real.pi :=
      Continuous.intervalIntegrable (by dsimp only [partialPoisson]; fun_prop) _ _
    have hcontK : IntervalIntegrable (fun ω ↦ poissonKernel a ω * Real.cos ((k : ℝ) * ω))
        volume (-Real.pi) Real.pi :=
      ((continuous_poissonKernel ha0 ha1).mul (by fun_prop)).intervalIntegrable _ _
    rw [← intervalIntegral.integral_sub hcontP hcontK]
    have hle := intervalIntegral.abs_integral_le_integral_abs
      (a := -Real.pi) (b := Real.pi) (μ := volume) (f := fun ω ↦
        partialPoisson a N ω * Real.cos ((k : ℝ) * ω) -
        poissonKernel a ω * Real.cos ((k : ℝ) * ω)) (by linarith [Real.pi_pos])
    have hmono := intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
      (hcontP.sub hcontK).abs intervalIntegrable_const fun ω _ ↦ by
        rw [← sub_mul, abs_mul, abs_sub_comm]
        exact (mul_le_mul (abs_poissonKernel_sub_partialPoisson_le ha0 ha1 N ω)
          (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
    rw [intervalIntegral.integral_const, smul_eq_mul,
      show Real.pi - -Real.pi = 2 * Real.pi by ring] at hmono
    calc (2 * Real.pi)⁻¹ * |∫ ω in -Real.pi..Real.pi,
      (partialPoisson a N ω * Real.cos ((k : ℝ) * ω) -
            poissonKernel a ω * Real.cos ((k : ℝ) * ω))|
        ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * (2 * a ^ (N + 1) / (1 - a))) :=
          mul_le_mul_of_nonneg_left (hle.trans hmono) (inv_nonneg.mpr Real.two_pi_pos.le)
      _ = 2 * a ^ (N + 1) / (1 - a) := by
          rw [← mul_assoc, inv_mul_cancel₀ Real.two_pi_pos.ne', one_mul]
      _ < ε := hN0 N hN
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (eventually_atTop.mpr
    ⟨k, fun _ hN ↦ (integral_partialPoisson_mul_cos a hN).symm⟩))

/-- The `n × n` real Toeplitz matrix of the Poisson kernel `poissonKernel a` equals the AR(1)
covariance matrix `ar1CovMatrix n a = (a^{|i - j|})` (Eq. (102)). -/
theorem realToeplitzSymbol_poissonKernel_eq_ar1CovMatrix {n : ℕ} {a : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a < 1) :
    Matrix.realToeplitzSymbol n (poissonKernel a) = ar1CovMatrix n a := by
  ext i j; rw [Matrix.realToeplitzSymbol_apply, ar1CovMatrix_def, Matrix.of_apply]
  have hcos_eq : ∀ ω : ℝ, Real.cos (((i : ℝ) - (j : ℝ)) * ω) =
      Real.cos (((Int.natAbs ((i : ℤ) - (j : ℤ)) : ℕ) : ℝ) * ω) := fun ω ↦ by
    rcases le_total (j : ℤ) (i : ℤ) with hji | hij
    · rw [show ((Int.natAbs ((i : ℤ) - (j : ℤ)) : ℕ) : ℝ) = (i : ℝ) - (j : ℝ) by
        rw [show Int.natAbs ((i : ℤ) - (j : ℤ)) = (i : ℕ) - (j : ℕ) by omega,
          Nat.cast_sub (Int.ofNat_le.mp hji)]]
    · rw [show ((Int.natAbs ((i : ℤ) - (j : ℤ)) : ℕ) : ℝ) = -((i : ℝ) - (j : ℝ)) by
        rw [show Int.natAbs ((i : ℤ) - (j : ℤ)) = (j : ℕ) - (i : ℕ) by omega,
          Nat.cast_sub (Int.ofNat_le.mp hij)]; ring, neg_mul, Real.cos_neg]
  simp_rw [hcos_eq]
  exact real_integral_poissonKernel_mul_cos ha0 ha1 (Int.natAbs ((i : ℤ) - (j : ℤ)))

/-- Positive definiteness of the AR(1) covariance matrix `ar1CovMatrix n a` for `0 ≤ a < 1`. -/
theorem ar1CovMatrix_posDef {n : ℕ} {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) :
    (ar1CovMatrix n a).PosDef := by
  rw [← realToeplitzSymbol_poissonKernel_eq_ar1CovMatrix ha0 ha1]
  exact posDef_realToeplitzSymbol_of_bounds (poissonKernel_mem_Icc ha0 ha1 0).2
    (integrableOn_poissonKernel ha0 ha1) fun ω _ ↦ (poissonKernel_mem_Icc ha0 ha1 ω).1

/-! ### 2. AR(1) stochastic recursion (Eq. (100)) and multivariate Gaussian law -/

/-- Stationary AR(1) signal process (Eq. (100)):
`s_0 = s₀`, `s_{k+1} = a * s_k + √(1 - a²) * u_k`. -/
def ar1Signal {Ω : Type*} (a : ℝ) (s₀ : Ω → ℝ) (u : ℕ → Ω → ℝ) : ℕ → Ω → ℝ
  | 0 => s₀
  | k + 1 => fun ω ↦ a * ar1Signal a s₀ u k ω + √(1 - a ^ 2) * u k ω

theorem ar1Signal_zero {Ω : Type*} (a : ℝ) (s₀ : Ω → ℝ) (u : ℕ → Ω → ℝ) :
    ar1Signal a s₀ u 0 = s₀ := by rfl

theorem ar1Signal_succ {Ω : Type*} (a : ℝ) (s₀ : Ω → ℝ) (u : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    ar1Signal a s₀ u (k + 1) ω = a * ar1Signal a s₀ u k ω + √(1 - a ^ 2) * u k ω := by rfl

/-- Closed-form causal expansion of the AR(1) signal process (Eq. (100)):
`s_k = a^k s₀ + ∑_{m < k} a^{k - 1 - m} √(1 - a²) u_m`. -/
theorem ar1Signal_eq_sum {Ω : Type*} (a : ℝ) (s₀ : Ω → ℝ) (u : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    ar1Signal a s₀ u k ω =
      a ^ k * s₀ ω + ∑ m ∈ Finset.range k, a ^ (k - 1 - m) * √(1 - a ^ 2) * u m ω := by
  induction k with
  | zero => simp [ar1Signal_zero]
  | succ k ih =>
    rw [ar1Signal_succ, ih, Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero,
      one_mul, mul_add, Finset.mul_sum, Finset.sum_congr rfl fun x hx ↦ by
        have hxk := Finset.mem_range.mp hx
        change a * (a ^ (k - 1 - x) * √(1 - a ^ 2) * u x ω) = a ^ (k - x) * √(1 - a ^ 2) * u x ω
        rw [show k - x = (k - 1 - x) + 1 by omega, pow_succ']; ring]; ring

private def ar1Cholesky (n : ℕ) (a : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if (j : ℕ) = 0 then a ^ (i : ℕ)
    else if (j : ℕ) ≤ (i : ℕ) then a ^ ((i : ℕ) - (j : ℕ)) * √(1 - a ^ 2) else 0

private lemma sum_fin_eq_sum_range_succ {n : ℕ} (p : Fin n) (f : ℕ → ℝ)
    (hf : ∀ k, (p : ℕ) < k → f k = 0) :
    ∑ k : Fin n, f k = ∑ k ∈ Finset.range ((p : ℕ) + 1), f k := by
  rw [Fin.sum_univ_eq_sum_range f n]
  exact (Finset.sum_subset (Finset.range_mono p.isLt) fun k hk hnot ↦
    hf k (by simp only [Finset.mem_range, not_lt] at hk hnot; exact hnot)).symm

private lemma ar1Cholesky_mul_transpose {n : ℕ} {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) :
    ar1Cholesky n a * (ar1Cholesky n a)ᵀ = ar1CovMatrix n a := by
  have hsq : √(1 - a ^ 2) * √(1 - a ^ 2) = 1 - a ^ 2 := Real.mul_self_sqrt (by nlinarith)
  ext i j; rw [Matrix.mul_apply, ar1CovMatrix_def, Matrix.of_apply]
  have hsym (p q : Fin n) (hpq : (p : ℕ) ≤ (q : ℕ)) :
      ∑ k : Fin n, ar1Cholesky n a p k * (ar1Cholesky n a)ᵀ k q = a ^ ((q : ℕ) - (p : ℕ)) := by
    let g : ℕ → ℝ := fun k ↦ if k = 0 then a ^ ((p : ℕ) + (q : ℕ))
      else if k ≤ (p : ℕ) then a ^ ((p : ℕ) + (q : ℕ) - 2 * k) * (1 - a ^ 2) else 0
    have hterm (k : Fin n) : ar1Cholesky n a p k * (ar1Cholesky n a)ᵀ k q = g k := by
      rw [Matrix.transpose_apply, ar1Cholesky, Matrix.of_apply, Matrix.of_apply]
      by_cases hk0 : (k : ℕ) = 0
      · simp [g, hk0, pow_add]
      · by_cases hkp : (k : ℕ) ≤ (p : ℕ)
        · simp only [g, hk0, ↓reduceIte, hkp, hkp.trans hpq]
          rw [mul_mul_mul_comm, ← pow_add, hsq, show ((p : ℕ) - (k : ℕ)) + ((q : ℕ) - (k : ℕ)) =
            (p : ℕ) + (q : ℕ) - 2 * (k : ℕ) by omega]
        · simp [g, hk0, hkp]
    simp_rw [hterm]
    rw [sum_fin_eq_sum_range_succ p g fun k hk ↦ by simp [g, show k ≠ 0 by omega, not_le.mpr hk],
      Finset.sum_range_eq_add_Ico _ (Nat.succ_pos _),
      show Finset.Ico 1 ((p : ℕ) + 1) = Finset.Icc 1 (p : ℕ) by
        ext k; simp [Finset.mem_Ico, Finset.mem_Icc],
      show g 0 = a ^ ((p : ℕ) + (q : ℕ)) by simp [g],
      Finset.sum_congr rfl fun k hk ↦ by
        have h := Finset.mem_Icc.mp hk
        exact show g k = a ^ ((p : ℕ) + (q : ℕ) - 2 * k) * (1 - a ^ 2) by
          simp [g, show k ≠ 0 by omega, h.2]]
    have htelescope : ∀ m : ℕ, m ≤ (p : ℕ) → a ^ ((p : ℕ) + (q : ℕ)) +
          ∑ k ∈ Finset.Icc 1 m, a ^ ((p : ℕ) + (q : ℕ) - 2 * k) * (1 - a ^ 2) =
        a ^ ((p : ℕ) + (q : ℕ) - 2 * m) := by
      intro m; induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm; rw [Finset.sum_Icc_succ_top (Nat.succ_pos m), ← add_assoc,
          ih (Nat.le_of_succ_le hm), show (p : ℕ) + (q : ℕ) - 2 * m =
            ((p : ℕ) + (q : ℕ) - 2 * (m + 1)) + 2 by omega, pow_add]; ring
    rw [htelescope (p : ℕ) le_rfl]; congr 1; omega
  rcases le_total (i : ℕ) (j : ℕ) with hij | hji
  · rw [show Int.natAbs ((i : ℤ) - (j : ℤ)) = (j : ℕ) - (i : ℕ) by omega]; exact hsym i j hij
  · have hcomm : ∑ k : Fin n, ar1Cholesky n a i k * (ar1Cholesky n a)ᵀ k j =
        ∑ k : Fin n, ar1Cholesky n a j k * (ar1Cholesky n a)ᵀ k i :=
      Finset.sum_congr rfl fun k _ ↦ by simp only [Matrix.transpose_apply, mul_comm]
    rw [show Int.natAbs ((i : ℤ) - (j : ℤ)) = (i : ℕ) - (j : ℕ) by omega, hcomm]; exact hsym j i hji

/-- Law of the finite-horizon AR(1) vector `s_0, ..., s_{n-1}` (Eq. (100)):
if `s₀ ~ N(0, 1)` and `u_k ~ N(0, 1)` are jointly independent (`iIndepFun (Option.elim · s₀ u) P`),
then `(s_0, ..., s_{n-1}) ~ N(0, ar1CovMatrix n a)`. -/
theorem hasLaw_ar1SignalVec {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {s₀ : Ω → ℝ} {u : ℕ → Ω → ℝ}
    (hs₀ : HasLaw s₀ (gaussianReal 0 1) P) (hu : ∀ k, HasLaw (u k) (gaussianReal 0 1) P)
    (hind : iIndepFun (Option.elim · s₀ u) P) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (n : ℕ) :
    HasLaw (fun ω ↦ WithLp.toLp 2 (fun i : Fin n ↦ ar1Signal a s₀ u i.val ω))
      (altLaw (ar1CovMatrix n a)) P := by
  let emb : Fin n → Option ℕ := fun k ↦ if (k : ℕ) = 0 then none else some ((k : ℕ) - 1)
  have hemb_inj : Function.Injective emb := fun x y hxy ↦ by
    by_cases hx : (x : ℕ) = 0 <;> by_cases hy : (y : ℕ) = 0 <;>
      simp_all [emb, Fin.ext_iff]; omega
  let Z : Fin n → Ω → ℝ := fun k ω ↦ Option.elim (emb k) s₀ u ω
  have hZ_law (k : Fin n) : HasLaw (Z k) (gaussianReal 0 1) P := by
    by_cases hk : (k : ℕ) = 0 <;> simp [Z, emb, hk, hs₀, hu]
  have hZ_vec : HasLaw (fun ω ↦ WithLp.toLp 2 (fun k : Fin n ↦ Z k ω))
      (multivariateGaussian 0 (1 : Matrix (Fin n) (Fin n) ℝ)) P :=
    ({ aemeasurable := (by fun_prop),
       map_eq := (TauCeti.Probability.multivariateGaussian_one_eq_map_pi 0).symm } :
      HasLaw (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) _ _).comp
      ((hind.precomp hemb_inj).hasLaw_pi hZ_law)
  have hL_map : HasLaw (fun x : EuclideanSpace ℝ (Fin n) ↦ (ar1Cholesky n a).toEuclideanLin x + 0)
      (multivariateGaussian ((ar1Cholesky n a).toEuclideanLin 0 + 0)
        (ar1Cholesky n a * 1 * (ar1Cholesky n a)ᵀ))
      (multivariateGaussian 0 (1 : Matrix (Fin n) (Fin n) ℝ)) :=
    { aemeasurable := (by fun_prop), map_eq :=
      TauCeti.Probability.map_affine_multivariateGaussian 0 Matrix.PosSemidef.one
        (ar1Cholesky n a) 0 }
  have hcomp := hL_map.comp hZ_vec
  rw [show ar1Cholesky n a * (1 : Matrix (Fin n) (Fin n) ℝ) * (ar1Cholesky n a)ᵀ =
      ar1CovMatrix n a by rw [Matrix.mul_one, ar1Cholesky_mul_transpose ha0 ha1],
    show (ar1Cholesky n a).toEuclideanLin 0 + 0 = (0 : EuclideanSpace ℝ (Fin n)) by simp,
    ← altLaw_def] at hcomp
  have hfun_eq : (fun x : EuclideanSpace ℝ (Fin n) ↦ (ar1Cholesky n a).toEuclideanLin x + 0) ∘
        (fun ω ↦ WithLp.toLp 2 (fun k : Fin n ↦ Z k ω)) =
      fun ω ↦ WithLp.toLp 2 (fun i : Fin n ↦ ar1Signal a s₀ u i.val ω) := by
    ext ω i; simp only [Function.comp_apply, add_zero, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
      Matrix.mulVec, dotProduct]; rw [ar1Signal_eq_sum]
    let g : ℕ → ℝ := fun k ↦ if k = 0 then a ^ (i : ℕ) * s₀ ω
      else if k ≤ (i : ℕ) then a ^ ((i : ℕ) - k) * √(1 - a ^ 2) * u (k - 1) ω else 0
    have hterm (k : Fin n) : ar1Cholesky n a i k * Z k ω = g k := by
      rw [ar1Cholesky, Matrix.of_apply]
      by_cases hk0 : (k : ℕ) = 0
      · simp [g, hk0, Z, emb]
      · by_cases hki : (k : ℕ) ≤ (i : ℕ) <;> simp [g, hk0, hki, Z, emb]
    simp_rw [hterm]
    rw [sum_fin_eq_sum_range_succ i g fun k hk ↦ by simp [g, show k ≠ 0 by omega, not_le.mpr hk],
      Finset.sum_range_eq_add_Ico _ (Nat.succ_pos _), show g 0 = a ^ (i : ℕ) * s₀ ω by simp [g]]
    congr 1; refine Finset.sum_bij (fun k _ ↦ k - 1)
      (fun _ hk ↦ Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hk; omega))
      (fun _ hk₁ _ hk₂ heq ↦ by
        have := Finset.mem_Ico.mp hk₁; have := Finset.mem_Ico.mp hk₂; omega)
      (fun m hm ↦ ⟨m + 1, Finset.mem_Ico.mpr ⟨by omega, by
        have := Finset.mem_range.mp hm; omega⟩, by omega⟩)
      (fun k hk ↦ by
        have := Finset.mem_Ico.mp hk
        simp [g, show k ≠ 0 by omega, show k ≤ (i : ℕ) by omega,
          show (i : ℕ) - k = (i : ℕ) - 1 - (k - 1) by omega])
  rwa [hfun_eq] at hcomp

/-- Law of the signal-plus-white-noise AR(1) observation vector `ξ + s` (Eqs. (2), (100)):
`ξ + s ~ N(0, I_n + ar1CovMatrix n a)`. -/
theorem hasLaw_ar1ObsVec {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {s₀ : Ω → ℝ} {u : ℕ → Ω → ℝ}
    (hs₀ : HasLaw s₀ (gaussianReal 0 1) P) (hu : ∀ k, HasLaw (u k) (gaussianReal 0 1) P)
    (hind_u : iIndepFun (Option.elim · s₀ u) P) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (n : ℕ)
    {ξ : Ω → EuclideanSpace ℝ (Fin n)} (hξ : HasLaw ξ (noiseLaw n) P)
    (hind_ξ : IndepFun ξ (fun ω ↦ WithLp.toLp 2 (fun i : Fin n ↦ ar1Signal a s₀ u i.val ω)) P) :
    HasLaw (fun ω ↦ ξ ω + WithLp.toLp 2 (fun i : Fin n ↦ ar1Signal a s₀ u i.val ω))
      (signalNoiseLaw (ar1CovMatrix n a)) P :=
  hasLaw_add_of_indepFun_noise_signal (ar1CovMatrix_posDef ha0 ha1).posSemidef hξ
    (hasLaw_ar1SignalVec hs₀ hu hind_u ha0 ha1 n) hind_ξ

/-! ### 3. Observation spectra (Eq. (101)) & Zhang--Poor theorems (Eq. (103)) -/

/-- Observation spectra identity (Eq. (101)):
`I_n + ar1CovMatrix n a = T_n(1 + poissonKernel a)`. -/
theorem ar1Signal_observation_spectra {n : ℕ} {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) :
    1 + ar1CovMatrix n a = Matrix.realToeplitzSymbol n (fun ω ↦ 1 + poissonKernel a ω) := by
  have hint_pk := intervalIntegrable_of_integrableOn_Icc (integrableOn_poissonKernel ha0 ha1)
  rw [← realToeplitzSymbol_poissonKernel_eq_ar1CovMatrix ha0 ha1,
    ← one_smul ℝ (1 : Matrix (Fin n) (Fin n) ℝ), ← Matrix.realToeplitzSymbol_const n 1,
    ← Matrix.realToeplitzSymbol_add n intervalIntegrable_const hint_pk]
  congr 1

private lemma poissonKernel_spectral_hyps {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) :
    0 < (1 - a) / (1 + a) ∧ (1 - a) / (1 + a) ≤ (1 + a) / (1 - a) ∧
      IntegrableOn (poissonKernel a) (Set.Icc (-Real.pi) Real.pi) volume ∧
      (∀ ω ∈ Set.Icc (-Real.pi) Real.pi, poissonKernel a (-ω) = poissonKernel a ω) ∧
      (∀ ω ∈ Set.Icc (-Real.pi) Real.pi,
        poissonKernel a ω ∈ Set.Icc ((1 - a) / (1 + a)) ((1 + a) / (1 - a))) :=
  ⟨(poissonKernel_mem_Icc ha0 ha1 0).2,
    (poissonKernel_mem_Icc ha0 ha1 0).1.1.trans (poissonKernel_mem_Icc ha0 ha1 0).1.2,
    integrableOn_poissonKernel ha0 ha1, fun ω _ ↦ poissonKernel_neg a ω,
    fun ω _ ↦ (poissonKernel_mem_Icc ha0 ha1 ω).1⟩

/-- **Example 2 (singleton competitor Zhang--Poor theorem, Eq. (103))**:
for `0 ≤ a < 1`, `0 < α < 1`, and any nonnegative even integrable competitor `fK` with
positive-definite Toeplitz matrices and `0 ≤ stationaryFFactor (poissonKernel a) fK`, the AR(1)
singleton family satisfies all Zhang--Poor assumptions and minimax/LRT optimality. -/
theorem example_2_ar1_zhang_poor_singleton {a α : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1)
    (hα0 : 0 < α) (hα1 : α < 1) {fK : ℝ → ℝ}
    (hfK : IntegrableOn fK (Set.Icc (-Real.pi) Real.pi) volume)
    (hevenK : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, fK (-ω) = fK ω)
    (hfK_nn : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, 0 ≤ fK ω)
    (hposK : ∀ n, (Matrix.realToeplitzSymbol n fK).PosDef)
    (hstat : 0 ≤ stationaryFFactor (poissonKernel a) fK) :
    let fS : ℝ → ℝ := poissonKernel a
    let S : ∀ n, Matrix (Fin n) (Fin n) ℝ := fun n ↦ ar1CovMatrix n a
    let 𝒮 : ∀ n, Set (Matrix (Fin n) (Fin n) ℝ) :=
      fun n ↦ {ar1CovMatrix n a, Matrix.realToeplitzSymbol n fK}
    AssumptionIII (fun (_ : Unit) n ↦ S n)
      (fun _ ↦ (2 * Real.pi)⁻¹ * ∫ ω in Set.Icc (-Real.pi) Real.pi, klScalarDiv (fS ω + 1)) ∧
    AssumptionV (fun (_ : Unit) _ ↦ fS)
      (fun _ ↦ ∫ ω in Set.Icc (-Real.pi) Real.pi, klScalarDiv (fS ω + 1)) ∧
    AssumptionVI (fun _ ↦ {fS}) ∧ Convex ℝ (repairedStationaryClass fS 0) ∧
    SignalLRTRateClass α S 𝒮
      (fun n ↦ acceptRegion (1 + S n) (klDivOne (1 + S n) - mu0 α (1 + S n))) ∧
    SignalMinimaxRateClass α S 𝒮 := by
  intro fS S 𝒮
  obtain ⟨hmS, _, hfS_int, hevenS, hbndS⟩ := poissonKernel_spectral_hyps ha0 ha1
  have hfS_nn : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, 0 ≤ fS ω :=
    fun ω hω ↦ hmS.le.trans (hbndS ω hω).1
  have hposS : ∀ n, (Matrix.realToeplitzSymbol n fS).PosDef := fun n ↦ by
    rw [realToeplitzSymbol_poissonKernel_eq_ar1CovMatrix ha0 ha1]
    exact ar1CovMatrix_posDef ha0 ha1
  have hS_n (n : ℕ) : S n = Matrix.realToeplitzSymbol n (poissonKernel a) :=
    (realToeplitzSymbol_poissonKernel_eq_ar1CovMatrix ha0 ha1).symm
  have h𝒮_n (n : ℕ) : 𝒮 n =
      {Matrix.realToeplitzSymbol n (poissonKernel a), Matrix.realToeplitzSymbol n fK} := by
    dsimp only [𝒮]; rw [← realToeplitzSymbol_poissonKernel_eq_ar1CovMatrix ha0 ha1]
  have hIII := assumptionIII_singleton_realToeplitzSymbol hfS_int hevenS hfS_nn hposS
  have hL_pos : 0 < ∫ ω in Set.Icc (-Real.pi) Real.pi, klScalarDiv (fS ω + 1) :=
    pos_of_mul_pos_right
      (((assumptionI_iff _ _).mp (((assumptionIII_def _ _).mp hIII).2)).1 ())
      (inv_pos.mpr Real.two_pi_pos).le
  have hV := assumptionV_singleton hfS_int hfS_nn hL_pos
  have hVI := assumptionVI_of_nonneg (𝒦 := fun _ ↦ {fS})
    (fun _ g hg ↦ (Set.mem_singleton_iff.mp hg) ▸ hfS_int)
    fun _ g hg ω hω ↦ by rw [Set.mem_singleton_iff.mp hg]; exact hfS_nn ω hω
  have hconv := convex_repairedStationaryClass hfS_int hfS_nn (c := 0)
  obtain ⟨hLRT, hMM⟩ := repaired_corollary_4_singleton hα0 hα1 hfS_int hevenS hfS_nn hposS
    hfK hevenK hfK_nn hposK hstat
  simp_rw [← h𝒮_n] at hLRT hMM; simp_rw [← hS_n] at hIII hLRT hMM
  exact ⟨hIII, hV, hVI, hconv, hLRT, hMM⟩

/-- **Example 2 (totally bounded spectral family Zhang--Poor theorem, Eq. (103))**:
for `0 ≤ a < 1`, `0 < α < 1`, and any uniformly `L¹`-totally-bounded family `𝒦 n` of
nonnegative integrable densities containing `poissonKernel a` with positive-definite Toeplitz
matrices and `stationaryFFactor (poissonKernel a) fK ≥ -o(1)` uniformly over `fK ∈ 𝒦 n`. -/
theorem example_2_ar1_zhang_poor_totallyBounded {a α : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1)
    (hα0 : 0 < α) (hα1 : α < 1) {𝒦 : ℕ → Set (ℝ → ℝ)}
    (hmem : ∀ n, poissonKernel a ∈ 𝒦 n)
    (hfK_int : ∀ n, ∀ f ∈ 𝒦 n, IntegrableOn f (Set.Icc (-Real.pi) Real.pi) volume)
    (hfK_nn : ∀ n, ∀ f ∈ 𝒦 n, ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, 0 ≤ f ω)
    (hpos_mat : ∀ n, ∀ f ∈ 𝒦 n, (Matrix.realToeplitzSymbol n f).PosDef)
    (htot : ∀ η > 0, ∃ F : Finset (ℝ → ℝ),
      (∀ g ∈ F, IntegrableOn g (Set.Icc (-Real.pi) Real.pi) volume ∧
        (∀ ω ∈ Set.Icc (-Real.pi) Real.pi, g (-ω) = g ω) ∧
        (∀ ω ∈ Set.Icc (-Real.pi) Real.pi, 0 ≤ g ω)) ∧
      ∀ n, ∀ f ∈ 𝒦 n, ∃ g ∈ F, ∫ ω in Set.Icc (-Real.pi) Real.pi, |f ω - g ω| < η)
    (hstat : ∀ δ > 0, ∀ᶠ n in atTop, ∀ fK ∈ 𝒦 n,
      -δ ≤ stationaryFFactor (poissonKernel a) fK) :
    let fS : ℝ → ℝ := poissonKernel a
    let S : ∀ n, Matrix (Fin n) (Fin n) ℝ := fun n ↦ ar1CovMatrix n a
    let 𝒮 : ∀ n, Set (Matrix (Fin n) (Fin n) ℝ) := fun n ↦ Matrix.realToeplitzSymbol n '' 𝒦 n
    AssumptionIII (fun (_ : Unit) n ↦ S n)
      (fun _ ↦ (2 * Real.pi)⁻¹ * ∫ ω in Set.Icc (-Real.pi) Real.pi, klScalarDiv (fS ω + 1)) ∧
    AssumptionV (fun (_ : Unit) _ ↦ fS)
      (fun _ ↦ ∫ ω in Set.Icc (-Real.pi) Real.pi, klScalarDiv (fS ω + 1)) ∧
    AssumptionVI 𝒦 ∧ AssumptionIV 𝒮 ∧ Convex ℝ (repairedStationaryClass fS 0) ∧
    SignalLRTRateClass α S 𝒮
      (fun n ↦ acceptRegion (1 + S n) (klDivOne (1 + S n) - mu0 α (1 + S n))) ∧
    SignalMinimaxRateClass α S 𝒮 := by
  intro fS S 𝒮
  obtain ⟨hmS, _, hfS_int, hevenS, hbndS⟩ := poissonKernel_spectral_hyps ha0 ha1
  have hfS_nn : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, 0 ≤ fS ω :=
    fun ω hω ↦ hmS.le.trans (hbndS ω hω).1
  have hS_n (n : ℕ) : S n = Matrix.realToeplitzSymbol n (poissonKernel a) :=
    (realToeplitzSymbol_poissonKernel_eq_ar1CovMatrix ha0 ha1).symm
  have hIII := assumptionIII_singleton_realToeplitzSymbol hfS_int hevenS hfS_nn
    fun n ↦ hpos_mat n (poissonKernel a) (hmem n)
  have hL_pos : 0 < ∫ ω in Set.Icc (-Real.pi) Real.pi, klScalarDiv (fS ω + 1) :=
    pos_of_mul_pos_right
      (((assumptionI_iff _ _).mp (((assumptionIII_def _ _).mp hIII).2)).1 ())
      (inv_pos.mpr Real.two_pi_pos).le
  have hV := assumptionV_singleton hfS_int hfS_nn hL_pos
  have hconv := convex_repairedStationaryClass hfS_int hfS_nn (c := 0)
  obtain ⟨hVI, hIV, hLRT, hMM⟩ := repaired_corollary_4_totallyBounded hα0 hα1 hfS_int hevenS hfS_nn
    hmem hfK_int hfK_nn hpos_mat htot hstat
  simp_rw [← hS_n] at hIII hLRT hMM
  exact ⟨hIII, hV, hVI, hIV, hconv, hLRT, hMM⟩

/-! ### 4. Unconditional non-degenerate joint non-vacuity witness -/

private def diagTwoTail (c₀ c₁ : ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun i : Fin n ↦ if i.val = 0 then c₀ else c₁)

private lemma diagTwoTail_posDef {c₀ c₁ : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (n : ℕ) :
    (diagTwoTail c₀ c₁ n).PosDef :=
  Matrix.posDef_diagonal_iff.mpr fun i ↦ by split_ifs <;> assumption

private lemma diagTwoTail_inv {c₀ c₁ : ℝ} (hc₀ : c₀ ≠ 0) (hc₁ : c₁ ≠ 0) (n : ℕ) :
    (diagTwoTail c₀ c₁ n)⁻¹ = diagTwoTail c₀⁻¹ c₁⁻¹ n := by
  refine Matrix.inv_eq_right_inv ?_; dsimp only [diagTwoTail]; rw [Matrix.diagonal_mul_diagonal]
  ext i j; by_cases hij : i = j
  · subst hij; simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]; split_ifs <;> simp [hc₀,
    hc₁]
  · simp [hij]

private lemma assumptionI_diagTwoTail {c₀ c₁ : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hc₁_ne : c₁ ≠ 1) :
    AssumptionI (fun (_ : Unit) n ↦ diagTwoTail c₀ c₁ n) (fun _ ↦ klScalarDiv c₁) := by
  rw [assumptionI_iff]
  have hL : 0 < klScalarDiv c₁ := lt_of_le_of_ne (klScalarDiv_nonneg hc₁)
    fun h ↦ hc₁_ne ((klScalarDiv_eq_zero_iff hc₁).mp h.symm)
  refine ⟨fun _ ↦ hL, fun _ n ↦ diagTwoTail_posDef hc₀ hc₁ n, fun ε hε ↦ ?_⟩
  obtain ⟨N0, hN0⟩ := exists_nat_gt (|klScalarDiv c₀ - klScalarDiv c₁| / ε)
  refine ⟨max N0 1, fun n hn _ hMpd ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right N0 1) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hK_lt : |klScalarDiv c₀ - klScalarDiv c₁| < (n : ℝ) * ε := (div_lt_iff₀ hε).mp
    (lt_of_lt_of_le hN0 (Nat.cast_le.mpr (le_trans (le_max_left N0 1) hn)))
  rw [show ∑ i : Fin n, klScalarDiv (hMpd.1.eigenvalues i) =
    2 * klDivOne (diagTwoTail c₀ c₁ n) from by rw [klDivOne_eq_sum_eigenvalues hMpd]; ring]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.succ_le_iff.mp hn1).ne'
  have hlog : Real.log (diagTwoTail c₀ c₁ (m + 1)).det = Real.log c₀ + (m : ℝ) * Real.log c₁ := by
    rw [diagTwoTail, Matrix.det_diagonal, Fin.prod_univ_succ]
    simp only [Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.succ_ne_zero,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [Real.log_mul hc₀.ne' (pow_ne_zero m hc₁.ne'), Real.log_pow]
  have htr : (diagTwoTail c₀ c₁ (m + 1))⁻¹.trace = c₀⁻¹ + (m : ℝ) * c₁⁻¹ := by
    rw [diagTwoTail_inv hc₀.ne' hc₁.ne', diagTwoTail, Matrix.trace_diagonal, Fin.sum_univ_succ]
    simp [Fin.val_succ]
  rw [show 2 * klDivOne (diagTwoTail c₀ c₁ (m + 1)) =
      klScalarDiv c₀ + (m : ℝ) * klScalarDiv c₁ by
      rw [klDivOne_eq_closed_form (diagTwoTail_posDef hc₀ hc₁ (m + 1)), hlog, htr,
        klScalarDiv_def, klScalarDiv_def]; push_cast; ring,
    show (m : ℝ) = ((m + 1 : ℕ) : ℝ) - 1 by push_cast; ring,
    show ((m + 1 : ℕ) : ℝ)⁻¹ * (klScalarDiv c₀ + (((m + 1 : ℕ) : ℝ) - 1) * klScalarDiv c₁) -
        klScalarDiv c₁ = ((m + 1 : ℕ) : ℝ)⁻¹ * (klScalarDiv c₀ - klScalarDiv c₁) by
      field_simp [hn_pos.ne']; ring,
    abs_mul, abs_of_pos (inv_pos.mpr hn_pos)]
  exact (mul_le_mul_of_nonneg_left le_rfl (inv_nonneg.mpr hn_pos.le)).trans_lt
    ((inv_mul_lt_iff₀ hn_pos).mpr hK_lt)

private lemma eigInvSubOnePowerSum_two_diagWitness (n : ℕ) :
    eigInvSubOnePowerSum 2 (diagTwoTail 2 3 n) ≤ (n : ℝ) * (4 / 9 : ℝ) := by
  have hpd := diagTwoTail_posDef (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 3) n
  have hsq : ((diagTwoTail 2 3 n)⁻¹ - 1) ^ 2 = diagTwoTail (1 / 4 : ℝ) (4 / 9 : ℝ) n := by
    rw [diagTwoTail_inv (by norm_num) (by norm_num),
      show diagTwoTail (2 : ℝ)⁻¹ (3 : ℝ)⁻¹ n - 1 = diagTwoTail (-1 / 2 : ℝ) (-2 / 3 : ℝ) n by
        ext i j; by_cases hij : i = j
        · subst hij; simp only [diagTwoTail, Matrix.sub_apply, Matrix.diagonal_apply_eq,
            Matrix.one_apply_eq]; split_ifs <;> norm_num
        · simp [diagTwoTail, hij],
      sq]; dsimp only [diagTwoTail]; rw [Matrix.diagonal_mul_diagonal]
    congr 1; ext i; split_ifs <;> norm_num
  have htr : eigInvSubOnePowerSum 2 (diagTwoTail 2 3 n) =
      (((diagTwoTail 2 3 n)⁻¹ - 1) ^ 2).trace := by
    rw [eigInvSubOnePowerSum_eq hpd]
    let U : Matrix (Fin n) (Fin n) ℝ := (hpd.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
    have hU : U * Uᴴ = 1 := by simpa [U, Matrix.star_eq_conjTranspose] using
      Unitary.mul_star_self_of_mem hpd.1.eigenvectorUnitary.prop
    have hU' : Uᴴ * U = 1 := by simpa [U, Matrix.star_eq_conjTranspose] using
      Unitary.star_mul_self_of_mem hpd.1.eigenvectorUnitary.prop
    have hM_eq : diagTwoTail 2 3 n = U * Matrix.diagonal hpd.1.eigenvalues * Uᴴ := by
      simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Matrix.mul_assoc] using
        hpd.1.spectral_theorem
    let d : Fin n → ℝ := fun i ↦ (hpd.1.eigenvalues i)⁻¹ - 1
    have hdiff : (diagTwoTail 2 3 n)⁻¹ - 1 = U * Matrix.diagonal d * Uᴴ := by
      have hMinv : (diagTwoTail 2 3 n)⁻¹ =
          U * Matrix.diagonal (fun i ↦ (hpd.1.eigenvalues i)⁻¹) * Uᴴ := by
        refine Matrix.inv_eq_right_inv ?_
        have hD : Matrix.diagonal hpd.1.eigenvalues *
            Matrix.diagonal (fun i ↦ (hpd.1.eigenvalues i)⁻¹) = 1 := by
          rw [Matrix.diagonal_mul_diagonal]; ext i j
          by_cases hij : i = j <;> simp [hij, (hpd.eigenvalues_pos _).ne', Matrix.one_apply]
        calc diagTwoTail 2 3 n * (U * Matrix.diagonal (fun i ↦ (hpd.1.eigenvalues i)⁻¹) * Uᴴ)
            = U * (Matrix.diagonal hpd.1.eigenvalues * (Uᴴ * U) *
                Matrix.diagonal (fun i ↦ (hpd.1.eigenvalues i)⁻¹)) * Uᴴ := by
              nth_rw 1 [hM_eq]; simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hU', Matrix.mul_one, hD, Matrix.mul_one, hU]
      rw [hMinv, show (1 : Matrix (Fin n) (Fin n) ℝ) = U * 1 * Uᴴ by rw [Matrix.mul_one, hU],
        ← Matrix.sub_mul, ← Matrix.mul_sub]; congr 2; ext i j
      by_cases hij : i = j <;> simp [d, hij]
    have hsq_eq : ((diagTwoTail 2 3 n)⁻¹ - 1) ^ 2 = U * Matrix.diagonal (fun i ↦ d i ^ 2) * Uᴴ := by
      rw [sq, hdiff]
      calc (U * Matrix.diagonal d * Uᴴ) * (U * Matrix.diagonal d * Uᴴ)
          = U * (Matrix.diagonal d * (Uᴴ * U) * Matrix.diagonal d) * Uᴴ := by
            simp [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun i ↦ d i ^ 2) * Uᴴ := by
            rw [hU', Matrix.mul_one, Matrix.diagonal_mul_diagonal]
            congr 2; ext i j; by_cases hij : i = j <;> simp [hij, sq]
    rw [hsq_eq, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU', Matrix.one_mul,
      Matrix.trace_diagonal]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [Real.rpow_two, sq_abs, d]
  rw [htr, hsq, diagTwoTail, Matrix.trace_diagonal]
  exact (Finset.sum_le_sum (g := fun _ : Fin n ↦ (4 / 9 : ℝ))
    fun i _ ↦ by split_ifs <;> norm_num).trans_eq (by simp)

private lemma assumptionII_diagWitness : AssumptionII (fun n ↦ {diagTwoTail 2 3 n}) := by
  rw [assumptionII_def]; refine ⟨1, one_pos, 4 / 9, by norm_num, 1, fun n hn M hM ↦ ?_⟩; subst hM
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [show (1 + 1 : ℝ) = 2 by norm_num]
  exact (mul_le_mul_of_nonneg_left (eigInvSubOnePowerSum_two_diagWitness n)
    (inv_nonneg.mpr hn_pos.le)).trans_eq (by rw [← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul])

private lemma assumptionI_diagTwoThree :
    AssumptionI (fun (_ : Unit) n ↦ diagTwoTail 2 3 n) (fun _ ↦ klScalarDiv 3) :=
  assumptionI_diagTwoTail (by norm_num) (by norm_num) (by norm_num)

private lemma assumptionIII_diagTwoThree :
    AssumptionIII (fun (_ : Unit) n ↦ diagTwoTail 2 3 n) (fun _ ↦ klScalarDiv 4) := by
  have h1M_eq : (fun (_ : Unit) n ↦ 1 + diagTwoTail 2 3 n) =
      fun (_ : Unit) n ↦ diagTwoTail 3 4 n := by
    funext _; ext n i j; by_cases hij : i = j
    · subst hij; simp [diagTwoTail]; split_ifs <;> norm_num
    · simp [diagTwoTail, hij]
  rw [assumptionIII_def]
  refine ⟨fun _ n ↦ diagTwoTail_posDef (by norm_num) (by norm_num) n, ?_⟩
  simpa [h1M_eq] using
    assumptionI_diagTwoTail (c₀ := 3) (c₁ := 4) (by norm_num) (by norm_num) (by norm_num)

/-- **Unconditional non-degenerate joint non-vacuity witness (`headline_nonvacuity`)**:
instantiates `a = 1 / 2`, `α = 1 / 4`, `fK ω = poissonKernel (1 / 2) ω + 1 / 2` (with
non-diagonal AR(1) correlation `ar1CovMatrix 2 (1 / 2) 0 1 = 1 / 2 ≠ 0` and strictly positive
`stationaryFFactor`), AND a non-scalar commuting diagonal matrix sequence `diag(2, 3, ..., 3)`
witnessing `theorem_1_inner_bound`, `repaired_theorem_2`, `remark_2_core_class`,
`repaired_proposition_1_enlargement`, `repaired_proposition_1_eq`, `repaired_corollary_2`,
`repaired_corollary_3`, `theorem_3_lower`, `theorem_3_upper`, and `corollary_1`. -/
theorem headline_nonvacuity :
    let a : ℝ := 1 / 2
    let α : ℝ := 1 / 4
    let fS : ℝ → ℝ := poissonKernel a
    let fK : ℝ → ℝ := fun ω ↦ poissonKernel a ω + 1 / 2
    let S_ar1 : ∀ n, Matrix (Fin n) (Fin n) ℝ := fun n ↦ ar1CovMatrix n a
    let 𝒮_ar1 : ∀ n, Set (Matrix (Fin n) (Fin n) ℝ) :=
      fun n ↦ {ar1CovMatrix n a, Matrix.realToeplitzSymbol n fK}
    let M : ∀ n, Matrix (Fin n) (Fin n) ℝ :=
      fun n ↦ Matrix.diagonal (fun i : Fin n ↦ if i.val = 0 then (2 : ℝ) else 3)
    let 𝒱 : ∀ n, Set (Matrix (Fin n) (Fin n) ℝ) := fun n ↦ repairedCommClass (M n) 1
    let 𝒮_diag : ∀ n, Set (Matrix (Fin n) (Fin n) ℝ) := fun n ↦ repairedSignalCommClass (M n) 1
    ar1CovMatrix 2 a 0 1 = 1 / 2 ∧ ar1CovMatrix 2 a 0 1 ≠ 0 ∧ 0 < stationaryFFactor fS fK ∧
    SignalLRTRateClass α S_ar1 𝒮_ar1
      (fun n ↦ acceptRegion (1 + S_ar1 n) (klDivOne (1 + S_ar1 n) - mu0 α (1 + S_ar1 n))) ∧
    SignalMinimaxRateClass α S_ar1 𝒮_ar1 ∧ M 2 0 0 ≠ M 2 1 1 ∧
    LRTRateClass α M 𝒱 (fun n ↦ acceptRegion (M n) (klDivOne (M n) - mu0 α (M n))) ∧
    MinimaxRateClass α M 𝒱 ∧
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (simpleMissProb α (M n)))
      atTop (𝓝 (-klScalarDiv 3 / 2)) ∧
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (minimaxMissProb α (𝒱 n)))
      atTop (𝓝 (-klScalarDiv 3 / 2)) ∧
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (minimaxMissProb α (𝒱 n ∪ {M n})))
      atTop (𝓝 (-klScalarDiv 3 / 2)) ∧
    SignalLRTRateClass α M 𝒮_diag
      (fun n ↦ acceptRegion (1 + M n) (klDivOne (1 + M n) - mu0 α (1 + M n))) ∧
    SignalMinimaxRateClass α M 𝒮_diag ∧
    (0 < simpleMissProb α (M 2) ∧
      -(klDivOne (M 2) + Real.binEntropy α) / (1 - α) ≤ Real.log (simpleMissProb α (M 2)) ∧
      Real.log (simpleMissProb α (M 2)) ≤ -klDivOne (M 2) + mu0 α (M 2) ∧
      mu0 α (M 2) ≤ (3 * (4 / 9 : ℝ) * (2 : ℝ) / α) ^ (1 / 2 : ℝ)) := by
  intro a α fS fK S_ar1 𝒮_ar1 M 𝒱 𝒮_diag
  have ha0 : (0 : ℝ) ≤ a := by norm_num [a]
  have ha1 : a < 1 := by norm_num [a]
  have hα0 : (0 : ℝ) < α := by norm_num [α]
  have hα1 : α < 1 := by norm_num [α]
  have har1_01 : ar1CovMatrix 2 a 0 1 = 1 / 2 := by
    rw [ar1CovMatrix_def, Matrix.of_apply]; norm_num [a]
  have har1_ne : ar1CovMatrix 2 a 0 1 ≠ 0 := by rw [har1_01]; norm_num
  have hfK_int : IntegrableOn fK (Set.Icc (-Real.pi) Real.pi) volume :=
    (integrableOn_poissonKernel ha0 ha1).add (continuousOn_const.integrableOn_compact isCompact_Icc)
  have hevenK : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, fK (-ω) = fK ω := fun ω _ ↦ by
    dsimp [fK]; rw [poissonKernel_neg]
  have hbndK : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi,
      fK ω ∈ Set.Icc ((1 - a) / (1 + a) + 1 / 2) ((1 + a) / (1 - a) + 1 / 2) := fun ω _ ↦ by
    have hpk := (poissonKernel_mem_Icc ha0 ha1 ω).1
    dsimp only [fK]; exact ⟨by linarith [hpk.1], by linarith [hpk.2]⟩
  have hmK : 0 < (1 - a) / (1 + a) + 1 / 2 := by linarith [(poissonKernel_mem_Icc ha0 ha1 0).2]
  have hfK_nn : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, 0 ≤ fK ω :=
    fun ω hω ↦ hmK.le.trans (hbndK ω hω).1
  have hposK : ∀ n, (Matrix.realToeplitzSymbol n fK).PosDef :=
    fun _ ↦ posDef_realToeplitzSymbol_of_bounds hmK hfK_int hbndK
  have hstat_pos : 0 < stationaryFFactor fS fK := by
    rw [stationaryFFactor_def]
    have harg_ge (ω : ℝ) : 1 + 1 / 96 ≤ 1 + fS ω * (fK ω - fS ω) / (1 + fS ω) ^ 2 := by
      have hpk := (poissonKernel_mem_Icc ha0 ha1 ω).1
      have hlo : (1 / 3 : ℝ) ≤ fS ω := by dsimp only [fS, a] at hpk ⊢; linarith [hpk.1]
      have hhi : fS ω ≤ 3 := by dsimp only [fS, a] at hpk ⊢; linarith [hpk.2]
      rw [show fK ω - fS ω = 1 / 2 by dsimp [fK, fS]; ring]
      have hden : (1 + fS ω) ^ 2 ≤ 16 := by nlinarith
      linarith [show (1 / 96 : ℝ) ≤ fS ω * (1 / 2) / 16 by linarith,
        div_le_div_of_nonneg_left (show 0 ≤ fS ω * (1 / 2) by positivity) (by positivity) hden]
    have hcS := continuous_poissonKernel ha0 ha1
    have hc_inner : Continuous fun ω ↦ 1 + fS ω * (fK ω - fS ω) / (1 + fS ω) ^ 2 := by
      refine continuous_const.add (Continuous.div (hcS.mul ((hcS.add continuous_const).sub hcS))
        ((continuous_const.add hcS).pow 2) fun ω ↦ ?_)
      change ((1 : ℝ) + fS ω) ^ 2 ≠ 0
      have hpos :=
        lt_of_lt_of_le (poissonKernel_mem_Icc ha0 ha1 0).2 (poissonKernel_mem_Icc ha0 ha1 ω).1.1
      positivity
    have hmono := setIntegral_mono_on
      (continuousOn_const.integrableOn_compact isCompact_Icc :
        IntegrableOn (fun _ : ℝ ↦ Real.log (1 + 1 / 96)) (Set.Icc (-Real.pi) Real.pi) volume)
      ((hc_inner.log fun ω ↦ by linarith [harg_ge ω]).continuousOn.integrableOn_compact
        isCompact_Icc)
      measurableSet_Icc fun ω _ ↦ Real.log_le_log (by norm_num) (harg_ge ω)
    rw [show ∫ _ω in Set.Icc (-Real.pi) Real.pi, Real.log (1 + 1 / 96) =
        2 * Real.pi * Real.log (1 + 1 / 96) by
      rw [setIntegral_const, smul_eq_mul, MeasureTheory.measureReal_def, Real.volume_Icc,
        ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]; ring] at hmono
    exact lt_of_lt_of_le (mul_pos Real.two_pi_pos (Real.log_pos (by norm_num))) hmono
  obtain ⟨_, _, _, _, hLRT_ar1, hMM_ar1⟩ :=
    example_2_ar1_zhang_poor_singleton ha0 ha1 hα0 hα1 hfK_int hevenK hfK_nn hposK hstat_pos.le
  have hM_ne : M 2 0 0 ≠ M 2 1 1 := by simp [M]
  have hI_M := assumptionI_diagTwoThree
  have hII_M : AssumptionII (fun n ↦ {M n}) := assumptionII_diagWitness
  have hM_pd : ∀ n, (M n).PosDef := diagTwoTail_posDef (by norm_num) (by norm_num)
  have hmem_𝒱 : ∀ n, M n ∈ 𝒱 n := fun n ↦ mem_repairedCommClass_self (hM_pd n) le_rfl
  have hcompat_𝒱 : ∀ n, ∀ V ∈ 𝒱 n, V.PosDef ∧ (1 + V⁻¹ - (M n)⁻¹).PosDef := fun n V hV ↦ by
    dsimp only [𝒱] at hV; rw [repairedCommClass_def] at hV; exact ⟨hV.1, hV.2.2.1⟩
  have hf_𝒱 : ∀ δ > 0, ∀ᶠ n in atTop, ∀ V ∈ 𝒱 n, fFactor (M n) V ≤ Real.exp (δ * (n : ℝ)) :=
    fun δ hδ ↦ Eventually.of_forall fun n V hV ↦ by
      dsimp only [𝒱] at hV; rw [repairedCommClass_def] at hV
      exact hV.2.2.2.trans (Real.one_le_exp (mul_nonneg hδ.le (Nat.cast_nonneg n)))
  obtain ⟨hLRT_thm1, _⟩ := theorem_1_inner_bound hα0 hα1 hI_M hII_M hmem_𝒱 hcompat_𝒱 hf_𝒱
  obtain ⟨_, hMM_thm2⟩ := repaired_theorem_2 hα0 hα1 hI_M hII_M hmem_𝒱
    (fun n V hV ↦ by
      dsimp only [𝒱] at hV; rw [repairedCommClass_def] at hV; exact ⟨hV.1, hV.2.1, hV.2.2.1⟩)
    fun δ hδ ↦ Eventually.of_forall fun n V hV ↦ by
      dsimp only [𝒱] at hV; rw [repairedCommClass_def] at hV
      obtain ⟨Q, hQ, lam, nu, hQM, hQV⟩ :=
        (Matrix.exists_mem_orthogonalGroup_diagonal_pair_iff_commute
          (Matrix.isHermitian_iff_isSymm.mp (hM_pd n).1)
          (Matrix.isHermitian_iff_isSymm.mp hV.1.1)).mpr hV.2.1
      have hf := fFactor_of_orthogonal_diag (hM_pd n) hV.1 hQ hQM hQV
      have hpos := hf.1.mp hV.2.2.1; refine ⟨Q, hQ, lam, nu, hQM, hQV, hpos, ?_⟩
      rw [← hf.2 hpos]
      exact hV.2.2.2.trans (Real.one_le_exp (mul_nonneg hδ.le (Nat.cast_nonneg n)))
  obtain ⟨_, _, _, _⟩ := remark_2_core_class hα0 hα1 hI_M hII_M
  obtain ⟨_, _⟩ := repaired_proposition_1_enlargement hα0 hα1 hI_M hII_M hcompat_𝒱 hf_𝒱
  obtain ⟨hlim_s, hlim_m, hlim_u⟩ :=
    repaired_proposition_1_eq hα0 hα1 hI_M hII_M hmem_𝒱 hcompat_𝒱 hf_𝒱
  have hIII_M := assumptionIII_diagTwoThree
  have hmem_𝒮 : ∀ n, M n ∈ 𝒮_diag n := fun n ↦ mem_repairedSignalCommClass_self (hM_pd n) le_rfl
  have hcomm_𝒮 : ∀ n, ∀ V ∈ 𝒮_diag n, V.PosDef ∧ Commute (M n) V := fun n V hV ↦ by
    dsimp only [𝒮_diag] at hV; rw [repairedSignalCommClass_def] at hV; exact ⟨hV.1, hV.2.1⟩
  have ht_𝒮 : ∀ δ > 0, ∀ᶠ n in atTop, ∀ V ∈ 𝒮_diag n,
      Real.exp (-(δ * (n : ℝ))) ≤ tFactor (M n) V :=
    fun δ hδ ↦ Eventually.of_forall fun n V hV ↦ by
      dsimp only [𝒮_diag] at hV; rw [repairedSignalCommClass_def] at hV
      exact (Real.exp_le_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) n])).trans hV.2.2
  have heig_𝒮 : ∀ δ > 0, ∀ᶠ n in atTop, ∀ V ∈ 𝒮_diag n,
      ∃ Q ∈ Matrix.orthogonalGroup (Fin n) ℝ, ∃ mu nu : Fin n → ℝ,
        Qᵀ * M n * Q = Matrix.diagonal mu ∧ Qᵀ * V * Q = Matrix.diagonal nu ∧
        Real.exp (-(δ * (n : ℝ))) ≤
          ∏ i : Fin n, (1 + (nu i - mu i) * mu i / (1 + mu i) ^ 2) := by
    intro δ hδ; refine Eventually.of_forall fun n V hV ↦ ?_
    dsimp only [𝒮_diag] at hV; rw [repairedSignalCommClass_def] at hV
    obtain ⟨Q, hQ, mu, nu, hQM, hQV⟩ :=
      (Matrix.exists_mem_orthogonalGroup_diagonal_pair_iff_commute
        (Matrix.isHermitian_iff_isSymm.mp (hM_pd n).1)
        (Matrix.isHermitian_iff_isSymm.mp hV.1.1)).mpr hV.2.1
    refine ⟨Q, hQ, mu, nu, hQM, hQV, ?_⟩
    rw [← tFactor_of_orthogonal_diag (posDef_one_add_of_posSemidef (hM_pd n).posSemidef)
      (posDef_one_add_of_posSemidef hV.1.posSemidef) hQ hQM hQV
      (posDef_one_add_one_add_inv_sub_inv (hM_pd n).posSemidef hV.1.posSemidef)]
    exact (Real.exp_le_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) n])).trans hV.2.2
  obtain ⟨hLRT_cor2, _⟩ := repaired_corollary_2 hα0 hα1 hIII_M hmem_𝒮
    (fun n V hV ↦ (hcomm_𝒮 n V hV).1) ht_𝒮
  obtain ⟨_, hMM_cor3⟩ := repaired_corollary_3 hα0 hα1 hIII_M hmem_𝒮 hcomm_𝒮 heig_𝒮
  obtain ⟨hthm3_pos, hthm3_lo⟩ := theorem_3_lower hα0.le hα1 (hM_pd 2)
  have hthm3_up := theorem_3_upper hα0 hα1 (hM_pd 2)
  have hcor1 := corollary_1 hα0 hα1 (hM_pd 2) (by norm_num : (1 : ℝ) < 2) le_rfl
    (Cp := 4 / 9)
    (by
      have h2 := eigInvSubOnePowerSum_two_diagWitness 2
      calc (2 : ℝ)⁻¹ * eigInvSubOnePowerSum 2 (M 2)
          ≤ (2 : ℝ)⁻¹ * ((2 : ℝ) * (4 / 9 : ℝ)) := mul_le_mul_of_nonneg_left h2 (by norm_num)
        _ = 4 / 9 := by norm_num)
  refine ⟨har1_01, har1_ne, hstat_pos, hLRT_ar1, hMM_ar1, hM_ne, hLRT_thm1, hMM_thm2,
    hlim_s, hlim_m, hlim_u, hLRT_cor2, hMM_cor3, hthm3_pos, hthm3_lo, hthm3_up, hcor1⟩

end Papers.arxiv_2104_06355

end
