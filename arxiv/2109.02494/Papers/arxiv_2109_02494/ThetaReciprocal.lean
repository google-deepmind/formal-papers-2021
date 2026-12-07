module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Grohs, Lukas Liehr, "Stable Gabor
   phase retrieval in Gaussian shift-invariant spaces via biorthogonality", arXiv:2109.02494v4,
   https://arxiv.org/abs/2109.02494, DOI: https://doi.org/10.1007/s00365-023-09629-1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.TorusHeatMonotonicity
public import Papers.arxiv_2109_02494.Defs
public import TauCeti.Analysis.SpecialFunctions.Gaussian.LatticeSum

import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.Analysis.SpecialFunctions.Gaussian.PoissonSummation

/-!
# Jacobi Theta Bounds and Reciprocal Theta Identities

Section 2.2 real-axis Jacobi theta bounds and Janssen--Whittaker--Watson reciprocal theta
expansion (`arXiv:2109.02494v4`).

## Main declarations
`jacobiTheta3_eq_gaussianLatticeSum`, `jacobiTheta3_re_eq_gaussianLatticeSum2Pi`,
`jacobiTheta3_real_im`, `jacobiTheta3_real_re_pos`, `jacobiTheta3_real_ne_zero`,
`jacobiTheta3_real_min_max`, `continuous_jacobiTheta3_real`,
`jacobiTheta3_zero_le_one_add_integral`, `thetaReciprocalXi_ne_zero`,
`thetaReciprocalCoeff_bound`, `summable_norm_thetaReciprocalCoeff`,
`hasSum_thetaReciprocalCoeff_mul_exp`, `hasSum_thetaReciprocalCoeff_mul_exp_pi`.

## Source correspondence
Section 2.2 (`subsection:gaussian_generators`: `\label{theta_identity_1}`..`3`), Section 3.2
(`cor:tensor_stability`), Appendix C (`lma:expl_decay`),
Appendix D (`lma:spectrogram_factorization`).
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2109_02494

open MeasureTheory Complex Filter Set
open scoped Real

/-! ### 1. Real-Axis Jacobi Theta, Gaussian Lattice Sums, and Janssen Bounds -/

private lemma summable_pow_natAbs_sq {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    Summable fun n : ℤ ↦ c ^ (n.natAbs ^ 2) := by
  have hnat : Summable fun n : ℕ ↦ c ^ (n ^ 2) :=
    (summable_geometric_of_lt_one hc0 hc1).of_nonneg_of_le (fun _ ↦ pow_nonneg hc0 _) fun n ↦
      pow_le_pow_of_le_one hc0 hc1.le (Nat.le_self_pow two_ne_zero n)
  rw [summable_int_iff_summable_nat_and_neg]
  exact ⟨by simpa [Int.natAbs_natCast] using hnat, by simpa [Int.natAbs_neg] using hnat⟩

private lemma two_mul_I_mul_ofReal (n : ℤ) (x : ℝ) :
    2 * (n : ℂ) * Complex.I * (x : ℂ) = ((2 * (n : ℝ) * x : ℝ) : ℂ) * Complex.I := by
  push_cast; ring

private lemma norm_ofReal_mul_exp_two_I (a : ℝ) (n : ℤ) (x : ℝ) :
    ‖(a : ℂ) * Complex.exp (2 * (n : ℂ) * Complex.I * (x : ℂ))‖ = ‖a‖ := by
  rw [norm_mul, two_mul_I_mul_ofReal, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real]

private lemma summable_jacobiTheta3_real_term {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (x : ℝ) :
    Summable fun n : ℤ ↦
      ((c ^ (n.natAbs ^ 2) : ℝ) : ℂ) * Complex.exp (2 * (n : ℂ) * Complex.I * (x : ℂ)) := by
  refine (summable_pow_natAbs_sq hc0.le hc1).of_norm_bounded fun n ↦ ?_
  rw [norm_ofReal_mul_exp_two_I, Real.norm_of_nonneg (pow_nonneg hc0.le _)]

private lemma jacobiTheta3_real_re_eq_cos {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (x : ℝ) :
    (jacobiTheta3 (x : ℂ) c).re =
      ∑' n : ℤ, c ^ (n.natAbs ^ 2) * Real.cos (2 * (n : ℝ) * x) := by
  rw [jacobiTheta3_def, Complex.re_tsum (summable_jacobiTheta3_real_term hc0 hc1 x)]
  refine tsum_congr fun n ↦ ?_
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    two_mul_I_mul_ofReal, Complex.exp_ofReal_mul_I_re]

/-- On the real axis for `c ∈ (0, 1)`, `jacobiTheta3 (x : ℂ) c` equals the rescaled
`Real.gaussianLatticeSum (x / Real.pi) s` with width `s = √(-log c / (2π²))`. -/
theorem jacobiTheta3_eq_gaussianLatticeSum {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (x : ℝ) :
    jacobiTheta3 (x : ℂ) c =
      ((Real.sqrt (Real.pi / (-Real.log c)) *
        Real.gaussianLatticeSum (x / Real.pi)
          (Real.sqrt (-Real.log c / (2 * Real.pi ^ 2))) : ℝ) : ℂ) := by
  have hlog : 0 < -Real.log c := neg_pos.mpr (Real.log_neg hc0 hc1)
  have hlog_ne : Real.log c ≠ 0 := (Real.log_neg hc0 hc1).ne
  set s : ℝ := Real.sqrt (-Real.log c / (2 * Real.pi ^ 2))
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (div_pos hlog (by positivity))
  have hs_sq : 2 * Real.pi ^ 2 * s ^ 2 = -Real.log c := by
    rw [Real.sq_sqrt (by positivity)]; field_simp [Real.pi_ne_zero]
  have him : (jacobiTheta3 (x : ℂ) c).im = 0 := by
    refine Complex.conj_eq_iff_im.mp ?_
    rw [jacobiTheta3_def, Complex.conj_tsum, ← (Equiv.neg ℤ).tsum_eq]
    refine tsum_congr fun n ↦ ?_
    simp only [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_ofNat, Complex.conj_I,
      Int.cast_neg, Equiv.neg_apply, Int.natAbs_neg, map_neg, map_intCast]
    congr 2; ring
  have hsum_eq : (∑' n : ℤ, Real.exp (-2 * Real.pi ^ 2 * s ^ 2 * (n : ℝ) ^ 2) *
      Real.cos (2 * Real.pi * (n : ℝ) * (x / Real.pi))) = (jacobiTheta3 (x : ℂ) c).re := by
    rw [jacobiTheta3_real_re_eq_cos hc0 hc1 x]; refine tsum_congr fun n ↦ ?_
    have hnsq : ((n.natAbs ^ 2 : ℕ) : ℝ) = (n : ℝ) ^ 2 := by
      rw [← Int.cast_natCast (n.natAbs ^ 2),
        show ((n.natAbs ^ 2 : ℕ) : ℤ) = n ^ 2 by rw [Nat.cast_pow, Int.natCast_natAbs, sq_abs],
        Int.cast_pow]
    rw [show -2 * Real.pi ^ 2 * s ^ 2 * (n : ℝ) ^ 2 = ((n.natAbs ^ 2 : ℕ) : ℝ) * Real.log c by
        rw [hnsq]; linear_combination -(n : ℝ) ^ 2 * hs_sq,
      Real.exp_nat_mul, Real.exp_log hc0,
      show 2 * Real.pi * (n : ℝ) * (x / Real.pi) = 2 * (n : ℝ) * x by
        field_simp [Real.pi_ne_zero]]
  have hpre : Real.sqrt (Real.pi / (-Real.log c)) * (Real.sqrt (2 * Real.pi) * |s|) = 1 := by
    rw [abs_of_pos hs_pos, ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity),
      show Real.pi / (-Real.log c) * (2 * Real.pi * (-Real.log c / (2 * Real.pi ^ 2))) = 1 by
        field_simp [Real.pi_ne_zero, hlog_ne], Real.sqrt_one]
  refine Complex.ext ?_ him
  rw [Complex.ofReal_re, Real.gaussianLatticeSum_eq_fourier (x / Real.pi) s, hsum_eq,
    ← mul_assoc, hpre, one_mul]

/-- On the real axis for `c ∈ (0, 1)`, `(jacobiTheta3 (x : ℂ) c).re` equals
`√(π / (-log c)) * UnitAddTorus.gaussianLatticeSum2Pi (-4 * log c)⁻¹ (2 * x)`. -/
theorem jacobiTheta3_re_eq_gaussianLatticeSum2Pi {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (x : ℝ) :
    (jacobiTheta3 (x : ℂ) c).re =
      Real.sqrt (Real.pi / (-Real.log c)) *
        UnitAddTorus.gaussianLatticeSum2Pi (-4 * Real.log c)⁻¹ (2 * x) := by
  have hlog : 0 < -Real.log c := neg_pos.mpr (Real.log_neg hc0 hc1)
  have hlog_ne : Real.log c ≠ 0 := (Real.log_neg hc0 hc1).ne
  have hre := congrArg Complex.re (jacobiTheta3_eq_gaussianLatticeSum hc0 hc1 x)
  rw [Complex.ofReal_re] at hre
  rw [hre, Real.gaussianLatticeSum_def, UnitAddTorus.gaussianLatticeSum2Pi_def,
    ← (Equiv.neg ℤ).tsum_eq]
  congr 1; refine tsum_congr fun k ↦ ?_
  simp only [Equiv.neg_apply, Int.cast_neg]; congr 1
  rw [Real.sq_sqrt (by positivity)]; field_simp [Real.pi_ne_zero, hlog_ne]; ring

/-- For `c ∈ (0, 1)` and real `x`, `jacobiTheta3 (x : ℂ) c` has zero imaginary part. -/
theorem jacobiTheta3_real_im {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (x : ℝ) :
    (jacobiTheta3 (x : ℂ) c).im = 0 := by
  rw [jacobiTheta3_eq_gaussianLatticeSum hc0 hc1 x, Complex.ofReal_im]

/-- For `c ∈ (0, 1)` and real `x`, `(jacobiTheta3 (x : ℂ) c).re` is strictly positive. -/
theorem jacobiTheta3_real_re_pos {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (x : ℝ) :
    0 < (jacobiTheta3 (x : ℂ) c).re := by
  have hlog : 0 < -Real.log c := neg_pos.mpr (Real.log_neg hc0 hc1)
  rw [jacobiTheta3_re_eq_gaussianLatticeSum2Pi hc0 hc1 x]
  exact mul_pos (Real.sqrt_pos.mpr (div_pos Real.pi_pos hlog))
    (UnitAddTorus.gaussianLatticeSum2Pi_pos (inv_pos.mpr (by linarith)) (2 * x))

/-- For `c ∈ (0, 1)` and real `x`, `jacobiTheta3 (x : ℂ) c` is nonzero. -/
theorem jacobiTheta3_real_ne_zero {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (x : ℝ) :
    jacobiTheta3 (x : ℂ) c ≠ 0 :=
  fun h ↦ (jacobiTheta3_real_re_pos hc0 hc1 x).ne' (by rw [h, Complex.zero_re])

/-- Minimum and maximum bounds on $\mathbb{R}$ for the Jacobi theta function with parameter
`c ∈ (0, 1)`: `ϑ_3(π / 2, c) ≤ ϑ_3(x, c) ≤ ϑ_3(0, c)`. -/
theorem jacobiTheta3_real_min_max {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (x : ℝ) :
    (jacobiTheta3 ((Real.pi / 2 : ℝ) : ℂ) c).re ≤ (jacobiTheta3 (x : ℂ) c).re ∧
      (jacobiTheta3 (x : ℂ) c).re ≤ (jacobiTheta3 0 c).re := by
  have hlog : 0 < -Real.log c := neg_pos.mpr (Real.log_neg hc0 hc1)
  set t : ℝ := (-4 * Real.log c)⁻¹
  have ht : 0 < t := inv_pos.mpr (by linarith)
  obtain ⟨y, hy_mem, hy_eq⟩ :=
    (UnitAddTorus.gaussianLatticeSum2Pi_periodic t).exists_mem_Ico₀ Real.two_pi_pos (2 * x)
  obtain ⟨w, hw_mem, hw_eq⟩ : ∃ w ∈ Set.Icc 0 Real.pi,
      UnitAddTorus.gaussianLatticeSum2Pi t (2 * x) = UnitAddTorus.gaussianLatticeSum2Pi t w := by
    by_cases hy_le : y ≤ Real.pi
    · exact ⟨y, ⟨hy_mem.1, hy_le⟩, hy_eq⟩
    · refine ⟨2 * Real.pi - y, ⟨by linarith [hy_mem.2], by linarith⟩, ?_⟩
      have hper := (UnitAddTorus.gaussianLatticeSum2Pi_periodic t (y - 2 * Real.pi)).symm
      rw [sub_add_cancel] at hper
      rw [hy_eq, ← hper, ← UnitAddTorus.gaussianLatticeSum2Pi_neg t (y - 2 * Real.pi)]
      congr 1; ring
  have hanti := (UnitAddTorus.strictAntiOn_gaussianLatticeSum2Pi ht).antitoneOn
  rw [jacobiTheta3_re_eq_gaussianLatticeSum2Pi hc0 hc1 (Real.pi / 2),
    jacobiTheta3_re_eq_gaussianLatticeSum2Pi hc0 hc1 x,
    show (0 : ℂ) = ((0 : ℝ) : ℂ) from Complex.ofReal_zero.symm,
    jacobiTheta3_re_eq_gaussianLatticeSum2Pi hc0 hc1 0,
    show 2 * (Real.pi / 2) = Real.pi by ring, mul_zero, hw_eq]
  exact ⟨mul_le_mul_of_nonneg_left (hanti hw_mem ⟨Real.pi_pos.le, le_rfl⟩ hw_mem.2)
    (Real.sqrt_nonneg _), mul_le_mul_of_nonneg_left
    (hanti ⟨le_rfl, Real.pi_pos.le⟩ hw_mem hw_mem.1) (Real.sqrt_nonneg _)⟩

/-- For `c ∈ (0, 1)`, `x ↦ jacobiTheta3 (x : ℂ) c` is continuous on `ℝ`. -/
theorem continuous_jacobiTheta3_real {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    Continuous fun x : ℝ ↦ jacobiTheta3 (x : ℂ) c := by
  rw [funext (jacobiTheta3_eq_gaussianLatticeSum hc0 hc1)]
  exact Complex.continuous_ofReal.comp (continuous_const.mul
    ((Real.contDiff_gaussianLatticeSum _ (n := 0)).continuous.comp (continuous_id.div_const _)))

/-- Explicit Gaussian upper bound at zero: for `σ > 0` and `β > 0`,
`Re (ϑ_3(0, exp (-β² / (2σ²)))) ≤ 1 + (σ / β) * √(2π)`. -/
theorem jacobiTheta3_zero_le_one_add_integral {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β) :
    (jacobiTheta3 0 (Real.exp (-β ^ 2 / (2 * σ ^ 2)))).re ≤
      1 + (σ / β) * Real.sqrt (2 * Real.pi) := by
  set b : ℝ := β ^ 2 / (2 * σ ^ 2)
  have hb : 0 < b := by positivity
  set c : ℝ := Real.exp (-b)
  have hc0 : 0 < c := Real.exp_pos _
  have hc1 : c < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hb)
  have hre : (jacobiTheta3 0 c).re = ∑' n : ℤ, c ^ (n.natAbs ^ 2) := by
    simpa only [Complex.ofReal_zero, mul_zero, Real.cos_zero, mul_one] using
      jacobiTheta3_real_re_eq_cos hc0 hc1 0
  have hsplit : (∑' n : ℤ, c ^ (n.natAbs ^ 2)) = 1 + 2 * ∑' k : ℕ, c ^ ((k + 1) ^ 2) := by
    rw [tsum_int_eq_zero_add_two_mul_tsum_pnat (fun k ↦ by simp [Int.natAbs_neg])
        (summable_pow_natAbs_sq hc0.le hc1),
      tsum_pnat_eq_tsum_succ (f := fun k : ℕ ↦ c ^ (k : ℤ).natAbs ^ 2)]
    simp only [Int.natAbs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, pow_zero,
      Int.natAbs_natCast, nsmul_eq_mul, Nat.cast_ofNat]
  have hstep : ∀ k : ℕ, c ^ ((k + 1) ^ 2) ≤
      ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), Real.exp (-b * x ^ 2) := fun k ↦ by
    rw [show c ^ ((k + 1) ^ 2) = Real.exp (-b * ((k + 1 : ℕ) : ℝ) ^ 2) by
      dsimp only [c]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring]
    conv_lhs => rw [show Real.exp (-b * ((k + 1 : ℕ) : ℝ) ^ 2) =
      ∫ _ in (k : ℝ)..((k + 1 : ℕ) : ℝ), Real.exp (-b * ((k + 1 : ℕ) : ℝ) ^ 2) by simp]
    refine intervalIntegral.integral_mono_on (by exact_mod_cast Nat.le_succ k)
      intervalIntegrable_const (Continuous.intervalIntegrable (by fun_prop) _ _) fun x hx ↦ ?_
    refine Real.exp_le_exp.mpr ?_; simp only [neg_mul]
    exact neg_le_neg (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (le_trans (Nat.cast_nonneg k) hx.1) hx.2 2) hb.le)
  have htsum_le : (∑' k : ℕ, c ^ ((k + 1) ^ 2)) ≤ ((σ / β) * Real.sqrt (2 * Real.pi)) / 2 := by
    refine Real.tsum_le_of_sum_range_le (fun _ ↦ pow_nonneg hc0.le _) fun K ↦ ?_
    calc (∑ k ∈ Finset.range K, c ^ ((k + 1) ^ 2))
        ≤ ∑ k ∈ Finset.range K, ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), Real.exp (-b * x ^ 2) :=
          Finset.sum_le_sum fun k _ ↦ hstep k
      _ = ∫ x in (0 : ℝ)..(K : ℝ), Real.exp (-b * x ^ 2) := by
          simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_zero] using
            intervalIntegral.sum_integral_adjacent_intervals (a := fun k : ℕ ↦ (k : ℝ))
              (f := fun x : ℝ ↦ Real.exp (-b * x ^ 2)) (n := K) fun k _ ↦
              Continuous.intervalIntegrable (by fun_prop) _ _
      _ ≤ ∫ x in Set.Ioi (0 : ℝ), Real.exp (-b * x ^ 2) := by
          rw [intervalIntegral.integral_of_le (Nat.cast_nonneg K)]
          exact setIntegral_mono_set (integrable_exp_neg_mul_sq hb).integrableOn
            (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
            (Eventually.of_forall fun _ hx ↦ hx.1)
      _ = ((σ / β) * Real.sqrt (2 * Real.pi)) / 2 := by
          rw [integral_gaussian_Ioi b, show Real.pi / b = (σ / β) ^ 2 * (2 * Real.pi) by
              dsimp only [b]; field_simp [hσ.ne', hβ.ne'],
            Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (div_pos hσ hβ).le]
  rw [show Real.exp (-β ^ 2 / (2 * σ ^ 2)) = c by dsimp only [c, b]; rw [neg_div], hre, hsplit]
  linarith

/-! ### 2. Janssen--Whittaker--Watson Reciprocal Theta Identities -/

private noncomputable def unnormRecipCoeff (c : ℝ) (n : ℤ) : ℝ :=
  (n.negOnePow : ℝ) * 2 *
    ∑' m : ℕ, (-1 : ℝ) ^ m *
      c ^ (((m : ℝ) + 1 / 2) * (2 * (n.natAbs : ℝ) + (m : ℝ) + 1 / 2))

private lemma thetaReciprocalCoeff_eq_div (c : ℝ) (n : ℤ) :
    thetaReciprocalCoeff c n = unnormRecipCoeff c n / thetaReciprocalXi c := by
  rw [thetaReciprocalCoeff_def, unnormRecipCoeff]; ring

private lemma c_rpow_eq_q_pow {c : ℝ} (hc0 : 0 < c) {x : ℝ} {k : ℕ} (hx : 4 * x = (k : ℝ)) :
    c ^ x = (c ^ (1 / 4 : ℝ)) ^ k := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hc0.le]; congr 1; linarith

private lemma summable_c_half_sq {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    Summable fun m : ℕ ↦ c ^ (((m : ℝ) + 1 / 2) ^ 2) := by
  set q : ℝ := c ^ (1 / 4 : ℝ)
  have hq0 : 0 < q := Real.rpow_pos_of_pos hc0 (1 / 4)
  have hq1 : q < 1 := Real.rpow_lt_one hc0.le hc1 (by norm_num)
  refine (summable_geometric_of_lt_one hq0.le hq1).of_nonneg_of_le
    (fun _ ↦ Real.rpow_nonneg hc0.le _) fun m ↦ ?_
  rw [c_rpow_eq_q_pow hc0 (k := (2 * m + 1) ^ 2) (by push_cast; ring)]
  exact pow_le_pow_of_le_one hq0.le hq1.le (by nlinarith)

private lemma summable_unnormRecipCoeff_inner {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (n : ℤ) :
    Summable fun m : ℕ ↦
      (-1 : ℝ) ^ m * c ^ (((m : ℝ) + 1 / 2) * (2 * (n.natAbs : ℝ) + (m : ℝ) + 1 / 2)) := by
  refine (summable_c_half_sq hc0 hc1).of_norm_bounded fun m ↦ ?_
  rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    Real.norm_of_nonneg (Real.rpow_nonneg hc0.le _)]
  exact Real.rpow_le_rpow_of_exponent_ge hc0 hc1.le (by
    have hnn : 0 ≤ 2 * ((m : ℝ) + 1 / 2) * (n.natAbs : ℝ) := by positivity
    nlinarith)

private lemma abs_unnormRecipCoeff_le {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (n : ℤ) :
    |unnormRecipCoeff c n| ≤
      2 * c ^ (n.natAbs : ℝ) * ∑' m : ℕ, c ^ (((m : ℝ) + 1 / 2) ^ 2) := by
  have hsign : |(n.negOnePow : ℝ)| = 1 := by simp [Int.coe_negOnePow]
  rw [unnormRecipCoeff, abs_mul, abs_mul, hsign, one_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hsum_m := summable_unnormRecipCoeff_inner hc0 hc1 n
  have hterm_le : ∀ m : ℕ,
      ‖(-1 : ℝ) ^ m * c ^ (((m : ℝ) + 1 / 2) * (2 * (n.natAbs : ℝ) + (m : ℝ) + 1 / 2))‖ ≤
        c ^ (n.natAbs : ℝ) * c ^ (((m : ℝ) + 1 / 2) ^ 2) := fun m ↦ by
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Real.norm_of_nonneg (Real.rpow_nonneg hc0.le _), ← Real.rpow_add hc0]
    refine Real.rpow_le_rpow_of_exponent_ge hc0 hc1.le ?_
    have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
    have hn : 0 ≤ (n.natAbs : ℝ) := Nat.cast_nonneg n.natAbs
    nlinarith
  have htsum := (norm_tsum_le_tsum_norm hsum_m.norm).trans
    ((hsum_m.norm.tsum_le_tsum hterm_le ((summable_c_half_sq hc0 hc1).mul_left _)).trans_eq
      tsum_mul_left)
  exact (mul_le_mul_of_nonneg_left htsum (by norm_num)).trans_eq (by ring)

private lemma summable_norm_unnormRecipCoeff {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    Summable fun n : ℤ ↦ ‖unnormRecipCoeff c n‖ := by
  have hnat : Summable fun n : ℕ ↦ c ^ (n : ℝ) := by
    simpa only [Real.rpow_natCast] using summable_geometric_of_lt_one hc0.le hc1
  have hgeom : Summable fun n : ℤ ↦ c ^ (n.natAbs : ℝ) := by
    rw [summable_int_iff_summable_nat_and_neg]
    exact ⟨by simpa [Int.natAbs_natCast] using hnat, by simpa [Int.natAbs_neg] using hnat⟩
  refine (hgeom.mul_left (2 * ∑' m : ℕ, c ^ (((m : ℝ) + 1 / 2) ^ 2))).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rw [Real.norm_eq_abs]; exact (abs_unnormRecipCoeff_le hc0 hc1 n).trans_eq (by ring)

/-- Explicit exponential decay bound on the Whittaker--Watson reciprocal theta coefficients:
for `c ∈ (0, 1)` and `n ∈ ℤ`,
`|thetaReciprocalCoeff c n| ≤ (2 / |thetaReciprocalXi c|) * c ^ |n| * ∑' m, c ^ ((m + 1/2)²)`. -/
theorem thetaReciprocalCoeff_bound {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (n : ℤ) :
    |thetaReciprocalCoeff c n| ≤
      (2 / |thetaReciprocalXi c|) * c ^ (n.natAbs : ℝ) *
        ∑' m : ℕ, c ^ (((m : ℝ) + 1 / 2) ^ 2) := by
  rw [thetaReciprocalCoeff_eq_div, abs_div, div_eq_mul_inv]
  exact (mul_le_mul_of_nonneg_right (abs_unnormRecipCoeff_le hc0 hc1 n)
    (inv_nonneg.mpr (abs_nonneg _))).trans_eq (by ring)

/-- For `c ∈ (0, 1)`, the reciprocal theta coefficients are absolutely summable on `ℤ`. -/
theorem summable_norm_thetaReciprocalCoeff {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    Summable fun n : ℤ ↦ ‖thetaReciprocalCoeff c n‖ := by
  simpa only [thetaReciprocalCoeff_eq_div, norm_div] using
    (summable_norm_unnormRecipCoeff hc0 hc1).div_const ‖thetaReciprocalXi c‖

private lemma unnormRecipCoeff_zero_pos {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    0 < unnormRecipCoeff c 0 := by
  rw [unnormRecipCoeff, Int.negOnePow_zero, Units.val_one, Int.cast_one, one_mul, Int.natAbs_zero,
    Nat.cast_zero, mul_zero]; simp_rw [zero_add, ← sq]
  refine mul_pos (by norm_num) ?_
  have hs := summable_c_half_sq hc0 hc1
  have hev : Summable fun k : ℕ ↦ c ^ (((2 * k : ℕ) : ℝ) + 1 / 2) ^ 2 :=
    hs.comp_injective (mul_right_injective₀ (by norm_num))
  have hodd : Summable fun k : ℕ ↦ c ^ (((2 * k + 1 : ℕ) : ℝ) + 1 / 2) ^ 2 :=
    hs.comp_injective ((add_left_injective 1).comp (mul_right_injective₀ (by norm_num)))
  rw [← tsum_even_add_odd (by simpa [pow_mul] using hev :
      Summable fun k : ℕ ↦ (-1 : ℝ) ^ (2 * k) * c ^ (((2 * k : ℕ) : ℝ) + 1 / 2) ^ 2)
      (by simpa [pow_add, pow_mul, mul_neg] using hodd.neg :
      Summable fun k : ℕ ↦ (-1 : ℝ) ^ (2 * k + 1) * c ^ (((2 * k + 1 : ℕ) : ℝ) + 1 / 2) ^ 2),
    show (∑' k : ℕ, (-1 : ℝ) ^ (2 * k) * c ^ (((2 * k : ℕ) : ℝ) + 1 / 2) ^ 2) +
        ∑' k : ℕ, (-1 : ℝ) ^ (2 * k + 1) * c ^ (((2 * k + 1 : ℕ) : ℝ) + 1 / 2) ^ 2 =
      ∑' k : ℕ, (c ^ (((2 * k : ℕ) : ℝ) + 1 / 2) ^ 2 -
        c ^ (((2 * k + 1 : ℕ) : ℝ) + 1 / 2) ^ 2) by
      rw [hev.tsum_sub hodd]; simp [pow_add, pow_mul, tsum_neg, sub_eq_add_neg]]
  refine (hev.sub hodd).tsum_pos (fun k ↦ sub_nonneg.mpr ?_) 0
    (sub_pos.mpr (Real.rpow_lt_rpow_of_exponent_gt hc0 hc1 (by norm_num)))
  exact Real.rpow_le_rpow_of_exponent_ge hc0 hc1.le (by
    have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k; push_cast; nlinarith)

private lemma summable_thetaReciprocalXi_pos {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    Summable fun k : ℕ ↦ (2 * (k : ℝ) + 1) * (c ^ (1 / 4 : ℝ)) ^ ((2 * k + 1) ^ 2) := by
  set q : ℝ := c ^ (1 / 4 : ℝ)
  have hq0 : 0 < q := Real.rpow_pos_of_pos hc0 (1 / 4)
  have hq1 : q < 1 := Real.rpow_lt_one hc0.le hc1 (by norm_num)
  have hq_norm : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq0.le]
  exact (((hasSum_coe_mul_geometric_of_norm_lt_one hq_norm).summable.mul_left (2 : ℝ)).add
    (summable_geometric_of_lt_one hq0.le hq1)).congr (fun k ↦ by ring)
    |>.of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hq0.le hq1.le (by nlinarith)) (by positivity)

private lemma thetaReciprocalXi_eq_two_mul_tsum_nat {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    thetaReciprocalXi c =
      2 * ∑' k : ℕ, (-1 : ℝ) ^ k * (2 * (k : ℝ) + 1) * (c ^ (1 / 4 : ℝ)) ^ ((2 * k + 1) ^ 2) := by
  set q : ℝ := c ^ (1 / 4 : ℝ)
  set g : ℕ → ℝ := fun k ↦ (-1 : ℝ) ^ k * (2 * (k : ℝ) + 1) * q ^ ((2 * k + 1) ^ 2)
  have hg : Summable g := (summable_thetaReciprocalXi_pos hc0 hc1).of_norm_bounded fun k ↦ by
    have hnn : (0 : ℝ) ≤ 2 * (k : ℝ) + 1 := by positivity
    rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Real.norm_of_nonneg hnn,
      Real.norm_of_nonneg (pow_nonneg (Real.rpow_pos_of_pos hc0 (1 / 4)).le _)]
  have hnat : ∀ k : ℕ,
      ((k : ℤ).negOnePow : ℝ) * (2 * ((k : ℤ) : ℝ) + 1) * c ^ ((((k : ℤ) : ℝ) + 1 / 2) ^ 2) =
        g k := fun k ↦ by
    rw [Int.coe_negOnePow, Int.natAbs_natCast, Int.cast_natCast,
      c_rpow_eq_q_pow hc0 (k := (2 * k + 1) ^ 2) (by push_cast; ring)]
  have hneg : ∀ k : ℕ,
      ((-(k + 1 : ℤ)).negOnePow : ℝ) * (2 * ((-(k + 1 : ℤ) : ℤ) : ℝ) + 1) *
          c ^ ((((-(k + 1 : ℤ) : ℤ) : ℝ) + 1 / 2) ^ 2) = g k := fun k ↦ by
    rw [Int.coe_negOnePow, Int.natAbs_neg,
      c_rpow_eq_q_pow hc0 (k := (2 * k + 1) ^ 2) (by push_cast; ring)]
    dsimp only [g]; rw [show (k + 1 : ℤ).natAbs = k + 1 by omega]; push_cast; rw [pow_succ]; ring
  rw [thetaReciprocalXi_def,
    tsum_of_nat_of_neg_add_one (hg.congr fun k ↦ (hnat k).symm) (hg.congr fun k ↦ (hneg k).symm),
    tsum_congr hnat, tsum_congr hneg, two_mul]

private noncomputable def convTerm (q : ℝ) (N : ℤ) (p : ℤ × ℕ) : ℝ :=
  (p.1.negOnePow : ℝ) * (-1 : ℝ) ^ p.2 *
    q ^ (4 * (N - p.1).natAbs ^ 2 + (2 * p.2 + 1) * (4 * p.1.natAbs + 2 * p.2 + 1))

private noncomputable def convDiagTerm (q : ℝ) (N : ℤ) (k : ℕ) (j : ℤ) : ℝ :=
  (-1 : ℝ) ^ k * q ^ ((2 * (k : ℤ) + 1) ^ 2 + 4 * N ^ 2 - 8 * N * j)

private def recConvEquiv : ℤ × ℕ ≃ Σ k : ℕ, Finset.Icc (-(k : ℤ)) (k : ℤ) where
  toFun p := ⟨p.1.natAbs + p.2, ⟨p.1, Finset.mem_Icc.mpr (by omega)⟩⟩
  invFun s := (s.2.1, s.1 - s.2.1.natAbs)
  left_inv p := by simp
  right_inv s := by
    rcases s with ⟨k, ⟨j, hj⟩⟩
    have hjk : j.natAbs ≤ k := by rw [Finset.mem_Icc] at hj; omega
    have hfst : j.natAbs + (k - j.natAbs) = k := Nat.add_sub_of_le hjk
    exact Sigma.ext hfst ((Subtype.heq_iff_coe_eq fun _ ↦ by dsimp only; rw [hfst]).mpr rfl)

private lemma convTerm_recConvEquiv_symm (q : ℝ) (N : ℤ) (k : ℕ) {j : ℤ} (hj : j.natAbs ≤ k) :
    convTerm q N (j, k - j.natAbs) = convDiagTerm q N k j := by
  dsimp only [convTerm, convDiagTerm]
  have hsign : (j.negOnePow : ℝ) * (-1 : ℝ) ^ (k - j.natAbs) = (-1 : ℝ) ^ k := by
    rw [Int.coe_negOnePow, ← pow_add, Nat.add_sub_cancel' hj]
  have hexp : ((4 * (N - j).natAbs ^ 2 +
      (2 * (k - j.natAbs) + 1) * (4 * j.natAbs + 2 * (k - j.natAbs) + 1) : ℕ) : ℤ) =
        (2 * (k : ℤ) + 1) ^ 2 + 4 * N ^ 2 - 8 * N * j := by
    have hj_nat : ((k - j.natAbs : ℕ) : ℤ) = (k : ℤ) - |j| := by
      rw [Int.ofNat_sub hj, Int.natCast_natAbs]
    push_cast [hj_nat]; ring_nf; simp only [sq_abs]; ring
  rw [hsign, ← zpow_natCast q, hexp]

private lemma summable_convTerm {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (N : ℤ) :
    Summable (convTerm (c ^ (1 / 4 : ℝ)) N) := by
  set q : ℝ := c ^ (1 / 4 : ℝ)
  have hq0 : 0 < q := Real.rpow_pos_of_pos hc0 (1 / 4)
  have hq1 : q < 1 := Real.rpow_lt_one hc0.le hc1 (by norm_num)
  have hZ : Summable fun n : ℤ ↦ q ^ n.natAbs := by
    have hN := summable_geometric_of_lt_one hq0.le hq1
    rw [summable_int_iff_summable_nat_and_neg]
    exact ⟨by simpa [Int.natAbs_natCast] using hN, by simpa [Int.natAbs_neg] using hN⟩
  refine (Summable.mul_of_nonneg hZ (summable_geometric_of_lt_one hq0.le hq1)
    (fun _ ↦ pow_nonneg hq0.le _) (fun _ ↦ pow_nonneg hq0.le _)).of_norm_bounded fun p ↦ ?_
  have hsign : ‖(p.1.negOnePow : ℝ)‖ = 1 := by simp [Int.coe_negOnePow]
  rw [convTerm, norm_mul, norm_mul, hsign, one_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    Real.norm_of_nonneg (pow_nonneg hq0.le _), ← pow_add]
  refine pow_le_pow_of_le_one hq0.le hq1.le ?_
  have h1 : p.1.natAbs + p.2 ≤ 4 * p.1.natAbs + 2 * p.2 + 1 := by omega
  have h2 := Nat.le_mul_of_pos_left (4 * p.1.natAbs + 2 * p.2 + 1) (by omega : 0 < 2 * p.2 + 1)
  omega

private lemma discrete_conv_eq_sigma_sum {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (N : ℤ) :
    (∑' n : ℤ, c ^ (N - n).natAbs ^ 2 * unnormRecipCoeff c n) =
      2 * ∑' k : ℕ,
        ∑ j ∈ Finset.Icc (-(k : ℤ)) (k : ℤ), convDiagTerm (c ^ (1 / 4 : ℝ)) N k j := by
  set q : ℝ := c ^ (1 / 4 : ℝ)
  have hsum_dbl := summable_convTerm hc0 hc1 N
  have hleft : (∑' n : ℤ, c ^ (N - n).natAbs ^ 2 * unnormRecipCoeff c n) =
      2 * ∑' p : ℤ × ℕ, convTerm q N p := by
    rw [hsum_dbl.tsum_prod' (fun n ↦ hsum_dbl.prod_factor n), ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [unnormRecipCoeff, ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    rw [show c ^ (N - n).natAbs ^ 2 = q ^ (4 * (N - n).natAbs ^ 2) by
        rw [← Real.rpow_natCast c,
          c_rpow_eq_q_pow hc0 (k := 4 * (N - n).natAbs ^ 2) (by push_cast; ring)],
      c_rpow_eq_q_pow hc0 (k := (2 * m + 1) * (4 * n.natAbs + 2 * m + 1)) (by push_cast; ring)]
    dsimp only [convTerm]; rw [pow_add]; ring
  have hsig := (recConvEquiv.symm.summable_iff.mpr hsum_dbl).tsum_sigma' fun _ ↦
    Summable.of_finite
  dsimp only [Function.comp_def] at hsig
  rw [hleft, ← recConvEquiv.symm.tsum_eq (convTerm q N), hsig]
  congr 1; refine tsum_congr fun k ↦ ?_
  rw [tsum_fintype (L := SummationFilter.unconditional _),
    show (∑ b : Finset.Icc (-(k : ℤ)) (k : ℤ), convTerm q N (recConvEquiv.symm ⟨k, b⟩)) =
        ∑ b : Finset.Icc (-(k : ℤ)) (k : ℤ), convTerm q N (b.1, k - b.1.natAbs) from rfl,
    Finset.sum_coe_sort (Finset.Icc (-(k : ℤ)) (k : ℤ))
      (fun j ↦ convTerm q N (j, k - j.natAbs))]
  exact Finset.sum_congr rfl fun j hj ↦
    convTerm_recConvEquiv_symm q N k (by rw [Finset.mem_Icc] at hj; omega)

private lemma discrete_conv_at_zero {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    (∑' n : ℤ, c ^ (0 - n).natAbs ^ 2 * unnormRecipCoeff c n) = thetaReciprocalXi c := by
  rw [discrete_conv_eq_sigma_sum hc0 hc1 0, thetaReciprocalXi_eq_two_mul_tsum_nat hc0 hc1]
  congr 1; refine tsum_congr fun k ↦ ?_
  have hconst : ∀ j : ℤ, convDiagTerm (c ^ (1 / 4 : ℝ)) 0 k j =
      (-1 : ℝ) ^ k * (c ^ (1 / 4 : ℝ)) ^ ((2 * k + 1) ^ 2) := fun j ↦ by
    simp only [convDiagTerm, zero_pow two_ne_zero, mul_zero, add_zero]
    congr 1; rw [← zpow_natCast]; congr 1; push_cast; ring
  simp_rw [hconst, Finset.sum_const, Int.card_Icc, nsmul_eq_mul]
  rw [show (((k : ℤ) + 1 - -(k : ℤ)).toNat : ℝ) = 2 * (k : ℝ) + 1 by
    rw [show ((k : ℤ) + 1 - -(k : ℤ)).toNat = 2 * k + 1 by omega]; push_cast; ring]; ring

private lemma discrete_conv_at_pos {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) {N : ℕ} (hN : 0 < N) :
    (∑' n : ℤ, c ^ ((N : ℤ) - n).natAbs ^ 2 * unnormRecipCoeff c n) = 0 := by
  set q : ℝ := c ^ (1 / 4 : ℝ)
  have hq0 : 0 < q := Real.rpow_pos_of_pos hc0 (1 / 4)
  have hq1 : q < 1 := Real.rpow_lt_one hc0.le hc1 (by norm_num)
  have hexp_mul : ∀ a b : ℤ, q ^ (a + b) = q ^ a * q ^ b := fun a b ↦ zpow_add₀ hq0.ne' a b
  have htel : ∀ k : ℕ,
      (q ^ (4 * (N : ℤ)) - q ^ (-(4 * (N : ℤ)))) *
          ∑ j ∈ Finset.Icc (-(k : ℤ)) (k : ℤ), convDiagTerm q (N : ℤ) k j =
        (-1 : ℝ) ^ k * q ^ ((2 * (k : ℤ) + 1 + 2 * (N : ℤ)) ^ 2) -
          (-1 : ℝ) ^ k * q ^ ((2 * (k : ℤ) + 1 - 2 * (N : ℤ)) ^ 2) := fun k ↦ by
    let ck : ℝ := (-1 : ℝ) ^ k * q ^ ((2 * (k : ℤ) + 1) ^ 2 + 4 * (N : ℤ) ^ 2)
    let g : ℤ → ℝ := fun j ↦ q ^ (-(4 * (N : ℤ)) * (2 * j - 1))
    have hterm : ∀ j : ℤ,
        (q ^ (4 * (N : ℤ)) - q ^ (-(4 * (N : ℤ)))) * convDiagTerm q (N : ℤ) k j =
          ck * (g j - g (j + 1)) := fun j ↦ by
      dsimp only [convDiagTerm, ck, g]; rw [sub_mul, mul_sub]; congr 1
      · rw [mul_left_comm (q ^ _), mul_assoc, ← hexp_mul, mul_assoc, ← hexp_mul]; congr 2; ring
      · rw [mul_left_comm (q ^ _), mul_assoc, ← hexp_mul, mul_assoc, ← hexp_mul]; congr 2; ring
    have hbij : (∑ j ∈ Finset.Icc (-(k : ℤ)) (k : ℤ), (g j - g (j + 1))) =
        ∑ i ∈ Finset.range (2 * k + 1),
          (g ((i : ℤ) - (k : ℤ)) - g (((i + 1 : ℕ) : ℤ) - (k : ℤ))) := by
      refine Finset.sum_bij' (fun j _ ↦ (j + k).toNat) (fun i _ ↦ (i : ℤ) - (k : ℤ))
        (fun j hj ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hj; omega))
        (fun i hi ↦ Finset.mem_Icc.mpr (by rw [Finset.mem_range] at hi; omega))
        (fun j hj ↦ by rw [Finset.mem_Icc] at hj; omega) (fun i _ ↦ by omega) fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj
      rw [show (((j + k).toNat : ℕ) : ℤ) - (k : ℤ) = j by omega,
        show (((j + k).toNat + 1 : ℕ) : ℤ) - (k : ℤ) = j + 1 by omega]
    rw [Finset.mul_sum, Finset.sum_congr rfl fun j _ ↦ hterm j, ← Finset.mul_sum, hbij,
      Finset.sum_range_sub' (fun i : ℕ ↦ g ((i : ℤ) - (k : ℤ))) (2 * k + 1)]
    dsimp only [ck, g]; rw [mul_sub]; congr 1 <;>
    · rw [mul_assoc, ← hexp_mul]; congr 2; push_cast; ring
  let h : ℕ → ℝ := fun r ↦ (-1 : ℝ) ^ r * q ^ ((2 * (r : ℤ) + 1) ^ 2)
  have hh : Summable h := (summable_geometric_of_lt_one hq0.le hq1).of_norm_bounded fun r ↦ by
    dsimp only [h]; rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Real.norm_of_nonneg (zpow_nonneg hq0.le _),
      show (2 * (r : ℤ) + 1) ^ 2 = (((2 * r + 1) ^ 2 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
    exact pow_le_pow_of_le_one hq0.le hq1.le (by nlinarith)
  have hpos_eq : ∀ k : ℕ,
      (-1 : ℝ) ^ k * q ^ ((2 * (k : ℤ) + 1 + 2 * (N : ℤ)) ^ 2) = (-1 : ℝ) ^ N * h (k + N) := by
    intro k; dsimp only [h]
    rw [show (-1 : ℝ) ^ k = (-1 : ℝ) ^ N * (-1 : ℝ) ^ (k + N) by
        rw [← pow_add, show N + (k + N) = k + 2 * N by omega, pow_add, pow_mul]; norm_num,
      show (2 * (k : ℤ) + 1 + 2 * (N : ℤ)) ^ 2 = (2 * ((k + N : ℕ) : ℤ) + 1) ^ 2 by
        push_cast; ring, mul_assoc]
  have hneg_shift : ∀ k : ℕ,
      (-1 : ℝ) ^ (k + N) * q ^ ((2 * ((k + N : ℕ) : ℤ) + 1 - 2 * (N : ℤ)) ^ 2) =
        (-1 : ℝ) ^ N * h k := by
    intro k; dsimp only [h]
    rw [show (-1 : ℝ) ^ (k + N) = (-1 : ℝ) ^ N * (-1 : ℝ) ^ k by rw [← pow_add, add_comm],
      show (2 * ((k + N : ℕ) : ℤ) + 1 - 2 * (N : ℤ)) ^ 2 = (2 * (k : ℤ) + 1) ^ 2 by
        push_cast; ring, mul_assoc]
  have h1 : Summable fun k : ℕ ↦ (-1 : ℝ) ^ k * q ^ ((2 * (k : ℤ) + 1 + 2 * (N : ℤ)) ^ 2) :=
    ((hh.comp_injective (add_left_injective N)).mul_left ((-1 : ℝ) ^ N)).congr fun k ↦
      (hpos_eq k).symm
  have h2 : Summable fun k : ℕ ↦ (-1 : ℝ) ^ k * q ^ ((2 * (k : ℤ) + 1 - 2 * (N : ℤ)) ^ 2) :=
    (summable_nat_add_iff N).mp ((hh.mul_left ((-1 : ℝ) ^ N)).congr fun k ↦ (hneg_shift k).symm)
  have h_sum2 :
      (∑' k : ℕ, (-1 : ℝ) ^ k * q ^ ((2 * (k : ℤ) + 1 - 2 * (N : ℤ)) ^ 2)) =
        -((-1 : ℝ) ^ N * ∑ r ∈ Finset.range N, h r) + (-1 : ℝ) ^ N * ∑' k : ℕ, h k := by
    rw [← h2.sum_add_tsum_nat_add N, tsum_congr hneg_shift, tsum_mul_left]; congr 1
    rw [← Finset.sum_range_reflect _ N, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrN : r < N := Finset.mem_range.mp hr
    have hpow : (-1 : ℝ) ^ (N - 1 - r) * (-1 : ℝ) ^ (r + 1) = (-1 : ℝ) ^ N := by
      rw [← pow_add]; congr 1; omega
    have hsq : (-1 : ℝ) ^ (r + 1) * (-1 : ℝ) ^ (r + 1) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    rw [show (-1 : ℝ) ^ (N - 1 - r) = -((-1 : ℝ) ^ N * (-1 : ℝ) ^ r) by
        calc (-1 : ℝ) ^ (N - 1 - r)
            = ((-1 : ℝ) ^ (N - 1 - r) * (-1 : ℝ) ^ (r + 1)) * (-1 : ℝ) ^ (r + 1) := by
              rw [mul_assoc, hsq, mul_one]
          _ = -((-1 : ℝ) ^ N * (-1 : ℝ) ^ r) := by rw [hpow, pow_succ]; ring,
      show (2 * ((N - 1 - r : ℕ) : ℤ) + 1 - 2 * (N : ℤ)) ^ 2 = (2 * (r : ℤ) + 1) ^ 2 by
        rw [show ((N - 1 - r : ℕ) : ℤ) = (N : ℤ) - 1 - (r : ℤ) by omega]; ring]
    dsimp only [h]; ring
  have hmul_zero :
      (q ^ (4 * (N : ℤ)) - q ^ (-(4 * (N : ℤ)))) *
          ∑' k : ℕ, ∑ j ∈ Finset.Icc (-(k : ℤ)) (k : ℤ), convDiagTerm q (N : ℤ) k j = 0 := by
    rw [← tsum_mul_left, tsum_congr htel, h1.tsum_sub h2,
      tsum_congr hpos_eq, tsum_mul_left, h_sum2]
    linear_combination (-1 : ℝ) ^ N * hh.sum_add_tsum_nat_add N
  have hdiff_ne : q ^ (4 * (N : ℤ)) - q ^ (-(4 * (N : ℤ))) ≠ 0 := by
    have hlt1 : q ^ (4 * (N : ℤ)) < 1 := by
      rw [show (4 * (N : ℤ) : ℤ) = ((4 * N : ℕ) : ℤ) by push_cast; rfl, zpow_natCast]
      exact pow_lt_one₀ hq0.le hq1 (by omega)
    have hgt1 : 1 < q ^ (-(4 * (N : ℤ))) := by
      rw [zpow_neg, one_lt_inv₀ (zpow_pos hq0 _)]; exact hlt1
    linarith
  rw [discrete_conv_eq_sigma_sum hc0 hc1 (N : ℤ),
    eq_zero_of_ne_zero_of_mul_left_eq_zero hdiff_ne hmul_zero, mul_zero]

private lemma discrete_conv_eq_ite {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (N : ℤ) :
    (∑' n : ℤ, c ^ (N - n).natAbs ^ 2 * unnormRecipCoeff c n) =
      if N = 0 then thetaReciprocalXi c else 0 := by
  rcases lt_trichotomy N 0 with hN | rfl | hN
  · have hneg : (∑' n : ℤ, c ^ (N - n).natAbs ^ 2 * unnormRecipCoeff c n) =
        ∑' n : ℤ, c ^ ((-N) - n).natAbs ^ 2 * unnormRecipCoeff c n := by
      rw [← (Equiv.neg ℤ).tsum_eq]; refine tsum_congr fun n ↦ ?_
      have hsym : unnormRecipCoeff c (-n) = unnormRecipCoeff c n := by
        simp only [unnormRecipCoeff, Int.negOnePow_neg, Int.natAbs_neg]
      rw [Equiv.neg_apply, hsym, show N - -n = -((-N) - n) by ring, Int.natAbs_neg]
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (neg_pos.mpr hN).le
    rw [hneg, hm, discrete_conv_at_pos hc0 hc1 (by omega)]; split_ifs with h0 <;> [omega; rfl]
  · simp only [↓reduceIte]; exact discrete_conv_at_zero hc0 hc1
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hN.le
    rw [hm, discrete_conv_at_pos hc0 hc1 (by omega)]; split_ifs with h0 <;> [omega; rfl]

private lemma jacobiTheta3_mul_unnormRecip_eq {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (θ : ℝ) :
    jacobiTheta3 (θ : ℂ) c * (∑' n : ℤ, ((unnormRecipCoeff c n : ℝ) : ℂ) *
        Complex.exp (2 * (n : ℂ) * Complex.I * (θ : ℂ))) = (thetaReciprocalXi c : ℂ) := by
  let A : ℤ → ℂ := fun k ↦
    ((c ^ (k.natAbs ^ 2) : ℝ) : ℂ) * Complex.exp (2 * (k : ℂ) * Complex.I * (θ : ℂ))
  let B : ℤ → ℂ := fun n ↦
    ((unnormRecipCoeff c n : ℝ) : ℂ) * Complex.exp (2 * (n : ℂ) * Complex.I * (θ : ℂ))
  have hA : Summable fun k : ℤ ↦ ‖A k‖ := (summable_pow_natAbs_sq hc0.le hc1).of_norm_bounded
    fun k ↦ by dsimp only [A]; rw [norm_norm, norm_ofReal_mul_exp_two_I,
      Real.norm_of_nonneg (pow_nonneg hc0.le _)]
  have hB : Summable fun n : ℤ ↦ ‖B n‖ := (summable_norm_unnormRecipCoeff hc0 hc1).of_norm_bounded
    fun n ↦ by dsimp only [B]; rw [norm_norm, norm_ofReal_mul_exp_two_I]
  rw [jacobiTheta3_def, tsum_mul_tsum_of_summable_norm hA hB]
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun p ↦ (p.1 + p.2, p.2), invFun := fun q ↦ (q.1 - q.2, q.2),
      left_inv := fun _ ↦ by ext <;> simp, right_inv := fun _ ↦ by ext <;> simp }
  rw [← e.symm.tsum_eq]
  change (∑' q : ℤ × ℤ, A (q.1 - q.2) * B q.2) = _
  have hprod_sum : Summable fun q : ℤ × ℤ ↦ A (q.1 - q.2) * B q.2 :=
    e.symm.summable_iff.mpr (summable_mul_of_summable_norm hA hB)
  rw [hprod_sum.tsum_prod' fun N ↦ hprod_sum.prod_factor N]
  have hrew : ∀ N : ℤ, (∑' n : ℤ, A (N - n) * B n) =
      ((∑' n : ℤ, c ^ (N - n).natAbs ^ 2 * unnormRecipCoeff c n : ℝ) : ℂ) *
        Complex.exp (2 * (N : ℂ) * Complex.I * (θ : ℂ)) := fun N ↦ by
    rw [Complex.ofReal_tsum, ← tsum_mul_right]; refine tsum_congr fun n ↦ ?_
    dsimp only [A, B]
    rw [mul_mul_mul_comm, ← Complex.exp_add,
      show 2 * ((N - n : ℤ) : ℂ) * Complex.I * (θ : ℂ) + 2 * (n : ℂ) * Complex.I * (θ : ℂ) =
        2 * (N : ℂ) * Complex.I * (θ : ℂ) by push_cast; ring, Complex.ofReal_mul]
  simp_rw [hrew, discrete_conv_eq_ite hc0 hc1]
  rw [tsum_eq_single (0 : ℤ)] <;> simp +contextual

/-- For `c ∈ (0, 1)`, the Whittaker--Watson normalization constant `thetaReciprocalXi c` is
nonzero. -/
theorem thetaReciprocalXi_ne_zero {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    thetaReciprocalXi c ≠ 0 := by
  intro hxi
  have hvanish : ∀ θ : ℝ, (∑' n : ℤ, ((unnormRecipCoeff c n : ℝ) : ℂ) *
      Complex.exp (2 * (n : ℂ) * Complex.I * (θ : ℂ))) = 0 := fun θ ↦ by
    have hmul := jacobiTheta3_mul_unnormRecip_eq hc0 hc1 θ
    rw [hxi, Complex.ofReal_zero] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left (jacobiTheta3_real_ne_zero hc0 hc1 θ)
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 Real.pi)
  let F : ℤ → ℝ → ℂ := fun n θ ↦
    ((unnormRecipCoeff c n : ℝ) : ℂ) * Complex.exp (2 * (n : ℂ) * Complex.I * (θ : ℂ))
  have hF_int : ∀ n : ℤ, Integrable (F n) μ := fun n ↦
    ((Continuous.continuousOn (by fun_prop)).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hF_sum : Summable fun n : ℤ ↦ ∫ θ, ‖F n θ‖ ∂μ := by
    have heq_norm : ∀ n : ℤ, ∫ θ, ‖F n θ‖ ∂μ = Real.pi * ‖unnormRecipCoeff c n‖ := fun n ↦ by
      rw [show (fun θ : ℝ ↦ ‖F n θ‖) = fun _ ↦ ‖unnormRecipCoeff c n‖ from
            funext fun θ ↦ norm_ofReal_mul_exp_two_I _ n θ,
        setIntegral_const, Real.volume_real_Ioc_of_le Real.pi_pos.le, sub_zero, smul_eq_mul]
    simp_rw [heq_norm]; exact (summable_norm_unnormRecipCoeff hc0 hc1).mul_left Real.pi
  have hint_tsum := MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum
  have hint_zero : (∫ θ, (∑' n : ℤ, F n θ) ∂μ) = 0 := by simp only [F, hvanish, integral_zero]
  have hint_eval : ∀ n : ℤ,
      ∫ θ, F n θ ∂μ = if n = 0 then (Real.pi : ℂ) * unnormRecipCoeff c 0 else 0 := fun n ↦ by
    dsimp only [μ, F]
    rw [← intervalIntegral.integral_of_le Real.pi_pos.le, intervalIntegral.integral_const_mul]
    by_cases hn : n = 0
    · subst hn; simp [Complex.real_smul]; ring
    · have hne : (2 * (n : ℂ) * Complex.I) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) (Int.cast_ne_zero.mpr hn)) Complex.I_ne_zero
      have hderiv : ∀ θ ∈ Set.uIcc 0 Real.pi,
          HasDerivAt (fun x : ℝ ↦ (2 * (n : ℂ) * Complex.I)⁻¹ *
            Complex.exp (2 * (n : ℂ) * Complex.I * (x : ℂ)))
            (Complex.exp (2 * (n : ℂ) * Complex.I * (θ : ℂ))) θ := fun θ _ ↦ by
        have hd := (((hasDerivAt_id' (θ : ℂ)).const_mul
          (2 * (n : ℂ) * Complex.I)).cexp.const_mul
          (2 * (n : ℂ) * Complex.I)⁻¹).comp_ofReal
        convert hd using 1; field_simp [hne]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
          (Continuous.intervalIntegrable (by fun_prop) _ _),
        show 2 * (n : ℂ) * Complex.I * (Real.pi : ℂ) = (n : ℤ) * (2 * Real.pi * Complex.I) by
          ring,
        Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow,
        Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self, mul_zero]
      simp [hn]
  rw [hint_zero] at hint_tsum; simp_rw [hint_eval, tsum_ite_eq] at hint_tsum
  exact (unnormRecipCoeff_zero_pos hc0 hc1).ne' (Complex.ofReal_injective
    ((mul_eq_zero.mp hint_tsum).resolve_left (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))

/-- **Janssen--Whittaker--Watson reciprocal theta expansion**: for `c ∈ (0, 1)` and `θ : ℝ`,
`∑_{n ∈ ℤ} thetaReciprocalCoeff c n * exp (2 n i θ) = (jacobiTheta3 θ c)⁻¹`. -/
theorem hasSum_thetaReciprocalCoeff_mul_exp {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (θ : ℝ) :
    HasSum (fun n : ℤ ↦ ((thetaReciprocalCoeff c n : ℝ) : ℂ) *
        Complex.exp (2 * (n : ℂ) * Complex.I * (θ : ℂ))) (jacobiTheta3 (θ : ℂ) c)⁻¹ := by
  have hsum : Summable fun n : ℤ ↦ ((thetaReciprocalCoeff c n : ℝ) : ℂ) *
      Complex.exp (2 * (n : ℂ) * Complex.I * (θ : ℂ)) :=
    (summable_norm_thetaReciprocalCoeff hc0 hc1).of_norm_bounded fun n ↦ by
      rw [norm_ofReal_mul_exp_two_I]
  refine hsum.hasSum_iff.mpr ?_
  have hdiv : (∑' n : ℤ, ((thetaReciprocalCoeff c n : ℝ) : ℂ) *
        Complex.exp (2 * (n : ℂ) * Complex.I * (θ : ℂ))) =
      (thetaReciprocalXi c : ℂ)⁻¹ * ∑' n : ℤ, ((unnormRecipCoeff c n : ℝ) : ℂ) *
        Complex.exp (2 * (n : ℂ) * Complex.I * (θ : ℂ)) := by
    rw [← tsum_mul_left]; refine tsum_congr fun n ↦ ?_
    rw [thetaReciprocalCoeff_eq_div, Complex.ofReal_div]; ring
  have hth_ne : jacobiTheta3 (θ : ℂ) c ≠ 0 := jacobiTheta3_real_ne_zero hc0 hc1 θ
  rw [hdiv]; apply mul_left_cancel₀ hth_ne
  rw [mul_inv_cancel₀ hth_ne, mul_left_comm, jacobiTheta3_mul_unnormRecip_eq hc0 hc1 θ,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (thetaReciprocalXi_ne_zero hc0 hc1))]

/-- Frequency-rescaled Janssen--Whittaker--Watson reciprocal theta expansion: for `c ∈ (0, 1)`
and `β, t : ℝ`, `∑_{n ∈ ℤ} thetaReciprocalCoeff c n * exp (2π i β n t) = (ϑ_3(π β t, c))⁻¹`. -/
theorem hasSum_thetaReciprocalCoeff_mul_exp_pi {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (β t : ℝ) :
    HasSum (fun n : ℤ ↦ ((thetaReciprocalCoeff c n : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) * (n : ℂ) * (t : ℂ)))
      (jacobiTheta3 ((Real.pi * β * t : ℝ) : ℂ) c)⁻¹ := by
  refine (hasSum_thetaReciprocalCoeff_mul_exp hc0 hc1 (Real.pi * β * t)).congr_fun fun n ↦ ?_
  congr 2; push_cast; ring

end Papers.arxiv_2109_02494
end
