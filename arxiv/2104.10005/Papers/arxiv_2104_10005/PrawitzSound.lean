module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vojtech Dvorak, Ohad Klein, "Probability
   Mass of Rademacher Sums Beyond One Standard Deviation", arXiv:2104.10005v4,
   https://arxiv.org/abs/2104.10005, DOI: https://doi.org/10.1137/21m1428212. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_10005.Basic
public import Papers.arxiv_2104_10005.PrawitzCert

import Papers.arxiv_2104_10005.PrawitzJetSound
import Papers.arxiv_2104_10005.PrawitzKernelSound
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# Soundness of the Rademacher Prawitz Interval-Arithmetic Certifier

This module completes the analytic soundness proof of `PrawitzCert.lean` under standard Lean
axioms:
- subinterval bounds for `zone1Sub` and `zone2Sub` and mesh summation via `sumRange`;
- `prawitzLB_le_rademacherPrawitzBound` and its hypercube corollary `prawitzLB_le_cubeProb_gt`.
-/

public section

namespace Papers.arxiv_2104_10005

open MeasureTheory ProbabilityTheory Set

/-! ## Zone 1, Zone 2, and Mesh Summation Soundness -/

private lemma cos_le_exp_neg_sq_div_two {y : ℝ} (hy : y ∈ Icc (0 : ℝ) (Real.pi / 2)) :
    Real.cos y ≤ Real.exp (-y ^ 2 / 2) := by
  have h1 : ∀ t ∈ Icc (0 : ℝ) (Real.pi / 2), 0 ≤ Real.sin t - t * Real.cos t := by
    have hmono : MonotoneOn (fun t : ℝ ↦ Real.sin t - t * Real.cos t) (Icc 0 (Real.pi / 2)) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t : ℝ ↦ t * Real.sin t)
        (convex_Icc 0 (Real.pi / 2)) ?_ ?_ ?_
      · exact (Real.continuous_sin.sub (continuous_id.mul Real.continuous_cos)).continuousOn
      · intro t _
        exact (((Real.hasDerivAt_sin t).fun_sub
          ((hasDerivAt_id t).fun_mul (Real.hasDerivAt_cos t))).congr_deriv
            (by dsimp; ring)).hasDerivWithinAt
      · intro t ht
        have ht' := interior_subset ht
        exact mul_nonneg ht'.1
          (Real.sin_nonneg_of_nonneg_of_le_pi ht'.1 (by linarith [ht'.2, Real.pi_pos]))
    intro t ht
    have h0 := hmono ⟨le_rfl, by linarith [Real.pi_pos]⟩ ht ht.1
    simpa using h0
  let φ : ℝ → ℝ := fun t ↦ Real.cos t * Real.exp (t ^ 2 / 2)
  have hanti : AntitoneOn φ (Icc 0 (Real.pi / 2)) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos
      (f' := fun t : ℝ ↦ -Real.sin t * Real.exp (t ^ 2 / 2) +
        Real.cos t * (t * Real.exp (t ^ 2 / 2)))
      (convex_Icc 0 (Real.pi / 2)) ?_ ?_ ?_
    · exact (Real.continuous_cos.mul
        (Real.continuous_exp.comp ((continuous_pow 2).div_const 2))).continuousOn
    · intro t _
      have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (s ^ 2 / 2)) (t * Real.exp (t ^ 2 / 2)) t := by
        exact (((hasDerivAt_pow 2 t).div_const 2).exp).congr_deriv (by ring)
      exact (((Real.hasDerivAt_cos t).fun_mul hexp).congr_deriv (by ring)).hasDerivWithinAt
    · intro t ht
      have ht' := interior_subset ht
      have hst := h1 t ht'
      have he : 0 ≤ Real.exp (t ^ 2 / 2) := (Real.exp_pos _).le
      have : -Real.sin t * Real.exp (t ^ 2 / 2) + Real.cos t * (t * Real.exp (t ^ 2 / 2)) =
          -(Real.sin t - t * Real.cos t) * Real.exp (t ^ 2 / 2) := by ring
      rw [this]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) he
  have hφ : φ y ≤ φ 0 := hanti ⟨le_rfl, by linarith [Real.pi_pos]⟩ hy hy.1
  have hφ0 : φ 0 = 1 := by simp [φ]
  rw [hφ0] at hφ
  have hmul : Real.cos y * Real.exp (y ^ 2 / 2) * Real.exp (-y ^ 2 / 2) ≤
      1 * Real.exp (-y ^ 2 / 2) := mul_le_mul_of_nonneg_right hφ (Real.exp_pos _).le
  rw [mul_assoc, ← Real.exp_add] at hmul
  have hz : y ^ 2 / 2 + -y ^ 2 / 2 = 0 := by ring
  rw [hz, Real.exp_zero, mul_one, one_mul] at hmul
  exact hmul

private lemma rademacherCharFunGap_eq_natPow {aInv : ℕ} (haInv : 1 ≤ aInv)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) (1 / 2)) :
    rademacherCharFunGap (Real.pi * (aInv : ℝ) * u) (1 / (aInv : ℝ)) =
      Real.exp (-((Real.pi * (aInv : ℝ)) ^ 2 / 2) * (u * u)) -
        (Real.cos (Real.pi * u)) ^ (aInv * aInv) := by
  have ha_ne : (aInv : ℝ) ≠ 0 := by positivity
  rw [rademacherCharFunGap_def]
  have harg : 1 / (aInv : ℝ) * (Real.pi * (aInv : ℝ) * u) = Real.pi * u := by
    field_simp [ha_ne]
  have hle : Real.pi * u ≤ Real.pi / 2 := by nlinarith [hu.2, Real.pi_pos]
  rw [harg, ite_eq_left_iff.mpr (fun h ↦ absurd hle h)]
  have hexp : -(Real.pi * (aInv : ℝ) * u) ^ 2 / 2 =
      -((Real.pi * (aInv : ℝ)) ^ 2 / 2) * (u * u) := by ring
  have hpow : (1 : ℝ) / (1 / (aInv : ℝ)) ^ 2 = ((aInv * aInv : ℕ) : ℝ) := by
    push_cast; field_simp [ha_ne]
  rw [hexp, hpow, Real.rpow_natCast]

private lemma rademacherCharFunGap_nonneg_on {aInv : ℕ}
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) (1 / 2)) :
    0 ≤ Real.exp (-((Real.pi * (aInv : ℝ)) ^ 2 / 2) * (u * u)) -
      (Real.cos (Real.pi * u)) ^ (aInv * aInv) := by
  have hy : Real.pi * u ∈ Icc (0 : ℝ) (Real.pi / 2) :=
    ⟨mul_nonneg Real.pi_pos.le hu.1, by nlinarith [hu.2, Real.pi_pos]⟩
  have hcos_nn : 0 ≤ Real.cos (Real.pi * u) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [hy.1, Real.pi_pos], hy.2⟩
  have hle := pow_le_pow_left₀ hcos_nn (cos_le_exp_neg_sq_div_two hy) (aInv * aInv)
  rw [← Real.exp_nat_mul] at hle
  have heq : ((aInv * aInv : ℕ) : ℝ) * (-(Real.pi * u) ^ 2 / 2) =
      -((Real.pi * (aInv : ℝ)) ^ 2 / 2) * (u * u) := by push_cast; ring
  rw [heq] at hle
  linarith

private lemma rademacherCharFunCap_le_on {aInv : ℕ} (haInv : 1 ≤ aInv)
    {v : ℝ} (hv : v ∈ Icc (0 : ℝ) (1 / 2)) :
    rademacherCharFunCap (Real.pi * (aInv : ℝ) * (1 - v)) (1 / (aInv : ℝ)) ≤
      (Real.cos (Real.pi * v)) ^ (aInv * aInv) +
        Real.exp (-((Real.pi * (aInv : ℝ)) ^ 2 / 2) * ((1 - v) * (1 - v))) := by
  have ha_ne : (aInv : ℝ) ≠ 0 := by positivity
  rw [rademacherCharFunCap_def]
  have harg : 1 / (aInv : ℝ) * (Real.pi * (aInv : ℝ) * (1 - v)) = Real.pi * (1 - v) := by
    field_simp [ha_ne]
  have hle_pi : Real.pi * (1 - v) ≤ Real.pi := by nlinarith [hv.1, Real.pi_pos]
  have hcos_nn : 0 ≤ Real.cos (Real.pi * v) :=
    Real.cos_nonneg_of_mem_Icc
      ⟨by nlinarith [hv.1, Real.pi_pos], by nlinarith [hv.2, Real.pi_pos]⟩
  have hexp : -(Real.pi * (aInv : ℝ) * (1 - v)) ^ 2 / 2 =
      -((Real.pi * (aInv : ℝ)) ^ 2 / 2) * ((1 - v) * (1 - v)) := by ring
  rw [harg]
  split_ifs with h1
  · rw [hexp]; linarith [pow_nonneg hcos_nn (aInv * aInv)]
  · have hcos_eq : -Real.cos (Real.pi * (1 - v)) = Real.cos (Real.pi * v) := by
      have : Real.pi * (1 - v) = Real.pi - Real.pi * v := by ring
      rw [this, Real.cos_pi_sub, neg_neg]
    have hpow : (1 : ℝ) / (1 / (aInv : ℝ)) ^ 2 = ((aInv * aInv : ℕ) : ℝ) := by
      push_cast; field_simp [ha_ne]
    rw [hcos_eq, hpow, Real.rpow_natCast]
    linarith [Real.exp_pos (-((Real.pi * (aInv : ℝ)) ^ 2 / 2) * ((1 - v) * (1 - v)))]

private lemma memFIv_subinterval {den i : ℕ} (hden : 0 < den) :
    ∀ u ∈ Icc ((i : ℝ) / (den : ℝ)) (((i + 1 : ℕ) : ℝ) / (den : ℝ)),
      MemFIv u ⟨(fConst (i : ℤ) den).lo, (fConst (i + 1 : ℤ) den).hi⟩ := by
  intro u hu
  have h1 := memFIv_fConst (i : ℤ) hden
  have h2 := memFIv_fConst (i + 1 : ℤ) hden
  rw [memFIv_iff] at h1 h2 ⊢
  push_cast at hu h1 h2 ⊢
  exact ⟨le_trans h1.1 hu.1, le_trans hu.2 h2.2⟩

private lemma zone1Sub_sound {aInv : ℕ} (haInv : 1 ≤ aInv) {x : ℝ} {xIv t2hIv : FIv}
    (hx : MemFIv x xIv) (ht2h : MemFIv ((Real.pi * (aInv : ℝ)) ^ 2 / 2) t2hIv)
    {den i : ℕ} (hden : 0 < den) (hhi : 2 * (i + 1) ≤ den) :
    (∫ u in ((i : ℝ) / (den : ℝ))..(((i + 1 : ℕ) : ℝ) / (den : ℝ)),
      prawitzKernel u x (Real.pi * (aInv : ℝ)) *
        Real.exp (-(Real.pi * (aInv : ℝ) * u) ^ 2 / 2)) +
    (∫ u in ((i : ℝ) / (den : ℝ))..(((i + 1 : ℕ) : ℝ) / (den : ℝ)),
      |prawitzKernel u x (Real.pi * (aInv : ℝ))| *
        rademacherCharFunGap (Real.pi * (aInv : ℝ) * u) (1 / (aInv : ℝ))) ≤
      (zone1Sub aInv xIv t2hIv den i : ℝ) / (fpScale : ℝ) := by
  set T : ℝ := Real.pi * (aInv : ℝ)
  set a : ℝ := (i : ℝ) / (den : ℝ)
  set b : ℝ := ((i + 1 : ℕ) : ℝ) / (den : ℝ)
  set m : ℝ := (a + b) / 2
  have hdenR : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden
  have hab : a ≤ b := by
    dsimp only [a, b]; push_cast; exact div_le_div_of_nonneg_right (by linarith) hdenR.le
  have hI : Icc a b ⊆ Icc (0 : ℝ) (1 / 2) := by
    intro u hu
    refine ⟨le_trans (div_nonneg (Nat.cast_nonneg i) hdenR.le) hu.1, le_trans hu.2 ?_⟩
    dsimp only [b]; rw [div_le_div_iff₀ hdenR (by norm_num : (0 : ℝ) < 2)]
    have : (2 : ℝ) * ((i + 1 : ℕ) : ℝ) ≤ (den : ℝ) := by exact_mod_cast hhi
    linarith
  have hm_mem : m ∈ Icc a b := ⟨by dsimp only [m]; linarith, by dsimp only [m]; linarith⟩
  have hh_eq : b - a = ((1 : ℤ) : ℝ) / (den : ℝ) := by
    dsimp only [a, b]; push_cast; ring
  have hm_eq : m = ((2 * (i : ℤ) + 1 : ℤ) : ℝ) / ((2 * den : ℕ) : ℝ) := by
    dsimp only [m, a, b]; push_cast; field_simp [hdenR.ne']; ring
  have hh : MemFIv (b - a) (fConst 1 den) := by rw [hh_eq]; exact memFIv_fConst 1 hden
  have hum : MemFIv m (fConst (2 * (i : ℤ) + 1) (2 * den)) := by
    rw [hm_eq]; exact memFIv_fConst (2 * (i : ℤ) + 1) (by omega)
  rw [zone1Sub_def]; dsimp only
  set uIv : FIv := ⟨(fConst (i : ℤ) den).lo, (fConst (i + 1 : ℤ) den).hi⟩
  have huIv : ∀ u ∈ Icc a b, MemFIv u uIv := memFIv_subinterval hden
  obtain ⟨k', k'', hjk⟩ := memJet2_prawitzKernelJet aInv hx huIv hI
  obtain ⟨km', km'', hjkm⟩ := memJet2_prawitzKernelJet aInv hx
    (fun u hu ↦ by rw [mem_singleton_iff.mp hu]; exact hum)
    (singleton_subset_iff.mpr (hI hm_mem))
  have hjkmV : MemFIv (prawitzKernelSmooth aInv x m)
      (prawitzKernelJet aInv xIv (fConst (2 * (i : ℤ) + 1) (2 * den))).v :=
    ((memJet2_iff _ _ _ _ _).mp hjkm m (mem_singleton m)).2.2.1
  have hjU := memJet2_jVar huIv
  have hjExp := memJet2_jExpNonpos
    (memJet2_jScale (memFIv_fNeg ht2h) (memJet2_jMul hjU hjU))
    (fun u _ ↦ by
      have : 0 ≤ (T ^ 2 / 2) * (u * u) := mul_nonneg (by positivity) (mul_self_nonneg u)
      linarith)
  have hem : MemFIv (Real.exp (-(T ^ 2 / 2) * (m * m)))
      (fExpNonpos (fNeg (fMul t2hIv (fMul (fConst (2 * (i : ℤ) + 1) (2 * den))
        (fConst (2 * (i : ℤ) + 1) (2 * den)))))) := by
    have he1 := memFIv_fNeg (memFIv_fMul ht2h (memFIv_fMul hum hum))
    have heq : -(T ^ 2 / 2 * (m * m)) = -(T ^ 2 / 2) * (m * m) := by ring
    rw [← heq]
    have hnn : 0 ≤ T ^ 2 / 2 * (m * m) := mul_nonneg (by positivity) (mul_self_nonneg m)
    exact memFIv_fExpNonpos he1 (by linarith)
  have ht3_congr :
      ∫ u in a..b, prawitzKernel u x T * Real.exp (-(T * u) ^ 2 / 2) =
      ∫ u in a..b, prawitzKernelSmooth aInv x u * Real.exp (-(T ^ 2 / 2) * (u * u)) := by
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le hab] at hu
    rw [prawitzKernelSmooth_eq (hI hu)]
    congr 2; ring
  have ht3 := integral_le_midUb hab hh (memJet2_jMul hjk hjExp) (memFIv_fMul hjkmV hem)
  rw [← ht3_congr] at ht3
  have hjCosPi := memJet2_jCos (memJet2_jScale memFIv_fPi hjU)
  have hcos_nn : ∀ u ∈ Icc a b, 0 ≤ Real.cos (Real.pi * u) := fun u hu ↦
    Real.cos_nonneg_of_mem_Icc
      ⟨by nlinarith [(hI hu).1, Real.pi_pos], by nlinarith [(hI hu).2, Real.pi_pos]⟩
  obtain ⟨cp', cp'', hjCPow⟩ := memJet2_jPowNN hjCosPi hcos_nn (aInv * aInv)
  have hjG := memJet2_jSub hjExp hjCPow
  have hcm : MemFIv (Real.cos (Real.pi * m))
      (fClampLo (fCos (fMul fPi (fConst (2 * (i : ℤ) + 1) (2 * den)))) 0) :=
    memFIv_fClampLo (memFIv_fCos (memFIv_fMul memFIv_fPi hum)) (by simpa using hcos_nn m hm_mem)
  have hgm := memFIv_fSub hem
    (memFIv_fPowNN hcm (le_fClampLo_lo _ 0) (aInv * aInv))
  have ht1_congr :
      ∫ u in a..b, |prawitzKernel u x T| * rademacherCharFunGap (T * u) (1 / (aInv : ℝ)) =
      ∫ u in a..b, |prawitzKernelSmooth aInv x u| *
        (Real.exp (-(T ^ 2 / 2) * (u * u)) - (Real.cos (Real.pi * u)) ^ (aInv * aInv)) := by
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le hab] at hu
    rw [prawitzKernelSmooth_eq (hI hu), rademacherCharFunGap_eq_natPow haInv (hI hu)]
  have ht1 := integral_abs_mul_le_absMulUb hab hh hjk hjkmV hjG hgm
    (fun u hu ↦ rademacherCharFunGap_nonneg_on (hI hu))
  rw [← ht1_congr] at ht1
  push_cast; rw [add_div]
  exact add_le_add ht3 ht1

private lemma intervalIntegrable_zone2_rev {aInv : ℕ} (haInv : 1 ≤ aInv) (x : ℝ)
    {a b : ℝ} (hab : a ≤ b) (hI : Icc a b ⊆ Icc (0 : ℝ) (1 / 2)) :
    IntervalIntegrable
      (fun v ↦ |prawitzKernel (1 - v) x (Real.pi * (aInv : ℝ))| *
        rademacherCharFunCap (Real.pi * (aInv : ℝ) * (1 - v)) (1 / (aInv : ℝ))) volume a b := by
  set T : ℝ := Real.pi * (aInv : ℝ)
  have hk : ContinuousOn (fun v ↦ |prawitzKernel (1 - v) x T|) (Icc a b) := by
    refine ((continuousOn_prawitzKernel x T).comp (continuous_const.sub continuous_id).continuousOn
      fun v hv ↦ ?_).abs
    change 1 - v ∈ Icc (0 : ℝ) 1
    exact ⟨by linarith [(hI hv).2], by linarith [(hI hv).1]⟩
  have hmeas : AEStronglyMeasurable
      (fun v ↦ |prawitzKernel (1 - v) x T| * rademacherCharFunCap (T * (1 - v)) (1 / (aInv : ℝ)))
      (volume.restrict (Ioc a b)) := by
    have hm1 : Measurable (fun v : ℝ ↦ |prawitzKernel (1 - v) x T|) :=
      continuous_abs.measurable.comp
        (measurable_prawitzKernel.comp
          ((measurable_const.sub measurable_id).prodMk
            (measurable_const.prodMk measurable_const)))
    have hm2 : Measurable
        (fun v : ℝ ↦ rademacherCharFunCap (T * (1 - v)) (1 / (aInv : ℝ))) := by
      have : (fun v : ℝ ↦ rademacherCharFunCap (T * (1 - v)) (1 / (aInv : ℝ))) =
          fun v ↦ if 1 / (aInv : ℝ) * (T * (1 - v)) ≤ prawitzTheta then
            Real.exp (-(T * (1 - v)) ^ 2 / 2)
          else if 1 / (aInv : ℝ) * (T * (1 - v)) ≤ Real.pi then
            (-Real.cos (1 / (aInv : ℝ) * (T * (1 - v)))) ^ (1 / (1 / (aInv : ℝ)) ^ 2)
          else 1 := by ext v; exact rademacherCharFunCap_def _ _
      rw [this]
      have hlin : Measurable (fun v : ℝ ↦ 1 / (aInv : ℝ) * (T * (1 - v))) := by fun_prop
      refine Measurable.ite (measurableSet_le hlin measurable_const) (by fun_prop)
        (Measurable.ite (measurableSet_le hlin measurable_const)
          ((Real.continuous_cos.measurable.comp hlin).neg.pow_const _) measurable_const)
    exact (hm1.mul hm2).aestronglyMeasurable
  have hdom : IntervalIntegrable (fun v ↦ |prawitzKernel (1 - v) x T| * 2) volume a b :=
    (hk.mul continuousOn_const).intervalIntegrable_of_Icc hab
  refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr ?_
  refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hdom).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
  have hvI : v ∈ Icc a b := Ioc_subset_Icc_self hv
  have hcos_nn : 0 ≤ Real.cos (Real.pi * v) :=
    Real.cos_nonneg_of_mem_Icc
      ⟨by nlinarith [(hI hvI).1, Real.pi_pos], by nlinarith [(hI hvI).2, Real.pi_pos]⟩
  have hcap_nn : 0 ≤ rademacherCharFunCap (T * (1 - v)) (1 / (aInv : ℝ)) := by
    rw [rademacherCharFunCap_def]
    split_ifs
    · exact (Real.exp_pos _).le
    · exact Real.rpow_nonneg (by
        have h1 : 1 / (aInv : ℝ) * (T * (1 - v)) = Real.pi - Real.pi * v := by
          have ha_ne : (aInv : ℝ) ≠ 0 := by positivity
          dsimp only [T]; field_simp [ha_ne]
        rw [h1, Real.cos_pi_sub, neg_neg]; exact hcos_nn) _
    · exact zero_le_one
  have hcap_le2 : rademacherCharFunCap (T * (1 - v)) (1 / (aInv : ℝ)) ≤ 2 := by
    have h1 := rademacherCharFunCap_le_on haInv (hI hvI)
    have h2 : (Real.cos (Real.pi * v)) ^ (aInv * aInv) ≤ 1 :=
      pow_le_one₀ hcos_nn (Real.cos_le_one _)
    have h3 : Real.exp (-((Real.pi * (aInv : ℝ)) ^ 2 / 2) * ((1 - v) * (1 - v))) ≤ 1 := by
      refine Real.exp_le_one_iff.mpr ?_
      have hnn : 0 ≤ ((Real.pi * (aInv : ℝ)) ^ 2 / 2) * ((1 - v) * (1 - v)) :=
        mul_nonneg (by positivity) (mul_self_nonneg _)
      linarith
    linarith
  rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg hcap_nn]
  exact mul_le_mul_of_nonneg_left hcap_le2 (abs_nonneg _)

private lemma zone2Sub_exp_term_le {aInv : ℕ} {x : ℝ} {t2hIv : FIv}
    {den : ℕ} {a b : ℝ} (hab : a ≤ b)
    (hh : MemFIv (b - a) (fConst 1 den))
    (hI : Icc a b ⊆ Icc (0 : ℝ) (1 / 2))
    (ht2h : MemFIv ((Real.pi * (aInv : ℝ)) ^ 2 / 2) t2hIv)
    {vIv : FIv} (hvIv : ∀ v ∈ Icc a b, MemFIv v vIv)
    {jk2 : Jet2} {k' k'' : ℝ → ℝ}
    (hjk2 : MemJet2 (prawitzKernelRevSmooth aInv x) k' k'' (Icc a b) jk2)
    (hm_mem : (a + b) / 2 ∈ Icc a b) :
    ∫ v in a..b, |prawitzKernelRevSmooth aInv x v| *
        Real.exp (-((Real.pi * (aInv : ℝ)) ^ 2 / 2) * ((1 - v) * (1 - v))) ≤
      let uLo := iMax 0 (fpScaleZ - vIv.hi)
      let eHi := (fExpNonpos (fNeg (fMul t2hIv (fMul ⟨uLo, uLo⟩ ⟨uLo, uLo⟩)))).hi
      let kAbs := (fAbs jk2.v).hi
      ((fMul (fConst 1 den) (fMul ⟨0, kAbs⟩ ⟨0, eHi⟩)).hi : ℝ) / (fpScale : ℝ) := by
  dsimp only
  generalize huLo_eq : iMax 0 (fpScaleZ - vIv.hi) = uLo
  generalize heHi_eq : (fExpNonpos (fNeg (fMul t2hIv (fMul ⟨uLo, uLo⟩ ⟨uLo, uLo⟩)))).hi = eHi
  generalize hkAbs_eq : (fAbs jk2.v).hi = kAbs
  set T : ℝ := Real.pi * (aInv : ℝ)
  have huLo_nn : (0 : ℝ) ≤ (uLo : ℝ) / (fpScale : ℝ) := by
    rw [← huLo_eq, iMax_eq_max]; push_cast [Int.cast_max]
    exact div_nonneg (le_max_left _ _) fpScale_pos.le
  have huLo_le : ∀ v ∈ Icc a b, (uLo : ℝ) / (fpScale : ℝ) ≤ 1 - v := by
    intro v hv
    have hv_hi := ((memFIv_iff _ _).mp (hvIv v hv)).2
    rw [← huLo_eq, iMax_eq_max]; push_cast [Int.cast_max]
    rw [div_le_iff₀ fpScale_pos, max_le_iff]
    refine ⟨by nlinarith [(hI hv).2, fpScale_pos], ?_⟩
    rw [← div_le_iff₀ fpScale_pos, sub_div, fpScaleZ_cast, div_self fpScale_pos.ne']
    linarith
  have heHi_mem : MemFIv (Real.exp (-(T ^ 2 / 2 * (((uLo : ℝ) / (fpScale : ℝ)) *
      ((uLo : ℝ) / (fpScale : ℝ))))))
      (fExpNonpos (fNeg (fMul t2hIv (fMul ⟨uLo, uLo⟩ ⟨uLo, uLo⟩)))) :=
    memFIv_fExpNonpos
      (memFIv_fNeg (memFIv_fMul ht2h (memFIv_fMul (memFIv_pt uLo) (memFIv_pt uLo))))
      (by
        have hnn : 0 ≤ T ^ 2 / 2 * (((uLo : ℝ) / (fpScale : ℝ)) *
            ((uLo : ℝ) / (fpScale : ℝ))) :=
          mul_nonneg (by positivity) (mul_self_nonneg _)
        linarith)
  have heHi_ub :
      Real.exp (-(T ^ 2 / 2 * (((uLo : ℝ) / (fpScale : ℝ)) * ((uLo : ℝ) / (fpScale : ℝ))))) ≤
        (eHi : ℝ) / (fpScale : ℝ) := by
    rw [← heHi_eq]; exact ((memFIv_iff _ _).mp heHi_mem).2
  have heHi_nn : (0 : ℝ) ≤ (eHi : ℝ) / (fpScale : ℝ) :=
    le_trans (Real.exp_pos _).le heHi_ub
  have hkAbs_bd : ∀ v ∈ Icc a b,
      |prawitzKernelRevSmooth aInv x v| ≤ (kAbs : ℝ) / (fpScale : ℝ) := by
    intro v hv
    rw [← hkAbs_eq]
    exact ((memFIv_iff _ _).mp (memFIv_fAbs ((memJet2_iff _ _ _ _ _).mp hjk2 v hv).2.2.1)).2
  have hkAbs_nn : (0 : ℝ) ≤ (kAbs : ℝ) / (fpScale : ℝ) :=
    le_trans (abs_nonneg _) (hkAbs_bd ((a + b) / 2) hm_mem)
  have htExp_pt : ∀ v ∈ Icc a b,
      |prawitzKernelRevSmooth aInv x v| * Real.exp (-(T ^ 2 / 2) * ((1 - v) * (1 - v))) ≤
        ((kAbs : ℝ) / (fpScale : ℝ)) * ((eHi : ℝ) / (fpScale : ℝ)) := by
    intro v hv
    have hexp_le :
        Real.exp (-(T ^ 2 / 2) * ((1 - v) * (1 - v))) ≤ (eHi : ℝ) / (fpScale : ℝ) := by
      refine le_trans (Real.exp_le_exp.mpr ?_) heHi_ub
      have hsq :
          ((uLo : ℝ) / (fpScale : ℝ)) * ((uLo : ℝ) / (fpScale : ℝ)) ≤ (1 - v) * (1 - v) :=
        mul_self_le_mul_self huLo_nn (huLo_le v hv)
      nlinarith [sq_nonneg T]
    exact mul_le_mul (hkAbs_bd v hv) hexp_le (Real.exp_pos _).le hkAbs_nn
  have hexp_cont : Continuous (fun v : ℝ ↦ Real.exp (-(T ^ 2 / 2) * ((1 - v) * (1 - v)))) :=
    Real.continuous_exp.comp
      (continuous_const.mul ((continuous_const.sub continuous_id).mul
        (continuous_const.sub continuous_id)))
  have hmul_const : ∫ _ in a..b, ((kAbs : ℝ) / (fpScale : ℝ)) * ((eHi : ℝ) / (fpScale : ℝ)) =
      (b - a) * (((kAbs : ℝ) / (fpScale : ℝ)) * ((eHi : ℝ) / (fpScale : ℝ))) := by
    simp [intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hint_le : ∫ v in a..b, |prawitzKernelRevSmooth aInv x v| *
        Real.exp (-(T ^ 2 / 2) * ((1 - v) * (1 - v))) ≤
      (b - a) * (((kAbs : ℝ) / (fpScale : ℝ)) * ((eHi : ℝ) / (fpScale : ℝ))) := by
    rw [← hmul_const]
    refine intervalIntegral.integral_mono_on hab ?_ intervalIntegrable_const htExp_pt
    exact (hjk2.continuousOn.abs.mul hexp_cont.continuousOn).intervalIntegrable_of_Icc hab
  have hm1 : MemFIv ((kAbs : ℝ) / (fpScale : ℝ)) ⟨0, kAbs⟩ := by
    rw [memFIv_iff]; exact ⟨by simpa using hkAbs_nn, le_rfl⟩
  have hm2 : MemFIv ((eHi : ℝ) / (fpScale : ℝ)) ⟨0, eHi⟩ := by
    rw [memFIv_iff]; exact ⟨by simpa using heHi_nn, le_rfl⟩
  exact le_trans hint_le ((memFIv_iff _ _).mp (memFIv_fMul hh (memFIv_fMul hm1 hm2))).2

private lemma zone2Sub_sound {aInv : ℕ} (haInv : 1 ≤ aInv) {x : ℝ} {xIv t2hIv : FIv}
    (hx : MemFIv x xIv) (ht2h : MemFIv ((Real.pi * (aInv : ℝ)) ^ 2 / 2) t2hIv)
    {den i : ℕ} (hden : 0 < den) (hhi : 2 * (i + 1) ≤ den) :
    ∫ v in ((i : ℝ) / (den : ℝ))..(((i + 1 : ℕ) : ℝ) / (den : ℝ)),
      |prawitzKernel (1 - v) x (Real.pi * (aInv : ℝ))| *
        rademacherCharFunCap (Real.pi * (aInv : ℝ) * (1 - v)) (1 / (aInv : ℝ)) ≤
      (zone2Sub aInv xIv t2hIv den i : ℝ) / (fpScale : ℝ) := by
  set T : ℝ := Real.pi * (aInv : ℝ)
  set a : ℝ := (i : ℝ) / (den : ℝ)
  set b : ℝ := ((i + 1 : ℕ) : ℝ) / (den : ℝ)
  set m : ℝ := (a + b) / 2
  have hdenR : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden
  have hab : a ≤ b := by
    dsimp only [a, b]; push_cast; exact div_le_div_of_nonneg_right (by linarith) hdenR.le
  have hI : Icc a b ⊆ Icc (0 : ℝ) (1 / 2) := by
    intro v hv
    refine ⟨le_trans (div_nonneg (Nat.cast_nonneg i) hdenR.le) hv.1, le_trans hv.2 ?_⟩
    dsimp only [b]; rw [div_le_div_iff₀ hdenR (by norm_num : (0 : ℝ) < 2)]
    have : (2 : ℝ) * ((i + 1 : ℕ) : ℝ) ≤ (den : ℝ) := by exact_mod_cast hhi
    linarith
  have hm_mem : m ∈ Icc a b := ⟨by dsimp only [m]; linarith, by dsimp only [m]; linarith⟩
  have hh_eq : b - a = ((1 : ℤ) : ℝ) / (den : ℝ) := by
    dsimp only [a, b]; push_cast; ring
  have hm_eq : m = ((2 * (i : ℤ) + 1 : ℤ) : ℝ) / ((2 * den : ℕ) : ℝ) := by
    dsimp only [m, a, b]; push_cast; field_simp [hdenR.ne']; ring
  have hh : MemFIv (b - a) (fConst 1 den) := by rw [hh_eq]; exact memFIv_fConst 1 hden
  have hvm : MemFIv m (fConst (2 * (i : ℤ) + 1) (2 * den)) := by
    rw [hm_eq]; exact memFIv_fConst (2 * (i : ℤ) + 1) (by omega)
  have hcap_int : IntervalIntegrable
      (fun v ↦ |prawitzKernel (1 - v) x T| * rademacherCharFunCap (T * (1 - v)) (1 / (aInv : ℝ)))
      volume a b :=
    intervalIntegrable_zone2_rev haInv x hab hI
  have hcos_nn : ∀ v ∈ Icc a b, 0 ≤ Real.cos (Real.pi * v) := fun v hv ↦
    Real.cos_nonneg_of_mem_Icc
      ⟨by nlinarith [(hI hv).1, Real.pi_pos], by nlinarith [(hI hv).2, Real.pi_pos]⟩
  have hexp_cont : Continuous (fun v : ℝ ↦ Real.exp (-(T ^ 2 / 2) * ((1 - v) * (1 - v)))) :=
    Real.continuous_exp.comp
      (continuous_const.mul ((continuous_const.sub continuous_id).mul
        (continuous_const.sub continuous_id)))
  rw [zone2Sub_def]
  generalize hvIv_eq : (⟨(fConst (i : ℤ) den).lo, (fConst (i + 1 : ℤ) den).hi⟩ : FIv) = vIv
  have hvIv : ∀ v ∈ Icc a b, MemFIv v vIv := by
    rw [← hvIv_eq]; exact memFIv_subinterval hden
  obtain ⟨k', k'', hjk2⟩ := memJet2_prawitzKernelRevJet aInv hx hvIv hI
  obtain ⟨km', km'', hjk2m⟩ := memJet2_prawitzKernelRevJet aInv hx
    (fun v hv ↦ by rw [mem_singleton_iff.mp hv]; exact hvm)
    (singleton_subset_iff.mpr (hI hm_mem))
  have hjk2mV : MemFIv (prawitzKernelRevSmooth aInv x m)
      (prawitzKernelRevJet aInv xIv (fConst (2 * (i : ℤ) + 1) (2 * den))).v :=
    ((memJet2_iff _ _ _ _ _).mp hjk2m m (mem_singleton m)).2.2.1
  have hjV := memJet2_jVar hvIv
  have hjCosV := memJet2_jCos (memJet2_jScale memFIv_fPi hjV)
  obtain ⟨cp', cp'', hjCPow⟩ := memJet2_jPowNN hjCosV hcos_nn (aInv * aInv)
  have hcm : MemFIv (Real.cos (Real.pi * m))
      (fClampLo (fCos (fMul fPi (fConst (2 * (i : ℤ) + 1) (2 * den)))) 0) :=
    memFIv_fClampLo (memFIv_fCos (memFIv_fMul memFIv_fPi hvm)) (by simpa using hcos_nn m hm_mem)
  have hcpowM := memFIv_fPowNN hcm (le_fClampLo_lo _ 0) (aInv * aInv)
  have htCPow := integral_abs_mul_le_absMulUb hab hh hjk2 hjk2mV hjCPow hcpowM
    (fun v hv ↦ pow_nonneg (hcos_nn v hv) (aInv * aInv))
  have htExp := zone2Sub_exp_term_le hab hh hI ht2h hvIv hjk2 hm_mem
  have hint1 : IntervalIntegrable
      (fun v ↦ |prawitzKernelRevSmooth aInv x v| * (Real.cos (Real.pi * v)) ^ (aInv * aInv))
      volume a b :=
    (hjk2.continuousOn.abs.mul hjCPow.continuousOn).intervalIntegrable_of_Icc hab
  have hint2 : IntervalIntegrable
      (fun v ↦ |prawitzKernelRevSmooth aInv x v| *
        Real.exp (-(T ^ 2 / 2) * ((1 - v) * (1 - v)))) volume a b :=
    (hjk2.continuousOn.abs.mul hexp_cont.continuousOn).intervalIntegrable_of_Icc hab
  have hmono :
      ∫ v in a..b,
        |prawitzKernel (1 - v) x T| * rademacherCharFunCap (T * (1 - v)) (1 / (aInv : ℝ)) ≤
      (∫ v in a..b, |prawitzKernelRevSmooth aInv x v| * (Real.cos (Real.pi * v)) ^ (aInv * aInv)) +
      (∫ v in a..b, |prawitzKernelRevSmooth aInv x v| *
        Real.exp (-(T ^ 2 / 2) * ((1 - v) * (1 - v)))) := by
    rw [← intervalIntegral.integral_add hint1 hint2]
    refine intervalIntegral.integral_mono_on hab hcap_int (hint1.add hint2) fun v hv ↦ ?_
    rw [prawitzKernelRevSmooth_eq (hI hv), ← mul_add]
    exact mul_le_mul_of_nonneg_left (rademacherCharFunCap_le_on haInv (hI hv)) (abs_nonneg _)
  dsimp only
  rw [Int.cast_add, add_div]
  exact le_trans hmono (add_le_add htCPow htExp)

private lemma sumRange_integral_le {F : ℝ → ℝ} {g : ℕ → ℤ} {den start : ℕ} (hden : 0 < den) :
    ∀ n : ℕ,
      (∀ k < n, IntervalIntegrable F volume
          (((start + k : ℕ) : ℝ) / (den : ℝ)) (((start + k + 1 : ℕ) : ℝ) / (den : ℝ))) →
      (∀ k < n,
          ∫ u in (((start + k : ℕ) : ℝ) / (den : ℝ))..(((start + k + 1 : ℕ) : ℝ) / (den : ℝ)),
          F u ≤ (g (start + k) : ℝ) / (fpScale : ℝ)) →
      ∫ u in ((start : ℝ) / (den : ℝ))..(((start + n : ℕ) : ℝ) / (den : ℝ)), F u ≤
        (sumRange g start n : ℝ) / (fpScale : ℝ)
  | 0, _, _ => by
      rw [sumRange_zero]; simp
  | n + 1, hint, hbd => by
      have hih := sumRange_integral_le hden n
        (fun k hk ↦ hint k (Nat.lt_succ_of_lt hk))
        (fun k hk ↦ hbd k (Nat.lt_succ_of_lt hk))
      have hint_prev_all : ∀ j ≤ n, IntervalIntegrable F volume ((start : ℝ) / (den : ℝ))
          (((start + j : ℕ) : ℝ) / (den : ℝ)) := by
        intro j
        induction j with
        | zero => intro _; simp
        | succ m ihm =>
            intro hle
            have h1 := ihm (Nat.le_of_succ_le hle)
            have h2 := hint m (Nat.lt_succ_of_le (Nat.le_of_succ_le hle))
            have heq : ((start + (m + 1) : ℕ) : ℝ) / (den : ℝ) =
                ((start + m + 1 : ℕ) : ℝ) / (den : ℝ) := by push_cast; ring
            rw [heq]
            exact h1.trans h2
      have hint_prev := hint_prev_all n le_rfl
      have hstep := hbd n (Nat.lt_succ_self n)
      have hlast := hint n (Nat.lt_succ_self n)
      have heq_end : ((start + (n + 1) : ℕ) : ℝ) / (den : ℝ) =
          ((start + n + 1 : ℕ) : ℝ) / (den : ℝ) := by push_cast; ring
      rw [sumRange_succ, heq_end,
        ← intervalIntegral.integral_add_adjacent_intervals hint_prev hlast, Int.cast_add, add_div]
      exact add_le_add hih hstep

private lemma intervalIntegrable_zone1_parts {aInv : ℕ} (haInv : 1 ≤ aInv) (x : ℝ)
    {a b : ℝ} (hab : a ≤ b) (hI : Icc a b ⊆ Icc (0 : ℝ) (1 / 2)) :
    IntervalIntegrable
      (fun u ↦ prawitzKernel u x (Real.pi * (aInv : ℝ)) *
        Real.exp (-(Real.pi * (aInv : ℝ) * u) ^ 2 / 2)) volume a b ∧
    IntervalIntegrable
      (fun u ↦ |prawitzKernel u x (Real.pi * (aInv : ℝ))| *
        rademacherCharFunGap (Real.pi * (aInv : ℝ) * u) (1 / (aInv : ℝ))) volume a b := by
  have hk : ContinuousOn (fun u ↦ prawitzKernel u x (Real.pi * (aInv : ℝ))) (Icc a b) :=
    (continuousOn_prawitzKernel x (Real.pi * (aInv : ℝ))).mono
      (hI.trans (Icc_subset_Icc_right (by norm_num)))
  have hexp : ContinuousOn (fun u ↦ Real.exp (-(Real.pi * (aInv : ℝ) * u) ^ 2 / 2)) (Icc a b) :=
    (Real.continuous_exp.comp
      ((((continuous_const.mul continuous_id).pow 2).neg).div_const 2)).continuousOn
  constructor
  · exact (hk.mul hexp).intervalIntegrable_of_Icc hab
  · have hgap_eq : EqOn
        (fun u ↦ |prawitzKernel u x (Real.pi * (aInv : ℝ))| *
          rademacherCharFunGap (Real.pi * (aInv : ℝ) * u) (1 / (aInv : ℝ)))
        (fun u ↦ |prawitzKernel u x (Real.pi * (aInv : ℝ))| *
          (Real.exp (-((Real.pi * (aInv : ℝ)) ^ 2 / 2) * (u * u)) -
            (Real.cos (Real.pi * u)) ^ (aInv * aInv))) (Icc a b) := fun u hu ↦ by
      dsimp only
      rw [rademacherCharFunGap_eq_natPow haInv (hI hu)]
    have hcont : ContinuousOn
        (fun u ↦ |prawitzKernel u x (Real.pi * (aInv : ℝ))| *
          (Real.exp (-((Real.pi * (aInv : ℝ)) ^ 2 / 2) * (u * u)) -
            (Real.cos (Real.pi * u)) ^ (aInv * aInv))) (Icc a b) :=
      hk.abs.mul ((Real.continuous_exp.comp
        (continuous_const.mul (continuous_id.mul continuous_id))).sub
        ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).pow
          (aInv * aInv))).continuousOn
    exact (hcont.congr hgap_eq).intervalIntegrable_of_Icc hab

/-! ## Parameterized Mesh Certificate and Main Soundness Theorems -/

/-- Parameterized fixed-point Prawitz lower bound with configurable positive subinterval counts
`n1a, n1b, n1c` on `[0, 1/8], [1/8, 1/4], [1/4, 1/2]` in zone 1 and `n2a, n2b, n2c` in zone 2. -/
@[expose] def prawitzLBMesh (n1a n1b n1c n2a n2b n2c aInv : ℕ)
    (xNum : ℤ) (xDen scaleOut : ℕ) : ℤ :=
  let xIv := fConst xNum xDen
  let tIv := fMul fPi (fOfInt (aInv : ℤ))
  let t2hIv := fDivPos (fMul tIv tIv) 2
  let s1a := sumRange (zone1Sub aInv xIv t2hIv (8 * n1a)) 0 n1a
  let s1b := sumRange (zone1Sub aInv xIv t2hIv (8 * n1b)) n1b n1b
  let s1c := sumRange (zone1Sub aInv xIv t2hIv (4 * n1c)) n1c n1c
  let s2a := sumRange (zone2Sub aInv xIv t2hIv (8 * n2a)) 0 n2a
  let s2b := sumRange (zone2Sub aInv xIv t2hIv (8 * n2b)) n2b n2b
  let s2c := sumRange (zone2Sub aInv xIv t2hIv (4 * n2c)) n2c n2c
  let tot := s1a + s1b + s1c + s2a + s2b + s2c
  fFloor ((500000000 - tot) * (scaleOut : ℤ)) fpScaleZ

/-- Definitional equality for `prawitzLBMesh`. -/
theorem prawitzLBMesh_def (n1a n1b n1c n2a n2b n2c aInv : ℕ)
    (xNum : ℤ) (xDen scaleOut : ℕ) :
    prawitzLBMesh n1a n1b n1c n2a n2b n2c aInv xNum xDen scaleOut =
      let xIv := fConst xNum xDen
      let tIv := fMul fPi (fOfInt (aInv : ℤ))
      let t2hIv := fDivPos (fMul tIv tIv) 2
      let s1a := sumRange (zone1Sub aInv xIv t2hIv (8 * n1a)) 0 n1a
      let s1b := sumRange (zone1Sub aInv xIv t2hIv (8 * n1b)) n1b n1b
      let s1c := sumRange (zone1Sub aInv xIv t2hIv (4 * n1c)) n1c n1c
      let s2a := sumRange (zone2Sub aInv xIv t2hIv (8 * n2a)) 0 n2a
      let s2b := sumRange (zone2Sub aInv xIv t2hIv (8 * n2b)) n2b n2b
      let s2c := sumRange (zone2Sub aInv xIv t2hIv (4 * n2c)) n2c n2c
      let tot := s1a + s1b + s1c + s2a + s2b + s2c
      fFloor ((500000000 - tot) * (scaleOut : ℤ)) fpScaleZ := rfl

/-- Analytic soundness theorem for `prawitzLBMesh` with any positive subinterval counts. -/
theorem prawitzLBMesh_le_rademacherPrawitzBound
    {n1a n1b n1c n2a n2b n2c : ℕ}
    (hn1a : 0 < n1a) (hn1b : 0 < n1b) (hn1c : 0 < n1c)
    (hn2a : 0 < n2a) (hn2b : 0 < n2b) (hn2c : 0 < n2c)
    (aInv : ℕ) (haInv : 1 ≤ aInv) (xNum : ℤ) (xDen : ℕ) (hxDen : 0 < xDen)
    (scaleOut : ℕ) (hscale : 0 < scaleOut) :
    (prawitzLBMesh n1a n1b n1c n2a n2b n2c aInv xNum xDen scaleOut : ℝ) / scaleOut ≤
      ProbabilityTheory.rademacherPrawitzBound
        (1 / (aInv : ℝ)) ((xNum : ℝ) / xDen) (Real.pi * aInv) (1 / 2) := by
  set x : ℝ := (xNum : ℝ) / (xDen : ℝ)
  set T : ℝ := Real.pi * (aInv : ℝ)
  set xIv : FIv := fConst xNum xDen
  set tIv : FIv := fMul fPi (fOfInt (aInv : ℤ))
  set t2hIv : FIv := fDivPos (fMul tIv tIv) 2
  have hx : MemFIv x xIv := memFIv_fConst xNum hxDen
  have haIv : MemFIv (aInv : ℝ) (fOfInt (aInv : ℤ)) := by simpa using memFIv_fOfInt (aInv : ℤ)
  have htIv : MemFIv T tIv := memFIv_fMul memFIv_fPi haIv
  have ht2h : MemFIv (T ^ 2 / 2) t2hIv := by
    have h := memFIv_fDivPos (memFIv_fMul htIv htIv) (by norm_num : (0 : ℤ) < 2)
    have heq : T * T / ((2 : ℤ) : ℝ) = T ^ 2 / 2 := by push_cast; ring
    rwa [heq] at h
  let F1 : ℝ → ℝ := fun u ↦
    prawitzKernel u x T * Real.exp (-(T * u) ^ 2 / 2) +
      |prawitzKernel u x T| * rademacherCharFunGap (T * u) (1 / (aInv : ℝ))
  let F2 : ℝ → ℝ := fun v ↦
    |prawitzKernel (1 - v) x T| * rademacherCharFunCap (T * (1 - v)) (1 / (aInv : ℝ))
  have hzone1_block : ∀ (den start n : ℕ), 0 < den → 2 * (start + n) ≤ den →
      ∫ u in ((start : ℝ) / (den : ℝ))..(((start + n : ℕ) : ℝ) / (den : ℝ)), F1 u ≤
        (sumRange (zone1Sub aInv xIv t2hIv den) start n : ℝ) / (fpScale : ℝ) := by
    intro den start n hden hhi
    refine sumRange_integral_le hden n ?_ ?_
    · intro k hk
      have hdenR : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden
      have hab : ((start + k : ℕ) : ℝ) / (den : ℝ) ≤ ((start + k + 1 : ℕ) : ℝ) / (den : ℝ) := by
        push_cast; exact div_le_div_of_nonneg_right (by linarith) hdenR.le
      have hsub :
          Icc (((start + k : ℕ) : ℝ) / (den : ℝ)) (((start + k + 1 : ℕ) : ℝ) / (den : ℝ)) ⊆
          Icc (0 : ℝ) (1 / 2) := fun u hu ↦ by
        refine ⟨le_trans (div_nonneg (Nat.cast_nonneg _) hdenR.le) hu.1, le_trans hu.2 ?_⟩
        rw [div_le_div_iff₀ hdenR (by norm_num : (0 : ℝ) < 2)]
        have : (2 : ℝ) * ((start + k + 1 : ℕ) : ℝ) ≤ (den : ℝ) := by
          exact_mod_cast (by omega : 2 * (start + k + 1) ≤ den)
        linarith
      have hp := intervalIntegrable_zone1_parts haInv x hab hsub
      exact hp.1.add hp.2
    · intro k hk
      have hdenR : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden
      have hab : ((start + k : ℕ) : ℝ) / (den : ℝ) ≤ ((start + k + 1 : ℕ) : ℝ) / (den : ℝ) := by
        push_cast; exact div_le_div_of_nonneg_right (by linarith) hdenR.le
      have hsub :
          Icc (((start + k : ℕ) : ℝ) / (den : ℝ)) (((start + k + 1 : ℕ) : ℝ) / (den : ℝ)) ⊆
          Icc (0 : ℝ) (1 / 2) := fun u hu ↦ by
        refine ⟨le_trans (div_nonneg (Nat.cast_nonneg _) hdenR.le) hu.1, le_trans hu.2 ?_⟩
        rw [div_le_div_iff₀ hdenR (by norm_num : (0 : ℝ) < 2)]
        have : (2 : ℝ) * ((start + k + 1 : ℕ) : ℝ) ≤ (den : ℝ) := by
          exact_mod_cast (by omega : 2 * (start + k + 1) ≤ den)
        linarith
      have hp := intervalIntegrable_zone1_parts haInv x hab hsub
      rw [intervalIntegral.integral_add hp.1 hp.2]
      exact zone1Sub_sound haInv hx ht2h hden (by omega)
  have hzone2_block : ∀ (den start n : ℕ), 0 < den → 2 * (start + n) ≤ den →
      ∫ v in ((start : ℝ) / (den : ℝ))..(((start + n : ℕ) : ℝ) / (den : ℝ)), F2 v ≤
        (sumRange (zone2Sub aInv xIv t2hIv den) start n : ℝ) / (fpScale : ℝ) := by
    intro den start n hden hhi
    refine sumRange_integral_le hden n ?_ ?_
    · intro k hk
      have hdenR : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden
      have hab : ((start + k : ℕ) : ℝ) / (den : ℝ) ≤ ((start + k + 1 : ℕ) : ℝ) / (den : ℝ) := by
        push_cast; exact div_le_div_of_nonneg_right (by linarith) hdenR.le
      have hsub :
          Icc (((start + k : ℕ) : ℝ) / (den : ℝ)) (((start + k + 1 : ℕ) : ℝ) / (den : ℝ)) ⊆
          Icc (0 : ℝ) (1 / 2) := fun v hv ↦ by
        refine ⟨le_trans (div_nonneg (Nat.cast_nonneg _) hdenR.le) hv.1, le_trans hv.2 ?_⟩
        rw [div_le_div_iff₀ hdenR (by norm_num : (0 : ℝ) < 2)]
        have : (2 : ℝ) * ((start + k + 1 : ℕ) : ℝ) ≤ (den : ℝ) := by
          exact_mod_cast (by omega : 2 * (start + k + 1) ≤ den)
        linarith
      exact intervalIntegrable_zone2_rev haInv x hab hsub
    · intro k hk
      exact zone2Sub_sound haInv hx ht2h hden (by omega)
  have hdiv8_0 : ∀ k : ℕ, 0 < k → ((0 : ℕ) : ℝ) / ((8 * k : ℕ) : ℝ) = 0 := fun _ _ ↦ by simp
  have hdiv8_1 : ∀ k : ℕ, 0 < k → ((k : ℕ) : ℝ) / ((8 * k : ℕ) : ℝ) = 1 / 8 := fun k hk ↦ by
    have hkR : (k : ℝ) ≠ 0 := by positivity
    push_cast; field_simp [hkR]
  have hdiv8_2 : ∀ k : ℕ, 0 < k → ((k + k : ℕ) : ℝ) / ((8 * k : ℕ) : ℝ) = 1 / 4 := fun k hk ↦ by
    have hkR : (k : ℝ) ≠ 0 := by positivity
    push_cast; field_simp [hkR]; ring
  have hdiv4_1 : ∀ k : ℕ, 0 < k → ((k : ℕ) : ℝ) / ((4 * k : ℕ) : ℝ) = 1 / 4 := fun k hk ↦ by
    have hkR : (k : ℝ) ≠ 0 := by positivity
    push_cast; field_simp [hkR]
  have hdiv4_2 : ∀ k : ℕ, 0 < k → ((k + k : ℕ) : ℝ) / ((4 * k : ℕ) : ℝ) = 1 / 2 := fun k hk ↦ by
    have hkR : (k : ℝ) ≠ 0 := by positivity
    push_cast; field_simp [hkR]; ring
  have hs1a := hzone1_block (8 * n1a) 0 n1a (by omega) (by omega)
  have hs1b := hzone1_block (8 * n1b) n1b n1b (by omega) (by omega)
  have hs1c := hzone1_block (4 * n1c) n1c n1c (by omega) (by omega)
  have hs2a := hzone2_block (8 * n2a) 0 n2a (by omega) (by omega)
  have hs2b := hzone2_block (8 * n2b) n2b n2b (by omega) (by omega)
  have hs2c := hzone2_block (4 * n2c) n2c n2c (by omega) (by omega)
  rw [Nat.zero_add, hdiv8_0 n1a hn1a, hdiv8_1 n1a hn1a] at hs1a
  rw [hdiv8_1 n1b hn1b, hdiv8_2 n1b hn1b] at hs1b
  rw [hdiv4_1 n1c hn1c, hdiv4_2 n1c hn1c] at hs1c
  rw [Nat.zero_add, hdiv8_0 n2a hn2a, hdiv8_1 n2a hn2a] at hs2a
  rw [hdiv8_1 n2b hn2b, hdiv8_2 n2b hn2b] at hs2b
  rw [hdiv4_1 n2c hn2c, hdiv4_2 n2c hn2c] at hs2c
  have hF1_int : ∀ a b : ℝ, a ≤ b → Icc a b ⊆ Icc (0 : ℝ) (1 / 2) →
      IntervalIntegrable F1 volume a b := fun a b hab hsub ↦
    (intervalIntegrable_zone1_parts haInv x hab hsub).1.add
      (intervalIntegrable_zone1_parts haInv x hab hsub).2
  have hI13 :
      (∫ u in (0 : ℝ)..(1 / 2), prawitzKernel u x T * Real.exp (-(T * u) ^ 2 / 2)) +
      (∫ u in (0 : ℝ)..(1 / 2),
        |prawitzKernel u x T| * rademacherCharFunGap (T * u) (1 / (aInv : ℝ))) ≤
      ((sumRange (zone1Sub aInv xIv t2hIv (8 * n1a)) 0 n1a +
        sumRange (zone1Sub aInv xIv t2hIv (8 * n1b)) n1b n1b +
        sumRange (zone1Sub aInv xIv t2hIv (4 * n1c)) n1c n1c : ℤ) : ℝ) / (fpScale : ℝ) := by
    have hp := intervalIntegrable_zone1_parts haInv x (by norm_num : (0 : ℝ) ≤ 1 / 2) Subset.rfl
    rw [← intervalIntegral.integral_add hp.1 hp.2]
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
      (hF1_int 0 (1 / 8) (by norm_num) (Icc_subset_Icc le_rfl (by norm_num)))
      (hF1_int (1 / 8) (1 / 4) (by norm_num) (Icc_subset_Icc (by norm_num) (by norm_num)))
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
      (hF1_int 0 (1 / 4) (by norm_num) (Icc_subset_Icc le_rfl (by norm_num)))
      (hF1_int (1 / 4) (1 / 2) (by norm_num) (Icc_subset_Icc (by norm_num) le_rfl))
    push_cast; rw [add_div, add_div]
    linarith [hsplit1, hsplit2, hs1a, hs1b, hs1c]
  have hI2 :
      ∫ u in (1 / 2 : ℝ)..1,
        |prawitzKernel u x T| * rademacherCharFunCap (T * u) (1 / (aInv : ℝ)) ≤
      ((sumRange (zone2Sub aInv xIv t2hIv (8 * n2a)) 0 n2a +
        sumRange (zone2Sub aInv xIv t2hIv (8 * n2b)) n2b n2b +
        sumRange (zone2Sub aInv xIv t2hIv (4 * n2c)) n2c n2c : ℤ) : ℝ) / (fpScale : ℝ) := by
    have hrev :
        ∫ u in (1 / 2 : ℝ)..1,
          |prawitzKernel u x T| * rademacherCharFunCap (T * u) (1 / (aInv : ℝ)) =
        ∫ v in (0 : ℝ)..(1 / 2), F2 v := by
      have h := intervalIntegral.integral_comp_sub_left
        (fun u ↦ |prawitzKernel u x T| * rademacherCharFunCap (T * u) (1 / (aInv : ℝ))) (1 : ℝ)
        (a := (0 : ℝ)) (b := 1 / 2)
      have hb1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
      have hb2 : (1 : ℝ) - 0 = 1 := by norm_num
      rw [hb1, hb2] at h
      exact h.symm
    rw [hrev]
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_zone2_rev haInv x (by norm_num : (0 : ℝ) ≤ 1 / 8)
        (Icc_subset_Icc le_rfl (by norm_num)))
      (intervalIntegrable_zone2_rev haInv x (by norm_num : (1 / 8 : ℝ) ≤ 1 / 4)
        (Icc_subset_Icc (by norm_num) (by norm_num)))
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_zone2_rev haInv x (by norm_num : (0 : ℝ) ≤ 1 / 4)
        (Icc_subset_Icc le_rfl (by norm_num)))
      (intervalIntegrable_zone2_rev haInv x (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2)
        (Icc_subset_Icc (by norm_num) le_rfl))
    push_cast; rw [add_div, add_div]
    linarith [hsplit1, hsplit2, hs2a, hs2b, hs2c]
  rw [rademacherPrawitzBound_def, prawitzLBMesh_def]; dsimp only
  set tot : ℤ :=
    sumRange (zone1Sub aInv xIv t2hIv (8 * n1a)) 0 n1a +
    sumRange (zone1Sub aInv xIv t2hIv (8 * n1b)) n1b n1b +
    sumRange (zone1Sub aInv xIv t2hIv (4 * n1c)) n1c n1c +
    sumRange (zone2Sub aInv xIv t2hIv (8 * n2a)) 0 n2a +
    sumRange (zone2Sub aInv xIv t2hIv (8 * n2b)) n2b n2b +
    sumRange (zone2Sub aInv xIv t2hIv (4 * n2c)) n2c n2c
  have hscR : (0 : ℝ) < (scaleOut : ℝ) := by exact_mod_cast hscale
  have hsZ : (0 : ℤ) < fpScaleZ := by rw [fpScaleZ_def]; norm_num
  have hfl := fFloor_le_div ((500000000 - tot) * (scaleOut : ℤ)) hsZ
  have hhalf : ((500000000 : ℤ) : ℝ) / (fpScale : ℝ) = 1 / 2 := by
    rw [fpScale_def]; norm_num
  have hbound :
      (fFloor ((500000000 - tot) * (scaleOut : ℤ)) fpScaleZ : ℝ) / (scaleOut : ℝ) ≤
        1 / 2 - (tot : ℝ) / (fpScale : ℝ) := by
    calc (fFloor ((500000000 - tot) * (scaleOut : ℤ)) fpScaleZ : ℝ) / (scaleOut : ℝ)
        ≤ ((((500000000 - tot) * (scaleOut : ℤ) : ℤ) : ℝ) / (fpScaleZ : ℝ)) / (scaleOut : ℝ) :=
          div_le_div_of_nonneg_right hfl hscR.le
      _ = ((500000000 : ℤ) : ℝ) / (fpScale : ℝ) - (tot : ℝ) / (fpScale : ℝ) := by
          push_cast; rw [fpScaleZ_cast]; field_simp [hscR.ne', fpScale_pos.ne']
      _ = 1 / 2 - (tot : ℝ) / (fpScale : ℝ) := by rw [hhalf]
  have htot_cast : (tot : ℝ) / (fpScale : ℝ) =
      ((sumRange (zone1Sub aInv xIv t2hIv (8 * n1a)) 0 n1a +
        sumRange (zone1Sub aInv xIv t2hIv (8 * n1b)) n1b n1b +
        sumRange (zone1Sub aInv xIv t2hIv (4 * n1c)) n1c n1c : ℤ) : ℝ) / (fpScale : ℝ) +
      ((sumRange (zone2Sub aInv xIv t2hIv (8 * n2a)) 0 n2a +
        sumRange (zone2Sub aInv xIv t2hIv (8 * n2b)) n2b n2b +
        sumRange (zone2Sub aInv xIv t2hIv (4 * n2c)) n2c n2c : ℤ) : ℝ) / (fpScale : ℝ) := by
    dsimp only [tot]; push_cast; ring
  linarith [hbound, htot_cast, hI13, hI2]

/-- Direct hypercube tail probability corollary of `prawitzLBMesh_le_rademacherPrawitzBound`. -/
theorem prawitzLBMesh_le_cubeProb_gt
    {n1a n1b n1c n2a n2b n2c : ℕ}
    (hn1a : 0 < n1a) (hn1b : 0 < n1b) (hn1c : 0 < n1c)
    (hn2a : 0 < n2a) (hn2b : 0 < n2b) (hn2c : 0 < n2c)
    {m : ℕ} {w : Fin m → ℝ} (hw : IsNormalizedWeights w)
    {aInv : ℕ} (haInv : 1 ≤ aInv) (hw0 : w ⟨0, hw.one_le_length⟩ ≤ 1 / (aInv : ℝ))
    {xNum : ℤ} {xDen : ℕ} (hxDen : 0 < xDen) {x : ℝ} (hx : x ≤ (xNum : ℝ) / xDen)
    {scaleOut : ℕ} (hscale : 0 < scaleOut) :
    (prawitzLBMesh n1a n1b n1c n2a n2b n2c aInv xNum xDen scaleOut : ℝ) / scaleOut ≤
      cubeProb {ω : Fin m → Bool | x < cubeRademacherSum w ω} := by
  have ha_pos : (0 : ℝ) < 1 / (aInv : ℝ) := by positivity
  have hT_pos : (0 : ℝ) < Real.pi * (aInv : ℝ) := by positivity
  have hq : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have hw_le : ∀ i : Fin m, |w i| ≤ 1 / (aInv : ℝ) := fun i ↦ by
    rw [abs_of_pos (hw.pos i)]
    exact le_trans (hw.antitone (show (⟨0, hw.one_le_length⟩ : Fin m) ≤ i from Nat.zero_le i.val))
      hw0
  have h1 := prawitzLBMesh_le_rademacherPrawitzBound
    hn1a hn1b hn1c hn2a hn2b hn2c aInv haInv xNum xDen hxDen scaleOut hscale
  have h2 := rademacherPrawitzBound_le_uniformBoolCubeMeasure_real_Ioi
    ha_pos hw.sum_sq hw_le ((xNum : ℝ) / xDen) hT_pos hq
  have h3 : (ProbabilityTheory.uniformBoolCubeMeasure (Fin m)).real
      {ω : Fin m → Bool |
        (xNum : ℝ) / xDen < ∑ i : Fin m, w i * CommunicationComplexity.boolSign (ω i)} ≤
      cubeProb {ω : Fin m → Bool | x < cubeRademacherSum w ω} := by
    rw [← cubeProb_apply]
    refine cubeProb_mono fun ω hω ↦ ?_
    simp only [Set.mem_ofPred_eq, cubeRademacherSum_apply] at hω ⊢
    exact lt_of_le_of_lt hx hω
  exact le_trans h1 (le_trans h2 h3)

private lemma prawitzLB_eq_mesh (aInv : ℕ) (xNum : ℤ) (xDen scaleOut : ℕ) :
    prawitzLB aInv xNum xDen scaleOut =
      prawitzLBMesh 28 16 8 16 8 4 aInv xNum xDen scaleOut := by
  rw [prawitzLB_def, prawitzLBMesh_def]

/-- Main analytic soundness theorem for `prawitzLB`: the fixed-point certificate is a valid lower
bound on `ProbabilityTheory.rademacherPrawitzBound (1 / aInv) (xNum / xDen) (π * aInv) (1 / 2)`. -/
theorem prawitzLB_le_rademacherPrawitzBound
    (aInv : ℕ) (haInv : 1 ≤ aInv) (xNum : ℤ) (xDen : ℕ) (hxDen : 0 < xDen)
    (scaleOut : ℕ) (hscale : 0 < scaleOut) :
    (prawitzLB aInv xNum xDen scaleOut : ℝ) / scaleOut ≤
      ProbabilityTheory.rademacherPrawitzBound
        (1 / (aInv : ℝ)) ((xNum : ℝ) / xDen) (Real.pi * aInv) (1 / 2) := by
  rw [prawitzLB_eq_mesh]
  exact prawitzLBMesh_le_rademacherPrawitzBound
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    aInv haInv xNum xDen hxDen scaleOut hscale

/-- Direct hypercube tail probability corollary of `prawitzLB_le_rademacherPrawitzBound`. -/
theorem prawitzLB_le_cubeProb_gt
    {m : ℕ} {w : Fin m → ℝ} (hw : IsNormalizedWeights w)
    {aInv : ℕ} (haInv : 1 ≤ aInv) (hw0 : w ⟨0, hw.one_le_length⟩ ≤ 1 / (aInv : ℝ))
    {xNum : ℤ} {xDen : ℕ} (hxDen : 0 < xDen) {x : ℝ} (hx : x ≤ (xNum : ℝ) / xDen)
    {scaleOut : ℕ} (hscale : 0 < scaleOut) :
    (prawitzLB aInv xNum xDen scaleOut : ℝ) / scaleOut ≤
      cubeProb {ω : Fin m → Bool | x < cubeRademacherSum w ω} := by
  rw [prawitzLB_eq_mesh]
  exact prawitzLBMesh_le_cubeProb_gt
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hw haInv hw0 hxDen hx hscale

end Papers.arxiv_2104_10005
