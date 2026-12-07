module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prashant Goyal, Dhiraj Patel, Sivananthan
   Sampath, "Random Sampling in Reproducing Kernel Subspace of Mixed Lebesgue Spaces",
   arXiv:2102.08632 (v2), https://arxiv.org/abs/2102.08632, DOI: https://doi.org/10.1002/mma.8821.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_08632.Defs
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Probability.Moments.Variance
import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Counterexample Building Blocks and Errata for `arXiv:2102.08632v2`

Shared continuous compactly supported tensor/lattice building blocks (`trap`, `trap_integral`,
`trap_sq_integral`, `rankMKernel`, `hasKernelDecay_of_band_bound`, `isRegularKernel_of_band_lip`,
`rank1_prod1D_props`, `rank2_disjoint_props`) and genuine-carrier counterexamples on
`(Fin 1 → ℝ) × ℝ` for five source statement discrepancies in `arXiv:2102.08632v2`:

* `Papers.«arxiv-2102.08632».erratum_lemma3_3_denominator_counterexample`: Lemma 3.3
  (`Random.tex:289-295`).
* `Papers.«arxiv-2102.08632».erratum_lemma4_1_part3_exponent_counterexample`: Lemma 4.1(3) and
  Theorem 4.5 (`Random.tex:342, 510`).
* `Papers.«arxiv-2102.08632».erratum_lemma4_2_d_factor_counterexample`: Lemma 4.2(d)
  (`Random.tex:355, 385-391`).
* `Papers.«arxiv-2102.08632».erratum_theorem4_6_nonuniqueness_counterexample`: Theorem 4.6
  (`Random.tex:589-596`).
* `Papers.«arxiv-2102.08632».erratum_theorem4_5_small_cube_counterexample`: Theorem 4.5
  (`Random.tex:507-518, 537, 543`) without `1 ≤ R, 1 ≤ S₀`.
-/

public section

namespace Papers.arxiv_2102_08632

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

section PiecewiseLinear1D

/-- Symmetric piecewise-linear trapezoid bump on `ℝ`, equal to `1` on `[-a, a]` and `0`
outside `(-b, b)`. -/
noncomputable def trap (a b t : ℝ) : ℝ := max 0 (min 1 ((b - |t|) / (b - a)))

lemma abs_trap_le_one (a b t : ℝ) : |trap a b t| ≤ 1 :=
  abs_le.mpr ⟨le_trans (by norm_num) (le_max_left 0 _), max_le (by norm_num) (min_le_left _ _)⟩

lemma trap_nonneg (a b t : ℝ) : 0 ≤ trap a b t := le_max_left 0 _

lemma trap_continuous (a b : ℝ) : Continuous (trap a b) := by unfold trap; fun_prop

lemma trap_eq_one_of_abs_le {a b t : ℝ} (hab : a < b) (ht : |t| ≤ a) :
    trap a b t = 1 := by
  unfold trap
  rw [min_eq_left ((le_div_iff₀ (sub_pos.mpr hab)).mpr (by linarith)), max_eq_right (by norm_num)]

lemma trap_zero {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) : trap a b 0 = 1 :=
  trap_eq_one_of_abs_le hab (by simp [ha])

lemma trap_eq_zero_of_le_abs {a b t : ℝ} (hab : a < b) (ht : b ≤ |t|) :
    trap a b t = 0 := by
  have h0 : (b - |t|) / (b - a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  unfold trap; rw [min_eq_right (h0.trans (by norm_num)), max_eq_left h0]

lemma trap_lipschitz {a b : ℝ} (hab : a < b) (t₁ t₂ : ℝ) :
    |trap a b t₁ - trap a b t₂| ≤ |t₁ - t₂| / (b - a) := by
  unfold trap; have hba : 0 < b - a := sub_pos.mpr hab
  refine (abs_max_sub_max_le_max (0 : ℝ) _ 0 _).trans ?_
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
  refine (abs_min_sub_min_le_max (1 : ℝ) _ 1 _).trans ?_
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg _), show (b - |t₁|) / (b - a) -
    (b - |t₂|) / (b - a) = (|t₂| - |t₁|) / (b - a) by ring, abs_div, abs_of_pos hba]
  exact div_le_div_of_nonneg_right
    (by simpa [abs_sub_comm] using abs_abs_sub_abs_le_abs_sub t₂ t₁) hba.le

lemma trap_hasCompactSupport {a b : ℝ} (hab : a < b) : HasCompactSupport (trap a b) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -b) (b := b)) fun t ht ↦ by
    by_contra h; rw [Set.mem_Icc, not_and_or, not_le, not_le] at h; exact ht
      (trap_eq_zero_of_le_abs hab (h.elim (fun h ↦ (by linarith : b ≤ -t).trans (neg_le_abs t))
        fun h ↦ h.le.trans (le_abs_self t)))

lemma trap_sq_integrable {a b : ℝ} (hab : a < b) : Integrable (fun t ↦ (trap a b t) ^ 2) :=
  ((trap_continuous a b).pow 2).integrable_of_hasCompactSupport
    ((trap_hasCompactSupport hab).comp_left (zero_pow (by norm_num)))

lemma trap_eq_right_slope {a b t : ℝ} (ha : 0 ≤ a) (hab : a < b) (ht : t ∈ Set.uIcc a b) :
    trap a b t = (b - t) / (b - a) := by
  rw [Set.uIcc_of_le hab.le, Set.mem_Icc] at ht; have hba : 0 < b - a := sub_pos.mpr hab
  unfold trap; rw [abs_of_nonneg (ha.trans ht.1), min_eq_right ((div_le_one hba).mpr
    (by linarith)), max_eq_right (div_nonneg (by linarith) hba.le)]

lemma interval_sub_pow_integral (a b : ℝ) (k : ℕ) (hab : a < b) :
    ∫ t in a..b, ((b - t) / (b - a)) ^ k = (b - a) / ((k : ℝ) + 1) := by
  rw [show (fun t : ℝ ↦ ((b - t) / (b - a)) ^ k) = fun t ↦ ((b - a) ^ k)⁻¹ * (b - t) ^ k from
      funext fun t ↦ by rw [div_pow, div_eq_inv_mul], intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_left (fun x : ℝ ↦ x ^ k) b, sub_self, integral_pow,
    zero_pow (Nat.succ_ne_zero k), sub_zero, pow_succ, mul_div_assoc', ← mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero k (sub_pos.mpr hab).ne'), one_mul]

lemma even_compact_integral (a b : ℝ) {f : ℝ → ℝ} (hi : Integrable f)
    (hneg : ∀ t, f (-t) = f t) (hsupp : ∀ t, b ≤ |t| → f t = 0) :
    ∫ t : ℝ, f t = (∫ t in (-a)..a, f t) + 2 * ∫ t in a..b, f t := by
  by_cases hb : -b ≤ b
  · rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Icc (-b) b) fun t ht ↦ by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht; exact hsupp t (ht.elim
          (fun h ↦ (by linarith : b ≤ -t).trans (neg_le_abs t))
          fun h ↦ h.le.trans (le_abs_self t)), integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hb, ← intervalIntegral.integral_add_adjacent_intervals
        (hi.intervalIntegrable (a := -b) (b := a)) (hi.intervalIntegrable (a := a) (b := b)),
      ← intervalIntegral.integral_add_adjacent_intervals (hi.intervalIntegrable (a := -b)
        (b := -a)) (hi.intervalIntegrable (a := -a) (b := a)),
      show ∫ t in (-b)..(-a), f t = ∫ t in a..b, f t by simpa only [hneg, neg_neg] using
        (intervalIntegral.integral_comp_neg (a := a) (b := b) (f := f)).symm]; ring
  · have : f = 0 := funext fun t ↦ hsupp t (by linarith [abs_nonneg t]); simp [this]

lemma trap_pow_integral {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) {k : ℕ} (hk : 1 ≤ k) :
    ∫ t : ℝ, (trap a b t) ^ k = 2 * a + 2 * (b - a) / ((k : ℝ) + 1) := by
  have hpow : Integrable (fun t ↦ (trap a b t) ^ k) :=
    ((trap_continuous a b).pow k).integrable_of_hasCompactSupport
      ((trap_hasCompactSupport hab).comp_left (zero_pow (by omega)))
  rw [even_compact_integral a b hpow (fun t ↦ by simp [trap, abs_neg])
      (fun _ ht ↦ by simp [trap_eq_zero_of_le_abs hab ht, zero_pow (Nat.ne_of_gt hk)]),
    intervalIntegral.integral_congr (g := fun _ ↦ (1 : ℝ)) fun t ht ↦ by
      rw [Set.uIcc_of_le (by linarith), Set.mem_Icc] at ht; dsimp only
      rw [trap_eq_one_of_abs_le hab (abs_le.mpr ht), one_pow], intervalIntegral.integral_const,
    intervalIntegral.integral_congr (g := fun t ↦ ((b - t) / (b - a)) ^ k) fun _ ht ↦ by
      rw [trap_eq_right_slope ha hab ht], interval_sub_pow_integral a b k hab, smul_eq_mul]; ring

lemma trap_integral {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) : ∫ t : ℝ, trap a b t = a + b := by
  simpa using (trap_pow_integral ha hab (k := 1) le_rfl).trans (by norm_num; ring)

lemma trap_sq_integral {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∫ t : ℝ, (trap a b t) ^ 2 = (4 * a + 2 * b) / 3 := by
  simpa using (trap_pow_integral ha hab (k := 2) (by omega)).trans (by norm_num; ring)

lemma scaled_trap_props {c a b M : ℝ} (hc : 0 ≤ c) (ha : 0 ≤ a) (hab : a < b) (hM : b ≤ M) :
    let u : ℝ → ℝ := fun t ↦ c * trap a b t
    Continuous u ∧ (∀ t, M < |t| → u t = 0) ∧ (∀ t, |u t| ≤ c) ∧
      (∀ t₁ t₂, |u t₁ - u t₂| ≤ (c / (b - a)) * |t₁ - t₂|) ∧ (∫ t : ℝ, u t = c * (a + b)) ∧
      (∫ t : ℝ, (u t) ^ 2 = c ^ 2 * ((4 * a + 2 * b) / 3)) ∧ Integrable u volume ∧
      Integrable (fun t ↦ (u t) ^ 2) volume ∧ (∀ t, 0 ≤ u t) :=
  ⟨(trap_continuous a b).const_mul c,
    fun t ht ↦ by dsimp only; rw [trap_eq_zero_of_le_abs hab (hM.trans ht.le), mul_zero],
    fun t ↦ by
      dsimp only; rw [abs_mul, abs_of_nonneg hc]
      exact mul_le_of_le_one_right hc (abs_trap_le_one ..),
    fun t₁ t₂ ↦ by
      dsimp only; rw [← mul_sub, abs_mul, abs_of_nonneg hc, div_mul_eq_mul_div]
      exact (mul_le_mul_of_nonneg_left (trap_lipschitz hab t₁ t₂) hc).trans_eq
        (mul_div_assoc' ..),
    by rw [integral_const_mul, trap_integral ha hab],
    by rw [show (fun t ↦ (c * trap a b t) ^ 2) = fun t ↦ c ^ 2 * (trap a b t) ^ 2 from
      funext fun _ ↦ by ring, integral_const_mul, trap_sq_integral ha hab],
    ((trap_continuous a b).integrable_of_hasCompactSupport
      (trap_hasCompactSupport hab)).const_mul c,
    ((trap_sq_integrable hab).const_mul (c ^ 2)).congr (Eventually.of_forall fun _ ↦ by ring),
    fun _ ↦ mul_nonneg hc (le_max_left 0 _)⟩

end PiecewiseLinear1D

section NormHelpers

/-- Product Lebesgue measure on `(Fin 1 → ℝ) × ℝ` used across counterexamples. -/
noncomputable abbrev μ1 : Measure ((Fin 1 → ℝ) × ℝ) := volume.prod volume

lemma fin1_norm_eq (x : Fin 1 → ℝ) : ‖x‖ = |x 0| :=
  le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun i ↦ by
    rw [Fin.eq_zero i, Real.norm_eq_abs]) (by simpa [Real.norm_eq_abs] using norm_le_pi_norm x 0)

lemma prod1D_props {c M Bu Bv Lu Lv : ℝ} (hc : 0 ≤ c) {u v : ℝ → ℝ} (hcu : Continuous u)
    (hcv : Continuous v) (hsu : ∀ t, M < |t| → u t = 0) (hsv : ∀ t, M < |t| → v t = 0)
    (hbu : ∀ t, |u t| ≤ Bu) (hbv : ∀ t, |v t| ≤ Bv)
    (hlu : ∀ t₁ t₂, |u t₁ - u t₂| ≤ Lu * |t₁ - t₂|)
    (hlv : ∀ t₁ t₂, |v t₁ - v t₂| ≤ Lv * |t₁ - t₂|) :
    let e : (Fin 1 → ℝ) × ℝ → ℝ := fun z ↦ c * u (z.1 0) * v z.2
    Continuous e ∧ (∀ z, M < ‖z‖ → e z = 0) ∧ (∀ z, |e z| ≤ c * Bu * Bv) ∧
      (∀ z₁ z₂, |e z₁ - e z₂| ≤ c * (Bu * Lv + Lu * Bv) * ‖z₁ - z₂‖) := by
  refine ⟨by fun_prop, fun z hz ↦ ?_, fun z ↦ ?_, fun z₁ z₂ ↦ ?_⟩
  · dsimp only; rw [Prod.norm_def, lt_max_iff, fin1_norm_eq, Real.norm_eq_abs] at hz
    rcases hz with hx | hy <;> [rw [hsu _ hx, mul_zero, zero_mul]; rw [hsv _ hy, mul_zero]]
  · dsimp only; rw [abs_mul, abs_mul, abs_of_nonneg hc]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hbu _) hc) (hbv _) (abs_nonneg _)
      (mul_nonneg hc ((abs_nonneg _).trans (hbu 0)))
  · dsimp only
    have hx : |z₁.1 0 - z₂.1 0| ≤ ‖z₁ - z₂‖ := by
      rw [Prod.norm_def, Prod.fst_sub]
      exact (fin1_norm_eq (z₁.1 - z₂.1)).symm.trans_le (le_max_left ..)
    have hy : |z₁.2 - z₂.2| ≤ ‖z₁ - z₂‖ := by
      simpa only [Prod.norm_def, Prod.snd_sub, Real.norm_eq_abs] using
        le_max_right ‖(z₁ - z₂).1‖ ‖(z₁ - z₂).2‖
    have hLu : 0 ≤ Lu := by have h := hlu 1 0; norm_num at h; linarith [abs_nonneg (u 1 - u 0)]
    have hLv : 0 ≤ Lv := by have h := hlv 1 0; norm_num at h; linarith [abs_nonneg (v 1 - v 0)]
    rw [show c * u (z₁.1 0) * v z₁.2 - c * u (z₂.1 0) * v z₂.2 = c * (u (z₁.1 0) *
      (v z₁.2 - v z₂.2) + (u (z₁.1 0) - u (z₂.1 0)) * v z₂.2) by ring, abs_mul, abs_of_nonneg hc]
    have h1 := mul_le_mul (hbu (z₁.1 0)) ((hlv _ _).trans (mul_le_mul_of_nonneg_left hy hLv))
      (abs_nonneg _) ((abs_nonneg _).trans (hbu 0))
    have h2 := mul_le_mul ((hlu _ _).trans (mul_le_mul_of_nonneg_left hx hLu)) (hbv z₂.2)
      (abs_nonneg _) (mul_nonneg hLu (norm_nonneg _))
    have hsum : |u (z₁.1 0) * (v z₁.2 - v z₂.2) + (u (z₁.1 0) - u (z₂.1 0)) * v z₂.2| ≤
        (Bu * Lv + Lu * Bv) * ‖z₁ - z₂‖ :=
      (abs_add_le _ _).trans (by simp only [abs_mul]; linarith)
    exact (mul_le_mul_of_nonneg_left hsum hc).trans_eq (by ring)

lemma eLpNorm_one_eq_of_nonneg {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hi : Integrable f μ) (hf0 : ∀ x, 0 ≤ f x) :
    eLpNorm f 1 μ = ENNReal.ofReal (∫ x, f x ∂μ) := by
  rw [eLpNorm_one_eq_lintegral_eNorm hi.aestronglyMeasurable, lintegral_congr fun x ↦ by
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hf0 x)],
    ← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hf0)]

lemma eLpNorm_two_eq_of_integrable_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : AEStronglyMeasurable f μ) (hsq : Integrable (fun x ↦ (f x) ^ 2) μ) :
    eLpNorm f 2 μ = ENNReal.ofReal (Real.sqrt (∫ x, (f x) ^ 2 ∂μ)) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top hf,
    ENNReal.toReal_ofNat, lintegral_congr fun x ↦ by rw [show (‖f x‖ₑ : ℝ≥0∞) ^ (2 : ℝ) =
      ‖f x‖ₑ ^ ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, Real.eNorm_eq_ofReal_abs,
      ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs], ← ofReal_integral_eq_lintegral_ofReal hsq
      (Eventually.of_forall fun _ ↦ sq_nonneg _), Real.sqrt_eq_rpow, one_div,
    ← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (by norm_num)]

lemma eLpNorm_top_eq_of_continuous {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} {f : X → ℝ} (hf : Continuous f) {M : ℝ} (hM0 : 0 ≤ M)
    (hbound : ∀ x, |f x| ≤ M) {x₀ : X} (hx₀ : |f x₀| = M)
    (hopen : ∀ U : Set X, IsOpen U → x₀ ∈ U → 0 < μ U) : eLpNorm f ∞ μ = ENNReal.ofReal M := by
  refine le_antisymm ((eLpNorm_le_of_ae_bound (p := ∞) (C := M) (μ := μ) hf.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ by simpa only [Real.norm_eq_abs] using hbound x)).trans_eq
    (by simp)) (le_of_forall_lt fun r hr ↦ ?_)
  rcases eq_or_ne r ∞ with rfl | hrtop; · exact absurd hr (not_lt_of_ge le_top)
  have hrm : r.toReal < M := by
    have h := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hr
    rwa [ENNReal.toReal_ofReal hM0] at h
  let m : ℝ := (r.toReal + M) / 2
  have hm0 : 0 < m := by dsimp [m]; linarith [ENNReal.toReal_nonneg (a := r)]
  refine ((by rw [← ENNReal.ofReal_toReal hrtop]
              exact (ENNReal.ofReal_lt_ofReal_iff hm0).mpr (by dsimp [m]; linarith) :
    r < ENNReal.ofReal m)).trans_le ?_
  by_contra hlt; rw [not_le, eLpNorm_exponent_top hf.aestronglyMeasurable] at hlt
  exact (hopen _ (isOpen_lt (continuous_const (y := m)) hf.abs) (by dsimp [m]; rw [hx₀]; linarith)
    ).ne' (measure_mono_null (t := {x | ¬‖f x‖ₑ ≤ eLpNormEssSup f μ}) (fun x (hx : m < |f x|) ↦
      show ¬‖f x‖ₑ ≤ eLpNormEssSup f μ from not_le_of_gt (hlt.trans (by
        rw [Real.eNorm_eq_ofReal_abs]; exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt hm0.le
          hx)).mpr hx))) (ae_iff.mp (ae_le_eLpNormEssSup (f := f) (μ := μ))))

lemma vp_fin1 : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) ℝ)
    (volume : Measure (Fin 1 → ℝ)) (volume : Measure ℝ) := volume_preserving_funUnique (Fin 1) ℝ

lemma eMixedFunNorm_prod_1d {u v : ℝ → ℝ} (hu : AEStronglyMeasurable u volume)
    (hv : AEStronglyMeasurable v volume) (p q : ℝ≥0∞) : mixedFunNorm 1
      (fun z : (Fin 1 → ℝ) × ℝ ↦ u (z.1 0) * v z.2) p q =
      (eLpNorm u p volume * eLpNorm v q volume).toReal := by
  rw [mixedFunNorm_def, mixedLpNorm_def, show (fun z : (Fin 1 → ℝ) × ℝ ↦ u (z.1 0) * v z.2) =
      fun z ↦ (u ∘ MeasurableEquiv.funUnique (Fin 1) ℝ) z.1 * v z.2 from rfl,
    eMixedLpNorm_prod_mul hv p q, eLpNorm_comp_measurePreserving hu vp_fin1]

lemma eMixedCubeNorm_prod_1d (R S : ℝ) {u v : ℝ → ℝ}
    (hu : AEStronglyMeasurable u (volume.restrict (boxTime R)))
    (hv : AEStronglyMeasurable v (volume.restrict (boxTime S))) (p q : ℝ≥0∞) :
    mixedCubeNorm 1 R S (fun z : (Fin 1 → ℝ) × ℝ ↦ u (z.1 0) * v z.2) p q =
      (eLpNorm u p (volume.restrict (boxTime R)) *
        eLpNorm v q (volume.restrict (boxTime S))).toReal := by
  have hvp : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) ℝ)
      ((volume : Measure (Fin 1 → ℝ)).restrict (boxSpace 1 R))
      ((volume : Measure ℝ).restrict (boxTime R)) := by
    rw [show boxSpace 1 R = (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' boxTime R from by
      ext x; simp [mem_boxSpace_iff, mem_boxTime_iff, Fin.forall_fin_one]]
    exact vp_fin1.restrict_preimage_emb
      (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding (boxTime R)
  rw [mixedCubeNorm_def, mixedLpNorm_def, show (fun z : (Fin 1 → ℝ) × ℝ ↦ u (z.1 0) * v z.2) =
      fun z ↦ (u ∘ MeasurableEquiv.funUnique (Fin 1) ℝ) z.1 * v z.2 from rfl,
    eMixedLpNorm_prod_mul hv p q, eLpNorm_comp_measurePreserving hu hvp]

lemma integral_prod_1d {u v : ℝ → ℝ} :
    ∫ z : (Fin 1 → ℝ) × ℝ, u (z.1 0) * v z.2 ∂μ1 = (∫ x : ℝ, u x) * (∫ y : ℝ, v y) := by
  change ∫ z : (Fin 1 → ℝ) × ℝ, (u ∘ MeasurableEquiv.funUnique (Fin 1) ℝ) z.1 * v z.2 ∂μ1 = _
  rw [integral_prod_mul]; exact congrArg (· * _) (vp_fin1.integral_comp' u)

lemma integral_prod_1d_rect (A B : Set ℝ) {u v : ℝ → ℝ} :
    ∫ z in ((MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' A) ×ˢ B, u (z.1 0) * v z.2 ∂μ1 =
      (∫ x in A, u x) * (∫ y in B, v y) := by
  rw [← Measure.prod_restrict]
  change ∫ z : (Fin 1 → ℝ) × ℝ, (u ∘ MeasurableEquiv.funUnique (Fin 1) ℝ) z.1 * v z.2
    ∂((volume.restrict _).prod (volume.restrict _)) = _
  rw [integral_prod_mul]; exact congrArg (· * _) ((vp_fin1.restrict_preimage_emb
    (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding A).integral_comp' u)

lemma integral_prod_1d_cube (R S : ℝ) {u v : ℝ → ℝ} :
    ∫ z in cube 1 R S, u (z.1 0) * v z.2 ∂μ1 =
      (∫ x in boxTime R, u x) * (∫ y in boxTime S, v y) := by
  rw [cube_def, show boxSpace 1 R = (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' boxTime R from by
    ext x; simp [mem_boxSpace_iff, mem_boxTime_iff, Fin.forall_fin_one]]
  exact integral_prod_1d_rect (boxTime R) (boxTime S)

lemma integral_prod_1d_closedBall (γ : (Fin 1 → ℝ) × ℝ) {r : ℝ} (hr : 0 ≤ r) {u v : ℝ → ℝ} :
    ∫ w in Metric.closedBall γ r, u (w.1 0) * v w.2 ∂μ1 =
      (∫ x in Set.Icc (γ.1 0 - r) (γ.1 0 + r), u x) *
        (∫ y in Set.Icc (γ.2 - r) (γ.2 + r), v y) := by
  have hset : Metric.closedBall γ r = ((MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹'
      Set.Icc (γ.1 0 - r) (γ.1 0 + r)) ×ˢ Set.Icc (γ.2 - r) (γ.2 + r) := by
    ext ⟨x, y⟩; simp only [Metric.mem_closedBall, Prod.dist_eq, max_le_iff, dist_pi_le_iff hr,
      Fin.forall_fin_one, Fin.default_eq_zero, Real.dist_eq, abs_sub_le_iff, Set.mem_prod,
      Set.mem_preimage, MeasurableEquiv.funUnique_apply, Set.mem_Icc]
    exact ⟨fun ⟨⟨h1, h2⟩, h3, h4⟩ ↦ ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩,
      fun ⟨⟨h1, h2⟩, h3, h4⟩ ↦ ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩⟩
  rw [hset]; exact integral_prod_1d_rect ..

lemma open_ball_restrict_Icc_pos {R x₀ : ℝ} (hx₀ : |x₀| < R / 2) {U : Set ℝ} (hU : IsOpen U)
    (hxU : x₀ ∈ U) : 0 < ((volume : Measure ℝ).restrict (boxTime R)) U := by
  rw [Measure.restrict_apply hU.measurableSet]
  exact lt_of_lt_of_le ((hU.inter isOpen_Ioo).measure_pos _
    ⟨x₀, hxU, by linarith [(abs_lt.mp hx₀).1], by linarith [(abs_lt.mp hx₀).2]⟩)
    (measure_mono fun x ⟨hx1, hx2⟩ ↦ ⟨hx1, hx2.1.le, hx2.2.le⟩)

lemma prod1D_funNorm_two {u v : ℝ → ℝ} (hu : Continuous u) (hv : Continuous v)
    (hu_sq : Integrable (fun t ↦ (u t) ^ 2) volume)
    (hv_sq : Integrable (fun t ↦ (v t) ^ 2) volume) :
    mixedFunNorm 1 (fun z : (Fin 1 → ℝ) × ℝ ↦ u (z.1 0) * v z.2) 2 2 =
      Real.sqrt (∫ t : ℝ, (u t) ^ 2) * Real.sqrt (∫ t : ℝ, (v t) ^ 2) := by
  rw [eMixedFunNorm_prod_1d hu.aestronglyMeasurable hv.aestronglyMeasurable 2 2,
    eLpNorm_two_eq_of_integrable_sq hu.aestronglyMeasurable hu_sq,
    eLpNorm_two_eq_of_integrable_sq hv.aestronglyMeasurable hv_sq,
    ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ENNReal.toReal_ofReal (by positivity)]

lemma prod1D_cubeNorm_two (R S : ℝ) {u v : ℝ → ℝ} (hu : Continuous u) (hv : Continuous v)
    (hu_sq : Integrable (fun t ↦ (u t) ^ 2) volume)
    (hv_sq : Integrable (fun t ↦ (v t) ^ 2) volume) :
    mixedCubeNorm 1 R S (fun z : (Fin 1 → ℝ) × ℝ ↦ u (z.1 0) * v z.2) 2 2 =
      Real.sqrt (∫ t in boxTime R, (u t) ^ 2) * Real.sqrt (∫ t in boxTime S, (v t) ^ 2) := by
  rw [eMixedCubeNorm_prod_1d R S hu.aestronglyMeasurable hv.aestronglyMeasurable 2 2,
    eLpNorm_two_eq_of_integrable_sq hu.aestronglyMeasurable hu_sq.restrict,
    eLpNorm_two_eq_of_integrable_sq hv.aestronglyMeasurable hv_sq.restrict,
    ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ENNReal.toReal_ofReal (by positivity)]

lemma memMixedFun_of_continuous_compact {n : ℕ} {g : (Fin n → ℝ) × ℝ → ℝ} (hg : Continuous g)
    {M B : ℝ} (hM : 0 ≤ M) (hB : 0 ≤ B) (hsupp : ∀ z, M < ‖z‖ → g z = 0)
    (hbound : ∀ z, |g z| ≤ B) (p q : ℝ≥0∞) : MemMixedFun n g p q := by
  rw [memMixedFun_iff, memMixedLp_iff]; refine ⟨hg.aestronglyMeasurable, ?_⟩
  have hle : ∀ z, ‖g z‖ ≤ ‖(B • (cube n (2 * M) (2 * M)).indicator (fun _ ↦ (1 : ℝ))) z‖ :=
    fun z ↦ by
      rw [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg hB (Set.indicator_nonneg (fun _ _ ↦ by norm_num) _))]
      by_cases hz : ‖z‖ ≤ M
      · have hzc : z ∈ cube n (2 * M) (2 * M) := by
          rw [cube_eq_closedBall_of_eq n (by linarith)]
          simpa [Metric.mem_closedBall, dist_zero_right, mul_div_cancel_left₀] using hz
        simp [Set.indicator_of_mem hzc, hbound z]
      · rw [hsupp z (lt_of_not_ge hz), abs_zero]
        exact mul_nonneg hB (Set.indicator_nonneg (fun _ _ ↦ by norm_num) _)
  have hfin : (volume (boxSpace n (2 * M))) ^ (p⁻¹).toReal *
      (volume (boxTime (2 * M))) ^ (q⁻¹).toReal < ∞ := by
    rw [volume_boxSpace (by linarith), volume_boxTime]; exact ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg ENNReal.ofReal_ne_top)
      (ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg ENNReal.ofReal_ne_top)
  exact lt_of_le_of_lt ((eMixedLpNorm_mono_ae hg.aestronglyMeasurable (Eventually.of_forall hle) p
    q).trans (eMixedLpNorm_const_smul (μ := (volume : Measure (Fin n → ℝ)))
      (ν := (volume : Measure ℝ)) B ((measurable_const.indicator
        (measurableSet_cube n (2 * M) (2 * M))).aestronglyMeasurable) p q).le)
    (ENNReal.mul_lt_top (by rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_lt_top)
      ((eMixedLpNorm_indicator_prod_le (μ := (volume : Measure (Fin n → ℝ)))
        (ν := (volume : Measure ℝ)) (measurableSet_boxSpace n (2 * M))
        (measurableSet_boxTime (2 * M)) p q).trans_lt hfin))

lemma funNorm_two_eq_sqrt_integral {n : ℕ} {g : (Fin n → ℝ) × ℝ → ℝ} (hg : Continuous g)
    (hsq : Integrable (fun w ↦ (g w) ^ 2) (volume.prod volume)) : mixedFunNorm n g 2 2 =
      Real.sqrt (∫ w, (g w) ^ 2 ∂((volume : Measure (Fin n → ℝ)).prod volume)) := by
  rw [mixedFunNorm_def, mixedLpNorm_def, eMixedLpNorm_eq_eLpNorm_prod hg.aestronglyMeasurable 2,
    eLpNorm_two_eq_of_integrable_sq hg.aestronglyMeasurable hsq,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]

lemma compact_closedBall_integrable {n : ℕ} {g : (Fin n → ℝ) × ℝ → ℝ} (hg : Continuous g)
    {M : ℝ} (hsupp : ∀ z, M < ‖z‖ → g z = 0) :
    Integrable g ((volume : Measure (Fin n → ℝ)).prod volume) :=
  hg.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 M) fun w hw ↦ by
      by_contra hc; simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hc
      exact hw (hsupp w hc))

lemma mixedFunNorm_smul_eq {n : ℕ} (c : ℝ) {g : (Fin n → ℝ) × ℝ → ℝ} (hg : Continuous g)
    (p q : ℝ≥0∞) : mixedFunNorm n (c • g) p q = |c| * mixedFunNorm n g p q := by
  rw [mixedFunNorm_def, mixedLpNorm_const_smul c hg.aestronglyMeasurable p q, Real.norm_eq_abs,
    ← mixedFunNorm_def]

lemma mixedCubeNorm_smul_eq {n : ℕ} (R S c : ℝ) {g : (Fin n → ℝ) × ℝ → ℝ} (hg : Continuous g)
    (p q : ℝ≥0∞) : mixedCubeNorm n R S (c • g) p q = |c| * mixedCubeNorm n R S g p q := by
  rw [mixedCubeNorm_def, mixedLpNorm_const_smul c hg.aestronglyMeasurable p q, Real.norm_eq_abs,
    ← mixedCubeNorm_def]

end NormHelpers

section KernelHelpers

lemma hasKernelDecay_of_band_bound {n : ℕ} {K : ((Fin n → ℝ) × ℝ) → ((Fin n → ℝ) × ℝ) → ℝ}
    {R₀ B : ℝ} (hR₀ : 0 ≤ R₀) (_hB : 0 ≤ B) (hbound : ∀ z w, |K z w| ≤ B)
    (hband : ∀ z w, R₀ < ‖z - w‖ → K z w = 0) {p q : ℝ≥0∞} {α β : ℝ}
    (hα : (n : ℝ) * ((conjExp p)⁻¹).toReal + n + 2 + ((conjExp q)⁻¹).toReal < α)
    (hβ : ((conjExp q)⁻¹).toReal + n + 2 + (n : ℝ) * ((conjExp q)⁻¹).toReal < β) :
    HasKernelDecay n K p q (max 1 B * (1 + (n : ℝ) * R₀) ^ α * (1 + R₀) ^ β) α β := by
  have hα0 : 0 ≤ α := by nlinarith [Nat.cast_nonneg (α := ℝ) n,
    ENNReal.toReal_nonneg (a := (conjExp p)⁻¹), ENNReal.toReal_nonneg (a := (conjExp q)⁻¹)]
  have hβ0 : 0 ≤ β := by
    nlinarith [Nat.cast_nonneg (α := ℝ) n, ENNReal.toReal_nonneg (a := (conjExp q)⁻¹)]
  refine ⟨by positivity, hα, hβ, fun x y s t ↦ ?_⟩
  have hl1_nn : 0 ≤ l1Norm (x - s) := l1Norm_nonneg _
  by_cases hzw : ‖(x, y) - (s, t)‖ ≤ R₀
  · have hl1 : l1Norm (x - s) ≤ (n : ℝ) * R₀ :=
      (l1Norm_le_mul_norm (x - s)).trans (by gcongr; exact (le_max_left _ _).trans hzw)
    have hyt : |y - t| ≤ R₀ := by simpa only [Prod.norm_def, Prod.fst_sub, Prod.snd_sub,
      Real.norm_eq_abs] using (le_max_right ‖x - s‖ ‖y - t‖).trans hzw
    rw [le_div_iff₀ (by positivity)]
    have hden_le : (1 + l1Norm (x - s)) ^ α * (1 + |y - t|) ^ β ≤
        (1 + (n : ℝ) * R₀) ^ α * (1 + R₀) ^ β := by gcongr
    exact (mul_le_mul ((hbound _ _).trans (le_max_right (1 : ℝ) B)) hden_le (by positivity)
      (by positivity)).trans_eq (by ring)
  · rw [hband (x, y) (s, t) (lt_of_not_ge hzw), abs_zero]; positivity

private lemma eW0Norm_sub_indicator {α : Type*} [MeasurableSpace α] [Sub α] {μ : Measure α}
    {S : Set α} (hS : MeasurableSet S) (hsym : ∀ a b, a - b ∈ S ↔ b - a ∈ S)
    (hinv : ∀ (g : α → ℝ≥0∞) s, ∫⁻ x, g (x - s) ∂μ = ∫⁻ x, g x ∂μ)
    (hmeas : ∀ s : α, Measurable fun x ↦ x - s) {K₁ : α → α → ℝ≥0∞} {C : ℝ≥0∞}
    (hle : ∀ a b, K₁ a b ≤ C * S.indicator (fun _ ↦ 1) (a - b)) : eW0Norm μ K₁ ≤ μ S * C := by
  have hind : ∀ s : α, ∫⁻ x, C * S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x - s) ∂μ = μ S * C :=
    fun s ↦ by rw [lintegral_const_mul (f := fun x ↦ S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x - s)) C
      ((Measurable.indicator measurable_const hS).comp (hmeas s)),
      hinv (S.indicator fun _ ↦ (1 : ℝ≥0∞)) s, lintegral_indicator hS, setLIntegral_one, mul_comm]
  refine max_le (iSup_le fun a ↦ (lintegral_mono fun b ↦ (hle a b).trans_eq ?_).trans_eq (hind a))
    (iSup_le fun b ↦ (lintegral_mono fun a ↦ hle a b).trans_eq (hind b))
  change C * S.indicator (fun _ ↦ 1) (a - b) = C * S.indicator (fun _ ↦ 1) (b - a)
  by_cases h : b - a ∈ S <;> simp [hsym a b, h]

lemma isRegularKernel_of_band_lip {n : ℕ} {K : ((Fin n → ℝ) × ℝ) → ((Fin n → ℝ) × ℝ) → ℝ}
    (hkcont : Continuous (Function.uncurry K)) {R₀ L : ℝ} (hR₀ : 0 ≤ R₀) (hL : 0 ≤ L)
    (hband : ∀ z w, R₀ < ‖z - w‖ → K z w = 0)
    (hlip : ∀ z₁ w₁ z w, |K z₁ w₁ - K z w| ≤ L * (‖w₁ - w‖ + ‖z₁ - z‖)) :
    IsRegularKernel n K := by
  refine ⟨hkcont.aestronglyMeasurable, fun ε _ ↦ ?_, ?_⟩
  · rw [show Function.uncurry (kernelOsc n K ε) = fun p : ((Fin n → ℝ) × ℝ) × ((Fin n → ℝ) × ℝ) ↦
        ⨆ z' : {u // ‖u‖ < ε}, ⨆ w' : {v // ‖v‖ < ε},
          ‖K (p.1 + z'.1) (p.2 + w'.1) - K p.1 p.2‖ₑ from funext fun ⟨_, _⟩ ↦ rfl]
    exact (LowerSemicontinuous.measurable (lowerSemicontinuous_iSup fun _ ↦
      lowerSemicontinuous_iSup fun _ ↦ Continuous.lowerSemicontinuous
        (((hkcont.comp ((continuous_fst.add continuous_const).prodMk
          (continuous_snd.add continuous_const))).sub hkcont).eNorm))).aemeasurable
  · set R₁ : ℝ := 2 * (R₀ + 1); set Vx := volume (boxSpace n R₁); set Vy := volume (boxTime R₁)
    have hVx : Vx ≠ ∞ := by
      dsimp [Vx]; rw [volume_boxSpace (by positivity)]; exact ENNReal.ofReal_ne_top
    have hVy : Vy ≠ ∞ := by dsimp [Vy]; rw [volume_boxTime]; exact ENNReal.ofReal_ne_top
    have htend : Tendsto (fun ε : ℝ ↦ Vy * (Vx * ENNReal.ofReal (2 * L * ε)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have h0 : Tendsto (fun ε : ℝ ↦ ENNReal.ofReal (2 * L * ε))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        have h1 : Tendsto (fun ε : ℝ ↦ 2 * L * ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
          simpa using ((continuous_const_mul (2 * L)).tendsto 0).mono_left nhdsWithin_le_nhds
        rw [← ENNReal.ofReal_zero]; exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp h1
      simpa using ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul h0 (Or.inr hVx))
        (Or.inr hVy)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend
      (Eventually.of_forall fun _ ↦ by positivity) ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
    have hosc_le : ∀ x y s t, kernelOsc n K ε (x, y) (s, t) ≤
        ((boxTime R₁).indicator (fun _ ↦ (1 : ℝ≥0∞)) (y - t) * ENNReal.ofReal (2 * L * ε)) *
          (boxSpace n R₁).indicator (fun _ ↦ (1 : ℝ≥0∞)) (x - s) := fun x y s t ↦ by
      rw [kernelOsc_def]; refine iSup_le fun z' ↦ iSup_le fun w' ↦ ?_
      by_cases hband' : ‖(x, y) - (s, t)‖ ≤ R₀ + 1
      · have hx : x - s ∈ boxSpace n R₁ := by
          rw [boxSpace_eq_closedBall (by positivity), Metric.mem_closedBall, dist_zero_right]
          exact (le_max_left _ _).trans (hband'.trans (by simp [R₁]))
        have hy : y - t ∈ boxTime R₁ := by
          have := (le_max_right ‖x - s‖ ‖y - t‖).trans hband'; rw [Real.norm_eq_abs] at this
          rw [mem_boxTime_iff, Set.mem_Icc]; have hR₁ : R₁ / 2 = R₀ + 1 := by dsimp [R₁]; ring
          exact ⟨by linarith [(abs_le.mp (this.trans_eq hR₁.symm)).1],
            by linarith [(abs_le.mp (this.trans_eq hR₁.symm)).2]⟩
        simp only [Set.indicator_of_mem hx, Set.indicator_of_mem hy, mul_one, one_mul,
          Real.eNorm_eq_ofReal_abs]
        have h1 := hlip ((x, y) + z'.1) ((s, t) + w'.1) (x, y) (s, t)
        simp only [add_sub_cancel_left] at h1
        exact ENNReal.ofReal_le_ofReal (h1.trans ((mul_le_mul_of_nonneg_left
          (show ‖w'.1‖ + ‖z'.1‖ ≤ 2 * ε by linarith [z'.2, w'.2]) hL).trans_eq (by ring)))
      · rw [not_le] at hband'
        have htri : R₀ < ‖((x, y) + z'.1) - ((s, t) + w'.1)‖ := by
          have h1 := norm_add_le (((x, y) + z'.1) - ((s, t) + w'.1)) (w'.1 - z'.1)
          rw [show (((x, y) + z'.1) - ((s, t) + w'.1)) + (w'.1 - z'.1) = (x, y) - (s, t) by abel]
            at h1; linarith [norm_sub_le w'.1 z'.1, z'.2, w'.2, hε.2]
        rw [hband _ _ htri, hband _ _ (lt_trans (by linarith) hband'), sub_self, eNorm_zero]
        positivity
    have hsym_x : ∀ a b : Fin n → ℝ, a - b ∈ boxSpace n R₁ ↔ b - a ∈ boxSpace n R₁ := fun a b ↦ by
      rw [boxSpace_eq_closedBall (by positivity)]; simp [Metric.mem_closedBall, dist_zero_right,
        norm_sub_rev]
    have hsym_y : ∀ a b : ℝ, a - b ∈ boxTime R₁ ↔ b - a ∈ boxTime R₁ := fun a b ↦ by
      simp only [mem_boxTime_iff, Set.mem_Icc]; constructor <;> intro h <;> exact
        ⟨by linarith, by linarith⟩
    exact eW0Norm_sub_indicator (measurableSet_boxTime R₁) hsym_y lintegral_sub_right_eq_self
      (fun t ↦ measurable_id.sub measurable_const) fun y t ↦ (eW0Norm_sub_indicator
        (measurableSet_boxSpace n R₁) hsym_x lintegral_sub_right_eq_self
        (fun s ↦ measurable_id.sub measurable_const) fun x s ↦ hosc_le x y s t).trans_eq (by ring)

/-- Finite-rank tensor reproducing kernel `∑ k, e k z * e k w` generated by `m` functions. -/
noncomputable def rankMKernel {n m : ℕ} (e : Fin m → (Fin n → ℝ) × ℝ → ℝ)
    (z w : (Fin n → ℝ) × ℝ) : ℝ := ∑ k : Fin m, e k z * e k w

lemma rankMKernel_def {n m : ℕ} (e : Fin m → (Fin n → ℝ) × ℝ → ℝ)
    (z w : (Fin n → ℝ) × ℝ) : rankMKernel e z w = ∑ k : Fin m, e k z * e k w := by rfl

lemma rankMKernel_integralOp {n m : ℕ} {e : Fin m → (Fin n → ℝ) × ℝ → ℝ}
    (hcont : ∀ k, Continuous (e k)) {M B : ℝ} (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hsupp : ∀ k z, M < ‖z‖ → e k z = 0) (hbound : ∀ k z, |e k z| ≤ B)
    {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) {f : (Fin n → ℝ) × ℝ → ℝ} (hf : MemMixedFun n f p q)
    (z : (Fin n → ℝ) × ℝ) : integralOp n (rankMKernel e) f z =
      ∑ k : Fin m, (∫ w, e k w * f w ∂((volume : Measure (Fin n → ℝ)).prod volume)) * e k z := by
  have hint : ∀ k : Fin m, Integrable (fun w ↦ (e k z * e k w) * f w)
      ((volume : Measure (Fin n → ℝ)).prod volume) := fun k ↦ by
    simpa only [mul_assoc, mul_comm (e k _) (f _)] using
      (@MemMixedLp.integrable_mul _ _ _ _ volume volume _ _ ℝ _ p (conjExp p) q (conjExp q)
        (holderConjugate_conjExp hp) (holderConjugate_conjExp hq) _ _
        ((memMixedFun_iff n f p q).mp hf) ((memMixedFun_iff n (e k) _ _).mp
          (memMixedFun_of_continuous_compact (hcont k) hM hB (hsupp k) (hbound k) _ _))).const_mul
        (e k z)
  rw [integralOp_def]; simp_rw [rankMKernel, Finset.sum_mul]
  rw [integral_finsetSum _ fun k _ ↦ hint k]
  exact Finset.sum_congr rfl fun k _ ↦ by simp_rw [mul_assoc]; rw [integral_const_mul, mul_comm]

lemma rankMKernel_props {m : ℕ} {e : Fin m → (Fin 1 → ℝ) × ℝ → ℝ}
    (hcont : ∀ k, Continuous (e k)) {M B L : ℝ} (hM : 0 ≤ M) (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hsupp : ∀ k z, M < ‖z‖ → e k z = 0) (hbound : ∀ k z, |e k z| ≤ B)
    (hlip : ∀ k z₁ z₂, |e k z₁ - e k z₂| ≤ L * ‖z₁ - z₂‖)
    (hortho : ∀ j k, ∫ w, e j w * e k w ∂μ1 = if j = k then 1 else 0) {p q : ℝ≥0∞} (hp : 1 ≤ p)
    (hq : 1 ≤ q) : Continuous (Function.uncurry (rankMKernel e)) ∧ IsSymmetricKernel 1
      (rankMKernel e) ∧ (∃ c, HasKernelDecay 1 (rankMKernel e) p q c 6 6) ∧
      IsRegularKernel 1 (rankMKernel e) ∧ IsIdempotentKernel 1 (rankMKernel e) p q ∧
      (∀ j, e j ∈ reproducingSubspace 1 (rankMKernel e) p q) := by
  have hcK : Continuous (Function.uncurry (rankMKernel e)) := by
    change Continuous fun p : ((Fin 1 → ℝ) × ℝ) × ((Fin 1 → ℝ) × ℝ) ↦
      ∑ k : Fin m, e k p.1 * e k p.2; fun_prop
  have hband : ∀ z w, 2 * M < ‖z - w‖ → rankMKernel e z w = 0 := fun z w hzw ↦ by
    have h1 : M < ‖z‖ ∨ M < ‖w‖ := by
      by_contra hle; rw [not_or, not_lt, not_lt] at hle
      exact (not_le_of_gt hzw) ((norm_sub_le z w).trans (by linarith))
    exact Finset.sum_eq_zero fun k _ ↦ h1.elim (fun hz ↦ by rw [hsupp k z hz, zero_mul])
      (fun hw ↦ by rw [hsupp k w hw, mul_zero])
  have hinv : ∀ r : ℝ≥0∞, 1 ≤ r → ((conjExp r)⁻¹).toReal ≤ 1 := fun r hr ↦ by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top
      (ENNReal.inv_le_one.mpr (one_le_conjExp hr))
  have hdec : ∃ c, HasKernelDecay 1 (rankMKernel e) p q c 6 6 := by
    refine ⟨_, hasKernelDecay_of_band_bound (R₀ := 2 * M) (B := (m : ℝ) * B ^ 2) (by positivity)
      (by positivity) (fun z w ↦ (Finset.abs_sum_le_sum_abs _ _).trans ?_) hband
      (by linarith [hinv p hp, hinv q hq]) (by linarith [hinv q hq])⟩
    have hs : (∑ k : Fin m, |e k z * e k w|) ≤ ∑ _k : Fin m, B ^ 2 :=
      Finset.sum_le_sum fun k _ ↦ by
        rw [abs_mul, sq]; exact mul_le_mul (hbound k z) (hbound k w) (abs_nonneg _) hB
    exact hs.trans (by simp)
  have hreg : IsRegularKernel 1 (rankMKernel e) :=
    isRegularKernel_of_band_lip hcK (R₀ := 2 * M) (L := (m : ℝ) * B * L) (by positivity)
      (by positivity) hband fun z₁ w₁ z w ↦ by
        simp only [rankMKernel, ← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ ↦
          B * L * (‖w₁ - w‖ + ‖z₁ - z‖)) fun k _ ↦ ?_).trans_eq (by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring))
        rw [show e k z₁ * e k w₁ - e k z * e k w =
          e k z₁ * (e k w₁ - e k w) + (e k z₁ - e k z) * e k w by ring]
        refine (abs_add_le _ _).trans ?_; simp only [abs_mul]
        linarith [mul_le_mul (hbound k z₁) (hlip k w₁ w) (abs_nonneg _) hB,
          mul_le_mul (hlip k z₁ z) (hbound k w) (abs_nonneg _) (mul_nonneg hL (norm_nonneg _))]
  have hmem_e : ∀ k, MemMixedLp (e k) p q volume volume := fun k ↦
    (memMixedFun_iff 1 (e k) p q).mp
      (memMixedFun_of_continuous_compact (hcont k) hM hB (hsupp k) (hbound k) p q)
  have hidemp : IsIdempotentKernel 1 (rankMKernel e) p q := fun f hf ↦ by
    have hmem_T : MemMixedFun 1 (integralOp 1 (rankMKernel e) f) p q := by
      rw [memMixedFun_iff, show integralOp 1 (rankMKernel e) f =
          ∑ k : Fin m, (∫ w, e k w * f w ∂μ1) • e k from
        funext fun z ↦ by rw [rankMKernel_integralOp hcont hM hB hsupp hbound hp hq hf z]; simp]
      exact Finset.sum_induction _ (fun g ↦ MemMixedLp g p q volume volume)
        (fun _ _ h₁ h₂ ↦ h₁.add hp hq h₂) MemMixedLp.zero fun k _ ↦ (hmem_e k).const_smul _
    refine ⟨hmem_T, fun z ↦ ?_⟩
    rw [rankMKernel_integralOp hcont hM hB hsupp hbound hp hq hmem_T z,
      rankMKernel_integralOp hcont hM hB hsupp hbound hp hq hf z]
    refine Finset.sum_congr rfl fun j _ ↦ congrArg (· * e j z) ?_
    have hint_jk : ∀ k, Integrable (fun w ↦ e j w * e k w) μ1 := fun k ↦
      @MemMixedLp.integrable_mul _ _ _ _ volume volume _ _ ℝ _ p (conjExp p) q (conjExp q)
        (holderConjugate_conjExp hp) (holderConjugate_conjExp hq) _ _ (hmem_e j)
        ((memMixedFun_iff 1 (e k) _ _).mp
          (memMixedFun_of_continuous_compact (hcont k) hM hB (hsupp k) (hbound k) _ _))
    rw [show (fun w ↦ e j w * integralOp 1 (rankMKernel e) f w) = fun w ↦ ∑ k : Fin m,
          (∫ u, e k u * f u ∂μ1) * (e j w * e k w) from funext fun w ↦ by
          rw [rankMKernel_integralOp hcont hM hB hsupp hbound hp hq hf w, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by ring,
      integral_finsetSum _ fun k _ ↦ (hint_jk k).const_mul _]
    simp_rw [integral_const_mul, hortho]; simp
  refine ⟨hcK, fun z w ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _, hdec, hreg, hidemp,
    fun j ↦ (mem_reproducingSubspace_iff ..).mpr ⟨hmem_e j, fun z ↦ ?_⟩⟩
  rw [rankMKernel_integralOp hcont hM hB hsupp hbound hp hq (hmem_e j) z]; simp_rw [hortho]; simp

lemma rank1_prod1D_props {u v : ℝ → ℝ} (hu_c : Continuous u) (hv_c : Continuous v)
    {M Bu Bv Lu Lv : ℝ} (hM : 0 ≤ M) (hBu : 0 ≤ Bu) (hBv : 0 ≤ Bv) (hLu : 0 ≤ Lu) (hLv : 0 ≤ Lv)
    (hu_supp : ∀ t, M < |t| → u t = 0) (hv_supp : ∀ t, M < |t| → v t = 0)
    (hu_b : ∀ t, |u t| ≤ Bu) (hv_b : ∀ t, |v t| ≤ Bv)
    (hu_l : ∀ t₁ t₂, |u t₁ - u t₂| ≤ Lu * |t₁ - t₂|)
    (hv_l : ∀ t₁ t₂, |v t₁ - v t₂| ≤ Lv * |t₁ - t₂|) (hu_sq : ∫ t : ℝ, (u t) ^ 2 = 1)
    (hv_sq : ∫ t : ℝ, (v t) ^ 2 = 1) {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    let ψ : (Fin 1 → ℝ) × ℝ → ℝ := fun z ↦ u (z.1 0) * v z.2
    let K : ((Fin 1 → ℝ) × ℝ) → ((Fin 1 → ℝ) × ℝ) → ℝ := fun z w ↦ ψ z * ψ w
    Continuous (Function.uncurry K) ∧ IsSymmetricKernel 1 K ∧
      (∃ c, HasKernelDecay 1 K p q c 6 6) ∧ IsRegularKernel 1 K ∧
      IsIdempotentKernel 1 K p q ∧ ψ ∈ reproducingSubspace 1 K p q ∧
      Continuous ψ ∧ (∀ z, M < ‖z‖ → ψ z = 0) ∧ (∀ z, |ψ z| ≤ Bu * Bv) := by
  let ψ : (Fin 1 → ℝ) × ℝ → ℝ := fun z ↦ u (z.1 0) * v z.2
  let e : Fin 1 → (Fin 1 → ℝ) × ℝ → ℝ := fun _ ↦ ψ
  rcases prod1D_props (c := 1) (M := M) (Bu := Bu) (Bv := Bv) (Lu := Lu) (Lv := Lv) zero_le_one
    hu_c hv_c hu_supp hv_supp hu_b hv_b hu_l hv_l with ⟨hpc, hps, hpb, hpl⟩
  simp only [one_mul] at hpc hps hpb hpl
  have ho : ∀ j k : Fin 1, ∫ w, e j w * e k w ∂μ1 = if j = k then 1 else 0 := fun j k ↦ by
    rcases Subsingleton.elim j k with rfl
    rw [show (if j = j then (1 : ℝ) else 0) = 1 by simp, show (fun w : (Fin 1 → ℝ) × ℝ ↦
        e j w * e j w) = fun w ↦ (u (w.1 0)) ^ 2 * (v w.2) ^ 2 from
        funext fun w ↦ by dsimp [e, ψ]; ring,
      integral_prod_1d (u := fun t ↦ (u t) ^ 2) (v := fun t ↦ (v t) ^ 2), hu_sq, hv_sq, mul_one]
  rcases rankMKernel_props (e := e) (fun _ ↦ hpc) hM (mul_nonneg hBu hBv) (by positivity)
      (fun _ ↦ hps) (fun _ ↦ hpb) (fun _ ↦ hpl) ho hp hq with ⟨h1, h2, h3, h4, h5, h6⟩
  have hK : (fun z w ↦ ψ z * ψ w) = rankMKernel e := funext₂ fun z w ↦ by simp [rankMKernel, e]
  dsimp only; rw [hK]; exact ⟨h1, h2, h3, h4, h5, h6 0, hpc, hps, hpb⟩

lemma setIntegral_boxTime_eq_integral {R : ℝ} {f : ℝ → ℝ}
    (hsupp : ∀ t, R / 2 < |t| → f t = 0) : ∫ t in boxTime R, f t = ∫ t : ℝ, f t :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ hsupp t (by
    rw [mem_boxTime_iff, Set.mem_Icc, not_and_or, not_le, not_le] at ht
    exact ht.elim (fun h ↦ (by linarith : R / 2 < -t).trans_le (neg_le_abs t))
      (fun h ↦ h.trans_le (le_abs_self t)))

lemma rank1_sSup_cube_norm {ψ : (Fin 1 → ℝ) × ℝ → ℝ} (hψ : Continuous ψ)
    {R S B N : ℝ} (hR : 0 ≤ R) (hS : 0 ≤ S) (hN : 0 ≤ N) (hb : ∀ z, |ψ z| ≤ B) (h0 : |ψ 0| = B)
    (p' q' : ℝ≥0∞) (hnorm : mixedFunNorm 1 ψ p' q' = N) :
    sSup ((fun z ↦ mixedFunNorm 1 (fun w ↦ ψ z * ψ w) p' q') '' cube 1 R S) = B * N := by
  have h0_mem : (0 : (Fin 1 → ℝ) × ℝ) ∈ cube 1 R S := by
    rw [mem_cube_iff, mem_boxSpace_iff, mem_boxTime_iff, Set.mem_Icc]
    exact ⟨fun _ ↦ by simp; constructor <;> linarith, by simp; constructor <;> linarith⟩
  have hK_norm : ∀ z, mixedFunNorm 1 (fun w ↦ ψ z * ψ w) p' q' = |ψ z| * N := fun z ↦ by
    change mixedFunNorm 1 (ψ z • ψ) p' q' = _; rw [mixedFunNorm_smul_eq _ hψ p' q', hnorm]
  simp_rw [hK_norm]
  have hbdd : ∀ y ∈ (fun z ↦ |ψ z| * N) '' cube 1 R S, y ≤ B * N := by
    rintro _ ⟨z, _, rfl⟩; exact mul_le_mul_of_nonneg_right (hb z) hN
  refine le_antisymm (csSup_le ⟨|ψ 0| * N, ⟨0, h0_mem, rfl⟩⟩ hbdd) ?_
  rw [← h0]; exact le_csSup ⟨B * N, hbdd⟩ ⟨0, h0_mem, rfl⟩

lemma integrable_sq_of_closedBall {n : ℕ} {g : (Fin n → ℝ) × ℝ → ℝ} (hg : Continuous g)
    {M : ℝ} (hsupp : ∀ z, M < ‖z‖ → g z = 0) :
    Integrable (fun w ↦ (g w) ^ 2) ((volume : Measure (Fin n → ℝ)).prod volume) :=
  compact_closedBall_integrable (hg.pow 2) fun z hz ↦ by rw [hsupp z hz]; norm_num

private lemma trap0_prod_props {c b x₀ M : ℝ} (hc : 0 ≤ c) (hb : 0 < b) (hM : |x₀| + b ≤ M) :
    let e : (Fin 1 → ℝ) × ℝ → ℝ := fun z ↦ c * trap 0 b (z.1 0 - x₀) * trap 0 b z.2
    Continuous e ∧ (∀ z, M < ‖z‖ → e z = 0) ∧ (∀ z, |e z| ≤ c) ∧
      (∀ z₁ z₂, |e z₁ - e z₂| ≤ (2 * c / b) * ‖z₁ - z₂‖) ∧
      ∫ w, (e w) ^ 2 ∂μ1 = c ^ 2 * (4 * b ^ 2 / 9) := by
  have hlu : ∀ t₁ t₂, |trap 0 b (t₁ - x₀) - trap 0 b (t₂ - x₀)| ≤ (1 / b) * |t₁ - t₂| :=
    fun t₁ t₂ ↦ (trap_lipschitz hb (t₁ - x₀) (t₂ - x₀)).trans_eq (by
      rw [show t₁ - x₀ - (t₂ - x₀) = t₁ - t₂ by ring, sub_zero, div_eq_inv_mul, one_div])
  have hlv : ∀ t₁ t₂, |trap 0 b t₁ - trap 0 b t₂| ≤ (1 / b) * |t₁ - t₂| := fun t₁ t₂ ↦
    (trap_lipschitz hb t₁ t₂).trans_eq (by rw [sub_zero, div_eq_inv_mul, one_div])
  rcases prod1D_props (c := c) (M := M) (Bu := 1) (Bv := 1) (Lu := 1 / b) (Lv := 1 / b) hc
    (u := fun t ↦ trap 0 b (t - x₀))
    ((trap_continuous 0 b).comp (continuous_id.sub continuous_const)) (trap_continuous 0 b)
    (fun t ht ↦ trap_eq_zero_of_le_abs hb (by
      have hsub := abs_sub_abs_le_abs_sub t x₀; linarith [abs_nonneg x₀]))
    (fun t ht ↦ trap_eq_zero_of_le_abs hb (by linarith [abs_nonneg x₀]))
    (fun t ↦ abs_trap_le_one 0 b (t - x₀)) (abs_trap_le_one 0 b) hlu hlv with ⟨h1, h2, h3, h4⟩
  refine ⟨h1, h2, fun z ↦ (h3 z).trans_eq (by ring),
    fun z₁ z₂ ↦ (h4 z₁ z₂).trans_eq (by ring), ?_⟩
  rw [show (fun w : (Fin 1 → ℝ) × ℝ ↦ (c * trap 0 b (w.1 0 - x₀) * trap 0 b w.2) ^ 2) =
      fun w ↦ (c ^ 2 * trap 0 b (w.1 0 - x₀) ^ 2) * trap 0 b w.2 ^ 2 from funext fun w ↦ by ring,
    integral_prod_1d (u := fun t ↦ c ^ 2 * trap 0 b (t - x₀) ^ 2) (v := fun t ↦ trap 0 b t ^ 2),
    integral_const_mul, integral_sub_right_eq_self (fun t ↦ trap 0 b t ^ 2),
    trap_sq_integral le_rfl hb]; ring

private lemma rank2_disjoint_props {e₀ e₁ : (Fin 1 → ℝ) × ℝ → ℝ}
    (hc₀ : Continuous e₀) (hc₁ : Continuous e₁) {M B L : ℝ} (hM : 0 ≤ M) (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hs₀ : ∀ z, M < ‖z‖ → e₀ z = 0) (hs₁ : ∀ z, M < ‖z‖ → e₁ z = 0) (hb₀ : ∀ z, |e₀ z| ≤ B)
    (hb₁ : ∀ z, |e₁ z| ≤ B) (hl₀ : ∀ z₁ z₂, |e₀ z₁ - e₀ z₂| ≤ L * ‖z₁ - z₂‖)
    (hl₁ : ∀ z₁ z₂, |e₁ z₁ - e₁ z₂| ≤ L * ‖z₁ - z₂‖) (hi₀ : ∫ w, (e₀ w) ^ 2 ∂μ1 = 1)
    (hi₁ : ∫ w, (e₁ w) ^ 2 ∂μ1 = 1) (hdisj : ∀ w, e₀ w * e₁ w = 0) :
    let K := rankMKernel ![e₀, e₁]
    Continuous (Function.uncurry K) ∧ IsSymmetricKernel 1 K ∧
      (∃ c, HasKernelDecay 1 K 2 2 c 6 6) ∧ IsRegularKernel 1 K ∧ IsIdempotentKernel 1 K 2 2 ∧
      e₀ ∈ reproducingSubspace 1 K 2 2 ∧ e₁ ∈ reproducingSubspace 1 K 2 2 := by
  let e : Fin 2 → (Fin 1 → ℝ) × ℝ → ℝ := ![e₀, e₁]
  have ho : ∀ j k : Fin 2, ∫ w, e j w * e k w ∂μ1 = if j = k then 1 else 0 :=
    Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨by simpa [e, sq] using hi₀,
      by simp [e, hdisj]⟩, Fin.forall_fin_two.mpr ⟨by simp [e, mul_comm (e₁ _), hdisj],
      by simpa [e, sq] using hi₁⟩⟩
  rcases rankMKernel_props (e := e) (Fin.forall_fin_two.mpr ⟨hc₀, hc₁⟩) hM hB hL
      (Fin.forall_fin_two.mpr ⟨hs₀, hs₁⟩) (Fin.forall_fin_two.mpr ⟨hb₀, hb₁⟩)
      (Fin.forall_fin_two.mpr ⟨hl₀, hl₁⟩) ho (p := 2) (q := 2) (by norm_num) (by norm_num)
    with ⟨h1, h2, h3, h4, h5, h6⟩
  exact ⟨h1, h2, h3, h4, h5, h6 0, h6 1⟩

end KernelHelpers

section Erratum2

/-- Normalized piecewise-linear trapezoid function `1 / 2 * trap 1 4` with unit `L²` norm. -/
noncomputable def uTrap14 (t : ℝ) : ℝ := (1 / 2 : ℝ) * trap 1 4 t
lemma uTrap14_def (t : ℝ) : uTrap14 t = (1 / 2 : ℝ) * trap 1 4 t := by rfl
private noncomputable abbrev vTrap038 (t : ℝ) : ℝ := 2 * trap 0 (3 / 8) t
private noncomputable abbrev psiErr2 (z : (Fin 1 → ℝ) × ℝ) : ℝ := uTrap14 (z.1 0) * vTrap038 z.2

lemma uTrap14_props : Continuous uTrap14 ∧ (∀ t, 4 < |t| → uTrap14 t = 0) ∧
    (∀ t, |uTrap14 t| ≤ 1 / 2) ∧ (∀ t₁ t₂, |uTrap14 t₁ - uTrap14 t₂| ≤ (1 / 6) * |t₁ - t₂|) ∧
    (∫ t : ℝ, (uTrap14 t) ^ 2 = 1) ∧ Integrable (fun t ↦ (uTrap14 t) ^ 2) volume := by
  rcases scaled_trap_props (c := 1 / 2) (a := 1) (b := 4) (M := 4) (by norm_num) (by norm_num)
    (by norm_num) le_rfl with ⟨h1, h2, h3, h4, _, h6, _, h8, _⟩
  exact ⟨h1, h2, h3, fun t₁ t₂ ↦ (h4 t₁ t₂).trans_eq (by norm_num), h6.trans (by norm_num), h8⟩

private lemma vTrap038_props {M : ℝ} (hM : 3 / 8 ≤ M) : Continuous vTrap038 ∧
    (∀ t, M < |t| → vTrap038 t = 0) ∧ (∀ t, |vTrap038 t| ≤ 2) ∧
    (∀ t₁ t₂, |vTrap038 t₁ - vTrap038 t₂| ≤ (16 / 3) * |t₁ - t₂|) ∧
    (∫ t : ℝ, vTrap038 t = 3 / 4) ∧ (∫ t : ℝ, (vTrap038 t) ^ 2 = 1) ∧ Integrable vTrap038 volume ∧
    Integrable (fun t ↦ (vTrap038 t) ^ 2) volume ∧ (∀ t, 0 ≤ vTrap038 t) := by
  rcases scaled_trap_props (c := 2) (a := 0) (b := 3 / 8) (M := M) (by norm_num) le_rfl
    (by norm_num) hM with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  exact ⟨h1, h2, h3, fun t₁ t₂ ↦ (h4 t₁ t₂).trans_eq (by norm_num), h5.trans (by norm_num),
    h6.trans (by norm_num), h7, h8, h9⟩

/-- Genuine-carrier counterexample at `n = 1, p = q = 2, δ = 1/2, R = S = 1`: a continuous
compactly supported rank-1 kernel `K z w = ψ z * ψ w` yields
`ψ ∈ unitConcentratedSet 1 K 2 2 1 1 (1/2)` with `‖ψ‖_{2,2,C_{1,1}} = 1 - δ = 1/2`, yet
`‖ψ‖_{∞,∞,C_{1,1}} = 1 > (sup_{C_{1,1}} ‖K(x,y,·,·)‖_{2,2} / (1 - δ)^{1/2}) * ‖ψ‖_{2,2,C_{1,1}}`.
-/
theorem erratum_lemma3_3_denominator_counterexample :
    ∃ (K : ((Fin 1 → ℝ) × ℝ) → ((Fin 1 → ℝ) × ℝ) → ℝ) (ψ : (Fin 1 → ℝ) × ℝ → ℝ) (c α β : ℝ),
      K = (fun z w ↦ ψ z * ψ w) ∧ Continuous (Function.uncurry K) ∧ IsSymmetricKernel 1 K ∧
      HasKernelDecay 1 K 2 2 c α β ∧ IsRegularKernel 1 K ∧ IsIdempotentKernel 1 K 2 2 ∧
      ψ ∈ unitConcentratedSet 1 K 2 2 1 1 (1 / 2) ∧ mixedCubeNorm 1 1 1 ψ 2 2 = 1 / 2 ∧
      (sSup ((fun z ↦ mixedFunNorm 1 (K z) 2 2) '' cube 1 1 1) /
        (1 - (1 / 2 : ℝ)) ^ ((1 : ℝ) / 2)) * mixedCubeNorm 1 1 1 ψ 2 2 <
        mixedCubeNorm 1 1 1 ψ ∞ ∞ := by
  let K : ((Fin 1 → ℝ) × ℝ) → ((Fin 1 → ℝ) × ℝ) → ℝ := fun z w ↦ psiErr2 z * psiErr2 w
  rcases uTrap14_props with ⟨huc, hus, hub, hul, husq, husqi⟩
  rcases vTrap038_props (M := 4) (by norm_num) with ⟨hvc, hvs, hvb, hvl, _, hvsq, _, hvsqi, _⟩
  rcases rank1_prod1D_props (u := uTrap14) (v := vTrap038) huc hvc (M := 4) (Bu := 1 / 2)
    (Bv := 2) (Lu := 1 / 6) (Lv := 16 / 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hus hvs hub hvb hul hvl husq hvsq (p := 2) (q := 2) (by norm_num) (by norm_num)
    with ⟨hcontK, hsymK, ⟨c, hdecK⟩, hregK, hidempK, hrepK, hpsi_c, _, hpsib'⟩
  have hnorm_full : mixedFunNorm 1 psiErr2 2 2 = 1 := by
    rw [prod1D_funNorm_two huc hvc husqi hvsqi, husq, hvsq]; norm_num
  have hcube_norm : mixedCubeNorm 1 1 1 psiErr2 2 2 = 1 / 2 := by
    have hu1 : ∫ x in boxTime 1, (uTrap14 x) ^ 2 = 1 / 4 := by
      rw [setIntegral_congr_fun (measurableSet_boxTime 1) (fun x hx ↦ by
            rw [mem_boxTime_iff, Set.mem_Icc] at hx; dsimp only [uTrap14]
            rw [trap_eq_one_of_abs_le (by norm_num) (abs_le.mpr ⟨by linarith, by linarith⟩)]
            norm_num : ∀ x ∈ boxTime 1, (uTrap14 x) ^ 2 = (1 / 4 : ℝ)), setIntegral_const,
        smul_eq_mul, Measure.real, volume_boxTime, ENNReal.toReal_ofReal (by norm_num)]; norm_num
    rw [prod1D_cubeNorm_two 1 1 huc hvc husqi hvsqi, hu1,
      (setIntegral_boxTime_eq_integral fun y hy ↦ by
        dsimp only [vTrap038]; rw [trap_eq_zero_of_le_abs (by norm_num) (by linarith)]; norm_num
        ).trans hvsq, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hu0 : uTrap14 0 = 1 / 2 := by
    dsimp [uTrap14]; rw [trap_zero (by norm_num) (by norm_num), mul_one]
  have hv0 : vTrap038 0 = 2 := by dsimp [vTrap038]; rw [trap_zero le_rfl (by norm_num), mul_one]
  have hsup_eq : sSup ((fun z ↦ mixedFunNorm 1 (K z) 2 2) '' cube 1 1 1) = 1 :=
    (rank1_sSup_cube_norm hpsi_c (B := 1) (by norm_num) (by norm_num) (by norm_num)
      (fun z ↦ (hpsib' z).trans_eq (by norm_num))
      (by simp only [Prod.fst_zero, Prod.snd_zero, Pi.zero_apply]; rw [hu0, hv0]; norm_num) 2 2
        hnorm_full).trans (by norm_num)
  have hcube_top : mixedCubeNorm 1 1 1 psiErr2 ∞ ∞ = 1 := by
    rw [eMixedCubeNorm_prod_1d 1 1 huc.aestronglyMeasurable hvc.aestronglyMeasurable ∞ ∞,
      eLpNorm_top_eq_of_continuous huc (by norm_num) hub (by rw [hu0]; norm_num)
        (fun _ ↦ open_ball_restrict_Icc_pos (x₀ := 0) (by norm_num)),
      eLpNorm_top_eq_of_continuous hvc (by norm_num) hvb (by rw [hv0]; norm_num)
        (fun _ ↦ open_ball_restrict_Icc_pos (x₀ := 0) (by norm_num)),
      ← ENNReal.ofReal_mul (by norm_num), ENNReal.toReal_ofReal (by norm_num)]; norm_num
  refine ⟨K, psiErr2, c, 6, 6, rfl, hcontK, hsymK, hdecK, hregK, hidempK,
    (mem_unitConcentratedSet_iff ..).mpr ⟨(mem_concentratedSet_iff ..).mpr
      ⟨hrepK, by rw [hnorm_full, hcube_norm]; norm_num⟩, hnorm_full⟩, hcube_norm, ?_⟩
  rw [hsup_eq, hcube_norm, hcube_top, show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num,
    div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]
  have hsq : (1 / 2 : ℝ) ^ ((1 : ℝ) / 2) * (1 / 2 : ℝ) ^ ((1 : ℝ) / 2) = 1 / 2 := by
    rw [← Real.rpow_add (by norm_num)]; norm_num
  have hlt1 : (1 / 2 : ℝ) ^ ((1 : ℝ) / 2) < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ ((1 : ℝ) / 2) := by positivity
  nlinarith

end Erratum2

section Erratum3

private noncomputable abbrev uTrap425 (t : ℝ) : ℝ := (1 / 30 : ℝ) * trap 425 500 t
private noncomputable abbrev psiErr3 (z : (Fin 1 → ℝ) × ℝ) : ℝ := uTrap425 (z.1 0) * vTrap038 z.2

/-- Genuine-carrier counterexample at `n = 1, p = 1, q = 2, R = 1000, S = 1, δ = 1/2`: a
continuous compactly supported rank-1 kernel `K z w = ψ z * ψ w` yields
`f = (6 / 185) • ψ ∈ unitConcentratedSet 1 K 1 2 1000 1 (1/2)` disproving the swapped
`R^{(p-1)n} S^{q-1}` norm bound and deterministically disproving the `R^{n p} S^q` sampling lower
bound on every sample grid `(x, y)`. -/
theorem erratum_lemma4_1_part3_exponent_counterexample :
    ∃ (K : ((Fin 1 → ℝ) × ℝ) → ((Fin 1 → ℝ) × ℝ) → ℝ) (f : (Fin 1 → ℝ) × ℝ → ℝ) (c α β : ℝ),
      Continuous (Function.uncurry K) ∧ IsSymmetricKernel 1 K ∧ HasKernelDecay 1 K 1 2 c α β ∧
      IsRegularKernel 1 K ∧ IsIdempotentKernel 1 K 1 2 ∧
      f ∈ unitConcentratedSet 1 K 1 2 1000 1 (1 / 2) ∧
      let D : ℝ := sSup ((fun z ↦ mixedFunNorm 1 (K z) ∞ 2) '' cube 1 1000 1) / (1 - (1 / 2 : ℝ))
      (1000 : ℝ) ^ (((1 : ℝ) - 1) * 1) * (1 : ℝ) ^ ((2 : ℝ) - 1) * D ^ ((1 : ℝ) * 2 - 1) *
          mixedCubeNorm 1 1000 1 f 1 1 < mixedCubeNorm 1 1000 1 f 1 2 ^ ((1 : ℝ) * 2) ∧
      ∀ (l m : ℕ) (_hl : 1 ≤ l) (_hm : 1 ≤ m) (x : Fin l → Fin 1 → ℝ) (y : Fin m → ℝ),
        (∑ j : Fin m, (∑ i : Fin l, |f (x i, y j)|) ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) <
          ((l : ℝ) * (m : ℝ) ^ ((1 : ℝ) / 2) * (1 - (1 / 2 : ℝ)) ^ (2 : ℝ) *
            D ^ ((1 : ℝ) - 2) / ((1000 : ℝ) ^ (1 : ℝ) * (1 : ℝ) ^ (2 : ℝ))) *
            (1 - (1 / 2 : ℝ)) * mixedFunNorm 1 f 1 2 := by
  let K : ((Fin 1 → ℝ) × ℝ) → ((Fin 1 → ℝ) × ℝ) → ℝ := fun z w ↦ psiErr3 z * psiErr3 w
  let f : (Fin 1 → ℝ) × ℝ → ℝ := (6 / 185 : ℝ) • psiErr3
  rcases scaled_trap_props (c := 1 / 30) (a := 425) (b := 500) (M := 500) (by norm_num)
    (by norm_num) (by norm_num) le_rfl with ⟨huc, hus, hub, hul, hui', husq', hui, _, hunn⟩
  rcases vTrap038_props (M := 3 / 8) le_rfl
    with ⟨hvc, hvs, hvb, hvl, hvi_val, hvsq, hvi, hvsqi, hvnn⟩
  have husq : ∫ t : ℝ, (uTrap425 t) ^ 2 = 1 := husq'.trans (by norm_num)
  have hui_val : ∫ t : ℝ, uTrap425 t = 185 / 6 := hui'.trans (by norm_num)
  rcases rank1_prod1D_props (u := uTrap425) (v := vTrap038) huc hvc (M := 500) (Bu := 1 / 30)
    (Bv := 2) (Lu := (1 / 30) / (500 - 425)) (Lv := 16 / 3) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hus (fun t ht ↦ hvs t (by linarith)) hub hvb hul
    hvl husq hvsq (p := 1) (q := 2) le_rfl (by norm_num)
    with ⟨hcontK, hsymK, ⟨c, hdecK⟩, hregK, hidempK, hrepψ, hpsi_c, _, hpsib'⟩
  have hrepf : f ∈ reproducingSubspace 1 K 1 2 := by
    refine (mem_reproducingSubspace_iff ..).mpr
      ⟨((memMixedFun_iff ..).mp hrepψ.1).const_smul _, fun z ↦ ?_⟩
    rw [integralOp_def, show (fun w ↦ K z w * f w) = fun w ↦ (6 / 185 : ℝ) * (K z w * psiErr3 w)
        from funext fun w ↦ by dsimp only [f, Pi.smul_apply, smul_eq_mul]; ring,
      integral_const_mul, ← integralOp_def]; exact congrArg ((6 / 185 : ℝ) * ·) (hrepψ.2 z)
  have hf_12 : mixedFunNorm 1 f 1 2 = 1 := by
    rw [mixedFunNorm_smul_eq _ hpsi_c 1 2, abs_of_pos (by norm_num),
      eMixedFunNorm_prod_1d huc.aestronglyMeasurable hvc.aestronglyMeasurable 1 2,
      eLpNorm_one_eq_of_nonneg hui hunn, eLpNorm_two_eq_of_integrable_sq hvc.aestronglyMeasurable
        hvsqi, hui_val, hvsq, Real.sqrt_one, ENNReal.ofReal_one, mul_one,
      ENNReal.toReal_ofReal (by norm_num)]; norm_num
  have hf_c12 : mixedCubeNorm 1 1000 1 f 1 2 = 1 := by
    rw [mixedCubeNorm_smul_eq 1000 1 _ hpsi_c 1 2, abs_of_pos (by norm_num),
      eMixedCubeNorm_prod_1d 1000 1 huc.aestronglyMeasurable hvc.aestronglyMeasurable 1 2,
      eLpNorm_one_eq_of_nonneg hui.restrict hunn, eLpNorm_two_eq_of_integrable_sq
        hvc.aestronglyMeasurable hvsqi.restrict, setIntegral_boxTime_eq_integral fun t ht ↦
        hus t (by linarith), hui_val, setIntegral_boxTime_eq_integral fun t ht ↦ by
        rw [hvs t (by linarith), zero_pow (by norm_num)], hvsq, Real.sqrt_one, ENNReal.ofReal_one,
      mul_one, ENNReal.toReal_ofReal (by norm_num)]; norm_num
  have hf_c11 : mixedCubeNorm 1 1000 1 f 1 1 = 3 / 4 := by
    rw [mixedCubeNorm_smul_eq 1000 1 _ hpsi_c 1 1, abs_of_pos (by norm_num),
      eMixedCubeNorm_prod_1d 1000 1 huc.aestronglyMeasurable hvc.aestronglyMeasurable 1 1,
      eLpNorm_one_eq_of_nonneg hui.restrict hunn, eLpNorm_one_eq_of_nonneg hvi.restrict hvnn,
      setIntegral_boxTime_eq_integral fun t ht ↦ hus t (by linarith), hui_val,
      setIntegral_boxTime_eq_integral fun t ht ↦ hvs t (by linarith), hvi_val,
      ← ENNReal.ofReal_mul (by norm_num), ENNReal.toReal_ofReal (by norm_num)]; norm_num
  have hpsi_top2 : mixedFunNorm 1 psiErr3 ∞ 2 = 1 / 30 := by
    rw [eMixedFunNorm_prod_1d huc.aestronglyMeasurable hvc.aestronglyMeasurable ∞ 2,
      eLpNorm_top_eq_of_continuous huc (by norm_num) hub (x₀ := 0) (by
        rw [trap_zero (by norm_num) (by norm_num)]; norm_num) (fun _ hU h0 ↦ hU.measure_pos volume
        ⟨0, h0⟩), eLpNorm_two_eq_of_integrable_sq hvc.aestronglyMeasurable hvsqi, hvsq,
      Real.sqrt_one, ENNReal.ofReal_one, mul_one, ENNReal.toReal_ofReal (by norm_num)]
  have hpsib : ∀ z, |psiErr3 z| ≤ 1 / 15 := fun z ↦ (hpsib' z).trans_eq (by norm_num)
  have hD : sSup ((fun z ↦ mixedFunNorm 1 (K z) ∞ 2) '' cube 1 1000 1) / (1 - (1 / 2 : ℝ)) =
      1 / 225 := by
    have h0_psi : |psiErr3 0| = 1 / 15 := by
      dsimp only [psiErr3, uTrap425, vTrap038]
      simp only [Prod.fst_zero, Prod.snd_zero, Pi.zero_apply]
      rw [trap_zero (by norm_num) (by norm_num), trap_zero le_rfl (by norm_num)]; norm_num
    rw [rank1_sSup_cube_norm hpsi_c (R := 1000) (S := 1) (B := 1 / 15) (N := 1 / 30) (by norm_num)
      (by norm_num) (by norm_num) hpsib h0_psi ∞ 2 hpsi_top2]; norm_num
  refine ⟨K, f, c, 6, 6, hcontK, hsymK, hdecK, hregK, hidempK,
    (mem_unitConcentratedSet_iff ..).mpr
      ⟨(mem_concentratedSet_iff ..).mpr ⟨hrepf, by rw [hf_12, hf_c12]; norm_num⟩, hf_12⟩, ?_, ?_⟩
  · rw [hD, hf_c11, hf_c12]; norm_num
  · intro l m hl hm x y; rw [hD, hf_12]
    have hfb : ∀ z, |f z| ≤ 2 / 925 := fun z ↦ by
      dsimp [f]; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6 / 185)]; linarith [hpsib z]
    have hsum_j : ∑ j : Fin m, (∑ i : Fin l, |f (x i, y j)|) ^ (2 : ℝ) ≤
        (m : ℝ) * ((l : ℝ) * (2 / 925)) ^ (2 : ℝ) :=
      (Finset.sum_le_sum (g := fun _ ↦ ((l : ℝ) * (2 / 925)) ^ (2 : ℝ)) fun j _ ↦
        Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) ((Finset.sum_le_sum
          (g := fun _ ↦ (2 / 925 : ℝ)) fun i _ ↦ hfb (x i, y j)).trans (by simp))
          (by norm_num)).trans (by simp)
    have hl0 : (0 : ℝ) < l := Nat.cast_pos.mpr (by omega)
    have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    calc (∑ j : Fin m, (∑ i : Fin l, |f (x i, y j)|) ^ (2 : ℝ)) ^ ((1 : ℝ) / 2)
        ≤ ((m : ℝ) * ((l : ℝ) * (2 / 925)) ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) :=
          Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity) hsum_j (by norm_num)
      _ = (l : ℝ) * (m : ℝ) ^ ((1 : ℝ) / 2) * (2 / 925) := by
          rw [Real.mul_rpow hm0.le (by positivity), ← Real.rpow_mul (by positivity)]
          norm_num; ring
      _ < (l : ℝ) * (m : ℝ) ^ ((1 : ℝ) / 2) * (9 / 320) :=
          mul_lt_mul_of_pos_left (by norm_num) (by positivity)
      _ = ((l : ℝ) * (m : ℝ) ^ ((1 : ℝ) / 2) * (1 - (1 / 2 : ℝ)) ^ (2 : ℝ) *
            (1 / 225 : ℝ) ^ ((1 : ℝ) - 2) / ((1000 : ℝ) ^ (1 : ℝ) * (1 : ℝ) ^ (2 : ℝ))) *
            (1 - (1 / 2 : ℝ)) * 1 := by norm_num [show (1 : ℝ) - 2 = -(1 : ℝ) by norm_num]; ring

end Erratum3

section Erratum4

private noncomputable abbrev e0Err4 (z : (Fin 1 → ℝ) × ℝ) : ℝ :=
  18 * trap 0 (1 / 12) (z.1 0) * trap 0 (1 / 12) z.2
private noncomputable abbrev e1Err4 (z : (Fin 1 → ℝ) × ℝ) : ℝ :=
  9 * trap 0 (1 / 6) (z.1 0 - 1 / 4) * trap 0 (1 / 6) z.2

/-- Genuine-carrier counterexample at `n = 1, p = q = 2, R = S = 1`: a continuous compactly
supported rank-2 orthonormal kernel `K z w = e₀ z * e₀ w + e₁ z * e₁ w` with
`f = e₀, g = e₁ ∈ reproducingSubspace 1 K 2 2`, `‖f‖_{2,2} = ‖g‖_{2,2} = 1`, and `z₀ = 0`
satisfies
`|(|f z₀| - |g z₀|) - (R^n S)⁻¹ ∫_{C_{1,1}} (|f| - |g|)| = 145/8 > 18 ≥ ‖f - g‖_{∞,∞,C_{1,1}}`.
-/
theorem erratum_lemma4_2_d_factor_counterexample :
    ∃ (K : ((Fin 1 → ℝ) × ℝ) → ((Fin 1 → ℝ) × ℝ) → ℝ)
      (f g : (Fin 1 → ℝ) × ℝ → ℝ) (z₀ : (Fin 1 → ℝ) × ℝ) (c α β : ℝ),
      Continuous (Function.uncurry K) ∧ IsSymmetricKernel 1 K ∧ HasKernelDecay 1 K 2 2 c α β ∧
      IsRegularKernel 1 K ∧ IsIdempotentKernel 1 K 2 2 ∧
      f ∈ reproducingSubspace 1 K 2 2 ∧ g ∈ reproducingSubspace 1 K 2 2 ∧
      mixedFunNorm 1 f 2 2 = 1 ∧ mixedFunNorm 1 g 2 2 = 1 ∧ z₀ ∈ cube 1 1 1 ∧
      mixedCubeNorm 1 1 1 (f - g) ∞ ∞ < |(|f z₀| - |g z₀|) - ((1 : ℝ) ^ 1 * 1)⁻¹ *
        ∫ z in cube 1 1 1, (|f z| - |g z|) ∂((volume : Measure (Fin 1 → ℝ)).prod volume)| := by
  let K := rankMKernel ![e0Err4, e1Err4]
  rcases trap0_prod_props (c := 18) (b := 1 / 12) (x₀ := 0) (M := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) with ⟨hc0, hs0, hb0, hl0, hi0'⟩
  simp only [sub_zero] at hc0 hs0 hb0 hl0 hi0'
  rcases trap0_prod_props (c := 9) (b := 1 / 6) (x₀ := 1 / 4) (M := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) with ⟨hc1, hs1, hb1', hl1', hi1'⟩
  have hb1 : ∀ z, |e1Err4 z| ≤ 18 := fun z ↦ (hb1' z).trans (by norm_num)
  have hi0 : ∫ w, (e0Err4 w) ^ 2 ∂μ1 = 1 := hi0'.trans (by norm_num)
  have hi1 : ∫ w, (e1Err4 w) ^ 2 ∂μ1 = 1 := hi1'.trans (by norm_num)
  have hdisj : ∀ w, e0Err4 w * e1Err4 w = 0 := fun w ↦ by
    dsimp only [e0Err4, e1Err4]; by_cases hw : |w.1 0| < 1 / 12
    · rw [trap_eq_zero_of_le_abs (by norm_num) (by
        have := (abs_lt.mp hw).2; rw [abs_of_nonpos (by linarith)]
        linarith : 1 / 6 ≤ |w.1 0 - 1 / 4|)]; ring
    · rw [trap_eq_zero_of_le_abs (by norm_num) (not_lt.mp hw)]; ring
  rcases rank2_disjoint_props hc0 hc1 (M := 1 / 2) (B := 18) (L := 432) (by norm_num)
    (by norm_num) (by norm_num) hs0 hs1 hb0 hb1 (fun z₁ z₂ ↦ (hl0 z₁ z₂).trans_eq (by norm_num))
    (fun z₁ z₂ ↦ (hl1' z₁ z₂).trans (by have := norm_nonneg (z₁ - z₂); nlinarith)) hi0 hi1 hdisj
    with ⟨hcontK, hsymK, ⟨c, hdecK⟩, hregK, hidempK, hrep0, hrep1⟩
  have hint0 : ∫ z in cube 1 1 1, |e0Err4 z| ∂μ1 = 1 / 8 := by
    simp_rw [show ∀ z, |e0Err4 z| = (18 * trap 0 (1 / 12) (z.1 0)) * trap 0 (1 / 12) z.2 from
      fun z ↦ abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) (le_max_left 0 _))
        (le_max_left 0 _))]
    rw [integral_prod_1d_cube 1 1 (u := fun t ↦ 18 * trap 0 (1 / 12) t) (v := trap 0 (1 / 12)),
      integral_const_mul, setIntegral_boxTime_eq_integral fun t ht ↦
        trap_eq_zero_of_le_abs (by norm_num) (by linarith),
      trap_integral (by norm_num) (by norm_num)]; norm_num
  have hint1 : ∫ z in cube 1 1 1, |e1Err4 z| ∂μ1 = 1 / 4 := by
    simp_rw [show ∀ z, |e1Err4 z| = (9 * trap 0 (1 / 6) (z.1 0 - 1 / 4)) * trap 0 (1 / 6) z.2
      from fun z ↦ abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) (le_max_left 0 _))
        (le_max_left 0 _))]
    rw [integral_prod_1d_cube 1 1 (u := fun t ↦ 9 * trap 0 (1 / 6) (t - 1 / 4))
        (v := trap 0 (1 / 6)), integral_const_mul, setIntegral_boxTime_eq_integral
        (f := fun t ↦ trap 0 (1 / 6) (t - 1 / 4)) fun t ht ↦ trap_eq_zero_of_le_abs (by norm_num)
          (by have := abs_sub_abs_le_abs_sub t (1 / 4); rw [abs_of_pos (by norm_num : (0 : ℝ) <
            1 / 4)] at this; linarith),
      setIntegral_boxTime_eq_integral (f := trap 0 (1 / 6)) fun t ht ↦
        trap_eq_zero_of_le_abs (by norm_num) (by linarith),
      integral_sub_right_eq_self (trap 0 (1 / 6)), trap_integral (by norm_num) (by norm_num)]
    norm_num
  have htop_le : mixedCubeNorm 1 1 1 (e0Err4 - e1Err4) ∞ ∞ ≤ 18 := by
    rw [mixedCubeNorm_def, mixedLpNorm_def,
      eMixedLpNorm_eq_eLpNorm_prod (hc0.sub hc1).aestronglyMeasurable ∞]
    refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top ((eLpNorm_le_of_ae_bound
      (hc0.sub hc1).aestronglyMeasurable (Eventually.of_forall fun z ↦ by
        rw [Real.norm_eq_abs]; change |e0Err4 z - e1Err4 z| ≤ 18
        by_cases h0 : e0Err4 z = 0
        · rw [h0, zero_sub, abs_neg]; exact hb1 z
        · rw [(mul_eq_zero.mp (hdisj z)).resolve_left h0, sub_zero]; exact hb0 z)).trans_eq
      (by simp))).trans_eq (ENNReal.toReal_ofReal (by norm_num))
  have he0_0 : e0Err4 0 = 18 := by
    dsimp only [e0Err4]; simp only [Prod.fst_zero, Prod.snd_zero, Pi.zero_apply]
    rw [trap_zero le_rfl (by norm_num)]; norm_num
  have hz0_mem : (0 : (Fin 1 → ℝ) × ℝ) ∈ cube 1 1 1 := by
    rw [mem_cube_iff, mem_boxSpace_iff, mem_boxTime_iff, Set.mem_Icc]
    exact ⟨fun _ ↦ by simp; norm_num, by simp; norm_num⟩
  refine ⟨K, e0Err4, e1Err4, 0, c, 6, 6, hcontK, hsymK, hdecK, hregK, hidempK, hrep0, hrep1,
    by rw [funNorm_two_eq_sqrt_integral hc0 (integrable_sq_of_closedBall hc0 hs0), hi0,
      Real.sqrt_one],
    by rw [funNorm_two_eq_sqrt_integral hc1 (integrable_sq_of_closedBall hc1 hs1), hi1,
      Real.sqrt_one], hz0_mem, ?_⟩
  change mixedCubeNorm 1 1 1 (e0Err4 - e1Err4) ∞ ∞ < |(|e0Err4 0| - |e1Err4 0|) -
    ((1 : ℝ) ^ 1 * 1)⁻¹ * ∫ z in cube 1 1 1, (|e0Err4 z| - |e1Err4 z|) ∂μ1|
  rw [integral_sub ((hc0.abs).continuousOn.integrableOn_compact (isCompact_cube 1 1 1))
    ((hc1.abs).continuousOn.integrableOn_compact (isCompact_cube 1 1 1)), hint0, hint1,
    (mul_eq_zero.mp (hdisj 0)).resolve_left (by rw [he0_0]; norm_num), he0_0]
  norm_num at htop_le ⊢; linarith

end Erratum4

section Erratum6

private noncomputable abbrev uErr6 (z : (Fin 1 → ℝ) × ℝ) : ℝ :=
  6 * trap 0 (1 / 4) (z.1 0) * trap 0 (1 / 4) z.2
private noncomputable abbrev vErr6 (z : (Fin 1 → ℝ) × ℝ) : ℝ :=
  6 * trap 0 (1 / 4) (z.1 0 - 2) * trap 0 (1 / 4) z.2

/-- Genuine-carrier counterexample for every `0 < δ < 1` at `n = 1, p = q = 2, R = S = 1`: a
continuous compactly supported rank-2 orthonormal kernel `K` satisfying all standing assumptions
yields distinct `fPos, fNeg ∈ concentratedSet 1 K 2 2 1 1 δ` agreeing identically on `C_{1,1}`
with `‖fPos - fNeg‖_{2,2} = 2δ > 0`, incurring reconstruction error at least `δ` for any
reconstruction map depending only on `f|_{C_{1,1}}`. -/
theorem erratum_theorem4_6_nonuniqueness_counterexample :
    ∃ (K : ((Fin 1 → ℝ) × ℝ) → ((Fin 1 → ℝ) × ℝ) → ℝ) (c α β : ℝ),
      Continuous (Function.uncurry K) ∧ IsSymmetricKernel 1 K ∧ HasKernelDecay 1 K 2 2 c α β ∧
      IsRegularKernel 1 K ∧ IsIdempotentKernel 1 K 2 2 ∧
      ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ fPos fNeg : (Fin 1 → ℝ) × ℝ → ℝ,
        fPos ∈ concentratedSet 1 K 2 2 1 1 δ ∧ fNeg ∈ concentratedSet 1 K 2 2 1 1 δ ∧
        fPos ≠ fNeg ∧ (∀ z ∈ cube 1 1 1, fPos z = fNeg z) ∧ 0 < mixedFunNorm 1 (fPos - fNeg) 2 2 ∧
        ∀ (Rec : ({z : (Fin 1 → ℝ) × ℝ // z ∈ cube 1 1 1} → ℝ) → ℕ → (Fin 1 → ℝ) × ℝ → ℝ) (r : ℕ),
          Rec (fun z ↦ fPos z.1) r = Rec (fun z ↦ fNeg z.1) r ∧
          (MemMixedFun 1 (Rec (fun z ↦ fPos z.1) r) 2 2 →
            δ ≤ max (mixedFunNorm 1 (Rec (fun z ↦ fPos z.1) r - fPos) 2 2)
              (mixedFunNorm 1 (Rec (fun z ↦ fNeg z.1) r - fNeg) 2 2)) := by
  let K := rankMKernel ![uErr6, vErr6]
  rcases trap0_prod_props (c := 6) (b := 1 / 4) (x₀ := 0) (M := 3) (by norm_num) (by norm_num)
    (by norm_num) with ⟨hcu, hsu, hbu, hlu, hiu'⟩
  simp only [sub_zero] at hcu hsu hbu hlu hiu'
  rcases trap0_prod_props (c := 6) (b := 1 / 4) (x₀ := 2) (M := 3) (by norm_num) (by norm_num)
    (by norm_num) with ⟨hcv, hsv, hbv, hlv, hiv'⟩
  have hiu : ∫ w, (uErr6 w) ^ 2 ∂μ1 = 1 := hiu'.trans (by norm_num)
  have hiv : ∫ w, (vErr6 w) ^ 2 ∂μ1 = 1 := hiv'.trans (by norm_num)
  have hdisj : ∀ w, uErr6 w * vErr6 w = 0 := fun w ↦ by
    dsimp only [uErr6, vErr6]; by_cases hw : |w.1 0| < 1 / 4
    · have h := abs_sub_abs_le_abs_sub 2 (w.1 0)
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_sub_comm] at h
      rw [trap_eq_zero_of_le_abs (by norm_num) (by linarith : 1 / 4 ≤ |w.1 0 - 2|)]; ring
    · rw [trap_eq_zero_of_le_abs (by norm_num) (not_lt.mp hw)]; ring
  rcases rank2_disjoint_props hcu hcv (M := 3) (B := 6) (L := 48) (by norm_num) (by norm_num)
    (by norm_num) hsu hsv hbu hbv (fun z₁ z₂ ↦ (hlu z₁ z₂).trans_eq (by norm_num))
    (fun z₁ z₂ ↦ (hlv z₁ z₂).trans_eq (by norm_num)) hiu hiv hdisj
    with ⟨hcontK, hsymK, ⟨c, hdecK⟩, hregK, hidempK, hrepu, hrepv⟩
  have hv_cube : ∀ z ∈ cube 1 1 1, vErr6 z = 0 := fun z hz ↦ by
    rw [mem_cube_iff, mem_boxSpace_iff] at hz; have hx := hz.1 0; rw [Set.mem_Icc] at hx
    dsimp only [vErr6]
    rw [trap_eq_zero_of_le_abs (by norm_num) (by rw [abs_of_nonpos (by linarith)]; linarith)]
    ring
  have hucube : mixedCubeNorm 1 1 1 uErr6 2 2 = 1 := by
    have h1 : ∫ t in boxTime 1, (6 * trap 0 (1 / 4) t) ^ 2 = 6 := by
      rw [setIntegral_boxTime_eq_integral fun t ht ↦ by
          rw [trap_eq_zero_of_le_abs (by norm_num) (by linarith)]; norm_num,
        show (fun t : ℝ ↦ (6 * trap 0 (1 / 4) t) ^ 2) = fun t ↦ 36 * (trap 0 (1 / 4) t) ^ 2 from
          funext fun t ↦ by ring,
        integral_const_mul, trap_sq_integral (by norm_num) (by norm_num)]; norm_num
    have h2 : ∫ t in boxTime 1, (trap 0 (1 / 4) t) ^ 2 = 1 / 6 := by
      rw [setIntegral_boxTime_eq_integral fun t ht ↦ by
          rw [trap_eq_zero_of_le_abs (by norm_num) (by linarith)]; norm_num,
        trap_sq_integral (by norm_num) (by norm_num)]; norm_num
    rw [prod1D_cubeNorm_two 1 1 ((trap_continuous 0 (1 / 4)).const_mul 6)
        (trap_continuous 0 (1 / 4)) (((trap_sq_integrable (a := 0) (b := 1 / 4)
          (by norm_num)).const_mul 36).congr (Eventually.of_forall fun t ↦ by ring))
        (trap_sq_integrable (a := 0) (b := 1 / 4) (by norm_num)), h1, h2,
      ← Real.sqrt_mul (by norm_num)]; norm_num
  refine ⟨K, c, 6, 6, hcontK, hsymK, hdecK, hregK, hidempK, fun δ hδ0 hδ1 ↦ ?_⟩
  let fPos := uErr6 + δ • vErr6; let fNeg := uErr6 - δ • vErr6
  have hconc : ∀ s : ℝ, |s| = δ → uErr6 + s • vErr6 ∈ concentratedSet 1 K 2 2 1 1 δ := by
    intro s hs
    have hmem_rep : uErr6 + s • vErr6 ∈ reproducingSubspace 1 K 2 2 := by
      refine (mem_reproducingSubspace_iff ..).mpr ⟨((memMixedFun_iff ..).mp hrepu.1).add
        (by norm_num) (by norm_num) (((memMixedFun_iff ..).mp hrepv.1).const_smul s), fun z ↦ ?_⟩
      have hK_int : ∀ u : (Fin 1 → ℝ) × ℝ → ℝ, (∀ w, 3 < ‖w‖ → u w = 0) → Continuous u →
          Integrable (fun w ↦ K z w * u w) μ1 := fun u hsu' hcu' ↦ compact_closedBall_integrable
        (M := 3) ((hcontK.comp (continuous_const.prodMk continuous_id)).mul hcu') fun w hw ↦ by
        simp [hsu' w hw]
      rw [integralOp_def, show (fun w ↦ K z w * (uErr6 + s • vErr6) w) = fun w ↦ K z w * uErr6 w +
          s * (K z w * vErr6 w) from funext fun w ↦ by
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring,
        integral_add (hK_int uErr6 hsu hcu) ((hK_int vErr6 hsv hcv).const_mul s),
        integral_const_mul, ← integralOp_def, ← integralOp_def, hrepu.2 z, hrepv.2 z]; rfl
    have hint_f : ∫ w, (uErr6 w + s * vErr6 w) ^ 2 ∂μ1 = 1 + δ ^ 2 := by
      rw [show (fun w ↦ (uErr6 w + s * vErr6 w) ^ 2) = fun w ↦ (uErr6 w) ^ 2 + s ^ 2 *
          (vErr6 w) ^ 2 from funext fun w ↦ by have := hdisj w; linear_combination 2 * s * this,
        integral_add (integrable_sq_of_closedBall hcu hsu)
          ((integrable_sq_of_closedBall hcv hsv).const_mul _), integral_const_mul, hiu, hiv,
        show s ^ 2 = δ ^ 2 by rw [← sq_abs, hs]]; ring
    have hc_f : Continuous (uErr6 + s • vErr6) := hcu.add (hcv.const_smul s)
    have hnorm_f : mixedFunNorm 1 (uErr6 + s • vErr6) 2 2 = Real.sqrt (1 + δ ^ 2) := by
      rw [funNorm_two_eq_sqrt_integral hc_f (integrable_sq_of_closedBall (M := 3) hc_f
        fun z hz ↦ by simp [hsu z hz, hsv z hz])]; exact congrArg Real.sqrt hint_f
    have hcube_f : mixedCubeNorm 1 1 1 (uErr6 + s • vErr6) 2 2 = 1 := by
      have hae : (uErr6 + s • vErr6) =ᵐ[(volume.restrict (boxSpace 1 1)).prod
          (volume.restrict (boxTime 1))] uErr6 := by
        rw [Measure.prod_restrict, ← cube_def]
        exact ae_restrict_of_forall_mem (measurableSet_cube 1 1 1) fun z hz ↦ by
          simp [hv_cube z hz]
      rw [mixedCubeNorm_def, mixedLpNorm_congr_ae hae, ← mixedCubeNorm_def, hucube]
    refine (mem_concentratedSet_iff ..).mpr ⟨hmem_rep, ?_⟩; rw [hnorm_f, hcube_f]
    have h1d : (1 - δ) ^ 2 * (1 + δ ^ 2) ≤ 1 := by
      nlinarith [sq_nonneg δ, mul_pos hδ0 (sub_pos.mpr hδ1),
        mul_pos (sq_pos_of_pos hδ0) (sub_pos.mpr (by linarith : δ < 2))]
    have hmul_sq : (1 - δ) * Real.sqrt (1 + δ ^ 2) = Real.sqrt ((1 - δ) ^ 2 * (1 + δ ^ 2)) := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
    exact hmul_sq.trans_le ((Real.sqrt_le_sqrt h1d).trans_eq Real.sqrt_one)
  have hf_sub : fPos - fNeg = (2 * δ) • vErr6 := by ext z; dsimp [fPos, fNeg]; ring
  have hfn_sub : mixedFunNorm 1 (fPos - fNeg) 2 2 = 2 * δ := by
    rw [hf_sub, mixedFunNorm_smul_eq _ hcv 2 2, abs_of_pos (by linarith),
      funNorm_two_eq_sqrt_integral hcv (integrable_sq_of_closedBall hcv hsv), hiv]; norm_num
  have hne : fPos ≠ fNeg := fun h ↦ by
    have h2 : (fPos - fNeg) (fun _ ↦ 2, 0) = 0 := by simp [h]
    rw [hf_sub] at h2; dsimp only [Pi.smul_apply, smul_eq_mul, vErr6] at h2
    rw [show (2 : ℝ) - 2 = 0 by ring, trap_zero le_rfl (by norm_num)] at h2; linarith
  have hagree : ∀ z ∈ cube 1 1 1, fPos z = fNeg z := fun z hz ↦ by
    dsimp [fPos, fNeg]; simp [hv_cube z hz]
  have hNeg : fNeg ∈ concentratedSet 1 K 2 2 1 1 δ := by
    simpa [fNeg, sub_eq_add_neg, neg_smul] using hconc (-δ) (by rw [abs_neg, abs_of_pos hδ0])
  refine ⟨fPos, fNeg, hconc δ (abs_of_pos hδ0), hNeg, hne, hagree, by linarith, fun Rec r ↦ ?_⟩
  have hrec : Rec (fun z ↦ fPos z.1) r = Rec (fun z ↦ fNeg z.1) r := by
    congr 1; ext ⟨z, hz⟩; exact hagree z hz
  refine ⟨hrec, fun hg ↦ ?_⟩; set g := Rec (fun z ↦ fPos z.1) r
  have htri := mixedLpNorm_add_le
    (μ := (volume : Measure (Fin 1 → ℝ))) (ν := (volume : Measure ℝ)) (by norm_num) (by norm_num)
    (((memMixedFun_iff ..).mp (hconc δ (abs_of_pos hδ0)).1.1).sub (by norm_num) (by norm_num)
      ((memMixedFun_iff ..).mp hg)) (((memMixedFun_iff ..).mp hg).sub (by norm_num) (by norm_num)
      ((memMixedFun_iff ..).mp hNeg.1.1))
  rw [show (fPos - g) + (g - fNeg) = fPos - fNeg by abel, ← mixedFunNorm_def, hfn_sub,
    show fPos - g = -(g - fPos) by abel, mixedLpNorm_neg, ← mixedFunNorm_def,
    ← mixedFunNorm_def] at htri
  rcases le_total (mixedFunNorm 1 (g - fPos) 2 2) (mixedFunNorm 1 (g - fNeg) 2 2) with h | h
  · rw [← hrec]; exact le_max_of_le_right (by linarith)
  · exact le_max_of_le_left (by linarith)

end Erratum6

section Erratum8

open ProbabilityTheory

/-- Genuine-carrier counterexample showing that Theorem 4.5 (`Random.tex:507-518`) fails when
`R < 1` or `S < 1` (`R = S = 1/2`, `n = 1`, `p = q = 1`, `δ = 1/2`, `μ = 1/2`): a continuous
compactly supported rank-1 orthonormal kernel `K` supported on `C_{1/2, 1/2}` satisfies all
standing assumptions, yet for every `G > 0, C₂ > 0, k > 0` there exist `l = 1`, `m ≥ 1` and
i.i.d. uniform samples on `C_{1/2, 1/2}` for which the upper sampling bound fails with probability
arbitrarily close to `1`, violating the `1 - 3 a exp(-b ...)` lower bound. -/
theorem erratum_theorem4_5_small_cube_counterexample :
    ∃ (K : ((Fin 1 → ℝ) × ℝ) → ((Fin 1 → ℝ) × ℝ) → ℝ) (c α β : ℝ),
      Continuous (Function.uncurry K) ∧ IsSymmetricKernel 1 K ∧ HasKernelDecay 1 K 1 1 c α β ∧
      IsRegularKernel 1 K ∧ IsIdempotentKernel 1 K 1 1 ∧
      ∀ {G C₂ k : ℝ}, 0 < G → 0 < C₂ → 0 < k →
        ∃ (l m : ℕ) (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
          (W : Fin l × Fin m → Ω → (Fin 1 → ℝ) × ℝ),
          0 < l ∧ 0 < m ∧ iIndepFun W P ∧
          (∀ idx, pdf.IsUniform (W idx) (cube 1 (1 / 2) (1 / 2)) P
            ((volume : Measure (Fin 1 → ℝ)).prod volume)) ∧
          let D : ℝ := sSup ((fun z ↦ mixedFunNorm 1 (K z) (conjExp 1) (conjExp 1)) ''
            cube 1 (1 / 2) (1 / 2)) / (1 - (1 / 2 : ℝ))
          let a : ℝ := Real.exp (G * (1 / 2 + 1 / 2 : ℝ) ^ (1 ^ 2 + 1))
          let b : ℝ := min (Real.sqrt 2 * C₂) (3 / (4 * k))
          P.real {ω | ∀ f ∈ concentratedSet 1 K 1 1 (1 / 2) (1 / 2) (1 / 2),
            ((l : ℝ) ^ (1 / (1 : ℝ≥0∞).toReal) * (m : ℝ) ^ (1 / (1 : ℝ≥0∞).toReal) *
              (1 - (1 / 2 : ℝ)) ^ ((1 : ℝ≥0∞).toReal * (1 : ℝ≥0∞).toReal) *
              D ^ (1 - (1 : ℝ≥0∞).toReal * (1 : ℝ≥0∞).toReal) /
              ((1 / 2 : ℝ) ^ ((1 : ℝ) * (1 : ℝ≥0∞).toReal) * (1 / 2 : ℝ) ^ (1 : ℝ≥0∞).toReal) *
              (1 - (1 / 2 : ℝ)) * mixedFunNorm 1 f 1 1 ≤
              mixedSeqNorm (fun idx : Fin l × Fin m ↦ f (W idx ω)) 1 1) ∧
            (mixedSeqNorm (fun idx : Fin l × Fin m ↦ f (W idx ω)) 1 1 ≤
              (l * m : ℝ) * (1 + (1 / 2 : ℝ) * D ^ (1 - (1 : ℝ≥0∞).toReal * (1 : ℝ≥0∞).toReal)) *
                mixedFunNorm 1 f 1 1)} <
          1 - 3 * a * Real.exp
            (-b * ((1 / 2 : ℝ) ^ 2 * (l * m : ℝ) *
              (1 - (1 / 2 : ℝ)) ^ (2 * ((1 : ℝ≥0∞).toReal * (1 : ℝ≥0∞).toReal)) *
              D ^ (2 * (1 - (1 : ℝ≥0∞).toReal * (1 : ℝ≥0∞).toReal)) /
              (12 * (1 / 2 : ℝ) ^ (2 * (1 : ℝ) * (1 : ℝ≥0∞).toReal) *
                (1 / 2 : ℝ) ^ (2 * (1 : ℝ≥0∞).toReal) +
                D ^ (1 - (1 : ℝ≥0∞).toReal * (1 : ℝ≥0∞).toReal) *
                  (1 / 2 : ℝ) ^ ((1 : ℝ) * (1 : ℝ≥0∞).toReal) *
                  (1 / 2 : ℝ) ^ (1 : ℝ≥0∞).toReal))) := by
  let u1d : ℝ → ℝ := fun t ↦ Real.sqrt 6 * trap 0 (1 / 4) t
  have hu_props := scaled_trap_props (c := Real.sqrt 6) (a := 0) (b := 1 / 4) (M := 1 / 4)
    (Real.sqrt_nonneg _) le_rfl (by norm_num) le_rfl
  obtain ⟨hcu, hsu, hbu, hlu, hiu1, hiu2, hi_u, hi2_u, hnn_u⟩ := hu_props
  have hiu2_eq : ∫ t : ℝ, (u1d t) ^ 2 = 1 := by
    refine hiu2.trans ?_
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  have hiu1_eq : ∫ t : ℝ, u1d t = Real.sqrt 6 / 4 := by
    refine hiu1.trans ?_
    ring
  have hrank := rank1_prod1D_props hcu hcu (M := 1 / 4) (Bu := Real.sqrt 6) (Bv := Real.sqrt 6)
    (Lu := Real.sqrt 6 / (1 / 4 - 0)) (Lv := Real.sqrt 6 / (1 / 4 - 0)) (by norm_num)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (by positivity) (by positivity) hsu hsu hbu hbu
    hlu hlu hiu2_eq hiu2_eq (p := 1) (q := 1) le_rfl le_rfl
  rcases hrank with ⟨hcontK, hsymK, ⟨c, hdecK⟩, hregK, hidempK, hrep_psi, hc_psi, hs_psi, _⟩
  let psi : (Fin 1 → ℝ) × ℝ → ℝ := fun z ↦ u1d (z.1 0) * u1d z.2
  let K : ((Fin 1 → ℝ) × ℝ) → ((Fin 1 → ℝ) × ℝ) → ℝ := fun z w ↦ psi z * psi w
  refine ⟨K, c, 6, 6, hcontK, hsymK, hdecK, hregK, hidempK, ?_⟩
  let f : (Fin 1 → ℝ) × ℝ → ℝ := (8 / 3 : ℝ) • psi
  have hf_cont : Continuous f := hc_psi.const_mul (8 / 3 : ℝ)
  have hf_nonneg : ∀ z, 0 ≤ f z := fun z ↦
    mul_nonneg (by norm_num) (mul_nonneg (hnn_u _) (hnn_u _))
  have hf_le16 : ∀ z, f z ≤ 16 := fun z ↦ by
    have h1 := hbu (z.1 0)
    have h2 := hbu z.2
    rw [abs_of_nonneg (hnn_u _)] at h1 h2
    have hpsi_le : psi z ≤ 6 := by
      dsimp only [psi]
      calc u1d (z.1 0) * u1d z.2
          ≤ Real.sqrt 6 * Real.sqrt 6 := mul_le_mul h1 h2 (hnn_u _) (Real.sqrt_nonneg _)
        _ = 6 := Real.mul_self_sqrt (by norm_num)
    have : f z = (8 / 3 : ℝ) * psi z := rfl
    linarith
  have hf_supp : ∀ z, z ∉ cube 1 (1 / 2) (1 / 2) → f z = 0 := fun z hz ↦ by
    have hlt : 1 / 4 < ‖z‖ := by
      by_contra hle
      push Not at hle
      apply hz
      rw [cube_eq_closedBall_of_eq 1 (by norm_num), Metric.mem_closedBall, dist_zero_right]
      linarith
    have hpsi0 : psi z = 0 := hs_psi z hlt
    simp [f, hpsi0]
  have hf_rep : f ∈ reproducingSubspace 1 K 1 1 := by
    refine (mem_reproducingSubspace_iff ..).2 ⟨((memMixedFun_iff ..).1 hrep_psi.1).const_smul _,
      fun z ↦ ?_⟩
    change integralOp 1 K ((8 / 3 : ℝ) • psi) z = ((8 / 3 : ℝ) • psi) z
    rw [integralOp_def, show (fun w ↦ K z w * ((8 / 3 : ℝ) • psi) w) =
        fun w ↦ (8 / 3 : ℝ) * (K z w * psi w) from funext fun w ↦ by
          simp only [Pi.smul_apply, smul_eq_mul]; ring,
      integral_const_mul, ← integralOp_def, hrep_psi.2 z]
    rfl
  have hpsi_norm1 : mixedFunNorm 1 psi 1 1 = 3 / 8 := by
    rw [eMixedFunNorm_prod_1d hi_u.aestronglyMeasurable hi_u.aestronglyMeasurable 1 1,
      eLpNorm_one_eq_of_nonneg hi_u hnn_u, hiu1_eq,
      ← ENNReal.ofReal_mul (by positivity), ENNReal.toReal_ofReal (by positivity),
      show Real.sqrt 6 / 4 * (Real.sqrt 6 / 4) = (Real.sqrt 6 * Real.sqrt 6) / 16 by ring,
      Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hf_norm1 : mixedFunNorm 1 f 1 1 = 1 := by
    rw [mixedFunNorm_smul_eq (8 / 3 : ℝ) hc_psi 1 1, abs_of_nonneg (by norm_num), hpsi_norm1]
    norm_num
  have hf_cube_norm : mixedCubeNorm 1 (1 / 2) (1 / 2) f 1 1 = 1 := by
    have hnorm_eq : mixedCubeNorm 1 (1 / 2) (1 / 2) f 1 1 = mixedFunNorm 1 f 1 1 := by
      have hind : (cube 1 (1 / 2) (1 / 2)).indicator f = f := by
        ext z
        by_cases hz : z ∈ cube 1 (1 / 2) (1 / 2)
        · rw [Set.indicator_of_mem hz]
        · rw [Set.indicator_of_notMem hz, hf_supp z hz]
      rw [← mixedFunNormOn_cube_eq, mixedFunNormOn_def, hind, ← mixedFunNorm_def]
    exact hnorm_eq.trans hf_norm1
  have hf_conc : f ∈ concentratedSet 1 K 1 1 (1 / 2) (1 / 2) (1 / 2) :=
    (mem_concentratedSet_iff ..).2 ⟨hf_rep, by rw [hf_norm1, hf_cube_norm]; norm_num⟩
  have hf_int : Integrable f μ1 :=
    compact_closedBall_integrable (M := 1 / 4) hf_cont fun z hz ↦ by
      have : z ∉ cube 1 (1 / 2) (1 / 2) := fun hmem ↦ by
        rw [cube_eq_closedBall_of_eq 1 (by norm_num), Metric.mem_closedBall,
          dist_zero_right] at hmem
        linarith
      exact hf_supp z this
  have hf_int_cube : ∫ z in cube 1 (1 / 2) (1 / 2), f z ∂μ1 = 1 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hf_supp]
    have h1 : ∫ z, psi z ∂μ1 = 3 / 8 := by
      rw [integral_prod_1d, hiu1_eq,
        show Real.sqrt 6 / 4 * (Real.sqrt 6 / 4) = (Real.sqrt 6 * Real.sqrt 6) / 16 by ring,
        Real.mul_self_sqrt (by norm_num)]
      norm_num
    change ∫ z, (8 / 3 : ℝ) * psi z ∂μ1 = 1
    rw [integral_const_mul, h1]
    norm_num
  intro G C₂ k hG hC₂ hk1
  set a : ℝ := Real.exp (G * (1 / 2 + 1 / 2 : ℝ) ^ (1 ^ 2 + 1))
  set b : ℝ := min (Real.sqrt 2 * C₂) (3 / (4 * k))
  have hb_pos : 0 < b := lt_min (by positivity) (by positivity)
  set r : ℝ := b * ((1 / 2 : ℝ) ^ 2 * (1 - (1 / 2 : ℝ)) ^ 2 /
    (12 * (1 / 2 : ℝ) ^ 4 + (1 / 2 : ℝ) ^ 2))
  have hr_pos : 0 < r := by positivity
  have ht1 : Tendsto (fun m : ℕ ↦ (256 : ℝ) / (25 * (m : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 25))
  have ht2 : Tendsto (fun m : ℕ ↦ 3 * a * Real.exp (-r * (m : ℝ))) atTop (𝓝 0) := by
    have hneg : Tendsto (fun m : ℕ ↦ Real.exp (-r * (m : ℝ))) atTop (𝓝 0) := by
      have harg : Tendsto (fun m : ℕ ↦ -(r * (m : ℝ))) atTop atBot :=
        tendsto_neg_atTop_atBot.comp
          (tendsto_natCast_atTop_atTop.const_mul_atTop hr_pos)
      exact (Real.tendsto_exp_atBot.comp harg).congr fun m ↦ by simp [neg_mul]
    simpa using hneg.const_mul (3 * a)
  have ht_sum : Tendsto (fun m : ℕ ↦ (256 : ℝ) / (25 * (m : ℝ)) + 3 * a * Real.exp (-r * (m : ℝ)))
      atTop (𝓝 (0 + 0)) := ht1.add ht2
  rw [zero_add] at ht_sum
  obtain ⟨m, hm_lt, hm1⟩ := ((ht_sum.eventually (gt_mem_nhds zero_lt_one)).and
    (eventually_ge_atTop (1 : ℕ))).exists
  let μC : Measure ((Fin 1 → ℝ) × ℝ) := μ1[|cube 1 (1 / 2) (1 / 2)]
  let P : Measure (Fin 1 × Fin m → (Fin 1 → ℝ) × ℝ) := Measure.pi (fun _ ↦ μC)
  let W : Fin 1 × Fin m → (Fin 1 × Fin m → (Fin 1 → ℝ) × ℝ) → (Fin 1 → ℝ) × ℝ := fun idx ω ↦ ω idx
  have hvol_eq : μ1 (cube 1 (1 / 2) (1 / 2)) = ENNReal.ofReal (1 / 4) := by
    rw [volume_cube (by norm_num)]; norm_num
  have hvol_ne0 : μ1 (cube 1 (1 / 2) (1 / 2)) ≠ 0 := by rw [hvol_eq]; norm_num
  have hvol_net : μ1 (cube 1 (1 / 2) (1 / 2)) ≠ ∞ := by rw [hvol_eq]; exact ENNReal.ofReal_ne_top
  have hprob_μC : IsProbabilityMeasure μC :=
    ProbabilityTheory.cond_isProbabilityMeasure_of_finite hvol_ne0 hvol_net
  have hW_indep : iIndepFun W P :=
    ProbabilityTheory.iIndepFun_pi (fun _ ↦ measurable_id.aemeasurable)
  have hW_unif : ∀ idx, pdf.IsUniform (W idx) (cube 1 (1 / 2) (1 / 2)) P μ1 := fun idx ↦ by
    change ProbabilityTheory.HasLaw (Function.eval idx) (μ1[|cube 1 (1 / 2) (1 / 2)]) P
    exact ⟨(measurable_pi_apply idx).aemeasurable, (measurePreserving_eval (fun _ ↦ μC) idx).map_eq⟩
  refine ⟨1, m, (Fin 1 × Fin m → (Fin 1 → ℝ) × ℝ), inferInstance, P, W, one_pos,
    lt_of_lt_of_le Nat.zero_lt_one hm1, hW_indep, hW_unif, ?_⟩
  dsimp only
  simp only [ENNReal.toReal_one, Nat.cast_one, one_mul, div_one, sub_self, Real.rpow_zero,
    Real.rpow_one, mul_one]
  rw [show (2 : ℝ) * 0 = 0 by ring, Real.rpow_zero, mul_one]
  simp only [Real.rpow_two]
  let X : Fin m → (Fin 1 × Fin m → (Fin 1 → ℝ) × ℝ) → ℝ := fun j ω ↦ f (W (0, j) ω)
  have hX_meas (j : Fin m) : Measurable (X j) :=
    hf_cont.measurable.comp (measurable_pi_apply (0, j))
  have hX_bd (j : Fin m) (ω) : X j ω ∈ Set.Icc (0 : ℝ) 16 := ⟨hf_nonneg _, hf_le16 _⟩
  have hX_memLp (j : Fin m) : MemLp (X j) 2 P :=
    MemLp.of_bound (hX_meas j).aestronglyMeasurable 16 (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hf_nonneg _)]; exact hf_le16 _)
  have hX_mean (j : Fin m) : P[X j] = 4 := by
    have hmp : MeasurePreserving (W (0, j)) P μC := measurePreserving_eval (fun _ ↦ μC) (0, j)
    change ∫ ω, f (W (0, j) ω) ∂P = 4
    rw [← integral_map (measurable_pi_apply (0, j)).aemeasurable hf_cont.aestronglyMeasurable,
      hmp.map_eq]
    change ∫ z, f z ∂((μ1 (cube 1 (1 / 2) (1 / 2)))⁻¹ • μ1.restrict (cube 1 (1 / 2) (1 / 2))) = 4
    rw [integral_smul_measure, smul_eq_mul, hvol_eq, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal (by norm_num), hf_int_cube]
    norm_num
  have hS_int (s : Finset (Fin m)) : Integrable (fun ω ↦ ∑ j ∈ s, X j ω) P := by
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact ((hX_memLp a).integrable one_le_two).add ih
  have hS_sum (s : Finset (Fin m)) : P[fun ω ↦ ∑ j ∈ s, X j ω] = (s.card : ℝ) * 4 := by
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
      rw [integral_add ((hX_memLp a).integrable one_le_two) (hS_int s), hX_mean a, ih]
      ring
  have hS_mean : P[fun ω ↦ ∑ j : Fin m, X j ω] = 4 * (m : ℝ) := by
    simpa [Finset.card_univ, Fintype.card_fin, mul_comm] using hS_sum Finset.univ
  have hS_var : variance (fun ω ↦ ∑ j : Fin m, X j ω) P ≤ (m : ℝ) * 64 := by
    have hpi_ind : Set.Pairwise ↑(Finset.univ : Finset (Fin m)) fun j₁ j₂ ↦
        X j₁ ⟂ᵢ[P] X j₂ := by
      intro j₁ _ j₂ _ hne
      have hidx : ((0 : Fin 1), j₁) ≠ ((0 : Fin 1), j₂) := by simp [hne]
      exact (hW_indep.indepFun hidx).comp hf_cont.measurable hf_cont.measurable
    have hsum_var := IndepFun.variance_sum (s := Finset.univ) (X := X) (μ := P)
      (fun j _ ↦ hX_memLp j) hpi_ind
    have hfn_eq : (∑ j ∈ Finset.univ, X j) = fun ω ↦ ∑ j : Fin m, X j ω := by
      ext ω; simp
    rw [← hfn_eq, hsum_var]
    calc ∑ j : Fin m, variance (X j) P
        ≤ ∑ _j : Fin m, ((16 - 0) / 2 : ℝ) ^ 2 :=
          Finset.sum_le_sum fun j _ ↦
            variance_le_sq_of_bounded (Eventually.of_forall (hX_bd j)) (hX_meas j).aemeasurable
      _ = (m : ℝ) * 64 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          norm_num
  have hS_meas : Measurable (fun ω ↦ ∑ j : Fin m, X j ω) := by
    suffices ∀ s : Finset (Fin m), Measurable (fun ω ↦ ∑ j ∈ s, X j ω) from this _
    intro s
    induction s using Finset.induction with
    | empty => simp [measurable_const]
    | insert a s ha ih => simp only [Finset.sum_insert ha]; exact (hX_meas a).add ih
  have hS_memLp : MemLp (fun ω ↦ ∑ j : Fin m, X j ω) 2 P :=
    MemLp.of_bound hS_meas.aestronglyMeasurable ((16 : ℝ) * m) (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun j _ ↦ hf_nonneg _)]
      calc ∑ j : Fin m, X j ω ≤ ∑ _j : Fin m, (16 : ℝ) :=
            Finset.sum_le_sum fun j _ ↦ hf_le16 _
        _ = (16 : ℝ) * m := by simp [mul_comm])
  let Good : Set (Fin 1 × Fin m → (Fin 1 → ℝ) × ℝ) :=
    {ω | ∀ g ∈ concentratedSet 1 K 1 1 (1 / 2) (1 / 2) (1 / 2),
      ((m : ℝ) * (1 - 1 / 2) / (1 / 2 * (1 / 2)) * (1 - 1 / 2) * mixedFunNorm 1 g 1 1 ≤
        mixedSeqNorm (fun idx : Fin 1 × Fin m ↦ g (W idx ω)) 1 1) ∧
      (mixedSeqNorm (fun idx : Fin 1 × Fin m ↦ g (W idx ω)) 1 1 ≤
        (m : ℝ) * (1 + 1 / 2) * mixedFunNorm 1 g 1 1)}
  have hGood_sub : Good ⊆ {ω | (5 / 2 : ℝ) * (m : ℝ) ≤
      |(∑ j : Fin m, X j ω) - P[fun ω ↦ ∑ j : Fin m, X j ω]|} := by
    intro ω hω
    have hup := (hω f hf_conc).2
    rw [hf_norm1, mul_one] at hup
    have hseq : ∑ j : Fin m, X j ω ≤ mixedSeqNorm (fun idx : Fin 1 × Fin m ↦ f (W idx ω)) 1 1 := by
      have he : eMixedSeqNorm (fun idx : Fin 1 × Fin m ↦ f (W idx ω)) 1 1 =
          ∑ j : Fin m, ‖f (W (0, j) ω)‖ₑ := by
        rw [eMixedSeqNorm_eq_tsum _ one_ne_zero ENNReal.one_ne_top one_ne_zero ENNReal.one_ne_top]
        simp [ENNReal.toReal_one, ENNReal.rpow_one]
      rw [mixedSeqNorm_def, mixedLpNorm_def, ← eMixedSeqNorm_def, he,
        ENNReal.toReal_sum (fun j _ ↦ eNorm_ne_top)]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)]
      exact le_abs_self _
    have hle : ∑ j : Fin m, X j ω ≤ (3 / 2 : ℝ) * (m : ℝ) := hseq.trans (by linarith)
    dsimp only [Set.mem_ofPred_eq]
    rw [hS_mean]
    have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    rw [abs_of_nonpos (by linarith)]
    linarith
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 (lt_of_lt_of_le Nat.zero_lt_one hm1)
  have hcheb := meas_ge_le_variance_div_sq hS_memLp (c := (5 / 2 : ℝ) * (m : ℝ)) (by positivity)
  have hP_le : P.real Good ≤ (256 : ℝ) / (25 * (m : ℝ)) := by
    have h1 : P.real Good ≤
        P.real {ω | (5 / 2 : ℝ) * (m : ℝ) ≤
          |(∑ j : Fin m, X j ω) - P[fun ω ↦ ∑ j : Fin m, X j ω]|} :=
      measureReal_mono hGood_sub
    have h2 : P.real {ω | (5 / 2 : ℝ) * (m : ℝ) ≤
          |(∑ j : Fin m, X j ω) - P[fun ω ↦ ∑ j : Fin m, X j ω]|} ≤
        variance (fun ω ↦ ∑ j : Fin m, X j ω) P / ((5 / 2 : ℝ) * (m : ℝ)) ^ 2 := by
      rw [Measure.real_def]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb).trans_eq
        (ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _)))
    have h3 : variance (fun ω ↦ ∑ j : Fin m, X j ω) P / ((5 / 2 : ℝ) * (m : ℝ)) ^ 2 ≤
        ((m : ℝ) * 64) / ((5 / 2 : ℝ) * (m : ℝ)) ^ 2 :=
      div_le_div_of_nonneg_right hS_var (sq_nonneg _)
    have h4 : ((m : ℝ) * 64) / ((5 / 2 : ℝ) * (m : ℝ)) ^ 2 = (256 : ℝ) / (25 * (m : ℝ)) := by
      field_simp; ring
    exact h1.trans (h2.trans (h3.trans_eq h4))
  have hrhs_eq :
      -b * ((1 / 2 : ℝ) ^ 2 * (m : ℝ) * (1 - (1 / 2 : ℝ)) ^ 2 /
        (12 * (1 / 2 : ℝ) ^ 2 * (1 / 2 : ℝ) ^ 2 + (1 / 2 : ℝ) * (1 / 2 : ℝ))) =
      -r * (m : ℝ) := by
    dsimp only [r]
    ring
  rw [hrhs_eq]
  change P.real Good < 1 - 3 * a * Real.exp (-r * (m : ℝ))
  linarith

end Erratum8

end Papers.arxiv_2102_08632
