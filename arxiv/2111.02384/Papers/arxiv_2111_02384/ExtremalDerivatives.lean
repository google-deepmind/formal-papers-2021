module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Mateljević, N. Mutavdžić, "The Boundary
   Schwarz lemma for harmonic and pluriharmonic mappings and some generalisations",
   arXiv:2111.02384, https://arxiv.org/abs/2111.02384. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_02384.SphericalMeasure

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Boundary Derivatives of Harmonic and Hyperbolic Extremal Profiles (`arxiv-2111.02384`)

This module formalizes the boundary-continuous extensions, Lemma 4.3, Lemma 4.5, and the
two-dimensional formulas from Section 4 of M. Mateljević and N. Mutavdžić, *"The Boundary Schwarz
lemma for harmonic and pluriharmonic mappings and some generalisations"* (`arXiv:2111.02384v5`,
source `SchNM_MM_Malay.tex`):

1. Boundary-continuous extensions `harmonicExtremalUpperCl` and `hyperbolicExtremalUpperCl` on
   `[0, 1]`, reconciling the totalized `0 ^ ...` value at `r = 1` with the left limit `1`.
2. Lemma 4.3 (`SchNM_MM_Malay.tex:995-1015`): boundary continuity, left radial derivative
   `burgethConstant n (2 * c - 1)`, and positivity `0 < burgethConstant n a`.
3. Lemma 4.5 (`SchNM_MM_Malay.tex:1115-1128`): boundary continuity and vanishing radial
   derivative of `hyperbolicExtremalUpperCl n c` at `r = 1` for `3 ≤ n`.
4. Two-dimensional identifications `realSphericalCapAngle 2 ((a + 1) / 2) = π * (a + 1) / 2` and
   `burgethConstant 2 a = sMinus a`.

## Main declarations

* `Papers.«arxiv-2111.02384».harmonicExtremalUpperCl`,
  `Papers.«arxiv-2111.02384».hyperbolicExtremalUpperCl`: boundary-continuous extremal extensions.
* `Papers.«arxiv-2111.02384».tendsto_one_sub_harmonicExtremalUpper_div`,
  `Papers.«arxiv-2111.02384».hasDerivWithinAt_harmonicExtremalUpperCl_one`,
  `Papers.«arxiv-2111.02384».burgethConstant_pos`: Lemma 4.3 and positivity of `D_n(a)`.
* `Papers.«arxiv-2111.02384».tendsto_one_sub_hyperbolicExtremalUpper_div`,
  `Papers.«arxiv-2111.02384».hasDerivWithinAt_hyperbolicExtremalUpperCl_one`: Lemma 4.5.
* `Papers.«arxiv-2111.02384».realSphericalCapAngle_two`,
  `Papers.«arxiv-2111.02384».burgethConstant_two_eq_sMinus`: two-dimensional formulas.

## Source correspondence

* `SchNM_MM_Malay.tex:995-1015`: Lemma 4.3 (`dM_c^n/dr|_{r=1} = D_n(2c - 1)`).
* `SchNM_MM_Malay.tex:1115-1128`: Lemma 4.5 (`dM_c^n/dr|_{r=1} = 0` for `n > 2`, hyperbolic case).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2111_02384

open Filter MeasureTheory Set Real
open scoped Topology

/-! ### 1. Boundary-Continuous Extensions -/

section BoundaryExtensions

/-- Boundary-continuous extension of `harmonicExtremalUpper n c` to `r = 1` with value `1`. -/
def harmonicExtremalUpperCl (n : ℕ) (c r : ℝ) : ℝ :=
  if r < 1 then harmonicExtremalUpper n c r else 1

theorem harmonicExtremalUpperCl_def (n : ℕ) (c r : ℝ) :
    harmonicExtremalUpperCl n c r = if r < 1 then harmonicExtremalUpper n c r else 1 := by
  rfl

@[simp]
theorem harmonicExtremalUpperCl_of_lt {n : ℕ} {c r : ℝ} (hr : r < 1) :
    harmonicExtremalUpperCl n c r = harmonicExtremalUpper n c r := by
  simp [harmonicExtremalUpperCl, hr]

@[simp]
theorem harmonicExtremalUpperCl_one (n : ℕ) (c : ℝ) :
    harmonicExtremalUpperCl n c 1 = 1 := by
  simp [harmonicExtremalUpperCl]

theorem harmonicExtremalUpperCl_eqOn_Iio (n : ℕ) (c : ℝ) :
    EqOn (harmonicExtremalUpperCl n c) (harmonicExtremalUpper n c) (Iio 1) :=
  fun _ hr ↦ harmonicExtremalUpperCl_of_lt hr

theorem harmonicExtremalUpperCl_zero {n : ℕ} (hn : 2 ≤ n) {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) :
    harmonicExtremalUpperCl n c 0 = 2 * c - 1 := by
  rw [harmonicExtremalUpperCl_of_lt zero_lt_one, harmonicExtremalUpper_zero hn hc]

/-- Boundary-continuous extension of `hyperbolicExtremalUpper n c` to `r = 1` with value `1`. -/
def hyperbolicExtremalUpperCl (n : ℕ) (c r : ℝ) : ℝ :=
  if r < 1 then hyperbolicExtremalUpper n c r else 1

theorem hyperbolicExtremalUpperCl_def (n : ℕ) (c r : ℝ) :
    hyperbolicExtremalUpperCl n c r = if r < 1 then hyperbolicExtremalUpper n c r else 1 := by
  rfl

@[simp]
theorem hyperbolicExtremalUpperCl_of_lt {n : ℕ} {c r : ℝ} (hr : r < 1) :
    hyperbolicExtremalUpperCl n c r = hyperbolicExtremalUpper n c r := by
  simp [hyperbolicExtremalUpperCl, hr]

@[simp]
theorem hyperbolicExtremalUpperCl_one (n : ℕ) (c : ℝ) :
    hyperbolicExtremalUpperCl n c 1 = 1 := by
  simp [hyperbolicExtremalUpperCl]

theorem hyperbolicExtremalUpperCl_eqOn_Iio (n : ℕ) (c : ℝ) :
    EqOn (hyperbolicExtremalUpperCl n c) (hyperbolicExtremalUpper n c) (Iio 1) :=
  fun _ hr ↦ hyperbolicExtremalUpperCl_of_lt hr

theorem hyperbolicExtremalUpperCl_zero {n : ℕ} (hn : 2 ≤ n) {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) :
    hyperbolicExtremalUpperCl n c 0 = 2 * c - 1 := by
  rw [hyperbolicExtremalUpperCl_of_lt zero_lt_one, hyperbolicExtremalUpper_zero hn hc]

/-- In dimension `n = 2`, the hyperbolic and harmonic extremal upper profiles coincide. -/
theorem hyperbolicExtremalUpper_two_eq_harmonicExtremalUpper (c r : ℝ) :
    hyperbolicExtremalUpper 2 c r = harmonicExtremalUpper 2 c r := by
  rw [hyperbolicExtremalUpper_def, harmonicExtremalUpper_def]
  simp only [Nat.reduceSub, pow_one, Nat.cast_ofNat]
  rw [show (2 : ℝ) / 2 = 1 by norm_num]
  simp only [Real.rpow_one]

/-- In dimension `n = 2`, the closed extensions `hyperbolicExtremalUpperCl` and
`harmonicExtremalUpperCl` coincide. -/
theorem hyperbolicExtremalUpperCl_two_eq_harmonicExtremalUpperCl (c r : ℝ) :
    hyperbolicExtremalUpperCl 2 c r = harmonicExtremalUpperCl 2 c r := by
  simp [hyperbolicExtremalUpperCl_def, harmonicExtremalUpperCl_def,
    hyperbolicExtremalUpper_two_eq_harmonicExtremalUpper]

end BoundaryExtensions

/-! ### 2. Boundary Derivatives: Lemma 4.3 and Lemma 4.5 -/

section BoundaryDerivatives

private lemma one_sub_two_mul_cos_add_sq_eq (r t : ℝ) :
    1 - 2 * r * Real.cos t + r ^ 2 = (1 - r) ^ 2 + 4 * r * Real.sin (t / 2) ^ 2 := by
  have h1 := Real.cos_two_mul (t / 2)
  have h2 := Real.sin_sq_add_cos_sq (t / 2)
  rw [mul_div_cancel₀ _ two_ne_zero] at h1
  have hcos : Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 := by linarith
  rw [hcos]
  ring

private lemma sin_half_pos_of_mem_Icc {α t : ℝ} (hα : α ∈ Ioo (0 : ℝ) Real.pi)
    (ht : t ∈ Icc α Real.pi) :
    0 < Real.sin (α / 2) ∧ Real.sin (α / 2) ≤ Real.sin (t / 2) :=
  ⟨Real.sin_pos_of_pos_of_lt_pi (by linarith [hα.1]) (by linarith [hα.2, Real.pi_pos]),
   Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hα.1, Real.pi_pos])
     (by linarith [ht.2]) (by linarith [ht.1])⟩

private lemma radial_denom_lower_bound {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) Real.pi)
    {r t : ℝ} (hr : -1 / 2 < r) (ht : t ∈ Icc α Real.pi) :
    min (1 / 4 : ℝ) (2 * Real.sin (α / 2) ^ 2) ≤ 1 - 2 * r * Real.cos t + r ^ 2 := by
  rcases le_or_gt r (1 / 2) with hr_le | hr_gt
  · have habs : |r| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, hr_le⟩
    have hcos : r * Real.cos t ≤ |r| := (le_abs_self _).trans
      (((abs_mul r (Real.cos t)).symm ▸
        mul_le_mul_of_nonneg_left (Real.abs_cos_le_one t) (abs_nonneg r)).trans
        (mul_one _).le)
    have hsq : 1 / 4 ≤ (1 - |r|) ^ 2 := by nlinarith
    have hsq_abs : |r| ^ 2 = r ^ 2 := sq_abs r
    exact (min_le_left _ _).trans (by nlinarith)
  · have hsin := sin_half_pos_of_mem_Icc hα ht
    have hsin_sq : Real.sin (α / 2) ^ 2 ≤ Real.sin (t / 2) ^ 2 :=
      pow_le_pow_left₀ hsin.1.le hsin.2 2
    rw [one_sub_two_mul_cos_add_sq_eq]
    exact (min_le_right _ _).trans (by nlinarith [sq_nonneg (1 - r), sq_nonneg (Real.sin (t / 2))])

private lemma radial_denom_lower_pos {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) Real.pi) :
    0 < min (1 / 4 : ℝ) (2 * Real.sin (α / 2) ^ 2) := by
  have hsin : 0 < Real.sin (α / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hα.1]) (by linarith [hα.2, Real.pi_pos])
  exact lt_min (by norm_num) (mul_pos two_pos (sq_pos_of_pos hsin))

private lemma radial_denom_pos_of_mem_Ioo {r : ℝ} (hr : r ∈ Ioo (-1 : ℝ) 1) (t : ℝ) :
    0 < 1 - 2 * r * Real.cos t + r ^ 2 := by
  have hprod : r * Real.cos t ≤ |r| := (le_abs_self _).trans
    ((abs_mul r _).symm ▸ (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one t) (abs_nonneg r)).trans
      (mul_one _).le)
  have habs : |r| < 1 := abs_lt.mpr hr
  have hsq : 0 < (1 - |r|) ^ 2 := sq_pos_of_pos (sub_pos.mpr habs)
  have hr2 : |r| ^ 2 = r ^ 2 := sq_abs r
  nlinarith

private lemma continuousOn_tail_rpow_integral {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) Real.pi)
    (k : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    ContinuousOn (fun r ↦ ∫ t in α..Real.pi,
      Real.sin t ^ k / (1 - 2 * r * Real.cos t + r ^ 2) ^ p) (Icc (0 : ℝ) 1) := by
  set c₀ := min (1 / 4 : ℝ) (2 * Real.sin (α / 2) ^ 2)
  have hc₀ : 0 < c₀ := radial_denom_lower_pos hα
  intro r₀ hr₀
  refine (intervalIntegral.continuousAt_of_dominated_interval (μ := volume)
    (x₀ := r₀) (bound := fun _ ↦ c₀ ^ (-p)) ?_ ?_ intervalIntegrable_const ?_).continuousWithinAt
  · filter_upwards [Ioi_mem_nhds (by linarith [hr₀.1] : -1 / 2 < r₀)] with r hr
    have hcont : ContinuousOn (fun t ↦ Real.sin t ^ k / (1 - 2 * r * Real.cos t + r ^ 2) ^ p)
        (Icc α Real.pi) := by
      refine ContinuousOn.div (Continuous.continuousOn (by fun_prop)) ?_ fun t ht ↦
        (Real.rpow_pos_of_pos (lt_of_lt_of_le hc₀ (radial_denom_lower_bound hα hr ht)) _).ne'
      exact ((continuous_const.sub (continuous_const.mul Real.continuous_cos)).add
        continuous_const).continuousOn.rpow_const fun t ht ↦
          Or.inl (lt_of_lt_of_le hc₀ (radial_denom_lower_bound hα hr ht)).ne'
    have hIcc : Icc α Real.pi = uIcc α Real.pi := (uIcc_of_le hα.2.le).symm
    exact (hcont.mono (by rw [hIcc]; exact uIoc_subset_uIcc)).aestronglyMeasurable
      measurableSet_uIoc
  · filter_upwards [Ioi_mem_nhds (by linarith [hr₀.1] : -1 / 2 < r₀)] with r hr
    refine Filter.Eventually.of_forall fun t ht ↦ ?_
    rw [uIoc_of_le hα.2.le] at ht
    have hden : c₀ ≤ 1 - 2 * r * Real.cos t + r ^ 2 :=
      radial_denom_lower_bound hα hr (Ioc_subset_Icc_self ht)
    have hpow_pos : 0 < (1 - 2 * r * Real.cos t + r ^ 2) ^ p :=
      Real.rpow_pos_of_pos (lt_of_lt_of_le hc₀ hden) _
    have hc₀_pow : c₀ ^ p ≤ (1 - 2 * r * Real.cos t + r ^ 2) ^ p :=
      Real.rpow_le_rpow hc₀.le hden hp
    have hsin_le : |Real.sin t ^ k| ≤ 1 := by
      rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one t)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hpow_pos, div_le_iff₀ hpow_pos]
    calc |Real.sin t ^ k| ≤ 1 := hsin_le
      _ = c₀ ^ (-p) * c₀ ^ p := by rw [← Real.rpow_add hc₀, neg_add_cancel, Real.rpow_zero]
      _ ≤ c₀ ^ (-p) * (1 - 2 * r * Real.cos t + r ^ 2) ^ p := by gcongr
  · refine Filter.Eventually.of_forall fun t ht ↦ ?_
    rw [uIoc_of_le hα.2.le] at ht
    have hden_pos : 0 < 1 - 2 * r₀ * Real.cos t + r₀ ^ 2 :=
      lt_of_lt_of_le hc₀ (radial_denom_lower_bound hα (by linarith [hr₀.1])
        (Ioc_subset_Icc_self ht))
    refine ContinuousAt.div continuousAt_const ?_ (Real.rpow_pos_of_pos hden_pos _).ne'
    exact (((continuousAt_const.sub ((continuousAt_const.mul continuousAt_id).mul
      continuousAt_const)).add (continuous_pow 2).continuousAt).rpow_const
      (Or.inl hden_pos.ne'))

private lemma nhdsLT_one_le_nhdsWithin_Icc : 𝓝[<] (1 : ℝ) ≤ 𝓝[Icc (0 : ℝ) 1] 1 :=
  nhdsWithin_le_iff.mpr (mem_of_superset (Ico_mem_nhdsLT zero_lt_one) Ico_subset_Icc_self)

private lemma hasDerivWithinAt_one_sub_mul_of_continuousWithinAt
    {g T : ℝ → ℝ} (hT : ContinuousWithinAt T (Icc (0 : ℝ) 1) 1)
    (hg : ∀ r ∈ Icc (0 : ℝ) 1, g r = 1 - (1 - r) * T r) :
    HasDerivWithinAt g (T 1) (Icc (0 : ℝ) 1) 1 := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have h1 : g 1 = 1 := by linarith [hg 1 (right_mem_Icc.mpr zero_le_one)]
  have heq : EqOn (slope g 1) T (Icc (0 : ℝ) 1 \ {1}) := fun r hr ↦ by
    rw [slope_def_field, hg r hr.1, h1]
    have hne : r - 1 ≠ 0 := sub_ne_zero.mpr hr.2
    field_simp [hne]; ring
  exact (hT.tendsto.mono_left (nhdsWithin_mono 1 Set.sdiff_subset)).congr'
    (eventuallyEq_of_mem self_mem_nhdsWithin fun r hr ↦ (heq hr).symm)

private lemma harmonic_tail_representation {n : ℕ} (hn : 2 ≤ n) {c : ℝ} (_hc : c ∈ Ioo (0 : ℝ) 1)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    harmonicExtremalUpper n c r =
      1 - (1 - r) * (2 * sphereSurfaceConstant n * (1 + r) *
        ∫ t in (realSphericalCapAngle n c)..Real.pi,
          Real.sin t ^ (n - 2) / (1 - 2 * r * Real.cos t + r ^ 2) ^ ((n : ℝ) / 2)) := by
  set α := realSphericalCapAngle n c
  have hα := realSphericalCapAngle_mem_Icc n c
  have hden : ∀ t, 0 < 1 - 2 * r * Real.cos t + r ^ 2 :=
    radial_denom_pos_of_mem_Ioo ⟨by linarith, hr1⟩
  have hcont : ContinuousOn
      (fun t : ℝ ↦ Real.sin t ^ (n - 2) / (1 - 2 * r * Real.cos t + r ^ 2) ^ ((n : ℝ) / 2))
      (Icc 0 Real.pi) :=
    ContinuousOn.div (Continuous.continuousOn (by fun_prop))
      (((continuous_const.sub (continuous_const.mul Real.continuous_cos)).add
        continuous_const).continuousOn.rpow_const fun t _ ↦ Or.inl (hden t).ne')
      fun t _ ↦ (Real.rpow_pos_of_pos (hden t) _).ne'
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    ((hcont.mono (Icc_subset_Icc_right hα.2)).intervalIntegrable_of_Icc (μ := volume) hα.1)
    ((hcont.mono (Icc_subset_Icc_left hα.1)).intervalIntegrable_of_Icc (μ := volume) hα.2)
  have hrad := integral_ballPoissonKernel_radial hn hr0 hr1
  rw [← hsplit] at hrad
  rw [harmonicExtremalUpper_def]
  have h1r : 1 - r ^ 2 = (1 - r) * (1 + r) := by ring
  linear_combination 2 * hrad

private noncomputable def harmonicTailFactor (n : ℕ) (c r : ℝ) : ℝ :=
  2 * sphereSurfaceConstant n * (1 + r) *
    ∫ t in (realSphericalCapAngle n c)..Real.pi,
      Real.sin t ^ (n - 2) / (1 - 2 * r * Real.cos t + r ^ 2) ^ ((n : ℝ) / 2)

private lemma continuousOn_harmonicTailFactor {n : ℕ} (hn : 2 ≤ n) {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) :
    ContinuousOn (harmonicTailFactor n c) (Icc (0 : ℝ) 1) :=
  ((continuous_const.add continuous_id).continuousOn.const_mul _).mul
    (continuousOn_tail_rpow_integral (realSphericalCapAngle_mem_Ioo hn hc) (n - 2) (by positivity))

private lemma harmonicTailFactor_one {n : ℕ} (hn : 2 ≤ n) {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) :
    harmonicTailFactor n c 1 = burgethConstant n (2 * c - 1) := by
  set α := realSphericalCapAngle n c
  have hα := realSphericalCapAngle_mem_Ioo hn hc
  rw [harmonicTailFactor, burgethConstant_def, show (2 * c - 1 + 1) / 2 = c by ring]
  have hint :
      (∫ t in α..Real.pi,
          Real.sin t ^ (n - 2) / (1 - 2 * 1 * Real.cos t + 1 ^ 2) ^ ((n : ℝ) / 2)) =
        (2 : ℝ) ^ (-(n : ℝ)) *
          ∫ t in α..Real.pi, Real.sin t ^ (n - 2) / Real.sin (t / 2) ^ n := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hα.2.le] at ht
    have hsin := (sin_half_pos_of_mem_Icc hα ht).1.trans_le (sin_half_pos_of_mem_Icc hα ht).2
    have hden : 1 - 2 * 1 * Real.cos t + 1 ^ 2 = (2 * Real.sin (t / 2)) ^ 2 := by
      rw [one_sub_two_mul_cos_add_sq_eq]; ring
    rw [hden, ← Real.rpow_natCast (2 * Real.sin (t / 2)) 2,
      ← Real.rpow_mul (by positivity : 0 ≤ 2 * Real.sin (t / 2)),
      show ((2 : ℕ) : ℝ) * ((n : ℝ) / 2) = (n : ℝ) by norm_num; ring,
      Real.rpow_natCast, mul_pow, Real.rpow_neg (by positivity), Real.rpow_natCast]
    ring
  have hpow : (2 : ℝ) ^ ((2 : ℝ) - (n : ℝ)) = 4 * (2 : ℝ) ^ (-(n : ℝ)) := by
    rw [show (2 : ℝ) - (n : ℝ) = 2 + -(n : ℝ) by ring, Real.rpow_add two_pos]; norm_num
  rw [hint, hpow]
  ring

/-- **Lemma 4.3 (continuity)**: for `2 ≤ n` and `c ∈ (0, 1)`, `harmonicExtremalUpperCl n c` is
continuous on `[0, 1]`. -/
theorem continuousOn_harmonicExtremalUpperCl {n : ℕ} (hn : 2 ≤ n) {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) :
    ContinuousOn (harmonicExtremalUpperCl n c) (Icc (0 : ℝ) 1) := by
  refine ((continuousOn_const (c := (1 : ℝ))).sub
    (((continuousOn_const (c := (1 : ℝ))).sub continuousOn_id).mul
      (continuousOn_harmonicTailFactor hn hc))).congr fun r hr ↦ ?_
  rcases eq_or_lt_of_le hr.2 with rfl | hr1
  · simp
  · rw [harmonicExtremalUpperCl_of_lt hr1, harmonic_tail_representation hn hc hr.1 hr1]
    rfl

/-- **Lemma 4.3 (left boundary limit)**: for `2 ≤ n` and `c ∈ (0, 1)`,
`harmonicExtremalUpper n c r → 1` as `r → 1⁻`. -/
theorem tendsto_harmonicExtremalUpper_nhdsLT_one {n : ℕ} (hn : 2 ≤ n) {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) :
    Tendsto (harmonicExtremalUpper n c) (𝓝[<] 1) (𝓝 1) := by
  have hlim : Tendsto (harmonicExtremalUpperCl n c) (𝓝[<] 1) (𝓝 (harmonicExtremalUpperCl n c 1)) :=
    ((continuousOn_harmonicExtremalUpperCl hn hc).continuousWithinAt
      (right_mem_Icc.mpr zero_le_one)).tendsto.mono_left nhdsLT_one_le_nhdsWithin_Icc
  rw [harmonicExtremalUpperCl_one] at hlim
  exact hlim.congr' (eventually_nhdsWithin_of_forall fun _ hr ↦ harmonicExtremalUpperCl_of_lt hr)

/-- **Lemma 4.3 (difference-quotient limit)**: for `2 ≤ n` and `c ∈ (0, 1)`,
`(1 - harmonicExtremalUpper n c r) / (1 - r) → burgethConstant n (2 * c - 1)` as `r → 1⁻`. -/
theorem tendsto_one_sub_harmonicExtremalUpper_div {n : ℕ} (hn : 2 ≤ n) {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun r ↦ (1 - harmonicExtremalUpper n c r) / (1 - r)) (𝓝[<] 1)
      (𝓝 (burgethConstant n (2 * c - 1))) := by
  have hlim : Tendsto (harmonicTailFactor n c) (𝓝[<] 1) (𝓝 (harmonicTailFactor n c 1)) :=
    ((continuousOn_harmonicTailFactor hn hc).continuousWithinAt
      (right_mem_Icc.mpr zero_le_one)).tendsto.mono_left nhdsLT_one_le_nhdsWithin_Icc
  rw [harmonicTailFactor_one hn hc] at hlim
  refine hlim.congr' ?_
  filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
  rw [harmonic_tail_representation hn hc hr.1 hr.2]
  have hne : 1 - r ≠ 0 := sub_ne_zero.mpr hr.2.ne'
  rw [sub_sub_cancel, mul_div_cancel_left₀ _ hne]
  rfl

/-- **Lemma 4.3 (within-interval derivative at `1`)**: for `2 ≤ n` and `c ∈ (0, 1)`,
`harmonicExtremalUpperCl n c` has derivative `burgethConstant n (2 * c - 1)` within `[0, 1]`
at `r = 1`. -/
theorem hasDerivWithinAt_harmonicExtremalUpperCl_one {n : ℕ} (hn : 2 ≤ n) {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) :
    HasDerivWithinAt (harmonicExtremalUpperCl n c) (burgethConstant n (2 * c - 1))
      (Icc (0 : ℝ) 1) 1 := by
  rw [← harmonicTailFactor_one hn hc]
  refine hasDerivWithinAt_one_sub_mul_of_continuousWithinAt (g := harmonicExtremalUpperCl n c)
    ((continuousOn_harmonicTailFactor hn hc).continuousWithinAt (right_mem_Icc.mpr zero_le_one))
    fun r hr ↦ ?_
  rcases eq_or_lt_of_le hr.2 with rfl | hr1
  · simp
  · rw [harmonicExtremalUpperCl_of_lt hr1, harmonic_tail_representation hn hc hr.1 hr1]
    rfl

/-- **Positivity of Burgeth's constant**: for `2 ≤ n` and `a ∈ (-1, 1)`, `0 < burgethConstant n a`.
-/
theorem burgethConstant_pos {n : ℕ} (hn : 2 ≤ n) {a : ℝ} (ha : a ∈ Ioo (-1 : ℝ) 1) :
    0 < burgethConstant n a := by
  have hc : (a + 1) / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ha.1], by linarith [ha.2]⟩
  set α := realSphericalCapAngle n ((a + 1) / 2)
  have hα := realSphericalCapAngle_mem_Ioo hn hc
  have hcont : ContinuousOn (fun t : ℝ ↦ Real.sin t ^ (n - 2) / Real.sin (t / 2) ^ n)
      (Icc α Real.pi) :=
    ContinuousOn.div (Continuous.continuousOn (by fun_prop))
      (Continuous.continuousOn (by fun_prop)) fun t ht ↦ by
        have hsin := sin_half_pos_of_mem_Icc hα ht
        exact (pow_pos (hsin.1.trans_le hsin.2) n).ne'
  have hnonneg : ∀ t ∈ Ioc α Real.pi, 0 ≤ Real.sin t ^ (n - 2) / Real.sin (t / 2) ^ n := by
    intro t ht
    have hsin := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hα.1, ht.1]) ht.2
    have hsin2 := (sin_half_pos_of_mem_Icc hα (Ioc_subset_Icc_self ht)).1.trans_le
      (sin_half_pos_of_mem_Icc hα (Ioc_subset_Icc_self ht)).2
    positivity
  have hmid : (α + Real.pi) / 2 ∈ Icc α Real.pi := ⟨by linarith [hα.2], by linarith [hα.2]⟩
  have hpos_mid : 0 < Real.sin ((α + Real.pi) / 2) ^ (n - 2) /
      Real.sin (((α + Real.pi) / 2) / 2) ^ n := by
    have hsin1 : 0 < Real.sin ((α + Real.pi) / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hα.1, Real.pi_pos]) (by linarith [hα.2])
    have hsin2 := (sin_half_pos_of_mem_Icc hα hmid).1.trans_le
      (sin_half_pos_of_mem_Icc hα hmid).2
    exact div_pos (pow_pos hsin1 _) (pow_pos hsin2 _)
  have hint := intervalIntegral.integral_pos hα.2 hcont hnonneg ⟨_, hmid, hpos_mid⟩
  have hpow : (0 : ℝ) < (2 : ℝ) ^ ((2 : ℝ) - (n : ℝ)) := Real.rpow_pos_of_pos two_pos _
  have hσ := sphereSurfaceConstant_pos hn
  rw [burgethConstant_def]
  positivity

private lemma hyperbolic_tail_representation {n : ℕ} (hn : 3 ≤ n) {c : ℝ}
    (_hc : c ∈ Ioo (0 : ℝ) 1) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    hyperbolicExtremalUpper n c r =
      1 - (1 - r) * (2 * sphereSurfaceConstant n * (1 - r) ^ (n - 2) * (1 + r) ^ (n - 1) *
        ∫ t in (realSphericalCapAngle n c)..Real.pi,
          Real.sin t ^ (n - 2) / (1 - 2 * r * Real.cos t + r ^ 2) ^ (n - 1)) := by
  set α := realSphericalCapAngle n c
  have hα := realSphericalCapAngle_mem_Icc n c
  have hden : ∀ t, 0 < 1 - 2 * r * Real.cos t + r ^ 2 :=
    radial_denom_pos_of_mem_Ioo ⟨by linarith, hr1⟩
  have hcont : ContinuousOn
      (fun t : ℝ ↦ Real.sin t ^ (n - 2) / (1 - 2 * r * Real.cos t + r ^ 2) ^ (n - 1))
      (Icc 0 Real.pi) :=
    ContinuousOn.div (Continuous.continuousOn (by fun_prop))
      (Continuous.continuousOn (by fun_prop)) fun t _ ↦ (pow_pos (hden t) _).ne'
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    ((hcont.mono (Icc_subset_Icc_right hα.2)).intervalIntegrable_of_Icc (μ := volume) hα.1)
    ((hcont.mono (Icc_subset_Icc_left hα.1)).intervalIntegrable_of_Icc (μ := volume) hα.2)
  have hrad := integral_hyperbolicPoissonKernel_radial (by omega : 2 ≤ n) hr0 hr1
  rw [← hsplit] at hrad
  rw [hyperbolicExtremalUpper_def]
  have hpow : (1 - r ^ 2) ^ (n - 1) = (1 - r) * (1 - r) ^ (n - 2) * (1 + r) ^ (n - 1) := by
    rw [show 1 - r ^ 2 = (1 - r) * (1 + r) by ring, mul_pow,
      show n - 1 = 1 + (n - 2) by omega, pow_add, pow_one]
  have h_eq :
      1 - 2 * sphereSurfaceConstant n * (1 - r ^ 2) ^ (n - 1) *
          ∫ t in α..Real.pi,
            Real.sin t ^ (n - 2) / (1 - 2 * r * Real.cos t + r ^ 2) ^ (n - 1) =
        1 - (1 - r) * (2 * sphereSurfaceConstant n * (1 - r) ^ (n - 2) * (1 + r) ^ (n - 1) *
          ∫ t in α..Real.pi,
            Real.sin t ^ (n - 2) / (1 - 2 * r * Real.cos t + r ^ 2) ^ (n - 1)) := by
    rw [hpow]; ring
  rw [← h_eq]
  linear_combination 2 * hrad

private noncomputable def hyperbolicTailFactor (n : ℕ) (c r : ℝ) : ℝ :=
  2 * sphereSurfaceConstant n * (1 - r) ^ (n - 2) * (1 + r) ^ (n - 1) *
    ∫ t in (realSphericalCapAngle n c)..Real.pi,
      Real.sin t ^ (n - 2) / (1 - 2 * r * Real.cos t + r ^ 2) ^ (n - 1)

private lemma continuousOn_hyperbolicTailFactor {n : ℕ} (hn : 3 ≤ n) {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) :
    ContinuousOn (hyperbolicTailFactor n c) (Icc (0 : ℝ) 1) := by
  have hint := continuousOn_tail_rpow_integral (realSphericalCapAngle_mem_Ioo (n := n)
    (by omega) hc) (n - 2) (Nat.cast_nonneg (n - 1))
  have hint' : ContinuousOn (fun r ↦ ∫ t in (realSphericalCapAngle n c)..Real.pi,
      Real.sin t ^ (n - 2) / (1 - 2 * r * Real.cos t + r ^ 2) ^ (n - 1)) (Icc (0 : ℝ) 1) :=
    hint.congr fun r _ ↦ intervalIntegral.integral_congr fun t _ ↦ by
      rw [Real.rpow_natCast]
  exact (Continuous.continuousOn (by fun_prop)).mul hint'

private lemma hyperbolicTailFactor_one {n : ℕ} (hn : 3 ≤ n) (c : ℝ) :
    hyperbolicTailFactor n c 1 = 0 := by
  have hne : n - 2 ≠ 0 := by omega
  simp [hyperbolicTailFactor, hne]

/-- **Lemma 4.5 (continuity)**: for `3 ≤ n` and `c ∈ (0, 1)`, `hyperbolicExtremalUpperCl n c`
is continuous on `[0, 1]`. -/
theorem continuousOn_hyperbolicExtremalUpperCl {n : ℕ} (hn : 3 ≤ n) {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) :
    ContinuousOn (hyperbolicExtremalUpperCl n c) (Icc (0 : ℝ) 1) := by
  refine ((continuousOn_const (c := (1 : ℝ))).sub
    (((continuousOn_const (c := (1 : ℝ))).sub continuousOn_id).mul
      (continuousOn_hyperbolicTailFactor hn hc))).congr fun r hr ↦ ?_
  rcases eq_or_lt_of_le hr.2 with rfl | hr1
  · simp
  · rw [hyperbolicExtremalUpperCl_of_lt hr1, hyperbolic_tail_representation hn hc hr.1 hr1]
    rfl

/-- **Lemma 4.5 (left boundary limit)**: for `3 ≤ n` and `c ∈ (0, 1)`,
`hyperbolicExtremalUpper n c r → 1` as `r → 1⁻`. -/
theorem tendsto_hyperbolicExtremalUpper_nhdsLT_one {n : ℕ} (hn : 3 ≤ n) {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) :
    Tendsto (hyperbolicExtremalUpper n c) (𝓝[<] 1) (𝓝 1) := by
  have hlim :
      Tendsto (hyperbolicExtremalUpperCl n c) (𝓝[<] 1) (𝓝 (hyperbolicExtremalUpperCl n c 1)) :=
    ((continuousOn_hyperbolicExtremalUpperCl hn hc).continuousWithinAt
      (right_mem_Icc.mpr zero_le_one)).tendsto.mono_left nhdsLT_one_le_nhdsWithin_Icc
  rw [hyperbolicExtremalUpperCl_one] at hlim
  exact hlim.congr' (eventually_nhdsWithin_of_forall fun _ hr ↦ hyperbolicExtremalUpperCl_of_lt hr)

/-- **Lemma 4.5 (difference-quotient limit)**: for `3 ≤ n` and `c ∈ (0, 1)`,
`(1 - hyperbolicExtremalUpper n c r) / (1 - r) → 0` as `r → 1⁻`. -/
theorem tendsto_one_sub_hyperbolicExtremalUpper_div {n : ℕ} (hn : 3 ≤ n) {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun r ↦ (1 - hyperbolicExtremalUpper n c r) / (1 - r)) (𝓝[<] 1) (𝓝 0) := by
  have hlim : Tendsto (hyperbolicTailFactor n c) (𝓝[<] 1) (𝓝 (hyperbolicTailFactor n c 1)) :=
    ((continuousOn_hyperbolicTailFactor hn hc).continuousWithinAt
      (right_mem_Icc.mpr zero_le_one)).tendsto.mono_left nhdsLT_one_le_nhdsWithin_Icc
  rw [hyperbolicTailFactor_one hn c] at hlim
  refine hlim.congr' ?_
  filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
  rw [hyperbolic_tail_representation hn hc hr.1 hr.2]
  have hne : 1 - r ≠ 0 := sub_ne_zero.mpr hr.2.ne'
  rw [sub_sub_cancel, mul_div_cancel_left₀ _ hne]
  rfl

/-- **Lemma 4.5 (within-interval derivative at `1`)**: for `3 ≤ n` and `c ∈ (0, 1)`,
`hyperbolicExtremalUpperCl n c` has derivative `0` within `[0, 1]` at `r = 1`. -/
theorem hasDerivWithinAt_hyperbolicExtremalUpperCl_one {n : ℕ} (hn : 3 ≤ n) {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) :
    HasDerivWithinAt (hyperbolicExtremalUpperCl n c) 0 (Icc (0 : ℝ) 1) 1 := by
  have h := hasDerivWithinAt_one_sub_mul_of_continuousWithinAt (g := hyperbolicExtremalUpperCl n c)
    ((continuousOn_hyperbolicTailFactor hn hc).continuousWithinAt (right_mem_Icc.mpr zero_le_one))
    fun r hr ↦ by
      rcases eq_or_lt_of_le hr.2 with rfl | hr1
      · simp
      · rw [hyperbolicExtremalUpperCl_of_lt hr1, hyperbolic_tail_representation hn hc hr.1 hr1]
        rfl
  simpa [hyperbolicTailFactor_one hn c] using h

end BoundaryDerivatives

/-! ### 3. Two-Dimensional Identifications -/

section TwoDimensional

@[simp]
theorem sphereSurfaceConstant_two : sphereSurfaceConstant 2 = Real.pi⁻¹ := by
  rw [sphereSurfaceConstant_def]
  norm_num
  rw [Real.Gamma_one_half_eq]
  have hpi : √Real.pi * √Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
  field_simp [Real.pi_ne_zero]
  nlinarith [hpi]

/-- In dimension `n = 2`, the spherical cap polar angle is `α((a + 1)/2) = π * (a + 1) / 2`. -/
theorem realSphericalCapAngle_two {a : ℝ} (ha : a ∈ Ioo (-1 : ℝ) 1) :
    realSphericalCapAngle 2 ((a + 1) / 2) = Real.pi * ((a + 1) / 2) := by
  have hc : (a + 1) / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ha.1], by linarith [ha.2]⟩
  have h := integral_sin_pow_zero_capAngle (n := 2) le_rfl hc
  simp only [Nat.reduceSub, pow_zero, intervalIntegral.integral_const, smul_eq_mul, mul_one,
    sub_zero, sphereSurfaceConstant_two] at h
  calc realSphericalCapAngle 2 ((a + 1) / 2)
      = Real.pi * (Real.pi⁻¹ * realSphericalCapAngle 2 ((a + 1) / 2)) := by
        field_simp [Real.pi_ne_zero]
    _ = Real.pi * ((a + 1) / 2) := by rw [h]

/-- In dimension `n = 2`, Burgeth's constant `D_2(a)` equals `s⁻(a)`. -/
theorem burgethConstant_two_eq_sMinus {a : ℝ} (ha : a ∈ Ioo (-1 : ℝ) 1) :
    burgethConstant 2 a = sMinus a := by
  rw [burgethConstant_def, realSphericalCapAngle_two ha, sphereSurfaceConstant_two]
  simp only [Nat.cast_ofNat, sub_self, Real.rpow_zero, one_mul, Nat.reduceSub, pow_zero, one_div]
  set α := Real.pi * ((a + 1) / 2)
  have hα0 : 0 < α := by dsimp [α]; nlinarith [Real.pi_pos, ha.1]
  have hαpi : α < Real.pi := by dsimp [α]; nlinarith [Real.pi_pos, ha.2]
  let F : ℝ → ℝ := fun t ↦ -2 * (Real.cos (t / 2) / Real.sin (t / 2))
  have hderiv : ∀ t ∈ uIcc α Real.pi, HasDerivAt F (Real.sin (t / 2) ^ 2)⁻¹ t := by
    intro t ht
    rw [uIcc_of_le hαpi.le] at ht
    have hsin_pos : 0 < Real.sin (t / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1, hα0]) (by linarith [ht.2, Real.pi_pos])
    have ht2 : HasDerivAt (fun u : ℝ ↦ u / 2) (1 / 2) t := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id t).mul_const (2⁻¹ : ℝ)
    refine ((ht2.cos.div ht2.sin hsin_pos.ne').const_mul (-2)).congr_deriv ?_
    have hsq : Real.sin (t / 2) ^ 2 + Real.cos (t / 2) ^ 2 = 1 := Real.sin_sq_add_cos_sq _
    field_simp [hsin_pos.ne']
    nlinarith [hsq]
  have hint_cont : ContinuousOn (fun t : ℝ ↦ (Real.sin (t / 2) ^ 2)⁻¹) (uIcc α Real.pi) := by
    rw [uIcc_of_le hαpi.le]
    exact ContinuousOn.inv₀ (Continuous.continuousOn (by fun_prop)) fun t ht ↦
      (pow_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1, hα0])
        (by linarith [ht.2, Real.pi_pos])) 2).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_cont.intervalIntegrable]
  have hFpi : F Real.pi = 0 := by simp [F, Real.cos_pi_div_two]
  rw [hFpi, zero_sub, sMinus_def, Real.cot_eq_cos_div_sin]
  dsimp [F]
  rw [show α / 2 = (Real.pi / 4) * (1 + a) by dsimp [α]; ring]
  ring

end TwoDimensional

end Papers.arxiv_2111_02384
end
