module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R B Paris, "A note on some infinite sums of
   Hurwitz zeta functions", arXiv:2104.00957, https://arxiv.org/abs/2104.00957. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2104_00957.HurwitzZeta

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# Large-Parameter Asymptotics and Moment Series Summability

This module formalizes in Lean with standard Lean axioms the large-parameter Euler–Maclaurin
asymptotic expansion of $\zeta(s, a)$ for $s \neq 1$, the decay estimate as $a \to +\infty$, and
the absolute summability criterion for Hurwitz zeta moment series from Section 1 and Section 3 of
R. B. Paris, *"A note on some infinite sums of Hurwitz zeta functions"*, arXiv:2104.00957v2.

## Main declarations

- `Papers.arxiv_2104_00957.isBigO_hurwitzZeta_sub_leading`:
  $\zeta(s, a) - \frac{a^{1 - s}}{s - 1} = O\bigl(\frac{a^{1 - s}}{s - 1} a^{-1}\bigr)$ as
  $a \to +\infty$ for all $s \neq 1$.
- `Papers.arxiv_2104_00957.norm_hurwitzZeta_le_of_one_lt_re`: explicit upper bound
  $\|\zeta(s, a)\| \le (1 + \frac{1}{\mathrm{Re}(s) - 1}) a^{1 - \mathrm{Re}(s)}$ for
  $\mathrm{Re}(s) > 1$ and $a \ge 1$.
- `Papers.arxiv_2104_00957.tendsto_hurwitzZeta_atTop_zero`: $\zeta(s, a) \to 0$ as
  $a \to +\infty$ for $\mathrm{Re}(s) > 1$.
- `Papers.arxiv_2104_00957.summable_pow_mul_hurwitzZeta_add`: absolute summability of
  $\sum_{k=0}^{\infty} k^m \zeta(s, ka + b)$ for $a, b > 0$ and $\mathrm{Re}(s) > m + 2$.

## Source correspondence

- Section 1, Eq. (1.2) (`\label{e12}`, `main.tex` line 80): `isBigO_hurwitzZeta_sub_leading`,
  `norm_hurwitzZeta_le_of_one_lt_re`, `tendsto_hurwitzZeta_atTop_zero`.
- Section 3, convergence criterion (`main.tex` lines 168–169) & Section 4 (`main.tex` line 259):
  `summable_pow_mul_hurwitzZeta_add`.
-/

public section

open Complex Real Set Filter MeasureTheory intervalIntegral Asymptotics
open scoped Topology

namespace Papers.arxiv_2104_00957

private lemma ne_neg_natCast_of_re_pos {α : ℂ} (hα : 0 < α.re) (n : ℕ) : α ≠ -(n : ℂ) :=
  fun hn ↦ by
    linarith [show α.re = -(n : ℝ) by simpa using congrArg Complex.re hn,
      Nat.cast_nonneg (α := ℝ) n]

private lemma differentiable_const_cpow_neg {w : ℂ} (hw : 0 < w.re) :
    Differentiable ℂ (fun s : ℂ ↦ w ^ (-s)) := by
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw
  simp_rw [cpow_def_of_ne_zero hw0]; exact (differentiable_id.neg.const_mul _).cexp

private lemma pos_sub_ceil_sub_one {a : ℝ} (ha : 0 < a) :
    0 < a - (Nat.ceil (a - 1) : ℝ) := by
  by_cases hle : a ≤ 1
  · simp [Nat.ceil_eq_zero.mpr (by linarith : a - 1 ≤ 0), ha]
  · push Not at hle; linarith [Nat.ceil_lt_add_one (show 0 ≤ a - 1 by linarith)]

private noncomputable def emPoly : ℕ → ℝ → ℝ
  | 0 => fun u ↦ u - 1 / 2
  | k + 1 => fun u ↦
      (∫ t in (0 : ℝ)..u, emPoly k t) - ∫ v in (0 : ℝ)..1, ∫ t in (0 : ℝ)..v, emPoly k t

private lemma continuous_emPoly : ∀ k : ℕ, Continuous (emPoly k)
  | 0 => by dsimp [emPoly]; fun_prop
  | k + 1 => (intervalIntegral.continuous_primitive
      (fun a b ↦ (continuous_emPoly k).intervalIntegrable a b) 0).sub continuous_const

private lemma integral_emPoly_zero_one : ∀ k : ℕ, (∫ u in (0 : ℝ)..1, emPoly k u) = 0
  | 0 => by
    dsimp [emPoly]
    rw [intervalIntegral.integral_sub (continuous_id'.intervalIntegrable 0 1)
      intervalIntegrable_const, integral_id, intervalIntegral.integral_const]; norm_num
  | k + 1 => by
    dsimp [emPoly]
    have hc : Continuous (fun u : ℝ ↦ ∫ t in (0 : ℝ)..u, emPoly k t) :=
      intervalIntegral.continuous_primitive
        (fun a b ↦ (continuous_emPoly k).intervalIntegrable a b) 0
    rw [intervalIntegral.integral_sub (hc.intervalIntegrable 0 1) intervalIntegrable_const,
      intervalIntegral.integral_const]; simp

private lemma hasDerivAt_emPoly (k : ℕ) (u : ℝ) :
    HasDerivAt (emPoly (k + 1)) (emPoly k u) u :=
  ((continuous_emPoly k).integral_hasStrictDerivAt 0 u).hasDerivAt.sub_const _

private lemma emPoly_succ_one_eq_zero_eval (k : ℕ) :
    emPoly (k + 1) 1 = emPoly (k + 1) 0 := by
  dsimp [emPoly]; rw [integral_emPoly_zero_one k, intervalIntegral.integral_same]

private lemma hasDerivAt_shift_cpow (w : ℂ) {c u : ℝ} (hpos : 0 < c + u) :
    HasDerivAt (fun v : ℝ ↦ ((c + v : ℝ) : ℂ) ^ w) (w * ((c + u : ℝ) : ℂ) ^ (w - 1)) u := by
  have hlin : HasDerivAt (fun z : ℂ ↦ (c : ℂ) + z) 1 (u : ℂ) := by
    simpa using (hasDerivAt_id (u : ℂ)).const_add (c : ℂ)
  have hslit : (c : ℂ) + (u : ℂ) ∈ slitPlane := by
    rw [← ofReal_add]; exact Complex.ofReal_mem_slitPlane.mpr hpos
  exact ((hlin.cpow_const hslit).congr_deriv (by rw [← ofReal_add, mul_one])).comp_ofReal
    |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by simp [ofReal_add])

private lemma continuousOn_shift_cpow (w : ℂ) {c : ℝ} (hc : 0 < c) :
    ContinuousOn (fun u : ℝ ↦ ((c + u : ℝ) : ℂ) ^ w) (Icc (0 : ℝ) 1) :=
  fun _ hu ↦ (hasDerivAt_shift_cpow w (by linarith [hu.1])).continuousAt.continuousWithinAt

private noncomputable def emRemTerm (k : ℕ) (w : ℂ) (a : ℝ) (n : ℕ) : ℂ :=
  ∫ u in (0 : ℝ)..1, (emPoly k u : ℂ) * (((n : ℝ) + a + u : ℝ) : ℂ) ^ (-w)

private noncomputable def emRem (k : ℕ) (w : ℂ) (a : ℝ) : ℂ := ∑' n : ℕ, emRemTerm k w a n

private lemma exists_bound_emPoly (k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u ∈ Icc (0 : ℝ) 1, |emPoly k u| ≤ M := by
  obtain ⟨u₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, zero_le_one⟩
    (continuous_abs.comp (continuous_emPoly k)).continuousOn
  exact ⟨|emPoly k u₀|, abs_nonneg _, fun u hu ↦ hmax hu⟩

private lemma continuousOn_emIntegrand (k : ℕ) (w : ℂ) {a : ℝ} (ha : 0 < a) (n : ℕ) :
    ContinuousOn (fun u : ℝ ↦ (emPoly k u : ℂ) * (((n : ℝ) + a + u : ℝ) : ℂ) ^ (-w))
      (Icc (0 : ℝ) 1) :=
  (Complex.continuous_ofReal.comp (continuous_emPoly k)).continuousOn.mul
    (continuousOn_shift_cpow (-w) (by linarith [Nat.cast_nonneg (α := ℝ) n]))

private lemma norm_emRemTerm_le {k : ℕ} {M : ℝ} (hM : ∀ u ∈ Icc (0 : ℝ) 1, |emPoly k u| ≤ M)
    (hM0 : 0 ≤ M) {w : ℂ} (hw : 0 < w.re) {a : ℝ} (ha : 0 < a) (n : ℕ) :
    ‖emRemTerm k w a n‖ ≤ M * ((n : ℝ) + a) ^ (-w.re) := by
  dsimp [emRemTerm]
  refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans
    ((intervalIntegral.integral_mono_on zero_le_one
      ((continuousOn_emIntegrand k w ha n).intervalIntegrable_of_Icc zero_le_one).norm
      (intervalIntegrable_const (c := M * ((n : ℝ) + a) ^ (-w.re))) fun u hu ↦ ?_).trans_eq
      (by simp))
  have hpos : 0 < (n : ℝ) + a + u := by linarith [Nat.cast_nonneg (α := ℝ) n, hu.1]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_cpow_eq_rpow_re_of_pos hpos, neg_re]
  exact mul_le_mul (hM u hu)
    (Real.rpow_le_rpow_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by linarith [hu.1])
      (neg_nonpos.mpr hw.le))
    (Real.rpow_nonneg hpos.le _) hM0

private lemma summable_emRemTerm (k : ℕ) {w : ℂ} (hw : 1 < w.re) {a : ℝ} (ha : 0 < a) :
    Summable (emRemTerm k w a) := by
  obtain ⟨M, hM0, hM⟩ := exists_bound_emPoly k
  exact Summable.of_norm_bounded ((summable_rpow_neg_shift ha hw).mul_left M)
    (norm_emRemTerm_le hM hM0 (zero_lt_one.trans hw) ha)

private lemma differentiable_emRemTerm (k : ℕ) {a : ℝ} (ha : 0 < a) (n : ℕ) :
    Differentiable ℂ (fun w : ℂ ↦ emRemTerm k w a n) := by
  intro w₀; dsimp [emRemTerm]; simp_rw [intervalIntegral.integral_of_le (zero_le_one' ℝ)]
  obtain ⟨M, hM0, hM⟩ := exists_bound_emPoly k
  have hlog_cont : ContinuousOn (fun u : ℝ ↦ Real.log ((n : ℝ) + a + u)) (Icc (0 : ℝ) 1) :=
    Real.continuousOn_log.comp (by fun_prop) fun u hu ↦ by
      change (n : ℝ) + a + u ≠ 0; linarith [Nat.cast_nonneg (α := ℝ) n, hu.1]
  obtain ⟨u₁, _, hLmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, zero_le_one⟩
    (continuous_abs.continuousOn.comp hlog_cont (mapsTo_univ _ _))
  set L : ℝ := |Real.log ((n : ℝ) + a + u₁)|
  have hL : ∀ u ∈ Icc (0 : ℝ) 1, |Real.log ((n : ℝ) + a + u)| ≤ L := fun u hu ↦ hLmax hu
  let F : ℂ → ℝ → ℂ := fun w u ↦ (emPoly k u : ℂ) * (((n : ℝ) + a + u : ℝ) : ℂ) ^ (-w)
  let F' : ℂ → ℝ → ℂ := fun w u ↦
    -(emPoly k u : ℂ) * (Real.log ((n : ℝ) + a + u) : ℂ) * (((n : ℝ) + a + u : ℝ) : ℂ) ^ (-w)
  set B : ℝ := M * L * Real.exp ((|w₀.re| + 1) * L)
  have hmeas : ∀ᶠ w in 𝓝 w₀, AEStronglyMeasurable (F w) (volume.restrict (Ioc (0 : ℝ) 1)) :=
    Eventually.of_forall fun w ↦
      ((continuousOn_emIntegrand k w ha n).mono Ioc_subset_Icc_self).aestronglyMeasurable
        measurableSet_Ioc
  have hcontF' : ContinuousOn (F' w₀) (Icc (0 : ℝ) 1) :=
    (((Complex.continuous_ofReal.comp (continuous_emPoly k)).neg.continuousOn).mul
      (Complex.continuous_ofReal.continuousOn.comp hlog_cont (mapsTo_univ _ _))).mul
      (continuousOn_shift_cpow (-w₀) (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  have hbound : ∀ᵐ u ∂volume.restrict (Ioc (0 : ℝ) 1),
      ∀ w ∈ Metric.ball w₀ 1, ‖F' w u‖ ≤ B := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu w hw
    have hu' : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1.le, hu.2⟩
    have hpos : 0 < (n : ℝ) + a + u := by linarith [Nat.cast_nonneg (α := ℝ) n, hu.1]
    have hw_re : |w.re| ≤ |w₀.re| + 1 := by
      have h1 : |w.re - w₀.re| < 1 := by
        simpa [sub_re] using
          (Complex.abs_re_le_norm (w - w₀)).trans_lt (by simpa [dist_eq_norm] using hw)
      linarith [abs_sub_abs_le_abs_sub w.re w₀.re, le_abs_self (w.re - w₀.re), (abs_lt.mp h1).2]
    dsimp [F', B]
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, norm_cpow_eq_rpow_re_of_pos hpos, neg_re,
      Real.rpow_def_of_pos hpos]
    refine mul_le_mul (mul_le_mul (hM u hu') (hL u hu') (abs_nonneg _) hM0)
      (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _) (mul_nonneg hM0 (abs_nonneg _))
    calc Real.log ((n : ℝ) + a + u) * -w.re ≤ |Real.log ((n : ℝ) + a + u) * -w.re| := le_abs_self _
      _ = |w.re| * |Real.log ((n : ℝ) + a + u)| := by rw [abs_mul, abs_neg, mul_comm]
      _ ≤ (|w₀.re| + 1) * L := mul_le_mul hw_re (hL u hu') (abs_nonneg _) (by positivity)
  have hderiv : ∀ᵐ u ∂volume.restrict (Ioc (0 : ℝ) 1),
      ∀ w ∈ Metric.ball w₀ 1, HasDerivAt (F · u) (F' w u) w := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu w _
    have hpos : 0 < (n : ℝ) + a + u := by linarith [Nat.cast_nonneg (α := ℝ) n, hu.1]
    have hne : (((n : ℝ) + a + u : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hpos.ne'
    have hd1 : HasDerivAt (fun z : ℂ ↦ -z * Complex.log (((n : ℝ) + a + u : ℝ) : ℂ))
        (-Complex.log (((n : ℝ) + a + u : ℝ) : ℂ)) w := by
      simpa using (hasDerivAt_id w).neg.mul_const _
    have hd2 := hd1.cexp.const_mul (emPoly k u : ℂ)
    rw [show (fun z : ℂ ↦ (emPoly k u : ℂ) *
        Complex.exp (-z * Complex.log (((n : ℝ) + a + u : ℝ) : ℂ))) = (F · u) by
      ext z; dsimp [F]; rw [cpow_def_of_ne_zero hne, mul_comm (Complex.log _)]] at hd2
    refine hd2.congr_deriv ?_; dsimp [F']
    rw [cpow_def_of_ne_zero hne, ← Complex.ofReal_log hpos.le,
      show -w * (Real.log ((n : ℝ) + a + u) : ℂ) =
        (Real.log ((n : ℝ) + a + u) : ℂ) * -w by ring]; ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds w₀ zero_lt_one)
    hmeas (((continuousOn_emIntegrand k w₀ ha n).intervalIntegrable_of_Icc zero_le_one).1)
    ((hcontF'.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc) hbound
    ((intervalIntegrable_const (μ := volume) (a := (0 : ℝ)) (b := 1) (c := B)).1)
    hderiv).2.differentiableAt

private lemma differentiableOn_emRem (k : ℕ) {a : ℝ} (ha : 0 < a) :
    DifferentiableOn ℂ (fun w : ℂ ↦ emRem k w a) {w : ℂ | 1 < w.re} := by
  intro w₀ hw₀; change 1 < w₀.re at hw₀
  obtain ⟨M, hM0, hM⟩ := exists_bound_emPoly k
  let σ₀ : ℝ := (1 + w₀.re) / 2; let σ₁ : ℝ := w₀.re + 1; let B : ℝ := |w₀.im| + 1
  have hσ₀ : 1 < σ₀ := by dsimp [σ₀]; linarith
  let V : Set ℂ := {w : ℂ | σ₀ < w.re ∧ w.re < σ₁ ∧ |w.im| < B}
  have hV_open : IsOpen V := (isOpen_lt continuous_const continuous_re).inter
    ((isOpen_lt continuous_re continuous_const).inter
      (isOpen_lt (continuous_abs.comp continuous_im) continuous_const))
  have hw₀V : w₀ ∈ V := ⟨by dsimp [σ₀]; linarith, by dsimp [σ₁]; linarith,
    by dsimp [B]; linarith⟩
  let u : ℕ → ℝ := fun n ↦ M * max (((n : ℝ) + a) ^ (-σ₀)) (((n : ℝ) + a) ^ (-σ₁))
  have hu : Summable u := Summable.mul_left M (Summable.of_nonneg_of_le
    (fun _ ↦ le_trans (Real.rpow_nonneg (by positivity) _) (le_max_left _ _))
    (fun _ ↦ max_le_add_of_nonneg (Real.rpow_nonneg (by positivity) _)
      (Real.rpow_nonneg (by positivity) _))
    ((summable_rpow_neg_shift ha hσ₀).add
      (summable_rpow_neg_shift ha (by dsimp [σ₁]; linarith))))
  have hf_diff : ∀ n : ℕ, DifferentiableOn ℂ (fun w : ℂ ↦ emRemTerm k w a n) V :=
    fun n ↦ (differentiable_emRemTerm k ha n).differentiableOn
  have hbound : ∀ (n : ℕ) (w : ℂ), w ∈ V → ‖emRemTerm k w a n‖ ≤ u n := fun n w hwV ↦ by
    refine (norm_emRemTerm_le hM hM0 (by linarith [hwV.1]) ha n).trans
      (mul_le_mul_of_nonneg_left ?_ hM0)
    rcases le_or_gt 1 ((n : ℝ) + a) with hge1 | hlt1
    · exact (Real.rpow_le_rpow_of_exponent_le hge1 (by linarith [hwV.1])).trans (le_max_left _ _)
    · exact (Real.rpow_le_rpow_of_exponent_ge (by positivity) hlt1.le
        (by linarith [hwV.2.1])).trans (le_max_right _ _)
  exact ((differentiableOn_tsum_of_summable_norm hu hf_diff hV_open hbound).differentiableAt
    (hV_open.mem_nhds hw₀V)).differentiableWithinAt

private lemma tendsto_shift_cpow_neg_zero {w : ℂ} (hw : 0 < w.re) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun N : ℕ ↦ (((N : ℝ) + a : ℝ) : ℂ) ^ (-w)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hn : (fun N : ℕ ↦ ‖(((N : ℝ) + a : ℝ) : ℂ) ^ (-w)‖) =
      fun N : ℕ ↦ ((N : ℝ) + a) ^ (-w.re) := by
    ext N; rw [norm_cpow_eq_rpow_re_of_pos (by positivity), neg_re]
  exact hn ▸ (tendsto_rpow_neg_atTop hw).comp
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

private lemma emRemTerm_zero_step {s : ℂ} (hs : s ≠ 1) {a : ℝ} (ha : 0 < a) (n : ℕ) :
    (1 / 2) * ((((n : ℝ) + a : ℝ) : ℂ) ^ (-s) + (((n : ℝ) + a + 1 : ℝ) : ℂ) ^ (-s)) =
      ((((n : ℝ) + a : ℝ) : ℂ) ^ (1 - s) - (((n : ℝ) + a + 1 : ℝ) : ℂ) ^ (1 - s)) / (s - 1) -
      s * emRemTerm 0 (s + 1) a n := by
  set c : ℝ := (n : ℝ) + a
  have hc : 0 < c := by dsimp [c]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have h1s : 1 - s ≠ 0 := sub_ne_zero.mpr hs.symm
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs
  have hint_pow : (∫ u in (0 : ℝ)..1, ((c + u : ℝ) : ℂ) ^ (-s)) =
      (((c : ℂ) ^ (1 - s) - ((c + 1 : ℝ) : ℂ) ^ (1 - s)) / (s - 1)) := by
    have hderiv : ∀ u ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun v : ℝ ↦ ((c + v : ℝ) : ℂ) ^ (1 - s) / (1 - s))
          (((c + u : ℝ) : ℂ) ^ (-s)) u := fun u hu ↦ by
      rw [uIcc_of_le (zero_le_one' ℝ)] at hu
      refine ((hasDerivAt_shift_cpow (1 - s) (by linarith [hu.1])).div_const (1 - s)).congr_deriv ?_
      rw [show (1 - s) - 1 = -s by ring, mul_div_cancel_left₀ _ h1s]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuousOn_shift_cpow (-s) hc).intervalIntegrable_of_Icc zero_le_one), add_zero]
    field_simp [h1s, hs1]; ring
  let H : ℝ → ℂ := fun u ↦ (emPoly 0 u : ℂ) * ((c + u : ℝ) : ℂ) ^ (-s)
  let H' : ℝ → ℂ := fun u ↦
    ((c + u : ℝ) : ℂ) ^ (-s) - s * ((emPoly 0 u : ℂ) * ((c + u : ℝ) : ℂ) ^ (-(s + 1)))
  have hH_deriv : ∀ u ∈ uIcc (0 : ℝ) 1, HasDerivAt H (H' u) u := fun u hu ↦ by
    rw [uIcc_of_le (zero_le_one' ℝ)] at hu
    have hd1 : HasDerivAt (fun v : ℝ ↦ (emPoly 0 v : ℂ)) 1 u := by
      dsimp [emPoly]; simpa using ((hasDerivAt_id u).sub_const (1 / 2 : ℝ)).ofReal_comp
    refine (hd1.mul (hasDerivAt_shift_cpow (-s) (by linarith [hu.1]))).congr_deriv ?_
    dsimp [H']; rw [show -s - 1 = -(s + 1) by ring]; ring
  have hi1 : IntervalIntegrable (fun u : ℝ ↦ ((c + u : ℝ) : ℂ) ^ (-s)) volume 0 1 :=
    (continuousOn_shift_cpow (-s) hc).intervalIntegrable_of_Icc zero_le_one
  have hi2 : IntervalIntegrable
      (fun u : ℝ ↦ (emPoly 0 u : ℂ) * ((c + u : ℝ) : ℂ) ^ (-(s + 1))) volume 0 1 :=
    (continuousOn_emIntegrand 0 (s + 1) ha n).intervalIntegrable_of_Icc zero_le_one
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hH_deriv (hi1.sub (hi2.const_mul s))
  have hH1 : H 1 = (1 / 2 : ℂ) * ((c + 1 : ℝ) : ℂ) ^ (-s) := by
    dsimp [H, emPoly]; push_cast; norm_num
  have hH0 : H 0 = -(1 / 2 : ℂ) * (c : ℂ) ^ (-s) := by
    dsimp [H, emPoly]; rw [add_zero]; push_cast; norm_num
  rw [intervalIntegral.integral_sub hi1 (hi2.const_mul s), intervalIntegral.integral_const_mul,
    hint_pow, hH1, hH0] at hftc
  dsimp [emRemTerm, c] at hftc ⊢; linear_combination -hftc

private lemma hurwitzZeta_eq_emApprox_zero {s : ℂ} (hs : 1 < s.re) {a : ℝ} (ha : 0 < a) :
    hurwitzZeta s (a : ℂ) =
      (a : ℂ) ^ (1 - s) / (s - 1) + (1 / 2) * (a : ℂ) ^ (-s) - s * emRem 0 (s + 1) a := by
  have hs1 : s ≠ 1 := fun h ↦ by simp [h] at hs
  have hdir := (hasSum_hurwitzZeta hs
    (ne_neg_natCast_of_re_pos (α := (a : ℂ)) (by simpa using ha))).congr_fun
      fun n ↦ by rw [one_div, ← cpow_neg, ← ofReal_natCast, ← ofReal_add]
  have hrem_sum := summable_emRemTerm 0 (by simp; linarith : 1 < (s + 1).re) ha
  have htele : ∀ N : ℕ, (∑ n ∈ Finset.range N, (((n : ℝ) + a : ℝ) : ℂ) ^ (-s)) =
      ((a : ℂ) ^ (1 - s) - (((N : ℝ) + a : ℝ) : ℂ) ^ (1 - s)) / (s - 1) +
        (1 / 2) * ((a : ℂ) ^ (-s) - (((N : ℝ) + a : ℝ) : ℂ) ^ (-s)) -
        s * ∑ n ∈ Finset.range N, emRemTerm 0 (s + 1) a n := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih =>
      have hstep := emRemTerm_zero_step hs1 ha N
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, Nat.cast_succ,
        show (N : ℝ) + 1 + a = (N : ℝ) + a + 1 by ring]; linear_combination hstep
  have htend1 : Tendsto (fun N : ℕ ↦ (((N : ℝ) + a : ℝ) : ℂ) ^ (1 - s)) atTop (𝓝 0) := by
    simpa using tendsto_shift_cpow_neg_zero (w := s - 1) (by simp; linarith) ha
  have hL := hdir.tendsto_sum_nat; simp_rw [htele] at hL
  have hR : Tendsto (fun N : ℕ ↦
      ((a : ℂ) ^ (1 - s) - (((N : ℝ) + a : ℝ) : ℂ) ^ (1 - s)) / (s - 1) +
        (1 / 2) * ((a : ℂ) ^ (-s) - (((N : ℝ) + a : ℝ) : ℂ) ^ (-s)) -
        s * ∑ n ∈ Finset.range N, emRemTerm 0 (s + 1) a n) atTop
      (𝓝 ((a : ℂ) ^ (1 - s) / (s - 1) + (1 / 2) * (a : ℂ) ^ (-s) - s * emRem 0 (s + 1) a)) := by
    simpa [emRem] using (((tendsto_const_nhds.sub htend1).div_const (s - 1)).add
      ((tendsto_const_nhds.sub (tendsto_shift_cpow_neg_zero (zero_lt_one.trans hs) ha)).const_mul
        (1 / 2 : ℂ))).sub (hrem_sum.hasSum.tendsto_sum_nat.const_mul s)
  exact tendsto_nhds_unique hL hR

private lemma emRem_eq_succ (k : ℕ) {w : ℂ} (hw : 1 < w.re) {a : ℝ} (ha : 0 < a) :
    emRem k w a =
      -(emPoly (k + 1) 0 : ℂ) * (a : ℂ) ^ (-w) + w * emRem (k + 1) (w + 1) a := by
  have hstep : ∀ n : ℕ, emRemTerm k w a n =
      -(emPoly (k + 1) 0 : ℂ) *
        ((((n : ℝ) + a : ℝ) : ℂ) ^ (-w) - (((n : ℝ) + a + 1 : ℝ) : ℂ) ^ (-w)) +
        w * emRemTerm (k + 1) (w + 1) a n := fun n ↦ by
    set c : ℝ := (n : ℝ) + a
    let H : ℝ → ℂ := fun u ↦ (emPoly (k + 1) u : ℂ) * ((c + u : ℝ) : ℂ) ^ (-w)
    let H' : ℝ → ℂ := fun u ↦
      (emPoly k u : ℂ) * ((c + u : ℝ) : ℂ) ^ (-w) -
        w * ((emPoly (k + 1) u : ℂ) * ((c + u : ℝ) : ℂ) ^ (-(w + 1)))
    have hderiv : ∀ u ∈ uIcc (0 : ℝ) 1, HasDerivAt H (H' u) u := fun u hu ↦ by
      rw [uIcc_of_le (zero_le_one' ℝ)] at hu
      have hcpos : 0 < c + u := by dsimp [c]; linarith [Nat.cast_nonneg (α := ℝ) n, hu.1]
      refine ((hasDerivAt_emPoly k u).ofReal_comp.mul
        (hasDerivAt_shift_cpow (-w) hcpos)).congr_deriv ?_
      dsimp [H']; rw [show -w - 1 = -(w + 1) by ring]; ring
    have hi1 : IntervalIntegrable
        (fun u : ℝ ↦ (emPoly k u : ℂ) * ((c + u : ℝ) : ℂ) ^ (-w)) volume 0 1 :=
      (continuousOn_emIntegrand k w ha n).intervalIntegrable_of_Icc zero_le_one
    have hi2 : IntervalIntegrable
        (fun u : ℝ ↦ (emPoly (k + 1) u : ℂ) * ((c + u : ℝ) : ℂ) ^ (-(w + 1))) volume 0 1 :=
      (continuousOn_emIntegrand (k + 1) (w + 1) ha n).intervalIntegrable_of_Icc zero_le_one
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hi1.sub (hi2.const_mul w))
    rw [intervalIntegral.integral_sub hi1 (hi2.const_mul w), intervalIntegral.integral_const_mul,
      show H 1 - H 0 = (emPoly (k + 1) 0 : ℂ) * (((c + 1 : ℝ) : ℂ) ^ (-w) - (c : ℂ) ^ (-w)) by
        dsimp [H]; rw [emPoly_succ_one_eq_zero_eval k, add_zero]; ring] at hftc
    dsimp [emRemTerm, c] at hftc ⊢; linear_combination hftc
  have hs1 := summable_emRemTerm k hw ha
  have hs2 := summable_emRemTerm (k + 1) (by simp; linarith : 1 < (w + 1).re) ha
  have htele : ∀ N : ℕ, (∑ n ∈ Finset.range N, emRemTerm k w a n) =
      -(emPoly (k + 1) 0 : ℂ) * ((a : ℂ) ^ (-w) - (((N : ℝ) + a : ℝ) : ℂ) ^ (-w)) +
        w * ∑ n ∈ Finset.range N, emRemTerm (k + 1) (w + 1) a n := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, hstep N, Finset.sum_range_succ, Nat.cast_succ,
        show (N : ℝ) + 1 + a = (N : ℝ) + a + 1 by ring]; ring
  have hL := hs1.hasSum.tendsto_sum_nat; simp_rw [htele] at hL
  have hR : Tendsto (fun N : ℕ ↦
      -(emPoly (k + 1) 0 : ℂ) * ((a : ℂ) ^ (-w) - (((N : ℝ) + a : ℝ) : ℂ) ^ (-w)) +
        w * ∑ n ∈ Finset.range N, emRemTerm (k + 1) (w + 1) a n) atTop
      (𝓝 (-(emPoly (k + 1) 0 : ℂ) * (a : ℂ) ^ (-w) + w * emRem (k + 1) (w + 1) a)) := by
    simpa [emRem] using ((tendsto_const_nhds.sub
      (tendsto_shift_cpow_neg_zero (zero_lt_one.trans hw) ha)).const_mul
      (-(emPoly (k + 1) 0 : ℂ))).add (hs2.hasSum.tendsto_sum_nat.const_mul w)
  exact tendsto_nhds_unique hL hR

private noncomputable def emApprox (K : ℕ) (s : ℂ) (a : ℝ) : ℂ :=
  (a : ℂ) ^ (1 - s) / (s - 1) + (1 / 2) * (a : ℂ) ^ (-s) +
    (∑ j ∈ Finset.range K, (ascPochhammer ℂ (j + 1)).eval s * (emPoly (j + 1) 0 : ℂ) *
      (a : ℂ) ^ (-(s + (j : ℂ) + 1))) -
    (ascPochhammer ℂ (K + 1)).eval s * emRem K (s + (K : ℂ) + 1) a

private lemma emApprox_succ_eq (K : ℕ) {s : ℂ} (hs : -(K : ℝ) < s.re) {a : ℝ} (ha : 0 < a) :
    emApprox (K + 1) s a = emApprox K s a := by
  have hw : 1 < (s + (K : ℂ) + 1).re := by simp; linarith
  dsimp [emApprox]
  rw [emRem_eq_succ K hw ha, Finset.sum_range_succ, ascPochhammer_succ_eval (K + 1) s,
    Nat.cast_succ, show s + ((K : ℂ) + 1) = s + (K : ℂ) + 1 by ring]
  ring

private lemma hurwitzZeta_eq_emApprox_of_one_lt_re (K : ℕ) {s : ℂ} (hs : 1 < s.re) {a : ℝ}
    (ha : 0 < a) : hurwitzZeta s (a : ℂ) = emApprox K s a := by
  induction K with
  | zero =>
    rw [hurwitzZeta_eq_emApprox_zero hs ha]
    dsimp [emApprox]
    simp
  | succ K ih => rw [emApprox_succ_eq K (by linarith [Nat.cast_nonneg (α := ℝ) K]) ha, ih]

private lemma isPreconnected_halfSpace_re_gt_diff_one {σ : ℝ} (hσ : σ ≤ 0) :
    IsPreconnected {s : ℂ | σ < s.re ∧ s ≠ 1} := by
  let A₁ : Set ℂ := {s : ℂ | σ < s.re} ∩ {s : ℂ | 0 < s.im}
  let A₂ : Set ℂ := {s : ℂ | σ < s.re} ∩ {s : ℂ | s.im < 0}
  let A₃ : Set ℂ := {s : ℂ | 1 < s.re}
  let A₄ : Set ℂ := {s : ℂ | σ < s.re} ∩ {s : ℂ | s.re < 1}
  have hA₁ : IsPreconnected A₁ :=
    ((convex_halfSpace_re_gt σ).inter (convex_halfSpace_im_gt 0)).isPreconnected
  have hA₂ : IsPreconnected A₂ :=
    ((convex_halfSpace_re_gt σ).inter (convex_halfSpace_im_lt 0)).isPreconnected
  have hA₃ : IsPreconnected A₃ := (convex_halfSpace_re_gt 1).isPreconnected
  have hA₄ : IsPreconnected A₄ :=
    ((convex_halfSpace_re_gt σ).inter (convex_halfSpace_re_lt 1)).isPreconnected
  have hp1 : (2 + I : ℂ) ∈ A₃ ∩ A₁ := ⟨by norm_num [A₃], by dsimp [A₁]; norm_num; linarith⟩
  have hp2 : (2 - I : ℂ) ∈ (A₃ ∪ A₁) ∩ A₂ :=
    ⟨Or.inl (by norm_num [A₃]), by dsimp [A₂]; norm_num; linarith⟩
  have hp3 : ((1 / 2 : ℂ) + I) ∈ ((A₃ ∪ A₁) ∪ A₂) ∩ A₄ :=
    ⟨Or.inl (Or.inr (by dsimp [A₁]; norm_num; linarith)), by dsimp [A₄]; norm_num; linarith⟩
  have h1234 : IsPreconnected (((A₃ ∪ A₁) ∪ A₂) ∪ A₄) :=
    ((hA₃.union' ⟨_, hp1⟩ hA₁).union' ⟨_, hp2⟩ hA₂).union' ⟨_, hp3⟩ hA₄
  have heq : ((A₃ ∪ A₁) ∪ A₂) ∪ A₄ = {s : ℂ | σ < s.re ∧ s ≠ 1} := by
    ext s; simp only [mem_union, mem_inter_iff, Set.mem_ofPred_eq, A₁, A₂, A₃, A₄]
    refine ⟨?_, fun ⟨hre, hne⟩ ↦ ?_⟩
    · rintro (((hs | hs) | hs) | hs) <;> exact ⟨by linarith, fun h ↦ by simp [h] at hs⟩
    · rcases lt_trichotomy s.re 1 with hlt | heq_re | hgt
      · exact Or.inr ⟨hre, hlt⟩
      · rcases lt_or_gt_of_ne (fun him0 ↦ hne (Complex.ext (by simpa using heq_re) (by simpa)) :
            s.im ≠ 0) with him_lt | him_gt
        · exact Or.inl (Or.inr ⟨hre, him_lt⟩)
        · exact Or.inl (Or.inl (Or.inr ⟨hre, him_gt⟩))
      · exact Or.inl (Or.inl (Or.inl hgt))
  rwa [heq] at h1234

private lemma differentiable_ascPochhammer :
    ∀ m : ℕ, Differentiable ℂ (fun z : ℂ ↦ (ascPochhammer ℂ m).eval z)
  | 0 => by simp [ascPochhammer_zero, differentiable_const]
  | m + 1 => by
    simp_rw [ascPochhammer_succ_eval]
    exact (differentiable_ascPochhammer m).mul (differentiable_id.add_const (m : ℂ))

private lemma hurwitzZeta_eq_emApprox (K : ℕ) {s : ℂ} (hs_re : -(K : ℝ) < s.re) (hs1 : s ≠ 1)
    {a : ℝ} (ha : 0 < a) :
    hurwitzZeta s (a : ℂ) = emApprox K s a := by
  let U : Set ℂ := {z : ℂ | -(K : ℝ) < z.re ∧ z ≠ 1}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const continuous_re).inter isOpen_compl_singleton
  have hL_diff : DifferentiableOn ℂ (fun z : ℂ ↦ hurwitzZeta z (a : ℂ)) U := fun z hz ↦ by
    have hfn : (fun w : ℂ ↦ hurwitzZeta w (a : ℂ)) = fun w ↦
        HurwitzZeta.hurwitzZeta ((a - (Nat.ceil (a - 1) : ℝ) : ℝ) : UnitAddCircle) w -
          ∑ k ∈ Finset.range (Nat.ceil (a - 1)),
            (((k : ℝ) + (a - (Nat.ceil (a - 1) : ℝ)) : ℝ) : ℂ) ^ (-w) := by
      ext w; rw [hurwitzZeta_ofReal_eq_lerchZeta ha, lerchZeta_of_int ⟨0, by simp⟩ ha w]
    rw [hfn]
    refine ((HurwitzZeta.differentiableAt_hurwitzZeta _ hz.2).sub
      (DifferentiableAt.fun_sum fun k _ ↦ ?_)).differentiableWithinAt
    have hkpos := add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) (pos_sub_ceil_sub_one ha)
    exact (differentiable_const_cpow_neg (by rwa [ofReal_re])) z
  have hpow_diff : ∀ c : ℂ, Differentiable ℂ (fun z : ℂ ↦ (a : ℂ) ^ (c - z)) := fun c ↦ by
    simp_rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr ha.ne')]
    exact (((differentiable_const c).sub differentiable_id).const_mul _).cexp
  have hR_diff : DifferentiableOn ℂ (fun z : ℂ ↦ emApprox K z a) U := fun z hz ↦ by
    dsimp [emApprox]
    have hd1 := (hpow_diff 1 z).div (differentiableAt_id.sub_const 1) (sub_ne_zero.mpr hz.2)
    have hd2 := ((differentiable_const_cpow_neg (w := (a : ℂ)) (by simpa using ha)).const_mul
      (1 / 2 : ℂ)) z
    have hd3 : DifferentiableAt ℂ (fun w : ℂ ↦ ∑ j ∈ Finset.range K,
        (ascPochhammer ℂ (j + 1)).eval w * (emPoly (j + 1) 0 : ℂ) *
          (a : ℂ) ^ (-(w + (j : ℂ) + 1))) z := by
      refine DifferentiableAt.fun_sum fun j _ ↦ ?_
      have hd_p : DifferentiableAt ℂ (fun w : ℂ ↦ (a : ℂ) ^ (-(w + (j : ℂ) + 1))) z := by
        simpa [show ∀ w : ℂ, -(w + (j : ℂ) + 1) = (-((j : ℂ) + 1)) - w by intro w; ring] using
          hpow_diff (-((j : ℂ) + 1)) z
      exact ((differentiable_ascPochhammer (j + 1) z).mul_const _).mul hd_p
    have hd4 : DifferentiableAt ℂ (fun w : ℂ ↦ emRem K (w + (K : ℂ) + 1) a) z :=
      ((differentiableOn_emRem K ha).differentiableAt
        ((isOpen_lt continuous_const continuous_re).mem_nhds
          (show z + (K : ℂ) + 1 ∈ {w : ℂ | 1 < w.re} by simp; linarith [hz.1]))).comp z
        ((differentiableAt_id.add_const (K : ℂ)).add_const 1)
    exact (((hd1.add hd2).add hd3).sub
      ((differentiable_ascPochhammer (K + 1) z).mul hd4)).differentiableWithinAt
  have hev : (fun z : ℂ ↦ hurwitzZeta z (a : ℂ)) =ᶠ[𝓝 (2 : ℂ)]
      fun z : ℂ ↦ emApprox K z a := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
      (by norm_num : (2 : ℂ) ∈ {z : ℂ | 1 < z.re})] with z hz
    exact hurwitzZeta_eq_emApprox_of_one_lt_re K hz ha
  exact (hL_diff.analyticOnNhd hU_open).eqOn_of_preconnected_of_eventuallyEq
    (hR_diff.analyticOnNhd hU_open)
    (isPreconnected_halfSpace_re_gt_diff_one (neg_nonpos.mpr (Nat.cast_nonneg K)))
    ⟨by norm_num [U]; linarith [Nat.cast_nonneg (α := ℝ) K], by norm_num⟩ hev ⟨hs_re, hs1⟩

/-- Large-parameter asymptotic formula $\zeta(s, a) - \frac{a^{1 - s}}{s - 1} =
O\bigl(\frac{a^{1 - s}}{s - 1} a^{-1}\bigr)$ as $a \to +\infty$, valid for every $s \neq 1$. -/
theorem isBigO_hurwitzZeta_sub_leading {s : ℂ} (hs : s ≠ 1) :
    (fun a : ℝ ↦ hurwitzZeta s (a : ℂ) - (a : ℂ) ^ (1 - s) / (s - 1)) =O[atTop]
      (fun a : ℝ ↦ ((a : ℂ) ^ (1 - s) / (s - 1)) * (a : ℂ)⁻¹) := by
  let K : ℕ := ⌊max (0 : ℝ) (1 - s.re)⌋₊ + 1
  have hK_gt : 1 - s.re < (K : ℝ) :=
    (le_max_right 0 (1 - s.re)).trans_lt (by dsimp [K]; exact_mod_cast Nat.lt_floor_add_one _)
  set w : ℂ := s + (K : ℂ) + 1
  have hw : 1 < w.re := by dsimp [w]; simp; linarith
  obtain ⟨M, hM0, hM⟩ := exists_bound_emPoly K
  set C_sum : ℝ := ∑ j ∈ Finset.range K,
    ‖(ascPochhammer ℂ (j + 1)).eval s * (emPoly (j + 1) 0 : ℂ)‖
  set C_rem : ℝ := ‖(ascPochhammer ℂ (K + 1)).eval s‖ * M * (1 + 1 / (w.re - 1))
  set C_tot : ℝ := 1 / 2 + C_sum + C_rem
  refine IsBigO.of_bound (C_tot * ‖s - 1‖) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with a ha1
  have ha0 : 0 < a := zero_lt_one.trans_le ha1
  rw [hurwitzZeta_eq_emApprox K (by linarith) hs ha0]; dsimp [emApprox]
  rw [show (a : ℂ) ^ (1 - s) / (s - 1) + (1 / 2) * (a : ℂ) ^ (-s) +
      (∑ j ∈ Finset.range K, (ascPochhammer ℂ (j + 1)).eval s * (emPoly (j + 1) 0 : ℂ) *
        (a : ℂ) ^ (-(s + (j : ℂ) + 1))) -
      (ascPochhammer ℂ (K + 1)).eval s * emRem K w a - (a : ℂ) ^ (1 - s) / (s - 1) =
      (1 / 2) * (a : ℂ) ^ (-s) +
      (∑ j ∈ Finset.range K, (ascPochhammer ℂ (j + 1)).eval s * (emPoly (j + 1) 0 : ℂ) *
        (a : ℂ) ^ (-(s + (j : ℂ) + 1))) -
      (ascPochhammer ℂ (K + 1)).eval s * emRem K w a by ring]
  have hb1 : ‖(1 / 2 : ℂ) * (a : ℂ) ^ (-s)‖ ≤ (1 / 2) * a ^ (-s.re) := by
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos ha0, neg_re]; norm_num
  have hb2 : ‖∑ j ∈ Finset.range K, (ascPochhammer ℂ (j + 1)).eval s * (emPoly (j + 1) 0 : ℂ) *
      (a : ℂ) ^ (-(s + (j : ℂ) + 1))‖ ≤ C_sum * a ^ (-s.re) := by
    refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)).trans_eq
      (Finset.sum_mul _ _ _).symm
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos ha0, neg_re]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ha1
      (by simp only [add_re, natCast_re, one_re]; linarith [Nat.cast_nonneg (α := ℝ) j]))
      (norm_nonneg _)
  have hb3 : ‖(ascPochhammer ℂ (K + 1)).eval s * emRem K w a‖ ≤ C_rem * a ^ (-s.re) := by
    rw [norm_mul]
    have hsum_norm := (summable_emRemTerm K hw ha0).norm
    have hrem : ‖emRem K w a‖ ≤ M * (1 + 1 / (w.re - 1)) * a ^ (-s.re) := by
      have hw1 := Real.rpow_le_rpow_of_exponent_le ha1 (by linarith : -w.re ≤ 1 - w.re)
      have hw2 : a ^ (1 - w.re) ≤ a ^ (-s.re) :=
        Real.rpow_le_rpow_of_exponent_le ha1
          (by have hw_re : w.re = s.re + (K : ℝ) + 1 := by simp [w]
              linarith [Nat.cast_nonneg (α := ℝ) K])
      have hts := ((norm_tsum_le_tsum_norm hsum_norm).trans
        (hsum_norm.tsum_le_tsum (norm_emRemTerm_le hM hM0 (zero_lt_one.trans hw) ha0)
          ((summable_rpow_neg_shift ha0 hw).mul_left M))).trans
        (tsum_mul_left.le.trans (mul_le_mul_of_nonneg_left (tsum_rpow_neg_shift_le hw ha0) hM0))
      have hlin : a ^ (-w.re) + a ^ (1 - w.re) / (w.re - 1) ≤
          (1 + 1 / (w.re - 1)) * a ^ (1 - w.re) := by
        linarith [show a ^ (1 - w.re) + a ^ (1 - w.re) / (w.re - 1) =
          (1 + 1 / (w.re - 1)) * a ^ (1 - w.re) by ring]
      exact (hts.trans ((mul_le_mul_of_nonneg_left hlin hM0).trans_eq (by ring))).trans
        (mul_le_mul_of_nonneg_left hw2 (by positivity))
    exact (mul_le_mul_of_nonneg_left hrem (norm_nonneg _)).trans_eq (by dsimp [C_rem]; ring)
  have hnorm_rhs : ‖s - 1‖ * ‖((a : ℂ) ^ (1 - s) / (s - 1)) * (a : ℂ)⁻¹‖ = a ^ (-s.re) := by
    rw [norm_mul, norm_div, norm_inv, Complex.norm_real, Real.norm_of_nonneg ha0.le,
      norm_cpow_eq_rpow_re_of_pos ha0, sub_re, one_re, ← mul_assoc,
      mul_div_cancel₀ _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hs)),
      ← Real.rpow_neg_one a, ← Real.rpow_add ha0]
    congr 1; ring
  have h1 := norm_sub_le ((1 / 2) * (a : ℂ) ^ (-s) +
    ∑ j ∈ Finset.range K, (ascPochhammer ℂ (j + 1)).eval s * (emPoly (j + 1) 0 : ℂ) *
      (a : ℂ) ^ (-(s + (j : ℂ) + 1)))
    ((ascPochhammer ℂ (K + 1)).eval s * emRem K w a)
  have h2 := norm_add_le ((1 / 2 : ℂ) * (a : ℂ) ^ (-s))
    (∑ j ∈ Finset.range K, (ascPochhammer ℂ (j + 1)).eval s * (emPoly (j + 1) 0 : ℂ) *
      (a : ℂ) ^ (-(s + (j : ℂ) + 1)))
  exact (by dsimp [C_tot]; linarith : _ ≤ C_tot * a ^ (-s.re)).trans_eq
    (by rw [← hnorm_rhs, mul_assoc])

private lemma norm_hurwitzZeta_le_add_of_one_lt_re {s : ℂ} (hs : 1 < s.re) {a : ℝ} (ha : 0 < a) :
    ‖hurwitzZeta s (a : ℂ)‖ ≤ a ^ (-s.re) + a ^ (1 - s.re) / (s.re - 1) := by
  have hα := ne_neg_natCast_of_re_pos (α := (a : ℂ)) (by simpa using ha)
  rw [hurwitzZeta_eq_tsum hs hα]
  refine (norm_tsum_le_tsum_norm (hasSum_hurwitzZeta hs hα).summable.norm).trans
    ((tsum_congr fun n ↦ ?_).le.trans (tsum_rpow_neg_shift_le hs ha))
  rw [one_div, ← cpow_neg, show ((n : ℂ) + (a : ℂ)) = (((n : ℝ) + a : ℝ) : ℂ) by push_cast; rfl,
    norm_cpow_eq_rpow_re_of_pos (by positivity), neg_re]

/-- Explicit upper bound $\|\zeta(s, a)\| \le (1 + \frac{1}{\mathrm{Re}(s) - 1})
a^{1 - \mathrm{Re}(s)}$ for $\mathrm{Re}(s) > 1$ and $a \ge 1$. -/
theorem norm_hurwitzZeta_le_of_one_lt_re {s : ℂ} (hs : 1 < s.re) {a : ℝ} (ha : 1 ≤ a) :
    ‖hurwitzZeta s (a : ℂ)‖ ≤ (1 + 1 / (s.re - 1)) * a ^ (1 - s.re) := by
  have h1 := norm_hurwitzZeta_le_add_of_one_lt_re hs (zero_lt_one.trans_le ha)
  have h2 := Real.rpow_le_rpow_of_exponent_le ha (by linarith : -s.re ≤ 1 - s.re)
  linarith [show a ^ (1 - s.re) + a ^ (1 - s.re) / (s.re - 1) =
    (1 + 1 / (s.re - 1)) * a ^ (1 - s.re) by ring]

/-- Vanishing of $\zeta(s, a)$ as $a \to +\infty$ whenever $\mathrm{Re}(s) > 1$. -/
theorem tendsto_hurwitzZeta_atTop_zero {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun a : ℝ ↦ hurwitzZeta s (a : ℂ)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hdom : Tendsto (fun a : ℝ ↦ (1 + 1 / (s.re - 1)) * a ^ (1 - s.re)) atTop (𝓝 0) := by
    have hpow : Tendsto (fun a : ℝ ↦ a ^ (-(s.re - 1))) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (by linarith)
    simpa [neg_sub] using hpow.const_mul (1 + 1 / (s.re - 1))
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hdom
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with a ha
  exact norm_hurwitzZeta_le_of_one_lt_re hs ha

/-- Absolute summability of the Hurwitz zeta moment series
$\sum_{k=0}^{\infty} k^m \zeta(s, ka + b)$ for $a, b > 0$ and $\mathrm{Re}(s) > m + 2$. -/
theorem summable_pow_mul_hurwitzZeta_add {s : ℂ} (m : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hs : (m : ℝ) + 2 < s.re) :
    Summable (fun k : ℕ ↦ ((k : ℂ) ^ m) * hurwitzZeta s (((k : ℝ) * a + b : ℝ) : ℂ)) := by
  have hs1 : 1 < s.re := by linarith [Nat.cast_nonneg (α := ℝ) m]
  rw [← summable_nat_add_iff 1]
  set C : ℝ := a ^ (-s.re) + a ^ (1 - s.re) / (s.re - 1)
  refine Summable.of_norm_bounded (((summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_rpow.mpr (by linarith : 1 < s.re - (m : ℝ) - 1))).mul_left C)
    fun k ↦ ?_
  set n : ℕ := k + 1
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.succ_pos k
  have hn0 : 0 < (n : ℝ) := zero_lt_one.trans_le hn1
  have hna : 0 < (n : ℝ) * a := mul_pos hn0 ha
  rw [norm_mul, norm_pow, Complex.norm_natCast]
  have hz := norm_hurwitzZeta_le_add_of_one_lt_re hs1 (add_pos hna hb)
  have h1 : ((n : ℝ) * a + b) ^ (-s.re) ≤ a ^ (-s.re) * (n : ℝ) ^ (1 - s.re) :=
    (Real.rpow_le_rpow_of_nonpos hna (by linarith) (by linarith)).trans
      ((by rw [Real.mul_rpow hn0.le ha.le, mul_comm] :
        ((n : ℝ) * a) ^ (-s.re) = a ^ (-s.re) * (n : ℝ) ^ (-s.re)).le.trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith))
          (Real.rpow_nonneg ha.le _)))
  have h2 : ((n : ℝ) * a + b) ^ (1 - s.re) ≤ a ^ (1 - s.re) * (n : ℝ) ^ (1 - s.re) :=
    (Real.rpow_le_rpow_of_nonpos hna (by linarith) (by linarith)).trans_eq
      (by rw [Real.mul_rpow hn0.le ha.le, mul_comm])
  have hz' : ‖hurwitzZeta s (((n : ℝ) * a + b : ℝ) : ℂ)‖ ≤ C * (n : ℝ) ^ (1 - s.re) := by
    have hdiv := div_le_div_of_nonneg_right h2 (by linarith : 0 ≤ s.re - 1)
    linarith [show a ^ (-s.re) * (n : ℝ) ^ (1 - s.re) +
      a ^ (1 - s.re) * (n : ℝ) ^ (1 - s.re) / (s.re - 1) = C * (n : ℝ) ^ (1 - s.re) by
      dsimp [C]; ring]
  refine (mul_le_mul_of_nonneg_left hz' (pow_nonneg hn0.le m)).trans_eq ?_
  rw [← Real.rpow_natCast, show (n : ℝ) ^ (m : ℝ) * (C * (n : ℝ) ^ (1 - s.re)) =
      C * ((n : ℝ) ^ (m : ℝ) * (n : ℝ) ^ (1 - s.re)) by ring, ← Real.rpow_add hn0,
    show (m : ℝ) + (1 - s.re) = -(s.re - (m : ℝ) - 1) by ring, Real.rpow_neg hn0.le, one_div]

end Papers.arxiv_2104_00957
