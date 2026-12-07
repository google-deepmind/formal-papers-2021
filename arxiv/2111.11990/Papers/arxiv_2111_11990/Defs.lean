module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiannis Galanos, "Genericity of a result in
   Nevanlinna Theory", arXiv:2111.11990, https://arxiv.org/abs/2111.11990. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.DiskAlgebra
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import Mathlib.MeasureTheory.Integral.CircleAverage

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Schwarz

/-!
# Foundations for Genericity in the Disk Algebra $A(\mathbb{D})$

This module develops the analytic and measure-theoretic preliminaries for Yiannis Galanos's
paper *"Genericity of a result in Nevanlinna Theory"* (`arXiv:2111.11990v2`), formalized under
standard Lean axioms. It defines the positive part of the real logarithm $\log^+ t$, establishes
its elementary sum and product inequalities (together with a counterexample and sharp repair for
negative real inputs), introduces the open-unit-disk complex derivative on the disk algebra
$A(\mathbb{D})$ with a uniform Cauchy estimate, defines the Nevanlinna characteristic $T(f)(r)$
and Nevanlinna class $N^+$ on $\mathbb{D}$, and studies the arc integral functional
$T_{A,B}(g)(r)$.

## Main declarations

* `Papers.«arxiv-2111.11990».logPlus`: positive logarithm $\log^+ t = \max\{0, \log t\}$ for
  $t > 0$ and $\log^+ t = 0$ for $t \le 0$, with basic API, continuity, and $1$-Lipschitz
  estimates `abs_logPlus_sub_le_of_nonneg` and `abs_logPlus_norm_sub_le`.
* `Papers.«arxiv-2111.11990».logPlus_add_le`,
  `Papers.«arxiv-2111.11990».exists_const_logPlus_add_le`: subadditivity of $\log^+$ up to $\log 2$
  on $[0, \infty)$.
* `Papers.«arxiv-2111.11990».logPlus_mul_counterexample`,
  `Papers.«arxiv-2111.11990».not_forall_logPlus_mul_le`,
  `Papers.«arxiv-2111.11990».logPlus_mul_le`,
  `Papers.«arxiv-2111.11990».logPlus_mul_le_iff`: counterexample on negative reals and sharp
  characterization of $\log^+(st) \le \log^+ s + \log^+ t$.
* `Papers.«arxiv-2111.11990».diskDeriv`,
  `Papers.«arxiv-2111.11990».norm_diskDeriv_sub_le`: complex derivative on $A(\mathbb{D})$ and
  Cauchy bound $\|f'(z) - g'(z)\| \le \frac{2}{1 - \|z\|}\|f - g\|$ on $B(0, 1)$.
* `Papers.«arxiv-2111.11990».nevanlinnaChar`,
  `Papers.«arxiv-2111.11990».InNevanlinnaClass`,
  `Papers.«arxiv-2111.11990».inNevanlinnaClass_of_bounded`,
  `Papers.«arxiv-2111.11990».diskZeroExtend_inNevanlinnaClass`,
  `Papers.«arxiv-2111.11990».inNevanlinnaClass_zero`,
  `Papers.«arxiv-2111.11990».inNevanlinnaClass_add`,
  `Papers.«arxiv-2111.11990».inNevanlinnaClass_smul`: Nevanlinna characteristic $T(f)(r)$,
  bounded-characteristic class $N^+$, inclusion $A(\mathbb{D}) \subseteq N^+$, and
  $\mathbb{C}$-vector space closure of $N^+$.
* `Papers.«arxiv-2111.11990».arcLogDerivIntegral`,
  `Papers.«arxiv-2111.11990».continuous_arcLogDerivIntegral`,
  `Papers.«arxiv-2111.11990».arcLogDerivIntegral_add_smul_le`: arc integral functional
  $T_{A,B}(g)(r)$, continuity in $g \in A(\mathbb{D})$, and linear-combination estimate.

## Source correspondence

* `arXiv:2111.11990v2`, Section 1, Equation (1): `logPlus`, `nevanlinnaChar`,
  `InNevanlinnaClass`, `inNevanlinnaClass_of_bounded`, `diskZeroExtend_inNevanlinnaClass`.
* `arXiv:2111.11990v2`, Section 2, Lemma 2.1(1) and Remark 2.1: `exists_const_logPlus_add_le`,
  `logPlus_add_le`.
* `arXiv:2111.11990v2`, Section 2, Lemma 2.1(2): `logPlus_mul_counterexample`,
  `not_forall_logPlus_mul_le`, `logPlus_mul_le`, `logPlus_mul_le_iff`.
* `arXiv:2111.11990v2`, Section 3, items 1--2, Equation (2), and Remark 3.1:
  `diskDeriv`, `norm_diskDeriv_sub_le`, `arcLogDerivIntegral`,
  `intervalIntegrable_logPlus_norm_diskDeriv`, `arcLogDerivIntegral_nonneg`,
  `continuous_arcLogDerivIntegral`, `arcLogDerivIntegral_add_smul_le`,
  `inNevanlinnaClass_zero`, `inNevanlinnaClass_add`, `inNevanlinnaClass_smul`.
-/

@[expose] public section

open Filter MeasureTheory Metric Real Set
open scoped Topology

namespace Papers.arxiv_2111_11990

section PositiveLogarithm

/-- Positive part of the real logarithm: $\log^+ t = \max\{0, \log t\}$ for $t > 0$ and
$\log^+ t = 0$ for $t \le 0$. -/
noncomputable def logPlus (t : ℝ) : ℝ :=
  if 0 < t then max 0 (Real.log t) else 0

/-- Definitional formula for `logPlus`. -/
lemma logPlus_def (t : ℝ) :
    logPlus t = if 0 < t then max 0 (Real.log t) else 0 :=
  rfl

@[grind =]
lemma logPlus_of_pos {t : ℝ} (ht : 0 < t) :
    logPlus t = max 0 (Real.log t) := by
  rw [logPlus_def, ite_eq_left_iff]
  intro h
  exact absurd ht h

@[grind =]
lemma logPlus_of_nonpos {t : ℝ} (ht : t ≤ 0) :
    logPlus t = 0 := by
  rw [logPlus_def, ite_eq_right_iff]
  intro h
  exact absurd (ht.trans_lt h) (lt_irrefl t)

@[simp, grind =]
lemma logPlus_zero : logPlus 0 = 0 :=
  logPlus_of_nonpos le_rfl

@[simp, grind =]
lemma logPlus_one : logPlus 1 = 0 := by
  rw [logPlus_of_pos zero_lt_one, Real.log_one, max_self]

/-- The positive logarithm `logPlus` is everywhere nonnegative. -/
lemma logPlus_nonneg (t : ℝ) : 0 ≤ logPlus t := by
  by_cases ht : 0 < t
  · rw [logPlus_of_pos ht]
    exact le_max_left 0 _
  · rw [logPlus_of_nonpos (not_lt.mp ht)]

/-- Characterization of when `logPlus t` vanishes. -/
lemma logPlus_eq_zero_iff (t : ℝ) : logPlus t = 0 ↔ t ≤ 1 := by
  by_cases ht : 0 < t
  · rw [logPlus_of_pos ht, max_eq_left_iff, Real.log_nonpos_iff ht.le]
  · have hle : t ≤ 0 := not_lt.mp ht
    rw [logPlus_of_nonpos hle]
    exact iff_of_true rfl (hle.trans zero_le_one)

/-- On $[1, \infty)$, `logPlus t` coincides with `Real.log t`. -/
lemma logPlus_eq_log {t : ℝ} (ht : 1 ≤ t) : logPlus t = Real.log t := by
  rw [logPlus_of_pos (zero_lt_one.trans_le ht), max_eq_right (Real.log_nonneg ht)]

/-- On $[0, \infty)$, `logPlus t` agrees with Mathlib's `Real.posLog t`. -/
lemma logPlus_eq_posLog_of_nonneg {t : ℝ} (ht : 0 ≤ t) : logPlus t = Real.posLog t := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · rw [logPlus_zero, Real.posLog_zero]
  · rw [logPlus_of_pos hpos, Real.posLog_apply]

private lemma logPlus_eq_posLog_max (t : ℝ) : logPlus t = Real.posLog (max 0 t) := by
  rcases le_or_gt t 0 with ht | ht
  · rw [logPlus_of_nonpos ht, max_eq_left ht, Real.posLog_zero]
  · rw [logPlus_of_pos ht, max_eq_right ht.le, Real.posLog_apply]

/-- `logPlus` is monotone on $[0, \infty)$. -/
lemma monotoneOn_logPlus : MonotoneOn logPlus (Set.Ici (0 : ℝ)) := by
  intro s hs t ht hst
  rw [logPlus_eq_posLog_of_nonneg hs, logPlus_eq_posLog_of_nonneg ht]
  exact Real.monotoneOn_posLog (neg_one_lt_zero.le.trans hs) (neg_one_lt_zero.le.trans ht) hst

/-- `logPlus` is globally monotone on $\mathbb{R}$. -/
@[gcongr]
lemma logPlus_le_logPlus {s t : ℝ} (hst : s ≤ t) : logPlus s ≤ logPlus t := by
  rw [logPlus_eq_posLog_max s, logPlus_eq_posLog_max t]
  exact Real.posLog_le_posLog (neg_one_lt_zero.le.trans (le_max_left 0 s))
    (max_le_max_left 0 hst)

/-- `logPlus` is continuous on $\mathbb{R}$. -/
@[fun_prop]
lemma continuous_logPlus : Continuous logPlus := by
  have heq : logPlus = fun t ↦ Real.posLog (max 0 t) := funext logPlus_eq_posLog_max
  rw [heq]
  fun_prop

/-- `logPlus` is $1$-Lipschitz on $[0, \infty)$. -/
lemma abs_logPlus_sub_le_of_nonneg {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    |logPlus s - logPlus t| ≤ |s - t| := by
  wlog hst : s ≤ t generalizing s t
  · simpa [abs_sub_comm] using this ht hs (le_of_not_ge hst)
  rw [abs_of_nonpos (sub_nonpos.mpr (logPlus_le_logPlus hst)),
    abs_of_nonpos (sub_nonpos.mpr hst), neg_sub, neg_sub]
  rcases le_or_gt t 1 with ht1 | ht1
  · rw [(logPlus_eq_zero_iff s).mpr (hst.trans ht1), (logPlus_eq_zero_iff t).mpr ht1, sub_zero]
    exact sub_nonneg.mpr hst
  · rw [logPlus_eq_log ht1.le]
    rcases le_or_gt s 1 with hs1 | hs1
    · rw [(logPlus_eq_zero_iff s).mpr hs1, sub_zero]
      linarith [Real.log_le_sub_one_of_pos (zero_lt_one.trans ht1)]
    · rw [logPlus_eq_log hs1.le]
      have hmv := (convex_Ici (1 : ℝ)).norm_image_sub_le_of_norm_deriv_le (f := Real.log)
        (C := 1)
        (fun x hx ↦ Real.differentiableAt_log (zero_lt_one.trans_le hx).ne')
        (fun x hx ↦ by
          rw [Real.deriv_log, Real.norm_eq_abs,
            abs_of_nonneg (inv_nonneg.mpr (zero_le_one.trans hx))]
          exact inv_le_one_of_one_le₀ hx)
        hs1.le ht1.le
      rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_of_nonneg (sub_nonneg.mpr hst),
        abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (zero_lt_one.trans hs1) hst))] at hmv
      exact hmv

/-- `u ↦ logPlus ‖u‖` is $1$-Lipschitz on $\mathbb{C}$. -/
lemma abs_logPlus_norm_sub_le (u v : ℂ) :
    |logPlus ‖u‖ - logPlus ‖v‖| ≤ ‖u - v‖ :=
  (abs_logPlus_sub_le_of_nonneg (norm_nonneg u) (norm_nonneg v)).trans
    (abs_norm_sub_norm_le u v)

/-- Subadditivity of `logPlus` up to $\log 2$ on $[0, \infty)$. -/
theorem logPlus_add_le {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    logPlus (s + t) ≤ logPlus s + logPlus t + Real.log 2 := by
  rw [logPlus_eq_posLog_of_nonneg (add_nonneg hs ht),
    logPlus_eq_posLog_of_nonneg hs, logPlus_eq_posLog_of_nonneg ht]
  linarith [Real.posLog_add (x := s) (y := t)]

/-- Existence of a uniform additive constant for `logPlus (s + t)` on $[0, \infty)$. -/
theorem exists_const_logPlus_add_le :
    ∃ c : ℝ, ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → logPlus (s + t) ≤ logPlus s + logPlus t + c :=
  ⟨Real.log 2, fun _ _ hs ht ↦ logPlus_add_le hs ht⟩

/-- Counterexample showing `logPlus (s * t) ≤ logPlus s + logPlus t` fails at `s = t = -2`. -/
theorem logPlus_mul_counterexample :
    logPlus (-2 : ℝ) + logPlus (-2 : ℝ) < logPlus ((-2 : ℝ) * (-2)) := by
  have hneg : logPlus (-2 : ℝ) = 0 := logPlus_of_nonpos (by norm_num)
  have hprod : (-2 : ℝ) * (-2) = 4 := by norm_num
  rw [hneg, add_zero, hprod, logPlus_eq_log (by norm_num)]
  exact Real.log_pos (by norm_num)

/-- Disproof of the unrestricted real product inequality for `logPlus`. -/
theorem not_forall_logPlus_mul_le :
    ¬ (∀ s t : ℝ, logPlus (s * t) ≤ logPlus s + logPlus t) :=
  fun h ↦ not_lt_of_ge (h (-2) (-2)) logPlus_mul_counterexample

/-- Subadditivity of `logPlus` under multiplication for nonnegative reals. -/
theorem logPlus_mul_le {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    logPlus (s * t) ≤ logPlus s + logPlus t := by
  rw [logPlus_eq_posLog_of_nonneg (mul_nonneg hs ht),
    logPlus_eq_posLog_of_nonneg hs, logPlus_eq_posLog_of_nonneg ht]
  exact Real.posLog_mul

/-- Exact characterization of when `logPlus (s * t) ≤ logPlus s + logPlus t` holds on
$\mathbb{R}$. -/
theorem logPlus_mul_le_iff (s t : ℝ) :
    logPlus (s * t) ≤ logPlus s + logPlus t ↔ ¬ (s < 0 ∧ t < 0 ∧ 1 < s * t) := by
  constructor
  · intro h ⟨hs, ht, hst⟩
    rw [logPlus_of_nonpos hs.le, logPlus_of_nonpos ht.le, add_zero, logPlus_eq_log hst.le] at h
    exact not_lt_of_ge h (Real.log_pos hst)
  · intro h
    rcases le_or_gt 0 s with hs | hs <;> rcases le_or_gt 0 t with ht | ht
    · exact logPlus_mul_le hs ht
    · rw [logPlus_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hs ht.le)]
      exact add_nonneg (logPlus_nonneg s) (logPlus_nonneg t)
    · rw [logPlus_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hs.le ht)]
      exact add_nonneg (logPlus_nonneg s) (logPlus_nonneg t)
    · have hle : s * t ≤ 1 := not_lt.mp fun hgt ↦ h ⟨hs, ht, hgt⟩
      rw [(logPlus_eq_zero_iff (s * t)).mpr hle]
      exact add_nonneg (logPlus_nonneg s) (logPlus_nonneg t)

private lemma logPlus_norm_add_smul_le (c u v : ℂ) :
    logPlus ‖u + c • v‖ ≤ logPlus ‖u‖ + logPlus ‖v‖ + (logPlus ‖c‖ + Real.log 2) := by
  calc logPlus ‖u + c • v‖
    _ ≤ logPlus (‖u‖ + ‖c‖ * ‖v‖) := by
      refine logPlus_le_logPlus ((norm_add_le u (c • v)).trans_eq ?_)
      rw [norm_smul]
    _ ≤ logPlus ‖u‖ + logPlus (‖c‖ * ‖v‖) + Real.log 2 :=
      logPlus_add_le (norm_nonneg u) (mul_nonneg (norm_nonneg c) (norm_nonneg v))
    _ ≤ logPlus ‖u‖ + (logPlus ‖c‖ + logPlus ‖v‖) + Real.log 2 := by
      gcongr
      exact logPlus_mul_le (norm_nonneg c) (norm_nonneg v)
    _ = logPlus ‖u‖ + logPlus ‖v‖ + (logPlus ‖c‖ + Real.log 2) := by ring

end PositiveLogarithm

section DiskAlgebraDerivative

/-- Complex derivative of an element of `Complex.DiskAlgebra`, computed via its zero extension
`Complex.diskZeroExtend`. -/
noncomputable def diskDeriv (f : Complex.DiskAlgebra) (z : ℂ) : ℂ :=
  deriv (Complex.diskZeroExtend f.1) z

/-- Definitional formula for `diskDeriv`. -/
lemma diskDeriv_def (f : Complex.DiskAlgebra) (z : ℂ) :
    diskDeriv f z = deriv (Complex.diskZeroExtend f.1) z :=
  rfl

/-- The zero extension of `f : Complex.DiskAlgebra` is complex differentiable on
`Metric.ball 0 1`. -/
lemma differentiableOn_diskZeroExtend (f : Complex.DiskAlgebra) :
    DifferentiableOn ℂ (Complex.diskZeroExtend f.1) (Metric.ball (0 : ℂ) 1) :=
  (Complex.mem_diskAlgebra_iff).mp f.2

/-- The zero extension of `f : Complex.DiskAlgebra` is complex differentiable at every point of
`Metric.ball 0 1`. -/
lemma differentiableAt_diskZeroExtend (f : Complex.DiskAlgebra) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    DifferentiableAt ℂ (Complex.diskZeroExtend f.1) z :=
  (differentiableOn_diskZeroExtend f).differentiableAt (Metric.isOpen_ball.mem_nhds hz)

/-- The derivative `diskDeriv f` is complex differentiable on `Metric.ball 0 1`. -/
lemma differentiableOn_diskDeriv (f : Complex.DiskAlgebra) :
    DifferentiableOn ℂ (diskDeriv f) (Metric.ball (0 : ℂ) 1) :=
  (differentiableOn_diskZeroExtend f).deriv Metric.isOpen_ball

/-- The derivative `diskDeriv f` is continuous on `Metric.ball 0 1`. -/
lemma continuousOn_diskDeriv (f : Complex.DiskAlgebra) :
    ContinuousOn (diskDeriv f) (Metric.ball (0 : ℂ) 1) :=
  (differentiableOn_diskDeriv f).continuousOn

/-- If `Complex.diskZeroExtend f.1` agrees with `g` on `Metric.ball 0 1`, then `diskDeriv f`
agrees with `deriv g` on `Metric.ball 0 1`. -/
lemma diskDeriv_eq_deriv_of_eqOn (f : Complex.DiskAlgebra) {g : ℂ → ℂ}
    (h : Set.EqOn (Complex.diskZeroExtend f.1) g (Metric.ball (0 : ℂ) 1))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    diskDeriv f z = deriv g z := by
  rw [diskDeriv_def]
  exact (Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hz) h).deriv_eq

private lemma diskZeroExtend_add (f g : Complex.DiskAlgebra) :
    Complex.diskZeroExtend (f + g).1 =
      Complex.diskZeroExtend f.1 + Complex.diskZeroExtend g.1 := by
  ext w
  by_cases hw : w ∈ Metric.closedBall (0 : ℂ) 1 <;> simp [hw]

private lemma diskZeroExtend_smul (c : ℂ) (f : Complex.DiskAlgebra) :
    Complex.diskZeroExtend (c • f).1 = c • Complex.diskZeroExtend f.1 := by
  ext w
  by_cases hw : w ∈ Metric.closedBall (0 : ℂ) 1 <;> simp [hw]

private lemma diskDeriv_eq_zero_of_notMem_ball (f : Complex.DiskAlgebra) {z : ℂ}
    (hz : z ∉ Metric.ball (0 : ℂ) 1) : diskDeriv f z = 0 := by
  rw [diskDeriv_def]
  by_cases hd : DifferentiableAt ℂ (Complex.diskZeroExtend f.1) z
  · have hz_norm : 1 ≤ ‖z‖ := not_lt.mp (mem_ball_zero_iff.not.mp hz)
    have hz_ne : z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hz_norm)
    let u : ℕ → ℂ := fun n ↦ ((1 + ((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * z
    have hu_norm : ∀ n : ℕ, ‖z‖ < ‖u n‖ := fun n ↦ by
      have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
      dsimp only [u]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact lt_mul_of_one_lt_left (zero_lt_one.trans_le hz_norm) (by linarith)
    have hu_notMem : ∀ n : ℕ, u n ∉ Metric.closedBall (0 : ℂ) 1 := fun n hmem ↦
      not_lt_of_ge (mem_closedBall_zero_iff.mp hmem) (hz_norm.trans_lt (hu_norm n))
    have hu_sub : ∀ n : ℕ, u n - z = (((n : ℝ) + 1)⁻¹ : ℂ) * z := fun n ↦ by
      simp only [u, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_inv,
        Complex.ofReal_natCast]
      ring
    have hu_ne : ∀ n : ℕ, u n ≠ z := fun n h ↦ by
      have h1 := hu_norm n
      rw [h] at h1
      exact lt_irrefl _ h1
    have hu_tendsto : Filter.Tendsto u Filter.atTop (nhdsWithin z {z}ᶜ) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (Filter.Eventually.of_forall hu_ne)
      have h0 : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) Filter.atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.congr fun n ↦ one_div _
      have h1 : Filter.Tendsto (fun n : ℕ ↦ ((1 + ((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)) Filter.atTop
          (𝓝 ((1 : ℝ) : ℂ)) :=
        (Complex.continuous_ofReal.tendsto 1).comp
          (by simpa only [add_zero] using tendsto_const_nhds.add h0)
      simpa [u] using h1.mul_const z
    have hslope : Filter.Tendsto
        (fun n : ℕ ↦ (u n - z)⁻¹ *
          (Complex.diskZeroExtend f.1 (u n) - Complex.diskZeroExtend f.1 z))
        Filter.atTop (𝓝 (deriv (Complex.diskZeroExtend f.1) z)) :=
      (hasDerivAt_iff_tendsto_slope.mp hd.hasDerivAt).comp hu_tendsto
    have hslope' : Filter.Tendsto
        (fun n : ℕ ↦ ((n : ℝ) + 1 : ℂ) * (-z⁻¹ * Complex.diskZeroExtend f.1 z))
        Filter.atTop (𝓝 (deriv (Complex.diskZeroExtend f.1) z)) := by
      refine hslope.congr fun n ↦ ?_
      rw [Complex.diskZeroExtend_of_notMem _ (hu_notMem n), hu_sub n, zero_sub]
      have hn : ((n : ℝ) + 1 : ℂ) ≠ 0 := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_add]
        exact Complex.ofReal_ne_zero.mpr (Nat.cast_add_one_pos n).ne'
      field_simp [hn, hz_ne]
    have hfz : Complex.diskZeroExtend f.1 z = 0 := by
      by_contra hne
      have hc : 0 < ‖-z⁻¹ * Complex.diskZeroExtend f.1 z‖ := by
        rw [norm_pos_iff]
        exact mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hz_ne)) hne
      have hnorm_lim := continuous_norm.continuousAt.tendsto.comp hslope'
      have hdiv : Filter.Tendsto
          (fun n : ℕ ↦ ‖((n : ℝ) + 1 : ℂ) * (-z⁻¹ * Complex.diskZeroExtend f.1 z)‖)
          Filter.atTop Filter.atTop := by
        have hnat : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) Filter.atTop Filter.atTop :=
          tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
        refine (Filter.Tendsto.atTop_mul_const hc hnat).congr fun n ↦ ?_
        have hcast : ((n : ℝ) + 1 : ℂ) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
        rw [hcast]
        simp only [norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
      exact not_tendsto_atTop_of_tendsto_nhds hnorm_lim hdiv
    have h0' : Filter.Tendsto (fun _ : ℕ ↦ (0 : ℂ)) Filter.atTop
        (𝓝 (deriv (Complex.diskZeroExtend f.1) z)) := by
      simpa [hfz] using hslope'
    exact (tendsto_const_nhds_iff.mp h0').symm
  · exact deriv_zero_of_not_differentiableAt hd

@[simp]
lemma diskDeriv_zero (z : ℂ) : diskDeriv 0 z = 0 := by
  have hzero : Complex.diskZeroExtend (0 : Complex.DiskAlgebra).1 = fun _ ↦ 0 := by
    ext w
    by_cases hw : w ∈ Metric.closedBall (0 : ℂ) 1 <;> simp [hw]
  rw [diskDeriv_def, hzero, deriv_const]

/-- Additivity of `diskDeriv`. -/
lemma diskDeriv_add (f g : Complex.DiskAlgebra) (z : ℂ) :
    diskDeriv (f + g) z = diskDeriv f z + diskDeriv g z := by
  by_cases hz : z ∈ Metric.ball (0 : ℂ) 1
  · rw [diskDeriv_def, diskDeriv_def, diskDeriv_def, diskZeroExtend_add]
    exact deriv_add (differentiableAt_diskZeroExtend f hz) (differentiableAt_diskZeroExtend g hz)
  · rw [diskDeriv_eq_zero_of_notMem_ball _ hz, diskDeriv_eq_zero_of_notMem_ball _ hz,
      diskDeriv_eq_zero_of_notMem_ball _ hz, add_zero]

/-- Scalar homogeneity of `diskDeriv`. -/
lemma diskDeriv_smul (c : ℂ) (f : Complex.DiskAlgebra) (z : ℂ) :
    diskDeriv (c • f) z = c • diskDeriv f z := by
  by_cases hz : z ∈ Metric.ball (0 : ℂ) 1
  · rw [diskDeriv_def, diskDeriv_def, diskZeroExtend_smul]
    exact deriv_const_smul c (differentiableAt_diskZeroExtend f hz)
  · rw [diskDeriv_eq_zero_of_notMem_ball _ hz, diskDeriv_eq_zero_of_notMem_ball _ hz, smul_zero]

/-- Subtraction of `diskDeriv`. -/
lemma diskDeriv_sub (f g : Complex.DiskAlgebra) (z : ℂ) :
    diskDeriv (f - g) z = diskDeriv f z - diskDeriv g z := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ g, diskDeriv_add, diskDeriv_smul, neg_one_smul,
    sub_eq_add_neg]

/-- Cauchy derivative estimate on $A(\mathbb{D})$: for $z \in B(0, 1)$,
$\|f'(z) - g'(z)\| \le \frac{2}{1 - \|z\|}\|f - g\|$. -/
theorem norm_diskDeriv_sub_le (f g : Complex.DiskAlgebra) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖diskDeriv f z - diskDeriv g z‖ ≤ (2 / (1 - ‖z‖)) * ‖f - g‖ := by
  set h : Complex.DiskAlgebra := f - g
  have hr : 0 < 1 - ‖z‖ := sub_pos.mpr (mem_ball_zero_iff.mp hz)
  have hsub : Metric.ball z (1 - ‖z‖) ⊆ Metric.ball (0 : ℂ) 1 := by
    intro w hw
    rw [mem_ball_zero_iff]
    calc ‖w‖ = ‖(w - z) + z‖ := by ring_nf
      _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
      _ < (1 - ‖z‖) + ‖z‖ := by gcongr; exact mem_ball_iff_norm.mp hw
      _ = 1 := sub_add_cancel 1 ‖z‖
  have hmaps : Set.MapsTo (Complex.diskZeroExtend h.1) (Metric.ball z (1 - ‖z‖))
      (Metric.closedBall (Complex.diskZeroExtend h.1 z) (2 * ‖h‖)) := by
    intro w _
    rw [mem_closedBall_iff_norm]
    calc ‖Complex.diskZeroExtend h.1 w - Complex.diskZeroExtend h.1 z‖
      _ ≤ ‖Complex.diskZeroExtend h.1 w‖ + ‖Complex.diskZeroExtend h.1 z‖ := norm_sub_le _ _
      _ ≤ ‖h.1‖ + ‖h.1‖ := add_le_add (Complex.norm_diskZeroExtend_le h.1 w)
        (Complex.norm_diskZeroExtend_le h.1 z)
      _ = 2 * ‖h‖ := by change ‖h‖ + ‖h‖ = 2 * ‖h‖; ring
  have hcs := Complex.norm_fderiv_le_div_of_mapsTo_ball
    ((differentiableOn_diskZeroExtend h).mono hsub) hmaps hr
  rw [← diskDeriv_sub f g z, diskDeriv_def, norm_deriv_eq_norm_fderiv]
  exact hcs.trans_eq (by ring)

end DiskAlgebraDerivative

section NevanlinnaCharacteristic

private lemma circle_point_mem_ball {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (θ : ℝ) :
    (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
    Complex.norm_exp_ofReal_mul_I, mul_one]
  exact hr1

/-- Nevanlinna characteristic function
$T(f)(r) = \frac{1}{2\pi} \int_0^{2\pi} \log^+ |f(r e^{i\theta})| \, d\theta$. -/
noncomputable def nevanlinnaChar (f : ℂ → ℂ) (r : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ *
    ∫ θ in (0 : ℝ)..2 * Real.pi, logPlus ‖f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖

/-- Definitional formula for `nevanlinnaChar`. -/
lemma nevanlinnaChar_def (f : ℂ → ℂ) (r : ℝ) :
    nevanlinnaChar f r =
      (2 * Real.pi)⁻¹ *
        ∫ θ in (0 : ℝ)..2 * Real.pi,
          logPlus ‖f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ :=
  rfl

/-- The Nevanlinna characteristic `nevanlinnaChar f r` is nonnegative. -/
lemma nevanlinnaChar_nonneg (f : ℂ → ℂ) (r : ℝ) : 0 ≤ nevanlinnaChar f r := by
  rw [nevanlinnaChar_def]
  exact mul_nonneg (inv_nonneg.mpr Real.two_pi_pos.le)
    (intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ logPlus_nonneg _)

/-- Representation of `nevanlinnaChar f r` as `Real.circleAverage (fun z ↦ logPlus ‖f z‖) 0 r`. -/
lemma nevanlinnaChar_eq_circleAverage (f : ℂ → ℂ) (r : ℝ) :
    nevanlinnaChar f r = Real.circleAverage (fun z ↦ logPlus ‖f z‖) 0 r := by
  rw [nevanlinnaChar_def, Real.circleAverage_def, smul_eq_mul]
  simp [circleMap]

/-- The Nevanlinna class $N^+$ on the open unit disk: holomorphic functions $f$ on $B(0, 1)$ of
bounded characteristic $\sup_{0 < r < 1} T(f)(r) < \infty$. -/
def InNevanlinnaClass (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) ∧
    BddAbove (nevanlinnaChar f '' Set.Ioo (0 : ℝ) 1)

/-- Definitional unfolding of `InNevanlinnaClass`. -/
lemma inNevanlinnaClass_def (f : ℂ → ℂ) :
    InNevanlinnaClass f ↔
      DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) ∧
        BddAbove (nevanlinnaChar f '' Set.Ioo (0 : ℝ) 1) :=
  Iff.rfl

@[simp]
lemma inNevanlinnaClass_iff (f : ℂ → ℂ) :
    InNevanlinnaClass f ↔
      DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) ∧
        ∃ M : ℝ, ∀ r ∈ Set.Ioo (0 : ℝ) 1, nevanlinnaChar f r ≤ M := by
  rw [inNevanlinnaClass_def]
  refine and_congr_right fun _ ↦ ?_
  exact ⟨fun ⟨M, hM⟩ ↦ ⟨M, fun r hr ↦ hM ⟨r, hr, rfl⟩⟩,
    fun ⟨M, hM⟩ ↦ ⟨M, by rintro _ ⟨r, hr, rfl⟩; exact hM r hr⟩⟩

private lemma intervalIntegrable_logPlus_norm_circle {f : ℂ → ℂ}
    (hf : ContinuousOn f (Metric.ball (0 : ℂ) 1)) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (a b : ℝ) :
    IntervalIntegrable
      (fun θ : ℝ ↦ logPlus ‖f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖)
      MeasureTheory.volume a b := by
  have hpath : Continuous (fun θ : ℝ ↦ (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
    fun_prop
  have hcomp : Continuous (fun θ : ℝ ↦ f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) :=
    hf.comp_continuous hpath fun θ ↦ circle_point_mem_ball hr.1.le hr.2 θ
  exact (continuous_logPlus.comp hcomp.norm).intervalIntegrable a b

/-- Every bounded holomorphic function on $B(0, 1)$ belongs to the Nevanlinna class $N^+$. -/
theorem inNevanlinnaClass_of_bounded {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    {M : ℝ} (hM : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ M) :
    InNevanlinnaClass f := by
  rw [inNevanlinnaClass_iff]
  refine ⟨hf, logPlus M, fun r hr ↦ ?_⟩
  rw [nevanlinnaChar_def]
  have hint := intervalIntegrable_logPlus_norm_circle hf.continuousOn hr 0 (2 * Real.pi)
  have hmono :
      ∫ θ in (0 : ℝ)..2 * Real.pi, logPlus ‖f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤
        ∫ _ in (0 : ℝ)..2 * Real.pi, logPlus M := by
    refine intervalIntegral.integral_mono_on Real.two_pi_pos.le hint intervalIntegrable_const
      fun θ _ ↦ ?_
    exact logPlus_le_logPlus (hM _ (circle_point_mem_ball hr.1.le hr.2 θ))
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
  calc (2 * Real.pi)⁻¹ *
        ∫ θ in (0 : ℝ)..2 * Real.pi, logPlus ‖f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖
    _ ≤ (2 * Real.pi)⁻¹ * ((2 * Real.pi) * logPlus M) := by
      gcongr
    _ = logPlus M := by
      rw [← mul_assoc, inv_mul_cancel₀ Real.two_pi_pos.ne', one_mul]

/-- Inclusion $A(\mathbb{D}) \subseteq N^+$: the zero extension of any element of
`Complex.DiskAlgebra` belongs to `InNevanlinnaClass`. -/
theorem diskZeroExtend_inNevanlinnaClass (f : Complex.DiskAlgebra) :
    InNevanlinnaClass (Complex.diskZeroExtend f.1) :=
  inNevanlinnaClass_of_bounded (differentiableOn_diskZeroExtend f) fun z _ ↦
    Complex.norm_diskZeroExtend_le f.1 z

/-- The zero function belongs to $N^+$. -/
theorem inNevanlinnaClass_zero : InNevanlinnaClass (0 : ℂ → ℂ) :=
  inNevanlinnaClass_of_bounded (differentiableOn_const 0) (M := 0) fun _ _ ↦ by simp

private lemma nevanlinnaChar_add_smul_le {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hg : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1))
    (c : ℂ) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    nevanlinnaChar (f + c • g) r ≤
      nevanlinnaChar f r + nevanlinnaChar g r + (logPlus ‖c‖ + Real.log 2) := by
  have hf_int := intervalIntegrable_logPlus_norm_circle hf.continuousOn hr 0 (2 * Real.pi)
  have hg_int := intervalIntegrable_logPlus_norm_circle hg.continuousOn hr 0 (2 * Real.pi)
  have hfg_int := intervalIntegrable_logPlus_norm_circle
    (hf.add (hg.const_smul c)).continuousOn hr 0 (2 * Real.pi)
  have hmono :
      ∫ θ in (0 : ℝ)..2 * Real.pi,
          logPlus ‖(f + c • g) ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤
        ∫ θ in (0 : ℝ)..2 * Real.pi,
          (logPlus ‖f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ +
            logPlus ‖g ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ +
            (logPlus ‖c‖ + Real.log 2)) := by
    refine intervalIntegral.integral_mono_on Real.two_pi_pos.le hfg_int
      ((hf_int.add hg_int).add intervalIntegrable_const) fun θ _ ↦ ?_
    exact logPlus_norm_add_smul_le c _ _
  have hrhs :
      ∫ θ in (0 : ℝ)..2 * Real.pi,
          (logPlus ‖f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ +
            logPlus ‖g ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ +
            (logPlus ‖c‖ + Real.log 2)) =
        (∫ θ in (0 : ℝ)..2 * Real.pi,
            logPlus ‖f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖) +
          (∫ θ in (0 : ℝ)..2 * Real.pi,
            logPlus ‖g ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖) +
          (2 * Real.pi) * (logPlus ‖c‖ + Real.log 2) := by
    rw [intervalIntegral.integral_add (hf_int.add hg_int) intervalIntegrable_const,
      intervalIntegral.integral_add hf_int hg_int, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul]
  rw [hrhs] at hmono
  calc nevanlinnaChar (f + c • g) r
    _ ≤ (2 * Real.pi)⁻¹ *
          ((∫ θ in (0 : ℝ)..2 * Real.pi,
              logPlus ‖f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖) +
            (∫ θ in (0 : ℝ)..2 * Real.pi,
              logPlus ‖g ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖) +
            (2 * Real.pi) * (logPlus ‖c‖ + Real.log 2)) := by
      rw [nevanlinnaChar_def]
      gcongr
    _ = nevanlinnaChar f r + nevanlinnaChar g r + (logPlus ‖c‖ + Real.log 2) := by
      rw [nevanlinnaChar_def, nevanlinnaChar_def, mul_add, mul_add, ← mul_assoc,
        inv_mul_cancel₀ Real.two_pi_pos.ne', one_mul]

/-- The Nevanlinna class $N^+$ is closed under pointwise addition. -/
theorem inNevanlinnaClass_add {f g : ℂ → ℂ}
    (hf : InNevanlinnaClass f) (hg : InNevanlinnaClass g) :
    InNevanlinnaClass (f + g) := by
  rw [inNevanlinnaClass_iff] at hf hg ⊢
  obtain ⟨hf_diff, Mf, hMf⟩ := hf
  obtain ⟨hg_diff, Mg, hMg⟩ := hg
  refine ⟨hf_diff.add hg_diff, Mf + Mg + Real.log 2, fun r hr ↦ ?_⟩
  have h1 : f + g = f + (1 : ℂ) • g := by ext z; simp
  rw [h1]
  have hbound := nevanlinnaChar_add_smul_le hf_diff hg_diff 1 hr
  simp only [norm_one, logPlus_one, zero_add] at hbound
  linarith [hMf r hr, hMg r hr]

/-- The Nevanlinna class $N^+$ is closed under complex scalar multiplication. -/
theorem inNevanlinnaClass_smul (c : ℂ) {f : ℂ → ℂ}
    (hf : InNevanlinnaClass f) :
    InNevanlinnaClass (c • f) := by
  rw [inNevanlinnaClass_iff] at hf ⊢
  obtain ⟨hf_diff, Mf, hMf⟩ := hf
  refine ⟨hf_diff.const_smul c, Mf + (logPlus ‖c‖ + Real.log 2), fun r hr ↦ ?_⟩
  have h1 : c • f = (0 : ℂ → ℂ) + c • f := by ext z; simp
  rw [h1]
  have hzero_diff : DifferentiableOn ℂ (0 : ℂ → ℂ) (Metric.ball (0 : ℂ) 1) :=
    differentiableOn_const 0
  have hbound := nevanlinnaChar_add_smul_le hzero_diff hf_diff c hr
  have hzero : nevanlinnaChar (0 : ℂ → ℂ) r = 0 := by
    simp [nevanlinnaChar_def]
  rw [hzero, zero_add] at hbound
  rw [zero_add]
  linarith [hMf r hr]

end NevanlinnaCharacteristic

section ArcLogDerivIntegral

/-- Arc integral functional
$T_{A,B}(g)(r) = \int_A^B \log^+ |g'(r e^{i\theta})| \, d\theta$ for $g \in A(\mathbb{D})$. -/
noncomputable def arcLogDerivIntegral (A B : ℝ) (g : Complex.DiskAlgebra) (r : ℝ) : ℝ :=
  ∫ θ in A..B, logPlus ‖diskDeriv g ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖

/-- Definitional formula for `arcLogDerivIntegral`. -/
lemma arcLogDerivIntegral_def (A B : ℝ) (g : Complex.DiskAlgebra) (r : ℝ) :
    arcLogDerivIntegral A B g r =
      ∫ θ in A..B, logPlus ‖diskDeriv g ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ :=
  rfl

/-- Integrability of $\theta \mapsto \log^+ \|g'(r e^{i\theta})\|$ on any interval $A..B$ for
$g \in A(\mathbb{D})$ and $r \in (0, 1)$. -/
lemma intervalIntegrable_logPlus_norm_diskDeriv (A B : ℝ) (g : Complex.DiskAlgebra)
    {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    IntervalIntegrable
      (fun θ : ℝ ↦ logPlus ‖diskDeriv g ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖)
      MeasureTheory.volume A B :=
  intervalIntegrable_logPlus_norm_circle (continuousOn_diskDeriv g) hr A B

/-- Nonnegativity of `arcLogDerivIntegral A B g r` when $A \le B$. -/
lemma arcLogDerivIntegral_nonneg {A B : ℝ} (hAB : A ≤ B) (g : Complex.DiskAlgebra) (r : ℝ) :
    0 ≤ arcLogDerivIntegral A B g r := by
  rw [arcLogDerivIntegral_def]
  exact intervalIntegral.integral_nonneg hAB fun _ _ ↦ logPlus_nonneg _

/-- For fixed $A < B$ and $r \in (0, 1)$, the map $g \mapsto T_{A,B}(g)(r)$ is continuous on
$A(\mathbb{D})$. -/
theorem continuous_arcLogDerivIntegral {A B : ℝ} (hAB : A < B) {r : ℝ}
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    Continuous (fun g : Complex.DiskAlgebra ↦ arcLogDerivIntegral A B g r) := by
  rw [Metric.continuous_iff]
  intro g ε hε
  set C : ℝ := (B - A) * (2 / (1 - r))
  have hC : 0 < C := mul_pos (sub_pos.mpr hAB) (div_pos zero_lt_two (sub_pos.mpr hr.2))
  refine ⟨ε / C, div_pos hε hC, fun h hdist ↦ ?_⟩
  rw [Real.dist_eq, arcLogDerivIntegral_def, arcLogDerivIntegral_def]
  have hg_int := intervalIntegrable_logPlus_norm_diskDeriv A B g hr
  have hh_int := intervalIntegrable_logPlus_norm_diskDeriv A B h hr
  rw [← intervalIntegral.integral_sub hh_int hg_int]
  have hpt : ∀ θ ∈ Set.Icc A B,
      ‖logPlus ‖diskDeriv h ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ -
        logPlus ‖diskDeriv g ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖‖ ≤
        (2 / (1 - r)) * ‖h - g‖ := by
    intro θ _
    set z : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    have hz : z ∈ Metric.ball (0 : ℂ) 1 := circle_point_mem_ball hr.1.le hr.2 θ
    have hznorm : ‖z‖ = r := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    rw [Real.norm_eq_abs]
    calc |logPlus ‖diskDeriv h z‖ - logPlus ‖diskDeriv g z‖|
      _ ≤ ‖diskDeriv h z - diskDeriv g z‖ := abs_logPlus_norm_sub_le _ _
      _ ≤ (2 / (1 - ‖z‖)) * ‖h - g‖ := norm_diskDeriv_sub_le h g hz
      _ = (2 / (1 - r)) * ‖h - g‖ := by rw [hznorm]
  have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const
    fun θ hθ ↦ hpt θ (Ioc_subset_Icc_self ((uIoc_of_le hAB.le).symm ▸ hθ))
  rw [Real.norm_eq_abs] at hint_le
  calc |∫ θ in A..B,
          (logPlus ‖diskDeriv h ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ -
            logPlus ‖diskDeriv g ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖)|
    _ ≤ (2 / (1 - r)) * ‖h - g‖ * |B - A| := hint_le
    _ = C * dist h g := by
      rw [abs_of_pos (sub_pos.mpr hAB), dist_eq_norm]
      ring
    _ < C * (ε / C) := mul_lt_mul_of_pos_left hdist hC
    _ = ε := mul_div_cancel₀ ε hC.ne'

/-- Arc integral bound for linear combinations in $A(\mathbb{D})$: for $A \le B$ and
$r \in (0, 1)$,
$T_{A,B}(g + c h)(r) \le T_{A,B}(g)(r) + T_{A,B}(h)(r) + (B - A)(\log^+ \|c\| + \log 2)$. -/
theorem arcLogDerivIntegral_add_smul_le {A B : ℝ} (hAB : A ≤ B)
    (g h : Complex.DiskAlgebra) (c : ℂ) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    arcLogDerivIntegral A B (g + c • h) r ≤
      arcLogDerivIntegral A B g r + arcLogDerivIntegral A B h r +
        (B - A) * (logPlus ‖c‖ + Real.log 2) := by
  have hg_int := intervalIntegrable_logPlus_norm_diskDeriv A B g hr
  have hh_int := intervalIntegrable_logPlus_norm_diskDeriv A B h hr
  have hgh_int := intervalIntegrable_logPlus_norm_diskDeriv A B (g + c • h) hr
  have hmono :
      ∫ θ in A..B,
          logPlus ‖diskDeriv (g + c • h) ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤
        ∫ θ in A..B,
          (logPlus ‖diskDeriv g ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ +
            logPlus ‖diskDeriv h ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ +
            (logPlus ‖c‖ + Real.log 2)) := by
    refine intervalIntegral.integral_mono_on hAB hgh_int
      ((hg_int.add hh_int).add intervalIntegrable_const) fun θ _ ↦ ?_
    rw [diskDeriv_add, diskDeriv_smul]
    exact logPlus_norm_add_smul_le c _ _
  have hrhs :
      ∫ θ in A..B,
          (logPlus ‖diskDeriv g ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ +
            logPlus ‖diskDeriv h ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ +
            (logPlus ‖c‖ + Real.log 2)) =
        arcLogDerivIntegral A B g r + arcLogDerivIntegral A B h r +
          (B - A) * (logPlus ‖c‖ + Real.log 2) := by
    rw [intervalIntegral.integral_add (hg_int.add hh_int) intervalIntegrable_const,
      intervalIntegral.integral_add hg_int hh_int, intervalIntegral.integral_const, smul_eq_mul,
      arcLogDerivIntegral_def, arcLogDerivIntegral_def]
  simpa only [arcLogDerivIntegral_def, hrhs] using hmono

end ArcLogDerivIntegral

end Papers.arxiv_2111_11990
