module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helmut Prodinger, "Weighted unary-binary
   trees, Hex-trees, marked ordered trees, and related structures", arXiv:2106.14782 (v2),
   https://arxiv.org/abs/2106.14782. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Analytic.DeltaTransfer
public import PaperLib.Combinatorics.Analytic.SingularityTransfer
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Papers.arxiv_2106_14782.UnaryBinaryRegister

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Analytic Continuation and Tree-Count Singularity Analysis

Formalization of the $\Delta$-domain analytic continuation and tree-count singularity analysis from
Section 3 (*Asymptotics*, lines 525–605) of Helmut Prodinger, *"Weighted unary-binary trees,
Hex-trees, marked ordered trees, and related structures"* (`arXiv:2106.14782v2`, text revision
August 16, 2021), under standard Lean axioms:
1. Analytic jet homomorphism `analyticJetAtZero` and explicit global $\Delta$-domain continuation
   `analyticUBParam a z` of `unaryBinaryParam ℂ a` onto a Flajolet–Odlyzko $\Delta$-domain around
   the dominant singularity $\rho_a = (a + 4)^{-1}$, satisfying `‖analyticUBParam a z‖ < 1`
   throughout the $\Delta$-domain.
2. Asymptotic enumeration `unaryBinaryCount_isEquivalent` (`main.tex:542–544`) and subleading
   $O(n^{-2} (a + 4)^n)$ remainder `unaryBinaryCount_sub_sqrtOneSubCoeff_isBigO`:
   $$[z^n] N_a(z) \sim \frac{(a + 4)^{n + 1/2}}{2\sqrt{\pi}\, n^{3/2}}.$$
3. Exact harmonic formula `sqrtLogCoeff_eq_harmonic` and asymptotic expansion
   `sqrtLogCoeff_asymptotic` (`main.tex:599`) for $[z^n]\bigl(\sqrt{1 - z}\,\log(1 - z)\bigr)$.

## Main declarations

* `Papers.arxiv_2106_14782.analyticJetAtZero`,
  `Papers.arxiv_2106_14782.ubRadius`,
  `Papers.arxiv_2106_14782.ubDeltaOuter`,
  `Papers.arxiv_2106_14782.ubDeltaAngle`,
  `Papers.arxiv_2106_14782.analyticUBParam`,
  `Papers.arxiv_2106_14782.unaryBinaryCount_isEquivalent`,
  `Papers.arxiv_2106_14782.unaryBinaryCount_sub_sqrtOneSubCoeff_isBigO`.
* `Papers.arxiv_2106_14782.sqrtOneSubCoeff`,
  `Papers.arxiv_2106_14782.sqrtLogCoeff`,
  `Papers.arxiv_2106_14782.sqrtLogCoeff_eq_harmonic`,
  `Papers.arxiv_2106_14782.sqrtLogCoeff_asymptotic`.

## Source correspondence

Anchored to Section 3 (*Asymptotics*, lines 525–605) of
`main.tex`:
* Tree count asymptotics (lines 530–545): `unaryBinaryCount_isEquivalent`,
  `unaryBinaryCount_sub_sqrtOneSubCoeff_isBigO`.
* Logarithmic-square-root coefficient formula (lines 597–600): `sqrtLogCoeff_eq_harmonic`,
  `sqrtLogCoeff_asymptotic`.

## Formalization Notes

None in the tree-count and $\sqrt{1 - z}\log(1 - z)$ expansions covered by this module.
-/

public section

namespace Papers.arxiv_2106_14782

open Asymptotics Combinatorics.Analytic Filter Finset MeasureTheory PowerSeries Set
open scoped Topology Real ComplexConjugate Asymptotics

/-! ### Formal Taylor jet at `0` -/

/-- Formal power series of normalized iterated derivatives `iteratedDeriv n f 0 / n!` at `0`. -/
noncomputable def analyticJetAtZero (f : ℂ → ℂ) : ℂ⟦X⟧ :=
  PowerSeries.mk fun n ↦ iteratedDeriv n f 0 / (n.factorial : ℂ)

/-- Coefficient formula for `analyticJetAtZero`. -/
@[simp]
theorem coeff_analyticJetAtZero (f : ℂ → ℂ) (n : ℕ) :
    coeff n (analyticJetAtZero f) = iteratedDeriv n f 0 / (n.factorial : ℂ) := by
  rw [analyticJetAtZero, coeff_mk]

/-- Constant coefficient of `analyticJetAtZero f` equals `f 0`. -/
@[simp]
theorem constantCoeff_analyticJetAtZero (f : ℂ → ℂ) :
    constantCoeff (analyticJetAtZero f) = f 0 := by
  rw [← coeff_zero_eq_constantCoeff, coeff_analyticJetAtZero, iteratedDeriv_zero,
    Nat.factorial_zero, Nat.cast_one, div_one]

theorem analyticJetAtZero_congr {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 0] g) :
    analyticJetAtZero f = analyticJetAtZero g := by
  ext n; simp [h.iteratedDeriv_eq n]

theorem analyticJetAtZero_const (c : ℂ) :
    analyticJetAtZero (fun _ ↦ c) = PowerSeries.C c := by
  ext (_ | n)
  · simp
  · rw [coeff_analyticJetAtZero, iteratedDeriv_const, coeff_succ_C]; simp

theorem analyticJetAtZero_one : analyticJetAtZero (fun _ ↦ (1 : ℂ)) = 1 := by
  simpa using analyticJetAtZero_const 1

theorem analyticJetAtZero_id : analyticJetAtZero (fun z : ℂ ↦ z) = X := by
  ext n
  rw [coeff_analyticJetAtZero, coeff_X]
  rcases n with _ | _ | n
  · simp
  · simp [iteratedDeriv_succ, deriv_id'']
  · rw [iteratedDeriv_succ', deriv_id'', iteratedDeriv_const]; simp

theorem analyticJetAtZero_const_mul (c : ℂ) (f : ℂ → ℂ) :
    analyticJetAtZero (fun z ↦ c * f z) = PowerSeries.C c * analyticJetAtZero f := by
  ext n
  rw [coeff_analyticJetAtZero, coeff_C_mul, coeff_analyticJetAtZero,
    iteratedDeriv_const_mul_field, mul_div_assoc]

theorem analyticJetAtZero_add {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    analyticJetAtZero (fun z ↦ f z + g z) = analyticJetAtZero f + analyticJetAtZero g := by
  ext n
  rw [coeff_analyticJetAtZero, map_add, coeff_analyticJetAtZero, coeff_analyticJetAtZero]
  have h := iteratedDeriv_add (n := n) (hf.contDiffAt.of_le le_top) (hg.contDiffAt.of_le le_top)
  change iteratedDeriv n (f + g) 0 / _ = _
  rw [h, add_div]

theorem analyticJetAtZero_sub {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    analyticJetAtZero (fun z ↦ f z - g z) = analyticJetAtZero f - analyticJetAtZero g := by
  ext n
  rw [coeff_analyticJetAtZero, map_sub, coeff_analyticJetAtZero, coeff_analyticJetAtZero]
  have h := iteratedDeriv_sub (n := n) (hf.contDiffAt.of_le le_top) (hg.contDiffAt.of_le le_top)
  change iteratedDeriv n (f - g) 0 / _ = _
  rw [h, sub_div]

theorem analyticJetAtZero_mul {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    analyticJetAtZero (fun z ↦ f z * g z) = analyticJetAtZero f * analyticJetAtZero g := by
  ext n
  rw [coeff_analyticJetAtZero, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have h := iteratedDeriv_mul (n := n) (hf.contDiffAt.of_le le_top) (hg.contDiffAt.of_le le_top)
  change iteratedDeriv n (f * g) 0 / (n.factorial : ℂ) = _
  rw [h, Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [coeff_analyticJetAtZero, coeff_analyticJetAtZero]
  have hkle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hch :
      (n.choose k : ℂ) * (k.factorial : ℂ) * ((n - k).factorial : ℂ) = (n.factorial : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkle
  have hfn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hfk : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hfnk : ((n - k).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (n - k).factorial_ne_zero
  field_simp
  linear_combination iteratedDeriv k f 0 * iteratedDeriv (n - k) g 0 * hch

theorem analyticJetAtZero_pow {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (m : ℕ) :
    analyticJetAtZero (fun z ↦ f z ^ m) = analyticJetAtZero f ^ m := by
  induction m with
  | zero => simpa using analyticJetAtZero_one
  | succ m ih =>
    have hfm : AnalyticAt ℂ (fun z ↦ f z ^ m) 0 := hf.pow m
    have hpow : (fun z ↦ f z ^ (m + 1)) = fun z ↦ f z ^ m * f z := by ext z; rw [pow_succ]
    rw [hpow, analyticJetAtZero_mul hfm hf, ih, pow_succ]

/-! ### Global $\Delta$-domain continuation of `unaryBinaryParam` -/

/-- Dominant radius of convergence $\rho_a = (a + 4)^{-1}$ of `unaryBinarySeries` and
`unaryBinaryParam`. -/
noncomputable def ubRadius (a : ℕ) : ℝ := ((a + 4 : ℝ))⁻¹

theorem ubRadius_def (a : ℕ) : ubRadius a = ((a + 4 : ℝ))⁻¹ := by rfl

theorem ubRadius_pos (a : ℕ) : 0 < ubRadius a := by unfold ubRadius; positivity

theorem ubRadius_ne_zero (a : ℕ) : (ubRadius a : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (ubRadius_pos a).ne'

/-- Outer relative radius $R_a = 1 + \frac{1}{(a + 1)(a + 4)} > 1$ for the $\Delta$-domain of
`analyticUBParam a`. -/
noncomputable def ubDeltaOuter (a : ℕ) : ℝ :=
  1 + 1 / (((a : ℝ) + 1) * ((a : ℝ) + 4))

theorem ubDeltaOuter_def (a : ℕ) :
    ubDeltaOuter a = 1 + 1 / (((a : ℝ) + 1) * ((a : ℝ) + 4)) := by rfl

theorem one_lt_ubDeltaOuter (a : ℕ) : 1 < ubDeltaOuter a := by
  unfold ubDeltaOuter; linarith [show (0 : ℝ) < 1 / (((a : ℝ) + 1) * ((a : ℝ) + 4)) by positivity]

/-- Half-angle $\varphi_a \in (0, \pi / 2)$ on which `‖analyticUBParam a z‖ < 1` holds globally
across `rescaledDeltaDomain (ubRadius a) (ubDeltaAngle a) (ubDeltaOuter a)`. -/
noncomputable def ubDeltaAngle (a : ℕ) : ℝ :=
  Real.arccos (3 / (4 * ((a : ℝ) + 4) + 4 * ((a : ℝ) + 1)))

theorem ubDeltaAngle_def (a : ℕ) :
    ubDeltaAngle a = Real.arccos (3 / (4 * ((a : ℝ) + 4) + 4 * ((a : ℝ) + 1))) := by rfl

theorem ubDeltaAngle_pos (a : ℕ) : 0 < ubDeltaAngle a := by
  unfold ubDeltaAngle
  rw [Real.arccos_pos]
  have hd : (0 : ℝ) < 4 * ((a : ℝ) + 4) + 4 * ((a : ℝ) + 1) := by positivity
  rw [div_lt_one hd]
  linarith

theorem ubDeltaAngle_lt_pi_div_two (a : ℕ) : ubDeltaAngle a < Real.pi / 2 := by
  unfold ubDeltaAngle
  rw [← Real.arccos_zero]
  exact Real.arccos_lt_arccos (by norm_num) (by positivity)
    ((div_le_one (by positivity)).mpr (by linarith))

/-- Explicit complex continuation of `unaryBinaryParam ℂ a`:
$$u_a(z) = \frac{\sqrt{1 - a z} - \sqrt{1 - (a + 4) z}}{\sqrt{1 - a z} + \sqrt{1 - (a + 4) z}}.$$ -/
noncomputable def analyticUBParam (a : ℕ) (z : ℂ) : ℂ :=
  ((1 - (a : ℂ) * z) ^ (1 / 2 : ℂ) - (1 - ((a : ℂ) + 4) * z) ^ (1 / 2 : ℂ)) /
    ((1 - (a : ℂ) * z) ^ (1 / 2 : ℂ) + (1 - ((a : ℂ) + 4) * z) ^ (1 / 2 : ℂ))

theorem analyticUBParam_def (a : ℕ) (z : ℂ) :
    analyticUBParam a z =
      ((1 - (a : ℂ) * z) ^ (1 / 2 : ℂ) - (1 - ((a : ℂ) + 4) * z) ^ (1 / 2 : ℂ)) /
        ((1 - (a : ℂ) * z) ^ (1 / 2 : ℂ) + (1 - ((a : ℂ) + 4) * z) ^ (1 / 2 : ℂ)) := by rfl

private lemma cpow_half_re_pos_and_sq {w : ℂ} (hw : w ∈ Complex.slitPlane) :
    0 < (w ^ (1 / 2 : ℂ)).re ∧
      (w ^ (1 / 2 : ℂ)) ^ 2 = w ∧
      2 * (w ^ (1 / 2 : ℂ)).re ^ 2 = ‖w‖ + w.re ∧
      2 * (w ^ (1 / 2 : ℂ)).im ^ 2 = ‖w‖ - w.re := by
  have hw0 : w ≠ 0 := Complex.slitPlane_ne_zero hw
  have harg_ne_pi : w.arg ≠ Real.pi := by
    intro h
    rw [Complex.arg_eq_pi_iff] at h
    rcases Complex.mem_slitPlane_iff.mp hw with hre | him
    · linarith [h.1]
    · exact him h.2
  have harg_lt : w.arg < Real.pi := (Complex.arg_le_pi w).lt_of_ne harg_ne_pi
  have harg_gt : -Real.pi < w.arg := Complex.neg_pi_lt_arg w
  have him_log : (Complex.log w * (1 / 2 : ℂ)).im = w.arg / 2 := by
    have hl : Complex.log w = (Real.log ‖w‖ : ℂ) + (w.arg : ℂ) * Complex.I := by
      rw [← Complex.log_re, ← Complex.log_im, Complex.re_add_im]
    rw [hl]
    have hrew : ((Real.log ‖w‖ : ℂ) + (w.arg : ℂ) * Complex.I) * (1 / 2 : ℂ) =
        ((Real.log ‖w‖ / 2 : ℝ) : ℂ) + ((w.arg / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hrew, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, Complex.ofReal_im, Complex.I_re]
    ring
  set u := w ^ (1 / 2 : ℂ)
  have hu_sq : u ^ 2 = w := by
    dsimp [u]
    rw [← Complex.cpow_natCast, ← Complex.cpow_mul]
    · norm_num
    · rw [him_log]; linarith
    · rw [him_log]; linarith
  have hu_re_pos : 0 < u.re := by
    dsimp [u]
    rw [Complex.cpow_def_of_ne_zero hw0]
    have hlog : Complex.log w * (1 / 2 : ℂ) =
        ((Real.log ‖w‖ / 2 : ℝ) : ℂ) + ((w.arg / 2 : ℝ) : ℂ) * Complex.I := by
      have hl : Complex.log w = (Real.log ‖w‖ : ℂ) + (w.arg : ℂ) * Complex.I := by
        rw [← Complex.log_re, ← Complex.log_im, Complex.re_add_im]
      rw [hl]; push_cast; ring
    rw [hlog, Complex.exp_add_mul_I]
    have hre_exp : (Complex.exp ((Real.log ‖w‖ / 2 : ℝ) : ℂ) *
        (Complex.cos ((w.arg / 2 : ℝ) : ℂ) +
          Complex.sin ((w.arg / 2 : ℝ) : ℂ) * Complex.I)).re =
        Real.exp (Real.log ‖w‖ / 2) * Real.cos (w.arg / 2) := by
      rw [← Complex.ofReal_exp, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Complex.re_ofReal_mul, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    rw [hre_exp]
    exact mul_pos (Real.exp_pos _)
      (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)
  have hnorm_sq : u.re ^ 2 + u.im ^ 2 = ‖w‖ := by
    have h1 : ‖u‖ ^ 2 = ‖u ^ 2‖ := (norm_pow u 2).symm
    rw [hu_sq, Complex.sq_norm, Complex.normSq_apply] at h1
    nlinarith
  have hre_sq : u.re ^ 2 - u.im ^ 2 = w.re := by
    have h2 := congrArg Complex.re hu_sq
    rw [sq, Complex.mul_re] at h2
    nlinarith
  exact ⟨hu_re_pos, hu_sq, by linarith, by linarith⟩

private lemma norm_mul_nat_le_of_norm_lt_outer (a : ℕ) {z : ℂ}
    (hz : ‖z / (ubRadius a : ℂ)‖ < ubDeltaOuter a) :
    ‖(a : ℂ) * z‖ ≤ ((a : ℝ) + 1) / ((a : ℝ) + 4) := by
  have hA : (0 : ℝ) < (a : ℝ) + 4 := by positivity
  have hrad : (ubRadius a : ℂ) = (((a : ℝ) + 4)⁻¹ : ℝ) := by unfold ubRadius; push_cast; rfl
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (ubRadius_pos a)] at hz
  have hz_norm : ‖z‖ < ubDeltaOuter a * ubRadius a := (div_lt_iff₀ (ubRadius_pos a)).mp hz
  rw [norm_mul, Complex.norm_natCast]
  calc (a : ℝ) * ‖z‖
    _ ≤ (a : ℝ) * (ubDeltaOuter a * ubRadius a) :=
        mul_le_mul_of_nonneg_left hz_norm.le (Nat.cast_nonneg a)
    _ ≤ ((a : ℝ) + 1) / ((a : ℝ) + 4) := by
        unfold ubDeltaOuter ubRadius
        rw [le_div_iff₀ hA]
        have ha1 : (0 : ℝ) < (a : ℝ) + 1 := by positivity
        field_simp
        nlinarith [Nat.cast_nonneg (α := ℝ) a]

private lemma one_sub_nat_mul_mem_slitPlane (a : ℕ) {z : ℂ}
    (hz : ‖z / (ubRadius a : ℂ)‖ < ubDeltaOuter a) :
    1 - (a : ℂ) * z ∈ Complex.slitPlane := by
  have hb := norm_mul_nat_le_of_norm_lt_outer a hz
  have hlt1 : ((a : ℝ) + 1) / ((a : ℝ) + 4) < 1 :=
    (div_lt_one (by positivity)).mpr (by linarith)
  refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
  have hre : 1 - ‖(a : ℂ) * z‖ ≤ (1 - (a : ℂ) * z).re := by
    rw [Complex.sub_re, Complex.one_re]
    linarith [Complex.re_le_norm ((a : ℂ) * z)]
  linarith

private lemma one_sub_div_ubRadius_eq (a : ℕ) (z : ℂ) :
    1 - z / (ubRadius a : ℂ) = 1 - ((a : ℂ) + 4) * z := by
  have hA : ((a : ℝ) + 4 : ℝ) ≠ 0 := by positivity
  unfold ubRadius
  rw [Complex.ofReal_inv, div_inv_eq_mul]
  push_cast; ring

theorem differentiableOn_analyticUBParam (a : ℕ) :
    DifferentiableOn ℂ (analyticUBParam a)
      (rescaledDeltaDomain (ubRadius a) (ubDeltaAngle a) (ubDeltaOuter a)) := by
  set D := rescaledDeltaDomain (ubRadius a) (ubDeltaAngle a) (ubDeltaOuter a)
  have hp : DifferentiableOn ℂ (fun z : ℂ ↦ (1 - (a : ℂ) * z) ^ (1 / 2 : ℂ)) D :=
    ((differentiableOn_const 1).sub ((differentiableOn_const _).mul differentiableOn_id)).cpow_const
      fun z hz ↦ one_sub_nat_mul_mem_slitPlane a hz.1
  have hq : DifferentiableOn ℂ (fun z : ℂ ↦ (1 - ((a : ℂ) + 4) * z) ^ (1 / 2 : ℂ)) D := by
    refine ((differentiableOn_const 1).sub
      ((differentiableOn_const _).mul differentiableOn_id)).cpow_const fun z hz ↦ ?_
    change 1 - ((a : ℂ) + 4) * z ∈ Complex.slitPlane
    rw [← one_sub_div_ubRadius_eq]
    exact one_sub_div_mem_slitPlane_of_mem_rescaledDeltaDomain (ubDeltaAngle_pos a).le hz
  refine (hp.sub hq).div (hp.add hq) fun z hz hzero ↦ ?_
  have hp_re := (cpow_half_re_pos_and_sq (one_sub_nat_mul_mem_slitPlane a hz.1)).1
  have hq_slit : 1 - ((a : ℂ) + 4) * z ∈ Complex.slitPlane := by
    rw [← one_sub_div_ubRadius_eq]
    exact one_sub_div_mem_slitPlane_of_mem_rescaledDeltaDomain (ubDeltaAngle_pos a).le hz
  have hq_re := (cpow_half_re_pos_and_sq hq_slit).1
  have hre := congrArg Complex.re hzero
  rw [Complex.add_re, Complex.zero_re] at hre
  linarith

/-- Global quadratic equation $z (1 + (a + 2) u_a(z) + u_a(z)^2) = u_a(z)$ on the
$\Delta$-domain. -/
theorem analyticUBParam_quad_eq (a : ℕ) {z : ℂ}
    (hz : z ∈ rescaledDeltaDomain (ubRadius a) (ubDeltaAngle a) (ubDeltaOuter a)) :
    z * (1 + ((a : ℂ) + 2) * analyticUBParam a z + analyticUBParam a z ^ 2) =
      analyticUBParam a z := by
  have hp_slit := one_sub_nat_mul_mem_slitPlane a hz.1
  have hq_slit : 1 - ((a : ℂ) + 4) * z ∈ Complex.slitPlane := by
    rw [← one_sub_div_ubRadius_eq]
    exact one_sub_div_mem_slitPlane_of_mem_rescaledDeltaDomain (ubDeltaAngle_pos a).le hz
  obtain ⟨hp_re, hp_sq, _, _⟩ := cpow_half_re_pos_and_sq hp_slit
  obtain ⟨hq_re, hq_sq, _, _⟩ := cpow_half_re_pos_and_sq hq_slit
  set p := (1 - (a : ℂ) * z) ^ (1 / 2 : ℂ)
  set q := (1 - ((a : ℂ) + 4) * z) ^ (1 / 2 : ℂ)
  have hpq_ne : p + q ≠ 0 := by
    intro h0; have hre := congrArg Complex.re h0; rw [Complex.add_re, Complex.zero_re] at hre
    linarith
  change z * (1 + ((a : ℂ) + 2) * ((p - q) / (p + q)) + ((p - q) / (p + q)) ^ 2) =
    (p - q) / (p + q)
  field_simp
  linear_combination (z * ((a : ℂ) + 4) - 1) * hp_sq + (1 - (a : ℂ) * z) * hq_sq

/-- Strict bound `‖analyticUBParam a z‖ < 1` at every point of the $\Delta$-domain. -/
theorem norm_analyticUBParam_lt_one (a : ℕ) {z : ℂ}
    (hz : z ∈ rescaledDeltaDomain (ubRadius a) (ubDeltaAngle a) (ubDeltaOuter a)) :
    ‖analyticUBParam a z‖ < 1 := by
  have hφ0 := (ubDeltaAngle_pos a).le
  have hφπ : ubDeltaAngle a < Real.pi :=
    (ubDeltaAngle_lt_pi_div_two a).trans (half_lt_self Real.pi_pos)
  have hmem := (mem_deltaDomain_iff_re_lt_cos_mul_norm hφ0 hφπ).mp hz
  have hp_slit := one_sub_nat_mul_mem_slitPlane a hz.1
  have hq_slit : 1 - ((a : ℂ) + 4) * z ∈ Complex.slitPlane := by
    rw [← one_sub_div_ubRadius_eq]
    exact one_sub_div_mem_slitPlane_of_mem_rescaledDeltaDomain hφ0 hz
  obtain ⟨hp_re, _, hp_re2, hp_im2⟩ := cpow_half_re_pos_and_sq hp_slit
  obtain ⟨hq_re, _, hq_re2, hq_im2⟩ := cpow_half_re_pos_and_sq hq_slit
  set p := (1 - (a : ℂ) * z) ^ (1 / 2 : ℂ)
  set q := (1 - ((a : ℂ) + 4) * z) ^ (1 / 2 : ℂ)
  set r_a : ℝ := ((a : ℝ) + 1) / ((a : ℝ) + 4)
  have hr_a_lt : r_a < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hr_a_nn : 0 ≤ r_a := by positivity
  have haz := norm_mul_nat_le_of_norm_lt_outer a hz.1
  have hw1_norm : ‖1 - (a : ℂ) * z‖ ≤ 1 + r_a := by
    have htri := norm_sub_le (1 : ℂ) ((a : ℂ) * z)
    rw [norm_one] at htri; linarith
  have hw1_re : 1 - r_a ≤ (1 - (a : ℂ) * z).re := by
    rw [Complex.sub_re, Complex.one_re]; linarith [Complex.re_le_norm ((a : ℂ) * z)]
  have hp_ratio : p.im ^ 2 ≤ r_a * p.re ^ 2 := by
    have hcross : (1 - r_a) * ‖1 - (a : ℂ) * z‖ ≤ (1 + r_a) * (1 - (a : ℂ) * z).re :=
      calc (1 - r_a) * ‖1 - (a : ℂ) * z‖
        _ ≤ (1 - r_a) * (1 + r_a) := mul_le_mul_of_nonneg_left hw1_norm (by linarith)
        _ = (1 + r_a) * (1 - r_a) := mul_comm _ _
        _ ≤ (1 + r_a) * (1 - (a : ℂ) * z).re := mul_le_mul_of_nonneg_left hw1_re (by linarith)
    nlinarith [hp_re2, hp_im2]
  set cφ := 3 / (4 * ((a : ℝ) + 4) + 4 * ((a : ℝ) + 1))
  have hcos : Real.cos (ubDeltaAngle a) = cφ := by
    unfold ubDeltaAngle
    exact Real.cos_arccos (by linarith [show 0 ≤ cφ by positivity])
      ((div_le_one (by positivity)).mpr (by linarith))
  have hw2_ineq : -cφ * ‖1 - ((a : ℂ) + 4) * z‖ < (1 - ((a : ℂ) + 4) * z).re := by
    have h2 := hmem.2
    rw [hcos, show z / (ubRadius a : ℂ) - 1 = -(1 - z / (ubRadius a : ℂ)) by ring,
      one_sub_div_ubRadius_eq, Complex.neg_re, norm_neg] at h2
    linarith
  have hcφ_lt : cφ < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hq_ratio : (1 - cφ) * q.im ^ 2 < (1 + cφ) * q.re ^ 2 := by
    have hq_pos : 0 < ‖1 - ((a : ℂ) + 4) * z‖ :=
      norm_pos_iff.mpr (Complex.slitPlane_ne_zero hq_slit)
    nlinarith [hq_re2, hq_im2]
  have hprod_lt : p.im ^ 2 * q.im ^ 2 < p.re ^ 2 * q.re ^ 2 := by
    have h1 : (1 - cφ) * (p.im ^ 2 * q.im ^ 2) ≤ r_a * (1 + cφ) * (p.re ^ 2 * q.re ^ 2) := by
      have hm1 : p.im ^ 2 * ((1 - cφ) * q.im ^ 2) ≤ (r_a * p.re ^ 2) * ((1 + cφ) * q.re ^ 2) :=
        mul_le_mul hp_ratio hq_ratio.le (by positivity) (by positivity)
      linarith
    have hcφ_coef : r_a * (1 + cφ) < 1 - cφ := by
      have hdiff_eq : (1 - cφ) - r_a * (1 + cφ) =
          (18 * (a : ℝ) + 45) /
            (((a : ℝ) + 4) * (4 * ((a : ℝ) + 4) + 4 * ((a : ℝ) + 1))) := by
        dsimp [r_a, cφ]; field_simp; ring
      have hpos : 0 < (1 - cφ) - r_a * (1 + cφ) := by rw [hdiff_eq]; positivity
      linarith
    have hpr_pos : 0 < p.re ^ 2 * q.re ^ 2 := by positivity
    nlinarith
  have habs_lt : |p.im * q.im| < p.re * q.re := by
    have hsq : |p.im * q.im| ^ 2 < (p.re * q.re) ^ 2 := by
      rw [sq_abs, mul_pow, mul_pow]; exact hprod_lt
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
  have hre_pq : 0 < p.re * q.re + p.im * q.im := by
    linarith [neg_le_abs (p.im * q.im)]
  have hden_pos : 0 < ‖p + q‖ := by
    refine norm_pos_iff.mpr fun h0 ↦ ?_
    have hre := congrArg Complex.re h0; rw [Complex.add_re, Complex.zero_re] at hre; linarith
  change ‖(p - q) / (p + q)‖ < 1
  rw [norm_div, div_lt_one hden_pos]
  have hsq_lt : ‖p - q‖ ^ 2 < ‖p + q‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im]
    nlinarith
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hsq_lt

private lemma ball_subset_ubDeltaDomain (a : ℕ) :
    Metric.ball (0 : ℂ) (ubRadius a) ⊆
      rescaledDeltaDomain (ubRadius a) (ubDeltaAngle a) (ubDeltaOuter a) := by
  intro z hz
  rw [Metric.mem_ball, dist_zero_right] at hz
  rw [mem_rescaledDeltaDomain_iff]
  refine ball_subset_deltaDomain (ubDeltaAngle_lt_pi_div_two a) (one_lt_ubDeltaOuter a).le ?_
  rw [Metric.mem_ball, dist_zero_right, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (ubRadius_pos a), div_lt_one (ubRadius_pos a)]
  exact hz

theorem analyticAt_zero_analyticUBParam (a : ℕ) : AnalyticAt ℂ (analyticUBParam a) 0 := by
  have hopen : IsOpen (rescaledDeltaDomain (ubRadius a) (ubDeltaAngle a) (ubDeltaOuter a)) :=
    isOpen_rescaledDeltaDomain (ubDeltaAngle_pos a).le
      ((ubDeltaAngle_lt_pi_div_two a).trans (half_lt_self Real.pi_pos))
  exact ((differentiableOn_analyticUBParam a).analyticOnNhd hopen) 0
    (ball_subset_ubDeltaDomain a (Metric.mem_ball_self (ubRadius_pos a)))

@[simp]
theorem analyticUBParam_zero (a : ℕ) : analyticUBParam a 0 = 0 := by
  unfold analyticUBParam; simp

/-- The formal Taylor jet of `analyticUBParam a` at `0` equals `unaryBinaryParam ℂ a`. -/
theorem analyticJetAtZero_analyticUBParam (a : ℕ) :
    analyticJetAtZero (analyticUBParam a) = unaryBinaryParam ℂ a := by
  have han : AnalyticAt ℂ (analyticUBParam a) 0 := analyticAt_zero_analyticUBParam a
  have h0 : constantCoeff (analyticJetAtZero (analyticUBParam a)) = 0 := by simp
  refine eq_unaryBinaryParam_of_eq_X_mul_quad h0 ?_
  have hev : (fun z : ℂ ↦ z * (1 + ((a : ℂ) + 2) * analyticUBParam a z +
      analyticUBParam a z ^ 2)) =ᶠ[𝓝 0] analyticUBParam a := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (ubRadius_pos a))] with z hz
    exact analyticUBParam_quad_eq a (ball_subset_ubDeltaDomain a hz)
  have hjet := (analyticJetAtZero_congr hev).symm
  have han_lin : AnalyticAt ℂ (fun z : ℂ ↦ ((a : ℂ) + 2) * analyticUBParam a z) 0 :=
    analyticAt_const.fun_mul han
  have han_one_add : AnalyticAt ℂ (fun z : ℂ ↦ 1 + ((a : ℂ) + 2) * analyticUBParam a z) 0 :=
    analyticAt_const.add han_lin
  have han_sq : AnalyticAt ℂ (fun z : ℂ ↦ analyticUBParam a z ^ 2) 0 := han.pow 2
  have han_quad : AnalyticAt ℂ
      (fun z : ℂ ↦ 1 + ((a : ℂ) + 2) * analyticUBParam a z + analyticUBParam a z ^ 2) 0 :=
    han_one_add.add han_sq
  have han_z : AnalyticAt ℂ (fun z : ℂ ↦ z) 0 := analyticAt_id
  rw [analyticJetAtZero_mul han_z han_quad, analyticJetAtZero_id,
    analyticJetAtZero_add han_one_add han_sq,
    analyticJetAtZero_add analyticAt_const han_lin,
    analyticJetAtZero_one, analyticJetAtZero_const_mul, analyticJetAtZero_pow han 2] at hjet
  conv_lhs => rw [hjet]
  simp only [map_add, map_natCast, map_ofNat]
  push_cast; rfl

theorem iteratedDeriv_one_add_analyticUBParam_div_factorial (a n : ℕ) :
    iteratedDeriv n (fun z : ℂ ↦ 1 + analyticUBParam a z) 0 / (n.factorial : ℂ) =
      (unaryBinaryCount a n : ℂ) := by
  rw [← coeff_analyticJetAtZero,
    analyticJetAtZero_add analyticAt_const (analyticAt_zero_analyticUBParam a),
    analyticJetAtZero_one, analyticJetAtZero_analyticUBParam, one_add_unaryBinaryParam,
    coeff_unaryBinarySeries]

/-! ### Singularity analysis of `unaryBinaryCount` (Section 3, lines 530–545) -/

private lemma local_expansion_one_add_analyticUBParam (a : ℕ) :
    (fun z : ℂ ↦ (1 + analyticUBParam a z) - 2 -
      (-(Real.sqrt ((a : ℝ) + 4) : ℂ)) * (1 - z / (ubRadius a : ℂ)) ^ (-((-1 / 2 : ℝ) : ℂ)))
      =O[𝓝[rescaledDeltaDomain (ubRadius a) (ubDeltaAngle a) (ubDeltaOuter a)] (ubRadius a : ℂ)]
      fun z : ℂ ↦ ‖1 - z / (ubRadius a : ℂ)‖ ^ (1 : ℝ) := by
  set D := rescaledDeltaDomain (ubRadius a) (ubDeltaAngle a) (ubDeltaOuter a)
  set ρ : ℂ := (ubRadius a : ℂ)
  set A : ℝ := (a : ℝ) + 4
  have hA_pos : 0 < A := by dsimp [A]; positivity
  have hA_neC : ((a : ℂ) + 4) ≠ 0 := by
    intro h; have hre := congrArg Complex.re h; simp at hre
    linarith [Nat.cast_nonneg (α := ℝ) a]
  have hp_at_ρ : 1 - (a : ℂ) * ρ = ((4 / A : ℝ) : ℂ) := by
    dsimp [ρ, ubRadius, A]; push_cast
    have h4a : (4 : ℂ) + (a : ℂ) ≠ 0 := by
      intro h; apply hA_neC; linear_combination h
    field_simp [h4a, hA_neC]; ring
  have hp_slit_ρ : 1 - (a : ℂ) * ρ ∈ Complex.slitPlane := by
    rw [hp_at_ρ]; exact Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [hA_pos]))
  let pFun : ℂ → ℂ := fun z ↦ (1 - (a : ℂ) * z) ^ (1 / 2 : ℂ)
  have hp_diff : DifferentiableAt ℂ pFun ρ :=
    ((differentiableAt_const 1).sub ((differentiableAt_const _).mul differentiableAt_id)).cpow_const
      hp_slit_ρ
  obtain ⟨C₁, hC₁_pos, hlip⟩ : ∃ C₁ > 0, ∀ᶠ z in 𝓝 ρ, ‖pFun z - pFun ρ‖ ≤ C₁ * ‖z - ρ‖ := by
    have hO := hp_diff.isBigO_sub
    obtain ⟨C₀, hC₀_pos, hb⟩ := hO.exists_pos
    refine ⟨C₀, hC₀_pos, hb.bound.mono fun z hz ↦ ?_⟩
    simpa using hz
  have hp_ρ_val : pFun ρ = ((2 / Real.sqrt A : ℝ) : ℂ) := by
    have hsqrt4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    dsimp [pFun]
    rw [hp_at_ρ, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow (by positivity), Real.div_rpow (by norm_num) hA_pos.le,
      ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, hsqrt4]
  have hc_pos : 0 < 1 / Real.sqrt A := by positivity
  have hp_cont : ContinuousAt pFun ρ := hp_diff.continuousAt
  have hev_p : ∀ᶠ z in 𝓝 ρ, 1 / Real.sqrt A ≤ (pFun z).re := by
    have hre_cont : ContinuousAt (fun z ↦ (pFun z).re) ρ :=
      Complex.continuous_re.continuousAt.comp hp_cont
    have hgt : 1 / Real.sqrt A < (pFun ρ).re := by
      rw [hp_ρ_val, Complex.ofReal_re]
      exact div_lt_div_of_pos_right one_lt_two (Real.sqrt_pos.mpr hA_pos)
    exact (hre_cont.eventually (lt_mem_nhds hgt)).mono fun _ h ↦ h.le
  rw [Asymptotics.isBigO_iff]
  refine ⟨A * (C₁ / A + 1) * (Real.sqrt A) ^ 2, ?_⟩
  filter_upwards [nhdsWithin_le_nhds hlip, nhdsWithin_le_nhds hev_p, self_mem_nhdsWithin]
    with z hz_lip hz_re hzD
  have hq_slit : 1 - z / ρ ∈ Complex.slitPlane :=
    one_sub_div_mem_slitPlane_of_mem_rescaledDeltaDomain (ubDeltaAngle_pos a).le hzD
  have hq_re := (cpow_half_re_pos_and_sq hq_slit).1
  set q := (1 - z / ρ) ^ (1 / 2 : ℂ)
  have hq_eq : (1 - ((a : ℂ) + 4) * z) ^ (1 / 2 : ℂ) = q := by
    dsimp [q, ρ]; rw [one_sub_div_ubRadius_eq]
  have hpq_ge : 1 / Real.sqrt A ≤ ‖pFun z + q‖ := by
    have h1 : (pFun z + q).re ≤ ‖pFun z + q‖ := Complex.re_le_norm _
    rw [Complex.add_re] at h1; linarith
  have hpq_ne : pFun z + q ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hc_pos hpq_ge)
  have hsqrt_ne : (Real.sqrt A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hA_pos).ne'
  have halg : (1 + analyticUBParam a z) - 2 -
      (-(Real.sqrt A : ℂ)) * (1 - z / ρ) ^ (-((-1 / 2 : ℝ) : ℂ)) =
      (Real.sqrt A : ℂ) * q * ((pFun z - pFun ρ) + q) / (pFun z + q) := by
    have hpow_eq : (1 - z / ρ) ^ (-((-1 / 2 : ℝ) : ℂ)) = q := by
      dsimp [q]; congr 1; push_cast; ring
    rw [hpow_eq]; unfold analyticUBParam
    change (1 + (pFun z - _) / (pFun z + _)) - 2 - _ = _
    rw [hq_eq, hp_ρ_val]
    have hsq_A : (Real.sqrt A : ℂ) * (Real.sqrt A : ℂ) = (A : ℂ) := by
      norm_cast; exact Real.mul_self_sqrt hA_pos.le
    push_cast; field_simp; ring
  rw [halg, Real.rpow_one, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), norm_div, norm_mul,
    norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.mpr hA_pos)]
  have hq_sq_norm : ‖q‖ * ‖q‖ = ‖1 - z / ρ‖ := by
    rw [← sq, ← norm_pow, (cpow_half_re_pos_and_sq hq_slit).2.1]
  have hz_sub : ‖z - ρ‖ = ‖1 - z / ρ‖ / A := by
    have hρ0 : ρ ≠ 0 := ubRadius_ne_zero a
    have hρ_eq : z - ρ = -ρ * (1 - z / ρ) := by field_simp [hρ0]; ring
    rw [hρ_eq, norm_mul, norm_neg, show ρ = (((A⁻¹ : ℝ) : ℂ)) by dsimp [ρ, ubRadius, A],
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hA_pos), inv_mul_eq_div]
  have hnum_le : ‖(pFun z - pFun ρ) + q‖ ≤ (C₁ / A * ‖q‖ + 1) * ‖q‖ := by
    refine (norm_add_le _ _).trans ?_
    have hl : ‖pFun z - pFun ρ‖ ≤ C₁ / A * ‖q‖ * ‖q‖ := by
      calc ‖pFun z - pFun ρ‖
        _ ≤ C₁ * ‖z - ρ‖ := hz_lip
        _ = C₁ / A * (‖q‖ * ‖q‖) := by rw [hz_sub, hq_sq_norm]; ring
        _ = C₁ / A * ‖q‖ * ‖q‖ := by ring
    linarith
  have hdiv_le : Real.sqrt A * ‖q‖ * ‖(pFun z - pFun ρ) + q‖ / ‖pFun z + q‖ ≤
      (Real.sqrt A) ^ 2 * ‖q‖ * ((C₁ / A * ‖q‖ + 1) * ‖q‖) := by
    rw [div_le_iff₀ (lt_of_lt_of_le hc_pos hpq_ge)]
    calc Real.sqrt A * ‖q‖ * ‖(pFun z - pFun ρ) + q‖
      _ ≤ Real.sqrt A * ‖q‖ * ((C₁ / A * ‖q‖ + 1) * ‖q‖) :=
          mul_le_mul_of_nonneg_left hnum_le (by positivity)
      _ = ((Real.sqrt A) ^ 2 * ‖q‖ * ((C₁ / A * ‖q‖ + 1) * ‖q‖)) * (1 / Real.sqrt A) := by
          have hsA : Real.sqrt A ≠ 0 := (Real.sqrt_pos.mpr hA_pos).ne'
          field_simp [hsA]
      _ ≤ ((Real.sqrt A) ^ 2 * ‖q‖ * ((C₁ / A * ‖q‖ + 1) * ‖q‖)) * ‖pFun z + q‖ :=
          mul_le_mul_of_nonneg_left hpq_ge (by positivity)
  refine hdiv_le.trans ?_
  have hq_le_sqrtA : ‖q‖ ≤ Real.sqrt A := by
    have h1 : ‖1 - z / ρ‖ ≤ 1 + ubDeltaOuter a := by
      have htri := norm_sub_le (1 : ℂ) (z / ρ)
      rw [norm_one] at htri; linarith [hzD.1]
    have h2 : 1 + ubDeltaOuter a ≤ A := by
      unfold ubDeltaOuter; dsimp [A]
      have : 1 / (((a : ℝ) + 1) * ((a : ℝ) + 4)) ≤ 1 :=
        (div_le_one (by positivity)).mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) a])
      linarith
    have hsq : ‖q‖ ^ 2 ≤ (Real.sqrt A) ^ 2 := by
      rw [sq, hq_sq_norm, Real.sq_sqrt hA_pos.le]; linarith
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
  have hA_ge1 : 1 ≤ A := by dsimp [A]; linarith [Nat.cast_nonneg (α := ℝ) a]
  have hbr : C₁ / A * ‖q‖ + 1 ≤ A * (C₁ / A + 1) := by
    have hsqrt_le_A : Real.sqrt A ≤ A := by
      have hsq : (Real.sqrt A) ^ 2 ≤ A ^ 2 := by rw [Real.sq_sqrt hA_pos.le]; nlinarith
      exact le_of_pow_le_pow_left₀ two_ne_zero hA_pos.le hsq
    have hmul_q : C₁ / A * ‖q‖ ≤ C₁ / A * A :=
      mul_le_mul_of_nonneg_left (hq_le_sqrtA.trans hsqrt_le_A) (by positivity)
    rw [div_mul_cancel₀ _ hA_pos.ne'] at hmul_q
    have hmul_A : A * (C₁ / A + 1) = C₁ + A := by field_simp [hA_pos.ne']
    linarith
  calc (Real.sqrt A) ^ 2 * ‖q‖ * ((C₁ / A * ‖q‖ + 1) * ‖q‖)
    _ = (C₁ / A * ‖q‖ + 1) * (Real.sqrt A) ^ 2 * (‖q‖ * ‖q‖) := by ring
    _ ≤ A * (C₁ / A + 1) * (Real.sqrt A) ^ 2 * ‖1 - z / ρ‖ := by
        rw [hq_sq_norm]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hbr (by positivity)) (norm_nonneg _)

/-- Asymptotic formula for `unaryBinaryCount a n` (`main.tex:542–544`):
$$\mathrm{unaryBinaryCount}(a, n) \sim \frac{(a + 4)^{n + 1/2}}{2\sqrt{\pi}\, n^{3/2}}.$$ -/
theorem unaryBinaryCount_isEquivalent (a : ℕ) :
    (fun n : ℕ ↦ (unaryBinaryCount a n : ℝ)) ~[atTop]
      fun n : ℕ ↦ ((a : ℝ) + 4) ^ ((n : ℝ) + 1 / 2) /
        (2 * Real.sqrt Real.pi * (n : ℝ) ^ (3 / 2 : ℝ)) := by
  set A : ℝ := (a : ℝ) + 4
  have hA_pos : 0 < A := by dsimp [A]; positivity
  set D := rescaledDeltaDomain (ubRadius a) (ubDeltaAngle a) (ubDeltaOuter a)
  have hdiff : DifferentiableOn ℂ (fun z : ℂ ↦ 1 + analyticUBParam a z) D :=
    (differentiableOn_const 1).add (differentiableOn_analyticUBParam a)
  have hbigO := local_expansion_one_add_analyticUBParam a
  have hlo : (fun z : ℂ ↦ (1 + analyticUBParam a z) - 2 -
      (-(Real.sqrt A : ℂ)) * (1 - z / (ubRadius a : ℂ)) ^ (-((-1 / 2 : ℝ) : ℂ)))
      =o[𝓝[D] (ubRadius a : ℂ)]
      fun z : ℂ ↦ ‖1 - z / (ubRadius a : ℂ)‖ ^ (-(-1 / 2 : ℝ)) := by
    have hsmall : (fun z : ℂ ↦ ‖1 - z / (ubRadius a : ℂ)‖ ^ (1 : ℝ))
        =o[𝓝[D] (ubRadius a : ℂ)]
        fun z : ℂ ↦ ‖1 - z / (ubRadius a : ℂ)‖ ^ (1 / 2 : ℝ) := by
      rw [Asymptotics.isLittleO_iff]
      intro ε hε
      have hcont : ContinuousAt (fun z : ℂ ↦ ‖1 - z / (ubRadius a : ℂ)‖ ^ (1 / 2 : ℝ))
          (ubRadius a : ℂ) := by
        refine ContinuousAt.rpow ?_ continuousAt_const (Or.inr (by norm_num))
        exact ((continuous_const.sub (continuous_id.div_const _)).norm).continuousAt
      have htend : Tendsto (fun z : ℂ ↦ ‖1 - z / (ubRadius a : ℂ)‖ ^ (1 / 2 : ℝ))
          (𝓝[D] (ubRadius a : ℂ)) (𝓝 0) := by
        simpa [div_self (ubRadius_ne_zero a)] using hcont.tendsto.mono_left nhdsWithin_le_nhds
      filter_upwards [htend.eventually (gt_mem_nhds hε), self_mem_nhdsWithin] with z hz _
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
        Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      have hsplit : ‖1 - z / (ubRadius a : ℂ)‖ ^ (1 : ℝ) =
          ‖1 - z / (ubRadius a : ℂ)‖ ^ (1 / 2 : ℝ) *
            ‖1 - z / (ubRadius a : ℂ)‖ ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add_of_nonneg (norm_nonneg _) (by norm_num) (by norm_num)]; norm_num
      rw [hsplit]
      exact mul_le_mul_of_nonneg_right hz.le (Real.rpow_nonneg (norm_nonneg _) _)
    exact (hbigO.trans_isLittleO hsmall).congr_right fun _ ↦ by norm_num
  have hα : ∀ k : ℕ, ((-1 / 2 : ℝ) : ℂ) ≠ -(k : ℂ) := by
    intro k hk; have hre := congrArg Complex.re hk
    simp only [Complex.ofReal_re, Complex.neg_re, Complex.natCast_re] at hre
    have h2 : (2 * k : ℕ) = 1 := by exact_mod_cast (by linarith : (2 * (k : ℝ)) = 1)
    omega
  have hc_ne : (-(Real.sqrt A : ℂ)) ≠ 0 :=
    neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hA_pos).ne')
  have heqC := isEquivalent_iteratedDeriv_div_factorial_of_deltaDomain
    (ubDeltaAngle_pos a) (ubDeltaAngle_lt_pi_div_two a) (one_lt_ubDeltaOuter a)
    hc_ne (ubRadius_ne_zero a) hα hdiff (by simpa using hlo)
  have hGamma_neg_half : Complex.Gamma ((-1 / 2 : ℝ) : ℂ) = ((-2 * Real.sqrt Real.pi : ℝ) : ℂ) := by
    rw [Complex.Gamma_ofReal]
    congr 1
    have h := Real.Gamma_add_one (s := -1 / 2) (by norm_num)
    rw [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, Real.Gamma_one_half_eq] at h
    linarith
  have heqR : (fun n : ℕ ↦ ((unaryBinaryCount a n : ℝ) : ℂ)) ~[atTop]
      fun n : ℕ ↦ ((A ^ ((n : ℝ) + 1 / 2) /
        (2 * Real.sqrt Real.pi * (n : ℝ) ^ (3 / 2 : ℝ)) : ℝ) : ℂ) := by
    refine (heqC.congr_left (Eventually.of_forall fun n ↦ ?_)).congr_right ?_
    · change iteratedDeriv n (fun z ↦ 1 + analyticUBParam a z) 0 / (n.factorial : ℂ) = _
      rw [iteratedDeriv_one_add_analyticUBParam_div_factorial]; push_cast; rfl
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := by positivity
      rw [hGamma_neg_half]
      have hpow_n : (n : ℂ) ^ (((-1 / 2 : ℝ) : ℂ) - 1) = (((n : ℝ) ^ (-3 / 2 : ℝ) : ℝ) : ℂ) := by
        rw [show ((-1 / 2 : ℝ) : ℂ) - 1 = ((-3 / 2 : ℝ) : ℂ) by push_cast; ring,
          ← Complex.ofReal_natCast, ← Complex.ofReal_cpow hn_pos.le]
      have hn_rpow : (n : ℝ) ^ (-3 / 2 : ℝ) = ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
        rw [show (-3 / 2 : ℝ) = -(3 / 2 : ℝ) by ring, Real.rpow_neg hn_pos.le]
      have hρ_pow : (((ubRadius a : ℂ) ^ n)⁻¹) = ((A ^ n : ℝ) : ℂ) := by
        unfold ubRadius; dsimp [A]
        rw [Complex.ofReal_inv, inv_pow, inv_inv, ← Complex.ofReal_pow]
      have hA_rpow : A ^ ((n : ℝ) + 1 / 2) = A ^ n * Real.sqrt A := by
        rw [Real.rpow_add hA_pos, Real.rpow_natCast, Real.sqrt_eq_rpow]
      rw [hpow_n, hn_rpow, hρ_pow, hA_rpow]
      have hpi_ne : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
      have hn32_ne : (((n : ℝ) ^ (3 / 2 : ℝ) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (by positivity)
      push_cast; field_simp [hpi_ne, hn32_ne]
  have hloR := heqR.isLittleO
  change (fun n : ℕ ↦ (unaryBinaryCount a n : ℝ) - _) =o[atTop] _
  rw [Asymptotics.isLittleO_iff] at hloR ⊢
  intro ε hε
  filter_upwards [hloR hε] with n hn
  simpa only [Pi.sub_apply, ← Complex.ofReal_sub, Complex.norm_real] using hn

theorem unaryBinaryCount_pos_eventually (a : ℕ) : ∀ᶠ n : ℕ in atTop, 0 < unaryBinaryCount a n := by
  have hev : ∀ᶠ n : ℕ in atTop,
      (0 : ℝ) < ((a : ℝ) + 4) ^ ((n : ℝ) + 1 / 2) /
        (2 * Real.sqrt Real.pi * (n : ℝ) ^ (3 / 2 : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1] with n _
    positivity
  filter_upwards [(unaryBinaryCount_isEquivalent a).eventually_pos hev] with n hn
  exact Nat.cast_pos.mp hn

/-! ### Logarithmic-square-root coefficient formula (`main.tex:599`) -/

/-- Complex function $\sqrt{1 - z}\,\log(1 - z)$ on the slit plane. -/
noncomputable def sqrtMulLogFunc (z : ℂ) : ℂ :=
  (1 - z) ^ (1 / 2 : ℂ) * Complex.log (1 - z)

theorem sqrtMulLogFunc_def (z : ℂ) :
    sqrtMulLogFunc z = (1 - z) ^ (1 / 2 : ℂ) * Complex.log (1 - z) := by rfl

/-- Real Taylor coefficient sequence $b_n = [z^n]\bigl(\sqrt{1 - z}\,\log(1 - z)\bigr)$. -/
noncomputable def sqrtLogCoeff (n : ℕ) : ℝ :=
  (iteratedDeriv n sqrtMulLogFunc 0 / (n.factorial : ℂ)).re

/-- Real Taylor coefficient sequence $s_n = [z^n]\sqrt{1 - z}$. -/
noncomputable def sqrtOneSubCoeff (n : ℕ) : ℝ :=
  (Ring.multichoose (-1 / 2 : ℂ) n).re

theorem multichoose_neg_half_eq_sqrtOneSubCoeff (n : ℕ) :
    Ring.multichoose (-1 / 2 : ℂ) n = (sqrtOneSubCoeff n : ℂ) := by
  unfold sqrtOneSubCoeff
  rw [Ring.multichoose_eq_prod_range_div_factorial]
  have hprod : ∏ j ∈ Finset.range n, ((-1 / 2 : ℂ) + (j : ℂ)) =
      ((∏ j ∈ Finset.range n, (-1 / 2 + (j : ℝ)) : ℝ) : ℂ) := by push_cast; rfl
  rw [hprod, ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_re]

theorem iteratedDeriv_one_sub_cpow_half (n : ℕ) :
    iteratedDeriv n (fun z : ℂ ↦ (1 - z) ^ (1 / 2 : ℂ)) 0 / (n.factorial : ℂ) =
      (sqrtOneSubCoeff n : ℂ) := by
  have hfps : HasFPowerSeriesOnBall (fun z : ℂ ↦ (1 - z) ^ (1 / 2 : ℂ))
      (.ofScalars ℂ fun k ↦ Ring.multichoose (-1 / 2 : ℂ) k) 0 1 :=
    (Complex.hasFPowerSeriesOnBall_one_div_one_sub_cpow_multichoose (-1 / 2 : ℂ)).congr
      fun z _ ↦ by dsimp only; rw [one_div, ← Complex.cpow_neg]; congr 1; ring
  have hfac := hfps.factorial_smul 1 n
  rw [FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one,
    ← iteratedDeriv_eq_iteratedFDeriv] at hfac
  have hfn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [← hfac, nsmul_eq_mul, mul_div_cancel_left₀ _ hfn, multichoose_neg_half_eq_sqrtOneSubCoeff]

theorem sqrtOneSubCoeff_recurrence (n : ℕ) :
    2 * ((n : ℝ) + 1) * sqrtOneSubCoeff (n + 1) = (2 * (n : ℝ) - 1) * sqrtOneSubCoeff n := by
  have h1 : Ring.multichoose (-1 / 2 : ℂ) (n + 1) =
      Ring.multichoose (-1 / 2 : ℂ) n * (((-1 / 2 : ℂ) + n) / (n + 1 : ℂ)) := by
    rw [Ring.multichoose_eq_prod_range_div_factorial,
      Ring.multichoose_eq_prod_range_div_factorial, Finset.prod_range_succ, Nat.factorial_succ]
    push_cast; field_simp
  have hfn : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hmul : 2 * ((n : ℂ) + 1) * Ring.multichoose (-1 / 2 : ℂ) (n + 1) =
      (2 * (n : ℂ) - 1) * Ring.multichoose (-1 / 2 : ℂ) n := by
    rw [h1]; field_simp; ring
  rw [multichoose_neg_half_eq_sqrtOneSubCoeff, multichoose_neg_half_eq_sqrtOneSubCoeff] at hmul
  have hl : (2 * ((n : ℂ) + 1) * (sqrtOneSubCoeff (n + 1) : ℂ)) =
      ((2 * ((n : ℝ) + 1) * sqrtOneSubCoeff (n + 1) : ℝ) : ℂ) := by push_cast; rfl
  have hr : ((2 * (n : ℂ) - 1) * (sqrtOneSubCoeff n : ℂ)) =
      (((2 * (n : ℝ) - 1) * sqrtOneSubCoeff n : ℝ) : ℂ) := by push_cast; rfl
  rw [hl, hr] at hmul
  exact Complex.ofReal_injective hmul

private lemma analyticAt_zero_sqrtMulLogFunc : AnalyticAt ℂ sqrtMulLogFunc 0 := by
  have hopen : IsOpen (Metric.ball (0 : ℂ) 1) := Metric.isOpen_ball
  have hdiff : DifferentiableOn ℂ sqrtMulLogFunc (Metric.ball 0 1) := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    have hslit : 1 - z ∈ Complex.slitPlane := by
      refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
      rw [Complex.sub_re, Complex.one_re]; linarith [Complex.re_le_norm z]
    have hsub : DifferentiableAt ℂ (fun w : ℂ ↦ 1 - w) z :=
      (differentiableAt_const 1).sub differentiableAt_id
    exact ((hsub.cpow_const hslit).mul
      ((Complex.hasDerivAt_log hslit).differentiableAt.comp z hsub)).differentiableWithinAt
  exact (hdiff.analyticOnNhd hopen) 0 (Metric.mem_ball_self zero_lt_one)

private lemma deriv_sqrtMulLogFunc_ode :
    (fun z : ℂ ↦ 2 * (1 - z) * deriv sqrtMulLogFunc z) =ᶠ[𝓝 0]
      fun z : ℂ ↦ -sqrtMulLogFunc z - 2 * (1 - z) ^ (1 / 2 : ℂ) := by
  filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one)] with z hz
  rw [Metric.mem_ball, dist_zero_right] at hz
  have hslit : 1 - z ∈ Complex.slitPlane := by
    refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
    rw [Complex.sub_re, Complex.one_re]; linarith [Complex.re_le_norm z]
  have hne : 1 - z ≠ 0 := Complex.slitPlane_ne_zero hslit
  have hd_sub : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) z := by
    simpa using (hasDerivAt_id z).const_sub (1 : ℂ)
  have hd1 : HasDerivAt (fun w : ℂ ↦ (1 - w) ^ (1 / 2 : ℂ))
      ((1 / 2 : ℂ) * (1 - z) ^ ((1 / 2 : ℂ) - 1) * (-1)) z :=
    hd_sub.cpow_const hslit
  have hd2 : HasDerivAt (fun w : ℂ ↦ Complex.log (1 - w)) ((1 - z)⁻¹ * (-1)) z :=
    (Complex.hasDerivAt_log hslit).comp z hd_sub
  have hd_prod : HasDerivAt sqrtMulLogFunc
      (((1 / 2 : ℂ) * (1 - z) ^ ((1 / 2 : ℂ) - 1) * (-1)) * Complex.log (1 - z) +
        (1 - z) ^ (1 / 2 : ℂ) * ((1 - z)⁻¹ * (-1))) z :=
    hd1.mul hd2
  change 2 * (1 - z) * deriv sqrtMulLogFunc z = _
  rw [hd_prod.deriv]
  have hcpow : (1 - z) * (1 - z) ^ ((1 / 2 : ℂ) - 1) = (1 - z) ^ (1 / 2 : ℂ) := by
    conv_rhs => rw [show (1 / 2 : ℂ) = 1 + ((1 / 2 : ℂ) - 1) by ring,
      Complex.cpow_add _ _ hne, Complex.cpow_one]
  unfold sqrtMulLogFunc
  calc 2 * (1 - z) * (((1 / 2 : ℂ) * (1 - z) ^ ((1 / 2 : ℂ) - 1) * (-1)) * Complex.log (1 - z) +
        (1 - z) ^ (1 / 2 : ℂ) * ((1 - z)⁻¹ * (-1)))
    _ = -((1 - z) * (1 - z) ^ ((1 / 2 : ℂ) - 1)) * Complex.log (1 - z) -
          2 * (1 - z) ^ (1 / 2 : ℂ) * ((1 - z) * (1 - z)⁻¹) := by ring
    _ = -((1 - z) ^ (1 / 2 : ℂ) * Complex.log (1 - z)) - 2 * (1 - z) ^ (1 / 2 : ℂ) := by
          rw [hcpow, mul_inv_cancel₀ hne, mul_one]; ring

private lemma sqrtMulLogFunc_jet_recurrence_complex (n : ℕ) :
    2 * ((n : ℂ) + 1) * (iteratedDeriv (n + 1) sqrtMulLogFunc 0 / ((n + 1).factorial : ℂ)) =
      (2 * (n : ℂ) - 1) * (iteratedDeriv n sqrtMulLogFunc 0 / (n.factorial : ℂ)) -
        2 * (sqrtOneSubCoeff n : ℂ) := by
  have han : AnalyticAt ℂ sqrtMulLogFunc 0 := analyticAt_zero_sqrtMulLogFunc
  have hd_an : AnalyticAt ℂ (deriv sqrtMulLogFunc) 0 := han.deriv
  have hjet_d : ∀ k : ℕ, coeff k (analyticJetAtZero (deriv sqrtMulLogFunc)) =
      ((k : ℂ) + 1) * (iteratedDeriv (k + 1) sqrtMulLogFunc 0 / ((k + 1).factorial : ℂ)) := by
    intro k
    rw [coeff_analyticJetAtZero, ← iteratedDeriv_succ', Nat.factorial_succ]
    have hfk : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hk1 : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    push_cast; field_simp
  have hlhs : coeff n (analyticJetAtZero (fun z : ℂ ↦ 2 * (1 - z) * deriv sqrtMulLogFunc z)) =
      2 * ((n : ℂ) + 1) * (iteratedDeriv (n + 1) sqrtMulLogFunc 0 / ((n + 1).factorial : ℂ)) -
        2 * (n : ℂ) * (iteratedDeriv n sqrtMulLogFunc 0 / (n.factorial : ℂ)) := by
    have hrew : (fun z : ℂ ↦ 2 * (1 - z) * deriv sqrtMulLogFunc z) =
        fun z : ℂ ↦ (2 : ℂ) * deriv sqrtMulLogFunc z -
          (2 : ℂ) * (z * deriv sqrtMulLogFunc z) := by ext z; ring
    have han_z : AnalyticAt ℂ (fun z : ℂ ↦ z) 0 := analyticAt_id
    have han_2d : AnalyticAt ℂ (fun z : ℂ ↦ (2 : ℂ) * deriv sqrtMulLogFunc z) 0 :=
      analyticAt_const.fun_mul hd_an
    have han_zd : AnalyticAt ℂ (fun z : ℂ ↦ z * deriv sqrtMulLogFunc z) 0 :=
      han_z.fun_mul hd_an
    have han_2zd : AnalyticAt ℂ (fun z : ℂ ↦ (2 : ℂ) * (z * deriv sqrtMulLogFunc z)) 0 :=
      analyticAt_const.fun_mul han_zd
    rw [hrew, analyticJetAtZero_sub han_2d han_2zd,
      analyticJetAtZero_const_mul, analyticJetAtZero_const_mul,
      analyticJetAtZero_mul han_z hd_an, analyticJetAtZero_id,
      map_sub, coeff_C_mul, coeff_C_mul, hjet_d n]
    rcases n with _ | m
    · simp
    · rw [coeff_succ_X_mul, hjet_d m]; push_cast; ring
  have han_sqrt : AnalyticAt ℂ (fun z : ℂ ↦ (1 - z) ^ (1 / 2 : ℂ)) 0 :=
    (((differentiableOn_const (1 : ℂ)).sub differentiableOn_id).cpow_const
      (s := Metric.ball (0 : ℂ) 1) fun z hz ↦ by
        rw [Metric.mem_ball, dist_zero_right] at hz
        change 1 - z ∈ Complex.slitPlane
        refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
        rw [Complex.sub_re, Complex.one_re]; linarith [Complex.re_le_norm z]).analyticOnNhd
      Metric.isOpen_ball 0 (Metric.mem_ball_self zero_lt_one)
  have hrhs : coeff n (analyticJetAtZero
      (fun z : ℂ ↦ -sqrtMulLogFunc z - 2 * (1 - z) ^ (1 / 2 : ℂ))) =
      -(iteratedDeriv n sqrtMulLogFunc 0 / (n.factorial : ℂ)) -
        2 * (sqrtOneSubCoeff n : ℂ) := by
    have hrew : (fun z : ℂ ↦ -sqrtMulLogFunc z - 2 * (1 - z) ^ (1 / 2 : ℂ)) =
        fun z : ℂ ↦ (-1 : ℂ) * sqrtMulLogFunc z - (2 : ℂ) * (1 - z) ^ (1 / 2 : ℂ) := by
      ext z; ring
    have han_m1 : AnalyticAt ℂ (fun z : ℂ ↦ (-1 : ℂ) * sqrtMulLogFunc z) 0 :=
      analyticAt_const.fun_mul han
    have han_2s : AnalyticAt ℂ (fun z : ℂ ↦ (2 : ℂ) * (1 - z) ^ (1 / 2 : ℂ)) 0 :=
      analyticAt_const.fun_mul han_sqrt
    rw [hrew, analyticJetAtZero_sub han_m1 han_2s,
      analyticJetAtZero_const_mul, analyticJetAtZero_const_mul, map_sub, coeff_C_mul, coeff_C_mul,
      coeff_analyticJetAtZero, coeff_analyticJetAtZero, iteratedDeriv_one_sub_cpow_half]
    ring
  have heq := congrArg (coeff n) (analyticJetAtZero_congr deriv_sqrtMulLogFunc_ode)
  rw [hlhs, hrhs] at heq
  linear_combination heq

private lemma sqrtLogCoeff_recurrence (n : ℕ) :
    2 * ((n : ℝ) + 1) * sqrtLogCoeff (n + 1) =
      (2 * (n : ℝ) - 1) * sqrtLogCoeff n - 2 * sqrtOneSubCoeff n := by
  have hre := congrArg Complex.re (sqrtMulLogFunc_jet_recurrence_complex n)
  unfold sqrtLogCoeff
  have hc1 : (2 * ((n : ℂ) + 1) *
      (iteratedDeriv (n + 1) sqrtMulLogFunc 0 / ((n + 1).factorial : ℂ))).re =
      2 * ((n : ℝ) + 1) *
        (iteratedDeriv (n + 1) sqrtMulLogFunc 0 / ((n + 1).factorial : ℂ)).re := by
    have : 2 * ((n : ℂ) + 1) = ((2 * ((n : ℝ) + 1) : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.re_ofReal_mul]
  have hc2 : ((2 * (n : ℂ) - 1) *
      (iteratedDeriv n sqrtMulLogFunc 0 / (n.factorial : ℂ))).re =
      (2 * (n : ℝ) - 1) * (iteratedDeriv n sqrtMulLogFunc 0 / (n.factorial : ℂ)).re := by
    have : 2 * (n : ℂ) - 1 = ((2 * (n : ℝ) - 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.re_ofReal_mul]
  have hc3 : (2 * (sqrtOneSubCoeff n : ℂ)).re = 2 * sqrtOneSubCoeff n := by
    have : (2 : ℂ) * (sqrtOneSubCoeff n : ℂ) = ((2 * sqrtOneSubCoeff n : ℝ) : ℂ) := by
      push_cast; rfl
    rw [this, Complex.ofReal_re]
  rw [Complex.sub_re, hc1, hc2, hc3] at hre
  exact hre

theorem iteratedDeriv_sqrtMulLogFunc_real (n : ℕ) :
    iteratedDeriv n sqrtMulLogFunc 0 / (n.factorial : ℂ) = (sqrtLogCoeff n : ℂ) := by
  induction n with
  | zero =>
    have h0 : sqrtMulLogFunc 0 = 0 := by simp [sqrtMulLogFunc]
    simp [sqrtLogCoeff, h0]
  | succ n ih =>
    have heq := sqrtMulLogFunc_jet_recurrence_complex n
    rw [ih] at heq
    have hrecC : 2 * ((n : ℂ) + 1) * (sqrtLogCoeff (n + 1) : ℂ) =
        (2 * (n : ℂ) - 1) * (sqrtLogCoeff n : ℂ) - 2 * (sqrtOneSubCoeff n : ℂ) := by
      exact_mod_cast sqrtLogCoeff_recurrence n
    have hn1_ne : (2 : ℂ) * ((n : ℂ) + 1) ≠ 0 :=
      mul_ne_zero two_ne_zero (by exact_mod_cast Nat.succ_ne_zero n)
    apply mul_left_cancel₀ hn1_ne
    linear_combination heq - hrecC

/-- Exact harmonic-number identity for $b_n = [z^n]\bigl(\sqrt{1 - z}\,\log(1 - z)\bigr)$ (`n ≥ 1`):
$$b_n = (-s_n)\,\bigl(2 H_{2n - 2} - H_{n - 1} - 2\bigr).$$ -/
theorem sqrtLogCoeff_eq_harmonic {n : ℕ} (hn : 1 ≤ n) :
    sqrtLogCoeff n =
      (-sqrtOneSubCoeff n) *
        (2 * (harmonic (2 * n - 2) : ℝ) - (harmonic (n - 1) : ℝ) - 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction m with
  | zero =>
    have hs0 : sqrtOneSubCoeff 0 = 1 := by simp [sqrtOneSubCoeff]
    have hs1 : sqrtOneSubCoeff 1 = -1 / 2 := by
      have h := sqrtOneSubCoeff_recurrence 0; push_cast at h; rw [hs0] at h; linarith
    have hb0 : sqrtLogCoeff 0 = 0 := by simp [sqrtLogCoeff, sqrtMulLogFunc]
    have hb1 : sqrtLogCoeff 1 = -1 := by
      have h := sqrtLogCoeff_recurrence 0; push_cast at h; rw [hb0, hs0] at h; linarith
    simp [hb1, hs1]
  | succ m ih =>
    have hrec_b : 2 * ((m : ℝ) + 1 + 1) * sqrtLogCoeff (m + 2) =
        (2 * ((m : ℝ) + 1) - 1) * sqrtLogCoeff (m + 1) - 2 * sqrtOneSubCoeff (m + 1) := by
      simpa [Nat.add_assoc] using sqrtLogCoeff_recurrence (m + 1)
    have hrec_s : 2 * ((m : ℝ) + 1 + 1) * sqrtOneSubCoeff (m + 2) =
        (2 * ((m : ℝ) + 1) - 1) * sqrtOneSubCoeff (m + 1) := by
      simpa [Nat.add_assoc] using sqrtOneSubCoeff_recurrence (m + 1)
    have hstep_h : 2 * (harmonic (2 * (m + 2) - 2) : ℝ) - (harmonic (m + 2 - 1) : ℝ) =
        2 * (harmonic (2 * (m + 1) - 2) : ℝ) - (harmonic (m + 1 - 1) : ℝ) +
          2 / (2 * ((m : ℝ) + 1) - 1) := by
      have h1 : 2 * (m + 2) - 2 = (2 * m + 1) + 1 := by omega
      have h2 : 2 * (m + 1) - 2 = 2 * m := by omega
      have h3 : m + 2 - 1 = m + 1 := by omega
      have h4 : m + 1 - 1 = m := by omega
      rw [h1, h2, h3, h4, harmonic_succ (2 * m + 1), harmonic_succ (2 * m), harmonic_succ m,
        show 2 * ((m : ℝ) + 1) - 1 = 2 * (m : ℝ) + 1 by ring]
      push_cast
      have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
      have h2m1 : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
      have h2m2 : (2 * (m : ℝ) + 1 + 1) ≠ 0 := by positivity
      field_simp [hm1, h2m1, h2m2]; ring
    have hm2_ne : (2 : ℝ) * ((m : ℝ) + 1 + 1) ≠ 0 := by positivity
    have h2m1_ne : 2 * ((m : ℝ) + 1) - 1 ≠ 0 := by linarith
    change sqrtLogCoeff (m + 2) =
      (-sqrtOneSubCoeff (m + 2)) *
        (2 * (harmonic (2 * (m + 2) - 2) : ℝ) - (harmonic (m + 2 - 1) : ℝ) - 2)
    apply mul_left_cancel₀ hm2_ne
    rw [hrec_b, ih, hstep_h]
    have hs_div : -2 * sqrtOneSubCoeff (m + 1) =
        2 * ((m : ℝ) + 1 + 1) * (-sqrtOneSubCoeff (m + 2)) *
          (2 / (2 * ((m : ℝ) + 1) - 1)) := by
      field_simp [h2m1_ne]
      linear_combination hrec_s
    calc (2 * ((m : ℝ) + 1) - 1) * ((-sqrtOneSubCoeff (m + 1)) *
            (2 * (harmonic (2 * (m + 1) - 2) : ℝ) - (harmonic (m + 1 - 1) : ℝ) - 2)) -
          2 * sqrtOneSubCoeff (m + 1)
      _ = -((2 * ((m : ℝ) + 1) - 1) * sqrtOneSubCoeff (m + 1)) *
            (2 * (harmonic (2 * (m + 1) - 2) : ℝ) - (harmonic (m + 1 - 1) : ℝ) - 2) +
          (-2 * sqrtOneSubCoeff (m + 1)) := by ring
      _ = -(2 * ((m : ℝ) + 1 + 1) * sqrtOneSubCoeff (m + 2)) *
            (2 * (harmonic (2 * (m + 1) - 2) : ℝ) - (harmonic (m + 1 - 1) : ℝ) - 2) +
          2 * ((m : ℝ) + 1 + 1) * (-sqrtOneSubCoeff (m + 2)) *
            (2 / (2 * ((m : ℝ) + 1) - 1)) := by rw [← hrec_s, hs_div]
      _ = 2 * ((m : ℝ) + 1 + 1) * ((-sqrtOneSubCoeff (m + 2)) *
            (2 * (harmonic (2 * (m + 1) - 2) : ℝ) - (harmonic (m + 1 - 1) : ℝ) +
              2 / (2 * ((m : ℝ) + 1) - 1) - 2)) := by ring

theorem neg_sqrtOneSubCoeff_isEquivalent :
    (fun n : ℕ ↦ -sqrtOneSubCoeff n) ~[atTop]
      fun n : ℕ ↦ 1 / (2 * Real.sqrt Real.pi * (n : ℝ) ^ (3 / 2 : ℝ)) := by
  have hα : ∀ k : ℕ, ((-1 / 2 : ℝ) : ℂ) ≠ -(k : ℂ) := by
    intro k hk; have hre := congrArg Complex.re hk
    simp only [Complex.ofReal_re, Complex.neg_re, Complex.natCast_re] at hre
    have h2 : (2 * k : ℕ) = 1 := by exact_mod_cast (by linarith : (2 * (k : ℝ)) = 1)
    omega
  have hmc := (Complex.isEquivalent_multichoose hα).neg
  have hGamma : Complex.Gamma ((-1 / 2 : ℝ) : ℂ) = ((-2 * Real.sqrt Real.pi : ℝ) : ℂ) := by
    rw [Complex.Gamma_ofReal]
    congr 1
    have h := Real.Gamma_add_one (s := -1 / 2) (by norm_num)
    rw [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, Real.Gamma_one_half_eq] at h
    linarith
  have heqC : (fun n : ℕ ↦ ((-sqrtOneSubCoeff n : ℝ) : ℂ)) ~[atTop]
      fun n : ℕ ↦ ((1 / (2 * Real.sqrt Real.pi * (n : ℝ) ^ (3 / 2 : ℝ)) : ℝ) : ℂ) := by
    refine (hmc.congr_left (Eventually.of_forall fun n ↦ ?_)).congr_right ?_
    · change -Ring.multichoose ((-1 / 2 : ℝ) : ℂ) n = _
      rw [show ((-1 / 2 : ℝ) : ℂ) = (-1 / 2 : ℂ) by push_cast; ring,
        multichoose_neg_half_eq_sqrtOneSubCoeff]
      push_cast; ring
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := by positivity
      rw [hGamma]
      have hpow : (n : ℂ) ^ (((-1 / 2 : ℝ) : ℂ) - 1) = (((n : ℝ) ^ (-3 / 2 : ℝ) : ℝ) : ℂ) := by
        rw [show ((-1 / 2 : ℝ) : ℂ) - 1 = ((-3 / 2 : ℝ) : ℂ) by push_cast; ring,
          ← Complex.ofReal_natCast, ← Complex.ofReal_cpow hn_pos.le]
      have hnr : (n : ℝ) ^ (-3 / 2 : ℝ) = ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
        rw [show (-3 / 2 : ℝ) = -(3 / 2 : ℝ) by ring, Real.rpow_neg hn_pos.le]
      rw [hpow, hnr]
      have hpi_ne : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
      have hn32_ne : (((n : ℝ) ^ (3 / 2 : ℝ) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (by positivity)
      push_cast; field_simp [hpi_ne, hn32_ne]
  have hlo := heqC.isLittleO
  change (fun n : ℕ ↦ -sqrtOneSubCoeff n - _) =o[atTop] _
  rw [Asymptotics.isLittleO_iff] at hlo ⊢
  intro ε hε
  filter_upwards [hlo hε] with n hn
  simpa only [Pi.sub_apply, ← Complex.ofReal_sub, Complex.norm_real] using hn

theorem neg_sqrtOneSubCoeff_pos {n : ℕ} (hn : 1 ≤ n) : 0 < -sqrtOneSubCoeff n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction m with
  | zero =>
    have hs0 : sqrtOneSubCoeff 0 = 1 := by simp [sqrtOneSubCoeff]
    have h := sqrtOneSubCoeff_recurrence 0; push_cast at h; rw [hs0] at h; linarith
  | succ m ih =>
    have h := sqrtOneSubCoeff_recurrence (m + 1)
    have hpos : 0 < (2 * ((m : ℝ) + 1) - 1) * (-sqrtOneSubCoeff (m + 1)) :=
      mul_pos (by linarith) ih
    have hm2 : (0 : ℝ) < 2 * ((m : ℝ) + 1 + 1) := by positivity
    push_cast at h
    nlinarith

theorem n_rpow_mul_neg_sqrtOneSubCoeff_bounds {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) ^ (3 / 2 : ℝ) * (-sqrtOneSubCoeff n) ≤ 1 / 2 ∧
      0 ≤ 2 * Real.sqrt Real.pi * (n : ℝ) ^ (3 / 2 : ℝ) * (-sqrtOneSubCoeff n) - 1 ∧
      2 * Real.sqrt Real.pi * (n : ℝ) ^ (3 / 2 : ℝ) * (-sqrtOneSubCoeff n) - 1 ≤ 2 / (n : ℝ) := by
  let r : ℕ → ℝ := fun k ↦
    2 * Real.sqrt Real.pi * (k : ℝ) ^ (3 / 2 : ℝ) * (-sqrtOneSubCoeff k)
  have hr_lim : Tendsto r atTop (𝓝 1) := by
    have hne : ∀ᶠ k : ℕ in atTop,
        1 / (2 * Real.sqrt Real.pi * (k : ℝ) ^ (3 / 2 : ℝ)) ≠ 0 := by
      filter_upwards [eventually_ge_atTop 1] with k _
      positivity
    have ht := (Asymptotics.isEquivalent_iff_tendsto_one hne).mp neg_sqrtOneSubCoeff_isEquivalent
    refine ht.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k _
    dsimp [r]; field_simp
  have hr1 : r 1 = Real.sqrt Real.pi := by
    have hs0 : sqrtOneSubCoeff 0 = 1 := by simp [sqrtOneSubCoeff]
    have hs1 : sqrtOneSubCoeff 1 = -1 / 2 := by
      have h := sqrtOneSubCoeff_recurrence 0; push_cast at h; rw [hs0] at h; linarith
    dsimp [r]; rw [Nat.cast_one, Real.one_rpow, hs1]; ring
  have hr_pos : ∀ k ≥ 1, 0 < r k := fun k hk ↦ by
    dsimp [r]; exact mul_pos (by positivity) (neg_sqrtOneSubCoeff_pos hk)
  have hsq_rat : ∀ k ≥ 1,
      (r (k + 1) / r k) ^ 2 = (4 * (k : ℝ) ^ 3 - 3 * (k : ℝ) + 1) / (4 * (k : ℝ) ^ 3) := by
    intro k hk
    have hk_pos : (0 : ℝ) < k := by positivity
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hs_pos := neg_sqrtOneSubCoeff_pos hk
    have hrec := sqrtOneSubCoeff_recurrence k
    have hs_rat : (-sqrtOneSubCoeff (k + 1)) / (-sqrtOneSubCoeff k) =
        (2 * (k : ℝ) - 1) / (2 * ((k : ℝ) + 1)) := by
      rw [div_eq_div_iff hs_pos.ne' (by positivity)]
      linarith
    have hratio : r (k + 1) / r k =
        (((k : ℝ) + 1) / (k : ℝ)) ^ (3 / 2 : ℝ) *
          ((-sqrtOneSubCoeff (k + 1)) / (-sqrtOneSubCoeff k)) := by
      dsimp [r]; rw [Nat.cast_add, Nat.cast_one, Real.div_rpow hk1_pos.le hk_pos.le]
      field_simp [hs_pos.ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']
    rw [hratio, hs_rat, mul_pow, ← Real.rpow_natCast (_ ^ (3 / 2 : ℝ)),
      ← Real.rpow_mul (by positivity)]
    norm_num
    rw [div_pow]; field_simp; ring
  have hr_step_le : ∀ k ≥ 1, r (k + 1) ≤ r k := fun k hk ↦ by
    have hk_pos := hr_pos k hk
    have hk1_pos := hr_pos (k + 1) (by omega)
    have hsq_le : (r (k + 1) / r k) ^ 2 ≤ 1 ^ 2 := by
      rw [hsq_rat k hk, one_pow, div_le_one (by positivity)]
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      nlinarith
    have hdiv_le : r (k + 1) / r k ≤ 1 :=
      le_of_pow_le_pow_left₀ two_ne_zero zero_le_one hsq_le
    rwa [div_le_one hk_pos] at hdiv_le
  have hanti : Antitone fun m : ℕ ↦ r (m + 1) :=
    antitone_nat_of_succ_le fun m ↦ hr_step_le (m + 1) (Nat.succ_pos m)
  have hr_le_r1 : r n ≤ r 1 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simpa [Nat.zero_add] using hanti (Nat.zero_le m)
  have hhalf : (n : ℝ) ^ (3 / 2 : ℝ) * (-sqrtOneSubCoeff n) ≤ 1 / 2 := by
    have h1 := hr_le_r1
    rw [hr1] at h1
    dsimp [r] at h1
    have hpi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    nlinarith
  have hr_ge_one : 1 ≤ r n := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have hlim_shift : Tendsto (fun j : ℕ ↦ r (j + 1)) atTop (𝓝 1) :=
      hr_lim.comp (tendsto_add_atTop_nat 1)
    exact hanti.le_of_tendsto hlim_shift m
  have hr1_lt_two : r 1 ≤ 2 := by
    rw [hr1]
    have hsq : (Real.sqrt Real.pi) ^ 2 ≤ (2 : ℝ) ^ 2 := by
      rw [Real.sq_sqrt Real.pi_pos.le]; linarith [Real.pi_lt_four]
    exact le_of_pow_le_pow_left₀ two_ne_zero zero_le_two hsq
  have hdiff_step : ∀ k ≥ 1, r k - r (k + 1) ≤ 2 / (k : ℝ) - 2 / ((k : ℝ) + 1) := by
    intro k hk
    have hk_pos := hr_pos k hk
    have hk1_pos := hr_pos (k + 1) (by omega)
    have hrat_le1 : r (k + 1) / r k ≤ 1 := (div_le_one hk_pos).mpr (hr_step_le k hk)
    have hrat_nn : 0 ≤ r (k + 1) / r k := by positivity
    have hsq_le_self : (r (k + 1) / r k) ^ 2 ≤ r (k + 1) / r k := by nlinarith
    have hone_sub : 1 - r (k + 1) / r k ≤ 1 / ((k : ℝ) * ((k : ℝ) + 1)) := by
      have h1 : 1 - r (k + 1) / r k ≤ 1 - (r (k + 1) / r k) ^ 2 := by linarith
      refine h1.trans ?_
      rw [hsq_rat k hk]
      have hkc : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have hd1 : (0 : ℝ) < 4 * (k : ℝ) ^ 3 := by positivity
      have hd2 : (0 : ℝ) < (k : ℝ) * ((k : ℝ) + 1) := by positivity
      have hsub : 1 - (4 * (k : ℝ) ^ 3 - 3 * (k : ℝ) + 1) / (4 * (k : ℝ) ^ 3) =
          (3 * (k : ℝ) - 1) / (4 * (k : ℝ) ^ 3) := by field_simp; ring
      rw [hsub, div_le_div_iff₀ hd1 hd2]
      have hcub : 0 ≤ ((k : ℝ) - 1) * (4 * (k : ℝ) ^ 2 + (k : ℝ) - 1) :=
        mul_nonneg (by linarith) (by nlinarith)
      nlinarith
    have hrk_le2 : r k ≤ 2 := by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
      exact (show r (j + 1) ≤ r 1 by simpa using hanti (Nat.zero_le j)).trans hr1_lt_two
    have hprod : r k * (1 - r (k + 1) / r k) = r k - r (k + 1) := by
      field_simp [hk_pos.ne']
    have htel : 2 * (1 / ((k : ℝ) * ((k : ℝ) + 1))) = 2 / (k : ℝ) - 2 / ((k : ℝ) + 1) := by
      have : (k : ℝ) ≠ 0 := by positivity
      have : (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp; ring
    calc r k - r (k + 1)
      _ = r k * (1 - r (k + 1) / r k) := hprod.symm
      _ ≤ 2 * (1 / ((k : ℝ) * ((k : ℝ) + 1))) :=
          mul_le_mul hrk_le2 hone_sub (by linarith) zero_le_two
      _ = 2 / (k : ℝ) - 2 / ((k : ℝ) + 1) := htel
  have htel_M : ∀ M : ℕ, r n - r (M + n) ≤ 2 / (n : ℝ) - 2 / ((M + n : ℕ) : ℝ) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      have hstep := hdiff_step (M + n) (by omega)
      have hcast : ((M + 1 + n : ℕ) : ℝ) = ((M + n : ℕ) : ℝ) + 1 := by
        rw [Nat.succ_add]; push_cast; ring
      rw [hcast]
      rw [Nat.succ_add]
      linarith
  have htel_lim : Tendsto (fun M : ℕ ↦ r n - r (M + n)) atTop (𝓝 (r n - 1)) :=
    tendsto_const_nhds.sub (hr_lim.comp (tendsto_add_atTop_nat n))
  have hrhs_lim : Tendsto (fun M : ℕ ↦ 2 / (n : ℝ) - 2 / ((M + n : ℕ) : ℝ)) atTop
      (𝓝 (2 / (n : ℝ) - 0)) :=
    tendsto_const_nhds.sub
      (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat n)))
  have hub : r n - 1 ≤ 2 / (n : ℝ) := by
    simpa only [sub_zero] using le_of_tendsto_of_tendsto htel_lim hrhs_lim
      (Eventually.of_forall htel_M)
  exact ⟨hhalf, by dsimp [r] at hr_ge_one; linarith, hub⟩

/-- Limit of the normalized ratio `sqrtLogCoeff n / (-sqrtOneSubCoeff n) - log n`:
$$\frac{b_n}{-s_n} - \log n = 2 H_{2n - 2} - H_{n - 1} - 2 - \log n \longrightarrow
\gamma + 2\log 2 - 2.$$ -/
theorem tendsto_sqrtLogCoeff_div_neg_sqrtOneSubCoeff_sub_log :
    Tendsto (fun n : ℕ ↦ sqrtLogCoeff n / (-sqrtOneSubCoeff n) - Real.log n)
      atTop (𝓝 (Real.eulerMascheroniConstant + 2 * Real.log 2 - 2)) := by
  have hγ := Real.tendsto_harmonic_sub_log
  have ht1 : Tendsto (fun n : ℕ ↦ 2 * n - 2) atTop atTop :=
    tendsto_atTop.mpr fun B ↦ (eventually_ge_atTop (B + 2)).mono fun n hn ↦ by omega
  have ht2 : Tendsto (fun n : ℕ ↦ n - 1) atTop atTop :=
    tendsto_atTop.mpr fun B ↦ (eventually_ge_atTop (B + 1)).mono fun n hn ↦ by omega
  have hlim1 : Tendsto (fun n : ℕ ↦ (harmonic (2 * n - 2) : ℝ) - Real.log ((2 * n - 2 : ℕ) : ℝ))
      atTop (𝓝 Real.eulerMascheroniConstant) := hγ.comp ht1
  have hlim2 : Tendsto (fun n : ℕ ↦ (harmonic (n - 1) : ℝ) - Real.log ((n - 1 : ℕ) : ℝ))
      atTop (𝓝 Real.eulerMascheroniConstant) := hγ.comp ht2
  have hrat_one : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / (n : ℝ)) atTop (𝓝 1) := by
    have h := tendsto_const_nhds (x := (1 : ℝ)).sub
      (tendsto_const_nhds (x := (1 : ℝ)).div_atTop tendsto_natCast_atTop_atTop)
    rwa [sub_zero] at h
  have hlog_rat : Tendsto (fun n : ℕ ↦ Real.log (1 - 1 / (n : ℝ))) atTop (𝓝 0) := by
    have h := ((Real.continuousAt_log one_ne_zero).tendsto.comp hrat_one)
    rwa [Real.log_one] at h
  have hcomb : Tendsto (fun n : ℕ ↦
      2 * ((harmonic (2 * n - 2) : ℝ) - Real.log ((2 * n - 2 : ℕ) : ℝ)) -
        ((harmonic (n - 1) : ℝ) - Real.log ((n - 1 : ℕ) : ℝ)) +
        2 * Real.log 2 + Real.log (1 - 1 / (n : ℝ)) - 2)
      atTop (𝓝 (Real.eulerMascheroniConstant + 2 * Real.log 2 - 2)) := by
    have h := (((hlim1.const_mul 2).sub hlim2).add_const (2 * Real.log 2)).add hlog_rat
      |>.sub_const 2
    have hval : 2 * Real.eulerMascheroniConstant - Real.eulerMascheroniConstant +
        2 * Real.log 2 + 0 - 2 = Real.eulerMascheroniConstant + 2 * Real.log 2 - 2 := by ring
    rwa [hval] at h
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn1 : 1 ≤ n := by omega
  have hs_ne : -sqrtOneSubCoeff n ≠ 0 := (neg_sqrtOneSubCoeff_pos hn1).ne'
  rw [sqrtLogCoeff_eq_harmonic hn1, mul_div_cancel_left₀ _ hs_ne]
  have hn_pos : (0 : ℝ) < n := by positivity
  have hnm1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
    have : 1 ≤ n - 1 := by omega
    exact_mod_cast this
  have h2n2_eq : ((2 * n - 2 : ℕ) : ℝ) = 2 * ((n - 1 : ℕ) : ℝ) := by
    have : 2 * n - 2 = 2 * (n - 1) := by omega
    rw [this, Nat.cast_mul, Nat.cast_ofNat]
  have hdiv_eq : 1 - 1 / (n : ℝ) = ((n - 1 : ℕ) : ℝ) / (n : ℝ) := by
    rw [Nat.cast_sub hn1, Nat.cast_one]; field_simp [hn_pos.ne']
  rw [h2n2_eq, Real.log_mul two_ne_zero hnm1_pos.ne', hdiv_eq,
    Real.log_div hnm1_pos.ne' hn_pos.ne']
  ring

/-- Asymptotic expansion of `sqrtLogCoeff n` (`main.tex:599`):
$$2\sqrt{\pi}\, n^{3/2}\, [z^n]\bigl(\sqrt{1 - z}\,\log(1 - z)\bigr) - \log n \longrightarrow
\gamma + 2\log 2 - 2.$$ -/
theorem sqrtLogCoeff_asymptotic :
    Tendsto (fun n : ℕ ↦
      2 * Real.sqrt Real.pi * (n : ℝ) ^ (3 / 2 : ℝ) * sqrtLogCoeff n - Real.log n)
      atTop (𝓝 (Real.eulerMascheroniConstant + 2 * Real.log 2 - 2)) := by
  let r : ℕ → ℝ := fun n ↦
    2 * Real.sqrt Real.pi * (n : ℝ) ^ (3 / 2 : ℝ) * (-sqrtOneSubCoeff n)
  have hr_lim : Tendsto r atTop (𝓝 1) := by
    have hne : ∀ᶠ n : ℕ in atTop,
        1 / (2 * Real.sqrt Real.pi * (n : ℝ) ^ (3 / 2 : ℝ)) ≠ 0 := by
      filter_upwards [eventually_ge_atTop 1] with n _
      positivity
    have ht := (Asymptotics.isEquivalent_iff_tendsto_one hne).mp neg_sqrtOneSubCoeff_isEquivalent
    refine ht.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n _
    dsimp [r]; field_simp
  have hsqrt_atTop : Tendsto (fun n : ℕ ↦ Real.sqrt n) atTop atTop := by
    refine tendsto_atTop.mpr fun B ↦ ?_
    filter_upwards [eventually_ge_atTop (Nat.ceil (max B 0 ^ 2))] with n hn
    have h1 : max B 0 ^ 2 ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
    have h2 : max B 0 ≤ Real.sqrt n := by
      rw [← Real.sqrt_sq (le_max_right B 0)]
      exact Real.sqrt_le_sqrt h1
    exact (le_max_left B 0).trans h2
  have hlog_div : Tendsto (fun n : ℕ ↦ 2 * (Real.log n / (n : ℝ))) atTop (𝓝 0) := by
    have h4 : Tendsto (fun n : ℕ ↦ (4 : ℝ) / Real.sqrt n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hsqrt_atTop
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h4 ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
      positivity
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := by positivity
      have hsq_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
      have hlog_sq : Real.log (Real.sqrt n) ≤ Real.sqrt n := by
        linarith [Real.log_le_sub_one_of_pos hsq_pos]
      have hlog_n : Real.log n ≤ 2 * Real.sqrt n := by
        have hlr : Real.log (Real.sqrt n) = Real.log n / 2 := Real.log_sqrt hn_pos.le
        linarith
      have hdiv_sq : (2 * Real.sqrt n) / (n : ℝ) = 2 / Real.sqrt n := by
        rw [div_eq_div_iff hn_pos.ne' hsq_pos.ne']
        nlinarith [Real.mul_self_sqrt hn_pos.le]
      calc 2 * (Real.log n / (n : ℝ))
        _ ≤ 2 * ((2 * Real.sqrt n) / (n : ℝ)) := by gcongr
        _ = (4 : ℝ) / Real.sqrt n := by rw [hdiv_sq]; ring
  have hr_log : Tendsto (fun n : ℕ ↦ (r n - 1) * Real.log n) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlog_div ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hb := n_rpow_mul_neg_sqrtOneSubCoeff_bounds hn
      exact mul_nonneg hb.2.1 (Real.log_nonneg (by exact_mod_cast hn))
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hb := n_rpow_mul_neg_sqrtOneSubCoeff_bounds hn
      calc (r n - 1) * Real.log n
        _ ≤ (2 / (n : ℝ)) * Real.log n :=
            mul_le_mul_of_nonneg_right hb.2.2 (Real.log_nonneg (by exact_mod_cast hn))
        _ = 2 * (Real.log n / (n : ℝ)) := by ring
  have hmain := hr_log.add (hr_lim.mul tendsto_sqrtLogCoeff_div_neg_sqrtOneSubCoeff_sub_log)
  rw [zero_add, one_mul] at hmain
  refine hmain.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hs_ne : sqrtOneSubCoeff n ≠ 0 := neg_ne_zero.mp (neg_sqrtOneSubCoeff_pos hn).ne'
  dsimp [r]
  field_simp [hs_ne]
  ring

private lemma iteratedDeriv_comp_const_mul_on {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) (c : ℂ) :
    ∀ n : ℕ, ∀ w : ℂ, c * w ∈ U →
      iteratedDeriv n (fun z ↦ f (c * z)) w = c ^ n * iteratedDeriv n f (c * w) := by
  intro n
  induction n generalizing f with
  | zero => intro w _; simp
  | succ n ih =>
    intro w hw
    have hopen : IsOpen {z : ℂ | c * z ∈ U} := hU.preimage (continuous_const.mul continuous_id)
    have hev : deriv (fun z ↦ f (c * z)) =ᶠ[𝓝 w] fun z ↦ c * deriv f (c * z) := by
      filter_upwards [hopen.mem_nhds hw] with z hz
      have hfat := (hf.differentiableAt (hU.mem_nhds hz)).hasDerivAt
      have hmul : HasDerivAt (fun x ↦ c * x) c z := by simpa using (hasDerivAt_id z).const_mul c
      simpa [Function.comp_def, mul_comm] using (hfat.comp z hmul).deriv
    rw [iteratedDeriv_succ', iteratedDeriv_succ', hev.iteratedDeriv_eq n,
      iteratedDeriv_const_mul_field]
    exact (congrArg (c * ·) (ih (hf.analyticOnNhd hU).deriv.differentiableOn w hw)).trans
      (by rw [pow_succ']; ring)

/-- Scaling formula for `analyticJetAtZero` coefficients under `z ↦ f (c * z)`. -/
theorem coeff_analyticJetAtZero_comp_const_mul {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (c : ℂ) (n : ℕ) :
    coeff n (analyticJetAtZero (fun z ↦ f (c * z))) = c ^ n * coeff n (analyticJetAtZero f) := by
  obtain ⟨r, hr, hball⟩ := hf.exists_ball_analyticOnNhd
  have hopen : IsOpen (Metric.ball (0 : ℂ) r) := Metric.isOpen_ball
  rw [coeff_analyticJetAtZero, coeff_analyticJetAtZero,
    iteratedDeriv_comp_const_mul_on hopen hball.differentiableOn c n 0
      (by simp [hr]),
    mul_zero, mul_div_assoc]

/-- Subleading $O(n^{-2} (a + 4)^n)$ bound comparing `unaryBinaryCount a n` with
`√(a + 4) * (a + 4)^n * (-sqrtOneSubCoeff n)`. -/
theorem unaryBinaryCount_sub_sqrtOneSubCoeff_isBigO (a : ℕ) :
    (fun n : ℕ ↦ (unaryBinaryCount a n : ℝ) -
      Real.sqrt ((a : ℝ) + 4) * ((a : ℝ) + 4) ^ n * (-sqrtOneSubCoeff n)) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-2 : ℝ) * ((a : ℝ) + 4) ^ n := by
  set A : ℝ := (a : ℝ) + 4
  have hA_pos : 0 < A := by dsimp [A]; positivity
  set D := rescaledDeltaDomain (ubRadius a) (ubDeltaAngle a) (ubDeltaOuter a)
  set ρ : ℂ := (ubRadius a : ℂ)
  let E : ℂ → ℂ := fun z ↦ (1 + analyticUBParam a z) - 2 -
    (-(Real.sqrt A : ℂ)) * (1 - z / ρ) ^ (-((-1 / 2 : ℝ) : ℂ))
  have hE_diff : DifferentiableOn ℂ E D := by
    have h1 : DifferentiableOn ℂ (fun z : ℂ ↦ 1 + analyticUBParam a z) D :=
      (differentiableOn_const 1).add (differentiableOn_analyticUBParam a)
    have h2 : DifferentiableOn ℂ (fun z : ℂ ↦ (1 - z / ρ) ^ (-((-1 / 2 : ℝ) : ℂ))) D :=
      ((differentiableOn_const 1).sub (differentiableOn_id.div_const ρ)).cpow_const
        fun z hz ↦ one_sub_div_mem_slitPlane_of_mem_rescaledDeltaDomain (ubDeltaAngle_pos a).le hz
    exact (h1.sub (differentiableOn_const 2)).sub (h2.const_mul _)
  have hE_O : E =O[𝓝[D] ρ] fun z : ℂ ↦ ‖1 - z / ρ‖ ^ (-(-1 : ℝ)) :=
    (local_expansion_one_add_analyticUBParam a).congr_right fun _ ↦ by dsimp [ρ]; norm_num
  have htrans := isBigO_iteratedDeriv_div_factorial_of_deltaDomain
    (ubDeltaAngle_pos a) (ubDeltaAngle_lt_pi_div_two a) (one_lt_ubDeltaOuter a)
    (ubRadius_ne_zero a) hE_diff (-1 : ℝ) hE_O
  have hsqrt_diff : DifferentiableOn ℂ (fun w : ℂ ↦ (1 - w) ^ (1 / 2 : ℂ))
      (Metric.ball (0 : ℂ) 1) := by
    refine ((differentiableOn_const 1).sub differentiableOn_id).cpow_const fun w hw ↦ ?_
    rw [Metric.mem_ball, dist_zero_right] at hw
    change 1 - w ∈ Complex.slitPlane
    refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
    rw [Complex.sub_re, Complex.one_re]; linarith [Complex.re_le_norm w]
  have hcoeff_E : ∀ n ≥ 1, iteratedDeriv n E 0 / (n.factorial : ℂ) =
      (((unaryBinaryCount a n : ℝ) -
        Real.sqrt A * A ^ n * (-sqrtOneSubCoeff n) : ℝ) : ℂ) := by
    intro n hn
    have hopen : IsOpen D := isOpen_rescaledDeltaDomain (ubDeltaAngle_pos a).le
      ((ubDeltaAngle_lt_pi_div_two a).trans (half_lt_self Real.pi_pos))
    have h0D : (0 : ℂ) ∈ D :=
      ball_subset_ubDeltaDomain a (Metric.mem_ball_self (ubRadius_pos a))
    have han1 : AnalyticAt ℂ (fun z : ℂ ↦ 1 + analyticUBParam a z) 0 :=
      analyticAt_const.add (analyticAt_zero_analyticUBParam a)
    have han2 : AnalyticAt ℂ (fun _ : ℂ ↦ (2 : ℂ)) 0 := analyticAt_const
    have han12 : AnalyticAt ℂ (fun z : ℂ ↦ (1 + analyticUBParam a z) - 2) 0 :=
      han1.sub han2
    have han3 : AnalyticAt ℂ (fun z : ℂ ↦
        (-(Real.sqrt A : ℂ)) * (1 - z / ρ) ^ (-((-1 / 2 : ℝ) : ℂ))) 0 := by
      have hd : DifferentiableOn ℂ (fun z : ℂ ↦
          (-(Real.sqrt A : ℂ)) * (1 - z / ρ) ^ (-((-1 / 2 : ℝ) : ℂ))) D :=
        (((differentiableOn_const 1).sub (differentiableOn_id.div_const ρ)).cpow_const
          fun z hz ↦ one_sub_div_mem_slitPlane_of_mem_rescaledDeltaDomain
            (ubDeltaAngle_pos a).le hz).const_mul _
      exact (hd.analyticOnNhd hopen) 0 h0D
    rw [← coeff_analyticJetAtZero,
      show E = fun z ↦ ((1 + analyticUBParam a z) - 2) -
        (-(Real.sqrt A : ℂ)) * (1 - z / ρ) ^ (-((-1 / 2 : ℝ) : ℂ)) from rfl,
      analyticJetAtZero_sub han12 han3,
      analyticJetAtZero_sub han1 han2,
      analyticJetAtZero_const_mul,
      map_sub, map_sub, coeff_C_mul,
      coeff_analyticJetAtZero, iteratedDeriv_one_add_analyticUBParam_div_factorial,
      analyticJetAtZero_const,
      show coeff n (PowerSeries.C (2 : ℂ)) = 0 by
        rcases n with _ | m; · omega
        · exact coeff_succ_C,
      coeff_analyticJetAtZero]
    have hfun_eq : (fun z : ℂ ↦ (1 - z / ρ) ^ (-((-1 / 2 : ℝ) : ℂ))) =
        fun z : ℂ ↦ (1 - ((a : ℂ) + 4) * z) ^ (1 / 2 : ℂ) := by
      ext z
      rw [show -((-1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) by push_cast; ring]
      dsimp [ρ]; rw [one_sub_div_ubRadius_eq]
    have hopen1 : IsOpen (Metric.ball (0 : ℂ) 1) := Metric.isOpen_ball
    rw [hfun_eq,
      iteratedDeriv_comp_const_mul_on hopen1 hsqrt_diff ((a : ℂ) + 4) n 0
        (by simp),
      mul_zero, mul_div_assoc, iteratedDeriv_one_sub_cpow_half]
    dsimp [A]; push_cast; ring
  rw [Asymptotics.isBigO_iff] at htrans ⊢
  obtain ⟨C, hC⟩ := htrans
  refine ⟨C, ?_⟩
  filter_upwards [hC, eventually_ge_atTop 1] with n hn hn1
  have hnorm_lhs : ‖iteratedDeriv n E 0 / (n.factorial : ℂ)‖ =
      ‖(unaryBinaryCount a n : ℝ) - Real.sqrt A * A ^ n * (-sqrtOneSubCoeff n)‖ := by
    rw [hcoeff_E n hn1, Complex.norm_real]
  have hnorm_ρ : (‖ρ‖ ^ n)⁻¹ = A ^ n := by
    dsimp [ρ, ubRadius, A]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hA_pos), inv_pow, inv_inv]
  rw [hnorm_lhs, show (-1 : ℝ) - 1 = -2 by norm_num, hnorm_ρ] at hn
  exact hn

end Papers.arxiv_2106_14782
