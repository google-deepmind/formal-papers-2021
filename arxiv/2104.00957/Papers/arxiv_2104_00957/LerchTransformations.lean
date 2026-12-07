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

public import PaperLib.Analysis.Prestarlike.Basic
public import PaperLib.Analysis.SpecialFunctions.LerchTranscendent
public import PaperLib.NumberTheory.LSeries.HurwitzLerchContinuation
public import Papers.arxiv_2104_00957.TransformationFormulas

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Exponentially Damped Hurwitz Zeta Sums and Lerch Transcendent Transformations

This module formalizes in Lean with standard Lean axioms the Hurwitz–Lerch transcendent bridges
(including the slit-plane extension `hurwitzLerchPhiSlit` on $\mathbb{C} \setminus [1, \infty)$),
the repaired DLMF 25.14.5 integral representation with Note 4 witnesses for the missing
$1/\Gamma(s)$ factor in `main.tex` line 303, the exponentially damped transformation formula
Eq. (4.4) (`expSumPlus` and `expSumMinus`), and its $c = 0$ reductions back to Eqs. (4.2) and
(4.3) from Section 4 of R. B. Paris, *"A note on some infinite sums of Hurwitz zeta functions"*,
arXiv:2104.00957v2.

## Main declarations

- `Papers.arxiv_2104_00957.hurwitzLerchPhiSlit`,
  `Papers.arxiv_2104_00957.hurwitzLerchPhiSlit_eq_complex`,
  `Papers.arxiv_2104_00957.hurwitzLerchPhiSlit_ofReal_eq_real_lerchPhi`,
  `Papers.arxiv_2104_00957.hurwitzLerchPhiSlit_eq_tsum`,
  `Papers.arxiv_2104_00957.hurwitzLerchPhiSlit_eq_integral`,
  `Papers.arxiv_2104_00957.hurwitzLerchPhi_eq_tsum`: full slit-plane Lerch transcendent on
  $z \in \mathbb{C} \setminus [1, \infty)$ (`Complex.slitPlaneOne`), Dirichlet series, bridges to
  `Complex.hurwitzLerchPhi` and `Real.lerchPhi`, and repaired DLMF 25.14.5 Laplace–Mellin integral.
- `Papers.arxiv_2104_00957.hurwitzLerchPhi_zero_three_one_ne_unscaled_integral`,
  `Papers.arxiv_2104_00957.hurwitzLerchPhi_half_three_one_ne_unscaled_integral`,
  `Papers.arxiv_2104_00957.hurwitzLerchPhiSlit_neg_two_three_one_ne_unscaled_integral`,
  `Papers.arxiv_2104_00957.hurwitzLerchPhiSlit_neg_two_two_one_ne_complex`: Note 4
  counterexample witnesses showing the missing $1/\Gamma(s)$ factor in `main.tex` line 303 and
  non-trivial extension beyond $\|z\| \le 1$.
- `Papers.arxiv_2104_00957.expSumPlus`, `Papers.arxiv_2104_00957.expSumMinus`,
  `Papers.arxiv_2104_00957.summable_exp_mul_hurwitzZeta_add`,
  `Papers.arxiv_2104_00957.expSumPlus_eq_integral`,
  `Papers.arxiv_2104_00957.expSumMinus_eq_integral`,
  `Papers.arxiv_2104_00957.expSumPlus_eq`, `Papers.arxiv_2104_00957.expSumMinus_eq`:
  exponentially damped sums Eq. (4.4) (`main.tex` lines 292–307).
- `Papers.arxiv_2104_00957.hurwitzLerchPhi_one_eq_hurwitzZeta`,
  `Papers.arxiv_2104_00957.hurwitzLerchPhi_neg_one_eq`,
  `Papers.arxiv_2104_00957.expSumPlus_zero_eq_kappaParam`,
  `Papers.arxiv_2104_00957.expSumMinus_zero_eq_kappaParamTilde`,
  `Papers.arxiv_2104_00957.tendsto_sum_range_expSumMinus_zero`,
  `Papers.arxiv_2104_00957.expSumPlus_zero_rhs_eq`,
  `Papers.arxiv_2104_00957.expSumMinus_zero_rhs_eq`: $c = 0$ specializations (`main.tex`
  line 308).

## Formalization notes

- Section 4, display above Eq. (4.4) (`main.tex` line 303, `arXiv:2104.00957v2`): omits the
  prefactor $1 / \Gamma(s)$ in the integral representation for $\Phi(z, s, \alpha)$ on
  $\mathbb{C} \setminus [1, \infty)$. Repaired in `hurwitzLerchPhiSlit_eq_integral` across all
  $z \in \mathbb{C} \setminus [1, \infty)$, $\mathrm{Re}(s) > 0$, $\mathrm{Re}(\alpha) > 0$, with
  Note 4 counterexample witnesses `hurwitzLerchPhi_zero_three_one_ne_unscaled_integral`,
  `hurwitzLerchPhi_half_three_one_ne_unscaled_integral`, and
  `hurwitzLerchPhiSlit_neg_two_three_one_ne_unscaled_integral`.
-/

public section

open Complex Real Set Filter MeasureTheory
open scoped Topology

namespace Papers.arxiv_2104_00957

private lemma ne_neg_natCast_of_re_pos {α : ℂ} (hα : 0 < α.re) (n : ℕ) : α ≠ -(n : ℂ) :=
  fun hn ↦ by
    linarith [show α.re = -(n : ℝ) by simpa using congrArg Complex.re hn,
      Nat.cast_nonneg (α := ℝ) n]

private lemma ofReal_mul_cpow {r : ℝ} (hr : 0 < r) (z s : ℂ) :
    ((r : ℂ) * z) ^ s = (r : ℂ) ^ s * z ^ s := by
  rcases eq_or_ne z 0 with rfl | hz
  · rcases eq_or_ne s 0 with rfl | hs <;> simp [zero_cpow, *]
  · have hr0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
    rw [cpow_def_of_ne_zero (mul_ne_zero hr0 hz), cpow_def_of_ne_zero hr0,
      cpow_def_of_ne_zero hz, ← Complex.exp_add, Complex.log_ofReal_mul hr hz,
      Complex.ofReal_log hr.le, add_mul]

/-! ### Hurwitz–Lerch Transcendent on $\mathbb{C} \setminus [1, \infty)$ and DLMF 25.14.5 -/

/-- Slit-plane complex Lerch transcendent $\Phi(z, s, \alpha)$ extending `Complex.hurwitzLerchPhi`
to the full slit plane $z \in \mathbb{C} \setminus [1, \infty)$ (`Complex.slitPlaneOne`) when
$\mathrm{Re}(s) > 0$ and $\mathrm{Re}(\alpha) > 0$. -/
noncomputable def hurwitzLerchPhiSlit (z s α : ℂ) : ℂ :=
  let _ := Classical.propDecidable
  if (‖z‖ ≤ 1 ∧ z ≠ 1 ∧ 0 < α.re) ∨ ‖z‖ < 1 ∨ (‖z‖ ≤ 1 ∧ 1 < s.re) then
    Complex.hurwitzLerchPhi z s α
  else if z ∈ Complex.slitPlaneOne ∧ 0 < α.re ∧ 0 < s.re then
    (1 / Complex.Gamma s) *
      ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (s - 1) * Complex.exp (-α * (x : ℂ)) /
        (1 - z * Complex.exp (-(x : ℂ)))
  else 0

/-- Definitional unfolding of `hurwitzLerchPhiSlit`. -/
theorem hurwitzLerchPhiSlit_def (z s α : ℂ) :
    hurwitzLerchPhiSlit z s α =
      let _ := Classical.propDecidable
      if (‖z‖ ≤ 1 ∧ z ≠ 1 ∧ 0 < α.re) ∨ ‖z‖ < 1 ∨ (‖z‖ ≤ 1 ∧ 1 < s.re) then
        Complex.hurwitzLerchPhi z s α
      else if z ∈ Complex.slitPlaneOne ∧ 0 < α.re ∧ 0 < s.re then
        (1 / Complex.Gamma s) *
          ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (s - 1) * Complex.exp (-α * (x : ℂ)) /
            (1 - z * Complex.exp (-(x : ℂ)))
      else 0 := by rfl

/-- Characterization of `Complex.slitPlaneOne` as $\mathbb{C} \setminus [1, \infty)$. -/
theorem mem_slitPlaneOne_iff_not_ge_one {z : ℂ} :
    z ∈ Complex.slitPlaneOne ↔ ¬(z.im = 0 ∧ 1 ≤ z.re) := by
  rw [Complex.mem_slitPlaneOne_iff]
  by_cases h : z.im = 0 <;> simp [h]

private lemma exists_pos_le_norm_den_slitPlaneOne {z : ℂ} (hz : z ∈ Complex.slitPlaneOne) :
    ∃ η : ℝ, 0 < η ∧ ∀ x : ℝ, 0 ≤ x → η ≤ ‖1 - z * Complex.exp (-(x : ℂ))‖ := by
  have hne : ∀ u ∈ Icc (0 : ℝ) 1, 1 - (u : ℂ) * z ≠ 0 := by
    intro u hu h0
    have hu0 : u ≠ 0 := by rintro rfl; simp at h0
    have hupos : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm hu0)
    have hzeq : z = ((u⁻¹ : ℝ) : ℂ) := by
      have h1 : (u : ℂ) * z = 1 := (sub_eq_zero.mp h0).symm
      rw [ofReal_inv]
      exact eq_inv_of_mul_eq_one_right h1
    apply mem_slitPlaneOne_iff_not_ge_one.mp hz
    rw [hzeq]
    exact ⟨ofReal_im _, (ofReal_re _).symm ▸ (one_le_inv₀ hupos).mpr hu.2⟩
  have hcont : Continuous (fun u : ℝ ↦ ‖1 - (u : ℂ) * z‖) := by fun_prop
  obtain ⟨u₀, hu₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one)
    hcont.continuousOn
  refine ⟨‖1 - (u₀ : ℂ) * z‖, norm_pos_iff.mpr (hne u₀ hu₀), fun x hx ↦ ?_⟩
  have hle : ‖1 - (u₀ : ℂ) * z‖ ≤ ‖1 - ((Real.exp (-x) : ℝ) : ℂ) * z‖ :=
    hmin ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)⟩
  rwa [← Complex.ofReal_neg, ← Complex.ofReal_exp, mul_comm z]

/-- Absolute integrability of the Lerch Laplace–Mellin kernel on $(0, \infty)$ for every
$z \in \mathbb{C} \setminus [1, \infty)$ (`Complex.slitPlaneOne`), $\mathrm{Re}(\alpha) > 0$,
and $\mathrm{Re}(s) > 0$. -/
theorem integrableOn_hurwitzLerchKernel {z s α : ℂ} (hz : z ∈ Complex.slitPlaneOne)
    (hα : 0 < α.re) (hs : 0 < s.re) :
    IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) * Complex.exp (-α * (x : ℂ)) /
        (1 - z * Complex.exp (-(x : ℂ)))) (Ioi (0 : ℝ)) := by
  obtain ⟨η, hη, hη_le⟩ := exists_pos_le_norm_den_slitPlaneOne hz
  have hdom : IntegrableOn
      (fun x : ℝ ↦ η⁻¹ * (x ^ (s.re - 1) * Real.exp (-(α.re * x)))) (Ioi (0 : ℝ)) :=
    (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hs hα).const_mul η⁻¹
  have hcont : ContinuousOn (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) * Complex.exp (-α * (x : ℂ)) /
      (1 - z * Complex.exp (-(x : ℂ)))) (Ioi (0 : ℝ)) := fun x hx ↦
    (((Complex.continuousAt_ofReal_cpow_const x (s - 1) (Or.inr (ne_of_gt hx))).mul
      (Complex.continuous_exp.comp (continuous_const.mul continuous_ofReal)).continuousAt).div
      (by fun_prop : Continuous fun u : ℝ ↦ 1 - z * Complex.exp (-(u : ℂ))).continuousAt
      (norm_pos_iff.mp (hη.trans_le (hη_le x (le_of_lt hx))))).continuousWithinAt
  refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hxpos : 0 < x := mem_Ioi.mp hx
  have hden := hη_le x hxpos.le
  rw [norm_div, div_eq_inv_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hxpos, sub_re,
    one_re, Complex.norm_exp, show (-α * (x : ℂ)).re = -(α.re * x) by simp]
  exact mul_le_mul_of_nonneg_right ((inv_le_inv₀ (hη.trans_le hden) hη).mpr hden)
    (mul_nonneg (Real.rpow_nonneg hxpos.le _) (Real.exp_nonneg _))

/-- Agreement of `hurwitzLerchPhiSlit` with `Complex.hurwitzLerchPhi` throughout the latter's
domain of definition (`‖z‖ ≤ 1, z ≠ 1, Re(α) > 0`, or `‖z‖ < 1`, or `‖z‖ ≤ 1, Re(s) > 1`). -/
theorem hurwitzLerchPhiSlit_eq_complex {z s α : ℂ}
    (h : (‖z‖ ≤ 1 ∧ z ≠ 1 ∧ 0 < α.re) ∨ ‖z‖ < 1 ∨ (‖z‖ ≤ 1 ∧ 1 < s.re)) :
    hurwitzLerchPhiSlit z s α = Complex.hurwitzLerchPhi z s α := by
  classical simp only [hurwitzLerchPhiSlit_def, h, ↓reduceIte]

/-- Series representation of `Complex.hurwitzLerchPhi` on $\{‖z‖ < 1\} \cup
\{\|z‖ \le 1,\, \mathrm{Re}(s) > 1\}$ for $\alpha \notin -\mathbb{N}$. -/
theorem hurwitzLerchPhi_eq_tsum {z s α : ℂ} (hconv : ‖z‖ < 1 ∨ (‖z‖ ≤ 1 ∧ 1 < s.re))
    (hα : ∀ n : ℕ, (n : ℂ) + α ≠ 0) :
    Complex.hurwitzLerchPhi z s α = ∑' n : ℕ, z ^ n / ((n : ℂ) + α) ^ s := by
  rcases hconv with hz | ⟨hz, hs⟩
  · rw [Complex.hurwitzLerchPhi_eq_hurwitzLerchZeta_of_norm_lt_one hz s hα,
      hurwitzLerchZeta_of_forall_add_ne_zero z s hα]
  · rw [Complex.hurwitzLerchPhi_eq_hurwitzLerchZeta_of_one_lt_re hz hs α,
      hurwitzLerchZeta_of_forall_add_ne_zero z s hα]

/-- Series representation of `hurwitzLerchPhiSlit` on $\{‖z‖ < 1\} \cup
\{\|z‖ \le 1,\, \mathrm{Re}(s) > 1\}$ for $\alpha \notin -\mathbb{N}$ (`main.tex` line 301). -/
theorem hurwitzLerchPhiSlit_eq_tsum {z s α : ℂ} (hconv : ‖z‖ < 1 ∨ (‖z‖ ≤ 1 ∧ 1 < s.re))
    (hα : ∀ n : ℕ, (n : ℂ) + α ≠ 0) :
    hurwitzLerchPhiSlit z s α = ∑' n : ℕ, z ^ n / ((n : ℂ) + α) ^ s := by
  rw [hurwitzLerchPhiSlit_eq_complex (Or.inr hconv), hurwitzLerchPhi_eq_tsum hconv hα]

/-- Repaired DLMF 25.14.5 integral representation (`main.tex` line 303, restoring the missing
$1/\Gamma(s)$ factor) across the full slit plane $z \in \mathbb{C} \setminus [1, \infty)$
(`Complex.slitPlaneOne`), $\mathrm{Re}(\alpha) > 0$, and $\mathrm{Re}(s) > 0$. -/
theorem hurwitzLerchPhiSlit_eq_integral {z s α : ℂ} (hz : z ∈ Complex.slitPlaneOne)
    (hα : 0 < α.re) (hs : 0 < s.re) :
    hurwitzLerchPhiSlit z s α = (1 / Complex.Gamma s) *
      ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (s - 1) * Complex.exp (-α * (x : ℂ)) /
        (1 - z * Complex.exp (-(x : ℂ))) := by
  classical
  have hz1 : z ≠ 1 := fun h1 ↦ Complex.not_mem_slitPlaneOne_one (h1 ▸ hz)
  rw [hurwitzLerchPhiSlit_def]
  split_ifs with h1 h2
  · have hnorm : ‖z‖ ≤ 1 := by
      rcases h1 with ⟨hz', _⟩ | hz' | ⟨hz', _⟩
      · exact hz'
      · exact hz'.le
      · exact hz'
    rw [Complex.hurwitzLerchPhi_eq_gamma_inv_mul_integral hnorm hz1 hα hs, one_div]
    congr 1; exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ mul_div_assoc' _ _ _
  · rfl
  · exact absurd ⟨hz, hα, hs⟩ h2

/-- Agreement of `hurwitzLerchPhiSlit` with `Real.lerchPhi` for real arguments $z < 1$, $s > 0$,
and $a > 0$. -/
theorem hurwitzLerchPhiSlit_ofReal_eq_real_lerchPhi {z s a : ℝ} (hz : z < 1) (hs : 0 < s)
    (ha : 0 < a) :
    hurwitzLerchPhiSlit (z : ℂ) (s : ℂ) (a : ℂ) = (Real.lerchPhi z s a : ℂ) := by
  have hz_slit : (z : ℂ) ∈ Complex.slitPlaneOne :=
    Complex.mem_slitPlaneOne_iff.mpr (Or.inr (by simpa using hz))
  rw [hurwitzLerchPhiSlit_eq_integral hz_slit (by simpa using ha) (by simpa using hs),
    Real.lerchPhi_eq_integral hs ha hz]
  have hcongr : EqOn (fun x : ℝ ↦ (x : ℂ) ^ ((s : ℂ) - 1) * Complex.exp (-(a : ℂ) * (x : ℂ)) /
      (1 - (z : ℂ) * Complex.exp (-(x : ℂ))))
      (fun x : ℝ ↦ ((x ^ (s - 1) * Real.exp (-(a * x)) / (1 - z * Real.exp (-x)) : ℝ) : ℂ))
      (Ioi (0 : ℝ)) := fun x hx ↦ by
    have hxpos : 0 < x := mem_Ioi.mp hx
    dsimp only
    rw [show (s : ℂ) - 1 = ((s - 1 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow hxpos.le,
      show -(a : ℂ) * (x : ℂ) = ((-(a * x) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp,
      show -(x : ℂ) = ((-x : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_exp]
    push_cast; rfl
  have hi := Complex.ofRealCLM.integral_comp_comm (Real.integrableOn_lerchPhiKernel hs ha hz)
  simp only [Complex.ofRealCLM_apply] at hi
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, hi, Complex.Gamma_ofReal, one_div]
  push_cast; rfl

private lemma complex_hurwitzLerchPhi_eq_integral {z s α : ℂ} (hz : ‖z‖ ≤ 1) (hz1 : z ≠ 1)
    (hα : 0 < α.re) (hs : 0 < s.re) :
    Complex.hurwitzLerchPhi z s α = (1 / Complex.Gamma s) *
      ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (s - 1) * Complex.exp (-α * (x : ℂ)) /
        (1 - z * Complex.exp (-(x : ℂ))) := by
  rw [Complex.hurwitzLerchPhi_eq_gamma_inv_mul_integral hz hz1 hα hs, one_div]
  congr 1; exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ mul_div_assoc' _ _ _

private lemma gamma_three_eq_two : Complex.Gamma (3 : ℂ) = 2 := by
  rw [show (3 : ℂ) = 2 + 1 by norm_num, Complex.Gamma_add_one _ (by norm_num),
    show (2 : ℂ) = 1 + 1 by norm_num, Complex.Gamma_add_one _ (by norm_num),
    Complex.Gamma_one]
  norm_num

/-- Note 4 witness at $z = 0, s = 3, \alpha = 1$: the unscaled integral in `main.tex` line
303 gives $\Gamma(3) = 2 \neq 1 = \Phi(0, 3, 1)$. -/
theorem hurwitzLerchPhi_zero_three_one_ne_unscaled_integral :
    hurwitzLerchPhiSlit 0 3 1 ≠
      ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ ((3 : ℂ) - 1) * Complex.exp (-(1 : ℂ) * (x : ℂ)) /
        (1 - (0 : ℂ) * Complex.exp (-(x : ℂ))) := by
  have hint := hurwitzLerchPhiSlit_eq_integral (z := 0) (s := 3) (α := 1)
    Complex.zero_mem_slitPlaneOne (by norm_num) (by norm_num)
  rw [gamma_three_eq_two] at hint
  have hphi : hurwitzLerchPhiSlit 0 3 1 = 1 := by
    have ha : ∀ n : ℕ, (n : ℂ) + 1 ≠ 0 := fun n h ↦ by
      have hre := congrArg Complex.re h
      simp only [add_re, natCast_re, one_re, zero_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [hurwitzLerchPhiSlit_eq_complex (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩),
      Complex.hurwitzLerchPhi_eq_hurwitzLerchZeta_of_norm_lt_one (by norm_num) 3 ha,
      hurwitzLerchZeta_zero_left 3 ha, one_cpow, div_one]
  intro heq; rw [← heq, hphi] at hint; norm_num at hint

/-- Note 4 witness at $z = 1/2, s = 3, \alpha = 1$: the unscaled integral in `main.tex` line
303 fails by a factor of $\Gamma(3) = 2$. -/
theorem hurwitzLerchPhi_half_three_one_ne_unscaled_integral :
    hurwitzLerchPhiSlit (1 / 2) 3 1 ≠
      ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ ((3 : ℂ) - 1) * Complex.exp (-(1 : ℂ) * (x : ℂ)) /
        (1 - (1 / 2 : ℂ) * Complex.exp (-(x : ℂ))) := by
  have hzs : (1 / 2 : ℂ) ∈ Complex.slitPlaneOne :=
    Complex.mem_slitPlaneOne_iff.mpr (Or.inr (by norm_num))
  have hint := hurwitzLerchPhiSlit_eq_integral hzs (by norm_num : 0 < (1 : ℂ).re)
    (by norm_num : 0 < (3 : ℂ).re)
  rw [gamma_three_eq_two] at hint
  intro heq; rw [← heq] at hint
  have hphi0 : Complex.hurwitzLerchPhi (1 / 2) 3 1 = 0 := by
    rw [← hurwitzLerchPhiSlit_eq_complex (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩)]
    linear_combination 2 * hint
  have ha : ∀ n : ℕ, (n : ℂ) + 1 ≠ 0 := fun n h ↦ by
    have hre := congrArg Complex.re h
    simp only [add_re, natCast_re, one_re, zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hz : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have hsum := hurwitzLerchPhi_eq_tsum (z := 1 / 2) (s := 3) (α := 1) (Or.inl hz) ha
  have hterm : ∀ n : ℕ, (1 / 2 : ℂ) ^ n / ((n : ℂ) + 1) ^ (3 : ℂ) =
      (((1 / 2 : ℝ) ^ n / ((n : ℝ) + 1) ^ (3 : ℕ) : ℝ) : ℂ) := fun n ↦ by
    rw [show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num, cpow_natCast]; push_cast; rfl
  have hhs : HasSum (fun n : ℕ ↦ (((1 / 2 : ℝ) ^ n / ((n : ℝ) + 1) ^ (3 : ℕ) : ℝ) : ℂ)) 0 := by
    have h1 := (summable_hurwitzLerchTerm_of_norm_lt_one hz 3 ha).hasSum
    rw [← hsum, hphi0] at h1
    exact h1.congr_fun fun n ↦ (hterm n).symm
  have hre : HasSum (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n / ((n : ℝ) + 1) ^ (3 : ℕ)) 0 := by
    have h := Complex.reCLM.hasSum hhs
    simpa only [Complex.reCLM_apply, ofReal_re, map_zero] using h
  have hsplit := hre.tsum_eq
  rw [hre.summable.tsum_eq_zero_add] at hsplit
  simp only [pow_zero, Nat.cast_zero, zero_add, one_pow, div_one, Nat.cast_add,
    Nat.cast_one] at hsplit
  have htail : 0 ≤ ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) / ((n : ℝ) + 1 + 1) ^ (3 : ℕ) :=
    tsum_nonneg fun n ↦ by positivity
  linarith

/-- Note 4 witness strictly outside $\|z\| \le 1$ at $z = -2, s = 3, \alpha = 1$: the unscaled
integral in `main.tex` line 303 fails by a factor of $\Gamma(3) = 2$ on `hurwitzLerchPhiSlit`. -/
theorem hurwitzLerchPhiSlit_neg_two_three_one_ne_unscaled_integral :
    hurwitzLerchPhiSlit (-2) 3 1 ≠
      ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ ((3 : ℂ) - 1) * Complex.exp (-(1 : ℂ) * (x : ℂ)) /
        (1 - (-2 : ℂ) * Complex.exp (-(x : ℂ))) := by
  have hzs : (-2 : ℂ) ∈ Complex.slitPlaneOne :=
    Complex.mem_slitPlaneOne_iff.mpr (Or.inr (by norm_num))
  have hint := hurwitzLerchPhiSlit_eq_integral hzs (by norm_num : 0 < (1 : ℂ).re)
    (by norm_num : 0 < (3 : ℂ).re)
  rw [gamma_three_eq_two] at hint
  have hreal : hurwitzLerchPhiSlit (-2) 3 1 = ((Real.lerchPhi (-2) 3 1 : ℝ) : ℂ) := by
    simpa using hurwitzLerchPhiSlit_ofReal_eq_real_lerchPhi (z := -2) (s := 3) (a := 1)
      (by norm_num) (by norm_num) (by norm_num)
  have hne : hurwitzLerchPhiSlit (-2) 3 1 ≠ 0 := by
    rw [hreal, ne_eq, ofReal_eq_zero]
    exact (Real.lerchPhi_pos (by norm_num) (by norm_num) (by norm_num)).ne'
  intro heq; rw [← heq] at hint; exact hne (by linear_combination 2 * hint)

/-- Non-triviality witness outside $\|z\| \le 1$: at $z = -2, s = 2, \alpha = 1$,
`hurwitzLerchPhiSlit (-2) 2 1` is strictly positive (`Real.lerchPhi (-2) 2 1 > 0`), whereas
`Complex.hurwitzLerchPhi (-2) 2 1` returns `0`. -/
theorem hurwitzLerchPhiSlit_neg_two_two_one_ne_complex :
    hurwitzLerchPhiSlit (-2) 2 1 ≠ Complex.hurwitzLerchPhi (-2) 2 1 := by
  have h0 : Complex.hurwitzLerchPhi (-2) 2 1 = 0 := by
    rw [Complex.hurwitzLerchPhi_def]
    split_ifs with h1 h2
    · linarith [show (‖(-2 : ℂ)‖ : ℝ) = 2 by simp]
    · rcases h2 with hlt | ⟨hle, _⟩ <;> linarith [show (‖(-2 : ℂ)‖ : ℝ) = 2 by simp]
    · rfl
  have hreal : hurwitzLerchPhiSlit (-2) 2 1 = ((Real.lerchPhi (-2) 2 1 : ℝ) : ℂ) := by
    simpa using hurwitzLerchPhiSlit_ofReal_eq_real_lerchPhi (z := -2) (s := 2) (a := 1)
      (by norm_num) (by norm_num) (by norm_num)
  rw [h0, hreal, ne_eq, ofReal_eq_zero]
  exact (Real.lerchPhi_pos (by norm_num) (by norm_num) (by norm_num)).ne'

/-! ### Exponentially Damped Hurwitz Zeta Sums: Eq. (4.4) -/

/-- The exponentially damped shifted Hurwitz zeta sum
$S_+(s; a, b, c) = \sum_{k=0}^{\infty} e^{-ck} \zeta(s, ka + b)$. -/
noncomputable def expSumPlus (s : ℂ) (a b c : ℝ) : ℂ :=
  ∑' k : ℕ, (Real.exp (-c * (k : ℝ)) : ℂ) * hurwitzZeta s (((k : ℝ) * a + b : ℝ) : ℂ)

/-- Definitional unfolding of `expSumPlus`. -/
theorem expSumPlus_def (s : ℂ) (a b c : ℝ) :
    expSumPlus s a b c =
      ∑' k : ℕ, (Real.exp (-c * (k : ℝ)) : ℂ) * hurwitzZeta s (((k : ℝ) * a + b : ℝ) : ℂ) := by
  rfl

/-- The alternating exponentially damped shifted Hurwitz zeta sum
$S_-(s; a, b, c) = \sum_{k=0}^{\infty} (-1)^k e^{-ck} \zeta(s, ka + b)$. -/
noncomputable def expSumMinus (s : ℂ) (a b c : ℝ) : ℂ :=
  ∑' k : ℕ, (-1 : ℂ) ^ k * (Real.exp (-c * (k : ℝ)) : ℂ) *
    hurwitzZeta s (((k : ℝ) * a + b : ℝ) : ℂ)

/-- Definitional unfolding of `expSumMinus`. -/
theorem expSumMinus_def (s : ℂ) (a b c : ℝ) :
    expSumMinus s a b c =
      ∑' k : ℕ, (-1 : ℂ) ^ k * (Real.exp (-c * (k : ℝ)) : ℂ) *
        hurwitzZeta s (((k : ℝ) * a + b : ℝ) : ℂ) := by
  rfl

/-- Absolute summability of $\sum_{k=0}^{\infty} e^{-ck} \zeta(s, ka + b)$ for
$\mathrm{Re}(s) > 1$ and $a, b, c > 0$. -/
theorem summable_exp_mul_hurwitzZeta_add {s : ℂ} (hs : 1 < s.re) {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    Summable (fun k : ℕ ↦ (Real.exp (-c * (k : ℝ)) : ℂ) *
      hurwitzZeta s (((k : ℝ) * a + b : ℝ) : ℂ)) := by
  let N₀ : ℕ := Nat.ceil (1 / a)
  rw [← summable_nat_add_iff N₀]
  have hgeom : Summable (fun k : ℕ ↦
      ((1 + 1 / (s.re - 1)) * Real.exp (-c * (N₀ : ℝ))) * (Real.exp (-c)) ^ k) :=
    (summable_geometric_of_lt_one (Real.exp_pos (-c)).le
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc))).mul_left _
  refine Summable.of_norm_bounded hgeom fun k ↦ ?_
  have hge1 : 1 ≤ ((k + N₀ : ℕ) : ℝ) * a + b := by
    have h1 : 1 ≤ (N₀ : ℝ) * a := (div_le_iff₀ ha).mp (Nat.le_ceil _)
    have h2 : (N₀ : ℝ) * a ≤ ((k + N₀ : ℕ) : ℝ) * a :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_left N₀ k) ha.le
    linarith [hb]
  have hzeta := norm_hurwitzZeta_le_of_one_lt_re hs hge1
  have hrpow : (((k + N₀ : ℕ) : ℝ) * a + b) ^ (1 - s.re) ≤ 1 :=
    (Real.rpow_le_rpow_of_nonpos zero_lt_one hge1 (by linarith)).trans_eq (Real.one_rpow _)
  have hzeta' : ‖hurwitzZeta s ((((k + N₀ : ℕ) : ℝ) * a + b : ℝ) : ℂ)‖ ≤ 1 + 1 / (s.re - 1) :=
    hzeta.trans (by nlinarith [show (0 : ℝ) ≤ 1 + 1 / (s.re - 1) by positivity])
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hexp : Real.exp (-c * ((k + N₀ : ℕ) : ℝ)) =
      Real.exp (-c * (N₀ : ℝ)) * (Real.exp (-c)) ^ k := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  calc Real.exp (-c * (N₀ : ℝ)) * (Real.exp (-c)) ^ k *
        ‖hurwitzZeta s ((((k + N₀ : ℕ) : ℝ) * a + b : ℝ) : ℂ)‖
      ≤ Real.exp (-c * (N₀ : ℝ)) * (Real.exp (-c)) ^ k * (1 + 1 / (s.re - 1)) :=
        mul_le_mul_of_nonneg_left hzeta' (by positivity)
    _ = ((1 + 1 / (s.re - 1)) * Real.exp (-c * (N₀ : ℝ))) * (Real.exp (-c)) ^ k := by ring

private lemma expSum_sigma_eq_integral {s σ : ℂ} (hσ : ‖σ‖ = 1) (hs : 1 < s.re) {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) * Complex.exp (-(b : ℂ) * (x : ℂ)) /
        ((1 - Complex.exp (-(x : ℂ))) * (1 - σ * Complex.exp (-(a : ℂ) * (x : ℂ) - (c : ℂ)))))
      (Ioi (0 : ℝ)) ∧
    (∑' k : ℕ, σ ^ k * (Real.exp (-c * (k : ℝ)) : ℂ) *
        hurwitzZeta s (((k : ℝ) * a + b : ℝ) : ℂ)) =
      (1 / Complex.Gamma s) * ∫ x in Ioi (0 : ℝ),
        (x : ℂ) ^ (s - 1) * Complex.exp (-(b : ℂ) * (x : ℂ)) /
          ((1 - Complex.exp (-(x : ℂ))) *
            (1 - σ * Complex.exp (-(a : ℂ) * (x : ℂ) - (c : ℂ)))) := by
  let K0 : ℝ → ℂ := fun x ↦ (x : ℂ) ^ (s - 1) * Complex.exp (-(b : ℂ) * (x : ℂ)) /
    (1 - Complex.exp (-(x : ℂ)))
  have hK0 : IntegrableOn K0 (Ioi (0 : ℝ)) :=
    integrableOn_hurwitzKernel hs (by rw [ofReal_re]; positivity)
  let F : ℕ → ℝ → ℂ := fun k x ↦ σ ^ k * (Real.exp (-c * (k : ℝ)) : ℂ) *
    ((x : ℂ) ^ (s - 1) * Complex.exp (-(((k : ℝ) * a + b : ℝ) : ℂ) * (x : ℂ)) /
      (1 - Complex.exp (-(x : ℂ))))
  have hF_int : ∀ k : ℕ, Integrable (F k) (volume.restrict (Ioi (0 : ℝ))) := fun k ↦
    (integrableOn_hurwitzKernel hs (by rw [ofReal_re]; positivity)).const_mul _
  have hF_bound : ∀ k : ℕ, ∀ x ∈ Ioi (0 : ℝ), ‖F k x‖ ≤ (Real.exp (-c)) ^ k * ‖K0 x‖ := by
    intro k x hx; have hxpos : 0 < x := mem_Ioi.mp hx; dsimp [F]
    have hexp_eq : Complex.exp (-(((k : ℝ) * a + b : ℝ) : ℂ) * (x : ℂ)) =
        Complex.exp (-(((k : ℝ) * a : ℝ) : ℂ) * (x : ℂ)) * Complex.exp (-(b : ℂ) * (x : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hexp_le : ‖Complex.exp (-(((k : ℝ) * a : ℝ) : ℂ) * (x : ℂ))‖ ≤ 1 := by
      rw [Complex.norm_exp, show (-(((k : ℝ) * a : ℝ) : ℂ) * (x : ℂ)).re = -((k : ℝ) * a * x) by
        simp]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    rw [norm_mul, norm_mul, norm_pow, hσ, one_pow, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, show -c * (k : ℝ) = (k : ℝ) * (-c) by ring,
      Real.exp_nat_mul, hexp_eq,
      show (x : ℂ) ^ (s - 1) * (Complex.exp (-(((k : ℝ) * a : ℝ) : ℂ) * (x : ℂ)) *
          Complex.exp (-(b : ℂ) * (x : ℂ))) / (1 - Complex.exp (-(x : ℂ))) =
        Complex.exp (-(((k : ℝ) * a : ℝ) : ℂ) * (x : ℂ)) * K0 x from by dsimp [K0]; ring,
      norm_mul]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (norm_nonneg _) hexp_le) (pow_nonneg (Real.exp_pos _).le _)
  have hF_sum : Summable (fun k : ℕ ↦ ∫ x in Ioi (0 : ℝ), ‖F k x‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      ((summable_geometric_of_lt_one (Real.exp_pos (-c)).le
        (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc))).mul_right (∫ x in Ioi (0 : ℝ), ‖K0 x‖))
    exact (setIntegral_mono_on (hF_int k).norm (hK0.norm.const_mul ((Real.exp (-c)) ^ k))
      measurableSet_Ioi (hF_bound k)).trans_eq (integral_const_mul _ _)
  have hpw : EqOn (fun x : ℝ ↦ ∑' k : ℕ, F k x)
      (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) * Complex.exp (-(b : ℂ) * (x : ℂ)) /
        ((1 - Complex.exp (-(x : ℂ))) *
          (1 - σ * Complex.exp (-(a : ℂ) * (x : ℂ) - (c : ℂ))))) (Ioi (0 : ℝ)) := by
    intro x hx; have hxpos : 0 < x := mem_Ioi.mp hx
    have hexp_lt : ‖σ * Complex.exp (-(a : ℂ) * (x : ℂ) - (c : ℂ))‖ < 1 := by
      rw [norm_mul, hσ, one_mul, Complex.norm_exp,
        show (-(a : ℂ) * (x : ℂ) - (c : ℂ)).re = -(a * x + c) by simp; ring]
      exact Real.exp_lt_one_iff.mpr (by nlinarith [ha, hxpos, hc])
    have hm := (hasSum_geometric_of_norm_lt_one hexp_lt).mul_left (K0 x)
    dsimp [K0] at hm
    rw [← div_eq_mul_inv, div_div] at hm
    refine (hm.congr_fun fun k ↦ ?_).tsum_eq; dsimp [F]
    rw [mul_pow, ← Complex.exp_nat_mul,
      show (k : ℂ) * (-(a : ℂ) * (x : ℂ) - (c : ℂ)) =
        -(c : ℂ) * (k : ℂ) + -(((k : ℝ) * a : ℝ) : ℂ) * (x : ℂ) by push_cast; ring,
      Complex.exp_add, show -(c : ℂ) * (k : ℂ) = ((-c * (k : ℝ) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp, div_mul_eq_mul_div,
      show -(((k : ℝ) * a + b : ℝ) : ℂ) * (x : ℂ) =
        -(b : ℂ) * (x : ℂ) + -(((k : ℝ) * a : ℝ) : ℂ) * (x : ℂ) by push_cast; ring,
      Complex.exp_add]
    ring
  refine ⟨(integrable_tsum_of_summable_integral_norm _ hF_int hF_sum).congr
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx; exact hpw hx), ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi hpw,
    (hasSum_integral_of_summable_integral_norm hF_int hF_sum).tsum_eq.symm, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  dsimp [F]
  rw [integral_const_mul, mul_left_comm (1 / Complex.Gamma s),
    ← hurwitzZeta_eq_integral hs (by rw [ofReal_re]; positivity), mul_assoc]

/-- Laplace integral representation of $S_+(s; a, b, c)$ (`main.tex` line 295) for
$\mathrm{Re}(s) > 1$ and $a, b, c > 0$. -/
theorem expSumPlus_eq_integral {s : ℂ} (hs : 1 < s.re) {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) * Complex.exp (-(b : ℂ) * (x : ℂ)) /
        ((1 - Complex.exp (-(x : ℂ))) * (1 - Complex.exp (-(a : ℂ) * (x : ℂ) - (c : ℂ)))))
      (Ioi (0 : ℝ)) ∧
    expSumPlus s a b c = (1 / Complex.Gamma s) *
      ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (s - 1) * Complex.exp (-(b : ℂ) * (x : ℂ)) /
        ((1 - Complex.exp (-(x : ℂ))) * (1 - Complex.exp (-(a : ℂ) * (x : ℂ) - (c : ℂ)))) := by
  simpa [expSumPlus_def] using expSum_sigma_eq_integral (σ := 1) norm_one hs ha hb hc

/-- Laplace integral representation of $S_-(s; a, b, c)$ (`main.tex` line 295) for
$\mathrm{Re}(s) > 1$ and $a, b, c > 0$. -/
theorem expSumMinus_eq_integral {s : ℂ} (hs : 1 < s.re) {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) * Complex.exp (-(b : ℂ) * (x : ℂ)) /
        ((1 - Complex.exp (-(x : ℂ))) * (1 + Complex.exp (-(a : ℂ) * (x : ℂ) - (c : ℂ)))))
      (Ioi (0 : ℝ)) ∧
    expSumMinus s a b c = (1 / Complex.Gamma s) *
      ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (s - 1) * Complex.exp (-(b : ℂ) * (x : ℂ)) /
        ((1 - Complex.exp (-(x : ℂ))) * (1 + Complex.exp (-(a : ℂ) * (x : ℂ) - (c : ℂ)))) := by
  simpa [expSumMinus_def, sub_neg_eq_add] using
    expSum_sigma_eq_integral (σ := -1) (by simp) hs ha hb hc

private lemma expSum_sigma_eq {s σ : ℂ} (hσ : ‖σ‖ = 1) (hs : 1 < s.re) {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (∑' k : ℕ, σ ^ k * (Real.exp (-c * (k : ℝ)) : ℂ) *
        hurwitzZeta s (((k : ℝ) * a + b : ℝ) : ℂ)) =
      (a : ℂ) ^ (-s) * ∑' n : ℕ,
        Complex.hurwitzLerchPhi (σ * (Real.exp (-c) : ℂ)) s ((((n : ℝ) + b) / a : ℝ) : ℂ) := by
  have hs0 : 0 < s.re := zero_lt_one.trans hs
  have hc1 : 0 < 1 - Real.exp (-c) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc))
  let G : ℕ → ℝ → ℂ := fun n x ↦
    (x : ℂ) ^ (s - 1) * Complex.exp (-(((n : ℝ) + b : ℝ) : ℂ) * (x : ℂ)) /
      (1 - σ * Complex.exp (-(a : ℂ) * (x : ℂ) - (c : ℂ)))
  have hden_ge : ∀ x ∈ Ioi (0 : ℝ),
      1 - Real.exp (-c) ≤ ‖1 - σ * Complex.exp (-(a : ℂ) * (x : ℂ) - (c : ℂ))‖ := by
    intro x hx; have hxpos : 0 < x := mem_Ioi.mp hx
    have hexp : ‖σ * Complex.exp (-(a : ℂ) * (x : ℂ) - (c : ℂ))‖ ≤ Real.exp (-c) := by
      rw [norm_mul, hσ, one_mul, Complex.norm_exp,
        show (-(a : ℂ) * (x : ℂ) - (c : ℂ)).re = -(a * x + c) by simp; ring]
      exact Real.exp_le_exp.mpr (by nlinarith [ha, hxpos])
    calc 1 - Real.exp (-c)
        ≤ ‖(1 : ℂ)‖ - ‖σ * Complex.exp (-(a : ℂ) * (x : ℂ) - (c : ℂ))‖ := by rw [norm_one]; linarith
      _ ≤ ‖1 - σ * Complex.exp (-(a : ℂ) * (x : ℂ) - (c : ℂ))‖ := norm_sub_norm_le _ _
  have hG_norm : ∀ n : ℕ, ∀ x ∈ Ioi (0 : ℝ),
      ‖G n x‖ ≤ (1 - Real.exp (-c))⁻¹ * (x ^ (s.re - 1) * Real.exp (-(((n : ℝ) + b) * x))) := by
    intro n x hx; have hxpos : 0 < x := mem_Ioi.mp hx; dsimp [G]
    rw [norm_div, div_eq_inv_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos hxpos, sub_re, one_re,
      Complex.norm_exp,
      show (-(((n : ℝ) + b : ℝ) : ℂ) * (x : ℂ)).re = -(((n : ℝ) + b) * x) by simp; ring]
    exact mul_le_mul_of_nonneg_right ((inv_le_inv₀
      (hc1.trans_le (hden_ge x hx)) hc1).mpr (hden_ge x hx))
      (mul_nonneg (Real.rpow_nonneg hxpos.le _) (Real.exp_nonneg _))
  have hG_int : ∀ n : ℕ, Integrable (G n) (volume.restrict (Ioi (0 : ℝ))) := fun n ↦ by
    have hcont : ContinuousOn (G n) (Ioi (0 : ℝ)) := fun x hx ↦
      ((((continuousAt_cpow_const (Complex.ofReal_mem_slitPlane.mpr hx)).comp
          continuous_ofReal.continuousAt).continuousWithinAt).mul
        (Complex.continuous_exp.comp
          (continuous_const.mul continuous_ofReal)).continuousWithinAt).div
        (Continuous.continuousWithinAt (by fun_prop))
        (norm_pos_iff.mp (hc1.trans_le (hden_ge x hx)))
    exact Integrable.mono' ((TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (r := (n : ℝ) + b)
        hs0 (by positivity)).const_mul (1 - Real.exp (-c))⁻¹)
      (hcont.aestronglyMeasurable measurableSet_Ioi)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx; exact hG_norm n x hx)
  have hG_sum : Summable (fun n : ℕ ↦ ∫ x in Ioi (0 : ℝ), ‖G n x‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      ((summable_rpow_neg_shift hb hs).mul_left ((1 - Real.exp (-c))⁻¹ * Real.Gamma s.re))
    have hpos : 0 < (n : ℝ) + b := by positivity
    refine (setIntegral_mono_on (hG_int n).norm
      ((TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hs0 hpos).const_mul _)
      measurableSet_Ioi (hG_norm n)).trans_eq ?_
    rw [integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi hs0 hpos, one_div,
      Real.inv_rpow hpos.le, ← Real.rpow_neg hpos.le]; ring
  have hpw : EqOn (fun x : ℝ ↦ ∑' n : ℕ, G n x)
      (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) * Complex.exp (-(b : ℂ) * (x : ℂ)) /
        ((1 - Complex.exp (-(x : ℂ))) *
          (1 - σ * Complex.exp (-(a : ℂ) * (x : ℂ) - (c : ℂ))))) (Ioi (0 : ℝ)) := by
    intro x hx
    have hexp_lt : ‖Complex.exp (-(x : ℂ))‖ < 1 := by
      rw [Complex.norm_exp, neg_re, ofReal_re]; exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)
    have hm := (hasSum_geometric_of_norm_lt_one hexp_lt).mul_left
      ((x : ℂ) ^ (s - 1) * Complex.exp (-(b : ℂ) * (x : ℂ)) /
        (1 - σ * Complex.exp (-(a : ℂ) * (x : ℂ) - (c : ℂ))))
    rw [← div_eq_mul_inv, div_div,
      mul_comm (1 - σ * Complex.exp (-(a : ℂ) * (x : ℂ) - (c : ℂ)))] at hm
    refine (hm.congr_fun fun n ↦ ?_).tsum_eq; dsimp [G]
    rw [div_mul_eq_mul_div, mul_assoc ((x : ℂ) ^ (s - 1)), ← Complex.exp_nat_mul,
      ← Complex.exp_add]; congr 3; push_cast; ring
  rw [(expSum_sigma_eq_integral hσ hs ha hb hc).2,
    ← setIntegral_congr_fun measurableSet_Ioi hpw,
    (hasSum_integral_of_summable_integral_norm hG_int hG_sum).tsum_eq.symm, ← tsum_mul_left]
  have hz_norm : ‖σ * (Real.exp (-c) : ℂ)‖ < 1 := by
    rw [norm_mul, hσ, one_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc)
  have hz_ne1 : σ * (Real.exp (-c) : ℂ) ≠ 1 := fun h1 ↦ by
    have := congrArg norm h1; rw [norm_one] at this; exact hz_norm.ne this
  have hterm : ∀ n : ℕ, (1 / Complex.Gamma s) * ∫ x in Ioi (0 : ℝ), G n x =
      (a : ℂ) ^ (-s) * Complex.hurwitzLerchPhi (σ * (Real.exp (-c) : ℂ)) s
        ((((n : ℝ) + b) / a : ℝ) : ℂ) := fun n ↦ by
    let g : ℝ → ℂ := fun t ↦ (t : ℂ) ^ (s - 1) *
      Complex.exp (-((((n : ℝ) + b) / a : ℝ) : ℂ) * (t : ℂ)) /
      (1 - (σ * (Real.exp (-c) : ℂ)) * Complex.exp (-(t : ℂ)))
    have hGn_eq : EqOn (G n) (fun x : ℝ ↦ (a : ℂ) ^ (1 - s) * g (a * x)) (Ioi (0 : ℝ)) := by
      intro x _; dsimp [G, g]
      rw [ofReal_mul, ofReal_mul_cpow ha, mul_div_assoc']; simp_rw [← mul_assoc]
      rw [← cpow_add _ _ (ofReal_ne_zero.mpr ha.ne'), show 1 - s + (s - 1) = 0 by ring,
        cpow_zero, one_mul]
      congr 2
      · congr 2; push_cast; field_simp [ha.ne']
      · rw [mul_assoc σ, Complex.ofReal_exp, ← Complex.exp_add]; congr 2; push_cast; ring
    have hcomp := MeasureTheory.integral_comp_mul_left_Ioi g 0 ha
    rw [mul_zero, Complex.real_smul, ofReal_inv] at hcomp
    rw [setIntegral_congr_fun measurableSet_Ioi hGn_eq, integral_const_mul, hcomp,
      ← mul_assoc ((a : ℂ) ^ (1 - s)),
      show (a : ℂ) ^ (1 - s) * (a : ℂ)⁻¹ = (a : ℂ) ^ (-s) by
        rw [← cpow_neg_one, ← cpow_add _ _ (ofReal_ne_zero.mpr ha.ne')]; congr 1; ring,
      mul_left_comm (1 / Complex.Gamma s),
      ← complex_hurwitzLerchPhi_eq_integral hz_norm.le hz_ne1 (by rw [ofReal_re]; positivity) hs0]
  rw [tsum_congr hterm, tsum_mul_left]

/-- Transformation formula Eq. (4.4) (plus sign):
$S_+(s; a, b, c) = a^{-s} \sum_{n=0}^{\infty} \Phi(e^{-c}, s, \frac{n + b}{a})$ for
$\mathrm{Re}(s) > 1$ and $a, b, c > 0$. -/
theorem expSumPlus_eq {s : ℂ} (hs : 1 < s.re) {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    expSumPlus s a b c = (a : ℂ) ^ (-s) * ∑' n : ℕ,
      Complex.hurwitzLerchPhi (Real.exp (-c) : ℂ) s ((((n : ℝ) + b) / a : ℝ) : ℂ) := by
  simpa [expSumPlus_def] using expSum_sigma_eq (σ := 1) norm_one hs ha hb hc

/-- Transformation formula Eq. (4.4) (minus sign):
$S_-(s; a, b, c) = a^{-s} \sum_{n=0}^{\infty} \Phi(-e^{-c}, s, \frac{n + b}{a})$ for
$\mathrm{Re}(s) > 1$ and $a, b, c > 0$. -/
theorem expSumMinus_eq {s : ℂ} (hs : 1 < s.re) {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    expSumMinus s a b c = (a : ℂ) ^ (-s) * ∑' n : ℕ,
      Complex.hurwitzLerchPhi (-Real.exp (-c) : ℂ) s ((((n : ℝ) + b) / a : ℝ) : ℂ) := by
  rw [expSumMinus_def]
  simpa [show (-1 : ℂ) * (Real.exp (-c) : ℂ) = (-Real.exp (-c) : ℂ) by push_cast; ring] using
    expSum_sigma_eq (σ := -1) (by simp) hs ha hb hc

/-! ### Reduction of Eq. (4.4) at `c = 0` (`main.tex` line 308) -/

/-- Specialization $\Phi(1, s, \alpha) = \zeta(s, \alpha)$ for $\mathrm{Re}(s) > 1$ and
$\alpha \notin -\mathbb{N}$ (`main.tex` line 308). -/
theorem hurwitzLerchPhi_one_eq_hurwitzZeta {s α : ℂ} (hs : 1 < s.re)
    (hα : ∀ n : ℕ, α ≠ -(n : ℂ)) :
    Complex.hurwitzLerchPhi 1 s α = hurwitzZeta s α := by
  rw [Complex.hurwitzLerchPhi_eq_hurwitzLerchZeta_of_one_lt_re (by norm_num) hs α,
    hurwitzZeta_eq_hurwitzLerchZeta hs hα]

/-- Slit-plane version of $\Phi(1, s, \alpha) = \zeta(s, \alpha)$ for $\mathrm{Re}(s) > 1$ and
$\alpha \notin -\mathbb{N}$. -/
theorem hurwitzLerchPhiSlit_one_eq_hurwitzZeta {s α : ℂ} (hs : 1 < s.re)
    (hα : ∀ n : ℕ, α ≠ -(n : ℂ)) :
    hurwitzLerchPhiSlit 1 s α = hurwitzZeta s α := by
  rw [hurwitzLerchPhiSlit_eq_complex (Or.inr (Or.inr ⟨by norm_num, hs⟩)),
    hurwitzLerchPhi_one_eq_hurwitzZeta hs hα]

/-- Specialization $\Phi(-1, s, \alpha) = 2^{-s}\{\zeta(s, \alpha/2) - \zeta(s, \alpha/2 + 1/2)\}$
for $\mathrm{Re}(s) > 0$ and $\mathrm{Re}(\alpha) > 0$ (`main.tex` line 308). -/
theorem hurwitzLerchPhi_neg_one_eq {s α : ℂ} (hs : 0 < s.re) (hα : 0 < α.re) :
    Complex.hurwitzLerchPhi (-1) s α =
      (2 : ℂ) ^ (-s) * (hurwitzZeta s (α / 2) - hurwitzZeta s (α / 2 + 1 / 2)) := by
  rw [complex_hurwitzLerchPhi_eq_integral (by norm_num) (by norm_num) hα hs,
    show (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) * Complex.exp (-α * (x : ℂ)) /
        (1 - (-1 : ℂ) * Complex.exp (-(x : ℂ)))) =
      fun x : ℝ ↦ (x : ℂ) ^ (s - 1) * Complex.exp (-α * (x : ℂ)) /
        (1 + Complex.exp (-(x : ℂ))) from funext fun _ ↦ by ring_nf,
    hurwitzAltIntegral_eq hs hα]

/-- Slit-plane version of $\Phi(-1, s, \alpha) =
2^{-s}\{\zeta(s, \alpha/2) - \zeta(s, \alpha/2 + 1/2)\}$ for $\mathrm{Re}(s) > 0$ and
$\mathrm{Re}(\alpha) > 0$. -/
theorem hurwitzLerchPhiSlit_neg_one_eq {s α : ℂ} (hs : 0 < s.re) (hα : 0 < α.re) :
    hurwitzLerchPhiSlit (-1) s α =
      (2 : ℂ) ^ (-s) * (hurwitzZeta s (α / 2) - hurwitzZeta s (α / 2 + 1 / 2)) := by
  rw [hurwitzLerchPhiSlit_eq_complex (Or.inl ⟨by norm_num, by norm_num, hα⟩),
    hurwitzLerchPhi_neg_one_eq hs hα]

/-- At $c = 0$, $S_+(s; a, b, 0) = \kappa(s; a, b)$ on the unconditional convergence domain
$\mathrm{Re}(s) > 2$, $a, b > 0$ of Eq. (4.2) (note `main.tex` line 308 cites $\mathrm{Re}(s) > 1$
only for the $\Phi(\pm 1, s, \alpha)$ specializations and Eq. (4.3)). -/
theorem expSumPlus_zero_eq_kappaParam {s : ℂ} (hs : 2 < s.re) {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) :
    expSumPlus s a b 0 = kappaParam s a b := by
  have hsum := summable_hurwitzZeta_mul_add hs ha hb
  rw [expSumPlus_def, kappaParam_def]
  refine (hsum.hasSum.congr_fun fun k ↦ ?_).tsum_eq
  simp

/-- At $c = 0$, $S_-(s; a, b, 0) = \tilde{\kappa}(s; a, b)$ on the unconditional summability domain
$\mathrm{Re}(s) > 2$, $a, b > 0$ (for $1 < \mathrm{Re}(s) \le 2$, the series converges conditionally
via partial sums in `tendsto_sum_range_expSumMinus_zero`). -/
theorem expSumMinus_zero_eq_kappaParamTilde {s : ℂ} (hs : 2 < s.re) {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) :
    expSumMinus s a b 0 = kappaParamTilde s a b := by
  have hsum := summable_kappaParamTilde hs ha hb
  rw [expSumMinus_def, kappaParamTilde_def]
  refine (hsum.hasSum.congr_fun fun k ↦ ?_).tsum_eq
  simp

/-- Partial-sum convergence at $c = 0$ for the alternating series $S_-(s; a, b, 0)$ to the RHS of
Eq. (4.3) across all $\mathrm{Re}(s) > 1$ and $a, b > 0$ (`main.tex` line 308). -/
theorem tendsto_sum_range_expSumMinus_zero {s : ℂ} (hs : 1 < s.re) {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N,
        (-1 : ℂ) ^ k * (Real.exp (-0 * (k : ℝ)) : ℂ) * hurwitzZeta s (((k : ℝ) * a + b : ℝ) : ℂ))
      atTop (𝓝 ((2 * (a : ℂ)) ^ (-s) * ∑' n : ℕ,
        (hurwitzZeta s ((((n : ℝ) + b) / (2 * a) : ℝ) : ℂ) -
          hurwitzZeta s ((((n : ℝ) + b) / (2 * a) + 1 / 2 : ℝ) : ℂ)))) := by
  simpa [neg_zero, zero_mul, Real.exp_zero] using tendsto_sum_range_kappaParamTilde hs ha hb

/-- Reduction of the RHS of Eq. (4.4) (plus sign) at $c = 0$ to the RHS of Eq. (4.2) on the
convergence domain $\mathrm{Re}(s) > 2$ and $a, b > 0$ of Eq. (4.2) (note `main.tex` line 308 writes
$\mathrm{Re}(s) > 1$ for the $\Phi(\pm 1, s, \alpha)$ identities; for $1 < \mathrm{Re}(s) \le 2$
both outer series in Eq. (4.2) diverge). -/
theorem expSumPlus_zero_rhs_eq {s : ℂ} (hs : 2 < s.re) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (a : ℂ) ^ (-s) * ∑' n : ℕ,
        Complex.hurwitzLerchPhi (Real.exp (-0) : ℂ) s ((((n : ℝ) + b) / a : ℝ) : ℂ) =
      (a : ℂ) ^ (-s) * ∑' n : ℕ, hurwitzZeta s ((((n : ℝ) + b) / a : ℝ) : ℂ) := by
  have hsum := summable_hurwitzZeta_add_div hs ha hb
  rw [neg_zero, Real.exp_zero, ofReal_one]
  congr 1
  refine (hsum.hasSum.congr_fun fun n ↦ ?_).tsum_eq
  exact hurwitzLerchPhi_one_eq_hurwitzZeta (by linarith)
    (ne_neg_natCast_of_re_pos (α := ((((n : ℝ) + b) / a : ℝ) : ℂ))
      (by rw [ofReal_re]; positivity))

/-- Reduction of the RHS of Eq. (4.4) (minus sign) at $c = 0$ to the RHS of Eq. (4.3) for
$\mathrm{Re}(s) > 1$ and $a, b > 0$ (`main.tex` line 308). -/
theorem expSumMinus_zero_rhs_eq {s : ℂ} (hs : 1 < s.re) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (a : ℂ) ^ (-s) * ∑' n : ℕ,
        Complex.hurwitzLerchPhi (-Real.exp (-0) : ℂ) s ((((n : ℝ) + b) / a : ℝ) : ℂ) =
      (2 * (a : ℂ)) ^ (-s) * ∑' n : ℕ,
        (hurwitzZeta s ((((n : ℝ) + b) / (2 * a) : ℝ) : ℂ) -
          hurwitzZeta s ((((n : ℝ) + b) / (2 * a) + 1 / 2 : ℝ) : ℂ)) := by
  rw [neg_zero, Real.exp_zero, ofReal_one]
  have hterm : ∀ n : ℕ, Complex.hurwitzLerchPhi (-1) s ((((n : ℝ) + b) / a : ℝ) : ℂ) =
      (2 : ℂ) ^ (-s) *
        (hurwitzZeta s ((((n : ℝ) + b) / (2 * a) : ℝ) : ℂ) -
          hurwitzZeta s ((((n : ℝ) + b) / (2 * a) + 1 / 2 : ℝ) : ℂ)) := fun n ↦ by
    rw [hurwitzLerchPhi_neg_one_eq (zero_lt_one.trans hs) (by rw [ofReal_re]; positivity)]
    congr 2 <;> [congr 1; congr 1] <;> push_cast <;> ring
  rw [tsum_congr hterm, tsum_mul_left, ← mul_assoc, mul_comm ((a : ℂ) ^ (-s)),
    ← ofReal_ofNat, ← ofReal_mul_cpow two_pos, ofReal_ofNat]

end Papers.arxiv_2104_00957
