module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R B Paris, "The asymptotic expansion of a
   Mathieu-exponential series", arXiv:2111.09623 (v2), https://arxiv.org/abs/2111.09623. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ComplexBesselK

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Slit-Plane Holomorphic Continuation of Macdonald's Modified Bessel Function

This module constructs in Lean with standard axioms the holomorphic continuation `besselKSlit ν`
of Macdonald's modified Bessel function `Complex.besselK ν` from the right half-plane
$\{z \in \mathbb{C} : \mathrm{Re}\,z > 0\}$ to the entire complex slit plane `Complex.slitPlane`
for every real order $\nu \in \mathbb{R}$.

## Main declarations

* `Papers.arxiv_2111_09623.besselKSlit`: slit-plane continuation of $K_\nu(z)$, using the
  connection formula $\frac{\pi}{2\sin(\pi\nu)}(I_{-\nu}(z) - I_\nu(z))$ away from integers and
  its order-derivative L'Hôpital limit at integer orders.
* `Papers.arxiv_2111_09623.besselKSlit_def`: definitional unfolding lemma for `besselKSlit`.
* `Papers.arxiv_2111_09623.besselKSlit_eq_besselK`: agreement with `Complex.besselK` on
  $\{z \in \mathbb{C} : \mathrm{Re}\,z > 0\}$ for all $\nu \in \mathbb{R}$.
* `Papers.arxiv_2111_09623.analyticOnNhd_besselKSlit`: holomorphy of `besselKSlit ν` on
  `Complex.slitPlane` for every $\nu \in \mathbb{R}$.

## Source correspondence

* `main.tex` (`arXiv:2111.09623v2`), Sections 2.2 and 3:
  analytic continuation of $K_{1/2 - \mu}(X_k)$ and $K_{1/2 - \mu}(\hat{X}_k)$ across the sector
  $|\arg a| < \pi / 2$ where $\mathrm{Re}\,X_k > 0$ fails outside narrow Stokes subsectors.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set MeasureTheory
open scoped Nat Topology Real

namespace Papers.arxiv_2111_09623

private noncomputable def besselIOrderTerm (z : ℂ) (j : ℕ) (ν : ℂ) : ℂ :=
  (z / 2) ^ (2 * (j : ℂ) + ν) / ((j.factorial : ℂ) * Complex.Gamma ((j : ℂ) + ν + 1))

private lemma besselIOrderTerm_eq (z : ℂ) (j : ℕ) (ν : ℂ) :
    besselIOrderTerm z j ν =
      (1 / (j.factorial : ℂ)) * (z / 2) ^ (2 * (j : ℂ) + ν) *
        (Complex.Gamma ((j : ℂ) + ν + 1))⁻¹ := by
  simp only [besselIOrderTerm]; ring

private lemma differentiable_besselIOrderTerm {z : ℂ} (hz : z ≠ 0) (j : ℕ) :
    Differentiable ℂ (besselIOrderTerm z j) := by
  have hz2 : z / 2 ≠ 0 := div_ne_zero hz two_ne_zero
  have heq : besselIOrderTerm z j = fun ν : ℂ ↦
      (1 / (j.factorial : ℂ)) * (z / 2) ^ (2 * (j : ℂ) + ν) *
        (Complex.Gamma ((j : ℂ) + ν + 1))⁻¹ :=
    funext (besselIOrderTerm_eq z j)
  rw [heq]
  refine ((differentiable_const _).mul ?_).mul ?_
  · exact (differentiable_const _ |>.add differentiable_id).const_cpow (Or.inl hz2)
  · exact Complex.differentiable_one_div_Gamma.comp
      ((differentiable_const _ |>.add differentiable_id).add (differentiable_const _))

private lemma exists_summable_bound_besselIOrderTerm {z : ℂ} (hz : z ≠ 0) (R : ℝ) :
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ (j : ℕ) (ν : ℂ), ν ∈ Metric.ball 0 R →
      ‖besselIOrderTerm z j ν‖ ≤ u j := by
  have hz2 : z / 2 ≠ 0 := div_ne_zero hz two_ne_zero
  set N : ℕ := ⌈max R 0⌉₊ + 1
  have hN_max : max R 0 ≤ (N : ℝ) :=
    (Nat.le_ceil (max R 0)).trans (by exact_mod_cast Nat.le_succ ⌈max R 0⌉₊)
  have hcomp : IsCompact (Metric.closedBall (0 : ℂ) (max R 0)) :=
    isCompact_closedBall 0 (max R 0)
  have hne : (Metric.closedBall (0 : ℂ) (max R 0)).Nonempty :=
    ⟨0, Metric.mem_closedBall_self (le_max_right R 0)⟩
  obtain ⟨ν₀, -, hC₀⟩ := hcomp.exists_isMaxOn hne
    (show Continuous (fun ν : ℂ ↦ ‖(Complex.Gamma ((N : ℂ) + ν + 1))⁻¹‖) from
      (Complex.differentiable_one_div_Gamma.continuous.comp
        ((continuous_const.add continuous_id).add continuous_const)).norm).continuousOn
  set C₀ : ℝ := ‖(Complex.Gamma ((N : ℂ) + ν₀ + 1))⁻¹‖
  have hM : ∀ j : ℕ, ∃ M : ℝ, ∀ ν ∈ Metric.closedBall (0 : ℂ) (max R 0),
      ‖besselIOrderTerm z j ν‖ ≤ M := fun j ↦ by
    obtain ⟨w, -, hw⟩ := hcomp.exists_isMaxOn hne
      ((differentiable_besselIOrderTerm hz j).continuous.norm.continuousOn)
    exact ⟨‖besselIOrderTerm z j w‖, fun ν hν ↦ hw hν⟩
  choose M hM_spec using hM
  set E : ℝ := Real.exp (max R 0 * ‖Complex.log (z / 2)‖)
  set K : ℝ := C₀ * E
  refine ⟨fun j ↦ (if j < N then max (M j) 0 else 0) + K * (‖z / 2‖ ^ 2) ^ j / j.factorial,
    ?_, fun j ν hν ↦ ?_⟩
  · refine Summable.add ?_ ?_
    · refine summable_of_ne_finset_zero (s := Finset.range N) fun j hj ↦ ?_
      rw [Finset.mem_range, not_lt] at hj
      simp [not_lt.mpr hj]
    · simpa [mul_div_assoc] using (Real.summable_pow_div_factorial (‖z / 2‖ ^ 2)).mul_left K
  · have hν_mem : ν ∈ Metric.closedBall (0 : ℂ) (max R 0) := by
      rw [Metric.mem_closedBall, dist_zero_right]
      rw [Metric.mem_ball, dist_zero_right] at hν
      exact hν.le.trans (le_max_left R 0)
    by_cases hj : j < N
    · have hK : 0 ≤ K * (‖z / 2‖ ^ 2) ^ j / j.factorial := by positivity
      calc ‖besselIOrderTerm z j ν‖
          ≤ M j := hM_spec j ν hν_mem
        _ ≤ max (M j) 0 := le_max_left _ _
        _ ≤ (if j < N then max (M j) 0 else 0) + K * (‖z / 2‖ ^ 2) ^ j / j.factorial := by
          simp only [hj, ↓reduceIte]; linarith
    · push Not at hj
      have hν_norm : ‖ν‖ ≤ max R 0 := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hν_mem
      have hre : 1 ≤ ((N : ℂ) + ν + 1).re := by
        simp only [Complex.add_re, Complex.natCast_re, Complex.one_re]
        linarith [neg_le_of_abs_le ((Complex.abs_re_le_norm ν).trans hν_norm), hN_max]
      have hgam_le : ‖(Complex.Gamma ((j : ℂ) + ν + 1))⁻¹‖ ≤ C₀ := by
        have hshift : (j : ℂ) + ν + 1 = ((N : ℂ) + ν + 1) + ((j - N : ℕ) : ℂ) := by
          push_cast [hj]; ring
        rw [hshift]
        refine (Complex.norm_inv_Gamma_add_natCast_le hre (j - N)).trans ?_
        have hfac1 : (1 : ℝ) ≤ ((j - N).factorial : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos _)
        exact (div_le_self (norm_nonneg _) hfac1).trans (hC₀ hν_mem)
      have hpow_eq : (z / 2) ^ (2 * (j : ℂ) + ν) = (z / 2) ^ (2 * j) * (z / 2) ^ ν := by
        rw [Complex.cpow_add _ _ hz2, show 2 * (j : ℂ) = ((2 * j : ℕ) : ℂ) by push_cast; ring,
          Complex.cpow_natCast]
      have hcpow_le : ‖(z / 2) ^ ν‖ ≤ E := by
        rw [Complex.cpow_def_of_ne_zero hz2, Complex.norm_exp]
        refine Real.exp_le_exp.mpr ?_
        calc (Complex.log (z / 2) * ν).re
            ≤ ‖Complex.log (z / 2) * ν‖ := Complex.re_le_norm _
          _ = ‖ν‖ * ‖Complex.log (z / 2)‖ := by rw [norm_mul, mul_comm]
          _ ≤ max R 0 * ‖Complex.log (z / 2)‖ := by gcongr
      rw [besselIOrderTerm_eq, norm_mul, norm_mul, one_div, norm_inv, Complex.norm_natCast,
        hpow_eq, norm_mul, norm_pow, pow_mul]
      have hmain : (j.factorial : ℝ)⁻¹ * ((‖z / 2‖ ^ 2) ^ j * ‖(z / 2) ^ ν‖) *
          ‖(Complex.Gamma ((j : ℂ) + ν + 1))⁻¹‖ ≤ K * (‖z / 2‖ ^ 2) ^ j / j.factorial := by
        calc (j.factorial : ℝ)⁻¹ * ((‖z / 2‖ ^ 2) ^ j * ‖(z / 2) ^ ν‖) *
              ‖(Complex.Gamma ((j : ℂ) + ν + 1))⁻¹‖
            ≤ (j.factorial : ℝ)⁻¹ * ((‖z / 2‖ ^ 2) ^ j * E) * C₀ := by gcongr
          _ = K * (‖z / 2‖ ^ 2) ^ j / j.factorial := by simp only [K]; ring
      simp only [not_lt.mpr hj, ↓reduceIte, zero_add]
      exact hmain

private lemma differentiable_besselI_order {z : ℂ} (hz : z ≠ 0) :
    Differentiable ℂ (fun ν : ℂ ↦ Complex.besselI ν z) := fun ν₀ ↦ by
  obtain ⟨u, hu, hbound⟩ := exists_summable_bound_besselIOrderTerm hz (‖ν₀‖ + 1)
  have hev : (fun ν : ℂ ↦ Complex.besselI ν z) = fun ν ↦ ∑' j : ℕ, besselIOrderTerm z j ν :=
    funext fun ν ↦ (Complex.hasSum_besselI ν z).tsum_eq.symm
  rw [hev]
  have hd := Complex.differentiableOn_tsum_of_summable_norm hu
    (fun j ↦ (differentiable_besselIOrderTerm hz j).differentiableOn) Metric.isOpen_ball hbound
  exact hd.differentiableAt (Metric.isOpen_ball.mem_nhds (by simp))

/-- Holomorphic continuation of Macdonald's modified Bessel function $K_\nu(z)$ (`ν : ℝ`) from
$\{z \in \mathbb{C} : \mathrm{Re}\,z > 0\}$ to `Complex.slitPlane`, totalized to $0$ at $z = 0$:
given by $\frac{\pi}{2 \sin(\pi \nu)} (I_{-\nu}(z) - I_\nu(z))$ for non-integer $\nu$, and by its
order-derivative limit $\frac{1}{2 \cos(\pi \nu)} \partial_w (I_{-w}(z) - I_w(z))|_{w = \nu}$ when
$\sin(\pi \nu) = 0$. -/
noncomputable def besselKSlit (ν : ℝ) (z : ℂ) : ℂ :=
  if z = 0 then 0
  else if Real.sin (Real.pi * ν) = 0 then
    (1 / (2 * Complex.cos ((Real.pi : ℂ) * (ν : ℂ)))) *
      deriv (fun w : ℂ ↦ Complex.besselI (-w) z - Complex.besselI w z) (ν : ℂ)
  else
    (Real.pi : ℂ) / (2 * Complex.sin ((Real.pi : ℂ) * (ν : ℂ))) *
      (Complex.besselI (-(ν : ℂ)) z - Complex.besselI (ν : ℂ) z)

/-- Unfolding formula for `besselKSlit`. -/
theorem besselKSlit_def (ν : ℝ) (z : ℂ) :
    besselKSlit ν z =
      if z = 0 then 0
      else if Real.sin (Real.pi * ν) = 0 then
        (1 / (2 * Complex.cos ((Real.pi : ℂ) * (ν : ℂ)))) *
          deriv (fun w : ℂ ↦ Complex.besselI (-w) z - Complex.besselI w z) (ν : ℂ)
      else
        (Real.pi : ℂ) / (2 * Complex.sin ((Real.pi : ℂ) * (ν : ℂ))) *
          (Complex.besselI (-(ν : ℂ)) z - Complex.besselI (ν : ℂ) z) := by
  rfl

private lemma continuous_besselK_order {z : ℂ} (hz : 0 < z.re) :
    Continuous (fun ν : ℝ ↦ Complex.besselK ν z) := by
  have heq : (fun ν : ℝ ↦ Complex.besselK ν z) = fun ν : ℝ ↦
      ∫ t in Ioi (0 : ℝ), Complex.exp (-z * (Real.cosh t : ℂ)) * (Real.cosh (ν * t) : ℂ) :=
    funext fun ν ↦ Complex.besselK_def ν z
  rw [heq, continuous_iff_continuousAt]
  intro ν₀
  let F : ℝ → ℝ → ℂ := fun ν t ↦ Complex.exp (-z * (Real.cosh t : ℂ)) * (Real.cosh (ν * t) : ℂ)
  let bound : ℝ → ℝ := fun t ↦
    Real.exp (-z.re * Real.cosh t) * Real.cosh ((|ν₀| + 1) * t)
  refine continuousAt_of_dominated (bound := bound)
    (Eventually.of_forall fun ν ↦ (by fun_prop : Continuous (F ν)).aestronglyMeasurable) ?_
    (Real.integrableOn_exp_neg_mul_cosh_mul_cosh (|ν₀| + 1) hz)
    (Eventually.of_forall fun t ↦ (by fun_prop : Continuous fun ν ↦ F ν t).continuousAt)
  filter_upwards [Metric.ball_mem_nhds ν₀ zero_lt_one] with ν hν
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  have hν_le : |ν| ≤ |ν₀| + 1 := by
    have hd : |ν - ν₀| < 1 := by simpa [Real.dist_eq] using hν
    linarith [abs_sub_abs_le_abs_sub ν ν₀]
  dsimp only [F, bound]
  rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.cosh_pos _), show (-z * (Real.cosh t : ℂ)).re = -z.re * Real.cosh t by simp]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  rw [← Real.cosh_abs (ν * t), abs_mul, abs_of_pos ht]
  have h1 : |ν| * t ≤ (|ν₀| + 1) * t := mul_le_mul_of_nonneg_right hν_le ht.le
  have hdiff : Real.cosh ((|ν₀| + 1) * t) - Real.cosh (|ν| * t) =
      (Real.exp ((|ν₀| + 1) * t) - Real.exp (|ν| * t)) *
        (1 - Real.exp (-(|ν| * t + (|ν₀| + 1) * t))) / 2 := by
    have he1 : Real.exp ((|ν₀| + 1) * t) * Real.exp (-(|ν| * t + (|ν₀| + 1) * t)) =
        Real.exp (-(|ν| * t)) := by rw [← Real.exp_add]; congr 1; ring
    have he2 : Real.exp (|ν| * t) * Real.exp (-(|ν| * t + (|ν₀| + 1) * t)) =
        Real.exp (-((|ν₀| + 1) * t)) := by rw [← Real.exp_add]; congr 1; ring
    rw [Real.cosh_eq, Real.cosh_eq, sub_mul, mul_sub, mul_one, mul_sub, mul_one, he1, he2]; ring
  have hp1 : 0 ≤ Real.exp ((|ν₀| + 1) * t) - Real.exp (|ν| * t) :=
    sub_nonneg.mpr (Real.exp_le_exp.mpr h1)
  have hp2 : 0 ≤ 1 - Real.exp (-(|ν| * t + (|ν₀| + 1) * t)) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
      (add_nonneg (mul_nonneg (abs_nonneg ν) ht.le)
        (mul_nonneg (add_nonneg (abs_nonneg ν₀) zero_le_one) ht.le))))
  linarith [mul_nonneg hp1 hp2]

/-- On the right half-plane $\{z \in \mathbb{C} : \mathrm{Re}\,z > 0\}$, `besselKSlit ν z`
coincides with `Complex.besselK ν z` for all real orders $\nu \in \mathbb{R}$. -/
theorem besselKSlit_eq_besselK (ν : ℝ) {z : ℂ} (hz : 0 < z.re) :
    besselKSlit ν z = Complex.besselK ν z := by
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  by_cases hsin : Real.sin (Real.pi * ν) = 0
  · obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin
    have hνk : ν = (k : ℝ) := mul_left_cancel₀ Real.pi_ne_zero (by linarith)
    subst hνk
    let f : ℂ → ℂ := fun w ↦ Complex.besselI (-w) z - Complex.besselI w z
    let g : ℂ → ℂ := fun w ↦ 2 * Complex.sin ((Real.pi : ℂ) * w)
    have hf0 : f (k : ℂ) = 0 := by simp [f, Complex.besselI_neg_int]
    have hg0 : g (k : ℂ) = 0 := by
      simp only [g, ← Complex.ofReal_intCast, ← Complex.ofReal_mul, ← Complex.ofReal_sin, hsin,
        Complex.ofReal_zero, mul_zero]
    have hf_d : HasDerivAt f (deriv f (k : ℂ)) (k : ℂ) :=
      (((differentiable_besselI_order hz0).comp differentiable_neg).sub
        (differentiable_besselI_order hz0) (k : ℂ)).hasDerivAt
    have hg_d : HasDerivAt g (2 * (Real.pi : ℂ) * Complex.cos ((Real.pi : ℂ) * (k : ℂ))) (k : ℂ) :=
      (((Complex.hasDerivAt_sin ((Real.pi : ℂ) * (k : ℂ))).comp (k : ℂ)
        ((hasDerivAt_id' (k : ℂ)).const_mul (Real.pi : ℂ))).const_mul 2).congr_deriv (by ring)
    have hcos_ne : Complex.cos ((Real.pi : ℂ) * (k : ℂ)) ≠ 0 := by
      rw [mul_comm, ← Complex.ofReal_intCast, ← Complex.ofReal_mul, ← Complex.ofReal_cos,
        Real.cos_int_mul_pi]
      exact Complex.ofReal_ne_zero.mpr (zpow_ne_zero k (by norm_num))
    have hg'_ne : 2 * (Real.pi : ℂ) * Complex.cos ((Real.pi : ℂ) * (k : ℂ)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) hcos_ne
    have hslope_f : Tendsto (fun w : ℂ ↦ (w - (k : ℂ))⁻¹ * f w) (𝓝[≠] (k : ℂ))
        (𝓝 (deriv f (k : ℂ))) := by
      rw [hasDerivAt_iff_tendsto_slope] at hf_d
      exact hf_d.congr' (eventually_nhdsWithin_of_forall fun w _ ↦ by
        simp [slope_def_field, hf0]; ring)
    have hslope_g : Tendsto (fun w : ℂ ↦ (w - (k : ℂ))⁻¹ * g w) (𝓝[≠] (k : ℂ))
        (𝓝 (2 * (Real.pi : ℂ) * Complex.cos ((Real.pi : ℂ) * (k : ℂ)))) := by
      rw [hasDerivAt_iff_tendsto_slope] at hg_d
      exact hg_d.congr' (eventually_nhdsWithin_of_forall fun w _ ↦ by
        simp [slope_def_field, hg0]; ring)
    have hratio : Tendsto (fun w : ℂ ↦ (Real.pi : ℂ) * (f w / g w)) (𝓝[≠] (k : ℂ))
        (𝓝 (besselKSlit (k : ℝ) z)) := by
      have hd := (hslope_f.div hslope_g hg'_ne).const_mul (Real.pi : ℂ)
      have hval : (Real.pi : ℂ) * (deriv f (k : ℂ) /
          (2 * (Real.pi : ℂ) * Complex.cos ((Real.pi : ℂ) * (k : ℂ)))) =
          besselKSlit (k : ℝ) z := by
        simp only [besselKSlit_def, hz0, hsin, ↓reduceIte, Complex.ofReal_intCast, f]
        field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero, hcos_ne]
      rw [hval] at hd
      refine hd.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w (hw : w ≠ (k : ℂ))
      have hsub : w - (k : ℂ) ≠ 0 := sub_ne_zero.mpr hw
      dsimp only [Pi.div_apply]; field_simp [hsub]
    let seq : ℕ → ℝ := fun n ↦ (k : ℝ) + ((n + 3 : ℕ) : ℝ)⁻¹
    have hseq_tend : Tendsto seq atTop (𝓝 (k : ℝ)) := by
      have ht : Tendsto (fun n : ℕ ↦ ((n + 3 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 2)).congr fun n ↦ by
          dsimp only [Function.comp_apply]; rw [one_div]; congr 1; push_cast; ring
      simpa [seq] using tendsto_const_nhds.add ht
    have hseq_c : Tendsto (fun n : ℕ ↦ (seq n : ℂ)) atTop (𝓝[≠] (k : ℂ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((Complex.continuous_ofReal.tendsto _).comp hseq_tend)
        (Eventually.of_forall fun n heq ↦ by
          have hre : seq n = (k : ℝ) := Complex.ofReal_inj.mp (by simpa using heq)
          have hpos : (0 : ℝ) < ((n + 3 : ℕ) : ℝ)⁻¹ := by positivity
          dsimp [seq] at hre; linarith)
    have hsin_seq (n : ℕ) : Real.sin (Real.pi * seq n) ≠ 0 := by
      intro hs0
      obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp hs0
      have h1 : seq n = m := mul_left_cancel₀ Real.pi_ne_zero (by linarith)
      have h2 : ((m - k : ℤ) : ℝ) = ((n + 3 : ℕ) : ℝ)⁻¹ := by
        dsimp [seq] at h1; push_cast at h1 ⊢; linarith
      have hm1 : 0 < ((m - k : ℤ) : ℝ) := by rw [h2]; positivity
      have hm2 : ((m - k : ℤ) : ℝ) < 1 := by
        rw [h2]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < n + 3))
      have h_int1 : (0 : ℤ) < m - k := by exact_mod_cast hm1
      have h_int2 : m - k < (1 : ℤ) := by exact_mod_cast hm2
      omega
    have hlim1 : Tendsto (fun n ↦ Complex.besselK (seq n) z) atTop
        (𝓝 (besselKSlit (k : ℝ) z)) := by
      refine (hratio.comp hseq_c).congr fun n ↦ ?_
      dsimp only [Function.comp_apply, f, g]
      rw [Complex.besselK_eq_pi_div_two_mul_sin (hsin_seq n) hz]
      ring
    have hlim2 : Tendsto (fun n ↦ Complex.besselK (seq n) z) atTop
        (𝓝 (Complex.besselK (k : ℝ) z)) :=
      ((continuous_besselK_order hz).tendsto (k : ℝ)).comp hseq_tend
    exact tendsto_nhds_unique hlim1 hlim2
  · simp only [besselKSlit_def, hz0, hsin, ↓reduceIte]
    exact (Complex.besselK_eq_pi_div_two_mul_sin hsin hz).symm

/-- For every real order $\nu \in \mathbb{R}$, `besselKSlit ν` is complex-analytic on
`Complex.slitPlane`. -/
@[fun_prop]
theorem analyticOnNhd_besselKSlit (ν : ℝ) :
    AnalyticOnNhd ℂ (besselKSlit ν) Complex.slitPlane := by
  by_cases hsin : Real.sin (Real.pi * ν) = 0
  · obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin
    have hνk : ν = (k : ℝ) := mul_left_cancel₀ Real.pi_ne_zero (by linarith)
    subst hνk
    refine (DifferentiableOn.analyticOnNhd ?_ Complex.isOpen_slitPlane)
    let c : ℂ := (k : ℂ)
    let F : ℂ → ℂ → ℂ := fun w z ↦ Complex.besselI (-w) z - Complex.besselI w z
    let hn : ℕ → ℂ := fun n ↦ (((n + 3 : ℕ) : ℝ)⁻¹ : ℂ)
    have h_unif : TendstoLocallyUniformlyOn
        (fun n : ℕ ↦ fun z : ℂ ↦ (hn n)⁻¹ * (F (c + hn n) z - F c z))
        (fun z : ℂ ↦ deriv (fun w ↦ F w z) c) atTop Complex.slitPlane := by
      rw [tendstoLocallyUniformlyOn_iff_forall_isCompact Complex.isOpen_slitPlane]
      intro K hK_sub hK_comp
      have hK_cont : ContinuousOn (fun p : ℂ × ℂ ↦ F p.1 p.2)
          (Metric.closedBall c 1 ×ˢ K) := by
        have hI_cont : ∀ s : ℂ → ℂ, Continuous s →
            ContinuousOn (fun p : ℂ × ℂ ↦ Complex.besselI (s p.1) p.2)
              (Metric.closedBall c 1 ×ˢ K) := by
          intro s hs
          have hheq : (fun p : ℂ × ℂ ↦ Complex.besselI (s p.1) p.2) = fun p ↦
              (p.2 / 2) ^ (s p.1) * Complex.regularizedHGFun 0 {s p.1 + 1} ((p.2 / 2) ^ 2) :=
            funext fun p ↦ Complex.besselI_def _ _
          rw [hheq]
          have hpow : ContinuousOn (fun p : ℂ × ℂ ↦ (p.2 / 2) ^ (s p.1))
              (Metric.closedBall c 1 ×ˢ K) := by
            refine ContinuousOn.cpow (continuous_snd.div_const 2).continuousOn
              (hs.comp continuous_fst).continuousOn fun p hp ↦ ?_
            rcases hK_sub hp.2 with hre | him
            · exact Or.inl (by simp only [Complex.div_ofNat_re]; exact div_pos hre two_pos)
            · exact Or.inr (by simp only [Complex.div_ofNat_im]; exact div_ne_zero him two_ne_zero)
          have hhg : Continuous (fun p : ℂ × ℂ ↦
              Complex.regularizedHGFun 0 {s p.1 + 1} ((p.2 / 2) ^ 2)) := by
            refine continuous_iff_continuousAt.mpr fun p₀ ↦ ?_
            let R : ℝ := ‖s p₀.1 + 1‖ + 2
            let U : ℝ := ‖(p₀.2 / 2) ^ 2‖ + 2
            set N : ℕ := ⌈R⌉₊ + 1
            have hN : R + 1 ≤ (N : ℝ) := by
              have hc : R ≤ (⌈R⌉₊ : ℝ) := Nat.le_ceil R
              dsimp [N]; push_cast; linarith
            obtain ⟨b₀, -, hb₀⟩ := (isCompact_closedBall (0 : ℂ) R).exists_isMaxOn
              ⟨0, Metric.mem_closedBall_self (by positivity)⟩
              (show Continuous fun b : ℂ ↦ ‖(Complex.Gamma ((N : ℂ) + b))⁻¹‖ from
                (Complex.differentiable_one_div_Gamma.continuous.comp
                  (continuous_const.add continuous_id)).norm).continuousOn
            set C₀ : ℝ := ‖(Complex.Gamma ((N : ℂ) + b₀))⁻¹‖
            have hM : ∀ j : ℕ, ∃ Mj : ℝ, ∀ p : ℂ × ℂ,
                ‖s p.1 + 1‖ ≤ R → ‖(p.2 / 2) ^ 2‖ ≤ U →
                ‖Complex.regularizedHGFunCoeff 0 {s p.1 + 1} j * ((p.2 / 2) ^ 2) ^ j‖ ≤ Mj := by
              intro j
              obtain ⟨b₁, -, hb₁⟩ := (isCompact_closedBall (0 : ℂ) R).exists_isMaxOn
                ⟨0, Metric.mem_closedBall_self (by positivity)⟩
                (show Continuous fun b : ℂ ↦ ‖(Complex.Gamma (b + (j : ℂ)))⁻¹‖ from
                  (Complex.differentiable_one_div_Gamma.continuous.comp
                    (continuous_id.add continuous_const)).norm).continuousOn
              refine ⟨‖(Complex.Gamma (b₁ + (j : ℂ)))⁻¹‖ * U ^ j / j.factorial,
                fun p hpb hpu ↦ ?_⟩
              rw [Complex.regularizedHGFunCoeff_zero_singleton, norm_mul, norm_inv,
                norm_mul, Complex.norm_natCast, mul_inv, norm_pow, ← one_div, one_div]
              have hle1 : ‖(Complex.Gamma (s p.1 + 1 + (j : ℂ)))⁻¹‖ ≤
                  ‖(Complex.Gamma (b₁ + (j : ℂ)))⁻¹‖ :=
                hb₁ (by simpa [Metric.mem_closedBall, dist_zero_right] using hpb)
              have hle2 : ‖(p.2 / 2) ^ 2‖ ^ j ≤ U ^ j := pow_le_pow_left₀ (norm_nonneg _) hpu j
              calc (j.factorial : ℝ)⁻¹ * ‖Complex.Gamma (s p.1 + 1 + (j : ℂ))‖⁻¹ *
                    ‖(p.2 / 2) ^ 2‖ ^ j
                  = (j.factorial : ℝ)⁻¹ * ‖(Complex.Gamma (s p.1 + 1 + (j : ℂ)))⁻¹‖ *
                      ‖(p.2 / 2) ^ 2‖ ^ j := by rw [norm_inv]
                _ ≤ (j.factorial : ℝ)⁻¹ * ‖(Complex.Gamma (b₁ + (j : ℂ)))⁻¹‖ * U ^ j := by gcongr
                _ = ‖(Complex.Gamma (b₁ + (j : ℂ)))⁻¹‖ * U ^ j / j.factorial := by ring
            choose Mj hMj using hM
            let bound_j : ℕ → ℝ := fun j ↦
              (if j < N then max (Mj j) 0 else 0) + C₀ * U ^ j / j.factorial
            have hsum_bd : Summable bound_j := by
              refine Summable.add ?_ ?_
              · refine summable_of_ne_finset_zero (s := Finset.range N) fun j hj ↦ ?_
                rw [Finset.mem_range, not_lt] at hj; simp [not_lt.mpr hj]
              · simpa [mul_div_assoc] using (Real.summable_pow_div_factorial U).mul_left C₀
            have heq_tsum : (fun p : ℂ × ℂ ↦
                Complex.regularizedHGFun 0 {s p.1 + 1} ((p.2 / 2) ^ 2)) =
                fun p ↦ ∑' j : ℕ,
                  Complex.regularizedHGFunCoeff 0 {s p.1 + 1} j * ((p.2 / 2) ^ 2) ^ j :=
              funext fun p ↦ (Complex.hasSum_regularizedHGFun (by simp) _).tsum_eq.symm
            rw [heq_tsum]
            let V : Set (ℂ × ℂ) := {p | ‖s p.1 + 1‖ < R ∧ ‖(p.2 / 2) ^ 2‖ < U}
            have hc1 : Continuous fun p : ℂ × ℂ ↦ ‖s p.1 + 1‖ :=
              ((hs.comp continuous_fst).add continuous_const).norm
            have hc2 : Continuous fun p : ℂ × ℂ ↦ ‖(p.2 / 2) ^ 2‖ :=
              ((continuous_snd.div_const 2).pow 2).norm
            have hV_open : IsOpen V :=
              (isOpen_lt hc1 continuous_const).inter (isOpen_lt hc2 continuous_const)
            have hp₀V : p₀ ∈ V := ⟨by dsimp [R]; linarith, by dsimp [U]; linarith⟩
            refine (continuousOn_tsum (fun j ↦ ?_) hsum_bd (fun j p hp ↦ ?_)).continuousAt
              (hV_open.mem_nhds hp₀V)
            · have hterm : (fun p : ℂ × ℂ ↦
                  Complex.regularizedHGFunCoeff 0 {s p.1 + 1} j * ((p.2 / 2) ^ 2) ^ j) =
                  fun p ↦ (j.factorial : ℂ)⁻¹ * (Complex.Gamma (s p.1 + 1 + (j : ℂ)))⁻¹ *
                    ((p.2 / 2) ^ 2) ^ j := by
                ext p; rw [Complex.regularizedHGFunCoeff_zero_singleton]; ring
              rw [hterm]
              exact (((continuous_const.mul (Complex.differentiable_one_div_Gamma.continuous.comp
                (((hs.comp continuous_fst).add continuous_const).add continuous_const))).mul
                (((continuous_snd.div_const 2).pow 2).pow j))).continuousOn
            · by_cases hj : j < N
              · have h1 := hMj j p hp.1.le hp.2.le
                have h2 : 0 ≤ C₀ * U ^ j / j.factorial := by positivity
                dsimp [bound_j]; simp only [hj, ↓reduceIte]; linarith [le_max_left (Mj j) 0]
              · push Not at hj
                rw [Complex.regularizedHGFunCoeff_zero_singleton, norm_mul, norm_inv,
                  norm_mul, Complex.norm_natCast, mul_inv, norm_pow, ← one_div, one_div]
                have hre : 1 ≤ ((N : ℂ) + (s p.1 + 1)).re := by
                  simp only [Complex.add_re, Complex.natCast_re, Complex.one_re]
                  have hre_le : ‖s p.1 + 1‖ ≤ R := hp.1.le
                  have habs : |(s p.1).re + 1| ≤ R := by
                    simpa [Complex.add_re, Complex.one_re] using
                      (Complex.abs_re_le_norm (s p.1 + 1)).trans hre_le
                  linarith [(abs_le.mp habs).1, hN]
                have hgam : ‖(Complex.Gamma (s p.1 + 1 + (j : ℂ)))⁻¹‖ ≤ C₀ := by
                  rw [show s p.1 + 1 + (j : ℂ) = ((N : ℂ) + (s p.1 + 1)) + ((j - N : ℕ) : ℂ) by
                    push_cast [hj]; ring]
                  refine (Complex.norm_inv_Gamma_add_natCast_le hre (j - N)).trans ?_
                  have hfac1 : (1 : ℝ) ≤ ((j - N).factorial : ℝ) := by
                    exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos _)
                  exact (div_le_self (norm_nonneg _) hfac1).trans
                    (hb₀ (by simpa [Metric.mem_closedBall, dist_zero_right] using hp.1.le))
                have hpu : ‖(p.2 / 2) ^ 2‖ ^ j ≤ U ^ j := pow_le_pow_left₀ (norm_nonneg _) hp.2.le j
                dsimp [bound_j]; simp only [not_lt.mpr hj, ↓reduceIte, zero_add]
                calc (j.factorial : ℝ)⁻¹ * ‖Complex.Gamma (s p.1 + 1 + (j : ℂ))‖⁻¹ *
                      ‖(p.2 / 2) ^ 2‖ ^ j
                    = (j.factorial : ℝ)⁻¹ * ‖(Complex.Gamma (s p.1 + 1 + (j : ℂ)))⁻¹‖ *
                        ‖(p.2 / 2) ^ 2‖ ^ j := by rw [norm_inv]
                  _ ≤ (j.factorial : ℝ)⁻¹ * C₀ * U ^ j := by gcongr
                  _ = C₀ * U ^ j / j.factorial := by ring
          exact hpow.mul hhg.continuousOn
        exact (hI_cont _ continuous_neg).sub (hI_cont _ continuous_id)
      rcases K.eq_empty_or_nonempty with rfl | hKne
      · rw [Metric.tendstoUniformlyOn_iff]
        intro _ _
        exact Eventually.of_forall fun _ _ h ↦ h.elim
      obtain ⟨p_max, -, hB⟩ := ((isCompact_closedBall c 1).prod hK_comp).exists_isMaxOn
        (Set.Nonempty.prod ⟨c, Metric.mem_closedBall_self zero_le_one⟩ hKne) hK_cont.norm
      set B : ℝ := ‖F p_max.1 p_max.2‖
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      have h_tend0 : Tendsto (fun n : ℕ ↦ 16 * max B 0 * ((n + 3 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) := by
        have ht : Tendsto (fun n : ℕ ↦ ((n + 3 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
          (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 2)).congr fun n ↦ by
            dsimp only [Function.comp_apply]; rw [one_div]; congr 1; push_cast; ring
        simpa using ht.const_mul (16 * max B 0)
      filter_upwards [h_tend0.eventually (gt_mem_nhds hε)] with n hn_lt z hzK
      have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero (hK_sub hzK)
      have hdF : Differentiable ℂ (fun w ↦ F w z) :=
        ((differentiable_besselI_order hz0).comp differentiable_neg).sub
          (differentiable_besselI_order hz0)
      have hd2F : ∀ u ∈ Metric.closedBall c (1 / 2),
          ‖deriv (deriv (fun w ↦ F w z)) u‖ ≤ 16 * max B 0 := by
        intro u hu
        have hd1_bound : ∀ v ∈ Metric.closedBall c (3 / 4 : ℝ),
            ‖deriv (fun w ↦ F w z) v‖ ≤ 4 * max B 0 := by
          intro v hv
          have hv_ball : v ∈ Metric.ball v (1 / 4 : ℝ) := Metric.mem_ball_self (by norm_num)
          have hsub : Metric.closedBall v (1 / 4 : ℝ) ⊆ Metric.ball v (1 / 2 : ℝ) :=
            Metric.closedBall_subset_ball (by norm_num)
          have h2pi := Complex.two_pi_I_inv_smul_circleIntegral_sub_sq_inv_smul_of_differentiable
            Metric.isOpen_ball hsub hdF.differentiableOn hv_ball
          rw [← h2pi]
          have hsp : ∀ w ∈ Metric.sphere v (1 / 4 : ℝ),
              ‖((w - v) ^ 2)⁻¹ • F w z‖ ≤ max B 0 / (1 / 4 : ℝ) ^ 2 := by
            intro w hw
            have hwc : w ∈ Metric.closedBall c 1 := by
              rw [Metric.mem_closedBall] at hv ⊢
              rw [Metric.mem_sphere] at hw
              calc dist w c ≤ dist w v + dist v c := dist_triangle w v c
                _ ≤ 1 / 4 + 3 / 4 := by linarith
                _ = 1 := by norm_num
            have hnorm_w : ‖w - v‖ = 1 / 4 := by simpa [Metric.mem_sphere, dist_eq_norm] using hw
            rw [norm_smul, norm_inv, norm_pow, hnorm_w, div_eq_mul_inv, mul_comm]
            have hFw : ‖F w z‖ ≤ max B 0 :=
              (hB (Set.mk_mem_prod hwc hzK)).trans (le_max_left B 0)
            exact mul_le_mul_of_nonneg_right hFw (by positivity)
          have hle := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const
            (by norm_num : (0 : ℝ) ≤ 1 / 4) hsp
          refine hle.trans_eq (by ring)
        have hu_ball : u ∈ Metric.ball u (1 / 4 : ℝ) := Metric.mem_ball_self (by norm_num)
        have hsub : Metric.closedBall u (1 / 4 : ℝ) ⊆ Metric.ball u (1 / 2 : ℝ) :=
          Metric.closedBall_subset_ball (by norm_num)
        have hd' : Differentiable ℂ (deriv (fun w ↦ F w z)) := fun v ↦
          (hdF.differentiableOn.analyticAt
            (isOpen_univ.mem_nhds (mem_univ v))).deriv.differentiableAt
        have h2pi := Complex.two_pi_I_inv_smul_circleIntegral_sub_sq_inv_smul_of_differentiable
          Metric.isOpen_ball hsub hd'.differentiableOn hu_ball
        rw [← h2pi]
        have hsp : ∀ w ∈ Metric.sphere u (1 / 4 : ℝ),
            ‖((w - u) ^ 2)⁻¹ • deriv (fun v ↦ F v z) w‖ ≤ (4 * max B 0) / (1 / 4 : ℝ) ^ 2 := by
          intro w hw
          have hwc : w ∈ Metric.closedBall c (3 / 4 : ℝ) := by
            rw [Metric.mem_closedBall] at hu ⊢
            rw [Metric.mem_sphere] at hw
            calc dist w c ≤ dist w u + dist u c := dist_triangle w u c
              _ ≤ 1 / 4 + 1 / 2 := by linarith
              _ = 3 / 4 := by norm_num
          have hnorm_w : ‖w - u‖ = 1 / 4 := by simpa [Metric.mem_sphere, dist_eq_norm] using hw
          rw [norm_smul, norm_inv, norm_pow, hnorm_w, div_eq_mul_inv, mul_comm]
          exact mul_le_mul_of_nonneg_right (hd1_bound w hwc) (by positivity)
        have hle := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const
          (by norm_num : (0 : ℝ) ≤ 1 / 4) hsp
        exact hle.trans_eq (by ring)
      let g : ℂ → ℂ := fun w ↦ F w z - (w - c) * deriv (fun u ↦ F u z) c
      have hg_diff : Differentiable ℂ g :=
        hdF.sub ((differentiable_id.sub (differentiable_const c)).mul (differentiable_const _))
      have hderiv_g : deriv g = fun w ↦ deriv (fun u ↦ F u z) w - deriv (fun u ↦ F u z) c := by
        ext w
        exact ((hdF w).hasDerivAt.sub
          (((hasDerivAt_id w).sub_const c).mul_const (deriv (fun u ↦ F u z) c))).deriv.trans
          (by ring)
      have hhn_norm : ‖hn n‖ = ((n + 3 : ℕ) : ℝ)⁻¹ := by
        dsimp [hn]; rw [← Complex.ofReal_natCast, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
      have hhn_le : ‖hn n‖ ≤ 1 / 2 := by
        rw [hhn_norm, ← one_div]
        exact one_div_le_one_div_of_le two_pos (by exact_mod_cast (by omega : 2 ≤ n + 3))
      have hderiv_g_le : ∀ w ∈ Metric.closedBall c ‖hn n‖,
          ‖deriv g w‖ ≤ 16 * max B 0 * ‖hn n‖ := by
        intro w hw
        rw [hderiv_g]
        have hconv : Convex ℝ (Metric.closedBall c ‖hn n‖) := convex_closedBall c ‖hn n‖
        have h_mvt := hconv.norm_image_sub_le_of_norm_deriv_le (f := deriv (fun u ↦ F u z))
          (fun u _ ↦ (hdF.differentiableOn.analyticAt
            (isOpen_univ.mem_nhds (mem_univ u))).deriv.differentiableAt)
          (fun u hu ↦ hd2F u (Metric.closedBall_subset_closedBall hhn_le hu))
          (Metric.mem_closedBall_self (norm_nonneg _)) hw
        exact h_mvt.trans (mul_le_mul_of_nonneg_left
          (by rwa [Metric.mem_closedBall, dist_eq_norm] at hw)
          (mul_nonneg (by positivity) (le_max_right B 0)))
      have hg_step := (convex_closedBall c ‖hn n‖).norm_image_sub_le_of_norm_deriv_le
        (fun w _ ↦ hg_diff w) hderiv_g_le (Metric.mem_closedBall_self (norm_nonneg _))
        (by simp [Metric.mem_closedBall, dist_eq_norm] : c + hn n ∈ Metric.closedBall c ‖hn n‖)
      have hg_diff_eq : g (c + hn n) - g c =
          (F (c + hn n) z - F c z) - hn n * deriv (fun u ↦ F u z) c := by
        dsimp [g]; ring
      rw [hg_diff_eq, add_sub_cancel_left] at hg_step
      have hhn_ne : hn n ≠ 0 := by
        dsimp [hn]; exact inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))
      rw [dist_eq_norm, show deriv (fun w ↦ F w z) c - (hn n)⁻¹ * (F (c + hn n) z - F c z) =
          -(hn n)⁻¹ * ((F (c + hn n) z - F c z) - hn n * deriv (fun u ↦ F u z) c) by
          field_simp [hhn_ne]; ring, norm_mul, norm_neg, norm_inv]
      have hpos_hn : 0 < ‖hn n‖ := norm_pos_iff.mpr hhn_ne
      calc ‖hn n‖⁻¹ * ‖F (c + hn n) z - F c z - hn n * deriv (fun u ↦ F u z) c‖
          ≤ ‖hn n‖⁻¹ * (16 * max B 0 * ‖hn n‖ * ‖hn n‖) :=
            mul_le_mul_of_nonneg_left hg_step (by positivity)
        _ = 16 * max B 0 * ((n + 3 : ℕ) : ℝ)⁻¹ := by
            rw [hhn_norm]; field_simp [show ((n + 3 : ℕ) : ℝ) ≠ 0 by positivity]
        _ < ε := hn_lt
    have hdiff_F : DifferentiableOn ℂ (fun z ↦ deriv (fun w ↦ F w z) c) Complex.slitPlane := by
      refine h_unif.differentiableOn (Eventually.of_forall fun n z hz ↦ ?_) Complex.isOpen_slitPlane
      exact (((Complex.analyticAt_besselI (-(c + hn n)) hz).sub
        (Complex.analyticAt_besselI (c + hn n) hz)).sub
        ((Complex.analyticAt_besselI (-c) hz).sub (Complex.analyticAt_besselI c hz))
        |>.differentiableAt.const_mul (hn n)⁻¹).differentiableWithinAt
    refine (hdiff_F.const_mul (1 / (2 * Complex.cos ((Real.pi : ℂ) * ((k : ℝ) : ℂ))))).congr
      fun z hz ↦ ?_
    simp [besselKSlit_def, Complex.slitPlane_ne_zero hz, hsin, F, c]
  · have hconst : AnalyticOnNhd ℂ
        (fun _ : ℂ ↦ (Real.pi : ℂ) / (2 * Complex.sin ((Real.pi : ℂ) * (ν : ℂ))))
        Complex.slitPlane := analyticOnNhd_const
    refine (hconst.mul ((Complex.analyticOnNhd_besselI (-(ν : ℂ))).sub
        (Complex.analyticOnNhd_besselI (ν : ℂ)))).congr Complex.isOpen_slitPlane fun z hz ↦ ?_
    simp [besselKSlit_def, Complex.slitPlane_ne_zero hz, hsin]

end Papers.arxiv_2111_09623

end
