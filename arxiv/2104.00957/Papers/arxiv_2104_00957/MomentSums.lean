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

public import PaperLib.Combinatorics.Derangements.EulerianSeries
public import Papers.arxiv_2104_00957.Asymptotics
public import Papers.arxiv_2104_00957.LaplaceIntegrals

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Moments of Hurwitz Zeta Function Sums

This module formalizes in Lean with standard Lean axioms the Eulerian polynomial generating
functions (via `Polynomial.hirzebruchEulerianPoly`) and the non-alternating Hurwitz zeta moment
sums $\kappa(s; m) = \sum_{k=1}^{\infty} k^m \zeta(s, k)$ from Section 3 of R. B. Paris, *"A note
on some infinite sums of Hurwitz zeta functions"*, arXiv:2104.00957v2, including the integral
representation for $m \ge 1$ ($\mathrm{Re}(s) > m + 2$), the termwise shifted binomial integral
identity, and the closed-form evaluations for $m = 1, 2, 3$ (Eq. (3.1) and its $m = 2, 3$
analogues).

## Main declarations

- `Papers.arxiv_2104_00957.tsum_nat_pow_mul_pow_eq_hirzebruchEulerianPoly`: Eulerian
  polynomial generating function $\sum_{k=1}^{\infty} k^m y^k = y p_m(y) (1 - y)^{-(m+1)}$.
- `Papers.arxiv_2104_00957.kappaMoment`, `Papers.arxiv_2104_00957.kappaMoment_def`,
  `Papers.arxiv_2104_00957.summable_kappaMoment`,
  `Papers.arxiv_2104_00957.kappaMoment_eq_integral`: definition, summability, and integral
  representation of $\kappa(s; m)$ for $m \ge 1$ and $\mathrm{Re}(s) > m + 2$.
- `Papers.arxiv_2104_00957.summable_choose_mul_cpow_inv`,
  `Papers.arxiv_2104_00957.integral_exp_shift_choose_eq`: shifted negative-binomial Laplace
  integral expansion.
- `Papers.arxiv_2104_00957.kappaMoment_one_eq`, `Papers.arxiv_2104_00957.kappaMoment_two_eq`,
  `Papers.arxiv_2104_00957.kappaMoment_three_eq`: closed forms for $m = 1, 2, 3$ (Eq. (3.1)).
- `Papers.arxiv_2104_00957.unrepaired_kappaMoment_one_four_not_summable`: counterexample
  witness for the missing $e^{-nx}$ factor in the unnumbered intermediate expansion of Section 3.

## Source correspondence

- Section 3 Eulerian polynomials (`main.tex` lines 173–176):
  `Polynomial.hirzebruchEulerianPoly`, `tsum_nat_pow_mul_pow_eq_hirzebruchEulerianPoly`.
- Section 3 integral representation (`main.tex` lines 168–180): `kappaMoment`,
  `kappaMoment_def`, `summable_kappaMoment`, `kappaMoment_eq_integral`.
- Section 3 Eq. (3.1) and $m = 2, 3$ (`main.tex` lines 185–205): `summable_choose_mul_cpow_inv`,
  `integral_exp_shift_choose_eq`, `kappaMoment_one_eq`, `kappaMoment_two_eq`,
  `kappaMoment_three_eq`.

## Formalization Notes

- Section 3 unnumbered intermediate display (`main.tex` line 181, `arXiv:2104.00957v2`): omits
  the factor $e^{-nx}$ inside the $n$-th integral, writing
  $\frac{1}{\Gamma(s)} \sum_{n=0}^{\infty} \frac{(m+2)_n}{n!} \int_0^\infty x^{s-1} e^{-x}
  P_m(e^{-x})\,dx$ instead of $\int_0^\infty x^{s-1} e^{-(n+1)x} P_m(e^{-x})\,dx$. Every
  non-zero term is independent of $n$ and unbounded as $n \to \infty$, so the series diverges
  (`unrepaired_kappaMoment_one_four_not_summable` at $m = 1, s = 4$). The subsequent formulas
  for $m = 1, 2, 3$ include the missing $e^{-nx}$ factor and are proved faithfully.
-/

public section

open Complex Real Set Filter MeasureTheory
open scoped Topology

namespace Papers.arxiv_2104_00957

/-! ### Eulerian Polynomial Generating Function -/

private lemma hasSum_choose_mul_pow {d : ℕ} {y : ℂ} (hy : ‖y‖ < 1) :
    HasSum (fun n : ℕ ↦ ((Nat.choose (n + d) d : ℕ) : ℂ) * y ^ n) ((1 - y)⁻¹ ^ (d + 1)) := by
  have h := (hasSum_one_sub_cpow_neg ((d + 1 : ℕ) : ℂ) hy).congr_fun fun n ↦ by
    rw [ascPochhammer_natCast_succ_div_factorial d n]
  rwa [cpow_neg, cpow_natCast, ← inv_pow] at h

/-- Generating function for Eulerian polynomials: for $m \ge 1$ and $\|y\| < 1$,
$\sum_{k=1}^{\infty} k^m y^k = \frac{y p_m(y)}{(1 - y)^{m+1}}$, where $p_m$ is
`Polynomial.hirzebruchEulerianPoly ℂ m`. -/
theorem tsum_nat_pow_mul_pow_eq_hirzebruchEulerianPoly {m : ℕ} (hm : 1 ≤ m) {y : ℂ}
    (hy : ‖y‖ < 1) :
    Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℂ) ^ m * y ^ (k + 1)) ∧
    ∑' k : ℕ, ((k + 1 : ℕ) : ℂ) ^ m * y ^ (k + 1) =
      y * (Polynomial.hirzebruchEulerianPoly ℂ m).eval y / (1 - y) ^ (m + 1) := by
  let f : ℕ → ℕ → ℂ := fun i r ↦
    (m.eulerianNumber i : ℂ) * ((Nat.choose (r + m - i) m : ℕ) : ℂ) * y ^ (r + 1)
  have hf_sum : ∀ i ∈ Finset.range m,
      HasSum (f i) ((m.eulerianNumber i : ℂ) * y ^ (i + 1) * (1 - y)⁻¹ ^ (m + 1)) := by
    intro i _
    have h1 := (hasSum_choose_mul_pow (d := m) hy).mul_left
      ((m.eulerianNumber i : ℂ) * y ^ (i + 1))
    have hshift : HasSum (fun n ↦ f i (n + i))
        ((m.eulerianNumber i : ℂ) * y ^ (i + 1) * (1 - y)⁻¹ ^ (m + 1)) :=
      h1.congr_fun fun n ↦ by
        dsimp [f]; rw [show n + i + m - i = n + m by omega, pow_add, pow_add]; ring
    have hzero : ∑ r ∈ Finset.range i, f i r = 0 := Finset.sum_eq_zero fun r hr ↦ by
      have hri : r < i := Finset.mem_range.mp hr
      dsimp [f]; rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero, zero_mul]
    exact (hasSum_nat_add_iff' (f := f i) i).mp (by simpa [hzero] using hshift)
  have htot : HasSum (fun r : ℕ ↦ ∑ i ∈ Finset.range m, f i r)
      (∑ i ∈ Finset.range m, (m.eulerianNumber i : ℂ) * y ^ (i + 1) * (1 - y)⁻¹ ^ (m + 1)) :=
    hasSum_sum hf_sum
  have hL : (fun r : ℕ ↦ ∑ i ∈ Finset.range m, f i r) =
      fun r : ℕ ↦ ((r + 1 : ℕ) : ℂ) ^ m * y ^ (r + 1) := funext fun r ↦ by
    dsimp [f]; simp_rw [← Finset.sum_mul]; congr 1
    have hw := congr_arg (Nat.cast : ℕ → ℂ) (Nat.worpitzky_identity hm (r + 1))
    simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow] at hw
    simpa only [show ∀ k, r + 1 + m - 1 - k = r + m - k by intro k; omega] using hw
  have hR : (∑ i ∈ Finset.range m,
        (m.eulerianNumber i : ℂ) * y ^ (i + 1) * (1 - y)⁻¹ ^ (m + 1)) =
      y * (Polynomial.hirzebruchEulerianPoly ℂ m).eval y / (1 - y) ^ (m + 1) := by
    rw [Polynomial.hirzebruchEulerianPoly_def, ← Polynomial.coe_evalRingHom, map_sum]
    simp_rw [map_mul, map_pow, Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_X]
    rw [Finset.mul_sum, div_eq_mul_inv, inv_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [pow_succ']; ring
  rw [hL, hR] at htot
  exact ⟨htot.summable, htot.tsum_eq⟩

/-! ### Non-alternating Moment Sums: Section 3 -/

/-- The $m$-th Hurwitz zeta moment sum $\kappa(s; m) = \sum_{k=1}^{\infty} k^m \zeta(s, k)$. -/
noncomputable def kappaMoment (s : ℂ) (m : ℕ) : ℂ :=
  ∑' k : ℕ, ((k + 1 : ℕ) : ℂ) ^ m * hurwitzZeta s ((k + 1 : ℕ) : ℂ)

/-- Definitional unfolding of `kappaMoment`. -/
theorem kappaMoment_def (s : ℂ) (m : ℕ) :
    kappaMoment s m =
      ∑' k : ℕ, ((k + 1 : ℕ) : ℂ) ^ m * hurwitzZeta s ((k + 1 : ℕ) : ℂ) := by
  rfl

/-- Absolute summability of $\kappa(s; m)$ for $\mathrm{Re}(s) > m + 2$. -/
theorem summable_kappaMoment {m : ℕ} {s : ℂ} (hs : (m : ℝ) + 2 < s.re) :
    Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℂ) ^ m * hurwitzZeta s ((k + 1 : ℕ) : ℂ)) := by
  have hsum : ∀ j ∈ Finset.range (m + 1),
      Summable (fun k : ℕ ↦ ((Nat.choose m j : ℕ) : ℂ) *
        ((k : ℂ) ^ j * hurwitzZeta s ((k + 1 : ℕ) : ℂ))) := fun j hj ↦ by
    have hjm : (j : ℝ) ≤ m := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have h := summable_pow_mul_hurwitzZeta_add j one_pos one_pos (by linarith : (j : ℝ) + 2 < s.re)
    exact (h.congr fun k ↦ by push_cast; simp only [mul_one]).mul_left _
  refine (summable_sum hsum).congr fun k ↦ ?_
  simp_rw [← mul_assoc, ← Finset.sum_mul]; congr 1
  rw [Nat.cast_add, Nat.cast_one, add_pow]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [one_pow, mul_one, mul_comm]

private lemma neg_natCast_mul_ofReal_re (m : ℕ) (x : ℝ) :
    (-(m : ℂ) * (x : ℂ)).re = -(m : ℝ) * x := by
  simp

/-- Integral representation of $\kappa(s; m)$ for $m \ge 1$ and $\mathrm{Re}(s) > m + 2$:
$\kappa(s; m) = \frac{1}{\Gamma(s)} \int_0^\infty \frac{x^{s-1} e^{-x} P_m(e^{-x})}
{(1 - e^{-x})^{m+2}}\,dx$. -/
theorem kappaMoment_eq_integral {m : ℕ} (hm : 1 ≤ m) {s : ℂ} (hs : (m : ℝ) + 2 < s.re) :
    IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) * Complex.exp (-(x : ℂ)) *
        (Polynomial.hirzebruchEulerianPoly ℂ m).eval (Complex.exp (-(x : ℂ))) /
          (1 - Complex.exp (-(x : ℂ))) ^ (m + 2))
      (Ioi (0 : ℝ)) ∧
    kappaMoment s m = (1 / Complex.Gamma s) *
      ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (s - 1) * Complex.exp (-(x : ℂ)) *
        (Polynomial.hirzebruchEulerianPoly ℂ m).eval (Complex.exp (-(x : ℂ))) /
          (1 - Complex.exp (-(x : ℂ))) ^ (m + 2) := by
  have hs1 : 1 < s.re := by have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith
  let F : ℕ → ℝ → ℂ := fun k x ↦
    ((k + 1 : ℕ) : ℂ) ^ m * ((x : ℂ) ^ (s - 1) * Complex.exp (-((k + 1 : ℕ) : ℂ) * (x : ℂ)) /
      (1 - Complex.exp (-(x : ℂ))))
  have hF_int : ∀ k : ℕ, Integrable (F k) (volume.restrict (Ioi (0 : ℝ))) := fun k ↦
    (integrableOn_hurwitzKernel hs1 (by rw [natCast_re]; positivity)).const_mul _
  have hF_sum : Summable (fun k : ℕ ↦ ∫ x in Ioi (0 : ℝ), ‖F k x‖) := by
    have hterm : ∀ k : ℕ, (∫ x in Ioi (0 : ℝ), ‖F k x‖) =
        Real.Gamma s.re *
          (((k + 1 : ℕ) : ℝ) ^ m * (hurwitzZeta (s.re : ℂ) ((k + 1 : ℕ) : ℂ)).re) :=
      fun k ↦ by
        let g : ℝ → ℝ := fun x ↦
          x ^ (s.re - 1) * Real.exp (-((k + 1 : ℕ) : ℝ) * x) / (1 - Real.exp (-x))
        have hcongr : EqOn (fun x : ℝ ↦ ‖F k x‖)
            (fun x : ℝ ↦ ((k + 1 : ℕ) : ℝ) ^ m * g x) (Ioi (0 : ℝ)) := fun x hx ↦ by
          have hexp : 0 < 1 - Real.exp (-x) :=
            sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx))
          dsimp [F, g]
          rw [norm_mul, norm_pow, Complex.norm_natCast, norm_div, norm_mul,
            norm_cpow_eq_rpow_re_of_pos hx, sub_re, one_re, Complex.norm_exp,
            neg_natCast_mul_ofReal_re,
            show (1 : ℂ) - Complex.exp (-(x : ℂ)) = ((1 - Real.exp (-x) : ℝ) : ℂ) by
              push_cast; rfl,
            Complex.norm_real, Real.norm_of_nonneg hexp.le]
        have hsre : 1 < ((s.re : ℂ)).re := by rw [ofReal_re]; exact hs1
        have hkare : 0 < (((k + 1 : ℕ) : ℂ)).re := by rw [natCast_re]; positivity
        have heq_re : EqOn (fun x : ℝ ↦ Complex.reCLM ((x : ℂ) ^ ((s.re : ℂ) - 1) *
              Complex.exp (-((k + 1 : ℕ) : ℂ) * (x : ℂ)) / (1 - Complex.exp (-(x : ℂ)))))
            g (Ioi (0 : ℝ)) := fun x hx ↦ by
          dsimp only [g]
          rw [Complex.reCLM_apply, show (s.re : ℂ) - 1 = ((s.re - 1 : ℝ) : ℂ) by push_cast; rfl,
            ← Complex.ofReal_cpow hx.le,
            show -((k + 1 : ℕ) : ℂ) * (x : ℂ) = ((-((k + 1 : ℕ) : ℝ) * x : ℝ) : ℂ) by
              push_cast; ring, ← Complex.ofReal_exp,
            show (1 : ℂ) - Complex.exp (-(x : ℂ)) = ((1 - Real.exp (-x) : ℝ) : ℂ) by
              push_cast; rfl]
          norm_cast
        have hint_re : (∫ x in Ioi (0 : ℝ), (x : ℂ) ^ ((s.re : ℂ) - 1) *
              Complex.exp (-((k + 1 : ℕ) : ℂ) * (x : ℂ)) / (1 - Complex.exp (-(x : ℂ)))).re =
            ∫ x in Ioi (0 : ℝ), g x := by
          change Complex.reCLM _ = _
          rw [← Complex.reCLM.integral_comp_comm (integrableOn_hurwitzKernel hsre hkare),
            setIntegral_congr_fun measurableSet_Ioi heq_re]
        have hre_z : (hurwitzZeta (s.re : ℂ) ((k + 1 : ℕ) : ℂ)).re =
            (Real.Gamma s.re)⁻¹ * ∫ x in Ioi (0 : ℝ), g x := by
          rw [hurwitzZeta_eq_integral hsre hkare,
            show (1 / Complex.Gamma (s.re : ℂ)) = (((Real.Gamma s.re)⁻¹ : ℝ) : ℂ) by
              rw [Complex.Gamma_ofReal, one_div]; push_cast; rfl,
            re_ofReal_mul, hint_re]
        have hγ0 : Real.Gamma s.re ≠ 0 := (Real.Gamma_pos_of_pos (zero_lt_one.trans hs1)).ne'
        rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul, hre_z]
        field_simp [hγ0]
    simp_rw [hterm]
    have hre_sum := (Complex.reCLM.hasSum
      (summable_kappaMoment (s := (s.re : ℂ)) (by rw [ofReal_re]; exact hs)).hasSum).summable
    refine (hre_sum.congr fun k ↦ ?_).mul_left _
    rw [Complex.reCLM_apply, ← ofReal_natCast, ← ofReal_pow, re_ofReal_mul]
  have hpw : EqOn (fun x : ℝ ↦ ∑' k : ℕ, F k x)
      (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) * Complex.exp (-(x : ℂ)) *
        (Polynomial.hirzebruchEulerianPoly ℂ m).eval (Complex.exp (-(x : ℂ))) /
          (1 - Complex.exp (-(x : ℂ))) ^ (m + 2))
      (Ioi (0 : ℝ)) := fun x hx ↦ by
    have hexp_lt : ‖Complex.exp (-(x : ℂ))‖ < 1 := by
      rw [Complex.norm_exp, neg_re, ofReal_re]
      exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)
    have hne : 1 - Complex.exp (-(x : ℂ)) ≠ 0 := fun h ↦ by
      have : ‖Complex.exp (-(x : ℂ))‖ = 1 := by rw [← sub_eq_zero.mp h, norm_one]
      linarith
    have hgen := (tsum_nat_pow_mul_pow_eq_hirzebruchEulerianPoly hm hexp_lt).2
    have hsum_k : (fun k : ℕ ↦ F k x) =
        fun k : ℕ ↦ ((x : ℂ) ^ (s - 1) / (1 - Complex.exp (-(x : ℂ)))) *
          (((k + 1 : ℕ) : ℂ) ^ m * (Complex.exp (-(x : ℂ))) ^ (k + 1)) := funext fun k ↦ by
      dsimp [F]; rw [← Complex.exp_nat_mul]; ring_nf
    dsimp only
    rw [hsum_k, tsum_mul_left, hgen, show m + 2 = (m + 1) + 1 by ring, pow_succ']
    field_simp [hne]; ring
  refine ⟨Integrable.congr (integrable_tsum_of_summable_integral_norm _ hF_int hF_sum) ?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx; exact hpw hx
  · rw [← setIntegral_congr_fun measurableSet_Ioi hpw,
      ← integral_tsum_of_summable_integral_norm hF_int hF_sum, kappaMoment_def]
    have hLHS : (fun k : ℕ ↦ ((k + 1 : ℕ) : ℂ) ^ m * hurwitzZeta s ((k + 1 : ℕ) : ℂ)) =
        fun k : ℕ ↦ (1 / Complex.Gamma s) * ∫ x in Ioi (0 : ℝ), F k x := funext fun k ↦ by
      rw [hurwitzZeta_eq_integral hs1 (by rw [natCast_re]; positivity)]
      dsimp [F]; rw [integral_const_mul]; ring
    rw [hLHS, tsum_mul_left]

/-- Erratum 2 witness (Section 3, `main.tex` line 181 at $m = 1, s = 4$): omitting the $e^{-nx}$
factor in the $n$-th term $\frac{(m+2)_n}{n!} \int_0^\infty x^{s-1} e^{-x} P_m(e^{-x})\,dx$
makes the summand norm at least $6$, so the series diverges. -/
theorem unrepaired_kappaMoment_one_four_not_summable :
    ¬ Summable (fun n : ℕ ↦ ((Nat.choose (n + 2) 2 : ℕ) : ℂ) *
      ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ ((4 : ℂ) - 1) * Complex.exp (-(x : ℂ)) *
        (Polynomial.hirzebruchEulerianPoly ℂ 1).eval (Complex.exp (-(x : ℂ)))) := by
  have hint : (∫ x in Ioi (0 : ℝ), (x : ℂ) ^ ((4 : ℂ) - 1) * Complex.exp (-(x : ℂ)) *
      (Polynomial.hirzebruchEulerianPoly ℂ 1).eval (Complex.exp (-(x : ℂ)))) = 6 := by
    simp only [Polynomial.hirzebruchEulerianPoly_one, Polynomial.eval_one, mul_one]
    have heq : (fun x : ℝ ↦ (x : ℂ) ^ ((4 : ℂ) - 1) * Complex.exp (-(x : ℂ))) =
        fun x : ℝ ↦ (x : ℂ) ^ ((4 : ℂ) - 1) * Complex.exp (-(1 : ℂ) * (x : ℂ)) :=
      funext fun x ↦ by ring_nf
    rw [heq, integral_cpow_mul_exp_neg_Ioi (by norm_num) (by norm_num), one_cpow, mul_one,
      show (4 : ℂ) = ((3 : ℕ) : ℂ) + 1 by norm_num, Complex.Gamma_nat_eq_factorial]
    norm_num
  rw [hint]
  intro hsum
  have hge : ∀ n : ℕ, (6 : ℝ) ≤ ‖((Nat.choose (n + 2) 2 : ℕ) : ℂ) * 6‖ := fun n ↦ by
    rw [norm_mul, Complex.norm_natCast, Complex.norm_ofNat]
    have hc : (1 : ℝ) ≤ (Nat.choose (n + 2) 2 : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega)
    nlinarith
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp
    (Nat.cofinite_eq_atTop ▸ hsum.tendsto_cofinite_zero)) 6 (by norm_num)
  have hlt := hN N (le_refl N)
  rw [dist_zero_right] at hlt; linarith [hge N]

private lemma choose_add_le_succ_pow (n d : ℕ) :
    (Nat.choose (n + d) d : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ d := by
  have hprod : Nat.descFactorial (n + d) d ≤ (n + 1) ^ d * d.factorial := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [← add_assoc, Nat.succ_descFactorial_succ]
      have h1 : n + d + 1 ≤ (n + 1) * (d + 1) := by nlinarith
      calc (n + d + 1) * Nat.descFactorial (n + d) d
          ≤ ((n + 1) * (d + 1)) * ((n + 1) ^ d * d.factorial) := Nat.mul_le_mul h1 ih
        _ = (n + 1) ^ (d + 1) * (d + 1).factorial := by
            rw [Nat.factorial_succ, pow_succ']; ring
  have hnat : Nat.descFactorial (n + d) d = d.factorial * Nat.choose (n + d) d :=
    Nat.descFactorial_eq_factorial_mul_choose (n + d) d
  have hle_nat : d.factorial * Nat.choose (n + d) d ≤ d.factorial * (n + 1) ^ d := by
    rw [← hnat]; exact hprod.trans_eq (mul_comm _ _)
  exact_mod_cast Nat.le_of_mul_le_mul_left hle_nat (Nat.factorial_pos d)

/-- Summability of $\binom{n+d}{d} (n + j + 1)^{-s}$ for $\mathrm{Re}(s) > d + 1$. -/
theorem summable_choose_mul_cpow_inv {d j : ℕ} {s : ℂ} (hs : (d : ℝ) + 1 < s.re) :
    Summable (fun n : ℕ ↦ ((Nat.choose (n + d) d : ℕ) : ℂ) / ((n + j + 1 : ℕ) : ℂ) ^ s) := by
  have hbd : ∀ n : ℕ, ‖((Nat.choose (n + d) d : ℕ) : ℂ) / ((n + j + 1 : ℕ) : ℂ) ^ s‖ ≤
      ((n + 1 : ℕ) : ℝ) ^ (-(s.re - d)) := fun n ↦ by
    have hpos : (0 : ℝ) < (n + j + 1 : ℕ) := by positivity
    have hch_le := choose_add_le_succ_pow n d
    rw [norm_div, Complex.norm_natCast, ← ofReal_natCast, norm_cpow_eq_rpow_re_of_pos hpos]
    have hpos1 : (0 : ℝ) < (n + 1 : ℕ) := by positivity
    have hge1 : ((n + 1 : ℕ) : ℝ) ≤ ((n + j + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : n + 1 ≤ n + j + 1)
    have hrpow : ((n + j + 1 : ℕ) : ℝ) ^ (-s.re) ≤ ((n + 1 : ℕ) : ℝ) ^ (-s.re) :=
      Real.rpow_le_rpow_of_nonpos hpos1 hge1
        (by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith)
    rw [div_eq_mul_inv, ← Real.rpow_neg hpos.le]
    calc (Nat.choose (n + d) d : ℝ) * ((n + j + 1 : ℕ) : ℝ) ^ (-s.re)
        ≤ ((n + 1 : ℕ) : ℝ) ^ d * ((n + 1 : ℕ) : ℝ) ^ (-s.re) :=
          mul_le_mul hch_le hrpow (by positivity) (by positivity)
      _ = ((n + 1 : ℕ) : ℝ) ^ (-(s.re - d)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_add hpos1]; congr 1; ring
  have hsum_rpow : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (-(s.re - d))) := by
    have h1 := summable_rpow_neg_shift one_pos (by linarith : 1 < s.re - d)
    refine h1.congr fun n ↦ by push_cast; ring_nf
  exact Summable.of_norm_bounded hsum_rpow hbd

/-- Termwise negative-binomial expansion of $\frac{1}{\Gamma(s)} \int_0^\infty
\frac{x^{s-1} e^{-(j+1)x}}{(1 - e^{-x})^{d+1}}\,dx$ for $\mathrm{Re}(s) > d + 1$. -/
theorem integral_exp_shift_choose_eq {d j : ℕ} {s : ℂ} (hs : (d : ℝ) + 1 < s.re) :
    IntegrableOn (fun x : ℝ ↦
        (x : ℂ) ^ (s - 1) * Complex.exp (-((j + 1 : ℕ) : ℂ) * (x : ℂ)) /
          (1 - Complex.exp (-(x : ℂ))) ^ (d + 1)) (Ioi (0 : ℝ)) ∧
    (1 / Complex.Gamma s) * ∫ x in Ioi (0 : ℝ),
        (x : ℂ) ^ (s - 1) * Complex.exp (-((j + 1 : ℕ) : ℂ) * (x : ℂ)) /
          (1 - Complex.exp (-(x : ℂ))) ^ (d + 1) =
      ∑' n : ℕ, ((Nat.choose (n + d) d : ℕ) : ℂ) / ((n + j + 1 : ℕ) : ℂ) ^ s := by
  have hs0 : 0 < s.re := by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith
  let F : ℕ → ℝ → ℂ := fun n x ↦
    ((Nat.choose (n + d) d : ℕ) : ℂ) *
      ((x : ℂ) ^ (s - 1) * Complex.exp (-((n + j + 1 : ℕ) : ℂ) * (x : ℂ)))
  have hF_int : ∀ n : ℕ, Integrable (F n) (volume.restrict (Ioi (0 : ℝ))) := fun n ↦
    (integrableOn_cpow_mul_exp_neg_Ioi hs0 (by rw [natCast_re]; positivity)).const_mul _
  have hF_sum : Summable (fun n : ℕ ↦ ∫ x in Ioi (0 : ℝ), ‖F n x‖) := by
    have hterm : ∀ n : ℕ, (∫ x in Ioi (0 : ℝ), ‖F n x‖) =
        Real.Gamma s.re * ((Nat.choose (n + d) d : ℝ) * ((n + j + 1 : ℕ) : ℝ) ^ (-s.re)) :=
      fun n ↦ by
        have hpos : (0 : ℝ) < (n + j + 1 : ℕ) := by positivity
        have hcongr : EqOn (fun x : ℝ ↦ ‖F n x‖)
            (fun x : ℝ ↦ (Nat.choose (n + d) d : ℝ) *
              (x ^ (s.re - 1) * Real.exp (-(((n + j + 1 : ℕ) : ℝ) * x)))) (Ioi (0 : ℝ)) :=
          fun x hx ↦ by
            dsimp [F]
            rw [norm_mul, Complex.norm_natCast, norm_mul, norm_cpow_eq_rpow_re_of_pos hx, sub_re,
              one_re, Complex.norm_exp, neg_natCast_mul_ofReal_re, neg_mul]
        rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
          Real.integral_rpow_mul_exp_neg_mul_Ioi hs0 hpos, one_div, Real.inv_rpow hpos.le,
          ← Real.rpow_neg hpos.le]; ring
    simp_rw [hterm]
    have hnorm := summable_norm_iff.mpr (summable_choose_mul_cpow_inv (d := d) (j := j) hs)
    refine (hnorm.congr fun n ↦ ?_).mul_left _
    have hpos : (0 : ℝ) < (n + j + 1 : ℕ) := by positivity
    rw [norm_div, Complex.norm_natCast, ← ofReal_natCast, norm_cpow_eq_rpow_re_of_pos hpos,
      div_eq_mul_inv, ← Real.rpow_neg hpos.le]
  have hpw : EqOn (fun x : ℝ ↦ ∑' n : ℕ, F n x)
      (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) * Complex.exp (-((j + 1 : ℕ) : ℂ) * (x : ℂ)) /
        (1 - Complex.exp (-(x : ℂ))) ^ (d + 1)) (Ioi (0 : ℝ)) := fun x hx ↦ by
    have hexp_lt : ‖Complex.exp (-(x : ℂ))‖ < 1 := by
      rw [Complex.norm_exp, neg_re, ofReal_re]
      exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)
    have hbin := (hasSum_choose_mul_pow (d := d) hexp_lt).mul_left
      ((x : ℂ) ^ (s - 1) * Complex.exp (-((j + 1 : ℕ) : ℂ) * (x : ℂ)))
    rw [inv_pow, ← div_eq_mul_inv] at hbin
    refine (hbin.congr_fun fun n ↦ ?_).tsum_eq
    dsimp [F]
    rw [← Complex.exp_nat_mul, show -((n + j + 1 : ℕ) : ℂ) * (x : ℂ) =
      -((j + 1 : ℕ) : ℂ) * (x : ℂ) + (n : ℂ) * -(x : ℂ) by push_cast; ring, Complex.exp_add]
    ring
  refine ⟨Integrable.congr (integrable_tsum_of_summable_integral_norm _ hF_int hF_sum) ?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx; exact hpw hx
  · rw [← setIntegral_congr_fun measurableSet_Ioi hpw,
      ← integral_tsum_of_summable_integral_norm hF_int hF_sum, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    dsimp [F]
    rw [integral_const_mul, mul_left_comm,
      one_div_gamma_mul_integral_cpow_mul_exp_neg_Ioi hs0 (by rw [natCast_re]; positivity),
      mul_one_div]

private lemma cpow_sub_natCast (n j : ℕ) (s : ℂ) :
    ((n + 1 : ℕ) : ℂ) ^ (s - (j : ℂ)) =
      ((n + 1 : ℕ) : ℂ) ^ s * (((n + 1 : ℕ) : ℂ) ^ j)⁻¹ := by
  have hne : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  rw [sub_eq_add_neg, cpow_add _ _ hne, cpow_neg, cpow_natCast]

private lemma summable_inv_cpow_sub {s c : ℂ} (hc : c.re + 1 < s.re) :
    Summable (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℂ) ^ (s - c)) := by
  have h := summable_choose_mul_cpow_inv (d := 0) (j := 0) (s := s - c)
    (by simp only [sub_re, Nat.cast_zero]; linarith)
  exact h.congr fun n ↦ by simp only [add_zero, Nat.choose_zero_right, Nat.cast_one]

private lemma zeta_sub_eq {s c : ℂ} (hc : c.re + 1 < s.re) :
    riemannZeta (s - c) = ∑' n : ℕ, 1 / ((n + 1 : ℕ) : ℂ) ^ (s - c) := by
  simpa only [Nat.cast_add, Nat.cast_one] using
    zeta_eq_tsum_one_div_nat_add_one_cpow (by simp only [sub_re]; linarith)

private lemma tsum_choose_div_cpow_shift {d j : ℕ} (hjd : j ≤ d) {s : ℂ}
    (hs : (d : ℝ) + 1 < s.re) :
    Summable (fun m : ℕ ↦ ((Nat.choose (m + d - j) d : ℕ) : ℂ) / ((m + 1 : ℕ) : ℂ) ^ s) ∧
    ∑' n : ℕ, ((Nat.choose (n + d) d : ℕ) : ℂ) / ((n + j + 1 : ℕ) : ℂ) ^ s =
      ∑' m : ℕ, ((Nat.choose (m + d - j) d : ℕ) : ℂ) / ((m + 1 : ℕ) : ℂ) ^ s := by
  let g : ℕ → ℂ := fun m ↦ ((Nat.choose (m + d - j) d : ℕ) : ℂ) / ((m + 1 : ℕ) : ℂ) ^ s
  have h0 := summable_choose_mul_cpow_inv (d := d) (j := j) hs
  have heq : ∀ n : ℕ, ((Nat.choose (n + d) d : ℕ) : ℂ) / ((n + j + 1 : ℕ) : ℂ) ^ s = g (n + j) :=
    fun n ↦ by
      dsimp [g]; rw [show n + j + d - j = n + d by omega, show n + j + 1 = n + 1 + j by omega]
  have hsum : Summable g := (summable_nat_add_iff j).mp (h0.congr fun n ↦ heq n)
  refine ⟨hsum, ?_⟩
  have hshift : HasSum (fun n ↦ g (n + j))
      (∑' n : ℕ, ((Nat.choose (n + d) d : ℕ) : ℂ) / ((n + j + 1 : ℕ) : ℂ) ^ s) :=
    h0.hasSum.congr_fun fun n ↦ (heq n).symm
  have hzero : ∑ m ∈ Finset.range j, g m = 0 := Finset.sum_eq_zero fun m hm ↦ by
    have hm' : m < j := Finset.mem_range.mp hm
    dsimp [g]; rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_div]
  have hhs : HasSum g (∑' n : ℕ, ((Nat.choose (n + d) d : ℕ) : ℂ) / ((n + j + 1 : ℕ) : ℂ) ^ s) :=
    (hasSum_nat_add_iff' (f := g) j).mp (by simpa only [hzero, sub_zero] using hshift)
  exact hhs.tsum_eq.symm

private lemma cexp_neg_nat_succ_mul (j : ℕ) (x : ℝ) :
    Complex.exp (-((j + 1 : ℕ) : ℂ) * (x : ℂ)) =
      Complex.exp (-(x : ℂ)) * Complex.exp (-(x : ℂ)) ^ j := by
  rw [← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; push_cast; ring

private lemma choose_two_cast (k : ℕ) :
    (Nat.choose k 2 : ℂ) = (1 / 2 : ℂ) * ((k : ℂ) * ((k : ℂ) - 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.choose_succ_succ, Nat.cast_add, Nat.choose_one_right, ih]
    push_cast; linear_combination

private lemma choose_three_cast (k : ℕ) :
    (Nat.choose k 3 : ℂ) = (1 / 6 : ℂ) * ((k : ℂ) * ((k : ℂ) - 1) * ((k : ℂ) - 2)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.choose_succ_succ, Nat.cast_add, choose_two_cast, ih]
    push_cast; linear_combination

private lemma choose_four_cast (k : ℕ) :
    (Nat.choose k 4 : ℂ) =
      (1 / 24 : ℂ) * ((k : ℂ) * ((k : ℂ) - 1) * ((k : ℂ) - 2) * ((k : ℂ) - 3)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.choose_succ_succ, Nat.cast_add, choose_three_cast, ih]
    push_cast; linear_combination

/-- Closed form Eq. (3.1) for $m = 1$:
$\kappa(s; 1) = \sum_{k=1}^{\infty} k \zeta(s, k) = \frac{1}{2}\{\zeta(s - 1) + \zeta(s - 2)\}$
for $\mathrm{Re}(s) > 3$. -/
theorem kappaMoment_one_eq {s : ℂ} (hs : 3 < s.re) :
    kappaMoment s 1 = (1 / 2 : ℂ) * (riemannZeta (s - 1) + riemannZeta (s - 2)) := by
  have hk := (kappaMoment_eq_integral (m := 1) le_rfl (s := s) (by norm_num; linarith)).2
  have hexp := (integral_exp_shift_choose_eq (d := 2) (j := 0) (s := s) (by norm_num; linarith)).2
  have hterm : (fun n : ℕ ↦ ((Nat.choose (n + 2) 2 : ℕ) : ℂ) / ((n + 0 + 1 : ℕ) : ℂ) ^ s) =
      fun n : ℕ ↦ (1 / 2 : ℂ) * (1 / ((n + 1 : ℕ) : ℂ) ^ (s - 1) +
        1 / ((n + 1 : ℕ) : ℂ) ^ (s - 2)) := by
    ext n
    have hne : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have hne_cp : ((n + 1 : ℕ) : ℂ) ^ s ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hne)
    rw [show n + 0 + 1 = n + 1 by ring, choose_two_cast (n + 2),
      show (1 : ℂ) = ((1 : ℕ) : ℂ) by norm_num, cpow_sub_natCast n 1 s,
      show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, cpow_sub_natCast n 2 s]
    push_cast; field_simp [hne, hne_cp]; ring
  have hz1 := summable_inv_cpow_sub (s := s) (c := 1) (by simp only [one_re]; linarith)
  have hz2 := summable_inv_cpow_sub (s := s) (c := 2) (by simp only [Complex.re_ofNat]; linarith)
  rw [hk, show (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) * Complex.exp (-(x : ℂ)) *
        (Polynomial.hirzebruchEulerianPoly ℂ 1).eval (Complex.exp (-(x : ℂ))) /
          (1 - Complex.exp (-(x : ℂ))) ^ (1 + 2)) =
      fun x : ℝ ↦ (x : ℂ) ^ (s - 1) * Complex.exp (-((0 + 1 : ℕ) : ℂ) * (x : ℂ)) /
        (1 - Complex.exp (-(x : ℂ))) ^ (2 + 1) by
    ext x; simp only [Polynomial.hirzebruchEulerianPoly_one, Polynomial.eval_one, mul_one,
      zero_add, Nat.cast_one, neg_mul, one_mul],
    hexp, hterm, tsum_mul_left, hz1.tsum_add hz2,
    zeta_sub_eq (by simp only [one_re]; linarith),
    zeta_sub_eq (by simp only [Complex.re_ofNat]; linarith)]

/-- Closed form for $m = 2$ (Section 3):
$\kappa(s; 2) = \sum_{k=1}^{\infty} k^2 \zeta(s, k) =
\frac{1}{6}\{\zeta(s - 1) + 3\zeta(s - 2) + 2\zeta(s - 3)\}$ for $\mathrm{Re}(s) > 4$. -/
theorem kappaMoment_two_eq {s : ℂ} (hs : 4 < s.re) :
    kappaMoment s 2 =
      (1 / 6 : ℂ) * (riemannZeta (s - 1) + 3 * riemannZeta (s - 2) + 2 * riemannZeta (s - 3)) := by
  have hk := (kappaMoment_eq_integral (m := 2) (by omega) (s := s) (by norm_num; linarith)).2
  let t : ℕ → ℝ → ℂ := fun j x ↦ (x : ℂ) ^ (s - 1) *
    Complex.exp (-((j + 1 : ℕ) : ℂ) * (x : ℂ)) / (1 - Complex.exp (-(x : ℂ))) ^ (3 + 1)
  have h3 : (3 : ℝ) + 1 < s.re := by norm_num; linarith
  obtain ⟨hi0, he0⟩ := integral_exp_shift_choose_eq (d := 3) (j := 0) h3
  obtain ⟨hi1, he1⟩ := integral_exp_shift_choose_eq (d := 3) (j := 1) h3
  have hsplit : (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) * Complex.exp (-(x : ℂ)) *
        (Polynomial.hirzebruchEulerianPoly ℂ 2).eval (Complex.exp (-(x : ℂ))) /
          (1 - Complex.exp (-(x : ℂ))) ^ (2 + 2)) = fun x : ℝ ↦ t 0 x + t 1 x := by
    ext x; dsimp only [t]
    rw [cexp_neg_nat_succ_mul 0 x, cexp_neg_nat_succ_mul 1 x]
    simp only [Polynomial.hirzebruchEulerianPoly_two, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_one]
    ring
  rw [hk, hsplit, integral_add hi0 hi1, mul_add, he0, he1]
  obtain ⟨hs0, hsh0⟩ := tsum_choose_div_cpow_shift (d := 3) (j := 0) (by omega) h3
  obtain ⟨hs1, hsh1⟩ := tsum_choose_div_cpow_shift (d := 3) (j := 1) (by omega) h3
  rw [hsh0, hsh1, ← hs0.tsum_add hs1]
  have hcomb : (fun n : ℕ ↦ ((Nat.choose (n + 3 - 0) 3 : ℕ) : ℂ) / ((n + 1 : ℕ) : ℂ) ^ s +
        ((Nat.choose (n + 3 - 1) 3 : ℕ) : ℂ) / ((n + 1 : ℕ) : ℂ) ^ s) =
      fun n : ℕ ↦ (1 / 6 : ℂ) * (1 / ((n + 1 : ℕ) : ℂ) ^ (s - 1) +
        3 * (1 / ((n + 1 : ℕ) : ℂ) ^ (s - 2)) + 2 * (1 / ((n + 1 : ℕ) : ℂ) ^ (s - 3))) := by
    ext n
    have hne : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have hne_cp : ((n + 1 : ℕ) : ℂ) ^ s ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hne)
    rw [Nat.sub_zero, show n + 3 - 1 = n + 2 by omega,
      choose_three_cast (n + 3), choose_three_cast (n + 2),
      show (1 : ℂ) = ((1 : ℕ) : ℂ) by norm_num, cpow_sub_natCast n 1 s,
      show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, cpow_sub_natCast n 2 s,
      show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num, cpow_sub_natCast n 3 s]
    push_cast; field_simp [hne, hne_cp]; ring
  have hz1 := summable_inv_cpow_sub (s := s) (c := 1) (by simp only [one_re]; linarith)
  have hz2 := summable_inv_cpow_sub (s := s) (c := 2) (by simp only [Complex.re_ofNat]; linarith)
  have hz3 := summable_inv_cpow_sub (s := s) (c := 3) (by simp only [Complex.re_ofNat]; linarith)
  rw [hcomb, tsum_mul_left, (hz1.add (hz2.mul_left 3)).tsum_add (hz3.mul_left 2),
    hz1.tsum_add (hz2.mul_left 3), tsum_mul_left, tsum_mul_left,
    zeta_sub_eq (by simp only [one_re]; linarith),
    zeta_sub_eq (by simp only [Complex.re_ofNat]; linarith),
    zeta_sub_eq (by simp only [Complex.re_ofNat]; linarith)]

/-- Closed form for $m = 3$ (Section 3):
$\kappa(s; 3) = \sum_{k=1}^{\infty} k^3 \zeta(s, k) =
\frac{1}{4}\{\zeta(s - 2) + 2\zeta(s - 3) + \zeta(s - 4)\}$ for $\mathrm{Re}(s) > 5$. -/
theorem kappaMoment_three_eq {s : ℂ} (hs : 5 < s.re) :
    kappaMoment s 3 =
      (1 / 4 : ℂ) * (riemannZeta (s - 2) + 2 * riemannZeta (s - 3) + riemannZeta (s - 4)) := by
  have hk := (kappaMoment_eq_integral (m := 3) (by omega) (s := s) (by norm_num; linarith)).2
  let t : ℕ → ℝ → ℂ := fun j x ↦ (x : ℂ) ^ (s - 1) *
    Complex.exp (-((j + 1 : ℕ) : ℂ) * (x : ℂ)) / (1 - Complex.exp (-(x : ℂ))) ^ (4 + 1)
  have h4 : (4 : ℝ) + 1 < s.re := by norm_num; linarith
  obtain ⟨hi0, he0⟩ := integral_exp_shift_choose_eq (d := 4) (j := 0) h4
  obtain ⟨hi1, he1⟩ := integral_exp_shift_choose_eq (d := 4) (j := 1) h4
  obtain ⟨hi2, he2⟩ := integral_exp_shift_choose_eq (d := 4) (j := 2) h4
  have hi01 : IntegrableOn (fun x : ℝ ↦ t 0 x + (4 : ℂ) * t 1 x) (Ioi (0 : ℝ)) :=
    hi0.add (hi1.const_mul (4 : ℂ))
  have hsplit : (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) * Complex.exp (-(x : ℂ)) *
        (Polynomial.hirzebruchEulerianPoly ℂ 3).eval (Complex.exp (-(x : ℂ))) /
          (1 - Complex.exp (-(x : ℂ))) ^ (3 + 2)) =
      fun x : ℝ ↦ t 0 x + (4 : ℂ) * t 1 x + t 2 x := by
    ext x; dsimp only [t]
    rw [cexp_neg_nat_succ_mul 0 x, cexp_neg_nat_succ_mul 1 x, cexp_neg_nat_succ_mul 2 x]
    simp only [Polynomial.hirzebruchEulerianPoly_three, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.eval_one]
    ring
  rw [hk, hsplit, integral_add hi01 hi2, integral_add hi0 (hi1.const_mul (4 : ℂ)),
    integral_const_mul, mul_add, mul_add, mul_left_comm (1 / Complex.Gamma s) 4, he0, he1, he2]
  obtain ⟨hs0, hsh0⟩ := tsum_choose_div_cpow_shift (d := 4) (j := 0) (by omega) h4
  obtain ⟨hs1, hsh1⟩ := tsum_choose_div_cpow_shift (d := 4) (j := 1) (by omega) h4
  obtain ⟨hs2, hsh2⟩ := tsum_choose_div_cpow_shift (d := 4) (j := 2) (by omega) h4
  rw [hsh0, hsh1, hsh2, ← tsum_mul_left, ← hs0.tsum_add (hs1.mul_left 4),
    ← (hs0.add (hs1.mul_left 4)).tsum_add hs2]
  have hcomb : (fun n : ℕ ↦ ((Nat.choose (n + 4 - 0) 4 : ℕ) : ℂ) / ((n + 1 : ℕ) : ℂ) ^ s +
        4 * (((Nat.choose (n + 4 - 1) 4 : ℕ) : ℂ) / ((n + 1 : ℕ) : ℂ) ^ s) +
        ((Nat.choose (n + 4 - 2) 4 : ℕ) : ℂ) / ((n + 1 : ℕ) : ℂ) ^ s) =
      fun n : ℕ ↦ (1 / 4 : ℂ) * (1 / ((n + 1 : ℕ) : ℂ) ^ (s - 2) +
        2 * (1 / ((n + 1 : ℕ) : ℂ) ^ (s - 3)) + 1 / ((n + 1 : ℕ) : ℂ) ^ (s - 4)) := by
    ext n
    have hne : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have hne_cp : ((n + 1 : ℕ) : ℂ) ^ s ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hne)
    rw [Nat.sub_zero, show n + 4 - 1 = n + 3 by omega, show n + 4 - 2 = n + 2 by omega,
      choose_four_cast (n + 4), choose_four_cast (n + 3), choose_four_cast (n + 2),
      show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, cpow_sub_natCast n 2 s,
      show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num, cpow_sub_natCast n 3 s,
      show (4 : ℂ) = ((4 : ℕ) : ℂ) by norm_num, cpow_sub_natCast n 4 s]
    push_cast; field_simp [hne, hne_cp]; ring
  have hz2 := summable_inv_cpow_sub (s := s) (c := 2) (by simp only [Complex.re_ofNat]; linarith)
  have hz3 := summable_inv_cpow_sub (s := s) (c := 3) (by simp only [Complex.re_ofNat]; linarith)
  have hz4 := summable_inv_cpow_sub (s := s) (c := 4) (by simp only [Complex.re_ofNat]; linarith)
  rw [hcomb, tsum_mul_left, (hz2.add (hz3.mul_left 2)).tsum_add hz4, hz2.tsum_add (hz3.mul_left 2),
    tsum_mul_left, zeta_sub_eq (by simp only [Complex.re_ofNat]; linarith),
    zeta_sub_eq (by simp only [Complex.re_ofNat]; linarith),
    zeta_sub_eq (by simp only [Complex.re_ofNat]; linarith)]

end Papers.arxiv_2104_00957
