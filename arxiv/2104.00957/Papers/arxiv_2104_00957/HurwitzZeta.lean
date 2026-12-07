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

public import PaperLib.NumberTheory.LSeries.HurwitzLerchZeta
public import PaperLib.NumberTheory.LSeries.LerchZeta

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Module.Connected

/-!
# The Two-Variable Hurwitz Zeta Function and Series Identities

This module formalizes in Lean with standard Lean axioms the complex-argument Hurwitz zeta
function $\zeta(s, \alpha)$ and its Dirichlet series, shift, and half-parameter identities from
Section 1 of R. B. Paris, *"A note on some infinite sums of Hurwitz zeta functions"*,
arXiv:2104.00957v2.

## Main declarations

- `Papers.arxiv_2104_00957.hurwitzZeta`: two-variable Hurwitz zeta function $\zeta(s, \alpha)$
  extending $\sum_{n=0}^{\infty} (n + \alpha)^{-s}$ to all $s \in \mathbb{C}$ when $\alpha > 0$ is
  real via `lerchZeta`, and to $\mathrm{Re}(s) > 0$ when $\alpha \notin -\mathbb{N}$ via
  compensated differences with `riemannZeta`.
- `Papers.arxiv_2104_00957.hurwitzZeta_ofReal_eq_lerchZeta`,
  `Papers.arxiv_2104_00957.hurwitzZeta_ofReal_mem_Ioc`,
  `Papers.arxiv_2104_00957.hurwitzZeta_one_right`,
  `Papers.arxiv_2104_00957.hurwitzZeta_eq_hurwitzLerchZeta`: bridges to `lerchZeta`, Mathlib's
  `HurwitzZeta.hurwitzZeta`, `riemannZeta`, and `hurwitzLerchZeta 1`.
- `Papers.arxiv_2104_00957.hasSum_hurwitzZeta`,
  `Papers.arxiv_2104_00957.hurwitzZeta_eq_tsum`: defining Dirichlet series
  $\zeta(s, \alpha) = \sum_{n=0}^{\infty} (n + \alpha)^{-s}$ for $\mathrm{Re}(s) > 1$ and
  $\alpha \notin -\mathbb{N}$.
- `Papers.arxiv_2104_00957.hasSum_hurwitzZeta_sub_riemannZeta`,
  `Papers.arxiv_2104_00957.hasSum_hurwitzZeta_sub`,
  `Papers.arxiv_2104_00957.hurwitzZeta_add_one`,
  `Papers.arxiv_2104_00957.hurwitzZeta_one_half_of_ne_one`: analytic continuation identities.

## Source correspondence

- Section 1, Hurwitz zeta series (`main.tex` lines 71–73): `hurwitzZeta`, `hurwitzZeta_def`,
  `hurwitzZeta_one_right`, `hurwitzZeta_eq_hurwitzLerchZeta`, `hasSum_hurwitzZeta`,
  `hurwitzZeta_eq_tsum`.
-/

public section

open Complex Real Set Filter MeasureTheory intervalIntegral
open scoped Topology

namespace Papers.arxiv_2104_00957

/-! ### Complex power and shifted p-series comparison helpers -/

private lemma ne_neg_natCast_of_re_pos {α : ℂ} (hα : 0 < α.re) (n : ℕ) : α ≠ -(n : ℂ) :=
  fun hn ↦ by
    linarith [show α.re = -(n : ℝ) by simpa using congrArg Complex.re hn,
      Nat.cast_nonneg (α := ℝ) n]

private lemma differentiable_const_cpow_neg {w : ℂ} (hw : 0 < w.re) :
    Differentiable ℂ (fun s : ℂ ↦ w ^ (-s)) := by
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw
  simp_rw [cpow_def_of_ne_zero hw0]; exact (differentiable_id.neg.const_mul _).cexp

private lemma differentiable_one_div_const_cpow {w : ℂ} (hw : 0 < w.re) :
    Differentiable ℂ (fun s : ℂ ↦ 1 / w ^ s) := by
  have h : (fun s : ℂ ↦ 1 / w ^ s) = fun s : ℂ ↦ w ^ (-s) := by ext s; rw [one_div, cpow_neg]
  exact h ▸ differentiable_const_cpow_neg hw

private lemma norm_cpow_le_of_re_pos {z : ℂ} (hz : 0 < z.re) (s : ℂ) :
    ‖z ^ s‖ ≤ ‖z‖ ^ s.re * Real.exp (π * |s.im|) := by
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  rw [norm_cpow_of_ne_zero hz0, div_eq_mul_inv, ← Real.exp_neg]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.rpow_nonneg (norm_nonneg z) _)
  calc -(arg z * s.im) ≤ |-(arg z * s.im)| := le_abs_self _
    _ = |arg z| * |s.im| := by rw [abs_neg, abs_mul]
    _ ≤ π * |s.im| := mul_le_mul_of_nonneg_right (abs_arg_le_pi z) (abs_nonneg _)

private lemma norm_one_div_add_cpow_sub_le {s w : ℂ} (hs : -1 < s.re) (hw : 0 < w.re) (n : ℕ) :
    ‖1 / ((n : ℂ) + w) ^ s - 1 / ((n : ℂ) + 1) ^ s‖ ≤
      ‖s‖ * ‖w - 1‖ * Real.exp (π * |s.im|) * ((n : ℝ) + min 1 w.re) ^ (-(s.re + 1)) := by
  let γ : ℝ → ℂ := fun t ↦ (n : ℂ) + 1 + (t : ℂ) * (w - 1)
  have hγ_ge_re : ∀ t ∈ Icc (0 : ℝ) 1, (n : ℝ) + min 1 w.re ≤ (γ t).re := fun t ht ↦ by
    have hre : (γ t).re = (n : ℝ) + (1 - t) + t * w.re := by simp [γ]; ring
    linarith [mul_le_of_le_one_right (by linarith [ht.2] : 0 ≤ 1 - t) (min_le_left 1 w.re),
      mul_le_mul_of_nonneg_left (min_le_right 1 w.re) ht.1]
  have hγ_re : ∀ t ∈ Icc (0 : ℝ) 1, 0 < (γ t).re := fun t ht ↦
    lt_of_lt_of_le (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) (lt_min zero_lt_one hw))
      (hγ_ge_re t ht)
  let F : ℝ → ℂ := fun t ↦ (γ t) ^ (-s)
  let F' : ℝ → ℂ := fun t ↦ -s * (w - 1) * (γ t) ^ (-s - 1)
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt F (F' t) t := fun t ht ↦ by
    have hlin : HasDerivAt (fun z : ℂ ↦ (n : ℂ) + 1 + z * (w - 1)) (w - 1) (t : ℂ) := by
      simpa using ((hasDerivAt_id (t : ℂ)).mul_const (w - 1)).const_add ((n : ℂ) + 1)
    exact ((hlin.cpow_const (Complex.mem_slitPlane_iff.mpr (.inl (hγ_re t ht)))).congr_deriv
      (by dsimp only [F', γ]; ring)).comp_ofReal
  have hcontF' : ContinuousOn F' (Icc (0 : ℝ) 1) := fun t ht ↦ by
    have hγc : Continuous γ := by fun_prop
    exact continuousWithinAt_const.mul
      ((continuousAt_cpow_const (Complex.mem_slitPlane_iff.mpr (.inl (hγ_re t ht)))).comp
        hγc.continuousAt).continuousWithinAt
  have hint : IntervalIntegrable F' volume 0 1 := hcontF'.intervalIntegrable_of_Icc zero_le_one
  have hftc : ∫ t in (0 : ℝ)..1, F' t = 1 / ((n : ℂ) + w) ^ s - 1 / ((n : ℂ) + 1) ^ s := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ hderiv t (uIcc_of_le (zero_le_one' ℝ) ▸ ht)) hint]
    simp only [F, γ, ofReal_one, ofReal_zero, one_mul, zero_mul, add_zero, one_div, cpow_neg,
      show (n : ℂ) + 1 + (w - 1) = (n : ℂ) + w by ring]
  rw [← hftc]
  set C := ‖s‖ * ‖w - 1‖ * Real.exp (π * |s.im|) * ((n : ℝ) + min 1 w.re) ^ (-(s.re + 1))
  have hbound : ∀ t ∈ Icc (0 : ℝ) 1, ‖F' t‖ ≤ C := fun t ht ↦ by
    dsimp only [F', C]; rw [norm_mul, norm_mul, norm_neg, mul_assoc (‖s‖ * ‖w - 1‖)]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (norm_nonneg s) (norm_nonneg (w - 1)))
    have h1 := norm_cpow_le_of_re_pos (hγ_re t ht) (-s - 1)
    rw [show (-s - 1).re = -(s.re + 1) by simp; ring, show |(-s - 1).im| = |s.im| by simp,
      mul_comm _ (Real.exp _)] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos
        (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) (lt_min zero_lt_one hw))
        ((hγ_ge_re t ht).trans (Complex.re_le_norm _)) (by linarith))
      (Real.exp_nonneg _))
  exact (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans
    ((intervalIntegral.integral_mono_on zero_le_one hint.norm intervalIntegrable_const
      hbound).trans_eq (by simp))

/-- Summability of the shifted real $p$-series $\sum_{n=0}^{\infty} (n + c)^{-\sigma}$ for
$c > 0$ and $\sigma > 1$. -/
theorem summable_rpow_neg_shift {c σ : ℝ} (hc : 0 < c) (hσ : 1 < σ) :
    Summable (fun n : ℕ ↦ ((n : ℝ) + c) ^ (-σ)) := by
  have h1 := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_rpow.mpr hσ)
  refine (summable_nat_add_iff 1).mp (Summable.of_nonneg_of_le
    (fun _ ↦ Real.rpow_nonneg (by positivity) _) (fun n ↦ ?_) h1)
  have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  rw [one_div, ← Real.rpow_neg hpos.le]
  exact Real.rpow_le_rpow_of_nonpos hpos
    (show ((n + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) + c by linarith) (by linarith)

/-- Integral-test upper bound $\sum_{n=0}^{\infty} (n + a)^{-\sigma} \le a^{-\sigma} +
\frac{a^{1-\sigma}}{\sigma - 1}$ for $\sigma > 1$ and $a > 0$. -/
theorem tsum_rpow_neg_shift_le {σ a : ℝ} (hσ : 1 < σ) (ha : 0 < a) :
    (∑' n : ℕ, ((n : ℝ) + a) ^ (-σ)) ≤ a ^ (-σ) + a ^ (1 - σ) / (σ - 1) := by
  have hsum := summable_rpow_neg_shift ha hσ
  rw [hsum.tsum_eq_zero_add, Nat.cast_zero, zero_add]
  have htail : (∑' n : ℕ, (((n + 1 : ℕ) : ℝ) + a) ^ (-σ)) ≤ a ^ (1 - σ) / (σ - 1) := by
    refine Real.tsum_le_of_sum_range_le (fun _ ↦ Real.rpow_nonneg (by positivity) _) fun N ↦ ?_
    have hstep : ∀ n : ℕ, (((n + 1 : ℕ) : ℝ) + a) ^ (-σ) ≤
        (((n : ℝ) + a) ^ (1 - σ) - (((n + 1 : ℕ) : ℝ) + a) ^ (1 - σ)) / (σ - 1) := fun n ↦ by
      set c : ℝ := (n : ℝ) + a
      have hc : 0 < c := by dsimp [c]; positivity
      have hderiv : ∀ t ∈ Icc c (c + 1), HasDerivAt (fun x : ℝ ↦ x ^ (1 - σ) / (1 - σ))
          (t ^ (-σ)) t := fun t ht ↦ by
        refine ((Real.hasDerivAt_rpow_const (Or.inl (by linarith [ht.1] : t ≠ 0))).div_const
          (1 - σ)).congr_deriv ?_
        rw [show (1 - σ) - 1 = -σ by ring, mul_div_cancel_left₀ _ (by linarith)]
      obtain ⟨ξ, hξ, hmv⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ ↦ x ^ (1 - σ) / (1 - σ))
        (fun t ↦ t ^ (-σ)) (by linarith : c < c + 1)
        (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ hderiv t ⟨ht.1.le, ht.2.le⟩)
      have h1 : (c + 1) ^ (-σ) ≤ ξ ^ (-σ) :=
        Real.rpow_le_rpow_of_nonpos (by linarith [hξ.1]) hξ.2.le (by linarith)
      have hrew : ((c + 1) ^ (1 - σ) / (1 - σ) - c ^ (1 - σ) / (1 - σ)) / (c + 1 - c) =
          (c ^ (1 - σ) - (c + 1) ^ (1 - σ)) / (σ - 1) := by
        rw [add_sub_cancel_left, div_one]
        field_simp [show 1 - σ ≠ 0 by linarith, show σ - 1 ≠ 0 by linarith]; ring
      have h2 : (c + 1) ^ (-σ) ≤ (c ^ (1 - σ) - (c + 1) ^ (1 - σ)) / (σ - 1) := by
        linarith [h1, hmv, hrew]
      dsimp [c] at h2
      simpa [Nat.cast_add, Nat.cast_one, add_assoc, add_comm 1 a] using h2
    calc (∑ n ∈ Finset.range N, (((n + 1 : ℕ) : ℝ) + a) ^ (-σ))
        ≤ ∑ n ∈ Finset.range N,
            (((n : ℝ) + a) ^ (1 - σ) - (((n + 1 : ℕ) : ℝ) + a) ^ (1 - σ)) / (σ - 1) :=
          Finset.sum_le_sum fun n _ ↦ hstep n
      _ = (a ^ (1 - σ) - (((N : ℝ) + a) ^ (1 - σ))) / (σ - 1) := by
          induction N with
          | zero => simp
          | succ N ih => rw [Finset.sum_range_succ, ih, Nat.cast_succ]; ring
      _ ≤ a ^ (1 - σ) / (σ - 1) :=
          div_le_div_of_nonneg_right
            (by linarith [Real.rpow_nonneg (by positivity : 0 ≤ (N : ℝ) + a) (1 - σ)])
            (by linarith)
  linarith

private lemma summable_one_div_add_cpow_sub {s w : ℂ} (hs : 0 < s.re) (hw : 0 < w.re) :
    Summable (fun n : ℕ ↦ 1 / ((n : ℂ) + w) ^ s - 1 / ((n : ℂ) + 1) ^ s) :=
  Summable.of_norm_bounded
    ((summable_rpow_neg_shift (lt_min zero_lt_one hw) (by linarith : 1 < s.re + 1)).mul_left _)
    (fun n ↦ norm_one_div_add_cpow_sub_le (by linarith) hw n)

/-- Termwise norm bound $\|(n + w)^{-s}\| \le e^{\pi |\mathrm{Im}(s)|} (n + \mathrm{Re}(w))^{-
\mathrm{Re}(s)}$ for $\mathrm{Re}(s), \mathrm{Re}(w) > 0$. -/
theorem norm_one_div_add_cpow_le {s w : ℂ} (hs : 0 < s.re) (hw : 0 < w.re) (n : ℕ) :
    ‖1 / ((n : ℂ) + w) ^ s‖ ≤ Real.exp (π * |s.im|) * ((n : ℝ) + w.re) ^ (-s.re) := by
  have hre : 0 < ((n : ℂ) + w).re := by simp; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hge : (n : ℝ) + w.re ≤ ‖(n : ℂ) + w‖ :=
    (by simp : (n : ℝ) + w.re = ((n : ℂ) + w).re).le.trans (Complex.re_le_norm _)
  rw [one_div, ← cpow_neg]
  have h1 := norm_cpow_le_of_re_pos hre (-s)
  simp only [neg_re, neg_im, abs_neg, mul_comm _ (Real.exp _)] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) n]) hge (by linarith))
    (Real.exp_nonneg _))

private lemma summable_one_div_add_cpow {s w : ℂ} (hs : 1 < s.re) (hw : 0 < w.re) :
    Summable (fun n : ℕ ↦ 1 / ((n : ℂ) + w) ^ s) :=
  Summable.of_norm_bounded ((summable_rpow_neg_shift hw hs).mul_left (Real.exp (π * |s.im|)))
    (norm_one_div_add_cpow_le (zero_lt_one.trans hs) hw)

private lemma tendsto_one_div_add_cpow_zero {s w : ℂ} (hs : 0 < s.re) (hw : 0 < w.re) :
    Tendsto (fun K : ℕ ↦ 1 / ((K : ℂ) + w) ^ s) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (norm_one_div_add_cpow_le hs hw) ?_
  simpa using ((tendsto_rpow_neg_atTop hs).comp
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).const_mul (Real.exp (π * |s.im|))

private lemma hasSum_one_div_nat_add_one_cpow {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n : ℕ ↦ 1 / ((n : ℂ) + 1) ^ s) (riemannZeta s) := by
  have h := hasSum_lerchZeta_of_one_lt_re 0 zero_lt_one hs
  rw [lerchZeta_zero_one_eq_riemannZeta] at h
  exact h.congr_fun fun _ ↦ by simp

private lemma differentiableOn_tsum_one_div_add_cpow_sub {w : ℂ} (hw : 0 < w.re) :
    DifferentiableOn ℂ (fun s : ℂ ↦ ∑' n : ℕ, (1 / ((n : ℂ) + w) ^ s - 1 / ((n : ℂ) + 1) ^ s))
      {s : ℂ | 0 < s.re} := by
  intro s₀ hs₀; change 0 < s₀.re at hs₀
  let σ₀ : ℝ := s₀.re / 2; let σ₁ : ℝ := s₀.re + 1; let B : ℝ := |s₀.im| + 1
  let V : Set ℂ := {s : ℂ | σ₀ < s.re ∧ s.re < σ₁ ∧ |s.im| < B}
  have hV_open : IsOpen V := (isOpen_lt continuous_const continuous_re).inter
    ((isOpen_lt continuous_re continuous_const).inter
      (isOpen_lt (continuous_abs.comp continuous_im) continuous_const))
  have hs₀V : s₀ ∈ V := ⟨by dsimp [σ₀]; linarith, by dsimp [σ₁]; linarith,
    by dsimp [B]; linarith⟩
  have hσ₀ : 0 < σ₀ := by dsimp [σ₀]; linarith
  have hc : 0 < min 1 w.re := lt_min zero_lt_one hw
  set C : ℝ := (σ₁ + B) * ‖w - 1‖ * Real.exp (π * B)
  have hC0 : 0 ≤ C := by dsimp [C, σ₁, B]; positivity
  let u : ℕ → ℝ := fun n ↦
    C * max (((n : ℝ) + min 1 w.re) ^ (-(σ₀ + 1))) (((n : ℝ) + min 1 w.re) ^ (-(σ₁ + 1)))
  have hu : Summable u := Summable.mul_left C (Summable.of_nonneg_of_le
    (fun _ ↦ le_trans (Real.rpow_nonneg (by positivity) _) (le_max_left _ _))
    (fun _ ↦ max_le_add_of_nonneg (Real.rpow_nonneg (by positivity) _)
      (Real.rpow_nonneg (by positivity) _))
    ((summable_rpow_neg_shift hc (by linarith)).add
      (summable_rpow_neg_shift hc (by dsimp [σ₁]; linarith))))
  have hf_diff : ∀ n : ℕ,
      DifferentiableOn ℂ (fun s : ℂ ↦ 1 / ((n : ℂ) + w) ^ s - 1 / ((n : ℂ) + 1) ^ s) V :=
    fun n ↦ ((differentiable_one_div_const_cpow
      (by simp; linarith [Nat.cast_nonneg (α := ℝ) n])).sub
      (differentiable_one_div_const_cpow
        (by simp; linarith [Nat.cast_nonneg (α := ℝ) n]))).differentiableOn
  have hbound : ∀ (n : ℕ) (s : ℂ), s ∈ V →
      ‖1 / ((n : ℂ) + w) ^ s - 1 / ((n : ℂ) + 1) ^ s‖ ≤ u n := fun n s hsV ↦ by
    have hsnorm : ‖s‖ ≤ σ₁ + B := (Complex.norm_le_abs_re_add_abs_im s).trans
      (by rw [abs_of_pos (hσ₀.trans hsV.1)]; linarith [hsV.2.1, hsV.2.2])
    have hC : ‖s‖ * ‖w - 1‖ * Real.exp (π * |s.im|) ≤ C :=
      mul_le_mul (mul_le_mul_of_nonneg_right hsnorm (norm_nonneg _))
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsV.2.2.le Real.pi_pos.le))
        (Real.exp_nonneg _) (by dsimp [σ₁, B]; positivity)
    refine ((norm_one_div_add_cpow_sub_le (by linarith [hsV.1]) hw n).trans
      (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg (by positivity) _))).trans
      (mul_le_mul_of_nonneg_left ?_ hC0)
    rcases le_or_gt 1 ((n : ℝ) + min 1 w.re) with hge1 | hlt1
    · exact (Real.rpow_le_rpow_of_exponent_le hge1 (by linarith [hsV.1])).trans (le_max_left _ _)
    · exact (Real.rpow_le_rpow_of_exponent_ge (by positivity) hlt1.le
        (by linarith [hsV.2.1])).trans (le_max_right _ _)
  exact ((differentiableOn_tsum_of_summable_norm hu hf_diff hV_open hbound).differentiableAt
    (hV_open.mem_nhds hs₀V)).differentiableWithinAt

/-! ### Section 1: The Hurwitz Zeta Function -/

/-- The two-variable Hurwitz zeta function $\zeta(s, \alpha)$, continuing
$\sum_{n=0}^{\infty} (n + \alpha)^{-s}$ to all $s \in \mathbb{C}$ when $\alpha > 0$ is real via
`lerchZeta`, and to $\{s \in \mathbb{C} : \mathrm{Re}(s) > 0\}$ when $\alpha \notin -\mathbb{N}$
via finite shift and compensated comparison with `riemannZeta`. Returns `0` outside its domain. -/
noncomputable def hurwitzZeta (s α : ℂ) : ℂ :=
  let _ := Classical.propDecidable
  if α.im = 0 ∧ 0 < α.re then lerchZeta 0 α.re s
  else if (∀ n : ℕ, α ≠ -(n : ℂ)) ∧ 0 < s.re then
    let N : ℕ := ⌊max 0 (1 - α.re)⌋₊ + 1
    (∑ k ∈ Finset.range N, 1 / ((k : ℂ) + α) ^ s) + riemannZeta s +
      ∑' n : ℕ, (1 / ((n : ℂ) + (α + (N : ℂ))) ^ s - 1 / ((n : ℂ) + 1) ^ s)
  else 0

/-- Definitional unfolding of `hurwitzZeta`. -/
theorem hurwitzZeta_def (s α : ℂ) :
    hurwitzZeta s α =
      let _ := Classical.propDecidable
      if α.im = 0 ∧ 0 < α.re then lerchZeta 0 α.re s
      else if (∀ n : ℕ, α ≠ -(n : ℂ)) ∧ 0 < s.re then
        let N : ℕ := ⌊max 0 (1 - α.re)⌋₊ + 1
        (∑ k ∈ Finset.range N, 1 / ((k : ℂ) + α) ^ s) + riemannZeta s +
          ∑' n : ℕ, (1 / ((n : ℂ) + (α + (N : ℂ))) ^ s - 1 / ((n : ℂ) + 1) ^ s)
      else 0 := by rfl

/-- For real $a > 0$, `hurwitzZeta s a` coincides with `lerchZeta 0 a s`. -/
@[simp, grind =]
theorem hurwitzZeta_ofReal_eq_lerchZeta {a : ℝ} (ha : 0 < a) (s : ℂ) :
    hurwitzZeta s (a : ℂ) = lerchZeta 0 a s := by
  classical rw [hurwitzZeta_def, ite_eq_left ⟨ofReal_im a, by simpa using ha⟩]; simp

/-- For $a \in (0, 1]$, `hurwitzZeta s a` agrees with
`HurwitzZeta.hurwitzZeta (a : UnitAddCircle) s`. -/
theorem hurwitzZeta_ofReal_mem_Ioc {a : ℝ} (ha : a ∈ Ioc (0 : ℝ) 1) (s : ℂ) :
    hurwitzZeta s (a : ℂ) = HurwitzZeta.hurwitzZeta (a : UnitAddCircle) s := by
  rw [hurwitzZeta_ofReal_eq_lerchZeta ha.1 s, lerchZeta_zero_eq_hurwitzZeta ha s]

/-- At $\alpha = 1$, $\zeta(s, 1) = \zeta(s)$. -/
@[simp, grind =]
theorem hurwitzZeta_one_right (s : ℂ) : hurwitzZeta s 1 = riemannZeta s := by
  simpa [lerchZeta_zero_one_eq_riemannZeta] using hurwitzZeta_ofReal_eq_lerchZeta zero_lt_one s

/-- Real unit shift identity: $\zeta(s, a + 1) = \zeta(s, a) - a^{-s}$ for $a > 0$. -/
theorem hurwitzZeta_ofReal_add_one {a : ℝ} (ha : 0 < a) (s : ℂ) :
    hurwitzZeta s (((a + 1 : ℝ) : ℂ)) = hurwitzZeta s (a : ℂ) - (a : ℂ) ^ (-s) := by
  rw [hurwitzZeta_ofReal_eq_lerchZeta (by linarith : 0 < a + 1),
    hurwitzZeta_ofReal_eq_lerchZeta ha, lerchZeta_beta_add_one_of_int ⟨0, by simp⟩ ha s]

/-- Complex-addition form of `hurwitzZeta_ofReal_add_one` for $a > 0$. -/
theorem hurwitzZeta_ofReal_add_one' {a : ℝ} (ha : 0 < a) (s : ℂ) :
    hurwitzZeta s ((a : ℂ) + 1) = hurwitzZeta s (a : ℂ) - (a : ℂ) ^ (-s) := by
  simpa using hurwitzZeta_ofReal_add_one ha s

private lemma pos_sub_ceil_sub_one {a : ℝ} (ha : 0 < a) :
    0 < a - (Nat.ceil (a - 1) : ℝ) := by
  by_cases hle : a ≤ 1
  · simp [Nat.ceil_eq_zero.mpr (by linarith : a - 1 ≤ 0), ha]
  · push Not at hle; linarith [Nat.ceil_lt_add_one (show 0 ≤ a - 1 by linarith)]

private lemma differentiable_lerchZeta_zero_sub_riemannZeta {a : ℝ} (ha : 0 < a) :
    Differentiable ℂ (fun s : ℂ ↦ lerchZeta 0 a s - riemannZeta s) := by
  have heq : (fun s : ℂ ↦ lerchZeta 0 a s - riemannZeta s) = fun s ↦
      (HurwitzZeta.hurwitzZeta ((a - (Nat.ceil (a - 1) : ℝ) : ℝ) : UnitAddCircle) s -
        HurwitzZeta.hurwitzZeta (0 : UnitAddCircle) s) -
      ∑ k ∈ Finset.range (Nat.ceil (a - 1)),
        (((k : ℝ) + (a - (Nat.ceil (a - 1) : ℝ)) : ℝ) : ℂ) ^ (-s) := by
    ext s; rw [lerchZeta_of_int ⟨0, by simp⟩ ha s, ← HurwitzZeta.hurwitzZeta_zero]; ring
  rw [heq]; refine (HurwitzZeta.differentiable_hurwitzZeta_sub_hurwitzZeta _ 0).sub
    (Differentiable.fun_sum fun k _ ↦ ?_)
  have hkpos := add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) (pos_sub_ceil_sub_one ha)
  exact differentiable_const_cpow_neg (by rwa [ofReal_re])

private lemma lerchZeta_zero_sub_riemannZeta_eq_tsum {a : ℝ} (ha : 0 < a) {s : ℂ}
    (hs : 0 < s.re) :
    lerchZeta 0 a s - riemannZeta s =
      ∑' n : ℕ, (1 / ((n : ℂ) + (a : ℂ)) ^ s - 1 / ((n : ℂ) + 1) ^ s) := by
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const continuous_re
  have hL := (differentiable_lerchZeta_zero_sub_riemannZeta ha).differentiableOn.analyticOnNhd hopen
  have hR := (differentiableOn_tsum_one_div_add_cpow_sub
    (w := (a : ℂ)) (by simpa using ha)).analyticOnNhd hopen
  have hev : (fun z : ℂ ↦ lerchZeta 0 a z - riemannZeta z) =ᶠ[𝓝 (2 : ℂ)]
      fun z : ℂ ↦ ∑' n : ℕ, (1 / ((n : ℂ) + (a : ℂ)) ^ z - 1 / ((n : ℂ) + 1) ^ z) := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
      (by norm_num : (2 : ℂ) ∈ {z : ℂ | 1 < z.re})] with z hz
    have h1 : HasSum (fun n : ℕ ↦ 1 / ((n : ℂ) + (a : ℂ)) ^ z) (lerchZeta 0 a z) :=
      (hasSum_lerchZeta_of_one_lt_re 0 ha hz).congr_fun fun _ ↦ by simp
    exact (h1.sub (hasSum_one_div_nat_add_one_cpow hz)).tsum_eq.symm
  exact hL.eqOn_of_preconnected_of_eventuallyEq hR (convex_halfSpace_re_gt 0).isPreconnected
    (by norm_num : (2 : ℂ) ∈ {z : ℂ | 0 < z.re}) hev hs

/-- Compensated difference series for $\zeta(s, \alpha) - \zeta(s)$ on $\mathrm{Re}(s) > 0$,
$\mathrm{Re}(\alpha) > 0$. -/
theorem hasSum_hurwitzZeta_sub_riemannZeta {s α : ℂ} (hs : 0 < s.re) (hα : 0 < α.re) :
    HasSum (fun n : ℕ ↦ 1 / ((n : ℂ) + α) ^ s - 1 / ((n : ℂ) + 1) ^ s)
      (hurwitzZeta s α - riemannZeta s) := by
  have hsum := summable_one_div_add_cpow_sub hs hα
  suffices htsum : hurwitzZeta s α - riemannZeta s =
      ∑' n : ℕ, (1 / ((n : ℂ) + α) ^ s - 1 / ((n : ℂ) + 1) ^ s) from htsum ▸ hsum.hasSum
  by_cases him : α.im = 0
  · rw [show α = (α.re : ℂ) by apply Complex.ext <;> simp [him],
      hurwitzZeta_ofReal_eq_lerchZeta hα, lerchZeta_zero_sub_riemannZeta_eq_tsum hα hs]
  · classical
    rw [hurwitzZeta_def, ite_eq_right (fun h ↦ him h.1),
      ite_eq_left ⟨ne_neg_natCast_of_re_pos hα, hs⟩]; dsimp only
    rw [Nat.floor_eq_zero.mpr (max_lt zero_lt_one (by linarith : 1 - α.re < 1)),
      zero_add, Finset.sum_range_one, Nat.cast_zero, zero_add, Nat.cast_one]
    have htele : ∀ K : ℕ,
        1 / α ^ s + (∑ n ∈ Finset.range K,
          (1 / ((n : ℂ) + (α + 1)) ^ s - 1 / ((n : ℂ) + 1) ^ s)) =
        (∑ n ∈ Finset.range K, (1 / ((n : ℂ) + α) ^ s - 1 / ((n : ℂ) + 1) ^ s)) +
          1 / ((K : ℂ) + α) ^ s := fun K ↦ by
      induction K with
      | zero => simp
      | succ K ih =>
        rw [Finset.sum_range_succ, ← add_assoc, ih, Finset.sum_range_succ, Nat.cast_succ,
          show (K : ℂ) + (α + 1) = (K : ℂ) + 1 + α by ring]; ring
    have hsum1 := summable_one_div_add_cpow_sub hs (show 0 < (α + 1).re by simp; linarith)
    have hL : Tendsto (fun K : ℕ ↦ 1 / α ^ s + ∑ n ∈ Finset.range K,
        (1 / ((n : ℂ) + (α + 1)) ^ s - 1 / ((n : ℂ) + 1) ^ s)) atTop
        (𝓝 (1 / α ^ s + ∑' n : ℕ, (1 / ((n : ℂ) + (α + 1)) ^ s - 1 / ((n : ℂ) + 1) ^ s))) :=
      tendsto_const_nhds.add hsum1.hasSum.tendsto_sum_nat
    simp_rw [htele] at hL
    have hR : Tendsto (fun K : ℕ ↦ (∑ n ∈ Finset.range K,
        (1 / ((n : ℂ) + α) ^ s - 1 / ((n : ℂ) + 1) ^ s)) + 1 / ((K : ℂ) + α) ^ s) atTop
        (𝓝 (∑' n : ℕ, (1 / ((n : ℂ) + α) ^ s - 1 / ((n : ℂ) + 1) ^ s))) := by
      simpa using hsum.hasSum.tendsto_sum_nat.add (tendsto_one_div_add_cpow_zero hs hα)
    linear_combination tendsto_nhds_unique hL hR

/-- Decomposition $\zeta(s, \alpha) = \zeta(s) + \sum_{n=0}^{\infty} ((n + \alpha)^{-s} -
(n + 1)^{-s})$ for $\mathrm{Re}(s) > 0$ and $\mathrm{Re}(\alpha) > 0$. -/
theorem hurwitzZeta_eq_riemannZeta_add_tsum {s α : ℂ} (hs : 0 < s.re) (hα : 0 < α.re) :
    hurwitzZeta s α = riemannZeta s +
      ∑' n : ℕ, (1 / ((n : ℂ) + α) ^ s - 1 / ((n : ℂ) + 1) ^ s) := by
  linear_combination -(hasSum_hurwitzZeta_sub_riemannZeta hs hα).tsum_eq

/-- Difference series for two Hurwitz zeta functions on $\mathrm{Re}(s) > 0$ and
$\mathrm{Re}(\alpha), \mathrm{Re}(\beta) > 0$. -/
theorem hasSum_hurwitzZeta_sub {s α β : ℂ} (hs : 0 < s.re) (hα : 0 < α.re) (hβ : 0 < β.re) :
    HasSum (fun n : ℕ ↦ 1 / ((n : ℂ) + α) ^ s - 1 / ((n : ℂ) + β) ^ s)
      (hurwitzZeta s α - hurwitzZeta s β) := by
  simpa [sub_sub_sub_cancel_right] using
    (hasSum_hurwitzZeta_sub_riemannZeta hs hα).sub (hasSum_hurwitzZeta_sub_riemannZeta hs hβ)

/-- Unit parameter shift $\zeta(s, \alpha + 1) = \zeta(s, \alpha) - \alpha^{-s}$ for
$\mathrm{Re}(s) > 0$ and $\mathrm{Re}(\alpha) > 0$. -/
theorem hurwitzZeta_add_one {s α : ℂ} (hs : 0 < s.re) (hα : 0 < α.re) :
    hurwitzZeta s (α + 1) = hurwitzZeta s α - α ^ (-s) := by
  have hsum := hasSum_hurwitzZeta_sub hs (show 0 < (α + 1).re by simp; linarith) hα
  have htele : ∀ K : ℕ,
      (∑ n ∈ Finset.range K, (1 / ((n : ℂ) + (α + 1)) ^ s - 1 / ((n : ℂ) + α) ^ s)) =
      1 / ((K : ℂ) + α) ^ s - 1 / α ^ s := fun K ↦ by
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ, ih, Nat.cast_succ,
        show (K : ℂ) + (α + 1) = (K : ℂ) + 1 + α by ring]; ring
  have htend : Tendsto (fun K : ℕ ↦ ∑ n ∈ Finset.range K,
      (1 / ((n : ℂ) + (α + 1)) ^ s - 1 / ((n : ℂ) + α) ^ s)) atTop (𝓝 (-α ^ (-s))) := by
    simp_rw [htele]
    simpa [one_div, cpow_neg] using (tendsto_one_div_add_cpow_zero hs hα).sub tendsto_const_nhds
  linear_combination tendsto_nhds_unique hsum.tendsto_sum_nat htend

/-- Defining Dirichlet series $\zeta(s, \alpha) = \sum_{n=0}^{\infty} (n + \alpha)^{-s}$ valid for
all $\mathrm{Re}(s) > 1$ and $\alpha \neq 0, -1, -2, \ldots$. -/
theorem hasSum_hurwitzZeta {s α : ℂ} (hs : 1 < s.re) (hα : ∀ n : ℕ, α ≠ -(n : ℂ)) :
    HasSum (fun n : ℕ ↦ 1 / ((n : ℂ) + α) ^ s) (hurwitzZeta s α) := by
  have hs0 : 0 < s.re := zero_lt_one.trans hs
  have hzeta := hasSum_one_div_nat_add_one_cpow hs
  by_cases hpos : 0 < α.re
  · simpa using (hasSum_hurwitzZeta_sub_riemannZeta hs0 hpos).add hzeta
  · classical
    rw [hurwitzZeta_def, ite_eq_right (fun h ↦ hpos h.2), ite_eq_left ⟨hα, hs0⟩]; dsimp only
    set N : ℕ := ⌊max (0 : ℝ) (1 - α.re)⌋₊ + 1
    have hN_re : 0 < (α + (N : ℂ)).re := by
      have h2 : max (0 : ℝ) (1 - α.re) < (N : ℝ) := by
        dsimp [N]; exact_mod_cast Nat.lt_floor_add_one (max (0 : ℝ) (1 - α.re))
      simp; linarith [le_max_right (0 : ℝ) (1 - α.re)]
    have htail_sum := summable_one_div_add_cpow hs hN_re
    rw [htail_sum.tsum_sub hzeta.summable, hzeta.tsum_eq]
    have htail : HasSum (fun n : ℕ ↦ 1 / (((n + N : ℕ) : ℂ) + α) ^ s)
        (∑' n : ℕ, 1 / ((n : ℂ) + (α + (N : ℂ))) ^ s) :=
      htail_sum.hasSum.congr_fun fun n ↦ by push_cast; ring_nf
    exact (hasSum_nat_add_iff' N (f := fun n : ℕ ↦ 1 / ((n : ℂ) + α) ^ s)).mp
      (by convert htail using 1; ring)

/-- Series representation $\zeta(s, \alpha) = \sum_{n=0}^{\infty} (n + \alpha)^{-s}$ for
$\mathrm{Re}(s) > 1$ and $\alpha \neq 0, -1, -2, \ldots$. -/
theorem hurwitzZeta_eq_tsum {s α : ℂ} (hs : 1 < s.re) (hα : ∀ n : ℕ, α ≠ -(n : ℂ)) :
    hurwitzZeta s α = ∑' n : ℕ, 1 / ((n : ℂ) + α) ^ s :=
  (hasSum_hurwitzZeta hs hα).tsum_eq.symm

/-- Bridge to the canonical `PaperLib` Lerch zeta carrier: $\zeta(s, \alpha) =
\Phi(1, s, \alpha)$ for $\mathrm{Re}(s) > 1$ and $\alpha \notin -\mathbb{N}$. -/
theorem hurwitzZeta_eq_hurwitzLerchZeta {s α : ℂ} (hs : 1 < s.re)
    (hα : ∀ n : ℕ, α ≠ -(n : ℂ)) :
    hurwitzZeta s α = hurwitzLerchZeta 1 s α := by
  rw [hurwitzZeta_eq_tsum hs hα,
    hurwitzLerchZeta_of_forall_add_ne_zero 1 s (fun n h ↦ hα n (by linear_combination h))]
  simp [one_pow]

/-- Half-parameter identity $\zeta(s, 1/2) = (2^s - 1)\zeta(s)$ for $\mathrm{Re}(s) > 1$. -/
theorem hurwitzZeta_one_half_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    hurwitzZeta s (1 / 2) = ((2 : ℂ) ^ s - 1) * riemannZeta s := by
  have hhalf := hasSum_hurwitzZeta hs (ne_neg_natCast_of_re_pos (α := (1 / 2 : ℂ)) (by norm_num))
  have hterm : ∀ n : ℕ, 1 / ((n : ℂ) + 1 / 2) ^ s =
      (2 : ℂ) ^ s * (1 / (2 * (n : ℂ) + 1) ^ s) := fun n ↦ by
    have h2 : ((2 : ℂ) * ((n : ℂ) + 1 / 2)) ^ s = (2 : ℂ) ^ s * ((n : ℂ) + 1 / 2) ^ s := by
      rw [show (2 : ℂ) * ((n : ℂ) + 1 / 2) = ((2 : ℝ) : ℂ) * (((n : ℝ) + 1 / 2 : ℝ) : ℂ) by
          push_cast; rfl,
        Complex.mul_cpow_ofReal_nonneg (by positivity) (by positivity), ofReal_ofNat]
      congr 2; push_cast; rfl
    have hne1 : ((n : ℂ) + 1 / 2) ^ s ≠ 0 := cpow_ne_zero_iff.mpr (.inl fun h0 ↦ by
      linarith [show (n : ℝ) + 1 / 2 = 0 by simpa using congrArg Complex.re h0,
        Nat.cast_nonneg (α := ℝ) n])
    rw [show 2 * (n : ℂ) + 1 = (2 : ℂ) * ((n : ℂ) + 1 / 2) by ring, h2]; field_simp [hne1]
  have hzeta := hasSum_one_div_nat_add_one_cpow hs
  have hsplit : ∀ K : ℕ, (∑ m ∈ Finset.range (2 * K), 1 / ((m : ℂ) + 1) ^ s) =
      (∑ n ∈ Finset.range K, 1 / (2 * (n : ℂ) + 1) ^ s) +
        (2 : ℂ) ^ (-s) * ∑ n ∈ Finset.range K, 1 / ((n : ℂ) + 1) ^ s := fun K ↦ by
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih,
        Finset.sum_range_succ, Finset.sum_range_succ, mul_add]
      have heven : 1 / (((2 * K + 1 : ℕ) : ℂ) + 1) ^ s =
          (2 : ℂ) ^ (-s) * (1 / ((K : ℂ) + 1) ^ s) := by
        rw [show (((2 * K + 1 : ℕ) : ℂ) + 1) = ((2 : ℝ) : ℂ) * (((K : ℝ) + 1 : ℝ) : ℂ) by
            push_cast; ring,
          Complex.mul_cpow_ofReal_nonneg (by positivity) (by positivity), cpow_neg, ofReal_ofNat]
        have heq : (((K : ℝ) + 1 : ℝ) : ℂ) = (K : ℂ) + 1 := by push_cast; rfl
        rw [heq]
        field_simp [cpow_ne_zero_iff.mpr (.inl (two_ne_zero (α := ℂ)))]
      rw [show (((2 * K : ℕ) : ℂ) + 1) = 2 * (K : ℂ) + 1 by push_cast; ring, heven]; ring
  have hodd_sum : Summable (fun n : ℕ ↦ 1 / (2 * (n : ℂ) + 1) ^ s) := by
    have hh : (fun n : ℕ ↦ 1 / (2 * (n : ℂ) + 1) ^ s) =
        fun n : ℕ ↦ (2 : ℂ) ^ (-s) * (1 / ((n : ℂ) + 1 / 2) ^ s) := by
      ext n; rw [hterm n, ← mul_assoc, ← cpow_add _ _ two_ne_zero, neg_add_cancel, cpow_zero,
        one_mul]
    exact hh ▸ hhalf.summable.mul_left _
  have hL := hzeta.tendsto_sum_nat.comp
    (tendsto_atTop_mono (fun K ↦ Nat.le_mul_of_pos_left K two_pos) tendsto_id)
  dsimp only [Function.comp_def] at hL; simp_rw [hsplit] at hL
  have hrel := tendsto_nhds_unique hL
    (hodd_sum.hasSum.tendsto_sum_nat.add (hzeta.tendsto_sum_nat.const_mul ((2 : ℂ) ^ (-s))))
  rw [hhalf.tsum_eq.symm]; simp_rw [hterm, tsum_mul_left]
  rw [show (∑' n : ℕ, 1 / (2 * (n : ℂ) + 1) ^ s) = (1 - (2 : ℂ) ^ (-s)) * riemannZeta s by
      linear_combination hrel.symm,
    ← mul_assoc, mul_sub, mul_one, ← cpow_add _ _ two_ne_zero, add_neg_cancel, cpow_zero]

/-- Half-parameter identity $\zeta(s, 1/2) = (2^s - 1)\zeta(s)$ for all $s \neq 1$. -/
theorem hurwitzZeta_one_half_of_ne_one {s : ℂ} (hs : s ≠ 1) :
    hurwitzZeta s (1 / 2) = ((2 : ℂ) ^ s - 1) * riemannZeta s := by
  have hhalf_eq : ∀ z : ℂ, hurwitzZeta z (1 / 2) =
      HurwitzZeta.hurwitzZeta ((1 / 2 : ℝ) : UnitAddCircle) z := fun z ↦ by
    simpa using hurwitzZeta_ofReal_mem_Ioc (a := 1 / 2) ⟨by norm_num, by norm_num⟩ z
  have hL : AnalyticOnNhd ℂ (fun z : ℂ ↦ hurwitzZeta z (1 / 2)) {1}ᶜ := by
    rw [funext hhalf_eq]
    exact DifferentiableOn.analyticOnNhd
      (fun _ hz ↦ (HurwitzZeta.differentiableAt_hurwitzZeta _ hz).differentiableWithinAt)
      isOpen_compl_singleton
  have hR : AnalyticOnNhd ℂ (fun z : ℂ ↦ ((2 : ℂ) ^ z - 1) * riemannZeta z) {1}ᶜ :=
    DifferentiableOn.analyticOnNhd (fun _ hz ↦ (((differentiableAt_id.const_cpow
      (.inl two_ne_zero)).sub (differentiableAt_const 1)).mul
      (differentiableAt_riemannZeta hz)).differentiableWithinAt) isOpen_compl_singleton
  have hev : (fun z : ℂ ↦ hurwitzZeta z (1 / 2)) =ᶠ[𝓝 (2 : ℂ)]
      fun z : ℂ ↦ ((2 : ℂ) ^ z - 1) * riemannZeta z := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
      (by norm_num : (2 : ℂ) ∈ {z : ℂ | 1 < z.re})] with z hz
    exact hurwitzZeta_one_half_of_one_lt_re hz
  exact hL.eqOn_of_preconnected_of_eventuallyEq hR
    (isConnected_compl_singleton_of_one_lt_rank (by simp) (1 : ℂ)).isPreconnected
    (by norm_num : (2 : ℂ) ∈ ({1}ᶜ : Set ℂ)) hev hs

end Papers.arxiv_2104_00957
