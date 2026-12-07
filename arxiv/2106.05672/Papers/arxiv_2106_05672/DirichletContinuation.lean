module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuo Li, "Zeckendorf expansion, Dirichlet
   series and infinite series involving the infinite Fibonacci word", arXiv:2106.05672 (v2),
   https://arxiv.org/abs/2106.05672. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_05672.DirichletSeries
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import TauCeti.Analysis.Contour.Residue.Basic
public import TauCeti.Analysis.Meromorphic.Continuation

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.PSeriesComplex
import TauCeti.Analysis.Contour.Residue.SimplePole
import TauCeti.Analysis.Meromorphic.Order

/-!
# Meromorphic Continuations, Pole Localization, and Residue Formulas

This module constructs the global meromorphic continuations `meroF`, `meroG`, `meroH`, `meroI`,
and `meroJ` on `ℂ` for the golden-ratio Dirichlet series from `arXiv:2106.05672v2`, establishes
the half-plane zeta comparison on `{s | 0 < \mathrm{Re}(s)}`, proves the pole localization
theorems for `meroF` (both on `{s | -2 < \mathrm{Re}(s)}` and across all of `ℂ`), and computes the
residues of `meroF`, `meroG`, `meroH`, `meroI`, and `meroJ` at `s = 1` in Lean with standard
axioms.

## Main declarations

* `Papers.arxiv_2106_05672.meroF`, `Papers.arxiv_2106_05672.meroG`,
  `Papers.arxiv_2106_05672.meroH`, `Papers.arxiv_2106_05672.meroI`,
  `Papers.arxiv_2106_05672.meroJ`: canonical meromorphic normal-form continuations on `ℂ`.
* `Papers.arxiv_2106_05672.riemannZeta_sub_dirichletF_eq_tsum`,
  `Papers.arxiv_2106_05672.analyticOnNhd_meroF_pos_re`,
  `Papers.arxiv_2106_05672.meromorphicOrderAt_meroF_one`,
  `Papers.arxiv_2106_05672.residue_meroF_one`: Proposition 3 continuation and pole at `s = 1`.
* `Papers.arxiv_2106_05672.meromorphicNFOn_meroF`,
  `Papers.arxiv_2106_05672.pole_meroF_dichotomy`,
  `Papers.arxiv_2106_05672.denomF_eq_zero_of_not_analyticAt_meroF_of_neg_two_lt_re`,
  `Papers.arxiv_2106_05672.denomF_eq_zero_of_not_analyticAt_meroF_of_neg_one_le_re`: Theorem 1.
* `Papers.arxiv_2106_05672.meromorphicNFOn_meroG`, `Papers.arxiv_2106_05672.residue_meroG_one`,
  `Papers.arxiv_2106_05672.meromorphicNFOn_meroH`, `Papers.arxiv_2106_05672.residue_meroH_one`,
  `Papers.arxiv_2106_05672.meromorphicNFOn_meroI`, `Papers.arxiv_2106_05672.residue_meroI_one`,
  `Papers.arxiv_2106_05672.meromorphicNFOn_meroJ`, `Papers.arxiv_2106_05672.residue_meroJ_one`:
  Corollary 2.

## Source correspondence

* Section 2, Proposition 3 (`g0_5_.tex`, lines 155–173):
  `riemannZeta_sub_dirichletF_eq_tsum`, `analyticOnNhd_meroF_pos_re`,
  `meromorphicOrderAt_meroF_one`, `residue_meroF_one`.
* Section 4, Theorem 1 (lines 79–81, 331–332): `meromorphicNFOn_meroF`, `meroF_eqOn_dirichletF`,
  `denomF_eq_zero_of_not_analyticAt_meroF_of_neg_one_le_re`,
  `denomF_eq_zero_of_not_analyticAt_meroF_of_neg_two_lt_re`, `pole_meroF_dichotomy`.
* Section 4, Corollary 2 (lines 334–354): `meromorphicNFOn_meroG`, `meromorphicNFOn_meroH`,
  `meromorphicNFOn_meroI`, `meromorphicNFOn_meroJ`, `residue_meroG_one`, `residue_meroH_one`,
  `residue_meroI_one`, `residue_meroJ_one`.

## Formalization Notes

* In Theorem 1 (`arXiv:2106.05672v2`, lines 80, 331–332), the claim that all poles of `F` on `ℂ`
  lie in `{s | 1 - 2 β^{-s} + β^{-3s} = 0}` holds on `{s | -2 < \mathrm{Re}(s)}` (and in
  particular on `{s | -1 ≤ \mathrm{Re}(s)}`), whereas across all of `ℂ` the recursive shifts
  `F(s + m)` in the functional equation can introduce poles shifted by negative integers from the
  roots of `1 - 2 β^{-s} + β^{-3s} = 0`. Both the sharp unshifted localization on
  `{s | -2 < \mathrm{Re}(s)}` and the shifted dichotomy on `ℂ` are proved here.
-/

public section

namespace Papers.arxiv_2106_05672

open scoped Topology Real
open Complex Filter Set

/-! ### 1. Analytic continuation of `ζ(s) - F(s)` to `{s | 0 < \mathrm{Re}(s)}` (Proposition 3) -/

private noncomputable def prop3Term (m : ℕ) (s : ℂ) : ℂ :=
  Ring.choose (-s) (m + 1) *
    ∑' n : ℕ, (-deltaPrime (n + 1) : ℂ) ^ (m + 1) / (delta (n + 1) : ℂ) ^ (s + (m + 1 : ℕ))

private noncomputable def prop3Phi (s : ℂ) : ℂ := ∑' m : ℕ, prop3Term m s

private lemma norm_prop3Inner_term_le (m n : ℕ) {σ₀ : ℝ} {w : ℂ} (hw : σ₀ ≤ w.re) :
    ‖(-deltaPrime (n + 1) : ℂ) ^ (m + 1) / (delta (n + 1) : ℂ) ^ (w + (m + 1 : ℕ))‖ ≤
      (1 / (beta * √5)) ^ (m + 1) * delta (n + 1) ^ (-(σ₀ + 1)) := by
  rw [norm_div, norm_pow, norm_neg, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_cpow_eq_rpow_re_of_pos (delta_succ_pos n), div_eq_mul_inv,
    ← Real.rpow_neg (delta_succ_pos n).le]
  have hdp := pow_le_pow_left₀ (abs_nonneg _) (abs_deltaPrime_lt (Nat.succ_pos n)).le (m + 1)
  have hre : σ₀ + 1 ≤ (w + (m + 1 : ℕ)).re := by
    simp only [Complex.add_re, Complex.natCast_re, Nat.cast_add, Nat.cast_one, Complex.one_re]
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith
  have hpow : delta (n + 1) ^ (-(w + (m + 1 : ℕ)).re) ≤ delta (n + 1) ^ (-(σ₀ + 1)) := by
    rw [Real.rpow_neg (delta_succ_pos n).le, Real.rpow_neg (delta_succ_pos n).le]
    exact inv_anti₀ (Real.rpow_pos_of_pos (delta_succ_pos n) _)
      (Real.rpow_le_rpow_of_exponent_le (one_lt_delta_succ n).le hre)
  exact mul_le_mul hdp hpow (Real.rpow_pos_of_pos (delta_succ_pos n) _).le
    (pow_nonneg inv_beta_mul_sqrt_five_pos.le _)

private lemma prop3Inner_differentiableOn (m : ℕ) {σ₀ : ℝ} (hσ₀ : 0 < σ₀) :
    DifferentiableOn ℂ
      (fun s : ℂ ↦ ∑' n : ℕ, (-deltaPrime (n + 1) : ℂ) ^ (m + 1) /
        (delta (n + 1) : ℂ) ^ (s + (m + 1 : ℕ)))
      {s : ℂ | σ₀ < s.re} := by
  refine Complex.differentiableOn_tsum_of_summable_norm
    ((summable_delta_rpow_neg (by linarith : 1 < σ₀ + 1)).mul_left ((1 / (beta * √5)) ^ (m + 1)))
    (fun n ↦ ?_) (isOpen_lt continuous_const Complex.continuous_re)
    (fun n w hw ↦ norm_prop3Inner_term_le m n (by exact hw.le))
  refine Differentiable.differentiableOn ((differentiable_const _).mul ?_)
  have hd : Differentiable ℂ
      (fun s : ℂ ↦ (delta (n + 1) : ℂ) ^ (-(s + (m + 1 : ℕ)))) :=
    (differentiable_id.add (differentiable_const ((m + 1 : ℕ) : ℂ))).neg.const_cpow
      (.inl (Complex.ofReal_ne_zero.mpr (delta_succ_pos n).ne'))
  have hd_eq : (fun s : ℂ ↦ ((delta (n + 1) : ℂ) ^ (s + (m + 1 : ℕ)))⁻¹) =
      (fun s : ℂ ↦ (delta (n + 1) : ℂ) ^ (-(s + (m + 1 : ℕ)))) := by
    ext s; rw [Complex.cpow_neg]
  rw [hd_eq]; exact hd

private lemma analyticOnNhd_prop3Phi : AnalyticOnNhd ℂ prop3Phi {s : ℂ | 0 < s.re} := by
  refine DifferentiableOn.analyticOnNhd (fun s hs ↦ ?_)
    (isOpen_lt continuous_const Complex.continuous_re)
  have hs' : 0 < s.re := hs
  let σ₀ : ℝ := s.re / 2
  have hσ₀ : 0 < σ₀ := by dsimp [σ₀]; linarith
  have hσ₁ : 1 < σ₀ + 1 := by dsimp [σ₀]; linarith
  let U : Set ℂ := {w : ℂ | σ₀ < w.re} ∩ Metric.ball 0 (‖s‖ + 1)
  have hU : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter Metric.isOpen_ball
  have hsU : s ∈ U :=
    ⟨by dsimp [σ₀]; linarith, by simp only [Metric.mem_ball, dist_zero_right]; linarith⟩
  let r₀ : ℝ := 1 / (beta * √5)
  let M_d : ℝ := ∑' n : ℕ, delta (n + 1) ^ (-(σ₀ + 1))
  have hM_d_nn : 0 ≤ M_d := tsum_nonneg fun n ↦ (Real.rpow_pos_of_pos (delta_succ_pos n) _).le
  obtain ⟨q, ⟨hq0, hq1⟩, C, _, hC⟩ :=
    exists_geom_bound_choose_neg inv_beta_mul_sqrt_five_pos inv_beta_mul_sqrt_five_lt_one (‖s‖ + 1)
  have hu : Summable (fun m : ℕ ↦ (C * M_d) * q ^ (m + 1)) :=
    ((summable_geometric_of_lt_one hq0.le hq1).comp_injective Nat.succ_injective).mul_left (C * M_d)
  have hdiff : DifferentiableOn ℂ prop3Phi U := by
    refine Complex.differentiableOn_tsum_of_summable_norm hu (fun m ↦ ?_) hU (fun m w hw ↦ ?_)
    · exact ((analyticOnNhd_choose_neg (m + 1)).differentiableOn.mono (subset_univ U)).mul
        ((prop3Inner_differentiableOn m hσ₀).mono inter_subset_left)
    · have hw_norm : ‖w‖ ≤ ‖s‖ + 1 := by
        simpa only [dist_zero_right] using (Metric.mem_ball.mp hw.2).le
      have hinner_le : ‖∑' n : ℕ, (-deltaPrime (n + 1) : ℂ) ^ (m + 1) /
          (delta (n + 1) : ℂ) ^ (w + (m + 1 : ℕ))‖ ≤ r₀ ^ (m + 1) * M_d := by
        rw [← tsum_mul_left]
        exact tsum_of_norm_bounded ((summable_delta_rpow_neg hσ₁).mul_left (r₀ ^ (m + 1))).hasSum
          fun n ↦ norm_prop3Inner_term_le m n (le_of_lt hw.1)
      rw [prop3Term, norm_mul]
      calc ‖Ring.choose (-w) (m + 1)‖ * ‖∑' n : ℕ, _‖
          ≤ ‖Ring.choose (-w) (m + 1)‖ * (r₀ ^ (m + 1) * M_d) := by gcongr
        _ = (‖Ring.choose (-w) (m + 1)‖ * r₀ ^ (m + 1)) * M_d := by ring
        _ ≤ (C * q ^ (m + 1)) * M_d :=
            mul_le_mul_of_nonneg_right (hC w hw_norm (m + 1)) hM_d_nn
        _ = (C * M_d) * q ^ (m + 1) := by ring
  exact (hdiff.differentiableAt (hU.mem_nhds hsU)).differentiableWithinAt

/-- Formula for `ζ(s) - F(s)` on `{s | 1 < \mathrm{Re}(s)}`. -/
theorem riemannZeta_sub_dirichletF_eq_tsum {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s - dirichletF s =
      ∑' m : ℕ, Ring.choose (-s) (m + 1) *
        ∑' n : ℕ, (-deltaPrime (n + 1) : ℂ) ^ (m + 1) /
          (delta (n + 1) : ℂ) ^ (s + (m + 1 : ℕ)) := by
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs, dirichletF_def]
  have hzeta_sum : Summable (fun n : ℕ ↦ 1 / ((n : ℂ) + 1) ^ s) := by
    have h1 := (summable_nat_add_iff 1 (f := fun n : ℕ ↦ 1 / (n : ℂ) ^ s)).mpr
      (Complex.summable_one_div_nat_cpow.mpr hs)
    simpa [Nat.cast_add, Nat.cast_one] using h1
  rw [← hzeta_sum.tsum_sub (summable_dirichletF hs)]
  let F : ℕ → ℕ → ℂ := fun n m ↦
    Ring.choose (-s) (m + 1) * ((-deltaPrime (n + 1) : ℂ) ^ (m + 1) /
      (delta (n + 1) : ℂ) ^ (s + (m + 1 : ℕ)))
  let r₀ : ℝ := 1 / (beta * √5)
  have hF_summable : Summable (Function.uncurry F) := by
    have hm_sum : Summable (fun m : ℕ ↦ ‖Ring.choose (-s) (m + 1)‖ * r₀ ^ (m + 1)) :=
      (summable_choose_neg_mul_pow s inv_beta_mul_sqrt_five_pos
        inv_beta_mul_sqrt_five_lt_one).comp_injective Nat.succ_injective
    refine .of_norm_bounded ((summable_delta_rpow_neg hs).mul_of_nonneg hm_sum
      (fun n ↦ (Real.rpow_pos_of_pos (delta_succ_pos n) _).le)
      (fun _ ↦ by positivity)) fun p ↦ ?_
    dsimp [Function.uncurry, F]
    rw [norm_mul, norm_div, norm_pow, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_cpow_eq_rpow_re_of_pos (delta_succ_pos p.1), div_eq_mul_inv,
      ← Real.rpow_neg (delta_succ_pos p.1).le]
    have hdp := pow_le_pow_left₀ (abs_nonneg _)
      (abs_deltaPrime_lt (Nat.succ_pos p.1)).le (p.2 + 1)
    have hre : s.re ≤ (s + (p.2 + 1 : ℕ)).re := by
      simp only [Complex.add_re, Complex.natCast_re]; linarith
    have hpow : delta (p.1 + 1) ^ (-(s + (p.2 + 1 : ℕ)).re) ≤ delta (p.1 + 1) ^ (-s.re) := by
      rw [Real.rpow_neg (delta_succ_pos p.1).le, Real.rpow_neg (delta_succ_pos p.1).le]
      exact inv_anti₀ (Real.rpow_pos_of_pos (delta_succ_pos p.1) _)
        (Real.rpow_le_rpow_of_exponent_le (one_lt_delta_succ p.1).le hre)
    have hnn : 0 ≤ delta (p.1 + 1) ^ (-(s + (p.2 + 1 : ℕ)).re) :=
      (Real.rpow_pos_of_pos (delta_succ_pos p.1) _).le
    calc ‖Ring.choose (-s) (p.2 + 1)‖ * (|deltaPrime (p.1 + 1)| ^ (p.2 + 1) *
          delta (p.1 + 1) ^ (-(s + (p.2 + 1 : ℕ)).re))
        ≤ ‖Ring.choose (-s) (p.2 + 1)‖ * (r₀ ^ (p.2 + 1) * delta (p.1 + 1) ^ (-s.re)) := by
          gcongr
      _ = delta (p.1 + 1) ^ (-s.re) * (‖Ring.choose (-s) (p.2 + 1)‖ * r₀ ^ (p.2 + 1)) := by ring
  have hterm : ∀ n : ℕ, 1 / ((n : ℂ) + 1) ^ s - 1 / (delta (n + 1) : ℂ) ^ s = ∑' m : ℕ, F n m := by
    intro n
    let u : ℝ := -deltaPrime (n + 1) / delta (n + 1)
    have hu_lt : |u| < 1 := by
      rw [abs_div, abs_neg, abs_of_pos (delta_succ_pos n)]
      exact (div_lt_one (delta_succ_pos n)).mpr
        ((abs_deltaPrime_lt (Nat.succ_pos n)).trans inv_beta_mul_sqrt_five_lt_one |>.trans
          (one_lt_delta_succ n))
    have hu_pos : 0 < 1 + u := by linarith [(abs_lt.mp hu_lt).1]
    have hnat : ((n + 1 : ℕ) : ℝ) = delta (n + 1) * (1 + u) := by
      have hb := delta_sub_deltaPrime (n + 1); push_cast at hb
      have hd0 : delta (n + 1) ≠ 0 := (delta_succ_pos n).ne'
      dsimp [u]; field_simp; push_cast; linarith
    have hpow_nat : 1 / ((n : ℂ) + 1) ^ s =
        1 / (delta (n + 1) : ℂ) ^ s * (1 + (u : ℂ)) ^ (-s) := by
      rw [show (n : ℂ) + 1 = (((n + 1 : ℕ) : ℝ) : ℂ) by push_cast; ring, hnat,
        Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (delta_succ_pos n).le hu_pos.le,
        one_div, mul_inv, one_div, ← Complex.cpow_neg, Complex.ofReal_add, Complex.ofReal_one,
        ← Complex.cpow_neg]
    rw [hpow_nat, ← mul_sub_one, one_add_ofReal_cpow_neg_sub_one_eq_tsum s hu_lt, ← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    have hd0 : (delta (n + 1) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (delta_succ_pos n).ne'
    have hpow_add : (delta (n + 1) : ℂ) ^ (s + (m + 1 : ℕ)) =
        (delta (n + 1) : ℂ) ^ s * (delta (n + 1) : ℂ) ^ (m + 1) := by
      rw [Complex.cpow_add _ _ hd0, Complex.cpow_natCast]
    have hu_cast : (u : ℂ) = (-deltaPrime (n + 1) : ℂ) / (delta (n + 1) : ℂ) := by
      dsimp [u]; push_cast; rfl
    dsimp [F]; rw [hu_cast, div_pow, hpow_add]; ring
  simp_rw [hterm]
  rw [← hF_summable.tsum_comm]
  refine tsum_congr fun m ↦ ?_
  dsimp [Function.uncurry, F]; rw [tsum_mul_left]

private lemma eqOn_riemannZeta_sub_prop3Phi_dirichletF :
    EqOn (fun s : ℂ ↦ riemannZeta s - prop3Phi s) dirichletF {s : ℂ | 1 < s.re} := fun _ hs ↦ by
  dsimp [prop3Phi, prop3Term]
  rw [← riemannZeta_sub_dirichletF_eq_tsum hs]
  ring

private lemma analyticOnNhd_riemannZeta_sub_prop3Phi :
    AnalyticOnNhd ℂ (fun s : ℂ ↦ riemannZeta s - prop3Phi s) ({s : ℂ | 0 < s.re} \ {1}) := by
  refine (analyticOn_riemannZeta.mono fun _ hz ↦ ?_).sub (analyticOnNhd_prop3Phi.mono fun _ hz ↦ ?_)
  · exact hz.2
  · exact hz.1

private lemma meromorphicOn_riemannZeta_sub_prop3Phi :
    MeromorphicOn (fun s : ℂ ↦ riemannZeta s - prop3Phi s) {s : ℂ | 0 < s.re} := by
  intro s hs
  by_cases hs1 : s = 1
  · subst hs1
    have hdiff : ∀ᶠ z in 𝓝[≠] (1 : ℂ),
        DifferentiableAt ℂ (fun w ↦ riemannZeta w - prop3Phi w) z := by
      filter_upwards [self_mem_nhdsWithin,
        eventually_nhdsWithin_of_eventually_nhds
          ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs)] with z hz hre
      exact (analyticOnNhd_riemannZeta_sub_prop3Phi z ⟨hre, hz⟩).differentiableAt
    have hlim : Tendsto (fun z : ℂ ↦ (z - 1) * (riemannZeta z - prop3Phi z)) (𝓝[≠] 1) (𝓝 1) := by
      have h2 : Tendsto (fun z : ℂ ↦ (z - 1) * prop3Phi z) (𝓝[≠] 1) (𝓝 0) := by
        have hcont : ContinuousAt prop3Phi 1 := (analyticOnNhd_prop3Phi 1 (by simp)).continuousAt
        have hc : ContinuousAt (fun z : ℂ ↦ (z - 1) * prop3Phi z) 1 :=
          (continuousAt_id.sub continuousAt_const).mul hcont
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      simpa [mul_sub] using riemannZeta_residue_one.sub h2
    exact TauCeti.Contour.meromorphicAt_of_tendsto_sub_mul hdiff hlim
  · exact (analyticOnNhd_riemannZeta_sub_prop3Phi s ⟨hs, hs1⟩).meromorphicAt

/-! ### 2. Global meromorphic continuations `meroF/G/H/I/J`, pole localization, and residues -/

/-- Canonical global meromorphic continuation of `dirichletF` from `{s | 1 < \mathrm{Re}(s)}`. -/
noncomputable def meroF : ℂ → ℂ := TauCeti.meromorphicContinuation 1 dirichletF

/-- Canonical global meromorphic continuation of `dirichletG` from `{s | 1 < \mathrm{Re}(s)}`. -/
noncomputable def meroG : ℂ → ℂ := TauCeti.meromorphicContinuation 1 dirichletG

/-- Canonical global meromorphic continuation of `dirichletH` from `{s | 1 < \mathrm{Re}(s)}`. -/
noncomputable def meroH : ℂ → ℂ := TauCeti.meromorphicContinuation 1 dirichletH

/-- Canonical global meromorphic continuation of `dirichletI` from `{s | 1 < \mathrm{Re}(s)}`. -/
noncomputable def meroI : ℂ → ℂ := TauCeti.meromorphicContinuation 1 dirichletI

/-- Canonical global meromorphic continuation of `dirichletJ` from `{s | 1 < \mathrm{Re}(s)}`. -/
noncomputable def meroJ : ℂ → ℂ := TauCeti.meromorphicContinuation 1 dirichletJ

/-- Analytic tail of the shifted functional equation for `F` at depth `N`. -/
@[expose] noncomputable def tailShiftF (N : ℕ) (s : ℂ) : ℂ :=
  ∑' k : ℕ, ((beta / √5 : ℝ) : ℂ) ^ (N + k + 1) * Ring.choose (-s) (N + k + 1) *
    dirichletF (s + (N + k + 1 : ℕ))

/-- Explicit unfolding of `tailShiftF`. -/
theorem tailShiftF_apply (N : ℕ) (s : ℂ) :
    tailShiftF N s =
      ∑' k : ℕ, ((beta / √5 : ℝ) : ℂ) ^ (N + k + 1) * Ring.choose (-s) (N + k + 1) *
        dirichletF (s + (N + k + 1 : ℕ)) := rfl

private lemma analyticAt_coeffShift (s : ℂ) :
    AnalyticAt ℂ (fun w : ℂ ↦ (beta : ℂ) ^ (-w) - (beta : ℂ) ^ (-3 * w)) s := by
  have h1 : Differentiable ℂ (fun w : ℂ ↦ (beta : ℂ) ^ (-w)) :=
    differentiable_id.neg.const_cpow (.inl (Complex.ofReal_ne_zero.mpr beta_ne_zero))
  exact (DifferentiableOn.analyticOnNhd
    (h1.sub (differentiable_beta_cpow_neg_mul (-3))).differentiableOn isOpen_univ) s (mem_univ s)

private lemma analyticAt_constShift (s : ℂ) :
    AnalyticAt ℂ (fun w : ℂ ↦ (1 - (beta : ℂ) ^ (-2 * w)) * (delta 1 : ℂ) ^ (-w)) s := by
  have hd : Differentiable ℂ (fun w : ℂ ↦ (delta 1 : ℂ) ^ (-w)) :=
    differentiable_neg.const_cpow (.inl (Complex.ofReal_ne_zero.mpr (delta_succ_pos 0).ne'))
  exact (DifferentiableOn.analyticOnNhd
    (((differentiable_const 1).sub (differentiable_beta_cpow_neg_mul (-2))).mul hd).differentiableOn
    isOpen_univ) s (mem_univ s)

private lemma summable_shiftF_terms {s : ℂ} (hs : 1 < s.re + 1) :
    Summable (fun m : ℕ ↦ ((beta / √5 : ℝ) : ℂ) ^ (m + 1) * Ring.choose (-s) (m + 1) *
      dirichletF (s + (m + 1 : ℕ))) := by
  let σ₀ : ℝ := (1 + (s.re + 1)) / 2
  have hσ₀ : 1 < σ₀ := by dsimp [σ₀]; linarith
  let M_d : ℝ := ∑' n : ℕ, delta (n + 1) ^ (-σ₀)
  refine .of_norm_bounded ((summable_choose_neg_mul_pow s beta_div_sqrt_five_pos
    beta_div_sqrt_five_lt_one).comp_injective Nat.succ_injective |>.mul_left M_d) fun m ↦ ?_
  have hre : σ₀ ≤ (s + (m + 1 : ℕ)).re := by
    simp only [Complex.add_re, Complex.natCast_re, Nat.cast_add, Nat.cast_one]
    have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    dsimp [σ₀]; linarith
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos beta_div_sqrt_five_pos]
  calc (beta / √5) ^ (m + 1) * ‖Ring.choose (-s) (m + 1)‖ * ‖dirichletF (s + (m + 1 : ℕ))‖
      ≤ (beta / √5) ^ (m + 1) * ‖Ring.choose (-s) (m + 1)‖ * M_d := by
        gcongr; exact norm_dirichletF_le_of_re_ge hσ₀ hre
    _ = M_d * (‖Ring.choose (-s) (m + 1)‖ * (beta / √5) ^ (m + 1)) := by ring

/-- `tailShiftF N` is analytic on `{s | -(N : ℝ) < \mathrm{Re}(s)}`. -/
theorem analyticOnNhd_tailShiftF (N : ℕ) :
    AnalyticOnNhd ℂ (tailShiftF N) {s : ℂ | -(N : ℝ) < s.re} := by
  refine DifferentiableOn.analyticOnNhd (fun s hs ↦ ?_)
    (isOpen_lt continuous_const Complex.continuous_re)
  have hs' : -(N : ℝ) < s.re := hs
  let ε : ℝ := (s.re + N) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  let σ₀ : ℝ := 1 + ε
  have hσ₀ : 1 < σ₀ := by dsimp [σ₀]; linarith
  let U : Set ℂ := {w : ℂ | -(N : ℝ) + ε < w.re} ∩ Metric.ball 0 (‖s‖ + 1)
  have hU : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter Metric.isOpen_ball
  have hsU : s ∈ U :=
    ⟨by dsimp [ε]; linarith, by simp only [Metric.mem_ball, dist_zero_right]; linarith⟩
  let M_d : ℝ := ∑' n : ℕ, delta (n + 1) ^ (-σ₀)
  have hM_d_nn : 0 ≤ M_d := tsum_nonneg fun n ↦ (Real.rpow_pos_of_pos (delta_succ_pos n) _).le
  obtain ⟨q, ⟨hq0, hq1⟩, C, _, hC⟩ :=
    exists_geom_bound_choose_neg beta_div_sqrt_five_pos beta_div_sqrt_five_lt_one (‖s‖ + 1)
  have hu : Summable (fun k : ℕ ↦ (C * M_d) * q ^ (N + k + 1)) :=
    ((summable_geometric_of_lt_one hq0.le hq1).comp_injective
      (fun a b h ↦ by dsimp at h; omega : Function.Injective (fun k ↦ N + k + 1))).mul_left
      (C * M_d)
  have hdiff : DifferentiableOn ℂ (tailShiftF N) U := by
    refine Complex.differentiableOn_tsum_of_summable_norm hu (fun k ↦ ?_) hU (fun k w hw ↦ ?_)
    · have hc : DifferentiableOn ℂ (fun w : ℂ ↦ ((beta / √5 : ℝ) : ℂ) ^ (N + k + 1) *
          Ring.choose (-w) (N + k + 1)) U :=
        DifferentiableOn.const_mul
          ((analyticOnNhd_choose_neg (N + k + 1)).differentiableOn.mono (subset_univ U)) _
      have hf : DifferentiableOn ℂ (fun w : ℂ ↦ dirichletF (w + (N + k + 1 : ℕ))) U := fun w hw ↦ by
        have hre : 1 < (w + (N + k + 1 : ℕ)).re := by
          simp only [Complex.add_re, Complex.natCast_re, Nat.cast_add, Nat.cast_one, Complex.one_re]
          have h1 : -(N : ℝ) + ε < w.re := hw.1
          have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          linarith
        exact ((analyticOnNhd_dirichletF _ hre).comp (f := fun z : ℂ ↦ z + (N + k + 1 : ℕ))
          (analyticAt_id.add analyticAt_const)).differentiableAt.differentiableWithinAt
      exact hc.mul hf
    · have hw_norm : ‖w‖ ≤ ‖s‖ + 1 := by
        simpa only [dist_zero_right] using (Metric.mem_ball.mp hw.2).le
      have hre : σ₀ ≤ (w + (N + k + 1 : ℕ)).re := by
        simp only [Complex.add_re, Complex.natCast_re, Nat.cast_add, Nat.cast_one, Complex.one_re]
        have h1 : -(N : ℝ) + ε < w.re := hw.1
        have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        dsimp [σ₀]; linarith
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos beta_div_sqrt_five_pos]
      calc (beta / √5) ^ (N + k + 1) * ‖Ring.choose (-w) (N + k + 1)‖ *
            ‖dirichletF (w + (N + k + 1 : ℕ))‖
          ≤ (beta / √5) ^ (N + k + 1) * ‖Ring.choose (-w) (N + k + 1)‖ * M_d := by
            gcongr; exact norm_dirichletF_le_of_re_ge hσ₀ hre
        _ = (‖Ring.choose (-w) (N + k + 1)‖ * (beta / √5) ^ (N + k + 1)) * M_d := by ring
        _ ≤ (C * q ^ (N + k + 1)) * M_d :=
            mul_le_mul_of_nonneg_right (hC w hw_norm (N + k + 1)) hM_d_nn
        _ = (C * M_d) * q ^ (N + k + 1) := by ring
  exact (hdiff.differentiableAt (hU.mem_nhds hsU)).differentiableWithinAt

private lemma exists_global_meromorphicNFOn_of_halfPlane {f : ℂ → ℂ} {σ₀ : ℝ}
    (hσ₀ : 0 ≤ σ₀) (hf_an : AnalyticOnNhd ℂ f {s : ℂ | σ₀ < s.re})
    (hstep : ∀ N : ℕ, ∃ g : ℂ → ℂ, MeromorphicOn g {s : ℂ | -(N : ℝ) < s.re} ∧
      EqOn g f {s : ℂ | σ₀ < s.re}) :
    ∃ g : ℂ → ℂ, MeromorphicNFOn g univ ∧ EqOn g f {s : ℂ | σ₀ < s.re} := by
  choose fN hfN_mero hfN_eq using hstep
  let gN (N : ℕ) : ℂ → ℂ := toMeromorphicNFOn (fN N) {s : ℂ | -(N : ℝ) < s.re}
  have hgN_nf (N : ℕ) : MeromorphicNFOn (gN N) {s : ℂ | -(N : ℝ) < s.re} :=
    meromorphicNFOn_toMeromorphicNFOn _ _
  have hgN_dir (N : ℕ) : EqOn (gN N) f {s : ℂ | σ₀ < s.re} := fun s hs ↦ by
    have hmem : s ∈ {w : ℂ | -(N : ℝ) < w.re} := by
      simp only [Set.mem_ofPred_eq]
      linarith [show (0 : ℝ) ≤ N by positivity, show σ₀ < s.re from hs]
    have hf_nhds : fN N =ᶠ[𝓝 s] f := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs] with w hw
      exact hfN_eq N hw
    have ha : AnalyticAt ℂ (fN N) s := (hf_an s hs).congr hf_nhds.symm
    dsimp only [gN]
    rw [toMeromorphicNFOn_eq_toMeromorphicNFAt (hfN_mero N) hmem,
      toMeromorphicNFAt_eq_self.mpr ha.meromorphicNFAt]
    exact hfN_eq N hs
  let p₀ : ℂ := ((σ₀ + 1 : ℝ) : ℂ)
  have hp₀_re : σ₀ < p₀.re := by simp [p₀]
  have hgN_compat : ∀ {N M : ℕ}, N ≤ M → EqOn (gN N) (gN M) {s : ℂ | -(N : ℝ) < s.re} := by
    intro N M hNM
    have hsub : {s : ℂ | -(N : ℝ) < s.re} ⊆ {s : ℂ | -(M : ℝ) < s.re} := fun s hs ↦ by
      simp only [Set.mem_ofPred_eq] at hs ⊢; linarith [show (N : ℝ) ≤ M from Nat.cast_le.mpr hNM]
    have hconv : Convex ℝ {s : ℂ | -(N : ℝ) < s.re} := by
      refine convex_iff_forall_pos.mpr fun x hx y hy a b ha hb _ ↦ ?_
      simp only [Set.mem_ofPred_eq, Complex.add_re, Complex.real_smul, Complex.ofReal_re,
        mul_re, Complex.ofReal_im, zero_mul, sub_zero] at hx hy ⊢; nlinarith
    have hp₀_mem : p₀ ∈ {s : ℂ | -(N : ℝ) < s.re} := by
      simp only [Set.mem_ofPred_eq]; linarith [show (0 : ℝ) ≤ N by positivity, hp₀_re]
    have hev : gN N =ᶠ[𝓝[≠] p₀] gN M := by
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds
        ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hp₀_re)] with w hw
      rw [hgN_dir N hw, hgN_dir M hw]
    exact (hgN_nf N).eqOn_of_isPreconnected (fun z hz ↦ hgN_nf M (hsub hz))
      hconv.isPreconnected hp₀_mem hev
  let g : ℂ → ℂ := fun s ↦ gN (Nat.ceil (max 0 (1 - s.re))) s
  refine ⟨g, fun z _ ↦ ?_, fun s hs ↦ hgN_dir _ hs⟩
  let M : ℕ := Nat.ceil (max 0 (2 - z.re))
  have hev : g =ᶠ[𝓝 z] gN M := by
    filter_upwards [Metric.ball_mem_nhds z one_pos] with w hw
    have hw_re : |w.re - z.re| < 1 := by
      calc |w.re - z.re| = |(w - z).re| := by simp
        _ ≤ ‖w - z‖ := Complex.abs_re_le_norm _
        _ < 1 := by simpa only [dist_eq_norm] using Metric.mem_ball.mp hw
    have hw_gt : -(M : ℝ) < w.re := by
      have h1 : 2 - z.re ≤ (M : ℝ) := (le_max_right 0 _).trans (Nat.le_ceil _)
      linarith [(abs_lt.mp hw_re).1]
    have hw_gt' : -(Nat.ceil (max 0 (1 - w.re)) : ℝ) < w.re := by
      have h1 : 1 - w.re ≤ (Nat.ceil (max 0 (1 - w.re)) : ℝ) :=
        (le_max_right 0 _).trans (Nat.le_ceil _)
      linarith
    dsimp [g]
    have h1 := hgN_compat (le_max_right M (Nat.ceil (max 0 (1 - w.re)))) hw_gt'
    have h2 := hgN_compat (le_max_left M (Nat.ceil (max 0 (1 - w.re)))) hw_gt
    exact h1.trans h2.symm
  have hzM : z ∈ {s : ℂ | -(M : ℝ) < s.re} := by
    have h1 : 2 - z.re ≤ (M : ℝ) := (le_max_right 0 _).trans (Nat.le_ceil _)
    simp only [Set.mem_ofPred_eq]; linarith
  exact (meromorphicNFAt_congr hev).mpr (hgN_nf M hzM)

private lemma exists_meromorphicOn_halfPlane_F (N : ℕ) :
    ∃ f : ℂ → ℂ, MeromorphicOn f {s : ℂ | -(N : ℝ) < s.re} ∧
      EqOn f dirichletF {s : ℂ | 1 < s.re} := by
  induction N with
  | zero =>
    exact ⟨fun s ↦ riemannZeta s - prop3Phi s,
      by simpa using meromorphicOn_riemannZeta_sub_prop3Phi,
      eqOn_riemannZeta_sub_prop3Phi_dirichletF⟩
  | succ N ih =>
    rcases ih with ⟨fN, hfN_mero, hfN_eq⟩
    let fNext : ℂ → ℂ := fun s ↦
      (((beta : ℂ) ^ (-s) - (beta : ℂ) ^ (-3 * s)) *
        ((∑ m ∈ Finset.range (N + 1), ((beta / √5 : ℝ) : ℂ) ^ (m + 1) *
          Ring.choose (-s) (m + 1) * fN (s + (m + 1 : ℕ))) + tailShiftF (N + 1) s) +
       (1 - (beta : ℂ) ^ (-2 * s)) * (delta 1 : ℂ) ^ (-s)) / denomF s
    refine ⟨fNext, ?_, fun s hs ↦ ?_⟩
    · have hsum_mero : MeromorphicOn
          (fun s : ℂ ↦ ∑ m ∈ Finset.range (N + 1), ((beta / √5 : ℝ) : ℂ) ^ (m + 1) *
            Ring.choose (-s) (m + 1) * fN (s + (m + 1 : ℕ)))
          {s : ℂ | -((N + 1 : ℕ) : ℝ) < s.re} := by
        refine MeromorphicOn.fun_sum fun m _ ↦ ?_
        have hcomp : MeromorphicOn (fun s : ℂ ↦ fN (s + (m + 1 : ℕ)))
            {s : ℂ | -((N + 1 : ℕ) : ℝ) < s.re} :=
          hfN_mero.comp_analyticOnNhd
            (fun _ _ ↦ analyticAt_id.add analyticAt_const)
            fun s hs ↦ by
              simp only [Set.mem_ofPred_eq, Complex.add_re, Complex.natCast_re,
                Nat.cast_add, Nat.cast_one, Complex.one_re] at hs ⊢
              have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
              linarith
        exact (MeromorphicOn.mul (fun _ _ ↦ analyticAt_const.meromorphicAt)
          ((analyticOnNhd_choose_neg (m + 1)).meromorphicOn.mono_set (subset_univ _))).mul hcomp
      have hnum := ((MeromorphicOn.mul (fun w _ ↦ (analyticAt_coeffShift w).meromorphicAt)
        (hsum_mero.add (analyticOnNhd_tailShiftF (N + 1)).meromorphicOn))).add
        (fun w _ ↦ (analyticAt_constShift w).meromorphicAt)
      have hdiv := hnum.div (analyticOnNhd_denomF.meromorphicOn.mono_set (subset_univ _))
      dsimp only [fNext]
      exact hdiv
    · have hs' : 1 < s.re := hs
      have hne : denomF s ≠ 0 := denomF_ne_zero_of_one_lt_re hs'
      have hsplit : (∑ m ∈ Finset.range (N + 1), ((beta / √5 : ℝ) : ℂ) ^ (m + 1) *
          Ring.choose (-s) (m + 1) * fN (s + (m + 1 : ℕ))) + tailShiftF (N + 1) s =
          ∑' m : ℕ, ((beta / √5 : ℝ) : ℂ) ^ (m + 1) * Ring.choose (-s) (m + 1) *
            dirichletF (s + (m + 1 : ℕ)) := by
        have hsum_eq : ∑ m ∈ Finset.range (N + 1), ((beta / √5 : ℝ) : ℂ) ^ (m + 1) *
            Ring.choose (-s) (m + 1) * fN (s + (m + 1 : ℕ)) =
            ∑ m ∈ Finset.range (N + 1), ((beta / √5 : ℝ) : ℂ) ^ (m + 1) *
              Ring.choose (-s) (m + 1) * dirichletF (s + (m + 1 : ℕ)) := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          have hre : 1 < (s + (m + 1 : ℕ)).re := by
            simp only [Complex.add_re, Complex.natCast_re, Nat.cast_add, Nat.cast_one,
              Complex.one_re]
            have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
            linarith
          rw [hfN_eq hre]
        rw [hsum_eq, tailShiftF]
        have hts :=
          (summable_shiftF_terms (by linarith : 1 < s.re + 1)).sum_add_tsum_nat_add (N + 1)
        refine Eq.trans ?_ hts
        congr 1; refine tsum_congr fun k ↦ ?_
        have hk : N + 1 + k + 1 = k + (N + 1) + 1 := by omega
        simp only [hk]
      dsimp [fNext]
      rw [hsplit, ← denomF_mul_dirichletF_eq hs', mul_div_cancel_left₀ _ hne]

/-- `meroF` is meromorphic in normal form on all of `ℂ`. -/
theorem meromorphicNFOn_meroF : MeromorphicNFOn meroF univ :=
  TauCeti.meromorphicNFOn_meromorphicContinuation 1 dirichletF

/-- `meroF` agrees with `dirichletF` on `{s | 1 < \mathrm{Re}(s)}`. -/
theorem meroF_eqOn_dirichletF : EqOn meroF dirichletF {s : ℂ | 1 < s.re} :=
  TauCeti.meromorphicContinuation_eqOn
    (exists_global_meromorphicNFOn_of_halfPlane zero_le_one analyticOnNhd_dirichletF
      exists_meromorphicOn_halfPlane_F)

/-- `meroF s = dirichletF s` whenever `1 < \mathrm{Re}(s)`. -/
theorem meroF_eq_dirichletF {s : ℂ} (hs : 1 < s.re) : meroF s = dirichletF s :=
  meroF_eqOn_dirichletF hs

private lemma meroF_eventuallyEq_zeta_sub_prop3Phi (z : ℂ) (hz : 0 < z.re) :
    meroF =ᶠ[𝓝[≠] z] fun s : ℂ ↦ riemannZeta s - prop3Phi s := by
  have hconv : Convex ℝ {s : ℂ | 0 < s.re} := by
    refine convex_iff_forall_pos.mpr fun x hx y hy a b ha hb _ ↦ ?_
    simp only [Set.mem_ofPred_eq, Complex.add_re, Complex.real_smul, Complex.ofReal_re,
      mul_re, Complex.ofReal_im, zero_mul, sub_zero] at hx hy ⊢; nlinarith
  have hev2 : meroF =ᶠ[𝓝[≠] (2 : ℂ)] fun s : ℂ ↦ riemannZeta s - prop3Phi s := by
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (by norm_num : (1 : ℝ) < (2 : ℂ).re))]
      with w hw
    rw [meroF_eq_dirichletF hw, ← eqOn_riemannZeta_sub_prop3Phi_dirichletF hw]
  exact meromorphicNFOn_meroF.meromorphicOn.mono_set (subset_univ _)
    |>.eventuallyEq_of_isPreconnected meromorphicOn_riemannZeta_sub_prop3Phi
      hconv.isPreconnected (by norm_num : (0 : ℝ) < (2 : ℂ).re) hz hev2

/-- `meroF` is analytic on `{s | 0 < \mathrm{Re}(s)} \ {1}`. -/
theorem analyticOnNhd_meroF_pos_re :
    AnalyticOnNhd ℂ meroF ({s : ℂ | 0 < s.re} \ {1}) := fun s ⟨hs, hs1⟩ ↦ by
  have hord : 0 ≤ meromorphicOrderAt meroF s := by
    rw [meromorphicOrderAt_congr (meroF_eventuallyEq_zeta_sub_prop3Phi s hs)]
    exact (analyticOnNhd_riemannZeta_sub_prop3Phi s ⟨hs, hs1⟩).meromorphicOrderAt_nonneg
  exact (meromorphicNFOn_meroF (mem_univ s)).meromorphicOrderAt_nonneg_iff_analyticAt.mp hord

/-- `(s - 1) * meroF s → 1` as `s → 1` along `𝓝[≠] 1`. -/
theorem tendsto_sub_one_mul_meroF_one :
    Tendsto (fun s : ℂ ↦ (s - 1) * meroF s) (𝓝[≠] 1) (𝓝 1) := by
  have hlim : Tendsto (fun s : ℂ ↦ (s - 1) * (riemannZeta s - prop3Phi s)) (𝓝[≠] 1) (𝓝 1) := by
    have h2 : Tendsto (fun s : ℂ ↦ (s - 1) * prop3Phi s) (𝓝[≠] 1) (𝓝 0) := by
      have hc : ContinuousAt prop3Phi 1 := (analyticOnNhd_prop3Phi 1 (by simp)).continuousAt
      have hmul : ContinuousAt (fun s : ℂ ↦ (s - 1) * prop3Phi s) 1 :=
        (continuousAt_id.sub continuousAt_const).mul hc
      simpa using hmul.tendsto.mono_left nhdsWithin_le_nhds
    simpa [mul_sub] using riemannZeta_residue_one.sub h2
  refine hlim.congr' ?_
  filter_upwards [meroF_eventuallyEq_zeta_sub_prop3Phi 1 (by simp)] with s hs
  rw [hs]

/-- `meroF` has a simple pole (`meromorphicOrderAt = -1`) at `s = 1`. -/
theorem meromorphicOrderAt_meroF_one : meromorphicOrderAt meroF 1 = -1 :=
  (meromorphicNFOn_meroF
    (mem_univ 1)).meromorphicAt.meromorphicOrderAt_eq_neg_one_of_tendsto_sub_smul
    one_ne_zero (by simpa [smul_eq_mul] using tendsto_sub_one_mul_meroF_one)

/-- The residue of `meroF` at `s = 1` equals `1`. -/
theorem residue_meroF_one : TauCeti.Contour.residue meroF 1 = 1 :=
  TauCeti.Contour.residue_eq_of_tendsto_sub_mul (meromorphicNFOn_meroF (mem_univ 1)).meromorphicAt
    tendsto_sub_one_mul_meroF_one

/-- Right-hand side of the depth-`N` shifted functional equation for `meroF`. -/
@[expose] noncomputable def funcEqRhsF (N : ℕ) (s : ℂ) : ℂ :=
  ((beta : ℂ) ^ (-s) - (beta : ℂ) ^ (-3 * s)) *
    ((∑ m ∈ Finset.range N, ((beta / √5 : ℝ) : ℂ) ^ (m + 1) * Ring.choose (-s) (m + 1) *
      meroF (s + (m + 1 : ℕ))) + tailShiftF N s) +
  (1 - (beta : ℂ) ^ (-2 * s)) * (delta 1 : ℂ) ^ (-s)

/-- Explicit unfolding of `funcEqRhsF`. -/
theorem funcEqRhsF_apply (N : ℕ) (s : ℂ) :
    funcEqRhsF N s =
      ((beta : ℂ) ^ (-s) - (beta : ℂ) ^ (-3 * s)) *
        ((∑ m ∈ Finset.range N, ((beta / √5 : ℝ) : ℂ) ^ (m + 1) * Ring.choose (-s) (m + 1) *
          meroF (s + (m + 1 : ℕ))) + tailShiftF N s) +
      (1 - (beta : ℂ) ^ (-2 * s)) * (delta 1 : ℂ) ^ (-s) := rfl

/-- Global meromorphic functional equation of `meroF` as punctured germs on
`{s | -(N : ℝ) < \mathrm{Re}(s)}`. -/
theorem denomF_mul_meroF_funcEq_nhdsNE (N : ℕ) {z : ℂ} (hz : -(N : ℝ) < z.re) :
    (fun s : ℂ ↦ denomF s * meroF s) =ᶠ[𝓝[≠] z] funcEqRhsF N := by
  let U : Set ℂ := {s : ℂ | -(N : ℝ) < s.re}
  have hconv : Convex ℝ U := by
    refine convex_iff_forall_pos.mpr fun x hx y hy a b ha hb _ ↦ ?_
    simp only [U, Set.mem_ofPred_eq, Complex.add_re, Complex.real_smul, Complex.ofReal_re,
      mul_re, Complex.ofReal_im, zero_mul, sub_zero] at hx hy ⊢; nlinarith
  have hm_lhs : MeromorphicOn (fun s : ℂ ↦ denomF s * meroF s) U :=
    (analyticOnNhd_denomF.meromorphicOn.mono_set (subset_univ _)).mul
      (meromorphicNFOn_meroF.meromorphicOn.mono_set (subset_univ _))
  have hm_rhs : MeromorphicOn (funcEqRhsF N) U := by
    have hsum : MeromorphicOn
        (fun s : ℂ ↦ ∑ m ∈ Finset.range N, ((beta / √5 : ℝ) : ℂ) ^ (m + 1) *
          Ring.choose (-s) (m + 1) * meroF (s + (m + 1 : ℕ))) U := by
      refine MeromorphicOn.fun_sum fun m _ ↦ ?_
      have hmF : MeromorphicOn (fun s : ℂ ↦ meroF (s + (m + 1 : ℕ))) U :=
        (meromorphicOn_univ.mpr fun _ ↦
          (meromorphicNFOn_meroF (mem_univ _)).meromorphicAt).comp_analyticOnNhd
          (fun _ _ ↦ analyticAt_id.add analyticAt_const) (fun _ _ ↦ mem_univ _)
      exact (MeromorphicOn.mul (fun _ _ ↦ analyticAt_const.meromorphicAt)
        ((analyticOnNhd_choose_neg (m + 1)).meromorphicOn.mono_set (subset_univ _))).mul hmF
    exact (MeromorphicOn.mul (fun w _ ↦ (analyticAt_coeffShift w).meromorphicAt)
      (hsum.add (analyticOnNhd_tailShiftF N).meromorphicOn)).add
      (fun w _ ↦ (analyticAt_constShift w).meromorphicAt)
  have h2 : (2 : ℂ) ∈ U := by
    simp only [U, Set.mem_ofPred_eq, Complex.re_ofNat]; linarith [show (0 : ℝ) ≤ N by positivity]
  have hev2 : (fun s : ℂ ↦ denomF s * meroF s) =ᶠ[𝓝[≠] (2 : ℂ)] funcEqRhsF N := by
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (by norm_num : (1 : ℝ) < (2 : ℂ).re))]
      with s hs
    rw [meroF_eq_dirichletF hs, denomF_mul_dirichletF_eq hs]
    dsimp [funcEqRhsF, tailShiftF]
    have hsum_eq : ∑ m ∈ Finset.range N, ((beta / √5 : ℝ) : ℂ) ^ (m + 1) *
        Ring.choose (-s) (m + 1) * meroF (s + (m + 1 : ℕ)) =
        ∑ m ∈ Finset.range N, ((beta / √5 : ℝ) : ℂ) ^ (m + 1) *
          Ring.choose (-s) (m + 1) * dirichletF (s + (m + 1 : ℕ)) := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hre : 1 < (s + (m + 1 : ℕ)).re := by
        simp only [Complex.add_re, Complex.natCast_re]
        have : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        linarith
      rw [meroF_eq_dirichletF hre]
    rw [hsum_eq]
    have hts := (summable_shiftF_terms (by linarith : 1 < s.re + 1)).sum_add_tsum_nat_add N
    congr 2; refine Eq.trans hts.symm ?_; congr 1
    refine tsum_congr fun k ↦ ?_
    have hk : k + N + 1 = N + k + 1 := by omega
    simp only [hk, Nat.cast_add, Nat.cast_one]
  exact hm_lhs.eventuallyEq_of_isPreconnected hm_rhs hconv.isPreconnected h2 hz hev2

/-- Pointwise functional equation of `meroF` at points of analyticity. -/
theorem denomF_mul_meroF_eq_of_analyticAt (N : ℕ) {z : ℂ} (hz : -(N : ℝ) < z.re)
    (hzA : AnalyticAt ℂ meroF z)
    (hmA : ∀ m ∈ Finset.range N, AnalyticAt ℂ meroF (z + (m + 1 : ℕ))) :
    denomF z * meroF z = funcEqRhsF N z := by
  have hev := denomF_mul_meroF_funcEq_nhdsNE N hz
  have hcl : ContinuousAt (fun s : ℂ ↦ denomF s * meroF s) z :=
    (analyticOnNhd_denomF z (mem_univ z)).continuousAt.mul hzA.continuousAt
  have hcr : ContinuousAt (funcEqRhsF N) z := by
    have hsum : ContinuousAt (fun s : ℂ ↦ ∑ m ∈ Finset.range N,
        ((beta / √5 : ℝ) : ℂ) ^ (m + 1) * Ring.choose (-s) (m + 1) *
          meroF (s + (m + 1 : ℕ))) z := by
      refine tendsto_finsetSum _ fun m hm ↦ ?_
      have h1 : ContinuousAt
          (fun s : ℂ ↦ ((beta / √5 : ℝ) : ℂ) ^ (m + 1) * Ring.choose (-s) (m + 1)) z :=
        ((analyticOnNhd_choose_neg (m + 1) z (mem_univ z)).continuousAt).const_mul _
      have h2 : ContinuousAt (fun s : ℂ ↦ meroF (s + (m + 1 : ℕ))) z :=
        (hmA m hm).continuousAt.comp (f := fun s : ℂ ↦ s + (m + 1 : ℕ))
          ((continuous_id.add continuous_const).continuousAt)
      exact h1.mul h2
    exact ((analyticAt_coeffShift z).continuousAt.mul
      (hsum.add (analyticOnNhd_tailShiftF N z hz).continuousAt)).add
      (analyticAt_constShift z).continuousAt
  exact ((hcl.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE hcr).mp hev).eq_of_nhds

/-- `meroF` is analytic on the entire half-plane `{s | -1 < \mathrm{Re}(s)} \ {1}`. -/
theorem analyticAt_meroF_of_neg_one_lt_re {s : ℂ} (hs : -1 < s.re) (hs1 : s ≠ 1) :
    AnalyticAt ℂ meroF s := by
  rcases lt_or_ge 0 s.re with hpos | hnonpos
  · exact analyticOnNhd_meroF_pos_re s ⟨hpos, hs1⟩
  have hne_rhs : AnalyticAt ℂ denomF s := analyticOnNhd_denomF s (mem_univ s)
  have hm_lhs : MeromorphicAt meroF s := (meromorphicNFOn_meroF (mem_univ s)).meromorphicAt
  suffices hord : 0 ≤ meromorphicOrderAt meroF s by
    exact (meromorphicNFOn_meroF (mem_univ s)).meromorphicOrderAt_nonneg_iff_analyticAt.mp hord
  have hev := denomF_mul_meroF_funcEq_nhdsNE 1 (z := s) (by simpa using hs)
  have hord_eq : meromorphicOrderAt denomF s + meromorphicOrderAt meroF s =
      meromorphicOrderAt (funcEqRhsF 1) s := by
    rw [← meromorphicOrderAt_mul hne_rhs.meromorphicAt hm_lhs]; exact meromorphicOrderAt_congr hev
  have htail : AnalyticAt ℂ (tailShiftF 1) s := analyticOnNhd_tailShiftF 1 s (by simpa using hs)
  have hrhs_unfold : funcEqRhsF 1 = fun w : ℂ ↦
      ((beta : ℂ) ^ (-w) - (beta : ℂ) ^ (-3 * w)) *
        (((beta / √5 : ℝ) : ℂ) * (-w) * meroF (w + 1) + tailShiftF 1 w) +
      (1 - (beta : ℂ) ^ (-2 * w)) * (delta 1 : ℂ) ^ (-w) := by
    ext w; simp [funcEqRhsF]
  by_cases hs0 : s = 0
  · subst hs0
    have hmF : MeromorphicAt (fun w : ℂ ↦ meroF (w + 1)) 0 :=
      (meromorphicNFOn_meroF (mem_univ _)).meromorphicAt.comp_analyticAt
        (Differentiable.analyticAt (differentiable_id.add_const (1 : ℂ)) 0)
    have ha1 : AnalyticAt ℂ (fun w : ℂ ↦ ((beta / √5 : ℝ) : ℂ) * (-w)) 0 :=
      analyticAt_const.mul analyticAt_id.neg
    have hterm1 : MeromorphicAt (fun w : ℂ ↦ ((beta / √5 : ℝ) : ℂ) * (-w) * meroF (w + 1)) 0 :=
      ha1.meromorphicAt.mul hmF
    have hord_t1 :
        0 ≤ meromorphicOrderAt (fun w : ℂ ↦ ((beta / √5 : ℝ) : ℂ) * (-w) * meroF (w + 1)) 0 := by
      rw [show (fun w : ℂ ↦ ((beta / √5 : ℝ) : ℂ) * (-w) * meroF (w + 1)) =
          (fun w : ℂ ↦ ((beta / √5 : ℝ) : ℂ) * (-w)) * (fun w : ℂ ↦ meroF (w + 1)) from rfl,
        meromorphicOrderAt_mul ha1.meromorphicAt hmF]
      have hord_f : meromorphicOrderAt (fun w : ℂ ↦ meroF (w + 1)) 0 = -1 :=
        (meromorphicOrderAt_comp_add_const_eq_meromorphicOrderAt (c := (1 : ℂ)) (f := meroF)
          (x := 0)).trans (by simpa using meromorphicOrderAt_meroF_one)
      have hord_l := one_le_meromorphicOrderAt_of_analyticAt_eq_zero ha1 (by simp)
      rw [hord_f]
      exact le_trans (by norm_num : (0 : WithTop ℤ) ≤ 1 + (-1))
        (add_le_add_left hord_l (-1 : WithTop ℤ))
    have hord_br : 0 ≤ meromorphicOrderAt
        (fun w : ℂ ↦ ((beta / √5 : ℝ) : ℂ) * (-w) * meroF (w + 1) + tailShiftF 1 w) 0 :=
      (le_min hord_t1 htail.meromorphicOrderAt_nonneg).trans
        (meromorphicOrderAt_add hterm1 htail.meromorphicAt)
    have hord_c :=
      one_le_meromorphicOrderAt_of_analyticAt_eq_zero (analyticAt_coeffShift 0) (by simp)
    have hord_k :=
      one_le_meromorphicOrderAt_of_analyticAt_eq_zero (analyticAt_constShift 0) (by simp)
    have hm_br : MeromorphicAt
        (fun w : ℂ ↦ ((beta / √5 : ℝ) : ℂ) * (-w) * meroF (w + 1) + tailShiftF 1 w) 0 :=
      hterm1.add htail.meromorphicAt
    have hord_prod : 1 ≤ meromorphicOrderAt
        (fun w : ℂ ↦ ((beta : ℂ) ^ (-w) - (beta : ℂ) ^ (-3 * w)) *
          (((beta / √5 : ℝ) : ℂ) * (-w) * meroF (w + 1) + tailShiftF 1 w)) 0 := by
      rw [show (fun w : ℂ ↦ ((beta : ℂ) ^ (-w) - (beta : ℂ) ^ (-3 * w)) *
          (((beta / √5 : ℝ) : ℂ) * (-w) * meroF (w + 1) + tailShiftF 1 w)) =
          (fun w : ℂ ↦ (beta : ℂ) ^ (-w) - (beta : ℂ) ^ (-3 * w)) *
          (fun w : ℂ ↦ ((beta / √5 : ℝ) : ℂ) * (-w) * meroF (w + 1) + tailShiftF 1 w) from rfl,
        meromorphicOrderAt_mul (analyticAt_coeffShift 0).meromorphicAt hm_br]
      simpa using add_le_add hord_c hord_br
    have hord_rhs : 1 ≤ meromorphicOrderAt (funcEqRhsF 1) 0 := by
      rw [hrhs_unfold]
      exact (le_min hord_prod hord_k).trans (meromorphicOrderAt_add
        ((analyticAt_coeffShift 0).meromorphicAt.mul hm_br) (analyticAt_constShift 0).meromorphicAt)
    have hd0 : denomF 0 = 0 := by rw [denomF_def]; simp; norm_num
    rw [meromorphicOrderAt_denomF_of_eq_zero hd0] at hord_eq
    have hadd : (1 : WithTop ℤ) ≤ 1 + meromorphicOrderAt meroF 0 := hord_rhs.trans hord_eq.symm.le
    rcases eq_or_ne (meromorphicOrderAt meroF 0) ⊤ with htop | hne
    · rw [htop]; exact le_top
    · lift meromorphicOrderAt meroF 0 to ℤ using hne with k
      have hk : (1 : ℤ) ≤ 1 + k := by exact_mod_cast hadd
      exact_mod_cast (by omega : 0 ≤ k)
  · have hmF_an : AnalyticAt ℂ (fun w : ℂ ↦ meroF (w + 1)) s := by
      have hs1_ne : s + 1 ≠ 1 := fun h ↦ hs0 (by linear_combination h)
      have hs1_re : 0 < (s + 1).re := by simp; linarith
      exact (analyticOnNhd_meroF_pos_re (s + 1) ⟨hs1_re, hs1_ne⟩).comp
        (f := fun w : ℂ ↦ w + 1) (analyticAt_id.add analyticAt_const)
    have hrhs_an : AnalyticAt ℂ (funcEqRhsF 1) s := by
      rw [hrhs_unfold]
      exact ((analyticAt_coeffShift s).mul
        (((analyticAt_const.mul analyticAt_id.neg).mul hmF_an).add htail)).add
        (analyticAt_constShift s)
    by_cases hd0 : denomF s = 0
    · have hs_re0 : s.re = 0 := by rcases re_mem_of_denomF_eq_zero hd0 with h | h | h <;> linarith
      have hbz : (beta : ℂ) ^ (-s) = 1 := by
        have hd' := hd0; rw [denomF_eq_mul, mul_eq_zero, mul_eq_zero] at hd'
        rcases hd' with (h1 | h2) | h3
        · linear_combination h1
        · have hnorm : ‖(beta : ℂ) ^ (-s)‖ = beta⁻¹ := by
            rw [sub_eq_zero.mp h2, norm_inv, Complex.norm_of_nonneg beta_pos.le]
          rw [norm_beta_cpow_neg, hs_re0, neg_zero, Real.rpow_zero] at hnorm
          linarith [one_lt_beta, inv_lt_one_of_one_lt₀ one_lt_beta]
        · have hnorm : ‖(beta : ℂ) ^ (-s)‖ = beta := by
            rw [eq_neg_of_add_eq_zero_left h3, norm_neg, Complex.norm_of_nonneg beta_pos.le]
          rw [norm_beta_cpow_neg, hs_re0, neg_zero, Real.rpow_zero] at hnorm
          linarith [one_lt_beta]
      have hrhs0 : funcEqRhsF 1 s = 0 := by
        rw [hrhs_unfold]
        have hb2 : (beta : ℂ) ^ (-2 * s) = 1 := by rw [beta_cpow_neg_two_mul, hbz]; norm_num
        have hb3 : (beta : ℂ) ^ (-3 * s) = 1 := by rw [beta_cpow_neg_three_mul, hbz]; norm_num
        simp only [hbz, hb2, hb3, sub_self, zero_mul, zero_add]
      have hord_rhs := one_le_meromorphicOrderAt_of_analyticAt_eq_zero hrhs_an hrhs0
      rw [meromorphicOrderAt_denomF_of_eq_zero hd0] at hord_eq
      have hadd : (1 : WithTop ℤ) ≤ 1 + meromorphicOrderAt meroF s := hord_rhs.trans hord_eq.symm.le
      rcases eq_or_ne (meromorphicOrderAt meroF s) ⊤ with htop | hne
      · rw [htop]; exact le_top
      · lift meromorphicOrderAt meroF s to ℤ using hne with k
        have hk : (1 : ℤ) ≤ 1 + k := by exact_mod_cast hadd
        exact_mod_cast (by omega : 0 ≤ k)
    · rw [meromorphicOrderAt_denomF_of_ne_zero hd0, zero_add] at hord_eq
      rw [hord_eq]; exact hrhs_an.meromorphicOrderAt_nonneg

private lemma pole_meroF_bound_aux (N : ℕ) :
    ∀ s : ℂ, -((N : ℝ) + 1) < s.re → ¬ AnalyticAt ℂ meroF s →
      s = 1 ∨ ∃ k : ℕ, (s + k).re = -1 ∧ denomF (s + k) = 0 := by
  induction N with
  | zero =>
    intro s hs hp; by_contra hne
    have hs1 : -1 < s.re := by simpa using hs
    exact hp (analyticAt_meroF_of_neg_one_lt_re hs1 fun h ↦ hne (Or.inl h))
  | succ N ih =>
    intro s hs hp
    by_cases hs_up : -((N : ℝ) + 1) < s.re
    · exact ih s hs_up hp
    have hs_neg1 : s.re ≤ -1 :=
      (le_of_not_gt hs_up).trans (by linarith [show (0 : ℝ) ≤ N by positivity])
    by_contra hno
    have hno' : ∀ k : ℕ, ¬ ((s + k).re = -1 ∧ denomF (s + k) = 0) :=
      fun k hk ↦ hno (Or.inr ⟨k, hk⟩)
    have hds : denomF s ≠ 0 := fun hd0 ↦ by
      rcases re_mem_of_denomF_eq_zero hd0 with h | h | h
      · linarith
      · linarith
      · exact hno' 0 (by simpa using ⟨h, hd0⟩)
    have hs_cast : -((N + 2 : ℕ) : ℝ) < s.re := by push_cast at hs ⊢; linarith
    have hev := denomF_mul_meroF_funcEq_nhdsNE (N + 2) (z := s) hs_cast
    have hord_eq : meromorphicOrderAt meroF s = meromorphicOrderAt (funcEqRhsF (N + 2)) s := by
      have hd_an : AnalyticAt ℂ denomF s := analyticOnNhd_denomF s (mem_univ s)
      rw [← zero_add (meromorphicOrderAt meroF s), ← meromorphicOrderAt_denomF_of_ne_zero hds,
        ← meromorphicOrderAt_mul hd_an.meromorphicAt
          (meromorphicNFOn_meroF (mem_univ s)).meromorphicAt]
      exact meromorphicOrderAt_congr hev
    have hterm_ord : ∀ m ∈ Finset.range (N + 2),
        0 ≤ meromorphicOrderAt
          (fun w : ℂ ↦ ((beta / √5 : ℝ) : ℂ) ^ (m + 1) * Ring.choose (-w) (m + 1) *
            meroF (w + (m + 1 : ℕ))) s := by
      intro m _
      have hm_mero : MeromorphicAt (fun w : ℂ ↦ meroF (w + (m + 1 : ℕ))) s :=
        (meromorphicNFOn_meroF (mem_univ _)).meromorphicAt.comp_analyticAt
          (Differentiable.analyticAt (differentiable_id.add_const ((m + 1 : ℕ) : ℂ)) s)
      have hc_an : AnalyticAt ℂ
          (fun w : ℂ ↦ ((beta / √5 : ℝ) : ℂ) ^ (m + 1) * Ring.choose (-w) (m + 1)) s :=
        analyticAt_const.mul (analyticOnNhd_choose_neg (m + 1) s (mem_univ s))
      rw [show (fun w : ℂ ↦ ((beta / √5 : ℝ) : ℂ) ^ (m + 1) * Ring.choose (-w) (m + 1) *
          meroF (w + (m + 1 : ℕ))) =
          (fun w : ℂ ↦ ((beta / √5 : ℝ) : ℂ) ^ (m + 1) * Ring.choose (-w) (m + 1)) *
          (fun w : ℂ ↦ meroF (w + (m + 1 : ℕ))) from rfl,
        meromorphicOrderAt_mul hc_an.meromorphicAt hm_mero]
      by_cases hm_an : AnalyticAt ℂ meroF (s + (m + 1 : ℕ))
      · exact add_nonneg hc_an.meromorphicOrderAt_nonneg
          ((hm_an.comp (f := fun w : ℂ ↦ w + (m + 1 : ℕ))
            (analyticAt_id.add analyticAt_const)).meromorphicOrderAt_nonneg)
      · have hm_re : -((N : ℝ) + 1) < (s + (m + 1 : ℕ)).re := by
          simp only [Complex.add_re, Complex.natCast_re, Nat.cast_add, Nat.cast_one, Complex.one_re]
          have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
          push_cast at hs; linarith
        rcases ih (s + (m + 1 : ℕ)) hm_re hm_an with h1 | ⟨k, hk_re, hk_d⟩
        · have hs_negm : s = -(m : ℂ) := by
            have h1' : s + (m : ℂ) + 1 = 1 := by push_cast at h1; linear_combination h1
            linear_combination h1'
          have hm_pos : 1 ≤ m := by
            by_contra hm0; have hmz : m = 0 := by omega
            subst hmz; simp only [Nat.cast_zero, neg_zero] at hs_negm
            subst hs_negm; simp at hs_neg1; linarith
          have hc0 : ((beta / √5 : ℝ) : ℂ) ^ (m + 1) * Ring.choose (-s) (m + 1) = 0 := by
            rw [hs_negm, neg_neg, Ring.choose_natCast,
              Nat.choose_eq_zero_of_lt (Nat.lt_succ_self m), Nat.cast_zero, mul_zero]
          have hord_c := one_le_meromorphicOrderAt_of_analyticAt_eq_zero hc_an hc0
          have hord_m : meromorphicOrderAt (fun w : ℂ ↦ meroF (w + (m + 1 : ℕ))) s = -1 := by
            have hcomp := meromorphicOrderAt_comp_add_const_eq_meromorphicOrderAt
              (c := ((m + 1 : ℕ) : ℂ)) (f := meroF) (x := s)
            rw [h1] at hcomp
            exact hcomp.trans meromorphicOrderAt_meroF_one
          rw [hord_m]
          exact le_trans (by norm_num : (0 : WithTop ℤ) ≤ 1 + (-1))
            (add_le_add_left hord_c (-1 : WithTop ℤ))
        · exact absurd ⟨by simpa [add_assoc] using hk_re, by simpa [add_assoc] using hk_d⟩
            (hno' (m + 1 + k))
    have hsum_mero : ∀ m ∈ Finset.range (N + 2),
        MeromorphicAt (fun w : ℂ ↦ ((beta / √5 : ℝ) : ℂ) ^ (m + 1) *
          Ring.choose (-w) (m + 1) * meroF (w + (m + 1 : ℕ))) s := fun m _ ↦
      (analyticAt_const.mul (analyticOnNhd_choose_neg (m + 1) s (mem_univ s))).meromorphicAt.mul
        ((meromorphicNFOn_meroF (mem_univ _)).meromorphicAt.comp_analyticAt
          (Differentiable.analyticAt (differentiable_id.add_const ((m + 1 : ℕ) : ℂ)) s))
    have hsum_ord : 0 ≤ meromorphicOrderAt (fun w : ℂ ↦ ∑ m ∈ Finset.range (N + 2),
        ((beta / √5 : ℝ) : ℂ) ^ (m + 1) * Ring.choose (-w) (m + 1) *
          meroF (w + (m + 1 : ℕ))) s := by
      have hind : ∀ T : Finset ℕ,
          (∀ m ∈ T, 0 ≤ meromorphicOrderAt (fun w : ℂ ↦ ((beta / √5 : ℝ) : ℂ) ^ (m + 1) *
            Ring.choose (-w) (m + 1) * meroF (w + (m + 1 : ℕ))) s) →
          (∀ m ∈ T, MeromorphicAt (fun w : ℂ ↦ ((beta / √5 : ℝ) : ℂ) ^ (m + 1) *
            Ring.choose (-w) (m + 1) * meroF (w + (m + 1 : ℕ))) s) →
          0 ≤ meromorphicOrderAt (fun w : ℂ ↦ ∑ m ∈ T, ((beta / √5 : ℝ) : ℂ) ^ (m + 1) *
            Ring.choose (-w) (m + 1) * meroF (w + (m + 1 : ℕ))) s := by
        intro T
        induction T using Finset.induction with
        | empty => intro _ _; simp [meromorphicOrderAt_const]
        | insert a T ha ihT =>
          intro hO hM; simp only [Finset.sum_insert ha]
          exact (le_min (hO a (Finset.mem_insert_self a T))
            (ihT (fun m hm ↦ hO m (Finset.mem_insert_of_mem hm))
              (fun m hm ↦ hM m (Finset.mem_insert_of_mem hm)))).trans
            (meromorphicOrderAt_add (hM a (Finset.mem_insert_self a T))
              (MeromorphicAt.fun_sum fun m hm ↦ hM m (Finset.mem_insert_of_mem hm)))
      exact hind (Finset.range (N + 2)) hterm_ord hsum_mero
    have htail : AnalyticAt ℂ (tailShiftF (N + 2)) s := analyticOnNhd_tailShiftF (N + 2) s hs_cast
    have hm_sum : MeromorphicAt (fun w : ℂ ↦ ∑ m ∈ Finset.range (N + 2),
        ((beta / √5 : ℝ) : ℂ) ^ (m + 1) * Ring.choose (-w) (m + 1) * meroF (w + (m + 1 : ℕ))) s :=
      MeromorphicAt.fun_sum hsum_mero
    have hbr : 0 ≤ meromorphicOrderAt (fun w : ℂ ↦ (∑ m ∈ Finset.range (N + 2),
        ((beta / √5 : ℝ) : ℂ) ^ (m + 1) * Ring.choose (-w) (m + 1) *
          meroF (w + (m + 1 : ℕ))) + tailShiftF (N + 2) w) s :=
      (le_min hsum_ord htail.meromorphicOrderAt_nonneg).trans
        (meromorphicOrderAt_add hm_sum htail.meromorphicAt)
    have hm_br : MeromorphicAt (fun w : ℂ ↦ (∑ m ∈ Finset.range (N + 2),
        ((beta / √5 : ℝ) : ℂ) ^ (m + 1) * Ring.choose (-w) (m + 1) *
          meroF (w + (m + 1 : ℕ))) + tailShiftF (N + 2) w) s := hm_sum.add htail.meromorphicAt
    have hprod : 0 ≤ meromorphicOrderAt (fun w : ℂ ↦
        ((beta : ℂ) ^ (-w) - (beta : ℂ) ^ (-3 * w)) *
          ((∑ m ∈ Finset.range (N + 2), ((beta / √5 : ℝ) : ℂ) ^ (m + 1) *
            Ring.choose (-w) (m + 1) * meroF (w + (m + 1 : ℕ))) + tailShiftF (N + 2) w)) s := by
      rw [show (fun w : ℂ ↦ ((beta : ℂ) ^ (-w) - (beta : ℂ) ^ (-3 * w)) *
          ((∑ m ∈ Finset.range (N + 2), ((beta / √5 : ℝ) : ℂ) ^ (m + 1) *
            Ring.choose (-w) (m + 1) * meroF (w + (m + 1 : ℕ))) + tailShiftF (N + 2) w)) =
          (fun w : ℂ ↦ (beta : ℂ) ^ (-w) - (beta : ℂ) ^ (-3 * w)) *
          (fun w : ℂ ↦ (∑ m ∈ Finset.range (N + 2), ((beta / √5 : ℝ) : ℂ) ^ (m + 1) *
            Ring.choose (-w) (m + 1) * meroF (w + (m + 1 : ℕ))) + tailShiftF (N + 2) w) from rfl,
        meromorphicOrderAt_mul (analyticAt_coeffShift s).meromorphicAt hm_br]
      exact add_nonneg (analyticAt_coeffShift s).meromorphicOrderAt_nonneg hbr
    have hrhs_ord : 0 ≤ meromorphicOrderAt (funcEqRhsF (N + 2)) s :=
      (le_min hprod (analyticAt_constShift s).meromorphicOrderAt_nonneg).trans
        (meromorphicOrderAt_add ((analyticAt_coeffShift s).meromorphicAt.mul hm_br)
          (analyticAt_constShift s).meromorphicAt)
    rw [← hord_eq] at hrhs_ord
    exact hp
      ((meromorphicNFOn_meroF (mem_univ s)).meromorphicOrderAt_nonneg_iff_analyticAt.mp hrhs_ord)

/-- Sharp pole dichotomy on all of `ℂ`: every pole of `meroF` is either `s = 1` or a
nonpositive integer shift of a zero of `denomF` on `\mathrm{Re} = -1`. -/
theorem pole_meroF_dichotomy {s : ℂ} (hp : ¬ AnalyticAt ℂ meroF s) :
    s = 1 ∨ ∃ k : ℕ, (s + k).re = -1 ∧ denomF (s + k) = 0 := by
  let N : ℕ := Nat.ceil (max 0 (-s.re))
  have hlt : -((N : ℝ) + 1) < s.re := by
    have : -s.re ≤ (N : ℝ) := (le_max_right 0 _).trans (Nat.le_ceil _)
    linarith
  exact pole_meroF_bound_aux N s hlt hp

/-- Every pole of `meroF` on `ℂ` is a nonpositive integer shift of a zero of `denomF`. -/
theorem exists_nat_denomF_shift_eq_zero_of_not_analyticAt_meroF {s : ℂ}
    (hp : ¬ AnalyticAt ℂ meroF s) : ∃ k : ℕ, denomF (s + k) = 0 := by
  rcases pole_meroF_dichotomy hp with rfl | ⟨k, _, hk⟩
  · exact ⟨0, by simpa using denomF_one⟩
  · exact ⟨k, hk⟩

/-- Sharp unshifted pole localization on `{s | -2 < \mathrm{Re}(s)}`: every pole of `meroF` with
`-2 < \mathrm{Re}(s)` is a zero of `denomF`. -/
theorem denomF_eq_zero_of_not_analyticAt_meroF_of_neg_two_lt_re {s : ℂ} (hs : -2 < s.re)
    (hp : ¬ AnalyticAt ℂ meroF s) : denomF s = 0 := by
  rcases pole_meroF_dichotomy hp with rfl | ⟨k, hre, hd⟩
  · exact denomF_one
  · have hk0 : k = 0 := by
      simp only [Complex.add_re, Complex.natCast_re] at hre
      by_contra hne
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hne
      linarith
    subst hk0; simpa using hd

/-- Unshifted pole localization on `{s | -1 ≤ \mathrm{Re}(s)}`: every pole of `meroF` with
`-1 ≤ \mathrm{Re}(s)` is a zero of `denomF`. -/
theorem denomF_eq_zero_of_not_analyticAt_meroF_of_neg_one_le_re {s : ℂ} (hs : -1 ≤ s.re)
    (hp : ¬ AnalyticAt ℂ meroF s) : denomF s = 0 :=
  denomF_eq_zero_of_not_analyticAt_meroF_of_neg_two_lt_re (by linarith) hp

/-! ### 3. Auxiliary continuations `meroG`, `meroH`, `meroI`, `meroJ` (Corollary 2) -/

private noncomputable def multG (s : ℂ) : ℂ := 1 - (beta : ℂ) ^ (-s)
private noncomputable def multI (s : ℂ) : ℂ := (beta : ℂ) ^ (-s) / (1 - (beta : ℂ) ^ (-2 * s))
private noncomputable def multJ (s : ℂ) : ℂ := (beta : ℂ) ^ (-2 * s) / (1 - (beta : ℂ) ^ (-2 * s))
private noncomputable def multH (s : ℂ) : ℂ := 1 / (1 - (beta : ℂ) ^ (-2 * s))

private lemma differentiable_beta_neg : Differentiable ℂ (fun s : ℂ ↦ (beta : ℂ) ^ (-s)) :=
  differentiable_id.neg.const_cpow (.inl (Complex.ofReal_ne_zero.mpr beta_ne_zero))

private lemma analyticOnNhd_multG : AnalyticOnNhd ℂ multG univ :=
  DifferentiableOn.analyticOnNhd
    ((differentiable_const 1).sub differentiable_beta_neg).differentiableOn isOpen_univ

private lemma analyticOnNhd_denom2 :
    AnalyticOnNhd ℂ (fun s : ℂ ↦ 1 - (beta : ℂ) ^ (-2 * s)) univ :=
  DifferentiableOn.analyticOnNhd (Differentiable.differentiableOn
    ((differentiable_const 1).sub (differentiable_beta_cpow_neg_mul (-2)))) isOpen_univ

private lemma analyticOnNhd_multI_pos_re : AnalyticOnNhd ℂ multI {s : ℂ | 0 < s.re} := fun s hs ↦
  (DifferentiableOn.analyticOnNhd differentiable_beta_neg.differentiableOn isOpen_univ s
    (mem_univ s)).div (analyticOnNhd_denom2 s (mem_univ s))
    (one_sub_beta_cpow_neg_two_mul_ne_zero hs)

private lemma analyticOnNhd_multJ_pos_re : AnalyticOnNhd ℂ multJ {s : ℂ | 0 < s.re} := fun s hs ↦
  (DifferentiableOn.analyticOnNhd (Differentiable.differentiableOn
    (differentiable_beta_cpow_neg_mul (-2))) isOpen_univ s (mem_univ s)).div
    (analyticOnNhd_denom2 s (mem_univ s)) (one_sub_beta_cpow_neg_two_mul_ne_zero hs)

private lemma analyticOnNhd_multH_pos_re : AnalyticOnNhd ℂ multH {s : ℂ | 0 < s.re} := fun s hs ↦
  analyticAt_const.div (analyticOnNhd_denom2 s (mem_univ s))
    (one_sub_beta_cpow_neg_two_mul_ne_zero hs)

private lemma meromorphic_multI : Meromorphic multI := fun s ↦
  (DifferentiableOn.analyticOnNhd differentiable_beta_neg.differentiableOn isOpen_univ s
    (mem_univ s)).meromorphicAt.div (analyticOnNhd_denom2 s (mem_univ s)).meromorphicAt

private lemma meromorphic_multJ : Meromorphic multJ := fun s ↦
  (DifferentiableOn.analyticOnNhd (Differentiable.differentiableOn
    (differentiable_beta_cpow_neg_mul (-2))) isOpen_univ s (mem_univ s)).meromorphicAt.div
    (analyticOnNhd_denom2 s (mem_univ s)).meromorphicAt

private lemma meromorphic_multH : Meromorphic multH := fun s ↦
  (MeromorphicAt.const 1 s).div (analyticOnNhd_denom2 s (mem_univ s)).meromorphicAt

private lemma mero_mul_props {f c g : ℂ → ℂ} {L : ℂ}
    (hf_nf : MeromorphicNFOn f univ) (hf_an : AnalyticOnNhd ℂ f ({s : ℂ | 0 < s.re} \ {1}))
    (hf_lim : Tendsto (fun s : ℂ ↦ (s - 1) * f s) (𝓝[≠] 1) (𝓝 L))
    (hc_mero : Meromorphic c) (hc_an : AnalyticOnNhd ℂ c {s : ℂ | 0 < s.re})
    (hg_eq : EqOn (c * f) g {s : ℂ | 1 < s.re}) (hcL : c 1 * L ≠ 0) :
    TauCeti.meromorphicContinuation 1 g = toMeromorphicNFOn (c * f) univ ∧
    EqOn (TauCeti.meromorphicContinuation 1 g) g {s : ℂ | 1 < s.re} ∧
    AnalyticOnNhd ℂ (TauCeti.meromorphicContinuation 1 g) ({s : ℂ | 0 < s.re} \ {1}) ∧
    Tendsto (fun s : ℂ ↦ (s - 1) * TauCeti.meromorphicContinuation 1 g s)
      (𝓝[≠] 1) (𝓝 (c 1 * L)) ∧
    meromorphicOrderAt (TauCeti.meromorphicContinuation 1 g) 1 = -1 ∧
    TauCeti.Contour.residue (TauCeti.meromorphicContinuation 1 g) 1 = c 1 * L := by
  have hm : Meromorphic (c * f) := hc_mero.mul (meromorphicOn_univ.mp hf_nf.meromorphicOn)
  have hga : AnalyticOnNhd ℂ (c * f) {s : ℂ | 1 < s.re} := fun s hs ↦ by
    have hs' : 1 < s.re := hs
    have hs0 : s ∈ {s : ℂ | 0 < s.re} := by
      simp only [Set.mem_ofPred_eq]; linarith [(zero_lt_one : (0 : ℝ) < 1)]
    exact (hc_an s hs0).mul
      (hf_an s ⟨hs0, fun h : s = 1 ↦ by subst h; norm_num at hs'⟩)
  have hcont := TauCeti.meromorphicContinuation_eq_toMeromorphicNFOn hm hga hg_eq
  have hev (z : ℂ) := TauCeti.meromorphicContinuation_eventuallyEq hm hga hg_eq z
  have hnf := TauCeti.meromorphicNFOn_meromorphicContinuation 1 g
  have h_eqOn : EqOn (TauCeti.meromorphicContinuation 1 g) g {s : ℂ | 1 < s.re} := fun s hs ↦ by
    rw [TauCeti.meromorphicContinuation_apply hm hga hg_eq (hga s hs)]; exact hg_eq hs
  have h_an : AnalyticOnNhd ℂ (TauCeti.meromorphicContinuation 1 g) ({s : ℂ | 0 < s.re} \ {1}) :=
    fun s ⟨hs, hs1⟩ ↦ by
      have hord : 0 ≤ meromorphicOrderAt (TauCeti.meromorphicContinuation 1 g) s := by
        rw [meromorphicOrderAt_congr (hev s)]
        exact ((hc_an s hs).mul (hf_an s ⟨hs, hs1⟩)).meromorphicOrderAt_nonneg
      exact (hnf (mem_univ s)).meromorphicOrderAt_nonneg_iff_analyticAt.mp hord
  have h_lim : Tendsto (fun s : ℂ ↦ (s - 1) * TauCeti.meromorphicContinuation 1 g s) (𝓝[≠] 1)
      (𝓝 (c 1 * L)) := by
    have hl : Tendsto (fun s : ℂ ↦ c s * ((s - 1) * f s)) (𝓝[≠] 1) (𝓝 (c 1 * L)) :=
      ((hc_an 1 (by simp)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul hf_lim
    refine hl.congr' ?_
    filter_upwards [hev 1] with s hs; simp only [hs, Pi.mul_apply]; ring
  have hm1 := (hnf (mem_univ 1)).meromorphicAt
  exact ⟨hcont, h_eqOn, h_an, h_lim,
    hm1.meromorphicOrderAt_eq_neg_one_of_tendsto_sub_smul hcL (by simpa [smul_eq_mul] using h_lim),
    TauCeti.Contour.residue_eq_of_tendsto_sub_mul hm1 h_lim⟩

private lemma one_sub_beta_inv_ne_zero : (1 - (beta : ℂ)⁻¹ : ℂ) ≠ 0 := by
  have h := one_sub_beta_cpow_neg_ne_zero (s := 1) (by simp)
  simpa [Complex.cpow_neg_one] using h

private lemma beta_inv_ne_zero' : (beta : ℂ)⁻¹ ≠ 0 :=
  inv_ne_zero (Complex.ofReal_ne_zero.mpr beta_ne_zero)

private lemma one_sub_beta_inv_sq_eq : (1 - ((beta : ℂ) ^ 2)⁻¹ : ℂ) = (beta : ℂ)⁻¹ := by
  have hb0 : (beta : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr beta_ne_zero
  have hbsq : (beta : ℂ) ^ 2 = (beta : ℂ) + 1 := by exact_mod_cast beta_sq
  have hpos : (beta : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 hb0
  field_simp [hb0, hpos]; rw [hbsq]; ring

private lemma multI_one_eq : multI 1 = 1 := by
  simp only [multI, show (-2 * (1 : ℂ)) = (-2 : ℤ) by norm_num,
    Complex.cpow_neg_one, Complex.cpow_intCast, zpow_neg, zpow_two]
  rw [← sq, one_sub_beta_inv_sq_eq, div_self beta_inv_ne_zero']

private lemma multJ_one_eq : multJ 1 = (beta : ℂ)⁻¹ := by
  have hb0 : (beta : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr beta_ne_zero
  simp only [multJ, show (-2 * (1 : ℂ)) = (-2 : ℤ) by norm_num,
    Complex.cpow_intCast, zpow_neg, zpow_two]
  rw [← sq, one_sub_beta_inv_sq_eq]; field_simp [hb0]

private lemma multH_one_eq : multH 1 = (beta : ℂ) := by
  simp only [multH, show (-2 * (1 : ℂ)) = (-2 : ℤ) by norm_num,
    Complex.cpow_intCast, zpow_neg, zpow_two]
  rw [← sq, one_sub_beta_inv_sq_eq, one_div, inv_inv]

private lemma meroG_bundle :
    meroG = toMeromorphicNFOn (multG * meroF) univ ∧
    EqOn meroG dirichletG {s : ℂ | 1 < s.re} ∧
    AnalyticOnNhd ℂ meroG ({s : ℂ | 0 < s.re} \ {1}) ∧
    Tendsto (fun s : ℂ ↦ (s - 1) * meroG s) (𝓝[≠] 1) (𝓝 (1 - (beta : ℂ)⁻¹)) ∧
    meromorphicOrderAt meroG 1 = -1 ∧
    TauCeti.Contour.residue meroG 1 = 1 - (beta : ℂ)⁻¹ := by
  have hc1 : multG 1 * 1 = 1 - (beta : ℂ)⁻¹ := by
    simp only [multG, Complex.cpow_neg_one, mul_one]
  have hne : multG 1 * 1 ≠ 0 := hc1 ▸ one_sub_beta_inv_ne_zero
  have h := mero_mul_props meromorphicNFOn_meroF analyticOnNhd_meroF_pos_re
    tendsto_sub_one_mul_meroF_one (fun s ↦ (analyticOnNhd_multG s (mem_univ s)).meromorphicAt)
    (analyticOnNhd_multG.mono (subset_univ _))
    (fun s hs ↦ by
      have hs' : 1 < s.re := hs
      simp only [Pi.mul_apply, multG, meroF_eq_dirichletF hs',
        one_sub_beta_cpow_neg_mul_dirichletF hs']; rfl) hne
  dsimp only [meroG]; rwa [hc1] at h

/-- `meroG` is meromorphic in normal form on `ℂ`. -/
theorem meromorphicNFOn_meroG : MeromorphicNFOn meroG univ :=
  TauCeti.meromorphicNFOn_meromorphicContinuation 1 dirichletG

/-- `meroG` agrees with `dirichletG` on `{s | 1 < \mathrm{Re}(s)}`. -/
theorem meroG_eqOn_dirichletG : EqOn meroG dirichletG {s : ℂ | 1 < s.re} := meroG_bundle.2.1

/-- `meroG` is analytic on `{s | 0 < \mathrm{Re}(s)} \ {1}`. -/
theorem analyticOnNhd_meroG_pos_re : AnalyticOnNhd ℂ meroG ({s : ℂ | 0 < s.re} \ {1}) :=
  meroG_bundle.2.2.1

/-- `(s - 1) * meroG s → 1 - β⁻¹` as `s → 1` along `𝓝[≠] 1`. -/
theorem tendsto_sub_one_mul_meroG_one :
    Tendsto (fun s : ℂ ↦ (s - 1) * meroG s) (𝓝[≠] 1) (𝓝 (1 - (beta : ℂ)⁻¹)) :=
  meroG_bundle.2.2.2.1

/-- `meroG` has a simple pole at `s = 1`. -/
theorem meromorphicOrderAt_meroG_one : meromorphicOrderAt meroG 1 = -1 := meroG_bundle.2.2.2.2.1

/-- The residue of `meroG` at `s = 1` equals `1 - β⁻¹`. -/
theorem residue_meroG_one : TauCeti.Contour.residue meroG 1 = 1 - (beta : ℂ)⁻¹ :=
  meroG_bundle.2.2.2.2.2

private lemma meroI_bundle :
    meroI = toMeromorphicNFOn (multI * meroG) univ ∧
    EqOn meroI dirichletI {s : ℂ | 1 < s.re} ∧
    AnalyticOnNhd ℂ meroI ({s : ℂ | 0 < s.re} \ {1}) ∧
    Tendsto (fun s : ℂ ↦ (s - 1) * meroI s) (𝓝[≠] 1) (𝓝 (1 - (beta : ℂ)⁻¹)) ∧
    meromorphicOrderAt meroI 1 = -1 ∧
    TauCeti.Contour.residue meroI 1 = 1 - (beta : ℂ)⁻¹ := by
  have hc1 : multI 1 * (1 - (beta : ℂ)⁻¹) = 1 - (beta : ℂ)⁻¹ := by rw [multI_one_eq, one_mul]
  have hne : multI 1 * (1 - (beta : ℂ)⁻¹) ≠ 0 := by rw [hc1]; exact one_sub_beta_inv_ne_zero
  have h := mero_mul_props meromorphicNFOn_meroG analyticOnNhd_meroG_pos_re
    tendsto_sub_one_mul_meroG_one meromorphic_multI analyticOnNhd_multI_pos_re
    (fun s hs ↦ by
      have hs' : 1 < s.re := hs
      simp only [Pi.mul_apply, multI, meroG_eqOn_dirichletG hs',
        (dirichletI_eq_mul_dirichletG hs').symm]; rfl) hne
  dsimp only [meroI]; rwa [hc1] at h

/-- `meroI` is meromorphic in normal form on `ℂ`. -/
theorem meromorphicNFOn_meroI : MeromorphicNFOn meroI univ :=
  TauCeti.meromorphicNFOn_meromorphicContinuation 1 dirichletI

/-- `meroI` agrees with `dirichletI` on `{s | 1 < \mathrm{Re}(s)}`. -/
theorem meroI_eqOn_dirichletI : EqOn meroI dirichletI {s : ℂ | 1 < s.re} := meroI_bundle.2.1

/-- `meroI` is analytic on `{s | 0 < \mathrm{Re}(s)} \ {1}`. -/
theorem analyticOnNhd_meroI_pos_re : AnalyticOnNhd ℂ meroI ({s : ℂ | 0 < s.re} \ {1}) :=
  meroI_bundle.2.2.1

/-- `(s - 1) * meroI s → 1 - β⁻¹` as `s → 1` along `𝓝[≠] 1`. -/
theorem tendsto_sub_one_mul_meroI_one :
    Tendsto (fun s : ℂ ↦ (s - 1) * meroI s) (𝓝[≠] 1) (𝓝 (1 - (beta : ℂ)⁻¹)) :=
  meroI_bundle.2.2.2.1

/-- `meroI` has a simple pole at `s = 1`. -/
theorem meromorphicOrderAt_meroI_one : meromorphicOrderAt meroI 1 = -1 := meroI_bundle.2.2.2.2.1

/-- The residue of `meroI` at `s = 1` equals `1 - β⁻¹`. -/
theorem residue_meroI_one : TauCeti.Contour.residue meroI 1 = 1 - (beta : ℂ)⁻¹ :=
  meroI_bundle.2.2.2.2.2

private lemma meroJ_bundle :
    meroJ = toMeromorphicNFOn (multJ * meroG) univ ∧
    EqOn meroJ dirichletJ {s : ℂ | 1 < s.re} ∧
    AnalyticOnNhd ℂ meroJ ({s : ℂ | 0 < s.re} \ {1}) ∧
    Tendsto (fun s : ℂ ↦ (s - 1) * meroJ s) (𝓝[≠] 1) (𝓝 ((beta : ℂ)⁻¹ - (beta : ℂ)⁻¹ ^ 2)) ∧
    meromorphicOrderAt meroJ 1 = -1 ∧
    TauCeti.Contour.residue meroJ 1 = (beta : ℂ)⁻¹ - (beta : ℂ)⁻¹ ^ 2 := by
  have hc1 : multJ 1 * (1 - (beta : ℂ)⁻¹) = (beta : ℂ)⁻¹ - (beta : ℂ)⁻¹ ^ 2 := by
    rw [multJ_one_eq]; ring
  have hne : multJ 1 * (1 - (beta : ℂ)⁻¹) ≠ 0 := by
    rw [multJ_one_eq]; exact mul_ne_zero beta_inv_ne_zero' one_sub_beta_inv_ne_zero
  have h := mero_mul_props meromorphicNFOn_meroG analyticOnNhd_meroG_pos_re
    tendsto_sub_one_mul_meroG_one meromorphic_multJ analyticOnNhd_multJ_pos_re
    (fun s hs ↦ by
      have hs' : 1 < s.re := hs
      simp only [Pi.mul_apply, multJ, meroG_eqOn_dirichletG hs',
        (dirichletJ_eq_mul_dirichletG hs').symm]; rfl) hne
  dsimp only [meroJ]; rwa [hc1] at h

/-- `meroJ` is meromorphic in normal form on `ℂ`. -/
theorem meromorphicNFOn_meroJ : MeromorphicNFOn meroJ univ :=
  TauCeti.meromorphicNFOn_meromorphicContinuation 1 dirichletJ

/-- `meroJ` agrees with `dirichletJ` on `{s | 1 < \mathrm{Re}(s)}`. -/
theorem meroJ_eqOn_dirichletJ : EqOn meroJ dirichletJ {s : ℂ | 1 < s.re} := meroJ_bundle.2.1

/-- `meroJ` is analytic on `{s | 0 < \mathrm{Re}(s)} \ {1}`. -/
theorem analyticOnNhd_meroJ_pos_re : AnalyticOnNhd ℂ meroJ ({s : ℂ | 0 < s.re} \ {1}) :=
  meroJ_bundle.2.2.1

/-- `(s - 1) * meroJ s → β⁻¹ - β⁻²` as `s → 1` along `𝓝[≠] 1`. -/
theorem tendsto_sub_one_mul_meroJ_one :
    Tendsto (fun s : ℂ ↦ (s - 1) * meroJ s) (𝓝[≠] 1) (𝓝 ((beta : ℂ)⁻¹ - (beta : ℂ)⁻¹ ^ 2)) :=
  meroJ_bundle.2.2.2.1

/-- `meroJ` has a simple pole at `s = 1`. -/
theorem meromorphicOrderAt_meroJ_one : meromorphicOrderAt meroJ 1 = -1 := meroJ_bundle.2.2.2.2.1

/-- The residue of `meroJ` at `s = 1` equals `β⁻¹ - β⁻²`. -/
theorem residue_meroJ_one : TauCeti.Contour.residue meroJ 1 = (beta : ℂ)⁻¹ - (beta : ℂ)⁻¹ ^ 2 :=
  meroJ_bundle.2.2.2.2.2

private lemma meroH_bundle :
    EqOn meroH dirichletH {s : ℂ | 1 < s.re} ∧
    AnalyticOnNhd ℂ meroH ({s : ℂ | 0 < s.re} \ {1}) ∧
    Tendsto (fun s : ℂ ↦ (s - 1) * meroH s) (𝓝[≠] 1) (𝓝 (beta : ℂ)⁻¹) ∧
    meromorphicOrderAt meroH 1 = -1 ∧
    TauCeti.Contour.residue meroH 1 = (beta : ℂ)⁻¹ := by
  let gH : ℂ → ℂ := fun s ↦ multH s * meroG s - (delta 1 : ℂ) ^ (-s)
  have hd1 : Differentiable ℂ (fun s : ℂ ↦ (delta 1 : ℂ) ^ (-s)) :=
    differentiable_neg.const_cpow (.inl (Complex.ofReal_ne_zero.mpr (delta_succ_pos 0).ne'))
  have hd1_an : AnalyticOnNhd ℂ (fun s : ℂ ↦ (delta 1 : ℂ) ^ (-s)) univ :=
    DifferentiableOn.analyticOnNhd hd1.differentiableOn isOpen_univ
  have hm : Meromorphic gH := (meromorphic_multH.mul
    (meromorphicOn_univ.mp meromorphicNFOn_meroG.meromorphicOn)).sub
      fun s ↦ (hd1_an s (mem_univ s)).meromorphicAt
  have hga : AnalyticOnNhd ℂ gH {s : ℂ | 1 < s.re} := fun s hs ↦ by
    have hs' : 1 < s.re := hs
    have hs0 : 0 < s.re := by linarith [(zero_lt_one : (0 : ℝ) < 1)]
    exact ((analyticOnNhd_multH_pos_re s hs0).mul
      (analyticOnNhd_meroG_pos_re s
        ⟨hs0, fun h : s = 1 ↦ by subst h; norm_num at hs'⟩)).sub
      (hd1_an s (mem_univ s))
  have hgf : EqOn gH dirichletH {s : ℂ | 1 < s.re} := fun s hs ↦ by
    have hs' : 1 < s.re := hs
    dsimp [gH, multH]
    rw [meroG_eqOn_dirichletG hs', dirichletH_eq_dirichletJ_add_dirichletG_sub hs',
      dirichletJ_eq_mul_dirichletG hs']
    have hne := one_sub_beta_cpow_neg_two_mul_ne_zero (by linarith)
    set z := (beta : ℂ) ^ (-2 * s)
    field_simp [hne]; ring
  have hev (z : ℂ) := TauCeti.meromorphicContinuation_eventuallyEq hm hga hgf z
  have hnf := TauCeti.meromorphicNFOn_meromorphicContinuation 1 dirichletH
  have h_eqOn : EqOn meroH dirichletH {s : ℂ | 1 < s.re} := fun s hs ↦ by
    change TauCeti.meromorphicContinuation 1 dirichletH s = _
    rw [TauCeti.meromorphicContinuation_apply hm hga hgf (hga s hs)]; exact hgf hs
  have h_an : AnalyticOnNhd ℂ meroH ({s : ℂ | 0 < s.re} \ {1}) := fun s ⟨hs, hs1⟩ ↦ by
    have hord : 0 ≤ meromorphicOrderAt meroH s := by
      dsimp only [meroH]
      rw [meromorphicOrderAt_congr (hev s)]
      exact (((analyticOnNhd_multH_pos_re s hs).mul (analyticOnNhd_meroG_pos_re s ⟨hs, hs1⟩)).sub
        (hd1_an s (mem_univ s))).meromorphicOrderAt_nonneg
    exact (hnf (mem_univ s)).meromorphicOrderAt_nonneg_iff_analyticAt.mp hord
  have hlim_val : multH 1 * (1 - (beta : ℂ)⁻¹) = (beta : ℂ)⁻¹ := by
    have hb0 : (beta : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr beta_ne_zero
    have hbsq : (beta : ℂ) ^ 2 = (beta : ℂ) + 1 := by exact_mod_cast beta_sq
    rw [multH_one_eq]; field_simp; linear_combination hbsq
  have h_lim : Tendsto (fun s : ℂ ↦ (s - 1) * meroH s) (𝓝[≠] 1) (𝓝 (beta : ℂ)⁻¹) := by
    have h1 : Tendsto (fun s : ℂ ↦ multH s * ((s - 1) * meroG s)) (𝓝[≠] 1)
        (𝓝 (multH 1 * (1 - (beta : ℂ)⁻¹))) :=
      ((analyticOnNhd_multH_pos_re 1 (by simp)).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds).mul tendsto_sub_one_mul_meroG_one
    have h2 : Tendsto (fun s : ℂ ↦ (s - 1) * (delta 1 : ℂ) ^ (-s)) (𝓝[≠] 1) (𝓝 0) := by
      have hc : Tendsto (fun s : ℂ ↦ (s - 1) * (delta 1 : ℂ) ^ (-s)) (𝓝[≠] 1)
          (𝓝 (((1 : ℂ) - 1) * (delta 1 : ℂ) ^ (-(1 : ℂ)))) :=
        ((continuousAt_id.sub continuousAt_const).mul
          (hd1_an 1 (mem_univ 1)).continuousAt).tendsto.mono_left nhdsWithin_le_nhds
      simpa using hc
    have hsub := h1.sub h2
    rw [hlim_val, sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [hev 1] with s hs
    change _ = (s - 1) * TauCeti.meromorphicContinuation 1 dirichletH s
    rw [hs]; dsimp [gH]; ring
  have hm1 := (hnf (mem_univ 1)).meromorphicAt
  refine ⟨h_eqOn, h_an, h_lim, ?_, ?_⟩
  · dsimp only [meroH] at h_lim ⊢
    exact hm1.meromorphicOrderAt_eq_neg_one_of_tendsto_sub_smul beta_inv_ne_zero'
      (by simpa [smul_eq_mul] using h_lim)
  · dsimp only [meroH] at h_lim ⊢
    exact TauCeti.Contour.residue_eq_of_tendsto_sub_mul hm1 h_lim

/-- `meroH` is meromorphic in normal form on `ℂ`. -/
theorem meromorphicNFOn_meroH : MeromorphicNFOn meroH univ :=
  TauCeti.meromorphicNFOn_meromorphicContinuation 1 dirichletH

/-- `meroH` agrees with `dirichletH` on `{s | 1 < \mathrm{Re}(s)}`. -/
theorem meroH_eqOn_dirichletH : EqOn meroH dirichletH {s : ℂ | 1 < s.re} := meroH_bundle.1

/-- `meroH` is analytic on `{s | 0 < \mathrm{Re}(s)} \ {1}`. -/
theorem analyticOnNhd_meroH_pos_re : AnalyticOnNhd ℂ meroH ({s : ℂ | 0 < s.re} \ {1}) :=
  meroH_bundle.2.1

/-- `(s - 1) * meroH s → β⁻¹` as `s → 1` along `𝓝[≠] 1`. -/
theorem tendsto_sub_one_mul_meroH_one :
    Tendsto (fun s : ℂ ↦ (s - 1) * meroH s) (𝓝[≠] 1) (𝓝 (beta : ℂ)⁻¹) :=
  meroH_bundle.2.2.1

/-- `meroH` has a simple pole at `s = 1`. -/
theorem meromorphicOrderAt_meroH_one : meromorphicOrderAt meroH 1 = -1 := meroH_bundle.2.2.2.1

/-- The residue of `meroH` at `s = 1` equals `β⁻¹`. -/
theorem residue_meroH_one : TauCeti.Contour.residue meroH 1 = (beta : ℂ)⁻¹ :=
  meroH_bundle.2.2.2.2

end Papers.arxiv_2106_05672
