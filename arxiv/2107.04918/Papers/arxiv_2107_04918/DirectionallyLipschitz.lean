module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James V. Burke, Qiuying Lin, "Convergence
   of the Gradient Sampling Algorithm on Directionally Lipschitz Functions", arXiv:2107.04918,
   https://arxiv.org/abs/2107.04918. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
- Authors: James V. Burke, Qiuying Lin
- Title: Convergence of the Gradient Sampling Algorithm on Directionally Lipschitz Functions
- Identifier: arXiv:2107.04918 (v1, submitted 2021-07-10)
- Source URL: https://arxiv.org/abs/2107.04918
- Copyright: Copyright (c) 2021 James V. Burke, Qiuying Lin (retained under CC BY 4.0)
- License: Creative Commons Attribution 4.0 International (CC BY 4.0)
  https://creativecommons.org/licenses/by/4.0/
  Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
- Disclaimer of warranties: Provided "as-is" without warranties or conditions of any kind
  (CC BY 4.0 Section 5).
- Adaptation notice: This Lean 4 formalization is an AI-generated adaptation of the source
  preprint; statements and proofs have been formalized and restructured for Lean 4.
- Non-endorsement: Neither the original authors nor Creative Commons endorse this adaptation.
-/

public import Papers.arxiv_2107_04918.SteepestDescentDuality

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Group.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Directionally Lipschitz Functions and Approximate Mean Value Theorem

This module formalizes Section 2.4 and the Approximate Mean Value Theorem (Section 3.1) of
Burke and Lin (`arXiv:2107.04918`):

- `IsDirectionallyLipschitzAt` and `IsDirectionallyLipschitz` (`def:DL`): directionally
  Lipschitzian functions via bounded directional difference quotients along `f`-attentive
  sequences.
- `exists_approximate_mean_value` (`thm:amvt` [BoZ05, Theorem 3.4.7]): Borwein–Zhu's
  Approximate Mean Value Theorem in finite dimensions.
- `isDirectionallyLipschitzAt_iff_isPointedCone` (`[RW98, Exercise 9.42(b)]`): equivalence between
  directional Lipschitz continuity and pointedness of `∂^∞ f(x)` for locally lsc functions.
- `IsConeAntitoneOn`, `IsConeMonotoneOn`, and
  `isDirectionallyLipschitzAt_iff_exists_coneMonotone_add_linear` (`[BBL03, Proposition 8]`):
  local decomposition `f = g + l` into a cone-monotone function and a linear functional.
- `realCubeRoot` and `jumpCubeRootFun` (`(8)`): explicit discontinuous directionally Lipschitz
  family `f_η(x) = x^{1/3} ± η` (`η ≥ 0`).
-/

public section

open Filter Set Topology
open scoped Pointwise InnerProductSpace ENNReal NNReal

namespace Papers.arxiv_2107_04918

section DirectionallyLipschitz

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-! ### Definition of Directionally Lipschitz Functions (`def:DL`) -/

/-- **Directionally Lipschitzian Function at a Point** (`def:DL` [RW98, Exercise 9.42]):
`f : H → EReal` is finite at `x` and there exist a unit vector `u` (`‖u‖ = 1`), `ε > 0`, and
`M : ℝ` such that for all `v ∈ Metric.ball u ε`, `z ∈ Metric.ball x ε` with `f z` finite and
`|(f z).toReal - (f x).toReal| < ε`, and `t ∈ Set.Ioc 0 ε`,
`f (z + t • v) ≤ (((f z).toReal + t * M : ℝ) : EReal)`. -/
@[expose]
def IsDirectionallyLipschitzAt (f : H → EReal) (x : H) : Prop :=
  f x ≠ ⊥ ∧ f x ≠ ⊤ ∧
    ∃ (u : H) (ε M : ℝ), ‖u‖ = 1 ∧ 0 < ε ∧
      ∀ ⦃v z : H⦄ ⦃t : ℝ⦄, v ∈ Metric.ball u ε → z ∈ Metric.ball x ε →
        f z ≠ ⊥ → f z ≠ ⊤ → |(f z).toReal - (f x).toReal| < ε → t ∈ Set.Ioc 0 ε →
          f (z + t • v) ≤ (((f z).toReal + t * M : ℝ) : EReal)

/-- A function `f : H → EReal` is **directionally Lipschitz** if it is directionally Lipschitz at
every point `x : H`. -/
@[expose]
def IsDirectionallyLipschitz (f : H → EReal) : Prop :=
  ∀ x : H, IsDirectionallyLipschitzAt f x

/-! ### Approximate Mean Value Theorem (`thm:amvt`) -/

private lemma hasDerivAt_norm_sq_sub_line (x₀ x y : H) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ‖x₀ - (x + s • (y - x))‖ ^ 2)
      ((-2 : ℝ) * ⟪x₀ - (x + t • (y - x)), y - x⟫_ℝ) t := by
  have hline : HasDerivAt (fun s : ℝ ↦ x₀ - (x + s • (y - x))) (-(y - x)) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ s • (y - x)) ((1 : ℝ) • (y - x)) t :=
      (hasDerivAt_id t).smul_const (y - x)
    have h2 : HasDerivAt (fun s : ℝ ↦ x + s • (y - x)) (y - x) t := by
      simpa using h1.const_add x
    simpa using h2.const_sub x₀
  have hsq : HasFDerivAt (fun w : H ↦ ‖w‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ (x₀ - (x + t • (y - x)))) (x₀ - (x + t • (y - x))) := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    set w₀ : H := x₀ - (x + t • (y - x))
    have heq : (fun h : H ↦ ‖w₀ + h‖ ^ 2 - ‖w₀‖ ^ 2 - ((2 : ℝ) • innerSL ℝ w₀) h) =
        fun h : H ↦ ‖h‖ ^ 2 := by
      ext h
      rw [norm_add_sq_real]
      simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, smul_eq_mul]
      ring
    simp_rw [heq]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : H) hc] with h hh
    rw [Metric.mem_ball, dist_zero_right] at hh
    rw [Real.norm_of_nonneg (sq_nonneg _), sq]
    exact mul_le_mul_of_nonneg_right hh.le (norm_nonneg h)
  have hcomp := hsq.comp_hasDerivAt t hline
  convert hcomp using 1
  · rfl
  · simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, inner_neg_right, smul_eq_mul]
    ring

private lemma hasDerivAt_min_sub_sq (θ t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (min (s - θ) 0) ^ 2) (2 * min (t - θ) 0) t := by
  rcases lt_trichotomy t θ with hlt | rfl | hgt
  · have hlin : HasDerivAt (fun s : ℝ ↦ (s - θ) ^ 2) (2 * (t - θ)) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ (s - θ) ^ 2) ((2 : ℕ) * (t - θ) ^ (2 - 1) * 1) t :=
        ((hasDerivAt_id t).sub_const θ).pow 2
      convert h1 using 1; norm_num
    have hev : (fun s : ℝ ↦ (min (s - θ) 0) ^ 2) =ᶠ[𝓝 t] fun s ↦ (s - θ) ^ 2 := by
      filter_upwards [Iio_mem_nhds hlt] with s hs
      rw [min_eq_left (sub_nonpos.2 hs.le)]
    rw [min_eq_left (sub_nonpos.2 hlt.le)]
    exact hlin.congr_of_eventuallyEq hev
  · rw [sub_self, min_self, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    refine squeeze_zero_norm (fun s ↦ ?_)
      (by simpa using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
    rw [Real.norm_eq_abs, smul_eq_mul, add_sub_cancel_left, sub_self, min_self,
      zero_pow (by norm_num : 2 ≠ 0), sub_zero, abs_mul, abs_inv, abs_sq]
    rcases le_or_gt s 0 with hs | hs
    · rw [min_eq_left hs, sq, ← mul_assoc, mul_comm (|s|⁻¹), mul_assoc]
      by_cases hs0 : s = 0
      · simp [hs0]
      · rw [abs_of_neg (lt_of_le_of_ne hs hs0)]; field_simp; exact le_rfl
    · simp [min_eq_right hs.le]
  · have hlin : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) 0 t := hasDerivAt_const t 0
    have hev : (fun s : ℝ ↦ (min (s - θ) 0) ^ 2) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hgt] with s hs
      rw [min_eq_right (sub_nonneg.2 hs.le), sq, mul_zero]
    rw [min_eq_right (sub_nonneg.2 hgt.le), mul_zero]
    exact hlin.congr_of_eventuallyEq hev

private lemma exists_amvt_penalty_seq [FiniteDimensional ℝ H]
    {f : H → ℝ} (hf_lsc : LowerSemicontinuous f) {x y : H} {r θ : ℝ}
    (hθ_ico : θ ∈ Set.Ico (0 : ℝ) 1)
    (hθ_min_all : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      f (x + θ • (y - x)) - θ * r ≤ f (x + t • (y - x)) - t * r)
    (hψ_gt_of_gt : ∀ t ∈ Set.Ioc θ 1,
      f (x + θ • (y - x)) - θ * r < f (x + t • (y - x)) - t * r) :
    ∃ (pk : ℕ → H × ℝ),
      (∀ k, (pk k).1 ∈ Metric.closedBall x (‖y - x‖ + 2) ∧ (pk k).2 ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ k (z : H) (t : ℝ), z ∈ Metric.closedBall x (‖y - x‖ + 2) → t ∈ Set.Icc (0 : ℝ) 1 →
        f (pk k).1 - (pk k).2 * r + (k : ℝ) * ‖(pk k).1 - (x + (pk k).2 • (y - x))‖ ^ 2 +
          (min ((pk k).2 - θ) 0) ^ 2 - (1 / ((k : ℝ) + 1)) * (pk k).2 ≤
        f z - t * r + (k : ℝ) * ‖z - (x + t • (y - x))‖ ^ 2 +
          (min (t - θ) 0) ^ 2 - (1 / ((k : ℝ) + 1)) * t) ∧
      Tendsto (fun k ↦ (pk k).2) atTop (𝓝 θ) ∧
      Tendsto (fun k ↦ (pk k).1) atTop (𝓝 (x + θ • (y - x))) ∧
      Tendsto (fun k ↦ f (pk k).1) atTop (𝓝 (f (x + θ • (y - x)))) ∧
      Tendsto (fun k : ℕ ↦ (k : ℝ) * ‖(pk k).1 - (x + (pk k).2 • (y - x))‖ ^ 2) atTop (𝓝 0) := by
  let xhat : H := x + θ • (y - x)
  let ψ : ℝ → ℝ := fun t ↦ f (x + t • (y - x)) - t * r
  let K₀ : Set (H × ℝ) := Metric.closedBall x (‖y - x‖ + 2) ×ˢ Set.Icc (0 : ℝ) 1
  have hK₀_comp : IsCompact K₀ :=
    (isCompact_closedBall x (‖y - x‖ + 2)).prod isCompact_Icc
  let p₀ : H × ℝ := (xhat, θ)
  have hp₀_mem : p₀ ∈ K₀ := by
    refine ⟨?_, ⟨hθ_ico.1, hθ_ico.2.le⟩⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    dsimp [p₀, xhat]
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hθ_ico.1]
    nlinarith [norm_nonneg (y - x), hθ_ico.2]
  let W : ℕ → H × ℝ → ℝ := fun k p ↦
    f p.1 - p.2 * r +
      (k : ℝ) * ‖p.1 - (x + p.2 • (y - x))‖ ^ 2 +
      (min (p.2 - θ) 0) ^ 2 - (1 / ((k : ℝ) + 1)) * p.2
  have hW_lsc (k : ℕ) : LowerSemicontinuous (W k) := by
    have hp1 : Continuous (fun p : H × ℝ ↦ -p.2 * r) := continuous_snd.neg.mul continuous_const
    have hp2 : Continuous (fun p : H × ℝ ↦ (k : ℝ) * ‖p.1 - (x + p.2 • (y - x))‖ ^ 2) :=
      continuous_const.mul ((continuous_fst.sub (continuous_const.add
        (continuous_snd.smul continuous_const))).norm.pow 2)
    have hp3 : Continuous (fun p : H × ℝ ↦ (min (p.2 - θ) 0) ^ 2) :=
      ((continuous_snd.sub continuous_const).min continuous_const).pow 2
    have hp4 : Continuous (fun p : H × ℝ ↦ (1 / ((k : ℝ) + 1)) * p.2) :=
      continuous_const.mul continuous_snd
    simpa [W, sub_eq_add_neg, add_assoc] using
      (hf_lsc.comp continuous_fst).add (((hp1.add (hp2.add hp3)).sub hp4).lowerSemicontinuous)
  choose pk hpk_mem hpk_min using fun k : ℕ ↦
    ((hW_lsc k).lowerSemicontinuousOn K₀).exists_isMinOn ⟨p₀, hp₀_mem⟩ hK₀_comp
  let xk : ℕ → H := fun k ↦ (pk k).1
  let tk : ℕ → ℝ := fun k ↦ (pk k).2
  have hW_le (k : ℕ) : W k (pk k) ≤ ψ θ := by
    have hWp₀ : W k p₀ ≤ ψ θ := by
      dsimp [W, p₀, xhat, ψ]
      have hnn : 0 ≤ (1 / ((k : ℝ) + 1)) * θ := mul_nonneg (by positivity) hθ_ico.1
      simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero, add_zero, min_self, one_div] at hnn ⊢
      linarith
    exact (hpk_min k hp₀_mem).trans hWp₀
  obtain ⟨mf, hmf_le⟩ : ∃ mf : ℝ, ∀ z ∈ Metric.closedBall x (‖y - x‖ + 2), mf ≤ f z := by
    obtain ⟨zm, _, hzm⟩ := (hf_lsc.lowerSemicontinuousOn _).exists_isMinOn
      ⟨x, Metric.mem_closedBall_self (by positivity)⟩ (isCompact_closedBall x (‖y - x‖ + 2))
    exact ⟨f zm, fun z hz ↦ hzm hz⟩
  have hdist_line_zero : Tendsto (fun k ↦ ‖xk k - (x + tk k • (y - x))‖) atTop (𝓝 0) := by
    have hsq_lim : Tendsto (fun k ↦ ‖xk k - (x + tk k • (y - x))‖ ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (eventually_atTop.2 ⟨1, fun k hk ↦ ?_⟩)
        ((tendsto_const_nhds (x := ψ θ - mf + |r| + 1)).div_atTop tendsto_natCast_atTop_atTop)
      have h1 := hW_le k; dsimp [W] at h1
      have hmf := hmf_le (xk k) (hpk_mem k).1
      have hr_bd : tk k * r ≤ |r| := by
        calc tk k * r ≤ tk k * |r| := mul_le_mul_of_nonneg_left (le_abs_self r) (hpk_mem k).2.1
          _ ≤ 1 * |r| := mul_le_mul_of_nonneg_right (hpk_mem k).2.2 (abs_nonneg r)
          _ = |r| := one_mul _
      have hnn2 : 0 ≤ (min (tk k - θ) 0) ^ 2 := sq_nonneg _
      have htk_le1 : (1 / ((k : ℝ) + 1)) * tk k ≤ 1 := by
        calc (1 / ((k : ℝ) + 1)) * tk k ≤ 1 * 1 :=
              mul_le_mul (div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
                (by positivity)) (hpk_mem k).2.2 (hpk_mem k).2.1 zero_le_one
          _ = 1 := one_mul 1
      have hprod : (k : ℝ) * ‖xk k - (x + tk k • (y - x))‖ ^ 2 ≤ ψ θ - mf + |r| + 1 := by
        dsimp [xk, tk] at hmf hr_bd htk_le1 ⊢; linarith
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 (by omega)
      rw [le_div_iff₀' hk_pos]
      exact hprod
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
      (Real.continuous_sqrt.tendsto 0).comp hsq_lim
  let U : ℝ := ψ θ + |r| + 1
  have hfxk_mem : ∀ k : ℕ, f (xk k) ∈ Set.Icc mf U := by
    intro k
    refine ⟨hmf_le _ (hpk_mem k).1, ?_⟩
    have h := hW_le k; dsimp [W] at h
    have hnn1 : 0 ≤ (k : ℝ) * ‖(pk k).1 - (x + (pk k).2 • (y - x))‖ ^ 2 := by positivity
    have hnn2 : 0 ≤ (min ((pk k).2 - θ) 0) ^ 2 := sq_nonneg _
    have hr_bd : (pk k).2 * r ≤ |r| := by
      calc (pk k).2 * r ≤ (pk k).2 * |r| :=
            mul_le_mul_of_nonneg_left (le_abs_self r) (hpk_mem k).2.1
        _ ≤ 1 * |r| := mul_le_mul_of_nonneg_right (hpk_mem k).2.2 (abs_nonneg r)
        _ = |r| := one_mul _
    have hinv_le : (1 / ((k : ℝ) + 1)) * (pk k).2 ≤ 1 := by
      calc (1 / ((k : ℝ) + 1)) * (pk k).2
          ≤ 1 * 1 := mul_le_mul
            (div_le_one_of_le₀ (by have := Nat.cast_nonneg (α := ℝ) k; linarith) (by positivity))
            (hpk_mem k).2.2 (hpk_mem k).2.1 zero_le_one
        _ = 1 := one_mul 1
    dsimp [xk, tk, U] at *; linarith
  have htk_lim : Tendsto tk atTop (𝓝 θ) := by
    refine tendsto_of_subseq_tendsto fun φ hφ ↦ ?_
    obtain ⟨tbar, htbar_mem, ψ', hψ', ht_sub⟩ :=
      isCompact_Icc.tendsto_subseq fun k ↦ (hpk_mem (φ k)).2
    obtain ⟨fbar, _, ψ'', hψ'', hf_sub⟩ :=
      isCompact_Icc.tendsto_subseq fun k ↦ hfxk_mem (φ (ψ' k))
    let ns : ℕ → ℕ := fun k ↦ φ (ψ' (ψ'' k))
    have hns_top : Tendsto ns atTop atTop := hφ.comp (StrictMono.tendsto_atTop (hψ'.comp hψ''))
    have ht_sub2 : Tendsto (fun k ↦ tk (ns k)) atTop (𝓝 tbar) :=
      ht_sub.comp (StrictMono.tendsto_atTop hψ'')
    have hx_sub : Tendsto (fun k ↦ xk (ns k)) atTop (𝓝 (x + tbar • (y - x))) := by
      have hc_lim : Tendsto (fun k ↦ x + tk (ns k) • (y - x)) atTop
          (𝓝 (x + tbar • (y - x))) :=
        tendsto_const_nhds.add (ht_sub2.smul tendsto_const_nhds)
      have heq : (fun k ↦ xk (ns k)) =
          fun k ↦ (xk (ns k) - (x + tk (ns k) • (y - x))) + (x + tk (ns k) • (y - x)) := by
        ext k; abel
      rw [heq]
      simpa using (tendsto_zero_iff_norm_tendsto_zero.2
        (hdist_line_zero.comp hns_top)).add hc_lim
    have hf_ge : f (x + tbar • (y - x)) ≤ fbar := by
      by_contra hlt; push Not at hlt
      let mid : ℝ := (f (x + tbar • (y - x)) + fbar) / 2
      have hmid_lt : mid < f (x + tbar • (y - x)) := by dsimp [mid]; linarith
      have hmid_gt : fbar < mid := by dsimp [mid]; linarith
      obtain ⟨N, hN⟩ := eventually_atTop.1
        ((hx_sub.eventually (hf_lsc _ mid hmid_lt)).and (hf_sub.eventually (Iio_mem_nhds hmid_gt)))
      exact not_lt_of_ge (hN N le_rfl).1.le (hN N le_rfl).2
    have hlim_rt : Tendsto (fun k ↦ -tk (ns k) * r +
        (min (tk (ns k) - θ) 0) ^ 2 - (1 / (((ns k : ℕ) : ℝ) + 1)) * tk (ns k))
        atTop (𝓝 (-tbar * r + (min (tbar - θ) 0) ^ 2)) := by
      have h1 := ((ht_sub2.neg.mul (tendsto_const_nhds (x := r))).add
        (((ht_sub2.sub (tendsto_const_nhds (x := θ))).min
          (tendsto_const_nhds (x := (0 : ℝ)))).pow 2)).sub
        ((tendsto_one_div_add_atTop_nhds_zero_nat.comp hns_top).mul ht_sub2)
      simpa using h1
    have hsub_le (k : ℕ) : f (xk (ns k)) + (-tk (ns k) * r +
        (min (tk (ns k) - θ) 0) ^ 2 - (1 / (((ns k : ℕ) : ℝ) + 1)) * tk (ns k)) ≤ ψ θ := by
      have h1 := hW_le (ns k); dsimp [W, xk, tk] at h1 ⊢
      have hnn : 0 ≤ ((ns k : ℕ) : ℝ) *
          ‖(pk (ns k)).1 - (x + (pk (ns k)).2 • (y - x))‖ ^ 2 := by positivity
      linarith
    have hle_ψθ := le_of_tendsto' (hf_sub.add hlim_rt) hsub_le
    have hψ_ge : ψ θ ≤ ψ tbar := hθ_min_all tbar htbar_mem
    dsimp [ψ] at hψ_ge
    have hmin0 : min (tbar - θ) 0 = 0 := (sq_nonpos_iff _).1 (by linarith)
    have htbar_ge : θ ≤ tbar := sub_nonneg.1 (min_eq_right_iff.1 hmin0)
    have htbar_le : tbar ≤ θ := by
      by_contra hgt; push Not at hgt
      have hstrict := hψ_gt_of_gt tbar ⟨hgt, htbar_mem.2⟩
      linarith [sq_nonneg (min (tbar - θ) 0)]
    have ht_sub3 : Tendsto (fun n ↦ tk (φ ((ψ' ∘ ψ'') n))) atTop (𝓝 θ) := by
      rw [le_antisymm htbar_le htbar_ge] at ht_sub2
      exact ht_sub2
    exact Exists.intro (ψ' ∘ ψ'') ht_sub3
  have hxk_lim : Tendsto xk atTop (𝓝 xhat) := by
    have hc_lim : Tendsto (fun k ↦ x + tk k • (y - x)) atTop (𝓝 xhat) := by
      dsimp [xhat]; exact tendsto_const_nhds.add (htk_lim.smul tendsto_const_nhds)
    have heq : xk = fun k ↦ (xk k - (x + tk k • (y - x))) + (x + tk k • (y - x)) := by ext k; abel
    rw [heq]; simpa using (tendsto_zero_iff_norm_tendsto_zero.2 hdist_line_zero).add hc_lim
  have hfxk_lim : Tendsto (fun k ↦ f (xk k)) atTop (𝓝 (f xhat)) := by
    refine tendsto_of_subseq_tendsto fun φ hφ ↦ ?_
    obtain ⟨fbar, _, ψ', hψ', hf_sub⟩ := isCompact_Icc.tendsto_subseq fun k ↦ hfxk_mem (φ k)
    have hlim_ge : f xhat ≤ fbar := by
      by_contra hlt; push Not at hlt
      let mid : ℝ := (f xhat + fbar) / 2
      have hmid_lt : mid < f xhat := by dsimp [mid]; linarith
      have hmid_gt : fbar < mid := by dsimp [mid]; linarith
      obtain ⟨N, hN⟩ := eventually_atTop.1
        (((hxk_lim.comp (hφ.comp (StrictMono.tendsto_atTop hψ'))).eventually
          (hf_lsc xhat mid hmid_lt)).and
          (hf_sub.eventually (Iio_mem_nhds hmid_gt)))
      exact not_lt_of_ge (hN N le_rfl).1.le (hN N le_rfl).2
    have hlim_le : fbar ≤ f xhat := by
      have hlim_comb := hf_sub.add (((htk_lim.comp (hφ.comp (StrictMono.tendsto_atTop hψ'))).neg.mul
        (tendsto_const_nhds (x := r))).sub
        ((tendsto_one_div_add_atTop_nhds_zero_nat.comp (hφ.comp (StrictMono.tendsto_atTop hψ'))).mul
          (htk_lim.comp (hφ.comp (StrictMono.tendsto_atTop hψ')))))
      have hbd : ∀ k : ℕ, f (xk (φ (ψ' k))) +
          (-tk (φ (ψ' k)) * r - (1 / (((φ (ψ' k) : ℕ) : ℝ) + 1)) * tk (φ (ψ' k))) ≤ ψ θ := by
        intro k
        have h := hW_le (φ (ψ' k)); dsimp [W, xk, tk] at h
        have hnn1 : 0 ≤ ((φ (ψ' k) : ℕ) : ℝ) *
            ‖xk (φ (ψ' k)) - (x + tk (φ (ψ' k)) • (y - x))‖ ^ 2 := by positivity
        have hnn2 : 0 ≤ (min (tk (φ (ψ' k)) - θ) 0) ^ 2 := sq_nonneg _
        dsimp [xk, tk] at hnn1 hnn2; linarith
      have hle := le_of_tendsto' hlim_comb hbd
      dsimp [ψ, xhat] at hle ⊢; linarith
    have hf_sub3 : Tendsto (fun n ↦ f (xk (φ (ψ' n)))) atTop (𝓝 (f xhat)) := by
      rw [le_antisymm hlim_le hlim_ge] at hf_sub
      exact hf_sub
    exact Exists.intro ψ' hf_sub3
  have hk_sq_lim :
      Tendsto (fun k : ℕ ↦ (k : ℝ) * ‖xk k - (x + tk k • (y - x))‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero
      (g := fun k : ℕ ↦ ψ θ - f (xk k) + tk k * r + (1 / ((k : ℝ) + 1)) * tk k)
      (fun k ↦ by positivity) (fun k ↦ ?_) ?_
    · have h := hW_le k; dsimp [W] at h
      have hnn : 0 ≤ (min ((pk k).2 - θ) 0) ^ 2 := sq_nonneg _
      dsimp [xk, tk]; linarith
    · have hlim := (((tendsto_const_nhds (x := ψ θ)).sub hfxk_lim).add
        (htk_lim.mul (tendsto_const_nhds (x := r)))).add
        (tendsto_one_div_add_atTop_nhds_zero_nat.mul htk_lim)
      have heq0 : ψ θ - f xhat + θ * r + 0 * θ = 0 := by dsimp [ψ, xhat]; ring
      rwa [heq0] at hlim
  exact ⟨pk, hpk_mem, fun k z t hz ht ↦ hpk_min k (⟨hz, ht⟩ : (z, t) ∈ K₀),
    htk_lim, hxk_lim, hfxk_lim, hk_sq_lim⟩

/-- **Approximate Mean Value Theorem** (`thm:amvt` [BoZ05, Theorem 3.4.7]): let `φ : H → EReal`
be lower semicontinuous with `∀ z, φ z ≠ ⊥` on a finite-dimensional Hilbert space `H`, and let
`x ≠ y`, `φ x ≠ ⊤`, and `r : ℝ` satisfy `(((φ x).toReal + r : ℝ) : EReal) < φ y`. Then there
exists `xhat ∈ [x, y)` (`∃ θ ∈ Set.Ico (0 : ℝ) 1, xhat = (1 - θ) • x + θ • y`) such that for all
`ε > 0`, there exist `xtilde : H` and `vtilde ∈ innerFrechetSubdiff φ xtilde` with
`‖xtilde - xhat‖ < ε`, `|(φ xtilde).toReal - (φ xhat).toReal| < ε`,
`⟪vtilde, xhat - xtilde⟫_ℝ > -ε`, `⟪vtilde, y - x⟫_ℝ > r`, and
`φ xtilde ≤ (((φ x).toReal + |r| + ε : ℝ) : EReal)`. -/
theorem exists_approximate_mean_value [FiniteDimensional ℝ H]
    {φ : H → EReal} (hφ_lsc : LowerSemicontinuous φ) (hφ_bot : ∀ z : H, φ z ≠ ⊥)
    {x y : H} (_hxy : x ≠ y) (hx_top : φ x ≠ ⊤) {r : ℝ}
    (hr : (((φ x).toReal + r : ℝ) : EReal) < φ y) :
    ∃ (θ : ℝ) (_ : θ ∈ Set.Ico (0 : ℝ) 1),
      ∀ {ε : ℝ}, 0 < ε → ∃ (xtilde vtilde : H),
        vtilde ∈ VariationalAnalysis.innerFrechetSubdiff φ xtilde ∧
        ‖xtilde - ((1 - θ) • x + θ • y)‖ < ε ∧
        |(φ xtilde).toReal - (φ ((1 - θ) • x + θ • y)).toReal| < ε ∧
        -ε < ⟪vtilde, ((1 - θ) • x + θ • y) - xtilde⟫_ℝ ∧
        r < ⟪vtilde, y - x⟫_ℝ ∧
        φ xtilde ≤ (((φ x).toReal + |r| + ε : ℝ) : EReal) := by
  let M : ℝ := (φ x).toReal + |r| + 1
  let f : H → ℝ := fun z ↦ (min (φ z) (M : EReal)).toReal
  have hf_coe (z : H) : (f z : EReal) = min (φ z) (M : EReal) :=
    EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top M) (min_le_right _ _))
      (lt_min (bot_lt_iff_ne_bot.2 (hφ_bot z)) (EReal.bot_lt_coe M)).ne'
  have hf_eq_of_lt {z : H} (hz : f z < M) : φ z = (f z : EReal) := by
    have hlt : φ z < (M : EReal) := by
      by_contra hge; push Not at hge
      have hmin : min (φ z) (M : EReal) = (M : EReal) := min_eq_right hge
      rw [← hf_coe z, EReal.coe_eq_coe_iff] at hmin; linarith
    rw [hf_coe z, min_eq_left hlt.le]
  have hf_lsc : LowerSemicontinuous f := by
    intro z a ha
    have hM_lsc : LowerSemicontinuous (fun _ : H ↦ (M : EReal)) :=
      fun _ _ h ↦ Eventually.of_forall fun _ ↦ h
    have h1 := (hφ_lsc.inf hM_lsc) z (a : EReal)
      (by simp only [gt_iff_lt, ← hf_coe z, EReal.coe_lt_coe_iff]; exact ha)
    filter_upwards [h1] with w hw
    simp only [gt_iff_lt, ← hf_coe w, EReal.coe_lt_coe_iff] at hw
    exact hw
  have hfx : f x = (φ x).toReal := by
    have hle : φ x ≤ (M : EReal) := by
      rw [← EReal.coe_toReal hx_top (hφ_bot x), EReal.coe_le_coe_iff]
      dsimp [M]; linarith [abs_nonneg r]
    rw [← EReal.coe_eq_coe_iff, hf_coe x, min_eq_left hle, EReal.coe_toReal hx_top (hφ_bot x)]
  have hfy : f x + r < f y := by
    rw [hfx, ← EReal.coe_lt_coe_iff, hf_coe y]
    exact lt_min hr (EReal.coe_lt_coe_iff.2 (by dsimp [M]; linarith [le_abs_self r]))
  let ψ : ℝ → ℝ := fun t ↦ f (x + t • (y - x)) - t * r
  have hψ_lsc : LowerSemicontinuous ψ :=
    (hf_lsc.comp (continuous_const.add (continuous_id.smul continuous_const))).add
      (continuous_id.mul continuous_const).neg.lowerSemicontinuous
  have hψ0 : ψ 0 = f x := by simp [ψ]
  have hψ1 : ψ 0 < ψ 1 := by
    have h1 : ψ 1 = f y - r := by simp [ψ]
    linarith
  obtain ⟨t₀, ht₀_mem, ht₀_min⟩ :=
    (hψ_lsc.lowerSemicontinuousOn (Set.Icc 0 1)).exists_isMinOn
      ⟨(0 : ℝ), left_mem_Icc.2 zero_le_one⟩ isCompact_Icc
  let S : Set ℝ := Set.Icc 0 1 ∩ {t : ℝ | ψ t ≤ ψ t₀}
  have hS_closed : IsClosed S := isClosed_Icc.inter (hψ_lsc.isClosed_preimage (ψ t₀))
  have hS_comp : IsCompact S := isCompact_Icc.of_isClosed_subset hS_closed inter_subset_left
  have hS_ne : S.Nonempty := ⟨t₀, ht₀_mem, (le_rfl : ψ t₀ ≤ ψ t₀)⟩
  let θ : ℝ := sSup S
  have hθ_memS : θ ∈ S := hS_comp.sSup_mem hS_ne
  have hθ_lt1 : θ < 1 := by
    refine lt_of_le_of_ne hθ_memS.1.2 fun h1 ↦ ?_
    have hle : ψ 1 ≤ ψ t₀ := h1 ▸ hθ_memS.2
    have h0le : ψ t₀ ≤ ψ 0 := ht₀_min (left_mem_Icc.2 zero_le_one)
    linarith
  have hθ_ico : θ ∈ Set.Ico (0 : ℝ) 1 := ⟨hθ_memS.1.1, hθ_lt1⟩
  have hθ_min_all : ∀ t ∈ Set.Icc (0 : ℝ) 1, ψ θ ≤ ψ t := fun t ht ↦
    hθ_memS.2.trans (ht₀_min ht)
  have hψ_gt_of_gt : ∀ t ∈ Set.Ioc θ 1, ψ θ < ψ t := by
    intro t ht
    by_contra hle; push Not at hle
    have htS : t ∈ S := ⟨⟨hθ_ico.1.trans ht.1.le, ht.2⟩, hle.trans hθ_memS.2⟩
    exact not_lt_of_ge (le_csSup hS_comp.bddAbove htS) ht.1
  refine ⟨θ, hθ_ico, fun {ε} hε ↦ ?_⟩
  let xhat : H := (1 - θ) • x + θ • y
  have hxhat_eq : xhat = x + θ • (y - x) := by dsimp [xhat]; module
  have hfxhat_ltM : f xhat < M := by
    have h1 : ψ θ ≤ ψ 0 := hθ_min_all 0 (left_mem_Icc.2 zero_le_one)
    dsimp [ψ] at h1
    rw [← hxhat_eq, zero_smul, add_zero, zero_mul, sub_zero, hfx] at h1
    have hθr : θ * r ≤ |r| := by
      calc θ * r ≤ θ * |r| := mul_le_mul_of_nonneg_left (le_abs_self r) hθ_ico.1
        _ ≤ 1 * |r| := mul_le_mul_of_nonneg_right hθ_ico.2.le (abs_nonneg r)
        _ = |r| := one_mul _
    dsimp [M]; linarith
  have hφxhat_eq : φ xhat = (f xhat : EReal) := hf_eq_of_lt hfxhat_ltM
  obtain ⟨pk, hpk_mem, hpk_min, htk_lim, hxk_lim_raw, hfxk_lim_raw, hk_sq_lim⟩ :=
    exists_amvt_penalty_seq hf_lsc hθ_ico hθ_min_all hψ_gt_of_gt
  let xk : ℕ → H := fun k ↦ (pk k).1
  let tk : ℕ → ℝ := fun k ↦ (pk k).2
  have hxk_lim : Tendsto xk atTop (𝓝 xhat) := by rwa [hxhat_eq]
  have hfxk_lim : Tendsto (fun k ↦ f (xk k)) atTop (𝓝 (f xhat)) := by rwa [hxhat_eq]
  have hxhat_ball : xhat ∈ Metric.ball x (‖y - x‖ + 1) := by
    rw [Metric.mem_ball, dist_eq_norm, hxhat_eq, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hθ_ico.1]
    nlinarith [norm_nonneg (y - x), hθ_ico.2]
  have hxk_sub0 : Tendsto (fun k ↦ ‖xk k - xhat‖) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.1
      (by simpa using hxk_lim.sub (tendsto_const_nhds (x := xhat)))
  have hfxk_sub0 : Tendsto (fun k ↦ |f (xk k) - f xhat|) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.1
      (by simpa using hfxk_lim.sub (tendsto_const_nhds (x := f xhat)))
  have htk_sub0 : Tendsto (fun k ↦ |tk k - θ|) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.1
      (by simpa using htk_lim.sub (tendsto_const_nhds (x := θ)))
  have hev_all :=
    ((hxk_lim.eventually (Metric.isOpen_ball.mem_nhds hxhat_ball)).and
    ((htk_lim.eventually (Iio_mem_nhds hθ_lt1)).and
    ((hxk_sub0.eventually (Iio_mem_nhds hε)).and
    ((hfxk_sub0.eventually (Iio_mem_nhds hε)).and
    ((hk_sq_lim.eventually (Iio_mem_nhds (by positivity : 0 < ε / 4))).and
    ((htk_sub0.eventually (Iio_mem_nhds (by positivity : 0 < ε / (2 * (|r| + 3))))).and
    ((hfxk_lim.eventually (Iio_mem_nhds hfxhat_ltM)).and
    ((tendsto_one_div_add_atTop_nhds_zero_nat.eventually
      (Iio_mem_nhds (by positivity : 0 < ε / 4)))))))))))
  obtain ⟨k, hball_k, htk1_k, hxdist_k, hfdist_k, hksq_k, htk_small_k, hfkM_k, hinv_k⟩ :=
    hev_all.exists
  let ck : H := x + tk k • (y - x)
  let vk : H := (-2 * (k : ℝ)) • (xk k - ck)
  have hvk_reg : vk ∈ VariationalAnalysis.innerFrechetSubdiff φ (xk k) := by
    rw [VariationalAnalysis.mem_innerFrechetSubdiff_iff, VariationalAnalysis.mem_frechetSubdiff_iff]
    refine ⟨hφ_bot (xk k), by rw [hf_eq_of_lt hfkM_k]; exact EReal.coe_ne_top _, fun ε₀ hε₀ ↦ ?_⟩
    obtain ⟨ρ₀, hρ₀, hρ₀_ball⟩ := Metric.mem_nhds_iff.1 (Metric.isOpen_ball.mem_nhds hball_k)
    filter_upwards [Metric.ball_mem_nhds (xk k)
      (lt_min hρ₀ (by positivity : 0 < ε₀ / (2 * ((k : ℝ) + 1))))] with z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have hz_in_K₀ : (z, tk k) ∈ Metric.closedBall x (‖y - x‖ + 2) ×ˢ Set.Icc (0 : ℝ) 1 :=
      ⟨Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith)
        (hρ₀_ball (Metric.mem_ball.2
          (by rw [dist_eq_norm]; exact lt_of_lt_of_le hz (min_le_left _ _))))), (hpk_mem k).2⟩
    have hmin_z := hpk_min k z (tk k) hz_in_K₀.1 hz_in_K₀.2
    change f (xk k) - tk k * r + (k : ℝ) * ‖xk k - ck‖ ^ 2 +
      (min (tk k - θ) 0) ^ 2 - (1 / ((k : ℝ) + 1)) * tk k ≤
      f z - tk k * r + (k : ℝ) * ‖z - ck‖ ^ 2 +
      (min (tk k - θ) 0) ^ 2 - (1 / ((k : ℝ) + 1)) * tk k at hmin_z
    have hsq_exp :
        ‖z - ck‖ ^ 2 = ‖xk k - ck‖ ^ 2 + 2 * ⟪xk k - ck, z - xk k⟫_ℝ + ‖z - xk k‖ ^ 2 := by
      have hdecomp : z - ck = (xk k - ck) + (z - xk k) := by abel
      rw [hdecomp, norm_add_sq_real]
    have hfk_eq : (φ (xk k)).toReal = f (xk k) := by rw [hf_eq_of_lt hfkM_k, EReal.toReal_coe]
    have hvk_inner : innerSL ℝ vk (z - xk k) = -2 * (k : ℝ) * ⟪xk k - ck, z - xk k⟫_ℝ := by
      simp only [vk, innerSL_apply_apply, real_inner_smul_left]
    have hquad_le : (k : ℝ) * ‖z - xk k‖ ^ 2 ≤ ε₀ * ‖z - xk k‖ := by
      have hz_le : ‖z - xk k‖ ≤ ε₀ / (2 * ((k : ℝ) + 1)) := hz.le.trans (min_le_right _ _)
      have h1 : (k : ℝ) * ‖z - xk k‖ ≤ ε₀ := by
        calc (k : ℝ) * ‖z - xk k‖ ≤ ((k : ℝ) + 1) * (ε₀ / (2 * ((k : ℝ) + 1))) := by
              nlinarith [norm_nonneg (z - xk k), Nat.cast_nonneg (α := ℝ) k]
          _ = ε₀ / 2 := by field_simp
          _ ≤ ε₀ := half_le_self hε₀.le
      calc (k : ℝ) * ‖z - xk k‖ ^ 2 = ((k : ℝ) * ‖z - xk k‖) * ‖z - xk k‖ := by ring
        _ ≤ ε₀ * ‖z - xk k‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    calc (((φ (xk k)).toReal + innerSL ℝ vk (z - xk k) - ε₀ * ‖z - xk k‖ : ℝ) : EReal)
        = ((f (xk k) + innerSL ℝ vk (z - xk k) - ε₀ * ‖z - xk k‖ : ℝ) : EReal) := by rw [hfk_eq]
      _ ≤ (f z : EReal) := EReal.coe_le_coe_iff.2
          (by rw [hvk_inner]; rw [hsq_exp] at hmin_z; nlinarith [Nat.cast_nonneg (α := ℝ) k])
      _ ≤ φ z := by rw [hf_coe z]; exact min_le_left _ _
  let g : ℝ → ℝ := fun s ↦ -(tk k + s) * r +
    (k : ℝ) * ‖xk k - (x + (tk k + s) • (y - x))‖ ^ 2 +
    (min (tk k + s - θ) 0) ^ 2 - (1 / ((k : ℝ) + 1)) * (tk k + s)
  have hg_deriv : HasDerivAt g
      (-r + (k : ℝ) * ((-2 : ℝ) * ⟪xk k - ck, y - x⟫_ℝ) +
        2 * min (tk k - θ) 0 - 1 / ((k : ℝ) + 1)) 0 := by
    have h1 : HasDerivAt (fun s : ℝ ↦ -(tk k + s) * r) (-r) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).const_add (tk k)).neg.mul_const r)
    have h2 : HasDerivAt (fun s : ℝ ↦ ‖xk k - (x + (tk k + s) • (y - x))‖ ^ 2)
        ((-2 : ℝ) * ⟪xk k - ck, y - x⟫_ℝ) 0 := by
      have hcomp := (hasDerivAt_norm_sq_sub_line (xk k) x y (tk k + 0)).comp 0
        ((hasDerivAt_id (0 : ℝ)).const_add (tk k))
      simpa [Function.comp_def, ck] using hcomp
    have h3 : HasDerivAt (fun s : ℝ ↦ (min (tk k + s - θ) 0) ^ 2) (2 * min (tk k - θ) 0) 0 := by
      have hlin : HasDerivAt (fun s : ℝ ↦ tk k + s) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add (tk k)
      have hcomp := (hasDerivAt_min_sub_sq θ (tk k + 0)).comp 0 hlin
      simpa [Function.comp_def] using hcomp
    have h4 : HasDerivAt (fun s : ℝ ↦ (1 / ((k : ℝ) + 1)) * (tk k + s)) (1 / ((k : ℝ) + 1)) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).const_add (tk k)).const_mul (1 / ((k : ℝ) + 1)))
    exact ((h1.add (h2.const_mul (k : ℝ))).add h3).sub h4
  have hinner_eq : ⟪vk, y - x⟫_ℝ = (k : ℝ) * ((-2 : ℝ) * ⟪xk k - ck, y - x⟫_ℝ) := by
    simp only [vk, real_inner_smul_left]; ring
  have hderiv_nn : 0 ≤ -r + (k : ℝ) * ((-2 : ℝ) * ⟪xk k - ck, y - x⟫_ℝ) +
      2 * min (tk k - θ) 0 - 1 / ((k : ℝ) + 1) := by
    have hmono : (𝓝[>] (0 : ℝ)) ≤ 𝓝[≠] (0 : ℝ) :=
      nhdsWithin_mono (0 : ℝ) fun _ (h : 0 < _) ↦ h.ne'
    have hslope : Tendsto (fun s : ℝ ↦ s⁻¹ • (g s - g 0)) (𝓝[>] 0)
        (𝓝 (-r + (k : ℝ) * ((-2 : ℝ) * ⟪xk k - ck, y - x⟫_ℝ) +
          2 * min (tk k - θ) 0 - 1 / ((k : ℝ) + 1))) := by
      simpa [zero_add] using hg_deriv.tendsto_slope_zero.mono_left hmono
    refine ge_of_tendsto hslope ?_
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 htk1_k)] with s hs
    rw [Set.mem_Ioo] at hs
    have hmin := hpk_min k (xk k) (tk k + s) (hpk_mem k).1
      ⟨by linarith [(hpk_mem k).2.1, hs.1], by linarith [hs.2]⟩
    have hgs : g 0 ≤ g s := by dsimp [g, tk]; rw [add_zero]; linarith [hmin]
    rw [smul_eq_mul]
    exact mul_nonneg (inv_nonneg.2 hs.1.le) (sub_nonneg.2 hgs)
  have hvk_yx_gt : r < ⟪vk, y - x⟫_ℝ := by
    have hmin_nonpos : min (tk k - θ) 0 ≤ 0 := min_le_right _ _
    have hinv_pos : 0 < 1 / ((k : ℝ) + 1) := by positivity
    linarith
  have hvk_xhat_gt : -ε < ⟪vk, xhat - xk k⟫_ℝ := by
    have hdecomp : xhat - xk k = (ck - xk k) + (θ - tk k) • (y - x) := by
      rw [hxhat_eq]; dsimp [ck]; module
    have hinner1 : ⟪vk, xhat - xk k⟫_ℝ =
        2 * ((k : ℝ) * ‖xk k - ck‖ ^ 2) + (θ - tk k) * ⟪vk, y - x⟫_ℝ := by
      rw [hdecomp, inner_add_right, real_inner_smul_right]
      have hc : ⟪vk, ck - xk k⟫_ℝ = 2 * ((k : ℝ) * ‖xk k - ck‖ ^ 2) := by
        have hsub : ck - xk k = -(xk k - ck) := by abel
        rw [hsub]; simp only [vk, real_inner_smul_left, inner_neg_right, real_inner_self_eq_norm_sq]
        ring
      rw [hc]
    have hnn_sq : 0 ≤ 2 * ((k : ℝ) * ‖xk k - ck‖ ^ 2) := by positivity
    have habs_t : |tk k - θ| < ε / (2 * (|r| + 3)) := htk_small_k
    by_cases htk0 : tk k = 0
    · by_cases hθ0 : θ = 0
      · rw [hinner1, htk0, hθ0, sub_self, zero_mul, add_zero]; linarith
      · have hθ_pos : 0 < θ := lt_of_le_of_ne hθ_ico.1 (Ne.symm hθ0)
        rw [hinner1, htk0, sub_zero]
        have hyx_low : -(|r| + 3) ≤ ⟪vk, y - x⟫_ℝ := by linarith [abs_nonneg r, neg_abs_le r]
        have hθ_lt : θ < ε / (2 * (|r| + 3)) := by
          simpa [htk0, abs_of_pos hθ_pos] using habs_t
        have hprod1 : -(θ * (|r| + 3)) ≤ θ * ⟪vk, y - x⟫_ℝ := by
          nlinarith
        have hprod2 : θ * (|r| + 3) < ε / 2 := by
          calc θ * (|r| + 3) < (ε / (2 * (|r| + 3))) * (|r| + 3) :=
                mul_lt_mul_of_pos_right hθ_lt (by positivity)
            _ = ε / 2 := by field_simp
        linarith
    · have htk_pos : 0 < tk k := lt_of_le_of_ne (hpk_mem k).2.1 (Ne.symm htk0)
      have hderiv_np : -r + (k : ℝ) * ((-2 : ℝ) * ⟪xk k - ck, y - x⟫_ℝ) +
          2 * min (tk k - θ) 0 - 1 / ((k : ℝ) + 1) ≤ 0 := by
        have hmono : (𝓝[<] (0 : ℝ)) ≤ 𝓝[≠] (0 : ℝ) :=
          nhdsWithin_mono (0 : ℝ) fun _ (h : _ < 0) ↦ h.ne
        have hslope : Tendsto (fun s : ℝ ↦ s⁻¹ • (g s - g 0)) (𝓝[<] 0)
            (𝓝 (-r + (k : ℝ) * ((-2 : ℝ) * ⟪xk k - ck, y - x⟫_ℝ) +
              2 * min (tk k - θ) 0 - 1 / ((k : ℝ) + 1))) := by
          simpa [zero_add] using hg_deriv.tendsto_slope_zero.mono_left hmono
        refine le_of_tendsto hslope ?_
        filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.2 htk_pos)] with s hs
        rw [Set.mem_Ioo] at hs
        have hmin := hpk_min k (xk k) (tk k + s) (hpk_mem k).1
          ⟨by linarith [hs.1], by linarith [(hpk_mem k).2.2, hs.2]⟩
        have hgs : g 0 ≤ g s := by dsimp [g, tk]; rw [add_zero]; linarith [hmin]
        rw [smul_eq_mul]
        exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.2 hs.2.le) (sub_nonneg.2 hgs)
      have hderiv0 : -r + (k : ℝ) * ((-2 : ℝ) * ⟪xk k - ck, y - x⟫_ℝ) +
          2 * min (tk k - θ) 0 - 1 / ((k : ℝ) + 1) = 0 := le_antisymm hderiv_np hderiv_nn
      have hyx_eq : ⟪vk, y - x⟫_ℝ = r - 2 * min (tk k - θ) 0 + 1 / ((k : ℝ) + 1) := by linarith
      have hyx_abs : |⟪vk, y - x⟫_ℝ| ≤ |r| + 3 := by
        rw [hyx_eq]
        have h1 : |tk k - θ| ≤ 1 := by
          rw [abs_le]
          constructor <;> linarith [(hpk_mem k).2.1, (hpk_mem k).2.2, hθ_ico.1, hθ_ico.2]
        have hmin_abs : |min (tk k - θ) 0| ≤ 1 := by
          rcases le_or_gt (tk k - θ) 0 with hle | hgt
          · rw [min_eq_left hle]; exact h1
          · rw [min_eq_right hgt.le, abs_zero]; exact zero_le_one
        have hinv_le1 : |1 / ((k : ℝ) + 1)| ≤ 1 := by
          rw [abs_of_pos (by positivity : 0 < 1 / ((k : ℝ) + 1))]
          exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
        calc |r - 2 * min (tk k - θ) 0 + 1 / ((k : ℝ) + 1)|
            ≤ |r - 2 * min (tk k - θ) 0| + |1 / ((k : ℝ) + 1)| := abs_add_le _ _
          _ ≤ |r| + |2 * min (tk k - θ) 0| + |1 / ((k : ℝ) + 1)| := by
              linarith [abs_sub r (2 * min (tk k - θ) 0)]
          _ = |r| + 2 * |min (tk k - θ) 0| + |1 / ((k : ℝ) + 1)| := by
              rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          _ ≤ |r| + 3 := by linarith
      have hprod_abs : |(θ - tk k) * ⟪vk, y - x⟫_ℝ| ≤ |tk k - θ| * (|r| + 3) := by
        rw [abs_mul, abs_sub_comm]; exact mul_le_mul_of_nonneg_left hyx_abs (abs_nonneg _)
      have hprod_lt : |tk k - θ| * (|r| + 3) < ε / 2 := by
        calc |tk k - θ| * (|r| + 3) < (ε / (2 * (|r| + 3))) * (|r| + 3) :=
              mul_lt_mul_of_pos_right habs_t (by positivity)
          _ = ε / 2 := by field_simp
      rw [hinner1]
      linarith [(abs_lt.1 (lt_of_le_of_lt hprod_abs hprod_lt)).1]
  have hfxk_bd : φ (xk k) ≤ (((φ x).toReal + |r| + ε : ℝ) : EReal) := by
    rw [hf_eq_of_lt hfkM_k, EReal.coe_le_coe_iff, ← hfx]
    have hxhat_in : xhat ∈ Metric.closedBall x (‖y - x‖ + 2) :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hxhat_ball)
    have h1 := hpk_min k xhat θ hxhat_in ⟨hθ_ico.1, hθ_ico.2.le⟩
    have hnn1 : 0 ≤ (k : ℝ) * ‖xk k - (x + tk k • (y - x))‖ ^ 2 := by positivity
    have hnn2 : 0 ≤ (min (tk k - θ) 0) ^ 2 := sq_nonneg _
    have hnn3 : 0 ≤ (1 / ((k : ℝ) + 1)) * θ := mul_nonneg (by positivity) hθ_ico.1
    have hψ_le0 : f xhat - θ * r ≤ f x := by
      have := hθ_min_all 0 (left_mem_Icc.2 zero_le_one)
      simpa [ψ, hxhat_eq] using this
    have htkr : tk k * r ≤ |r| := by
      calc tk k * r ≤ tk k * |r| := mul_le_mul_of_nonneg_left (le_abs_self r) (hpk_mem k).2.1
        _ ≤ 1 * |r| := mul_le_mul_of_nonneg_right (hpk_mem k).2.2 (abs_nonneg r)
        _ = |r| := one_mul _
    have hinv_tk : (1 / ((k : ℝ) + 1)) * tk k ≤ ε / 4 := by
      calc (1 / ((k : ℝ) + 1)) * tk k ≤ (ε / 4) * 1 :=
            mul_le_mul hinv_k.le (hpk_mem k).2.2 (hpk_mem k).2.1 (by positivity)
        _ = ε / 4 := mul_one _
    dsimp [xk, tk] at hnn1 hnn2 ⊢
    rw [hxhat_eq] at h1 hψ_le0
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, add_zero, min_self] at h1
    linarith
  refine ⟨xk k, vk, hvk_reg, hxdist_k, ?_, hvk_xhat_gt, hvk_yx_gt, hfxk_bd⟩
  rw [hf_eq_of_lt hfkM_k, hφxhat_eq, EReal.toReal_coe, EReal.toReal_coe]
  exact hfdist_k

/-! ### Characterization via Pointedness of `∂^∞ f(x)` (`[RW98, Exercise 9.42(b)]`) -/

private lemma exists_unit_vector [Nontrivial H] : ∃ u : H, ‖u‖ = 1 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  refine ⟨‖v‖⁻¹ • v, ?_⟩
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 (norm_nonneg v)),
    inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]

private lemma isCone_innerHorizonSubdiff [FiniteDimensional ℝ H] {f : H → EReal} {x : H}
    (hf : VariationalAnalysis.IsLocallyLowerSemicontinuousAt f x) :
    IsCone (VariationalAnalysis.innerHorizonSubdiff f x) := by
  have h0 : (0 : H) ∈ VariationalAnalysis.innerHorizonSubdiff f x := by
    rw [VariationalAnalysis.mem_innerHorizonSubdiff_iff, map_zero,
      ← VariationalAnalysis.mem_horizonSubdiff_iff_comp_fst_mem_limitingNormalCone hf]
    refine ⟨fun _ ↦ (x, (f x).toReal), fun _ ↦ 0, fun _ ↦ ⟨?_,
      fun _ hε ↦ Eventually.of_forall fun _ ↦ by simp only [zero_apply]; positivity⟩,
      tendsto_const_nhds, tendsto_const_nhds⟩
    exact le_of_eq (EReal.coe_toReal hf.ne_top hf.ne_bot).symm
  refine ⟨h0, fun w hw c hc ↦ ?_⟩
  rcases eq_or_lt_of_le hc with rfl | hpos
  · simpa using h0
  · rw [VariationalAnalysis.mem_innerHorizonSubdiff_iff, map_smul]
    exact VariationalAnalysis.smul_mem_horizonSubdiff hpos hw

omit [InnerProductSpace ℝ H] in
private lemma exists_global_lsc_extension_of_locally_lsc {f : H → EReal} {x : H}
    (hf : VariationalAnalysis.IsLocallyLowerSemicontinuousAt f x) :
    ∃ (δ : ℝ) (φ : H → EReal), 0 < δ ∧ LowerSemicontinuous φ ∧ (∀ z, φ z ≠ ⊥) ∧
      (∀ z ∈ Metric.closedBall x δ, φ z ≤ f z) ∧
      (∀ z ∈ Metric.closedBall x δ, min (f z) (((f x).toReal + δ : ℝ) : EReal) ≤ φ z) ∧
      ∀ z ∈ Metric.closedBall x δ,
        f z ≤ (((f x).toReal + δ : ℝ) : EReal) → φ z = f z := by
  obtain ⟨hbot, htop, δ₀, hδ₀, hcl⟩ := hf
  have hcl_sub : IsClosed {v : H | ‖v - x‖ ≤ δ₀ ∧ f v ≤ (((f x).toReal - 1 : ℝ) : EReal)} :=
    hcl ((f x).toReal - 1) (by linarith)
  have hx_not_S : x ∉ {v : H | ‖v - x‖ ≤ δ₀ ∧ f v ≤ (((f x).toReal - 1 : ℝ) : EReal)} := by
    intro hx
    have hle : f x ≤ (((f x).toReal - 1 : ℝ) : EReal) := hx.2
    have hx_eq : f x = ((f x).toReal : EReal) := (EReal.coe_toReal htop hbot).symm
    rw [hx_eq, EReal.coe_le_coe_iff] at hle
    simp only [EReal.toReal_coe] at hle
    linarith
  obtain ⟨r₁, hr₁, hball_r₁⟩ := Metric.mem_nhds_iff.1 (hcl_sub.isOpen_compl.mem_nhds hx_not_S)
  let δ : ℝ := min (δ₀ / 2) (r₁ / 2)
  have hδ : 0 < δ := lt_min (half_pos hδ₀) (half_pos hr₁)
  have hfin_ball : ∀ z ∈ Metric.closedBall x δ, (((f x).toReal - 1 : ℝ) : EReal) < f z := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    by_contra hle; push Not at hle
    exact hball_r₁ (Metric.mem_ball.2 (by
      rw [dist_eq_norm]; exact hz.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hr₁))))
      ⟨hz.trans ((min_le_left _ _).trans (half_le_self hδ₀.le)), hle⟩
  let Mtop : ℝ := (f x).toReal + δ₀
  let φ : H → EReal := fun z ↦ if ‖z - x‖ ≤ δ then min (f z) (Mtop : EReal) else ⊤
  refine ⟨δ, φ, hδ, ?_, ?_, fun z hz ↦ ?_, fun z hz ↦ ?_, fun z hz hfz ↦ ?_⟩
  · rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro a
    cases a using EReal.rec with
    | bot =>
      have hemp : φ ⁻¹' Iic ⊥ = ∅ := by
        ext z; simp only [mem_preimage, mem_Iic, le_bot_iff, mem_empty_iff_false, iff_false]
        dsimp [φ]; split_ifs with hle
        · intro hb
          rcases min_eq_bot.1 hb with h1 | h2
          · have hgt := hfin_ball z (Metric.mem_closedBall.2 (by rwa [dist_eq_norm]))
            simp [h1] at hgt
          · exact EReal.coe_ne_bot Mtop h2
        · intro h; cases h
      rw [hemp]; exact isClosed_empty
    | top =>
      have huniv : φ ⁻¹' Iic ⊤ = Set.univ := by ext z; simp
      rw [huniv]; exact isClosed_univ
    | coe α =>
      rcases lt_or_ge α Mtop with hlt_α | hge_α
      · have heq : φ ⁻¹' Iic (α : EReal) =
            Metric.closedBall x δ ∩ {z : H | ‖z - x‖ ≤ δ₀ ∧ f z ≤ (α : EReal)} := by
          ext z
          simp only [φ, mem_preimage, mem_Iic, mem_inter_iff, Metric.mem_closedBall, dist_eq_norm,
            mem_ofPred_eq]
          split_ifs with hle
          · refine ⟨fun h ↦ ⟨hle, hle.trans ((min_le_left _ _).trans (half_le_self hδ₀.le)), ?_⟩,
              fun h ↦ min_le_of_left_le h.2.2⟩
            rcases min_le_iff.1 h with h1 | h2
            · exact h1
            · exfalso; exact not_le_of_gt hlt_α (EReal.coe_le_coe_iff.1 h2)
          · simp [hle]
        rw [heq]
        exact Metric.isClosed_closedBall.inter (hcl α hlt_α.le)
      · have heq : φ ⁻¹' Iic (α : EReal) = Metric.closedBall x δ := by
          ext z
          simp only [φ, mem_preimage, mem_Iic, Metric.mem_closedBall, dist_eq_norm]
          split_ifs with hle
          · simp [hle, min_le_of_right_le (EReal.coe_le_coe_iff.2 hge_α)]
          · simp [hle]
        rw [heq]
        exact Metric.isClosed_closedBall
  · intro z
    dsimp [φ]; split_ifs with hle
    · intro hb
      rcases min_eq_bot.1 hb with h1 | h2
      · have hgt := hfin_ball z (Metric.mem_closedBall.2 (by rwa [dist_eq_norm]))
        simp [h1] at hgt
      · exact EReal.coe_ne_bot Mtop h2
    · intro h; cases h
  · rw [Metric.mem_closedBall, dist_eq_norm] at hz
    simp only [φ, hz, ↓reduceIte, inf_le_left]
  · rw [Metric.mem_closedBall, dist_eq_norm] at hz
    simp only [φ, hz, ↓reduceIte]
    exact min_le_min_left _ (EReal.coe_le_coe_iff.2 (by
      dsimp [Mtop]; linarith [min_le_left (δ₀ / 2) (r₁ / 2), half_le_self hδ₀.le]))
  · rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have hle_M : f z ≤ (Mtop : EReal) :=
      hfz.trans (EReal.coe_le_coe_iff.2 (by
        dsimp [Mtop]; linarith [min_le_left (δ₀ / 2) (r₁ / 2), half_le_self hδ₀.le]))
    simp [φ, hz, min_eq_left hle_M]

/-- **Directional Lipschitz Characterization via Horizon Subdifferential**
(`[RW98, Exercise 9.42(b)]`): for a locally lower semicontinuous function `f : H → EReal` at `x`
on a nontrivial finite-dimensional Hilbert space `H`, `f` is directionally Lipschitz at `x` if and
only if `innerHorizonSubdiff f x` is pointed. -/
theorem isDirectionallyLipschitzAt_iff_isPointedCone [FiniteDimensional ℝ H]
    [Nontrivial H] {f : H → EReal} {x : H}
    (hf : VariationalAnalysis.IsLocallyLowerSemicontinuousAt f x) :
    IsDirectionallyLipschitzAt f x ↔
      IsPointedCone (VariationalAnalysis.innerHorizonSubdiff f x) := by
  classical
  refine ⟨fun ⟨_, _, u, ε, M, hu, hε, hDL⟩ ↦ ?_, fun hpt ↦ ?_⟩
  · refine ⟨isCone_innerHorizonSubdiff hf, fun k w hk hw ↦ ⟨fun hsum ↦ ?_,
      fun hall ↦ Finset.sum_eq_zero fun i _ ↦ hall i⟩⟩
    have hinner_nonpos : ∀ g ∈ VariationalAnalysis.innerHorizonSubdiff f x,
        ∀ v ∈ Metric.ball u ε, ⟪g, v⟫_ℝ ≤ 0 := by
      intro g hg v hv
      rw [VariationalAnalysis.mem_innerHorizonSubdiff_iff,
        VariationalAnalysis.mem_horizonSubdiff_iff] at hg
      obtain ⟨_, _, z, η, s, hs_pos, hs0, hη_mem, hz_lim, hfz_lim, hsη_lim⟩ := hg
      have hterm_le : ∀ᶠ n in atTop, η n v ≤ M := by
        filter_upwards [hz_lim.eventually (Metric.ball_mem_nhds x hε),
          hfz_lim.eventually (Metric.ball_mem_nhds (f x).toReal hε)] with n hzn hfzn
        refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
        obtain ⟨hzn_bot, hzn_top, hfre⟩ := VariationalAnalysis.mem_frechetSubdiff_iff.1 (hη_mem n)
        let δ' : ℝ := δ / (‖v‖ + 1)
        have hδ' : 0 < δ' := by positivity
        obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.1 (hfre δ' hδ')
        let t : ℝ := min (ε / (‖v‖ + 1)) (r / (2 * (‖v‖ + 1)))
        have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
        have ht_le_ε : t ≤ ε := by
          calc t ≤ ε / (‖v‖ + 1) := min_le_left _ _
            _ ≤ ε / 1 := div_le_div_of_nonneg_left hε.le zero_lt_one (by linarith [norm_nonneg v])
            _ = ε := div_one ε
        have hzv_in_r : z n + t • v ∈ Metric.ball (z n) r := by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg ht_pos.le]
          calc t * ‖v‖ ≤ (r / (2 * (‖v‖ + 1))) * (‖v‖ + 1) :=
                mul_le_mul (min_le_right _ _) (by linarith) (norm_nonneg v) (by positivity)
            _ = r / 2 := by field_simp
            _ < r := half_lt_self hr_pos
        have hlow := hr_ball hzv_in_r
        have hhigh := hDL hv hzn hzn_bot hzn_top
          (by simpa [Real.dist_eq] using hfzn) ⟨ht_pos, ht_le_ε⟩
        have hcoe := EReal.coe_le_coe_iff.1 (hlow.trans hhigh)
        rw [add_sub_cancel_left, map_smul, smul_eq_mul, norm_smul,
          Real.norm_of_nonneg ht_pos.le] at hcoe
        have h1 : t * (η n v - δ' * ‖v‖) ≤ t * M := by linarith
        have h2 := le_of_mul_le_mul_left h1 ht_pos
        have hδ'_le : δ' * ‖v‖ ≤ δ := by
          calc δ' * ‖v‖ ≤ δ' * (‖v‖ + 1) :=
                mul_le_mul_of_nonneg_left (by linarith) hδ'.le
            _ = δ := div_mul_cancel₀ _ (by positivity)
        linarith
      have hsηv : Tendsto (fun n ↦ (s n • η n) v) atTop (𝓝 ⟪g, v⟫_ℝ) := by
        simpa [Function.comp_def, innerSL_apply_apply] using
          ((ContinuousLinearMap.apply ℝ ℝ v).continuous.tendsto (innerSL ℝ g)).comp hsη_lim
      have hsM : Tendsto (fun n ↦ s n * M) atTop (𝓝 0) := by
        simpa using hs0.mul tendsto_const_nhds
      refine le_of_tendsto_of_tendsto hsηv hsM ?_
      filter_upwards [hterm_le] with n hn
      simp only [smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left hn (hs_pos n).le
    have hinner_zero : ∀ i : Fin k, ∀ v ∈ Metric.ball u ε, ⟪w i, v⟫_ℝ = 0 := by
      intro i v hv
      have hsum_v : ∑ j : Fin k, ⟪w j, v⟫_ℝ = 0 := by
        rw [← sum_inner, hsum, inner_zero_left]
      exact (Finset.sum_eq_zero_iff_of_nonpos fun j _ ↦ hinner_nonpos (w j) (hw j) v hv).1
        hsum_v i (Finset.mem_univ i)
    intro i
    apply ext_inner_right ℝ
    intro y
    rw [inner_zero_left]
    by_cases hy0 : y = 0
    · simp [hy0]
    · let c : ℝ := ε / (2 * ‖y‖)
      have hc : 0 < c := by positivity
      have hcy_mem : u + c • y ∈ Metric.ball u ε := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg hc.le]
        calc c * ‖y‖ = ε / 2 := by dsimp [c]; field_simp
          _ < ε := half_lt_self hε
      have hu_mem : u ∈ Metric.ball u ε := Metric.mem_ball_self hε
      have h1 := hinner_zero i (u + c • y) hcy_mem
      have h2 := hinner_zero i u hu_mem
      rw [inner_add_right, real_inner_smul_right, h2, zero_add] at h1
      exact (mul_eq_zero.1 h1).resolve_left hc.ne'
  · obtain ⟨δ₀, φ, hδ₀, hφ_lsc, hφ_bot, hφ_le, hφ_ge, hφ_eq⟩ :=
      exists_global_lsc_extension_of_locally_lsc hf
    have hclarke_eq := innerErealClarkeHorizonSubdiff_eq_convexHull_of_isPointedCone hf hpt
    have hclarke_pt : IsPointedCone (innerErealClarkeHorizonSubdiff f x) := by
      rw [hclarke_eq]
      refine ⟨⟨subset_convexHull ℝ _ (isCone_innerHorizonSubdiff hf).1, fun z hz c hc ↦ ?_⟩,
        fun k w hk hw ↦ ⟨fun hsum ↦ ?_, fun hall ↦ Finset.sum_eq_zero fun i _ ↦ hall i⟩⟩
      · let L : H →ₗ[ℝ] H := c • LinearMap.id
        have hmem : L z ∈ L '' convexHull ℝ (VariationalAnalysis.innerHorizonSubdiff f x) :=
          ⟨z, hz, rfl⟩
        rw [L.image_convexHull] at hmem
        refine convexHull_mono ?_ hmem
        rintro _ ⟨y, hy, rfl⟩
        exact (isCone_innerHorizonSubdiff hf).2 y hy c hc
      · choose ι _ c_i z_i hc_nn hc_sum hz_K hw_eq using
          fun i : Fin k ↦ mem_convexHull_iff_exists_fintype.1 (hw i)
        let P := Σ i : Fin k, ι i
        have hP_card : 2 ≤ Fintype.card P := by
          have hle_card : Fintype.card (Fin k) ≤ Fintype.card P :=
            Fintype.card_le_of_injective
              (fun i ↦ ⟨i, Classical.choice (by
                by_contra hemp
                have : IsEmpty (ι i) := ⟨fun j ↦ hemp ⟨j⟩⟩
                have hs := hc_sum i; simp at hs)⟩)
              (fun _ _ h ↦ (Sigma.mk.inj_iff.1 h).1)
          rw [Fintype.card_fin] at hle_card
          exact hk.trans hle_card
        let e := Fintype.equivFin P
        let terms : Fin (Fintype.card P) → H :=
          fun m ↦ c_i (e.symm m).1 (e.symm m).2 • z_i (e.symm m).1 (e.symm m).2
        have hterms_mem : ∀ m, terms m ∈ VariationalAnalysis.innerHorizonSubdiff f x := fun m ↦
          (isCone_innerHorizonSubdiff hf).2 _ (hz_K _ _) _ (hc_nn _ _)
        have hterms_sum : ∑ m : Fin (Fintype.card P), terms m = 0 := by
          rw [Equiv.sum_comp e.symm (fun p : P ↦ c_i p.1 p.2 • z_i p.1 p.2)]
          rw [Fintype.sum_sigma]
          simp_rw [hw_eq]
          exact hsum
        have hall_zero := (hpt.2 (Fintype.card P) terms hP_card hterms_mem).1 hterms_sum
        intro i
        rw [← hw_eq i]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hz0 := hall_zero (e ⟨i, j⟩)
        dsimp [terms] at hz0
        rw [Equiv.symm_apply_apply] at hz0
        exact hz0
    obtain ⟨u₀, hu₀⟩ :=
      (isPointedCone_iff_nonempty_interior_polarSet (isClosed_innerErealClarkeHorizonSubdiff f x)
        (convex_innerErealClarkeHorizonSubdiff f x)
        (isCone_innerErealClarkeHorizonSubdiff_of_nonempty
          ⟨0, innerHorizonSubdiff_subset_innerErealClarkeHorizonSubdiff hf
            (isCone_innerHorizonSubdiff hf).1⟩)).1 hclarke_pt
    have hu₀' : u₀ ∈ interior (polarSet (VariationalAnalysis.innerHorizonSubdiff f x)) :=
      interior_mono
        (polarSet_antitone (innerHorizonSubdiff_subset_innerErealClarkeHorizonSubdiff hf)) hu₀
    obtain ⟨r₀, hr₀, hball₀⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hu₀')
    obtain ⟨e, he⟩ := exists_unit_vector (H := H)
    let u₁ : H := if u₀ = 0 then (r₀ / 2) • e else u₀
    have hu₁_ne : u₁ ≠ 0 := by
      dsimp [u₁]; split_ifs with h0
      · intro h
        have hn := congrArg norm h
        rw [norm_smul, Real.norm_of_nonneg (half_pos hr₀).le, he, norm_zero] at hn
        linarith
      · exact h0
    have hu₁_int : u₁ ∈ interior (polarSet (VariationalAnalysis.innerHorizonSubdiff f x)) := by
      dsimp [u₁]; split_ifs with h0
      · rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
        refine ⟨r₀ / 2, half_pos hr₀, fun v hv ↦ hball₀ ?_⟩
        rw [h0, Metric.mem_ball, dist_zero_right]
        rw [Metric.mem_ball, dist_eq_norm] at hv
        calc ‖v‖ = ‖(v - (r₀ / 2) • e) + (r₀ / 2) • e‖ := by abel_nf
          _ ≤ ‖v - (r₀ / 2) • e‖ + ‖(r₀ / 2) • e‖ := norm_add_le _ _
          _ < r₀ / 2 + (r₀ / 2) * 1 := by
              rw [norm_smul, Real.norm_of_nonneg (half_pos hr₀).le, he]; linarith
          _ = r₀ := by ring
      · exact hu₀'
    let u : H := ‖u₁‖⁻¹ • u₁
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 (norm_nonneg u₁)),
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hu₁_ne)]
    have hu_int : u ∈ interior (polarSet (VariationalAnalysis.innerHorizonSubdiff f x)) := by
      obtain ⟨s₀, hs₀, hball_s₀⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hu₁_int)
      rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
      refine ⟨s₀ / ‖u₁‖, div_pos hs₀ (norm_pos_iff.2 hu₁_ne), fun v hv ↦ ?_⟩
      have hscale : ‖u₁‖ • v ∈ Metric.ball u₁ s₀ := by
        rw [Metric.mem_ball, dist_eq_norm] at hv ⊢
        have heq : ‖u₁‖ • v - u₁ = ‖u₁‖ • (v - u) := by
          dsimp [u]; rw [smul_sub, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hu₁_ne), one_smul]
        rw [heq, norm_smul, Real.norm_of_nonneg (norm_nonneg u₁)]
        exact (mul_lt_mul_of_pos_left hv (norm_pos_iff.2 hu₁_ne)).trans_le
          (by rw [mul_div_cancel₀ _ (norm_ne_zero_iff.2 hu₁_ne)])
      have hmem_s := hball_s₀ hscale
      rw [polarSet_eq_polarCone_of_isCone (isCone_innerHorizonSubdiff hf)] at hmem_s ⊢
      intro w hw
      have h1 := hmem_s w hw
      rw [real_inner_smul_left] at h1
      exact nonpos_of_mul_nonpos_right h1 (norm_pos_iff.2 hu₁_ne)
    obtain ⟨c₁, hc₁, hu_inner_le⟩ :=
      (mem_interior_polarSet_iff_exists_pos (isCone_innerHorizonSubdiff hf)).1 hu_int
    refine ⟨hf.ne_bot, hf.ne_top, u, ?_⟩
    by_contra hnot; push Not at hnot
    let εk : ℕ → ℝ := fun k ↦ min (δ₀ / 16) (min (δ₀ / 4) 1 / ((k : ℝ) + 2) ^ 2)
    let Mk : ℕ → ℝ := fun k ↦ ((k : ℝ) + 2) ^ 2
    have hεk_pos (k : ℕ) : 0 < εk k := lt_min (by positivity) (by positivity)
    choose vk zk tk hvk_ball hzk_ball hzk_bot hzk_top hfzk htk_mem hDL_fail using
      fun k : ℕ ↦ hnot (εk k) (Mk k) hu_norm (hεk_pos k)
    have hεk_le_quarter (k : ℕ) : εk k ≤ 1 / 4 := by
      calc εk k ≤ min (δ₀ / 4) 1 / ((k : ℝ) + 2) ^ 2 := min_le_right _ _
        _ ≤ 1 / 4 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith [min_le_right (δ₀ / 4) 1, Nat.cast_nonneg (α := ℝ) k]
    have hεk_le_δ₀16 (k : ℕ) : εk k ≤ δ₀ / 16 := min_le_left _ _
    have hvk_norm_ge (k : ℕ) : 3 / 4 ≤ ‖vk k‖ := by
      have h1 := Metric.mem_ball.1 (hvk_ball k); rw [dist_eq_norm] at h1
      have htri : ‖u‖ ≤ ‖vk k‖ + ‖u - vk k‖ := by
        simpa [sub_add_cancel] using norm_add_le (vk k) (u - vk k)
      rw [norm_sub_rev] at htri; linarith [hu_norm, hεk_le_quarter k]
    have hvk_norm_le (k : ℕ) : ‖vk k‖ ≤ 2 := by
      have h1 := Metric.mem_ball.1 (hvk_ball k); rw [dist_eq_norm] at h1
      have htri : ‖vk k‖ ≤ ‖u‖ + ‖vk k - u‖ := by simpa using norm_add_le u (vk k - u)
      linarith [hu_norm, hεk_le_quarter k]
    let yk : ℕ → H := fun k ↦ zk k + tk k • vk k
    have hyk_ne (k : ℕ) : zk k ≠ yk k := by
      intro heq
      have h0 : tk k • vk k = 0 := by
        have h1 := congrArg (fun w ↦ w - zk k) heq
        simpa [yk] using h1.symm
      rcases smul_eq_zero.1 h0 with ht0 | hv0
      · exact absurd ht0 (ne_of_gt (htk_mem k).1)
      · have := hvk_norm_ge k; simp [hv0] at this; norm_num at this
    have hzk_in_δ₀ (k : ℕ) : zk k ∈ Metric.closedBall x δ₀ := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have h1 := Metric.mem_ball.1 (hzk_ball k); rw [dist_eq_norm] at h1
      linarith [hδ₀, hεk_le_δ₀16 k]
    have hyk_in_δ₀ (k : ℕ) : yk k ∈ Metric.closedBall x δ₀ := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have h1 := Metric.mem_ball.1 (hzk_ball k); rw [dist_eq_norm] at h1
      have h2 : ‖tk k • vk k‖ ≤ 2 * εk k := by
        rw [norm_smul, Real.norm_of_nonneg (htk_mem k).1.le]
        nlinarith [(htk_mem k).1.le, (htk_mem k).2, hvk_norm_le k, norm_nonneg (vk k)]
      have htri : ‖yk k - x‖ ≤ ‖zk k - x‖ + ‖tk k • vk k‖ := by
        dsimp [yk]; rw [show zk k + tk k • vk k - x = (zk k - x) + tk k • vk k by abel]
        exact norm_add_le _ _
      linarith [hδ₀, hεk_le_δ₀16 k]
    have hφzk_eq (k : ℕ) : φ (zk k) = f (zk k) := by
      refine hφ_eq (zk k) (hzk_in_δ₀ k) ?_
      rw [← EReal.coe_toReal (hzk_top k) (hzk_bot k), EReal.coe_le_coe_iff]
      linarith [(abs_lt.1 (hfzk k)).2, hεk_le_δ₀16 k]
    let rk : ℕ → ℝ := fun k ↦ ((k : ℝ) + 2) * tk k
    have hrk_pos (k : ℕ) : 0 < rk k := mul_pos (by positivity) (htk_mem k).1
    have hrk_le_inv (k : ℕ) : rk k ≤ min (δ₀ / 4) 1 / ((k : ℝ) + 2) := by
      calc rk k = ((k : ℝ) + 2) * tk k := rfl
        _ ≤ ((k : ℝ) + 2) * (min (δ₀ / 4) 1 / ((k : ℝ) + 2) ^ 2) :=
            mul_le_mul_of_nonneg_left ((htk_mem k).2.trans (min_le_right _ _)) (by positivity)
        _ = min (δ₀ / 4) 1 / ((k : ℝ) + 2) := by field_simp
    have hrk_le_δ₀4 (k : ℕ) : rk k ≤ δ₀ / 4 := by
      calc rk k ≤ min (δ₀ / 4) 1 / ((k : ℝ) + 2) := hrk_le_inv k
        _ ≤ (δ₀ / 4) / 1 := by
            rw [div_le_div_iff₀ (by positivity) zero_lt_one]
            nlinarith [min_le_left (δ₀ / 4) 1, Nat.cast_nonneg (α := ℝ) k]
        _ = δ₀ / 4 := div_one _
    have hrk_lt_φyk (k : ℕ) : (((φ (zk k)).toReal + rk k : ℝ) : EReal) < φ (yk k) := by
      rw [hφzk_eq k]
      refine lt_of_lt_of_le (lt_min ?_ (EReal.coe_lt_coe_iff.2 ?_)) (hφ_ge (yk k) (hyk_in_δ₀ k))
      · refine lt_of_le_of_lt (EReal.coe_le_coe_iff.2 ?_) (hDL_fail k)
        have hdiff : 0 ≤ tk k * ((k : ℝ) + 2) * ((k : ℝ) + 1) :=
          mul_nonneg (mul_nonneg (htk_mem k).1.le (by positivity)) (by positivity)
        dsimp [rk, Mk]; linarith [show tk k * ((k : ℝ) + 2) ^ 2 - ((k : ℝ) + 2) * tk k =
          tk k * ((k : ℝ) + 2) * ((k : ℝ) + 1) by ring]
      · linarith [(abs_lt.1 (hfzk k)).2, hεk_le_δ₀16 k, hrk_le_δ₀4 k]
    let ε'k : ℕ → ℝ := fun k ↦ min (δ₀ / 4) (1 / ((k : ℝ) + 2))
    have hε'k_pos (k : ℕ) : 0 < ε'k k := lt_min (by positivity) (by positivity)
    choose θk hθk_mem hex_amvt using fun k : ℕ ↦
      exists_approximate_mean_value hφ_lsc hφ_bot (hyk_ne k)
        (by rw [hφzk_eq k]; exact hzk_top k) (hrk_lt_φyk k)
    choose xtilde wk hwk_reg hxtilde_dist _ _ hwk_yk hφtilde_bd using
      fun k : ℕ ↦ hex_amvt k (hε'k_pos k)
    have hstep_bd (k : ℕ) : ‖(θk k * tk k) • vk k‖ ≤ 2 * εk k := by
      rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (hθk_mem k).1 (htk_mem k).1.le)]
      have hθt : θk k * tk k ≤ εk k := by
        calc θk k * tk k ≤ 1 * εk k :=
              mul_le_mul (hθk_mem k).2.le (htk_mem k).2 (htk_mem k).1.le zero_le_one
          _ = εk k := one_mul _
      nlinarith [hθt, mul_nonneg (hθk_mem k).1 (htk_mem k).1.le, hvk_norm_le k, norm_nonneg (vk k)]
    have hxtilde_ball (k : ℕ) : xtilde k ∈ Metric.ball x (δ₀ / 2) := by
      rw [Metric.mem_ball, dist_eq_norm]
      let xhat_k : H := (1 - θk k) • zk k + θk k • yk k
      have hxhat_k_eq : xhat_k = zk k + (θk k * tk k) • vk k := by
        dsimp [xhat_k, yk]; module
      have h1 := Metric.mem_ball.1 (hzk_ball k); rw [dist_eq_norm] at h1
      have h2 := hstep_bd k
      have htri : ‖xtilde k - x‖ ≤ ‖xtilde k - xhat_k‖ + (‖zk k - x‖ + ‖(θk k * tk k) • vk k‖) := by
        calc ‖xtilde k - x‖ ≤ ‖xtilde k - xhat_k‖ + ‖xhat_k - x‖ := by
              simpa [sub_add_sub_cancel] using norm_add_le (xtilde k - xhat_k) (xhat_k - x)
          _ ≤ ‖xtilde k - xhat_k‖ + (‖zk k - x‖ + ‖(θk k * tk k) • vk k‖) := by
              gcongr; rw [hxhat_k_eq, show zk k + (θk k * tk k) • vk k - x =
                (zk k - x) + (θk k * tk k) • vk k by abel]; exact norm_add_le _ _
      have hxt := hxtilde_dist k
      have hε' : ε'k k ≤ δ₀ / 4 := min_le_left _ _
      linarith [hεk_le_δ₀16 k]
    have hφtilde_eq (k : ℕ) : φ (xtilde k) = f (xtilde k) := by
      have hx_in : xtilde k ∈ Metric.closedBall x δ₀ :=
        Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) (hxtilde_ball k))
      refine hφ_eq (xtilde k) hx_in ?_
      by_contra hnot_le; push Not at hnot_le
      have hge := hφ_ge (xtilde k) hx_in
      rw [min_eq_right hnot_le.le] at hge
      have hle := hge.trans (hφtilde_bd k)
      rw [hφzk_eq k, EReal.coe_le_coe_iff, abs_of_pos (hrk_pos k)] at hle
      have hε' : ε'k k ≤ δ₀ / 4 := min_le_left _ _
      linarith [(abs_lt.1 (hfzk k)).2, hεk_le_δ₀16 k, hrk_le_δ₀4 k]
    have hwk_f_reg (k : ℕ) : wk k ∈ VariationalAnalysis.innerFrechetSubdiff f (xtilde k) := by
      have hreg := hwk_reg k
      rw [VariationalAnalysis.mem_innerFrechetSubdiff_iff,
        VariationalAnalysis.mem_frechetSubdiff_iff] at hreg ⊢
      obtain ⟨_, _, hfre⟩ := hreg
      have hx_in : xtilde k ∈ Metric.closedBall x δ₀ :=
        Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) (hxtilde_ball k))
      have hfx_bot : f (xtilde k) ≠ ⊥ := fun hb ↦
        hφ_bot (xtilde k) (by rw [hφtilde_eq k, hb])
      have hfx_top : f (xtilde k) ≠ ⊤ := fun ht ↦ by
        have hbd := hφtilde_bd k; rw [hφtilde_eq k, ht] at hbd; exact absurd hbd (by simp)
      refine ⟨hfx_bot, hfx_top, fun ε₀ hε₀ ↦ ?_⟩
      filter_upwards [hfre ε₀ hε₀, Metric.ball_mem_nhds (xtilde k) (half_pos hδ₀)] with z hz1 hz2
      rw [hφtilde_eq k] at hz1
      refine hz1.trans (hφ_le z (Metric.mem_closedBall.2 ?_))
      rw [dist_eq_norm]
      have hx1 := Metric.mem_ball.1 (hxtilde_ball k); rw [dist_eq_norm] at hx1
      have hx2 := Metric.mem_ball.1 hz2; rw [dist_eq_norm] at hx2
      calc ‖z - x‖ ≤ ‖z - xtilde k‖ + ‖xtilde k - x‖ := by
            simpa [sub_add_sub_cancel] using norm_add_le (z - xtilde k) (xtilde k - x)
        _ ≤ δ₀ := by linarith
    have hxtilde_lim : Tendsto xtilde atTop (𝓝 x) := by
      refine tendsto_iff_norm_sub_tendsto_zero.2
        (squeeze_zero (g := fun k : ℕ ↦ 4 * (1 / ((k : ℝ) + 2)))
          (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) ?_)
      · let xhat_k : H := (1 - θk k) • zk k + θk k • yk k
        have hxhat_k_eq : xhat_k = zk k + (θk k * tk k) • vk k := by
          dsimp [xhat_k, yk]; module
        have h1 := Metric.mem_ball.1 (hzk_ball k); rw [dist_eq_norm] at h1
        have h2 := hstep_bd k
        have htri : ‖xtilde k - x‖ ≤
            ‖xtilde k - xhat_k‖ + (‖zk k - x‖ + ‖(θk k * tk k) • vk k‖) := by
          calc ‖xtilde k - x‖ ≤ ‖xtilde k - xhat_k‖ + ‖xhat_k - x‖ := by
                simpa [sub_add_sub_cancel] using norm_add_le (xtilde k - xhat_k) (xhat_k - x)
            _ ≤ ‖xtilde k - xhat_k‖ + (‖zk k - x‖ + ‖(θk k * tk k) • vk k‖) := by
                gcongr; rw [hxhat_k_eq, show zk k + (θk k * tk k) • vk k - x =
                  (zk k - x) + (θk k * tk k) • vk k by abel]; exact norm_add_le _ _
        have hxt := hxtilde_dist k
        have hεk_bd : εk k ≤ 1 / ((k : ℝ) + 2) := by
          calc εk k ≤ min (δ₀ / 4) 1 / ((k : ℝ) + 2) ^ 2 := min_le_right _ _
            _ ≤ 1 / ((k : ℝ) + 2) := by
                rw [div_le_div_iff₀ (by positivity) (by positivity)]
                nlinarith [min_le_right (δ₀ / 4) 1, Nat.cast_nonneg (α := ℝ) k]
        have hε'k_bd : ε'k k ≤ 1 / ((k : ℝ) + 2) := min_le_right _ _
        linarith
      · have hlim : Tendsto (fun k : ℕ ↦ 4 * (1 / ((k : ℝ) + 1 + 1))) atTop (𝓝 0) := by
          simpa using (tendsto_const_nhds (x := (4 : ℝ))).mul
            ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1))
        exact hlim.congr fun k ↦ by ring
    have hfxtilde_lim : Tendsto (fun k ↦ (f (xtilde k)).toReal) atTop (𝓝 (f x).toReal) := by
      rw [Metric.tendsto_atTop]
      intro η hη
      have hfx_gt : (((f x).toReal - η : ℝ) : EReal) < f x := by
        rw [← EReal.coe_toReal hf.ne_top hf.ne_bot, EReal.coe_lt_coe_iff]
        exact sub_lt_self _ hη
      have hlsc_ev := hxtilde_lim.eventually
        (hf.lowerSemicontinuousAt (((f x).toReal - η : ℝ) : EReal) hfx_gt)
      have hup_lim : Tendsto (fun k : ℕ ↦ (min (δ₀ / 4) 1 + 1 + 1) * (1 / ((k : ℝ) + 2)))
          atTop (𝓝 0) := by
        have hlim : Tendsto (fun k : ℕ ↦ (min (δ₀ / 4) 1 + 1 + 1) * (1 / ((k : ℝ) + 1 + 1)))
            atTop (𝓝 0) := by
          simpa using (tendsto_const_nhds (x := min (δ₀ / 4) 1 + 1 + 1)).mul
            ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1))
        exact hlim.congr fun k ↦ by ring
      obtain ⟨N, hN⟩ := eventually_atTop.1 (hlsc_ev.and (hup_lim.eventually (Iio_mem_nhds hη)))
      refine ⟨N, fun k hk ↦ ?_⟩
      obtain ⟨hlow_k, hup_k⟩ := hN k hk
      have hfin_k := VariationalAnalysis.mem_frechetSubdiff_iff.1
        (VariationalAnalysis.mem_innerFrechetSubdiff_iff.1 (hwk_f_reg k))
      have hlow_r : (f x).toReal - η < (f (xtilde k)).toReal := by
        rw [← EReal.coe_toReal hfin_k.2.1 hfin_k.1] at hlow_k
        exact EReal.coe_lt_coe_iff.1 hlow_k
      have hhigh_r : (f (xtilde k)).toReal ≤ (f (zk k)).toReal + rk k + ε'k k := by
        have hbd := hφtilde_bd k
        rw [hφtilde_eq k, hφzk_eq k, ← EReal.coe_toReal hfin_k.2.1 hfin_k.1,
          EReal.coe_le_coe_iff, abs_of_pos (hrk_pos k)] at hbd
        exact hbd
      have hεk_bd : εk k ≤ 1 / ((k : ℝ) + 2) := by
        calc εk k ≤ min (δ₀ / 4) 1 / ((k : ℝ) + 2) ^ 2 := min_le_right _ _
          _ ≤ 1 / ((k : ℝ) + 2) := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith [min_le_right (δ₀ / 4) 1, Nat.cast_nonneg (α := ℝ) k]
      have hzk_up := (abs_lt.1 (hfzk k)).2
      have hrk_up := hrk_le_inv k
      have hε'k_up : ε'k k ≤ 1 / ((k : ℝ) + 2) := min_le_right _ _
      have hsum_up : (f (xtilde k)).toReal < (f x).toReal + η := by
        have : (min (δ₀ / 4) 1 + 1 + 1) * (1 / ((k : ℝ) + 2)) =
            min (δ₀ / 4) 1 / ((k : ℝ) + 2) + 1 / ((k : ℝ) + 2) + 1 / ((k : ℝ) + 2) := by ring
        linarith
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith
    have hwk_inner_pos (k : ℕ) : 0 < ⟪wk k, vk k⟫_ℝ := by
      have h1 := hwk_yk k
      have hdecomp : yk k - zk k = tk k • vk k := by dsimp [yk]; abel
      rw [hdecomp, real_inner_smul_right] at h1
      have hpos : ((k : ℝ) + 2) * tk k < tk k * ⟪wk k, vk k⟫_ℝ := h1
      have hgt : (k : ℝ) + 2 < ⟪wk k, vk k⟫_ℝ := by nlinarith [(htk_mem k).1]
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have hwk_norm_gt (k : ℕ) : ((k : ℝ) + 2) / 2 < ‖wk k‖ := by
      have h1 := hwk_yk k
      have hdecomp : yk k - zk k = tk k • vk k := by dsimp [yk]; abel
      rw [hdecomp, real_inner_smul_right] at h1
      have hgt : (k : ℝ) + 2 < ⟪wk k, vk k⟫_ℝ := by nlinarith [(htk_mem k).1]
      have hcs : ⟪wk k, vk k⟫_ℝ ≤ ‖wk k‖ * 2 := by
        calc ⟪wk k, vk k⟫_ℝ ≤ ‖wk k‖ * ‖vk k‖ := real_inner_le_norm _ _
          _ ≤ ‖wk k‖ * 2 := mul_le_mul_of_nonneg_left (hvk_norm_le k) (norm_nonneg _)
      linarith
    have hwk_norm_pos (k : ℕ) : 0 < ‖wk k‖ := by
      have := hwk_norm_gt k; linarith [Nat.cast_nonneg (α := ℝ) k]
    have hwk_inv_lim : Tendsto (fun k ↦ ‖wk k‖⁻¹) atTop (𝓝 0) := by
      refine squeeze_zero (g := fun k : ℕ ↦ 2 * (1 / ((k : ℝ) + 1 + 1)))
        (fun k ↦ inv_nonneg.2 (norm_nonneg _)) (fun k ↦ ?_) ?_
      · rw [inv_le_comm₀ (hwk_norm_pos k) (by positivity)]
        have := hwk_norm_gt k
        calc (2 * (1 / ((k : ℝ) + 1 + 1)))⁻¹ = ((k : ℝ) + 2) / 2 := by field_simp; ring
          _ ≤ ‖wk k‖ := this.le
      · simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul
          ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1))
    let uk : ℕ → H := fun k ↦ ‖wk k‖⁻¹ • wk k
    have huk_sphere (k : ℕ) : uk k ∈ Metric.sphere (0 : H) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.2 (norm_nonneg _)), inv_mul_cancel₀ (hwk_norm_pos k).ne']
    obtain ⟨wstar, hwstar_mem, ψ, hψ, huk_sub⟩ :=
      (isCompact_sphere (0 : H) 1).tendsto_subseq huk_sphere
    have hwstar_hzn : wstar ∈ VariationalAnalysis.innerHorizonSubdiff f x := by
      rw [VariationalAnalysis.mem_innerHorizonSubdiff_iff,
        VariationalAnalysis.mem_horizonSubdiff_iff]
      refine ⟨hf.ne_bot, hf.ne_top, xtilde ∘ ψ, fun m ↦ innerSL ℝ (wk (ψ m)),
        fun m ↦ ‖wk (ψ m)‖⁻¹, fun m ↦ inv_pos.2 (hwk_norm_pos (ψ m)),
        hwk_inv_lim.comp hψ.tendsto_atTop, fun m ↦
          VariationalAnalysis.mem_innerFrechetSubdiff_iff.1 (hwk_f_reg (ψ m)),
        hxtilde_lim.comp hψ.tendsto_atTop, hfxtilde_lim.comp hψ.tendsto_atTop, ?_⟩
      have heq : (fun m ↦ ‖wk (ψ m)‖⁻¹ • innerSL ℝ (wk (ψ m))) =
          fun m ↦ innerSL ℝ (uk (ψ m)) := by
        ext m v; simp [uk, innerSL_apply_apply]
      rw [heq]
      exact ((innerSL ℝ).continuous.tendsto wstar).comp huk_sub
    have hvk_lim : Tendsto vk atTop (𝓝 u) := by
      refine tendsto_iff_norm_sub_tendsto_zero.2
        (squeeze_zero (g := fun k : ℕ ↦ 1 / ((k : ℝ) + 1 + 1))
          (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) ?_)
      · have h1 := Metric.mem_ball.1 (hvk_ball k); rw [dist_eq_norm] at h1
        calc ‖vk k - u‖ ≤ εk k := h1.le
          _ ≤ min (δ₀ / 4) 1 / ((k : ℝ) + 2) ^ 2 := min_le_right _ _
          _ ≤ 1 / ((k : ℝ) + 1 + 1) := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith [min_le_right (δ₀ / 4) 1, Nat.cast_nonneg (α := ℝ) k]
      · exact ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
          (tendsto_add_atTop_nat 1)).congr fun k ↦ by simp
    have hinner_ge : 0 ≤ ⟪wstar, u⟫_ℝ := by
      refine ge_of_tendsto' (huk_sub.inner (hvk_lim.comp hψ.tendsto_atTop)) fun m ↦ ?_
      dsimp [uk]; rw [real_inner_smul_left]
      exact mul_nonneg (inv_nonneg.2 (norm_nonneg _)) (hwk_inner_pos (ψ m)).le
    have hinner_lt : ⟪wstar, u⟫_ℝ < 0 := by
      have h1 := hu_inner_le wstar hwstar_hzn
      have hw1 : ‖wstar‖ = 1 := by simpa using hwstar_mem
      rw [hw1, real_inner_comm] at h1; linarith [hc₁]
    linarith

/-! ### Cone-Monotone Decomposition (`[BBL03, Proposition 8]`) -/

/-- `g : H → ℝ` is **cone-antitone** (`K`-nonincreasing) on `U : Set H` with respect to
`K : Set H` if `g (y + w) ≤ g y` whenever `y ∈ U`, `y + w ∈ U`, and `w ∈ K`. -/
@[expose]
def IsConeAntitoneOn (K U : Set H) (g : H → ℝ) : Prop :=
  ∀ ⦃y w : H⦄, y ∈ U → y + w ∈ U → w ∈ K → g (y + w) ≤ g y

/-- `g : H → ℝ` is **cone-monotone** on `U : Set H` with respect to `K : Set H` if either
`g (y + w) ≤ g y` (`K`-nonincreasing) or `g y ≤ g (y + w)` (`K`-nondecreasing) for all
`y, y + w ∈ U` and `w ∈ K`. -/
@[expose]
def IsConeMonotoneOn (K U : Set H) (g : H → ℝ) : Prop :=
  IsConeAntitoneOn K U g ∨ IsConeAntitoneOn K U (-g)

/-- **Cone-Monotone Decomposition of Continuous Directionally Lipschitz Functions**
(`[BBL03, Proposition 8]`): a continuous function `f : H → ℝ` on a nontrivial Hilbert space `H`
is directionally Lipschitz at `x` if and only if on some neighborhood `U ∈ 𝓝 x`, `f = g + l`
where `g` is monotone with respect to a convex cone `K` with nonempty interior and `l` is a
continuous linear functional. -/
theorem isDirectionallyLipschitzAt_iff_exists_coneMonotone_add_linear [Nontrivial H]
    {f : H → ℝ} (hf : Continuous f) (x : H) :
    IsDirectionallyLipschitzAt (fun z ↦ (f z : EReal)) x ↔
      ∃ (U K : Set H) (g : H → ℝ) (l : H →L[ℝ] ℝ),
        U ∈ 𝓝 x ∧ Convex ℝ K ∧ IsCone K ∧ (interior K).Nonempty ∧
        IsConeMonotoneOn K U g ∧ ∀ z ∈ U, f z = g z + l z := by
  classical
  refine ⟨fun ⟨_, _, u, ε, M, hu, hε, hDL⟩ ↦ ?_,
    fun ⟨U, K, g, l, hU, _, hK_cone, hK_int, hmono, hrepr⟩ ↦ ?_⟩
  · let ε' : ℝ := min ε (1 / 2)
    have hε' : 0 < ε' := lt_min hε (by norm_num)
    obtain ⟨δ, hδ, hball_δ⟩ := Metric.mem_nhds_iff.1
      ((hf.continuousAt (x := x)).eventually (Metric.ball_mem_nhds (f x) hε'))
    let r : ℝ := min (ε' / 4) (δ / 2)
    have hr : 0 < r := lt_min (by positivity) (half_pos hδ)
    let U : Set H := Metric.ball x r
    let B₀ : Set H := Metric.closedBall u (ε' / 2)
    let K : Set H := {w : H | ∃ (t : ℝ) (v : H), 0 ≤ t ∧ v ∈ B₀ ∧ w = t • v}
    let l : H →L[ℝ] ℝ := (2 * |M| + 2) • innerSL ℝ u
    let g : H → ℝ := fun z ↦ f z - l z
    have hK_cone : IsCone K := by
      refine ⟨⟨0, u, le_rfl, Metric.mem_closedBall_self (by positivity), by simp⟩, ?_⟩
      rintro w ⟨t, v, ht, hv, rfl⟩ c hc
      exact ⟨c * t, v, mul_nonneg hc ht, hv, (mul_smul c t v).symm⟩
    have hK_conv : Convex ℝ K := by
      rintro _ ⟨t₁, v₁, ht₁, hv₁, rfl⟩ _ ⟨t₂, v₂, ht₂, hv₂, rfl⟩ a b ha hb hab
      rcases eq_or_lt_of_le (add_nonneg (mul_nonneg ha ht₁) (mul_nonneg hb ht₂)) with hs0 | hs_pos
      · have h1 : a * t₁ = 0 := le_antisymm (by linarith [mul_nonneg hb ht₂]) (mul_nonneg ha ht₁)
        have h2 : b * t₂ = 0 := le_antisymm (by linarith [mul_nonneg ha ht₁]) (mul_nonneg hb ht₂)
        refine ⟨0, u, le_rfl, Metric.mem_closedBall_self (by positivity), ?_⟩
        simp [smul_smul, h1, h2]
      · let s : ℝ := a * t₁ + b * t₂
        refine ⟨s, ((a * t₁) / s) • v₁ + ((b * t₂) / s) • v₂, hs_pos.le, ?_, ?_⟩
        · refine (convex_closedBall u (ε' / 2)) hv₁ hv₂ (div_nonneg (mul_nonneg ha ht₁) hs_pos.le)
            (div_nonneg (mul_nonneg hb ht₂) hs_pos.le) ?_
          rw [← add_div, div_self hs_pos.ne']
        · rw [smul_add, smul_smul, smul_smul]
          congr 1 <;> rw [smul_smul, mul_div_cancel₀ _ hs_pos.ne']
    have hK_int : (interior K).Nonempty := by
      refine ⟨u, mem_interior_iff_mem_nhds.2 (Metric.mem_nhds_iff.2
        ⟨ε' / 2, half_pos hε', fun v hv ↦ ⟨1, v, zero_le_one, Metric.ball_subset_closedBall hv,
          (one_smul ℝ v).symm⟩⟩)⟩
    have hg_anti : IsConeAntitoneOn K U g := by
      rintro y w hy hyw ⟨t, v, ht, hv, rfl⟩
      rcases eq_or_lt_of_le ht with rfl | ht_pos
      · simp [g]
      · have hε'2 : ε' ≤ 1 / 2 := min_le_right _ _
        have hv_norm_ge : 1 / 2 ≤ ‖v‖ := by
          have hv1 := Metric.mem_closedBall.1 hv; rw [dist_eq_norm] at hv1
          have htri : ‖u‖ ≤ ‖v‖ + ‖u - v‖ := by
            simpa [sub_add_cancel] using norm_add_le v (u - v)
          rw [norm_sub_rev] at htri; linarith
        have htw_norm : ‖t • v‖ < 2 * r := by
          have hy1 := Metric.mem_ball.1 hy; rw [dist_eq_norm] at hy1
          have hyw1 := Metric.mem_ball.1 hyw; rw [dist_eq_norm] at hyw1
          calc ‖t • v‖ = ‖(y + t • v - x) - (y - x)‖ := by abel_nf
            _ ≤ ‖y + t • v - x‖ + ‖y - x‖ := norm_sub_le _ _
            _ < 2 * r := by linarith
        have ht_le_ε : t ≤ ε := by
          rw [norm_smul, Real.norm_of_nonneg ht_pos.le] at htw_norm
          have ht4 : t < 4 * r := by nlinarith
          calc t ≤ 4 * r := ht4.le
            _ ≤ 4 * (ε' / 4) := by linarith [min_le_left (ε' / 4) (δ / 2)]
            _ = ε' := by ring
            _ ≤ ε := min_le_left _ _
        have hv_ball_ε : v ∈ Metric.ball u ε := by
          rw [Metric.mem_ball, dist_eq_norm]
          have hv1 := Metric.mem_closedBall.1 hv; rw [dist_eq_norm] at hv1
          linarith [half_lt_self hε', min_le_left ε (1 / 2)]
        have hy_ball_ε : y ∈ Metric.ball x ε := by
          rw [Metric.mem_ball, dist_eq_norm]
          have hy1 := Metric.mem_ball.1 hy; rw [dist_eq_norm] at hy1
          linarith [min_le_left (ε' / 4) (δ / 2), min_le_left ε (1 / 2)]
        have hfy_diff : |(f y : EReal).toReal - (f x : EReal).toReal| < ε := by
          simp only [EReal.toReal_coe]
          have hy1 := Metric.mem_ball.1 hy; rw [dist_eq_norm] at hy1
          have hy_δ : y ∈ Metric.ball x δ := Metric.mem_ball.2 (by
            rw [dist_eq_norm]; linarith [min_le_right (ε' / 4) (δ / 2)])
          have hb := Metric.mem_ball.1 (hball_δ hy_δ); rw [Real.dist_eq] at hb
          exact hb.trans_le (min_le_left _ _)
        have hf_step := EReal.coe_le_coe_iff.1 (hDL hv_ball_ε hy_ball_ε
          (EReal.coe_ne_bot _) (EReal.coe_ne_top _) hfy_diff ⟨ht_pos, ht_le_ε⟩)
        simp only [EReal.toReal_coe] at hf_step
        have huv_ge : 1 / 2 ≤ ⟪u, v⟫_ℝ := by
          have hv1 := Metric.mem_closedBall.1 hv; rw [dist_eq_norm] at hv1
          have hcs : ⟪u, u - v⟫_ℝ ≤ ‖u‖ * ‖u - v‖ := real_inner_le_norm _ _
          rw [norm_sub_rev, hu, one_mul] at hcs
          have heq : ⟪u, v⟫_ℝ = ⟪u, u⟫_ℝ - ⟪u, u - v⟫_ℝ := by rw [inner_sub_right]; ring
          rw [real_inner_self_eq_norm_sq, hu, one_pow] at heq
          linarith
        have hl_diff : t * M ≤ l (y + t • v) - l y := by
          have heq : l (y + t • v) - l y = t * ((2 * |M| + 2) * ⟪u, v⟫_ℝ) := by
            simp only [l, map_add, map_smul, FunLike.coe_smul, Pi.smul_apply,
              innerSL_apply_apply, smul_eq_mul]; ring
          rw [heq]
          refine mul_le_mul_of_nonneg_left ?_ ht_pos.le
          nlinarith [le_abs_self M, abs_nonneg M]
        dsimp [g]; linarith
    exact ⟨U, K, g, l, Metric.ball_mem_nhds x hr, hK_conv, hK_cone, hK_int,
      Or.inl hg_anti, fun z _ ↦ by simp [g]⟩
  · obtain ⟨u₀, hu₀⟩ := hK_int
    obtain ⟨r₀, hr₀, hball_r₀⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hu₀)
    obtain ⟨e, he⟩ := exists_unit_vector (H := H)
    let u₁ : H := if u₀ = 0 then (r₀ / 2) • e else u₀
    have hu₁_ne : u₁ ≠ 0 := by
      dsimp [u₁]; split_ifs with h0
      · intro h
        rcases smul_eq_zero.1 h with h1 | h2
        · linarith
        · simp [h2] at he
      · exact h0
    have hu₁_int : u₁ ∈ interior K := by
      dsimp [u₁]; split_ifs with h0
      · rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
        refine ⟨r₀ / 2, half_pos hr₀, fun v hv ↦ hball_r₀ ?_⟩
        rw [h0, Metric.mem_ball, dist_zero_right]
        rw [Metric.mem_ball, dist_eq_norm] at hv
        calc ‖v‖ = ‖(v - (r₀ / 2) • e) + (r₀ / 2) • e‖ := by abel_nf
          _ ≤ ‖v - (r₀ / 2) • e‖ + ‖(r₀ / 2) • e‖ := norm_add_le _ _
          _ < r₀ / 2 + (r₀ / 2) * 1 := by
              rw [norm_smul, Real.norm_of_nonneg (half_pos hr₀).le, he]; linarith
          _ = r₀ := by ring
      · exact hu₀
    let u : H := ‖u₁‖⁻¹ • u₁
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 (norm_nonneg u₁)),
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hu₁_ne)]
    have hu_int : u ∈ interior K := by
      obtain ⟨s₀, hs₀, hball_s₀⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hu₁_int)
      rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
      refine ⟨s₀ / ‖u₁‖, div_pos hs₀ (norm_pos_iff.2 hu₁_ne), fun v hv ↦ ?_⟩
      have hscale : ‖u₁‖ • v ∈ Metric.ball u₁ s₀ := by
        rw [Metric.mem_ball, dist_eq_norm] at hv ⊢
        have heq : ‖u₁‖ • v - u₁ = ‖u₁‖ • (v - u) := by
          dsimp [u]; rw [smul_sub, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hu₁_ne), one_smul]
        rw [heq, norm_smul, Real.norm_of_nonneg (norm_nonneg u₁)]
        exact (mul_lt_mul_of_pos_left hv (norm_pos_iff.2 hu₁_ne)).trans_le
          (by rw [mul_div_cancel₀ _ (norm_ne_zero_iff.2 hu₁_ne)])
      have hmem_s := hball_s₀ hscale
      simpa [u, smul_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 hu₁_ne)] using
        hK_cone.2 _ hmem_s _ (inv_nonneg.2 (norm_nonneg u₁))
    obtain ⟨r₁, hr₁, hball_r₁⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hu_int)
    obtain ⟨r₂, hr₂, hball_r₂⟩ := Metric.mem_nhds_iff.1 hU
    let ε : ℝ := min (min r₁ (r₂ / 3)) (1 / 2)
    have hε : 0 < ε := lt_min (lt_min hr₁ (by positivity)) (by norm_num)
    have hε_r2 : ε ≤ r₂ := ((min_le_left _ _).trans (min_le_right _ _)).trans (by linarith)
    refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, ?_⟩
    rcases hmono with hanti | hmono_neg
    · refine ⟨u, ε, 2 * ‖l‖, hu_norm, hε, fun v z t hv hz _ _ _ ht ↦ ?_⟩
      have hv_K : v ∈ K := hball_r₁ (Metric.ball_subset_ball
        ((min_le_left _ _).trans (min_le_left _ _)) hv)
      have htv_K : t • v ∈ K := hK_cone.2 _ hv_K _ ht.1.le
      have hz_U : z ∈ U := hball_r₂ (Metric.ball_subset_ball hε_r2 hz)
      have hv_norm : ‖v‖ ≤ 2 := by
        have hv1 := Metric.mem_ball.1 hv; rw [dist_eq_norm] at hv1
        have htri : ‖v‖ ≤ ‖u‖ + ‖v - u‖ := by simpa using norm_add_le u (v - u)
        linarith [min_le_right (min r₁ (r₂ / 3)) (1 / 2)]
      have hztv_U : z + t • v ∈ U := by
        refine hball_r₂ (Metric.mem_ball.2 ?_)
        rw [dist_eq_norm]
        have hz1 := Metric.mem_ball.1 hz; rw [dist_eq_norm] at hz1
        have htri : ‖z + t • v - x‖ ≤ ‖z - x‖ + ‖t • v‖ := by
          rw [show z + t • v - x = (z - x) + t • v by abel]; exact norm_add_le _ _
        rw [norm_smul, Real.norm_of_nonneg ht.1.le] at htri
        have hε_r2_3 : ε ≤ r₂ / 3 := (min_le_left _ _).trans (min_le_right _ _)
        nlinarith [ht.1, ht.2]
      have hg_le := hanti hz_U hztv_U htv_K
      rw [EReal.coe_le_coe_iff, EReal.toReal_coe, hrepr _ hz_U, hrepr _ hztv_U]
      have hl_le : l (z + t • v) - l z ≤ t * (2 * ‖l‖) := by
        rw [map_add, map_smul, smul_eq_mul, add_sub_cancel_left]
        refine mul_le_mul_of_nonneg_left ?_ ht.1.le
        calc l v ≤ ‖l v‖ := Real.le_norm_self _
          _ ≤ ‖l‖ * ‖v‖ := l.le_opNorm v
          _ ≤ ‖l‖ * 2 := mul_le_mul_of_nonneg_left hv_norm (norm_nonneg l)
          _ = 2 * ‖l‖ := mul_comm _ _
      linarith
    · refine ⟨-u, ε, 2 * ‖l‖, by rw [norm_neg, hu_norm], hε, fun v z t hv hz _ _ _ ht ↦ ?_⟩
      have hneg_v_ball : -v ∈ Metric.ball u ε := by
        rw [Metric.mem_ball, dist_eq_norm] at hv ⊢
        have heq : ‖-v - u‖ = ‖v - -u‖ := by
          rw [← norm_neg (-v - u)]; congr 1; abel
        rwa [heq]
      have hneg_v_K : -v ∈ K := hball_r₁ (Metric.ball_subset_ball
        ((min_le_left _ _).trans (min_le_left _ _)) hneg_v_ball)
      have htv_neg_K : -(t • v) ∈ K := by
        rw [← smul_neg]; exact hK_cone.2 _ hneg_v_K _ ht.1.le
      have hz_U : z ∈ U := hball_r₂ (Metric.ball_subset_ball hε_r2 hz)
      have hv_norm : ‖v‖ ≤ 2 := by
        have hv1 := Metric.mem_ball.1 hv; rw [dist_eq_norm] at hv1
        have htri : ‖v‖ ≤ ‖-u‖ + ‖v - -u‖ := by simpa using norm_add_le (-u) (v - -u)
        rw [norm_neg, hu_norm] at htri
        linarith [min_le_right (min r₁ (r₂ / 3)) (1 / 2)]
      have hztv_U : z + t • v ∈ U := by
        refine hball_r₂ (Metric.mem_ball.2 ?_)
        rw [dist_eq_norm]
        have hz1 := Metric.mem_ball.1 hz; rw [dist_eq_norm] at hz1
        have htri : ‖z + t • v - x‖ ≤ ‖z - x‖ + ‖t • v‖ := by
          rw [show z + t • v - x = (z - x) + t • v by abel]; exact norm_add_le _ _
        rw [norm_smul, Real.norm_of_nonneg ht.1.le] at htri
        have hε_r2_3 : ε ≤ r₂ / 3 := (min_le_left _ _).trans (min_le_right _ _)
        nlinarith [ht.1, ht.2]
      have hg_le : g (z + t • v) ≤ g z := by
        have h1 := hmono_neg hztv_U (by simpa [add_neg_cancel_right] using hz_U) htv_neg_K
        simp only [Pi.neg_apply, add_neg_cancel_right, neg_le_neg_iff] at h1
        exact h1
      rw [EReal.coe_le_coe_iff, EReal.toReal_coe, hrepr _ hz_U, hrepr _ hztv_U]
      have hl_le : l (z + t • v) - l z ≤ t * (2 * ‖l‖) := by
        rw [map_add, map_smul, smul_eq_mul, add_sub_cancel_left]
        refine mul_le_mul_of_nonneg_left ?_ ht.1.le
        calc l v ≤ ‖l v‖ := Real.le_norm_self _
          _ ≤ ‖l‖ * ‖v‖ := l.le_opNorm v
          _ ≤ ‖l‖ * 2 := mul_le_mul_of_nonneg_left hv_norm (norm_nonneg l)
          _ = 2 * ‖l‖ := mul_comm _ _
      linarith

end DirectionallyLipschitz

end Papers.arxiv_2107_04918
