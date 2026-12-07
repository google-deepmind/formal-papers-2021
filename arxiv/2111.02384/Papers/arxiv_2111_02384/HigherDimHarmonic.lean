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

public import Papers.arxiv_2111_02384.Burgeth
public import Papers.arxiv_2111_02384.HilbertHalfSpace
public import Papers.arxiv_2111_02384.KalajAndDerivatives
public import Papers.arxiv_2111_02384.PluriharmonicSchwarz

import PaperLib.Probability.Moments.UniformSphere
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic

/-!
# Higher-Dimensional Harmonic Boundary Schwarz Lemmas (`arxiv-2111.02384`)

This module formalizes the higher-dimensional harmonic boundary Schwarz lemmas and their sharp
spherical-cap extremal mappings from Sections 2 and 4 of M. Mateljević and N. Mutavdžić,
*"The Boundary Schwarz lemma for harmonic and pluriharmonic mappings and some generalisations"*
(`arXiv:2111.02384v5`, source `SchNM_MM_Malay.tex`):

1. **Theorem 2.12 (`\label{DKalHil}`, `SchNM_MM_Malay.tex:731-774`)**: boundary radial derivative
   `limsup` and `closedBall`/`DifferentiableAt` boundary-normal lower bounds with Kalaj's
   constant `C_n` (`kalajConstant n`) for harmonic mappings `Bⁿ → 𝔹 ⊂ H` into a complex Hilbert
   space with `f 0 = 0`, together with sharpness of `2 / π` in dimension `n = 2`.
2. **Theorem 4.4 (`\label{harmonic_bugheth}`, `SchNM_MM_Malay.tex:1091-1111`)**: general
   higher-dimensional harmonic boundary Schwarz lemma `Bⁿ → B_E₂` with Burgeth's constant
   `D_n(⟪f 0, y₀⟫)` (`burgethConstant n (inner ℝ (f 0) y₀)`), together with sharpness for every
   `n ≥ 2` and `a ∈ (-1, 1)` realized by the scalar spherical-cap Poisson extremal along `y₀`.

All results are proved under standard Lean axioms without additional axioms.

## Main declarations

* `Papers.«arxiv-2111.02384».theorem_2_11_limsup`,
  `Papers.«arxiv-2111.02384».theorem_2_11_limsup_of_isBoundedUnder`,
  `Papers.«arxiv-2111.02384».theorem_2_11_fderiv`,
  `Papers.«arxiv-2111.02384».theorem_2_11_differentiableAt`,
  `Papers.«arxiv-2111.02384».theorem_2_11_sharp_two`: Theorem 2.12 (`\label{DKalHil}`) and `n = 2`
  sharpness.
* `Papers.«arxiv-2111.02384».theorem_4_4_limsup`,
  `Papers.«arxiv-2111.02384».theorem_4_4_limsup_of_isBoundedUnder`,
  `Papers.«arxiv-2111.02384».theorem_4_4_fderiv`,
  `Papers.«arxiv-2111.02384».theorem_4_4_differentiableAt`,
  `Papers.«arxiv-2111.02384».theorem_4_4_sharp`: Theorem 4.4 (`\label{harmonic_bugheth}`) and
  sharpness for all `n ≥ 2` and `a ∈ (-1, 1)`.

## Source correspondence

* `SchNM_MM_Malay.tex:731-774` (`\label{DKalHil}`): Theorem 2.12 and sharpness at `n = 2`.
* `SchNM_MM_Malay.tex:1091-1111` (`\label{harmonic_bugheth}`): Theorem 4.4 and sharpness via the
  Burgeth spherical-cap extremal.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2111_02384

open Filter InnerProductSpace MeasureTheory Metric ProbabilityTheory Real Set
open scoped ENNReal RealInnerProductSpace Topology

/-! ### 1. Shared Radial Mean-Value and Limsup Helpers -/

section RadialHelpers

private lemma mapsTo_unit_ray_ball {n : ℕ} {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1) :
    MapsTo (fun r : ℝ ↦ r • v) (Ico (0 : ℝ) 1) (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  intro r hr
  rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hr.1, hv, mul_one]
  exact hr.2

private lemma continuousOn_radial_extension {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : EuclideanSpace ℝ (Fin n) → E} {v : EuclideanSpace ℝ (Fin n)}
    {y : E} (hv : ‖v‖ = 1)
    (hf_cont : ContinuousOn f (ball (0 : EuclideanSpace ℝ (Fin n)) 1))
    (hlim : Tendsto f (𝓝[ball (0 : EuclideanSpace ℝ (Fin n)) 1] v) (𝓝 y))
    {φ : E →L[ℝ] ℝ} (hφy : φ y = 1) :
    ContinuousOn (fun r : ℝ ↦ if r < 1 then φ (f (r • v)) else 1) (Icc (0 : ℝ) 1) := by
  let g : ℝ → ℝ := fun r ↦ if r < 1 then φ (f (r • v)) else 1
  intro r hr
  rcases eq_or_lt_of_le hr.2 with rfl | hr1
  · rw [ContinuousWithinAt]
    change Tendsto g (𝓝[Icc (0 : ℝ) 1] 1) (𝓝 (g 1))
    rw [show g 1 = 1 by simp [g]]
    have hray : Tendsto (fun s : ℝ ↦ s • v) (𝓝[Ico (0 : ℝ) 1] 1)
        (𝓝[ball (0 : EuclideanSpace ℝ (Fin n)) 1] v) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hcont : ContinuousAt (fun s : ℝ ↦ s • v) 1 :=
          continuousAt_id.smul continuousAt_const
        simpa only [one_smul] using (hcont.tendsto.mono_left nhdsWithin_le_nhds)
      · filter_upwards [self_mem_nhdsWithin] with s hs
        exact mapsTo_unit_ray_ball hv hs
    have hlim_ico : Tendsto g (𝓝[Ico (0 : ℝ) 1] 1) (𝓝 1) := by
      have hcomp := (φ.continuous.continuousAt.tendsto.comp hlim).comp hray
      rw [hφy] at hcomp
      refine hcomp.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      simp [g, hs.2]
    have hlim_one : Tendsto g (𝓝[{1}] 1) (𝓝 1) := by
      rw [nhdsWithin_singleton, Filter.Tendsto, Filter.map_pure, show g 1 = 1 by simp [g]]
      exact pure_le_nhds 1
    rw [← Ico_union_right zero_le_one, nhdsWithin_union]
    exact tendsto_sup.mpr ⟨hlim_ico, hlim_one⟩
  · have hev : g =ᶠ[𝓝 r] fun s ↦ φ (f (s • v)) := by
      filter_upwards [Iio_mem_nhds hr1] with s (hs : s < 1)
      simp [g, hs]
    have hmem : r • v ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 := mapsTo_unit_ray_ball hv ⟨hr.1, hr1⟩
    have hray_cont : ContinuousAt (fun s : ℝ ↦ s • v) r :=
      continuousAt_id.smul continuousAt_const
    have hcont_at : ContinuousAt (fun s : ℝ ↦ φ (f (s • v))) r :=
      φ.continuous.continuousAt.tendsto.comp
        ((hf_cont.continuousAt (isOpen_ball.mem_nhds hmem)).tendsto.comp hray_cont.tendsto)
    exact (hcont_at.congr hev.symm).continuousWithinAt

private lemma hasDerivAt_radial_extension {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : EuclideanSpace ℝ (Fin n) → E} {v : EuclideanSpace ℝ (Fin n)}
    (hv : ‖v‖ = 1) (hf : HarmonicOnNhd f (ball (0 : EuclideanSpace ℝ (Fin n)) 1))
    (φ : E →L[ℝ] ℝ) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun s : ℝ ↦ if s < 1 then φ (f (s • v)) else 1)
      (φ (fderiv ℝ f (r • v) v)) r := by
  have hmem : r • v ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    mapsTo_unit_ray_ball hv ⟨hr.1.le, hr.2⟩
  have hdiff : DifferentiableAt ℝ f (r • v) :=
    (hf (r • v) hmem).1.differentiableAt (by norm_num)
  have hray : HasDerivAt (fun s : ℝ ↦ s • v) v r := by
    simpa only [one_smul] using (hasDerivAt_id' r).smul_const v
  have hf_ray : HasDerivAt (fun s : ℝ ↦ f (s • v)) (fderiv ℝ f (r • v) v) r :=
    hdiff.hasFDerivAt.comp_hasDerivAt r hray
  have hcomp : HasDerivAt (fun s : ℝ ↦ φ (f (s • v))) (φ (fderiv ℝ f (r • v) v)) r :=
    φ.hasFDerivAt.comp_hasDerivAt r hf_ray
  have hev : (fun s : ℝ ↦ φ (f (s • v))) =ᶠ[𝓝 r]
      fun s : ℝ ↦ if s < 1 then φ (f (s • v)) else 1 := by
    filter_upwards [Iio_mem_nhds hr.2] with s (hs : s < 1)
    simp [hs]
  exact hcomp.congr_of_eventuallyEq hev.symm

private lemma frequently_nhdsLT_of_forall_Ioo {P : ℝ → Prop}
    (h : ∀ t ∈ Ioo (0 : ℝ) 1, ∃ d ∈ Ioo t 1, P d) :
    ∃ᶠ r in 𝓝[<] (1 : ℝ), P r := by
  rw [frequently_nhdsWithin_iff, Metric.nhds_basis_ball.frequently_iff]
  intro ε hε
  let t : ℝ := max (1 / 2) (1 - ε / 2)
  have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have ht1 : t < 1 := max_lt (by norm_num) (by linarith)
  obtain ⟨d, hd, hPd⟩ := h t ⟨ht0, ht1⟩
  refine ⟨d, ?_, hPd, hd.2⟩
  rw [mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hd.2)]
  have h1 : 1 - ε / 2 ≤ t := le_max_right _ _
  linarith [hd.1]

private lemma ereal_le_limsup_of_frequently_lt {u : ℝ → ℝ} {c : ℝ}
    (h : ∃ᶠ r in 𝓝[<] (1 : ℝ), c < u r) :
    (c : EReal) ≤ Filter.limsup (fun r : ℝ ↦ ((u r : ℝ) : EReal)) (𝓝[<] 1) := by
  refine Filter.le_limsup_of_frequently_le (h.mono fun r hr ↦ ?_)
  exact EReal.coe_le_coe_iff.mpr hr.le

end RadialHelpers

/-! ### 2. Theorem 2.12 (`\label{DKalHil}`) -/

section Theorem211

private lemma theorem_2_11_radial_quotient {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {n : ℕ} (hn : 2 ≤ n)
    {f : EuclideanSpace ℝ (Fin n) → H} {a : EuclideanSpace ℝ (Fin n)}
    (ha : a ∈ Metric.sphere 0 1) {b : H} (hb : b ∈ Metric.sphere 0 1)
    (hf : HarmonicOnNhd f (ball 0 1)) (hmaps : MapsTo f (ball 0 1) (ball 0 1))
    (hf0 : f 0 = 0) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    (1 - harmonicExtremalUpper n (1 / 2) t) / (1 - t) ≤
      (1 - (inner ℂ b (f (t • a))).re) / (1 - t) := by
  have ha_norm : ‖a‖ = 1 := mem_sphere_zero_iff_norm.mp ha
  have hb_norm : ‖b‖ = 1 := mem_sphere_zero_iff_norm.mp hb
  let φ : H →L[ℝ] ℝ := Complex.reCLM.comp ((innerSL ℂ b).restrictScalars ℝ)
  let u : EuclideanSpace ℝ (Fin n) → ℝ := φ ∘ f
  have hu : HarmonicOnNhd u (ball 0 1) := fun x hx ↦ (hf x hx).comp_CLM φ
  have hu_bd : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, u x ∈ Ioo (-1 : ℝ) 1 := by
    intro x hx
    have hfx : ‖f x‖ < 1 := mem_ball_zero_iff.mp (hmaps hx)
    have habs : |u x| < 1 := by
      calc |u x| = |(inner ℂ b (f x)).re| := rfl
        _ ≤ ‖inner ℂ b (f x)‖ := Complex.abs_re_le_norm _
        _ ≤ ‖b‖ * ‖f x‖ := norm_inner_le_norm b (f x)
        _ = ‖f x‖ := by rw [hb_norm, one_mul]
        _ < 1 := hfx
    exact abs_lt.mp habs
  have hu0 : u 0 = 0 := by simp [u, φ, hf0]
  have hmem : t • a ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 := mapsTo_unit_ray_ball ha_norm ht
  have hburg := (burgeth_harmonic hn hu hu_bd hu0 hmem).2
  have hnorm_ta : ‖t • a‖ = t := by
    rw [norm_smul, Real.norm_of_nonneg ht.1, ha_norm, mul_one]
  rw [hnorm_ta, show ((0 : ℝ) + 1) / 2 = 1 / 2 by norm_num] at hburg
  have heq : u (t • a) = (inner ℂ b (f (t • a))).re := rfl
  exact div_le_div_of_nonneg_right (by linarith [hburg, heq]) (sub_nonneg.mpr ht.2.le)

/-- **Theorem 2.12 (`\label{DKalHil}`, radial `limsup` form)**: for `2 ≤ n` and a harmonic
mapping `f : Bⁿ → 𝔹 ⊂ H` into a complex inner product space with `f 0 = 0` and radial/interior
limit `b ∈ ∂𝔹` at `a ∈ ∂Bⁿ`, there exist points `d • a` arbitrarily close to `a` where
`kalajConstant n < ‖fderiv ℝ f (d • a) a‖`, and `kalajConstant n ≤ limsup_{r → 1⁻} ‖D_r f(ra)‖`
in `EReal`. -/
theorem theorem_2_11_limsup {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {n : ℕ} (hn : 2 ≤ n) {f : EuclideanSpace ℝ (Fin n) → H}
    {a : EuclideanSpace ℝ (Fin n)} (ha : a ∈ Metric.sphere 0 1)
    {b : H} (hb : b ∈ Metric.sphere 0 1)
    (hf : HarmonicOnNhd f (ball 0 1))
    (hmaps : MapsTo f (ball 0 1) (ball 0 1))
    (hf0 : f 0 = 0)
    (hlim : Tendsto f (𝓝[ball 0 1] a) (𝓝 b)) :
    (∀ t ∈ Ioo (0 : ℝ) 1, ∃ d ∈ Ioo t 1, kalajConstant n < ‖fderiv ℝ f (d • a) a‖) ∧
      (∃ᶠ r in 𝓝[<] (1 : ℝ), kalajConstant n < ‖fderiv ℝ f (r • a) a‖) ∧
      ((kalajConstant n : EReal) ≤
        Filter.limsup (fun r : ℝ ↦ ((‖fderiv ℝ f (r • a) a‖ : ℝ) : EReal)) (𝓝[<] 1)) := by
  have ha_norm : ‖a‖ = 1 := mem_sphere_zero_iff_norm.mp ha
  have hb_norm : ‖b‖ = 1 := mem_sphere_zero_iff_norm.mp hb
  let φ : H →L[ℝ] ℝ := Complex.reCLM.comp ((innerSL ℂ b).restrictScalars ℝ)
  have hφb : φ b = 1 := by simp [φ, inner_self_eq_norm_sq_to_K, hb_norm]
  let u₀ : ℝ → ℝ := fun r ↦ if r < 1 then φ (f (r • a)) else 1
  let U₀ : ℝ → ℝ := harmonicExtremalUpperCl n (1 / 2)
  have hu₀_cont : ContinuousOn u₀ (Icc (0 : ℝ) 1) :=
    continuousOn_radial_extension ha_norm hf.continuousOn hlim hφb
  have hU₀_cont : ContinuousOn U₀ (Icc (0 : ℝ) 1) :=
    continuousOn_harmonicExtremalUpperCl hn (by norm_num)
  have h_forall : ∀ t ∈ Ioo (0 : ℝ) 1, ∃ d ∈ Ioo t 1, kalajConstant n < ‖fderiv ℝ f (d • a) a‖ := by
    intro t ht
    have hu₀_diff : ∀ r ∈ Ioo t 1, HasDerivAt u₀ (φ (fderiv ℝ f (r • a) a)) r := fun r hr ↦
      hasDerivAt_radial_extension ha_norm hf φ ⟨lt_trans ht.1 hr.1, hr.2⟩
    have hU₀_diff : ∀ r ∈ Ioo t 1, HasDerivAt U₀ (kalajProfile n r) r := fun r hr ↦ by
      have hev : U₀ =ᶠ[𝓝 r] harmonicExtremalUpper n (1 / 2) := by
        filter_upwards [Iio_mem_nhds hr.2] with s hs
        exact harmonicExtremalUpperCl_of_lt hs
      exact (hasDerivAt_harmonicExtremalUpper_half hn ⟨by linarith [ht.1, hr.1], hr.2⟩)
        |>.congr_of_eventuallyEq hev
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope u₀
      (fun r ↦ φ (fderiv ℝ f (r • a) a)) ht.2 (hu₀_cont.mono (Icc_subset_Icc_left ht.1.le))
      hu₀_diff
    obtain ⟨d, hd_mem, hd_eq⟩ := exists_hasDerivAt_eq_slope U₀ (kalajProfile n) ht.2
      (hU₀_cont.mono (Icc_subset_Icc_left ht.1.le)) hU₀_diff
    have hU_slope : kalajProfile n d = (1 - harmonicExtremalUpper n (1 / 2) t) / (1 - t) := by
      rw [hd_eq]
      simp [U₀, harmonicExtremalUpperCl_one, harmonicExtremalUpperCl_of_lt ht.2]
    have hu_slope : φ (fderiv ℝ f (c • a) a) = (1 - (inner ℂ b (f (t • a))).re) / (1 - t) := by
      rw [hc_eq]
      simp [u₀, φ, ht.2]
    have hquot := theorem_2_11_radial_quotient hn ha hb hf hmaps hf0 ⟨ht.1.le, ht.2⟩
    have hkal : kalajConstant n < kalajProfile n d :=
      kalajConstant_lt_kalajProfile hn ⟨by linarith [ht.1, hd_mem.1], hd_mem.2⟩
    have hcs : φ (fderiv ℝ f (c • a) a) ≤ ‖fderiv ℝ f (c • a) a‖ := by
      calc φ (fderiv ℝ f (c • a) a)
          = (inner ℂ b (fderiv ℝ f (c • a) a)).re := rfl
        _ ≤ ‖inner ℂ b (fderiv ℝ f (c • a) a)‖ := Complex.re_le_norm _
        _ ≤ ‖b‖ * ‖fderiv ℝ f (c • a) a‖ := norm_inner_le_norm _ _
        _ = ‖fderiv ℝ f (c • a) a‖ := by rw [hb_norm, one_mul]
    refine ⟨c, hc_mem, ?_⟩
    linarith [hkal, hU_slope, hquot, hu_slope, hcs]
  have h_freq : ∃ᶠ r in 𝓝[<] (1 : ℝ), kalajConstant n < ‖fderiv ℝ f (r • a) a‖ :=
    frequently_nhdsLT_of_forall_Ioo h_forall
  exact ⟨h_forall, h_freq, ereal_le_limsup_of_frequently_lt h_freq⟩

/-- **Theorem 2.12 (`\label{DKalHil}`, bounded `ℝ`-valued `limsup` form)**: under the hypotheses
of `theorem_2_11_limsup` together with a `𝓝[<] 1` upper bound on `‖fderiv ℝ f (r • a) a‖`,
`kalajConstant n ≤ Filter.limsup (fun r ↦ ‖fderiv ℝ f (r • a) a‖) (𝓝[<] 1)`. -/
theorem theorem_2_11_limsup_of_isBoundedUnder {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {n : ℕ} (hn : 2 ≤ n)
    {f : EuclideanSpace ℝ (Fin n) → H}
    {a : EuclideanSpace ℝ (Fin n)} (ha : a ∈ Metric.sphere 0 1)
    {b : H} (hb : b ∈ Metric.sphere 0 1)
    (hf : HarmonicOnNhd f (ball 0 1))
    (hmaps : MapsTo f (ball 0 1) (ball 0 1))
    (hf0 : f 0 = 0)
    (hlim : Tendsto f (𝓝[ball 0 1] a) (𝓝 b))
    (hbdd : IsBoundedUnder (· ≤ ·) (𝓝[<] (1 : ℝ)) (fun r : ℝ ↦ ‖fderiv ℝ f (r • a) a‖)) :
    kalajConstant n ≤ Filter.limsup (fun r : ℝ ↦ ‖fderiv ℝ f (r • a) a‖) (𝓝[<] 1) := by
  have hfreq := (theorem_2_11_limsup hn ha hb hf hmaps hf0 hlim).2.1
  exact Filter.le_limsup_of_frequently_le (hfreq.mono fun _ hr ↦ hr.le) hbdd

/-- **Theorem 2.12 (`\label{DKalHil}`, `closedBall`-differentiable boundary-normal form)**: if
`f : Bⁿ → 𝔹 ⊂ H` (`2 ≤ n`) is harmonic with `f 0 = 0`, `f a = b ∈ ∂𝔹` (`a ∈ ∂Bⁿ`), and `f` has
Fréchet derivative `L` within `closedBall 0 1` at `a`, then `realMixedAdjoint L b = lam • a` for
some `lam ≥ kalajConstant n > 0`, and `2 / π ≤ lam` when `n = 2`. -/
theorem theorem_2_11_fderiv {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {n : ℕ} (hn : 2 ≤ n) {f : EuclideanSpace ℝ (Fin n) → H}
    (hf : HarmonicOnNhd f (ball 0 1))
    (hmaps : MapsTo f (ball 0 1) (ball 0 1))
    (hf0 : f 0 = 0)
    {a : EuclideanSpace ℝ (Fin n)} (ha : a ∈ Metric.sphere 0 1)
    {b : H} (hb : b ∈ Metric.sphere 0 1)
    (hfa : f a = b)
    {L : EuclideanSpace ℝ (Fin n) →L[ℝ] H}
    (hdiff : HasFDerivWithinAt f L (closedBall 0 1) a) :
    ∃ lam : ℝ, 0 < lam ∧ realMixedAdjoint L b = lam • a ∧
      kalajConstant n ≤ lam ∧ (n = 2 → 2 / Real.pi ≤ lam) := by
  have hb_norm : ‖b‖ = 1 := mem_sphere_zero_iff_norm.mp hb
  obtain ⟨lam, hlam_nn, hcol, hnorm, heq, hle, hd⟩ :=
    mixed_boundary_normal_eq_smul_ball hmaps ha (by rw [hfa]; exact hb) hdiff
  rw [hfa] at hcol hd
  have htend_lam : Tendsto (fun r : ℝ ↦ (1 - (inner ℂ b (f (r • a))).re) / (1 - r))
      (𝓝[<] (1 : ℝ)) (𝓝 lam) := by
    have hsl := hasDerivWithinAt_iff_tendsto_slope.mp hd
    have hle_filter : 𝓝[<] (1 : ℝ) ≤ 𝓝[Icc (0 : ℝ) 1 \ {1}] (1 : ℝ) :=
      nhdsWithin_le_iff.mpr (mem_of_superset (Ico_mem_nhdsLT zero_lt_one) fun r hr ↦
        ⟨⟨hr.1, hr.2.le⟩, ne_of_lt hr.2⟩)
    refine (hsl.mono_left hle_filter).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : r < 1)
    have h1 : (inner ℂ b (f ((1 : ℝ) • a))).re = 1 := by
      simp [one_smul, hfa, inner_self_eq_norm_sq_to_K, hb_norm]
    rw [slope_def_field, h1]
    have hne : 1 - r ≠ 0 := sub_ne_zero.mpr hr.ne'
    have hne' : r - 1 ≠ 0 := sub_ne_zero.mpr hr.ne
    field_simp [hne, hne']; ring
  have htend_kal : Tendsto (fun r : ℝ ↦ (1 - harmonicExtremalUpper n (1 / 2) r) / (1 - r))
      (𝓝[<] (1 : ℝ)) (𝓝 (kalajConstant n)) := by
    have h := tendsto_one_sub_harmonicExtremalUpper_div hn (by norm_num : (1 / 2 : ℝ) ∈ Ioo 0 1)
    rw [show 2 * (1 / 2 : ℝ) - 1 = 0 by norm_num, burgethConstant_zero_eq_kalajConstant hn] at h
    exact h
  have hkal : kalajConstant n ≤ lam := by
    refine le_of_tendsto_of_tendsto htend_kal htend_lam ?_
    filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
    exact theorem_2_11_radial_quotient hn ha hb hf hmaps hf0 hr
  refine ⟨lam, lt_of_lt_of_le (kalajConstant_pos hn) hkal, hcol, hkal, ?_⟩
  rintro rfl
  rwa [kalajConstant_two] at hkal

/-- **Theorem 2.12 (`\label{DKalHil}`, `DifferentiableAt ℝ` corollary)**: specialization of
`theorem_2_11_fderiv` when `f` is Fréchet differentiable at `a ∈ sphere 0 1`. -/
theorem theorem_2_11_differentiableAt {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {n : ℕ} (hn : 2 ≤ n) {f : EuclideanSpace ℝ (Fin n) → H}
    (hf : HarmonicOnNhd f (ball 0 1))
    (hmaps : MapsTo f (ball 0 1) (ball 0 1))
    (hf0 : f 0 = 0)
    {a : EuclideanSpace ℝ (Fin n)} (ha : a ∈ Metric.sphere 0 1)
    {b : H} (hb : b ∈ Metric.sphere 0 1)
    (hfa : f a = b)
    (hdiff : DifferentiableAt ℝ f a) :
    ∃ lam : ℝ, 0 < lam ∧ realMixedAdjoint (fderiv ℝ f a) b = lam • a ∧
      kalajConstant n ≤ lam ∧ (n = 2 → 2 / Real.pi ≤ lam) :=
  theorem_2_11_fderiv hn hf hmaps hf0 ha hb hfa hdiff.hasFDerivAt.hasFDerivWithinAt

end Theorem211

/-! ### 3. Theorem 4.4 (`\label{harmonic_bugheth}`) -/

section Theorem44

private lemma theorem_4_4_radial_quotient {E₂ : Type*} [NormedAddCommGroup E₂]
    [InnerProductSpace ℝ E₂] {n : ℕ} (hn : 2 ≤ n)
    {f : EuclideanSpace ℝ (Fin n) → E₂} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∈ Metric.sphere 0 1) {y₀ : E₂} (hy₀ : y₀ ∈ Metric.sphere 0 1)
    (hf : HarmonicOnNhd f (ball 0 1)) (hmaps : MapsTo f (ball 0 1) (ball 0 1))
    {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    let a : ℝ := inner ℝ (f 0) y₀
    (1 - harmonicExtremalUpper n ((a + 1) / 2) t) / (1 - t) ≤
      (1 - inner ℝ (f (t • x₀)) y₀) / (1 - t) := by
  intro a
  have hx₀_norm : ‖x₀‖ = 1 := mem_sphere_zero_iff_norm.mp hx₀
  have hy₀_norm : ‖y₀‖ = 1 := mem_sphere_zero_iff_norm.mp hy₀
  let φ : E₂ →L[ℝ] ℝ := innerSL ℝ y₀
  let h : EuclideanSpace ℝ (Fin n) → ℝ := φ ∘ f
  have hh : HarmonicOnNhd h (ball 0 1) := fun x hx ↦ (hf x hx).comp_CLM φ
  have hh_bd : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, h x ∈ Ioo (-1 : ℝ) 1 := by
    intro x hx
    have hfx : ‖f x‖ < 1 := mem_ball_zero_iff.mp (hmaps hx)
    have habs : |h x| < 1 := by
      calc |h x| = |inner ℝ y₀ (f x)| := rfl
        _ ≤ ‖y₀‖ * ‖f x‖ := abs_real_inner_le_norm y₀ (f x)
        _ = ‖f x‖ := by rw [hy₀_norm, one_mul]
        _ < 1 := hfx
    exact abs_lt.mp habs
  have hh0 : h 0 = a := by simp [h, φ, a, real_inner_comm]
  have hmem : t • x₀ ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 := mapsTo_unit_ray_ball hx₀_norm ht
  have hburg := (burgeth_harmonic hn hh hh_bd hh0 hmem).2
  have hnorm_tx : ‖t • x₀‖ = t := by
    rw [norm_smul, Real.norm_of_nonneg ht.1, hx₀_norm, mul_one]
  rw [hnorm_tx] at hburg
  have heq : h (t • x₀) = inner ℝ (f (t • x₀)) y₀ := by simp [h, φ, real_inner_comm]
  exact div_le_div_of_nonneg_right (by linarith [hburg, heq]) (sub_nonneg.mpr ht.2.le)

/-- **Theorem 4.4 (`\label{harmonic_bugheth}`, radial `limsup` form)**: for `2 ≤ n` and a harmonic
mapping `f : Bⁿ → B_{E₂}` into a real inner product space with radial/interior limit `y₀ ∈ ∂B_{E₂}`
at `x₀ ∈ ∂Bⁿ`, for every `ε > 0` the inequality
`burgethConstant n a - ε < ‖fderiv ℝ f (r • x₀) x₀‖` holds frequently as `r → 1⁻` (where
`a = ⟪f 0, y₀⟫`), and `burgethConstant n a ≤ limsup_{r → 1⁻} ‖D_r f(rx₀)‖` in `EReal`. -/
theorem theorem_4_4_limsup {E₂ : Type*} [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    {n : ℕ} (hn : 2 ≤ n) {f : EuclideanSpace ℝ (Fin n) → E₂}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ Metric.sphere 0 1)
    {y₀ : E₂} (hy₀ : y₀ ∈ Metric.sphere 0 1)
    (hf : HarmonicOnNhd f (ball 0 1))
    (hmaps : MapsTo f (ball 0 1) (ball 0 1))
    (hlim : Tendsto f (𝓝[ball 0 1] x₀) (𝓝 y₀)) :
    let a : ℝ := inner ℝ (f 0) y₀
    (∀ ε > 0, ∃ᶠ r in 𝓝[<] (1 : ℝ), burgethConstant n a - ε < ‖fderiv ℝ f (r • x₀) x₀‖) ∧
      ((burgethConstant n a : EReal) ≤
        Filter.limsup (fun r : ℝ ↦ ((‖fderiv ℝ f (r • x₀) x₀‖ : ℝ) : EReal)) (𝓝[<] 1)) := by
  intro a
  have hx₀_norm : ‖x₀‖ = 1 := mem_sphere_zero_iff_norm.mp hx₀
  have hy₀_norm : ‖y₀‖ = 1 := mem_sphere_zero_iff_norm.mp hy₀
  have ha_mem : a ∈ Ioo (-1 : ℝ) 1 := by
    have hf0 : ‖f 0‖ < 1 := mem_ball_zero_iff.mp (hmaps (mem_ball_self zero_lt_one))
    have habs : |a| < 1 := by
      calc |a| = |inner ℝ (f 0) y₀| := rfl
        _ ≤ ‖f 0‖ * ‖y₀‖ := abs_real_inner_le_norm (f 0) y₀
        _ = ‖f 0‖ := by rw [hy₀_norm, mul_one]
        _ < 1 := hf0
    exact abs_lt.mp habs
  let c : ℝ := (a + 1) / 2
  have hc : c ∈ Ioo (0 : ℝ) 1 :=
    ⟨by dsimp [c]; linarith [ha_mem.1], by dsimp [c]; linarith [ha_mem.2]⟩
  let φ : E₂ →L[ℝ] ℝ := innerSL ℝ y₀
  have hφy₀ : φ y₀ = 1 := by simp [φ, hy₀_norm]
  let h₀ : ℝ → ℝ := fun r ↦ if r < 1 then φ (f (r • x₀)) else 1
  have hh₀_cont : ContinuousOn h₀ (Icc (0 : ℝ) 1) :=
    continuousOn_radial_extension hx₀_norm hf.continuousOn hlim hφy₀
  have htend_burg : Tendsto (fun r : ℝ ↦ (1 - harmonicExtremalUpper n c r) / (1 - r))
      (𝓝[<] (1 : ℝ)) (𝓝 (burgethConstant n a)) := by
    simpa [c, show 2 * c - 1 = a by simp [c]; ring] using
      tendsto_one_sub_harmonicExtremalUpper_div hn hc
  have h_freq : ∀ ε > 0, ∃ᶠ r in 𝓝[<] (1 : ℝ),
      burgethConstant n a - ε < ‖fderiv ℝ f (r • x₀) x₀‖ := by
    intro ε hε
    rw [frequently_nhdsWithin_iff, Metric.nhds_basis_ball.frequently_iff]
    intro δ hδ
    have hev_gt : ∀ᶠ t in 𝓝[<] (1 : ℝ),
        burgethConstant n a - ε < (1 - harmonicExtremalUpper n c t) / (1 - t) :=
      htend_burg (Ioi_mem_nhds (sub_lt_self _ hε))
    let t₀ : ℝ := max (1 / 2) (1 - δ / 2)
    have ht₀1 : t₀ < 1 := max_lt (by norm_num) (by linarith)
    have hmem_nhds : Ioo t₀ 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT ht₀1
    obtain ⟨t, ht_ev, ht_ioo⟩ := ((hev_gt.and hmem_nhds).exists)
    have ht0 : 0 < t :=
      lt_of_le_of_lt (by dsimp [t₀]; linarith [le_max_left (1 / 2 : ℝ) (1 - δ / 2)]) ht_ioo.1
    have hh₀_diff : ∀ r ∈ Ioo t 1, HasDerivAt h₀ (φ (fderiv ℝ f (r • x₀) x₀)) r := fun r hr ↦
      hasDerivAt_radial_extension hx₀_norm hf φ ⟨lt_trans ht0 hr.1, hr.2⟩
    obtain ⟨r, hr_mem, hr_eq⟩ := exists_hasDerivAt_eq_slope h₀
      (fun r ↦ φ (fderiv ℝ f (r • x₀) x₀)) ht_ioo.2 (hh₀_cont.mono (Icc_subset_Icc_left ht0.le))
      hh₀_diff
    have hr_slope : φ (fderiv ℝ f (r • x₀) x₀) = (1 - inner ℝ (f (t • x₀)) y₀) / (1 - t) := by
      rw [hr_eq]
      simp [h₀, φ, ht_ioo.2, real_inner_comm]
    have hquot := theorem_4_4_radial_quotient hn hx₀ hy₀ hf hmaps ⟨ht0.le, ht_ioo.2⟩
    have hcs : φ (fderiv ℝ f (r • x₀) x₀) ≤ ‖fderiv ℝ f (r • x₀) x₀‖ := by
      calc φ (fderiv ℝ f (r • x₀) x₀)
          = inner ℝ y₀ (fderiv ℝ f (r • x₀) x₀) := rfl
        _ ≤ |inner ℝ y₀ (fderiv ℝ f (r • x₀) x₀)| := le_abs_self _
        _ ≤ ‖y₀‖ * ‖fderiv ℝ f (r • x₀) x₀‖ := abs_real_inner_le_norm _ _
        _ = ‖fderiv ℝ f (r • x₀) x₀‖ := by rw [hy₀_norm, one_mul]
    refine ⟨r, ?_, ?_, hr_mem.2⟩
    · rw [mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hr_mem.2)]
      have h1 : 1 - δ / 2 ≤ t₀ := le_max_right _ _
      linarith [ht_ioo.1, hr_mem.1]
    · dsimp only [c] at hquot
      linarith [ht_ev, hquot, hr_slope, hcs]
  refine ⟨h_freq, ?_⟩
  have hlim_coe : Tendsto (fun ε : ℝ ↦ ((burgethConstant n a - ε : ℝ) : EReal)) (𝓝[>] (0 : ℝ))
      (𝓝 (burgethConstant n a : EReal)) := by
    have hcont : Continuous fun ε : ℝ ↦ ((burgethConstant n a - ε : ℝ) : EReal) :=
      continuous_coe_real_ereal.comp (continuous_const.sub continuous_id)
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto hlim_coe ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  exact ereal_le_limsup_of_frequently_lt (h_freq ε hε)

/-- **Theorem 4.4 (`\label{harmonic_bugheth}`, bounded `ℝ`-valued `limsup` form)**: under the
hypotheses of `theorem_4_4_limsup` plus a `𝓝[<] 1` upper bound on `‖fderiv ℝ f (r • x₀) x₀‖`,
`burgethConstant n (inner ℝ (f 0) y₀) ≤ Filter.limsup (fun r ↦ ‖fderiv ℝ f (r • x₀) x₀‖) (𝓝[<] 1)`.
-/
theorem theorem_4_4_limsup_of_isBoundedUnder {E₂ : Type*} [NormedAddCommGroup E₂]
    [InnerProductSpace ℝ E₂] {n : ℕ} (hn : 2 ≤ n)
    {f : EuclideanSpace ℝ (Fin n) → E₂}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ Metric.sphere 0 1)
    {y₀ : E₂} (hy₀ : y₀ ∈ Metric.sphere 0 1)
    (hf : HarmonicOnNhd f (ball 0 1))
    (hmaps : MapsTo f (ball 0 1) (ball 0 1))
    (hlim : Tendsto f (𝓝[ball 0 1] x₀) (𝓝 y₀))
    (hbdd : IsBoundedUnder (· ≤ ·) (𝓝[<] (1 : ℝ)) (fun r : ℝ ↦ ‖fderiv ℝ f (r • x₀) x₀‖)) :
    burgethConstant n (inner ℝ (f 0) y₀) ≤
      Filter.limsup (fun r : ℝ ↦ ‖fderiv ℝ f (r • x₀) x₀‖) (𝓝[<] 1) := by
  have hfreq := (theorem_4_4_limsup hn hx₀ hy₀ hf hmaps hlim).1
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hle : burgethConstant n (inner ℝ (f 0) y₀) - ε ≤
      Filter.limsup (fun r : ℝ ↦ ‖fderiv ℝ f (r • x₀) x₀‖) (𝓝[<] 1) :=
    Filter.le_limsup_of_frequently_le ((hfreq ε hε).mono fun _ hr ↦ hr.le) hbdd
  linarith

/-- **Theorem 4.4 (`\label{harmonic_bugheth}`, `closedBall`-differentiable boundary-normal form)**:
if `f : Bⁿ → B_{E₂}` (`2 ≤ n`) is harmonic, `f x₀ = y₀ ∈ ∂B_{E₂}` (`x₀ ∈ ∂Bⁿ`), and `f` has
Fréchet derivative `L` within `closedBall 0 1` at `x₀`, then
`ContinuousLinearMap.adjoint L y₀ = lam • x₀` for some
`lam ≥ burgethConstant n (inner ℝ (f 0) y₀) > 0`. -/
theorem theorem_4_4_fderiv {E₂ : Type*} [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    [CompleteSpace E₂] {n : ℕ} (hn : 2 ≤ n) {f : EuclideanSpace ℝ (Fin n) → E₂}
    (hf : HarmonicOnNhd f (ball 0 1))
    (hmaps : MapsTo f (ball 0 1) (ball 0 1))
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ Metric.sphere 0 1)
    {y₀ : E₂} (hy₀ : y₀ ∈ Metric.sphere 0 1)
    (hfx₀ : f x₀ = y₀)
    {L : EuclideanSpace ℝ (Fin n) →L[ℝ] E₂}
    (hdiff : HasFDerivWithinAt f L (closedBall 0 1) x₀) :
    ∃ lam : ℝ, 0 < lam ∧
      ContinuousLinearMap.adjoint L y₀ = lam • x₀ ∧
      burgethConstant n (inner ℝ (f 0) y₀) ≤ lam := by
  have hy₀_norm : ‖y₀‖ = 1 := mem_sphere_zero_iff_norm.mp hy₀
  have ha_mem : inner ℝ (f 0) y₀ ∈ Ioo (-1 : ℝ) 1 := by
    have hf0 : ‖f 0‖ < 1 := mem_ball_zero_iff.mp (hmaps (mem_ball_self zero_lt_one))
    have habs : |inner ℝ (f 0) y₀| < 1 := by
      calc |inner ℝ (f 0) y₀| ≤ ‖f 0‖ * ‖y₀‖ := abs_real_inner_le_norm (f 0) y₀
        _ = ‖f 0‖ := by rw [hy₀_norm, mul_one]
        _ < 1 := hf0
    exact abs_lt.mp habs
  have hc : (inner ℝ (f 0) y₀ + 1) / 2 ∈ Ioo (0 : ℝ) 1 :=
    ⟨by linarith [ha_mem.1], by linarith [ha_mem.2]⟩
  obtain ⟨lam, hlam_nn, hcol, hnorm, heq, hle, hd⟩ :=
    real_boundary_normal_eq_smul_ball hmaps hx₀ (by rw [hfx₀]; exact hy₀) hdiff
  rw [hfx₀] at hcol hd
  have htend_lam : Tendsto (fun r : ℝ ↦ (1 - inner ℝ (f (r • x₀)) y₀) / (1 - r))
      (𝓝[<] (1 : ℝ)) (𝓝 lam) := by
    have hsl := hasDerivWithinAt_iff_tendsto_slope.mp hd
    have hle_filter : 𝓝[<] (1 : ℝ) ≤ 𝓝[Icc (0 : ℝ) 1 \ {1}] (1 : ℝ) :=
      nhdsWithin_le_iff.mpr (mem_of_superset (Ico_mem_nhdsLT zero_lt_one) fun r hr ↦
        ⟨⟨hr.1, hr.2.le⟩, ne_of_lt hr.2⟩)
    refine (hsl.mono_left hle_filter).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : r < 1)
    have h1 : inner ℝ (f ((1 : ℝ) • x₀)) y₀ = 1 := by
      simp [one_smul, hfx₀, hy₀_norm]
    rw [slope_def_field, h1]
    have hne : 1 - r ≠ 0 := sub_ne_zero.mpr hr.ne'
    have hne' : r - 1 ≠ 0 := sub_ne_zero.mpr hr.ne
    field_simp [hne, hne']; ring
  have htend_burg :
      Tendsto (fun r : ℝ ↦ (1 - harmonicExtremalUpper n ((inner ℝ (f 0) y₀ + 1) / 2) r) / (1 - r))
        (𝓝[<] (1 : ℝ)) (𝓝 (burgethConstant n (inner ℝ (f 0) y₀))) := by
    simpa [show 2 * ((inner ℝ (f 0) y₀ + 1) / 2) - 1 = inner ℝ (f 0) y₀ by ring] using
      tendsto_one_sub_harmonicExtremalUpper_div hn hc
  have hburg : burgethConstant n (inner ℝ (f 0) y₀) ≤ lam := by
    refine le_of_tendsto_of_tendsto htend_burg htend_lam ?_
    filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
    exact theorem_4_4_radial_quotient hn hx₀ hy₀ hf hmaps hr
  exact ⟨lam, lt_of_lt_of_le (burgethConstant_pos hn ha_mem) hburg, hcol, hburg⟩

/-- **Theorem 4.4 (`\label{harmonic_bugheth}`, `DifferentiableAt ℝ` corollary)**: specialization of
`theorem_4_4_fderiv` when `f` is Fréchet differentiable at `x₀ ∈ sphere 0 1`. -/
theorem theorem_4_4_differentiableAt {E₂ : Type*} [NormedAddCommGroup E₂]
    [InnerProductSpace ℝ E₂] [CompleteSpace E₂] {n : ℕ} (hn : 2 ≤ n)
    {f : EuclideanSpace ℝ (Fin n) → E₂}
    (hf : HarmonicOnNhd f (ball 0 1))
    (hmaps : MapsTo f (ball 0 1) (ball 0 1))
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ Metric.sphere 0 1)
    {y₀ : E₂} (hy₀ : y₀ ∈ Metric.sphere 0 1)
    (hfx₀ : f x₀ = y₀)
    (hdiff : DifferentiableAt ℝ f x₀) :
    ∃ lam : ℝ, 0 < lam ∧
      ContinuousLinearMap.adjoint (fderiv ℝ f x₀) y₀ = lam • x₀ ∧
      burgethConstant n (inner ℝ (f 0) y₀) ≤ lam :=
  theorem_4_4_fderiv hn hf hmaps hx₀ hy₀ hfx₀ hdiff.hasFDerivAt.hasFDerivWithinAt

end Theorem44

/-! ### 4. Shared Extremal Cap Smoothness Engine and Sharpness Theorems -/

section SharpExtremals

private lemma isFiniteMeasure_toSphere {n : ℕ} (hn : 1 ≤ n) :
    IsFiniteMeasure (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere :=
  ⟨by rw [toSphere_univ_eq_ofReal_roundSphereVolume hn]; exact ENNReal.ofReal_lt_top⟩

private lemma closedSphericalCap_compl_subset_dist_ge {n : ℕ} {α : ℝ}
    (hα : α ∈ Ioo 0 Real.pi) {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1) :
    (Metric.closedSphericalCap v (Real.cos α))ᶜ ⊆
      {y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
        2 * Real.sin (α / 2) ≤ dist (y : EuclideanSpace ℝ (Fin n)) v} := by
  intro y hy
  rw [mem_compl_iff, Metric.mem_closedSphericalCap, not_le] at hy
  rw [mem_ofPred_eq, dist_eq_norm]
  have hy_norm : ‖(y : EuclideanSpace ℝ (Fin n))‖ = 1 := norm_eq_of_mem_sphere y
  have hsq : ‖(y : EuclideanSpace ℝ (Fin n)) - v‖ ^ 2 =
      2 * (1 - inner ℝ (y : EuclideanSpace ℝ (Fin n)) v) := by
    rw [norm_sub_sq_real, hy_norm, hv]
    ring
  have hcos : 1 - Real.cos α = 2 * Real.sin (α / 2) ^ 2 := by
    have h2 := Real.cos_two_mul (α / 2)
    rw [mul_div_cancel₀ _ two_ne_zero] at h2
    have h1 := Real.sin_sq_add_cos_sq (α / 2)
    linarith
  have hsin_nn : 0 ≤ 2 * Real.sin (α / 2) := by
    have hsin : 0 < Real.sin (α / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hα.1]) (by linarith [hα.2, Real.pi_pos])
    linarith
  have hsq_le : (2 * Real.sin (α / 2)) ^ 2 ≤ ‖(y : EuclideanSpace ℝ (Fin n)) - v‖ ^ 2 := by
    rw [hsq]
    nlinarith [hcos, hy]
  exact (sq_le_sq₀ hsin_nn (norm_nonneg _)).mp hsq_le

private lemma ballPoissonIntegral_indicator_pos_of_open_subset {n : ℕ} (hn : 1 ≤ n)
    {A U : Set (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    (hA : MeasurableSet A) (hU : IsOpen U) (hUne : U.Nonempty) (hUA : U ⊆ A)
    {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ < 1) :
    0 < TauCeti.ballPoissonIntegral (A.indicator fun _ ↦ (1 : ℝ)) x := by
  have : IsFiniteMeasure (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere :=
    isFiniteMeasure_toSphere hn
  let μ : Measure (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) := volume.toSphere
  let K : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ :=
    fun η ↦ TauCeti.ballPoissonKernel n x (η : EuclideanSpace ℝ (Fin n))
  have hK_cont : Continuous K := TauCeti.continuous_ballPoissonKernel_on_sphere x
  have hK_int : Integrable K μ := by
    simpa only [mul_one] using TauCeti.integrable_ballPoissonKernel_mul (integrable_const (1 : ℝ))
  have hK_pos : ∀ η, 0 < K η := TauCeti.ballPoissonKernel_pos_on_sphere x hx
  have hint_eq : TauCeti.ballPoissonIntegral (A.indicator fun _ ↦ (1 : ℝ)) x =
      ∫ η in A, K η ∂μ := by
    rw [TauCeti.ballPoissonIntegral_def]
    have hfun : (fun η ↦ K η * A.indicator (fun _ ↦ (1 : ℝ)) η) = A.indicator K := by
      ext η; by_cases hη : η ∈ A <;> simp [hη]
    rw [hfun, integral_indicator hA]
  obtain ⟨η₀, hη₀⟩ := hUne
  let V : Set (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) := U ∩ {η | K η₀ / 2 < K η}
  have hV_open : IsOpen V := hU.inter (isOpen_lt continuous_const hK_cont)
  have hη₀_V : η₀ ∈ V := ⟨hη₀, half_lt_self (hK_pos η₀)⟩
  have hV_pos_unif :
      0 < TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) V := by
    have : (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).IsOpenPosMeasure :=
      ProbabilityTheory.isOpenPosMeasure_uniformSphereMeasure
    exact hV_open.measure_pos _ ⟨η₀, hη₀_V⟩
  have hV_pos : 0 < μ.real V := by
    have hsph : μ V = ENNReal.ofReal (TauCeti.roundSphereVolume (n - 1)) *
        TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) V := by
      have hdef := TauCeti.Probability.uniformSphereMeasure_def (E := EuclideanSpace ℝ (Fin n))
      rw [hdef, _root_.smul_apply, smul_eq_mul, ← mul_assoc,
        toSphere_univ_eq_ofReal_roundSphereVolume hn,
        ENNReal.mul_inv_cancel
          (ENNReal.ofReal_pos.mpr (TauCeti.roundSphereVolume_pos (n - 1))).ne'
          ENNReal.ofReal_ne_top,
        one_mul]
    have hne0 : μ V ≠ 0 := by
      rw [hsph]
      exact mul_ne_zero
        (ENNReal.ofReal_pos.mpr (TauCeti.roundSphereVolume_pos (n - 1))).ne' hV_pos_unif.ne'
    exact ENNReal.toReal_pos hne0 (measure_ne_top μ V)
  have hVA : V ⊆ A := Set.inter_subset_left.trans hUA
  have hlow : 0 < (K η₀ / 2) * μ.real V := mul_pos (half_pos (hK_pos η₀)) hV_pos
  have hconst_int : (K η₀ / 2) * μ.real V = ∫ _y in V, K η₀ / 2 ∂μ := by
    rw [setIntegral_const, smul_eq_mul, mul_comm]
  have hV_le_V : ∫ _y in V, K η₀ / 2 ∂μ ≤ ∫ η in V, K η ∂μ :=
    setIntegral_mono_on (integrableOn_const (measure_ne_top μ V)) hK_int.integrableOn
      hV_open.measurableSet fun η hη ↦ hη.2.le
  have hV_le_A : ∫ η in V, K η ∂μ ≤ ∫ η in A, K η ∂μ :=
    setIntegral_mono_set hK_int.integrableOn
      (Filter.Eventually.of_forall fun η ↦ (hK_pos η).le) (Filter.Eventually.of_forall hVA)
  rw [hint_eq]
  linarith

private noncomputable def extremalCapScalar (n : ℕ) (c : ℝ)
    (x₀ x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  let S := Metric.closedSphericalCap x₀ (Real.cos (realSphericalCapAngle n c))
  1 - 2 * ∫ η in Sᶜ, TauCeti.ballPoissonKernel n x η ∂volume.toSphere

private lemma extremalCapScalar_eq_ballPoissonIntegral {n : ℕ} (hn : 2 ≤ n) (c : ℝ)
    {x₀ x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ ball 0 1) :
    extremalCapScalar n c x₀ x =
      2 * TauCeti.ballPoissonIntegral
          ((Metric.closedSphericalCap x₀ (Real.cos (realSphericalCapAngle n c))).indicator
            fun _ ↦ (1 : ℝ)) x - 1 := by
  let S := Metric.closedSphericalCap x₀ (Real.cos (realSphericalCapAngle n c))
  let χ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ := S.indicator fun _ ↦ 1
  have : IsFiniteMeasure (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere :=
    isFiniteMeasure_toSphere (by omega)
  have hS_meas : MeasurableSet S := (Metric.isClosed_closedSphericalCap _ _).measurableSet
  have hχ_int : Integrable χ volume.toSphere := (integrable_const (1 : ℝ)).indicator hS_meas
  have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
  have hsub_c := TauCeti.ballPoissonIntegral_sub_const (by omega : n ≠ 0) hχ_int hx1 1
  have hind : (fun y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        TauCeti.ballPoissonKernel n x y * (χ y - 1)) =
      fun y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        -(Sᶜ.indicator (fun z : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          TauCeti.ballPoissonKernel n x z) y) := by
    ext y; by_cases hy : y ∈ S <;> simp [χ, hy]
  have h_one_sub : 1 - TauCeti.ballPoissonIntegral χ x =
      ∫ y in Sᶜ, TauCeti.ballPoissonKernel n x y ∂volume.toSphere := by
    have h1 : 1 - TauCeti.ballPoissonIntegral χ x = -(TauCeti.ballPoissonIntegral χ x - 1) := by
      ring
    rw [h1, hsub_c, hind, integral_neg, integral_indicator hS_meas.compl, neg_neg]
  dsimp only [extremalCapScalar]
  rw [← h_one_sub]
  ring

private lemma harmonicOnNhd_extremalCapScalar {n : ℕ} (hn : 2 ≤ n) (c : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    HarmonicOnNhd (extremalCapScalar n c x₀) (ball 0 1) := by
  let S := Metric.closedSphericalCap x₀ (Real.cos (realSphericalCapAngle n c))
  let χ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ := S.indicator fun _ ↦ 1
  let f : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ 2 * TauCeti.ballPoissonIntegral χ x - 1
  have hf_harm : HarmonicOnNhd f (ball 0 1) := by
    have hP : HarmonicOnNhd (TauCeti.ballPoissonIntegral χ) (ball 0 1) :=
      TauCeti.harmonicOnNhd_ballPoissonIntegral.mono (fun x hx hmem ↦ by
        rw [mem_ball_zero_iff] at hx
        rw [mem_sphere_zero_iff_norm] at hmem
        linarith)
    have h2 : HarmonicOnNhd ((2 : ℝ) • TauCeti.ballPoissonIntegral χ) (ball 0 1) :=
      hP.const_smul
    exact (h2.sub (harmonicOnNhd_const 1))
  intro x hx
  have hev : f =ᶠ[𝓝 x] extremalCapScalar n c x₀ :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) fun y hy ↦
      (extremalCapScalar_eq_ballPoissonIntegral hn c hy).symm
  exact (harmonicAt_congr_nhds hev).mp (hf_harm x hx)

private lemma extremalCapScalar_mem_Ioo {n : ℕ} (hn : 2 ≤ n) {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : ‖x₀‖ = 1)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ ball 0 1) :
    extremalCapScalar n c x₀ x ∈ Ioo (-1 : ℝ) 1 := by
  have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
  have hα := realSphericalCapAngle_mem_Ioo hn hc
  let α := realSphericalCapAngle n c
  let S := Metric.closedSphericalCap x₀ (Real.cos α)
  let U₁ := Metric.openSphericalCap x₀ (Real.cos α)
  let U₂ := Metric.openSphericalCap (-x₀) (-Real.cos α)
  have hS_meas : MeasurableSet S := (Metric.isClosed_closedSphericalCap _ _).measurableSet
  have hSc_meas : MeasurableSet Sᶜ := hS_meas.compl
  let η₁ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := ⟨x₀, mem_sphere_zero_iff_norm.mpr hx₀⟩
  have hη₁ : η₁ ∈ U₁ := by
    rw [Metric.mem_openSphericalCap]
    have hinner : ⟪(η₁ : EuclideanSpace ℝ (Fin n)), x₀⟫_ℝ = 1 := by simp [η₁, hx₀]
    rw [hinner, ← Real.cos_zero]
    exact Real.strictAntiOn_cos (left_mem_Icc.mpr Real.pi_pos.le) (Ioo_subset_Icc_self hα) hα.1
  have hη₂ : -η₁ ∈ U₂ := by
    rw [Metric.mem_openSphericalCap, coe_neg_sphere, inner_neg_left, inner_neg_right, neg_neg]
    have hinner : ⟪(η₁ : EuclideanSpace ℝ (Fin n)), x₀⟫_ℝ = 1 := by simp [η₁, hx₀]
    rw [hinner, neg_lt]
    have hcos_lt : Real.cos Real.pi < Real.cos α :=
      Real.strictAntiOn_cos (Ioo_subset_Icc_self hα) (right_mem_Icc.mpr Real.pi_pos.le) hα.2
    simpa only [Real.cos_pi] using hcos_lt
  have hpos₁ : 0 < TauCeti.ballPoissonIntegral (S.indicator fun _ ↦ (1 : ℝ)) x :=
    ballPoissonIntegral_indicator_pos_of_open_subset (by omega) hS_meas
      (Metric.isOpen_openSphericalCap _ _) ⟨η₁, hη₁⟩
      (Metric.openSphericalCap_subset_closedSphericalCap _ _) hx1
  have hpos₂ : 0 < TauCeti.ballPoissonIntegral (Sᶜ.indicator fun _ ↦ (1 : ℝ)) x :=
    ballPoissonIntegral_indicator_pos_of_open_subset (by omega) hSc_meas
      (Metric.isOpen_openSphericalCap _ _) ⟨-η₁, hη₂⟩
      (by rw [Metric.compl_closedSphericalCap]) hx1
  have : IsFiniteMeasure (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere :=
    isFiniteMeasure_toSphere (by omega)
  have hsum : TauCeti.ballPoissonIntegral (S.indicator fun _ ↦ (1 : ℝ)) x +
      TauCeti.ballPoissonIntegral (Sᶜ.indicator fun _ ↦ (1 : ℝ)) x = 1 := by
    rw [← TauCeti.ballPoissonIntegral_add ((integrable_const (1 : ℝ)).indicator hS_meas)
      ((integrable_const (1 : ℝ)).indicator hSc_meas)]
    have hind : (S.indicator (fun _ ↦ (1 : ℝ)) + Sᶜ.indicator (fun _ ↦ (1 : ℝ))) =
        fun _ ↦ (1 : ℝ) := by
      ext η; by_cases hη : η ∈ S <;> simp [hη]
    rw [hind, TauCeti.ballPoissonIntegral_const (by omega) hx1 1]
  rw [extremalCapScalar_eq_ballPoissonIntegral hn c hx]
  exact ⟨by linarith, by linarith⟩

private lemma extremalCapScalar_zero {n : ℕ} (hn : 2 ≤ n) {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : ‖x₀‖ = 1) :
    extremalCapScalar n c x₀ 0 = 2 * c - 1 := by
  rw [extremalCapScalar_eq_ballPoissonIntegral hn c (mem_ball_self zero_lt_one),
    ballPoissonIntegral_zero_eq_integral_uniformSphereMeasure (by omega)]
  let S := Metric.closedSphericalCap x₀ (Real.cos (realSphericalCapAngle n c))
  have hS_meas : MeasurableSet S := (Metric.isClosed_closedSphericalCap _ _).measurableSet
  have hind :
      ∫ y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, S.indicator (fun _ ↦ (1 : ℝ)) y
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) = c := by
    change ∫ y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        S.indicator (1 : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ) y
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) = c
    rw [integral_indicator_one hS_meas,
      uniformSphereMeasure_real_closedSphericalCap_cos_angle hn hx₀ hc]
  rw [hind]

private lemma extremalCapScalar_self {n : ℕ} (c : ℝ) {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : ‖x₀‖ = 1) :
    extremalCapScalar n c x₀ x₀ = 1 := by
  dsimp only [extremalCapScalar]
  have hker : ∀ η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      TauCeti.ballPoissonKernel n x₀ (η : EuclideanSpace ℝ (Fin n)) = 0 := fun η ↦
    TauCeti.ballPoissonKernel_eq_zero_of_norm_eq_one_left hx₀ _
  simp [hker]

private lemma extremalCapScalar_radial_eq {n : ℕ} (hn : 2 ≤ n) {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : ‖x₀‖ = 1) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    extremalCapScalar n c x₀ (r • x₀) = harmonicExtremalUpperCl n c r := by
  rcases eq_or_lt_of_le hr.2 with rfl | hr1
  · rw [one_smul, extremalCapScalar_self c hx₀, harmonicExtremalUpperCl_one]
  · rw [extremalCapScalar_eq_ballPoissonIntegral hn c (mapsTo_unit_ray_ball hx₀ ⟨hr.1, hr1⟩),
      harmonicExtremalUpperCl_of_lt hr1,
      harmonicExtremalUpper_eq_ballPoissonIntegral hn hc hx₀ hr.1 hr1]

private lemma contDiffOn_extremalCapScalar_near {n : ℕ} (hn : 2 ≤ n) {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : ‖x₀‖ = 1) :
    ∃ δ > 0, ContDiffOn ℝ 2 (extremalCapScalar n c x₀) (ball x₀ δ) := by
  let α := realSphericalCapAngle n c
  have hα := realSphericalCapAngle_mem_Ioo hn hc
  let δ : ℝ := 2 * Real.sin (α / 2)
  have hδ : 0 < δ := by
    have hsin : 0 < Real.sin (α / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hα.1]) (by linarith [hα.2, Real.pi_pos])
    linarith
  let S : Set (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    Metric.closedSphericalCap x₀ (Real.cos α)
  let T : Set (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    {η | δ ≤ dist (η : EuclideanSpace ℝ (Fin n)) x₀}
  have hS_meas : MeasurableSet S := (Metric.isClosed_closedSphericalCap _ _).measurableSet
  have hT_closed : IsClosed T :=
    isClosed_le continuous_const (continuous_subtype_val.dist continuous_const)
  have hT_meas : MeasurableSet T := hT_closed.measurableSet
  have hsub : Sᶜ ⊆ T := closedSphericalCap_compl_subset_dist_ge hα hx₀
  have hT_compact : IsCompact T := hT_closed.isCompact
  have : CompactSpace T := isCompact_iff_compactSpace.mp hT_compact
  let μ : Measure (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) := volume.toSphere
  have : IsFiniteMeasure μ := isFiniteMeasure_toSphere (by omega)
  let μT : Measure T := μ.comap ((↑) : T → sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
  have : IsFiniteMeasure μT := by
    refine ⟨?_⟩
    have hme : MeasurableEmbedding ((↑) : T → sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
      MeasurableEmbedding.subtype_coe hT_meas
    rw [MeasurableEmbedding.comap_apply hme, image_univ, Subtype.range_coe]
    exact measure_lt_top μ T
  let g : T → ℝ := (Subtype.val ⁻¹' Sᶜ).indicator (fun _ ↦ (1 : ℝ))
  have hg_int : Integrable g μT :=
    (integrable_const (1 : ℝ)).indicator (hS_meas.compl.preimage measurable_subtype_coe)
  let ι : T → EuclideanSpace ℝ (Fin n) := fun η ↦ (η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
  have hι : Continuous ι := continuous_subtype_val.comp continuous_subtype_val
  let W : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) := {p | p.1 ≠ p.2}
  have hW : IsOpen W := isOpen_ne_fun continuous_fst continuous_snd
  have hF : ContDiffOn ℝ (2 : ℕ∞)
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        TauCeti.ballPoissonKernel n p.1 p.2) W :=
    TauCeti.contDiffOn_ballPoissonKernel
  have hUW : ∀ x ∈ ball x₀ (δ / 2), ∀ η : T, (x, ι η) ∈ W := by
    intro x hx η hxeq
    have hdist_x : dist x x₀ < δ / 2 := mem_ball.mp hx
    have hdist_η : δ ≤ dist (ι η) x₀ := η.2
    have heq : x = ι η := hxeq
    rw [heq] at hdist_x
    linarith
  have hcd := TauCeti.contDiffOn_integral_smul_of_contDiffOn hg_int hι hW hF hUW
  have h_eq : ∀ x : EuclideanSpace ℝ (Fin n),
      extremalCapScalar n c x₀ x =
        1 - 2 * ∫ η : T, g η • TauCeti.ballPoissonKernel n x (ι η) ∂μT := by
    intro x
    dsimp only [extremalCapScalar]
    congr 2
    have h1 : ∫ η in Sᶜ, TauCeti.ballPoissonKernel n x η ∂μ =
        ∫ η in T, Sᶜ.indicator (fun z ↦ TauCeti.ballPoissonKernel n x z) η ∂μ := by
      rw [setIntegral_indicator hS_meas.compl, inter_eq_right.mpr hsub]
    have h2 : ∫ η in T, Sᶜ.indicator (fun z ↦ TauCeti.ballPoissonKernel n x z) η ∂μ =
        ∫ η : T, g η • TauCeti.ballPoissonKernel n x (ι η) ∂μT := by
      rw [← integral_subtype_comap hT_meas
        (fun η ↦ Sᶜ.indicator (fun z ↦ TauCeti.ballPoissonKernel n x z) η)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun η ↦ ?_)
      dsimp only
      by_cases hη : (η : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) ∈ Sᶜ
      · rw [Set.indicator_of_mem hη,
          show g η = 1 from Set.indicator_of_mem (show η ∈ Subtype.val ⁻¹' Sᶜ from hη) _,
          one_smul]
      · rw [Set.indicator_of_notMem hη,
          show g η = 0 from Set.indicator_of_notMem (show η ∉ Subtype.val ⁻¹' Sᶜ from hη) _,
          zero_smul]
    exact h1.trans h2
  refine ⟨δ / 2, half_pos hδ, ?_⟩
  have hcd_ext : ContDiffOn ℝ (2 : ℕ∞)
      (fun x ↦ 1 - 2 * ∫ η : T, g η • TauCeti.ballPoissonKernel n x (ι η) ∂μT)
      (ball x₀ (δ / 2)) :=
    contDiffOn_const.sub (contDiffOn_const.mul hcd)
  exact hcd_ext.congr fun x _ ↦ h_eq x

/-- **Theorem 4.4 (`\label{harmonic_bugheth}`, sharpness)**: for every real Hilbert space `E₂`,
dimension `2 ≤ n`, unit vectors `x₀ ∈ ∂Bⁿ` and `y₀ ∈ ∂B_{E₂}`, and `a ∈ (-1, 1)`, there exists
a harmonic mapping `f : Bⁿ → B_{E₂}` extending smoothly past `x₀` with `f 0 = a • y₀`,
`f x₀ = y₀`, `L* y₀ = D_n(a) x₀`, and `‖D_r f(rx₀)‖ → D_n(a)` as `r → 1⁻`. -/
theorem theorem_4_4_sharp {E₂ : Type*} [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    [CompleteSpace E₂] {n : ℕ} (hn : 2 ≤ n)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ sphere 0 1)
    {y₀ : E₂} (hy₀ : y₀ ∈ sphere 0 1)
    {a : ℝ} (ha : a ∈ Ioo (-1 : ℝ) 1) :
    ∃ f : EuclideanSpace ℝ (Fin n) → E₂, ∃ L : EuclideanSpace ℝ (Fin n) →L[ℝ] E₂,
      HarmonicOnNhd f (ball 0 1) ∧
      MapsTo f (ball 0 1) (ball 0 1) ∧
      f 0 = a • y₀ ∧
      f x₀ = y₀ ∧
      HasFDerivAt f L x₀ ∧
      ContinuousLinearMap.adjoint L y₀ = burgethConstant n a • x₀ ∧
      Tendsto (fun r : ℝ ↦ ‖fderiv ℝ f (r • x₀) x₀‖) (𝓝[<] 1) (𝓝 (burgethConstant n a)) := by
  have hx₀_norm : ‖x₀‖ = 1 := mem_sphere_zero_iff_norm.mp hx₀
  have hy₀_norm : ‖y₀‖ = 1 := mem_sphere_zero_iff_norm.mp hy₀
  let c : ℝ := (a + 1) / 2
  have hc : c ∈ Ioo (0 : ℝ) 1 :=
    ⟨by dsimp [c]; linarith [ha.1], by dsimp [c]; linarith [ha.2]⟩
  let u : EuclideanSpace ℝ (Fin n) → ℝ := extremalCapScalar n c x₀
  let ψ : ℝ →L[ℝ] E₂ := ContinuousLinearMap.toSpanSingleton ℝ y₀
  let f : EuclideanSpace ℝ (Fin n) → E₂ := fun x ↦ u x • y₀
  let D₀ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := fderiv ℝ u x₀
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] E₂ := ψ.comp D₀
  obtain ⟨δ, hδ, hu_cd⟩ := contDiffOn_extremalCapScalar_near hn hc hx₀_norm
  have hx₀_ball : x₀ ∈ ball x₀ δ := mem_ball_self hδ
  have hu_diff : ∀ x ∈ ball x₀ δ, DifferentiableAt ℝ u x := fun x hx ↦
    (hu_cd.differentiableOn (by norm_num) x hx).differentiableAt (isOpen_ball.mem_nhds hx)
  have hL : HasFDerivAt f L x₀ :=
    (ψ.hasFDerivAt.comp x₀ (hu_diff x₀ hx₀_ball).hasFDerivAt)
  have hharm : HarmonicOnNhd f (ball 0 1) :=
    fun x hx ↦ (harmonicOnNhd_extremalCapScalar hn c x₀ x hx).comp_CLM ψ
  have hmaps : MapsTo f (ball 0 1) (ball 0 1) := fun x hx ↦ by
    have hmem := extremalCapScalar_mem_Ioo hn hc hx₀_norm hx
    rw [mem_ball_zero_iff]
    dsimp only [f]
    rw [norm_smul, Real.norm_eq_abs, hy₀_norm, mul_one]
    exact abs_lt.mpr hmem
  have hf0 : f 0 = a • y₀ := by
    dsimp only [f, u]
    rw [extremalCapScalar_zero hn hc hx₀_norm, show 2 * c - 1 = a by dsimp [c]; ring]
  have hfx₀ : f x₀ = y₀ := by
    dsimp only [f, u]
    rw [extremalCapScalar_self c hx₀_norm, one_smul]
  obtain ⟨lam, hlam_nn, hcol, hnorm, heq, hle, hd⟩ :=
    real_boundary_normal_eq_smul_ball hmaps hx₀ (by rw [hfx₀]; exact hy₀) hL.hasFDerivWithinAt
  rw [hfx₀] at hcol hd heq
  have hd_cl : HasDerivWithinAt (harmonicExtremalUpperCl n c) lam (Icc (0 : ℝ) 1) 1 := by
    refine hd.congr (fun r hr ↦ ?_) ?_
    · dsimp only [f, u]
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hy₀_norm, one_pow, mul_one,
        extremalCapScalar_radial_eq hn hc hx₀_norm hr]
    · dsimp only [f, u]
      rw [one_smul, extremalCapScalar_self c hx₀_norm, one_smul,
        real_inner_self_eq_norm_sq, hy₀_norm, one_pow, harmonicExtremalUpperCl_one]
  have hd_burg := hasDerivWithinAt_harmonicExtremalUpperCl_one hn hc
  have hlam_eq : lam = burgethConstant n a := by
    have huniq := (uniqueDiffOn_Icc (zero_lt_one' ℝ) 1
      (right_mem_Icc.mpr zero_le_one)).eq_deriv _ hd_cl hd_burg
    simpa [c, show 2 * c - 1 = a by dsimp [c]; ring] using huniq
  have hD₀_x₀ : D₀ x₀ = burgethConstant n a := by
    have h1 : inner ℝ (L x₀) y₀ = D₀ x₀ := by
      simp [L, ψ, real_inner_smul_left, hy₀_norm]
    linarith [heq, hlam_eq, h1]
  have h_adj : ContinuousLinearMap.adjoint L y₀ = burgethConstant n a • x₀ := by
    rw [hcol, hlam_eq]
  have hfderiv_cont : ContinuousAt (fderiv ℝ u) x₀ :=
    (hu_cd.continuousOn_fderiv_of_isOpen isOpen_ball (by norm_num)).continuousAt
      (isOpen_ball.mem_nhds hx₀_ball)
  have htend_du : Tendsto (fun r : ℝ ↦ fderiv ℝ u (r • x₀) x₀) (𝓝[<] (1 : ℝ))
      (𝓝 (burgethConstant n a)) := by
    have hray : Tendsto (fun r : ℝ ↦ r • x₀) (𝓝[<] (1 : ℝ)) (𝓝 x₀) := by
      have hcont : Continuous fun r : ℝ ↦ r • x₀ := continuous_id.smul continuous_const
      simpa only [one_smul] using (hcont.tendsto 1).mono_left nhdsWithin_le_nhds
    have hcomp := ((ContinuousLinearMap.apply ℝ ℝ x₀).continuous.continuousAt.comp
      hfderiv_cont).tendsto.comp hray
    change Tendsto (fun r : ℝ ↦ fderiv ℝ u (r • x₀) x₀) (𝓝[<] (1 : ℝ)) (𝓝 (D₀ x₀)) at hcomp
    simpa [hD₀_x₀] using hcomp
  have htend_norm : Tendsto (fun r : ℝ ↦ ‖fderiv ℝ f (r • x₀) x₀‖) (𝓝[<] (1 : ℝ))
      (𝓝 (burgethConstant n a)) := by
    have hburg_pos : 0 < burgethConstant n a := burgethConstant_pos hn ha
    have h_abs : Tendsto (fun r : ℝ ↦ |fderiv ℝ u (r • x₀) x₀|) (𝓝[<] (1 : ℝ))
        (𝓝 (burgethConstant n a)) := by
      simpa only [abs_of_pos hburg_pos] using htend_du.abs
    refine h_abs.congr' ?_
    have hnear : ∀ᶠ r in 𝓝[<] (1 : ℝ), r • x₀ ∈ ball x₀ δ := by
      have hray : Tendsto (fun r : ℝ ↦ r • x₀) (𝓝[<] (1 : ℝ)) (𝓝 x₀) := by
        have hcont : Continuous fun r : ℝ ↦ r • x₀ := continuous_id.smul continuous_const
        simpa only [one_smul] using (hcont.tendsto 1).mono_left nhdsWithin_le_nhds
      exact hray (isOpen_ball.mem_nhds hx₀_ball)
    filter_upwards [hnear] with r hr
    have hdiff_r : HasFDerivAt f (ψ.comp (fderiv ℝ u (r • x₀))) (r • x₀) :=
      ψ.hasFDerivAt.comp (r • x₀) (hu_diff (r • x₀) hr).hasFDerivAt
    rw [hdiff_r.fderiv]
    simp [ψ, norm_smul, Real.norm_eq_abs, hy₀_norm]
  exact ⟨f, L, hharm, hmaps, hf0, hfx₀, hL, h_adj, htend_norm⟩

/-- **Theorem 2.12 (`\label{DKalHil}`, sharpness in dimension `n = 2`)**: for every complex
Hilbert space `H` and unit vectors `a ∈ ∂B²`, `b ∈ ∂𝔹`, there exists a harmonic mapping
`f : B² → 𝔹 ⊂ H` extending smoothly past `a` with `f 0 = 0`, `f a = b`,
`realMixedAdjoint L b = (2 / π) • a`, and `‖D_r f(ra)‖ → 2 / π` as `r → 1⁻`. -/
theorem theorem_2_11_sharp_two {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {a : EuclideanSpace ℝ (Fin 2)} (ha : a ∈ sphere 0 1)
    {b : H} (hb : b ∈ sphere 0 1) :
    ∃ f : EuclideanSpace ℝ (Fin 2) → H, ∃ L : EuclideanSpace ℝ (Fin 2) →L[ℝ] H,
      HarmonicOnNhd f (ball 0 1) ∧
      MapsTo f (ball 0 1) (ball 0 1) ∧
      f 0 = 0 ∧
      f a = b ∧
      HasFDerivAt f L a ∧
      realMixedAdjoint L b = (2 / Real.pi) • a ∧
      Tendsto (fun r : ℝ ↦ ‖fderiv ℝ f (r • a) a‖) (𝓝[<] 1) (𝓝 (2 / Real.pi)) := by
  have ha_norm : ‖a‖ = 1 := mem_sphere_zero_iff_norm.mp ha
  have hb_norm : ‖b‖ = 1 := mem_sphere_zero_iff_norm.mp hb
  have hc : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  let u : EuclideanSpace ℝ (Fin 2) → ℝ := extremalCapScalar 2 (1 / 2) a
  let ψ : ℝ →L[ℝ] H := ContinuousLinearMap.toSpanSingleton ℝ b
  let f : EuclideanSpace ℝ (Fin 2) → H := fun x ↦ u x • b
  let D₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := fderiv ℝ u a
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] H := ψ.comp D₀
  obtain ⟨δ, hδ, hu_cd⟩ := contDiffOn_extremalCapScalar_near (n := 2) le_rfl hc ha_norm
  have ha_ball : a ∈ ball a δ := mem_ball_self hδ
  have hu_diff : ∀ x ∈ ball a δ, DifferentiableAt ℝ u x := fun x hx ↦
    (hu_cd.differentiableOn (by norm_num) x hx).differentiableAt (isOpen_ball.mem_nhds hx)
  have hL : HasFDerivAt f L a :=
    (ψ.hasFDerivAt.comp a (hu_diff a ha_ball).hasFDerivAt)
  have hharm : HarmonicOnNhd f (ball 0 1) :=
    fun x hx ↦ (harmonicOnNhd_extremalCapScalar (n := 2) le_rfl (1 / 2) a x hx).comp_CLM ψ
  have hmaps : MapsTo f (ball 0 1) (ball 0 1) := fun x hx ↦ by
    have hmem := extremalCapScalar_mem_Ioo (n := 2) le_rfl hc ha_norm hx
    rw [mem_ball_zero_iff]
    dsimp only [f]
    rw [norm_smul, Real.norm_eq_abs, hb_norm, mul_one]
    exact abs_lt.mpr hmem
  have hf0 : f 0 = 0 := by
    dsimp only [f, u]
    rw [extremalCapScalar_zero (n := 2) le_rfl hc ha_norm]
    norm_num
  have hfa : f a = b := by
    dsimp only [f, u]
    rw [extremalCapScalar_self (1 / 2) ha_norm, one_smul]
  obtain ⟨lam, hlam_nn, hcol, hnorm, heq, hle, hd⟩ :=
    mixed_boundary_normal_eq_smul_ball hmaps ha (by rw [hfa]; exact hb) hL.hasFDerivWithinAt
  rw [hfa] at hcol hd heq
  have hd_cl : HasDerivWithinAt (harmonicExtremalUpperCl 2 (1 / 2)) lam (Icc (0 : ℝ) 1) 1 := by
    refine hd.congr (fun r hr ↦ ?_) ?_
    · dsimp only [f, u]
      have hre : (inner ℂ b (extremalCapScalar 2 (1 / 2) a (r • a) • b)).re =
          extremalCapScalar 2 (1 / 2) a (r • a) := by
        change (inner ℂ b (((extremalCapScalar 2 (1 / 2) a (r • a) : ℝ) : ℂ) • b)).re = _
        rw [inner_smul_right, inner_self_eq_norm_sq_to_K, hb_norm]
        simp
      rw [hre, extremalCapScalar_radial_eq (n := 2) le_rfl hc ha_norm hr]
    · dsimp only [f, u]
      rw [one_smul, extremalCapScalar_self (1 / 2) ha_norm, one_smul,
        inner_self_eq_norm_sq_to_K, hb_norm]
      simp
  have hd_burg := hasDerivWithinAt_harmonicExtremalUpperCl_one (n := 2) le_rfl hc
  have hlam_eq : lam = 2 / Real.pi := by
    have huniq := (uniqueDiffOn_Icc (zero_lt_one' ℝ) 1
      (right_mem_Icc.mpr zero_le_one)).eq_deriv _ hd_cl hd_burg
    rw [show 2 * (1 / 2 : ℝ) - 1 = 0 by norm_num,
      burgethConstant_zero_eq_kalajConstant le_rfl, kalajConstant_two] at huniq
    exact huniq
  have hD₀_a : D₀ a = 2 / Real.pi := by
    have h1 : (inner ℂ b (L a)).re = D₀ a := by
      change (inner ℂ b (((D₀ a : ℝ) : ℂ) • b)).re = D₀ a
      rw [inner_smul_right, inner_self_eq_norm_sq_to_K, hb_norm]
      simp
    linarith [heq, hlam_eq, h1]
  have h_adj : realMixedAdjoint L b = (2 / Real.pi) • a := by
    rw [hcol, hlam_eq]
  have hfderiv_cont : ContinuousAt (fderiv ℝ u) a :=
    (hu_cd.continuousOn_fderiv_of_isOpen isOpen_ball (by norm_num)).continuousAt
      (isOpen_ball.mem_nhds ha_ball)
  have htend_du : Tendsto (fun r : ℝ ↦ fderiv ℝ u (r • a) a) (𝓝[<] (1 : ℝ)) (𝓝 (2 / Real.pi)) := by
    have hray : Tendsto (fun r : ℝ ↦ r • a) (𝓝[<] (1 : ℝ)) (𝓝 a) := by
      have hcont : Continuous fun r : ℝ ↦ r • a := continuous_id.smul continuous_const
      simpa only [one_smul] using (hcont.tendsto 1).mono_left nhdsWithin_le_nhds
    have hcomp := ((ContinuousLinearMap.apply ℝ ℝ a).continuous.continuousAt.comp
      hfderiv_cont).tendsto.comp hray
    change Tendsto (fun r : ℝ ↦ fderiv ℝ u (r • a) a) (𝓝[<] (1 : ℝ)) (𝓝 (D₀ a)) at hcomp
    simpa [hD₀_a] using hcomp
  have htend_norm : Tendsto (fun r : ℝ ↦ ‖fderiv ℝ f (r • a) a‖) (𝓝[<] (1 : ℝ))
      (𝓝 (2 / Real.pi)) := by
    have hpi_pos : 0 < 2 / Real.pi := div_pos two_pos Real.pi_pos
    have h_abs : Tendsto (fun r : ℝ ↦ |fderiv ℝ u (r • a) a|) (𝓝[<] (1 : ℝ))
        (𝓝 (2 / Real.pi)) := by
      simpa only [abs_of_pos hpi_pos] using htend_du.abs
    refine h_abs.congr' ?_
    have hnear : ∀ᶠ r in 𝓝[<] (1 : ℝ), r • a ∈ ball a δ := by
      have hray : Tendsto (fun r : ℝ ↦ r • a) (𝓝[<] (1 : ℝ)) (𝓝 a) := by
        have hcont : Continuous fun r : ℝ ↦ r • a := continuous_id.smul continuous_const
        simpa only [one_smul] using (hcont.tendsto 1).mono_left nhdsWithin_le_nhds
      exact hray (isOpen_ball.mem_nhds ha_ball)
    filter_upwards [hnear] with r hr
    have hdiff_r : HasFDerivAt f (ψ.comp (fderiv ℝ u (r • a))) (r • a) :=
      ψ.hasFDerivAt.comp (r • a) (hu_diff (r • a) hr).hasFDerivAt
    rw [hdiff_r.fderiv]
    simp [ψ, norm_smul, Real.norm_eq_abs, hb_norm]
  exact ⟨f, L, hharm, hmaps, hf0, hfa, hL, h_adj, htend_norm⟩

end SharpExtremals

end Papers.arxiv_2111_02384
end
