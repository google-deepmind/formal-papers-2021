module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bálint Farkas, Béla Nagy, Szilárd Gy.
   Révész, "A homeomorphism theorem for sums of translates", arXiv:2112.11029,
   https://arxiv.org/abs/2112.11029. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.Semicontinuity.Defs
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Topology.Order.Monotone
import TauCeti.Analysis.Calculus.Rademacher

/-!
# Concave One-Sided Derivatives and Kernel Functions

This module develops the one-sided derivative calculus for concave functions on open real
intervals `(a, b)` together with the theory of kernel functions on `(-1, 0) ∪ (0, 1)` and their
continuous extended-real extensions `kernelExt K : [-1, 1] → EReal` for the formalization of
Bálint Farkas, Béla Nagy, and Szilárd Gy. Révész, *A homeomorphism theorem for sums of
translates* (`arXiv:2112.11029v3`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2112_11029.leftDeriv`, `Papers.arxiv_2112_11029.rightDeriv`: left and right
  derivatives `D_- K` and `D_+ K` defined via `derivWithin` on `Set.Iio t` and `Set.Ioi t`.
* `Papers.arxiv_2112_11029.sub_le_mul_of_mem_Icc_deriv_of_concaveOn`,
  `Papers.arxiv_2112_11029.abs_sub_le_max_deriv_of_concaveOn`: supergradient and compact
  subinterval Lipschitz bounds for concave functions on `Set.Ioo a b`.
* `Papers.arxiv_2112_11029.tendsto_leftDeriv_nhdsWithin_Iio`,
  `Papers.arxiv_2112_11029.upperSemicontinuousOn_leftDeriv_of_concaveOn`,
  `Papers.arxiv_2112_11029.tendsto_rightDeriv_nhdsWithin_Ioi`,
  `Papers.arxiv_2112_11029.lowerSemicontinuousOn_rightDeriv_of_concaveOn`: one-sided continuity
  and semicontinuity of `D_- K` and `D_+ K`.
* `Papers.arxiv_2112_11029.IsKernelFunction`, `Papers.arxiv_2112_11029.kernelExt`: kernel
  functions on `(-1, 0) ∪ (0, 1)` and their extended-real extension to `ℝ`, continuous on
  `[-1, 1]` and bounded above.
* `Papers.arxiv_2112_11029.IsMonotoneKernel`,
  `Papers.arxiv_2112_11029.IsStrictMonotoneKernel`, `Papers.arxiv_2112_11029.SatisfiesPM`,
  `Papers.arxiv_2112_11029.IsSingularKernel`, `Papers.arxiv_2112_11029.IsStrictConcaveKernel`:
  monotonicity `(M)`, periodized `c`-monotonicity `(PM_c)`, singularity `(∞)`, and strict
  concavity conditions, with the equivalence `satisfiesPM_iff_leftDeriv` and the implication
  `IsStrictMonotoneKernel.exists_pos_satisfiesPM`.

## Source correspondence

* `homeo-arxiv-revision-final.tex`, `sec:Preliminaries`
  (`eq:Kzero`, `cond:monotone`, `cond:PM`, `cond:infty`, `cor:homeo3`) and `sec:Lipschitz`
  (one-sided derivatives and reformulation of `(PM_c)`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_11029

open Set Filter Topology MeasureTheory

/-! ### One-sided derivatives on `ℝ` -/

/-- The left-hand derivative `D_- K(t)` of `K : ℝ → ℝ` at `t`, defined as the derivative within
`(-∞, t)`. -/
noncomputable def leftDeriv (K : ℝ → ℝ) (t : ℝ) : ℝ :=
  derivWithin K (Set.Iio t) t

/-- Unapplied unfolding equation for `leftDeriv`. -/
theorem leftDeriv_def : leftDeriv = fun K t ↦ derivWithin K (Set.Iio t) t := by
  rfl

@[simp, grind =]
theorem leftDeriv_apply (K : ℝ → ℝ) (t : ℝ) :
    leftDeriv K t = derivWithin K (Set.Iio t) t := by
  rfl

/-- The right-hand derivative `D_+ K(t)` of `K : ℝ → ℝ` at `t`, defined as the derivative within
`(t, ∞)`. -/
noncomputable def rightDeriv (K : ℝ → ℝ) (t : ℝ) : ℝ :=
  derivWithin K (Set.Ioi t) t

/-- Unapplied unfolding equation for `rightDeriv`. -/
theorem rightDeriv_def : rightDeriv = fun K t ↦ derivWithin K (Set.Ioi t) t := by
  rfl

@[simp, grind =]
theorem rightDeriv_apply (K : ℝ → ℝ) (t : ℝ) :
    rightDeriv K t = derivWithin K (Set.Ioi t) t := by
  rfl

/-! ### Concave calculus on an open interval `Set.Ioo a b` -/

/-- A concave function on an open interval `(a, b)` is continuous on `(a, b)`. -/
theorem ConcaveOn.continuousOn_Ioo {a b : ℝ} {K : ℝ → ℝ}
    (hK : ConcaveOn ℝ (Set.Ioo a b) K) : ContinuousOn K (Set.Ioo a b) :=
  hK.continuousOn isOpen_Ioo

private lemma mem_interior_Ioo {a b t : ℝ} (ht : t ∈ Set.Ioo a b) :
    t ∈ interior (Set.Ioo a b) := by
  rwa [interior_Ioo]

/-- At every point `t ∈ (a, b)`, a concave function `K` on `(a, b)` has left-hand derivative
`leftDeriv K t`. -/
theorem hasDerivWithinAt_leftDeriv_of_concaveOn {a b t : ℝ} {K : ℝ → ℝ}
    (hK : ConcaveOn ℝ (Set.Ioo a b) K) (ht : t ∈ Set.Ioo a b) :
    HasDerivWithinAt K (leftDeriv K t) (Set.Iio t) t := by
  have hneg := hK.neg.hasDerivWithinAt_leftDeriv_of_mem_interior (mem_interior_Ioo ht)
  have h1 : HasDerivWithinAt (fun x ↦ - -K x) (-derivWithin (-K) (Set.Iio t) t) (Set.Iio t) t :=
    hneg.neg
  simp only [neg_neg] at h1
  have hd : leftDeriv K t = -derivWithin (-K) (Set.Iio t) t := by
    rw [leftDeriv_apply, h1.derivWithin (uniqueDiffWithinAt_Iio t)]
  rwa [← hd] at h1

/-- At every point `t ∈ (a, b)`, a concave function `K` on `(a, b)` has right-hand derivative
`rightDeriv K t`. -/
theorem hasDerivWithinAt_rightDeriv_of_concaveOn {a b t : ℝ} {K : ℝ → ℝ}
    (hK : ConcaveOn ℝ (Set.Ioo a b) K) (ht : t ∈ Set.Ioo a b) :
    HasDerivWithinAt K (rightDeriv K t) (Set.Ioi t) t := by
  have hneg := hK.neg.hasDerivWithinAt_rightDeriv_of_mem_interior (mem_interior_Ioo ht)
  have h1 : HasDerivWithinAt (fun x ↦ - -K x) (-derivWithin (-K) (Set.Ioi t) t) (Set.Ioi t) t :=
    hneg.neg
  simp only [neg_neg] at h1
  have hd : rightDeriv K t = -derivWithin (-K) (Set.Ioi t) t := by
    rw [rightDeriv_apply, h1.derivWithin (uniqueDiffWithinAt_Ioi t)]
  rwa [← hd] at h1

/-- For a concave function `K` on `(a, b)`, `D_+ K(t) ≤ D_- K(t)` at every `t ∈ (a, b)`. -/
theorem rightDeriv_le_leftDeriv_of_concaveOn {a b t : ℝ} {K : ℝ → ℝ}
    (hK : ConcaveOn ℝ (Set.Ioo a b) K) (ht : t ∈ Set.Ioo a b) :
    rightDeriv K t ≤ leftDeriv K t := by
  have hle := hK.neg.leftDeriv_le_rightDeriv_of_mem_interior (mem_interior_Ioo ht)
  have hl := (hasDerivWithinAt_leftDeriv_of_concaveOn hK ht).neg.derivWithin
    (uniqueDiffWithinAt_Iio t)
  have hr := (hasDerivWithinAt_rightDeriv_of_concaveOn hK ht).neg.derivWithin
    (uniqueDiffWithinAt_Ioi t)
  rw [hl, hr] at hle
  linarith

/-- For a concave function `K` on `(a, b)` and `x, y ∈ (a, b)` with `x < y`, the left-hand
derivative at `y` is bounded above by the secant slope between `x` and `y`. -/
theorem leftDeriv_le_slope_of_concaveOn {a b x y : ℝ} {K : ℝ → ℝ}
    (hK : ConcaveOn ℝ (Set.Ioo a b) K) (hx : x ∈ Set.Ioo a b) (hy : y ∈ Set.Ioo a b)
    (hxy : x < y) : leftDeriv K y ≤ slope K x y :=
  hK.le_slope_of_hasDerivWithinAt_Iio hx hy hxy (hasDerivWithinAt_leftDeriv_of_concaveOn hK hy)

/-- For a concave function `K` on `(a, b)` and `x, y ∈ (a, b)` with `x < y`, the secant slope
between `x` and `y` is bounded above by the right-hand derivative at `x`. -/
theorem slope_le_rightDeriv_of_concaveOn {a b x y : ℝ} {K : ℝ → ℝ}
    (hK : ConcaveOn ℝ (Set.Ioo a b) K) (hx : x ∈ Set.Ioo a b) (hy : y ∈ Set.Ioo a b)
    (hxy : x < y) : slope K x y ≤ rightDeriv K x :=
  hK.slope_le_of_hasDerivWithinAt_Ioi hx hy hxy (hasDerivWithinAt_rightDeriv_of_concaveOn hK hx)

/-- For a concave function `K` on `(a, b)` and `x, y ∈ (a, b)` with `x < y`, we have
`D_- K(y) ≤ D_+ K(x)`. -/
theorem leftDeriv_le_rightDeriv_of_lt_of_concaveOn {a b x y : ℝ} {K : ℝ → ℝ}
    (hK : ConcaveOn ℝ (Set.Ioo a b) K) (hx : x ∈ Set.Ioo a b) (hy : y ∈ Set.Ioo a b)
    (hxy : x < y) : leftDeriv K y ≤ rightDeriv K x :=
  (leftDeriv_le_slope_of_concaveOn hK hx hy hxy).trans
    (slope_le_rightDeriv_of_concaveOn hK hx hy hxy)

/-- Supergradient inequality for concave functions on `(a, b)`: for any `x, y ∈ (a, b)` and any
`ξ ∈ [D_+ K(x), D_- K(x)]`, we have `K y - K x ≤ ξ * (y - x)`. -/
theorem sub_le_mul_of_mem_Icc_deriv_of_concaveOn {a b x y ξ : ℝ} {K : ℝ → ℝ}
    (hK : ConcaveOn ℝ (Set.Ioo a b) K) (hx : x ∈ Set.Ioo a b) (hy : y ∈ Set.Ioo a b)
    (hξ : ξ ∈ Set.Icc (rightDeriv K x) (leftDeriv K x)) :
    K y - K x ≤ ξ * (y - x) := by
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · have hsl : (K y - K x) / (y - x) ≤ ξ := by
      rw [← slope_def_field]
      exact (slope_le_rightDeriv_of_concaveOn hK hx hy hxy).trans hξ.1
    exact (div_le_iff₀ (sub_pos.mpr hxy)).mp hsl
  · simp
  · have hsl : ξ ≤ (K x - K y) / (x - y) := by
      rw [← slope_def_field]
      exact hξ.2.trans (leftDeriv_le_slope_of_concaveOn hK hy hx hyx)
    have hmul := (le_div_iff₀ (sub_pos.mpr hyx)).mp hsl
    linarith

/-- Linear upper bound using `leftDeriv K x` as a supergradient on `(a, b)`. -/
theorem sub_le_leftDeriv_mul_of_concaveOn {a b x y : ℝ} {K : ℝ → ℝ}
    (hK : ConcaveOn ℝ (Set.Ioo a b) K) (hx : x ∈ Set.Ioo a b) (hy : y ∈ Set.Ioo a b) :
    K y - K x ≤ leftDeriv K x * (y - x) :=
  sub_le_mul_of_mem_Icc_deriv_of_concaveOn hK hx hy
    ⟨rightDeriv_le_leftDeriv_of_concaveOn hK hx, le_rfl⟩

/-- Linear upper bound using `rightDeriv K x` as a supergradient on `(a, b)`. -/
theorem sub_le_rightDeriv_mul_of_concaveOn {a b x y : ℝ} {K : ℝ → ℝ}
    (hK : ConcaveOn ℝ (Set.Ioo a b) K) (hx : x ∈ Set.Ioo a b) (hy : y ∈ Set.Ioo a b) :
    K y - K x ≤ rightDeriv K x * (y - x) :=
  sub_le_mul_of_mem_Icc_deriv_of_concaveOn hK hx hy
    ⟨le_rfl, rightDeriv_le_leftDeriv_of_concaveOn hK hx⟩

/-- For a strictly concave function `K` on `(a, b)` and `x, y ∈ (a, b)` with `x < y`, the
left-hand derivative at `y` is strictly less than `slope K x y`. -/
theorem leftDeriv_lt_slope_of_strictConcaveOn {a b x y : ℝ} {K : ℝ → ℝ}
    (hK : StrictConcaveOn ℝ (Set.Ioo a b) K) (hx : x ∈ Set.Ioo a b) (hy : y ∈ Set.Ioo a b)
    (hxy : x < y) : leftDeriv K y < slope K x y :=
  hK.lt_slope_of_hasDerivWithinAt_Iio hx hy hxy
    (hasDerivWithinAt_leftDeriv_of_concaveOn hK.concaveOn hy)

/-- For a strictly concave function `K` on `(a, b)` and `x, y ∈ (a, b)` with `x < y`,
`slope K x y` is strictly less than the right-hand derivative at `x`. -/
theorem slope_lt_rightDeriv_of_strictConcaveOn {a b x y : ℝ} {K : ℝ → ℝ}
    (hK : StrictConcaveOn ℝ (Set.Ioo a b) K) (hx : x ∈ Set.Ioo a b) (hy : y ∈ Set.Ioo a b)
    (hxy : x < y) : slope K x y < rightDeriv K x :=
  hK.slope_lt_of_hasDerivWithinAt_Ioi hx hy hxy
    (hasDerivWithinAt_rightDeriv_of_concaveOn hK.concaveOn hx)

/-- For a strictly concave function `K` on `(a, b)` and `x, y ∈ (a, b)` with `x < y`, we have
`D_- K(y) < D_+ K(x)`. -/
theorem leftDeriv_lt_rightDeriv_of_lt_of_strictConcaveOn {a b x y : ℝ} {K : ℝ → ℝ}
    (hK : StrictConcaveOn ℝ (Set.Ioo a b) K) (hx : x ∈ Set.Ioo a b) (hy : y ∈ Set.Ioo a b)
    (hxy : x < y) : leftDeriv K y < rightDeriv K x :=
  (leftDeriv_lt_slope_of_strictConcaveOn hK hx hy hxy).trans
    (slope_lt_rightDeriv_of_strictConcaveOn hK hx hy hxy)

/-- The left-hand derivative `D_- K` of a concave function on `(a, b)` is non-increasing on
`(a, b)`. -/
theorem antitoneOn_leftDeriv_of_concaveOn {a b : ℝ} {K : ℝ → ℝ}
    (hK : ConcaveOn ℝ (Set.Ioo a b) K) : AntitoneOn (leftDeriv K) (Set.Ioo a b) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  · exact (leftDeriv_le_rightDeriv_of_lt_of_concaveOn hK hx hy hlt).trans
      (rightDeriv_le_leftDeriv_of_concaveOn hK hx)

/-- The right-hand derivative `D_+ K` of a concave function on `(a, b)` is non-increasing on
`(a, b)`. -/
theorem antitoneOn_rightDeriv_of_concaveOn {a b : ℝ} {K : ℝ → ℝ}
    (hK : ConcaveOn ℝ (Set.Ioo a b) K) : AntitoneOn (rightDeriv K) (Set.Ioo a b) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  · exact (rightDeriv_le_leftDeriv_of_concaveOn hK hy).trans
      (leftDeriv_le_rightDeriv_of_lt_of_concaveOn hK hx hy hlt)

/-- Left-continuity of the left-hand derivative `D_- K` at any interior point `t ∈ (a, b)` of a
concave function on `(a, b)`. -/
theorem tendsto_leftDeriv_nhdsWithin_Iio {a b t : ℝ} {K : ℝ → ℝ}
    (hK : ConcaveOn ℝ (Set.Ioo a b) K) (ht : t ∈ Set.Ioo a b) :
    Filter.Tendsto (leftDeriv K) (𝓝[<] t) (𝓝 (leftDeriv K t)) := by
  rw [tendsto_order]
  refine ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
  · filter_upwards [Ioo_mem_nhdsLT ht.1] with s hs
    have hsab : s ∈ Set.Ioo a b := ⟨hs.1, hs.2.trans ht.2⟩
    exact hc.trans_le (antitoneOn_leftDeriv_of_concaveOn hK hsab ht hs.2.le)
  · have hd := hasDerivWithinAt_iff_tendsto_slope.mp
      (hasDerivWithinAt_leftDeriv_of_concaveOn hK ht)
    have hdiff : Set.Iio t \ {t} = Set.Iio t := by
      ext x; simp only [Set.mem_sdiff, Set.mem_Iio, Set.mem_singleton_iff, and_iff_left_iff_imp]
      exact ne_of_lt
    rw [hdiff] at hd
    have hev : ∀ᶠ u in 𝓝[<] t, u ∈ Set.Ioo a t ∧ slope K t u < c :=
      (eventually_mem_set.mpr (Ioo_mem_nhdsLT ht.1)).and (hd.eventually (gt_mem_nhds hc))
    obtain ⟨u, hu, hslope⟩ := hev.exists
    have huab : u ∈ Set.Ioo a b := ⟨hu.1, hu.2.trans ht.2⟩
    have hcont : ContinuousAt K t :=
      (ConcaveOn.continuousOn_Ioo hK).continuousAt (Ioo_mem_nhds ht.1 ht.2)
    have hlim : Filter.Tendsto (fun s ↦ (K s - K u) / (s - u)) (𝓝 t)
        (𝓝 ((K t - K u) / (t - u))) :=
      (hcont.sub continuousAt_const).div (continuousAt_id.sub continuousAt_const)
        (sub_ne_zero.mpr hu.2.ne')
    rw [← slope_def_field, slope_comm K u t] at hlim
    have hlt_ev : ∀ᶠ s in 𝓝[<] t, (K s - K u) / (s - u) < c :=
      (hlim.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hslope)
    filter_upwards [Ioo_mem_nhdsLT hu.2, hlt_ev] with s hs hsls
    have hsab : s ∈ Set.Ioo a b := ⟨hu.1.trans hs.1, hs.2.trans ht.2⟩
    have hle := leftDeriv_le_slope_of_concaveOn hK huab hsab hs.1
    rw [slope_def_field] at hle
    exact hle.trans_lt hsls

/-- The left-hand derivative `D_- K` of a concave function on `(a, b)` is upper semicontinuous on
`(a, b)`. -/
theorem upperSemicontinuousOn_leftDeriv_of_concaveOn {a b : ℝ} {K : ℝ → ℝ}
    (hK : ConcaveOn ℝ (Set.Ioo a b) K) : UpperSemicontinuousOn (leftDeriv K) (Set.Ioo a b) := by
  rw [upperSemicontinuousOn_iff]
  intro t ht c hc
  have hleft := eventually_nhdsWithin_iff.mp
    ((tendsto_leftDeriv_nhdsWithin_Iio hK ht).eventually (gt_mem_nhds hc))
  rw [eventually_nhdsWithin_iff]
  filter_upwards [hleft, Ioo_mem_nhds ht.1 ht.2] with s hsl hsab _
  rcases lt_trichotomy s t with hlt | rfl | hgt
  · exact hsl hlt
  · exact hc
  · exact (antitoneOn_leftDeriv_of_concaveOn hK ht ⟨ht.1.trans hgt, hsab.2⟩ hgt.le).trans_lt hc

/-- Right-continuity of the right-hand derivative `D_+ K` at any interior point `t ∈ (a, b)` of a
concave function on `(a, b)`. -/
theorem tendsto_rightDeriv_nhdsWithin_Ioi {a b t : ℝ} {K : ℝ → ℝ}
    (hK : ConcaveOn ℝ (Set.Ioo a b) K) (ht : t ∈ Set.Ioo a b) :
    Filter.Tendsto (rightDeriv K) (𝓝[>] t) (𝓝 (rightDeriv K t)) := by
  rw [tendsto_order]
  refine ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
  · have hd := hasDerivWithinAt_iff_tendsto_slope.mp
      (hasDerivWithinAt_rightDeriv_of_concaveOn hK ht)
    have hdiff : Set.Ioi t \ {t} = Set.Ioi t := by
      ext x; simp only [Set.mem_sdiff, Set.mem_Ioi, Set.mem_singleton_iff, and_iff_left_iff_imp]
      exact ne_of_gt
    rw [hdiff] at hd
    have hev : ∀ᶠ u in 𝓝[>] t, u ∈ Set.Ioo t b ∧ c < slope K t u :=
      (eventually_mem_set.mpr (Ioo_mem_nhdsGT ht.2)).and (hd.eventually (lt_mem_nhds hc))
    obtain ⟨u, hu, hslope⟩ := hev.exists
    have huab : u ∈ Set.Ioo a b := ⟨ht.1.trans hu.1, hu.2⟩
    have hcont : ContinuousAt K t :=
      (ConcaveOn.continuousOn_Ioo hK).continuousAt (Ioo_mem_nhds ht.1 ht.2)
    have hlim : Filter.Tendsto (fun s ↦ (K u - K s) / (u - s)) (𝓝 t)
        (𝓝 ((K u - K t) / (u - t))) :=
      (continuousAt_const.sub hcont).div (continuousAt_const.sub continuousAt_id)
        (sub_ne_zero.mpr hu.1.ne')
    rw [← slope_def_field] at hlim
    have hgt_ev : ∀ᶠ s in 𝓝[>] t, c < (K u - K s) / (u - s) :=
      (hlim.mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds hslope)
    filter_upwards [Ioo_mem_nhdsGT hu.1, hgt_ev] with s hs hsls
    have hsab : s ∈ Set.Ioo a b := ⟨ht.1.trans hs.1, hs.2.trans hu.2⟩
    have hle := slope_le_rightDeriv_of_concaveOn hK hsab huab hs.2
    rw [slope_def_field] at hle
    exact hsls.trans_le hle
  · filter_upwards [Ioo_mem_nhdsGT ht.2] with s hs
    exact (antitoneOn_rightDeriv_of_concaveOn hK ht ⟨ht.1.trans hs.1, hs.2⟩ hs.1.le).trans_lt hc

/-- The right-hand derivative `D_+ K` of a concave function on `(a, b)` is lower semicontinuous on
`(a, b)`. -/
theorem lowerSemicontinuousOn_rightDeriv_of_concaveOn {a b : ℝ} {K : ℝ → ℝ}
    (hK : ConcaveOn ℝ (Set.Ioo a b) K) : LowerSemicontinuousOn (rightDeriv K) (Set.Ioo a b) := by
  rw [lowerSemicontinuousOn_iff]
  intro t ht c hc
  have hright := eventually_nhdsWithin_iff.mp
    ((tendsto_rightDeriv_nhdsWithin_Ioi hK ht).eventually (lt_mem_nhds hc))
  rw [eventually_nhdsWithin_iff]
  filter_upwards [hright, Ioo_mem_nhds ht.1 ht.2] with s hsr hsab _
  rcases lt_trichotomy s t with hlt | rfl | hgt
  · exact hc.trans_le (antitoneOn_rightDeriv_of_concaveOn hK ⟨hsab.1, hlt.trans ht.2⟩ ht hlt.le)
  · exact hc
  · exact hsr hgt

/-- Lipschitz estimate on any compact subinterval `[u, v] ⊆ (a, b)` for a concave function `K`,
with Lipschitz constant `max |D_+ K(u)| |D_- K(v)|`. -/
theorem abs_sub_le_max_deriv_of_concaveOn {a b u v x y : ℝ} {K : ℝ → ℝ}
    (hK : ConcaveOn ℝ (Set.Ioo a b) K) (hau : a < u) (huv : u ≤ v) (hvb : v < b)
    (hx : x ∈ Set.Icc u v) (hy : y ∈ Set.Icc u v) :
    |K x - K y| ≤ max |rightDeriv K u| |leftDeriv K v| * |x - y| := by
  have bound : ∀ p ∈ Set.Icc u v, ∀ q ∈ Set.Icc u v, p < q →
      |K q - K p| ≤ max |rightDeriv K u| |leftDeriv K v| * (q - p) := by
    intro p hp q hq hpq
    have hpab : p ∈ Set.Ioo a b := ⟨hau.trans_le hp.1, hp.2.trans_lt hvb⟩
    have hqab : q ∈ Set.Ioo a b := ⟨hau.trans_le hq.1, hq.2.trans_lt hvb⟩
    have huab : u ∈ Set.Ioo a b := ⟨hau, huv.trans_lt hvb⟩
    have hvab : v ∈ Set.Ioo a b := ⟨hau.trans_le huv, hvb⟩
    have hlow : leftDeriv K v ≤ slope K p q :=
      (antitoneOn_leftDeriv_of_concaveOn hK hqab hvab hq.2).trans
        (leftDeriv_le_slope_of_concaveOn hK hpab hqab hpq)
    have hhigh : slope K p q ≤ rightDeriv K u :=
      (slope_le_rightDeriv_of_concaveOn hK hpab hqab hpq).trans
        (antitoneOn_rightDeriv_of_concaveOn hK huab hpab hp.1)
    have habs : |slope K p q| ≤ max |rightDeriv K u| |leftDeriv K v| := by
      rw [abs_le]
      exact ⟨(neg_le_neg (le_max_right _ _)).trans ((neg_abs_le _).trans hlow),
        hhigh.trans ((le_abs_self _).trans (le_max_left _ _))⟩
    have hpos : 0 < q - p := sub_pos.mpr hpq
    have hmul := mul_le_mul_of_nonneg_right habs hpos.le
    rwa [slope_def_field, abs_div, abs_of_pos hpos, div_mul_cancel₀ _ hpos.ne'] at hmul
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · rw [abs_sub_comm, abs_sub_comm x y, abs_of_pos (sub_pos.mpr hxy)]
    exact bound x hx y hy hxy
  · simp
  · rw [abs_of_pos (sub_pos.mpr hyx)]
    exact bound y hy x hx hyx

/-- If `K` is differentiable at `t`, then its left-hand derivative `leftDeriv K t` coincides with
`deriv K t`. -/
theorem leftDeriv_eq_deriv_of_differentiableAt {K : ℝ → ℝ} {t : ℝ}
    (hd : DifferentiableAt ℝ K t) : leftDeriv K t = deriv K t :=
  hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iio t)

/-- If `K` is differentiable at `t`, then its right-hand derivative `rightDeriv K t` coincides
with `deriv K t`. -/
theorem rightDeriv_eq_deriv_of_differentiableAt {K : ℝ → ℝ} {t : ℝ}
    (hd : DifferentiableAt ℝ K t) : rightDeriv K t = deriv K t :=
  hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi t)

/-- A concave function on `(a, b)` is almost everywhere differentiable on `(a, b)` with respect to
Lebesgue measure. -/
theorem ae_differentiableAt_of_concaveOn_Ioo {a b : ℝ} {K : ℝ → ℝ}
    (hK : ConcaveOn ℝ (Set.Ioo a b) K) :
    ∀ᵐ t ∂MeasureTheory.volume, t ∈ Set.Ioo a b → DifferentiableAt ℝ K t :=
  (hK.locallyLipschitzOn isOpen_Ioo).ae_differentiableAt_of_mem isOpen_Ioo

/-- Every concave function on a nonempty bounded open interval `(a, b)` is bounded above. -/
theorem exists_upperBound_of_concaveOn_Ioo {a b : ℝ} {K : ℝ → ℝ}
    (hK : ConcaveOn ℝ (Set.Ioo a b) K) (hab : a < b) :
    ∃ M : ℝ, ∀ t ∈ Set.Ioo a b, K t ≤ M := by
  set m : ℝ := (a + b) / 2 with hm_def
  have hm : m ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  set c : ℝ := leftDeriv K m
  refine ⟨K m + |c| * (b - a), fun t ht ↦ ?_⟩
  have hsub := sub_le_leftDeriv_mul_of_concaveOn hK hm ht
  have h1 : c * (t - m) ≤ |c| * |t - m| := by rw [← abs_mul]; exact le_abs_self _
  have h2 : |t - m| ≤ b - a := abs_le.mpr ⟨by linarith [ht.1, hm.2], by linarith [ht.2, hm.1]⟩
  have h3 := mul_le_mul_of_nonneg_left h2 (abs_nonneg c)
  linarith

/-- A concave function `K` on `(a, b)` (`a < b`) has a right-hand limit in `EReal` at `a` which is
not `⊤`. -/
theorem exists_tendsto_ereal_nhdsWithin_Ioi_of_concaveOn {a b : ℝ} {K : ℝ → ℝ}
    (hK : ConcaveOn ℝ (Set.Ioo a b) K) (hab : a < b) :
    ∃ L : EReal, L ≠ ⊤ ∧ Filter.Tendsto (fun t ↦ (K t : EReal)) (𝓝[>] a) (𝓝 L) := by
  set m : ℝ := (a + b) / 2 with hm_def
  have hm : m ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  have ham : a < m := hm.1
  set c : ℝ := leftDeriv K m
  let g : ℝ → EReal := fun t ↦ ((K t - c * t : ℝ) : EReal)
  have hg_mono : MonotoneOn g (Set.Ioo a m) := by
    intro x hx y hy hxy
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · exact le_rfl
    · have hxab : x ∈ Set.Ioo a b := ⟨hx.1, hx.2.trans hm.2⟩
      have hyab : y ∈ Set.Ioo a b := ⟨hy.1, hy.2.trans hm.2⟩
      have hsl : c ≤ (K y - K x) / (y - x) := by
        rw [← slope_def_field]
        exact (antitoneOn_leftDeriv_of_concaveOn hK hyab hm hy.2.le).trans
          (leftDeriv_le_slope_of_concaveOn hK hxab hyab hlt)
      have hmul := (le_div_iff₀ (sub_pos.mpr hlt)).mp hsl
      exact EReal.coe_le_coe_iff.mpr (by linarith)
  have hne : (Set.Ioo a m).Nonempty := ⟨(a + m) / 2, by linarith, by linarith⟩
  have hlim_Ioo := hg_mono.tendsto_nhdsWithin_Ioo_right hne (OrderBot.bddBelow _)
  let L₀ : EReal := sInf (g '' Set.Ioo a m)
  have hL₀_ne_top : L₀ ≠ ⊤ := by
    obtain ⟨t₀, ht₀⟩ := hne
    have hle : L₀ ≤ g t₀ := sInf_le ⟨t₀, ht₀, rfl⟩
    exact ne_top_of_le_ne_top (EReal.coe_ne_top _) hle
  have hlin : Filter.Tendsto (fun t : ℝ ↦ ((c * t : ℝ) : EReal)) (𝓝[>] a)
      (𝓝 ((c * a : ℝ) : EReal)) := by
    have hc_cont : Continuous fun t : ℝ ↦ ((c * t : ℝ) : EReal) :=
      continuous_coe_real_ereal.comp (continuous_const.mul continuous_id)
    exact hc_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hadd_cont : ContinuousAt (fun p : EReal × EReal ↦ p.1 + p.2)
      (L₀, ((c * a : ℝ) : EReal)) :=
    EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot _)) (Or.inr (EReal.coe_ne_top _))
  have hsum := hadd_cont.tendsto.comp (hlim_Ioo.prodMk_nhds hlin)
  have heq : (fun t : ℝ ↦ g t + ((c * t : ℝ) : EReal)) = fun t : ℝ ↦ (K t : EReal) := by
    ext t
    simp only [g, ← EReal.coe_add, sub_add_cancel]
  rw [Function.comp_def, heq] at hsum
  refine ⟨L₀ + ((c * a : ℝ) : EReal), ?_, hsum⟩
  exact EReal.add_ne_top hL₀_ne_top (EReal.coe_ne_top _)

/-- A concave function `K` on `(a, b)` (`a < b`) has a left-hand limit in `EReal` at `b` which is
not `⊤`. -/
theorem exists_tendsto_ereal_nhdsWithin_Iio_of_concaveOn {a b : ℝ} {K : ℝ → ℝ}
    (hK : ConcaveOn ℝ (Set.Ioo a b) K) (hab : a < b) :
    ∃ L : EReal, L ≠ ⊤ ∧ Filter.Tendsto (fun t ↦ (K t : EReal)) (𝓝[<] b) (𝓝 L) := by
  have hKneg : ConcaveOn ℝ (Set.Ioo (-b) (-a)) (fun t ↦ K (-t)) := by
    have hmap : Set.Ioo (-b) (-a) = Neg.neg ⁻¹' Set.Ioo a b := by
      ext x
      simp only [Set.mem_Ioo, Set.mem_preimage]
      constructor <;> intro h <;> exact ⟨by linarith, by linarith⟩
    rw [hmap]
    exact hK.comp_linearMap (-LinearMap.id)
  obtain ⟨L, hLtop, hL⟩ :=
    exists_tendsto_ereal_nhdsWithin_Ioi_of_concaveOn hKneg (neg_lt_neg hab)
  refine ⟨L, hLtop, ?_⟩
  have hneg_tendsto : Filter.Tendsto (fun t : ℝ ↦ -t) (𝓝[<] b) (𝓝[>] (-b)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (continuous_neg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact neg_lt_neg ht
  have hcomp := hL.comp hneg_tendsto
  simpa [Function.comp_def] using hcomp

/-! ### Kernel functions and conditions `(M)`, `(PM_c)`, `(∞)` -/

/-- A function `K : ℝ → ℝ` is a kernel function on `(-1, 0) ∪ (0, 1)` if it is concave on
`(-1, 0)` and on `(0, 1)` and its right-hand and left-hand limits at `0` in `EReal` coincide. -/
def IsKernelFunction (K : ℝ → ℝ) : Prop :=
  ConcaveOn ℝ (Set.Ioo (-1) 0) K ∧ ConcaveOn ℝ (Set.Ioo 0 1) K ∧
    ∃ L : EReal, Filter.Tendsto (fun t ↦ (K t : EReal)) (𝓝[>] 0) (𝓝 L) ∧
      Filter.Tendsto (fun t ↦ (K t : EReal)) (𝓝[<] 0) (𝓝 L)

/-- Unapplied unfolding equation for `IsKernelFunction`. -/
theorem isKernelFunction_def :
    IsKernelFunction = fun (K : ℝ → ℝ) ↦
      ConcaveOn ℝ (Set.Ioo (-1) 0) K ∧ ConcaveOn ℝ (Set.Ioo 0 1) K ∧
        ∃ L : EReal, Filter.Tendsto (fun t ↦ (K t : EReal)) (𝓝[>] 0) (𝓝 L) ∧
          Filter.Tendsto (fun t ↦ (K t : EReal)) (𝓝[<] 0) (𝓝 L) := by rfl

@[simp, grind =]
theorem isKernelFunction_iff (K : ℝ → ℝ) :
    IsKernelFunction K ↔ ConcaveOn ℝ (Set.Ioo (-1) 0) K ∧ ConcaveOn ℝ (Set.Ioo 0 1) K ∧
      ∃ L : EReal, Filter.Tendsto (fun t ↦ (K t : EReal)) (𝓝[>] 0) (𝓝 L) ∧
        Filter.Tendsto (fun t ↦ (K t : EReal)) (𝓝[<] 0) (𝓝 L) := by rfl

/-- Concavity of a kernel function on `(-1, 0)`. -/
theorem IsKernelFunction.concaveOn_Ioo_neg {K : ℝ → ℝ} (hK : IsKernelFunction K) :
    ConcaveOn ℝ (Set.Ioo (-1) 0) K := hK.1

/-- Concavity of a kernel function on `(0, 1)`. -/
theorem IsKernelFunction.concaveOn_Ioo_pos {K : ℝ → ℝ} (hK : IsKernelFunction K) :
    ConcaveOn ℝ (Set.Ioo 0 1) K := hK.2.1

/-- The extended-real kernel `kernelExt K : ℝ → EReal` extending `K` from `(-1, 0) ∪ (0, 1)` to
`[-1, 1]` by one-sided limits at `0`, `-1`, and `1`, and `⊥` outside `[-1, 1]`. -/
noncomputable def kernelExt (K : ℝ → ℝ) (t : ℝ) : EReal :=
  if t ∈ Set.Ioo (-1 : ℝ) 0 ∪ Set.Ioo 0 1 then (K t : EReal)
  else if t = 0 then limUnder (𝓝[>] (0 : ℝ)) (fun s ↦ (K s : EReal))
  else if t = -1 then limUnder (𝓝[>] (-1 : ℝ)) (fun s ↦ (K s : EReal))
  else if t = 1 then limUnder (𝓝[<] (1 : ℝ)) (fun s ↦ (K s : EReal))
  else ⊥

/-- Unapplied unfolding equation for `kernelExt`. -/
theorem kernelExt_def :
    kernelExt = fun K t ↦
      if t ∈ Set.Ioo (-1 : ℝ) 0 ∪ Set.Ioo 0 1 then (K t : EReal)
      else if t = 0 then limUnder (𝓝[>] (0 : ℝ)) (fun s ↦ (K s : EReal))
      else if t = -1 then limUnder (𝓝[>] (-1 : ℝ)) (fun s ↦ (K s : EReal))
      else if t = 1 then limUnder (𝓝[<] (1 : ℝ)) (fun s ↦ (K s : EReal))
      else ⊥ := by rfl

/-- Value of `kernelExt K` on `(-1, 0)`. -/
theorem kernelExt_of_mem_Ioo_neg {K : ℝ → ℝ} {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 0) :
    kernelExt K t = (K t : EReal) := by
  rw [kernelExt_def]; dsimp only
  exact ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl ht) h

/-- Value of `kernelExt K` on `(0, 1)`. -/
theorem kernelExt_of_mem_Ioo_pos {K : ℝ → ℝ} {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    kernelExt K t = (K t : EReal) := by
  rw [kernelExt_def]; dsimp only
  exact ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr ht) h

/-- Value of `kernelExt K` on `(-1, 1) \ {0}`. -/
theorem kernelExt_of_mem_Ioo_of_ne_zero {K : ℝ → ℝ} {t : ℝ}
    (ht : t ∈ Set.Ioo (-1 : ℝ) 1) (ht0 : t ≠ 0) :
    kernelExt K t = (K t : EReal) := by
  rcases lt_or_gt_of_ne ht0 with hneg | hpos
  · exact kernelExt_of_mem_Ioo_neg ⟨ht.1, hneg⟩
  · exact kernelExt_of_mem_Ioo_pos ⟨hpos, ht.2⟩

@[simp, grind =]
theorem kernelExt_zero (K : ℝ → ℝ) :
    kernelExt K 0 = limUnder (𝓝[>] (0 : ℝ)) (fun s ↦ (K s : EReal)) := by
  rw [kernelExt_def]; norm_num

@[simp, grind =]
theorem kernelExt_neg_one (K : ℝ → ℝ) :
    kernelExt K (-1) = limUnder (𝓝[>] (-1 : ℝ)) (fun s ↦ (K s : EReal)) := by
  rw [kernelExt_def]; norm_num

@[simp, grind =]
theorem kernelExt_one (K : ℝ → ℝ) :
    kernelExt K 1 = limUnder (𝓝[<] (1 : ℝ)) (fun s ↦ (K s : EReal)) := by
  rw [kernelExt_def]; norm_num

/-- Outside `[-1, 1]`, `kernelExt K` evaluates to `⊥`. -/
theorem kernelExt_of_notMem_Icc {K : ℝ → ℝ} {t : ℝ} (ht : t ∉ Set.Icc (-1 : ℝ) 1) :
    kernelExt K t = ⊥ := by
  have h1 : t ∉ Set.Ioo (-1 : ℝ) 0 ∪ Set.Ioo 0 1 := by
    rintro (h | h) <;> exact ht ⟨by linarith [h.1], by linarith [h.2]⟩
  have h0 : t ≠ 0 := fun h ↦ ht (by rw [h]; norm_num)
  have hm1 : t ≠ -1 := fun h ↦ ht (by rw [h]; norm_num)
  have hp1 : t ≠ 1 := fun h ↦ ht (by rw [h]; norm_num)
  rw [kernelExt_def]; simp [h1, h0, hm1, hp1]

/-- Right-hand limit of `kernelExt K` at `0` equals `kernelExt K 0`. -/
theorem IsKernelFunction.tendsto_kernelExt_zero_right {K : ℝ → ℝ} (hK : IsKernelFunction K) :
    Filter.Tendsto (kernelExt K) (𝓝[>] 0) (𝓝 (kernelExt K 0)) := by
  obtain ⟨_, _, L, hL_right, _⟩ := hK
  rw [kernelExt_zero, hL_right.limUnder_eq]
  refine hL_right.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs using (kernelExt_of_mem_Ioo_pos hs).symm

/-- Left-hand limit of `kernelExt K` at `0` equals `kernelExt K 0`. -/
theorem IsKernelFunction.tendsto_kernelExt_zero_left {K : ℝ → ℝ} (hK : IsKernelFunction K) :
    Filter.Tendsto (kernelExt K) (𝓝[<] 0) (𝓝 (kernelExt K 0)) := by
  obtain ⟨_, _, L, hL_right, hL_left⟩ := hK
  rw [kernelExt_zero, hL_right.limUnder_eq]
  refine hL_left.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 0)] with s hs
  exact (kernelExt_of_mem_Ioo_neg hs).symm

/-- Right-hand limit of `kernelExt K` at `-1` equals `kernelExt K (-1)`. -/
theorem IsKernelFunction.tendsto_kernelExt_neg_one {K : ℝ → ℝ} (hK : IsKernelFunction K) :
    Filter.Tendsto (kernelExt K) (𝓝[>] (-1)) (𝓝 (kernelExt K (-1))) := by
  obtain ⟨L, _, hL⟩ :=
    exists_tendsto_ereal_nhdsWithin_Ioi_of_concaveOn hK.1 (by norm_num : (-1 : ℝ) < 0)
  rw [kernelExt_neg_one, hL.limUnder_eq]
  refine hL.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (-1 : ℝ) < 0)] with s hs
  exact (kernelExt_of_mem_Ioo_neg hs).symm

/-- Left-hand limit of `kernelExt K` at `1` equals `kernelExt K 1`. -/
theorem IsKernelFunction.tendsto_kernelExt_one {K : ℝ → ℝ} (hK : IsKernelFunction K) :
    Filter.Tendsto (kernelExt K) (𝓝[<] 1) (𝓝 (kernelExt K 1)) := by
  obtain ⟨L, _, hL⟩ := exists_tendsto_ereal_nhdsWithin_Iio_of_concaveOn hK.2.1 zero_lt_one
  rw [kernelExt_one, hL.limUnder_eq]
  refine hL.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with s hs using (kernelExt_of_mem_Ioo_pos hs).symm

/-- For any kernel function `K`, the extended kernel `kernelExt K` is continuous on `[-1, 1]`. -/
theorem IsKernelFunction.continuousOn_kernelExt {K : ℝ → ℝ} (hK : IsKernelFunction K) :
    ContinuousOn (kernelExt K) (Set.Icc (-1) 1) := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | hgt_m1
  · exact (continuousWithinAt_Ioi_iff_Ici.mp hK.tendsto_kernelExt_neg_one).mono
      Set.Icc_subset_Ici_self
  · rcases eq_or_lt_of_le ht.2 with rfl | hlt_1
    · exact (continuousWithinAt_Iio_iff_Iic.mp hK.tendsto_kernelExt_one).mono
        Set.Icc_subset_Iic_self
    · rcases lt_trichotomy t 0 with hneg | rfl | hpos
      · have hce : ContinuousAt (fun s ↦ (K s : EReal)) t :=
          continuous_coe_real_ereal.continuousAt.comp
            ((ConcaveOn.continuousOn_Ioo hK.1).continuousAt (Ioo_mem_nhds hgt_m1 hneg))
        have heq : kernelExt K =ᶠ[𝓝 t] fun s ↦ (K s : EReal) := by
          filter_upwards [Ioo_mem_nhds hgt_m1 hneg] with s hs using kernelExt_of_mem_Ioo_neg hs
        exact (hce.congr heq.symm).continuousWithinAt
      · exact (continuousAt_iff_continuous_left_right.mpr
          ⟨continuousWithinAt_Iio_iff_Iic.mp hK.tendsto_kernelExt_zero_left,
            continuousWithinAt_Ioi_iff_Ici.mp hK.tendsto_kernelExt_zero_right⟩).continuousWithinAt
      · have hce : ContinuousAt (fun s ↦ (K s : EReal)) t :=
          continuous_coe_real_ereal.continuousAt.comp
            ((ConcaveOn.continuousOn_Ioo hK.2.1).continuousAt (Ioo_mem_nhds hpos hlt_1))
        have heq : kernelExt K =ᶠ[𝓝 t] fun s ↦ (K s : EReal) := by
          filter_upwards [Ioo_mem_nhds hpos hlt_1] with s hs using kernelExt_of_mem_Ioo_pos hs
        exact (hce.congr heq.symm).continuousWithinAt

/-- Every kernel function `K` has an upper bound `M : ℝ` on `[-1, 1]` for `kernelExt K`. -/
theorem IsKernelFunction.exists_upperBound_kernelExt {K : ℝ → ℝ} (hK : IsKernelFunction K) :
    ∃ M : ℝ, ∀ t ∈ Set.Icc (-1 : ℝ) 1, kernelExt K t ≤ (M : EReal) := by
  obtain ⟨M₁, hM₁⟩ := exists_upperBound_of_concaveOn_Ioo hK.1 (by norm_num : (-1 : ℝ) < 0)
  obtain ⟨M₂, hM₂⟩ := exists_upperBound_of_concaveOn_Ioo hK.2.1 zero_lt_one
  let M : ℝ := max M₁ M₂
  refine ⟨M, fun t ht ↦ ?_⟩
  have hbound_neg : ∀ s ∈ Set.Ioo (-1 : ℝ) 0, kernelExt K s ≤ (M : EReal) := fun s hs ↦ by
    rw [kernelExt_of_mem_Ioo_neg hs]
    exact EReal.coe_le_coe_iff.mpr ((hM₁ s hs).trans (le_max_left M₁ M₂))
  have hbound_pos : ∀ s ∈ Set.Ioo (0 : ℝ) 1, kernelExt K s ≤ (M : EReal) := fun s hs ↦ by
    rw [kernelExt_of_mem_Ioo_pos hs]
    exact EReal.coe_le_coe_iff.mpr ((hM₂ s hs).trans (le_max_right M₁ M₂))
  rcases eq_or_lt_of_le ht.1 with rfl | hgt_m1
  · refine le_of_tendsto hK.tendsto_kernelExt_neg_one ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (-1 : ℝ) < 0)] with s hs using hbound_neg s hs
  · rcases eq_or_lt_of_le ht.2 with rfl | hlt_1
    · refine le_of_tendsto hK.tendsto_kernelExt_one ?_
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with s hs using hbound_pos s hs
    · rcases lt_trichotomy t 0 with hneg | rfl | hpos
      · exact hbound_neg t ⟨hgt_m1, hneg⟩
      · refine le_of_tendsto hK.tendsto_kernelExt_zero_right ?_
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs using hbound_pos s hs
      · exact hbound_pos t ⟨hpos, hlt_1⟩

/-- For any kernel function `K`, `kernelExt K t` never takes the value `⊤`. -/
theorem IsKernelFunction.kernelExt_ne_top {K : ℝ → ℝ} (hK : IsKernelFunction K) (t : ℝ) :
    kernelExt K t ≠ ⊤ := by
  by_cases ht : t ∈ Set.Icc (-1 : ℝ) 1
  · obtain ⟨M, hM⟩ := hK.exists_upperBound_kernelExt
    exact ne_top_of_le_ne_top (EReal.coe_ne_top M) (hM t ht)
  · rw [kernelExt_of_notMem_Icc ht]; exact bot_ne_top

/-- Condition `(M)`: a kernel function `K` is monotone if it is non-increasing on `(-1, 0)` and
non-decreasing on `(0, 1)`. -/
def IsMonotoneKernel (K : ℝ → ℝ) : Prop :=
  IsKernelFunction K ∧ AntitoneOn K (Set.Ioo (-1) 0) ∧ MonotoneOn K (Set.Ioo 0 1)

/-- Unapplied unfolding equation for `IsMonotoneKernel`. -/
theorem isMonotoneKernel_def :
    IsMonotoneKernel = fun K ↦
      IsKernelFunction K ∧ AntitoneOn K (Set.Ioo (-1) 0) ∧ MonotoneOn K (Set.Ioo 0 1) := by rfl

@[simp, grind =]
theorem isMonotoneKernel_iff (K : ℝ → ℝ) :
    IsMonotoneKernel K ↔
      IsKernelFunction K ∧ AntitoneOn K (Set.Ioo (-1) 0) ∧ MonotoneOn K (Set.Ioo 0 1) := by rfl

/-- Strict monotonicity of a kernel function `K`: strictly decreasing on `(-1, 0)` and strictly
increasing on `(0, 1)`. -/
def IsStrictMonotoneKernel (K : ℝ → ℝ) : Prop :=
  IsKernelFunction K ∧ StrictAntiOn K (Set.Ioo (-1) 0) ∧ StrictMonoOn K (Set.Ioo 0 1)

/-- Unapplied unfolding equation for `IsStrictMonotoneKernel`. -/
theorem isStrictMonotoneKernel_def :
    IsStrictMonotoneKernel = fun K ↦
      IsKernelFunction K ∧ StrictAntiOn K (Set.Ioo (-1) 0) ∧ StrictMonoOn K (Set.Ioo 0 1) := by rfl

@[simp, grind =]
theorem isStrictMonotoneKernel_iff (K : ℝ → ℝ) :
    IsStrictMonotoneKernel K ↔
      IsKernelFunction K ∧ StrictAntiOn K (Set.Ioo (-1) 0) ∧ StrictMonoOn K (Set.Ioo 0 1) := by rfl

/-- Every strictly monotone kernel function is a monotone kernel function. -/
theorem IsStrictMonotoneKernel.isMonotoneKernel {K : ℝ → ℝ} (hK : IsStrictMonotoneKernel K) :
    IsMonotoneKernel K :=
  ⟨hK.1, hK.2.1.antitoneOn, hK.2.2.monotoneOn⟩

/-- Periodized `c`-monotonicity `(PM_c)`: `K` is a kernel function satisfying
`K'(t) - K'(t - 1) ≥ c` for Lebesgue-almost every `t ∈ (0, 1)`. -/
def SatisfiesPM (c : ℝ) (K : ℝ → ℝ) : Prop :=
  IsKernelFunction K ∧
    ∀ᵐ t ∂MeasureTheory.volume, t ∈ Set.Ioo (0 : ℝ) 1 → c ≤ deriv K t - deriv K (t - 1)

/-- Unapplied unfolding equation for `SatisfiesPM`. -/
theorem satisfiesPM_def :
    SatisfiesPM = fun c K ↦ IsKernelFunction K ∧
      ∀ᵐ t ∂MeasureTheory.volume, t ∈ Set.Ioo (0 : ℝ) 1 → c ≤ deriv K t - deriv K (t - 1) := by rfl

@[simp, grind =]
theorem satisfiesPM_iff (c : ℝ) (K : ℝ → ℝ) :
    SatisfiesPM c K ↔ IsKernelFunction K ∧
      ∀ᵐ t ∂MeasureTheory.volume, t ∈ Set.Ioo (0 : ℝ) 1 → c ≤ deriv K t - deriv K (t - 1) := by rfl

/-- Reformulation of periodized `c`-monotonicity `(PM_c)` in terms of the left-hand derivative
`D_- K(t) - D_- K(t - 1) ≥ c` everywhere on `(0, 1)`. -/
theorem satisfiesPM_iff_leftDeriv {c : ℝ} {K : ℝ → ℝ} :
    SatisfiesPM c K ↔
      IsKernelFunction K ∧ ∀ t ∈ Set.Ioo (0 : ℝ) 1, c ≤ leftDeriv K t - leftDeriv K (t - 1) := by
  have ae_both : ∀ hK : IsKernelFunction K, ∀ᵐ s ∂MeasureTheory.volume,
      s ∈ Set.Ioo (0 : ℝ) 1 → DifferentiableAt ℝ K s ∧ DifferentiableAt ℝ K (s - 1) := by
    intro hK
    have hae_pos := ae_differentiableAt_of_concaveOn_Ioo hK.2.1
    have hmp := MeasureTheory.measurePreserving_sub_right MeasureTheory.volume (1 : ℝ)
    have hae_neg := hmp.quasiMeasurePreserving.ae (ae_differentiableAt_of_concaveOn_Ioo hK.1)
    filter_upwards [hae_pos, hae_neg] with s hdp hdn hs01
    exact ⟨hdp hs01, hdn ⟨by linarith [hs01.1], by linarith [hs01.2]⟩⟩
  constructor
  · rintro ⟨hK, hae⟩
    refine ⟨hK, fun t ht ↦ ?_⟩
    have hae_left : ∀ᵐ s ∂MeasureTheory.volume,
        s ∈ Set.Ioo (0 : ℝ) 1 → c ≤ leftDeriv K s - leftDeriv K (s - 1) := by
      filter_upwards [hae, ae_both hK] with s hs hd hs01
      rw [leftDeriv_eq_deriv_of_differentiableAt (hd hs01).1,
        leftDeriv_eq_deriv_of_differentiableAt (hd hs01).2]
      exact hs hs01
    by_contra hlt
    push Not at hlt
    have htm1 : t - 1 ∈ Set.Ioo (-1 : ℝ) 0 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have ht1 := tendsto_leftDeriv_nhdsWithin_Iio hK.2.1 ht
    have hsub_tendsto : Filter.Tendsto (fun s : ℝ ↦ s - 1) (𝓝[<] t) (𝓝[<] (t - 1)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((continuous_id.sub continuous_const).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact sub_lt_sub_right hs 1
    have ht2 := (tendsto_leftDeriv_nhdsWithin_Iio hK.1 htm1).comp hsub_tendsto
    have hev : ∀ᶠ s in 𝓝[<] t, s ∈ Set.Ioo (0 : ℝ) t ∧
        leftDeriv K s - leftDeriv K (s - 1) < c :=
      (eventually_mem_set.mpr (Ioo_mem_nhdsLT ht.1)).and
        ((ht1.sub ht2).eventually (gt_mem_nhds hlt))
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev)
    let u : ℝ := max 0 (t - δ / 2)
    have hut : u < t := max_lt ht.1 (by linarith)
    have hsub_null : Set.Ioo u t ⊆
        {s : ℝ | ¬(s ∈ Set.Ioo (0 : ℝ) 1 → c ≤ leftDeriv K s - leftDeriv K (s - 1))} := by
      intro s hs
      have hdist : dist s t < δ := by
        rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hs.2)]
        linarith [hs.1, le_max_right 0 (t - δ / 2)]
      obtain ⟨_, hsc⟩ := hball hdist hs.2
      exact fun h ↦ hsc.not_ge (h ⟨(le_max_left 0 _).trans_lt hs.1, hs.2.trans ht.2⟩)
    have hvol_zero : MeasureTheory.volume (Set.Ioo u t) = 0 :=
      MeasureTheory.measure_mono_null hsub_null (MeasureTheory.ae_iff.mp hae_left)
    rw [Real.volume_Ioo] at hvol_zero
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hut)).ne' hvol_zero
  · rintro ⟨hK, hall⟩
    refine ⟨hK, ?_⟩
    filter_upwards [ae_both hK] with t hd ht
    rw [← leftDeriv_eq_deriv_of_differentiableAt (hd ht).1,
      ← leftDeriv_eq_deriv_of_differentiableAt (hd ht).2]
    exact hall t ht

/-- Every strictly monotone kernel function satisfies periodized `c`-monotonicity `(PM_c)` for
some strictly positive constant `c > 0`. -/
theorem IsStrictMonotoneKernel.exists_pos_satisfiesPM {K : ℝ → ℝ}
    (hK : IsStrictMonotoneKernel K) : ∃ c > 0, SatisfiesPM c K := by
  obtain ⟨hker, hanti, hmono⟩ := hK
  have hc1 : 0 < rightDeriv K (1 / 2) := by
    have h12 : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
    have h34 : (3 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
    have hsl : 0 < slope K (1 / 2) (3 / 4) := by
      rw [slope_def_field]
      exact div_pos (sub_pos.mpr (hmono h12 h34 (by norm_num))) (by norm_num)
    exact hsl.trans_le (slope_le_rightDeriv_of_concaveOn hker.2.1 h12 h34 (by norm_num))
  have hc2 : 0 < -leftDeriv K (-1 / 2) := by
    have hm34 : (-3 / 4 : ℝ) ∈ Set.Ioo (-1 : ℝ) 0 := by norm_num
    have hm12 : (-1 / 2 : ℝ) ∈ Set.Ioo (-1 : ℝ) 0 := by norm_num
    have hsl : slope K (-3 / 4) (-1 / 2) < 0 := by
      rw [slope_def_field]
      exact div_neg_of_neg_of_pos (sub_neg.mpr (hanti hm34 hm12 (by norm_num))) (by norm_num)
    linarith [leftDeriv_le_slope_of_concaveOn hker.1 hm34 hm12 (by norm_num)]
  set c : ℝ := min (rightDeriv K (1 / 2)) (-leftDeriv K (-1 / 2)) with hc_def
  refine ⟨c, lt_min hc1 hc2, satisfiesPM_iff_leftDeriv.mpr ⟨hker, fun t ht ↦ ?_⟩⟩
  have htm1 : t - 1 ∈ Set.Ioo (-1 : ℝ) 0 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hpos_t : 0 ≤ leftDeriv K t := by
    set z : ℝ := (t + 1) / 2 with hz_def
    have hz : z ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have htz : t < z := by linarith [ht.2]
    have hsl : 0 ≤ slope K t z := by
      rw [slope_def_field]
      exact div_nonneg (sub_nonneg.mpr (hmono ht hz htz).le) (sub_pos.mpr htz).le
    exact hsl.trans ((slope_le_rightDeriv_of_concaveOn hker.2.1 ht hz htz).trans
      (rightDeriv_le_leftDeriv_of_concaveOn hker.2.1 ht))
  have hneg_tm1 : leftDeriv K (t - 1) ≤ 0 := by
    set w : ℝ := (t - 2) / 2 with hw_def
    have hw : w ∈ Set.Ioo (-1 : ℝ) 0 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hwt : w < t - 1 := by linarith [ht.1]
    have hsl : slope K w (t - 1) ≤ 0 := by
      rw [slope_def_field]
      exact div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (hanti hw htm1 hwt).le) (sub_pos.mpr hwt).le
    exact (leftDeriv_le_slope_of_concaveOn hker.1 hw htm1 hwt).trans hsl
  rcases le_total t (1 / 2) with hle | hge
  · have h12 : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
    have hge1 : rightDeriv K (1 / 2) ≤ leftDeriv K t :=
      (rightDeriv_le_leftDeriv_of_concaveOn hker.2.1 h12).trans
        (antitoneOn_leftDeriv_of_concaveOn hker.2.1 ht h12 hle)
    linarith [min_le_left (rightDeriv K (1 / 2)) (-leftDeriv K (-1 / 2))]
  · have hm12 : (-1 / 2 : ℝ) ∈ Set.Ioo (-1 : ℝ) 0 := by norm_num
    have hle2 : leftDeriv K (t - 1) ≤ leftDeriv K (-1 / 2) :=
      antitoneOn_leftDeriv_of_concaveOn hker.1 hm12 htm1 (by linarith)
    linarith [min_le_right (rightDeriv K (1 / 2)) (-leftDeriv K (-1 / 2))]

/-- Condition `(∞)`: a kernel function `K` is singular if `kernelExt K 0 = ⊥` (`-∞`). -/
def IsSingularKernel (K : ℝ → ℝ) : Prop :=
  IsKernelFunction K ∧ kernelExt K 0 = ⊥

/-- Unapplied unfolding equation for `IsSingularKernel`. -/
theorem isSingularKernel_def :
    IsSingularKernel = fun K ↦ IsKernelFunction K ∧ kernelExt K 0 = ⊥ := by rfl

@[simp, grind =]
theorem isSingularKernel_iff (K : ℝ → ℝ) :
    IsSingularKernel K ↔ IsKernelFunction K ∧ kernelExt K 0 = ⊥ := by rfl

/-- Every singular kernel function is a kernel function. -/
theorem IsSingularKernel.isKernelFunction {K : ℝ → ℝ} (hK : IsSingularKernel K) :
    IsKernelFunction K := hK.1

/-- Singularity value `kernelExt K 0 = ⊥` of a singular kernel. -/
theorem IsSingularKernel.kernelExt_zero {K : ℝ → ℝ} (hK : IsSingularKernel K) :
    kernelExt K 0 = ⊥ := hK.2

/-- Characterization of singular kernels via `K(t) → -∞` (`Filter.atBot`) as `t ↓ 0` and `t ↑ 0`. -/
theorem isSingularKernel_iff_tendsto_atBot {K : ℝ → ℝ} :
    IsSingularKernel K ↔
      IsKernelFunction K ∧ Filter.Tendsto K (𝓝[>] 0) Filter.atBot ∧
        Filter.Tendsto K (𝓝[<] 0) Filter.atBot := by
  constructor
  · rintro ⟨hK, hbot⟩
    refine ⟨hK, ?_, ?_⟩
    · rw [← EReal.tendsto_coe_nhds_bot_iff]
      refine (hbot ▸ hK.tendsto_kernelExt_zero_right).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs using kernelExt_of_mem_Ioo_pos hs
    · rw [← EReal.tendsto_coe_nhds_bot_iff]
      refine (hbot ▸ hK.tendsto_kernelExt_zero_left).congr' ?_
      filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 0)] with s hs
      exact kernelExt_of_mem_Ioo_neg hs
  · rintro ⟨hK, hright, _⟩
    exact ⟨hK, kernelExt_zero K ▸ (EReal.tendsto_coe_nhds_bot_iff.mpr hright).limUnder_eq⟩

/-- For a singular kernel `K`, `kernelExt K` tends to `⊥` along `𝓝[[-1, 1]] 0`. -/
theorem IsSingularKernel.tendsto_kernelExt_nhds_zero {K : ℝ → ℝ} (hK : IsSingularKernel K) :
    Filter.Tendsto (kernelExt K) (𝓝[Set.Icc (-1) 1] 0) (𝓝 (⊥ : EReal)) :=
  hK.2 ▸ hK.1.continuousOn_kernelExt 0 (by norm_num)

/-- A kernel function `K` is strictly concave if it is strictly concave on `(-1, 0)` and on
`(0, 1)`. -/
def IsStrictConcaveKernel (K : ℝ → ℝ) : Prop :=
  IsKernelFunction K ∧ StrictConcaveOn ℝ (Set.Ioo (-1) 0) K ∧ StrictConcaveOn ℝ (Set.Ioo 0 1) K

/-- Unapplied unfolding equation for `IsStrictConcaveKernel`. -/
theorem isStrictConcaveKernel_def :
    IsStrictConcaveKernel = fun K ↦
      IsKernelFunction K ∧ StrictConcaveOn ℝ (Set.Ioo (-1) 0) K ∧
        StrictConcaveOn ℝ (Set.Ioo 0 1) K := by rfl

@[simp, grind =]
theorem isStrictConcaveKernel_iff (K : ℝ → ℝ) :
    IsStrictConcaveKernel K ↔
      IsKernelFunction K ∧ StrictConcaveOn ℝ (Set.Ioo (-1) 0) K ∧
        StrictConcaveOn ℝ (Set.Ioo 0 1) K := by rfl

/-- Every strictly concave kernel function is a kernel function. -/
theorem IsStrictConcaveKernel.isKernelFunction {K : ℝ → ℝ} (hK : IsStrictConcaveKernel K) :
    IsKernelFunction K := hK.1

/-- Strict concavity of a strictly concave kernel function on `(-1, 0)`. -/
theorem IsStrictConcaveKernel.strictConcaveOn_Ioo_neg {K : ℝ → ℝ}
    (hK : IsStrictConcaveKernel K) : StrictConcaveOn ℝ (Set.Ioo (-1) 0) K := hK.2.1

/-- Strict concavity of a strictly concave kernel function on `(0, 1)`. -/
theorem IsStrictConcaveKernel.strictConcaveOn_Ioo_pos {K : ℝ → ℝ}
    (hK : IsStrictConcaveKernel K) : StrictConcaveOn ℝ (Set.Ioo 0 1) K := hK.2.2

end Papers.arxiv_2112_11029
