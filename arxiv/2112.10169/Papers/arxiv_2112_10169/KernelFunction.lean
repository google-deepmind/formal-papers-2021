module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bálint Farkas, Béla Nagy, Szilárd Gy.
   Révész, "On the weighted Bojanov-Chebyshev Problem and the sum of translates method of
   Fenton", arXiv:2112.10169, https://arxiv.org/abs/2112.10169, DOI:
   https://doi.org/10.4213/sm9714e. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Order.LeftRightLim
public import Papers.arxiv_2112_10169.ExtendedReal

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Kernel Functions, Concrete Kernels, and the Interval Perturbation Lemma

Concave, monotone, strictly monotone, and singular kernel functions on $[-1, 1]$ with values in
`WithBot ℝ`, canonical boundary extension by one-sided limits, concrete kernel families
($\log |t|$, $\sqrt{|t| + 4}$, and truncated logarithms $L_a$), and the five-part interval
perturbation lemma for sum-of-translates extremal problems (`arXiv:2112.10169v3`, Lemma 3.1).

## Main declarations

- **Kernel functions & regularity**: `Papers.arxiv_2112_10169.IsKernelFunction`,
  `Papers.arxiv_2112_10169.IsStrictlyConcaveKernel`,
  `Papers.arxiv_2112_10169.IsMonotoneKernel`,
  `Papers.arxiv_2112_10169.IsStrictlyMonotoneKernel`,
  `Papers.arxiv_2112_10169.IsSingularKernel`,
  `Papers.arxiv_2112_10169.exists_tendsto_nhdsGT_withBot_of_concaveOn`,
  `Papers.arxiv_2112_10169.exists_tendsto_nhdsLT_withBot_of_concaveOn`,
  `Papers.arxiv_2112_10169.extendKernel`,
  `Papers.arxiv_2112_10169.isKernelFunction_extendKernel`,
  `Papers.arxiv_2112_10169.IsKernelFunction.continuousOn_Icc`,
  `Papers.arxiv_2112_10169.IsKernelFunction.upperSemicontinuousOn_Icc`,
  `Papers.arxiv_2112_10169.IsKernelFunction.exists_upper_bound`,
  `Papers.arxiv_2112_10169.IsStrictlyConcaveKernel.isStrictlyMonotoneKernel`.
- **Concrete kernel families**: `Papers.arxiv_2112_10169.logKernel`,
  `Papers.arxiv_2112_10169.sqrtPerturbKernel`, `Papers.arxiv_2112_10169.truncLogKernel`, and
  their kernel class memberships and perturbation bounds.
- **Interval perturbation lemma**: `Papers.arxiv_2112_10169.wideningRatio`,
  `Papers.arxiv_2112_10169.interval_perturbation`, `Papers.arxiv_2112_10169.widening_ge_one_le`,
  `Papers.arxiv_2112_10169.widening_le_one_le`, `Papers.arxiv_2112_10169.widening_eq_one_le`,
  `Papers.arxiv_2112_10169.widening_ge_one_lt`, `Papers.arxiv_2112_10169.widening_le_one_lt`,
  `Papers.arxiv_2112_10169.widening_eq_one_lt`, `Papers.arxiv_2112_10169.widening_inside_le`,
  `Papers.arxiv_2112_10169.widening_inside_lt`.

## Source correspondence

Corresponds to `vegtelen-revision-arxiv.tex` (`arXiv:2112.10169v3`):
Section 2, Section 3, Section 5 ($L_a$), and Section 6
($\log |t|$).

## Formalization Notes

None.
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace Papers.arxiv_2112_10169

/-! ### Kernel functions, canonical extension, and regularity -/

/-- A function `K : ℝ → WithBot ℝ` is a *kernel function* on `[-1, 1]` if it is finite and concave
on `(-1, 0)` and `(0, 1)`, and its values at `0`, `-1`, and `1` agree with the corresponding
one-sided limits in `WithBot ℝ` (in particular, its left and right limits at `0` coincide). -/
structure IsKernelFunction (K : ℝ → WithBot ℝ) : Prop where
  /-- `K` takes finite values on `(-1, 0)`. -/
  ne_bot_on_neg : ∀ t ∈ Ioo (-1 : ℝ) 0, K t ≠ ⊥
  /-- `K` takes finite values on `(0, 1)`. -/
  ne_bot_on_pos : ∀ t ∈ Ioo (0 : ℝ) 1, K t ≠ ⊥
  /-- The real value of `K` is concave on `(-1, 0)`. -/
  concaveOn_neg : ConcaveOn ℝ (Ioo (-1 : ℝ) 0) (fun t ↦ realVal (K t))
  /-- The real value of `K` is concave on `(0, 1)`. -/
  concaveOn_pos : ConcaveOn ℝ (Ioo (0 : ℝ) 1) (fun t ↦ realVal (K t))
  /-- `K` converges to `K 0` from the left at `0`. -/
  tendsto_zero_left : Tendsto K (𝓝[<] 0) (𝓝 (K 0))
  /-- `K` converges to `K 0` from the right at `0`. -/
  tendsto_zero_right : Tendsto K (𝓝[>] 0) (𝓝 (K 0))
  /-- `K` converges to `K (-1)` from the right at `-1`. -/
  tendsto_neg_one : Tendsto K (𝓝[>] (-1)) (𝓝 (K (-1)))
  /-- `K` converges to `K 1` from the left at `1`. -/
  tendsto_one : Tendsto K (𝓝[<] 1) (𝓝 (K 1))

theorem isKernelFunction_iff {K : ℝ → WithBot ℝ} :
    IsKernelFunction K ↔
      (∀ t ∈ Ioo (-1 : ℝ) 0, K t ≠ ⊥) ∧ (∀ t ∈ Ioo (0 : ℝ) 1, K t ≠ ⊥) ∧
      ConcaveOn ℝ (Ioo (-1 : ℝ) 0) (fun t ↦ realVal (K t)) ∧
      ConcaveOn ℝ (Ioo (0 : ℝ) 1) (fun t ↦ realVal (K t)) ∧
      Tendsto K (𝓝[<] 0) (𝓝 (K 0)) ∧ Tendsto K (𝓝[>] 0) (𝓝 (K 0)) ∧
      Tendsto K (𝓝[>] (-1)) (𝓝 (K (-1))) ∧ Tendsto K (𝓝[<] 1) (𝓝 (K 1)) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩⟩

private lemma concaveOn_comp_neg {a b : ℝ} {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Ioo a b) f) :
    ConcaveOn ℝ (Ioo (-b) (-a)) (fun t ↦ f (-t)) :=
  ⟨convex_Ioo (-b) (-a), fun x hx y hy _ _ hp hq hpq ↦ by
    simpa only [smul_eq_mul, mul_neg, ← neg_add] using
      hf.2 (show -x ∈ Ioo a b from ⟨by linarith [hx.2], by linarith [hx.1]⟩)
        (show -y ∈ Ioo a b from ⟨by linarith [hy.2], by linarith [hy.1]⟩) hp hq hpq⟩

private lemma strictConcaveOn_comp_neg {a b : ℝ} {f : ℝ → ℝ}
    (hf : StrictConcaveOn ℝ (Ioo a b) f) :
    StrictConcaveOn ℝ (Ioo (-b) (-a)) (fun t ↦ f (-t)) :=
  ⟨convex_Ioo (-b) (-a), fun x hx y hy hxy _ _ hp hq hpq ↦ by
    simpa only [smul_eq_mul, mul_neg, ← neg_add] using
      hf.2 (show -x ∈ Ioo a b from ⟨by linarith [hx.2], by linarith [hx.1]⟩)
        (show -y ∈ Ioo a b from ⟨by linarith [hy.2], by linarith [hy.1]⟩)
        (neg_inj.not.mpr hxy) hp hq hpq⟩

private lemma tendsto_neg_nhdsLT_nhdsGT (a : ℝ) :
    Tendsto (fun t : ℝ ↦ -t) (𝓝[<] a) (𝓝[>] (-a)) :=
  continuous_neg.continuousWithinAt.tendsto_nhdsWithin
    fun _ (ht : _ ∈ Iio a) ↦ show _ ∈ Ioi (-a) from neg_lt_neg ht

private lemma tendsto_neg_nhdsGT_nhdsLT (a : ℝ) :
    Tendsto (fun t : ℝ ↦ -t) (𝓝[>] a) (𝓝[<] (-a)) :=
  continuous_neg.continuousWithinAt.tendsto_nhdsWithin
    fun _ (ht : _ ∈ Ioi a) ↦ show _ ∈ Iio (-a) from neg_lt_neg ht

/-- Reflection `t ↦ K (-t)` preserves `IsKernelFunction`. -/
theorem IsKernelFunction.comp_neg {K : ℝ → WithBot ℝ} (hK : IsKernelFunction K) :
    IsKernelFunction (fun t ↦ K (-t)) where
  ne_bot_on_neg t ht := hK.ne_bot_on_pos (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  ne_bot_on_pos t ht := hK.ne_bot_on_neg (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  concaveOn_neg := by simpa only [neg_zero] using concaveOn_comp_neg hK.concaveOn_pos
  concaveOn_pos := by simpa only [neg_neg, neg_zero] using concaveOn_comp_neg hK.concaveOn_neg
  tendsto_zero_left := by
    rw [neg_zero]
    exact hK.tendsto_zero_right.comp (by simpa only [neg_zero] using tendsto_neg_nhdsLT_nhdsGT 0)
  tendsto_zero_right := by
    rw [neg_zero]
    exact hK.tendsto_zero_left.comp (by simpa only [neg_zero] using tendsto_neg_nhdsGT_nhdsLT 0)
  tendsto_neg_one := by
    rw [neg_neg]
    exact hK.tendsto_one.comp (by simpa only [neg_neg] using tendsto_neg_nhdsGT_nhdsLT (-1))
  tendsto_one := hK.tendsto_neg_one.comp (tendsto_neg_nhdsLT_nhdsGT 1)

/-- Every real function concave on a nonempty open interval `(a, b)` admits a right-hand limit at
`a` in `WithBot ℝ` (either finite or `⊥`). -/
theorem exists_tendsto_nhdsGT_withBot_of_concaveOn {a b : ℝ} (hab : a < b) {K₀ : ℝ → ℝ}
    (hconc : ConcaveOn ℝ (Ioo a b) K₀) :
    ∃ y : WithBot ℝ, Tendsto (fun t ↦ (K₀ t : WithBot ℝ)) (𝓝[>] a) (𝓝 y) := by
  set c := (a + b) / 2 with hc_def
  have hac : a < c := by linarith [hc_def]
  have hcb : c < b := by linarith [hc_def]
  let φ : ℝ → ℝ := fun x ↦ (K₀ c - K₀ x) / (c - x)
  have hanti : AntitoneOn φ (Ioo a c) := fun x hx y hy hxy ↦ by
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · exact le_rfl
    · have hsec := hconc.neg.secant_mono_aux3 ⟨hx.1, hx.2.trans hcb⟩ ⟨hac, hcb⟩ hlt hy.2
      simp only [Pi.neg_apply] at hsec
      linarith [show (-K₀ c - -K₀ x) / (c - x) = -φ x by simp only [φ]; ring,
        show (-K₀ c - -K₀ y) / (c - y) = -φ y by simp only [φ]; ring]
  by_cases hbdd : BddAbove (φ '' Ioo a c)
  · set L := sSup (φ '' Ioo a c)
    have hφ := hanti.tendsto_nhdsWithin_Ioo_right ⟨(a + c) / 2, by linarith, by linarith⟩ hbdd
    have hsub : Tendsto (fun x : ℝ ↦ K₀ c - (c - x) * φ x) (𝓝[>] a) (𝓝 (K₀ c - (c - a) * L)) :=
      tendsto_const_nhds.sub
        (((continuous_const.sub continuous_id).continuousWithinAt.tendsto).mul hφ)
    have hK₀ : Tendsto K₀ (𝓝[>] a) (𝓝 (K₀ c - (c - a) * L)) := hsub.congr' (by
      filter_upwards [Ioo_mem_nhdsGT hac] with x hx
      simp only [φ]; rw [mul_div_cancel₀ _ (sub_ne_zero.mpr hx.2.ne')]; ring)
    exact ⟨((K₀ c - (c - a) * L : ℝ) : WithBot ℝ), (WithBot.continuous_coe.tendsto _).comp hK₀⟩
  · refine ⟨⊥, WithBot.tendsto_nhds_bot_iff _ |>.mpr fun m ↦ ?_⟩
    set d := (a + c) / 2 with hd_def
    have had : a < d := by linarith [hd_def]
    have hdc : d < c := by linarith [hd_def]
    have hcd_pos : 0 < c - d := sub_pos.mpr hdc
    set B := max 0 ((K₀ c - m) / (c - d)) + 1
    have hnot_ub : ¬ ∀ z ∈ φ '' Ioo a c, z ≤ B := fun hub ↦ hbdd ⟨B, hub⟩
    push Not at hnot_ub; rcases hnot_ub with ⟨_, ⟨x₀, hx₀, rfl⟩, hBx₀⟩
    filter_upwards [Ioo_mem_nhdsGT (lt_min had hx₀.1)] with x hx
    rw [WithBot.coe_lt_coe]
    have hxd : x < d := hx.2.trans_le (min_le_left d x₀)
    have hxc : x < c := hxd.trans hdc
    have hφx : B < φ x := hBx₀.trans_le (hanti ⟨hx.1, hxc⟩ hx₀ (hx.2.le.trans (min_le_right d x₀)))
    have h1 : K₀ c - m < B * (c - d) :=
      (div_lt_iff₀ hcd_pos).mp ((le_max_right 0 _).trans_lt (lt_add_one _))
    have h2 := mul_lt_mul'' hφx (by linarith : c - d < c - x) (by positivity) hcd_pos.le
    linarith [div_mul_cancel₀ (K₀ c - K₀ x) (sub_pos.mpr hxc).ne']

/-- Every real function concave on a nonempty open interval `(a, b)` admits a left-hand limit at
`b` in `WithBot ℝ` (either finite or `⊥`). -/
theorem exists_tendsto_nhdsLT_withBot_of_concaveOn {a b : ℝ} (hab : a < b) {K₀ : ℝ → ℝ}
    (hconc : ConcaveOn ℝ (Ioo a b) K₀) :
    ∃ y : WithBot ℝ, Tendsto (fun t ↦ (K₀ t : WithBot ℝ)) (𝓝[<] b) (𝓝 y) := by
  rcases exists_tendsto_nhdsGT_withBot_of_concaveOn (neg_lt_neg hab) (concaveOn_comp_neg hconc)
    with ⟨y, hy⟩
  exact ⟨y, (hy.comp (tendsto_neg_nhdsLT_nhdsGT b)).congr fun t ↦ by simp⟩

/-- Canonical extension of a real function `K₀ : ℝ → ℝ` on `(-1, 0) ∪ (0, 1)` to `ℝ → WithBot ℝ`
by assigning `K(-1)`, `K(0)`, and `K(1)` to the corresponding one-sided limits in `WithBot ℝ`. -/
noncomputable def extendKernel (K₀ : ℝ → ℝ) (t : ℝ) : WithBot ℝ :=
  if t = -1 then Function.rightLim (fun s ↦ (K₀ s : WithBot ℝ)) (-1)
  else if t = 0 then Function.rightLim (fun s ↦ (K₀ s : WithBot ℝ)) 0
  else if t = 1 then Function.leftLim (fun s ↦ (K₀ s : WithBot ℝ)) 1
  else (K₀ t : WithBot ℝ)

theorem extendKernel_def (K₀ : ℝ → ℝ) (t : ℝ) :
    extendKernel K₀ t =
      if t = -1 then Function.rightLim (fun s ↦ (K₀ s : WithBot ℝ)) (-1)
      else if t = 0 then Function.rightLim (fun s ↦ (K₀ s : WithBot ℝ)) 0
      else if t = 1 then Function.leftLim (fun s ↦ (K₀ s : WithBot ℝ)) 1
      else (K₀ t : WithBot ℝ) := rfl

@[simp, grind =] theorem extendKernel_neg_one (K₀ : ℝ → ℝ) :
    extendKernel K₀ (-1) = Function.rightLim (fun s ↦ (K₀ s : WithBot ℝ)) (-1) := by
  simp [extendKernel]

@[simp, grind =] theorem extendKernel_zero (K₀ : ℝ → ℝ) :
    extendKernel K₀ 0 = Function.rightLim (fun s ↦ (K₀ s : WithBot ℝ)) 0 := by
  norm_num [extendKernel]

@[simp, grind =] theorem extendKernel_one (K₀ : ℝ → ℝ) :
    extendKernel K₀ 1 = Function.leftLim (fun s ↦ (K₀ s : WithBot ℝ)) 1 := by
  norm_num [extendKernel]

/-- On `(-1, 0)`, `extendKernel K₀` agrees with the coercion of `K₀`. -/
theorem extendKernel_of_mem_Ioo_neg (K₀ : ℝ → ℝ) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 0) :
    extendKernel K₀ t = (K₀ t : WithBot ℝ) := by
  simp [extendKernel, ht.1.ne', ht.2.ne, show t ≠ 1 by linarith [ht.2]]

/-- On `(0, 1)`, `extendKernel K₀` agrees with the coercion of `K₀`. -/
theorem extendKernel_of_mem_Ioo_pos (K₀ : ℝ → ℝ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    extendKernel K₀ t = (K₀ t : WithBot ℝ) := by
  simp [extendKernel, show t ≠ -1 by linarith [ht.1], ht.1.ne', ht.2.ne]

/-- If `K₀ : ℝ → ℝ` is concave on `(-1, 0)` and `(0, 1)` with matching one-sided limits at `0`
in `WithBot ℝ`, then `extendKernel K₀` is a kernel function. -/
theorem isKernelFunction_extendKernel {K₀ : ℝ → ℝ}
    (hneg : ConcaveOn ℝ (Ioo (-1 : ℝ) 0) K₀) (hpos : ConcaveOn ℝ (Ioo (0 : ℝ) 1) K₀)
    (hzero : Function.leftLim (fun s ↦ (K₀ s : WithBot ℝ)) 0 =
      Function.rightLim (fun s ↦ (K₀ s : WithBot ℝ)) 0) :
    IsKernelFunction (extendKernel K₀) :=
  have h1 : (-1 : ℝ) < 0 := by norm_num
  have h2 : (0 : ℝ) < 1 := by norm_num
  ⟨fun _ ht ↦ extendKernel_of_mem_Ioo_neg K₀ ht ▸ WithBot.coe_ne_bot,
    fun _ ht ↦ extendKernel_of_mem_Ioo_pos K₀ ht ▸ WithBot.coe_ne_bot,
    hneg.congr fun _ ht ↦ by rw [extendKernel_of_mem_Ioo_neg K₀ ht, realVal_coe],
    hpos.congr fun _ ht ↦ by rw [extendKernel_of_mem_Ioo_pos K₀ ht, realVal_coe],
    (extendKernel_zero K₀ ▸ hzero ▸ tendsto_leftLim_of_tendsto
      (exists_tendsto_nhdsLT_withBot_of_concaveOn h1 hneg)).congr' (by
      filter_upwards [Ioo_mem_nhdsLT h1] with _ ht using (extendKernel_of_mem_Ioo_neg K₀ ht).symm),
    (extendKernel_zero K₀ ▸ tendsto_rightLim_of_tendsto
      (exists_tendsto_nhdsGT_withBot_of_concaveOn h2 hpos)).congr' (by
      filter_upwards [Ioo_mem_nhdsGT h2] with _ ht using (extendKernel_of_mem_Ioo_pos K₀ ht).symm),
    (extendKernel_neg_one K₀ ▸ tendsto_rightLim_of_tendsto
      (exists_tendsto_nhdsGT_withBot_of_concaveOn h1 hneg)).congr' (by
      filter_upwards [Ioo_mem_nhdsGT h1] with _ ht using (extendKernel_of_mem_Ioo_neg K₀ ht).symm),
    (extendKernel_one K₀ ▸ tendsto_leftLim_of_tendsto
      (exists_tendsto_nhdsLT_withBot_of_concaveOn h2 hpos)).congr' (by
      filter_upwards [Ioo_mem_nhdsLT h2] with _ ht using (extendKernel_of_mem_Ioo_pos K₀ ht).symm)⟩

/-- Every kernel function `K` is continuous on `[-1, 1]` in the `WithBot ℝ` order topology. -/
theorem IsKernelFunction.continuousOn_Icc {K : ℝ → WithBot ℝ} (hK : IsKernelFunction K) :
    ContinuousOn K (Icc (-1 : ℝ) 1) := by
  have hneg : ContinuousOn K (Ioo (-1 : ℝ) 0) :=
    (WithBot.continuous_coe.comp_continuousOn (hK.concaveOn_neg.continuousOn isOpen_Ioo)).congr
      fun t ht ↦ (coe_realVal_of_ne_bot (hK.ne_bot_on_neg t ht)).symm
  have hpos : ContinuousOn K (Ioo (0 : ℝ) 1) :=
    (WithBot.continuous_coe.comp_continuousOn (hK.concaveOn_pos.continuousOn isOpen_Ioo)).congr
      fun t ht ↦ (coe_realVal_of_ne_bot (hK.ne_bot_on_pos t ht)).symm
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | ht_gt
  · exact (continuousWithinAt_insert_self.mpr hK.tendsto_neg_one).mono
      fun _ hx ↦ (eq_or_lt_of_le hx.1).imp Eq.symm id
  · rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
    · exact (continuousWithinAt_insert_self.mpr hK.tendsto_one).mono fun _ hx ↦ hx.2.lt_or_eq.symm
    · rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
      · exact (hneg.continuousAt (isOpen_Ioo.mem_nhds ⟨ht_gt, ht_neg⟩)).continuousWithinAt
      · exact (continuousAt_iff_continuous_left'_right'.mpr
          ⟨hK.tendsto_zero_left, hK.tendsto_zero_right⟩).continuousWithinAt
      · exact (hpos.continuousAt (isOpen_Ioo.mem_nhds ⟨ht_pos, ht_lt⟩)).continuousWithinAt

/-- Every kernel function is upper semicontinuous on `[-1, 1]`. -/
theorem IsKernelFunction.upperSemicontinuousOn_Icc {K : ℝ → WithBot ℝ} (hK : IsKernelFunction K) :
    UpperSemicontinuousOn K (Icc (-1 : ℝ) 1) := hK.continuousOn_Icc.upperSemicontinuousOn

/-- Every kernel function is bounded above on `[-1, 1]` by a finite real constant. -/
theorem IsKernelFunction.exists_upper_bound {K : ℝ → WithBot ℝ} (hK : IsKernelFunction K) :
    ∃ M : ℝ, ∀ t ∈ Icc (-1 : ℝ) 1, K t ≤ (M : WithBot ℝ) := by
  rcases hK.upperSemicontinuousOn_Icc.exists_isMaxOn ⟨0, by norm_num⟩ isCompact_Icc
    with ⟨t₀, _, ht₀⟩
  exact ⟨realVal (K t₀), fun t ht ↦ (ht₀ ht).trans (le_coe_realVal (K t₀))⟩

private lemma concaveOn_Icc_of_concaveOn_Ioo_of_continuousOn {u v : ℝ} {f : ℝ → ℝ}
    (hconc : ConcaveOn ℝ (Ioo u v) f) (hcont : ContinuousOn f (Icc u v)) :
    ConcaveOn ℝ (Icc u v) f := by
  refine ⟨convex_Icc u v, fun x hx y hy a b ha hb hab ↦ ?_⟩
  rcases le_or_gt v u with hvu | huv
  · have hxu : x = u := le_antisymm (hx.2.trans hvu) hx.1
    have hyu : y = u := le_antisymm (hy.2.trans hvu) hy.1
    subst hxu hyu; rw [Convex.combo_self hab, Convex.combo_self hab]
  · set m := (u + v) / 2 with hm_def
    have hmu : u < m := by linarith [hm_def]
    have hmv : m < v := by linarith [hm_def]
    have hmem_Ioo : ∀ {w : ℝ}, w ∈ Icc u v → ∀ s ∈ Ioo (0 : ℝ) 1,
        (1 - s) * w + s * m ∈ Ioo u v := fun hw _ hs ↦
      ⟨by nlinarith [hw.1, hs.1, hs.2], by nlinarith [hw.2, hs.1, hs.2]⟩
    have hlim : ∀ {w : ℝ} (_ : w ∈ Icc u v),
        Tendsto (fun s : ℝ ↦ f ((1 - s) * w + s * m)) (𝓝[>] 0) (𝓝 (f w)) := fun {w} hw ↦ by
      have hg_cont : Continuous (fun s : ℝ ↦ (1 - s) * w + s * m) := by fun_prop
      refine (hcont w hw).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_)
      · simpa using (hg_cont.tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs using
          Ioo_subset_Icc_self (hmem_Ioo hw s hs)
    refine le_of_tendsto_of_tendsto (((hlim hx).const_smul a).add ((hlim hy).const_smul b))
      (hlim (convex_Icc u v hx hy ha hb hab)) ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
    have hcomb : a • ((1 - s) * x + s * m) + b • ((1 - s) * y + s * m) =
        (1 - s) * (a • x + b • y) + s * m := by
      simp only [smul_eq_mul]; linear_combination s * m * hab
    exact hcomb ▸ hconc.2 (hmem_Ioo hx s hs) (hmem_Ioo hy s hs) ha hb hab

private lemma strictConcaveOn_Icc_lt_aux {u v x y a b : ℝ} {f : ℝ → ℝ}
    (hstrict : StrictConcaveOn ℝ (Ioo u v) f) (hconc : ConcaveOn ℝ (Icc u v) f)
    (hx : x ∈ Icc u v) (hy : y ∈ Icc u v) (hlt : x < y)
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    a • f x + b • f y < f (a • x + b • y) := by
  set x' := (1 - b / 2) • x + (b / 2) • y with hx'_def
  set y' := (a / 2) • x + (1 - a / 2) • y with hy'_def
  have hx'_mem : x' ∈ Ioo u v := by
    rw [hx'_def]; simp only [smul_eq_mul]; constructor <;> nlinarith [hx.1, hy.1, hx.2, hy.2]
  have hy'_mem : y' ∈ Ioo u v := by
    rw [hy'_def]; simp only [smul_eq_mul]; constructor <;> nlinarith [hx.1, hy.1, hx.2, hy.2]
  have hxy' : x' ≠ y' := fun heq ↦ by
    have hdiff : y' - x' = (y - x) / 2 := by
      rw [hx'_def, hy'_def]; simp only [smul_eq_mul]; linear_combination (-(y - x) / 2) * hab
    linarith
  have h1 : (1 - b / 2) • f x + (b / 2) • f y ≤ f x' :=
    hconc.2 hx hy (show 0 ≤ 1 - b / 2 by linarith) (show 0 ≤ b / 2 by linarith) (by ring)
  have h2 : (a / 2) • f x + (1 - a / 2) • f y ≤ f y' :=
    hconc.2 hx hy (show 0 ≤ a / 2 by linarith) (show 0 ≤ 1 - a / 2 by linarith) (by ring)
  have h3 := hstrict.2 hx'_mem hy'_mem hxy' ha hb hab
  have hcomb_pt : a • x' + b • y' = a • x + b • y := by
    rw [hx'_def, hy'_def]; simp only [smul_eq_mul]; ring
  rw [← hcomb_pt]; simp only [smul_eq_mul] at h1 h2 h3 ⊢; nlinarith

private lemma strictConcaveOn_Icc_of_strictConcaveOn_Ioo_of_concaveOn_Icc {u v : ℝ} {f : ℝ → ℝ}
    (hstrict : StrictConcaveOn ℝ (Ioo u v) f) (hconc : ConcaveOn ℝ (Icc u v) f) :
    StrictConcaveOn ℝ (Icc u v) f := by
  refine ⟨convex_Icc u v, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · exact strictConcaveOn_Icc_lt_aux hstrict hconc hx hy hlt ha hb hab
  · have h := strictConcaveOn_Icc_lt_aux hstrict hconc hy hx hgt hb ha (add_comm a b ▸ hab)
    rwa [add_comm (b • f y) (a • f x), add_comm (b • y) (a • x)] at h

/-- If `[u, v] ⊆ [-1, 0]` and `K` is finite at `u` and `v`, then `realVal ∘ K` is concave on
`[u, v]`. -/
theorem IsKernelFunction.concaveOn_Icc_of_subset_Icc_neg {K : ℝ → WithBot ℝ}
    (hK : IsKernelFunction K) {u v : ℝ} (hsub : Icc u v ⊆ Icc (-1 : ℝ) 0)
    (hu : K u ≠ ⊥) (hv : K v ≠ ⊥) :
    ConcaveOn ℝ (Icc u v) (fun t ↦ realVal (K t)) := by
  have hIoo : Ioo u v ⊆ Ioo (-1 : ℝ) 0 := fun t ht ↦
    ⟨(hsub ⟨le_rfl, (ht.1.trans ht.2).le⟩).1.trans_lt ht.1,
      ht.2.trans_le (hsub ⟨(ht.1.trans ht.2).le, le_rfl⟩).2⟩
  have hne : ∀ t ∈ Icc u v, K t ≠ ⊥ := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | htu
    · exact hu
    · rcases eq_or_lt_of_le ht.2 with rfl | htv
      · exact hv
      · exact hK.ne_bot_on_neg t (hIoo ⟨htu, htv⟩)
  exact concaveOn_Icc_of_concaveOn_Ioo_of_continuousOn
    (hK.concaveOn_neg.subset hIoo (convex_Ioo u v)) fun t ht ↦
      (WithBot.tendsto_unbotD 0 (hne t ht)).comp
        (hK.continuousOn_Icc.mono (hsub.trans (Icc_subset_Icc_right (by norm_num))) t ht)

/-- If `[u, v] ⊆ [0, 1]` and `K` is finite at `u` and `v`, then `realVal ∘ K` is concave on
`[u, v]`. -/
theorem IsKernelFunction.concaveOn_Icc_of_subset_Icc_pos {K : ℝ → WithBot ℝ}
    (hK : IsKernelFunction K) {u v : ℝ} (hsub : Icc u v ⊆ Icc (0 : ℝ) 1)
    (hu : K u ≠ ⊥) (hv : K v ≠ ⊥) :
    ConcaveOn ℝ (Icc u v) (fun t ↦ realVal (K t)) := by
  have hsub_neg : Icc (-v) (-u) ⊆ Icc (-1 : ℝ) 0 := fun t ht ↦ by
    have hmem : -t ∈ Icc (0 : ℝ) 1 := hsub ⟨by linarith [ht.2], by linarith [ht.1]⟩
    exact ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
  have hc := hK.comp_neg.concaveOn_Icc_of_subset_Icc_neg hsub_neg
    (by simpa using hv) (by simpa using hu)
  refine ⟨convex_Icc u v, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simpa only [smul_eq_mul, mul_neg, ← neg_add, neg_neg] using
    hc.2 (show -x ∈ Icc (-v) (-u) from ⟨by linarith [hx.2], by linarith [hx.1]⟩)
      (show -y ∈ Icc (-v) (-u) from ⟨by linarith [hy.2], by linarith [hy.1]⟩) ha hb hab

/-- A kernel function is *strictly concave* if `realVal ∘ K` is strictly concave on both `(-1, 0)`
and `(0, 1)`. -/
structure IsStrictlyConcaveKernel (K : ℝ → WithBot ℝ) : Prop extends IsKernelFunction K where
  /-- Strict concavity of `realVal ∘ K` on `(-1, 0)`. -/
  strictConcaveOn_neg : StrictConcaveOn ℝ (Ioo (-1 : ℝ) 0) (fun t ↦ realVal (K t))
  /-- Strict concavity of `realVal ∘ K` on `(0, 1)`. -/
  strictConcaveOn_pos : StrictConcaveOn ℝ (Ioo (0 : ℝ) 1) (fun t ↦ realVal (K t))

theorem isStrictlyConcaveKernel_iff {K : ℝ → WithBot ℝ} :
    IsStrictlyConcaveKernel K ↔ IsKernelFunction K ∧
      StrictConcaveOn ℝ (Ioo (-1 : ℝ) 0) (fun t ↦ realVal (K t)) ∧
      StrictConcaveOn ℝ (Ioo (0 : ℝ) 1) (fun t ↦ realVal (K t)) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Reflection `t ↦ K (-t)` preserves `IsStrictlyConcaveKernel`. -/
theorem IsStrictlyConcaveKernel.comp_neg {K : ℝ → WithBot ℝ} (hK : IsStrictlyConcaveKernel K) :
    IsStrictlyConcaveKernel (fun t ↦ K (-t)) :=
  ⟨hK.toIsKernelFunction.comp_neg,
    by simpa only [neg_zero] using strictConcaveOn_comp_neg hK.strictConcaveOn_pos,
    by simpa only [neg_neg, neg_zero] using strictConcaveOn_comp_neg hK.strictConcaveOn_neg⟩

/-- If `[u, v] ⊆ [-1, 0]` and `K` is a strictly concave kernel finite at `u` and `v`, then
`realVal ∘ K` is strictly concave on `[u, v]`. -/
theorem IsStrictlyConcaveKernel.strictConcaveOn_Icc_of_subset_Icc_neg {K : ℝ → WithBot ℝ}
    (hK : IsStrictlyConcaveKernel K) {u v : ℝ} (hsub : Icc u v ⊆ Icc (-1 : ℝ) 0)
    (hu : K u ≠ ⊥) (hv : K v ≠ ⊥) : StrictConcaveOn ℝ (Icc u v) (fun t ↦ realVal (K t)) :=
  strictConcaveOn_Icc_of_strictConcaveOn_Ioo_of_concaveOn_Icc
    (hK.strictConcaveOn_neg.subset (fun _ ht ↦
      ⟨(hsub ⟨le_rfl, (ht.1.trans ht.2).le⟩).1.trans_lt ht.1,
        ht.2.trans_le (hsub ⟨(ht.1.trans ht.2).le, le_rfl⟩).2⟩) (convex_Ioo u v))
    (hK.toIsKernelFunction.concaveOn_Icc_of_subset_Icc_neg hsub hu hv)

/-- If `[u, v] ⊆ [0, 1]` and `K` is a strictly concave kernel finite at `u` and `v`, then
`realVal ∘ K` is strictly concave on `[u, v]`. -/
theorem IsStrictlyConcaveKernel.strictConcaveOn_Icc_of_subset_Icc_pos {K : ℝ → WithBot ℝ}
    (hK : IsStrictlyConcaveKernel K) {u v : ℝ} (hsub : Icc u v ⊆ Icc (0 : ℝ) 1)
    (hu : K u ≠ ⊥) (hv : K v ≠ ⊥) : StrictConcaveOn ℝ (Icc u v) (fun t ↦ realVal (K t)) :=
  strictConcaveOn_Icc_of_strictConcaveOn_Ioo_of_concaveOn_Icc
    (hK.strictConcaveOn_pos.subset (fun _ ht ↦
      ⟨(hsub ⟨le_rfl, (ht.1.trans ht.2).le⟩).1.trans_lt ht.1,
        ht.2.trans_le (hsub ⟨(ht.1.trans ht.2).le, le_rfl⟩).2⟩) (convex_Ioo u v))
    (hK.toIsKernelFunction.concaveOn_Icc_of_subset_Icc_pos hsub hu hv)

/-- A kernel function is *monotone* if it is antitone on `(-1, 0)` and monotone on `(0, 1)`. -/
structure IsMonotoneKernel (K : ℝ → WithBot ℝ) : Prop extends IsKernelFunction K where
  /-- `K` is monotone decreasing on `(-1, 0)`. -/
  antitoneOn_neg : AntitoneOn K (Ioo (-1 : ℝ) 0)
  /-- `K` is monotone increasing on `(0, 1)`. -/
  monotoneOn_pos : MonotoneOn K (Ioo (0 : ℝ) 1)

theorem isMonotoneKernel_iff {K : ℝ → WithBot ℝ} :
    IsMonotoneKernel K ↔
      IsKernelFunction K ∧ AntitoneOn K (Ioo (-1 : ℝ) 0) ∧ MonotoneOn K (Ioo (0 : ℝ) 1) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Reflection `t ↦ K (-t)` preserves `IsMonotoneKernel`. -/
theorem IsMonotoneKernel.comp_neg {K : ℝ → WithBot ℝ} (hM : IsMonotoneKernel K) :
    IsMonotoneKernel (fun t ↦ K (-t)) :=
  ⟨hM.toIsKernelFunction.comp_neg,
    fun _ hx _ hy hxy ↦ hM.monotoneOn_pos ⟨by linarith [hy.2], by linarith [hy.1]⟩
      ⟨by linarith [hx.2], by linarith [hx.1]⟩ (neg_le_neg hxy),
    fun _ hx _ hy hxy ↦ hM.antitoneOn_neg ⟨by linarith [hy.2], by linarith [hy.1]⟩
      ⟨by linarith [hx.2], by linarith [hx.1]⟩ (neg_le_neg hxy)⟩

/-- For a monotone kernel `K`, the left endpoint value `K (-1)` is finite (`≠ ⊥`). -/
theorem IsMonotoneKernel.neg_one_ne_bot {K : ℝ → WithBot ℝ} (hK : IsMonotoneKernel K) :
    K (-1) ≠ ⊥ := by
  have hmem : (-1 / 2 : ℝ) ∈ Ioo (-1 : ℝ) 0 := by norm_num
  refine ne_bot_of_le_ne_bot (hK.ne_bot_on_neg (-1 / 2) hmem) (ge_of_tendsto hK.tendsto_neg_one ?_)
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (-1 : ℝ) < -1 / 2)] with t ht using
    hK.antitoneOn_neg ⟨ht.1, by linarith [ht.2]⟩ hmem ht.2.le

/-- For a monotone kernel `K`, the right endpoint value `K 1` is finite (`≠ ⊥`). -/
theorem IsMonotoneKernel.one_ne_bot {K : ℝ → WithBot ℝ} (hK : IsMonotoneKernel K) :
    K 1 ≠ ⊥ := by simpa using hK.comp_neg.neg_one_ne_bot

/-- A monotone kernel is antitone on the full closed negative subinterval `[-1, 0]`. -/
theorem IsMonotoneKernel.antitoneOn_Icc_neg {K : ℝ → WithBot ℝ} (hK : IsMonotoneKernel K) :
    AntitoneOn K (Icc (-1 : ℝ) 0) := by
  have hcont := hK.continuousOn_Icc
  have hsub1 : Ioo (-1 : ℝ) 0 ⊆ Icc (-1 : ℝ) 1 :=
    Ioo_subset_Icc_self.trans (Icc_subset_Icc_right (by norm_num))
  have h1 : AntitoneOn K (Ico (-1 : ℝ) 0) := by
    rw [← insert_left_Ioo (by norm_num)]
    have hcl : ClusterPt (-1 : ℝ) (𝓟 (Ioo (-1 : ℝ) 0)) :=
      mem_closure_iff_clusterPt.mp (by rw [closure_Ioo (by norm_num : (-1 : ℝ) ≠ 0)]; norm_num)
    exact MonotoneOn.insert_of_continuousWithinAt (β := (WithBot ℝ)ᵒᵈ) hK.antitoneOn_neg hcl
      ((hcont (-1) (by norm_num)).mono hsub1)
  rw [← insert_right_Ico (by norm_num)]
  have hcl : ClusterPt (0 : ℝ) (𝓟 (Ico (-1 : ℝ) 0)) :=
    mem_closure_iff_clusterPt.mp (by rw [closure_Ico (by norm_num : (-1 : ℝ) ≠ 0)]; norm_num)
  exact MonotoneOn.insert_of_continuousWithinAt (β := (WithBot ℝ)ᵒᵈ) h1 hcl
    ((hcont 0 (by norm_num)).mono (Ico_subset_Icc_self.trans (Icc_subset_Icc_right (by norm_num))))

/-- A monotone kernel is monotone increasing on the full closed positive subinterval `[0, 1]`. -/
theorem IsMonotoneKernel.monotoneOn_Icc_pos {K : ℝ → WithBot ℝ} (hK : IsMonotoneKernel K) :
    MonotoneOn K (Icc (0 : ℝ) 1) := fun _ hx _ hy hxy ↦ by
  simpa only [neg_neg] using hK.comp_neg.antitoneOn_Icc_neg
    ⟨by linarith [hy.2], by linarith [hy.1]⟩ ⟨by linarith [hx.2], by linarith [hx.1]⟩
    (neg_le_neg hxy)

/-- A kernel function is *strictly monotone* if it is strictly decreasing on `[-1, 0)` and
strictly increasing on `(0, 1]`. -/
structure IsStrictlyMonotoneKernel (K : ℝ → WithBot ℝ) : Prop extends IsKernelFunction K where
  /-- `K` is strictly decreasing on `[-1, 0)`. -/
  strictAntiOn_neg : StrictAntiOn K (Ico (-1 : ℝ) 0)
  /-- `K` is strictly increasing on `(0, 1]`. -/
  strictMonoOn_pos : StrictMonoOn K (Ioc (0 : ℝ) 1)

theorem isStrictlyMonotoneKernel_iff {K : ℝ → WithBot ℝ} :
    IsStrictlyMonotoneKernel K ↔
      IsKernelFunction K ∧ StrictAntiOn K (Ico (-1 : ℝ) 0) ∧ StrictMonoOn K (Ioc (0 : ℝ) 1) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Reflection `t ↦ K (-t)` preserves `IsStrictlyMonotoneKernel`. -/
theorem IsStrictlyMonotoneKernel.comp_neg {K : ℝ → WithBot ℝ} (hK : IsStrictlyMonotoneKernel K) :
    IsStrictlyMonotoneKernel (fun t ↦ K (-t)) :=
  ⟨hK.toIsKernelFunction.comp_neg,
    fun _ hx _ hy hxy ↦ hK.strictMonoOn_pos ⟨by linarith [hy.2], by linarith [hy.1]⟩
      ⟨by linarith [hx.2], by linarith [hx.1]⟩ (neg_lt_neg hxy),
    fun _ hx _ hy hxy ↦ hK.strictAntiOn_neg ⟨by linarith [hy.2], by linarith [hy.1]⟩
      ⟨by linarith [hx.2], by linarith [hx.1]⟩ (neg_lt_neg hxy)⟩

/-- Every strictly monotone kernel is a monotone kernel. -/
theorem IsStrictlyMonotoneKernel.isMonotoneKernel {K : ℝ → WithBot ℝ}
    (hK : IsStrictlyMonotoneKernel K) : IsMonotoneKernel K :=
  ⟨hK.toIsKernelFunction, (hK.strictAntiOn_neg.mono Ioo_subset_Ico_self).antitoneOn,
    (hK.strictMonoOn_pos.mono Ioo_subset_Ioc_self).monotoneOn⟩

/-- A strictly monotone kernel is strictly decreasing on all of `[-1, 0]`. -/
theorem IsStrictlyMonotoneKernel.strictAntiOn_Icc_neg {K : ℝ → WithBot ℝ}
    (hK : IsStrictlyMonotoneKernel K) : StrictAntiOn K (Icc (-1 : ℝ) 0) := fun x hx y hy hxy ↦ by
  rcases eq_or_lt_of_le hy.2 with rfl | hy0
  · set z := x / 2 with hz_def
    have hz_mem : z ∈ Ico (-1 : ℝ) 0 := ⟨by linarith [hx.1, hz_def], by linarith [hz_def]⟩
    exact (hK.isMonotoneKernel.antitoneOn_Icc_neg ⟨hz_mem.1, hz_mem.2.le⟩ ⟨by norm_num, le_rfl⟩
      hz_mem.2.le).trans_lt (hK.strictAntiOn_neg ⟨hx.1, hxy⟩ hz_mem (by linarith [hz_def]))
  · exact hK.strictAntiOn_neg ⟨hx.1, hxy.trans hy0⟩ ⟨hy.1, hy0⟩ hxy

/-- A strictly monotone kernel is strictly increasing on all of `[0, 1]`. -/
theorem IsStrictlyMonotoneKernel.strictMonoOn_Icc_pos {K : ℝ → WithBot ℝ}
    (hK : IsStrictlyMonotoneKernel K) : StrictMonoOn K (Icc (0 : ℝ) 1) := fun _ hx _ hy hxy ↦ by
  simpa only [neg_neg] using hK.comp_neg.strictAntiOn_Icc_neg
    ⟨by linarith [hy.2], by linarith [hy.1]⟩ ⟨by linarith [hx.2], by linarith [hx.1]⟩
    (neg_lt_neg hxy)

private lemma strictAntiOn_neg_of_strictConcave_monotone {K : ℝ → WithBot ℝ}
    (hK : IsStrictlyConcaveKernel K) (hM : IsMonotoneKernel K) :
    StrictAntiOn K (Ico (-1 : ℝ) 0) := fun x hx y hy hxy ↦ by
  have hx_ne : K x ≠ ⊥ := (eq_or_lt_of_le hx.1).elim (fun h ↦ h ▸ hM.neg_one_ne_bot)
    (fun hgt ↦ hK.ne_bot_on_neg x ⟨hgt, hx.2⟩)
  have hy_ne : K y ≠ ⊥ := hK.ne_bot_on_neg y ⟨hx.1.trans_lt hxy, hy.2⟩
  have hsc := hK.strictConcaveOn_Icc_of_subset_Icc_neg
    (fun _ ht ↦ ⟨hx.1.trans ht.1, ht.2.trans hy.2.le⟩) hx_ne hy_ne
  set m := (x + y) / 2 with hm_def
  have hm_mem : m ∈ Ioo (-1 : ℝ) 0 := ⟨by linarith [hx.1, hm_def], by linarith [hy.2, hm_def]⟩
  have hm_ne : K m ≠ ⊥ := hK.ne_bot_on_neg m hm_mem
  have hmid : (1 / 2 : ℝ) * realVal (K x) + (1 / 2 : ℝ) * realVal (K y) < realVal (K m) := by
    have h := hsc.2 ⟨le_rfl, hxy.le⟩ ⟨hxy.le, le_rfl⟩ hxy.ne
      (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
    have hm_eq : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y = m := by
      rw [hm_def]; simp only [smul_eq_mul]; ring
    rw [hm_eq] at h; simpa only [smul_eq_mul] using h
  have hm_le_x : realVal (K m) ≤ realVal (K x) := by
    have hKm := hM.antitoneOn_Icc_neg ⟨hx.1, hx.2.le⟩ ⟨hm_mem.1.le, hm_mem.2.le⟩
      (by linarith [hm_def])
    rwa [← coe_realVal_of_ne_bot hm_ne, ← coe_realVal_of_ne_bot hx_ne, WithBot.coe_le_coe] at hKm
  rw [← coe_realVal_of_ne_bot hy_ne, ← coe_realVal_of_ne_bot hx_ne, WithBot.coe_lt_coe]; linarith

/-- Every strictly concave monotone kernel is strictly monotone. -/
theorem IsStrictlyConcaveKernel.isStrictlyMonotoneKernel {K : ℝ → WithBot ℝ}
    (hK : IsStrictlyConcaveKernel K) (hM : IsMonotoneKernel K) : IsStrictlyMonotoneKernel K :=
  ⟨hK.toIsKernelFunction, strictAntiOn_neg_of_strictConcave_monotone hK hM, fun _ hx _ hy hxy ↦ by
    simpa only [neg_neg] using strictAntiOn_neg_of_strictConcave_monotone hK.comp_neg hM.comp_neg
      ⟨by linarith [hy.2], by linarith [hy.1]⟩ ⟨by linarith [hx.2], by linarith [hx.1]⟩
      (neg_lt_neg hxy)⟩

/-- A kernel function is *singular* if `K 0 = ⊥` (`-\infty`). -/
structure IsSingularKernel (K : ℝ → WithBot ℝ) : Prop extends IsKernelFunction K where
  /-- Singularity at `0`: `K 0 = ⊥`. -/
  zero_eq_bot : K 0 = ⊥

theorem isSingularKernel_iff {K : ℝ → WithBot ℝ} :
    IsSingularKernel K ↔ IsKernelFunction K ∧ K 0 = ⊥ :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- Reflection `t ↦ K (-t)` preserves `IsSingularKernel`. -/
theorem IsSingularKernel.comp_neg {K : ℝ → WithBot ℝ} (hK : IsSingularKernel K) :
    IsSingularKernel (fun t ↦ K (-t)) :=
  ⟨hK.toIsKernelFunction.comp_neg, by simpa only [neg_zero] using hK.zero_eq_bot⟩

/-- On `(-1, 1)`, a singular kernel attains `⊥` if and only if `t = 0`. -/
theorem IsSingularKernel.eq_bot_iff_of_mem_Ioo {K : ℝ → WithBot ℝ} (hK : IsSingularKernel K)
    {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) : K t = ⊥ ↔ t = 0 := by
  refine ⟨fun hbot ↦ ?_, fun h ↦ h ▸ hK.zero_eq_bot⟩
  rcases lt_trichotomy t 0 with hneg | rfl | hpos
  · exact absurd hbot (hK.ne_bot_on_neg t ⟨ht.1, hneg⟩)
  · rfl
  · exact absurd hbot (hK.ne_bot_on_pos t ⟨hpos, ht.2⟩)

/-- On `[-1, 1]`, a singular monotone kernel attains `⊥` if and only if `t = 0`. -/
theorem IsSingularKernel.eq_bot_iff_of_mem_Icc {K : ℝ → WithBot ℝ} (hK : IsSingularKernel K)
    (hM : IsMonotoneKernel K) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) : K t = ⊥ ↔ t = 0 := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht_gt
  · exact ⟨fun h ↦ absurd h hM.neg_one_ne_bot, fun h ↦ by norm_num at h⟩
  · rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
    · exact ⟨fun h ↦ absurd h hM.one_ne_bot, fun h ↦ by norm_num at h⟩
    · exact hK.eq_bot_iff_of_mem_Ioo ⟨ht_gt, ht_lt⟩

/-! ### Concrete kernel families -/

private lemma isKernelFunction_of_even {K : ℝ → WithBot ℝ} (heven : ∀ t, K (-t) = K t)
    (hne_pos : ∀ t ∈ Ioo (0 : ℝ) 1, K t ≠ ⊥)
    (hconc_pos : ConcaveOn ℝ (Ioo (0 : ℝ) 1) (fun t ↦ realVal (K t)))
    (hzero_right : Tendsto K (𝓝[>] 0) (𝓝 (K 0))) (hone : Tendsto K (𝓝[<] 1) (𝓝 (K 1))) :
    IsKernelFunction K where
  ne_bot_on_neg t ht := heven t ▸ hne_pos (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  ne_bot_on_pos := hne_pos
  concaveOn_neg := ((concaveOn_comp_neg hconc_pos).subset (by simp) (convex_Ioo (-1 : ℝ) 0)).congr
    fun _ _ ↦ by dsimp only; rw [heven]
  concaveOn_pos := hconc_pos
  tendsto_zero_left := (hzero_right.comp
    (by simpa only [neg_zero] using tendsto_neg_nhdsLT_nhdsGT 0)).congr heven
  tendsto_zero_right := hzero_right
  tendsto_neg_one := heven 1 ▸ (hone.comp
    (by simpa only [neg_neg] using tendsto_neg_nhdsGT_nhdsLT (-1))).congr heven
  tendsto_one := hone

private lemma isMonotoneKernel_of_even {K : ℝ → WithBot ℝ} (hK : IsKernelFunction K)
    (heven : ∀ t, K (-t) = K t) (hpos : MonotoneOn K (Ioo (0 : ℝ) 1)) : IsMonotoneKernel K :=
  ⟨hK, fun x hx y hy hxy ↦ heven y ▸ heven x ▸ hpos ⟨by linarith [hy.2], by linarith [hy.1]⟩
    ⟨by linarith [hx.2], by linarith [hx.1]⟩ (neg_le_neg hxy), hpos⟩

private lemma tendsto_log_nhdsGT_zero : Tendsto Real.log (𝓝[>] 0) atBot :=
  Real.tendsto_log_nhdsNE_zero.mono_left (nhdsWithin_mono 0 fun _ (ht : 0 < _) ↦ ht.ne')

/-- The classical logarithmic kernel `logKernel t = log |t|` for `t ≠ 0`, and `⊥` at `0`. -/
noncomputable def logKernel (t : ℝ) : WithBot ℝ :=
  if t = 0 then ⊥ else (Real.log |t| : WithBot ℝ)

theorem logKernel_def (t : ℝ) :
    logKernel t = if t = 0 then ⊥ else (Real.log |t| : WithBot ℝ) := rfl

@[simp, grind =] theorem logKernel_zero : logKernel 0 = ⊥ := by simp [logKernel]

/-- Away from `0`, `logKernel t` equals `(Real.log |t| : WithBot ℝ)`. -/
theorem logKernel_of_ne_zero {t : ℝ} (ht : t ≠ 0) :
    logKernel t = (Real.log |t| : WithBot ℝ) := by simp [logKernel, ht]

@[simp] theorem logKernel_neg (t : ℝ) : logKernel (-t) = logKernel t := by
  simp [logKernel, neg_eq_zero]

@[simp] theorem logKernel_one : logKernel 1 = 0 := by simp [logKernel]
/-- Evaluation of `logKernel` at $-1$ equals $0$. -/
theorem logKernel_neg_one : logKernel (-1) = 0 := by simp

/-- `logKernel` is a kernel function. -/
theorem isKernelFunction_logKernel : IsKernelFunction logKernel := by
  refine isKernelFunction_of_even logKernel_neg (fun t ht ↦ by simp [logKernel, ht.1.ne']) ?_ ?_ ?_
  · exact (strictConcaveOn_log_Ioi.concaveOn.subset (fun _ (ht : _ ∈ Ioo (0 : ℝ) 1) ↦ ht.1)
      (convex_Ioo (0 : ℝ) 1)).congr fun t ht ↦ by
      rw [logKernel_of_ne_zero ht.1.ne', realVal_coe, Real.log_abs]
  · rw [logKernel_zero, WithBot.tendsto_nhds_bot_iff]; intro m
    filter_upwards [self_mem_nhdsWithin, tendsto_log_nhdsGT_zero.eventually (eventually_lt_atBot m)]
      with t ht htm
    rwa [logKernel_of_ne_zero (mem_Ioi.mp ht).ne', Real.log_abs, WithBot.coe_lt_coe]
  · rw [logKernel_one, ← (by simp : (Real.log |1| : WithBot ℝ) = 0)]
    have hcont : ContinuousAt (fun t : ℝ ↦ (Real.log |t| : WithBot ℝ)) 1 :=
      WithBot.continuous_coe.continuousAt.comp
        ((Real.continuousAt_log (by norm_num)).comp continuous_abs.continuousAt)
    refine hcont.continuousWithinAt.tendsto.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with t ht using
      (logKernel_of_ne_zero ht.1.ne').symm

/-- `logKernel` is strictly concave on `(-1, 0)` and `(0, 1)`. -/
theorem isStrictlyConcaveKernel_logKernel : IsStrictlyConcaveKernel logKernel := by
  have hpos : StrictConcaveOn ℝ (Ioo (0 : ℝ) 1) (fun t ↦ realVal (logKernel t)) :=
    (strictConcaveOn_log_Ioi.subset (fun _ (ht : _ ∈ Ioo (0 : ℝ) 1) ↦ ht.1)
      (convex_Ioo (0 : ℝ) 1)).congr fun t ht ↦ by
      rw [logKernel_of_ne_zero ht.1.ne', realVal_coe, Real.log_abs]
  exact ⟨isKernelFunction_logKernel, ((strictConcaveOn_comp_neg hpos).subset (by simp)
    (convex_Ioo (-1 : ℝ) 0)).congr (fun _ _ ↦ by dsimp only; rw [logKernel_neg]), hpos⟩

/-- `logKernel` is monotone decreasing on `(-1, 0)` and monotone increasing on `(0, 1)`. -/
theorem isMonotoneKernel_logKernel : IsMonotoneKernel logKernel :=
  isMonotoneKernel_of_even isKernelFunction_logKernel logKernel_neg fun x hx y hy hxy ↦ by
    rw [logKernel_of_ne_zero hx.1.ne', logKernel_of_ne_zero hy.1.ne', WithBot.coe_le_coe,
      abs_of_pos hx.1, abs_of_pos hy.1]
    exact Real.log_le_log hx.1 hxy

/-- `logKernel` is strictly monotone on `[-1, 0)` and `(0, 1]`. -/
theorem isStrictlyMonotoneKernel_logKernel : IsStrictlyMonotoneKernel logKernel :=
  isStrictlyConcaveKernel_logKernel.isStrictlyMonotoneKernel isMonotoneKernel_logKernel

/-- `logKernel` is singular (`logKernel 0 = ⊥`). -/
theorem isSingularKernel_logKernel : IsSingularKernel logKernel :=
  ⟨isKernelFunction_logKernel, logKernel_zero⟩

/-- Square-root perturbation `K^{(\eta)}(t) = K(t) + \eta \sqrt{|t|}` of a kernel `K`. -/
noncomputable def sqrtPerturbKernel (K : ℝ → WithBot ℝ) (η : ℝ) (t : ℝ) : WithBot ℝ :=
  K t + ((η * Real.sqrt |t| : ℝ) : WithBot ℝ)

theorem sqrtPerturbKernel_def (K : ℝ → WithBot ℝ) (η t : ℝ) :
    sqrtPerturbKernel K η t = K t + ((η * Real.sqrt |t| : ℝ) : WithBot ℝ) := rfl

@[simp, grind =] theorem sqrtPerturbKernel_zero (K : ℝ → WithBot ℝ) (η : ℝ) :
    sqrtPerturbKernel K η 0 = K 0 := by simp [sqrtPerturbKernel]

@[simp, grind =] theorem sqrtPerturbKernel_zero_eta (K : ℝ → WithBot ℝ) (t : ℝ) :
    sqrtPerturbKernel K 0 t = K t := by simp [sqrtPerturbKernel]

@[simp] theorem sqrtPerturbKernel_eq_bot_iff {K : ℝ → WithBot ℝ} {η t : ℝ} :
    sqrtPerturbKernel K η t = ⊥ ↔ K t = ⊥ := by
  rw [sqrtPerturbKernel_def]
  cases K t with
  | bot => simp
  | coe _ =>
    rw [← WithBot.coe_add]
    exact ⟨fun h ↦ absurd h WithBot.coe_ne_bot, fun h ↦ absurd h WithBot.coe_ne_bot⟩

private lemma strictConcaveOn_sqrt_abs_pos :
    StrictConcaveOn ℝ (Ioo (0 : ℝ) 1) (fun t ↦ Real.sqrt |t|) :=
  (Real.strictConcaveOn_sqrt.subset (fun _ (ht : _ ∈ Ioo (0 : ℝ) 1) ↦ ht.1.le)
    (convex_Ioo (0 : ℝ) 1)).congr fun _ ht ↦ by rw [abs_of_pos ht.1]

private lemma strictConcaveOn_sqrt_abs_neg :
    StrictConcaveOn ℝ (Ioo (-1 : ℝ) 0) (fun t ↦ Real.sqrt |t|) :=
  ((strictConcaveOn_comp_neg strictConcaveOn_sqrt_abs_pos).subset (by simp)
    (convex_Ioo (-1 : ℝ) 0)).congr fun _ _ ↦ by dsimp only; rw [abs_neg]

private lemma strictConcaveOn_mul_pos {s : Set ℝ} {f : ℝ → ℝ}
    (hf : StrictConcaveOn ℝ s f) {c : ℝ} (hc : 0 < c) :
    StrictConcaveOn ℝ s (fun t ↦ c * f t) :=
  ⟨hf.1, fun _ hx _ hy hxy _ _ ha hb hab ↦ by
    simpa only [smul_eq_mul, mul_add, mul_left_comm c] using
      mul_lt_mul_of_pos_left (hf.2 hx hy hxy ha hb hab) hc⟩

private lemma realVal_sqrtPerturbKernel_of_ne_bot {K : ℝ → WithBot ℝ} (η : ℝ) {t : ℝ}
    (h : K t ≠ ⊥) : realVal (sqrtPerturbKernel K η t) = realVal (K t) + η * Real.sqrt |t| := by
  cases hKt : K t with
  | bot => exact absurd hKt h
  | coe _ => rw [sqrtPerturbKernel_def, hKt, ← WithBot.coe_add, realVal_coe, realVal_coe]

/-- For `0 ≤ η`, `sqrtPerturbKernel K η` is a kernel function whenever `K` is. -/
theorem isKernelFunction_sqrtPerturbKernel {K : ℝ → WithBot ℝ} {η : ℝ}
    (hK : IsKernelFunction K) (hη : 0 ≤ η) : IsKernelFunction (sqrtPerturbKernel K η) := by
  have hcont : Continuous (fun t : ℝ ↦ ((η * Real.sqrt |t| : ℝ) : WithBot ℝ)) :=
    WithBot.continuous_coe.comp (continuous_const.mul (Real.continuous_sqrt.comp continuous_abs))
  exact ⟨fun t ht ↦ sqrtPerturbKernel_eq_bot_iff.not.mpr (hK.ne_bot_on_neg t ht),
    fun t ht ↦ sqrtPerturbKernel_eq_bot_iff.not.mpr (hK.ne_bot_on_pos t ht),
    (hK.concaveOn_neg.add (strictConcaveOn_sqrt_abs_neg.concaveOn.smul hη)).congr fun t ht ↦
      (realVal_sqrtPerturbKernel_of_ne_bot η (hK.ne_bot_on_neg t ht)).symm,
    (hK.concaveOn_pos.add (strictConcaveOn_sqrt_abs_pos.concaveOn.smul hη)).congr fun t ht ↦
      (realVal_sqrtPerturbKernel_of_ne_bot η (hK.ne_bot_on_pos t ht)).symm,
    hK.tendsto_zero_left.add (hcont.continuousWithinAt (x := 0)),
    hK.tendsto_zero_right.add (hcont.continuousWithinAt (x := 0)),
    hK.tendsto_neg_one.add (hcont.continuousWithinAt (x := -1)),
    hK.tendsto_one.add (hcont.continuousWithinAt (x := 1))⟩

/-- For `0 < η`, `sqrtPerturbKernel K η` is strictly concave whenever `K` is a kernel function. -/
theorem isStrictlyConcaveKernel_sqrtPerturbKernel {K : ℝ → WithBot ℝ} {η : ℝ}
    (hK : IsKernelFunction K) (hη : 0 < η) : IsStrictlyConcaveKernel (sqrtPerturbKernel K η) :=
  ⟨isKernelFunction_sqrtPerturbKernel hK hη.le,
    (hK.concaveOn_neg.add_strictConcaveOn
      (strictConcaveOn_mul_pos strictConcaveOn_sqrt_abs_neg hη)).congr fun t ht ↦
      (realVal_sqrtPerturbKernel_of_ne_bot η (hK.ne_bot_on_neg t ht)).symm,
    (hK.concaveOn_pos.add_strictConcaveOn
      (strictConcaveOn_mul_pos strictConcaveOn_sqrt_abs_pos hη)).congr fun t ht ↦
      (realVal_sqrtPerturbKernel_of_ne_bot η (hK.ne_bot_on_pos t ht)).symm⟩

/-- For `0 ≤ η`, `sqrtPerturbKernel K η` is monotone whenever `K` is monotone. -/
theorem isMonotoneKernel_sqrtPerturbKernel {K : ℝ → WithBot ℝ} {η : ℝ}
    (hM : IsMonotoneKernel K) (hη : 0 ≤ η) : IsMonotoneKernel (sqrtPerturbKernel K η) where
  toIsKernelFunction := isKernelFunction_sqrtPerturbKernel hM.toIsKernelFunction hη
  antitoneOn_neg x hx y hy hxy := add_le_add (hM.antitoneOn_neg hx hy hxy) <| by
    rw [WithBot.coe_le_coe, abs_of_neg hx.2, abs_of_neg hy.2]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (neg_le_neg hxy)) hη
  monotoneOn_pos x hx y hy hxy := add_le_add (hM.monotoneOn_pos hx hy hxy) <| by
    rw [WithBot.coe_le_coe, abs_of_pos hx.1, abs_of_pos hy.1]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hxy) hη

/-- For `0 < η`, `sqrtPerturbKernel K η` is strictly monotone whenever `K` is monotone. -/
theorem isStrictlyMonotoneKernel_sqrtPerturbKernel {K : ℝ → WithBot ℝ} {η : ℝ}
    (hM : IsMonotoneKernel K) (hη : 0 < η) : IsStrictlyMonotoneKernel (sqrtPerturbKernel K η) :=
  (isStrictlyConcaveKernel_sqrtPerturbKernel hM.toIsKernelFunction hη).isStrictlyMonotoneKernel
    (isMonotoneKernel_sqrtPerturbKernel hM hη.le)

/-- For `0 ≤ η`, `sqrtPerturbKernel K η` is singular whenever `K` is singular. -/
theorem isSingularKernel_sqrtPerturbKernel {K : ℝ → WithBot ℝ} {η : ℝ}
    (hK : IsSingularKernel K) (hη : 0 ≤ η) : IsSingularKernel (sqrtPerturbKernel K η) :=
  ⟨isKernelFunction_sqrtPerturbKernel hK.toIsKernelFunction hη,
    by rw [sqrtPerturbKernel_zero, hK.zero_eq_bot]⟩

/-- Lower perturbation bound: `K t ≤ sqrtPerturbKernel K η t` for `0 ≤ η`. -/
theorem le_sqrtPerturbKernel {K : ℝ → WithBot ℝ} {η t : ℝ} (hη : 0 ≤ η) :
    K t ≤ sqrtPerturbKernel K η t := by
  have hnonneg : (0 : WithBot ℝ) ≤ ((η * Real.sqrt |t| : ℝ) : WithBot ℝ) :=
    WithBot.coe_le_coe.mpr (by positivity)
  simpa only [add_zero, sqrtPerturbKernel_def] using add_le_add (le_refl (K t)) hnonneg

/-- Upper perturbation bound on `[-1, 1]`: `sqrtPerturbKernel K η t ≤ K t + η` for `0 ≤ η`. -/
theorem sqrtPerturbKernel_le_add_eta {K : ℝ → WithBot ℝ} {η t : ℝ}
    (hη : 0 ≤ η) (ht : t ∈ Icc (-1 : ℝ) 1) : sqrtPerturbKernel K η t ≤ K t + (η : WithBot ℝ) := by
  have hsq : Real.sqrt |t| ≤ 1 := by simpa using Real.sqrt_le_sqrt (abs_le.mpr ht)
  exact add_le_add (le_refl (K t)) (WithBot.coe_le_coe.mpr (by nlinarith))

/-- The truncated logarithmic kernel `L_a(t) = min(0, log(|t| / a))` for `t ≠ 0`, and `⊥` at `0`. -/
noncomputable def truncLogKernel (a : ℝ) (t : ℝ) : WithBot ℝ :=
  if t = 0 then ⊥ else ((min 0 (Real.log (|t| / a)) : ℝ) : WithBot ℝ)

theorem truncLogKernel_def (a t : ℝ) :
    truncLogKernel a t = if t = 0 then ⊥ else ((min 0 (Real.log (|t| / a)) : ℝ) : WithBot ℝ) := rfl

@[simp, grind =] theorem truncLogKernel_zero (a : ℝ) : truncLogKernel a 0 = ⊥ := by
  simp [truncLogKernel]

/-- Away from `0`, `truncLogKernel a t` equals `↑(min 0 (Real.log (|t| / a)))`. -/
theorem truncLogKernel_of_ne_zero {a t : ℝ} (ht : t ≠ 0) :
    truncLogKernel a t = ((min 0 (Real.log (|t| / a)) : ℝ) : WithBot ℝ) := by
  simp [truncLogKernel, ht]

@[simp] theorem truncLogKernel_neg (a t : ℝ) : truncLogKernel a (-t) = truncLogKernel a t := by
  simp [truncLogKernel, neg_eq_zero]

/-- For `0 < a`, `truncLogKernel a` is a kernel function. -/
theorem isKernelFunction_truncLogKernel {a : ℝ} (ha : 0 < a) :
    IsKernelFunction (truncLogKernel a) := by
  refine isKernelFunction_of_even (truncLogKernel_neg a)
    (fun t ht ↦ by simp [truncLogKernel, ht.1.ne']) ?_ ?_ ?_
  · have hlog : ConcaveOn ℝ (Ioo (0 : ℝ) 1) (fun t ↦ Real.log t - Real.log a) :=
      (strictConcaveOn_log_Ioi.concaveOn.subset (fun _ (ht : _ ∈ Ioo (0 : ℝ) 1) ↦ ht.1)
        (convex_Ioo (0 : ℝ) 1)).add (concaveOn_const (-Real.log a) (convex_Ioo (0 : ℝ) 1))
    refine ((concaveOn_const (0 : ℝ) (convex_Ioo (0 : ℝ) 1)).inf hlog).congr fun t ht ↦ ?_
    rw [truncLogKernel_of_ne_zero ht.1.ne', realVal_coe,
      Real.log_div (abs_ne_zero.mpr ht.1.ne') ha.ne', Real.log_abs]; rfl
  · rw [truncLogKernel_zero, WithBot.tendsto_nhds_bot_iff]; intro m
    have hlog := tendsto_log_nhdsGT_zero.atBot_add (tendsto_const_nhds (x := -Real.log a))
    filter_upwards [self_mem_nhdsWithin, hlog.eventually (eventually_lt_atBot m)] with t ht htm
    have ht_ne : t ≠ 0 := (mem_Ioi.mp ht).ne'
    rw [truncLogKernel_of_ne_zero ht_ne, WithBot.coe_lt_coe]
    exact (min_le_right 0 _).trans_lt
      (by rwa [Real.log_div (abs_ne_zero.mpr ht_ne) ha.ne', Real.log_abs])
  · rw [truncLogKernel_of_ne_zero (by norm_num : (1 : ℝ) ≠ 0)]
    have hlog : ContinuousAt (fun t : ℝ ↦ Real.log (|t| / a)) 1 :=
      ContinuousAt.comp (g := Real.log) (f := fun t : ℝ ↦ |t| / a)
        (Real.continuousAt_log (div_ne_zero (by norm_num) ha.ne'))
        (continuous_abs.div_const a).continuousAt
    have hmin : ContinuousAt (fun t : ℝ ↦ min (0 : ℝ) (Real.log (|t| / a))) 1 :=
      (continuousAt_const (y := (0 : ℝ))).min hlog
    refine (WithBot.continuous_coe.continuousAt.comp hmin).continuousWithinAt.tendsto.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with t ht using
      (truncLogKernel_of_ne_zero ht.1.ne').symm

/-- For `0 < a`, `truncLogKernel a` is a monotone kernel. -/
theorem isMonotoneKernel_truncLogKernel {a : ℝ} (ha : 0 < a) :
    IsMonotoneKernel (truncLogKernel a) :=
  isMonotoneKernel_of_even (isKernelFunction_truncLogKernel ha) (truncLogKernel_neg a)
    fun x hx y hy hxy ↦ by
      rw [truncLogKernel_of_ne_zero hx.1.ne', truncLogKernel_of_ne_zero hy.1.ne',
        WithBot.coe_le_coe, abs_of_pos hx.1, abs_of_pos hy.1]
      exact min_le_min_left 0
        (Real.log_le_log (div_pos hx.1 ha) (div_le_div_of_nonneg_right hxy ha.le))

/-- For `0 < a`, `truncLogKernel a` is a singular kernel (`L_a(0) = ⊥`). -/
theorem isSingularKernel_truncLogKernel {a : ℝ} (ha : 0 < a) :
    IsSingularKernel (truncLogKernel a) :=
  ⟨isKernelFunction_truncLogKernel ha, truncLogKernel_zero a⟩

/-! ### Interval perturbation lemma -/

/-- The widening ratio `\mu = p (a - \alpha) / (q (\beta - b))` comparing weighted endpoint shifts
of `[a, b]` to `[\alpha, \beta]`. -/
noncomputable def wideningRatio (p q α a b β : ℝ) : ℝ :=
  p * (a - α) / (q * (β - b))

theorem wideningRatio_def (p q α a b β : ℝ) :
    wideningRatio p q α a b β = p * (a - α) / (q * (β - b)) := rfl

private lemma chord_slope_le_of_concaveOn {u₁ u₂ u₃ u₄ : ℝ} {f : ℝ → ℝ}
    (hu₁₂ : u₁ < u₂) (hu₂₃ : u₂ ≤ u₃) (hu₃₄ : u₃ < u₄) (hconc : ConcaveOn ℝ (Icc u₁ u₄) f) :
    (f u₄ - f u₃) / (u₄ - u₃) ≤ (f u₂ - f u₁) / (u₂ - u₁) := by
  have h1 : u₁ ∈ Icc u₁ u₄ := ⟨le_rfl, (hu₁₂.trans_le hu₂₃).le.trans hu₃₄.le⟩
  have h4 : u₄ ∈ Icc u₁ u₄ := ⟨(hu₁₂.trans_le hu₂₃).le.trans hu₃₄.le, le_rfl⟩
  rcases eq_or_lt_of_le hu₂₃ with rfl | hlt
  · exact hconc.slope_anti_adjacent h1 h4 hu₁₂ hu₃₄
  · exact (hconc.slope_anti_adjacent ⟨hu₁₂.le, (hlt.trans hu₃₄).le⟩ h4 hlt hu₃₄).trans
      (hconc.slope_anti_adjacent h1 ⟨(hu₁₂.trans hlt).le, hu₃₄.le⟩ hu₁₂ hlt)

private lemma chord_slope_lt_of_strictConcaveOn {u₁ u₂ u₃ u₄ : ℝ} {f : ℝ → ℝ}
    (hu₁₂ : u₁ < u₂) (hu₂₃ : u₂ ≤ u₃) (hu₃₄ : u₃ < u₄)
    (hconc : StrictConcaveOn ℝ (Icc u₁ u₄) f) :
    (f u₄ - f u₃) / (u₄ - u₃) < (f u₂ - f u₁) / (u₂ - u₁) := by
  have h1 : u₁ ∈ Icc u₁ u₄ := ⟨le_rfl, (hu₁₂.trans_le hu₂₃).le.trans hu₃₄.le⟩
  have h4 : u₄ ∈ Icc u₁ u₄ := ⟨(hu₁₂.trans_le hu₂₃).le.trans hu₃₄.le, le_rfl⟩
  rcases eq_or_lt_of_le hu₂₃ with rfl | hlt
  · exact hconc.slope_anti_adjacent h1 h4 hu₁₂ hu₃₄
  · exact (hconc.slope_anti_adjacent ⟨hu₁₂.le, (hlt.trans hu₃₄).le⟩ h4 hlt hu₃₄).trans
      (hconc.slope_anti_adjacent h1 ⟨(hu₁₂.trans hlt).le, hu₃₄.le⟩ hu₁₂ hlt)

private lemma real_widening_le {p q α a b β t : ℝ} {f : ℝ → ℝ}
    (hαa : α < a) (hbβ : b < β) (hq : 0 < q)
    (hslope : (f (t - α) - f (t - a)) / (a - α) ≤ (f (t - b) - f (t - β)) / (β - b))
    (hmu : wideningRatio p q α a b β * ((f (t - α) - f (t - a)) / (a - α)) ≤
      (f (t - α) - f (t - a)) / (a - α)) :
    p * f (t - α) + q * f (t - β) ≤ p * f (t - a) + q * f (t - b) := by
  have haα : 0 < a - α := sub_pos.mpr hαa
  have hβb : 0 < β - b := sub_pos.mpr hbβ
  have hqβ : 0 < q * (β - b) := mul_pos hq hβb
  have hmul := mul_le_mul_of_nonneg_left (hmu.trans hslope) hqβ.le
  have hlhs : q * (β - b) * (wideningRatio p q α a b β * ((f (t - α) - f (t - a)) / (a - α))) =
      p * (f (t - α) - f (t - a)) := by rw [wideningRatio_def]; field_simp [hqβ.ne', haα.ne']
  have hrhs : q * (β - b) * ((f (t - b) - f (t - β)) / (β - b)) =
      q * (f (t - b) - f (t - β)) := by field_simp [hβb.ne']
  linarith

private lemma real_widening_lt {p q α a b β t : ℝ} {f : ℝ → ℝ}
    (hαa : α < a) (hbβ : b < β) (hq : 0 < q)
    (hslope : (f (t - α) - f (t - a)) / (a - α) < (f (t - b) - f (t - β)) / (β - b))
    (hmu : wideningRatio p q α a b β * ((f (t - α) - f (t - a)) / (a - α)) ≤
      (f (t - α) - f (t - a)) / (a - α)) :
    p * f (t - α) + q * f (t - β) < p * f (t - a) + q * f (t - b) := by
  have haα : 0 < a - α := sub_pos.mpr hαa
  have hβb : 0 < β - b := sub_pos.mpr hbβ
  have hqβ : 0 < q * (β - b) := mul_pos hq hβb
  have hmul := mul_lt_mul_of_pos_left (hmu.trans_lt hslope) hqβ
  have hlhs : q * (β - b) * (wideningRatio p q α a b β * ((f (t - α) - f (t - a)) / (a - α))) =
      p * (f (t - α) - f (t - a)) := by rw [wideningRatio_def]; field_simp [hqβ.ne', haα.ne']
  have hrhs : q * (β - b) * ((f (t - b) - f (t - β)) / (β - b)) =
      q * (f (t - b) - f (t - β)) := by field_simp [hβb.ne']
  linarith

private lemma left_mu_mul_slope_le {K : ℝ → WithBot ℝ} {p q α a b β t : ℝ}
    (hαa : α < a) (hbβ : b < β) (hβ1 : β < 1) (hab : a ≤ b) (ht : t ∈ Icc 0 α)
    (hta_ne : K (t - a) ≠ ⊥) (hbot : K (t - α) ≠ ⊥)
    (hcond : wideningRatio p q α a b β = 1 ∨ (IsMonotoneKernel K ∧ 1 ≤ wideningRatio p q α a b β)) :
    wideningRatio p q α a b β * ((realVal (K (t - α)) - realVal (K (t - a))) / (a - α)) ≤
      (realVal (K (t - α)) - realVal (K (t - a))) / (a - α) := by
  rcases hcond with hmu1 | ⟨hM, hmu_ge⟩
  · rw [hmu1, one_mul]
  · have hc_nonpos : (realVal (K (t - α)) - realVal (K (t - a))) / (a - α) ≤ 0 := by
      refine div_nonpos_of_nonpos_of_nonneg ?_ (sub_pos.mpr hαa).le
      have hanti := hM.antitoneOn_Icc_neg ⟨by linarith [ht.1], by linarith [ht.2]⟩
        ⟨by linarith [ht.1], by linarith [ht.2]⟩ (by linarith : t - a ≤ t - α)
      rw [← coe_realVal_of_ne_bot hbot, ← coe_realVal_of_ne_bot hta_ne, WithBot.coe_le_coe] at hanti
      exact sub_nonpos.mpr hanti
    simpa only [one_mul] using mul_le_mul_of_nonpos_right hmu_ge hc_nonpos

private lemma right_mu_mul_slope_le {K : ℝ → WithBot ℝ} {p q α a b β t : ℝ}
    (hα : 0 < α) (hαa : α < a) (hab : a ≤ b) (hbβ : b < β) (ht : t ∈ Icc β 1)
    (hta_ne : K (t - a) ≠ ⊥) (htα_ne : K (t - α) ≠ ⊥)
    (hcond : wideningRatio p q α a b β = 1 ∨ (IsMonotoneKernel K ∧ wideningRatio p q α a b β ≤ 1)) :
    wideningRatio p q α a b β * ((realVal (K (t - α)) - realVal (K (t - a))) / (a - α)) ≤
      (realVal (K (t - α)) - realVal (K (t - a))) / (a - α) := by
  rcases hcond with hmu1 | ⟨hM, hmu_le⟩
  · rw [hmu1, one_mul]
  · have hc_nonneg : 0 ≤ (realVal (K (t - α)) - realVal (K (t - a))) / (a - α) := by
      refine div_nonneg ?_ (sub_pos.mpr hαa).le
      have hmono := hM.monotoneOn_Icc_pos ⟨by linarith [ht.1], by linarith [ht.2]⟩
        ⟨by linarith [ht.1], by linarith [ht.2]⟩ (by linarith : t - a ≤ t - α)
      rw [← coe_realVal_of_ne_bot hta_ne, ← coe_realVal_of_ne_bot htα_ne,
        WithBot.coe_le_coe] at hmono
      exact sub_nonneg.mpr hmono
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hmu_le hc_nonneg

private lemma widening_slope_le {K : ℝ → WithBot ℝ} {α a b β t : ℝ}
    (hαa : α < a) (hab : a ≤ b) (hbβ : b < β)
    (hconc : ConcaveOn ℝ (Icc (t - β) (t - α)) (fun s ↦ realVal (K s))) :
    (realVal (K (t - α)) - realVal (K (t - a))) / (a - α) ≤
      (realVal (K (t - b)) - realVal (K (t - β))) / (β - b) := by
  have h := chord_slope_le_of_concaveOn (by linarith : t - β < t - b)
    (by linarith : t - b ≤ t - a) (by linarith : t - a < t - α) hconc
  rwa [show (t - α) - (t - a) = a - α by ring, show (t - b) - (t - β) = β - b by ring] at h

private lemma widening_slope_lt {K : ℝ → WithBot ℝ} {α a b β t : ℝ}
    (hαa : α < a) (hab : a ≤ b) (hbβ : b < β)
    (hconc : StrictConcaveOn ℝ (Icc (t - β) (t - α)) (fun s ↦ realVal (K s))) :
    (realVal (K (t - α)) - realVal (K (t - a))) / (a - α) <
      (realVal (K (t - b)) - realVal (K (t - β))) / (β - b) := by
  have h := chord_slope_lt_of_strictConcaveOn (by linarith : t - β < t - b)
    (by linarith : t - b ≤ t - a) (by linarith : t - a < t - α) hconc
  rwa [show (t - α) - (t - a) = a - α by ring, show (t - b) - (t - β) = β - b by ring] at h

private lemma coe_widening_le {K : ℝ → WithBot ℝ} {p q α a b β t : ℝ}
    (hα_ne : K (t - α) ≠ ⊥) (hβ_ne : K (t - β) ≠ ⊥)
    (ha_ne : K (t - a) ≠ ⊥) (hb_ne : K (t - b) ≠ ⊥)
    (h : p * realVal (K (t - α)) + q * realVal (K (t - β)) ≤
      p * realVal (K (t - a)) + q * realVal (K (t - b))) :
    posMulWithBot p (K (t - α)) + posMulWithBot q (K (t - β)) ≤
      posMulWithBot p (K (t - a)) + posMulWithBot q (K (t - b)) := by
  rw [← coe_realVal_of_ne_bot hα_ne, ← coe_realVal_of_ne_bot hβ_ne,
    ← coe_realVal_of_ne_bot ha_ne, ← coe_realVal_of_ne_bot hb_ne]
  simpa only [posMulWithBot_coe, ← WithBot.coe_add, WithBot.coe_le_coe] using h

private lemma coe_widening_lt {K : ℝ → WithBot ℝ} {p q α a b β t : ℝ}
    (hα_ne : K (t - α) ≠ ⊥) (hβ_ne : K (t - β) ≠ ⊥)
    (ha_ne : K (t - a) ≠ ⊥) (hb_ne : K (t - b) ≠ ⊥)
    (h : p * realVal (K (t - α)) + q * realVal (K (t - β)) <
      p * realVal (K (t - a)) + q * realVal (K (t - b))) :
    posMulWithBot p (K (t - α)) + posMulWithBot q (K (t - β)) <
      posMulWithBot p (K (t - a)) + posMulWithBot q (K (t - b)) := by
  rw [← coe_realVal_of_ne_bot hα_ne, ← coe_realVal_of_ne_bot hβ_ne,
    ← coe_realVal_of_ne_bot ha_ne, ← coe_realVal_of_ne_bot hb_ne]
  simpa only [posMulWithBot_coe, ← WithBot.coe_add, WithBot.coe_lt_coe] using h

private lemma widening_left_le_aux {K : ℝ → WithBot ℝ} (hK : IsKernelFunction K)
    {p q α a b β t : ℝ} (hαa : α < a) (hab : a ≤ b) (hbβ : b < β) (hβ1 : β < 1)
    (hq : 0 < q) (ht : t ∈ Icc 0 α)
    (hcond : wideningRatio p q α a b β = 1 ∨ (IsMonotoneKernel K ∧ 1 ≤ wideningRatio p q α a b β)) :
    posMulWithBot p (K (t - α)) + posMulWithBot q (K (t - β)) ≤
      posMulWithBot p (K (t - a)) + posMulWithBot q (K (t - b)) := by
  by_cases hbot : K (t - α) = ⊥
  · rw [hbot, posMulWithBot_bot, WithBot.bot_add]; exact bot_le
  · have hta_ne := hK.ne_bot_on_neg (t - a) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have htb_ne := hK.ne_bot_on_neg (t - b) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have htβ_ne := hK.ne_bot_on_neg (t - β) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact coe_widening_le hbot htβ_ne hta_ne htb_ne
      (real_widening_le (f := fun s ↦ realVal (K s)) hαa hbβ hq
        (widening_slope_le hαa hab hbβ (hK.concaveOn_Icc_of_subset_Icc_neg
          (fun s hs ↦ ⟨by linarith [ht.1, hs.1], by linarith [ht.2, hs.2]⟩) htβ_ne hbot))
        (left_mu_mul_slope_le hαa hbβ hβ1 hab ht hta_ne hbot hcond))

private lemma widening_right_le_aux {K : ℝ → WithBot ℝ} (hK : IsKernelFunction K)
    {p q α a b β t : ℝ} (hα : 0 < α) (hαa : α < a) (hab : a ≤ b) (hbβ : b < β)
    (hq : 0 < q) (ht : t ∈ Icc β 1)
    (hcond : wideningRatio p q α a b β = 1 ∨ (IsMonotoneKernel K ∧ wideningRatio p q α a b β ≤ 1)) :
    posMulWithBot p (K (t - α)) + posMulWithBot q (K (t - β)) ≤
      posMulWithBot p (K (t - a)) + posMulWithBot q (K (t - b)) := by
  by_cases hbot : K (t - β) = ⊥
  · rw [hbot, posMulWithBot_bot, WithBot.add_bot]; exact bot_le
  · have hta_ne := hK.ne_bot_on_pos (t - a) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have htb_ne := hK.ne_bot_on_pos (t - b) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have htα_ne := hK.ne_bot_on_pos (t - α) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact coe_widening_le htα_ne hbot hta_ne htb_ne
      (real_widening_le (f := fun s ↦ realVal (K s)) hαa hbβ hq
        (widening_slope_le hαa hab hbβ (hK.concaveOn_Icc_of_subset_Icc_pos
          (fun s hs ↦ ⟨by linarith [ht.1, hs.1], by linarith [ht.2, hs.2]⟩) hbot htα_ne))
        (right_mu_mul_slope_le hα hαa hab hbβ ht hta_ne htα_ne hcond))

private lemma widening_left_lt_aux {K : ℝ → WithBot ℝ} (hK : IsStrictlyConcaveKernel K)
    {p q α a b β t : ℝ} (hαa : α < a) (hab : a ≤ b) (hbβ : b < β) (hβ1 : β < 1)
    (hq : 0 < q) (ht : t ∈ Icc 0 α)
    (hcond : wideningRatio p q α a b β = 1 ∨ (IsMonotoneKernel K ∧ 1 ≤ wideningRatio p q α a b β)) :
    posMulWithBot p (K (t - α)) + posMulWithBot q (K (t - β)) <
      posMulWithBot p (K (t - a)) + posMulWithBot q (K (t - b)) := by
  have hta_ne := hK.ne_bot_on_neg (t - a) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have htb_ne := hK.ne_bot_on_neg (t - b) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have htβ_ne := hK.ne_bot_on_neg (t - β) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  by_cases hbot : K (t - α) = ⊥
  · rw [hbot, posMulWithBot_bot, WithBot.bot_add, ← coe_realVal_of_ne_bot hta_ne,
      ← coe_realVal_of_ne_bot htb_ne, posMulWithBot_coe, posMulWithBot_coe, ← WithBot.coe_add]
    exact WithBot.bot_lt_coe _
  · exact coe_widening_lt hbot htβ_ne hta_ne htb_ne
      (real_widening_lt (f := fun s ↦ realVal (K s)) hαa hbβ hq
        (widening_slope_lt hαa hab hbβ (hK.strictConcaveOn_Icc_of_subset_Icc_neg
          (fun s hs ↦ ⟨by linarith [ht.1, hs.1], by linarith [ht.2, hs.2]⟩) htβ_ne hbot))
        (left_mu_mul_slope_le hαa hbβ hβ1 hab ht hta_ne hbot hcond))

private lemma widening_right_lt_aux {K : ℝ → WithBot ℝ} (hK : IsStrictlyConcaveKernel K)
    {p q α a b β t : ℝ} (hα : 0 < α) (hαa : α < a) (hab : a ≤ b) (hbβ : b < β)
    (hq : 0 < q) (ht : t ∈ Icc β 1)
    (hcond : wideningRatio p q α a b β = 1 ∨ (IsMonotoneKernel K ∧ wideningRatio p q α a b β ≤ 1)) :
    posMulWithBot p (K (t - α)) + posMulWithBot q (K (t - β)) <
      posMulWithBot p (K (t - a)) + posMulWithBot q (K (t - b)) := by
  have hta_ne := hK.ne_bot_on_pos (t - a) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have htb_ne := hK.ne_bot_on_pos (t - b) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have htα_ne := hK.ne_bot_on_pos (t - α) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  by_cases hbot : K (t - β) = ⊥
  · rw [hbot, posMulWithBot_bot, WithBot.add_bot, ← coe_realVal_of_ne_bot hta_ne,
      ← coe_realVal_of_ne_bot htb_ne, posMulWithBot_coe, posMulWithBot_coe, ← WithBot.coe_add]
    exact WithBot.bot_lt_coe _
  · exact coe_widening_lt htα_ne hbot hta_ne htb_ne
      (real_widening_lt (f := fun s ↦ realVal (K s)) hαa hbβ hq
        (widening_slope_lt hαa hab hbβ (hK.strictConcaveOn_Icc_of_subset_Icc_pos
          (fun s hs ↦ ⟨by linarith [ht.1, hs.1], by linarith [ht.2, hs.2]⟩) hbot htα_ne))
        (right_mu_mul_slope_le hα hαa hab hbβ ht hta_ne htα_ne hcond))

/-- Left exterior interval perturbation inequality (`1 ≤ wideningRatio p q α a b β`). -/
theorem widening_ge_one_le {K : ℝ → WithBot ℝ} (hM : IsMonotoneKernel K)
    {p q α a b β t : ℝ} (hαa : α < a) (hab : a ≤ b) (hbβ : b < β) (hβ1 : β < 1)
    (hq : 0 < q) (hμ : 1 ≤ wideningRatio p q α a b β) (ht : t ∈ Icc 0 α) :
    posMulWithBot p (K (t - α)) + posMulWithBot q (K (t - β)) ≤
      posMulWithBot p (K (t - a)) + posMulWithBot q (K (t - b)) :=
  widening_left_le_aux hM.toIsKernelFunction hαa hab hbβ hβ1 hq ht (Or.inr ⟨hM, hμ⟩)

/-- Right exterior interval perturbation inequality (`wideningRatio p q α a b β ≤ 1`). -/
theorem widening_le_one_le {K : ℝ → WithBot ℝ} (hM : IsMonotoneKernel K)
    {p q α a b β t : ℝ} (hα : 0 < α) (hαa : α < a) (hab : a ≤ b) (hbβ : b < β)
    (hq : 0 < q) (hμ : wideningRatio p q α a b β ≤ 1) (ht : t ∈ Icc β 1) :
    posMulWithBot p (K (t - α)) + posMulWithBot q (K (t - β)) ≤
      posMulWithBot p (K (t - a)) + posMulWithBot q (K (t - b)) :=
  widening_right_le_aux hM.toIsKernelFunction hα hαa hab hbβ hq ht (Or.inr ⟨hM, hμ⟩)

/-- Balanced exterior perturbation inequality (`wideningRatio = 1`, `a ≤ b`). -/
theorem widening_eq_one_le_of_le {K : ℝ → WithBot ℝ} (hK : IsKernelFunction K)
    {p q α a b β t : ℝ} (hα : 0 < α) (hαa : α < a) (hab : a ≤ b) (hbβ : b < β) (hβ1 : β < 1)
    (hq : 0 < q) (hμ : wideningRatio p q α a b β = 1) (ht : t ∈ Icc 0 α ∪ Icc β 1) :
    posMulWithBot p (K (t - α)) + posMulWithBot q (K (t - β)) ≤
      posMulWithBot p (K (t - a)) + posMulWithBot q (K (t - b)) :=
  ht.elim (fun htL ↦ widening_left_le_aux hK hαa hab hbβ hβ1 hq htL (Or.inl hμ))
    (fun htR ↦ widening_right_le_aux hK hα hαa hab hbβ hq htR (Or.inl hμ))

/-- Balanced exterior perturbation inequality (`wideningRatio = 1`, `a < b`). -/
theorem widening_eq_one_le {K : ℝ → WithBot ℝ} (hK : IsKernelFunction K)
    {p q α a b β t : ℝ} (hα : 0 < α) (hαa : α < a) (hab : a < b) (hbβ : b < β) (hβ1 : β < 1)
    (hq : 0 < q) (hμ : wideningRatio p q α a b β = 1) (ht : t ∈ Icc 0 α ∪ Icc β 1) :
    posMulWithBot p (K (t - α)) + posMulWithBot q (K (t - β)) ≤
      posMulWithBot p (K (t - a)) + posMulWithBot q (K (t - b)) :=
  widening_eq_one_le_of_le hK hα hαa hab.le hbβ hβ1 hq hμ ht

/-- Strict left exterior perturbation inequality (`1 ≤ wideningRatio p q α a b β`). -/
theorem widening_ge_one_lt {K : ℝ → WithBot ℝ} (hK : IsStrictlyConcaveKernel K)
    (hM : IsMonotoneKernel K) {p q α a b β t : ℝ} (hαa : α < a) (hab : a ≤ b) (hbβ : b < β)
    (hβ1 : β < 1) (hq : 0 < q) (hμ : 1 ≤ wideningRatio p q α a b β) (ht : t ∈ Icc 0 α) :
    posMulWithBot p (K (t - α)) + posMulWithBot q (K (t - β)) <
      posMulWithBot p (K (t - a)) + posMulWithBot q (K (t - b)) :=
  widening_left_lt_aux hK hαa hab hbβ hβ1 hq ht (Or.inr ⟨hM, hμ⟩)

/-- Strict right exterior perturbation inequality (`wideningRatio p q α a b β ≤ 1`). -/
theorem widening_le_one_lt {K : ℝ → WithBot ℝ} (hK : IsStrictlyConcaveKernel K)
    (hM : IsMonotoneKernel K) {p q α a b β t : ℝ} (hα : 0 < α) (hαa : α < a) (hab : a ≤ b)
    (hbβ : b < β) (hq : 0 < q) (hμ : wideningRatio p q α a b β ≤ 1) (ht : t ∈ Icc β 1) :
    posMulWithBot p (K (t - α)) + posMulWithBot q (K (t - β)) <
      posMulWithBot p (K (t - a)) + posMulWithBot q (K (t - b)) :=
  widening_right_lt_aux hK hα hαa hab hbβ hq ht (Or.inr ⟨hM, hμ⟩)

/-- Strict balanced exterior perturbation inequality (`wideningRatio = 1`, `a ≤ b`). -/
theorem widening_eq_one_lt_of_le {K : ℝ → WithBot ℝ} (hK : IsStrictlyConcaveKernel K)
    {p q α a b β t : ℝ} (hα : 0 < α) (hαa : α < a) (hab : a ≤ b) (hbβ : b < β) (hβ1 : β < 1)
    (hq : 0 < q) (hμ : wideningRatio p q α a b β = 1) (ht : t ∈ Icc 0 α ∪ Icc β 1) :
    posMulWithBot p (K (t - α)) + posMulWithBot q (K (t - β)) <
      posMulWithBot p (K (t - a)) + posMulWithBot q (K (t - b)) :=
  ht.elim (fun htL ↦ widening_left_lt_aux hK hαa hab hbβ hβ1 hq htL (Or.inl hμ))
    (fun htR ↦ widening_right_lt_aux hK hα hαa hab hbβ hq htR (Or.inl hμ))

/-- Strict balanced exterior perturbation inequality (`wideningRatio = 1`, `a < b`). -/
theorem widening_eq_one_lt {K : ℝ → WithBot ℝ} (hK : IsStrictlyConcaveKernel K)
    {p q α a b β t : ℝ} (hα : 0 < α) (hαa : α < a) (hab : a < b) (hbβ : b < β) (hβ1 : β < 1)
    (hq : 0 < q) (hμ : wideningRatio p q α a b β = 1) (ht : t ∈ Icc 0 α ∪ Icc β 1) :
    posMulWithBot p (K (t - α)) + posMulWithBot q (K (t - β)) <
      posMulWithBot p (K (t - a)) + posMulWithBot q (K (t - b)) :=
  widening_eq_one_lt_of_le hK hα hαa hab.le hbβ hβ1 hq hμ ht

/-- Interior interval perturbation inequality on `[a, b]` for monotone kernels. -/
theorem widening_inside_le {K : ℝ → WithBot ℝ} (hM : IsMonotoneKernel K)
    {p q α a b β t : ℝ} (hα : 0 ≤ α) (hαa : α ≤ a) (hbβ : b ≤ β) (hβ1 : β ≤ 1)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (ht : t ∈ Icc a b) :
    posMulWithBot p (K (t - a)) + posMulWithBot q (K (t - b)) ≤
      posMulWithBot p (K (t - α)) + posMulWithBot q (K (t - β)) :=
  add_le_add
    (posMulWithBot_mono hp (hM.monotoneOn_Icc_pos ⟨by linarith [ht.1], by linarith [ht.2]⟩
      ⟨by linarith [ht.1], by linarith [ht.2]⟩ (by linarith)))
    (posMulWithBot_mono hq (hM.antitoneOn_Icc_neg ⟨by linarith [ht.1], by linarith [ht.2]⟩
      ⟨by linarith [ht.1], by linarith [ht.2]⟩ (by linarith)))

private lemma add_lt_add_withBot {x₁ x₂ y₁ y₂ : WithBot ℝ}
    (hx : x₁ < x₂) (hy : y₁ < y₂) : x₁ + y₁ < x₂ + y₂ := by
  cases x₂ with
  | bot => exact absurd hx not_lt_bot
  | coe r₂ =>
    cases y₂ with
    | bot => exact absurd hy not_lt_bot
    | coe s₂ =>
      cases x₁ with
      | bot => rw [WithBot.bot_add, ← WithBot.coe_add]; exact WithBot.bot_lt_coe _
      | coe r₁ =>
        cases y₁ with
        | bot => rw [WithBot.add_bot, ← WithBot.coe_add]; exact WithBot.bot_lt_coe _
        | coe s₁ =>
          rw [← WithBot.coe_add, ← WithBot.coe_add, WithBot.coe_lt_coe]
          exact add_lt_add (WithBot.coe_lt_coe.mp hx) (WithBot.coe_lt_coe.mp hy)

/-- Strict interior interval perturbation inequality on `[a, b]` for strictly monotone kernels. -/
theorem widening_inside_lt {K : ℝ → WithBot ℝ} (hSM : IsStrictlyMonotoneKernel K)
    {p q α a b β t : ℝ} (hα : 0 ≤ α) (hαa : α < a) (hbβ : b < β) (hβ1 : β ≤ 1)
    (hp : 0 < p) (hq : 0 < q) (ht : t ∈ Icc a b) :
    posMulWithBot p (K (t - a)) + posMulWithBot q (K (t - b)) <
      posMulWithBot p (K (t - α)) + posMulWithBot q (K (t - β)) :=
  add_lt_add_withBot
    (posMulWithBot_strictMono hp (hSM.strictMonoOn_Icc_pos ⟨by linarith [ht.1], by linarith [ht.2]⟩
      ⟨by linarith [ht.1], by linarith [ht.2]⟩ (by linarith)))
    (posMulWithBot_strictMono hq (hSM.strictAntiOn_Icc_neg ⟨by linarith [ht.1], by linarith [ht.2]⟩
      ⟨by linarith [ht.1], by linarith [ht.2]⟩ (by linarith)))

/-- Full five-part interval perturbation theorem for kernel functions on `[-1, 1]`. -/
theorem interval_perturbation {K : ℝ → WithBot ℝ} (hK : IsKernelFunction K)
    {p q α a b β : ℝ} (hα : 0 < α) (hαa : α < a) (hab : a < b) (hbβ : b < β) (hβ1 : β < 1)
    (hp : 0 < p) (hq : 0 < q) :
    (IsMonotoneKernel K → 1 ≤ wideningRatio p q α a b β → ∀ t ∈ Icc 0 α,
      posMulWithBot p (K (t - α)) + posMulWithBot q (K (t - β)) ≤
        posMulWithBot p (K (t - a)) + posMulWithBot q (K (t - b))) ∧
    (IsMonotoneKernel K → wideningRatio p q α a b β ≤ 1 → ∀ t ∈ Icc β 1,
      posMulWithBot p (K (t - α)) + posMulWithBot q (K (t - β)) ≤
        posMulWithBot p (K (t - a)) + posMulWithBot q (K (t - b))) ∧
    (wideningRatio p q α a b β = 1 → ∀ t ∈ Icc 0 α ∪ Icc β 1,
      posMulWithBot p (K (t - α)) + posMulWithBot q (K (t - β)) ≤
        posMulWithBot p (K (t - a)) + posMulWithBot q (K (t - b))) ∧
    (IsStrictlyConcaveKernel K →
      (IsMonotoneKernel K → 1 ≤ wideningRatio p q α a b β → ∀ t ∈ Icc 0 α,
        posMulWithBot p (K (t - α)) + posMulWithBot q (K (t - β)) <
          posMulWithBot p (K (t - a)) + posMulWithBot q (K (t - b))) ∧
      (IsMonotoneKernel K → wideningRatio p q α a b β ≤ 1 → ∀ t ∈ Icc β 1,
        posMulWithBot p (K (t - α)) + posMulWithBot q (K (t - β)) <
          posMulWithBot p (K (t - a)) + posMulWithBot q (K (t - b))) ∧
      (wideningRatio p q α a b β = 1 → ∀ t ∈ Icc 0 α ∪ Icc β 1,
        posMulWithBot p (K (t - α)) + posMulWithBot q (K (t - β)) <
          posMulWithBot p (K (t - a)) + posMulWithBot q (K (t - b)))) ∧
    ((IsMonotoneKernel K → ∀ t ∈ Icc a b,
        posMulWithBot p (K (t - a)) + posMulWithBot q (K (t - b)) ≤
          posMulWithBot p (K (t - α)) + posMulWithBot q (K (t - β))) ∧
      (IsStrictlyMonotoneKernel K → ∀ t ∈ Icc a b,
        posMulWithBot p (K (t - a)) + posMulWithBot q (K (t - b)) <
          posMulWithBot p (K (t - α)) + posMulWithBot q (K (t - β)))) :=
  ⟨fun hM hμ _ ↦ widening_ge_one_le hM hαa hab.le hbβ hβ1 hq hμ,
    fun hM hμ _ ↦ widening_le_one_le hM hα hαa hab.le hbβ hq hμ,
    fun hμ _ ↦ widening_eq_one_le hK hα hαa hab hbβ hβ1 hq hμ,
    fun hSC ↦ ⟨fun hM hμ _ ↦ widening_ge_one_lt hSC hM hαa hab.le hbβ hβ1 hq hμ,
      fun hM hμ _ ↦ widening_le_one_lt hSC hM hα hαa hab.le hbβ hq hμ,
      fun hμ _ ↦ widening_eq_one_lt hSC hα hαa hab hbβ hβ1 hq hμ⟩,
    ⟨fun hM _ ↦ widening_inside_le hM hα.le hαa.le hbβ.le hβ1.le hp.le hq.le,
      fun hSM _ ↦ widening_inside_lt hSM hα.le hαa hbβ hβ1.le hp hq⟩⟩


end Papers.arxiv_2112_10169
