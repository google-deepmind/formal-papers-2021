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

public import PaperLib.Topology.MetricSpace.BiLipschitz
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2112_11029.Defs
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Examples and Counterexamples for Sums of Translates

This module formalizes Section 8 (*Examples and counterexamples*, `sec:examples`) of Bálint Farkas,
Béla Nagy, and Szilárd Gy. Révész, *A homeomorphism theorem for sums of translates*
(`arXiv:2112.11029v3`) under standard Lean axioms on the canonical carriers from `Kernel.lean` and
`Defs.lean`:

1. **Example 8.1 (`example:notcont`)**: non-smooth locally bi-Lipschitz homeomorphism `Φ`
   (`example1Homeomorph`, `not_differentiableAt_diffFun_example1`,
   `exists_biLipschitzOnWith_ball_example1`).
2. **Example 8.2 (`example:non-cont`)**: discontinuous, non-surjective `Φ` for the non-singular
   kernel `example2Kernel(t) = √|t|` (`not_continuousOn_diffFun_example2`,
   `not_surjOn_diffFun_example2`).
3. **Example 8.3 (`examp:torusnotinj`)**: non-injective `Φ` (`diffFun_example3`,
   `not_injOn_diffFun_example3`) for singular `1`-periodic `example3Kernel` and upper
   semicontinuous `example3Field`.
-/

public section

namespace Papers.arxiv_2112_11029

open Set Filter Topology
open scoped NNReal

/-! ### Shared `n = 1` simplex, node-interval, concavity, and bound helpers -/

private lemma mem_openSimplex_one_iff {y : Fin 1 → ℝ} :
    y ∈ openSimplex 1 ↔ y 0 ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [mem_openSimplex_iff]
  exact ⟨fun h ↦ h.1 0, fun h ↦ ⟨fun i ↦ by fin_cases i; exact h, fun _ _ hij ↦ by omega⟩⟩

private lemma nodeInterval_zero_fin1 (y : Fin 1 → ℝ) : nodeInterval y 0 = Set.Icc 0 (y 0) := by
  rw [nodeInterval_def]; exact congrArg₂ Set.Icc (extNode_zero y) (extNode_succ_castSucc y 0)

private lemma nodeInterval_one_fin1 (y : Fin 1 → ℝ) : nodeInterval y 1 = Set.Icc (y 0) 1 := by
  rw [nodeInterval_def]; exact congrArg₂ Set.Icc (extNode_succ_castSucc y 0) (extNode_last y)

private lemma sumTranslates_fin1 (K : ℝ → ℝ) (J : ℝ → EReal) (y : Fin 1 → ℝ) (t : ℝ) :
    sumTranslates (fun _ : Fin 1 ↦ K) J y t = J t + kernelExt K (t - y 0) := by
  rw [sumTranslates_apply, pureSumTranslates_apply, Fin.sum_univ_one]

private lemma intervalMaxEReal_eq_coe_of_isGreatest {K : ℝ → ℝ} {J : ℝ → EReal}
    {y : Fin 1 → ℝ} {j : Fin 2} {z v : ℝ} (hz : z ∈ nodeInterval y j)
    (hval : sumTranslates (fun _ : Fin 1 ↦ K) J y z = (v : EReal))
    (hle : ∀ t ∈ nodeInterval y j, sumTranslates (fun _ : Fin 1 ↦ K) J y t ≤ (v : EReal)) :
    intervalMaxEReal (fun _ : Fin 1 ↦ K) J y j = (v : EReal) := by
  rw [intervalMaxEReal_apply]
  exact le_antisymm (sSup_le fun _ ⟨t, ht, h⟩ ↦ h ▸ hle t ht) (hval ▸ le_sSup ⟨z, hz, rfl⟩)

private lemma isFieldFunction_one_of_le {J : ℝ → EReal} {M : ℝ}
    (hle : ∀ t ∈ Set.Icc (0 : ℝ) 1, J t ≤ (M : EReal))
    (h1 : J (1 / 4) ≠ ⊥) (h2 : J (3 / 4) ≠ ⊥) : IsFieldFunction 1 J := by
  rw [isFieldFunction_iff]
  refine ⟨⟨M, hle⟩, Or.inl ⟨{(1 / 4 : ℝ), (3 / 4 : ℝ)}, fun t ht ↦ ?_,
    Finset.card_pair (by norm_num)⟩⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl <;> exact ⟨by norm_num, by assumption⟩

private lemma regularitySet_eq_openSimplex_of_Ioo_ne_bot {K : ℝ → ℝ} {J : ℝ → EReal}
    (hK : IsSingularKernel K) (hJ : ∀ t ∈ Set.Ioo (0 : ℝ) 1, J t ≠ ⊥) :
    regularitySet (fun _ : Fin 1 ↦ K) J = openSimplex 1 := by
  ext y; rw [mem_regularitySet_iff, and_iff_left_iff_imp]; intro hy j
  have hy01 := mem_openSimplex_one_iff.mp hy
  rw [ne_eq, intervalMaxEReal_eq_bot_iff_relIntIcc_subset (fun _ ↦ hK) J hy j]; intro hsub
  fin_cases j
  · have hm : y 0 / 2 ∈ relIntIcc (nodeInterval y 0) := by
      rw [relIntIcc_nodeInterval_of_val_eq_zero hy zero_lt_one rfl]
      change 0 ≤ y 0 / 2 ∧ y 0 / 2 < y 0; exact ⟨by linarith [hy01.1], by linarith [hy01.1]⟩
    exact hJ _ ⟨by linarith [hy01.1], by linarith [hy01.2]⟩ (mem_singularitySet_iff.mp (hsub hm)).2
  · have hm : (y 0 + 1) / 2 ∈ relIntIcc (nodeInterval y 1) := by
      rw [relIntIcc_nodeInterval_of_val_eq_n hy zero_lt_one rfl]
      change y 0 < (y 0 + 1) / 2 ∧ (y 0 + 1) / 2 ≤ 1
      exact ⟨by linarith [hy01.2], by linarith [hy01.2]⟩
    exact hJ _ ⟨by linarith [hy01.1], by linarith [hy01.2]⟩ (mem_singularitySet_iff.mp (hsub hm)).2

private lemma dist_pi_fin1 (x y : Fin 1 → ℝ) : dist x y = dist (x 0) (y 0) := by
  rw [dist_pi_def]; simp

private lemma strictConcaveOn_min {s : Set ℝ} {f g : ℝ → ℝ}
    (hf : StrictConcaveOn ℝ s f) (hg : StrictConcaveOn ℝ s g) :
    StrictConcaveOn ℝ s (fun x ↦ min (f x) (g x)) :=
  ⟨hf.1, fun _ hx _ hy hxy _ _ ha hb hab ↦ lt_min_iff.mpr
    ⟨(add_le_add (smul_le_smul_of_nonneg_left (min_le_left _ _) ha.le)
        (smul_le_smul_of_nonneg_left (min_le_left _ _) hb.le)).trans_lt (hf.2 hx hy hxy ha hb hab),
      (add_le_add (smul_le_smul_of_nonneg_left (min_le_right _ _) ha.le)
        (smul_le_smul_of_nonneg_left (min_le_right _ _) hb.le)).trans_lt
        (hg.2 hx hy hxy ha hb hab)⟩⟩

private lemma strictConcaveOn_comp_affine {s u : Set ℝ} {g : ℝ → ℝ} (hg : StrictConcaveOn ℝ u g)
    (hs : Convex ℝ s) {m c : ℝ} (hm : m ≠ 0) (hmaps : ∀ x ∈ s, m * x + c ∈ u) :
    StrictConcaveOn ℝ s (fun x ↦ g (m * x + c)) := by
  refine ⟨hs, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hne : m * x + c ≠ m * y + c := fun h ↦ hxy (mul_left_cancel₀ hm (by linarith))
  have hcomb : a • (m * x + c) + b • (m * y + c) = m * (a • x + b • y) + c := by
    simp only [smul_eq_mul]; linear_combination c * hab
  have hlt := hg.2 (hmaps x hx) (hmaps y hy) hne ha hb hab; rwa [hcomb] at hlt

private lemma strictConcaveOn_Ioo_neg_of_periodic {K : ℝ → ℝ}
    (hpos : StrictConcaveOn ℝ (Set.Ioo (0 : ℝ) 1) K)
    (hper : ∀ t ∈ Set.Ioo (0 : ℝ) 1, K (t - 1) = K t) :
    StrictConcaveOn ℝ (Set.Ioo (-1 : ℝ) 0) K :=
  (strictConcaveOn_comp_affine hpos (convex_Ioo (-1) 0) (m := 1) (c := 1) (by norm_num)
    (fun _ hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩)).congr fun x hx ↦ by
      simpa [show x + 1 - 1 = x by ring] using
        (hper (x + 1) ⟨by linarith [hx.1], by linarith [hx.2]⟩).symm

private lemma satisfiesPM_zero_of_periodic {K : ℝ → ℝ} (hK : IsKernelFunction K)
    (hper : ∀ t ∈ Set.Ioo (0 : ℝ) 1, K (t - 1) = K t) : SatisfiesPM 0 K := by
  rw [satisfiesPM_iff_leftDeriv]; refine ⟨hK, fun t ht ↦ ?_⟩
  have hd_neg := hasDerivWithinAt_leftDeriv_of_concaveOn hK.concaveOn_Ioo_neg
    (⟨by linarith [ht.1], by linarith [ht.2]⟩ : t - 1 ∈ Set.Ioo (-1 : ℝ) 0)
  have hsub : HasDerivWithinAt (fun s : ℝ ↦ s - 1) 1 (Set.Iio t) t := by
    simpa using ((hasDerivAt_id t).sub_const (1 : ℝ)).hasDerivWithinAt
  have hmaps : Set.MapsTo (fun s : ℝ ↦ s - 1) (Set.Iio t) (Set.Iio (t - 1)) :=
    fun _ hs ↦ Set.mem_Iio.mpr (sub_lt_sub_right (Set.mem_Iio.mp hs) 1)
  have hd_shift : HasDerivWithinAt (fun s ↦ K (s - 1)) (leftDeriv K (t - 1)) (Set.Iio t) t := by
    simpa [Function.comp_def] using hd_neg.comp t hsub hmaps
  have heq : K =ᶠ[𝓝[<] t] (fun s ↦ K (s - 1)) := by
    filter_upwards [Ioo_mem_nhdsLT ht.1] with s hs; exact (hper s ⟨hs.1, hs.2.trans ht.2⟩).symm
  have hd_eq : leftDeriv K t = leftDeriv K (t - 1) := by
    rw [leftDeriv_apply,
      (hd_shift.congr_of_eventuallyEq heq (hper t ht).symm).derivWithin (uniqueDiffWithinAt_Iio t)]
  linarith

private lemma tendsto_log_affine_atBot {f : ℝ → ℝ} {c : ℝ} {s : Set ℝ}
    (hf : Continuous f) (hfc : f c = 0) (hfpos : ∀ᶠ x in 𝓝[s] c, 0 < f x) :
    Filter.Tendsto (fun x ↦ Real.log (f x)) (𝓝[s] c) Filter.atBot :=
  Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (by simpa [hfc] using (hf.tendsto c).mono_left nhdsWithin_le_nhds) hfpos)

private lemma log_mul_le_log {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a * b ≤ c) :
    Real.log a + Real.log b ≤ Real.log c := by
  rw [← Real.log_mul ha.ne' hb.ne']; exact Real.log_le_log (mul_pos ha hb) h

private lemma log_sub_log_bounds {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
    (v - u) / v ≤ Real.log v - Real.log u ∧ Real.log v - Real.log u ≤ (v - u) / u := by
  have hv : 0 < v := hu.trans_le huv
  have h1 := Real.log_le_sub_one_of_pos (div_pos hu hv)
  have h2 := Real.log_le_sub_one_of_pos (div_pos hv hu)
  rw [Real.log_div hu.ne' hv.ne'] at h1; rw [Real.log_div hv.ne' hu.ne'] at h2
  exact ⟨by linarith [show u / v - 1 = -((v - u) / v) by field_simp; ring],
    by linarith [show v / u - 1 = (v - u) / u by field_simp]⟩

/-! ### Example 8.1 (`example:notcont`): Non-smooth locally bi-Lipschitz homeomorphism -/

/-- External `1`-field function `J(x) = min(log(10x), 0, log(10(1 - x)))` on `(0, 1)` and `⊥`
outside `(0, 1)` from Example 8.1 (`example:notcont`). -/
noncomputable def example1Field (x : ℝ) : EReal :=
  if x ∈ Set.Ioo (0 : ℝ) 1 then
    ((min (Real.log (10 * x)) (min 0 (Real.log (10 * (1 - x)))) : ℝ) : EReal)
  else ⊥

/-- Unapplied unfolding equation for `example1Field`. -/
theorem example1Field_def : example1Field = fun x ↦ if x ∈ Set.Ioo (0 : ℝ) 1 then
    ((min (Real.log (10 * x)) (min 0 (Real.log (10 * (1 - x)))) : ℝ) : EReal) else ⊥ := by rfl

@[simp, grind =]
theorem example1Field_apply (x : ℝ) : example1Field x = if x ∈ Set.Ioo (0 : ℝ) 1 then
    ((min (Real.log (10 * x)) (min 0 (Real.log (10 * (1 - x)))) : ℝ) : EReal) else ⊥ := by rfl

/-- Piecewise logarithmic `1`-periodic kernel function `example1Kernel` from Example 8.1
(`example:notcont`). -/
noncomputable def example1Kernel (x : ℝ) : ℝ :=
  if 0 < x ∧ x < 2 / 3 then Real.log x else if 2 / 3 ≤ x ∧ x < 1 then Real.log (2 * (1 - x))
  else if -1 < x ∧ x < -1 / 3 then Real.log (x + 1)
  else if -1 / 3 ≤ x ∧ x < 0 then Real.log (-2 * x) else 0

/-- Unapplied unfolding equation for `example1Kernel`. -/
theorem example1Kernel_def : example1Kernel = fun x ↦
    if 0 < x ∧ x < 2 / 3 then Real.log x else if 2 / 3 ≤ x ∧ x < 1 then Real.log (2 * (1 - x))
    else if -1 < x ∧ x < -1 / 3 then Real.log (x + 1)
    else if -1 / 3 ≤ x ∧ x < 0 then Real.log (-2 * x) else 0 := by rfl

@[simp, grind =]
theorem example1Kernel_apply (x : ℝ) : example1Kernel x =
    if 0 < x ∧ x < 2 / 3 then Real.log x else if 2 / 3 ≤ x ∧ x < 1 then Real.log (2 * (1 - x))
    else if -1 < x ∧ x < -1 / 3 then Real.log (x + 1)
    else if -1 / 3 ≤ x ∧ x < 0 then Real.log (-2 * x) else 0 := by rfl

/-- `example1Field` is an external `1`-field function. -/
theorem isFieldFunction_example1Field : IsFieldFunction 1 example1Field :=
  isFieldFunction_one_of_le (M := 0)
    (fun t _ ↦ by
      rw [example1Field_apply]; split_ifs
      exacts [EReal.coe_le_coe_iff.mpr ((min_le_right _ _).trans (min_le_left 0 _)), bot_le])
    (by rw [example1Field_apply, ite_eq_left (by norm_num)]; exact EReal.coe_ne_bot _)
    (by rw [example1Field_apply, ite_eq_left (by norm_num)]; exact EReal.coe_ne_bot _)

/-- `example1Field` is upper semicontinuous on `[0, 1]`. -/
theorem upperSemicontinuousOn_example1Field :
    UpperSemicontinuousOn example1Field (Set.Icc 0 1) := by
  rw [upperSemicontinuousOn_iff]; intro x hx c hc
  by_cases hx01 : x ∈ Set.Ioo (0 : ℝ) 1
  · have h1 : ContinuousAt (fun s : ℝ ↦ Real.log (10 * s)) x :=
      (Real.continuousAt_log (by linarith [hx01.1])).comp (continuousAt_const.mul continuousAt_id)
    have h2 : ContinuousAt (fun s : ℝ ↦ Real.log (10 * (1 - s))) x :=
      (Real.continuousAt_log (by linarith [hx01.2])).comp
        (continuousAt_const.mul (continuousAt_const.sub continuousAt_id))
    have hce := continuous_coe_real_ereal.continuousAt.comp
      (h1.min ((continuousAt_const (y := (0 : ℝ))).min h2))
    rw [example1Field_apply, ite_eq_left hx01] at hc; rw [eventually_nhdsWithin_iff]
    filter_upwards [Ioo_mem_nhds hx01.1 hx01.2, hce.eventually (gt_mem_nhds hc)] with s hs hlt _
    rwa [example1Field_apply, ite_eq_left hs]
  · have hc_bot : ⊥ < c := by rwa [example1Field_apply, ite_eq_right hx01] at hc
    obtain ⟨r, hr_lt⟩ : ∃ r : ℝ, (r : EReal) < c := by
      cases c with
      | bot => exact absurd hc_bot (lt_irrefl ⊥)
      | coe a => exact ⟨a - 1, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
      | top => exact ⟨0, EReal.coe_lt_top 0⟩
    rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
    · have hlim := tendsto_log_affine_atBot (f := fun s : ℝ ↦ 10 * s) (c := 0) (s := Set.Ioi 0)
        (by fun_prop) (by norm_num)
        (by filter_upwards [self_mem_nhdsWithin] with s hs; rw [Set.mem_Ioi] at hs; linarith)
      rw [eventually_nhdsWithin_iff]
      filter_upwards [eventually_nhdsWithin_iff.mp (hlim.eventually (eventually_lt_atBot r))] with
        s hs _; rw [example1Field_apply]; split_ifs with hs01
      exacts [((EReal.coe_lt_coe_iff.mpr ((min_le_left _ _).trans_lt (hs hs01.1))).trans hr_lt),
        hc_bot]
    · have hx1 : x = 1 := le_antisymm hx.2 (not_lt.mp fun hlt ↦ hx01 ⟨hx_pos, hlt⟩); subst hx1
      have hlim := tendsto_log_affine_atBot (f := fun s : ℝ ↦ 10 * (1 - s)) (c := 1)
        (s := Set.Iio 1) (by fun_prop) (by norm_num)
        (by filter_upwards [self_mem_nhdsWithin] with s hs; rw [Set.mem_Iio] at hs; linarith)
      rw [eventually_nhdsWithin_iff]
      filter_upwards [eventually_nhdsWithin_iff.mp (hlim.eventually (eventually_lt_atBot r))] with
        s hs _; rw [example1Field_apply]; split_ifs with hs01
      exacts [(EReal.coe_lt_coe_iff.mpr
          (((min_le_right _ _).trans (min_le_right 0 _)).trans_lt (hs hs01.2))).trans hr_lt, hc_bot]

private lemma example1Kernel_eq_min_pos {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    example1Kernel x = min (Real.log x) (Real.log (2 * (1 - x))) := by
  rw [example1Kernel_apply]; by_cases hlt : x < 2 / 3
  · rw [ite_eq_left ⟨hx.1, hlt⟩, min_eq_left (Real.log_le_log hx.1 (by linarith))]
  · rw [ite_eq_right (fun h ↦ hlt h.2), ite_eq_left ⟨le_of_not_gt hlt, hx.2⟩,
      min_eq_right (Real.log_le_log (by linarith [hx.2]) (by linarith))]

/-- Periodicity of `example1Kernel` across `(-1, 0)` and `(0, 1)`. -/
theorem example1Kernel_sub_one {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    example1Kernel (t - 1) = example1Kernel t := by
  rw [example1Kernel_apply, example1Kernel_apply, ite_eq_right (fun h ↦ by linarith [h.1, ht.2]),
    ite_eq_right (fun h ↦ by linarith [h.1, ht.2])]
  by_cases hlt : t < 2 / 3
  · rw [ite_eq_left ⟨by linarith [ht.1], by linarith⟩, ite_eq_left ⟨ht.1, hlt⟩]
    exact congrArg Real.log (by ring)
  · rw [ite_eq_right (fun h ↦ by linarith [h.2]), ite_eq_left ⟨by linarith, by linarith [ht.2]⟩,
      ite_eq_right (fun h ↦ hlt h.2), ite_eq_left ⟨le_of_not_gt hlt, ht.2⟩]
    exact congrArg Real.log (by ring)

private lemma strictConcaveOn_example1Kernel :
    StrictConcaveOn ℝ (Set.Ioo (-1 : ℝ) 0) example1Kernel ∧
      StrictConcaveOn ℝ (Set.Ioo (0 : ℝ) 1) example1Kernel := by
  have hpos : StrictConcaveOn ℝ (Set.Ioo (0 : ℝ) 1) example1Kernel :=
    (strictConcaveOn_min
      (strictConcaveOn_log_Ioi.subset (fun _ (hx : _ ∈ Set.Ioo (0 : ℝ) 1) ↦ hx.1) (convex_Ioo 0 1))
      ((strictConcaveOn_comp_affine strictConcaveOn_log_Ioi (convex_Ioo 0 1) (m := -2) (c := 2)
        (by norm_num) (fun _ hx ↦ by change 0 < -2 * _ + 2; linarith [hx.2])).congr
        fun _ _ ↦ congrArg Real.log (by ring))).congr fun _ hx ↦ (example1Kernel_eq_min_pos hx).symm
  exact ⟨strictConcaveOn_Ioo_neg_of_periodic hpos fun _ ht ↦ example1Kernel_sub_one ht, hpos⟩

/-- `example1Kernel` is a singular kernel function (`IsSingularKernel`). -/
theorem isSingularKernel_example1Kernel : IsSingularKernel example1Kernel := by
  have hright : Filter.Tendsto example1Kernel (𝓝[>] 0) Filter.atBot :=
    Real.tendsto_log_nhdsGT_zero.congr' (by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 2 / 3)] with x hx
      rw [example1Kernel_apply, ite_eq_left ⟨hx.1, hx.2⟩])
  have hleft : Filter.Tendsto example1Kernel (𝓝[<] 0) Filter.atBot :=
    (tendsto_log_affine_atBot (f := fun x : ℝ ↦ -2 * x) (by fun_prop) (by norm_num)
      (by filter_upwards [self_mem_nhdsWithin] with x hx; rw [Set.mem_Iio] at hx; linarith)).congr'
      (by filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1 / 3 : ℝ) < 0)] with x hx
          rw [example1Kernel_apply, ite_eq_right (fun h ↦ by linarith [h.1, hx.2]),
            ite_eq_right (fun h ↦ by linarith [h.1, hx.2]),
            ite_eq_right (fun h ↦ by linarith [h.2, hx.1]), ite_eq_left ⟨hx.1.le, hx.2⟩])
  exact isSingularKernel_iff_tendsto_atBot.mpr
    ⟨(isKernelFunction_iff _).mpr ⟨strictConcaveOn_example1Kernel.1.concaveOn,
      strictConcaveOn_example1Kernel.2.concaveOn, ⊥,
      EReal.tendsto_coe_nhds_bot_iff.mpr hright, EReal.tendsto_coe_nhds_bot_iff.mpr hleft⟩,
      hright, hleft⟩

/-- `example1Kernel` is a strictly concave kernel function (`IsStrictConcaveKernel`). -/
theorem isStrictConcaveKernel_example1Kernel : IsStrictConcaveKernel example1Kernel :=
  (isStrictConcaveKernel_iff _).mpr ⟨isSingularKernel_example1Kernel.isKernelFunction,
    strictConcaveOn_example1Kernel.1, strictConcaveOn_example1Kernel.2⟩

/-- `example1Kernel` satisfies periodized `0`-monotonicity `SatisfiesPM 0`. -/
theorem satisfiesPM_zero_example1Kernel : SatisfiesPM 0 example1Kernel :=
  satisfiesPM_zero_of_periodic isSingularKernel_example1Kernel.isKernelFunction
    fun _ ht ↦ example1Kernel_sub_one ht

/-- The regularity set of Example 8.1 is the entire open simplex `openSimplex 1`. -/
theorem regularitySet_example1 :
    regularitySet (fun _ : Fin 1 ↦ example1Kernel) example1Field = openSimplex 1 :=
  regularitySet_eq_openSimplex_of_Ioo_ne_bot isSingularKernel_example1Kernel fun _ ht ↦ by
    rw [example1Field_apply, ite_eq_left ht]; exact EReal.coe_ne_bot _

private lemma example1_I0_max {y z v : ℝ} (hy1 : y < 1) (hz0 : 0 < z) (hzy : z < y)
    (hval : min (Real.log (10 * z)) (min 0 (Real.log (10 * (1 - z)))) +
      min (Real.log (1 + z - y)) (Real.log (2 * (y - z))) = v)
    (hle : ∀ s, 0 < s → s < y → min (Real.log (10 * s)) (min 0 (Real.log (10 * (1 - s)))) +
      min (Real.log (1 + s - y)) (Real.log (2 * (y - s))) ≤ v) :
    intervalMaxEReal (fun _ : Fin 1 ↦ example1Kernel) example1Field (fun _ ↦ y) 0 =
      (v : EReal) := by
  have hsum : ∀ s, 0 < s → s < y → sumTranslates (fun _ : Fin 1 ↦ example1Kernel) example1Field
      (fun _ ↦ y) s = (((min (Real.log (10 * s)) (min 0 (Real.log (10 * (1 - s)))) +
        min (Real.log (1 + s - y)) (Real.log (2 * (y - s))) : ℝ) : EReal)) := fun s hs0 hsy ↦ by
    have hshift : 1 + s - y ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hper := example1Kernel_sub_one hshift
    rw [show 1 + s - y - 1 = s - y by ring, example1Kernel_eq_min_pos hshift,
      show 2 * (1 - (1 + s - y)) = 2 * (y - s) by ring] at hper
    rw [sumTranslates_fin1, example1Field_apply, ite_eq_left ⟨hs0, hsy.trans hy1⟩,
      kernelExt_of_mem_Ioo_neg ⟨by linarith, by linarith⟩, hper, ← EReal.coe_add]
  refine intervalMaxEReal_eq_coe_of_isGreatest (z := z)
    (by rw [nodeInterval_zero_fin1]; exact ⟨hz0.le, hzy.le⟩) (by rw [hsum z hz0 hzy, hval])
    fun t ht ↦ ?_
  rw [nodeInterval_zero_fin1] at ht; rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · rw [sumTranslates_fin1, example1Field_apply, ite_eq_right (by simp), EReal.bot_add]
    exact bot_le
  · rcases eq_or_lt_of_le ht.2 with heq | hty
    · rw [heq, sumTranslates_fin1, sub_self, isSingularKernel_example1Kernel.kernelExt_zero,
        EReal.add_bot]; exact bot_le
    · rw [hsum t ht0 hty, EReal.coe_le_coe_iff]; exact hle t ht0 hty

private lemma example1_I1_max {y z v : ℝ} (hy0 : 0 < y) (hyz : y < z) (hz1 : z < 1)
    (hval : min (Real.log (10 * z)) (min 0 (Real.log (10 * (1 - z)))) +
      min (Real.log (z - y)) (Real.log (2 * (1 + y - z))) = v)
    (hle : ∀ s, y < s → s < 1 → min (Real.log (10 * s)) (min 0 (Real.log (10 * (1 - s)))) +
      min (Real.log (s - y)) (Real.log (2 * (1 + y - s))) ≤ v) :
    intervalMaxEReal (fun _ : Fin 1 ↦ example1Kernel) example1Field (fun _ ↦ y) 1 =
      (v : EReal) := by
  have hsum : ∀ s, y < s → s < 1 → sumTranslates (fun _ : Fin 1 ↦ example1Kernel) example1Field
      (fun _ ↦ y) s = (((min (Real.log (10 * s)) (min 0 (Real.log (10 * (1 - s)))) +
        min (Real.log (s - y)) (Real.log (2 * (1 + y - s))) : ℝ) : EReal)) := fun s hys hs1 ↦ by
    have hsub : s - y ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    rw [sumTranslates_fin1, example1Field_apply, ite_eq_left ⟨hy0.trans hys, hs1⟩,
      kernelExt_of_mem_Ioo_pos hsub, example1Kernel_eq_min_pos hsub,
      show 2 * (1 - (s - y)) = 2 * (1 + y - s) by ring, ← EReal.coe_add]
  refine intervalMaxEReal_eq_coe_of_isGreatest (z := z)
    (by rw [nodeInterval_one_fin1]; exact ⟨hyz.le, hz1.le⟩) (by rw [hsum z hyz hz1, hval])
    fun t ht ↦ ?_
  rw [nodeInterval_one_fin1] at ht; rcases eq_or_lt_of_le ht.1 with heq | hyt
  · rw [← heq, sumTranslates_fin1, sub_self, isSingularKernel_example1Kernel.kernelExt_zero,
      EReal.add_bot]; exact bot_le
  · rcases eq_or_lt_of_le ht.2 with rfl | ht1
    · rw [sumTranslates_fin1, example1Field_apply, ite_eq_right (by simp), EReal.bot_add]
      exact bot_le
    · rw [hsum t hyt ht1, EReal.coe_le_coe_iff]; exact hle t hyt ht1

/-- Explicit piecewise formula for `intervalMaxEReal` on `I_0 = [0, y]` in Example 8.1. -/
theorem intervalMaxEReal_example1_zero {y : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    intervalMaxEReal (fun _ : Fin 1 ↦ example1Kernel) example1Field (fun _ ↦ y) 0 =
      (((if y ≤ 1 / 5 then Real.log (5 * y ^ 2) else if y ≤ 13 / 30 then
        Real.log (2 * (y - 1 / 10)) else Real.log (2 / 3) : ℝ) : EReal)) := by
  obtain ⟨hy0, hy1⟩ := hy; by_cases h15 : y ≤ 1 / 5
  · rw [ite_eq_left h15]
    refine example1_I0_max hy1 (z := y / 2) (by linarith) (by linarith) ?_ fun s hs0 hsy ↦ ?_
    · rw [min_eq_left (Real.log_nonneg (by linarith)),
        min_eq_left (Real.log_nonpos (by positivity) (by linarith)),
        min_eq_right (Real.log_le_log (by linarith) (by linarith)),
        ← Real.log_mul (by positivity) (by linarith)]; exact congrArg Real.log (by ring)
    · linarith [log_mul_le_log (a := 10 * s) (b := 2 * (y - s)) (c := 5 * y ^ 2) (by positivity)
        (by linarith) (by nlinarith [sq_nonneg (s - y / 2)]),
        min_le_left (Real.log (10 * s)) (min 0 (Real.log (10 * (1 - s)))),
        min_le_right (Real.log (1 + s - y)) (Real.log (2 * (y - s)))]
  · rw [ite_eq_right h15]; have hgt15 : 1 / 5 < y := lt_of_not_ge h15
    by_cases h1330 : y ≤ 13 / 30
    · rw [ite_eq_left h1330]
      refine example1_I0_max hy1 (z := 1 / 10) (by norm_num) (by linarith) ?_ fun s hs0 hsy ↦ ?_
      · rw [show (10 : ℝ) * (1 / 10) = 1 by norm_num, Real.log_one,
          min_eq_left (Real.log_nonneg (by norm_num)), min_self,
          min_eq_right (Real.log_le_log (by linarith) (by linarith)), zero_add]
      · rcases le_total s (1 / 10) with hs10 | hs10
        · linarith [log_mul_le_log (a := 10 * s) (b := 2 * (y - s)) (c := 2 * (y - 1 / 10))
            (by positivity) (by linarith) (by nlinarith),
            min_le_left (Real.log (10 * s)) (min 0 (Real.log (10 * (1 - s)))),
            min_le_right (Real.log (1 + s - y)) (Real.log (2 * (y - s)))]
        · linarith [(min_le_right (Real.log (10 * s)) (min 0 (Real.log (10 * (1 - s))))).trans
            (min_le_left 0 _), (min_le_right (Real.log (1 + s - y)) (Real.log (2 * (y - s)))).trans
            (Real.log_le_log (y := 2 * (y - 1 / 10)) (by linarith) (by linarith))]
    · rw [ite_eq_right h1330]; have hgt1330 : 13 / 30 < y := lt_of_not_ge h1330
      refine example1_I0_max hy1 (z := y - 1 / 3) (by linarith) (by linarith) ?_ fun s hs0 hsy ↦ ?_
      · rw [min_eq_left (Real.log_nonneg (by linarith)),
          min_eq_right (Real.log_nonneg (by linarith)), show 1 + (y - 1 / 3) - y = 2 / 3 by ring,
          show 2 * (y - (y - 1 / 3)) = 2 / 3 by ring, min_self, zero_add]
      · have h1 := (min_le_right (Real.log (10 * s)) (min 0 (Real.log (10 * (1 - s))))).trans
          (min_le_left 0 _)
        rcases le_total s (y - 1 / 3) with hs | hs
        · linarith [(min_le_left (Real.log (1 + s - y)) (Real.log (2 * (y - s)))).trans
            (Real.log_le_log (y := 2 / 3) (by linarith) (by linarith))]
        · linarith [(min_le_right (Real.log (1 + s - y)) (Real.log (2 * (y - s)))).trans
            (Real.log_le_log (y := 2 / 3) (by linarith) (by linarith))]

/-- Explicit piecewise formula for `m_0(y)` on `(0, 1)` in Example 8.1 (`example:notcont`). -/
theorem intervalMax_example1_zero {y : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    intervalMax (fun _ : Fin 1 ↦ example1Kernel) example1Field (fun _ ↦ y) 0 =
      if y ≤ 1 / 5 then Real.log (5 * y ^ 2)
      else if y ≤ 13 / 30 then Real.log (2 * (y - 1 / 10)) else Real.log (2 / 3) := by
  rw [intervalMax_apply, intervalMaxEReal_example1_zero hy, EReal.toReal_coe]

/-- Explicit piecewise formula for `intervalMaxEReal` on `I_1 = [y, 1]` in Example 8.1. -/
theorem intervalMaxEReal_example1_one {y : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    intervalMaxEReal (fun _ : Fin 1 ↦ example1Kernel) example1Field (fun _ ↦ y) 1 =
      (((if y < 7 / 30 then Real.log (2 / 3) else if y < 4 / 5 then Real.log (9 / 10 - y)
        else Real.log (5 * (1 - y) ^ 2 / 2) : ℝ) : EReal)) := by
  obtain ⟨hy0, hy1⟩ := hy; by_cases h730 : y < 7 / 30
  · rw [ite_eq_left h730]
    refine example1_I1_max hy0 (z := y + 2 / 3) (by linarith) (by linarith) ?_ fun s hys hs1 ↦ ?_
    · rw [min_eq_left (Real.log_nonneg (by linarith)),
        min_eq_right (Real.log_nonneg (by linarith)), show y + 2 / 3 - y = 2 / 3 by ring,
        show 2 * (1 + y - (y + 2 / 3)) = 2 / 3 by ring, min_self, zero_add]
    · have h1 := (min_le_right (Real.log (10 * s)) (min 0 (Real.log (10 * (1 - s))))).trans
        (min_le_left 0 _)
      rcases le_total s (y + 2 / 3) with hs | hs
      · linarith [(min_le_left (Real.log (s - y)) (Real.log (2 * (1 + y - s)))).trans
          (Real.log_le_log (y := 2 / 3) (by linarith) (by linarith))]
      · linarith [(min_le_right (Real.log (s - y)) (Real.log (2 * (1 + y - s)))).trans
          (Real.log_le_log (y := 2 / 3) (by linarith) (by linarith))]
  · rw [ite_eq_right h730]; have hge730 : 7 / 30 ≤ y := le_of_not_gt h730
    by_cases h45 : y < 4 / 5
    · rw [ite_eq_left h45]
      refine example1_I1_max hy0 (z := 9 / 10) (by linarith) (by norm_num) ?_ fun s hys hs1 ↦ ?_
      · rw [show (10 : ℝ) * (1 - (9 / 10 : ℝ)) = 1 by norm_num, Real.log_one, min_self,
          min_eq_right (Real.log_nonneg (by norm_num)),
          min_eq_left (Real.log_le_log (by linarith) (by linarith)), zero_add]
      · rcases le_total s (9 / 10) with hs9 | hs9
        · linarith [(min_le_right (Real.log (10 * s)) (min 0 (Real.log (10 * (1 - s))))).trans
            (min_le_left 0 _), (min_le_left (Real.log (s - y)) (Real.log (2 * (1 + y - s)))).trans
            (Real.log_le_log (y := 9 / 10 - y) (by linarith) (by linarith))]
        · linarith [(min_le_right (Real.log (10 * s)) (min 0 (Real.log (10 * (1 - s))))).trans
            (min_le_right 0 _), log_mul_le_log (a := 10 * (1 - s)) (b := s - y) (c := 9 / 10 - y)
            (by linarith) (by linarith) (by nlinarith),
            min_le_left (Real.log (s - y)) (Real.log (2 * (1 + y - s)))]
    · rw [ite_eq_right h45]; have hge45 : 4 / 5 ≤ y := le_of_not_gt h45
      refine example1_I1_max hy0 (z := (y + 1) / 2) (by linarith) (by linarith) ?_
        fun s hys hs1 ↦ ?_
      · rw [min_eq_right (Real.log_nonpos (by linarith) (by linarith)),
          min_eq_right (Real.log_le_log (by linarith) (by linarith)),
          min_eq_left (Real.log_le_log (by linarith) (by linarith)),
          ← Real.log_mul (by linarith) (by linarith)]; exact congrArg Real.log (by ring)
      · linarith [(min_le_right (Real.log (10 * s)) (min 0 (Real.log (10 * (1 - s))))).trans
          (min_le_right 0 _), log_mul_le_log (a := 10 * (1 - s)) (b := s - y)
          (c := 5 * (1 - y) ^ 2 / 2) (by linarith) (by linarith)
          (by nlinarith [sq_nonneg (s - (y + 1) / 2)]),
          min_le_left (Real.log (s - y)) (Real.log (2 * (1 + y - s)))]

/-- Explicit piecewise formula for `m_1(y)` on `(0, 1)` in Example 8.1 (`example:notcont`). -/
theorem intervalMax_example1_one {y : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    intervalMax (fun _ : Fin 1 ↦ example1Kernel) example1Field (fun _ ↦ y) 1 =
      if y < 7 / 30 then Real.log (2 / 3)
      else if y < 4 / 5 then Real.log (9 / 10 - y) else Real.log (5 * (1 - y) ^ 2 / 2) := by
  rw [intervalMax_apply, intervalMaxEReal_example1_one hy, EReal.toReal_coe]

/-- In Example 8.1, `m_0` is differentiable at `y = 7 / 30` (with derivative `15 / 2`). -/
theorem differentiableAt_intervalMax_example1_zero :
    DifferentiableAt ℝ
      (fun y : ℝ ↦ intervalMax (fun _ : Fin 1 ↦ example1Kernel) example1Field (fun _ ↦ y) 0)
      (7 / 30) := by
  have hd : HasDerivAt (fun y : ℝ ↦ Real.log (2 * (y - 1 / 10))) (15 / 2) (7 / 30) := by
    have hlin : HasDerivAt (fun y : ℝ ↦ 2 * (y - 1 / 10)) 2 (7 / 30) := by
      simpa using ((hasDerivAt_id (7 / 30 : ℝ)).sub_const (1 / 10 : ℝ)).const_mul (2 : ℝ)
    convert hlin.log (by norm_num) using 1; norm_num
  refine (hd.congr_of_eventuallyEq ?_).differentiableAt
  filter_upwards [Ioo_mem_nhds (by norm_num : (1 / 5 : ℝ) < 7 / 30)
    (by norm_num : (7 / 30 : ℝ) < 13 / 30)] with y hy
  rw [intervalMax_example1_zero ⟨by linarith [hy.1], by linarith [hy.2]⟩,
    ite_eq_right (not_le_of_gt hy.1), ite_eq_left hy.2.le]

/-- Left-hand derivative of `m_1` at `7 / 30` in Example 8.1 equals `0`. -/
theorem leftDeriv_intervalMax_example1_one :
    leftDeriv (fun y ↦ intervalMax (fun _ : Fin 1 ↦ example1Kernel) example1Field (fun _ ↦ y) 1)
      (7 / 30) = 0 := by
  have hval : intervalMax (fun _ : Fin 1 ↦ example1Kernel) example1Field (fun _ ↦ (7 / 30 : ℝ)) 1 =
      Real.log (2 / 3) := by
    rw [intervalMax_example1_one (by norm_num), ite_eq_right (by norm_num),
      ite_eq_left (by norm_num)]; exact congrArg Real.log (by norm_num)
  have heq : (fun y ↦ intervalMax (fun _ : Fin 1 ↦ example1Kernel) example1Field (fun _ ↦ y) 1)
      =ᶠ[𝓝[<] (7 / 30)] (fun _ : ℝ ↦ Real.log (2 / 3)) := by
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 7 / 30)] with y hy
    rw [intervalMax_example1_one ⟨hy.1, by linarith [hy.2]⟩, ite_eq_left hy.2]
  rw [leftDeriv_apply, ((hasDerivWithinAt_const (7 / 30 : ℝ) (Set.Iio (7 / 30))
    (Real.log (2 / 3))).congr_of_eventuallyEq heq hval).derivWithin (uniqueDiffWithinAt_Iio _)]

/-- Right-hand derivative of `m_1` at `7 / 30` in Example 8.1 equals `-3 / 2`. -/
theorem rightDeriv_intervalMax_example1_one :
    rightDeriv (fun y ↦ intervalMax (fun _ : Fin 1 ↦ example1Kernel) example1Field (fun _ ↦ y) 1)
      (7 / 30) = -3 / 2 := by
  have hlog : HasDerivAt (fun y : ℝ ↦ Real.log (9 / 10 - y)) (-3 / 2) (7 / 30) := by
    have hlin : HasDerivAt (fun y : ℝ ↦ 9 / 10 - y) (-1) (7 / 30) := by
      simpa using (hasDerivAt_id (7 / 30 : ℝ)).const_sub (9 / 10 : ℝ)
    convert hlin.log (by norm_num) using 1; norm_num
  have hval : intervalMax (fun _ : Fin 1 ↦ example1Kernel) example1Field (fun _ ↦ (7 / 30 : ℝ)) 1 =
      Real.log (9 / 10 - (7 / 30 : ℝ)) := by
    rw [intervalMax_example1_one (by norm_num), ite_eq_right (by norm_num),
      ite_eq_left (by norm_num)]
  have heq : (fun y ↦ intervalMax (fun _ : Fin 1 ↦ example1Kernel) example1Field (fun _ ↦ y) 1)
      =ᶠ[𝓝[>] (7 / 30)] (fun y : ℝ ↦ Real.log (9 / 10 - y)) := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (7 / 30 : ℝ) < 4 / 5)] with y hy
    rw [intervalMax_example1_one ⟨by linarith [hy.1], by linarith [hy.2]⟩,
      ite_eq_right (not_lt_of_ge hy.1.le), ite_eq_left hy.2]
  rw [rightDeriv_apply,
    (hlog.hasDerivWithinAt.congr_of_eventuallyEq heq hval).derivWithin (uniqueDiffWithinAt_Ioi _)]

/-- In Example 8.1, `m_1` is not differentiable at `y = 7 / 30`. -/
theorem not_differentiableAt_intervalMax_example1_one :
    ¬ DifferentiableAt ℝ
      (fun y : ℝ ↦ intervalMax (fun _ : Fin 1 ↦ example1Kernel) example1Field (fun _ ↦ y) 1)
      (7 / 30) := fun hd ↦ by
  have hl := leftDeriv_eq_deriv_of_differentiableAt hd
  have hr := rightDeriv_eq_deriv_of_differentiableAt hd
  rw [leftDeriv_intervalMax_example1_one] at hl; rw [rightDeriv_intervalMax_example1_one] at hr
  linarith

/-- In Example 8.1, the scalar difference map `y ↦ Φ(y)` is not differentiable at `y = 7 / 30`. -/
theorem not_differentiableAt_diffFun_example1_real :
    ¬ DifferentiableAt ℝ
      (fun y : ℝ ↦ diffFun (fun _ : Fin 1 ↦ example1Kernel) example1Field (fun _ ↦ y) 0)
      (7 / 30) := fun hd ↦
  not_differentiableAt_intervalMax_example1_one <|
    (show (fun y ↦ diffFun (fun _ : Fin 1 ↦ example1Kernel) example1Field (fun _ ↦ y) 0 +
        intervalMax (fun _ : Fin 1 ↦ example1Kernel) example1Field (fun _ ↦ y) 0) =
      (fun y ↦ intervalMax (fun _ : Fin 1 ↦ example1Kernel) example1Field (fun _ ↦ y) 1) by
      ext y; rw [diffFun_apply]; simp) ▸ hd.add differentiableAt_intervalMax_example1_zero

/-- In Example 8.1, `diffFun` as a map `(Fin 1 → ℝ) → (Fin 1 → ℝ)` is not differentiable at
`fun _ ↦ 7 / 30`. -/
theorem not_differentiableAt_diffFun_example1 :
    ¬ DifferentiableAt ℝ (diffFun (fun _ : Fin 1 ↦ example1Kernel) example1Field)
      (fun _ : Fin 1 ↦ (7 / 30 : ℝ)) := fun hd ↦ by
  let embed : ℝ →L[ℝ] (Fin 1 → ℝ) := ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.id ℝ ℝ
  let proj0 : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  have hemb : embed (7 / 30) = (fun _ : Fin 1 ↦ (7 / 30 : ℝ)) := by ext; simp [embed]
  have hd' : DifferentiableAt ℝ (diffFun (fun _ : Fin 1 ↦ example1Kernel) example1Field)
      (embed (7 / 30)) := hemb.symm ▸ hd
  have hcomp := proj0.differentiableAt.comp (7 / 30) (hd'.comp (7 / 30) embed.differentiableAt)
  exact not_differentiableAt_diffFun_example1_real
    (by simpa [Function.comp_def, embed, proj0] using hcomp)

private lemma example1_log_seg_bounds {u v c k lo : ℝ} (hc : 0 < c) (hu : 0 < u) (huv : u ≤ v)
    (hk : 0 < k) (hlo : lo * v ≤ k) (hhi : k * c ≤ 2 * u) :
    lo * (v - u) ≤ k * (Real.log v - Real.log u) ∧
      k * (Real.log v - Real.log u) ≤ (2 / c) * (v - u) := by
  obtain ⟨hl, hh⟩ := log_sub_log_bounds hu huv
  have hv : 0 < v := hu.trans_le huv; have hc0 : c ≠ 0 := hc.ne'
  refine ⟨?_, ?_⟩
  · have : lo * (v - u) ≤ k * ((v - u) / v) := by rw [← mul_div_assoc, le_div_iff₀ hv]; nlinarith
    nlinarith
  · have : k * ((v - u) / u) ≤ (2 / c) * (v - u) := by
      rw [← mul_div_assoc, div_le_iff₀ hu]
      calc k * (v - u) = (1 / c) * (k * c * (v - u)) := by field_simp
        _ ≤ (1 / c) * (2 * u * (v - u)) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hhi (sub_nonneg.mpr huv)) (by positivity)
        _ = (2 / c) * (v - u) * u := by ring
    nlinarith

private lemma example1_piecewise_bounds {f : ℝ → ℝ} {c q lo C₁ C₂ : ℝ} (hc : 0 < c)
    (hlo0 : 0 ≤ lo) (hlo1 : lo * (1 / 5) ≤ 2) (hlo2 : lo * (q - 1 / 10) ≤ 1)
    (hf1 : ∀ z, 0 < z → z ≤ 1 / 5 → f z = C₁ + 2 * Real.log z)
    (hf2 : ∀ z, 1 / 5 ≤ z → z ≤ q → f z = C₂ + Real.log (z - 1 / 10))
    (hf3 : ∀ z, q ≤ z → z < 1 → f z = Real.log (2 / 3))
    {u v : ℝ} (hcu : c ≤ u) (huv : u ≤ v) (hv1 : v < 1) :
    (v ≤ q → lo * (v - u) ≤ f v - f u) ∧ 0 ≤ f v - f u ∧ f v - f u ≤ (2 / c) * (v - u) := by
  have hs1 : ∀ x y, c ≤ x → x ≤ y → y ≤ 1 / 5 →
      lo * (y - x) ≤ f y - f x ∧ f y - f x ≤ (2 / c) * (y - x) := fun x y hcx hxy hy15 ↦ by
    have hx0 : 0 < x := hc.trans_le hcx
    rw [hf1 y (hx0.trans_le hxy) hy15, hf1 x hx0 (hxy.trans hy15),
      show C₁ + 2 * Real.log y - (C₁ + 2 * Real.log x) = 2 * (Real.log y - Real.log x) by ring]
    exact example1_log_seg_bounds hc hx0 hxy (by norm_num) (by nlinarith) (by linarith)
  have hs2 : ∀ x y, c ≤ x → 1 / 5 ≤ x → x ≤ y → y ≤ q →
      lo * (y - x) ≤ f y - f x ∧ f y - f x ≤ (2 / c) * (y - x) := fun x y hcx hx15 hxy hyq ↦ by
    rw [hf2 y (hx15.trans hxy) hyq, hf2 x hx15 (hxy.trans hyq), show C₂ + Real.log (y - 1 / 10) -
      (C₂ + Real.log (x - 1 / 10)) = 1 * (Real.log (y - 1 / 10) - Real.log (x - 1 / 10)) by ring]
    simpa [show (y - 1 / 10) - (x - 1 / 10) = y - x by ring] using
      example1_log_seg_bounds hc (u := x - 1 / 10) (v := y - 1 / 10) (k := 1) (lo := lo)
        (by linarith) (by linarith) one_pos (by nlinarith) (by linarith)
  have h12 : ∀ x y, c ≤ x → x ≤ y → y ≤ q →
      lo * (y - x) ≤ f y - f x ∧ f y - f x ≤ (2 / c) * (y - x) := fun x y hcx hxy hyq ↦ by
    by_cases hyp : y ≤ 1 / 5
    · exact hs1 x y hcx hxy hyp
    · by_cases hxp : 1 / 5 ≤ x
      · exact hs2 x y hcx hxp hxy hyq
      · obtain ⟨hl1, hh1⟩ := hs1 x (1 / 5) hcx (by linarith) le_rfl
        obtain ⟨hl2, hh2⟩ := hs2 (1 / 5) y (by linarith) le_rfl (by linarith) hyq
        exact ⟨by linarith, by linarith⟩
  by_cases hvq : v ≤ q
  · obtain ⟨hl, hh⟩ := h12 u v hcu huv hvq
    exact ⟨fun _ ↦ hl, (mul_nonneg hlo0 (sub_nonneg.mpr huv)).trans hl, hh⟩
  · refine ⟨fun h ↦ absurd h hvq, ?_⟩
    by_cases huq : q ≤ u
    · rw [hf3 v (le_of_not_ge hvq) hv1, hf3 u huq (huv.trans_lt hv1), sub_self]
      exact ⟨le_rfl, mul_nonneg (by positivity) (sub_nonneg.mpr huv)⟩
    · obtain ⟨hl1, hh1⟩ := h12 u q hcu (by linarith) le_rfl
      rw [hf3 v (le_of_not_ge hvq) hv1, ← hf3 q le_rfl ((lt_of_not_ge hvq).trans hv1)]
      exact ⟨(mul_nonneg hlo0 (by linarith)).trans hl1,
        hh1.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))⟩

private lemma example1_m0_two_sided_bounds {a u v : ℝ} (ha : 0 < a) (hau : a ≤ u)
    (huv : u ≤ v) (hv1 : v < 1) :
    let m0 := fun y : ℝ ↦
      intervalMax (fun _ : Fin 1 ↦ example1Kernel) example1Field (fun _ ↦ y) 0
    (v ≤ 13 / 30 → 3 * (v - u) ≤ m0 v - m0 u) ∧
      0 ≤ m0 v - m0 u ∧ m0 v - m0 u ≤ (2 / a) * (v - u) := by
  intro m0
  refine example1_piecewise_bounds (f := m0) (c := a) (q := 13 / 30) (lo := 3)
    (C₁ := Real.log 5) (C₂ := Real.log 2) ha (by norm_num) (by norm_num) (by norm_num)
    ?_ ?_ ?_ hau huv hv1
  · intro z hz0 hz15; dsimp only [m0]
    rw [intervalMax_example1_zero ⟨hz0, by linarith⟩, ite_eq_left hz15,
      Real.log_mul (by norm_num) (pow_ne_zero 2 hz0.ne'), Real.log_pow]
    push_cast; rfl
  · intro z hz15 hz13; dsimp only [m0]
    rw [intervalMax_example1_zero ⟨by linarith, by linarith⟩,
      ← Real.log_mul (by norm_num) (by linarith)]
    rcases eq_or_lt_of_le hz15 with rfl | hgt
    · rw [ite_eq_left le_rfl]; exact congrArg Real.log (by norm_num)
    · rw [ite_eq_right (not_le_of_gt hgt), ite_eq_left hz13]
  · intro z hz13 hz1; dsimp only [m0]
    rw [intervalMax_example1_zero ⟨by linarith, hz1⟩, ite_eq_right (by linarith)]
    rcases eq_or_lt_of_le hz13 with rfl | hgt
    · rw [ite_eq_left le_rfl]; exact congrArg Real.log (by norm_num)
    · rw [ite_eq_right (not_le_of_gt hgt)]

private lemma example1_m1_two_sided_bounds {u v b : ℝ} (hu0 : 0 < u) (huv : u ≤ v)
    (hvb : v ≤ b) (hb1 : b < 1) :
    let m1 := fun y : ℝ ↦
      intervalMax (fun _ : Fin 1 ↦ example1Kernel) example1Field (fun _ ↦ y) 1
    (7 / 30 ≤ u → (3 / 2) * (v - u) ≤ m1 u - m1 v) ∧
      0 ≤ m1 u - m1 v ∧ m1 u - m1 v ≤ (2 / (1 - b)) * (v - u) := by
  intro m1
  have h := example1_piecewise_bounds (f := fun z : ℝ ↦ m1 (1 - z)) (c := 1 - b) (q := 23 / 30)
    (lo := 3 / 2) (C₁ := Real.log (5 / 2)) (C₂ := 0) (u := 1 - v) (v := 1 - u) (sub_pos.mpr hb1)
    (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ (by linarith) (by linarith) (by linarith)
  · simp only [sub_sub_cancel] at h
    exact ⟨fun hu7 ↦ by linarith [h.1 (by linarith)], h.2.1, by linarith [h.2.2]⟩
  · intro z hz0 hz15; dsimp only [m1]
    rw [intervalMax_example1_one ⟨by linarith, by linarith⟩, ite_eq_right (by linarith),
      ite_eq_right (by linarith), show 5 * (1 - (1 - z)) ^ 2 / 2 = (5 / 2 : ℝ) * z ^ 2 by ring,
      Real.log_mul (by norm_num) (pow_ne_zero 2 hz0.ne'), Real.log_pow]
    push_cast; rfl
  · intro z hz15 hz23; dsimp only [m1]
    rw [intervalMax_example1_one ⟨by linarith, by linarith⟩, ite_eq_right (by linarith), zero_add]
    rcases eq_or_lt_of_le hz15 with rfl | hgt
    · rw [ite_eq_right (by norm_num)]; exact congrArg Real.log (by norm_num)
    · rw [ite_eq_left (by linarith)]; exact congrArg Real.log (by ring)
  · intro z hz23 hz1; dsimp only [m1]; rw [intervalMax_example1_one ⟨by linarith, by linarith⟩]
    rcases eq_or_lt_of_le hz23 with rfl | hgt
    · rw [ite_eq_right (by norm_num), ite_eq_left (by norm_num)]
      exact congrArg Real.log (by norm_num)
    · rw [ite_eq_left (by linarith)]

private lemma example1_dist_ordered {a b : ℝ} {x z : Fin 1 → ℝ} (ha : 0 < a) (hb : b < 1)
    (hx : x 0 ∈ Set.Icc a b) (hz : z 0 ∈ Set.Icc a b) (hle : x 0 ≤ z 0) :
    (3 / 2) * dist x z ≤
        dist (diffFun (fun _ : Fin 1 ↦ example1Kernel) example1Field x)
          (diffFun (fun _ : Fin 1 ↦ example1Kernel) example1Field z) ∧
      dist (diffFun (fun _ : Fin 1 ↦ example1Kernel) example1Field x)
        (diffFun (fun _ : Fin 1 ↦ example1Kernel) example1Field z) ≤
        (2 / a + 2 / (1 - b)) * dist x z := by
  let φ : ℝ → ℝ := fun y ↦ diffFun (fun _ : Fin 1 ↦ example1Kernel) example1Field (fun _ ↦ y) 0
  have hrew : ∀ p q : ℝ, φ p - φ q =
      (intervalMax (fun _ : Fin 1 ↦ example1Kernel) example1Field (fun _ ↦ q) 0 -
        intervalMax (fun _ : Fin 1 ↦ example1Kernel) example1Field (fun _ ↦ p) 0) +
      (intervalMax (fun _ : Fin 1 ↦ example1Kernel) example1Field (fun _ ↦ p) 1 -
        intervalMax (fun _ : Fin 1 ↦ example1Kernel) example1Field (fun _ ↦ q) 1) := fun p q ↦ by
    dsimp only [φ]; rw [diffFun_apply, diffFun_apply]
    change (intervalMax _ _ _ 1 - intervalMax _ _ _ 0) -
      (intervalMax _ _ _ 1 - intervalMax _ _ _ 0) = _; ring
  obtain ⟨hm0_lo, hm0_nn, hm0_hi⟩ := example1_m0_two_sided_bounds ha hx.1 hle (hz.2.trans_lt hb)
  obtain ⟨hm1_lo, hm1_nn, hm1_hi⟩ := example1_m1_two_sided_bounds (ha.trans_le hx.1) hle hz.2 hb
  have hlo : (3 / 2) * (z 0 - x 0) ≤ φ (x 0) - φ (z 0) := by
    by_cases hv13 : z 0 ≤ 13 / 30
    · rw [hrew]; linarith [hm0_lo hv13]
    · by_cases hu7 : 7 / 30 ≤ x 0
      · rw [hrew]; linarith [hm1_lo hu7]
      · obtain ⟨h1, _, _⟩ := example1_m0_two_sided_bounds ha hx.1 (v := 7 / 30)
          (by linarith) (by norm_num)
        obtain ⟨_, h2, _⟩ := example1_m1_two_sided_bounds (ha.trans_le hx.1) (v := 7 / 30)
          (by linarith) le_rfl (by norm_num)
        obtain ⟨_, h3, _⟩ := example1_m0_two_sided_bounds (a := 7 / 30) (by norm_num) le_rfl
          (v := z 0) (by linarith) (hz.2.trans_lt hb)
        obtain ⟨h4, _, _⟩ := example1_m1_two_sided_bounds (u := 7 / 30) (v := z 0)
          (by norm_num) (by linarith) hz.2 hb
        rw [show φ (x 0) - φ (z 0) = (φ (x 0) - φ (7 / 30)) + (φ (7 / 30) - φ (z 0)) by ring,
          hrew (x 0) (7 / 30), hrew (7 / 30) (z 0)]
        linarith [h1 (by norm_num), h4 le_rfl]
  have hhi : φ (x 0) - φ (z 0) ≤ (2 / a + 2 / (1 - b)) * (z 0 - x 0) := by rw [hrew]; linarith
  have hxeq : x = fun _ : Fin 1 ↦ x 0 := funext fun i ↦ by fin_cases i; rfl
  have hzeq : z = fun _ : Fin 1 ↦ z 0 := funext fun i ↦ by fin_cases i; rfl
  dsimp only [φ] at hlo hhi; rw [← hxeq, ← hzeq] at hlo hhi
  have hdf := (mul_nonneg (by norm_num) (sub_nonneg.mpr hle)).trans hlo
  rw [dist_pi_fin1, dist_pi_fin1, dist_comm (x 0) (z 0), Real.dist_eq, Real.dist_eq,
    abs_of_nonneg (sub_nonneg.mpr hle), abs_of_nonneg hdf]
  exact ⟨hlo, hhi⟩

/-- Global `(2 / 3)`-antilipschitz bound for `diffFun` on `regularitySet` in Example 8.1. -/
theorem antilipschitzOnWith_diffFun_example1 :
    AntilipschitzOnWith (2 / 3) (diffFun (fun _ : Fin 1 ↦ example1Kernel) example1Field)
      (regularitySet (fun _ : Fin 1 ↦ example1Kernel) example1Field) := by
  rw [regularitySet_example1, antilipschitzOnWith_iff_le_mul_dist]; intro x hx z hz
  have hx01 := mem_openSimplex_one_iff.mp hx; have hz01 := mem_openSimplex_one_iff.mp hz
  rcases le_total (x 0) (z 0) with hle | hge
  · have h := (example1_dist_ordered hx01.1 hz01.2 ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle).1
    push_cast; linarith
  · have h := (example1_dist_ordered hz01.1 hx01.2 ⟨le_rfl, hge⟩ ⟨hge, le_rfl⟩ hge).1
    rw [dist_comm x z, dist_comm (diffFun _ _ x)]; push_cast; linarith

/-- On every compact subinterval `{x | x 0 ∈ [a, b]}` (`0 < a ≤ b < 1`), `diffFun` in Example 8.1
is bi-Lipschitz. -/
theorem biLipschitzOnWith_diffFun_example1_Icc {a b : ℝ} (ha : 0 < a) (hb : b < 1) :
    BiLipschitzOnWith (2 / 3) (Real.toNNReal (2 / a + 2 / (1 - b)))
      (diffFun (fun _ : Fin 1 ↦ example1Kernel) example1Field)
      {x : Fin 1 → ℝ | x 0 ∈ Set.Icc a b} := by
  have hsub : {x : Fin 1 → ℝ | x 0 ∈ Set.Icc a b} ⊆
      regularitySet (fun _ : Fin 1 ↦ example1Kernel) example1Field := by
    rw [regularitySet_example1]
    exact fun _ hx ↦ mem_openSimplex_one_iff.mpr ⟨ha.trans_le hx.1, hx.2.trans_lt hb⟩
  refine ⟨antilipschitzOnWith_diffFun_example1.mono hsub, lipschitzOnWith_iff_dist_le_mul.mpr ?_⟩
  intro x hx z hz
  rw [Real.coe_toNNReal _ (by have : 0 < 1 - b := sub_pos.mpr hb; positivity)]
  rcases le_total (x 0) (z 0) with hle | hge
  · exact (example1_dist_ordered ha hb hx hz hle).2
  · rw [dist_comm x z, dist_comm (diffFun _ _ x)]; exact (example1_dist_ordered ha hb hz hx hge).2

/-- Local bi-Lipschitz property of `diffFun` at every point of `regularitySet` in Example 8.1. -/
theorem exists_biLipschitzOnWith_ball_example1 {x : Fin 1 → ℝ}
    (hx : x ∈ regularitySet (fun _ : Fin 1 ↦ example1Kernel) example1Field) :
    ∃ r > 0, Metric.ball x r ⊆ regularitySet (fun _ : Fin 1 ↦ example1Kernel) example1Field ∧
      ∃ K₁ K₂ : ℝ≥0, BiLipschitzOnWith K₁ K₂
        (diffFun (fun _ : Fin 1 ↦ example1Kernel) example1Field) (Metric.ball x r) := by
  have hx01 : x 0 ∈ Set.Ioo (0 : ℝ) 1 := by
    rwa [regularitySet_example1, mem_openSimplex_one_iff] at hx
  let r : ℝ := min (x 0) (1 - x 0) / 2
  have hr : 0 < r := half_pos (lt_min hx01.1 (sub_pos.mpr hx01.2))
  have ha : 0 < x 0 - r := by dsimp only [r]; linarith [hx01.1, min_le_left (x 0) (1 - x 0)]
  have hb : x 0 + r < 1 := by dsimp only [r]; linarith [hx01.2, min_le_right (x 0) (1 - x 0)]
  have hball_sub : Metric.ball x r ⊆ {z : Fin 1 → ℝ | z 0 ∈ Set.Icc (x 0 - r) (x 0 + r)} := by
    intro z hz; rw [Metric.mem_ball, dist_pi_fin1, Real.dist_eq, abs_lt] at hz
    exact ⟨by linarith, by linarith⟩
  refine ⟨r, hr, fun z hz ↦ ?_, 2 / 3, Real.toNNReal (2 / (x 0 - r) + 2 / (1 - (x 0 + r))),
    (biLipschitzOnWith_diffFun_example1_Icc ha hb).mono hball_sub⟩
  rw [regularitySet_example1, mem_openSimplex_one_iff]
  exact ⟨ha.trans_le (hball_sub hz).1, (hball_sub hz).2.trans_lt hb⟩

/-- Continuity of `diffFun` on `regularitySet` in Example 8.1. -/
theorem continuousOn_diffFun_example1 :
    ContinuousOn (diffFun (fun _ : Fin 1 ↦ example1Kernel) example1Field)
      (regularitySet (fun _ : Fin 1 ↦ example1Kernel) example1Field) := fun x hx ↦ by
  obtain ⟨r, hr, _, _, _, hbi⟩ := exists_biLipschitzOnWith_ball_example1 hx
  exact (hbi.continuousOn.continuousAt (Metric.ball_mem_nhds x hr)).continuousWithinAt

/-- Bijectivity of `diffFun` from `regularitySet` onto `Fin 1 → ℝ` in Example 8.1. -/
theorem bijective_domRestrict_diffFun_example1 :
    Function.Bijective ((regularitySet (fun _ : Fin 1 ↦ example1Kernel) example1Field).domRestrict
      (diffFun (fun _ : Fin 1 ↦ example1Kernel) example1Field)) := by
  refine ⟨fun ⟨_, hx⟩ ⟨_, hz⟩ heq ↦ Subtype.ext
    (antilipschitzOnWith_diffFun_example1.injOn hx hz heq), fun w ↦ ?_⟩
  let φ : ℝ → ℝ := fun y ↦ diffFun (fun _ : Fin 1 ↦ example1Kernel) example1Field (fun _ ↦ y) 0
  have hcont_φ : ContinuousOn φ (Set.Ioo 0 1) := fun y hy ↦ by
    obtain ⟨r, hr, _, _, _, hbi⟩ := exists_biLipschitzOnWith_ball_example1
      (x := fun _ ↦ y) (by rw [regularitySet_example1, mem_openSimplex_one_iff]; exact hy)
    exact ((continuous_apply 0).continuousAt.comp_of_eq
      ((hbi.continuousOn.continuousAt (Metric.ball_mem_nhds _ hr)).comp_of_eq
        (continuous_pi fun _ ↦ continuous_id).continuousAt rfl) rfl).continuousWithinAt
  have htail : ∀ z : ℝ, let t := min (1 / 10) (Real.exp (-(max 0 z) - 2) / 10)
      0 < t ∧ t ≤ 1 / 10 ∧ 5 * t ^ 2 ≤ (2 / 3) * Real.exp (-z) := fun z ↦ by
    intro t; have ht0 : 0 < t := by positivity
    have ht1 : t ≤ 1 / 10 := min_le_left _ _; have ht2 := min_le_right (1 / 10)
      (Real.exp (-(max 0 z) - 2) / 10)
    have hexp := Real.exp_le_exp.mpr (show -(max 0 z) - 2 ≤ -z by linarith [le_max_right 0 z])
    exact ⟨ht0, ht1, by nlinarith [Real.exp_pos (-z)]⟩
  obtain ⟨hu_pos, hu_le10, h5u2⟩ := htail (w 0); obtain ⟨hd_pos, hd_le10, h5d2⟩ := htail (-w 0)
  set u : ℝ := min (1 / 10) (Real.exp (-(max 0 (w 0)) - 2) / 10)
  set d : ℝ := min (1 / 10) (Real.exp (-(max 0 (-w 0)) - 2) / 10)
  have hu01 : u ∈ Set.Ioo (0 : ℝ) 1 := ⟨hu_pos, by linarith⟩
  have hv01 : 1 - d ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hφu : w 0 ≤ φ u := by
    dsimp only [φ]; rw [diffFun_apply]; change w 0 ≤ intervalMax _ _ _ 1 - intervalMax _ _ _ 0
    rw [intervalMax_example1_one hu01, ite_eq_left (by linarith),
      intervalMax_example1_zero hu01, ite_eq_left (by linarith)]
    have hlog := Real.log_le_log (by positivity) h5u2
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at hlog; linarith
  have hφv : φ (1 - d) ≤ w 0 := by
    dsimp only [φ]; rw [diffFun_apply]; change intervalMax _ _ _ 1 - intervalMax _ _ _ 0 ≤ w 0
    rw [intervalMax_example1_one hv01, ite_eq_right (by linarith), ite_eq_right (by linarith),
      intervalMax_example1_zero hv01, ite_eq_right (by linarith), ite_eq_right (by linarith),
      show 1 - (1 - d) = d by ring]
    have hlog := Real.log_le_log (by positivity) (show 5 * d ^ 2 / 2 ≤ (2 / 3) * Real.exp (w 0) by
      rw [neg_neg] at h5d2; linarith [Real.exp_pos (w 0)])
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at hlog; linarith
  obtain ⟨y, hyuv, hyw⟩ := intermediate_value_Icc' (show u ≤ 1 - d by linarith)
    (hcont_φ.mono fun _ hs ↦ ⟨hu_pos.trans_le hs.1, hs.2.trans_lt hv01.2⟩) ⟨hφv, hφu⟩
  exact ⟨⟨fun _ ↦ y, by
      rw [regularitySet_example1, mem_openSimplex_one_iff]
      exact ⟨hu_pos.trans_le hyuv.1, hyuv.2.trans_lt hv01.2⟩⟩,
    funext fun i ↦ by fin_cases i; exact hyw⟩

/-- Homeomorphism constructed by restricting `diffFun` to `regularitySet` in Example 8.1. -/
noncomputable def example1Homeomorph :
    regularitySet (fun _ : Fin 1 ↦ example1Kernel) example1Field ≃ₜ (Fin 1 → ℝ) :=
  let e := Equiv.ofBijective _ bijective_domRestrict_diffFun_example1
  have hanti : AntilipschitzWith (2 / 3) e := antilipschitzWith_iff_le_mul_dist.mpr fun x z ↦
    antilipschitzOnWith_diffFun_example1.le_mul_dist x.2 z.2
  { toEquiv := e
    continuous_toFun := continuousOn_iff_continuous_domRestrict.mp continuousOn_diffFun_example1
    continuous_invFun := (hanti.to_rightInverse e.rightInverse_symm).continuous }

/-- Unapplied unfolding equation for `example1Homeomorph`. -/
theorem example1Homeomorph_def :
    (example1Homeomorph :
        regularitySet (fun _ : Fin 1 ↦ example1Kernel) example1Field → (Fin 1 → ℝ)) =
      fun x ↦ diffFun (fun _ : Fin 1 ↦ example1Kernel) example1Field x.1 := by rfl

@[simp, grind =]
theorem example1Homeomorph_apply
    (x : regularitySet (fun _ : Fin 1 ↦ example1Kernel) example1Field) :
    (example1Homeomorph x : Fin 1 → ℝ) =
      diffFun (fun _ : Fin 1 ↦ example1Kernel) example1Field x.1 := by rfl

/-! ### Example 8.2 (`example:non-cont`): Non-singular kernel (`K(t) = √|t|`) -/

/-- Step external `1`-field function `example2Field` (`0` on `[0, 1/2)`, `1` on `[1/2, 1]`, `⊥`
outside `[0, 1]`) from Example 8.2 (`example:non-cont`). -/
noncomputable def example2Field (t : ℝ) : EReal :=
  if t ∈ Set.Ico (0 : ℝ) (1 / 2) then 0 else if t ∈ Set.Icc (1 / 2 : ℝ) 1 then 1 else ⊥

/-- Unapplied unfolding equation for `example2Field`. -/
theorem example2Field_def : example2Field = fun t ↦
    if t ∈ Set.Ico (0 : ℝ) (1 / 2) then 0 else if t ∈ Set.Icc (1 / 2 : ℝ) 1 then 1 else ⊥ := by rfl

@[simp, grind =]
theorem example2Field_apply (t : ℝ) : example2Field t =
    if t ∈ Set.Ico (0 : ℝ) (1 / 2) then 0 else if t ∈ Set.Icc (1 / 2 : ℝ) 1 then 1 else ⊥ := by rfl

/-- Non-singular concave kernel `example2Kernel(t) = √|t|` from Example 8.2 (`example:non-cont`). -/
noncomputable def example2Kernel (t : ℝ) : ℝ := Real.sqrt |t|

/-- Unapplied unfolding equation for `example2Kernel`. -/
theorem example2Kernel_def : example2Kernel = fun t ↦ Real.sqrt |t| := by rfl

@[simp, grind =]
theorem example2Kernel_apply (t : ℝ) : example2Kernel t = Real.sqrt |t| := by rfl

/-- `example2Field` is an external `1`-field function. -/
theorem isFieldFunction_example2Field : IsFieldFunction 1 example2Field :=
  isFieldFunction_one_of_le (M := 1)
    (fun t _ ↦ by
      rw [example2Field_apply]; split_ifs
      exacts [EReal.coe_le_coe_iff.mpr zero_le_one, le_rfl, bot_le])
    (by rw [example2Field_apply, ite_eq_left (by norm_num)]; simp)
    (by rw [example2Field_apply, ite_eq_right (by norm_num), ite_eq_left (by norm_num)]
        exact EReal.coe_ne_bot 1)

private lemma continuous_coe_example2Kernel :
    Continuous (fun t : ℝ ↦ (example2Kernel t : EReal)) :=
  continuous_coe_real_ereal.comp (by rw [example2Kernel_def]; fun_prop)

private lemma limUnder_example2Kernel (c : ℝ) (s : Set ℝ) [NeBot (𝓝[s] c)] :
    limUnder (𝓝[s] c) (fun t : ℝ ↦ (example2Kernel t : EReal)) = (Real.sqrt |c| : EReal) :=
  (by simpa [example2Kernel_apply] using
    (continuous_coe_example2Kernel.tendsto c).mono_left nhdsWithin_le_nhds :
      Filter.Tendsto (fun t : ℝ ↦ (example2Kernel t : EReal)) (𝓝[s] c) (𝓝 _)).limUnder_eq

/-- `example2Kernel` is a kernel function (`IsKernelFunction`). -/
theorem isKernelFunction_example2Kernel : IsKernelFunction example2Kernel := by
  have hpos : StrictConcaveOn ℝ (Set.Ioo (0 : ℝ) 1) example2Kernel :=
    (Real.strictConcaveOn_sqrt.subset (fun _ (hx : _ ∈ Set.Ioo (0 : ℝ) 1) ↦ hx.1.le)
      (convex_Ioo 0 1)).congr fun _ hx ↦ by rw [example2Kernel_apply, abs_of_pos hx.1]
  have hneg : StrictConcaveOn ℝ (Set.Ioo (-1 : ℝ) 0) example2Kernel :=
    (strictConcaveOn_comp_affine Real.strictConcaveOn_sqrt (convex_Ioo (-1) 0) (m := -1) (c := 0)
      (by norm_num) (fun _ hx ↦ by change 0 ≤ -1 * _ + 0; linarith [hx.2])).congr fun _ hx ↦ by
        rw [example2Kernel_apply, abs_of_neg hx.2]; exact congrArg Real.sqrt (by ring)
  have h0 : Filter.Tendsto (fun t : ℝ ↦ (example2Kernel t : EReal)) (𝓝 0) (𝓝 0) := by
    simpa [example2Kernel_apply] using continuous_coe_example2Kernel.tendsto (0 : ℝ)
  exact (isKernelFunction_iff _).mpr ⟨hneg.concaveOn, hpos.concaveOn, 0,
    h0.mono_left nhdsWithin_le_nhds, h0.mono_left nhdsWithin_le_nhds⟩

/-- Value `kernelExt example2Kernel 0 = 0` witnessing non-singularity at `0`. -/
theorem kernelExt_example2Kernel_zero : kernelExt example2Kernel 0 = 0 := by
  rw [kernelExt_zero, limUnder_example2Kernel]; norm_num

/-- `example2Kernel` is not a singular kernel (`¬ IsSingularKernel example2Kernel`). -/
theorem not_isSingularKernel_example2Kernel : ¬ IsSingularKernel example2Kernel := by
  rw [isSingularKernel_iff]; rintro ⟨_, hbot⟩
  rw [kernelExt_example2Kernel_zero] at hbot; exact EReal.coe_ne_bot 0 hbot

private lemma kernelExt_example2Kernel_of_mem_Icc {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    kernelExt example2Kernel t = (Real.sqrt |t| : EReal) := by
  rcases eq_or_lt_of_le ht.1 with rfl | hgt_m1
  · rw [kernelExt_neg_one, limUnder_example2Kernel]
  · rcases eq_or_lt_of_le ht.2 with rfl | hlt_1
    · rw [kernelExt_one, limUnder_example2Kernel]
    · by_cases ht0 : t = 0
      · subst ht0; rw [kernelExt_example2Kernel_zero]; norm_num
      · rw [kernelExt_of_mem_Ioo_of_ne_zero ⟨hgt_m1, hlt_1⟩ ht0, example2Kernel_apply]

/-- Explicit formula for `intervalMaxEReal` on `I_0 = [0, y]` for `y ∈ [0, 1]` in Example 8.2. -/
theorem intervalMaxEReal_example2_zero {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    intervalMaxEReal (fun _ : Fin 1 ↦ example2Kernel) example2Field (fun _ ↦ y) 0 =
      (((if y < 1 / 2 then Real.sqrt y else Real.sqrt (y - 1 / 2) + 1 : ℝ) : EReal)) := by
  by_cases hy12 : y < 1 / 2
  · rw [ite_eq_left hy12]
    refine intervalMaxEReal_eq_coe_of_isGreatest (z := 0)
      (by rw [nodeInterval_zero_fin1]; exact ⟨le_rfl, hy.1⟩) ?_ fun t ht ↦ ?_
    · rw [sumTranslates_fin1, example2Field_apply, ite_eq_left ⟨le_rfl, by norm_num⟩,
        kernelExt_example2Kernel_of_mem_Icc ⟨by linarith [hy.2], by linarith [hy.1]⟩, zero_sub,
        abs_neg, abs_of_nonneg hy.1, zero_add]
    · rw [nodeInterval_zero_fin1] at ht
      rw [sumTranslates_fin1, example2Field_apply, ite_eq_left ⟨ht.1, ht.2.trans_lt hy12⟩,
        kernelExt_example2Kernel_of_mem_Icc ⟨by linarith [ht.1, hy.2], by linarith [ht.2, hy.1]⟩,
        zero_add, EReal.coe_le_coe_iff, abs_of_nonpos (by linarith [ht.2]), neg_sub]
      exact Real.sqrt_le_sqrt (by linarith [ht.1])
  · rw [ite_eq_right hy12]; have hge12 : 1 / 2 ≤ y := le_of_not_gt hy12
    refine intervalMaxEReal_eq_coe_of_isGreatest (z := 1 / 2)
      (by rw [nodeInterval_zero_fin1]; exact ⟨by norm_num, hge12⟩) ?_ fun t ht ↦ ?_
    · rw [sumTranslates_fin1, example2Field_apply, ite_eq_right (by norm_num),
        ite_eq_left ⟨le_rfl, by norm_num⟩,
        kernelExt_example2Kernel_of_mem_Icc ⟨by linarith [hy.2], by linarith⟩,
        abs_of_nonpos (by linarith), neg_sub, ← EReal.coe_one, ← EReal.coe_add, add_comm]
    · rw [nodeInterval_zero_fin1] at ht; rw [sumTranslates_fin1,
        kernelExt_example2Kernel_of_mem_Icc ⟨by linarith [ht.1, hy.2], by linarith [ht.2, hy.1]⟩,
        abs_of_nonpos (by linarith [ht.2]), neg_sub]
      by_cases ht12 : t < 1 / 2
      · rw [example2Field_apply, ite_eq_left ⟨ht.1, ht12⟩, zero_add, EReal.coe_le_coe_iff]
        have hsq_le : Real.sqrt (y - t) ≤ Real.sqrt (y - 1 / 2) + Real.sqrt (1 / 2 - t) := by
          rw [← sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity), Real.sq_sqrt (by linarith)]
          nlinarith [Real.sq_sqrt (show 0 ≤ y - 1 / 2 by linarith),
            Real.sq_sqrt (show 0 ≤ 1 / 2 - t by linarith),
            Real.sqrt_nonneg (y - 1 / 2), Real.sqrt_nonneg (1 / 2 - t)]
        linarith [Real.sqrt_le_one.mpr (show 1 / 2 - t ≤ 1 by linarith [ht.1])]
      · rw [example2Field_apply, ite_eq_right (fun h ↦ ht12 h.2),
          ite_eq_left ⟨le_of_not_gt ht12, ht.2.trans hy.2⟩,
          ← EReal.coe_one, ← EReal.coe_add, EReal.coe_le_coe_iff]
        linarith [Real.sqrt_le_sqrt (show y - t ≤ y - 1 / 2 by linarith)]

/-- Explicit formula for `m_0(y)` for all `y ∈ [0, 1]` in Example 8.2 (`example:non-cont`). -/
theorem intervalMax_example2_zero {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    intervalMax (fun _ : Fin 1 ↦ example2Kernel) example2Field (fun _ ↦ y) 0 =
      if y < 1 / 2 then Real.sqrt y else Real.sqrt (y - 1 / 2) + 1 := by
  rw [intervalMax_apply, intervalMaxEReal_example2_zero hy, EReal.toReal_coe]

/-- Explicit formula for `intervalMaxEReal` on `I_1 = [y, 1]` for `y ∈ [0, 1]` in Example 8.2. -/
theorem intervalMaxEReal_example2_one {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    intervalMaxEReal (fun _ : Fin 1 ↦ example2Kernel) example2Field (fun _ ↦ y) 1 =
      ((1 + Real.sqrt (1 - y) : ℝ) : EReal) := by
  refine intervalMaxEReal_eq_coe_of_isGreatest (z := 1)
    (by rw [nodeInterval_one_fin1]; exact ⟨hy.2, le_rfl⟩) ?_ fun t ht ↦ ?_
  · rw [sumTranslates_fin1, example2Field_apply, ite_eq_right (by norm_num),
      ite_eq_left (by norm_num),
      kernelExt_example2Kernel_of_mem_Icc ⟨by linarith [hy.2], by linarith [hy.1]⟩,
      abs_of_nonneg (by linarith [hy.2]), ← EReal.coe_one, ← EReal.coe_add]
  · rw [nodeInterval_one_fin1] at ht; rw [sumTranslates_fin1,
      kernelExt_example2Kernel_of_mem_Icc ⟨by linarith [ht.1, hy.2], by linarith [ht.2, hy.1]⟩,
      abs_of_nonneg (by linarith [ht.1]), EReal.coe_add, EReal.coe_one]
    have hJ : example2Field t ≤ (1 : EReal) := by
      rw [example2Field_apply]; split_ifs
      exacts [EReal.coe_le_coe_iff.mpr zero_le_one, le_rfl, bot_le]
    exact add_le_add hJ (EReal.coe_le_coe_iff.mpr (Real.sqrt_le_sqrt (by linarith [ht.2])))

/-- Explicit formula for `m_1(y)` for all `y ∈ [0, 1]` in Example 8.2 (`example:non-cont`). -/
theorem intervalMax_example2_one {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    intervalMax (fun _ : Fin 1 ↦ example2Kernel) example2Field (fun _ ↦ y) 1 =
      1 + Real.sqrt (1 - y) := by
  rw [intervalMax_apply, intervalMaxEReal_example2_one hy, EReal.toReal_coe]

/-- The regularity set of Example 8.2 is `openSimplex 1`. -/
theorem regularitySet_example2 :
    regularitySet (fun _ : Fin 1 ↦ example2Kernel) example2Field = openSimplex 1 := by
  ext y; rw [mem_regularitySet_iff, and_iff_left_iff_imp]; intro hy j
  have hy01 := Set.Ioo_subset_Icc_self (mem_openSimplex_one_iff.mp hy)
  rw [show y = fun _ : Fin 1 ↦ y 0 from funext fun i ↦ by fin_cases i; rfl]; fin_cases j
  · change intervalMaxEReal _ _ _ 0 ≠ ⊥
    rw [intervalMaxEReal_example2_zero hy01]; exact EReal.coe_ne_bot _
  · change intervalMaxEReal _ _ _ 1 ≠ ⊥
    rw [intervalMaxEReal_example2_one hy01]; exact EReal.coe_ne_bot _

/-- Explicit formula for `diffFun` on `[0, 1]` in Example 8.2. -/
theorem diffFun_example2 {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    diffFun (fun _ : Fin 1 ↦ example2Kernel) example2Field (fun _ ↦ y) 0 =
      if y < 1 / 2 then 1 + Real.sqrt (1 - y) - Real.sqrt y
      else Real.sqrt (1 - y) - Real.sqrt (y - 1 / 2) := by
  rw [diffFun_apply]; change intervalMax _ _ _ 1 - intervalMax _ _ _ 0 = _
  rw [intervalMax_example2_one hy, intervalMax_example2_zero hy]; split_ifs <;> ring

/-- Left-hand limit of `y ↦ Φ(y)` at `1 / 2` in Example 8.2 equals `1`. -/
theorem tendsto_diffFun_example2_half_left :
    Filter.Tendsto
      (fun y : ℝ ↦ diffFun (fun _ : Fin 1 ↦ example2Kernel) example2Field (fun _ ↦ y) 0)
      (𝓝[<] (1 / 2)) (𝓝 1) := by
  have hc : Continuous (fun y : ℝ ↦ 1 + Real.sqrt (1 - y) - Real.sqrt y) := by fun_prop
  have ht := (hc.tendsto (1 / 2 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Set.Iio (1 / 2)))
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, add_sub_cancel_right] at ht
  refine ht.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1 / 2)] with y hy
  rw [diffFun_example2 ⟨hy.1.le, by linarith [hy.2]⟩, ite_eq_left hy.2]

/-- Value of `Φ` at `y = 1 / 2` in Example 8.2 equals `√(1 / 2)`. -/
theorem diffFun_example2_half :
    diffFun (fun _ : Fin 1 ↦ example2Kernel) example2Field (fun _ ↦ (1 / 2 : ℝ)) 0 =
      Real.sqrt (1 / 2) := by
  rw [diffFun_example2 (by norm_num), ite_eq_right (lt_irrefl _)]; norm_num

/-- In Example 8.2, `diffFun` is discontinuous at `fun _ ↦ 1 / 2` on `regularitySet`. -/
theorem not_continuousWithinAt_diffFun_example2_half :
    ¬ ContinuousWithinAt (diffFun (fun _ : Fin 1 ↦ example2Kernel) example2Field)
      (regularitySet (fun _ : Fin 1 ↦ example2Kernel) example2Field)
      (fun _ : Fin 1 ↦ (1 / 2 : ℝ)) := fun hc ↦ by
  have hopen : IsOpen (regularitySet (fun _ : Fin 1 ↦ example2Kernel) example2Field) :=
    regularitySet_example2 ▸ isOpen_openSimplex 1
  have hca := hc.continuousAt
    (hopen.mem_nhds (by rw [regularitySet_example2, mem_openSimplex_one_iff]; norm_num))
  have hreal : ContinuousAt
      (fun y : ℝ ↦ diffFun (fun _ : Fin 1 ↦ example2Kernel) example2Field (fun _ ↦ y) 0) (1 / 2) :=
    (continuous_apply 0).continuousAt.comp_of_eq
      (hca.comp_of_eq (continuous_pi fun _ ↦ continuous_id).continuousAt rfl) rfl
  have hlim2 := hreal.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio (1 / 2)))
  rw [diffFun_example2_half] at hlim2
  have hsq := congrArg (· ^ 2) (tendsto_nhds_unique tendsto_diffFun_example2_half_left hlim2)
  rw [Real.sq_sqrt (by norm_num)] at hsq; norm_num at hsq

/-- In Example 8.2, `diffFun` is not continuous on `regularitySet`. -/
theorem not_continuousOn_diffFun_example2 :
    ¬ ContinuousOn (diffFun (fun _ : Fin 1 ↦ example2Kernel) example2Field)
      (regularitySet (fun _ : Fin 1 ↦ example2Kernel) example2Field) := fun hc ↦
  not_continuousWithinAt_diffFun_example2_half
    (hc _ (by rw [regularitySet_example2, mem_openSimplex_one_iff]; norm_num))

/-- In Example 8.2, `diffFun` on `regularitySet` misses the value `fun _ ↦ 1` and is therefore
not surjective onto `Fin 1 → ℝ`. -/
theorem not_surjOn_diffFun_example2 :
    ¬ Set.SurjOn (diffFun (fun _ : Fin 1 ↦ example2Kernel) example2Field)
      (regularitySet (fun _ : Fin 1 ↦ example2Kernel) example2Field) Set.univ := fun hsurj ↦ by
  obtain ⟨x, hx, hval⟩ := hsurj (Set.mem_univ (fun _ : Fin 1 ↦ (1 : ℝ)))
  have hx01 := mem_openSimplex_one_iff.mp (regularitySet_example2 ▸ hx)
  have h0 : diffFun (fun _ : Fin 1 ↦ example2Kernel) example2Field (fun _ ↦ x 0) 0 = 1 := by
    rw [← show x = fun _ : Fin 1 ↦ x 0 from funext fun i ↦ by fin_cases i; rfl, hval]
  rw [diffFun_example2 (Set.Ioo_subset_Icc_self hx01)] at h0
  by_cases hlt : x 0 < 1 / 2
  · rw [ite_eq_left hlt] at h0
    linarith [Real.sqrt_lt_sqrt hx01.1.le (show x 0 < 1 - x 0 by linarith)]
  · rw [ite_eq_right hlt] at h0
    have hlt1 : Real.sqrt (1 / 2) < 1 := by
      simpa using Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    linarith [Real.sqrt_le_sqrt (show 1 - x 0 ≤ 1 / 2 by linarith), Real.sqrt_nonneg (x 0 - 1 / 2)]

/-! ### Example 8.3 (`examp:torusnotinj`): Singular periodic kernel where `Φ` is not injective -/

/-- Upper semicontinuous external `1`-field function `example3Field` (`1` at `0`, `0` on `(0, 1]`,
`⊥` outside `[0, 1]`) from Example 8.3 (`examp:torusnotinj`). -/
noncomputable def example3Field (t : ℝ) : EReal :=
  if t = 0 then 1 else if t ∈ Set.Ioc (0 : ℝ) 1 then 0 else ⊥

/-- Unapplied unfolding equation for `example3Field`. -/
theorem example3Field_def :
    example3Field = fun t ↦ if t = 0 then 1 else if t ∈ Set.Ioc (0 : ℝ) 1 then 0 else ⊥ := by rfl

@[simp, grind =]
theorem example3Field_apply (t : ℝ) :
    example3Field t = if t = 0 then 1 else if t ∈ Set.Ioc (0 : ℝ) 1 then 0 else ⊥ := by rfl

/-- Singular `1`-periodic kernel `example3Kernel(t) = -1 / (|t| * (1 - |t|))` from Example 8.3
(`examp:torusnotinj`). -/
noncomputable def example3Kernel (t : ℝ) : ℝ := -1 / (|t| * (1 - |t|))

/-- Unapplied unfolding equation for `example3Kernel`. -/
theorem example3Kernel_def : example3Kernel = fun t ↦ -1 / (|t| * (1 - |t|)) := by rfl

@[simp, grind =]
theorem example3Kernel_apply (t : ℝ) : example3Kernel t = -1 / (|t| * (1 - |t|)) := by rfl

/-- `example3Field` is an external `1`-field function. -/
theorem isFieldFunction_example3Field : IsFieldFunction 1 example3Field :=
  isFieldFunction_one_of_le (M := 1)
    (fun t _ ↦ by
      rw [example3Field_apply]; split_ifs
      exacts [le_rfl, EReal.coe_le_coe_iff.mpr zero_le_one, bot_le])
    (by rw [example3Field_apply, ite_eq_right (by norm_num), ite_eq_left (by norm_num)]; simp)
    (by rw [example3Field_apply, ite_eq_right (by norm_num), ite_eq_left (by norm_num)]; simp)

/-- `example3Field` is upper semicontinuous on `[0, 1]`. -/
theorem upperSemicontinuousOn_example3Field :
    UpperSemicontinuousOn example3Field (Set.Icc 0 1) := by
  rw [upperSemicontinuousOn_iff]; intro x hx c hc
  by_cases hx0 : x = 0
  · subst hx0; rw [example3Field_apply, ite_eq_left rfl] at hc; rw [eventually_nhdsWithin_iff]
    filter_upwards with s _; rw [example3Field_apply]; split_ifs
    · exact hc
    · exact (EReal.coe_lt_coe_iff.mpr zero_lt_one).trans hc
    · exact bot_lt_iff_ne_bot.mpr fun h ↦ by subst h; exact not_lt_bot hc
  · have hxpos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
    rw [example3Field_apply, ite_eq_right hx0, ite_eq_left ⟨hxpos, hx.2⟩] at hc
    rw [eventually_nhdsWithin_iff]; filter_upwards [Ioi_mem_nhds hxpos] with s hs hsIcc
    rwa [example3Field_apply, ite_eq_right hs.ne', ite_eq_left ⟨hs, hsIcc.2⟩]

/-- Periodicity of `example3Kernel` across `(-1, 0)` and `(0, 1)`. -/
theorem example3Kernel_sub_one {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    example3Kernel (t - 1) = example3Kernel t := by
  rw [example3Kernel_apply, example3Kernel_apply, abs_of_neg (by linarith [ht.2]), abs_of_pos ht.1]
  ring

private lemma strictConcaveOn_example3Kernel :
    StrictConcaveOn ℝ (Set.Ioo (-1 : ℝ) 0) example3Kernel ∧
      StrictConcaveOn ℝ (Set.Ioo (0 : ℝ) 1) example3Kernel := by
  have hinv : StrictConcaveOn ℝ (Set.Ioi (0 : ℝ)) (fun x : ℝ ↦ -1 / x) := by
    refine ⟨convex_Ioi 0, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
    rw [Set.mem_Ioi] at hx hy; simp only [smul_eq_mul]
    have hcomb : 0 < a * x + b * y := add_pos (mul_pos ha hx) (mul_pos hb hy)
    rw [show a * (-1 / x) + b * (-1 / y) = -(a / x + b / y) by ring, neg_div, neg_lt_neg_iff,
      ← mul_lt_mul_iff_right₀ (show 0 < x * y * (a * x + b * y) by positivity)]
    have hsq : 0 < a * b * (x - y) ^ 2 :=
      mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy))
    have hid : (a / x + b / y) * (x * y * (a * x + b * y)) -
        (1 / (a * x + b * y)) * (x * y * (a * x + b * y)) = a * b * (x - y) ^ 2 := by
      have hx0 := hx.ne'; have hy0 := hy.ne'; have hc0 := hcomb.ne'
      field_simp; have hb1 : b = 1 - a := by linarith
      subst hb1; ring
    linarith
  have h2 : StrictConcaveOn ℝ (Set.Ioo (0 : ℝ) 1) (fun x : ℝ ↦ -1 / (1 - x)) :=
    (strictConcaveOn_comp_affine hinv (convex_Ioo 0 1) (m := -1) (c := 1) (by norm_num)
      (fun _ ht ↦ by change 0 < -1 * _ + 1; linarith [ht.2])).congr
      fun _ _ ↦ congrArg (fun z : ℝ ↦ -1 / z) (by ring)
  have hpos : StrictConcaveOn ℝ (Set.Ioo (0 : ℝ) 1) example3Kernel := by
    refine ((hinv.subset (fun _ (ht : _ ∈ Set.Ioo (0 : ℝ) 1) ↦ ht.1) (convex_Ioo 0 1)).add
      h2).congr fun t ht ↦ ?_
    dsimp only [Pi.add_apply]; rw [example3Kernel_apply, abs_of_pos ht.1]
    have ht0 := ht.1.ne'; have ht1 := (sub_pos.mpr ht.2).ne'; field_simp; ring
  exact ⟨strictConcaveOn_Ioo_neg_of_periodic hpos fun _ ht ↦ example3Kernel_sub_one ht, hpos⟩

private lemma tendsto_example3Kernel_atBot {c : ℝ} {s : Set ℝ} (hc : |c| * (1 - |c|) = 0)
    (hpos : ∀ᶠ t in 𝓝[s] c, 0 < |t| * (1 - |t|)) :
    Filter.Tendsto example3Kernel (𝓝[s] c) Filter.atBot :=
  have hcont : Continuous (fun t : ℝ ↦ |t| * (1 - |t|)) := by fun_prop
  (Filter.tendsto_neg_atTop_atBot.comp (tendsto_inv_nhdsGT_zero.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa [hc] using (hcont.tendsto c).mono_left nhdsWithin_le_nhds) hpos))).congr
    fun _ ↦ by dsimp only [Function.comp_apply]; rw [example3Kernel_apply, neg_div, one_div]

/-- `example3Kernel` is a singular kernel function (`IsSingularKernel`). -/
theorem isSingularKernel_example3Kernel : IsSingularKernel example3Kernel := by
  have hright := tendsto_example3Kernel_atBot (c := 0) (s := Set.Ioi 0) (by norm_num)
    (by filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
        rw [abs_of_pos ht.1]; exact mul_pos ht.1 (sub_pos.mpr ht.2))
  have hleft := tendsto_example3Kernel_atBot (c := 0) (s := Set.Iio 0) (by norm_num)
    (by filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 0)] with t ht
        rw [abs_of_neg ht.2]; exact mul_pos (neg_pos.mpr ht.2) (by linarith [ht.1]))
  exact isSingularKernel_iff_tendsto_atBot.mpr
    ⟨(isKernelFunction_iff _).mpr ⟨strictConcaveOn_example3Kernel.1.concaveOn,
      strictConcaveOn_example3Kernel.2.concaveOn, ⊥,
      EReal.tendsto_coe_nhds_bot_iff.mpr hright, EReal.tendsto_coe_nhds_bot_iff.mpr hleft⟩,
      hright, hleft⟩

/-- `example3Kernel` is a strictly concave kernel function (`IsStrictConcaveKernel`). -/
theorem isStrictConcaveKernel_example3Kernel : IsStrictConcaveKernel example3Kernel :=
  (isStrictConcaveKernel_iff _).mpr ⟨isSingularKernel_example3Kernel.isKernelFunction,
    strictConcaveOn_example3Kernel.1, strictConcaveOn_example3Kernel.2⟩

/-- `example3Kernel` satisfies periodized `0`-monotonicity `SatisfiesPM 0`. -/
theorem satisfiesPM_zero_example3Kernel : SatisfiesPM 0 example3Kernel :=
  satisfiesPM_zero_of_periodic isSingularKernel_example3Kernel.isKernelFunction
    fun _ ht ↦ example3Kernel_sub_one ht

/-- The regularity set of Example 8.3 is `openSimplex 1`. -/
theorem regularitySet_example3 :
    regularitySet (fun _ : Fin 1 ↦ example3Kernel) example3Field = openSimplex 1 :=
  regularitySet_eq_openSimplex_of_Ioo_ne_bot isSingularKernel_example3Kernel fun _ ht ↦ by
    rw [example3Field_apply, ite_eq_right ht.1.ne', ite_eq_left ⟨ht.1, ht.2.le⟩]; simp

private lemma example3Kernel_le_neg_four {s : ℝ} (hs0 : 0 < |s|) (hs1 : |s| < 1) :
    example3Kernel s ≤ -4 := by
  rw [example3Kernel_apply, div_le_iff₀ (mul_pos hs0 (sub_pos.mpr hs1))]
  nlinarith [sq_nonneg (|s| - 1 / 2)]

private lemma example3Kernel_le_of_abs_le {s r : ℝ} (hs0 : 0 < |s|) (hsr : |s| ≤ r)
    (hr : r ≤ 1 / 2) : example3Kernel s ≤ -1 / (r * (1 - r)) := by
  rw [example3Kernel_apply, neg_div, neg_div]
  linarith [one_div_le_one_div_of_le (mul_pos hs0 (by linarith))
    (show |s| * (1 - |s|) ≤ r * (1 - r) by nlinarith)]

private lemma sumTranslates_example3_of_pos {y t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (hne : t ≠ y)
    (habs : |t - y| < 1) :
    sumTranslates (fun _ : Fin 1 ↦ example3Kernel) example3Field (fun _ ↦ y) t =
      (example3Kernel (t - y) : EReal) := by
  rw [sumTranslates_fin1, example3Field_apply, ite_eq_right ht0.ne', ite_eq_left ⟨ht0, ht1⟩,
    kernelExt_of_mem_Ioo_of_ne_zero (abs_lt.mp habs) (sub_ne_zero.mpr hne), zero_add]

private lemma sqrt_five_bounds : 2 < Real.sqrt 5 ∧ Real.sqrt 5 < 3 :=
  ⟨by rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num),
   by rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)⟩

private lemma example3_quad_root {y : ℝ} :
    5 * y * (1 - y) - 1 = 5 * ((5 + Real.sqrt 5) / 10 - y) * (y - (5 - Real.sqrt 5) / 10) := by
  linear_combination -(Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)) / 20

/-- Explicit formula for `intervalMaxEReal` on `I_0 = [0, y]` for `y ∈ [0, 1]` in Example 8.3. -/
theorem intervalMaxEReal_example3_zero {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    intervalMaxEReal (fun _ : Fin 1 ↦ example3Kernel) example3Field (fun _ ↦ y) 0 =
      if y = 0 then ⊥
      else if y ≤ (5 + Real.sqrt 5) / 10 then ((1 - 1 / (y * (1 - y)) : ℝ) : EReal)
      else (-4 : EReal) := by
  by_cases hy0 : y = 0
  · subst hy0; rw [ite_eq_left rfl, intervalMaxEReal_apply, nodeInterval_zero_fin1]
    simp [isSingularKernel_example3Kernel.kernelExt_zero]
  · rw [ite_eq_right hy0]; have hypos : 0 < y := lt_of_le_of_ne hy.1 (Ne.symm hy0)
    obtain ⟨hsqrt_lo, hsqrt_hi⟩ := sqrt_five_bounds
    have heval0 : y < 1 → sumTranslates (fun _ : Fin 1 ↦ example3Kernel) example3Field
        (fun _ ↦ y) 0 = ((1 - 1 / (y * (1 - y)) : ℝ) : EReal) := fun hy1 ↦ by
      rw [sumTranslates_fin1, example3Field_apply, ite_eq_left rfl,
        kernelExt_of_mem_Ioo_neg ⟨by linarith, by linarith⟩, zero_sub, example3Kernel_apply,
        abs_neg, abs_of_pos hypos, ← EReal.coe_one, ← EReal.coe_add]
      exact congrArg Real.toEReal (by ring)
    by_cases hyr : y ≤ (5 + Real.sqrt 5) / 10
    · rw [ite_eq_left hyr]; have hy1 : y < 1 := by linarith
      refine intervalMaxEReal_eq_coe_of_isGreatest (z := 0)
        (by rw [nodeInterval_zero_fin1]; exact ⟨le_rfl, hypos.le⟩) (heval0 hy1) fun t ht ↦ ?_
      rw [nodeInterval_zero_fin1] at ht; rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · rw [heval0 hy1]
      · rcases eq_or_lt_of_le ht.2 with heq | hty
        · rw [heq, sumTranslates_fin1, sub_self, isSingularKernel_example3Kernel.kernelExt_zero,
            EReal.add_bot]; exact bot_le
        · have habs : |t - y| = y - t := by rw [abs_of_neg (by linarith)]; ring
          rw [sumTranslates_example3_of_pos ht0 (hty.trans hy1).le hty.ne (by linarith),
            EReal.coe_le_coe_iff]
          by_cases hy12 : y ≤ 1 / 2
          · have hle := example3Kernel_le_of_abs_le (s := t - y) (r := y) (by linarith)
              (by linarith) hy12
            rw [neg_div] at hle; linarith
          · have hfac : 0 ≤ 5 * ((5 + Real.sqrt 5) / 10 - y) * (y - (5 - Real.sqrt 5) / 10) :=
              mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)
            linarith [(div_le_iff₀ (mul_pos hypos (by linarith : 0 < 1 - y))).mpr
              (show 1 ≤ 5 * (y * (1 - y)) by linarith [example3_quad_root (y := y)]),
              example3Kernel_le_neg_four (s := t - y) (by linarith) (by linarith)]
    · rw [ite_eq_right hyr]; have hygt : (5 + Real.sqrt 5) / 10 < y := lt_of_not_ge hyr
      refine intervalMaxEReal_eq_coe_of_isGreatest (z := y - 1 / 2)
        (by rw [nodeInterval_zero_fin1]; exact ⟨by linarith, by linarith⟩) ?_ fun t ht ↦ ?_
      · rw [sumTranslates_example3_of_pos (by linarith) (by linarith [hy.2]) (by linarith)
          (by rw [show y - 1 / 2 - y = -1 / 2 by ring]; norm_num),
          show y - 1 / 2 - y = -1 / 2 by ring, example3Kernel_apply]; norm_num
      · rw [nodeInterval_zero_fin1] at ht; rcases eq_or_lt_of_le ht.1 with rfl | ht0
        · rcases eq_or_lt_of_le hy.2 with rfl | hy1
          · have hkn1 : kernelExt example3Kernel (-1) = ⊥ := by
              rw [kernelExt_neg_one]
              exact (EReal.tendsto_coe_nhds_bot_iff.mpr (tendsto_example3Kernel_atBot (by norm_num)
                (by filter_upwards [Ioo_mem_nhdsGT (by norm_num : (-1 : ℝ) < 0)] with s hs
                    rw [abs_of_neg hs.2]
                    exact mul_pos (neg_pos.mpr hs.2) (by linarith [hs.1])))).limUnder_eq
            rw [sumTranslates_fin1, zero_sub, hkn1, EReal.add_bot]; exact bot_le
          · rw [heval0 hy1, EReal.coe_le_coe_iff]
            have hfac : 5 * ((5 + Real.sqrt 5) / 10 - y) * (y - (5 - Real.sqrt 5) / 10) < 0 :=
              mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) (by linarith))
                (by linarith)
            linarith [(le_div_iff₀ (mul_pos hypos (sub_pos.mpr hy1))).mpr
              (show 5 * (y * (1 - y)) ≤ 1 by linarith [example3_quad_root (y := y)])]
        · rcases eq_or_lt_of_le ht.2 with heq | hty
          · rw [heq, sumTranslates_fin1, sub_self, isSingularKernel_example3Kernel.kernelExt_zero,
              EReal.add_bot]; exact bot_le
          · have habs : |t - y| = y - t := by rw [abs_of_neg (by linarith)]; ring
            rw [sumTranslates_example3_of_pos ht0 (hty.le.trans hy.2) hty.ne
              (by linarith [hy.2]), EReal.coe_le_coe_iff]
            exact example3Kernel_le_neg_four (by linarith) (by linarith [hy.2])

/-- Explicit formula for `m_0(y)` on `(0, 1]` in Example 8.3 (`examp:torusnotinj`). -/
theorem intervalMax_example3_zero {y : ℝ} (hy : y ∈ Set.Ioc (0 : ℝ) 1) :
    intervalMax (fun _ : Fin 1 ↦ example3Kernel) example3Field (fun _ ↦ y) 0 =
      if y ≤ (5 + Real.sqrt 5) / 10 then 1 - 1 / (y * (1 - y)) else -4 := by
  rw [intervalMax_apply, intervalMaxEReal_example3_zero ⟨hy.1.le, hy.2⟩, ite_eq_right hy.1.ne']
  split_ifs <;> rfl

/-- Explicit formula for `intervalMaxEReal` on `I_1 = [y, 1]` for `y ∈ [0, 1]` in Example 8.3. -/
theorem intervalMaxEReal_example3_one {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    intervalMaxEReal (fun _ : Fin 1 ↦ example3Kernel) example3Field (fun _ ↦ y) 1 =
      if y ≤ 1 / 2 then (-4 : EReal)
      else if y < 1 then ((-1 / (y * (1 - y)) : ℝ) : EReal) else ⊥ := by
  by_cases hy12 : y ≤ 1 / 2
  · rw [ite_eq_left hy12]
    refine intervalMaxEReal_eq_coe_of_isGreatest (z := y + 1 / 2)
      (by rw [nodeInterval_one_fin1]; exact ⟨by linarith, by linarith⟩) ?_ fun t ht ↦ ?_
    · rw [sumTranslates_example3_of_pos (by linarith [hy.1]) (by linarith) (by linarith)
        (by rw [show y + 1 / 2 - y = 1 / 2 by ring]; norm_num),
        show y + 1 / 2 - y = 1 / 2 by ring, example3Kernel_apply]; norm_num
    · rw [nodeInterval_one_fin1] at ht; rcases eq_or_lt_of_le ht.1 with heq | hyt
      · rw [← heq, sumTranslates_fin1, sub_self, isSingularKernel_example3Kernel.kernelExt_zero,
          EReal.add_bot]; exact bot_le
      · rcases eq_or_lt_of_le (show t - y ≤ 1 by linarith [ht.2, hy.1]) with hsub1 | hsub_lt1
        · have hk1 : kernelExt example3Kernel 1 = ⊥ := by
            rw [kernelExt_one]
            exact (EReal.tendsto_coe_nhds_bot_iff.mpr (tendsto_example3Kernel_atBot (by norm_num)
              (by filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with s hs
                  rw [abs_of_pos hs.1]; exact mul_pos hs.1 (sub_pos.mpr hs.2)))).limUnder_eq
          rw [sumTranslates_fin1, hsub1, hk1, EReal.add_bot]; exact bot_le
        · have habs : |t - y| = t - y := abs_of_pos (by linarith)
          rw [sumTranslates_example3_of_pos (hy.1.trans_lt hyt) ht.2 hyt.ne' (by linarith),
            EReal.coe_le_coe_iff]
          exact example3Kernel_le_neg_four (by linarith) (by linarith)
  · rw [ite_eq_right hy12]; have hygt12 : 1 / 2 < y := lt_of_not_ge hy12
    by_cases hy1 : y < 1
    · rw [ite_eq_left hy1]
      refine intervalMaxEReal_eq_coe_of_isGreatest (z := 1)
        (by rw [nodeInterval_one_fin1]; exact ⟨hy1.le, le_rfl⟩) ?_ fun t ht ↦ ?_
      · rw [sumTranslates_example3_of_pos zero_lt_one le_rfl hy1.ne'
          (by rw [abs_of_pos (by linarith)]; linarith), example3Kernel_apply,
          abs_of_pos (by linarith)]
        exact congrArg Real.toEReal (by ring)
      · rw [nodeInterval_one_fin1] at ht; rcases eq_or_lt_of_le ht.1 with heq | hyt
        · rw [← heq, sumTranslates_fin1, sub_self, isSingularKernel_example3Kernel.kernelExt_zero,
            EReal.add_bot]; exact bot_le
        · have habs : |t - y| = t - y := abs_of_pos (by linarith)
          rw [sumTranslates_example3_of_pos (by linarith) ht.2 hyt.ne' (by linarith [ht.2]),
            EReal.coe_le_coe_iff]
          have hle := example3Kernel_le_of_abs_le (s := t - y) (r := 1 - y) (by linarith)
            (by linarith [ht.2]) (by linarith)
          rwa [show (1 - y) * (1 - (1 - y)) = y * (1 - y) by ring] at hle
    · rw [ite_eq_right hy1]; have hy_eq : y = 1 := le_antisymm hy.2 (le_of_not_gt hy1)
      subst hy_eq; rw [intervalMaxEReal_apply, nodeInterval_one_fin1]
      simp [isSingularKernel_example3Kernel.kernelExt_zero]

/-- Explicit formula for `m_1(y)` on `[0, 1)` in Example 8.3 (`examp:torusnotinj`). -/
theorem intervalMax_example3_one {y : ℝ} (hy : y ∈ Set.Ico (0 : ℝ) 1) :
    intervalMax (fun _ : Fin 1 ↦ example3Kernel) example3Field (fun _ ↦ y) 1 =
      if y ≤ 1 / 2 then -4 else -1 / (y * (1 - y)) := by
  rw [intervalMax_apply, intervalMaxEReal_example3_one ⟨hy.1, hy.2.le⟩]
  by_cases hy12 : y ≤ 1 / 2
  · rw [ite_eq_left hy12, ite_eq_left hy12]; rfl
  · rw [ite_eq_right hy12, ite_eq_right hy12, ite_eq_left hy.2, EReal.toReal_coe]

/-- At `y = 0`, `diffFunEReal` in Example 8.3 evaluates to `⊤` (`+∞`). -/
theorem diffFunEReal_example3_zero :
    diffFunEReal (fun _ : Fin 1 ↦ example3Kernel) example3Field (fun _ ↦ (0 : ℝ)) 0 = ⊤ := by
  rw [diffFunEReal_apply]; change intervalMaxEReal _ _ _ 1 - intervalMaxEReal _ _ _ 0 = ⊤
  rw [intervalMaxEReal_example3_one ⟨le_rfl, zero_le_one⟩, ite_eq_left (by norm_num),
    intervalMaxEReal_example3_zero ⟨le_rfl, zero_le_one⟩, ite_eq_left rfl]; rfl

/-- At `y = 1`, `diffFunEReal` in Example 8.3 evaluates to `⊥` (`-∞`). -/
theorem diffFunEReal_example3_one :
    diffFunEReal (fun _ : Fin 1 ↦ example3Kernel) example3Field (fun _ ↦ (1 : ℝ)) 0 = ⊥ := by
  rw [diffFunEReal_apply]; change intervalMaxEReal _ _ _ 1 - intervalMaxEReal _ _ _ 0 = ⊥
  rw [intervalMaxEReal_example3_one ⟨zero_le_one, le_rfl⟩, ite_eq_right (by norm_num),
    ite_eq_right (lt_irrefl 1), intervalMaxEReal_example3_zero ⟨zero_le_one, le_rfl⟩,
    ite_eq_right one_ne_zero, ite_eq_right (by linarith [sqrt_five_bounds.2])]; rfl

/-- Explicit piecewise formula for `diffFun` on `(0, 1)` in Example 8.3 (`examp:torusnotinj`). -/
theorem diffFun_example3 {y : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    diffFun (fun _ : Fin 1 ↦ example3Kernel) example3Field (fun _ ↦ y) 0 =
      if y < 1 / 2 then (-1 + 5 * y - 5 * y ^ 2) / (y * (y - 1))
      else if y ≤ (5 + Real.sqrt 5) / 10 then -1
      else (1 - 4 * y + 4 * y ^ 2) / (y * (y - 1)) := by
  rw [diffFun_apply]; change intervalMax _ _ _ 1 - intervalMax _ _ _ 0 = _
  rw [intervalMax_example3_one ⟨hy.1.le, hy.2⟩, intervalMax_example3_zero ⟨hy.1, hy.2.le⟩]
  have hy0 := hy.1.ne'; have hy1 := (sub_pos.mpr hy.2).ne'; have hy1' := (sub_neg.mpr hy.2).ne
  by_cases hlt12 : y < 1 / 2
  · rw [ite_eq_left hlt12.le, ite_eq_left (by linarith [sqrt_five_bounds.1]), ite_eq_left hlt12]
    field_simp; ring
  · rw [ite_eq_right hlt12]; rcases eq_or_lt_of_le (le_of_not_gt hlt12) with rfl | hgt12
    · rw [ite_eq_left le_rfl, ite_eq_left (by linarith [sqrt_five_bounds.1]),
        ite_eq_left (by linarith [sqrt_five_bounds.1])]; norm_num
    · rw [ite_eq_right (not_le_of_gt hgt12)]; by_cases hyr : y ≤ (5 + Real.sqrt 5) / 10
      · rw [ite_eq_left hyr, ite_eq_left hyr]; ring
      · rw [ite_eq_right hyr, ite_eq_right hyr]; field_simp; ring

/-- Headline conclusion of Example 8.3 (`examp:torusnotinj`): `diffFun` is not injective on
`regularitySet`, even though `example3Kernel` is singular, strictly concave, and `1`-periodic
(`SatisfiesPM 0`) and `example3Field` is upper semicontinuous on `[0, 1]`. -/
theorem not_injOn_diffFun_example3 :
    ¬ Set.InjOn (diffFun (fun _ : Fin 1 ↦ example3Kernel) example3Field)
      (regularitySet (fun _ : Fin 1 ↦ example3Kernel) example3Field) := fun hinj ↦ by
  let x₁ : Fin 1 → ℝ := fun _ ↦ 1 / 2; let x₂ : Fin 1 → ℝ := fun _ ↦ 3 / 5
  have hval : ∀ c ∈ Set.Icc (1 / 2 : ℝ) (3 / 5), (fun _ : Fin 1 ↦ c) ∈
      regularitySet (fun _ : Fin 1 ↦ example3Kernel) example3Field ∧
      diffFun (fun _ : Fin 1 ↦ example3Kernel) example3Field (fun _ ↦ c) 0 = -1 := fun c hc ↦
    ⟨by rw [regularitySet_example3, mem_openSimplex_one_iff]
        exact ⟨by linarith [hc.1], by linarith [hc.2]⟩,
     by rw [diffFun_example3 ⟨by linarith [hc.1], by linarith [hc.2]⟩,
          ite_eq_right (not_lt_of_ge hc.1), ite_eq_left (by linarith [hc.2, sqrt_five_bounds.1])]⟩
  obtain ⟨hx₁, hv₁⟩ := hval (1 / 2) (by norm_num); obtain ⟨hx₂, hv₂⟩ := hval (3 / 5) (by norm_num)
  have heq := congrFun (hinj hx₁ hx₂ (funext fun i ↦ by fin_cases i; exact hv₁.trans hv₂.symm)) 0
  norm_num [x₁, x₂] at heq

end Papers.arxiv_2112_11029
