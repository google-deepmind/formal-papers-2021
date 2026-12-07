module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Riccardo Michielan, Clara Stegehuis,
   "Cliques in geometric inhomogeneous random graph", arXiv:2106.01875,
   https://arxiv.org/abs/2106.01875, DOI: https://doi.org/10.1093/comnet/cnac002. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2106_01875.Defs

import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Cliques in GIRGs: Expected Localized Lower Bounds (`arxiv-2106.01875`)

This module formalizes Section 3.1 of `arXiv:2106.01875v3` (*Cliques in geometric inhomogeneous
random graphs*, R. Michielan, C. Stegehuis): torus difference independence, Pareto and circle scale
interval lower bounds, and the asymptotic $\Omega(n^{f(\alpha, \beta)})$ lower bound for the
expected count of localized $k$-cliques $\mathbb{E}[N(\mathcal{K}_k, M_\varepsilon^{(\alpha,
\beta)})]$.

## Main declarations

* **Torus star-difference independence**: `torusPi_real_sub_mem`.
* **Expected localized clique lower bounds**: `thm_lowerbound_expected`,
  `thm_lowerbound_expected_isBigO`.

## Source correspondence

`main.tex` (`arXiv:2106.01875v3`):
- ``(i), ``, ``,
  ``: `thm_lowerbound_expected`, `thm_lowerbound_expected_isBigO`.

## Formalization Notes

1. **Upper thresholds $\varepsilon < 1 / 2$ and $\varepsilon w_0 < 1$ in
   ``(i)**:
   Section 3 assumes $\varepsilon \in (0, 1)$, $\alpha_i \ge 0$, and $\beta_i^{(h)} \le 0$. Since
   circle distances on $\mathbb{T}^1$ satisfy $|x - y|_C \le 1 / 2$, taking $\beta_i^{(h)} = 0$
   yields $I_\varepsilon(1) \cap [0, 1 / 2] = [\varepsilon, 1 / 2]$, which has zero Haar measure
   when $\varepsilon \ge 1 / 2$. Likewise, since Pareto weights lie in $[w_0, \infty)$, taking
   $\alpha_i = 0$ yields $I_\varepsilon(1) \cap [w_0, \infty) = [\max(\varepsilon, w_0), 1 /
   \varepsilon]$, which is empty when $\varepsilon w_0 \ge 1$. Requiring $\varepsilon < 1 / 2$ and
   $\varepsilon w_0 < 1$ restores positivity of the localized region (with counterexamples in
   `Errata.lean`).
-/

public section

noncomputable section

namespace Papers.arxiv_2106_01875

open ProbabilityTheory MeasureTheory Measure Filter Set SimpleGraph Asymptotics
open scoped ENNReal NNReal Topology

/-! ### 1. Circle Haar Measure, Star Centering, Pareto Scale Intervals & Binomial Bounds -/

private lemma measurePreserving_sub_right_unitAddCircle (u₀ : UnitAddCircle) :
    MeasurePreserving (fun u : UnitAddCircle ↦ u - u₀) volume volume := by
  have heq : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
    simp [AddCircle.volume_eq_smul_haarAddCircle]
  rw [heq]; exact measurePreserving_sub_right AddCircle.haarAddCircle u₀

private lemma measurePreserving_sub_right_unitAddTorus {d : ℕ} (x₀ : UnitAddTorus (Fin d)) :
    MeasurePreserving (fun x : UnitAddTorus (Fin d) ↦ x - x₀) volume volume := by
  rw [volume_pi]
  exact measurePreserving_pi (fun _ : Fin d ↦ (volume : Measure UnitAddCircle))
    (fun _ : Fin d ↦ (volume : Measure UnitAddCircle))
    fun h ↦ measurePreserving_sub_right_unitAddCircle (x₀ h)

private lemma unitAddCircle_volume_real_norm_Icc_ge {a b : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ min b (1 / 2)) :
    min b (1 / 2) - a ≤
      (volume : Measure UnitAddCircle).real {u : UnitAddCircle | ‖u‖ ∈ Set.Icc a b} := by
  set b' := min b (1 / 2)
  have hb'_half : b' ≤ 1 / 2 := min_le_right b (1 / 2)
  have hsub : (((↑) : ℝ → UnitAddCircle) '' Set.Icc a b') ⊆
      {u : UnitAddCircle | ‖u‖ ∈ Set.Icc a b} := by
    rintro _ ⟨x, ⟨hxa, hxb'⟩, rfl⟩
    have hx : x ∈ Set.Icc 0 1 := ⟨ha.trans hxa, hxb'.trans (by linarith)⟩
    rw [Set.mem_ofPred_eq,
      show ‖(x : UnitAddCircle)‖ = ‖(x : UnitAddCircle) - ((0 : ℝ) : UnitAddCircle)‖ by simp,
      unitAddCircle_norm_sub_eq_min hx ⟨le_rfl, zero_le_one⟩, sub_zero, abs_of_nonneg hx.1,
      min_eq_left (by linarith : x ≤ 1 - x)]
    exact ⟨hxa, hxb'.trans (min_le_left b (1 / 2))⟩
  exact (unitAddCircle_volume_real_image_Icc ⟨ha, hab.trans (by linarith)⟩
    ⟨ha.trans hab, hb'_half.trans (by linarith)⟩ hab).symm.le.trans (measureReal_mono hsub)

/-- Mutual independence of torus differences $x_j - x_{z_0}$ ($j \ne z_0$) under the product Haar
measure on `ι → UnitAddTorus (Fin d)`. -/
theorem torusPi_real_sub_mem {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ} (z₀ : ι)
    {S : {j : ι // j ≠ z₀} → Set (UnitAddTorus (Fin d))} (hS : ∀ j, MeasurableSet (S j)) :
    (Measure.pi fun _ : ι ↦ (volume : Measure (UnitAddTorus (Fin d)))).real
        {x : ι → UnitAddTorus (Fin d) | ∀ j : {j : ι // j ≠ z₀}, x j.1 - x z₀ ∈ S j} =
      ∏ j : {j : ι // j ≠ z₀}, (volume : Measure (UnitAddTorus (Fin d))).real (S j) := by
  let _ : IsProbabilityMeasure (volume : Measure (UnitAddTorus (Fin d))) := by
    rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]; infer_instance
  let T := UnitAddTorus (Fin d)
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι ↦ T) (· = z₀)
  have hmp := measurePreserving_piEquivPiSubtypeProd (fun _ : ι ↦ (volume : Measure T)) (· = z₀)
  let z₀' : {j : ι // j = z₀} := ⟨z₀, rfl⟩
  let B : Set (({j : ι // j = z₀} → T) × ({j : ι // ¬ j = z₀} → T)) :=
    {p | ∀ j : {j : ι // ¬ j = z₀}, p.2 j - p.1 z₀' ∈ S j}
  have hB : MeasurableSet B := by
    rw [show B = ⋂ j : {j : ι // ¬ j = z₀},
      (fun p : ({j : ι // j = z₀} → T) × ({j : ι // ¬ j = z₀} → T) ↦ p.2 j - p.1 z₀') ⁻¹' S j
      by ext p; simp [B]]
    exact MeasurableSet.iInter fun j ↦ (hS j).preimage
      (((measurable_pi_apply j).comp measurable_snd).sub
        ((measurable_pi_apply z₀').comp measurable_fst))
  rw [show {x : ι → T | ∀ j : {j : ι // j ≠ z₀}, x j.1 - x z₀ ∈ S j} = e ⁻¹' B by
      ext x; simp [B, z₀', e, MeasurableEquiv.piEquivPiSubtypeProd],
    measureReal_def, hmp.measure_preimage hB.nullMeasurableSet, Measure.prod_apply hB]
  have hslice : ∀ p₁ : {j : ι // j = z₀} → T,
      (Measure.pi fun _ : {j : ι // ¬ j = z₀} ↦ (volume : Measure T)) (Prod.mk p₁ ⁻¹' B) =
        ∏ j : {j : ι // ¬ j = z₀}, (volume : Measure T) (S j) := fun p₁ ↦ by
    rw [show Prod.mk p₁ ⁻¹' B = Set.univ.pi (fun j : {j : ι // ¬ j = z₀} ↦ (· - p₁ z₀') ⁻¹' S j)
      by ext p₂; simp [B], Measure.pi_pi]
    exact Finset.prod_congr rfl fun j _ ↦
      (measurePreserving_sub_right_unitAddTorus (p₁ z₀')).measure_preimage (hS j).nullMeasurableSet
  simp_rw [hslice, lintegral_const, measure_univ, mul_one, ENNReal.toReal_prod]; rfl

private lemma choose_real_lower_bound (k : ℕ) :
    ∃ c > 0, ∀ n : ℕ, 2 * k ≤ n → c * (n : ℝ) ^ (k : ℝ) ≤ (n.choose k : ℝ) := by
  refine ⟨1 / ((2 : ℝ) ^ k * (k.factorial : ℝ)), by positivity, fun n hn ↦ ?_⟩
  rw [Real.rpow_natCast]
  have hdesc : ((n : ℝ) / 2) ^ k ≤ (n.descFactorial k : ℝ) := by
    rw [show ((n : ℝ) / 2) ^ k = ∏ _ ∈ Finset.range k, ((n : ℝ) / 2) by
      rw [Finset.prod_const, Finset.card_range], Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i hi ↦ ?_
    have hik : i < k := Finset.mem_range.mp hi
    have hcast : (n : ℝ) ≤ 2 * ((n - i : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ 2 * (n - i))
    linarith
  have heq : (n.descFactorial k : ℝ) = (k.factorial : ℝ) * (n.choose k : ℝ) := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose n k
  have hk_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  rw [div_pow, heq] at hdesc
  exact (show 1 / ((2 : ℝ) ^ k * (k.factorial : ℝ)) * (n : ℝ) ^ k =
      ((n : ℝ) ^ k / (2 : ℝ) ^ k) / (k.factorial : ℝ) by ring).le.trans
    ((div_le_div_of_nonneg_right hdesc hk_pos.le).trans_eq (mul_div_cancel_left₀ _ hk_pos.ne'))

private lemma paretoMeasure_real_Icc_ge_of_lt {w₀ τ a b : ℝ} (hw₀ : 0 < w₀) (hτ₁ : 1 < τ)
    (hwa : w₀ ≤ a) (hab : a < b) :
    (w₀ / a) ^ (τ - 1) - (w₀ / b) ^ (τ - 1) ≤ (paretoMeasure w₀ (τ - 1)).real (Set.Icc a b) := by
  let _ := isProbabilityMeasure_paretoMeasure hw₀ (sub_pos.mpr hτ₁)
  rw [← paretoMeasure_real_Ioi a hw₀ hτ₁ hwa,
    ← paretoMeasure_real_Ioi b hw₀ hτ₁ (hwa.trans hab.le)]
  exact le_trans le_measureReal_sdiff (measureReal_mono fun _ hx ↦ ⟨hx.1.le, not_lt.mp hx.2⟩)

private lemma paretoMeasure_real_girgScaleInterval_ge {w₀ τ ε η : ℝ} (hw₀ : 0 < w₀)
    (hτ₂ : 2 < τ) (hτ₃ : τ < 3) (hε₀ : 0 < ε) (hε_half : ε < 1 / 2) (hε_w₀ : ε * w₀ < 1)
    (hη : 0 ≤ η) :
    ∃ c > 0, ∀ᶠ n : ℕ in Filter.atTop,
      c * (n : ℝ) ^ ((1 - τ) * η) ≤
        (paretoMeasure w₀ (τ - 1)).real (girgScaleInterval w₀ τ n ε η) := by
  have hμ : 0 < girgMean w₀ τ := by linarith [hw₀, girgMean_gt_two_mul hw₀ hτ₂ hτ₃]
  have hτ₁ : 1 < τ := by linarith
  have hτ_sub : 0 < τ - 1 := by linarith
  let _ := isProbabilityMeasure_paretoMeasure hw₀ hτ_sub
  rcases eq_or_lt_of_le hη with rfl | hη_pos
  · set a := max ε w₀
    have ha_w₀ : w₀ ≤ a := le_max_right ε w₀
    have hab : a < 1 / ε := max_lt ((lt_div_iff₀ hε₀).mpr (by nlinarith))
      ((lt_div_iff₀ hε₀).mpr (by linarith))
    refine ⟨(w₀ / a) ^ (τ - 1) - (w₀ / (1 / ε)) ^ (τ - 1),
      sub_pos.mpr (Real.rpow_lt_rpow (by positivity)
        (div_lt_div_of_pos_left hw₀ (hw₀.trans_le ha_w₀) hab) hτ_sub),
      Eventually.of_forall fun n ↦ ?_⟩
    rw [mul_zero, Real.rpow_zero, mul_one, girgScaleInterval_def, Real.rpow_zero, mul_one]
    exact (paretoMeasure_real_Icc_ge_of_lt hw₀ hτ₁ ha_w₀ hab).trans
      (measureReal_mono (Set.Icc_subset_Icc_left (le_max_left ε w₀)))
  · have hε_lt_inv : ε < 1 / ε := (lt_div_iff₀ hε₀).mpr (by nlinarith)
    set c := (w₀ / girgMean w₀ τ ^ η) ^ (τ - 1) * ((1 / ε) ^ (τ - 1) - ε ^ (τ - 1))
    refine ⟨c, mul_pos (Real.rpow_pos_of_pos (by positivity) _)
      (sub_pos.mpr (Real.rpow_lt_rpow hε₀.le hε_lt_inv hτ_sub)), ?_⟩
    have htend : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ η) Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop hη_pos).comp tendsto_natCast_atTop_atTop
    filter_upwards [eventually_ge_atTop (1 : ℕ),
      htend.eventually_ge_atTop (w₀ / (ε * girgMean w₀ τ ^ η))] with n hn₁ hn_scale
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn₁
    set s := (girgMean w₀ τ * (n : ℝ)) ^ η
    have hs_eq : s = girgMean w₀ τ ^ η * (n : ℝ) ^ η := Real.mul_rpow hμ.le hn_pos.le
    have hs_pos : 0 < s := Real.rpow_pos_of_pos (mul_pos hμ hn_pos) η
    have hwa : w₀ ≤ ε * s := by
      have h1 := (div_le_iff₀ (by positivity)).mp hn_scale; rw [hs_eq]; linarith
    have hab : ε * s < s / ε :=
      (mul_lt_mul_of_pos_right hε_lt_inv hs_pos).trans_eq (one_div_mul_eq_div ε s)
    rw [girgScaleInterval_def]
    refine le_trans ?_ (paretoMeasure_real_Icc_ge_of_lt hw₀ hτ₁ hwa hab)
    rw [show w₀ / (ε * s) = (w₀ / s) * (1 / ε) by field_simp [hε₀.ne', hs_pos.ne'],
      Real.mul_rpow (by positivity) (by positivity),
      show w₀ / (s / ε) = (w₀ / s) * ε by field_simp [hε₀.ne', hs_pos.ne'],
      Real.mul_rpow (by positivity) hε₀.le, ← mul_sub, hs_eq,
      show w₀ / (girgMean w₀ τ ^ η * (n : ℝ) ^ η) = (w₀ / girgMean w₀ τ ^ η) * ((n : ℝ) ^ η)⁻¹ by
        ring,
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_neg hn_pos.le,
      ← Real.rpow_mul hn_pos.le, show -η * (τ - 1) = (1 - τ) * η by ring]
    exact le_of_eq (by dsimp only [c]; ring)

private lemma circleVolume_real_girgScaleInterval_ge {w₀ τ ε η : ℝ} (hw₀ : 0 < w₀)
    (hτ₂ : 2 < τ) (hτ₃ : τ < 3) (hε₀ : 0 < ε) (hε_half : ε < 1 / 2) (hη : η ≤ 0) :
    ∃ c > 0, ∀ᶠ n : ℕ in Filter.atTop,
      c * (n : ℝ) ^ η ≤
        (volume : Measure UnitAddCircle).real
          {u : UnitAddCircle | ‖u‖ ∈ girgScaleInterval w₀ τ n ε η} := by
  have hμ : 0 < girgMean w₀ τ := by linarith [hw₀, girgMean_gt_two_mul hw₀ hτ₂ hτ₃]
  rcases lt_or_eq_of_le hη with hη_lt | rfl
  · have hε_lt_inv : ε < 1 / ε := (lt_div_iff₀ hε₀).mpr (by nlinarith)
    set c := (1 / ε - ε) * girgMean w₀ τ ^ η
    refine ⟨c, mul_pos (sub_pos.mpr hε_lt_inv) (Real.rpow_pos_of_pos hμ η), ?_⟩
    have htend : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(-η))) Filter.atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop (neg_pos.mpr hη_lt)).comp tendsto_natCast_atTop_atTop
    simp only [neg_neg] at htend
    have htend_hi : Filter.Tendsto
        (fun n : ℕ ↦ (girgMean w₀ τ ^ η / ε) * (n : ℝ) ^ η) Filter.atTop (nhds 0) := by
      simpa only [mul_zero] using htend.const_mul (girgMean w₀ τ ^ η / ε)
    filter_upwards [eventually_ge_atTop (1 : ℕ),
      (tendsto_order.mp htend_hi).2 (1 / 2) (by norm_num)] with n hn₁ hhi
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn₁
    set s := (girgMean w₀ τ * (n : ℝ)) ^ η
    have hs_pos : 0 < s := Real.rpow_pos_of_pos (mul_pos hμ hn_pos) η
    have hb_le : s / ε ≤ 1 / 2 := (show s / ε = (girgMean w₀ τ ^ η / ε) * (n : ℝ) ^ η by
      dsimp only [s]; rw [Real.mul_rpow hμ.le hn_pos.le]; ring) ▸ hhi.le
    have hab : ε * s ≤ min (s / ε) (1 / 2) := by
      rw [min_eq_left hb_le]
      exact (mul_le_mul_of_nonneg_right hε_lt_inv.le hs_pos.le).trans_eq (one_div_mul_eq_div ε s)
    rw [girgScaleInterval_def]
    refine le_trans ?_ (unitAddCircle_volume_real_norm_Icc_ge (by positivity) hab)
    rw [min_eq_left hb_le]
    exact le_of_eq (by
      dsimp only [c, s]; rw [Real.mul_rpow hμ.le hn_pos.le]; field_simp [hε₀.ne'])
  · refine ⟨1 / 2 - ε, by linarith, Eventually.of_forall fun n ↦ ?_⟩
    rw [Real.rpow_zero, mul_one, girgScaleInterval_def, Real.rpow_zero, mul_one]
    have hinv_ge : (1 / 2 : ℝ) ≤ 1 / ε := (le_div_iff₀ hε₀).mpr (by linarith)
    have hge := unitAddCircle_volume_real_norm_Icc_ge hε₀.le
      (by rw [min_eq_right hinv_ge]; exact hε_half.le)
    rwa [min_eq_right hinv_ge] at hge

/-! ### 2. Expected Localized Clique Lower Bound -/

private lemma torusLocalizedProb_eq {d k : ℕ} (hk₁ : 1 ≤ k)
    {I : {i : Fin k // 0 < i.1} → Fin d → Set ℝ} (hI : ∀ i h, MeasurableSet (I i h)) :
    (Measure.pi fun _ : Fin k ↦ (volume : Measure (UnitAddTorus (Fin d)))).real
        {x : Fin k → UnitAddTorus (Fin d) | ∀ (i : {i : Fin k // 0 < i.1}) (h : Fin d),
          ‖x i.1 h - x ⟨0, Nat.zero_lt_of_lt i.1.2⟩ h‖ ∈ I i h} =
      ∏ i : {i : Fin k // 0 < i.1}, ∏ h : Fin d,
        (volume : Measure UnitAddCircle).real {u : UnitAddCircle | ‖u‖ ∈ I i h} := by
  let z₀ : Fin k := ⟨0, Nat.pos_of_ne_zero (by omega)⟩
  let eqv : {j : Fin k // j ≠ z₀} ≃ {i : Fin k // 0 < i.1} :=
    { toFun := fun j ↦ ⟨j.1, Nat.pos_of_ne_zero fun h0 ↦ j.2 (Fin.ext h0)⟩
      invFun := fun i ↦ ⟨i.1, fun h0 ↦ i.2.ne' (congrArg Fin.val h0)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let S : {j : Fin k // j ≠ z₀} → Set (UnitAddTorus (Fin d)) := fun j ↦
    Set.univ.pi fun h : Fin d ↦ {u : UnitAddCircle | ‖u‖ ∈ I (eqv j) h}
  have hS : ∀ j, MeasurableSet (S j) := fun j ↦
    MeasurableSet.univ_pi fun h ↦ (hI (eqv j) h).preimage continuous_norm.measurable
  have hset : {x : Fin k → UnitAddTorus (Fin d) | ∀ (i : {i : Fin k // 0 < i.1}) (h : Fin d),
        ‖x i.1 h - x ⟨0, Nat.zero_lt_of_lt i.1.2⟩ h‖ ∈ I i h} =
      {x : Fin k → UnitAddTorus (Fin d) | ∀ j : {j : Fin k // j ≠ z₀}, x j.1 - x z₀ ∈ S j} := by
    ext x; simp only [Set.mem_ofPred_eq, S, Set.mem_pi, Set.mem_univ, forall_const, Pi.sub_apply]
    exact ⟨fun hx j h ↦ hx (eqv j) h, fun hx i h ↦ hx (eqv.symm i) h⟩
  rw [hset, torusPi_real_sub_mem z₀ hS]
  refine Fintype.prod_equiv eqv _ _ fun j ↦ ?_
  rw [measureReal_def, volume_pi, Measure.pi_pi, ENNReal.toReal_prod]; rfl

private def girgPairBetaSup {d k : ℕ} (hd : 0 < d) (β : {i : Fin k // 0 < i.1} → Fin d → ℝ)
    (p : {p // p ∈ girgOffDiagPairs k}) : ℝ :=
  if hp1 : 0 < p.1.1.1 then
    Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩)
      (fun h ↦ max (β ⟨p.1.1, hp1⟩ h)
        (β ⟨p.1.2, Nat.zero_lt_of_lt (mem_girgOffDiagPairs.mp p.2)⟩ h))
  else
    Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩)
      (fun h ↦ β ⟨p.1.2, Nat.zero_lt_of_lt (mem_girgOffDiagPairs.mp p.2)⟩ h)

private lemma girgLocalized_pair_dist_le {d : ℕ} (hd : 0 < d) {w₀ τ : ℝ} {n k : ℕ} {ε : ℝ}
    (hε₀ : 0 < ε) (hμn : 1 ≤ girgMean w₀ τ * (n : ℝ)) {α : Fin k → ℝ}
    {β : {i : Fin k // 0 < i.1} → Fin d → ℝ} {wx : GirgAttrSpace d k}
    (hwx : wx ∈ girgLocalizedTupleSet d w₀ τ n k ε α β)
    (p : {p // p ∈ girgOffDiagPairs k}) :
    ‖wx.2 p.1.1 - wx.2 p.1.2‖ ≤
      (2 / ε) * (girgMean w₀ τ * (n : ℝ)) ^ girgPairBetaSup hd β p := by
  have hpos_x := (mem_girgLocalizedTupleSet.mp hwx).2
  have hj : 0 < p.1.2.1 := Nat.zero_lt_of_lt (mem_girgOffDiagPairs.mp p.2)
  have hk₀ : 0 < k := hj.trans p.1.2.2
  rw [unitAddTorus_norm_sub_eq_sup' hd (wx.2 p.1.1) (wx.2 p.1.2)]
  refine Finset.sup'_le _ _ fun h _ ↦ ?_
  have hj_mem := hpos_x ⟨p.1.2, hj⟩ h; rw [girgScaleInterval_def] at hj_mem
  by_cases hp1 : 0 < p.1.1.1
  · have hi_mem := hpos_x ⟨p.1.1, hp1⟩ h; rw [girgScaleInterval_def] at hi_mem
    have hsup_i : β ⟨p.1.1, hp1⟩ h ≤ girgPairBetaSup hd β p := by
      dsimp only [girgPairBetaSup]; split_ifs
      exact (le_max_left _ _).trans (Finset.le_sup'
        (fun h' ↦ max (β ⟨p.1.1, hp1⟩ h') (β ⟨p.1.2, hj⟩ h')) (Finset.mem_univ h))
    have hsup_j : β ⟨p.1.2, hj⟩ h ≤ girgPairBetaSup hd β p := by
      dsimp only [girgPairBetaSup]; split_ifs
      exact (le_max_right _ _).trans (Finset.le_sup'
        (fun h' ↦ max (β ⟨p.1.1, hp1⟩ h') (β ⟨p.1.2, hj⟩ h')) (Finset.mem_univ h))
    have htri : ‖wx.2 p.1.1 h - wx.2 p.1.2 h‖ ≤
        ‖wx.2 p.1.1 h - wx.2 ⟨0, hk₀⟩ h‖ + ‖wx.2 p.1.2 h - wx.2 ⟨0, hk₀⟩ h‖ := by
      simpa only [sub_sub_sub_cancel_right] using
        norm_sub_le (wx.2 p.1.1 h - wx.2 ⟨0, hk₀⟩ h) (wx.2 p.1.2 h - wx.2 ⟨0, hk₀⟩ h)
    exact (htri.trans (add_le_add
      (hi_mem.2.trans (div_le_div_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le hμn hsup_i) hε₀.le))
      (hj_mem.2.trans (div_le_div_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le hμn hsup_j) hε₀.le)))).trans_eq (by ring)
  · have hsup_j : β ⟨p.1.2, hj⟩ h ≤ girgPairBetaSup hd β p := by
      dsimp only [girgPairBetaSup]; rw [dite_eq_right_iff.mpr fun hp ↦ (hp1 hp).elim]
      exact Finset.le_sup' (fun h' ↦ β ⟨p.1.2, hj⟩ h') (Finset.mem_univ h)
    have hnn : 0 ≤ (girgMean w₀ τ * (n : ℝ)) ^ girgPairBetaSup hd β p / ε :=
      div_nonneg (Real.rpow_nonneg (by linarith) _) hε₀.le
    rw [show p.1.1 = ⟨0, hk₀⟩ from Fin.ext (Nat.eq_zero_of_not_pos hp1), norm_sub_rev]
    refine (hj_mem.2.trans (div_le_div_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hμn hsup_j) hε₀.le)).trans ?_
    have : (2 / ε) * (girgMean w₀ τ * (n : ℝ)) ^ girgPairBetaSup hd β p =
      2 * ((girgMean w₀ τ * (n : ℝ)) ^ girgPairBetaSup hd β p / ε) := by ring
    linarith

private lemma girgLocalized_pair_connProb_ge {d : ℕ} (hd : 0 < d) {w₀ τ γ : ℝ}
    (hμ : 0 < girgMean w₀ τ) (hγ : 1 < γ) {n k : ℕ} (hn₁ : 1 ≤ n)
    (hμn : 1 ≤ girgMean w₀ τ * (n : ℝ)) {ε : ℝ} (hε₀ : 0 < ε) {α : Fin k → ℝ}
    {β : {i : Fin k // 0 < i.1} → Fin d → ℝ} {wx : GirgAttrSpace d k}
    (hwx : wx ∈ girgLocalizedTupleSet d w₀ τ n k ε α β)
    (p : {p // p ∈ girgOffDiagPairs k}) :
    let E := α p.1.1 + α p.1.2 - 1 - (d : ℝ) * girgPairBetaSup hd β p
    let K := ((ε ^ (d + 2) / (2 : ℝ) ^ d) * girgMean w₀ τ ^ E) ^ γ
    min K 1 * (n : ℝ) ^ (γ * min E 0) ≤
      girgConnProb d γ ((n : ℝ) * girgMean w₀ τ) (wx.1 p.1.1) (wx.1 p.1.2)
        ‖wx.2 p.1.1 - wx.2 p.1.2‖ := by
  intro E K
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn₁
  have hn_ge_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn₁
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ
  have hK_pos : 0 < K := Real.rpow_pos_of_pos
    (mul_pos (by positivity) (Real.rpow_pos_of_pos hμ E)) γ
  have hprod_le_one : min K 1 * (n : ℝ) ^ (γ * min E 0) ≤ 1 := by
    have hrpow_le_one : (n : ℝ) ^ (γ * min E 0) ≤ 1 := by
      simpa using Real.rpow_le_rpow_of_exponent_le hn_ge_one
        (mul_nonpos_of_nonneg_of_nonpos hγ_pos.le (min_le_right E 0))
    simpa using mul_le_mul (min_le_right K 1) hrpow_le_one (Real.rpow_nonneg hn_pos.le _)
      zero_le_one
  set r := ‖wx.2 p.1.1 - wx.2 p.1.2‖
  rcases eq_or_lt_of_le (norm_nonneg (wx.2 p.1.1 - wx.2 p.1.2)) with hr0 | hr_pos
  · rw [girgConnProb_def, ite_eq_left_iff.mpr fun hn ↦ (hn hr0.symm).elim]; exact hprod_le_one
  · have hw1_mem := (mem_girgLocalizedTupleSet.mp hwx).1 p.1.1
    have hw2_mem := (mem_girgLocalizedTupleSet.mp hwx).1 p.1.2
    rw [girgScaleInterval_def] at hw1_mem hw2_mem
    have hμn_pos : 0 < girgMean w₀ τ * (n : ℝ) := mul_pos hμ hn_pos
    have hw1_nn : 0 ≤ wx.1 p.1.1 :=
      (mul_pos hε₀ (Real.rpow_pos_of_pos hμn_pos _)).le.trans hw1_mem.1
    have hw2_nn : 0 ≤ wx.1 p.1.2 :=
      (mul_pos hε₀ (Real.rpow_pos_of_pos hμn_pos _)).le.trans hw2_mem.1
    rw [girgConnProb_of_pos hw1_nn hw2_nn (mul_pos hn_pos hμ) hr_pos]
    have hnum : ε ^ 2 * (girgMean w₀ τ * (n : ℝ)) ^ (α p.1.1 + α p.1.2) ≤
        wx.1 p.1.1 * wx.1 p.1.2 := by
      rw [Real.rpow_add hμn_pos, show ε ^ 2 * ((girgMean w₀ τ * (n : ℝ)) ^ (α p.1.1) *
        (girgMean w₀ τ * (n : ℝ)) ^ (α p.1.2)) = (ε * (girgMean w₀ τ * (n : ℝ)) ^ (α p.1.1)) *
          (ε * (girgMean w₀ τ * (n : ℝ)) ^ (α p.1.2)) by ring]
      exact mul_le_mul hw1_mem.1 hw2_mem.1 (by positivity) hw1_nn
    have hden_pos : 0 < (n : ℝ) * girgMean w₀ τ * r ^ d :=
      mul_pos (mul_pos hn_pos hμ) (pow_pos hr_pos d)
    have hden : (n : ℝ) * girgMean w₀ τ * r ^ d ≤
        (2 / ε) ^ d * (girgMean w₀ τ * (n : ℝ)) ^ (1 + (d : ℝ) * girgPairBetaSup hd β p) := by
      calc (n : ℝ) * girgMean w₀ τ * r ^ d
          ≤ (girgMean w₀ τ * (n : ℝ)) *
              ((2 / ε) * (girgMean w₀ τ * (n : ℝ)) ^ girgPairBetaSup hd β p) ^ d := by
            rw [mul_comm (n : ℝ)]
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ hr_pos.le (girgLocalized_pair_dist_le hd hε₀ hμn hwx p) d)
              hμn_pos.le
        _ = (2 / ε) ^ d *
              (girgMean w₀ τ * (n : ℝ)) ^ (1 + (d : ℝ) * girgPairBetaSup hd β p) := by
            rw [mul_pow, ← Real.rpow_natCast ((girgMean w₀ τ * (n : ℝ)) ^ _),
              ← Real.rpow_mul hμn_pos.le, mul_comm (girgPairBetaSup hd β p) (d : ℝ),
              Real.rpow_add hμn_pos, Real.rpow_one]; ring
    have hquot : (ε ^ (d + 2) / (2 : ℝ) ^ d) * girgMean w₀ τ ^ E * (n : ℝ) ^ E ≤
        (wx.1 p.1.1 * wx.1 p.1.2) / ((n : ℝ) * girgMean w₀ τ * r ^ d) := by
      refine le_trans (le_of_eq ?_) ((div_le_div_of_nonneg_left (by positivity) hden_pos hden).trans
        (div_le_div_of_nonneg_right hnum hden_pos.le))
      rw [mul_assoc, (Real.mul_rpow hμ.le hn_pos.le).symm,
        show E = (α p.1.1 + α p.1.2) - (1 + (d : ℝ) * girgPairBetaSup hd β p) by dsimp [E]; ring,
        Real.rpow_sub hμn_pos, div_pow, pow_add]; field_simp [hε₀.ne']
    have hrpow_quot : K * (n : ℝ) ^ (γ * E) ≤
        ((wx.1 p.1.1 * wx.1 p.1.2) / ((n : ℝ) * girgMean w₀ τ * r ^ d)) ^ γ := by
      rw [show K * (n : ℝ) ^ (γ * E) =
          ((ε ^ (d + 2) / (2 : ℝ) ^ d) * girgMean w₀ τ ^ E * (n : ℝ) ^ E) ^ γ by
        dsimp only [K]; rw [Real.mul_rpow (mul_nonneg (by positivity) (Real.rpow_nonneg hμ.le E))
          (Real.rpow_nonneg hn_pos.le E), ← Real.rpow_mul hn_pos.le, mul_comm E γ]]
      exact Real.rpow_le_rpow (by positivity) hquot hγ_pos.le
    refine le_min (le_trans ?_ hrpow_quot) hprod_le_one
    rcases le_or_gt E 0 with hE0 | hE0
    · rw [min_eq_left hE0]
      exact mul_le_mul_of_nonneg_right (min_le_left K 1) (Real.rpow_nonneg hn_pos.le _)
    · rw [min_eq_right hE0.le, mul_zero, Real.rpow_zero, mul_one]
      exact (min_le_left K 1).trans (le_mul_of_one_le_right hK_pos.le
        (by simpa using Real.rpow_le_rpow_of_exponent_le hn_ge_one (mul_pos hγ_pos hE0).le))

/-- Asymptotic $\Omega(n^{f(\alpha, \beta)})$ lower bound for the expected localized $k$-clique
count $\mathbb{E}[N(\mathcal{K}_k, M_\varepsilon^{(\alpha, \beta)})]$ whenever $d > 0$, $w_0 > 0$,
$\tau \in (2, 3)$, $\gamma > 1$, $k \ge 1$, $0 < \varepsilon < 1 / 2$, $\varepsilon w_0 < 1$,
$\alpha_i \ge 0$, and $\beta_i^{(h)} \le 0$. -/
theorem thm_lowerbound_expected {d : ℕ} (hd : 0 < d) {w₀ τ γ : ℝ} (hw₀ : 0 < w₀)
    (hτ₂ : 2 < τ) (hτ₃ : τ < 3) (hγ : 1 < γ) {k : ℕ} (hk₁ : 1 ≤ k) {ε : ℝ} (hε₀ : 0 < ε)
    (hε_half : ε < 1 / 2) (hε_w₀ : ε * w₀ < 1) {α : Fin k → ℝ} (hα : ∀ i, 0 ≤ α i)
    {β : {i : Fin k // 0 < i.1} → Fin d → ℝ} (hβ : ∀ i h, β i h ≤ 0) :
    ∃ c > 0, ∀ᶠ n : ℕ in Filter.atTop,
      c * (n : ℝ) ^ girgExponent d τ γ k α β ≤
        ∫ ω, girgLocalizedCliqueCount d w₀ τ n k ε α β ω ∂girgMeasure d w₀ τ γ n := by
  have hμ : 0 < girgMean w₀ τ := by linarith [hw₀, girgMean_gt_two_mul hw₀ hτ₂ hτ₃]
  have hτ₁ : 1 < τ := by linarith
  obtain ⟨c_bin, hc_bin, hbin⟩ := choose_real_lower_bound k
  choose cw hcw_pos hcw_ev using fun i : Fin k ↦
    paretoMeasure_real_girgScaleInterval_ge hw₀ hτ₂ hτ₃ hε₀ hε_half hε_w₀ (hα i)
  choose cx hcx_pos hcx_ev using fun (i : {i : Fin k // 0 < i.1}) (h : Fin d) ↦
    circleVolume_real_girgScaleInterval_ge hw₀ hτ₂ hτ₃ hε₀ hε_half (hβ i h)
  let E_pair : {p // p ∈ girgOffDiagPairs k} → ℝ := fun p ↦
    α p.1.1 + α p.1.2 - 1 - (d : ℝ) * girgPairBetaSup hd β p
  let cp : {p // p ∈ girgOffDiagPairs k} → ℝ := fun p ↦
    min (((ε ^ (d + 2) / (2 : ℝ) ^ d) * girgMean w₀ τ ^ E_pair p) ^ γ) 1
  have hcp_pos : ∀ p, 0 < cp p := fun p ↦
    lt_min (Real.rpow_pos_of_pos (mul_pos (by positivity) (Real.rpow_pos_of_pos hμ _)) γ)
      zero_lt_one
  set Pw := ∏ i : Fin k, cw i
  set Px := ∏ i : {i : Fin k // 0 < i.1}, ∏ h : Fin d, cx i h
  set Pp := ∏ p ∈ (girgOffDiagPairs k).attach, cp p
  have hPw : 0 < Pw := Finset.prod_pos fun i _ ↦ hcw_pos i
  have hPx : 0 < Px := Finset.prod_pos fun i _ ↦ Finset.prod_pos fun h _ ↦ hcx_pos i h
  have hPp : 0 < Pp := Finset.prod_pos fun p _ ↦ hcp_pos p
  refine ⟨c_bin * Pw * Px * Pp, mul_pos (mul_pos (mul_pos hc_bin hPw) hPx) hPp, ?_⟩
  filter_upwards [eventually_ge_atTop (max 1 (2 * k)),
    (Filter.Tendsto.const_mul_atTop hμ tendsto_natCast_atTop_atTop).eventually_ge_atTop 1,
    Filter.eventually_all.mpr hcw_ev,
    Filter.eventually_all.mpr fun i ↦ Filter.eventually_all.mpr (hcx_ev i)]
    with n hn_max hμn hcw_n hcx_n
  have hn₁ : 1 ≤ n := (le_max_left 1 (2 * k)).trans hn_max
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn₁
  let _ := isProbabilityMeasure_girgAttrMeasure (d := d) hw₀ hτ₁ k
  let _ := isProbabilityMeasure_paretoMeasure hw₀ (sub_pos.mpr hτ₁)
  let _ : IsProbabilityMeasure (volume : Measure (UnitAddTorus (Fin d))) := by
    rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]; infer_instance
  set M := girgLocalizedTupleSet d w₀ τ n k ε α β
  have hM : MeasurableSet M := measurableSet_girgLocalizedTupleSet d w₀ τ n k ε α β
  simp_rw [girgLocalizedCliqueCount_def]
  rw [integral_girgTupleCliqueCount hw₀ hτ₁ γ hM]
  set g : GirgAttrSpace d k → ℝ := fun wx ↦ ∏ p ∈ girgOffDiagPairs k,
    girgConnProb d γ ((n : ℝ) * girgMean w₀ τ) (wx.1 p.1) (wx.1 p.2) ‖wx.2 p.1 - wx.2 p.2‖
  have hg_int : Integrable g (girgAttrMeasure d w₀ τ k) := by
    refine Integrable.of_bound (measurable_girgTupleProd γ _).aestronglyMeasurable 1
      (ae_of_all _ fun wx ↦ ?_)
    rw [Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ ↦ girgConnProb_nonneg ..)]
    exact Finset.prod_le_one₀ (fun _ _ ↦ girgConnProb_nonneg ..) fun _ _ ↦ girgConnProb_le_one ..
  set edge_lo := Pp * (n : ℝ) ^ (∑ p ∈ (girgOffDiagPairs k).attach, γ * min (E_pair p) 0)
  have h_edge : ∀ wx ∈ M, edge_lo ≤ g wx := fun wx hwx ↦ by
    dsimp only [g, edge_lo, Pp]
    rw [← Finset.prod_attach (girgOffDiagPairs k) (fun p ↦ girgConnProb d γ
      ((n : ℝ) * girgMean w₀ τ) (wx.1 p.1) (wx.1 p.2) ‖wx.2 p.1 - wx.2 p.2‖),
      Real.rpow_sum_of_pos hn_pos, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun p _ ↦ mul_nonneg (hcp_pos p).le (Real.rpow_nonneg hn_pos.le _))
      fun p _ ↦ girgLocalized_pair_connProb_ge hd hμ hγ hn₁ hμn hε₀ hwx p
  have hint_ge : edge_lo * (girgAttrMeasure d w₀ τ k).real M ≤
      ∫ wx in M, g wx ∂girgAttrMeasure d w₀ τ k := by
    rw [show edge_lo * (girgAttrMeasure d w₀ τ k).real M =
      ∫ _ in M, edge_lo ∂girgAttrMeasure d w₀ τ k by rw [setIntegral_const, smul_eq_mul, mul_comm]]
    exact setIntegral_mono_on (integrableOn_const (hs := measure_ne_top _ _))
      hg_int.integrableOn hM h_edge
  have hM_prod : (girgAttrMeasure d w₀ τ k).real M =
      (∏ i : Fin k, (paretoMeasure w₀ (τ - 1)).real (girgScaleInterval w₀ τ n ε (α i))) *
        (∏ i : {i : Fin k // 0 < i.1}, ∏ h : Fin d,
          (volume : Measure UnitAddCircle).real
            {u : UnitAddCircle | ‖u‖ ∈ girgScaleInterval w₀ τ n ε (β i h)}) := by
    have hM_eq : M = (Set.univ.pi fun i ↦ girgScaleInterval w₀ τ n ε (α i)) ×ˢ
        {x : Fin k → UnitAddTorus (Fin d) | ∀ (i : {i : Fin k // 0 < i.1}) (h : Fin d),
          ‖x i.1 h - x ⟨0, Nat.zero_lt_of_lt i.1.2⟩ h‖ ∈ girgScaleInterval w₀ τ n ε (β i h)} := by
      ext wx; simp [M, mem_girgLocalizedTupleSet]
    rw [hM_eq, girgAttrMeasure_def, measureReal_def, Measure.prod_prod, ENNReal.toReal_mul,
      Measure.pi_pi, ENNReal.toReal_prod, ← measureReal_def,
      torusLocalizedProb_eq hk₁ fun i h ↦ measurableSet_girgScaleInterval w₀ τ n ε (β i h)]; rfl
  have hw_prod : Pw * (n : ℝ) ^ ((1 - τ) * ∑ i : Fin k, α i) ≤
      ∏ i : Fin k, (paretoMeasure w₀ (τ - 1)).real (girgScaleInterval w₀ τ n ε (α i)) := by
    dsimp only [Pw]; rw [Finset.mul_sum, Real.rpow_sum_of_pos hn_pos, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun i _ ↦ mul_nonneg (hcw_pos i).le (Real.rpow_nonneg hn_pos.le _))
      fun i _ ↦ hcw_n i
  have hx_prod : Px * (n : ℝ) ^ (∑ i : {i : Fin k // 0 < i.1}, ∑ h : Fin d, β i h) ≤
      ∏ i : {i : Fin k // 0 < i.1}, ∏ h : Fin d,
        (volume : Measure UnitAddCircle).real
          {u : UnitAddCircle | ‖u‖ ∈ girgScaleInterval w₀ τ n ε (β i h)} := by
    dsimp only [Px]; rw [Real.rpow_sum_of_pos hn_pos, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun i _ ↦ mul_nonneg
      (Finset.prod_nonneg fun h _ ↦ (hcx_pos i h).le) (Real.rpow_nonneg hn_pos.le _)) fun i _ ↦ ?_
    rw [Real.rpow_sum_of_pos hn_pos, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀
      (fun h _ ↦ mul_nonneg (hcx_pos i h).le (Real.rpow_nonneg hn_pos.le _)) fun h _ ↦ hcx_n i h
  have hM_ge : Pw * Px * ((n : ℝ) ^ ((1 - τ) * ∑ i : Fin k, α i) *
        (n : ℝ) ^ (∑ i : {i : Fin k // 0 < i.1}, ∑ h : Fin d, β i h)) ≤
      (girgAttrMeasure d w₀ τ k).real M := by
    rw [hM_prod, show Pw * Px * ((n : ℝ) ^ ((1 - τ) * ∑ i : Fin k, α i) *
      (n : ℝ) ^ (∑ i : {i : Fin k // 0 < i.1}, ∑ h : Fin d, β i h)) =
      (Pw * (n : ℝ) ^ ((1 - τ) * ∑ i : Fin k, α i)) *
        (Px * (n : ℝ) ^ (∑ i : {i : Fin k // 0 < i.1}, ∑ h : Fin d, β i h)) by ring]
    exact mul_le_mul hw_prod hx_prod (mul_nonneg hPx.le (Real.rpow_nonneg hn_pos.le _))
      (Finset.prod_nonneg fun _ _ ↦ measureReal_nonneg)
  have hedge_nn : 0 ≤ edge_lo := mul_nonneg hPp.le (Real.rpow_nonneg hn_pos.le _)
  have hexp_eq : c_bin * Pw * Px * Pp * (n : ℝ) ^ girgExponent d τ γ k α β =
      (c_bin * (n : ℝ) ^ (k : ℝ)) * (edge_lo * (Pw * Px *
        ((n : ℝ) ^ ((1 - τ) * ∑ i : Fin k, α i) *
          (n : ℝ) ^ (∑ i : {i : Fin k // 0 < i.1}, ∑ h : Fin d, β i h)))) := by
    rw [girgExponent_of_pos hd]
    change c_bin * Pw * Px * Pp * (n : ℝ) ^ ((k : ℝ) + (1 - τ) * (∑ i : Fin k, α i) +
        (∑ i : {i : Fin k // 0 < i.1}, ∑ h : Fin d, β i h) +
        ∑ p ∈ (girgOffDiagPairs k).attach, γ * min (E_pair p) 0) = _
    rw [Real.rpow_add hn_pos, Real.rpow_add hn_pos, Real.rpow_add hn_pos]
    dsimp only [edge_lo]; ring
  rw [hexp_eq]
  exact mul_le_mul (hbin n ((le_max_right 1 (2 * k)).trans hn_max))
    ((mul_le_mul_of_nonneg_left hM_ge hedge_nn).trans hint_ge)
    (mul_nonneg hedge_nn (mul_nonneg (mul_nonneg hPw.le hPx.le)
      (mul_nonneg (Real.rpow_nonneg hn_pos.le _) (Real.rpow_nonneg hn_pos.le _))))
    (Nat.cast_nonneg _)

/-- Big-$O$ form of the expected localized $k$-clique lower bound:
$n^{f(\alpha, \beta)} = O(\mathbb{E}[N(\mathcal{K}_k, M_\varepsilon^{(\alpha, \beta)})])$ as
$n \to \infty$. -/
theorem thm_lowerbound_expected_isBigO {d : ℕ} (hd : 0 < d) {w₀ τ γ : ℝ} (hw₀ : 0 < w₀)
    (hτ₂ : 2 < τ) (hτ₃ : τ < 3) (hγ : 1 < γ) {k : ℕ} (hk₁ : 1 ≤ k) {ε : ℝ} (hε₀ : 0 < ε)
    (hε_half : ε < 1 / 2) (hε_w₀ : ε * w₀ < 1) {α : Fin k → ℝ} (hα : ∀ i, 0 ≤ α i)
    {β : {i : Fin k // 0 < i.1} → Fin d → ℝ} (hβ : ∀ i h, β i h ≤ 0) :
    (fun n : ℕ ↦ (n : ℝ) ^ girgExponent d τ γ k α β) =O[Filter.atTop]
      (fun n : ℕ ↦ ∫ ω, girgLocalizedCliqueCount d w₀ τ n k ε α β ω ∂girgMeasure d w₀ τ γ n) := by
  obtain ⟨c, hc_pos, hev⟩ :=
    thm_lowerbound_expected hd hw₀ hτ₂ hτ₃ hγ hk₁ hε₀ hε_half hε_w₀ hα hβ
  refine IsBigO.of_bound (1 / c) ?_
  filter_upwards [hev] with n hn
  have hpow_nn : 0 ≤ (n : ℝ) ^ girgExponent d τ γ k α β := Real.rpow_nonneg (Nat.cast_nonneg n) _
  rw [Real.norm_of_nonneg hpow_nn, Real.norm_of_nonneg ((mul_nonneg hc_pos.le hpow_nn).trans hn),
    show (n : ℝ) ^ girgExponent d τ γ k α β =
      (1 / c) * (c * (n : ℝ) ^ girgExponent d τ γ k α β) by field_simp [hc_pos.ne']]
  exact mul_le_mul_of_nonneg_left hn (by positivity)

end Papers.arxiv_2106_01875

end

end
