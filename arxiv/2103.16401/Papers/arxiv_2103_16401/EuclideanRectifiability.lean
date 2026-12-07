module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pertti Mattila, "Parabolic rectifiability,
   tangent planes and tangent measures", arXiv:2103.16401, https://arxiv.org/abs/2103.16401.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_16401.HorizontalVerticalGraphs
public import Papers.arxiv_2103_16401.MainRectifiabilityEquivalences

import Mathlib.MeasureTheory.Covering.Vitali
import TauCeti.Geometry.Euclidean.Volume.Measure

/-!
# Parabolic Implies Euclidean Rectifiability and Vertical Dimension Bounds

This module formalizes Theorem 6.1 (`\label{eucpr}`, lines 756–765) of Section 6 (`\label{euclid}`)
in Pertti Mattila's *Parabolic rectifiability, tangent planes and tangent measures*
(`arXiv:2103.16401v4`), together with reusable pointwise-cone and Vitali Hausdorff-covering lemmas:

* `ParabolicSpace.isHorizontallyLGRectifiable_of_pointwise_cone` and
  `ParabolicSpace.isVerticallyLGRectifiable_of_pointwise_cone`: pointwise cone containment implies
  LG rectifiability.
* `ParabolicSpace.hausdorffMeasure_image_le_of_vitali_cover`: Vitali covering upper bound for
  parabolic Hausdorff measure of Euclidean parameterizations.
* `ParabolicSpace.IsHorizontallyParabolicRectifiable.isEuclideanRectifiable`,
  `ParabolicSpace.IsVerticallyParabolicRectifiable.euclideanHausdorff_eq_zero`,
  `ParabolicSpace.IsVerticallyParabolicRectifiable.euclideanDimH_le`, and
  `ParabolicSpace.IsParabolicRectifiable.isEuclideanRectifiable`: Theorem 6.1 (`\label{eucpr}`).

## Formalization notes

* In Theorem 6.1 (`\label{eucpr}`, line 757), the bound $\dim_{\mathrm{H}, E}(E) \le m - 1 / 2$
  inherited from Lemma 3.3 (`\label{HVlm1}`) holds at codimension $1$ ($m = n + 1$), while for
  general $2 \le m \le n + 1$ the sharp bound is $(m + n) / 2$; the conclusion
  $\mathcal{H}^m_E(E) = 0$ holds for all $(n, m)$. See
  `Papers/arxiv-2103.16401/Counterexamples.lean` and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2103_16401

open Filter Function LinearMap MeasureTheory Measure Metric Module Set TopologicalSpace
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace ParabolicSpace

noncomputable section

/-! ### 0. Cone-to-Graph and Vitali Covering Lemmas -/

section Helpers
variable {n m : ℕ}

private lemma exists_fin_grid_Icc' {K : ℕ} (hK : 1 ≤ K) {a w t : ℝ} (hw : 0 < w)
    (hat : a ≤ t) (htK : t ≤ a + (K : ℝ) * w) :
    ∃ j : Fin K, t ∈ Icc (a + (j : ℝ) * w) (a + ((j : ℝ) + 1) * w) := by
  let j : ℕ := min (K - 1) ⌊(t - a) / w⌋₊
  have hj_lt : j < K := by omega
  refine ⟨⟨j, hj_lt⟩, ?_, ?_⟩
  · have h1 : (j : ℝ) ≤ ⌊(t - a) / w⌋₊ := by exact_mod_cast min_le_right _ _
    linarith [(le_div_iff₀ hw).1 (h1.trans (Nat.floor_le (div_nonneg (sub_nonneg.2 hat) hw.le)))]
  · by_cases hmin : ⌊(t - a) / w⌋₊ < K
    · have hj_eq : j = ⌊(t - a) / w⌋₊ := min_eq_right (by omega)
      linarith [(div_lt_iff₀ hw).1 (hj_eq ▸ Nat.lt_floor_add_one ((t - a) / w))]
    · have hj_eq : j = K - 1 := min_eq_left (by omega)
      have hadd : (((⟨j, hj_lt⟩ : Fin K) : ℝ) + 1) * w = (K : ℝ) * w := by
        dsimp; rw [hj_eq, Nat.cast_sub hK]; ring
      linarith

private lemma homNorm_proj_orthCompl_sub_le_of_same_type
    {V W : Submodule ℝ (ParabolicSpace n)}
    (hsame : (IsHorizontalPlane n m V ∧ IsHorizontalPlane n m W) ∨
      (IsVerticalPlane n m V ∧ IsVerticalPlane n m W))
    (u : ParabolicSpace n) :
    (proj (orthCompl W) u).homNorm ≤
      (proj (orthCompl V) u).homNorm + ‖spatialProj V - spatialProj W‖ * u.homNorm := by
  have hdiff : proj (orthCompl W) u - proj (orthCompl V) u =
      ⟨(spatialProj V - spatialProj W) u.x, 0⟩ := by
    rw [proj_orthCompl_apply, proj_orthCompl_apply]
    rcases hsame with ⟨hhV, hhW⟩ | ⟨hvV, hvW⟩
    · rw [proj_apply_of_le_horizontal hhV.2.2.1, proj_apply_of_le_horizontal hhW.2.2.1]
      ext <;> simp [spatialProj_apply]
    · rw [proj_apply_of_verticalAxis_le hvV.2.2.1, proj_apply_of_verticalAxis_le hvW.2.2.1]
      ext <;> simp [spatialProj_apply]
  have hnorm_diff : (proj (orthCompl W) u - proj (orthCompl V) u).homNorm ≤
      ‖spatialProj V - spatialProj W‖ * u.homNorm := by
    rw [hdiff, homNorm_def, abs_zero, add_zero, Real.sqrt_sq (norm_nonneg _)]
    exact ((spatialProj V - spatialProj W).le_opNorm u.x).trans
      (mul_le_mul_of_nonneg_left (norm_x_le_homNorm u) (norm_nonneg _))
  calc (proj (orthCompl W) u).homNorm
      = (proj (orthCompl V) u + (proj (orthCompl W) u - proj (orthCompl V) u)).homNorm := by
        rw [add_sub_cancel]
    _ ≤ (proj (orthCompl V) u).homNorm +
          (proj (orthCompl W) u - proj (orthCompl V) u).homNorm := homNorm_add_le _ _
    _ ≤ (proj (orthCompl V) u).homNorm + ‖spatialProj V - spatialProj W‖ * u.homNorm :=
        add_le_add le_rfl hnorm_diff

private lemma aperture_of_lip {L : ℝ} (hL : 0 < L) :
    ∃ s ∈ Ioo (0 : ℝ) 1, s / √(1 - s ^ 2) ≤ L := by
  let s : ℝ := L / (2 * √(L ^ 2 + 1))
  have hs0 : 0 < s := by positivity
  have hs1 : s < 1 := (div_lt_one (by positivity)).2 (by
    have h1 : L ≤ √(L ^ 2 + 1) := by
      conv_lhs => rw [← Real.sqrt_sq hL.le]
      exact Real.sqrt_le_sqrt (by linarith)
    linarith [Real.sqrt_pos.2 (by positivity : 0 < L ^ 2 + 1)])
  refine ⟨s, ⟨hs0, hs1⟩, ?_⟩
  have hden : 0 < 1 - s ^ 2 := by nlinarith
  have hsq : (s / √(1 - s ^ 2)) ^ 2 ≤ L ^ 2 := by
    rw [div_pow, Real.sq_sqrt hden.le, div_le_iff₀ hden]
    have hs2 : s ^ 2 = L ^ 2 / (4 * (L ^ 2 + 1)) := by
      dsimp [s]; rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
    rw [hs2]; field_simp [(by positivity : (0 : ℝ) < 4 * (L ^ 2 + 1)).ne']
    nlinarith [sq_nonneg L, sq_nonneg (L ^ 2)]
  simpa only [Real.sqrt_sq (by positivity : 0 ≤ s / √(1 - s ^ 2)), Real.sqrt_sq hL.le] using
    Real.sqrt_le_sqrt hsq

/-- Pointwise horizontal parabolic cone containment at all apertures $s \in (0, 1)$ implies
horizontal LG $m$-rectifiability. -/
theorem isHorizontallyLGRectifiable_of_pointwise_cone
    {B : Set (ParabolicSpace n)}
    (hcone : ∀ p ∈ B, ∃ V : Submodule ℝ (ParabolicSpace n), IsHorizontalPlane n m V ∧
      ∀ s ∈ Ioo (0 : ℝ) 1, ∃ r > 0, ∀ q ∈ B, q ≠ p → dist q p < r → q ∈ parabolicCone p V s) :
    IsHorizontallyLGRectifiable n m B := by
  classical
  rcases B.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀B⟩
  · exact isHorizontallyLGRectifiable_iff.2 fun L _ ↦
      ⟨∅, countable_empty, fun _ h ↦ h.elim, by simp⟩
  obtain ⟨V₀, hV₀, _⟩ := hcone p₀ hp₀B
  refine isHorizontallyLGRectifiable_iff.2 fun L hL ↦ ?_
  obtain ⟨s, ⟨hs0, hs1⟩, hsL⟩ := aperture_of_lip hL
  let PSet : Set (HomogeneousPlane n m) := {W | IsHorizontalPlane n m W.1}
  obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense PSet
  have hD_ne : D.Nonempty := by
    let v₀_pt : PSet := ⟨(⟨V₀, Or.inl hV₀⟩ : HomogeneousPlane n m), hV₀⟩
    obtain ⟨w, hwD, _⟩ := Metric.mem_closure_iff.1 (hD_dense v₀_pt) 1 one_pos
    exact ⟨w, hwD⟩
  obtain ⟨Wseq, hW_range⟩ := hD_cnt.exists_eq_range hD_ne
  obtain ⟨c, hc_dense⟩ := TopologicalSpace.exists_dense_seq (ParabolicSpace n)
  let piece (idx : ℕ × ℕ × ℕ) : Set (ParabolicSpace n) :=
    {p ∈ B | dist p (c idx.2.1) < 1 / (2 * ((idx.2.2 : ℝ) + 1)) ∧
      ∀ q ∈ B, q ≠ p → dist q p < 1 / ((idx.2.2 : ℝ) + 1) →
        q ∈ parabolicCone p (Wseq idx.1).1.1 s}
  let S : Set (Set (ParabolicSpace n)) := Set.range piece
  refine ⟨S, countable_range _, ?_, ?_⟩
  · rintro _ ⟨idx, rfl⟩
    have hhW : IsHorizontalPlane n m (Wseq idx.1).1.1 := (Wseq idx.1).2
    have hsub_cone : ∀ p ∈ piece idx,
        (piece idx \ {p}) \ parabolicCone p (Wseq idx.1).1.1 s = ∅ := fun p hp ↦ by
      rw [eq_empty_iff_forall_notMem]
      rintro q ⟨⟨hq, hqp⟩, hnot⟩
      have hdist : dist q p < 1 / ((idx.2.2 : ℝ) + 1) := by
        have h1 := hq.2.1; have h2 := hp.2.1
        rw [dist_comm] at h2
        have hsum : 1 / (2 * ((idx.2.2 : ℝ) + 1)) + 1 / (2 * ((idx.2.2 : ℝ) + 1)) =
            1 / ((idx.2.2 : ℝ) + 1) := by field_simp; ring
        linarith [dist_triangle q (c idx.2.1) p]
      exact hnot (hp.2.2 q hq.1 hqp hdist)
    obtain ⟨_, _, A, g, hg, hG_eq⟩ := isLipschitzGraphOver_iff.1
      (isLipschitzGraphOver_of_subset_parabolicCone (Or.inl hhW) hs0 hs1 hsub_cone)
    exact isHorizontalLipschitzGraphWith_iff.2 ⟨hL, (Wseq idx.1).1.1, hhW, A, g,
      hg.mono_const hsL, hG_eq⟩
  · have hcov : B ⊆ ⋃₀ S := fun p hpB ↦ by
      obtain ⟨V, hhV, hp_cone⟩ := hcone p hpB
      obtain ⟨r, hr_pos, hr⟩ := hp_cone (s / 2) ⟨half_pos hs0, by linarith⟩
      let v_pt : PSet := ⟨(⟨V, Or.inl hhV⟩ : HomogeneousPlane n m), hhV⟩
      obtain ⟨w₀, hw₀D, hw₀_dist⟩ := Metric.mem_closure_iff.1
        (hD_dense v_pt) (s / 2) (half_pos hs0)
      obtain ⟨i, hi⟩ := hW_range ▸ hw₀D
      have hdist_VW : ‖spatialProj V - spatialProj (Wseq i).1.1‖ < s / 2 := by
        have h1 : dist v_pt.1 w₀.1 < s / 2 := Subtype.dist_eq v_pt w₀ ▸ hw₀_dist
        have hi' : (Wseq i).1 = w₀.1 := congrArg Subtype.val hi
        rw [← hi', dist_homogeneousPlane_eq_opNorm] at h1
        exact h1
      obtain ⟨q_idx, hq_idx⟩ := exists_nat_one_div_lt hr_pos
      obtain ⟨l, hl⟩ := Metric.mem_closure_range_iff.1 (hc_dense p)
        (1 / (2 * ((q_idx : ℝ) + 1))) (by positivity)
      refine mem_sUnion.2 ⟨piece (i, l, q_idx), ⟨(i, l, q_idx), rfl⟩, hpB, hl,
        fun q hqB hqp hdist ↦ ?_⟩
      have h1 := mem_parabolicCone.1 (hr q hqB hqp (hdist.trans hq_idx))
      have hpos : 0 < (q - p).homNorm := homNorm_pos.2 (sub_ne_zero.2 hqp)
      have h2 := homNorm_proj_orthCompl_sub_le_of_same_type
        (Or.inl ⟨hhV, (Wseq i).2⟩) (q - p)
      have h3 : ‖spatialProj V - spatialProj (Wseq i).1.1‖ * (q - p).homNorm <
          (s / 2) * (q - p).homNorm := mul_lt_mul_of_pos_right hdist_VW hpos
      exact mem_parabolicCone.2 (by linarith)
    rw [sdiff_eq_empty.2 hcov, measure_empty]

/-- Pointwise vertical parabolic cone containment at all apertures $s \in (0, 1)$ implies
vertical LG $m$-rectifiability. -/
theorem isVerticallyLGRectifiable_of_pointwise_cone
    {B : Set (ParabolicSpace n)}
    (hcone : ∀ p ∈ B, ∃ V : Submodule ℝ (ParabolicSpace n), IsVerticalPlane n m V ∧
      ∀ s ∈ Ioo (0 : ℝ) 1, ∃ r > 0, ∀ q ∈ B, q ≠ p → dist q p < r → q ∈ parabolicCone p V s) :
    IsVerticallyLGRectifiable n m B := by
  classical
  rcases B.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀B⟩
  · exact isVerticallyLGRectifiable_iff.2 fun L _ ↦
      ⟨∅, countable_empty, fun _ h ↦ h.elim, by simp⟩
  obtain ⟨V₀, hV₀, _⟩ := hcone p₀ hp₀B
  refine isVerticallyLGRectifiable_iff.2 fun L hL ↦ ?_
  obtain ⟨s, ⟨hs0, hs1⟩, hsL⟩ := aperture_of_lip hL
  let PSet : Set (HomogeneousPlane n m) := {W | IsVerticalPlane n m W.1}
  obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense PSet
  have hD_ne : D.Nonempty := by
    let v₀_pt : PSet := ⟨(⟨V₀, Or.inr hV₀⟩ : HomogeneousPlane n m), hV₀⟩
    obtain ⟨w, hwD, _⟩ := Metric.mem_closure_iff.1 (hD_dense v₀_pt) 1 one_pos
    exact ⟨w, hwD⟩
  obtain ⟨Wseq, hW_range⟩ := hD_cnt.exists_eq_range hD_ne
  obtain ⟨c, hc_dense⟩ := TopologicalSpace.exists_dense_seq (ParabolicSpace n)
  let piece (idx : ℕ × ℕ × ℕ) : Set (ParabolicSpace n) :=
    {p ∈ B | dist p (c idx.2.1) < 1 / (2 * ((idx.2.2 : ℝ) + 1)) ∧
      ∀ q ∈ B, q ≠ p → dist q p < 1 / ((idx.2.2 : ℝ) + 1) →
        q ∈ parabolicCone p (Wseq idx.1).1.1 s}
  let S : Set (Set (ParabolicSpace n)) := Set.range piece
  refine ⟨S, countable_range _, ?_, ?_⟩
  · rintro _ ⟨idx, rfl⟩
    have hvW : IsVerticalPlane n m (Wseq idx.1).1.1 := (Wseq idx.1).2
    have hsub_cone : ∀ p ∈ piece idx,
        (piece idx \ {p}) \ parabolicCone p (Wseq idx.1).1.1 s = ∅ := fun p hp ↦ by
      rw [eq_empty_iff_forall_notMem]
      rintro q ⟨⟨hq, hqp⟩, hnot⟩
      have hdist : dist q p < 1 / ((idx.2.2 : ℝ) + 1) := by
        have h1 := hq.2.1; have h2 := hp.2.1
        rw [dist_comm] at h2
        have hsum : 1 / (2 * ((idx.2.2 : ℝ) + 1)) + 1 / (2 * ((idx.2.2 : ℝ) + 1)) =
            1 / ((idx.2.2 : ℝ) + 1) := by field_simp; ring
        linarith [dist_triangle q (c idx.2.1) p]
      exact hnot (hp.2.2 q hq.1 hqp hdist)
    obtain ⟨_, _, A, g, hg, hG_eq⟩ := isLipschitzGraphOver_iff.1
      (isLipschitzGraphOver_of_subset_parabolicCone (Or.inr hvW) hs0 hs1 hsub_cone)
    exact isVerticalLipschitzGraphWith_iff.2 ⟨hL, (Wseq idx.1).1.1, hvW, A, g,
      hg.mono_const hsL, hG_eq⟩
  · have hcov : B ⊆ ⋃₀ S := fun p hpB ↦ by
      obtain ⟨V, hvV, hp_cone⟩ := hcone p hpB
      obtain ⟨r, hr_pos, hr⟩ := hp_cone (s / 2) ⟨half_pos hs0, by linarith⟩
      let v_pt : PSet := ⟨(⟨V, Or.inr hvV⟩ : HomogeneousPlane n m), hvV⟩
      obtain ⟨w₀, hw₀D, hw₀_dist⟩ := Metric.mem_closure_iff.1
        (hD_dense v_pt) (s / 2) (half_pos hs0)
      obtain ⟨i, hi⟩ := hW_range ▸ hw₀D
      have hdist_VW : ‖spatialProj V - spatialProj (Wseq i).1.1‖ < s / 2 := by
        have h1 : dist v_pt.1 w₀.1 < s / 2 := Subtype.dist_eq v_pt w₀ ▸ hw₀_dist
        have hi' : (Wseq i).1 = w₀.1 := congrArg Subtype.val hi
        rw [← hi', dist_homogeneousPlane_eq_opNorm] at h1
        exact h1
      obtain ⟨q_idx, hq_idx⟩ := exists_nat_one_div_lt hr_pos
      obtain ⟨l, hl⟩ := Metric.mem_closure_range_iff.1 (hc_dense p)
        (1 / (2 * ((q_idx : ℝ) + 1))) (by positivity)
      refine mem_sUnion.2 ⟨piece (i, l, q_idx), ⟨(i, l, q_idx), rfl⟩, hpB, hl,
        fun q hqB hqp hdist ↦ ?_⟩
      have h1 := mem_parabolicCone.1 (hr q hqB hqp (hdist.trans hq_idx))
      have hpos : 0 < (q - p).homNorm := homNorm_pos.2 (sub_ne_zero.2 hqp)
      have h2 := homNorm_proj_orthCompl_sub_le_of_same_type
        (Or.inr ⟨hvV, (Wseq i).2⟩) (q - p)
      have h3 : ‖spatialProj V - spatialProj (Wseq i).1.1‖ * (q - p).homNorm <
          (s / 2) * (q - p).homNorm := mul_lt_mul_of_pos_right hdist_VW hpos
      exact mem_parabolicCone.2 (by linarith)
    rw [sdiff_eq_empty.2 hcov, measure_empty]

/-- Vitali ball-covering bound for $s$-dimensional Hausdorff measure of an image
$f '' G \subseteq \mathbb{P}^n$ over a bounded subset $G \subseteq \overline{B}(0, R)$ of
$\mathbb{R}^d$. -/
theorem hausdorffMeasure_image_le_of_vitali_cover
    {d : ℕ} {s : ℝ} {R : ℝ}
    {G : Set (EuclideanSpace ℝ (Fin d))} (hG_bdd : G ⊆ closedBall 0 R)
    {f : EuclideanSpace ℝ (Fin d) → ParabolicSpace n}
    {C_diam C_sum : ℝ} (hCd : 0 < C_diam) (hCs : 0 ≤ C_sum) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hcover : ∀ ⦃rad : ℝ⦄, 0 < rad → rad ≤ r₀ → ∀ u₀ ∈ G,
      ∃ (M : ℕ) (B : Fin M → Set (ParabolicSpace n)),
        f '' (G ∩ closedBall u₀ (5 * rad)) ⊆ ⋃ j : Fin M, B j ∧
        (∀ j, ediam (B j) ≤ ENNReal.ofReal (C_diam * rad)) ∧
        (∑ j : Fin M, ediam (B j) ^ s) ≤ ENNReal.ofReal (C_sum * rad ^ d)) :
    μH[s] (f '' G) ≤
      ENNReal.ofReal C_sum *
        ((volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹ *
          volume (closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + 1))) := by
  classical
  let ω : ℝ≥0∞ := volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hω0 : ω ≠ 0 := (isOpen_ball.measure_pos volume (nonempty_ball.2 zero_lt_one)).ne'
  have hωtop : ω ≠ ⊤ := ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1
    ).measure_lt_top.trans_le' (measure_mono ball_subset_closedBall)).ne
  have h2d0 : (2 : ℝ≥0∞) ^ d ≠ 0 := pow_ne_zero d two_ne_zero
  have h2dtop : (2 : ℝ≥0∞) ^ d ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  rw [hausdorffMeasure_apply]
  refine iSup₂_le fun R_diam hR_diam ↦ ?_
  let r_cap : ℝ := if R_diam = ⊤ then 1 else R_diam.toReal / (2 * C_diam)
  have hrcap_pos : 0 < r_cap := by
    dsimp [r_cap]; split_ifs with htop
    · exact one_pos
    · exact div_pos (ENNReal.toReal_pos hR_diam.ne' htop) (by positivity)
  let rad : ℝ := min (min r₀ 1) r_cap
  have hrad_pos : 0 < rad := lt_min (lt_min hr₀ one_pos) hrcap_pos
  have hrad_r₀ : rad ≤ r₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hrad_one : rad ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hCrad_le : ENNReal.ofReal (C_diam * rad) ≤ R_diam := by
    by_cases htop : R_diam = ⊤
    · rw [htop]; exact le_top
    · have hrcap_eq : r_cap = R_diam.toReal / (2 * C_diam) := by simp [r_cap, htop]
      have hle_rcap : rad ≤ R_diam.toReal / (2 * C_diam) :=
        (min_le_right (min r₀ 1) r_cap).trans_eq hrcap_eq
      have hmul : C_diam * rad ≤ R_diam.toReal := by
        have h1 := mul_le_mul_of_nonneg_left hle_rcap hCd.le
        have h2 : C_diam * (R_diam.toReal / (2 * C_diam)) = R_diam.toReal / 2 := by
          field_simp [hCd.ne']
        linarith [ENNReal.toReal_nonneg (a := R_diam)]
      exact (ENNReal.ofReal_le_ofReal hmul).trans_eq (ENNReal.ofReal_toReal htop)
  obtain ⟨I_set, hIG, hI_disj, hI_cov⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall G _root_.id
      (fun _ ↦ rad) rad (fun _ _ ↦ le_rfl) 5 (by norm_num)
  have hI_cnt : I_set.Countable :=
    (hI_disj.mono fun _ ↦ ball_subset_closedBall).countable_of_isOpen
      (fun _ _ ↦ isOpen_ball) (fun p _ ↦ ⟨p, mem_ball_self hrad_pos⟩)
  have : Countable I_set := hI_cnt.to_subtype
  choose M_of B_of hB_cov hB_diam hB_sum using
    fun u : I_set ↦ hcover hrad_pos hrad_r₀ u.1 (hIG u.2)
  let J : Type := Σ u : I_set, Fin (M_of u)
  have : Countable J := inferInstance
  obtain ⟨emb, hemb_inj⟩ := Countable.exists_injective_nat J
  let U_seq : ℕ → Set (ParabolicSpace n) := fun k ↦
    if hk : ∃ uj : J, emb uj = k then B_of hk.choose.1 hk.choose.2 else ∅
  have hU_emb : ∀ uj : J, U_seq (emb uj) = B_of uj.1 uj.2 := fun uj ↦ by
    have hex : ∃ uj' : J, emb uj' = emb uj := ⟨uj, rfl⟩
    simp only [U_seq, hex, ↓reduceDIte]
    have heq : hex.choose = uj := hemb_inj hex.choose_spec
    rw [heq]
  have hU_cov : f '' G ⊆ ⋃ k : ℕ, U_seq k := by
    rintro _ ⟨x, hxG, rfl⟩
    obtain ⟨u₀, hu₀I, hball⟩ := hI_cov x hxG
    let u : I_set := ⟨u₀, hu₀I⟩
    have hx5 : f x ∈ f '' (G ∩ closedBall u.1 (5 * rad)) :=
      ⟨x, ⟨hxG, hball (mem_closedBall_self hrad_pos.le)⟩, rfl⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hB_cov u hx5)
    exact mem_iUnion.2 ⟨emb ⟨u, j⟩, by rw [hU_emb ⟨u, j⟩]; exact hj⟩
  have hU_diam : ∀ k, ediam (U_seq k) ≤ R_diam := fun k ↦ by
    dsimp [U_seq]
    split_ifs with hk
    · exact (hB_diam hk.choose.1 hk.choose.2).trans hCrad_le
    · simp
  refine iInf_le_of_le U_seq (iInf_le_of_le hU_cov (iInf_le_of_le hU_diam ?_))
  have htsum_eq :
      (∑' k : ℕ, ⨆ (_ : (U_seq k).Nonempty), ediam (U_seq k) ^ s) =
        ∑' uj : J, ⨆ (_ : (B_of uj.1 uj.2).Nonempty), ediam (B_of uj.1 uj.2) ^ s := by
    rw [← Function.Injective.tsum_eq hemb_inj fun k hk ↦ by
      rw [Function.mem_support] at hk
      by_contra hnr
      have hno : ¬ ∃ uj : J, emb uj = k := fun ⟨uj, huj⟩ ↦ hnr ⟨uj, huj⟩
      have hU_emp : U_seq k = ∅ := by simp [U_seq, hno]
      exact hk (by simp [hU_emp])]
    exact tsum_congr fun uj ↦ by rw [hU_emb uj]
  rw [htsum_eq, tsum_sigma']
  have hvol_ball : ∀ u : I_set,
      ENNReal.ofReal (rad ^ d) = ω⁻¹ * volume (closedBall u.1 rad) := fun u ↦ by
    have hv : volume (closedBall u.1 rad) = ω * ENNReal.ofReal (rad ^ d) := by
      rw [EuclideanSpace.volume_closedBall_eq_div_mul u.1 hrad_pos.le,
        ENNReal.ofReal_rpow_of_pos (by positivity : 0 < 2 * rad), Real.rpow_natCast,
        mul_pow, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow zero_le_two,
        ENNReal.ofReal_ofNat, div_eq_mul_inv, mul_assoc, ← mul_assoc ((2 : ℝ≥0∞) ^ d)⁻¹,
        ENNReal.inv_mul_cancel h2d0 h2dtop, one_mul]
    rw [hv, ← mul_assoc, ENNReal.inv_mul_cancel hω0 hωtop, one_mul]
  have hu_le : ∀ u : I_set,
      (∑' j : Fin (M_of u), ⨆ (_ : (B_of u j).Nonempty), ediam (B_of u j) ^ s) ≤
        ENNReal.ofReal C_sum * (ω⁻¹ * volume (closedBall u.1 rad)) := fun u ↦ by
    rw [tsum_fintype]
    calc (∑ j : Fin (M_of u), ⨆ (_ : (B_of u j).Nonempty), ediam (B_of u j) ^ s)
        ≤ ∑ j : Fin (M_of u), ediam (B_of u j) ^ s :=
          Finset.sum_le_sum fun j _ ↦ iSup_le fun _ ↦ le_rfl
      _ ≤ ENNReal.ofReal (C_sum * rad ^ d) := hB_sum u
      _ = ENNReal.ofReal C_sum * (ω⁻¹ * volume (closedBall u.1 rad)) := by
          rw [ENNReal.ofReal_mul hCs, hvol_ball u]
  have hI_pair : Pairwise (Disjoint on fun u : I_set ↦ closedBall u.1 rad) :=
    fun u₁ u₂ hne ↦ hI_disj u₁.2 u₂.2 (Subtype.coe_ne_coe.2 hne)
  have hI_meas : ∀ u : I_set, MeasurableSet (closedBall u.1 rad) :=
    fun _ ↦ measurableSet_closedBall
  have hI_sub : (⋃ u : I_set, closedBall u.1 rad) ⊆ closedBall 0 (R + 1) := by
    refine iUnion_subset fun u z hz ↦ mem_closedBall.2 ?_
    have huR := mem_closedBall.1 (hG_bdd (hIG u.2))
    linarith [dist_triangle z u.1 0, mem_closedBall.1 hz]
  calc (∑' u : I_set, ∑' j : Fin (M_of u),
          ⨆ (_ : (B_of u j).Nonempty), ediam (B_of u j) ^ s)
      ≤ ∑' u : I_set, ENNReal.ofReal C_sum * (ω⁻¹ * volume (closedBall u.1 rad)) :=
        tsum_le_tsum hu_le
    _ = ENNReal.ofReal C_sum * (ω⁻¹ * ∑' u : I_set, volume (closedBall u.1 rad)) := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
    _ = ENNReal.ofReal C_sum * (ω⁻¹ * volume (⋃ u : I_set, closedBall u.1 rad)) := by
        rw [measure_iUnion hI_pair hI_meas]
    _ ≤ ENNReal.ofReal C_sum * (ω⁻¹ * volume (closedBall 0 (R + 1))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (measure_mono hI_sub) zero_le) zero_le

end Helpers

/-! ### 1. Parabolic vs. Euclidean Rectifiability (Theorem 6.1 `\label{eucpr}`) -/

section Theorem6_1
variable {n m : ℕ}

/-- Every horizontally parabolic $m$-rectifiable set is Euclidean $m$-rectifiable
(first half of Theorem 6.1 `\label{eucpr}`, `main.tex` lines 761–762). -/
theorem IsHorizontallyParabolicRectifiable.isEuclideanRectifiable
    {E : Set (ParabolicSpace n)} (hE : IsHorizontallyParabolicRectifiable n m E) :
    IsEuclideanRectifiable n m E := by
  obtain ⟨S, hS_cnt, hS_G, hS_cov⟩ :=
    isHorizontallyLGRectifiable_iff.1 (isHorizontallyParabolicRectifiable_iff.1 hE) 1 zero_lt_one
  rw [isEuclideanRectifiable_iff]
  have hU_rect : TauCeti.CountablyRectifiable m (toEuclidean '' ⋃₀ S) := by
    rw [image_sUnion]
    refine TauCeti.CountablyRectifiable.sUnion (hS_cnt.image _) ?_
    rintro _ ⟨G, hGS, rfl⟩
    exact isEuclideanRectifiable_iff.1 (isEuclideanRectifiable_of_isHorizontalLipschitzGraph
      (isHorizontalLipschitzGraph_iff.2 ⟨1, hS_G G hGS⟩))
  have hdiff_null : μHE[m] (toEuclidean '' E \ toEuclidean '' ⋃₀ S) = 0 := by
    have hsub : toEuclidean '' E \ toEuclidean '' ⋃₀ S ⊆ toEuclidean '' (E \ ⋃₀ S) :=
      subset_image_sdiff toEuclidean E (⋃₀ S)
    refine measure_mono_null hsub ?_
    rw [MeasureTheory.Measure.euclideanHausdorffMeasure_eq_zero_iff, ← euclideanHausdorff_def]
    exact euclideanHausdorff_eq_zero_of_hausdorffMeasure_eq_zero (Nat.cast_nonneg m) hS_cov
  exact hU_rect.mono_ae (ae_subset.2 hdiff_null)

/-- Every vertically parabolic $m$-rectifiable set satisfies $\mathcal{H}^m_E(E) = 0$
(final claim of Theorem 6.1 `\label{eucpr}`, `main.tex` line 757). -/
theorem IsVerticallyParabolicRectifiable.euclideanHausdorff_eq_zero
    {E : Set (ParabolicSpace n)} (hE : IsVerticallyParabolicRectifiable n m E) :
    euclideanHausdorff (m : ℝ) E = 0 := by
  have hE_lg : IsVerticallyLGRectifiable n m E := isVerticallyParabolicRectifiable_iff.1 hE
  obtain ⟨S, hS_cnt, hS_G, hS_cov⟩ := isVerticallyLGRectifiable_iff.1 hE_lg 1 zero_lt_one
  have : Countable S := hS_cnt.to_subtype
  have hpiece : ∀ (G : S) (R : ℕ),
      euclideanHausdorff (m : ℝ) (E ∩ G.1 ∩ closedBall 0 ((R : ℝ) + 1)) = 0 := fun G R ↦ by
    let F : Set (ParabolicSpace n) := E ∩ G.1 ∩ closedBall 0 ((R : ℝ) + 1)
    have hF_lg : IsVerticallyLGRectifiable n m F := isVerticallyLGRectifiable_iff.2 fun L hL ↦ by
      obtain ⟨SL, hSL_cnt, hSL_G, hSL_cov⟩ := isVerticallyLGRectifiable_iff.1 hE_lg L hL
      exact ⟨SL, hSL_cnt, hSL_G,
        measure_mono_null (sdiff_le_sdiff (inter_subset_left.trans inter_subset_left) Subset.rfl)
          hSL_cov⟩
    have hG_lip : IsLipschitzGraph n m G.1 := by
      obtain ⟨h1, V, hvV, A, g, hg, hG_eq⟩ := isVerticalLipschitzGraphWith_iff.1 (hS_G G.1 G.2)
      exact isLipschitzGraph_iff.2 ⟨1, isLipschitzGraphWith_iff.2
        ⟨V, isLipschitzGraphOver_iff.2 ⟨h1, Or.inr hvV, A, g, hg, hG_eq⟩⟩⟩
    have hF_fin : μH[(m : ℝ)] F ≠ ⊤ := by
      have hsub : F ⊆ G.1 ∩ closedBall 0 ((R : ℝ) + 1) :=
        fun _ hp ↦ ⟨hp.1.2, hp.2⟩
      exact ((measure_mono hsub).trans_lt
        (hausdorffMeasure_inter_closedBall_lt_top_of_isLipschitzGraph hG_lip 0 _)).ne
    exact euclideanHausdorff_eq_zero_of_isVerticallyLGRectifiable hF_lg hF_fin
  have hcov : toEuclidean '' E ⊆
      toEuclidean '' (E \ ⋃₀ S) ∪
        ⋃ (G : S) (R : ℕ), toEuclidean '' (E ∩ G.1 ∩ closedBall 0 ((R : ℝ) + 1)) := by
    rintro _ ⟨p, hpE, rfl⟩
    by_cases hpS : p ∈ ⋃₀ S
    · obtain ⟨G, hGS, hpG⟩ := mem_sUnion.1 hpS
      obtain ⟨R, hR⟩ := exists_nat_gt (dist p 0)
      exact Or.inr (mem_iUnion.2 ⟨⟨G, hGS⟩, mem_iUnion.2 ⟨R,
        ⟨p, ⟨⟨hpE, hpG⟩, mem_closedBall.2 (by linarith)⟩, rfl⟩⟩⟩)
    · exact Or.inl ⟨p, ⟨hpE, hpS⟩, rfl⟩
  rw [euclideanHausdorff_def]
  refine measure_mono_null hcov (measure_union_null ?_ ?_)
  · rw [← euclideanHausdorff_def]
    exact euclideanHausdorff_eq_zero_of_hausdorffMeasure_eq_zero (Nat.cast_nonneg m) hS_cov
  · exact measure_iUnion_null fun G ↦ measure_iUnion_null fun R ↦ by
      rw [← euclideanHausdorff_def]; exact hpiece G R

private lemma euclideanDimH_le_of_hausdorffMeasure_eq_zero
    {N : Set (ParabolicSpace n)} (hN : μH[(m : ℝ)] N = 0) :
    euclideanDimH N ≤ ((m : ℝ≥0∞) + n) / 2 := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · have hemp : N = ∅ := eq_empty_of_forall_notMem fun p hp ↦ by
      have h1 : (1 : ℝ≥0∞) ≤ μH[(0 : ℝ)] N := by
        rw [← hausdorffMeasure_zero_singleton p]
        exact measure_mono (singleton_subset_iff.2 hp)
      rw [Nat.cast_zero] at hN; rw [hN] at h1; exact not_le_of_gt zero_lt_one h1
    simp [hemp, euclideanDimH_def]
  let s : ℝ := ((m : ℝ) + n) / 2
  have hs_pos : 0 < s := by dsimp [s]; positivity
  have hcast : ENNReal.ofReal s = ((m : ℝ≥0∞) + n) / 2 := by
    dsimp [s]
    rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_add (Nat.cast_nonneg m)
      (Nat.cast_nonneg n), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
  suffices hzero : μH[s] (toEuclidean '' N) = 0 by
    let s_nn : ℝ≥0 := Real.toNNReal s
    have hsnn_coe : (s_nn : ℝ) = s := Real.coe_toNNReal s hs_pos.le
    have hsnn_enn : (s_nn : ℝ≥0∞) = ENNReal.ofReal s := rfl
    rw [euclideanDimH_def, ← hcast, ← hsnn_enn]
    refine dimH_le_of_hausdorffMeasure_ne_top (d := s_nn) ?_
    rw [hsnn_coe, hzero]
    exact ENNReal.zero_ne_top
  let C : ℝ := (3 : ℝ) ^ n * (√((n : ℝ) + 4)) ^ s
  have hC_pos : 0 < C := by dsimp [C]; positivity
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) zero_le
  rw [zero_add, hausdorffMeasure_apply]
  refine iSup₂_le fun R_diam hR_diam ↦ ?_
  let r_cap : ℝ := if R_diam = ⊤ then 1 / 2 else min (1 / 2) (R_diam.toReal / (2 * √((n : ℝ) + 4)))
  have hrcap_pos : 0 < r_cap := by
    dsimp [r_cap]; split_ifs with htop
    · norm_num
    · exact lt_min (by norm_num) (div_pos (ENNReal.toReal_pos hR_diam.ne' htop) (by positivity))
  have hrcap_half : r_cap ≤ 1 / 2 := by
    dsimp [r_cap]; split_ifs <;> [exact le_rfl; exact min_le_left _ _]
  let δ_P : ℝ≥0∞ := ENNReal.ofReal r_cap
  have hδP_pos : 0 < δ_P := ENNReal.ofReal_pos.2 hrcap_pos
  have hN_eq : μH[(m : ℝ)] N = ⨆ (r : ℝ≥0∞) (_ : 0 < r),
      ⨅ (t : ℕ → Set (ParabolicSpace n)) (_ : N ⊆ ⋃ i, t i) (_ : ∀ i, ediam (t i) ≤ r),
        ∑' i, ⨆ (_ : (t i).Nonempty), ediam (t i) ^ (m : ℝ) := hausdorffMeasure_apply _ _
  have hN_inf : (⨅ (t : ℕ → Set (ParabolicSpace n)) (_ : N ⊆ ⋃ i, t i)
      (_ : ∀ i, ediam (t i) ≤ δ_P),
      ∑' i, ⨆ (_ : (t i).Nonempty), ediam (t i) ^ (m : ℝ)) = 0 :=
    nonpos_iff_eq_zero.1 ((le_iSup₂ δ_P hδP_pos).trans_eq (hN_eq.symm.trans hN))
  let η : ℝ≥0∞ := (ε : ℝ≥0∞) / ENNReal.ofReal (C + 1)
  have hη_pos : 0 < η := ENNReal.div_pos (ENNReal.coe_pos.2 hε).ne' ENNReal.ofReal_ne_top
  have hlt_inf : (⨅ (t : ℕ → Set (ParabolicSpace n)) (_ : N ⊆ ⋃ i, t i)
      (_ : ∀ i, ediam (t i) ≤ δ_P),
      ∑' i, ⨆ (_ : (t i).Nonempty), ediam (t i) ^ (m : ℝ)) < η := hN_inf ▸ hη_pos
  obtain ⟨t, hlt1⟩ := iInf_lt_iff.1 hlt_inf
  obtain ⟨ht_cov, hlt2⟩ := iInf_lt_iff.1 hlt1
  obtain ⟨ht_diam, ht_sum⟩ := iInf_lt_iff.1 hlt2
  let d_of (i : ℕ) : ℝ := (ediam (t i ∩ N)).toReal
  have hlt_top : ∀ i, ediam (t i ∩ N) < ⊤ := fun i ↦
    ((ediam_mono inter_subset_left).trans (ht_diam i)).trans_lt ENNReal.ofReal_lt_top
  have hd_le_rcap : ∀ i, d_of i ≤ r_cap := fun i ↦
    ENNReal.toReal_le_of_le_ofReal hrcap_pos.le
      ((ediam_mono inter_subset_left).trans (ht_diam i))
  let K_of (i : ℕ) : ℕ := if 0 < d_of i then ⌈2 / d_of i⌉₊ else 1
  let B_sub (i : ℕ) (α : Fin n → Fin (K_of i)) : Set (ParabolicEuclidean n) :=
    if hne : (t i ∩ N).Nonempty then
      if hd : 0 < d_of i then
        let p₀ := hne.some
        toEuclidean '' {p ∈ t i ∩ N | ∀ j : Fin n,
          p.x.ofLp j - p₀.x.ofLp j ∈
            Icc (-d_of i + (α j : ℝ) * (d_of i) ^ 2) (-d_of i + ((α j : ℝ) + 1) * (d_of i) ^ 2)}
      else if α = fun _ ↦ ⟨0, by simp [K_of, hd]⟩ then toEuclidean '' (t i ∩ N) else ∅
    else ∅
  let J : Type := Σ i : ℕ, (Fin n → Fin (K_of i))
  have : Countable J := inferInstance
  obtain ⟨emb, hemb_inj⟩ := Countable.exists_injective_nat J
  let U_seq : ℕ → Set (ParabolicEuclidean n) := fun k ↦
    if hk : ∃ uj : J, emb uj = k then B_sub hk.choose.1 hk.choose.2 else ∅
  have hU_emb : ∀ uj : J, U_seq (emb uj) = B_sub uj.1 uj.2 := fun uj ↦ by
    have hex : ∃ uj' : J, emb uj' = emb uj := ⟨uj, rfl⟩
    simp only [U_seq, hex, ↓reduceDIte]
    rw [hemb_inj hex.choose_spec]
  have hdiam_sub : ∀ i α (hne : (t i ∩ N).Nonempty) (hd : 0 < d_of i),
      ediam (B_sub i α) ≤ ENNReal.ofReal (√((n : ℝ) + 4) * (d_of i) ^ 2) :=
    fun i α hne hd ↦ by
      refine ediam_le ?_
      simp only [B_sub, hne, ↓reduceDIte, hd]
      rintro _ ⟨p₁, ⟨hp₁, hα₁⟩, rfl⟩ _ ⟨p₂, ⟨hp₂, hα₂⟩, rfl⟩
      rw [edist_dist, dist_eq_norm, ← map_sub]
      refine ENNReal.ofReal_le_ofReal ?_
      let p₀ := hne.some
      have hp₀ : p₀ ∈ t i ∩ N := hne.some_mem
      have hd1 : dist p₁ p₀ ≤ d_of i := (ENNReal.ofReal_le_ofReal_iff hd.le).1 (by
        rw [← edist_dist, ENNReal.ofReal_toReal (hlt_top i).ne]
        exact edist_le_ediam_of_mem hp₁ hp₀)
      have hd2 : dist p₂ p₀ ≤ d_of i := (ENNReal.ofReal_le_ofReal_iff hd.le).1 (by
        rw [← edist_dist, ENNReal.ofReal_toReal (hlt_top i).ne]
        exact edist_le_ediam_of_mem hp₂ hp₀)
      have ht1 : |p₁.t - p₀.t| ≤ (d_of i) ^ 2 :=
        (abs_t_le_homNorm_sq (p₁ - p₀)).trans (pow_le_pow_left₀ dist_nonneg hd1 2)
      have ht2 : |p₂.t - p₀.t| ≤ (d_of i) ^ 2 :=
        (abs_t_le_homNorm_sq (p₂ - p₀)).trans (pow_le_pow_left₀ dist_nonneg hd2 2)
      have ht_sq : (p₁.t - p₂.t) ^ 2 ≤ 4 * (d_of i) ^ 4 := by
        have habs : |p₁.t - p₂.t| ≤ 2 * (d_of i) ^ 2 := by
          rw [show p₁.t - p₂.t = (p₁.t - p₀.t) - (p₂.t - p₀.t) by ring]
          exact (abs_sub _ _).trans (by linarith)
        rw [← sq_abs]
        exact (pow_le_pow_left₀ (abs_nonneg _) habs 2).trans_eq (by ring)
      have hx_sq : ‖p₁.x - p₂.x‖ ^ 2 ≤ (n : ℝ) * (d_of i) ^ 4 := by
        rw [PiLp.norm_sq_eq_of_L2]
        calc (∑ j : Fin n, ‖(p₁.x - p₂.x).ofLp j‖ ^ 2)
            ≤ ∑ _j : Fin n, ((d_of i) ^ 2) ^ 2 := Finset.sum_le_sum fun j _ ↦ by
              rw [PiLp.sub_apply, Real.norm_eq_abs,
                show p₁.x.ofLp j - p₂.x.ofLp j =
                  (p₁.x.ofLp j - p₀.x.ofLp j) - (p₂.x.ofLp j - p₀.x.ofLp j) by ring]
              exact pow_le_pow_left₀ (abs_nonneg _)
                (abs_le.2 ⟨by linarith [(hα₁ j).1, (hα₂ j).2],
                  by linarith [(hα₁ j).2, (hα₂ j).1]⟩) 2
          _ = (n : ℝ) * (d_of i) ^ 4 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      have htot : ‖toEuclidean (p₁ - p₂)‖ ^ 2 ≤ (√((n : ℝ) + 4) * (d_of i) ^ 2) ^ 2 := by
        rw [norm_toEuclidean_sq, sub_x, sub_t, mul_pow, Real.sq_sqrt (by positivity)]
        linarith
      simpa only [Real.sqrt_sq (norm_nonneg _),
        Real.sqrt_sq (by positivity : 0 ≤ √((n : ℝ) + 4) * (d_of i) ^ 2)] using
        Real.sqrt_le_sqrt htot
  have hU_cov : toEuclidean '' N ⊆ ⋃ k : ℕ, U_seq k := by
    rintro _ ⟨p, hpN, rfl⟩
    obtain ⟨i, hpi⟩ := mem_iUnion.1 (ht_cov hpN)
    have hne : (t i ∩ N).Nonempty := ⟨p, hpi, hpN⟩
    by_cases hd : 0 < d_of i
    · have hK1 : 1 ≤ K_of i := by simp [K_of, hd]
      let p₀ := hne.some
      have hd_p : dist p p₀ ≤ d_of i := (ENNReal.ofReal_le_ofReal_iff hd.le).1 (by
        rw [← edist_dist, ENNReal.ofReal_toReal (hlt_top i).ne]
        exact edist_le_ediam_of_mem ⟨hpi, hpN⟩ hne.some_mem)
      have hcoord : ∀ j : Fin n, ∃ a : Fin (K_of i),
          p.x.ofLp j - p₀.x.ofLp j ∈
            Icc (-d_of i + (a : ℝ) * (d_of i) ^ 2) (-d_of i + ((a : ℝ) + 1) * (d_of i) ^ 2) :=
        fun j ↦ by
          have habs : |p.x.ofLp j - p₀.x.ofLp j| ≤ d_of i := by
            have h1 := PiLp.norm_apply_le (p.x - p₀.x) j
            rw [PiLp.sub_apply, Real.norm_eq_abs] at h1
            exact h1.trans ((norm_x_le_homNorm (p - p₀)).trans (dist_eq p p₀ ▸ hd_p))
          have hK_mul : d_of i ≤ -d_of i + (K_of i : ℝ) * (d_of i) ^ 2 := by
            have hceil : 2 / d_of i ≤ (K_of i : ℝ) := by
              simp only [K_of, hd, ↓reduceIte]; exact Nat.le_ceil _
            have hmul := mul_le_mul_of_nonneg_right hceil (sq_nonneg (d_of i))
            have heq : (2 / d_of i) * (d_of i) ^ 2 = 2 * d_of i := by field_simp [hd.ne']
            linarith
          exact exists_fin_grid_Icc' hK1 (sq_pos_of_pos hd) (neg_le_of_abs_le habs)
            ((le_of_abs_le habs).trans hK_mul)
      choose α hα using hcoord
      refine mem_iUnion.2 ⟨emb ⟨i, α⟩, ?_⟩
      rw [hU_emb ⟨i, α⟩]
      simp only [B_sub, hne, ↓reduceDIte, hd]
      exact ⟨p, ⟨⟨hpi, hpN⟩, hα⟩, rfl⟩
    · let α₀ : Fin n → Fin (K_of i) := fun _ ↦ ⟨0, by simp [K_of, hd]⟩
      refine mem_iUnion.2 ⟨emb ⟨i, α₀⟩, ?_⟩
      rw [hU_emb ⟨i, α₀⟩]
      simp only [B_sub, hne, ↓reduceDIte, hd, α₀, ↓reduceIte]
      exact ⟨p, ⟨hpi, hpN⟩, rfl⟩
  have hU_diam : ∀ k, ediam (U_seq k) ≤ R_diam := fun k ↦ by
    dsimp [U_seq]
    split_ifs with hk
    · let i := hk.choose.1; let α := hk.choose.2
      change ediam (B_sub i α) ≤ R_diam
      by_cases hne : (t i ∩ N).Nonempty
      · by_cases hd : 0 < d_of i
        · refine (hdiam_sub i α hne hd).trans ?_
          by_cases htop : R_diam = ⊤
          · rw [htop]; exact le_top
          · have hd_le : d_of i ≤ r_cap := hd_le_rcap i
            have hd_half : d_of i ≤ 1 / 2 := hd_le.trans hrcap_half
            have hrcap_eq : r_cap = min (1 / 2) (R_diam.toReal / (2 * √((n : ℝ) + 4))) := by
              simp [r_cap, htop]
            have hrcap_R : r_cap ≤ R_diam.toReal / (2 * √((n : ℝ) + 4)) :=
              hrcap_eq.trans_le (min_le_right (1 / 2) _)
            have hmul : √((n : ℝ) + 4) * (d_of i) ^ 2 ≤ R_diam.toReal := by
              have hsq : (d_of i) ^ 2 ≤ d_of i := by nlinarith
              calc √((n : ℝ) + 4) * (d_of i) ^ 2
                  ≤ √((n : ℝ) + 4) * r_cap := by gcongr; exact hsq.trans hd_le
                _ ≤ √((n : ℝ) + 4) * (R_diam.toReal / (2 * √((n : ℝ) + 4))) := by gcongr
                _ = R_diam.toReal / 2 := by field_simp [(by positivity : 0 < √((n : ℝ) + 4)).ne']
                _ ≤ R_diam.toReal := half_le_self ENNReal.toReal_nonneg
            exact (ENNReal.ofReal_le_ofReal hmul).trans_eq (ENNReal.ofReal_toReal htop)
        · simp only [B_sub, hne, ↓reduceDIte, hd]
          split_ifs
          · have hed0 : ediam (t i ∩ N) = 0 := by
              rw [← ENNReal.ofReal_toReal (hlt_top i).ne]
              change ENNReal.ofReal (d_of i) = 0
              simp [le_antisymm (not_lt.1 hd) ENNReal.toReal_nonneg]
            rw [ediam_eq_zero_iff.2 ((ediam_eq_zero_iff.1 hed0).image toEuclidean)]
            exact zero_le
          · simp
      · simp only [B_sub, hne, ↓reduceDIte, ediam_empty, zero_le]
    · simp
  refine iInf_le_of_le U_seq (iInf_le_of_le hU_cov (iInf_le_of_le hU_diam ?_))
  have htsum_eq :
      (∑' k : ℕ, ⨆ (_ : (U_seq k).Nonempty), ediam (U_seq k) ^ s) =
        ∑' i : ℕ, ∑ α : Fin n → Fin (K_of i),
          ⨆ (_ : (B_sub i α).Nonempty), ediam (B_sub i α) ^ s := by
    rw [← Function.Injective.tsum_eq hemb_inj fun k hk ↦ by
      rw [Function.mem_support] at hk
      by_contra hnr
      have hno : ¬ ∃ uj : J, emb uj = k := fun ⟨uj, huj⟩ ↦ hnr ⟨uj, huj⟩
      have hU_emp : U_seq k = ∅ := by simp [U_seq, hno]
      exact hk (by simp [hU_emp])]
    rw [show (∑' uj : J, ⨆ (_ : (U_seq (emb uj)).Nonempty), ediam (U_seq (emb uj)) ^ s) =
      ∑' uj : J, ⨆ (_ : (B_sub uj.1 uj.2).Nonempty), ediam (B_sub uj.1 uj.2) ^ s from
      tsum_congr fun uj ↦ by rw [hU_emb uj]]
    rw [tsum_sigma']
    exact tsum_congr fun i ↦ tsum_fintype _
  rw [htsum_eq]
  have hi_le : ∀ i : ℕ,
      (∑ α : Fin n → Fin (K_of i), ⨆ (_ : (B_sub i α).Nonempty), ediam (B_sub i α) ^ s) ≤
        ENNReal.ofReal C * ⨆ (_ : (t i).Nonempty), ediam (t i) ^ (m : ℝ) := fun i ↦ by
    by_cases hne : (t i ∩ N).Nonempty
    · rw [iSup_pos ⟨hne.some, hne.some_mem.1⟩]
      by_cases hd : 0 < d_of i
      · have hd_half : d_of i ≤ 1 / 2 := (hd_le_rcap i).trans hrcap_half
        have hKd : (K_of i : ℝ) * d_of i ≤ 3 := by
          have hlt_c : (K_of i : ℝ) < 2 / d_of i + 1 := by
            simp only [K_of, hd, ↓reduceIte]
            exact Nat.ceil_lt_add_one (div_nonneg zero_le_two hd.le)
          have hmul := mul_le_mul_of_nonneg_right hlt_c.le hd.le
          rw [add_mul, div_mul_cancel₀ 2 hd.ne'] at hmul
          linarith
        have hterm : ∀ α, (⨆ (_ : (B_sub i α).Nonempty), ediam (B_sub i α) ^ s) ≤
            ENNReal.ofReal ((√((n : ℝ) + 4) * (d_of i) ^ 2) ^ s) := fun α ↦ iSup_le fun _ ↦ by
          rw [← ENNReal.ofReal_rpow_of_pos (by positivity)]
          exact ENNReal.rpow_le_rpow (hdiam_sub i α hne hd) hs_pos.le
        refine (Finset.sum_le_sum fun α _ ↦ hterm α).trans ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), Nat.cast_pow]
        have hd_le_ti : ENNReal.ofReal ((d_of i) ^ m) ≤ ediam (t i) ^ (m : ℝ) := by
          rw [ENNReal.ofReal_pow hd.le, ← ENNReal.rpow_natCast]
          refine ENNReal.rpow_le_rpow ?_ (Nat.cast_nonneg m)
          dsimp [d_of]; rw [ENNReal.ofReal_toReal (hlt_top i).ne]
          exact ediam_mono inter_subset_left
        refine le_trans ?_ (mul_le_mul_of_nonneg_left hd_le_ti zero_le)
        rw [← ENNReal.ofReal_mul hC_pos.le]
        refine ENNReal.ofReal_le_ofReal ?_
        have hpow_d : ((d_of i) ^ 2) ^ s = (d_of i) ^ n * (d_of i) ^ m := by
          rw [← Real.rpow_natCast (d_of i) 2, ← Real.rpow_mul hd.le, Nat.cast_ofNat,
            show (2 : ℝ) * s = (n : ℝ) + (m : ℝ) by dsimp [s]; ring,
            Real.rpow_add hd, Real.rpow_natCast, Real.rpow_natCast]
        rw [Real.mul_rpow (by positivity) (sq_nonneg _), hpow_d]
        calc (K_of i : ℝ) ^ n * ((√((n : ℝ) + 4)) ^ s * ((d_of i) ^ n * (d_of i) ^ m))
            = ((K_of i : ℝ) * d_of i) ^ n * (√((n : ℝ) + 4)) ^ s * (d_of i) ^ m := by
              rw [mul_pow]; ring
          _ ≤ 3 ^ n * (√((n : ℝ) + 4)) ^ s * (d_of i) ^ m := by gcongr
          _ = C * (d_of i) ^ m := rfl
      · have h0 : ∀ α, (⨆ (_ : (B_sub i α).Nonempty), ediam (B_sub i α) ^ s) = 0 := fun α ↦ by
          simp only [B_sub, hne, ↓reduceDIte, hd]
          split_ifs
          · have hed0 : ediam (t i ∩ N) = 0 := by
              rw [← ENNReal.ofReal_toReal (hlt_top i).ne]
              change ENNReal.ofReal (d_of i) = 0
              simp [le_antisymm (not_lt.1 hd) ENNReal.toReal_nonneg]
            simp [ediam_eq_zero_iff.2 ((ediam_eq_zero_iff.1 hed0).image toEuclidean),
              ENNReal.zero_rpow_of_pos hs_pos]
          · simp
        rw [Finset.sum_eq_zero fun α _ ↦ h0 α]; exact zero_le
    · have h0 : ∀ α, (⨆ (_ : (B_sub i α).Nonempty), ediam (B_sub i α) ^ s) = 0 := fun α ↦ by
        simp only [B_sub, hne, ↓reduceDIte]
        simp
      rw [Finset.sum_eq_zero fun α _ ↦ h0 α]; exact zero_le
  calc (∑' i : ℕ, ∑ α : Fin n → Fin (K_of i),
          ⨆ (_ : (B_sub i α).Nonempty), ediam (B_sub i α) ^ s)
      ≤ ∑' i : ℕ, ENNReal.ofReal C * ⨆ (_ : (t i).Nonempty), ediam (t i) ^ (m : ℝ) :=
        tsum_le_tsum hi_le
    _ = ENNReal.ofReal C * ∑' i : ℕ, ⨆ (_ : (t i).Nonempty), ediam (t i) ^ (m : ℝ) :=
        ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal C * η := mul_le_mul_of_nonneg_left ht_sum.le zero_le
    _ ≤ ENNReal.ofReal (C + 1) * η :=
        mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (by linarith)) zero_le
    _ = ε := ENNReal.mul_div_cancel (ENNReal.ofReal_pos.2 (by positivity)).ne' ENNReal.ofReal_ne_top

/-- **Theorem 6.1 (`\label{eucpr}`, repaired vertical dimension bound)**: every vertically
parabolic $m$-rectifiable set $E \subseteq \mathbb{P}^n$ satisfies
$\dim_{\mathrm{H}, E}(E) \le (m + n) / 2$. -/
theorem IsVerticallyParabolicRectifiable.euclideanDimH_le
    {E : Set (ParabolicSpace n)} (hE : IsVerticallyParabolicRectifiable n m E) :
    euclideanDimH E ≤ ((m : ℝ≥0∞) + n) / 2 := by
  obtain ⟨S, hS_cnt, hS_G, hS_cov⟩ :=
    isVerticallyLGRectifiable_iff.1 (isVerticallyParabolicRectifiable_iff.1 hE) 1 zero_lt_one
  have : Countable S := hS_cnt.to_subtype
  have hsub : toEuclidean '' E ⊆ toEuclidean '' (E \ ⋃₀ S) ∪ ⋃ G : S, toEuclidean '' G.1 := by
    rintro _ ⟨p, hpE, rfl⟩
    by_cases hpS : p ∈ ⋃₀ S
    · obtain ⟨G, hGS, hpG⟩ := mem_sUnion.1 hpS
      exact Or.inr (mem_iUnion.2 ⟨⟨G, hGS⟩, p, hpG, rfl⟩)
    · exact Or.inl ⟨p, ⟨hpE, hpS⟩, rfl⟩
  rw [euclideanDimH_def]
  refine (dimH_mono hsub).trans ?_
  rw [dimH_union, dimH_iUnion]
  exact max_le (euclideanDimH_le_of_hausdorffMeasure_eq_zero hS_cov)
    (iSup_le fun G ↦ euclideanDimH_le_of_isVerticalLipschitzGraph
      (isVerticalLipschitzGraph_iff.2 ⟨1, hS_G G.1 G.2⟩))

/-- At codimension $1$ ($m = n + 1$), every vertically parabolic $(n + 1)$-rectifiable set
satisfies $\dim_{\mathrm{H}, E}(E) \le n + 1 / 2$. -/
theorem IsVerticallyParabolicRectifiable.euclideanDimH_le_codim_one
    {E : Set (ParabolicSpace n)} (hE : IsVerticallyParabolicRectifiable n (n + 1) E) :
    euclideanDimH E ≤ (n : ℝ≥0∞) + 1 / 2 := by
  refine hE.euclideanDimH_le.trans_eq ?_
  have h1 : (((n + 1 : ℕ) : ℝ≥0∞) + n) / 2 = ENNReal.ofReal ((2 * (n : ℝ) + 1) / 2) := by
    rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_add (by positivity) one_pos.le,
      ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_one,
      ENNReal.ofReal_natCast, Nat.cast_add, Nat.cast_one]
    ring_nf
  have h2 : (n : ℝ≥0∞) + 1 / 2 = ENNReal.ofReal ((2 * (n : ℝ) + 1) / 2) := by
    rw [show ((2 * (n : ℝ) + 1) / 2) = (n : ℝ) + 1 / 2 by ring,
      ENNReal.ofReal_add (Nat.cast_nonneg n) (by norm_num), ENNReal.ofReal_natCast,
      ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  rw [h1, h2]

/-- **Theorem 6.1 (`\label{eucpr}`, first claim, `main.tex` line 757)**: every parabolic
$m$-rectifiable set $E \subseteq \mathbb{P}^n$ is Euclidean $m$-rectifiable. -/
theorem IsParabolicRectifiable.isEuclideanRectifiable
    {E : Set (ParabolicSpace n)} (hE : IsParabolicRectifiable n m E) :
    IsEuclideanRectifiable n m E := by
  obtain ⟨B, _, hEH, hEV⟩ := hE.exists_horizontal_vertical_decomposition
  have h1 : TauCeti.CountablyRectifiable m (toEuclidean '' (E ∩ B)) :=
    isEuclideanRectifiable_iff.1 hEH.isEuclideanRectifiable
  have h2_null : μHE[m] (toEuclidean '' (E \ B)) = 0 := by
    rw [MeasureTheory.Measure.euclideanHausdorffMeasure_eq_zero_iff, ← euclideanHausdorff_def]
    exact hEV.euclideanHausdorff_eq_zero
  have h2 : TauCeti.CountablyRectifiable m (toEuclidean '' (E \ B)) := .of_null h2_null
  rw [isEuclideanRectifiable_iff, ← inter_union_sdiff E B, image_union]
  exact h1.union h2

end Theorem6_1

end

end ParabolicSpace

end Papers.arxiv_2103_16401
