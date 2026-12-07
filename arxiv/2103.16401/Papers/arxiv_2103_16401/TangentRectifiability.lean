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

public import Papers.arxiv_2103_16401.TangentGraphDensity

import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Measure.Regular

/-!
# Tangent Measure Characterizations of Parabolic Rectifiability

This module formalizes the tangent-measure and approximate-tangent-plane equivalences of Section 4
(`\label{APPtan}`, lines 545–595) of Pertti Mattila's *Parabolic rectifiability, tangent planes and
tangent measures* (`arXiv:2103.16401v4`):

1. **Equivalence of `(2) ↔ (3) ↔ (4) ↔ (5)` in Theorem 1.1 (`\label{main}`, lines 547–563)**:
   for any $\mathcal{H}^m$-null-measurable set $E \subseteq \mathbb{P}^n$ with
   $\mathcal{H}^m(E) < \infty$, LG $m$-rectifiability, $\mathcal{H}^m$-almost-everywhere existence
   of approximate tangent $m$-planes, $\mathcal{H}^m$-almost-everywhere $m$-flat tangent measure
   rays, and (for $1 \le m \le n + 1$) $\mathcal{H}^m$-almost-everywhere unique tangent measures
   are all equivalent.
2. **Equivalence of `(2) ↔ (3) ↔ (4)` in Theorem 4.12 (`\label{main1}`, lines 586–594)** for both
   horizontally and vertically LG $m$-rectifiable sets.

## Source correspondence

* `main.tex` (`arXiv:2103.16401v4`, Section 4 `\label{APPtan}`):
  * Proof of `(2) ↔ (3) ↔ (4) ↔ (5)` in Theorem 1.1 (lines 547–563):
    `ParabolicSpace.isLGRectifiable_iff_ae_hasParabolicApproxTangentPlaneAt`,
    `ParabolicSpace.isLGRectifiable_iff_ae_isFlatMeasure_ray`,
    `ParabolicSpace.isLGRectifiable_iff_ae_hasUniqueTangentMeasure`.
  * Theorem 4.12 `\label{main1}` `(2) ↔ (3) ↔ (4)` (lines 586–594):
    `ParabolicSpace.isHorizontallyLGRectifiable_iff_ae_hasHorizontalApproxTangentPlaneAt`,
    `ParabolicSpace.isHorizontallyLGRectifiable_iff_ae_isHorizontalFlatMeasure_ray`,
    `ParabolicSpace.isVerticallyLGRectifiable_iff_ae_hasVerticalApproxTangentPlaneAt`,
    `ParabolicSpace.isVerticallyLGRectifiable_iff_ae_isVerticalFlatMeasure_ray`.

## Formalization notes

* Theorem 4.5 (`\label{M2}`, used in `(4) ⇔ (5)`) is formalized in repaired form in
  `Papers/arxiv-2103.16401/UniqueTangentSubgroup.lean`.
-/

public section

namespace Papers.arxiv_2103_16401

open Filter Function LinearMap MeasureTheory Measure Metric Module Set TopologicalSpace
open scoped CompactlySupported ENNReal NNReal Topology

namespace ParabolicSpace

noncomputable section

/-! ### 4. Uniform-Ball Uniqueness on Planes & `(2) ↔ (3) ↔ (4) ↔ (5)` of Theorem 1.1 -/

section Theorem11Equivalences
variable {n m : ℕ}

private lemma eq_smul_hausdorffMeasure_restrict_of_support_subset_of_closedBall_eq
    {V : Submodule ℝ (ParabolicSpace n)} (hV : IsHomogeneousPlane n m V)
    {ν : Measure (ParabolicSpace n)} [IsLocallyFiniteMeasure ν]
    (hsupp : ν.support ⊆ (V : Set (ParabolicSpace n))) {c : ℝ≥0}
    (hball : ∀ q ∈ V, ∀ {R : ℝ}, 0 < R →
      ν (closedBall q R) = (c : ℝ≥0∞) * ENNReal.ofReal (planeBallConst V m * R ^ m)) :
    ν = c • μH[(m : ℝ)].restrict (V : Set (ParabolicSpace n)) := by
  have hemb : MeasurableEmbedding (Subtype.val : V → ParabolicSpace n) :=
    MeasurableEmbedding.subtype_coe (isClosed_submodule V).measurableSet
  let μV : Measure V := μH[(m : ℝ)]
  have hμV_ball : ∀ (q : V) {R : ℝ}, 0 < R →
      μV (closedBall q R) = ENNReal.ofReal (planeBallConst V m * R ^ m) := fun q {R} hR ↦ by
    have hpre : closedBall q R = (Subtype.val : V → ParabolicSpace n) ⁻¹' closedBall q.1 R := by
      ext u; simp [Subtype.dist_eq]
    rw [hpre, isometry_subtype_coe.hausdorffMeasure_preimage (Or.inl (Nat.cast_nonneg m)),
      Subtype.range_coe, inter_comm, hausdorffMeasure_inter_closedBall_eq hV q.2 hR]
  have hμV_loc : IsLocallyFiniteMeasure μV := ⟨fun q ↦
    ⟨ball q 1, ball_mem_nhds q zero_lt_one, (measure_mono ball_subset_closedBall).trans_lt
      ((hμV_ball q zero_lt_one).trans_lt ENNReal.ofReal_lt_top)⟩⟩
  let νV : Measure V := Measure.comap Subtype.val ν
  have hνV_loc : IsLocallyFiniteMeasure νV := ⟨fun q ↦ by
    obtain ⟨U, hU, hfin⟩ := ν.finiteAt_nhds q.1
    refine ⟨Subtype.val ⁻¹' U, continuous_subtype_val.continuousAt.preimage_mem_nhds hU, ?_⟩
    rw [hemb.comap_apply]
    exact (measure_mono (image_preimage_subset Subtype.val U)).trans_lt hfin⟩
  have hνV_map : Measure.map Subtype.val νV = ν := by
    rw [hemb.map_comap, Subtype.range_coe]
    refine Measure.restrict_eq_self_of_ae_mem ?_
    rw [ae_iff]
    exact measure_mono_null (compl_subset_compl.2 hsupp) (ae_iff.1 ν.support_mem_ae)
  have hμV_map : Measure.map Subtype.val μV =
      μH[(m : ℝ)].restrict (V : Set (ParabolicSpace n)) := by
    ext E hE
    rw [Measure.map_apply measurable_subtype_coe hE, Measure.restrict_apply hE,
      isometry_subtype_coe.hausdorffMeasure_preimage (Or.inl (Nat.cast_nonneg m)),
      Subtype.range_coe]
  have hνV_ball : ∀ (q : V) {R : ℝ}, 0 < R →
      νV (closedBall q R) = (c : ℝ≥0∞) * μV (closedBall q R) :=
    fun q {R} hR ↦ by
      rw [hemb.comap_apply, hμV_ball q hR, ← hball q.1 q.2 hR]
      have himg : Subtype.val '' (closedBall q R : Set V) =
          (V : Set (ParabolicSpace n)) ∩ closedBall q.1 R := by
        ext p; simp only [mem_image, Subtype.exists, exists_and_right, exists_eq_right,
          Subtype.dist_eq, mem_closedBall, mem_inter_iff]
        tauto
      rw [himg]
      have hsdiff0 : ν (closedBall q.1 R \ (V : Set (ParabolicSpace n))) = 0 := by
        have hsub_c : closedBall q.1 R \ (V : Set (ParabolicSpace n)) ⊆
            {p : ParabolicSpace n | ¬ p ∈ Measure.support ν} :=
          fun p hp (hp_s : p ∈ Measure.support ν) ↦ hp.2 (hsupp hp_s)
        exact measure_mono_null hsub_c (ae_iff.1 ν.support_mem_ae)
      have hpart := (measure_inter_add_sdiff (μ := ν) (closedBall q.1 R)
        (isClosed_submodule V).measurableSet).symm
      rw [hsdiff0, add_zero, inter_comm] at hpart
      exact hpart.symm
  have : ProperSpace V := ProperSpace.of_isClosed (isClosed_submodule V)
  have : IsLocallyFiniteMeasure μV := hμV_loc
  have : IsLocallyFiniteMeasure νV := hνV_loc
  let ρV : Measure V := μV + νV
  have : IsLocallyFiniteMeasure ρV := ⟨fun x ↦ ⟨closedBall x 1, closedBall_mem_nhds x one_pos, by
    simp only [ρV, add_apply]
    exact ENNReal.add_lt_top.2
      ⟨(isCompact_closedBall x 1).measure_lt_top, (isCompact_closedBall x 1).measure_lt_top⟩⟩⟩
  have hρV_doub : IsUnifLocDoublingMeasure ρV := by
    refine ⟨⟨(2 : ℝ≥0) ^ m, Filter.eventually_of_mem self_mem_nhdsWithin fun r (hr : 0 < r) x ↦ ?_⟩⟩
    have hr2 : 0 < 2 * r := by positivity
    have hp_pos := planeBallConst_pos hV
    simp only [ρV, add_apply, hνV_ball x hr, hνV_ball x hr2,
      hμV_ball x hr, hμV_ball x hr2]
    have halg : planeBallConst V m * (2 * r) ^ m =
        (2 : ℝ) ^ m * (planeBallConst V m * r ^ m) := by rw [mul_pow]; ring
    rw [halg, ENNReal.ofReal_mul (by positivity), ENNReal.coe_pow, ENNReal.coe_ofNat,
      ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
    ring_nf; exact le_rfl
  let v := IsUnifLocDoublingMeasure.vitaliFamily ρV 1
  have hopen_eq : ∀ U : Set V, IsOpen U → νV U = (c • μV) U := fun U hU ↦ by
    let f : V → Set (Set V) := fun x ↦ {B | ∃ r : ℝ, 0 < r ∧ B = closedBall x r ∧ B ⊆ U}
    have hfine : v.FineSubfamilyOn f U := fun x hx ε hε ↦ by
      obtain ⟨δ, hδ_pos, hδU⟩ := Metric.isOpen_iff.1 hU x hx
      let r : ℝ := min (ε / 2) (δ / 2)
      have hr : 0 < r := lt_min (half_pos hε) (half_pos hδ_pos)
      refine ⟨closedBall x r, ⟨IsUnifLocDoublingMeasure.closedBall_mem_vitaliFamily_of_dist_le_mul
        ρV (by rw [dist_self, one_mul]; exact hr.le) hr, r, hr, rfl,
        (closedBall_subset_ball (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ_pos))).trans
          hδU⟩, closedBall_subset_closedBall ((min_le_left _ _).trans (half_le_self hε.le))⟩
    have hsdiff_ρ := hfine.measure_sdiff_biUnion
    simp only [ρV, add_apply, add_eq_zero] at hsdiff_ρ
    let U' : Set V := ⋃ p ∈ hfine.index, hfine.covering p
    have hU'_sub : U' ⊆ U := iUnion₂_subset fun p hp ↦ by
      obtain ⟨_, _, _, hsub⟩ := hfine.covering_mem hp; exact hsub
    have hpart_meas : ∀ σ : Measure V, σ (U \ U') = 0 → σ U = σ U' := fun σ h0 ↦ by
      have hU_sub : U ⊆ U' ∪ (U \ U') := fun x hx ↦ by
        by_cases h : x ∈ U'; exacts [Or.inl h, Or.inr ⟨hx, h⟩]
      refine le_antisymm ?_ (measure_mono hU'_sub)
      calc σ U ≤ σ (U' ∪ (U \ U')) := measure_mono hU_sub
        _ ≤ σ U' + σ (U \ U') := measure_union_le _ _
        _ = σ U' := by rw [h0, add_zero]
    rw [smul_apply, ENNReal.smul_def, smul_eq_mul, hpart_meas νV hsdiff_ρ.2,
      hpart_meas μV hsdiff_ρ.1,
      measure_biUnion hfine.index_countable hfine.covering_disjoint fun p hp ↦
        hfine.measurableSet_u hp,
      measure_biUnion hfine.index_countable hfine.covering_disjoint fun p hp ↦
        hfine.measurableSet_u hp, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun p ↦ ?_
    obtain ⟨r, hr, hcov_eq, _⟩ := hfine.covering_mem p.2
    rw [hcov_eq, hνV_ball p.1.1 hr]
  have hνV_eq : νV = c • μV := by
    ext E _
    rw [E.measure_eq_iInf_isOpen νV, E.measure_eq_iInf_isOpen (c • μV)]
    exact iInf_congr fun U ↦ iInf_congr fun _ ↦ iInf_congr fun hU ↦ hopen_eq U hU
  rw [← hνV_map, hνV_eq, Measure.map_smul _ measurable_subtype_coe.aemeasurable, hμV_map]

private lemma homNorm_proj_sub_le_of_dist_lt_one {V V' : HomogeneousPlane n m}
    (hd : dist V V' < 1) (p : ParabolicSpace n) :
    (proj V'.1 p - proj V.1 p).homNorm ≤ dist V V' * p.homNorm := by
  have hdiff : proj V'.1 p - proj V.1 p = ⟨(spatialProj V'.1 - spatialProj V.1) p.x, 0⟩ := by
    have hh := isHorizontalPlane_iff_of_dist_lt_one hd
    have hv := isVerticalPlane_iff_of_dist_lt_one hd
    rcases V.2 with hhV | hvV
    · rw [proj_apply_of_le_horizontal hhV.2.2.1, proj_apply_of_le_horizontal (hh.1 hhV).2.2.1]
      ext <;> simp [spatialProj_apply]
    · rw [proj_apply_of_verticalAxis_le hvV.2.2.1, proj_apply_of_verticalAxis_le (hv.1 hvV).2.2.1]
      ext <;> simp [spatialProj_apply]
  rw [hdiff, homNorm_def, dist_comm, dist_homogeneousPlane_eq_opNorm]
  dsimp only
  rw [abs_zero, add_zero, Real.sqrt_sq (norm_nonneg _)]
  exact ((spatialProj V'.1 - spatialProj V.1).le_opNorm p.x).trans
    (mul_le_mul_of_nonneg_left (norm_x_le_homNorm p) (norm_nonneg _))

private lemma exists_small_cone_slope {L : ℝ} (hL : 0 < L) :
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧ s / √(1 - s ^ 2) < L := by
  let s : ℝ := min (1 / 2) (L / (2 * (L + 1)))
  have hs0 : 0 < s := lt_min (by norm_num) (by positivity)
  have hs1 : s < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hs_half : s ≤ 1 / 2 := min_le_left _ _
  have h1s : (3 / 4 : ℝ) ≤ 1 - s ^ 2 := by nlinarith
  have hsqrt_lo : (1 / 2 : ℝ) ≤ √(1 - s ^ 2) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact Real.sqrt_le_sqrt (by nlinarith)
  refine ⟨s, hs0, hs1, ?_⟩
  calc s / √(1 - s ^ 2)
      ≤ s / (1 / 2) := div_le_div_of_nonneg_left hs0.le (by norm_num) hsqrt_lo
    _ = 2 * s := by ring
    _ ≤ 2 * (L / (2 * (L + 1))) := mul_le_mul_of_nonneg_left (min_le_right _ _) zero_le_two
    _ = L / (L + 1) := by field_simp [(by positivity : (0 : ℝ) < L + 1).ne']
    _ < L := div_lt_self hL (by linarith)

private lemma ae_isParabolicApproxTangentPlaneAt_of_seq_cone_density_zero
    {P : Submodule ℝ (ParabolicSpace n) → Prop}
    (hP_hom : ∀ {V}, P V → IsHomogeneousPlane n m V)
    (hP_cl : IsClosed {W : HomogeneousPlane n m | P W.1})
    {E : Set (ParabolicSpace n)}
    (hseq : ∀ k : ℕ, ∀ᵐ a ∂μH[(m : ℝ)], a ∈ E → ∃ V : Submodule ℝ (ParabolicSpace n),
      P V ∧ Tendsto (fun r : ℝ ↦
        μH[(m : ℝ)] ((E ∩ closedBall a r) \ parabolicCone a V (1 / ((k : ℝ) + 2))) /
          ENNReal.ofReal r ^ m) (𝓝[>] 0) (𝓝 0)) :
    ∀ᵐ a ∂μH[(m : ℝ)], a ∈ E → ∃ V : Submodule ℝ (ParabolicSpace n),
      P V ∧ IsParabolicApproxTangentPlaneAt n m E a V := by
  filter_upwards [ae_all_iff.2 hseq] with a ha haE
  choose Vk hPVk hcone_k using fun k ↦ ha k haE
  let Wk : ℕ → HomogeneousPlane n m := fun k ↦ ⟨Vk k, hP_hom (hPVk k)⟩
  have hcomp : IsCompact {W : HomogeneousPlane n m | P W.1} := hP_cl.isCompact
  obtain ⟨W, hPW, φ, hφ_mono, hφ_lim⟩ :=
    hcomp.isSeqCompact (x := Wk) fun k ↦ hPVk k
  refine ⟨W.1, hPW, isParabolicApproxTangentPlaneAt_iff.2 ⟨W.2, fun s hs ↦ ?_⟩⟩
  let u : ℝ := min (s / 2) (1 / 2)
  have hu0 : 0 < u := lt_min (half_pos hs) (by norm_num)
  have hu_le : u ≤ s := (min_le_left _ _).trans (half_le_self hs.le)
  obtain ⟨η, hη_pos, hη_sub⟩ := exists_parabolicCone_subset_of_lt (n := n) (m := m)
    (half_pos hu0) (half_lt_self hu0)
  have hsk0 : Tendsto (fun j : ℕ ↦ 1 / (((φ j : ℝ) + 2))) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).comp
      hφ_mono.tendsto_atTop |>.congr fun j ↦ by simp [Nat.cast_add]; ring_nf
  obtain ⟨j, hj_sk, hj_dist⟩ :=
    ((hsk0.eventually (gt_mem_nhds (half_pos hu0))).and
      ((Metric.tendsto_nhds.1 hφ_lim η hη_pos))).exists
  have hcone_sub : parabolicCone a (Vk (φ j)) (1 / (((φ j : ℝ) + 2))) ⊆
      parabolicCone a W.1 s := fun q hq ↦ by
    have hq1 : q ∈ parabolicCone a (Vk (φ j)) (u / 2) :=
      mem_parabolicCone.2 ((mem_parabolicCone.1 hq).trans_le
        (mul_le_mul_of_nonneg_right hj_sk.le (homNorm_nonneg _)))
    have hq2 : q ∈ parabolicCone a W.1 u := hη_sub (Wk (φ j)) W hj_dist a hq1
    exact mem_parabolicCone.2 ((mem_parabolicCone.1 hq2).trans_le
      (mul_le_mul_of_nonneg_right hu_le (homNorm_nonneg _)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hcone_k (φ j))
    (Eventually.of_forall fun _ ↦ zero_le) (Eventually.of_forall fun r ↦ ?_)
  exact ENNReal.div_le_div_right (measure_mono (sdiff_le_sdiff Subset.rfl hcone_sub)) _

/-- **`(2) ⇔ (3)` of Theorem 1.1 (`\label{main}`, `main.tex` lines 548–555)**: an
$\mathcal{H}^m$-null-measurable set $E \subseteq \mathbb{P}^n$ with $\mathcal{H}^m(E) < \infty$ is
LG $m$-rectifiable if and only if $E$ admits an approximate tangent $m$-plane at
$\mathcal{H}^m$-almost every point of $E$. -/
theorem isLGRectifiable_iff_ae_hasParabolicApproxTangentPlaneAt
    {E : Set (ParabolicSpace n)} (hE_meas : NullMeasurableSet E μH[(m : ℝ)])
    (hE_fin : μH[(m : ℝ)] E ≠ ⊤) :
    IsLGRectifiable n m E ↔
      ∀ᵐ a ∂μH[(m : ℝ)], a ∈ E → HasParabolicApproxTangentPlaneAt n m E a := by
  refine ⟨fun hE ↦ ?_, fun hae ↦ isLGRectifiable_iff.2 fun L hL ↦ ?_⟩
  · have hclosed : IsClosed {W : HomogeneousPlane n m | IsHomogeneousPlane n m W.1} := by
      rw [show {W : HomogeneousPlane n m | IsHomogeneousPlane n m W.1} = univ from
        eq_univ_of_forall fun W ↦ W.2]
      exact isClosed_univ
    filter_upwards [ae_isParabolicApproxTangentPlaneAt_of_seq_cone_density_zero (fun h ↦ h)
      hclosed fun k ↦ ae_cone_density_zero_of_isParabolicLipRectifiableWith
        (L := 1 / (2 * ((k : ℝ) + 2))) (s := 1 / ((k : ℝ) + 2))
        (div_lt_div_of_pos_left one_pos (by positivity) (by linarith)) hE_meas hE_fin
        ((isLGRectifiable_iff.1 hE) _ (by positivity))] with a ha haE
    obtain ⟨V, _, htan⟩ := ha haE
    exact hasParabolicApproxTangentPlaneAt_iff.2 ⟨V, htan⟩
  · obtain ⟨s, hs0, hs1, hsL⟩ := exists_small_cone_slope hL
    refine isParabolicLipRectifiableWith_of_ae_cone_density_zero hs0 hs1 hsL hE_meas hE_fin ?_
    filter_upwards [hae] with a ha haE
    obtain ⟨V, htan⟩ := hasParabolicApproxTangentPlaneAt_iff.1 (ha haE)
    obtain ⟨hV, hcone⟩ := isParabolicApproxTangentPlaneAt_iff.1 htan
    exact ⟨V, hV, hcone s hs0⟩

/-- **`(2) ⇔ (3)` of Theorem 4.12 (`\label{main1}`, horizontal case)**: an
$\mathcal{H}^m$-null-measurable set $E \subseteq \mathbb{P}^n$ with $\mathcal{H}^m(E) < \infty$ is
horizontally LG $m$-rectifiable if and only if $E$ admits a horizontal approximate tangent
$m$-plane at $\mathcal{H}^m$-almost every point of $E$. -/
theorem isHorizontallyLGRectifiable_iff_ae_hasHorizontalApproxTangentPlaneAt
    {E : Set (ParabolicSpace n)} (hE_meas : NullMeasurableSet E μH[(m : ℝ)])
    (hE_fin : μH[(m : ℝ)] E ≠ ⊤) :
    IsHorizontallyLGRectifiable n m E ↔
      ∀ᵐ a ∂μH[(m : ℝ)], a ∈ E → HasHorizontalApproxTangentPlaneAt n m E a := by
  refine ⟨fun hE ↦ ?_, fun hae ↦ isHorizontallyLGRectifiable_iff.2 fun L hL ↦ ?_⟩
  · have hcl : IsClosed {W : HomogeneousPlane n m | IsHorizontalPlane n m W.1} := by
      rw [← isOpen_compl_iff, Metric.isOpen_iff]
      exact fun W hW ↦ ⟨1, zero_lt_one,
        fun W' hW' (hPW' : IsHorizontalPlane n m W'.1) ↦
          hW ((isHorizontalPlane_iff_of_dist_lt_one (mem_ball.1 hW')).1 hPW')⟩
    filter_upwards [ae_isParabolicApproxTangentPlaneAt_of_seq_cone_density_zero Or.inl hcl
      fun k ↦ by
        obtain ⟨S, hS_cnt, hS_graph, hS_cov⟩ :=
          isHorizontallyLGRectifiable_iff.1 hE (1 / (2 * ((k : ℝ) + 2))) (by positivity)
        exact ae_horizontal_cone_density_zero_of_graph_cover
          (div_lt_div_of_pos_left one_pos (by positivity) (by linarith)) hE_meas hE_fin hS_cnt
          hS_graph hS_cov] with a ha haE
    exact hasHorizontalApproxTangentPlaneAt_iff.2 (ha haE)
  · obtain ⟨s, hs0, hs1, hsL⟩ := exists_small_cone_slope hL
    refine exists_horizontal_graph_cover_of_ae_cone_density_zero hs0 hs1 hsL hE_meas hE_fin ?_
    filter_upwards [hae] with a ha haE
    obtain ⟨V, hhV, htan⟩ := hasHorizontalApproxTangentPlaneAt_iff.1 (ha haE)
    exact ⟨V, hhV, (isParabolicApproxTangentPlaneAt_iff.1 htan).2 s hs0⟩

/-- **`(2) ⇔ (3)` of Theorem 4.12 (`\label{main1}`, vertical case)**: an
$\mathcal{H}^m$-null-measurable set $E \subseteq \mathbb{P}^n$ with $\mathcal{H}^m(E) < \infty$ is
vertically LG $m$-rectifiable if and only if $E$ admits a vertical approximate tangent $m$-plane at
$\mathcal{H}^m$-almost every point of $E$. -/
theorem isVerticallyLGRectifiable_iff_ae_hasVerticalApproxTangentPlaneAt
    {E : Set (ParabolicSpace n)} (hE_meas : NullMeasurableSet E μH[(m : ℝ)])
    (hE_fin : μH[(m : ℝ)] E ≠ ⊤) :
    IsVerticallyLGRectifiable n m E ↔
      ∀ᵐ a ∂μH[(m : ℝ)], a ∈ E → HasVerticalApproxTangentPlaneAt n m E a := by
  refine ⟨fun hE ↦ ?_, fun hae ↦ isVerticallyLGRectifiable_iff.2 fun L hL ↦ ?_⟩
  · have hcl : IsClosed {W : HomogeneousPlane n m | IsVerticalPlane n m W.1} := by
      rw [← isOpen_compl_iff, Metric.isOpen_iff]
      exact fun W hW ↦ ⟨1, zero_lt_one,
        fun W' hW' (hPW' : IsVerticalPlane n m W'.1) ↦
          hW ((isVerticalPlane_iff_of_dist_lt_one (mem_ball.1 hW')).1 hPW')⟩
    filter_upwards [ae_isParabolicApproxTangentPlaneAt_of_seq_cone_density_zero Or.inr hcl
      fun k ↦ by
        obtain ⟨S, hS_cnt, hS_graph, hS_cov⟩ :=
          isVerticallyLGRectifiable_iff.1 hE (1 / (2 * ((k : ℝ) + 2))) (by positivity)
        exact ae_vertical_cone_density_zero_of_graph_cover
          (div_lt_div_of_pos_left one_pos (by positivity) (by linarith)) hE_meas hE_fin hS_cnt
          hS_graph hS_cov] with a ha haE
    exact hasVerticalApproxTangentPlaneAt_iff.2 (ha haE)
  · obtain ⟨s, hs0, hs1, hsL⟩ := exists_small_cone_slope hL
    refine exists_vertical_graph_cover_of_ae_cone_density_zero hs0 hs1 hsL hE_meas hE_fin ?_
    filter_upwards [hae] with a ha haE
    obtain ⟨V, hvV, htan⟩ := hasVerticalApproxTangentPlaneAt_iff.1 (ha haE)
    exact ⟨V, hvV, (isParabolicApproxTangentPlaneAt_iff.1 htan).2 s hs0⟩

private lemma closedBall_measure_eq_of_approx_graph_blowUps
    {a : ParabolicSpace n} {Wa : HomogeneousPlane n m} {Wk : ℕ → HomogeneousPlane n m}
    (hWk_lim : Tendsto Wk atTop (𝓝 Wa))
    {Ak : ℕ → Set (ParabolicSpace n)} {gk : ℕ → ParabolicSpace n → ParabolicSpace n}
    (hgk : ∀ k, IsParabolicLipschitzGraphFun (Wk k).1 (1 / ((k : ℝ) + 2)) (Ak k) (gk k))
    (haGk : ∀ k, a ∈ parabolicGraph (Ak k) (gk k))
    (hxk_dens : ∀ k, HasParabolicDensity (m : ℝ) (Ak k) (proj (Wk k).1 a)
      (ENNReal.ofReal ((2 : ℝ) ^ (-(m : ℝ)) * planeBallConst (Wk k).1 m)))
    (hμGk_loc : ∀ k, IsLocallyFiniteMeasure (μH[(m : ℝ)].restrict (parabolicGraph (Ak k) (gk k))))
    {r' : ℕ → ℝ} (hr'_pos : ∀ j, 0 < r' j) (hr'0 : Tendsto r' atTop (𝓝 0))
    {w : ℕ → ℝ≥0} (hw_enn : ∀ j, (w j : ℝ≥0∞) = (ENNReal.ofReal (r' j) ^ m)⁻¹)
    {ν₁ : Measure (ParabolicSpace n)} [IsLocallyFiniteMeasure ν₁]
    (hv_Gk : ∀ k : ℕ, TendstoVague atTop (fun j ↦
      w j • Measure.map (blowUp a (r' j))
        (μH[(m : ℝ)].restrict (parabolicGraph (Ak k) (gk k)))) ν₁)
    {q : ParabolicSpace n} (hqVa : q ∈ Wa.1) {R : ℝ} (hR : 0 < R) :
    ν₁ (closedBall q R) = ENNReal.ofReal (planeBallConst Wa.1 m * R ^ m) := by
  let Va : Submodule ℝ (ParabolicSpace n) := Wa.1
  have hVa : IsHomogeneousPlane n m Va := Wa.2
  let Vk : ℕ → Submodule ℝ (ParabolicSpace n) := fun k ↦ (Wk k).1
  have hVk : ∀ k, IsHomogeneousPlane n m (Vk k) := fun k ↦ (Wk k).2
  let Gk : ℕ → Set (ParabolicSpace n) := fun k ↦ parabolicGraph (Ak k) (gk k)
  let μGk : ℕ → Measure (ParabolicSpace n) := fun k ↦ μH[(m : ℝ)].restrict (Gk k)
  have hpVa_eq : ∀ᶠ k in atTop, planeBallConst (Vk k) m = planeBallConst Va m := by
    filter_upwards [(Metric.tendsto_nhds.1 hWk_lim 1 zero_lt_one)] with k hk
    rcases hVa with hhVa | hvVa
    · have hhVk := (isHorizontalPlane_iff_of_dist_lt_one hk).2 hhVa
      rw [planeBallConst_eq_two_pow hhVk, planeBallConst_eq_two_pow hhVa]
    · have hvVk := (isVerticalPlane_iff_of_dist_lt_one hk).2 hvVa
      rw [planeBallConst_eq_verticalBallConst hvVk, planeBallConst_eq_verticalBallConst hvVa]
  refine le_antisymm ?_ ?_
  · have hup_ε : ∀ ε : ℝ, 0 < ε →
        ν₁ (closedBall q R) ≤ ENNReal.ofReal (planeBallConst Va m * (R + ε) ^ m) :=
      fun ε hε ↦ by
        have hRε : 0 < R + ε := add_pos hR hε
        have hlim_k : Tendsto (fun k : ℕ ↦
            ENNReal.ofReal ((((1 / ((k : ℝ) + 2)) ^ 2 + 1) ^ ((m : ℝ) / 2) *
              planeBallConst Va m) * (R + ε) ^ m))
            atTop (𝓝 (ENNReal.ofReal (planeBallConst Va m * (R + ε) ^ m))) := by
          refine ENNReal.tendsto_ofReal ?_
          have hbase : Tendsto (fun k : ℕ ↦ (1 / ((k : ℝ) + 2)) ^ 2 + 1) atTop (𝓝 1) := by
            have h0 : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (𝓝 0) :=
              tendsto_const_nhds.div_atTop
                (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
            simpa using (h0.pow 2).add tendsto_const_nhds
          simpa using
            ((hbase.rpow_const (Or.inl one_ne_zero)).mul tendsto_const_nhds).mul tendsto_const_nhds
        refine ge_of_tendsto hlim_k ?_
        filter_upwards [hpVa_eq] with k hpk_eq
        have : ∀ j, IsLocallyFiniteMeasure (w j • Measure.map (blowUp a (r' j)) (μGk k)) :=
          fun j ↦ by
            have := hμGk_loc k
            have := isLocallyFiniteMeasure_map_blowUp (μGk k) a (hr'_pos j).ne'
            infer_instance
        calc ν₁ (closedBall q R)
            ≤ ν₁ (ball q (R + ε)) :=
              measure_mono (closedBall_subset_ball (lt_add_of_pos_right R hε))
          _ ≤ liminf (fun j ↦ (w j • Measure.map (blowUp a (r' j)) (μGk k))
                (ball q (R + ε))) atTop :=
              (hv_Gk k).measure_isOpen_le_liminf isOpen_ball
          _ ≤ ENNReal.ofReal ((((1 / ((k : ℝ) + 2)) ^ 2 + 1) ^ ((m : ℝ) / 2) *
                planeBallConst Va m) * (R + ε) ^ m) := by
              refine Filter.liminf_le_of_frequently_le'
                (Eventually.of_forall fun j ↦ ?_).frequently
              rw [smul_apply, ENNReal.smul_def, smul_eq_mul, hw_enn j,
                Measure.map_apply (continuous_blowUp a (r' j)).measurable isOpen_ball.measurableSet,
                preimage_blowUp_ball a (hr'_pos j) q (R + ε)]
              have hle_cb : (μGk k) (ball (a + dilate (r' j) q) (r' j * (R + ε))) ≤
                  μH[(m : ℝ)] (Gk k ∩ closedBall (a + dilate (r' j) q) (r' j * (R + ε))) := by
                dsimp [μGk]
                rw [← inter_comm, ← Measure.restrict_apply measurableSet_closedBall]
                exact measure_mono ball_subset_closedBall
              have hub := hle_cb.trans (graph_closedBall_upper_bound (hVk k) (hgk k)
                (a + dilate (r' j) q) (mul_pos (hr'_pos j) hRε))
              have hpVa_pos := planeBallConst_pos hVa
              rw [hpk_eq, show (((1 / ((k : ℝ) + 2)) ^ 2 + 1) ^ ((m : ℝ) / 2) *
                  planeBallConst Va m) * (r' j * (R + ε)) ^ m =
                  ((((1 / ((k : ℝ) + 2)) ^ 2 + 1) ^ ((m : ℝ) / 2) *
                  planeBallConst Va m) * (R + ε) ^ m) * r' j ^ m by rw [mul_pow]; ring,
                ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (hr'_pos j).le] at hub
              have hr0 : ENNReal.ofReal (r' j) ^ m ≠ 0 :=
                pow_ne_zero m (ENNReal.ofReal_pos.2 (hr'_pos j)).ne'
              have hrtop : ENNReal.ofReal (r' j) ^ m ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
              calc (ENNReal.ofReal (r' j) ^ m)⁻¹ *
                    (μGk k) (ball (a + dilate (r' j) q) (r' j * (R + ε)))
                  ≤ (ENNReal.ofReal (r' j) ^ m)⁻¹ *
                      (ENNReal.ofReal ((((1 / ((k : ℝ) + 2)) ^ 2 + 1) ^ ((m : ℝ) / 2) *
                        planeBallConst Va m) * (R + ε) ^ m) * ENNReal.ofReal (r' j) ^ m) := by
                    gcongr
                _ = _ := by
                    rw [mul_comm _ (ENNReal.ofReal (r' j) ^ m), ← mul_assoc,
                      ENNReal.inv_mul_cancel hr0 hrtop, one_mul]
    have hlim_ε : Tendsto (fun ε : ℝ ↦ ENNReal.ofReal (planeBallConst Va m * (R + ε) ^ m))
        (𝓝[>] 0) (𝓝 (ENNReal.ofReal (planeBallConst Va m * R ^ m))) := by
      refine ENNReal.tendsto_ofReal (tendsto_nhdsWithin_of_tendsto_nhds ?_)
      have hcont : Continuous (fun ε : ℝ ↦ planeBallConst Va m * (R + ε) ^ m) :=
        continuous_const.mul ((continuous_const.add continuous_id).pow m)
      simpa using hcont.tendsto 0
    exact ge_of_tendsto hlim_ε (eventually_of_mem self_mem_nhdsWithin fun ε hε ↦ hup_ε ε hε)
  · have hlo_ε : ∀ ε : ℝ, 0 < ε → ε < R →
        ENNReal.ofReal (planeBallConst Va m * (R - ε) ^ m) ≤ ν₁ (closedBall q R) :=
      fun ε hε hεR ↦ by
        have hRε_pos : 0 < R - ε := sub_pos.2 hεR
        have herr0 : Tendsto (fun k : ℕ ↦
            (1 / ((k : ℝ) + 2)) * (q.homNorm + R) + dist (Wk k) Wa * q.homNorm) atTop (𝓝 0) := by
          have h1 : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          have h2 : Tendsto (fun k : ℕ ↦ dist (Wk k) Wa) atTop (𝓝 0) :=
            tendsto_iff_dist_tendsto_zero.1 hWk_lim
          have h3 := (h1.mul_const (q.homNorm + R)).add (h2.mul_const q.homNorm)
          rwa [zero_mul, zero_mul, add_zero] at h3
        obtain ⟨k, hpk_eq, hdist1, herr_lt⟩ :=
          (hpVa_eq.and ((Metric.tendsto_nhds.1 hWk_lim 1 zero_lt_one).and
            (herr0.eventually (gt_mem_nhds hε)))).exists
        have : ∀ j, IsLocallyFiniteMeasure (w j • Measure.map (blowUp a (r' j)) (μGk k)) :=
          fun j ↦ by
            have := hμGk_loc k
            have := isLocallyFiniteMeasure_map_blowUp (μGk k) a (hr'_pos j).ne'
            infer_instance
        obtain ⟨xk, hxk_def⟩ : ∃ x : ParabolicSpace n, x = proj (Vk k) a := ⟨_, rfl⟩
        obtain ⟨bk, hbk_def⟩ : ∃ b : ParabolicSpace n, b = proj (Vk k) q := ⟨_, rfl⟩
        have hxk_A : xk ∈ Ak k := by
          obtain ⟨x, hxA, hxa⟩ := mem_parabolicGraph.1 (haGk k)
          have : xk = x := by
            rw [hxk_def, ← hxa, ← graphMap_apply, ((hgk k).proj_graphMap hxA).1]
          exact this ▸ hxA
        have haxk : graphMap (gk k) xk = a := by
          obtain ⟨x, hxA, hxa⟩ := mem_parabolicGraph.1 (haGk k)
          have hxeq : xk = x := by
            rw [hxk_def, ← hxa, ← graphMap_apply, ((hgk k).proj_graphMap hxA).1]
          rw [hxeq, graphMap_apply, hxa]
        have hsub_ball : ∀ j,
            parabolicGraph (Ak k ∩ closedBall (xk + dilate (r' j) bk) (r' j * (R - ε))) (gk k) ⊆
            Gk k ∩ (blowUp a (r' j) ⁻¹' closedBall q R) := fun j p hp ↦ by
          obtain ⟨y, ⟨hyA, hyB⟩, hyp⟩ := mem_parabolicGraph.1 hp
          refine ⟨mem_parabolicGraph.2 ⟨y, hyA, hyp⟩, ?_⟩
          rw [preimage_blowUp_closedBall a (hr'_pos j) q R, mem_closedBall]
          have hq_proj : proj Va q = q := proj_eq_self_iff.2 hqVa
          obtain ⟨dk, hdk_def⟩ : ∃ d : ParabolicSpace n, d = proj Va q - proj (Vk k) q :=
            ⟨_, rfl⟩
          have hdiff_eq : p - (a + dilate (r' j) q) =
              (y - (xk + dilate (r' j) bk)) + (gk k y - gk k xk) + (-dilate (r' j) dk) := by
            have ha_eq : a = xk + gk k xk := by rw [← haxk, graphMap_apply]
            have hq_split : q = bk + dk := by rw [hbk_def, hdk_def, hq_proj]; abel
            conv_lhs => rw [← hyp, ha_eq, hq_split, dilate_add]
            abel
          have h1 : (y - (xk + dilate (r' j) bk)).homNorm ≤ r' j * (R - ε) := by
            rw [← dist_eq]; exact mem_closedBall.1 hyB
          have hbk_norm : bk.homNorm ≤ q.homNorm := by
            rw [hbk_def]
            have hl := (lipschitzWith_proj (hVk k)).dist_le_mul q 0
            rwa [map_zero, dist_zero_right, dist_zero_right, NNReal.coe_one, one_mul] at hl
          have hyxk : dist y xk ≤ r' j * (q.homNorm + R) :=
            calc dist y xk
                ≤ dist y (xk + dilate (r' j) bk) + dist (xk + dilate (r' j) bk) xk :=
                  dist_triangle _ _ _
              _ ≤ r' j * (R - ε) + r' j * bk.homNorm := add_le_add (mem_closedBall.1 hyB)
                  (by rw [dist_eq, add_sub_cancel_left, homNorm_dilate (hr'_pos j).le])
              _ ≤ r' j * (R - ε) + r' j * q.homNorm :=
                  add_le_add le_rfl (mul_le_mul_of_nonneg_left hbk_norm (hr'_pos j).le)
              _ = r' j * (q.homNorm + R) - r' j * ε := by ring
              _ ≤ r' j * (q.homNorm + R) := sub_le_self _ (mul_nonneg (hr'_pos j).le hε.le)
          have h2 : (gk k y - gk k xk).homNorm ≤
              r' j * ((1 / ((k : ℝ) + 2)) * (q.homNorm + R)) := by
            rw [← dist_eq]
            calc dist (gk k y) (gk k xk)
                ≤ (1 / ((k : ℝ) + 2)) * dist y xk :=
                  (isParabolicLipschitzGraphFun_iff.1 (hgk k)).2.2 y hyA xk hxk_A
              _ ≤ (1 / ((k : ℝ) + 2)) * (r' j * (q.homNorm + R)) :=
                  mul_le_mul_of_nonneg_left hyxk (by positivity)
              _ = _ := by ring
          have h3 : (-dilate (r' j) dk).homNorm ≤ r' j * (dist (Wk k) Wa * q.homNorm) := by
            rw [homNorm_neg, homNorm_dilate (hr'_pos j).le, hdk_def]
            exact mul_le_mul_of_nonneg_left
              (homNorm_proj_sub_le_of_dist_lt_one hdist1 q) (hr'_pos j).le
          rw [dist_eq, hdiff_eq]
          calc ((y - (xk + dilate (r' j) bk)) + (gk k y - gk k xk) + (-dilate (r' j) dk)).homNorm
              ≤ ((y - (xk + dilate (r' j) bk)).homNorm + (gk k y - gk k xk).homNorm) +
                  (-dilate (r' j) dk).homNorm :=
                (homNorm_add_le _ _).trans (add_le_add (homNorm_add_le _ _) le_rfl)
            _ ≤ (r' j * (R - ε) + r' j * ((1 / ((k : ℝ) + 2)) * (q.homNorm + R))) +
                  r' j * (dist (Wk k) Wa * q.homNorm) :=
                add_le_add (add_le_add h1 h2) h3
            _ = r' j * (R - ε) + r' j * ((1 / ((k : ℝ) + 2)) * (q.homNorm + R) +
                  dist (Wk k) Wa * q.homNorm) := by ring
            _ ≤ r' j * (R - ε) + r' j * ε :=
                add_le_add le_rfl (mul_le_mul_of_nonneg_left herr_lt.le (hr'_pos j).le)
            _ = r' j * R := by ring
        have hr'_nhds : Tendsto r' atTop (𝓝[>] 0) :=
          tendsto_nhdsWithin_iff.2 ⟨hr'0, Eventually.of_forall hr'_pos⟩
        have hshift_lim := (tendsto_measure_inter_shifted_closedBall_div_pow_of_subset_plane
          (hVk k) (isParabolicLipschitzGraphFun_iff.1 (hgk k)).1 hxk_A
          (hbk_def ▸ proj_mem (Vk k) q) hRε_pos (hxk_def ▸ hxk_dens k)).comp hr'_nhds
        rw [hpk_eq] at hshift_lim
        calc ENNReal.ofReal (planeBallConst Va m * (R - ε) ^ m)
            = limsup (fun j ↦
                μH[(m : ℝ)] (Ak k ∩ closedBall (xk + dilate (r' j) bk) (r' j * (R - ε))) /
                  ENNReal.ofReal (r' j) ^ m) atTop := hshift_lim.limsup_eq.symm
          _ ≤ limsup (fun j ↦ (w j • Measure.map (blowUp a (r' j)) (μGk k))
                (closedBall q R)) atTop := by
              refine limsup_le_limsup (Eventually.of_forall fun j ↦ ?_)
              rw [smul_apply, ENNReal.smul_def, smul_eq_mul, hw_enn j, div_eq_mul_inv,
                mul_comm, Measure.map_apply (continuous_blowUp a (r' j)).measurable
                  measurableSet_closedBall]
              dsimp [μGk]
              rw [Measure.restrict_apply ((continuous_blowUp a (r' j)).measurable
                measurableSet_closedBall),
                inter_comm (blowUp a (r' j) ⁻¹' closedBall q R) (Gk k)]
              exact mul_le_mul_of_nonneg_left
                ((hausdorffMeasure_le_parabolicGraph (hVk k) (hgk k) inter_subset_left).trans
                  (measure_mono (hsub_ball j))) zero_le
          _ ≤ ν₁ (closedBall q R) :=
              (hv_Gk k).limsup_measure_isCompact_le (isCompact_closedBall q R)
    have hlim_ε : Tendsto (fun ε : ℝ ↦ ENNReal.ofReal (planeBallConst Va m * (R - ε) ^ m))
        (𝓝[>] 0) (𝓝 (ENNReal.ofReal (planeBallConst Va m * R ^ m))) := by
      refine ENNReal.tendsto_ofReal (tendsto_nhdsWithin_of_tendsto_nhds ?_)
      have hcont : Continuous (fun ε : ℝ ↦ planeBallConst Va m * (R - ε) ^ m) :=
        continuous_const.mul ((continuous_const.sub continuous_id).pow m)
      simpa using hcont.tendsto 0
    exact le_of_tendsto hlim_ε
      (eventually_of_mem (Ioo_mem_nhdsGT hR) fun ε ⟨hε0, hεR⟩ ↦ hlo_ε ε hε0 hεR)

private lemma ae_tangentMeasures_eq_plane_ray_of_pred_cover
    {P : Submodule ℝ (ParabolicSpace n) → Prop}
    (hP_hom : ∀ {V}, P V → IsHomogeneousPlane n m V)
    {E : Set (ParabolicSpace n)} (hE_meas : NullMeasurableSet E μH[(m : ℝ)])
    (hE_fin : μH[(m : ℝ)] E ≠ ⊤)
    (hcov : ∀ k : ℕ, ∃ S : Set (Set (ParabolicSpace n)), S.Countable ∧
      (∀ G ∈ S, ∃ V : Submodule ℝ (ParabolicSpace n), P V ∧
        IsLipschitzGraphOver n m (1 / ((k : ℝ) + 2)) V G) ∧
      μH[(m : ℝ)] (E \ ⋃₀ S) = 0)
    (htan_ae : ∀ᵐ a ∂μH[(m : ℝ)], a ∈ E → ∃ V : Submodule ℝ (ParabolicSpace n),
      P V ∧ IsParabolicApproxTangentPlaneAt n m E a V) :
    ∀ᵐ a ∂μH[(m : ℝ)], a ∈ E → ∃ V : Submodule ℝ (ParabolicSpace n),
      P V ∧ tangentMeasures (μH[(m : ℝ)].restrict E) a =
        {σ | ∃ c : ℝ≥0, 0 < c ∧ σ = c • μH[(m : ℝ)].restrict (V : Set (ParabolicSpace n))} := by
  let μ : Measure (ParabolicSpace n) := μH[(m : ℝ)].restrict E
  have : IsFiniteMeasure μ := ⟨by simp [μ, hE_fin.lt_top]⟩
  have hE_lg : IsLGRectifiable n m E := isLGRectifiable_iff.2 fun L hL ↦ by
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hL
    have hk2 : 1 / ((k : ℝ) + 2) < L :=
      (div_lt_div_of_pos_left one_pos (by positivity) (by linarith)).trans hk
    obtain ⟨S, hS_cnt, hS_G, hS_cov⟩ := hcov k
    refine isParabolicLipRectifiableWith_iff.2 ⟨hL, S, hS_cnt, fun G hGS ↦ ?_, hS_cov⟩
    obtain ⟨V, _, hVG⟩ := hS_G G hGS
    exact (isLipschitzGraphWith_iff.2 ⟨V, hVG⟩).mono_const hk2.le
  have hae_step_k : ∀ k : ℕ, ∀ᵐ a ∂μH[(m : ℝ)], a ∈ E →
      ∃ (V : Submodule ℝ (ParabolicSpace n)) (A : Set (ParabolicSpace n))
        (g : ParabolicSpace n → ParabolicSpace n),
        P V ∧ IsClosed A ∧ IsParabolicLipschitzGraphFun V (1 / ((k : ℝ) + 2)) A g ∧
          a ∈ parabolicGraph A g ∧
          HasParabolicDensity (m : ℝ) A (proj V a)
            (ENNReal.ofReal ((2 : ℝ) ^ (-(m : ℝ)) * planeBallConst V m)) ∧
          Tendsto (fun r : ℝ ↦
            μH[(m : ℝ)] ((parabolicGraph A g \ E) ∩ closedBall a r) / ENNReal.ofReal r ^ m)
            (𝓝[>] 0) (𝓝 0) ∧
          Tendsto (fun r : ℝ ↦
            μH[(m : ℝ)] ((E \ parabolicGraph A g) ∩ closedBall a r) / ENNReal.ofReal r ^ m)
            (𝓝[>] 0) (𝓝 0) := fun k ↦ by
    let Lk : ℝ := 1 / ((k : ℝ) + 2)
    have hLk_pos : 0 < Lk := by positivity
    obtain ⟨S, hS_cnt, hS_G, hS_cov⟩ := hcov k
    have hae_G : ∀ G ∈ S, ∀ᵐ a ∂μH[(m : ℝ)], a ∈ E ∩ G →
        ∃ (V : Submodule ℝ (ParabolicSpace n)) (A : Set (ParabolicSpace n))
          (g : ParabolicSpace n → ParabolicSpace n),
          P V ∧ IsClosed A ∧ IsParabolicLipschitzGraphFun V Lk A g ∧
            a ∈ parabolicGraph A g ∧
            HasParabolicDensity (m : ℝ) A (proj V a)
              (ENNReal.ofReal ((2 : ℝ) ^ (-(m : ℝ)) * planeBallConst V m)) ∧
            Tendsto (fun r : ℝ ↦
              μH[(m : ℝ)] ((parabolicGraph A g \ E) ∩ closedBall a r) / ENNReal.ofReal r ^ m)
              (𝓝[>] 0) (𝓝 0) ∧
            Tendsto (fun r : ℝ ↦
              μH[(m : ℝ)] ((E \ parabolicGraph A g) ∩ closedBall a r) / ENNReal.ofReal r ^ m)
              (𝓝[>] 0) (𝓝 0) := fun G hGS ↦ by
      obtain ⟨V, hPV, hVG⟩ := hS_G G hGS
      have hV := hP_hom hPV
      obtain ⟨_, _, A₀, g₀, hg₀, rfl⟩ := isLipschitzGraphOver_iff.1 hVG
      obtain ⟨g', _, hg', hsubG, hclG'⟩ :=
        exists_isClosed_extension_of_isParabolicLipschitzGraphFun hLk_pos.le hg₀
      let A' : Set (ParabolicSpace n) := closure A₀
      let G' : Set (ParabolicSpace n) := parabolicGraph A' g'
      have hG'_graph : IsLipschitzGraph n m G' :=
        isLipschitzGraph_iff.2 ⟨Lk, isLipschitzGraphWith_iff.2 ⟨V,
          isLipschitzGraphOver_iff.2 ⟨hLk_pos, hV, A', g', hg', rfl⟩⟩⟩
      let cV : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ (-(m : ℝ)) * planeBallConst V m)
      let BadA : Set (ParabolicSpace n) := {x ∈ A' | ¬ HasParabolicDensity (m : ℝ) A' x cV}
      have hBadA_null : μH[(m : ℝ)] BadA = 0 := by
        have hae := ae_hasParabolicDensity_of_subset_plane hV
          (isParabolicLipschitzGraphFun_iff.1 hg').1
        rw [ae_iff] at hae
        exact measure_mono_null (fun x hx ↦ not_imp.2 hx) hae
      have hBadG_null : μH[(m : ℝ)] (parabolicGraph BadA g') = 0 := by
        have hle := hausdorffMeasure_parabolicGraph_le hV hg' (fun _ h ↦ h.1 : BadA ⊆ A')
        rw [hBadA_null, mul_zero] at hle
        exact nonpos_iff_eq_zero.1 hle
      have hsdiff1_meas : NullMeasurableSet (E \ G') μH[(m : ℝ)] :=
        hE_meas.diff hclG'.measurableSet.nullMeasurableSet
      have hsdiff1_fin : μH[(m : ℝ)] (E \ G') ≠ ⊤ :=
        ne_top_of_le_ne_top hE_fin (measure_mono sdiff_subset)
      have hae_N : ∀ N : ℕ, ∀ᵐ a ∂μH[(m : ℝ)],
          a ∉ ((G' ∩ closedBall 0 ((N : ℝ) + 1)) \ E) →
            HasParabolicDensity (m : ℝ) ((G' ∩ closedBall 0 ((N : ℝ) + 1)) \ E) a 0 := fun N ↦
        ae_hasParabolicDensity_zero_compl_of_nullMeasurableSet (Nat.cast_nonneg m)
          ((hclG'.measurableSet.inter measurableSet_closedBall).nullMeasurableSet.diff hE_meas)
          (ne_top_of_le_ne_top
            (hausdorffMeasure_inter_closedBall_lt_top_of_isLipschitzGraph hG'_graph 0 _).ne
            (measure_mono sdiff_subset))
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 hBadG_null,
        ae_hasParabolicDensity_zero_compl_of_nullMeasurableSet (Nat.cast_nonneg m)
          hsdiff1_meas hsdiff1_fin, ae_all_iff.2 hae_N] with a ha_good ha_sdiff1 ha_N ⟨haE, haG₀⟩
      have haG' : a ∈ G' := hsubG haG₀
      obtain ⟨x, hxA', hxa⟩ := mem_parabolicGraph.1 haG'
      have hx_proj : proj V a = x := by rw [← hxa, ← graphMap_apply, (hg'.proj_graphMap hxA').1]
      have hx_dens : HasParabolicDensity (m : ℝ) A' (proj V a) cV := by
        rw [hx_proj]; by_contra hnot
        exact ha_good (mem_parabolicGraph.2 ⟨x, ⟨hxA', hnot⟩, hxa⟩)
      obtain ⟨N, hN⟩ := exists_nat_gt (dist a 0 + 1)
      have ha_not_N : a ∉ (G' ∩ closedBall 0 ((N : ℝ) + 1)) \ E := fun h ↦ h.2 haE
      have h0_N := tendsto_measure_inter_closedBall_div_pow_of_hasParabolicDensity
        (x₀ := a) (d := 0) le_rfl (by rw [mul_zero, ENNReal.ofReal_zero]; exact ha_N N ha_not_N)
      rw [ENNReal.ofReal_zero] at h0_N
      have h0_G'E : Tendsto (fun r : ℝ ↦
          μH[(m : ℝ)] ((G' \ E) ∩ closedBall a r) / ENNReal.ofReal r ^ m) (𝓝[>] 0) (𝓝 0) := by
        refine h0_N.congr' (eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one)
          fun r ⟨_, hr1⟩ ↦ ?_)
        congr 2; ext q
        simp only [mem_inter_iff, Set.mem_sdiff, mem_closedBall]
        refine ⟨fun ⟨⟨⟨hqG', _⟩, hqE⟩, hqa⟩ ↦ ⟨⟨hqG', hqE⟩, hqa⟩,
          fun ⟨⟨hqG', hqE⟩, hqa⟩ ↦ ⟨⟨⟨hqG', ?_⟩, hqE⟩, hqa⟩⟩
        linarith [dist_triangle q a 0]
      have h0_EG' := tendsto_measure_inter_closedBall_div_pow_of_hasParabolicDensity
        (x₀ := a) (d := 0) le_rfl
        (by rw [mul_zero, ENNReal.ofReal_zero]; exact ha_sdiff1 (fun h ↦ h.2 haG'))
      rw [ENNReal.ofReal_zero] at h0_EG'
      exact ⟨V, A', g', hPV, isClosed_closure, hg', haG', hx_dens, h0_G'E, h0_EG'⟩
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hS_cov,
      (ae_ball_iff hS_cnt).2 hae_G] with a ha_cov haG haE
    have haU : a ∈ ⋃₀ S := by by_contra hnot; exact ha_cov ⟨haE, hnot⟩
    obtain ⟨G, hGS, haG_mem⟩ := mem_sUnion.1 haU
    exact haG G hGS ⟨haE, haG_mem⟩
  have hae_supp_μ : ∀ᵐ a ∂μH[(m : ℝ)], a ∈ E → a ∈ μ.support := by
    have hs : ∀ᵐ x ∂μ, x ∈ μ.support := μ.support_mem_ae
    rwa [ae_restrict_iff'₀ hE_meas] at hs
  filter_upwards [htan_ae, ae_unique_isParabolicApproxTangentPlaneAt hE_meas hE_fin,
    ae_hasParabolicDensity_of_isLGRectifiable hE_meas hE_fin hE_lg,
    ae_upperDensity_bounds_of_nullMeasurableSet (Nat.cast_nonneg m) hE_meas hE_fin,
    ae_all_iff.2 hae_step_k, hae_supp_μ]
    with a ha_tan ha_uniq ha_dens ha_bds ha_k ha_supp haE
  obtain ⟨Va, hPVa, htanVa⟩ := ha_tan haE
  have hVa := hP_hom hPVa
  have hm1 : 1 ≤ m := hVa.bounds.1
  let da_enn : ℝ≥0∞ := density (m : ℝ) E a
  have hda_has : HasParabolicDensity (m : ℝ) E a da_enn := by
    rcases ha_dens haE with h1 | hv
    · have heq : da_enn = 1 := by dsimp [da_enn]; rw [density_def, h1.upperDensity_eq]
      rwa [heq]
    · have heq : da_enn = ENNReal.ofReal ((2 : ℝ) ^ (-(m : ℝ)) * verticalBallConst m) := by
        dsimp [da_enn]; rw [density_def, hv.upperDensity_eq]
      rwa [heq]
  have hda_pos : 0 < da_enn :=
    (ENNReal.ofReal_pos.2 (by positivity)).trans_le (ha_bds haE).1
  have hda_le1 : da_enn ≤ 1 := (ha_bds haE).2
  let da : ℝ := da_enn.toReal
  have hda_real_pos : 0 < da :=
    ENNReal.toReal_pos hda_pos.ne' (hda_le1.trans_lt ENNReal.one_lt_top).ne
  have hda_eq_ofReal : da_enn = ENNReal.ofReal da :=
    (ENNReal.ofReal_toReal (hda_le1.trans_lt ENNReal.one_lt_top).ne).symm
  have hE_ball_lim : Tendsto (fun r : ℝ ↦ μ (closedBall a r) / ENNReal.ofReal r ^ m)
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal ((2 : ℝ) ^ m * da))) := by
    have h1 := tendsto_measure_inter_closedBall_div_pow_of_hasParabolicDensity
      (d := (2 : ℝ) ^ m * da) (by positivity) (by
        have heq : (2 : ℝ) ^ (-(m : ℝ)) * ((2 : ℝ) ^ m * da) = da := by
          rw [Real.rpow_neg zero_le_two, Real.rpow_natCast, ← mul_assoc,
            inv_mul_cancel₀ (pow_ne_zero m two_ne_zero), one_mul]
        rwa [heq, ← hda_eq_ofReal])
    exact h1.congr' (eventually_of_mem self_mem_nhdsWithin fun r (_ : 0 < r) ↦ by
      dsimp only
      rw [Measure.restrict_apply measurableSet_closedBall, inter_comm])
  choose Vk Ak gk hPVk hAk_cl hgk haGk hxk_dens h0_GkE h0_EGk using fun k ↦ ha_k k haE
  have hVk : ∀ k, IsHomogeneousPlane n m (Vk k) := fun k ↦ hP_hom (hPVk k)
  let Wk : ℕ → HomogeneousPlane n m := fun k ↦ ⟨Vk k, hVk k⟩
  let Wa : HomogeneousPlane n m := ⟨Va, hVa⟩
  have hWk_lim : Tendsto Wk atTop (𝓝 Wa) := by
    by_contra hnot_lim
    rw [Metric.tendsto_atTop] at hnot_lim
    push Not at hnot_lim
    obtain ⟨ε₀, hε₀_pos, hfar⟩ := hnot_lim
    have hstep_sub : ∀ j : ℕ, ∃ k ≥ j, ε₀ ≤ dist (Wk k) Wa := fun j ↦ hfar j
    let idx : ℕ → ℕ := fun j ↦ Nat.recOn j (hstep_sub 0).choose
      fun _ prev ↦ (hstep_sub (prev + 1)).choose
    have hidx_mono : StrictMono idx := strictMono_nat_of_lt_succ fun j ↦
      Nat.lt_of_succ_le (hstep_sub (idx j + 1)).choose_spec.1
    have hidx_far : ∀ j, ε₀ ≤ dist (Wk (idx j)) Wa := fun j ↦ by
      cases j with
      | zero => exact (hstep_sub 0).choose_spec.2
      | succ j => exact (hstep_sub (idx j + 1)).choose_spec.2
    obtain ⟨W', -, ψ, hψ_mono, hψ_lim⟩ :=
      (isCompact_univ : IsCompact (univ : Set (HomogeneousPlane n m))).isSeqCompact
        (x := fun j ↦ Wk (idx j)) fun _ ↦ mem_univ _
    have hW'_tan : IsParabolicApproxTangentPlaneAt n m E a W'.1 := by
      refine isParabolicApproxTangentPlaneAt_iff.2 ⟨W'.2, fun s hs ↦ ?_⟩
      let u : ℝ := min (s / 2) (1 / 2)
      have hu0 : 0 < u := lt_min (half_pos hs) (by norm_num)
      have hu_le : u ≤ s := (min_le_left _ _).trans (half_le_self hs.le)
      obtain ⟨η, hη_pos, hη_sub⟩ := exists_parabolicCone_subset_of_lt (n := n) (m := m)
        (half_pos hu0) (half_lt_self hu0)
      have hsk0 : Tendsto (fun j : ℕ ↦ (2 : ℝ) / (Nat.cast (idx (ψ j)) + 2)) atTop (𝓝 0) := by
        have hbase0 : Tendsto (fun k : ℕ ↦ (2 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        exact hbase0.comp (hidx_mono.comp hψ_mono).tendsto_atTop
      obtain ⟨j, hj_sk, hj_dist⟩ :=
        ((hsk0.eventually (gt_mem_nhds (half_pos hu0))).and
          ((Metric.tendsto_nhds.1 hψ_lim η hη_pos))).exists
      let k := idx (ψ j)
      have hGk_cone : parabolicGraph (Ak k) (gk k) \ {a} ⊆
          parabolicCone a (Vk k) (2 / ((k : ℝ) + 2)) := fun p ⟨hpG, hpa⟩ ↦ by
        obtain ⟨x, hxA, hxp⟩ := mem_parabolicGraph.1 hpG
        obtain ⟨x₀, hx₀A, hx₀a⟩ := mem_parabolicGraph.1 (haGk k)
        have hproj_diff : proj (orthCompl (Vk k)) (p - a) = gk k x - gk k x₀ := by
          rw [← hxp, ← hx₀a, ← graphMap_apply, ← graphMap_apply, map_sub,
            ((hgk k).proj_graphMap hxA).2, ((hgk k).proj_graphMap hx₀A).2]
        have hlip_p : (gk k x - gk k x₀).homNorm ≤ (1 / ((k : ℝ) + 2)) * (p - a).homNorm := by
          rw [← dist_eq, ← dist_eq]
          refine ((isParabolicLipschitzGraphFun_iff.1 (hgk k)).2.2 x hxA x₀ hx₀A).trans ?_
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc dist x x₀ ≤ dist (graphMap (gk k) x) (graphMap (gk k) x₀) :=
                dist_le_dist_graphMap (hVk k) (hgk k) hxA hx₀A
            _ = dist p a := by rw [graphMap_apply, graphMap_apply, hxp, hx₀a]
        rw [mem_parabolicCone, hproj_diff]
        have hp_pos : 0 < (p - a).homNorm := homNorm_pos.2 (sub_ne_zero.2 hpa)
        refine hlip_p.trans_lt (mul_lt_mul_of_pos_right ?_ hp_pos)
        exact div_lt_div_of_pos_right (one_lt_two : (1 : ℝ) < 2)
          (by positivity : (0 : ℝ) < (k : ℝ) + 2)
      have hcone_sub : parabolicCone a (Vk k) (2 / ((k : ℝ) + 2)) ⊆ parabolicCone a W'.1 s :=
        fun q hq ↦ by
          have hq1 : q ∈ parabolicCone a (Vk k) (u / 2) :=
            mem_parabolicCone.2 ((mem_parabolicCone.1 hq).trans_le
              (mul_le_mul_of_nonneg_right hj_sk.le (homNorm_nonneg _)))
          have hq2 : q ∈ parabolicCone a W'.1 u := hη_sub (Wk k) W' hj_dist a hq1
          exact mem_parabolicCone.2 ((mem_parabolicCone.1 hq2).trans_le
            (mul_le_mul_of_nonneg_right hu_le (homNorm_nonneg _)))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (h0_EGk k)
        (Eventually.of_forall fun _ ↦ zero_le) (Eventually.of_forall fun r ↦ ?_)
      refine ENNReal.div_le_div_right ?_ _
      have hcov : (E ∩ closedBall a r) \ parabolicCone a W'.1 s ⊆
          ((E \ parabolicGraph (Ak k) (gk k)) ∩ closedBall a r) ∪ {a} :=
        fun p ⟨⟨hpE, hpB⟩, hpC⟩ ↦ by
        by_cases hpa : p = a
        · exact Or.inr (mem_singleton_iff.2 hpa)
        · by_cases hpG : p ∈ parabolicGraph (Ak k) (gk k)
          · exact False.elim (hpC (hcone_sub (hGk_cone ⟨hpG, hpa⟩)))
          · exact Or.inl ⟨⟨hpE, hpG⟩, hpB⟩
      calc μH[(m : ℝ)] ((E ∩ closedBall a r) \ parabolicCone a W'.1 s)
          ≤ μH[(m : ℝ)] ((E \ parabolicGraph (Ak k) (gk k)) ∩ closedBall a r) +
              μH[(m : ℝ)] ({a} : Set (ParabolicSpace n)) :=
            (measure_mono hcov).trans (measure_union_le _ _)
        _ = μH[(m : ℝ)] ((E \ parabolicGraph (Ak k) (gk k)) ∩ closedBall a r) := by
            rw [hausdorffMeasure_singleton_zero_of_one_le hm1 a, add_zero]
    have hV_eq : Va = W'.1 := ha_uniq haE Va W'.1 htanVa hW'_tan
    have hW_eq : Wa = W' := Subtype.ext hV_eq
    have hdist0 : Tendsto (fun j ↦ dist (Wk (idx (ψ j))) Wa) atTop (𝓝 0) := by
      rw [hW_eq]; exact tendsto_iff_dist_tendsto_zero.1 hψ_lim
    obtain ⟨j, hj_lt⟩ := (hdist0.eventually (gt_mem_nhds hε₀_pos)).exists
    exact (hidx_far (ψ j)).not_gt hj_lt
  have htan_nonempty : (tangentMeasures μ a).Nonempty := by
    let rs : ℕ → ℝ := fun i ↦ ((i : ℝ) + 1)⁻¹
    have hrs_pos : ∀ i, 0 < rs i := fun i ↦ by dsimp [rs]; positivity
    have hrs0 : Tendsto rs atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    let cs : ℕ → ℝ≥0 := fun i ↦ ((rs i ^ m)⁻¹).toNNReal
    have hcs_pos : ∀ i, 0 < cs i := fun i ↦
      Real.toNNReal_pos.2 (inv_pos.2 (pow_pos (hrs_pos i) m))
    let μs : ℕ → Measure (ParabolicSpace n) := fun i ↦ cs i • Measure.map (blowUp a (rs i)) μ
    have hcs_enn : ∀ i, (cs i : ℝ≥0∞) = (ENNReal.ofReal (rs i) ^ m)⁻¹ := fun i ↦ by
      dsimp [cs]
      rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (inv_nonneg.2 (pow_nonneg
        (hrs_pos i).le m)), ENNReal.ofReal_inv_of_pos (pow_pos (hrs_pos i) m),
        ENNReal.ofReal_pow (hrs_pos i).le]
    have hball_lim : ∀ {R : ℝ}, 0 < R →
        Tendsto (fun i ↦ μs i (closedBall 0 R)) atTop
          (𝓝 (ENNReal.ofReal ((2 * R) ^ m * da))) := fun {R} hR ↦ by
      have hrsR : Tendsto (fun i ↦ rs i * R) atTop (𝓝[>] 0) :=
        tendsto_nhdsWithin_iff.2 ⟨by simpa using hrs0.mul_const R,
          Eventually.of_forall fun i ↦ mul_pos (hrs_pos i) hR⟩
      have h1 : Tendsto (fun i ↦ ENNReal.ofReal (R ^ m) *
          (μ (closedBall a (rs i * R)) / ENNReal.ofReal (rs i * R) ^ m)) atTop
          (𝓝 (ENNReal.ofReal (R ^ m) * ENNReal.ofReal ((2 : ℝ) ^ m * da))) :=
        ENNReal.Tendsto.const_mul (hE_ball_lim.comp hrsR) (Or.inr ENNReal.ofReal_ne_top)
      rw [← ENNReal.ofReal_mul (pow_nonneg hR.le m),
        show R ^ m * ((2 : ℝ) ^ m * da) = (2 * R) ^ m * da by rw [mul_pow]; ring] at h1
      refine h1.congr fun i ↦ ?_
      dsimp only [μs]
      rw [smul_apply, ENNReal.smul_def, smul_eq_mul, map_blowUp_closedBall_zero μ a (hrs_pos i) R,
        hcs_enn i, ENNReal.ofReal_mul (hrs_pos i).le, mul_pow, ENNReal.ofReal_pow hR.le,
        div_eq_mul_inv]
      have hR0 : ENNReal.ofReal R ^ m ≠ 0 := pow_ne_zero m (ENNReal.ofReal_pos.2 hR).ne'
      have hRtop : ENNReal.ofReal R ^ m ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
      rw [ENNReal.mul_inv (Or.inr hRtop) (Or.inr hR0)]
      have hrw : ENNReal.ofReal R ^ m * (μ (closedBall a (rs i * R)) *
          ((ENNReal.ofReal (rs i) ^ m)⁻¹ * (ENNReal.ofReal R ^ m)⁻¹)) =
          (ENNReal.ofReal R ^ m * (ENNReal.ofReal R ^ m)⁻¹) *
            ((ENNReal.ofReal (rs i) ^ m)⁻¹ * μ (closedBall a (rs i * R))) := by ring
      rw [hrw, ENNReal.mul_inv_cancel hR0 hRtop, one_mul]
    have hbdd : ∀ R : ℝ, 0 < R → ∃ M < (⊤ : ℝ≥0∞), ∀ i, μs i (closedBall 0 R) ≤ M :=
      fun R hR ↦ by
        have hev := (hball_lim hR).eventually (gt_mem_nhds
          (ENNReal.lt_add_right ENNReal.ofReal_ne_top one_ne_zero))
        obtain ⟨K₀, hK₀⟩ := eventually_atTop.1 hev
        let M : ℝ≥0∞ := max (ENNReal.ofReal ((2 * R) ^ m * da) + 1)
          ((Finset.range K₀).sup fun i ↦ μs i (closedBall 0 R))
        have hM_lt : M < ⊤ := max_lt
          (ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top, ENNReal.one_lt_top⟩)
          ((Finset.sup_lt_iff (by simp)).2 fun i _ ↦ by
            have := isLocallyFiniteMeasure_map_blowUp μ a (hrs_pos i).ne'
            exact (isCompact_closedBall (0 : ParabolicSpace n) R).measure_lt_top)
        refine ⟨M, hM_lt, fun i ↦ ?_⟩
        by_cases hi : i < K₀
        · exact le_max_of_le_right (Finset.le_sup (f := fun i ↦ μs i (closedBall 0 R))
            (Finset.mem_range.2 hi))
        · exact le_max_of_le_left (hK₀ i (not_lt.1 hi)).le
    obtain ⟨ν₀, φ, hν₀_loc, hφ_mono, hv₀, -⟩ := exists_subseq_tendstoVague_of_closedBall_le μs hbdd
    have : IsLocallyFiniteMeasure ν₀ := hν₀_loc
    have : ∀ j, IsLocallyFiniteMeasure (μs (φ j)) := fun j ↦ by
      have := isLocallyFiniteMeasure_map_blowUp μ a (hrs_pos (φ j)).ne'; infer_instance
    have hpos_ball : 0 < ν₀ (closedBall 0 1) := by
      have hlim_sub := (hball_lim zero_lt_one).comp hφ_mono.tendsto_atTop
      have hle := hlim_sub.limsup_eq.symm.trans_le
        (hv₀.limsup_measure_isCompact_le (isCompact_closedBall 0 1))
      exact (ENNReal.ofReal_pos.2 (by positivity)).trans_le hle
    have hν₀_ne : ν₀ ≠ 0 := fun h0 ↦ hpos_ball.ne' (by simp [h0])
    exact ⟨ν₀, hν₀_ne, hν₀_loc, fun j ↦ cs (φ j), fun j ↦ rs (φ j),
      fun j ↦ hcs_pos (φ j), fun j ↦ hrs_pos (φ j), hrs0.comp hφ_mono.tendsto_atTop, hv₀⟩
  have hmem_flat : ∀ ν ∈ tangentMeasures μ a,
      ∃ c : ℝ≥0, 0 < c ∧ ν = c • μH[(m : ℝ)].restrict (Va : Set (ParabolicSpace n)) := by
    intro ν hν
    have hsupp_Va : ν.support ⊆ (Va : Set (ParabolicSpace n)) :=
      support_subset_of_lowerDensity_pos_of_isParabolicApproxTangentPlaneAt hE_fin
        (hda_has.lowerDensity_eq ▸ hda_pos) htanVa hν
    rcases hν with ⟨hν0, hνloc, cs, rs, hcs_pos, hrs_pos, hrs0, hv⟩
    have : IsLocallyFiniteMeasure ν := hνloc
    have : ∀ i, IsLocallyFiniteMeasure (cs i • Measure.map (blowUp a (rs i)) μ) := fun i ↦ by
      have := isLocallyFiniteMeasure_map_blowUp μ a (hrs_pos i).ne'; infer_instance
    obtain ⟨p_s, hp_s⟩ := Measure.nonempty_support hν0
    let R₀ : ℝ := dist p_s 0 + 1
    have hR₀_pos : 0 < R₀ := by linarith [dist_nonneg (x := p_s) (y := 0)]
    have hν_R₀ : 0 < ν (ball 0 R₀) :=
      (Measure.mem_support_iff_forall p_s).1 hp_s _
        (isOpen_ball.mem_nhds (mem_ball.2 (lt_add_one _)))
    have hrs_nhds : Tendsto rs atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨hrs0, Eventually.of_forall hrs_pos⟩
    have hrsR₀_nhds : Tendsto (fun i ↦ rs i * R₀) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨by simpa using hrs0.mul_const R₀,
        Eventually.of_forall fun i ↦ mul_pos (hrs_pos i) hR₀_pos⟩
    let α : ℕ → ℝ := fun i ↦ (cs i : ℝ) * rs i ^ m
    have hα_bounds : ∃ (m_lo M_hi : ℝ), 0 < m_lo ∧ ∀ᶠ i in atTop, α i ∈ Icc m_lo M_hi := by
      have hhalf_lt : ν (ball 0 R₀) / 2 < ν (ball 0 R₀) := by
        have hfin : ν (ball 0 R₀) ≠ ⊤ := ((measure_mono ball_subset_closedBall).trans_lt
          (isCompact_closedBall 0 R₀).measure_lt_top).ne
        have hpos : 0 < (ν (ball 0 R₀)).toReal := ENNReal.toReal_pos hν_R₀.ne' hfin
        conv_rhs => rw [← ENNReal.ofReal_toReal hfin]
        conv_lhs => rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_ofNat,
          ← ENNReal.ofReal_div_of_pos zero_lt_two]
        exact (ENNReal.ofReal_lt_ofReal_iff hpos).2 (half_lt_self hpos)
      have hev_open := eventually_lt_of_lt_liminf
        (hhalf_lt.trans_le (hv.measure_isOpen_le_liminf isOpen_ball))
      have hev_comp := eventually_lt_of_limsup_lt
        ((hv.limsup_measure_isCompact_le (isCompact_closedBall 0 1)).trans_lt
          (ENNReal.lt_add_right (isCompact_closedBall (0 : ParabolicSpace n) 1).measure_lt_top.ne
            one_ne_zero))
      let C_hi : ℝ := (2 : ℝ) ^ m * da + 1
      let C_lo : ℝ := (2 : ℝ) ^ m * da / 2
      have hClo_pos : 0 < C_lo := by dsimp [C_lo]; positivity
      have hChi_pos : 0 < C_hi := by dsimp [C_hi]; positivity
      have hlt_Chi : ENNReal.ofReal ((2 : ℝ) ^ m * da) < ENNReal.ofReal C_hi :=
        (ENNReal.ofReal_lt_ofReal_iff hChi_pos).2 (by dsimp [C_hi]; linarith)
      have hev_R₀_hi := (hE_ball_lim.comp hrsR₀_nhds).eventually (gt_mem_nhds hlt_Chi)
      have hev_1_lo := (hE_ball_lim.comp hrs_nhds).eventually
        (lt_mem_nhds ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2
          (half_lt_self (by positivity : 0 < (2 : ℝ) ^ m * da))))
      let m_lo : ℝ := (ν (ball 0 R₀) / 2).toReal / (C_hi * R₀ ^ m)
      let M_hi : ℝ := (ν (closedBall 0 1) + 1).toReal / C_lo
      have hm_lo_pos : 0 < m_lo := by
        refine div_pos (ENNReal.toReal_pos
          (ENNReal.div_ne_zero.2 ⟨hν_R₀.ne', ENNReal.ofNat_ne_top⟩)
          (ENNReal.div_ne_top ((measure_mono ball_subset_closedBall).trans_lt
            (isCompact_closedBall 0 R₀).measure_lt_top).ne (by norm_num)))
          (mul_pos (by dsimp [C_hi]; positivity) (pow_pos hR₀_pos m))
      refine ⟨m_lo, M_hi, hm_lo_pos, ?_⟩
      filter_upwards [hev_open, hev_comp, hev_R₀_hi, hev_1_lo] with i h1 h2 h3 h4
      dsimp only [Function.comp_apply] at h3 h4
      rw [smul_apply, ENNReal.smul_def, smul_eq_mul, map_blowUp_ball_zero μ a (hrs_pos i) R₀] at h1
      rw [smul_apply, ENNReal.smul_def, smul_eq_mul, map_blowUp_closedBall_zero μ a (hrs_pos i) 1,
        mul_one] at h2
      have hμR₀_le : μ (ball a (rs i * R₀)) ≤
          ENNReal.ofReal (C_hi * R₀ ^ m * rs i ^ m) := by
        have hden0 : ENNReal.ofReal (rs i * R₀) ^ m ≠ 0 :=
          pow_ne_zero m (ENNReal.ofReal_pos.2 (mul_pos (hrs_pos i) hR₀_pos)).ne'
        have hdentop : ENNReal.ofReal (rs i * R₀) ^ m ≠ ⊤ :=
          ENNReal.pow_ne_top ENNReal.ofReal_ne_top
        have hle := ((ENNReal.div_lt_iff (Or.inl hden0) (Or.inl hdentop)).1 h3).le
        refine (measure_mono ball_subset_closedBall).trans (hle.trans_eq ?_)
        rw [← ENNReal.ofReal_pow (mul_pos (hrs_pos i) hR₀_pos).le,
          ← ENNReal.ofReal_mul hChi_pos.le]
        congr 1; rw [mul_pow]; ring
      have hμ1_ge : ENNReal.ofReal (C_lo * rs i ^ m) ≤ μ (closedBall a (rs i)) := by
        have hden0 : ENNReal.ofReal (rs i) ^ m ≠ 0 :=
          pow_ne_zero m (ENNReal.ofReal_pos.2 (hrs_pos i)).ne'
        have hdentop : ENNReal.ofReal (rs i) ^ m ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
        have hge := ((ENNReal.lt_div_iff_mul_lt (Or.inl hden0) (Or.inl hdentop)).1 h4).le
        rwa [← ENNReal.ofReal_pow (hrs_pos i).le, ← ENNReal.ofReal_mul hClo_pos.le] at hge
      refine ⟨?_, ?_⟩
      · have hineq : ν (ball 0 R₀) / 2 ≤ ENNReal.ofReal (α i * (C_hi * R₀ ^ m)) := by
          refine h1.le.trans ((mul_le_mul_of_nonneg_left hμR₀_le zero_le).trans_eq ?_)
          rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
          congr 1; dsimp [α]; ring
        have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hineq
        rw [ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg (NNReal.coe_nonneg _)
          (pow_nonneg (hrs_pos i).le m)) (mul_nonneg (by dsimp [C_hi]; positivity)
          (pow_nonneg hR₀_pos.le m)))] at htr
        exact (div_le_iff₀ (mul_pos (by dsimp [C_hi]; positivity) (pow_pos hR₀_pos m))).2 htr
      · have hineq : ENNReal.ofReal (α i * C_lo) ≤ ν (closedBall 0 1) + 1 := by
          refine le_trans ?_ h2.le
          calc ENNReal.ofReal (α i * C_lo)
              = (cs i : ℝ≥0∞) * ENNReal.ofReal (C_lo * rs i ^ m) := by
                rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
                congr 1; dsimp [α]; ring
            _ ≤ (cs i : ℝ≥0∞) * μ (closedBall a (rs i)) := by gcongr
        have htr := ENNReal.toReal_mono
          (ENNReal.add_ne_top.2
            ⟨(isCompact_closedBall 0 1).measure_lt_top.ne, ENNReal.one_ne_top⟩) hineq
        rw [ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg (NNReal.coe_nonneg _)
          (pow_nonneg (hrs_pos i).le m)) hClo_pos.le)] at htr
        exact (le_div_iff₀ hClo_pos).2 htr
    obtain ⟨m_lo, M_hi, hm_lo_pos, hev_Icc⟩ := hα_bounds
    obtain ⟨I₀, hI₀⟩ := eventually_atTop.1 hev_Icc
    obtain ⟨α₀, hα₀_mem, ψ₀, hψ₀_mono, hψ₀_lim⟩ :=
      isCompact_Icc.isSeqCompact (x := fun j ↦ α (j + I₀))
        fun j ↦ hI₀ (j + I₀) (Nat.le_add_left _ _)
    let ψ : ℕ → ℕ := fun j ↦ ψ₀ j + I₀
    have hψ_mono : StrictMono ψ := fun j₁ j₂ hlt ↦ Nat.add_lt_add_right (hψ₀_mono hlt) I₀
    have hα_lim : Tendsto (fun j ↦ α (ψ j)) atTop (𝓝 α₀) := hψ₀_lim
    have hα₀_pos : 0 < α₀ := hm_lo_pos.trans_le hα₀_mem.1
    let c_ν : ℝ≥0 := α₀.toNNReal
    have hc_ν_pos : 0 < c_ν := Real.toNNReal_pos.2 hα₀_pos
    let ν₁ : Measure (ParabolicSpace n) := c_ν⁻¹ • ν
    have : IsLocallyFiniteMeasure ν₁ := inferInstance
    let r' : ℕ → ℝ := fun j ↦ rs (ψ j)
    have hr'_pos : ∀ j, 0 < r' j := fun j ↦ hrs_pos (ψ j)
    have hr'0 : Tendsto r' atTop (𝓝 0) := hrs0.comp hψ_mono.tendsto_atTop
    let w : ℕ → ℝ≥0 := fun j ↦ ((r' j ^ m)⁻¹).toNNReal
    have hw_enn : ∀ j, (w j : ℝ≥0∞) = (ENNReal.ofReal (r' j) ^ m)⁻¹ := fun j ↦ by
      dsimp [w]
      rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (inv_nonneg.2 (pow_nonneg
        (hr'_pos j).le m)), ENNReal.ofReal_inv_of_pos (pow_pos (hr'_pos j) m),
        ENNReal.ofReal_pow (hr'_pos j).le]
    have hv₁ : TendstoVague atTop (fun j ↦ w j • Measure.map (blowUp a (r' j)) μ) ν₁ := by
      have hinv_lim : Tendsto (fun j ↦ ((α (ψ j)).toNNReal)⁻¹) atTop (𝓝 c_ν⁻¹) :=
        ((continuous_real_toNNReal.tendsto α₀).comp hα_lim).inv₀ hc_ν_pos.ne'
      have hsmul := ((hv.comp hψ_mono.tendsto_atTop).smul hinv_lim)
      refine fun f ↦ (hsmul f).congr' ?_
      filter_upwards [eventually_ge_atTop 0] with j _
      have hα_pos_j : 0 < α (ψ j) := hm_lo_pos.trans_le (hI₀ (ψ j) (Nat.le_add_left _ _)).1
      rw [smul_smul]
      congr 2
      apply NNReal.coe_injective
      rw [NNReal.coe_mul, NNReal.coe_inv, Real.coe_toNNReal _ hα_pos_j.le,
        Real.coe_toNNReal _ (inv_nonneg.2 (pow_nonneg (hr'_pos j).le m))]
      dsimp [α, r']
      field_simp [(NNReal.coe_pos.2 (hcs_pos (ψ j))).ne', (pow_pos (hrs_pos (ψ j)) m).ne']
    let Gk : ℕ → Set (ParabolicSpace n) := fun k ↦ parabolicGraph (Ak k) (gk k)
    let μGk : ℕ → Measure (ParabolicSpace n) := fun k ↦ μH[(m : ℝ)].restrict (Gk k)
    have hGk_cl : ∀ k, IsClosed (Gk k) :=
      fun k ↦ isClosed_parabolicGraph_of_isClosed (hAk_cl k) (hgk k)
    have hμGk_loc : ∀ k, IsLocallyFiniteMeasure (μGk k) := fun k ↦
      isLocallyFiniteMeasure_restrict_of_isLipschitzGraph
        (isLipschitzGraph_iff.2 ⟨1 / ((k : ℝ) + 2), isLipschitzGraphWith_iff.2 ⟨Vk k,
          isLipschitzGraphOver_iff.2 ⟨by positivity, hVk k, Ak k, gk k, hgk k, rfl⟩⟩⟩)
    have hv_Gk : ∀ k : ℕ,
        TendstoVague atTop (fun j ↦ w j • Measure.map (blowUp a (r' j)) (μGk k)) ν₁ :=
      fun k f ↦ by
        obtain ⟨R_f0, hR_f0⟩ :=
          f.hasCompactSupport.isBounded.subset_closedBall (0 : ParabolicSpace n)
        let R_f : ℝ := max R_f0 1
        have hRf_pos : 0 < R_f := lt_of_lt_of_le zero_lt_one (le_max_right R_f0 1)
        have hf_sub : tsupport (f : ParabolicSpace n → ℝ) ⊆ closedBall 0 R_f :=
          hR_f0.trans (closedBall_subset_closedBall (le_max_left _ _))
        let Mf : ℝ := ‖f.toBoundedContinuousFunction‖
        have hr'Rf : Tendsto (fun j ↦ r' j * R_f) atTop (𝓝[>] 0) :=
          tendsto_nhdsWithin_iff.2 ⟨by simpa using hr'0.mul_const R_f,
            Eventually.of_forall fun j ↦ mul_pos (hr'_pos j) hRf_pos⟩
        have hdiff_enn0 : Tendsto (fun j ↦ ENNReal.ofReal (R_f ^ m) *
            (μH[(m : ℝ)] ((E \ Gk k) ∩ closedBall a (r' j * R_f)) /
              ENNReal.ofReal (r' j * R_f) ^ m +
            μH[(m : ℝ)] ((Gk k \ E) ∩ closedBall a (r' j * R_f)) /
              ENNReal.ofReal (r' j * R_f) ^ m)) atTop (𝓝 0) := by
          have hsum0 := ((h0_EGk k).comp hr'Rf).add ((h0_GkE k).comp hr'Rf)
          rw [add_zero] at hsum0
          simpa using ENNReal.Tendsto.const_mul hsum0 (Or.inr ENNReal.ofReal_ne_top)
        have hdiff_real0 : Tendsto (fun j ↦ Mf * (ENNReal.ofReal (R_f ^ m) *
            (μH[(m : ℝ)] ((E \ Gk k) ∩ closedBall a (r' j * R_f)) /
              ENNReal.ofReal (r' j * R_f) ^ m +
            μH[(m : ℝ)] ((Gk k \ E) ∩ closedBall a (r' j * R_f)) /
              ENNReal.ofReal (r' j * R_f) ^ m)).toReal) atTop (𝓝 0) := by
          simpa using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hdiff_enn0).const_mul Mf
        have hdiff_int0 : Tendsto (fun j ↦
            ∫ p, f p ∂(w j • Measure.map (blowUp a (r' j)) μ) -
            ∫ p, f p ∂(w j • Measure.map (blowUp a (r' j)) (μGk k))) atTop (𝓝 0) := by
          refine squeeze_zero_norm (fun j ↦ ?_) hdiff_real0
          let gj : ParabolicSpace n → ℝ := fun p ↦ f (blowUp a (r' j) p)
          let Bj : Set (ParabolicSpace n) := closedBall a (r' j * R_f)
          have hgj_supp : Function.support gj ⊆ Bj := fun p hp ↦ by
            have h1 : p ∈ blowUp a (r' j) ⁻¹' closedBall 0 R_f :=
              hf_sub (subset_tsupport f hp)
            rwa [preimage_blowUp_closedBall a (hr'_pos j) 0 R_f, dilate_zero_right, add_zero]
              at h1
          have hgj_cont : Continuous gj := f.continuous.comp (continuous_blowUp a (r' j))
          have hgj_le : ∀ p, ‖gj p‖ ≤ Mf :=
            fun p ↦ BoundedContinuousFunction.norm_coe_le_norm f.toBoundedContinuousFunction
              (blowUp a (r' j) p)
          have h1_meas : NullMeasurableSet ((E \ Gk k) ∩ Bj) μH[(m : ℝ)] :=
            (hE_meas.diff (hGk_cl k).measurableSet.nullMeasurableSet).inter
              measurableSet_closedBall.nullMeasurableSet
          have h2_meas : NullMeasurableSet ((Gk k \ E) ∩ Bj) μH[(m : ℝ)] :=
            ((hGk_cl k).measurableSet.nullMeasurableSet.diff hE_meas).inter
              measurableSet_closedBall.nullMeasurableSet
          have hE_fin_Bj : μH[(m : ℝ)] (E ∩ Bj) < ⊤ :=
            (measure_mono inter_subset_left).trans_lt hE_fin.lt_top
          have hG_fin_Bj : μH[(m : ℝ)] (Gk k ∩ Bj) < ⊤ := by
            have := hμGk_loc k
            rw [← inter_comm, ← Measure.restrict_apply measurableSet_closedBall]
            exact (isCompact_closedBall a (r' j * R_f)).measure_lt_top
          have hint_on : ∀ {S : Set (ParabolicSpace n)}, μH[(m : ℝ)] S < ⊤ →
              IntegrableOn gj S μH[(m : ℝ)] := fun {S} hS ↦
            (integrableOn_const (C := Mf) (hs := hS.ne)).mono'
              hgj_cont.aestronglyMeasurable.restrict (ae_of_all _ hgj_le)
          have hmapE : ∫ p, f p ∂Measure.map (blowUp a (r' j)) μ =
              ∫ p in E ∩ Bj, gj p ∂μH[(m : ℝ)] := by
            rw [integral_map (f := fun p ↦ (f p : ℝ))
              (continuous_blowUp a (r' j)).measurable.aemeasurable
              f.continuous.aestronglyMeasurable]
            have hrw_res : (μ.restrict Bj) = μH[(m : ℝ)].restrict (E ∩ Bj) := by
              dsimp [μ]; rw [Measure.restrict_restrict measurableSet_closedBall, inter_comm]
            rw [← hrw_res]
            symm
            exact setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp ↦
              Function.notMem_support.1 fun hs ↦ hp (hgj_supp hs)
          have hmapG : ∫ p, f p ∂Measure.map (blowUp a (r' j)) (μGk k) =
              ∫ p in Gk k ∩ Bj, gj p ∂μH[(m : ℝ)] := by
            rw [integral_map (f := fun p ↦ (f p : ℝ))
              (continuous_blowUp a (r' j)).measurable.aemeasurable
              f.continuous.aestronglyMeasurable]
            have hrw_res : ((μGk k).restrict Bj) = μH[(m : ℝ)].restrict (Gk k ∩ Bj) := by
              dsimp [μGk]; rw [Measure.restrict_restrict measurableSet_closedBall, inter_comm]
            rw [← hrw_res]
            symm
            exact setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp ↦
              Function.notMem_support.1 fun hs ↦ hp (hgj_supp hs)
          have hsplitE : ∫ p in E ∩ Bj, gj p ∂μH[(m : ℝ)] =
              ∫ p in E ∩ Gk k ∩ Bj, gj p ∂μH[(m : ℝ)] +
              ∫ p in (E \ Gk k) ∩ Bj, gj p ∂μH[(m : ℝ)] := by
            have hun : E ∩ Bj = (E ∩ Gk k ∩ Bj) ∪ ((E \ Gk k) ∩ Bj) := by
              ext p; simp only [mem_inter_iff, mem_union, Set.mem_sdiff]
              exact ⟨fun ⟨hpE, hpB⟩ ↦ by
                by_cases h : p ∈ Gk k; exacts [Or.inl ⟨⟨hpE, h⟩, hpB⟩, Or.inr ⟨⟨hpE, h⟩, hpB⟩],
                fun h ↦ h.elim (fun ⟨⟨hpE, _⟩, hpB⟩ ↦ ⟨hpE, hpB⟩)
                  (fun ⟨⟨hpE, _⟩, hpB⟩ ↦ ⟨hpE, hpB⟩)⟩
            have hdisj : Disjoint (E ∩ Gk k ∩ Bj) ((E \ Gk k) ∩ Bj) :=
              disjoint_left.2 fun _ hp1 hp2 ↦ hp2.1.2 hp1.1.2
            have hsub1 : E ∩ Gk k ∩ Bj ⊆ E ∩ Bj := fun _ h ↦ ⟨h.1.1, h.2⟩
            rw [hun, setIntegral_union₀ hdisj.aedisjoint h1_meas
              (hint_on ((measure_mono hsub1).trans_lt hE_fin_Bj))
              (hint_on ((measure_mono (inter_subset_inter_left _ sdiff_subset)).trans_lt
                hE_fin_Bj))]
          have hsplitG : ∫ p in Gk k ∩ Bj, gj p ∂μH[(m : ℝ)] =
              ∫ p in E ∩ Gk k ∩ Bj, gj p ∂μH[(m : ℝ)] +
              ∫ p in (Gk k \ E) ∩ Bj, gj p ∂μH[(m : ℝ)] := by
            have hun : Gk k ∩ Bj = (E ∩ Gk k ∩ Bj) ∪ ((Gk k \ E) ∩ Bj) := by
              ext p; simp only [mem_inter_iff, mem_union, Set.mem_sdiff]
              exact ⟨fun ⟨hpG, hpB⟩ ↦ by
                by_cases h : p ∈ E; exacts [Or.inl ⟨⟨h, hpG⟩, hpB⟩, Or.inr ⟨⟨hpG, h⟩, hpB⟩],
                fun h ↦ h.elim (fun ⟨⟨_, hpG⟩, hpB⟩ ↦ ⟨hpG, hpB⟩)
                  (fun ⟨⟨hpG, _⟩, hpB⟩ ↦ ⟨hpG, hpB⟩)⟩
            have hdisj : Disjoint (E ∩ Gk k ∩ Bj) ((Gk k \ E) ∩ Bj) :=
              disjoint_left.2 fun _ hp1 hp2 ↦ hp2.1.2 hp1.1.1
            have hsub1 : E ∩ Gk k ∩ Bj ⊆ E ∩ Bj := fun _ h ↦ ⟨h.1.1, h.2⟩
            rw [hun, setIntegral_union₀ hdisj.aedisjoint h2_meas
              (hint_on ((measure_mono hsub1).trans_lt hE_fin_Bj))
              (hint_on ((measure_mono (inter_subset_inter_left _ sdiff_subset)).trans_lt
                hG_fin_Bj))]
          rw [Real.norm_eq_abs, integral_smul_nnreal_measure, integral_smul_nnreal_measure,
            NNReal.smul_def, NNReal.smul_def, smul_eq_mul, smul_eq_mul, hmapE, hmapG,
            hsplitE, hsplitG]
          have hcancel : (w j : ℝ) * (∫ p in E ∩ Gk k ∩ Bj, gj p ∂μH[(m : ℝ)] +
              ∫ p in (E \ Gk k) ∩ Bj, gj p ∂μH[(m : ℝ)]) -
              (w j : ℝ) * (∫ p in E ∩ Gk k ∩ Bj, gj p ∂μH[(m : ℝ)] +
              ∫ p in (Gk k \ E) ∩ Bj, gj p ∂μH[(m : ℝ)]) =
              (w j : ℝ) * (∫ p in (E \ Gk k) ∩ Bj, gj p ∂μH[(m : ℝ)] -
              ∫ p in (Gk k \ E) ∩ Bj, gj p ∂μH[(m : ℝ)]) := by ring
          rw [hcancel, abs_mul, abs_of_nonneg (NNReal.coe_nonneg _)]
          have hbnd1 : |∫ p in (E \ Gk k) ∩ Bj, gj p ∂μH[(m : ℝ)]| ≤
              Mf * (μH[(m : ℝ)] ((E \ Gk k) ∩ Bj)).toReal := by
            calc |∫ p in (E \ Gk k) ∩ Bj, gj p ∂μH[(m : ℝ)]|
                = ‖∫ p in (E \ Gk k) ∩ Bj, gj p ∂μH[(m : ℝ)]‖ := (Real.norm_eq_abs _).symm
              _ ≤ Mf * μH[(m : ℝ)].real ((E \ Gk k) ∩ Bj) :=
                  norm_setIntegral_le_of_norm_le_const
                    ((measure_mono (inter_subset_inter_left _ sdiff_subset)).trans_lt hE_fin_Bj)
                    fun p _ ↦ hgj_le p
              _ = Mf * (μH[(m : ℝ)] ((E \ Gk k) ∩ Bj)).toReal := by rw [Measure.real_def]
          have hbnd2 : |∫ p in (Gk k \ E) ∩ Bj, gj p ∂μH[(m : ℝ)]| ≤
              Mf * (μH[(m : ℝ)] ((Gk k \ E) ∩ Bj)).toReal := by
            calc |∫ p in (Gk k \ E) ∩ Bj, gj p ∂μH[(m : ℝ)]|
                = ‖∫ p in (Gk k \ E) ∩ Bj, gj p ∂μH[(m : ℝ)]‖ := (Real.norm_eq_abs _).symm
              _ ≤ Mf * μH[(m : ℝ)].real ((Gk k \ E) ∩ Bj) :=
                  norm_setIntegral_le_of_norm_le_const
                    ((measure_mono (inter_subset_inter_left _ sdiff_subset)).trans_lt hG_fin_Bj)
                    fun p _ ↦ hgj_le p
              _ = Mf * (μH[(m : ℝ)] ((Gk k \ E) ∩ Bj)).toReal := by rw [Measure.real_def]
          have htri_int : |∫ p in (E \ Gk k) ∩ Bj, gj p ∂μH[(m : ℝ)] -
              ∫ p in (Gk k \ E) ∩ Bj, gj p ∂μH[(m : ℝ)]| ≤
              Mf * ((μH[(m : ℝ)] ((E \ Gk k) ∩ Bj)).toReal +
                (μH[(m : ℝ)] ((Gk k \ E) ∩ Bj)).toReal) := by
            have := abs_sub_le (∫ p in (E \ Gk k) ∩ Bj, gj p ∂μH[(m : ℝ)]) 0
              (∫ p in (Gk k \ E) ∩ Bj, gj p ∂μH[(m : ℝ)])
            rw [sub_zero, zero_sub, abs_neg] at this
            linarith
          have hw_real : (w j : ℝ) = (r' j ^ m)⁻¹ := by
            dsimp [w]; exact Real.coe_toNNReal _ (inv_nonneg.2 (pow_nonneg (hr'_pos j).le m))
          have htr_rhs : (ENNReal.ofReal (R_f ^ m) *
              (μH[(m : ℝ)] ((E \ Gk k) ∩ Bj) / ENNReal.ofReal (r' j * R_f) ^ m +
              μH[(m : ℝ)] ((Gk k \ E) ∩ Bj) / ENNReal.ofReal (r' j * R_f) ^ m)).toReal =
              (w j : ℝ) * ((μH[(m : ℝ)] ((E \ Gk k) ∩ Bj)).toReal +
                (μH[(m : ℝ)] ((Gk k \ E) ∩ Bj)).toReal) := by
            have hf1 : μH[(m : ℝ)] ((E \ Gk k) ∩ Bj) ≠ ⊤ :=
              ((measure_mono (inter_subset_inter_left _ sdiff_subset)).trans_lt hE_fin_Bj).ne
            have hf2 : μH[(m : ℝ)] ((Gk k \ E) ∩ Bj) ≠ ⊤ :=
              ((measure_mono (inter_subset_inter_left _ sdiff_subset)).trans_lt hG_fin_Bj).ne
            have hden0 : ENNReal.ofReal (r' j * R_f) ^ m ≠ 0 :=
              pow_ne_zero m (ENNReal.ofReal_pos.2 (mul_pos (hr'_pos j) hRf_pos)).ne'
            rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hRf_pos.le m),
              ENNReal.toReal_add (ENNReal.div_ne_top hf1 hden0) (ENNReal.div_ne_top hf2 hden0),
              ENNReal.toReal_div, ENNReal.toReal_div,
              ← ENNReal.ofReal_pow (mul_pos (hr'_pos j) hRf_pos).le,
              ENNReal.toReal_ofReal (pow_nonneg (mul_pos (hr'_pos j) hRf_pos).le m),
              mul_pow, hw_real]
            field_simp [(pow_pos (hr'_pos j) m).ne', (pow_pos hRf_pos m).ne']
          rw [htr_rhs]
          calc (w j : ℝ) * |∫ p in (E \ Gk k) ∩ Bj, gj p ∂μH[(m : ℝ)] -
                ∫ p in (Gk k \ E) ∩ Bj, gj p ∂μH[(m : ℝ)]|
              ≤ (w j : ℝ) * (Mf * ((μH[(m : ℝ)] ((E \ Gk k) ∩ Bj)).toReal +
                  (μH[(m : ℝ)] ((Gk k \ E) ∩ Bj)).toReal)) :=
                mul_le_mul_of_nonneg_left htri_int (NNReal.coe_nonneg _)
            _ = Mf * ((w j : ℝ) * ((μH[(m : ℝ)] ((E \ Gk k) ∩ Bj)).toReal +
                  (μH[(m : ℝ)] ((Gk k \ E) ∩ Bj)).toReal)) := by ring
        simpa only [sub_sub_cancel, sub_zero] using (hv₁ f).sub hdiff_int0
    have hsupp_ν₁ : ν₁.support ⊆ (Va : Set (ParabolicSpace n)) := fun p hp ↦
      hsupp_Va <| (Measure.mem_support_iff_forall p).2 fun U hU ↦ by
        have hp1 := (Measure.mem_support_iff_forall p).1 hp U hU
        by_contra hle
        have h0 : ν U = 0 := nonpos_iff_eq_zero.1 (not_lt.1 hle)
        change 0 < (c_ν⁻¹ • ν) U at hp1
        rw [smul_apply, ENNReal.smul_def, smul_eq_mul, h0, mul_zero] at hp1
        exact lt_irrefl 0 hp1
    have hν₁_eq := eq_smul_hausdorffMeasure_restrict_of_support_subset_of_closedBall_eq
      (ν := ν₁) hVa hsupp_ν₁ (c := 1) fun q hq {R} hR ↦ by
        rw [ENNReal.coe_one, one_mul]
        exact closedBall_measure_eq_of_approx_graph_blowUps hWk_lim hgk haGk hxk_dens
          hμGk_loc hr'_pos hr'0 hw_enn hv_Gk hq hR
    rw [one_smul] at hν₁_eq
    refine ⟨c_ν, hc_ν_pos, ?_⟩
    rw [← hν₁_eq]
    change _ = c_ν • (c_ν⁻¹ • ν)
    rw [smul_smul, mul_inv_cancel₀ hc_ν_pos.ne', one_smul]
  refine ⟨Va, hPVa, ?_⟩
  obtain ⟨ν₀, hν₀_mem⟩ := htan_nonempty
  obtain ⟨c₀, hc₀_pos, hν₀_eq⟩ := hmem_flat ν₀ hν₀_mem
  ext σ; simp only [mem_ofPred_eq]
  refine ⟨fun hσ ↦ hmem_flat σ hσ, ?_⟩
  rintro ⟨c, hc_pos, rfl⟩
  have h1 := smul_mem_tangentMeasures hν₀_mem (c := c * c₀⁻¹) (mul_pos hc_pos (inv_pos.2 hc₀_pos))
  rwa [hν₀_eq, smul_smul, mul_assoc, inv_mul_cancel₀ hc₀_pos.ne', mul_one] at h1

/-- **`(2) ⇔ (4)` of Theorem 1.1 (`\label{main}`, `main.tex` lines 556–560)**: an
$\mathcal{H}^m$-null-measurable set $E \subseteq \mathbb{P}^n$ with $\mathcal{H}^m(E) < \infty$ is
LG $m$-rectifiable if and only if at $\mathcal{H}^m$-almost every $a \in E$ there exists an
$m$-flat measure $\lambda_a$ such that
$\mathrm{Tan}(\mathcal{H}^m \mathbin{\llcorner} E, a) = \{c \lambda_a : 0 < c < \infty\}$. -/
theorem isLGRectifiable_iff_ae_isFlatMeasure_ray
    {E : Set (ParabolicSpace n)} (hE_meas : NullMeasurableSet E μH[(m : ℝ)])
    (hE_fin : μH[(m : ℝ)] E ≠ ⊤) :
    IsLGRectifiable n m E ↔
      ∀ᵐ a ∂μH[(m : ℝ)], a ∈ E → ∃ ν : Measure (ParabolicSpace n), IsFlatMeasure n m ν ∧
        tangentMeasures (μH[(m : ℝ)].restrict E) a =
          {σ | ∃ c : ℝ≥0, 0 < c ∧ σ = c • ν} := by
  refine ⟨fun hE ↦ ?_, fun hae ↦ ?_⟩
  · have htan := (isLGRectifiable_iff_ae_hasParabolicApproxTangentPlaneAt hE_meas hE_fin).1 hE
    have hcov : ∀ k : ℕ, ∃ S : Set (Set (ParabolicSpace n)), S.Countable ∧
        (∀ G ∈ S, ∃ V : Submodule ℝ (ParabolicSpace n), IsHomogeneousPlane n m V ∧
          IsLipschitzGraphOver n m (1 / ((k : ℝ) + 2)) V G) ∧
        μH[(m : ℝ)] (E \ ⋃₀ S) = 0 := fun k ↦ by
      obtain ⟨_, S, hS_cnt, hS_G, hS_cov⟩ :=
        isParabolicLipRectifiableWith_iff.1
          ((isLGRectifiable_iff.1 hE) (1 / ((k : ℝ) + 2)) (by positivity))
      refine ⟨S, hS_cnt, fun G hGS ↦ ?_, hS_cov⟩
      obtain ⟨V, hVG⟩ := isLipschitzGraphWith_iff.1 (hS_G G hGS)
      exact ⟨V, (isLipschitzGraphOver_iff.1 hVG).2.1, hVG⟩
    filter_upwards [ae_tangentMeasures_eq_plane_ray_of_pred_cover (fun h ↦ h) hE_meas hE_fin hcov
      (by filter_upwards [htan] with a ha haE
          obtain ⟨V, htanV⟩ := hasParabolicApproxTangentPlaneAt_iff.1 (ha haE)
          exact ⟨V, (isParabolicApproxTangentPlaneAt_iff.1 htanV).1, htanV⟩)]
      with a ha haE
    obtain ⟨V, hV, hray⟩ := ha haE
    exact ⟨μH[(m : ℝ)].restrict (V : Set _),
      isFlatMeasure_iff.2 ⟨V, hV, 1, zero_lt_one, (one_smul _ _).symm⟩, hray⟩
  · rw [isLGRectifiable_iff_ae_hasParabolicApproxTangentPlaneAt hE_meas hE_fin]
    filter_upwards [hae, ae_isParabolicApproxTangentPlaneAt_of_tangentMeasures_eq_flat_ray
      hE_meas hE_fin] with a ha ha_imp haE
    obtain ⟨ν, hflat, hray⟩ := ha haE
    obtain ⟨V, hV, c, hc, rfl⟩ := isFlatMeasure_iff.1 hflat
    exact hasParabolicApproxTangentPlaneAt_iff.2 ⟨V, ha_imp haE V hV c hc hray⟩

/-- **`(2) ⇔ (5)` of Theorem 1.1 (`\label{main}`, `main.tex` lines 561–562)**: for
$1 \le m \le n + 1$, an $\mathcal{H}^m$-null-measurable set $E \subseteq \mathbb{P}^n$ with
$\mathcal{H}^m(E) < \infty$ is LG $m$-rectifiable if and only if
$\mathcal{H}^m \mathbin{\llcorner} E$ has a unique tangent measure at $\mathcal{H}^m$-almost every
$a \in E$. -/
theorem isLGRectifiable_iff_ae_hasUniqueTangentMeasure
    (hm1 : 1 ≤ m) (hmn1 : m ≤ n + 1) {E : Set (ParabolicSpace n)}
    (hE_meas : NullMeasurableSet E μH[(m : ℝ)]) (hE_fin : μH[(m : ℝ)] E ≠ ⊤) :
    IsLGRectifiable n m E ↔
      ∀ᵐ a ∂μH[(m : ℝ)], a ∈ E → HasUniqueTangentMeasure (μH[(m : ℝ)].restrict E) a :=
  (isLGRectifiable_iff_ae_isFlatMeasure_ray hE_meas hE_fin).trans
    (ae_hasUniqueTangentMeasure_restrict_iff_ae_isFlatMeasure hm1 hmn1 hE_meas hE_fin)

end Theorem11Equivalences

/-! ### 5. Theorem 4.12 (`\label{main1}`, `(2) ↔ (4)`) -/

section HorizontalVerticalDecompositions
variable {n m : ℕ}

/-- **`(2) ⇔ (4)` of Theorem 4.12 (`\label{main1}`, horizontal case, `main.tex` lines 586–594)**:
an $\mathcal{H}^m$-null-measurable set $E \subseteq \mathbb{P}^n$ with $\mathcal{H}^m(E) < \infty$
is horizontally LG $m$-rectifiable if and only if at $\mathcal{H}^m$-almost every $a \in E$ there
exists a horizontal $m$-flat measure $\lambda_a$ spanning
$\mathrm{Tan}(\mathcal{H}^m \mathbin{\llcorner} E, a)$. -/
theorem isHorizontallyLGRectifiable_iff_ae_isHorizontalFlatMeasure_ray
    {E : Set (ParabolicSpace n)} (hE_meas : NullMeasurableSet E μH[(m : ℝ)])
    (hE_fin : μH[(m : ℝ)] E ≠ ⊤) :
    IsHorizontallyLGRectifiable n m E ↔
      ∀ᵐ a ∂μH[(m : ℝ)], a ∈ E → ∃ ν : Measure (ParabolicSpace n),
        IsHorizontalFlatMeasure n m ν ∧
          tangentMeasures (μH[(m : ℝ)].restrict E) a =
            {σ | ∃ c : ℝ≥0, 0 < c ∧ σ = c • ν} := by
  refine ⟨fun hE ↦ ?_, fun hae ↦ ?_⟩
  · have htan :=
      (isHorizontallyLGRectifiable_iff_ae_hasHorizontalApproxTangentPlaneAt hE_meas hE_fin).1 hE
    have hcov : ∀ k : ℕ, ∃ S : Set (Set (ParabolicSpace n)), S.Countable ∧
        (∀ G ∈ S, ∃ V : Submodule ℝ (ParabolicSpace n), IsHorizontalPlane n m V ∧
          IsLipschitzGraphOver n m (1 / ((k : ℝ) + 2)) V G) ∧
        μH[(m : ℝ)] (E \ ⋃₀ S) = 0 := fun k ↦ by
      obtain ⟨S, hS_cnt, hS_G, hS_cov⟩ :=
        isHorizontallyLGRectifiable_iff.1 hE (1 / ((k : ℝ) + 2)) (by positivity)
      refine ⟨S, hS_cnt, fun G hGS ↦ ?_, hS_cov⟩
      obtain ⟨hLk, V, hhV, A, g, hg, hG_eq⟩ := isHorizontalLipschitzGraphWith_iff.1 (hS_G G hGS)
      exact ⟨V, hhV, isLipschitzGraphOver_iff.2 ⟨hLk, Or.inl hhV, A, g, hg, hG_eq⟩⟩
    filter_upwards [ae_tangentMeasures_eq_plane_ray_of_pred_cover Or.inl hE_meas hE_fin hcov
      (by filter_upwards [htan] with a ha haE
          exact hasHorizontalApproxTangentPlaneAt_iff.1 (ha haE))]
      with a ha haE
    obtain ⟨V, hhV, hray⟩ := ha haE
    exact ⟨μH[(m : ℝ)].restrict (V : Set _),
      isHorizontalFlatMeasure_iff.2 ⟨V, hhV, 1, zero_lt_one, (one_smul _ _).symm⟩, hray⟩
  · rw [isHorizontallyLGRectifiable_iff_ae_hasHorizontalApproxTangentPlaneAt hE_meas hE_fin]
    filter_upwards [hae, ae_isParabolicApproxTangentPlaneAt_of_tangentMeasures_eq_flat_ray
      hE_meas hE_fin] with a ha ha_imp haE
    obtain ⟨ν, hflat, hray⟩ := ha haE
    obtain ⟨V, hhV, c, hc, rfl⟩ := isHorizontalFlatMeasure_iff.1 hflat
    exact hasHorizontalApproxTangentPlaneAt_iff.2 ⟨V, hhV, ha_imp haE V (Or.inl hhV) c hc hray⟩

/-- **`(2) ⇔ (4)` of Theorem 4.12 (`\label{main1}`, vertical case, `main.tex` lines 586–594)**:
an $\mathcal{H}^m$-null-measurable set $E \subseteq \mathbb{P}^n$ with $\mathcal{H}^m(E) < \infty$
is vertically LG $m$-rectifiable if and only if at $\mathcal{H}^m$-almost every $a \in E$ there
exists a vertical $m$-flat measure $\lambda_a$ spanning
$\mathrm{Tan}(\mathcal{H}^m \mathbin{\llcorner} E, a)$. -/
theorem isVerticallyLGRectifiable_iff_ae_isVerticalFlatMeasure_ray
    {E : Set (ParabolicSpace n)} (hE_meas : NullMeasurableSet E μH[(m : ℝ)])
    (hE_fin : μH[(m : ℝ)] E ≠ ⊤) :
    IsVerticallyLGRectifiable n m E ↔
      ∀ᵐ a ∂μH[(m : ℝ)], a ∈ E → ∃ ν : Measure (ParabolicSpace n),
        IsVerticalFlatMeasure n m ν ∧
          tangentMeasures (μH[(m : ℝ)].restrict E) a =
            {σ | ∃ c : ℝ≥0, 0 < c ∧ σ = c • ν} := by
  refine ⟨fun hE ↦ ?_, fun hae ↦ ?_⟩
  · have htan :=
      (isVerticallyLGRectifiable_iff_ae_hasVerticalApproxTangentPlaneAt hE_meas hE_fin).1 hE
    have hcov : ∀ k : ℕ, ∃ S : Set (Set (ParabolicSpace n)), S.Countable ∧
        (∀ G ∈ S, ∃ V : Submodule ℝ (ParabolicSpace n), IsVerticalPlane n m V ∧
          IsLipschitzGraphOver n m (1 / ((k : ℝ) + 2)) V G) ∧
        μH[(m : ℝ)] (E \ ⋃₀ S) = 0 := fun k ↦ by
      obtain ⟨S, hS_cnt, hS_G, hS_cov⟩ :=
        isVerticallyLGRectifiable_iff.1 hE (1 / ((k : ℝ) + 2)) (by positivity)
      refine ⟨S, hS_cnt, fun G hGS ↦ ?_, hS_cov⟩
      obtain ⟨hLk, V, hvV, A, g, hg, hG_eq⟩ := isVerticalLipschitzGraphWith_iff.1 (hS_G G hGS)
      exact ⟨V, hvV, isLipschitzGraphOver_iff.2 ⟨hLk, Or.inr hvV, A, g, hg, hG_eq⟩⟩
    filter_upwards [ae_tangentMeasures_eq_plane_ray_of_pred_cover Or.inr hE_meas hE_fin hcov
      (by filter_upwards [htan] with a ha haE
          exact hasVerticalApproxTangentPlaneAt_iff.1 (ha haE))]
      with a ha haE
    obtain ⟨V, hvV, hray⟩ := ha haE
    exact ⟨μH[(m : ℝ)].restrict (V : Set _),
      isVerticalFlatMeasure_iff.2 ⟨V, hvV, 1, zero_lt_one, (one_smul _ _).symm⟩, hray⟩
  · rw [isVerticallyLGRectifiable_iff_ae_hasVerticalApproxTangentPlaneAt hE_meas hE_fin]
    filter_upwards [hae, ae_isParabolicApproxTangentPlaneAt_of_tangentMeasures_eq_flat_ray
      hE_meas hE_fin] with a ha ha_imp haE
    obtain ⟨ν, hflat, hray⟩ := ha haE
    obtain ⟨V, hvV, c, hc, rfl⟩ := isVerticalFlatMeasure_iff.1 hflat
    exact hasVerticalApproxTangentPlaneAt_iff.2 ⟨V, hvV, ha_imp haE V (Or.inr hvV) c hc hray⟩

end HorizontalVerticalDecompositions

end

end ParabolicSpace

end Papers.arxiv_2103_16401
