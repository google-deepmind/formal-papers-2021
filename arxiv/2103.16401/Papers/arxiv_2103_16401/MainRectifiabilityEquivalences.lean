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

public import Papers.arxiv_2103_16401.ParabolicDifferentiability

import Mathlib.MeasureTheory.Measure.RegularityCompacts

/-!
# Main Characterizations of Parabolic Rectifiability and H/V Decompositions

This module completes Section 5 (`\label{Paradiff}`, lines 704–744), Theorem 1.1 (`\label{main}`,
lines 141–150), Theorem 4.12 (`\label{main1}`, lines 586–594), and Corollary 4.13 (lines 598–600) of
Pertti Mattila's *Parabolic rectifiability, tangent planes and tangent measures*
(`arXiv:2103.16401v4`):

1. **Equivalence of $C^1G$ and LG rectifiability (`(1) ⇔ (2)`, lines 710–715)**: Lusin-type $C^1$
   exhaustion on compact domains via Theorem 5.2 (`\label{diffthm}`), establishing `(1) ⇔ (2)` in
   full generality and in the horizontal and vertical settings.
2. **Full Theorem 1.1 (`\label{main}`) and Theorem 4.12 (`\label{main1}`)**: five-way `List.TFAE`
   for parabolic $m$-rectifiability and four-way `List.TFAE` for horizontal and vertical parabolic
   $m$-rectifiability.
3. **Corollary 4.13 (lines 598–600)**: $\mathcal{H}^m$-almost-everywhere unique decomposition
   $E = E_1 \cup E_2$ of any parabolic $m$-rectifiable set into horizontally and vertically
   parabolic $m$-rectifiable parts.

## Source correspondence

* `main.tex` (`arXiv:2103.16401v4`):
  * Section 1, Theorem 1.1 `\label{main}` (lines 141–150) & Section 5 completion (lines 710–715):
    `ParabolicSpace.isC1GRectifiable_iff_isLGRectifiable`,
    `ParabolicSpace.parabolicRectifiable_tfae`.
  * Section 4, Theorem 4.12 `\label{main1}` (lines 586–594):
    `ParabolicSpace.isHorizontallyC1GRectifiable_iff_isHorizontallyLGRectifiable`,
    `ParabolicSpace.horizontallyParabolicRectifiable_tfae`,
    `ParabolicSpace.isVerticallyC1GRectifiable_iff_isVerticallyLGRectifiable`,
    `ParabolicSpace.verticallyParabolicRectifiable_tfae`.
  * Section 4, Corollary 4.13 (lines 598–600):
    `ParabolicSpace.IsParabolicRectifiable.exists_horizontal_vertical_decomposition`,
    `ParabolicSpace.exists_unique_horizontal_vertical_parabolicRectifiable_decomposition`.
-/

public section

namespace Papers.arxiv_2103_16401

open Filter Function LinearMap MeasureTheory Measure Metric Module Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace ParabolicSpace

noncomputable section

section MainEquivalences
variable {n m : ℕ}

private lemma norm_parabolicDeriv_sub_le_of_planeDensity
    {V : Submodule ℝ (ParabolicSpace n)} (hV : IsHomogeneousPlane n m V)
    {K₀ : Set (ParabolicSpace n)} (hK₀V : K₀ ⊆ (V : Set (ParabolicSpace n)))
    {g : ParabolicSpace n → ParabolicSpace n} {p : ParabolicSpace n} (hpK₀ : p ∈ K₀)
    (hdens : HasParabolicDensity (m : ℝ) K₀ p
      (ENNReal.ofReal ((2 : ℝ) ^ (-(m : ℝ)) * planeBallConst V m)))
    {Λ₀ L₀ : spatialSubmodule V →L[ℝ] spatialSubmodule (orthCompl V)}
    (hderiv : HasParabolicDerivWithinAt V g K₀ Λ₀ p)
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 ≤ η)
    (happrox : ∀ q ∈ K₀, dist q p < δ →
      (g q - g p - evalParabolicDiff V L₀ (q - p)).homNorm ≤ η * (q - p).homNorm) :
    ‖L₀ - Λ₀‖ ≤ η := by
  let Δ := L₀ - Λ₀
  refine ContinuousLinearMap.opNorm_le_bound Δ hη fun v ↦ ?_
  rcases eq_or_ne v 0 with rfl | hv0
  · simp
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv0
  by_contra! hgt
  let gap : ℝ := ‖Δ v‖ - η * ‖v‖
  have hgap_pos : 0 < gap := sub_pos.2 hgt
  let θ : ℝ := min (‖v‖ / 2) (gap / (4 * (η + ‖Δ‖ + 1)))
  have hθ_pos : 0 < θ := lt_min (half_pos hv_pos) (by positivity)
  have hθ_lt_v : θ < ‖v‖ := (min_le_left _ _).trans_lt (half_lt_self hv_pos)
  let ε : ℝ := gap / (4 * (‖v‖ + θ))
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.mem_nhdsWithin_iff.1
    ((hasParabolicDerivWithinAt_iff.1 hderiv).eventually (gt_mem_nhds hε_pos))
  let u : ParabolicSpace n := inlLM n v.1
  have huV : u ∈ V := v.2
  have hu_norm : u.homNorm = ‖v‖ := by
    rw [homNorm_def, inlLM_x, inlLM_t, abs_zero, add_zero, Real.sqrt_sq (norm_nonneg _)]
    rfl
  have hshift := tendsto_measure_inter_shifted_closedBall_div_pow_of_subset_plane
    hV hK₀V hpK₀ huV hθ_pos hdens
  have hpθ_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (planeBallConst V m * θ ^ m) :=
    ENNReal.ofReal_pos.2 (mul_pos (planeBallConst_pos hV) (pow_pos hθ_pos m))
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.mem_nhdsWithin_iff.1
    (hshift.eventually (lt_mem_nhds hpθ_pos))
  let r : ℝ := min (δ₂ / 2) (min δ δ₁ / (2 * (‖v‖ + θ)))
  have hr_pos : 0 < r := lt_min (half_pos hδ₂_pos) (by positivity)
  have hr_δ₂ : r < δ₂ := (min_le_left _ _).trans_lt (half_lt_self hδ₂_pos)
  have hr_rad : r * (‖v‖ + θ) < min δ δ₁ := by
    calc r * (‖v‖ + θ)
        ≤ (min δ δ₁ / (2 * (‖v‖ + θ))) * (‖v‖ + θ) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = min δ δ₁ / 2 := by field_simp [(by positivity : 0 < ‖v‖ + θ).ne']
      _ < min δ δ₁ := half_lt_self (lt_min hδ hδ₁_pos)
  have hmeas_pos : 0 < μH[(m : ℝ)] (K₀ ∩ closedBall (p + dilate r u) (r * θ)) := by
    have hdiv_pos : 0 < μH[(m : ℝ)] (K₀ ∩ closedBall (p + dilate r u) (r * θ)) /
        ENNReal.ofReal r ^ m := hδ₂ ⟨mem_ball.2
      (by rw [Real.dist_eq, sub_zero, abs_of_pos hr_pos]; exact hr_δ₂), hr_pos⟩
    by_contra hle
    have h0 : μH[(m : ℝ)] (K₀ ∩ closedBall (p + dilate r u) (r * θ)) = 0 :=
      nonpos_iff_eq_zero.1 (not_lt.1 hle)
    rw [h0, ENNReal.zero_div] at hdiv_pos
    exact lt_irrefl 0 hdiv_pos
  obtain ⟨q, hqK₀, hqB⟩ := nonempty_of_measure_ne_zero hmeas_pos.ne'
  have hqp_hi : dist q p ≤ r * (‖v‖ + θ) := by
    have h1 : dist q (p + dilate r u) ≤ r * θ := mem_closedBall.1 hqB
    have h2 : dist (p + dilate r u) p = r * ‖v‖ := by
      rw [dist_eq, add_sub_cancel_left, homNorm_dilate hr_pos.le, hu_norm]
    linarith [dist_triangle q (p + dilate r u) p]
  have hqp_lo : r * (‖v‖ - θ) ≤ dist q p := by
    have h1 : dist (p + dilate r u) q ≤ r * θ := by rw [dist_comm]; exact mem_closedBall.1 hqB
    have h2 : dist (p + dilate r u) p = r * ‖v‖ := by
      rw [dist_eq, add_sub_cancel_left, homNorm_dilate hr_pos.le, hu_norm]
    linarith [dist_triangle (p + dilate r u) q p]
  have hqp_ne : q ≠ p := by
    intro heq; rw [heq, dist_self] at hqp_lo
    nlinarith [mul_pos hr_pos (sub_pos.2 hθ_lt_v)]
  have hqp_lt_δ : dist q p < δ := hqp_hi.trans_lt (hr_rad.trans_le (min_le_left _ _))
  have hqp_lt_δ₁ : dist q p < δ₁ := hqp_hi.trans_lt (hr_rad.trans_le (min_le_right _ _))
  have herr1 : (g q - g p - evalParabolicDiff V Λ₀ (q - p)).homNorm ≤ ε * (q - p).homNorm := by
    have hlt := hδ₁ ⟨mem_ball.2 hqp_lt_δ₁, hqK₀, hqp_ne⟩
    exact ((div_lt_iff₀ (homNorm_pos.2 (sub_ne_zero.2 hqp_ne))).1 hlt).le
  have herr2 := happrox q hqK₀ hqp_lt_δ
  have hΔ_qp : (evalParabolicDiff V Δ (q - p)).homNorm ≤ (η + ε) * (r * (‖v‖ + θ)) := by
    have hdiff_eq : evalParabolicDiff V Δ (q - p) =
        (g q - g p - evalParabolicDiff V Λ₀ (q - p)) -
        (g q - g p - evalParabolicDiff V L₀ (q - p)) := by
      dsimp [Δ]; ext <;> simp [evalParabolicDiff_x, evalParabolicDiff_t]; abel
    have hnorm_le : (q - p).homNorm ≤ r * (‖v‖ + θ) := dist_eq q p ▸ hqp_hi
    calc (evalParabolicDiff V Δ (q - p)).homNorm
        ≤ (g q - g p - evalParabolicDiff V Λ₀ (q - p)).homNorm +
            (g q - g p - evalParabolicDiff V L₀ (q - p)).homNorm := by
          rw [hdiff_eq, sub_eq_add_neg]
          exact (homNorm_add_le _ _).trans_eq (by rw [homNorm_neg])
      _ ≤ (η + ε) * (q - p).homNorm := by linarith
      _ ≤ (η + ε) * (r * (‖v‖ + θ)) := mul_le_mul_of_nonneg_left hnorm_le (by positivity)
  have hΔ_dil : (evalParabolicDiff V Δ (dilate r u)).homNorm = r * ‖Δ v‖ := by
    rw [evalParabolicDiff_dilate, homNorm_dilate hr_pos.le, homNorm_def, evalParabolicDiff_t,
      abs_zero, add_zero, Real.sqrt_sq (norm_nonneg _), evalParabolicDiff_x]
    have horth : (spatialSubmodule V).orthogonalProjectionOnto u.x = v :=
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self v
    rw [horth]; rfl
  have hΔ_rem : (evalParabolicDiff V Δ ((p + dilate r u) - q)).homNorm ≤ ‖Δ‖ * (r * θ) := by
    refine (homNorm_evalParabolicDiff_le V Δ _).trans
      (mul_le_mul_of_nonneg_left ?_ (norm_nonneg Δ))
    rw [← dist_eq, dist_comm]
    exact mem_closedBall.1 hqB
  have htri_u : r * ‖Δ v‖ ≤ (η + ε) * (r * (‖v‖ + θ)) + ‖Δ‖ * (r * θ) := by
    have heq_u : dilate r u = (q - p) + ((p + dilate r u) - q) := by abel
    calc r * ‖Δ v‖
        = (evalParabolicDiff V Δ (dilate r u)).homNorm := hΔ_dil.symm
      _ ≤ (evalParabolicDiff V Δ (q - p)).homNorm +
            (evalParabolicDiff V Δ ((p + dilate r u) - q)).homNorm := by
          conv_lhs => rw [heq_u, map_add]
          exact homNorm_add_le _ _
      _ ≤ (η + ε) * (r * (‖v‖ + θ)) + ‖Δ‖ * (r * θ) := add_le_add hΔ_qp hΔ_rem
  have hdiv_r : ‖Δ v‖ ≤ (η + ε) * (‖v‖ + θ) + ‖Δ‖ * θ := by
    have hrhs : (η + ε) * (r * (‖v‖ + θ)) + ‖Δ‖ * (r * θ) =
        r * ((η + ε) * (‖v‖ + θ) + ‖Δ‖ * θ) := by ring
    rw [hrhs] at htri_u
    exact le_of_mul_le_mul_left htri_u hr_pos
  have hε_prod : ε * (‖v‖ + θ) = gap / 4 := by
    dsimp [ε]; field_simp [(by positivity : 0 < ‖v‖ + θ).ne']
  have hθ_prod : (η + ‖Δ‖) * θ ≤ gap / 4 := by
    have hθ_le : θ ≤ gap / (4 * (η + ‖Δ‖ + 1)) := min_le_right _ _
    calc (η + ‖Δ‖) * θ
        ≤ (η + ‖Δ‖ + 1) * (gap / (4 * (η + ‖Δ‖ + 1))) :=
          mul_le_mul (by linarith) hθ_le hθ_pos.le (by positivity)
      _ = gap / 4 := by field_simp [(by positivity : 0 < η + ‖Δ‖ + 1).ne']
  have hexp : (η + ε) * (‖v‖ + θ) + ‖Δ‖ * θ =
      η * ‖v‖ + ε * (‖v‖ + θ) + (η + ‖Δ‖) * θ := by ring
  have hgap_def : ‖Δ v‖ - η * ‖v‖ = gap := rfl
  linarith

private lemma exists_c1Graph_cover_of_compact_parabolicLipschitzGraphFun
    {V : Submodule ℝ (ParabolicSpace n)} (hV : IsHomogeneousPlane n m V) {L : ℝ}
    {K₀ : Set (ParabolicSpace n)} (hK₀_comp : IsCompact K₀)
    {g : ParabolicSpace n → ParabolicSpace n} (hg : IsParabolicLipschitzGraphFun V L K₀ g)
    (hdiff : ∀ᵐ p ∂μH[(m : ℝ)], p ∈ K₀ → ParabolicDifferentiableWithinAt V g K₀ p) :
    ∃ K : ℕ → Set (ParabolicSpace n),
      (∀ r, K r ⊆ K₀ ∧ IsParabolicC1GraphFun V (K r) g) ∧
      μH[(m : ℝ)] (parabolicGraph K₀ g \ ⋃ r, parabolicGraph (K r) g) = 0 := by
  classical
  obtain ⟨hK₀V, hgO, hgLip⟩ := isParabolicLipschitzGraphFun_iff.1 hg
  have hK₀_fin : μH[(m : ℝ)] K₀ ≠ ⊤ := by
    obtain ⟨R₀, hR₀⟩ := hK₀_comp.isBounded.subset_closedBall (0 : ParabolicSpace n)
    let R : ℝ := max R₀ 1
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
    have hsub : K₀ ⊆ (V : Set _) ∩ closedBall 0 R :=
      fun p hp ↦ ⟨hK₀V hp, closedBall_subset_closedBall (le_max_left R₀ 1) (hR₀ hp)⟩
    refine ((measure_mono hsub).trans_lt ?_).ne
    rw [hausdorffMeasure_inter_closedBall_eq hV V.zero_mem hR_pos]
    exact ENNReal.ofReal_lt_top
  let cV : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ (-(m : ℝ)) * planeBallConst V m)
  let D : Set (ParabolicSpace n) :=
    {p ∈ K₀ | HasParabolicDensity (m : ℝ) K₀ p cV ∧ ParabolicDifferentiableWithinAt V g K₀ p}
  have hD_sub : D ⊆ K₀ := fun _ hp ↦ hp.1
  have hKD_null : μH[(m : ℝ)] (K₀ \ D) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [ae_hasParabolicDensity_of_subset_plane hV hK₀V, hdiff] with p hp1 hp2 ⟨hpK, hn⟩
    exact hn ⟨hpK, hp1 hpK, hp2 hpK⟩
  have hD_meas : NullMeasurableSet D μH[(m : ℝ)] :=
    hK₀_comp.isClosed.measurableSet.nullMeasurableSet.congr
      (ae_eq_set.2 ⟨hKD_null, by rw [sdiff_eq_empty.2 hD_sub, measure_empty]⟩)
  let Λ : ParabolicSpace n → (spatialSubmodule V →L[ℝ] spatialSubmodule (orthCompl V)) :=
    fun p ↦ if hp : p ∈ D then (parabolicDifferentiableWithinAt_iff.1 hp.2.2).choose else 0
  have hΛ_deriv : ∀ p ∈ D, HasParabolicDerivWithinAt V g K₀ (Λ p) p := fun p hp ↦ by
    simp only [Λ, hp, ↓reduceDIte]
    exact (parabolicDifferentiableWithinAt_iff.1 hp.2.2).choose_spec
  obtain ⟨Λseq, hΛ_dense⟩ := TopologicalSpace.exists_dense_seq
    (spatialSubmodule V →L[ℝ] spatialSubmodule (orthCompl V))
  obtain ⟨idxPair, hidx_range⟩ :=
    (Set.countable_univ : (univ : Set (ℕ × ℕ)).Countable).exists_eq_range ⟨(0, 0), mem_univ _⟩
  let S (M k i : ℕ) : Set (ParabolicSpace n) :=
    {p ∈ K₀ | ∀ q ∈ K₀, dist q p < 1 / ((i : ℝ) + 1) →
      (g q - g p - evalParabolicDiff V (Λseq k) (q - p)).homNorm ≤
        (1 / ((M : ℝ) + 1)) * (q - p).homNorm}
  have hS_cl : ∀ M k i, IsClosed (S M k i) := fun M k i ↦ by
    have hg_cont : ContinuousOn g K₀ := Metric.continuousOn_iff.2 fun p hp ε hε ↦ by
      let Mlip : ℝ := max L 0 + 1
      have hMlip : 0 < Mlip := by dsimp [Mlip]; positivity
      refine ⟨ε / Mlip, div_pos hε hMlip, fun q hq hqp ↦ ?_⟩
      calc dist (g q) (g p)
          ≤ L * dist q p := hgLip q hq p hp
        _ ≤ Mlip * dist q p :=
          mul_le_mul_of_nonneg_right (by dsimp [Mlip]; linarith [le_max_left L 0]) dist_nonneg
        _ < Mlip * (ε / Mlip) := mul_lt_mul_of_pos_left hqp hMlip
        _ = ε := mul_div_cancel₀ ε hMlip.ne'
    have heq : S M k i = K₀ ∩ ⋂ q ∈ K₀,
        ({p : ParabolicSpace n | 1 / ((i : ℝ) + 1) ≤ dist q p} ∪
          {p ∈ K₀ | (g q - g p - evalParabolicDiff V (Λseq k) (q - p)).homNorm ≤
            (1 / ((M : ℝ) + 1)) * (q - p).homNorm}) := by
      ext p; simp only [S, mem_inter_iff, mem_iInter, mem_union, mem_ofPred_eq]
      refine ⟨fun ⟨hpK, hp⟩ ↦ ⟨hpK, fun q hqK ↦ ?_⟩,
        fun ⟨hpK, hp⟩ ↦ ⟨hpK, fun q hqK hlt ↦ ((hp q hqK).resolve_left hlt.not_ge).2⟩⟩
      by_cases hlt : dist q p < 1 / ((i : ℝ) + 1)
      · exact Or.inr ⟨hpK, hp q hqK hlt⟩
      · exact Or.inl (not_lt.1 hlt)
    rw [heq]
    refine hK₀_comp.isClosed.inter (isClosed_biInter fun q _ ↦ IsClosed.union ?_ ?_)
    · exact isClosed_le continuous_const (continuous_const.dist continuous_id)
    · have hcont_eval : Continuous
          (fun p : ParabolicSpace n ↦ evalParabolicDiff V (Λseq k) (q - p)) := by
        have hx : Continuous (fun p : ParabolicSpace n ↦
            ((Λseq k) ((spatialSubmodule V).orthogonalProjectionOnto (q - p).x)).1) :=
          continuous_subtype_val.comp ((Λseq k).continuous.comp
            ((spatialSubmodule V).orthogonalProjectionOnto.continuous.comp
              (continuous_x.comp (continuous_const.sub continuous_id))))
        exact (continuous_ofProd.comp (hx.prodMk (continuous_const (y := (0 : ℝ))))).congr
          fun p ↦ by ext <;> simp [evalParabolicDiff_x, evalParabolicDiff_t]
      have hcont1 : ContinuousOn (fun p ↦
          (g q - g p - evalParabolicDiff V (Λseq k) (q - p)).homNorm) K₀ :=
        continuous_homNorm.comp_continuousOn
          ((continuousOn_const.sub hg_cont).sub hcont_eval.continuousOn)
      have hcont2 : ContinuousOn (fun p : ParabolicSpace n ↦
          (1 / ((M : ℝ) + 1)) * (q - p).homNorm) K₀ :=
        continuousOn_const.mul
          (continuous_homNorm.comp_continuousOn (continuousOn_const.sub continuousOn_id))
      obtain ⟨F, hF_cl, hF_eq⟩ := continuousOn_iff_isClosed.1 (hcont1.sub hcont2)
        (Iic 0) isClosed_Iic
      have hset_eq : {p ∈ K₀ | (g q - g p - evalParabolicDiff V (Λseq k) (q - p)).homNorm ≤
          (1 / ((M : ℝ) + 1)) * (q - p).homNorm} = F ∩ K₀ := by
        rw [← hF_eq]
        ext p
        simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, Pi.sub_apply, mem_Iic, sub_nonpos,
          and_comm]
      rw [hset_eq]
      exact hF_cl.inter hK₀_comp.isClosed
  let T (M j : ℕ) : Set (ParabolicSpace n) := S M (idxPair j).1 (idxPair j).2
  have hT_cl : ∀ M j, IsClosed (T M j) := fun M j ↦ hS_cl M _ _
  have hD_sub_T : ∀ M, D ⊆ ⋃ j : ℕ, T M j := fun M p hpD ↦ by
    have hM2 : (0 : ℝ) < 1 / (2 * ((M : ℝ) + 1)) := by positivity
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.1
      ((hasParabolicDerivWithinAt_iff.1 (hΛ_deriv p hpD)).eventually (gt_mem_nhds hM2))
    obtain ⟨i, hi⟩ := exists_nat_one_div_lt hδ_pos
    obtain ⟨k, hk⟩ := Metric.mem_closure_range_iff.1 (hΛ_dense (Λ p))
      (1 / (2 * ((M : ℝ) + 1))) hM2
    have hmem_range : (k, i) ∈ Set.range idxPair := by rw [← hidx_range]; exact mem_univ _
    obtain ⟨j, hj⟩ := hmem_range
    refine mem_iUnion.2 ⟨j, ?_⟩
    dsimp [T]; rw [hj]
    refine ⟨hpD.1, fun q hqK hqp_lt ↦ ?_⟩
    by_cases hqp : q = p
    · subst hqp; simp
    · have hpos : 0 < (q - p).homNorm := homNorm_pos.2 (sub_ne_zero.2 hqp)
      have h1 : (g q - g p - evalParabolicDiff V (Λ p) (q - p)).homNorm ≤
          (1 / (2 * ((M : ℝ) + 1))) * (q - p).homNorm :=
        ((div_lt_iff₀ hpos).1 (hδ ⟨mem_ball.2 (hqp_lt.trans hi), hqK, hqp⟩)).le
      have h2 : (evalParabolicDiff V (Λ p) (q - p) -
          evalParabolicDiff V (Λseq k) (q - p)).homNorm ≤
          (1 / (2 * ((M : ℝ) + 1))) * (q - p).homNorm := by
        refine (homNorm_evalParabolicDiff_sub_le V (Λ p) (Λseq k) (q - p)).trans ?_
        rw [← dist_eq_norm]
        exact mul_le_mul_of_nonneg_right hk.le hpos.le
      have hsum : g q - g p - evalParabolicDiff V (Λseq k) (q - p) =
          (g q - g p - evalParabolicDiff V (Λ p) (q - p)) +
          (evalParabolicDiff V (Λ p) (q - p) - evalParabolicDiff V (Λseq k) (q - p)) := by abel
      have hhalf : 1 / (2 * ((M : ℝ) + 1)) + 1 / (2 * ((M : ℝ) + 1)) =
          1 / ((M : ℝ) + 1) := by field_simp; ring
      rw [hsum]
      exact (homNorm_add_le _ _).trans (by nlinarith)
  let N_bad : Set (ParabolicSpace n) := toMeasurable μH[(m : ℝ)] (K₀ \ D)
  have hN_bad_null : μH[(m : ℝ)] N_bad = 0 := by
    dsimp [N_bad]; rw [measure_toMeasurable, hKD_null]
  let D₀ : Set (ParabolicSpace n) := (K₀ \ N_bad) ∩ ⋂ M : ℕ, ⋃ j : ℕ, T M j
  have hD₀_meas : MeasurableSet D₀ :=
    (hK₀_comp.isClosed.measurableSet.diff (measurableSet_toMeasurable _ _)).inter
      (MeasurableSet.iInter fun M ↦ MeasurableSet.iUnion fun j ↦ (hT_cl M j).measurableSet)
  have hD₀_sub_D : D₀ ⊆ D := fun p ⟨⟨hpK, hpN⟩, _⟩ ↦ by
    by_contra hpD
    exact hpN (subset_toMeasurable _ _ ⟨hpK, hpD⟩)
  have hKD₀_null : μH[(m : ℝ)] (K₀ \ D₀) = 0 := by
    have hsub : K₀ \ D₀ ⊆ N_bad ∪ (K₀ \ D) := fun p ⟨hpK, hpD₀⟩ ↦ by
      by_cases hpN : p ∈ N_bad
      · exact Or.inl hpN
      · right
        refine ⟨hpK, fun hpD ↦ hpD₀ ⟨⟨hpK, hpN⟩, mem_iInter.2 fun M ↦ hD_sub_T M hpD⟩⟩
    exact measure_mono_null hsub (measure_union_null hN_bad_null hKD_null)
  have hD₀_fin : μH[(m : ℝ)] D₀ ≠ ⊤ :=
    ne_top_of_le_ne_top hK₀_fin (measure_mono (hD₀_sub_D.trans hD_sub))
  have hstep_ε : ∀ r : ℕ, ∃ Kr : Set (ParabolicSpace n),
      IsCompact Kr ∧ Kr ⊆ D₀ ∧ IsParabolicC1GraphFun V Kr g ∧
      μH[(m : ℝ)] (D₀ \ Kr) ≤ ENNReal.ofReal (1 / ((r : ℝ) + 1)) := fun r ↦ by
    let εr : ℝ := 1 / ((r : ℝ) + 1)
    have hεr_pos : 0 < εr := by positivity
    let P (M j : ℕ) : Set (ParabolicSpace n) :=
      (D₀ ∩ T M j) \ ⋃ l < j, T M l
    have hP_meas : ∀ M j, MeasurableSet (P M j) := fun M j ↦
      (hD₀_meas.inter (hT_cl M j).measurableSet).diff
        (MeasurableSet.biUnion (Set.to_countable _) fun l _ ↦ (hT_cl M l).measurableSet)
    have hP_disj : ∀ M, Pairwise (Disjoint on P M) := fun M j₁ j₂ hne ↦ by
      rw [Function.onFun, disjoint_left]
      intro p hp1 hp2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hp2.2 (mem_iUnion₂.2 ⟨j₁, hlt, hp1.1.2⟩)
      · exact hp1.2 (mem_iUnion₂.2 ⟨j₂, hgt, hp2.1.2⟩)
    have hM_approx : ∀ M : ℕ, ∃ (NM : ℕ) (CM : ℕ → Set (ParabolicSpace n)),
        (∀ j < NM, IsCompact (CM j) ∧ CM j ⊆ P M j) ∧
        μH[(m : ℝ)] (D₀ \ ⋃ j < NM, CM j) ≤
          ENNReal.ofReal (εr / (2 : ℝ) ^ (M + 2)) := fun M ↦ by
      let δM : ℝ := εr / (2 : ℝ) ^ (M + 2)
      have hδM_pos : 0 < δM := by dsimp [δM]; positivity
      let U_partial (N : ℕ) : Set (ParabolicSpace n) := D₀ ∩ ⋃ j < N, T M j
      have hmono : Monotone U_partial := fun N₁ N₂ hle p ⟨hpD₀, hpU⟩ ↦ by
        obtain ⟨j, hj, hpT⟩ := mem_iUnion₂.1 hpU
        exact ⟨hpD₀, mem_iUnion₂.2 ⟨j, hj.trans_le hle, hpT⟩⟩
      have hiUnion_eq : (⋃ N : ℕ, U_partial N) = D₀ := by
        ext p; simp only [U_partial, mem_iUnion, mem_inter_iff]
        refine ⟨fun ⟨_, hpD₀, _⟩ ↦ hpD₀, fun hpD₀ ↦ ?_⟩
        obtain ⟨j, hpT⟩ := mem_iUnion.1 (mem_iInter.1 hpD₀.2 M)
        exact ⟨j + 1, hpD₀, j, Nat.lt_succ_self j, hpT⟩
      have htend := MeasureTheory.tendsto_measure_iUnion_atTop (μ := μH[(m : ℝ)]) hmono
      rw [hiUnion_eq] at htend
      have hex_NM : ∃ NM : ℕ, μH[(m : ℝ)] (D₀ \ U_partial NM) < ENNReal.ofReal (δM / 2) := by
        rcases eq_or_ne (μH[(m : ℝ)] D₀) 0 with h0 | hpos_D₀
        · exact ⟨1, (measure_mono sdiff_subset).trans_lt
            (h0.trans_lt (ENNReal.ofReal_pos.2 (half_pos hδM_pos)))⟩
        · have hlt_D₀ : μH[(m : ℝ)] D₀ - ENNReal.ofReal (δM / 2) < μH[(m : ℝ)] D₀ :=
            ENNReal.sub_lt_self hD₀_fin hpos_D₀ (ENNReal.ofReal_pos.2 (half_pos hδM_pos)).ne'
          obtain ⟨NM, hNM⟩ := ((htend.eventually (lt_mem_nhds hlt_D₀))).exists
          refine ⟨NM + 1, ?_⟩
          have hNM' : μH[(m : ℝ)] D₀ - ENNReal.ofReal (δM / 2) <
              μH[(m : ℝ)] (U_partial (NM + 1)) :=
            hNM.trans_le (measure_mono (hmono (Nat.le_succ NM)))
          have hsdiff_eq : D₀ \ U_partial (NM + 1) = D₀ \ ⋃ j < NM + 1, T M j := by
            ext p; simp [U_partial]
          have hpart : μH[(m : ℝ)] (U_partial (NM + 1)) + μH[(m : ℝ)] (D₀ \ U_partial (NM + 1)) =
              μH[(m : ℝ)] D₀ := by
            rw [hsdiff_eq]
            exact measure_inter_add_sdiff D₀
              (MeasurableSet.biUnion (Set.to_countable {j : ℕ | j < NM + 1})
                fun j _ ↦ (hT_cl M j).measurableSet)
          by_contra! hge
          have hadd_le : μH[(m : ℝ)] D₀ <
              μH[(m : ℝ)] (U_partial (NM + 1)) + μH[(m : ℝ)] (D₀ \ U_partial (NM + 1)) := by
            calc μH[(m : ℝ)] D₀
                ≤ (μH[(m : ℝ)] D₀ - ENNReal.ofReal (δM / 2)) + ENNReal.ofReal (δM / 2) :=
                  le_tsub_add
              _ < μH[(m : ℝ)] (U_partial (NM + 1)) + ENNReal.ofReal (δM / 2) :=
                  ENNReal.add_lt_add_right ENNReal.ofReal_ne_top hNM'
              _ ≤ _ := add_le_add le_rfl hge
          exact hadd_le.ne hpart.symm
      obtain ⟨NM, hNM_lt⟩ := hex_NM
      have hP_comp : ∀ j : ℕ, ∃ Cj : Set (ParabolicSpace n),
          Cj ⊆ P M j ∧ IsCompact Cj ∧
          μH[(m : ℝ)] (P M j \ Cj) < ENNReal.ofReal (δM / (2 * ((NM : ℝ) + 1))) := fun j ↦
        (hP_meas M j).exists_isCompact_sdiff_lt
          (ne_top_of_le_ne_top hD₀_fin (measure_mono (sdiff_subset.trans inter_subset_left)))
          (ENNReal.ofReal_pos.2 (by positivity)).ne'
      choose CM hCM_sub hCM_comp hCM_lt using hP_comp
      refine ⟨NM, CM, fun j _ ↦ ⟨hCM_comp j, hCM_sub j⟩, ?_⟩
      have hU_sub_P : U_partial NM ⊆ ⋃ j < NM, P M j := fun p ⟨hpD₀, hpU⟩ ↦ by
        have hex_j : ∃ j, j < NM ∧ p ∈ T M j := by simpa using hpU
        obtain ⟨j₀, hj₀_eq⟩ : ∃ j₀, j₀ = Nat.find hex_j := ⟨_, rfl⟩
        have hj₀_spec : j₀ < NM ∧ p ∈ T M j₀ := hj₀_eq ▸ Nat.find_spec hex_j
        refine mem_iUnion₂.2 ⟨j₀, hj₀_spec.1, ⟨hpD₀, hj₀_spec.2⟩, ?_⟩
        intro hp_lt
        obtain ⟨l, hl_lt, hpTl⟩ := mem_iUnion₂.1 hp_lt
        exact Nat.find_min hex_j (hj₀_eq ▸ hl_lt) ⟨hl_lt.trans hj₀_spec.1, hpTl⟩
      have hsdiff_sub : D₀ \ (⋃ j < NM, CM j) ⊆
          (D₀ \ U_partial NM) ∪ ⋃ j ∈ Finset.range NM, (P M j \ CM j) :=
        fun p ⟨hpD₀, hpC⟩ ↦ by
          by_cases hpU : p ∈ U_partial NM
          · obtain ⟨j, hj, hpP⟩ := mem_iUnion₂.1 (hU_sub_P hpU)
            exact Or.inr (mem_iUnion₂.2 ⟨j, Finset.mem_range.2 hj, hpP,
              fun hpCj ↦ hpC (mem_iUnion₂.2 ⟨j, hj, hpCj⟩)⟩)
          · exact Or.inl ⟨hpD₀, hpU⟩
      calc μH[(m : ℝ)] (D₀ \ ⋃ j < NM, CM j)
          ≤ μH[(m : ℝ)] (D₀ \ U_partial NM) +
              μH[(m : ℝ)] (⋃ j ∈ Finset.range NM, (P M j \ CM j)) :=
            (measure_mono hsdiff_sub).trans (measure_union_le _ _)
        _ ≤ ENNReal.ofReal (δM / 2) +
              ∑ j ∈ Finset.range NM, μH[(m : ℝ)] (P M j \ CM j) :=
            add_le_add hNM_lt.le (measure_biUnion_finset_le _ _)
        _ ≤ ENNReal.ofReal (δM / 2) +
              ∑ _j ∈ Finset.range NM, ENNReal.ofReal (δM / (2 * ((NM : ℝ) + 1))) :=
            add_le_add le_rfl (Finset.sum_le_sum fun j _ ↦ (hCM_lt j).le)
        _ ≤ ENNReal.ofReal δM := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
              show (NM : ℝ≥0∞) = ENNReal.ofReal (NM : ℝ) from
                (ENNReal.ofReal_natCast NM).symm,
              ← ENNReal.ofReal_mul (Nat.cast_nonneg NM),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            have hle1 : (NM : ℝ) * (δM / (2 * ((NM : ℝ) + 1))) ≤ δM / 2 := by
              calc (NM : ℝ) * (δM / (2 * ((NM : ℝ) + 1)))
                  ≤ ((NM : ℝ) + 1) * (δM / (2 * ((NM : ℝ) + 1))) :=
                    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
                _ = δM / 2 := by field_simp [(by positivity : (0 : ℝ) < (NM : ℝ) + 1).ne']
            linarith
    choose NM CM hCM hCM_sdiff using hM_approx
    obtain ⟨K_base, hKb_sub, hKb_comp, hKb_lt⟩ :=
      hD₀_meas.exists_isCompact_sdiff_lt hD₀_fin
        (ENNReal.ofReal_pos.2 (half_pos hεr_pos)).ne'
    let Kr : Set (ParabolicSpace n) := K_base ∩ ⋂ M : ℕ, ⋃ j < NM M, CM M j
    have hKr_cl : IsClosed (⋂ M : ℕ, ⋃ j < NM M, CM M j) :=
      isClosed_iInter fun M ↦ by
        rw [show (⋃ j < NM M, CM M j) = ⋃ j ∈ (Finset.range (NM M) : Set ℕ), CM M j by simp]
        exact (Finset.range (NM M)).finite_toSet.isClosed_biUnion fun j hj ↦
          (hCM M j (Finset.mem_range.1 hj)).1.isClosed
    have hKr_comp : IsCompact Kr := hKb_comp.inter_right hKr_cl
    have hKr_sub_D₀ : Kr ⊆ D₀ := inter_subset_left.trans hKb_sub
    have hsdiff_Kr : μH[(m : ℝ)] (D₀ \ Kr) ≤ ENNReal.ofReal εr := by
      have hsub : D₀ \ Kr ⊆ (D₀ \ K_base) ∪ ⋃ M : ℕ, (D₀ \ ⋃ j < NM M, CM M j) :=
        fun p ⟨hpD₀, hpKr⟩ ↦ by
          by_cases hpKb : p ∈ K_base
          · right
            have hnot : ¬ ∀ M, p ∈ ⋃ j < NM M, CM M j := fun hall ↦ hpKr ⟨hpKb, mem_iInter.2 hall⟩
            push Not at hnot
            obtain ⟨M, hM⟩ := hnot
            exact mem_iUnion.2 ⟨M, hpD₀, hM⟩
          · exact Or.inl ⟨hpD₀, hpKb⟩
      calc μH[(m : ℝ)] (D₀ \ Kr)
          ≤ μH[(m : ℝ)] (D₀ \ K_base) +
              ∑' M : ℕ, μH[(m : ℝ)] (D₀ \ ⋃ j < NM M, CM M j) :=
            (measure_mono hsub).trans ((measure_union_le _ _).trans
              (add_le_add le_rfl (measure_iUnion_le _)))
        _ ≤ ENNReal.ofReal (εr / 2) +
              ∑' M : ℕ, ENNReal.ofReal (εr / (2 : ℝ) ^ (M + 2)) :=
            add_le_add hKb_lt.le (tsum_le_tsum hCM_sdiff)
        _ = ENNReal.ofReal εr := by
            have hgeom_real : HasSum (fun M : ℕ ↦ (εr / 4) * (1 / 2 : ℝ) ^ M) (εr / 2) := by
              have h1 := (hasSum_geometric_of_lt_one (by positivity : (0 : ℝ) ≤ 1 / 2)
                (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (εr / 4)
              rwa [show (εr / 4) * (1 - (1 / 2 : ℝ))⁻¹ = εr / 2 by ring] at h1
            have hgeom : ∑' M : ℕ, ENNReal.ofReal (εr / (2 : ℝ) ^ (M + 2)) =
                ENNReal.ofReal (εr / 2) := by
              have hterm : ∀ M : ℕ, εr / (2 : ℝ) ^ (M + 2) = (εr / 4) * (1 / 2 : ℝ) ^ M :=
                fun M ↦ by rw [pow_add, one_div, inv_pow]; ring
              simp_rw [hterm]
              rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hgeom_real.summable,
                hgeom_real.tsum_eq]
            rw [hgeom, ← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1; ring
    have hC1_Kr : IsParabolicC1GraphFun V Kr g := by
      have hKr_sub_K₀ : Kr ⊆ K₀ := hKr_sub_D₀.trans (hD₀_sub_D.trans hD_sub)
      refine isParabolicC1GraphFun_iff.2 ⟨hKr_sub_K₀.trans hK₀V,
        fun p hp ↦ hgO p (hKr_sub_K₀ hp), Λ, ?_, fun p hp ↦ ?_⟩
      · let f (M : ℕ) (p : ParabolicSpace n) :
            spatialSubmodule V →L[ℝ] spatialSubmodule (orthCompl V) :=
          if hex : ∃ j < NM M, p ∈ CM M j then Λseq (idxPair hex.choose).1 else 0
        have hf_eq : ∀ M j, j < NM M → ∀ p ∈ CM M j, f M p = Λseq (idxPair j).1 :=
          fun M j hj p hpC ↦ by
            have hex : ∃ l < NM M, p ∈ CM M l := ⟨j, hj, hpC⟩
            simp only [f, hex, ↓reduceDIte]
            have h_eq : hex.choose = j := by
              by_contra hne
              exact Disjoint.le_bot (hP_disj M hne)
                ⟨(hCM M hex.choose hex.choose_spec.1).2 hex.choose_spec.2,
                 (hCM M j hj).2 hpC⟩
            rw [h_eq]
        have hf_cont : ∀ M : ℕ, ContinuousOn (f M) Kr := fun M ↦ by
          rw [Metric.continuousOn_iff]
          intro p hpKr _ hε
          obtain ⟨j₀, hj₀, hpC₀⟩ := mem_iUnion₂.1 (mem_iInter.1 hpKr.2 M)
          let F_other : Set (ParabolicSpace n) :=
            ⋃ j ∈ (((Finset.range (NM M)).erase j₀ : Finset ℕ) : Set ℕ), CM M j
          have hF_cl : IsClosed F_other :=
            ((Finset.range (NM M)).erase j₀).finite_toSet.isClosed_biUnion fun j hj ↦
              (hCM M j (Finset.mem_range.1 (Finset.mem_of_mem_erase hj))).1.isClosed
          have hp_not_F : p ∉ F_other := by
            intro hpF
            obtain ⟨j, hj_er, hpCj⟩ := mem_iUnion₂.1 hpF
            exact Disjoint.le_bot (hP_disj M (Finset.ne_of_mem_erase hj_er))
              ⟨(hCM M j (Finset.mem_range.1 (Finset.mem_of_mem_erase hj_er))).2 hpCj,
               (hCM M j₀ hj₀).2 hpC₀⟩
          obtain ⟨δ, hδ_pos, hδF⟩ := Metric.isOpen_iff.1 hF_cl.isOpen_compl p hp_not_F
          refine ⟨δ, hδ_pos, fun q hqKr hqp ↦ ?_⟩
          obtain ⟨j₁, hj₁, hqC₁⟩ := mem_iUnion₂.1 (mem_iInter.1 hqKr.2 M)
          have hj₁_eq : j₁ = j₀ := by
            by_contra hne
            exact hδF (mem_ball.2 hqp)
              (mem_iUnion₂.2 ⟨j₁, Finset.mem_erase.2 ⟨hne, Finset.mem_range.2 hj₁⟩, hqC₁⟩)
          subst hj₁_eq
          rw [hf_eq M j₁ hj₁ q hqC₁, hf_eq M j₁ hj₁ p hpC₀, dist_self]
          exact hε
        have hf_approx : ∀ M : ℕ, ∀ p ∈ Kr, dist (f M p) (Λ p) ≤ 1 / ((M : ℝ) + 1) :=
          fun M p hpKr ↦ by
            have hpD : p ∈ D := hD₀_sub_D (hKr_sub_D₀ hpKr)
            obtain ⟨j, hj, hpC⟩ := mem_iUnion₂.1 (mem_iInter.1 hpKr.2 M)
            rw [hf_eq M j hj p hpC, dist_eq_norm]
            have hpT : p ∈ T M j := ((hCM M j hj).2 hpC).1.2
            exact norm_parabolicDeriv_sub_le_of_planeDensity hV hK₀V hpD.1 hpD.2.1
              (hΛ_deriv p hpD) (by positivity) (by positivity) hpT.2
        rw [Metric.continuousOn_iff]
        intro p hpKr ε hε
        obtain ⟨M, hM⟩ := exists_nat_one_div_lt (by positivity : 0 < ε / 3)
        obtain ⟨δ, hδ_pos, hδ⟩ :=
          Metric.continuousOn_iff.1 (hf_cont M) p hpKr (ε / 3) (by positivity)
        refine ⟨δ, hδ_pos, fun q hqKr hqp ↦ ?_⟩
        have h1 := hf_approx M q hqKr
        have h2 := hδ q hqKr hqp
        have h3 := hf_approx M p hpKr
        rw [dist_comm] at h1
        linarith [dist_triangle4 (Λ q) (f M q) (f M p) (Λ p)]
      · have hpD : p ∈ D := hD₀_sub_D (hKr_sub_D₀ hp)
        exact hasParabolicDerivWithinAt_iff.2 ((hasParabolicDerivWithinAt_iff.1
          (hΛ_deriv p hpD)).mono_left (nhdsWithin_mono p (sdiff_le_sdiff hKr_sub_K₀ Subset.rfl)))
    exact ⟨Kr, hKr_comp, hKr_sub_D₀, hC1_Kr, hsdiff_Kr⟩
  choose K hK_comp hK_sub hK_C1 hK_sdiff using hstep_ε
  refine ⟨K, fun r ↦ ⟨(hK_sub r).trans (hD₀_sub_D.trans hD_sub), hK_C1 r⟩, ?_⟩
  have hD₀_sdiff_null : μH[(m : ℝ)] (D₀ \ ⋃ r, K r) = 0 := by
    refine le_antisymm ?_ zero_le
    have hlim0 : Tendsto (fun r : ℕ ↦ ENNReal.ofReal (1 / ((r : ℝ) + 1))) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
    exact le_of_tendsto_of_tendsto' tendsto_const_nhds hlim0 fun r ↦
      (measure_mono (sdiff_le_sdiff Subset.rfl (subset_iUnion K r))).trans (hK_sdiff r)
  have hK₀_sdiff_null : μH[(m : ℝ)] (K₀ \ ⋃ r, K r) = 0 := by
    have hsub : K₀ \ ⋃ r, K r ⊆ (K₀ \ D₀) ∪ (D₀ \ ⋃ r, K r) := fun p ⟨hpK₀, hpU⟩ ↦ by
      by_cases hpD₀ : p ∈ D₀
      · exact Or.inr ⟨hpD₀, hpU⟩
      · exact Or.inl ⟨hpK₀, hpD₀⟩
    exact measure_mono_null hsub (measure_union_null hKD₀_null hD₀_sdiff_null)
  have hG_sub : parabolicGraph K₀ g \ ⋃ r, parabolicGraph (K r) g ⊆
      parabolicGraph (K₀ \ ⋃ r, K r) g := by
    rintro q ⟨hqK₀, hqU⟩
    obtain ⟨p, hpK₀, hpq⟩ := mem_parabolicGraph.1 hqK₀
    refine mem_parabolicGraph.2 ⟨p, ⟨hpK₀, fun hpU ↦ hqU ?_⟩, hpq⟩
    obtain ⟨r, hpKr⟩ := mem_iUnion.1 hpU
    exact mem_iUnion.2 ⟨r, mem_parabolicGraph.2 ⟨p, hpKr, hpq⟩⟩
  have hle := (measure_mono hG_sub).trans
    (hausdorffMeasure_parabolicGraph_le (B := K₀ \ ⋃ r, K r) hV hg sdiff_subset)
  rw [hK₀_sdiff_null, mul_zero] at hle
  exact nonpos_iff_eq_zero.1 hle

private lemma exists_pred_c1Graph_cover_of_pred_lg_cover
    {P : Submodule ℝ (ParabolicSpace n) → Prop}
    (hP_hom : ∀ {V}, P V → IsHomogeneousPlane n m V)
    {E : Set (ParabolicSpace n)}
    (hcov : ∀ k : ℕ, ∃ S : Set (Set (ParabolicSpace n)), S.Countable ∧
      (∀ G ∈ S, ∃ V : Submodule ℝ (ParabolicSpace n), P V ∧
        IsLipschitzGraphOver n m (1 / ((k : ℝ) + 1)) V G) ∧
      μH[(m : ℝ)] (E \ ⋃₀ S) = 0) :
    ∃ S_c1 : Set (Set (ParabolicSpace n)), S_c1.Countable ∧
      (∀ G ∈ S_c1, ∃ (V : Submodule ℝ (ParabolicSpace n)) (A : Set (ParabolicSpace n))
        (g : ParabolicSpace n → ParabolicSpace n),
        P V ∧ IsParabolicC1GraphFun V A g ∧ G = parabolicGraph A g) ∧
      μH[(m : ℝ)] (E \ ⋃₀ S_c1) = 0 := by
  choose Sk hSk_cnt hSk_G hSk_cov using hcov
  have hSk_sub_cnt : ∀ k, Countable (Sk k) := fun k ↦ (hSk_cnt k).to_subtype
  have hcl_ext : ∀ (k : ℕ) (x : Sk k),
      ∃ (V : Submodule ℝ (ParabolicSpace n)) (Acl : Set (ParabolicSpace n))
        (g' : ParabolicSpace n → ParabolicSpace n),
        P V ∧ IsClosed Acl ∧ IsClosed (parabolicGraph Acl g') ∧
        x.1 ⊆ parabolicGraph Acl g' ∧
        IsParabolicLipschitzGraphFun V (1 / ((k : ℝ) + 1)) Acl g' := fun k x ↦ by
    obtain ⟨V, hPV, hVG⟩ := hSk_G k x.1 x.2
    obtain ⟨hLk, _, A, g, hg, hx_eq⟩ := isLipschitzGraphOver_iff.1 hVG
    obtain ⟨g', _, hg', hsub, hcl⟩ :=
      exists_isClosed_extension_of_isParabolicLipschitzGraphFun hLk.le hg
    exact ⟨V, closure A, g', hPV, isClosed_closure, hcl, hx_eq ▸ hsub, hg'⟩
  choose Vk Ak gk hPVk _ hGk_cl hsub_k hgk using hcl_ext
  let Tk (k : ℕ) (x : Sk k) : Set (ParabolicSpace n) := parabolicGraph (Ak k x) (gk k x)
  let Uk (k : ℕ) : Set (ParabolicSpace n) := ⋃ x : Sk k, Tk k x
  have hUk_meas : ∀ k, MeasurableSet (Uk k) := fun k ↦ by
    have := hSk_sub_cnt k
    exact MeasurableSet.iUnion fun x ↦ (hGk_cl k x).measurableSet
  have hE_Uk_null : ∀ k, μH[(m : ℝ)] (E \ Uk k) = 0 := fun k ↦ by
    have hsub : E \ Uk k ⊆ E \ ⋃₀ Sk k := fun p ⟨hpE, hpU⟩ ↦
      ⟨hpE, fun hpS ↦ by
        obtain ⟨G, hGS, hpG⟩ := mem_sUnion.1 hpS
        exact hpU (mem_iUnion.2 ⟨⟨G, hGS⟩, hsub_k k ⟨G, hGS⟩ hpG⟩)⟩
    exact measure_mono_null hsub (hSk_cov k)
  let E' : Set (ParabolicSpace n) := ⋂ k : ℕ, Uk k
  have hE'_meas : MeasurableSet E' := MeasurableSet.iInter hUk_meas
  have hEE'_null : μH[(m : ℝ)] (E \ E') = 0 := by
    have hsub : E \ E' ⊆ ⋃ k : ℕ, (E \ Uk k) := fun p ⟨hpE, hpE'⟩ ↦ by
      have hnot : ¬ ∀ k, p ∈ Uk k := fun hall ↦ hpE' (mem_iInter.2 hall)
      push Not at hnot
      obtain ⟨k, hk⟩ := hnot
      exact mem_iUnion.2 ⟨k, hpE, hk⟩
    exact measure_mono_null hsub (measure_iUnion_null hE_Uk_null)
  have hE'_lg : IsLGRectifiable n m E' := isLGRectifiable_iff.2 fun L hL ↦ by
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hL
    have := hSk_sub_cnt k
    refine isParabolicLipRectifiableWith_iff.2 ⟨hL, Set.range (Tk k), countable_range _, ?_, ?_⟩
    · rintro _ ⟨x, rfl⟩
      exact isLipschitzGraphWith_iff.2 ⟨Vk k x, isLipschitzGraphOver_iff.2
        ⟨hL, hP_hom (hPVk k x), Ak k x, gk k x, (hgk k x).mono_const hk.le, rfl⟩⟩
    · have hemp : E' \ ⋃₀ Set.range (Tk k) = ∅ := eq_empty_iff_forall_notMem.2 fun p ⟨hpE', hpU⟩ ↦
        hpU (by rw [sUnion_range]; exact mem_iInter.1 hpE' k)
      rw [hemp, measure_empty]
  have hpiece : ∀ (x : Sk 0) (N : ℕ),
      ∃ C_piece : ℕ → ℕ → Set (ParabolicSpace n),
        (∀ q r, C_piece q r ⊆ Ak 0 x ∧ IsParabolicC1GraphFun (Vk 0 x) (C_piece q r) (gk 0 x)) ∧
        μH[(m : ℝ)]
          ((E' ∩ Tk 0 x ∩ closedBall 0 ((N : ℝ) + 1)) \
            ⋃ (q : ℕ) (r : ℕ), parabolicGraph (C_piece q r) (gk 0 x)) = 0 := fun x N ↦ by
    let F : Set (ParabolicSpace n) := E' ∩ Tk 0 x ∩ closedBall 0 ((N : ℝ) + 1)
    have hF_meas : MeasurableSet F :=
      (hE'_meas.inter (hGk_cl 0 x).measurableSet).inter measurableSet_closedBall
    have hVx : IsHomogeneousPlane n m (Vk 0 x) := hP_hom (hPVk 0 x)
    have hgx0 : IsParabolicLipschitzGraphFun (Vk 0 x) 1 (Ak 0 x) (gk 0 x) := by
      simpa using hgk 0 x
    have hF_fin : μH[(m : ℝ)] F ≠ ⊤ := by
      have hG_lip : IsLipschitzGraph n m (Tk 0 x) :=
        isLipschitzGraph_iff.2 ⟨1, isLipschitzGraphWith_iff.2 ⟨Vk 0 x,
          isLipschitzGraphOver_iff.2 ⟨zero_lt_one, hVx, Ak 0 x, gk 0 x, hgx0, rfl⟩⟩⟩
      have hsub : F ⊆ Tk 0 x ∩ closedBall 0 ((N : ℝ) + 1) :=
        fun _ h ↦ ⟨h.1.2, h.2⟩
      exact ((measure_mono hsub).trans_lt
        (hausdorffMeasure_inter_closedBall_lt_top_of_isLipschitzGraph hG_lip 0 _)).ne
    have hCF_ex : ∀ q : ℕ, ∃ CF : Set (ParabolicSpace n),
        CF ⊆ F ∧ IsCompact CF ∧
        μH[(m : ℝ)] (F \ CF) < ENNReal.ofReal (1 / ((q : ℝ) + 1)) := fun q ↦
      hF_meas.exists_isCompact_sdiff_lt hF_fin (ENNReal.ofReal_pos.2 (by positivity)).ne'
    choose CF hCF_sub hCF_comp hCF_lt using hCF_ex
    let Kq (q : ℕ) : Set (ParabolicSpace n) := proj (Vk 0 x) '' CF q
    have hKq_comp : ∀ q, IsCompact (Kq q) := fun q ↦
      (hCF_comp q).image (proj (Vk 0 x)).continuous
    have hKq_sub : ∀ q, Kq q ⊆ Ak 0 x := fun q ↦ by
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨y, hyA, hyz⟩ := mem_parabolicGraph.1 (hCF_sub q hz).1.2
      rwa [← hyz, ← graphMap_apply, (hgx0.proj_graphMap hyA).1]
    have hCF_eq_graph : ∀ q, parabolicGraph (Kq q) (gk 0 x) = CF q := fun q ↦ by
      ext z
      refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
      · obtain ⟨p, ⟨w, hwCF, hwp⟩, hpz⟩ := mem_parabolicGraph.1 hz
        obtain ⟨y, hyA, hyw⟩ := mem_parabolicGraph.1 (hCF_sub q hwCF).1.2
        have hpy : p = y := by
          rw [← hwp, ← hyw, ← graphMap_apply, (hgx0.proj_graphMap hyA).1]
        rw [← hpz, hpy, hyw]; exact hwCF
      · obtain ⟨y, hyA, hyz⟩ := mem_parabolicGraph.1 (hCF_sub q hz).1.2
        have hy_proj : proj (Vk 0 x) z = y := by
          rw [← hyz, ← graphMap_apply, (hgx0.proj_graphMap hyA).1]
        exact mem_parabolicGraph.2 ⟨y, ⟨z, hz, hy_proj⟩, hyz⟩
    have hKq_c1 : ∀ q : ℕ, ∃ C_sub : ℕ → Set (ParabolicSpace n),
        (∀ r, C_sub r ⊆ Kq q ∧ IsParabolicC1GraphFun (Vk 0 x) (C_sub r) (gk 0 x)) ∧
        μH[(m : ℝ)] (CF q \ ⋃ r, parabolicGraph (C_sub r) (gk 0 x)) = 0 := fun q ↦ by
      have hg_Kq : IsParabolicLipschitzGraphFun (Vk 0 x) 1 (Kq q) (gk 0 x) :=
        hgx0.mono (hKq_sub q)
      have hG_lg : IsLGRectifiable n m (parabolicGraph (Kq q) (gk 0 x)) := by
        rw [hCF_eq_graph q]
        exact hE'_lg.mono ((hCF_sub q).trans fun _ h ↦ h.1.1)
      have hdiff_Kq := ae_parabolicDifferentiableWithinAt_of_isLGRectifiable
        hVx zero_le_one (hKq_comp q).isClosed.measurableSet.nullMeasurableSet hg_Kq hG_lg
      obtain ⟨C_sub, hC_sub, hnull⟩ :=
        exists_c1Graph_cover_of_compact_parabolicLipschitzGraphFun hVx (hKq_comp q) hg_Kq hdiff_Kq
      rw [hCF_eq_graph q] at hnull
      exact ⟨C_sub, hC_sub, hnull⟩
    choose C_piece hC_piece hC_null using hKq_c1
    refine ⟨C_piece, fun q r ↦ ⟨((hC_piece q r).1).trans (hKq_sub q), (hC_piece q r).2⟩, ?_⟩
    have hF_CF_null : μH[(m : ℝ)] (F \ ⋃ q, CF q) = 0 := by
      refine le_antisymm ?_ zero_le
      have hlim0 : Tendsto (fun q : ℕ ↦ ENNReal.ofReal (1 / ((q : ℝ) + 1))) atTop (𝓝 0) := by
        rw [← ENNReal.ofReal_zero]
        exact ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
      exact le_of_tendsto_of_tendsto' tendsto_const_nhds hlim0 fun q ↦
        (measure_mono (sdiff_le_sdiff Subset.rfl (subset_iUnion CF q))).trans (hCF_lt q).le
    have hsub_all : (F \ ⋃ (q : ℕ) (r : ℕ), parabolicGraph (C_piece q r) (gk 0 x)) ⊆
        (F \ ⋃ q, CF q) ∪ ⋃ q : ℕ, (CF q \ ⋃ r, parabolicGraph (C_piece q r) (gk 0 x)) :=
      fun z ⟨hzF, hzU⟩ ↦ by
        by_cases hzCF : z ∈ ⋃ q, CF q
        · obtain ⟨q, hzq⟩ := mem_iUnion.1 hzCF
          exact Or.inr (mem_iUnion.2 ⟨q, hzq,
            fun hzr ↦ hzU (mem_iUnion.2 ⟨q, hzr⟩)⟩)
        · exact Or.inl ⟨hzF, hzCF⟩
    exact measure_mono_null hsub_all (measure_union_null hF_CF_null (measure_iUnion_null hC_null))
  choose C_piece hC_piece hC_cov using hpiece
  have := hSk_sub_cnt 0
  let S_c1 : Set (Set (ParabolicSpace n)) :=
    Set.range fun idx : Sk 0 × ℕ × ℕ × ℕ ↦
      parabolicGraph (C_piece idx.1 idx.2.1 idx.2.2.1 idx.2.2.2) (gk 0 idx.1)
  refine ⟨S_c1, countable_range _, ?_, ?_⟩
  · rintro _ ⟨idx, rfl⟩
    exact ⟨Vk 0 idx.1, C_piece idx.1 idx.2.1 idx.2.2.1 idx.2.2.2, gk 0 idx.1,
      hPVk 0 idx.1, (hC_piece idx.1 idx.2.1 _ _).2, rfl⟩
  · have hsub_E : E \ ⋃₀ S_c1 ⊆
        (E \ E') ∪ ⋃ (x : Sk 0) (N : ℕ),
          ((E' ∩ Tk 0 x ∩ closedBall 0 ((N : ℝ) + 1)) \
            ⋃ (q : ℕ) (r : ℕ), parabolicGraph (C_piece x N q r) (gk 0 x)) :=
      fun p ⟨hpE, hpS⟩ ↦ by
        by_cases hpE' : p ∈ E'
        · right
          obtain ⟨x, hpx⟩ := mem_iUnion.1 (mem_iInter.1 hpE' 0)
          obtain ⟨N, hN⟩ := exists_nat_gt (dist p 0)
          refine mem_iUnion.2 ⟨x, mem_iUnion.2 ⟨N, ⟨⟨hpE', hpx⟩, mem_closedBall.2 (by linarith)⟩,
            fun hpU ↦ hpS ?_⟩⟩
          obtain ⟨q, hpU'⟩ := mem_iUnion.1 hpU
          obtain ⟨r, hpqr⟩ := mem_iUnion.1 hpU'
          exact mem_sUnion.2 ⟨_, ⟨(x, N, q, r), rfl⟩, hpqr⟩
        · exact Or.inl ⟨hpE, hpE'⟩
    exact measure_mono_null hsub_E (measure_union_null hEE'_null
      (measure_iUnion_null fun x ↦ measure_iUnion_null fun N ↦ hC_cov x N))

/-- **`(1) ⇔ (2)` of Theorem 1.1 (`\label{main}`, `main.tex` lines 710–715)**: a set
$E \subseteq \mathbb{P}^n$ is $C^1G$ $m$-rectifiable if and only if $E$ is LG $m$-rectifiable. -/
theorem isC1GRectifiable_iff_isLGRectifiable {E : Set (ParabolicSpace n)} :
    IsC1GRectifiable n m E ↔ IsLGRectifiable n m E := by
  refine ⟨IsC1GRectifiable.isLGRectifiable, fun hE ↦ ?_⟩
  have hcov : ∀ k : ℕ, ∃ S : Set (Set (ParabolicSpace n)), S.Countable ∧
      (∀ G ∈ S, ∃ V : Submodule ℝ (ParabolicSpace n), IsHomogeneousPlane n m V ∧
        IsLipschitzGraphOver n m (1 / ((k : ℝ) + 1)) V G) ∧
      μH[(m : ℝ)] (E \ ⋃₀ S) = 0 := fun k ↦ by
    obtain ⟨_, S, hS_cnt, hS_G, hS_cov⟩ :=
      isParabolicLipRectifiableWith_iff.1
        ((isLGRectifiable_iff.1 hE) (1 / ((k : ℝ) + 1)) (by positivity))
    refine ⟨S, hS_cnt, fun G hGS ↦ ?_, hS_cov⟩
    obtain ⟨V, hVG⟩ := isLipschitzGraphWith_iff.1 (hS_G G hGS)
    exact ⟨V, (isLipschitzGraphOver_iff.1 hVG).2.1, hVG⟩
  obtain ⟨S_c1, hcnt, hG, hnull⟩ :=
    exists_pred_c1Graph_cover_of_pred_lg_cover (fun h ↦ h) hcov
  refine isC1GRectifiable_iff.2 ⟨S_c1, hcnt, fun G hGS ↦ ?_, hnull⟩
  obtain ⟨V, A, g, hV, hg, hG_eq⟩ := hG G hGS
  exact isParabolicC1Graph_iff.2 ⟨V, isParabolicC1GraphOver_iff.2 ⟨hV, A, g, hg, hG_eq⟩⟩

/-- **`(1) ⇔ (2)` of Theorem 4.12 (`\label{main1}`, horizontal case)**: a set
$E \subseteq \mathbb{P}^n$ is horizontally $C^1G$ $m$-rectifiable if and only if $E$ is
horizontally LG $m$-rectifiable. -/
theorem isHorizontallyC1GRectifiable_iff_isHorizontallyLGRectifiable
    {E : Set (ParabolicSpace n)} :
    IsHorizontallyC1GRectifiable n m E ↔ IsHorizontallyLGRectifiable n m E := by
  refine ⟨IsHorizontallyC1GRectifiable.isHorizontallyLGRectifiable, fun hE ↦ ?_⟩
  have hcov : ∀ k : ℕ, ∃ S : Set (Set (ParabolicSpace n)), S.Countable ∧
      (∀ G ∈ S, ∃ V : Submodule ℝ (ParabolicSpace n), IsHorizontalPlane n m V ∧
        IsLipschitzGraphOver n m (1 / ((k : ℝ) + 1)) V G) ∧
      μH[(m : ℝ)] (E \ ⋃₀ S) = 0 := fun k ↦ by
    obtain ⟨S, hS_cnt, hS_G, hS_cov⟩ :=
      isHorizontallyLGRectifiable_iff.1 hE (1 / ((k : ℝ) + 1)) (by positivity)
    refine ⟨S, hS_cnt, fun G hGS ↦ ?_, hS_cov⟩
    obtain ⟨hLk, V, hhV, A, g, hg, hG_eq⟩ := isHorizontalLipschitzGraphWith_iff.1 (hS_G G hGS)
    exact ⟨V, hhV, isLipschitzGraphOver_iff.2 ⟨hLk, Or.inl hhV, A, g, hg, hG_eq⟩⟩
  obtain ⟨S_c1, hcnt, hG, hnull⟩ :=
    exists_pred_c1Graph_cover_of_pred_lg_cover Or.inl hcov
  refine isHorizontallyC1GRectifiable_iff.2 ⟨S_c1, hcnt, fun G hGS ↦ ?_, hnull⟩
  obtain ⟨V, A, g, hhV, hg, hG_eq⟩ := hG G hGS
  exact isHorizontalParabolicC1Graph_iff.2 ⟨V, hhV, A, g, hg, hG_eq⟩

/-- **`(1) ⇔ (2)` of Theorem 4.12 (`\label{main1}`, vertical case)**: a set
$E \subseteq \mathbb{P}^n$ is vertically $C^1G$ $m$-rectifiable if and only if $E$ is vertically
LG $m$-rectifiable. -/
theorem isVerticallyC1GRectifiable_iff_isVerticallyLGRectifiable
    {E : Set (ParabolicSpace n)} :
    IsVerticallyC1GRectifiable n m E ↔ IsVerticallyLGRectifiable n m E := by
  refine ⟨IsVerticallyC1GRectifiable.isVerticallyLGRectifiable, fun hE ↦ ?_⟩
  have hcov : ∀ k : ℕ, ∃ S : Set (Set (ParabolicSpace n)), S.Countable ∧
      (∀ G ∈ S, ∃ V : Submodule ℝ (ParabolicSpace n), IsVerticalPlane n m V ∧
        IsLipschitzGraphOver n m (1 / ((k : ℝ) + 1)) V G) ∧
      μH[(m : ℝ)] (E \ ⋃₀ S) = 0 := fun k ↦ by
    obtain ⟨S, hS_cnt, hS_G, hS_cov⟩ :=
      isVerticallyLGRectifiable_iff.1 hE (1 / ((k : ℝ) + 1)) (by positivity)
    refine ⟨S, hS_cnt, fun G hGS ↦ ?_, hS_cov⟩
    obtain ⟨hLk, V, hvV, A, g, hg, hG_eq⟩ := isVerticalLipschitzGraphWith_iff.1 (hS_G G hGS)
    exact ⟨V, hvV, isLipschitzGraphOver_iff.2 ⟨hLk, Or.inr hvV, A, g, hg, hG_eq⟩⟩
  obtain ⟨S_c1, hcnt, hG, hnull⟩ :=
    exists_pred_c1Graph_cover_of_pred_lg_cover Or.inr hcov
  refine isVerticallyC1GRectifiable_iff.2 ⟨S_c1, hcnt, fun G hGS ↦ ?_, hnull⟩
  obtain ⟨V, A, g, hvV, hg, hG_eq⟩ := hG G hGS
  exact isVerticalParabolicC1Graph_iff.2 ⟨V, hvV, A, g, hg, hG_eq⟩

/-- **Theorem 1.1 (`\label{main}`, `main.tex` lines 141–150, 710–715)**: for $1 \le m \le n + 1$
and any $\mathcal{H}^m$-null-measurable set $E \subseteq \mathbb{P}^n$ with
$\mathcal{H}^m(E) < \infty$, the five characterizations of parabolic $m$-rectifiability are
equivalent:
1. $E$ is $C^1G$ $m$-rectifiable;
2. $E$ is LG $m$-rectifiable;
3. $E$ has an approximate tangent $m$-plane at $\mathcal{H}^m$-almost every point of $E$;
4. at $\mathcal{H}^m$-almost every $a \in E$, $\mathrm{Tan}(\mathcal{H}^m \mathbin{\llcorner} E, a)$
   is spanned by an $m$-flat measure;
5. at $\mathcal{H}^m$-almost every $a \in E$, $\mathcal{H}^m \mathbin{\llcorner} E$ has a unique
   tangent measure. -/
theorem parabolicRectifiable_tfae (hm1 : 1 ≤ m) (hmn1 : m ≤ n + 1)
    {E : Set (ParabolicSpace n)} (hE_meas : NullMeasurableSet E μH[(m : ℝ)])
    (hE_fin : μH[(m : ℝ)] E ≠ ⊤) :
    List.TFAE
      [ IsC1GRectifiable n m E
      , IsLGRectifiable n m E
      , ∀ᵐ a ∂μH[(m : ℝ)], a ∈ E → HasParabolicApproxTangentPlaneAt n m E a
      , ∀ᵐ a ∂μH[(m : ℝ)], a ∈ E → ∃ ν : Measure (ParabolicSpace n), IsFlatMeasure n m ν ∧
          tangentMeasures (μH[(m : ℝ)].restrict E) a =
            {σ | ∃ c : ℝ≥0, 0 < c ∧ σ = c • ν}
      , ∀ᵐ a ∂μH[(m : ℝ)], a ∈ E → HasUniqueTangentMeasure (μH[(m : ℝ)].restrict E) a ] := by
  tfae_have 1 ↔ 2 := isC1GRectifiable_iff_isLGRectifiable
  tfae_have 2 ↔ 3 := isLGRectifiable_iff_ae_hasParabolicApproxTangentPlaneAt hE_meas hE_fin
  tfae_have 2 ↔ 4 := isLGRectifiable_iff_ae_isFlatMeasure_ray hE_meas hE_fin
  tfae_have 2 ↔ 5 := isLGRectifiable_iff_ae_hasUniqueTangentMeasure hm1 hmn1 hE_meas hE_fin
  tfae_finish

/-- **Theorem 4.12 (`\label{main1}`, horizontal case, `main.tex` lines 586–594)**: for any
$\mathcal{H}^m$-null-measurable set $E \subseteq \mathbb{P}^n$ with $\mathcal{H}^m(E) < \infty$, the
four characterizations of horizontal parabolic $m$-rectifiability are equivalent. -/
theorem horizontallyParabolicRectifiable_tfae
    {E : Set (ParabolicSpace n)} (hE_meas : NullMeasurableSet E μH[(m : ℝ)])
    (hE_fin : μH[(m : ℝ)] E ≠ ⊤) :
    List.TFAE
      [ IsHorizontallyC1GRectifiable n m E
      , IsHorizontallyLGRectifiable n m E
      , ∀ᵐ a ∂μH[(m : ℝ)], a ∈ E → HasHorizontalApproxTangentPlaneAt n m E a
      , ∀ᵐ a ∂μH[(m : ℝ)], a ∈ E → ∃ ν : Measure (ParabolicSpace n),
          IsHorizontalFlatMeasure n m ν ∧
            tangentMeasures (μH[(m : ℝ)].restrict E) a =
              {σ | ∃ c : ℝ≥0, 0 < c ∧ σ = c • ν} ] := by
  tfae_have 1 ↔ 2 := isHorizontallyC1GRectifiable_iff_isHorizontallyLGRectifiable
  tfae_have 2 ↔ 3 :=
    isHorizontallyLGRectifiable_iff_ae_hasHorizontalApproxTangentPlaneAt hE_meas hE_fin
  tfae_have 2 ↔ 4 := isHorizontallyLGRectifiable_iff_ae_isHorizontalFlatMeasure_ray hE_meas hE_fin
  tfae_finish

/-- **Theorem 4.12 (`\label{main1}`, vertical case, `main.tex` lines 586–594)**: for any
$\mathcal{H}^m$-null-measurable set $E \subseteq \mathbb{P}^n$ with $\mathcal{H}^m(E) < \infty$, the
four characterizations of vertical parabolic $m$-rectifiability are equivalent. -/
theorem verticallyParabolicRectifiable_tfae
    {E : Set (ParabolicSpace n)} (hE_meas : NullMeasurableSet E μH[(m : ℝ)])
    (hE_fin : μH[(m : ℝ)] E ≠ ⊤) :
    List.TFAE
      [ IsVerticallyC1GRectifiable n m E
      , IsVerticallyLGRectifiable n m E
      , ∀ᵐ a ∂μH[(m : ℝ)], a ∈ E → HasVerticalApproxTangentPlaneAt n m E a
      , ∀ᵐ a ∂μH[(m : ℝ)], a ∈ E → ∃ ν : Measure (ParabolicSpace n),
          IsVerticalFlatMeasure n m ν ∧
            tangentMeasures (μH[(m : ℝ)].restrict E) a =
              {σ | ∃ c : ℝ≥0, 0 < c ∧ σ = c • ν} ] := by
  tfae_have 1 ↔ 2 := isVerticallyC1GRectifiable_iff_isVerticallyLGRectifiable
  tfae_have 2 ↔ 3 :=
    isVerticallyLGRectifiable_iff_ae_hasVerticalApproxTangentPlaneAt hE_meas hE_fin
  tfae_have 2 ↔ 4 := isVerticallyLGRectifiable_iff_ae_isVerticalFlatMeasure_ray hE_meas hE_fin
  tfae_finish

/-- Unconditional horizontal–vertical decomposition of any parabolic $m$-rectifiable set
$E \subseteq \mathbb{P}^n$ into a Borel set $B$ and disjoint parts $E_1 = E \cap B$
(horizontally parabolic $m$-rectifiable) and $E_2 = E \setminus B$ (vertically parabolic
$m$-rectifiable). -/
theorem IsParabolicRectifiable.exists_horizontal_vertical_decomposition
    {E : Set (ParabolicSpace n)} (hE : IsParabolicRectifiable n m E) :
    ∃ B : Set (ParabolicSpace n), MeasurableSet B ∧
      IsHorizontallyParabolicRectifiable n m (E ∩ B) ∧
      IsVerticallyParabolicRectifiable n m (E \ B) := by
  rw [isParabolicRectifiable_iff] at hE
  have hstep : ∀ k : ℕ, ∃ (SH SV : Set (Set (ParabolicSpace n))),
      SH.Countable ∧ SV.Countable ∧
      (∀ G ∈ SH, IsClosed G ∧ IsHorizontalLipschitzGraphWith n m (1 / ((k : ℝ) + 1)) G) ∧
      (∀ G ∈ SV, IsClosed G ∧ IsVerticalLipschitzGraphWith n m (1 / ((k : ℝ) + 1)) G) ∧
      μH[(m : ℝ)] (E \ (⋃₀ SH ∪ ⋃₀ SV)) = 0 := fun k ↦ by
    let Lk : ℝ := 1 / ((k : ℝ) + 1)
    have hLk : 0 < Lk := by positivity
    obtain ⟨_, S, hS_cnt, hS_G, hS_cov⟩ :=
      isParabolicLipRectifiableWith_iff.1 ((isLGRectifiable_iff.1 hE) Lk hLk)
    have hcl_S : ∀ G : S, ∃ G' : Set (ParabolicSpace n), G.1 ⊆ G' ∧ IsClosed G' ∧
        (IsHorizontalLipschitzGraphWith n m Lk G' ∨ IsVerticalLipschitzGraphWith n m Lk G') := by
      rintro ⟨G, hGS⟩
      rcases isLipschitzGraphWith_iff_or.1 (hS_G G hGS) with hH | hV
      · obtain ⟨_, V, hhV, A, g, hg, rfl⟩ := isHorizontalLipschitzGraphWith_iff.1 hH
        obtain ⟨g', _, hg', hsub, hcl⟩ :=
          exists_isClosed_extension_of_isParabolicLipschitzGraphFun hLk.le hg
        exact ⟨parabolicGraph (closure A) g', hsub, hcl,
          Or.inl (isHorizontalLipschitzGraphWith_iff.2 ⟨hLk, V, hhV, closure A, g', hg', rfl⟩)⟩
      · obtain ⟨G', hsub, hcl, hV'⟩ := exists_isClosed_superset_of_isVerticalLipschitzGraphWith hV
        exact ⟨G', hsub, hcl, Or.inr hV'⟩
    choose f hf_sub hf_cl hf_hv using hcl_S
    have : Countable S := hS_cnt.to_subtype
    let SH : Set (Set (ParabolicSpace n)) :=
      {G' | ∃ x : S, f x = G' ∧ IsHorizontalLipschitzGraphWith n m Lk G'}
    let SV : Set (Set (ParabolicSpace n)) :=
      {G' | ∃ x : S, f x = G' ∧ IsVerticalLipschitzGraphWith n m Lk G'}
    have hSH_cnt : SH.Countable :=
      Set.Countable.mono (by rintro _ ⟨x, hx, _⟩; exact ⟨x, hx⟩) (countable_range f)
    have hSV_cnt : SV.Countable :=
      Set.Countable.mono (by rintro _ ⟨x, hx, _⟩; exact ⟨x, hx⟩) (countable_range f)
    have hsub_sdiff : E \ (⋃₀ SH ∪ ⋃₀ SV) ⊆ E \ ⋃₀ S := fun p ⟨hpE, hpU⟩ ↦
      ⟨hpE, fun hpS ↦ hpU <| by
        obtain ⟨G, hGS, hpG⟩ := mem_sUnion.1 hpS
        rcases hf_hv ⟨G, hGS⟩ with hh | hv
        · exact Or.inl (mem_sUnion.2 ⟨f ⟨G, hGS⟩, ⟨⟨G, hGS⟩, rfl, hh⟩, hf_sub ⟨G, hGS⟩ hpG⟩)
        · exact Or.inr (mem_sUnion.2 ⟨f ⟨G, hGS⟩, ⟨⟨G, hGS⟩, rfl, hv⟩, hf_sub ⟨G, hGS⟩ hpG⟩)⟩
    exact ⟨SH, SV, hSH_cnt, hSV_cnt,
      fun _ ⟨x, hfx, hh⟩ ↦ ⟨hfx ▸ hf_cl x, hh⟩,
      fun _ ⟨x, hfx, hv⟩ ↦ ⟨hfx ▸ hf_cl x, hv⟩,
      measure_mono_null hsub_sdiff hS_cov⟩
  choose SH SV hSH_cnt hSV_cnt hSH_G hSV_G hcov_k using hstep
  let UH : ℕ → Set (ParabolicSpace n) := fun k ↦ ⋃₀ SH k
  let UV : ℕ → Set (ParabolicSpace n) := fun k ↦ ⋃₀ SV k
  let B : Set (ParabolicSpace n) := ⋂ k : ℕ, UH k
  have hB_meas : MeasurableSet B := MeasurableSet.iInter fun k ↦
    MeasurableSet.sUnion (hSH_cnt k) fun G hG ↦ (hSH_G k G hG).1.measurableSet
  have hinter_HV_null : ∀ k j : ℕ, μH[(m : ℝ)] (UH k ∩ UV j) = 0 := fun k j ↦ by
    have hsub : UH k ∩ UV j ⊆ ⋃ G₁ ∈ SH k, ⋃ G₂ ∈ SV j, G₁ ∩ G₂ := fun p ⟨hpH, hpV⟩ ↦ by
      obtain ⟨G₁, hG₁, hp1⟩ := mem_sUnion.1 hpH
      obtain ⟨G₂, hG₂, hp2⟩ := mem_sUnion.1 hpV
      exact mem_iUnion₂.2 ⟨G₁, hG₁, mem_iUnion₂.2 ⟨G₂, hG₂, hp1, hp2⟩⟩
    refine measure_mono_null hsub ?_
    refine (measure_biUnion_null_iff (hSH_cnt k)).2 fun G₁ hG₁ ↦
      (measure_biUnion_null_iff (hSV_cnt j)).2 fun G₂ hG₂ ↦
        hausdorffMeasure_inter_eq_zero_of_horizontal_vertical
          (isHorizontalLipschitzGraph_iff.2 ⟨_, (hSH_G k G₁ hG₁).2⟩)
          (isVerticalLipschitzGraph_iff.2 ⟨_, (hSV_G j G₂ hG₂).2⟩)
  refine ⟨B, hB_meas, isHorizontallyParabolicRectifiable_iff.2 ?_,
    isVerticallyParabolicRectifiable_iff.2 ?_⟩
  · exact isHorizontallyLGRectifiable_iff.2 fun L hL ↦ by
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hL
      refine ⟨SH k, hSH_cnt k, fun G hG ↦ ?_, ?_⟩
      · obtain ⟨_, V, hhV, A, g, hg, rfl⟩ :=
          isHorizontalLipschitzGraphWith_iff.1 (hSH_G k G hG).2
        exact isHorizontalLipschitzGraphWith_iff.2 ⟨hL, V, hhV, A, g, hg.mono_const hk.le, rfl⟩
      · have hsub : (E ∩ B) \ UH k = ∅ :=
          eq_empty_iff_forall_notMem.2 fun p ⟨⟨_, hpI⟩, hpU⟩ ↦ hpU (mem_iInter.1 hpI k)
        rw [hsub, measure_empty]
  · exact isVerticallyLGRectifiable_iff.2 fun L hL ↦ by
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hL
      refine ⟨SV k, hSV_cnt k, fun G hG ↦ ?_, ?_⟩
      · obtain ⟨_, V, hvV, A, g, hg, rfl⟩ :=
          isVerticalLipschitzGraphWith_iff.1 (hSV_G k G hG).2
        exact isVerticalLipschitzGraphWith_iff.2 ⟨hL, V, hvV, A, g, hg.mono_const hk.le, rfl⟩
      · have hsub : (E \ B) \ UV k ⊆
            (E \ (UH k ∪ UV k)) ∪ ⋃ j : ℕ, ((E \ (UH j ∪ UV j)) ∪ (UH k ∩ UV j)) := by
          rintro p ⟨⟨hpE, hp_not_B⟩, hp_not_UVk⟩
          by_cases hp_UHk : p ∈ UH k
          · right
            have hnot_all : ¬ ∀ j, p ∈ UH j := fun hall ↦ hp_not_B (mem_iInter.2 hall)
            push Not at hnot_all
            obtain ⟨j, hp_not_UHj⟩ := hnot_all
            refine mem_iUnion.2 ⟨j, ?_⟩
            by_cases hp_UVj : p ∈ UV j
            · exact Or.inr ⟨hp_UHk, hp_UVj⟩
            · exact Or.inl ⟨hpE, fun h ↦ h.elim hp_not_UHj hp_UVj⟩
          · exact Or.inl ⟨hpE, fun h ↦ h.elim hp_UHk hp_not_UVk⟩
        exact measure_mono_null hsub (measure_union_null (hcov_k k)
          (measure_iUnion_null fun j ↦ measure_union_null (hcov_k j) (hinter_HV_null k j)))

/-- **Corollary 4.13 (`main.tex` lines 598–600)**: every $\mathcal{H}^m$-null-measurable parabolic
$m$-rectifiable set $E \subseteq \mathbb{P}^n$ with $\mathcal{H}^m(E) < \infty$ decomposes into a
disjoint union $E = E_1 \cup E_2$ of a horizontally parabolic $m$-rectifiable set $E_1$ and a
vertically parabolic $m$-rectifiable set $E_2$ (both $\mathcal{H}^m$-null-measurable with finite
$\mathcal{H}^m$-measure), and this decomposition is unique up to $\mathcal{H}^m$-null sets. -/
theorem exists_unique_horizontal_vertical_parabolicRectifiable_decomposition
    {E : Set (ParabolicSpace n)} (hE_meas : NullMeasurableSet E μH[(m : ℝ)])
    (hE_fin : μH[(m : ℝ)] E ≠ ⊤) (hE : IsParabolicRectifiable n m E) :
    ∃ E₁ E₂ : Set (ParabolicSpace n),
      NullMeasurableSet E₁ μH[(m : ℝ)] ∧ NullMeasurableSet E₂ μH[(m : ℝ)] ∧
      μH[(m : ℝ)] E₁ ≠ ⊤ ∧ μH[(m : ℝ)] E₂ ≠ ⊤ ∧
      IsHorizontallyParabolicRectifiable n m E₁ ∧ IsVerticallyParabolicRectifiable n m E₂ ∧
      E = E₁ ∪ E₂ ∧ Disjoint E₁ E₂ ∧
      ∀ E₁' E₂' : Set (ParabolicSpace n),
        IsHorizontallyParabolicRectifiable n m E₁' →
        IsVerticallyParabolicRectifiable n m E₂' →
        E = E₁' ∪ E₂' →
        E₁ =ᵐ[μH[(m : ℝ)]] E₁' ∧ E₂ =ᵐ[μH[(m : ℝ)]] E₂' := by
  obtain ⟨B, hB_meas, hE₁_hor, hE₂_vert⟩ := hE.exists_horizontal_vertical_decomposition
  let E₁ : Set (ParabolicSpace n) := E ∩ B
  let E₂ : Set (ParabolicSpace n) := E \ B
  have hE_split : E = E₁ ∪ E₂ := (inter_union_sdiff E B).symm
  refine ⟨E₁, E₂, hE_meas.inter hB_meas.nullMeasurableSet,
    hE_meas.diff hB_meas.nullMeasurableSet,
    ne_top_of_le_ne_top hE_fin (measure_mono inter_subset_left),
    ne_top_of_le_ne_top hE_fin (measure_mono sdiff_subset),
    hE₁_hor, hE₂_vert, hE_split, disjoint_sdiff_self_right.mono_left inter_subset_right,
    fun E₁' E₂' hE₁' hE₂' hE_eq' ↦ ?_⟩
  rw [isHorizontallyParabolicRectifiable_iff] at hE₁_hor hE₁'
  rw [isVerticallyParabolicRectifiable_iff] at hE₂_vert hE₂'
  have hv_null1 : μH[(m : ℝ)] (E₁ ∩ E₂') = 0 :=
    hausdorffMeasure_inter_eq_zero_of_horizontally_vertically_lgRectifiable hE₁_hor hE₂'
  have hv_null2 : μH[(m : ℝ)] (E₁' ∩ E₂) = 0 :=
    hausdorffMeasure_inter_eq_zero_of_horizontally_vertically_lgRectifiable hE₁' hE₂_vert
  have hsub_s1 : E₁ \ E₁' ⊆ E₁ ∩ E₂' := fun p ⟨hp1, hp1'⟩ ↦
    ⟨hp1, (hE_eq' ▸ hp1.1 : p ∈ E₁' ∪ E₂').resolve_left hp1'⟩
  have hsub_s2 : E₁' \ E₁ ⊆ E₁' ∩ E₂ := fun p ⟨hp1', hp1⟩ ↦
    ⟨hp1', ⟨(hE_eq' ▸ Or.inl hp1' : p ∈ E), fun hpB ↦ hp1 ⟨hE_eq' ▸ Or.inl hp1', hpB⟩⟩⟩
  have hsub_s3 : E₂ \ E₂' ⊆ E₁' ∩ E₂ := fun p ⟨hp2, hp2'⟩ ↦
    ⟨(hE_eq' ▸ hp2.1 : p ∈ E₁' ∪ E₂').resolve_right hp2', hp2⟩
  have hsub_s4 : E₂' \ E₂ ⊆ E₁ ∩ E₂' := fun p ⟨hp2', hp2⟩ ↦
    ⟨⟨hE_eq' ▸ Or.inr hp2', Classical.byContradiction fun hpB ↦
      hp2 ⟨hE_eq' ▸ Or.inr hp2', hpB⟩⟩, hp2'⟩
  exact ⟨ae_eq_set.2 ⟨measure_mono_null hsub_s1 hv_null1, measure_mono_null hsub_s2 hv_null2⟩,
    ae_eq_set.2 ⟨measure_mono_null hsub_s3 hv_null2, measure_mono_null hsub_s4 hv_null1⟩⟩

end MainEquivalences

end

end ParabolicSpace

end Papers.arxiv_2103_16401
