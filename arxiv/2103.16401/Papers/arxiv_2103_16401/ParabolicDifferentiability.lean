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

public import Papers.arxiv_2103_16401.TangentRectifiability

/-!
# Parabolic Differentiability and Rademacher Theorem on Rectifiable Graphs

This module formalizes Theorem 5.2 (`\label{diffthm}`) and Lemma 5.4 (`\label{difflm}`) from
Section 5 (`\label{Paradiff}`, lines 602–744) of Pertti Mattila's *Parabolic rectifiability,
tangent planes and tangent measures* (`arXiv:2103.16401v4`):

1. **Lemma 5.4 (`\label{difflm}`, lines 717–741)**: if $V \in P(n, m)$ (resp. $H(n, m)$,
   $V(n, m)$), $A \subseteq V$, $g(A) \subseteq V^\perp$, and $g$ is parabolically differentiable
   within $A$ at every point of $A$, then $G_g$ is LG $m$-rectifiable (resp. horizontally,
   vertically LG $m$-rectifiable). Consequently `(1) ⇒ (2)` holds in Theorems 1.1 and 4.12.
2. **Theorem 5.2 (`\label{diffthm}`, lines 620–702)**: if $V \in P(n, m)$, $A \subseteq V$ is
   $\mathcal{H}^m$-null-measurable, $g : A \to V^\perp$ is an $L$-Lipschitz graph map, and
   $G_g$ is LG $m$-rectifiable, then $g$ is parabolically differentiable within $A$ at
   $\mathcal{H}^m$-almost every $p \in A$.

## Source correspondence

* `main.tex` (`arXiv:2103.16401v4`, Section 5 `\label{Paradiff}`):
  * Lemma 5.4 `\label{difflm}` (lines 717–741):
    `ParabolicSpace.isLGRectifiable_parabolicGraph_of_parabolicDifferentiableWithinAt`,
    `ParabolicSpace.isHorizontallyLGRectifiable_parabolicGraph_of_parabolicDifferentiableWithinAt`,
    `ParabolicSpace.isVerticallyLGRectifiable_parabolicGraph_of_parabolicDifferentiableWithinAt`,
    `ParabolicSpace.IsC1GRectifiable.isLGRectifiable`,
    `ParabolicSpace.IsHorizontallyC1GRectifiable.isHorizontallyLGRectifiable`,
    `ParabolicSpace.IsVerticallyC1GRectifiable.isVerticallyLGRectifiable`.
  * Theorem 5.2 `\label{diffthm}` (lines 620–702):
    `ParabolicSpace.ae_parabolicDifferentiableWithinAt_of_isLGRectifiable`.

## Formalization notes

* In Definition 5.1 (`\label{paradiff}`, lines 606–612) and Lemma 5.4 (`\label{difflm}`, lines
  717–719), when $V \in H(n, m)$ the parabolic differential must take values in $V^\perp \cap H$
  (`spatialSubmodule V →L[ℝ] spatialSubmodule (orthCompl V)`, already reflected in
  `evalParabolicDiff` and `HasParabolicDerivWithinAt` in `RectifiabilityDefs.lean`); an unrestricted
  linear map into $V^\perp$ with nonzero temporal component has infinite homogeneous operator norm
  and falsifies Lemma 5.4 (counterexample in `Papers/arxiv-2103.16401/Counterexamples.lean` and
  `README.md#formalization-notes`). When $V \in V(n, m)$, $V^\perp \le H$, so
  $V^\perp \cap H = V^\perp$ automatically.
-/

public section

namespace Papers.arxiv_2103_16401

open Filter Function LinearMap MeasureTheory Measure Metric Module Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace ParabolicSpace

noncomputable section

/-! ### 1. Lemma 5.4 (`\label{difflm}`): Parabolically Differentiable Graphs are LG Rectifiable -/

section Lemma54
variable {n m : ℕ}

private def tiltSubmodule (V : Submodule ℝ (ParabolicSpace n))
    (Λ : spatialSubmodule V →L[ℝ] spatialSubmodule (orthCompl V)) :
    Submodule ℝ (ParabolicSpace n) :=
  V.map (LinearMap.id + evalParabolicDiff V Λ)

private lemma isHorizontalPlane_tiltSubmodule {V : Submodule ℝ (ParabolicSpace n)}
    (hV : IsHorizontalPlane n m V)
    (Λ : spatialSubmodule V →L[ℝ] spatialSubmodule (orthCompl V)) :
    IsHorizontalPlane n m (tiltSubmodule V Λ) := by
  let φ : ParabolicSpace n →ₗ[ℝ] ParabolicSpace n := LinearMap.id + evalParabolicDiff V Λ
  have hWH : tiltSubmodule V Λ ≤ horizontalHyperplane n := by
    rintro _ ⟨u, huV, rfl⟩
    exact (horizontalHyperplane n).add_mem (hV.2.2.1 huV)
      (evalParabolicDiff_mem_horizontalHyperplane V Λ u)
  have hinj_V : Set.InjOn φ (V : Set (ParabolicSpace n)) := fun u₁ hu₁ u₂ hu₂ heq ↦ by
    have hsub : (u₁ - u₂) + evalParabolicDiff V Λ (u₁ - u₂) = 0 :=
      calc (u₁ - u₂) + evalParabolicDiff V Λ (u₁ - u₂)
          = φ (u₁ - u₂) := rfl
        _ = φ u₁ - φ u₂ := map_sub φ u₁ u₂
        _ = 0 := sub_eq_zero.2 heq
    have hp := congrArg (proj V) hsub
    rw [map_add, map_zero, proj_eq_self_iff.2 (V.sub_mem hu₁ hu₂),
      proj_eq_zero_iff.2 (evalParabolicDiff_mem_orthCompl V Λ (u₁ - u₂)), add_zero] at hp
    exact sub_eq_zero.1 hp
  let e : V ≃ₗ[ℝ] tiltSubmodule V Λ :=
    LinearEquiv.ofBijective (φ.restrict (p := V) (q := tiltSubmodule V Λ) fun u hu ↦ ⟨u, hu, rfl⟩)
      ⟨fun u₁ u₂ h ↦ Subtype.ext (hinj_V u₁.2 u₂.2 (congrArg Subtype.val h)),
       fun ⟨w, u, hu, hwu⟩ ↦ ⟨⟨u, hu⟩, Subtype.ext hwu⟩⟩
  exact ⟨hV.1, hV.2.1, hWH, e.finrank_eq.symm.trans hV.2.2.2⟩

private lemma isVerticalPlane_tiltSubmodule {V : Submodule ℝ (ParabolicSpace n)}
    (hV : IsVerticalPlane n m V)
    (Λ : spatialSubmodule V →L[ℝ] spatialSubmodule (orthCompl V)) :
    IsVerticalPlane n m (tiltSubmodule V Λ) := by
  let φ : ParabolicSpace n →ₗ[ℝ] ParabolicSpace n := LinearMap.id + evalParabolicDiff V Λ
  have hTW : verticalAxis n ≤ tiltSubmodule V Λ := fun p hp ↦ by
    refine ⟨p, hV.2.2.1 hp, ?_⟩
    have hpx : p.x = 0 := mem_verticalAxis.1 hp
    have hev0 : evalParabolicDiff V Λ p = 0 := by ext <;> simp [hpx]
    dsimp [φ]; simp [hev0]
  have hinj_V : Set.InjOn φ (V : Set (ParabolicSpace n)) := fun u₁ hu₁ u₂ hu₂ heq ↦ by
    have hsub : (u₁ - u₂) + evalParabolicDiff V Λ (u₁ - u₂) = 0 :=
      calc (u₁ - u₂) + evalParabolicDiff V Λ (u₁ - u₂)
          = φ (u₁ - u₂) := rfl
        _ = φ u₁ - φ u₂ := map_sub φ u₁ u₂
        _ = 0 := sub_eq_zero.2 heq
    have hp := congrArg (proj V) hsub
    rw [map_add, map_zero, proj_eq_self_iff.2 (V.sub_mem hu₁ hu₂),
      proj_eq_zero_iff.2 (evalParabolicDiff_mem_orthCompl V Λ (u₁ - u₂)), add_zero] at hp
    exact sub_eq_zero.1 hp
  let e : V ≃ₗ[ℝ] tiltSubmodule V Λ :=
    LinearEquiv.ofBijective (φ.restrict (p := V) (q := tiltSubmodule V Λ) fun u hu ↦ ⟨u, hu, rfl⟩)
      ⟨fun u₁ u₂ h ↦ Subtype.ext (hinj_V u₁.2 u₂.2 (congrArg Subtype.val h)),
       fun ⟨w, u, hu, hwu⟩ ↦ ⟨⟨u, hu⟩, Subtype.ext hwu⟩⟩
  exact ⟨hV.1, hV.2.1, hTW, e.finrank_eq.symm.trans hV.2.2.2⟩

private lemma exists_pred_graph_cover_of_parabolicDifferentiableWithinAt
    {P : Submodule ℝ (ParabolicSpace n) → Prop}
    (hP_hom : ∀ {V}, P V → IsHomogeneousPlane n m V)
    (hP_tilt : ∀ {V}, P V →
      ∀ Λ : spatialSubmodule V →L[ℝ] spatialSubmodule (orthCompl V), P (tiltSubmodule V Λ))
    {V : Submodule ℝ (ParabolicSpace n)} (hPV : P V)
    {A : Set (ParabolicSpace n)} (hAV : A ⊆ (V : Set (ParabolicSpace n)))
    {g : ParabolicSpace n → ParabolicSpace n} (hgO : ∀ p ∈ A, g p ∈ orthCompl V)
    (hdiff : ∀ p ∈ A, ParabolicDifferentiableWithinAt V g A p)
    {L : ℝ} (hL : 0 < L) :
    ∃ S : Set (Set (ParabolicSpace n)), S.Countable ∧
      (∀ G ∈ S, ∃ W : Submodule ℝ (ParabolicSpace n), P W ∧ IsLipschitzGraphOver n m L W G) ∧
      parabolicGraph A g ⊆ ⋃₀ S := by
  have hV := hP_hom hPV
  let s : ℝ := min (1 / 2) (L / (2 * (L + 1)))
  have hs0 : 0 < s := lt_min (by norm_num) (by positivity)
  have hs1 : s < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hsL : s / √(1 - s ^ 2) ≤ L := by
    have hs_half : s ≤ 1 / 2 := min_le_left _ _
    have hsqrt_lo : (1 / 2 : ℝ) ≤ √(1 - s ^ 2) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact Real.sqrt_le_sqrt (by nlinarith)
    calc s / √(1 - s ^ 2)
        ≤ s / (1 / 2) := div_le_div_of_nonneg_left hs0.le (by norm_num) hsqrt_lo
      _ = 2 * s := by ring
      _ ≤ 2 * (L / (2 * (L + 1))) := mul_le_mul_of_nonneg_left (min_le_right _ _) zero_le_two
      _ = L / (L + 1) := by field_simp [(by positivity : (0 : ℝ) < L + 1).ne']
      _ ≤ L := div_le_self hL.le (by linarith)
  let ε : ℝ := s / 2
  have hε : 0 < ε := half_pos hs0
  obtain ⟨c, hc_dense⟩ := TopologicalSpace.exists_dense_seq (ParabolicSpace n)
  obtain ⟨Λseq, hΛ_dense⟩ := TopologicalSpace.exists_dense_seq
    (spatialSubmodule V →L[ℝ] spatialSubmodule (orthCompl V))
  let piece (idx : ℕ × ℕ × ℕ) : Set (ParabolicSpace n) :=
    {p ∈ A ∩ ball (c idx.2.1) (1 / (2 * ((idx.1 : ℝ) + 1))) |
      ∀ q ∈ A, dist q p < 1 / ((idx.1 : ℝ) + 1) →
        (g q - g p - evalParabolicDiff V (Λseq idx.2.2) (q - p)).homNorm ≤ ε * (q - p).homNorm}
  let S : Set (Set (ParabolicSpace n)) :=
    Set.range fun idx : ℕ × ℕ × ℕ ↦ parabolicGraph (piece idx) g
  refine ⟨S, countable_range _, ?_, ?_⟩
  · rintro _ ⟨idx, rfl⟩
    let W := tiltSubmodule V (Λseq idx.2.2)
    have hPW : P W := hP_tilt hPV (Λseq idx.2.2)
    have hW := hP_hom hPW
    have hcone : ∀ p' ∈ parabolicGraph (piece idx) g,
        (parabolicGraph (piece idx) g \ {p'}) \ parabolicCone p' W s = ∅ := by
      intro p' hp'
      rw [eq_empty_iff_forall_notMem]
      rintro q' ⟨⟨hq', hqp'⟩, hnot_cone⟩
      obtain ⟨p, hp_mem, hpp'⟩ := mem_parabolicGraph.1 hp'
      obtain ⟨q, hq_mem, hqq'⟩ := mem_parabolicGraph.1 hq'
      have hdist_qp : dist q p < 1 / ((idx.1 : ℝ) + 1) := by
        have h1 := mem_ball.1 hq_mem.1.2
        have h2 := mem_ball.1 hp_mem.1.2
        rw [dist_comm] at h2
        have hhalf : 1 / (2 * ((idx.1 : ℝ) + 1)) + 1 / (2 * ((idx.1 : ℝ) + 1)) =
            1 / ((idx.1 : ℝ) + 1) := by field_simp; ring
        linarith [dist_triangle q (c idx.2.1) p]
      have herr := hp_mem.2 q hq_mem.1.1 hdist_qp
      have htilted_mem : (q - p) + evalParabolicDiff V (Λseq idx.2.2) (q - p) ∈ W :=
        ⟨q - p, V.sub_mem (hAV hq_mem.1.1) (hAV hp_mem.1.1), rfl⟩
      have hsplit : q' - p' = ((q - p) + evalParabolicDiff V (Λseq idx.2.2) (q - p)) +
          (g q - g p - evalParabolicDiff V (Λseq idx.2.2) (q - p)) := by
        rw [← hqq', ← hpp']; abel
      have hproj_W : proj (orthCompl W) (q' - p') =
          proj (orthCompl W) (g q - g p - evalParabolicDiff V (Λseq idx.2.2) (q - p)) := by
        conv_lhs => rw [hsplit]
        rw [map_add, proj_eq_zero_iff.2 (by rwa [orthCompl_orthCompl]), zero_add]
      have hqp_le_q'p' : (q - p).homNorm ≤ (q' - p').homNorm := by
        have horth_sub : g q - g p ∈ orthCompl V :=
          (orthCompl V).sub_mem (hgO q hq_mem.1.1) (hgO p hp_mem.1.1)
        have hV_sub : q - p ∈ V := V.sub_mem (hAV hq_mem.1.1) (hAV hp_mem.1.1)
        have hsq : (q' - p').homNorm ^ 2 = (q - p).homNorm ^ 2 + (g q - g p).homNorm ^ 2 := by
          have h1 : q' - p' = (q - p) + (g q - g p) := by rw [← hqq', ← hpp']; abel
          rw [h1, homNorm_sq_eq_proj_add_orthCompl hV, map_add, map_add,
            proj_eq_self_iff.2 hV_sub, proj_eq_zero_iff.2 horth_sub, add_zero,
            proj_eq_zero_iff.2 (by rwa [orthCompl_orthCompl]), zero_add,
            proj_eq_self_iff.2 horth_sub]
        rw [← Real.sqrt_sq (homNorm_nonneg (q - p)), ← Real.sqrt_sq (homNorm_nonneg (q' - p'))]
        exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (g q - g p).homNorm])
      apply hnot_cone
      rw [mem_parabolicCone, hproj_W]
      have hlip_W : (proj (orthCompl W)
          (g q - g p - evalParabolicDiff V (Λseq idx.2.2) (q - p))).homNorm ≤
          (g q - g p - evalParabolicDiff V (Λseq idx.2.2) (q - p)).homNorm := by
        simpa [dist_zero_right] using (lipschitzWith_proj_orthCompl hW).dist_le_mul
          (g q - g p - evalParabolicDiff V (Λseq idx.2.2) (q - p)) 0
      have hpos : 0 < (q' - p').homNorm := homNorm_pos.2 (sub_ne_zero.2 hqp')
      calc (proj (orthCompl W)
              (g q - g p - evalParabolicDiff V (Λseq idx.2.2) (q - p))).homNorm
          ≤ ε * (q - p).homNorm := hlip_W.trans herr
        _ ≤ ε * (q' - p').homNorm := mul_le_mul_of_nonneg_left hqp_le_q'p' hε.le
        _ < s * (q' - p').homNorm := mul_lt_mul_of_pos_right (half_lt_self hs0) hpos
    obtain ⟨_, _, B, h, hh, hG_eq⟩ := isLipschitzGraphOver_iff.1
      (isLipschitzGraphOver_of_subset_parabolicCone hW hs0 hs1 hcone)
    exact ⟨W, hPW, isLipschitzGraphOver_iff.2 ⟨hL, hW, B, h, hh.mono_const hsL, hG_eq⟩⟩
  · rintro p' hp'
    obtain ⟨p, hpA, hpp'⟩ := mem_parabolicGraph.1 hp'
    obtain ⟨Lp, hLp⟩ := parabolicDifferentiableWithinAt_iff.1 (hdiff p hpA)
    have hev := (hasParabolicDerivWithinAt_iff.1 hLp).eventually (gt_mem_nhds (half_pos hε))
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.1 hev
    obtain ⟨i, hi⟩ := exists_nat_one_div_lt hδ_pos
    obtain ⟨j, hj⟩ := Metric.mem_closure_range_iff.1 (hc_dense p)
      (1 / (2 * ((i : ℝ) + 1))) (by positivity)
    obtain ⟨k, hk⟩ := Metric.mem_closure_range_iff.1 (hΛ_dense Lp) (ε / 2) (half_pos hε)
    refine mem_sUnion.2 ⟨parabolicGraph (piece (i, j, k)) g, ⟨(i, j, k), rfl⟩,
      mem_parabolicGraph.2 ⟨p, ⟨⟨hpA, mem_ball.2 hj⟩, fun q hqA hqp_lt ↦ ?_⟩, hpp'⟩⟩
    by_cases hqp : q = p
    · subst hqp; simp
    · have hq_in : q ∈ ball p δ ∩ (A \ {p}) :=
        ⟨mem_ball.2 (hqp_lt.trans hi), hqA, hqp⟩
      have h1 : (g q - g p - evalParabolicDiff V Lp (q - p)).homNorm / (q - p).homNorm < ε / 2 :=
        hδ hq_in
      have hpos : 0 < (q - p).homNorm := homNorm_pos.2 (sub_ne_zero.2 hqp)
      have h1' : (g q - g p - evalParabolicDiff V Lp (q - p)).homNorm ≤
          (ε / 2) * (q - p).homNorm := ((div_lt_iff₀ hpos).1 h1).le
      have h2' : (evalParabolicDiff V Lp (q - p) -
          evalParabolicDiff V (Λseq k) (q - p)).homNorm ≤ (ε / 2) * (q - p).homNorm := by
        refine (homNorm_evalParabolicDiff_sub_le V Lp (Λseq k) (q - p)).trans ?_
        rw [← dist_eq_norm]
        exact mul_le_mul_of_nonneg_right hk.le hpos.le
      have hsum_eq : g q - g p - evalParabolicDiff V (Λseq k) (q - p) =
          (g q - g p - evalParabolicDiff V Lp (q - p)) +
          (evalParabolicDiff V Lp (q - p) - evalParabolicDiff V (Λseq k) (q - p)) := by abel
      rw [hsum_eq]
      exact (homNorm_add_le _ _).trans (by linarith)

/-- **Lemma 5.4 (`\label{difflm}`, `main.tex` lines 717–741)**: if $V \in P(n, m)$,
$A \subseteq V$, $g(A) \subseteq V^\perp$, and $g$ is parabolically differentiable within $A$ at
every point of $A$, then $G_g$ is LG $m$-rectifiable. -/
theorem isLGRectifiable_parabolicGraph_of_parabolicDifferentiableWithinAt
    {V : Submodule ℝ (ParabolicSpace n)} (hV : IsHomogeneousPlane n m V)
    {A : Set (ParabolicSpace n)} (hAV : A ⊆ (V : Set (ParabolicSpace n)))
    {g : ParabolicSpace n → ParabolicSpace n} (hgO : ∀ p ∈ A, g p ∈ orthCompl V)
    (hdiff : ∀ p ∈ A, ParabolicDifferentiableWithinAt V g A p) :
    IsLGRectifiable n m (parabolicGraph A g) :=
  isLGRectifiable_iff.2 fun L hL ↦ by
    obtain ⟨S, hS_cnt, hS_G, hS_sub⟩ :=
      exists_pred_graph_cover_of_parabolicDifferentiableWithinAt (fun h ↦ h)
        (fun h Λ ↦ h.elim (fun hh ↦ Or.inl (isHorizontalPlane_tiltSubmodule hh Λ))
          (fun hv ↦ Or.inr (isVerticalPlane_tiltSubmodule hv Λ)))
        hV hAV hgO hdiff hL
    refine isParabolicLipRectifiableWith_iff.2 ⟨hL, S, hS_cnt, fun G hGS ↦ ?_, ?_⟩
    · obtain ⟨W, _, hWG⟩ := hS_G G hGS
      exact isLipschitzGraphWith_iff.2 ⟨W, hWG⟩
    · rw [sdiff_eq_empty.2 hS_sub, measure_empty]

/-- Horizontal refinement of Lemma 5.4 (`\label{difflm}`): if $V \in H(n, m)$ and
$g : A \to V^\perp$ is parabolically differentiable on $A \subseteq V$, then $G_g$ is horizontally
LG $m$-rectifiable. -/
theorem isHorizontallyLGRectifiable_parabolicGraph_of_parabolicDifferentiableWithinAt
    {V : Submodule ℝ (ParabolicSpace n)} (hV : IsHorizontalPlane n m V)
    {A : Set (ParabolicSpace n)} (hAV : A ⊆ (V : Set (ParabolicSpace n)))
    {g : ParabolicSpace n → ParabolicSpace n} (hgO : ∀ p ∈ A, g p ∈ orthCompl V)
    (hdiff : ∀ p ∈ A, ParabolicDifferentiableWithinAt V g A p) :
    IsHorizontallyLGRectifiable n m (parabolicGraph A g) :=
  isHorizontallyLGRectifiable_iff.2 fun L hL ↦ by
    obtain ⟨S, hS_cnt, hS_G, hS_sub⟩ :=
      exists_pred_graph_cover_of_parabolicDifferentiableWithinAt Or.inl
        (fun hh Λ ↦ isHorizontalPlane_tiltSubmodule hh Λ) hV hAV hgO hdiff hL
    refine ⟨S, hS_cnt, fun G hGS ↦ ?_, ?_⟩
    · obtain ⟨W, hhW, hWG⟩ := hS_G G hGS
      obtain ⟨_, _, B, h, hh, hG_eq⟩ := isLipschitzGraphOver_iff.1 hWG
      exact isHorizontalLipschitzGraphWith_iff.2 ⟨hL, W, hhW, B, h, hh, hG_eq⟩
    · rw [sdiff_eq_empty.2 hS_sub, measure_empty]

/-- Vertical refinement of Lemma 5.4 (`\label{difflm}`): if $V \in V(n, m)$ and $g : A \to V^\perp$
is parabolically differentiable on $A \subseteq V$, then $G_g$ is vertically LG
$m$-rectifiable. -/
theorem isVerticallyLGRectifiable_parabolicGraph_of_parabolicDifferentiableWithinAt
    {V : Submodule ℝ (ParabolicSpace n)} (hV : IsVerticalPlane n m V)
    {A : Set (ParabolicSpace n)} (hAV : A ⊆ (V : Set (ParabolicSpace n)))
    {g : ParabolicSpace n → ParabolicSpace n} (hgO : ∀ p ∈ A, g p ∈ orthCompl V)
    (hdiff : ∀ p ∈ A, ParabolicDifferentiableWithinAt V g A p) :
    IsVerticallyLGRectifiable n m (parabolicGraph A g) :=
  isVerticallyLGRectifiable_iff.2 fun L hL ↦ by
    obtain ⟨S, hS_cnt, hS_G, hS_sub⟩ :=
      exists_pred_graph_cover_of_parabolicDifferentiableWithinAt Or.inr
        (fun hv Λ ↦ isVerticalPlane_tiltSubmodule hv Λ) hV hAV hgO hdiff hL
    refine ⟨S, hS_cnt, fun G hGS ↦ ?_, ?_⟩
    · obtain ⟨W, hvW, hWG⟩ := hS_G G hGS
      obtain ⟨_, _, B, h, hh, hG_eq⟩ := isLipschitzGraphOver_iff.1 hWG
      exact isVerticalLipschitzGraphWith_iff.2 ⟨hL, W, hvW, B, h, hh, hG_eq⟩
    · rw [sdiff_eq_empty.2 hS_sub, measure_empty]

/-- Every $C^1G$ $m$-rectifiable set is LG $m$-rectifiable (`(1) ⇒ (2)` of Theorem 1.1). -/
theorem IsC1GRectifiable.isLGRectifiable {E : Set (ParabolicSpace n)}
    (hE : IsC1GRectifiable n m E) : IsLGRectifiable n m E := by
  obtain ⟨S, hS_cnt, hS_G, hS_cov⟩ := isC1GRectifiable_iff.1 hE
  have : Countable S := hS_cnt.to_subtype
  have hU_lg : IsLGRectifiable n m (⋃ G : S, G.1) :=
    IsLGRectifiable.iUnion fun G ↦ by
      obtain ⟨V, hVG⟩ := isParabolicC1Graph_iff.1 (hS_G G.1 G.2)
      obtain ⟨hV, A, g, hg, hG_eq⟩ := isParabolicC1GraphOver_iff.1 hVG
      obtain ⟨hAV, hgO, Λ, _, hderiv⟩ := isParabolicC1GraphFun_iff.1 hg
      rw [hG_eq]
      exact isLGRectifiable_parabolicGraph_of_parabolicDifferentiableWithinAt hV hAV hgO
        fun p hp ↦ parabolicDifferentiableWithinAt_iff.2 ⟨Λ p, hderiv p hp⟩
  rw [← sUnion_eq_iUnion] at hU_lg
  have hnull_lg : IsLGRectifiable n m (E \ ⋃₀ S) :=
    isLGRectifiable_iff.2 fun L hL ↦ isParabolicLipRectifiableWith_iff.2
      ⟨hL, ∅, countable_empty, fun _ h ↦ h.elim, by simpa using hS_cov⟩
  refine (isLGRectifiable_iff.2 fun L hL ↦
    ((isLGRectifiable_iff.1 hU_lg) L hL).union ((isLGRectifiable_iff.1 hnull_lg) L hL)).mono ?_
  intro p hpE
  by_cases hpS : p ∈ ⋃₀ S
  · exact Or.inl hpS
  · exact Or.inr ⟨hpE, hpS⟩

/-- Every horizontally $C^1G$ $m$-rectifiable set is horizontally LG $m$-rectifiable. -/
theorem IsHorizontallyC1GRectifiable.isHorizontallyLGRectifiable {E : Set (ParabolicSpace n)}
    (hE : IsHorizontallyC1GRectifiable n m E) : IsHorizontallyLGRectifiable n m E := by
  obtain ⟨S, hS_cnt, hS_G, hS_cov⟩ := isHorizontallyC1GRectifiable_iff.1 hE
  have : Countable S := hS_cnt.to_subtype
  have hU : IsHorizontallyLGRectifiable n m (⋃ G : S, G.1) :=
    IsHorizontallyLGRectifiable.iUnion fun G ↦ by
      obtain ⟨V, hhV, A, g, hg, hG_eq⟩ := isHorizontalParabolicC1Graph_iff.1 (hS_G G.1 G.2)
      obtain ⟨hAV, hgO, Λ, _, hderiv⟩ := isParabolicC1GraphFun_iff.1 hg
      rw [hG_eq]
      exact isHorizontallyLGRectifiable_parabolicGraph_of_parabolicDifferentiableWithinAt
        hhV hAV hgO fun p hp ↦ parabolicDifferentiableWithinAt_iff.2 ⟨Λ p, hderiv p hp⟩
  rw [← sUnion_eq_iUnion] at hU
  exact isHorizontallyLGRectifiable_iff.2 fun L hL ↦ by
    obtain ⟨S', hS'_cnt, hS'_G, hS'_cov⟩ := isHorizontallyLGRectifiable_iff.1 hU L hL
    refine ⟨S', hS'_cnt, hS'_G, measure_mono_null (fun p ⟨hpE, hpS'⟩ ↦ ?_)
      (measure_union_null hS_cov hS'_cov)⟩
    by_cases hpS : p ∈ ⋃₀ S
    · exact Or.inr ⟨hpS, hpS'⟩
    · exact Or.inl ⟨hpE, hpS⟩

/-- Every vertically $C^1G$ $m$-rectifiable set is vertically LG $m$-rectifiable. -/
theorem IsVerticallyC1GRectifiable.isVerticallyLGRectifiable {E : Set (ParabolicSpace n)}
    (hE : IsVerticallyC1GRectifiable n m E) : IsVerticallyLGRectifiable n m E := by
  obtain ⟨S, hS_cnt, hS_G, hS_cov⟩ := isVerticallyC1GRectifiable_iff.1 hE
  have : Countable S := hS_cnt.to_subtype
  have hU : ∀ G : S, IsVerticallyLGRectifiable n m G.1 := fun G ↦ by
    obtain ⟨V, hvV, A, g, hg, hG_eq⟩ := isVerticalParabolicC1Graph_iff.1 (hS_G G.1 G.2)
    obtain ⟨hAV, hgO, Λ, _, hderiv⟩ := isParabolicC1GraphFun_iff.1 hg
    rw [hG_eq]
    exact isVerticallyLGRectifiable_parabolicGraph_of_parabolicDifferentiableWithinAt
      hvV hAV hgO fun p hp ↦ parabolicDifferentiableWithinAt_iff.2 ⟨Λ p, hderiv p hp⟩
  exact isVerticallyLGRectifiable_iff.2 fun L hL ↦ by
    choose T hT_cnt hT_G hT_cov using fun G : S ↦ isVerticallyLGRectifiable_iff.1 (hU G) L hL
    refine ⟨⋃ G : S, T G, countable_iUnion hT_cnt, ?_, ?_⟩
    · rintro H hH; obtain ⟨G, hHG⟩ := mem_iUnion.1 hH; exact hT_G G H hHG
    · refine measure_mono_null (fun p ⟨hpE, hpU⟩ ↦ ?_)
        (measure_union_null hS_cov (measure_iUnion_null hT_cov))
      by_cases hpS : p ∈ ⋃₀ S
      · obtain ⟨G, hGS, hpG⟩ := mem_sUnion.1 hpS
        exact Or.inr (mem_iUnion.2 ⟨⟨G, hGS⟩, hpG, fun hpT ↦
          hpU (mem_sUnion.2 ⟨_, mem_iUnion.2 ⟨⟨G, hGS⟩, hpT.choose_spec.1⟩, hpT.choose_spec.2⟩)⟩)
      · exact Or.inl ⟨hpE, hpS⟩

end Lemma54

/-! ### 2. Theorem 5.2 (`\label{diffthm}`): Rademacher Theorem on LG Rectifiable Graphs -/

section Theorem52
variable {n m : ℕ}

/-- Restriction of a parabolic $L$-Lipschitz graph map to a subset $B \subseteq A$. -/
theorem IsParabolicLipschitzGraphFun.mono {V : Submodule ℝ (ParabolicSpace n)} {L : ℝ}
    {A B : Set (ParabolicSpace n)} {g : ParabolicSpace n → ParabolicSpace n}
    (hg : IsParabolicLipschitzGraphFun V L A g) (hBA : B ⊆ A) :
    IsParabolicLipschitzGraphFun V L B g := by
  obtain ⟨hAV, hgO, hgLip⟩ := isParabolicLipschitzGraphFun_iff.1 hg
  exact isParabolicLipschitzGraphFun_iff.2 ⟨hBA.trans hAV, fun p hp ↦ hgO p (hBA hp),
    fun p hp q hq ↦ hgLip p (hBA hp) q (hBA hq)⟩

private lemma nullMeasurableSet_parabolicGraph
    {V : Submodule ℝ (ParabolicSpace n)} (hV : IsHomogeneousPlane n m V) {L : ℝ} (hL : 0 ≤ L)
    {A : Set (ParabolicSpace n)} (hA_meas : NullMeasurableSet A μH[(m : ℝ)])
    {g : ParabolicSpace n → ParabolicSpace n} (hg : IsParabolicLipschitzGraphFun V L A g) :
    NullMeasurableSet (parabolicGraph A g) μH[(m : ℝ)] := by
  obtain ⟨g', heqOn, hg', _, hclG'⟩ :=
    exists_isClosed_extension_of_isParabolicLipschitzGraphFun hL hg
  let G' : Set (ParabolicSpace n) := parabolicGraph (closure A) g'
  let B₀ : Set (ParabolicSpace n) := toMeasurable μH[(m : ℝ)] A
  let B : Set (ParabolicSpace n) := B₀ ∩ closure A
  have hB_meas : MeasurableSet B :=
    (measurableSet_toMeasurable _ _).inter isClosed_closure.measurableSet
  have hAB_null : μH[(m : ℝ)] (A \ B) = 0 := by
    have hsub : A \ B ⊆ A \ B₀ :=
      fun p ⟨hpA, hpB⟩ ↦ ⟨hpA, fun hpB₀ ↦ hpB ⟨hpB₀, subset_closure hpA⟩⟩
    exact measure_mono_null hsub (ae_eq_set.1 hA_meas.toMeasurable_ae_eq.symm).1
  have hBA_null : μH[(m : ℝ)] (B \ A) = 0 := by
    have hsub : B \ A ⊆ B₀ \ A := fun _ ⟨hpB, hpA⟩ ↦ ⟨hpB.1, hpA⟩
    exact measure_mono_null hsub (ae_eq_set.1 hA_meas.toMeasurable_ae_eq).1
  let M : Set (ParabolicSpace n) := G' ∩ (proj V ⁻¹' B)
  have hM_meas : MeasurableSet M :=
    hclG'.measurableSet.inter (hB_meas.preimage (proj V).continuous.measurable)
  have hM_eq : M = parabolicGraph B g' := by
    ext q
    refine ⟨fun ⟨hqG', hqB⟩ ↦ ?_, fun hq ↦ ?_⟩
    · obtain ⟨x, hxcl, hxq⟩ := mem_parabolicGraph.1 hqG'
      have hxproj : proj V q = x := by rw [← hxq, ← graphMap_apply, (hg'.proj_graphMap hxcl).1]
      exact mem_parabolicGraph.2 ⟨x, hxproj ▸ mem_preimage.1 hqB, hxq⟩
    · obtain ⟨x, hxB, hxq⟩ := mem_parabolicGraph.1 hq
      refine ⟨mem_parabolicGraph.2 ⟨x, hxB.2, hxq⟩, mem_preimage.2 ?_⟩
      rw [← hxq, ← graphMap_apply, (hg'.proj_graphMap hxB.2).1]
      exact hxB
  have hGA_eq : parabolicGraph A g = parabolicGraph A g' := by
    ext q; simp only [mem_parabolicGraph]
    exact ⟨fun ⟨x, hxA, hxq⟩ ↦ ⟨x, hxA, by rw [heqOn hxA, hxq]⟩,
      fun ⟨x, hxA, hxq⟩ ↦ ⟨x, hxA, by rw [← heqOn hxA, hxq]⟩⟩
  have hsdiff1 : μH[(m : ℝ)] (parabolicGraph A g \ M) = 0 := by
    rw [hGA_eq, hM_eq]
    have hsub : parabolicGraph A g' \ parabolicGraph B g' ⊆ parabolicGraph (A \ B) g' := by
      rintro q ⟨hqA, hqB⟩
      obtain ⟨x, hxA, hxq⟩ := mem_parabolicGraph.1 hqA
      exact mem_parabolicGraph.2 ⟨x, ⟨hxA, fun hxB ↦ hqB (mem_parabolicGraph.2 ⟨x, hxB, hxq⟩)⟩, hxq⟩
    have hle := (measure_mono hsub).trans
      (hausdorffMeasure_parabolicGraph_le (B := A \ B) hV hg'
        (fun _ hx ↦ subset_closure hx.1))
    rw [hAB_null, mul_zero] at hle
    exact nonpos_iff_eq_zero.1 hle
  have hsdiff2 : μH[(m : ℝ)] (M \ parabolicGraph A g) = 0 := by
    rw [hGA_eq, hM_eq]
    have hsub : parabolicGraph B g' \ parabolicGraph A g' ⊆ parabolicGraph (B \ A) g' := by
      rintro q ⟨hqB, hqA⟩
      obtain ⟨x, hxB, hxq⟩ := mem_parabolicGraph.1 hqB
      exact mem_parabolicGraph.2 ⟨x, ⟨hxB, fun hxA ↦ hqA (mem_parabolicGraph.2 ⟨x, hxA, hxq⟩)⟩, hxq⟩
    have hle := (measure_mono hsub).trans
      (hausdorffMeasure_parabolicGraph_le (B := B \ A) hV hg' (fun _ hx ↦ hx.1.2))
    rw [hBA_null, mul_zero] at hle
    exact nonpos_iff_eq_zero.1 hle
  exact hM_meas.nullMeasurableSet.congr (ae_eq_set.2 ⟨hsdiff2, hsdiff1⟩)

private lemma finrank_spatialSubmodule_of_isVerticalPlane {V : Submodule ℝ (ParabolicSpace n)}
    (hvV : IsVerticalPlane n m V) : finrank ℝ (spatialSubmodule V) = m - 2 := by
  let V₀ : Submodule ℝ (ParabolicSpace n) := (spatialSubmodule V).map (inlLM n)
  let e₀ : spatialSubmodule V ≃ₗ[ℝ] V₀ :=
    LinearEquiv.ofBijective
      ((inlLM n).restrict (p := spatialSubmodule V) (q := V₀) fun x hx ↦ ⟨x, hx, rfl⟩)
      ⟨fun x y h ↦ Subtype.ext (congrArg ParabolicSpace.x (congrArg Subtype.val h)),
       fun ⟨_, x, hx, hxu⟩ ↦ ⟨⟨x, hx⟩, Subtype.ext hxu⟩⟩
  have hdim_V₀ : finrank ℝ V₀ = finrank ℝ (spatialSubmodule V) := e₀.finrank_eq.symm
  have hV₀H : V₀ ≤ horizontalHyperplane n := by
    rintro _ ⟨x, _, rfl⟩; exact inlLM_mem_horizontalHyperplane x
  have hinf : V₀ ⊓ verticalAxis n = ⊥ :=
    eq_bot_iff.2 ((inf_le_inf_right _ hV₀H).trans (inf_horizontalHyperplane_verticalAxis n).le)
  have hsup_eq : V₀ ⊔ verticalAxis n = V := by
    refine le_antisymm (sup_le (by rintro _ ⟨x, hx, rfl⟩; exact hx) hvV.2.2.1) fun p hp ↦ ?_
    have hxV : inlLM n p.x ∈ V := by
      rw [show inlLM n p.x = p - inrLM n p.t by ext <;> simp]
      exact V.sub_mem hp (hvV.2.2.1 (inrLM_mem_verticalAxis p.t))
    have hsplit : p = inlLM n p.x + inrLM n p.t := by ext <;> simp
    rw [hsplit]
    exact Submodule.add_mem_sup ⟨p.x, hxV, rfl⟩ (inrLM_mem_verticalAxis p.t)
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq V₀ (verticalAxis n)
  rw [hsup_eq, hinf, finrank_bot, add_zero, hdim_V₀, finrank_verticalAxis, hvV.2.2.2] at hsum
  have hm2 := hvV.1
  omega

private lemma exists_tiltSubmodule_of_cone_bound
    {V W : Submodule ℝ (ParabolicSpace n)} (hvV : IsVerticalPlane n m V) {L : ℝ} (hL : 0 ≤ L)
    (hW : IsHomogeneousPlane n m W)
    (hcone : ∀ w ∈ W, (proj (orthCompl V) w).homNorm ≤ L * (proj V w).homNorm) :
    ∃ Λ₀ : spatialSubmodule V →L[ℝ] spatialSubmodule (orthCompl V),
      tiltSubmodule V Λ₀ = W ∧
      ∀ v ∈ orthCompl V,
        v.homNorm ≤ (1 + √(1 + L ^ 2)) * (proj (orthCompl W) v).homNorm := by
  let π : spatialSubmodule W →ₗ[ℝ] spatialSubmodule V :=
    ((spatialSubmodule V).orthogonalProjectionOnto.toLinearMap).comp (spatialSubmodule W).subtype
  have hπ_inj : Function.Injective π := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro y hy
    have hstar0 : (spatialSubmodule V).starProjection y.1 = 0 := congrArg Subtype.val hy
    let w : ParabolicSpace n := inlLM n y.1
    have hwW : w ∈ W := y.2
    have hprojV0 : proj V w = 0 := by
      rw [proj_apply_of_verticalAxis_le hvV.2.2.1]
      ext <;> simp [w, hstar0]
    have hprojO0 : proj (orthCompl V) w = 0 := by
      have hle := hcone w hwW
      rw [hprojV0, homNorm_zero, mul_zero] at hle
      exact homNorm_eq_zero.1 (le_antisymm hle (homNorm_nonneg _))
    have hw0 : w = 0 := by
      rw [← proj_add_proj_orthCompl V w, hprojV0, hprojO0, add_zero]
    exact Subtype.ext (congrArg ParabolicSpace.x hw0)
  have hdim_le : finrank ℝ (spatialSubmodule W) ≤ finrank ℝ (spatialSubmodule V) :=
    LinearMap.finrank_le_finrank_of_injective hπ_inj
  have hvW : IsVerticalPlane n m W := by
    rcases hW with hhW | hvW
    · exfalso
      rw [finrank_spatialSubmodule_of_le_horizontal hhW.2.2.1, hhW.2.2.2,
        finrank_spatialSubmodule_of_isVerticalPlane hvV] at hdim_le
      have := hvV.1; omega
    · exact hvW
  have hdim_eq : finrank ℝ (spatialSubmodule W) = finrank ℝ (spatialSubmodule V) := by
    rw [finrank_spatialSubmodule_of_isVerticalPlane hvW,
      finrank_spatialSubmodule_of_isVerticalPlane hvV]
  have hπ_bij : Function.Bijective π :=
    ⟨hπ_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_eq).1 hπ_inj⟩
  let e : spatialSubmodule W ≃L[ℝ] spatialSubmodule V :=
    (LinearEquiv.ofBijective π hπ_bij).toContinuousLinearEquiv
  let Λ₀ : spatialSubmodule V →L[ℝ] spatialSubmodule (orthCompl V) :=
    (spatialSubmodule (orthCompl V)).orthogonalProjectionOnto.comp
      ((spatialSubmodule W).subtypeL.comp e.symm.toContinuousLinearMap)
  have hOH : orthCompl V ≤ horizontalHyperplane n := by
    simpa only [orthCompl_verticalAxis] using orthCompl_anti hvV.2.2.1
  have hsp_orth : spatialSubmodule (orthCompl V) = (spatialSubmodule V)ᗮ := by
    ext x; rw [mem_spatialSubmodule, mem_orthCompl_iff, Submodule.mem_orthogonal']
    refine ⟨fun hx z hz ↦ by simpa [real_inner_comm] using hx (inlLM n z) hz, fun hx q hq ↦ ?_⟩
    have hqx : q.x ∈ spatialSubmodule V := by
      rw [mem_spatialSubmodule, show inlLM n q.x = q - inrLM n q.t by ext <;> simp]
      exact V.sub_mem hq (hvV.2.2.1 (inrLM_mem_verticalAxis q.t))
    simpa [real_inner_comm] using hx q.x hqx
  have htilt_le : tiltSubmodule V Λ₀ ≤ W := by
    rintro _ ⟨u, huV, rfl⟩
    have hux : u.x ∈ spatialSubmodule V := by
      rw [mem_spatialSubmodule, show inlLM n u.x = u - inrLM n u.t by ext <;> simp]
      exact V.sub_mem huV (hvV.2.2.1 (inrLM_mem_verticalAxis u.t))
    let y : spatialSubmodule W := e.symm ⟨u.x, hux⟩
    have hπy : π y = ⟨u.x, hux⟩ := e.apply_symm_apply ⟨u.x, hux⟩
    have hstar_y : (spatialSubmodule V).starProjection y.1 = u.x := congrArg Subtype.val hπy
    have horth_u : (spatialSubmodule V).orthogonalProjectionOnto u.x = ⟨u.x, hux⟩ :=
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨u.x, hux⟩
    have hΛ_val : ((Λ₀ ((spatialSubmodule V).orthogonalProjectionOnto u.x)) :
        EuclideanSpace ℝ (Fin n)) = y.1 - u.x := by
      rw [horth_u]
      change ((spatialSubmodule (orthCompl V)).starProjection y.1 : EuclideanSpace ℝ (Fin n)) =
        y.1 - u.x
      rw [hsp_orth, Submodule.starProjection_orthogonal_val, hstar_y]
    have hsum_eq :
        ((LinearMap.id : ParabolicSpace n →ₗ[ℝ] ParabolicSpace n) + evalParabolicDiff V Λ₀) u =
          inlLM n y.1 + inrLM n u.t := by
      rw [LinearMap.add_apply, LinearMap.id_apply]
      ext
      · simp [evalParabolicDiff_x, hΛ_val]
      · simp [evalParabolicDiff_t]
    rw [hsum_eq]
    exact W.add_mem y.2 (hvW.2.2.1 (inrLM_mem_verticalAxis u.t))
  have htilt_eq : tiltSubmodule V Λ₀ = W :=
    Submodule.eq_of_le_of_finrank_eq htilt_le
      ((isVerticalPlane_tiltSubmodule hvV Λ₀).2.2.2.trans hvW.2.2.2.symm)
  refine ⟨Λ₀, htilt_eq, fun v hv ↦ ?_⟩
  obtain ⟨w, hw_def⟩ : ∃ w : ParabolicSpace n, w = proj W v := ⟨_, rfl⟩
  obtain ⟨u, hu_def⟩ : ∃ u : ParabolicSpace n, u = proj (orthCompl W) v := ⟨_, rfl⟩
  have hwW : w ∈ W := hw_def ▸ proj_mem W v
  have hwu : w + u = v := by rw [hw_def, hu_def]; exact proj_add_proj_orthCompl W v
  have hprojVv : proj V v = 0 := proj_eq_zero_iff.2 hv
  have hprojVw : proj V w = -proj V u := by
    have := congrArg (proj V) hwu
    rw [map_add, hprojVv] at this
    exact eq_neg_of_add_eq_zero_left this
  have hVw_le : (proj V w).homNorm ≤ u.homNorm := by
    rw [hprojVw, homNorm_neg]
    have hl := (lipschitzWith_proj (Or.inr hvV)).dist_le_mul u 0
    rwa [map_zero, dist_zero_right, dist_zero_right, NNReal.coe_one, one_mul] at hl
  have hOw_le : (proj (orthCompl V) w).homNorm ≤ L * u.homNorm :=
    (hcone w hwW).trans (mul_le_mul_of_nonneg_left hVw_le hL)
  have hw_le : w.homNorm ≤ √(1 + L ^ 2) * u.homNorm := by
    have hpyth := homNorm_sq_eq_proj_add_orthCompl (Or.inr hvV) w
    have hsq1 : (proj V w).homNorm ^ 2 ≤ u.homNorm ^ 2 :=
      pow_le_pow_left₀ (homNorm_nonneg _) hVw_le 2
    have hsq2 : (proj (orthCompl V) w).homNorm ^ 2 ≤ (L * u.homNorm) ^ 2 :=
      pow_le_pow_left₀ (homNorm_nonneg _) hOw_le 2
    have hsq : w.homNorm ^ 2 ≤ (√(1 + L ^ 2) * u.homNorm) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; nlinarith
    rw [← Real.sqrt_sq (homNorm_nonneg w),
      ← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (homNorm_nonneg u))]
    exact Real.sqrt_le_sqrt hsq
  calc v.homNorm
      = (w + u).homNorm := by rw [hwu]
    _ ≤ w.homNorm + u.homNorm := homNorm_add_le w u
    _ ≤ √(1 + L ^ 2) * u.homNorm + u.homNorm := add_le_add hw_le le_rfl
    _ = (1 + √(1 + L ^ 2)) * (proj (orthCompl W) v).homNorm := by rw [← hu_def]; ring

private lemma support_hausdorffMeasure_restrict_plane_subset
    {W : Submodule ℝ (ParabolicSpace n)} (hW : IsHomogeneousPlane n m W) :
    (W : Set (ParabolicSpace n)) ⊆ Measure.support (μH[(m : ℝ)].restrict (W : Set _)) := by
  intro w hwW
  rw [Measure.mem_support_iff_forall]
  intro U hU
  obtain ⟨δ, hδ_pos, hδU⟩ := Metric.mem_nhds_iff.1 hU
  have hsub : closedBall w (δ / 2) ⊆ U :=
    (closedBall_subset_ball (half_lt_self hδ_pos)).trans hδU
  calc (0 : ℝ≥0∞)
      < ENNReal.ofReal (planeBallConst W m * (δ / 2) ^ m) :=
        ENNReal.ofReal_pos.2 (mul_pos (planeBallConst_pos hW) (pow_pos (half_pos hδ_pos) m))
    _ = μH[(m : ℝ)] ((W : Set (ParabolicSpace n)) ∩ closedBall w (δ / 2)) :=
        (hausdorffMeasure_inter_closedBall_eq hW hwW (half_pos hδ_pos)).symm
    _ = (μH[(m : ℝ)].restrict (W : Set _)) (closedBall w (δ / 2)) := by
        rw [Measure.restrict_apply measurableSet_closedBall, inter_comm]
    _ ≤ (μH[(m : ℝ)].restrict (W : Set _)) U := measure_mono hsub

private lemma cone_bound_on_plane_of_tangent_ray
    {V W : Submodule ℝ (ParabolicSpace n)} (hV : IsHomogeneousPlane n m V)
    (hW : IsHomogeneousPlane n m W) {L : ℝ}
    {A : Set (ParabolicSpace n)} {g : ParabolicSpace n → ParabolicSpace n}
    (hg : IsParabolicLipschitzGraphFun V L A g) {p : ParabolicSpace n} (hpA : p ∈ A)
    {c : ℝ≥0} (hc : 0 < c)
    (hmem : c • μH[(m : ℝ)].restrict (W : Set _) ∈
      tangentMeasures (μH[(m : ℝ)].restrict (parabolicGraph A g)) (graphMap g p)) :
    ∀ w ∈ W, (proj (orthCompl V) w).homNorm ≤ L * (proj V w).homNorm := by
  obtain ⟨hAV, hgO, hgLip⟩ := isParabolicLipschitzGraphFun_iff.1 hg
  let a : ParabolicSpace n := graphMap g p
  let G : Set (ParabolicSpace n) := parabolicGraph A g
  let μG : Measure (ParabolicSpace n) := μH[(m : ℝ)].restrict G
  rcases hmem with ⟨_, hνloc, cs, rs, _, hrs_pos, _, hv⟩
  let ν : Measure (ParabolicSpace n) := c • μH[(m : ℝ)].restrict (W : Set _)
  have : IsLocallyFiniteMeasure ν := hνloc
  have : ∀ i, IsLocallyFiniteMeasure (cs i • Measure.map (blowUp a (rs i)) μG) := fun i ↦ by
    have : IsLocallyFiniteMeasure μG := isLocallyFiniteMeasure_restrict_of_isLipschitzGraph
      (isLipschitzGraph_iff.2 ⟨max L 1, isLipschitzGraphWith_iff.2 ⟨V, isLipschitzGraphOver_iff.2
        ⟨lt_of_lt_of_le zero_lt_one (le_max_right L 1), hV, A, g,
          hg.mono_const (le_max_left L 1), rfl⟩⟩⟩)
    have := isLocallyFiniteMeasure_map_blowUp μG a (hrs_pos i).ne'
    infer_instance
  let U : Set (ParabolicSpace n) :=
    {z : ParabolicSpace n | L * (proj V z).homNorm < (proj (orthCompl V) z).homNorm}
  have hU_open : IsOpen U :=
    isOpen_lt (continuous_const.mul (continuous_homNorm.comp (proj V).continuous))
      (continuous_homNorm.comp (proj (orthCompl V)).continuous)
  have hU_zero : ∀ i, (cs i • Measure.map (blowUp a (rs i)) μG) U = 0 := fun i ↦ by
    rw [smul_apply, ENNReal.smul_def, smul_eq_mul,
      Measure.map_apply (continuous_blowUp a (rs i)).measurable hU_open.measurableSet,
      Measure.restrict_apply ((continuous_blowUp a (rs i)).measurable hU_open.measurableSet)]
    have hemp : blowUp a (rs i) ⁻¹' U ∩ G = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      rintro z ⟨hzU, hzG⟩
      obtain ⟨q, hqA, hqz⟩ := mem_parabolicGraph.1 hzG
      have hz_diff : z - a = (q - p) + (g q - g p) := by
        rw [← hqz, show a = p + g p from graphMap_apply g p]; abel
      have hprojV : proj V (blowUp a (rs i) z) = dilate (rs i)⁻¹ (q - p) := by
        rw [blowUp_def, proj_dilate_of_isHomogeneousPlane hV, hz_diff, map_add,
          proj_eq_self_iff.2 (V.sub_mem (hAV hqA) (hAV hpA)),
          proj_eq_zero_iff.2 ((orthCompl V).sub_mem (hgO q hqA) (hgO p hpA)), add_zero]
      have hprojO : proj (orthCompl V) (blowUp a (rs i) z) = dilate (rs i)⁻¹ (g q - g p) := by
        rw [blowUp_def, proj_dilate_of_isHomogeneousPlane hV.orthCompl, hz_diff, map_add,
          proj_eq_zero_iff.2 (by rw [orthCompl_orthCompl]; exact V.sub_mem (hAV hqA) (hAV hpA)),
          zero_add, proj_eq_self_iff.2 ((orthCompl V).sub_mem (hgO q hqA) (hgO p hpA))]
      have hlt : L * (proj V (blowUp a (rs i) z)).homNorm <
          (proj (orthCompl V) (blowUp a (rs i) z)).homNorm := hzU
      rw [hprojV, hprojO, homNorm_dilate (inv_nonneg.2 (hrs_pos i).le),
        homNorm_dilate (inv_nonneg.2 (hrs_pos i).le), ← dist_eq, ← dist_eq] at hlt
      have hle : (rs i)⁻¹ * dist (g q) (g p) ≤ L * ((rs i)⁻¹ * dist q p) := by
        have := mul_le_mul_of_nonneg_left (hgLip q hqA p hpA) (inv_nonneg.2 (hrs_pos i).le)
        linarith
      exact hlt.not_ge hle
    rw [hemp, measure_empty, mul_zero]
  have hνU0 : ν U = 0 := by
    have hle : ν U ≤ liminf (fun i ↦ (cs i • Measure.map (blowUp a (rs i)) μG) U) atTop :=
      hv.measure_isOpen_le_liminf hU_open
    simp_rw [hU_zero, liminf_const] at hle
    exact nonpos_iff_eq_zero.1 hle
  have hWU0 : (μH[(m : ℝ)].restrict (W : Set _)) U = 0 := by
    change (c • μH[(m : ℝ)].restrict (W : Set _)) U = 0 at hνU0
    rw [smul_apply, ENNReal.smul_def, smul_eq_mul, mul_eq_zero] at hνU0
    exact hνU0.resolve_left (ENNReal.coe_ne_zero.2 hc.ne')
  intro w hwW
  by_contra hnot
  push Not at hnot
  have hw_supp := support_hausdorffMeasure_restrict_plane_subset hW hwW
  exact ((Measure.mem_support_iff_forall w).1 hw_supp U (hU_open.mem_nhds hnot)).ne' hWU0

private lemma hasParabolicDerivWithinAt_of_approxTangent_and_planeDensity
    {V W : Submodule ℝ (ParabolicSpace n)} (hvV : IsVerticalPlane n m V) {L : ℝ} (hL : 0 ≤ L)
    {A : Set (ParabolicSpace n)} {g : ParabolicSpace n → ParabolicSpace n}
    (hg : IsParabolicLipschitzGraphFun V L A g) {p : ParabolicSpace n} (hpA : p ∈ A)
    (hdens : HasParabolicDensity (m : ℝ) A p
      (ENNReal.ofReal ((2 : ℝ) ^ (-(m : ℝ)) * planeBallConst V m)))
    (htan : IsParabolicApproxTangentPlaneAt n m (parabolicGraph A g) (graphMap g p) W)
    {Λ₀ : spatialSubmodule V →L[ℝ] spatialSubmodule (orthCompl V)}
    (htilt : tiltSubmodule V Λ₀ = W)
    (hrev : ∀ v ∈ orthCompl V,
      v.homNorm ≤ (1 + √(1 + L ^ 2)) * (proj (orthCompl W) v).homNorm) :
    HasParabolicDerivWithinAt V g A Λ₀ p := by
  obtain ⟨hAV, hgO, hgLip⟩ := isParabolicLipschitzGraphFun_iff.1 hg
  have hV : IsHomogeneousPlane n m V := Or.inr hvV
  rw [hasParabolicDerivWithinAt_iff, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  let a : ParabolicSpace n := graphMap g p
  let G : Set (ParabolicSpace n) := parabolicGraph A g
  let CL : ℝ := 1 + √(1 + L ^ 2)
  have hCL_pos : 0 < CL := by dsimp [CL]; positivity
  let Mlip : ℝ := √(L ^ 2 + 1)
  have hMlip_pos : 0 < Mlip := Real.sqrt_pos.2 (by positivity)
  let R₀ : ℝ := 2 * Mlip
  have hR₀_pos : 0 < R₀ := by positivity
  let KΛ : ℝ := L + ‖Λ₀‖ + 1
  have hKΛ_pos : 0 < KΛ := by dsimp [KΛ]; positivity
  let η : ℝ := min (1 / 2) (ε / (4 * KΛ))
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hη_half : η ≤ 1 / 2 := min_le_left _ _
  let s₀ : ℝ := ε / (4 * CL * Mlip)
  have hs₀_pos : 0 < s₀ := by dsimp [s₀]; positivity
  have hpV_pos : 0 < planeBallConst V m := planeBallConst_pos hV
  have hcone_lim := (isParabolicApproxTangentPlaneAt_iff.1 htan).2 s₀ hs₀_pos
  have hA_lim := tendsto_measure_inter_closedBall_div_pow_of_hasParabolicDensity hpV_pos.le hdens
  let c₁ : ℝ := planeBallConst V m * η ^ m / (4 * R₀ ^ m)
  have hc₁_pos : 0 < c₁ := by dsimp [c₁]; positivity
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.mem_nhdsWithin_iff.1
    (hcone_lim.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hc₁_pos)))
  let c₂ : ℝ := planeBallConst V m - planeBallConst V m * η ^ m / (2 * (1 + η) ^ m)
  have hc₂_lt : ENNReal.ofReal c₂ < ENNReal.ofReal (planeBallConst V m) :=
    (ENNReal.ofReal_lt_ofReal_iff hpV_pos).2 (sub_lt_self _ (by positivity))
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.mem_nhdsWithin_iff.1
    (hA_lim.eventually (lt_mem_nhds hc₂_lt))
  let δ : ℝ := min (δ₁ / (2 * R₀)) (δ₂ / (2 * (1 + η)))
  refine ⟨δ, lt_min (by positivity) (by positivity), fun q ⟨hqA, hqp⟩ hqδ ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (homNorm_nonneg _) (homNorm_nonneg _))]
  let d : ℝ := (q - p).homNorm
  have hd_pos : 0 < d := homNorm_pos.2 (sub_ne_zero.2 hqp)
  rw [div_lt_iff₀ hd_pos]
  by_contra! herr_ge
  have hd_lt_δ : d < δ := by dsimp [d]; rwa [← dist_eq]
  have hR₀d_lt : R₀ * d < δ₁ := by
    calc R₀ * d < R₀ * (δ₁ / (2 * R₀)) :=
          mul_lt_mul_of_pos_left (hd_lt_δ.trans_le (min_le_left _ _)) hR₀_pos
      _ = δ₁ / 2 := by field_simp [hR₀_pos.ne']
      _ < δ₁ := half_lt_self hδ₁_pos
  have h1ηd_lt : (1 + η) * d < δ₂ := by
    calc (1 + η) * d < (1 + η) * (δ₂ / (2 * (1 + η))) :=
          mul_lt_mul_of_pos_left (hd_lt_δ.trans_le (min_le_right _ _)) (by positivity)
      _ = δ₂ / 2 := by field_simp [(by positivity : (0 : ℝ) < 1 + η).ne']
      _ < δ₂ := half_lt_self hδ₂_pos
  have hsub_cone : parabolicGraph (A ∩ closedBall q (η * d)) g ⊆
      (G ∩ closedBall a (R₀ * d)) \ parabolicCone a W s₀ := by
    rintro z hz
    obtain ⟨y, ⟨hyA, hyB⟩, hyz⟩ := mem_parabolicGraph.1 hz
    have hyp_dist : dist y p ≤ 2 * d := by
      have h1 : dist y q ≤ η * d := mem_closedBall.1 hyB
      have h2 : dist q p = d := dist_eq q p
      have hηd : η * d ≤ d := by nlinarith [hη_half, hd_pos]
      linarith [dist_triangle y q p]
    have hza_dist : dist z a ≤ R₀ * d := by
      calc dist z a
          = dist (graphMap g y) (graphMap g p) := by rw [graphMap_apply, hyz]
        _ ≤ Mlip * dist y p := dist_graphMap_le hV hg hyA hpA
        _ ≤ Mlip * (2 * d) := mul_le_mul_of_nonneg_left hyp_dist hMlip_pos.le
        _ = R₀ * d := by dsimp [R₀]; ring
    refine ⟨⟨mem_parabolicGraph.2 ⟨y, hyA, hyz⟩, mem_closedBall.2 hza_dist⟩, fun hzC ↦ ?_⟩
    let erry : ParabolicSpace n := g y - g p - evalParabolicDiff V Λ₀ (y - p)
    let errq : ParabolicSpace n := g q - g p - evalParabolicDiff V Λ₀ (q - p)
    have herry_orth : erry ∈ orthCompl V :=
      (orthCompl V).sub_mem ((orthCompl V).sub_mem (hgO y hyA) (hgO p hpA))
        (evalParabolicDiff_mem_orthCompl V Λ₀ (y - p))
    have hsplit : z - a = ((y - p) + evalParabolicDiff V Λ₀ (y - p)) + erry := by
      rw [← hyz, show a = p + g p from graphMap_apply g p]; dsimp [erry]; abel
    have hmemW : (y - p) + evalParabolicDiff V Λ₀ (y - p) ∈ W := by
      rw [← htilt]; exact ⟨y - p, V.sub_mem (hAV hyA) (hAV hpA), rfl⟩
    have hprojW : proj (orthCompl W) (z - a) = proj (orthCompl W) erry := by
      rw [hsplit, map_add, proj_eq_zero_iff.2 (by rwa [orthCompl_orthCompl]), zero_add]
    have herr_diff : errq - erry = (g q - g y) - evalParabolicDiff V Λ₀ (q - y) := by
      dsimp [errq, erry]
      rw [show evalParabolicDiff V Λ₀ (q - p) =
          evalParabolicDiff V Λ₀ (q - y) + evalParabolicDiff V Λ₀ (y - p) by
        rw [← map_add]; congr 1; abel]
      abel
    have hqy_le : dist q y ≤ η * d := by rw [dist_comm]; exact mem_closedBall.1 hyB
    have herr_diff_le : (errq - erry).homNorm ≤ (ε / 4) * d := by
      have h1 : (g q - g y).homNorm ≤ L * (η * d) := by
        rw [← dist_eq]; exact (hgLip q hqA y hyA).trans (mul_le_mul_of_nonneg_left hqy_le hL)
      have h2 : (-evalParabolicDiff V Λ₀ (q - y)).homNorm ≤ ‖Λ₀‖ * (η * d) := by
        rw [homNorm_neg]
        exact (homNorm_evalParabolicDiff_le V Λ₀ (q - y)).trans
          (mul_le_mul_of_nonneg_left (dist_eq q y ▸ hqy_le) (norm_nonneg Λ₀))
      have h3 : (errq - erry).homNorm ≤ (L + ‖Λ₀‖) * (η * d) := by
        rw [herr_diff, sub_eq_add_neg]
        exact (homNorm_add_le _ _).trans (by linarith)
      have hη_le : η ≤ ε / (4 * KΛ) := min_le_right _ _
      calc (errq - erry).homNorm
          ≤ KΛ * (η * d) := h3.trans (mul_le_mul_of_nonneg_right (by dsimp [KΛ]; linarith)
              (by positivity))
        _ ≤ KΛ * ((ε / (4 * KΛ)) * d) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hη_le hd_pos.le) hKΛ_pos.le
        _ = (ε / 4) * d := by field_simp [hKΛ_pos.ne']
    have herry_lo : (ε / 2) * d ≤ erry.homNorm := by
      have htri : errq.homNorm ≤ (errq - erry).homNorm + erry.homNorm := by
        simpa using homNorm_add_le (errq - erry) erry
      have hge : ε * d ≤ errq.homNorm := herr_ge
      have hεd_pos : 0 < ε * d := mul_pos hε hd_pos
      linarith
    have hprojW_lo : s₀ * (R₀ * d) ≤ (proj (orthCompl W) (z - a)).homNorm := by
      have hrev_y : erry.homNorm ≤ CL * (proj (orthCompl W) (z - a)).homNorm := by
        rw [hprojW]; exact hrev erry herry_orth
      rw [mul_comm] at hrev_y
      have hdiv : (ε / 2) * d / CL ≤ (proj (orthCompl W) (z - a)).homNorm :=
        (div_le_iff₀ hCL_pos).2 (herry_lo.trans hrev_y)
      have heq_s₀ : s₀ * (R₀ * d) = (ε / 2) * d / CL := by
        dsimp [s₀, R₀]; field_simp [hCL_pos.ne', hMlip_pos.ne']; ring
      rwa [heq_s₀]
    have hcone_lt := mem_parabolicCone.1 hzC
    have hza_norm : (z - a).homNorm ≤ R₀ * d := dist_eq z a ▸ hza_dist
    exact hcone_lt.not_ge ((mul_le_mul_of_nonneg_left hza_norm hs₀_pos.le).trans hprojW_lo)
  have hmeas_q_lt : μH[(m : ℝ)] (A ∩ closedBall q (η * d)) <
      ENNReal.ofReal ((planeBallConst V m * η ^ m / 4) * d ^ m) := by
    have h1 := hδ₁ ⟨mem_ball.2
      (by rw [Real.dist_eq, sub_zero, abs_of_pos (mul_pos hR₀_pos hd_pos)]; exact hR₀d_lt),
      mul_pos hR₀_pos hd_pos⟩
    have hden0 : ENNReal.ofReal (R₀ * d) ^ m ≠ 0 :=
      pow_ne_zero m (ENNReal.ofReal_pos.2 (mul_pos hR₀_pos hd_pos)).ne'
    have hdentop : ENNReal.ofReal (R₀ * d) ^ m ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
    have h2 := (ENNReal.div_lt_iff (Or.inl hden0) (Or.inl hdentop)).1 h1
    calc μH[(m : ℝ)] (A ∩ closedBall q (η * d))
        ≤ μH[(m : ℝ)] (parabolicGraph (A ∩ closedBall q (η * d)) g) :=
          hausdorffMeasure_le_parabolicGraph hV hg inter_subset_left
      _ ≤ μH[(m : ℝ)] ((G ∩ closedBall a (R₀ * d)) \ parabolicCone a W s₀) :=
          measure_mono hsub_cone
      _ < ENNReal.ofReal c₁ * ENNReal.ofReal (R₀ * d) ^ m := h2
      _ = ENNReal.ofReal ((planeBallConst V m * η ^ m / 4) * d ^ m) := by
          rw [← ENNReal.ofReal_pow (mul_pos hR₀_pos hd_pos).le, ← ENNReal.ofReal_mul hc₁_pos.le]
          congr 1; dsimp [c₁, R₀]
          rw [mul_pow, mul_pow]
          field_simp [(pow_pos hMlip_pos m).ne']; ring
  have hmeas_p_gt : ENNReal.ofReal
      ((planeBallConst V m * (1 + η) ^ m - planeBallConst V m * η ^ m / 2) * d ^ m) <
      μH[(m : ℝ)] (A ∩ closedBall p ((1 + η) * d)) := by
    have hr₂_pos : 0 < (1 + η) * d := mul_pos (by positivity) hd_pos
    have h1 := hδ₂ ⟨mem_ball.2
      (by rw [Real.dist_eq, sub_zero, abs_of_pos hr₂_pos]; exact h1ηd_lt), hr₂_pos⟩
    have hden0 : ENNReal.ofReal ((1 + η) * d) ^ m ≠ 0 :=
      pow_ne_zero m (ENNReal.ofReal_pos.2 (by positivity)).ne'
    have hdentop : ENNReal.ofReal ((1 + η) * d) ^ m ≠ ⊤ :=
      ENNReal.pow_ne_top ENNReal.ofReal_ne_top
    have h2 := (ENNReal.lt_div_iff_mul_lt (Or.inl hden0) (Or.inl hdentop)).1 h1
    refine lt_of_eq_of_lt ?_ h2
    have hc₂_nonneg : 0 ≤ c₂ := by
      dsimp [c₂]
      have hpow_le : η ^ m ≤ 2 * (1 + η) ^ m := by
        have hle1 : η ^ m ≤ (1 + η) ^ m := pow_le_pow_left₀ hη_pos.le (by linarith) m
        linarith [pow_pos (by positivity : 0 < 1 + η) m]
      have hdiv_le : η ^ m / (2 * (1 + η) ^ m) ≤ 1 := (div_le_one (by positivity)).2 hpow_le
      rw [mul_div_assoc]; nlinarith [hpV_pos]
    rw [← ENNReal.ofReal_pow (by positivity : 0 ≤ (1 + η) * d),
      ← ENNReal.ofReal_mul hc₂_nonneg]
    congr 1; dsimp [c₂]
    rw [mul_pow]; field_simp [(pow_pos (by positivity : 0 < 1 + η) m).ne']
  have hB_sub : closedBall q (η * d) ⊆ closedBall p ((1 + η) * d) := fun z hz ↦ by
    rw [mem_closedBall] at hz ⊢
    have hqp_d : dist q p = d := dist_eq q p
    linarith [dist_triangle z q p]
  have hpartV : μH[(m : ℝ)] ((V : Set _) ∩ closedBall p ((1 + η) * d)) =
      μH[(m : ℝ)] ((V : Set _) ∩ closedBall q (η * d)) +
      μH[(m : ℝ)] (((V : Set _) ∩ closedBall p ((1 + η) * d)) \ closedBall q (η * d)) := by
    have h1 := (measure_inter_add_sdiff (μ := μH[(m : ℝ)])
      ((V : Set _) ∩ closedBall p ((1 + η) * d))
      (measurableSet_closedBall (x := q) (ε := η * d))).symm
    rwa [inter_assoc, inter_eq_right.2 hB_sub] at h1
  have hVp_eq : μH[(m : ℝ)] ((V : Set _) ∩ closedBall p ((1 + η) * d)) =
      ENNReal.ofReal (planeBallConst V m * (1 + η) ^ m * d ^ m) := by
    rw [hausdorffMeasure_inter_closedBall_eq hV (hAV hpA) (by positivity)]
    congr 1; rw [mul_pow]; ring
  have hVq_eq : μH[(m : ℝ)] ((V : Set _) ∩ closedBall q (η * d)) =
      ENNReal.ofReal (planeBallConst V m * η ^ m * d ^ m) := by
    rw [hausdorffMeasure_inter_closedBall_eq hV (hAV hqA) (by positivity)]
    congr 1; rw [mul_pow]; ring
  have hsdiffV_eq : μH[(m : ℝ)]
      (((V : Set _) ∩ closedBall p ((1 + η) * d)) \ closedBall q (η * d)) =
      ENNReal.ofReal (planeBallConst V m * ((1 + η) ^ m - η ^ m) * d ^ m) := by
    have hsdiff_fin : μH[(m : ℝ)]
        (((V : Set _) ∩ closedBall p ((1 + η) * d)) \ closedBall q (η * d)) ≠ ⊤ :=
      ne_top_of_le_ne_top (hVp_eq ▸ ENNReal.ofReal_ne_top) (measure_mono sdiff_subset)
    have htr := congrArg ENNReal.toReal hpartV
    rw [hVp_eq, hVq_eq, ENNReal.toReal_add ENNReal.ofReal_ne_top hsdiff_fin,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at htr
    rw [← ENNReal.ofReal_toReal hsdiff_fin]
    congr 1; linarith
  have hAp_le : μH[(m : ℝ)] (A ∩ closedBall p ((1 + η) * d)) ≤
      ENNReal.ofReal
        ((planeBallConst V m * (1 + η) ^ m - 3 * (planeBallConst V m * η ^ m) / 4) * d ^ m) := by
    have hcovA : A ∩ closedBall p ((1 + η) * d) ⊆
        (A ∩ closedBall q (η * d)) ∪
          (((V : Set _) ∩ closedBall p ((1 + η) * d)) \ closedBall q (η * d)) :=
      fun z ⟨hzA, hzB⟩ ↦ by
        by_cases hzq : z ∈ closedBall q (η * d)
        · exact Or.inl ⟨hzA, hzq⟩
        · exact Or.inr ⟨⟨hAV hzA, hzB⟩, hzq⟩
    have h1η_ge : η ^ m ≤ (1 + η) ^ m := pow_le_pow_left₀ hη_pos.le (by linarith) m
    calc μH[(m : ℝ)] (A ∩ closedBall p ((1 + η) * d))
        ≤ μH[(m : ℝ)] (A ∩ closedBall q (η * d)) +
            μH[(m : ℝ)]
              (((V : Set _) ∩ closedBall p ((1 + η) * d)) \ closedBall q (η * d)) :=
          (measure_mono hcovA).trans (measure_union_le _ _)
      _ ≤ ENNReal.ofReal ((planeBallConst V m * η ^ m / 4) * d ^ m) +
            ENNReal.ofReal (planeBallConst V m * ((1 + η) ^ m - η ^ m) * d ^ m) := by
          rw [hsdiffV_eq]; exact add_le_add hmeas_q_lt.le le_rfl
      _ = ENNReal.ofReal ((planeBallConst V m * (1 + η) ^ m -
            3 * (planeBallConst V m * η ^ m) / 4) * d ^ m) := by
          rw [← ENNReal.ofReal_add (by positivity)
            (mul_nonneg (mul_nonneg hpV_pos.le (sub_nonneg.2 h1η_ge)) (pow_nonneg hd_pos.le m))]
          congr 1; ring
  have hlt_both := hmeas_p_gt.trans_le hAp_le
  have h1η_ge : η ^ m ≤ (1 + η) ^ m := pow_le_pow_left₀ hη_pos.le (by linarith) m
  have hrhs_pos : 0 <
      (planeBallConst V m * (1 + η) ^ m - 3 * (planeBallConst V m * η ^ m) / 4) * d ^ m := by
    refine mul_pos ?_ (pow_pos hd_pos m)
    nlinarith [mul_pos hpV_pos (pow_pos hη_pos m)]
  have hreal_lt := (ENNReal.ofReal_lt_ofReal_iff hrhs_pos).1 hlt_both
  have hηd_pos : 0 < planeBallConst V m * η ^ m * d ^ m :=
    mul_pos (mul_pos hpV_pos (pow_pos hη_pos m)) (pow_pos hd_pos m)
  nlinarith

/-- **Theorem 5.2 (`\label{diffthm}`, `main.tex` lines 620–702)**: if $V \in P(n, m)$,
$A \subseteq V$ is $\mathcal{H}^m$-null-measurable, $g : A \to V^\perp$ is an $L$-Lipschitz graph
map ($L \ge 0$), and $G_g$ is LG $m$-rectifiable, then $g$ is parabolically differentiable within
$A$ at $\mathcal{H}^m$-almost every $p \in A$. -/
theorem ae_parabolicDifferentiableWithinAt_of_isLGRectifiable
    {V : Submodule ℝ (ParabolicSpace n)} (hV : IsHomogeneousPlane n m V) {L : ℝ} (hL : 0 ≤ L)
    {A : Set (ParabolicSpace n)} (hA_meas : NullMeasurableSet A μH[(m : ℝ)])
    {g : ParabolicSpace n → ParabolicSpace n} (hg : IsParabolicLipschitzGraphFun V L A g)
    (hG : IsLGRectifiable n m (parabolicGraph A g)) :
    ∀ᵐ p ∂μH[(m : ℝ)], p ∈ A → ParabolicDifferentiableWithinAt V g A p := by
  rcases hV with hhV | hvV
  · exact hg.ae_parabolicDifferentiableWithinAt_of_isHorizontalPlane hhV hL
  · have hV : IsHomogeneousPlane n m V := Or.inr hvV
    have hAV := (isParabolicLipschitzGraphFun_iff.1 hg).1
    have hae_N : ∀ N : ℕ, ∀ᵐ p ∂μH[(m : ℝ)],
        p ∈ A ∩ ball 0 ((N : ℝ) + 1) → ParabolicDifferentiableWithinAt V g A p := fun N ↦ by
      let AN : Set (ParabolicSpace n) := A ∩ closedBall 0 ((N : ℝ) + 1)
      have hAN_meas : NullMeasurableSet AN μH[(m : ℝ)] :=
        hA_meas.inter measurableSet_closedBall.nullMeasurableSet
      have hgN : IsParabolicLipschitzGraphFun V L AN g := hg.mono inter_subset_left
      let GN : Set (ParabolicSpace n) := parabolicGraph AN g
      have hGN_meas : NullMeasurableSet GN μH[(m : ℝ)] :=
        nullMeasurableSet_parabolicGraph hV hL hAN_meas hgN
      have hGN_fin : μH[(m : ℝ)] GN ≠ ⊤ := by
        refine ((hausdorffMeasure_parabolicGraph_le hV hgN Subset.rfl).trans_lt ?_).ne
        refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
        refine (measure_mono (inter_subset_inter_left _ hAV)).trans_lt ?_
        rw [hausdorffMeasure_inter_closedBall_eq hV V.zero_mem (by positivity)]
        exact ENNReal.ofReal_lt_top
      have hGN_lg : IsLGRectifiable n m GN := hG.mono (by
        intro z hz
        obtain ⟨y, hy, hyz⟩ := mem_parabolicGraph.1 hz
        exact mem_parabolicGraph.2 ⟨y, hy.1, hyz⟩)
      have hray_ae := (isLGRectifiable_iff_ae_isFlatMeasure_ray hGN_meas hGN_fin).1 hGN_lg
      have htan_imp := ae_isParabolicApproxTangentPlaneAt_of_tangentMeasures_eq_flat_ray
        hGN_meas hGN_fin
      let BadG : Set (ParabolicSpace n) :=
        {a ∈ GN | ¬ ∃ (W : Submodule ℝ (ParabolicSpace n)) (c : ℝ≥0),
          IsHomogeneousPlane n m W ∧ 0 < c ∧
          tangentMeasures (μH[(m : ℝ)].restrict GN) a =
            {σ | ∃ d : ℝ≥0, 0 < d ∧ σ = d • (c • μH[(m : ℝ)].restrict (W : Set _))} ∧
          IsParabolicApproxTangentPlaneAt n m GN a W}
      have hBadG_null : μH[(m : ℝ)] BadG = 0 := by
        rw [measure_eq_zero_iff_ae_notMem]
        filter_upwards [hray_ae, htan_imp] with a ha1 ha2 ⟨haGN, hnot⟩
        apply hnot
        obtain ⟨ν, hflat, hray⟩ := ha1 haGN
        obtain ⟨W, hW, c, hc, rfl⟩ := isFlatMeasure_iff.1 hflat
        exact ⟨W, c, hW, hc, hray, ha2 haGN W hW c hc hray⟩
      have hpre_bad_null : μH[(m : ℝ)] {p ∈ AN | graphMap g p ∈ BadG} = 0 := by
        have hsub : parabolicGraph {p ∈ AN | graphMap g p ∈ BadG} g ⊆ BadG := by
          rintro z hz
          obtain ⟨p, hp, hpz⟩ := mem_parabolicGraph.1 hz
          rw [← hpz, ← graphMap_apply]; exact hp.2
        exact nonpos_iff_eq_zero.1 ((hausdorffMeasure_le_parabolicGraph
          (B := {p ∈ AN | graphMap g p ∈ BadG}) hV hgN
          (fun _ h ↦ h.1)).trans ((measure_mono hsub).trans_eq hBadG_null))
      filter_upwards [ae_hasParabolicDensity_of_subset_plane hV (inter_subset_left.trans hAV),
        measure_eq_zero_iff_ae_notMem.1 hpre_bad_null] with p hp_dens hp_good ⟨hpA, hpB⟩
      have hpAN : p ∈ AN := ⟨hpA, ball_subset_closedBall hpB⟩
      have ha_good : ¬ graphMap g p ∈ BadG := fun hbad ↦ hp_good ⟨hpAN, hbad⟩
      have haGN : graphMap g p ∈ GN := mem_parabolicGraph.2 ⟨p, hpAN, (graphMap_apply g p).symm⟩
      have hex : ∃ (W : Submodule ℝ (ParabolicSpace n)) (c : ℝ≥0),
          IsHomogeneousPlane n m W ∧ 0 < c ∧
          tangentMeasures (μH[(m : ℝ)].restrict GN) (graphMap g p) =
            {σ | ∃ d : ℝ≥0, 0 < d ∧ σ = d • (c • μH[(m : ℝ)].restrict (W : Set _))} ∧
          IsParabolicApproxTangentPlaneAt n m GN (graphMap g p) W := by
        by_contra hnot; exact ha_good ⟨haGN, hnot⟩
      obtain ⟨W, c, hW, hc, hray, htanW⟩ := hex
      have hmem_c : c • μH[(m : ℝ)].restrict (W : Set _) ∈
          tangentMeasures (μH[(m : ℝ)].restrict GN) (graphMap g p) := by
        rw [hray]; exact ⟨1, zero_lt_one, (one_smul _ _).symm⟩
      have hconeW := cone_bound_on_plane_of_tangent_ray hV hW hgN hpAN hc hmem_c
      obtain ⟨Λ₀, htilt, hrev⟩ := exists_tiltSubmodule_of_cone_bound hvV hL hW hconeW
      have hderiv_AN := hasParabolicDerivWithinAt_of_approxTangent_and_planeDensity
        hvV hL hgN hpAN (hp_dens hpAN) htanW htilt hrev
      refine parabolicDifferentiableWithinAt_iff.2 ⟨Λ₀, ?_⟩
      rw [hasParabolicDerivWithinAt_iff, Metric.tendsto_nhdsWithin_nhds] at hderiv_AN ⊢
      intro ε hε
      obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hderiv_AN ε hε
      obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.isOpen_iff.1 isOpen_ball p hpB
      refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun q hq hq_dist ↦ hδ₁ ⟨⟨hq.1, ?_⟩, hq.2⟩ ?_⟩
      · exact ball_subset_closedBall (hδ₂ (hq_dist.trans_le (min_le_right _ _)))
      · exact hq_dist.trans_le (min_le_left _ _)
    filter_upwards [ae_all_iff.2 hae_N] with p hp hpA
    obtain ⟨N, hN⟩ := exists_nat_gt (dist p 0)
    exact hp N ⟨hpA, mem_ball.2 (by linarith)⟩

end Theorem52

end

end ParabolicSpace

end Papers.arxiv_2103_16401
