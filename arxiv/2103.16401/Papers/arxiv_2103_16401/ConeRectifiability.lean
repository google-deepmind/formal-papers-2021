module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pertti Mattila, "Parabolic rectifiability,
   tangent planes and tangent measures", arXiv:2103.16401 (v4), https://arxiv.org/abs/2103.16401.
   Original paper copyright (c) 2021 Pertti Mattila, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_16401.RectifiabilityDefs

import Mathlib.MeasureTheory.Covering.Vitali

/-!
# Cone Characterization of $(m, L)$-Rectifiability

This module formalizes Section 3 (Grassmannian cone continuity, Lemma 3.9 `\label{M2lemma}`, and
Theorem 3.8 `\label{mLthm}` together with its horizontal and vertical refinements) of Pertti
Mattila's *Parabolic rectifiability, tangent planes and tangent measures* (`arXiv:2103.16401v4`):

1. **Grassmannian clopen splitting and cone continuity**: horizontal and vertical $m$-planes lie at
   distance $\ge 1$ in `HomogeneousPlane n m`, and for $0 < s < u$ there exists $\eta > 0$ such
   that $d(V, V') < \eta \implies X(a, V, s) \subseteq X(a, V', u)$ uniformly in
   $a \in \mathbb{P}^n$.
2. **Unrectifiable truncated-cone ball bound (Lemma 3.9 `\label{M2lemma}`)**: if
   $0 < t < 1$, $L > \sqrt{1 - t^2} / t$, $V \in P(n, m)$, $E$ meets every $(m, L)$-Lipschitz
   graph over $V$ in an $\mathcal{H}^m$-null set, and
   $\mathcal{H}^m(E \cap X(a, r, V^\perp, t)) \le \lambda r^m$ for $a \in E$ and $0 < r < \delta$,
   then $\mathcal{H}^m(E \cap B(a, \delta / 6)) \le C(m, L, t) \, \lambda \, \delta^m$.
3. **Cone characterization of $(m, L)$-rectifiability (Theorem 3.8 `\label{mLthm}`)** together with
   its horizontal and vertical refinements.

## Source correspondence

* `main.tex` (`arXiv:2103.16401v4`, Section 3 `\label{Lipgraph}`):
  * Theorem 3.8 `\label{mLthm}` and Lemma 3.9 `\label{M2lemma}` (lines 331–397):
    `ParabolicSpace.exists_parabolicCone_subset_of_lt`,
    `ParabolicSpace.exists_cone_unrectifiable_ball_bound_over`,
    `ParabolicSpace.exists_cone_unrectifiable_ball_bound`,
    `ParabolicSpace.ae_cone_density_zero_of_isParabolicLipRectifiableWith`,
    `ParabolicSpace.isParabolicLipRectifiableWith_of_ae_cone_density_zero`,
    `ParabolicSpace.ae_horizontal_cone_density_zero_of_graph_cover`,
    `ParabolicSpace.exists_horizontal_graph_cover_of_ae_cone_density_zero`,
    `ParabolicSpace.ae_vertical_cone_density_zero_of_graph_cover`,
    `ParabolicSpace.exists_vertical_graph_cover_of_ae_cone_density_zero`.

## Formalization notes

Section 4 approximate tangent planes are formalized in
`Papers/arxiv_2103_16401/ApproxTangentPlanes.lean`.
-/

public section

namespace Papers.arxiv_2103_16401

open Filter Function LinearMap MeasureTheory Measure Metric Module Set TopologicalSpace
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace ParabolicSpace

/-! ### 1. Grassmannian Clopen Splitting and Continuity of Cones -/

section GrassmannianCones
variable {n m : ℕ}

private lemma one_le_opNorm_sub_starProjection_of_finrank_lt
    {K₁ K₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))} (hdim : finrank ℝ K₂ < finrank ℝ K₁) :
    1 ≤ ‖K₁.starProjection - K₂.starProjection‖ := by
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq K₁ K₂ᗮ
  have horth := Submodule.finrank_add_finrank_orthogonal K₂
  have hsup_le : finrank ℝ (K₁ ⊔ K₂ᗮ : Submodule ℝ _) ≤ finrank ℝ (EuclideanSpace ℝ (Fin n)) :=
    Submodule.finrank_le _
  have hpos : 0 < finrank ℝ (K₁ ⊓ K₂ᗮ : Submodule ℝ _) := by omega
  have hne_bot : (K₁ ⊓ K₂ᗮ : Submodule ℝ _) ≠ ⊥ :=
    fun hbot ↦ by rw [hbot, finrank_bot] at hpos; exact lt_irrefl 0 hpos
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 hne_bot
  have hx1 : K₁.starProjection x = x := Submodule.starProjection_eq_self_iff.2 hx.1
  have hx2 : K₂.starProjection x = 0 := (Submodule.starProjection_apply_eq_zero_iff K₂).2 hx.2
  have hle := (K₁.starProjection - K₂.starProjection).le_opNorm x
  rw [sub_apply, hx1, hx2, sub_zero] at hle
  exact le_of_mul_le_mul_right (by simpa using hle) (norm_pos_iff.2 hx0)

private lemma one_le_dist_of_horiz_of_vert {V V' : HomogeneousPlane n m}
    (hV : IsHorizontalPlane n m V.1) (hV' : IsVerticalPlane n m V'.1) :
    1 ≤ dist V V' := by
  rw [dist_homogeneousPlane_eq_opNorm]
  have hdim1 : finrank ℝ (spatialSubmodule V.1) = m :=
    (finrank_spatialSubmodule_of_le_horizontal hV.2.2.1).trans hV.2.2.2
  have hdim2 : finrank ℝ (spatialSubmodule V'.1) = m - 2 := by
    rw [← spatialSubmodule_inf_horizontalHyperplane,
      finrank_spatialSubmodule_of_le_horizontal inf_le_right, hV'.finrank_inf_horizontalHyperplane]
  have hm2 := hV'.1
  exact one_le_opNorm_sub_starProjection_of_finrank_lt (by omega)

/-- Horizontal $m$-planes form a clopen subset of `HomogeneousPlane n m` at distance $\ge 1$ from
vertical $m$-planes. -/
theorem isHorizontalPlane_iff_of_dist_lt_one {V V' : HomogeneousPlane n m}
    (hd : dist V V' < 1) :
    IsHorizontalPlane n m V.1 ↔ IsHorizontalPlane n m V'.1 := by
  rcases V.2 with hh | hv <;> rcases V'.2 with hh' | hv'
  · exact iff_of_true hh hh'
  · exact absurd (one_le_dist_of_horiz_of_vert hh hv') (not_le.2 hd)
  · rw [dist_comm] at hd
    exact absurd (one_le_dist_of_horiz_of_vert hh' hv) (not_le.2 hd)
  · exact iff_of_false
      (fun h ↦ not_isHorizontalPlane_and_isVerticalPlane ⟨h, hv⟩)
      (fun h ↦ not_isHorizontalPlane_and_isVerticalPlane ⟨h, hv'⟩)

/-- Vertical $m$-planes form a clopen subset of `HomogeneousPlane n m` at distance $\ge 1$ from
horizontal $m$-planes. -/
theorem isVerticalPlane_iff_of_dist_lt_one {V V' : HomogeneousPlane n m}
    (hd : dist V V' < 1) :
    IsVerticalPlane n m V.1 ↔ IsVerticalPlane n m V'.1 := by
  have hh := isHorizontalPlane_iff_of_dist_lt_one hd
  rcases V.2 with hhV | hvV <;> rcases V'.2 with hhV' | hvV'
  · exact iff_of_false
      (fun h ↦ not_isHorizontalPlane_and_isVerticalPlane ⟨hhV, h⟩)
      (fun h ↦ not_isHorizontalPlane_and_isVerticalPlane ⟨hhV', h⟩)
  · exact absurd (hh.1 hhV) (fun h ↦ not_isHorizontalPlane_and_isVerticalPlane ⟨h, hvV'⟩)
  · exact absurd (hh.2 hhV') (fun h ↦ not_isHorizontalPlane_and_isVerticalPlane ⟨h, hvV⟩)
  · exact iff_of_true hvV hvV'

private lemma isClosed_homogeneousPlane_set {P : Submodule ℝ (ParabolicSpace n) → Prop}
    (hiff : ∀ {V V' : HomogeneousPlane n m}, dist V V' < 1 → (P V.1 ↔ P V'.1)) :
    IsClosed {W : HomogeneousPlane n m | P W.1} := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro W hW
  exact ⟨1, zero_lt_one, fun W' hW' hPW' ↦ hW ((hiff (mem_ball.1 hW')).1 hPW')⟩

private lemma homNorm_proj_orthCompl_sub_le {V V' : HomogeneousPlane n m}
    (hd : dist V V' < 1) (p : ParabolicSpace n) :
    (proj (orthCompl V'.1) p - proj (orthCompl V.1) p).homNorm ≤ dist V V' * p.homNorm := by
  have hdiff : proj (orthCompl V'.1) p - proj (orthCompl V.1) p =
      ⟨(spatialProj V.1 - spatialProj V'.1) p.x, 0⟩ := by
    rw [proj_orthCompl_apply, proj_orthCompl_apply, sub_sub_sub_cancel_left]
    have hh := isHorizontalPlane_iff_of_dist_lt_one hd
    have hv := isVerticalPlane_iff_of_dist_lt_one hd
    rcases V.2 with hhV | hvV
    · rw [proj_apply_of_le_horizontal hhV.2.2.1, proj_apply_of_le_horizontal (hh.1 hhV).2.2.1]
      ext <;> simp [spatialProj_apply]
    · rw [proj_apply_of_verticalAxis_le hvV.2.2.1, proj_apply_of_verticalAxis_le (hv.1 hvV).2.2.1]
      ext <;> simp [spatialProj_apply]
  rw [hdiff, homNorm_def, dist_homogeneousPlane_eq_opNorm]
  dsimp only
  rw [abs_zero, add_zero, Real.sqrt_sq (norm_nonneg _)]
  exact ((spatialProj V.1 - spatialProj V'.1).le_opNorm p.x).trans
    (mul_le_mul_of_nonneg_left (norm_x_le_homNorm p) (norm_nonneg _))

/-- **Grassmannian continuity of parabolic cones** (`main.tex` line 391): for $0 < s < u$, there
exists $\eta > 0$ such that $X(a, V, s) \subseteq X(a, V', u)$ whenever $V, V' \in P(n, m)$ satisfy
$d(V, V') < \eta$. -/
theorem exists_parabolicCone_subset_of_lt {s u : ℝ} (hs : 0 < s) (hsu : s < u) :
    ∃ η : ℝ, 0 < η ∧ ∀ V V' : HomogeneousPlane n m, dist V V' < η →
      ∀ a : ParabolicSpace n, parabolicCone a V.1 s ⊆ parabolicCone a V'.1 u := by
  let _ := hs
  refine ⟨min 1 (u - s), lt_min zero_lt_one (sub_pos.2 hsu), fun V V' hd a q hq ↦ ?_⟩
  have hd1 : dist V V' < 1 := hd.trans_le (min_le_left _ _)
  have hdu : s + dist V V' ≤ u := by linarith [hd.trans_le (min_le_right 1 (u - s))]
  rw [mem_parabolicCone] at hq ⊢
  have htri : (proj (orthCompl V'.1) (q - a)).homNorm ≤
      (proj (orthCompl V.1) (q - a)).homNorm +
        (proj (orthCompl V'.1) (q - a) - proj (orthCompl V.1) (q - a)).homNorm := by
    simpa [add_sub_cancel] using
      homNorm_add_le (proj (orthCompl V.1) (q - a))
        (proj (orthCompl V'.1) (q - a) - proj (orthCompl V.1) (q - a))
  have hsub := homNorm_proj_orthCompl_sub_le hd1 (q - a)
  calc (proj (orthCompl V'.1) (q - a)).homNorm
      ≤ (proj (orthCompl V.1) (q - a)).homNorm + dist V V' * (q - a).homNorm := by linarith
    _ < s * (q - a).homNorm + dist V V' * (q - a).homNorm := by linarith
    _ = (s + dist V V') * (q - a).homNorm := by ring
    _ ≤ u * (q - a).homNorm := mul_le_mul_of_nonneg_right hdu (homNorm_nonneg _)

end GrassmannianCones

/-! ### 2. Unrectifiable Truncated-Cone Ball Bound (Lemma 3.9 `\label{M2lemma}`) -/

section UnrectifiableConeLemma
variable {n m : ℕ}

private lemma planeBallConst_bounds_of_isHomogeneousPlane {V : Submodule ℝ (ParabolicSpace n)}
    (hV : IsHomogeneousPlane n m V) :
    1 ≤ planeBallConst V m ∧ planeBallConst V m ≤ (2 : ℝ) ^ m := by
  rcases hV with hh | hv
  · rw [planeBallConst_eq_two_pow hh]
    exact ⟨one_le_pow₀ (by norm_num), le_rfl⟩
  · rw [planeBallConst_eq_verticalBallConst hv]
    exact verticalBallConst_bounds hv.1

/-- **Refined Lemma 3.9 (`\label{M2lemma}`, `main.tex` lines 349–389)** over a single homogeneous
plane $V \in P(n, m)$: if $0 < t < 1$ and $\sqrt{1 - t^2} / t < L$, there exists $C > 0$ depending
only on $(m, L, t)$ such that whenever $E$ intersects every $(m, L)$-Lipschitz graph over $V$ in an
$\mathcal{H}^m$-null set and $\mathcal{H}^m(E \cap X(a, r, V^\perp, t)) \le \lambda r^m$ for all
$a \in E$ and $0 < r < \delta$, one has
$\mathcal{H}^m(E \cap B(a, \delta / 6)) \le C \, \lambda \, \delta^m$ for all
$a \in \mathbb{P}^n$. -/
theorem exists_cone_unrectifiable_ball_bound_over {t L : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hLt : √(1 - t ^ 2) / t < L) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Submodule ℝ (ParabolicSpace n)}, IsHomogeneousPlane n m V →
      ∀ {δ lam : ℝ}, 0 < δ → 0 < lam → ∀ {E : Set (ParabolicSpace n)},
      (∀ G : Set (ParabolicSpace n), IsLipschitzGraphOver n m L V G →
        μH[(m : ℝ)] (E ∩ G) = 0) →
      (∀ a ∈ E, ∀ r : ℝ, 0 < r → r < δ →
        μH[(m : ℝ)] (E ∩ parabolicTruncatedCone a r (orthCompl V) t) ≤
          ENNReal.ofReal (lam * r ^ m)) →
      ∀ a : ParabolicSpace n,
        μH[(m : ℝ)] (E ∩ closedBall a (δ / 6)) ≤ ENNReal.ofReal (C * lam * δ ^ m) := by
  have h1t_pos : 0 < 1 - t ^ 2 := by nlinarith
  have hL_pos : 0 < L := (div_pos (Real.sqrt_pos.2 h1t_pos) ht0).trans hLt
  have h1L_pos : 0 < 1 + L ^ 2 := by positivity
  have hsqrt1L_pos : 0 < √(1 + L ^ 2) := Real.sqrt_pos.2 h1L_pos
  let u₀ : ℝ := 1 / √(1 + L ^ 2)
  have hu₀_pos : 0 < u₀ := div_pos zero_lt_one hsqrt1L_pos
  have hu₀_lt_t : u₀ < t := by
    have hlt1 : √(1 - t ^ 2) < L * t := (div_lt_iff₀ ht0).1 hLt
    have hsq : 1 - t ^ 2 < (L * t) ^ 2 := by
      have := pow_lt_pow_left₀ hlt1 (Real.sqrt_nonneg _) two_ne_zero
      rwa [Real.sq_sqrt h1t_pos.le] at this
    have ht_sq_gt : u₀ ^ 2 < t ^ 2 := by
      dsimp [u₀]
      rw [div_pow, one_pow, Real.sq_sqrt h1L_pos.le, div_lt_iff₀ h1L_pos]
      nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 ht0.le ht_sq_gt
  let σ₀ : ℝ := u₀ / t
  have hσ₀_pos : 0 < σ₀ := div_pos hu₀_pos ht0
  have hσ₀_lt_one : σ₀ < 1 := (div_lt_one ht0).2 hu₀_lt_t
  let σ : ℝ := (1 + σ₀) / 2
  let τ : ℝ := (1 + σ) / 2
  let κ : ℝ := (τ - σ) / 4
  have hσ₀_lt_σ : σ₀ < σ := by dsimp [σ]; linarith
  have hσ_pos : 0 < σ := hσ₀_pos.trans hσ₀_lt_σ
  have hκ_pos : 0 < κ := by dsimp [κ, τ, σ]; linarith
  have hκ_lt_σ : κ < σ := by dsimp [κ, τ, σ]; linarith
  have h2κ_lt : 2 * κ < τ - σ := by dsimp [κ, τ, σ]; linarith
  have hτ_lt_one : τ < 1 := by dsimp [τ, σ]; linarith
  have hu₀_lt_one : u₀ < 1 := hu₀_lt_t.trans ht1
  have hu₀_ratio : √(1 - u₀ ^ 2) / u₀ = L := by
    have h1u₀ : 1 - u₀ ^ 2 = (L * u₀) ^ 2 := by
      dsimp [u₀]
      rw [div_pow, one_pow, mul_pow, div_pow, one_pow, Real.sq_sqrt h1L_pos.le]
      field_simp [h1L_pos.ne']
      ring
    rw [h1u₀, Real.sqrt_sq (mul_pos hL_pos hu₀_pos).le, mul_div_cancel_right₀ L hu₀_pos.ne']
  let C : ℝ := 2 * (20 / (κ * t)) ^ m
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun {V} hV {δ lam} hδ hlam {E} hE_graph hE_cone a ↦ ?_⟩
  let E' : Set (ParabolicSpace n) := E ∩ closedBall a (δ / 6)
  have hE'_diam : ∀ {p q : ParabolicSpace n}, p ∈ E' → q ∈ E' → (q - p).homNorm ≤ δ / 3 :=
    fun {p q} hp hq ↦ by
      rw [← dist_eq]
      linarith [dist_triangle q a p, mem_closedBall.1 hq.2, mem_closedBall'.1 hp.2]
  let F : Set (ParabolicSpace n) :=
    {p ∈ E' | (E' ∩ parabolicCone p (orthCompl V) (σ * t)).Nonempty}
  have hEF_null : μH[(m : ℝ)] (E' \ F) = 0 := by
    have hdisj : ∀ p ∈ E' \ F,
        ((E' \ F) \ {p}) ∩ closure (parabolicCone p (orthCompl V) u₀) = ∅ := by
      intro p hp
      rw [eq_empty_iff_forall_notMem]
      rintro q ⟨⟨hqEF, hqp⟩, hqcl⟩
      have hclosed : IsClosed
          {z : ParabolicSpace n |
            (proj (orthCompl (orthCompl V)) (z - p)).homNorm ≤ u₀ * (z - p).homNorm} :=
        isClosed_le ((continuous_homNorm.comp (proj _).continuous).comp
          (continuous_id.sub continuous_const))
          (continuous_const.mul (continuous_homNorm.comp (continuous_id.sub continuous_const)))
      have hle : (proj (orthCompl (orthCompl V)) (q - p)).homNorm ≤ u₀ * (q - p).homNorm :=
        closure_minimal (fun _ hz ↦ (mem_parabolicCone.1 hz).le) hclosed hqcl
      have hqp_pos : 0 < (q - p).homNorm := homNorm_pos.2 (sub_ne_zero.2 hqp)
      have hu₀_lt_σt : u₀ < σ * t := by
        have hu₀_eq : u₀ = σ₀ * t := by dsimp [σ₀]; exact (div_mul_cancel₀ u₀ ht0.ne').symm
        rw [hu₀_eq]; exact mul_lt_mul_of_pos_right hσ₀_lt_σ ht0
      have hq_cone : q ∈ parabolicCone p (orthCompl V) (σ * t) :=
        mem_parabolicCone.2 (hle.trans_lt (mul_lt_mul_of_pos_right hu₀_lt_σt hqp_pos))
      exact hp.2 ⟨hp.1, ⟨q, hqEF.1, hq_cone⟩⟩
    have hgraph : IsLipschitzGraphOver n m L V (E' \ F) := by
      rw [← hu₀_ratio]
      exact isLipschitzGraphOver_of_disjoint_closure_orthCompl hV hu₀_pos hu₀_lt_one hdisj
    have hsub : E' \ F ⊆ E ∩ (E' \ F) := fun q hq ↦ ⟨hq.1.1, hq⟩
    exact measure_mono_null hsub (hE_graph (E' \ F) hgraph)
  let S_norms (p : ParabolicSpace n) : Set ℝ :=
    (fun q : ParabolicSpace n ↦ (q - p).homNorm) '' (E' ∩ parabolicCone p (orthCompl V) (σ * t))
  let h (p : ParabolicSpace n) : ℝ := sSup (S_norms p)
  have hh_bdd : ∀ p ∈ F, BddAbove (S_norms p) := fun p hp ↦ by
    refine ⟨δ / 3, ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    exact hE'_diam hp.1 hq.1
  have hh_bounds : ∀ p ∈ F, 0 < h p ∧ h p ≤ δ / 3 := fun p hp ↦ by
    obtain ⟨q₀, hq₀E', hq₀C⟩ := hp.2
    have hq₀p : q₀ ≠ p := fun heq ↦ self_notMem_parabolicCone p (orthCompl V) (σ * t) (heq ▸ hq₀C)
    have hpos : 0 < (q₀ - p).homNorm := homNorm_pos.2 (sub_ne_zero.2 hq₀p)
    exact ⟨lt_of_lt_of_le hpos (le_csSup (hh_bdd p hp) ⟨q₀, ⟨hq₀E', hq₀C⟩, rfl⟩),
      csSup_le (hp.2.image _) (by rintro _ ⟨q, hq, rfl⟩; exact hE'_diam hp.1 hq.1)⟩
  let C_cyl (p : ParabolicSpace n) : Set (ParabolicSpace n) :=
    {q : ParabolicSpace n | dist (proj V q) (proj V p) ≤ κ * t * h p}
  have hcyl_bound : ∀ p ∈ F,
      μH[(m : ℝ)] (F ∩ C_cyl p) ≤ ENNReal.ofReal (2 * lam * (2 * h p) ^ m) := fun p hp ↦ by
    obtain ⟨hh_pos, hh_le⟩ := hh_bounds p hp
    have hτ_lt : τ * h p < h p := mul_lt_of_lt_one_left hh_pos hτ_lt_one
    obtain ⟨_, ⟨p_star, ⟨hp_starE', hp_starC⟩, rfl⟩, hp_star_gt⟩ :=
      exists_lt_of_lt_csSup (hp.2.image _) hτ_lt
    have hp_star_le : (p_star - p).homNorm ≤ h p :=
      le_csSup (hh_bdd p hp) ⟨p_star, ⟨hp_starE', hp_starC⟩, rfl⟩
    have hsub : F ∩ C_cyl p ⊆
        (E ∩ parabolicTruncatedCone p (2 * h p) (orthCompl V) t) ∪
          (E ∩ parabolicTruncatedCone p_star (2 * h p) (orthCompl V) t) := by
      rintro q ⟨hqF, hqCyl⟩
      have hqE' : q ∈ E' := hqF.1
      have hproj_qp : (proj V (q - p)).homNorm ≤ κ * t * h p := by
        simpa [C_cyl, dist_eq, ← map_sub] using hqCyl
      have hqp_le : (q - p).homNorm ≤ h p := by
        by_contra! hgt
        have hcone : q ∈ parabolicCone p (orthCompl V) (σ * t) := by
          rw [mem_parabolicCone, orthCompl_orthCompl]
          calc (proj V (q - p)).homNorm ≤ κ * t * h p := hproj_qp
            _ < σ * t * h p := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hκ_lt_σ ht0) hh_pos
            _ < (σ * t) * (q - p).homNorm :=
                mul_lt_mul_of_pos_left hgt (mul_pos hσ_pos ht0)
        exact not_le_of_gt hgt (le_csSup (hh_bdd p hp) ⟨q, ⟨hqE', hcone⟩, rfl⟩)
      have hq_ball_p : q ∈ closedBall p (2 * h p) :=
        mem_closedBall.2 (by rw [dist_eq]; linarith)
      have hq_ball_star : q ∈ closedBall p_star (2 * h p) := by
        rw [mem_closedBall]
        linarith [dist_triangle q p p_star, show dist q p ≤ h p from hqp_le,
          show dist p p_star ≤ h p by rw [dist_comm, dist_eq]; exact hp_star_le]
      by_cases hq_star : q ∈ parabolicTruncatedCone p_star (2 * h p) (orthCompl V) t
      · exact Or.inr ⟨hqE'.1, hq_star⟩
      · left
        refine ⟨hqE'.1, mem_parabolicTruncatedCone.2 ⟨?_, hq_ball_p⟩⟩
        have hnot_cone : q ∉ parabolicCone p_star (orthCompl V) t :=
          fun hc ↦ hq_star (mem_parabolicTruncatedCone.2 ⟨hc, hq_ball_star⟩)
        rw [mem_parabolicCone, orthCompl_orthCompl, not_lt] at hnot_cone
        have hproj_star : (proj V (p - p_star)).homNorm ≤ σ * t * h p := by
          have hc := (mem_parabolicCone.1 hp_starC).le
          rw [orthCompl_orthCompl] at hc
          have hneg : proj V (p - p_star) = -proj V (p_star - p) := by
            rw [← map_neg, neg_sub]
          rw [hneg, homNorm_neg]
          exact hc.trans (mul_le_mul_of_nonneg_left hp_star_le (mul_pos hσ_pos ht0).le)
        have hproj_qstar : (proj V (q - p_star)).homNorm ≤ (σ + κ) * h p * t := by
          have hsplit : proj V (q - p_star) = proj V (q - p) + proj V (p - p_star) := by
            rw [← map_add]; congr 1; abel
          calc (proj V (q - p_star)).homNorm
              ≤ (proj V (q - p)).homNorm + (proj V (p - p_star)).homNorm := by
                rw [hsplit]; exact homNorm_add_le _ _
            _ ≤ κ * t * h p + σ * t * h p := add_le_add hproj_qp hproj_star
            _ = (σ + κ) * h p * t := by ring
        have hqstar_le : (q - p_star).homNorm ≤ (σ + κ) * h p :=
          le_of_mul_le_mul_right (by linarith) ht0
        have hqp_gt : (τ - σ - κ) * h p < (q - p).homNorm := by
          have htri : (p_star - p).homNorm ≤ (p_star - q).homNorm + (q - p).homNorm := by
            simpa using homNorm_add_le (p_star - q) (q - p)
          rw [homNorm_sub_comm p_star q] at htri
          dsimp only at hp_star_gt
          linarith
        have hκ_le : κ ≤ τ - σ - κ := by linarith
        rw [mem_parabolicCone, orthCompl_orthCompl]
        calc (proj V (q - p)).homNorm ≤ κ * t * h p := hproj_qp
          _ = κ * h p * t := by ring
          _ ≤ (τ - σ - κ) * h p * t :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hκ_le hh_pos.le) ht0.le
          _ = t * ((τ - σ - κ) * h p) := by ring
          _ < t * (q - p).homNorm := mul_lt_mul_of_pos_left hqp_gt ht0
    have h2h_pos : 0 < 2 * h p := by linarith
    have h2h_lt : 2 * h p < δ := by linarith
    calc μH[(m : ℝ)] (F ∩ C_cyl p)
        ≤ μH[(m : ℝ)] ((E ∩ parabolicTruncatedCone p (2 * h p) (orthCompl V) t) ∪
            (E ∩ parabolicTruncatedCone p_star (2 * h p) (orthCompl V) t)) := measure_mono hsub
      _ ≤ μH[(m : ℝ)] (E ∩ parabolicTruncatedCone p (2 * h p) (orthCompl V) t) +
            μH[(m : ℝ)] (E ∩ parabolicTruncatedCone p_star (2 * h p) (orthCompl V) t) :=
          measure_union_le _ _
      _ ≤ ENNReal.ofReal (lam * (2 * h p) ^ m) + ENNReal.ofReal (lam * (2 * h p) ^ m) :=
          add_le_add (hE_cone p hp.1.1 (2 * h p) h2h_pos h2h_lt)
            (hE_cone p_star hp_starE'.1 (2 * h p) h2h_pos h2h_lt)
      _ = ENNReal.ofReal (2 * lam * (2 * h p) ^ m) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
  let r (p : ParabolicSpace n) : ℝ := κ * t * h p / 5
  have hr_pos : ∀ p ∈ F, 0 < r p := fun p hp ↦ by
    dsimp [r]; have := (hh_bounds p hp).1; positivity
  have hr_le : ∀ p ∈ F, r p ≤ δ := fun p hp ↦ by
    dsimp [r]
    have hh_le := (hh_bounds p hp).2
    have hκt_le : κ * t ≤ 1 := by nlinarith
    have h1 : κ * t * h p ≤ 1 * (δ / 3) :=
      mul_le_mul hκt_le hh_le (hh_bounds p hp).1.le zero_le_one
    linarith
  obtain ⟨S, hSF, hS_disj, hS_cov⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall F (proj V) r δ hr_le 5
      (by norm_num)
  have hS_cnt : S.Countable :=
    (hS_disj.mono fun _ ↦ ball_subset_closedBall).countable_of_isOpen
      (fun _ _ ↦ isOpen_ball) (fun p hp ↦ ⟨proj V p, mem_ball_self (hr_pos p (hSF hp))⟩)
  have : Countable S := hS_cnt.to_subtype
  have hF_cov : F ⊆ ⋃ p : S, F ∩ C_cyl p.1 := fun q hq ↦ by
    obtain ⟨p, hpS, hball⟩ := hS_cov q hq
    refine mem_iUnion.2 ⟨⟨p, hpS⟩, hq, ?_⟩
    have hq_in : proj V q ∈ closedBall (proj V p) (5 * r p) :=
      hball (mem_closedBall_self (hr_pos q hq).le)
    have h5r : 5 * r p = κ * t * h p := by dsimp [r]; ring
    simpa [C_cyl, h5r] using mem_closedBall.1 hq_in
  let B_V (p : S) : Set (ParabolicSpace n) :=
    (V : Set (ParabolicSpace n)) ∩ closedBall (proj V p.1) (r p.1)
  have hBV_meas : ∀ p : S, MeasurableSet (B_V p) := fun _ ↦
    (isClosed_submodule V).measurableSet.inter measurableSet_closedBall
  have hBV_disj : Pairwise (Disjoint on B_V) := fun p₁ p₂ hne ↦
    (hS_disj p₁.2 p₂.2 (Subtype.coe_ne_coe.2 hne)).mono inter_subset_right inter_subset_right
  have hBV_sub : (⋃ p : S, B_V p) ⊆ (V : Set (ParabolicSpace n)) ∩ closedBall (proj V a) δ := by
    refine iUnion_subset fun p z hz ↦ ⟨hz.1, mem_closedBall.2 ?_⟩
    have hpF : p.1 ∈ F := hSF p.2
    have hpa : dist (proj V p.1) (proj V a) ≤ δ / 6 :=
      ((lipschitzWith_proj hV).dist_le_mul p.1 a).trans
        (by rw [NNReal.coe_one, one_mul]; exact mem_closedBall.1 hpF.1.2)
    have hr_small : r p.1 ≤ δ / 15 := by
      dsimp [r]
      have hκt_le : κ * t ≤ 1 := by nlinarith
      have h1 : κ * t * h p.1 ≤ 1 * (δ / 3) :=
        mul_le_mul hκt_le (hh_bounds p.1 hpF).2 (hh_bounds p.1 hpF).1.le zero_le_one
      linarith
    linarith [dist_triangle z (proj V p.1) (proj V a), mem_closedBall.1 hz.2]
  obtain ⟨hpV_ge, hpV_le⟩ := planeBallConst_bounds_of_isHomogeneousPlane hV
  have hκt_pos : 0 < κ * t := mul_pos hκ_pos ht0
  let K_fac : ℝ := 2 * (10 / (κ * t)) ^ m * lam
  have hK_nonneg : 0 ≤ K_fac := by positivity
  have hterm_le : ∀ p : S,
      μH[(m : ℝ)] (F ∩ C_cyl p.1) ≤ ENNReal.ofReal K_fac * μH[(m : ℝ)] (B_V p) := fun p ↦ by
    have hpF : p.1 ∈ F := hSF p.2
    have hrp : 0 < r p.1 := hr_pos p.1 hpF
    have hmeas_BV : μH[(m : ℝ)] (B_V p) = ENNReal.ofReal (planeBallConst V m * r p.1 ^ m) :=
      hausdorffMeasure_inter_closedBall_eq hV (proj_mem V p.1) hrp
    have halg : 2 * lam * (2 * h p.1) ^ m = K_fac * r p.1 ^ m := by
      have hbase : 2 * h p.1 = (10 / (κ * t)) * r p.1 := by
        dsimp [r]; field_simp [hκt_pos.ne']; ring
      rw [hbase, mul_pow]; dsimp [K_fac]; ring
    calc μH[(m : ℝ)] (F ∩ C_cyl p.1)
        ≤ ENNReal.ofReal (K_fac * r p.1 ^ m) := halg ▸ hcyl_bound p.1 hpF
      _ = ENNReal.ofReal K_fac * ENNReal.ofReal (r p.1 ^ m) := ENNReal.ofReal_mul hK_nonneg
      _ ≤ ENNReal.ofReal K_fac * ENNReal.ofReal (planeBallConst V m * r p.1 ^ m) := by
          gcongr; exact le_mul_of_one_le_left (pow_nonneg hrp.le m) hpV_ge
      _ = ENNReal.ofReal K_fac * μH[(m : ℝ)] (B_V p) := by rw [hmeas_BV]
  have hE'_le_F : μH[(m : ℝ)] E' ≤ μH[(m : ℝ)] F := by
    have hcov : E' ⊆ F ∪ (E' \ F) := fun q hq ↦ by
      by_cases hqF : q ∈ F
      · exact Or.inl hqF
      · exact Or.inr ⟨hq, hqF⟩
    calc μH[(m : ℝ)] E' ≤ μH[(m : ℝ)] F + μH[(m : ℝ)] (E' \ F) :=
          (measure_mono hcov).trans (measure_union_le _ _)
      _ = μH[(m : ℝ)] F := by rw [hEF_null, add_zero]
  calc μH[(m : ℝ)] E'
      ≤ μH[(m : ℝ)] F := hE'_le_F
    _ ≤ μH[(m : ℝ)] (⋃ p : S, F ∩ C_cyl p.1) := measure_mono hF_cov
    _ ≤ ∑' p : S, μH[(m : ℝ)] (F ∩ C_cyl p.1) := measure_iUnion_le _
    _ ≤ ∑' p : S, ENNReal.ofReal K_fac * μH[(m : ℝ)] (B_V p) := tsum_le_tsum hterm_le
    _ = ENNReal.ofReal K_fac * ∑' p : S, μH[(m : ℝ)] (B_V p) := ENNReal.tsum_mul_left
    _ = ENNReal.ofReal K_fac * μH[(m : ℝ)] (⋃ p : S, B_V p) := by
        rw [measure_iUnion hBV_disj hBV_meas]
    _ ≤ ENNReal.ofReal K_fac *
          μH[(m : ℝ)] ((V : Set (ParabolicSpace n)) ∩ closedBall (proj V a) δ) := by
        gcongr
    _ = ENNReal.ofReal K_fac * ENNReal.ofReal (planeBallConst V m * δ ^ m) := by
        rw [hausdorffMeasure_inter_closedBall_eq hV (proj_mem V a) hδ]
    _ ≤ ENNReal.ofReal K_fac * ENNReal.ofReal ((2 : ℝ) ^ m * δ ^ m) := by
        gcongr
    _ = ENNReal.ofReal (C * lam * δ ^ m) := by
        rw [← ENNReal.ofReal_mul hK_nonneg]
        congr 1
        dsimp [K_fac, C]
        rw [show (20 / (κ * t) : ℝ) = 2 * (10 / (κ * t)) by ring, mul_pow]
        ring

/-- **Lemma 3.9 (`\label{M2lemma}`, `main.tex` lines 349–357)**: if $0 < t < 1$,
$\sqrt{1 - t^2} / t < L$, $V \in P(n, m)$, $E \subseteq \mathbb{P}^n$ is purely
$(m, L)$-unrectifiable, and $\mathcal{H}^m(E \cap X(a, r, V^\perp, t)) \le \lambda r^m$ for all
$a \in E$ and $0 < r < \delta$, then $\mathcal{H}^m(E \cap B(a, \delta / 6)) \le C(m, L, t) \,
\lambda \, \delta^m$ for all $a \in \mathbb{P}^n$. -/
theorem exists_cone_unrectifiable_ball_bound {t L : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hLt : √(1 - t ^ 2) / t < L) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Submodule ℝ (ParabolicSpace n)}, IsHomogeneousPlane n m V →
      ∀ {δ lam : ℝ}, 0 < δ → 0 < lam → ∀ {E : Set (ParabolicSpace n)},
      IsPurelyParabolicLipUnrectifiableWith n m L E →
      (∀ a ∈ E, ∀ r : ℝ, 0 < r → r < δ →
        μH[(m : ℝ)] (E ∩ parabolicTruncatedCone a r (orthCompl V) t) ≤
          ENNReal.ofReal (lam * r ^ m)) →
      ∀ a : ParabolicSpace n,
        μH[(m : ℝ)] (E ∩ closedBall a (δ / 6)) ≤ ENNReal.ofReal (C * lam * δ ^ m) := by
  obtain ⟨C, hC, hmain⟩ := exists_cone_unrectifiable_ball_bound_over (n := n) (m := m) ht0 ht1 hLt
  refine ⟨C, hC, fun {V} hV {δ lam} hδ hlam {E} hE_unrect hE_cone a ↦
    hmain hV hδ hlam (fun G hG ↦ ?_) hE_cone a⟩
  have hL : 0 < L := (isLipschitzGraphOver_iff.1 hG).1
  refine isPurelyParabolicLipUnrectifiableWith_iff.1 hE_unrect G
    (isParabolicLipRectifiableWith_iff.2 ⟨hL, {G}, countable_singleton G, ?_, by simp⟩)
  intro G' hG'
  rw [mem_singleton_iff.1 hG']
  exact isLipschitzGraphWith_iff.2 ⟨V, hG⟩

end UnrectifiableConeLemma

/-! ### 3. Cone Characterization of $(m, L)$-Rectifiability (Theorem 3.8 `\label{mLthm}`) -/

section ConeRectifiabilityTheorem
variable {n m : ℕ}

private lemma hausdorffMeasure_singleton_eq_zero_of_pos {k : ℕ} (hk : 1 ≤ k)
    (a : ParabolicSpace n) : μH[(k : ℝ)] ({a} : Set (ParabolicSpace n)) = 0 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hle := ((LipschitzWith.const a).lipschitzOnWith
    (s := ({0} : Set ℝ))).hausdorffMeasure_image_le hk_pos.le
  rwa [show (fun _ : ℝ ↦ a) '' ({0} : Set ℝ) = {a} by simp,
    ENNReal.coe_zero, ENNReal.zero_rpow_of_pos hk_pos, zero_mul, nonpos_iff_eq_zero] at hle

private lemma isLipschitzGraphOver_closure {V : Submodule ℝ (ParabolicSpace n)} {L : ℝ}
    {G : Set (ParabolicSpace n)} (hG : IsLipschitzGraphOver n m L V G) :
    IsLipschitzGraphOver n m L V (closure G) := by
  obtain ⟨hL, hV, A, g, hg, rfl⟩ := isLipschitzGraphOver_iff.1 hG
  have hlip_G : ∀ p ∈ parabolicGraph A g, ∀ q ∈ parabolicGraph A g,
      (proj (orthCompl V) (q - p)).homNorm ≤ L * (proj V (q - p)).homNorm := by
    intro p hp q hq
    rcases mem_parabolicGraph.1 hp with ⟨x, hxA, rfl⟩
    rcases mem_parabolicGraph.1 hq with ⟨y, hyA, rfl⟩
    have hx := hg.proj_graphMap hxA
    have hy := hg.proj_graphMap hyA
    have hO : proj (orthCompl V) (y + g y - (x + g x)) = g y - g x := by
      simpa [graphMap_apply] using
        (by rw [map_sub, hy.2, hx.2] : proj (orthCompl V) (graphMap g y - graphMap g x) = _)
    have hV_diff : proj V (y + g y - (x + g x)) = y - x := by
      simpa [graphMap_apply] using
        (by rw [map_sub, hy.1, hx.1] : proj V (graphMap g y - graphMap g x) = _)
    rw [hO, hV_diff, ← dist_eq, ← dist_eq]
    exact (isParabolicLipschitzGraphFun_iff.1 hg).2.2 y hyA x hxA
  have hlip_cl₁ : ∀ p ∈ parabolicGraph A g, ∀ q ∈ closure (parabolicGraph A g),
      (proj (orthCompl V) (q - p)).homNorm ≤ L * (proj V (q - p)).homNorm := fun p hp ↦
    closure_minimal (fun q hq ↦ hlip_G p hp q hq)
      (isClosed_le ((continuous_homNorm.comp (proj _).continuous).comp
        (continuous_id.sub continuous_const))
        (continuous_const.mul ((continuous_homNorm.comp (proj V).continuous).comp
          (continuous_id.sub continuous_const))))
  have hlip_cl : ∀ p ∈ closure (parabolicGraph A g), ∀ q ∈ closure (parabolicGraph A g),
      (proj (orthCompl V) (q - p)).homNorm ≤ L * (proj V (q - p)).homNorm := fun p hp q hq ↦
    closure_minimal (fun p' hp' ↦ hlip_cl₁ p' hp' q hq)
      (isClosed_le ((continuous_homNorm.comp (proj _).continuous).comp
        (continuous_const.sub continuous_id))
        (continuous_const.mul ((continuous_homNorm.comp (proj V).continuous).comp
          (continuous_const.sub continuous_id)))) hp
  let H : Set (ParabolicSpace n) := closure (parabolicGraph A g)
  have hinj : InjOn (proj V) H := fun p hp q hq heq ↦ by
    have hle := hlip_cl p hp q hq
    have hV0 : proj V (q - p) = 0 := by rw [map_sub, heq, sub_self]
    rw [hV0, homNorm_zero, mul_zero] at hle
    have hO0 : proj (orthCompl V) (q - p) = 0 :=
      homNorm_eq_zero.1 (le_antisymm hle (homNorm_nonneg _))
    have hqp0 : q - p = 0 := by rw [← proj_add_proj_orthCompl V (q - p), hV0, hO0, add_zero]
    exact (sub_eq_zero.1 hqp0).symm
  classical
  let invV : ParabolicSpace n → ParabolicSpace n :=
    fun x ↦ if hx : ∃ p ∈ H, proj V p = x then hx.choose else 0
  have hinv_spec : ∀ p ∈ H, invV (proj V p) = p := fun p hp ↦ by
    have hex : ∃ q ∈ H, proj V q = proj V p := ⟨p, hp, rfl⟩
    have heq : invV (proj V p) = hex.choose := by simp [invV, hex]
    exact heq.trans (hinj hex.choose_spec.1 hp hex.choose_spec.2)
  let g' : ParabolicSpace n → ParabolicSpace n := fun x ↦ proj (orthCompl V) (invV x)
  refine isLipschitzGraphOver_iff.2 ⟨hL, hV, proj V '' H, g',
    isParabolicLipschitzGraphFun_iff.2 ⟨?_, ?_, ?_⟩, ?_⟩
  · rintro _ ⟨p, _, rfl⟩; exact proj_mem V p
  · rintro _ ⟨p, _, rfl⟩; exact proj_mem (orthCompl V) _
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    dsimp only [g']
    rw [hinv_spec p hp, hinv_spec q hq, dist_eq, dist_eq, ← map_sub, ← map_sub]
    exact hlip_cl q hq p hp
  · ext p
    rw [mem_parabolicGraph]
    constructor
    · intro hp
      refine ⟨proj V p, ⟨p, hp, rfl⟩, ?_⟩
      dsimp only [g']
      rw [hinv_spec p hp, proj_add_proj_orthCompl]
    · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      dsimp only [g']
      rwa [hinv_spec q hq, proj_add_proj_orthCompl]

private lemma isClosed_openFamily_measure_le (μ : Measure (ParabolicSpace n))
    (U : ParabolicSpace n → Set (ParabolicSpace n)) (hU_meas : ∀ a, MeasurableSet (U a))
    (hU_nhds : ∀ a z, z ∈ U a → ∀ᶠ b in 𝓝 a, z ∈ U b) (c : ℝ≥0∞) :
    IsClosed {a : ParabolicSpace n | μ (U a) ≤ c} := by
  refine isClosed_of_closure_subset fun a ha ↦ ?_
  obtain ⟨seq, hseq_mem, hseq_lim⟩ := mem_closure_iff_seq_limit.1 ha
  have hind_le : ∀ z : ParabolicSpace n,
      (U a).indicator (1 : ParabolicSpace n → ℝ≥0∞) z ≤
        liminf (fun j : ℕ ↦ (U (seq j)).indicator (1 : ParabolicSpace n → ℝ≥0∞) z) atTop :=
    fun z ↦ by
      by_cases hz : z ∈ U a
      · have hev : (fun j : ℕ ↦ (U (seq j)).indicator (1 : ParabolicSpace n → ℝ≥0∞) z) =ᶠ[atTop]
            fun _ ↦ (1 : ℝ≥0∞) := by
          filter_upwards [hseq_lim.eventually (hU_nhds a z hz)] with j hj
          exact indicator_of_mem hj _
        rw [indicator_of_mem hz, Pi.one_apply, Filter.liminf_congr hev, liminf_const]
      · rw [indicator_of_notMem hz]; exact zero_le
  calc μ (U a)
      = ∫⁻ z, (U a).indicator 1 z ∂μ := (lintegral_indicator_one (hU_meas a)).symm
    _ ≤ ∫⁻ z, liminf (fun j : ℕ ↦ (U (seq j)).indicator 1 z) atTop ∂μ := lintegral_mono hind_le
    _ ≤ liminf (fun j : ℕ ↦ ∫⁻ z, (U (seq j)).indicator 1 z ∂μ) atTop :=
        lintegral_liminf_le fun j ↦ measurable_one.indicator (hU_meas (seq j))
    _ = liminf (fun j : ℕ ↦ μ (U (seq j))) atTop := by
        congr 1; ext j; exact lintegral_indicator_one (hU_meas (seq j))
    _ ≤ c := Filter.liminf_le_of_frequently_le' (Eventually.of_forall hseq_mem).frequently

private lemma isClosed_coneBall_measure_le (μ : Measure (ParabolicSpace n))
    (W : Submodule ℝ (ParabolicSpace n)) (t r : ℝ) (c : ℝ≥0∞) :
    IsClosed {a : ParabolicSpace n | μ (parabolicCone a (orthCompl W) t ∩ ball a r) ≤ c} := by
  refine isClosed_openFamily_measure_le μ
    (fun a ↦ parabolicCone a (orthCompl W) t ∩ ball a r)
    (fun a ↦ ((isOpen_parabolicCone a (orthCompl W) t).inter isOpen_ball).measurableSet)
    (fun a z hz ↦ ?_) c
  have hev1 : ∀ᶠ b : ParabolicSpace n in 𝓝 a, z ∈ parabolicCone b (orthCompl W) t := by
    have hlt := mem_parabolicCone.1 hz.1
    have hcont : Continuous fun b : ParabolicSpace n ↦
        (proj (orthCompl (orthCompl W)) (z - b)).homNorm :=
      (continuous_homNorm.comp (proj _).continuous).comp (continuous_const.sub continuous_id)
    have hcont2 : Continuous fun b : ParabolicSpace n ↦ t * (z - b).homNorm :=
      continuous_const.mul (continuous_homNorm.comp (continuous_const.sub continuous_id))
    filter_upwards [(isOpen_lt hcont hcont2).mem_nhds hlt] with b hb
    exact mem_parabolicCone.2 hb
  have hev2 : ∀ᶠ b : ParabolicSpace n in 𝓝 a, z ∈ ball b r :=
    (isOpen_lt (continuous_const.dist continuous_id) continuous_const).mem_nhds (mem_ball.1 hz.2)
  exact hev1.and hev2

private lemma ae_cone_density_zero_of_pred_cover {P : Submodule ℝ (ParabolicSpace n) → Prop}
    (hP_hom : ∀ {V}, P V → IsHomogeneousPlane n m V) {L s : ℝ} (hLs : L < s)
    {E : Set (ParabolicSpace n)} (hE_meas : NullMeasurableSet E μH[(m : ℝ)])
    (hE_fin : μH[(m : ℝ)] E ≠ ⊤) {S : Set (Set (ParabolicSpace n))} (hS_cnt : S.Countable)
    (hS_graph : ∀ G ∈ S, ∃ V, P V ∧ IsLipschitzGraphOver n m L V G)
    (hS_cov : μH[(m : ℝ)] (E \ ⋃₀ S) = 0) :
    ∀ᵐ a ∂μH[(m : ℝ)], a ∈ E → ∃ V : Submodule ℝ (ParabolicSpace n), P V ∧
      Tendsto (fun r : ℝ ↦
        μH[(m : ℝ)] ((E ∩ closedBall a r) \ parabolicCone a V s) / ENNReal.ofReal r ^ m)
        (𝓝[>] 0) (𝓝 0) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨G₀, hG₀⟩
  · rw [sUnion_empty, sdiff_empty] at hS_cov
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hS_cov] with a ha haE
    exact (ha haE).elim
  obtain ⟨V₀, hPV₀, _⟩ := hS_graph G₀ hG₀
  have hm1 : 1 ≤ m := (hP_hom hPV₀).bounds.1
  have : Countable S := hS_cnt.to_subtype
  choose V_of hPV_of hG_of using fun G : S ↦ hS_graph G.1 G.2
  have hae_each : ∀ G : S, ∀ᵐ a ∂μH[(m : ℝ)], a ∈ closure G.1 →
      Tendsto (fun r : ℝ ↦
        μH[(m : ℝ)] ((E ∩ closedBall a r) \ parabolicCone a (V_of G) s) / ENNReal.ofReal r ^ m)
        (𝓝[>] 0) (𝓝 0) := fun G ↦ by
    let H : Set (ParabolicSpace n) := closure G.1
    have hH_graph : IsLipschitzGraphOver n m L (V_of G) H :=
      isLipschitzGraphOver_closure (hG_of G)
    have hdiff_meas : NullMeasurableSet (E \ H) μH[(m : ℝ)] :=
      hE_meas.diff isClosed_closure.nullMeasurableSet
    have hdiff_fin : μH[(m : ℝ)] (E \ H) ≠ ⊤ :=
      ne_top_of_le_ne_top hE_fin (measure_mono sdiff_subset)
    filter_upwards [ae_hasParabolicDensity_zero_compl_of_nullMeasurableSet
      (Nat.cast_nonneg m) hdiff_meas hdiff_fin] with a ha haH
    have hd0 : HasParabolicDensity (m : ℝ) (E \ H) a 0 := ha fun h ↦ h.2 haH
    rw [hasParabolicDensity_iff] at hd0
    have hmul := ENNReal.Tendsto.mul_const hd0 (b := (2 : ℝ≥0∞) ^ m)
      (Or.inr (ENNReal.pow_ne_top ENNReal.ofNat_ne_top))
    rw [zero_mul] at hmul
    have hlim_diff : Tendsto (fun r : ℝ ↦
        μH[(m : ℝ)] ((E \ H) ∩ closedBall a r) / ENNReal.ofReal r ^ m) (𝓝[>] 0) (𝓝 0) := by
      refine hmul.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      have h2_ne : (2 : ℝ≥0∞) ^ m ≠ 0 := pow_ne_zero m two_ne_zero
      have h2_top : (2 : ℝ≥0∞) ^ m ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
      rw [ENNReal.ofReal_rpow_of_pos (by positivity : 0 < 2 * r), Real.rpow_natCast, mul_pow,
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat,
        ENNReal.ofReal_pow hr.le, div_eq_mul_inv, ENNReal.mul_inv (Or.inl h2_ne) (Or.inl h2_top),
        div_eq_mul_inv]
      have hcomm : ((2 : ℝ≥0∞) ^ m)⁻¹ * (ENNReal.ofReal r ^ m)⁻¹ * (2 : ℝ≥0∞) ^ m =
          (ENNReal.ofReal r ^ m)⁻¹ * (((2 : ℝ≥0∞) ^ m)⁻¹ * (2 : ℝ≥0∞) ^ m) := by ring
      rw [mul_assoc, hcomm, ENNReal.inv_mul_cancel h2_ne h2_top, mul_one]
    have hcone_empty := parabolicGraph_diff_singleton_subset_parabolicCone hH_graph haH hLs
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_diff
      (Eventually.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [self_mem_nhdsWithin] with r (_ : 0 < r)
    refine ENNReal.div_le_div_right ?_ _
    have hsub : (E ∩ closedBall a r) \ parabolicCone a (V_of G) s ⊆
        {a} ∪ ((E \ H) ∩ closedBall a r) := by
      rintro q ⟨⟨hqE, hqB⟩, hqC⟩
      by_cases hqa : q = a
      · exact Or.inl hqa
      · by_cases hqH : q ∈ H
        · exfalso
          have hmem : q ∈ (H \ {a}) \ parabolicCone a (V_of G) s := ⟨⟨hqH, hqa⟩, hqC⟩
          rw [hcone_empty] at hmem; exact hmem
        · exact Or.inr ⟨⟨hqE, hqH⟩, hqB⟩
    calc μH[(m : ℝ)] ((E ∩ closedBall a r) \ parabolicCone a (V_of G) s)
        ≤ μH[(m : ℝ)] ({a} : Set (ParabolicSpace n)) + μH[(m : ℝ)] ((E \ H) ∩ closedBall a r) :=
          (measure_mono hsub).trans (measure_union_le _ _)
      _ = μH[(m : ℝ)] ((E \ H) ∩ closedBall a r) := by
          rw [hausdorffMeasure_singleton_eq_zero_of_pos hm1 a, zero_add]
  filter_upwards [ae_all_iff.2 hae_each, measure_eq_zero_iff_ae_notMem.1 hS_cov]
    with a ha_all ha_cov haE
  have haU : a ∈ ⋃₀ S := by
    by_contra hnot
    exact ha_cov ⟨haE, hnot⟩
  obtain ⟨G, hGS, haG⟩ := mem_sUnion.1 haU
  exact ⟨V_of ⟨G, hGS⟩, hPV_of ⟨G, hGS⟩, ha_all ⟨G, hGS⟩ (subset_closure haG)⟩

private lemma exists_pred_graph_cover_of_ae_cone_density_zero
    {P : Submodule ℝ (ParabolicSpace n) → Prop}
    (hP_hom : ∀ {V}, P V → IsHomogeneousPlane n m V)
    (hP_closed : IsClosed {W : HomogeneousPlane n m | P W.1})
    {s L : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hsL : s / √(1 - s ^ 2) < L)
    {E : Set (ParabolicSpace n)} (hE_meas : NullMeasurableSet E μH[(m : ℝ)])
    (hE_fin : μH[(m : ℝ)] E ≠ ⊤)
    (hae : ∀ᵐ a ∂μH[(m : ℝ)], a ∈ E → ∃ V : Submodule ℝ (ParabolicSpace n), P V ∧
      Tendsto (fun r : ℝ ↦
        μH[(m : ℝ)] ((E ∩ closedBall a r) \ parabolicCone a V s) / ENNReal.ofReal r ^ m)
        (𝓝[>] 0) (𝓝 0)) :
    0 < L ∧ ∃ S : Set (Set (ParabolicSpace n)), S.Countable ∧
      (∀ G ∈ S, ∃ V, P V ∧ IsLipschitzGraphOver n m L V G) ∧ μH[(m : ℝ)] (E \ ⋃₀ S) = 0 := by
  have h1s_pos : 0 < 1 - s ^ 2 := by nlinarith
  have hL_pos : 0 < L := (div_pos hs0 (Real.sqrt_pos.2 h1s_pos)).trans hsL
  refine ⟨hL_pos, ?_⟩
  let 𝒢 : Set (Set (ParabolicSpace n)) :=
    {G | IsClosed G ∧ ∃ V, P V ∧ IsLipschitzGraphOver n m L V G}
  let 𝒞 : Set (Set (ParabolicSpace n)) := {U | ∃ S ⊆ 𝒢, S.Countable ∧ U = ⋃₀ S}
  have hempty_mem : (∅ : Set (ParabolicSpace n)) ∈ 𝒞 :=
    ⟨∅, empty_subset _, countable_empty, by simp⟩
  let f_val (U : Set (ParabolicSpace n)) : ℝ := (μH[(m : ℝ)] (E ∩ U)).toReal
  have hf_bdd : BddAbove (f_val '' 𝒞) := by
    refine ⟨(μH[(m : ℝ)] E).toReal, ?_⟩
    rintro _ ⟨U, _, rfl⟩
    exact ENNReal.toReal_mono hE_fin (measure_mono inter_subset_left)
  let M : ℝ := sSup (f_val '' 𝒞)
  have hex_seq : ∀ k : ℕ, ∃ U ∈ 𝒞, M - 1 / ((k : ℝ) + 1) < f_val U := fun k ↦ by
    have hlt : M - 1 / ((k : ℝ) + 1) < M := sub_lt_self M (by positivity)
    obtain ⟨_, ⟨U, hU, rfl⟩, hgt⟩ :=
      exists_lt_of_lt_csSup (Set.Nonempty.image f_val ⟨∅, hempty_mem⟩) hlt
    exact ⟨U, hU, hgt⟩
  choose U_seq hU_mem hU_gt using hex_seq
  choose S_seq hS_sub hS_cnt hU_eq using hU_mem
  let S₀ : Set (Set (ParabolicSpace n)) := ⋃ k : ℕ, S_seq k
  have hS₀_sub : S₀ ⊆ 𝒢 := iUnion_subset hS_sub
  have hS₀_cnt : S₀.Countable := countable_iUnion hS_cnt
  let U_max : Set (ParabolicSpace n) := ⋃₀ S₀
  have hU_max_mem : U_max ∈ 𝒞 := ⟨S₀, hS₀_sub, hS₀_cnt, rfl⟩
  have hU_max_meas : MeasurableSet U_max := by
    have : Countable S₀ := hS₀_cnt.to_subtype
    dsimp only [U_max]; rw [sUnion_eq_iUnion]
    exact MeasurableSet.iUnion fun G ↦ (hS₀_sub G.2).1.measurableSet
  have hM_eq : f_val U_max = M := by
    refine le_antisymm (le_csSup hf_bdd ⟨U_max, hU_max_mem, rfl⟩)
      (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    have hsub_k : U_seq k ⊆ U_max := by
      rw [hU_eq k]; exact sUnion_mono (subset_iUnion S_seq k)
    have hle_k : f_val (U_seq k) ≤ f_val U_max :=
      ENNReal.toReal_mono (ne_top_of_le_ne_top hE_fin (measure_mono inter_subset_left))
        (measure_mono (inter_subset_inter_right E hsub_k))
    linarith [hU_gt k]
  let E' : Set (ParabolicSpace n) := E \ U_max
  have hE'_meas : NullMeasurableSet E' μH[(m : ℝ)] := hE_meas.diff hU_max_meas.nullMeasurableSet
  have hE'_fin : μH[(m : ℝ)] E' ≠ ⊤ := ne_top_of_le_ne_top hE_fin (measure_mono sdiff_subset)
  have hE'_unrect : ∀ {V : Submodule ℝ (ParabolicSpace n)}, P V →
      ∀ G : Set (ParabolicSpace n), IsLipschitzGraphOver n m L V G →
      μH[(m : ℝ)] (E' ∩ G) = 0 := fun {V} hPV G hG ↦ by
    let H : Set (ParabolicSpace n) := closure G
    have hH_mem : H ∈ 𝒢 := ⟨isClosed_closure, V, hPV, isLipschitzGraphOver_closure hG⟩
    have hUH_mem : U_max ∪ H ∈ 𝒞 :=
      ⟨insert H S₀, insert_subset hH_mem hS₀_sub, hS₀_cnt.insert H, by
        dsimp [U_max]; rw [sUnion_insert, union_comm]⟩
    have hle_M : f_val (U_max ∪ H) ≤ M := le_csSup hf_bdd ⟨U_max ∪ H, hUH_mem, rfl⟩
    have hsplit : E ∩ (U_max ∪ H) = (E ∩ U_max) ∪ (E' ∩ H) := by
      ext p; simp only [mem_inter_iff, mem_union, E', Set.mem_sdiff]; tauto
    have hdisj : Disjoint (E ∩ U_max) (E' ∩ H) :=
      disjoint_left.2 fun _ hp1 hp2 ↦ hp2.1.2 hp1.2
    have hmeas2 : NullMeasurableSet (E' ∩ H) μH[(m : ℝ)] :=
      hE'_meas.inter isClosed_closure.nullMeasurableSet
    have hsum_meas : μH[(m : ℝ)] (E ∩ (U_max ∪ H)) =
        μH[(m : ℝ)] (E ∩ U_max) + μH[(m : ℝ)] (E' ∩ H) := by
      rw [hsplit, measure_union₀ hmeas2 hdisj.aedisjoint]
    have hfin1 : μH[(m : ℝ)] (E ∩ U_max) ≠ ⊤ :=
      ne_top_of_le_ne_top hE_fin (measure_mono inter_subset_left)
    have hfin2 : μH[(m : ℝ)] (E' ∩ H) ≠ ⊤ :=
      ne_top_of_le_ne_top hE'_fin (measure_mono inter_subset_left)
    have hreal : f_val (U_max ∪ H) = f_val U_max + (μH[(m : ℝ)] (E' ∩ H)).toReal := by
      dsimp [f_val]; rw [hsum_meas, ENNReal.toReal_add hfin1 hfin2]
    have h0_real : (μH[(m : ℝ)] (E' ∩ H)).toReal = 0 :=
      le_antisymm (by linarith [hM_eq]) ENNReal.toReal_nonneg
    have h0_H : μH[(m : ℝ)] (E' ∩ H) = 0 :=
      (ENNReal.toReal_eq_zero_iff _).1 h0_real |>.resolve_right hfin2
    exact measure_mono_null (inter_subset_inter_right E' subset_closure) h0_H
  refine ⟨S₀, hS₀_cnt, fun G hG ↦ (hS₀_sub hG).2, ?_⟩
  change μH[(m : ℝ)] E' = 0
  have h1L_pos : 0 < 1 + L ^ 2 := by positivity
  let u_top : ℝ := L / √(1 + L ^ 2)
  have hu_top_lt_one : u_top < 1 := by
    rw [div_lt_one (Real.sqrt_pos.2 h1L_pos)]
    exact lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _)
      (by rw [Real.sq_sqrt h1L_pos.le]; linarith)
  have hs_lt_utop : s < u_top := by
    have hlt1 : s < L * √(1 - s ^ 2) := (div_lt_iff₀ (Real.sqrt_pos.2 h1s_pos)).1 hsL
    have hsq : s ^ 2 < L ^ 2 * (1 - s ^ 2) := by
      have := pow_lt_pow_left₀ hlt1 hs0.le two_ne_zero
      rwa [mul_pow, Real.sq_sqrt h1s_pos.le] at this
    have hsq2 : s ^ 2 < u_top ^ 2 := by
      dsimp [u_top]; rw [div_pow, Real.sq_sqrt h1L_pos.le, lt_div_iff₀ h1L_pos]; nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 (div_pos hL_pos (Real.sqrt_pos.2 h1L_pos)).le hsq2
  let u : ℝ := (s + u_top) / 2
  have hsu : s < u := by dsimp [u]; linarith
  have hu0 : 0 < u := hs0.trans hsu
  have hu1 : u < 1 := by dsimp [u]; linarith
  have hu_utop : u < u_top := by dsimp [u]; linarith
  let t : ℝ := √(1 - u ^ 2)
  have h1u_pos : 0 < 1 - u ^ 2 := by nlinarith
  have ht0 : 0 < t := Real.sqrt_pos.2 h1u_pos
  have ht1 : t < 1 := by
    rw [show (1 : ℝ) = √1 by simp]
    exact Real.sqrt_lt_sqrt h1u_pos.le (by nlinarith)
  have hLt : √(1 - t ^ 2) / t < L := by
    have hnum : √(1 - t ^ 2) = u := by
      dsimp [t]; rw [Real.sq_sqrt h1u_pos.le, sub_sub_cancel, Real.sqrt_sq hu0.le]
    rw [hnum, div_lt_iff₀ ht0]
    have hsq : u ^ 2 < (L * t) ^ 2 := by
      have hutop_sq : u_top ^ 2 = L ^ 2 / (1 + L ^ 2) := by
        dsimp [u_top]; rw [div_pow, Real.sq_sqrt h1L_pos.le]
      have hu_sq : u ^ 2 < L ^ 2 / (1 + L ^ 2) :=
        hutop_sq ▸ pow_lt_pow_left₀ hu_utop hu0.le two_ne_zero
      rw [lt_div_iff₀ h1L_pos] at hu_sq
      dsimp only [t]; rw [mul_pow, Real.sq_sqrt h1u_pos.le]; nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 (mul_pos hL_pos ht0).le hsq
  obtain ⟨η, hη, hcone_sub⟩ := exists_parabolicCone_subset_of_lt (n := n) (m := m) hs0 hsu
  let K_planes : Set (HomogeneousPlane n m) := {W | P W.1}
  have hK_comp : IsCompact K_planes := hP_closed.isCompact
  obtain ⟨t_fin, ht_sub, ht_cov⟩ :=
    hK_comp.elim_nhds_subcover (fun W ↦ ball W η) (fun W _ ↦ ball_mem_nhds W hη)
  let F_planes : Set (HomogeneousPlane n m) := (t_fin : Set (HomogeneousPlane n m))
  have hF_fin : F_planes.Finite := t_fin.finite_toSet
  have hF_sub : F_planes ⊆ K_planes := fun W hW ↦ ht_sub W hW
  have hF_cov : K_planes ⊆ ⋃ W ∈ F_planes, ball W η := ht_cov
  obtain ⟨C, hC_pos, hM2⟩ := exists_cone_unrectifiable_ball_bound_over (n := n) (m := m) ht0 ht1 hLt
  let lam : ℝ := (2 : ℝ) ^ (-(m : ℝ)) / (2 * C * (3 : ℝ) ^ m)
  have hlam_pos : 0 < lam := by positivity
  let μ : Measure (ParabolicSpace n) := μH[(m : ℝ)].restrict E'
  let δ_seq (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  let C_set (W : HomogeneousPlane n m) (k : ℕ) : Set (ParabolicSpace n) :=
    {a | ∀ q : ℚ, 0 < (q : ℝ) → (q : ℝ) < δ_seq k →
      μ (parabolicCone a (orthCompl W.1) t ∩ ball a (q : ℝ)) ≤
        ENNReal.ofReal ((lam / (2 : ℝ) ^ m) * (q : ℝ) ^ m)}
  have hC_closed : ∀ W k, IsClosed (C_set W k) := fun W k ↦ by
    simp only [C_set, Set.ofPred_forall]
    exact isClosed_iInter fun q ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
      isClosed_coneBall_measure_le μ W.1 t (q : ℝ) _
  let A_piece (W : HomogeneousPlane n m) (k : ℕ) : Set (ParabolicSpace n) := E' ∩ C_set W k
  have hA_null : ∀ W ∈ F_planes, ∀ k : ℕ, μH[(m : ℝ)] (A_piece W k) = 0 := fun W hW k ↦ by
    have hPW : P W.1 := hF_sub hW
    have hA_meas : NullMeasurableSet (A_piece W k) μH[(m : ℝ)] :=
      hE'_meas.inter (hC_closed W k).nullMeasurableSet
    have hA_fin : μH[(m : ℝ)] (A_piece W k) ≠ ⊤ :=
      ne_top_of_le_ne_top hE'_fin (measure_mono inter_subset_left)
    have hcone_bound : ∀ {δ' : ℝ}, 0 < δ' → δ' ≤ δ_seq k →
        ∀ a ∈ A_piece W k, ∀ r : ℝ, 0 < r → r < δ' →
          μH[(m : ℝ)] (A_piece W k ∩ parabolicTruncatedCone a r (orthCompl W.1) t) ≤
            ENNReal.ofReal (lam * r ^ m) := fun {δ'} _ hδ' a ha r hr0 hrδ' ↦ by
      have hr_lt : r < min (δ_seq k) (2 * r) := lt_min (hrδ'.trans_le hδ') (by linarith)
      obtain ⟨q, hrq, hq_lt⟩ := exists_rat_btwn hr_lt
      have hq_pos : 0 < (q : ℝ) := hr0.trans hrq
      have hq_δ : (q : ℝ) < δ_seq k := hq_lt.trans_le (min_le_left _ _)
      have hq_2r : (q : ℝ) ≤ 2 * r := (hq_lt.trans_le (min_le_right _ _)).le
      let U_aq : Set (ParabolicSpace n) := parabolicCone a (orthCompl W.1) t ∩ ball a (q : ℝ)
      have hU_meas : MeasurableSet U_aq :=
        ((isOpen_parabolicCone a (orthCompl W.1) t).inter isOpen_ball).measurableSet
      have hsub : A_piece W k ∩ parabolicTruncatedCone a r (orthCompl W.1) t ⊆ U_aq ∩ E' := by
        rintro z ⟨hzA, hzT⟩
        obtain ⟨hzC, hzB⟩ := mem_parabolicTruncatedCone.1 hzT
        exact ⟨⟨hzC, mem_ball.2 ((mem_closedBall.1 hzB).trans_lt hrq)⟩, hzA.1⟩
      calc μH[(m : ℝ)] (A_piece W k ∩ parabolicTruncatedCone a r (orthCompl W.1) t)
          ≤ μH[(m : ℝ)] (U_aq ∩ E') := measure_mono hsub
        _ = μ U_aq := (Measure.restrict_apply hU_meas).symm
        _ ≤ ENNReal.ofReal ((lam / (2 : ℝ) ^ m) * (q : ℝ) ^ m) := ha.2 q hq_pos hq_δ
        _ ≤ ENNReal.ofReal ((lam / (2 : ℝ) ^ m) * (2 * r) ^ m) := by gcongr
        _ = ENNReal.ofReal (lam * r ^ m) := by
            congr 1; rw [mul_pow]; field_simp [pow_ne_zero m two_ne_zero]
    have hgraph_null : ∀ G : Set (ParabolicSpace n), IsLipschitzGraphOver n m L W.1 G →
        μH[(m : ℝ)] (A_piece W k ∩ G) = 0 := fun G hG ↦
      measure_mono_null (inter_subset_inter_left G inter_subset_left) (hE'_unrect hPW G hG)
    have hd_lt : ∀ a ∈ A_piece W k,
        upperDensity (m : ℝ) (A_piece W k) a < ENNReal.ofReal ((2 : ℝ) ^ (-(m : ℝ))) :=
      fun a ha ↦ by
        have hδk_pos : 0 < δ_seq k := by dsimp [δ_seq]; positivity
        have hev : ∀ᶠ r : ℝ in 𝓝[>] 0,
            μH[(m : ℝ)] (A_piece W k ∩ closedBall a r) / ENNReal.ofReal (2 * r) ^ (m : ℝ) ≤
              ENNReal.ofReal ((2 : ℝ) ^ (-(m : ℝ)) / 2) := by
          filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < δ_seq k / 6)] with r ⟨hr0, hr_lt⟩
          have h6r_pos : 0 < 6 * r := by positivity
          have h6r_le : 6 * r ≤ δ_seq k := by linarith
          have hball_le := hM2 W.2 h6r_pos hlam_pos hgraph_null (hcone_bound h6r_pos h6r_le) a
          rw [show 6 * r / 6 = r by ring] at hball_le
          have h2r_pos : 0 < (2 * r) ^ m := pow_pos (by positivity) m
          calc μH[(m : ℝ)] (A_piece W k ∩ closedBall a r) / ENNReal.ofReal (2 * r) ^ (m : ℝ)
              ≤ ENNReal.ofReal (C * lam * (6 * r) ^ m) / ENNReal.ofReal ((2 * r) ^ m) := by
                rw [ENNReal.ofReal_rpow_of_pos (by positivity : 0 < 2 * r), Real.rpow_natCast]
                exact ENNReal.div_le_div_right hball_le _
            _ = ENNReal.ofReal ((C * lam * (6 * r) ^ m) / (2 * r) ^ m) :=
                (ENNReal.ofReal_div_of_pos h2r_pos).symm
            _ = ENNReal.ofReal ((2 : ℝ) ^ (-(m : ℝ)) / 2) := by
                congr 1
                dsimp [lam]
                rw [show (6 * r : ℝ) = 3 * (2 * r) by ring, mul_pow]
                have h3_ne : (3 : ℝ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
                field_simp [h2r_pos.ne', hC_pos.ne', h3_ne]
        calc upperDensity (m : ℝ) (A_piece W k) a
            ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(m : ℝ)) / 2) := by
              rw [upperDensity_def]
              exact Filter.limsup_le_of_le (by isBoundedDefault) hev
          _ < ENNReal.ofReal ((2 : ℝ) ^ (-(m : ℝ))) :=
              (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (half_lt_self (by positivity))
    have hae_lo := ae_le_upperDensity_of_nullMeasurableSet hA_meas hA_fin
    refine measure_mono_null (fun a ha ↦ ?_) (ae_iff.1 hae_lo)
    push Not
    exact ⟨ha, hd_lt a ha⟩
  have hcov_ae : ∀ᵐ a ∂μH[(m : ℝ)], a ∈ E' → ∃ W ∈ F_planes, ∃ k : ℕ, a ∈ A_piece W k := by
    filter_upwards [hae] with a ha haE'
    obtain ⟨V, hPV, hlim⟩ := ha haE'.1
    let V_pl : HomogeneousPlane n m := ⟨V, hP_hom hPV⟩
    have hVK : V_pl ∈ K_planes := hPV
    obtain ⟨W, hWF, hdist⟩ := mem_iUnion₂.1 (hF_cov hVK)
    have hlim_W : Tendsto (fun r : ℝ ↦
        μH[(m : ℝ)] ((E' ∩ closedBall a r) \ parabolicCone a W.1 u) / ENNReal.ofReal r ^ m)
        (𝓝[>] 0) (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
        (Eventually.of_forall fun _ ↦ zero_le) (Eventually.of_forall fun r ↦ ?_)
      refine ENNReal.div_le_div_right (measure_mono ?_) _
      exact sdiff_le_sdiff (inter_subset_inter_left _ sdiff_subset)
        (hcone_sub V_pl W (mem_ball.1 hdist) a)
    have hpos_eps : 0 < ENNReal.ofReal (lam / (2 : ℝ) ^ m) :=
      ENNReal.ofReal_pos.2 (by positivity)
    obtain ⟨δ₀, hδ₀_pos, hδ₀_spec⟩ :=
      Metric.mem_nhdsWithin_iff.1 (hlim_W.eventually (gt_mem_nhds hpos_eps))
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ₀_pos
    refine ⟨W, hWF, k, haE', fun q hq_pos hq_δ ↦ ?_⟩
    have hq_in : (q : ℝ) ∈ ball (0 : ℝ) δ₀ ∩ Ioi 0 :=
      ⟨by rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hq_pos]; exact hq_δ.trans hk, hq_pos⟩
    have hlt_q := hδ₀_spec hq_in
    have hden0 : ENNReal.ofReal (q : ℝ) ^ m ≠ 0 :=
      pow_ne_zero m (ENNReal.ofReal_pos.2 hq_pos).ne'
    have hdentop : ENNReal.ofReal (q : ℝ) ^ m ≠ ⊤ :=
      ENNReal.pow_ne_top ENNReal.ofReal_ne_top
    have hle_q : μH[(m : ℝ)] ((E' ∩ closedBall a (q : ℝ)) \ parabolicCone a W.1 u) ≤
        ENNReal.ofReal ((lam / (2 : ℝ) ^ m) * (q : ℝ) ^ m) := by
      have h1 := ((ENNReal.div_lt_iff (Or.inl hden0) (Or.inl hdentop)).1 hlt_q).le
      rwa [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hq_pos.le]
    let U_aq : Set (ParabolicSpace n) := parabolicCone a (orthCompl W.1) t ∩ ball a (q : ℝ)
    have hU_meas : MeasurableSet U_aq :=
      ((isOpen_parabolicCone a (orthCompl W.1) t).inter isOpen_ball).measurableSet
    have hcone_eq : parabolicCone a (orthCompl W.1) t = (closure (parabolicCone a W.1 u))ᶜ :=
      parabolicCone_orthCompl_eq_compl_closure W.2 a hu0 hu1
    have hsub : U_aq ∩ E' ⊆ (E' ∩ closedBall a (q : ℝ)) \ parabolicCone a W.1 u := by
      rintro z ⟨⟨hzC, hzB⟩, hzE'⟩
      rw [hcone_eq] at hzC
      exact ⟨⟨hzE', ball_subset_closedBall hzB⟩, fun hzU ↦ hzC (subset_closure hzU)⟩
    calc μ U_aq = μH[(m : ℝ)] (U_aq ∩ E') := Measure.restrict_apply hU_meas
      _ ≤ μH[(m : ℝ)] ((E' ∩ closedBall a (q : ℝ)) \ parabolicCone a W.1 u) := measure_mono hsub
      _ ≤ ENNReal.ofReal ((lam / (2 : ℝ) ^ m) * (q : ℝ) ^ m) := hle_q
  let U_all : Set (ParabolicSpace n) := ⋃ W ∈ F_planes, ⋃ k : ℕ, A_piece W k
  have hU_null : μH[(m : ℝ)] U_all = 0 :=
    (measure_biUnion_null_iff hF_fin.countable).2 fun W hW ↦ measure_iUnion_null (hA_null W hW)
  have hdiff_null : μH[(m : ℝ)] (E' \ U_all) = 0 := by
    refine measure_mono_null (fun a ⟨haE', haU⟩ ↦ ?_) (ae_iff.1 hcov_ae)
    push Not
    refine ⟨haE', fun W hW k haA ↦ haU (mem_iUnion₂.2 ⟨W, hW, mem_iUnion.2 ⟨k, haA⟩⟩)⟩
  have hcov_E' : E' ⊆ (E' \ U_all) ∪ U_all := fun a ha ↦ by
    by_cases haU : a ∈ U_all
    · exact Or.inr haU
    · exact Or.inl ⟨ha, haU⟩
  exact nonpos_iff_eq_zero.1 <|
    ((measure_mono hcov_E').trans (measure_union_le _ _)).trans_eq (by rw [hdiff_null, hU_null,
      add_zero])

/-- **Theorem 3.8(1) (`\label{mLthm}`, `main.tex` lines 334–337)**: if $L < s$,
$E \subseteq \mathbb{P}^n$ is $\mathcal{H}^m$-null-measurable with $\mathcal{H}^m(E) < \infty$,
and $E$ is $(m, L)$-rectifiable, then at $\mathcal{H}^m$-almost every $a \in E$ there exists
$V \in P(n, m)$ such that
$\lim_{r \to 0^+} r^{-m} \mathcal{H}^m((E \cap B(a, r)) \setminus X(a, V, s)) = 0$. -/
theorem ae_cone_density_zero_of_isParabolicLipRectifiableWith {L s : ℝ} (hLs : L < s)
    {E : Set (ParabolicSpace n)} (hE_meas : NullMeasurableSet E μH[(m : ℝ)])
    (hE_fin : μH[(m : ℝ)] E ≠ ⊤) (hE : IsParabolicLipRectifiableWith n m L E) :
    ∀ᵐ a ∂μH[(m : ℝ)], a ∈ E → ∃ V : Submodule ℝ (ParabolicSpace n),
      IsHomogeneousPlane n m V ∧
        Tendsto (fun r : ℝ ↦
          μH[(m : ℝ)] ((E ∩ closedBall a r) \ parabolicCone a V s) / ENNReal.ofReal r ^ m)
          (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨_, S, hS_cnt, hS_graph, hS_cov⟩ := isParabolicLipRectifiableWith_iff.1 hE
  exact ae_cone_density_zero_of_pred_cover (fun h ↦ h) hLs hE_meas hE_fin hS_cnt
    (fun G hG ↦ by
      obtain ⟨V, hVG⟩ := isLipschitzGraphWith_iff.1 (hS_graph G hG)
      exact ⟨V, (isLipschitzGraphOver_iff.1 hVG).2.1, hVG⟩)
    hS_cov

/-- **Theorem 3.8(2) (`\label{mLthm}`, `main.tex` lines 338–339)**: if $0 < s < 1$,
$s / \sqrt{1 - s^2} < L$, $E \subseteq \mathbb{P}^n$ is $\mathcal{H}^m$-null-measurable with
$\mathcal{H}^m(E) < \infty$, and at $\mathcal{H}^m$-almost every $a \in E$ there exists
$V \in P(n, m)$ such that
$\lim_{r \to 0^+} r^{-m} \mathcal{H}^m((E \cap B(a, r)) \setminus X(a, V, s)) = 0$, then $E$ is
$(m, L)$-rectifiable. -/
theorem isParabolicLipRectifiableWith_of_ae_cone_density_zero {s L : ℝ} (hs0 : 0 < s)
    (hs1 : s < 1) (hsL : s / √(1 - s ^ 2) < L) {E : Set (ParabolicSpace n)}
    (hE_meas : NullMeasurableSet E μH[(m : ℝ)]) (hE_fin : μH[(m : ℝ)] E ≠ ⊤)
    (hae : ∀ᵐ a ∂μH[(m : ℝ)], a ∈ E → ∃ V : Submodule ℝ (ParabolicSpace n),
      IsHomogeneousPlane n m V ∧
        Tendsto (fun r : ℝ ↦
          μH[(m : ℝ)] ((E ∩ closedBall a r) \ parabolicCone a V s) / ENNReal.ofReal r ^ m)
          (𝓝[>] 0) (𝓝 0)) :
    IsParabolicLipRectifiableWith n m L E := by
  have hclosed : IsClosed {W : HomogeneousPlane n m | IsHomogeneousPlane n m W.1} := by
    rw [show {W : HomogeneousPlane n m | IsHomogeneousPlane n m W.1} = univ from
      eq_univ_of_forall fun W ↦ W.2]
    exact isClosed_univ
  obtain ⟨hL, S, hS_cnt, hS_graph, hS_cov⟩ :=
    exists_pred_graph_cover_of_ae_cone_density_zero (fun h ↦ h) hclosed hs0 hs1 hsL hE_meas
      hE_fin hae
  refine isParabolicLipRectifiableWith_iff.2 ⟨hL, S, hS_cnt, fun G hG ↦ ?_, hS_cov⟩
  obtain ⟨V, _, hVG⟩ := hS_graph G hG
  exact isLipschitzGraphWith_iff.2 ⟨V, hVG⟩

/-- Horizontal refinement of Theorem 3.8(1): a countable cover by horizontal $(m, L)$-Lipschitz
graphs yields vanishing cone-complement density over $V \in H(n, m)$ for $L < s$. -/
theorem ae_horizontal_cone_density_zero_of_graph_cover {L s : ℝ} (hLs : L < s)
    {E : Set (ParabolicSpace n)} (hE_meas : NullMeasurableSet E μH[(m : ℝ)])
    (hE_fin : μH[(m : ℝ)] E ≠ ⊤) {S : Set (Set (ParabolicSpace n))} (hS_cnt : S.Countable)
    (hS_graph : ∀ G ∈ S, IsHorizontalLipschitzGraphWith n m L G)
    (hS_cov : μH[(m : ℝ)] (E \ ⋃₀ S) = 0) :
    ∀ᵐ a ∂μH[(m : ℝ)], a ∈ E → ∃ V : Submodule ℝ (ParabolicSpace n),
      IsHorizontalPlane n m V ∧
        Tendsto (fun r : ℝ ↦
          μH[(m : ℝ)] ((E ∩ closedBall a r) \ parabolicCone a V s) / ENNReal.ofReal r ^ m)
          (𝓝[>] 0) (𝓝 0) :=
  ae_cone_density_zero_of_pred_cover Or.inl hLs hE_meas hE_fin hS_cnt
    (fun G hG ↦ by
      obtain ⟨hL, V, hhV, A, g, hg, hG_eq⟩ := isHorizontalLipschitzGraphWith_iff.1 (hS_graph G hG)
      exact ⟨V, hhV, isLipschitzGraphOver_iff.2 ⟨hL, Or.inl hhV, A, g, hg, hG_eq⟩⟩)
    hS_cov

/-- Horizontal refinement of Theorem 3.8(2): vanishing cone-complement density over horizontal
planes $V \in H(n, m)$ implies a countable cover by horizontal $(m, L)$-Lipschitz graphs for
$s / \sqrt{1 - s^2} < L$. -/
theorem exists_horizontal_graph_cover_of_ae_cone_density_zero {s L : ℝ} (hs0 : 0 < s)
    (hs1 : s < 1) (hsL : s / √(1 - s ^ 2) < L) {E : Set (ParabolicSpace n)}
    (hE_meas : NullMeasurableSet E μH[(m : ℝ)]) (hE_fin : μH[(m : ℝ)] E ≠ ⊤)
    (hae : ∀ᵐ a ∂μH[(m : ℝ)], a ∈ E → ∃ V : Submodule ℝ (ParabolicSpace n),
      IsHorizontalPlane n m V ∧
        Tendsto (fun r : ℝ ↦
          μH[(m : ℝ)] ((E ∩ closedBall a r) \ parabolicCone a V s) / ENNReal.ofReal r ^ m)
          (𝓝[>] 0) (𝓝 0)) :
    ∃ S : Set (Set (ParabolicSpace n)), S.Countable ∧
      (∀ G ∈ S, IsHorizontalLipschitzGraphWith n m L G) ∧ μH[(m : ℝ)] (E \ ⋃₀ S) = 0 := by
  obtain ⟨hL, S, hS_cnt, hS_graph, hS_cov⟩ :=
    exists_pred_graph_cover_of_ae_cone_density_zero Or.inl
      (isClosed_homogeneousPlane_set fun hd ↦ isHorizontalPlane_iff_of_dist_lt_one hd)
      hs0 hs1 hsL hE_meas hE_fin hae
  refine ⟨S, hS_cnt, fun G hG ↦ ?_, hS_cov⟩
  obtain ⟨V, hhV, hVG⟩ := hS_graph G hG
  obtain ⟨_, _, A, g, hg, hG_eq⟩ := isLipschitzGraphOver_iff.1 hVG
  exact isHorizontalLipschitzGraphWith_iff.2 ⟨hL, V, hhV, A, g, hg, hG_eq⟩

/-- Vertical refinement of Theorem 3.8(1): a countable cover by vertical $(m, L)$-Lipschitz graphs
yields vanishing cone-complement density over $V \in V(n, m)$ for $L < s$. -/
theorem ae_vertical_cone_density_zero_of_graph_cover {L s : ℝ} (hLs : L < s)
    {E : Set (ParabolicSpace n)} (hE_meas : NullMeasurableSet E μH[(m : ℝ)])
    (hE_fin : μH[(m : ℝ)] E ≠ ⊤) {S : Set (Set (ParabolicSpace n))} (hS_cnt : S.Countable)
    (hS_graph : ∀ G ∈ S, IsVerticalLipschitzGraphWith n m L G)
    (hS_cov : μH[(m : ℝ)] (E \ ⋃₀ S) = 0) :
    ∀ᵐ a ∂μH[(m : ℝ)], a ∈ E → ∃ V : Submodule ℝ (ParabolicSpace n),
      IsVerticalPlane n m V ∧
        Tendsto (fun r : ℝ ↦
          μH[(m : ℝ)] ((E ∩ closedBall a r) \ parabolicCone a V s) / ENNReal.ofReal r ^ m)
          (𝓝[>] 0) (𝓝 0) :=
  ae_cone_density_zero_of_pred_cover Or.inr hLs hE_meas hE_fin hS_cnt
    (fun G hG ↦ by
      obtain ⟨hL, V, hvV, A, g, hg, hG_eq⟩ := isVerticalLipschitzGraphWith_iff.1 (hS_graph G hG)
      exact ⟨V, hvV, isLipschitzGraphOver_iff.2 ⟨hL, Or.inr hvV, A, g, hg, hG_eq⟩⟩)
    hS_cov

/-- Vertical refinement of Theorem 3.8(2): vanishing cone-complement density over vertical planes
$V \in V(n, m)$ implies a countable cover by vertical $(m, L)$-Lipschitz graphs for
$s / \sqrt{1 - s^2} < L$. -/
theorem exists_vertical_graph_cover_of_ae_cone_density_zero {s L : ℝ} (hs0 : 0 < s)
    (hs1 : s < 1) (hsL : s / √(1 - s ^ 2) < L) {E : Set (ParabolicSpace n)}
    (hE_meas : NullMeasurableSet E μH[(m : ℝ)]) (hE_fin : μH[(m : ℝ)] E ≠ ⊤)
    (hae : ∀ᵐ a ∂μH[(m : ℝ)], a ∈ E → ∃ V : Submodule ℝ (ParabolicSpace n),
      IsVerticalPlane n m V ∧
        Tendsto (fun r : ℝ ↦
          μH[(m : ℝ)] ((E ∩ closedBall a r) \ parabolicCone a V s) / ENNReal.ofReal r ^ m)
          (𝓝[>] 0) (𝓝 0)) :
    ∃ S : Set (Set (ParabolicSpace n)), S.Countable ∧
      (∀ G ∈ S, IsVerticalLipschitzGraphWith n m L G) ∧ μH[(m : ℝ)] (E \ ⋃₀ S) = 0 := by
  obtain ⟨hL, S, hS_cnt, hS_graph, hS_cov⟩ :=
    exists_pred_graph_cover_of_ae_cone_density_zero Or.inr
      (isClosed_homogeneousPlane_set fun hd ↦ isVerticalPlane_iff_of_dist_lt_one hd)
      hs0 hs1 hsL hE_meas hE_fin hae
  refine ⟨S, hS_cnt, fun G hG ↦ ?_, hS_cov⟩
  obtain ⟨V, hvV, hVG⟩ := hS_graph G hG
  obtain ⟨_, _, A, g, hg, hG_eq⟩ := isLipschitzGraphOver_iff.1 hVG
  exact isVerticalLipschitzGraphWith_iff.2 ⟨hL, V, hvV, A, g, hg, hG_eq⟩

end ConeRectifiabilityTheorem

end ParabolicSpace

end Papers.arxiv_2103_16401
