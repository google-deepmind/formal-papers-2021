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

public import Papers.arxiv_2103_16401.EuclideanRectifiability

import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.Geometry.MeasureTheory.Rectifiable.Bilipschitz
import TauCeti.Geometry.MeasureTheory.Rectifiable.Density
import TauCeti.Geometry.MeasureTheory.Rectifiable.MeasurableTangent
import TauCeti.Geometry.MeasureTheory.Rectifiable.TangentCone

/-!
# Euclidean Cones and Parabolic Rectifiability of Euclidean Rectifiable Sets

This module formalizes Lemma 6.3 (`\label{euccone}`, lines 783–808) and Theorem 6.2
(`\label{eucpr1}`, lines 773–833) of Section 6 (`\label{euclid}`) in Pertti Mattila's
*Parabolic rectifiability, tangent planes and tangent measures* (`arXiv:2103.16401v4`):

* `ParabolicSpace.isVerticalPlane_sup_verticalAxis_of_not_le_horizontal` and
  `ParabolicSpace.exists_euclideanCone_inter_closedBall_subset_parabolicCone`: Lemma 6.3, showing
  that around any non-horizontal $m$-plane $V \le \mathbb{P}^n$ ($1 \le m \le n$), the Euclidean
  cone $X_E(a, V, s^2) \cap \overline{B}(a, r)$ is contained in the vertical parabolic cone
  $X(a, (V \cap H) \oplus T, s)$.
* `ParabolicSpace.IsEuclideanRectifiable.isVerticallyParabolicRectifiable_succ`,
  `ParabolicSpace.IsEuclideanRectifiable.isParabolicRectifiable_succ`, and
  `ParabolicSpace.hausdorffMeasure_succ_eq_zero_of_ae_approxTangent_le_horizontal`: Theorem 6.2.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2103_16401

open Filter Function LinearMap MeasureTheory Measure Metric Module Set TopologicalSpace
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace ParabolicSpace

noncomputable section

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

private lemma norm_starProj_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (U : Submodule ℝ H) [CompleteSpace U] (v : H) :
    ‖U.starProjection v‖ ≤ ‖v‖ := by
  rw [← Submodule.coe_orthogonalProjectionOnto_apply, Submodule.norm_coe]
  exact (U.orthogonalProjectionOnto.le_opNorm v).trans
    (mul_le_of_le_one_left (norm_nonneg v) U.orthogonalProjectionOnto_norm_le)

private lemma norm_orthProj_eq_infDist {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (U : Submodule ℝ H) [CompleteSpace U] (v : H) :
    ‖v - U.starProjection v‖ = Metric.infDist v (U : Set H) := by
  refine le_antisymm ?_
    ((Metric.infDist_le_dist_of_mem (U.starProjection_apply_mem v)).trans_eq (dist_eq_norm v _))
  refine (Metric.le_infDist ⟨0, U.zero_mem⟩).2 fun w hw ↦ ?_
  rw [dist_eq_norm]
  have h_orth : v - U.starProjection v ∈ Uᗮ := Submodule.sub_starProjection_mem_orthogonal v
  have h_mem : U.starProjection v - w ∈ U := U.sub_mem (U.starProjection_apply_mem v) hw
  have h_in : ⟪v - U.starProjection v, U.starProjection v - w⟫ = 0 :=
    Submodule.inner_left_of_mem_orthogonal h_mem h_orth
  have hsq : ‖v - U.starProjection v‖ ^ 2 ≤ ‖v - w‖ ^ 2 := by
    have heq : v - w = (v - U.starProjection v) + (U.starProjection v - w) := by abel
    rw [heq]
    conv_rhs => rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h_in, ← sq, ← sq]
    linarith [sq_nonneg ‖U.starProjection v - w‖]
  exact (abs_le_of_sq_le_sq' hsq (norm_nonneg _)).2

end Helpers

/-! ### 2. Euclidean vs. Parabolic Cones (Lemma 6.3 `\label{euccone}`) -/

section Lemma6_3
variable {n m : ℕ}

/-- Vertical subspace construction of Lemma 6.3 (`\label{euccone}`, `main.tex` lines 784–785): for
$1 \le m \le n$ and an $m$-dimensional subspace $V \le \mathbb{P}^n$ with $V \not\le H$,
$W = (V \cap H) \oplus T$ belongs to $V(n, m + 1)$. -/
theorem isVerticalPlane_sup_verticalAxis_of_not_le_horizontal
    (hm1 : 1 ≤ m) (hmn : m ≤ n) {V : Submodule ℝ (ParabolicSpace n)}
    (hdim : finrank ℝ V = m) (hnotH : ¬ V ≤ horizontalHyperplane n) :
    IsVerticalPlane n (m + 1) ((V ⊓ horizontalHyperplane n) ⊔ verticalAxis n) := by
  have hex_v : ∃ v ∈ V, v.t ≠ 0 := by
    by_contra h
    push Not at h
    exact hnotH fun v hv ↦ mem_horizontalHyperplane.2 (h v hv)
  obtain ⟨v₀, hv₀V, hv₀t⟩ := hex_v
  have hsup_top : V ⊔ horizontalHyperplane n = ⊤ := Submodule.eq_top_iff'.2 fun p ↦ by
    let c : ℝ := p.t / v₀.t
    have hp_sub : p - c • v₀ ∈ horizontalHyperplane n := by
      rw [mem_horizontalHyperplane, sub_t, smul_t]
      dsimp [c]; field_simp [hv₀t]; ring
    rw [show p = c • v₀ + (p - c • v₀) by abel]
    exact Submodule.add_mem_sup (V.smul_mem c hv₀V) hp_sub
  have hfin_inf : finrank ℝ (V ⊓ horizontalHyperplane n : Submodule ℝ (ParabolicSpace n)) =
      m - 1 := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq V (horizontalHyperplane n)
    rw [hsup_top, finrank_top, finrank_parabolicSpace, hdim, finrank_horizontalHyperplane] at h
    omega
  have hfin_W : finrank ℝ
      (((V ⊓ horizontalHyperplane n) ⊔ verticalAxis n) : Submodule ℝ (ParabolicSpace n)) = m := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq
      (V ⊓ horizontalHyperplane n) (verticalAxis n)
    have hbot : (V ⊓ horizontalHyperplane n) ⊓ verticalAxis n = ⊥ := by
      rw [inf_assoc, inf_horizontalHyperplane_verticalAxis, inf_bot_eq]
    rw [hbot, finrank_bot, add_zero, hfin_inf, finrank_verticalAxis] at h
    omega
  exact ⟨by omega, by omega, le_sup_right, hfin_W⟩

private lemma exists_unit_orthogonal_generator_of_not_le_horizontal
    (hm1 : 1 ≤ m) {V : Submodule ℝ (ParabolicSpace n)}
    (hdim : finrank ℝ V = m) (hnotH : ¬ V ≤ horizontalHyperplane n) :
    ∃ e₀ : ParabolicEuclidean n,
      ‖e₀‖ = 1 ∧
      e₀ ∈ toEuclideanSubmodule V ∧
      e₀ ∈ (toEuclideanSubmodule (V ⊓ horizontalHyperplane n))ᗮ ∧
      (toEuclidean.symm e₀).t ≠ 0 ∧
      ‖(toEuclidean.symm e₀).x‖ ≤ 1 ∧
      toEuclideanSubmodule (V ⊓ horizontalHyperplane n) ⊔ (ℝ ∙ e₀) =
        toEuclideanSubmodule V := by
  let VE : Submodule ℝ (ParabolicEuclidean n) := toEuclideanSubmodule V
  let VHE : Submodule ℝ (ParabolicEuclidean n) :=
    toEuclideanSubmodule (V ⊓ horizontalHyperplane n)
  have hdim_VE : finrank ℝ VE = m :=
    (Submodule.equivMapOfInjective _ toEuclidean.injective V).symm.finrank_eq.trans hdim
  have hfin_VH : finrank ℝ (V ⊓ horizontalHyperplane n : Submodule ℝ (ParabolicSpace n)) =
      m - 1 := by
    have hsup_top : V ⊔ horizontalHyperplane n = ⊤ := by
      have hex_v : ∃ v ∈ V, v.t ≠ 0 := by
        by_contra h; push Not at h
        exact hnotH fun v hv ↦ mem_horizontalHyperplane.2 (h v hv)
      obtain ⟨v₀, hv₀V, hv₀t⟩ := hex_v
      refine Submodule.eq_top_iff'.2 fun p ↦ ?_
      let c : ℝ := p.t / v₀.t
      have hp_sub : p - c • v₀ ∈ horizontalHyperplane n := by
        rw [mem_horizontalHyperplane, sub_t, smul_t]; dsimp [c]; field_simp [hv₀t]; ring
      rw [show p = c • v₀ + (p - c • v₀) by abel]
      exact Submodule.add_mem_sup (V.smul_mem c hv₀V) hp_sub
    have h := Submodule.finrank_sup_add_finrank_inf_eq V (horizontalHyperplane n)
    rw [hsup_top, finrank_top, finrank_parabolicSpace, hdim, finrank_horizontalHyperplane] at h
    omega
  have hdim_VHE : finrank ℝ VHE = m - 1 :=
    (Submodule.equivMapOfInjective _ toEuclidean.injective _).symm.finrank_eq.trans hfin_VH
  have hfin_PE : finrank ℝ (ParabolicEuclidean n) = n + 1 :=
    toEuclidean.symm.toLinearEquiv.finrank_eq.trans (finrank_parabolicSpace n)
  have hdim_orth : finrank ℝ VHE + finrank ℝ VHEᗮ = n + 1 :=
    (Submodule.finrank_add_finrank_orthogonal VHE).trans hfin_PE
  have hne_bot : VE ⊓ VHEᗮ ≠ ⊥ := by
    intro hbot
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq VE VHEᗮ
    have hle : finrank ℝ ↥(VE ⊔ VHEᗮ) ≤ n + 1 :=
      (Submodule.finrank_le (VE ⊔ VHEᗮ)).trans_eq hfin_PE
    rw [hbot, finrank_bot, add_zero, hdim_VE] at hsup
    omega
  obtain ⟨e₀_raw, he₀_mem, he₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  let e₀ : ParabolicEuclidean n := ‖e₀_raw‖⁻¹ • e₀_raw
  have he₀_norm : ‖e₀‖ = 1 := norm_smul_inv_norm he₀_ne
  have he₀_VE : e₀ ∈ VE := VE.smul_mem _ he₀_mem.1
  have he₀_orth : e₀ ∈ VHEᗮ := VHEᗮ.smul_mem _ he₀_mem.2
  have heV : toEuclidean.symm e₀ ∈ V := mem_toEuclideanSubmodule.1 he₀_VE
  have het_ne : (toEuclidean.symm e₀).t ≠ 0 := by
    intro het0
    have heVH : toEuclidean.symm e₀ ∈ V ⊓ horizontalHyperplane n :=
      ⟨heV, mem_horizontalHyperplane.2 het0⟩
    have he₀_VHE : e₀ ∈ VHE := by
      have h1 : toEuclidean (toEuclidean.symm e₀) ∈ VHE := mem_toEuclideanSubmodule.2
        (by rw [ContinuousLinearEquiv.symm_apply_apply]; exact heVH)
      rwa [ContinuousLinearEquiv.apply_symm_apply] at h1
    have hbot_mem : e₀ ∈ (⊥ : Submodule ℝ (ParabolicEuclidean n)) :=
      Submodule.inf_orthogonal_eq_bot VHE ▸ ⟨he₀_VHE, he₀_orth⟩
    rw [(Submodule.mem_bot ℝ).1 hbot_mem, norm_zero] at he₀_norm
    exact zero_ne_one he₀_norm
  have hex_le : ‖(toEuclidean.symm e₀).x‖ ≤ 1 := by
    have hsq : ‖(toEuclidean.symm e₀).x‖ ^ 2 ≤ ‖e₀‖ ^ 2 := by
      have h := norm_toEuclidean_sq (toEuclidean.symm e₀)
      rw [ContinuousLinearEquiv.apply_symm_apply] at h
      linarith [sq_nonneg (toEuclidean.symm e₀).t]
    rw [he₀_norm, one_pow] at hsq
    simpa [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hsq
  have hspan_VE : VHE ⊔ (ℝ ∙ e₀) = VE := by
    have hle : VHE ⊔ (ℝ ∙ e₀) ≤ VE :=
      sup_le (Submodule.map_mono inf_le_left) ((Submodule.span_singleton_le_iff_mem _ _).2 he₀_VE)
    have hinf_bot : VHE ⊓ (ℝ ∙ e₀) = ⊥ := by
      rw [eq_bot_iff]
      intro z ⟨hz1, hz2⟩
      exact Submodule.inf_orthogonal_eq_bot VHE ▸
        ⟨hz1, (Submodule.span_singleton_le_iff_mem _ _).2 he₀_orth hz2⟩
    have hsup_dim := Submodule.finrank_sup_add_finrank_inf_eq VHE (ℝ ∙ e₀)
    rw [hinf_bot, finrank_bot, add_zero, hdim_VHE, finrank_span_singleton (by
      intro h0; rw [h0, norm_zero] at he₀_norm; exact zero_ne_one he₀_norm)] at hsup_dim
    exact Submodule.eq_of_le_of_finrank_eq hle (by omega)
  exact ⟨e₀, he₀_norm, he₀_VE, he₀_orth, het_ne, hex_le, hspan_VE⟩

private lemma euclideanCone_subset_parabolicCone_of_generator
    {V W : Submodule ℝ (ParabolicSpace n)}
    (hW_eq : W = (V ⊓ horizontalHyperplane n) ⊔ verticalAxis n)
    (hvW : IsVerticalPlane n (m + 1) W)
    {VE VHE : Submodule ℝ (ParabolicEuclidean n)}
    (hVE_eq : VE = toEuclideanSubmodule V)
    (hVHE_eq : VHE = toEuclideanSubmodule (V ⊓ horizontalHyperplane n))
    {e₀ : ParabolicEuclidean n} (he₀_norm : ‖e₀‖ = 1) (he₀_orth : e₀ ∈ VHEᗮ)
    (hspan_VE : VHE ⊔ (ℝ ∙ e₀) = VE)
    {e : ParabolicSpace n} (he_def : e = toEuclidean.symm e₀)
    (het_ne : e.t ≠ 0) (hex_le : ‖e.x‖ ≤ 1) :
    ∃ sV ∈ Ioo (0 : ℝ) 1, ∀ s ∈ Ioo 0 sV, ∃ r > 0, ∀ a : ParabolicSpace n,
      euclideanCone a V (s ^ 2) ∩ closedBall a r ⊆ parabolicCone a W s := by
  have het_pos : 0 < |e.t| := abs_pos.2 het_ne
  let sV : ℝ := min (1 / 8) (|e.t| / 12)
  have hsV_pos : 0 < sV := lt_min (by norm_num) (by positivity)
  have hsV_lt : sV < 1 := (min_le_left _ _).trans_lt (by norm_num)
  refine ⟨sV, ⟨hsV_pos, hsV_lt⟩, fun s ⟨hs0, hs_lt⟩ ↦ ?_⟩
  have hs_8 : s < 1 / 8 := hs_lt.trans_le (min_le_left _ _)
  have hs_et : s < |e.t| / 12 := hs_lt.trans_le (min_le_right _ _)
  let r : ℝ := min (1 / 2) (s ^ 2 * |e.t| / 32)
  have hr_pos : 0 < r := lt_min (by norm_num) (by positivity)
  refine ⟨r, hr_pos, fun a p ⟨hp_cone, hp_ball⟩ ↦ ?_⟩
  obtain ⟨u, hu_def⟩ : ∃ x : ParabolicSpace n, x = p - a := ⟨_, rfl⟩
  have hu_cone : Metric.infDist (toEuclidean u) (VE : Set _) < s ^ 2 * ‖toEuclidean u‖ := by
    rw [hVE_eq, hu_def]; exact mem_euclideanCone.1 hp_cone
  have hu_hom : u.homNorm ≤ r := by
    rw [hu_def, ← dist_eq]; exact mem_closedBall.1 hp_ball
  have hu_le_one : dist p a ≤ 1 := by
    rw [dist_eq, ← hu_def]; exact hu_hom.trans ((min_le_left _ _).trans (by norm_num))
  have hu_euc_le : ‖toEuclidean u‖ ≤ r := by
    have h1 := euclideanDist_le_dist_of_dist_le_one hu_le_one
    rw [euclideanDist_def, dist_eq_norm, ← map_sub, ← hu_def, dist_eq, ← hu_def] at h1
    exact h1.trans hu_hom
  obtain ⟨prV, hprV_def⟩ :
      ∃ x : ParabolicEuclidean n, x = VE.starProjection (toEuclidean u) := ⟨_, rfl⟩
  obtain ⟨q₀, hq₀_def⟩ :
      ∃ x : ParabolicEuclidean n, x = toEuclidean u - prV := ⟨_, rfl⟩
  have hq₀_orth : q₀ ∈ VEᗮ := by
    rw [hq₀_def, hprV_def]; exact Submodule.sub_starProjection_mem_orthogonal (toEuclidean u)
  have hq₀_norm : ‖q₀‖ < s ^ 2 * ‖toEuclidean u‖ := by
    rw [hq₀_def, hprV_def, norm_orthProj_eq_infDist VE (toEuclidean u)]
    exact hu_cone
  have hprV_mem : prV ∈ VHE ⊔ (ℝ ∙ e₀) := by
    rw [hspan_VE, hprV_def]; exact VE.starProjection_apply_mem _
  obtain ⟨v₀, hv₀_VHE, w₀, hw₀_span, hv₀w₀⟩ := Submodule.mem_sup.1 hprV_mem
  obtain ⟨lam, rfl⟩ := Submodule.mem_span_singleton.1 hw₀_span
  obtain ⟨v, hv_def⟩ : ∃ x : ParabolicSpace n, x = toEuclidean.symm v₀ := ⟨_, rfl⟩
  obtain ⟨q, hq_def⟩ : ∃ x : ParabolicSpace n, x = toEuclidean.symm q₀ := ⟨_, rfl⟩
  have hv_VH : v ∈ V ⊓ horizontalHyperplane n :=
    hv_def ▸ mem_toEuclideanSubmodule.1 (hVHE_eq ▸ hv₀_VHE)
  have hvt : v.t = 0 := mem_horizontalHyperplane.1 hv_VH.2
  have hu_decomp : u = v + lam • e + q := by
    apply toEuclidean.injective
    rw [map_add, map_add, map_smul, hv_def, he_def, hq_def,
      ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply,
      ContinuousLinearEquiv.apply_symm_apply, hv₀w₀, hq₀_def, add_sub_cancel]
  have hinner_ve₀ : ⟪v₀, lam • e₀⟫ = 0 := by
    rw [real_inner_smul_right, Submodule.inner_right_of_mem_orthogonal hv₀_VHE he₀_orth, mul_zero]
  have hprV_sq : ‖prV‖ ^ 2 = ‖v.x‖ ^ 2 + lam ^ 2 := by
    have hv₀_sq : ‖v₀‖ ^ 2 = ‖v.x‖ ^ 2 := by
      have h := norm_toEuclidean_sq v
      rw [hv_def, ContinuousLinearEquiv.apply_symm_apply, ← hv_def, hvt,
        zero_pow two_ne_zero, add_zero] at h
      exact h
    rw [← hv₀w₀, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hinner_ve₀,
      ← sq, ← sq, hv₀_sq, norm_smul, Real.norm_eq_abs, he₀_norm, mul_one, sq_abs]
  have hlam_le_r : |lam| ≤ r := by
    have h1 : lam ^ 2 ≤ ‖toEuclidean u‖ ^ 2 := by
      have hle_pr : ‖prV‖ ≤ ‖toEuclidean u‖ := hprV_def ▸ norm_starProj_le VE (toEuclidean u)
      have h2 := pow_le_pow_left₀ (norm_nonneg _) hle_pr 2
      rw [hprV_sq] at h2
      linarith [sq_nonneg ‖v.x‖]
    exact abs_le.2 (abs_le_of_sq_le_sq'
      (h1.trans (pow_le_pow_left₀ (norm_nonneg _) hu_euc_le 2)) hr_pos.le)
  have hq₀_lt : ‖q₀‖ < 2 * s ^ 2 * (‖v.x‖ + |lam|) := by
    have htri : ‖toEuclidean u‖ ≤ ‖prV‖ + ‖q₀‖ := by
      have heq : toEuclidean u = prV + q₀ := by rw [hq₀_def]; abel
      rw [heq]; exact norm_add_le prV q₀
    have hpr_le : ‖prV‖ ≤ ‖v.x‖ + |lam| := by
      have hsq : ‖prV‖ ^ 2 ≤ (‖v.x‖ + |lam|) ^ 2 := by
        rw [hprV_sq, add_sq, sq_abs]
        linarith [mul_nonneg (norm_nonneg v.x) (abs_nonneg lam)]
      exact (abs_le_of_sq_le_sq' hsq (add_nonneg (norm_nonneg _) (abs_nonneg _))).2
    have hs2 : s ^ 2 < 1 / 2 := by
      have h1 : s ^ 2 < (1 / 8 : ℝ) ^ 2 := sq_lt_sq' (by linarith) hs_8
      linarith
    have hmul1 : s ^ 2 * ‖toEuclidean u‖ ≤ s ^ 2 * (‖v.x‖ + |lam| + ‖q₀‖) :=
      mul_le_mul_of_nonneg_left (htri.trans (add_le_add_left hpr_le _)) (sq_nonneg s)
    have hmul2 : s ^ 2 * ‖q₀‖ ≤ (1 / 2) * ‖q₀‖ :=
      mul_le_mul_of_nonneg_right hs2.le (norm_nonneg q₀)
    linarith
  have hqx_lt : ‖q.x‖ < 2 * s ^ 2 * (‖v.x‖ + |lam|) := by
    have hle : ‖q.x‖ ≤ ‖q₀‖ := by
      have h := norm_toEuclidean_sq q
      rw [hq_def, ContinuousLinearEquiv.apply_symm_apply, ← hq_def] at h
      have hsq : ‖q.x‖ ^ 2 ≤ ‖q₀‖ ^ 2 := by linarith [sq_nonneg q.t]
      exact (abs_le_of_sq_le_sq' hsq (norm_nonneg _)).2
    exact hle.trans_lt hq₀_lt
  have hqt_lt : |q.t| < 2 * s ^ 2 * (‖v.x‖ + |lam|) := by
    have hle : |q.t| ≤ ‖q₀‖ := by
      have h := norm_toEuclidean_sq q
      rw [hq_def, ContinuousLinearEquiv.apply_symm_apply, ← hq_def] at h
      have hsq : q.t ^ 2 ≤ ‖q₀‖ ^ 2 := by linarith [sq_nonneg ‖q.x‖]
      exact abs_le.2 (abs_le_of_sq_le_sq' hsq (norm_nonneg _))
    exact hle.trans_lt hq₀_lt
  have hspW : spatialSubmodule W = spatialSubmodule (V ⊓ horizontalHyperplane n) := by
    rw [hW_eq]; ext x; simp only [mem_spatialSubmodule]
    refine ⟨fun hxW ↦ ?_, fun hxVH ↦ Submodule.mem_sup_left hxVH⟩
    obtain ⟨p₁, hp₁, p₂, hp₂, hp_eq⟩ := Submodule.mem_sup.1 hxW
    have hp₁t : p₁.t = 0 := mem_horizontalHyperplane.1 hp₁.2
    have hp₂x : p₂.x = 0 := mem_verticalAxis.1 hp₂
    have heq_p₁ : inlLM n x = p₁ := by
      have h1 := congrArg ParabolicSpace.x hp_eq
      simp only [add_x, hp₂x, add_zero, inlLM_x] at h1
      ext <;> simp [← h1, hp₁t]
    exact heq_p₁ ▸ hp₁
  have hvx_W : v.x ∈ spatialSubmodule W := by
    rw [hspW, mem_spatialSubmodule]
    have hv_eq : inlLM n v.x = v := by ext <;> simp [hvt]
    rwa [hv_eq]
  have hlameq_orth : lam • e.x + q.x ∈ (spatialSubmodule W)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro y hyW
    rw [hspW, mem_spatialSubmodule] at hyW
    have hy_VHE : toEuclidean (inlLM n y) ∈ VHE := by
      rw [hVHE_eq]
      exact mem_toEuclideanSubmodule.2 (by rw [ContinuousLinearEquiv.symm_apply_apply]; exact hyW)
    have hy_VE : toEuclidean (inlLM n y) ∈ VE := by
      rw [hVE_eq]; rw [hVHE_eq] at hy_VHE
      exact Submodule.map_mono inf_le_left hy_VHE
    have h1 : ⟪toEuclidean (inlLM n y), e₀⟫ = 0 :=
      Submodule.inner_right_of_mem_orthogonal hy_VHE he₀_orth
    have h2 : ⟪toEuclidean (inlLM n y), q₀⟫ = 0 :=
      Submodule.inner_right_of_mem_orthogonal hy_VE hq₀_orth
    have h1' : ⟪y, e.x⟫ = 0 := by
      have he_eq : e₀ = toEuclidean e := by rw [he_def, ContinuousLinearEquiv.apply_symm_apply]
      rw [he_eq, WithLp.prod_inner_apply] at h1
      simpa using h1
    have h2' : ⟪y, q.x⟫ = 0 := by
      have hq_eq : q₀ = toEuclidean q := by rw [hq_def, ContinuousLinearEquiv.apply_symm_apply]
      rw [hq_eq, WithLp.prod_inner_apply] at h2
      simpa using h2
    rw [inner_add_right, real_inner_smul_right, h1', h2', mul_zero, add_zero]
  have hprojO_eq : (proj (orthCompl W) u).homNorm = ‖lam • e.x + q.x‖ := by
    have hw_mem : v + inrLM n (lam * e.t + q.t) ∈ W := by
      have hvW_mem : v ∈ W := by rw [hW_eq]; exact Submodule.mem_sup_left hv_VH
      exact W.add_mem hvW_mem (hvW.2.2.1 (inrLM_mem_verticalAxis _))
    have ho_mem : inlLM n (lam • e.x + q.x) ∈ orthCompl W := by
      rw [mem_orthCompl_iff]
      intro z hzW
      have hzx_W : z.x ∈ spatialSubmodule W := by
        rw [mem_spatialSubmodule]
        have heq_z : inlLM n z.x = z - inrLM n z.t := by ext <;> simp
        rw [heq_z]
        exact W.sub_mem hzW (hvW.2.2.1 (inrLM_mem_verticalAxis z.t))
      rw [inlLM_x, inlLM_t, mul_zero, add_zero]
      exact Submodule.inner_right_of_mem_orthogonal hzx_W hlameq_orth
    have hu_split : u = (v + inrLM n (lam * e.t + q.t)) + inlLM n (lam • e.x + q.x) := by
      rw [hu_decomp]
      ext1
      · simp only [add_x, smul_x, inrLM_x, inlLM_x, zero_add, add_assoc]
      · simp only [add_t, smul_t, hvt, inrLM_t, inlLM_t, zero_add, add_zero]
    have hproj1 : proj (orthCompl W) (v + inrLM n (lam * e.t + q.t)) = 0 :=
      proj_eq_zero_iff.2 (by rwa [orthCompl_orthCompl])
    have hproj2 : proj (orthCompl W) (inlLM n (lam • e.x + q.x)) =
        inlLM n (lam • e.x + q.x) := proj_of_mem ho_mem
    rw [hu_split, map_add, hproj1, hproj2, zero_add, homNorm_def, inlLM_x, inlLM_t, abs_zero,
      add_zero, Real.sqrt_sq (norm_nonneg _)]
  have hu_hom_sq : u.homNorm ^ 2 =
      ‖v.x‖ ^ 2 + ‖lam • e.x + q.x‖ ^ 2 + |lam * e.t + q.t| := by
    have hux : u.x = v.x + (lam • e.x + q.x) := by
      rw [hu_decomp]; simp only [add_x, smul_x, add_assoc]
    have hut : u.t = lam * e.t + q.t := by
      rw [hu_decomp]; simp only [add_t, smul_t, hvt, zero_add]
    have hinner0 : ⟪v.x, lam • e.x + q.x⟫ = 0 :=
      Submodule.inner_right_of_mem_orthogonal hvx_W hlameq_orth
    rw [homNorm_sq, hux, hut, sq,
      norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hinner0, ← sq, ← sq]
  have hnorm_sum_le : ‖lam • e.x + q.x‖ ≤ |lam| + ‖q.x‖ := by
    calc ‖lam • e.x + q.x‖
        ≤ ‖lam • e.x‖ + ‖q.x‖ := norm_add_le _ _
      _ = |lam| * ‖e.x‖ + ‖q.x‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ |lam| * 1 + ‖q.x‖ := by gcongr
      _ = |lam| + ‖q.x‖ := by ring
  rw [mem_parabolicCone, ← hu_def, hprojO_eq]
  by_cases hcase : |lam| ≤ s * ‖v.x‖ / 2
  · have hvx_pos : 0 < ‖v.x‖ := by
      by_contra hle
      have hv0 : ‖v.x‖ = 0 := le_antisymm (not_lt.1 hle) (norm_nonneg _)
      have hlam0 : |lam| = 0 := le_antisymm (by rw [hv0] at hcase; linarith) (abs_nonneg _)
      rw [hv0, hlam0] at hq₀_lt
      linarith [norm_nonneg q₀]
    have hqx_lt2 : ‖q.x‖ < (s / 2) * ‖v.x‖ := by
      have hs_le1 : s ≤ 2 := by linarith
      have h1 : |lam| ≤ ‖v.x‖ :=
        hcase.trans (by
          calc s * ‖v.x‖ / 2 ≤ 2 * ‖v.x‖ / 2 := by
                exact div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hs_le1 hvx_pos.le) zero_le_two
            _ = ‖v.x‖ := by ring)
      have hsum_le : ‖v.x‖ + |lam| ≤ 2 * ‖v.x‖ := by linarith
      have h2 : 2 * s ^ 2 * (‖v.x‖ + |lam|) ≤ 4 * s ^ 2 * ‖v.x‖ :=
        (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq (by ring)
      have h3 : 4 * s ^ 2 < s / 2 := by
        have hmul := mul_lt_mul_of_pos_left hs_8 (by positivity : 0 < 4 * s)
        linarith
      exact lt_trans (lt_of_lt_of_le hqx_lt h2) (mul_lt_mul_of_pos_right h3 hvx_pos)
    have hlt_sv : ‖lam • e.x + q.x‖ < s * ‖v.x‖ := by linarith
    have hvx_le_u : ‖v.x‖ ≤ u.homNorm := by
      have hsq : ‖v.x‖ ^ 2 ≤ u.homNorm ^ 2 := by
        rw [hu_hom_sq]; linarith [sq_nonneg ‖lam • e.x + q.x‖, abs_nonneg (lam * e.t + q.t)]
      exact (abs_le_of_sq_le_sq' hsq (homNorm_nonneg _)).2
    exact lt_of_lt_of_le hlt_sv (mul_le_mul_of_nonneg_left hvx_le_u hs0.le)
  · push Not at hcase
    have hlam_pos : 0 < |lam| := lt_of_le_of_lt (by positivity) hcase
    have hv_le_lam : ‖v.x‖ < (2 / s) * |lam| := by
      have h1 : ‖v.x‖ < 2 * |lam| / s := (lt_div_iff₀ hs0).2 (by linarith)
      exact lt_of_lt_of_eq h1 (by ring)
    have h6s_bound : 2 * s ^ 2 * (‖v.x‖ + |lam|) < 6 * s * |lam| := by
      have hmul := mul_lt_mul_of_pos_left (add_lt_add_left hv_le_lam |lam|)
        (by positivity : 0 < 2 * s ^ 2)
      have hsimp : 2 * s ^ 2 * ((2 / s) * |lam| + |lam|) = (4 * s + 2 * s ^ 2) * |lam| := by
        field_simp [hs0.ne']; ring
      have hs_le_one : s ≤ 1 := by linarith
      have hs_sq_le : s ^ 2 ≤ s := by
        simpa [sq] using mul_le_mul_of_nonneg_left hs_le_one hs0.le
      have hle_rhs : (4 * s + 2 * s ^ 2) * |lam| ≤ 6 * s * |lam| :=
        mul_le_mul_of_nonneg_right (by linarith) hlam_pos.le
      linarith
    have hqx_lt_lam : ‖q.x‖ < |lam| := by
      have h6s : 6 * s * |lam| < 1 * |lam| :=
        mul_lt_mul_of_pos_right (by linarith) hlam_pos
      linarith
    have hqt_lt_et : |q.t| < |lam| * |e.t| / 2 := by
      have h2 : 6 * s < |e.t| / 2 := by linarith
      have h3 : 6 * s * |lam| < (|e.t| / 2) * |lam| := mul_lt_mul_of_pos_right h2 hlam_pos
      linarith
    have ht_lo : |lam| * |e.t| / 2 ≤ |lam * e.t + q.t| := by
      have htri := abs_sub_abs_le_abs_sub (lam * e.t) (-q.t)
      rw [sub_neg_eq_add, abs_neg, abs_mul] at htri
      linarith
    have hlam_small : |lam| ≤ s ^ 2 * |e.t| / 32 := hlam_le_r.trans (min_le_right _ _)
    have hsq_lt : ‖lam • e.x + q.x‖ ^ 2 < (s * u.homNorm) ^ 2 := by
      have hsum_2 : ‖lam • e.x + q.x‖ ≤ 2 * |lam| := by linarith
      have hsq1 : ‖lam • e.x + q.x‖ ^ 2 ≤ 4 * |lam| ^ 2 :=
        (pow_le_pow_left₀ (norm_nonneg _) hsum_2 2).trans_eq (by ring)
      have hpos_prod : 0 < s ^ 2 * |lam| * |e.t| :=
        mul_pos (mul_pos (pow_pos hs0 2) hlam_pos) het_pos
      have hsq2 : 4 * |lam| ^ 2 < s ^ 2 * (|lam| * |e.t| / 2) := by
        calc 4 * |lam| ^ 2 = 4 * |lam| * |lam| := by ring
          _ ≤ 4 * (s ^ 2 * |e.t| / 32) * |lam| :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlam_small zero_le_four)
                hlam_pos.le
          _ = (1 / 8) * (s ^ 2 * |lam| * |e.t|) := by ring
          _ < (1 / 2) * (s ^ 2 * |lam| * |e.t|) := by linarith
          _ = s ^ 2 * (|lam| * |e.t| / 2) := by ring
      have hsq3 : s ^ 2 * (|lam| * |e.t| / 2) ≤ s ^ 2 * u.homNorm ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg s)
        rw [hu_hom_sq]
        linarith [sq_nonneg ‖v.x‖, sq_nonneg ‖lam • e.x + q.x‖]
      rw [mul_pow]
      exact lt_of_lt_of_le (lt_of_le_of_lt hsq1 hsq2) hsq3
    exact lt_of_pow_lt_pow_left₀ 2 (mul_nonneg hs0.le (homNorm_nonneg _)) hsq_lt

/-- **Lemma 6.3 (`\label{euccone}`, `main.tex` lines 783–808)**: for $1 \le m \le n$ and any
$m$-dimensional linear subspace $V \le \mathbb{P}^n$ with $V \not\le H$, letting
$W = (V \cap H) \oplus T \in V(n, m + 1)$, there exists $s_V \in (0, 1)$ such that for every
$s \in (0, s_V)$ there exists $r > 0$ with
$X_E(a, V, s^2) \cap \overline{B}(a, r) \subseteq X(a, W, s)$ for all $a \in \mathbb{P}^n$. -/
theorem exists_euclideanCone_inter_closedBall_subset_parabolicCone
    (hm1 : 1 ≤ m) (hmn : m ≤ n) {V : Submodule ℝ (ParabolicSpace n)}
    (hdim : finrank ℝ V = m) (hnotH : ¬ V ≤ horizontalHyperplane n) :
    let W := (V ⊓ horizontalHyperplane n) ⊔ verticalAxis n
    ∃ sV ∈ Ioo (0 : ℝ) 1, ∀ s ∈ Ioo 0 sV, ∃ r > 0, ∀ a : ParabolicSpace n,
      euclideanCone a V (s ^ 2) ∩ closedBall a r ⊆ parabolicCone a W s := by
  intro W_let
  obtain ⟨e₀, he₀_norm, _, he₀_orth, het_ne, hex_le, hspan_VE⟩ :=
    exists_unit_orthogonal_generator_of_not_le_horizontal hm1 hdim hnotH
  exact euclideanCone_subset_parabolicCone_of_generator rfl
    (isVerticalPlane_sup_verticalAxis_of_not_le_horizontal hm1 hmn hdim hnotH)
    rfl rfl he₀_norm he₀_orth hspan_VE rfl het_ne hex_le

end Lemma6_3

/-! ### 3. Euclidean Rectifiable Sets in $\mathbb{P}^n$ (Theorem 6.2 `\label{eucpr1}`) -/

section Theorem6_2
variable {n m : ℕ}

private lemma hausdorffMeasure_succ_eq_zero_of_horizontal_patch
    {A : Set (EuclideanSpace ℝ (Fin m))}
    {f : EuclideanSpace ℝ (Fin m) → ParabolicEuclidean n} {K : ℝ≥0}
    (hf : LipschitzWith K f)
    {T : Set (ParabolicEuclidean n)} (hT_sub : T ⊆ f '' A)
    (hcone_h : ∀ y ∈ T, ∃ P : Submodule ℝ (ParabolicEuclidean n),
      P ≤ toEuclideanSubmodule (horizontalHyperplane n) ∧
      ∀ ε > (0 : ℝ), ∃ r > 0, ∀ z ∈ T, dist z y < r →
        Metric.infDist (z - y) (P : Set _) ≤ ε * dist z y) :
    μH[((m + 1 : ℕ) : ℝ)] (toEuclidean ⁻¹' T) = 0 := by
  classical
  let g : EuclideanSpace ℝ (Fin m) → ParabolicSpace n := fun u ↦ toEuclidean.symm (f u)
  let B : Set (EuclideanSpace ℝ (Fin m)) := {u ∈ A | f u ∈ T}
  have hpre_eq : toEuclidean ⁻¹' T = g '' B := by
    ext p; refine ⟨fun hpT ↦ ?_, fun ⟨u, huB, hgu⟩ ↦ ?_⟩
    · obtain ⟨u, huA, hfu⟩ := hT_sub hpT
      exact ⟨u, ⟨huA, hfu.symm ▸ hpT⟩, by simp [g, hfu]⟩
    · rw [← hgu]; simp [g, huB.2]
  rw [hpre_eq]
  let MK : ℝ := (K : ℝ) + 1
  have hMK_pos : 0 < MK := by dsimp [MK]; positivity
  have hg_x : ∀ u v, ‖(g u).x - (g v).x‖ ≤ MK * ‖u - v‖ := fun u v ↦ by
    have h1 : ‖(g u).x - (g v).x‖ ≤ dist (f u) (f v) := by
      have hsq : ‖(g u).x - (g v).x‖ ^ 2 ≤ ‖f u - f v‖ ^ 2 := by
        have h := norm_toEuclidean_sq (g u - g v)
        simp only [g, map_sub, ContinuousLinearEquiv.apply_symm_apply, sub_x] at h
        linarith [sq_nonneg (g u - g v).t]
      rw [dist_eq_norm]
      simpa [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hsq
    calc ‖(g u).x - (g v).x‖
        ≤ (K : ℝ) * dist u v := h1.trans (hf.dist_le_mul u v)
      _ ≤ MK * ‖u - v‖ := by
          rw [dist_eq_norm]; exact mul_le_mul_of_nonneg_right (by dsimp [MK]; linarith)
            (norm_nonneg _)
  have hball_zero : ∀ R : ℕ,
      μH[((m + 1 : ℕ) : ℝ)] (g '' (B ∩ closedBall 0 ((R : ℝ) + 1))) = 0 := fun R ↦ by
    let BR : Set (EuclideanSpace ℝ (Fin m)) := B ∩ closedBall 0 ((R : ℝ) + 1)
    let ω : ℝ≥0∞ := volume (ball (0 : EuclideanSpace ℝ (Fin m)) 1)
    have hω0 : ω ≠ 0 := (isOpen_ball.measure_pos volume (nonempty_ball.2 zero_lt_one)).ne'
    let V_ball : ℝ≥0∞ :=
      ω⁻¹ * volume (closedBall (0 : EuclideanSpace ℝ (Fin m)) ((R : ℝ) + 1 + 1))
    have hV_top : V_ball ≠ ⊤ := ENNReal.mul_ne_top
      (ENNReal.inv_ne_top.2 hω0) measure_closedBall_lt_top.ne
    let C_fac : ℝ := (4 : ℝ) ^ (m + 1) * (1 + 10 * MK) * (5 * MK) ^ m
    have hC_pos : 0 < C_fac := by dsimp [C_fac]; positivity
    have hε_le : ∀ ε : ℝ, 0 < ε → ε < 1 →
        μH[((m + 1 : ℕ) : ℝ)] (g '' BR) ≤ ENNReal.ofReal (C_fac * ε) * V_ball := by
      intro ε hε hε1
      let Gk (k : ℕ) : Set (EuclideanSpace ℝ (Fin m)) :=
        {u₀ ∈ BR | ∀ u ∈ BR, ‖u - u₀‖ < 1 / ((k : ℝ) + 1) →
          |(g u).t - (g u₀).t| ≤ ε * MK * ‖u - u₀‖}
      have hGk_mono : Monotone Gk := fun k l hkl u₀ hu₀ ↦
        ⟨hu₀.1, fun u huB hlt ↦ hu₀.2 u huB (hlt.trans_le (one_div_le_one_div_of_le
          (by positivity) (by exact_mod_cast Nat.add_le_add_right hkl 1)))⟩
      have hBR_cov : BR ⊆ ⋃ k : ℕ, Gk k := fun u₀ hu₀ ↦ by
        obtain ⟨P, hPH, hP_cone⟩ := hcone_h (f u₀) hu₀.1.2
        obtain ⟨r, hr_pos, hr⟩ := hP_cone ε hε
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt (div_pos hr_pos hMK_pos)
        refine mem_iUnion.2 ⟨k, hu₀, fun u huBR hlt ↦ ?_⟩
        have hdist_f : dist (f u) (f u₀) < r := by
          calc dist (f u) (f u₀)
              ≤ (K : ℝ) * dist u u₀ := hf.dist_le_mul u u₀
            _ ≤ MK * ‖u - u₀‖ := by
                rw [dist_eq_norm]
                exact mul_le_mul_of_nonneg_right (by dsimp [MK]; linarith) (norm_nonneg _)
            _ < MK * (r / MK) := mul_lt_mul_of_pos_left (hlt.trans hk) hMK_pos
            _ = r := mul_div_cancel₀ r hMK_pos.ne'
        have hinf := hr (f u) huBR.1.2 hdist_f
        have ht_le_inf : |(g u).t - (g u₀).t| ≤ Metric.infDist (f u - f u₀) (P : Set _) := by
          rw [← norm_orthProj_eq_infDist P (f u - f u₀)]
          have hp_mem : P.starProjection (f u - f u₀) ∈
              toEuclideanSubmodule (horizontalHyperplane n) :=
            hPH (P.starProjection_apply_mem _)
          obtain ⟨q, hqH, hq_eq⟩ := hp_mem
          have hqt : q.t = 0 := mem_horizontalHyperplane.1 hqH
          let rem : ParabolicSpace n := toEuclidean.symm
            (f u - f u₀ - P.starProjection (f u - f u₀))
          have hrem_t : rem.t = (g u).t - (g u₀).t := by
            change toEuclidean q = P.starProjection (f u - f u₀) at hq_eq
            have h1 : toEuclidean rem = toEuclidean (g u) - toEuclidean (g u₀) - toEuclidean q := by
              dsimp [rem, g]; rw [← hq_eq, ContinuousLinearEquiv.apply_symm_apply,
                ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
            have h2 : rem = g u - g u₀ - q :=
              toEuclidean.injective (by rw [h1, map_sub, map_sub])
            rw [h2, sub_t, sub_t, hqt, sub_zero]
          have hsq : rem.t ^ 2 ≤ ‖f u - f u₀ - P.starProjection (f u - f u₀)‖ ^ 2 := by
            have h := norm_toEuclidean_sq rem
            simp only [rem, ContinuousLinearEquiv.apply_symm_apply] at h
            linarith [sq_nonneg ‖rem.x‖]
          rw [← hrem_t]
          exact abs_le.2 (abs_le_of_sq_le_sq' hsq (norm_nonneg _))
        calc |(g u).t - (g u₀).t|
            ≤ ε * dist (f u) (f u₀) := ht_le_inf.trans hinf
          _ ≤ ε * ((K : ℝ) * dist u u₀) := mul_le_mul_of_nonneg_left (hf.dist_le_mul u u₀) hε.le
          _ ≤ ε * (MK * ‖u - u₀‖) := by
              rw [dist_eq_norm]
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right (by dsimp [MK]; linarith) (norm_nonneg _)) hε.le
          _ = ε * MK * ‖u - u₀‖ := by ring
      have hGk_le : ∀ k : ℕ, μH[((m + 1 : ℕ) : ℝ)] (g '' Gk k) ≤
          ENNReal.ofReal (C_fac * ε) * V_ball := fun k ↦ by
        let r₀ : ℝ := min ε (1 / (6 * ((k : ℝ) + 1)))
        have hr₀_pos : 0 < r₀ := lt_min hε (by positivity)
        refine hausdorffMeasure_image_le_of_vitali_cover
          (s := ((m + 1 : ℕ) : ℝ)) (R := (R : ℝ) + 1)
          (fun u (hu : u ∈ Gk k) ↦ hu.1.2) (C_diam := 20 * MK) (C_sum := C_fac * ε)
          (by positivity) (by positivity) hr₀_pos fun rad hrad_pos hrad_r₀ u₀ hu₀G ↦ ?_
        have hrad_ε : rad ≤ ε := hrad_r₀.trans (min_le_left _ _)
        have h5rad_lt : 5 * rad < 1 / ((k : ℝ) + 1) := by
          have h1 : rad ≤ 1 / (6 * ((k : ℝ) + 1)) := hrad_r₀.trans (min_le_right _ _)
          have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
          have h56 : 5 * (1 / (6 * ((k : ℝ) + 1))) < 1 / ((k : ℝ) + 1) := by
            rw [mul_one_div, div_lt_div_iff₀ (by positivity) hk_pos]; linarith
          linarith
        let ρ : ℝ := 5 * MK * rad
        have hρ_pos : 0 < ρ := by dsimp [ρ]; positivity
        let M : ℕ := ⌈ε / ρ⌉₊ + 1
        have hM1 : 1 ≤ M := Nat.succ_pos _
        let center (j : Fin M) : ParabolicSpace n :=
          ⟨(g u₀).x, (g u₀).t - ε * ρ + (2 * (j : ℝ) + 1) * ρ ^ 2⟩
        let B_j (j : Fin M) : Set (ParabolicSpace n) := closedBall (center j) (√2 * ρ)
        have hdiam_j : ∀ j : Fin M, ediam (B_j j) ≤ ENNReal.ofReal (4 * ρ) := fun j ↦ by
          have hsqrt2 : √2 ≤ 2 := by
            conv_rhs => rw [← Real.sqrt_sq zero_le_two]
            exact Real.sqrt_le_sqrt (by norm_num)
          refine ediam_le fun x hx y hy ↦ ?_
          rw [edist_dist]
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 := mem_closedBall.1 hx
          have h2 := mem_closedBall.1 hy
          rw [dist_comm] at h2
          have htri := dist_triangle x (center j) y
          nlinarith
        refine ⟨M, B_j, ?_, fun j ↦ (hdiam_j j).trans_eq (by dsimp [ρ]; ring_nf), ?_⟩
        · rintro _ ⟨u, ⟨huG, huB⟩, rfl⟩
          have hu_norm : ‖u - u₀‖ ≤ 5 * rad := by simpa [dist_eq_norm] using mem_closedBall.1 huB
          have hx_le : ‖(g u).x - (g u₀).x‖ ≤ ρ :=
            (hg_x u u₀).trans ((mul_le_mul_of_nonneg_left hu_norm hMK_pos.le).trans_eq
              (by dsimp [ρ]; ring))
          have ht_le : |(g u).t - (g u₀).t| ≤ ε * ρ :=
            (hu₀G.2 u huG.1 (hu_norm.trans_lt h5rad_lt)).trans
              ((mul_le_mul_of_nonneg_left hu_norm (by positivity)).trans_eq (by dsimp [ρ]; ring))
          have hM_mul : 2 * ε * ρ ≤ (M : ℝ) * (2 * ρ ^ 2) := by
            have hceil : ε / ρ ≤ (M : ℝ) :=
              (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_add_right _ 1)
            have hmul := mul_le_mul_of_nonneg_right ((div_le_iff₀ hρ_pos).1 hceil)
              (by positivity : 0 ≤ 2 * ρ)
            linarith [show (M : ℝ) * ρ * (2 * ρ) = (M : ℝ) * (2 * ρ ^ 2) by ring]
          obtain ⟨j, hj⟩ := exists_fin_grid_Icc' hM1 (by positivity : 0 < 2 * ρ ^ 2)
            (by linarith [(abs_le.1 ht_le).1] : (g u₀).t - ε * ρ ≤ (g u).t)
            (by linarith [(abs_le.1 ht_le).2, hM_mul])
          refine mem_iUnion.2 ⟨j, mem_closedBall.2 ?_⟩
          have ht_j : |(g u).t - (center j).t| ≤ ρ ^ 2 := by
            dsimp [center]
            exact abs_le.2 ⟨by linarith [hj.1], by linarith [hj.2]⟩
          rw [dist_eq, ← Real.sqrt_sq (by positivity : 0 ≤ √2 * ρ), homNorm_def]
          refine Real.sqrt_le_sqrt ?_
          rw [mul_pow, Real.sq_sqrt zero_le_two]
          change ‖(g u).x - (g u₀).x‖ ^ 2 + |(g u).t - (center j).t| ≤ 2 * ρ ^ 2
          nlinarith [pow_le_pow_left₀ (norm_nonneg _) hx_le 2]
        · have hterm : ∀ j : Fin M, ediam (B_j j) ^ ((m + 1 : ℕ) : ℝ) ≤
              ENNReal.ofReal ((4 * ρ) ^ (m + 1)) := fun j ↦ by
            rw [ENNReal.rpow_natCast, ENNReal.ofReal_pow (by positivity)]
            exact pow_le_pow_left' (hdiam_j j) (m + 1)
          refine (Finset.sum_le_sum fun j _ ↦ hterm j).trans ?_
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg M)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hMρ : (M : ℝ) * ρ ≤ (1 + 10 * MK) * ε := by
            have hlt_c : (M : ℝ) < ε / ρ + 2 := by
              have := Nat.ceil_lt_add_one (div_nonneg hε.le hρ_pos.le)
              dsimp [M]; push_cast; linarith
            have hmul := mul_le_mul_of_nonneg_right hlt_c.le hρ_pos.le
            rw [add_mul, div_mul_cancel₀ ε hρ_pos.ne'] at hmul
            have hρ_ε : ρ ≤ 5 * MK * ε := by dsimp [ρ]; gcongr
            linarith
          calc (M : ℝ) * (4 * ρ) ^ (m + 1)
              = (4 : ℝ) ^ (m + 1) * ((M : ℝ) * ρ) * ρ ^ m := by rw [mul_pow]; ring
            _ ≤ (4 : ℝ) ^ (m + 1) * ((1 + 10 * MK) * ε) * ρ ^ m := by gcongr
            _ = C_fac * ε * rad ^ m := by dsimp [C_fac, ρ]; rw [mul_pow]; ring
      have htend := MeasureTheory.tendsto_measure_iUnion_atTop
        (μ := μH[((m + 1 : ℕ) : ℝ)]) (s := fun k ↦ g '' Gk k)
        (fun k l hkl ↦ image_mono (hGk_mono hkl))
      have hiU_le : μH[((m + 1 : ℕ) : ℝ)] (⋃ k : ℕ, g '' Gk k) ≤
          ENNReal.ofReal (C_fac * ε) * V_ball :=
        le_of_tendsto htend (Eventually.of_forall hGk_le)
      exact (measure_mono (image_mono hBR_cov)).trans
        ((measure_mono (by rw [image_iUnion])).trans hiU_le)
    have hlim0 : Tendsto (fun k : ℕ ↦
        ENNReal.ofReal (C_fac * (1 / ((k : ℝ) + 2))) * V_ball) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h2 : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (C_fac * (1 / ((k : ℝ) + 2))))
          atTop (𝓝 0) := by
        simpa [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal (tendsto_const_nhds.mul h1)
      simpa using ENNReal.Tendsto.mul_const h2 (Or.inr hV_top)
    exact le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds hlim0 fun k ↦
      hε_le (1 / ((k : ℝ) + 2)) (by positivity)
        ((div_lt_one (by positivity)).2 (by linarith))) zero_le
  have hB_cov : B ⊆ ⋃ R : ℕ, B ∩ closedBall 0 ((R : ℝ) + 1) := fun u hu ↦ by
    obtain ⟨R, hR⟩ := exists_nat_gt ‖u‖
    exact mem_iUnion.2 ⟨R, hu, mem_closedBall.2 (by rw [dist_eq_norm, sub_zero]; linarith)⟩
  refine measure_mono_null (image_mono hB_cov) ?_
  rw [image_iUnion]
  exact measure_iUnion_null hball_zero

private lemma isVerticallyLGRectifiable_succ_of_nonhorizontal_patch
    (hm1 : 1 ≤ m) (hmn : m ≤ n) {T : Set (ParabolicEuclidean n)}
    (hcone_nh : ∀ y ∈ T, ∃ P : Submodule ℝ (ParabolicEuclidean n),
      finrank ℝ P = m ∧ ¬ P ≤ toEuclideanSubmodule (horizontalHyperplane n) ∧
      ∀ ε > (0 : ℝ), ∃ r > 0, ∀ z ∈ T, dist z y < r →
        Metric.infDist (z - y) (P : Set _) ≤ ε * dist z y) :
    IsVerticallyLGRectifiable n (m + 1) (toEuclidean ⁻¹' T) := by
  refine isVerticallyLGRectifiable_of_pointwise_cone fun a ha ↦ ?_
  obtain ⟨P, hP_dim, hP_notH, hP_cone⟩ := hcone_nh (toEuclidean a) ha
  let V : Submodule ℝ (ParabolicSpace n) := P.comap toEuclidean.toLinearMap
  have hVE : toEuclideanSubmodule V = P := by
    ext z; rw [mem_toEuclideanSubmodule]; simp [V]
  have hdimV : finrank ℝ V = m := by
    have := (Submodule.equivMapOfInjective _ toEuclidean.injective V).finrank_eq
    change finrank ℝ V = finrank ℝ (toEuclideanSubmodule V) at this
    exact this.trans (hVE.symm ▸ hP_dim)
  have hnotH : ¬ V ≤ horizontalHyperplane n := fun hVH ↦
    hP_notH (hVE ▸ Submodule.map_mono hVH)
  let W : Submodule ℝ (ParabolicSpace n) := (V ⊓ horizontalHyperplane n) ⊔ verticalAxis n
  have hvW : IsVerticalPlane n (m + 1) W :=
    isVerticalPlane_sup_verticalAxis_of_not_le_horizontal hm1 hmn hdimV hnotH
  obtain ⟨sV, ⟨hsV0, _⟩, hsV⟩ :=
    exists_euclideanCone_inter_closedBall_subset_parabolicCone hm1 hmn hdimV hnotH
  refine ⟨W, hvW, fun s ⟨hs0, _⟩ ↦ ?_⟩
  let s' : ℝ := min s (sV / 2)
  have hs'_pos : 0 < s' := lt_min hs0 (half_pos hsV0)
  have hs'_lt : s' < sV := (min_le_right _ _).trans_lt (half_lt_self hsV0)
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := hsV s' ⟨hs'_pos, hs'_lt⟩
  obtain ⟨r₂, hr₂_pos, hr₂⟩ := hP_cone (s' ^ 2 / 2) (by positivity)
  let r : ℝ := min 1 (min r₁ r₂)
  have hr_pos : 0 < r := lt_min one_pos (lt_min hr₁_pos hr₂_pos)
  refine ⟨r, hr_pos, fun p hpT hpa hdist ↦ ?_⟩
  have hd_le1 : dist p a ≤ 1 := hdist.le.trans (min_le_left _ _)
  have hd_r₁ : dist p a ≤ r₁ :=
    hdist.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hd_r₂ : dist (toEuclidean p) (toEuclidean a) < r₂ := by
    rw [← euclideanDist_def]
    exact (euclideanDist_le_dist_of_dist_le_one hd_le1).trans_lt
      (hdist.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  have hne_euc : 0 < dist (toEuclidean p) (toEuclidean a) :=
    dist_pos.2 (toEuclidean.injective.ne hpa)
  have hinf := hr₂ (toEuclidean p) hpT hd_r₂
  have hp_euc : p ∈ euclideanCone a V (s' ^ 2) := by
    rw [mem_euclideanCone, hVE, map_sub]
    calc Metric.infDist (toEuclidean p - toEuclidean a) (P : Set _)
        ≤ (s' ^ 2 / 2) * dist (toEuclidean p) (toEuclidean a) := hinf
      _ < s' ^ 2 * dist (toEuclidean p) (toEuclidean a) :=
          mul_lt_mul_of_pos_right (half_lt_self (sq_pos_of_pos hs'_pos)) hne_euc
      _ = s' ^ 2 * ‖toEuclidean p - toEuclidean a‖ := by rw [dist_eq_norm]
  exact parabolicCone_mono (min_le_left s (sV / 2)) (hr₁ a ⟨hp_euc, mem_closedBall.2 hd_r₁⟩)

/-- **Theorem 6.2 (`\label{eucpr1}`, vertical rectifiability, `main.tex` lines 773–776)**: for
$1 \le m \le n$, every Euclidean $m$-rectifiable set $E \subseteq \mathbb{P}^n$ is vertically
parabolic $(m + 1)$-rectifiable. -/
theorem IsEuclideanRectifiable.isVerticallyParabolicRectifiable_succ
    (hm1 : 1 ≤ m) (hmn : m ≤ n) {E : Set (ParabolicSpace n)}
    (hE : IsEuclideanRectifiable n m E) :
    IsVerticallyParabolicRectifiable n (m + 1) E := by
  classical
  obtain ⟨A, f, _, hbi, hcov⟩ := (isEuclideanRectifiable_iff.1 hE).exists_bilipschitz_cover
  choose K Lf hLip hAnti using hbi
  have hae_cone : ∀ i : ℕ, ∀ᵐ y ∂(μHE[m] : Measure (ParabolicEuclidean n)),
      y ∈ f i '' A i → ∃ P : Submodule ℝ (ParabolicEuclidean n),
        finrank ℝ P = m ∧ ∀ ε > (0 : ℝ), ∃ r > 0, ∀ z ∈ f i '' A i, dist z y < r →
          Metric.infDist (z - y) (P : Set _) ≤ ε * dist z y := fun i ↦ by
    have h1 := (hLip i).lipschitzOnWith.ae_exists_submodule_forall_infDist_le (hAnti i)
    simpa only [finrank_euclideanSpace_fin] using h1
  let T (i : ℕ) : Set (ParabolicEuclidean n) :=
    {y ∈ f i '' A i | ∃ P : Submodule ℝ (ParabolicEuclidean n),
      finrank ℝ P = m ∧ ∀ ε > (0 : ℝ), ∃ r > 0, ∀ z ∈ f i '' A i, dist z y < r →
        Metric.infDist (z - y) (P : Set _) ≤ ε * dist z y}
  let T_nh (i : ℕ) : Set (ParabolicEuclidean n) :=
    {y ∈ T i | ∃ P : Submodule ℝ (ParabolicEuclidean n),
      finrank ℝ P = m ∧ ¬ P ≤ toEuclideanSubmodule (horizontalHyperplane n) ∧
      ∀ ε > (0 : ℝ), ∃ r > 0, ∀ z ∈ T i, dist z y < r →
        Metric.infDist (z - y) (P : Set _) ≤ ε * dist z y}
  let T_h (i : ℕ) : Set (ParabolicEuclidean n) :=
    {y ∈ T i | ∃ P : Submodule ℝ (ParabolicEuclidean n),
      P ≤ toEuclideanSubmodule (horizontalHyperplane n) ∧
      ∀ ε > (0 : ℝ), ∃ r > 0, ∀ z ∈ T i, dist z y < r →
        Metric.infDist (z - y) (P : Set _) ≤ ε * dist z y}
  have hT_split : ∀ i, T i ⊆ T_nh i ∪ T_h i := fun i y hy ↦ by
    obtain ⟨P, hP_dim, hP_cone⟩ := hy.2
    by_cases hPH : P ≤ toEuclideanSubmodule (horizontalHyperplane n)
    · exact Or.inr ⟨hy, P, hPH, fun ε hε ↦ by
        obtain ⟨r, hr, h⟩ := hP_cone ε hε
        exact ⟨r, hr, fun z hz ↦ h z hz.1⟩⟩
    · exact Or.inl ⟨hy, P, hP_dim, hPH, fun ε hε ↦ by
        obtain ⟨r, hr, h⟩ := hP_cone ε hε
        exact ⟨r, hr, fun z hz ↦ h z hz.1⟩⟩
  have hnh_rect : ∀ i, IsVerticallyLGRectifiable n (m + 1) (toEuclidean ⁻¹' T_nh i) := fun i ↦
    isVerticallyLGRectifiable_succ_of_nonhorizontal_patch hm1 hmn fun y hy ↦ by
      obtain ⟨_, P, hP_dim, hPH, hP⟩ := hy
      exact ⟨P, hP_dim, hPH, fun ε hε ↦ by
        obtain ⟨r, hr, h⟩ := hP ε hε
        exact ⟨r, hr, fun z hz ↦ h z hz.1⟩⟩
  have hh_null : ∀ i, μH[((m + 1 : ℕ) : ℝ)] (toEuclidean ⁻¹' T_h i) = 0 := fun i ↦
    hausdorffMeasure_succ_eq_zero_of_horizontal_patch (hLip i)
      (fun _ hy ↦ hy.1.1) fun y hy ↦ by
        obtain ⟨_, P, hPH, hP⟩ := hy
        exact ⟨P, hPH, fun ε hε ↦ by
          obtain ⟨r, hr, h⟩ := hP ε hε
          exact ⟨r, hr, fun z hz ↦ h z hz.1⟩⟩
  have hrem_euc_null : μHE[m] (toEuclidean '' E \ ⋃ i : ℕ, T i) = 0 := by
    have hdiff_i : ∀ i, μHE[m] (f i '' A i \ T i) = 0 := fun i ↦ by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hae_cone i] with y hy ⟨hyA, hnot⟩
      exact hnot ⟨hyA, hy hyA⟩
    have hsub : toEuclidean '' E \ ⋃ i, T i ⊆
        (toEuclidean '' E \ ⋃ i, f i '' A i) ∪ ⋃ i, (f i '' A i \ T i) := fun y ⟨hyE, hyT⟩ ↦ by
      by_cases hyF : y ∈ ⋃ i, f i '' A i
      · obtain ⟨i, hyi⟩ := mem_iUnion.1 hyF
        exact Or.inr (mem_iUnion.2 ⟨i, hyi, fun hTi ↦ hyT (mem_iUnion.2 ⟨i, hTi⟩)⟩)
      · exact Or.inl ⟨hyE, hyF⟩
    exact measure_mono_null hsub (measure_union_null hcov (measure_iUnion_null hdiff_i))
  have hrem_par_null : μH[((m + 1 : ℕ) : ℝ)] (E \ ⋃ i : ℕ, toEuclidean ⁻¹' T_nh i) = 0 := by
    have h1 : euclideanHausdorff (m : ℝ) (E \ ⋃ i : ℕ, toEuclidean ⁻¹' T i) = 0 := by
      rw [euclideanHausdorff_def, ← MeasureTheory.Measure.euclideanHausdorffMeasure_eq_zero_iff]
      refine measure_mono_null (fun z hz ↦ ?_) hrem_euc_null
      obtain ⟨p, ⟨hpE, hpT⟩, rfl⟩ := hz
      exact ⟨⟨p, hpE, rfl⟩, fun hzU ↦ hpT <| by
        obtain ⟨i, hzi⟩ := mem_iUnion.1 hzU
        exact mem_iUnion.2 ⟨i, hzi⟩⟩
    have h2 : μH[((m + 1 : ℕ) : ℝ)] (E \ ⋃ i : ℕ, toEuclidean ⁻¹' T i) = 0 := by
      simpa [Nat.cast_add, Nat.cast_one] using
        hausdorffMeasure_succ_eq_zero_of_euclideanHausdorff_eq_zero (Nat.cast_nonneg m) h1
    have hsub : E \ ⋃ i, toEuclidean ⁻¹' T_nh i ⊆
        (E \ ⋃ i, toEuclidean ⁻¹' T i) ∪ ⋃ i, toEuclidean ⁻¹' T_h i := fun p ⟨hpE, hpnh⟩ ↦ by
      by_cases hpT : p ∈ ⋃ i, toEuclidean ⁻¹' T i
      · obtain ⟨i, hpi⟩ := mem_iUnion.1 hpT
        rcases hT_split i hpi with hnh | hh
        · exact False.elim (hpnh (mem_iUnion.2 ⟨i, hnh⟩))
        · exact Or.inr (mem_iUnion.2 ⟨i, hh⟩)
      · exact Or.inl ⟨hpE, hpT⟩
    exact measure_mono_null hsub (measure_union_null h2 (measure_iUnion_null hh_null))
  rw [isVerticallyParabolicRectifiable_iff]
  refine isVerticallyLGRectifiable_iff.2 fun L hL ↦ ?_
  choose S_i hS_cnt hS_G hS_cov using
    fun i : ℕ ↦ isVerticallyLGRectifiable_iff.1 (hnh_rect i) L hL
  refine ⟨⋃ i : ℕ, S_i i, countable_iUnion hS_cnt, ?_, ?_⟩
  · rintro G hG
    obtain ⟨i, hGi⟩ := mem_iUnion.1 hG
    exact hS_G i G hGi
  · have hsub : E \ ⋃₀ (⋃ i, S_i i) ⊆
        (E \ ⋃ i, toEuclidean ⁻¹' T_nh i) ∪
          ⋃ i, (toEuclidean ⁻¹' T_nh i \ ⋃₀ S_i i) := fun p ⟨hpE, hpS⟩ ↦ by
      by_cases hpnh : p ∈ ⋃ i, toEuclidean ⁻¹' T_nh i
      · obtain ⟨i, hpi⟩ := mem_iUnion.1 hpnh
        refine Or.inr (mem_iUnion.2 ⟨i, hpi, fun hpSi ↦ hpS ?_⟩)
        obtain ⟨G, hGS, hpG⟩ := mem_sUnion.1 hpSi
        exact mem_sUnion.2 ⟨G, mem_iUnion.2 ⟨i, hGS⟩, hpG⟩
      · exact Or.inl ⟨hpE, hpnh⟩
    exact measure_mono_null hsub (measure_union_null hrem_par_null (measure_iUnion_null hS_cov))

/-- **Theorem 6.2 (`\label{eucpr1}`, first claim, `main.tex` line 774)**: for $1 \le m \le n$,
every Euclidean $m$-rectifiable set $E \subseteq \mathbb{P}^n$ is parabolic
$(m + 1)$-rectifiable. -/
theorem IsEuclideanRectifiable.isParabolicRectifiable_succ
    (hm1 : 1 ≤ m) (hmn : m ≤ n) {E : Set (ParabolicSpace n)}
    (hE : IsEuclideanRectifiable n m E) :
    IsParabolicRectifiable n (m + 1) E := by
  have hv := isVerticallyParabolicRectifiable_iff.1
    (hE.isVerticallyParabolicRectifiable_succ hm1 hmn)
  exact isParabolicRectifiable_iff.2 (isLGRectifiable_iff.2 fun L hL ↦ by
    obtain ⟨S, hS_cnt, hS_G, hS_cov⟩ := isVerticallyLGRectifiable_iff.1 hv L hL
    exact isParabolicLipRectifiableWith_iff.2
      ⟨hL, S, hS_cnt, fun G hG ↦ isLipschitzGraphWith_iff_or.2 (Or.inr (hS_G G hG)), hS_cov⟩)

/-- **Theorem 6.2(2) (`\label{eucpr1}(2)`, `main.tex` lines 777–778)**: if
$E \subseteq \mathbb{P}^n$ is $\mathcal{H}^m_E$-null-measurable and Euclidean $m$-rectifiable with
$\mathcal{H}^m_E(E) < \infty$, and at $\mathcal{H}^m_E$-almost every point of $E$ every Euclidean
approximate tangent $m$-plane of $E$ is contained in $H$, then $\mathcal{H}^{m + 1}(E) = 0$. -/
theorem hausdorffMeasure_succ_eq_zero_of_ae_approxTangent_le_horizontal
    {E : Set (ParabolicSpace n)}
    (hE : IsEuclideanRectifiable n m E)
    (hE_meas : NullMeasurableSet (toEuclidean '' E) μH[(m : ℝ)])
    (hE_fin : euclideanHausdorff (m : ℝ) E ≠ ⊤)
    (hae_hor : ∀ᵐ z ∂(μH[(m : ℝ)] : Measure (ParabolicEuclidean n)),
      z ∈ toEuclidean '' E → ∀ V : Submodule ℝ (ParabolicSpace n),
        IsEuclideanApproxTangentPlaneAt n m E (toEuclidean.symm z) V →
        V ≤ horizontalHyperplane n) :
    μH[((m + 1 : ℕ) : ℝ)] E = 0 := by
  classical
  let M : Set (ParabolicEuclidean n) := toEuclidean '' E
  have hM_rect : TauCeti.CountablyRectifiable m M := isEuclideanRectifiable_iff.1 hE
  have hMm : NullMeasurableSet M μHE[m] := by
    rw [TauCeti.euclideanHausdorffMeasure_eq_smul_hausdorffMeasure]
    exact hE_meas.smul_measure _
  have hM_fin : μHE[m] M < ⊤ :=
    MeasureTheory.Measure.euclideanHausdorffMeasure_lt_top_iff.2 hE_fin.lt_top
  have : IsFiniteMeasure (μHE[m].restrict M) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hM_fin⟩
  have hae_hor_E : ∀ᵐ z ∂(μHE[m] : Measure (ParabolicEuclidean n)),
      z ∈ M → ∀ V : Submodule ℝ (ParabolicSpace n),
        IsEuclideanApproxTangentPlaneAt n m E (toEuclidean.symm z) V →
        V ≤ horizontalHyperplane n := by
    rw [eventually_iff, mem_ae_iff] at hae_hor ⊢
    exact MeasureTheory.Measure.euclideanHausdorffMeasure_eq_zero_iff.2 hae_hor
  have hdens_M := hM_rect.ae_tendsto_euclideanHausdorffMeasure_inter_closedBall_div hMm
  obtain ⟨A, f, hAm, hbi, hcov⟩ := hM_rect.exists_bilipschitz_cover
  choose K Lf hLip hAnti using hbi
  have hSm : ∀ i, MeasurableSet (f i '' A i) := fun i ↦
    (hAm i).image_of_continuousOn_injOn (hLip i).continuous.continuousOn
      (injOn_iff_injective.2 (hAnti i).injective)
  have hae_patch : ∀ i : ℕ, ∀ᵐ y ∂(μHE[m] : Measure (ParabolicEuclidean n)),
      y ∈ f i '' A i → ∃ P : Submodule ℝ (ParabolicEuclidean n),
        finrank ℝ P = m ∧ ∀ ε > (0 : ℝ), ∃ r > 0, ∀ z ∈ f i '' A i, dist z y < r →
          Metric.infDist (z - y) (P : Set _) ≤ ε * dist z y := fun i ↦ by
    simpa only [finrank_euclideanSpace_fin] using
      (hLip i).lipschitzOnWith.ae_exists_submodule_forall_infDist_le (hAnti i)
  have hzero_diff : ∀ i : ℕ, ∀ᵐ x ∂(μHE[m] : Measure (ParabolicEuclidean n)),
      x ∉ M \ (f i '' A i) → Tendsto (fun r ↦
        μHE[m] ((M \ (f i '' A i)) ∩ closedBall x r) /
          volume (closedBall (0 : EuclideanSpace ℝ (Fin m)) r)) (𝓝[>] 0) (𝓝 0) := fun i ↦ by
    have : IsLocallyFiniteMeasure (μHE[m].restrict (M \ (f i '' A i))) := by
      have hfin_i : (μHE[m].restrict (M \ (f i '' A i))) univ < ⊤ := by
        rw [Measure.restrict_apply_univ]
        exact (measure_mono sdiff_subset).trans_lt hM_fin
      have : IsFiniteMeasure (μHE[m].restrict (M \ (f i '' A i))) := ⟨hfin_i⟩
      infer_instance
    exact
      TauCeti.ae_tendsto_euclideanHausdorffMeasure_inter_closedBall_div_of_isLocallyFiniteMeasure
        m (hMm.diff (hSm i).nullMeasurableSet)
  let T_h (i : ℕ) : Set (ParabolicEuclidean n) :=
    {y ∈ M ∩ f i '' A i | ∃ P : Submodule ℝ (ParabolicEuclidean n),
      P ≤ toEuclideanSubmodule (horizontalHyperplane n) ∧
      ∀ ε > (0 : ℝ), ∃ r > 0, ∀ z ∈ f i '' A i, dist z y < r →
        Metric.infDist (z - y) (P : Set _) ≤ ε * dist z y}
  have hh_null : ∀ i, μH[((m + 1 : ℕ) : ℝ)] (toEuclidean ⁻¹' T_h i) = 0 := fun i ↦
    hausdorffMeasure_succ_eq_zero_of_horizontal_patch (hLip i)
      (fun _ hy ↦ hy.1.2) fun y hy ↦ by
        obtain ⟨_, P, hPH, hP⟩ := hy
        exact ⟨P, hPH, fun ε hε ↦ by
          obtain ⟨r, hr, h⟩ := hP ε hε
          exact ⟨r, hr, fun z hz ↦ h z hz.1.2⟩⟩
  have hpiece_ae : ∀ i, μHE[m] ((M ∩ f i '' A i) \ T_h i) = 0 := fun i ↦ by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hae_patch i, hzero_diff i, hdens_M, hae_hor_E] with y hpatch hdiff hdens hhor
      ⟨⟨hyM, hyS⟩, hnot⟩
    obtain ⟨P, hP_dim, hP_cone⟩ := hpatch hyS
    have htanP : MeasureTheory.IsApproximateTangentPlaneAt m M y P := by
      refine ⟨hP_dim, by rw [(hdens hyM).limsup_eq]; exact zero_lt_one, fun ε hε ↦ ?_⟩
      obtain ⟨δ, hδ, hlocal⟩ := hP_cone ε hε
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (hdiff fun h ↦ h.2 hyS) (Eventually.of_forall fun _ ↦ zero_le) ?_
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hδ)] with r hr
      gcongr
      intro z hz
      refine ⟨⟨hz.1.1, fun hzS ↦ ?_⟩, hz.1.2⟩
      exact (not_lt_of_ge (hlocal z hzS ((mem_closedBall.1 hz.1.2).trans_lt hr))) hz.2
    let V : Submodule ℝ (ParabolicSpace n) := P.comap toEuclidean.toLinearMap
    have hVE : toEuclideanSubmodule V = P := by
      ext z; rw [mem_toEuclideanSubmodule]; simp [V]
    have htanV : IsEuclideanApproxTangentPlaneAt n m E (toEuclidean.symm y) V := by
      rw [isEuclideanApproxTangentPlaneAt_iff, ContinuousLinearEquiv.apply_symm_apply, hVE]
      exact htanP
    have hVH : V ≤ horizontalHyperplane n := hhor hyM V htanV
    exact hnot ⟨⟨hyM, hyS⟩, P, hVE ▸ Submodule.map_mono hVH, hP_cone⟩
  have hM_cov_null : μHE[m] (M \ ⋃ i : ℕ, T_h i) = 0 := by
    have hsub : M \ ⋃ i, T_h i ⊆
        (M \ ⋃ i, f i '' A i) ∪ ⋃ i, ((M ∩ f i '' A i) \ T_h i) := fun y ⟨hyM, hyT⟩ ↦ by
      by_cases hyS : y ∈ ⋃ i, f i '' A i
      · obtain ⟨i, hyi⟩ := mem_iUnion.1 hyS
        exact Or.inr (mem_iUnion.2 ⟨i, ⟨hyM, hyi⟩, fun hTi ↦ hyT (mem_iUnion.2 ⟨i, hTi⟩)⟩)
      · exact Or.inl ⟨hyM, hyS⟩
    exact measure_mono_null hsub (measure_union_null hcov (measure_iUnion_null hpiece_ae))
  have hE_rem : μH[((m + 1 : ℕ) : ℝ)] (E \ ⋃ i : ℕ, toEuclidean ⁻¹' T_h i) = 0 := by
    have h1 : euclideanHausdorff (m : ℝ) (E \ ⋃ i : ℕ, toEuclidean ⁻¹' T_h i) = 0 := by
      rw [euclideanHausdorff_def, ← MeasureTheory.Measure.euclideanHausdorffMeasure_eq_zero_iff]
      refine measure_mono_null (fun z hz ↦ ?_) hM_cov_null
      obtain ⟨p, ⟨hpE, hpT⟩, rfl⟩ := hz
      exact ⟨⟨p, hpE, rfl⟩, fun hzU ↦ hpT <| by
        obtain ⟨i, hzi⟩ := mem_iUnion.1 hzU
        exact mem_iUnion.2 ⟨i, hzi⟩⟩
    simpa [Nat.cast_add, Nat.cast_one] using
      hausdorffMeasure_succ_eq_zero_of_euclideanHausdorff_eq_zero (Nat.cast_nonneg m) h1
  have hE_sub : E ⊆ (E \ ⋃ i, toEuclidean ⁻¹' T_h i) ∪ ⋃ i, toEuclidean ⁻¹' T_h i :=
    fun p hp ↦ by
      by_cases hpT : p ∈ ⋃ i, toEuclidean ⁻¹' T_h i
      · exact Or.inr hpT
      · exact Or.inl ⟨hp, hpT⟩
  exact measure_mono_null hE_sub (measure_union_null hE_rem (measure_iUnion_null hh_null))

end Theorem6_2

end

end ParabolicSpace

end Papers.arxiv_2103_16401
