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

public import Papers.arxiv_2103_16401.LipschitzGraphs

import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Covering.Vitali
import TauCeti.Geometry.Euclidean.Volume.Measure

/-!
# Horizontal & Vertical Lipschitz Graphs

This module formalizes the horizontal and vertical graph results of Section 3 (`\label{Lipgraph}`)
and Proposition 4.11 (`main.tex:578`) in Pertti Mattila's *Parabolic rectifiability, tangent planes
and tangent measures* (`arXiv:2103.16401v4`):

1. **Horizontal & Euclidean graph correspondences (Remarks 3.2(2)–(3), Prop 4.11)**:
   * `ParabolicSpace.volume_image_t_eq_zero_of_isHorizontalLipschitzGraph`: for $1 \le m \le 2$,
     the temporal projection of any horizontal $m$-Lipschitz graph has $\mathcal{L}^1$-measure $0$.
   * `ParabolicSpace.exists_null_time_set_of_isHorizontallyLGRectifiable`: Proposition 4.11
     (`main.tex:578`–580, for $m \le 2$).
   * `ParabolicSpace.lipschitzOnWith_toEuclidean_graphMap_of_isHorizontalPlane`,
     `ParabolicSpace.isEuclideanRectifiable_of_isHorizontalLipschitzGraph`,
     `ParabolicSpace.isParabolicLipschitzGraphFun_of_euclidean`, and
     `ParabolicSpace.isVerticalLipschitzGraphWith_inter_closedBall_of_euclideanLipschitz`: local
     correspondences with Euclidean graphs.
2. **Vertical graphs (Lemma 3.3 `\label{HVlm1}`) and Corollary 3.4 `\label{HVlm}`**:
   * `ParabolicSpace.euclideanDimH_le_of_isVerticalLipschitzGraph`: any vertical $m$-Lipschitz
     graph satisfies $\dim_{\mathrm{H}, E}(G) \le (m + n) / 2$ (yielding $n + 1/2$ and
     $\mathcal{H}^{n+1}_E(G) = 0$ at $m = n + 1$).
   * `ParabolicSpace.exists_euclideanHausdorff_le_mul_sq_of_isVerticalPlane` and
     `ParabolicSpace.euclideanHausdorff_eq_zero_of_isVerticallyLGRectifiable`: $(m, L)$-vertical
     subbox covering yields $\mathcal{H}^m_E(F) \le C(m) L^2 \mathcal{H}^m(F)$ for $0 < L \le 1$,
     hence $\mathcal{H}^m_E(E) = 0$ on every vertically LG $m$-rectifiable set of finite measure.
   * `ParabolicSpace.hausdorffMeasure_inter_eq_zero_of_horizontal_vertical` and
     `ParabolicSpace.hausdorffMeasure_inter_eq_zero_of_horizontally_vertically_lgRectifiable`:
     Corollary 3.4 for all $(n, m)$.
-/

public section

namespace Papers.arxiv_2103_16401

open Filter Function LinearMap MeasureTheory Measure Metric Module Set TopologicalSpace
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace ParabolicSpace

/-! ### 0. Private Parameterization, Subspace Coordinate, & Grid Helpers -/

section Helpers
variable {n m : ℕ}

private noncomputable def subspaceBasis {U : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    {d : ℕ} (hd : finrank ℝ U = d) : OrthonormalBasis (Fin d) ℝ U :=
  (stdOrthonormalBasis ℝ U).reindex (Fintype.equivFinOfCardEq (by simp [hd]))

private noncomputable def subspaceCoord {U : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ U) (x : EuclideanSpace ℝ (Fin n))
    (i : Fin d) : ℝ :=
  (b.repr (U.orthogonalProjectionOnto x)).ofLp i

private lemma norm_starProjection_apply_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (U : Submodule ℝ H) [CompleteSpace U] (v : H) :
    ‖U.starProjection v‖ ≤ ‖v‖ := by
  rw [← Submodule.coe_orthogonalProjectionOnto_apply, Submodule.norm_coe]
  exact (U.orthogonalProjectionOnto.le_opNorm v).trans
    (mul_le_of_le_one_left (norm_nonneg v) U.orthogonalProjectionOnto_norm_le)

private lemma abs_subspaceCoord_sub_le {U : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ U) (x y : EuclideanSpace ℝ (Fin n)) (i : Fin d) :
    |subspaceCoord b x i - subspaceCoord b y i| ≤ ‖x - y‖ := by
  have h1 : |subspaceCoord b x i - subspaceCoord b y i| ≤
      ‖b.repr (U.orthogonalProjectionOnto (x - y))‖ := by
    simpa only [subspaceCoord, map_sub, PiLp.sub_apply, Real.norm_eq_abs] using
      PiLp.norm_apply_le (b.repr (U.orthogonalProjectionOnto (x - y))) i
  rw [b.repr.norm_map] at h1
  exact h1.trans ((U.orthogonalProjectionOnto.le_opNorm (x - y)).trans
    (mul_le_of_le_one_left (norm_nonneg _) U.orthogonalProjectionOnto_norm_le))

private lemma norm_sq_sub_le_of_subspaceCoord_Icc {U : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ U) {x₁ x₂ x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₁ : x₁ ∈ U) (hx₂ : x₂ ∈ U) {a : Fin d → ℝ} {w : ℝ} (_hw : 0 ≤ w)
    (h₁ : ∀ i, subspaceCoord b (x₁ - x₀) i ∈ Icc (a i) (a i + w))
    (h₂ : ∀ i, subspaceCoord b (x₂ - x₀) i ∈ Icc (a i) (a i + w)) :
    ‖x₁ - x₂‖ ^ 2 ≤ (d : ℝ) * w ^ 2 := by
  have hsub : x₁ - x₂ ∈ U := U.sub_mem hx₁ hx₂
  have hrepr : (⟨x₁ - x₂, hsub⟩ : U) =
      U.orthogonalProjectionOnto (x₁ - x₀) - U.orthogonalProjectionOnto (x₂ - x₀) := by
    ext1
    rw [AddSubgroupClass.coe_sub, Submodule.coe_orthogonalProjectionOnto_apply,
      Submodule.coe_orthogonalProjectionOnto_apply, ← map_sub, sub_sub_sub_cancel_right,
      Submodule.starProjection_eq_self_iff.2 hsub]
  have hsum : ‖x₁ - x₂‖ ^ 2 =
      ∑ i : Fin d, (subspaceCoord b (x₁ - x₀) i - subspaceCoord b (x₂ - x₀) i) ^ 2 := by
    calc ‖x₁ - x₂‖ ^ 2
        = ‖(⟨x₁ - x₂, hsub⟩ : U)‖ ^ 2 := by rw [← Submodule.norm_coe]
      _ = ‖U.orthogonalProjectionOnto (x₁ - x₀) -
            U.orthogonalProjectionOnto (x₂ - x₀)‖ ^ 2 := by rw [hrepr]
      _ = ‖b.repr (U.orthogonalProjectionOnto (x₁ - x₀) -
            U.orthogonalProjectionOnto (x₂ - x₀))‖ ^ 2 := by rw [b.repr.norm_map]
      _ = ∑ i : Fin d, (subspaceCoord b (x₁ - x₀) i - subspaceCoord b (x₂ - x₀) i) ^ 2 := by
          rw [map_sub, PiLp.norm_sq_eq_of_L2]
          simp [subspaceCoord, Real.norm_eq_abs, sq_abs]
  rw [hsum]
  calc ∑ i : Fin d, (subspaceCoord b (x₁ - x₀) i - subspaceCoord b (x₂ - x₀) i) ^ 2
      ≤ ∑ _i : Fin d, w ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _)
            (abs_le.2 ⟨by linarith [(h₁ i).1, (h₂ i).2], by linarith [(h₁ i).2, (h₂ i).1]⟩) 2
    _ = (d : ℝ) * w ^ 2 := by simp

private lemma norm_sq_sub_le_of_subspaceCoord_grid {U : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ U) {x₁ x₂ : EuclideanSpace ℝ (Fin n)}
    (hx₁ : x₁ ∈ U) (hx₂ : x₂ ∈ U) (x₀ : EuclideanSpace ℝ (Fin n))
    (c : Fin d → ℝ) (m_idx : Fin d → ℝ) {w : ℝ} (hw : 0 ≤ w)
    (h₁ : ∀ i, subspaceCoord b (x₁ - x₀) i ∈ Icc (c i + m_idx i * w) (c i + (m_idx i + 1) * w))
    (h₂ : ∀ i, subspaceCoord b (x₂ - x₀) i ∈ Icc (c i + m_idx i * w) (c i + (m_idx i + 1) * w)) :
    ‖x₁ - x₂‖ ^ 2 ≤ (d : ℝ) * w ^ 2 :=
  norm_sq_sub_le_of_subspaceCoord_Icc b hx₁ hx₂ hw
    (a := fun i ↦ c i + m_idx i * w)
    (fun i ↦ ⟨(h₁ i).1, (h₁ i).2.trans_eq (by ring)⟩)
    (fun i ↦ ⟨(h₂ i).1, (h₂ i).2.trans_eq (by ring)⟩)

private noncomputable def horizCoordEquiv {V : Submodule ℝ (ParabolicSpace n)}
    (hV : IsHorizontalPlane n m V) :
    spatialSubmodule V ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m) :=
  (subspaceBasis (finrank_spatialSubmodule_of_le_horizontal hV.2.2.1 |>.trans hV.2.2.2)).repr

private noncomputable def horizEmbed {V : Submodule ℝ (ParabolicSpace n)}
    (hV : IsHorizontalPlane n m V) : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] ParabolicSpace n :=
  (inlLM n).comp ((spatialSubmodule V).subtype.comp
    (horizCoordEquiv hV).symm.toLinearEquiv.toLinearMap)

private lemma horizEmbed_mem {V : Submodule ℝ (ParabolicSpace n)}
    (hV : IsHorizontalPlane n m V) (u : EuclideanSpace ℝ (Fin m)) : horizEmbed hV u ∈ V :=
  ((horizCoordEquiv hV).symm u).2

private lemma horizEmbed_t {V : Submodule ℝ (ParabolicSpace n)}
    (hV : IsHorizontalPlane n m V) (u : EuclideanSpace ℝ (Fin m)) : (horizEmbed hV u).t = 0 := rfl

private lemma homNorm_horizEmbed {V : Submodule ℝ (ParabolicSpace n)}
    (hV : IsHorizontalPlane n m V) (u : EuclideanSpace ℝ (Fin m)) :
    (horizEmbed hV u).homNorm = ‖u‖ := by
  rw [homNorm_def, horizEmbed_t, abs_zero, add_zero, Real.sqrt_sq (norm_nonneg _)]
  exact (horizCoordEquiv hV).symm.norm_map u

private lemma isometry_horizEmbed {V : Submodule ℝ (ParabolicSpace n)}
    (hV : IsHorizontalPlane n m V) : Isometry (horizEmbed hV) :=
  Isometry.of_dist_eq fun u v ↦ by
    rw [dist_eq, ← map_sub, homNorm_horizEmbed, dist_eq_norm]

private lemma range_horizEmbed {V : Submodule ℝ (ParabolicSpace n)}
    (hV : IsHorizontalPlane n m V) :
    Set.range (horizEmbed hV) = (V : Set (ParabolicSpace n)) := by
  ext p
  refine ⟨fun ⟨u, hu⟩ ↦ hu ▸ horizEmbed_mem hV u, fun hp ↦ ?_⟩
  have hpt : p.t = 0 := mem_horizontalHyperplane.1 (hV.2.2.1 hp)
  have hpx : p.x ∈ spatialSubmodule V := by
    rw [mem_spatialSubmodule]
    have h : inlLM n p.x = p := by ext <;> simp [hpt]
    exact h ▸ hp
  refine ⟨horizCoordEquiv hV ⟨p.x, hpx⟩, ?_⟩
  have hsub : (horizCoordEquiv hV).symm (horizCoordEquiv hV ⟨p.x, hpx⟩) = ⟨p.x, hpx⟩ :=
    (horizCoordEquiv hV).symm_apply_apply ⟨p.x, hpx⟩
  refine ParabolicSpace.ext ?_ ?_
  · exact congrArg (fun q : spatialSubmodule V ↦ (q : EuclideanSpace ℝ (Fin n))) hsub
  · simp [horizEmbed, hpt]

private lemma hausdorffMeasure_horizEmbed_image_null {V : Submodule ℝ (ParabolicSpace n)}
    (hV : IsHorizontalPlane n m V) {S : Set (EuclideanSpace ℝ (Fin m))}
    (hS : (volume : Measure (EuclideanSpace ℝ (Fin m))) S = 0) :
    μH[(m : ℝ)] (horizEmbed hV '' S) = 0 := by
  rw [(isometry_horizEmbed hV).hausdorffMeasure_image (Or.inl (Nat.cast_nonneg m))]
  have hvol := congr($(EuclideanSpace.volume_eq_smul_hausdorffMeasure m) S)
  rw [hS, smul_apply, smul_eq_mul, eq_comm, mul_eq_zero] at hvol
  exact hvol.resolve_left (EuclideanSpace.volume_ball_div_two_pow_ne_zero m)

private lemma dist_eq_euclidean_of_t_eq_zero {p q : ParabolicSpace n}
    (hp : p.t = 0) (hq : q.t = 0) : dist p q = euclideanDist p q := by
  have hsq : (p - q).homNorm ^ 2 = ‖toEuclidean (p - q)‖ ^ 2 := by
    rw [homNorm_sq, norm_toEuclidean_sq, sub_t, hp, hq]; simp
  have hs := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq (homNorm_nonneg _), Real.sqrt_sq (norm_nonneg _), ← dist_eq, map_sub,
    ← dist_eq_norm, ← euclideanDist_def] at hs

private lemma exists_fin_grid_Icc {K : ℕ} (hK : 1 ≤ K) {a w t : ℝ} (hw : 0 < w)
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

private lemma mem_spatialSubmodule_of_mem_of_verticalAxis_le
    {V : Submodule ℝ (ParabolicSpace n)} (hTV : verticalAxis n ≤ V)
    {p : ParabolicSpace n} (hp : p ∈ V) : p.x ∈ spatialSubmodule V := by
  rw [mem_spatialSubmodule, show inlLM n p.x = p - inrLM n p.t by ext <;> simp]
  exact V.sub_mem hp (hTV (inrLM_mem_verticalAxis p.t))

private lemma mem_spatialSubmodule_orthCompl_of_mem {V : Submodule ℝ (ParabolicSpace n)}
    (hOH : orthCompl V ≤ horizontalHyperplane n) {p : ParabolicSpace n} (hp : p ∈ orthCompl V) :
    p.x ∈ spatialSubmodule (orthCompl V) := by
  have hpt : p.t = 0 := mem_horizontalHyperplane.1 (hOH hp)
  rw [mem_spatialSubmodule, show inlLM n p.x = p by ext <;> simp [hpt]]
  exact hp

private lemma norm_sq_add_spatial_of_orthCompl {V : Submodule ℝ (ParabolicSpace n)}
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ spatialSubmodule V)
    (hy : y ∈ spatialSubmodule (orthCompl V)) : ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  have hinner : ⟪x, y⟫ = 0 := by simpa using mem_orthCompl_iff.1 hy (inlLM n x) hx
  simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero x y hinner

private def finProdEquiv {N : ℕ} (hN : 0 < N) : ℕ × Fin N ≃ ℕ where
  toFun p := p.1 * N + p.2.1
  invFun k := (k / N, ⟨k % N, Nat.mod_lt k hN⟩)
  left_inv p := Prod.ext
    (by dsimp; rw [mul_comm p.1 N, Nat.mul_add_div hN, Nat.div_eq_of_lt p.2.2, add_zero])
    (Fin.ext (by dsimp; rw [mul_comm p.1 N, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.2]))
  right_inv k := by dsimp; exact Nat.div_add_mod' k N

end Helpers

/-! ### 1. Horizontal & Euclidean Graph Correspondences (Remarks 3.2(2)–(3), Prop 4.11) -/

section HorizontalAndEuclidean
variable {n m : ℕ}

/-- **Remark 3.2(2) (`\label{graphrem}`, $1 \le m \le 2$)**: if $1 \le m \le 2$ and $G$ is a
horizontal $m$-Lipschitz graph, then the temporal projection $P_t(x, t) = t$ maps $G$ to a set of
Lebesgue measure zero. -/
theorem volume_image_t_eq_zero_of_isHorizontalLipschitzGraph (hm1 : 1 ≤ m) (hm2 : m ≤ 2)
    {G : Set (ParabolicSpace n)} (hG : IsHorizontalLipschitzGraph n m G) :
    volume (ParabolicSpace.t '' G) = 0 := by
  obtain ⟨L, hGL⟩ := isHorizontalLipschitzGraph_iff.1 hG
  obtain ⟨_, V, hV, A, g, hg, rfl⟩ := isHorizontalLipschitzGraphWith_iff.1 hGL
  obtain ⟨hAV, _, hgLip⟩ := isParabolicLipschitzGraphFun_iff.1 hg
  let ι := horizEmbed hV
  let f : EuclideanSpace ℝ (Fin m) → ℝ := fun u ↦ (g (ι u)).t
  have hf_quad : ∀ u ∈ ι ⁻¹' A, ∀ v ∈ ι ⁻¹' A, |f u - f v| ≤ L ^ 2 * ‖u - v‖ ^ 2 :=
    fun u hu v hv ↦ by
      have h2 : (g (ι u) - g (ι v)).homNorm ≤ L * ‖u - v‖ := by
        rw [← dist_eq, ← dist_eq_norm, ← (isometry_horizEmbed hV).dist_eq u v]
        exact hgLip _ hu _ hv
      exact (abs_t_le_homNorm_sq _).trans
        ((pow_le_pow_left₀ (homNorm_nonneg _) h2 2).trans_eq (by ring))
  have himg : ParabolicSpace.t '' parabolicGraph A g = f '' (ι ⁻¹' A) := by
    ext τ; simp only [mem_image, mem_parabolicGraph, mem_preimage, f]
    refine ⟨?_, fun ⟨u, hu, h⟩ ↦ ⟨ι u + g (ι u), ⟨ι u, hu, rfl⟩, ?_⟩⟩
    · rintro ⟨_, ⟨x, hxA, rfl⟩, rfl⟩
      obtain ⟨u, rfl⟩ := (range_horizEmbed hV).symm ▸ hAV hxA
      exact ⟨u, hxA, by rw [add_t, horizEmbed_t, zero_add]⟩
    · rw [← h, add_t, horizEmbed_t, zero_add]
  rw [himg]
  exact volume_image_eq_zero_of_quadratic_bound hm1 hm2 hf_quad

/-- **Proposition 4.11 (`main.tex:578`–580, for $m \le 2$)**: if $m \le 2$ and $E$ is
horizontally LG $m$-rectifiable, then there exists a Lebesgue null set $T \subseteq \mathbb{R}$
such that $\mathcal{H}^m(E \setminus (\mathbb{R}^n \times T)) = 0$. -/
theorem exists_null_time_set_of_isHorizontallyLGRectifiable (hm2 : m ≤ 2)
    {E : Set (ParabolicSpace n)} (hE : IsHorizontallyLGRectifiable n m E) :
    ∃ T : Set ℝ, volume T = 0 ∧ μH[(m : ℝ)] (E \ {p | p.t ∈ T}) = 0 := by
  obtain ⟨S, hS_cnt, hS_graph, hS_cov⟩ := isHorizontallyLGRectifiable_iff.1 hE 1 zero_lt_one
  have hsub : E \ {p | p.t ∈ ⋃ G ∈ S, ParabolicSpace.t '' G} ⊆ E \ ⋃₀ S :=
    fun p hp ↦ ⟨hp.1, fun hpS ↦ by
      obtain ⟨G, hGS, hpG⟩ := mem_sUnion.1 hpS
      exact hp.2 (mem_biUnion hGS ⟨p, hpG, rfl⟩)⟩
  refine ⟨⋃ G ∈ S, ParabolicSpace.t '' G, ?_, measure_mono_null hsub hS_cov⟩
  refine (measure_biUnion_null_iff hS_cnt).2 fun G hG ↦ ?_
  obtain ⟨_, V, hV, _⟩ := isHorizontalLipschitzGraphWith_iff.1 (hS_graph G hG)
  exact volume_image_t_eq_zero_of_isHorizontalLipschitzGraph hV.1 hm2
    (isHorizontalLipschitzGraph_iff.2 ⟨1, hS_graph G hG⟩)

/-- **Remark 3.2(3) (`\label{graphrem}`)**: on any bounded set $A \cap \overline{B}(0, R)$ inside
a horizontal plane $V \le H$, the Euclidean lift of `graphMap g` is Euclidean Lipschitz. -/
theorem lipschitzOnWith_toEuclidean_graphMap_of_isHorizontalPlane
    {V : Submodule ℝ (ParabolicSpace n)} (hVH : V ≤ horizontalHyperplane n) {L R : ℝ}
    (_hL : 0 ≤ L) (_hR : 0 ≤ R) {A : Set (ParabolicSpace n)}
    {g : ParabolicSpace n → ParabolicSpace n} (hg : IsParabolicLipschitzGraphFun V L A g) :
    LipschitzOnWith (Real.toNNReal (1 + L + 2 * L ^ 2 * R))
      (fun z ↦ toEuclidean (graphMap g (toEuclidean.symm z)))
      (toEuclidean '' (A ∩ closedBall 0 R)) := by
  obtain ⟨hAV, _, hgLip⟩ := isParabolicLipschitzGraphFun_iff.1 hg
  refine LipschitzOnWith.of_dist_le' ?_
  rintro _ ⟨x, ⟨hxA, hxR⟩, rfl⟩ _ ⟨y, ⟨hyA, hyR⟩, rfl⟩
  simp only [ContinuousLinearEquiv.symm_apply_apply]
  have hxy_dist : dist x y = dist (toEuclidean x) (toEuclidean y) :=
    dist_eq_euclidean_of_t_eq_zero (mem_horizontalHyperplane.1 (hVH (hAV hxA)))
      (mem_horizontalHyperplane.1 (hVH (hAV hyA)))
  have hxy_le : dist x y ≤ 2 * R := by
    have h := dist_triangle x 0 y
    have hy0 : dist 0 y ≤ R := by rw [dist_comm]; exact mem_closedBall.1 hyR
    linarith [mem_closedBall.1 hxR]
  have hgn : (g x - g y).homNorm ≤ L * dist x y := dist_eq (g x) (g y) ▸ hgLip x hxA y hyA
  have hnorm : ‖toEuclidean (g x - g y)‖ ≤ ‖(g x - g y).x‖ + |(g x - g y).t| := by
    have hsq : ‖toEuclidean (g x - g y)‖ ^ 2 ≤ (‖(g x - g y).x‖ + |(g x - g y).t|) ^ 2 := by
      rw [norm_toEuclidean_sq, ← sq_abs (g x - g y).t]
      linarith [mul_nonneg (norm_nonneg (g x - g y).x) (abs_nonneg (g x - g y).t)]
    simpa only [Real.sqrt_sq (norm_nonneg _),
      Real.sqrt_sq (add_nonneg (norm_nonneg _) (abs_nonneg _))] using Real.sqrt_le_sqrt hsq
  have ht_le : |(g x - g y).t| ≤ (2 * L ^ 2 * R) * dist x y := calc
    |(g x - g y).t| ≤ (g x - g y).homNorm ^ 2 := abs_t_le_homNorm_sq _
    _ ≤ (L * dist x y) ^ 2 := pow_le_pow_left₀ (homNorm_nonneg _) hgn 2
    _ = (L ^ 2 * dist x y) * dist x y := by ring
    _ ≤ (L ^ 2 * (2 * R)) * dist x y := by gcongr
    _ = (2 * L ^ 2 * R) * dist x y := by ring
  have htri : dist (toEuclidean (graphMap g x)) (toEuclidean (graphMap g y)) ≤
      dist (toEuclidean x) (toEuclidean y) + ‖toEuclidean (g x - g y)‖ := by
    have h1 : dist (toEuclidean (graphMap g x)) (toEuclidean (graphMap g y)) ≤
        dist (toEuclidean x) (toEuclidean y) + dist (toEuclidean (g x)) (toEuclidean (g y)) := by
      simpa only [graphMap_apply, map_add, dist_eq_norm, add_sub_add_comm] using
        norm_add_le (toEuclidean x - toEuclidean y) (toEuclidean (g x) - toEuclidean (g y))
    rwa [dist_eq_norm (toEuclidean (g x)), ← map_sub] at h1
  have hexp : (1 + L + 2 * L ^ 2 * R) * dist (toEuclidean x) (toEuclidean y) =
      dist (toEuclidean x) (toEuclidean y) + L * dist x y + (2 * L ^ 2 * R) * dist x y := by
    rw [← hxy_dist]; ring
  linarith [(norm_x_le_homNorm (g x - g y)).trans hgn]

/-- **Remark 3.2(3) (`\label{graphrem}`)**: every horizontal $m$-Lipschitz graph is Euclidean
$m$-rectifiable. -/
theorem isEuclideanRectifiable_of_isHorizontalLipschitzGraph {G : Set (ParabolicSpace n)}
    (hG : IsHorizontalLipschitzGraph n m G) : IsEuclideanRectifiable n m G := by
  obtain ⟨L, hGL⟩ := isHorizontalLipschitzGraph_iff.1 hG
  obtain ⟨hL, V, hV, A, g, hg, rfl⟩ := isHorizontalLipschitzGraphWith_iff.1 hGL
  rw [isEuclideanRectifiable_iff]
  let ι := horizEmbed hV
  let φ : EuclideanSpace ℝ (Fin m) → ParabolicEuclidean n := fun u ↦ toEuclidean (graphMap g (ι u))
  have hG_eq : toEuclidean '' parabolicGraph A g =
      ⋃ k : ℕ, φ '' (ι ⁻¹' (A ∩ closedBall 0 (k : ℝ))) := by
    ext z
    simp only [mem_iUnion, mem_image, mem_parabolicGraph, mem_preimage, mem_inter_iff,
      mem_closedBall, φ, graphMap_apply]
    refine ⟨?_, fun ⟨_, u, ⟨huA, _⟩, hu⟩ ↦ ⟨ι u + g (ι u), ⟨ι u, huA, rfl⟩, hu⟩⟩
    rintro ⟨_, ⟨x, hxA, rfl⟩, rfl⟩
    obtain ⟨u, rfl⟩ := (range_horizEmbed hV).symm ▸ (isParabolicLipschitzGraphFun_iff.1 hg).1 hxA
    obtain ⟨k, hk⟩ := exists_nat_ge (dist (ι u) 0)
    exact ⟨k, u, ⟨hxA, hk⟩, rfl⟩
  rw [hG_eq]
  refine TauCeti.CountablyRectifiable.iUnion fun k ↦ ?_
  have hLip := lipschitzOnWith_toEuclidean_graphMap_of_isHorizontalPlane hV.2.2.1 hL.le
    (Nat.cast_nonneg k) hg
  refine TauCeti.CountablyRectifiable.of_lipschitzOnWith
    (K := Real.toNNReal (1 + L + 2 * L ^ 2 * k)) (LipschitzOnWith.of_dist_le' fun u hu v hv ↦ ?_)
  have h1 := hLip.dist_le_mul (toEuclidean (ι u)) ⟨ι u, hu, rfl⟩ (toEuclidean (ι v)) ⟨ι v, hv, rfl⟩
  simp only [ContinuousLinearEquiv.symm_apply_apply] at h1
  have hd : dist (toEuclidean (ι u)) (toEuclidean (ι v)) = dist u v := by
    rw [← euclideanDist_def,
      ← dist_eq_euclidean_of_t_eq_zero (horizEmbed_t hV u) (horizEmbed_t hV v),
      (isometry_horizEmbed hV).dist_eq]
  rwa [Real.coe_toNNReal _ (by positivity), hd] at h1

/-- **Remark 3.2(3) (`\label{graphrem}`)**: any Euclidean $L$-Lipschitz graph function over a
vertical plane $V$ on a subset $A \subseteq V$ of Euclidean diameter $\le 1$ is a parabolic
$L$-Lipschitz graph function over $V$. -/
theorem isParabolicLipschitzGraphFun_of_euclidean {V : Submodule ℝ (ParabolicSpace n)}
    (hV : IsVerticalPlane n m V) {L : ℝ} (hL : 0 ≤ L) {A : Set (ParabolicSpace n)}
    (hAV : A ⊆ (V : Set (ParabolicSpace n))) (hd : ∀ x ∈ A, ∀ y ∈ A, euclideanDist x y ≤ 1)
    {g : ParabolicSpace n → ParabolicSpace n} (hgO : ∀ x ∈ A, g x ∈ orthCompl V)
    (hgLip : ∀ x ∈ A, ∀ y ∈ A, euclideanDist (g x) (g y) ≤ L * euclideanDist x y) :
    IsParabolicLipschitzGraphFun V L A g := by
  refine isParabolicLipschitzGraphFun_iff.2 ⟨hAV, hgO, fun x hx y hy ↦ ?_⟩
  have hOH : orthCompl V ≤ horizontalHyperplane n :=
    (orthCompl_verticalAxis (n := n)) ▸ orthCompl_anti hV.2.2.1
  have hxy_le : euclideanDist x y ≤ dist x y := by
    have he0 : 0 ≤ euclideanDist x y := by rw [euclideanDist_def]; exact dist_nonneg
    have htsq : (x.t - y.t) ^ 2 ≤ |x.t - y.t| := by
      have hsq : (x.t - y.t) ^ 2 ≤ 1 := by
        have h1 : (x.t - y.t) ^ 2 ≤ euclideanDist x y ^ 2 := by
          rw [euclideanDist_sq]; linarith [sq_nonneg ‖x.x - y.x‖]
        exact h1.trans ((pow_le_pow_left₀ he0 (hd x hx y hy) 2).trans_eq (one_pow 2))
      have habs : |x.t - y.t| ≤ 1 := abs_le.2 ⟨by nlinarith, by nlinarith⟩
      nlinarith [sq_abs (x.t - y.t), abs_nonneg (x.t - y.t)]
    have hsq_le : euclideanDist x y ^ 2 ≤ dist x y ^ 2 := by
      rw [euclideanDist_sq, dist_eq, homNorm_sq, sub_x, sub_t]; linarith
    simpa [Real.sqrt_sq he0, Real.sqrt_sq dist_nonneg] using Real.sqrt_le_sqrt hsq_le
  rw [dist_eq_euclidean_of_t_eq_zero (mem_horizontalHyperplane.1 (hOH (hgO x hx)))
    (mem_horizontalHyperplane.1 (hOH (hgO y hy)))]
  exact (hgLip x hx y hy).trans (mul_le_mul_of_nonneg_left hxy_le hL)

/-- **Remark 3.2(3) (`\label{graphrem}`)**: any Euclidean $L$-Lipschitz graph over a vertical
plane $V$ restricts on every parabolic closed ball of radius $r$ ($2r \le 1$) to a vertical
$(m, L)$-Lipschitz graph. -/
theorem isVerticalLipschitzGraphWith_inter_closedBall_of_euclideanLipschitz
    {V : Submodule ℝ (ParabolicSpace n)} (hV : IsVerticalPlane n m V) {L : ℝ} (hL : 0 < L)
    {A : Set (ParabolicSpace n)} (hAV : A ⊆ (V : Set (ParabolicSpace n)))
    {g : ParabolicSpace n → ParabolicSpace n} (hgO : ∀ x ∈ A, g x ∈ orthCompl V)
    (hgLip : ∀ x ∈ A, ∀ y ∈ A, euclideanDist (g x) (g y) ≤ L * euclideanDist x y)
    (p : ParabolicSpace n) {r : ℝ} (hr : 2 * r ≤ 1) :
    IsVerticalLipschitzGraphWith n m L (parabolicGraph A g ∩ closedBall p r) := by
  let B : Set (ParabolicSpace n) := {x ∈ A | graphMap g x ∈ closedBall p r}
  have hB_eq : parabolicGraph A g ∩ closedBall p r = parabolicGraph B g := by
    ext q; simp only [mem_inter_iff, mem_parabolicGraph, ← graphMap_apply]
    exact ⟨fun ⟨⟨x, hxA, hxq⟩, hq⟩ ↦ ⟨x, ⟨hxA, hxq ▸ hq⟩, hxq⟩,
      fun ⟨x, ⟨hxA, hq⟩, hxq⟩ ↦ ⟨⟨x, hxA, hxq⟩, hxq ▸ hq⟩⟩
  have hB_fun : IsParabolicLipschitzGraphFun V L B g := by
    refine isParabolicLipschitzGraphFun_of_euclidean (A := B) hV hL.le (fun x hx ↦ hAV hx.1)
      (fun x hx y hy ↦ ?_) (fun x hx ↦ hgO x hx.1) (fun x hx y hy ↦ hgLip x hx.1 y hy.1)
    have hd_par : dist (graphMap g x) (graphMap g y) ≤ 1 := by
      have htri := dist_triangle (graphMap g x) p (graphMap g y)
      rw [dist_comm p (graphMap g y)] at htri
      linarith [mem_closedBall.1 hx.2, mem_closedBall.1 hy.2]
    have hpx : proj V (graphMap g x) = x := by
      rw [graphMap_apply, map_add, proj_of_mem (hAV hx.1), proj_eq_zero_iff.2 (hgO x hx.1),
        add_zero]
    have hpy : proj V (graphMap g y) = y := by
      rw [graphMap_apply, map_add, proj_of_mem (hAV hy.1), proj_eq_zero_iff.2 (hgO y hy.1),
        add_zero]
    have hproj_le : euclideanDist x y ≤ euclideanDist (graphMap g x) (graphMap g y) := by
      calc euclideanDist x y
          = ‖toEuclidean x - toEuclidean y‖ := by rw [euclideanDist_def, dist_eq_norm]
        _ = ‖(toEuclideanSubmodule V).starProjection
              (toEuclidean (graphMap g x) - toEuclidean (graphMap g y))‖ := by
            rw [map_sub, ← toEuclidean_proj, ← toEuclidean_proj, hpx, hpy]
        _ ≤ ‖toEuclidean (graphMap g x) - toEuclidean (graphMap g y)‖ :=
            norm_starProjection_apply_le (toEuclideanSubmodule V) _
        _ = euclideanDist (graphMap g x) (graphMap g y) := by
            rw [euclideanDist_def, dist_eq_norm]
    exact hproj_le.trans ((euclideanDist_le_dist_of_dist_le_one hd_par).trans hd_par)
  exact isVerticalLipschitzGraphWith_iff.2 ⟨hL, V, hV, B, g, hB_fun, hB_eq⟩

end HorizontalAndEuclidean

/-! ### 2. Vertical Graphs & Euclidean Hausdorff Dimension / Measure (Lemma 3.3 `\label{HVlm1}`) -/

section VerticalDimensionAndMeasure
variable {n m : ℕ}

private lemma dimH_parabolicGraph_bounded_le {V : Submodule ℝ (ParabolicSpace n)}
    (hV : IsVerticalPlane n m V) {L : ℝ} (hL : 0 < L) {A : Set (ParabolicSpace n)}
    {g : ParabolicSpace n → ParabolicSpace n} (hg : IsParabolicLipschitzGraphFun V L A g) (R : ℕ) :
    dimH (toEuclidean '' parabolicGraph {x ∈ A | ‖x.x‖ ≤ (R + 1 : ℝ) ∧ |x.t| ≤ (R + 1 : ℝ)} g) ≤
      ((m : ℝ≥0∞) + n) / 2 := by
  classical
  have hm2 : 2 ≤ m := hV.1
  have hmn1 : m ≤ n + 1 := hV.2.1
  let dV : ℕ := m - 2
  let dW : ℕ := n + 2 - m
  have hdimV : finrank ℝ (spatialSubmodule V) = dV := by
    rw [← spatialSubmodule_inf_horizontalHyperplane V,
      finrank_spatialSubmodule_of_le_horizontal inf_le_right, hV.finrank_inf_horizontalHyperplane]
  have hW := hV.isHorizontalPlane_orthCompl
  have hdimW : finrank ℝ (spatialSubmodule (orthCompl V)) = dW :=
    (finrank_spatialSubmodule_of_le_horizontal hW.2.2.1).trans hW.2.2.2
  obtain ⟨bV⟩ : Nonempty (OrthonormalBasis (Fin dV) ℝ (spatialSubmodule V)) :=
    ⟨subspaceBasis hdimV⟩
  obtain ⟨bW⟩ : Nonempty (OrthonormalBasis (Fin dW) ℝ (spatialSubmodule (orthCompl V))) :=
    ⟨subspaceBasis hdimW⟩
  obtain ⟨hAV, hgO, hgLip⟩ := isParabolicLipschitzGraphFun_iff.1 hg
  let B : Set (ParabolicSpace n) := {x ∈ A | ‖x.x‖ ≤ (R + 1 : ℝ) ∧ |x.t| ≤ (R + 1 : ℝ)}
  let M₀ : ℝ := R + 1
  let C₁ : ℝ := L * √((dV : ℝ) + 1)
  refine dimH_le fun s hs_top ↦ ?_
  by_contra hs_gt
  rw [not_le] at hs_gt
  have hs_real : ((m : ℝ) + n) / 2 < (s : ℝ) := by
    have hs_pos : (0 : ℝ) < s :=
      NNReal.coe_pos.2 (pos_iff_ne_zero.2 fun hs0 ↦ by simp [hs0] at hs_gt)
    have h1 : ENNReal.ofReal (((m : ℝ) + n) / 2) = ((m : ℝ≥0∞) + n) / 2 := by
      rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_add (Nat.cast_nonneg m)
        (Nat.cast_nonneg n), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
    rw [← h1, ← ENNReal.ofReal_coe_nnreal] at hs_gt
    exact (ENNReal.ofReal_lt_ofReal_iff hs_pos).1 hs_gt
  let r_seq : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hr_pos : ∀ k, 0 < r_seq k := fun k ↦ by dsimp [r_seq]; positivity
  have hr_le : ∀ k, r_seq k ≤ 1 := fun k ↦ div_le_one_of_le₀ (by linarith) (by positivity)
  let K₁ : ℕ → ℕ := fun k ↦ ⌈2 * M₀ / r_seq k⌉₊ + 1
  let K₂ : ℕ → ℕ := fun k ↦ ⌈2 * C₁ / √(r_seq k)⌉₊ + 1
  let ι : ℕ → Type := fun k ↦ (Fin dV → Fin (K₁ k)) × Fin (K₁ k) × (Fin dW → Fin (K₂ k))
  let cellV (k : ℕ) (α : Fin dV → Fin (K₁ k)) (β : Fin (K₁ k)) : Set (ParabolicSpace n) :=
    {x ∈ B | (∀ i, subspaceCoord bV x.x i ∈
        Icc (-M₀ + (α i : ℝ) * r_seq k) (-M₀ + ((α i : ℝ) + 1) * r_seq k)) ∧
      x.t ∈ Icc (-M₀ + (β : ℝ) * r_seq k) (-M₀ + ((β : ℝ) + 1) * r_seq k)}
  let box (k : ℕ) (idx : ι k) : Set (ParabolicEuclidean n) :=
    if hne : (cellV k idx.1 idx.2.1).Nonempty then
      let x₀ := hne.some
      toEuclidean '' {p | ∃ x ∈ cellV k idx.1 idx.2.1, p = graphMap g x ∧
        ∀ j, subspaceCoord bW (g x).x j ∈
          Icc (subspaceCoord bW (g x₀).x j - C₁ * √(r_seq k) + (idx.2.2 j : ℝ) * r_seq k)
            (subspaceCoord bW (g x₀).x j - C₁ * √(r_seq k) + ((idx.2.2 j : ℝ) + 1) * r_seq k)}
    else ∅
  have hcov : ∀ k, toEuclidean '' parabolicGraph B g ⊆ ⋃ idx : ι k, box k idx := by
    rintro k _ ⟨_, hxmem, rfl⟩
    obtain ⟨x, hxB, rfl⟩ := mem_parabolicGraph.1 hxmem
    have hK₁ : 1 ≤ K₁ k := Nat.succ_pos _
    have hK₂ : 1 ≤ K₂ k := Nat.succ_pos _
    have hK₁_mul : M₀ ≤ -M₀ + (K₁ k : ℝ) * r_seq k := by
      have hceil : 2 * M₀ / r_seq k ≤ (K₁ k : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_add_right _ 1)
      linarith [(div_le_iff₀ (hr_pos k)).1 hceil]
    have hcoordV : ∀ i : Fin dV, ∃ a : Fin (K₁ k), subspaceCoord bV x.x i ∈
        Icc (-M₀ + (a : ℝ) * r_seq k) (-M₀ + ((a : ℝ) + 1) * r_seq k) := fun i ↦ by
      have habs : |subspaceCoord bV x.x i| ≤ M₀ := by
        have h0 : subspaceCoord bV 0 i = 0 := by simp [subspaceCoord]
        have hle := abs_subspaceCoord_sub_le bV x.x 0 i
        rw [h0, sub_zero, sub_zero] at hle
        exact hle.trans hxB.2.1
      exact exists_fin_grid_Icc hK₁ (hr_pos k) (neg_le_of_abs_le habs)
        ((le_of_abs_le habs).trans hK₁_mul)
    choose α hα using hcoordV
    obtain ⟨β, hβ⟩ := exists_fin_grid_Icc hK₁ (hr_pos k) (neg_le_of_abs_le hxB.2.2)
      ((le_of_abs_le hxB.2.2).trans hK₁_mul)
    have hx_cell : x ∈ cellV k α β := ⟨hxB, hα, hβ⟩
    have hne : (cellV k α β).Nonempty := ⟨x, hx_cell⟩
    let x₀ := hne.some
    have hx₀_cell : x₀ ∈ cellV k α β := hne.some_mem
    have hxx₀_dist : dist x x₀ ≤ √((dV : ℝ) + 1) * √(r_seq k) := by
      have hx_sub := mem_spatialSubmodule_of_mem_of_verticalAxis_le hV.2.2.1 (hAV hxB.1)
      have hx₀_sub := mem_spatialSubmodule_of_mem_of_verticalAxis_le hV.2.2.1 (hAV hx₀_cell.1.1)
      have hnorm_sq := norm_sq_sub_le_of_subspaceCoord_grid bV hx_sub hx₀_sub 0
        (fun _ ↦ -M₀) (fun i ↦ (α i : ℝ)) (hr_pos k).le
        (fun i ↦ by rw [sub_zero]; exact hα i)
        (fun i ↦ by rw [sub_zero]; exact hx₀_cell.2.1 i)
      have ht_abs : |x.t - x₀.t| ≤ r_seq k := abs_le.2
        ⟨by linarith [hβ.1, hx₀_cell.2.2.2], by linarith [hβ.2, hx₀_cell.2.2.1]⟩
      have hr_sq : r_seq k ^ 2 ≤ r_seq k := by
        simpa only [sq] using mul_le_of_le_one_right (hr_pos k).le (hr_le k)
      have hsq : dist x x₀ ^ 2 ≤ (√((dV : ℝ) + 1) * √(r_seq k)) ^ 2 := by
        rw [dist_eq, homNorm_sq, sub_x, sub_t, mul_pow, Real.sq_sqrt (by positivity),
          Real.sq_sqrt (hr_pos k).le]
        nlinarith [sq_nonneg (r_seq k)]
      simpa only [Real.sqrt_sq dist_nonneg,
        Real.sqrt_sq (by positivity : 0 ≤ √((dV : ℝ) + 1) * √(r_seq k))] using
          Real.sqrt_le_sqrt hsq
    have hK₂_mul : C₁ * √(r_seq k) ≤ -C₁ * √(r_seq k) + (K₂ k : ℝ) * r_seq k := by
      have hsqrt_pos : 0 < √(r_seq k) := Real.sqrt_pos.2 (hr_pos k)
      have hceil : 2 * C₁ / √(r_seq k) ≤ (K₂ k : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_add_right _ 1)
      have hmul := mul_le_mul_of_nonneg_right ((div_le_iff₀ hsqrt_pos).1 hceil) hsqrt_pos.le
      rw [mul_assoc (K₂ k : ℝ), Real.mul_self_sqrt (hr_pos k).le] at hmul
      linarith
    have hcoordW : ∀ j : Fin dW, ∃ c : Fin (K₂ k), subspaceCoord bW (g x).x j ∈
        Icc (subspaceCoord bW (g x₀).x j - C₁ * √(r_seq k) + (c : ℝ) * r_seq k)
          (subspaceCoord bW (g x₀).x j - C₁ * √(r_seq k) + ((c : ℝ) + 1) * r_seq k) := fun j ↦ by
      have hdiff_cW : |subspaceCoord bW (g x).x j - subspaceCoord bW (g x₀).x j| ≤
          C₁ * √(r_seq k) := by
        have h1 := abs_subspaceCoord_sub_le bW (g x).x (g x₀).x j
        rw [← sub_x] at h1
        have h2 : ‖(g x - g x₀).x‖ ≤ L * dist x x₀ :=
          (norm_x_le_homNorm _).trans (dist_eq (g x) (g x₀) ▸ hgLip x hxB.1 x₀ hx₀_cell.1.1)
        exact h1.trans (h2.trans ((mul_le_mul_of_nonneg_left hxx₀_dist hL.le).trans_eq
          (by dsimp [C₁]; ring)))
      exact exists_fin_grid_Icc hK₂ (hr_pos k) (by linarith [neg_le_of_abs_le hdiff_cW])
        (by linarith [le_of_abs_le hdiff_cW, hK₂_mul])
    choose γ hγ using hcoordW
    refine mem_iUnion.2 ⟨(α, β, γ), ?_⟩
    simp only [box, hne, ↓reduceDIte]
    exact ⟨x + g x, ⟨x, hx_cell, (graphMap_apply g x).symm, hγ⟩, rfl⟩
  have hdiam : ∀ k (idx : ι k),
      Metric.ediam (box k idx) ≤ ENNReal.ofReal (√((n : ℝ) + 1) * r_seq k) := by
    rintro k ⟨α, β, γ⟩
    by_cases hne : (cellV k α β).Nonempty
    · simp only [box, hne, ↓reduceDIte]
      refine Metric.ediam_le ?_
      rintro _ ⟨_, ⟨x₁, hx₁, rfl, hγ₁⟩, rfl⟩ _ ⟨_, ⟨x₂, hx₂, rfl, hγ₂⟩, rfl⟩
      rw [edist_dist, dist_eq_norm, ← map_sub]
      refine ENNReal.ofReal_le_ofReal ?_
      have hx₁_sub := mem_spatialSubmodule_of_mem_of_verticalAxis_le hV.2.2.1 (hAV hx₁.1.1)
      have hx₂_sub := mem_spatialSubmodule_of_mem_of_verticalAxis_le hV.2.2.1 (hAV hx₂.1.1)
      have hgx₁_sub := mem_spatialSubmodule_orthCompl_of_mem hW.2.2.1 (hgO x₁ hx₁.1.1)
      have hgx₂_sub := mem_spatialSubmodule_orthCompl_of_mem hW.2.2.1 (hgO x₂ hx₂.1.1)
      have hVx_sq := norm_sq_sub_le_of_subspaceCoord_grid bV hx₁_sub hx₂_sub 0
        (fun _ ↦ -M₀) (fun i ↦ (α i : ℝ)) (hr_pos k).le
        (fun i ↦ by rw [sub_zero]; exact hx₁.2.1 i)
        (fun i ↦ by rw [sub_zero]; exact hx₂.2.1 i)
      have hWx_sq := norm_sq_sub_le_of_subspaceCoord_grid bW hgx₁_sub hgx₂_sub 0
        (fun j ↦ subspaceCoord bW (g hne.some).x j - C₁ * √(r_seq k))
        (fun j ↦ (γ j : ℝ)) (hr_pos k).le
        (fun j ↦ by rw [sub_zero]; exact hγ₁ j)
        (fun j ↦ by rw [sub_zero]; exact hγ₂ j)
      have ht_sq : ((graphMap g x₁ - graphMap g x₂).t) ^ 2 ≤ r_seq k ^ 2 := by
        rw [sub_t, graphMap_apply, graphMap_apply, add_t, add_t,
          mem_horizontalHyperplane.1 (hW.2.2.1 (hgO x₁ hx₁.1.1)),
          mem_horizontalHyperplane.1 (hW.2.2.1 (hgO x₂ hx₂.1.1)), add_zero, add_zero, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _)
          (abs_le.2 ⟨by linarith [hx₁.2.2.1, hx₂.2.2.2], by linarith [hx₁.2.2.2, hx₂.2.2.1]⟩) 2
      have htot : ‖toEuclidean (graphMap g x₁ - graphMap g x₂)‖ ^ 2 ≤
          (√((n : ℝ) + 1) * r_seq k) ^ 2 := by
        rw [norm_toEuclidean_sq, sub_x, graphMap_apply, graphMap_apply, add_x, add_x,
          show (x₁.x + (g x₁).x) - (x₂.x + (g x₂).x) =
            (x₁.x - x₂.x) + ((g x₁).x - (g x₂).x) by abel,
          norm_sq_add_spatial_of_orthCompl ((spatialSubmodule V).sub_mem hx₁_sub hx₂_sub)
            ((spatialSubmodule (orthCompl V)).sub_mem hgx₁_sub hgx₂_sub),
          mul_pow, Real.sq_sqrt (by positivity)]
        rw [graphMap_apply, graphMap_apply] at ht_sq
        have hn_cast : (dV : ℝ) + (dW : ℝ) + 1 = (n : ℝ) + 1 := by
          exact_mod_cast (by omega : dV + dW + 1 = n + 1)
        nlinarith [sq_nonneg (r_seq k)]
      simpa only [Real.sqrt_sq (norm_nonneg _),
        Real.sqrt_sq (by positivity : 0 ≤ √((n : ℝ) + 1) * r_seq k)] using Real.sqrt_le_sqrt htot
    · simp only [box, hne, ↓reduceDIte, Metric.ediam_empty, zero_le]
  have hlim_r : Tendsto (fun k ↦ ENNReal.ofReal (√((n : ℝ) + 1) * r_seq k)) atTop (𝓝 0) := by
    have h0 : Tendsto r_seq atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa only [mul_zero, ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal (tendsto_const_nhds.mul h0)
  have hH_le := MeasureTheory.Measure.hausdorffMeasure_le_liminf_sum (s : ℝ)
    (toEuclidean '' parabolicGraph B g) (fun k ↦ ENNReal.ofReal (√((n : ℝ) + 1) * r_seq k))
    hlim_r box (Eventually.of_forall hdiam) (Eventually.of_forall hcov)
  let C_tot : ℝ := (2 * M₀ + 2) ^ (m - 1) * (2 * C₁ + 2) ^ dW * (√((n : ℝ) + 1)) ^ (s : ℝ)
  have hsum_le : ∀ k : ℕ, ∑ idx : ι k, Metric.ediam (box k idx) ^ (s : ℝ) ≤
      ENNReal.ofReal (C_tot * (√(r_seq k)) ^ (2 * (s : ℝ) - ((m : ℝ) + n))) := fun k ↦ by
    let u := √(r_seq k)
    have hu_pos : 0 < u := Real.sqrt_pos.2 (hr_pos k)
    have hu_le : u ≤ 1 := Real.sqrt_le_one.2 (hr_le k)
    have hu_sq : u ^ 2 = r_seq k := Real.sq_sqrt (hr_pos k).le
    have hK₁_bound : (K₁ k : ℝ) * u ^ 2 ≤ 2 * M₀ + 2 := by
      rw [hu_sq]
      have hceil : (K₁ k : ℝ) < 2 * M₀ / r_seq k + 2 := by
        have := Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * M₀ / r_seq k)
        dsimp [K₁]; push_cast; linarith
      have hmul := mul_le_mul_of_nonneg_right hceil.le (hr_pos k).le
      rw [add_mul, div_mul_cancel₀ _ (hr_pos k).ne'] at hmul
      nlinarith [hr_le k]
    have hK₂_bound : (K₂ k : ℝ) * u ≤ 2 * C₁ + 2 := by
      have hceil : (K₂ k : ℝ) < 2 * C₁ / u + 2 := by
        have := Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * C₁ / u)
        dsimp [K₂]; push_cast; linarith
      have hmul := mul_le_mul_of_nonneg_right hceil.le hu_pos.le
      rw [add_mul, div_mul_cancel₀ _ hu_pos.ne'] at hmul
      linarith
    have hterm : ∀ idx : ι k, Metric.ediam (box k idx) ^ (s : ℝ) ≤
        ENNReal.ofReal ((√((n : ℝ) + 1) * r_seq k) ^ (s : ℝ)) := fun idx ↦ by
      rw [← ENNReal.ofReal_rpow_of_pos (by positivity)]
      exact ENNReal.rpow_le_rpow (hdiam k idx) (NNReal.coe_nonneg s)
    refine (Finset.sum_le_sum fun idx _ ↦ hterm idx).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hcard : (Fintype.card (ι k) : ℝ) = (K₁ k : ℝ) ^ (m - 1) * (K₂ k : ℝ) ^ dW := by
      dsimp [ι]
      simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow]
      rw [← mul_assoc, ← pow_succ, show dV + 1 = m - 1 by omega]
    have hr_rpow : (r_seq k) ^ (s : ℝ) =
        (u ^ 2) ^ (m - 1) * u ^ dW * u ^ (2 * (s : ℝ) - ((m : ℝ) + n)) := by
      have h1 : (r_seq k) ^ (s : ℝ) = u ^ (2 * (s : ℝ)) := by
        rw [← hu_sq, ← Real.rpow_natCast u 2, ← Real.rpow_mul hu_pos.le]; push_cast; rfl
      have h2 : (u ^ 2) ^ (m - 1) * u ^ dW = u ^ ((m + n : ℕ) : ℝ) := by
        rw [← pow_mul u 2 (m - 1), ← pow_add u (2 * (m - 1)) dW,
          show 2 * (m - 1) + dW = m + n by omega, Real.rpow_natCast]
      rw [h1, h2, ← Real.rpow_add hu_pos]
      congr 1; push_cast; ring
    rw [hcard, Real.mul_rpow (by positivity) (hr_pos k).le, hr_rpow]
    calc (K₁ k : ℝ) ^ (m - 1) * (K₂ k : ℝ) ^ dW *
          (√((n : ℝ) + 1) ^ (s : ℝ) *
            ((u ^ 2) ^ (m - 1) * u ^ dW * u ^ (2 * (s : ℝ) - ((m : ℝ) + n))))
        = ((K₁ k : ℝ) * u ^ 2) ^ (m - 1) * ((K₂ k : ℝ) * u) ^ dW *
            (√((n : ℝ) + 1)) ^ (s : ℝ) * u ^ (2 * (s : ℝ) - ((m : ℝ) + n)) := by
          rw [mul_pow, mul_pow]; ring
      _ ≤ (2 * M₀ + 2) ^ (m - 1) * (2 * C₁ + 2) ^ dW *
            (√((n : ℝ) + 1)) ^ (s : ℝ) * u ^ (2 * (s : ℝ) - ((m : ℝ) + n)) := by gcongr
  have hlim_tot : Tendsto (fun k : ℕ ↦
      ENNReal.ofReal (C_tot * (√(r_seq k)) ^ (2 * (s : ℝ) - ((m : ℝ) + n)))) atTop (𝓝 0) := by
    have hpow_pos : 0 < 2 * (s : ℝ) - ((m : ℝ) + n) := by linarith
    have h0 : Tendsto r_seq atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hu_lim : Tendsto (fun k : ℕ ↦ √(r_seq k)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp h0
    have hrpow : Tendsto (fun k : ℕ ↦ (√(r_seq k)) ^ (2 * (s : ℝ) - ((m : ℝ) + n)))
        atTop (𝓝 0) := by
      simpa [Real.zero_rpow hpow_pos.ne'] using hu_lim.rpow_const (Or.inr hpow_pos.le)
    simpa [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal (tendsto_const_nhds.mul hrpow)
  have hzero : μH[(s : ℝ)] (toEuclidean '' parabolicGraph B g) = 0 :=
    le_antisymm ((hH_le.trans (Filter.liminf_le_liminf (Eventually.of_forall hsum_le))).trans_eq
      hlim_tot.liminf_eq) zero_le
  rw [hzero] at hs_top
  exact ENNReal.zero_ne_top hs_top

/-- **Lemma 3.3 (`\label{HVlm1}`, repaired)**: any vertical $m$-Lipschitz graph $G$ satisfies
$\dim_{\mathrm{H}, E}(G) \le (m + n) / 2$. -/
theorem euclideanDimH_le_of_isVerticalLipschitzGraph {G : Set (ParabolicSpace n)}
    (hG : IsVerticalLipschitzGraph n m G) : euclideanDimH G ≤ ((m : ℝ≥0∞) + n) / 2 := by
  obtain ⟨L, hGL⟩ := isVerticalLipschitzGraph_iff.1 hG
  obtain ⟨hL, V, hV, A, g, hg, rfl⟩ := isVerticalLipschitzGraphWith_iff.1 hGL
  have hG_eq : toEuclidean '' parabolicGraph A g = ⋃ R : ℕ, toEuclidean ''
      parabolicGraph {x ∈ A | ‖x.x‖ ≤ (R + 1 : ℝ) ∧ |x.t| ≤ (R + 1 : ℝ)} g := by
    ext z
    simp only [mem_iUnion, mem_image, mem_parabolicGraph, mem_ofPred_eq]
    refine ⟨?_, fun ⟨_, _, ⟨x, ⟨hxA, _⟩, hxq⟩, hqz⟩ ↦ ⟨x + g x, ⟨x, hxA, rfl⟩, hxq ▸ hqz⟩⟩
    rintro ⟨_, ⟨x, hxA, rfl⟩, rfl⟩
    obtain ⟨R, hR⟩ := exists_nat_ge (max ‖x.x‖ |x.t|)
    exact ⟨R, x + g x, ⟨x, ⟨hxA, (le_max_left _ _).trans (hR.trans (by linarith)),
      (le_max_right _ _).trans (hR.trans (by linarith))⟩, rfl⟩, rfl⟩
  rw [euclideanDimH_def, hG_eq, dimH_iUnion]
  exact iSup_le fun R ↦ dimH_parabolicGraph_bounded_le hV hL hg R

/-- **Lemma 3.3 (`\label{HVlm1}`, top dimension $m = n + 1$)**: any vertical
$(n + 1)$-Lipschitz graph $G$ satisfies $\dim_{\mathrm{H}, E}(G) \le n + 1 / 2$ and
$\mathcal{H}^{n + 1}_E(G) = 0$. -/
theorem euclideanHausdorff_eq_zero_of_isVerticalLipschitzGraph_top {G : Set (ParabolicSpace n)}
    (hG : IsVerticalLipschitzGraph n (n + 1) G) :
    euclideanDimH G ≤ (n : ℝ≥0∞) + 1 / 2 ∧ euclideanHausdorff (n + 1 : ℝ) G = 0 := by
  have hdim : euclideanDimH G ≤ (n : ℝ≥0∞) + 1 / 2 := by
    refine (euclideanDimH_le_of_isVerticalLipschitzGraph hG).trans_eq ?_
    have h1 : (((n + 1 : ℕ) : ℝ≥0∞) + n) / 2 = ENNReal.ofReal ((2 * (n : ℝ) + 1) / 2) := by
      rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_add (by positivity) one_pos.le,
        ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_one,
        ENNReal.ofReal_natCast, Nat.cast_add, Nat.cast_one]
      ring_nf
    have h2 : (n : ℝ≥0∞) + 1 / 2 = ENNReal.ofReal ((2 * (n : ℝ) + 1) / 2) := by
      rw [show ((2 * (n : ℝ) + 1) / 2) = (n : ℝ) + 1 / 2 by ring,
        ENNReal.ofReal_add (Nat.cast_nonneg n) (by norm_num), ENNReal.ofReal_natCast,
        ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
    rw [h1, h2]
  refine ⟨hdim, ?_⟩
  have hlt : euclideanDimH G < ((n + 1 : ℕ) : ℝ≥0) := by
    refine hdim.trans_lt ?_
    have heq1 : (n : ℝ≥0∞) + 1 / 2 = ENNReal.ofReal ((n : ℝ) + 1 / 2) := by
      rw [ENNReal.ofReal_add (Nat.cast_nonneg n) (by norm_num), ENNReal.ofReal_natCast,
        ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
    have heq2 : ((((n + 1 : ℕ) : ℝ≥0) : ℝ≥0∞)) = ENNReal.ofReal ((n : ℝ) + 1) := by
      rw [ENNReal.coe_natCast, ← ENNReal.ofReal_natCast]; congr 1; push_cast; ring
    rw [heq1, heq2, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    linarith
  convert hausdorffMeasure_of_dimH_lt hlt
  norm_cast

private lemma vertical_subbox_euclid_le {V : Submodule ℝ (ParabolicSpace n)}
    (hV : IsVerticalPlane n m V) {L d : ℝ} (hL : 0 < L) (hd0 : 0 ≤ d) (hdL : d ≤ L)
    {A : Set (ParabolicSpace n)} {g : ParabolicSpace n → ParabolicSpace n}
    (hg : IsParabolicLipschitzGraphFun V L A g)
    (bV : OrthonormalBasis (Fin (m - 2)) ℝ (spatialSubmodule V))
    {x₀ x₁ x₂ : ParabolicSpace n} (hx₀A : x₀ ∈ A) (hx₁A : x₁ ∈ A) (hx₂A : x₂ ∈ A)
    (h₁ : dist (graphMap g x₁) (graphMap g x₀) ≤ d)
    (h₂ : dist (graphMap g x₂) (graphMap g x₀) ≤ d)
    {a : Fin (m - 2) → ℝ}
    (hα₁ : ∀ k, subspaceCoord bV (x₁.x - x₀.x) k ∈ Icc (a k) (a k + L * d))
    (hα₂ : ∀ k, subspaceCoord bV (x₂.x - x₀.x) k ∈ Icc (a k) (a k + L * d)) :
    ‖toEuclidean (graphMap g x₁ - graphMap g x₂)‖ ≤ √((m : ℝ) + 6) * L * d := by
  obtain ⟨hAV, hgO, hgLip⟩ := isParabolicLipschitzGraphFun_iff.1 hg
  have hW := hV.isHorizontalPlane_orthCompl
  have hx₁_sub := mem_spatialSubmodule_of_mem_of_verticalAxis_le hV.2.2.1 (hAV hx₁A)
  have hx₂_sub := mem_spatialSubmodule_of_mem_of_verticalAxis_le hV.2.2.1 (hAV hx₂A)
  have hgx₁_sub := mem_spatialSubmodule_orthCompl_of_mem hW.2.2.1 (hgO x₁ hx₁A)
  have hgx₂_sub := mem_spatialSubmodule_orthCompl_of_mem hW.2.2.1 (hgO x₂ hx₂A)
  have hVx_sq := norm_sq_sub_le_of_subspaceCoord_Icc bV hx₁_sub hx₂_sub (mul_nonneg hL.le hd0)
    hα₁ hα₂
  have hx₁₀ : dist x₁ x₀ ≤ d :=
    (dist_le_dist_graphMap (Or.inr hV) hg hx₁A hx₀A).trans h₁
  have hx₂₀ : dist x₂ x₀ ≤ d :=
    (dist_le_dist_graphMap (Or.inr hV) hg hx₂A hx₀A).trans h₂
  have hWx_sq : ‖(g x₁).x - (g x₂).x‖ ^ 2 ≤ 4 * (L * d) ^ 2 := by
    have ha1 : ‖(g x₁).x - (g x₀).x‖ ≤ L * d :=
      (norm_x_le_homNorm (g x₁ - g x₀)).trans
        ((dist_eq (g x₁) (g x₀) ▸ hgLip x₁ hx₁A x₀ hx₀A).trans
          (mul_le_mul_of_nonneg_left hx₁₀ hL.le))
    have ha2 : ‖(g x₂).x - (g x₀).x‖ ≤ L * d :=
      (norm_x_le_homNorm (g x₂ - g x₀)).trans
        ((dist_eq (g x₂) (g x₀) ▸ hgLip x₂ hx₂A x₀ hx₀A).trans
          (mul_le_mul_of_nonneg_left hx₂₀ hL.le))
    have htri : ‖(g x₁).x - (g x₂).x‖ ≤ 2 * (L * d) := by
      have := norm_sub_le ((g x₁).x - (g x₀).x) ((g x₂).x - (g x₀).x)
      simpa only [sub_sub_sub_cancel_right] using this.trans (by linarith)
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) htri 2]
  have ht_sq : ((graphMap g x₁ - graphMap g x₂).t) ^ 2 ≤ 4 * (L * d) ^ 2 := by
    have h1' : |x₁.t - x₀.t| ≤ d ^ 2 :=
      (abs_t_le_homNorm_sq (x₁ - x₀)).trans (pow_le_pow_left₀ dist_nonneg hx₁₀ 2)
    have h2' : |x₂.t - x₀.t| ≤ d ^ 2 :=
      (abs_t_le_homNorm_sq (x₂ - x₀)).trans (pow_le_pow_left₀ dist_nonneg hx₂₀ 2)
    have ht_eq : (graphMap g x₁ - graphMap g x₂).t = (x₁.t - x₀.t) - (x₂.t - x₀.t) := by
      rw [sub_t, graphMap_apply, graphMap_apply, add_t, add_t,
        mem_horizontalHyperplane.1 (hW.2.2.1 (hgO x₁ hx₁A)),
        mem_horizontalHyperplane.1 (hW.2.2.1 (hgO x₂ hx₂A))]; ring
    have hdsq : d ^ 2 ≤ L * d := by nlinarith
    have habs : |(graphMap g x₁ - graphMap g x₂).t| ≤ 2 * (L * d) := by
      rw [ht_eq]; exact (abs_sub _ _).trans (by linarith)
    rw [← sq_abs]; nlinarith [pow_le_pow_left₀ (abs_nonneg _) habs 2]
  have htot :
      ‖toEuclidean (graphMap g x₁ - graphMap g x₂)‖ ^ 2 ≤ (√((m : ℝ) + 6) * L * d) ^ 2 := by
    rw [norm_toEuclidean_sq, sub_x, graphMap_apply, graphMap_apply, add_x, add_x,
      show (x₁.x + (g x₁).x) - (x₂.x + (g x₂).x) = (x₁.x - x₂.x) + ((g x₁).x - (g x₂).x) by abel,
      norm_sq_add_spatial_of_orthCompl ((spatialSubmodule V).sub_mem hx₁_sub hx₂_sub)
        ((spatialSubmodule (orthCompl V)).sub_mem hgx₁_sub hgx₂_sub),
      mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    have hm_cast : ((m - 2 : ℕ) : ℝ) + 4 + 4 = (m : ℝ) + 6 := by
      rw [Nat.cast_sub hV.1]; ring
    rw [graphMap_apply, graphMap_apply] at ht_sq
    rw [mul_pow L d] at hVx_sq hWx_sq ht_sq
    nlinarith [sq_nonneg (L * d)]
  simpa only [Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (by positivity : 0 ≤ √((m : ℝ) + 6) * L * d)] using Real.sqrt_le_sqrt htot

/-- **Lemma 3.3 (`\label{HVlm1}`, $(m, L)$-scaling)**: for $2 \le m \le n + 1$, there exists
$C(m) > 0$ such that for any $0 < L \le 1$, any vertical $(m, L)$-Lipschitz graph
$G = G_g$, and any subset $F \subseteq G$,
$\mathcal{H}^m_E(F) \le C(m) L^2 \mathcal{H}^m(F)$. -/
theorem exists_euclideanHausdorff_le_mul_sq_of_isVerticalPlane (hm2 : 2 ≤ m) (_hmn1 : m ≤ n + 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {L : ℝ}, 0 < L → L ≤ 1 → ∀ {V : Submodule ℝ (ParabolicSpace n)},
      IsVerticalPlane n m V → ∀ {A : Set (ParabolicSpace n)}
      {g : ParabolicSpace n → ParabolicSpace n}, IsParabolicLipschitzGraphFun V L A g →
      ∀ F : Set (ParabolicSpace n), F ⊆ parabolicGraph A g →
        euclideanHausdorff (m : ℝ) F ≤ ENNReal.ofReal (C * L ^ 2) * μH[(m : ℝ)] F := by
  classical
  let C : ℝ := (√((m : ℝ) + 6)) ^ m * (3 : ℝ) ^ (m - 2)
  refine ⟨C, by positivity, fun {L} hL hL1 {V} hV {A} {g} hg F hFG ↦ ?_⟩
  have hdimV : finrank ℝ (spatialSubmodule V) = m - 2 := by
    rw [← spatialSubmodule_inf_horizontalHyperplane V,
      finrank_spatialSubmodule_of_le_horizontal inf_le_right, hV.finrank_inf_horizontalHyperplane]
  obtain ⟨bV⟩ : Nonempty (OrthonormalBasis (Fin (m - 2)) ℝ (spatialSubmodule V)) :=
    ⟨subspaceBasis hdimV⟩
  obtain ⟨hAV, _, _⟩ := isParabolicLipschitzGraphFun_iff.1 hg
  let K : ℕ := ⌈2 / L⌉₊
  have hK1 : 1 ≤ K := Nat.ceil_pos.2 (by positivity)
  have : NeZero K := ⟨by omega⟩
  have hKL : (K : ℝ) * L ≤ 3 := by
    have hlt : (K : ℝ) < 2 / L + 1 := Nat.ceil_lt_add_one (by positivity)
    have hmul := mul_le_mul_of_nonneg_right hlt.le hL.le
    rw [add_mul, div_mul_cancel₀ _ hL.ne'] at hmul; linarith
  let N : ℕ := Fintype.card (Fin (m - 2) → Fin K)
  have hN : 0 < N := by dsimp [N]; rw [Fintype.card_fun, Fintype.card_fin]; positivity
  let eIdx : ℕ × (Fin (m - 2) → Fin K) ≃ ℕ :=
    (Equiv.prodCongr (Equiv.refl ℕ) (Fintype.equivFin (Fin (m - 2) → Fin K))).trans
      (finProdEquiv hN)
  have ha_pos : ENNReal.ofReal (C * L ^ 2) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  rw [euclideanHausdorff_def, MeasureTheory.Measure.hausdorffMeasure_apply]
  refine iSup₂_le fun δ₀ hδ₀ ↦ ?_
  let r_E : ℝ := if δ₀ = ⊤ then 1 else min 1 δ₀.toReal
  have hrE_pos : 0 < r_E := by
    dsimp [r_E]; split_ifs with htop
    · exact one_pos
    · exact lt_min one_pos (ENNReal.toReal_pos hδ₀.ne' htop)
  have hrE_le : ENNReal.ofReal r_E ≤ δ₀ := by
    dsimp [r_E]; split_ifs with htop
    · simp [htop]
    · exact (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans (ENNReal.ofReal_toReal htop).le
  let r_P : ℝ := min (r_E / √((m : ℝ) + 6)) L
  have hrP_pos : 0 < r_P := lt_min (div_pos hrE_pos (by positivity)) hL
  have hrP_le_E : √((m : ℝ) + 6) * r_P ≤ r_E := by
    have := mul_le_mul_of_nonneg_left (min_le_left (r_E / √((m : ℝ) + 6)) L)
      (by positivity : 0 ≤ √((m : ℝ) + 6))
    rwa [mul_div_cancel₀ _ (by positivity)] at this
  have hRHS : ⨅ (t : ℕ → Set (ParabolicSpace n)) (_ : F ⊆ ⋃ i, t i)
      (_ : ∀ i, Metric.ediam (t i) ≤ ENNReal.ofReal r_P),
      ∑' i, ⨆ (_ : (t i).Nonempty), Metric.ediam (t i) ^ (m : ℝ) ≤ μH[(m : ℝ)] F := by
    rw [MeasureTheory.Measure.hausdorffMeasure_apply]
    exact le_iSup₂
      (f := fun (δ : ℝ≥0∞) (_ : 0 < δ) ↦
        ⨅ (t : ℕ → Set (ParabolicSpace n)) (_ : F ⊆ ⋃ i, t i)
          (_ : ∀ i, Metric.ediam (t i) ≤ δ),
          ∑' i, ⨆ (_ : (t i).Nonempty), Metric.ediam (t i) ^ (m : ℝ))
      (ENNReal.ofReal r_P) (ENNReal.ofReal_pos.2 hrP_pos)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hRHS zero_le)
  rw [mul_comm (ENNReal.ofReal (C * L ^ 2)),
    ← ENNReal.div_le_iff_le_mul (Or.inl ha_pos) (Or.inl ENNReal.ofReal_ne_top)]
  refine le_iInf fun t ↦ le_iInf fun ht_cov ↦ le_iInf fun ht_diam ↦ ?_
  rw [ENNReal.div_le_iff_le_mul (Or.inl ha_pos) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  let d_of : ℕ → ℝ := fun i ↦ (Metric.ediam (t i ∩ F)).toReal
  let B : ℕ → (Fin (m - 2) → Fin K) → Set (ParabolicEuclidean n) := fun i α ↦
    if hne : (t i ∩ F).Nonempty then
      if 0 < d_of i then
        toEuclidean '' {p ∈ t i ∩ F | ∃ x ∈ A, p = graphMap g x ∧
          ∀ k : Fin (m - 2), subspaceCoord bV (x.x - (proj V hne.some).x) k ∈
            Icc (-d_of i + (α k : ℝ) * (L * d_of i)) (-d_of i + ((α k : ℝ) + 1) * (L * d_of i))}
      else if α = 0 then toEuclidean '' (t i ∩ F) else ∅
    else ∅
  let u : ℕ → Set (ParabolicEuclidean n) := fun k ↦ B (eIdx.symm k).1 (eIdx.symm k).2
  have hlt_top : ∀ i, Metric.ediam (t i ∩ F) < ⊤ := fun i ↦
    (Metric.ediam_mono inter_subset_left).trans_lt ((ht_diam i).trans_lt ENNReal.ofReal_lt_top)
  have hu_cov : toEuclidean '' F ⊆ ⋃ k, u k := by
    rintro _ ⟨p, hpF, rfl⟩
    obtain ⟨i, hpi⟩ := mem_iUnion.1 (ht_cov hpF)
    have hne : (t i ∩ F).Nonempty := ⟨p, hpi, hpF⟩
    by_cases hd : 0 < d_of i
    · obtain ⟨x, hxA, hxp⟩ := mem_parabolicGraph.1 (hFG hpF)
      obtain ⟨x₀, hx₀A, hx₀p⟩ := mem_parabolicGraph.1 (hFG hne.some_mem.2)
      have hx₀_eq : proj V hne.some = x₀ := by
        rw [← hx₀p, ← graphMap_apply]; exact (hg.proj_graphMap hx₀A).1
      have hdist_p : dist p hne.some ≤ d_of i := by
        refine (ENNReal.ofReal_le_ofReal_iff hd.le).1 ?_
        rw [← edist_dist, ENNReal.ofReal_toReal (hlt_top i).ne]
        exact Metric.edist_le_ediam_of_mem ⟨hpi, hpF⟩ hne.some_mem
      have hxx₀_dist : dist x x₀ ≤ d_of i := by
        refine (dist_le_dist_graphMap (Or.inr hV) hg hxA hx₀A).trans ?_
        rw [graphMap_apply, hxp, graphMap_apply, hx₀p]
        exact hdist_p
      have hcoord : ∀ k : Fin (m - 2), ∃ a : Fin K,
          subspaceCoord bV (x.x - (proj V hne.some).x) k ∈
            Icc (-d_of i + (a : ℝ) * (L * d_of i)) (-d_of i + ((a : ℝ) + 1) * (L * d_of i)) :=
        fun k ↦ by
          have habs : |subspaceCoord bV (x.x - (proj V hne.some).x) k| ≤ d_of i := by
            rw [hx₀_eq]
            have h0 : subspaceCoord bV 0 k = 0 := by simp [subspaceCoord]
            have h1 := abs_subspaceCoord_sub_le bV (x.x - x₀.x) 0 k
            rw [h0, sub_zero, sub_zero] at h1
            exact h1.trans ((norm_x_le_homNorm (x - x₀)).trans (dist_eq x x₀ ▸ hxx₀_dist))
          have hK_mul : d_of i ≤ -d_of i + (K : ℝ) * (L * d_of i) := by
            have hmul := mul_le_mul_of_nonneg_right (Nat.le_ceil (2 / L)) (mul_pos hL hd).le
            have heq : (2 / L) * (L * d_of i) = 2 * d_of i := by field_simp
            linarith
          exact exists_fin_grid_Icc hK1 (mul_pos hL hd) (neg_le_of_abs_le habs)
            ((le_of_abs_le habs).trans hK_mul)
      choose α hα using hcoord
      refine mem_iUnion.2 ⟨eIdx (i, α), ?_⟩
      simp only [u, B, Equiv.symm_apply_apply, hne, ↓reduceDIte, hd, ↓reduceIte]
      exact ⟨p, ⟨⟨hpi, hpF⟩, x, hxA, graphMap_apply g x ▸ hxp.symm, hα⟩, rfl⟩
    · refine mem_iUnion.2 ⟨eIdx (i, 0), ?_⟩
      simp only [u, B, Equiv.symm_apply_apply, hne, ↓reduceDIte, hd, ↓reduceIte]
      exact ⟨p, ⟨hpi, hpF⟩, rfl⟩
  have hdiam_B : ∀ i α (hne : (t i ∩ F).Nonempty) (hd : 0 < d_of i),
      Metric.ediam (B i α) ≤ ENNReal.ofReal (√((m : ℝ) + 6) * L * d_of i) :=
    fun i α hne hd ↦ by
      refine Metric.ediam_le ?_
      simp only [B, hne, ↓reduceDIte, hd, ↓reduceIte]
      rintro _ ⟨p₁, ⟨hp₁, x₁, hx₁A, rfl, hα₁⟩, rfl⟩ _ ⟨p₂, ⟨hp₂, x₂, hx₂A, rfl, hα₂⟩, rfl⟩
      rw [edist_dist, dist_eq_norm, ← map_sub]
      obtain ⟨x₀, hx₀A, hx₀p⟩ := mem_parabolicGraph.1 (hFG hne.some_mem.2)
      have hx₀_eq : proj V hne.some = x₀ := by
        rw [← hx₀p, ← graphMap_apply]; exact (hg.proj_graphMap hx₀A).1
      have hd_le_P : d_of i ≤ r_P :=
        ENNReal.toReal_le_of_le_ofReal hrP_pos.le
          ((Metric.ediam_mono inter_subset_left).trans (ht_diam i))
      have hdist_le : ∀ p ∈ t i ∩ F, dist p (graphMap g x₀) ≤ d_of i :=
        fun p hp ↦ (ENNReal.ofReal_le_ofReal_iff hd.le).1 (by
          rw [← edist_dist, ENNReal.ofReal_toReal (hlt_top i).ne, graphMap_apply, hx₀p]
          exact Metric.edist_le_ediam_of_mem hp hne.some_mem)
      refine ENNReal.ofReal_le_ofReal (vertical_subbox_euclid_le hV hL hd.le
        (hd_le_P.trans (min_le_right _ _)) hg bV hx₀A hx₁A hx₂A
        (hdist_le _ hp₁) (hdist_le _ hp₂)
        (a := fun k ↦ -d_of i + (α k : ℝ) * (L * d_of i))
        (fun k ↦ by
          have hk := hx₀_eq ▸ hα₁ k
          exact ⟨hk.1, hk.2.trans_eq (by ring)⟩)
        (fun k ↦ by
          have hk := hx₀_eq ▸ hα₂ k
          exact ⟨hk.1, hk.2.trans_eq (by ring)⟩))
  have hu_diam : ∀ k, Metric.ediam (u k) ≤ δ₀ := fun k ↦ by
    dsimp only [u]
    set i := (eIdx.symm k).1
    set α := (eIdx.symm k).2
    by_cases hne : (t i ∩ F).Nonempty
    · by_cases hd : 0 < d_of i
      · refine (hdiam_B i α hne hd).trans (le_trans (ENNReal.ofReal_le_ofReal ?_) hrE_le)
        have hd_le_P : d_of i ≤ r_P :=
          ENNReal.toReal_le_of_le_ofReal hrP_pos.le
            ((Metric.ediam_mono inter_subset_left).trans (ht_diam i))
        calc √((m : ℝ) + 6) * L * d_of i
            ≤ √((m : ℝ) + 6) * 1 * d_of i := by gcongr
          _ = √((m : ℝ) + 6) * d_of i := by ring
          _ ≤ √((m : ℝ) + 6) * r_P := by gcongr
          _ ≤ r_E := hrP_le_E
      · simp only [B, hne, ↓reduceDIte, hd, ↓reduceIte]
        split_ifs
        · have h0 : Metric.ediam (t i ∩ F) = 0 := by
            rw [← ENNReal.ofReal_toReal (hlt_top i).ne]
            change ENNReal.ofReal (d_of i) = 0
            simp [le_antisymm (not_lt.1 hd) ENNReal.toReal_nonneg]
          rw [Metric.ediam_eq_zero_iff.2 ((Metric.ediam_eq_zero_iff.1 h0).image toEuclidean)]
          exact zero_le
        · simp
    · simp [B, hne]
  refine le_trans (iInf_le_of_le u (iInf_le_of_le hu_cov (iInf_le_of_le hu_diam le_rfl))) ?_
  have htsum_u : (∑' k, ⨆ (_ : (u k).Nonempty), Metric.ediam (u k) ^ (m : ℝ)) =
      ∑' p : ℕ × (Fin (m - 2) → Fin K),
        ⨆ (_ : (B p.1 p.2).Nonempty), Metric.ediam (B p.1 p.2) ^ (m : ℝ) :=
    eIdx.symm.tsum_eq (fun p ↦ ⨆ (_ : (B p.1 p.2).Nonempty), Metric.ediam (B p.1 p.2) ^ (m : ℝ))
  rw [htsum_u, tsum_prod', ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun i ↦ ?_
  rw [tsum_fintype]
  by_cases hne : (t i ∩ F).Nonempty
  · rw [iSup_pos ⟨hne.some, hne.some_mem.1⟩]
    by_cases hd : 0 < d_of i
    · have hterm : ∀ α, (⨆ (_ : (B i α).Nonempty), Metric.ediam (B i α) ^ (m : ℝ)) ≤
          ENNReal.ofReal ((√((m : ℝ) + 6) * L * d_of i) ^ m) := fun α ↦ iSup_le fun _ ↦ by
        calc Metric.ediam (B i α) ^ (m : ℝ)
            ≤ ENNReal.ofReal (√((m : ℝ) + 6) * L * d_of i) ^ (m : ℝ) :=
              ENNReal.rpow_le_rpow (hdiam_B i α hne hd) (Nat.cast_nonneg m)
          _ = ENNReal.ofReal ((√((m : ℝ) + 6) * L * d_of i) ^ m) := by
              rw [ENNReal.rpow_natCast, ← ENNReal.ofReal_pow (by positivity)]
      refine (Finset.sum_le_sum fun α _ ↦ hterm α).trans ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        nsmul_eq_mul]
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), Nat.cast_pow]
      have hd_le_t : ENNReal.ofReal ((d_of i) ^ m) ≤ Metric.ediam (t i) ^ (m : ℝ) := by
        rw [ENNReal.ofReal_pow hd.le, ← ENNReal.rpow_natCast]
        refine ENNReal.rpow_le_rpow ?_ (Nat.cast_nonneg m)
        dsimp [d_of]; rw [ENNReal.ofReal_toReal (hlt_top i).ne]
        exact Metric.ediam_mono inter_subset_left
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hd_le_t zero_le)
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hLpow : L ^ m = L ^ (m - 2) * L ^ 2 := by
        rw [← pow_add, show m - 2 + 2 = m by omega]
      calc (K : ℝ) ^ (m - 2) * (√((m : ℝ) + 6) * L * d_of i) ^ m
          = (K : ℝ) ^ (m - 2) * (√((m : ℝ) + 6) ^ m * L ^ m * (d_of i) ^ m) := by
            rw [mul_pow, mul_pow]
        _ = ((K : ℝ) * L) ^ (m - 2) * (√((m : ℝ) + 6) ^ m * L ^ 2 * (d_of i) ^ m) := by
            rw [hLpow, mul_pow]; ring
        _ ≤ 3 ^ (m - 2) * (√((m : ℝ) + 6) ^ m * L ^ 2 * (d_of i) ^ m) := by gcongr
        _ = C * L ^ 2 * (d_of i) ^ m := by dsimp [C]; ring
    · have h0 : ∀ α, (⨆ (_ : (B i α).Nonempty), Metric.ediam (B i α) ^ (m : ℝ)) = 0 := fun α ↦ by
        simp only [B, hne, ↓reduceDIte, hd, ↓reduceIte]
        split_ifs with hα0
        · have h0' : Metric.ediam (t i ∩ F) = 0 := by
            rw [← ENNReal.ofReal_toReal (hlt_top i).ne]
            change ENNReal.ofReal (d_of i) = 0
            simp [le_antisymm (not_lt.1 hd) ENNReal.toReal_nonneg]
          simp [Metric.ediam_eq_zero_iff.2 ((Metric.ediam_eq_zero_iff.1 h0').image toEuclidean),
            ENNReal.zero_rpow_of_pos (by positivity : (0 : ℝ) < m)]
        · simp
      rw [Finset.sum_eq_zero fun α _ ↦ h0 α]
      exact zero_le
  · have h0 : ∀ α, (⨆ (_ : (B i α).Nonempty), Metric.ediam (B i α) ^ (m : ℝ)) = 0 :=
      fun α ↦ by simp [B, hne]
    rw [Finset.sum_eq_zero fun α _ ↦ h0 α]
    exact zero_le

/-- **Lemma 3.3 (`\label{HVlm1}`, vertical LG $m$-rectifiable sets)**: if $E$ is vertically
LG $m$-rectifiable with $\mathcal{H}^m(E) < \infty$, then $\mathcal{H}^m_E(E) = 0$. -/
theorem euclideanHausdorff_eq_zero_of_isVerticallyLGRectifiable
    {E : Set (ParabolicSpace n)} (hE : IsVerticallyLGRectifiable n m E)
    (hE_fin : μH[(m : ℝ)] E ≠ ⊤) : euclideanHausdorff (m : ℝ) E = 0 := by
  by_cases hm_rng : 2 ≤ m ∧ m ≤ n + 1
  · obtain ⟨C, _, hbound⟩ :=
      exists_euclideanHausdorff_le_mul_sq_of_isVerticalPlane hm_rng.1 hm_rng.2
    have hL_le : ∀ {L : ℝ}, 0 < L → L ≤ 1 →
        euclideanHausdorff (m : ℝ) E ≤ ENNReal.ofReal (C * L ^ 2) * μH[(m : ℝ)] E := by
      intro L hL hL1
      obtain ⟨S, hS_cnt, hS_graph, hS_cov⟩ := isVerticallyLGRectifiable_iff.1 hE L hL
      rcases S.eq_empty_or_nonempty with rfl | hS_ne
      · simp only [sUnion_empty, sdiff_empty] at hS_cov
        rw [euclideanHausdorff_eq_zero_of_hausdorffMeasure_eq_zero (Nat.cast_nonneg m) hS_cov]
        exact zero_le
      obtain ⟨G, hGS_eq⟩ := hS_cnt.exists_eq_range hS_ne
      choose G' hGG' hG'_cl hG'_graph using fun k : ℕ ↦
        exists_isClosed_superset_of_isVerticalLipschitzGraphWith
          (hS_graph (G k) (hGS_eq ▸ mem_range_self k))
      let D : ℕ → Set (ParabolicSpace n) := disjointed G'
      have hDm : ∀ k, MeasurableSet (D k) :=
        MeasurableSet.disjointed fun k ↦ (hG'_cl k).measurableSet
      have hD_cov : ⋃₀ S ⊆ ⋃ k, D k := by
        rw [hGS_eq, sUnion_range, iUnion_disjointed]; exact iUnion_mono hGG'
      have hnull : euclideanHausdorff (m : ℝ) (E \ ⋃ k, D k) = 0 :=
        euclideanHausdorff_eq_zero_of_hausdorffMeasure_eq_zero (Nat.cast_nonneg m)
          (measure_mono_null (sdiff_subset_sdiff_right hD_cov) hS_cov)
      have hk_le : ∀ k, euclideanHausdorff (m : ℝ) (E ∩ D k) ≤
          ENNReal.ofReal (C * L ^ 2) * μH[(m : ℝ)] (E ∩ D k) := fun k ↦ by
        obtain ⟨_, V, hV, A, g, hg, hGk_eq⟩ := isVerticalLipschitzGraphWith_iff.1 (hG'_graph k)
        exact hbound hL hL1 hV hg (E ∩ D k)
          (inter_subset_right.trans ((disjointed_subset G' k).trans hGk_eq.subset))
      calc euclideanHausdorff (m : ℝ) E
          ≤ euclideanHausdorff (m : ℝ) ((E \ ⋃ k, D k) ∪ ⋃ k, (E ∩ D k)) :=
            euclideanHausdorff_mono (m : ℝ) fun p hp ↦ by
              by_cases hpD : p ∈ ⋃ k, D k
              · exact Or.inr (mem_iUnion.2 ⟨(mem_iUnion.1 hpD).choose, hp,
                  (mem_iUnion.1 hpD).choose_spec⟩)
              · exact Or.inl ⟨hp, hpD⟩
        _ ≤ euclideanHausdorff (m : ℝ) (E \ ⋃ k, D k) +
              euclideanHausdorff (m : ℝ) (⋃ k, (E ∩ D k)) := by
            rw [euclideanHausdorff_def, euclideanHausdorff_def, euclideanHausdorff_def, image_union]
            exact measure_union_le _ _
        _ ≤ ∑' k, euclideanHausdorff (m : ℝ) (E ∩ D k) := by
            rw [hnull, zero_add, euclideanHausdorff_def, image_iUnion]; exact measure_iUnion_le _
        _ ≤ ENNReal.ofReal (C * L ^ 2) * ∑' k, (μH[(m : ℝ)].restrict E) (D k) := by
            refine (tsum_le_tsum hk_le).trans_eq ?_
            rw [ENNReal.tsum_mul_left]
            exact congrArg _ (tsum_congr fun k ↦ by rw [Measure.restrict_apply (hDm k), inter_comm])
        _ = ENNReal.ofReal (C * L ^ 2) * (μH[(m : ℝ)].restrict E) (⋃ k, D k) := by
            rw [measure_iUnion (disjoint_disjointed G') hDm]
        _ ≤ ENNReal.ofReal (C * L ^ 2) * μH[(m : ℝ)] E :=
            mul_le_mul_of_nonneg_left
              ((measure_mono (subset_univ _)).trans_eq (Measure.restrict_apply_univ E)) zero_le
    have hlim :
        Tendsto (fun k : ℕ ↦ ENNReal.ofReal (C * ((1 : ℝ) / (k + 1)) ^ 2) * μH[(m : ℝ)] E)
          atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h0 : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (C * ((1 : ℝ) / (k + 1)) ^ 2))
          atTop (𝓝 0) := by
        simpa [ENNReal.ofReal_zero] using
          ENNReal.tendsto_ofReal (tendsto_const_nhds.mul (h1.pow 2))
      simpa using ENNReal.Tendsto.mul_const h0 (Or.inr hE_fin)
    exact le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds hlim fun k ↦
      hL_le (by positivity) (div_le_one_of_le₀ (by linarith) (by positivity))) zero_le
  · obtain ⟨S, _, hS_graph, hS_cov⟩ := isVerticallyLGRectifiable_iff.1 hE 1 zero_lt_one
    have hS_emp : S = ∅ := eq_empty_of_forall_notMem fun G hGS ↦ by
      obtain ⟨_, V, hV, _⟩ := isVerticalLipschitzGraphWith_iff.1 (hS_graph G hGS)
      exact hm_rng ⟨hV.1, hV.2.1⟩
    rw [hS_emp, sUnion_empty, sdiff_empty] at hS_cov
    exact euclideanHausdorff_eq_zero_of_hausdorffMeasure_eq_zero (Nat.cast_nonneg m) hS_cov

end VerticalDimensionAndMeasure

/-! ### 3. Intersections of Horizontal & Vertical Graphs (Corollary 3.4 `\label{HVlm}`) -/

section HorizontalVerticalIntersections
variable {n m : ℕ}

/-- **Corollary 3.4 (`\label{HVlm}`, unconditional)**: for every $n, m \in \mathbb{N}$, if $G$ is
a horizontal $m$-Lipschitz graph and $G'$ is a vertical $m$-Lipschitz graph, then
$\mathcal{H}^m(G \cap G') = 0$. -/
theorem hausdorffMeasure_inter_eq_zero_of_horizontal_vertical {G G' : Set (ParabolicSpace n)}
    (hG : IsHorizontalLipschitzGraph n m G) (hG' : IsVerticalLipschitzGraph n m G') :
    μH[(m : ℝ)] (G ∩ G') = 0 := by
  obtain ⟨L, hGL⟩ := isHorizontalLipschitzGraph_iff.1 hG
  obtain ⟨_, V, hV, A, g, hg, rfl⟩ := isHorizontalLipschitzGraphWith_iff.1 hGL
  obtain ⟨M, hGM⟩ := isVerticalLipschitzGraph_iff.1 hG'
  obtain ⟨_, W, hW, A', g', hg', rfl⟩ := isVerticalLipschitzGraphWith_iff.1 hGM
  obtain ⟨hAV, _, hgLip⟩ := isParabolicLipschitzGraphFun_iff.1 hg
  obtain ⟨hAW, hg'O, hg'Lip⟩ := isParabolicLipschitzGraphFun_iff.1 hg'
  let B : Set (ParabolicSpace n) := proj V '' (parabolicGraph A g ∩ parabolicGraph A' g')
  have hBA : B ⊆ A := by
    rintro _ ⟨_, ⟨hp1, _⟩, rfl⟩
    obtain ⟨x, hxA, hxp⟩ := mem_parabolicGraph.1 hp1
    rwa [← hxp, ← graphMap_apply, (hg.proj_graphMap hxA).1]
  have hsub : parabolicGraph A g ∩ parabolicGraph A' g' ⊆ parabolicGraph B g := fun p hp ↦ by
    obtain ⟨x, hxA, hxp⟩ := mem_parabolicGraph.1 hp.1
    exact mem_parabolicGraph.2 ⟨x, ⟨p, hp, hxp ▸ (graphMap_apply g x ▸ (hg.proj_graphMap hxA).1)⟩,
      hxp⟩
  have hmeas_le : μH[(m : ℝ)] (parabolicGraph A g ∩ parabolicGraph A' g') ≤
      ENNReal.ofReal ((L ^ 2 + 1) ^ ((m : ℝ) / 2)) * μH[(m : ℝ)] B :=
    (measure_mono hsub).trans (hausdorffMeasure_parabolicGraph_le (Or.inl hV) hg hBA)
  suffices hB0 : μH[(m : ℝ)] B = 0 from le_antisymm (hmeas_le.trans (by rw [hB0, mul_zero])) zero_le
  let ι := horizEmbed hV
  let S : Set (EuclideanSpace ℝ (Fin m)) := ι ⁻¹' B
  have hB_eq : B = ι '' S := by
    ext x; refine ⟨fun hxB ↦ ?_, fun ⟨u, hu, h⟩ ↦ h ▸ hu⟩
    obtain ⟨u, rfl⟩ := (range_horizEmbed hV).symm ▸ hAV (hBA hxB)
    exact ⟨u, hxB, rfl⟩
  rw [hB_eq]
  by_contra hB_ne
  have hS_ne : (volume : Measure (EuclideanSpace ℝ (Fin m))) S ≠ 0 := fun hS0 ↦
    hB_ne (hausdorffMeasure_horizEmbed_image_null hV hS0)
  let φ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) := fun u ↦ (graphMap g (ι u)).x
  let ft : EuclideanSpace ℝ (Fin m) → ℝ := fun u ↦ (g (ι u)).t
  have hφ_lip : LipschitzOnWith (Real.toNNReal √(L ^ 2 + 1)) φ S := by
    refine LipschitzOnWith.of_dist_le' fun u hu v hv ↦ ?_
    rw [dist_eq_norm, ← sub_x, ← (isometry_horizEmbed hV).dist_eq u v]
    exact (norm_x_le_homNorm _).trans
      (dist_eq _ _ ▸ dist_graphMap_le (Or.inl hV) hg (hBA hu) (hBA hv))
  have hft_quad : ∀ u ∈ S, ∀ v ∈ S, |ft u - ft v| ≤ L ^ 2 * ‖u - v‖ ^ 2 := fun u hu v hv ↦ by
    have h2 : (g (ι u) - g (ι v)).homNorm ≤ L * ‖u - v‖ := by
      rw [← dist_eq, ← dist_eq_norm, ← (isometry_horizEmbed hV).dist_eq u v]
      exact hgLip _ (hBA hu) _ (hBA hv)
    exact (abs_t_le_homNorm_sq _).trans
      ((pow_le_pow_left₀ (homNorm_nonneg _) h2 2).trans_eq (by ring))
  have hae_dens : ∀ᵐ u₀ ∂(volume : Measure (EuclideanSpace ℝ (Fin m))), u₀ ∈ S →
      ∀ N : ℕ, ∀ {ι' : Type} {l : Filter ι'} (w : ι' → EuclideanSpace ℝ (Fin m)) (δ : ι' → ℝ),
        Tendsto δ l (𝓝[>] 0) →
        (∀ᶠ j in l, u₀ ∈ closedBall (w j) ((N + 1 : ℝ) * δ j)) →
        Tendsto (fun j ↦
          (volume : Measure (EuclideanSpace ℝ (Fin m))) (S ∩ closedBall (w j) (δ j)) /
            volume (closedBall (w j) (δ j))) l (𝓝 1) := by
    refine ae_imp_of_ae_restrict (ae_all_iff.2 fun N ↦ ?_)
    filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin m)))) S (N + 1 : ℝ)] with u₀ hu₀
    exact fun w δ hδ hw ↦ hu₀ w δ hδ hw
  have hae_all : ∀ᵐ u₀ ∂(volume : Measure (EuclideanSpace ℝ (Fin m))), u₀ ∈ S →
      DifferentiableWithinAt ℝ φ S u₀ ∧
      Tendsto (fun u ↦ |ft u - ft u₀| / ‖u - u₀‖ ^ 2) (𝓝[S \ {u₀}] u₀) (𝓝 0) ∧
      (∀ N : ℕ, ∀ {ι' : Type} {l : Filter ι'} (w : ι' → EuclideanSpace ℝ (Fin m)) (δ : ι' → ℝ),
        Tendsto δ l (𝓝[>] 0) → (∀ᶠ j in l, u₀ ∈ closedBall (w j) ((N + 1 : ℝ) * δ j)) →
        Tendsto (fun j ↦
          (volume : Measure (EuclideanSpace ℝ (Fin m))) (S ∩ closedBall (w j) (δ j)) /
            volume (closedBall (w j) (δ j))) l (𝓝 1)) := by
    filter_upwards [hφ_lip.ae_differentiableWithinAt_of_mem, ae_tendsto_quadratic_chain hft_quad,
      hae_dens] with u₀ hdiff hchain hdens hu₀S
    exact ⟨hdiff hu₀S, hchain hu₀S, hdens hu₀S⟩
  have hex : ∃ u₀ ∈ S, DifferentiableWithinAt ℝ φ S u₀ ∧
      Tendsto (fun u ↦ |ft u - ft u₀| / ‖u - u₀‖ ^ 2) (𝓝[S \ {u₀}] u₀) (𝓝 0) ∧
      (∀ N : ℕ, ∀ {ι' : Type} {l : Filter ι'} (w : ι' → EuclideanSpace ℝ (Fin m)) (δ : ι' → ℝ),
        Tendsto δ l (𝓝[>] 0) → (∀ᶠ j in l, u₀ ∈ closedBall (w j) ((N + 1 : ℝ) * δ j)) →
        Tendsto (fun j ↦
          (volume : Measure (EuclideanSpace ℝ (Fin m))) (S ∩ closedBall (w j) (δ j)) /
            volume (closedBall (w j) (δ j))) l (𝓝 1)) := by
    by_contra hno
    have hzero := ae_iff.1 hae_all
    refine hS_ne (measure_mono_null ?_ hzero)
    intro u hu huG
    exact hno ⟨u, hu, huG hu⟩
  obtain ⟨u₀, hu₀S, hdiff_u₀, hchain_u₀, hdens_u₀⟩ := hex
  let D : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n) := fderivWithin ℝ φ S u₀
  let T' : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] spatialSubmodule W :=
    (spatialSubmodule W).orthogonalProjectionOnto.toLinearMap.comp D.toLinearMap
  have hdimW : finrank ℝ (spatialSubmodule W) = m - 2 := by
    rw [← spatialSubmodule_inf_horizontalHyperplane W,
      finrank_spatialSubmodule_of_le_horizontal inf_le_right, hW.finrank_inf_horizontalHyperplane]
  have hker : LinearMap.ker T' ≠ ⊥ := by
    intro hbot
    have hdim := LinearMap.finrank_range_add_finrank_ker T'
    rw [hbot, finrank_bot, add_zero, finrank_euclideanSpace_fin] at hdim
    have hle : finrank ℝ (LinearMap.range T') ≤ finrank ℝ (spatialSubmodule W) :=
      Submodule.finrank_le _
    have hm2 : 2 ≤ m := hW.1
    omega
  obtain ⟨v₀, hv₀_ker, hv₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  let v : EuclideanSpace ℝ (Fin m) := ‖v₀‖⁻¹ • v₀
  have hv_norm : ‖v‖ = 1 := norm_smul_inv_norm hv₀_ne
  have hv_proj : spatialProj W (D v) = 0 := by
    have h1 : (spatialSubmodule W).orthogonalProjectionOnto (D v) = 0 :=
      (LinearMap.ker T').smul_mem ‖v₀‖⁻¹ hv₀_ker
    rw [spatialProj_apply, ← Submodule.coe_orthogonalProjectionOnto_apply, h1, Submodule.coe_zero]
  let C₂ : ℝ := (M ^ 2 + 1) * (2 + ‖D‖) ^ 2 + 4 * M ^ 2 + 1
  let ε : ℝ := min (1 / 4) (1 / (4 * C₂))
  have hC₂ : 0 < C₂ := by positivity
  have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.tendsto_nhdsWithin_nhds.1
    (hasFDerivWithinAt_iff_tendsto.1 hdiff_u₀.hasFDerivWithinAt) ε hε_pos
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.tendsto_nhdsWithin_nhds.1 hchain_u₀ ε hε_pos
  let N : ℕ := ⌈1 / ε⌉₊
  let w : ℝ → EuclideanSpace ℝ (Fin m) := fun r ↦ u₀ + r • v
  let δr : ℝ → ℝ := fun r ↦ ε * r
  have hδr_lim : Tendsto δr (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h0 : Tendsto (fun r : ℝ ↦ ε * r) (𝓝[>] 0) (𝓝 (ε * 0)) :=
        tendsto_const_nhds.mul (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
      simpa [δr] using h0
    · exact eventually_nhdsWithin_of_forall fun r (hr : 0 < r) ↦ mul_pos hε_pos hr
  have hu₀_ball : ∀ᶠ r in 𝓝[>] (0 : ℝ), u₀ ∈ closedBall (w r) ((N + 1 : ℝ) * δr r) := by
    filter_upwards [eventually_nhdsWithin_of_forall fun r (hr : 0 < r) ↦ hr] with r hr
    rw [mem_closedBall, dist_eq_norm, show u₀ - w r = -(r • v) by dsimp [w]; abel,
      norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr.le, hv_norm, mul_one]
    have hN_ge : 1 / ε ≤ (N + 1 : ℝ) := (Nat.le_ceil (1 / ε)).trans (by linarith)
    have hmul := mul_le_mul_of_nonneg_right hN_ge (mul_pos hε_pos hr).le
    have heq : (1 / ε) * (ε * r) = r := by field_simp [hε_pos.ne']
    linarith
  obtain ⟨δ₃, hδ₃_pos, hδ₃⟩ := Metric.mem_nhdsWithin_iff.1
    ((hdens_u₀ N w δr hδr_lim hu₀_ball).eventually (Ioi_mem_nhds (zero_lt_one' ℝ≥0∞)))
  let r : ℝ := min (δ₁ / 3) (min (δ₂ / 3) (δ₃ / 2))
  have hr_pos : 0 < r := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hr_lt_δ₃ : r < δ₃ :=
    (min_le_right (δ₁ / 3) _).trans_lt ((min_le_right (δ₂ / 3) _).trans_lt (half_lt_self hδ₃_pos))
  have hr_dens : (0 : ℝ≥0∞) <
      volume (S ∩ closedBall (w r) (δr r)) / volume (closedBall (w r) (δr r)) :=
    hδ₃ ⟨by rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr_pos]; exact hr_lt_δ₃, hr_pos⟩
  have hne_ball : (S ∩ closedBall (w r) (δr r)).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty.1 hemp, measure_empty, ENNReal.zero_div] at hr_dens
    exact lt_irrefl (0 : ℝ≥0∞) hr_dens
  obtain ⟨u, huS, hu_ball⟩ := hne_ball
  have hu_diff_ball : ‖u - u₀ - r • v‖ ≤ ε * r := by
    simpa [w, δr, dist_eq_norm, sub_sub] using mem_closedBall.1 hu_ball
  have hε_quarter : ε ≤ 1 / 4 := min_le_left _ _
  have hu_norm_lower : (3 / 4 : ℝ) * r ≤ ‖u - u₀‖ := by
    have htri := norm_sub_le (u - u₀) (u - u₀ - r • v)
    rw [sub_sub_cancel, norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos, hv_norm, mul_one] at htri
    have hεr : ε * r ≤ (1 / 4) * r := mul_le_mul_of_nonneg_right hε_quarter hr_pos.le
    linarith
  have hu_norm_upper : ‖u - u₀‖ ≤ 2 * r := by
    have htri := norm_add_le (u - u₀ - r • v) (r • v)
    rw [sub_add_cancel, norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos, hv_norm, mul_one] at htri
    nlinarith
  have hu_ne : u ≠ u₀ := fun heq ↦ by
    have : ‖u - u₀‖ = 0 := by rw [heq, sub_self, norm_zero]
    linarith
  have hD_err : ‖φ u - φ u₀ - D (u - u₀)‖ ≤ 2 * ε * r := by
    have hlt_δ₁ : dist u u₀ < δ₁ := by
      rw [dist_eq_norm]
      exact hu_norm_upper.trans_lt (by linarith [min_le_left (δ₁ / 3) (min (δ₂ / 3) (δ₃ / 2))])
    have h := hδ₁ huS hlt_δ₁
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (inv_nonneg.2 (norm_nonneg _))
      (norm_nonneg _))] at h
    have hu_pos : 0 < ‖u - u₀‖ := norm_sub_pos_iff.2 hu_ne
    have h1 := mul_le_mul_of_nonneg_left h.le hu_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ hu_pos.ne', one_mul] at h1
    exact h1.trans (by nlinarith [hε_pos])
  have hft_err : |ft u - ft u₀| ≤ 4 * ε * r ^ 2 := by
    have hlt_δ₂ : dist u u₀ < δ₂ := by
      rw [dist_eq_norm]
      exact hu_norm_upper.trans_lt
        (by linarith [(min_le_right (δ₁ / 3) _).trans (min_le_left (δ₂ / 3) (δ₃ / 2))])
    have h := hδ₂ ⟨huS, hu_ne⟩ hlt_δ₂
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (abs_nonneg _) (sq_nonneg _))] at h
    have h1 := (div_le_iff₀ (sq_pos_of_pos (norm_sub_pos_iff.2 hu_ne))).1 h.le
    exact h1.trans (by nlinarith [pow_le_pow_left₀ (norm_nonneg _) hu_norm_upper 2, hε_pos])
  have hW_proj_bound : ‖spatialProj W (φ u - φ u₀)‖ ≤ (2 + ‖D‖) * ε * r := by
    have hD_proj : spatialProj W (D (u - u₀)) = spatialProj W (D (u - u₀ - r • v)) := by
      conv_lhs => rw [show u - u₀ = (u - u₀ - r • v) + r • v by abel]
      rw [map_add, map_add, map_smul, map_smul, hv_proj, smul_zero, add_zero]
    have htri := norm_add_le (spatialProj W (φ u - φ u₀ - D (u - u₀))) (spatialProj W (D (u - u₀)))
    rw [← map_add, sub_add_cancel, hD_proj] at htri
    have h1 : ‖spatialProj W (φ u - φ u₀ - D (u - u₀))‖ ≤ 2 * ε * r := by
      rw [spatialProj_def]; exact (norm_starProjection_apply_le (spatialSubmodule W) _).trans hD_err
    have h2 : ‖spatialProj W (D (u - u₀ - r • v))‖ ≤ ‖D‖ * (ε * r) := by
      rw [spatialProj_def]
      exact (norm_starProjection_apply_le (spatialSubmodule W) _).trans
        ((D.le_opNorm _).trans (mul_le_mul_of_nonneg_left hu_diff_ball (norm_nonneg D)))
    have halg : 2 * ε * r + ‖D‖ * (ε * r) = (2 + ‖D‖) * ε * r := by ring
    linarith
  have hφ_lower : (9 / 16 : ℝ) * r ^ 2 ≤ ‖φ u - φ u₀‖ ^ 2 := by
    have hdiff_V : proj V (graphMap g (ι u) - graphMap g (ι u₀)) = ι (u - u₀) := by
      rw [map_sub, (hg.proj_graphMap (hBA huS)).1, (hg.proj_graphMap (hBA hu₀S)).1, map_sub]
    have hsp_eq : spatialProj V (φ u - φ u₀) = (ι (u - u₀)).x := by
      have hp := congrArg ParabolicSpace.x hdiff_V
      rwa [proj_apply_of_le_horizontal hV.2.2.1] at hp
    have hnorm_u : ‖u - u₀‖ = ‖(ι (u - u₀)).x‖ := by
      have h1 := homNorm_horizEmbed hV (u - u₀)
      rw [homNorm_def, horizEmbed_t, abs_zero, add_zero, Real.sqrt_sq (norm_nonneg _)] at h1
      exact h1.symm
    have hle : (3 / 4 : ℝ) * r ≤ ‖φ u - φ u₀‖ := by
      refine hu_norm_lower.trans ?_
      rw [hnorm_u, ← hsp_eq, spatialProj_def]
      exact norm_starProjection_apply_le (spatialSubmodule V) _
    nlinarith [pow_le_pow_left₀ (by positivity) hle 2]
  have hφ_upper : ‖φ u - φ u₀‖ ^ 2 ≤
      (M ^ 2 + 1) * ‖spatialProj W (φ u - φ u₀)‖ ^ 2 + M ^ 2 * |ft u - ft u₀| := by
    have hmem : ∀ z ∈ S, graphMap g (ι z) ∈ parabolicGraph A' g' := fun z hz ↦ by
      obtain ⟨p, ⟨hpG, hpG'⟩, hpx⟩ := hz
      obtain ⟨x, hxA, hxp⟩ := mem_parabolicGraph.1 hpG
      have hxp' : graphMap g x = p := (graphMap_apply g x).trans hxp
      have h1 : graphMap g (ι z) = p := by
        rw [← hpx, ← hxp', (hg.proj_graphMap hxA).1, hxp']
      exact h1.symm ▸ hpG'
    obtain ⟨y, hyA', hy_eq⟩ := mem_parabolicGraph.1 (hmem u huS)
    obtain ⟨y₀, hy₀A', hy₀_eq⟩ := mem_parabolicGraph.1 (hmem u₀ hu₀S)
    have hpy : proj W (graphMap g (ι u) - graphMap g (ι u₀)) = y - y₀ := by
      have hy_eq' : graphMap g' y = graphMap g (ι u) := (graphMap_apply g' y).trans hy_eq
      have hy₀_eq' : graphMap g' y₀ = graphMap g (ι u₀) := (graphMap_apply g' y₀).trans hy₀_eq
      rw [map_sub, ← hy_eq', ← hy₀_eq',
        (hg'.proj_graphMap hyA').1, (hg'.proj_graphMap hy₀A').1]
    have hpy_x : (y - y₀).x = spatialProj W (φ u - φ u₀) := by
      have hp := congrArg ParabolicSpace.x hpy
      rw [proj_apply_of_verticalAxis_le hW.2.2.1] at hp
      exact hp.symm
    have hpy_t : (y - y₀).t = ft u - ft u₀ := by
      have hp := congrArg ParabolicSpace.t hpy
      rw [proj_apply_of_verticalAxis_le hW.2.2.1] at hp
      simpa [ft, ι, graphMap_apply, horizEmbed_t] using hp.symm
    have hW_oh : orthCompl W ≤ horizontalHyperplane n :=
      (orthCompl_verticalAxis (n := n)) ▸ orthCompl_anti hW.2.2.1
    have hgx_orth := mem_spatialSubmodule_orthCompl_of_mem hW_oh
      ((orthCompl W).sub_mem (hg'O y hyA') (hg'O y₀ hy₀A'))
    have hyx_sub := mem_spatialSubmodule_of_mem_of_verticalAxis_le hW.2.2.1
      (W.sub_mem (hAW hyA') (hAW hy₀A'))
    have hsplit_p : graphMap g (ι u) - graphMap g (ι u₀) = (y - y₀) + (g' y - g' y₀) := by
      rw [← hy_eq, ← hy₀_eq]; abel
    have hsplit_x : φ u - φ u₀ = (y - y₀).x + (g' y - g' y₀).x := by
      simpa [φ] using congrArg ParabolicSpace.x hsplit_p
    have hpyth :
        ‖φ u - φ u₀‖ ^ 2 = ‖spatialProj W (φ u - φ u₀)‖ ^ 2 + ‖(g' y - g' y₀).x‖ ^ 2 := by
      conv_lhs => rw [hsplit_x, norm_sq_add_spatial_of_orthCompl hyx_sub hgx_orth, hpy_x]
    have hglip :
        ‖(g' y - g' y₀).x‖ ^ 2 ≤
          M ^ 2 * (‖spatialProj W (φ u - φ u₀)‖ ^ 2 + |ft u - ft u₀|) := by
      have h1 := (norm_x_le_homNorm (g' y - g' y₀)).trans
        (dist_eq (g' y) (g' y₀) ▸ hg'Lip y hyA' y₀ hy₀A')
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      rwa [mul_pow, dist_eq, homNorm_sq, hpy_x, hpy_t] at h2
    linarith
  have hcomb :
      (9 / 16 : ℝ) * r ^ 2 ≤
        ((M ^ 2 + 1) * (2 + ‖D‖) ^ 2 * ε ^ 2 + 4 * M ^ 2 * ε) * r ^ 2 := by
    have hsq_W : ‖spatialProj W (φ u - φ u₀)‖ ^ 2 ≤ ((2 + ‖D‖) * ε * r) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hW_proj_bound 2
    calc (9 / 16 : ℝ) * r ^ 2 ≤ ‖φ u - φ u₀‖ ^ 2 := hφ_lower
      _ ≤ (M ^ 2 + 1) * ‖spatialProj W (φ u - φ u₀)‖ ^ 2 + M ^ 2 * |ft u - ft u₀| := hφ_upper
      _ ≤ (M ^ 2 + 1) * ((2 + ‖D‖) * ε * r) ^ 2 + M ^ 2 * (4 * ε * r ^ 2) := by gcongr
      _ = ((M ^ 2 + 1) * (2 + ‖D‖) ^ 2 * ε ^ 2 + 4 * M ^ 2 * ε) * r ^ 2 := by ring
  have hε_sq : ε ^ 2 ≤ ε := by nlinarith [hε_quarter, hε_pos]
  have hrhs_lt : (M ^ 2 + 1) * (2 + ‖D‖) ^ 2 * ε ^ 2 + 4 * M ^ 2 * ε ≤ 1 / 4 := by
    have hterm1 : (M ^ 2 + 1) * (2 + ‖D‖) ^ 2 * ε ^ 2 ≤ (M ^ 2 + 1) * (2 + ‖D‖) ^ 2 * ε :=
      mul_le_mul_of_nonneg_left hε_sq (by positivity)
    have h1 : (M ^ 2 + 1) * (2 + ‖D‖) ^ 2 * ε ^ 2 + 4 * M ^ 2 * ε ≤ C₂ * ε := by
      dsimp [C₂]; linarith
    have h2 : C₂ * ε ≤ C₂ * (1 / (4 * C₂)) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) hC₂.le
    have h3 : C₂ * (1 / (4 * C₂)) = 1 / 4 := by field_simp [hC₂.ne']
    linarith
  have h916 := hcomb.trans (mul_le_mul_of_nonneg_right hrhs_lt (sq_nonneg r))
  nlinarith [sq_pos_of_pos hr_pos]

/-- **Corollary 3.4 (`\label{HVlm}`, rectifiable sets)**: any horizontally LG $m$-rectifiable set
and any vertically LG $m$-rectifiable set intersect in an $\mathcal{H}^m$-null set. -/
theorem hausdorffMeasure_inter_eq_zero_of_horizontally_vertically_lgRectifiable
    {E₁ E₂ : Set (ParabolicSpace n)} (hE₁ : IsHorizontallyLGRectifiable n m E₁)
    (hE₂ : IsVerticallyLGRectifiable n m E₂) : μH[(m : ℝ)] (E₁ ∩ E₂) = 0 := by
  obtain ⟨S₁, hS₁_cnt, hS₁_graph, hS₁_cov⟩ := isHorizontallyLGRectifiable_iff.1 hE₁ 1 zero_lt_one
  obtain ⟨S₂, hS₂_cnt, hS₂_graph, hS₂_cov⟩ := isVerticallyLGRectifiable_iff.1 hE₂ 1 zero_lt_one
  have hsub : E₁ ∩ E₂ ⊆ (E₁ \ ⋃₀ S₁) ∪ ((E₂ \ ⋃₀ S₂) ∪ ⋃ G₁ ∈ S₁, ⋃ G₂ ∈ S₂, G₁ ∩ G₂) := by
    rintro p ⟨hp₁, hp₂⟩
    by_cases h1 : p ∈ ⋃₀ S₁
    · by_cases h2 : p ∈ ⋃₀ S₂
      · obtain ⟨G₁, hG₁, hpG₁⟩ := mem_sUnion.1 h1
        obtain ⟨G₂, hG₂, hpG₂⟩ := mem_sUnion.1 h2
        exact Or.inr (Or.inr (mem_biUnion hG₁ (mem_biUnion hG₂ ⟨hpG₁, hpG₂⟩)))
      · exact Or.inr (Or.inl ⟨hp₂, h2⟩)
    · exact Or.inl ⟨hp₁, h1⟩
  refine measure_mono_null hsub (measure_union_null hS₁_cov (measure_union_null hS₂_cov ?_))
  refine (measure_biUnion_null_iff hS₁_cnt).2 fun G₁ hG₁ ↦
    (measure_biUnion_null_iff hS₂_cnt).2 fun G₂ hG₂ ↦ ?_
  exact hausdorffMeasure_inter_eq_zero_of_horizontal_vertical
    (isHorizontalLipschitzGraph_iff.2 ⟨1, hS₁_graph G₁ hG₁⟩)
    (isVerticalLipschitzGraph_iff.2 ⟨1, hS₂_graph G₂ hG₂⟩)

end HorizontalVerticalIntersections

end ParabolicSpace

end Papers.arxiv_2103_16401
