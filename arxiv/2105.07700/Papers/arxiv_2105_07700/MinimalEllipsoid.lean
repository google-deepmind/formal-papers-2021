module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhail Nevskii, "On Properties of a
   Regular Simplex Inscribed into a Ball", arXiv:2105.07700v1, https://arxiv.org/abs/2105.07700v1,
   DOI: https://doi.org/10.18255/1818-1015-2021-2-186-197. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_07700.MaxPoints
public import TauCeti.MeasureTheory.Measure.Lebesgue.EqHaar

import Mathlib.Analysis.MeanInequalities
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.Geometry.Euclidean.Volume.MeasureSimplex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard

/-!
# Minimal Ellipsoid of a Simplex

Section 3 (part 1) of Mikhail Nevskii, *On Properties of a Regular Simplex Inscribed into a Ball*
(`arXiv:2105.07700`): the unique minimal-volume ellipsoid $E$ circumscribed around a nondegenerate
$n$-simplex $S$, its center coinciding with the centroid of $S$, the regularity equivalence
($E = B(x^{(0)}; R) \iff S$ is regular inscribed), and its volume-minimality and uniqueness
(John–Löwner characterization).

## Main declarations

* `IsEllipsoid`: predicate that a subset $E \subset \mathbb{R}^n$ is the image of $B_n$ under an
  invertible affine transformation.
* `minimalEllipsoidAff`, `minimalEllipsoid`: the canonical affine map and minimal-volume ellipsoid
  circumscribed around an $n$-simplex $S$.
* `minimalEllipsoid_center_eq_centroid`: the center of $E$ equals the centroid of $S$.
* `minimalEllipsoid_eq_closedBall_of_isRegularInscribedSimplex` and
  `isRegularInscribedSimplex_of_minimalEllipsoid_eq_closedBall`: $E = B(x^{(0)}; R) \iff S$ is
  regular inscribed in $B(x^{(0)}; R)$.
* `minimalEllipsoid_volume_le_and_unique`: John–Löwner volume minimality and uniqueness of
  `minimalEllipsoid`.

## Source correspondence

* Section 3: minimal ellipsoid of a simplex, its center, regularity characterization, and
  volume-minimality / uniqueness.

-/

public section

noncomputable section

open Finset MeasureTheory Module Metric
open scoped ENNReal InnerProductSpace Matrix Nat

namespace Papers.arxiv_2105_07700

-- ## Ellipsoids and the minimal ellipsoid of a simplex

/-- A subset $E \subseteq \mathbb{R}^n$ is a nondegenerate *ellipsoid* if it is the image of the
closed unit Euclidean ball $B_n$ under an invertible affine transformation. -/
@[expose] def IsEllipsoid {n : ℕ} (E : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ F : EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin n),
    F '' unitBall n = E

/-- The closed Euclidean ball $B(x^{(0)}; R)$ with $R > 0$ is an ellipsoid. -/
theorem isEllipsoid_closedBall {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R) :
    IsEllipsoid (Metric.closedBall x₀ R) := by
  let scale : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := fun x ↦ R • x
      invFun := fun y ↦ R⁻¹ • y
      map_add' := fun x y ↦ smul_add R x y
      map_smul' := fun c x ↦ smul_comm R c x
      left_inv := fun x ↦ by
        dsimp only
        rw [smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
      right_inv := fun y ↦ by
        dsimp only
        rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul] }
  let F : EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin n) :=
    scale.toAffineEquiv.trans (AffineEquiv.vaddConst ℝ x₀)
  refine ⟨F, ?_⟩
  ext y
  simp only [Set.mem_image, unitBall_def, Metric.mem_closedBall, dist_eq_norm, sub_zero]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hFx : F x - x₀ = R • x := by
      simp [F, scale, AffineEquiv.trans_apply, AffineEquiv.vaddConst_apply]
    rw [hFx, norm_smul, Real.norm_eq_abs, abs_of_pos hR]
    exact mul_le_of_le_one_right hR.le hx
  · intro hy
    refine ⟨R⁻¹ • (y - x₀), ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
      calc R⁻¹ * ‖y - x₀‖ ≤ R⁻¹ * R := mul_le_mul_of_nonneg_left hy (inv_nonneg.mpr hR.le)
        _ = 1 := inv_mul_cancel₀ hR.ne'
    · simp only [F, scale, AffineEquiv.trans_apply, AffineEquiv.vaddConst_apply,
        LinearEquiv.coe_toAffineEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
      rw [vadd_eq_add, smul_smul, mul_inv_cancel₀ hR.ne', one_smul, sub_add_cancel]

/-- The canonical affine equivalence mapping `unitBallRegSimplex n hn` onto a given nondegenerate
$n$-simplex $S$ ($n \ge 1$). -/
@[expose] def minimalEllipsoidAff {n : ℕ} (hn : 1 ≤ n)
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n) :
    EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin n) :=
  (existsUnique_affineEquiv_simplex (unitBallRegSimplex n hn) s).1.choose

theorem minimalEllipsoidAff_apply_vertex {n : ℕ} (hn : 1 ≤ n)
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n) (j : Fin (n + 1)) :
    minimalEllipsoidAff hn s ((unitBallRegSimplex n hn).points j) = s.points j :=
  (existsUnique_affineEquiv_simplex (unitBallRegSimplex n hn) s).1.choose_spec.1 j

theorem minimalEllipsoidAff_unique {n : ℕ} (hn : 1 ≤ n)
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    {F : EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin n)}
    (hF : ∀ j : Fin (n + 1), F ((unitBallRegSimplex n hn).points j) = s.points j) :
    F = minimalEllipsoidAff hn s :=
  (existsUnique_affineEquiv_simplex (unitBallRegSimplex n hn) s).1.choose_spec.2 F hF

/-- The *minimal ellipsoid* $E$ of a nondegenerate $n$-simplex $S$ ($n \ge 1$): the unique
minimum-volume ellipsoid circumscribed around $S$, obtained as the image of $B_n$ under the unique
affine transformation sending the inscribed regular simplex to $S$. -/
@[expose] def minimalEllipsoid {n : ℕ} (hn : 1 ≤ n)
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  (minimalEllipsoidAff hn s) '' unitBall n

/-- Definitional unfolding of `minimalEllipsoid`. -/
theorem minimalEllipsoid_def {n : ℕ} (hn : 1 ≤ n)
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n) :
    minimalEllipsoid hn s = (minimalEllipsoidAff hn s) '' unitBall n :=
  rfl

theorem minimalEllipsoid_isEllipsoid {n : ℕ} (hn : 1 ≤ n)
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n) :
    IsEllipsoid (minimalEllipsoid hn s) :=
  ⟨minimalEllipsoidAff hn s, rfl⟩

theorem minimalEllipsoid_isCompact {n : ℕ} (hn : 1 ≤ n)
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n) :
    IsCompact (minimalEllipsoid hn s) :=
  (isCompact_closedBall 0 1).image (minimalEllipsoidAff hn s).continuous_of_finiteDimensional

/-- Every vertex of $S$ lies on the boundary $\partial E$ of the minimal ellipsoid $E$, and the
closed simplex $S$ is contained in $E$. -/
theorem simplex_closedInterior_subset_minimalEllipsoid {n : ℕ} (hn : 1 ≤ n)
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n) :
    s.closedInterior ⊆ minimalEllipsoid hn s := by
  have hreg₀ := isRegularInscribedSimplex_unitBallRegSimplex hn
  rintro x ⟨w, hw1, hw01, rfl⟩
  let y : EuclideanSpace ℝ (Fin n) :=
    Finset.univ.affineCombination ℝ (unitBallRegSimplex n hn).points w
  have hy_ball : y ∈ unitBall n :=
    hreg₀.closedInterior_subset_closedBall ⟨w, hw1, hw01, rfl⟩
  refine ⟨y, hy_ball, ?_⟩
  change (minimalEllipsoidAff hn s).toAffineMap y = _
  rw [Finset.univ.map_affineCombination _ _ hw1 (minimalEllipsoidAff hn s).toAffineMap,
    Finset.affineCombination_eq_linear_combination _ _ _ hw1,
    Finset.affineCombination_eq_linear_combination _ _ _ hw1]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [minimalEllipsoidAff_apply_vertex]

theorem vertex_mem_frontier_minimalEllipsoid {n : ℕ} (hn : 1 ≤ n)
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n) (j : Fin (n + 1)) :
    s.points j ∈ frontier (minimalEllipsoid hn s) := by
  let F := minimalEllipsoidAff hn s
  have hreg₀ := isRegularInscribedSimplex_unitBallRegSimplex hn
  obtain ⟨_, hnorm₀, _, _⟩ := isRegularInscribedSimplex_iff.mp hreg₀
  have hv_front : (unitBallRegSimplex n hn).points j ∈ frontier (unitBall n) := by
    rw [unitBall_def, frontier_closedBall (0 : EuclideanSpace ℝ (Fin n)) one_ne_zero,
      Metric.mem_sphere, dist_zero_right]
    simpa using hnorm₀ j
  have himg : F '' frontier (unitBall n) = frontier (minimalEllipsoid hn s) :=
    F.toContinuousAffineEquiv.toHomeomorph.image_frontier _
  rw [← himg, ← minimalEllipsoidAff_apply_vertex hn s j]
  exact ⟨(unitBallRegSimplex n hn).points j, hv_front, rfl⟩

/-- The center of the minimal ellipsoid of $S$ coincides with the centroid of $S$. -/
theorem minimalEllipsoid_center_eq_centroid {n : ℕ} (hn : 1 ≤ n)
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n) :
    minimalEllipsoidAff hn s 0 = s.centroid := by
  have hreg₀ := isRegularInscribedSimplex_unitBallRegSimplex hn
  have hc₀ := hreg₀.centroid_eq
  rw [← hc₀, Affine.Simplex.centroid_eq_affineCombination,
    Affine.Simplex.centroid_eq_affineCombination]
  have hw : ∑ _j : Fin (n + 1), (Finset.univ.centroidWeights ℝ) _j = 1 :=
    Finset.sum_centroidWeights_eq_one_of_nonempty ℝ _ Finset.univ_nonempty
  change (minimalEllipsoidAff hn s).toAffineMap
      (Finset.univ.affineCombination ℝ (unitBallRegSimplex n hn).points _) = _
  rw [Finset.univ.map_affineCombination _ _ hw (minimalEllipsoidAff hn s).toAffineMap,
    Finset.affineCombination_eq_linear_combination _ _ _ hw,
    Finset.affineCombination_eq_linear_combination _ _ _ hw]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [minimalEllipsoidAff_apply_vertex]

/-- Invertible affine transformations preserve minimal ellipsoids: $E(F(S)) = F(E(S))$. -/
theorem minimalEllipsoid_map {n : ℕ} (hn : 1 ≤ n)
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    (G : EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin n)) :
    minimalEllipsoid hn (s.map G.toAffineMap G.injective) = G '' minimalEllipsoid hn s := by
  have haff : (minimalEllipsoidAff hn s).trans G =
      minimalEllipsoidAff hn (s.map G.toAffineMap G.injective) := by
    refine minimalEllipsoidAff_unique hn (s.map G.toAffineMap G.injective) fun j ↦ ?_
    change G (minimalEllipsoidAff hn s ((unitBallRegSimplex n hn).points j)) = G (s.points j)
    rw [minimalEllipsoidAff_apply_vertex]
  rw [minimalEllipsoid, ← haff]
  ext z
  simp [minimalEllipsoid, AffineEquiv.trans_apply]

/-- If $S$ is a regular simplex inscribed in $B(x^{(0)}; R)$, then its minimal ellipsoid is
$B(x^{(0)}; R)$. -/
theorem minimalEllipsoid_eq_closedBall_of_isRegularInscribedSimplex {n : ℕ} (hn : 1 ≤ n)
    {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n}
    {x₀ : EuclideanSpace ℝ (Fin n)} {R : ℝ}
    (hs : IsRegularInscribedSimplex s x₀ R) :
    minimalEllipsoid hn s = Metric.closedBall x₀ R := by
  have hreg₀ := isRegularInscribedSimplex_unitBallRegSimplex hn
  obtain ⟨F, hF_pts, hF_ball⟩ := exists_affineEquiv_of_isRegularInscribedSimplex hn hreg₀ hs
  have haff : F = minimalEllipsoidAff hn s := minimalEllipsoidAff_unique hn s hF_pts
  rw [minimalEllipsoid, ← haff]
  exact hF_ball

/-- Conversely, if the minimal ellipsoid of $S$ is a Euclidean ball $B(x^{(0)}; R)$ with $R > 0$,
then $S$ is a regular simplex inscribed in $B(x^{(0)}; R)$. -/
theorem isRegularInscribedSimplex_of_minimalEllipsoid_eq_closedBall {n : ℕ} (hn : 1 ≤ n)
    {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n}
    {x₀ : EuclideanSpace ℝ (Fin n)} {R : ℝ} (hR : 0 < R)
    (hE : minimalEllipsoid hn s = Metric.closedBall x₀ R) :
    IsRegularInscribedSimplex s x₀ R := by
  let F := minimalEllipsoidAff hn s
  have hreg₀ := isRegularInscribedSimplex_unitBallRegSimplex hn
  obtain ⟨_, hnorm₀, w₀, hw₀_pos, hw₀_eq⟩ := isRegularInscribedSimplex_iff.mp hreg₀
  -- Map `unitBall n` onto `unitBall n` via scaling and translation from `F`
  let invScale : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    LinearEquiv.ofBijective (R⁻¹ • LinearMap.id)
      ⟨fun x y h ↦ smul_right_injective _ (inv_ne_zero hR.ne') h,
       fun y ↦ ⟨R • y, by
         change R⁻¹ • (R • y) = y
         rw [smul_smul, inv_mul_cancel₀ hR.ne', one_smul]⟩⟩
  let L : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    invScale.trans F.linear
  have hL_ball : ∀ u : EuclideanSpace ℝ (Fin n), ‖u‖ ≤ 1 → ‖L u‖ ≤ 1 := by
    intro u hu
    have hFu : F u ∈ Metric.closedBall x₀ R := by
      rw [← hE]
      exact ⟨u, by simpa [unitBall_def, dist_zero_right] using hu, rfl⟩
    have hFu_norm : ‖F u - x₀‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hFu
    have hneg : F (-u) ∈ Metric.closedBall x₀ R := by
      rw [← hE]
      exact ⟨-u, by simpa [unitBall_def, dist_zero_right] using hu, rfl⟩
    have hFnegu_norm : ‖F (-u) - x₀‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hneg
    have hlin_eq : F.linear u = ((1 / 2 : ℝ) • ((F u - x₀) - (F (-u) - x₀))) := by
      have h1 := F.map_vadd 0 u
      have h2 := F.map_vadd 0 (-u)
      simp only [vadd_eq_add, add_zero, map_neg] at h1 h2
      rw [h1, h2]
      module
    have hlin_norm : ‖F.linear u‖ ≤ R := by
      rw [hlin_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      calc (1 / 2 : ℝ) * ‖(F u - x₀) - (F (-u) - x₀)‖
          ≤ (1 / 2 : ℝ) * (‖F u - x₀‖ + ‖F (-u) - x₀‖) := by gcongr; exact norm_sub_le _ _
        _ ≤ (1 / 2 : ℝ) * (R + R) := by gcongr
        _ = R := by ring
    change ‖F.linear (R⁻¹ • u)‖ ≤ 1
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
    calc R⁻¹ * ‖F.linear u‖ ≤ R⁻¹ * R := mul_le_mul_of_nonneg_left hlin_norm (inv_nonneg.mpr hR.le)
      _ = 1 := inv_mul_cancel₀ hR.ne'
  have hL_ball_inv : ∀ y : EuclideanSpace ℝ (Fin n), ‖y‖ ≤ 1 → ‖L.symm y‖ ≤ 1 := by
    intro y hy
    let v : EuclideanSpace ℝ (Fin n) := x₀ + R • y
    have hv : v ∈ Metric.closedBall x₀ R := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      simp [v, norm_smul, abs_of_pos hR, mul_le_of_le_one_right hR.le hy]
    rw [← hE] at hv
    obtain ⟨u, hu, hFu⟩ := hv
    have hv_neg : x₀ - R • y ∈ Metric.closedBall x₀ R := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      simp [norm_smul, abs_of_pos hR, mul_le_of_le_one_right hR.le hy]
    rw [← hE] at hv_neg
    obtain ⟨u', hu', hFu'⟩ := hv_neg
    have hdiff : F.linear (u - u') = (2 * R) • y := by
      have h1 := F.map_vadd u' (u - u')
      rw [vadd_eq_add, sub_add_cancel, hFu, hFu'] at h1
      have h2 : F.linear (u - u') = v - (x₀ - R • y) := eq_sub_of_add_eq h1.symm
      rw [h2]
      dsimp only [v]
      module
    have hL_eq : L ((1 / 2 : ℝ) • (u - u')) = y := by
      change F.linear (R⁻¹ • ((1 / 2 : ℝ) • (u - u'))) = y
      rw [smul_comm, map_smul, map_smul, hdiff, smul_smul, smul_smul]
      have : (1 / 2 : ℝ) * R⁻¹ * (2 * R) = 1 := by field_simp [hR.ne']
      rw [this, one_smul]
    have hsymm : L.symm y = (1 / 2 : ℝ) • (u - u') := L.symm_apply_eq.mpr hL_eq.symm
    have hu_norm : ‖u‖ ≤ 1 := by simpa [unitBall_def, dist_zero_right] using hu
    have hu'_norm : ‖u'‖ ≤ 1 := by simpa [unitBall_def, dist_zero_right] using hu'
    rw [hsymm, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    calc (1 / 2 : ℝ) * ‖u - u'‖ ≤ (1 / 2 : ℝ) * (‖u‖ + ‖u'‖) := by gcongr; exact norm_sub_le _ _
      _ ≤ (1 / 2 : ℝ) * (1 + 1) := by gcongr
      _ = 1 := by ring
  have hL_norm : ∀ u : EuclideanSpace ℝ (Fin n), ‖L u‖ = ‖u‖ := by
    intro u
    by_cases hu0 : u = 0
    · simp [hu0]
    · have hupos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
      have hle1 : ‖L ((1 / ‖u‖) • u)‖ ≤ 1 := hL_ball _ (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hupos),
          one_div_mul_cancel hupos.ne'])
      rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hupos),
        one_div, inv_mul_le_iff₀ hupos, mul_one] at hle1
      have hLu_pos : 0 < ‖L u‖ := norm_pos_iff.mpr (by simp [hu0])
      have hle2 : ‖L.symm ((1 / ‖L u‖) • L u)‖ ≤ 1 := hL_ball_inv _ (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hLu_pos),
          one_div_mul_cancel hLu_pos.ne'])
      rw [map_smul, LinearEquiv.symm_apply_apply, norm_smul, Real.norm_eq_abs,
        abs_of_pos (one_div_pos.mpr hLu_pos), one_div, inv_mul_le_iff₀ hLu_pos, mul_one] at hle2
      exact le_antisymm hle1 hle2
  have hF_norm (u : EuclideanSpace ℝ (Fin n)) : ‖F.linear u‖ = R * ‖u‖ := by
    have h1 := hL_norm (R • u)
    have hL_Ru : L (R • u) = F.linear u := by
      change F.linear (R⁻¹ • (R • u)) = F.linear u
      rw [smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
    rw [hL_Ru, norm_smul, Real.norm_eq_abs, abs_of_pos hR] at h1
    exact h1
  -- Apply `‖F u - x₀‖ ≤ R` to `u` with `F.linear u = (R / ‖F 0 - x₀‖) • (F 0 - x₀)`
  -- to deduce `F 0 = x₀`
  have hF0 : F 0 = x₀ := by
    by_contra hne
    have hd_pos : 0 < ‖F 0 - x₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    obtain ⟨u, hu_eq⟩ := F.linear.surjective ((R / ‖F 0 - x₀‖) • (F 0 - x₀))
    have hu_norm : ‖u‖ = 1 := by
      have h1 : R * ‖u‖ = R := by
        rw [← hF_norm, hu_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
          div_mul_cancel₀ _ hd_pos.ne']
      exact mul_left_cancel₀ hR.ne' (h1.trans (mul_one R).symm)
    have hFu_mem : F u ∈ Metric.closedBall x₀ R := by
      rw [← hE]; exact ⟨u, by simpa [unitBall_def, dist_zero_right] using hu_norm.le, rfl⟩
    have hFu_eq : F u - x₀ = (1 + R / ‖F 0 - x₀‖) • (F 0 - x₀) := by
      have h1 := F.map_vadd 0 u
      simp only [vadd_eq_add, add_zero] at h1
      rw [h1, hu_eq]
      module
    have hFu_norm : ‖F u - x₀‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hFu_mem
    rw [hFu_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), add_mul, one_mul,
      div_mul_cancel₀ _ hd_pos.ne'] at hFu_norm
    linarith
  rw [isRegularInscribedSimplex_iff]
  refine ⟨hR, fun j ↦ ?_, R * w₀, mul_pos hR hw₀_pos, fun i j hij ↦ ?_⟩
  · rw [← minimalEllipsoidAff_apply_vertex hn s j, ← hF0]
    change ‖F ((unitBallRegSimplex n hn).points j) - F 0‖ = R
    have hsub : F ((unitBallRegSimplex n hn).points j) - F 0 =
        F.linear ((unitBallRegSimplex n hn).points j) := by
      have h1 := F.map_vadd 0 ((unitBallRegSimplex n hn).points j)
      rw [vadd_eq_add, add_zero, vadd_eq_add] at h1
      exact sub_eq_of_eq_add h1
    rw [hsub, hF_norm, show ‖(unitBallRegSimplex n hn).points j‖ = 1 by
      simpa using hnorm₀ j, mul_one]
  · rw [← minimalEllipsoidAff_apply_vertex hn s i, ← minimalEllipsoidAff_apply_vertex hn s j]
    change ‖F ((unitBallRegSimplex n hn).points i) - F ((unitBallRegSimplex n hn).points j)‖ =
      R * w₀
    have hsub : F ((unitBallRegSimplex n hn).points i) - F ((unitBallRegSimplex n hn).points j) =
        F.linear ((unitBallRegSimplex n hn).points i - (unitBallRegSimplex n hn).points j) := by
      simpa [vsub_eq_sub] using (F.toAffineMap.linear_apply_vsub
        ((unitBallRegSimplex n hn).points i) ((unitBallRegSimplex n hn).points j)).symm
    rw [hsub, hF_norm, hw₀_eq i j hij]

-- ## Volume minimality and uniqueness (John–Löwner theorem for a simplex)

/-- Tight-frame identity for the vertices of `unitBallRegSimplex n hn`:
$\sum_{j=0}^n \langle v_j, w \rangle^2 = \frac{n + 1}{n} \|w\|^2$ for all $w \in \mathbb{R}^n$. -/
private theorem sum_inner_unitBallRegSimplex_sq {n : ℕ} (hn : 1 ≤ n)
    (w : EuclideanSpace ℝ (Fin n)) :
    ∑ j : Fin (n + 1), ⟪(unitBallRegSimplex n hn).points j, w⟫_ℝ ^ 2 =
      (((n : ℝ) + 1) / (n : ℝ)) * ‖w‖ ^ 2 := by
  let s₀ := unitBallRegSimplex n hn
  have hreg₀ := isRegularInscribedSimplex_unitBallRegSimplex hn
  obtain ⟨_, hnorm₀, _, _⟩ := isRegularInscribedSimplex_iff.mp hreg₀
  have hinner₀ := (hreg₀.edge_sq_and_inner hn).1
  have hcent₀ := hreg₀.centroid_eq
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum_v : ∑ j : Fin (n + 1), s₀.points j = 0 := by
    have hb := FiniteElement.simplexBarycenter_eq_sum s₀
    change (unitBallRegSimplex n hn).centroid = _ at hb
    rw [hcent₀] at hb
    have h1 := congr_arg (((n : ℝ) + 1) • ·) hb
    simp only [smul_zero, smul_smul, mul_inv_cancel₀ (by positivity : (n : ℝ) + 1 ≠ 0),
      one_smul] at h1
    exact h1.symm
  let u : EuclideanSpace ℝ (Fin n) :=
    (∑ j : Fin (n + 1), ⟪s₀.points j, w⟫_ℝ • s₀.points j) - (((n : ℝ) + 1) / (n : ℝ)) • w
  have hu_orth : ∀ k : Fin (n + 1), ⟪u, s₀.points k⟫_ℝ = 0 := by
    intro k
    dsimp only [u]
    have hw_comm : ⟪w, s₀.points k⟫_ℝ = ⟪s₀.points k, w⟫_ℝ := real_inner_comm (s₀.points k) w
    rw [inner_sub_left, sum_inner, inner_smul_left, starRingEnd_apply, star_trivial,
      hw_comm, ← Finset.add_sum_erase _ _ (Finset.mem_univ k),
      inner_smul_left, starRingEnd_apply, star_trivial, real_inner_self_eq_norm_sq,
      show ‖s₀.points k‖ = 1 by simpa using hnorm₀ k, one_pow, mul_one]
    simp_rw [inner_smul_left, starRingEnd_apply, star_trivial]
    have herase : ∑ j ∈ Finset.univ.erase k, ⟪s₀.points j, w⟫_ℝ * ⟪s₀.points j, s₀.points k⟫_ℝ =
        -(1 / (n : ℝ)) * (∑ j ∈ Finset.univ.erase k, ⟪s₀.points j, w⟫_ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk : ⟪s₀.points j, s₀.points k⟫_ℝ = -(1 / (n : ℝ)) := by
        simpa using hinner₀ j k (Finset.ne_of_mem_erase hj)
      rw [hjk]; ring
    have hsum_er : ∑ j ∈ Finset.univ.erase k, ⟪s₀.points j, w⟫_ℝ = -⟪s₀.points k, w⟫_ℝ := by
      have h0 : ∑ j : Fin (n + 1), ⟪s₀.points j, w⟫_ℝ = 0 := by
        rw [← sum_inner, hsum_v, inner_zero_left]
      linarith [Finset.add_sum_erase (Finset.univ : Finset (Fin (n + 1)))
        (fun j ↦ ⟪s₀.points j, w⟫_ℝ) (Finset.mem_univ k)]
    rw [herase, hsum_er]
    field_simp [hn_ne]
    ring
  have hu_zero : u = 0 := by
    have hsp : u ∈ (Submodule.span ℝ (Set.range s₀.points))ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro z hz
      induction hz using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨k, rfl⟩ := hx
        rw [real_inner_comm]
        exact hu_orth k
      | zero => simp
      | add x y _ _ ihx ihy => rw [inner_add_left, ihx, ihy, add_zero]
      | smul c x _ ih => rw [inner_smul_left, starRingEnd_apply, star_trivial, ih, mul_zero]
    have htop : Submodule.span ℝ (Set.range s₀.points) = ⊤ := by
      rw [eq_top_iff]
      intro z _
      have hz := sum_lagrangePoly_smul_points_eq s₀ z
      rw [← hz]
      refine Submodule.sum_mem _ fun j _ ↦ ?_
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    rw [htop, Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at hsp
    exact hsp
  have hpair := congr_arg (fun z ↦ ⟪z, w⟫_ℝ) hu_zero
  rw [inner_zero_left] at hpair
  dsimp only [u] at hpair
  rw [inner_sub_left, sum_inner, inner_smul_left, starRingEnd_apply, star_trivial,
    real_inner_self_eq_norm_sq] at hpair
  simp_rw [inner_smul_left, starRingEnd_apply, star_trivial, ← sq] at hpair
  linarith

/-- Hadamard equality case: if `B` is a linear automorphism of `ℝ^n` whose transpose `Bstar` has
unit-norm columns `‖Bstar (e i)‖ = 1` and `‖det (Bstar (e ·))‖ = 1`, then `B` preserves norms. -/
private lemma isometry_of_hadamard_eq {n : ℕ}
    (B : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (Bstar : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (hBstar_inner : ∀ u v : EuclideanSpace ℝ (Fin n), ⟪Bstar u, v⟫_ℝ = ⟪u, B v⟫_ℝ)
    (hcol_norm_one : ∀ i : Fin n, ‖Bstar (EuclideanSpace.basisFun (Fin n) ℝ i)‖ = 1)
    (hdet_one : ‖(EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det
      (fun i ↦ Bstar (EuclideanSpace.basisFun (Fin n) ℝ i))‖ = 1) :
    ∀ u : EuclideanSpace ℝ (Fin n), ‖B u‖ = ‖u‖ := by
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  have hcol_orth : ∀ i j : Fin n, i ≠ j → ⟪Bstar (e i), Bstar (e j)⟫_ℝ = 0 := by
    have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = Fintype.card (Fin n) := by simp
    set gs := InnerProductSpace.gramSchmidtOrthonormalBasis hfin (fun k ↦ Bstar (e k))
    have hdet_gs : e.toBasis.det (fun k ↦ Bstar (e k)) =
        e.toBasis.det gs * gs.toBasis.det (fun k ↦ Bstar (e k)) := by
      simpa using congrFun (congrArg DFunLike.coe
        (e.toBasis.det.eq_smul_basis_det gs.toBasis)) (fun k ↦ Bstar (e k))
    rw [hdet_gs, norm_mul, e.det_to_matrix_orthonormalBasis gs, one_mul,
      InnerProductSpace.gramSchmidtOrthonormalBasis_det, norm_prod] at hdet_one
    have hle_i (i : Fin n) : ‖⟪gs i, Bstar (e i)⟫_ℝ‖ ≤ 1 := by
      calc ‖⟪gs i, Bstar (e i)⟫_ℝ‖ ≤ ‖gs i‖ * ‖Bstar (e i)‖ := norm_inner_le_norm _ _
        _ = 1 := by rw [gs.norm_eq_one i, hcol_norm_one i, mul_one]
    have heq_inner (i : Fin n) : ‖⟪gs i, Bstar (e i)⟫_ℝ‖ = ‖gs i‖ * ‖Bstar (e i)‖ := by
      rw [gs.norm_eq_one i, hcol_norm_one i, mul_one]
      by_contra hne1
      have hlt1 : ‖⟪gs i, Bstar (e i)⟫_ℝ‖ < 1 := lt_of_le_of_ne (hle_i i) hne1
      have hprod_lt : ∏ k : Fin n, ‖⟪gs k, Bstar (e k)⟫_ℝ‖ < 1 := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
        have her_le : ∏ k ∈ Finset.univ.erase i, ‖⟪gs k, Bstar (e k)⟫_ℝ‖ ≤ 1 := by
          refine Finset.induction_on (Finset.univ.erase i) (by simp) fun a s _ ih ↦ ?_
          rw [Finset.prod_insert ‹a ∉ s›]
          have ha := hle_i a
          have hp : 0 ≤ ∏ k ∈ s, ‖⟪gs k, Bstar (e k)⟫_ℝ‖ :=
            Finset.prod_nonneg fun k _ ↦ norm_nonneg _
          nlinarith
        nlinarith [norm_nonneg (⟪gs i, Bstar (e i)⟫_ℝ)]
      linarith
    have hcollin (i : Fin n) : ∃ r : ℝ, Bstar (e i) = r • gs i := by
      have hgs_ne : gs i ≠ 0 := fun h0 ↦ by
        have h1 := gs.norm_eq_one i
        rw [h0, norm_zero] at h1
        norm_num at h1
      have hBs_ne : Bstar (e i) ≠ 0 := fun h0 ↦ by
        have h1 : ‖Bstar (e i)‖ = 1 := hcol_norm_one i
        rw [h0, norm_zero] at h1
        norm_num at h1
      have hcs := (norm_inner_eq_norm_iff (𝕜 := ℝ) hgs_ne hBs_ne).mp (heq_inner i)
      obtain ⟨r, -, hr⟩ := hcs
      exact ⟨r, hr⟩
    intro i j hij
    obtain ⟨ri, hri⟩ := hcollin i
    obtain ⟨rj, hrj⟩ := hcollin j
    rw [hri, hrj, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial,
      gs.orthonormal.2 hij, mul_zero, mul_zero]
  let M : Matrix (Fin n) (Fin n) ℝ := e.toBasis.toMatrix (fun i ↦ Bstar (e i))
  have hMTM : Mᵀ * M = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hentry (k : Fin n) : Mᵀ i k * M k j = ⟪Bstar (e i), e k⟫_ℝ * ⟪Bstar (e j), e k⟫_ℝ := by
      simp [M, Matrix.transpose_apply, Module.Basis.toMatrix_apply,
        OrthonormalBasis.coe_toBasis_repr_apply, e.repr_apply_apply, real_inner_comm (e k)]
    simp_rw [hentry]
    have hsum_inner : ∑ k : Fin n, ⟪Bstar (e i), e k⟫_ℝ * ⟪Bstar (e j), e k⟫_ℝ =
        ⟪Bstar (e i), Bstar (e j)⟫_ℝ := by
      have hexp := e.sum_repr (Bstar (e j))
      conv_rhs => rw [← hexp]
      rw [inner_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [inner_smul_right, e.repr_apply_apply, real_inner_comm (e k),
        real_inner_comm (Bstar (e j)) (e k), mul_comm]
    rw [hsum_inner]
    by_cases hij : i = j
    · subst hij
      have h1 : ⟪Bstar (e i), Bstar (e i)⟫_ℝ = 1 := by
        rw [real_inner_self_eq_norm_sq, hcol_norm_one i, one_pow]
      simpa using h1
    · simp [hij, hcol_orth i j hij]
  have hMMT : M * Mᵀ = 1 := mul_eq_one_comm.mp hMTM
  have hB_orth : ∀ i j : Fin n, ⟪B (e i), B (e j)⟫_ℝ = if i = j then 1 else 0 := by
    intro i j
    have hB_exp (k : Fin n) : B (e k) = ∑ m : Fin n, M k m • e m := by
      conv_lhs => rw [← e.sum_repr (B (e k))]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      congr 1
      rw [e.repr_apply_apply, ← hBstar_inner, real_inner_comm (e k) (Bstar (e m))]
      simp [M, Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
        e.repr_apply_apply]
    rw [hB_exp i, hB_exp j, sum_inner]
    simp_rw [inner_sum, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial,
      e.inner_eq_ite]
    have hsum_m (m : Fin n) :
        (∑ l : Fin n, M i m * (M j l * if m = l then (1 : ℝ) else 0)) = M i m * Mᵀ m j := by
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
        Matrix.transpose_apply]
    simp_rw [hsum_m]
    have hentry := congrFun (congrFun hMMT i) j
    rw [Matrix.mul_apply, Matrix.one_apply] at hentry
    exact hentry
  intro u
  have hsq : ‖B u‖ ^ 2 = ‖u‖ ^ 2 := by
    have hu_exp : u = ∑ i : Fin n, e.repr u i • e i := (e.sum_repr u).symm
    calc ‖B u‖ ^ 2
        = ⟪B u, B u⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
      _ = ⟪B (∑ i : Fin n, e.repr u i • e i), B (∑ j : Fin n, e.repr u j • e j)⟫_ℝ := by
          conv_lhs => rw [hu_exp]
      _ = ∑ i : Fin n, ∑ j : Fin n, e.repr u i * e.repr u j * ⟪B (e i), B (e j)⟫_ℝ := by
          simp_rw [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
            starRingEnd_apply, star_trivial]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ∑ i : Fin n, (e.repr u i) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [hB_orth i, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
            ite_true, sq]
      _ = ‖u‖ ^ 2 := by
          rw [← e.repr.norm_map u, EuclideanSpace.norm_sq_eq]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Real.norm_eq_abs, sq_abs]
  nlinarith [norm_nonneg (B u), norm_nonneg u]

/-- **Volume minimality and uniqueness of the minimal ellipsoid**: For any nondegenerate
$n$-simplex $S$ ($n \ge 1$) and any ellipsoid $E' \subset \mathbb{R}^n$ containing the vertices of
$S$, $\mathrm{vol}(E) \le \mathrm{vol}(E')$, with equality if and only if $E' = E$. -/
theorem minimalEllipsoid_volume_le_and_unique {n : ℕ} (hn : 1 ≤ n)
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    {E' : Set (EuclideanSpace ℝ (Fin n))} (hE' : IsEllipsoid E')
    (hsE' : ∀ j : Fin (n + 1), s.points j ∈ E') :
    volume (minimalEllipsoid hn s) ≤ volume E' ∧
    (volume (minimalEllipsoid hn s) = volume E' ↔ E' = minimalEllipsoid hn s) := by
  obtain ⟨G, rfl⟩ := hE'
  let F := minimalEllipsoidAff hn s
  let s₀ := unitBallRegSimplex n hn
  have hreg₀ := isRegularInscribedSimplex_unitBallRegSimplex hn
  have hcent₀ := hreg₀.centroid_eq
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn1_ne : (n : ℝ) + 1 ≠ 0 := hn1_pos.ne'
  -- Reduce via `F⁻¹` to `s₀ ⊂ T⁻¹(unitBall n)` where `T = G⁻¹.comp F`
  let T : EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin n) := F.trans G.symm
  have hT_verts : ∀ j : Fin (n + 1), ‖T (s₀.points j)‖ ≤ 1 := by
    intro j
    have hmem : F (s₀.points j) ∈ G '' unitBall n := by
      rw [minimalEllipsoidAff_apply_vertex]
      exact hsE' j
    obtain ⟨u, hu, hGu⟩ := hmem
    have hTu : T (s₀.points j) = u := by
      dsimp only [T, AffineEquiv.trans_apply]
      rw [← hGu, G.symm_apply_apply]
    rw [hTu]
    simpa [unitBall_def, dist_zero_right] using hu
  -- Write `T x = B x + c` where `B = T.linear` and `c = T 0`
  let B : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) := T.linear
  let c : EuclideanSpace ℝ (Fin n) := T 0
  have hT_apply (x : EuclideanSpace ℝ (Fin n)) : T x = B x + c := by
    have h1 := T.map_vadd 0 x
    simp only [vadd_eq_add, add_zero] at h1
    rw [h1, add_comm]
  have hsum_v : ∑ j : Fin (n + 1), s₀.points j = 0 := by
    have hb := FiniteElement.simplexBarycenter_eq_sum s₀
    change (unitBallRegSimplex n hn).centroid = _ at hb
    rw [hcent₀] at hb
    have h1 := congr_arg (((n : ℝ) + 1) • ·) hb
    simp only [smul_zero, smul_smul, mul_inv_cancel₀ hn1_ne, one_smul] at h1
    exact h1.symm
  -- Average `‖B v_j + c‖^2 ≤ 1` over `j = 0, ..., n`
  have havg_bound : ‖c‖ ^ 2 + (1 / ((n : ℝ) + 1)) *
      ∑ j : Fin (n + 1), ‖B (s₀.points j)‖ ^ 2 ≤ 1 := by
    have hsum_le : ∑ j : Fin (n + 1), ‖B (s₀.points j) + c‖ ^ 2 ≤ (n : ℝ) + 1 := by
      calc ∑ j : Fin (n + 1), ‖B (s₀.points j) + c‖ ^ 2
          ≤ ∑ _j : Fin (n + 1), (1 : ℝ) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have h1 : ‖B (s₀.points j) + c‖ ≤ 1 := by rw [← hT_apply]; exact hT_verts j
            nlinarith [norm_nonneg (B (s₀.points j) + c)]
        _ = (n : ℝ) + 1 := by simp [Nat.cast_add, Nat.cast_one]
    have hexp : ∑ j : Fin (n + 1), ‖B (s₀.points j) + c‖ ^ 2 =
        ((n : ℝ) + 1) * ‖c‖ ^ 2 + ∑ j : Fin (n + 1), ‖B (s₀.points j)‖ ^ 2 := by
      have hterm (j : Fin (n + 1)) :
          ‖B (s₀.points j) + c‖ ^ 2 =
            ‖B (s₀.points j)‖ ^ 2 + 2 * ⟪B (s₀.points j), c⟫_ℝ + ‖c‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
          real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm c]
        ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← sum_inner, ← map_sum, hsum_v,
        map_zero, inner_zero_left, mul_zero, add_zero, Nat.cast_add, Nat.cast_one]
      ring
    rw [hexp] at hsum_le
    have hdiv : (((n : ℝ) + 1) * ‖c‖ ^ 2 + ∑ j : Fin (n + 1), ‖B (s₀.points j)‖ ^ 2) /
        ((n : ℝ) + 1) ≤ 1 := (div_le_one hn1_pos).mpr hsum_le
    calc ‖c‖ ^ 2 + (1 / ((n : ℝ) + 1)) * ∑ j : Fin (n + 1), ‖B (s₀.points j)‖ ^ 2
        = (((n : ℝ) + 1) * ‖c‖ ^ 2 + ∑ j : Fin (n + 1), ‖B (s₀.points j)‖ ^ 2) /
            ((n : ℝ) + 1) := by field_simp [hn1_ne]
      _ ≤ 1 := hdiv
  -- Define the transpose `Bstar` of `B` explicitly in the canonical orthonormal basis `e`
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  let Bstar : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    e.toBasis.constr ℝ fun i ↦ ∑ k : Fin n, ⟪e i, B (e k)⟫_ℝ • e k
  have hBstar_apply (i : Fin n) : Bstar (e i) = ∑ k : Fin n, ⟪e i, B (e k)⟫_ℝ • e k := by
    simp [Bstar]
  have hBstar_inner (u v : EuclideanSpace ℝ (Fin n)) : ⟪Bstar u, v⟫_ℝ = ⟪u, B v⟫_ℝ := by
    have hu : u = ∑ i : Fin n, e.repr u i • e i := (e.sum_repr u).symm
    have hv : v = ∑ k : Fin n, e.repr v k • e k := (e.sum_repr v).symm
    conv_lhs => rw [hu, hv]
    conv_rhs => rw [hu, hv]
    simp_rw [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
      starRingEnd_apply, star_trivial, hBstar_apply, sum_inner, inner_smul_left,
      starRingEnd_apply, star_trivial, e.inner_eq_ite, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hB_trace : (1 / ((n : ℝ) + 1)) * ∑ j : Fin (n + 1), ‖B (s₀.points j)‖ ^ 2 =
      (1 / (n : ℝ)) * ∑ i : Fin n, ‖Bstar (e i)‖ ^ 2 := by
    have hnorm_e (u : EuclideanSpace ℝ (Fin n)) : ‖u‖ ^ 2 = ∑ i : Fin n, ⟪e i, u⟫_ℝ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs]
      congr 1
      have hrepr : e.repr u i = u.ofLp i := by simp [e]
      rw [← hrepr, e.repr_apply_apply]
    have hadj (i : Fin n) (j : Fin (n + 1)) :
        ⟪e i, B (s₀.points j)⟫_ℝ = ⟪s₀.points j, Bstar (e i)⟫_ℝ := by
      rw [← hBstar_inner, real_inner_comm]
    simp_rw [hnorm_e (B _), hadj]
    rw [Finset.sum_comm]
    dsimp only [s₀]
    simp_rw [sum_inner_unitBallRegSimplex_sq hn]
    rw [← Finset.mul_sum]
    field_simp [hn_ne, hn1_ne]
  have htrace_le : (1 / (n : ℝ)) * ∑ i : Fin n, ‖Bstar (e i)‖ ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg ‖c‖, havg_bound, hB_trace]
  -- Apply AM-GM to `‖Bstar (e i)‖ ^ 2` and Hadamard's inequality to `Bstar`
  have hsum_weights : ∑ _i : Fin n, (1 / (n : ℝ)) = 1 := by
    simp [Finset.card_univ, Fintype.card_fin, mul_inv_cancel₀ hn_ne]
  have hprod_le : ∏ i : Fin n, ‖Bstar (e i)‖ ^ 2 ≤ 1 := by
    have hamgm := Real.geom_mean_le_arith_mean_weighted (Finset.univ : Finset (Fin n))
      (fun _ ↦ (1 / (n : ℝ))) (fun i ↦ ‖Bstar (e i)‖ ^ 2)
      (fun _ _ ↦ by positivity) hsum_weights (fun _ _ ↦ sq_nonneg _)
    have hrhs : ∑ i : Fin n, (1 / (n : ℝ)) * ‖Bstar (e i)‖ ^ 2 ≤ 1 := by
      rwa [← Finset.mul_sum]
    have hpow : (∏ i : Fin n, (‖Bstar (e i)‖ ^ 2) ^ (1 / (n : ℝ))) ^ n ≤ 1 ^ n :=
      pow_le_pow_left₀ (Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (sq_nonneg _) _)
        (hamgm.trans hrhs) n
    rw [one_pow, ← Finset.prod_pow] at hpow
    have hterm_pow (i : Fin n) : ((‖Bstar (e i)‖ ^ 2) ^ (1 / (n : ℝ))) ^ n = ‖Bstar (e i)‖ ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (sq_nonneg _), one_div_mul_cancel hn_ne,
        Real.rpow_one]
    simp_rw [hterm_pow] at hpow
    exact hpow
  -- Relate `|LinearMap.det B.toLinearMap|` to `∏ i, ‖Bstar (e i)‖`
  have hdet_eq : |LinearMap.det B.toLinearMap| =
      ‖e.toBasis.det (fun i ↦ Bstar (e i))‖ := by
    rw [Real.norm_eq_abs, Module.Basis.det_apply, ← LinearMap.det_toMatrix e.toBasis]
    have hmat : LinearMap.toMatrix e.toBasis e.toBasis B.toLinearMap =
        (e.toBasis.toMatrix (fun i ↦ Bstar (e i)))ᵀ := by
      ext i j
      rw [Matrix.transpose_apply, Module.Basis.toMatrix_apply, LinearMap.toMatrix_apply,
        OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.coe_toBasis_repr_apply,
        e.repr_apply_apply, e.repr_apply_apply]
      change ⟪e i, B (e j)⟫_ℝ = ⟪e j, Bstar (e i)⟫_ℝ
      rw [← hBstar_inner]
      exact real_inner_comm (e j) (Bstar (e i))
    rw [hmat, Matrix.det_transpose]
  have hhadamard : ‖e.toBasis.det (fun i ↦ Bstar (e i))‖ ≤ ∏ i : Fin n, ‖Bstar (e i)‖ :=
    e.norm_det_le_prod_norm _
  have hdetB_le : |LinearMap.det B.toLinearMap| ≤ 1 := by
    have hsq : |LinearMap.det B.toLinearMap| ^ 2 ≤ 1 := by
      rw [hdet_eq]
      calc ‖e.toBasis.det (fun i ↦ Bstar (e i))‖ ^ 2
          ≤ (∏ i : Fin n, ‖Bstar (e i)‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hhadamard 2
        _ = ∏ i : Fin n, ‖Bstar (e i)‖ ^ 2 := by rw [Finset.prod_pow]
        _ ≤ 1 := hprod_le
    nlinarith [abs_nonneg (LinearMap.det B.toLinearMap)]
  -- Relate `volume (G '' unitBall n)` and `volume (F '' unitBall n)` via `T = G⁻¹.comp F`
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hvol_unit_pos : 0 < volume (unitBall n) := by
    rw [unitBall_def, EuclideanSpace.volume_closedBall]
    positivity
  have hvol_unit_lt_top : volume (unitBall n) < ⊤ := by
    rw [unitBall_def, EuclideanSpace.volume_closedBall]
    exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) ENNReal.ofReal_lt_top
  have hdet_rel : LinearMap.det F.linear.toLinearMap =
      LinearMap.det G.linear.toLinearMap * LinearMap.det B.toLinearMap := by
    have hcomp : G.linear.toLinearMap.comp B.toLinearMap = F.linear.toLinearMap := by
      ext x
      have hlin : G.linear (B x) = F.linear x := by
        have h1 : G (T x) - G (T 0) = F x - F 0 := by
          dsimp only [T, AffineEquiv.trans_apply]
          rw [G.apply_symm_apply, G.apply_symm_apply]
        have hG : G (T x) - G (T 0) = G.linear (B x) := by
          have hv := G.map_vadd (T 0) (B x)
          rw [vadd_eq_add, vadd_eq_add] at hv
          have hTx : T x = B x + T 0 := hT_apply x
          rw [← hTx] at hv
          exact sub_eq_of_eq_add hv
        have hF : F x - F 0 = F.linear x := by
          have hv := F.map_vadd 0 x
          rw [vadd_eq_add, add_zero, vadd_eq_add] at hv
          exact sub_eq_of_eq_add hv
        rw [← hG, ← hF, h1]
      exact congr_arg (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp _) hlin
    rw [← hcomp, LinearMap.det_comp]
  have hdetF_ne : LinearMap.det F.linear.toLinearMap ≠ 0 := by
    have hcomp : F.linear.toLinearMap.comp F.linear.symm.toLinearMap = LinearMap.id := by
      ext x; simp
    have hmul :
        LinearMap.det F.linear.toLinearMap * LinearMap.det F.linear.symm.toLinearMap = 1 := by
      rw [← LinearMap.det_comp, hcomp, LinearMap.det_id]
    exact left_ne_zero_of_mul_eq_one hmul
  have hdetG_ne : LinearMap.det G.linear.toLinearMap ≠ 0 := by
    intro h0
    have hF0 : LinearMap.det F.linear.toLinearMap = 0 := by rw [hdet_rel, h0, zero_mul]
    exact hdetF_ne hF0
  have hvol_F : volume (minimalEllipsoid hn s) =
      ENNReal.ofReal |LinearMap.det F.linear.toLinearMap| * volume (unitBall n) :=
    Measure.addHaar_image_affineEquiv volume F (unitBall n)
  have hvol_G : volume (G '' unitBall n) =
      ENNReal.ofReal |LinearMap.det G.linear.toLinearMap| * volume (unitBall n) :=
    Measure.addHaar_image_affineEquiv volume G (unitBall n)
  have hvol_le : volume (minimalEllipsoid hn s) ≤ volume (G '' unitBall n) := by
    rw [hvol_F, hvol_G, hdet_rel, abs_mul, ENNReal.ofReal_mul (abs_nonneg _), mul_assoc]
    calc ENNReal.ofReal |LinearMap.det G.linear.toLinearMap| *
            (ENNReal.ofReal |LinearMap.det B.toLinearMap| * volume (unitBall n))
        ≤ ENNReal.ofReal |LinearMap.det G.linear.toLinearMap| *
            (ENNReal.ofReal 1 * volume (unitBall n)) := by
          gcongr
      _ = ENNReal.ofReal |LinearMap.det G.linear.toLinearMap| * volume (unitBall n) := by
          simp
  refine ⟨hvol_le, ⟨fun heq ↦ ?_, fun heq ↦ by rw [heq]⟩⟩
  -- Uniqueness: if `volume (F '' unitBall n) = volume (G '' unitBall n)`, then `|det B| = 1`,
  -- hence `c = 0` and `B` is orthogonal, so `G '' unitBall n = F '' unitBall n`.
  have hdetB_eq_one : |LinearMap.det B.toLinearMap| = 1 := by
    rw [hvol_F, hvol_G, hdet_rel, abs_mul, ENNReal.ofReal_mul (abs_nonneg _), mul_assoc] at heq
    have hcancel : ENNReal.ofReal |LinearMap.det B.toLinearMap| * volume (unitBall n) =
        volume (unitBall n) := by
      have hG_ne0 : ENNReal.ofReal |LinearMap.det G.linear.toLinearMap| ≠ 0 := by
        simp [hdetG_ne]
      have hG_top : ENNReal.ofReal |LinearMap.det G.linear.toLinearMap| ≠ ⊤ := ENNReal.ofReal_ne_top
      exact (ENNReal.mul_right_inj hG_ne0 hG_top).mp (by simpa using heq)
    have h1 : ENNReal.ofReal |LinearMap.det B.toLinearMap| = 1 := by
      have h1' : ENNReal.ofReal |LinearMap.det B.toLinearMap| * volume (unitBall n) =
          1 * volume (unitBall n) := by simpa using hcancel
      exact (ENNReal.mul_left_inj hvol_unit_pos.ne' hvol_unit_lt_top.ne).mp h1'
    exact (ENNReal.ofReal_eq_one).mp h1
  -- From `|det B| = 1`, AM-GM equality forces `c = 0` and `‖Bstar (e i)‖ = 1` for all `i`
  have hprod_eq_one : ∏ i : Fin n, ‖Bstar (e i)‖ ^ 2 = 1 := by
    refine le_antisymm hprod_le ?_
    have h1 : 1 = |LinearMap.det B.toLinearMap| ^ 2 := by rw [hdetB_eq_one, one_pow]
    rw [h1, hdet_eq]
    calc ‖e.toBasis.det (fun i ↦ Bstar (e i))‖ ^ 2
        ≤ (∏ i : Fin n, ‖Bstar (e i)‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hhadamard 2
      _ = ∏ i : Fin n, ‖Bstar (e i)‖ ^ 2 := by rw [Finset.prod_pow]
  have hgm_one : ∏ i : Fin n, (‖Bstar (e i)‖ ^ 2) ^ (1 / (n : ℝ)) = 1 := by
    have hpow_one : (∏ i : Fin n, (‖Bstar (e i)‖ ^ 2) ^ (1 / (n : ℝ))) ^ n = 1 := by
      rw [← Finset.prod_pow]
      have hterm_pow (i : Fin n) :
          ((‖Bstar (e i)‖ ^ 2) ^ (1 / (n : ℝ))) ^ n = ‖Bstar (e i)‖ ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (sq_nonneg _), one_div_mul_cancel hn_ne,
          Real.rpow_one]
      simp_rw [hterm_pow]
      exact hprod_eq_one
    have hnonneg : 0 ≤ ∏ i : Fin n, (‖Bstar (e i)‖ ^ 2) ^ (1 / (n : ℝ)) :=
      Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (sq_nonneg _) _
    exact (pow_eq_one_iff_of_nonneg hnonneg (by omega)).mp hpow_one
  have hamgm_eq : ∏ i : Fin n, (‖Bstar (e i)‖ ^ 2) ^ (1 / (n : ℝ)) =
      ∑ i : Fin n, (1 / (n : ℝ)) * ‖Bstar (e i)‖ ^ 2 := by
    have hamgm := Real.geom_mean_le_arith_mean_weighted (Finset.univ : Finset (Fin n))
      (fun _ ↦ (1 / (n : ℝ))) (fun i ↦ ‖Bstar (e i)‖ ^ 2)
      (fun _ _ ↦ by positivity) hsum_weights (fun _ _ ↦ sq_nonneg _)
    rw [hgm_one] at hamgm
    have hrhs : ∑ i : Fin n, (1 / (n : ℝ)) * ‖Bstar (e i)‖ ^ 2 ≤ 1 := by
      rwa [← Finset.mul_sum]
    linarith
  have htrace_one : (1 / (n : ℝ)) * ∑ i : Fin n, ‖Bstar (e i)‖ ^ 2 = 1 := by
    rw [Finset.mul_sum, ← hamgm_eq, hgm_one]
  have hc_zero : c = 0 := by
    have hc_sq0 : ‖c‖ ^ 2 ≤ 0 := by nlinarith [havg_bound, hB_trace, htrace_one]
    exact norm_le_zero_iff.mp (by nlinarith [norm_nonneg c])
  have hcol_norm_one : ∀ i : Fin n, ‖Bstar (e i)‖ = 1 := by
    have heq_iff := (Real.geom_mean_eq_arith_mean_weighted_iff_of_nonneg'
      (Finset.univ : Finset (Fin n)) (fun _ ↦ (1 / (n : ℝ))) (fun i ↦ ‖Bstar (e i)‖ ^ 2)
      (fun _ _ ↦ by positivity) hsum_weights (fun _ _ ↦ sq_nonneg _)).mp hamgm_eq
    have hi₀ : Fin n := ⟨0, by omega⟩
    have hw_ne0 : (1 / (n : ℝ)) ≠ 0 := one_div_ne_zero hn_ne
    have hconst : ∀ i : Fin n, ‖Bstar (e i)‖ ^ 2 = 1 := by
      have hval : ‖Bstar (e hi₀)‖ ^ 2 = 1 := by
        have hsum_c : ∑ i : Fin n, (1 / (n : ℝ)) * ‖Bstar (e i)‖ ^ 2 = ‖Bstar (e hi₀)‖ ^ 2 := by
          calc ∑ i : Fin n, (1 / (n : ℝ)) * ‖Bstar (e i)‖ ^ 2
              = ∑ _i : Fin n, (1 / (n : ℝ)) * ‖Bstar (e hi₀)‖ ^ 2 := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [heq_iff i (Finset.mem_univ i) hw_ne0, heq_iff hi₀ (Finset.mem_univ hi₀) hw_ne0]
            _ = ‖Bstar (e hi₀)‖ ^ 2 := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                  ← mul_assoc, mul_one_div_cancel hn_ne, one_mul]
        rw [Finset.mul_sum] at htrace_one
        linarith
      intro i
      rw [heq_iff i (Finset.mem_univ i) hw_ne0, ← heq_iff hi₀ (Finset.mem_univ hi₀) hw_ne0, hval]
    intro i
    have := hconst i
    nlinarith [norm_nonneg (Bstar (e i))]
  have hB_norm : ∀ u : EuclideanSpace ℝ (Fin n), ‖B u‖ = ‖u‖ :=
    isometry_of_hadamard_eq B Bstar hBstar_inner hcol_norm_one (by rw [← hdet_eq, hdetB_eq_one])
  have hT_ball : T '' unitBall n = unitBall n := by
    ext y
    simp only [Set.mem_image, unitBall_def, Metric.mem_closedBall, dist_zero_right]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [hT_apply, hc_zero, add_zero, hB_norm]
      exact hx
    · intro hy
      refine ⟨B.symm y, ?_, ?_⟩
      · have h1 := hB_norm (B.symm y)
        rw [B.apply_symm_apply] at h1
        rwa [← h1]
      · rw [hT_apply, hc_zero, add_zero, B.apply_symm_apply]
  have hF_eq_G : F '' unitBall n = G '' unitBall n := by
    have hcomp : ∀ x : EuclideanSpace ℝ (Fin n), G (T x) = F x := by
      intro x
      dsimp only [T, AffineEquiv.trans_apply]
      exact G.apply_symm_apply (F x)
    calc F '' unitBall n
        = (fun x ↦ G (T x)) '' unitBall n := by simp_rw [hcomp]
      _ = G '' (T '' unitBall n) := (Set.image_image G T (unitBall n)).symm
      _ = G '' unitBall n := by rw [hT_ball]
  exact hF_eq_G.symm

end Papers.arxiv_2105_07700
