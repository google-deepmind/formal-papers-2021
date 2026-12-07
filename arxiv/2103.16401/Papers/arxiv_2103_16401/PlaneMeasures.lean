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

public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Papers.arxiv_2103_16401.HausdorffDensities
public import Papers.arxiv_2103_16401.Planes

import Mathlib.MeasureTheory.Covering.DensityTheorem
import TauCeti.Geometry.Euclidean.Volume.Measure

/-!
# Lebesgue and Hausdorff Measures on Homogeneous Planes, Densities, and Flat Measures

This module formalizes Haar / Hausdorff measure comparisons, exact closed-ball scaling constants
$p(V)$ and $v(m)$, the parabolic Lebesgue density theorem on arbitrary subsets of homogeneous
planes $V \in P(n, m)$, and $m$-flat, horizontal $m$-flat, and vertical $m$-flat measures in
$\mathbb{P}^n = \mathbb{R}^n \times \mathbb{R}$.

## Main declarations

* `ParabolicSpace.planeLebesgue`, `ParabolicSpace.planeBallConst`,
  `ParabolicSpace.verticalBallConst`,
  `ParabolicSpace.hausdorffMeasure_restrict_eq_smul_planeLebesgue`,
  `ParabolicSpace.hausdorffMeasure_inter_closedBall_eq`,
  `ParabolicSpace.planeBallConst_eq_two_pow`,
  `ParabolicSpace.planeBallConst_eq_verticalBallConst`, `ParabolicSpace.verticalBallConst_bounds`:
  Haar comparison, exact closed-ball measure $\mathcal{H}^m(V \cap B(p, r)) = p(V) r^m$,
  $p(V) = 2^m$ on $H(n, m)$, and $1 \le v(m) \le 2^m$ on $V(n, m)$.
* `ParabolicSpace.ae_hasParabolicDensity_of_subset_plane`,
  `ParabolicSpace.ae_density_eq_of_subset_plane`: almost-everywhere parabolic density
  $\Theta^m(A, p) = 2^{-m} p(V)$ for arbitrary subsets $A \subseteq V$.
* `ParabolicSpace.IsFlatMeasure`, `ParabolicSpace.IsHorizontalFlatMeasure`,
  `ParabolicSpace.IsVerticalFlatMeasure`: $m$-flat, horizontal $m$-flat, and vertical $m$-flat
  measures.

## Source correspondence

* `main.tex` (`arXiv:2103.16401v4`, Section 2 `\label{Preli}`,
  lines 220–237):
  * Lines 220–229, Lemma 2.3 `\label{LebH}`: `ParabolicSpace.planeLebesgue`,
    `ParabolicSpace.planeBallConst`, `ParabolicSpace.verticalBallConst`,
    `ParabolicSpace.hausdorffMeasure_restrict_eq_smul_planeLebesgue`,
    `ParabolicSpace.hausdorffMeasure_inter_closedBall_eq`,
    `ParabolicSpace.planeBallConst_eq_two_pow`,
    `ParabolicSpace.planeBallConst_eq_verticalBallConst`,
    `ParabolicSpace.verticalBallConst_bounds`.
  * Lines 230–237, Lemma 2.4 `\label{Lebdens}` and $m$-flat measures:
    `ParabolicSpace.ae_hasParabolicDensity_of_subset_plane`,
    `ParabolicSpace.ae_density_eq_of_subset_plane`, `ParabolicSpace.IsFlatMeasure`,
    `ParabolicSpace.IsHorizontalFlatMeasure`, `ParabolicSpace.IsVerticalFlatMeasure`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2103_16401

open Filter Function LinearMap MeasureTheory Measure Metric Module Set TopologicalSpace
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace ParabolicSpace

/-! ### 4. Lebesgue & Hausdorff Measures on Planes, Densities, and Flat Measures -/

section PlaneMeasures
variable {n m : ℕ}

/-- The Lebesgue measure $\mathcal{L}_V$ on a linear subspace $V \le \mathbb{P}^n$, pushed forward
from Euclidean volume on $V_E \le \mathbb{R}^{n+1}$ via `toEuclidean.symm`. -/
noncomputable def planeLebesgue (V : Submodule ℝ (ParabolicSpace n)) :
    Measure (ParabolicSpace n) :=
  Measure.map toEuclidean.symm
    (μHE[finrank ℝ V].restrict (toEuclideanSubmodule V : Set (ParabolicEuclidean n)))

theorem planeLebesgue_def (V : Submodule ℝ (ParabolicSpace n)) :
    planeLebesgue V = Measure.map toEuclidean.symm
      (μHE[finrank ℝ V].restrict (toEuclideanSubmodule V : Set (ParabolicEuclidean n))) := rfl

private noncomputable def horizontalLinearEquiv {V : Submodule ℝ (ParabolicSpace n)}
    (hV : IsHorizontalPlane n m V) : V ≃ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
  let hdim : finrank ℝ (spatialSubmodule V) = m :=
    (finrank_spatialSubmodule_of_le_horizontal hV.2.2.1).trans hV.2.2.2
  let b : OrthonormalBasis (Fin m) ℝ (spatialSubmodule V) :=
    (stdOrthonormalBasis ℝ (spatialSubmodule V)).reindex
      (Fintype.equivFinOfCardEq (by simp [hdim]))
  { toFun := fun p ↦ b.repr ⟨p.1.x, by
      have ht : p.1.t = 0 := hV.2.2.1 p.2
      rw [mem_spatialSubmodule]; convert p.2; ext <;> simp [ht]⟩
    invFun := fun y ↦ ⟨inlLM n (b.repr.symm y).1, (b.repr.symm y).2⟩
    left_inv := fun p ↦ Subtype.ext <| ParabolicSpace.ext (by simp) (hV.2.2.1 p.2).symm
    right_inv := fun y ↦ by simp
    map_add' := fun p q ↦ by dsimp; rw [← map_add]; rfl
    map_smul' := fun r p ↦ by dsimp; rw [← map_smul]; rfl }

private noncomputable def horizontalIsometryEquiv {V : Submodule ℝ (ParabolicSpace n)}
    (hV : IsHorizontalPlane n m V) : V ≃ᵢ EuclideanSpace ℝ (Fin m) where
  toEquiv := (horizontalLinearEquiv hV).toEquiv
  isometry_toFun := Isometry.of_dist_eq fun p q ↦ by
    change dist (horizontalLinearEquiv hV p) (horizontalLinearEquiv hV q) = dist p.1 q.1
    rw [dist_eq_norm, ← map_sub]
    dsimp [horizontalLinearEquiv]
    rw [LinearIsometryEquiv.norm_map]
    change ‖p.1.x - q.1.x‖ = dist p.1 q.1
    have hpt : p.1.t = 0 := hV.2.2.1 p.2
    have hqt : q.1.t = 0 := hV.2.2.1 q.2
    rw [dist_eq, homNorm_def, sub_x, sub_t, hpt, hqt, sub_self, abs_zero,
      add_zero, Real.sqrt_sq (norm_nonneg _)]

private noncomputable def verticalLinearEquiv {V : Submodule ℝ (ParabolicSpace n)}
    (hV : IsVerticalPlane n m V) : V ≃ₗ[ℝ] ParabolicSpace (m - 2) :=
  let hdim : finrank ℝ (spatialSubmodule V) = m - 2 := by
    rw [← spatialSubmodule_inf_horizontalHyperplane,
      finrank_spatialSubmodule_of_le_horizontal inf_le_right, hV.finrank_inf_horizontalHyperplane]
  let b : OrthonormalBasis (Fin (m - 2)) ℝ (spatialSubmodule V) :=
    (stdOrthonormalBasis ℝ (spatialSubmodule V)).reindex
      (Fintype.equivFinOfCardEq (by simp [hdim]))
  { toFun := fun p ↦ ⟨b.repr ⟨p.1.x, by
      rw [mem_spatialSubmodule, show inlLM n p.1.x = p.1 - inrLM n p.1.t by ext <;> simp]
      exact V.sub_mem p.2 (hV.2.2.1 (inrLM_mem_verticalAxis p.1.t))⟩, p.1.t⟩
    invFun := fun q ↦ ⟨⟨(b.repr.symm q.x).1, q.t⟩, by
      have hx : inlLM n (b.repr.symm q.x).1 ∈ V := (b.repr.symm q.x).2
      have ht : inrLM n q.t ∈ V := hV.2.2.1 (inrLM_mem_verticalAxis q.t)
      have heq : (⟨(b.repr.symm q.x).1, q.t⟩ : ParabolicSpace n) =
          inlLM n (b.repr.symm q.x).1 + inrLM n q.t := by ext <;> simp
      exact heq ▸ V.add_mem hx ht⟩
    left_inv := fun p ↦ Subtype.ext (by ext <;> simp)
    right_inv := fun q ↦ by ext <;> simp
    map_add' := fun p q ↦ ParabolicSpace.ext (by dsimp; rw [← map_add]; rfl) rfl
    map_smul' := fun r p ↦ ParabolicSpace.ext (by dsimp; rw [← map_smul]; rfl) rfl }

private noncomputable def verticalIsometryEquiv {V : Submodule ℝ (ParabolicSpace n)}
    (hV : IsVerticalPlane n m V) : V ≃ᵢ ParabolicSpace (m - 2) where
  toEquiv := (verticalLinearEquiv hV).toEquiv
  isometry_toFun := Isometry.of_dist_eq fun p q ↦ by
    change dist (verticalLinearEquiv hV p) (verticalLinearEquiv hV q) = dist p.1 q.1
    rw [dist_eq, dist_eq, ← map_sub, homNorm_def, homNorm_def]
    dsimp [verticalLinearEquiv]
    rw [LinearIsometryEquiv.norm_map]; rfl

private noncomputable def subspaceLebesgue (V : Submodule ℝ (ParabolicSpace n)) : Measure V :=
  (volume : Measure (toEuclideanSubmodule V)).map
    { toFun := fun q ↦ ⟨toEuclidean.symm q.1, mem_toEuclideanSubmodule.1 q.2⟩
      invFun := fun p ↦ ⟨toEuclidean p.1, ⟨p.1, p.2, rfl⟩⟩
      left_inv := fun q ↦ Subtype.ext (toEuclidean.apply_symm_apply q.1)
      right_inv := fun p ↦ Subtype.ext (toEuclidean.symm_apply_apply p.1)
      continuous_toFun := (toEuclidean.symm.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (toEuclidean.continuous.comp continuous_subtype_val).subtype_mk _
        : toEuclideanSubmodule V ≃ₜ V }

private lemma map_subtype_subspaceLebesgue (V : Submodule ℝ (ParabolicSpace n)) :
    (subspaceLebesgue V).map Subtype.val = planeLebesgue V := by
  let K : Submodule ℝ (ParabolicEuclidean n) := toEuclideanSubmodule V
  let sK : AffineSubspace ℝ (ParabolicEuclidean n) := K.toAffineSubspace
  have hne : Nonempty sK := ⟨⟨0, K.zero_mem⟩⟩
  let e : K ≃ₜ V :=
    { toFun := fun q ↦ ⟨toEuclidean.symm q.1, mem_toEuclideanSubmodule.1 q.2⟩
      invFun := fun p ↦ ⟨toEuclidean p.1, ⟨p.1, p.2, rfl⟩⟩
      left_inv := fun q ↦ Subtype.ext (toEuclidean.apply_symm_apply q.1)
      right_inv := fun p ↦ Subtype.ext (toEuclidean.symm_apply_apply p.1)
      continuous_toFun := (toEuclidean.symm.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (toEuclidean.continuous.comp continuous_subtype_val).subtype_mk _ }
  have hdir : sK.direction = K := Submodule.toAffineSubspace_direction K
  have hvolK : (volume : Measure K).map (Subtype.val : K → ParabolicEuclidean n) =
      μHE[finrank ℝ V].restrict (K : Set (ParabolicEuclidean n)) := by
    ext A hA
    rw [Measure.map_apply measurable_subtype_coe hA, Measure.restrict_apply hA]
    let q0 : sK := ⟨0, K.zero_mem⟩
    have h0 := @AffineSubspace.volume_preimage_coe_vadd _ _ _ _ _ _ _ _ _ _ _ sK hne q0 A
    have hdim : finrank ℝ sK.direction = finrank ℝ V := by
      rw [hdir, finrank_toEuclideanSubmodule]
    rw [hdim, Submodule.coe_toAffineSubspace] at h0
    rw [← h0]
    let iso : K ≃ₗᵢ[ℝ] sK.direction := LinearIsometryEquiv.ofEq K sK.direction hdir.symm
    have hpre : (Subtype.val : K → ParabolicEuclidean n) ⁻¹' A =
        iso ⁻¹' ((fun v : sK.direction ↦ ((v +ᵥ q0 : sK) : ParabolicEuclidean n)) ⁻¹' A) := by
      ext v; simp [iso, q0, sK]
    rw [hpre]
    exact iso.measurePreserving.measure_preimage
      (measurable_subtype_coe.comp (by fun_prop) hA).nullMeasurableSet
  rw [planeLebesgue_def, ← hvolK,
    Measure.map_map toEuclidean.symm.continuous.measurable measurable_subtype_coe]
  change ((volume : Measure K).map e).map Subtype.val = _
  rw [Measure.map_map measurable_subtype_coe e.continuous.measurable]; rfl

private instance instIsAddHaarMeasure_subspaceLebesgue (V : Submodule ℝ (ParabolicSpace n)) :
    (subspaceLebesgue V).IsAddHaarMeasure := by
  let K : Submodule ℝ (ParabolicEuclidean n) := toEuclideanSubmodule V
  let e : K ≃ₜ+ V :=
    { toFun := fun q ↦ ⟨toEuclidean.symm q.1, mem_toEuclideanSubmodule.1 q.2⟩
      invFun := fun p ↦ ⟨toEuclidean p.1, ⟨p.1, p.2, rfl⟩⟩
      left_inv := fun q ↦ Subtype.ext (toEuclidean.apply_symm_apply q.1)
      right_inv := fun p ↦ Subtype.ext (toEuclidean.symm_apply_apply p.1)
      map_add' := fun p q ↦ Subtype.ext (map_add _ p.1 q.1)
      continuous_toFun := (toEuclidean.symm.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (toEuclidean.continuous.comp continuous_subtype_val).subtype_mk _ }
  exact e.isAddHaarMeasure_map (volume : Measure K)

/-- The parabolic ball constant $p(V) = \mathcal{H}^m(V \cap B(0, 1))$ of a subspace
$V \le \mathbb{P}^n$. -/
noncomputable def planeBallConst (V : Submodule ℝ (ParabolicSpace n)) (m : ℕ) : ℝ :=
  (μH[(m : ℝ)] ((V : Set (ParabolicSpace n)) ∩ closedBall 0 1)).toReal
/-- The universal vertical ball constant $v(m) = \mathcal{H}^m(B_{\mathbb{P}^{m-2}}(0, 1))$. -/
noncomputable def verticalBallConst (m : ℕ) : ℝ :=
  (μH[(m : ℝ)] (closedBall (0 : ParabolicSpace (m - 2)) 1)).toReal

theorem planeBallConst_def (V : Submodule ℝ (ParabolicSpace n)) (m : ℕ) :
    planeBallConst V m =
      (μH[(m : ℝ)] ((V : Set (ParabolicSpace n)) ∩ closedBall 0 1)).toReal := rfl
theorem verticalBallConst_def (m : ℕ) :
    verticalBallConst m = (μH[(m : ℝ)] (closedBall (0 : ParabolicSpace (m - 2)) 1)).toReal := rfl

private lemma hausdorffMeasure_closedBall_euclidean (m : ℕ) :
    μH[(m : ℝ)] (closedBall (0 : EuclideanSpace ℝ (Fin m)) 1) = (2 : ℝ≥0∞) ^ m := by
  have h1 := congr($(EuclideanSpace.volume_eq_smul_hausdorffMeasure m) (closedBall 0 1))
  rw [smul_apply, smul_eq_mul, EuclideanSpace.volume_closedBall_eq_div_mul 0 zero_le_one] at h1
  simp only [mul_one, ENNReal.ofReal_ofNat, ENNReal.rpow_natCast] at h1
  rw [mul_comm, eq_comm, mul_comm] at h1
  exact (ENNReal.mul_left_inj (EuclideanSpace.volume_ball_div_two_pow_ne_zero m)
    (EuclideanSpace.volume_ball_div_two_pow_ne_top m)).1 h1

private lemma isAddHaarMeasure_hausdorffMeasure_subspace {V : Submodule ℝ (ParabolicSpace n)}
    (hV : IsHomogeneousPlane n m V) : (μH[(m : ℝ)] : Measure V).IsAddHaarMeasure := by
  rcases hV with hh | hv
  · let e := horizontalIsometryEquiv hh
    let e_add : EuclideanSpace ℝ (Fin m) ≃ₜ+ V :=
      { toEquiv := e.symm.toEquiv
        map_add' := (horizontalLinearEquiv hh).symm.map_add
        continuous_toFun := e.symm.continuous
        continuous_invFun := e.continuous }
    rw [(e.symm.map_hausdorffMeasure (m : ℝ)).symm]
    have : (μH[(m : ℝ)] : Measure (EuclideanSpace ℝ (Fin m))).IsAddHaarMeasure := by
      simpa using MeasureTheory.isAddHaarMeasure_hausdorffMeasure (E := EuclideanSpace ℝ (Fin m))
    exact e_add.isAddHaarMeasure_map _
  · let e := verticalIsometryEquiv hv
    let e_add : ParabolicSpace (m - 2) ≃ₜ+ V :=
      { toEquiv := e.symm.toEquiv
        map_add' := (verticalLinearEquiv hv).symm.map_add
        continuous_toFun := e.symm.continuous
        continuous_invFun := e.continuous }
    rw [(e.symm.map_hausdorffMeasure (m : ℝ)).symm]
    have hm_eq : (m : ℝ) = ((m - 2 : ℕ) : ℝ) + 2 := by have := hv.1; exact_mod_cast (by omega)
    have hhaar : (μH[(m : ℝ)] : Measure (ParabolicSpace (m - 2))).IsAddHaarMeasure :=
      { map_add_left_eq_self := fun p ↦ by
          let tr : ParabolicSpace (m - 2) ≃ᵢ ParabolicSpace (m - 2) :=
            ⟨Equiv.addLeft p, Isometry.of_dist_eq fun u v ↦ dist_add_left p u v⟩
          exact tr.map_hausdorffMeasure (m : ℝ)
        lt_top_of_isCompact := fun K hK ↦ by
          obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ParabolicSpace (m - 2))
          refine (measure_mono (hR.trans (closedBall_subset_closedBall (le_max_left R 1)))).trans_lt
            ?_
          rw [hm_eq, hausdorffMeasure_closedBall_eq (by positivity) 0 (by positivity)]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
            (hausdorffMeasure_closedBall_lt_top (m - 2))
        open_pos := fun U hU ⟨p, hp⟩ ↦ by
          obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU p hp
          refine (lt_of_lt_of_le ?_ (measure_mono
            ((closedBall_subset_ball (half_lt_self hr)).trans hball))).ne'
          rw [hm_eq, hausdorffMeasure_closedBall_eq (by positivity) p (half_pos hr)]
          exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 (by positivity)).ne'
            (hausdorffMeasure_closedBall_pos (m - 2)).ne' }
    exact e_add.isAddHaarMeasure_map _

private lemma map_subtype_hausdorffMeasure (V : Submodule ℝ (ParabolicSpace n)) (s : ℝ)
    (hs : 0 ≤ s) :
    (μH[s] : Measure V).map (Subtype.val : V → ParabolicSpace n) =
      μH[s].restrict (V : Set (ParabolicSpace n)) := by
  rw [isometry_subtype_coe.map_hausdorffMeasure (Or.inl hs), Subtype.range_coe]

/-- Exact value of $\mathcal{H}^m(V \cap B(0, 1))$ on horizontal $m$-planes: $2^m$. -/
theorem hausdorffMeasure_inter_unitBall_of_isHorizontalPlane
    {V : Submodule ℝ (ParabolicSpace n)} (hV : IsHorizontalPlane n m V) :
    μH[(m : ℝ)] ((V : Set (ParabolicSpace n)) ∩ closedBall 0 1) = (2 : ℝ≥0∞) ^ m := by
  let e := horizontalIsometryEquiv hV
  have he0 : e 0 = 0 := (horizontalLinearEquiv hV).map_zero
  have hpre : (Subtype.val : V → ParabolicSpace n) ⁻¹' closedBall 0 1 = e ⁻¹' closedBall 0 1 := by
    ext p; simp only [mem_preimage, mem_closedBall]
    change dist p.1 (0 : V).1 ≤ 1 ↔ dist (e p) 0 ≤ 1
    rw [← Subtype.dist_eq p 0, ← e.isometry.dist_eq p 0, he0]
  have hisoV : Isometry (Subtype.val : V → ParabolicSpace n) :=
    Isometry.of_dist_eq fun u v ↦ Subtype.dist_eq u v
  have h1 := hisoV.hausdorffMeasure_preimage
    (d := (m : ℝ)) (Or.inl (Nat.cast_nonneg m)) (closedBall (0 : ParabolicSpace n) 1)
  rw [Subtype.range_coe, inter_comm] at h1
  rw [← h1, hpre, e.hausdorffMeasure_preimage, hausdorffMeasure_closedBall_euclidean]

/-- Exact value of `planeBallConst V m` for $V \in H(n, m)$: $p(V) = 2^m$. -/
theorem planeBallConst_eq_two_pow {V : Submodule ℝ (ParabolicSpace n)}
    (hV : IsHorizontalPlane n m V) : planeBallConst V m = (2 : ℝ) ^ m := by
  rw [planeBallConst_def, hausdorffMeasure_inter_unitBall_of_isHorizontalPlane hV,
    ENNReal.toReal_pow, ENNReal.toReal_ofNat]

/-- Exact value of $\mathcal{H}^m(V \cap B(0, 1))$ on vertical $m$-planes. -/
theorem hausdorffMeasure_inter_unitBall_of_isVerticalPlane
    {V : Submodule ℝ (ParabolicSpace n)} (hV : IsVerticalPlane n m V) :
    μH[(m : ℝ)] ((V : Set (ParabolicSpace n)) ∩ closedBall 0 1) =
      μH[(m : ℝ)] (closedBall (0 : ParabolicSpace (m - 2)) 1) := by
  let e := verticalIsometryEquiv hV
  have he0 : e 0 = 0 := (verticalLinearEquiv hV).map_zero
  have hpre : (Subtype.val : V → ParabolicSpace n) ⁻¹' closedBall 0 1 = e ⁻¹' closedBall 0 1 := by
    ext p; simp only [mem_preimage, mem_closedBall]
    change dist p.1 (0 : V).1 ≤ 1 ↔ dist (e p) 0 ≤ 1
    rw [← Subtype.dist_eq p 0, ← e.isometry.dist_eq p 0, he0]
  have hisoV : Isometry (Subtype.val : V → ParabolicSpace n) :=
    Isometry.of_dist_eq fun u v ↦ Subtype.dist_eq u v
  have h1 := hisoV.hausdorffMeasure_preimage
    (d := (m : ℝ)) (Or.inl (Nat.cast_nonneg m)) (closedBall (0 : ParabolicSpace n) 1)
  rw [Subtype.range_coe, inter_comm] at h1
  rw [← h1, hpre, e.hausdorffMeasure_preimage]

/-- For $V \in V(n, m)$, $p(V) = v(m)$. -/
theorem planeBallConst_eq_verticalBallConst {V : Submodule ℝ (ParabolicSpace n)}
    (hV : IsVerticalPlane n m V) : planeBallConst V m = verticalBallConst m := by
  rw [planeBallConst_def, verticalBallConst_def,
    hausdorffMeasure_inter_unitBall_of_isVerticalPlane hV]

/-- Universal bounds $1 \le v(m) \le 2^m$ for $m \ge 2$ (`\label{LebH}`). -/
theorem verticalBallConst_bounds (hm2 : 2 ≤ m) :
    1 ≤ verticalBallConst m ∧ verticalBallConst m ≤ (2 : ℝ) ^ m := by
  have hm_eq : (m : ℝ) = ((m - 2 : ℕ) : ℝ) + 2 := by exact_mod_cast (by omega)
  let A : Set (ParabolicSpace (m - 2)) := closedBall 0 2
  have hAfin : μH[(m : ℝ)] A ≠ ⊤ := by
    rw [hm_eq, hausdorffMeasure_closedBall_eq (by positivity) 0 two_pos]
    exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (hausdorffMeasure_closedBall_lt_top (m - 2))).ne
  have hball_pos : 0 < μH[(m : ℝ)] (ball (0 : ParabolicSpace (m - 2)) 1) := by
    refine lt_of_lt_of_le ?_ (measure_mono (closedBall_subset_ball (by norm_num : (1 / 2 : ℝ) < 1)))
    rw [hm_eq, hausdorffMeasure_closedBall_eq (by positivity) 0 (by positivity)]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 (by positivity)).ne'
      (hausdorffMeasure_closedBall_pos (m - 2)).ne'
  have hae := ae_upperDensity_bounds (Nat.cast_nonneg m) (A := A) measurableSet_closedBall hAfin
  have hexists : ∃ p ∈ ball (0 : ParabolicSpace (m - 2)) 1,
      p ∈ A → ENNReal.ofReal ((2 : ℝ) ^ (-(m : ℝ))) ≤ upperDensity (m : ℝ) A p ∧
        upperDensity (m : ℝ) A p ≤ 1 := by
    by_contra! hnot
    refine hball_pos.ne' (measure_mono_null (fun p hp ↦ ?_) hae)
    change ¬ (p ∈ A → ENNReal.ofReal ((2 : ℝ) ^ (-(m : ℝ))) ≤ upperDensity (m : ℝ) A p ∧
      upperDensity (m : ℝ) A p ≤ 1)
    push Not; exact hnot p hp
  obtain ⟨p, hp_ball, hp_dens⟩ := hexists
  have hpA : p ∈ A := mem_closedBall.2 ((mem_ball.1 hp_ball).le.trans (by norm_num))
  obtain ⟨hlo, hhi⟩ := hp_dens hpA
  have hv_pos : 0 < verticalBallConst m := by
    rw [verticalBallConst_def]
    refine ENNReal.toReal_pos ?_ ?_
    · rw [hm_eq]; exact (hausdorffMeasure_closedBall_pos (m - 2)).ne'
    · rw [hm_eq]; exact (hausdorffMeasure_closedBall_lt_top (m - 2)).ne
  have hd_eq : upperDensity (m : ℝ) A p =
      ENNReal.ofReal ((2 : ℝ) ^ (-(m : ℝ)) * verticalBallConst m) := by
    have hev : ∀ᶠ r : ℝ in 𝓝[>] 0,
        μH[(m : ℝ)] (A ∩ closedBall p r) / ENNReal.ofReal (2 * r) ^ (m : ℝ) =
          ENNReal.ofReal ((2 : ℝ) ^ (-(m : ℝ)) * verticalBallConst m) := by
      have hr_max : 0 < 2 - dist p 0 := sub_pos.2 ((mem_ball.1 hp_ball).trans (by norm_num))
      filter_upwards [Ioo_mem_nhdsGT hr_max] with r ⟨hr0, hr_lt⟩
      have hsub : closedBall p r ⊆ A := fun q hq ↦
        mem_closedBall.2 (by linarith [dist_triangle q p 0, mem_closedBall.1 hq])
      rw [inter_eq_right.2 hsub, hm_eq, hausdorffMeasure_closedBall_eq (by positivity) p hr0,
        ← hm_eq]
      have hv_eq : μH[(m : ℝ)] (closedBall (0 : ParabolicSpace (m - 2)) 1) =
          ENNReal.ofReal (verticalBallConst m) := by
        rw [verticalBallConst_def, ENNReal.ofReal_toReal]
        rw [hm_eq]; exact (hausdorffMeasure_closedBall_lt_top (m - 2)).ne
      have h2r_pos : 0 < (2 * r) ^ (m : ℝ) := Real.rpow_pos_of_pos (by positivity) _
      rw [hv_eq, ENNReal.ofReal_rpow_of_pos (by positivity : 0 < 2 * r),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hr0.le _), ← ENNReal.ofReal_div_of_pos h2r_pos]
      congr 1
      rw [Real.mul_rpow zero_le_two hr0.le, Real.rpow_neg zero_le_two]
      have hr_ne : r ^ (m : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hr0 _).ne'
      have h2_ne : (2 : ℝ) ^ (m : ℝ) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
      field_simp [hr_ne, h2_ne]
    rw [upperDensity_def, Filter.limsup_congr hev, limsup_const]
  rw [hd_eq] at hlo hhi
  have h2m_pos : 0 < (2 : ℝ) ^ (-(m : ℝ)) := by positivity
  constructor
  · have h1 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hlo
    nlinarith [mul_one ((2 : ℝ) ^ (-(m : ℝ)))]
  · rw [← ENNReal.ofReal_one] at hhi
    have h2 := (ENNReal.ofReal_le_ofReal_iff zero_le_one).1 hhi
    have hpow : (2 : ℝ) ^ (m : ℝ) * (2 : ℝ) ^ (-(m : ℝ)) = 1 := by
      rw [← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero]
    have hcast : (2 : ℝ) ^ (m : ℝ) = (2 : ℝ) ^ m := Real.rpow_natCast 2 m
    nlinarith

/-- Positivity and finiteness of $\mathcal{H}^m(V \cap B(0, 1))$ for $V \in P(n, m)$. -/
theorem hausdorffMeasure_inter_unitBall_pos_and_lt_top {V : Submodule ℝ (ParabolicSpace n)}
    (hV : IsHomogeneousPlane n m V) :
    0 < μH[(m : ℝ)] ((V : Set (ParabolicSpace n)) ∩ closedBall 0 1) ∧
      μH[(m : ℝ)] ((V : Set (ParabolicSpace n)) ∩ closedBall 0 1) < ⊤ := by
  rcases hV with hh | hv
  · rw [hausdorffMeasure_inter_unitBall_of_isHorizontalPlane hh]
    exact ⟨ENNReal.pow_pos two_pos m, ENNReal.pow_lt_top ENNReal.ofNat_lt_top⟩
  · rw [hausdorffMeasure_inter_unitBall_of_isVerticalPlane hv]
    have hm_eq : (m : ℝ) = ((m - 2 : ℕ) : ℝ) + 2 := by have := hv.1; exact_mod_cast (by omega)
    rw [hm_eq]; exact hausdorffMeasure_closedBall_pos_and_lt_top (m - 2)

/-- Strict positivity $p(V) > 0$ for every homogeneous plane $V \in P(n, m)$. -/
theorem planeBallConst_pos {V : Submodule ℝ (ParabolicSpace n)}
    (hV : IsHomogeneousPlane n m V) : 0 < planeBallConst V m :=
  ENNReal.toReal_pos (hausdorffMeasure_inter_unitBall_pos_and_lt_top hV).1.ne'
    (hausdorffMeasure_inter_unitBall_pos_and_lt_top hV).2.ne

theorem ofReal_planeBallConst {V : Submodule ℝ (ParabolicSpace n)}
    (hV : IsHomogeneousPlane n m V) :
    ENNReal.ofReal (planeBallConst V m) =
      μH[(m : ℝ)] ((V : Set (ParabolicSpace n)) ∩ closedBall 0 1) :=
  ENNReal.ofReal_toReal (hausdorffMeasure_inter_unitBall_pos_and_lt_top hV).2.ne

private instance instProperSpace_submodule (V : Submodule ℝ (ParabolicSpace n)) :
    ProperSpace V :=
  ProperSpace.of_isClosed (isClosed_submodule V)

/-- Positivity and finiteness of $\mathcal{L}_V(V \cap B(0, 1))$ for every subspace $V$. -/
theorem planeLebesgue_inter_unitBall_pos_and_lt_top (V : Submodule ℝ (ParabolicSpace n)) :
    0 < planeLebesgue V ((V : Set (ParabolicSpace n)) ∩ closedBall 0 1) ∧
      planeLebesgue V ((V : Set (ParabolicSpace n)) ∩ closedBall 0 1) < ⊤ := by
  rw [← map_subtype_subspaceLebesgue V,
    Measure.map_apply measurable_subtype_coe
      ((isClosed_submodule V).measurableSet.inter measurableSet_closedBall)]
  have hpre : (Subtype.val : V → ParabolicSpace n) ⁻¹'
      ((V : Set (ParabolicSpace n)) ∩ closedBall 0 1) = closedBall (0 : V) 1 := by
    ext p; simp [Subtype.dist_eq]
  rw [hpre]
  exact ⟨measure_closedBall_pos (subspaceLebesgue V) 0 one_pos,
    (isCompact_closedBall (0 : V) 1).measure_lt_top⟩

/-- Haar uniqueness on a homogeneous $m$-plane (`\label{LebH}`):
$\mathcal{H}^m \mathbin{\llcorner} V =
\frac{p(V)}{\mathcal{L}_V(V \cap B(0, 1))} \, \mathcal{L}_V$. -/
theorem hausdorffMeasure_restrict_eq_smul_planeLebesgue {V : Submodule ℝ (ParabolicSpace n)}
    (hV : IsHomogeneousPlane n m V) :
    μH[(m : ℝ)].restrict (V : Set (ParabolicSpace n)) =
      ENNReal.ofReal (planeBallConst V m /
        (planeLebesgue V ((V : Set (ParabolicSpace n)) ∩ closedBall 0 1)).toReal) •
        planeLebesgue V := by
  have : (μH[(m : ℝ)] : Measure V).IsAddHaarMeasure :=
    isAddHaarMeasure_hausdorffMeasure_subspace hV
  let c : ℝ≥0 := addHaarScalarFactor (μH[(m : ℝ)] : Measure V) (subspaceLebesgue V)
  have hsmulV : (μH[(m : ℝ)] : Measure V) = c • subspaceLebesgue V :=
    isAddLeftInvariant_eq_smul (μH[(m : ℝ)] : Measure V) (subspaceLebesgue V)
  have hpush : μH[(m : ℝ)].restrict (V : Set (ParabolicSpace n)) =
      (c : ℝ≥0∞) • planeLebesgue V := by
    rw [← map_subtype_hausdorffMeasure V (m : ℝ) (Nat.cast_nonneg m), hsmulV,
      ENNReal.smul_def, Measure.map_smul _ measurable_subtype_coe.aemeasurable,
      map_subtype_subspaceLebesgue]
  have heval := congr($hpush ((V : Set (ParabolicSpace n)) ∩ closedBall 0 1))
  rw [Measure.restrict_apply ((isClosed_submodule V).measurableSet.inter measurableSet_closedBall),
    inter_eq_left.2 inter_subset_left, smul_apply, smul_eq_mul] at heval
  obtain ⟨hLpos, hLtop⟩ := planeLebesgue_inter_unitBall_pos_and_lt_top V
  have hc_eq : (c : ℝ≥0∞) = ENNReal.ofReal (planeBallConst V m /
      (planeLebesgue V ((V : Set (ParabolicSpace n)) ∩ closedBall 0 1)).toReal) := by
    rw [ENNReal.ofReal_div_of_pos (ENNReal.toReal_pos hLpos.ne' hLtop.ne),
      ofReal_planeBallConst hV, ENNReal.ofReal_toReal hLtop.ne, heval,
      ENNReal.mul_div_cancel_right hLpos.ne' hLtop.ne]
  rw [hpush, hc_eq]

/-- Exact ball-measure scaling on a homogeneous $m$-plane (`\label{LebH}`): for $p \in V$ and
$r > 0$, $\mathcal{H}^m(V \cap B(p, r)) = p(V) \, r^m$. -/
theorem hausdorffMeasure_inter_closedBall_eq {V : Submodule ℝ (ParabolicSpace n)}
    (hV : IsHomogeneousPlane n m V) {p : ParabolicSpace n} (hp : p ∈ V) {r : ℝ} (hr : 0 < r) :
    μH[(m : ℝ)] ((V : Set (ParabolicSpace n)) ∩ closedBall p r) =
      ENNReal.ofReal (planeBallConst V m * r ^ m) := by
  have himg : (V : Set (ParabolicSpace n)) ∩ closedBall p r =
      (p + ·) '' (dilate r '' ((V : Set (ParabolicSpace n)) ∩ closedBall 0 1)) := by
    ext q; constructor
    · rintro ⟨hqV, hqB⟩
      exact ⟨q - p, ⟨dilate r⁻¹ (q - p), ⟨hV.dilate_mem r⁻¹ (V.sub_mem hqV hp), by
        rw [mem_closedBall, ParabolicSpace.dist_zero_right, homNorm_dilate (inv_nonneg.2 hr.le)]
        exact (inv_mul_le_iff₀ hr).2 ((mul_one r).symm ▸ mem_closedBall.1 hqB)⟩,
        dilate_inv_cancel_right hr.ne' (q - p)⟩, add_sub_cancel p q⟩
    · rintro ⟨_, ⟨u, ⟨huV, huB⟩, rfl⟩, rfl⟩
      refine ⟨V.add_mem hp (hV.dilate_mem r huV), ?_⟩
      rw [mem_closedBall, dist_eq, add_sub_cancel_left, homNorm_dilate hr.le]
      simpa [mem_closedBall] using mul_le_mul_of_nonneg_left (mem_closedBall.1 huB) hr.le
  have hiso : Isometry (p + · : ParabolicSpace n → ParabolicSpace n) :=
    Isometry.of_dist_eq fun u v ↦ dist_add_left p u v
  rw [himg, hiso.hausdorffMeasure_image (Or.inl (Nat.cast_nonneg m)),
    hausdorffMeasure_image_dilate (Nat.cast_nonneg m) hr, Real.rpow_natCast,
    ← ofReal_planeBallConst hV, ← ENNReal.ofReal_mul (pow_nonneg hr.le m), mul_comm]

private lemma subtype_hausdorffMeasure_closedBall_eq {V : Submodule ℝ (ParabolicSpace n)}
    (hV : IsHomogeneousPlane n m V) (q : V) {r : ℝ} (hr : 0 < r) :
    (μH[(m : ℝ)] : Measure V) (closedBall q r) = ENNReal.ofReal (planeBallConst V m * r ^ m) := by
  have hpre : closedBall q r = (Subtype.val : V → ParabolicSpace n) ⁻¹' closedBall q.1 r := by
    ext u; simp [Subtype.dist_eq]
  rw [hpre, isometry_subtype_coe.hausdorffMeasure_preimage (Or.inl (Nat.cast_nonneg m)),
    Subtype.range_coe, inter_comm, hausdorffMeasure_inter_closedBall_eq hV q.2 hr]

private lemma isUnifLocDoublingMeasure_subtype_hausdorffMeasure
    {V : Submodule ℝ (ParabolicSpace n)} (hV : IsHomogeneousPlane n m V) :
    IsUnifLocDoublingMeasure (μH[(m : ℝ)] : Measure V) := by
  refine ⟨⟨(2 : ℝ≥0) ^ m, Filter.eventually_of_mem self_mem_nhdsWithin fun r (hr : 0 < r) x ↦ ?_⟩⟩
  rw [subtype_hausdorffMeasure_closedBall_eq hV x (by positivity : 0 < 2 * r),
    subtype_hausdorffMeasure_closedBall_eq hV x hr]
  have halg : planeBallConst V m * (2 * r) ^ m =
      (2 : ℝ) ^ m * (planeBallConst V m * r ^ m) := by ring
  have hp_pos := planeBallConst_pos hV
  rw [halg, ENNReal.ofReal_mul (by positivity), ENNReal.coe_pow, ENNReal.coe_ofNat,
    ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]

/-- **Parabolic density theorem on homogeneous planes** (`\label{Lebdens}`): if $V \in P(n, m)$ and
$A \subseteq V$ is an arbitrary subset (with no measurability or finiteness assumption), then
$\Theta^m(A, p) = 2^{-m} p(V)$ for $\mathcal{H}^m$-almost all $p \in A$. -/
theorem ae_hasParabolicDensity_of_subset_plane {V : Submodule ℝ (ParabolicSpace n)}
    (hV : IsHomogeneousPlane n m V) {A : Set (ParabolicSpace n)}
    (hAV : A ⊆ (V : Set (ParabolicSpace n))) :
    ∀ᵐ p ∂μH[(m : ℝ)], p ∈ A →
      HasParabolicDensity (m : ℝ) A p
        (ENNReal.ofReal ((2 : ℝ) ^ (-(m : ℝ)) * planeBallConst V m)) := by
  let μV : Measure V := μH[(m : ℝ)]
  have : μV.IsAddHaarMeasure := isAddHaarMeasure_hausdorffMeasure_subspace hV
  have : IsUnifLocDoublingMeasure μV := isUnifLocDoublingMeasure_subtype_hausdorffMeasure hV
  let S : Set V := Subtype.val ⁻¹' A
  let c₀ : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ (-(m : ℝ)) * planeBallConst V m)
  let BadV : Set V := {q : V | q ∈ S ∧ ¬ HasParabolicDensity (m : ℝ) A q.1 c₀}
  have hBad_eq : {p : ParabolicSpace n | ¬ (p ∈ A → HasParabolicDensity (m : ℝ) A p c₀)} =
      Subtype.val '' BadV := by
    ext p; simp only [not_imp, mem_ofPred_eq, mem_image, BadV, S, mem_preimage]
    exact ⟨fun ⟨hpA, hnot⟩ ↦ ⟨⟨p, hAV hpA⟩, ⟨hpA, hnot⟩, rfl⟩,
      fun ⟨q, ⟨hqS, hnot⟩, hqp⟩ ↦ hqp ▸ ⟨hqS, hnot⟩⟩
  rw [ae_iff, hBad_eq, isometry_subtype_coe.hausdorffMeasure_image (Or.inl (Nat.cast_nonneg m))]
  have haeV := IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div (μ := μV) S 1
  have hae_dens : ∀ᵐ q ∂μV.restrict S, HasParabolicDensity (m : ℝ) A q.1 c₀ := by
    filter_upwards [haeV] with q hq
    have hev_mem : ∀ᶠ r : ℝ in 𝓝[>] 0, q ∈ closedBall q (1 * r) := by
      filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      exact mem_closedBall_self (by positivity)
    have htend1 : Tendsto (fun r : ℝ ↦ μV (S ∩ closedBall q r) / μV (closedBall q r))
        (𝓝[>] 0) (𝓝 1) := hq (fun _ ↦ q) _root_.id tendsto_id hev_mem
    have hc₀_fin : c₀ ≠ ⊤ := ENNReal.ofReal_ne_top
    have hp_pos := planeBallConst_pos hV
    have hc₀_pos : c₀ ≠ 0 :=
      (ENNReal.ofReal_pos.2 (mul_pos (by positivity) hp_pos)).ne'
    have htend_mul := ENNReal.Tendsto.mul_const htend1 (Or.inr hc₀_fin)
    rw [one_mul] at htend_mul
    refine htend_mul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    have hpre_inter : (Subtype.val : V → ParabolicSpace n) ⁻¹' (A ∩ closedBall q.1 r) =
        S ∩ closedBall q r := by ext u; simp [S, Subtype.dist_eq]
    have hnum : μV (S ∩ closedBall q r) = μH[(m : ℝ)] (A ∩ closedBall q.1 r) := by
      rw [← hpre_inter, isometry_subtype_coe.hausdorffMeasure_preimage
        (Or.inl (Nat.cast_nonneg m)), Subtype.range_coe,
        inter_eq_left.2 (inter_subset_left.trans hAV)]
    have hden_ball : μV (closedBall q r) = c₀ * ENNReal.ofReal (2 * r) ^ (m : ℝ) := by
      rw [subtype_hausdorffMeasure_closedBall_eq hV q hr,
        ENNReal.ofReal_rpow_of_pos (by positivity : 0 < 2 * r), Real.rpow_natCast,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [Real.rpow_neg zero_le_two, Real.rpow_natCast, mul_pow]
      have h2_ne : (2 : ℝ) ^ m ≠ 0 := pow_ne_zero m two_ne_zero
      field_simp [h2_ne]
    rw [hnum, hden_ball, div_eq_mul_inv, ENNReal.mul_inv (Or.inl hc₀_pos) (Or.inl hc₀_fin),
      div_eq_mul_inv]
    have hcomm : c₀⁻¹ * (ENNReal.ofReal (2 * r) ^ (m : ℝ))⁻¹ * c₀ =
        (ENNReal.ofReal (2 * r) ^ (m : ℝ))⁻¹ * (c₀⁻¹ * c₀) := by ring
    rw [mul_assoc, hcomm, ENNReal.inv_mul_cancel hc₀_pos hc₀_fin, mul_one]
  have hrestrict_zero : (μV.restrict S) {q : V | ¬ HasParabolicDensity (m : ℝ) A q.1 c₀} = 0 :=
    ae_iff.1 hae_dens
  let N : Set V := toMeasurable (μV.restrict S) {q : V | ¬ HasParabolicDensity (m : ℝ) A q.1 c₀}
  have hN0 : μV (N ∩ S) = 0 := by
    rw [← Measure.restrict_apply (measurableSet_toMeasurable _ _), measure_toMeasurable,
      hrestrict_zero]
  refine measure_mono_null (fun q hq ↦ ?_) hN0
  exact ⟨subset_toMeasurable _ _ hq.2, hq.1⟩

/-- Value of `density (m : ℝ) A p` at $\mathcal{H}^m$-almost every $p \in A$ when $A \subseteq V$
for $V \in P(n, m)$. -/
theorem ae_density_eq_of_subset_plane {V : Submodule ℝ (ParabolicSpace n)}
    (hV : IsHomogeneousPlane n m V) {A : Set (ParabolicSpace n)}
    (hAV : A ⊆ (V : Set (ParabolicSpace n))) :
    ∀ᵐ p ∂μH[(m : ℝ)], p ∈ A →
      density (m : ℝ) A p = ENNReal.ofReal ((2 : ℝ) ^ (-(m : ℝ)) * planeBallConst V m) := by
  filter_upwards [ae_hasParabolicDensity_of_subset_plane hV hAV] with p hp hpA
  exact (hp hpA).density_eq

/-- A measure $\mu$ on $\mathbb{P}^n$ is *$m$-flat* if $\mu = c \, \mathcal{H}^m \mathbin{\llcorner}
V$ for some $V \in P(n, m)$ and $0 < c < \infty$. -/
def IsFlatMeasure (n m : ℕ) (μ : Measure (ParabolicSpace n)) : Prop :=
  ∃ V : Submodule ℝ (ParabolicSpace n), IsHomogeneousPlane n m V ∧
    ∃ c : ℝ≥0, 0 < c ∧ μ = c • μH[(m : ℝ)].restrict (V : Set (ParabolicSpace n))
/-- A measure $\mu$ on $\mathbb{P}^n$ is *horizontal $m$-flat* if
$\mu = c \, \mathcal{H}^m \mathbin{\llcorner} V$ for some $V \in H(n, m)$ and $0 < c < \infty$. -/
def IsHorizontalFlatMeasure (n m : ℕ) (μ : Measure (ParabolicSpace n)) : Prop :=
  ∃ V : Submodule ℝ (ParabolicSpace n), IsHorizontalPlane n m V ∧
    ∃ c : ℝ≥0, 0 < c ∧ μ = c • μH[(m : ℝ)].restrict (V : Set (ParabolicSpace n))
/-- A measure $\mu$ on $\mathbb{P}^n$ is *vertical $m$-flat* if
$\mu = c \, \mathcal{H}^m \mathbin{\llcorner} V$ for some $V \in V(n, m)$ and $0 < c < \infty$. -/
def IsVerticalFlatMeasure (n m : ℕ) (μ : Measure (ParabolicSpace n)) : Prop :=
  ∃ V : Submodule ℝ (ParabolicSpace n), IsVerticalPlane n m V ∧
    ∃ c : ℝ≥0, 0 < c ∧ μ = c • μH[(m : ℝ)].restrict (V : Set (ParabolicSpace n))

theorem isFlatMeasure_def (n m : ℕ) (μ : Measure (ParabolicSpace n)) :
    IsFlatMeasure n m μ = (∃ V : Submodule ℝ (ParabolicSpace n), IsHomogeneousPlane n m V ∧
      ∃ c : ℝ≥0, 0 < c ∧ μ = c • μH[(m : ℝ)].restrict (V : Set (ParabolicSpace n))) := rfl
theorem isHorizontalFlatMeasure_def (n m : ℕ) (μ : Measure (ParabolicSpace n)) :
    IsHorizontalFlatMeasure n m μ =
      (∃ V : Submodule ℝ (ParabolicSpace n), IsHorizontalPlane n m V ∧
        ∃ c : ℝ≥0, 0 < c ∧ μ = c • μH[(m : ℝ)].restrict (V : Set (ParabolicSpace n))) := rfl
theorem isVerticalFlatMeasure_def (n m : ℕ) (μ : Measure (ParabolicSpace n)) :
    IsVerticalFlatMeasure n m μ = (∃ V : Submodule ℝ (ParabolicSpace n), IsVerticalPlane n m V ∧
      ∃ c : ℝ≥0, 0 < c ∧ μ = c • μH[(m : ℝ)].restrict (V : Set (ParabolicSpace n))) := rfl

@[simp, grind =] theorem isFlatMeasure_iff {μ : Measure (ParabolicSpace n)} :
    IsFlatMeasure n m μ ↔ ∃ V : Submodule ℝ (ParabolicSpace n), IsHomogeneousPlane n m V ∧
      ∃ c : ℝ≥0, 0 < c ∧ μ = c • μH[(m : ℝ)].restrict (V : Set (ParabolicSpace n)) := Iff.rfl
@[simp, grind =] theorem isHorizontalFlatMeasure_iff {μ : Measure (ParabolicSpace n)} :
    IsHorizontalFlatMeasure n m μ ↔ ∃ V : Submodule ℝ (ParabolicSpace n), IsHorizontalPlane n m V ∧
      ∃ c : ℝ≥0, 0 < c ∧ μ = c • μH[(m : ℝ)].restrict (V : Set (ParabolicSpace n)) := Iff.rfl
@[simp, grind =] theorem isVerticalFlatMeasure_iff {μ : Measure (ParabolicSpace n)} :
    IsVerticalFlatMeasure n m μ ↔ ∃ V : Submodule ℝ (ParabolicSpace n), IsVerticalPlane n m V ∧
      ∃ c : ℝ≥0, 0 < c ∧ μ = c • μH[(m : ℝ)].restrict (V : Set (ParabolicSpace n)) := Iff.rfl

/-- A measure is $m$-flat if and only if it is horizontal $m$-flat or vertical $m$-flat. -/
theorem isFlatMeasure_iff_or {μ : Measure (ParabolicSpace n)} :
    IsFlatMeasure n m μ ↔ IsHorizontalFlatMeasure n m μ ∨ IsVerticalFlatMeasure n m μ := by
  constructor
  · rintro ⟨V, hh | hv, c, hc, hμ⟩
    · exact Or.inl ⟨V, hh, c, hc, hμ⟩
    · exact Or.inr ⟨V, hv, c, hc, hμ⟩
  · rintro (⟨V, hh, c, hc, hμ⟩ | ⟨V, hv, c, hc, hμ⟩)
    · exact ⟨V, Or.inl hh, c, hc, hμ⟩
    · exact ⟨V, Or.inr hv, c, hc, hμ⟩

end PlaneMeasures

end ParabolicSpace

end Papers.arxiv_2103_16401
