module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jayadev S. Athreya, David Aulicino, Harry
   Richman, "Counting Tripods on the Torus", arXiv:2111.01891v1,
   https://arxiv.org/abs/2111.01891, DOI: https://doi.org/10.1007/s40598-022-00216-z. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.FermatTorricelli.Complex
public import Mathlib.Analysis.Normed.Group.Quotient
public import TauCeti.Algebra.Module.ZLattice.Quotient

/-!
# Core Definitions for Tripods on Flat Tori

This module defines the fundamental carrier objects for *Counting Tripods on the Torus*
(`arXiv:2111.01891v1`, `\label{sec:intro}`, `\label{def:tripod}`):

* **Flat tori**: `Papers.arxiv_2111_01891.TorusTripod.FlatTorus`,
  `Papers.arxiv_2111_01891.TorusTripod.torusMk`, and local ball-isometry properties.
* **Metric tripod graphs**: `Papers.arxiv_2111_01891.TorusTripod.tripodLegVec`,
  `Papers.arxiv_2111_01891.TorusTripod.metricTripodGraph`, and
  `Papers.arxiv_2111_01891.TorusTripod.metricTripodEndpoint`.
* **Immersed and geometric tripods**:
  `Papers.arxiv_2111_01891.TorusTripod.ImmersedTripod`,
  `Papers.arxiv_2111_01891.TorusTripod.TripodEquiv`,
  `Papers.arxiv_2111_01891.TorusTripod.tripodEquivSetoid`, and
  `Papers.arxiv_2111_01891.TorusTripod`.

## Source correspondence

Formalizes `\label{sec:intro}` and `\label{def:tripod}` of
`Tripods_on_the_Torus_v7.tex` (`arXiv:2111.01891v1`).

## Source notes

None.
-/

public section

open scoped EuclideanGeometry RealInnerProductSpace Real ComplexConjugate Topology

namespace Papers.arxiv_2111_01891

namespace TorusTripod

open EuclideanGeometry

section FlatTorus

/-- The flat torus `ℂ ⧸ Λ` attached to a `ℤ`-submodule `Λ : Submodule ℤ ℂ`. -/
abbrev FlatTorus (Λ : Submodule ℤ ℂ) : Type := ℂ ⧸ Λ.toAddSubgroup

/-- When `Λ` has discrete topology, `Λ.toAddSubgroup` is closed in `ℂ`. -/
theorem isClosed_toAddSubgroup (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ] :
    IsClosed (Λ.toAddSubgroup : Set ℂ) :=
  let _ : DiscreteTopology Λ.toAddSubgroup := (inferInstance : DiscreteTopology Λ)
  AddSubgroup.isClosed_of_discreteTopology

/-- The canonical quotient projection `ℂ →+ FlatTorus Λ`. -/
@[expose] def torusMk (Λ : Submodule ℤ ℂ) : ℂ →+ FlatTorus Λ :=
  QuotientAddGroup.mk' Λ.toAddSubgroup

/-- Definitional formula for `TorusTripod.torusMk`. -/
theorem torusMk_def (Λ : Submodule ℤ ℂ) : torusMk Λ = QuotientAddGroup.mk' Λ.toAddSubgroup := rfl

/-- Evaluation of `TorusTripod.torusMk` at `z : ℂ`. -/
@[simp, grind =] theorem torusMk_apply (Λ : Submodule ℤ ℂ) (z : ℂ) :
    torusMk Λ z = QuotientAddGroup.mk z := rfl

/-- `torusMk Λ` is surjective. -/
theorem torusMk_surjective (Λ : Submodule ℤ ℂ) : Function.Surjective (torusMk Λ) :=
  QuotientAddGroup.mk_surjective

/-- Two complex numbers have the same image under `torusMk Λ` iff their difference lies in `Λ`. -/
@[grind =] theorem torusMk_eq_iff {Λ : Submodule ℤ ℂ} {z w : ℂ} :
    torusMk Λ z = torusMk Λ w ↔ z - w ∈ Λ := by
  rw [torusMk_apply, torusMk_apply, QuotientAddGroup.eq, Submodule.mem_toAddSubgroup,
    ← Λ.neg_mem_iff, neg_add_rev, neg_neg, add_comm, sub_eq_add_neg]

/-- An element maps to `0` under `torusMk Λ` iff it lies in `Λ`. -/
@[grind =] theorem torusMk_eq_zero_iff {Λ : Submodule ℤ ℂ} {z : ℂ} :
    torusMk Λ z = 0 ↔ z ∈ Λ := by rw [← map_zero (torusMk Λ), torusMk_eq_iff, sub_zero]

/-- Continuity of `torusMk Λ`. -/
theorem continuous_torusMk (Λ : Submodule ℤ ℂ) : Continuous (torusMk Λ) :=
  QuotientAddGroup.continuous_mk

/-- The norm of `torusMk Λ z` is at most `‖z‖`. -/
theorem norm_torusMk_le (Λ : Submodule ℤ ℂ) (z : ℂ) : ‖torusMk Λ z‖ ≤ ‖z‖ :=
  QuotientAddGroup.norm_mk_le_norm

/-- `torusMk Λ` is `1`-Lipschitz (distance non-increasing). -/
theorem dist_torusMk_le (Λ : Submodule ℤ ℂ) (z w : ℂ) :
    dist (torusMk Λ z) (torusMk Λ w) ≤ dist z w := by
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]; exact norm_torusMk_le Λ (z - w)

/-- If `∀ v ∈ Λ, v ≠ 0 → r₀ ≤ ‖v‖`, `torusMk Λ` is injective on balls of radius `r₀ / 2`. -/
theorem injOn_torusMk_ball {Λ : Submodule ℤ ℂ} {r₀ : ℝ}
    (hr₀ : ∀ v ∈ Λ, v ≠ 0 → r₀ ≤ ‖v‖) (z₀ : ℂ) :
    Set.InjOn (torusMk Λ) (Metric.ball z₀ (r₀ / 2)) := fun x hx y hy hxy ↦ by
  rw [Metric.mem_ball] at hx hy; by_contra hne
  have hle := hr₀ (x - y) (torusMk_eq_iff.mp hxy) (sub_ne_zero.mpr hne)
  rw [← dist_eq_norm] at hle; linarith [dist_triangle x z₀ y, dist_comm z₀ y]

/-- If `∀ v ∈ Λ, v ≠ 0 → r₀ ≤ ‖v‖`, `torusMk Λ` is an isometry on balls of radius `r₀ / 4`. -/
theorem isometryOn_torusMk_ball {Λ : Submodule ℤ ℂ} [DiscreteTopology Λ] {r₀ : ℝ}
    (hr₀ : ∀ v ∈ Λ, v ≠ 0 → r₀ ≤ ‖v‖) (z₀ : ℂ) :
    Isometry ((Metric.ball z₀ (r₀ / 4)).domRestrict (torusMk Λ)) := by
  refine Isometry.of_dist_eq fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ le_antisymm (dist_torusMk_le Λ x y) ?_
  rw [Metric.mem_ball] at hx hy
  have hxy_lt : ‖x - y‖ < r₀ / 2 := by
    rw [← dist_eq_norm]; linarith [dist_triangle x z₀ y, dist_comm z₀ y]
  rw [Subtype.dist_eq, dist_eq_norm, dist_eq_norm, Set.domRestrict_apply, Set.domRestrict_apply,
    ← map_sub, torusMk_apply]
  refine QuotientAddGroup.le_norm_iff.mpr fun m hm ↦ ?_
  by_cases hm0 : m - (x - y) = 0
  · rw [sub_eq_zero.mp hm0]
  · linarith [hr₀ (m - (x - y)) (torusMk_eq_iff.mp hm) hm0, norm_sub_le m (x - y)]

/-- Image of an open ball under `torusMk Λ` is the corresponding open ball in `FlatTorus Λ`. -/
theorem image_ball_torusMk (Λ : Submodule ℤ ℂ) (z₀ : ℂ) (r : ℝ) :
    torusMk Λ '' Metric.ball z₀ r = Metric.ball (torusMk Λ z₀) r := by
  ext y; simp only [Set.mem_image, Metric.mem_ball]
  refine ⟨fun ⟨z, hz, hzx⟩ ↦ hzx ▸ (dist_torusMk_le Λ z z₀).trans_lt hz, fun hy ↦ ?_⟩
  rw [dist_eq_norm] at hy; obtain ⟨d, hd, hdn⟩ := QuotientAddGroup.norm_lt_iff.mp hy
  have hd' : torusMk Λ d = y - torusMk Λ z₀ := hd
  exact ⟨z₀ + d, by simpa [dist_eq_norm] using hdn, by rw [map_add, hd', add_sub_cancel]⟩

/-- Compactness of `FlatTorus Λ` for any discrete full lattice `Λ`. -/
theorem compactSpace_flatTorus (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    CompactSpace (FlatTorus Λ) := inferInstance

end FlatTorus

section MetricTripodGraph

/-- The three unit direction vectors `(1, e^{2πi/3}, e^{4πi/3})` of a standard tripod in `ℂ`. -/
@[expose] noncomputable def tripodLegVec (i : Fin 3) : ℂ :=
  match i with | 0 => 1 | 1 => torricelliRoot ^ 2 | 2 => (starRingEnd ℂ torricelliRoot) ^ 2

/-- Definitional formula for `TorusTripod.tripodLegVec`. -/
theorem tripodLegVec_def (i : Fin 3) : tripodLegVec i =
    match i with | 0 => 1 | 1 => torricelliRoot ^ 2 | 2 => (starRingEnd ℂ torricelliRoot) ^ 2 := rfl

@[simp] theorem tripodLegVec_zero : tripodLegVec 0 = 1 := rfl
@[simp] theorem tripodLegVec_one : tripodLegVec 1 = torricelliRoot ^ 2 := rfl
@[simp] theorem tripodLegVec_two : tripodLegVec 2 = (starRingEnd ℂ torricelliRoot) ^ 2 := rfl

/-- Each tripod leg vector has unit norm. -/
@[simp] theorem norm_tripodLegVec (i : Fin 3) : ‖tripodLegVec i‖ = 1 := by
  fin_cases i <;> simp [norm_torricelliRoot]

/-- Each tripod leg vector is nonzero. -/
theorem tripodLegVec_ne_zero (i : Fin 3) : tripodLegVec i ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_tripodLegVec]; exact one_ne_zero

/-- The three tripod leg vectors sum to zero. -/
theorem tripodLegVec_sum : ∑ i : Fin 3, tripodLegVec i = 0 := by
  rw [Fin.sum_univ_three, tripodLegVec_zero, tripodLegVec_one, tripodLegVec_two,
    torricelliRoot_sq, conj_torricelliRoot_sq]; linear_combination -torricelliRoot_add_conj

/-- Distinct tripod leg vectors have real inner product `-1 / 2`. -/
theorem inner_tripodLegVec_eq_neg_half {i j : Fin 3} (hij : i ≠ j) :
    ⟪tripodLegVec i, tripodLegVec j⟫ = -(1 / 2) := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by positivity)
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij |
    (rw [Complex.inner]; simp only [Fin.mk_one, Fin.isValue, tripodLegVec_one, torricelliRoot_sq,
      Fin.reduceFinMk, tripodLegVec_two, conj_torricelliRoot_sq, tripodLegVec_zero, map_neg,
      map_one, mul_neg, neg_mul, neg_neg, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      torricelliRoot_re, torricelliRoot_im, mul_one]
     first | (norm_num; done) | (rw [show √3 / 2 * (√3 / 2) = √3 ^ 2 / 4 by ring, h3]; norm_num))

/-- Distinct tripod leg vectors meet at angle `2π / 3`. -/
theorem angle_tripodLegVec_eq {i j : Fin 3} (hij : i ≠ j) :
    InnerProductGeometry.angle (tripodLegVec i) (tripodLegVec j) = 2 * π / 3 := by
  refine Real.strictAntiOn_cos.injOn
    ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩
    ⟨by positivity, by linarith [Real.pi_pos]⟩ ?_
  rw [InnerProductGeometry.cos_angle, norm_tripodLegVec, norm_tripodLegVec, mul_one, div_one,
    inner_tripodLegVec_eq_neg_half hij, show (2 * π / 3 : ℝ) = π - π / 3 by ring,
    Real.cos_pi_sub, Real.cos_pi_div_three]

/-- The metric tripod graph `G(ℓ₀, ℓ₁, ℓ₂) ⊂ ℂ` with leg lengths `ℓ : Fin 3 → ℝ`. -/
@[expose] noncomputable def metricTripodGraph (ℓ : Fin 3 → ℝ) : Set ℂ :=
  ⋃ i : Fin 3, (fun t : ℝ ↦ (t : ℂ) * tripodLegVec i) '' Set.Icc 0 (ℓ i)

/-- The `i`-th outer endpoint `(ℓ i) * tripodLegVec i` of `metricTripodGraph ℓ`. -/
@[expose] noncomputable def metricTripodEndpoint (ℓ : Fin 3 → ℝ) (i : Fin 3) : ℂ :=
  (ℓ i : ℂ) * tripodLegVec i

/-- Definitional formula for `TorusTripod.metricTripodGraph`. -/
theorem metricTripodGraph_def (ℓ : Fin 3 → ℝ) : metricTripodGraph ℓ =
    ⋃ i : Fin 3, (fun t : ℝ ↦ (t : ℂ) * tripodLegVec i) '' Set.Icc 0 (ℓ i) := rfl

/-- Definitional formula for `TorusTripod.metricTripodEndpoint`. -/
theorem metricTripodEndpoint_def (ℓ : Fin 3 → ℝ) (i : Fin 3) :
    metricTripodEndpoint ℓ i = (ℓ i : ℂ) * tripodLegVec i := rfl

/-- Membership characterization for `metricTripodGraph`. -/
@[simp, grind =] theorem mem_metricTripodGraph_iff {ℓ : Fin 3 → ℝ} {z : ℂ} :
    z ∈ metricTripodGraph ℓ ↔
      ∃ i : Fin 3, ∃ t ∈ Set.Icc 0 (ℓ i), z = (t : ℂ) * tripodLegVec i := by
  simp only [metricTripodGraph_def, Set.mem_iUnion, Set.mem_image, eq_comm]

/-- `0` belongs to `metricTripodGraph ℓ` whenever `0 ≤ ℓ i` for all `i`. -/
theorem zero_mem_metricTripodGraph {ℓ : Fin 3 → ℝ} (hℓ : ∀ i, 0 ≤ ℓ i) :
    (0 : ℂ) ∈ metricTripodGraph ℓ := mem_metricTripodGraph_iff.mpr ⟨0, 0, ⟨le_rfl, hℓ 0⟩, by simp⟩

/-- Each outer endpoint lies in `metricTripodGraph ℓ` whenever `0 ≤ ℓ i`. -/
theorem metricTripodEndpoint_mem_metricTripodGraph {ℓ : Fin 3 → ℝ} {i : Fin 3} (hℓ : 0 ≤ ℓ i) :
    metricTripodEndpoint ℓ i ∈ metricTripodGraph ℓ :=
  mem_metricTripodGraph_iff.mpr ⟨i, ℓ i, ⟨hℓ, le_rfl⟩, rfl⟩

/-- Two nonnegative points on tripod legs coincide iff their radial parameter agrees and either it
is zero or they lie on the same leg. -/
theorem smul_tripodLegVec_eq_iff {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) {i j : Fin 3} :
    (s : ℂ) * tripodLegVec i = (t : ℂ) * tripodLegVec j ↔ s = t ∧ (s = 0 ∨ i = j) := by
  refine ⟨fun heq ↦ ?_, by rintro ⟨rfl, rfl | rfl⟩ <;> simp⟩
  have hnorm := congrArg norm heq
  simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs, Real.norm_of_nonneg ht,
    norm_tripodLegVec, mul_one] at hnorm
  refine ⟨hnorm, ?_⟩
  by_cases hs0 : s = 0
  · exact Or.inl hs0
  · right
    have hvec := mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hs0) (by simpa [hnorm] using heq)
    by_contra hij; have hin := inner_tripodLegVec_eq_neg_half hij
    rw [hvec, real_inner_self_eq_norm_sq, norm_tripodLegVec, one_pow] at hin; norm_num at hin

/-- Compactness of `metricTripodGraph ℓ`. -/
theorem metricTripodGraph_isCompact (ℓ : Fin 3 → ℝ) : IsCompact (metricTripodGraph ℓ) := by
  rw [metricTripodGraph_def]; exact isCompact_iUnion fun i ↦ isCompact_Icc.image (by fun_prop)

/-- Connectedness of `metricTripodGraph ℓ` when all leg lengths are nonnegative. -/
theorem metricTripodGraph_isConnected {ℓ : Fin 3 → ℝ} (hℓ : ∀ i, 0 ≤ ℓ i) :
    IsConnected (metricTripodGraph ℓ) := ⟨⟨0, zero_mem_metricTripodGraph hℓ⟩, by
  rw [metricTripodGraph_def]
  exact isPreconnected_iUnion ⟨0, Set.mem_iInter.mpr fun j ↦ ⟨0, ⟨le_rfl, hℓ j⟩, by simp⟩⟩
    fun i ↦ (isPreconnected_Icc (a := 0) (b := ℓ i)).image _ (by fun_prop)⟩

/-- Locally isometric immersed tripod in `FlatTorus Λ`. -/
structure ImmersedTripod (Λ : Submodule ℤ ℂ) where
  /-- The three positive leg lengths `(ℓ₀, ℓ₁, ℓ₂)`. -/
  lengths : Fin 3 → ℝ
  /-- All three leg lengths are strictly positive. -/
  lengths_pos : ∀ i, 0 < lengths i
  /-- The local isometric immersion into `FlatTorus Λ`. -/
  immersion : metricTripodGraph lengths → FlatTorus Λ
  /-- Local isometry property at every point of `metricTripodGraph lengths`. -/
  isLocalIsometry :
    ∀ x : metricTripodGraph lengths, ∃ r > 0, Isometry ((Metric.ball x r).domRestrict immersion)
  /-- Each outer endpoint maps to `0 ∈ FlatTorus Λ`. -/
  endpoints_map_zero : ∀ i, immersion ⟨metricTripodEndpoint lengths i,
    metricTripodEndpoint_mem_metricTripodGraph (lengths_pos i).le⟩ = 0

/-- Equivalence relation on immersed tripods up to origin-preserving isometry of graphs. -/
@[expose] def TripodEquiv {Λ : Submodule ℤ ℂ} (t₁ t₂ : ImmersedTripod Λ) : Prop :=
  ∃ ψ : metricTripodGraph t₁.lengths ≃ᵢ metricTripodGraph t₂.lengths,
    ψ ⟨0, zero_mem_metricTripodGraph (fun i ↦ (t₁.lengths_pos i).le)⟩ =
      ⟨0, zero_mem_metricTripodGraph (fun i ↦ (t₂.lengths_pos i).le)⟩ ∧
    ∀ x, t₂.immersion (ψ x) = t₁.immersion x

/-- Definitional formula for `TorusTripod.TripodEquiv`. -/
theorem tripodEquiv_def {Λ : Submodule ℤ ℂ} (t₁ t₂ : ImmersedTripod Λ) :
    TripodEquiv t₁ t₂ ↔
      ∃ ψ : metricTripodGraph t₁.lengths ≃ᵢ metricTripodGraph t₂.lengths,
        ψ ⟨0, zero_mem_metricTripodGraph (fun i ↦ (t₁.lengths_pos i).le)⟩ =
          ⟨0, zero_mem_metricTripodGraph (fun i ↦ (t₂.lengths_pos i).le)⟩ ∧
        ∀ x, t₂.immersion (ψ x) = t₁.immersion x := Iff.rfl

/-- `TripodEquiv` is an equivalence relation. -/
theorem equivalence_tripodEquiv (Λ : Submodule ℤ ℂ) : Equivalence (TripodEquiv (Λ := Λ)) where
  refl _ := ⟨IsometryEquiv.refl _, rfl, fun _ ↦ rfl⟩
  symm := by rintro _ _ ⟨ψ, h0, himm⟩; exact ⟨ψ.symm, ψ.symm_apply_eq.mpr h0.symm,
    fun y ↦ by simpa using (himm (ψ.symm y)).symm⟩
  trans := by rintro _ _ _ ⟨ψ₁, h0₁, himm₁⟩ ⟨ψ₂, h0₂, himm₂⟩; exact ⟨ψ₁.trans ψ₂,
    by simp [h0₁, h0₂], fun x ↦ by simp [himm₂, himm₁]⟩

/-- Setoid induced by `TripodEquiv`. -/
@[expose] def tripodEquivSetoid (Λ : Submodule ℤ ℂ) : Setoid (ImmersedTripod Λ) where
  r := TripodEquiv
  iseqv := equivalence_tripodEquiv Λ

end MetricTripodGraph

end TorusTripod

/-- Geometric tripods on `FlatTorus Λ`: equivalence classes of immersed tripods modulo
origin-preserving graph isometries. -/
abbrev TorusTripod (Λ : Submodule ℤ ℂ) : Type :=
  Quotient (TorusTripod.tripodEquivSetoid Λ)

end Papers.arxiv_2111_01891
