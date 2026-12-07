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

public import Papers.arxiv_2111_01891.PlanarHexagonTiling

/-!
# Self-Intersection Count on Flat Tori

Formalizes canonical lift coordinates (`canonZ`, `canonW`, `tripodCoord`, `tripodCenter2`,
`canonRep`, `openLegParamEquiv`), embeddedness for index-`1` tripods
(`hasOnlyTransverseSelfIntersections_of_spanningLattice_eq`), the coset bijection
(`LatticeCoset`, `PosCross`, `posCrossEquivSelfInter`), covering-torus pairwise sheet intersection
count (`ncard_coveringSheet_inter_eq_two`), and the `n - 1` self-intersection count
(`finite_selfIntersectionSet`, `ncard_selfIntersectionSet_eq`).

## Source correspondence

Formalizes `\label{sec:triprop}` ("Counting intersections and regions",
`\label{prop:intersections}`, lines 447–511) of
`Tripods_on_the_Torus_v7.tex` (`arXiv:2111.01891v1`).

## Source notes

None.
-/

public section

open scoped EuclideanGeometry RealInnerProductSpace Real ComplexConjugate Topology Pointwise
open EuclideanGeometry

namespace Papers.arxiv_2111_01891

namespace TorusTripod

section IntersectionCounting

/-- First canonical lift endpoint `z` of `⅄`. -/
@[expose] noncomputable def canonZ (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ]
    (⅄ : TorusTripod Λ) : ℂ := (canonicalLiftEquiv Λ ⅄).1.1

/-- Second canonical lift endpoint `w` of `⅄`. -/
@[expose] noncomputable def canonW (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ]
    (⅄ : TorusTripod Λ) : ℂ := (canonicalLiftEquiv Λ ⅄).1.2

/-- Positive orientation `0 < Im(\bar{z} w)` of the canonical lift endpoints. -/
theorem canonImPos (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ] (⅄ : TorusTripod Λ) :
    0 < (starRingEnd ℂ (canonZ Λ ⅄) * canonW Λ ⅄).im := (canonicalLiftEquiv Λ ⅄).2.2.2.1

private lemma canonAng (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ] (⅄ : TorusTripod Λ) :
    AllAnglesLtTwoPiDivThree 0 (canonZ Λ ⅄) (canonW Λ ⅄) := (canonicalLiftEquiv Λ ⅄).2.2.2.2.1

/-- Linear coordinate equivalence `ℂ ≃L[ℝ] (ℝ × ℝ)` sending `canonZ Λ ⅄ ↦ (1, 0)` and
`canonW Λ ⅄ ↦ (0, 1)`. -/
noncomputable def tripodCoord (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ]
    (⅄ : TorusTripod Λ) : ℂ ≃L[ℝ] (ℝ × ℝ) :=
  pairCoordEquiv (canonZ Λ ⅄) (canonW Λ ⅄) (canonImPos Λ ⅄)

/-- Inverse evaluation of `tripodCoord Λ ⅄`. -/
@[simp] theorem tripodCoord_symm_apply (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ]
    (⅄ : TorusTripod Λ) (q : ℝ × ℝ) :
    (tripodCoord Λ ⅄).symm q = q.1 • canonZ Λ ⅄ + q.2 • canonW Λ ⅄ :=
  pairCoordEquiv_symm_apply (canonImPos Λ ⅄) q

/-- Forward evaluation of `tripodCoord Λ ⅄` at `canonZ Λ ⅄`. -/
@[simp] theorem tripodCoord_canonZ (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ]
    (⅄ : TorusTripod Λ) : tripodCoord Λ ⅄ (canonZ Λ ⅄) = (1, 0) :=
  pairCoordEquiv_fst (canonImPos Λ ⅄)

/-- Forward evaluation of `tripodCoord Λ ⅄` at `canonW Λ ⅄`. -/
@[simp] theorem tripodCoord_canonW (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ]
    (⅄ : TorusTripod Λ) : tripodCoord Λ ⅄ (canonW Λ ⅄) = (0, 1) :=
  pairCoordEquiv_snd (canonImPos Λ ⅄)

/-- Coordinates of the Fermat–Torricelli center under `tripodCoord Λ ⅄`. -/
noncomputable def tripodCenter2 (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ]
    (⅄ : TorusTripod Λ) : ℝ × ℝ :=
  tripodCoord Λ ⅄ (torricelliFermatPoint 0 (canonZ Λ ⅄) (canonW Λ ⅄))

/-- Definitional formula for `tripodCenter2`. -/
theorem tripodCenter2_def (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ] (⅄ : TorusTripod Λ) :
    tripodCenter2 Λ ⅄ = tripodCoord Λ ⅄ (torricelliFermatPoint 0 (canonZ Λ ⅄) (canonW Λ ⅄)) := by
  rfl

/-- Strict open-simplex bounds on `tripodCenter2 Λ ⅄`. -/
theorem tripodCenter2_bounds (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ]
    (⅄ : TorusTripod Λ) :
    0 < (tripodCenter2 Λ ⅄).1 ∧ 0 < (tripodCenter2 Λ ⅄).2 ∧
      (tripodCenter2 Λ ⅄).1 + (tripodCenter2 Λ ⅄).2 < 1 :=
  pairCoordEquiv_torricelliFermatPoint_pos (canonImPos Λ ⅄) (canonAng Λ ⅄)

/-- Canonical immersed representative of `⅄`. -/
noncomputable def canonRep (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ]
    (⅄ : TorusTripod Λ) : ImmersedTripod Λ :=
  tripodOfCanonLiftPair Λ (canonicalLiftEquiv Λ ⅄)

/-- Leg lengths of `canonRep Λ ⅄`. -/
theorem canonRep_lengths (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ] (⅄ : TorusTripod Λ) :
    (canonRep Λ ⅄).lengths = canonLengths (canonZ Λ ⅄) (canonW Λ ⅄) :=
  tripodOfCanonLiftPair_lengths Λ (canonicalLiftEquiv Λ ⅄)

/-- Immersion evaluation for `canonRep Λ ⅄`. -/
theorem canonRep_immersion_apply (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ]
    (⅄ : TorusTripod Λ) (x : metricTripodGraph (canonRep Λ ⅄).lengths) :
    (canonRep Λ ⅄).immersion x =
      torusMk Λ (canonPhi (canonZ Λ ⅄) (canonW Λ ⅄) (canonImPos Λ ⅄) x.1) :=
  tripodOfCanonLiftPair_immersion_apply Λ (canonicalLiftEquiv Λ ⅄) x

/-- Quotient image of `canonRep Λ ⅄` equals `⅄`. -/
theorem mk_canonRep (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ] (⅄ : TorusTripod Λ) :
    Quotient.mk (tripodEquivSetoid Λ) (canonRep Λ ⅄) = ⅄ :=
  (canonicalLiftEquiv_symm_apply _).symm.trans ((canonicalLiftEquiv Λ).symm_apply_apply ⅄)

/-- Spanning lattice membership characterization via `tripodCoord Λ ⅄` and `intVec2`. -/
theorem mem_spanningLattice_iff_intVec2 (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ]
    (⅄ : TorusTripod Λ) (x : ℂ) :
    x ∈ spanningLattice Λ ⅄ ↔ ∃ m : ℤ × ℤ, tripodCoord Λ ⅄ x = intVec2 m := by
  rw [spanningLattice_def]; exact mem_span_pair_iff_pairCoordEquiv (canonImPos Λ ⅄) x

/-- Inverse image of `corner2 i` under `tripodCoord Λ ⅄`. -/
theorem tripodCoord_symm_corner2 (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ]
    (⅄ : TorusTripod Λ) (i : Fin 3) :
    (tripodCoord Λ ⅄).symm (corner2 i) =
      match i with | 0 => 0 | 1 => canonZ Λ ⅄ | 2 => canonW Λ ⅄ := by
  apply (tripodCoord Λ ⅄).injective; rw [ContinuousLinearEquiv.apply_symm_apply]
  fin_cases i <;> [exact (map_zero _).symm;
    exact (pairCoordEquiv_fst (canonImPos Λ ⅄)).symm;
    exact (pairCoordEquiv_snd (canonImPos Λ ⅄)).symm]

/-- Affine coordinate formula for `canonPhi` along leg `i` under `tripodCoord`. -/
theorem tripodCoord_canonPhi_leg (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ]
    (⅄ : TorusTripod Λ) (i : Fin 3) (r : ℝ) :
    tripodCoord Λ ⅄ (canonPhi (canonZ Λ ⅄) (canonW Λ ⅄) (canonImPos Λ ⅄)
        (((r * canonLengths (canonZ Λ ⅄) (canonW Λ ⅄) i : ℝ) : ℂ) * tripodLegVec i)) =
      tripodCenter2 Λ ⅄ + r • legVec2 (tripodCenter2 Λ ⅄) i := by
  rw [canonPhi_smul_leg (canonImPos Λ ⅄), map_add, map_smul, map_sub, ← tripodCenter2_def]
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
  · simp [← Prod.zero_eq_mk]
  · simp [tripodCoord_canonZ]
  · simp [tripodCoord_canonW]

private noncomputable def openLegPt (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ] (⅄ : TorusTripod Λ)
    (ir : Fin 3 × Set.Ioo (0 : ℝ) 1) : metricTripodOpenLegs (canonRep Λ ⅄).lengths :=
  let ℓ := (canonRep Λ ⅄).lengths
  have hℓ : ∀ i, 0 < ℓ i := (canonRep Λ ⅄).lengths_pos
  ⟨⟨((ir.2.1 * ℓ ir.1 : ℝ) : ℂ) * tripodLegVec ir.1,
    mem_metricTripodGraph_iff.mpr ⟨ir.1, ir.2.1 * ℓ ir.1, ⟨mul_nonneg ir.2.2.1.le (hℓ ir.1).le,
      by nlinarith [ir.2.2.2, hℓ ir.1]⟩, rfl⟩⟩,
    (mem_metricTripodOpenLegs_iff_exists_Ioo hℓ _).mpr ⟨ir.1, ir.2.1 * ℓ ir.1,
      ⟨mul_pos ir.2.2.1 (hℓ ir.1), by nlinarith [ir.2.2.2, hℓ ir.1]⟩, rfl⟩⟩

/-- Parameterization equivalence between `Fin 3 × Set.Ioo 0 1` and open legs of `canonRep`. -/
noncomputable def openLegParamEquiv (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ]
    (⅄ : TorusTripod Λ) :
    (Fin 3 × Set.Ioo (0 : ℝ) 1) ≃ metricTripodOpenLegs (canonRep Λ ⅄).lengths := by
  have hℓ : ∀ i, 0 < (canonRep Λ ⅄).lengths i := (canonRep Λ ⅄).lengths_pos
  refine Equiv.ofBijective (openLegPt Λ ⅄) ⟨?_, ?_⟩
  · rintro ⟨i₁, r₁, hr₁⟩ ⟨i₂, r₂, hr₂⟩ hEq
    have hval := congrArg (fun z ↦ z.1.1) hEq
    obtain ⟨hs, h0 | rfl⟩ := (smul_tripodLegVec_eq_iff (mul_nonneg hr₁.1.le (hℓ i₁).le)
      (mul_nonneg hr₂.1.le (hℓ i₂).le)).mp hval
    · exfalso; linarith [mul_pos hr₁.1 (hℓ i₁)]
    · exact Prod.ext rfl (Subtype.ext (mul_right_cancel₀ (hℓ i₁).ne' hs))
  · rintro ⟨x, hx⟩
    obtain ⟨i, s, hs, hval⟩ := (mem_metricTripodOpenLegs_iff_exists_Ioo hℓ x).mp hx
    exact ⟨(i, ⟨s / (canonRep Λ ⅄).lengths i, div_pos hs.1 (hℓ i),
      (div_lt_one (hℓ i)).mpr hs.2⟩),
      Subtype.ext (Subtype.ext (by dsimp [openLegPt]; rw [div_mul_cancel₀ _ (hℓ i).ne', hval]))⟩

/-- Coordinate formula for `canonPhi` on `openLegParamEquiv Λ ⅄ ir`. -/
theorem tripodCoord_canonPhi_openLeg (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ]
    (⅄ : TorusTripod Λ) (ir : Fin 3 × Set.Ioo (0 : ℝ) 1) :
    tripodCoord Λ ⅄ (canonPhi (canonZ Λ ⅄) (canonW Λ ⅄) (canonImPos Λ ⅄)
        (openLegParamEquiv Λ ⅄ ir).1.1) =
      tripodCenter2 Λ ⅄ + ir.2.1 • legVec2 (tripodCenter2 Λ ⅄) ir.1 := by
  change tripodCoord Λ ⅄ (canonPhi _ _ _
    (((ir.2.1 * (canonRep Λ ⅄).lengths ir.1 : ℝ) : ℂ) * tripodLegVec ir.1)) = _
  rw [canonRep_lengths]; exact tripodCoord_canonPhi_leg Λ ⅄ ir.1 ir.2.1

/-- Evaluation of `(canonRep Λ ⅄).immersion` at the tripod center `0`. -/
theorem canonRep_immersion_zero (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ]
    (⅄ : TorusTripod Λ) :
    (canonRep Λ ⅄).immersion ⟨0, zero_mem_metricTripodGraph
      (fun i ↦ ((canonRep Λ ⅄).lengths_pos i).le)⟩ =
      torusMk Λ (torricelliFermatPoint 0 (canonZ Λ ⅄) (canonW Λ ⅄)) := by
  rw [canonRep_immersion_apply, canonPhi_apply]; simp

/-- Any tripod whose spanning lattice equals the ambient lattice `Λ` is embedded (`0` double
points) and satisfies `HasOnlyTransverseSelfIntersections`. -/
theorem hasOnlyTransverseSelfIntersections_of_spanningLattice_eq {Λ : Submodule ℤ ℂ}
    [DiscreteTopology Λ] {⅄ : TorusTripod Λ} (hspan : spanningLattice Λ ⅄ = Λ) :
    HasOnlyTransverseSelfIntersections ⅄ ∧ selfIntersectionSet ⅄ = ∅ := by
  obtain ⟨hs₁, hs₂, hs₀⟩ := tripodCenter2_bounds Λ ⅄
  have hmem_int (z : ℂ) : z ∈ Λ ↔ ∃ m : ℤ × ℤ, tripodCoord Λ ⅄ z = intVec2 m :=
    (show z ∈ Λ ↔ z ∈ spanningLattice Λ ⅄ by rw [hspan]).trans
      (mem_spanningLattice_iff_intVec2 Λ ⅄ z)
  have hnot_int {q : ℝ × ℝ} (hq0 : 0 < q.1) (hq1 : q.1 < 1) (m : ℤ × ℤ) : q ≠ intVec2 m :=
    fun hm ↦ by
      have hm1 := congrArg Prod.fst hm; rw [intVec2_apply] at hm1
      have hm0 : m.1 = 0 := int_eq_zero_of_abs_lt_one (by linarith) (by linarith)
      linarith [show (m.1 : ℝ) = 0 by exact_mod_cast hm0]
  have hopen_inj (a b : Fin 3 × Set.Ioo (0 : ℝ) 1)
      (hab : (canonRep Λ ⅄).immersion (openLegParamEquiv Λ ⅄ a).1 =
        (canonRep Λ ⅄).immersion (openLegParamEquiv Λ ⅄ b).1) : a = b := by
    rw [canonRep_immersion_apply, canonRep_immersion_apply, torusMk_eq_iff, hmem_int] at hab
    obtain ⟨m, hm⟩ := hab
    rw [map_sub, tripodCoord_canonPhi_openLeg, tripodCoord_canonPhi_openLeg] at hm
    rcases stdTripod2_embedded_mod_int hs₁ hs₂ hs₀ a.2.2.1.le a.2.2.2 b.2.2.1.le b.2.2.2 hm with
      ⟨hr0, _⟩ | ⟨hi, hr⟩
    · linarith [a.2.2.1]
    · exact Prod.ext hi (Subtype.ext hr)
  have himm0 := canonRep_immersion_zero Λ ⅄
  have htr_rw : HasOnlyTransverseSelfIntersections ⅄ ↔
      (canonRep Λ ⅄).HasOnlyTransverseSelfIntersections := by
    nth_rw 1 [← mk_canonRep Λ ⅄]; exact hasOnlyTransverseSelfIntersections_mk_iff _
  have hsi_rw : selfIntersectionSet ⅄ = _ :=
    (congrArg selfIntersectionSet (mk_canonRep Λ ⅄)).symm.trans (selfIntersectionSet_mk _)
  rw [htr_rw, hsi_rw, ImmersedTripod.hasOnlyTransverseSelfIntersections_def]
  have hno_dbl (x) (hx : x ∈ metricTripodOpenLegs _) (y) (hy : y ∈ metricTripodOpenLegs _)
      (hxy : x ≠ y) (heq : (canonRep Λ ⅄).immersion x = (canonRep Λ ⅄).immersion y) : False := by
    let a := (openLegParamEquiv Λ ⅄).symm ⟨x, hx⟩; let b := (openLegParamEquiv Λ ⅄).symm ⟨y, hy⟩
    have hab := hopen_inj a b (by
      simpa [a, b, congrArg Subtype.val ((openLegParamEquiv Λ ⅄).apply_symm_apply _)] using heq)
    have hsub := congrArg (openLegParamEquiv Λ ⅄) hab
    rw [(openLegParamEquiv Λ ⅄).apply_symm_apply, (openLegParamEquiv Λ ⅄).apply_symm_apply] at hsub
    exact hxy (congrArg Subtype.val hsub)
  refine ⟨⟨by
      rw [himm0, Ne, torusMk_eq_zero_iff, hmem_int]
      exact fun ⟨m, hm⟩ ↦ hnot_int hs₁ (by linarith) m hm,
    fun x hx ↦ ?_, fun x hx y hy hxy heq ↦ (hno_dbl x hx y hy hxy heq).elim⟩,
    Set.eq_empty_iff_forall_notMem.mpr fun q ⟨x, hx, y, hy, hxy, hxq, heq⟩ ↦
      hno_dbl x hx y hy hxy (hxq.trans heq.symm)⟩
  let a := (openLegParamEquiv Λ ⅄).symm ⟨x, hx⟩
  have hxa : (openLegParamEquiv Λ ⅄ a).1 = x :=
    congrArg Subtype.val ((openLegParamEquiv Λ ⅄).apply_symm_apply ⟨x, hx⟩)
  rw [← hxa, himm0, canonRep_immersion_apply, Ne, torusMk_eq_zero_iff, Ne, torusMk_eq_iff,
    hmem_int, hmem_int]
  obtain ⟨c0, c1, _, _⟩ := stdTripod2_coord_mem_Ioo hs₁ hs₂ hs₀ a.1 a.2.2.1.le a.2.2.2
  refine ⟨fun ⟨m, hm⟩ ↦ hnot_int c0 c1 m (by rwa [← tripodCoord_canonPhi_openLeg]),
    fun ⟨m, hm⟩ ↦ ?_⟩
  rw [map_sub, tripodCoord_canonPhi_openLeg, ← tripodCenter2_def] at hm
  have hm' : (tripodCenter2 Λ ⅄ + a.2.1 • legVec2 (tripodCenter2 Λ ⅄) a.1) -
      (tripodCenter2 Λ ⅄ + (0 : ℝ) • legVec2 (tripodCenter2 Λ ⅄) 0) = intVec2 m := by
    simpa [zero_smul] using hm
  rcases stdTripod2_embedded_mod_int hs₁ hs₂ hs₀ a.2.2.1.le a.2.2.2 le_rfl zero_lt_one hm' with
    ⟨hr0, _⟩ | ⟨_, hr0⟩ <;> linarith [a.2.2.1]

private lemma gamma_disjoint_stdTripod2_pos {Λ : Submodule ℤ ℂ} [DiscreteTopology Λ]
    {⅄ : TorusTripod Λ} (htr : HasOnlyTransverseSelfIntersections ⅄) {v : ℂ} (hv : v ∈ Λ)
    (hvn : v ∉ spanningLattice Λ ⅄) (m : ℤ × ℤ) :
    (tripodCenter2 Λ ⅄ + tripodCoord Λ ⅄ v) - intVec2 m ∉ stdTripod2 (tripodCenter2 Λ ⅄) := by
  rintro ⟨i, r, ⟨hr0, hr1⟩, heq⟩
  have htc : (canonRep Λ ⅄).HasOnlyTransverseSelfIntersections := by
    rwa [← hasOnlyTransverseSelfIntersections_mk_iff, mk_canonRep]
  rw [ImmersedTripod.hasOnlyTransverseSelfIntersections_def] at htc
  have himm0 := canonRep_immersion_zero Λ ⅄
  have hsub_mem : v - (tripodCoord Λ ⅄).symm (intVec2 m) ∈ Λ := Λ.sub_mem hv
    (spanningLattice_le Λ ⅄ ((mem_spanningLattice_iff_intVec2 Λ ⅄ _).mpr ⟨m,
      ContinuousLinearEquiv.apply_symm_apply _ _⟩))
  have hveq : tripodCoord Λ ⅄ (v - (tripodCoord Λ ⅄).symm (intVec2 m)) =
      r • legVec2 (tripodCenter2 Λ ⅄) i := by
    rw [map_sub, ContinuousLinearEquiv.apply_symm_apply]
    ext <;> [have h := congrArg Prod.fst heq; have h := congrArg Prod.snd heq] <;>
      (dsimp at h ⊢; linarith)
  rcases eq_or_lt_of_le hr0 with rfl | hrpos
  · rw [zero_smul] at hveq
    exact hvn ((mem_spanningLattice_iff_intVec2 Λ ⅄ v).mpr ⟨m, by
      have := (tripodCoord Λ ⅄).injective (hveq.trans (map_zero _).symm)
      rw [sub_eq_zero.mp this, ContinuousLinearEquiv.apply_symm_apply]⟩)
  · rcases eq_or_lt_of_le hr1 with rfl | hrlt1
    · rw [one_smul, legVec2_apply] at hveq
      have hc_mem : (tripodCoord Λ ⅄).symm (corner2 i) ∈ Λ := by
        rw [tripodCoord_symm_corner2]
        fin_cases i <;> [exact Λ.zero_mem; exact (canonicalLiftEquiv Λ ⅄).2.1;
          exact (canonicalLiftEquiv Λ ⅄).2.2.1]
      have hp_eq : torricelliFermatPoint 0 (canonZ Λ ⅄) (canonW Λ ⅄) =
          (tripodCoord Λ ⅄).symm (corner2 i) - (v - (tripodCoord Λ ⅄).symm (intVec2 m)) :=
        (tripodCoord Λ ⅄).injective (by
          rw [map_sub, ContinuousLinearEquiv.apply_symm_apply, hveq, ← tripodCenter2_def]
          ext <;> dsimp <;> ring)
      exact htc.1 (by rw [himm0, torusMk_eq_zero_iff, hp_eq]; exact Λ.sub_mem hc_mem hsub_mem)
    · let a : Fin 3 × Set.Ioo (0 : ℝ) 1 := (i, ⟨r, hrpos, hrlt1⟩)
      refine (htc.2.1 (openLegParamEquiv Λ ⅄ a).1 (openLegParamEquiv Λ ⅄ a).2).2 ?_
      rw [himm0, canonRep_immersion_apply, torusMk_eq_iff]
      have hdiff : canonPhi (canonZ Λ ⅄) (canonW Λ ⅄) (canonImPos Λ ⅄)
            (openLegParamEquiv Λ ⅄ a).1.1 -
          torricelliFermatPoint 0 (canonZ Λ ⅄) (canonW Λ ⅄) =
          v - (tripodCoord Λ ⅄).symm (intVec2 m) :=
        (tripodCoord Λ ⅄).injective (by
          rw [map_sub, tripodCoord_canonPhi_openLeg, ← tripodCenter2_def, hveq]
          ext <;> dsimp [a] <;> ring)
      rwa [hdiff]

/-- Quotient group of `Λ` modulo `spanningLattice Λ ⅄`. -/
abbrev LatticeCoset (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ] (⅄ : TorusTripod Λ) :=
  Λ.toAddSubgroup ⧸ (spanningLattice Λ ⅄).toAddSubgroup.addSubgroupOf Λ.toAddSubgroup

/-- Positively oriented open-leg coincidence pairs `(x, y)` with `y` on leg `nextFin3 x.1`. -/
abbrev PosCross (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ] (⅄ : TorusTripod Λ) :=
  {ab : (Fin 3 × Set.Ioo (0 : ℝ) 1) × (Fin 3 × Set.Ioo (0 : ℝ) 1) //
    ab.2.1 = nextFin3 ab.1.1 ∧
      (canonRep Λ ⅄).immersion (openLegParamEquiv Λ ⅄ ab.1).1 =
        (canonRep Λ ⅄).immersion (openLegParamEquiv Λ ⅄ ab.2).1}

/-- Cyclic successor on `Fin 3` has no fixed points. -/
theorem nextFin3_ne (k : Fin 3) : nextFin3 k ≠ k := by fin_cases k <;> decide

private lemma nextFin3_nextFin3_ne (k : Fin 3) : nextFin3 (nextFin3 k) ≠ k := by
  fin_cases k <;> decide

private lemma nextFin3_or_symm {i j : Fin 3} (hij : i ≠ j) :
    j = nextFin3 i ∨ i = nextFin3 j := by fin_cases i <;> fin_cases j <;> simp_all

private noncomputable def posCrossCosetMap (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ]
    (⅄ : TorusTripod Λ) (pc : PosCross Λ ⅄) : {c : LatticeCoset Λ ⅄ // c ≠ 0} :=
  let Φ := canonPhi (canonZ Λ ⅄) (canonW Λ ⅄) (canonImPos Λ ⅄)
  let d : ℂ := Φ (openLegParamEquiv Λ ⅄ pc.1.1).1.1 - Φ (openLegParamEquiv Λ ⅄ pc.1.2).1.1
  have hd : d ∈ Λ := torusMk_eq_iff.mp pc.2.2
  have hdn : d ∉ spanningLattice Λ ⅄ := fun hsp ↦ by
    obtain ⟨hs₁, hs₂, hs₀⟩ := tripodCenter2_bounds Λ ⅄
    obtain ⟨m, hm⟩ := (mem_spanningLattice_iff_intVec2 Λ ⅄ d).mp hsp
    rw [map_sub, tripodCoord_canonPhi_openLeg, tripodCoord_canonPhi_openLeg] at hm
    rcases stdTripod2_embedded_mod_int hs₁ hs₂ hs₀ pc.1.1.2.2.1.le pc.1.1.2.2.2
      pc.1.2.2.2.1.le pc.1.2.2.2.2 hm with ⟨hr0, _⟩ | ⟨hi, _⟩
    · linarith [pc.1.1.2.2.1]
    · exact nextFin3_ne pc.1.1.1 (pc.2.1.symm.trans hi.symm)
  ⟨QuotientAddGroup.mk ⟨d, hd⟩, fun hc0 ↦ hdn ((QuotientAddGroup.eq_zero_iff _).mp hc0)⟩

private noncomputable def posCrossEquivCoset {Λ : Submodule ℤ ℂ} [DiscreteTopology Λ]
    {⅄ : TorusTripod Λ} (htr : HasOnlyTransverseSelfIntersections ⅄) :
    PosCross Λ ⅄ ≃ {c : LatticeCoset Λ ⅄ // c ≠ 0} :=
  Equiv.ofBijective (posCrossCosetMap Λ ⅄) <| by
    obtain ⟨hs₁, hs₂, hs₀⟩ := tripodCenter2_bounds Λ ⅄
    let Φ := canonPhi (canonZ Λ ⅄) (canonW Λ ⅄) (canonImPos Λ ⅄)
    have hneg_disj {v : ℂ} (hv : v ∈ Λ) (hvn : v ∉ spanningLattice Λ ⅄) (m : ℤ × ℤ) :
        (tripodCenter2 Λ ⅄ - tripodCoord Λ ⅄ v) - intVec2 m ∉
          stdTripod2 (tripodCenter2 Λ ⅄) := by
      convert gamma_disjoint_stdTripod2_pos htr (Λ.neg_mem hv)
        (fun h ↦ hvn (by simpa using (spanningLattice Λ ⅄).neg_mem h)) m using 2
      rw [map_neg]; rfl
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨a₁, b₁⟩, hb₁, heq₁⟩ ⟨⟨a₂, b₂⟩, hb₂, heq₂⟩ hEq
      let d₁ : ℂ := Φ (openLegParamEquiv Λ ⅄ a₁).1.1 - Φ (openLegParamEquiv Λ ⅄ b₁).1.1
      let d₂ : ℂ := Φ (openLegParamEquiv Λ ⅄ a₂).1.1 - Φ (openLegParamEquiv Λ ⅄ b₂).1.1
      have hd₁ : d₁ ∈ Λ := torusMk_eq_iff.mp heq₁
      have hd₁_n : d₁ ∉ spanningLattice Λ ⅄ := fun hsp ↦
        (posCrossCosetMap Λ ⅄ ⟨(a₁, b₁), hb₁, heq₁⟩).2 ((QuotientAddGroup.eq_zero_iff _).mpr hsp)
      have hdiff_sp : d₁ - d₂ ∈ spanningLattice Λ ⅄ := by
        have hm : -d₁ + d₂ ∈ spanningLattice Λ ⅄ :=
          QuotientAddGroup.eq.mp (congrArg Subtype.val hEq)
        convert (spanningLattice Λ ⅄).neg_mem hm using 1; ring
      obtain ⟨m, hm⟩ := (mem_spanningLattice_iff_intVec2 Λ ⅄ _).mp hdiff_sp
      have hcoord (a b : Fin 3 × Set.Ioo (0 : ℝ) 1) :
          tripodCoord Λ ⅄ (Φ (openLegParamEquiv Λ ⅄ a).1.1 - Φ (openLegParamEquiv Λ ⅄ b).1.1) =
            a.2.1 • legVec2 (tripodCenter2 Λ ⅄) a.1 - b.2.1 • legVec2 (tripodCenter2 Λ ⅄) b.1 := by
        rw [map_sub, tripodCoord_canonPhi_openLeg, tripodCoord_canonPhi_openLeg]
        ext <;> dsimp <;> ring
      have huniq := existsUnique_cyclic_parallelogram hs₁ hs₂ hs₀
        (gamma_disjoint_stdTripod2_pos htr hd₁ hd₁_n) (hneg_disj hd₁ hd₁_n)
      have h12 := huniq.unique (y₁ := (a₁.1, (0, 0), a₁.2.1, b₁.2.1))
        (y₂ := (a₂.1, m, a₂.2.1, b₂.2.1))
        ⟨a₁.2.2, b₁.2.2, by
          dsimp only [d₁]; rw [← hb₁, ← hcoord a₁ b₁]; ext <;> simp⟩
        ⟨a₂.2.2, b₂.2.2, by
          dsimp only []; rw [← hb₂, ← hcoord a₂ b₂, ← hm, ← map_sub,
            show d₁ - (d₁ - d₂) = d₂ by ring]⟩
      have hk : a₁.1 = a₂.1 := congrArg (fun z ↦ z.1) h12
      have ha₁ : a₁ = a₂ := Prod.ext hk (Subtype.ext (congrArg (fun z ↦ z.2.2.1) h12))
      have hb_eq : b₁ = b₂ := Prod.ext (by rw [hb₁, hb₂, hk])
        (Subtype.ext (congrArg (fun z ↦ z.2.2.2) h12))
      subst ha₁; subst hb_eq; rfl
    · rintro ⟨c, hc0⟩
      let v : Λ := Quotient.out c
      have hvn : (v : ℂ) ∉ spanningLattice Λ ⅄ := fun hv_sp ↦ hc0 <| by
        rw [← QuotientAddGroup.out_eq' c]; exact (QuotientAddGroup.eq_zero_iff _).mpr hv_sp
      obtain ⟨⟨k, m, r, u⟩, ⟨hr, hu, hsol⟩, _⟩ := existsUnique_cyclic_parallelogram hs₁ hs₂ hs₀
        (gamma_disjoint_stdTripod2_pos htr v.2 hvn) (hneg_disj v.2 hvn)
      let a : Fin 3 × Set.Ioo (0 : ℝ) 1 := (k, ⟨r, hr⟩)
      let b : Fin 3 × Set.Ioo (0 : ℝ) 1 := (nextFin3 k, ⟨u, hu⟩)
      have hd_eq : Φ (openLegParamEquiv Λ ⅄ a).1.1 - Φ (openLegParamEquiv Λ ⅄ b).1.1 =
          v.1 - (tripodCoord Λ ⅄).symm (intVec2 m) :=
        (tripodCoord Λ ⅄).injective (by
          rw [map_sub, map_sub, tripodCoord_canonPhi_openLeg, tripodCoord_canonPhi_openLeg,
            ContinuousLinearEquiv.apply_symm_apply]
          ext <;> [have h := congrArg Prod.fst hsol; have h := congrArg Prod.snd hsol] <;>
            (dsimp [a, b] at h ⊢; linarith))
      have hm_sp : (tripodCoord Λ ⅄).symm (intVec2 m) ∈ spanningLattice Λ ⅄ :=
        (mem_spanningLattice_iff_intVec2 Λ ⅄ _).mpr ⟨m, ContinuousLinearEquiv.apply_symm_apply _ _⟩
      let pc : PosCross Λ ⅄ := ⟨(a, b), rfl, by
        rw [canonRep_immersion_apply, canonRep_immersion_apply, torusMk_eq_iff, hd_eq]
        exact Λ.sub_mem v.2 (spanningLattice_le Λ ⅄ hm_sp)⟩
      refine ⟨pc, Subtype.ext ?_⟩
      change (posCrossCosetMap Λ ⅄ pc).1 = c
      rw [← QuotientAddGroup.out_eq' c]; apply QuotientAddGroup.eq.mpr
      change -(Φ (openLegParamEquiv Λ ⅄ a).1.1 - Φ (openLegParamEquiv Λ ⅄ b).1.1) + v.1 ∈
        spanningLattice Λ ⅄
      rw [hd_eq]; convert hm_sp using 1; ring

private lemma posCrossEquivCoset_apply {Λ : Submodule ℤ ℂ} [DiscreteTopology Λ]
    {⅄ : TorusTripod Λ} (htr : HasOnlyTransverseSelfIntersections ⅄) (pc : PosCross Λ ⅄) :
    posCrossEquivCoset htr pc = posCrossCosetMap Λ ⅄ pc := by
  simp [posCrossEquivCoset]

private lemma distinct_legs_of_open_immersion_eq {Λ : Submodule ℤ ℂ} [DiscreteTopology Λ]
    {⅄ : TorusTripod Λ} (htr : HasOnlyTransverseSelfIntersections ⅄)
    {a b : Fin 3 × Set.Ioo (0 : ℝ) 1} (hab : a ≠ b)
    (heq : (canonRep Λ ⅄).immersion (openLegParamEquiv Λ ⅄ a).1 =
      (canonRep Λ ⅄).immersion (openLegParamEquiv Λ ⅄ b).1) : a.1 ≠ b.1 := by
  have htc : (canonRep Λ ⅄).HasOnlyTransverseSelfIntersections := by
    rwa [← hasOnlyTransverseSelfIntersections_mk_iff, mk_canonRep]
  rw [ImmersedTripod.hasOnlyTransverseSelfIntersections_def] at htc
  have hval (c : Fin 3 × Set.Ioo (0 : ℝ) 1) : (openLegParamEquiv Λ ⅄ c).1.1 =
      ((c.2.1 * (canonRep Λ ⅄).lengths c.1 : ℝ) : ℂ) * tripodLegVec c.1 := rfl
  intro hij
  exact (htc.2.2 _ (openLegParamEquiv Λ ⅄ a).2 _ (openLegParamEquiv Λ ⅄ b).2
    (fun h ↦ hab ((openLegParamEquiv Λ ⅄).injective (Subtype.ext h))) heq).1 a.1
    (a.2.1 * (canonRep Λ ⅄).lengths a.1)
    ⟨mul_pos a.2.2.1 ((canonRep Λ ⅄).lengths_pos a.1),
     by nlinarith [a.2.2.2, (canonRep Λ ⅄).lengths_pos a.1]⟩
    (b.2.1 * (canonRep Λ ⅄).lengths a.1)
    ⟨mul_pos b.2.2.1 ((canonRep Λ ⅄).lengths_pos a.1),
     by nlinarith [b.2.2.2, (canonRep Λ ⅄).lengths_pos a.1]⟩
    (hval a) (by rw [hval b, hij])

/-- Bijection between positively oriented open-leg crossings `PosCross Λ ⅄` and
`selfIntersectionSet ⅄` under `HasOnlyTransverseSelfIntersections ⅄`. -/
noncomputable def posCrossEquivSelfInter {Λ : Submodule ℤ ℂ} [DiscreteTopology Λ]
    {⅄ : TorusTripod Λ} (htr : HasOnlyTransverseSelfIntersections ⅄) :
    PosCross Λ ⅄ ≃ selfIntersectionSet ⅄ := by
  have htc : (canonRep Λ ⅄).HasOnlyTransverseSelfIntersections := by
    rwa [← hasOnlyTransverseSelfIntersections_mk_iff, mk_canonRep]
  rw [ImmersedTripod.hasOnlyTransverseSelfIntersections_def] at htc
  have hne_of_next {a b : Fin 3 × Set.Ioo (0 : ℝ) 1} (hb : b.1 = nextFin3 a.1) :
      (openLegParamEquiv Λ ⅄ a).1 ≠ (openLegParamEquiv Λ ⅄ b).1 := fun hEq ↦
    nextFin3_ne a.1 (hb.symm.trans
      (congrArg Prod.fst ((openLegParamEquiv Λ ⅄).injective (Subtype.ext hEq))).symm)
  refine Equiv.ofBijective (fun ⟨⟨a, b⟩, hb, heq⟩ ↦
    ⟨(canonRep Λ ⅄).immersion (openLegParamEquiv Λ ⅄ a).1, by
      nth_rw 1 [← mk_canonRep Λ ⅄]; rw [selfIntersectionSet_mk]
      exact ⟨(openLegParamEquiv Λ ⅄ a).1, (openLegParamEquiv Λ ⅄ a).2,
        (openLegParamEquiv Λ ⅄ b).1, (openLegParamEquiv Λ ⅄ b).2,
        hne_of_next hb, rfl, heq.symm⟩⟩) ⟨?_, ?_⟩
  · rintro ⟨⟨a₁, b₁⟩, hb₁, heq₁⟩ ⟨⟨a₂, b₂⟩, hb₂, heq₂⟩ hqEq
    have hq : (canonRep Λ ⅄).immersion (openLegParamEquiv Λ ⅄ a₂).1 =
        (canonRep Λ ⅄).immersion (openLegParamEquiv Λ ⅄ a₁).1 := (congrArg Subtype.val hqEq).symm
    have hnotri := (htc.2.2 _ (openLegParamEquiv Λ ⅄ a₁).2 _ (openLegParamEquiv Λ ⅄ b₁).2
      (hne_of_next hb₁) heq₁).2
    have ha₂ : a₂ = a₁ ∨ a₂ = b₁ :=
      (hnotri _ (openLegParamEquiv Λ ⅄ a₂).2 hq).imp
        (fun h ↦ (openLegParamEquiv Λ ⅄).injective (Subtype.ext h))
        (fun h ↦ (openLegParamEquiv Λ ⅄).injective (Subtype.ext h))
    have hb₂_or : b₂ = a₁ ∨ b₂ = b₁ :=
      (hnotri _ (openLegParamEquiv Λ ⅄ b₂).2 (heq₂.symm.trans hq)).imp
        (fun h ↦ (openLegParamEquiv Λ ⅄).injective (Subtype.ext h))
        (fun h ↦ (openLegParamEquiv Λ ⅄).injective (Subtype.ext h))
    have hne₂ : a₂ ≠ b₂ := fun h ↦
      hne_of_next hb₂ (congrArg (fun z ↦ (openLegParamEquiv Λ ⅄ z).1) h)
    rcases ha₂ with rfl | rfl
    · have hb_eq : b₂ = b₁ := hb₂_or.resolve_left fun h ↦ hne₂ h.symm
      subst hb_eq; rfl
    · have hb_eq : b₂ = a₁ := hb₂_or.resolve_right fun h ↦ hne₂ h.symm
      exact (nextFin3_nextFin3_ne a₁.1 (by rw [← hb₁, ← hb₂, hb_eq])).elim
  · rintro ⟨q, hq⟩
    nth_rw 1 [← mk_canonRep Λ ⅄] at hq; rw [selfIntersectionSet_mk] at hq
    obtain ⟨x, hx, y, hy, hxy, rfl, hyx⟩ := hq
    let a := (openLegParamEquiv Λ ⅄).symm ⟨x, hx⟩; let b := (openLegParamEquiv Λ ⅄).symm ⟨y, hy⟩
    have hxa : (openLegParamEquiv Λ ⅄ a).1 = x :=
      congrArg Subtype.val ((openLegParamEquiv Λ ⅄).apply_symm_apply _)
    have hyb : (openLegParamEquiv Λ ⅄ b).1 = y :=
      congrArg Subtype.val ((openLegParamEquiv Λ ⅄).apply_symm_apply _)
    have hab : a ≠ b := fun h ↦ hxy (by rw [← hxa, ← hyb, h])
    have hij := distinct_legs_of_open_immersion_eq htr hab (by rw [hxa, hyb, hyx])
    rcases nextFin3_or_symm hij with hb_next | ha_next
    · exact ⟨⟨(a, b), hb_next, by rw [hxa, hyb, hyx]⟩,
        Subtype.ext (congrArg (canonRep Λ ⅄).immersion hxa)⟩
    · exact ⟨⟨(b, a), ha_next, by rw [hxa, hyb, hyx]⟩,
        Subtype.ext ((congrArg (canonRep Λ ⅄).immersion hyb).trans hyx)⟩

/-- Evaluation of `posCrossEquivSelfInter htr pc` at the torus immersion of its first leg point. -/
@[simp] theorem posCrossEquivSelfInter_apply_val {Λ : Submodule ℤ ℂ} [DiscreteTopology Λ]
    {⅄ : TorusTripod Λ} (htr : HasOnlyTransverseSelfIntersections ⅄) (pc : PosCross Λ ⅄) :
    (posCrossEquivSelfInter htr pc).1 =
      (canonRep Λ ⅄).immersion (openLegParamEquiv Λ ⅄ pc.1.1).1 := by
  dsimp [posCrossEquivSelfInter]; rfl

/-- A translated copy `⅄_v` (`v ∈ ℂ`) of `⅄` on the covering spanning-lattice torus
`FlatTorus (spanningLattice Λ ⅄)`. -/
noncomputable def coveringSheet (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ]
    (⅄ : TorusTripod Λ) (v : ℂ) : Set (FlatTorus (spanningLattice Λ ⅄)) :=
  let pair := canonicalLiftEquiv Λ ⅄
  {q | ∃ x : metricTripodGraph (canonLengths pair.1.1 pair.1.2),
    torusMk (spanningLattice Λ ⅄) (v + canonPhi pair.1.1 pair.1.2 pair.2.2.2.1 x.1) = q}

/-- Definitional formula for `coveringSheet`. -/
theorem coveringSheet_def (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ] (⅄ : TorusTripod Λ) (v : ℂ) :
    coveringSheet Λ ⅄ v =
      let pair := canonicalLiftEquiv Λ ⅄
      {q | ∃ x : metricTripodGraph (canonLengths pair.1.1 pair.1.2),
        torusMk (spanningLattice Λ ⅄)
          (v + canonPhi pair.1.1 pair.1.2 pair.2.2.2.1 x.1) = q} := by rfl

/-- On the covering torus `FlatTorus (spanningLattice Λ ⅄)`, any two distinct `Λ`-translates of a
tripod with only transverse self-intersections intersect in exactly `2` points. -/
theorem ncard_coveringSheet_inter_eq_two {Λ : Submodule ℤ ℂ} [DiscreteTopology Λ]
    {⅄ : TorusTripod Λ} (htr : HasOnlyTransverseSelfIntersections ⅄) {v₁ v₂ : ℂ}
    (hv₁ : v₁ ∈ Λ) (hv₂ : v₂ ∈ Λ) (hdiff : v₁ - v₂ ∉ spanningLattice Λ ⅄) :
    (coveringSheet Λ ⅄ v₁ ∩ coveringSheet Λ ⅄ v₂).ncard = 2 := by
  obtain ⟨hs₁, hs₂, hs₀⟩ := tripodCenter2_bounds Λ ⅄
  have htc : (canonRep Λ ⅄).HasOnlyTransverseSelfIntersections := by
    rwa [← hasOnlyTransverseSelfIntersections_mk_iff, mk_canonRep]
  rw [ImmersedTripod.hasOnlyTransverseSelfIntersections_def] at htc
  let Φ := canonPhi (canonZ Λ ⅄) (canonW Λ ⅄) (canonImPos Λ ⅄)
  let cPos : {c : LatticeCoset Λ ⅄ // c ≠ 0} :=
    ⟨QuotientAddGroup.mk ⟨v₂ - v₁, Λ.sub_mem hv₂ hv₁⟩, fun hc0 ↦ hdiff <| by
      simpa using (spanningLattice Λ ⅄).neg_mem ((QuotientAddGroup.eq_zero_iff _).mp hc0)⟩
  let cNeg : {c : LatticeCoset Λ ⅄ // c ≠ 0} :=
    ⟨QuotientAddGroup.mk ⟨v₁ - v₂, Λ.sub_mem hv₁ hv₂⟩,
      fun hc0 ↦ hdiff ((QuotientAddGroup.eq_zero_iff _).mp hc0)⟩
  let pPos := (posCrossEquivCoset htr).symm cPos; let pNeg := (posCrossEquivCoset htr).symm cNeg
  let qPos := torusMk (spanningLattice Λ ⅄) (v₁ + Φ (openLegParamEquiv Λ ⅄ pPos.1.1).1.1)
  let qNeg := torusMk (spanningLattice Λ ⅄) (v₁ + Φ (openLegParamEquiv Λ ⅄ pNeg.1.2).1.1)
  have hqPos_y : qPos = torusMk (spanningLattice Λ ⅄)
      (v₂ + Φ (openLegParamEquiv Λ ⅄ pPos.1.2).1.1) := by
    rw [torusMk_eq_iff]
    have hEq := congrArg Subtype.val ((posCrossEquivCoset htr).apply_symm_apply cPos)
    rw [posCrossEquivCoset_apply] at hEq; dsimp [posCrossCosetMap, cPos] at hEq
    have hmem : -(Φ (openLegParamEquiv Λ ⅄ pPos.1.1).1.1 -
        Φ (openLegParamEquiv Λ ⅄ pPos.1.2).1.1) + (v₂ - v₁) ∈ spanningLattice Λ ⅄ :=
      QuotientAddGroup.eq.mp hEq
    convert (spanningLattice Λ ⅄).neg_mem hmem using 1; ring
  have hqNeg_y : qNeg = torusMk (spanningLattice Λ ⅄)
      (v₂ + Φ (openLegParamEquiv Λ ⅄ pNeg.1.1).1.1) := by
    rw [torusMk_eq_iff]
    have hEq := congrArg Subtype.val ((posCrossEquivCoset htr).apply_symm_apply cNeg)
    rw [posCrossEquivCoset_apply] at hEq; dsimp [posCrossCosetMap, cNeg] at hEq
    have hmem : -(Φ (openLegParamEquiv Λ ⅄ pNeg.1.1).1.1 -
        Φ (openLegParamEquiv Λ ⅄ pNeg.1.2).1.1) + (v₁ - v₂) ∈ spanningLattice Λ ⅄ :=
      QuotientAddGroup.eq.mp hEq
    convert hmem using 1; ring
  have hleg_eq {a b : Fin 3 × Set.Ioo (0 : ℝ) 1} {v : ℂ}
      (h : torusMk (spanningLattice Λ ⅄) (v + Φ (openLegParamEquiv Λ ⅄ a).1.1) =
        torusMk (spanningLattice Λ ⅄) (v + Φ (openLegParamEquiv Λ ⅄ b).1.1)) : a.1 = b.1 := by
    rw [torusMk_eq_iff, show (v + _) - (v + _) = Φ (openLegParamEquiv Λ ⅄ a).1.1 -
      Φ (openLegParamEquiv Λ ⅄ b).1.1 by ring, mem_spanningLattice_iff_intVec2] at h
    obtain ⟨m, hm⟩ := h
    rw [map_sub, tripodCoord_canonPhi_openLeg, tripodCoord_canonPhi_openLeg] at hm
    rcases stdTripod2_embedded_mod_int hs₁ hs₂ hs₀ a.2.2.1.le a.2.2.2 b.2.2.1.le b.2.2.2 hm with
      ⟨hr0, _⟩ | ⟨hk, _⟩
    · linarith [a.2.2.1]
    · exact hk
  have hne : qPos ≠ qNeg := fun hEq ↦ nextFin3_nextFin3_ne pNeg.1.2.1 <| by
    have hk₁ := hleg_eq hEq; have hk₂ := hleg_eq (hqPos_y.symm.trans (hEq.trans hqNeg_y))
    have h1 := pPos.2.1; have h2 := pNeg.2.1
    rw [hk₁, hk₂] at h1; rw [h1] at h2; exact h2.symm
  suffices hset : coveringSheet Λ ⅄ v₁ ∩ coveringSheet Λ ⅄ v₂ = {qPos, qNeg} by
    rw [hset, Set.ncard_pair hne]
  ext q; constructor
  · rintro ⟨⟨x, rfl⟩, ⟨y, hyq⟩⟩
    let x' : metricTripodGraph (canonRep Λ ⅄).lengths := ⟨x.1, by rw [canonRep_lengths]; exact x.2⟩
    let y' : metricTripodGraph (canonRep Λ ⅄).lengths := ⟨y.1, by rw [canonRep_lengths]; exact y.2⟩
    have hxy_span : (v₁ + Φ x'.1) - (v₂ + Φ y'.1) ∈ spanningLattice Λ ⅄ :=
      torusMk_eq_iff.mp hyq.symm
    have hxy_imm : (canonRep Λ ⅄).immersion x' = (canonRep Λ ⅄).immersion y' := by
      rw [canonRep_immersion_apply, canonRep_immersion_apply, torusMk_eq_iff]
      convert Λ.add_mem (spanningLattice_le Λ ⅄ hxy_span) (Λ.sub_mem hv₂ hv₁) using 1; ring
    have hend_span (z : metricTripodGraph (canonRep Λ ⅄).lengths) (i : Fin 3)
        (hz : z.1 = metricTripodEndpoint (canonRep Λ ⅄).lengths i) :
        Φ z.1 ∈ spanningLattice Λ ⅄ := by
      rw [hz, canonRep_lengths, canonPhi_endpoint (canonImPos Λ ⅄), spanningLattice_def]
      fin_cases i <;> [exact Submodule.zero_mem _; exact Submodule.subset_span (Set.mem_insert _ _);
        exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))]
    have hend_imm (z : metricTripodGraph (canonRep Λ ⅄).lengths) (i : Fin 3)
        (hz : z.1 = metricTripodEndpoint (canonRep Λ ⅄).lengths i) :
        (canonRep Λ ⅄).immersion z = 0 := by
      rw [show z = ⟨_, metricTripodEndpoint_mem_metricTripodGraph
        ((canonRep Λ ⅄).lengths_pos i).le⟩ from Subtype.ext hz]
      exact (canonRep Λ ⅄).endpoints_map_zero i
    let z₀ : metricTripodGraph (canonRep Λ ⅄).lengths :=
      ⟨0, zero_mem_metricTripodGraph (fun i ↦ ((canonRep Λ ⅄).lengths_pos i).le)⟩
    have hx_open : x' ∈ metricTripodOpenLegs (canonRep Λ ⅄).lengths := by
      rw [mem_metricTripodOpenLegs_iff]; refine ⟨fun hx0 ↦ ?_, fun i hxi ↦ ?_⟩
      · have hx_imm0 : (canonRep Λ ⅄).immersion x' = (canonRep Λ ⅄).immersion z₀ :=
          congrArg (canonRep Λ ⅄).immersion (Subtype.ext hx0)
        by_cases hy_o : y' ∈ metricTripodOpenLegs (canonRep Λ ⅄).lengths
        · exact (htc.2.1 y' hy_o).2 (hxy_imm.symm.trans hx_imm0)
        · rw [mem_metricTripodOpenLegs_iff] at hy_o; push Not at hy_o
          by_cases hy0 : y'.1 = 0
          · exact hdiff (by simpa [hx0, hy0, show (v₁ + Φ 0) - (v₂ + Φ 0) = v₁ - v₂ by ring]
              using hxy_span)
          · obtain ⟨j, hyj⟩ := hy_o hy0
            exact htc.1 (hx_imm0.symm.trans (hxy_imm.trans (hend_imm y' j hyj)))
      · by_cases hy_o : y' ∈ metricTripodOpenLegs (canonRep Λ ⅄).lengths
        · exact (htc.2.1 y' hy_o).1 (hxy_imm.symm.trans (hend_imm x' i hxi))
        · rw [mem_metricTripodOpenLegs_iff] at hy_o; push Not at hy_o
          by_cases hy0 : y'.1 = 0
          · have hy_imm0 : (canonRep Λ ⅄).immersion y' = (canonRep Λ ⅄).immersion z₀ :=
              congrArg (canonRep Λ ⅄).immersion (Subtype.ext hy0)
            exact htc.1 (hy_imm0.symm.trans (hxy_imm.symm.trans (hend_imm x' i hxi)))
          · obtain ⟨j, hyj⟩ := hy_o hy0
            have hsp := (spanningLattice Λ ⅄).sub_mem
              ((spanningLattice Λ ⅄).add_mem hxy_span (hend_span y' j hyj)) (hend_span x' i hxi)
            exact hdiff (by convert hsp using 1; ring)
    have hy_open : y' ∈ metricTripodOpenLegs (canonRep Λ ⅄).lengths :=
      mem_metricTripodOpenLegs_iff.mpr ⟨fun hy0 ↦ (htc.2.1 x' hx_open).2
        (hxy_imm.trans (congrArg (canonRep Λ ⅄).immersion (Subtype.ext hy0 : y' = z₀))),
        fun j hyj ↦ (htc.2.1 x' hx_open).1 (hxy_imm.trans (hend_imm y' j hyj))⟩
    let a := (openLegParamEquiv Λ ⅄).symm ⟨x', hx_open⟩
    let b := (openLegParamEquiv Λ ⅄).symm ⟨y', hy_open⟩
    have hxa : (openLegParamEquiv Λ ⅄ a).1 = x' :=
      congrArg Subtype.val ((openLegParamEquiv Λ ⅄).apply_symm_apply _)
    have hyb : (openLegParamEquiv Λ ⅄ b).1 = y' :=
      congrArg Subtype.val ((openLegParamEquiv Λ ⅄).apply_symm_apply _)
    have hab : a ≠ b := fun h ↦ hdiff <| by
      have hxy : x' = y' := by rw [← hxa, ← hyb, h]
      simpa [hxy, show (v₁ + Φ y'.1) - (v₂ + Φ y'.1) = v₁ - v₂ by ring] using hxy_span
    rcases nextFin3_or_symm (distinct_legs_of_open_immersion_eq htr hab (by rw [hxa, hyb, hxy_imm]))
      with hb_next | ha_next
    · let pc : PosCross Λ ⅄ := ⟨(a, b), hb_next, by rw [hxa, hyb, hxy_imm]⟩
      have hpc : pc = pPos := (posCrossEquivCoset htr).injective <| by
        rw [(posCrossEquivCoset htr).apply_symm_apply, posCrossEquivCoset_apply]; apply Subtype.ext
        dsimp [posCrossCosetMap, pc, cPos]; apply QuotientAddGroup.eq.mpr
        change -(Φ (openLegParamEquiv Λ ⅄ a).1.1 - Φ (openLegParamEquiv Λ ⅄ b).1.1) +
          (v₂ - v₁) ∈ spanningLattice Λ ⅄
        rw [hxa, hyb]; convert (spanningLattice Λ ⅄).neg_mem hxy_span using 1; ring
      exact Set.mem_insert_iff.mpr (Or.inl (by
        dsimp only [qPos]; rw [← hpc]
        change torusMk _ (v₁ + Φ x'.1) = torusMk _ (v₁ + Φ (openLegParamEquiv Λ ⅄ a).1.1)
        rw [hxa]))
    · let pc : PosCross Λ ⅄ := ⟨(b, a), ha_next, by rw [hxa, hyb, hxy_imm.symm]⟩
      have hpc : pc = pNeg := (posCrossEquivCoset htr).injective <| by
        rw [(posCrossEquivCoset htr).apply_symm_apply, posCrossEquivCoset_apply]; apply Subtype.ext
        dsimp [posCrossCosetMap, pc, cNeg]; apply QuotientAddGroup.eq.mpr
        change -(Φ (openLegParamEquiv Λ ⅄ b).1.1 - Φ (openLegParamEquiv Λ ⅄ a).1.1) +
          (v₁ - v₂) ∈ spanningLattice Λ ⅄
        rw [hxa, hyb]; convert hxy_span using 1; ring
      exact Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton_iff.mpr (by
        dsimp only [qNeg]; rw [← hpc]
        change torusMk _ (v₁ + Φ x'.1) = torusMk _ (v₁ + Φ (openLegParamEquiv Λ ⅄ a).1.1)
        rw [hxa])))
  · have hmem_len (ir : Fin 3 × Set.Ioo (0 : ℝ) 1) :
        (openLegParamEquiv Λ ⅄ ir).1.1 ∈
          metricTripodGraph (canonLengths (canonicalLiftEquiv Λ ⅄).1.1
            (canonicalLiftEquiv Λ ⅄).1.2) := by
      change _ ∈ metricTripodGraph (canonLengths (canonZ Λ ⅄) (canonW Λ ⅄))
      rw [← canonRep_lengths]; exact (openLegParamEquiv Λ ⅄ ir).1.2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (rfl | rfl)
    · exact ⟨⟨⟨_, hmem_len pPos.1.1⟩, rfl⟩, ⟨⟨_, hmem_len pPos.1.2⟩, hqPos_y.symm⟩⟩
    · exact ⟨⟨⟨_, hmem_len pNeg.1.2⟩, rfl⟩, ⟨⟨_, hmem_len pNeg.1.1⟩, hqNeg_y.symm⟩⟩

/-- Finiteness of `selfIntersectionSet ⅄` under `HasOnlyTransverseSelfIntersections ⅄`. -/
theorem finite_selfIntersectionSet {Λ : Submodule ℤ ℂ} [DiscreteTopology Λ]
    {⅄ : TorusTripod Λ} (htr : HasOnlyTransverseSelfIntersections ⅄) :
    (selfIntersectionSet ⅄).Finite := by
  have hQ : Nat.card (LatticeCoset Λ ⅄) = latticeIndex Λ ⅄ := by rw [latticeIndex_def]; rfl
  have _ : Finite (LatticeCoset Λ ⅄) :=
    Nat.finite_of_card_ne_zero (hQ.symm ▸ (latticeIndex_pos Λ ⅄).ne')
  have e := (posCrossEquivSelfInter htr).symm.trans (posCrossEquivCoset htr)
  have _ : Finite (selfIntersectionSet ⅄) := Finite.of_equiv _ e.symm
  exact Set.toFinite (selfIntersectionSet ⅄)

/-- **Self-intersection count**: a tripod `⅄` on `FlatTorus Λ` with only transverse
self-intersections and lattice index `n = latticeIndex Λ ⅄` has `n - 1` self-intersections. -/
theorem ncard_selfIntersectionSet_eq {Λ : Submodule ℤ ℂ} [DiscreteTopology Λ]
    {⅄ : TorusTripod Λ} (htr : HasOnlyTransverseSelfIntersections ⅄) :
    (selfIntersectionSet ⅄).ncard = latticeIndex Λ ⅄ - 1 := by
  classical
  have hQ : Nat.card (LatticeCoset Λ ⅄) = latticeIndex Λ ⅄ := by rw [latticeIndex_def]; rfl
  have _ : Finite (LatticeCoset Λ ⅄) :=
    Nat.finite_of_card_ne_zero (hQ.symm ▸ (latticeIndex_pos Λ ⅄).ne')
  let _ : Fintype (LatticeCoset Λ ⅄) := Fintype.ofFinite (LatticeCoset Λ ⅄)
  have e := (posCrossEquivSelfInter htr).symm.trans (posCrossEquivCoset htr)
  rw [← Nat.card_coe_set_eq, Nat.card_congr e, Nat.card_eq_fintype_card]
  have hcompl := Fintype.card_subtype_compl (fun c : LatticeCoset Λ ⅄ ↦ c = 0)
  have hzero : Fintype.card {c : LatticeCoset Λ ⅄ // c = 0} = 1 := Fintype.card_unique
  change Fintype.card {c : LatticeCoset Λ ⅄ // ¬ c = 0} = _
  rw [hcompl, hzero, ← Nat.card_eq_fintype_card, hQ]

end IntersectionCounting

end TorusTripod

end Papers.arxiv_2111_01891
