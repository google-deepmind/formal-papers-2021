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

public import Papers.arxiv_2111_01891.IntersectionsRegions

/-!
# Transverse Torus Tripod Witnesses (`n = 1` and `n = 2`)

Instantiates `HasOnlyTransverseSelfIntersections`, `ncard_selfIntersectionSet_eq`, and
`card_connectedComponents_compl_image` on two concrete unit-square tripods:

* `gaussianUnitTripod` on `ℤ[i]` (`n = 1`, `0` self-intersections, `1` complement region).
* `checkerboardUnitTripod` on `ℤ + ℤ ((1 + i) / 2)` (`n = 2`, `1` self-intersection, `2` regions).

## Source correspondence

Non-vacuity witnesses for `\label{sec:triprop}` (`\label{prop:intersections}` and
`\label{prop:regions}`) of `Tripods_on_the_Torus_v7.tex`
(`arXiv:2111.01891v1`).

## Source notes

None.
-/

public section

open scoped EuclideanGeometry RealInnerProductSpace Real ComplexConjugate Topology Pointwise
open EuclideanGeometry

namespace Papers.arxiv_2111_01891

namespace TorusTripod

section ConcreteWitnesses

/-- Concrete `n = 1` witness on `ℤ[i]`: `gaussianUnitTripod` has only transverse
self-intersections (`0` self-intersections) and `1` complement region. -/
theorem gaussianUnitTripod_intersections_regions :
    HasOnlyTransverseSelfIntersections gaussianUnitTripod ∧
      (selfIntersectionSet gaussianUnitTripod).ncard = 0 ∧
      Nat.card (ConnectedComponents
        ((gaussianUnitTripod.image)ᶜ : Set (FlatTorus gaussianIntLattice))) = 1 := by
  obtain ⟨hspan, _, hind⟩ := gaussianUnitTripod_properties
  obtain ⟨htr, hsi⟩ := hasOnlyTransverseSelfIntersections_of_spanningLattice_eq hspan
  exact ⟨htr, by rw [hsi, Set.ncard_empty],
    (card_connectedComponents_compl_image htr).trans hind⟩

/-- The index-`2` superlattice `ℤ + ℤ ((1 + i) / 2)` containing `ℤ[i]`. -/
noncomputable def checkerboardGaussianLattice : Submodule ℤ ℂ :=
  Submodule.span ℤ ({(1 : ℂ), (1 + Complex.I) / 2} : Set ℂ)

/-- Definitional formula for `checkerboardGaussianLattice`. -/
theorem checkerboardGaussianLattice_def :
    checkerboardGaussianLattice =
      Submodule.span ℤ ({(1 : ℂ), (1 + Complex.I) / 2} : Set ℂ) := by rfl

private lemma im_checkerboard_pair :
    0 < (starRingEnd ℂ (1 : ℂ) * ((1 + Complex.I) / 2)).im := by simp

/-- Discrete topology on `checkerboardGaussianLattice`. -/
instance instDiscreteTopologyCheckerboardGaussianLattice :
    DiscreteTopology checkerboardGaussianLattice :=
  discreteTopology_span_pair im_checkerboard_pair

/-- Full `ℤ`-lattice instance on `checkerboardGaussianLattice`. -/
instance instIsZLatticeCheckerboardGaussianLattice :
    IsZLattice ℝ checkerboardGaussianLattice :=
  isZLattice_span_pair im_checkerboard_pair

private lemma one_I_mem_checkerboardGaussianLattice :
    (1 : ℂ) ∈ checkerboardGaussianLattice ∧ Complex.I ∈ checkerboardGaussianLattice := by
  have h1 : (1 : ℂ) ∈ checkerboardGaussianLattice := Submodule.subset_span (Set.mem_insert _ _)
  have hw : (1 + Complex.I) / 2 ∈ checkerboardGaussianLattice :=
    Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  exact ⟨h1, by
    convert checkerboardGaussianLattice.sub_mem (checkerboardGaussianLattice.add_mem hw hw) h1
      using 1
    ring⟩

/-- The canonical inscribed tripod of `Δ(0, 1, i)` on `FlatTorus checkerboardGaussianLattice`
(`n = 2`). -/
noncomputable def checkerboardUnitTripod : TorusTripod checkerboardGaussianLattice :=
  (canonicalLiftEquiv checkerboardGaussianLattice).symm
    ⟨((1 : ℂ), Complex.I), one_I_mem_canonLiftPair
      one_I_mem_checkerboardGaussianLattice.1 one_I_mem_checkerboardGaussianLattice.2⟩

/-- Canonical lift pair of `checkerboardUnitTripod` is `(1, i)`. -/
@[simp] theorem canonicalLiftEquiv_checkerboardUnitTripod :
    ((canonicalLiftEquiv checkerboardGaussianLattice checkerboardUnitTripod).1 : ℂ × ℂ) =
      (1, Complex.I) :=
  congrArg Subtype.val ((canonicalLiftEquiv checkerboardGaussianLattice).apply_symm_apply _)

/-- Concrete `n = 2` witness on `checkerboardGaussianLattice`: `checkerboardUnitTripod` has
lattice index `2`, only transverse self-intersections, `1` self-intersection, and `2` complement
regions. -/
theorem checkerboardUnitTripod_intersections_regions :
    latticeIndex checkerboardGaussianLattice checkerboardUnitTripod = 2 ∧
      HasOnlyTransverseSelfIntersections checkerboardUnitTripod ∧
      (selfIntersectionSet checkerboardUnitTripod).ncard = 1 ∧
      Nat.card (ConnectedComponents
        ((checkerboardUnitTripod.image)ᶜ : Set (FlatTorus checkerboardGaussianLattice))) = 2 := by
  let Λ := checkerboardGaussianLattice; let ⅄ := checkerboardUnitTripod
  have hpair : ((canonicalLiftEquiv Λ ⅄).1 : ℂ × ℂ) = (1, Complex.I) :=
    canonicalLiftEquiv_checkerboardUnitTripod
  have hz_eq : canonZ Λ ⅄ = 1 := congrArg Prod.fst hpair
  have hw_eq : canonW Λ ⅄ = Complex.I := congrArg Prod.snd hpair
  have hspan : spanningLattice Λ ⅄ = gaussianIntLattice := by
    rw [spanningLattice_def, hpair, gaussianIntLattice_def]
  have hcov : ZLattice.covolume checkerboardGaussianLattice MeasureTheory.volume = 1 / 2 := by
    rw [checkerboardGaussianLattice_def, covolume_span_pair_eq_im im_checkerboard_pair]; simp
  have hind : latticeIndex Λ ⅄ = 2 := by
    have hmul := latticeIndex_mul_covolume Λ ⅄
    rw [show ZLattice.covolume Λ MeasureTheory.volume = 1 / 2 from hcov,
      tripodVolume_def, hspan, covolume_gaussianIntLattice] at hmul
    exact_mod_cast (by linarith : (latticeIndex Λ ⅄ : ℝ) = 2)
  have hre_im (q : ℝ × ℝ) :
      ((tripodCoord Λ ⅄).symm q).re = q.1 ∧ ((tripodCoord Λ ⅄).symm q).im = q.2 := by
    rw [tripodCoord_symm_apply, hz_eq, hw_eq]; simp [Complex.real_smul]
  let c₀ : ℝ := (3 - √3) / 6
  have hsqrt3_gt : (3 / 2 : ℝ) < √3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt3_lt : √3 < 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hc0_pos : 0 < c₀ := by dsimp [c₀]; linarith
  have hc0_lt : c₀ < 1 / 4 := by dsimp [c₀]; linarith
  have hp_eq : tripodCenter2 Λ ⅄ = (c₀, c₀) := by
    apply (tripodCoord Λ ⅄).symm.injective
    rw [tripodCenter2_def, ContinuousLinearEquiv.symm_apply_apply]
    apply Complex.ext
    · rw [(hre_im _).1, hz_eq, hw_eq, torricelliFermatPoint_unitI]; simp [c₀]
    · rw [(hre_im _).2, hz_eq, hw_eq, torricelliFermatPoint_unitI]; simp [c₀]
  have hnot_lat {q : ℝ × ℝ} (h : (-1 < 2 * q.1 ∧ 2 * q.1 < 1 ∧ q.1 ≠ 0) ∨
      (-1 < 2 * q.2 ∧ 2 * q.2 < 1 ∧ q.2 ≠ 0)) : (tripodCoord Λ ⅄).symm q ∉ Λ := fun hv ↦ by
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hv
    rw [← Int.cast_smul_eq_zsmul ℝ a, ← Int.cast_smul_eq_zsmul ℝ b] at hab
    have hr : 2 * ((tripodCoord Λ ⅄).symm q).re = ((2 * a + b : ℤ) : ℝ) := by
      rw [← hab]; simp [Complex.real_smul]; ring
    have hi : 2 * ((tripodCoord Λ ⅄).symm q).im = (b : ℝ) := by
      rw [← hab]; simp [Complex.real_smul]; ring
    rw [(hre_im q).1] at hr; rw [(hre_im q).2] at hi
    rcases h with ⟨h0, h1, hne⟩ | ⟨h0, h1, hne⟩
    · have ha0 : 2 * a + b = 0 := int_eq_zero_of_abs_lt_one (by linarith) (by linarith)
      exact hne (by linarith [show ((2 * a + b : ℤ) : ℝ) = 0 by exact_mod_cast ha0])
    · have hb0 : b = 0 := int_eq_zero_of_abs_lt_one (by linarith) (by linarith)
      exact hne (by linarith [show (b : ℝ) = 0 by exact_mod_cast hb0])
  have hnot_leg (i : Fin 3) {t : ℝ} (ht0 : -1 < t) (ht1 : t < 1) (ht : t ≠ 0) :
      (tripodCoord Λ ⅄).symm (t • legVec2 (c₀, c₀) i) ∉ Λ := by
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
    · refine hnot_lat (Or.inl ?_)
      simp only [legVec2_apply, corner2_zero, Prod.smul_fst, Prod.fst_sub, smul_eq_mul]
      exact ⟨by nlinarith, by nlinarith, mul_ne_zero ht (by linarith)⟩
    · refine hnot_lat (Or.inr ?_)
      simp only [legVec2_apply, corner2_one, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
      exact ⟨by nlinarith, by nlinarith, mul_ne_zero ht (by linarith)⟩
    · refine hnot_lat (Or.inl ?_)
      simp only [legVec2_apply, corner2_two, Prod.smul_fst, Prod.fst_sub, smul_eq_mul]
      exact ⟨by nlinarith, by nlinarith, mul_ne_zero ht (by linarith)⟩
  have htr : HasOnlyTransverseSelfIntersections ⅄ := by
    nth_rw 1 [← mk_canonRep Λ ⅄]; rw [hasOnlyTransverseSelfIntersections_mk_iff,
      ImmersedTripod.hasOnlyTransverseSelfIntersections_def]
    have himm0 := canonRep_immersion_zero Λ ⅄
    refine ⟨?_, fun x hx ↦ ?_, fun x hx y hy hxy heq ↦ ⟨?_, ?_⟩⟩
    · rw [himm0, Ne, torusMk_eq_zero_iff,
        show torricelliFermatPoint 0 (canonZ Λ ⅄) (canonW Λ ⅄) = (tripodCoord Λ ⅄).symm (c₀, c₀)
          from by
            rw [← hp_eq, tripodCenter2_def]
            exact ((tripodCoord Λ ⅄).symm_apply_apply _).symm]
      exact hnot_lat (Or.inl ⟨by linarith, by linarith, hc0_pos.ne'⟩)
    · let a := (openLegParamEquiv Λ ⅄).symm ⟨x, hx⟩
      have hxa : (openLegParamEquiv Λ ⅄ a).1 = x :=
        congrArg Subtype.val ((openLegParamEquiv Λ ⅄).apply_symm_apply _)
      obtain ⟨hr0, hr1⟩ := a.2.2
      rw [← hxa, himm0, canonRep_immersion_apply, Ne, torusMk_eq_zero_iff, Ne, torusMk_eq_iff]
      have hphi : canonPhi (canonZ Λ ⅄) (canonW Λ ⅄) (canonImPos Λ ⅄)
            (openLegParamEquiv Λ ⅄ a).1.1 =
          (tripodCoord Λ ⅄).symm ((c₀, c₀) + a.2.1 • legVec2 (c₀, c₀) a.1) :=
        (tripodCoord Λ ⅄).injective
          (by rw [tripodCoord_canonPhi_openLeg, ContinuousLinearEquiv.apply_symm_apply, hp_eq])
      have hsub : canonPhi (canonZ Λ ⅄) (canonW Λ ⅄) (canonImPos Λ ⅄)
            (openLegParamEquiv Λ ⅄ a).1.1 -
          torricelliFermatPoint 0 (canonZ Λ ⅄) (canonW Λ ⅄) =
          (tripodCoord Λ ⅄).symm (a.2.1 • legVec2 (c₀, c₀) a.1) :=
        (tripodCoord Λ ⅄).injective (by
          rw [map_sub, tripodCoord_canonPhi_openLeg, ContinuousLinearEquiv.apply_symm_apply,
            ← tripodCenter2_def, hp_eq]; ext <;> dsimp <;> ring)
      rw [hsub, hphi]; refine ⟨?_, hnot_leg a.1 (by linarith) hr1 hr0.ne'⟩
      rcases a with ⟨i, r, _⟩
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
      · refine hnot_lat (Or.inl ?_)
        simp only [legVec2_apply, corner2_zero, Prod.fst_add, Prod.smul_fst, Prod.fst_sub,
          smul_eq_mul]
        exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
      · refine hnot_lat (Or.inr ?_)
        simp only [legVec2_apply, corner2_one, Prod.snd_add, Prod.smul_snd, Prod.snd_sub,
          smul_eq_mul]
        exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
      · refine hnot_lat (Or.inl ?_)
        simp only [legVec2_apply, corner2_two, Prod.fst_add, Prod.smul_fst, Prod.fst_sub,
          smul_eq_mul]
        exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
    · intro i s₁ hs₁ s₂ hs₂ hxs₁ hys₂
      have hℓ := (canonRep Λ ⅄).lengths_pos i
      let r₁ := s₁ / (canonRep Λ ⅄).lengths i; let r₂ := s₂ / (canonRep Λ ⅄).lengths i
      have hr_ne : r₁ ≠ r₂ := fun h ↦ hxy (Subtype.ext <| by
        rw [hxs₁, hys₂, show s₁ = r₁ * (canonRep Λ ⅄).lengths i from
          (div_mul_cancel₀ _ hℓ.ne').symm, show s₂ = r₂ * (canonRep Λ ⅄).lengths i from
          (div_mul_cancel₀ _ hℓ.ne').symm, h])
      rw [canonRep_immersion_apply, canonRep_immersion_apply, torusMk_eq_iff] at heq
      have hdiff_eq : canonPhi (canonZ Λ ⅄) (canonW Λ ⅄) (canonImPos Λ ⅄) x.1 -
          canonPhi (canonZ Λ ⅄) (canonW Λ ⅄) (canonImPos Λ ⅄) y.1 =
          (tripodCoord Λ ⅄).symm ((r₁ - r₂) • legVec2 (c₀, c₀) i) :=
        (tripodCoord Λ ⅄).injective (by
          rw [map_sub, ContinuousLinearEquiv.apply_symm_apply, hxs₁, hys₂,
            show s₁ = r₁ * canonLengths (canonZ Λ ⅄) (canonW Λ ⅄) i by
              rw [← canonRep_lengths]; exact (div_mul_cancel₀ _ hℓ.ne').symm,
            show s₂ = r₂ * canonLengths (canonZ Λ ⅄) (canonW Λ ⅄) i by
              rw [← canonRep_lengths]; exact (div_mul_cancel₀ _ hℓ.ne').symm,
            tripodCoord_canonPhi_leg, tripodCoord_canonPhi_leg, hp_eq]; ext <;> dsimp <;> ring)
      rw [hdiff_eq] at heq
      exact hnot_leg i (by linarith [(div_pos hs₁.1 hℓ), (div_lt_one hℓ).mpr hs₂.2])
        (by linarith [(div_lt_one hℓ).mpr hs₁.2, (div_pos hs₂.1 hℓ)]) (sub_ne_zero.mpr hr_ne) heq
    · intro z hz hzx
      obtain ⟨hs₁, hs₂, hs₀⟩ := tripodCenter2_bounds Λ ⅄
      have hopen_eq {u v : metricTripodGraph (canonRep Λ ⅄).lengths}
          (hu : u ∈ metricTripodOpenLegs _) (hv : v ∈ metricTripodOpenLegs _)
          (hsp : canonPhi (canonZ Λ ⅄) (canonW Λ ⅄) (canonImPos Λ ⅄) u.1 -
            canonPhi (canonZ Λ ⅄) (canonW Λ ⅄) (canonImPos Λ ⅄) v.1 ∈ spanningLattice Λ ⅄) :
          u = v := by
        let au := (openLegParamEquiv Λ ⅄).symm ⟨u, hu⟩
        let av := (openLegParamEquiv Λ ⅄).symm ⟨v, hv⟩
        have hu' : (openLegParamEquiv Λ ⅄ au).1 = u :=
          congrArg Subtype.val ((openLegParamEquiv Λ ⅄).apply_symm_apply _)
        have hv' : (openLegParamEquiv Λ ⅄ av).1 = v :=
          congrArg Subtype.val ((openLegParamEquiv Λ ⅄).apply_symm_apply _)
        rw [← hu', ← hv'] at hsp; obtain ⟨m, hm⟩ := (mem_spanningLattice_iff_intVec2 Λ ⅄ _).mp hsp
        rw [map_sub, tripodCoord_canonPhi_openLeg, tripodCoord_canonPhi_openLeg] at hm
        rcases stdTripod2_embedded_mod_int hs₁ hs₂ hs₀ au.2.2.1.le au.2.2.2
          av.2.2.1.le av.2.2.2 hm with ⟨hr0, _⟩ | ⟨hi, hr⟩
        · linarith [au.2.2.1]
        · have hab : au = av := Prod.ext hi (Subtype.ext hr)
          rw [← hu', ← hv', hab]
      have hcoset2 {d₁ d₂ : ℂ} (hd₁ : d₁ ∈ Λ) (hd₂ : d₂ ∈ Λ) :
          d₁ ∈ spanningLattice Λ ⅄ ∨ d₂ ∈ spanningLattice Λ ⅄ ∨
            d₁ - d₂ ∈ spanningLattice Λ ⅄ := by
        rw [hspan]; obtain ⟨a₁, b₁, rfl⟩ := Submodule.mem_span_pair.mp hd₁
        obtain ⟨a₂, b₂, rfl⟩ := Submodule.mem_span_pair.mp hd₂
        have hgi (m n : ℤ) : (m : ℂ) + (n : ℂ) * Complex.I ∈ gaussianIntLattice := by
          rw [gaussianIntLattice_def, Submodule.mem_span_pair]
          exact ⟨m, n, by simp [zsmul_eq_mul]⟩
        rcases Int.even_or_odd b₁ with ⟨k₁, rfl⟩ | ⟨k₁, rfl⟩
        · exact Or.inl (by
            convert hgi (a₁ + k₁) k₁ using 1
            simp only [zsmul_eq_mul]; push_cast; ring)
        · rcases Int.even_or_odd b₂ with ⟨k₂, rfl⟩ | ⟨k₂, rfl⟩
          · exact Or.inr (Or.inl (by
              convert hgi (a₂ + k₂) k₂ using 1
              simp only [zsmul_eq_mul]; push_cast; ring))
          · exact Or.inr (Or.inr (by
              convert hgi (a₁ - a₂ + k₁ - k₂) (k₁ - k₂) using 1
              simp only [zsmul_eq_mul]; push_cast; ring))
      let Φ := canonPhi (canonZ Λ ⅄) (canonW Λ ⅄) (canonImPos Λ ⅄)
      have hzx_mem : Φ z.1 - Φ x.1 ∈ Λ := by
        rw [canonRep_immersion_apply, canonRep_immersion_apply, torusMk_eq_iff] at hzx; exact hzx
      have hyx_mem : Φ y.1 - Φ x.1 ∈ Λ := by
        rw [canonRep_immersion_apply, canonRep_immersion_apply, torusMk_eq_iff] at heq
        convert Λ.neg_mem heq using 1; ring
      rcases hcoset2 hzx_mem hyx_mem with h1 | h2 | h3
      · exact Or.inl (hopen_eq hz hx h1)
      · exact (hxy (hopen_eq hy hx h2).symm).elim
      · exact Or.inr (hopen_eq hz hy (by convert h3 using 1; ring))
  exact ⟨hind, htr, by rw [ncard_selfIntersectionSet_eq htr, hind],
    (card_connectedComponents_compl_image htr).trans hind⟩

end ConcreteWitnesses


end TorusTripod

end Papers.arxiv_2111_01891
