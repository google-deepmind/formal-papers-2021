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

public import Papers.arxiv_2111_01891.SelfIntersections
import Mathlib.Analysis.Convex.Topology

/-!
# Fundamental Hexagonal Cells for Torus Tripods

Formalizes the coordinate covering projection `pi2 : ℝ × ℝ → FlatTorus Λ`, open convex hexagonal
cells `hexCell Λ ⅄ m`, coordinate bounds `cellLower` and `cellUpper`, canonical anchor point
`cellMinPt Λ ⅄ m`, inward ray direction `torusAnchorDir`, and boundary-leg lemmas for
`\label{sec:triprop}` (`\label{prop:regions}`, lines 513–541) of
`Tripods_on_the_Torus_v7.tex` (`arXiv:2111.01891v1`).
-/

public section

open scoped EuclideanGeometry RealInnerProductSpace Real ComplexConjugate Topology Pointwise
open EuclideanGeometry

namespace Papers.arxiv_2111_01891

namespace TorusTripod

section HexagonalCells

private lemma card_latticeCoset (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ] (⅄ : TorusTripod Λ) :
    Nat.card (LatticeCoset Λ ⅄) = latticeIndex Λ ⅄ := by rw [latticeIndex_def]; rfl

private lemma finite_latticeCoset (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ] (⅄ : TorusTripod Λ) :
    Finite (LatticeCoset Λ ⅄) :=
  Nat.finite_of_card_ne_zero (card_latticeCoset Λ ⅄ ▸ (latticeIndex_pos Λ ⅄).ne')

/-- Covering projection `ℝ × ℝ → FlatTorus Λ` in tripod coordinates `tripodCoord Λ ⅄`. -/
noncomputable def pi2 (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ]
    (⅄ : TorusTripod Λ) (x : ℝ × ℝ) : FlatTorus Λ :=
  torusMk Λ ((tripodCoord Λ ⅄).symm x)

/-- Definitional formula for `pi2`. -/
theorem pi2_def (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ] (⅄ : TorusTripod Λ) :
    pi2 Λ ⅄ = fun x ↦ torusMk Λ ((tripodCoord Λ ⅄).symm x) := by rfl

/-- Continuity of the coordinate covering map `pi2 Λ ⅄`. -/
theorem continuous_pi2 (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ] (⅄ : TorusTripod Λ) :
    Continuous (pi2 Λ ⅄) := (continuous_torusMk Λ).comp (tripodCoord Λ ⅄).symm.continuous

/-- The coordinate covering map `pi2 Λ ⅄` is an open map. -/
theorem isOpenMap_pi2 (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ] (⅄ : TorusTripod Λ) :
    IsOpenMap (pi2 Λ ⅄) :=
  (QuotientAddGroup.isOpenMap_coe : IsOpenMap (torusMk Λ)).comp (tripodCoord Λ ⅄).symm.isOpenMap

/-- Surjectivity of the coordinate covering map `pi2 Λ ⅄`. -/
theorem surjective_pi2 (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ] (⅄ : TorusTripod Λ) :
    Function.Surjective (pi2 Λ ⅄) := (torusMk_surjective Λ).comp (tripodCoord Λ ⅄).symm.surjective

/-- Preimage lattice of `Λ` in `ℝ × ℝ` under `(tripodCoord Λ ⅄).symm`. -/
def latGamma (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ] (⅄ : TorusTripod Λ) :
    Set (ℝ × ℝ) := {γ | (tripodCoord Λ ⅄).symm γ ∈ Λ}

/-- Membership characterization for `latGamma`. -/
@[simp] theorem mem_latGamma_iff {Λ : Submodule ℤ ℂ} [DiscreteTopology Λ]
    {⅄ : TorusTripod Λ} {γ : ℝ × ℝ} :
    γ ∈ latGamma Λ ⅄ ↔ (tripodCoord Λ ⅄).symm γ ∈ Λ := by rfl

/-- Fiber equivalence for `pi2 Λ ⅄` modulo `latGamma Λ ⅄`. -/
theorem pi2_eq_iff {Λ : Submodule ℤ ℂ} [DiscreteTopology Λ] {⅄ : TorusTripod Λ}
    {x y : ℝ × ℝ} : pi2 Λ ⅄ x = pi2 Λ ⅄ y ↔ x - y ∈ latGamma Λ ⅄ := by
  change torusMk Λ ((tripodCoord Λ ⅄).symm x) = torusMk Λ ((tripodCoord Λ ⅄).symm y) ↔
    (tripodCoord Λ ⅄).symm (x - y) ∈ Λ
  rw [torusMk_eq_iff, ← map_sub]

private noncomputable def cosetOutC (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ]
    (⅄ : TorusTripod Λ) (c : LatticeCoset Λ ⅄) : Λ := by
  classical exact if c = 0 then 0 else Quotient.out c

private lemma mk_cosetOutC (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ] (⅄ : TorusTripod Λ)
    (c : LatticeCoset Λ ⅄) : QuotientAddGroup.mk (cosetOutC Λ ⅄ c) = c := by
  classical
  dsimp [cosetOutC]; split_ifs with hc
  · exact hc.symm
  · exact QuotientAddGroup.out_eq' c

/-- Chosen representative in `ℝ × ℝ` for `c : LatticeCoset Λ ⅄`, mapping `0 ↦ (0, 0)`. -/
noncomputable def cosetRep (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ]
    (⅄ : TorusTripod Λ) (c : LatticeCoset Λ ⅄) : ℝ × ℝ :=
  tripodCoord Λ ⅄ (cosetOutC Λ ⅄ c : ℂ)

/-- The zero coset has representative `(0, 0)`. -/
@[simp] theorem cosetRep_zero (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ] (⅄ : TorusTripod Λ) :
    cosetRep Λ ⅄ 0 = (0, 0) := by
  classical
  dsimp [cosetRep, cosetOutC]
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), ZeroMemClass.coe_zero, map_zero]
  rfl

/-- Every coset-shifted integer lattice vector lies in `latGamma Λ ⅄`. -/
theorem cosetRep_add_intVec2_mem (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ]
    (⅄ : TorusTripod Λ) (c : LatticeCoset Λ ⅄) (k : ℤ × ℤ) :
    cosetRep Λ ⅄ c + intVec2 k ∈ latGamma Λ ⅄ := by
  change (tripodCoord Λ ⅄).symm (tripodCoord Λ ⅄ (cosetOutC Λ ⅄ c : ℂ) + intVec2 k) ∈ Λ
  rw [map_add, ContinuousLinearEquiv.symm_apply_apply]
  exact Λ.add_mem (cosetOutC Λ ⅄ c).2
    (spanningLattice_le Λ ⅄ ((mem_spanningLattice_iff_intVec2 Λ ⅄ _).mpr
      ⟨k, ContinuousLinearEquiv.apply_symm_apply _ _⟩))

/-- Decomposition of `latGamma Λ ⅄` into coset representatives plus integer lattice shifts. -/
theorem mem_latGamma_iff_cosetRep (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ]
    (⅄ : TorusTripod Λ) (γ : ℝ × ℝ) :
    γ ∈ latGamma Λ ⅄ ↔ ∃ c : LatticeCoset Λ ⅄, ∃ k : ℤ × ℤ, γ = cosetRep Λ ⅄ c + intVec2 k := by
  refine ⟨fun hγ ↦ ?_, fun ⟨c, k, h⟩ ↦ h ▸ cosetRep_add_intVec2_mem Λ ⅄ c k⟩
  let w : Λ := ⟨(tripodCoord Λ ⅄).symm γ, hγ⟩
  let c : LatticeCoset Λ ⅄ := QuotientAddGroup.mk w
  have hsp : (w : ℂ) - (cosetOutC Λ ⅄ c : ℂ) ∈ spanningLattice Λ ⅄ := by
    have hm : -(cosetOutC Λ ⅄ c : ℂ) + w.1 ∈ spanningLattice Λ ⅄ :=
      QuotientAddGroup.eq.mp (mk_cosetOutC Λ ⅄ c)
    convert hm using 1; ring
  obtain ⟨k, hk⟩ := (mem_spanningLattice_iff_intVec2 Λ ⅄ _).mp hsp
  refine ⟨c, k, ?_⟩
  rw [map_sub, ContinuousLinearEquiv.apply_symm_apply] at hk
  dsimp [cosetRep]; ext <;> [have h := congrArg Prod.fst hk; have h := congrArg Prod.snd hk] <;>
    (dsimp at h ⊢; linarith)

/-- `pi2 Λ ⅄` maps `tripodCenter2 Λ ⅄` to `⅄.tripodPoint`. -/
theorem pi2_tripodCenter2 (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ] (⅄ : TorusTripod Λ) :
    pi2 Λ ⅄ (tripodCenter2 Λ ⅄) = ⅄.tripodPoint := by
  nth_rw 3 [← mk_canonRep Λ ⅄]; rw [tripodPoint_mk, canonRep_immersion_zero]
  dsimp [pi2]; rw [tripodCenter2_def, ContinuousLinearEquiv.symm_apply_apply]

/-- `pi2 Λ ⅄` along open leg `i` agrees with `(canonRep Λ ⅄).immersion`. -/
theorem pi2_legVec2_open (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ] (⅄ : TorusTripod Λ)
    (i : Fin 3) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    pi2 Λ ⅄ (tripodCenter2 Λ ⅄ + r • legVec2 (tripodCenter2 Λ ⅄) i) =
      (canonRep Λ ⅄).immersion (openLegParamEquiv Λ ⅄ (i, ⟨r, hr⟩)).1 := by
  rw [canonRep_immersion_apply, pi2, ← tripodCoord_canonPhi_openLeg Λ ⅄ (i, ⟨r, hr⟩),
    ContinuousLinearEquiv.symm_apply_apply]

/-- `pi2 Λ ⅄` maps every leg endpoint (`r = 1`) to `0 : FlatTorus Λ`. -/
theorem pi2_legVec2_one (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ] (⅄ : TorusTripod Λ)
    (i : Fin 3) :
    pi2 Λ ⅄ (tripodCenter2 Λ ⅄ + (1 : ℝ) • legVec2 (tripodCenter2 Λ ⅄) i) = 0 := by
  rw [one_smul, legVec2_apply, add_sub_cancel, pi2, torusMk_eq_zero_iff, tripodCoord_symm_corner2]
  fin_cases i <;> [exact Λ.zero_mem; exact (canonicalLiftEquiv Λ ⅄).2.1;
    exact (canonicalLiftEquiv Λ ⅄).2.2.1]

private lemma pi2_mem_image_iff (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ] (⅄ : TorusTripod Λ)
    (x : ℝ × ℝ) :
    pi2 Λ ⅄ x ∈ ⅄.image ↔ ∃ γ ∈ latGamma Λ ⅄, x - γ ∈ stdTripod2 (tripodCenter2 Λ ⅄) := by
  nth_rw 1 [← mk_canonRep Λ ⅄]; rw [image_mk]; constructor
  · rintro ⟨y, hy⟩
    have hℓ : ∀ i, 0 < (canonRep Λ ⅄).lengths i := (canonRep Λ ⅄).lengths_pos
    obtain ⟨i, s, hs, hval⟩ := mem_metricTripodGraph_iff.mp y.2
    let r := s / (canonRep Λ ⅄).lengths i
    have hr : r ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg hs.1 (hℓ i).le, (div_le_one (hℓ i)).mpr hs.2⟩
    let q := tripodCenter2 Λ ⅄ + r • legVec2 (tripodCenter2 Λ ⅄) i
    have hpi_q : pi2 Λ ⅄ q = pi2 Λ ⅄ x := by
      have hs_eq : s = r * canonLengths (canonZ Λ ⅄) (canonW Λ ⅄) i := by
        rw [← canonRep_lengths]; exact (div_mul_cancel₀ s (hℓ i).ne').symm
      rw [← hy, canonRep_immersion_apply, hval, hs_eq]
      dsimp only [pi2, q]
      rw [← tripodCoord_canonPhi_leg Λ ⅄ i r, ContinuousLinearEquiv.symm_apply_apply]
    exact ⟨x - q, pi2_eq_iff.mp hpi_q.symm, by rw [sub_sub_cancel]; exact ⟨i, r, hr, rfl⟩⟩
  · rintro ⟨γ, hγ, i, r, hr, hxeq⟩
    have hℓ : ∀ j, 0 < (canonRep Λ ⅄).lengths j := (canonRep Λ ⅄).lengths_pos
    let y : metricTripodGraph (canonRep Λ ⅄).lengths :=
      ⟨((r * (canonRep Λ ⅄).lengths i : ℝ) : ℂ) * tripodLegVec i,
        mem_metricTripodGraph_iff.mpr ⟨i, r * (canonRep Λ ⅄).lengths i,
          ⟨mul_nonneg hr.1 (hℓ i).le, by nlinarith [hr.2, hℓ i]⟩, rfl⟩⟩
    refine ⟨y, ?_⟩
    have hy_pi : (canonRep Λ ⅄).immersion y = pi2 Λ ⅄ (x - γ) := by
      rw [hxeq, canonRep_immersion_apply, pi2, ← tripodCoord_canonPhi_leg Λ ⅄ i r,
        ContinuousLinearEquiv.symm_apply_apply]
      dsimp [y]; rw [canonRep_lengths]
    refine hy_pi.trans (pi2_eq_iff.mpr ?_)
    change (tripodCoord Λ ⅄).symm ((x - γ) - x) ∈ Λ
    rw [show (x - γ) - x = -γ by ext <;> dsimp <;> ring, map_neg]
    exact Λ.neg_mem hγ

/-- Open convex hexagonal cell in `ℝ × ℝ` indexed by `m : LatticeCoset Λ ⅄ → ℤ × ℤ`. -/
noncomputable def hexCell (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ] (⅄ : TorusTripod Λ)
    (m : LatticeCoset Λ ⅄ → ℤ × ℤ) : Set (ℝ × ℝ) :=
  {x | ∀ c, x - (cosetRep Λ ⅄ c + intVec2 (m c)) ∈ hexRegion (tripodCenter2 Λ ⅄)}

/-- Membership characterization for `hexCell`. -/
@[simp] theorem mem_hexCell_iff {Λ : Submodule ℤ ℂ} [DiscreteTopology Λ] {⅄ : TorusTripod Λ}
    {m : LatticeCoset Λ ⅄ → ℤ × ℤ} {x : ℝ × ℝ} :
    x ∈ hexCell Λ ⅄ m ↔
      ∀ c, x - (cosetRep Λ ⅄ c + intVec2 (m c)) ∈ hexRegion (tripodCenter2 Λ ⅄) := by rfl

/-- Every hexagonal cell `hexCell Λ ⅄ m` is open in `ℝ × ℝ`. -/
theorem isOpen_hexCell (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ] (⅄ : TorusTripod Λ)
    (m : LatticeCoset Λ ⅄ → ℤ × ℤ) : IsOpen (hexCell Λ ⅄ m) := by
  let _ := finite_latticeCoset Λ ⅄
  rw [show hexCell Λ ⅄ m = ⋂ c, (fun x ↦ x - (cosetRep Λ ⅄ c + intVec2 (m c))) ⁻¹'
      hexRegion (tripodCenter2 Λ ⅄) by ext; simp]
  exact isOpen_iInter_of_finite fun c ↦
    (isOpen_hexRegion _).preimage (continuous_id.sub continuous_const)

/-- Every hexagonal cell `hexCell Λ ⅄ m` is convex in `ℝ × ℝ`. -/
theorem convex_hexCell (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ] (⅄ : TorusTripod Λ)
    (m : LatticeCoset Λ ⅄ → ℤ × ℤ) : Convex ℝ (hexCell Λ ⅄ m) := by
  intro x hx y hy a b ha hb hab c
  convert convex_hexRegion (tripodCenter2 Λ ⅄) (hx c) (hy c) ha hb hab using 1
  ext <;> (dsimp; simp only [intVec2_apply])
  · linear_combination ((cosetRep Λ ⅄ c).1 + (m c).1) * hab
  · linear_combination ((cosetRep Λ ⅄ c).2 + (m c).2) * hab

/-- Partition of `pi2 Λ ⅄ ⁻¹' (⅄.image)ᶜ` into unique hexagonal cells `hexCell Λ ⅄ m`. -/
theorem notMem_image_iff_existsUnique_hexCell (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ]
    (⅄ : TorusTripod Λ) (x : ℝ × ℝ) :
    pi2 Λ ⅄ x ∉ ⅄.image ↔ ∃! m : LatticeCoset Λ ⅄ → ℤ × ℤ, x ∈ hexCell Λ ⅄ m := by
  obtain ⟨hs₁, hs₂, hs₀⟩ := tripodCenter2_bounds Λ ⅄
  rw [pi2_mem_image_iff]; constructor
  · intro hnot
    have hc (c : LatticeCoset Λ ⅄) :
        ∃! k : ℤ × ℤ, (x - cosetRep Λ ⅄ c) - intVec2 k ∈ hexRegion (tripodCenter2 Λ ⅄) :=
      (hexRegion_tiling_iff hs₁ hs₂ hs₀ _).mp fun k hk ↦ hnot
        ⟨cosetRep Λ ⅄ c + intVec2 k, cosetRep_add_intVec2_mem Λ ⅄ c k,
          by rwa [sub_add_eq_sub_sub]⟩
    refine ⟨fun c ↦ (hc c).choose, fun c ↦ ?_, fun m' hm' ↦ funext fun c ↦ ?_⟩
    · change x - (cosetRep Λ ⅄ c + intVec2 (hc c).choose) ∈ _
      rw [sub_add_eq_sub_sub]; exact (hc c).choose_spec.1
    · exact (hc c).choose_spec.2 (m' c) (by
        have h := hm' c; change x - (cosetRep Λ ⅄ c + intVec2 (m' c)) ∈ _ at h
        dsimp only; rwa [← sub_add_eq_sub_sub])
  · rintro ⟨m, hm, _⟩ ⟨γ, hγ, hstd⟩
    obtain ⟨c, k, rfl⟩ := (mem_latGamma_iff_cosetRep Λ ⅄ γ).mp hγ
    refine (hexRegion_tiling_iff hs₁ hs₂ hs₀ (x - cosetRep Λ ⅄ c)).mpr
      ⟨m c, ?_, fun k' hk' ↦ hexRegion_disjoint_int hs₁ hs₂ hs₀ hk' ?_⟩ k ?_
    · have h := hm c; change x - (cosetRep Λ ⅄ c + intVec2 (m c)) ∈ _ at h
      dsimp only; rwa [← sub_add_eq_sub_sub]
    · have h := hm c; change x - (cosetRep Λ ⅄ c + intVec2 (m c)) ∈ _ at h
      rwa [← sub_add_eq_sub_sub]
    · rwa [← sub_add_eq_sub_sub]

/-- Points in `hexCell Λ ⅄ m` project outside `⅄.image` under `pi2 Λ ⅄`. -/
theorem hexCell_notMem_image {Λ : Submodule ℤ ℂ} [DiscreteTopology Λ] {⅄ : TorusTripod Λ}
    {m : LatticeCoset Λ ⅄ → ℤ × ℤ} {x : ℝ × ℝ} (hx : x ∈ hexCell Λ ⅄ m) :
    pi2 Λ ⅄ x ∉ ⅄.image :=
  (notMem_image_iff_existsUnique_hexCell Λ ⅄ x).mpr
    ⟨m, hx, fun m' hm' ↦ funext fun c ↦
      hexRegion_disjoint_int (tripodCenter2_bounds Λ ⅄).1 (tripodCenter2_bounds Λ ⅄).2.1
        (tripodCenter2_bounds Λ ⅄).2.2
        (by rw [← sub_add_eq_sub_sub]; exact hm' c)
        (by rw [← sub_add_eq_sub_sub]; exact hx c)⟩

/-- Pairwise disjointness of distinct cells `hexCell Λ ⅄ m₁` and `hexCell Λ ⅄ m₂`. -/
theorem hexCell_eq_of_mem {Λ : Submodule ℤ ℂ} [DiscreteTopology Λ] {⅄ : TorusTripod Λ}
    {m₁ m₂ : LatticeCoset Λ ⅄ → ℤ × ℤ} {x : ℝ × ℝ}
    (hx₁ : x ∈ hexCell Λ ⅄ m₁) (hx₂ : x ∈ hexCell Λ ⅄ m₂) : m₁ = m₂ :=
  ((notMem_image_iff_existsUnique_hexCell Λ ⅄ x).mp (hexCell_notMem_image hx₁)).unique hx₁ hx₂

/-- Inverse map recovering `(x₁, x₂)` from `(hexF p 1 x, hexF p 2 x)`. -/
noncomputable def fromHex12 (p : ℝ × ℝ) (u₁ u₂ : ℝ) : ℝ × ℝ :=
  (((1 - p.1) * u₂ - p.1 * u₁) / (1 - p.1 - p.2),
    ((1 - p.2) * u₁ - p.2 * u₂) / (1 - p.1 - p.2))

/-- Evaluation of `hexF p j` on `fromHex12 p u₁ u₂`. -/
theorem hexF_fromHex12 {p : ℝ × ℝ} (hs₀ : p.1 + p.2 < 1) (u₁ u₂ : ℝ) :
    hexF p 0 (fromHex12 p u₁ u₂) = (p.2 * u₂ - p.1 * u₁) / (1 - p.1 - p.2) ∧
      hexF p 1 (fromHex12 p u₁ u₂) = u₁ ∧ hexF p 2 (fromHex12 p u₁ u₂) = u₂ := by
  have hs0_ne : 1 - p.1 - p.2 ≠ 0 := by linarith
  rw [hexF_zero_apply, hexF_one_apply, hexF_two_apply]; dsimp [fromHex12]
  refine ⟨?_, ?_, ?_⟩ <;> (field_simp [hs0_ne]; ring)

/-- Left inverse identity `fromHex12 p (hexF p 1 q) (hexF p 2 q) = q`. -/
theorem fromHex12_hexF {p : ℝ × ℝ} (hs₀ : p.1 + p.2 < 1) (q : ℝ × ℝ) :
    fromHex12 p (hexF p 1 q) (hexF p 2 q) = q := by
  have hs0_ne : 1 - p.1 - p.2 ≠ 0 := by linarith
  ext <;> dsimp [fromHex12] <;> rw [hexF_one_apply, hexF_two_apply] <;> (field_simp [hs0_ne]; ring)

/-- Finite set of all cosets in `LatticeCoset Λ ⅄`. -/
noncomputable def cosetFinset (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ]
    (⅄ : TorusTripod Λ) : Finset (LatticeCoset Λ ⅄) :=
  let _ : Fintype (LatticeCoset Λ ⅄) := Fintype.ofFinite _
  @Finset.univ _ ‹_›

/-- Every coset belongs to `cosetFinset Λ ⅄`. -/
theorem mem_cosetFinset (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ] (⅄ : TorusTripod Λ)
    (c : LatticeCoset Λ ⅄) : c ∈ cosetFinset Λ ⅄ := by
  let _ : Fintype (LatticeCoset Λ ⅄) := Fintype.ofFinite _
  dsimp [cosetFinset]; exact Finset.mem_univ c

/-- `cosetFinset Λ ⅄` is nonempty. -/
theorem cosetFinset_nonempty (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ]
    (⅄ : TorusTripod Λ) : (cosetFinset Λ ⅄).Nonempty := ⟨0, mem_cosetFinset Λ ⅄ 0⟩

/-- Shifted coset lattice vector `cosetRep Λ ⅄ c + intVec2 (m c)`. -/
noncomputable def cellG (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ] (⅄ : TorusTripod Λ)
    (m : LatticeCoset Λ ⅄ → ℤ × ℤ) (c : LatticeCoset Λ ⅄) : ℝ × ℝ :=
  cosetRep Λ ⅄ c + intVec2 (m c)

/-- Evaluation of `cellG`. -/
@[simp] theorem cellG_apply (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ] (⅄ : TorusTripod Λ)
    (m : LatticeCoset Λ ⅄ → ℤ × ℤ) (c : LatticeCoset Λ ⅄) :
    cellG Λ ⅄ m c = cosetRep Λ ⅄ c + intVec2 (m c) := by rfl

/-- Lower bound of `hexCell Λ ⅄ m` in the `j`-th `hexF` coordinate. -/
noncomputable def cellLower (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ] (⅄ : TorusTripod Λ)
    (m : LatticeCoset Λ ⅄ → ℤ × ℤ) (j : Fin 3) : ℝ :=
  (cosetFinset Λ ⅄).sup' (cosetFinset_nonempty Λ ⅄) fun c ↦
    hexF (tripodCenter2 Λ ⅄) j (cellG Λ ⅄ m c) + hexLower (tripodCenter2 Λ ⅄) j

/-- Upper bound of `hexCell Λ ⅄ m` in the `j`-th `hexF` coordinate. -/
noncomputable def cellUpper (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ] (⅄ : TorusTripod Λ)
    (m : LatticeCoset Λ ⅄ → ℤ × ℤ) (j : Fin 3) : ℝ :=
  (cosetFinset Λ ⅄).inf' (cosetFinset_nonempty Λ ⅄) fun c ↦
    hexF (tripodCenter2 Λ ⅄) j (cellG Λ ⅄ m c) + hexUpper (tripodCenter2 Λ ⅄) j

/-- Characterization of `x ∈ hexCell Λ ⅄ m` via `cellLower` and `cellUpper` bounds. -/
theorem mem_hexCell_iff_bounds (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ] (⅄ : TorusTripod Λ)
    (m : LatticeCoset Λ ⅄ → ℤ × ℤ) (x : ℝ × ℝ) :
    x ∈ hexCell Λ ⅄ m ↔
      ∀ j : Fin 3, cellLower Λ ⅄ m j < hexF (tripodCenter2 Λ ⅄) j x ∧
        hexF (tripodCenter2 Λ ⅄) j x < cellUpper Λ ⅄ m j := by
  dsimp only [cellLower, cellUpper]
  simp only [Finset.sup'_lt_iff, Finset.lt_inf'_iff, mem_cosetFinset, forall_const, hexCell]
  refine ⟨fun hx j ↦ ⟨fun c ↦ ?_, fun c ↦ ?_⟩, fun h c j ↦ ?_⟩
  · have := (hx c j).1; rw [map_sub] at this
    change _ < _ - hexF _ j (cellG Λ ⅄ m c) at this; linarith
  · have := (hx c j).2; rw [map_sub] at this
    change _ - hexF _ j (cellG Λ ⅄ m c) < _ at this; linarith
  · rw [map_sub]; change hexLower _ j < hexF _ j x - hexF _ j (cellG Λ ⅄ m c) ∧
      hexF _ j x - hexF _ j (cellG Λ ⅄ m c) < hexUpper _ j
    exact ⟨by linarith [(h j).1 c], by linarith [(h j).2 c]⟩

/-- Canonical boundary anchor point of `hexCell Λ ⅄ m`. -/
noncomputable def cellMinPt (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ] (⅄ : TorusTripod Λ)
    (m : LatticeCoset Λ ⅄ → ℤ × ℤ) : ℝ × ℝ :=
  let p := tripodCenter2 Λ ⅄; let s₀ := 1 - p.1 - p.2
  fromHex12 p
    (max (cellLower Λ ⅄ m 1) ((p.2 * cellLower Λ ⅄ m 2 - s₀ * cellUpper Λ ⅄ m 0) / p.1))
    (max (cellLower Λ ⅄ m 2) ((p.1 * cellLower Λ ⅄ m 1 + s₀ * cellLower Λ ⅄ m 0) / p.2))

/-- Definitional formula for `cellMinPt`. -/
theorem cellMinPt_def (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ] (⅄ : TorusTripod Λ)
    (m : LatticeCoset Λ ⅄ → ℤ × ℤ) :
    cellMinPt Λ ⅄ m =
      let p := tripodCenter2 Λ ⅄; let s₀ := 1 - p.1 - p.2
      fromHex12 p
        (max (cellLower Λ ⅄ m 1) ((p.2 * cellLower Λ ⅄ m 2 - s₀ * cellUpper Λ ⅄ m 0) / p.1))
        (max (cellLower Λ ⅄ m 2)
          ((p.1 * cellLower Λ ⅄ m 1 + s₀ * cellLower Λ ⅄ m 0) / p.2)) := by rfl

private lemma shiftM_sp {Λ : Submodule ℤ ℂ} [DiscreteTopology Λ] {⅄ : TorusTripod Λ}
    {γ : ℝ × ℝ} (hγ : γ ∈ latGamma Λ ⅄) (c' : LatticeCoset Λ ⅄) :
    let cγ : LatticeCoset Λ ⅄ := QuotientAddGroup.mk ⟨(tripodCoord Λ ⅄).symm γ, hγ⟩
    (cosetOutC Λ ⅄ c' : ℂ) - (tripodCoord Λ ⅄).symm γ -
      (cosetOutC Λ ⅄ (c' - cγ) : ℂ) ∈ spanningLattice Λ ⅄ := by
  let cγ : LatticeCoset Λ ⅄ := QuotientAddGroup.mk ⟨(tripodCoord Λ ⅄).symm γ, hγ⟩
  have heq : QuotientAddGroup.mk (⟨(cosetOutC Λ ⅄ c' : ℂ) - (tripodCoord Λ ⅄).symm γ,
      Λ.sub_mem (cosetOutC Λ ⅄ c').2 hγ⟩ : Λ) = c' - cγ := by
    change QuotientAddGroup.mk (cosetOutC Λ ⅄ c' - ⟨_, hγ⟩) = _
    rw [QuotientAddGroup.mk_sub, mk_cosetOutC]
  have hm : -(cosetOutC Λ ⅄ (c' - cγ) : ℂ) +
      ((cosetOutC Λ ⅄ c' : ℂ) - (tripodCoord Λ ⅄).symm γ) ∈ spanningLattice Λ ⅄ :=
    QuotientAddGroup.eq.mp ((mk_cosetOutC Λ ⅄ (c' - cγ)).trans heq.symm)
  convert hm using 1; ring

/-- Re-indexing of cell integer shifts `m` under translation by `γ ∈ latGamma Λ ⅄`. -/
noncomputable def shiftM {Λ : Submodule ℤ ℂ} [DiscreteTopology Λ] {⅄ : TorusTripod Λ}
    {γ : ℝ × ℝ} (hγ : γ ∈ latGamma Λ ⅄) (m : LatticeCoset Λ ⅄ → ℤ × ℤ)
    (c' : LatticeCoset Λ ⅄) : ℤ × ℤ :=
  let cγ : LatticeCoset Λ ⅄ := QuotientAddGroup.mk ⟨(tripodCoord Λ ⅄).symm γ, hγ⟩
  let δ := ((mem_spanningLattice_iff_intVec2 Λ ⅄ _).mp (shiftM_sp hγ c')).choose
  ((m (c' - cγ)).1 - δ.1, (m (c' - cγ)).2 - δ.2)

private lemma cellG_shiftM {Λ : Submodule ℤ ℂ} [DiscreteTopology Λ] {⅄ : TorusTripod Λ}
    {γ : ℝ × ℝ} (hγ : γ ∈ latGamma Λ ⅄) (m : LatticeCoset Λ ⅄ → ℤ × ℤ)
    (c' : LatticeCoset Λ ⅄) :
    let cγ : LatticeCoset Λ ⅄ := QuotientAddGroup.mk ⟨(tripodCoord Λ ⅄).symm γ, hγ⟩
    cellG Λ ⅄ (shiftM hγ m) c' = cellG Λ ⅄ m (c' - cγ) + γ := by
  let cγ : LatticeCoset Λ ⅄ := QuotientAddGroup.mk ⟨(tripodCoord Λ ⅄).symm γ, hγ⟩
  let w : ℂ := (cosetOutC Λ ⅄ c' : ℂ) - (tripodCoord Λ ⅄).symm γ -
    (cosetOutC Λ ⅄ (c' - cγ) : ℂ)
  have hδ : tripodCoord Λ ⅄ w =
      intVec2 ((mem_spanningLattice_iff_intVec2 Λ ⅄ w).mp (shiftM_sp hγ c')).choose :=
    ((mem_spanningLattice_iff_intVec2 Λ ⅄ w).mp (shiftM_sp hγ c')).choose_spec
  have hδ' : tripodCoord Λ ⅄ (cosetOutC Λ ⅄ c' : ℂ) - γ -
      tripodCoord Λ ⅄ (cosetOutC Λ ⅄ (c' - cγ) : ℂ) =
      intVec2 ((mem_spanningLattice_iff_intVec2 Λ ⅄ w).mp (shiftM_sp hγ c')).choose := by
    simpa only [w, map_sub, ContinuousLinearEquiv.apply_symm_apply] using hδ
  change cosetRep Λ ⅄ c' + intVec2 (shiftM hγ m c') = cosetRep Λ ⅄ (c' - cγ) + intVec2 _ + γ
  dsimp only [cosetRep, shiftM]
  ext <;> [have h := congrArg Prod.fst hδ'; have h := congrArg Prod.snd hδ'] <;>
    (simp only [intVec2_apply] at h ⊢; dsimp at h ⊢; push_cast; linarith)

/-- Translation covariance of `hexCell` under `latGamma Λ ⅄`. -/
theorem mem_hexCell_shiftM {Λ : Submodule ℤ ℂ} [DiscreteTopology Λ] {⅄ : TorusTripod Λ}
    {γ : ℝ × ℝ} (hγ : γ ∈ latGamma Λ ⅄) (m : LatticeCoset Λ ⅄ → ℤ × ℤ) (y : ℝ × ℝ) :
    y ∈ hexCell Λ ⅄ (shiftM hγ m) ↔ y - γ ∈ hexCell Λ ⅄ m := by
  let cγ : LatticeCoset Λ ⅄ := QuotientAddGroup.mk ⟨(tripodCoord Λ ⅄).symm γ, hγ⟩
  refine ⟨fun hy c ↦ ?_, fun hy c' ↦ ?_⟩
  · have h := hy (c + cγ); change y - cellG Λ ⅄ (shiftM hγ m) (c + cγ) ∈ _ at h
    rw [cellG_shiftM hγ m (c + cγ), add_sub_cancel_right] at h
    convert h using 1; ext <;> dsimp [cellG] <;> ring
  · change y - cellG Λ ⅄ (shiftM hγ m) c' ∈ _; rw [cellG_shiftM hγ m c']
    convert hy (c' - cγ) using 1; ext <;> dsimp [cellG] <;> ring

/-- Translation equivariance of `cellMinPt` under `latGamma Λ ⅄`. -/
theorem cellMinPt_shiftM {Λ : Submodule ℤ ℂ} [DiscreteTopology Λ] {⅄ : TorusTripod Λ}
    {γ : ℝ × ℝ} (hγ : γ ∈ latGamma Λ ⅄) (m : LatticeCoset Λ ⅄ → ℤ × ℤ) :
    cellMinPt Λ ⅄ (shiftM hγ m) = cellMinPt Λ ⅄ m + γ := by
  obtain ⟨hs₁, hs₂, hs₀⟩ := tripodCenter2_bounds Λ ⅄
  let p := tripodCenter2 Λ ⅄; let s₀ := 1 - p.1 - p.2
  let cγ : LatticeCoset Λ ⅄ := QuotientAddGroup.mk ⟨(tripodCoord Λ ⅄).symm γ, hγ⟩
  have hsup (G F : LatticeCoset Λ ⅄ → ℝ) (d : ℝ) (hGF : ∀ c', G c' = F (c' - cγ) + d) :
      (cosetFinset Λ ⅄).sup' (cosetFinset_nonempty Λ ⅄) G =
        (cosetFinset Λ ⅄).sup' (cosetFinset_nonempty Λ ⅄) F + d := by
    refine le_antisymm (Finset.sup'_le _ _ fun c' _ ↦ hGF c' ▸
      add_le_add_left (Finset.le_sup' F (mem_cosetFinset Λ ⅄ (c' - cγ))) d)
      (le_sub_iff_add_le.mp <| Finset.sup'_le _ _ fun c _ ↦ by
        have h1 := Finset.le_sup' G (mem_cosetFinset Λ ⅄ (c + cγ))
        rw [hGF, add_sub_cancel_right] at h1; linarith)
  have hinf (G F : LatticeCoset Λ ⅄ → ℝ) (d : ℝ) (hGF : ∀ c', G c' = F (c' - cγ) + d) :
      (cosetFinset Λ ⅄).inf' (cosetFinset_nonempty Λ ⅄) G =
        (cosetFinset Λ ⅄).inf' (cosetFinset_nonempty Λ ⅄) F + d := by
    refine le_antisymm (sub_le_iff_le_add.mp <| Finset.le_inf' _ _ fun c _ ↦ by
        have h1 := Finset.inf'_le G (mem_cosetFinset Λ ⅄ (c + cγ))
        rw [hGF, add_sub_cancel_right] at h1; linarith)
      (Finset.le_inf' _ _ fun c' _ ↦ hGF c' ▸
        add_le_add_left (Finset.inf'_le F (mem_cosetFinset Λ ⅄ (c' - cγ))) d)
  have hL (j : Fin 3) : cellLower Λ ⅄ (shiftM hγ m) j = cellLower Λ ⅄ m j + hexF p j γ :=
    hsup _ _ _ fun c' ↦ by rw [cellG_shiftM hγ m c', map_add]; ring
  have hU (j : Fin 3) : cellUpper Λ ⅄ (shiftM hγ m) j = cellUpper Λ ⅄ m j + hexF p j γ :=
    hinf _ _ _ fun c' ↦ by rw [cellG_shiftM hγ m c', map_add]; ring
  have hrel := (hexF_rel p γ).1
  have hu1 : (p.2 * cellLower Λ ⅄ (shiftM hγ m) 2 - s₀ * cellUpper Λ ⅄ (shiftM hγ m) 0) / p.1 =
      (p.2 * cellLower Λ ⅄ m 2 - s₀ * cellUpper Λ ⅄ m 0) / p.1 + hexF p 1 γ := by
    rw [hL 2, hU 0]
    have hsplit : p.2 * (cellLower Λ ⅄ m 2 + hexF p 2 γ) - s₀ * (cellUpper Λ ⅄ m 0 + hexF p 0 γ) =
        (p.2 * cellLower Λ ⅄ m 2 - s₀ * cellUpper Λ ⅄ m 0) +
          (p.2 * hexF p 2 γ - s₀ * hexF p 0 γ) := by ring
    rw [hsplit, add_div]; congr 1
    have hnum : p.2 * hexF p 2 γ - s₀ * hexF p 0 γ = p.1 * hexF p 1 γ := by
      change p.2 * hexF p 2 γ - (1 - p.1 - p.2) * hexF p 0 γ = _; linarith
    rw [hnum, mul_div_cancel_left₀ _ hs₁.ne']
  have hu2 : (p.1 * cellLower Λ ⅄ (shiftM hγ m) 1 + s₀ * cellLower Λ ⅄ (shiftM hγ m) 0) / p.2 =
      (p.1 * cellLower Λ ⅄ m 1 + s₀ * cellLower Λ ⅄ m 0) / p.2 + hexF p 2 γ := by
    rw [hL 1, hL 0]
    have hsplit : p.1 * (cellLower Λ ⅄ m 1 + hexF p 1 γ) + s₀ * (cellLower Λ ⅄ m 0 + hexF p 0 γ) =
        (p.1 * cellLower Λ ⅄ m 1 + s₀ * cellLower Λ ⅄ m 0) +
          (p.1 * hexF p 1 γ + s₀ * hexF p 0 γ) := by ring
    rw [hsplit, add_div]; congr 1
    have hnum : p.1 * hexF p 1 γ + s₀ * hexF p 0 γ = p.2 * hexF p 2 γ := by
      change p.1 * hexF p 1 γ + (1 - p.1 - p.2) * hexF p 0 γ = _; linarith
    rw [hnum, mul_div_cancel_left₀ _ hs₂.ne']
  dsimp only [cellMinPt]; change fromHex12 p _ _ = fromHex12 p _ _ + γ
  rw [hu1, hu2, hL 1, hL 2, max_add_add_right, max_add_add_right]
  nth_rw 3 [← fromHex12_hexF hs₀ γ]; dsimp [fromHex12]; ext <;> ring

/-- Inward ray direction into the unique cell anchored at `q : FlatTorus Λ`. -/
noncomputable def torusAnchorDir {Λ : Submodule ℤ ℂ} [DiscreteTopology Λ]
    {⅄ : TorusTripod Λ} (htr : HasOnlyTransverseSelfIntersections ⅄) (q : FlatTorus Λ) :
    ℝ × ℝ := by
  classical
  exact if hq : q ∈ selfIntersectionSet ⅄ then
    match ((posCrossEquivSelfInter htr).symm ⟨q, hq⟩).1.1.1 with
    | 0 => (1, 0) | 1 => tripodCenter2 Λ ⅄ | 2 => (0, 1)
  else tripodCenter2 Λ ⅄

/-- Evaluation of `torusAnchorDir` outside `selfIntersectionSet ⅄`. -/
@[simp] theorem torusAnchorDir_of_notMem {Λ : Submodule ℤ ℂ} [DiscreteTopology Λ]
    {⅄ : TorusTripod Λ} (htr : HasOnlyTransverseSelfIntersections ⅄) {q : FlatTorus Λ}
    (hq : q ∉ selfIntersectionSet ⅄) :
    torusAnchorDir htr q = tripodCenter2 Λ ⅄ := by
  classical
  dsimp [torusAnchorDir]
  exact dite_eq_right_of_eq_false (eq_false hq)

private lemma exists_Ioo_ray_in_interval {a b z d : ℝ}
    (ha : a < z ∨ (a = z ∧ 0 < d)) (hb : z < b ∨ (z = b ∧ d < 0)) :
    ∃ δ > (0 : ℝ), ∀ ε ∈ Set.Ioo 0 δ, a < z + ε * d ∧ z + ε * d < b := by
  let δ₁ : ℝ := if d < 0 then (a - z) / d else 1
  let δ₂ : ℝ := if 0 < d then (b - z) / d else 1
  have hδ₁ : 0 < δ₁ := by
    dsimp [δ₁]; split_ifs with hd
    · rcases ha with _ | ⟨rfl, _⟩ <;> [exact div_pos_of_neg_of_neg (by linarith) hd; linarith]
    · norm_num
  have hδ₂ : 0 < δ₂ := by
    dsimp [δ₂]; split_ifs with hd
    · rcases hb with _ | ⟨rfl, _⟩ <;> [exact div_pos (by linarith) hd; linarith]
    · norm_num
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun ε ⟨hε0, hε⟩ ↦ ⟨?_, ?_⟩⟩
  · have hε₁ : ε < δ₁ := lt_of_lt_of_le hε (min_le_left _ _)
    dsimp [δ₁] at hε₁; split_ifs at hε₁ with hd
    · nlinarith [(lt_div_iff_of_neg hd).mp hε₁]
    · push Not at hd; rcases ha with _ | ⟨rfl, _⟩ <;> nlinarith
  · have hε₂ : ε < δ₂ := lt_of_lt_of_le hε (min_le_right _ _)
    dsimp [δ₂] at hε₂; split_ifs at hε₂ with hd
    · nlinarith [(lt_div_iff₀ hd).mp hε₂]
    · push Not at hd; rcases hb with _ | ⟨rfl, _⟩ <;> nlinarith

/-- Perturbation of a boundary point `z` along `dir` into an open `hexF`-box `(L, U)`. -/
theorem exists_Ioo_ray_mem_box {p : ℝ × ℝ} {L U : Fin 3 → ℝ} {z dir : ℝ × ℝ}
    (h : ∀ j : Fin 3,
      (L j < hexF p j z ∨ (L j = hexF p j z ∧ 0 < hexF p j dir)) ∧
      (hexF p j z < U j ∨ (hexF p j z = U j ∧ hexF p j dir < 0))) :
    ∃ δ > (0 : ℝ), ∀ ε ∈ Set.Ioo 0 δ,
      ∀ j : Fin 3, L j < hexF p j (z + ε • dir) ∧ hexF p j (z + ε • dir) < U j := by
  choose δ hδ hbox using fun j ↦ exists_Ioo_ray_in_interval (h j).1 (h j).2
  refine ⟨min (δ 0) (min (δ 1) (δ 2)), lt_min (hδ 0) (lt_min (hδ 1) (hδ 2)), fun ε hε j ↦ ?_⟩
  rw [map_add, map_smul, smul_eq_mul]
  fin_cases j
  · exact hbox 0 ε ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩
  · exact hbox 1 ε ⟨hε.1, hε.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
  · exact hbox 2 ε ⟨hε.1, hε.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩

/-- Under `HasOnlyTransverseSelfIntersections ⅄`, open-leg points avoid `0` and `⅄.tripodPoint`. -/
theorem pi2_legVec2_ne {Λ : Submodule ℤ ℂ} [DiscreteTopology Λ] {⅄ : TorusTripod Λ}
    (htr : HasOnlyTransverseSelfIntersections ⅄) (i : Fin 3) {r : ℝ} :
    (0 ≤ r → r < 1 → pi2 Λ ⅄ (tripodCenter2 Λ ⅄ + r • legVec2 (tripodCenter2 Λ ⅄) i) ≠ 0) ∧
      (0 < r → r < 1 →
        pi2 Λ ⅄ (tripodCenter2 Λ ⅄ + r • legVec2 (tripodCenter2 Λ ⅄) i) ≠ ⅄.tripodPoint) := by
  have htc : (canonRep Λ ⅄).HasOnlyTransverseSelfIntersections := by
    rwa [← hasOnlyTransverseSelfIntersections_mk_iff, mk_canonRep]
  rw [ImmersedTripod.hasOnlyTransverseSelfIntersections_def] at htc
  have hpt : ⅄.tripodPoint = (canonRep Λ ⅄).immersion
      ⟨0, zero_mem_metricTripodGraph (fun j ↦ ((canonRep Λ ⅄).lengths_pos j).le)⟩ := by
    nth_rw 1 [← mk_canonRep Λ ⅄]; rw [tripodPoint_mk]
  refine ⟨fun hr0 hr1 ↦ ?_, fun hr0 hr1 ↦ ?_⟩
  · rcases eq_or_lt_of_le hr0 with rfl | hrpos
    · rw [zero_smul, add_zero, pi2_tripodCenter2, hpt]; exact htc.1
    · rw [pi2_legVec2_open Λ ⅄ i ⟨hrpos, hr1⟩]
      exact (htc.2.1 _ (openLegParamEquiv Λ ⅄ (i, ⟨r, hrpos, hr1⟩)).2).1
  · rw [pi2_legVec2_open Λ ⅄ i ⟨hr0, hr1⟩, hpt]
    exact (htc.2.1 _ (openLegParamEquiv Λ ⅄ (i, ⟨r, hr0, hr1⟩)).2).2

/-- Identification of `torusAnchorDir` at a positively oriented open-leg crossing. -/
theorem anchor_of_posCross_pi2 {Λ : Submodule ℤ ℂ} [DiscreteTopology Λ] {⅄ : TorusTripod Λ}
    (htr : HasOnlyTransverseSelfIntersections ⅄) {z : ℝ × ℝ} (k : Fin 3) {r₁ r₂ : ℝ}
    (hr₁ : r₁ ∈ Set.Ioo (0 : ℝ) 1) (hr₂ : r₂ ∈ Set.Ioo (0 : ℝ) 1)
    (hz₁ : pi2 Λ ⅄ z = pi2 Λ ⅄ (tripodCenter2 Λ ⅄ + r₁ • legVec2 (tripodCenter2 Λ ⅄) k))
    (hz₂ : pi2 Λ ⅄ z =
      pi2 Λ ⅄ (tripodCenter2 Λ ⅄ + r₂ • legVec2 (tripodCenter2 Λ ⅄) (nextFin3 k))) :
    pi2 Λ ⅄ z ∈ selfIntersectionSet ⅄ ∧
      torusAnchorDir htr (pi2 Λ ⅄ z) =
        match k with | 0 => (1, 0) | 1 => tripodCenter2 Λ ⅄ | 2 => (0, 1) := by
  classical
  rw [pi2_legVec2_open Λ ⅄ k hr₁] at hz₁
  rw [pi2_legVec2_open Λ ⅄ (nextFin3 k) hr₂] at hz₂
  let pc : PosCross Λ ⅄ := ⟨((k, ⟨r₁, hr₁⟩), (nextFin3 k, ⟨r₂, hr₂⟩)), rfl, hz₁.symm.trans hz₂⟩
  have hpc_val : (posCrossEquivSelfInter htr pc).1 = pi2 Λ ⅄ z := by
    rw [posCrossEquivSelfInter_apply_val]; exact hz₁.symm
  have hmem : pi2 Λ ⅄ z ∈ selfIntersectionSet ⅄ := hpc_val ▸ (posCrossEquivSelfInter htr pc).2
  refine ⟨hmem, ?_⟩
  have hsymm : (posCrossEquivSelfInter htr).symm ⟨pi2 Λ ⅄ z, hmem⟩ = pc :=
    (posCrossEquivSelfInter htr).symm_apply_eq.mpr (Subtype.ext hpc_val.symm)
  change (if hq : pi2 Λ ⅄ z ∈ selfIntersectionSet ⅄ then _ else _) = _
  rw [dite_eq_left_of_eq_true (eq_true hmem), hsymm]
  fin_cases k <;> rfl

/-- Algebraic cancellation for the `j = 0` coordinate in the left corner case of `cellMinPt`. -/
theorem fromHex12_caseL_hf0 {p : ℝ × ℝ} (hs₂ : 0 < p.2) (hs₀ : p.1 + p.2 < 1)
    (A₀ A₁ : ℝ) :
    (p.2 * ((p.1 * A₁ + (1 - p.1 - p.2) * A₀) / p.2) - p.1 * A₁) / (1 - p.1 - p.2) = A₀ := by
  have hs0_ne : 1 - p.1 - p.2 ≠ 0 := by linarith
  field_simp [hs₂.ne', hs0_ne]; ring

/-- Algebraic cancellation for the `j = 0` coordinate in the right corner case of `cellMinPt`. -/
theorem fromHex12_caseR_hf0 {p : ℝ × ℝ} (hs₁ : 0 < p.1) (hs₀ : p.1 + p.2 < 1)
    (B₀ A₂ : ℝ) :
    (p.2 * A₂ - p.1 * ((p.2 * A₂ - (1 - p.1 - p.2) * B₀) / p.1)) / (1 - p.1 - p.2) = B₀ := by
  have hs0_ne : 1 - p.1 - p.2 ≠ 0 := by linarith
  field_simp [hs₁.ne', hs0_ne]; ring

/-- Strict `hexF` signs for anchor directions `(1, 0)`, `p`, and `(0, 1)`. -/
theorem cellMinPt_spec_dir_pos {p : ℝ × ℝ} (hs₁ : 0 < p.1) (hs₂ : 0 < p.2)
    (hs₀ : p.1 + p.2 < 1) :
    (0 < hexF p 0 (1, 0) ∧ 0 < hexF p 1 (1, 0) ∧ 0 < hexF p 2 (1, 0)) ∧
    (0 < hexF p 1 p ∧ 0 < hexF p 2 p) ∧
    (hexF p 0 (0, 1) < 0 ∧ 0 < hexF p 1 (0, 1) ∧ 0 < hexF p 2 (0, 1)) := by
  rw [hexF_zero_apply, hexF_one_apply, hexF_two_apply, hexF_zero_apply, hexF_one_apply,
    hexF_two_apply, hexF_one_apply, hexF_two_apply]
  exact ⟨⟨by linarith, by linarith, by linarith⟩, ⟨by nlinarith, by nlinarith⟩,
    ⟨by linarith, by linarith, by linarith⟩⟩

/-- Each coset's lower bound is at most `cellLower Λ ⅄ m j`. -/
theorem le_cellLower (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ] (⅄ : TorusTripod Λ)
    (m : LatticeCoset Λ ⅄ → ℤ × ℤ) (j : Fin 3) (c : LatticeCoset Λ ⅄) :
    hexF (tripodCenter2 Λ ⅄) j (cellG Λ ⅄ m c) + hexLower (tripodCenter2 Λ ⅄) j ≤
      cellLower Λ ⅄ m j :=
  Finset.le_sup' (fun c' ↦ hexF (tripodCenter2 Λ ⅄) j (cellG Λ ⅄ m c') +
    hexLower (tripodCenter2 Λ ⅄) j) (mem_cosetFinset Λ ⅄ c)

/-- `cellUpper Λ ⅄ m j` is at most each coset's upper bound. -/
theorem cellUpper_le (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ] (⅄ : TorusTripod Λ)
    (m : LatticeCoset Λ ⅄ → ℤ × ℤ) (j : Fin 3) (c : LatticeCoset Λ ⅄) :
    cellUpper Λ ⅄ m j ≤
      hexF (tripodCenter2 Λ ⅄) j (cellG Λ ⅄ m c) + hexUpper (tripodCenter2 Λ ⅄) j :=
  Finset.inf'_le (fun c' ↦ hexF (tripodCenter2 Λ ⅄) j (cellG Λ ⅄ m c') +
    hexUpper (tripodCenter2 Λ ⅄) j) (mem_cosetFinset Λ ⅄ c)

/-- A boundary point achieving `cellLower Λ ⅄ m 1` projects onto leg `1`. -/
theorem hleg1_of_min {Λ : Submodule ℤ ℂ} [DiscreteTopology Λ] {⅄ : TorusTripod Λ}
    {m : LatticeCoset Λ ⅄ → ℤ × ℤ} {z : ℝ × ℝ}
    (hf1 : hexF (tripodCenter2 Λ ⅄) 1 z = cellLower Λ ⅄ m 1)
    (hf2_ge : cellLower Λ ⅄ m 2 ≤ hexF (tripodCenter2 Λ ⅄) 2 z)
    (hf0_lt : hexF (tripodCenter2 Λ ⅄) 0 z < cellUpper Λ ⅄ m 0) :
    ∃ r₁ ∈ Set.Ico (0 : ℝ) 1,
      pi2 Λ ⅄ z = pi2 Λ ⅄ (tripodCenter2 Λ ⅄ + r₁ • legVec2 (tripodCenter2 Λ ⅄) 1) := by
  obtain ⟨hs₁, hs₂, hs₀⟩ := tripodCenter2_bounds Λ ⅄; let p := tripodCenter2 Λ ⅄
  obtain ⟨c₁, _, hc₁⟩ := Finset.exists_mem_eq_sup' (cosetFinset_nonempty Λ ⅄)
    (fun c ↦ hexF p 1 (cellG Λ ⅄ m c) + hexLower p 1)
  have hB₀_ge := cellUpper_le Λ ⅄ m 0 c₁
  have hA₂_le := le_cellLower Λ ⅄ m 2 c₁
  change cellLower Λ ⅄ m 1 = hexF p 1 (cellG Λ ⅄ m c₁) + hexLower p 1 at hc₁
  simp only [hexLower_one, hexLower_two, hexUpper_zero] at hc₁ hB₀_ge hA₂_le
  let q₁ := z - cellG Λ ⅄ m c₁
  have hq1_1 : hexF p 1 q₁ = p.2 := by rw [map_sub, hf1, hc₁]; ring
  have hq1_2 : p.1 ≤ hexF p 2 q₁ := by rw [map_sub]; linarith
  have hq1_0a : 0 ≤ hexF p 0 q₁ := by nlinarith [(hexF_rel p q₁).1]
  have hq1_0b : hexF p 0 q₁ < p.2 := by rw [map_sub]; linarith
  refine ⟨hexF p 0 q₁ / p.2, ⟨div_nonneg hq1_0a hs₂.le, (div_lt_one hs₂).mpr hq1_0b⟩,
    pi2_eq_iff.mpr ?_⟩
  rw [← leg1_of_hexF hs₂ hq1_1, show z - q₁ = cellG Λ ⅄ m c₁ by ext <;> dsimp [q₁] <;> ring]
  exact cosetRep_add_intVec2_mem Λ ⅄ c₁ (m c₁)

/-- A boundary point achieving `cellLower Λ ⅄ m 2` projects onto leg `2`. -/
theorem hleg2_of_min {Λ : Submodule ℤ ℂ} [DiscreteTopology Λ] {⅄ : TorusTripod Λ}
    {m : LatticeCoset Λ ⅄ → ℤ × ℤ} {z : ℝ × ℝ}
    (hf2 : hexF (tripodCenter2 Λ ⅄) 2 z = cellLower Λ ⅄ m 2)
    (hf1_ge : cellLower Λ ⅄ m 1 ≤ hexF (tripodCenter2 Λ ⅄) 1 z)
    (hf0_gt : cellLower Λ ⅄ m 0 < hexF (tripodCenter2 Λ ⅄) 0 z) :
    ∃ r₂ ∈ Set.Ico (0 : ℝ) 1,
      pi2 Λ ⅄ z = pi2 Λ ⅄ (tripodCenter2 Λ ⅄ + r₂ • legVec2 (tripodCenter2 Λ ⅄) 2) := by
  obtain ⟨hs₁, hs₂, hs₀⟩ := tripodCenter2_bounds Λ ⅄; let p := tripodCenter2 Λ ⅄
  obtain ⟨c₂, _, hc₂⟩ := Finset.exists_mem_eq_sup' (cosetFinset_nonempty Λ ⅄)
    (fun c ↦ hexF p 2 (cellG Λ ⅄ m c) + hexLower p 2)
  have hA₀_le := le_cellLower Λ ⅄ m 0 c₂
  have hA₁_le := le_cellLower Λ ⅄ m 1 c₂
  change cellLower Λ ⅄ m 2 = hexF p 2 (cellG Λ ⅄ m c₂) + hexLower p 2 at hc₂
  simp only [hexLower_zero, hexLower_one, hexLower_two] at hc₂ hA₀_le hA₁_le
  let q₂ := z - cellG Λ ⅄ m c₂
  have hq2_2 : hexF p 2 q₂ = p.1 := by rw [map_sub, hf2, hc₂]; ring
  have hq2_1 : p.2 ≤ hexF p 1 q₂ := by rw [map_sub]; linarith
  have hq2_0a : -p.1 < hexF p 0 q₂ := by rw [map_sub]; linarith
  have hq2_0b : hexF p 0 q₂ ≤ 0 := by nlinarith [(hexF_rel p q₂).1]
  refine ⟨-hexF p 0 q₂ / p.1,
    ⟨div_nonneg (by linarith) hs₁.le, (div_lt_one hs₁).mpr (by linarith)⟩, pi2_eq_iff.mpr ?_⟩
  rw [← leg2_of_hexF hs₁ hq2_2, show z - q₂ = cellG Λ ⅄ m c₂ by ext <;> dsimp [q₂] <;> ring]
  exact cosetRep_add_intVec2_mem Λ ⅄ c₂ (m c₂)

/-- A boundary point achieving `cellLower Λ ⅄ m 0` projects onto open/endpoint leg `0`. -/
theorem hleg0_of_A0 {Λ : Submodule ℤ ℂ} [DiscreteTopology Λ] {⅄ : TorusTripod Λ}
    {m : LatticeCoset Λ ⅄ → ℤ × ℤ} {z : ℝ × ℝ}
    (hf0 : hexF (tripodCenter2 Λ ⅄) 0 z = cellLower Λ ⅄ m 0)
    (hf2_ge : cellLower Λ ⅄ m 2 ≤ hexF (tripodCenter2 Λ ⅄) 2 z)
    (hf1_lt : hexF (tripodCenter2 Λ ⅄) 1 z < cellUpper Λ ⅄ m 1) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ 1 ∧
      pi2 Λ ⅄ z = pi2 Λ ⅄ (tripodCenter2 Λ ⅄ + r₀ • legVec2 (tripodCenter2 Λ ⅄) 0) := by
  obtain ⟨hs₁, hs₂, hs₀⟩ := tripodCenter2_bounds Λ ⅄; let p := tripodCenter2 Λ ⅄
  obtain ⟨c₀, _, hc₀⟩ := Finset.exists_mem_eq_sup' (cosetFinset_nonempty Λ ⅄)
    (fun c ↦ hexF p 0 (cellG Λ ⅄ m c) + hexLower p 0)
  have hA₂_le := le_cellLower Λ ⅄ m 2 c₀
  have hB₁_ge := cellUpper_le Λ ⅄ m 1 c₀
  change cellLower Λ ⅄ m 0 = hexF p 0 (cellG Λ ⅄ m c₀) + hexLower p 0 at hc₀
  simp only [hexLower_zero, hexLower_two, hexUpper_one] at hc₀ hA₂_le hB₁_ge
  let q₀ := z - cellG Λ ⅄ m c₀
  have hq0_0 : hexF p 0 q₀ = -p.1 := by rw [map_sub, hf0, hc₀]; ring
  have hq0_2 : p.1 ≤ hexF p 2 q₀ := by rw [map_sub]; linarith
  have hq0_1b : hexF p 1 q₀ < 1 - p.1 + p.2 := by rw [map_sub]; linarith
  have hq0_1a : 1 - p.1 ≤ hexF p 1 q₀ := by nlinarith [(hexF_rel p q₀).1]
  refine ⟨(1 - p.1 + p.2 - hexF p 1 q₀) / p.2, div_pos (by linarith) hs₂,
    (div_le_one hs₂).mpr (by linarith), pi2_eq_iff.mpr ?_⟩
  rw [← (leg0_shift_of_hexF hs₁ hs₂).1 hq0_0,
    show z - (q₀ - intVec2 (0, 1)) = cosetRep Λ ⅄ c₀ + intVec2 ((m c₀).1, (m c₀).2 + 1) by
      ext <;> (dsimp [q₀, cellG]; simp only [intVec2_apply]; push_cast; ring)]
  exact cosetRep_add_intVec2_mem Λ ⅄ c₀ _

/-- A boundary point achieving `cellUpper Λ ⅄ m 0` projects onto open/endpoint leg `0`. -/
theorem hleg0_of_B0 {Λ : Submodule ℤ ℂ} [DiscreteTopology Λ] {⅄ : TorusTripod Λ}
    {m : LatticeCoset Λ ⅄ → ℤ × ℤ} {z : ℝ × ℝ}
    (hf0 : hexF (tripodCenter2 Λ ⅄) 0 z = cellUpper Λ ⅄ m 0)
    (hf1_ge : cellLower Λ ⅄ m 1 ≤ hexF (tripodCenter2 Λ ⅄) 1 z)
    (hf2_lt : hexF (tripodCenter2 Λ ⅄) 2 z < cellUpper Λ ⅄ m 2) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ 1 ∧
      pi2 Λ ⅄ z = pi2 Λ ⅄ (tripodCenter2 Λ ⅄ + r₀ • legVec2 (tripodCenter2 Λ ⅄) 0) := by
  obtain ⟨hs₁, hs₂, hs₀⟩ := tripodCenter2_bounds Λ ⅄; let p := tripodCenter2 Λ ⅄
  obtain ⟨c₀, _, hc₀⟩ := Finset.exists_mem_eq_inf' (cosetFinset_nonempty Λ ⅄)
    (fun c ↦ hexF p 0 (cellG Λ ⅄ m c) + hexUpper p 0)
  have hA₁_le := le_cellLower Λ ⅄ m 1 c₀
  have hB₂_ge := cellUpper_le Λ ⅄ m 2 c₀
  change cellUpper Λ ⅄ m 0 = hexF p 0 (cellG Λ ⅄ m c₀) + hexUpper p 0 at hc₀
  simp only [hexLower_one, hexUpper_zero, hexUpper_two] at hc₀ hA₁_le hB₂_ge
  let q₀ := z - cellG Λ ⅄ m c₀
  have hq0_0 : hexF p 0 q₀ = p.2 := by rw [map_sub, hf0, hc₀]; ring
  have hq0_1 : p.2 ≤ hexF p 1 q₀ := by rw [map_sub]; linarith
  have hq0_2b : hexF p 2 q₀ < 1 - p.2 + p.1 := by rw [map_sub]; linarith
  have hq0_2a : 1 - p.2 ≤ hexF p 2 q₀ := by nlinarith [(hexF_rel p q₀).1]
  refine ⟨(1 - p.2 + p.1 - hexF p 2 q₀) / p.1, div_pos (by linarith) hs₁,
    (div_le_one hs₁).mpr (by linarith), pi2_eq_iff.mpr ?_⟩
  rw [← (leg0_shift_of_hexF hs₁ hs₂).2 hq0_0,
    show z - (q₀ - intVec2 (1, 0)) = cosetRep Λ ⅄ c₀ + intVec2 ((m c₀).1 + 1, (m c₀).2) by
      ext <;> (dsimp [q₀, cellG]; simp only [intVec2_apply]; push_cast; ring)]
  exact cosetRep_add_intVec2_mem Λ ⅄ c₀ _

end HexagonalCells

end TorusTripod

end Papers.arxiv_2111_01891
