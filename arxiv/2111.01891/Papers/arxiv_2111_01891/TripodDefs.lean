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

public import Papers.arxiv_2111_01891.CanonicalLift
public import TauCeti.Algebra.Module.ZLattice.Prod.Basic
import Mathlib.Topology.Algebra.Order.ArchimedeanDiscrete

/-!
# Primitivity, Reducedness, and Tripod Counting

This module builds on `Papers.arxiv-2111.01891.CanonicalLift` to define scaling, primitivity
(`IsPrimitive`, `IsScaledCopy`, `isPrimitive_iff_not_isScaledCopy`), reducedness (`IsReduced`,
`IsNonReducedImmersed`), and counting sets/functions (`totalTripodCount`, `primitiveTripodCount`,
`nonReducedTripodCount`, `nonReducedPrimitiveTripodCount`, `reducedTripodCount`) with finiteness
proofs.

## Main declarations

* **Primitivity, reducedness, and counts**: `Papers.«arxiv-2111.01891».TorusTripod.nsmul`,
  `Papers.«arxiv-2111.01891».TorusTripod.IsScaledCopy`,
  `Papers.«arxiv-2111.01891».TorusTripod.isScaledCopy_iff_canonLiftPair`,
  `Papers.«arxiv-2111.01891».TorusTripod.IsPrimitive`,
  `Papers.«arxiv-2111.01891».TorusTripod.isPrimitive_iff_mem_primitiveSet`,
  `Papers.«arxiv-2111.01891».TorusTripod.isPrimitive_iff_not_isScaledCopy`,
  `Papers.«arxiv-2111.01891».TorusTripod.IsNonReducedImmersed`,
  `Papers.«arxiv-2111.01891».TorusTripod.IsReduced`,
  `Papers.«arxiv-2111.01891».TorusTripod.totalTripodSet`,
  `Papers.«arxiv-2111.01891».TorusTripod.primitiveTripodSet`,
  `Papers.«arxiv-2111.01891».TorusTripod.nonReducedTripodSet`,
  `Papers.«arxiv-2111.01891».TorusTripod.nonReducedPrimitiveTripodSet`,
  `Papers.«arxiv-2111.01891».TorusTripod.reducedTripodSet`,
  `Papers.«arxiv-2111.01891».TorusTripod.totalTripodCount`,
  `Papers.«arxiv-2111.01891».TorusTripod.primitiveTripodCount`,
  `Papers.«arxiv-2111.01891».TorusTripod.nonReducedTripodCount`,
  `Papers.«arxiv-2111.01891».TorusTripod.nonReducedPrimitiveTripodCount`,
  `Papers.«arxiv-2111.01891».TorusTripod.reducedTripodCount`,
  `Papers.«arxiv-2111.01891».TorusTripod.primitiveTripodCount_eq_reduced_add_nonReducedPrimitive`.

## Source correspondence

Formalizes the primitivity, reducedness, and tripod-counting definitions (`\label{def:tripod}`)
underlying `\label{lemma:latticepoint}`, `\label{theorem:main}`, `\label{theorem:AEreduced}`, and
`\label{theorem:MaximalReduced}` of `Tripods_on_the_Torus_v7.tex`
(`arXiv:2111.01891v1`).

## Source notes

None.
-/

public section

open scoped EuclideanGeometry RealInnerProductSpace Real ComplexConjugate Topology

namespace Papers.arxiv_2111_01891

namespace TorusTripod

open EuclideanGeometry

section PrimitivityAndCounting

private lemma canonLiftPair_smul {Λ : Submodule ℤ ℂ} {p : ℂ × ℂ} {c : ℝ} (hc : 0 < c)
    (hp : p ∈ CanonLiftPair Λ) (h1 : c • p.1 ∈ Λ) (h2 : c • p.2 ∈ Λ) :
    c • p ∈ CanonLiftPair Λ := by
  obtain ⟨_, _, him, hAng, harg0, harg1⟩ := hp
  obtain ⟨hpt, hS, hT1, hT2⟩ := torricelliCoords_smul (z := p.1) (w := p.2) hc
  have him' : 0 < (starRingEnd ℂ (c * p.1) * (c * p.2)).im := by
    rw [map_mul, Complex.conj_ofReal,
      show (c : ℂ) * starRingEnd ℂ p.1 * ((c : ℂ) * p.2) =
        ((c ^ 2 : ℝ) : ℂ) * (starRingEnd ℂ p.1 * p.2) by push_cast; ring, Complex.im_ofReal_mul]
    exact mul_pos (sq_pos_of_pos hc) him
  have hAng' : AllAnglesLtTwoPiDivThree 0 (c * p.1) (c * p.2) := by
    rw [allAnglesLtTwoPiDivThree_zero_iff_torricelliCoords him', hS, hT1, hT2]
    exact (allAnglesLtTwoPiDivThree_zero_iff_torricelliCoords him).mp hAng
  have harg' : Complex.arg (torricelliPoint (c * p.1) (c * p.2)) =
      Complex.arg (torricelliPoint p.1 p.2) := by rw [hpt, Complex.arg_real_mul _ hc]
  exact ⟨h1, h2, by simpa [Complex.real_smul] using him',
    by simpa [Complex.real_smul] using hAng',
    by simpa [Complex.real_smul, harg'] using harg0,
    by simpa [Complex.real_smul, harg'] using harg1⟩

/-- Positive integer scaling `k • ⅄` (`1 ≤ k`) of a geometric tripod on `FlatTorus Λ`. -/
noncomputable def nsmul {Λ : Submodule ℤ ℂ} [DiscreteTopology Λ] (k : ℕ) (hk : 1 ≤ k)
    (⅄ : TorusTripod Λ) : TorusTripod Λ :=
  let p := canonicalLiftEquiv Λ ⅄
  let hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  (canonicalLiftEquiv Λ).symm ⟨k • p.1, by
    simpa [← Nat.cast_smul_eq_nsmul ℝ] using canonLiftPair_smul hkpos p.2
      (by simpa [← Nat.cast_smul_eq_nsmul ℝ] using Λ.smul_mem k p.2.1)
      (by simpa [← Nat.cast_smul_eq_nsmul ℝ] using Λ.smul_mem k p.2.2.1)⟩

/-- Scaling `nsmul k hk ⅄` scales the canonical lattice lift pair by `k`. -/
theorem canonicalLiftEquiv_nsmul {Λ : Submodule ℤ ℂ} [DiscreteTopology Λ]
    (k : ℕ) (hk : 1 ≤ k) (⅄ : TorusTripod Λ) :
    ((canonicalLiftEquiv Λ (nsmul k hk ⅄)).1 : ℂ × ℂ) =
      k • ((canonicalLiftEquiv Λ ⅄).1 : ℂ × ℂ) := by
  dsimp only [nsmul]; rw [(canonicalLiftEquiv Λ).apply_symm_apply]

/-- Total length scales linearly under `nsmul`. -/
@[simp] theorem length_nsmul {Λ : Submodule ℤ ℂ} [DiscreteTopology Λ]
    (k : ℕ) (hk : 1 ≤ k) (⅄ : TorusTripod Λ) :
    (nsmul k hk ⅄).length = (k : ℝ) * ⅄.length := by
  rw [length_eq_norm_torricelliPoint, length_eq_norm_torricelliPoint,
    canonicalLiftEquiv_nsmul k hk ⅄]
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have h1 : (k • ((canonicalLiftEquiv Λ ⅄).1 : ℂ × ℂ)).1 =
      ((k : ℝ) : ℂ) * (canonicalLiftEquiv Λ ⅄).1.1 := by simp [nsmul_eq_mul]
  have h2 : (k • ((canonicalLiftEquiv Λ ⅄).1 : ℂ × ℂ)).2 =
      ((k : ℝ) : ℂ) * (canonicalLiftEquiv Λ ⅄).1.2 := by simp [nsmul_eq_mul]
  rw [h1, h2, (torricelliCoords_smul hkpos).1, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hkpos.le]

/-- `⅄` is a `c`-scaled copy of `⅄'` (`0 < c`) if representative lifts satisfy
`Φ(c z) = c Φ'(z)` with `Φ' (endpoint 0) = 0`. -/
@[expose] def IsScaledCopy {Λ : Submodule ℤ ℂ} (⅄ : TorusTripod Λ) (c : ℝ)
    (⅄' : TorusTripod Λ) : Prop :=
  0 < c ∧ ∃ (t : ImmersedTripod Λ) (t' : ImmersedTripod Λ) (Φ Φ' : ℂ ≃ᵢ ℂ),
    Quotient.mk (tripodEquivSetoid Λ) t = ⅄ ∧
    Quotient.mk (tripodEquivSetoid Λ) t' = ⅄' ∧
    t.lengths = (fun i ↦ c * t'.lengths i) ∧
    (∀ x : metricTripodGraph t.lengths, t.immersion x = torusMk Λ (Φ x.1)) ∧
    (∀ x' : metricTripodGraph t'.lengths, t'.immersion x' = torusMk Λ (Φ' x'.1)) ∧
    Φ' (metricTripodEndpoint t'.lengths 0) = 0 ∧
    ∀ z : ℂ, Φ ((c : ℂ) * z) = (c : ℂ) * Φ' z

/-- Characterization of `IsScaledCopy` in terms of `canonicalLiftEquiv`. -/
theorem isScaledCopy_iff_canonLiftPair {Λ : Submodule ℤ ℂ} [DiscreteTopology Λ]
    (⅄ ⅄' : TorusTripod Λ) (c : ℝ) :
    IsScaledCopy ⅄ c ⅄' ↔
      0 < c ∧ ((canonicalLiftEquiv Λ ⅄).1 : ℂ × ℂ) = c • ((canonicalLiftEquiv Λ ⅄').1 : ℂ × ℂ) := by
  have hc_end : ∀ (p p' : CanonLiftPair Λ) (hc : 0 < c),
      (p.1 : ℂ × ℂ) = c • (p'.1 : ℂ × ℂ) →
      canonLengths p.1.1 p.1.2 = (fun i ↦ c * canonLengths p'.1.1 p'.1.2 i) ∧
      ∀ z : ℂ, canonPhi p.1.1 p.1.2 p.2.2.2.1 ((c : ℂ) * z) =
        (c : ℂ) * canonPhi p'.1.1 p'.1.2 p'.2.2.2.1 z := fun p p' hc hsmul ↦ by
    have hp1 : p.1.1 = c * p'.1.1 := by simpa [Complex.real_smul] using congrArg Prod.fst hsmul
    have hp2 : p.1.2 = c * p'.1.2 := by simpa [Complex.real_smul] using congrArg Prod.snd hsmul
    obtain ⟨hpt, hS, hT1, hT2⟩ := torricelliCoords_smul (z := p'.1.1) (w := p'.1.2) hc
    rw [← hp1, ← hp2] at hpt hS hT1 hT2
    refine ⟨funext fun i ↦ ?_, fun z ↦ ?_⟩
    · fin_cases i <;>
        simp [canonLengths_zero, canonLengths_one, canonLengths_two, hpt,
          Complex.norm_real, Real.norm_of_nonneg hc.le, hS, hT1, hT2] <;>
        ring
    · rw [canonPhi_apply, canonPhi_apply, show torricelliFermatPoint 0 p.1.1 p.1.2 =
          (c : ℂ) * torricelliFermatPoint 0 p'.1.1 p'.1.2 by
            simp only [torricelliFermatPoint_def, zero_add, sub_zero, hpt, hS]; ring,
        hpt, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le]
      have hne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
      have hne' : (‖torricelliPoint p'.1.1 p'.1.2‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
        (norm_ne_zero_iff.mpr (torricelliPoint_ne_zero_of_im_pos p'.2.2.2.1))
      push_cast; field_simp [hne, hne']
  constructor
  · rintro ⟨hc, t, t', Φ, Φ', rfl, rfl, hlen, hΦ, hΦ', hend0', hscale⟩
    refine ⟨hc, ?_⟩
    let p' := canonicalLiftEquiv Λ (Quotient.mk (tripodEquivSetoid Λ) t')
    have ht'_eq : TripodEquiv t' (tripodOfCanonLiftPair Λ p') := Quotient.exact
      ((canonicalLiftEquiv Λ).symm_apply_apply (Quotient.mk (tripodEquivSetoid Λ) t') |>.symm.trans
        (canonicalLiftEquiv_symm_apply p'))
    obtain ⟨ψ', h0', himm'⟩ := ht'_eq
    obtain ⟨σ', hlen', hψ'_map⟩ := perm_of_isometryEquiv_metricTripodGraph t'.lengths_pos
      (tripodOfCanonLiftPair Λ p').lengths_pos ψ' h0'
    obtain ⟨Ψ', _, hΨ'_leg⟩ := exists_linearIsometry_tripodLegVec (fun i ↦ norm_tripodLegVec (σ' i))
      (fun i j hij ↦ inner_tripodLegVec_eq_neg_half (σ'.injective.ne hij))
    have hΨ'_eq : ∀ x' : metricTripodGraph t'.lengths, Ψ' x'.1 = (ψ' x').1 := fun x' ↦ by
      obtain ⟨i, s, hs, hx⟩ := mem_metricTripodGraph_iff.mp x'.2
      rw [show x' = ⟨(s : ℂ) * tripodLegVec i, mem_metricTripodGraph_iff.mpr ⟨i, s, hs, rfl⟩⟩ from
        Subtype.ext hx, hψ'_map i s hs]
      dsimp only; rw [← Complex.real_smul, map_smul, hΨ'_leg i, Complex.real_smul]
    let Φ_c' := canonPhi p'.1.1 p'.1.2 p'.2.2.2.1
    obtain ⟨v', hv'Λ, hv'_eq⟩ := lift_immersedTripod_unique (t := t') (Φ₁ := Φ')
      (Φ₂ := Ψ'.toIsometryEquiv.trans Φ_c') hΦ' (fun x' ↦ by
        rw [← himm' x', tripodOfCanonLiftPair_immersion_apply]
        change torusMk Λ (Φ_c' (ψ' x').1) = torusMk Λ (Φ_c' (Ψ' x'.1))
        rw [hΨ'_eq x'])
    have hend_map : ∀ i, Ψ' (metricTripodEndpoint t'.lengths i) =
        metricTripodEndpoint (canonLengths p'.1.1 p'.1.2) (σ' i) := fun i ↦ by
      rw [metricTripodEndpoint_def, ← Complex.real_smul, map_smul, hΨ'_leg i, Complex.real_smul,
        hlen' i, tripodOfCanonLiftPair_lengths, ← metricTripodEndpoint_def]
    have hΦ_end : ∀ i, Φ (metricTripodEndpoint t.lengths i) ∈ Λ := fun i ↦ by
      rw [← torusMk_eq_zero_iff,
        ← hΦ ⟨_, metricTripodEndpoint_mem_metricTripodGraph (t.lengths_pos i).le⟩]
      exact t.endpoints_map_zero i
    have hscale_end : ∀ i, Φ (metricTripodEndpoint t.lengths i) =
        (c : ℂ) * Φ' (metricTripodEndpoint t'.lengths i) := fun i ↦ by
      rw [metricTripodEndpoint_def, congrFun hlen i, Complex.ofReal_mul, mul_assoc,
        ← metricTripodEndpoint_def, hscale]
    have h_i0 := hv'_eq (metricTripodEndpoint t'.lengths (σ'.symm 0))
    simp only [IsometryEquiv.trans_apply, LinearIsometryEquiv.coe_toIsometryEquiv, hend_map,
      σ'.apply_symm_apply] at h_i0
    dsimp only [Φ_c'] at h_i0; rw [canonPhi_endpoint p'.2.2.2.1 0] at h_i0; dsimp only at h_i0
    have hcv'_Λ : (c : ℂ) * v' ∈ Λ := by
      rw [eq_neg_of_add_eq_zero_right h_i0.symm, mul_neg, ← hscale_end]
      exact Λ.neg_mem (hΦ_end _)
    have hcp'_mem1 : c • p'.1.1 ∈ Λ := by
      have hj := hv'_eq (metricTripodEndpoint t'.lengths (σ'.symm 1))
      simp only [IsometryEquiv.trans_apply, LinearIsometryEquiv.coe_toIsometryEquiv, hend_map,
        σ'.apply_symm_apply] at hj
      dsimp only [Φ_c'] at hj; rw [canonPhi_endpoint p'.2.2.2.1 1] at hj; dsimp only at hj
      rw [Complex.real_smul, hj, mul_add, ← hscale_end]; exact Λ.add_mem (hΦ_end _) hcv'_Λ
    have hcp'_mem2 : c • p'.1.2 ∈ Λ := by
      have hj := hv'_eq (metricTripodEndpoint t'.lengths (σ'.symm 2))
      simp only [IsometryEquiv.trans_apply, LinearIsometryEquiv.coe_toIsometryEquiv, hend_map,
        σ'.apply_symm_apply] at hj
      dsimp only [Φ_c'] at hj; rw [canonPhi_endpoint p'.2.2.2.1 2] at hj; dsimp only at hj
      rw [Complex.real_smul, hj, mul_add, ← hscale_end]; exact Λ.add_mem (hΦ_end _) hcv'_Λ
    let q_pair : CanonLiftPair Λ := ⟨c • p'.1, canonLiftPair_smul hc p'.2 hcp'_mem1 hcp'_mem2⟩
    obtain ⟨hq_len, hq_phi⟩ := hc_end q_pair p' hc rfl
    have ht_equiv : TripodEquiv t (tripodOfCanonLiftPair Λ q_pair) := by
      have hlen_t : ∀ i, t.lengths i = (tripodOfCanonLiftPair Λ q_pair).lengths (σ' i) := fun i ↦ by
        rw [congrFun hlen i, hlen' i, tripodOfCanonLiftPair_lengths, tripodOfCanonLiftPair_lengths]
        exact (congrFun hq_len (σ' i)).symm
      refine ⟨graphEquivOfLinearIsometry Ψ' σ' hΨ'_leg hlen_t,
        Subtype.ext (by rw [graphEquivOfLinearIsometry_apply]; simp), fun x ↦ ?_⟩
      have hinv : ∀ z : ℂ, (c : ℂ) * (((c⁻¹ : ℝ) : ℂ) * z) = z := fun z ↦ by
        rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hc.ne', Complex.ofReal_one, one_mul]
      rw [tripodOfCanonLiftPair_immersion_apply, graphEquivOfLinearIsometry_apply]
      have hΨ_c : Ψ' x.1 = (c : ℂ) * Ψ' (((c⁻¹ : ℝ) : ℂ) * x.1) := by
        nth_rw 1 [← hinv x.1, ← Complex.real_smul, map_smul, Complex.real_smul]
      have hv_z : canonPhi p'.1.1 p'.1.2 p'.2.2.2.1 (Ψ' (((c⁻¹ : ℝ) : ℂ) * x.1)) =
          Φ' (((c⁻¹ : ℝ) : ℂ) * x.1) + v' := hv'_eq (((c⁻¹ : ℝ) : ℂ) * x.1)
      rw [hΦ x, hΨ_c, hq_phi, hv_z]
      nth_rw 2 [← hinv x.1]; rw [hscale (((c⁻¹ : ℝ) : ℂ) * x.1), torusMk_eq_iff,
        show (c : ℂ) * (Φ' (↑c⁻¹ * x.1) + v') - (c : ℂ) * Φ' (↑c⁻¹ * x.1) = (c : ℂ) * v' by ring]
      exact hcv'_Λ
    have hq_eq : canonicalLiftEquiv Λ (Quotient.mk (tripodEquivSetoid Λ) t) = q_pair :=
      (canonicalLiftEquiv Λ).eq_symm_apply.mp (by
        rw [canonicalLiftEquiv_symm_apply]; exact Quotient.sound ht_equiv)
    rw [hq_eq]
  · rintro ⟨hc, hsmul⟩
    let p := canonicalLiftEquiv Λ ⅄; let p' := canonicalLiftEquiv Λ ⅄'
    obtain ⟨hlen_c, hphi_c⟩ := hc_end p p' hc hsmul
    refine ⟨hc, tripodOfCanonLiftPair Λ p, tripodOfCanonLiftPair Λ p',
      canonPhi p.1.1 p.1.2 p.2.2.2.1, canonPhi p'.1.1 p'.1.2 p'.2.2.2.1,
      (canonicalLiftEquiv_symm_apply p).symm.trans ((canonicalLiftEquiv Λ).symm_apply_apply ⅄),
      (canonicalLiftEquiv_symm_apply p').symm.trans ((canonicalLiftEquiv Λ).symm_apply_apply ⅄'),
      ?_, fun _ ↦ tripodOfCanonLiftPair_immersion_apply _ _ _,
      fun _ ↦ tripodOfCanonLiftPair_immersion_apply _ _ _, ?_, hphi_c⟩
    · rw [tripodOfCanonLiftPair_lengths, tripodOfCanonLiftPair_lengths]; exact hlen_c
    · rw [tripodOfCanonLiftPair_lengths, canonPhi_endpoint]

/-- Scaling `nsmul k hk ⅄` is a geometric `k`-scaled copy of `⅄`. -/
theorem isScaledCopy_nsmul {Λ : Submodule ℤ ℂ} [DiscreteTopology Λ]
    (k : ℕ) (hk : 1 ≤ k) (⅄ : TorusTripod Λ) :
    IsScaledCopy (nsmul k hk ⅄) (k : ℝ) ⅄ :=
  (isScaledCopy_iff_canonLiftPair _ _ _).mpr ⟨by exact_mod_cast (by omega : 0 < k),
    by simpa [← Nat.cast_smul_eq_nsmul ℝ] using canonicalLiftEquiv_nsmul k hk ⅄⟩

/-- A geometric tripod on `FlatTorus Λ` is primitive if it is not a `k`-fold scaled copy `k • ⅄'`
with `k ≥ 2`. -/
def IsPrimitive {Λ : Submodule ℤ ℂ} [DiscreteTopology Λ] (⅄ : TorusTripod Λ) : Prop :=
  ¬ ∃ (k : ℕ) (hk : 2 ≤ k), ∃ ⅄' : TorusTripod Λ, ⅄ = nsmul k (by omega) ⅄'

/-- Definitional characterization of `TorusTripod.IsPrimitive`. -/
theorem isPrimitive_def {Λ : Submodule ℤ ℂ} [DiscreteTopology Λ] (⅄ : TorusTripod Λ) :
    IsPrimitive ⅄ ↔ ¬ ∃ (k : ℕ) (hk : 2 ≤ k), ∃ ⅄' : TorusTripod Λ, ⅄ = nsmul k (by omega) ⅄' := by
  rfl

private lemma isZLattice_of_canonLiftPair {Λ : Submodule ℤ ℂ} [DiscreteTopology Λ]
    (p : CanonLiftPair Λ) : IsZLattice ℝ Λ := by
  refine ⟨eq_top_iff.mpr fun x _ ↦ ?_⟩
  let z := p.1.1; let w := p.1.2; have him : 0 < (starRingEnd ℂ z * w).im := p.2.2.2.1
  have hdet : z.re * w.im - z.im * w.re = (starRingEnd ℂ z * w).im := by
    simp [Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
  have hD : z.re * w.im - z.im * w.re ≠ 0 := by linarith
  have hD' : w.im * z.re - w.re * z.im ≠ 0 := fun h ↦ hD (by linear_combination h)
  have hx : x = ((x.re * w.im - x.im * w.re) / (z.re * w.im - z.im * w.re)) • z +
      ((z.re * x.im - z.im * x.re) / (z.re * w.im - z.im * w.re)) • w := by
    apply Complex.ext
    · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]; field_simp [hD, hD']; ring
    · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero]; field_simp [hD, hD']; ring
  rw [hx]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span p.2.1))
    (Submodule.smul_mem _ _ (Submodule.subset_span p.2.2.1))

/-- Primitivity of `⅄` is equivalent to its canonical lift pair `(z, w)` lying in
`ZLattice.primitiveSet (Λ.prod Λ)`. -/
theorem isPrimitive_iff_mem_primitiveSet {Λ : Submodule ℤ ℂ} [DiscreteTopology Λ]
    (⅄ : TorusTripod Λ) :
    IsPrimitive ⅄ ↔ ((canonicalLiftEquiv Λ ⅄).1 : ℂ × ℂ) ∈ ZLattice.primitiveSet (Λ.prod Λ) := by
  have : IsZLattice ℝ Λ := isZLattice_of_canonLiftPair (canonicalLiftEquiv Λ ⅄)
  have : Module.Free ℤ (Λ.prod Λ) := ZLattice.module_free ℝ (Λ.prod Λ)
  let p := canonicalLiftEquiv Λ ⅄
  have hp_mem : p.1 ∈ Λ.prod Λ := ⟨p.2.1, p.2.2.1⟩
  have hp_ne : p.1 ≠ 0 := fun h0 ↦ by have h1 := p.2.2.2.1; simp [h0] at h1
  rw [ZLattice.mem_primitiveSet_iff_forall_nsmul]
  constructor
  · intro hprim; refine ⟨hp_mem, hp_ne, fun k w hwL hkw ↦ ?_⟩
    rcases eq_or_ne k 0 with rfl | hk0
    · simp only [zero_nsmul] at hkw; exact absurd hkw hp_ne
    · by_contra hk1; have hk2 : 2 ≤ k := by omega
      have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
      have hw_eq : w = (k : ℝ)⁻¹ • p.1 := by
        rw [hkw, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hkpos.ne', one_smul]
      have hw_canon : w ∈ CanonLiftPair Λ := by
        rw [hw_eq]; exact canonLiftPair_smul (inv_pos.mpr hkpos) p.2
          (by change ((k : ℝ)⁻¹ • p.1).1 ∈ Λ; rw [← hw_eq]; exact hwL.1)
          (by change ((k : ℝ)⁻¹ • p.1).2 ∈ Λ; rw [← hw_eq]; exact hwL.2)
      let ⅄' := (canonicalLiftEquiv Λ).symm ⟨w, hw_canon⟩
      apply hprim; refine ⟨k, hk2, ⅄', (canonicalLiftEquiv Λ).injective <| Subtype.ext ?_⟩
      have hns := canonicalLiftEquiv_nsmul k (by omega) ⅄'
      rw [show (canonicalLiftEquiv Λ ⅄').1 = w from by
        dsimp only [⅄']; rw [(canonicalLiftEquiv Λ).apply_symm_apply]] at hns
      exact hkw.trans hns.symm
  · rintro ⟨_, _, hfor⟩ ⟨k, hk2, ⅄', rfl⟩
    have := hfor k (canonicalLiftEquiv Λ ⅄').1
      ⟨(canonicalLiftEquiv Λ ⅄').2.1, (canonicalLiftEquiv Λ ⅄').2.2.1⟩
      (canonicalLiftEquiv_nsmul k (by omega) ⅄'); omega

/-- Primitivity is equivalent to having no real scaled copy `IsScaledCopy ⅄ c ⅄'` with `1 < c`. -/
theorem isPrimitive_iff_not_isScaledCopy {Λ : Submodule ℤ ℂ} [DiscreteTopology Λ]
    (⅄ : TorusTripod Λ) :
    IsPrimitive ⅄ ↔ ¬ ∃ c > 1, ∃ ⅄' : TorusTripod Λ, IsScaledCopy ⅄ c ⅄' := by
  rw [isPrimitive_iff_mem_primitiveSet]
  have : IsZLattice ℝ Λ := isZLattice_of_canonLiftPair (canonicalLiftEquiv Λ ⅄)
  have : Module.Free ℤ (Λ.prod Λ) := ZLattice.module_free ℝ (Λ.prod Λ)
  let L := Λ.prod Λ
  constructor
  · rintro hprim ⟨c, hc1, ⅄', hsc⟩
    obtain ⟨hcpos, hsmul⟩ := (isScaledCopy_iff_canonLiftPair ⅄ ⅄' c).mp hsc
    let v := (canonicalLiftEquiv Λ ⅄).1; let w := (canonicalLiftEquiv Λ ⅄').1
    have hw_ne : w ≠ 0 :=
      fun h0 ↦ by have := (canonicalLiftEquiv Λ ⅄').2.2.2.1; simp [w, h0] at this
    obtain ⟨⟨n, w₀⟩, ⟨hn1, hw₀_prim, hwn⟩, _⟩ := ZLattice.existsUnique_nsmul_mem_primitiveSet
      (L := L) ⟨⟨(canonicalLiftEquiv Λ ⅄').2.1, (canonicalLiftEquiv Λ ⅄').2.2.1⟩, hw_ne⟩
    have hcn_pos : 0 < c * (n : ℝ) := mul_pos hcpos (by exact_mod_cast hn1)
    have hvc : v = (c * n : ℝ) • w₀ := by
      change (canonicalLiftEquiv Λ ⅄).1 = _; rw [hsmul, hwn, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    let H : AddSubgroup ℝ :=
      { carrier := { t : ℝ | t • v ∈ (L : Set (ℂ × ℂ)) }
        zero_mem' := by simp
        add_mem' := fun ha hb ↦ by change (_ + _) • v ∈ L; rw [add_smul]; exact L.add_mem ha hb
        neg_mem' := fun ha ↦ by change (-_) • v ∈ L; rw [neg_smul]; exact L.neg_mem ha }
    have hv_ne : v ≠ 0 := fun h0 ↦ by have := (canonicalLiftEquiv Λ ⅄).2.2.2.1; simp [v, h0] at this
    have hH_disc : DiscreteTopology H := discreteTopology_iff_forall_isOpen.mpr fun S ↦ by
      let g : H → L := fun t ↦ ⟨t.1 • v, t.2⟩
      have hg : Function.Injective g := fun a b h ↦
        Subtype.ext (smul_left_injective ℝ hv_ne (congrArg Subtype.val h))
      rw [show S = g ⁻¹' (g '' S) from (hg.preimage_image S).symm]
      exact (isOpen_discrete _).preimage
        ((continuous_subtype_val.smul continuous_const).subtype_mk _)
    obtain ⟨a, ha⟩ := (AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq H).mp
      (AddSubgroup.isAddCyclic_iff_discreteTopology.mpr hH_disc)
    obtain ⟨p, hp⟩ := AddSubgroup.mem_zmultiples_iff.mp (show (1 : ℝ) ∈ AddSubgroup.zmultiples a by
      rw [ha]; change (1 : ℝ) • v ∈ L; rw [one_smul]
      exact ⟨(canonicalLiftEquiv Λ ⅄).2.1, (canonicalLiftEquiv Λ ⅄).2.2.1⟩)
    obtain ⟨q, hq⟩ := AddSubgroup.mem_zmultiples_iff.mp
      (show (c * n : ℝ)⁻¹ ∈ AddSubgroup.zmultiples a by
        rw [ha]; change (c * n : ℝ)⁻¹ • v ∈ L; rw [hvc, smul_smul, inv_mul_cancel₀ hcn_pos.ne',
          one_smul]; exact ZLattice.primitiveSet_subset L hw₀_prim)
    have hp_eq : (p : ℝ) * a = 1 := by simpa [zsmul_eq_mul] using hp
    have hq_eq : (q : ℝ) * a = (c * n : ℝ)⁻¹ := by simpa [zsmul_eq_mul] using hq
    have ha_ne : a ≠ 0 := fun ha0 ↦ by simp [ha0] at hp_eq
    have habs : (q.natAbs : ℝ) * (c * n : ℝ) = (p.natAbs : ℝ) := by
      have hrel : (q : ℝ) * (c * n : ℝ) = (p : ℝ) := by
        calc (q : ℝ) * (c * n : ℝ) = ((q : ℝ) * a) * a⁻¹ * (c * n : ℝ) := by field_simp [ha_ne]
          _ = (c * n : ℝ)⁻¹ * a⁻¹ * (c * n : ℝ) := by rw [hq_eq]
          _ = (p : ℝ) := by rw [← mul_one a⁻¹, ← hp_eq]; field_simp [ha_ne, hcn_pos.ne']
      have h1 := congrArg abs hrel
      have hcast : ∀ z : ℤ, |(z : ℝ)| = (z.natAbs : ℝ) := fun z ↦ by
        rw [← Int.cast_abs, ← Int.natCast_natAbs z, Int.cast_natCast]
      rwa [abs_mul, abs_of_pos hcn_pos, hcast, hcast] at h1
    have hqn_ne : q.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr fun h0 ↦ by
      rw [h0, Int.cast_zero, zero_mul] at hq_eq; exact (inv_ne_zero hcn_pos.ne') hq_eq.symm
    have hp_ne : p.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr fun h0 ↦ by simp [h0] at hp_eq
    have hqv_mem : q.natAbs • v ∈ (L : Set (ℂ × ℂ)) \ {0} :=
      ⟨nsmul_mem (ZLattice.primitiveSet_subset L hprim) q.natAbs, by
        rw [Set.mem_singleton_iff, ← Nat.cast_smul_eq_nsmul ℝ]
        exact smul_ne_zero (by exact_mod_cast hqn_ne) hv_ne⟩
    obtain ⟨_, _, huniq⟩ := ZLattice.existsUnique_nsmul_mem_primitiveSet
      (E := ℂ × ℂ) (L := L) (v := q.natAbs • v) hqv_mem
    have heq_pair := (huniq ⟨q.natAbs, v⟩ ⟨Nat.one_le_iff_ne_zero.mpr hqn_ne, hprim, rfl⟩).trans
      (huniq ⟨p.natAbs, w₀⟩ ⟨Nat.one_le_iff_ne_zero.mpr hp_ne, hw₀_prim, by
        change q.natAbs • v = p.natAbs • w₀
        rw [← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ, hvc, smul_smul, habs]⟩).symm
    have hqp_abs : (q.natAbs : ℝ) = (p.natAbs : ℝ) := by exact_mod_cast congrArg Prod.fst heq_pair
    rw [hqp_abs] at habs
    have hcn1 : c * (n : ℝ) = 1 :=
      mul_left_cancel₀ (by exact_mod_cast hp_ne) (habs.trans (mul_one _).symm)
    have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    nlinarith
  · intro hnot; by_contra hnp
    rw [← isPrimitive_iff_mem_primitiveSet, isPrimitive_def] at hnp; push Not at hnp
    obtain ⟨k, hk2, ⅄', rfl⟩ := hnp
    exact hnot ⟨(k : ℝ), by exact_mod_cast hk2, ⅄', isScaledCopy_nsmul k (by omega) ⅄'⟩

private lemma isNonReduced_respects_equiv {Λ : Submodule ℤ ℂ} {t₁ t₂ : ImmersedTripod Λ}
    (h : TripodEquiv t₁ t₂) :
    (∃ x : metricTripodGraph t₁.lengths,
      t₁.immersion x = 0 ∧ ∀ i : Fin 3, x.1 ≠ metricTripodEndpoint t₁.lengths i) ↔
    (∃ x : metricTripodGraph t₂.lengths,
      t₂.immersion x = 0 ∧ ∀ i : Fin 3, x.1 ≠ metricTripodEndpoint t₂.lengths i) := by
  obtain ⟨ψ, h0, himm⟩ := h
  obtain ⟨σ, hlen, hψ_map⟩ := perm_of_isometryEquiv_metricTripodGraph t₁.lengths_pos
    t₂.lengths_pos ψ h0
  have hend : ∀ i, (ψ ⟨metricTripodEndpoint t₁.lengths i,
      metricTripodEndpoint_mem_metricTripodGraph (t₁.lengths_pos i).le⟩).1 =
      metricTripodEndpoint t₂.lengths (σ i) := fun i ↦ by
    simpa [metricTripodEndpoint_def, hlen i] using
      hψ_map i (t₁.lengths i) ⟨(t₁.lengths_pos i).le, le_rfl⟩
  refine ⟨fun ⟨x, hx0, hne⟩ ↦ ⟨ψ x, (himm x).symm ▸ hx0, fun j hj ↦ hne (σ.symm j)
    (congrArg Subtype.val (ψ.injective <| Subtype.ext (hj.trans
      (by rw [hend (σ.symm j), σ.apply_symm_apply]))))⟩, fun ⟨y, hy0, hne⟩ ↦
    ⟨ψ.symm y, (himm (ψ.symm y)).symm.trans (by simpa using hy0), fun i hi ↦ hne (σ i) (by
      rw [show y = ψ ⟨metricTripodEndpoint t₁.lengths i,
          metricTripodEndpoint_mem_metricTripodGraph (t₁.lengths_pos i).le⟩ from by
        rw [← ψ.apply_symm_apply y]; exact congrArg ψ (Subtype.ext hi), hend i])⟩⟩

/-- A geometric tripod is non-reduced immersed if the center `0` or an interior point of some leg
maps to `0 ∈ FlatTorus Λ`. -/
def IsNonReducedImmersed {Λ : Submodule ℤ ℂ} (⅄ : TorusTripod Λ) : Prop :=
  Quotient.lift (fun t : ImmersedTripod Λ ↦ ∃ x : metricTripodGraph t.lengths,
      t.immersion x = 0 ∧ ∀ i : Fin 3, x.1 ≠ metricTripodEndpoint t.lengths i)
    (fun _ _ h ↦ by exact propext (isNonReduced_respects_equiv h)) ⅄

/-- Representative characterization of `IsNonReducedImmersed`. -/
theorem isNonReducedImmersed_mk_iff {Λ : Submodule ℤ ℂ} (t : ImmersedTripod Λ) :
    IsNonReducedImmersed (Quotient.mk (tripodEquivSetoid Λ) t) ↔
      ∃ x : metricTripodGraph t.lengths,
        t.immersion x = 0 ∧ ∀ i : Fin 3, x.1 ≠ metricTripodEndpoint t.lengths i := by rfl

/-- A geometric tripod is reduced if it is primitive and no point other than the three outer
endpoints maps to `0 ∈ FlatTorus Λ`. -/
def IsReduced {Λ : Submodule ℤ ℂ} [DiscreteTopology Λ] (⅄ : TorusTripod Λ) : Prop :=
  IsPrimitive ⅄ ∧ ¬ IsNonReducedImmersed ⅄

/-- Representative characterization of `IsReduced`. -/
theorem isReduced_mk_iff {Λ : Submodule ℤ ℂ} [DiscreteTopology Λ] (t : ImmersedTripod Λ) :
    IsReduced (Quotient.mk (tripodEquivSetoid Λ) t) ↔
      IsPrimitive (Quotient.mk (tripodEquivSetoid Λ) t) ∧
      ∀ x : metricTripodGraph t.lengths, t.immersion x = 0 →
        ∃ i : Fin 3, x.1 = metricTripodEndpoint t.lengths i := by
  simp only [IsReduced, isNonReducedImmersed_mk_iff, not_exists, not_and, not_forall, not_not]

/-- Set of geometric tripods on `FlatTorus Λ` of total length at most `R`. -/
@[expose] def totalTripodSet (Λ : Submodule ℤ ℂ) (R : ℝ) : Set (TorusTripod Λ) :=
  { ⅄ : TorusTripod Λ | ⅄.length ≤ R }

/-- Set of primitive geometric tripods on `FlatTorus Λ` of total length at most `R`. -/
@[expose] def primitiveTripodSet (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ] (R : ℝ) :
    Set (TorusTripod Λ) :=
  { ⅄ : TorusTripod Λ | IsPrimitive ⅄ ∧ ⅄.length ≤ R }

/-- Set of non-reduced immersed tripods on `FlatTorus Λ` of total length at most `R`. -/
@[expose] def nonReducedTripodSet (Λ : Submodule ℤ ℂ) (R : ℝ) : Set (TorusTripod Λ) :=
  { ⅄ : TorusTripod Λ | IsNonReducedImmersed ⅄ ∧ ⅄.length ≤ R }

/-- Set of non-reduced primitive tripods on `FlatTorus Λ` of total length at most `R`. -/
@[expose] def nonReducedPrimitiveTripodSet (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ] (R : ℝ) :
    Set (TorusTripod Λ) :=
  { ⅄ : TorusTripod Λ | IsPrimitive ⅄ ∧ IsNonReducedImmersed ⅄ ∧ ⅄.length ≤ R }

/-- Set of reduced geometric tripods on `FlatTorus Λ` of total length at most `R`. -/
@[expose] def reducedTripodSet (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ] (R : ℝ) :
    Set (TorusTripod Λ) :=
  { ⅄ : TorusTripod Λ | IsReduced ⅄ ∧ ⅄.length ≤ R }

/-- Cardinality of `totalTripodSet Λ R` (`N(R)`). -/
@[expose] noncomputable def totalTripodCount (Λ : Submodule ℤ ℂ) (R : ℝ) : ℕ :=
  (totalTripodSet Λ R).ncard

/-- Cardinality of `primitiveTripodSet Λ R` (`N^prim(R)`). -/
@[expose] noncomputable def primitiveTripodCount (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ] (R : ℝ) :
    ℕ :=
  (primitiveTripodSet Λ R).ncard

/-- Cardinality of `nonReducedTripodSet Λ R`. -/
@[expose] noncomputable def nonReducedTripodCount (Λ : Submodule ℤ ℂ) (R : ℝ) : ℕ :=
  (nonReducedTripodSet Λ R).ncard

/-- Cardinality of `nonReducedPrimitiveTripodSet Λ R`. -/
@[expose] noncomputable def nonReducedPrimitiveTripodCount (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ]
    (R : ℝ) : ℕ :=
  (nonReducedPrimitiveTripodSet Λ R).ncard

/-- Cardinality of `reducedTripodSet Λ R` (`N_{red,⅄}(R, Λ)`). -/
@[expose] noncomputable def reducedTripodCount (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ] (R : ℝ) :
    ℕ :=
  (reducedTripodSet Λ R).ncard

/-- Finiteness of `totalTripodSet Λ R` for any discrete lattice `Λ`. -/
theorem totalTripodSet_finite (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ] (R : ℝ) :
    (totalTripodSet Λ R).Finite := by
  refine Set.Finite.of_finite_image (f := fun ⅄ : TorusTripod Λ ↦ (canonicalLiftEquiv Λ ⅄).1)
    ((ZLattice.finite_closedBall_inter_lattice (Λ.prod Λ) R).subset ?_)
    (fun _ _ _ _ h ↦ (canonicalLiftEquiv Λ).injective (Subtype.ext h))
  rintro _ ⟨⅄, h⅄, rfl⟩; let p := canonicalLiftEquiv Λ ⅄
  have hlen : ‖torricelliPoint p.1.1 p.1.2‖ ≤ R := by
    rw [← length_eq_norm_torricelliPoint]; exact h⅄
  obtain ⟨hs, ht1, ht2⟩ :=
    (allAnglesLtTwoPiDivThree_zero_iff_torricelliCoords p.2.2.2.1).mp p.2.2.2.2.1
  have hsum := torricelliCoordS_add_t1_add_t2 (torricelliPoint_ne_zero_of_im_pos p.2.2.2.1)
  have hz_le : ‖p.1.1‖ ≤ R := by
    rw [eq_torricelliCoord_mul_torricelliPoint_fst p.2.2.2.1, norm_mul]
    have hα : ‖(torricelliCoordS p.1.1 p.1.2 : ℂ) +
        (torricelliCoordT1 p.1.1 p.1.2 : ℂ) * starRingEnd ℂ torricelliRoot‖ ≤ 1 :=
      (norm_add_le _ _).trans
        (by simp [Real.norm_of_nonneg hs.le, Real.norm_of_nonneg ht1.le]; linarith)
    nlinarith [norm_nonneg (torricelliPoint p.1.1 p.1.2)]
  have hw_le : ‖p.1.2‖ ≤ R := by
    rw [eq_torricelliCoord_mul_torricelliPoint_snd p.2.2.2.1, norm_mul]
    have hβ : ‖(torricelliCoordS p.1.1 p.1.2 : ℂ) +
        (torricelliCoordT2 p.1.1 p.1.2 : ℂ) * torricelliRoot‖ ≤ 1 :=
      (norm_add_le _ _).trans
        (by simp [Real.norm_of_nonneg hs.le, Real.norm_of_nonneg ht2.le]; linarith)
    nlinarith [norm_nonneg (torricelliPoint p.1.1 p.1.2)]
  have hball : (p.1 : ℂ × ℂ) ∈ Metric.closedBall (0 : ℂ × ℂ) R := by
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]; exact ⟨hz_le, hw_le⟩
  exact ⟨hball, p.2.1, p.2.2.1⟩

/-- Finiteness of `primitiveTripodSet Λ R` for any discrete lattice `Λ`. -/
theorem primitiveTripodSet_finite (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ]
    (R : ℝ) : (primitiveTripodSet Λ R).Finite :=
  (totalTripodSet_finite Λ R).subset fun _ h ↦ h.2

/-- Finiteness of `nonReducedTripodSet Λ R` for any discrete lattice `Λ`. -/
theorem nonReducedTripodSet_finite (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ]
    (R : ℝ) : (nonReducedTripodSet Λ R).Finite :=
  (totalTripodSet_finite Λ R).subset fun _ h ↦ h.2

/-- Finiteness of `nonReducedPrimitiveTripodSet Λ R` for any discrete lattice `Λ`. -/
theorem nonReducedPrimitiveTripodSet_finite (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ]
    (R : ℝ) : (nonReducedPrimitiveTripodSet Λ R).Finite :=
  (totalTripodSet_finite Λ R).subset fun _ h ↦ h.2.2

/-- Finiteness of `reducedTripodSet Λ R` for any discrete lattice `Λ`. -/
theorem reducedTripodSet_finite (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ]
    (R : ℝ) : (reducedTripodSet Λ R).Finite :=
  (totalTripodSet_finite Λ R).subset fun _ h ↦ h.2

/-- Partition of `primitiveTripodCount Λ R` into reduced and non-reduced primitive counts. -/
theorem primitiveTripodCount_eq_reduced_add_nonReducedPrimitive (Λ : Submodule ℤ ℂ)
    [DiscreteTopology Λ] (R : ℝ) :
    primitiveTripodCount Λ R = reducedTripodCount Λ R + nonReducedPrimitiveTripodCount Λ R := by
  have hunion : primitiveTripodSet Λ R =
      reducedTripodSet Λ R ∪ nonReducedPrimitiveTripodSet Λ R := by
    ext ⅄; simp only [primitiveTripodSet, reducedTripodSet, nonReducedPrimitiveTripodSet, IsReduced,
      Set.mem_union, Set.mem_ofPred_eq]
    by_cases hnr : IsNonReducedImmersed ⅄ <;> tauto
  have hdisj : Disjoint (reducedTripodSet Λ R) (nonReducedPrimitiveTripodSet Λ R) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.1.2 h2.2.1
  rw [primitiveTripodCount, reducedTripodCount, nonReducedPrimitiveTripodCount, hunion,
    Set.ncard_union_eq hdisj (reducedTripodSet_finite Λ R)
      (nonReducedPrimitiveTripodSet_finite Λ R)]

end PrimitivityAndCounting

end TorusTripod

end Papers.arxiv_2111_01891
