module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Agranovsky, "Domains with
   radical-polynomial X-ray transform", arXiv:2102.12275 (v1), https://arxiv.org/abs/2102.12275.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_12275.Defs
public import Papers.arxiv_2102_12275.DegreeLowerBound
public import Papers.arxiv_2102_12275.Prerequisites.Analysis.RadonTransform.RadicalPolynomial
public import PaperLib.Geometry.Convex.EllipsoidSections

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Two-Dimensional Characterization of Ellipsoids with Radical-Polynomial Chords

This module completes the two-dimensional main theorem (`\label{T:Main2}`, Section 7) of Mark
Agranovsky's paper *"Domains with radical-polynomial X-ray transform"* (`arXiv:2102.12275v1`),
and proves that every affine ellipsoid in $\mathbb{R}^n$ has radical-polynomial chords of
order $m = 2$, under standard Lean axioms.

## Main declarations

- `planarChordLength_eq_sectionalVolume`: identification of `planarChordLength` with 2D
  `MeasureTheory.sectionalVolume`.
- `planarChordLength_eq_mul_sqrt`: closed-form representation
  $A_K(\xi, t) = d(\xi) \sqrt{(\rho_+(\xi) - t)(t - \rho_-(\xi))}$ on $(\rho_-(\xi), \rho_+(\xi))$
  (`\label{E:A}`).
- `integral_planarChordLength_mul_pow`: moment bridge
  $\int_{\mathbb{R}} A_K(\xi, t) t^k \, dt = \int_K \langle x, \xi \rangle^k \, dx$.
- `hasRadicalPolynomialChords_closedBall_zero_one` and
  `hasRadicalPolynomialChords_two_of_isEllipsoid`: every affine ellipsoid in $\mathbb{R}^n$ has
  radical-polynomial chords of order $2$.
- `theorem_main2_two`: two-dimensional main theorem (`\label{T:Main2}`).
-/

public section

namespace Papers.arxiv_2102_12275

open Filter InnerProductSpace MeasureTheory Metric Set
open scoped InnerProductSpace Pointwise Polynomial RealInnerProductSpace Topology

/-! ### 1. Planar Chord Length Equals 2D Sectional Volume -/

section PlanarSectionalVolume

/-- For any planar set `K` and unit direction `ξ`, `planarChordLength K ξ t` coincides with
the 2D hyperplane sectional volume `MeasureTheory.sectionalVolume K ξ t`. -/
theorem planarChordLength_eq_sectionalVolume (K : Set (EuclideanSpace ℝ (Fin 2)))
    {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ‖ξ‖ = 1) (t : ℝ) :
    planarChordLength K ξ t = MeasureTheory.sectionalVolume K ξ t := by
  let e := (MeasureTheory.orthogonalHyperplaneEquivReal ξ hξ).toHomeomorph.toMeasurableEquiv
  have hmp : MeasurePreserving e volume volume :=
    (MeasureTheory.orthogonalHyperplaneEquivReal ξ hξ).measurePreserving
  have hpre : {s : ℝ | t • ξ + s • perpUnit2 ξ ∈ K} =
      e ⁻¹' {y : ↥(orthogonalHyperplane ξ) | t • ξ + y.1 ∈ K} := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    have hes : (e s : EuclideanSpace ℝ (Fin 2)) = s • perpUnit2 ξ :=
      orthogonalHyperplaneEquivReal_apply ξ hξ s
    rw [hes]
  rw [planarChordLength_apply, chordLength_apply, sectionalVolume_apply, hpre, Measure.real_def,
    hmp.measure_preimage_emb e.measurableEmbedding _, ← Measure.real_def]

end PlanarSectionalVolume

/-! ### 2. Closed-Form Chord Length (`\label{E:A}`) -/

section ClosedFormChord

/-- **Equation (`\label{E:A}`)**: Under `IsConvexBody K`, `IsSmoothSemiAlgebraicBoundary K`, and
`HasRadicalPolynomialChords K m`, for every unit vector `ξ` there exists `d > 0` such that
`planarChordLength K ξ t = d * √((rhoPos K ξ - t) * (t - rhoNeg K ξ))` on
`(rhoNeg K ξ, rhoPos K ξ)` and vanishes outside `[rhoNeg K ξ, rhoPos K ξ]`. -/
theorem planarChordLength_eq_mul_sqrt {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK : Convex.IsConvexBody K) (hSmooth : IsSmoothSemiAlgebraicBoundary K)
    {m : ℕ} (hRad : HasRadicalPolynomialChords K m)
    {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ‖ξ‖ = 1) :
    ∃ d : ℝ, 0 < d ∧
      (∀ t ∈ Ioo (rhoNeg K ξ) (rhoPos K ξ),
        planarChordLength K ξ t =
          d * Real.sqrt ((rhoPos K ξ - t) * (t - rhoNeg K ξ))) ∧
      (∀ t ∉ Icc (rhoNeg K ξ) (rhoPos K ξ), planarChordLength K ξ t = 0) := by
  have hm_pos : 0 < m := (hasRadicalPolynomialChords_iff.mp hRad).1
  obtain ⟨P, _, hP⟩ := hRad.exists_poly_planarChordLength_Ioo hK hξ
  obtain ⟨hm_even, hbelow⟩ := lemma_below hK hSmooth hRad
  obtain ⟨_, c, hc_pos, hP_eq⟩ := hbelow hξ hP
  let d : ℝ := Real.rpow c (1 / (m : ℝ))
  have hd_pos : 0 < d := Real.rpow_pos_of_pos hc_pos _
  have hd_pow : d ^ m = c := by
    dsimp [d]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc_pos.le,
      one_div_mul_cancel (Nat.cast_ne_zero.mpr hm_pos.ne'), Real.rpow_one]
  refine ⟨d, hd_pos, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hnn : 0 ≤ (rhoPos K ξ - t) * (t - rhoNeg K ξ) :=
      mul_nonneg (sub_nonneg.mpr ht.2.le) (sub_nonneg.mpr ht.1.le)
    have hpow_rhs : (d * Real.sqrt ((rhoPos K ξ - t) * (t - rhoNeg K ξ))) ^ m =
        planarChordLength K ξ t ^ m := by
      have hm_eq : m = 2 * (m / 2) := (Nat.two_mul_div_two_of_even hm_even).symm
      rw [mul_pow, hd_pow]
      conv_lhs =>
        arg 2
        rw [hm_eq, pow_mul, Real.sq_sqrt hnn, mul_pow]
      rw [hP t ht, hP_eq]
      simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_C, Polynomial.eval_X]
      ring
    exact (pow_left_inj₀ (planarChordLength_nonneg K ξ t) (by positivity) hm_pos.ne').mp
      hpow_rhs.symm
  · rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
    rcases ht with hlt | hgt
    · exact planarChordLength_eq_zero_of_lt_rhoNeg hK hξ hlt
    · exact planarChordLength_eq_zero_of_rhoPos_lt hK hξ hgt

end ClosedFormChord

/-! ### 3. Radon Moment Calculations (`\label{E:M}`, `\label{E:BC}`, `\label{E:moments}`) -/

section RadonMoments

/-- Polynomial moment bridge: for any planar convex body `K` and unit `ξ`,
`∫ t, planarChordLength K ξ t * t ^ k = ∫ x in K, ⟪x, ξ⟫_ℝ ^ k`. -/
theorem integral_planarChordLength_mul_pow {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK : Convex.IsConvexBody K) {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ‖ξ‖ = 1) (k : ℕ) :
    ∫ t : ℝ, planarChordLength K ξ t * t ^ k = ∫ x in K, ⟪x, ξ⟫_ℝ ^ k := by
  have hfun : (fun t : ℝ ↦ planarChordLength K ξ t * t ^ k) =
      fun t : ℝ ↦ MeasureTheory.sectionalVolume K ξ t * t ^ k := by
    ext t
    rw [planarChordLength_eq_sectionalVolume K hξ t]
  rw [hfun, MeasureTheory.integral_sectionalVolume_mul_pow hK.isCompact hξ k]

private noncomputable def alphaWeight (k : ℕ) : ℝ :=
  ∫ v in (-1 : ℝ)..1, Real.sqrt (1 - v ^ 2) * v ^ k

private lemma alphaWeight_zero_pos : 0 < alphaWeight 0 := by
  rw [alphaWeight]
  refine intervalIntegral.integral_pos (by norm_num : (-1 : ℝ) < 1) (by fun_prop)
    (fun v _ ↦ by positivity) ⟨0, by norm_num, by norm_num⟩

private lemma alphaWeight_one_eq_zero : alphaWeight 1 = 0 := by
  rw [alphaWeight]
  have hneg : (∫ v in (-1 : ℝ)..1, Real.sqrt (1 - (-v) ^ 2) * (-v) ^ 1) =
      ∫ v in (-1 : ℝ)..1, Real.sqrt (1 - v ^ 2) * v ^ 1 := by
    have h := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1)
      (f := fun v : ℝ ↦ Real.sqrt (1 - v ^ 2) * v ^ 1)
    rwa [neg_neg] at h
  have hfun : (fun v : ℝ ↦ Real.sqrt (1 - (-v) ^ 2) * (-v) ^ 1) =
      fun v : ℝ ↦ -(Real.sqrt (1 - v ^ 2) * v ^ 1) := by
    ext v
    rw [neg_sq]
    ring
  rw [hfun, intervalIntegral.integral_neg] at hneg
  linarith

private lemma alphaWeight_two_pos : 0 < alphaWeight 2 := by
  rw [alphaWeight]
  refine intervalIntegral.integral_pos (by norm_num : (-1 : ℝ) < 1) (by fun_prop)
    (fun v _ ↦ by positivity) ⟨1 / 2, by norm_num, by
      have h34 : 0 < Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) := Real.sqrt_pos.mpr (by norm_num)
      positivity⟩

private lemma integral_indicator_Ioo_sqrt_mul_pow {a b d : ℝ} (hab : a < b) (k : ℕ) :
    ∫ t : ℝ, Set.indicator (Ioo a b) (fun t ↦ d * Real.sqrt ((b - t) * (t - a))) t * t ^ k =
      (d * ((b - a) / 2) ^ 2) *
        ∫ v in (-1 : ℝ)..1, Real.sqrt (1 - v ^ 2) * ((b + a) / 2 + ((b - a) / 2) * v) ^ k := by
  let B : ℝ := (b + a) / 2
  let C : ℝ := (b - a) / 2
  have hC_pos : 0 < C := by dsimp [C]; linarith
  have hC_ne : C ≠ 0 := hC_pos.ne'
  let f : ℝ → ℝ := fun t ↦ d * Real.sqrt ((b - t) * (t - a)) * t ^ k
  have hmul : (fun t : ℝ ↦
        Set.indicator (Ioo a b) (fun t ↦ d * Real.sqrt ((b - t) * (t - a))) t * t ^ k) =
      Set.indicator (Ioo a b) f := by
    ext t
    by_cases ht : t ∈ Ioo a b
    · simp [f, Set.indicator_of_mem ht]
    · simp [f, Set.indicator_of_notMem ht]
  rw [hmul, integral_indicator measurableSet_Ioo, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le hab.le]
  have hsub := intervalIntegral.smul_integral_comp_mul_add f (a := (-1 : ℝ)) (b := 1) C B
  have ha_eq : C * (-1 : ℝ) + B = a := by dsimp [B, C]; ring
  have hb_eq : C * (1 : ℝ) + B = b := by dsimp [B, C]; ring
  rw [ha_eq, hb_eq, smul_eq_mul] at hsub
  have hf_sub : (fun v : ℝ ↦ f (C * v + B)) =
      fun v : ℝ ↦ (d * C) * (Real.sqrt (1 - v ^ 2) * (B + C * v) ^ k) := by
    ext v
    have hfac : (b - (C * v + B)) * ((C * v + B) - a) = C ^ 2 * (1 - v ^ 2) := by
      dsimp [B, C]; ring
    have hsqrt : Real.sqrt (C ^ 2 * (1 - v ^ 2)) = C * Real.sqrt (1 - v ^ 2) := by
      rw [Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq hC_pos.le]
    dsimp [f]
    rw [hfac, hsqrt, add_comm (C * v) B]
    ring
  rw [hf_sub, intervalIntegral.integral_const_mul] at hsub
  rw [← hsub]
  ring

private lemma alphaIntegrable (c : ℝ) (k : ℕ) :
    IntervalIntegrable (fun v : ℝ ↦ c * (Real.sqrt (1 - v ^ 2) * v ^ k)) volume (-1) 1 :=
  (by fun_prop :
    Continuous fun v : ℝ ↦ c * (Real.sqrt (1 - v ^ 2) * v ^ k)).intervalIntegrable _ _

private lemma integral_sqrt_mul_add_zero (B C : ℝ) :
    (∫ v in (-1 : ℝ)..1, Real.sqrt (1 - v ^ 2) * (B + C * v) ^ 0) = alphaWeight 0 := by
  simp only [pow_zero, mul_one, alphaWeight]

private lemma integral_sqrt_mul_add_one (B C : ℝ) :
    (∫ v in (-1 : ℝ)..1, Real.sqrt (1 - v ^ 2) * (B + C * v) ^ 1) = B * alphaWeight 0 := by
  have hfun : (fun v : ℝ ↦ Real.sqrt (1 - v ^ 2) * (B + C * v) ^ 1) =
      fun v : ℝ ↦ B * (Real.sqrt (1 - v ^ 2) * v ^ 0) + C * (Real.sqrt (1 - v ^ 2) * v ^ 1) := by
    ext v; ring
  rw [hfun, intervalIntegral.integral_add (alphaIntegrable B 0) (alphaIntegrable C 1),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  change B * alphaWeight 0 + C * alphaWeight 1 = B * alphaWeight 0
  rw [alphaWeight_one_eq_zero, mul_zero, add_zero]

private lemma integral_sqrt_mul_add_two (B C : ℝ) :
    (∫ v in (-1 : ℝ)..1, Real.sqrt (1 - v ^ 2) * (B + C * v) ^ 2) =
      B ^ 2 * alphaWeight 0 + C ^ 2 * alphaWeight 2 := by
  have hfun : (fun v : ℝ ↦ Real.sqrt (1 - v ^ 2) * (B + C * v) ^ 2) =
      fun v : ℝ ↦
        (B ^ 2 * (Real.sqrt (1 - v ^ 2) * v ^ 0) +
          (2 * B * C) * (Real.sqrt (1 - v ^ 2) * v ^ 1)) +
          C ^ 2 * (Real.sqrt (1 - v ^ 2) * v ^ 2) := by
    ext v; ring
  rw [hfun, intervalIntegral.integral_add ((alphaIntegrable (B ^ 2) 0).add
      (alphaIntegrable (2 * B * C) 1)) (alphaIntegrable (C ^ 2) 2),
    intervalIntegral.integral_add (alphaIntegrable (B ^ 2) 0) (alphaIntegrable (2 * B * C) 1),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  change (B ^ 2 * alphaWeight 0 + (2 * B * C) * alphaWeight 1) + C ^ 2 * alphaWeight 2 =
    B ^ 2 * alphaWeight 0 + C ^ 2 * alphaWeight 2
  rw [alphaWeight_one_eq_zero, mul_zero, add_zero]

private lemma moment_identities_of_radicalPolynomialChords
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : Convex.IsConvexBody K)
    (hSmooth : IsSmoothSemiAlgebraicBoundary K) {m : ℕ} (hRad : HasRadicalPolynomialChords K m)
    {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ‖ξ‖ = 1) :
    let B := (rhoPos K ξ + rhoNeg K ξ) / 2
    let C := (rhoPos K ξ - rhoNeg K ξ) / 2
    (∫ x in K, ⟪x, ξ⟫_ℝ) = volume.real K * B ∧
      (∫ x in K, ⟪x, ξ⟫_ℝ ^ 2) =
        volume.real K * B ^ 2 + (volume.real K * alphaWeight 2 / alphaWeight 0) * C ^ 2 := by
  intro B C
  have hξ_ne : ξ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hξ; norm_num at hξ
  have hab : rhoNeg K ξ < rhoPos K ξ := rhoNeg_lt_rhoPos hK hξ_ne
  obtain ⟨d, _, hd_Ioo, hd_out⟩ := planarChordLength_eq_mul_sqrt hK hSmooth hRad hξ
  have hbridge (k : ℕ) :
      ∫ x in K, ⟪x, ξ⟫_ℝ ^ k =
        (d * C ^ 2) *
          ∫ v in (-1 : ℝ)..1, Real.sqrt (1 - v ^ 2) * (B + C * v) ^ k := by
    rw [← integral_planarChordLength_mul_pow hK hξ k]
    have hae : (fun t : ℝ ↦ planarChordLength K ξ t * t ^ k) =ᵐ[volume]
        fun t : ℝ ↦
          Set.indicator (Ioo (rhoNeg K ξ) (rhoPos K ξ))
            (fun s ↦ d * Real.sqrt ((rhoPos K ξ - s) * (s - rhoNeg K ξ))) t * t ^ k := by
      have hnull : volume ({rhoNeg K ξ, rhoPos K ξ} : Set ℝ) = 0 :=
        (Set.toFinite ({rhoNeg K ξ, rhoPos K ξ} : Set ℝ)).measure_zero volume
      refine ae_iff.mpr (measure_mono_null (fun t ht ↦ ?_) hnull)
      by_contra hnot
      rw [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
      apply ht
      by_cases ht_Ioo : t ∈ Ioo (rhoNeg K ξ) (rhoPos K ξ)
      · dsimp only
        rw [hd_Ioo t ht_Ioo, Set.indicator_of_mem ht_Ioo]
      · have ht_not_Icc : t ∉ Icc (rhoNeg K ξ) (rhoPos K ξ) := fun hmem ↦ by
          rcases hmem.1.eq_or_lt with heq | hgt
          · exact hnot.1 heq.symm
          · rcases hmem.2.eq_or_lt with heq | hlt
            · exact hnot.2 heq
            · exact ht_Ioo ⟨hgt, hlt⟩
        dsimp only
        rw [hd_out t ht_not_Icc, Set.indicator_of_notMem ht_Ioo]
    rw [integral_congr_ae hae]
    exact integral_indicator_Ioo_sqrt_mul_pow hab k
  have h0 := hbridge 0
  rw [integral_sqrt_mul_add_zero B C] at h0
  have hvol : ∫ x in K, ⟪x, ξ⟫_ℝ ^ 0 = volume.real K := by
    simp only [pow_zero, setIntegral_const, smul_eq_mul, mul_one, Measure.real_def]
  have hG : d * C ^ 2 = volume.real K / alphaWeight 0 := by
    have hα0_ne : alphaWeight 0 ≠ 0 := alphaWeight_zero_pos.ne'
    rw [hvol] at h0
    exact (eq_div_iff hα0_ne).mpr h0.symm
  have h1 := hbridge 1
  rw [integral_sqrt_mul_add_one B C, hG] at h1
  have h2 := hbridge 2
  rw [integral_sqrt_mul_add_two B C, hG] at h2
  have hα0_ne : alphaWeight 0 ≠ 0 := alphaWeight_zero_pos.ne'
  refine ⟨?_, ?_⟩
  · have h1' : ∫ x in K, ⟪x, ξ⟫_ℝ = (volume.real K / alphaWeight 0) * (B * alphaWeight 0) := by
      simpa only [pow_one] using h1
    rw [h1']
    field_simp [hα0_ne]
  · rw [h2]
    field_simp [hα0_ne]

private lemma setIntegral_neg_vadd_eq (b : EuclideanSpace ℝ (Fin 2))
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : MeasurableSet K)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    ∫ x in (-b) +ᵥ K, f x = ∫ y in K, f (y - b) := by
  have hKv : MeasurableSet ((-b) +ᵥ K) := (MeasurableSet.const_vadd hK (-b))
  rw [← integral_indicator hKv, ← integral_indicator hK]
  have hind : (fun x : EuclideanSpace ℝ (Fin 2) ↦ ((-b) +ᵥ K).indicator f x) =
      fun x : EuclideanSpace ℝ (Fin 2) ↦ K.indicator (fun y ↦ f (y - b)) (b + x) := by
    ext x
    by_cases hx : b + x ∈ K
    · have hx' : x ∈ (-b) +ᵥ K := by
        rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_neg]
        exact hx
      rw [Set.indicator_of_mem hx', Set.indicator_of_mem hx, add_sub_cancel_left]
    · have hx' : x ∉ (-b) +ᵥ K := by
        rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_neg]
        exact hx
      rw [Set.indicator_of_notMem hx', Set.indicator_of_notMem hx]
  rw [hind]
  exact integral_add_left_eq_self (fun y ↦ K.indicator (fun z ↦ f (z - b)) y) b

private lemma exists_center_translate_second_moment
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : Convex.IsConvexBody K)
    (hSmooth : IsSmoothSemiAlgebraicBoundary K) {m : ℕ} (hRad : HasRadicalPolynomialChords K m) :
    ∃ b : EuclideanSpace ℝ (Fin 2),
      let K₀ := (-b) +ᵥ K
      Convex.IsConvexBody K₀ ∧
        ∀ {ξ : EuclideanSpace ℝ (Fin 2)}, ‖ξ‖ = 1 →
          rhoNeg K₀ ξ = -rhoPos K₀ ξ ∧ 0 < rhoPos K₀ ξ ∧
            ∫ x in K₀, ⟪x, ξ⟫_ℝ ^ 2 =
              (volume.real K * alphaWeight 2 / alphaWeight 0) * (rhoPos K₀ ξ) ^ 2 := by
  let b : EuclideanSpace ℝ (Fin 2) := (volume.real K)⁻¹ • ∫ x in K, x
  have hb_inner {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ‖ξ‖ = 1) :
      (rhoPos K ξ + rhoNeg K ξ) / 2 = ⟪b, ξ⟫_ℝ := by
    have hvol_pos : 0 < volume.real K := hK.volumeReal_pos
    have hint : IntegrableOn id K volume :=
      continuous_id.continuousOn.integrableOn_compact hK.isCompact
    let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) ξ)
    have hcomm : L (∫ x in K, x) = ∫ x in K, L x := (L.integral_comp_comm hint).symm
    have hL_eq : ∀ x : EuclideanSpace ℝ (Fin 2), L x = ⟪x, ξ⟫_ℝ := fun x ↦ by
      simp [L, InnerProductSpace.toDual_apply_apply, real_inner_comm]
    have hm1 := (moment_identities_of_radicalPolynomialChords hK hSmooth hRad hξ).1
    dsimp [b]
    rw [inner_smul_left, RCLike.conj_to_real, ← hL_eq (∫ x in K, x), hcomm]
    simp_rw [hL_eq]
    rw [hm1, inv_mul_cancel_left₀ hvol_pos.ne']
  let K₀ : Set (EuclideanSpace ℝ (Fin 2)) := (-b) +ᵥ K
  have hK₀ : Convex.IsConvexBody K₀ := hK.vadd (-b)
  refine ⟨b, hK₀, fun {ξ} hξ ↦ ?_⟩
  have hξ_ne : ξ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hξ; norm_num at hξ
  have hB : (rhoPos K ξ + rhoNeg K ξ) / 2 = ⟪b, ξ⟫_ℝ := hb_inner hξ
  have hp : rhoPos K₀ ξ = rhoPos K ξ - ⟪b, ξ⟫_ℝ := by
    rw [show K₀ = (-b) +ᵥ K from rfl, rhoPos_vadd hK (-b) ξ, inner_neg_left]
    ring
  have hn : rhoNeg K₀ ξ = rhoNeg K ξ - ⟪b, ξ⟫_ℝ := by
    rw [show K₀ = (-b) +ᵥ K from rfl, rhoNeg_vadd hK (-b) ξ, inner_neg_left]
    ring
  have hsymm : rhoNeg K₀ ξ = -rhoPos K₀ ξ := by linarith
  have hpos : 0 < rhoPos K₀ ξ := by
    have hlt := rhoNeg_lt_rhoPos hK₀ hξ_ne
    linarith
  have hC : rhoPos K₀ ξ = (rhoPos K ξ - rhoNeg K ξ) / 2 := by linarith
  refine ⟨hsymm, hpos, ?_⟩
  rw [setIntegral_neg_vadd_eq b hK.measurableSet]
  have hexp : (fun y : EuclideanSpace ℝ (Fin 2) ↦ ⟪y - b, ξ⟫_ℝ ^ 2) =
      fun y : EuclideanSpace ℝ (Fin 2) ↦
        (⟪y, ξ⟫_ℝ ^ 2 - 2 * ⟪b, ξ⟫_ℝ * ⟪y, ξ⟫_ℝ) + ⟪b, ξ⟫_ℝ ^ 2 := by
    ext y
    rw [inner_sub_left]
    ring
  have hint_c (f : EuclideanSpace ℝ (Fin 2) → ℝ) (hf : Continuous f) : IntegrableOn f K :=
    hf.continuousOn.integrableOn_compact hK.isCompact
  have hi2 := hint_c _ (by fun_prop : Continuous fun y : EuclideanSpace ℝ (Fin 2) ↦ ⟪y, ξ⟫_ℝ ^ 2)
  have hi1 := hint_c _ (by fun_prop :
    Continuous fun y : EuclideanSpace ℝ (Fin 2) ↦ 2 * ⟪b, ξ⟫_ℝ * ⟪y, ξ⟫_ℝ)
  have hi0 := hint_c (fun _ ↦ ⟪b, ξ⟫_ℝ ^ 2) continuous_const
  have hi21 : IntegrableOn (fun y : EuclideanSpace ℝ (Fin 2) ↦
      ⟪y, ξ⟫_ℝ ^ 2 - 2 * ⟪b, ξ⟫_ℝ * ⟪y, ξ⟫_ℝ) K := hi2.sub hi1
  rw [hexp, integral_add hi21 hi0, integral_sub hi2 hi1, integral_const_mul,
    setIntegral_const, smul_eq_mul]
  obtain ⟨hm1, hm2⟩ := moment_identities_of_radicalPolynomialChords hK hSmooth hRad hξ
  rw [hm1, hm2, hB, ← hC]
  change (volume.real K * ⟪b, ξ⟫_ℝ ^ 2 +
      (volume.real K * alphaWeight 2 / alphaWeight 0) * rhoPos K₀ ξ ^ 2 -
      2 * ⟪b, ξ⟫_ℝ * (volume.real K * ⟪b, ξ⟫_ℝ)) +
      volume.real K * ⟪b, ξ⟫_ℝ ^ 2 =
    (volume.real K * alphaWeight 2 / alphaWeight 0) * rhoPos K₀ ξ ^ 2
  ring

end RadonMoments

/-! ### 4. Symmetric Positive-Definite Operator, Spectral Square Root, and Ellipsoid -/

section OperatorAndEllipsoid

private noncomputable def momentOperator (K₀ : Set (EuclideanSpace ℝ (Fin 2))) (c : ℝ) :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun v := WithLp.toLp 2 fun i : Fin 2 ↦
    ∑ j : Fin 2, (c * ∫ x in K₀, x.ofLp i * x.ofLp j) * v.ofLp j
  map_add' v w := by ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' r v := by
    ext i
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma inner_momentOperator {K₀ : Set (EuclideanSpace ℝ (Fin 2))}
    (hK₀ : Convex.IsConvexBody K₀) (c : ℝ) (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, momentOperator K₀ c v⟫_ℝ = c * ∫ x in K₀, ⟪x, u⟫_ℝ * ⟪x, v⟫_ℝ := by
  have hint (i j : Fin 2) : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 2) ↦
      (u.ofLp i * v.ofLp j) * (x.ofLp i * x.ofLp j)) K₀ :=
    (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦
      (u.ofLp i * v.ofLp j) * (x.ofLp i * x.ofLp j)).continuousOn.integrableOn_compact
        hK₀.isCompact
  have hint_i (i : Fin 2) : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 2) ↦
      (u.ofLp i * v.ofLp 0) * (x.ofLp i * x.ofLp 0) +
      (u.ofLp i * v.ofLp 1) * (x.ofLp i * x.ofLp 1)) K₀ :=
    (hint i 0).add (hint i 1)
  rw [PiLp.inner_apply]
  change (∑ i : Fin 2, (momentOperator K₀ c v).ofLp i * u.ofLp i) = _
  simp only [momentOperator, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp]
  have h1 : (∑ i : Fin 2, (∑ j : Fin 2, (c * ∫ x in K₀, x.ofLp i * x.ofLp j) * v.ofLp j) *
      u.ofLp i) =
      c * ∑ i : Fin 2, ∑ j : Fin 2,
        ∫ x in K₀, (u.ofLp i * v.ofLp j) * (x.ofLp i * x.ofLp j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hmul : (c * ∫ x in K₀, x.ofLp i * x.ofLp j) * v.ofLp j * u.ofLp i =
        c * ((u.ofLp i * v.ofLp j) * ∫ x in K₀, x.ofLp i * x.ofLp j) := by ring
    rw [hmul, ← integral_const_mul]
  rw [h1]
  congr 1
  simp_rw [Fin.sum_univ_two]
  rw [← integral_add (hint 0 0) (hint 0 1), ← integral_add (hint 1 0) (hint 1 1),
    ← integral_add (hint_i 0) (hint_i 1)]
  congr 1
  ext x
  rw [PiLp.inner_apply, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, Fin.sum_univ_two]
  ring

private lemma momentOperator_isSymmetric {K₀ : Set (EuclideanSpace ℝ (Fin 2))}
    (hK₀ : Convex.IsConvexBody K₀) (c : ℝ) :
    (momentOperator K₀ c).IsSymmetric := fun u v ↦ by
  rw [real_inner_comm, inner_momentOperator hK₀ c v u, inner_momentOperator hK₀ c u v]
  congr 1
  congr 1
  ext x
  ring

private lemma exists_symm_linearEquiv_sq_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {S : E →ₗ[ℝ] E} (hS_symm : S.IsSymmetric) (hS_pos : ∀ x ≠ 0, 0 < ⟪x, S x⟫_ℝ) :
    ∃ A : E ≃ₗ[ℝ] E, (A : E →ₗ[ℝ] E).IsSymmetric ∧ ∀ ξ : E, ⟪ξ, S ξ⟫_ℝ = ‖A ξ‖ ^ 2 := by
  let b := hS_symm.eigenvectorBasis rfl
  let lam := hS_symm.eigenvalues rfl
  have hSb (j : Fin (Module.finrank ℝ E)) : S (b j) = lam j • b j :=
    hS_symm.apply_eigenvectorBasis rfl j
  have hlam_pos : ∀ i, 0 < lam i := fun i ↦ by
    have hinner : ⟪b i, S (b i)⟫_ℝ = lam i := by
      rw [hSb i, inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow,
        mul_one]
    exact hinner ▸ hS_pos (b i) (b.orthonormal.ne_zero i)
  let μ : Fin (Module.finrank ℝ E) → ℝ := fun i ↦ Real.sqrt (lam i)
  have hμ_pos : ∀ i, 0 < μ i := fun i ↦ Real.sqrt_pos.mpr (hlam_pos i)
  let mkDiag (ν : Fin (Module.finrank ℝ E) → ℝ) : E →ₗ[ℝ] E :=
    ∑ i, ν i • ((rankOne ℝ (b i) (b i) : E →L[ℝ] E) : E →ₗ[ℝ] E)
  have hdiag_b (ν : Fin (Module.finrank ℝ E) → ℝ) (j : Fin (Module.finrank ℝ E)) :
      mkDiag ν (b j) = ν j • b j := by
    simp only [mkDiag, LinearMap.sum_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
      rankOne_apply]
    rw [Finset.sum_eq_single j]
    · simp [b.orthonormal.1 j]
    · intro i _ hij; simp [b.orthonormal.2 hij]
    · intro hj; exact False.elim (hj (Finset.mem_univ j))
  let A_lin : E →ₗ[ℝ] E := mkDiag μ
  let Ainv_lin : E →ₗ[ℝ] E := mkDiag (fun i ↦ (μ i)⁻¹)
  have hAAinv : A_lin ∘ₗ Ainv_lin = LinearMap.id := by
    refine b.toBasis.ext fun j ↦ ?_
    simp [A_lin, Ainv_lin, hdiag_b, smul_smul, (hμ_pos j).ne']
  have hAinvA : Ainv_lin ∘ₗ A_lin = LinearMap.id := by
    refine b.toBasis.ext fun j ↦ ?_
    simp [A_lin, Ainv_lin, hdiag_b, smul_smul, (hμ_pos j).ne']
  have hA_sq : A_lin ∘ₗ A_lin = S := by
    refine b.toBasis.ext fun j ↦ ?_
    simp only [LinearMap.coe_comp, Function.comp_apply, OrthonormalBasis.coe_toBasis, A_lin,
      hdiag_b, map_smul, smul_smul, hSb j]
    rw [Real.mul_self_sqrt (hlam_pos j).le]
  have hA_symm : A_lin.IsSymmetric := by
    refine LinearMap.isSymmetric_sum _ fun i _ x y ↦ ?_
    simp only [LinearMap.smul_apply, ContinuousLinearMap.coe_coe, rankOne_apply,
      inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    rw [real_inner_comm (b i) x]
    ring
  let A : E ≃ₗ[ℝ] E := LinearEquiv.ofLinearMap A_lin Ainv_lin hAAinv hAinvA
  refine ⟨A, hA_symm, fun ξ ↦ ?_⟩
  have hsq : A_lin (A_lin ξ) = S ξ := LinearMap.congr_fun hA_sq ξ
  rw [← hsq, ← hA_symm ξ (A_lin ξ), real_inner_self_eq_norm_sq]
  rfl

private lemma norm_inv_norm_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E} (hu : u ≠ 0) : ‖‖u‖⁻¹ • u‖ = 1 := by
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le), inv_mul_cancel₀ hu_pos.ne']

private lemma isEllipsoid_of_planar_radicalPolynomialChords
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : Convex.IsConvexBody K)
    (hSmooth : IsSmoothSemiAlgebraicBoundary K) {m : ℕ} (hRad : HasRadicalPolynomialChords K m) :
    Convex.IsEllipsoid K := by
  obtain ⟨b, hK₀, hK₀_prop⟩ := exists_center_translate_second_moment hK hSmooth hRad
  let K₀ : Set (EuclideanSpace ℝ (Fin 2)) := (-b) +ᵥ K
  let κ : ℝ := alphaWeight 0 / (volume.real K * alphaWeight 2)
  let S₀ := momentOperator K₀ κ
  have hS_symm : S₀.IsSymmetric := momentOperator_isSymmetric hK₀ κ
  have hS_inner_eq : ∀ u : EuclideanSpace ℝ (Fin 2), u ≠ 0 →
      ⟪u, S₀ u⟫_ℝ = ‖u‖ ^ 2 * (rhoPos K₀ (‖u‖⁻¹ • u)) ^ 2 := fun u hu ↦ by
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    let ξ : EuclideanSpace ℝ (Fin 2) := ‖u‖⁻¹ • u
    have hξ : ‖ξ‖ = 1 := norm_inv_norm_smul hu
    have hu_eq : u = ‖u‖ • ξ := by
      dsimp [ξ]
      rw [smul_smul, mul_inv_cancel₀ hu_pos.ne', one_smul]
    rw [inner_momentOperator hK₀ κ u u]
    have hfun : (fun x : EuclideanSpace ℝ (Fin 2) ↦ ⟪x, u⟫_ℝ * ⟪x, u⟫_ℝ) =
        fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖u‖ ^ 2 * ⟪x, ξ⟫_ℝ ^ 2 := by
      ext x
      conv_lhs => rw [hu_eq, inner_smul_right]
      ring
    rw [hfun, integral_const_mul, (hK₀_prop hξ).2.2]
    change κ * (‖u‖ ^ 2 * (volume.real K * alphaWeight 2 / alphaWeight 0 * rhoPos K₀ ξ ^ 2)) =
      ‖u‖ ^ 2 * rhoPos K₀ ξ ^ 2
    dsimp [κ]
    have hα0 : alphaWeight 0 ≠ 0 := alphaWeight_zero_pos.ne'
    have hα2 : alphaWeight 2 ≠ 0 := alphaWeight_two_pos.ne'
    have hvol : volume.real K ≠ 0 := hK.volumeReal_pos.ne'
    field_simp [hα0, hα2, hvol]
  have hS_pos : ∀ u : EuclideanSpace ℝ (Fin 2), u ≠ 0 → 0 < ⟪u, S₀ u⟫_ℝ := fun u hu ↦ by
    rw [hS_inner_eq u hu]
    exact mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hu))
      (sq_pos_of_pos (hK₀_prop (norm_inv_norm_smul hu)).2.1)
  obtain ⟨A, hA_symm, hA_sq⟩ := exists_symm_linearEquiv_sq_eq hS_symm hS_pos
  let B₁ : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
  let E₀ : Set (EuclideanSpace ℝ (Fin 2)) := A.toAffineEquiv '' B₁
  have hE₀ : Convex.IsConvexBody E₀ :=
    (Convex.isConvexBody_closedBall 0 one_pos).image_affineEquiv A.toAffineEquiv
  have hE₀_supp : ∀ η : EuclideanSpace ℝ (Fin 2),
      hE₀.toConvexBody.innerSupportFun η = ‖A η‖ := fun η ↦ by
    refine le_antisymm ?_ ?_
    · rw [ConvexBody.innerSupportFun_le_iff]
      rintro y hy
      rw [hE₀.mem_toConvexBody_iff] at hy
      rcases hy with ⟨x, hx, rfl⟩
      have hx_norm : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp hx
      have hAx : ⟪A.toAffineEquiv x, η⟫_ℝ = ⟪x, A η⟫_ℝ := hA_symm x η
      rw [hAx]
      exact (real_inner_le_norm x (A η)).trans
        ((mul_le_mul_of_nonneg_right hx_norm (norm_nonneg _)).trans_eq (one_mul _))
    · by_cases hAη : A η = 0
      · rw [hAη, norm_zero]
        have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ hE₀.toConvexBody := by
          rw [hE₀.mem_toConvexBody_iff]
          exact ⟨0, mem_closedBall_self zero_le_one, map_zero A⟩
        simpa using hE₀.toConvexBody.inner_le_innerSupportFun η h0_mem
      · have hAη_pos : 0 < ‖A η‖ := norm_pos_iff.mpr hAη
        let x : EuclideanSpace ℝ (Fin 2) := ‖A η‖⁻¹ • A η
        have hx_B : x ∈ B₁ := by
          rw [mem_closedBall_zero_iff]
          exact (norm_inv_norm_smul hAη).le
        have hAx_mem : A.toAffineEquiv x ∈ hE₀.toConvexBody := by
          rw [hE₀.mem_toConvexBody_iff]
          exact ⟨x, hx_B, rfl⟩
        have hval : ⟪A.toAffineEquiv x, η⟫_ℝ = ‖A η‖ := by
          change ⟪(A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] _) x, η⟫_ℝ = ‖A η‖
          rw [hA_symm x η]
          dsimp [x]
          rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
            inv_mul_cancel₀ hAη_pos.ne', one_mul]
        rw [← hval]
        exact hE₀.toConvexBody.inner_le_innerSupportFun η hAx_mem
  have hsupp_eq : hK₀.toConvexBody.innerSupportFun = hE₀.toConvexBody.innerSupportFun := by
    funext η
    rw [hE₀_supp η]
    by_cases hη : η = 0
    · subst hη; rw [ConvexBody.innerSupportFun_zero, map_zero, norm_zero]
    · have hη_pos : 0 < ‖η‖ := norm_pos_iff.mpr hη
      let ξ : EuclideanSpace ℝ (Fin 2) := ‖η‖⁻¹ • η
      have hξ : ‖ξ‖ = 1 := norm_inv_norm_smul hη
      have hη_eq : η = ‖η‖ • ξ := by
        dsimp [ξ]; rw [smul_smul, mul_inv_cancel₀ hη_pos.ne', one_smul]
      have hsqrt_sq : Real.sqrt ⟪ξ, S₀ ξ⟫_ℝ = rhoPos K₀ ξ := by
        have h1 : ⟪ξ, S₀ ξ⟫_ℝ = (rhoPos K₀ ξ) ^ 2 := by
          have hξ_ne : ξ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hξ; norm_num at hξ
          have h := hS_inner_eq ξ hξ_ne
          have hξ_inv : ‖ξ‖⁻¹ • ξ = ξ := by rw [hξ, inv_one, one_smul]
          rwa [hξ_inv, hξ, one_pow, one_mul] at h
        rw [h1, Real.sqrt_sq (hK₀_prop hξ).2.1.le]
      have hnorm_Aξ : ‖A ξ‖ = Real.sqrt ⟪ξ, S₀ ξ⟫_ℝ := by
        rw [hA_sq ξ, Real.sqrt_sq (norm_nonneg _)]
      conv_lhs => rw [hη_eq]
      rw [ConvexBody.innerSupportFun_smul_of_nonneg _ _ hη_pos.le,
        ← rhoPos_eq_innerSupportFun hK₀ ξ, ← hsqrt_sq, ← hnorm_Aξ,
        ← Real.norm_of_nonneg hη_pos.le, ← norm_smul, ← map_smul, ← hη_eq]
  have hbody_eq : hK₀.toConvexBody = hE₀.toConvexBody :=
    ConvexBody.eq_iff_innerSupportFun_eq.mpr hsupp_eq
  have hset_eq : K₀ = E₀ := by
    have h := congrArg (SetLike.coe) hbody_eq
    simpa only [hK₀.coe_toConvexBody, hE₀.coe_toConvexBody] using h
  have hK₀_ell : Convex.IsEllipsoid K₀ :=
    Convex.isEllipsoid_iff.mpr ⟨A.toAffineEquiv, hset_eq⟩
  have hK_eq : b +ᵥ K₀ = K := by dsimp [K₀]; rw [vadd_vadd, add_neg_cancel, zero_vadd]
  rw [← hK_eq]
  exact hK₀_ell.vadd b

end OperatorAndEllipsoid

/-! ### 5. General-Dimension Ellipsoid Radical Chords and `theorem_main2_two` -/

section MainTheorem

private lemma chordLength_closedBall_zero_one_sq {n : ℕ}
    (p v : EuclideanSpace ℝ (Fin n)) (hv : ‖v‖ = 1)
    (hdisc : 0 ≤ 1 - ‖p‖ ^ 2 + ⟪p, v⟫_ℝ ^ 2) :
    chordLength (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) p v ^ 2 =
      4 * (1 - ‖p‖ ^ 2 + ⟪p, v⟫_ℝ ^ 2) := by
  let Δ : ℝ := 1 - ‖p‖ ^ 2 + ⟪p, v⟫_ℝ ^ 2
  have hset : {s : ℝ | p + s • v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1} =
      Icc (-⟪p, v⟫_ℝ - Real.sqrt Δ) (-⟪p, v⟫_ℝ + Real.sqrt Δ) := by
    ext s
    rw [mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right, mem_Icc]
    have hnorm_sq : ‖p + s • v‖ ^ 2 = (s + ⟪p, v⟫_ℝ) ^ 2 + (‖p‖ ^ 2 - ⟪p, v⟫_ℝ ^ 2) := by
      rw [norm_add_sq_real, inner_smul_right, norm_smul, hv, Real.norm_eq_abs, mul_one, sq_abs]
      ring
    constructor
    · intro hle
      have habs : |s + ⟪p, v⟫_ℝ| ≤ Real.sqrt Δ := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by nlinarith [norm_nonneg (p + s • v), hnorm_sq])
      rw [abs_le] at habs
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨hlo, hhi⟩
      have habs : |s + ⟪p, v⟫_ℝ| ≤ Real.sqrt Δ := abs_le.mpr ⟨by linarith, by linarith⟩
      have hsub : (s + ⟪p, v⟫_ℝ) ^ 2 ≤ Δ := by
        have := sq_le_sq' (by linarith [Real.sqrt_nonneg Δ, abs_nonneg (s + ⟪p, v⟫_ℝ)]) habs
        rwa [sq_abs, Real.sq_sqrt hdisc] at this
      have hsq : ‖p + s • v‖ ^ 2 ≤ 1 := by rw [hnorm_sq]; linarith
      nlinarith [norm_nonneg (p + s • v)]
  rw [chordLength_apply, hset, Measure.real_def, Real.volume_Icc,
    show (-⟪p, v⟫_ℝ + Real.sqrt Δ) - (-⟪p, v⟫_ℝ - Real.sqrt Δ) = 2 * Real.sqrt Δ by ring,
    ENNReal.toReal_ofReal (by positivity), mul_pow, Real.sq_sqrt hdisc]
  norm_num

/-- In every dimension `n`, the closed unit Euclidean ball has radical-polynomial chords of
order `2`. -/
theorem hasRadicalPolynomialChords_closedBall_zero_one (n : ℕ) :
    HasRadicalPolynomialChords (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) 2 := by
  refine hasRadicalPolynomialChords_iff.mpr ⟨by norm_num, fun p₀ v ξ hv hξ ⟨s₀, hs₀⟩ ↦ ?_⟩
  rw [interior_closedBall (0 : EuclideanSpace ℝ (Fin n)) one_ne_zero, Metric.mem_ball,
    dist_zero_right] at hs₀
  have hnorm_sq₀ : ‖p₀ + s₀ • v‖ ^ 2 =
      (s₀ + ⟪p₀, v⟫_ℝ) ^ 2 + (‖p₀‖ ^ 2 - ⟪p₀, v⟫_ℝ ^ 2) := by
    rw [norm_add_sq_real, inner_smul_right, norm_smul, hv, Real.norm_eq_abs, mul_one, sq_abs]
    ring
  have hΔ₀ : 0 < 1 - ‖p₀‖ ^ 2 + ⟪p₀, v⟫_ℝ ^ 2 := by
    nlinarith [norm_nonneg (p₀ + s₀ • v), sq_nonneg (s₀ + ⟪p₀, v⟫_ℝ), hnorm_sq₀]
  let c₀ : ℝ := 4 * (1 - ‖p₀‖ ^ 2 + ⟪p₀, v⟫_ℝ ^ 2)
  let c₁ : ℝ := 4 * (2 * ⟪p₀, v⟫_ℝ * ⟪ξ, v⟫_ℝ - 2 * ⟪p₀, ξ⟫_ℝ)
  let c₂ : ℝ := 4 * (⟪ξ, v⟫_ℝ ^ 2 - 1)
  let P : ℝ[X] := Polynomial.C c₀ + Polynomial.C c₁ * Polynomial.X +
    Polynomial.C c₂ * Polynomial.X ^ 2
  have hP_eval : ∀ t : ℝ,
      P.eval t = 4 * (1 - ‖p₀ + t • ξ‖ ^ 2 + ⟪p₀ + t • ξ, v⟫_ℝ ^ 2) := fun t ↦ by
    have hn : ‖p₀ + t • ξ‖ ^ 2 = ‖p₀‖ ^ 2 + 2 * ⟪p₀, ξ⟫_ℝ * t + t ^ 2 := by
      rw [norm_add_sq_real, inner_smul_right, norm_smul, hξ, Real.norm_eq_abs, mul_one, sq_abs]
      ring
    have hi : ⟪p₀ + t • ξ, v⟫_ℝ = ⟪p₀, v⟫_ℝ + t * ⟪ξ, v⟫_ℝ := by
      rw [inner_add_left, inner_smul_left, RCLike.conj_to_real]
    rw [hn, hi]
    dsimp [P, c₀, c₁, c₂]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_pow]
    ring
  have hc₀ : 0 < c₀ := by dsimp [c₀]; linarith
  let δ : ℝ := min 1 (c₀ / (2 * (|c₁| + |c₂| + 1)))
  refine ⟨δ, lt_min zero_lt_one (by positivity), P, fun t ht ↦ ?_⟩
  have ht1 : |t| < 1 := ht.trans_le (min_le_left _ _)
  have ht_sq : t ^ 2 ≤ |t| := by
    nlinarith [abs_nonneg t, (abs_lt.mp ht1).1, (abs_lt.mp ht1).2, le_abs_self t, neg_le_abs t]
  have hbound : |c₁ * t + c₂ * t ^ 2| ≤ c₀ / 2 := by
    have h1 : |c₁ * t + c₂ * t ^ 2| ≤ (|c₁| + |c₂| + 1) * |t| := by
      calc |c₁ * t + c₂ * t ^ 2| ≤ |c₁ * t| + |c₂ * t ^ 2| := abs_add_le _ _
        _ = |c₁| * |t| + |c₂| * t ^ 2 := by rw [abs_mul c₁ t, abs_mul c₂ (t ^ 2), abs_sq]
        _ ≤ |c₁| * |t| + |c₂| * |t| := by gcongr
        _ ≤ (|c₁| + |c₂| + 1) * |t| := by nlinarith [abs_nonneg t]
    have h2 : |t| ≤ c₀ / (2 * (|c₁| + |c₂| + 1)) := ht.le.trans (min_le_right _ _)
    exact h1.trans (calc (|c₁| + |c₂| + 1) * |t|
        ≤ (|c₁| + |c₂| + 1) * (c₀ / (2 * (|c₁| + |c₂| + 1))) := by gcongr
      _ = c₀ / 2 := by field_simp)
  have hPt_pos : 0 < P.eval t := by
    have hval : P.eval t = c₀ + (c₁ * t + c₂ * t ^ 2) := by
      dsimp [P]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, Polynomial.eval_pow]
      ring
    rw [hval]
    linarith [(abs_le.mp hbound).1]
  have hdisc : 0 ≤ 1 - ‖p₀ + t • ξ‖ ^ 2 + ⟪p₀ + t • ξ, v⟫_ℝ ^ 2 := by
    rw [hP_eval t] at hPt_pos
    linarith
  rw [chordLength_closedBall_zero_one_sq (p₀ + t • ξ) v hv hdisc, hP_eval t]

private lemma chordLength_smul_dir {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n)))
    (p₀ w : EuclideanSpace ℝ (Fin n)) {c : ℝ} (hc : 0 < c) :
    chordLength K p₀ w = c⁻¹ * chordLength K p₀ (c⁻¹ • w) := by
  have hpre : {s : ℝ | p₀ + s • w ∈ K} =
      (fun s : ℝ ↦ c * s) ⁻¹' {s : ℝ | p₀ + s • (c⁻¹ • w) ∈ K} := by
    ext s
    simp only [mem_ofPred_eq, mem_preimage, smul_smul]
    rw [show c * s * c⁻¹ = s by field_simp [hc.ne']]
  rw [chordLength_apply, chordLength_apply, hpre, Measure.real_def,
    Real.volume_preimage_mul_left hc.ne', ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _), abs_of_pos (inv_pos.mpr hc), ← Measure.real_def]

private lemma affineEquiv_symm_add_smul {n : ℕ}
    (e : EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin n))
    (p v : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    e.symm (p + s • v) = e.symm p + s • e.symm.linear v := by
  rw [add_comm p (s • v), ← vadd_eq_add, e.symm.map_vadd, vadd_eq_add, map_smul, add_comm]

private lemma chordLength_affineEquiv_image {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n)))
    (e : EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin n))
    (p₀ v : EuclideanSpace ℝ (Fin n)) :
    chordLength (e '' K) p₀ v = chordLength K (e.symm p₀) (e.symm.linear v) := by
  rw [chordLength_apply, chordLength_apply]
  congr 1
  ext s
  simp only [mem_ofPred_eq]
  rw [← affineEquiv_symm_add_smul e p₀ v s]
  exact ⟨fun ⟨x, hx, hxe⟩ ↦ by rwa [← hxe, e.symm_apply_apply],
    fun h ↦ ⟨e.symm (p₀ + s • v), h, e.apply_symm_apply _⟩⟩

/-- Every affine ellipsoid in `ℝⁿ` (for any dimension `n`) has radical-polynomial chords of
order `2`. -/
theorem hasRadicalPolynomialChords_two_of_isEllipsoid {n : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin n))} (hE : Convex.IsEllipsoid E) :
    HasRadicalPolynomialChords E 2 := by
  obtain ⟨e, rfl⟩ := Convex.isEllipsoid_iff.mp hE
  let B : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall 0 1
  refine hasRadicalPolynomialChords_iff.mpr ⟨by norm_num, fun p₀ v ξ hv hξ ⟨s₀, hs₀⟩ ↦ ?_⟩
  have hv_ne : v ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hv; norm_num at hv
  have hξ_ne : ξ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hξ; norm_num at hξ
  let w : EuclideanSpace ℝ (Fin n) := e.symm.linear v
  let z : EuclideanSpace ℝ (Fin n) := e.symm.linear ξ
  have hw_ne : w ≠ 0 := fun h0 ↦ hv_ne (e.symm.linear.injective (by simpa [w] using h0))
  have hz_ne : z ≠ 0 := fun h0 ↦ hξ_ne (e.symm.linear.injective (by simpa [z] using h0))
  let a : ℝ := ‖w‖
  let b : ℝ := ‖z‖
  have ha_pos : 0 < a := norm_pos_iff.mpr hw_ne
  have hb_pos : 0 < b := norm_pos_iff.mpr hz_ne
  let u : EuclideanSpace ℝ (Fin n) := a⁻¹ • w
  let η : EuclideanSpace ℝ (Fin n) := b⁻¹ • z
  have hu : ‖u‖ = 1 := norm_inv_norm_smul hw_ne
  have hη : ‖η‖ = 1 := norm_inv_norm_smul hz_ne
  have hs₀' : ∃ s : ℝ, e.symm p₀ + s • u ∈ interior B := by
    have himg : interior (e '' B) = e '' interior B :=
      (e.toContinuousAffineEquiv.toHomeomorph.image_interior B).symm
    rw [himg] at hs₀
    rcases hs₀ with ⟨y, hy, hye⟩
    have hmap : e.symm (p₀ + s₀ • v) = e.symm p₀ + (a * s₀) • u := by
      rw [affineEquiv_symm_add_smul]
      dsimp [w, u]
      rw [smul_smul, show a * s₀ * a⁻¹ = s₀ by field_simp [ha_pos.ne']]
    refine ⟨a * s₀, ?_⟩
    rwa [← hmap, ← hye, e.symm_apply_apply]
  obtain ⟨δ₁, hδ₁, Q, hQ⟩ :=
    (hasRadicalPolynomialChords_iff.mp (hasRadicalPolynomialChords_closedBall_zero_one n)).2
      (e.symm p₀) u η hu hη hs₀'
  let P : ℝ[X] := Polynomial.C (a⁻¹ ^ 2) * Q.comp (Polynomial.C b * Polynomial.X)
  refine ⟨δ₁ / b, div_pos hδ₁ hb_pos, P, fun t ht ↦ ?_⟩
  have hbt : |b * t| < δ₁ := by
    rw [abs_mul, abs_of_pos hb_pos]
    exact (lt_div_iff₀' hb_pos).mp ht
  have he_base : e.symm (p₀ + t • ξ) = e.symm p₀ + (b * t) • η := by
    rw [affineEquiv_symm_add_smul]
    dsimp [z, η]
    rw [smul_smul, show b * t * b⁻¹ = t by field_simp [hb_pos.ne']]
  rw [chordLength_affineEquiv_image B e (p₀ + t • ξ) v, he_base]
  change chordLength B (e.symm p₀ + (b * t) • η) w ^ 2 = P.eval t
  rw [chordLength_smul_dir B (e.symm p₀ + (b * t) • η) w ha_pos, mul_pow, hQ (b * t) hbt]
  dsimp [P]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_X]

/-- **Two-Dimensional Main Theorem (`\label{T:Main2}`, Section 7 of `arXiv:2102.12275v1`)**:
Every planar convex body $K \subset \mathbb{R}^2$ with smooth semi-algebraic boundary and
radical-polynomial chords of order $m$ is an affine ellipsoid, and consequently has
radical-polynomial chords of order $2$. -/
theorem theorem_main2_two {K : Set (EuclideanSpace ℝ (Fin 2))} {m : ℕ}
    (hK : Convex.IsConvexBody K) (hSmooth : IsSmoothSemiAlgebraicBoundary K)
    (hRad : HasRadicalPolynomialChords K m) :
    Convex.IsEllipsoid K ∧ HasRadicalPolynomialChords K 2 := by
  have hEll : Convex.IsEllipsoid K :=
    isEllipsoid_of_planar_radicalPolynomialChords hK hSmooth hRad
  exact ⟨hEll, hasRadicalPolynomialChords_two_of_isEllipsoid hEll⟩

end MainTheorem

end Papers.arxiv_2102_12275
